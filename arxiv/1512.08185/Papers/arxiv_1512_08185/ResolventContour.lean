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
public import Papers.arxiv_1512_08185.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Papers.arxiv_1512_08185.ODE
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contour-Integral Resolvent Representation for the Auxiliary Traffic Chain

This module formalizes the complex contour-integral representation of solutions `q : ℕ → ℝ → ℝ`
to the auxiliary damped oscillator chain `IsAuxiliarySolution α ω q` in terms of the resolvent
transfer function `resolventPhi α ω z` and the finite-horizon Laplace convolution
`laplaceForcing (q 0) t z`.

## Main declarations

- `Papers.arxiv_1512_08185.resolventTermInit`: scalar initial-condition forcing term `l_m(z)`
  for arbitrary real initial data `(q₀, v₀)`, bridged to `resolventTerm` via
  `resolventTermInit_eq_resolventTerm`.
- `Papers.arxiv_1512_08185.laplaceForcing`: finite-time exponential convolution `Q(t, z)` of
  leader forcing, together with norm bounds `norm_laplaceForcing_le`,
  `norm_laplaceForcing_le_of_re_nonpos`, and entireness `differentiable_laplaceForcing`.
- `Papers.arxiv_1512_08185.auxContourLinear`, `Papers.arxiv_1512_08185.auxContourForcing`:
  homogeneous initial-data contour sum `q_k^{(L)}(t)` and leader-forcing contour integral
  `q_k^{(N)}(t)` over `|z| = R`.
- `Papers.arxiv_1512_08185.roots_lt_radius`: convenient sufficient condition `|α| + |ω| < R`
  ensuring every characteristic root of `z^2 + α z + ω^2 = 0` lies strictly inside `|z| = R`.
- `Papers.arxiv_1512_08185.isAuxiliarySolution_eq_contour`: exact contour decomposition
  `q_k(t) = q_k^{(L)}(t) + q_k^{(N)}(t)` for all `k ≥ 1` and `t ≥ 0` on standard Lean axioms.

## Source correspondence

Corresponds to Section 3.4 (Equations (34)–(37) and entireness of `Q(t, z)` on lines 854–875) of
`arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory intervalIntegral Complex

/-! ### Characteristic polynomial root localization -/

private def charPoly (α ω : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)

private lemma differentiable_charPoly (α ω : ℝ) : Differentiable ℂ (charPoly α ω) :=
  ((differentiable_id.pow 2).add (differentiable_id.const_mul (α : ℂ))).add_const (ω ^ 2 : ℂ)

/-- Any root of `z^2 + α z + ω^2 = 0` satisfies `‖z‖ < R` whenever `|α| + |ω| < R`. -/
theorem roots_lt_radius {α ω R : ℝ} (hR : |α| + |ω| < R) {z : ℂ}
    (hz : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0) :
    ‖z‖ < R := by
  by_contra hge
  push Not at hge
  have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hge
  have hω_lt : |ω| < ‖z‖ := lt_of_le_of_lt (by linarith [abs_nonneg α]) (lt_of_lt_of_le hR hge)
  have hω_sq : ω ^ 2 ≤ |ω| * ‖z‖ := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hω_lt.le (abs_nonneg ω)
  have hz_sq : z ^ 2 = -((α : ℂ) * z + (ω ^ 2 : ℂ)) := by linear_combination hz
  have hnorm_sq : ‖z‖ ^ 2 ≤ |α| * ‖z‖ + ω ^ 2 := by
    calc ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
      _ = ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ := by rw [hz_sq, norm_neg]
      _ ≤ ‖(α : ℂ) * z‖ + ‖(ω ^ 2 : ℂ)‖ := norm_add_le _ _
      _ = |α| * ‖z‖ + ω ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
  have hlt_sq : (|α| + |ω|) * ‖z‖ < ‖z‖ ^ 2 := by
    calc (|α| + |ω|) * ‖z‖ < R * ‖z‖ := mul_lt_mul_of_pos_right hR hz_pos
      _ ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right hge hz_pos.le
      _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
  linarith

/-! ### Initial resolvent term and Laplace forcing -/

/-- Scalar initial-condition forcing term `l(z) = -((α + z) q₀ + v₀) / (z^2 + α z + ω^2)` for
arbitrary real initial data `(q₀, v₀)`. -/
noncomputable def resolventTermInit (α ω : ℝ) (z : ℂ) (q₀ v₀ : ℝ) : ℂ :=
  -(((α : ℂ) + z) * (q₀ : ℂ) + (v₀ : ℂ)) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))

theorem resolventTermInit_def (α ω : ℝ) :
    resolventTermInit α ω = fun z (q₀ v₀ : ℝ) ↦
      -(((α : ℂ) + z) * (q₀ : ℂ) + (v₀ : ℂ)) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) := by
  rfl

@[simp]
theorem resolventTermInit_apply (α ω : ℝ) (z : ℂ) (q₀ v₀ : ℝ) :
    resolventTermInit α ω z q₀ v₀ =
      -(((α : ℂ) + z) * (q₀ : ℂ) + (v₀ : ℂ)) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) := by
  rfl

/-- Agreement between `resolventTermInit` and the Banach-space `resolventTerm` on real-valued
initial state coordinates. -/
theorem resolventTermInit_eq_resolventTerm {α ω : ℝ} {z : ℂ} {ψ : TrafficPhaseSpace} {n : ℕ}
    {q₀ v₀ : ℝ} (hq : ψ.1 n = (q₀ : ℂ)) (hv : ψ.2 n = (v₀ : ℂ)) :
    resolventTermInit α ω z q₀ v₀ = resolventTerm α ω z ψ n := by
  rw [resolventTermInit_apply, resolventTerm_def, hq, hv]

/-- Finite-time Laplace convolution `Q(t, z) = ∫_0^t e^{(t - s) z} q₀(s) ds` of the leader
forcing trajectory `q₀`. -/
noncomputable def laplaceForcing (q₀ : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)

theorem laplaceForcing_def (q₀ : ℝ → ℝ) :
    laplaceForcing q₀ = fun (t : ℝ) (z : ℂ) ↦
      ∫ s in (0 : ℝ)..t, Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ) := by
  rfl

@[simp]
theorem laplaceForcing_apply (q₀ : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    laplaceForcing q₀ t z =
      ∫ s in (0 : ℝ)..t, Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ) := by
  rfl

/-- Norm bound on `laplaceForcing q₀ t z` for `t ≥ 0` and continuous `q₀` on `[0, ∞)`. -/
theorem norm_laplaceForcing_le {q₀ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq₀ : ContinuousOn q₀ (Ici 0)) (z : ℂ) :
    ‖laplaceForcing q₀ t z‖ ≤ Real.exp (max 0 z.re * t) * ∫ s in (0 : ℝ)..t, |q₀ s| := by
  rw [laplaceForcing_apply]
  have hint_norm : IntervalIntegrable
      (fun s ↦ ‖Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)‖) volume 0 t := by
    have hc : ContinuousOn (fun s : ℝ ↦
        ‖Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)‖) (Ici 0) :=
      (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const)).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hq₀)).norm)
    exact (hc.mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun s ↦ Real.exp (max 0 z.re * t) * |q₀ s|) volume 0 t :=
    ((continuousOn_const.mul hq₀.abs).mono
      (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun s ↦ Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)) ht
  have h2 : ∫ s in (0 : ℝ)..t, ‖Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (max 0 z.re * t) * |q₀ s| := by
    refine intervalIntegral.integral_mono_on ht hint_norm hint_rhs fun s hs ↦ ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hre : (((t - s : ℝ) : ℂ) * z).re = (t - s) * z.re := by simp
    rw [hre]
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hts_le : t - s ≤ t := by linarith [hs.1]
    calc (t - s) * z.re ≤ (t - s) * max 0 z.re :=
          mul_le_mul_of_nonneg_left (le_max_right 0 z.re) hts
      _ ≤ t * max 0 z.re := mul_le_mul_of_nonneg_right hts_le (le_max_left 0 z.re)
      _ = max 0 z.re * t := mul_comm _ _
  rw [intervalIntegral.integral_const_mul] at h2
  exact le_trans h1 h2

/-- In the closed left half-plane `Re(z) ≤ 0`, `‖laplaceForcing q₀ t z‖` is bounded by the
`L¹` norm of `q₀` on `[0, t]`. -/
theorem norm_laplaceForcing_le_of_re_nonpos {q₀ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq₀ : ContinuousOn q₀ (Ici 0)) {z : ℂ} (hz : z.re ≤ 0) :
    ‖laplaceForcing q₀ t z‖ ≤ ∫ s in (0 : ℝ)..t, |q₀ s| := by
  have h := norm_laplaceForcing_le ht hq₀ z
  rwa [max_eq_left hz, zero_mul, Real.exp_zero, one_mul] at h

/-- For every `t ≥ 0` and `q₀` continuous on `[0, ∞)`, `z ↦ laplaceForcing q₀ t z` is an entire
function on `ℂ`. -/
theorem differentiable_laplaceForcing {q₀ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq₀ : ContinuousOn q₀ (Ici 0)) :
    Differentiable ℂ (laplaceForcing q₀ t) := by
  intro z₀
  have heq : laplaceForcing q₀ t = fun z ↦
      ∫ s in Ioc (0 : ℝ) t, Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ) := by
    ext z
    rw [laplaceForcing_apply, intervalIntegral.integral_of_le ht]
  rw [heq]
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let F : ℂ → ℝ → ℂ := fun z s ↦ Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z s ↦
    ((t - s : ℝ) : ℂ) * Complex.exp (((t - s : ℝ) : ℂ) * z) * (q₀ s : ℂ)
  let bound : ℝ → ℝ := fun s ↦ t * Real.exp (t * (‖z₀‖ + 1)) * |q₀ s|
  have hq_int : IntegrableOn q₀ (Icc 0 t) volume :=
    (hq₀.mono Icc_subset_Ici_self).integrableOn_Icc
  have hF_cont : ∀ z : ℂ, ContinuousOn (F z) (Icc 0 t) := fun z ↦
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const)).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (hq₀.mono Icc_subset_Ici_self))
  have hF'_cont : ∀ z : ℂ, ContinuousOn (F' z) (Icc 0 t) := fun z ↦
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const))).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (hq₀.mono Icc_subset_Ici_self))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := μ) (F := F) (F' := F') (x₀ := z₀)
    (s := Metric.ball z₀ 1) (bound := bound)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      ((hF_cont z).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
    ((hF_cont z₀).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hF'_cont z₀).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    ?_ ?_ ?_
  · exact hderiv.2.differentiableAt
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs z hz ↦ ?_
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hts_le : t - s ≤ t := by linarith [hs.1]
    have hznorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith [norm_sub_norm_le z z₀]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hts0,
      Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hexp : Real.exp ((((t - s : ℝ) : ℂ) * z).re) ≤ Real.exp (t * (‖z₀‖ + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hre : (((t - s : ℝ) : ℂ) * z).re = (t - s) * z.re := by simp
      rw [hre]
      calc (t - s) * z.re ≤ (t - s) * ‖z‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hts0
        _ ≤ (t - s) * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left hznorm hts0
        _ ≤ t * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_right hts_le (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hts_le hexp (Real.exp_pos _).le ht) (abs_nonneg _)
  · exact (hq_int.norm.const_mul (t * Real.exp (t * (‖z₀‖ + 1)))).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · refine Filter.Eventually.of_forall fun s z _ ↦ ?_
    dsimp only [F, F']
    have h1 : HasDerivAt (fun w : ℂ ↦ ((t - s : ℝ) : ℂ) * w) ((t - s : ℝ) : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((t - s : ℝ) : ℂ)
    have h2 := (h1.cexp).mul_const (q₀ s : ℂ)
    convert h2 using 1
    ring

/-! ### Contour components `auxContourLinear` and `auxContourForcing` -/

/-- Homogeneous initial-condition contour sum `q_k^{(L)}(t)` over the circle `|z| = R`. -/
noncomputable def auxContourLinear (α ω R : ℝ) (qInit vInit : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  -(1 / (2 * Real.pi * Complex.I)) *
    ∑ j ∈ Finset.range k,
      ∮ z in C((0 : ℂ), R),
        resolventPhi α ω z ^ j *
          resolventTermInit α ω z (qInit (k - j)) (vInit (k - j)) *
          Complex.exp ((t : ℂ) * z)

theorem auxContourLinear_def (α ω R : ℝ) (qInit vInit : ℕ → ℝ) :
    auxContourLinear α ω R qInit vInit = fun (k : ℕ) (t : ℝ) ↦
      -(1 / (2 * Real.pi * Complex.I)) *
        ∑ j ∈ Finset.range k,
          ∮ z in C((0 : ℂ), R),
            resolventPhi α ω z ^ j *
              resolventTermInit α ω z (qInit (k - j)) (vInit (k - j)) *
              Complex.exp ((t : ℂ) * z) := by
  rfl

@[simp]
theorem auxContourLinear_apply (α ω R : ℝ) (qInit vInit : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    auxContourLinear α ω R qInit vInit k t =
      -(1 / (2 * Real.pi * Complex.I)) *
        ∑ j ∈ Finset.range k,
          ∮ z in C((0 : ℂ), R),
            resolventPhi α ω z ^ j *
              resolventTermInit α ω z (qInit (k - j)) (vInit (k - j)) *
              Complex.exp ((t : ℂ) * z) := by
  rfl

/-- Leader-forcing contour integral `q_k^{(N)}(t)` over the circle `|z| = R`. -/
noncomputable def auxContourForcing (α ω R : ℝ) (q₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
    ∮ z in C((0 : ℂ), R),
      (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
        laplaceForcing q₀ t z

theorem auxContourForcing_def (α ω R : ℝ) (q₀ : ℝ → ℝ) :
    auxContourForcing α ω R q₀ = fun k t ↦
      ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
        ∮ z in C((0 : ℂ), R),
          (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
            laplaceForcing q₀ t z := by
  rfl

@[simp]
theorem auxContourForcing_apply (α ω R : ℝ) (q₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    auxContourForcing α ω R q₀ k t =
      ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
        ∮ z in C((0 : ℂ), R),
          (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
            laplaceForcing q₀ t z := by
  rfl

/-! ### Scalar contour kernel calculus and ODE hierarchy -/

private noncomputable def contourKernel (α ω R : ℝ) (m p : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    ∮ z in C((0 : ℂ), R),
      z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1)

private lemma charPoly_ne_zero_of_le_norm {α ω R : ℝ}
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    {z : ℂ} (hz : R ≤ ‖z‖) :
    charPoly α ω z ≠ 0 :=
  fun h0 ↦ not_lt_of_ge hz (hroots z h0)

private lemma differentiableAt_kernelIntegrand {α ω R : ℝ}
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) (t : ℝ) {z : ℂ} (hz : R ≤ ‖z‖) :
    DifferentiableAt ℂ (fun w ↦ w ^ p * Complex.exp ((t : ℂ) * w) / charPoly α ω w ^ (m + 1)) z :=
  ((differentiableAt_id.pow p).mul
    ((differentiableAt_id.const_mul (t : ℂ)).cexp)).div
    (((differentiable_charPoly α ω) z).pow (m + 1))
    (pow_ne_zero (m + 1) (charPoly_ne_zero_of_le_norm hroots hz))

private lemma hasDerivAt_csmul {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (c : ℂ)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ c * g y) (c * g') x :=
  hg.const_smul c

private lemma hasDerivAt_cmul_const {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (c : ℂ)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ g y * c) (g' * c) x :=
  ((hg.const_smul c).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ mul_comm (g y) c)).congr_deriv (mul_comm c g')

private lemma hasDerivWithinAt_csmul {g : ℝ → ℂ} {g' : ℂ} {s : Set ℝ} {x : ℝ}
    (c : ℂ) (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun y ↦ c * g y) (c * g') s x :=
  hg.const_smul c

private lemma continuousOn_kernelIntegrand_sphere {α ω R : ℝ}
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) (t : ℝ) :
    ContinuousOn (fun w ↦ w ^ p * Complex.exp ((t : ℂ) * w) / charPoly α ω w ^ (m + 1))
      (Metric.sphere (0 : ℂ) R) := by
  intro z hz
  have hnorm : R ≤ ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]
  exact (differentiableAt_kernelIntegrand hroots m p t hnorm).continuousAt.continuousWithinAt

private lemma contourKernel_radius_eq {α ω R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R')
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) (t : ℝ) :
    contourKernel α ω R' m p t = contourKernel α ω R m p t := by
  dsimp only [contourKernel]
  congr 1
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hR hRR'
    countable_empty ?_ ?_
  · intro z hz
    have hnorm : R ≤ ‖z‖ := by
      have hnot : z ∉ Metric.ball (0 : ℂ) R := hz.2
      rwa [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    exact (differentiableAt_kernelIntegrand hroots m p t hnorm).continuousAt.continuousWithinAt
  · intro z hz
    have hnorm : R ≤ ‖z‖ := by
      have hnot : z ∉ Metric.closedBall (0 : ℂ) R := hz.1.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hnot.le
    exact differentiableAt_kernelIntegrand hroots m p t hnorm

private lemma hasDerivAt_contourKernel {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) (t : ℝ) :
    HasDerivAt (contourKernel α ω R m p) (contourKernel α ω R m (p + 1) t) t := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let G : ℝ → ℝ → ℂ := fun x θ ↦
    deriv (circleMap 0 R) θ *
      (circleMap 0 R θ ^ p * Complex.exp ((x : ℂ) * circleMap 0 R θ) /
        charPoly α ω (circleMap 0 R θ) ^ (m + 1))
  let G' : ℝ → ℝ → ℂ := fun x θ ↦
    deriv (circleMap 0 R) θ *
      (circleMap 0 R θ ^ (p + 1) * Complex.exp ((x : ℂ) * circleMap 0 R θ) /
        charPoly α ω (circleMap 0 R θ) ^ (m + 1))
  have heq : contourKernel α ω R m p = fun x ↦
      (1 / (2 * Real.pi * Complex.I)) * ∫ θ, G x θ ∂μ := by
    ext x
    simp only [contourKernel, circleIntegral_def_Icc, smul_eq_mul, μ, G]
  have heq' : contourKernel α ω R m (p + 1) t =
      (1 / (2 * Real.pi * Complex.I)) * ∫ θ, G' t θ ∂μ := by
    simp only [contourKernel, circleIntegral_def_Icc, smul_eq_mul, μ, G']
  rw [heq, heq']
  have hP_cont : Continuous (fun θ : ℝ ↦ ‖charPoly α ω (circleMap 0 R θ) ^ (m + 1)‖⁻¹) := by
    refine Continuous.inv₀ ?_ ?_
    · exact (((differentiable_charPoly α ω).continuous.comp
        (continuous_circleMap 0 R)).pow (m + 1)).norm
    · intro θ
      refine norm_ne_zero_iff.mpr (pow_ne_zero (m + 1) (charPoly_ne_zero_of_le_norm hroots ?_))
      rw [norm_circleMap_zero, abs_of_pos hR]
  let bound : ℝ → ℝ := fun θ ↦
    R * (R ^ (p + 1) * Real.exp ((|t| + 1) * R) * ‖charPoly α ω (circleMap 0 R θ) ^ (m + 1)‖⁻¹)
  have hG_cont : ∀ q x, Continuous (fun θ : ℝ ↦
      deriv (circleMap 0 R) θ *
        (circleMap 0 R θ ^ q * Complex.exp ((x : ℂ) * circleMap 0 R θ) /
          charPoly α ω (circleMap 0 R θ) ^ (m + 1))) := by
    intro q x
    have hd : Continuous (deriv (circleMap 0 R)) := by
      rw [funext (deriv_circleMap 0 R)]
      exact (continuous_circleMap 0 R).mul continuous_const
    refine hd.mul (Continuous.div ?_ ?_ ?_)
    · exact ((continuous_circleMap 0 R).pow q).mul
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_circleMap 0 R)))
    · exact ((differentiable_charPoly α ω).continuous.comp (continuous_circleMap 0 R)).pow (m + 1)
    · intro θ
      refine pow_ne_zero (m + 1) (charPoly_ne_zero_of_le_norm hroots ?_)
      rw [norm_circleMap_zero, abs_of_pos hR]
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := μ) (F := G) (F' := G') (x₀ := t)
    (s := Metric.ball t 1) (bound := bound)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      (hG_cont p x).continuousOn.integrableOn_Icc.aestronglyMeasurable)
    (hG_cont p t).continuousOn.integrableOn_Icc
    (hG_cont (p + 1) t).continuousOn.integrableOn_Icc.aestronglyMeasurable
    ?_ ?_ ?_
  · exact hasDerivAt_csmul (1 / (2 * Real.pi * Complex.I)) hparam.2
  · refine Filter.Eventually.of_forall fun θ x hx ↦ ?_
    have hx_abs : |x| ≤ |t| + 1 := by
      have hd : |x - t| < 1 := by simpa [Real.dist_eq] using hx
      linarith [abs_sub_abs_le_abs_sub x t]
    dsimp only [G', bound]
    rw [deriv_circleMap, norm_mul, norm_mul, norm_circleMap_zero, abs_of_pos hR, norm_I, mul_one,
      norm_div, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hR, Complex.norm_exp,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hR.le _)
    calc ((x : ℂ) * circleMap 0 R θ).re
        ≤ ‖(x : ℂ) * circleMap 0 R θ‖ := Complex.re_le_norm _
      _ = |x| * R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleMap_zero, abs_of_pos hR]
      _ ≤ (|t| + 1) * R := mul_le_mul_of_nonneg_right hx_abs hR.le
  · have hb_cont : Continuous bound :=
      continuous_const.mul (continuous_const.mul hP_cont)
    exact hb_cont.continuousOn.integrableOn_Icc
  · refine Filter.Eventually.of_forall fun θ x _ ↦ ?_
    dsimp only [G, G']
    let z := circleMap 0 R θ
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * z) z x :=
      (hasDerivAt_cmul_const z (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by simp)
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * z))
        (z * Complex.exp ((x : ℂ) * z)) x :=
      (((Complex.hasDerivAt_exp ((x : ℂ) * z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        x h1).congr_deriv (by simp)
    have h2 := hasDerivAt_csmul (deriv (circleMap 0 R) θ)
      (hasDerivAt_cmul_const (charPoly α ω z ^ (m + 1))⁻¹ (hasDerivAt_csmul (z ^ p) hexp))
    convert h2 using 1
    · ext y; dsimp only [z]; rw [div_eq_mul_inv]
    · dsimp only [z]; rw [div_eq_mul_inv]; ring

private lemma continuous_contourKernel {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) :
    Continuous (contourKernel α ω R m p) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_contourKernel hR hroots m p t).continuousAt

private lemma circleIntegrable_const_mul_kernel {α ω R : ℝ} (hR : 0 ≤ R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (c : ℂ) (m p : ℕ) (t : ℝ) :
    CircleIntegrable
      (fun z ↦ c * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1))) 0 R :=
  ((continuousOn_const (c := c)).mul
    (continuousOn_kernelIntegrand_sphere hroots m p t)).circleIntegrable hR

private lemma contourKernel_ode_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (p : ℕ) (t : ℝ) :
    contourKernel α ω R 0 (p + 2) t + (α : ℂ) * contourKernel α ω R 0 (p + 1) t +
        (ω ^ 2 : ℂ) * contourKernel α ω R 0 p t = 0 := by
  dsimp only [contourKernel]
  have hc2 := (continuousOn_kernelIntegrand_sphere hroots 0 (p + 2) t).circleIntegrable hR.le
  have hc1 := circleIntegrable_const_mul_kernel hR.le hroots (α : ℂ) 0 (p + 1) t
  have hc0 := circleIntegrable_const_mul_kernel hR.le hroots (ω ^ 2 : ℂ) 0 p t
  have hlin : (1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1)) +
      (α : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1))) +
      (ω ^ 2 : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1))) =
      (1 / (2 * Real.pi * Complex.I)) *
        ((∮ z in C((0 : ℂ), R),
            z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1)) +
          (∮ z in C((0 : ℂ), R),
            (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1))) +
          (∮ z in C((0 : ℂ), R),
            (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1)))) := by
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
    ring
  have hadd1 := circleIntegral.integral_add hc2 hc1
  have hadd2 := circleIntegral.integral_add (hc2.add hc1) hc0
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hlin, ← hadd1, ← hadd2]
  have hcongr : (∮ z in C((0 : ℂ), R),
      z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1) +
        (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1)) +
        (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (0 + 1))) =
      ∮ z in C((0 : ℂ), R), z ^ p * Complex.exp ((t : ℂ) * z) := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hP : charPoly α ω z ≠ 0 := by
      refine charPoly_ne_zero_of_le_norm hroots ?_
      rw [mem_sphere_zero_iff_norm.mp hz]
    simp only [zero_add, pow_one]
    have hnum : z ^ (p + 2) * Complex.exp ((t : ℂ) * z) +
        (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z)) +
        (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z)) =
        (z ^ p * Complex.exp ((t : ℂ) * z)) * charPoly α ω z := by
      dsimp only [charPoly]
      ring
    calc z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z +
            (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z) +
            (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z)
        = (z ^ (p + 2) * Complex.exp ((t : ℂ) * z) +
            (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z)) +
            (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z))) / charPoly α ω z := by ring
      _ = (z ^ p * Complex.exp ((t : ℂ) * z)) * charPoly α ω z / charPoly α ω z := by rw [hnum]
      _ = z ^ p * Complex.exp ((t : ℂ) * z) := mul_div_cancel_right₀ _ hP
  rw [hcongr]
  have hent : Differentiable ℂ (fun z : ℂ ↦ z ^ p * Complex.exp ((t : ℂ) * z)) :=
    (differentiable_id.pow p).mul ((differentiable_id.const_mul (t : ℂ)).cexp)
  rw [hent.diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

private lemma contourKernel_ode_succ {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m p : ℕ) (t : ℝ) :
    contourKernel α ω R (m + 1) (p + 2) t + (α : ℂ) * contourKernel α ω R (m + 1) (p + 1) t +
        (ω ^ 2 : ℂ) * contourKernel α ω R (m + 1) p t =
      contourKernel α ω R m p t := by
  dsimp only [contourKernel]
  have hc2 :=
    (continuousOn_kernelIntegrand_sphere hroots (m + 1) (p + 2) t).circleIntegrable hR.le
  have hc1 := circleIntegrable_const_mul_kernel hR.le hroots (α : ℂ) (m + 1) (p + 1) t
  have hc0 := circleIntegrable_const_mul_kernel hR.le hroots (ω ^ 2 : ℂ) (m + 1) p t
  have hlin : (1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1)) +
      (α : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1))) +
      (ω ^ 2 : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
        (∮ z in C((0 : ℂ), R),
          z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1))) =
      (1 / (2 * Real.pi * Complex.I)) *
        ((∮ z in C((0 : ℂ), R),
            z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1)) +
          (∮ z in C((0 : ℂ), R),
            (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1))) +
          (∮ z in C((0 : ℂ), R),
            (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1 + 1)))) := by
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
    ring
  have hadd1 := circleIntegral.integral_add hc2 hc1
  have hadd2 := circleIntegral.integral_add (hc2.add hc1) hc0
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hlin, ← hadd1, ← hadd2]
  congr 1
  refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
  have hP : charPoly α ω z ≠ 0 := by
    refine charPoly_ne_zero_of_le_norm hroots ?_
    rw [mem_sphere_zero_iff_norm.mp hz]
  have hnum : z ^ (p + 2) * Complex.exp ((t : ℂ) * z) +
      (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z)) +
      (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z)) =
      (z ^ p * Complex.exp ((t : ℂ) * z)) * charPoly α ω z := by
    dsimp only [charPoly]
    ring
  calc z ^ (p + 2) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 2) +
          (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 2)) +
          (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 2))
      = (z ^ (p + 2) * Complex.exp ((t : ℂ) * z) +
          (α : ℂ) * (z ^ (p + 1) * Complex.exp ((t : ℂ) * z)) +
          (ω ^ 2 : ℂ) * (z ^ p * Complex.exp ((t : ℂ) * z))) / charPoly α ω z ^ (m + 2) := by ring
    _ = ((z ^ p * Complex.exp ((t : ℂ) * z)) * charPoly α ω z) /
          (charPoly α ω z ^ (m + 1) * charPoly α ω z) := by rw [hnum, pow_succ]
    _ = z ^ p * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (m + 1) :=
        mul_div_mul_right _ _ hP

/-! ### Large-radius evaluation of initial values at `t = 0` -/

private lemma eq_zero_of_norm_le_div_large {w : ℂ} {R₀ B : ℝ} (hR₀ : 1 ≤ R₀)
    (hbound : ∀ R' : ℝ, R₀ ≤ R' → ‖w‖ ≤ B / R') :
    w = 0 := by
  by_contra hne
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hne
  let R' : ℝ := max R₀ (B / ‖w‖ + 1)
  have hle : ‖w‖ ≤ B / R' := hbound R' (le_max_left _ _)
  have hgt : B / ‖w‖ < R' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_trans hR₀ (le_max_left _ _))
  have hlt : B / R' < ‖w‖ :=
    (div_lt_iff₀ hR'_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hw).mp hgt)
  linarith

private lemma norm_charPoly_ge_half_sq {α ω R' : ℝ}
    (hR' : 2 * (|α| + |ω| + 1) ≤ R') {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) R') :
    R' ^ 2 / 2 ≤ ‖charPoly α ω z‖ := by
  have hnorm : ‖z‖ = R' := mem_sphere_zero_iff_norm.mp hz
  have hR'2 : 2 ≤ R' := by linarith [abs_nonneg α, abs_nonneg ω]
  have hω_le : |ω| ≤ R' / 2 := by linarith [abs_nonneg α]
  have hω_sq : ω ^ 2 ≤ |ω| * (R' / 2) := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hω_le (abs_nonneg ω)
  have hsub_bound : ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ ≤ R' ^ 2 / 2 := by
    calc ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖
        ≤ ‖(α : ℂ) * z‖ + ‖(ω ^ 2 : ℂ)‖ := norm_add_le _ _
      _ = |α| * R' + ω ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ |α| * R' + |ω| * (R' / 2) := by linarith
      _ ≤ (|α| + |ω|) * R' := by nlinarith [abs_nonneg ω]
      _ ≤ (R' / 2) * R' := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R' ^ 2 / 2 := by ring
  have htri : ‖z ^ 2‖ - ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ ≤ ‖charPoly α ω z‖ := by
    have := norm_sub_norm_le (z ^ 2) (-((α : ℂ) * z + (ω ^ 2 : ℂ)))
    rw [norm_neg, sub_neg_eq_add] at this
    simpa [charPoly, add_assoc] using this
  have hz2 : ‖z ^ 2‖ = R' ^ 2 := by rw [norm_pow, hnorm]
  linarith

private lemma contourKernel_zero_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R) (m : ℕ) :
    contourKernel α ω R m 0 0 = 0 := by
  let R₀ : ℝ := max R (2 * (|α| + |ω| + 1))
  have hR₀_ge2 : 2 ≤ R₀ := le_trans (by linarith [abs_nonneg α, abs_nonneg ω]) (le_max_right _ _)
  refine eq_zero_of_norm_le_div_large (R₀ := R₀) (B := 2) (by linarith) fun R' hR' ↦ ?_
  have hRR' : R ≤ R' := le_trans (le_max_left _ _) hR'
  have hlarge : 2 * (|α| + |ω| + 1) ≤ R' := le_trans (le_max_right _ _) hR'
  have hR'2 : 2 ≤ R' := le_trans hR₀_ge2 hR'
  rw [← contourKernel_radius_eq hR hRR' hroots m 0 0]
  dsimp only [contourKernel]
  have h1 : (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C((0 : ℂ), R'), z ^ 0 * Complex.exp (((0 : ℝ) : ℂ) * z) / charPoly α ω z ^ (m + 1)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((0 : ℂ), R'), (1 / charPoly α ω z ^ (m + 1)) := by
    simp [one_div]
  rw [h1]
  refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := 2 / R' ^ 2) (by linarith) fun z hz ↦ ?_) ?_
  · have hP := norm_charPoly_ge_half_sq hlarge hz
    have hhalf_ge1 : 1 ≤ R' ^ 2 / 2 := by nlinarith
    have hpow_ge : R' ^ 2 / 2 ≤ ‖charPoly α ω z‖ ^ (m + 1) := by
      calc R' ^ 2 / 2 = (R' ^ 2 / 2) ^ 1 := (pow_one _).symm
        _ ≤ (R' ^ 2 / 2) ^ (m + 1) := pow_le_pow_right₀ hhalf_ge1 (Nat.succ_pos m)
        _ ≤ ‖charPoly α ω z‖ ^ (m + 1) := pow_le_pow_left₀ (by positivity) hP (m + 1)
    rw [norm_div, norm_one, norm_pow]
    calc 1 / ‖charPoly α ω z‖ ^ (m + 1)
        ≤ 1 / (R' ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hpow_ge
      _ = 2 / R' ^ 2 := by ring
  · exact le_of_eq (by field_simp [show R' ≠ 0 by linarith])

private lemma contourKernel_succ_one_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R) (m : ℕ) :
    contourKernel α ω R (m + 1) 1 0 = 0 := by
  let R₀ : ℝ := max R (2 * (|α| + |ω| + 1))
  have hR₀_ge2 : 2 ≤ R₀ := le_trans (by linarith [abs_nonneg α, abs_nonneg ω]) (le_max_right _ _)
  refine eq_zero_of_norm_le_div_large (R₀ := R₀) (B := 4) (by linarith) fun R' hR' ↦ ?_
  have hRR' : R ≤ R' := le_trans (le_max_left _ _) hR'
  have hlarge : 2 * (|α| + |ω| + 1) ≤ R' := le_trans (le_max_right _ _) hR'
  have hR'2 : 2 ≤ R' := le_trans hR₀_ge2 hR'
  rw [← contourKernel_radius_eq hR hRR' hroots (m + 1) 1 0]
  dsimp only [contourKernel]
  have h1 : (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C((0 : ℂ), R'), z ^ 1 * Complex.exp (((0 : ℝ) : ℂ) * z) / charPoly α ω z ^ (m + 2)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((0 : ℂ), R'), (z / charPoly α ω z ^ (m + 2)) := by
    simp [one_div]
  rw [h1]
  refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := 4 / R' ^ 3) (by linarith) fun z hz ↦ ?_) ?_
  · have hP := norm_charPoly_ge_half_sq hlarge hz
    have hnorm : ‖z‖ = R' := mem_sphere_zero_iff_norm.mp hz
    have hhalf_ge1 : 1 ≤ R' ^ 2 / 2 := by nlinarith
    have hpow_ge : R' ^ 4 / 4 ≤ ‖charPoly α ω z‖ ^ (m + 2) := by
      calc R' ^ 4 / 4 = (R' ^ 2 / 2) ^ 2 := by ring
        _ ≤ (R' ^ 2 / 2) ^ (m + 2) :=
            pow_le_pow_right₀ hhalf_ge1 (Nat.le_add_left 2 m)
        _ ≤ ‖charPoly α ω z‖ ^ (m + 2) := pow_le_pow_left₀ (by positivity) hP (m + 2)
    rw [norm_div, hnorm, norm_pow]
    have hpos4 : 0 < R' ^ 4 / 4 := by positivity
    calc R' / ‖charPoly α ω z‖ ^ (m + 2)
        ≤ R' / (R' ^ 4 / 4) := div_le_div_of_nonneg_left (by linarith) hpos4 hpow_ge
      _ = 4 / R' ^ 3 := by field_simp [show R' ≠ 0 by linarith]
  · calc R' * (4 / R' ^ 3) = 4 / R' ^ 2 := by field_simp [show R' ≠ 0 by linarith]
      _ ≤ 4 / R' := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)

private lemma contourKernel_zero_one_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R) :
    contourKernel α ω R 0 1 0 = 1 := by
  let R₀ : ℝ := max R (2 * (|α| + |ω| + 1))
  let B : ℝ := 2 * (|α| + ω ^ 2 + 1)
  have hR₀_ge2 : 2 ≤ R₀ := le_trans (by linarith [abs_nonneg α, abs_nonneg ω]) (le_max_right _ _)
  have hsub_zero : contourKernel α ω R 0 1 0 - 1 = 0 := by
    refine eq_zero_of_norm_le_div_large (R₀ := R₀) (B := B) (by linarith) fun R' hR' ↦ ?_
    have hRR' : R ≤ R' := le_trans (le_max_left _ _) hR'
    have hlarge : 2 * (|α| + |ω| + 1) ≤ R' := le_trans (le_max_right _ _) hR'
    have hR'2 : 2 ≤ R' := le_trans hR₀_ge2 hR'
    have hR'_ne : R' ≠ 0 := by linarith
    rw [← contourKernel_radius_eq hR hRR' hroots 0 1 0]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hinv_int : (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), R'), z⁻¹) = 1 := by
      have hc := circleIntegral.integral_sub_center_inv (0 : ℂ) hR'_ne
      simp only [sub_zero] at hc
      rw [hc, one_div_mul_cancel h2pi_ne]
    have hK_eq : contourKernel α ω R' 0 1 0 =
        (1 / (2 * Real.pi * Complex.I)) * ∮ z in C((0 : ℂ), R'), (z / charPoly α ω z) := by
      dsimp only [contourKernel]
      simp
    have hc_left : CircleIntegrable (fun z ↦ z / charPoly α ω z) 0 R' := by
      have hroots' : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R' :=
        fun z hz ↦ lt_of_lt_of_le (hroots z hz) hRR'
      have hc' := (continuousOn_kernelIntegrand_sphere hroots' 0 1 0).circleIntegrable
        (by linarith)
      simpa using hc'
    have hc_right : CircleIntegrable (fun z : ℂ ↦ z⁻¹) 0 R' := by
      have hnot : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |R'| := by
        rw [Metric.mem_sphere, dist_self, abs_of_pos (by linarith : 0 < R')]
        exact hR'_ne.symm
      simpa using circleIntegrable_sub_inv_iff (c := (0 : ℂ)) (w := (0 : ℂ)) (R := R') |>.mpr
        (Or.inr hnot)
    have hdiff_eq : contourKernel α ω R' 0 1 0 - 1 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), R'), (z / charPoly α ω z - z⁻¹) := by
      calc contourKernel α ω R' 0 1 0 - 1
          = (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), R'), (z / charPoly α ω z)) -
              (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), R'), z⁻¹) := by
              rw [hK_eq, hinv_int]
        _ = (1 / (2 * Real.pi * Complex.I)) *
              ((∮ z in C((0 : ℂ), R'), (z / charPoly α ω z)) -
                ∮ z in C((0 : ℂ), R'), z⁻¹) := (mul_sub _ _ _).symm
        _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
              ∮ z in C((0 : ℂ), R'), (z / charPoly α ω z - z⁻¹) := by
              rw [← circleIntegral.integral_sub hc_left hc_right]
              simp [one_div]
    rw [hdiff_eq]
    refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (C := B / R' ^ 2) (by linarith) fun z hz ↦ ?_) ?_
    · have hP_ge := norm_charPoly_ge_half_sq hlarge hz
      have hnorm : ‖z‖ = R' := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hP_ne : charPoly α ω z ≠ 0 := norm_ne_zero_iff.mp (by nlinarith)
      have halg : z / charPoly α ω z - z⁻¹ =
          -(((α : ℂ) * z + (ω ^ 2 : ℂ)) / (z * charPoly α ω z)) := by
        field_simp [hz_ne, hP_ne]
        dsimp only [charPoly]
        ring
      rw [halg, norm_neg, norm_div, norm_mul, hnorm]
      have hnum_le : ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ ≤ (|α| + ω ^ 2 + 1) * R' := by
        calc ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖
            ≤ ‖(α : ℂ) * z‖ + ‖(ω ^ 2 : ℂ)‖ := norm_add_le _ _
          _ = |α| * R' + ω ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, norm_pow,
                Complex.norm_real, Real.norm_eq_abs, sq_abs]
          _ ≤ (|α| + ω ^ 2 + 1) * R' := by nlinarith [sq_nonneg ω]
      have hden_ge : R' ^ 3 / 2 ≤ R' * ‖charPoly α ω z‖ := by nlinarith
      calc ‖(α : ℂ) * z + (ω ^ 2 : ℂ)‖ / (R' * ‖charPoly α ω z‖)
          ≤ ((|α| + ω ^ 2 + 1) * R') / (R' ^ 3 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = B / R' ^ 2 := by dsimp [B]; field_simp [hR'_ne]
    · exact le_of_eq (by field_simp [hR'_ne])
  exact sub_eq_zero.mp hsub_zero

private lemma contourKernel_zero_two_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R) :
    contourKernel α ω R 0 2 0 = -(α : ℂ) := by
  have h := contourKernel_ode_zero hR hroots 0 0
  rw [contourKernel_zero_one_zero hR hroots, contourKernel_zero_zero hR hroots 0] at h
  linear_combination h

private lemma contourKernel_succ_two_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R) (m : ℕ) :
    contourKernel α ω R (m + 1) 2 0 = 0 := by
  have h := contourKernel_ode_succ hR hroots m 0 0
  rw [contourKernel_succ_one_zero hR hroots m, contourKernel_zero_zero hR hroots (m + 1),
    contourKernel_zero_zero hR hroots m] at h
  linear_combination h

/-! ### Decomposition of `auxContourLinear` and `auxContourForcing` via `contourKernel` -/

private lemma auxContourLinear_eq_sum_kernel {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (qInit vInit : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    auxContourLinear α ω R qInit vInit k t =
      ∑ j ∈ Finset.range k, (ω ^ 2 : ℂ) ^ j *
        ((((α : ℂ) * contourKernel α ω R j 0 t + contourKernel α ω R j 1 t) *
          (qInit (k - j) : ℂ)) +
          contourKernel α ω R j 0 t * (vInit (k - j) : ℂ)) := by
  rw [auxContourLinear_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set qm : ℂ := (qInit (k - j) : ℂ)
  set vm : ℂ := (vInit (k - j) : ℂ)
  have hc0 := circleIntegrable_const_mul_kernel hR.le hroots ((α : ℂ) * qm + vm) j 0 t
  have hc1 := circleIntegrable_const_mul_kernel hR.le hroots qm j 1 t
  have hcongr : (∮ z in C((0 : ℂ), R),
      resolventPhi α ω z ^ j * resolventTermInit α ω z (qInit (k - j)) (vInit (k - j)) *
        Complex.exp ((t : ℂ) * z)) =
      -(ω ^ 2 : ℂ) ^ j *
        (((α : ℂ) * qm + vm) *
          (∮ z in C((0 : ℂ), R),
            z ^ 0 * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (j + 1)) +
          qm *
          (∮ z in C((0 : ℂ), R),
            z ^ 1 * Complex.exp ((t : ℂ) * z) / charPoly α ω z ^ (j + 1))) := by
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_add hc0 hc1,
      ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hP : charPoly α ω z ≠ 0 := by
      refine charPoly_ne_zero_of_le_norm hroots ?_
      rw [mem_sphere_zero_iff_norm.mp hz]
    rw [resolventPhi_def, resolventTermInit_apply]
    change ((ω ^ 2 : ℂ) / charPoly α ω z) ^ j *
      (-(((α : ℂ) + z) * qm + vm) / charPoly α ω z) * Complex.exp ((t : ℂ) * z) = _
    rw [div_pow, pow_succ]
    simp only [pow_zero, pow_one, one_mul]
    field_simp [hP]
    ring
  rw [hcongr]
  dsimp only [contourKernel]
  ring

private lemma auxContourForcing_eq_conv_kernel {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    {q₀ : ℝ → ℝ} (hq₀ : ContinuousOn q₀ (Ici 0)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    auxContourForcing α ω R q₀ k t =
      (ω ^ 2 : ℂ) ^ k *
        ∫ s in (0 : ℝ)..t, contourKernel α ω R (k - 1) 0 (t - s) * (q₀ s : ℂ) := by
  rw [auxContourForcing_apply]
  let F : ℝ → ℝ → ℂ := fun θ s ↦
    deriv (circleMap 0 R) θ *
      ((resolventPhi α ω (circleMap 0 R θ) ^ (k - 1) / charPoly α ω (circleMap 0 R θ)) *
        (Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) * (q₀ s : ℂ)))
  have hcircle : (∮ z in C((0 : ℂ), R),
      (resolventPhi α ω z ^ (k - 1) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))) *
        laplaceForcing q₀ t z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..t, F θ s := by
    simp only [circleIntegral, smul_eq_mul, laplaceForcing_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [F, charPoly]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hF_cont : ContinuousOn F.uncurry
      (uIcc (0 : ℝ) (2 * Real.pi) ×ˢ uIcc (0 : ℝ) t) := by
    have hd : Continuous (fun p : ℝ × ℝ ↦ deriv (circleMap 0 R) p.1) := by
      have h1 : Continuous (deriv (circleMap 0 R)) := by
        rw [funext (deriv_circleMap 0 R)]
        exact (continuous_circleMap 0 R).mul continuous_const
      exact h1.comp continuous_fst
    have hP_ne : ∀ p : ℝ × ℝ, charPoly α ω (circleMap 0 R p.1) ≠ 0 := fun p ↦ by
      refine charPoly_ne_zero_of_le_norm hroots ?_
      rw [norm_circleMap_zero, abs_of_pos hR]
    have hphi : Continuous (fun p : ℝ × ℝ ↦
        resolventPhi α ω (circleMap 0 R p.1) ^ (k - 1) /
          charPoly α ω (circleMap 0 R p.1)) := by
      have hcP : Continuous (fun p : ℝ × ℝ ↦ charPoly α ω (circleMap 0 R p.1)) :=
        (differentiable_charPoly α ω).continuous.comp
          (continuous_circleMap 0 R |>.comp continuous_fst)
      have hcp : Continuous (fun p : ℝ × ℝ ↦ resolventPhi α ω (circleMap 0 R p.1)) := by
        have heq : (fun p : ℝ × ℝ ↦ resolventPhi α ω (circleMap 0 R p.1)) =
            fun p ↦ (ω ^ 2 : ℂ) / charPoly α ω (circleMap 0 R p.1) := by
          ext p; rw [resolventPhi_def]; rfl
        rw [heq]
        exact continuous_const.div hcP hP_ne
      exact (hcp.pow (k - 1)).div hcP hP_ne
    have hexp : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (((t - p.2 : ℝ) : ℂ) * circleMap 0 R p.1)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
          ((continuous_circleMap 0 R).comp continuous_fst))
    have hq_snd : ContinuousOn (fun p : ℝ × ℝ ↦ (q₀ p.2 : ℂ))
        (uIcc (0 : ℝ) (2 * Real.pi) ×ˢ uIcc (0 : ℝ) t) := by
      refine Complex.continuous_ofReal.comp_continuousOn (hq₀.comp continuousOn_snd ?_)
      intro p hp
      rw [uIcc_of_le ht] at hp
      exact hp.2.1
    exact hd.continuousOn.mul (hphi.continuousOn.mul (hexp.continuousOn.mul hq_snd))
  have hF_int : IntegrableOn F.uncurry (uIoc (0 : ℝ) (2 * Real.pi) ×ˢ uIoc (0 : ℝ) t) :=
    (hF_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hcircle, MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
  have hpull : ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
      (∫ s in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ s) =
      ∫ s in (0 : ℝ)..t, ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ s :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hpull2 : (ω ^ 2 : ℂ) ^ k *
      (∫ s in (0 : ℝ)..t, contourKernel α ω R (k - 1) 0 (t - s) * (q₀ s : ℂ)) =
      ∫ s in (0 : ℝ)..t, (ω ^ 2 : ℂ) ^ k *
        (contourKernel α ω R (k - 1) 0 (t - s) * (q₀ s : ℂ)) :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hpull, hpull2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [contourKernel, circleIntegral, smul_eq_mul, F]
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 R) θ *
        (resolventPhi α ω (circleMap 0 R θ) ^ (k - 1) / charPoly α ω (circleMap 0 R θ) *
          (Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) * (q₀ s : ℂ)))) =
      ((ω ^ 2 : ℂ) ^ (k - 1) * (q₀ s : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 R) θ *
            (circleMap 0 R θ ^ 0 * Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) /
              charPoly α ω (circleMap 0 R θ) ^ k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [resolventPhi_def, div_pow, div_div]
    dsimp only [charPoly]
    rw [← pow_succ, hk_eq, pow_zero, one_mul]
    ring
  rw [hint_eq]
  have hω_pow : (ω ^ 2 : ℂ) * (ω ^ 2 : ℂ) ^ (k - 1) = (ω ^ 2 : ℂ) ^ k := by
    rw [mul_comm, ← pow_succ, hk_eq]
  calc ((ω ^ 2 : ℂ) / (2 * Real.pi * Complex.I)) *
          (((ω ^ 2 : ℂ) ^ (k - 1) * (q₀ s : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 R) θ *
                (circleMap 0 R θ ^ 0 * Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) /
                  charPoly α ω (circleMap 0 R θ) ^ k))
      = ((ω ^ 2 : ℂ) * (ω ^ 2 : ℂ) ^ (k - 1)) *
          (((1 / (2 * Real.pi * Complex.I)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 R) θ *
                (circleMap 0 R θ ^ 0 * Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) /
                  charPoly α ω (circleMap 0 R θ) ^ k)) * (q₀ s : ℂ)) := by ring
    _ = (ω ^ 2 : ℂ) ^ k *
          (((1 / (2 * Real.pi * Complex.I)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 R) θ *
                (circleMap 0 R θ ^ 0 * Complex.exp (((t - s : ℝ) : ℂ) * circleMap 0 R θ) /
                  charPoly α ω (circleMap 0 R θ) ^ k)) * (q₀ s : ℂ)) := by rw [hω_pow]

/-! ### Complex Volterra convolution derivative on `[0, ∞)` -/

private lemma hasDerivWithinAt_complex_conv_Ici {K K' f : ℝ → ℂ}
    (hK : ∀ u, HasDerivAt K (K' u) u) (hK' : Continuous K')
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, K (x - s) * f s)
      (K 0 * f t + ∫ s in (0 : ℝ)..t, K' (t - s) * f s) (Ici 0) t := by
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun u ↦ (hK u).continuousAt
  let H1 : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..t, K (x - s) * f s
  let H2 : ℝ → ℂ := fun x ↦ ∫ s in t..x, K (x - s) * f s
  have hsum_eq : EqOn (fun x ↦ ∫ s in (0 : ℝ)..x, K (x - s) * f s)
      (fun x ↦ H1 x + H2 x) (Ici 0) := by
    intro x hx
    dsimp only [H1, H2]
    have hint1 : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume 0 t :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono
        (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume t x :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono fun s hs ↦ by
        rcases le_total t x with htx | hxt
        · rw [uIcc_of_le htx] at hs; exact le_trans ht hs.1
        · rw [uIcc_of_ge hxt] at hs; exact le_trans hx hs.1).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hH1_deriv : HasDerivWithinAt H1 (∫ s in (0 : ℝ)..t, K' (t - s) * f s) (Ici 0) t := by
    let μ : Measure ℝ := volume.restrict (Ioc 0 t)
    have hH1_eq : H1 = fun x ↦ ∫ s, (K (x - s) * f s) ∂μ := by
      ext x; simp [H1, μ, intervalIntegral.integral_of_le ht]
    rw [hH1_eq, intervalIntegral.integral_of_le ht]
    have hcomp_K' : IsCompact (Icc (-1 : ℝ) (t + 1)) := isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp_K'.exists_bound_of_continuousOn hK'.continuousOn
    let bound : ℝ → ℝ := fun s ↦ M * ‖f s‖
    have hf_int : IntegrableOn f (Icc 0 t) volume :=
      (hf.mono Icc_subset_Ici_self).integrableOn_Icc
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := μ)
      (F := fun x s ↦ K (x - s) * f s)
      (F' := fun x s ↦ K' (x - s) * f s)
      (x₀ := t) (s := Metric.ball t 1) (bound := bound)
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦
        ((((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable)
      ((((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((((hK'.comp (continuous_const.sub continuous_id)).continuousOn.mul
        (hf.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable
      ?_ ?_ ?_
    · exact hparam.2.hasDerivWithinAt
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs x hx ↦ ?_
      have hd : -1 < x - t ∧ x - t < 1 := abs_lt.mp (by simpa [Real.dist_eq] using hx)
      have hmem : x - s ∈ Icc (-1 : ℝ) (t + 1) :=
        ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM (x - s) hmem) (norm_nonneg _)
    · exact (hf_int.norm.const_mul M).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · refine Filter.Eventually.of_forall fun s x _ ↦ ?_
      have hsub : HasDerivAt (fun y : ℝ ↦ y - s) 1 x := (hasDerivAt_id x).sub_const s
      have hc : HasDerivAt (fun y : ℝ ↦ K (y - s)) (K' (x - s)) x :=
        ((hK (x - s)).hasFDerivAt.comp_hasDerivAt x hsub).congr_deriv (one_smul ℝ _)
      exact hasDerivAt_cmul_const (f s) hc
  have hH2_deriv : HasDerivWithinAt H2 (K 0 * f t) (Ici 0) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_prod : ContinuousWithinAt (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * f p.2)
        (univ ×ˢ Ici 0) (t, t) := by
      have h1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ K (p.1 - p.2)) (univ ×ˢ Ici 0) (t, t) :=
        (hK_cont.comp (continuous_fst.sub continuous_snd)).continuousAt.continuousWithinAt
      have h2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ f p.2) (univ ×ˢ Ici 0) (t, t) :=
        (hf t ht).comp continuous_snd.continuousWithinAt (fun p hp ↦ hp.2)
      exact h1.mul h2
    rw [Metric.continuousWithinAt_iff] at hcont_prod
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont_prod (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    have hx0 : 0 ≤ x := hx.1
    have hxne : x ≠ t := hx.2
    have hint : IntervalIntegrable (fun s ↦ K (x - s) * f s) volume t x :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul hf).mono fun s hs ↦ by
        rcases le_total t x with htx | hxt
        · rw [uIcc_of_le htx] at hs; exact le_trans ht hs.1
        · rw [uIcc_of_ge hxt] at hs; exact le_trans hx0 hs.1).intervalIntegrable
    have hH2_t : H2 t = 0 := by simp [H2]
    have hslope : slope H2 t x - K 0 * f t =
        (x - t)⁻¹ • ∫ s in t..x, (K (x - s) * f s - K 0 * f t) := by
      rw [slope_def_module, hH2_t, sub_zero]
      dsimp only [H2]
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub,
        inv_smul_smul₀ (sub_ne_zero.mpr hxne)]
    rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_inv]
    have hbound : ‖∫ s in t..x, (K (x - s) * f s - K 0 * f t)‖ ≤ (ε / 2) * |x - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs0 : s ∈ Ici (0 : ℝ) := by
        rcases le_total t x with htx | hxt
        · rw [uIoc_of_le htx] at hs; exact le_trans ht hs.1.le
        · rw [uIoc_of_ge hxt] at hs; exact le_trans hx0 hs.1.le
      have hp_dist : dist (x, s) (t, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist, ?_⟩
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
      have hval := hδ_bound ⟨ trivial, hs0 ⟩ hp_dist
      rw [dist_eq_norm, sub_self] at hval
      exact hval.le
    have habs_pos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    calc |x - t|⁻¹ * ‖∫ s in t..x, (K (x - s) * f s - K 0 * f t)‖
        ≤ |x - t|⁻¹ * ((ε / 2) * |x - t|) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr habs_pos.le)
      _ = ε / 2 := by field_simp [habs_pos.ne']
      _ < ε := half_lt_self hε
  have htot := (hH1_deriv.add hH2_deriv).congr hsum_eq (hsum_eq ht)
  simpa [add_comm] using htot

/-! ### Main contour representation theorem -/

private noncomputable def linearMode (α ω R : ℝ) (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) : ℂ :=
  ((α : ℂ) * contourKernel α ω R j 0 t + contourKernel α ω R j 1 t) * (q₀ : ℂ) +
    contourKernel α ω R j 0 t * (v₀ : ℂ)

private noncomputable def linearModeDeriv (α ω R : ℝ) (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) : ℂ :=
  ((α : ℂ) * contourKernel α ω R j 1 t + contourKernel α ω R j 2 t) * (q₀ : ℂ) +
    contourKernel α ω R j 1 t * (v₀ : ℂ)

private lemma hasDerivAt_linearMode {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (j : ℕ) (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (linearMode α ω R j q₀ v₀) (linearModeDeriv α ω R j q₀ v₀ t) t := by
  dsimp only [linearMode, linearModeDeriv]
  exact (hasDerivAt_cmul_const (q₀ : ℂ)
    ((hasDerivAt_csmul (α : ℂ) (hasDerivAt_contourKernel hR hroots j 0 t)).add
      (hasDerivAt_contourKernel hR hroots j 1 t))).add
    (hasDerivAt_cmul_const (v₀ : ℂ) (hasDerivAt_contourKernel hR hroots j 0 t))

private lemma hasDerivAt_linearModeDeriv_zero {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (linearModeDeriv α ω R 0 q₀ v₀)
      (-(α : ℂ) * linearModeDeriv α ω R 0 q₀ v₀ t -
        (ω ^ 2 : ℂ) * linearMode α ω R 0 q₀ v₀ t) t := by
  have hd : HasDerivAt (linearModeDeriv α ω R 0 q₀ v₀)
      (((α : ℂ) * contourKernel α ω R 0 2 t + contourKernel α ω R 0 3 t) * (q₀ : ℂ) +
        contourKernel α ω R 0 2 t * (v₀ : ℂ)) t :=
    (hasDerivAt_cmul_const (q₀ : ℂ)
      ((hasDerivAt_csmul (α : ℂ) (hasDerivAt_contourKernel hR hroots 0 1 t)).add
        (hasDerivAt_contourKernel hR hroots 0 2 t))).add
      (hasDerivAt_cmul_const (v₀ : ℂ) (hasDerivAt_contourKernel hR hroots 0 1 t))
  convert hd using 1
  dsimp only [linearMode, linearModeDeriv]
  have h0 := contourKernel_ode_zero hR hroots 0 t
  have h1 := contourKernel_ode_zero hR hroots 1 t
  linear_combination -(q₀ : ℂ) * h1 - ((α : ℂ) * (q₀ : ℂ) + (v₀ : ℂ)) * h0

private lemma hasDerivAt_linearModeDeriv_succ {α ω R : ℝ} (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (m : ℕ) (q₀ v₀ : ℝ) (t : ℝ) :
    HasDerivAt (linearModeDeriv α ω R (m + 1) q₀ v₀)
      (linearMode α ω R m q₀ v₀ t -
        (α : ℂ) * linearModeDeriv α ω R (m + 1) q₀ v₀ t -
        (ω ^ 2 : ℂ) * linearMode α ω R (m + 1) q₀ v₀ t) t := by
  have hd : HasDerivAt (linearModeDeriv α ω R (m + 1) q₀ v₀)
      (((α : ℂ) * contourKernel α ω R (m + 1) 2 t + contourKernel α ω R (m + 1) 3 t) * (q₀ : ℂ) +
        contourKernel α ω R (m + 1) 2 t * (v₀ : ℂ)) t :=
    (hasDerivAt_cmul_const (q₀ : ℂ)
      ((hasDerivAt_csmul (α : ℂ) (hasDerivAt_contourKernel hR hroots (m + 1) 1 t)).add
        (hasDerivAt_contourKernel hR hroots (m + 1) 2 t))).add
      (hasDerivAt_cmul_const (v₀ : ℂ) (hasDerivAt_contourKernel hR hroots (m + 1) 1 t))
  convert hd using 1
  dsimp only [linearMode, linearModeDeriv]
  have h0 := contourKernel_ode_succ hR hroots m 0 t
  have h1 := contourKernel_ode_succ hR hroots m 1 t
  linear_combination -(q₀ : ℂ) * h1 - ((α : ℂ) * (q₀ : ℂ) + (v₀ : ℂ)) * h0

/-- Exact contour-integral decomposition `q_k(t) = q_k^{(L)}(t) + q_k^{(N)}(t)` for any solution
`q` of `IsAuxiliarySolution α ω q` with continuous leader trajectory `q 0` on `[0, ∞)`, whenever
every root of `z^2 + α z + ω^2 = 0` satisfies `‖z‖ < R`. -/
theorem isAuxiliarySolution_eq_contour {α ω R : ℝ} {q : ℕ → ℝ → ℝ}
    (hR : 0 < R)
    (hroots : ∀ z : ℂ, z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 → ‖z‖ < R)
    (hq : IsAuxiliarySolution α ω q) (hq₀ : ContinuousOn (q 0) (Ici 0))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ((q k t : ℝ) : ℂ) =
      auxContourLinear α ω R (fun m ↦ q m 0) (fun m ↦ derivWithin (q m) (Ici 0) 0) k t +
        auxContourForcing α ω R (q 0) k t := by
  let qInit : ℕ → ℝ := fun m ↦ q m 0
  let vInit : ℕ → ℝ := fun m ↦ derivWithin (q m) (Ici 0) 0
  let W : ℕ → ℝ → ℂ := fun m s ↦
    if m = 0 then (q 0 s : ℂ)
    else auxContourLinear α ω R qInit vInit m s + auxContourForcing α ω R (q 0) m s
  let W' : ℕ → ℝ → ℂ := fun m s ↦
    (∑ j ∈ Finset.range m,
      (ω ^ 2 : ℂ) ^ j * linearModeDeriv α ω R j (qInit (m - j)) (vInit (m - j)) s) +
      (ω ^ 2 : ℂ) ^ m *
        ∫ u in (0 : ℝ)..s, contourKernel α ω R (m - 1) 1 (s - u) * (q 0 u : ℂ)
  have hq0_C : ContinuousOn (fun u : ℝ ↦ (q 0 u : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn hq₀
  have hW_ode : ∀ m, 1 ≤ m →
      W m 0 = (qInit m : ℂ) ∧
      W' m 0 = (vInit m : ℂ) ∧
      ∀ s, 0 ≤ s →
        HasDerivWithinAt (W m) (W' m s) (Ici 0) s ∧
        HasDerivWithinAt (W' m)
          ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s) (Ici 0) s := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hW_eq : EqOn (W m) (fun s ↦
        (∑ j ∈ Finset.range m,
          (ω ^ 2 : ℂ) ^ j * linearMode α ω R j (qInit (m - j)) (vInit (m - j)) s) +
          (ω ^ 2 : ℂ) ^ m *
            ∫ u in (0 : ℝ)..s, contourKernel α ω R (m - 1) 0 (s - u) * (q 0 u : ℂ)) (Ici 0) := by
      intro s hs
      simp only [W, hm0, ↓reduceIte]
      rw [auxContourLinear_eq_sum_kernel hR hroots qInit vInit m s,
        auxContourForcing_eq_conv_kernel hR hroots hq₀ hm hs]
      rfl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hWm0 : W (n + 1) 0 = (qInit (n + 1) : ℂ) := by
      rw [hW_eq self_mem_Ici]
      simp only [integral_same, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, linearMode,
        contourKernel_zero_zero hR hroots 0, contourKernel_zero_one_zero hR hroots,
        contourKernel_succ_one_zero hR hroots, contourKernel_zero_zero hR hroots]
      have htail : ∑ i ∈ Finset.range n,
          (ω ^ 2 : ℂ) ^ (i + 1) * (((α : ℂ) * 0 + 0) * (qInit (n + 1 - (i + 1)) : ℂ) +
            0 * (vInit (n + 1 - (i + 1)) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by ring
      rw [htail]
      ring
    have hW'm0 : W' (n + 1) 0 = (vInit (n + 1) : ℂ) := by
      dsimp only [W']
      simp only [integral_same, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, linearModeDeriv,
        contourKernel_zero_one_zero hR hroots, contourKernel_zero_two_zero hR hroots,
        contourKernel_succ_one_zero hR hroots, contourKernel_succ_two_zero hR hroots]
      have htail : ∑ i ∈ Finset.range n,
          (ω ^ 2 : ℂ) ^ (i + 1) * (((α : ℂ) * 0 + 0) * (qInit (n + 1 - (i + 1)) : ℂ) +
            0 * (vInit (n + 1 - (i + 1)) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by ring
      rw [htail]
      ring
    refine ⟨hWm0, hW'm0, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have hlin_d : HasDerivWithinAt
          (fun x ↦ ∑ j ∈ Finset.range (n + 1),
            (ω ^ 2 : ℂ) ^ j * linearMode α ω R j (qInit (n + 1 - j)) (vInit (n + 1 - j)) x)
          (∑ j ∈ Finset.range (n + 1),
            (ω ^ 2 : ℂ) ^ j * linearModeDeriv α ω R j (qInit (n + 1 - j)) (vInit (n + 1 - j)) s)
          (Ici 0) s :=
        HasDerivWithinAt.fun_sum fun j _ ↦
          (hasDerivAt_csmul ((ω ^ 2 : ℂ) ^ j)
            (hasDerivAt_linearMode hR hroots j _ _ s)).hasDerivWithinAt
      have hconv_d := hasDerivWithinAt_csmul ((ω ^ 2 : ℂ) ^ (n + 1))
        (hasDerivWithinAt_complex_conv_Ici
          (fun u ↦ hasDerivAt_contourKernel hR hroots n 0 u)
          (continuous_contourKernel hR hroots n 1) hq0_C hs)
      rw [contourKernel_zero_zero hR hroots n, zero_mul, zero_add] at hconv_d
      have hW_eq' : EqOn (W (n + 1)) (fun r ↦
          (∑ j ∈ Finset.range (n + 1),
            (ω ^ 2 : ℂ) ^ j * linearMode α ω R j (qInit (n + 1 - j)) (vInit (n + 1 - j)) r) +
            (ω ^ 2 : ℂ) ^ (n + 1) *
              ∫ u in (0 : ℝ)..r, contourKernel α ω R n 0 (r - u) * (q 0 u : ℂ)) (Ici 0) :=
        hW_eq
      exact (hlin_d.add hconv_d).congr hW_eq' (hW_eq' hs)
    · cases n with
      | zero =>
        dsimp only [W']
        simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, pow_zero,
          one_mul, Nat.sub_zero, pow_one]
        have hlin2 := (hasDerivAt_linearModeDeriv_zero hR hroots
          (qInit 1) (vInit 1) s).hasDerivWithinAt (s := Ici 0)
        have hconv2 := hasDerivWithinAt_csmul (ω ^ 2 : ℂ)
          (hasDerivWithinAt_complex_conv_Ici
            (fun u ↦ hasDerivAt_contourKernel hR hroots 0 1 u)
            (continuous_contourKernel hR hroots 0 2) hq0_C hs)
        rw [contourKernel_zero_one_zero hR hroots, one_mul] at hconv2
        convert hlin2.add hconv2 using 1
        simp only [W, ↓reduceIte]
        have hW1 := hW_eq hs
        simp only [W, Finset.range_one, Finset.sum_singleton, pow_zero,
          one_mul, Nat.sub_zero, pow_one, Nat.sub_self] at hW1
        rw [hW1]
        have hode_int : (∫ u in (0 : ℝ)..s, contourKernel α ω R 0 2 (s - u) * (q 0 u : ℂ)) +
            (α : ℂ) * (∫ u in (0 : ℝ)..s, contourKernel α ω R 0 1 (s - u) * (q 0 u : ℂ)) +
            (ω ^ 2 : ℂ) * (∫ u in (0 : ℝ)..s, contourKernel α ω R 0 0 (s - u) * (q 0 u : ℂ)) =
            0 := by
          have hi2 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R 0 2 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots 0 2).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          have hi1 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R 0 1 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots 0 1).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          have hi0 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R 0 0 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots 0 0).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add hi2 (hi1.const_mul _),
            ← intervalIntegral.integral_add (hi2.add (hi1.const_mul _)) (hi0.const_mul _)]
          have hzero_fn : (∫ u in (0 : ℝ)..s,
              contourKernel α ω R 0 2 (s - u) * (q 0 u : ℂ) +
                (α : ℂ) * (contourKernel α ω R 0 1 (s - u) * (q 0 u : ℂ)) +
                (ω ^ 2 : ℂ) * (contourKernel α ω R 0 0 (s - u) * (q 0 u : ℂ))) =
              ∫ _ in (0 : ℝ)..s, (0 : ℂ) := by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            have h0 := contourKernel_ode_zero hR hroots 0 (s - u)
            linear_combination (q 0 u : ℂ) * h0
          rw [hzero_fn, intervalIntegral.integral_zero]
        linear_combination -(ω ^ 2 : ℂ) * hode_int
      | succ p =>
        have hW_prev : W (p + 1) s =
            (∑ j ∈ Finset.range (p + 1),
              (ω ^ 2 : ℂ) ^ j * linearMode α ω R j (qInit (p + 1 - j)) (vInit (p + 1 - j)) s) +
              (ω ^ 2 : ℂ) ^ (p + 1) *
                ∫ u in (0 : ℝ)..s, contourKernel α ω R p 0 (s - u) * (q 0 u : ℂ) := by
          simp only [W, Nat.succ_ne_zero, ↓reduceIte,
            auxContourLinear_eq_sum_kernel hR hroots qInit vInit (p + 1) s,
            auxContourForcing_eq_conv_kernel hR hroots hq₀ (Nat.succ_le_succ (Nat.zero_le p)) hs]
          rfl
        have hW'_split : W' (p + 2) = fun x ↦
            linearModeDeriv α ω R 0 (qInit (p + 2)) (vInit (p + 2)) x +
              (∑ i ∈ Finset.range (p + 1),
                (ω ^ 2 : ℂ) ^ (i + 1) *
                  linearModeDeriv α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) x) +
              (ω ^ 2 : ℂ) ^ (p + 2) *
                ∫ u in (0 : ℝ)..x, contourKernel α ω R (p + 1) 1 (x - u) * (q 0 u : ℂ) := by
          ext x
          dsimp only [W']
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hW'_split]
        have hd0 := (hasDerivAt_linearModeDeriv_zero hR hroots
          (qInit (p + 2)) (vInit (p + 2)) s).hasDerivWithinAt (s := Ici 0)
        have hd_sum : HasDerivWithinAt
            (fun x ↦ ∑ i ∈ Finset.range (p + 1),
              (ω ^ 2 : ℂ) ^ (i + 1) *
                linearModeDeriv α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) x)
            (∑ i ∈ Finset.range (p + 1),
              (ω ^ 2 : ℂ) ^ (i + 1) *
                (linearMode α ω R i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                  (α : ℂ) *
                    linearModeDeriv α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                  (ω ^ 2 : ℂ) *
                    linearMode α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s))
            (Ici 0) s :=
          HasDerivWithinAt.fun_sum fun i _ ↦
            (hasDerivAt_csmul ((ω ^ 2 : ℂ) ^ (i + 1))
              (hasDerivAt_linearModeDeriv_succ hR hroots i _ _ s)).hasDerivWithinAt
        have hconv2 := hasDerivWithinAt_csmul ((ω ^ 2 : ℂ) ^ (p + 2))
          (hasDerivWithinAt_complex_conv_Ici
            (fun u ↦ hasDerivAt_contourKernel hR hroots (p + 1) 1 u)
            (continuous_contourKernel hR hroots (p + 1) 2) hq0_C hs)
        rw [contourKernel_succ_one_zero hR hroots p, zero_mul, zero_add] at hconv2
        convert (hd0.add hd_sum).add hconv2 using 1
        have hp_sub : (p + 1).succ - 1 = p + 1 := rfl
        have hp_eq : (p + 1).succ = p + 2 := rfl
        rw [hp_sub, hW_prev, hW_eq hs, hp_eq]
        dsimp only
        have hW_sum_split : (∑ j ∈ Finset.range (p + 2),
            (ω ^ 2 : ℂ) ^ j * linearMode α ω R j (qInit (p + 2 - j)) (vInit (p + 2 - j)) s) =
            linearMode α ω R 0 (qInit (p + 2)) (vInit (p + 2)) s +
              ∑ i ∈ Finset.range (p + 1),
                (ω ^ 2 : ℂ) ^ (i + 1) *
                  linearMode α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hW_sum_split]
        have hode_int : (∫ u in (0 : ℝ)..s, contourKernel α ω R (p + 1) 2 (s - u) * (q 0 u : ℂ)) +
            (α : ℂ) * (∫ u in (0 : ℝ)..s, contourKernel α ω R (p + 1) 1 (s - u) * (q 0 u : ℂ)) +
            (ω ^ 2 : ℂ) *
              (∫ u in (0 : ℝ)..s, contourKernel α ω R (p + 1) 0 (s - u) * (q 0 u : ℂ)) =
            ∫ u in (0 : ℝ)..s, contourKernel α ω R p 0 (s - u) * (q 0 u : ℂ) := by
          have hi2 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R (p + 1) 2 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots (p + 1) 2).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          have hi1 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R (p + 1) 1 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots (p + 1) 1).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          have hi0 : IntervalIntegrable
              (fun u ↦ contourKernel α ω R (p + 1) 0 (s - u) * (q 0 u : ℂ)) volume 0 s :=
            ((((continuous_contourKernel hR hroots (p + 1) 0).comp
              (continuous_const.sub continuous_id)).continuousOn.mul hq0_C).mono
              (by rw [uIcc_of_le hs]; exact fun u hu ↦ hu.1)).intervalIntegrable
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add hi2 (hi1.const_mul _),
            ← intervalIntegral.integral_add (hi2.add (hi1.const_mul _)) (hi0.const_mul _)]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hsucc := contourKernel_ode_succ hR hroots p 0 (s - u)
          linear_combination (q 0 u : ℂ) * hsucc
        have hsum_alg : (∑ i ∈ Finset.range (p + 1),
              (ω ^ 2 : ℂ) ^ (i + 1) *
                (linearMode α ω R i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                  (α : ℂ) *
                    linearModeDeriv α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s -
                  (ω ^ 2 : ℂ) *
                    linearMode α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s)) =
            (ω ^ 2 : ℂ) * (∑ i ∈ Finset.range (p + 1),
                (ω ^ 2 : ℂ) ^ i *
                  linearMode α ω R i (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) -
              (α : ℂ) * (∑ i ∈ Finset.range (p + 1),
                (ω ^ 2 : ℂ) ^ (i + 1) *
                  linearModeDeriv α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) -
              (ω ^ 2 : ℂ) * (∑ i ∈ Finset.range (p + 1),
                (ω ^ 2 : ℂ) ^ (i + 1) *
                  linearMode α ω R (i + 1) (qInit (p + 1 - i)) (vInit (p + 1 - i)) s) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ]
          ring
        rw [hsum_alg]
        have hpow_p2 : (ω ^ 2 : ℂ) ^ (p + 2) = (ω ^ 2 : ℂ) * (ω ^ 2 : ℂ) ^ (p + 1) := by
          rw [pow_succ']
        simp only [show p + 2 - 1 = p + 1 by omega]
        linear_combination -(ω ^ 2 : ℂ) ^ (p + 2) * hode_int +
          ((∫ u in (0 : ℝ)..s, contourKernel α ω R p 0 (s - u) * (q 0 u : ℂ)) * hpow_p2)
  -- Project `W` onto real and imaginary parts and conclude by `auxiliarySolution_unique`
  let Wre : ℕ → ℝ → ℝ := fun m s ↦ (W m s).re
  let Wim : ℕ → ℝ → ℝ := fun m s ↦ (W m s).im
  have hWre_aux : IsAuxiliarySolution α ω Wre := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd_re : EqOn (derivWithin (Wre m) (Ici 0)) (fun r ↦ (W' m r).re) (Ici 0) := by
      intro r hr
      have h1 : HasDerivWithinAt (Wre m) (W' m r).re (Ici 0) r :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r ((hW_ode m hm).2.2 r hr).1
      exact h1.derivWithin (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd_re hs]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).1
    · have h2 : HasDerivWithinAt (fun r ↦ (W' m r).re)
          ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).re (Ici 0) s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).2
      have hre_val : ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).re =
          ω ^ 2 * Wre (m - 1) s - α * derivWithin (Wre m) (Ici 0) s - ω ^ 2 * Wre m s := by
        rw [hd_re hs]
        dsimp only [Wre]
        simp [sq]
      rw [hre_val] at h2
      exact h2.congr hd_re (hd_re hs)
  have hWim_aux : IsAuxiliarySolution α ω Wim := by
    refine isAuxiliarySolution_def.mpr fun m hm ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd_im : EqOn (derivWithin (Wim m) (Ici 0)) (fun r ↦ (W' m r).im) (Ici 0) := by
      intro r hr
      have h1 : HasDerivWithinAt (Wim m) (W' m r).im (Ici 0) r :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r ((hW_ode m hm).2.2 r hr).1
      exact h1.derivWithin (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd_im hs]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).1
    · have h2 : HasDerivWithinAt (fun r ↦ (W' m r).im)
          ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).im (Ici 0) s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s ((hW_ode m hm).2.2 s hs).2
      have him_val : ((ω ^ 2 : ℂ) * W (m - 1) s - (α : ℂ) * W' m s - (ω ^ 2 : ℂ) * W m s).im =
          ω ^ 2 * Wim (m - 1) s - α * derivWithin (Wim m) (Ici 0) s - ω ^ 2 * Wim m s := by
        rw [hd_im hs]
        dsimp only [Wim]
        simp [sq]
      rw [him_val] at h2
      exact h2.congr hd_im (hd_im hs)
  have hzero_aux : IsAuxiliarySolution α ω (fun _ _ ↦ (0 : ℝ)) := by
    refine isAuxiliarySolution_def.mpr fun m _ ↦ isSecondOrderSol_def.mpr fun s hs ↦ ?_
    have hd0 : EqOn (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0)) (fun _ ↦ 0) (Ici 0) :=
      fun r hr ↦ (hasDerivWithinAt_const r (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r hr)
    refine ⟨?_, ?_⟩
    · rw [hd0 hs]; exact hasDerivWithinAt_const s (Ici 0) (0 : ℝ)
    · rw [hd0 hs]; simpa using (hasDerivWithinAt_const s (Ici 0) (0 : ℝ)).congr hd0 (hd0 hs)
  have hre_eq : Wre k t = q k t := by
    refine auxiliarySolution_unique hWre_aux hq (fun s _ ↦ by simp [Wre, W]) (fun m hm ↦ ?_) k t ht
    have hd1 : HasDerivWithinAt (Wre m) (W' m 0).re (Ici 0) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 ((hW_ode m hm).2.2 0 le_rfl).1
    refine ⟨?_, ?_⟩
    · simp [Wre, (hW_ode m hm).1, qInit]
    · rw [hd1.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), (hW_ode m hm).2.1]
      simp [vInit]
  have him_eq : Wim k t = 0 := by
    refine auxiliarySolution_unique hWim_aux hzero_aux (fun s _ ↦ by simp [Wim, W])
      (fun m hm ↦ ?_) k t ht
    have hd1 : HasDerivWithinAt (Wim m) (W' m 0).im (Ici 0) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 ((hW_ode m hm).2.2 0 le_rfl).1
    have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    refine ⟨?_, ?_⟩
    · simp [Wim, (hW_ode m hm).1]
    · rw [hd1.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), (hW_ode m hm).2.1, hd0]
      simp
  have hk0 : k ≠ 0 := by omega
  have hW_val : W k t =
      auxContourLinear α ω R qInit vInit k t + auxContourForcing α ω R (q 0) k t := by
    simp [W, hk0]
  rw [← hW_val]
  exact Complex.ext (by simpa [Wre] using hre_eq.symm) (by simpa [Wim] using him_eq.symm)

end Papers.arxiv_1512_08185
