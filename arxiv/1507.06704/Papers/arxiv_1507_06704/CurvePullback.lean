module
/-
Source paper attribution (adapted work):
* Original work: "Wavefront sets of convolutions of distributions with (weighted) line integral
  distributions" by Brian Sherson, arXiv:1507.06704 (v1, 2015),
  https://arxiv.org/abs/1507.06704
* Copyright © 2015 Brian Sherson. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer of warranties: Provided "as is" without warranties of any kind (CC BY 4.0, Section 5).
* Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
* Non-endorsement notice: Nothing herein implies endorsement by the original author or licensor.
-/

public import PaperLib.Analysis.Microlocal.Pullback.WaveFrontSet

import PaperLib.Analysis.Microlocal.Pullback.Basic
import PaperLib.Analysis.Microlocal.Pullback.Hormander
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Curve Shift Pullback `χ^* w = w(x - γ(y))` and Cotangent Wavefront Equality

This module formalizes the Hörmander pullback geometry for the curve-shift map
`χ(x, y) = x - γ(y)` and section maps `ψ_{y₀}(x) = (x + γ(y₀), y₀)` from Section 2 of
Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
distributions* (`arXiv:1507.06704v1`).

## Main declarations

* `Distribution.curveDomain`, `Distribution.curveShift`, `Distribution.curvePullback`:
  pullback `χ^* w` along `χ(x, y) = x - γ(y)` on `E × (-ε, ∞)`, together with
  `Distribution.normalSet_curveShift_eq_empty`, `Distribution.mem_cotangentPullback_curveShift_iff`,
  and `Distribution.complexPairing_curvePullback_eq`.
* `Distribution.curveSection`, `Distribution.pullback_curveSection_curvePullback`,
  `Distribution.waveFrontSet_curvePullback_eq`: exact cotangent pullback characterization
  `(curvePullback ε hγ w).waveFrontSet = cotangentPullback (curveShift γ) (curveDomain ε)
  w.waveFrontSet`.

## Source correspondence

* `convolution-curve-integrals.tex` (`arXiv:1507.06704v1`):
  * Definition 2.1 (`\label{thm:curveintegral}`, lines 24–44): `Distribution.curveDomain`,
    `Distribution.curveShift`, `Distribution.curvePullback`
  * Theorem 2.2 proof (`\label{eq:WF1}`, `\label{eq:WF2}`, `\label{eq:WF2-pullback}`,
    lines 80–147): `Distribution.normalSet_curveShift_eq_empty`,
    `Distribution.mem_cotangentPullback_curveShift_iff`,
    `Distribution.pullback_curveSection_curvePullback`,
    `Distribution.waveFrontSet_subset_cotangentPullback_curveSection`,
    `Distribution.waveFrontSet_curvePullback_eq`
-/

public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace WithLp
open Distribution TestFunction
open scoped ContDiff Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology
  Convolution Pointwise

namespace Distribution

section CurvePullbackGeom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a curve smooth on `Set.Ioi (-ε)` to a globally smooth map `ℝ → E` agreeing with `γ`
on a compact subset `K ⊆ Set.Ioi (-ε)`. -/
theorem exists_smooth_extension_on_Ioi {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {K : Set ℝ} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ Set.Ioi (-ε)) :
    ∃ γ_ext : ℝ → E, ContDiff ℝ ∞ γ_ext ∧ ∀ y ∈ K, γ_ext y = γ y := by
  obtain ⟨η, hη_cd, -, hη_one, -, hη_supp⟩ := hK_cpt.exists_contDiff_cutoff isOpen_Ioi hK_sub
  let γ_ext : ℝ → E := fun y ↦ if y ∈ Set.Ioi (-ε) then η y • γ y else 0
  refine ⟨γ_ext, contDiff_iff_contDiffAt.mpr fun y₀ ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hy₀ : y₀ ∈ tsupport η
    · have hy₀ε : y₀ ∈ Set.Ioi (-ε) := hη_supp hy₀
      refine ((hη_cd.contDiffOn.smul hγ).contDiffAt
        (isOpen_Ioi.mem_nhds hy₀ε)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hy₀ε] with y hy
      dsimp only [γ_ext]
      split_ifs with h
      · rfl
      · exact absurd hy h
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy₀] with y hy
      have hy0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
      by_cases hyε : y ∈ Set.Ioi (-ε) <;> simp [γ_ext, hy0]
  · have hyε : y ∈ Set.Ioi (-ε) := hK_sub hy
    have hy1 : η y = 1 := interior_subset (hη_one hy)
    dsimp only [γ_ext]
    simp only [hyε, ↓reduceIte, hy1, one_smul]

/-- Open domain `E × (-ε, ∞)` in `WithLp 2 (E × ℝ)` on which `(x, y) ↦ x - γ y` is defined. -/
def curveDomain (ε : ℝ) : Opens (WithLp 2 (E × ℝ)) :=
  ⟨ofLp ⁻¹' (Set.univ ×ˢ Set.Ioi (-ε)),
    (isOpen_univ.prod isOpen_Ioi).preimage (prod_continuous_ofLp 2 E ℝ)⟩

omit [NormedSpace ℝ E] in
@[simp, grind =] theorem mem_curveDomain {ε : ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ curveDomain (E := E) ε ↔ -ε < p.snd := by
  simp [curveDomain]

/-- Curve shift map `χ(x, y) = x - γ y` on `WithLp 2 (E × ℝ)`. -/
@[expose] def curveShift (γ : ℝ → E) (p : WithLp 2 (E × ℝ)) : E := p.fst - γ p.snd

omit [NormedSpace ℝ E] in
@[simp, grind =] theorem curveShift_apply (γ : ℝ → E) (p : WithLp 2 (E × ℝ)) :
    curveShift γ p = p.fst - γ p.snd := rfl

theorem contDiffOn_curveShift {ε : ℝ} {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) :
    ContDiffOn ℝ ∞ (curveShift γ) (curveDomain (E := E) ε) :=
  (fstL 2 ℝ E ℝ).contDiff.contDiffOn.sub
    (hγ.comp (sndL 2 ℝ E ℝ).contDiff.contDiffOn fun _ hp ↦ (mem_curveDomain.mp hp))

omit [NormedSpace ℝ E] in
theorem mapsTo_curveShift (ε : ℝ) (γ : ℝ → E) :
    MapsTo (curveShift γ) (curveDomain (E := E) ε) (⊤ : Opens E) :=
  fun _ _ ↦ trivial

theorem hasFDerivAt_curveShift {ε : ℝ} {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ curveDomain (E := E) ε) :
    HasFDerivAt (curveShift γ)
      ((fstL 2 ℝ E ℝ) - (sndL 2 ℝ E ℝ).smulRight (deriv γ p.snd))
      p := by
  have hp2 : p.snd ∈ Set.Ioi (-ε) := mem_curveDomain.mp hp
  have hγ_diff : DifferentiableAt ℝ γ p.snd :=
    (hγ.differentiableOn (by simp) p.snd hp2).differentiableAt (isOpen_Ioi.mem_nhds hp2)
  have hγ_fderiv : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ p.snd)) p.snd :=
    hγ_diff.hasDerivAt.hasFDerivAt
  have h_lin : (fstL 2 ℝ E ℝ) - (sndL 2 ℝ E ℝ).smulRight (deriv γ p.snd) =
      (fstL 2 ℝ E ℝ) - ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ p.snd)).comp (sndL 2 ℝ E ℝ) := by
    ext q; simp
  rw [h_lin]
  exact (fstL 2 ℝ E ℝ).hasFDerivAt.sub (hγ_fderiv.comp p (sndL 2 ℝ E ℝ).hasFDerivAt)

theorem fderiv_curveShift_apply {ε : ℝ} {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ curveDomain (E := E) ε) (q : WithLp 2 (E × ℝ)) :
    fderiv ℝ (curveShift γ) p q = q.fst - q.snd • deriv γ p.snd := by
  rw [(hasFDerivAt_curveShift hγ hp).fderiv]; simp

end CurvePullbackGeom

section CurvePullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem adjoint_fderiv_curveShift {ε : ℝ} {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ curveDomain (E := E) ε) (ξ : E) :
    ContinuousLinearMap.adjoint (fderiv ℝ (curveShift γ) p) ξ =
      toLp 2 (ξ, -⟪deriv γ p.snd, ξ⟫_ℝ) := by
  suffices h : ⟪ContinuousLinearMap.adjoint (fderiv ℝ (curveShift γ) p) ξ -
      toLp 2 (ξ, -⟪deriv γ p.snd, ξ⟫_ℝ),
      ContinuousLinearMap.adjoint (fderiv ℝ (curveShift γ) p) ξ -
      toLp 2 (ξ, -⟪deriv γ p.snd, ξ⟫_ℝ)⟫_ℝ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp h)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    fderiv_curveShift_apply hγ hp, fderiv_curveShift_apply hγ hp]
  simp only [WithLp.prod_inner_apply, real_inner_smul_right, inner_sub_right]
  dsimp only [WithLp.fst, WithLp.snd, ofLp_toLp, RCLike.inner_apply, conj_trivial]
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm (x := deriv γ p.ofLp.2) (y := ξ)]
  ring

/-- The normal set of `curveShift γ` on `curveDomain ε` is empty, so `curvePullback` is
unconditionally well-defined for every distribution `w`. -/
theorem normalSet_curveShift_eq_empty {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) :
    normalSet (curveShift γ) (curveDomain (E := E) ε) = ∅ := by
  ext ⟨y, ξ⟩
  simp only [mem_normalSet_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hξ p hp _ hadj
  rw [adjoint_fderiv_curveShift hγ hp] at hadj
  exact hξ (congrArg WithLp.fst hadj)

/-- Characterization of the cotangent pullback `χ^* Λ` for `χ(x, y) = x - γ y` (Eq. (3),
`\label{eq:WF1}`). -/
theorem mem_cotangentPullback_curveShift_iff {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {Λ : Set (E × E)}
    {p ζ : WithLp 2 (E × ℝ)} :
    (p, ζ) ∈ cotangentPullback (curveShift γ) (curveDomain (E := E) ε) Λ ↔
      p ∈ curveDomain (E := E) ε ∧ (p.fst - γ p.snd, ζ.fst) ∈ Λ ∧
        ζ.snd = -⟪deriv γ p.snd, ζ.fst⟫_ℝ := by
  rw [mem_cotangentPullback_iff]
  refine ⟨fun ⟨hp, ξ, hξΛ, hadj⟩ ↦ ?_, fun ⟨hp, hζΛ, hζ2⟩ ↦ ?_⟩
  · rw [adjoint_fderiv_curveShift hγ hp] at hadj
    have h1 : ξ = ζ.fst := congrArg WithLp.fst hadj
    have h2 : -⟪deriv γ p.snd, ξ⟫_ℝ = ζ.snd := congrArg WithLp.snd hadj
    subst h1
    exact ⟨hp, hξΛ, h2.symm⟩
  · refine ⟨hp, ζ.fst, hζΛ, ?_⟩
    rw [adjoint_fderiv_curveShift hγ hp]
    exact WithLp.ofLp_injective (p := 2) (Prod.ext rfl (by simp [hζ2]))

private def stdBump {F : Type*} [NormedAddCommGroup F] (n : ℕ) : ContDiffBump (0 : F) :=
  ⟨(1 / 2 : ℝ) ^ (n + 2), (1 / 2 : ℝ) ^ (n + 1), by positivity,
    pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)⟩

private lemma tendsto_stdBump_rOut {F : Type*} [NormedAddCommGroup F] :
    Tendsto (fun n ↦ (stdBump (F := F) n).rOut) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  exact h0.comp (tendsto_add_atTop_nat 1)

variable [MeasurableSpace E] [BorelSpace E]

/-- Pullback `χ^* w = w(x - γ(y))` of `w : 𝓓'((⊤ : Opens E), ℂ)` along `(x, y) ↦ x - γ y`
on `curveDomain ε = E × (-ε, ∞)`. -/
def curvePullback (ε : ℝ) {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'(curveDomain (E := E) ε, ℂ) :=
  pullback (contDiffOn_curveShift hγ) (mapsTo_curveShift ε γ) w
    (by rw [normalSet_curveShift_eq_empty hγ]; exact empty_disjoint _)

/-- Upper wavefront bound `WF(χ^* w) ⊆ χ^* WF(w)` for `χ(x, y) = x - γ y`. -/
theorem waveFrontSet_curvePullback_subset {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    (curvePullback ε hγ w).waveFrontSet ⊆
      cotangentPullback (curveShift γ) (curveDomain (E := E) ε) w.waveFrontSet :=
  waveFrontSet_pullback_subset (contDiffOn_curveShift hγ) (mapsTo_curveShift ε γ) w
    (by rw [normalSet_curveShift_eq_empty hγ]; exact empty_disjoint _)

/-- Every wavefront covector `(ξ, η)` of `curvePullback ε hγ w` has nonzero spatial component
`ξ ≠ 0`. -/
theorem fst_ne_zero_of_mem_waveFrontSet_curvePullback {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    {p ζ : WithLp 2 (E × ℝ)} (hp : (p, ζ) ∈ (curvePullback ε hγ w).waveFrontSet) :
    ζ.fst ≠ 0 := by
  have hcot := (mem_cotangentPullback_curveShift_iff hγ).mp
    (waveFrontSet_curvePullback_subset hγ w hp)
  exact (mem_waveFrontSet_iff.mp hcot.2.1).2.1

/-- Fiber-averaged test function `z ↦ ∫ y : ℝ, Φ (toLp 2 (z + γ y, y))` associated to
`Φ : 𝓓(curveDomain ε, F)`. -/
def curveAvgTestFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    (Φ : 𝓓(curveDomain (E := E) ε, F)) : 𝓓((⊤ : Opens E), F) where
  toFun z := ∫ y : ℝ, Φ (toLp 2 (z + γ y, y))
  contDiff' := by
    have hK_cpt : IsCompact (tsupport (Φ : WithLp 2 (E × ℝ) → F)) := Φ.hasCompactSupport.isCompact
    have hKy_cpt : IsCompact (WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → F)) :=
      hK_cpt.image (sndL 2 ℝ E ℝ).continuous
    have hKy_sub : WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → F) ⊆ Set.Ioi (-ε) := by
      rintro _ ⟨p, hp, rfl⟩; exact mem_curveDomain.mp (Φ.tsupport_subset hp)
    obtain ⟨η, hη_cd, -, hη_one, hη_cpt, hη_supp⟩ :=
      hKy_cpt.exists_contDiff_cutoff isOpen_Ioi hKy_sub
    obtain ⟨γ_ext, hγ_ext, hγ_eq⟩ :=
      exists_smooth_extension_on_Ioi hγ hη_cpt.isCompact hη_supp
    have h_eq (z : E) :
        (∫ y : ℝ, Φ (toLp 2 (z + γ y, y))) =
          ∫ y in tsupport η, η y • Φ (toLp 2 (z + γ_ext y, y)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      by_cases hy_supp : y ∈ support η
      · rw [hγ_eq y (subset_tsupport _ hy_supp)]
        by_cases hyΦ : toLp 2 (z + γ y, y) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → F)
        · have hy1 : η y = 1 := interior_subset (hη_one ⟨toLp 2 (z + γ y, y), hyΦ, rfl⟩)
          rw [hy1, one_smul]
        · simp [image_eq_zero_of_notMem_tsupport hyΦ]
      · have hy0 : η y = 0 := notMem_support.mp hy_supp
        by_cases hyΦ : toLp 2 (z + γ y, y) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → F)
        · have hy1 : η y = 1 := interior_subset (hη_one ⟨toLp 2 (z + γ y, y), hyΦ, rfl⟩)
          linarith
        · simp [hy0, image_eq_zero_of_notMem_tsupport hyΦ]
    have hF_cd : ContDiff ℝ ∞
        (Function.uncurry fun (z : E) (y : ℝ) ↦ η y • Φ (toLp 2 (z + γ_ext y, y))) :=
      (hη_cd.comp contDiff_snd).smul
        (Φ.contDiff.comp ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
          ((contDiff_fst.add (hγ_ext.comp contDiff_snd)).prodMk contDiff_snd)))
    have hcd : ContDiff ℝ ∞
        (fun z : E ↦ ∫ y in tsupport η, η y • Φ (toLp 2 (z + γ_ext y, y))) :=
      ContDiff.parametric_integral (μ := volume) hη_cpt.isCompact Subset.rfl
        hη_cpt.isCompact.measure_lt_top.ne hF_cd
    exact contDiff_iff_contDiffAt.mpr fun z ↦
      hcd.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ h_eq w)
  hasCompactSupport' := by
    have hK_cpt : IsCompact (tsupport (Φ : WithLp 2 (E × ℝ) → F)) := Φ.hasCompactSupport.isCompact
    have hKx_cpt : IsCompact (WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → F)) :=
      hK_cpt.image (fstL 2 ℝ E ℝ).continuous
    have hKy_cpt : IsCompact (WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → F)) :=
      hK_cpt.image (sndL 2 ℝ E ℝ).continuous
    have hKy_sub : WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → F) ⊆ Set.Ioi (-ε) := by
      rintro _ ⟨p, hp, rfl⟩; exact (Φ.tsupport_subset hp).2
    let Kz : Set E :=
      (fun q : E × E ↦ q.1 - q.2) '' ((WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → F)) ×ˢ
        (γ '' (WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → F))))
    have hKz_cpt : IsCompact Kz :=
      (hKx_cpt.prod (hKy_cpt.image_of_continuousOn (hγ.continuousOn.mono hKy_sub))).image
        (continuous_fst.sub continuous_snd)
    refine HasCompactSupport.of_support_subset_isCompact hKz_cpt fun z hz ↦ ?_
    by_contra hzKz
    apply hz
    have hzero : ∀ y : ℝ, Φ (toLp 2 (z + γ y, y)) = 0 := fun y ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hzKz ?_
      refine ⟨(z + γ y, γ y), ⟨⟨toLp 2 (z + γ y, y), hmem, rfl⟩,
        ⟨y, ⟨toLp 2 (z + γ y, y), hmem, rfl⟩, rfl⟩⟩, ?_⟩
      simp
    simp [hzero]
  tsupport_subset' := fun _ _ ↦ trivial

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem curveAvgTestFunction_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (Φ : 𝓓(curveDomain (E := E) ε, F)) (z : E) :
    curveAvgTestFunction hγ Φ z = ∫ y : ℝ, Φ (toLp 2 (z + γ y, y)) := by
  dsimp [curveAvgTestFunction]; rfl

/-- Exact pairing formula `⟨χ^* w, Φ⟩ = ⟨w, z ↦ ∫ y, Φ (toLp 2 (z + γ y, y))⟩`. -/
theorem complexPairing_curvePullback_eq {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ))
    (Φ : 𝓓(curveDomain (E := E) ε, ℂ)) :
    (curvePullback ε hγ w).complexPairing Φ =
      w.complexPairing (curveAvgTestFunction hγ Φ) := by
  let ψ := curveAvgTestFunction hγ Φ
  have h1 := tendsto_complexPairing_pullback_mollifier (contDiffOn_curveShift hγ)
    (mapsTo_curveShift ε γ) w (by rw [normalSet_curveShift_eq_empty hγ]; exact empty_disjoint _)
    Φ (tendsto_stdBump_rOut (F := E))
  have hsub : ∀ n : ℕ, closedBall (0 : E) (stdBump (F := E) n).rOut + tsupport (ψ : E → ℂ) ⊆
      ((⊤ : Opens E) : Set E) := fun _ _ _ ↦ trivial
  have hKy_cpt : IsCompact (WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → ℂ)) :=
    Φ.hasCompactSupport.isCompact.image (sndL 2 ℝ E ℝ).continuous
  have hKy_sub : WithLp.snd '' tsupport (Φ : WithLp 2 (E × ℝ) → ℂ) ⊆ Set.Ioi (-ε) := by
    rintro _ ⟨p, hp, rfl⟩; exact (Φ.tsupport_subset hp).2
  obtain ⟨γ_ext, hγ_ext, hγ_eq⟩ := exists_smooth_extension_on_Ioi hγ hKy_cpt hKy_sub
  have h2 : Tendsto (fun n : ℕ ↦
      ∫ z : E, ψ z * w.translatePairing (bumpTestFunction (stdBump n)) z) atTop
      (𝓝 (w.complexPairing ψ)) := by
    have hm := (w.complexPairing.continuous.tendsto ψ).comp
      (TestFunction.tendsto_mollify ψ volume (tendsto_stdBump_rOut (F := E)) hsub)
    refine hm.congr fun n ↦ ?_
    let ψ_re : 𝓓((⊤ : Opens E), ℝ) := postcompCLM (𝕜 := ℝ) Complex.reCLM ψ
    let ψ_im : 𝓓((⊤ : Opens E), ℝ) := postcompCLM (𝕜 := ℝ) Complex.imCLM ψ
    have hsub_re : closedBall (0 : E) (stdBump (F := E) n).rOut + tsupport (ψ_re : E → ℝ) ⊆
        ((⊤ : Opens E) : Set E) := fun _ _ ↦ trivial
    have hsub_im : closedBall (0 : E) (stdBump (F := E) n).rOut + tsupport (ψ_im : E → ℝ) ⊆
        ((⊤ : Opens E) : Set E) := fun _ _ ↦ trivial
    have hre_eq : (postcompCLM (𝕜 := ℝ) Complex.reCLM
        (mollify ψ volume (stdBump n) (hsub n))) = mollify ψ_re volume (stdBump n) hsub_re := by
      ext z
      change Complex.reCLM ((⇑(mollify ψ volume (stdBump n) (hsub n))) z) =
        (⇑(mollify ψ_re volume (stdBump n) hsub_re)) z
      rw [TestFunction.coe_mollify, TestFunction.coe_mollify]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
      have hint_re : Integrable (fun t : E ↦ (stdBump n).normed volume t • ψ (z - t)) volume :=
        ((stdBump n).continuous_normed.smul
          (ψ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (stdBump n).hasCompactSupport_normed.smul_right
      rw [← Complex.reCLM.integral_comp_comm hint_re]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [ψ_re, Complex.reCLM_apply]
    have him_eq : (postcompCLM (𝕜 := ℝ) Complex.imCLM
        (mollify ψ volume (stdBump n) (hsub n))) = mollify ψ_im volume (stdBump n) hsub_im := by
      ext z
      change Complex.imCLM ((⇑(mollify ψ volume (stdBump n) (hsub n))) z) =
        (⇑(mollify ψ_im volume (stdBump n) hsub_im)) z
      rw [TestFunction.coe_mollify, TestFunction.coe_mollify]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
      have hint_im : Integrable (fun t : E ↦ (stdBump n).normed volume t • ψ (z - t)) volume :=
        ((stdBump n).continuous_normed.smul
          (ψ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (stdBump n).hasCompactSupport_normed.smul_right
      rw [← Complex.imCLM.integral_comp_comm hint_im]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [ψ_im, Complex.imCLM_apply]
    have hmoll_conv (χ : 𝓓((⊤ : Opens E), ℝ)) :
        ⇑(mollify χ volume (stdBump n) (fun _ _ ↦ trivial)) =
          ⇑χ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑(bumpTestFunction (stdBump n)) := by
      have h0 : ⇑(mollify χ volume (stdBump n) (fun _ _ ↦ trivial)) =
          (stdBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑χ :=
        TestFunction.coe_mollify χ volume (stdBump n) (fun _ _ ↦ trivial)
      rw [h0]
      ext z
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
      rw [← integral_sub_left_eq_self (fun t : E ↦
        χ t • bumpTestFunction (stdBump n) (z - t)) volume z]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [bumpTestFunction_apply, mul_comm]
    dsimp only [Function.comp_apply]
    rw [w.complexPairing_apply, hre_eq, him_eq,
      w.apply_eq_integral_smul_translatePairing (bumpTestFunction (stdBump n))
        (ψ_re.continuous.integrable_of_hasCompactSupport ψ_re.hasCompactSupport)
        ψ_re.hasCompactSupport (fun _ _ _ _ ↦ trivial) (hmoll_conv ψ_re),
      w.apply_eq_integral_smul_translatePairing (bumpTestFunction (stdBump n))
        (ψ_im.continuous.integrable_of_hasCompactSupport ψ_im.hasCompactSupport)
        ψ_im.hasCompactSupport (fun _ _ _ _ ↦ trivial) (hmoll_conv ψ_im)]
    have hg_cont : Continuous (w.translatePairing (bumpTestFunction (stdBump n))) :=
      continuousOn_univ.mp
        ((w.contDiffOn_translatePairing (bumpTestFunction (stdBump n))).continuousOn.mono
          fun _ _ _ _ ↦ trivial)
    have hi_re : Integrable (fun z : E ↦
        ψ_re z • w.translatePairing (bumpTestFunction (stdBump n)) z) volume :=
      (ψ_re.continuous.smul hg_cont).integrable_of_hasCompactSupport
        ψ_re.hasCompactSupport.smul_right
    have hi_im : Integrable (fun z : E ↦
        ψ_im z • w.translatePairing (bumpTestFunction (stdBump n)) z) volume :=
      (ψ_im.continuous.smul hg_cont).integrable_of_hasCompactSupport
        ψ_im.hasCompactSupport.smul_right
    rw [← integral_const_mul, ← integral_add hi_re (hi_im.const_mul Complex.I)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [ψ_re, ψ_im, postcompCLM_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply]
    rw [Complex.real_smul, Complex.real_smul]
    calc ((ψ z).re : ℂ) * w.translatePairing (bumpTestFunction (stdBump n)) z +
          Complex.I * (((ψ z).im : ℂ) * w.translatePairing (bumpTestFunction (stdBump n)) z)
        = (((ψ z).re : ℂ) + (ψ z).im * Complex.I) *
            w.translatePairing (bumpTestFunction (stdBump n)) z := by ring
      _ = ψ z * w.translatePairing (bumpTestFunction (stdBump n)) z := by
            rw [Complex.re_add_im]
  have hofLp_emb : MeasurableEmbedding (@ofLp 2 (E × ℝ)) :=
    (prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.measurableEmbedding
  have heq : ∀ n : ℕ,
      (∫ p : WithLp 2 (E × ℝ),
        Φ p * w.translatePairing (bumpTestFunction (stdBump n)) (curveShift γ p)) =
        ∫ z : E, ψ z * w.translatePairing (bumpTestFunction (stdBump n)) z := by
    intro n
    let g : E → ℂ := w.translatePairing (bumpTestFunction (stdBump n))
    have hg_cont : Continuous g :=
      continuousOn_univ.mp
        ((w.contDiffOn_translatePairing (bumpTestFunction (stdBump n))).continuousOn.mono
          fun _ _ _ _ ↦ trivial)
    have hΦ_eq : ∀ p : WithLp 2 (E × ℝ),
        Φ p * g (curveShift γ p) = Φ p * g (p.fst - γ_ext p.snd) := fun p ↦ by
      by_cases hp : p ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℂ)
      · rw [curveShift_apply, hγ_eq p.snd ⟨p, hp, rfl⟩]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    have hΦ_shift : ∀ q : ℝ × E,
        Φ (toLp 2 (q.2 + γ q.1, q.1)) = Φ (toLp 2 (q.2 + γ_ext q.1, q.1)) := fun q ↦ by
      by_cases h1 : toLp 2 (q.2 + γ q.1, q.1) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℂ)
      · rw [hγ_eq q.1 ⟨_, h1, rfl⟩]
      · by_cases h2 : toLp 2 (q.2 + γ_ext q.1, q.1) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℂ)
        · have h2' := h2
          rw [hγ_eq q.1 ⟨_, h2, rfl⟩] at h2'
          exact absurd h2' h1
        · rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
    have hint_prod : Integrable (fun q : E × ℝ ↦ Φ (toLp 2 q) * g (q.1 - γ_ext q.2))
        (volume.prod volume) :=
      ((Φ.continuous.comp (prod_continuous_toLp 2 E ℝ)).mul (hg_cont.comp (continuous_fst.sub
        (hγ_ext.continuous.comp continuous_snd)))).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.comp_homeomorph
          (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph).mul_right
    change (∫ p : WithLp 2 (E × ℝ), Φ p * g (curveShift γ p)) =
      ∫ z : E, ψ z * g z
    simp_rw [hΦ_eq]
    have h_ofLp : (∫ p : WithLp 2 (E × ℝ), Φ p * g (p.fst - γ_ext p.snd)) =
        ∫ p : WithLp 2 (E × ℝ), Φ (toLp 2 p.ofLp) * g (p.ofLp.1 - γ_ext p.ofLp.2) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by simp)
    have h_eq_prod :
        (∫ p : WithLp 2 (E × ℝ), Φ (toLp 2 p.ofLp) * g (p.ofLp.1 - γ_ext p.ofLp.2)) =
          ∫ q : E × ℝ, Φ (toLp 2 q) * g (q.1 - γ_ext q.2) :=
      (_root_.WithLp.volume_preserving_ofLp (U := E) (V := ℝ)).integral_comp hofLp_emb
        (fun q : E × ℝ ↦ Φ (toLp 2 q) * g (q.1 - γ_ext q.2))
    rw [h_ofLp, h_eq_prod, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
    have hy_shift : ∀ y : ℝ,
        (∫ x : E, Φ (toLp 2 (x, y)) * g (x - γ_ext y)) =
          ∫ z : E, Φ (toLp 2 (z + γ_ext y, y)) * g z := by
      intro y
      rw [← integral_add_right_eq_self (fun x : E ↦ Φ (toLp 2 (x, y)) * g (x - γ_ext y))
        (γ_ext y)]
      simp [add_sub_cancel_right]
    simp_rw [hy_shift]
    let K_swap : Set (E × ℝ) :=
      (fun p : WithLp 2 (E × ℝ) ↦ (p.fst - γ_ext p.snd, p.snd)) ''
        tsupport (Φ : WithLp 2 (E × ℝ) → ℂ)
    have hK_swap_cpt : IsCompact K_swap :=
      Φ.hasCompactSupport.isCompact.image
        (((fstL 2 ℝ E ℝ).continuous.sub (hγ_ext.continuous.comp (sndL 2 ℝ E ℝ).continuous)).prodMk
          (sndL 2 ℝ E ℝ).continuous)
    have hK_swap_supp : HasCompactSupport
        (fun q : E × ℝ ↦ Φ (toLp 2 (q.1 + γ_ext q.2, q.2)) * g q.1) :=
      HasCompactSupport.of_support_subset_isCompact hK_swap_cpt fun q hq ↦ by
        by_contra hqK
        apply hq
        have hzero : Φ (toLp 2 (q.1 + γ_ext q.2, q.2)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hqK ⟨toLp 2 (q.1 + γ_ext q.2, q.2), hm,
            by ext <;> simp⟩
        simp [hzero]
    have hint_swap : Integrable (fun q : E × ℝ ↦ Φ (toLp 2 (q.1 + γ_ext q.2, q.2)) * g q.1)
        (volume.prod volume) :=
      (((Φ.continuous.comp ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_fst.add (hγ_ext.continuous.comp continuous_snd)).prodMk
          continuous_snd))).mul (hg_cont.comp continuous_fst))).integrable_of_hasCompactSupport
        hK_swap_supp
    rw [← integral_prod_symm (fun q : E × ℝ ↦ Φ (toLp 2 (q.1 + γ_ext q.2, q.2)) * g q.1) hint_swap,
      integral_prod _ hint_swap]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [ψ, curveAvgTestFunction_apply]
    rw [integral_mul_const]
    congr 1
    change (∫ y : ℝ, Φ (toLp 2 (z + γ_ext y, y))) = ∫ y : ℝ, Φ (toLp 2 (z + γ y, y))
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hΦ_shift (y, z)).symm)
  exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (heq n).symm)

/-! ### 2. Section Pullback `ψ_{y₀}` and Exact Cotangent Wavefront Equality -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Section map `ψ_{y₀}(x) = toLp 2 (x + γ y₀, y₀)` slicing `E × (-ε, ∞)` at height `y₀`. -/
@[expose] def curveSection (γ : ℝ → E) (y₀ : ℝ) (x : E) : WithLp 2 (E × ℝ) :=
  toLp 2 (x + γ y₀, y₀)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =] theorem curveSection_apply (γ : ℝ → E) (y₀ : ℝ) (x : E) :
    curveSection γ y₀ x = toLp 2 (x + γ y₀, y₀) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiffOn_curveSection (γ : ℝ → E) (y₀ : ℝ) :
    ContDiffOn ℝ ∞ (curveSection γ y₀) (⊤ : Opens E) :=
  ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    ((contDiff_id.add contDiff_const).prodMk (contDiff_const (c := y₀)))).contDiffOn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mapsTo_curveSection (ε : ℝ) (γ : ℝ → E) {y₀ : ℝ} (hy₀ : -ε < y₀) :
    MapsTo (curveSection γ y₀) (⊤ : Opens E) (curveDomain (E := E) ε) := fun _ _ ↦
  show curveSection γ y₀ _ ∈ curveDomain (E := E) ε from mem_curveDomain.mpr (by simp [hy₀])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasFDerivAt_curveSection (γ : ℝ → E) (y₀ : ℝ) (x : E) :
    HasFDerivAt (curveSection γ y₀)
      ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) x :=
  (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp x
    (((hasFDerivAt_id x).add_const (γ y₀)).prodMk (hasFDerivAt_const y₀ x))

omit [MeasurableSpace E] [BorelSpace E] in
theorem adjoint_fderiv_curveSection (γ : ℝ → E) (y₀ : ℝ) (x : E) (ζ : WithLp 2 (E × ℝ)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (curveSection γ y₀) x) ζ = ζ.fst := by
  suffices h : ⟪ContinuousLinearMap.adjoint (fderiv ℝ (curveSection γ y₀) x) ζ - ζ.fst,
      ContinuousLinearMap.adjoint (fderiv ℝ (curveSection γ y₀) x) ζ - ζ.fst⟫_ℝ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp h)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    (hasFDerivAt_curveSection γ y₀ x).fderiv]
  simp [WithLp.prod_inner_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Characterization of `normalSet (curveSection γ y₀) ⊤` (lines 119–124 of
`convolution-curve-integrals.tex`). -/
theorem mem_normalSet_curveSection_iff (γ : ℝ → E) (y₀ : ℝ) {p ζ : WithLp 2 (E × ℝ)} :
    (p, ζ) ∈ normalSet (curveSection γ y₀) (⊤ : Opens E) ↔
      ζ ≠ 0 ∧ ζ.fst = 0 ∧ ∃ x : E, p = toLp 2 (x + γ y₀, y₀) := by
  rw [mem_normalSet_iff]
  refine ⟨fun ⟨hζ, x, _, hp, hadj⟩ ↦ ?_, fun ⟨hζ, hζ1, x, hp⟩ ↦ ?_⟩
  · rw [adjoint_fderiv_curveSection] at hadj
    exact ⟨hζ, hadj, x, hp.symm⟩
  · refine ⟨hζ, x, trivial, hp.symm, ?_⟩
    rw [adjoint_fderiv_curveSection, hζ1]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Characterization of `cotangentPullback (curveSection γ y₀) ⊤ Λ` (Eq. (6),
`\label{eq:WF2-pullback}`). -/
theorem mem_cotangentPullback_curveSection_iff (γ : ℝ → E) (y₀ : ℝ)
    (Λ : Set (WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ))) {x ξ : E} :
    (x, ξ) ∈ cotangentPullback (curveSection γ y₀) (⊤ : Opens E) Λ ↔
      ∃ η : ℝ, (toLp 2 (x + γ y₀, y₀), toLp 2 (ξ, η)) ∈ Λ := by
  rw [mem_cotangentPullback_iff]
  refine ⟨fun ⟨_, ζ, hmem, hadj⟩ ↦ ?_, fun ⟨η, hmem⟩ ↦ ?_⟩
  · rw [adjoint_fderiv_curveSection] at hadj
    dsimp only [curveSection_apply] at hmem hadj
    have hζ_eq : toLp 2 (ζ.fst, ζ.snd) = ζ := WithLp.ofLp_injective (p := 2) rfl
    rw [← hadj]
    exact ⟨ζ.snd, by rwa [hζ_eq]⟩
  · refine ⟨trivial, toLp 2 (ξ, η), hmem, ?_⟩
    rw [adjoint_fderiv_curveSection]; rfl

/-- Normal-set transversality between `curveSection γ y₀` and `curvePullback ε hγ w` (line 125 of
`convolution-curve-integrals.tex`). -/
theorem disjoint_normalSet_curveSection_waveFrontSet_curvePullback (ε : ℝ) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ)) (y₀ : ℝ) :
    Disjoint (normalSet (curveSection γ y₀) (⊤ : Opens E))
      (curvePullback ε hγ w).waveFrontSet := by
  rw [disjoint_left]
  rintro ⟨p, ζ⟩ hn hwf
  exact fst_ne_zero_of_mem_waveFrontSet_curvePullback hγ hwf
    ((mem_normalSet_curveSection_iff γ y₀).mp hn).2.1

private def sectionBumpShift {ε : ℝ} (b : ContDiffBump (0 : WithLp 2 (E × ℝ)))
    (p₀ : WithLp 2 (E × ℝ)) (hb : b.rOut < p₀.snd + ε) :
    𝓓(curveDomain (E := E) ε, ℝ) where
  toFun p := b.normed volume (p - p₀)
  contDiff' := b.contDiff_normed.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight p₀)
  tsupport_subset' p hp := by
    have hsub_mem : p - p₀ ∈ closedBall (0 : WithLp 2 (E × ℝ)) b.rOut :=
      tsupport_bumpTestFunction_subset _ (by
        simpa [bumpTestFunction_apply] using
          tsupport_comp_subset_preimage (b.normed volume) (continuous_sub_right p₀) hp)
    have h2 : |p.snd - p₀.snd| ≤ b.rOut := by
      have hsq : ‖(p - p₀).snd‖ ≤ ‖p - p₀‖ := by
        nlinarith [WithLp.prod_norm_sq_eq_of_L2 (p - p₀), norm_nonneg (p - p₀),
          norm_nonneg (p - p₀).snd, sq_nonneg ‖(p - p₀).fst‖]
      simpa [Real.norm_eq_abs, WithLp.sub_snd] using
        hsq.trans (mem_closedBall_zero_iff.mp hsub_mem)
    change p ∈ curveDomain (E := E) ε
    rw [mem_curveDomain]
    linarith [(abs_le.mp h2).1]

private def sectionConvKernel {ε : ℝ} (γ : ℝ → E) {y₀ : ℝ} (hy₀ : -ε < y₀)
    (b : ContDiffBump (0 : WithLp 2 (E × ℝ))) (hb : b.rOut < (y₀ + ε) / 2)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓(curveDomain (E := E) ε, ℝ) where
  toFun p := ∫ x : E, φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀))
  contDiff' := by
    have hF : ContDiff ℝ ∞
        (Function.uncurry fun (p : WithLp 2 (E × ℝ)) (x : E) ↦
          φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀))) :=
      (φ.contDiff.comp contDiff_snd).mul
        (b.contDiff_normed.comp
          ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
            ((((fstL 2 ℝ E ℝ).contDiff.comp contDiff_fst).sub
              (contDiff_snd.add contDiff_const)).prodMk
              (((sndL 2 ℝ E ℝ).contDiff.comp contDiff_fst).sub contDiff_const))))
    have h_eq_tsupp (p : WithLp 2 (E × ℝ)) :
        (∫ x : E, φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀))) =
          ∫ x in tsupport (φ : E → ℝ),
            φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]).symm
    have hcd : ContDiff ℝ ∞
        (fun p : WithLp 2 (E × ℝ) ↦ ∫ x in tsupport (φ : E → ℝ),
          φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀))) :=
      ContDiff.parametric_integral (μ := volume) φ.hasCompactSupport.isCompact Subset.rfl
        φ.hasCompactSupport.isCompact.measure_lt_top.ne hF
    exact contDiff_iff_contDiffAt.mpr fun p ↦
      hcd.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ h_eq_tsupp q)
  hasCompactSupport' := by
    let K_supp : Set (WithLp 2 (E × ℝ)) :=
      ((prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph ⁻¹'
        (((tsupport (φ : E → ℝ)).image (· + γ y₀)) ×ˢ {y₀})) +
        closedBall (0 : WithLp 2 (E × ℝ)) b.rOut
    have hK_cpt : IsCompact K_supp :=
      ((prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.isCompact_preimage.mpr
        ((φ.hasCompactSupport.isCompact.image
            (continuous_id.add (continuous_const (y := γ y₀)))).prod
          (isCompact_singleton (x := y₀)))).add (isCompact_closedBall _ _)
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun p hp ↦ ?_
    by_contra hpK; apply hp
    have hz : ∀ x : E,
        φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀)) = 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : E → ℝ)
      · have hb0 : toLp 2 (p.fst - (x + γ y₀), p.snd - y₀) ∉
            closedBall (0 : WithLp 2 (E × ℝ)) b.rOut :=
          fun hb' ↦ hpK ⟨toLp 2 (x + γ y₀, y₀), ⟨⟨x, hx, rfl⟩, rfl⟩,
            toLp 2 (p.fst - (x + γ y₀), p.snd - y₀), hb',
            WithLp.ofLp_injective (p := 2) (Prod.ext (by simp) (by simp))⟩
        have hnot : b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀)) = 0 := by
          rw [← bumpTestFunction_apply]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            hb0 (tsupport_bumpTestFunction_subset _ hm)
        simp [hnot]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp [hz]
  tsupport_subset' p hp := by
    have hcl : tsupport (fun p : WithLp 2 (E × ℝ) ↦
        ∫ x : E, φ x * b.normed volume (toLp 2 (p.fst - (x + γ y₀), p.snd - y₀))) ⊆
        ofLp ⁻¹' (Set.univ ×ˢ Set.Ici (y₀ - b.rOut)) := by
      refine closure_minimal (fun q hq ↦ ⟨trivial, ?_⟩)
        ((isClosed_univ.prod isClosed_Ici).preimage (prod_continuous_ofLp 2 E ℝ))
      by_contra hlt
      have hlt' : q.snd < y₀ - b.rOut := not_le.mp hlt
      apply hq
      have hz : ∀ x : E,
          φ x * b.normed volume (toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)) = 0 := fun x ↦ by
        have hb0 : toLp 2 (q.fst - (x + γ y₀), q.snd - y₀) ∉
            closedBall (0 : WithLp 2 (E × ℝ)) b.rOut := by
          intro hb'
          have h2 : |q.snd - y₀| ≤ b.rOut := by
            have hsq : ‖(toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)).snd‖ ≤
                ‖toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)‖ := by
              nlinarith [WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)),
                norm_nonneg (toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)),
                norm_nonneg (toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)).snd,
                sq_nonneg ‖(toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)).fst‖]
            simpa [Real.norm_eq_abs] using hsq.trans (mem_closedBall_zero_iff.mp hb')
          linarith [(abs_le.mp h2).1]
        have hnot : b.normed volume (toLp 2 (q.fst - (x + γ y₀), q.snd - y₀)) = 0 := by
          rw [← bumpTestFunction_apply]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            hb0 (tsupport_bumpTestFunction_subset _ hm)
        simp [hnot]
      simp [hz]
    have hcl2 : y₀ - b.rOut ≤ p.snd := (hcl hp).2
    change p ∈ curveDomain (E := E) ε
    rw [mem_curveDomain]; linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma toLp_sub_toLp (x₁ x₂ : E) (y₁ y₂ : ℝ) :
    (toLp 2 (x₁, y₁) : WithLp 2 (E × ℝ)) - toLp 2 (x₂, y₂) = toLp 2 (x₁ - x₂, y₁ - y₂) := rfl

private def sectionAvgFn (γ : ℝ → E) (b : ContDiffBump (0 : WithLp 2 (E × ℝ)))
    (p₀ : WithLp 2 (E × ℝ)) (z : E) : ℝ :=
  ∫ y : ℝ, b.normed volume (toLp 2 (z + γ y, y) - p₀)

private lemma curveAvgTestFunction_sectionBumpShift_apply {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (b : ContDiffBump (0 : WithLp 2 (E × ℝ)))
    (p₀ : WithLp 2 (E × ℝ)) (hb : b.rOut < p₀.snd + ε) (z : E) :
    curveAvgTestFunction hγ (sectionBumpShift b p₀ hb) z = sectionAvgFn γ b p₀ z := by
  rw [curveAvgTestFunction_apply]; rfl

/-- Section identity `ψ_{y₀}^* (χ^* w) = w` for every `y₀ > -ε` (line 127 of
`convolution-curve-integrals.tex`). -/
theorem pullback_curveSection_curvePullback {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ))
    {y₀ : ℝ} (hy₀ : -ε < y₀) :
    pullback (contDiffOn_curveSection γ y₀) (mapsTo_curveSection ε γ hy₀)
      (curvePullback ε hγ w)
      (disjoint_normalSet_curveSection_waveFrontSet_curvePullback ε hγ w y₀) = w := by
  symm
  let bumpSeq : ℕ → ContDiffBump (0 : WithLp 2 (E × ℝ)) := fun k ↦
    ⟨(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 1), by positivity,
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)⟩
  have hbump_rOut : Tendsto (fun k ↦ (bumpSeq k).rOut) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hfst_le (q : WithLp 2 (E × ℝ)) : ‖q.fst‖ ≤ ‖q‖ := by
    nlinarith [WithLp.prod_norm_sq_eq_of_L2 q, norm_nonneg q, norm_nonneg q.fst, sq_nonneg ‖q.snd‖]
  have hsnd_le (q : WithLp 2 (E × ℝ)) : |q.snd| ≤ ‖q‖ := by
    have h1 : ‖q.snd‖ ≤ ‖q‖ := by
      nlinarith [WithLp.prod_norm_sq_eq_of_L2 q, norm_nonneg q, norm_nonneg q.snd,
        sq_nonneg ‖q.fst‖]
    simpa [Real.norm_eq_abs] using h1
  refine eq_pullback_of_tendsto_mollifier (contDiffOn_curveSection γ y₀)
    (mapsTo_curveSection ε γ hy₀) (curvePullback ε hγ w)
    (disjoint_normalSet_curveSection_waveFrontSet_curvePullback ε hγ w y₀) hbump_rOut fun φ ↦ ?_
  have hδ_pos : 0 < (y₀ + ε) / 2 := by linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hbump_rOut.eventually (gt_mem_nhds hδ_pos))
  let f_E : E → ℝ := fun u ↦ φ (u - γ y₀)
  have hf_E_int : Integrable f_E volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).comp_sub_right (γ y₀)
  have hf_E_cpt : HasCompactSupport f_E :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (γ y₀))
  let mkΨ (k : ℕ) (hk : K₀ ≤ k) : 𝓓(curveDomain (E := E) ε, ℝ) :=
    sectionConvKernel γ hy₀ (bumpSeq k) (hK₀ k hk) φ
  have hev_pair : (fun k : ℕ ↦ ∫ x : E, (φ x : ℂ) *
      (curvePullback ε hγ w).translatePairing (bumpTestFunction (bumpSeq k))
        (curveSection γ y₀ x)) =ᶠ[atTop]
      fun k : ℕ ↦ if hk : K₀ ≤ k then
        w.complexPairing (curveAvgTestFunction hγ
          (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk)))
      else 0 := by
    filter_upwards [eventually_ge_atTop K₀] with k hk
    simp only [hk, ↓reduceDIte]
    have havg_cplx (Φ_r : 𝓓(curveDomain (E := E) ε, ℝ)) :
        postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (curveAvgTestFunction hγ Φ_r) =
          curveAvgTestFunction hγ (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM Φ_r) := by
      ext z
      simp only [postcompCLM_apply, Function.comp_apply, curveAvgTestFunction_apply,
        Complex.ofRealCLM_apply]
      have hKy_cpt : IsCompact (WithLp.snd '' tsupport ((Φ_r : 𝓓(curveDomain ε, ℝ)) :
          WithLp 2 (E × ℝ) → ℝ)) :=
        Φ_r.hasCompactSupport.isCompact.image (sndL 2 ℝ E ℝ).continuous
      have hKy_sub : WithLp.snd '' tsupport ((Φ_r : 𝓓(curveDomain ε, ℝ)) :
          WithLp 2 (E × ℝ) → ℝ) ⊆ Set.Ioi (-ε) := by
        rintro _ ⟨p, hp, rfl⟩; exact mem_curveDomain.mp (Φ_r.tsupport_subset hp)
      obtain ⟨γ_ext, hγ_ext, hγ_eq⟩ := exists_smooth_extension_on_Ioi hγ hKy_cpt hKy_sub
      have h_eq : (fun y : ℝ ↦ Φ_r (toLp 2 (z + γ y, y))) =
          fun y : ℝ ↦ Φ_r (toLp 2 (z + γ_ext y, y)) := by
        ext y
        by_cases hy : y ∈ WithLp.snd '' tsupport ((Φ_r : 𝓓(curveDomain ε, ℝ)) :
            WithLp 2 (E × ℝ) → ℝ)
        · rw [hγ_eq y hy]
        · have h0a : Φ_r (toLp 2 (z + γ y, y)) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨_, hm, rfl⟩
          have h0b : Φ_r (toLp 2 (z + γ_ext y, y)) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨_, hm, rfl⟩
          rw [h0a, h0b]
      have hcomm : Complex.ofRealCLM (∫ y : ℝ, Φ_r (toLp 2 (z + γ_ext y, y))) =
          ∫ y : ℝ, Complex.ofRealCLM (Φ_r (toLp 2 (z + γ_ext y, y))) :=
        (Complex.ofRealCLM.integral_comp_comm
          ((Φ_r.continuous.comp
            ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              ((continuous_const.add hγ_ext.continuous).prodMk
                continuous_id))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hKy_cpt fun y hy ↦
              ⟨toLp 2 (z + γ_ext y, y), subset_tsupport _ (by simpa using hy), rfl⟩))).symm
      rw [h_eq, ← Complex.ofRealCLM_apply, hcomm]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [congrFun h_eq y]
    rw [← havg_cplx, complexPairing_postcompCLM_ofRealCLM]
    let ψ₀_k : 𝓓((⊤ : Opens E), ℝ) :=
      curveAvgTestFunction hγ (sectionBumpShift (bumpSeq k) (toLp 2 (0, y₀)) (by
        simp; linarith [hK₀ k hk]))
    have hψ_shift (x : E) (z : E) :
        curveAvgTestFunction hγ (sectionBumpShift (bumpSeq k) (curveSection γ y₀ x) (by
          rw [curveSection_apply]; simp; linarith [hK₀ k hk])) z = ψ₀_k (z - (x + γ y₀)) := by
      dsimp only [ψ₀_k]
      rw [curveAvgTestFunction_sectionBumpShift_apply,
        curveAvgTestFunction_sectionBumpShift_apply]
      dsimp only [sectionAvgFn, curveSection_apply]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [toLp_sub_toLp, toLp_sub_toLp, sub_zero]
      congr 2
      abel_nf
    have hconv_eq : ⇑(curveAvgTestFunction hγ (mkΨ k hk)) =
        f_E ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ₀_k := by
      ext z
      rw [convolution_def, ← integral_add_right_eq_self (fun u : E ↦
        (ContinuousLinearMap.lsmul ℝ ℝ) (f_E u) (ψ₀_k (z - u))) (γ y₀)]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, f_E, add_sub_cancel_right]
      have h_rhs (x : E) : φ x * ψ₀_k (z - (x + γ y₀)) =
          ∫ y : ℝ, φ x * (bumpSeq k).normed volume (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) := by
        rw [← hψ_shift, curveAvgTestFunction_sectionBumpShift_apply]
        dsimp only [sectionAvgFn, curveSection_apply]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [toLp_sub_toLp]
      have h_lhs (x : E) :
          curveAvgTestFunction hγ (mkΨ k hk) x =
            ∫ y : ℝ, ∫ u : E,
              φ u * (bumpSeq k).normed volume (toLp 2 (x + γ y - (u + γ y₀), y - y₀)) := by
        rw [curveAvgTestFunction_apply]; rfl
      simp_rw [h_rhs, h_lhs]
      obtain ⟨γ_ext, hγ_ext, hγ_eq⟩ := exists_smooth_extension_on_Ioi hγ
        (isCompact_Icc (a := y₀ - (bumpSeq k).rOut) (b := y₀ + (bumpSeq k).rOut))
        (fun y hy ↦ by rw [Set.mem_Ioi]; linarith [hy.1, hK₀ k hk])
      have h_term (x : E) (y : ℝ) :
          φ x * (bumpSeq k).normed volume (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) =
            φ x * (bumpSeq k).normed volume (toLp 2 (z + γ_ext y - (x + γ y₀), y - y₀)) := by
        by_cases hy : y ∈ Set.Icc (y₀ - (bumpSeq k).rOut) (y₀ + (bumpSeq k).rOut)
        · rw [hγ_eq y hy]
        · have hb0 :
              (bumpSeq k).normed volume (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) = 0 := by
            rw [← bumpTestFunction_apply]
            refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
            have h2 := (hsnd_le _).trans
              (mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hm))
            simp only [WithLp.snd] at h2
            exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩
          have hb0' :
              (bumpSeq k).normed volume (toLp 2 (z + γ_ext y - (x + γ y₀), y - y₀)) = 0 := by
            rw [← bumpTestFunction_apply]
            refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
            have h2 := (hsnd_le _).trans
              (mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hm))
            simp only [WithLp.snd] at h2
            exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩
          rw [hb0, hb0', mul_zero]
      simp_rw [h_term]
      have hint_xy : Integrable (Function.uncurry fun (x : E) (y : ℝ) ↦
          φ x * (bumpSeq k).normed volume (toLp 2 (z + γ_ext y - (x + γ y₀), y - y₀)))
          (volume.prod volume) :=
        ((φ.continuous.comp continuous_fst).mul
          ((bumpSeq k).continuous_normed.comp
            ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              ((((continuous_const.add (hγ_ext.continuous.comp continuous_snd)).sub
                (continuous_fst.add continuous_const))).prodMk
                (continuous_snd.sub continuous_const))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (φ.hasCompactSupport.isCompact.prod
              (isCompact_Icc (a := y₀ - (bumpSeq k).rOut) (b := y₀ + (bumpSeq k).rOut)))
            fun q hq ↦ by
              refine ⟨subset_tsupport _ (fun h0 ↦ hq (by simp [h0])), ?_⟩
              have hb_ne : (bumpSeq k).normed volume
                  (toLp 2 (z + γ_ext q.2 - (q.1 + γ y₀), q.2 - y₀)) ≠ 0 :=
                fun h0 ↦ hq (by simp [h0])
              have hmem : toLp 2 (z + γ_ext q.2 - (q.1 + γ y₀), q.2 - y₀) ∈
                  closedBall (0 : WithLp 2 (E × ℝ)) (bumpSeq k).rOut :=
                tsupport_bumpTestFunction_subset _ (subset_tsupport _ (by
                  simpa [bumpTestFunction_apply] using hb_ne))
              have h2 := (hsnd_le _).trans (mem_closedBall_zero_iff.mp hmem)
              simp only [WithLp.snd] at h2
              exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩)
      exact (integral_prod_symm _ hint_xy).symm.trans (integral_prod _ hint_xy)
    rw [w.apply_eq_integral_smul_translatePairing ψ₀_k hf_E_int hf_E_cpt (fun _ _ _ _ ↦ trivial)
      hconv_eq, ← integral_add_right_eq_self (fun u : E ↦
        f_E u • w.translatePairing ψ₀_k u) (γ y₀)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f_E]
    rw [add_sub_cancel_right, Complex.real_smul]
    congr 1
    rw [w.translatePairing_eq (hψ_shift x), ← complexPairing_postcompCLM_ofRealCLM,
      havg_cplx, ← complexPairing_curvePullback_eq hγ w, complexPairing_postcompCLM_ofRealCLM]
    have hshift_tp : ∀ p : WithLp 2 (E × ℝ),
        (sectionBumpShift (ε := ε) (bumpSeq k) (curveSection γ y₀ x) (by
          rw [curveSection_apply]; simp; linarith [hK₀ k hk])) p =
          (bumpTestFunction (bumpSeq k)) (p - curveSection γ y₀ x) := fun p ↦ by
      rw [bumpTestFunction_apply]; rfl
    exact (curvePullback ε hγ w).translatePairing_eq hshift_tp
  have htend_avg : Tendsto (fun k : ℕ ↦ if hk : K₀ ≤ k then
      curveAvgTestFunction hγ (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk))
      else postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) atTop
      (𝓝 (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) := by
    let I_y : Set ℝ := Set.Icc (y₀ - (y₀ + ε) / 2) (y₀ + (y₀ + ε) / 2)
    have hIy_cpt : IsCompact I_y := isCompact_Icc
    have hIy_sub : I_y ⊆ Set.Ioi (-ε) := fun y hy ↦ by rw [Set.mem_Ioi]; linarith [hy.1]
    let K_all : Set E :=
      ((tsupport (φ : E → ℝ)).image (· + γ y₀) + -(γ '' I_y)) +
        closedBall (0 : E) ((y₀ + ε) / 2)
    have hK_all_cpt : IsCompact K_all :=
      IsCompact.add
        (IsCompact.add
          (φ.hasCompactSupport.isCompact.image
            (continuous_id.add (continuous_const (y := γ y₀))))
          (hIy_cpt.image_of_continuousOn (hγ.continuousOn.mono hIy_sub)).neg)
        (isCompact_closedBall _ _)
    refine tendsto_of_tendstoUniformly_iteratedFDeriv hK_all_cpt (fun _ _ ↦ trivial)
      (fun k ↦ ?_) (fun n _ ↦ ?_)
    · by_cases hk : K₀ ≤ k
      · simp only [hk, ↓reduceDIte]
        refine closure_minimal (fun z hz ↦ ?_) hK_all_cpt.isClosed
        by_contra hzK; apply hz
        rw [curveAvgTestFunction_apply]
        have hmk (y : ℝ) :
            (mkΨ k hk) (toLp 2 (z + γ y, y)) =
              ∫ x : E, φ x * (bumpSeq k).normed volume (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) :=
          rfl
        have hy0 : ∀ y : ℝ,
            (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk)) (toLp 2 (z + γ y, y)) = 0 :=
          fun y ↦ by
          simp only [postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply, hmk y]
          norm_cast
          have hx0 : ∀ x : E,
              φ x * (bumpSeq k).normed volume (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) = 0 :=
            fun x ↦ by
            by_cases hx : x ∈ tsupport (φ : E → ℝ)
            · have hb0 : toLp 2 (z + γ y - (x + γ y₀), y - y₀) ∉
                  closedBall (0 : WithLp 2 (E × ℝ)) (bumpSeq k).rOut := by
                intro hb
                have h1 := (hfst_le (toLp 2 (z + γ y - (x + γ y₀), y - y₀))).trans
                  (mem_closedBall_zero_iff.mp hb)
                have h2 := (hsnd_le (toLp 2 (z + γ y - (x + γ y₀), y - y₀))).trans
                  (mem_closedBall_zero_iff.mp hb)
                simp only [WithLp.fst, WithLp.snd] at h1 h2
                have hyI : y ∈ I_y := ⟨by linarith [(abs_le.mp h2).1, hK₀ k hk],
                  by linarith [(abs_le.mp h2).2, hK₀ k hk]⟩
                apply hzK
                refine ⟨(x + γ y₀) + -(γ y),
                  ⟨x + γ y₀, ⟨x, hx, rfl⟩, -(γ y), ⟨y, hyI, by simp⟩, rfl⟩,
                  z - ((x + γ y₀) + -(γ y)), ?_, by abel_nf⟩
                rw [mem_closedBall_zero_iff]
                have heq_vec : z - ((x + γ y₀) + -(γ y)) = z + γ y - (x + γ y₀) := by abel
                rw [heq_vec]; exact h1.trans (hK₀ k hk).le
              have hnot : (bumpSeq k).normed volume
                  (toLp 2 (z + γ y - (x + γ y₀), y - y₀)) = 0 := by
                rw [← bumpTestFunction_apply]
                exact image_eq_zero_of_notMem_tsupport fun hm ↦
                  hb0 (tsupport_bumpTestFunction_subset _ hm)
              simp [hnot]
            · simp [image_eq_zero_of_notMem_tsupport hx]
          simp [hx0]
        simp [hy0]
      · simp only [hk, ↓reduceDIte]
        refine closure_minimal (fun z hz ↦ ?_) hK_all_cpt.isClosed
        have hzφ : z ∈ tsupport (φ : E → ℝ) := by
          refine subset_tsupport _ fun h0 ↦ hz ?_
          simp [postcompCLM_apply, h0]
        have hy₀I : y₀ ∈ I_y := ⟨by linarith, by linarith⟩
        refine ⟨(z + γ y₀) + -(γ y₀),
          ⟨z + γ y₀, ⟨z, hzφ, rfl⟩, -(γ y₀), ⟨y₀, hy₀I, by simp⟩, rfl⟩,
          0, mem_closedBall_self hδ_pos.le, by abel_nf⟩
    · rw [Metric.tendstoUniformly_iff]
      intro ε' hε'
      have hc_der := (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ).contDiff.continuous_iteratedFDeriv
        (m := n) (by simp)
      have hu_der := ((postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ).hasCompactSupport.iteratedFDeriv n
        ).uniformContinuous_of_continuous hc_der
      obtain ⟨δ', hδ', hδ'_unif⟩ :=
        Metric.uniformContinuous_iff.mp hu_der (ε' / 2) (half_pos hε')
      have hγ_cont_y₀ : ContinuousAt γ y₀ :=
        hγ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hy₀)
      obtain ⟨δ_y, hδ_y, hδ_y_bd⟩ := Metric.continuousAt_iff.mp hγ_cont_y₀ (δ' / 2) (half_pos hδ')
      have hmin_pos : 0 < min (min ((y₀ + ε) / 2) (δ' / 2)) δ_y :=
        lt_min (lt_min hδ_pos (half_pos hδ')) hδ_y
      filter_upwards [eventually_ge_atTop K₀,
        hbump_rOut.eventually (gt_mem_nhds hmin_pos)] with k hk hk_rOut
      intro z
      simp only [hk, ↓reduceDIte]
      have hk_half : (bumpSeq k).rOut < (y₀ + ε) / 2 :=
        hk_rOut.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hk_δ' : (bumpSeq k).rOut < δ' / 2 :=
        hk_rOut.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hk_δy : (bumpSeq k).rOut < δ_y := hk_rOut.trans_le (min_le_right _ _)
      let Φ_cplx : E → ℂ := fun w ↦ (φ w : ℂ)
      obtain ⟨γ_ext, hγ_ext, hγ_ext_eq⟩ := exists_smooth_extension_on_Ioi hγ
        (isCompact_Icc (a := y₀ - (y₀ + ε) / 2) (b := y₀ + (y₀ + ε) / 2))
        (fun y hy ↦ by rw [Set.mem_Ioi]; linarith [hy.1])
      have havg_eq (w : E) :
          (curveAvgTestFunction hγ (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk)) : E → ℂ) w =
            ∫ p : WithLp 2 (E × ℝ), (bumpSeq k).normed volume p *
              Φ_cplx (w + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) := by
        rw [curveAvgTestFunction_apply]
        dsimp only [postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply, Φ_cplx]
        have hmk (y : ℝ) :
            (mkΨ k hk) (toLp 2 (w + γ y, y)) =
              ∫ x : E, φ x * (bumpSeq k).normed volume (toLp 2 (w + γ y - (x + γ y₀), y - y₀)) :=
          rfl
        simp_rw [hmk]
        have h_in (y : ℝ) :
            ((∫ x : E, φ x * (bumpSeq k).normed volume
              (toLp 2 (w + γ y - (x + γ y₀), y - y₀)) : ℝ) : ℂ) =
              ∫ u : E, ((bumpSeq k).normed volume (toLp 2 (u, y - y₀)) : ℂ) *
                Φ_cplx (w + (γ y - γ y₀) - u) := by
          have hclm : ((∫ x : E, φ x * (bumpSeq k).normed volume
              (toLp 2 (w + γ y - (x + γ y₀), y - y₀)) : ℝ) : ℂ) =
              Complex.ofRealCLM (∫ x : E, φ x * (bumpSeq k).normed volume
                (toLp 2 (w + γ y - (x + γ y₀), y - y₀))) := rfl
          rw [hclm, ← Complex.ofRealCLM.integral_comp_comm]
          · have hsub_int := integral_sub_left_eq_self
              (fun u : E ↦ ((bumpSeq k).normed volume (toLp 2 (u, y - y₀)) : ℂ) *
                Φ_cplx (w + (γ y - γ y₀) - u)) volume (w + (γ y - γ y₀))
            rw [← hsub_int]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Φ_cplx]
            have h1 : w + (γ y - γ y₀) - x = w + γ y - (x + γ y₀) := by abel
            have h2 : w + (γ y - γ y₀) - (w + (γ y - γ y₀) - x) = x := by abel
            rw [← h1, h2, mul_comm]
          · exact (φ.continuous.mul ((bumpSeq k).continuous_normed.comp
              ((prod_continuous_toLp 2 E ℝ).comp
                ((continuous_const.sub (continuous_id.add continuous_const)).prodMk
                  continuous_const)))).integrable_of_hasCompactSupport
              φ.hasCompactSupport.mul_right
        have h_in_all :
            (∫ y : ℝ, ((∫ x : E, φ x * (bumpSeq k).normed volume
              (toLp 2 (w + γ y - (x + γ y₀), y - y₀)) : ℝ) : ℂ)) =
              ∫ y : ℝ, ∫ u : E, ((bumpSeq k).normed volume (toLp 2 (u, y - y₀)) : ℂ) *
                Φ_cplx (w + (γ y - γ y₀) - u) :=
          integral_congr_ae (ae_of_all _ fun y ↦ h_in y)
        rw [h_in_all, ← integral_add_right_eq_self (fun y : ℝ ↦
          ∫ u : E, ((bumpSeq k).normed volume (toLp 2 (u, y - y₀)) : ℂ) *
            Φ_cplx (w + (γ y - γ y₀) - u)) y₀]
        have hint_p : Integrable (fun q : E × ℝ ↦
            ((bumpSeq k).normed volume (toLp 2 q) : ℂ) *
              Φ_cplx (w + (γ_ext (y₀ + q.2) - γ y₀) - q.1))
            (volume.prod volume) :=
          (((Complex.ofRealCLM.continuous.comp (bumpSeq k).continuous_normed).comp
            (prod_continuous_toLp 2 E ℝ)).mul
            ((Complex.ofRealCLM.continuous.comp φ.continuous).comp
              ((continuous_const.add ((hγ_ext.continuous.comp
                (continuous_const.add continuous_snd)).sub continuous_const)).sub
                continuous_fst))).integrable_of_hasCompactSupport
            (((bumpSeq k).hasCompactSupport_normed.comp_homeomorph
              (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toHomeomorph).comp_left
                Complex.ofReal_zero).mul_right
        have h_swap : ∀ (x : ℝ) (u : E),
            ((bumpSeq k).normed volume (toLp 2 (u, x)) : ℂ) *
              Φ_cplx (w + (γ (x + y₀) - γ y₀) - u) =
            ((bumpSeq k).normed volume (toLp 2 (u, x)) : ℂ) *
              Φ_cplx (w + (γ_ext (y₀ + x) - γ y₀) - u) := by
          intro x u
          by_cases hx : toLp 2 (u, x) ∈ closedBall (0 : WithLp 2 (E × ℝ)) (bumpSeq k).rOut
          · have hs2 : |x| ≤ (bumpSeq k).rOut := by
              simpa using (hsnd_le (toLp 2 (u, x))).trans (mem_closedBall_zero_iff.mp hx)
            rw [add_comm x y₀, hγ_ext_eq _ ⟨by linarith [(abs_le.mp hs2).1, hk_half],
              by linarith [(abs_le.mp hs2).2, hk_half]⟩]
          · have hb0 : (bumpSeq k).normed volume (toLp 2 (u, x)) = 0 := by
              rw [← bumpTestFunction_apply]
              exact image_eq_zero_of_notMem_tsupport fun hm ↦
                hx (tsupport_bumpTestFunction_subset _ hm)
            simp [hb0]
        have hofLp_emb : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) :=
          (prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.measurableEmbedding
        simp_rw [add_sub_cancel_right, h_swap]
        rw [← integral_prod_symm (fun q : E × ℝ ↦
            ((bumpSeq k).normed volume (toLp 2 q) : ℂ) *
              Φ_cplx (w + (γ_ext (y₀ + q.2) - γ y₀) - q.1)) hint_p,
          ← Measure.volume_eq_prod,
          ← (_root_.WithLp.volume_preserving_ofLp (U := E) (V := ℝ)).integral_comp hofLp_emb]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp [Φ_cplx]
      let f_jet : WithLp 2 (E × ℝ) → E → ℂ := fun p w ↦
        (bumpSeq k).normed volume p • Φ_cplx (w + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)
      have h_it (m : ℕ) (p : WithLp 2 (E × ℝ)) (w : E) :
          iteratedFDeriv ℝ m (f_jet p) w =
            (bumpSeq k).normed volume p •
              iteratedFDeriv ℝ m Φ_cplx (w + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) := by
        have hφ_cd : ContDiff ℝ ∞ Φ_cplx := Complex.ofRealCLM.contDiff.comp φ.contDiff
        have hshift_eq : (fun x : E ↦ Φ_cplx (x + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)) =
            Φ_cplx ∘ fun x : E ↦ x + ((γ_ext (y₀ + p.snd) - γ y₀) - p.fst) := by
          ext x; simp [add_sub_assoc]
        have hcomp_cd : ContDiffAt ℝ m
            (fun x : E ↦ Φ_cplx (x + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)) w :=
          ((hφ_cd.comp ((contDiff_id.add contDiff_const).sub contDiff_const)).contDiffAt).of_le
            (by simp)
        change iteratedFDeriv ℝ m
          ((bumpSeq k).normed volume p •
            fun x : E ↦ Φ_cplx (x + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)) w =
          (bumpSeq k).normed volume p •
            iteratedFDeriv ℝ m Φ_cplx (w + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)
        rw [iteratedFDeriv_const_smul_apply hcomp_cd]
        congr 1
        rw [hshift_eq]
        change iteratedFDeriv ℝ m
          (fun x : E ↦ Φ_cplx (x + ((γ_ext (y₀ + p.snd) - γ y₀) - p.fst))) w = _
        rw [iteratedFDeriv_comp_add_right]
        simp [add_sub_assoc]
      have hfn_eq : (curveAvgTestFunction hγ
          (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk)) : E → ℂ) =
          fun w : E ↦ ∫ p : WithLp 2 (E × ℝ), f_jet p w := by
        ext w; rw [havg_eq w]; simp only [f_jet, Complex.real_smul]
      let K_b : Set (WithLp 2 (E × ℝ)) := closedBall (0 : WithLp 2 (E × ℝ)) (bumpSeq k).rOut
      have hKb_cpt : IsCompact K_b := isCompact_closedBall _ _
      have : CompactSpace K_b := isCompact_iff_compactSpace.mp hKb_cpt
      let μ_b : Measure K_b := volume.comap Subtype.val
      have : IsFiniteMeasure μ_b := ⟨by
        rw [MeasurableEmbedding.comap_apply
          (MeasurableEmbedding.subtype_coe measurableSet_closedBall),
          Set.image_univ, Subtype.range_coe]
        exact hKb_cpt.measure_lt_top⟩
      have hint_b (g : WithLp 2 (E × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℂ)
          (hg0 : ∀ p ∉ K_b, g p = 0) :
          (∫ p : WithLp 2 (E × ℝ), g p) = ∫ p : K_b, g p.1 ∂μ_b := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
          ← integral_subtype_comap measurableSet_closedBall g]
      have hfn_b : (fun w : E ↦ ∫ p : WithLp 2 (E × ℝ), f_jet p w) =
          fun w : E ↦ ∫ p : K_b, f_jet p.1 w ∂μ_b := by
        ext w
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K_b) fun p hp ↦ by
          have hb0 : (bumpSeq k).normed volume p = 0 := by
            rw [← bumpTestFunction_apply]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦
              hp (tsupport_bumpTestFunction_subset _ hm)
          simp [f_jet, hb0], ← integral_subtype_comap measurableSet_closedBall (fun p ↦ f_jet p w)]
      have hJet : iteratedFDeriv ℝ n
          (curveAvgTestFunction hγ (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (mkΨ k hk)) : E → ℂ) z =
          ∫ p : WithLp 2 (E × ℝ), (bumpSeq k).normed volume p •
            iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) := by
        rw [hfn_eq, hfn_b,
          TauCeti.iteratedFDeriv_integral_of_continuous_jets (f := fun p : K_b ↦ f_jet p.1)
            (s := Set.univ) isOpen_univ
            (fun p ↦ (((Complex.ofRealCLM.contDiff.comp φ.contDiff).comp
              ((contDiff_id.add contDiff_const).sub contDiff_const)).const_smul _).contDiffOn)
            (fun m ↦ Continuous.continuousOn (by
              have hcont_m := (Complex.ofRealCLM.contDiff.comp φ.contDiff).continuous_iteratedFDeriv
                (f := Φ_cplx) (m := m) (by simp)
              have h_it_m : (fun q : K_b × E ↦ iteratedFDeriv ℝ m (f_jet q.1.1) q.2) =
                  fun q : K_b × E ↦ (bumpSeq k).normed volume q.1.1 •
                    iteratedFDeriv ℝ m Φ_cplx
                      (q.2 + (γ_ext (y₀ + q.1.1.snd) - γ y₀) - q.1.1.fst) := by
                ext q x; exact DFunLike.congr_fun (h_it m q.1.1 q.2) x
              rw [h_it_m]
              exact ((bumpSeq k).continuous_normed.comp
                (continuous_subtype_val.comp continuous_fst)).smul
                (hcont_m.comp ((continuous_snd.add ((hγ_ext.continuous.comp
                  (continuous_const.add ((sndL 2 ℝ E ℝ).continuous.comp
                    (continuous_subtype_val.comp continuous_fst)))).sub continuous_const)).sub
                  ((fstL 2 ℝ E ℝ).continuous.comp
                    (continuous_subtype_val.comp continuous_fst)))))) n (mem_univ z)]
        rw [hint_b _ fun p hp ↦ by
          have hb0 : (bumpSeq k).normed volume p = 0 := by
            rw [← bumpTestFunction_apply]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦
              hp (tsupport_bumpTestFunction_subset _ hm)
          simp [hb0]]
        refine integral_congr_ae (ae_of_all _ fun p ↦ h_it n p.1 z)
      have h_target : iteratedFDeriv ℝ n
          (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ : E → ℂ) z =
          ∫ p : WithLp 2 (E × ℝ), (bumpSeq k).normed volume p • iteratedFDeriv ℝ n Φ_cplx z := by
        rw [integral_smul_const, (bumpSeq k).integral_normed, one_smul]
        rfl
      rw [dist_eq_norm, hJet, h_target]
      obtain ⟨M_n, hM_n⟩ :=
        ((postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ).hasCompactSupport.iteratedFDeriv
          (𝕜 := ℝ) n).isCompact.exists_bound_of_continuousOn hc_der.continuousOn
      have hint_diff : Integrable (fun p : WithLp 2 (E × ℝ) ↦
          (bumpSeq k).normed volume p •
            (iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
              iteratedFDeriv ℝ n Φ_cplx z)) volume := by
        refine Integrable.mono'
          (((bumpSeq k).continuous_normed.integrable_of_hasCompactSupport (μ := volume)
            ((bumpSeq k).hasCompactSupport_normed (μ := volume))).const_mul (2 * max 0 M_n))
          ((bumpSeq k).continuous_normed.smul ((hc_der.comp
            ((continuous_const.add ((hγ_ext.continuous.comp
              (continuous_const.add (sndL 2 ℝ E ℝ).continuous)).sub continuous_const)).sub
              (fstL 2 ℝ E ℝ).continuous)).sub continuous_const)).aestronglyMeasurable ?_
        filter_upwards with p
        rw [norm_smul, Real.norm_of_nonneg ((bumpSeq k).nonneg_normed p), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ ((bumpSeq k).nonneg_normed p)
        have hb (x : E) : ‖iteratedFDeriv ℝ n Φ_cplx x‖ ≤ max 0 M_n := by
          by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ n Φ_cplx)
          · exact (hM_n x hx).trans (le_max_right _ _)
          · simp [image_eq_zero_of_notMem_tsupport hx]
        calc ‖iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
              iteratedFDeriv ℝ n Φ_cplx z‖
            ≤ ‖iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)‖ +
                ‖iteratedFDeriv ℝ n Φ_cplx z‖ := norm_sub_le _ _
          _ ≤ max 0 M_n + max 0 M_n := add_le_add (hb _) (hb _)
          _ = 2 * max 0 M_n := by ring
      have hint_const : Integrable (fun p : WithLp 2 (E × ℝ) ↦
          (bumpSeq k).normed volume p • iteratedFDeriv ℝ n Φ_cplx z) volume :=
        ((bumpSeq k).continuous_normed.integrable_of_hasCompactSupport
          (bumpSeq k).hasCompactSupport_normed).smul_const _
      have hint_first : Integrable (fun p : WithLp 2 (E × ℝ) ↦
          (bumpSeq k).normed volume p •
            iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst)) volume := by
        convert hint_diff.add hint_const using 1
        ext p
        simp [smul_sub]
      rw [norm_sub_rev, ← integral_sub hint_first hint_const]
      have h_eq_sub : (fun p : WithLp 2 (E × ℝ) ↦
          (bumpSeq k).normed volume p •
            (iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
              iteratedFDeriv ℝ n Φ_cplx z)) =
          fun p : WithLp 2 (E × ℝ) ↦
            (bumpSeq k).normed volume p •
              iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
            (bumpSeq k).normed volume p • iteratedFDeriv ℝ n Φ_cplx z :=
        funext fun p ↦ smul_sub _ _ _
      rw [← h_eq_sub]
      calc ‖∫ p : WithLp 2 (E × ℝ), (bumpSeq k).normed volume p •
              (iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
                iteratedFDeriv ℝ n Φ_cplx z)‖
          ≤ ∫ p : WithLp 2 (E × ℝ), ‖(bumpSeq k).normed volume p •
              (iteratedFDeriv ℝ n Φ_cplx (z + (γ_ext (y₀ + p.snd) - γ y₀) - p.fst) -
                iteratedFDeriv ℝ n Φ_cplx z)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p : WithLp 2 (E × ℝ), (ε' / 2) * (bumpSeq k).normed volume p := by
              refine integral_mono hint_diff.norm
                (((bumpSeq k).continuous_normed.integrable_of_hasCompactSupport
                  (bumpSeq k).hasCompactSupport_normed).const_mul (ε' / 2)) fun p ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg ((bumpSeq k).nonneg_normed p), mul_comm]
              by_cases hp : p ∈ closedBall (0 : WithLp 2 (E × ℝ)) (bumpSeq k).rOut
              · have hp1 : ‖p.fst‖ ≤ (bumpSeq k).rOut :=
                  (hfst_le p).trans (mem_closedBall_zero_iff.mp hp)
                have hp2 : |p.snd| ≤ (bumpSeq k).rOut :=
                  (hsnd_le p).trans (mem_closedBall_zero_iff.mp hp)
                rw [hγ_ext_eq _ ⟨by linarith [(abs_le.mp hp2).1, hk_half],
                  by linarith [(abs_le.mp hp2).2, hk_half]⟩]
                have hy_dist : dist (y₀ + p.snd) y₀ < δ_y := by
                  rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
                  exact hp2.trans_lt hk_δy
                have hγ_dist : ‖γ (y₀ + p.snd) - γ y₀‖ < δ' / 2 := by
                  simpa [dist_eq_norm] using hδ_y_bd hy_dist
                have h_arg_dist :
                    dist (z + (γ (y₀ + p.snd) - γ y₀) - p.fst) z < δ' := by
                  rw [dist_eq_norm]
                  have heq_v : (z + (γ (y₀ + p.snd) - γ y₀) - p.fst) - z =
                      (γ (y₀ + p.snd) - γ y₀) - p.fst := by abel
                  rw [heq_v]
                  calc ‖(γ (y₀ + p.snd) - γ y₀) - p.fst‖
                      ≤ ‖γ (y₀ + p.snd) - γ y₀‖ + ‖p.fst‖ := norm_sub_le _ _
                    _ < δ' / 2 + δ' / 2 := add_lt_add hγ_dist (hp1.trans_lt hk_δ')
                    _ = δ' := add_halves δ'
                have hval_lt : ‖iteratedFDeriv ℝ n Φ_cplx (z + (γ (y₀ + p.snd) - γ y₀) - p.fst) -
                    iteratedFDeriv ℝ n Φ_cplx z‖ < ε' / 2 := by
                  change ‖iteratedFDeriv ℝ n (⇑(postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))
                      (z + (γ (y₀ + p.snd) - γ y₀) - p.fst) -
                    iteratedFDeriv ℝ n (⇑(postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) z‖ < ε' / 2
                  simpa [dist_eq_norm] using hδ'_unif h_arg_dist
                exact mul_le_mul_of_nonneg_right hval_lt.le ((bumpSeq k).nonneg_normed p)
              · have hb0 : (bumpSeq k).normed volume p = 0 := by
                  rw [← bumpTestFunction_apply]
                  exact image_eq_zero_of_notMem_tsupport fun hm ↦
                    hp (tsupport_bumpTestFunction_subset _ hm)
                simp [hb0]
        _ = ε' / 2 := by rw [integral_const_mul, (bumpSeq k).integral_normed, mul_one]
        _ < ε' := half_lt_self hε'
  rw [← complexPairing_postcompCLM_ofRealCLM w φ]
  refine ((w.complexPairing.continuous.tendsto _).comp htend_avg).congr' ?_
  filter_upwards [eventually_ge_atTop K₀, hev_pair] with k hk hev
  dsimp only [Function.comp_apply]
  simp only [hk, ↓reduceDIte] at hev ⊢
  exact hev.symm

/-- Lower wavefront bound `WF(w) ⊆ ψ_{y₀}^* WF(χ^* w)` for every `y₀ > -ε` (Eq. (5),
`\label{eq:WF2}`). -/
theorem waveFrontSet_subset_cotangentPullback_curveSection {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ))
    {y₀ : ℝ} (hy₀ : -ε < y₀) :
    w.waveFrontSet ⊆
      cotangentPullback (curveSection γ y₀) (⊤ : Opens E) (curvePullback ε hγ w).waveFrontSet := by
  conv_lhs => rw [← pullback_curveSection_curvePullback hγ w hy₀]
  exact waveFrontSet_pullback_subset (contDiffOn_curveSection γ y₀)
    (mapsTo_curveSection ε γ hy₀) (curvePullback ε hγ w)
    (disjoint_normalSet_curveSection_waveFrontSet_curvePullback ε hγ w y₀)

/-- **Exact cotangent pullback equality** `WF(w(x - γ(y))) = χ^* WF(w)` on `E × (-ε, ∞)`
(line 103 of `convolution-curve-integrals.tex`). -/
theorem waveFrontSet_curvePullback_eq {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    (curvePullback ε hγ w).waveFrontSet =
      cotangentPullback (curveShift γ) (curveDomain (E := E) ε) w.waveFrontSet := by
  refine Subset.antisymm (waveFrontSet_curvePullback_subset hγ w) ?_
  rintro ⟨p, ζ⟩ hp
  rw [mem_cotangentPullback_curveShift_iff hγ] at hp
  obtain ⟨hy₀, hwf_w, hζ2⟩ := hp
  have hsec :=
    waveFrontSet_subset_cotangentPullback_curveSection hγ w (mem_curveDomain.mp hy₀) hwf_w
  rw [mem_cotangentPullback_curveSection_iff] at hsec
  obtain ⟨η', hmem'⟩ := hsec
  have hcot' := (mem_cotangentPullback_curveShift_iff hγ).mp
    (waveFrontSet_curvePullback_subset hγ w hmem')
  have hη_eq : η' = -⟪deriv γ p.snd, ζ.fst⟫_ℝ := hcot'.2.2
  rw [hη_eq] at hmem'
  have hp_eq : toLp 2 ((p.fst - γ p.snd) + γ p.snd, p.snd) = p :=
    WithLp.ofLp_injective (p := 2) (Prod.ext (by simp) rfl)
  have hζ_eq : toLp 2 (ζ.fst, -⟪deriv γ p.snd, ζ.fst⟫_ℝ) = ζ :=
    WithLp.ofLp_injective (p := 2) (Prod.ext rfl (by simp [hζ2]))
  rwa [hp_eq, hζ_eq] at hmem'

end CurvePullback
end Distribution
end Papers.arxiv_1507_06704
end
