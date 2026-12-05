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

public import PaperLib.Analysis.Fourier.XRayInjectivity
public import PaperLib.Analysis.Microlocal.EllipticRegularity

import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Hyperplane Reflection, Odd Symmetrization, and Directional Fourier Calculus

Let `E` be a real inner product space and `v : E` a unit vector (`‖v‖ = 1`). This module
develops the hyperplane-reflection, odd-symmetrization, and parametric localized-Fourier tools
from Section 1 of Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted)
line integral distributions* (`arXiv:1507.06704v1`):

1. **Hyperplane reflection geometry**: affine reflection
   `Distribution.hyperplaneReflect v t₀ x = x + (2 * t₀ - 2 * ⟪x, v⟫_ℝ) • v` across
   `{x : E | ⟪x, v⟫_ℝ = t₀}`, its linear Householder isometry `Distribution.hyperplaneLinearReflect`
   and ambient isometric equivalence `Distribution.hyperplaneReflectEquiv`, compatibility with
   `TauCeti.orthoProjPerp`, and the open lower half-space `Distribution.openHalfSpaceLt v t₀`.
2. **Test-function reflection and symmetric cutoffs**: continuous linear pullback
   `TestFunction.hyperplaneReflectCLM` on `𝓓((⊤ : Opens E), F)`, topological support preimage, and
   existence of reflection-even smooth cutoffs equal to `1` near any compact set
   (`TestFunction.exists_hyperplaneReflect_even_cutoff_eventuallyEq_one`,
   `TestFunction.exists_hyperplaneReflect_even_cutoff_eq_one`).
3. **Reflected and odd-symmetrized distributions**: distributional pullback
   `Distribution.hyperplaneReflectDist`, support, localized Fourier transform, microlocal
   smoothness, wavefront set transformation, open-set restriction compatibility, and odd
   symmetrization `Distribution.oddSymmExt v t₀ w = w - hyperplaneReflectDist v t₀ w`, including
   vanishing of `(oddSymmExt v t₀ w).localFourier χ` on `(ℝ ∙ v)ᗮ` for reflection-even cutoffs `χ`.
4. **Directional localized-Fourier calculus and `τ`-convex cone decay**: localized Fourier symbol
   of `∂_{v} u` when `χ = 1` near `dsupport u`
   (`Distribution.localFourier_lineDerivOp_of_eq_one_near_dsupport`), parametric differentiation of
   `s ↦ u.localFourier χ (η + s • v)` (`Distribution.hasDerivAt_localFourier_add_smul`), exact
   division-by-`τ` and L'Hôpital formulas on `(ℝ ∙ v)ᗮ`, and the `τ`-convex cone fundamental
   theorem of calculus estimate transferring rapid decay from `⟪·, v⟫_ℝ (∂_{v} u)` to `u`
   (`Distribution.exists_cone_rapidDecay_localFourier_of_lineDerivOp`,
   `Distribution.waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd`).

## Main declarations

* `Distribution.hyperplaneReflect`, `Distribution.hyperplaneLinearReflect`,
  `Distribution.hyperplaneReflectEquiv`, `Distribution.openHalfSpaceLt`: hyperplane reflection,
  isometric equivalences, and open lower half-space `{x : E | ⟪x, v⟫_ℝ < t₀}`.
* `TestFunction.hyperplaneReflectCLM`,
  `TestFunction.exists_hyperplaneReflect_even_cutoff_eventuallyEq_one`,
  `TestFunction.exists_hyperplaneReflect_even_cutoff_eq_one`: continuous linear pullback of test
  functions along `hyperplaneReflect v t₀` and reflection-even smooth cutoffs.
* `Distribution.hyperplaneReflectDist`, `Distribution.localFourier_hyperplaneReflectDist`,
  `Distribution.waveFrontSet_hyperplaneReflectDist`: distributional hyperplane reflection and its
  Fourier and wavefront transformation laws.
* `Distribution.oddSymmExt`, `Distribution.hyperplaneReflectDist_oddSymmExt`,
  `Distribution.isCompact_dsupport_oddSymmExt`,
  `Distribution.restrictCLM_oddSymmExt_openHalfSpaceLt`,
  `Distribution.waveFrontSet_oddSymmExt_inter_singleton_eq_empty`,
  `Distribution.localFourier_oddSymmExt_eq_zero_of_mem_orthogonal`: odd symmetrization `w⋆` across
  `{x : E | ⟪x, v⟫_ℝ = t₀}` and vanishing of its localized Fourier transform on `(ℝ ∙ v)ᗮ`.
* `Distribution.localFourier_lineDerivOp_of_eq_one_near_dsupport`,
  `Distribution.hasDerivAt_localFourier_add_smul`,
  `Distribution.localFourier_eq_div_of_lineDerivOp`,
  `Distribution.localFourier_eq_neg_smulLeftOnCLM_of_mem_orthogonal`,
  `Distribution.exists_cone_rapidDecay_localFourier_of_lineDerivOp`,
  `Distribution.waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd`: directional Fourier
  derivative, division-by-`τ` / L'Hôpital formulas, and `τ`-convex cone rapid-decay transfer.

## Source correspondence

* `dist-directional-antiderivative.tex` (`arXiv:1507.06704v1`):
  * `\label{thm:symmetry}` (lines 170–208): `Distribution.hyperplaneReflect`,
    `Distribution.openHalfSpaceLt`, `TestFunction.hyperplaneReflectCLM`,
    `Distribution.hyperplaneReflectDist`, `Distribution.waveFrontSet_hyperplaneReflectDist`,
    `Distribution.oddSymmExt`, `Distribution.hyperplaneReflectDist_oddSymmExt`,
    `Distribution.isCompact_dsupport_oddSymmExt`,
    `Distribution.restrictCLM_oddSymmExt_openHalfSpaceLt`.
  * `\label{thm:mainresult}` Fourier-symmetry and `τ`-convex cone steps (lines 251–313):
    `TestFunction.exists_hyperplaneReflect_even_cutoff_eventuallyEq_one`,
    `TestFunction.exists_hyperplaneReflect_even_cutoff_eq_one`,
    `Distribution.waveFrontSet_oddSymmExt_inter_singleton_eq_empty`,
    `Distribution.localFourier_oddSymmExt_eq_zero_of_mem_orthogonal`,
    `Distribution.localFourier_lineDerivOp_of_eq_one_near_dsupport`,
    `Distribution.hasDerivAt_localFourier_add_smul`,
    `Distribution.localFourier_eq_div_of_lineDerivOp`,
    `Distribution.localFourier_eq_neg_smulLeftOnCLM_of_mem_orthogonal`,
    `Distribution.exists_cone_rapidDecay_localFourier_of_lineDerivOp`,
    `Distribution.waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd`.
-/
public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace LineDeriv
open TestFunction hiding smulLeftCLM smulLeftOnCLM
open Distribution
open scoped Distributions Topology FourierTransform InnerProductSpace ContDiff
  CompactConvergenceCLM

/-! ### 1. Hyperplane Reflection Geometry and Open Half-Spaces -/

namespace Distribution
section HyperplaneGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine reflection across the hyperplane `{x : E | ⟪x, v⟫_ℝ = t₀}` when `‖v‖ = 1`, defined by
`hyperplaneReflect v t₀ x = x + (2 * t₀ - 2 * ⟪x, v⟫_ℝ) • v`. -/
@[expose] def hyperplaneReflect (v : E) (t₀ : ℝ) (x : E) : E :=
  x + (2 * t₀ - 2 * ⟪x, v⟫_ℝ) • v

/-- Definitional equation for `Distribution.hyperplaneReflect`. -/
theorem hyperplaneReflect_def (v : E) (t₀ : ℝ) :
    hyperplaneReflect v t₀ = fun x ↦ x + (2 * t₀ - 2 * ⟪x, v⟫_ℝ) • v := rfl

/-- Pointwise evaluation formula for `Distribution.hyperplaneReflect`. -/
@[grind =] theorem hyperplaneReflect_apply (v : E) (t₀ : ℝ) (x : E) :
    hyperplaneReflect v t₀ x = x + (2 * t₀ - 2 * ⟪x, v⟫_ℝ) • v := rfl

/-- Inner product of `hyperplaneReflect v t₀ x` with a unit normal `v`:
`⟪hyperplaneReflect v t₀ x, v⟫_ℝ = 2 * t₀ - ⟪x, v⟫_ℝ`. -/
theorem inner_hyperplaneReflect_right {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (x : E) :
    ⟪hyperplaneReflect v t₀ x, v⟫_ℝ = 2 * t₀ - ⟪x, v⟫_ℝ := by
  rw [hyperplaneReflect_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring

/-- `hyperplaneReflect v t₀` is an involution whenever `‖v‖ = 1`. -/
@[simp] theorem hyperplaneReflect_hyperplaneReflect {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (x : E) :
    hyperplaneReflect v t₀ (hyperplaneReflect v t₀ x) = x := by
  rw [hyperplaneReflect_apply, inner_hyperplaneReflect_right hv, hyperplaneReflect_apply]; module

/-- `hyperplaneReflect v t₀` preserves the orthogonal projection `TauCeti.orthoProjPerp v` onto
`(ℝ ∙ v)ᗮ` whenever `‖v‖ = 1`. -/
theorem orthoProjPerp_hyperplaneReflect {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (x : E) :
    TauCeti.orthoProjPerp v (hyperplaneReflect v t₀ x) = TauCeti.orthoProjPerp v x := by
  rw [hyperplaneReflect_apply, TauCeti.orthoProjPerp_add_smul hv]

/-- Action of `hyperplaneReflect v t₀` in orthogonal coordinates `u + t • v` with `u ∈ (ℝ ∙ v)ᗮ`
and `‖v‖ = 1`: `hyperplaneReflect v t₀ (u + t • v) = u + (2 * t₀ - t) • v`. -/
theorem hyperplaneReflect_ortho_add_smul {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) {u : E}
    (hu : u ∈ (ℝ ∙ v)ᗮ) (t : ℝ) :
    hyperplaneReflect v t₀ (u + t • v) = u + (2 * t₀ - t) • v := by
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
  have hin : ⟪u + t • v, v⟫_ℝ = t := by
    rw [inner_add_left, real_inner_smul_left, huv, real_inner_self_eq_norm_sq, hv]; ring
  rw [hyperplaneReflect_apply, hin]; module

/-- `hyperplaneReflect v t₀` is `C^∞`-smooth on `E`. -/
theorem contDiff_hyperplaneReflect (v : E) (t₀ : ℝ) :
    ContDiff ℝ ∞ (hyperplaneReflect v t₀) :=
  contDiff_id.add ((contDiff_const.sub (contDiff_const.mul
    (contDiff_id.inner ℝ contDiff_const))).smul contDiff_const)

/-- Linear Householder reflection `x ↦ x - (2 * ⟪x, v⟫_ℝ) • v` across `(ℝ ∙ v)ᗮ` for a unit vector
`v`, bundled as a real linear isometry equivalence `E ≃ₗᵢ[ℝ] E`. -/
def hyperplaneLinearReflect {v : E} (hv : ‖v‖ = 1) : E ≃ₗᵢ[ℝ] E :=
  let L : E →ₗ[ℝ] E :=
    { toFun x := x - (2 * ⟪x, v⟫_ℝ) • v
      map_add' x y := by rw [inner_add_left]; module
      map_smul' c x := by rw [real_inner_smul_left]; simp; module }
  have hinv : Function.Involutive L := fun x ↦ by
    dsimp [L]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; module
  { toLinearEquiv := LinearEquiv.ofInvolutive L hinv
    norm_map' x := by
      change ‖L x‖ = ‖x‖
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [L]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
          sq_abs]
        ring
      nlinarith [norm_nonneg (L x), norm_nonneg x] }

@[simp, grind =] theorem hyperplaneLinearReflect_apply {v : E} (hv : ‖v‖ = 1) (x : E) :
    hyperplaneLinearReflect hv x = x - (2 * ⟪x, v⟫_ℝ) • v := by rfl

@[simp] theorem hyperplaneLinearReflect_symm {v : E} (hv : ‖v‖ = 1) :
    (hyperplaneLinearReflect hv).symm = hyperplaneLinearReflect hv := by
  ext x; apply (hyperplaneLinearReflect hv).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, hyperplaneLinearReflect_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  module

/-- Affine hyperplane reflection `hyperplaneReflect v t₀` for `‖v‖ = 1`, bundled as an ambient
isometric equivalence `E ≃ᵢ E`. -/
def hyperplaneReflectEquiv {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) : E ≃ᵢ E where
  toFun := hyperplaneReflect v t₀
  invFun := hyperplaneReflect v t₀
  left_inv := hyperplaneReflect_hyperplaneReflect hv t₀
  right_inv := hyperplaneReflect_hyperplaneReflect hv t₀
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : hyperplaneReflect v t₀ x - hyperplaneReflect v t₀ y =
        hyperplaneLinearReflect hv (x - y) := by
      simp only [hyperplaneReflect_apply, hyperplaneLinearReflect_apply, inner_sub_left]; module
    rw [hdiff, (hyperplaneLinearReflect hv).norm_map]

@[simp, grind =] theorem hyperplaneReflectEquiv_apply {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (x : E) :
    hyperplaneReflectEquiv hv t₀ x = hyperplaneReflect v t₀ x := by rfl

@[simp] theorem hyperplaneReflectEquiv_symm {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) :
    (hyperplaneReflectEquiv hv t₀).symm = hyperplaneReflectEquiv hv t₀ := by rfl

/-- Open lower half-space `{x : E | ⟪x, v⟫_ℝ < t₀}`, bundled as an element of `Opens E`. -/
@[expose] def openHalfSpaceLt (v : E) (t₀ : ℝ) : Opens E :=
  ⟨{x : E | ⟪x, v⟫_ℝ < t₀}, isOpen_lt (continuous_id.inner continuous_const) continuous_const⟩

/-- Definitional equation for `Distribution.openHalfSpaceLt`. -/
theorem openHalfSpaceLt_def (v : E) (t₀ : ℝ) :
    openHalfSpaceLt v t₀ = ⟨{x : E | ⟪x, v⟫_ℝ < t₀},
      isOpen_lt (continuous_id.inner continuous_const) continuous_const⟩ := rfl

@[simp, grind =] theorem coe_openHalfSpaceLt (v : E) (t₀ : ℝ) :
    (openHalfSpaceLt v t₀ : Set E) = {x : E | ⟪x, v⟫_ℝ < t₀} := rfl

@[simp, grind =] theorem mem_openHalfSpaceLt_iff {v : E} {t₀ : ℝ} {x : E} :
    x ∈ openHalfSpaceLt v t₀ ↔ ⟪x, v⟫_ℝ < t₀ := Iff.rfl

/-- `openHalfSpaceLt v t₀` is invariant under translation in direction `-v` when `‖v‖ = 1`. -/
theorem sub_smul_mem_openHalfSpaceLt {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ} {x : E}
    (hx : x ∈ openHalfSpaceLt v t₀) {t : ℝ} (ht : 0 ≤ t) :
    x - t • v ∈ openHalfSpaceLt v t₀ := by
  rw [mem_openHalfSpaceLt_iff] at hx ⊢
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; linarith
end HyperplaneGeometry
end Distribution

/-! ### 2. Test-Function Pullback and Reflection-Even Cutoffs -/

namespace TestFunction
section HyperplaneReflectCLM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def hyperplaneReflectSupportedInCLM {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (K : Compacts E) :
    𝓓_{K}(E, F) →L[ℝ]
      𝓓_{K.map (Distribution.hyperplaneReflect v t₀)
        (Distribution.contDiff_hyperplaneReflect v t₀).continuous}(E, F) :=
  let e : E ≃L[ℝ] E := (Distribution.hyperplaneLinearReflect hv).toContinuousLinearEquiv
  ContDiffMapSupportedIn.mkCLM ℝ
    (fun φ x ↦ φ (Distribution.hyperplaneReflect v t₀ x))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun φ ↦ φ.contDiff.comp (Distribution.contDiff_hyperplaneReflect v t₀))
    (fun φ x hx ↦ φ.zero_on_compl fun hm ↦ hx <| by
      rw [Compacts.coe_map]
      exact ⟨Distribution.hyperplaneReflect v t₀ x, hm,
        Distribution.hyperplaneReflect_hyperplaneReflect hv t₀ x⟩)
    (fun i _ ↦ ⟨{i}, ‖(e : E →L[ℝ] E)‖ ^ i, by positivity, fun φ x _ ↦ by
      rw [Finset.sup_singleton]
      have hfn : (fun y : E ↦ φ (Distribution.hyperplaneReflect v t₀ y)) =
          (fun z : E ↦ φ (z + (2 * t₀) • v)) ∘ e := by
        ext y
        change φ (y + (2 * t₀ - 2 * ⟪y, v⟫_ℝ) • v) = φ ((y - (2 * ⟪y, v⟫_ℝ) • v) + (2 * t₀) • v)
        congr 1; module
      rw [hfn]; refine (e.norm_iteratedFDeriv_comp_right_le _ x i).trans ?_
      rw [iteratedFDeriv_comp_add_right]; gcongr
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ⟩)

/-- Pullback `φ ↦ φ ∘ Distribution.hyperplaneReflect v t₀` of test functions along the hyperplane
reflection across `{x : E | ⟪x, v⟫_ℝ = t₀}` for `‖v‖ = 1`, bundled as a continuous `ℝ`-linear
endomorphism of `𝓓((⊤ : Opens E), F)`. -/
def hyperplaneReflectCLM {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) :
    𝓓((⊤ : Opens E), F) →L[ℝ] 𝓓((⊤ : Opens E), F) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦
      let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
      let φK : 𝓓_{K}(E, F) := ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure
      ofSupportedIn (subset_univ _) (hyperplaneReflectSupportedInCLM hv t₀ K φK))
    (fun K _ ↦ ofSupportedInCLM ℝ (subset_univ _) ∘L hyperplaneReflectSupportedInCLM hv t₀ K)
    (fun _ _ _ ↦ by ext x; rfl)

@[simp, grind =] theorem hyperplaneReflectCLM_apply {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (φ : 𝓓((⊤ : Opens E), F)) (x : E) :
    hyperplaneReflectCLM hv t₀ φ x = φ (Distribution.hyperplaneReflect v t₀ x) := by rfl

@[simp] theorem hyperplaneReflectCLM_hyperplaneReflectCLM {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (φ : 𝓓((⊤ : Opens E), F)) :
    hyperplaneReflectCLM hv t₀ (hyperplaneReflectCLM hv t₀ φ) = φ := by ext x; simp [hv]

@[simp] theorem hyperplaneReflectCLM_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (c : 𝕜) (φ : 𝓓((⊤ : Opens E), F)) :
    hyperplaneReflectCLM hv t₀ (c • φ) = c • hyperplaneReflectCLM hv t₀ φ := by ext x; simp

/-- `hyperplaneReflectCLM` commutes with postcomposition by any continuous `ℝ`-linear map. -/
theorem postcompCLM_hyperplaneReflectCLM {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →L[ℝ] F') {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) (φ : 𝓓((⊤ : Opens E), F)) :
    postcompCLM L (hyperplaneReflectCLM hv t₀ φ) =
      hyperplaneReflectCLM hv t₀ (postcompCLM L φ) := by ext x; rfl

/-- Topological support of `hyperplaneReflectCLM hv t₀ φ` equals the preimage of `tsupport φ` under
`Distribution.hyperplaneReflect v t₀`. -/
theorem tsupport_hyperplaneReflectCLM {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (φ : 𝓓((⊤ : Opens E), F)) :
    tsupport (hyperplaneReflectCLM hv t₀ φ : E → F) =
      Distribution.hyperplaneReflect v t₀ ⁻¹' tsupport φ := by
  have hsub (ψ : 𝓓((⊤ : Opens E), F)) :
      tsupport (hyperplaneReflectCLM hv t₀ ψ : E → F) ⊆
        Distribution.hyperplaneReflect v t₀ ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ (Distribution.contDiff_hyperplaneReflect v t₀).continuous
  refine Subset.antisymm (hsub φ) fun x hx ↦ ?_
  have hmem : Distribution.hyperplaneReflect v t₀ x ∈
      tsupport ⇑(hyperplaneReflectCLM hv t₀ (hyperplaneReflectCLM hv t₀ φ)) := by
    rwa [hyperplaneReflectCLM_hyperplaneReflectCLM]
  simpa [hv] using hsub (hyperplaneReflectCLM hv t₀ φ) hmem

/-- Every compact set `K ⊆ E` in a finite-dimensional real inner product space admits a smooth
complex test function `χ : 𝓓((⊤ : Opens E), ℂ)` that is invariant under
`hyperplaneReflectCLM hv t₀` and equals `1` on a neighborhood of `K`. -/
theorem exists_hyperplaneReflect_even_cutoff_eventuallyEq_one [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) :
    ∃ χ : 𝓓((⊤ : Opens E), ℂ),
      hyperplaneReflectCLM hv t₀ χ = χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  let R := Distribution.hyperplaneReflect v t₀
  have hR_cont : Continuous R := (Distribution.contDiff_hyperplaneReflect v t₀).continuous
  let K_sym : Set E := K ∪ R '' K
  have hK_sym : IsCompact K_sym := hK.union (hK.image hR_cont)
  obtain ⟨χ₀_R, hχ₀_nhds, -⟩ :=
    exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤) hK_sym (subset_univ _)
  let χ₀ : 𝓓((⊤ : Opens E), ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ₀_R
  let χ : 𝓓((⊤ : Opens E), ℂ) := (2⁻¹ : ℂ) • (χ₀ + hyperplaneReflectCLM hv t₀ χ₀)
  refine ⟨χ, ?_, ?_⟩
  · dsimp only [χ]
    rw [hyperplaneReflectCLM_smul, map_add, hyperplaneReflectCLM_hyperplaneReflectCLM, add_comm]
  · obtain ⟨U, hUo, hKU, hU1⟩ := mem_nhdsSet_iff_exists.mp hχ₀_nhds
    refine mem_nhdsSet_iff_exists.mpr ⟨U ∩ R ⁻¹' U, hUo.inter (hUo.preimage hR_cont),
      fun x hx ↦ ⟨hKU (Or.inl hx), hKU (Or.inr ⟨x, hx, rfl⟩)⟩, fun x ⟨hxU, hRxU⟩ ↦ ?_⟩
    have h₁R : χ₀_R x = 1 := hU1 hxU; have h₂R : χ₀_R (R x) = 1 := hU1 hRxU
    have h₁ : χ₀ x = 1 := by simp [χ₀, h₁R]
    have h₂ : χ₀ (R x) = 1 := by simp [χ₀, h₂R]
    change (2⁻¹ : ℂ) * (χ₀ x + χ₀ (R x)) = 1; rw [h₁, h₂]; norm_num

/-- Every compact set `K ⊆ E` in a finite-dimensional real inner product space admits a smooth
complex test function `χ : 𝓓((⊤ : Opens E), ℂ)` that is invariant under
`hyperplaneReflectCLM hv t₀` and equals `1` on `K`. -/
theorem exists_hyperplaneReflect_even_cutoff_eq_one [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ) :
    ∃ χ : 𝓓((⊤ : Opens E), ℂ),
      hyperplaneReflectCLM hv t₀ χ = χ ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨χ, hχ_even, hχ_nhds⟩ := exists_hyperplaneReflect_even_cutoff_eventuallyEq_one hK hv t₀
  exact ⟨χ, hχ_even, fun x hx ↦ hχ_nhds.self_of_nhdsSet x hx⟩
end HyperplaneReflectCLM
end TestFunction

/-! ### 3. Hyperplane Reflection and Odd Symmetrization of Distributions -/

namespace Distribution
section GeneralInnerSymmetry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pullback `w ↦ R_{v, t₀}^* w` of a complex distribution `w : 𝓓'((⊤ : Opens E), ℂ)` along the
hyperplane reflection `hyperplaneReflect v t₀`, returning `0` when `‖v‖ ≠ 1`. -/
@[expose] def hyperplaneReflectDist (v : E) (t₀ : ℝ) :
    𝓓'((⊤ : Opens E), ℂ) →L[ℝ] 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if hv : ‖v‖ = 1 then
    (TestFunction.hyperplaneReflectCLM (F := ℝ) hv t₀).precompCompactConvergenceCLM ℂ
  else 0

/-- Definitional equation for `Distribution.hyperplaneReflectDist`. -/
theorem hyperplaneReflectDist_def (v : E) (t₀ : ℝ) :
    hyperplaneReflectDist v t₀ = (by
      classical
      exact if hv : ‖v‖ = 1 then
        (TestFunction.hyperplaneReflectCLM (F := ℝ) hv t₀).precompCompactConvergenceCLM ℂ
      else 0) := rfl

/-- Outside the unit sphere `‖v‖ = 1`, `hyperplaneReflectDist v t₀` returns `0`. -/
theorem hyperplaneReflectDist_of_norm_ne_one {v : E} (hv : ‖v‖ ≠ 1) (t₀ : ℝ) :
    hyperplaneReflectDist v t₀ = 0 := by classical simp [hyperplaneReflectDist_def, hv]

@[simp, grind =] theorem hyperplaneReflectDist_apply {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    hyperplaneReflectDist v t₀ w φ = w (TestFunction.hyperplaneReflectCLM hv t₀ φ) := by
  classical simp only [hyperplaneReflectDist_def, hv, ↓reduceDIte]; rfl

@[simp] theorem complexPairing_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (hyperplaneReflectDist v t₀ w).complexPairing φ =
      w.complexPairing (TestFunction.hyperplaneReflectCLM hv t₀ φ) := by
  simp [complexPairing_apply, hv, TestFunction.postcompCLM_hyperplaneReflectCLM]

/-- `hyperplaneReflectDist v t₀` is an involution on `𝓓'((⊤ : Opens E), ℂ)` when `‖v‖ = 1`. -/
@[simp] theorem hyperplaneReflectDist_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) :
    hyperplaneReflectDist v t₀ (hyperplaneReflectDist v t₀ w) = w := by ext φ; simp [hv]

/-- Support of a hyperplane-reflected distribution when `‖v‖ = 1`:
`dsupport (hyperplaneReflectDist v t₀ w) = hyperplaneReflect v t₀ ⁻¹' dsupport w`. -/
theorem dsupport_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dsupport (hyperplaneReflectDist v t₀ w) = hyperplaneReflect v t₀ ⁻¹' dsupport w := by
  have hsub (u : 𝓓'((⊤ : Opens E), ℂ)) :
      dsupport (hyperplaneReflectDist v t₀ u) ⊆ hyperplaneReflect v t₀ ⁻¹' dsupport u := by
    intro x hx; by_contra hx_not
    obtain ⟨s, hs_van, hs_open, hxs⟩ := (notMem_dsupport_iff _).mp hx_not
    refine (notMem_dsupport_iff x).mpr
      ⟨hyperplaneReflect v t₀ ⁻¹' s, fun φ hφ ↦ ?_,
        hs_open.preimage (contDiff_hyperplaneReflect v t₀).continuous, hxs⟩ hx
    rw [hyperplaneReflectDist_apply hv]; refine hs_van _ ?_
    rw [TestFunction.tsupport_hyperplaneReflectCLM hv]
    exact fun y hy ↦ by simpa [hv] using hφ hy
  refine Subset.antisymm (hsub w) fun x hx ↦ ?_
  have hmem : hyperplaneReflect v t₀ x ∈
      dsupport (hyperplaneReflectDist v t₀ (hyperplaneReflectDist v t₀ w)) := by
    rwa [hyperplaneReflectDist_hyperplaneReflectDist hv]
  simpa [hv] using hsub (hyperplaneReflectDist v t₀ w) hmem

/-- Localized Fourier transform of `hyperplaneReflectDist v t₀ w` for `‖v‖ = 1`:
`(hyperplaneReflectDist v t₀ w).localFourier φ η` equals `𝐞 (-(2 * t₀ * ⟪η, v⟫_ℝ))` times
`w.localFourier (hyperplaneReflectCLM hv t₀ φ) (η - (2 * ⟪η, v⟫_ℝ) • v)`. -/
theorem localFourier_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℂ)) (η : E) :
    (hyperplaneReflectDist v t₀ w).localFourier φ η =
      (𝐞 (-(2 * t₀ * ⟪η, v⟫_ℝ)) : ℂ) *
        w.localFourier (TestFunction.hyperplaneReflectCLM hv t₀ φ)
          (η - (2 * ⟪η, v⟫_ℝ) • v) := by
  let η' : E := η - (2 * ⟪η, v⟫_ℝ) • v
  set ψ₁ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    (TauCeti.contDiff_fourierAtom η) φ
  set ψ₂ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    (TauCeti.contDiff_fourierAtom η') (TestFunction.hyperplaneReflectCLM hv t₀ φ)
  have hpt₁ (x : E) : ψ₁ x = φ x * 𝐞 (-⟪x, η⟫_ℝ) := by
    simp [ψ₁, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
      -TauCeti.fourierAtom_apply]
  have hpt₂ (x : E) :
      ψ₂ x = TestFunction.hyperplaneReflectCLM hv t₀ φ x * 𝐞 (-⟪x, η'⟫_ℝ) := by
    simp [ψ₂, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
      -TauCeti.fourierAtom_apply]
  rw [localFourier_eq (hyperplaneReflectDist v t₀ w) φ hpt₁,
    localFourier_eq w (TestFunction.hyperplaneReflectCLM hv t₀ φ) hpt₂,
    complexPairing_hyperplaneReflectDist hv]
  let c : ℂ := ((𝐞 (-(2 * t₀ * ⟪η, v⟫_ℝ)) : Circle) : ℂ)
  change w.complexPairing (TestFunction.hyperplaneReflectCLM hv t₀ ψ₁) = c * w.complexPairing ψ₂
  rw [← smul_eq_mul, ← map_smul]; congr 1; ext x
  change ψ₁ (hyperplaneReflect v t₀ x) = c * ψ₂ x
  rw [hpt₁, hpt₂, TestFunction.hyperplaneReflectCLM_apply]; dsimp only [c]
  have hin : -⟪hyperplaneReflect v t₀ x, η⟫_ℝ = -(2 * t₀ * ⟪η, v⟫_ℝ) + -⟪x, η'⟫_ℝ := by
    dsimp [η']
    rw [hyperplaneReflect_apply, inner_add_left, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm v η]
    ring
  rw [hin, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]; ring

/-- Microlocal smoothness of `hyperplaneReflectDist v t₀ w` at `(x, ξ)` for `‖v‖ = 1` holds if and
only if `w` is microlocally smooth at `(hyperplaneReflect v t₀ x, ξ - (2 * ⟪ξ, v⟫_ℝ) • v)`. -/
theorem isMicrolocallySmoothAt_hyperplaneReflectDist_iff {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (x ξ : E) :
    (hyperplaneReflectDist v t₀ w).IsMicrolocallySmoothAt x ξ ↔
      w.IsMicrolocallySmoothAt (hyperplaneReflect v t₀ x) (ξ - (2 * ⟪ξ, v⟫_ℝ) • v) := by
  have hfwd (u : 𝓓'((⊤ : Opens E), ℂ)) (y ζ : E)
      (h : u.IsMicrolocallySmoothAt (hyperplaneReflect v t₀ y) (ζ - (2 * ⟪ζ, v⟫_ℝ) • v)) :
      (hyperplaneReflectDist v t₀ u).IsMicrolocallySmoothAt y ζ := by
    obtain ⟨φ, hφ, Γ, hΓ, hζ', hcone, hdec⟩ := isMicrolocallySmoothAt_iff.mp h
    let R := (hyperplaneLinearReflect hv).toContinuousLinearEquiv
    have hR_apply (z : E) : R z = z - (2 * ⟪z, v⟫_ℝ) • v := rfl
    have hR_norm (z : E) : ‖R z‖ = ‖z‖ := (hyperplaneLinearReflect hv).norm_map z
    refine isMicrolocallySmoothAt_iff.mpr
      ⟨TestFunction.hyperplaneReflectCLM hv t₀ φ, by simpa [hv] using hφ,
        R ⁻¹' Γ, hΓ.preimage R.continuous, hζ',
        fun c hc η hη ↦ by rw [mem_preimage, map_smul]; exact hcone c hc _ hη, fun N ↦ ?_⟩
    obtain ⟨C, hC⟩ := hdec N
    refine ⟨C, fun η hη ↦ ?_⟩
    rw [localFourier_hyperplaneReflectDist hv, norm_mul, Circle.norm_coe, one_mul,
      TestFunction.hyperplaneReflectCLM_hyperplaneReflectCLM, ← hR_apply η, ← hR_norm η]
    exact hC (R η) hη
  refine ⟨fun h ↦ ?_, hfwd w x ξ⟩
  have h' := hfwd (hyperplaneReflectDist v t₀ w) (hyperplaneReflect v t₀ x)
    (ξ - (2 * ⟪ξ, v⟫_ℝ) • v)
  have hrefl_ξ : (ξ - (2 * ⟪ξ, v⟫_ℝ) • v) - (2 * ⟪ξ - (2 * ⟪ξ, v⟫_ℝ) • v, v⟫_ℝ) • v = ξ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; module
  rw [hyperplaneReflect_hyperplaneReflect hv, hrefl_ξ,
    hyperplaneReflectDist_hyperplaneReflectDist hv] at h'
  exact h' h

/-- Wavefront set of a hyperplane-reflected distribution when `‖v‖ = 1`:
`(hyperplaneReflectDist v t₀ w).waveFrontSet` is the preimage of `w.waveFrontSet` under
`(x, ξ) ↦ (hyperplaneReflect v t₀ x, ξ - (2 * ⟪ξ, v⟫_ℝ) • v)`. -/
theorem waveFrontSet_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) :
    (hyperplaneReflectDist v t₀ w).waveFrontSet =
      (fun p : E × E ↦ (hyperplaneReflect v t₀ p.1, p.2 - (2 * ⟪p.2, v⟫_ℝ) • v)) ⁻¹'
        w.waveFrontSet := by
  ext ⟨x, ξ⟩
  have hne : ξ - (2 * ⟪ξ, v⟫_ℝ) • v ≠ 0 ↔ ξ ≠ 0 := by
    have hnorm : ‖ξ - (2 * ⟪ξ, v⟫_ℝ) • v‖ = ‖ξ‖ := (hyperplaneLinearReflect hv).norm_map ξ
    rw [← norm_ne_zero_iff, hnorm, norm_ne_zero_iff]
  simp [mem_waveFrontSet_iff, isMicrolocallySmoothAt_hyperplaneReflectDist_iff hv, hne]

/-- Compatibility of `hyperplaneReflectDist` with open-set restriction: if `hyperplaneReflect v t₀`
maps `U` into `V` and `w₁, w₂` agree on `V`, then `hyperplaneReflectDist v t₀ w₁` and
`hyperplaneReflectDist v t₀ w₂` agree on `U`. -/
theorem restrictCLM_hyperplaneReflectDist_eq_of_restrictCLM_eq {v : E} {t₀ : ℝ}
    {U V : Opens E} (hUV : ∀ x ∈ U, hyperplaneReflect v t₀ x ∈ V)
    {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)} (hw : (restrictCLM w₁ : 𝓓'(V, ℂ)) = restrictCLM w₂) :
    (restrictCLM (hyperplaneReflectDist v t₀ w₁) : 𝓓'(U, ℂ)) =
      restrictCLM (hyperplaneReflectDist v t₀ w₂) := by
  by_cases hv : ‖v‖ = 1
  · ext φ
    rw [restrictCLM_apply, restrictCLM_apply, hyperplaneReflectDist_apply hv,
      hyperplaneReflectDist_apply hv]
    let ψ_top : 𝓓((⊤ : Opens E), ℝ) :=
      TestFunction.hyperplaneReflectCLM hv t₀ (TestFunction.monoCLM ℝ φ)
    have hsupp : tsupport (ψ_top : E → ℝ) ⊆ V := by
      rw [TestFunction.tsupport_hyperplaneReflectCLM hv]; intro x hx
      have hcoe : ⇑(TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) = ⇑φ := by ext y; simp
      have hxU : hyperplaneReflect v t₀ x ∈ U := φ.tsupport_subset (hcoe ▸ hx)
      simpa [hv] using hUV _ hxU
    let ψV : 𝓓(V, ℝ) := ⟨ψ_top, ψ_top.contDiff, ψ_top.hasCompactSupport, hsupp⟩
    have hmono : (TestFunction.monoCLM ℝ ψV : 𝓓((⊤ : Opens E), ℝ)) = ψ_top := by ext x; simp [ψV]
    calc w₁ ψ_top = restrictCLM w₁ ψV := by rw [restrictCLM_apply, hmono]
      _ = restrictCLM w₂ ψV := by rw [hw]
      _ = w₂ ψ_top := by rw [restrictCLM_apply, hmono]
  · simp [hyperplaneReflectDist_of_norm_ne_one hv]

/-- Odd symmetrization `w⋆ = w - hyperplaneReflectDist v t₀ w` of a distribution `w` across the
hyperplane `{x : E | ⟪x, v⟫_ℝ = t₀}`. -/
@[expose] def oddSymmExt (v : E) (t₀ : ℝ) (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) :=
  w - hyperplaneReflectDist v t₀ w

/-- Definitional equation for `Distribution.oddSymmExt`. -/
theorem oddSymmExt_def (v : E) (t₀ : ℝ) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    oddSymmExt v t₀ w = w - hyperplaneReflectDist v t₀ w := rfl

@[simp, grind =] theorem oddSymmExt_apply {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    oddSymmExt v t₀ w φ = w φ - w (TestFunction.hyperplaneReflectCLM hv t₀ φ) := by
  simp [oddSymmExt_def, hv]

@[simp] theorem complexPairing_oddSymmExt {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (oddSymmExt v t₀ w).complexPairing φ =
      w.complexPairing φ - w.complexPairing (TestFunction.hyperplaneReflectCLM hv t₀ φ) := by
  rw [oddSymmExt_def, sub_eq_add_neg, ← neg_one_smul ℂ (hyperplaneReflectDist v t₀ w),
    complexPairing_add, complexPairing_smul, complexPairing_hyperplaneReflectDist hv]
  ring

/-- Odd symmetry of `oddSymmExt v t₀ w` across `{x : E | ⟪x, v⟫_ℝ = t₀}` when `‖v‖ = 1`:
`hyperplaneReflectDist v t₀ (oddSymmExt v t₀ w) = -oddSymmExt v t₀ w`. -/
@[simp] theorem hyperplaneReflectDist_oddSymmExt {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) :
    hyperplaneReflectDist v t₀ (oddSymmExt v t₀ w) = -oddSymmExt v t₀ w := by
  rw [oddSymmExt_def, map_sub, hyperplaneReflectDist_hyperplaneReflectDist hv, neg_sub]

/-- If `w` has compact support and `‖v‖ = 1`, then `oddSymmExt v t₀ w` has compact support. -/
theorem isCompact_dsupport_oddSymmExt {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    IsCompact (dsupport (oddSymmExt v t₀ w)) := by
  have himg : hyperplaneReflect v t₀ ⁻¹' dsupport w = hyperplaneReflect v t₀ '' dsupport w := by
    ext x; constructor
    · exact fun hx ↦ ⟨hyperplaneReflect v t₀ x, hx, hyperplaneReflect_hyperplaneReflect hv t₀ x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [hv] using hy
  have hcpt_union : IsCompact (dsupport w ∪ dsupport (hyperplaneReflectDist v t₀ w)) := by
    rw [dsupport_hyperplaneReflectDist hv, himg]
    exact hw.union (hw.image (contDiff_hyperplaneReflect v t₀).continuous)
  refine hcpt_union.of_isClosed_subset isClosed_dsupport fun x hx ↦ ?_
  rw [oddSymmExt_def, sub_eq_add_neg] at hx
  have hcoe : (⇑(w + -hyperplaneReflectDist v t₀ w) : 𝓓((⊤ : Opens E), ℝ) → ℂ) =
      ⇑w + ⇑(-hyperplaneReflectDist v t₀ w) := rfl
  rcases dsupport_add_subset ⇑w ⇑(-hyperplaneReflectDist v t₀ w) (hcoe ▸ hx) with h₁ | h₂
  · exact Or.inl h₁
  · exact Or.inr (dsupport_subset_dsupport (fun _ _ hs φ hφ ↦ by simp [hs φ hφ]) h₂)

/-- Any distribution `u` that is odd under `hyperplaneReflectDist v t₀` (`‖v‖ = 1`) has vanishing
localized Fourier transform on `(ℝ ∙ v)ᗮ` for every reflection-even cutoff `χ`. -/
theorem localFourier_eq_zero_of_hyperplaneReflectDist_eq_neg {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {u : 𝓓'((⊤ : Opens E), ℂ)} (hu : hyperplaneReflectDist v t₀ u = -u)
    {χ : 𝓓((⊤ : Opens E), ℂ)} (hχ : TestFunction.hyperplaneReflectCLM hv t₀ χ = χ)
    {η : E} (hη : η ∈ (ℝ ∙ v)ᗮ) :
    u.localFourier χ η = 0 := by
  have hηv : ⟪η, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hη
  have hneg : (-u).localFourier χ η = -u.localFourier χ η := by
    rw [← neg_one_smul ℂ u, localFourier_smul, neg_one_mul]
  have hrefl : (hyperplaneReflectDist v t₀ u).localFourier χ η = u.localFourier χ η := by
    rw [localFourier_hyperplaneReflectDist hv, hχ, hηv]; simp
  have heq : u.localFourier χ η = -u.localFourier χ η :=
    hrefl.symm.trans ((congrArg (fun S : 𝓓'((⊤ : Opens E), ℂ) ↦ S.localFourier χ η) hu).trans hneg)
  linear_combination (2⁻¹ : ℂ) * heq

/-- When `χ` is reflection-even (`hyperplaneReflectCLM hv t₀ χ = χ`) and `η ∈ (ℝ ∙ v)ᗮ`, the
localized Fourier transform `(oddSymmExt v t₀ w).localFourier χ η` vanishes. -/
theorem localFourier_oddSymmExt_eq_zero_of_mem_orthogonal {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (w : 𝓓'((⊤ : Opens E), ℂ)) {χ : 𝓓((⊤ : Opens E), ℂ)}
    (hχ : TestFunction.hyperplaneReflectCLM hv t₀ χ = χ) {η : E} (hη : η ∈ (ℝ ∙ v)ᗮ) :
    (oddSymmExt v t₀ w).localFourier χ η = 0 :=
  localFourier_eq_zero_of_hyperplaneReflectDist_eq_neg hv
    (hyperplaneReflectDist_oddSymmExt hv t₀ w) hχ hη
end GeneralInnerSymmetry

section FiniteDimSymmetry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `dsupport w` lies strictly below `{x : E | ⟪x, v⟫_ℝ = t₀}` and `‖v‖ = 1`, the reflected
distribution `hyperplaneReflectDist v t₀ w` vanishes upon restriction to `openHalfSpaceLt v t₀`. -/
theorem restrictCLM_hyperplaneReflectDist_openHalfSpaceLt_eq_zero {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (ht₀ : ∀ x ∈ dsupport w, ⟪x, v⟫_ℝ < t₀) :
    (restrictCLM (hyperplaneReflectDist v t₀ w) : 𝓓'(openHalfSpaceLt v t₀, ℂ)) = 0 := by
  ext φ; rw [zero_apply, restrictCLM_apply]
  refine map_eq_zero_of_disjoint_dsupport (hyperplaneReflectDist v t₀ w)
    (disjoint_left.mpr fun x hxφ hxr ↦ ?_)
  rw [dsupport_hyperplaneReflectDist hv, mem_preimage] at hxr
  have hcoe : ⇑(TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) = ⇑φ := by ext y; simp
  have hx_lt : ⟪x, v⟫_ℝ < t₀ := φ.tsupport_subset (hcoe ▸ hxφ)
  have hrefl_lt := ht₀ _ hxr
  rw [inner_hyperplaneReflect_right hv] at hrefl_lt; linarith

/-- On `openHalfSpaceLt v t₀ = {x : E | ⟪x, v⟫_ℝ < t₀}`, `oddSymmExt v t₀ w` agrees with `w`
whenever `‖v‖ = 1` and `dsupport w ⊆ {x : E | ⟪x, v⟫_ℝ < t₀}`. -/
theorem restrictCLM_oddSymmExt_openHalfSpaceLt {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (ht₀ : ∀ x ∈ dsupport w, ⟪x, v⟫_ℝ < t₀) :
    (restrictCLM (oddSymmExt v t₀ w) : 𝓓'(openHalfSpaceLt v t₀, ℂ)) = restrictCLM w := by
  rw [oddSymmExt_def, map_sub, restrictCLM_hyperplaneReflectDist_openHalfSpaceLt_eq_zero hv ht₀,
    sub_zero]

/-- If `‖v‖ = 1`, `η₀ ∈ (ℝ ∙ v)ᗮ`, and `w.waveFrontSet` contains no covector with fiber component
`η₀`, then `(oddSymmExt v t₀ w).waveFrontSet` also contains no covector with fiber component
`η₀`. -/
theorem waveFrontSet_oddSymmExt_inter_singleton_eq_empty {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} {η₀ : E} (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ)
    (hwf : w.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅) :
    (oddSymmExt v t₀ w).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ := by
  refine subset_empty_iff.mp ?_
  rintro ⟨x, η⟩ ⟨hp_wf, _, hη_eq⟩
  have hη_val : η = η₀ := hη_eq
  rw [hη_val, oddSymmExt_def] at hp_wf
  rcases waveFrontSet_sub_subset w (hyperplaneReflectDist v t₀ w) hp_wf with h₁ | h₂
  · exact eq_empty_iff_forall_notMem.mp hwf _ ⟨h₁, mem_univ x, rfl⟩
  · rw [waveFrontSet_hyperplaneReflectDist hv, mem_preimage] at h₂; dsimp only at h₂
    have huv : ⟪η₀, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hη₀
    rw [huv, mul_zero, zero_smul, sub_zero] at h₂
    exact eq_empty_iff_forall_notMem.mp hwf _ ⟨h₂, mem_univ _, rfl⟩
end FiniteDimSymmetry

/-! ### 4. Parametric Directional Derivatives of `localFourier` and `τ`-Convex Cone Decay -/

section ParametricLocalFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- Parametric directional derivative of `s ↦ u.localFourier χ (η + s • v)` at `τ : ℝ` in terms of
`Distribution.smulLeftCLM`: `d/ds|_{s = τ} u.localFourier χ (η + s • v)` equals
`-(2 * Real.pi * Complex.I)` times
`(smulLeftCLM (contDiff_id.inner ℝ contDiff_const) u).localFourier χ (η + τ • v)`. -/
theorem hasDerivAt_localFourier_add_smul_smulLeftCLM (u : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ))
    (η v : E) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u.localFourier χ (η + s • v))
      (-(2 * Real.pi * Complex.I) *
        (smulLeftCLM (g := fun x : E ↦ ⟪x, v⟫_ℝ) (contDiff_id.inner ℝ contDiff_const)
          u).localFourier χ (η + τ • v)) τ := by
  let w : E → ℂ := fun x ↦ -(2 * Real.pi * Complex.I) * (⟪x, v⟫_ℝ : ℂ)
  have hw_smooth : ContDiff ℝ ∞ w :=
    contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))
  let F : (ℝ × E) × ℝ → ℂ := fun q ↦ Complex.exp ((q.2 : ℂ) * (q.1.1 : ℂ) * w q.1.2)
  have hF_smooth : ContDiff ℝ ∞ F := Complex.contDiff_exp.comp
    (((ofRealCLM.contDiff.comp contDiff_snd).mul
      (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst))).mul
      (hw_smooth.comp (contDiff_snd.comp contDiff_fst)))
  let α := unitInterval
  have hα_int : Integrable (fun _ : α ↦ (1 : ℝ)) (volume : Measure α) := integrable_const 1
  let Q : ℝ × E → ℂ := fun p ↦ ∫ y : α, (1 : ℝ) • F (p, y.1)
  have hQ_smooth : ContDiff ℝ ∞ Q := contDiffOn_univ.mp <|
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hα_int continuous_subtype_val isOpen_univ
      hF_smooth.contDiffOn fun _ _ _ ↦ trivial
  have hQ_eq (h : ℝ) (x : E) : Q (h, x) = ∫ r in (0 : ℝ)..1,
      Complex.exp ((r : ℂ) * ((h : ℂ) * w x)) := by
    dsimp only [Q, F, α]; simp only [one_smul, mul_assoc]
    exact (TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun r : ℝ ↦ Complex.exp ((r : ℂ) * ((h : ℂ) * w x)))).symm
  have hQ_zero (x : E) : Q (0, x) = 1 := by rw [hQ_eq]; simp
  have hQ_ftc (h : ℝ) (x : E) :
      (h : ℂ) * w x * Q (h, x) = Complex.exp ((h : ℂ) * w x) - 1 := by
    let z : ℂ := (h : ℂ) * w x
    change z * Q (h, x) = Complex.exp z - 1
    rw [hQ_eq, ← intervalIntegral.integral_const_mul]
    have hder (r : ℝ) (_ : r ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * z))
          (z * Complex.exp ((r : ℂ) * z)) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const z
      simpa [mul_comm] using hlin.cexp
    have hcont : ContinuousOn (fun r : ℝ ↦ z * Complex.exp ((r : ℂ) * z))
        (Set.uIcc (0 : ℝ) 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]; simp [z]
  let Φ_val : ℝ × E → ℂ := fun p ↦ w p.2 * χ p.2 * TauCeti.fourierAtom (η + τ • v) p.2 * Q p
  have hΦ_smooth : ContDiff ℝ ∞ Φ_val :=
    (((hw_smooth.comp contDiff_snd).mul (χ.contDiff.comp contDiff_snd)).mul
      ((TauCeti.contDiff_fourierAtom (η + τ • v)).comp contDiff_snd)).mul hQ_smooth
  have hΦ_supp (h : ℝ) : tsupport (fun x ↦ Φ_val (h, x)) ⊆ tsupport χ :=
    closure_minimal (fun _ hx ↦ subset_tsupport χ fun h0 ↦ hx (by simp [Φ_val, h0]))
      (isClosed_tsupport χ)
  let Φ : ℝ → 𝓓(Ω, ℂ) := fun h ↦
    ⟨fun x ↦ Φ_val (h, x), hΦ_smooth.comp (contDiff_const.prodMk contDiff_id),
      χ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hΦ_supp h),
      (hΦ_supp h).trans χ.tsupport_subset⟩
  have hΦ_cont : Continuous Φ :=
    TestFunction.continuous_of_contDiff_uncurry χ.hasCompactSupport.isCompact χ.tsupport_subset
      hΦ_supp hΦ_smooth
  have hpair_zero : u.complexPairing (Φ 0) = -(2 * Real.pi * Complex.I) *
      (smulLeftCLM (g := fun x : E ↦ ⟪x, v⟫_ℝ) (contDiff_id.inner ℝ contDiff_const)
        u).localFourier χ (η + τ • v) := by
    rw [localFourier_smulLeftCLM]
    let ψ₀ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom (η + τ • v))
      (TestFunction.smulLeftCLM (contDiff_id.inner ℝ (contDiff_const (c := v))) χ)
    rw [localFourier_eq u _ (ψ := ψ₀) fun x ↦ by
      simp [ψ₀, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
        -TauCeti.fourierAtom_apply]]
    rw [← smul_eq_mul, ← map_smul]; congr 1; ext x
    change Φ_val (0, x) = -(2 * Real.pi * Complex.I) * ψ₀ x
    simp only [Φ_val, hQ_zero, mul_one, w, ψ₀, TestFunction.bilinLeftCLM_apply,
      ContinuousLinearMap.mul_apply', TestFunction.smulLeftCLM_apply, Complex.real_smul, id_eq]
    ring
  have hdiff_quot (h : ℝ) :
      u.localFourier χ (η + (τ + h) • v) - u.localFourier χ (η + τ • v) =
        (h : ℂ) * u.complexPairing (Φ h) := by
    let ψ₁ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom (η + (τ + h) • v)) χ
    let ψ₀ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom (η + τ • v)) χ
    rw [localFourier_eq u χ (ψ := ψ₁) (fun x ↦ by
        simp [ψ₁, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
          -TauCeti.fourierAtom_apply]),
      localFourier_eq u χ (ψ := ψ₀) (fun x ↦ by
        simp [ψ₀, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
          -TauCeti.fourierAtom_apply]),
      ← map_sub, ← smul_eq_mul, ← map_smul]
    congr 1; ext x
    change ψ₁ x - ψ₀ x = (h : ℂ) * Φ_val (h, x)
    have hexp : TauCeti.fourierAtom (η + (τ + h) • v) x =
        TauCeti.fourierAtom (η + τ • v) x * Complex.exp ((h : ℂ) * w x) := by
      rw [show η + (τ + h) • v = (η + τ • v) + h • v by module, TauCeti.fourierAtom_add_left]
      congr 1; rw [TauCeti.fourierAtom_apply, real_inner_smul_right]; congr 1
      dsimp [w]; push_cast; ring
    calc ψ₁ x - ψ₀ x
        = χ x * TauCeti.fourierAtom (η + τ • v) x * (Complex.exp ((h : ℂ) * w x) - 1) := by
          simp only [ψ₁, ψ₀, TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', hexp]
          ring
      _ = χ x * TauCeti.fourierAtom (η + τ • v) x * ((h : ℂ) * w x * Q (h, x)) := by rw [hQ_ftc]
      _ = (h : ℂ) * Φ_val (h, x) := by dsimp [Φ_val]; ring
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsl : (fun h : ℝ ↦ h⁻¹ • (u.localFourier χ (η + (τ + h) • v) -
      u.localFourier χ (η + τ • v))) =ᶠ[𝓝[≠] (0 : ℝ)] fun h ↦ u.complexPairing (Φ h) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [hdiff_quot h, Complex.real_smul]; push_cast
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh) _
  rw [tendsto_congr' hsl, ← hpair_zero]
  exact ((u.complexPairing.continuous.comp hΦ_cont).tendsto 0).mono_left nhdsWithin_le_nhds
end ParametricLocalFourier

section FiniteDimFourierCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- When a test function `χ : 𝓓(Ω, ℂ)` equals `1` on a neighborhood of `dsupport u`, the localized
Fourier transform of `∂_{v} u` equals `(2 * π * I * ⟪ξ, v⟫_ℝ) * u.localFourier χ ξ`. -/
theorem localFourier_lineDerivOp_of_eq_one_near_dsupport (u : 𝓓'(Ω, ℂ)) (v : E) {χ : 𝓓(Ω, ℂ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport u), χ x = 1) (ξ : E) :
    (∂_{v} u).localFourier χ ξ =
      (2 * Real.pi * Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * u.localFourier χ ξ := by
  rw [localFourier_lineDerivOp, real_inner_comm v ξ]
  suffices hzero : u.localFourier (∂_{v} χ) ξ = 0 by rw [hzero, sub_zero]
  set ψ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    (TauCeti.contDiff_fourierAtom ξ) (∂_{v} χ)
  rw [localFourier_eq u (∂_{v} χ) (ψ := ψ) (fun x ↦ by
    simp [ψ, TestFunction.bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar,
      -TauCeti.fourierAtom_apply]), ← map_zero u.complexPairing]
  refine complexPairing_eq_of_eventuallyEq u ?_
  obtain ⟨U, hUo, huU, hU1⟩ := mem_nhdsSet_iff_exists.mp hχ
  refine mem_nhdsSet_iff_exists.mpr ⟨U, hUo, huU, fun x hx ↦ ?_⟩
  have hev : (χ : E → ℂ) =ᶠ[𝓝 x] fun _ ↦ 1 :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) fun y hy ↦ hU1 hy
  let dχ : 𝓓(Ω, ℂ) := ∂_{v} χ
  have hd0 : dχ x = 0 := by
    dsimp only [dχ]; rw [TestFunction.lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]; simp
  change dχ x * TauCeti.fourierAtom ξ x = 0; rw [hd0, zero_mul]

/-- Parametric directional derivative of `s ↦ u.localFourier χ (η + s • v)` at `τ : ℝ` in terms of
`Distribution.smulLeftOnCLM`: `d/ds|_{s = τ} u.localFourier χ (η + s • v)` equals
`-(2 * Real.pi * Complex.I)` times
`(smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ)) ... u).localFourier χ (η + τ • v)`. -/
theorem hasDerivAt_localFourier_add_smul (u : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) (η v : E) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u.localFourier χ (η + s • v))
      (-(2 * Real.pi * Complex.I) *
        (smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
          ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn)
          u).localFourier χ (η + τ • v)) τ := by
  have heq : smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn) u =
      smulLeftCLM (g := fun x : E ↦ ⟪x, v⟫_ℝ) (contDiff_id.inner ℝ contDiff_const) u :=
    smulLeftOnCLM_ofReal_eq_smulLeftCLM (contDiff_id.inner ℝ contDiff_const) u
  rw [heq]; exact hasDerivAt_localFourier_add_smul_smulLeftCLM u χ η v τ

/-- Off the orthogonal hyperplane (`τ ≠ 0`), when `‖v‖ = 1`, `η ∈ (ℝ ∙ v)ᗮ`, and `χ = 1` near
`dsupport u`, `u.localFourier χ (η + τ • v)` is given by dividing
`(∂_{v} u).localFourier χ (η + τ • v)` by `2 * π * I * τ`. -/
theorem localFourier_eq_div_of_lineDerivOp {v : E} (hv : ‖v‖ = 1) (u : 𝓓'(Ω, ℂ)) {χ : 𝓓(Ω, ℂ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport u), χ x = 1) {η : E} (hη : η ∈ (ℝ ∙ v)ᗮ) {τ : ℝ}
    (hτ : τ ≠ 0) :
    u.localFourier χ (η + τ • v) =
      (∂_{v} u).localFourier χ (η + τ • v) / (2 * Real.pi * Complex.I * (τ : ℂ)) := by
  have hηv : ⟪η, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hη
  have hin : ⟪η + τ • v, v⟫_ℝ = τ := by
    rw [inner_add_left, real_inner_smul_left, hηv, real_inner_self_eq_norm_sq, hv]; ring
  have hne : (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ)
  rw [localFourier_lineDerivOp_of_eq_one_near_dsupport u v hχ (η + τ • v), hin,
    mul_div_cancel_left₀ _ hne]

/-- L'Hôpital evaluation on `(ℝ ∙ v)ᗮ` (`τ = 0`): when `‖v‖ = 1`, `χ = 1` near `dsupport u`,
`η ∈ (ℝ ∙ v)ᗮ`, and `(∂_{v} u).localFourier χ η = 0`, `u.localFourier χ η` equals
`-(smulLeftOnCLM (g := fun x ↦ (⟪x, v⟫_ℝ : ℂ)) ... (∂_{v} u)).localFourier χ η`. -/
theorem localFourier_eq_neg_smulLeftOnCLM_of_mem_orthogonal {v : E} (hv : ‖v‖ = 1) (u : 𝓓'(Ω, ℂ))
    {χ : 𝓓(Ω, ℂ)} (hχ : ∀ᶠ x in 𝓝ˢ (dsupport u), χ x = 1) {η : E} (hη : η ∈ (ℝ ∙ v)ᗮ)
    (hvan : (∂_{v} u).localFourier χ η = 0) :
    u.localFourier χ η =
      -(smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
        ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn)
        (∂_{v} u)).localFourier χ η := by
  have hηv : ⟪η, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hη
  have hder := hasDerivAt_localFourier_add_smul (∂_{v} u) χ η v 0
  rw [zero_smul, add_zero] at hder
  have hlim₁ := hasDerivAt_iff_tendsto_slope_zero.mp hder
  have hsl : (fun τ : ℝ ↦ τ⁻¹ • ((∂_{v} u).localFourier χ (η + (0 + τ) • v) -
      (∂_{v} u).localFourier χ (η + (0 : ℝ) • v))) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun τ : ℝ ↦ (2 * Real.pi * Complex.I) * u.localFourier χ (η + τ • v) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    simp only [zero_add, zero_smul, add_zero, hvan, sub_zero, Complex.real_smul]
    rw [localFourier_lineDerivOp_of_eq_one_near_dsupport u v hχ (η + τ • v)]
    have hin : ⟪η + τ • v, v⟫_ℝ = τ := by
      rw [inner_add_left, real_inner_smul_left, hηv, real_inner_self_eq_norm_sq, hv]; ring
    rw [hin]; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    push_cast; field_simp [hτc]
  have hlim₂ : Tendsto (fun τ : ℝ ↦ (2 * Real.pi * Complex.I) * u.localFourier χ (η + τ • v))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((2 * Real.pi * Complex.I) * u.localFourier χ η)) := by
    have hcont : Continuous fun τ : ℝ ↦ (2 * Real.pi * Complex.I) * u.localFourier χ (η + τ • v) :=
      continuous_const.mul ((continuous_localFourier u χ).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (hlim₁.congr' hsl) hlim₂
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ h2pi; linear_combination -heq

/-- **`τ`-convex cone fundamental-theorem-of-calculus estimate.** Suppose `‖v‖ = 1`, `χ = 1` near
`dsupport u`, `(∂_{v} u).localFourier χ` vanishes on `(ℝ ∙ v)ᗮ`, and `η₀ ∈ (ℝ ∙ v)ᗮ \ {0}` lies in
an open cone `Γ₀` on which `(⟪·, v⟫_ℝ (∂_{v} u)).localFourier χ` decays rapidly. Then there exists
an open cone `Γ ⊆ Γ₀` containing `η₀` that is monotonic/convex along `v`-lines (`|s| ≤ |τ|` keeps
`η + s • v ∈ Γ` whenever `η ∈ (ℝ ∙ v)ᗮ` and `η + τ • v ∈ Γ`) on which `u.localFourier χ` decays
rapidly of every order `N`. -/
theorem exists_cone_rapidDecay_localFourier_of_lineDerivOp {v : E} (hv : ‖v‖ = 1) (u : 𝓓'(Ω, ℂ))
    {χ : 𝓓(Ω, ℂ)} (hχ : ∀ᶠ x in 𝓝ˢ (dsupport u), χ x = 1)
    (hvan : ∀ η ∈ (ℝ ∙ v)ᗮ, (∂_{v} u).localFourier χ η = 0)
    {η₀ : E} (hη₀_perp : η₀ ∈ (ℝ ∙ v)ᗮ) (hη₀_ne : η₀ ≠ 0)
    {Γ₀ : Set E} (hΓ₀_open : IsOpen Γ₀) (hη₀_Γ₀ : η₀ ∈ Γ₀)
    (hΓ₀_cone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ₀, t • ζ ∈ Γ₀)
    (hdecay : ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ₀,
      (1 + ‖ζ‖) ^ N *
        ‖(smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
          ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn)
          (∂_{v} u)).localFourier χ ζ‖ ≤ C) :
    ∃ Γ : Set E, Γ ⊆ Γ₀ ∧ IsOpen Γ ∧ η₀ ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
      (∀ η ∈ (ℝ ∙ v)ᗮ, ∀ τ s : ℝ, η + τ • v ∈ Γ → |s| ≤ |τ| → η + s • v ∈ Γ) ∧
      ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ N * ‖u.localFourier χ ζ‖ ≤ C := by
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hΓ₀_open η₀ hη₀_Γ₀
  have hη₀_pos : 0 < ‖η₀‖ := norm_pos_iff.mpr hη₀_ne
  let ε : ℝ := min (r₀ / 2) (‖η₀‖ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr₀_pos) (half_pos hη₀_pos)
  have hε_r₀ : ε < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hε_norm : ε ≤ ‖η₀‖ / 2 := min_le_right _ _
  set Γ : Set E := ⋃ c ∈ Set.Ioi (0 : ℝ), (c • ·) ⁻¹' Metric.ball η₀ ε
  have hmem_Γ {ζ : E} : ζ ∈ Γ ↔ ∃ c : ℝ, 0 < c ∧ dist (c • ζ) η₀ < ε := by simp [Γ]
  have hΓ_sub : Γ ⊆ Γ₀ := fun ζ hζ ↦ by
    obtain ⟨c, hc, hcζ⟩ := hmem_Γ.mp hζ
    have hball : c • ζ ∈ Γ₀ := hr₀_ball (Metric.mem_ball.mpr (hcζ.trans hε_r₀))
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hΓ₀_cone c⁻¹ (inv_pos.mpr hc) _ hball
  have hΓ_open : IsOpen Γ :=
    isOpen_biUnion fun c _ ↦ Metric.isOpen_ball.preimage (continuous_const_smul c)
  have hη₀_Γ : η₀ ∈ Γ := hmem_Γ.mpr ⟨1, one_pos, by simpa using hε_pos⟩
  have hΓ_cone (t : ℝ) (ht : 0 < t) (ζ : E) (hζ : ζ ∈ Γ) : t • ζ ∈ Γ := by
    obtain ⟨c, hc, hcζ⟩ := hmem_Γ.mp hζ
    exact hmem_Γ.mpr ⟨c / t, div_pos hc ht, by rwa [smul_smul, div_mul_cancel₀ _ ht.ne']⟩
  have hpyth {w : E} (hw : w ∈ (ℝ ∙ v)ᗮ) (r : ℝ) : ‖w + r • v‖ ^ 2 = ‖w‖ ^ 2 + r ^ 2 := by
    have hwv : ⟪w, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
    rw [norm_add_sq_real, real_inner_smul_right, hwv, norm_smul, Real.norm_eq_abs, hv, mul_one,
      sq_abs]; ring
  have hΓ_slice (η : E) (hη : η ∈ (ℝ ∙ v)ᗮ) (τ s : ℝ) (hτ_mem : η + τ • v ∈ Γ)
      (hsτ : |s| ≤ |τ|) : η + s • v ∈ Γ := by
    obtain ⟨c, hc, hcτ⟩ := hmem_Γ.mp hτ_mem
    refine hmem_Γ.mpr ⟨c, hc, ?_⟩; rw [dist_eq_norm] at hcτ ⊢
    have hw : c • η - η₀ ∈ (ℝ ∙ v)ᗮ := Submodule.sub_mem _ (Submodule.smul_mem _ c hη) hη₀_perp
    have hdecomp (r : ℝ) : c • (η + r • v) - η₀ = (c • η - η₀) + (c * r) • v := by module
    have hsq_le : (c * s) ^ 2 ≤ (c * τ) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr hsτ) (sq_nonneg c)
    have hnorm_sq : ‖c • (η + s • v) - η₀‖ ^ 2 < ε ^ 2 := by
      rw [hdecomp s, hpyth hw (c * s)]
      have hτ_sq : ‖(c • η - η₀) + (c * τ) • v‖ ^ 2 < ε ^ 2 := by
        rw [← hdecomp τ]
        exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε_pos])
      linarith [hpyth hw (c * τ)]
    nlinarith [norm_nonneg (c • (η + s • v) - η₀)]
  have haperture (η : E) (hη : η ∈ (ℝ ∙ v)ᗮ) (τ : ℝ) (hτ_mem : η + τ • v ∈ Γ) : |τ| ≤ ‖η‖ := by
    obtain ⟨c, hc, hcτ⟩ := hmem_Γ.mp hτ_mem; rw [dist_eq_norm] at hcτ
    have hw : c • η - η₀ ∈ (ℝ ∙ v)ᗮ := Submodule.sub_mem _ (Submodule.smul_mem _ c hη) hη₀_perp
    have hdecomp : c • (η + τ • v) - η₀ = (c • η - η₀) + (c * τ) • v := by module
    have hsq : ‖c • η - η₀‖ ^ 2 + (c * τ) ^ 2 < ε ^ 2 := by
      rw [← hpyth hw (c * τ), ← hdecomp]
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε_pos])
    have hu_lt : ‖c • η - η₀‖ < ε := by nlinarith [sq_nonneg (c * τ), norm_nonneg (c • η - η₀)]
    have hcτ_lt : c * |τ| < ε := by
      have : (c * |τ|) ^ 2 = (c * τ) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
      nlinarith [sq_nonneg ‖c • η - η₀‖, abs_nonneg τ]
    have hcη_gt : ‖η₀‖ / 2 < c * ‖η‖ := by
      have htri : ‖η₀‖ ≤ ‖c • η‖ + ‖η₀ - c • η‖ := norm_le_norm_add_norm_sub' η₀ (c • η)
      rw [norm_smul, Real.norm_of_nonneg hc.le, norm_sub_rev] at htri; linarith
    exact (lt_of_mul_lt_mul_left (by linarith : c * |τ| < c * ‖η‖) hc.le).le
  refine ⟨Γ, hΓ_sub, hΓ_open, hη₀_Γ, hΓ_cone, hΓ_slice, fun N ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hdecay N
  let C : ℝ := max C₀ 0; have hC_nn : 0 ≤ C := le_max_right _ _
  refine ⟨(2 : ℝ) ^ N * C, fun ζ hζ ↦ ?_⟩
  let η : E := TauCeti.orthoProjPerp v ζ
  have hη_perp : η ∈ (ℝ ∙ v)ᗮ := TauCeti.orthoProjPerp_mem_orthogonal hv ζ
  let τ : ℝ := ⟪ζ, v⟫_ℝ
  have hζ_eq : η + τ • v = ζ := by simp [η, τ, TauCeti.orthoProjPerp_apply]
  have hτ_mem : η + τ • v ∈ Γ := hζ_eq.symm ▸ hζ
  by_cases hτ : τ = 0
  · have hζ_η : ζ = η := by rw [← hζ_eq, hτ, zero_smul, add_zero]
    rw [hζ_η, localFourier_eq_neg_smulLeftOnCLM_of_mem_orthogonal hv u hχ hη_perp
      (hvan η hη_perp), norm_neg]
    have h₁ := (hC₀ η (hΓ_sub (hζ_η ▸ hζ))).trans (le_max_left _ 0)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    nlinarith
  · let G : ℝ → ℂ := fun s ↦ (∂_{v} u).localFourier χ (η + s • v)
    let tw := smulLeftOnCLM (g := fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn)
      (∂_{v} u)
    let H : ℝ → ℂ := fun s ↦ -(2 * Real.pi * Complex.I) * tw.localFourier χ (η + s • v)
    let M : ℝ := 2 * Real.pi * (2 : ℝ) ^ N * C / (1 + ‖ζ‖) ^ N
    have hpos_ζ : 0 < (1 + ‖ζ‖) ^ N := by positivity
    have hH_le (s : ℝ) (hs : s ∈ Set.uIcc 0 τ) : ‖H s‖ ≤ M := by
      have hsτ : |s| ≤ |τ| := by
        rcases le_total 0 τ with h0τ | hτ0
        · rw [Set.uIcc_of_le h0τ] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0τ]; exact hs.2
        · rw [Set.uIcc_of_ge hτ0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hτ0]; linarith [hs.1]
      have hs_Γ₀ : η + s • v ∈ Γ₀ := hΓ_sub (hΓ_slice η hη_perp τ s hτ_mem hsτ)
      have hη_le_s : ‖η‖ ≤ ‖η + s • v‖ := by
        nlinarith [hpyth hη_perp s, sq_nonneg s, norm_nonneg η, norm_nonneg (η + s • v)]
      have h1_le : 1 + ‖ζ‖ ≤ 2 * (1 + ‖η + s • v‖) := by
        have htri : ‖ζ‖ ≤ ‖η‖ + |τ| := by
          rw [← hζ_eq]; refine (norm_add_le η (τ • v)).trans ?_
          rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
        linarith [haperture η hη_perp τ hτ_mem]
      have hnorm_H : ‖H s‖ = 2 * Real.pi * ‖tw.localFourier χ (η + s • v)‖ := by
        dsimp [H]
        rw [norm_mul, norm_neg, show ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi by
          simp [abs_of_pos Real.pi_pos]]
      rw [le_div_iff₀ hpos_ζ, mul_comm, hnorm_H]
      calc (1 + ‖ζ‖) ^ N * (2 * Real.pi * ‖tw.localFourier χ (η + s • v)‖)
          ≤ (2 * (1 + ‖η + s • v‖)) ^ N * (2 * Real.pi * ‖tw.localFourier χ (η + s • v)‖) := by
            gcongr
        _ = 2 * Real.pi * (2 : ℝ) ^ N *
              ((1 + ‖η + s • v‖) ^ N * ‖tw.localFourier χ (η + s • v)‖) := by rw [mul_pow]; ring
        _ ≤ 2 * Real.pi * (2 : ℝ) ^ N * C := by
            gcongr; exact (hC₀ _ hs_Γ₀).trans (le_max_left _ _)
    have hmvt : ‖G τ - G 0‖ ≤ M * ‖τ - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hasDerivAt_localFourier_add_smul (∂_{v} u) χ η v s).hasDerivWithinAt)
        (fun s hs ↦ hH_le s hs) (convex_uIcc 0 τ) Set.left_mem_uIcc Set.right_mem_uIcc
    have hG0 : G 0 = 0 := by dsimp [G]; rw [zero_smul, add_zero]; exact hvan η hη_perp
    rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hdiv : u.localFourier χ ζ = G τ / (2 * Real.pi * Complex.I * (τ : ℂ)) := by
      rw [← hζ_eq]; exact localFourier_eq_div_of_lineDerivOp hv u hχ hη_perp hτ
    rw [hdiv, norm_div]
    have hden : ‖2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)‖ = 2 * Real.pi * |τ| := by
      simp [abs_of_pos Real.pi_pos]
    have hden_pos : 0 < 2 * Real.pi * |τ| := by
      have := Real.pi_pos; have := abs_pos.mpr hτ; positivity
    rw [hden, mul_div_assoc', div_le_iff₀ hden_pos]
    have hmul : (1 + ‖ζ‖) ^ N * ‖G τ‖ ≤ 2 * Real.pi * (2 : ℝ) ^ N * C * |τ| := by
      have hmvt' := mul_le_mul_of_nonneg_left hmvt hpos_ζ.le
      have hM_simp : (1 + ‖ζ‖) ^ N * (M * |τ|) = 2 * Real.pi * (2 : ℝ) ^ N * C * |τ| := by
        dsimp [M]; field_simp [hpos_ζ.ne']
      linarith
    calc (1 + ‖ζ‖) ^ N * ‖G τ‖ ≤ 2 * Real.pi * (2 : ℝ) ^ N * C * |τ| := hmul
      _ = (2 : ℝ) ^ N * C * (2 * Real.pi * |τ|) := by ring

private theorem exists_cone_rapidDecay_localFourier_of_forall_isMicrolocallySmoothAt
    {T : 𝓓'((⊤ : Opens E), ℂ)} {η₀ : E} (hT : ∀ x : E, T.IsMicrolocallySmoothAt x η₀)
    (χ : 𝓓((⊤ : Opens E), ℂ)) :
    ∃ Γ₀ : Set E, IsOpen Γ₀ ∧ η₀ ∈ Γ₀ ∧ (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ₀, t • ζ ∈ Γ₀) ∧
      ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ₀, (1 + ‖ζ‖) ^ N * ‖T.localFourier χ ζ‖ ≤ C := by
  have hex (x : E) : ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ Γ : Set E, IsOpen Γ ∧ η₀ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
        ∀ ψ : 𝓓((⊤ : Opens E), ℂ), tsupport ψ ⊆ V →
          ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ N * ‖T.localFourier ψ ζ‖ ≤ C := by
    obtain ⟨U, hU, Γ, hΓo, hη₀Γ, hcone, hdec⟩ := (hT x).exists_nhds_cone
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
    exact ⟨V, hVo, hxV, Γ, hΓo, hη₀Γ, hcone, fun ψ hψ ↦ hdec ψ (hψ.trans hVU)⟩
  choose V hVo hxV Γx hΓxo hη₀Γx hconex hdecx using hex
  obtain ⟨s, ψ, hψ_supp, hψ_sum, -⟩ :=
    χ.exists_sum_subordinate V hVo fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  let Γ₀ : Set E := ⋂ i : s, Γx i
  refine ⟨Γ₀, isOpen_iInter_of_finite fun i ↦ hΓxo i, mem_iInter.mpr fun i ↦ hη₀Γx i,
    fun t ht ζ hζ ↦ mem_iInter.mpr fun i ↦ hconex i t ht ζ (mem_iInter.mp hζ i), fun N ↦ ?_⟩
  choose C_i hC_i using fun i : s ↦ hdecx i (ψ i) (hψ_supp i) N
  refine ⟨∑ i : s, C_i i, fun ζ hζ ↦ ?_⟩
  have hsum_lf : ∀ (t : Finset s) (f : s → 𝓓((⊤ : Opens E), ℂ)),
      T.localFourier (∑ i ∈ t, f i) ζ = ∑ i ∈ t, T.localFourier (f i) ζ := fun t f ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.sum_insert hi, localFourier_add_cutoff, ih,
        Finset.sum_insert hi]
  rw [← hψ_sum, hsum_lf]
  calc (1 + ‖ζ‖) ^ N * ‖∑ i : s, T.localFourier (ψ i) ζ‖
      ≤ (1 + ‖ζ‖) ^ N * ∑ i : s, ‖T.localFourier (ψ i) ζ‖ := by gcongr; exact norm_sum_le _ _
    _ = ∑ i : s, (1 + ‖ζ‖) ^ N * ‖T.localFourier (ψ i) ζ‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i : s, C_i i := Finset.sum_le_sum fun i _ ↦ hC_i i ζ (mem_iInter.mp hζ i)

/-- **Wavefront vanishing on `(ℝ ∙ v)ᗮ` for compactly supported distributions with odd-symmetric
directional derivative.** If `u : 𝓓'((⊤ : Opens E), ℂ)` has compact support, `‖v‖ = 1`,
`hyperplaneReflectDist v t₀ (∂_{v} u) = -∂_{v} u`, `η₀ ∈ (ℝ ∙ v)ᗮ`, and
`(∂_{v} u).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅`, then
`u.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅`. -/
theorem waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {u : 𝓓'((⊤ : Opens E), ℂ)} (hu : IsCompact (dsupport u))
    (hodd : hyperplaneReflectDist v t₀ (∂_{v} u) = -∂_{v} u)
    {η₀ : E} (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ)
    (hwf : (∂_{v} u).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅) :
    u.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ := by
  refine subset_empty_iff.mp ?_
  rintro ⟨x₀, η⟩ ⟨hp_wf, _, hη_eq⟩
  have hη_val : η = η₀ := hη_eq; rw [hη_val] at hp_wf
  obtain ⟨_, hη₀_ne, hns⟩ := mem_waveFrontSet_iff.mp hp_wf
  let K : Set E := insert x₀ (dsupport u)
  obtain ⟨χ, hχ_even, hχ_nhds⟩ :=
    TestFunction.exists_hyperplaneReflect_even_cutoff_eventuallyEq_one (hu.insert x₀) hv t₀
  have hχ_u : ∀ᶠ x in 𝓝ˢ (dsupport u), χ x = 1 :=
    hχ_nhds.filter_mono (nhdsSet_mono (subset_insert x₀ _))
  have hχ_x₀ : χ x₀ = 1 := hχ_nhds.self_of_nhdsSet x₀ (mem_insert x₀ _)
  let hg : ContDiffOn ℝ ∞ (fun x : E ↦ (⟪x, v⟫_ℝ : ℂ)) (⊤ : Opens E) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn
  let tw := smulLeftOnCLM hg (∂_{v} u)
  have htw_smooth (x : E) : tw.IsMicrolocallySmoothAt x η₀ := by
    by_contra hnot
    have hmem : (x, η₀) ∈ tw.waveFrontSet := mem_waveFrontSet_iff.mpr ⟨trivial, hη₀_ne, hnot⟩
    exact eq_empty_iff_forall_notMem.mp hwf _
      ⟨(waveFrontSet_smulLeftOnCLM_subset (∂_{v} u) hg hmem).1, mem_univ x, rfl⟩
  obtain ⟨Γ₀, hΓ₀_open, hη₀_Γ₀, hΓ₀_cone, hΓ₀_dec⟩ :=
    exists_cone_rapidDecay_localFourier_of_forall_isMicrolocallySmoothAt htw_smooth χ
  obtain ⟨Γ, -, hΓ_open, hη₀_Γ, hΓ_cone, -, hΓ_dec⟩ :=
    exists_cone_rapidDecay_localFourier_of_lineDerivOp hv u hχ_u
      (fun ζ hζ ↦ localFourier_eq_zero_of_hyperplaneReflectDist_eq_neg hv hodd hχ_even hζ)
      hη₀ hη₀_ne hΓ₀_open hη₀_Γ₀ hΓ₀_cone hΓ₀_dec
  exact hns (isMicrolocallySmoothAt_iff.mpr ⟨χ, by simp [hχ_x₀], Γ, hΓ_open, hη₀_Γ, hΓ_cone,
    hΓ_dec⟩)
end FiniteDimFourierCalculus
end Distribution
end Papers.arxiv_1507_06704
end
