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

public import Papers.arxiv_1507_06704.Propagation

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Smooth Shear Extension of the Distributional Directional Antiderivative

Let `E` be a finite-dimensional real inner product space and `v : E` a unit vector (`‖v‖ = 1`).
This module formalizes the smooth longitudinal-shear extension of `ℐ_v` and the ray-convolution
integral notation at the end of Section 1 of Brian Sherson, *Wavefront sets of convolutions of
distributions with (weighted) line integral distributions* (`arXiv:1507.06704v1`):

1. **Smooth directional support lower bound**: `Distribution.HasSmoothDirSupportLowerBound v w`
   weakens `HasDirSupportLowerBound v w` to `t_min ∈ C^∞(E, ℝ)` with
   `t_min (orthoProjPerp v x) < ⟪x, v⟫_ℝ` on `dsupport w`, equivalent to `≤` and to
   `dsupport w ⊆ {u + t • v | u ∈ (ℝ ∙ v)ᗮ, t_min u < t}` for `t_min ∈ C^∞((ℝ ∙ v)ᗮ, ℝ)`.
2. **Longitudinal shear diffeomorphisms and pullbacks**: `Distribution.dirShear v t_min` and
   `dirShear v (-t_min)` are inverse volume-preserving `C^∞` diffeomorphisms with unit Jacobian
   determinant whose Fréchet-derivative adjoints fix `(ℝ ∙ v)ᗮ`. Their test-function pullback
   `TestFunction.dirShearCLM` preserves the X-ray transform along `v` and commutes with `∂_{v}`,
   inducing `Distribution.dirShearPullback`.
3. **Constant-shift invariance vs. variable-shear sign**: for constant `t_min`, conjugating
   `dirAntideriv v` by `dirShearPullback` in either orientation fixes `dirAntideriv v w`. For
   spatially varying `t_min`, a smooth `L¹(ℝ²)` parabolic counterexample refutes
   `HasDirSupportLowerBound v (dirShearPullback v t_min w)`, whereas `dirShearPullback v (-t_min) w`
   always satisfies `HasDirSupportLowerBound v`.
4. **Extended antiderivative and ray-convolution integral**: `Distribution.dirAntiderivExt v w`
   (`dirShearPullback v t_min ∘ dirAntideriv v ∘ dirShearPullback v (-t_min)`) is independent of
   `t_min`, agrees with `dirAntideriv v w` under `HasDirSupportLowerBound v w`, and satisfies
   linearity, FTC, `(-v)`-invariant locality, forward-ray wavefront propagation, and the `L¹`
   ray-convolution representation (`Distribution.rayConvIntegral`).

## Main declarations

* `Distribution.HasSmoothDirSupportLowerBound`,
  `Distribution.hasSmoothDirSupportLowerBound_iff_exists_le`,
  `Distribution.hasSmoothDirSupportLowerBound_iff_orthogonal`: smooth directional support lower
  bound and its `≤` and `(ℝ ∙ v)ᗮ`-inclusion equivalences.
* `Distribution.dirShear`, `Distribution.dirShearHomeomorph`, `Distribution.fderiv_dirShear_apply`,
  `Distribution.adjoint_fderiv_dirShear_of_mem_orthogonal`, `Distribution.det_fderiv_dirShear`,
  `Distribution.measurePreserving_dirShear`: smooth longitudinal shear diffeomorphism, Fréchet
  derivative, Hilbert adjoint on `(ℝ ∙ v)ᗮ`, unit Jacobian determinant, and volume preservation.
* `TestFunction.dirShearCLM`, `TestFunction.xrayTransform_dirShearCLM`,
  `TestFunction.lineDerivOp_dirShearCLM`, `Distribution.dirShearPullback`,
  `Distribution.dsupport_dirShearPullback`, `Distribution.lineDerivOp_dirShearPullback`,
  `Distribution.dirShearPullback_ofFun`: test-function and distributional shear pullbacks.
* `Distribution.dirShearPullback_neg_dirAntideriv_dirShearPullback_const`,
  `Distribution.dirShearPullback_dirAntideriv_dirShearPullback_neg_const`,
  `Distribution.exists_smooth_L1_not_hasDirSupportLowerBound_dirShearPullback`: constant-shift
  invariance of `dirAntideriv` and the smooth `L¹(ℝ²)` parabolic counterexample.
* `Distribution.eq_zero_of_lineDerivOp_eq_zero_of_continuous_lower_bound`,
  `Distribution.dirAntiderivExt`, `Distribution.dirAntiderivExt_eq_of_smooth_lower_bound`,
  `Distribution.dirAntiderivExt_eq_dirAntideriv`, `Distribution.lineDerivOp_dirAntiderivExt`,
  `Distribution.dirAntiderivExt_lineDerivOp`,
  `Distribution.restrictCLM_dirAntiderivExt_eq_of_restrictCLM_eq`: extended directional
  antiderivative, `t_min`-independence, FTC, and `(-v)`-invariant locality.
* `Distribution.waveFrontSet_dirAntiderivExt_inter_prod_singleton_eq_empty`,
  `Distribution.waveFrontSet_dirAntiderivExt_subset`,
  `Distribution.waveFrontSet_dirAntiderivExt_diff_subset`: forward-ray wavefront propagation.
* `Distribution.integral_Ioi_sub_smul_eq_integral_Iic_orthoProjPerp`,
  `Distribution.dirAntiderivExt_ofFun`, `Distribution.rayConvIntegral`,
  `Distribution.rayConvIntegral_ofFun`, `Distribution.waveFrontSet_rayConvIntegral_diff_subset`:
  ray-convolution integral `∫_0^∞ w(x - t • v) dt`, `L¹` representation, and wavefront bound.

## Source correspondence

* `dist-directional-antiderivative.tex` (`arXiv:1507.06704v1`):
  * `\label{eq:support-condition-2}` (lines 505–513): `Distribution.HasSmoothDirSupportLowerBound`,
    `Distribution.hasSmoothDirSupportLowerBound_iff_orthogonal`.
  * Constant-shift conjugation proposition (lines 518–537): `TestFunction.dirShearCLM`,
    `TestFunction.xrayTransform_dirShearCLM`, `Distribution.dirShearPullback`,
    `Distribution.dirShearPullback_neg_dirAntideriv_dirShearPullback_const`.
  * `\label{def:Ivw2}` and independence of `χ` (lines 513–517, 540–551):
    `Distribution.exists_smooth_L1_not_hasDirSupportLowerBound_dirShearPullback`,
    `Distribution.dirAntiderivExt`, `Distribution.dirAntiderivExt_eq_of_smooth_lower_bound`.
  * Wavefront propagation (lines 553–576): `Distribution.adjoint_fderiv_dirShear_of_mem_orthogonal`,
    `Distribution.waveFrontSet_dirAntiderivExt_subset`.
  * `\label{def:DistIntegral-Notation}` and `\label{eq:DistIntegral}` (lines 577–583):
    `Distribution.rayConvIntegral`, `Distribution.rayConvIntegral_ofFun`,
    `Distribution.waveFrontSet_rayConvIntegral_diff_subset`.
-/

public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open _root_.TestFunction hiding smulLeftCLM smulLeftCLM_apply smulLeftOnCLM
open _root_.Distribution
open scoped ContDiff Distributions FourierTransform InnerProduct InnerProductSpace Topology

private lemma contDiff_neg_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {s : E → ℝ} (hs : ContDiff ℝ n s) : ContDiff ℝ n (-s) := hs.neg

/-! ### 1. Smooth Directional Support Lower Bound -/

namespace Distribution

section SmoothSupportLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth directional support lower bound along `v : E`: some `t_min ∈ C^∞(E, ℝ)` satisfies
`t_min (orthoProjPerp v x) < ⟪x, v⟫_ℝ` for every `x ∈ dsupport w`. -/
@[expose] def HasSmoothDirSupportLowerBound (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∃ t_min : E → ℝ, ContDiff ℝ ∞ t_min ∧
    ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) < ⟪x, v⟫_ℝ

/-- Definitional equation for `Distribution.HasSmoothDirSupportLowerBound`. -/
theorem hasSmoothDirSupportLowerBound_def (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    HasSmoothDirSupportLowerBound v w = (∃ t_min : E → ℝ, ContDiff ℝ ∞ t_min ∧
      ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) < ⟪x, v⟫_ℝ) := rfl
@[grind =] theorem hasSmoothDirSupportLowerBound_iff {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasSmoothDirSupportLowerBound v w ↔ ∃ t_min : E → ℝ, ContDiff ℝ ∞ t_min ∧
      ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) < ⟪x, v⟫_ℝ := Iff.rfl

/-- Equivalent non-strict `≤` characterization of `Distribution.HasSmoothDirSupportLowerBound`. -/
theorem hasSmoothDirSupportLowerBound_iff_exists_le {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasSmoothDirSupportLowerBound v w ↔ ∃ t_min : E → ℝ, ContDiff ℝ ∞ t_min ∧
      ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ :=
  ⟨fun ⟨t_min, ht, hb⟩ ↦ ⟨t_min, ht, fun x hx ↦ (hb x hx).le⟩, fun ⟨t_min, ht, hb⟩ ↦
    ⟨fun u ↦ t_min u - 1, ht.sub contDiff_const, fun x hx ↦ by linarith [hb x hx]⟩⟩

/-- Intrinsic `(ℝ ∙ v)ᗮ`-subspace formulation of `Distribution.HasSmoothDirSupportLowerBound`. -/
theorem hasSmoothDirSupportLowerBound_iff_orthogonal {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasSmoothDirSupportLowerBound v w ↔ ∃ t_min : (ℝ ∙ v)ᗮ → ℝ, ContDiff ℝ ∞ t_min ∧
      dsupport w ⊆ {x : E | ∃ (u : (ℝ ∙ v)ᗮ) (t : ℝ), t_min u < t ∧ x = (u : E) + t • v} := by
  constructor
  · rintro ⟨t_min, ht, hb⟩
    exact ⟨t_min ∘ (ℝ ∙ v)ᗮ.subtypeL, ht.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff, fun x hx ↦
      ⟨⟨TauCeti.orthoProjPerp v x, TauCeti.orthoProjPerp_mem_orthogonal hv x⟩, ⟪x, v⟫_ℝ,
        hb x hx, by simp [TauCeti.orthoProjPerp_apply]⟩⟩
  · rintro ⟨t₀, ht₀, hsub⟩
    let P_sub : E →L[ℝ] (ℝ ∙ v)ᗮ := (TauCeti.orthoProjPerpCLM v).codRestrict (ℝ ∙ v)ᗮ fun z ↦ by
      rw [TauCeti.orthoProjPerpCLM_apply]; exact TauCeti.orthoProjPerp_mem_orthogonal hv z
    refine ⟨t₀ ∘ P_sub, ht₀.comp P_sub.contDiff, fun x hx ↦ ?_⟩
    obtain ⟨u, t, hlt, rfl⟩ := hsub hx
    have huv : ⟪(u : E), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2
    have hproj : TauCeti.orthoProjPerp v ((u : E) + t • v) = (u : E) := by
      rw [TauCeti.orthoProjPerp_add_smul hv, TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero huv]
    have hin : ⟪(u : E) + t • v, v⟫_ℝ = t := by
      rw [inner_add_left, real_inner_smul_left, huv, real_inner_self_eq_norm_sq, hv]; ring
    have hP : P_sub (TauCeti.orthoProjPerp v ((u : E) + t • v)) = u := by
      ext; change TauCeti.orthoProjPerpCLM v (TauCeti.orthoProjPerp v ((u : E) + t • v)) = (u : E)
      rw [TauCeti.orthoProjPerpCLM_apply, hproj,
        TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero huv]
    simpa only [Function.comp_apply, hP, hin] using hlt

@[simp] theorem hasSmoothDirSupportLowerBound_zero (v : E) :
    HasSmoothDirSupportLowerBound v (0 : 𝓓'((⊤ : Opens E), ℂ)) :=
  ⟨0, contDiff_const, fun x hx ↦
    False.elim ((mem_dsupport_iff x).mp hx ∅ (fun _ _ ↦ rfl) isClosed_empty)⟩

/-- `HasDirSupportLowerBound v w` implies `HasSmoothDirSupportLowerBound v w`. -/
theorem HasDirSupportLowerBound.hasSmoothDirSupportLowerBound {v : E}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    HasSmoothDirSupportLowerBound v w :=
  let ⟨c, hc⟩ := hasDirSupportLowerBound_iff.mp hw
  hasSmoothDirSupportLowerBound_iff_exists_le.mpr ⟨fun _ ↦ c, contDiff_const, hc⟩

/-- Every compactly supported distribution satisfies `HasSmoothDirSupportLowerBound v`. -/
theorem hasSmoothDirSupportLowerBound_of_isCompact {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : IsCompact (dsupport w)) (v : E) : HasSmoothDirSupportLowerBound v w :=
  (hasDirSupportLowerBound_of_isCompact hw v).hasSmoothDirSupportLowerBound

/-- Monotonicity of `HasSmoothDirSupportLowerBound` under support inclusion. -/
theorem HasSmoothDirSupportLowerBound.of_dsupport_subset {v : E}
    {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)} (hw₂ : HasSmoothDirSupportLowerBound v w₂)
    (hsub : dsupport w₁ ⊆ dsupport w₂) : HasSmoothDirSupportLowerBound v w₁ :=
  let ⟨t_min, ht, hb⟩ := hw₂; ⟨t_min, ht, fun x hx ↦ hb x (hsub hx)⟩

/-- Closure of `HasSmoothDirSupportLowerBound` under addition of distributions. -/
theorem HasSmoothDirSupportLowerBound.add {v : E} {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasSmoothDirSupportLowerBound v w₁) (hw₂ : HasSmoothDirSupportLowerBound v w₂) :
    HasSmoothDirSupportLowerBound v (w₁ + w₂) := by
  obtain ⟨t₁, ht₁, hb₁⟩ := hw₁; obtain ⟨t₂, ht₂, hb₂⟩ := hw₂
  let t_low : E → ℝ := fun u ↦ (t₁ u + t₂ u) / 2 - ((t₁ u - t₂ u) ^ 2 + 1) / 4
  refine ⟨t_low, ((ht₁.add ht₂).div_const 2).sub
    ((((ht₁.sub ht₂).pow 2).add contDiff_const).div_const 4), fun x hx ↦ ?_⟩
  let u := TauCeti.orthoProjPerp v x
  rcases dsupport_add_subset ⇑w₁ ⇑w₂
      ((show (⇑(w₁ + w₂) : 𝓓((⊤ : Opens E), ℝ) → ℂ) = ⇑w₁ + ⇑w₂ from rfl) ▸ hx) with hx₁ | hx₂
  · exact (show t_low u ≤ t₁ u by dsimp [t_low]; nlinarith [sq_nonneg ((t₁ u - t₂ u) + 1)]
      ).trans_lt (hb₁ x hx₁)
  · exact (show t_low u ≤ t₂ u by dsimp [t_low]; nlinarith [sq_nonneg ((t₁ u - t₂ u) - 1)]
      ).trans_lt (hb₂ x hx₂)

/-- Closure of `HasSmoothDirSupportLowerBound` under negation. -/
theorem HasSmoothDirSupportLowerBound.neg {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) : HasSmoothDirSupportLowerBound v (-w) :=
  hw.of_dsupport_subset <| dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ]
@[simp] theorem hasSmoothDirSupportLowerBound_neg_iff {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasSmoothDirSupportLowerBound v (-w) ↔ HasSmoothDirSupportLowerBound v w :=
  ⟨fun h ↦ neg_neg w ▸ h.neg, HasSmoothDirSupportLowerBound.neg⟩

/-- Closure of `HasSmoothDirSupportLowerBound` under subtraction. -/
theorem HasSmoothDirSupportLowerBound.sub {v : E} {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasSmoothDirSupportLowerBound v w₁) (hw₂ : HasSmoothDirSupportLowerBound v w₂) :
    HasSmoothDirSupportLowerBound v (w₁ - w₂) := sub_eq_add_neg w₁ w₂ ▸ hw₁.add hw₂.neg

/-- Closure of `HasSmoothDirSupportLowerBound` under scalar multiplication. -/
theorem HasSmoothDirSupportLowerBound.smul {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) (c : R) : HasSmoothDirSupportLowerBound v (c • w) :=
  hw.of_dsupport_subset <| dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ]

/-- Closure of `HasSmoothDirSupportLowerBound` under directional differentiation. -/
theorem HasSmoothDirSupportLowerBound.lineDerivOp {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) (u : E) : HasSmoothDirSupportLowerBound v (∂_{u} w) :=
  hw.of_dsupport_subset (dsupport_lineDerivOp_subset u)

/-- Closure of `HasSmoothDirSupportLowerBound` under smooth real multiplication. -/
theorem HasSmoothDirSupportLowerBound.smulLeftCLM {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasSmoothDirSupportLowerBound v (Distribution.smulLeftCLM hg w) :=
  hw.of_dsupport_subset ((dsupport_smulLeftCLM_subset_inter hg w).trans inter_subset_right)

/-- Closure of `HasSmoothDirSupportLowerBound` under smooth complex multiplication. -/
theorem HasSmoothDirSupportLowerBound.smulLeftOnCLM [FiniteDimensional ℝ E] {v : E}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g (⊤ : Opens E)) :
    HasSmoothDirSupportLowerBound v (Distribution.smulLeftOnCLM hg w) := by
  refine hw.of_dsupport_subset (dsupport_subset_dsupport fun s _ hs φ hφ ↦ ?_)
  let ψ := TestFunction.smulLeftOnCLM hg (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  rw [smulLeftOnCLM_def hg w φ ψ (fun x ↦ by simp [ψ]), complexPairing_apply]
  have hsub (L : ℂ →L[ℝ] ℝ) : tsupport (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) ⊆ s :=
    (((tsupport_comp_subset (map_zero L) ψ).trans <|
      closure_mono fun x hx ↦ Function.mem_support.mpr fun h0 ↦ hx (by simp [ψ, h0])).trans hφ)
  simp [hs _ (hsub reCLM), hs _ (hsub imCLM)]

/-! ### 2. Smooth Longitudinal Shear Geometry, Calculus, and Volume Preservation -/

/-- Longitudinal shear `χ(x) = x - t_min(orthoProjPerp v x) • v` along `v : E`. -/
@[expose] def dirShear (v : E) (t_min : E → ℝ) (x : E) : E :=
  x - t_min (TauCeti.orthoProjPerp v x) • v

/-- Definitional equation for `Distribution.dirShear`. -/
theorem dirShear_def (v : E) (t_min : E → ℝ) :
    dirShear v t_min = fun x ↦ x - t_min (TauCeti.orthoProjPerp v x) • v := rfl
@[grind =] theorem dirShear_apply (v : E) (t_min : E → ℝ) (x : E) :
    dirShear v t_min x = x - t_min (TauCeti.orthoProjPerp v x) • v := rfl
@[simp] theorem dirShear_zero_right (v : E) (x : E) : dirShear v 0 x = x := by simp [dirShear_apply]

/-- `Distribution.dirShear` preserves `TauCeti.orthoProjPerp v` onto `(ℝ ∙ v)ᗮ` when `‖v‖ = 1`. -/
theorem orthoProjPerp_dirShear {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) :
    TauCeti.orthoProjPerp v (dirShear v t_min x) = TauCeti.orthoProjPerp v x := by
  rw [dirShear_apply, sub_eq_add_neg, ← neg_smul, TauCeti.orthoProjPerp_add_smul hv]

/-- Inner product of `dirShear v t_min x` with a unit vector `v`. -/
theorem inner_dirShear_right {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) :
    ⟪dirShear v t_min x, v⟫_ℝ = ⟪x, v⟫_ℝ - t_min (TauCeti.orthoProjPerp v x) := by
  rw [dirShear_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring

/-- Action of `dirShear v t_min` on `u + s • v` for `u ∈ (ℝ ∙ v)ᗮ` and `‖v‖ = 1`. -/
theorem dirShear_ortho_add_smul {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) {u : E}
    (hu : u ∈ (ℝ ∙ v)ᗮ) (s : ℝ) : dirShear v t_min (u + s • v) = u + (s - t_min u) • v := by
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
  rw [dirShear_apply, TauCeti.orthoProjPerp_add_smul hv,
    TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero huv]; module

/-- Group law `dirShear v t₁ (dirShear v t₂ x) = dirShear v (t₁ + t₂) x` for `‖v‖ = 1`. -/
theorem dirShear_add_dirShear {v : E} (hv : ‖v‖ = 1) (t₁ t₂ : E → ℝ) (x : E) :
    dirShear v t₁ (dirShear v t₂ x) = dirShear v (t₁ + t₂) x := by
  rw [dirShear_apply, orthoProjPerp_dirShear hv, dirShear_apply, dirShear_apply, Pi.add_apply]
  module

@[simp] theorem dirShear_neg_dirShear {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) :
    dirShear v (-t_min) (dirShear v t_min x) = x := by
  rw [dirShear_add_dirShear hv, neg_add_cancel, dirShear_zero_right]
@[simp] theorem dirShear_dirShear_neg {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) :
    dirShear v t_min (dirShear v (-t_min) x) = x := by
  rw [dirShear_add_dirShear hv, add_neg_cancel, dirShear_zero_right]

/-- `dirShear v t_min` commutes with translation along `v` when `‖v‖ = 1`. -/
theorem dirShear_add_smul {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) (s : ℝ) :
    dirShear v t_min (x + s • v) = dirShear v t_min x + s • v := by
  rw [dirShear_apply, TauCeti.orthoProjPerp_add_smul hv, dirShear_apply]; module

/-- `dirShear v t_min` commutes with backward translation along `v` when `‖v‖ = 1`. -/
theorem dirShear_sub_smul {v : E} (hv : ‖v‖ = 1) (t_min : E → ℝ) (x : E) (s : ℝ) :
    dirShear v t_min (x - s • v) = dirShear v t_min x - s • v := by
  rw [sub_eq_add_neg, ← neg_smul, dirShear_add_smul hv, neg_smul, ← sub_eq_add_neg]

/-- `C^n`-regularity of `dirShear v t_min` for any `C^n`-smooth function `t_min : E → ℝ`. -/
theorem contDiff_dirShear {n : WithTop ℕ∞} (v : E) {t_min : E → ℝ} (ht : ContDiff ℝ n t_min) :
    ContDiff ℝ n (dirShear v t_min) :=
  contDiff_id.sub ((ht.comp (TauCeti.contDiff_orthoProjPerp v)).smul contDiff_const)

private lemma continuous_dirShear (v : E) {t_min : E → ℝ} (ht : Continuous t_min) :
    Continuous (dirShear v t_min) :=
  continuous_id.sub ((ht.comp (TauCeti.continuous_orthoProjPerp v)).smul continuous_const)

/-- Longitudinal shear `dirShear v t_min` bundled as a homeomorphism `E ≃ₜ E` (`‖v‖ = 1`). -/
def dirShearHomeomorph {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} (ht : Continuous t_min) : E ≃ₜ E :=
  ⟨⟨dirShear v t_min, dirShear v (-t_min), dirShear_neg_dirShear hv t_min,
    dirShear_dirShear_neg hv t_min⟩, continuous_dirShear v ht, continuous_dirShear v ht.neg⟩

@[simp, grind =] theorem dirShearHomeomorph_apply {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : Continuous t_min) (x : E) : dirShearHomeomorph hv ht x = dirShear v t_min x := by rfl
@[simp] theorem dirShearHomeomorph_symm_apply {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : Continuous t_min) (x : E) :
    (dirShearHomeomorph hv ht).symm x = dirShear v (-t_min) x := by rfl

/-- Fréchet derivative of `dirShear v t_min` at `x : E`. -/
theorem hasFDerivAt_dirShear (v : E) {t_min : E → ℝ} {x : E}
    (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) :
    HasFDerivAt (dirShear v t_min) (ContinuousLinearMap.id ℝ E -
      (fderiv ℝ t_min (TauCeti.orthoProjPerp v x) ∘L TauCeti.orthoProjPerpCLM v).smulRight v) x :=
  (hasFDerivAt_id x).sub
    ((ht.hasFDerivAt.comp x (TauCeti.hasFDerivAt_orthoProjPerp v x)).smul_const v)

/-- Pointwise action of `fderiv ℝ (dirShear v t_min) x` on any direction `y : E`. -/
theorem fderiv_dirShear_apply (v : E) {t_min : E → ℝ} {x : E}
    (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) (y : E) :
    fderiv ℝ (dirShear v t_min) x y =
      y - (fderiv ℝ t_min (TauCeti.orthoProjPerp v x) (TauCeti.orthoProjPerp v y)) • v := by
  rw [(hasFDerivAt_dirShear v ht).fderiv]; simp [TauCeti.orthoProjPerpCLM_apply]

/-- `fderiv ℝ (dirShear v t_min) x` fixes `v` when `‖v‖ = 1`. -/
theorem fderiv_dirShear_apply_self {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} {x : E}
    (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) :
    fderiv ℝ (dirShear v t_min) x v = v := by
  rw [fderiv_dirShear_apply v ht, TauCeti.orthoProjPerp_self hv, map_zero, zero_smul, sub_zero]

/-- Action of `fderiv ℝ (dirShear v t_min) x` on `u ∈ (ℝ ∙ v)ᗮ`. -/
theorem fderiv_dirShear_apply_of_mem_orthogonal (v : E) {t_min : E → ℝ} {x : E}
    (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) {u : E} (hu : u ∈ (ℝ ∙ v)ᗮ) :
    fderiv ℝ (dirShear v t_min) x u = u - (fderiv ℝ t_min (TauCeti.orthoProjPerp v x) u) • v := by
  rw [fderiv_dirShear_apply v ht, TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu)]

/-- The Hilbert adjoint `(fderiv ℝ (dirShear v t_min) x)†` fixes every `η₀ ∈ (ℝ ∙ v)ᗮ`. -/
theorem adjoint_fderiv_dirShear_of_mem_orthogonal [CompleteSpace E] (v : E) {t_min : E → ℝ}
    {x : E} (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) : ((fderiv ℝ (dirShear v t_min) x)†) η₀ = η₀ := by
  have hvη₀ : ⟪v, η₀⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hη₀
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fderiv_dirShear_apply v ht, inner_sub_left,
    real_inner_smul_left, hvη₀, mul_zero, sub_zero]

/-- The Hilbert adjoint `(fderiv ℝ (dirShear v (-t_min)) x)†` also fixes every `η₀ ∈ (ℝ ∙ v)ᗮ`. -/
theorem adjoint_fderiv_dirShear_neg_of_mem_orthogonal [CompleteSpace E] (v : E) {t_min : E → ℝ}
    {x : E} (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) : ((fderiv ℝ (dirShear v (-t_min)) x)†) η₀ = η₀ :=
  adjoint_fderiv_dirShear_of_mem_orthogonal v (show DifferentiableAt ℝ (-t_min) _ from ht.neg) hη₀

/-- In a finite-dimensional real inner product space, `fderiv ℝ (dirShear v t_min) x` has unit
determinant `(fderiv ℝ (dirShear v t_min) x).det = 1` whenever `‖v‖ = 1` and `t_min` is
differentiable at `orthoProjPerp v x`. -/
theorem det_fderiv_dirShear [FiniteDimensional ℝ E] {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    {x : E} (ht : DifferentiableAt ℝ t_min (TauCeti.orthoProjPerp v x)) :
    (fderiv ℝ (dirShear v t_min) x).det = 1 := by
  let α : E →L[ℝ] ℝ := fderiv ℝ t_min (TauCeti.orthoProjPerp v x) ∘L TauCeti.orthoProjPerpCLM v
  have hαv : α v = 0 := by
    change fderiv ℝ t_min (TauCeti.orthoProjPerp v x) (TauCeti.orthoProjPerpCLM v v) = 0
    rw [TauCeti.orthoProjPerpCLM_apply, TauCeti.orthoProjPerp_self hv, map_zero]
  rw [(hasFDerivAt_dirShear v ht).fderiv]
  change LinearMap.det ((1 : E →ₗ[ℝ] E) - (α.smulRight v : E →ₗ[ℝ] E)) = 1
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, map_sub, LinearMap.toMatrix_one]
  let colVec : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ -(b.toBasis.repr v i)
  let rowVec : Fin (Module.finrank ℝ E) → ℝ := fun j ↦ α (b.toBasis j)
  have hmat : (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) -
      LinearMap.toMatrix b.toBasis b.toBasis (α.smulRight v : E →ₗ[ℝ] E) =
      1 + Matrix.replicateCol (Fin 1) colVec * Matrix.replicateRow (Fin 1) rowVec := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, colVec, rowVec]; ring
  rw [hmat]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow colVec rowVec).trans ?_
  have hdot : rowVec ⬝ᵥ colVec = 0 := by
    change ∑ j, α (b.toBasis j) * -(b.toBasis.repr v j) = 0
    have hrewrite : (∑ j, α (b.toBasis j) * -(b.toBasis.repr v j)) =
        -(∑ j, b.toBasis.repr v j • α (b.toBasis j)) := by
      simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, mul_comm]
    rw [hrewrite]; simp_rw [← α.map_smul, ← map_sum, b.toBasis.sum_repr v, hαv, neg_zero]
  rw [hdot, add_zero]

end SmoothSupportLowerBound

section ShearVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Distribution.dirShear v t_min` preserves Lebesgue measure on `E` for every unit vector `v` and
measurable function `t_min : E → ℝ`. -/
theorem measurePreserving_dirShear {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : Measurable t_min) : MeasurePreserving (dirShear v t_min) volume volume := by
  let e := TauCeti.orthogonalLineEquiv v hv
  have hmp_e : MeasurePreserving e (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hmp_symm : MeasurePreserving e.symm volume (volume.prod volume) :=
    hmp_e.symm e.toHomeomorph.toMeasurableEquiv
  let S_prod : (ℝ ∙ v)ᗮ × ℝ → (ℝ ∙ v)ᗮ × ℝ := fun p ↦ (p.1, p.2 - t_min (p.1 : E))
  have hS_meas : Measurable S_prod := measurable_fst.prodMk (measurable_snd.sub (ht.comp
    ((ℝ ∙ v)ᗮ.subtypeL.continuous.measurable.comp measurable_fst)))
  have hmp_prod : MeasurePreserving S_prod (volume.prod volume) (volume.prod volume) :=
    ⟨hS_meas, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply hS_meas hA, Measure.prod_apply (hS_meas hA), Measure.prod_apply hA]
      refine lintegral_congr fun y ↦ ?_
      have hpre : (Prod.mk y ⁻¹' (S_prod ⁻¹' A)) =
          (fun s : ℝ ↦ s + (-t_min (y : E))) ⁻¹' (Prod.mk y ⁻¹' A) := by
        ext s; simp [S_prod, sub_eq_add_neg]
      rw [hpre, measure_preimage_add_right]⟩
  have hconj : dirShear v t_min = e ∘ S_prod ∘ e.symm := by
    ext x
    have hfst : ((e.symm x).1 : E) = TauCeti.orthoProjPerp v x := by
      rw [show e.symm x = (TauCeti.orthogonalLineEquiv v hv).symm x from rfl,
        TauCeti.orthogonalLineEquiv_symm_fst, TauCeti.orthoProjPerp_apply, real_inner_comm]
    have hsnd : (e.symm x).2 = ⟪x, v⟫_ℝ := by
      rw [show e.symm x = (TauCeti.orthogonalLineEquiv v hv).symm x from rfl,
        TauCeti.orthogonalLineEquiv_symm_snd, real_inner_comm]
    simp only [Function.comp_apply, S_prod, e, TauCeti.orthogonalLineEquiv_apply, hfst, hsnd,
      dirShear_apply, TauCeti.orthoProjPerp_apply]; module
  rw [hconj]; exact hmp_e.comp (hmp_prod.comp hmp_symm)

end ShearVolume

end Distribution

/-! ### 3. Test-Function and Distributional Shear Pullbacks -/

namespace TestFunction

section DirShearCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def dirShearSupportedInCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (K : Compacts E) :
    𝓓_{K}(E, F) →L[ℝ]
      𝓓_{K.map (Distribution.dirShear v (-t_min))
        (Distribution.contDiff_dirShear v (contDiff_neg_fn ht)).continuous}(E, F) :=
  let K' : Compacts E := K.map (Distribution.dirShear v (-t_min))
    (Distribution.contDiff_dirShear v (contDiff_neg_fn ht)).continuous
  have hΦ : ContDiff ℝ ∞ (Distribution.dirShear v t_min) := Distribution.contDiff_dirShear v ht
  ContDiffMapSupportedIn.mkCLM ℝ
    (fun φ x ↦ φ (Distribution.dirShear v t_min x))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun φ ↦ φ.contDiff.comp hΦ)
    (fun φ x hx ↦ φ.zero_on_compl fun hm ↦ hx <| by
      rw [Compacts.coe_map]
      exact ⟨Distribution.dirShear v t_min x, hm, Distribution.dirShear_neg_dirShear hv t_min x⟩)
    (fun i _ ↦ by
      choose R hR using fun l : ℕ ↦ K'.isCompact.exists_bound_of_continuousOn
        (hΦ.continuous_iteratedFDeriv (m := l) (by simp)).continuousOn
      let D : ℝ := 1 + ∑ l ∈ Finset.range (i + 1), |R l|
      have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine ⟨Finset.Iic i, (Nat.factorial i : ℝ) * D ^ i, by positivity, fun φ x hx ↦ ?_⟩
      refine (norm_iteratedFDeriv_comp_le (D := D) φ.contDiff hΦ (mod_cast le_top) x
        (fun j hj ↦ (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hj)))
        (fun l hl1 hl ↦ ?_)).trans_eq (by ring)
      exact ((hR l x hx).trans <| (le_abs_self _).trans <|
        (Finset.single_le_sum (f := fun m ↦ |R m|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
          (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ hD1 (Nat.ne_of_gt hl1)))

/-- Pullback `φ ↦ φ ∘ Distribution.dirShear v t_min` (`χ^\star φ`) of test functions. -/
def dirShearCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} (ht : ContDiff ℝ ∞ t_min) :
    𝓓((⊤ : Opens E), F) →L[ℝ] 𝓓((⊤ : Opens E), F) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦ ofSupportedIn (subset_univ _) (dirShearSupportedInCLM hv ht
      ⟨tsupport φ, φ.hasCompactSupport⟩
      (ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure)))
    (fun K _ ↦ ofSupportedInCLM ℝ (subset_univ _) ∘L dirShearSupportedInCLM hv ht K)
    (fun _ _ _ ↦ by ext x; rfl)

@[simp, grind =] theorem dirShearCLM_apply {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (φ : 𝓓((⊤ : Opens E), F)) (x : E) :
    dirShearCLM hv ht φ x = φ (Distribution.dirShear v t_min x) := by rfl

/-- Composition law for `TestFunction.dirShearCLM`. -/
theorem dirShearCLM_comp_dirShearCLM {v : E} (hv : ‖v‖ = 1) {t₁ t₂ : E → ℝ}
    (ht₁ : ContDiff ℝ ∞ t₁) (ht₂ : ContDiff ℝ ∞ t₂) (φ : 𝓓((⊤ : Opens E), F)) :
    dirShearCLM hv ht₁ (dirShearCLM hv ht₂ φ) =
      dirShearCLM hv (show ContDiff ℝ ∞ (t₂ + t₁) from ht₂.add ht₁) φ := by
  ext x; simp [Distribution.dirShear_add_dirShear hv]

@[simp] theorem dirShearCLM_neg_dirShearCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (hneg : ContDiff ℝ ∞ (-t_min)) (φ : 𝓓((⊤ : Opens E), F)) :
    dirShearCLM hv hneg (dirShearCLM hv ht φ) = φ := by ext x; simp [hv]
@[simp] theorem dirShearCLM_dirShearCLM_neg {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (hneg : ContDiff ℝ ∞ (-t_min)) (φ : 𝓓((⊤ : Opens E), F)) :
    dirShearCLM hv ht (dirShearCLM hv hneg φ) = φ := by ext x; simp [hv]

/-- `TestFunction.dirShearCLM` commutes with postcomposition by any continuous `ℝ`-linear map. -/
theorem postcompCLM_dirShearCLM {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F →L[ℝ] F') {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} (ht : ContDiff ℝ ∞ t_min)
    (φ : 𝓓((⊤ : Opens E), F)) :
    postcompCLM L (dirShearCLM hv ht φ) = dirShearCLM hv ht (postcompCLM L φ) := by ext x; rfl

/-- Topological support of `dirShearCLM hv ht φ` equals `dirShear v t_min ⁻¹' tsupport φ`. -/
theorem tsupport_dirShearCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} (ht : ContDiff ℝ ∞ t_min)
    (φ : 𝓓((⊤ : Opens E), F)) :
    tsupport (dirShearCLM hv ht φ : E → F) = Distribution.dirShear v t_min ⁻¹' tsupport φ := by
  have hsub {s : E → ℝ} (hs : ContDiff ℝ ∞ s) (ψ : 𝓓((⊤ : Opens E), F)) :
      tsupport (dirShearCLM hv hs ψ : E → F) ⊆ Distribution.dirShear v s ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ (Distribution.contDiff_dirShear v hs).continuous
  refine Subset.antisymm (hsub ht φ) fun x hx ↦ ?_
  have hmem : Distribution.dirShear v t_min x ∈
      tsupport ⇑(dirShearCLM hv (contDiff_neg_fn ht) (dirShearCLM hv ht φ)) := by
    rwa [dirShearCLM_neg_dirShearCLM hv ht (contDiff_neg_fn ht)]
  simpa [hv] using hsub (contDiff_neg_fn ht) (dirShearCLM hv ht φ) hmem

/-- **Line-integral invariance** of `dirShearCLM hv ht φ` along fibers parallel to `v`. -/
theorem integral_dirShearCLM_orthoProjPerp_add_smul {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (φ : 𝓓((⊤ : Opens E), F)) (x : E) :
    (∫ r : ℝ, dirShearCLM hv ht φ (TauCeti.orthoProjPerp v x + r • v)) =
      ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) := by
  have hline (r : ℝ) : dirShearCLM hv ht φ (TauCeti.orthoProjPerp v x + r • v) =
      φ (TauCeti.orthoProjPerp v x + (r - t_min (TauCeti.orthoProjPerp v x)) • v) := by
    rw [dirShearCLM_apply, Distribution.dirShear_ortho_add_smul hv t_min
      (TauCeti.orthoProjPerp_mem_orthogonal hv x)]
  simp_rw [hline]
  exact integral_sub_right_eq_self (fun s : ℝ ↦ φ (TauCeti.orthoProjPerp v x + s • v))
    (t_min (TauCeti.orthoProjPerp v x))

/-- **X-ray transform invariance** (`𝒳_v (χ^\star φ) = 𝒳_v φ`) under `dirShearCLM`. -/
theorem xrayTransform_dirShearCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    TauCeti.xrayTransform (dirShearCLM hv ht φ) v = TauCeti.xrayTransform φ v := by
  ext x; rw [TauCeti.xrayTransform_apply, TauCeti.xrayTransform_apply]
  exact integral_dirShearCLM_orthoProjPerp_add_smul hv ht φ x

/-- Directional differentiation along `v` commutes with `TestFunction.dirShearCLM`. -/
theorem lineDerivOp_dirShearCLM {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (φ : 𝓓((⊤ : Opens E), F)) :
    ∂_{v} (dirShearCLM hv ht φ) = dirShearCLM hv ht (∂_{v} φ) := by
  ext x; rw [lineDerivOp_apply, dirShearCLM_apply, lineDerivOp_apply_eq_fderiv]
  let z : E := Distribution.dirShear v t_min x; refine HasDerivAt.deriv ?_
  simp only [dirShearCLM_apply, Distribution.dirShear_add_smul hv]
  have hlin : HasDerivAt (fun h : ℝ ↦ z + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hφ_fd : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) z) (z + (0 : ℝ) • v) := by
    rw [show z + (0 : ℝ) • v = z by simp]; exact (φ.contDiff.differentiable (by simp) z).hasFDerivAt
  simpa only [Function.comp_def] using hφ_fd.comp_hasDerivAt (0 : ℝ) hlin

end DirShearCLM
end TestFunction

namespace Distribution
section DirShearPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distributional pullback `w ↦ χ^\star w` along `dirShear v t_min`, returning `0` outside
`‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min`. -/
@[expose] def dirShearPullback (v : E) (t_min : E → ℝ) :
    𝓓'((⊤ : Opens E), ℂ) →L[ℝ] 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if h : ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min then
    (TestFunction.dirShearCLM (F := ℝ) h.1
      (show ContDiff ℝ ∞ (-t_min) from h.2.neg)).precompCompactConvergenceCLM ℂ
  else 0

/-- Definitional equation for `Distribution.dirShearPullback`. -/
theorem dirShearPullback_def (v : E) (t_min : E → ℝ) :
    dirShearPullback v t_min = (by
      classical
      exact if h : ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min then
        (TestFunction.dirShearCLM (F := ℝ) h.1
          (show ContDiff ℝ ∞ (-t_min) from h.2.neg)).precompCompactConvergenceCLM ℂ
      else 0) := rfl

/-- Outside `‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min`, `dirShearPullback v t_min = 0`. -/
theorem dirShearPullback_of_not {v : E} {t_min : E → ℝ}
    (h : ¬(‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min)) : dirShearPullback v t_min = 0 := by
  classical simp [dirShearPullback_def, h]

@[simp, grind =] theorem dirShearPullback_apply {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    dirShearPullback v t_min w φ =
      w (TestFunction.dirShearCLM hv (show ContDiff ℝ ∞ (-t_min) from ht.neg) φ) := by
  classical
  have h : ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min := ⟨hv, ht⟩; simp only [dirShearPullback_def, h]; rfl

/-- Pairing formula for the inverse shear pullback `dirShearPullback v (-t_min)`. -/
theorem dirShearPullback_neg_apply {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    dirShearPullback v (-t_min) w φ = w (TestFunction.dirShearCLM hv ht φ) := by
  rw [dirShearPullback_apply hv (contDiff_neg_fn ht)]; congr 1; ext x; simp [dirShear_apply]

@[simp] theorem complexPairing_dirShearPullback {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (dirShearPullback v t_min w).complexPairing φ = w.complexPairing
      (TestFunction.dirShearCLM hv (show ContDiff ℝ ∞ (-t_min) from ht.neg) φ) := by
  simp [complexPairing_apply, hv, ht, TestFunction.postcompCLM_dirShearCLM]

/-- Group law `dirShearPullback v t₁ (dirShearPullback v t₂ w) = dirShearPullback v (t₁ + t₂) w`. -/
theorem dirShearPullback_comp_dirShearPullback {v : E} (hv : ‖v‖ = 1) {t₁ t₂ : E → ℝ}
    (ht₁ : ContDiff ℝ ∞ t₁) (ht₂ : ContDiff ℝ ∞ t₂) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirShearPullback v t₁ (dirShearPullback v t₂ w) = dirShearPullback v (t₁ + t₂) w := by
  ext φ
  rw [dirShearPullback_apply hv ht₁, dirShearPullback_apply hv ht₂,
    dirShearPullback_apply hv (show ContDiff ℝ ∞ (t₁ + t₂) from ht₁.add ht₂)]
  congr 1; ext x; simp only [TestFunction.dirShearCLM_apply, dirShear_add_dirShear hv]
  congr 1; simp only [dirShear_apply, Pi.neg_apply, Pi.add_apply]; module

@[simp] theorem dirShearPullback_zero_right {v : E} (hv : ‖v‖ = 1) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirShearPullback v 0 w = w := by
  ext φ; rw [dirShearPullback_apply hv (show ContDiff ℝ ∞ (0 : E → ℝ) from contDiff_const)]
  congr 1; ext x; simp
@[simp] theorem dirShearPullback_neg_dirShearPullback {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirShearPullback v (-t_min) (dirShearPullback v t_min w) = w := by
  rw [dirShearPullback_comp_dirShearPullback hv (contDiff_neg_fn ht) ht, neg_add_cancel,
    dirShearPullback_zero_right hv]
@[simp] theorem dirShearPullback_dirShearPullback_neg {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirShearPullback v t_min (dirShearPullback v (-t_min) w) = w := by
  rw [dirShearPullback_comp_dirShearPullback hv ht (contDiff_neg_fn ht), add_neg_cancel,
    dirShearPullback_zero_right hv]
@[simp] theorem dirShearPullback_smul (v : E) (t_min : E → ℝ) (c : ℂ) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirShearPullback v t_min (c • w) = c • dirShearPullback v t_min w := by
  by_cases h : ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min
  · ext φ; simp [h.1, h.2]
  · simp [dirShearPullback_of_not h]

/-- `dsupport (dirShearPullback v t_min w) = dirShear v t_min ⁻¹' dsupport w`. -/
theorem dsupport_dirShearPullback {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dsupport (dirShearPullback v t_min w) = dirShear v t_min ⁻¹' dsupport w := by
  have hsub {s : E → ℝ} (hs : ContDiff ℝ ∞ s) (u : 𝓓'((⊤ : Opens E), ℂ)) :
      dsupport (dirShearPullback v s u) ⊆ dirShear v s ⁻¹' dsupport u := by
    intro x hx; by_contra hx_not
    obtain ⟨U, hU_van, hU_open, hxU⟩ := (notMem_dsupport_iff _).mp hx_not
    refine (notMem_dsupport_iff x).mpr ⟨dirShear v s ⁻¹' U, fun φ hφ ↦ ?_,
      hU_open.preimage (contDiff_dirShear v hs).continuous, hxU⟩ hx
    rw [dirShearPullback_apply hv hs]; refine hU_van _ ?_
    rw [TestFunction.tsupport_dirShearCLM hv (contDiff_neg_fn hs) φ]
    exact fun y hy ↦ by simpa [hv] using hφ hy
  refine Subset.antisymm (hsub ht w) fun x hx ↦ ?_
  have hmem : dirShear v t_min x ∈
      dsupport (dirShearPullback v (-t_min) (dirShearPullback v t_min w)) := by
    rwa [dirShearPullback_neg_dirShearPullback hv ht]
  simpa [hv] using hsub (contDiff_neg_fn ht) (dirShearPullback v t_min w) hmem

/-- Image form `dsupport (dirShearPullback v t_min w) = dirShear v (-t_min) '' dsupport w`. -/
theorem dsupport_dirShearPullback_eq_image {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dsupport (dirShearPullback v t_min w) = dirShear v (-t_min) '' dsupport w := by
  rw [dsupport_dirShearPullback hv ht]; ext x
  exact ⟨fun hx ↦ ⟨dirShear v t_min x, hx, dirShear_neg_dirShear hv t_min x⟩,
    by rintro ⟨_, hy, rfl⟩; simpa [hv] using hy⟩

/-- Support of `dirShearPullback v (-t_min) w` lies in `{y : E | 0 ≤ ⟪y, v⟫_ℝ}`. -/
theorem dsupport_dirShearPullback_neg_subset_Ici_zero {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hbound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    dsupport (dirShearPullback v (-t_min) w) ⊆ {y : E | 0 ≤ ⟪y, v⟫_ℝ} := by
  intro y hy; rw [dsupport_dirShearPullback hv (contDiff_neg_fn ht), mem_preimage] at hy
  have hle := hbound _ hy
  rw [orthoProjPerp_dirShear hv, inner_dirShear_right hv, Pi.neg_apply, sub_neg_eq_add] at hle
  rw [mem_ofPred_eq]; linarith

/-- `dirShearPullback v (-t_min) w` satisfies `HasDirSupportLowerBound v`. -/
theorem hasDirSupportLowerBound_dirShearPullback_neg {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hbound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    HasDirSupportLowerBound v (dirShearPullback v (-t_min) w) :=
  ⟨0, fun _ hy ↦ dsupport_dirShearPullback_neg_subset_Ici_zero hv ht hbound hy⟩

/-- Constant longitudinal shifts preserve `HasDirSupportLowerBound v`. -/
theorem hasDirSupportLowerBound_dirShearPullback_const {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    HasDirSupportLowerBound v (dirShearPullback v (fun _ : E ↦ c) w) := by
  obtain ⟨t₀, ht₀⟩ := hasDirSupportLowerBound_iff.mp hw
  refine hasDirSupportLowerBound_iff.mpr ⟨t₀ + c, fun x hx ↦ ?_⟩
  rw [dsupport_dirShearPullback hv contDiff_const, mem_preimage] at hx
  have hle := ht₀ _ hx; rw [inner_dirShear_right hv] at hle; linarith

/-- Smooth longitudinal shears preserve `HasSmoothDirSupportLowerBound v`. -/
theorem hasSmoothDirSupportLowerBound_dirShearPullback {v : E} (hv : ‖v‖ = 1) {s : E → ℝ}
    (hs : ContDiff ℝ ∞ s) {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    HasSmoothDirSupportLowerBound v (dirShearPullback v s w) := by
  obtain ⟨t_min, ht, hb⟩ := hw; refine ⟨t_min + s, ht.add hs, fun x hx ↦ ?_⟩
  rw [dsupport_dirShearPullback hv hs, mem_preimage] at hx
  have hlt := hb _ hx; rw [orthoProjPerp_dirShear hv, inner_dirShear_right hv] at hlt
  rw [Pi.add_apply]; linarith

/-- `∂_{v}` commutes unconditionally with `dirShearPullback v t_min`. -/
@[simp] theorem lineDerivOp_dirShearPullback (v : E) (t_min : E → ℝ) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    ∂_{v} (dirShearPullback v t_min w) = dirShearPullback v t_min (∂_{v} w) := by
  by_cases h : ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min
  · ext φ; rw [lineDerivOp_apply_apply, dirShearPullback_apply h.1 h.2,
      dirShearPullback_apply h.1 h.2, lineDerivOp_apply_apply,
      TestFunction.lineDerivOp_dirShearCLM h.1 (contDiff_neg_fn h.2) φ, map_neg]
  · ext φ; rw [dirShearPullback_of_not h]; simp

private lemma norm_orthoProjPerp_le_norm {v : E} (hv : ‖v‖ = 1) (y : E) :
    ‖TauCeti.orthoProjPerp v y‖ ≤ ‖y‖ := by
  have horth : ⟪TauCeti.orthoProjPerp v y, ⟪y, v⟫_ℝ • v⟫_ℝ = 0 := by
    rw [real_inner_smul_right, TauCeti.inner_orthoProjPerp_self hv, mul_zero]
  have hsq : ‖y‖ ^ 2 = ‖TauCeti.orthoProjPerp v y‖ ^ 2 + ‖⟪y, v⟫_ℝ • v‖ ^ 2 := by
    conv_lhs => rw [show y = TauCeti.orthoProjPerp v y + ⟪y, v⟫_ℝ • v by
      simp [TauCeti.orthoProjPerp_apply]]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [sq_nonneg ‖⟪y, v⟫_ℝ • v‖, norm_nonneg (TauCeti.orthoProjPerp v y), norm_nonneg y]

private lemma lineDerivOp_add_dist (v : E) (u₁ u₂ : 𝓓'((⊤ : Opens E), ℂ)) :
    ∂_{v} (u₁ + u₂) = ∂_{v} u₁ + ∂_{v} u₂ := by ext φ; simp [lineDerivOp_apply_apply]
private lemma lineDerivOp_neg_dist (v : E) (u : 𝓓'((⊤ : Opens E), ℂ)) :
    ∂_{v} (-u) = -∂_{v} u := by ext φ; simp [lineDerivOp_apply_apply]
private lemma lineDerivOp_sub_dist (v : E) (u₁ u₂ : 𝓓'((⊤ : Opens E), ℂ)) :
    ∂_{v} (u₁ - u₂) = ∂_{v} u₁ - ∂_{v} u₂ := by ext φ; simp [lineDerivOp_apply_apply]

/-- Change of variables between `∫ t in Set.Ioi 0, f (x - t • v)` and the orthogonal slice
integral. -/
theorem integral_Ioi_sub_smul_eq_integral_Iic_orthoProjPerp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (f : E → F) (x : E) :
    (∫ t in Set.Ioi (0 : ℝ), f (x - t • v)) =
      ∫ s in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + s • v) := by
  let g (s : ℝ) : F := f (TauCeti.orthoProjPerp v x + s • v); symm
  rw [show (∫ s in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + s • v)) =
      ∫ s : ℝ, (Set.Iic ⟪x, v⟫_ℝ).indicator g s from (integral_indicator measurableSet_Iic).symm,
    ← integral_sub_left_eq_self (fun s ↦ (Set.Iic ⟪x, v⟫_ℝ).indicator g s) volume ⟪x, v⟫_ℝ]
  have hind : (fun t : ℝ ↦ (Set.Iic ⟪x, v⟫_ℝ).indicator g (⟪x, v⟫_ℝ - t)) =
      (Set.Ici (0 : ℝ)).indicator (fun t ↦ f (x - t • v)) := by
    ext t
    have hvec : TauCeti.orthoProjPerp v x + (⟪x, v⟫_ℝ - t) • v = x - t • v := by
      rw [TauCeti.orthoProjPerp_apply]; module
    have hle : ⟪x, v⟫_ℝ - t ≤ ⟪x, v⟫_ℝ ↔ 0 ≤ t := by constructor <;> intro h <;> linarith
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hle.mpr ht)), Set.indicator_of_mem ht]
      dsimp only [g]; rw [hvec]
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp (mt hle.mp ht)), Set.indicator_of_notMem ht]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

end DirShearPullback

section DirShearPullbackOfFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On locally integrable functions `f ∈ L¹_loc(E)`, `dirShearPullback v t_min` agrees with
pointwise precomposition `f ∘ dirShear v t_min`. -/
theorem dirShearPullback_ofFun {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ} (ht : ContDiff ℝ ∞ t_min)
    {f : E → ℂ} (hf : LocallyIntegrable f volume) :
    dirShearPullback v t_min (ofFun (⊤ : Opens E) f volume ⊤) =
      ofFun (⊤ : Opens E) (f ∘ dirShear v t_min) volume ⊤ := by
  have hmp := measurePreserving_dirShear hv ht.continuous.measurable
  have hemb := (dirShearHomeomorph hv ht.continuous).measurableEmbedding
  have hf_comp : LocallyIntegrable (f ∘ dirShear v t_min) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦ by
      rw [← (dirShearHomeomorph hv ht.continuous).injective.preimage_image K]
      exact (hmp.integrableOn_comp_preimage hemb).mpr
        (hf.integrableOn_isCompact (hK.image (contDiff_dirShear v ht).continuous))
  ext φ
  rw [dirShearPullback_apply hv ht, ofFun_apply (hf.locallyIntegrableOn _),
    ofFun_apply (hf_comp.locallyIntegrableOn _),
    ← hmp.integral_comp hemb (fun y ↦ TestFunction.dirShearCLM hv (contDiff_neg_fn ht) φ y • f y)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [TestFunction.dirShearCLM_apply, dirShear_neg_dirShear hv]

private lemma dsupport_ofFun_le_of_support {v : E} {b : E → ℝ} (hb_cont : Continuous b) {f : E → ℂ}
    (hf : LocallyIntegrable f volume)
    (hsupp : ∀ x ∈ Function.support f, b (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    ∀ x ∈ dsupport (ofFun (⊤ : Opens E) f volume ⊤), b (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ := by
  intro x hx; by_contra hlt
  let V : Set E := {y : E | ⟪y, v⟫_ℝ < b (TauCeti.orthoProjPerp v y)}
  have hV_open : IsOpen V := isOpen_lt (continuous_id.inner (𝕜 := ℝ) continuous_const)
    (hb_cont.comp (TauCeti.continuous_orthoProjPerp v))
  have hvan : IsVanishingOn (ofFun (⊤ : Opens E) f volume ⊤) V := fun φ hφ ↦ by
    rw [ofFun_apply (hf.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : f y = 0
    · simp [hy]
    · have hge := hsupp y (Function.mem_support.mpr hy)
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (mem_ofPred_eq.mp (hφ hm)).not_ge hge]
  exact (hvan.disjoint_dsupport hV_open).le_bot ⟨mem_ofPred_eq.mpr (not_le.mp hlt), hx⟩

end DirShearPullbackOfFun

/-! ### 4. Constant-Shift Conjugation Invariance and Variable-Shear Parabolic Counterexample -/

section ConstantShiftAndCounterexample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Constant-shift conjugation invariance** (`χ^{-\star} ℐ_v χ^\star w = ℐ_v w`) of
`dirAntideriv`. -/
theorem dirShearPullback_neg_dirAntideriv_dirShearPullback_const {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    dirShearPullback v (-(fun _ : E ↦ c))
      (dirAntideriv v (dirShearPullback v (fun _ : E ↦ c) w)) = dirAntideriv v w := by
  have hw_shift := hasDirSupportLowerBound_dirShearPullback_const hv c hw
  have hu_low : HasDirSupportLowerBound v (dirShearPullback v (-(fun _ : E ↦ c))
      (dirAntideriv v (dirShearPullback v (fun _ : E ↦ c) w))) :=
    hasDirSupportLowerBound_dirShearPullback_const hv (-c)
      (hasDirSupportLowerBound_dirAntideriv hv hw_shift)
  rw [← dirAntideriv_lineDerivOp hv hu_low, lineDerivOp_dirShearPullback,
    lineDerivOp_dirAntideriv hv hw_shift, dirShearPullback_neg_dirShearPullback hv contDiff_const]

/-- Symmetric constant-shift conjugation identity (`χ^\star ℐ_v χ^{-\star} w = ℐ_v w`). -/
theorem dirShearPullback_dirAntideriv_dirShearPullback_neg_const {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    dirShearPullback v (fun _ : E ↦ c)
      (dirAntideriv v (dirShearPullback v (-(fun _ : E ↦ c)) w)) = dirAntideriv v w := by
  have h := dirShearPullback_neg_dirAntideriv_dirShearPullback_const hv (-c) hw
  rwa [show (-(fun _ : E ↦ -c)) = fun _ : E ↦ c by ext; simp,
    show (fun _ : E ↦ -c) = -(fun _ : E ↦ c) from rfl] at h

/-- **Parabolic variable-shear counterexample on `EuclideanSpace ℝ (Fin 2)`**: for
`v = EuclideanSpace.single 1 1` and `t_min(x) = -(x 0)^2 - 1`, there exists
`f ∈ C^∞(ℝ², ℂ) ∩ L¹(ℝ², ℂ)` whose distribution `w = ofFun ⊤ f volume ⊤` satisfies
`∀ x ∈ dsupport w, t_min (orthoProjPerp v x) < ⟪x, v⟫_ℝ`, yet
`¬HasDirSupportLowerBound v (dirShearPullback v t_min w)`, whereas
`HasDirSupportLowerBound v (dirShearPullback v (-t_min) w)`. -/
theorem exists_smooth_L1_not_hasDirSupportLowerBound_dirShearPullback :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let v : E₂ := EuclideanSpace.single 1 (1 : ℝ)
    let t_min : E₂ → ℝ := fun x ↦ -(x 0) ^ 2 - 1
    ‖v‖ = 1 ∧ ContDiff ℝ ∞ t_min ∧
      ∃ f : E₂ → ℂ, ContDiff ℝ ∞ f ∧ Integrable f volume ∧
        (∀ x ∈ dsupport (ofFun (⊤ : Opens E₂) f volume ⊤),
          t_min (TauCeti.orthoProjPerp v x) < ⟪x, v⟫_ℝ) ∧
        ¬HasDirSupportLowerBound v (dirShearPullback v t_min (ofFun (⊤ : Opens E₂) f volume ⊤)) ∧
        HasDirSupportLowerBound v
          (dirShearPullback v (-t_min) (ofFun (⊤ : Opens E₂) f volume ⊤)) := by
  intro E₂ v t_min
  have hv : ‖v‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1
  have hproj0 : ContDiff ℝ ∞ (fun x : E₂ ↦ x 0) := (EuclideanSpace.proj 0 : E₂ →L[ℝ] ℝ).contDiff
  have hproj1 : ContDiff ℝ ∞ (fun x : E₂ ↦ x 1) := (EuclideanSpace.proj 1 : E₂ →L[ℝ] ℝ).contDiff
  have ht_min : ContDiff ℝ ∞ t_min := (hproj0.pow 2).neg.sub contDiff_const
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hinner_v (x : E₂) : ⟪x, v⟫_ℝ = x 1 := by
    rw [show v = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from rfl,
      EuclideanSpace.inner_single_right]; simp
  have hortho0 (x : E₂) : TauCeti.orthoProjPerp v x 0 = x 0 := by
    rw [TauCeti.orthoProjPerp_apply]; change x 0 - ⟪x, v⟫_ℝ * v 0 = x 0
    rw [hv0, mul_zero, sub_zero]
  obtain ⟨b, hb_sub, hb_cpt, hb_cd, -, hb_0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : ℝ))
      (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
  let s_par : E₂ → ℝ := fun x ↦ -(x 0) ^ 2
  have hs_par : ContDiff ℝ ∞ s_par := (hproj0.pow 2).neg
  let f_real : E₂ → ℝ := fun x ↦ Real.exp (-1 * (x 0) ^ 2) * b (x 1 + (x 0) ^ 2)
  let f : E₂ → ℂ := fun x ↦ (f_real x : ℂ)
  have hf_real_cd : ContDiff ℝ ∞ f_real :=
    (Real.contDiff_exp.comp (contDiff_const.mul (hproj0.pow 2))).mul
      (hb_cd.comp (hproj1.add (hproj0.pow 2)))
  have hf_cd : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp hf_real_cd
  have hmp_coord : MeasurePreserving (fun x : E₂ ↦ (x 0, x 1)) volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  have hg_int : Integrable (fun y : E₂ ↦ Real.exp (-1 * (y 0) ^ 2) * b (y 1)) volume :=
    hmp_coord.integrable_comp_of_integrable (g := fun p : ℝ × ℝ ↦ Real.exp (-1 * p.1 ^ 2) * b p.2)
      ((integrable_exp_neg_mul_sq zero_lt_one).mul_prod
        (hb_cd.continuous.integrable_of_hasCompactSupport hb_cpt))
  have hf_real_eq : f_real =
      (fun y : E₂ ↦ Real.exp (-1 * (y 0) ^ 2) * b (y 1)) ∘ dirShear v s_par := by
    ext x
    have hy0 : dirShear v s_par x 0 = x 0 := by
      rw [dirShear_apply]; change x 0 - s_par (TauCeti.orthoProjPerp v x) * v 0 = x 0
      rw [hv0, mul_zero, sub_zero]
    have hy1 : dirShear v s_par x 1 = x 1 + (x 0) ^ 2 := by
      rw [dirShear_apply]; change x 1 - s_par (TauCeti.orthoProjPerp v x) * v 1 = _
      dsimp only [s_par]; rw [hortho0, hv1]; ring
    simp [f_real, hy0, hy1]
  have hf_real_int : Integrable f_real volume := hf_real_eq ▸
    (measurePreserving_dirShear hv hs_par.continuous.measurable).integrable_comp_of_integrable
      hg_int
  have hf_int : Integrable f volume := hf_real_int.ofReal
  let w : 𝓓'((⊤ : Opens E₂), ℂ) := ofFun (⊤ : Opens E₂) f volume ⊤
  have hw_bound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) < ⟪x, v⟫_ℝ := by
    have hle := dsupport_ofFun_le_of_support (v := v) (b := fun z : E₂ ↦ -(z 0) ^ 2 - 1 / 2)
      (((hproj0.pow 2).neg.sub contDiff_const).continuous) hf_int.locallyIntegrable fun y hy ↦ by
        have hb_ne : b (y 1 + (y 0) ^ 2) ≠ 0 := fun hb0 ↦ hy (by simp [f, f_real, hb0])
        have hgt := (Set.mem_Ioo.mp (hb_sub (subset_tsupport b (Function.mem_support.mpr hb_ne)))).1
        rw [hortho0, hinner_v]; linarith
    intro x hx
    have hx_le := hle x hx
    dsimp only [t_min]; rw [hortho0] at hx_le ⊢; linarith
  have hmem_parabola (k : ℝ) : (WithLp.toLp 2 ![k, -k ^ 2] : E₂) ∈ dsupport w := by
    let q : E₂ := WithLp.toLp 2 ![k, -k ^ 2]
    have hfq : f_real q = Real.exp (-1 * k ^ 2) := by
      change Real.exp (-1 * k ^ 2) * b (-k ^ 2 + k ^ 2) = _; simp [hb_0]
    by_contra hnot
    obtain ⟨U, hU_van, hU_open, hqU⟩ := (notMem_dsupport_iff q).mp hnot
    let c : ℝ := Real.exp (-1 * k ^ 2) / 2
    let U_pos : Set E₂ := U ∩ {y : E₂ | c < f_real y}
    have hq_pos : q ∈ U_pos := ⟨hqU, by dsimp [c]; rw [hfq]; linarith [Real.exp_pos (-1 * k ^ 2)]⟩
    obtain ⟨φ₀, hφ₀_supp, hφ₀_nn, hφ₀_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens E₂)) (μ := volume) (n := ⊤)
        (U := U_pos) (hU_open.inter (isOpen_lt continuous_const hf_real_cd.continuous))
        ⟨q, hq_pos⟩ (subset_univ _)
    have hw0 : w φ₀ = 0 := hU_van φ₀ (hφ₀_supp.trans inter_subset_left)
    rw [ofFun_apply (hf_int.locallyIntegrable.locallyIntegrableOn _)] at hw0
    have hre0 : ∫ y : E₂, φ₀ y * f_real y = 0 := by
      have hcast : (∫ y : E₂, φ₀ y • f y) = ↑(∫ y : E₂, φ₀ y * f_real y) := by
        simp_rw [f, real_smul, ← ofReal_mul]; exact integral_ofReal
      exact ofReal_eq_zero.mp (hcast.symm.trans hw0)
    have hmono : (∫ y : E₂, c * φ₀ y) ≤ ∫ y : E₂, φ₀ y * f_real y := by
      refine integral_mono
        ((φ₀.continuous.integrable_of_hasCompactSupport φ₀.hasCompactSupport).const_mul c)
        (φ₀.integrable_smul (hf_real_int.locallyIntegrable.locallyIntegrableOn _)) fun y ↦ ?_
      by_cases hy : y ∈ tsupport φ₀
      · have hcy : c < f_real y := (hφ₀_supp hy).2; nlinarith [hcy.le, hφ₀_nn y]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [integral_const_mul, hφ₀_int, mul_one, hre0] at hmono
    have hc_pos : 0 < c := by dsimp [c]; positivity
    linarith
  have hnot_low : ¬HasDirSupportLowerBound v (dirShearPullback v t_min w) := by
    rintro ⟨B, hB⟩
    let k : ℝ := |B| + 1
    let q : E₂ := WithLp.toLp 2 ![k, -k ^ 2]
    let p : E₂ := dirShear v (-t_min) q
    have hp_supp : p ∈ dsupport (dirShearPullback v t_min w) := by
      rw [dsupport_dirShearPullback hv ht_min, mem_preimage, dirShear_dirShear_neg hv t_min]
      exact hmem_parabola k
    have hp_in : ⟪p, v⟫_ℝ = -2 * k ^ 2 - 1 := by
      have hq0 : q 0 = k := rfl; have hq1 : q 1 = -k ^ 2 := rfl
      dsimp [p]; rw [inner_dirShear_right hv, Pi.neg_apply, hinner_v, hq1]
      dsimp only [t_min]; rw [hortho0, hq0]; ring
    have hB_le : B ≤ -2 * k ^ 2 - 1 := hp_in ▸ hB p hp_supp
    dsimp [k] at hB_le; nlinarith [neg_abs_le B, abs_nonneg B]
  exact ⟨hv, ht_min, f, hf_cd, hf_int, hw_bound, hnot_low,
    hasDirSupportLowerBound_dirShearPullback_neg hv ht_min fun x hx ↦ (hw_bound x hx).le⟩

/-! ### 5. Extended Directional Antiderivative, Smooth-Bound Independence, FTC, and Locality -/

/-- **Uniqueness of solutions to `∂_{v} D = 0` under a continuous support lower bound**. -/
theorem eq_zero_of_lineDerivOp_eq_zero_of_continuous_lower_bound {v : E} (hv : ‖v‖ = 1)
    {D : 𝓓'((⊤ : Opens E), ℂ)} (hD : ∂_{v} D = 0) {b : E → ℝ} (hb : Continuous b)
    (hbound : ∀ x ∈ dsupport D, b (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) : D = 0 := by
  ext φ; rw [zero_apply]
  let K_u : Set E := TauCeti.orthoProjPerp v '' tsupport φ
  have hK_u : IsCompact K_u := φ.hasCompactSupport.image (TauCeti.continuous_orthoProjPerp v)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u ∈ K_u, M ≤ b u := by
    rcases K_u.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun u hu ↦ False.elim (by simp [hemp] at hu)⟩
    · obtain ⟨u₀, _, hu₀⟩ := hK_u.exists_isMinOn hne hb.continuousOn
      exact ⟨b u₀, fun _ hu ↦ hu₀ hu⟩
  obtain ⟨ψ₀, hψ₀, hsupp₀⟩ := exists_unitIntegral_testFunction_Iio M
  obtain ⟨t₁, ht₁M, hIic₀⟩ : ∃ t₁ < M, tsupport ψ₀ ⊆ Set.Iic t₁ := by
    rcases (tsupport ψ₀).eq_empty_or_nonempty with hemp | hne
    · exact ⟨M - 1, by linarith, by simp [hemp]⟩
    · obtain ⟨s₀, hs₀, hmax⟩ := ψ₀.hasCompactSupport.exists_isMaxOn hne continuousOn_id
      exact ⟨s₀, hsupp₀ hs₀, fun _ hs ↦ hmax hs⟩
  let Φ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.dirAntiderivCLM hv hψ₀ φ
  let R : 𝓓((⊤ : Opens E), ℝ) := φ - ∂_{v} Φ
  have hD_deriv : D (∂_{v} Φ) = 0 := by
    have h0 : (∂_{v} D) Φ = 0 := by rw [hD, zero_apply]
    rwa [lineDerivOp_apply_apply, map_neg, neg_eq_zero] at h0
  rw [show φ = R + ∂_{v} Φ by dsimp [R]; abel, map_add, hD_deriv, add_zero]
  have hR_supp : tsupport R ⊆ {x : E | TauCeti.orthoProjPerp v x ∈ K_u ∧ ⟪x, v⟫_ℝ ≤ t₁} := by
    refine closure_minimal (fun x hx ↦ ?_)
      ((hK_u.isClosed.preimage (TauCeti.continuous_orthoProjPerp v)).inter
        (isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const))
    have hRx : R x = ψ₀ ⟪x, v⟫_ℝ • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) := by
      change φ x - ∂_{v} Φ x = _; rw [TestFunction.lineDerivOp_dirAntiderivCLM_apply]; abel
    have hRx_ne : R x ≠ 0 := hx; rw [hRx, smul_eq_mul] at hRx_ne
    have hxt₁ := hIic₀ (subset_tsupport ψ₀ (Function.mem_support.mpr (left_ne_zero_of_mul hRx_ne)))
    have hint_ne := right_ne_zero_of_mul hRx_ne
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) ≠ 0 := by
      by_contra hall; push Not at hall
      simp only [hall, integral_zero] at hint_ne; exact hint_ne rfl
    have hproj_eq : TauCeti.orthoProjPerp v (TauCeti.orthoProjPerp v x + r • v) =
        TauCeti.orthoProjPerp v x := by
      rw [TauCeti.orthoProjPerp_add_smul hv, TauCeti.orthoProjPerp_orthoProjPerp hv]
    exact ⟨hproj_eq ▸ mem_image_of_mem _ (subset_tsupport φ (Function.mem_support.mpr hr)), hxt₁⟩
  refine map_eq_zero_of_disjoint_dsupport D (disjoint_left.mpr fun x hxR hxD ↦ ?_)
  obtain ⟨hxK_u, hxt₁⟩ := hR_supp hxR; linarith [hM _ hxK_u, hbound x hxD]

/-- **Extended distributional directional antiderivative** `ℐ_v w` (`Distribution.dirAntiderivExt`)
along `v : E`, returning `0` outside `‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w`. -/
@[expose] def dirAntiderivExt (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if h : ‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w then
    let t_min := (hasSmoothDirSupportLowerBound_iff.mp h.2).choose
    dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))
  else 0

/-- Definitional equation for `Distribution.dirAntiderivExt`. -/
theorem dirAntiderivExt_def (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntiderivExt v w = (by
      classical
      exact if h : ‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w then
        let t_min := (hasSmoothDirSupportLowerBound_iff.mp h.2).choose
        dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))
      else 0) := rfl

/-- Outside `‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w`, `dirAntiderivExt v w = 0`. -/
theorem dirAntiderivExt_of_not {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (h : ¬(‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w)) : dirAntiderivExt v w = 0 := by
  classical simp [dirAntiderivExt_def, h]

private lemma shearConj_lineDerivOp_and_dsupport {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hbound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    ∂_{v} (dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))) = w ∧
      dsupport (dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))) ⊆
        {x : E | t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ} := by
  have hw_neg : ∀ y ∈ dsupport (dirShearPullback v (-t_min) w), (0 : ℝ) ≤ ⟪y, v⟫_ℝ :=
    fun y hy ↦ dsupport_dirShearPullback_neg_subset_Ici_zero hv ht hbound hy
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [lineDerivOp_dirShearPullback, lineDerivOp_dirAntideriv hv ⟨0, hw_neg⟩,
      dirShearPullback_dirShearPullback_neg hv ht]
  · rw [dsupport_dirShearPullback hv ht, mem_preimage] at hx
    have h0 : 0 ≤ ⟪dirShear v t_min x, v⟫_ℝ := dsupport_dirAntideriv_subset_Ici hv hw_neg hx
    rw [inner_dirShear_right hv] at h0; rw [mem_ofPred_eq]; linarith

/-- **Independence of the smooth lower bound `t_min`**: for any `t_min ∈ C^∞(E, ℝ)` satisfying
`∀ x ∈ dsupport w, t_min (orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ` (`‖v‖ = 1`), `dirAntiderivExt v w` equals
`dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))`. -/
theorem dirAntiderivExt_eq_of_smooth_lower_bound {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hbound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    dirAntiderivExt v w =
      dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w)) := by
  classical
  have hcond : ‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w :=
    ⟨hv, hasSmoothDirSupportLowerBound_iff_exists_le.mpr ⟨t_min, ht, hbound⟩⟩
  simp only [dirAntiderivExt_def, hcond]
  let t₁ := (hasSmoothDirSupportLowerBound_iff.mp hcond.2).choose
  have hspec₁ := (hasSmoothDirSupportLowerBound_iff.mp hcond.2).choose_spec
  obtain ⟨hderiv₁, hsupp₁⟩ :=
    shearConj_lineDerivOp_and_dsupport hv hspec₁.1 fun x hx ↦ (hspec₁.2 x hx).le
  obtain ⟨hderiv₂, hsupp₂⟩ := shearConj_lineDerivOp_and_dsupport hv ht hbound
  change dirShearPullback v t₁ (dirAntideriv v (dirShearPullback v (-t₁) w)) = _
  rw [← sub_eq_zero]
  refine eq_zero_of_lineDerivOp_eq_zero_of_continuous_lower_bound hv ?_
    (hspec₁.1.continuous.min ht.continuous) fun x hx ↦ ?_
  · rw [lineDerivOp_sub_dist, hderiv₁, hderiv₂, sub_self]
  · have hcoe : (⇑(dirShearPullback v t₁ (dirAntideriv v (dirShearPullback v (-t₁) w)) -
        dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))) :
          𝓓((⊤ : Opens E), ℝ) → ℂ) =
        ⇑(dirShearPullback v t₁ (dirAntideriv v (dirShearPullback v (-t₁) w))) +
          ⇑(-dirShearPullback v t_min (dirAntideriv v (dirShearPullback v (-t_min) w))) := by
      ext φ; simp [sub_eq_add_neg]
    rcases dsupport_add_subset _ _ (hcoe ▸ hx) with hx₁ | hx₂
    · exact (min_le_left _ _).trans (hsupp₁ hx₁)
    · exact (min_le_right _ _).trans (hsupp₂ <|
        dsupport_subset_dsupport (fun _ _ hs φ hφ ↦ by simp [hs φ hφ]) hx₂)

/-- **Distributional FTC, right inverse**: `∂_{v} (dirAntiderivExt v w) = w`. -/
@[simp] theorem lineDerivOp_dirAntiderivExt {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) : ∂_{v} (dirAntiderivExt v w) = w := by
  obtain ⟨t_min, ht, hb⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp hw
  rw [dirAntiderivExt_eq_of_smooth_lower_bound hv ht hb]
  exact (shearConj_lineDerivOp_and_dsupport hv ht hb).1

/-- Support bound for `dirAntiderivExt v w` under a smooth transverse lower bound `t_min`. -/
theorem dsupport_dirAntiderivExt_subset {v : E} (hv : ‖v‖ = 1) {t_min : E → ℝ}
    (ht : ContDiff ℝ ∞ t_min) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hbound : ∀ x ∈ dsupport w, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    dsupport (dirAntiderivExt v w) ⊆ {x : E | t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ} := by
  rw [dirAntiderivExt_eq_of_smooth_lower_bound hv ht hbound]
  exact (shearConj_lineDerivOp_and_dsupport hv ht hbound).2

/-- `Distribution.dirAntiderivExt v` preserves `HasSmoothDirSupportLowerBound v`. -/
theorem hasSmoothDirSupportLowerBound_dirAntiderivExt {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    HasSmoothDirSupportLowerBound v (dirAntiderivExt v w) := by
  obtain ⟨t_min, ht, hb⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp hw
  exact hasSmoothDirSupportLowerBound_iff_exists_le.mpr
    ⟨t_min, ht, fun x hx ↦ dsupport_dirAntiderivExt_subset hv ht hb hx⟩

/-- **Unique PDE characterization of `dirAntiderivExt`**. -/
theorem eq_dirAntiderivExt_of_lineDerivOp_eq {v : E} (hv : ‖v‖ = 1)
    {u w : 𝓓'((⊤ : Opens E), ℂ)} (hu : HasSmoothDirSupportLowerBound v u) (hdu : ∂_{v} u = w) :
    u = dirAntiderivExt v w := by
  subst hdu; have hdu_low := hu.lineDerivOp v
  obtain ⟨b, hb, hbound⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp
    (hu.sub (hasSmoothDirSupportLowerBound_dirAntiderivExt hv hdu_low))
  rw [← sub_eq_zero]
  refine eq_zero_of_lineDerivOp_eq_zero_of_continuous_lower_bound hv ?_ hb.continuous hbound
  rw [lineDerivOp_sub_dist, lineDerivOp_dirAntiderivExt hv hdu_low, sub_self]

/-- **Distributional FTC, left inverse**: `dirAntiderivExt v (∂_{v} w) = w`. -/
@[simp] theorem dirAntiderivExt_lineDerivOp {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) : dirAntiderivExt v (∂_{v} w) = w :=
  (eq_dirAntiderivExt_of_lineDerivOp_eq hv hw rfl).symm

/-- **Consistency of `dirAntiderivExt` with `dirAntideriv`** under `HasDirSupportLowerBound v w`. -/
theorem dirAntiderivExt_eq_dirAntideriv {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) : dirAntiderivExt v w = dirAntideriv v w := by
  by_cases hv : ‖v‖ = 1
  · exact (eq_dirAntiderivExt_of_lineDerivOp_eq hv
      (hasDirSupportLowerBound_dirAntideriv hv hw).hasSmoothDirSupportLowerBound
      (lineDerivOp_dirAntideriv hv hw)).symm
  · rw [dirAntiderivExt_of_not (fun h ↦ hv h.1), dirAntideriv_of_not (fun h ↦ hv h.1)]

@[simp] theorem dirAntiderivExt_zero (v : E) :
    dirAntiderivExt v (0 : 𝓓'((⊤ : Opens E), ℂ)) = 0 := by
  rw [dirAntiderivExt_eq_dirAntideriv (hasDirSupportLowerBound_zero v), dirAntideriv_zero]

/-- Linearity of `Distribution.dirAntiderivExt v` under addition. -/
theorem dirAntiderivExt_add {v : E} (hv : ‖v‖ = 1) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasSmoothDirSupportLowerBound v w₁) (hw₂ : HasSmoothDirSupportLowerBound v w₂) :
    dirAntiderivExt v (w₁ + w₂) = dirAntiderivExt v w₁ + dirAntiderivExt v w₂ := by
  refine (eq_dirAntiderivExt_of_lineDerivOp_eq hv
    ((hasSmoothDirSupportLowerBound_dirAntiderivExt hv hw₁).add
      (hasSmoothDirSupportLowerBound_dirAntiderivExt hv hw₂)) ?_).symm
  rw [lineDerivOp_add_dist, lineDerivOp_dirAntiderivExt hv hw₁, lineDerivOp_dirAntiderivExt hv hw₂]

@[simp] theorem dirAntiderivExt_neg (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntiderivExt v (-w) = -dirAntiderivExt v w := by
  by_cases h : ‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w
  · refine (eq_dirAntiderivExt_of_lineDerivOp_eq h.1
      (hasSmoothDirSupportLowerBound_dirAntiderivExt h.1 h.2).neg ?_).symm
    rw [lineDerivOp_neg_dist, lineDerivOp_dirAntiderivExt h.1 h.2]
  · rw [dirAntiderivExt_of_not (by simpa using h), dirAntiderivExt_of_not h, neg_zero]

/-- Linearity of `Distribution.dirAntiderivExt v` under subtraction. -/
theorem dirAntiderivExt_sub {v : E} (hv : ‖v‖ = 1) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasSmoothDirSupportLowerBound v w₁) (hw₂ : HasSmoothDirSupportLowerBound v w₂) :
    dirAntiderivExt v (w₁ - w₂) = dirAntiderivExt v w₁ - dirAntiderivExt v w₂ := by
  rw [sub_eq_add_neg, dirAntiderivExt_add hv hw₁ hw₂.neg, dirAntiderivExt_neg, sub_eq_add_neg]

@[simp] theorem dirAntiderivExt_smul (v : E) (c : ℂ) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntiderivExt v (c • w) = c • dirAntiderivExt v w := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (0 : ℂ) • w = 0 by ext φ; simp, dirAntiderivExt_zero]; ext φ; simp
  · have hds : dsupport (c • w) = dsupport w := subset_antisymm
      (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])
      (dsupport_subset_dsupport fun _ _ hs φ hφ ↦
        (mul_eq_zero.mp (by simpa [smul_apply] using hs φ hφ)).resolve_left hc)
    by_cases h : ‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v w
    · refine (eq_dirAntiderivExt_of_lineDerivOp_eq h.1
        ((hasSmoothDirSupportLowerBound_dirAntiderivExt h.1 h.2).smul c) ?_).symm
      rw [show ∂_{v} (c • dirAntiderivExt v w) = c • ∂_{v} (dirAntiderivExt v w) by
        ext φ; simp [lineDerivOp_apply_apply], lineDerivOp_dirAntiderivExt h.1 h.2]
    · have h' : ¬(‖v‖ = 1 ∧ HasSmoothDirSupportLowerBound v (c • w)) := fun hcw ↦
        h ⟨hcw.1, hcw.2.of_dsupport_subset hds.symm.subset⟩
      rw [dirAntiderivExt_of_not h', dirAntiderivExt_of_not h]; ext φ; simp

/-- **Full smooth-shear conjugation invariance** of `dirAntiderivExt v`. -/
theorem dirShearPullback_neg_dirAntiderivExt_dirShearPullback {v : E} (hv : ‖v‖ = 1) {s : E → ℝ}
    (hs : ContDiff ℝ ∞ s) {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    dirShearPullback v (-s) (dirAntiderivExt v (dirShearPullback v s w)) = dirAntiderivExt v w := by
  have hsw := hasSmoothDirSupportLowerBound_dirShearPullback hv hs hw
  refine eq_dirAntiderivExt_of_lineDerivOp_eq hv
    (hasSmoothDirSupportLowerBound_dirShearPullback hv (contDiff_neg_fn hs)
      (hasSmoothDirSupportLowerBound_dirAntiderivExt hv hsw)) ?_
  rw [lineDerivOp_dirShearPullback, lineDerivOp_dirAntiderivExt hv hsw,
    dirShearPullback_neg_dirShearPullback hv hs]

/-- Symmetric smooth-shear conjugation invariance of `dirAntiderivExt v`. -/
theorem dirShearPullback_dirAntiderivExt_dirShearPullback_neg {v : E} (hv : ‖v‖ = 1) {s : E → ℝ}
    (hs : ContDiff ℝ ∞ s) {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    dirShearPullback v s (dirAntiderivExt v (dirShearPullback v (-s) w)) = dirAntiderivExt v w := by
  have h := dirShearPullback_neg_dirAntiderivExt_dirShearPullback hv (contDiff_neg_fn hs) hw
  rwa [_root_.neg_neg s] at h

/-- **Locality of `dirAntiderivExt` on `(-v)`-invariant open sets**. -/
theorem isVanishingOn_dirAntiderivExt_of_isVanishingOn {U : Opens E} {v : E} (hv : ‖v‖ = 1)
    (hU : ∀ x ∈ U, ∀ s : ℝ, 0 ≤ s → x - s • v ∈ U) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) (hvan : IsVanishingOn w U) :
    IsVanishingOn (dirAntiderivExt v w) U := by
  obtain ⟨t_min, ht, hb⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp hw
  rw [dirAntiderivExt_eq_of_smooth_lower_bound hv ht hb]
  let V : Opens E := ⟨dirShear v (-t_min) ⁻¹' U,
    U.isOpen.preimage (contDiff_dirShear v (contDiff_neg_fn ht)).continuous⟩
  have hV_inv (y : E) (hy : y ∈ V) (s : ℝ) (hs : 0 ≤ s) : y - s • v ∈ V := by
    change dirShear v (-t_min) (y - s • v) ∈ U; rw [dirShear_sub_smul hv]; exact hU _ hy s hs
  have hvan_neg : IsVanishingOn (dirShearPullback v (-t_min) w) V := by
    rw [isVanishingOn_iff_disjoint_dsupport _ V.isOpen,
      dsupport_dirShearPullback hv (contDiff_neg_fn ht)]
    exact disjoint_left.mpr fun y hyV hyw ↦ (hvan.disjoint_dsupport U.isOpen).le_bot ⟨hyV, hyw⟩
  have hvan_anti := isVanishingOn_dirAntideriv_of_isVanishingOn hv hV_inv
    (hasDirSupportLowerBound_dirShearPullback_neg hv ht hb) hvan_neg
  rw [isVanishingOn_iff_disjoint_dsupport _ U.isOpen, dsupport_dirShearPullback hv ht]
  refine disjoint_left.mpr fun x hxU hx_anti ↦
    (hvan_anti.disjoint_dsupport V.isOpen).le_bot ⟨?_, hx_anti⟩
  change dirShear v (-t_min) (dirShear v t_min x) ∈ U; rwa [dirShear_neg_dirShear hv]

/-- **Restriction locality of `dirAntiderivExt` on `(-v)`-invariant open sets**. -/
theorem restrictCLM_dirAntiderivExt_eq_of_restrictCLM_eq {U : Opens E} {v : E} (hv : ‖v‖ = 1)
    (hU : ∀ x ∈ U, ∀ s : ℝ, 0 ≤ s → x - s • v ∈ U) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasSmoothDirSupportLowerBound v w₁) (hw₂ : HasSmoothDirSupportLowerBound v w₂)
    (heq : (restrictCLM w₁ : 𝓓'(U, ℂ)) = restrictCLM w₂) :
    (restrictCLM (dirAntiderivExt v w₁) : 𝓓'(U, ℂ)) = restrictCLM (dirAntiderivExt v w₂) := by
  have hvan_sub : IsVanishingOn (w₁ - w₂) U := fun φ hφ ↦ by
    let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hmono : (TestFunction.monoCLM ℝ φU : 𝓓((⊤ : Opens E), ℝ)) = φ := by ext x; simp [φU]
    simpa [restrictCLM_apply, hmono, sub_eq_zero] using congrArg (fun T : 𝓓'(U, ℂ) ↦ T φU) heq
  have hvan_anti := isVanishingOn_dirAntiderivExt_of_isVanishingOn hv hU (hw₁.sub hw₂) hvan_sub
  rw [dirAntiderivExt_sub hv hw₁ hw₂] at hvan_anti
  ext ψ; rw [← sub_eq_zero, restrictCLM_apply, restrictCLM_apply, ← sub_apply]
  exact hvan_anti _ ((show ⇑(TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) = ⇑ψ by
    ext x; simp) ▸ ψ.tsupport_subset)

/-! ### 6. Wavefront Propagation and Ray-Convolution Integral Notation -/

/-- **Conormal wavefront bound for `dirAntiderivExt`**. -/
theorem waveFrontSet_dirAntiderivExt_subset_union_orthogonal {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    (dirAntiderivExt v w).waveFrontSet ⊆
      w.waveFrontSet ∪ (Set.univ ×ˢ (((ℝ ∙ v)ᗮ : Set E) \ {0})) := by
  have hsub := PaperLib.Distribution.waveFrontSet_subset_lineDerivOp_union_orthogonal v
    (dirAntiderivExt v w)
  rwa [lineDerivOp_dirAntiderivExt hv hw] at hsub

private lemma exists_cylinder_hasDirSupportLowerBound {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) {R : ℝ} (hR : 0 < R) :
    let Cyl : Opens E := ⟨{y : E | ‖TauCeti.orthoProjPerp v y‖ < R},
      isOpen_lt (continuous_norm.comp (TauCeti.continuous_orthoProjPerp v)) continuous_const⟩
    (∀ y ∈ Cyl, ∀ t : ℝ, 0 ≤ t → y - t • v ∈ Cyl) ∧
      ∃ w_loc : 𝓓'((⊤ : Opens E), ℂ), HasDirSupportLowerBound v w_loc ∧
        w_loc.waveFrontSet ⊆ w.waveFrontSet ∧
        (restrictCLM w_loc : 𝓓'(Cyl, ℂ)) = restrictCLM w ∧
        (restrictCLM (dirAntideriv v w_loc) : 𝓓'(Cyl, ℂ)) = restrictCLM (dirAntiderivExt v w) := by
  intro Cyl
  have hCyl_inv (y : E) (hy : y ∈ Cyl) (t : ℝ) (_ : 0 ≤ t) : y - t • v ∈ Cyl := by
    change ‖TauCeti.orthoProjPerp v (y - t • v)‖ < R
    rw [sub_eq_add_neg, ← neg_smul, TauCeti.orthoProjPerp_add_smul hv]; exact hy
  obtain ⟨t_min, ht_cd, ht_min⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp hw
  obtain ⟨ψ_b, hψ_b, -, hψ_one, _, hψ_supp⟩ :=
    (ProperSpace.isCompact_closedBall (0 : E) R).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : R < R + 1))
  let χ : E → ℝ := ψ_b ∘ TauCeti.orthoProjPerp v
  have hχ : ContDiff ℝ ∞ χ := hψ_b.comp (TauCeti.contDiff_orthoProjPerp v)
  let w_loc : 𝓓'((⊤ : Opens E), ℂ) := smulLeftCLM hχ w
  have hw_loc_low : HasDirSupportLowerBound v w_loc := by
    obtain ⟨u₀, _, hu₀⟩ := (ProperSpace.isCompact_closedBall (0 : E) (R + 1)).exists_isMinOn
      ⟨0, mem_closedBall_self (by positivity)⟩ ht_cd.continuous.continuousOn
    refine ⟨t_min u₀, fun y hy ↦ ?_⟩
    obtain ⟨hyχ, hyw⟩ := dsupport_smulLeftCLM_subset_inter hχ w hy
    exact (hu₀ (ball_subset_closedBall (hψ_supp (tsupport_comp_subset_preimage ψ_b
      (TauCeti.continuous_orthoProjPerp v) hyχ)))).trans (ht_min y hyw)
  have hrest_w : (restrictCLM w_loc : 𝓓'(Cyl, ℂ)) = restrictCLM w := by
    ext φ; rw [restrictCLM_apply, restrictCLM_apply, smulLeftCLM_apply]
    refine map_eq_map_of_eventuallyEq w (mem_nhdsSet_iff_forall.mpr fun y _ ↦ ?_)
    let φ_top : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ φ
    by_cases hyφ : y ∈ tsupport (φ_top : E → ℝ)
    · have hy_Cyl : y ∈ Cyl :=
        φ.tsupport_subset ((show (φ_top : E → ℝ) = ⇑φ by ext z; simp [φ_top]) ▸ hyφ)
      filter_upwards [Cyl.isOpen.mem_nhds hy_Cyl] with z hz
      have hχz : χ z = 1 :=
        interior_subset (hψ_one (ball_subset_closedBall (mem_ball_zero_iff.mpr hz)))
      rw [TestFunction.smulLeftCLM_apply, hχz, one_smul]
    · filter_upwards [(isClosed_tsupport (φ_top : E → ℝ)).isOpen_compl.mem_nhds hyφ] with z hz
      rw [TestFunction.smulLeftCLM_apply]; change χ z • φ_top z = φ_top z
      rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
  refine ⟨hCyl_inv, w_loc, hw_loc_low,
    fun p hp ↦ (waveFrontSet_smulLeftCLM_subset w hχ hp).1, hrest_w, ?_⟩
  rw [← dirAntiderivExt_eq_dirAntideriv hw_loc_low]
  exact restrictCLM_dirAntiderivExt_eq_of_restrictCLM_eq hv hCyl_inv
    hw_loc_low.hasSmoothDirSupportLowerBound hw hrest_w

/-- **Microlocal propagation for `dirAntiderivExt` on `(-v)`-invariant open sets**: if `U ⊆ E` is
open and invariant under translation by `-t • v` (`t ≥ 0`), `‖v‖ = 1`,
`HasSmoothDirSupportLowerBound v w`, `η₀ ∈ (ℝ ∙ v)ᗮ`, and `w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅`, then
`(dirAntiderivExt v w).waveFrontSet ∩ (U ×ˢ {η₀}) = ∅`. -/
theorem waveFrontSet_dirAntiderivExt_inter_prod_singleton_eq_empty {v : E} (hv : ‖v‖ = 1)
    {U : Set E} (hUo : IsOpen U) (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) (hwf : w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅) :
    (dirAntiderivExt v w).waveFrontSet ∩ (U ×ˢ {η₀}) = ∅ := by
  refine subset_empty_iff.mp ?_
  rintro ⟨x₀, η⟩ ⟨hp_wf, hx₀U, hη_eq⟩
  have hη_val : η = η₀ := hη_eq; rw [hη_val] at hp_wf
  let R : ℝ := ‖x₀‖ + 1
  obtain ⟨hCyl_inv, w_loc, hw_loc_low, hwf_sub, _, hrest_anti⟩ :=
    exists_cylinder_hasDirSupportLowerBound hv hw (by positivity : 0 < R)
  let Cyl : Opens E := ⟨{y : E | ‖TauCeti.orthoProjPerp v y‖ < R},
    isOpen_lt (continuous_norm.comp (TauCeti.continuous_orthoProjPerp v)) continuous_const⟩
  have hx₀_Cyl : x₀ ∈ Cyl := (norm_orthoProjPerp_le_norm hv x₀).trans_lt (by dsimp [R]; linarith)
  have hwf_loc_U : w_loc.waveFrontSet ∩ ((U ∩ Cyl) ×ˢ {η₀}) = ∅ :=
    subset_empty_iff.mp fun p ⟨hp, ⟨hpU, _⟩, hpη⟩ ↦
      eq_empty_iff_forall_notMem.mp hwf p ⟨hwf_sub hp, hpU, hpη⟩
  have hanti_empty := waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty hv
    (hUo.inter Cyl.isOpen) (fun y ⟨hyU, hyC⟩ t ht ↦ ⟨hU y hyU t ht, hCyl_inv y hyC t ht⟩)
    hw_loc_low hη₀ hwf_loc_U
  have hwf_eq := waveFrontSet_inter_eq_of_restrictCLM_eq (le_top : Cyl ≤ ⊤) hrest_anti
  have hmem_loc : (x₀, η₀) ∈ (dirAntideriv v w_loc).waveFrontSet := by
    have hmem_rhs : (x₀, η₀) ∈ (dirAntiderivExt v w).waveFrontSet ∩ (Cyl : Set E) ×ˢ Set.univ :=
      ⟨hp_wf, hx₀_Cyl, trivial⟩
    rw [← hwf_eq] at hmem_rhs; exact hmem_rhs.1
  exact eq_empty_iff_forall_notMem.mp hanti_empty (x₀, η₀) ⟨hmem_loc, ⟨hx₀U, hx₀_Cyl⟩, rfl⟩

/-- When `‖v‖ = 1` and `HasSmoothDirSupportLowerBound v w`, the forward-ray sweep
`⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x` is closed in `E` for every `η₀ : E`. -/
theorem isClosed_biUnion_forwardRay_of_hasSmoothDirSupportLowerBound {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) (η₀ : E) :
    IsClosed (⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x) := by
  let V : Set E := ⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x
  refine closure_subset_iff_isClosed.mp fun y₀ hy₀ ↦ ?_
  let R : ℝ := ‖y₀‖ + 2
  obtain ⟨_, w_loc, hw_loc_low, _, hrest_w, _⟩ :=
    exists_cylinder_hasDirSupportLowerBound hv hw (by positivity : 0 < R)
  let Cyl : Opens E := ⟨{y : E | ‖TauCeti.orthoProjPerp v y‖ < R},
    isOpen_lt (continuous_norm.comp (TauCeti.continuous_orthoProjPerp v)) continuous_const⟩
  let V_loc : Set E := ⋃ x ∈ {x : E | (x, η₀) ∈ w_loc.waveFrontSet}, forwardRay v x
  have hV_loc_closed := isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound hv hw_loc_low η₀
  have hwf_eq := waveFrontSet_inter_eq_of_restrictCLM_eq (le_top : Cyl ≤ ⊤) hrest_w
  have hxC {x : E} {t : ℝ} (hyb : x + t • v ∈ ball y₀ 1) : x ∈ Cyl := by
    change ‖TauCeti.orthoProjPerp v x‖ < R
    rw [← TauCeti.orthoProjPerp_add_smul hv x t]
    have hdist : ‖(x + t • v) - y₀‖ < 1 := by simpa [dist_eq_norm] using hyb
    exact (norm_orthoProjPerp_le_norm hv (x + t • v)).trans_lt
      (by dsimp [R]; linarith [norm_sub_norm_le (x + t • v) y₀])
  have hball_eq : ball y₀ 1 ∩ V = ball y₀ 1 ∩ V_loc := by
    ext y; refine ⟨fun ⟨hyb, hyV⟩ ↦ ⟨hyb, ?_⟩, fun ⟨hyb, hyV⟩ ↦ ⟨hyb, ?_⟩⟩
    · obtain ⟨x, hx_wf, t, ht0, rfl⟩ := mem_iUnion₂.mp hyV
      have hm : (x, η₀) ∈ w.waveFrontSet ∩ (Cyl : Set E) ×ˢ Set.univ := ⟨hx_wf, hxC hyb, trivial⟩
      rw [← hwf_eq] at hm; exact mem_biUnion hm.1 ⟨t, ht0, rfl⟩
    · obtain ⟨x, hx_wf, t, ht0, rfl⟩ := mem_iUnion₂.mp hyV
      have hm : (x, η₀) ∈ w_loc.waveFrontSet ∩ (Cyl : Set E) ×ˢ Set.univ :=
        ⟨hx_wf, hxC hyb, trivial⟩
      rw [hwf_eq] at hm; exact mem_biUnion hm.1 ⟨t, ht0, rfl⟩
  have hy₀_loc : y₀ ∈ V_loc := hV_loc_closed.closure_subset <|
    mem_closure_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨z, ⟨hzU, hzb⟩, hzV⟩ :=
        mem_closure_iff_nhds.mp hy₀ _ (Filter.inter_mem hU (ball_mem_nhds y₀ zero_lt_one))
      exact ⟨z, hzU, ((Set.ext_iff.mp hball_eq z).mp ⟨hzb, hzV⟩).2⟩
  exact ((Set.ext_iff.mp hball_eq y₀).mpr ⟨mem_ball_self zero_lt_one, hy₀_loc⟩).2

/-- **Propagation of singularities of `dirAntiderivExt v w` along forward rays**: for `‖v‖ = 1` and
`HasSmoothDirSupportLowerBound v w`, every element of `(dirAntiderivExt v w).waveFrontSet` either
lies in `w.waveFrontSet` or has the form `(x + t • v, η₀)` with `(x, η₀) ∈ w.waveFrontSet`,
`η₀ ∈ (ℝ ∙ v)ᗮ`, and `0 ≤ t`. -/
theorem waveFrontSet_dirAntiderivExt_subset {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) :
    (dirAntiderivExt v w).waveFrontSet ⊆
      w.waveFrontSet ∪
        {p : E × E | ∃ x : E, ∃ t : ℝ,
          (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} := by
  rintro ⟨y, η₀⟩ hp
  rcases waveFrontSet_dirAntiderivExt_subset_union_orthogonal hv hw hp with h_w | ⟨_, hη₀_perp, _⟩
  · exact Or.inl h_w
  · let V : Set E := ⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x
    have hV_closed := isClosed_biUnion_forwardRay_of_hasSmoothDirSupportLowerBound hv hw η₀
    by_cases hyV : y ∈ V
    · obtain ⟨x, hx_wf, t, ht0, rfl⟩ := mem_iUnion₂.mp hyV
      exact Or.inr ⟨x, t, hx_wf, hη₀_perp, ht0, rfl⟩
    · exfalso
      have hU_inv (z : E) (hz : z ∈ Vᶜ) (t : ℝ) (ht : 0 ≤ t) : z - t • v ∈ Vᶜ := fun hmem ↦ by
        obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp hmem
        exact hz ((show (z - t • v) + t • v = z by abel) ▸
          mem_biUnion hxS (add_smul_mem_forwardRay hzx ht))
      have hwf_U : w.waveFrontSet ∩ (Vᶜ ×ˢ {η₀}) = ∅ :=
        subset_empty_iff.mp fun ⟨x, ζ⟩ ⟨hx, hxU, hζ⟩ ↦
          hxU (mem_biUnion ((show ζ = η₀ from hζ) ▸ hx) (self_mem_forwardRay v x))
      have hanti_U := waveFrontSet_dirAntiderivExt_inter_prod_singleton_eq_empty
        hv hV_closed.isOpen_compl hU_inv hw hη₀_perp hwf_U
      exact eq_empty_iff_forall_notMem.mp hanti_U (y, η₀) ⟨hp, hyV, rfl⟩

/-- Set-difference formulation of forward-ray propagation for `dirAntiderivExt v w`. -/
theorem waveFrontSet_dirAntiderivExt_diff_subset {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    (dirAntiderivExt v w).waveFrontSet \ w.waveFrontSet ⊆
      {p : E × E | ∃ x : E, ∃ t : ℝ,
        (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} :=
  fun _ ⟨hp, hnot⟩ ↦ (waveFrontSet_dirAntiderivExt_subset hv hw hp).resolve_left hnot

/-- **Distributional ray-convolution integral** `∫_0^∞ w(x - t • v) dt` (`dirAntiderivExt v w`). -/
@[expose] def rayConvIntegral (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) :=
  dirAntiderivExt v w

/-- Definitional equation for `Distribution.rayConvIntegral`. -/
theorem rayConvIntegral_def (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    rayConvIntegral v w = dirAntiderivExt v w := rfl

/-- Agreement of `rayConvIntegral v w` with `dirAntideriv v w` under `HasDirSupportLowerBound v`. -/
theorem rayConvIntegral_eq_dirAntideriv {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) : rayConvIntegral v w = dirAntideriv v w :=
  dirAntiderivExt_eq_dirAntideriv hw

@[simp] theorem lineDerivOp_rayConvIntegral {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) : ∂_{v} (rayConvIntegral v w) = w :=
  lineDerivOp_dirAntiderivExt hv hw
@[simp] theorem rayConvIntegral_lineDerivOp {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasSmoothDirSupportLowerBound v w) : rayConvIntegral v (∂_{v} w) = w :=
  dirAntiderivExt_lineDerivOp hv hw

/-- Wavefront propagation bound for `rayConvIntegral v w` in backward-ray convolution form. -/
theorem waveFrontSet_rayConvIntegral_diff_subset {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasSmoothDirSupportLowerBound v w) :
    (rayConvIntegral v w).waveFrontSet \ w.waveFrontSet ⊆
      {p : E × E | ∃ t : ℝ, 0 ≤ t ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ (p.1 - t • v, p.2) ∈ w.waveFrontSet} := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨y, t, hy_wf, hξ_perp, ht0, hx_eq⟩ := waveFrontSet_dirAntiderivExt_diff_subset hv hw hp
  dsimp only at hy_wf hξ_perp hx_eq
  exact ⟨t, ht0, hξ_perp, (show x - t • v = y by rw [hx_eq]; abel) ▸ hy_wf⟩

end ConstantShiftAndCounterexample

section L1RayConvIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local integrability of `x ↦ ∫ t in Set.Ioi 0, f (x - t • v)` for `f ∈ L¹(E)` and `‖v‖ = 1`. -/
theorem locallyIntegrable_integral_Ioi_sub_smul {v : E} (hv : ‖v‖ = 1) {f : E → ℂ}
    (hf : Integrable f volume) :
    LocallyIntegrable (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), f (x - t • v)) volume := by
  simp_rw [integral_Ioi_sub_smul_eq_integral_Iic_orthoProjPerp v f]
  exact locallyIntegrable_integral_Iic_orthoProjPerp hv hf

/-- **`L¹` slice representation of `dirAntiderivExt`**. -/
theorem dirAntiderivExt_ofFun {v : E} (hv : ‖v‖ = 1) {f : E → ℂ} (hf : Integrable f volume)
    (hsupp : HasSmoothDirSupportLowerBound v (ofFun (⊤ : Opens E) f volume ⊤)) :
    dirAntiderivExt v (ofFun (⊤ : Opens E) f volume ⊤) = ofFun (⊤ : Opens E)
      (fun x : E ↦ ∫ s in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + s • v)) volume ⊤ := by
  obtain ⟨t_min, ht, hb⟩ := hasSmoothDirSupportLowerBound_iff_exists_le.mp hsupp
  rw [dirAntiderivExt_eq_of_smooth_lower_bound hv ht hb]
  have hw_neg : HasDirSupportLowerBound v
      (ofFun (⊤ : Opens E) (f ∘ dirShear v (-t_min)) volume ⊤) := by
    rw [← dirShearPullback_ofFun hv (contDiff_neg_fn ht) hf.locallyIntegrable]
    exact hasDirSupportLowerBound_dirShearPullback_neg hv ht hb
  have hf_neg_int : Integrable (f ∘ dirShear v (-t_min)) volume :=
    (measurePreserving_dirShear hv ht.neg.continuous.measurable).integrable_comp_of_integrable hf
  rw [dirShearPullback_ofFun hv (contDiff_neg_fn ht) hf.locallyIntegrable,
    dirAntideriv_ofFun hv hf_neg_int hw_neg,
    dirShearPullback_ofFun hv ht (locallyIntegrable_integral_Iic_orthoProjPerp hv hf_neg_int)]
  congr 1; ext x; dsimp only [Function.comp_apply]
  let c : ℝ := t_min (TauCeti.orthoProjPerp v x)
  rw [orthoProjPerp_dirShear hv t_min x, inner_dirShear_right hv t_min x]
  have hline (r : ℝ) : dirShear v (-t_min) (TauCeti.orthoProjPerp v x + r • v) =
      TauCeti.orthoProjPerp v x + (r + c) • v := by
    rw [dirShear_ortho_add_smul hv (-t_min) (TauCeti.orthoProjPerp_mem_orthogonal hv x),
      Pi.neg_apply, sub_neg_eq_add]
  simp_rw [hline]; let g (s : ℝ) : ℂ := f (TauCeti.orthoProjPerp v x + s • v)
  rw [show (∫ r in Set.Iic (⟪x, v⟫_ℝ - c), g (r + c)) =
      ∫ r : ℝ, (Set.Iic (⟪x, v⟫_ℝ - c)).indicator (fun r ↦ g (r + c)) r from
      (integral_indicator measurableSet_Iic).symm,
    show (∫ s in Set.Iic ⟪x, v⟫_ℝ, g s) = ∫ s : ℝ, (Set.Iic ⟪x, v⟫_ℝ).indicator g s from
      (integral_indicator measurableSet_Iic).symm,
    ← integral_add_right_eq_self (fun s ↦ (Set.Iic ⟪x, v⟫_ℝ).indicator g s) c]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  have hle : r ≤ ⟪x, v⟫_ℝ - c ↔ r + c ≤ ⟪x, v⟫_ℝ := by constructor <;> intro h <;> linarith
  by_cases hr : r + c ≤ ⟪x, v⟫_ℝ
  · simp [Set.indicator_of_mem, hr, hle.mpr hr]
  · simp [Set.indicator_of_notMem, hr, mt hle.mp hr]

/-- **`L¹` representation of `rayConvIntegral`**. -/
theorem rayConvIntegral_ofFun {v : E} (hv : ‖v‖ = 1) {f : E → ℂ} (hf : Integrable f volume)
    (hsupp : HasSmoothDirSupportLowerBound v (ofFun (⊤ : Opens E) f volume ⊤)) :
    rayConvIntegral v (ofFun (⊤ : Opens E) f volume ⊤) =
      ofFun (⊤ : Opens E) (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), f (x - t • v)) volume ⊤ := by
  rw [rayConvIntegral_def, dirAntiderivExt_ofFun hv hf hsupp]; congr 1; ext x
  exact (integral_Ioi_sub_smul_eq_integral_Iic_orthoProjPerp v f x).symm

/-- Pointwise-support formulation of `rayConvIntegral_ofFun`. -/
theorem rayConvIntegral_ofFun_of_support {v : E} (hv : ‖v‖ = 1) {f : E → ℂ}
    (hf : Integrable f volume) (hsupp : ∃ t_min : E → ℝ, ContDiff ℝ ∞ t_min ∧
      ∀ x ∈ Function.support f, t_min (TauCeti.orthoProjPerp v x) ≤ ⟪x, v⟫_ℝ) :
    rayConvIntegral v (ofFun (⊤ : Opens E) f volume ⊤) =
      ofFun (⊤ : Opens E) (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), f (x - t • v)) volume ⊤ := by
  obtain ⟨t_min, ht, hb⟩ := hsupp
  exact rayConvIntegral_ofFun hv hf (hasSmoothDirSupportLowerBound_iff_exists_le.mpr
    ⟨t_min, ht, dsupport_ofFun_le_of_support ht.continuous hf.locallyIntegrable hb⟩)

end L1RayConvIntegral
end Distribution
end Papers.arxiv_1507_06704
end
