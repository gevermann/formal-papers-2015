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
public import PaperLib.Analysis.Microlocal.SingularSupport

import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# The Distributional Directional Antiderivative

Let `E` be a finite-dimensional real inner product space and `v : E` a unit vector (`‖v‖ = 1`).
This module formalizes the construction and foundational properties of the distributional
directional antiderivative `ℐ_v` in Section 1 of Brian Sherson,
*Wavefront sets of convolutions of distributions with (weighted) line integral distributions*
(`arXiv:1507.06704v1`), establishing its cutoff-independence, `L¹` slice representation,
distributional fundamental theorem of calculus, and locality on `(-v)`-invariant open sets.

## Main declarations

* `Distribution.HasDirSupportLowerBound`: directional lower-bound condition
  `∃ t_min : ℝ, ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ`, together with algebraic, derivative,
  compactness, and smooth-multiplier closure properties and
  `Distribution.exists_unitIntegral_testFunction_Iio`.
* `TestFunction.dirAntiderivCLM`: continuous linear map
  `𝓓((⊤ : Opens E), F) →L[ℝ] 𝓓((⊤ : Opens E), F)` realizing
  `φ ↦ (x ↦ ∫ s in Set.Iic ⟪x, v⟫_ℝ, (φ (orthoProjPerp v x + s • v) - ψ₀ s • X_v φ x))`
  for `‖v‖ = 1` and `∫ s : ℝ, ψ₀ s = 1`, with orthogonal slice evaluation and directional
  derivative identities (`dirAntiderivCLM_lineDerivOp`, `lineDerivOp_dirAntiderivCLM_apply`,
  `exists_dirAntiderivCLM_ne`).
* `Distribution.dirAntideriv`: canonical distributional directional antiderivative
  `w ↦ ℐ_v w` on `𝓓'((⊤ : Opens E), ℂ)`, independent of the auxiliary cutoff `ψ₀` supported in
  `(-∞, t_min)` (`dirAntideriv_pairing_eq_of_tsupport_subset_Iio`).
* `Distribution.locallyIntegrable_integral_Iic_orthoProjPerp`,
  `Distribution.dirAntideriv_ofFun`, `Distribution.dirAntideriv_ofFun_of_support`:
  representation of `dirAntideriv v (ofFun ⊤ f volume ⊤)` for `f ∈ L¹(E)` satisfying the
  directional support condition by the slice integral
  `x ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (orthoProjPerp v x + t • v)`.
* `Distribution.lineDerivOp_dirAntideriv`, `Distribution.dirAntideriv_lineDerivOp`:
  distributional fundamental theorem of calculus `∂_{v} (dirAntideriv v w) = w` and
  `dirAntideriv v (∂_{v} w) = w`.
* `Distribution.isVanishingOn_dirAntideriv_of_isVanishingOn`,
  `Distribution.restrictCLM_dirAntideriv_eq_of_restrictCLM_eq`,
  `Distribution.restrictCLM_dirAntideriv_eq_of_isCompact`: locality of `dirAntideriv v` on
  open sets invariant under translation in direction `-v`.

## Source correspondence

* `dist-directional-antiderivative.tex` (`arXiv:1507.06704v1`):
  * `\label{eq:support-condition}`: `Distribution.HasDirSupportLowerBound`,
    `Distribution.hasDirSupportLowerBound_of_isCompact`,
    `Distribution.exists_unitIntegral_testFunction_Iio`
  * `\label{defn:dist-anti-partial-deriv}`: `TestFunction.dirAntiderivCLM`,
    `TestFunction.dirAntiderivCLM_ortho_add_smul`, `Distribution.dirAntideriv`,
    `Distribution.dirAntideriv_apply_of_tsupport_subset_Iio`,
    `Distribution.complexPairing_dirAntideriv_of_tsupport_subset_Iio`
  * Cutoff-independence proposition (lines 46–71):
    `Distribution.dirAntideriv_pairing_eq_of_tsupport_subset_Iio`,
    `TestFunction.exists_dirAntiderivCLM_ne`
  * `L¹` directional antiderivative proposition (lines 75–108):
    `Distribution.locallyIntegrable_integral_Iic_orthoProjPerp`,
    `Distribution.integral_Iic_orthoProjPerp_ortho_add_smul`,
    `Distribution.dirAntideriv_ofFun`, `Distribution.dirAntideriv_ofFun_of_support`
  * Fundamental theorem of calculus proposition (lines 109–136):
    `Distribution.lineDerivOp_dirAntideriv`, `Distribution.lineDerivOp_dirAntideriv_of_isCompact`,
    `Distribution.dirAntideriv_lineDerivOp`, `Distribution.dirAntideriv_lineDerivOp_of_isCompact`
  * `(-v)`-invariant locality proposition (lines 137–169):
    `Distribution.isVanishingOn_dirAntideriv_of_isVanishingOn`,
    `Distribution.restrictCLM_dirAntideriv_eq_of_restrictCLM_eq`,
    `Distribution.restrictCLM_dirAntideriv_eq_of_isCompact`
-/

public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open Distribution TestFunction
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Interval Topology

private lemma exists_lt_of_isCompact_subset_Iio {K : Set ℝ} (hK : IsCompact K) {a : ℝ}
    (hsub : K ⊆ Set.Iio a) : ∃ b < a, K ⊆ Set.Iic b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a - 1, by linarith, empty_subset _⟩
  · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne continuousOn_id
    have hx₀a : x₀ < a := hsub hx₀K
    exact ⟨x₀, hx₀a, fun x hx ↦ hx₀max hx⟩

/-! ### 1. Directional Support Lower Bound -/

namespace Distribution

section SupportLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A distribution `w : 𝓓'((⊤ : Opens E), ℂ)` has a **directional support lower bound** along
`v : E` if the inner product `⟪x, v⟫_ℝ` is bounded below on `dsupport w`. -/
@[expose] def HasDirSupportLowerBound (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∃ t_min : ℝ, ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ

/-- Definitional equation for `Distribution.HasDirSupportLowerBound`. -/
theorem hasDirSupportLowerBound_def (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    HasDirSupportLowerBound v w = (∃ t_min : ℝ, ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ) :=
  rfl

@[grind =]
theorem hasDirSupportLowerBound_iff {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasDirSupportLowerBound v w ↔ ∃ t_min : ℝ, ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ :=
  Iff.rfl

private lemma notMem_dsupport_zero_top (x : E) :
    x ∉ dsupport (0 : 𝓓'((⊤ : Opens E), ℂ)) := fun hx ↦
  (mem_dsupport_iff x).mp hx ∅ (fun _ _ ↦ rfl) isClosed_empty

/-- The zero distribution satisfies `HasDirSupportLowerBound` in every direction. -/
@[simp]
theorem hasDirSupportLowerBound_zero (v : E) :
    HasDirSupportLowerBound v (0 : 𝓓'((⊤ : Opens E), ℂ)) :=
  ⟨0, fun x hx ↦ False.elim (notMem_dsupport_zero_top x hx)⟩

/-- Every compactly supported distribution satisfies `HasDirSupportLowerBound` in every
direction `v : E`. -/
theorem hasDirSupportLowerBound_of_isCompact {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : IsCompact (dsupport w)) (v : E) : HasDirSupportLowerBound v w := by
  rcases (dsupport w).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, fun x hx ↦ False.elim (by simp [hemp] at hx)⟩
  · obtain ⟨x₀, _, hx₀⟩ :=
      hw.exists_isMinOn hne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
    exact ⟨⟪x₀, v⟫_ℝ, fun x hx ↦ hx₀ hx⟩

/-- Monotonicity of `HasDirSupportLowerBound` under inclusion of distributional supports. -/
theorem HasDirSupportLowerBound.of_dsupport_subset {v : E} {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₂ : HasDirSupportLowerBound v w₂) (hsub : dsupport w₁ ⊆ dsupport w₂) :
    HasDirSupportLowerBound v w₁ := by
  obtain ⟨t_min, ht⟩ := hw₂
  exact ⟨t_min, fun x hx ↦ ht x (hsub hx)⟩

/-- Closure of `HasDirSupportLowerBound` under addition of distributions. -/
theorem HasDirSupportLowerBound.add {v : E} {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasDirSupportLowerBound v w₁) (hw₂ : HasDirSupportLowerBound v w₂) :
    HasDirSupportLowerBound v (w₁ + w₂) := by
  obtain ⟨t₁, ht₁⟩ := hw₁
  obtain ⟨t₂, ht₂⟩ := hw₂
  refine ⟨min t₁ t₂, fun x hx ↦ ?_⟩
  have hcoe : (⇑(w₁ + w₂) : 𝓓((⊤ : Opens E), ℝ) → ℂ) = ⇑w₁ + ⇑w₂ := rfl
  rcases dsupport_add_subset ⇑w₁ ⇑w₂ (hcoe ▸ hx) with hx₁ | hx₂
  · exact (min_le_left t₁ t₂).trans (ht₁ x hx₁)
  · exact (min_le_right t₁ t₂).trans (ht₂ x hx₂)

/-- Closure of `HasDirSupportLowerBound` under negation. -/
theorem HasDirSupportLowerBound.neg {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) : HasDirSupportLowerBound v (-w) :=
  hw.of_dsupport_subset <| dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ]

@[simp]
theorem hasDirSupportLowerBound_neg_iff {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasDirSupportLowerBound v (-w) ↔ HasDirSupportLowerBound v w :=
  ⟨fun h ↦ neg_neg w ▸ h.neg, HasDirSupportLowerBound.neg⟩

/-- Closure of `HasDirSupportLowerBound` under subtraction. -/
theorem HasDirSupportLowerBound.sub {v : E} {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasDirSupportLowerBound v w₁) (hw₂ : HasDirSupportLowerBound v w₂) :
    HasDirSupportLowerBound v (w₁ - w₂) :=
  sub_eq_add_neg w₁ w₂ ▸ hw₁.add hw₂.neg

/-- Closure of `HasDirSupportLowerBound` under scalar multiplication. -/
theorem HasDirSupportLowerBound.smul {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) (c : R) : HasDirSupportLowerBound v (c • w) :=
  hw.of_dsupport_subset <| dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ]

/-- Closure of `HasDirSupportLowerBound` under directional differentiation in any direction. -/
theorem HasDirSupportLowerBound.lineDerivOp {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) (u : E) : HasDirSupportLowerBound v (∂_{u} w) :=
  hw.of_dsupport_subset (dsupport_lineDerivOp_subset u)

/-- Closure of `HasDirSupportLowerBound` under multiplication by a smooth real function. -/
theorem HasDirSupportLowerBound.smulLeftCLM {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasDirSupportLowerBound v (Distribution.smulLeftCLM hg w) :=
  hw.of_dsupport_subset ((dsupport_smulLeftCLM_subset_inter hg w).trans inter_subset_right)

/-- Closure of `HasDirSupportLowerBound` under multiplication by a smooth complex function. -/
theorem HasDirSupportLowerBound.smulLeftOnCLM [FiniteDimensional ℝ E] {v : E}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g (⊤ : Opens E)) :
    HasDirSupportLowerBound v (Distribution.smulLeftOnCLM hg w) := by
  refine hw.of_dsupport_subset (dsupport_subset_dsupport fun s _ hs φ hφ ↦ ?_)
  let ψ : 𝓓((⊤ : Opens E), ℂ) :=
    TestFunction.smulLeftOnCLM hg (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  rw [smulLeftOnCLM_def hg w φ ψ (fun x ↦ by simp [ψ]), complexPairing_apply]
  have hsub (L : ℂ →L[ℝ] ℝ) : tsupport (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) ⊆ s := by
    refine ((tsupport_comp_subset (map_zero L) ψ).trans ?_).trans hφ
    exact closure_mono fun x hx h0 ↦ hx (by simp [ψ, h0])
  simp [hs _ (hsub reCLM), hs _ (hsub imCLM)]

end SupportLowerBound

/-- For every `t_min : ℝ`, there exists a smooth compactly supported test function
`ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)` with `∫ s : ℝ, ψ₀ s = 1` and `tsupport ψ₀ ⊆ (-∞, t_min)`. -/
theorem exists_unitIntegral_testFunction_Iio (t_min : ℝ) :
    ∃ ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ), (∫ s : ℝ, ψ₀ s = 1) ∧ tsupport ψ₀ ⊆ Set.Iio t_min := by
  obtain ⟨ψ₀, hsupp, -, hint⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (μ := volume) (n := ⊤)
      (U := Set.Iio t_min) isOpen_Iio ⟨t_min - 1, by simp⟩ (subset_univ _)
  exact ⟨ψ₀, hint, hsupp⟩

end Distribution

/-! ### 2. Test-Function Directional Antiderivative -/

section OrthoLineHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma orthoProjPerp_add_inner_smul {v : E} (x : E) :
    TauCeti.orthoProjPerp v x + ⟪x, v⟫_ℝ • v = x := by
  simp [TauCeti.orthoProjPerp_apply]

private lemma norm_orthoProjPerp_add_smul_sq {v : E} (hv : ‖v‖ = 1) (x : E) (s : ℝ) :
    ‖TauCeti.orthoProjPerp v x + s • v‖ ^ 2 = ‖TauCeti.orthoProjPerp v x‖ ^ 2 + s ^ 2 :=
  TauCeti.norm_add_smul_sq v hv ⟨TauCeti.orthoProjPerp v x,
    TauCeti.orthoProjPerp_mem_orthogonal hv x⟩ s

private lemma abs_le_norm_orthoProjPerp_add_smul {v : E} (hv : ‖v‖ = 1) (x : E) (s : ℝ) :
    |s| ≤ ‖TauCeti.orthoProjPerp v x + s • v‖ ∧
      ‖TauCeti.orthoProjPerp v x‖ ≤ ‖TauCeti.orthoProjPerp v x + s • v‖ := by
  have hsq := norm_orthoProjPerp_add_smul_sq hv x s
  have hnn : 0 ≤ ‖TauCeti.orthoProjPerp v x + s • v‖ := norm_nonneg _
  refine ⟨?_, ?_⟩
  · nlinarith [sq_abs s, sq_nonneg ‖TauCeti.orthoProjPerp v x‖, abs_nonneg s]
  · nlinarith [sq_nonneg s, norm_nonneg (TauCeti.orthoProjPerp v x)]

private lemma integrable_line_slice {F : Type*} [NormedAddCommGroup F] {v : E} (hv : ‖v‖ = 1)
    {φ : E → F} (hcont : Continuous φ) (hcpt : HasCompactSupport φ) (x : E) :
    Integrable (fun r : ℝ ↦ φ (TauCeti.orthoProjPerp v x + r • v)) (volume : Measure ℝ) := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  have hsupp : HasCompactSupport (fun r : ℝ ↦ φ (TauCeti.orthoProjPerp v x + r • v)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (max R 0)) fun r hr ↦ ?_
    apply image_eq_zero_of_notMem_tsupport (f := fun r : ℝ ↦ φ (TauCeti.orthoProjPerp v x + r • v))
    intro hmem
    have hmem' : TauCeti.orthoProjPerp v x + r • v ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ
        (continuous_const.add (continuous_id.smul continuous_const)) hmem
    have hnorm : ‖TauCeti.orthoProjPerp v x + r • v‖ ≤ R := by
      simpa [mem_closedBall_zero_iff] using hR hmem'
    have habs : |r| ≤ max R 0 :=
      ((abs_le_norm_orthoProjPerp_add_smul hv x r).1.trans hnorm).trans (le_max_left R 0)
    exact hr (by simpa [mem_closedBall_zero_iff] using habs)
  exact (hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    ).integrable_of_hasCompactSupport hsupp

private lemma integrable_dirAntideriv_integrand {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E} (hv : ‖v‖ = 1) (ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)) {φ : E → F}
    (hcont : Continuous φ) (hcpt : HasCompactSupport φ) (x : E) :
    Integrable (fun s : ℝ ↦
      φ (TauCeti.orthoProjPerp v x + s • v) -
        ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v)) (volume : Measure ℝ) :=
  (integrable_line_slice hv hcont hcpt x).sub
    ((ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport).smul_const _)

end OrthoLineHelpers

namespace TestFunction

section ParametricIntervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma contDiff_and_iteratedFDeriv_intervalIntegral_le
    {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) {a b : ℝ} (hab : a ≤ b)
    {B : ℕ → ℝ} (hB_nonneg : ∀ k, 0 ≤ B k)
    (hB : ∀ k x s, s ∈ Set.Icc a b → ‖iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x‖ ≤ B k) :
    ContDiff ℝ ∞ (fun x ↦ ∫ s in a..b, G (x, s)) ∧
      ∀ k x, ‖iteratedFDeriv ℝ k (fun x ↦ ∫ s in a..b, G (x, s)) x‖ ≤ (b - a) * B k := by
  have hjet (k : ℕ) (x : E) (s : ℝ) :
      iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x =
        (iteratedFDeriv ℝ k G (x, s)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ E ℝ) := by
    have hfn : (fun y : E ↦ G (y, s)) =
        (fun p : E × ℝ ↦ G (p + (0, s))) ∘ ContinuousLinearMap.inl ℝ E ℝ := by
      ext y; simp
    rw [hfn, (ContinuousLinearMap.inl ℝ E ℝ).iteratedFDeriv_comp_right
      (f := fun p : E × ℝ ↦ G (p + (0, s)))
      (hG.comp (contDiff_id.add contDiff_const)) x (mod_cast le_top),
      ContinuousLinearMap.inl_apply, iteratedFDeriv_comp_add_right]
    simp
  have hmeas (k : ℕ) (x : E) :
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x)
        (volume.restrict (Ι a b)) := by
    have hcont : Continuous (fun s ↦ iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x) := by
      simp_rw [hjet k x]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ E ℝ).continuous.comp
        ((hG.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id))
    exact hcont.aestronglyMeasurable
  have hu (N : ℕ) : ∀ᵐ s ∂volume.restrict (Ι a b), ContDiff ℝ N (fun y ↦ G (y, s)) :=
    ae_of_all _ fun s ↦ (hG.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hub (k : ℕ) : ∀ᵐ s ∂volume.restrict (Ι a b),
      ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x‖ ≤ B k := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun s hs x ↦ hB k x s ?_
    rw [uIoc_of_le hab] at hs
    exact Set.Ioc_subset_Icc_self hs
  refine ⟨contDiff_infty.2 fun N ↦ TauCeti.contDiff_intervalIntegral (hu N)
    (fun k _ x ↦ hmeas k x) (fun _ _ ↦ intervalIntegrable_const) (fun k _ ↦ hub k), fun k x ↦ ?_⟩
  rw [TauCeti.iteratedFDeriv_intervalIntegral (hu k) (fun j _ y ↦ hmeas j y)
    (fun _ _ ↦ intervalIntegrable_const) (fun j _ ↦ hub j) le_rfl]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := B k)
    (f := fun s ↦ iteratedFDeriv ℝ k (fun y ↦ G (y, s)) x) fun s hs ↦ by
      rw [uIoc_of_le hab] at hs
      exact hB k x s (Set.Ioc_subset_Icc_self hs)
  have hab0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have := hB_nonneg k
  rw [abs_of_nonneg hab0, mul_comm] at hint
  exact hint

end ParametricIntervalIntegral

section DirAntiderivCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def dirAntiderivFun (v : E) (ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)) (φ : E → F) (x : E) : F :=
  ∫ s in Set.Iic ⟪x, v⟫_ℝ,
    (φ (TauCeti.orthoProjPerp v x + s • v) -
      ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v))

private lemma dirAntiderivSupportedIn_aux {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (K₁ : Compacts E) :
    ∃ K₂ : Compacts E,
      (∀ φ : 𝓓_{K₁}(E, F), ContDiff ℝ ∞ (dirAntiderivFun v ψ₀ φ)) ∧
      (∀ φ : 𝓓_{K₁}(E, F), EqOn (dirAntiderivFun v ψ₀ φ) 0 (K₂ : Set E)ᶜ) ∧
      ∀ i : ℕ, ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓_{K₁}(E, F), ∀ x ∈ K₂,
        ‖iteratedFDeriv ℝ i (dirAntiderivFun v ψ₀ φ) x‖ ≤
          C * (s.sup fun j ↦ N[ℝ]_{K₁, ⊤, j}) φ := by
  obtain ⟨R₁, hR₁⟩ := K₁.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₀, hR₀⟩ := ψ₀.hasCompactSupport.isBounded.subset_closedBall 0
  let M : ℝ := max R₁ 0 + max R₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  let K₂ : Compacts E :=
    ⟨closedBall (0 : E) (max R₁ 0 + M), ProperSpace.isCompact_closedBall 0 _⟩
  have hφ_vanish (φ : 𝓓_{K₁}(E, F)) (x : E) (s : ℝ) (hs : M ≤ |s|) :
      φ (TauCeti.orthoProjPerp v x + s • v) = 0 :=
    φ.zero_on_compl fun hxK₁ ↦ by
      have hnorm : ‖TauCeti.orthoProjPerp v x + s • v‖ ≤ R₁ := by
        simpa [mem_closedBall_zero_iff] using hR₁ hxK₁
      have habs := (abs_le_norm_orthoProjPerp_add_smul hv x s).1.trans hnorm
      linarith [le_max_left R₁ 0, le_max_right R₀ 0]
  have hψ₀_vanish (s : ℝ) (hs : M ≤ |s|) : ψ₀ s = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs_mem ↦ by
      have hnorm : |s| ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hs_mem
      linarith [le_max_right R₁ 0, le_max_left R₀ 0]
  have hsupp_K₂ (φ : 𝓓_{K₁}(E, F)) : EqOn (dirAntiderivFun v ψ₀ φ) 0 (K₂ : Set E)ᶜ := by
    intro x hx
    change dirAntiderivFun v ψ₀ φ x = 0
    have hx_norm : max R₁ 0 + M < ‖x‖ := by
      change x ∉ closedBall (0 : E) (max R₁ 0 + M) at hx
      simpa [mem_closedBall_zero_iff, not_le] using hx
    have htri : ‖x‖ ≤ ‖TauCeti.orthoProjPerp v x‖ + |⟪x, v⟫_ℝ| := by
      calc ‖x‖ = ‖TauCeti.orthoProjPerp v x + ⟪x, v⟫_ℝ • v‖ := by rw [orthoProjPerp_add_inner_smul]
        _ ≤ ‖TauCeti.orthoProjPerp v x‖ + ‖⟪x, v⟫_ℝ • v‖ := norm_add_le _ _
        _ = ‖TauCeti.orthoProjPerp v x‖ + |⟪x, v⟫_ℝ| := by simp [norm_smul, hv]
    by_cases hu : max R₁ 0 < ‖TauCeti.orthoProjPerp v x‖
    · have hzero_all (s : ℝ) : φ (TauCeti.orthoProjPerp v x + s • v) = 0 :=
        φ.zero_on_compl fun hxK₁ ↦ by
          have hnorm : ‖TauCeti.orthoProjPerp v x + s • v‖ ≤ R₁ := by
            simpa [mem_closedBall_zero_iff] using hR₁ hxK₁
          have := (abs_le_norm_orthoProjPerp_add_smul hv x s).2.trans hnorm
          linarith [le_max_left R₁ 0]
      simp only [dirAntiderivFun, hzero_all, integral_zero, smul_zero, sub_self]
    · rcases lt_abs.mp (by linarith [not_lt.mp hu] : M < |⟪x, v⟫_ℝ|) with ht_pos | ht_neg
      · have hcompl (s : ℝ) (hs : s ∉ Set.Iic ⟪x, v⟫_ℝ) :
            φ (TauCeti.orthoProjPerp v x + s • v) -
              ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) = 0 := by
          have hs_gt : M ≤ |s| := (by linarith [not_le.mp hs] : M ≤ s).trans (le_abs_self s)
          simp only [hφ_vanish φ x s hs_gt, hψ₀_vanish s hs_gt, zero_smul, sub_zero]
        rw [dirAntiderivFun, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
          integral_sub (integrable_line_slice hv φ.continuous φ.hasCompactSupport x)
            ((ψ₀.continuous.integrable_of_hasCompactSupport
              (μ := volume) ψ₀.hasCompactSupport).smul_const _),
          integral_smul_const, hψ₀, one_smul, sub_self]
      · refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs_lt : M ≤ |s| := (by linarith [mem_Iic.mp hs] : M ≤ -s).trans (neg_le_abs s)
        simp only [hφ_vanish φ x s hs_lt, hψ₀_vanish s hs_lt, zero_smul, sub_zero]
  let P : E →L[ℝ] E := TauCeti.orthoProjPerpCLM v
  let xraySlice (φ : 𝓓_{K₁}(E, F)) (x : E) : F :=
    ∫ r in (-M)..M, φ (P x + r • v)
  have hxray_eq (φ : 𝓓_{K₁}(E, F)) (x : E) :
      (∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v)) = xraySlice φ x := by
    simp only [xraySlice, P, TauCeti.orthoProjPerpCLM_apply]
    rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    apply hφ_vanish φ x r
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hr
    rcases hr with hr | hr
    · exact (by linarith : M ≤ -r).trans (neg_le_abs r)
    · exact hr.le.trans (le_abs_self r)
  have hxray_reg (φ : 𝓓_{K₁}(E, F)) :
      ContDiff ℝ ∞ (xraySlice φ) ∧
        ∀ k x, ‖iteratedFDeriv ℝ k (xraySlice φ) x‖ ≤
          (2 * M * ‖P‖ ^ k) * N[ℝ]_{K₁, ⊤, k} φ := by
    have hG₁ : ContDiff ℝ ∞ (fun p : E × ℝ ↦ φ (P p.1 + p.2 • v)) :=
      φ.contDiff.comp ((P.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))
    obtain ⟨hcd, hbd⟩ := contDiff_and_iteratedFDeriv_intervalIntegral_le hG₁
      (by linarith : -M ≤ M) (B := fun k ↦ ‖P‖ ^ k * N[ℝ]_{K₁, ⊤, k} φ)
      (fun k ↦ mul_nonneg (by positivity) (apply_nonneg _ _)) fun k x r _ ↦ by
        have hcomp : (fun y : E ↦ φ (P y + r • v)) = (fun z : E ↦ φ (z + r • v)) ∘ P := rfl
        rw [hcomp]
        refine (P.norm_iteratedFDeriv_comp_right_le
          (φ.contDiff.comp (contDiff_id.add contDiff_const)) x (mod_cast le_top)).trans ?_
        dsimp only [Function.comp_def, id_eq]
        rw [iteratedFDeriv_comp_add_right, mul_comm]
        gcongr
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
    refine ⟨hcd, fun k x ↦ (hbd k x).trans_eq ?_⟩
    ring
  let K₀ : Compacts ℝ := ⟨tsupport ψ₀, ψ₀.hasCompactSupport⟩
  let ψ₀K : 𝓓_{K₀}(ℝ, ℝ) := ContDiffMapSupportedIn.of_support_subset ψ₀.contDiff subset_closure
  let L_v : E →L[ℝ] ℝ := innerSL ℝ v
  have hL_v (y : E) : L_v y = ⟪y, v⟫_ℝ := by simp [L_v, real_inner_comm]
  have hψ_bound (j : ℕ) (x : E) (τ : ℝ) :
      ‖iteratedFDeriv ℝ j (fun y : E ↦ ψ₀ (⟪y, v⟫_ℝ - τ)) x‖ ≤
        N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j := by
    have hfn : (fun y : E ↦ ψ₀ (⟪y, v⟫_ℝ - τ)) = (fun t : ℝ ↦ ψ₀K (t - τ)) ∘ L_v := by
      ext y; simp only [Function.comp_apply, hL_v]; rfl
    rw [hfn]
    refine (L_v.norm_iteratedFDeriv_comp_right_le
      (ψ₀K.contDiff.comp (contDiff_id.sub contDiff_const)) x (mod_cast le_top)).trans ?_
    dsimp only [Function.comp_def, id_eq]
    rw [iteratedFDeriv_comp_sub]
    gcongr
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
  let coeff (k : ℕ) : ℝ :=
    1 + ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j) * (2 * M * ‖P‖ ^ (k - j))
  have hcoeff_nonneg (k : ℕ) : 0 ≤ coeff k := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ ?_)
    have h1 : 0 ≤ N[ℝ]_{K₀, ⊤, j} ψ₀K := apply_nonneg _ _
    positivity
  let antiderivBall (R : ℝ) (φ : 𝓓_{K₁}(E, F)) (x : E) : F :=
    ∫ τ in (0 : ℝ)..(R + M), (φ (x - τ • v) - ψ₀ (⟪x, v⟫_ℝ - τ) • xraySlice φ x)
  have hball_eq {R : ℝ} (φ : 𝓓_{K₁}(E, F)) {x : E} (hx : x ∈ ball (0 : E) R) :
      dirAntiderivFun v ψ₀ φ x = antiderivBall R φ x := by
    have hxR : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hx
    have hRM : 0 ≤ R + M := by linarith [norm_nonneg x]
    let g (s : ℝ) : F := φ (TauCeti.orthoProjPerp v x + s • v) - ψ₀ s • xraySlice φ x
    have h1 : dirAntiderivFun v ψ₀ φ x = ∫ s : ℝ, (Set.Iic ⟪x, v⟫_ℝ).indicator g s := by
      rw [dirAntiderivFun, ← integral_indicator measurableSet_Iic]
      simp_rw [g, hxray_eq]
    rw [h1, ← integral_sub_left_eq_self (fun s ↦ (Set.Iic ⟪x, v⟫_ℝ).indicator g s) volume ⟪x, v⟫_ℝ]
    have hind : (fun τ : ℝ ↦ (Set.Iic ⟪x, v⟫_ℝ).indicator g (⟪x, v⟫_ℝ - τ)) =
        (Set.Ici (0 : ℝ)).indicator (fun τ ↦ g (⟪x, v⟫_ℝ - τ)) := by
      ext τ
      have hle : ⟪x, v⟫_ℝ - τ ≤ ⟪x, v⟫_ℝ ↔ 0 ≤ τ := by constructor <;> intro h <;> linarith
      by_cases hτ : 0 ≤ τ
      · simp [Set.indicator_of_mem, hτ, hle.mpr hτ]
      · simp [Set.indicator_of_notMem, hτ, mt hle.mp hτ]
    rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have hRewrite (τ : ℝ) :
        g (⟪x, v⟫_ℝ - τ) = φ (x - τ • v) - ψ₀ (⟪x, v⟫_ℝ - τ) • xraySlice φ x := by
      have hvec : TauCeti.orthoProjPerp v x + (⟪x, v⟫_ℝ - τ) • v = x - τ • v := by
        rw [TauCeti.orthoProjPerp_apply]; module
      dsimp only [g]; rw [hvec]
    simp_rw [hRewrite]
    symm
    dsimp only [antiderivBall]
    rw [intervalIntegral.integral_of_le hRM,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    by_cases hτ0 : 0 < τ
    · by_cases hτRM : τ ≤ R + M
      · simp [Set.indicator_of_mem, hτ0, hτRM]
      · have hgt : R + M < τ := not_le.mp hτRM
        have hin_le : |⟪x, v⟫_ℝ| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm x v
        have harg : M ≤ |⟪x, v⟫_ℝ - τ| :=
          (by linarith [le_abs_self ⟪x, v⟫_ℝ] : M ≤ -(⟪x, v⟫_ℝ - τ)).trans (neg_le_abs _)
        have hφ0 : φ (x - τ • v) = 0 := by
          rw [show x - τ • v = TauCeti.orthoProjPerp v x + (⟪x, v⟫_ℝ - τ) • v by
            rw [TauCeti.orthoProjPerp_apply]; module]
          exact hφ_vanish φ x (⟪x, v⟫_ℝ - τ) harg
        simp [hτ0, hτRM, hφ0, hψ₀_vanish (⟪x, v⟫_ℝ - τ) harg]
    · simp [hτ0]
  have hball_reg {R : ℝ} (hR : 0 < R) (φ : 𝓓_{K₁}(E, F)) :
      ContDiff ℝ ∞ (antiderivBall R φ) ∧
        ∀ k x, ‖iteratedFDeriv ℝ k (antiderivBall R φ) x‖ ≤
          ((R + M) * coeff k) * ((Finset.Iic k).sup fun j ↦ N[ℝ]_{K₁, ⊤, j}) φ := by
    have hG₂ : ContDiff ℝ ∞
        (fun p : E × ℝ ↦ φ (p.1 - p.2 • v) - ψ₀ (⟪p.1, v⟫_ℝ - p.2) • xraySlice φ p.1) := by
      have h1 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ φ (p.1 - p.2 • v)) :=
        φ.contDiff.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))
      have h2 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ ψ₀ (⟪p.1, v⟫_ℝ - p.2)) :=
        ψ₀.contDiff.comp (((contDiff_fst.inner ℝ contDiff_const)).sub contDiff_snd)
      exact h1.sub (h2.smul ((hxray_reg φ).1.comp contDiff_fst))
    let S (k : ℕ) : ℝ := ((Finset.Iic k).sup fun j ↦ N[ℝ]_{K₁, ⊤, j}) φ
    have hS_nn (k : ℕ) : 0 ≤ S k := apply_nonneg _ _
    obtain ⟨hcd, hbd⟩ := contDiff_and_iteratedFDeriv_intervalIntegral_le hG₂
      (by linarith : (0 : ℝ) ≤ R + M) (B := fun k ↦ coeff k * S k)
      (fun k ↦ mul_nonneg (hcoeff_nonneg k) (hS_nn k)) fun k x τ _ ↦ by
        have hcd_a : ContDiff ℝ ∞ (fun y : E ↦ φ (y - τ • v)) :=
          φ.contDiff.comp (contDiff_id.sub contDiff_const)
        have hcd_ψ : ContDiff ℝ ∞ (fun y : E ↦ ψ₀ (⟪y, v⟫_ℝ - τ)) :=
          ψ₀.contDiff.comp ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const)
        have hcd_b : ContDiff ℝ ∞ (fun y : E ↦ ψ₀ (⟪y, v⟫_ℝ - τ) • xraySlice φ y) :=
          hcd_ψ.smul (hxray_reg φ).1
        rw [show (fun y : E ↦ φ (y - τ • v) - ψ₀ (⟪y, v⟫_ℝ - τ) • xraySlice φ y) =
          (fun y ↦ φ (y - τ • v)) - (fun y ↦ ψ₀ (⟪y, v⟫_ℝ - τ) • xraySlice φ y) from rfl,
          iteratedFDeriv_sub_apply (hcd_a.contDiffAt.of_le (by simp))
            (hcd_b.contDiffAt.of_le (by simp))]
        refine (norm_sub_le _ _).trans ?_
        have ha_le : ‖iteratedFDeriv ℝ k (fun y : E ↦ φ (y - τ • v)) x‖ ≤ S k := by
          rw [iteratedFDeriv_comp_sub]
          exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
            (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr le_rfl))
        have hb_le : ‖iteratedFDeriv ℝ k (fun y : E ↦ ψ₀ (⟪y, v⟫_ℝ - τ) • xraySlice φ y) x‖ ≤
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j) *
                (2 * M * ‖P‖ ^ (k - j))) * S k := by
          rw [Finset.sum_mul]
          refine (norm_iteratedFDeriv_smul_le hcd_ψ (hxray_reg φ).1 x (mod_cast le_top)).trans
            (Finset.sum_le_sum fun j hj ↦ ?_)
          have hxr : ‖iteratedFDeriv ℝ (k - j) (xraySlice φ) x‖ ≤
              (2 * M * ‖P‖ ^ (k - j)) * S k := by
            refine ((hxray_reg φ).2 (k - j) x).trans ?_
            gcongr
            exact Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr (Nat.sub_le k j))
          calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun y ↦ ψ₀ (⟪y, v⟫_ℝ - τ)) x‖ *
                ‖iteratedFDeriv ℝ (k - j) (xraySlice φ) x‖
              ≤ (k.choose j : ℝ) * (N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j) *
                  ((2 * M * ‖P‖ ^ (k - j)) * S k) := by
                have h1 : 0 ≤ N[ℝ]_{K₀, ⊤, j} ψ₀K := apply_nonneg _ _
                gcongr
                exact hψ_bound j x τ
            _ = (k.choose j : ℝ) * (N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j) *
                  (2 * M * ‖P‖ ^ (k - j)) * S k := by ring
        calc ‖iteratedFDeriv ℝ k (fun y ↦ φ (y - τ • v)) x‖ +
              ‖iteratedFDeriv ℝ k (fun y ↦ ψ₀ (⟪y, v⟫_ℝ - τ) • xraySlice φ y) x‖
            ≤ S k + (∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * (N[ℝ]_{K₀, ⊤, j} ψ₀K * ‖L_v‖ ^ j) *
                  (2 * M * ‖P‖ ^ (k - j))) * S k := add_le_add ha_le hb_le
          _ = coeff k * S k := by simp only [coeff]; ring
    refine ⟨hcd, fun k x ↦ (hbd k x).trans_eq ?_⟩
    ring
  refine ⟨K₂, fun φ ↦ contDiff_iff_contDiffAt.mpr fun x₀ ↦ ?_, hsupp_K₂, fun i ↦ ?_⟩
  · have hR : 0 < ‖x₀‖ + 1 := by positivity
    have hev : dirAntiderivFun v ψ₀ φ =ᶠ[𝓝 x₀] antiderivBall (‖x₀‖ + 1) φ := by
      filter_upwards [isOpen_ball.mem_nhds (by simp : x₀ ∈ ball (0 : E) (‖x₀‖ + 1))] with x hx
      exact hball_eq φ hx
    exact ((hball_reg hR φ).1.contDiffAt).congr_of_eventuallyEq hev
  · let R : ℝ := max R₁ 0 + M + 1
    have hR : 0 < R := by positivity
    refine ⟨Finset.Iic i, (R + M) * coeff i, mul_nonneg (by positivity) (hcoeff_nonneg i),
      fun φ x hx ↦ ?_⟩
    have hx_ball : x ∈ ball (0 : E) R := by
      change x ∈ closedBall (0 : E) (max R₁ 0 + M) at hx
      have hx_le : ‖x‖ ≤ max R₁ 0 + M := by simpa [mem_closedBall_zero_iff] using hx
      simp only [mem_ball_zero_iff, R]; linarith
    have hev : dirAntiderivFun v ψ₀ φ =ᶠ[𝓝 x] antiderivBall R φ := by
      filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy using hball_eq φ hy
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (hball_reg hR φ).2 i x

private def dirAntiderivSupportedInCLM {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (K₁ : Compacts E) :
    𝓓_{K₁}(E, F) →L[ℝ] 𝓓_{(dirAntiderivSupportedIn_aux (F := F) hv hψ₀ K₁).choose}(E, F) :=
  let haux := (dirAntiderivSupportedIn_aux (F := F) hv hψ₀ K₁).choose_spec
  ContDiffMapSupportedIn.mkCLM ℝ (fun φ ↦ dirAntiderivFun v ψ₀ φ)
    (fun φ ψ x ↦ by
      dsimp only [dirAntiderivFun, Pi.add_apply]
      have hiφ := integrable_line_slice hv φ.continuous φ.hasCompactSupport x
      have hiψ := integrable_line_slice hv ψ.continuous ψ.hasCompactSupport x
      have hi₁ := integrable_dirAntideriv_integrand hv ψ₀ φ.continuous φ.hasCompactSupport x
      have hi₂ := integrable_dirAntideriv_integrand hv ψ₀ ψ.continuous ψ.hasCompactSupport x
      rw [← integral_add hi₁.integrableOn hi₂.integrableOn]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [add_apply]
      rw [integral_add hiφ hiψ, smul_add]
      abel)
    (fun c φ x ↦ by
      dsimp only [dirAntiderivFun, Pi.smul_apply]
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [smul_apply]
      rw [integral_smul, smul_sub, smul_comm c (ψ₀ s)])
    haux.1 haux.2.1 (fun i _ ↦ haux.2.2 i)

/-- **Test-function directional antiderivative** (`ℐ_v φ`, Definition 1.1) along a unit vector
`v : E` (`‖v‖ = 1`) with auxiliary unit-integral test function `ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)`
(`∫ s : ℝ, ψ₀ s = 1`), bundled as a continuous `ℝ`-linear endomorphism of `𝓓((⊤ : Opens E), F)`. -/
def dirAntiderivCLM {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) : 𝓓((⊤ : Opens E), F) →L[ℝ] 𝓓((⊤ : Opens E), F) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦
      let K₁ : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
      let φ_K₁ : 𝓓_{K₁}(E, F) := ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure
      ofSupportedIn (subset_univ _) (dirAntiderivSupportedInCLM hv hψ₀ K₁ φ_K₁))
    (fun K₁ _ ↦ ofSupportedInCLM ℝ (subset_univ _) ∘L dirAntiderivSupportedInCLM hv hψ₀ K₁)
    (fun _ _ _ ↦ by ext x; rfl)

/-- Pointwise evaluation of `TestFunction.dirAntiderivCLM`. -/
@[simp, grind =]
theorem dirAntiderivCLM_apply {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) (x : E) :
    dirAntiderivCLM hv hψ₀ φ x =
      ∫ s in Set.Iic ⟪x, v⟫_ℝ,
        (φ (TauCeti.orthoProjPerp v x + s • v) -
          ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v)) := by
  rfl

/-- Unconditional function-level defining equation for `TestFunction.dirAntiderivCLM`. -/
theorem coe_dirAntiderivCLM {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) :
    ⇑(dirAntiderivCLM hv hψ₀ φ) = fun x ↦
      ∫ s in Set.Iic ⟪x, v⟫_ℝ,
        (φ (TauCeti.orthoProjPerp v x + s • v) -
          ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v)) := by
  rfl

/-- Orthogonal slice evaluation of `TestFunction.dirAntiderivCLM` at `u + t • v` for `u ∈ (ℝ ∙ v)ᗮ`,
matching Definition 1.1 verbatim. -/
theorem dirAntiderivCLM_ortho_add_smul {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) {u : E} (hu : u ∈ (ℝ ∙ v)ᗮ) (t : ℝ) :
    dirAntiderivCLM hv hψ₀ φ (u + t • v) =
      ∫ s in Set.Iic t, (φ (u + s • v) - ψ₀ s • ∫ r : ℝ, φ (u + r • v)) := by
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
  have hproj : TauCeti.orthoProjPerp v (u + t • v) = u := by
    rw [TauCeti.orthoProjPerp_add_smul hv, TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero huv]
  have hinner : ⟪u + t • v, v⟫_ℝ = t := by
    rw [inner_add_left, inner_smul_left, huv, real_inner_self_eq_norm_sq, hv]
    simp
  rw [dirAntiderivCLM_apply, hproj, hinner]

/-- `TestFunction.dirAntiderivCLM` commutes with postcomposition by any continuous linear map. -/
theorem postcompCLM_dirAntiderivCLM {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F'] (L : F →L[ℝ] F') {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) :
    postcompCLM L (dirAntiderivCLM hv hψ₀ φ) = dirAntiderivCLM hv hψ₀ (postcompCLM L φ) := by
  ext x
  simp only [postcompCLM_apply, Function.comp_apply, dirAntiderivCLM_apply]
  rw [← L.integral_comp_comm
    (integrable_dirAntideriv_integrand hv ψ₀ φ.continuous φ.hasCompactSupport x).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [map_sub, map_smul,
    L.integral_comp_comm (integrable_line_slice hv φ.continuous φ.hasCompactSupport x)]

/-- Left-inverse identity on test functions: `dirAntiderivCLM hv hψ₀ (∂_{v} φ) = φ`. -/
@[simp]
theorem dirAntiderivCLM_lineDerivOp {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) :
    dirAntiderivCLM hv hψ₀ (∂_{v} φ) = φ := by
  ext x
  let u : E := TauCeti.orthoProjPerp v x
  let t : ℝ := ⟪x, v⟫_ℝ
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  let B : ℝ := max (max R 0) |t| + 1
  have hvan (s : ℝ) (hs : B ≤ |s|) : φ (u + s • v) = 0 ∧ (∂_{v} φ) (u + s • v) = 0 := by
    have hnot : u + s • v ∉ tsupport φ := fun hmem ↦ by
      have hnorm : ‖u + s • v‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
      have habs := (abs_le_norm_orthoProjPerp_add_smul hv x s).1.trans hnorm
      linarith [le_max_left R 0, le_max_left (max R 0) |t|]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_lineDerivOp_subset φ v h)⟩
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ (u + r • v)) ((∂_{v} φ) (u + s • v)) s := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact ((φ.contDiff.differentiable (by simp) (u + s • v)).hasFDerivAt).comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const v).const_add u)
  have hcont_d : Continuous (fun r : ℝ ↦ (∂_{v} φ) (u + r • v)) :=
    (∂_{v} φ).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hxray : (∫ r : ℝ, (∂_{v} φ) (u + r • v)) = 0 := by
    have hle : -B ≤ B := by linarith [show 0 ≤ B by positivity]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-B) B) fun r hr ↦ by
      apply (hvan r ?_).2
      rcases (not_and_or.mp (mem_Ioc.mp.mt hr)) with h1 | h2
      · exact (by linarith [not_lt.mp h1] : B ≤ -r).trans (neg_le_abs r)
      · exact (not_le.mp h2).le.trans (le_abs_self r)]
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        (hcont_d.intervalIntegrable _ _),
      (hvan B (le_abs_self B)).1, (hvan (-B) (by simp [abs_of_pos (by positivity : 0 < B)])).1,
      sub_self]
  rw [dirAntiderivCLM_apply]
  change ∫ s in Set.Iic t, ((∂_{v} φ) (u + s • v) - ψ₀ s • ∫ r : ℝ, (∂_{v} φ) (u + r • v)) = φ x
  simp only [hxray, smul_zero, sub_zero]
  have hBt : -B ≤ t := by linarith [neg_abs_le t, le_max_right (max R 0) |t|]
  have hsplit : (∫ s in Set.Iic t, (∂_{v} φ) (u + s • v)) =
      ∫ s in (-B)..t, (∂_{v} φ) (u + s • v) := by
    rw [intervalIntegral.integral_of_le hBt, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hst : s ≤ t
    · by_cases hsB : -B < s
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hsB, hst⟩)]
      · have habs : B ≤ |s| := (by linarith [not_lt.mp hsB] : B ≤ -s).trans (neg_le_abs s)
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst),
          Set.indicator_of_notMem (fun hm : s ∈ Set.Ioc (-B) t ↦ hsB hm.1), (hvan s habs).2]
    · rw [Set.indicator_of_notMem hst,
        Set.indicator_of_notMem (fun h : s ∈ Set.Ioc (-B) t ↦ hst h.2)]
  rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hcont_d.intervalIntegrable _ _),
    (hvan (-B) (by simp [abs_of_pos (by positivity : 0 < B)])).1, sub_zero]
  exact congrArg φ (orthoProjPerp_add_inner_smul x)

/-- Directional derivative of `TestFunction.dirAntiderivCLM` along `v`:
`(∂_{v} (dirAntiderivCLM hv hψ₀ φ)) x = φ x - ψ₀ ⟪x, v⟫_ℝ • ∫ r, φ (orthoProjPerp v x + r • v)`. -/
theorem lineDerivOp_dirAntiderivCLM_apply {v : E} (hv : ‖v‖ = 1) {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (φ : 𝓓((⊤ : Opens E), F)) (x : E) :
    ∂_{v} (dirAntiderivCLM hv hψ₀ φ) x =
      φ x - ψ₀ ⟪x, v⟫_ℝ • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) := by
  rw [lineDerivOp_apply, lineDeriv]
  let u : E := TauCeti.orthoProjPerp v x
  let t : ℝ := ⟪x, v⟫_ℝ
  let g (s : ℝ) : F := φ (u + s • v) - ψ₀ s • ∫ r : ℝ, φ (u + r • v)
  have hg_cont : Continuous g :=
    (φ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (ψ₀.continuous.smul continuous_const)
  obtain ⟨R₁, hR₁⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨R₀, hR₀⟩ := ψ₀.hasCompactSupport.isBounded.subset_closedBall 0
  let B : ℝ := max (max R₁ 0 + max R₀ 0) |t| + 2
  have hg_van (s : ℝ) (hs : s ≤ -B + 1) : g s = 0 := by
    have habs : max R₁ 0 + max R₀ 0 < |s| := by
      have : max R₁ 0 + max R₀ 0 < -s := by linarith [le_max_left (max R₁ 0 + max R₀ 0) |t|]
      exact this.trans_le (neg_le_abs s)
    have hφ0 : φ (u + s • v) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hnorm : ‖u + s • v‖ ≤ R₁ := by simpa [mem_closedBall_zero_iff] using hR₁ hmem
      have := (abs_le_norm_orthoProjPerp_add_smul hv x s).1.trans hnorm
      linarith [le_max_left R₁ 0, le_max_right R₀ 0]
    have hψ0 : ψ₀ s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hnorm : |s| ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hmem
      linarith [le_max_right R₁ 0, le_max_left R₀ 0]
    simp [g, hφ0, hψ0]
  have hev : (fun h : ℝ ↦ dirAntiderivCLM hv hψ₀ φ (x + h • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ ∫ s in (-B + 1)..(t + h), g s := by
    filter_upwards [ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    have hh_abs : |h| < 1 := by simpa [Real.dist_eq] using hh
    have hx_eq : x + h • v = u + (t + h) • v := by
      calc x + h • v = (u + t • v) + h • v := by rw [orthoProjPerp_add_inner_smul x]
        _ = u + (t + h) • v := by module
    rw [hx_eq, dirAntiderivCLM_ortho_add_smul hv hψ₀ φ
      (TauCeti.orthoProjPerp_mem_orthogonal hv x) (t + h)]
    have hle : -B + 1 ≤ t + h := by
      have : -|t| ≤ t := neg_abs_le t
      have : -1 < h := (abs_lt.mp hh_abs).1
      linarith [le_max_right (max R₁ 0 + max R₀ 0) |t|]
    rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hst : s ≤ t + h
    · by_cases hsB : -B + 1 < s
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hsB, hst⟩)]
      · have hnot_oc : s ∉ Set.Ioc (-B + 1) (t + h) := fun hm ↦ hsB hm.1
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst), Set.indicator_of_notMem hnot_oc]
        exact hg_van s (not_lt.mp hsB)
    · have : s ∉ Set.Ioc (-B + 1) (t + h) := fun hm ↦ hst hm.2
      rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem this]
  have hd_int : HasDerivAt (fun r : ℝ ↦ ∫ s in (-B + 1)..r, g s) (g t) (t + 0) := by
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hd_comp : HasDerivAt (fun h : ℝ ↦ ∫ s in (-B + 1)..(t + h), g s) (g t) 0 := by
    have hcomp := hd_int.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
    rwa [one_smul] at hcomp
  rw [(hd_comp.congr_of_eventuallyEq hev).deriv]
  simp only [g, u, t, orthoProjPerp_add_inner_smul x]

/-- Even when two unit-integral test functions `ψ₀, ψ₁` are both supported in `(-∞, t_min)`, the
test-function operators `dirAntiderivCLM hv hψ₀` and `dirAntiderivCLM hv hψ₁` need not agree on
all of `𝓓((⊤ : Opens E), ℝ)` (second claim of the cutoff-independence proposition, lines 48–49). -/
theorem exists_dirAntiderivCLM_ne {v : E} (hv : ‖v‖ = 1) (t_min : ℝ) :
    ∃ (ψ₀ ψ₁ : 𝓓((⊤ : Opens ℝ), ℝ)) (hψ₀ : ∫ s : ℝ, ψ₀ s = 1) (hψ₁ : ∫ s : ℝ, ψ₁ s = 1)
      (φ : 𝓓((⊤ : Opens E), ℝ)),
      tsupport ψ₀ ⊆ Set.Iio t_min ∧ tsupport ψ₁ ⊆ Set.Iio t_min ∧
        dirAntiderivCLM hv hψ₀ φ ≠ dirAntiderivCLM hv hψ₁ φ := by
  obtain ⟨ψ₀, hsupp₀, -, hψ₀⟩ := exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (μ := volume)
    (n := ⊤) (U := Set.Ioo (t_min - 3) (t_min - 2)) isOpen_Ioo
    ⟨t_min - 5 / 2, by constructor <;> linarith⟩ (subset_univ _)
  obtain ⟨ψ₁, hsupp₁, -, hψ₁⟩ := exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ)) (μ := volume)
    (n := ⊤) (U := Set.Ioo (t_min - 1) t_min) isOpen_Ioo
    ⟨t_min - 1 / 2, by constructor <;> linarith⟩ (subset_univ _)
  obtain ⟨f, _, hfc, hfd, hf01, hf0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : E)) Filter.univ_mem
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨f, hfd, hfc, subset_univ _⟩
  refine ⟨ψ₀, ψ₁, hψ₀, hψ₁, φ,
    hsupp₀.trans fun s hs ↦ Set.mem_Iio.mpr (by linarith [(Set.mem_Ioo.mp hs).2]),
    hsupp₁.trans fun s hs ↦ (Set.mem_Ioo.mp hs).2, fun heq ↦ ?_⟩
  let t : ℝ := t_min - 3 / 2
  have heval := congrArg (fun g : 𝓓((⊤ : Opens E), ℝ) ↦ g ((0 : E) + t • v)) heq
  rw [dirAntiderivCLM_ortho_add_smul hv hψ₀ φ (Submodule.zero_mem _) t,
    dirAntiderivCLM_ortho_add_smul hv hψ₁ φ (Submodule.zero_mem _) t] at heval
  have hint_φ : Integrable (fun r : ℝ ↦ φ (0 + r • v)) volume := by
    simpa using integrable_line_slice hv φ.continuous φ.hasCompactSupport 0
  have hsub (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      (∫ s in Set.Iic t, (φ (0 + s • v) - ψ s • ∫ r : ℝ, φ (0 + r • v))) =
        (∫ s in Set.Iic t, φ (0 + s • v)) -
          (∫ s in Set.Iic t, ψ s) * ∫ r : ℝ, φ (0 + r • v) := by
    rw [integral_sub hint_φ.integrableOn
      ((ψ.continuous.integrable_of_hasCompactSupport
        (μ := volume) ψ.hasCompactSupport).integrableOn.smul_const _),
      integral_smul_const, smul_eq_mul]
  have hI₀ : ∫ s in Set.Iic t, ψ₀ s = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs <|
        Set.mem_Iic.mpr (by dsimp [t]; linarith [(Set.mem_Ioo.mp (hsupp₀ hm)).2])), hψ₀]
  have hI₁ : ∫ s in Set.Iic t, ψ₁ s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      (by dsimp [t]; linarith [(Set.mem_Ioo.mp (hsupp₁ hm)).1] : t < s).not_ge (Set.mem_Iic.mp hs)
  rw [hsub ψ₀, hsub ψ₁, hI₀, hI₁, one_mul, zero_mul, sub_zero] at heval
  have hc_pos : 0 < ∫ r : ℝ, φ (0 + r • v) :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
      (φ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))) hint_φ
      (fun r ↦ (hf01 (mem_range_self (0 + r • v))).1) (by simp [φ, hf0])
  exact hc_pos.ne' (by linarith)

end DirAntiderivCLM

end TestFunction

/-! ### 3. Cutoff-Independence Proposition & Distributional Directional Antiderivative -/

namespace Distribution

section DirAntideriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutoff independence of the distributional directional antiderivative** (Proposition 1.2,
first claim): if `∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ`, then any two unit-integral test functions
`ψ₀, ψ₁` supported in `(-∞, t_min)` yield identical pairings `-w (dirAntiderivCLM hv · φ)`. -/
theorem dirAntideriv_pairing_eq_of_tsupport_subset_Iio {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} {t_min : ℝ} (ht : ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ)
    {ψ₀ ψ₁ : 𝓓((⊤ : Opens ℝ), ℝ)} (hψ₀ : ∫ s : ℝ, ψ₀ s = 1)
    (hsupp₀ : tsupport ψ₀ ⊆ Set.Iio t_min) (hψ₁ : ∫ s : ℝ, ψ₁ s = 1)
    (hsupp₁ : tsupport ψ₁ ⊆ Set.Iio t_min) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    -w (TestFunction.dirAntiderivCLM hv hψ₀ φ) = -w (TestFunction.dirAntiderivCLM hv hψ₁ φ) := by
  congr 1
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨t₁, ht₁, hIic⟩ := exists_lt_of_isCompact_subset_Iio
    (ψ₀.hasCompactSupport.union ψ₁.hasCompactSupport) (union_subset hsupp₀ hsupp₁)
  refine map_eq_zero_of_disjoint_dsupport w (disjoint_left.mpr fun x hxΔ hxw ↦ ?_)
  have hsub : tsupport (TestFunction.dirAntiderivCLM hv hψ₀ φ -
      TestFunction.dirAntiderivCLM hv hψ₁ φ : 𝓓((⊤ : Opens E), ℝ)) ⊆
        {y : E | ⟪y, v⟫_ℝ ≤ t₁} := by
    refine closure_minimal (fun y hy ↦ ?_)
      (isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const)
    by_contra hgt
    rw [mem_ofPred_eq, not_le] at hgt
    apply hy
    change TestFunction.dirAntiderivCLM hv hψ₀ φ y - TestFunction.dirAntiderivCLM hv hψ₁ φ y = 0
    rw [TestFunction.dirAntiderivCLM_apply, TestFunction.dirAntiderivCLM_apply]
    have hiφ := integrable_line_slice hv φ.continuous φ.hasCompactSupport y
    have hi₀ := ψ₀.continuous.integrable_of_hasCompactSupport (μ := volume) ψ₀.hasCompactSupport
    have hi₁ := ψ₁.continuous.integrable_of_hasCompactSupport (μ := volume) ψ₁.hasCompactSupport
    have hI₀ : ∫ s in Set.Iic ⟪y, v⟫_ℝ, ψ₀ s = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs ((hIic (Or.inl hm)).trans hgt.le)), hψ₀]
    have hI₁ : ∫ s in Set.Iic ⟪y, v⟫_ℝ, ψ₁ s = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs ((hIic (Or.inr hm)).trans hgt.le)), hψ₁]
    rw [integral_sub hiφ.integrableOn (hi₀.integrableOn.smul_const _),
      integral_sub hiφ.integrableOn (hi₁.integrableOn.smul_const _),
      integral_smul_const, integral_smul_const, hI₀, hI₁]; abel
  linarith [mem_ofPred_eq.mp (hsub hxΔ), ht x hxw]

/-- **Distributional directional antiderivative** `ℐ_v w` (`Distribution.dirAntideriv v w`,
Definition 1.1) along a unit vector `v : E` for a distribution `w : 𝓓'((⊤ : Opens E), ℂ)`
satisfying `HasDirSupportLowerBound v w`, returning `0` outside the valid domain
`‖v‖ = 1 ∧ HasDirSupportLowerBound v w`. -/
def dirAntideriv (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if h : ‖v‖ = 1 ∧ HasDirSupportLowerBound v w then
    -((TestFunction.dirAntiderivCLM (F := ℝ) h.1
      (exists_unitIntegral_testFunction_Iio h.2.choose).choose_spec.1
        ).precompCompactConvergenceCLM ℂ w)
  else 0

/-- Unconditional defining equation for `Distribution.dirAntideriv`. -/
theorem dirAntideriv_def (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntideriv v w = (by
      classical
      exact if h : ‖v‖ = 1 ∧ HasDirSupportLowerBound v w then
        -((TestFunction.dirAntiderivCLM (F := ℝ) h.1
          (exists_unitIntegral_testFunction_Iio h.2.choose).choose_spec.1
            ).precompCompactConvergenceCLM ℂ w)
      else 0) := by rfl

/-- Outside the domain `‖v‖ = 1 ∧ HasDirSupportLowerBound v w`, `dirAntideriv v w = 0`. -/
theorem dirAntideriv_of_not {v : E} {w : 𝓓'((⊤ : Opens E), ℂ)}
    (h : ¬(‖v‖ = 1 ∧ HasDirSupportLowerBound v w)) : dirAntideriv v w = 0 := by
  classical simp [dirAntideriv_def, h]

/-- Evaluation of `Distribution.dirAntideriv v w` using **any** unit-integral test function `ψ₀`
supported in `(-∞, t_min)` for **any** lower bound `t_min` of `⟪·, v⟫_ℝ` on `dsupport w`. -/
theorem dirAntideriv_apply_of_tsupport_subset_Iio {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} {t_min : ℝ} (ht : ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ)
    {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)} (hψ₀ : ∫ s : ℝ, ψ₀ s = 1)
    (hsupp : tsupport ψ₀ ⊆ Set.Iio t_min) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    dirAntideriv v w φ = -w (TestFunction.dirAntiderivCLM hv hψ₀ φ) := by
  classical
  have hcond : ‖v‖ = 1 ∧ HasDirSupportLowerBound v w := ⟨hv, ⟨t_min, ht⟩⟩
  rw [dirAntideriv_def, dite_eq_left_of_eq_true (eq_true hcond)]
  change -w (TestFunction.dirAntiderivCLM hcond.1
    (exists_unitIntegral_testFunction_Iio hcond.2.choose).choose_spec.1 φ) = _
  exact dirAntideriv_pairing_eq_of_tsupport_subset_Iio hv
    (fun x hx ↦ max_le (hcond.2.choose_spec x hx) (ht x hx))
    (exists_unitIntegral_testFunction_Iio hcond.2.choose).choose_spec.1
    ((exists_unitIntegral_testFunction_Iio hcond.2.choose).choose_spec.2.trans
      (Set.Iio_subset_Iio (le_max_left _ _)))
    hψ₀ (hsupp.trans (Set.Iio_subset_Iio (le_max_right _ _))) φ

/-- Evaluation of `(dirAntideriv v w).complexPairing` on complex test functions `φ : 𝓓(⊤, ℂ)`. -/
theorem complexPairing_dirAntideriv_of_tsupport_subset_Iio {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} {t_min : ℝ} (ht : ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ)
    {ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ)} (hψ₀ : ∫ s : ℝ, ψ₀ s = 1)
    (hsupp : tsupport ψ₀ ⊆ Set.Iio t_min) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    (dirAntideriv v w).complexPairing φ =
      -w.complexPairing (TestFunction.dirAntiderivCLM hv hψ₀ φ) := by
  rw [complexPairing_apply, complexPairing_apply,
    dirAntideriv_apply_of_tsupport_subset_Iio hv ht hψ₀ hsupp,
    dirAntideriv_apply_of_tsupport_subset_Iio hv ht hψ₀ hsupp,
    ← TestFunction.postcompCLM_dirAntiderivCLM reCLM hv hψ₀ φ,
    ← TestFunction.postcompCLM_dirAntiderivCLM imCLM hv hψ₀ φ]
  ring

@[simp]
theorem dirAntideriv_zero (v : E) : dirAntideriv v (0 : 𝓓'((⊤ : Opens E), ℂ)) = 0 := by
  by_cases hv : ‖v‖ = 1
  · obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio 0
    ext φ; rw [dirAntideriv_apply_of_tsupport_subset_Iio hv
      (fun x hx ↦ False.elim (notMem_dsupport_zero_top x hx)) hψ₀ hsupp]; simp
  · exact dirAntideriv_of_not fun h ↦ hv h.1

/-- Linearity of `Distribution.dirAntideriv v` under addition. -/
theorem dirAntideriv_add {v : E} (hv : ‖v‖ = 1) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasDirSupportLowerBound v w₁) (hw₂ : HasDirSupportLowerBound v w₂) :
    dirAntideriv v (w₁ + w₂) = dirAntideriv v w₁ + dirAntideriv v w₂ := by
  obtain ⟨t₁, ht₁⟩ := hw₁; obtain ⟨t₂, ht₂⟩ := hw₂
  have ht₁₂ : ∀ x ∈ dsupport (w₁ + w₂), min t₁ t₂ ≤ ⟪x, v⟫_ℝ := fun x hx ↦ by
    have hcoe : (⇑(w₁ + w₂) : 𝓓((⊤ : Opens E), ℝ) → ℂ) = ⇑w₁ + ⇑w₂ := rfl
    rcases dsupport_add_subset ⇑w₁ ⇑w₂ (hcoe ▸ hx) with hx₁ | hx₂
    · exact (min_le_left t₁ t₂).trans (ht₁ x hx₁)
    · exact (min_le_right t₁ t₂).trans (ht₂ x hx₂)
  obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio (min t₁ t₂)
  ext φ
  rw [add_apply, dirAntideriv_apply_of_tsupport_subset_Iio hv ht₁₂ hψ₀ hsupp,
    dirAntideriv_apply_of_tsupport_subset_Iio hv (fun x hx ↦ (min_le_left t₁ t₂).trans (ht₁ x hx))
      hψ₀ hsupp,
    dirAntideriv_apply_of_tsupport_subset_Iio hv (fun x hx ↦ (min_le_right t₁ t₂).trans (ht₂ x hx))
      hψ₀ hsupp, add_apply, neg_add]

@[simp]
theorem dirAntideriv_neg (v : E) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntideriv v (-w) = -dirAntideriv v w := by
  by_cases h : ‖v‖ = 1 ∧ HasDirSupportLowerBound v w
  · obtain ⟨t_min, ht⟩ := h.2
    have ht_neg : ∀ x ∈ dsupport (-w), t_min ≤ ⟪x, v⟫_ℝ := fun x hx ↦
      ht x (dsupport_subset_dsupport (fun _ _ hs φ hφ ↦ by simp [hs φ hφ]) hx)
    obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio t_min
    ext φ
    rw [neg_apply, dirAntideriv_apply_of_tsupport_subset_Iio h.1 ht_neg hψ₀ hsupp,
      dirAntideriv_apply_of_tsupport_subset_Iio h.1 ht hψ₀ hsupp, neg_apply]
  · rw [dirAntideriv_of_not h, dirAntideriv_of_not (by simpa using h), neg_zero]

/-- Linearity of `Distribution.dirAntideriv v` under subtraction. -/
theorem dirAntideriv_sub {v : E} (hv : ‖v‖ = 1) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasDirSupportLowerBound v w₁) (hw₂ : HasDirSupportLowerBound v w₂) :
    dirAntideriv v (w₁ - w₂) = dirAntideriv v w₁ - dirAntideriv v w₂ := by
  rw [sub_eq_add_neg, dirAntideriv_add hv hw₁ hw₂.neg, dirAntideriv_neg, sub_eq_add_neg]

@[simp]
theorem dirAntideriv_smul (v : E) (c : ℂ) (w : 𝓓'((⊤ : Opens E), ℂ)) :
    dirAntideriv v (c • w) = c • dirAntideriv v w := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (0 : ℂ) • w = 0 := by ext φ; simp
    rw [h0, dirAntideriv_zero]
    ext φ; simp
  · have hds : dsupport (c • w) = dsupport w := by
      refine subset_antisymm
        (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ by simp [hs φ hφ])
        (dsupport_subset_dsupport fun _ _ hs φ hφ ↦ ?_)
      have h0 : (c • w) φ = 0 := hs φ hφ
      exact (mul_eq_zero.mp (by simpa [smul_apply] using h0)).resolve_left hc
    by_cases h : ‖v‖ = 1 ∧ HasDirSupportLowerBound v w
    · obtain ⟨t_min, ht⟩ := h.2
      obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio t_min
      ext φ
      change dirAntideriv v (c • w) φ = c * dirAntideriv v w φ
      rw [dirAntideriv_apply_of_tsupport_subset_Iio h.1 (fun x hx ↦ ht x (hds ▸ hx)) hψ₀ hsupp,
        dirAntideriv_apply_of_tsupport_subset_Iio h.1 ht hψ₀ hsupp]
      change -(c * w _) = c * -w _
      ring
    · have h' : ¬(‖v‖ = 1 ∧ HasDirSupportLowerBound v (c • w)) := fun hcw ↦
        h ⟨hcw.1, hcw.2.of_dsupport_subset hds.symm.subset⟩
      rw [dirAntideriv_of_not h', dirAntideriv_of_not h]
      ext φ; simp

/-- If `∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ` and `‖v‖ = 1`, then
`dsupport (dirAntideriv v w) ⊆ {x : E | t_min ≤ ⟪x, v⟫_ℝ}`. -/
theorem dsupport_dirAntideriv_subset_Ici {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    {t_min : ℝ} (ht : ∀ x ∈ dsupport w, t_min ≤ ⟪x, v⟫_ℝ) :
    dsupport (dirAntideriv v w) ⊆ {x : E | t_min ≤ ⟪x, v⟫_ℝ} := by
  have hvan : IsVanishingOn (dirAntideriv v w) {x : E | ⟪x, v⟫_ℝ < t_min} := by
    intro φ hφ
    have hK : IsCompact ((fun x : E ↦ ⟪x, v⟫_ℝ) '' tsupport φ) :=
      φ.hasCompactSupport.image (continuous_id.inner (𝕜 := ℝ) continuous_const)
    obtain ⟨t₁, ht₁, hIic⟩ :=
      exists_lt_of_isCompact_subset_Iio hK (by rintro _ ⟨x, hx, rfl⟩; exact hφ hx)
    obtain ⟨ψ₀, hψ₀, hsupp₀⟩ := exists_unitIntegral_testFunction_Iio t₁
    rw [dirAntideriv_apply_of_tsupport_subset_Iio hv ht hψ₀
      (hsupp₀.trans (Set.Iio_subset_Iio ht₁.le)), neg_eq_zero]
    refine map_eq_zero_of_disjoint_dsupport w (disjoint_left.mpr fun x hxΨ hxw ↦ ?_)
    have hΨ_sub : tsupport (TestFunction.dirAntiderivCLM hv hψ₀ φ) ⊆ {y : E | ⟪y, v⟫_ℝ ≤ t₁} := by
      refine closure_minimal (fun y hy ↦ ?_)
        (isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const)
      by_contra hgt
      rw [mem_ofPred_eq, not_le] at hgt
      apply hy; rw [TestFunction.dirAntiderivCLM_apply]
      have hcompl (s : ℝ) (hs : s ∉ Set.Iic ⟪y, v⟫_ℝ) :
          φ (TauCeti.orthoProjPerp v y + s • v) -
            ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v y + r • v) = 0 := by
        have hs_gt : t₁ < s := hgt.trans (not_le.mp hs)
        have hφ0 : φ (TauCeti.orthoProjPerp v y + s • v) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hs_gt.not_ge <| by
            have hin : ⟪TauCeti.orthoProjPerp v y + s • v, v⟫_ℝ = s := by
              rw [inner_add_left, inner_smul_left, TauCeti.inner_orthoProjPerp_self hv,
                real_inner_self_eq_norm_sq, hv]
              simp
            exact hin ▸ hIic ⟨_, hm, rfl⟩
        have hψ0 : ψ₀ s = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp₀ hm).not_ge hs_gt.le
        simp only [hφ0, hψ0, zero_smul, sub_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        integral_sub (integrable_line_slice hv φ.continuous φ.hasCompactSupport y)
          ((ψ₀.continuous.integrable_of_hasCompactSupport
            (μ := volume) ψ₀.hasCompactSupport).smul_const _),
        integral_smul_const, hψ₀, one_smul, sub_self]
    linarith [mem_ofPred_eq.mp (hΨ_sub hxΨ), ht x hxw]
  intro x hx; rw [mem_ofPred_eq]; by_contra hlt
  exact (hvan.disjoint_dsupport
    (isOpen_lt (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const)
    ).le_bot ⟨mem_ofPred_eq.mpr (not_le.mp hlt), hx⟩

/-- `Distribution.dirAntideriv v` preserves `HasDirSupportLowerBound v`. -/
theorem hasDirSupportLowerBound_dirAntideriv {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    HasDirSupportLowerBound v (dirAntideriv v w) :=
  let ⟨t_min, ht⟩ := hw
  ⟨t_min, fun _ hx ↦ dsupport_dirAntideriv_subset_Ici hv ht hx⟩

end DirAntideriv

/-! ### 4. `L¹` Directional Antiderivative (Proposition 1.3) -/

section L1SliceEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal slice evaluation of `x ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (orthoProjPerp v x + t • v)`
at `u + s • v` for `u ∈ (ℝ ∙ v)ᗮ`. -/
theorem integral_Iic_orthoProjPerp_ortho_add_smul {v : E} (hv : ‖v‖ = 1) (f : E → ℂ)
    {u : E} (hu : u ∈ (ℝ ∙ v)ᗮ) (s : ℝ) :
    (fun x : E ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v)) (u + s • v) =
      ∫ t in Set.Iic s, f (u + t • v) := by
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
  dsimp only
  rw [TauCeti.orthoProjPerp_add_smul hv, TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero huv,
    inner_add_left, inner_smul_left, huv, real_inner_self_eq_norm_sq, hv]
  simp

end L1SliceEval

section L1DirAntideriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `f ∈ L¹(E)` and `‖v‖ = 1`, the slice primitive
`x ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (orthoProjPerp v x + t • v)` is locally integrable on `E`. -/
theorem locallyIntegrable_integral_Iic_orthoProjPerp {v : E} (hv : ‖v‖ = 1) {f : E → ℂ}
    (hf : Integrable f volume) :
    LocallyIntegrable
      (fun x : E ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v)) volume := by
  let e := TauCeti.orthogonalLineEquiv v hv
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hsymm : MeasurePreserving e.symm volume (volume.prod volume) :=
    hmp.symm e.toHomeomorph.toMeasurableEquiv
  have hfe : Integrable (f ∘ e) (volume.prod volume) := hmp.integrable_comp_of_integrable hf
  let F (x : E) : ℂ := ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v)
  have hFe (p : (ℝ ∙ v)ᗮ × ℝ) : F (e p) = ∫ t in Set.Iic p.2, f (e (p.1, t)) := by
    rcases p with ⟨y, s⟩
    simpa [F, e, TauCeti.orthogonalLineEquiv_apply] using
      integral_Iic_orthoProjPerp_ortho_add_smul hv f y.property s
  have hFe_meas : AEStronglyMeasurable (F ∘ e) (volume.prod volume) := by
    let eqv : ((ℝ ∙ v)ᗮ × ℝ) × ℝ ≃ᵐ ((ℝ ∙ v)ᗮ × ℝ) × ℝ :=
      MeasurableEquiv.prodAssoc.trans
        (((MeasurableEquiv.refl (ℝ ∙ v)ᗮ).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm)
    have hmp_eqv : MeasurePreserving eqv
        ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
      (measurePreserving_prodAssoc volume volume volume).trans <|
        ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).trans
          ((measurePreserving_prodAssoc volume volume volume).symm MeasurableEquiv.prodAssoc)
    have hqmp : QuasiMeasurePreserving (fun q : ((ℝ ∙ v)ᗮ × ℝ) × ℝ ↦ (q.1.1, q.2))
        ((volume.prod volume).prod volume) (volume.prod volume) :=
      Measure.quasiMeasurePreserving_fst.comp hmp_eqv.quasiMeasurePreserving
    have hmeas3 : AEStronglyMeasurable
        (fun q : ((ℝ ∙ v)ᗮ × ℝ) × ℝ ↦ ({q | q.2 ≤ q.1.2}).indicator (fun q ↦ f (e (q.1.1, q.2))) q)
        ((volume.prod volume).prod volume) :=
      (hfe.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).indicator
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    refine hmeas3.integral_prod_right'.congr (ae_of_all _ fun p ↦ ?_)
    rw [Function.comp_apply, hFe p, ← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by by_cases ht : t ≤ p.2 <;> simp [ht])
  have hF_meas : AEStronglyMeasurable F volume := by
    simpa [Function.comp_def] using
      hFe_meas.comp_quasiMeasurePreserving hsymm.quasiMeasurePreserving
  have hae_slice : ∀ᵐ x : E ∂volume,
      Integrable (fun t : ℝ ↦ f (TauCeti.orthoProjPerp v x + t • v)) volume := by
    have hae_p := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (ℝ ∙ v)ᗮ))
      (ν := (volume : Measure ℝ)).ae hfe.prod_right_ae
    filter_upwards [hsymm.quasiMeasurePreserving.ae hae_p] with x hx
    have hfst : ((e.symm x).1 : E) = TauCeti.orthoProjPerp v x := by
      rw [show e.symm x = (TauCeti.orthogonalLineEquiv v hv).symm x from rfl,
        TauCeti.orthogonalLineEquiv_symm_fst, TauCeti.orthoProjPerp_apply, real_inner_comm]
    simpa [e, TauCeti.orthogonalLineEquiv_apply, hfst] using hx
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hxray_int := TauCeti.integrable_xrayTransform_restrict_orthogonal hf.norm hv
  have hIcc_int : Integrable ((Set.Icc (-R') R').indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hdom := hsymm.integrable_comp_of_integrable (hxray_int.mul_prod hIcc_int)
  rw [show IntegrableOn F K volume ↔ Integrable (K.indicator F) volume from
    (integrable_indicator_iff hK.measurableSet).symm]
  refine hdom.mono' (hF_meas.indicator hK.measurableSet) ?_
  filter_upwards [hae_slice] with x hx_int
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    have hx_norm : ‖x‖ ≤ R' :=
      (by simpa [mem_closedBall_zero_iff] using hR hxK : ‖x‖ ≤ R).trans (le_max_left R 0)
    have hsnd : (e.symm x).2 = ⟪x, v⟫_ℝ := by
      rw [show e.symm x = (TauCeti.orthogonalLineEquiv v hv).symm x from rfl,
        TauCeti.orthogonalLineEquiv_symm_snd, real_inner_comm]
    have hfst : ((e.symm x).1 : E) = TauCeti.orthoProjPerp v x := by
      rw [show e.symm x = (TauCeti.orthogonalLineEquiv v hv).symm x from rfl,
        TauCeti.orthogonalLineEquiv_symm_fst, TauCeti.orthoProjPerp_apply, real_inner_comm]
    have hin_Icc : (e.symm x).2 ∈ Set.Icc (-R') R' := by
      rw [hsnd, Set.mem_Icc, ← abs_le]
      have hin : |⟪x, v⟫_ℝ| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm x v
      exact hin.trans hx_norm
    dsimp only [Function.comp_def]
    rw [Set.indicator_of_mem hin_Icc, mul_one, hfst, TauCeti.xrayTransform_apply,
      TauCeti.orthoProjPerp_orthoProjPerp hv]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hx_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  · dsimp only [Function.comp_def]; simp only [Set.indicator_of_notMem hxK, norm_zero]
    rw [TauCeti.xrayTransform_apply]
    exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **`L¹` directional antiderivative formula** (Proposition 1.3): if `f ∈ L¹(E)` satisfies
`HasDirSupportLowerBound v (ofFun ⊤ f volume ⊤)` with `‖v‖ = 1`, then
`dirAntideriv v (ofFun ⊤ f volume ⊤)` equals `ofFun ⊤ (x ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (...))`. -/
theorem dirAntideriv_ofFun {v : E} (hv : ‖v‖ = 1) {f : E → ℂ} (hf : Integrable f volume)
    (hsupp : HasDirSupportLowerBound v (ofFun (⊤ : Opens E) f volume ⊤)) :
    dirAntideriv v (ofFun (⊤ : Opens E) f volume ⊤) =
      ofFun (⊤ : Opens E)
        (fun x : E ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v))
        volume ⊤ := by
  obtain ⟨t_min, ht_min⟩ := hsupp
  obtain ⟨ψ₀, hψ₀, hψ₀_supp⟩ := exists_unitIntegral_testFunction_Iio t_min
  let F (x : E) : ℂ := ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v)
  have hF_loc : LocallyIntegrableOn F (⊤ : Opens E) volume :=
    (locallyIntegrable_integral_Iic_orthoProjPerp hv hf).locallyIntegrableOn _
  have hf_loc : LocallyIntegrableOn f (⊤ : Opens E) volume :=
    hf.locallyIntegrable.locallyIntegrableOn _
  -- `f = 0` almost everywhere on the open half-space `{x | ⟪x, v⟫_ℝ < t_min}`
  let V : Set E := {x : E | ⟪x, v⟫_ℝ < t_min}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const
  have hf_ae_zero : ∀ᵐ x : E ∂volume, x ∈ V → f x = 0 := by
    refine hV_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn V) fun g hg_diff hg_cpt hg_supp ↦ ?_
    let φV : 𝓓((⊤ : Opens E), ℝ) := ⟨g, hg_diff, hg_cpt, subset_univ _⟩
    have h0 : ofFun (⊤ : Opens E) f volume ⊤ φV = 0 :=
      map_eq_zero_of_disjoint_dsupport _ (disjoint_left.mpr fun x hxφ hxf ↦
        (mem_ofPred_eq.mp (hg_supp hxφ)).not_ge (ht_min x hxf))
    rwa [ofFun_apply hf_loc] at h0
  let e := TauCeti.orthogonalLineEquiv v hv
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hfe : Integrable (f ∘ e) (volume.prod volume) := hmp.integrable_comp_of_integrable hf
  have hae_prod_zero : ∀ᵐ p : (ℝ ∙ v)ᗮ × ℝ ∂(volume.prod volume), p.2 < t_min → f (e p) = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hf_ae_zero] with ⟨y, t⟩ hp hlt
    have hy : ⟪(y : E), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    exact hp (by simpa [V, e, TauCeti.orthogonalLineEquiv_apply, inner_add_left, inner_smul_left,
      hy, real_inner_self_eq_norm_sq, hv] using hlt)
  ext φ
  rw [dirAntideriv_apply_of_tsupport_subset_Iio hv ht_min hψ₀ hψ₀_supp,
    ofFun_apply hf_loc, ofFun_apply hF_loc]
  let Φ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.dirAntiderivCLM hv hψ₀ φ
  have hint_lhs : Integrable (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ Φ (e p) • f (e p)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable (g := fun x ↦ Φ x • f x) (Φ.integrable_smul hf_loc)
  have hint_rhs : Integrable (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ φ (e p) • F (e p)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable (g := fun x ↦ φ x • F x) (φ.integrable_smul hF_loc)
  rw [← hmp.integral_comp he_emb (fun x ↦ Φ x • f x),
    ← hmp.integral_comp he_emb (fun x ↦ φ x • F x),
    integral_prod _ hint_lhs, integral_prod _ hint_rhs, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hfe.prod_right_ae, Measure.ae_ae_of_ae_prod hae_prod_zero] with y hy_int hy_zero
  -- Slice identity along the line `t ↦ (y : E) + t • v` via 2D Fubini on `ℝ × ℝ`
  let g_y (t : ℝ) : ℂ := f (e (y, t))
  let h_y (s : ℝ) : ℝ :=
    φ ((y : E) + s • v) - ψ₀ s * ∫ r : ℝ, φ ((y : E) + r • v)
  have hi1 : Integrable (fun s : ℝ ↦ φ ((y : E) + s • v)) volume := by
    have hproj : TauCeti.orthoProjPerp v (y : E) = (y : E) :=
      TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property)
    have hslice := integrable_line_slice hv φ.continuous φ.hasCompactSupport (y : E)
    rwa [hproj] at hslice
  have hh_int : Integrable h_y volume :=
    hi1.sub ((ψ₀.continuous.integrable_of_hasCompactSupport
      (μ := volume) ψ₀.hasCompactSupport).mul_const _)
  have hh_zero : ∫ s : ℝ, h_y s = 0 := by
    simp only [h_y]
    rw [integral_sub hi1
      ((ψ₀.continuous.integrable_of_hasCompactSupport
        (μ := volume) ψ₀.hasCompactSupport).mul_const _),
      integral_mul_const, hψ₀, one_mul, sub_self]
  have hΦ_tail (t : ℝ) : -Φ (e (y, t)) = ∫ s in Set.Ioi t, h_y s := by
    have hΦ_val : Φ (e (y, t)) = ∫ s in Set.Iic t, h_y s := by
      simpa [Φ, e, TauCeti.orthogonalLineEquiv_apply, h_y, smul_eq_mul] using
        TestFunction.dirAntiderivCLM_ortho_add_smul hv hψ₀ φ y.property t
    have hadd := integral_add_compl (s := Set.Iic t) measurableSet_Iic hh_int
    rw [compl_Iic, hh_zero] at hadd
    linarith [hΦ_val]
  have hprod_int : Integrable
      (fun q : ℝ × ℝ ↦ ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ h_y q.2 • g_y q.1) q)
      (volume.prod volume) :=
    (hh_int.smul_prod hy_int).swap.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc -(∫ t : ℝ, Φ (e (y, t)) • f (e (y, t)))
      = ∫ t : ℝ, (-Φ (e (y, t))) • g_y t := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [g_y])
    _ = ∫ t : ℝ,
          (∫ s : ℝ, ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ h_y q.2 • g_y q.1) (t, s)) := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
        rw [hΦ_tail t, ← integral_smul_const, ← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by by_cases hts : t < s <;> simp [hts])
    _ = ∫ s : ℝ,
          (∫ t : ℝ, ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ h_y q.2 • g_y q.1) (t, s)) := by
        rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    _ = ∫ s : ℝ, h_y s • (∫ t in Set.Iic s, g_y t) := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
        rw [integral_Iic_eq_integral_Iio, ← integral_smul, ← integral_indicator measurableSet_Iio]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by by_cases hts : t < s <;> simp [hts])
    _ = ∫ s : ℝ, φ (e (y, s)) • F (e (y, s)) := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
        have hF_es : F (e (y, s)) = ∫ t in Set.Iic s, g_y t := by
          simpa [F, e, TauCeti.orthogonalLineEquiv_apply, g_y] using
            integral_Iic_orthoProjPerp_ortho_add_smul hv f y.property s
        rw [hF_es]
        have hkill : (ψ₀ s * ∫ r : ℝ, φ ((y : E) + r • v)) • (∫ t in Set.Iic s, g_y t) = 0 := by
          by_cases hs : s < t_min
          · have hg0 : ∫ t in Set.Iic s, g_y t = 0 := by
              rw [← integral_indicator measurableSet_Iic]
              refine integral_eq_zero_of_ae ?_
              filter_upwards [hy_zero] with t ht
              by_cases hts : t ≤ s <;> simp [hts, g_y, fun h : t ≤ s ↦ ht (h.trans_lt hs)]
            simp [hg0]
          · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hψ₀_supp hm)]
        simp only [h_y, sub_smul, hkill, sub_zero, e, TauCeti.orthogonalLineEquiv_apply]

/-- Pointwise-support formulation of Proposition 1.3: if `f ∈ L¹(E)` satisfies
`∃ t_min : ℝ, ∀ x ∈ Function.support f, t_min ≤ ⟪x, v⟫_ℝ` with `‖v‖ = 1`, then
`dirAntideriv v (ofFun ⊤ f volume ⊤)` is represented by the slice integral
`x ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (orthoProjPerp v x + t • v)`. -/
theorem dirAntideriv_ofFun_of_support {v : E} (hv : ‖v‖ = 1) {f : E → ℂ}
    (hf : Integrable f volume) (hsupp : ∃ t_min : ℝ, ∀ x ∈ Function.support f, t_min ≤ ⟪x, v⟫_ℝ) :
    dirAntideriv v (ofFun (⊤ : Opens E) f volume ⊤) =
      ofFun (⊤ : Opens E)
        (fun x : E ↦ ∫ t in Set.Iic ⟪x, v⟫_ℝ, f (TauCeti.orthoProjPerp v x + t • v))
        volume ⊤ := by
  refine dirAntideriv_ofFun hv hf ?_
  obtain ⟨t_min, ht⟩ := hsupp; refine ⟨t_min, fun x hx ↦ ?_⟩; by_contra hlt
  have hvan : IsVanishingOn (ofFun (⊤ : Opens E) f volume ⊤) {y : E | ⟪y, v⟫_ℝ < t_min} := by
    intro φ hφ; rw [ofFun_apply (hf.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : f y = 0
    · simp [hy]
    · simp [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ (mem_ofPred_eq.mp (hφ hm)).not_ge (ht y (Function.mem_support.mpr hy)))]
  exact (hvan.disjoint_dsupport (isOpen_lt (continuous_id.inner (𝕜 := ℝ) continuous_const)
    continuous_const)).le_bot ⟨mem_ofPred_eq.mpr (not_le.mp hlt), hx⟩

end L1DirAntideriv

/-! ### 5. Fundamental Theorem of Calculus (Proposition 1.4) -/

section FTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Distributional Fundamental Theorem of Calculus, right inverse** (Proposition 1.4, part 1):
`∂_{v} (dirAntideriv v w) = w` for `‖v‖ = 1` and `HasDirSupportLowerBound v w`. -/
@[simp]
theorem lineDerivOp_dirAntideriv {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) : ∂_{v} (dirAntideriv v w) = w := by
  obtain ⟨t_min, ht⟩ := hw; obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio t_min
  ext φ; rw [lineDerivOp_apply_apply, map_neg,
    dirAntideriv_apply_of_tsupport_subset_Iio hv ht hψ₀ hsupp, neg_neg,
    TestFunction.dirAntiderivCLM_lineDerivOp]

/-- Specialization of `lineDerivOp_dirAntideriv` to compactly supported distributions. -/
theorem lineDerivOp_dirAntideriv_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    ∂_{v} (dirAntideriv v w) = w :=
  lineDerivOp_dirAntideriv hv (hasDirSupportLowerBound_of_isCompact hw v)

/-- **Distributional Fundamental Theorem of Calculus, left inverse** (Proposition 1.4, part 2):
`dirAntideriv v (∂_{v} w) = w` for `‖v‖ = 1` and `HasDirSupportLowerBound v w`. -/
@[simp]
theorem dirAntideriv_lineDerivOp {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) : dirAntideriv v (∂_{v} w) = w := by
  obtain ⟨t_min, ht⟩ := hw; obtain ⟨ψ₀, hψ₀, hsupp⟩ := exists_unitIntegral_testFunction_Iio t_min
  obtain ⟨t₁, ht₁, hIic⟩ := exists_lt_of_isCompact_subset_Iio ψ₀.hasCompactSupport hsupp
  have ht_deriv : ∀ x ∈ dsupport (∂_{v} w : 𝓓'((⊤ : Opens E), ℂ)), t_min ≤ ⟪x, v⟫_ℝ :=
    fun x hx ↦ ht x (dsupport_lineDerivOp_subset v hx)
  ext φ; rw [dirAntideriv_apply_of_tsupport_subset_Iio hv ht_deriv hψ₀ hsupp,
    lineDerivOp_apply_apply, map_neg, neg_neg, ← sub_eq_zero, ← map_sub]
  refine map_eq_zero_of_disjoint_dsupport w (disjoint_left.mpr fun x hxρ hxw ↦ ?_)
  have hsub : tsupport (∂_{v} (TestFunction.dirAntiderivCLM hv hψ₀ φ) - φ :
      𝓓((⊤ : Opens E), ℝ)) ⊆ {y : E | ⟪y, v⟫_ℝ ≤ t₁} := by
    refine closure_minimal (fun y hy ↦ ?_)
      (isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const)
    by_contra hgt; rw [mem_ofPred_eq, not_le] at hgt
    apply hy; change ∂_{v} (TestFunction.dirAntiderivCLM hv hψ₀ φ) y - φ y = 0
    rw [TestFunction.lineDerivOp_dirAntiderivCLM_apply]
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hgt.not_ge (hIic hm)]
  linarith [mem_ofPred_eq.mp (hsub hxρ), ht x hxw]

/-- Specialization of `dirAntideriv_lineDerivOp` to compactly supported distributions. -/
theorem dirAntideriv_lineDerivOp_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    dirAntideriv v (∂_{v} w) = w :=
  dirAntideriv_lineDerivOp hv (hasDirSupportLowerBound_of_isCompact hw v)

end FTC

/-! ### 6. Locality on `(-v)`-Invariant Open Sets (Proposition 1.5) -/

section Locality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Locality on `(-v)`-invariant open sets**: if `U : Opens E` satisfies
`∀ x ∈ U, ∀ t ≥ 0, x - t • v ∈ U` and `w` vanishes on `U`, then `dirAntideriv v w` vanishes
on `U`. -/
theorem isVanishingOn_dirAntideriv_of_isVanishingOn {U : Opens E} {v : E} (hv : ‖v‖ = 1)
    (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) (hvan : IsVanishingOn w U) :
    IsVanishingOn (dirAntideriv v w) U := by
  obtain ⟨t_min, ht⟩ := hw; obtain ⟨ψ₀, hψ₀, hsupp₀⟩ := exists_unitIntegral_testFunction_Iio t_min
  obtain ⟨t₁, ht₁, hIic₀⟩ := exists_lt_of_isCompact_subset_Iio ψ₀.hasCompactSupport hsupp₀
  intro φ hφU; rw [dirAntideriv_apply_of_tsupport_subset_Iio hv ht hψ₀ hsupp₀, neg_eq_zero]
  obtain ⟨Rφ, hRφ⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  let Mφ : ℝ := max Rφ 0
  have hφ_upper (y : E) (hy : y ∈ tsupport φ) : ⟪y, v⟫_ℝ ≤ Mφ := by
    have hnorm : ‖y‖ ≤ Rφ := by simpa [mem_closedBall_zero_iff] using hRφ hy
    have hin : |⟪y, v⟫_ℝ| ≤ ‖y‖ := by simpa [hv] using abs_real_inner_le_norm y v
    exact (le_abs_self _).trans (hin.trans (hnorm.trans (le_max_left Rφ 0)))
  let L : ℝ := max 0 (Mφ - t₁ + 1)
  let C : Set E := (fun p : E × ℝ ↦ p.1 - p.2 • v) '' (tsupport φ ×ˢ Set.Icc 0 L)
  have hC_cpt : IsCompact C := (φ.hasCompactSupport.prod isCompact_Icc).image
    (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hCU : C ⊆ U := by rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩; exact hU y (hφU hy) τ hτ.1
  have hΨ_sub : tsupport (TestFunction.dirAntiderivCLM hv hψ₀ φ) ⊆
      C ∪ {x : E | ⟪x, v⟫_ℝ ≤ t₁} := by
    refine closure_minimal (fun x hx ↦ ?_) (hC_cpt.isClosed.union
      (isClosed_le (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const))
    by_contra hnot; rw [mem_union, not_or] at hnot
    have hnotC : x ∉ C := hnot.1
    have hnot_le : t₁ < ⟪x, v⟫_ℝ := not_le.mp (mem_ofPred_eq.mp.mt hnot.2)
    apply hx; rw [TestFunction.dirAntiderivCLM_apply]
    have hcompl (s : ℝ) (hs : s ∉ Set.Iic ⟪x, v⟫_ℝ) :
        φ (TauCeti.orthoProjPerp v x + s • v) -
          ψ₀ s • ∫ r : ℝ, φ (TauCeti.orthoProjPerp v x + r • v) = 0 := by
      have hs_gt : ⟪x, v⟫_ℝ < s := not_le.mp hs
      have hφ0 : φ (TauCeti.orthoProjPerp v x + s • v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hy_supp ↦ hnotC <| by
          let y : E := TauCeti.orthoProjPerp v x + s • v; let τ : ℝ := s - ⟪x, v⟫_ℝ
          have hy_sub : y - τ • v = x := by
            dsimp [y, τ]; rw [TauCeti.orthoProjPerp_apply]; module
          have hy_in : ⟪y, v⟫_ℝ = s := by
            dsimp [y]; rw [inner_add_left, inner_smul_left, TauCeti.inner_orthoProjPerp_self hv,
              real_inner_self_eq_norm_sq, hv]; simp
          have hτL : τ ≤ L := by
            have : s ≤ Mφ := hy_in ▸ hφ_upper y hy_supp
            dsimp [τ, L]; linarith [le_max_right 0 (Mφ - t₁ + 1)]
          exact ⟨(y, τ), ⟨hy_supp, ⟨by dsimp [τ]; linarith, hτL⟩⟩, hy_sub⟩
      have hψ0 : ψ₀ s = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (hnot_le.trans hs_gt).not_ge (hIic₀ hm)
      simp only [hφ0, hψ0, zero_smul, sub_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_sub (integrable_line_slice hv φ.continuous φ.hasCompactSupport x)
        ((ψ₀.continuous.integrable_of_hasCompactSupport
          (μ := volume) ψ₀.hasCompactSupport).smul_const _),
      integral_smul_const, hψ₀, one_smul, sub_self]
  refine map_eq_zero_of_disjoint_dsupport w (disjoint_left.mpr fun x hxΨ hxw ↦ ?_)
  rcases hΨ_sub hxΨ with hxC | hxt₁
  · exact (hvan.disjoint_dsupport U.isOpen).le_bot ⟨hCU hxC, hxw⟩
  · linarith [mem_ofPred_eq.mp hxt₁, ht x hxw]

/-- **Restriction locality on `(-v)`-invariant open sets** (Proposition 1.5): if `w₁` and `w₂`
satisfy `HasDirSupportLowerBound v` and agree on an open set `U` invariant under translation in
direction `-v`, then `dirAntideriv v w₁` and `dirAntideriv v w₂` agree on `U`. -/
theorem restrictCLM_dirAntideriv_eq_of_restrictCLM_eq {U : Opens E} {v : E} (hv : ‖v‖ = 1)
    (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : HasDirSupportLowerBound v w₁) (hw₂ : HasDirSupportLowerBound v w₂)
    (heq : (restrictCLM w₁ : 𝓓'(U, ℂ)) = restrictCLM w₂) :
    (restrictCLM (dirAntideriv v w₁) : 𝓓'(U, ℂ)) = restrictCLM (dirAntideriv v w₂) := by
  have hvan_sub : IsVanishingOn (w₁ - w₂) U := fun φ hφ ↦ by
    let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hmono : (TestFunction.monoCLM ℝ φU : 𝓓((⊤ : Opens E), ℝ)) = φ := by ext x; simp [φU]
    simpa [restrictCLM_apply, hmono, sub_eq_zero] using congrArg (fun T : 𝓓'(U, ℂ) ↦ T φU) heq
  have hvan_anti := isVanishingOn_dirAntideriv_of_isVanishingOn hv hU (hw₁.sub hw₂) hvan_sub
  rw [dirAntideriv_sub hv hw₁ hw₂] at hvan_anti
  ext ψ; rw [← sub_eq_zero, restrictCLM_apply, restrictCLM_apply, ← sub_apply]
  exact hvan_anti _ ((show ⇑(TestFunction.monoCLM ℝ ψ : 𝓓((⊤ : Opens E), ℝ)) = ⇑ψ by
    ext x; simp) ▸ ψ.tsupport_subset)

/-- Specialization of `restrictCLM_dirAntideriv_eq_of_restrictCLM_eq` to compactly supported
distributions `w₁, w₂` (matching Proposition 1.5 verbatim). -/
theorem restrictCLM_dirAntideriv_eq_of_isCompact {U : Opens E} {v : E} (hv : ‖v‖ = 1)
    (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U) {w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (hw₁ : IsCompact (dsupport w₁)) (hw₂ : IsCompact (dsupport w₂))
    (heq : (restrictCLM w₁ : 𝓓'(U, ℂ)) = restrictCLM w₂) :
    (restrictCLM (dirAntideriv v w₁) : 𝓓'(U, ℂ)) = restrictCLM (dirAntideriv v w₂) :=
  restrictCLM_dirAntideriv_eq_of_restrictCLM_eq hv hU
    (hasDirSupportLowerBound_of_isCompact hw₁ v) (hasDirSupportLowerBound_of_isCompact hw₂ v) heq

end Locality
end Distribution
end Papers.arxiv_1507_06704
end
