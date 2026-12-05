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

public import Papers.arxiv_1507_06704.CurvePullback
public import Papers.arxiv_1507_06704.ShearExtension

import PaperLib.Analysis.Microlocal.EllipticRegularity
import PaperLib.Analysis.Microlocal.Pullback.Basic
import PaperLib.Analysis.Microlocal.Pullback.Hormander
import PaperLib.Analysis.Microlocal.Pullback.WaveFrontSet
import PaperLib.Analysis.Microlocal.SingularSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.arxiv_1507_06704.Antiderivative
import Papers.arxiv_1507_06704.Propagation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization

/-!
# General Line Integrals and Curved Wavefront Propagation

This module formalizes Definition 2.1, Theorem 2.2, the pairing formula, and the ray
specialization from Section 2 of Brian Sherson,
*Wavefront sets of convolutions of distributions with (weighted) line integral distributions*
(`arXiv:1507.06704v1`).

## Main declarations

* `Distribution.HasBoundedSecondCoordSupport`, `Distribution.curveConvIntegral`,
  `Distribution.unweightedCurveConvIntegral`: Definition 2.1 of the weighted and unweighted
  curve-integral convolutions `ψ₀^* ℐ_{(0, -1)} ((χ^* w) υ)` under locally-in-`x` bounded
  second-coordinate support.
* `Distribution.hasSmoothDirSupportLowerBound_curveWeightedLift`: locally-in-`x` bounded
  second-coordinate support yields `HasSmoothDirSupportLowerBound (toLp 2 (0, -1))` for
  `curveWeightedLift`.
* `Distribution.waveFrontSet_curveConvIntegral_subset`,
  `Distribution.waveFrontSet_curveConvIntegral_diff_subset`: Theorem 2.2 proving
  `WF(∫_0^∞ w(x - γ(t)) υ(t) dt) \ WF(w) ⊆`
  `{(x, ξ) | ∃ t ≥ 0, ⟪ξ, γ'(t)⟫ = 0 ∧ (x - γ(t), ξ) ∈ WF(w)}`, together with the ray
  specialization `Distribution.waveFrontSet_curveConvIntegral_ray_diff_subset` (`γ(t) = t • v`).
* `Distribution.dirAntideriv_curveWeightedLift_apply`: explicit pairing formula for
  `dirAntiderivExt (toLp 2 (0, -1)) (curveWeightedLift hε hυ W)` on `curveQuarterDomain ε`.
* `Distribution.exists_nonvacuous_curveConvIntegral_parabola_delta`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` for `w = δ₀` and `γ(t) = t • e₀ + t² • e₁`.

## Source correspondence

* `convolution-curve-integrals.tex` (`arXiv:1507.06704v1`):
  * Definition 2.1 (`\label{thm:curveintegral}`, `\label{eq:LineIntegralWeighted}`, lines 36–65):
    `Distribution.HasBoundedSecondCoordSupport`, `Distribution.curveConvIntegral`,
    `Distribution.unweightedCurveConvIntegral`, `Distribution.dirAntideriv_curveWeightedLift_apply`
  * Theorem 2.2 (`\label{thm:propagation-curve}`, lines 68–181):
    `Distribution.waveFrontSet_curveConvIntegral_subset`,
    `Distribution.waveFrontSet_curveConvIntegral_diff_subset`,
    `Distribution.waveFrontSet_curveConvIntegral_ray_diff_subset`,
    `Distribution.exists_nonvacuous_curveConvIntegral_parabola_delta`
-/

public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function MeasureTheory Metric Set TopologicalSpace WithLp
open _root_.Distribution
open _root_.TestFunction hiding smulLeftCLM smulLeftCLM_apply smulLeftOnCLM smulLeftOnCLM_apply
open scoped ContDiff Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Distribution

section CurveConvIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A distribution `W : 𝓓'(curveDomain ε, ℂ)` has **support bounded in `y`** (locally in `x`) if
for every compact set `K ⊆ E`, the second coordinates of `dsupport W ∩ WithLp.fst ⁻¹' K` form a
bounded subset of `ℝ` (Definition 2.1; cf. `line-integral-convolution-PREPRINT.tex`, line 169). -/
def HasBoundedSecondCoordSupport {ε : ℝ} (W : 𝓓'(curveDomain (E := E) ε, ℂ)) : Prop :=
  ∀ K : Set E, IsCompact K →
    Bornology.IsBounded (WithLp.snd '' (_root_.Distribution.dsupport W ∩ WithLp.fst ⁻¹' K))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Equivalence unfolding `HasBoundedSecondCoordSupport`. -/
theorem hasBoundedSecondCoordSupport_iff {ε : ℝ} (W : 𝓓'(curveDomain (E := E) ε, ℂ)) :
    HasBoundedSecondCoordSupport W ↔
      ∀ K : Set E, IsCompact K →
        Bornology.IsBounded (WithLp.snd '' (_root_.Distribution.dsupport W ∩ WithLp.fst ⁻¹' K)) :=
  Iff.rfl

private def rawBumpCutoff (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 4, ε / 2, by linarith, by linarith⟩

/-- Smooth one-sided cutoff on `ℝ` equal to `1` on `[-ε / 4, ∞)` and supported inside
`[-ε / 2, ∞) ⊆ (-ε, ∞)` for `0 < ε`. -/
def curveStepCutoff {ε : ℝ} (hε : 0 < ε) (y : ℝ) : ℝ :=
  if y ≤ 0 then (rawBumpCutoff ε hε) y else 1

theorem contDiff_curveStepCutoff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (curveStepCutoff hε) := by
  rw [← contDiffOn_univ]
  have huniv : (Set.univ : Set ℝ) ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (-ε / 4) := fun y _ ↦ by
    by_cases hy : y < 0
    · exact Or.inl hy
    · exact Or.inr (by rw [Set.mem_Ioi]; linarith [not_lt.mp hy])
  refine (((rawBumpCutoff ε hε).contDiff.contDiffOn (s := Set.Iio (0 : ℝ))).congr (fun y hy ↦ by
      simp [curveStepCutoff, le_of_lt (Set.mem_Iio.mp hy)])).union_of_isOpen ?_
    isOpen_Iio isOpen_Ioi |>.mono huniv
  refine (contDiffOn_const (c := (1 : ℝ)) (s := Set.Ioi (-ε / 4))).congr fun y hy ↦ ?_
  dsimp only [curveStepCutoff]
  split_ifs with hy0
  · exact (rawBumpCutoff ε hε).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      dsimp [rawBumpCutoff]; constructor <;> linarith [Set.mem_Ioi.mp hy])
  · rfl

theorem curveStepCutoff_eq_one_of_ge {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : -ε / 4 ≤ y) :
    curveStepCutoff hε y = 1 := by
  dsimp only [curveStepCutoff]
  split_ifs with hy0
  · exact (rawBumpCutoff ε hε).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      dsimp [rawBumpCutoff]; constructor <;> linarith)
  · rfl

theorem curveStepCutoff_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : y ≤ -ε / 2) :
    curveStepCutoff hε y = 0 := by
  have hy0 : y ≤ 0 := by linarith
  simp only [curveStepCutoff, hy0, ↓reduceIte]
  refine (rawBumpCutoff ε hε).zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonpos hy0]
  dsimp [rawBumpCutoff]; linarith

theorem tsupport_curveStepCutoff_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (curveStepCutoff hε) ⊆ Set.Ici (-ε / 2) :=
  closure_minimal (fun y hy ↦ by
    by_contra hlt
    exact hy (curveStepCutoff_eq_zero_of_le hε (le_of_lt (not_le.mp hlt)))) isClosed_Ici

/-- Globally smooth weighted cutoff `y ↦ curveStepCutoff hε y * υ y` (extended by `0` below
`-ε`). -/
def curveWeightedCutoff {ε : ℝ} (hε : 0 < ε) (υ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Set.Ioi (-ε) then curveStepCutoff hε y * υ y else 0

theorem contDiff_curveWeightedCutoff {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) :
    ContDiff ℝ ∞ (curveWeightedCutoff hε υ) := by
  rw [← contDiffOn_univ]
  have huniv : (Set.univ : Set ℝ) ⊆ Set.Ioi (-ε) ∪ Set.Iio (-ε / 2) := fun y _ ↦ by
    by_cases hy : -ε / 2 ≤ y
    · exact Or.inl (by rw [Set.mem_Ioi]; linarith)
    · exact Or.inr (not_le.mp hy)
  refine ((((contDiff_curveStepCutoff hε).contDiffOn.mul hυ).congr
      (fun y hy ↦ by simp [curveWeightedCutoff, hy])).union_of_isOpen ?_
    isOpen_Ioi isOpen_Iio).mono huniv
  refine (contDiffOn_const (c := (0 : ℝ)) (s := Set.Iio (-ε / 2))).congr fun y hy ↦ ?_
  have hy0 : curveStepCutoff hε y = 0 := curveStepCutoff_eq_zero_of_le hε (le_of_lt hy)
  by_cases hyε : y ∈ Set.Ioi (-ε) <;> simp [curveWeightedCutoff, hyε, hy0]

theorem curveWeightedCutoff_eq_of_ge {ε : ℝ} (hε : 0 < ε) (υ : ℝ → ℝ) {y : ℝ}
    (hy : -ε / 4 ≤ y) : curveWeightedCutoff hε υ y = υ y := by
  have hyε : y ∈ Set.Ioi (-ε) := by rw [Set.mem_Ioi]; linarith
  simp [curveWeightedCutoff, hyε, curveStepCutoff_eq_one_of_ge hε hy]

theorem curveWeightedCutoff_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) (υ : ℝ → ℝ) {y : ℝ}
    (hy : y ≤ -ε / 2) : curveWeightedCutoff hε υ y = 0 := by
  by_cases hyε : y ∈ Set.Ioi (-ε) <;>
    simp [curveWeightedCutoff, hyε, curveStepCutoff_eq_zero_of_le hε hy]

/-- Open quarter-strip `E × (-ε / 4, ∞)` inside `curveDomain ε`. -/
def curveQuarterDomain (ε : ℝ) : Opens (WithLp 2 (E × ℝ)) :=
  ⟨ofLp ⁻¹' (Set.univ ×ˢ Set.Ioi (-ε / 4)),
    (isOpen_univ.prod isOpen_Ioi).preimage (prod_continuous_ofLp 2 E ℝ)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =] theorem mem_curveQuarterDomain {ε : ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ curveQuarterDomain (E := E) ε ↔ -ε / 4 < p.snd := by
  simp [curveQuarterDomain]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem curveQuarterDomain_le_curveDomain {ε : ℝ} (hε : 0 < ε) :
    curveQuarterDomain (E := E) ε ≤ curveDomain (E := E) ε := fun p hp ↦ by
  rw [mem_curveDomain]; rw [mem_curveQuarterDomain] at hp; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_curveWeightedCutoff_snd_subset {ε : ℝ} (hε : 0 < ε) (υ : ℝ → ℝ) :
    tsupport (curveWeightedCutoff hε υ ∘ ⇑(sndL 2 ℝ E ℝ)) ⊆
      ofLp ⁻¹' (Set.univ ×ˢ Set.Ici (-ε / 2)) :=
  closure_minimal (fun p hp ↦ ⟨trivial, by
    by_contra hlt
    exact hp (curveWeightedCutoff_eq_zero_of_le hε υ (le_of_lt (not_le.mp hlt)))⟩)
    ((isClosed_univ.prod isClosed_Ici).preimage (prod_continuous_ofLp 2 E ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_curveWeightedCutoff_snd_sub_domain {ε : ℝ} (hε : 0 < ε) (υ : ℝ → ℝ) :
    tsupport (curveWeightedCutoff hε υ ∘ ⇑(sndL 2 ℝ E ℝ)) ∩
      ((⊤ : Opens (WithLp 2 (E × ℝ))) : Set (WithLp 2 (E × ℝ))) ⊆
        (curveDomain (E := E) ε : Set (WithLp 2 (E × ℝ))) := by
  rintro p ⟨hp, _⟩
  change p ∈ curveDomain (E := E) ε
  rw [mem_curveDomain]
  have hp2 : -ε / 2 ≤ p.snd := (tsupport_curveWeightedCutoff_snd_subset hε υ hp).2
  linarith

/-- Lift `(χ^* w) υ` from `curveDomain ε` to `⊤ : Opens (WithLp 2 (E × ℝ))` via the smooth cutoff
`curveWeightedCutoff hε υ`. -/
def curveWeightedLift {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) (W : 𝓓'(curveDomain (E := E) ε, ℂ)) :
    𝓓'((⊤ : Opens (WithLp 2 (E × ℝ))), ℂ) :=
  W.comp (_root_.TestFunction.cutoffCLM
    ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
    (tsupport_curveWeightedCutoff_snd_sub_domain hε υ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dsupport_curveWeightedLift_subset {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) (W : 𝓓'(curveDomain (E := E) ε, ℂ)) :
    _root_.Distribution.dsupport (curveWeightedLift hε hυ W) ⊆
      _root_.Distribution.dsupport W ∩ (ofLp ⁻¹' (Set.univ ×ˢ Set.Ici (-ε / 2))) := by
  intro p hp
  have hp2 : -ε / 2 ≤ p.snd := by
    by_contra hlt
    have hlt' : p.snd < -ε / 2 := not_le.mp hlt
    refine (_root_.Distribution.notMem_dsupport_iff p).mpr
      ⟨{q : WithLp 2 (E × ℝ) | q.snd < -ε / 2}, fun φ hφ ↦ ?_,
        isOpen_lt (sndL 2 ℝ E ℝ).continuous continuous_const, hlt'⟩ hp
    have hzero : _root_.TestFunction.cutoffCLM
        ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
        (tsupport_curveWeightedCutoff_snd_sub_domain hε υ) φ = 0 := by
      ext q
      rw [_root_.TestFunction.cutoffCLM_apply]
      change curveWeightedCutoff hε υ q.snd • φ q = 0
      by_cases hq : q ∈ support φ
      · rw [curveWeightedCutoff_eq_zero_of_le hε υ (hφ (subset_tsupport _ hq)).le, zero_smul]
      · simp [notMem_support.mp hq]
    change W (_root_.TestFunction.cutoffCLM
      ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
      (tsupport_curveWeightedCutoff_snd_sub_domain hε υ) φ) = 0
    rw [hzero, map_zero]
  have hpΩ : p ∈ curveDomain (E := E) ε := by rw [mem_curveDomain]; linarith
  refine ⟨?_, trivial, hp2⟩
  by_contra hpW
  obtain ⟨U, hUW, hUopen, hpU⟩ := (_root_.Distribution.notMem_dsupport_iff p).mp hpW
  refine (_root_.Distribution.notMem_dsupport_iff p).mpr
    ⟨U ∩ (curveDomain (E := E) ε : Set (WithLp 2 (E × ℝ))), fun φ hφ ↦ ?_,
      hUopen.inter (curveDomain (E := E) ε).isOpen, ⟨hpU, hpΩ⟩⟩ hp
  change W (_root_.TestFunction.cutoffCLM
    ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
    (tsupport_curveWeightedCutoff_snd_sub_domain hε υ) φ) = 0
  refine hUW _ fun q hq ↦ ?_
  have hcoe : (⇑(_root_.TestFunction.cutoffCLM
      ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
      (tsupport_curveWeightedCutoff_snd_sub_domain hε υ) φ) :
      WithLp 2 (E × ℝ) → ℝ) =
      fun x ↦ (curveWeightedCutoff hε υ ∘ ⇑(sndL 2 ℝ E ℝ)) x • φ x := by
    ext x; rw [_root_.TestFunction.cutoffCLM_apply]
  rw [hcoe] at hq
  exact (hφ (tsupport_smul_subset_right _ _ hq)).1

omit [MeasurableSpace E] [BorelSpace E] in
/-- Locally-in-`x` boundedness of the second coordinate of `dsupport W` implies
`HasSmoothDirSupportLowerBound (toLp 2 (0, -1))` for `curveWeightedLift hε hυ W`. -/
theorem hasSmoothDirSupportLowerBound_curveWeightedLift {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {W : 𝓓'(curveDomain (E := E) ε, ℂ)}
    (hW : HasBoundedSecondCoordSupport W) :
    HasSmoothDirSupportLowerBound (toLp 2 ((0 : E), (-1 : ℝ)))
      (curveWeightedLift hε hυ W) := by
  let S_m : ℕ → Set ℝ := fun m ↦ insert 0
    (WithLp.snd '' (_root_.Distribution.dsupport W ∩ WithLp.fst ⁻¹' closedBall (0 : E) (m + 2)))
  have hSm_bdd (m : ℕ) : Bornology.IsBounded (S_m m) :=
    Bornology.isBounded_singleton.union (hW _ (ProperSpace.isCompact_closedBall 0 (m + 2)))
  let M : ℕ → ℝ := fun m ↦ sSup (S_m m)
  have hM_nn (m : ℕ) : 0 ≤ M m := le_csSup (hSm_bdd m).bddAbove (Set.mem_insert 0 _)
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let T : E → ℝ := fun x ↦ ∑' m : ℕ, M m * η (‖x‖ ^ 2 - (m : ℝ))
  have hterm_zero (x₀ : E) :
      let N₀ : ℕ := ⌈(‖x₀‖ + 1) ^ 2⌉₊ + 3
      ∀ x ∈ ball x₀ 1, ∀ m : ℕ, N₀ ≤ m → M m * η (‖x‖ ^ 2 - (m : ℝ)) = 0 := by
    intro N₀ x hx m hm
    have hx_norm : ‖x‖ < ‖x₀‖ + 1 := by
      have hsub : ‖x - x₀‖ < 1 := mem_ball_iff_norm.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := add_comm _ _
    have hsq : ‖x‖ ^ 2 < (‖x₀‖ + 1) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg x, norm_nonneg x₀]) hx_norm
    have hle_N : (‖x₀‖ + 1) ^ 2 ≤ (N₀ : ℝ) - 3 := by
      dsimp only [N₀]; push_cast; linarith [Nat.le_ceil ((‖x₀‖ + 1) ^ 2)]
    have hm_le : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdist : η.rOut ≤ dist (‖x‖ ^ 2 - (m : ℝ)) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg (by linarith)]
      change (2 : ℝ) ≤ -(‖x‖ ^ 2 - (m : ℝ))
      linarith
    rw [η.zero_of_le_dist hdist, mul_zero]
  have hT_eq (x₀ : E) :
      let N₀ : ℕ := ⌈(‖x₀‖ + 1) ^ 2⌉₊ + 3
      ∀ x ∈ ball x₀ 1, T x = ∑ m ∈ Finset.range N₀, M m * η (‖x‖ ^ 2 - (m : ℝ)) := by
    intro N₀ x hx
    refine tsum_eq_sum fun m hm ↦ ?_
    exact hterm_zero x₀ x hx m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
  have hT_cd : ContDiff ℝ ∞ T := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let N₀ : ℕ := ⌈(‖x₀‖ + 1) ^ 2⌉₊ + 3
    let T_fin : E → ℝ := fun x ↦ ∑ m ∈ Finset.range N₀, M m * η (‖x‖ ^ 2 - (m : ℝ))
    have hfin_cd : ContDiff ℝ ∞ T_fin := ContDiff.sum fun m _ ↦
      contDiff_const.mul (η.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))
    exact hfin_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ hT_eq x₀ x hx)
  refine hasSmoothDirSupportLowerBound_iff_exists_le.mpr
    ⟨fun p ↦ -(T p.fst), (hT_cd.comp (fstL 2 ℝ E ℝ).contDiff).neg, fun p hp ↦ ?_⟩
  have hpW : p ∈ _root_.Distribution.dsupport W := (dsupport_curveWeightedLift_subset hε hυ W hp).1
  let v₀ : WithLp 2 (E × ℝ) := toLp 2 ((0 : E), (-1 : ℝ))
  have hproj : (TauCeti.orthoProjPerp v₀ p).fst = p.fst := by
    rw [TauCeti.orthoProjPerp_apply]; simp [v₀]
  have hin : ⟪p, v₀⟫_ℝ = -p.snd := by simp [v₀, WithLp.prod_inner_apply]
  change -T (TauCeti.orthoProjPerp v₀ p).fst ≤ ⟪p, v₀⟫_ℝ
  rw [hproj, hin]
  let n : ℕ := ⌊‖p.fst‖ ^ 2⌋₊
  have hn_le : (n : ℝ) ≤ ‖p.fst‖ ^ 2 := Nat.floor_le (sq_nonneg _)
  have hn_lt : ‖p.fst‖ ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_fst_ball : p.fst ∈ closedBall (0 : E) (n + 2) := by
    rw [mem_closedBall_zero_iff]
    have hsq_le : ‖p.fst‖ ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    nlinarith [norm_nonneg p.fst, (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)]
  have hp_snd_le : p.snd ≤ M n :=
    le_csSup (hSm_bdd n).bddAbove (Set.mem_insert_of_mem _ ⟨p, ⟨hpW, hp_fst_ball⟩, rfl⟩)
  have hη_one : η (‖p.fst‖ ^ 2 - (n : ℝ)) = 1 := by
    refine η.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    change ‖p.fst‖ ^ 2 - (n : ℝ) ≤ 1
    linarith
  let N₀ : ℕ := ⌈(‖p.fst‖ + 1) ^ 2⌉₊ + 3
  have hn_mem : n ∈ Finset.range N₀ := by
    rw [Finset.mem_range]
    have hlt_r : (n : ℝ) < (N₀ : ℝ) := by
      have h1 : (‖p.fst‖ : ℝ) ^ 2 < (‖p.fst‖ + 1) ^ 2 := by nlinarith [norm_nonneg p.fst]
      dsimp only [N₀]; push_cast; linarith [Nat.le_ceil ((‖p.fst‖ + 1) ^ 2)]
    exact Nat.cast_lt.mp hlt_r
  have hMn_le_T : M n ≤ T p.fst := by
    rw [hT_eq p.fst p.fst (mem_ball_self zero_lt_one)]
    have hsingle : M n * η (‖p.fst‖ ^ 2 - (n : ℝ)) ≤
        ∑ m ∈ Finset.range N₀, M m * η (‖p.fst‖ ^ 2 - (m : ℝ)) :=
      Finset.single_le_sum (f := fun m : ℕ ↦ M m * η (‖p.fst‖ ^ 2 - (m : ℝ)))
        (fun m _ ↦ mul_nonneg (hM_nn m) η.nonneg) hn_mem
    simpa [hη_one] using hsingle
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the quarter-strip `E × (-ε / 4, ∞)`, `curveWeightedLift hε hυ W` agrees with
`smulLeftOnCLM (υ ∘ WithLp.snd) W`. -/
theorem restrictCLM_curveWeightedLift {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) (W : 𝓓'(curveDomain (E := E) ε, ℂ)) :
    (_root_.Distribution.restrictCLM (curveWeightedLift hε hυ W) :
        𝓓'(curveQuarterDomain (E := E) ε, ℂ)) =
      _root_.Distribution.restrictCLM (_root_.Distribution.smulLeftOnCLM
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (hυ.comp (sndL 2 ℝ E ℝ).contDiff.contDiffOn fun _ hp ↦ (mem_curveDomain.mp hp))) W) := by
  ext φ
  rw [_root_.Distribution.restrictCLM_apply, _root_.Distribution.restrictCLM_apply]
  change W (_root_.TestFunction.cutoffCLM
    ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
    (tsupport_curveWeightedCutoff_snd_sub_domain hε υ) (_root_.TestFunction.monoCLM ℝ φ)) = _
  rw [_root_.Distribution.smulLeftOnCLM_def _ W _
    (_root_.TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (_root_.TestFunction.cutoffCLM
        ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
        (tsupport_curveWeightedCutoff_snd_sub_domain hε υ)
        (_root_.TestFunction.monoCLM ℝ φ))) (fun p ↦ ?_),
    _root_.Distribution.complexPairing_postcompCLM_ofRealCLM]
  simp only [_root_.TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, _root_.TestFunction.cutoffCLM_apply, _root_.TestFunction.monoCLM_apply,
    curveQuarterDomain_le_curveDomain hε, le_top, and_self, ↓reduceIte, smul_eq_mul,
    Complex.ofReal_mul]
  by_cases hp : p ∈ tsupport (φ : WithLp 2 (E × ℝ) → ℝ)
  · have hp2 : -ε / 4 ≤ p.snd := le_of_lt (mem_curveQuarterDomain.mp (φ.tsupport_subset hp))
    change (curveWeightedCutoff hε υ p.snd : ℂ) * (φ p : ℂ) = (υ p.snd : ℂ) * (φ p : ℂ)
    rw [curveWeightedCutoff_eq_of_ge hε υ hp2]
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- Wavefront restriction of
`dirAntiderivExt (toLp 2 (0, -1)) (curveWeightedLift hε hυ (curvePullback ε hγ w))` to
`curveQuarterDomain ε = E × (-ε / 4, ∞)`. -/
theorem waveFrontSet_restrictCLM_dirAntideriv_curveWeightedLift_subset {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ))
    (hW : HasBoundedSecondCoordSupport (curvePullback ε hγ w)) :
    (_root_.Distribution.restrictCLM (dirAntiderivExt (toLp 2 ((0 : E), (-1 : ℝ)))
      (curveWeightedLift hε hυ (curvePullback ε hγ w))) :
      𝓓'(curveQuarterDomain (E := E) ε, ℂ)).waveFrontSet ⊆
      {q : WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ) |
        q.1 ∈ curveQuarterDomain (E := E) ε ∧
        (q ∈ (curvePullback ε hγ w).waveFrontSet ∨
          (q.2.snd = 0 ∧ ∃ t : ℝ, 0 ≤ t ∧
            (toLp 2 (q.1.fst, q.1.snd + t), toLp 2 (q.2.fst, 0)) ∈
              (curvePullback ε hγ w).waveFrontSet))} := by
  have hv_norm : ‖toLp 2 ((0 : E), (-1 : ℝ))‖ = 1 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 ((0 : E), (-1 : ℝ)))
    simp only [WithLp.fst, WithLp.snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, zero_add] at hsq
    nlinarith [norm_nonneg (toLp 2 ((0 : E), (-1 : ℝ)))]
  have hlow := hasSmoothDirSupportLowerBound_curveWeightedLift hε hυ hW
  intro q hq
  rw [_root_.Distribution.waveFrontSet_restrictCLM (le_top : curveQuarterDomain (E := E) ε ≤ ⊤)]
    at hq
  obtain ⟨hq_wf, hq_dom, -⟩ := hq
  refine ⟨hq_dom, ?_⟩
  have h_in_quarter : ∀ r : WithLp 2 (E × ℝ), r ∈ curveQuarterDomain (E := E) ε →
      ∀ ζ : WithLp 2 (E × ℝ),
        (r, ζ) ∈ (curveWeightedLift hε hυ (curvePullback ε hγ w)).waveFrontSet →
        (r, ζ) ∈ (curvePullback ε hγ w).waveFrontSet := by
    intro r hr ζ hr_wf
    have hr_res : (r, ζ) ∈ (_root_.Distribution.restrictCLM
        (curveWeightedLift hε hυ (curvePullback ε hγ w)) :
        𝓓'(curveQuarterDomain (E := E) ε, ℂ)).waveFrontSet := by
      rw [_root_.Distribution.waveFrontSet_restrictCLM
        (le_top : curveQuarterDomain (E := E) ε ≤ ⊤)]
      exact ⟨hr_wf, hr, trivial⟩
    rw [restrictCLM_curveWeightedLift] at hr_res
    have hr_sub := _root_.Distribution.waveFrontSet_smulLeftOnCLM_subset (curvePullback ε hγ w)
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hυ.comp (sndL 2 ℝ E ℝ).contDiff.contDiffOn fun _ hp ↦ (mem_curveDomain.mp hp)))
      (by
        rw [_root_.Distribution.waveFrontSet_restrictCLM (curveQuarterDomain_le_curveDomain hε)]
          at hr_res
        exact hr_res.1)
    exact hr_sub.1
  rcases waveFrontSet_dirAntiderivExt_subset hv_norm hlow hq_wf with h1 | h2
  · exact Or.inl (h_in_quarter q.1 hq_dom q.2 h1)
  · rcases h2 with ⟨r, t, hr_wf, hζ_perp, ht0, hq1_eq⟩
    have hζ2 : q.2.snd = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, WithLp.prod_inner_apply] at hζ_perp
      have hperp' : ⟪q.2.fst, (0 : E)⟫_ℝ + ⟪q.2.snd, (-1 : ℝ)⟫_ℝ = 0 := hζ_perp
      simp only [inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at hperp'
      linarith
    have hr1 : r.fst = q.1.fst := by
      have := congrArg WithLp.fst hq1_eq
      change q.1.fst = r.fst + t • (0 : E) at this
      rw [smul_zero, add_zero] at this
      exact this.symm
    have hr2' : r.snd = q.1.snd + t := by
      have := congrArg WithLp.snd hq1_eq
      change q.1.snd = r.snd + t * (-1) at this
      linarith
    have hr_dom : r ∈ curveQuarterDomain (E := E) ε := by
      rw [mem_curveQuarterDomain]
      have hq1_gt : -ε / 4 < q.1.snd := mem_curveQuarterDomain.mp hq_dom
      linarith
    have hr_eq : r = toLp 2 (q.1.fst, q.1.snd + t) :=
      WithLp.ofLp_injective (p := 2) (Prod.ext hr1 hr2')
    have hζ_eq : q.2 = toLp 2 (q.2.fst, 0) :=
      WithLp.ofLp_injective (p := 2) (Prod.ext rfl hζ2)
    refine Or.inr ⟨hζ2, t, ht0, ?_⟩
    rw [← hr_eq, ← hζ_eq]
    exact h_in_quarter r hr_dom q.2 hr_wf

/-- Zero-height section `ψ₀(x) = (x, 0)` evaluating at `y = 0` (line 30 of
`convolution-curve-integrals.tex`). -/
@[expose] def zeroSection (x : E) : WithLp 2 (E × ℝ) := toLp 2 (x, 0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
@[simp, grind =] theorem zeroSection_apply (x : E) : zeroSection x = toLp 2 (x, 0) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiffOn_zeroSection :
    ContDiffOn ℝ ∞ (zeroSection (E := E)) (⊤ : Opens E) :=
  ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)).contDiffOn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mapsTo_zeroSection {ε : ℝ} (hε : 0 < ε) :
    MapsTo (zeroSection (E := E)) (⊤ : Opens E) (curveQuarterDomain (E := E) ε) := fun _ _ ↦ by
  change zeroSection _ ∈ curveQuarterDomain (E := E) ε
  rw [mem_curveQuarterDomain]; dsimp [zeroSection]; linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem adjoint_fderiv_zeroSection (x : E) (ζ : WithLp 2 (E × ℝ)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (zeroSection (E := E)) x) ζ = ζ.fst := by
  have hf : HasFDerivAt (zeroSection (E := E))
      ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) x :=
    (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x))
  have hadj :
      ((fstL 2 ℝ E ℝ) : WithLp 2 (E × ℝ) →L[ℝ] E) =
        ContinuousLinearMap.adjoint (fderiv ℝ (zeroSection (E := E)) x) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro y h
    rw [hf.fderiv]
    simp [WithLp.prod_inner_apply]
  exact (congrFun (congrArg DFunLike.coe hadj) ζ).symm

theorem disjoint_normalSet_zeroSection_waveFrontSet {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) (w : 𝓓'((⊤ : Opens E), ℂ))
    (hW : HasBoundedSecondCoordSupport (curvePullback ε hγ w)) :
    Disjoint (_root_.Distribution.normalSet (zeroSection (E := E)) (⊤ : Opens E))
      (_root_.Distribution.restrictCLM (dirAntiderivExt (toLp 2 ((0 : E), (-1 : ℝ)))
        (curveWeightedLift hε hυ (curvePullback ε hγ w))) :
        𝓓'(curveQuarterDomain (E := E) ε, ℂ)).waveFrontSet := by
  rw [disjoint_left]
  rintro ⟨p, ζ⟩ hn hwf
  rw [_root_.Distribution.mem_normalSet_iff] at hn
  obtain ⟨_, x, _, _, hadj⟩ := hn
  rw [adjoint_fderiv_zeroSection] at hadj
  have hsub := waveFrontSet_restrictCLM_dirAntideriv_curveWeightedLift_subset hε hγ hυ w hW hwf
  rcases hsub.2 with h1 | ⟨_, t, _, h2⟩
  · exact fst_ne_zero_of_mem_waveFrontSet_curvePullback hγ h1 hadj
  · exact fst_ne_zero_of_mem_waveFrontSet_curvePullback hγ h2 hadj

/-- **Weighted curve-integral convolution** `∫_0^∞ w(x - γ(t)) υ(t) dt` (Definition 2.1,
`\label{thm:curveintegral}`, `\label{eq:LineIntegralWeighted}`). Returns `0` when `ε ≤ 0` or
`curvePullback ε hγ w` does not have locally-in-`x` bounded support in `y`. -/
def curveConvIntegral (ε : ℝ) {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    {υ : ℝ → ℝ} (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε)))
    (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if h : 0 < ε ∧ HasBoundedSecondCoordSupport (curvePullback ε hγ w) then
    _root_.Distribution.pullback contDiffOn_zeroSection (mapsTo_zeroSection h.1)
      (_root_.Distribution.restrictCLM (dirAntiderivExt (toLp 2 ((0 : E), (-1 : ℝ)))
        (curveWeightedLift h.1 hυ (curvePullback ε hγ w))) :
        𝓓'(curveQuarterDomain (E := E) ε, ℂ))
      (disjoint_normalSet_zeroSection_waveFrontSet h.1 hγ hυ w h.2)
  else 0

/-- **Unweighted curve-integral convolution** `∫_0^∞ w(x - γ(t)) dt` (`υ = 1`). -/
def unweightedCurveConvIntegral (ε : ℝ) {γ : ℝ → E} (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε)))
    (w : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) :=
  curveConvIntegral ε hγ (contDiffOn_const (c := (1 : ℝ))) w

theorem curveConvIntegral_def {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hW : HasBoundedSecondCoordSupport (curvePullback ε hγ w)) :
    curveConvIntegral ε hγ hυ w =
      _root_.Distribution.pullback contDiffOn_zeroSection (mapsTo_zeroSection hε)
        (_root_.Distribution.restrictCLM (dirAntiderivExt (toLp 2 ((0 : E), (-1 : ℝ)))
          (curveWeightedLift hε hυ (curvePullback ε hγ w))) :
          𝓓'(curveQuarterDomain (E := E) ε, ℂ))
        (disjoint_normalSet_zeroSection_waveFrontSet hε hγ hυ w hW) := by
  classical
  dsimp [curveConvIntegral]
  split_ifs with h
  · rfl
  · exact absurd ⟨hε, hW⟩ h

theorem curveConvIntegral_of_not {ε : ℝ} {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hnot : ¬(0 < ε ∧ HasBoundedSecondCoordSupport (curvePullback ε hγ w))) :
    curveConvIntegral ε hγ hυ w = 0 := by
  classical
  dsimp only [curveConvIntegral]
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- **Wavefront set inclusion for weighted curve-integral convolutions** (Theorem 2.2,
`\label{thm:propagation-curve}`). -/
theorem waveFrontSet_curveConvIntegral_subset {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (hγ0 : γ 0 = 0) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hW : HasBoundedSecondCoordSupport (curvePullback ε hγ w)) :
    (curveConvIntegral ε hγ hυ w).waveFrontSet ⊆
      w.waveFrontSet ∪
        {p : E × E |
          ∃ t : ℝ, 0 ≤ t ∧ ⟪p.2, deriv γ t⟫_ℝ = 0 ∧ (p.1 - γ t, p.2) ∈ w.waveFrontSet} := by
  rw [curveConvIntegral_def hε hγ hυ hW]
  rintro ⟨x, ξ⟩ hp
  have hcot := _root_.Distribution.waveFrontSet_pullback_subset contDiffOn_zeroSection
    (mapsTo_zeroSection hε) _ (disjoint_normalSet_zeroSection_waveFrontSet hε hγ hυ w hW) hp
  rw [_root_.Distribution.mem_cotangentPullback_iff] at hcot
  obtain ⟨_, q, hq_wf, hadj⟩ := hcot
  rw [adjoint_fderiv_zeroSection] at hadj
  dsimp only [zeroSection_apply] at hq_wf hadj
  have hsub := waveFrontSet_restrictCLM_dirAntideriv_curveWeightedLift_subset hε hγ hυ w hW hq_wf
  rcases hsub.2 with h1 | ⟨_, t, ht0, h2⟩
  · left
    have h1_cot := (mem_cotangentPullback_curveShift_iff hγ).mp
      (waveFrontSet_curvePullback_subset hγ w h1)
    simpa [hγ0, hadj] using h1_cot.2.1
  · right
    have h2_cot := (mem_cotangentPullback_curveShift_iff hγ).mp
      (waveFrontSet_curvePullback_subset hγ w h2)
    have h2_snd := h2_cot.2.2
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h2_snd
    change (0 : ℝ) = -⟪deriv γ ((toLp 2 (x, 0)).snd + t), q.fst⟫_ℝ at h2_snd
    have horth : ⟪ξ, deriv γ t⟫_ℝ = 0 := by
      rw [real_inner_comm, ← hadj]
      have h0t : (toLp 2 (x, (0 : ℝ))).snd + t = t := by simp
      rw [h0t] at h2_snd
      linarith
    refine ⟨t, ht0, horth, ?_⟩
    simpa [hadj] using h2_cot.2.1

/-- **Propagation of singularities for weighted curve-integral convolutions** (Theorem 2.2,
`\label{thm:propagation-curve}`). -/
theorem waveFrontSet_curveConvIntegral_diff_subset {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-ε))) (hγ0 : γ 0 = 0) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hW : HasBoundedSecondCoordSupport (curvePullback ε hγ w)) :
    (curveConvIntegral ε hγ hυ w).waveFrontSet \ w.waveFrontSet ⊆
      {p : E × E |
        ∃ t : ℝ, 0 ≤ t ∧ ⟪p.2, deriv γ t⟫_ℝ = 0 ∧ (p.1 - γ t, p.2) ∈ w.waveFrontSet} :=
  fun _ ⟨hp, hnot⟩ ↦ (waveFrontSet_curveConvIntegral_subset hε hγ hγ0 hυ hW hp).resolve_left hnot

/-- Ray specialization of Theorem 2.2 for `γ(t) = t • v` (`v ∈ S^{n-1}`), recovering the
backward-ray propagation bound of `rayConvIntegral v w` (lines 167–181 of
`convolution-curve-integrals.tex`). -/
theorem waveFrontSet_curveConvIntegral_ray_diff_subset {ε : ℝ} (hε : 0 < ε) {v : E}
    {υ : ℝ → ℝ} (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hW : HasBoundedSecondCoordSupport (curvePullback ε
      ((contDiff_id.smul (contDiff_const (c := v))).contDiffOn) w)) :
    (curveConvIntegral ε
      ((contDiff_id.smul (contDiff_const (c := v))).contDiffOn) hυ w).waveFrontSet \
      w.waveFrontSet ⊆
      {p : E × E | ∃ t : ℝ, 0 ≤ t ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ (p.1 - t • v, p.2) ∈ w.waveFrontSet} := by
  have hsub := waveFrontSet_curveConvIntegral_diff_subset hε
    ((contDiff_id.smul (contDiff_const (c := v))).contDiffOn) (zero_smul ℝ v) hυ hW
  refine hsub.trans ?_
  rintro ⟨x, ξ⟩ ⟨t, ht0, horth, hwf⟩
  have hd : deriv ((id : ℝ → ℝ) • fun _ : ℝ ↦ v) t = v := by
    have hfn : ((id : ℝ → ℝ) • fun _ : ℝ ↦ v) = fun s : ℝ ↦ s • v := rfl
    rw [hfn]
    simpa using ((hasDerivAt_id t).smul_const v).deriv
  rw [hd] at horth
  exact ⟨t, ht0, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth, hwf⟩

/-! ### 4. Pairing Formula for the Weighted Curve Lift -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- Explicit pairing formula for
`dirAntiderivExt (toLp 2 (0, -1)) (curveWeightedLift hε hυ W)` against test functions
`Φ : 𝓓(curveQuarterDomain ε, ℝ)` supported inside the quarter-strip `E × (-ε / 4, ∞)`. -/
theorem dirAntideriv_curveWeightedLift_apply {ε : ℝ} (hε : 0 < ε) {υ : ℝ → ℝ}
    (hυ : ContDiffOn ℝ ∞ υ (Set.Ioi (-ε))) {W : 𝓓'(curveDomain (E := E) ε, ℂ)}
    (hW : HasBoundedSecondCoordSupport W) (Φ : 𝓓(curveQuarterDomain (E := E) ε, ℝ)) :
    ∃ Ψ : 𝓓(curveDomain (E := E) ε, ℝ),
      (∀ p : WithLp 2 (E × ℝ), -ε / 2 ≤ p.snd →
        p.snd ≤ sSup (insert 0 (WithLp.snd '' (_root_.Distribution.dsupport W ∩
          WithLp.fst ⁻¹' (WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → ℝ))))) + 1 →
        Ψ p = curveWeightedCutoff hε υ p.snd *
          ∫ u in Set.Iio p.snd,
            (_root_.TestFunction.monoCLM ℝ (n₂ := (⊤ : ℕ∞)) (Ω₂ := ⊤) Φ)
              (toLp 2 (p.fst, u))) ∧
      (dirAntiderivExt (toLp 2 ((0 : E), (-1 : ℝ))) (curveWeightedLift hε hυ W))
        (_root_.TestFunction.monoCLM ℝ Φ) = W Ψ := by
  let v₀ : WithLp 2 (E × ℝ) := toLp 2 ((0 : E), (-1 : ℝ))
  have hv_norm : ‖v₀‖ = 1 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 v₀
    simp only [v₀, WithLp.fst, WithLp.snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, zero_add] at hsq
    nlinarith [norm_nonneg v₀]
  obtain ⟨R_Φ, hR_Φ⟩ := Φ.hasCompactSupport.isBounded.subset_closedBall 0
  let R_Φ' : ℝ := max R_Φ 1
  have hfst_le_norm (p : WithLp 2 (E × ℝ)) : ‖p.fst‖ ≤ ‖p‖ := by
    nlinarith [WithLp.prod_norm_sq_eq_of_L2 p, norm_nonneg p, norm_nonneg p.fst, sq_nonneg ‖p.snd‖]
  let K_x : Set E := closedBall (0 : E) (R_Φ' + 2)
  let S_y : Set ℝ := insert 0 (WithLp.snd '' (_root_.Distribution.dsupport W ∩ WithLp.fst ⁻¹' K_x))
  have hSy_bdd : Bornology.IsBounded S_y :=
    Bornology.isBounded_singleton.union (hW K_x (ProperSpace.isCompact_closedBall 0 (R_Φ' + 2)))
  let M_top : ℝ := sSup S_y
  have hM_nonneg : 0 ≤ M_top := le_csSup hSy_bdd.bddAbove (Set.mem_insert 0 _)
  let R_top : ℝ := M_top + 1
  have hR_top_pos : 1 ≤ R_top := by dsimp [R_top]; linarith
  have hSΦ_le :
      sSup (insert 0 (WithLp.snd '' (_root_.Distribution.dsupport W ∩
        WithLp.fst ⁻¹' (WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → ℝ))))) ≤ M_top := by
    refine csSup_le_csSup hSy_bdd.bddAbove (Set.insert_nonempty 0 _) ?_
    rintro y (rfl | ⟨p, ⟨hpW, hp_fst⟩, rfl⟩)
    · exact Set.mem_insert 0 _
    · refine Set.mem_insert_of_mem _ ⟨p, ⟨hpW, ?_⟩, rfl⟩
      rcases hp_fst with ⟨q, hq_supp, hq_fst⟩
      rw [mem_preimage, mem_closedBall_zero_iff, ← hq_fst]
      have hq_norm : ‖q‖ ≤ R_Φ := by simpa [mem_closedBall_zero_iff] using hR_Φ hq_supp
      exact (hfst_le_norm q).trans (hq_norm.trans ((le_max_left _ _).trans (by linarith)))
  obtain ⟨ψ₀, hψ₀, hψ₀_supp⟩ := exists_unitIntegral_testFunction_Iio (-R_top - 1)
  obtain ⟨b_s, hb_s_cd, -, hb_s_one, hb_s_cpt, -⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2 * R_Φ' + R_top + 3)).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  obtain ⟨η_y, hη_y_cd, -, hη_y_one, hη_y_cpt, -⟩ :=
    (isCompact_Icc (a := -ε / 2) (b := R_top)).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  let Φ_top : 𝓓((⊤ : Opens (WithLp 2 (E × ℝ))), ℝ) :=
    _root_.TestFunction.monoCLM ℝ (n₂ := (⊤ : ℕ∞)) (Ω₂ := ⊤) Φ
  let F_int (p : WithLp 2 (E × ℝ)) : ℝ :=
    ∫ s in Set.Ioi (0 : ℝ), b_s s * Φ_top (toLp 2 (p.fst, p.snd - s))
  have hF_cd : ContDiff ℝ ∞ F_int := by
    let G_int (p : WithLp 2 (E × ℝ)) : ℝ :=
      ∫ s in Set.Ici (0 : ℝ) ∩ tsupport b_s, b_s s * Φ_top (toLp 2 (p.fst, p.snd - s))
    have hK_sb_cpt : IsCompact (Set.Ici (0 : ℝ) ∩ tsupport b_s) :=
      hb_s_cpt.isCompact.inter_left isClosed_Ici
    have hG_cd : ContDiff ℝ ∞ G_int := by
      refine ContDiff.parametric_integral (μ := volume) hK_sb_cpt Subset.rfl
        hK_sb_cpt.measure_lt_top.ne ?_
      exact (hb_s_cd.comp contDiff_snd).mul
        (Φ_top.contDiff.comp ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
          (((fstL 2 ℝ E ℝ).contDiff.comp contDiff_fst).prodMk
            (((sndL 2 ℝ E ℝ).contDiff.comp contDiff_fst).sub contDiff_snd))))
    have hFG : F_int = G_int := by
      ext p
      dsimp only [F_int, G_int]
      rw [MeasureTheory.setIntegral_congr_set (μ := volume) MeasureTheory.Ioi_ae_eq_Ici]
      exact MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        inter_subset_left fun s hs ↦ by
          have hs_not : s ∉ tsupport b_s := fun hm ↦ hs.2 ⟨hs.1, hm⟩
          simp [image_eq_zero_of_notMem_tsupport hs_not]
    exact hFG ▸ hG_cd
  have hF_eq : ∀ p : WithLp 2 (E × ℝ), p.snd ≤ R_top →
      F_int p = ∫ u in Set.Iio p.snd, Φ_top (toLp 2 (p.fst, u)) := by
    intro p hp2
    dsimp only [F_int]
    have hsub_u : (∫ s in Set.Ioi (0 : ℝ), b_s s * Φ_top (toLp 2 (p.fst, p.snd - s))) =
        ∫ u in Set.Iio p.snd, b_s (p.snd - u) * Φ_top (toLp 2 (p.fst, u)) := by
      have himg : (fun s : ℝ ↦ p.snd - s) '' Set.Ioi (0 : ℝ) = Set.Iio p.snd := by
        ext u; simp only [mem_image, mem_Ioi, mem_Iio]; constructor
        · rintro ⟨s, hs, rfl⟩; linarith
        · intro hu; exact ⟨p.snd - u, by linarith, by ring⟩
      rw [← himg]
      have hneg_eq : (∫ u in (fun s : ℝ ↦ p.snd - s) '' Set.Ioi (0 : ℝ),
          b_s (p.snd - u) * Φ_top (toLp 2 (p.fst, u))) =
          ∫ s in Set.Ioi (0 : ℝ), b_s (p.snd - (p.snd - s)) *
            Φ_top (toLp 2 (p.fst, p.snd - s)) := by
        have hmp : MeasurePreserving (fun s : ℝ ↦ p.snd - s) volume volume :=
          ⟨(continuous_const.sub continuous_id).measurable, by
            rw [Measure.map_sub_left_eq_self]⟩
        exact hmp.setIntegral_image_emb (Homeomorph.subLeft p.snd).measurableEmbedding
          (fun u ↦ b_s (p.snd - u) * Φ_top (toLp 2 (p.fst, u))) (Set.Ioi (0 : ℝ))
      rw [hneg_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp
    rw [hsub_u]
    refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
    by_cases hφu : toLp 2 (p.fst, u) ∈ tsupport (Φ_top : WithLp 2 (E × ℝ) → ℝ)
    · have hu_le : |u| ≤ R_Φ' := by
        have hmem : toLp 2 (p.fst, u) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℝ) := by
          simpa [Φ_top, _root_.TestFunction.monoCLM] using hφu
        have hb := hR_Φ hmem
        rw [mem_closedBall_zero_iff] at hb
        have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (p.fst, u))
        have hfst2 : ‖(toLp 2 (p.fst, u)).fst‖ ^ 2 = ‖p.fst‖ ^ 2 := rfl
        have hsnd2 : ‖(toLp 2 (p.fst, u)).snd‖ ^ 2 = |u| ^ 2 := by
          simp [Real.norm_eq_abs]
        rw [hfst2, hsnd2] at hsq
        have hsq' : |u| ^ 2 ≤ ‖toLp 2 (p.fst, u)‖ ^ 2 := by
          nlinarith [sq_nonneg ‖p.fst‖]
        have habs_le : |u| ≤ ‖toLp 2 (p.fst, u)‖ := by
          nlinarith [norm_nonneg (toLp 2 (p.fst, u)), abs_nonneg u]
        exact (habs_le.trans hb).trans (le_max_left _ _)
      have hpu_mem : p.snd - u ∈ Set.Icc (-1 : ℝ) (2 * R_Φ' + R_top + 3) := by
        have hu_abs := abs_le.mp hu_le
        have hRΦ_pos : 0 ≤ R_Φ' := le_trans zero_le_one (le_max_right _ _)
        constructor <;> linarith [Set.mem_Iio.mp hu]
      rw [interior_subset (hb_s_one hpu_mem), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hφu]
  let K_Ψ : Set (WithLp 2 (E × ℝ)) :=
    (prodContinuousLinearEquiv 2 ℝ E ℝ).symm ''
      ((WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → ℝ)) ×ˢ
        (tsupport η_y ∩ Set.Ici (-ε / 2)))
  have hK_cpt : IsCompact K_Ψ :=
    ((Φ.hasCompactSupport.isCompact.image (fstL 2 ℝ E ℝ).continuous).prod
      (hη_y_cpt.isCompact.inter_right isClosed_Ici)).image
      (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous
  have hΨ_supp :
      tsupport (fun p : WithLp 2 (E × ℝ) ↦ η_y p.snd * curveWeightedCutoff hε υ p.snd * F_int p) ⊆
        K_Ψ := by
    refine closure_minimal (fun p hp ↦ ?_) hK_cpt.isClosed
    by_contra hpK
    apply hp
    by_cases hη0 : η_y p.snd = 0
    · simp [hη0]
    by_cases hy_lo : p.snd < -ε / 2
    · simp [curveWeightedCutoff_eq_zero_of_le hε υ hy_lo.le]
    have hp1_not : p.fst ∉ WithLp.fst '' tsupport (Φ : WithLp 2 (E × ℝ) → ℝ) := fun hm ↦
      hpK ⟨(p.fst, p.snd), ⟨hm, subset_tsupport _ hη0, not_lt.mp hy_lo⟩,
        WithLp.ofLp_injective (p := 2) rfl⟩
    have hF0 : F_int p = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
      have hnot : toLp 2 (p.fst, p.snd - s) ∉ tsupport (Φ_top : WithLp 2 (E × ℝ) → ℝ) := fun hm ↦
        hp1_not ⟨toLp 2 (p.fst, p.snd - s),
          by simpa [Φ_top, _root_.TestFunction.monoCLM] using hm, rfl⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    simp [hF0]
  let Ψ : 𝓓(curveDomain (E := E) ε, ℝ) :=
    ⟨fun p : WithLp 2 (E × ℝ) ↦
        (η_y ∘ ⇑(sndL 2 ℝ E ℝ)) p * (curveWeightedCutoff hε υ ∘ ⇑(sndL 2 ℝ E ℝ)) p * F_int p,
      ((hη_y_cd.comp (sndL 2 ℝ E ℝ).contDiff).mul
        ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)).mul hF_cd,
      hK_cpt.of_isClosed_subset (isClosed_tsupport _) hΨ_supp,
      fun p hp ↦ by
        obtain ⟨⟨x, y⟩, ⟨_, _, hy⟩, rfl⟩ := hΨ_supp hp
        change toLp 2 (x, y) ∈ curveDomain (E := E) ε
        rw [mem_curveDomain]
        change -ε < y
        linarith [Set.mem_Ici.mp hy]⟩
  refine ⟨Ψ, fun p hp_lo hp_hi ↦ ?_, ?_⟩
  · have hp_top : p.snd ≤ R_top := hp_hi.trans (by dsimp [R_top]; linarith [hSΦ_le])
    have hη1 : η_y p.snd = 1 := interior_subset (hη_y_one ⟨hp_lo, hp_top⟩)
    change η_y p.snd * curveWeightedCutoff hε υ p.snd * F_int p = _
    rw [hη1, one_mul, hF_eq p hp_top]
  · let Cyl : Opens (WithLp 2 (E × ℝ)) :=
      ⟨{p : WithLp 2 (E × ℝ) | ‖p.fst‖ < R_Φ' + 1},
        isOpen_lt (fstL 2 ℝ E ℝ).continuous.norm continuous_const⟩
    have hCyl_inv (p : WithLp 2 (E × ℝ)) (hp : p ∈ Cyl) (t : ℝ) (_ : 0 ≤ t) :
        p - t • v₀ ∈ Cyl := by
      change ‖(p - t • v₀).fst‖ < R_Φ' + 1
      have hfst : (p - t • v₀).fst = p.fst := by simp [v₀]
      rw [hfst]; exact hp
    obtain ⟨ψ_x, hψ_x_cd, -, hψ_x_one, _, hψ_x_supp⟩ :=
      (ProperSpace.isCompact_closedBall (0 : E) (R_Φ' + 1)).exists_contDiff_cutoff isOpen_ball
        (closedBall_subset_ball (by linarith : R_Φ' + 1 < R_Φ' + 2))
    let χ_x : WithLp 2 (E × ℝ) → ℝ := ψ_x ∘ ⇑(fstL 2 ℝ E ℝ)
    have hχ_x_cd : ContDiff ℝ ∞ χ_x := hψ_x_cd.comp (fstL 2 ℝ E ℝ).contDiff
    let W_loc : 𝓓'((⊤ : Opens (WithLp 2 (E × ℝ))), ℂ) :=
      _root_.Distribution.smulLeftCLM hχ_x_cd (curveWeightedLift hε hυ W)
    have ht_min : ∀ p ∈ _root_.Distribution.dsupport W_loc, -R_top - 1 ≤ ⟪p, v₀⟫_ℝ := by
      intro p hp
      obtain ⟨hpχ, hplift⟩ := _root_.Distribution.dsupport_smulLeftCLM_subset_inter hχ_x_cd
        (curveWeightedLift hε hυ W) hp
      have hpW := (dsupport_curveWeightedLift_subset hε hυ W hplift).1
      have hp_fst_Kx : p.fst ∈ K_x := ball_subset_closedBall
        (hψ_x_supp (tsupport_comp_subset_preimage ψ_x (fstL 2 ℝ E ℝ).continuous hpχ))
      have hp_le : p.snd ≤ M_top :=
        le_csSup hSy_bdd.bddAbove (Set.mem_insert_of_mem _ ⟨p, ⟨hpW, hp_fst_Kx⟩, rfl⟩)
      have hin : ⟪p, v₀⟫_ℝ = -p.snd := by simp [v₀, WithLp.prod_inner_apply]
      linarith
    have hWloc_low : HasDirSupportLowerBound v₀ W_loc := ⟨-R_top - 1, ht_min⟩
    have hrest_eq : (_root_.Distribution.restrictCLM W_loc : 𝓓'(Cyl, ℂ)) =
        _root_.Distribution.restrictCLM (curveWeightedLift hε hυ W) := by
      ext φ
      rw [_root_.Distribution.restrictCLM_apply, _root_.Distribution.restrictCLM_apply,
        _root_.Distribution.smulLeftCLM_apply]
      refine _root_.Distribution.map_eq_map_of_eventuallyEq (curveWeightedLift hε hυ W)
        (mem_nhdsSet_iff_forall.mpr fun p _ ↦ ?_)
      let φ_top : 𝓓((⊤ : Opens (WithLp 2 (E × ℝ))), ℝ) := _root_.TestFunction.monoCLM ℝ φ
      by_cases hpφ : p ∈ tsupport (φ_top : WithLp 2 (E × ℝ) → ℝ)
      · have hpCyl : p ∈ Cyl :=
          φ.tsupport_subset ((show (φ_top : WithLp 2 (E × ℝ) → ℝ) = ⇑φ by
            ext z; simp [φ_top]) ▸ hpφ)
        filter_upwards [Cyl.isOpen.mem_nhds hpCyl] with q hq
        have hχq : χ_x q = 1 :=
          interior_subset (hψ_x_one (mem_closedBall_zero_iff.mpr (le_of_lt hq)))
        rw [_root_.TestFunction.smulLeftCLM_apply, hχq, one_smul]
      · filter_upwards [(isClosed_tsupport (φ_top : WithLp 2 (E × ℝ) → ℝ)).isOpen_compl.mem_nhds
            hpφ] with q hq
        rw [_root_.TestFunction.smulLeftCLM_apply]
        change χ_x q • φ_top q = φ_top q
        rw [image_eq_zero_of_notMem_tsupport hq, smul_zero]
    have hanti_rest :
        (_root_.Distribution.restrictCLM (dirAntiderivExt v₀ (curveWeightedLift hε hυ W)) :
          𝓓'(Cyl, ℂ)) = _root_.Distribution.restrictCLM (dirAntideriv v₀ W_loc) := by
      rw [← dirAntiderivExt_eq_dirAntideriv hWloc_low]
      exact (restrictCLM_dirAntiderivExt_eq_of_restrictCLM_eq hv_norm hCyl_inv
        (hasSmoothDirSupportLowerBound_curveWeightedLift hε hυ hW)
        hWloc_low.hasSmoothDirSupportLowerBound hrest_eq.symm)
    have hΦ_Cyl_supp : tsupport (Φ_top : WithLp 2 (E × ℝ) → ℝ) ⊆ Cyl := fun p hp ↦ by
      have hpΦ : p ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℝ) := by
        simpa [Φ_top, _root_.TestFunction.monoCLM] using hp
      have hp_norm : ‖p‖ ≤ R_Φ := by simpa [mem_closedBall_zero_iff] using hR_Φ hpΦ
      change ‖p.fst‖ < R_Φ' + 1
      exact ((hfst_le_norm p).trans (hp_norm.trans (le_max_left _ _))).trans_lt (by linarith)
    let Φ_Cyl : 𝓓(Cyl, ℝ) := ⟨Φ_top, Φ_top.contDiff, Φ_top.hasCompactSupport, hΦ_Cyl_supp⟩
    have hΦ_Cyl_mono :
        (_root_.TestFunction.monoCLM ℝ (n₂ := (⊤ : ℕ∞)) (Ω₂ := ⊤) Φ_Cyl) = Φ_top := by
      ext q; simp [Φ_Cyl]
    have h_ext_to_loc :
        (dirAntiderivExt v₀ (curveWeightedLift hε hυ W)) Φ_top =
          (dirAntideriv v₀ W_loc) Φ_top := by
      simpa [_root_.Distribution.restrictCLM_apply, hΦ_Cyl_mono] using
        congrArg (fun T : 𝓓'(Cyl, ℂ) ↦ T Φ_Cyl) hanti_rest
    have h_outside_RΦ (q : WithLp 2 (E × ℝ)) (hq : R_Φ' + 1 < ‖q.fst‖) (u : ℝ) :
        Φ_top (toLp 2 (q.fst, u)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hm' : toLp 2 (q.fst, u) ∈ tsupport (Φ : WithLp 2 (E × ℝ) → ℝ) := by
        simpa [Φ_top, _root_.TestFunction.monoCLM] using hm
      have hnb : ‖toLp 2 (q.fst, u)‖ ≤ R_Φ := by simpa [mem_closedBall_zero_iff] using hR_Φ hm'
      have h1 : ‖q.fst‖ ≤ ‖toLp 2 (q.fst, u)‖ := hfst_le_norm (toLp 2 (q.fst, u))
      linarith [le_max_left R_Φ 1]
    have h_dir_zero_of_gt (q : WithLp 2 (E × ℝ)) (hq : R_Φ' + 1 < ‖q.fst‖) :
        TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top q = 0 := by
      rw [TestFunction.dirAntiderivCLM_apply]
      have hortho_q (s : ℝ) : TauCeti.orthoProjPerp v₀ q + s • v₀ = toLp 2 (q.fst, -s) := by
        apply WithLp.ofLp_injective (p := 2)
        ext <;> simp [TauCeti.orthoProjPerp_apply, v₀, WithLp.prod_inner_apply]
      simp_rw [hortho_q, h_outside_RΦ q hq]
      simp
    have hχ_dir : _root_.TestFunction.smulLeftCLM hχ_x_cd
        (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top) =
        TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top := by
      ext q
      rw [_root_.TestFunction.smulLeftCLM_apply]
      by_cases hq : ‖q.fst‖ ≤ R_Φ' + 1
      · have hχq : χ_x q = 1 := interior_subset (hψ_x_one (mem_closedBall_zero_iff.mpr hq))
        rw [hχq, one_smul]
      · simp [h_dir_zero_of_gt q (not_le.mp hq)]
    change (dirAntiderivExt v₀ (curveWeightedLift hε hυ W)) Φ_top = W Ψ
    rw [h_ext_to_loc, dirAntideriv_apply_of_tsupport_subset_Iio hv_norm ht_min hψ₀ hψ₀_supp]
    change -(W_loc (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top)) = W Ψ
    dsimp only [W_loc]
    rw [_root_.Distribution.smulLeftCLM_apply, hχ_dir]
    change -(W (_root_.TestFunction.cutoffCLM
      ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
      (tsupport_curveWeightedCutoff_snd_sub_domain hε υ)
      (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top))) = W Ψ
    rw [← map_neg, ← sub_eq_zero, ← map_sub]
    let U_open : Set (WithLp 2 (E × ℝ)) := {p : WithLp 2 (E × ℝ) | p.snd < R_top}
    have hU_isOpen : IsOpen U_open :=
      isOpen_lt (sndL 2 ℝ E ℝ).continuous continuous_const
    refine _root_.Distribution.map_eq_zero_of_disjoint_dsupport W
      (disjoint_left.mpr fun p hpΔ hpW ↦ ?_)
    have h_tsupp_fst : tsupport (-_root_.TestFunction.cutoffCLM
        ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
        (tsupport_curveWeightedCutoff_snd_sub_domain hε υ)
        (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top) - Ψ) ⊆
        {q : WithLp 2 (E × ℝ) | ‖q.fst‖ ≤ R_Φ' + 1} := by
      refine closure_minimal (fun q hq ↦ ?_)
        (isClosed_le (fstL 2 ℝ E ℝ).continuous.norm continuous_const)
      by_contra hgt
      have hgt' : R_Φ' + 1 < ‖q.fst‖ := not_le.mp hgt
      apply hq
      have hF0 : F_int q = 0 := MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by
        simp [h_outside_RΦ q hgt' (q.snd - s)]
      have hΨ0 : Ψ q = 0 := by
        change η_y q.snd * curveWeightedCutoff hε υ q.snd * F_int q = 0
        rw [hF0, mul_zero]
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply,
        _root_.TestFunction.cutoffCLM_apply, h_dir_zero_of_gt q hgt', smul_zero, neg_zero, hΨ0,
        sub_zero]
    have hp_fst_Kx : p.fst ∈ K_x := by
      rw [mem_closedBall_zero_iff]
      exact (mem_ofPred_eq.mp (h_tsupp_fst hpΔ)).trans (by linarith)
    have hpU : p ∈ U_open := by
      have hp_le : p.snd ≤ M_top :=
        le_csSup hSy_bdd.bddAbove (Set.mem_insert_of_mem _ ⟨p, ⟨hpW, hp_fst_Kx⟩, rfl⟩)
      change p.snd < R_top
      dsimp [R_top]; linarith
    have hvanU : ∀ q ∈ U_open,
        (-_root_.TestFunction.cutoffCLM
          ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
          (tsupport_curveWeightedCutoff_snd_sub_domain hε υ)
          (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top) - Ψ) q = 0 := by
      intro q hq_hi
      change q.snd < R_top at hq_hi
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply,
        _root_.TestFunction.cutoffCLM_apply]
      change -(curveWeightedCutoff hε υ q.snd •
          (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top q)) -
          (η_y q.snd * curveWeightedCutoff hε υ q.snd * F_int q) = 0
      by_cases hq_lo : q.snd < -ε / 2
      · simp [curveWeightedCutoff_eq_zero_of_le hε υ hq_lo.le]
      · have hq_lo' : -ε / 2 ≤ q.snd := not_lt.mp hq_lo
        have hη1 : η_y q.snd = 1 := interior_subset (hη_y_one ⟨hq_lo', hq_hi.le⟩)
        have hF_q : F_int q = ∫ u in Set.Iio q.snd, Φ_top (toLp 2 (q.fst, u)) :=
          hF_eq q hq_hi.le
        have hdir_q : TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top q = -F_int q := by
          rw [TestFunction.dirAntiderivCLM_apply]
          have hinner_q : ⟪q, v₀⟫_ℝ = -q.snd := by
            simp [v₀, WithLp.prod_inner_apply]
          have hortho_q : ∀ s : ℝ,
              TauCeti.orthoProjPerp v₀ q + s • v₀ = toLp 2 (q.fst, -s) := fun s ↦ by
            apply WithLp.ofLp_injective (p := 2)
            ext <;> simp [TauCeti.orthoProjPerp_apply, v₀, WithLp.prod_inner_apply]
          rw [hinner_q]
          simp_rw [hortho_q]
          have hi_line : Integrable (fun r : ℝ ↦ Φ_top (toLp 2 (q.fst, -r))) volume := by
            have hcont_l : Continuous (fun r : ℝ ↦ Φ_top (toLp 2 (q.fst, -r))) :=
              Φ_top.continuous.comp
                ((prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                  (continuous_const.prodMk continuous_neg))
            obtain ⟨R_m, hR_m⟩ := Φ_top.hasCompactSupport.isBounded.subset_closedBall 0
            refine hcont_l.integrable_of_hasCompactSupport
              (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (max R_m 0)) fun r hr ↦ ?_)
            refine image_eq_zero_of_notMem_tsupport fun hm ↦ hr ?_
            have hb := hR_m hm
            rw [mem_closedBall_zero_iff] at hb ⊢
            have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (q.fst, -r))
            have hfst2 : ‖(toLp 2 (q.fst, -r)).fst‖ ^ 2 = ‖q.fst‖ ^ 2 := rfl
            have hsnd2 : ‖(toLp 2 (q.fst, -r)).snd‖ ^ 2 = |r| ^ 2 := by
              simp [Real.norm_eq_abs]
            rw [hfst2, hsnd2] at hsq
            have hsq' : |r| ^ 2 ≤ ‖toLp 2 (q.fst, -r)‖ ^ 2 := by
              nlinarith [sq_nonneg ‖q.fst‖]
            have habs_le : |r| ≤ ‖toLp 2 (q.fst, -r)‖ := by
              nlinarith [norm_nonneg (toLp 2 (q.fst, -r)), abs_nonneg r]
            exact (habs_le.trans hb).trans (le_max_left _ _)
          have hi_ψ : Integrable ψ₀ volume :=
            ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport
          have hI_ψ : ∫ s in Set.Iic (-q.snd), ψ₀ s = 1 := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦
              image_eq_zero_of_notMem_tsupport fun hm ↦ hs <|
                Set.mem_Iic.mpr (by linarith [Set.mem_Iio.mp (hψ₀_supp hm), hq_hi])), hψ₀]
          rw [integral_sub hi_line.integrableOn (hi_ψ.integrableOn.smul_const _),
            integral_smul_const, hI_ψ, one_smul]
          have hsplit : (∫ r : ℝ, Φ_top (toLp 2 (q.fst, -r))) =
              (∫ s in Set.Iic (-q.snd), Φ_top (toLp 2 (q.fst, -s))) +
                ∫ s in Set.Ioi (-q.snd), Φ_top (toLp 2 (q.fst, -s)) := by
            rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hi_line.integrableOn hi_line.integrableOn, Set.Iic_union_Ioi,
              setIntegral_univ]
          have hneg_u : (∫ s in Set.Ioi (-q.snd), Φ_top (toLp 2 (q.fst, -s))) =
              ∫ u in Set.Iio q.snd, Φ_top (toLp 2 (q.fst, u)) := by
            have himg : (fun s : ℝ ↦ -s) '' Set.Ioi (-q.snd) = Set.Iio q.snd := by
              ext u; simp only [mem_image, mem_Ioi, mem_Iio]; constructor
              · rintro ⟨s, hs, rfl⟩; linarith
              · intro hu; exact ⟨-u, by linarith, by ring⟩
            rw [← himg]
            have hmp : MeasurePreserving (fun s : ℝ ↦ -s) volume volume :=
              Measure.measurePreserving_neg volume
            rw [hmp.setIntegral_image_emb (Homeomorph.neg ℝ).measurableEmbedding
              (fun u ↦ Φ_top (toLp 2 (q.fst, u))) (Set.Ioi (-q.snd))]
          rw [hsplit, hneg_u, hF_q]; ring
        rw [hη1, one_mul, hdir_q, smul_eq_mul]
        ring
    have hsub_disj : tsupport (-_root_.TestFunction.cutoffCLM
        ((contDiff_curveWeightedCutoff hε hυ).comp (sndL 2 ℝ E ℝ).contDiff)
        (tsupport_curveWeightedCutoff_snd_sub_domain hε υ)
        (TestFunction.dirAntiderivCLM hv_norm hψ₀ Φ_top) - Ψ) ⊆
        U_openᶜ :=
      closure_minimal (fun q hq hqU ↦ hq (hvanU q hqU)) hU_isOpen.isClosed_compl
    exact hsub_disj hpΔ hpU

/-! ### 5. Non-Vacuity Witness on `ℝ²` -/

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for `ε = 1`, the curved parabola
`γ(t) = t • e₀ + t² • e₁` (`γ(0) = 0`, `γ'(t) ≠ 0`), unit weight `υ = 1`, and Dirac delta `w = δ₀`
satisfy all hypotheses of `waveFrontSet_curveConvIntegral_diff_subset` jointly (`w ≠ 0`,
`curvePullback 1 hγ w ≠ 0`, `HasBoundedSecondCoordSupport (curvePullback 1 hγ w)`), while the
weighted lift `curveWeightedLift` satisfies `HasSmoothDirSupportLowerBound` along `(0, -1)`
yet fails the uniform bound `HasDirSupportLowerBound`. -/
theorem exists_nonvacuous_curveConvIntegral_parabola_delta :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let γ : ℝ → E₂ :=
      fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) + (t ^ 2) • EuclideanSpace.single 1 (1 : ℝ)
    let w : 𝓓'((⊤ : Opens E₂), ℂ) := _root_.Distribution.mapCLM Complex.ofRealCLM
      (_root_.Distribution.delta (0 : E₂) : 𝓓'((⊤ : Opens E₂), ℝ))
    ∃ (hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-1 : ℝ)))
      (hυ : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (-1 : ℝ))),
      (0 : ℝ) < 1 ∧ γ 0 = 0 ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
        IsCompact (_root_.Distribution.dsupport w) ∧ w ≠ 0 ∧
        curvePullback 1 hγ w ≠ 0 ∧
        HasBoundedSecondCoordSupport (curvePullback 1 hγ w) ∧
        HasSmoothDirSupportLowerBound (toLp 2 ((0 : E₂), (-1 : ℝ)))
          (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)) ∧
        ¬HasDirSupportLowerBound (toLp 2 ((0 : E₂), (-1 : ℝ)))
          (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)) := by
  intro E₂ γ w
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℝ)
  have horth_e := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have he₀_norm : ‖e₀‖ = 1 := horth_e.norm_eq_one 0
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := horth_e.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
  have hγ : ContDiffOn ℝ ∞ γ (Set.Ioi (-1 : ℝ)) := hγ_cd.contDiffOn
  have hυ : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (-1 : ℝ)) := contDiffOn_const
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hderiv (t : ℝ) : deriv γ t ≠ 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • e₀) ((1 : ℝ) • e₀) t :=
      (hasDerivAt_id t).smul_const e₀
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • e₁) ((2 * t) • e₁) t := by
      simpa using ((hasDerivAt_pow 2 t).smul_const e₁)
    have hd : HasDerivAt γ (e₀ + (2 * t) • e₁) t := by
      have h12 : HasDerivAt (fun s : ℝ ↦ s • e₀ + (s ^ 2) • e₁) ((1 : ℝ) • e₀ + (2 * t) • e₁) t :=
        h1.add h2
      simpa only [one_smul] using h12
    intro h0
    have he := congrArg (fun v : E₂ ↦ ⟪v, e₀⟫_ℝ) (hd.deriv.symm.trans h0)
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, he₁₀,
      inner_zero_left] at he
    linarith
  have hdsupp_w : _root_.Distribution.dsupport w ⊆ {0} := by
    intro x hx
    by_contra hx0
    refine (_root_.Distribution.notMem_dsupport_iff x).mpr
      ⟨({0} : Set E₂)ᶜ, fun φ hφ ↦ ?_, isClosed_singleton.isOpen_compl, hx0⟩ hx
    dsimp [w]
    rw [_root_.Distribution.delta_apply]
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm rfl]
  have hw_cpt : IsCompact (_root_.Distribution.dsupport w) :=
    isCompact_singleton.of_isClosed_subset _root_.Distribution.isClosed_dsupport hdsupp_w
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hwf_w0 : ((0 : E₂), e₀) ∈ w.waveFrontSet := by
    dsimp [w]
    rw [_root_.Distribution.waveFrontSet_delta (trivial : (0 : E₂) ∈ (⊤ : Opens E₂))]
    exact ⟨rfl, he₀_ne⟩
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h0 := hwf_w0
    rw [h, _root_.Distribution.waveFrontSet_zero] at h0
    exact h0
  have hwf_curve (y : ℝ) (hy : -1 < y) :
      (toLp 2 (γ y, y), toLp 2 (e₀, -⟪deriv γ y, e₀⟫_ℝ)) ∈
        (curvePullback 1 hγ w).waveFrontSet := by
    rw [waveFrontSet_curvePullback_eq hγ w, mem_cotangentPullback_curveShift_iff hγ]
    refine ⟨mem_curveDomain.mpr hy, ?_, rfl⟩
    simpa using hwf_w0
  have hpb_ne : curvePullback 1 hγ w ≠ 0 := fun h ↦ by
    have h0 := hwf_curve 0 (by norm_num)
    rw [h, _root_.Distribution.waveFrontSet_zero] at h0
    exact h0
  have hdsupp_pb_sub :
      _root_.Distribution.dsupport (curvePullback 1 hγ w) ⊆
        {p : WithLp 2 (E₂ × ℝ) | -1 ≤ p.snd ∧ p.fst = γ p.snd} := by
    let S : Set (WithLp 2 (E₂ × ℝ)) := {p : WithLp 2 (E₂ × ℝ) | -1 ≤ p.snd ∧ p.fst = γ p.snd}
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const (sndL 2 ℝ E₂ ℝ).continuous).inter
        (isClosed_eq (fstL 2 ℝ E₂ ℝ).continuous
          (hγ_cd.continuous.comp (sndL 2 ℝ E₂ ℝ).continuous))
    intro p hp
    by_contra hpS
    refine (_root_.Distribution.notMem_dsupport_iff p).mpr ⟨Sᶜ, fun φ hφ ↦ ?_,
      hS_closed.isOpen_compl, hpS⟩ hp
    have hφ_zero (y : ℝ) : φ (toLp 2 (γ y, y)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hy_dom : -1 < y := mem_curveDomain.mp (φ.tsupport_subset hm)
      exact hφ hm ⟨hy_dom.le, rfl⟩
    have hc := complexPairing_curvePullback_eq hγ w
      (_root_.TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
    rw [_root_.Distribution.complexPairing_postcompCLM_ofRealCLM] at hc
    have hw_zero :
        w.complexPairing (curveAvgTestFunction hγ
          (_root_.TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)) = 0 := by
      have havg0 : curveAvgTestFunction hγ
          (_root_.TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) 0 = 0 := by
        rw [curveAvgTestFunction_apply]
        have hzero_y : (fun y : ℝ ↦
            (_root_.TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
              (toLp 2 (0 + γ y, y))) = fun _ ↦ 0 := by
          ext y
          simp [_root_.TestFunction.postcompCLM_apply, hφ_zero y]
        rw [hzero_y, integral_zero]
      rw [_root_.Distribution.complexPairing_apply]
      dsimp only [w]
      rw [_root_.Distribution.mapCLM_apply, _root_.Distribution.mapCLM_apply,
        _root_.Distribution.delta_apply, _root_.Distribution.delta_apply]
      simp [havg0]
    rw [hw_zero] at hc
    exact hc
  have hW : HasBoundedSecondCoordSupport (curvePullback 1 hγ w) := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, ?_⟩
    rintro _ ⟨p, ⟨hpW, hpK⟩, rfl⟩
    obtain ⟨-, hp_eq⟩ := hdsupp_pb_sub hpW
    have hp0 : ⟪γ p.snd, e₀⟫_ℝ = p.snd := by
      change ⟪p.snd • e₀ + (p.snd ^ 2) • e₁, e₀⟫_ℝ = p.snd
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₀_norm, he₁₀]
      ring
    have hnorm0 : ‖p.snd‖ ≤ ‖γ p.snd‖ := by
      simpa [Real.norm_eq_abs, hp0, he₀_norm] using abs_real_inner_le_norm (γ p.snd) e₀
    have hnorm_fst : ‖p.fst‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hpK
    rw [← hp_eq] at hnorm0
    exact hnorm0.trans (hnorm_fst.trans (le_max_left R 0))
  have hsmooth := hasSmoothDirSupportLowerBound_curveWeightedLift one_pos hυ hW
  have hnot_low : ¬HasDirSupportLowerBound (toLp 2 ((0 : E₂), (-1 : ℝ)))
      (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)) := by
    rintro ⟨B, hB⟩
    let y : ℝ := |B| + 1
    have hy_q : toLp 2 (γ y, y) ∈ curveQuarterDomain (E := E₂) 1 := by
      rw [mem_curveQuarterDomain]; dsimp [y]; linarith [abs_nonneg B]
    have hrest_one :
        (_root_.Distribution.restrictCLM
          (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)) :
          𝓓'(curveQuarterDomain (E := E₂) 1, ℂ)) =
          _root_.Distribution.restrictCLM (curvePullback 1 hγ w) := by
      ext φ
      rw [_root_.Distribution.restrictCLM_apply, _root_.Distribution.restrictCLM_apply]
      change (curvePullback 1 hγ w) (_root_.TestFunction.cutoffCLM
        ((contDiff_curveWeightedCutoff one_pos hυ).comp (sndL 2 ℝ E₂ ℝ).contDiff)
        (tsupport_curveWeightedCutoff_snd_sub_domain one_pos (fun _ ↦ 1))
        (_root_.TestFunction.monoCLM ℝ φ)) =
        (curvePullback 1 hγ w) (_root_.TestFunction.monoCLM ℝ φ)
      congr 1
      ext p
      simp only [_root_.TestFunction.cutoffCLM_apply, _root_.TestFunction.monoCLM_apply,
        le_top, curveQuarterDomain_le_curveDomain one_pos, and_self, ↓reduceIte,
        Function.comp_apply, sndL_apply]
      by_cases hp : p ∈ tsupport (φ : WithLp 2 (E₂ × ℝ) → ℝ)
      · have hp2 : (-1 : ℝ) / 4 ≤ p.snd :=
          le_of_lt (mem_curveQuarterDomain.mp (φ.tsupport_subset hp))
        rw [curveWeightedCutoff_eq_of_ge one_pos (fun _ ↦ 1) hp2, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    have hwf_lift :
        (toLp 2 (γ y, y), toLp 2 (e₀, -⟪deriv γ y, e₀⟫_ℝ)) ∈
          (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)).waveFrontSet := by
      have hmem_res :
          (toLp 2 (γ y, y), toLp 2 (e₀, -⟪deriv γ y, e₀⟫_ℝ)) ∈
            (_root_.Distribution.restrictCLM (curvePullback 1 hγ w) :
              𝓓'(curveQuarterDomain (E := E₂) 1, ℂ)).waveFrontSet := by
        rw [_root_.Distribution.waveFrontSet_restrictCLM
          (curveQuarterDomain_le_curveDomain one_pos)]
        exact ⟨hwf_curve y (by dsimp [y]; linarith [abs_nonneg B]), hy_q, trivial⟩
      rw [← hrest_one, _root_.Distribution.waveFrontSet_restrictCLM
        (le_top : curveQuarterDomain (E := E₂) 1 ≤ ⊤)] at hmem_res
      exact hmem_res.1
    have hmem_supp : toLp 2 (γ y, y) ∈
        _root_.Distribution.dsupport (curveWeightedLift one_pos hυ (curvePullback 1 hγ w)) :=
      (_root_.Distribution.waveFrontSet_subset_dsupport _ hwf_lift).1
    have hle := hB _ hmem_supp
    have hin : ⟪toLp 2 (γ y, y), toLp 2 ((0 : E₂), (-1 : ℝ))⟫_ℝ = -y := by
      simp [WithLp.prod_inner_apply]
    rw [hin] at hle
    dsimp [y] at hle
    linarith [neg_abs_le B]
  exact ⟨hγ, hυ, one_pos, hγ0, hderiv, hw_cpt, hw_ne, hpb_ne, hW, hsmooth, hnot_low⟩

end CurveConvIntegral
end Distribution
end Papers.arxiv_1507_06704
end
