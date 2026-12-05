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

public import PaperLib.Analysis.Microlocal.VariableElliptic
public import Papers.arxiv_1507_06704.Antiderivative
public import Papers.arxiv_1507_06704.Symmetry

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization

/-!
# Propagation of Singularities for the Distributional Directional Antiderivative

Let `E` be a finite-dimensional real inner product space and `v : E` a unit vector (`‖v‖ = 1`).
This module completes the microlocal propagation theory of the distributional directional
antiderivative `Distribution.dirAntideriv v` in Section 1 of Brian Sherson,
*Wavefront sets of convolutions of distributions with (weighted) line integral distributions*
(`arXiv:1507.06704v1`):

1. **Even reflection symmetry and compact support of `ℐ_v w⋆`**: directional differentiation
   intertwines hyperplane reflection with a sign flip (`lineDerivOp_hyperplaneReflectDist`),
   yielding even reflection symmetry (`hyperplaneReflectDist_dirAntideriv_oddSymmExt`), compact
   distributional support (`isCompact_dsupport_dirAntideriv_oddSymmExt`), and lower-half-space
   agreement (`restrictCLM_dirAntideriv_oddSymmExt_openHalfSpaceLt`).
2. **Conormal wavefront bound and global fiber exclusion**: combining the directional-derivative
   non-characteristic regularity bound `waveFrontSet_subset_lineDerivOp_union_orthogonal` with
   `∂_{v} (dirAntideriv v w) = w` gives `waveFrontSet_dirAntideriv_subset_union_orthogonal`, while
   combining odd symmetrization with `waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd`
   yields the main global fiber-omission theorem
   `waveFrontSet_dirAntideriv_inter_singleton_eq_empty_of_isCompact`.
3. **Propagation on `(-v)`-invariant open sets, forward rays, and finite translation slabs**:
   cutoff localization on backward-invariant tubes upgrades global fiber omission to arbitrary
   `(-v)`-invariant open sets `U` under `HasDirSupportLowerBound v w` without requiring global
   compactness of `dsupport w` (`waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty`),
   implies closedness of the forward-ray sweep `⋃_{(x, η₀) ∈ WF(w)} R_v(x)` and exact ray
   propagation `waveFrontSet_dirAntideriv_subset`, and yields finite-slab propagation across
   `⋃ t ∈ [0, t₁], (U₀ + t • v)` (`waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty`).

## Main declarations

* `TestFunction.lineDerivOp_hyperplaneReflectCLM`, `Distribution.lineDerivOp_hyperplaneReflectDist`,
  `Distribution.lineDerivOp_smulLeftCLM`: directional derivative reflection intertwining and
  distributional Leibniz rule for smooth real multipliers.
* `Distribution.hyperplaneReflectDist_dirAntideriv_of_odd`,
  `Distribution.isCompact_dsupport_dirAntideriv_of_odd`,
  `Distribution.hyperplaneReflectDist_dirAntideriv_oddSymmExt`,
  `Distribution.isCompact_dsupport_dirAntideriv_oddSymmExt`,
  `Distribution.restrictCLM_dirAntideriv_oddSymmExt_openHalfSpaceLt`: even reflection symmetry,
  compact support, and lower-half-space restriction of `dirAntideriv v (oddSymmExt v t₀ w)`.
* `Distribution.waveFrontSet_dirAntideriv_subset_union_orthogonal`,
  `Distribution.waveFrontSet_dirAntideriv_inter_singleton_eq_empty_of_isCompact`: conormal
  wavefront bound and global orthogonal-covector exclusion for `dirAntideriv v w`.
* `Distribution.waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty`,
  `Distribution.waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty_of_isCompact`: propagation
  of microlocal smoothness on open sets invariant under translation by `-v`.
* `Distribution.forwardRay`, `Distribution.isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound`,
  `Distribution.waveFrontSet_dirAntideriv_subset_closure`,
  `Distribution.waveFrontSet_dirAntideriv_subset`,
  `Distribution.waveFrontSet_dirAntideriv_subset_of_isCompact`,
  `Distribution.waveFrontSet_dirAntideriv_diff_subset`: forward rays `R_v(x)` and propagation of
  singularities of `dirAntideriv v w` along rays.
* `Distribution.waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty`,
  `Distribution.waveFrontSet_dirAntideriv_inter_iUnion_eq_empty_of_isCompact`: propagation of
  microlocal smoothness across finite translation slabs `⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀`.

## Source correspondence

* `dist-directional-antiderivative.tex` (`arXiv:1507.06704v1`):
  * `\label{thm:symmetry}` (`dirAntideriv` items, lines 176–208):
    `Distribution.hyperplaneReflectDist_dirAntideriv_oddSymmExt`,
    `Distribution.isCompact_dsupport_dirAntideriv_oddSymmExt`,
    `Distribution.restrictCLM_dirAntideriv_oddSymmExt_openHalfSpaceLt`.
  * `\label{thm:microlocal}` and `\label{eq:xavierresult}` (lines 212–234, 394–396; general
    variable-coefficient non-characteristic regularity re-exported from
    `Distribution.waveFrontSet_subset_varDiffOp_union_charSet` and
    `Distribution.waveFrontSet_subset_lineDerivOp_union_orthogonal`):
    `Distribution.waveFrontSet_dirAntideriv_subset_union_orthogonal`,
    `Distribution.waveFrontSet_dirAntideriv_subset_union_orthogonal_of_isCompact`.
  * `\label{thm:mainresult}` (lines 239–324):
    `Distribution.waveFrontSet_dirAntideriv_inter_singleton_eq_empty_of_isCompact`.
  * `\label{thm:propagation1}` and `\label{eq:cond}` (lines 336–374):
    `Distribution.waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty`,
    `Distribution.waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty_of_isCompact`.
  * `\label{thm:propagation-ray}`, `\label{eq:ray}`, and `\label{eq:propagation}` (lines 375–423):
    `Distribution.forwardRay`,
    `Distribution.isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound`,
    `Distribution.isClosed_biUnion_forwardRay_of_isCompact`,
    `Distribution.waveFrontSet_dirAntideriv_subset_closure`,
    `Distribution.waveFrontSet_dirAntideriv_subset`,
    `Distribution.waveFrontSet_dirAntideriv_subset_of_isCompact`,
    `Distribution.waveFrontSet_dirAntideriv_diff_subset`.
  * Finite-slab propagation proposition (lines 431–503, where line 435 writes `$U_t = U + t\vec{v}$`
    as a typographical slip for `$U_t = U_0 + t\vec{v}$`, cf. lines 438 and 457, generalized here
    from bounded `U₀` and `0 < t₁` to arbitrary open `U₀` and `0 ≤ t₁`):
    `Distribution.lineDerivOp_smulLeftCLM`,
    `Distribution.waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty`,
    `Distribution.waveFrontSet_dirAntideriv_inter_iUnion_eq_empty_of_isCompact`.
-/

public section
noncomputable section
namespace Papers.arxiv_1507_06704
open Complex Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open _root_.TestFunction hiding smulLeftCLM smulLeftCLM_apply smulLeftOnCLM
open _root_.Distribution
open scoped ContDiff Distributions InnerProductSpace Topology

/-! ### 1. Reflection Intertwining and Distributional Leibniz Rule -/

namespace TestFunction

section ReflectLineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional differentiation along a unit normal `v` anti-commutes with pullback along the
hyperplane reflection `Distribution.hyperplaneReflect v t₀`. -/
theorem lineDerivOp_hyperplaneReflectCLM {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (φ : 𝓓((⊤ : Opens E), F)) :
    ∂_{v} (hyperplaneReflectCLM hv t₀ φ) = -hyperplaneReflectCLM hv t₀ (∂_{v} φ) := by
  ext x
  rw [lineDerivOp_apply, neg_apply, hyperplaneReflectCLM_apply, lineDerivOp_apply_eq_fderiv]
  let z : E := Distribution.hyperplaneReflect v t₀ x
  have hpath (h : ℝ) :
      Distribution.hyperplaneReflect v t₀ (x + h • v) = z - h • v := by
    dsimp only [z]
    rw [Distribution.hyperplaneReflect_apply, Distribution.hyperplaneReflect_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    module
  have hderiv :
      HasDerivAt (fun h : ℝ ↦ hyperplaneReflectCLM hv t₀ φ (x + h • v))
        (-(fderiv ℝ φ z v)) 0 := by
    simp only [hyperplaneReflectCLM_apply, hpath]
    have hlin : HasDerivAt (fun h : ℝ ↦ z - h • v) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub z
    have hz0 : z - (0 : ℝ) • v = z := by simp
    have hφ_fd : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) z) (z - (0 : ℝ) • v) := by
      rw [hz0]
      exact (φ.contDiff.differentiable (by simp) z).hasFDerivAt
    have hcomp := hφ_fd.comp_hasDerivAt (0 : ℝ) hlin
    simpa only [Function.comp_def, map_neg] using hcomp
  exact hderiv.deriv

end ReflectLineDeriv

end TestFunction

namespace Distribution

section ReflectAndLeibniz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional differentiation along a unit normal `v` anti-commutes with distributional
hyperplane reflection `hyperplaneReflectDist v t₀`. -/
theorem lineDerivOp_hyperplaneReflectDist {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    (u : 𝓓'((⊤ : Opens E), ℂ)) :
    ∂_{v} (hyperplaneReflectDist v t₀ u) = -hyperplaneReflectDist v t₀ (∂_{v} u) := by
  ext φ
  rw [lineDerivOp_apply_apply, neg_apply, hyperplaneReflectDist_apply hv,
    hyperplaneReflectDist_apply hv, lineDerivOp_apply_apply,
    TestFunction.lineDerivOp_hyperplaneReflectCLM hv t₀ φ]
  simp only [map_neg, neg_neg]

end ReflectAndLeibniz

section LeibnizRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distributional Leibniz rule for the directional derivative `∂_{v}` of a smooth real multiple
`smulLeftCLM hψ u` on `𝓓'(Ω, ℂ)`. -/
theorem lineDerivOp_smulLeftCLM {Ω : Opens E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : E)
    (u : 𝓓'(Ω, ℂ)) :
    ∂_{v} (smulLeftCLM hψ u) =
      smulLeftCLM (g := fun x : E ↦ fderiv ℝ ψ x v)
        ((contDiff_infty_iff_fderiv.mp hψ).2.clm_apply (contDiff_const (c := v))) u +
        smulLeftCLM hψ (∂_{v} u) := by
  let hdψ : ContDiff ℝ ∞ (fun x : E ↦ fderiv ℝ ψ x v) :=
    (contDiff_infty_iff_fderiv.mp hψ).2.clm_apply (contDiff_const (c := v))
  ext φ
  rw [lineDerivOp_apply_apply, smulLeftCLM_apply, add_apply, smulLeftCLM_apply,
    smulLeftCLM_apply, lineDerivOp_apply_apply, ← map_add]
  congr 1
  ext x
  simp only [neg_apply, add_apply, TestFunction.smulLeftCLM_apply, TestFunction.lineDerivOp_apply]
  have hprod := TestFunction.lineDeriv_fun_smul_of_differentiableOn
    (hψ.differentiable (by simp)).differentiableOn φ x v
  have hcoe : (fun y : E ↦ ψ y • φ y) = ⇑(TestFunction.smulLeftCLM hψ φ) := by ext y; simp
  rw [hcoe] at hprod
  simp only [smul_eq_mul] at hprod ⊢
  linarith

end LeibnizRule

/-! ### 2. Even Symmetry and Compact Support of `dirAntideriv v (oddSymmExt v t₀ w)` -/

section OddSymmAntideriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma dsupport_dirAntideriv_bounds_of_odd {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w₀ : 𝓓'((⊤ : Opens E), ℂ)} (hw₀ : IsCompact (dsupport w₀))
    (hodd : hyperplaneReflectDist v t₀ w₀ = -w₀) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ dsupport (dirAntideriv v w₀), t₀ - R ≤ ⟪x, v⟫_ℝ ∧ ⟪x, v⟫_ℝ ≤ t₀ + R) ∧
      (∀ x ∈ dsupport (dirAntideriv v w₀), ‖TauCeti.orthoProjPerp v x‖ ≤ R) := by
  obtain ⟨R₀, hR₀⟩ := hw₀.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + |t₀| + 1
  have hR_pos : 0 < R := by positivity
  have hw₀_norm (y : E) (hy : y ∈ dsupport w₀) : ‖y‖ < R ∧ |⟪y, v⟫_ℝ - t₀| < R := by
    have hyR₀ : ‖y‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hy
    have hin : |⟪y, v⟫_ℝ| ≤ ‖y‖ := by simpa [hv] using abs_real_inner_le_norm y v
    have h1 : ‖y‖ < R := by dsimp [R]; linarith [le_max_left R₀ 0, abs_nonneg t₀]
    have h2 : |⟪y, v⟫_ℝ - t₀| ≤ |⟪y, v⟫_ℝ| + |t₀| := abs_sub _ _
    exact ⟨h1, by dsimp [R]; linarith [le_max_left R₀ 0]⟩
  have ht_min : ∀ y ∈ dsupport w₀, t₀ - R ≤ ⟪y, v⟫_ℝ := fun y hy ↦ by
    linarith [(abs_lt.mp (hw₀_norm y hy).2).1]
  have hlower : ∀ x ∈ dsupport (dirAntideriv v w₀), t₀ - R ≤ ⟪x, v⟫_ℝ :=
    fun x hx ↦ dsupport_dirAntideriv_subset_Ici hv ht_min hx
  -- Vanishing of `dirAntideriv v w₀` on `{x | t₀ + R < ⟪x, v⟫_ℝ}` via odd symmetry on the strip
  have hvan_upper : IsVanishingOn (dirAntideriv v w₀) {x : E | t₀ + R < ⟪x, v⟫_ℝ} := by
    intro φ hφ
    obtain ⟨ψ₀, hψ₀, hsupp₀⟩ := exists_unitIntegral_testFunction_Iio (t₀ - R)
    rw [dirAntideriv_apply_of_tsupport_subset_Iio hv ht_min hψ₀ hsupp₀, neg_eq_zero]
    let Ψ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.dirAntiderivCLM hv hψ₀ φ
    let S : Set E := {y : E | t₀ - R < ⟪y, v⟫_ℝ ∧ ⟪y, v⟫_ℝ < t₀ + R}
    have hS_open : IsOpen S :=
      (isOpen_lt continuous_const (continuous_id.inner (𝕜 := ℝ) continuous_const)).inter
        (isOpen_lt (continuous_id.inner (𝕜 := ℝ) continuous_const) continuous_const)
    have hS_supp : dsupport w₀ ⊆ S := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := abs_lt.mp (hw₀_norm y hy).2; exact ⟨by linarith, by linarith⟩
    have hΨ_strip (y : E) (hy : y ∈ S) :
        Ψ y = -∫ r : ℝ, φ (TauCeti.orthoProjPerp v y + r • v) := by
      dsimp only [Ψ]; rw [TestFunction.dirAntiderivCLM_apply]
      let c : ℝ := ∫ r : ℝ, φ (TauCeti.orthoProjPerp v y + r • v)
      have hφ_zero (s : ℝ) (hs : s ∈ Set.Iic ⟪y, v⟫_ℝ) :
          φ (TauCeti.orthoProjPerp v y + s • v) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hin_gt : t₀ + R < ⟪TauCeti.orthoProjPerp v y + s • v, v⟫_ℝ := hφ hmem
        rw [inner_add_left, real_inner_smul_left, TauCeti.inner_orthoProjPerp_self hv,
          real_inner_self_eq_norm_sq, hv] at hin_gt
        simp only [one_pow, mul_one, zero_add] at hin_gt
        linarith [mem_Iic.mp hs, hy.2]
      have hcongr : EqOn
          (fun s : ℝ ↦ φ (TauCeti.orthoProjPerp v y + s • v) - ψ₀ s • c)
          (fun s : ℝ ↦ -(ψ₀ s • c)) (Set.Iic ⟪y, v⟫_ℝ) := fun s hs ↦ by
        dsimp only; rw [hφ_zero s hs, zero_sub]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          have hs_gt : t₀ - R < s := hy.1.trans (not_le.mp hs)
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp₀ hm).not_ge hs_gt.le],
        integral_neg, integral_smul_const, hψ₀, one_smul]
    have hev : (TestFunction.hyperplaneReflectCLM hv t₀ Ψ : E → ℝ) =ᶠ[𝓝ˢ (dsupport w₀)] Ψ := by
      refine Filter.eventually_of_mem (hS_open.mem_nhdsSet.mpr hS_supp) fun y hy ↦ ?_
      have hy_refl : hyperplaneReflect v t₀ y ∈ S := by
        rw [mem_ofPred_eq, inner_hyperplaneReflect_right hv]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [TestFunction.hyperplaneReflectCLM_apply, hΨ_strip _ hy_refl, hΨ_strip _ hy,
        orthoProjPerp_hyperplaneReflect hv]
    have heq₁ : w₀ (TestFunction.hyperplaneReflectCLM hv t₀ Ψ) = w₀ Ψ :=
      map_eq_map_of_eventuallyEq w₀ hev
    have heq₂ : w₀ (TestFunction.hyperplaneReflectCLM hv t₀ Ψ) = -w₀ Ψ := by
      rw [← hyperplaneReflectDist_apply hv t₀ w₀ Ψ, hodd, neg_apply]
    linear_combination (2⁻¹ : ℂ) * (heq₁.symm.trans heq₂)
  have hupper : ∀ x ∈ dsupport (dirAntideriv v w₀), ⟪x, v⟫_ℝ ≤ t₀ + R := by
    intro x hx; by_contra hgt
    exact (hvan_upper.disjoint_dsupport
      (isOpen_lt continuous_const (continuous_id.inner (𝕜 := ℝ) continuous_const))).le_bot
      ⟨not_le.mp hgt, hx⟩
  -- Transverse support bound via `(-v)`-invariance of `{x | R < ‖orthoProjPerp v x‖}`
  have hcont_perp : Continuous (TauCeti.orthoProjPerp v) := by
    have hcoe : TauCeti.orthoProjPerp v = ⇑(TauCeti.orthoProjPerpCLM v) :=
      funext fun z ↦ (TauCeti.orthoProjPerpCLM_apply v z).symm
    rw [hcoe]; exact (TauCeti.orthoProjPerpCLM v).continuous
  let U_perp : Opens E := ⟨{x : E | R < ‖TauCeti.orthoProjPerp v x‖},
    isOpen_lt continuous_const (continuous_norm.comp hcont_perp)⟩
  have hU_perp_inv (x : E) (hx : x ∈ U_perp) (t : ℝ) (_ : 0 ≤ t) : x - t • v ∈ U_perp := by
    have heq : x - t • v = x + (-t) • v := by module
    change R < ‖TauCeti.orthoProjPerp v (x - t • v)‖
    rw [heq, TauCeti.orthoProjPerp_add_smul hv]; exact hx
  have hvan_w₀_perp : IsVanishingOn w₀ U_perp := by
    rw [isVanishingOn_iff_disjoint_dsupport w₀ U_perp.isOpen]
    refine disjoint_left.mpr fun y hyU hyw₀ ↦ ?_
    have horth : ⟪TauCeti.orthoProjPerp v y, ⟪y, v⟫_ℝ • v⟫_ℝ = 0 := by
      rw [real_inner_smul_right, TauCeti.inner_orthoProjPerp_self hv, mul_zero]
    have hsq : ‖y‖ ^ 2 = ‖TauCeti.orthoProjPerp v y‖ ^ 2 + ‖⟪y, v⟫_ℝ • v‖ ^ 2 := by
      conv_lhs => rw [show y = TauCeti.orthoProjPerp v y + ⟪y, v⟫_ℝ • v by
        simp [TauCeti.orthoProjPerp_apply]]
      rw [norm_add_sq_real, horth]; ring
    have hle : ‖TauCeti.orthoProjPerp v y‖ ≤ ‖y‖ := by
      nlinarith [sq_nonneg ‖⟪y, v⟫_ℝ • v‖, norm_nonneg (TauCeti.orthoProjPerp v y), norm_nonneg y]
    have hyR : R < ‖TauCeti.orthoProjPerp v y‖ := hyU
    linarith [(hw₀_norm y hyw₀).1]
  have hvan_anti_perp : IsVanishingOn (dirAntideriv v w₀) U_perp :=
    isVanishingOn_dirAntideriv_of_isVanishingOn hv hU_perp_inv
      (hasDirSupportLowerBound_of_isCompact hw₀ v) hvan_w₀_perp
  have hperp : ∀ x ∈ dsupport (dirAntideriv v w₀), ‖TauCeti.orthoProjPerp v x‖ ≤ R := by
    intro x hx; by_contra hgt
    exact (hvan_anti_perp.disjoint_dsupport U_perp.isOpen).le_bot ⟨not_le.mp hgt, hx⟩
  exact ⟨R, hR_pos, fun x hx ↦ ⟨hlower x hx, hupper x hx⟩, hperp⟩

/-- If `w₀` is compactly supported and odd across `{x : E | ⟪x, v⟫_ℝ = t₀}` (`‖v‖ = 1`), then its
directional antiderivative `dirAntideriv v w₀` is even across `{x : E | ⟪x, v⟫_ℝ = t₀}`. -/
theorem hyperplaneReflectDist_dirAntideriv_of_odd {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w₀ : 𝓓'((⊤ : Opens E), ℂ)} (hw₀ : IsCompact (dsupport w₀))
    (hodd : hyperplaneReflectDist v t₀ w₀ = -w₀) :
    hyperplaneReflectDist v t₀ (dirAntideriv v w₀) = dirAntideriv v w₀ := by
  obtain ⟨R, _, hlong, _⟩ := dsupport_dirAntideriv_bounds_of_odd hv hw₀ hodd
  have hlow_refl : HasDirSupportLowerBound v
      (hyperplaneReflectDist v t₀ (dirAntideriv v w₀)) := by
    refine hasDirSupportLowerBound_iff.mpr ⟨t₀ - R, fun x hx ↦ ?_⟩
    rw [dsupport_hyperplaneReflectDist hv, mem_preimage] at hx
    have hup := (hlong _ hx).2; rw [inner_hyperplaneReflect_right hv] at hup; linarith
  calc hyperplaneReflectDist v t₀ (dirAntideriv v w₀)
      = dirAntideriv v (∂_{v} (hyperplaneReflectDist v t₀ (dirAntideriv v w₀))) :=
        (dirAntideriv_lineDerivOp hv hlow_refl).symm
    _ = dirAntideriv v w₀ := by
        rw [lineDerivOp_hyperplaneReflectDist hv, lineDerivOp_dirAntideriv_of_isCompact hv hw₀,
          hodd, neg_neg]

/-- If `w₀` is compactly supported and odd across `{x : E | ⟪x, v⟫_ℝ = t₀}` (`‖v‖ = 1`), then
`dirAntideriv v w₀` has compact support. -/
theorem isCompact_dsupport_dirAntideriv_of_odd {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w₀ : 𝓓'((⊤ : Opens E), ℂ)} (hw₀ : IsCompact (dsupport w₀))
    (hodd : hyperplaneReflectDist v t₀ w₀ = -w₀) :
    IsCompact (dsupport (dirAntideriv v w₀)) := by
  obtain ⟨R, _, hlong, hperp⟩ := dsupport_dirAntideriv_bounds_of_odd hv hw₀ hodd
  refine (ProperSpace.isCompact_closedBall (0 : E) (2 * R + |t₀|)).of_isClosed_subset
    isClosed_dsupport fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have habs_in : |⟪x, v⟫_ℝ| ≤ |t₀| + R := by
    obtain ⟨h1, h2⟩ := hlong x hx; rw [abs_le]
    exact ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
  calc ‖x‖ = ‖TauCeti.orthoProjPerp v x + ⟪x, v⟫_ℝ • v‖ := by
        rw [show TauCeti.orthoProjPerp v x + ⟪x, v⟫_ℝ • v = x by
          simp [TauCeti.orthoProjPerp_apply]]
    _ ≤ ‖TauCeti.orthoProjPerp v x‖ + ‖⟪x, v⟫_ℝ • v‖ := norm_add_le _ _
    _ = ‖TauCeti.orthoProjPerp v x‖ + |⟪x, v⟫_ℝ| := by simp [norm_smul, hv]
    _ ≤ 2 * R + |t₀| := by linarith [hperp x hx]

/-- Even reflection symmetry of `dirAntideriv v (oddSymmExt v t₀ w)` across
`{x : E | ⟪x, v⟫_ℝ = t₀}` for a unit vector `v` and compactly supported distribution `w`. -/
@[simp]
theorem hyperplaneReflectDist_dirAntideriv_oddSymmExt {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    hyperplaneReflectDist v t₀ (dirAntideriv v (oddSymmExt v t₀ w)) =
      dirAntideriv v (oddSymmExt v t₀ w) :=
  hyperplaneReflectDist_dirAntideriv_of_odd hv
    (isCompact_dsupport_oddSymmExt hv t₀ hw) (hyperplaneReflectDist_oddSymmExt hv t₀ w)

/-- Compactness of the distributional support of `dirAntideriv v (oddSymmExt v t₀ w)` for a unit
vector `v` and compactly supported distribution `w`. -/
theorem isCompact_dsupport_dirAntideriv_oddSymmExt {v : E} (hv : ‖v‖ = 1) (t₀ : ℝ)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    IsCompact (dsupport (dirAntideriv v (oddSymmExt v t₀ w))) :=
  isCompact_dsupport_dirAntideriv_of_odd hv
    (isCompact_dsupport_oddSymmExt hv t₀ hw) (hyperplaneReflectDist_oddSymmExt hv t₀ w)

/-- On the open lower half-space `openHalfSpaceLt v t₀ = {x : E | ⟪x, v⟫_ℝ < t₀}`,
`dirAntideriv v (oddSymmExt v t₀ w)` agrees with `dirAntideriv v w` whenever `‖v‖ = 1`, `w` has
compact support, and `dsupport w` lies strictly below `{x : E | ⟪x, v⟫_ℝ = t₀}`. -/
theorem restrictCLM_dirAntideriv_oddSymmExt_openHalfSpaceLt {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w))
    (ht₀ : ∀ x ∈ dsupport w, ⟪x, v⟫_ℝ < t₀) :
    (restrictCLM (dirAntideriv v (oddSymmExt v t₀ w)) : 𝓓'(openHalfSpaceLt v t₀, ℂ)) =
      restrictCLM (dirAntideriv v w) :=
  restrictCLM_dirAntideriv_eq_of_isCompact hv
    (fun _ hx _ ht ↦ sub_smul_mem_openHalfSpaceLt hv hx ht)
    (isCompact_dsupport_oddSymmExt hv t₀ hw) hw
    (restrictCLM_oddSymmExt_openHalfSpaceLt hv ht₀)

end OddSymmAntideriv

/-! ### 3. Conormal Wavefront Bound and Global Orthogonal-Fiber Exclusion -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Conormal wavefront bound for the distributional directional antiderivative.** If `‖v‖ = 1`
and `HasDirSupportLowerBound v w`, then applying `dirAntideriv v` enlarges `w.waveFrontSet` by at
most punctured covectors orthogonal to `v`:
`(dirAntideriv v w).waveFrontSet ⊆ w.waveFrontSet ∪ (Set.univ ×ˢ ((ℝ ∙ v)ᗮ \ {0}))`. -/
theorem waveFrontSet_dirAntideriv_subset_union_orthogonal {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    (dirAntideriv v w).waveFrontSet ⊆
      w.waveFrontSet ∪ (Set.univ ×ˢ (((ℝ ∙ v)ᗮ : Set E) \ {0})) := by
  have hsub := PaperLib.Distribution.waveFrontSet_subset_lineDerivOp_union_orthogonal
    v (dirAntideriv v w)
  rwa [lineDerivOp_dirAntideriv hv hw] at hsub

/-- Compact-support specialization of `waveFrontSet_dirAntideriv_subset_union_orthogonal`. -/
theorem waveFrontSet_dirAntideriv_subset_union_orthogonal_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    (dirAntideriv v w).waveFrontSet ⊆
      w.waveFrontSet ∪ (Set.univ ×ˢ (((ℝ ∙ v)ᗮ : Set E) \ {0})) :=
  waveFrontSet_dirAntideriv_subset_union_orthogonal hv (hasDirSupportLowerBound_of_isCompact hw v)

/-- **Global orthogonal-covector exclusion for `dirAntideriv v w`.** If `‖v‖ = 1`, `w` has compact
support, `η₀ ∈ (ℝ ∙ v)ᗮ`, and `w.waveFrontSet` contains no covector with fiber component `η₀`,
then `(dirAntideriv v w).waveFrontSet` also contains no covector with fiber component `η₀`. -/
theorem waveFrontSet_dirAntideriv_inter_singleton_eq_empty_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) {η₀ : E} (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ)
    (hwf : w.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅) :
    (dirAntideriv v w).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ := by
  refine subset_empty_iff.mp ?_
  rintro ⟨x₀, η⟩ ⟨hp_wf, _, hη_eq⟩
  have hη_val : η = η₀ := hη_eq; rw [hη_val] at hp_wf
  obtain ⟨R₀, hR₀⟩ := hw.isBounded.subset_closedBall 0
  let t₀ : ℝ := max ⟪x₀, v⟫_ℝ (max R₀ 0) + 1
  have hx₀_lt : x₀ ∈ openHalfSpaceLt v t₀ := by
    rw [mem_openHalfSpaceLt_iff]; dsimp [t₀]; linarith [le_max_left ⟪x₀, v⟫_ℝ (max R₀ 0)]
  have ht₀ : ∀ x ∈ dsupport w, ⟪x, v⟫_ℝ < t₀ := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hx
    have hin : ⟪x, v⟫_ℝ ≤ ‖x‖ :=
      (le_abs_self _).trans (by simpa [hv] using abs_real_inner_le_norm x v)
    dsimp [t₀]; linarith [le_max_left R₀ 0, le_max_right ⟪x₀, v⟫_ℝ (max R₀ 0)]
  let wstar := oddSymmExt v t₀ w
  let u := dirAntideriv v wstar
  have hwstar_cpt : IsCompact (dsupport wstar) := isCompact_dsupport_oddSymmExt hv t₀ hw
  have hu_cpt : IsCompact (dsupport u) := isCompact_dsupport_dirAntideriv_oddSymmExt hv t₀ hw
  have hdu : ∂_{v} u = wstar := lineDerivOp_dirAntideriv_of_isCompact hv hwstar_cpt
  have hodd_du : hyperplaneReflectDist v t₀ (∂_{v} u) = -∂_{v} u :=
    hdu ▸ hyperplaneReflectDist_oddSymmExt hv t₀ w
  have hwf_du : (∂_{v} u).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ :=
    hdu ▸ waveFrontSet_oddSymmExt_inter_singleton_eq_empty hv t₀ hη₀ hwf
  have hu_wf_empty : u.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ :=
    waveFrontSet_inter_singleton_eq_empty_of_lineDerivOp_odd hv hu_cpt hodd_du hη₀ hwf_du
  have hrest_eq : (restrictCLM u : 𝓓'(openHalfSpaceLt v t₀, ℂ)) =
      restrictCLM (dirAntideriv v w) :=
    restrictCLM_dirAntideriv_oddSymmExt_openHalfSpaceLt hv hw ht₀
  have hwf_loc :=
    waveFrontSet_inter_eq_of_restrictCLM_eq (le_top : openHalfSpaceLt v t₀ ≤ ⊤) hrest_eq
  have hmem_u : (x₀, η₀) ∈ u.waveFrontSet := by
    have hmem_rhs : (x₀, η₀) ∈
        (dirAntideriv v w).waveFrontSet ∩ (openHalfSpaceLt v t₀ : Set E) ×ˢ Set.univ :=
      ⟨hp_wf, hx₀_lt, trivial⟩
    rw [← hwf_loc] at hmem_rhs; exact hmem_rhs.1
  exact eq_empty_iff_forall_notMem.mp hu_wf_empty (x₀, η₀) ⟨hmem_u, mem_univ x₀, rfl⟩

end MainTheorem

/-! ### 4. Propagation on `(-v)`-Invariant Open Sets -/

section BackwardInvariantPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Microlocal propagation on `(-v)`-invariant open sets.** Let `U ⊆ E` be an open set invariant
under translation in direction `-v` (`∀ x ∈ U, ∀ t ≥ 0, x - t • v ∈ U`), `‖v‖ = 1`,
`HasDirSupportLowerBound v w`, and `η₀ ∈ (ℝ ∙ v)ᗮ`. If `w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅`, then
`(dirAntideriv v w).waveFrontSet ∩ (U ×ˢ {η₀}) = ∅`. -/
theorem waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty {v : E} (hv : ‖v‖ = 1)
    {U : Set E} (hUo : IsOpen U) (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) (hwf : w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅) :
    (dirAntideriv v w).waveFrontSet ∩ (U ×ˢ {η₀}) = ∅ := by
  obtain ⟨t_min, ht_min⟩ := hasDirSupportLowerBound_iff.mp hw
  refine subset_empty_iff.mp ?_
  rintro ⟨x₀, η⟩ ⟨hp_wf, hx₀U, hη_eq⟩
  have hη_val : η = η₀ := hη_eq; rw [hη_val] at hp_wf
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds hx₀U)
  let Ustar_set : Set E :=
    ⋃ t ∈ Set.Ici (0 : ℝ), (fun y : E ↦ y + t • v) ⁻¹' ball x₀ (r / 2)
  have hUstar_open : IsOpen Ustar_set :=
    isOpen_biUnion fun _ _ ↦ isOpen_ball.preimage (continuous_id.add continuous_const)
  let Ustar : Opens E := ⟨Ustar_set, hUstar_open⟩
  have hx₀_Ustar : x₀ ∈ Ustar := by
    refine mem_biUnion (mem_Ici.mpr le_rfl) ?_
    simp [mem_ball_self (half_pos hr)]
  have hUstar_inv (y : E) (hy : y ∈ Ustar) (s : ℝ) (hs : 0 ≤ s) : y - s • v ∈ Ustar := by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    refine mem_biUnion (mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hs)) ?_
    have heq : (y - s • v) + (t + s) • v = y + t • v := by module
    simpa [mem_preimage, heq] using hyt
  let M_t : ℝ := max 0 (⟪x₀, v⟫_ℝ + r / 2 - t_min)
  let K : Set E :=
    (fun p : E × ℝ ↦ p.1 - p.2 • v) '' (closedBall x₀ (r / 2) ×ˢ Set.Icc 0 M_t)
  have hK_cpt : IsCompact K :=
    ((ProperSpace.isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc).image
      (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact hU z (hrU (closedBall_subset_closedBall (by linarith) hz)) t ht.1
  have hmem_K {y : E} (hy : y ∈ Ustar) (hy_in : t_min ≤ ⟪y, v⟫_ℝ) : y ∈ K := by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    let z : E := y + t • v
    have hz_ball : z ∈ closedBall x₀ (r / 2) := ball_subset_closedBall hyt
    have hz_in : ⟪z, v⟫_ℝ ≤ ⟪x₀, v⟫_ℝ + r / 2 := by
      have hdiff : ⟪z, v⟫_ℝ - ⟪x₀, v⟫_ℝ = ⟪z - x₀, v⟫_ℝ := (inner_sub_left z x₀ v).symm
      have habs₁ : |⟪z - x₀, v⟫_ℝ| ≤ ‖z - x₀‖ := by
        simpa [hv] using abs_real_inner_le_norm (z - x₀) v
      have habs : |⟪z - x₀, v⟫_ℝ| ≤ r / 2 := habs₁.trans (mem_closedBall_iff_norm.mp hz_ball)
      linarith [le_abs_self ⟪z - x₀, v⟫_ℝ]
    have ht_eq : ⟪z, v⟫_ℝ = ⟪y, v⟫_ℝ + t := by
      dsimp [z]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have ht_le : t ≤ M_t := by
      dsimp [M_t]
      linarith [le_max_right 0 (⟪x₀, v⟫_ℝ + r / 2 - t_min)]
    exact ⟨(z, t), ⟨hz_ball, ⟨mem_Ici.mp ht, ht_le⟩⟩, by dsimp [z]; abel⟩
  obtain ⟨ψ, hψ, -, hψ_one, hψ_cpt, hψ_supp⟩ := hK_cpt.exists_contDiff_cutoff hUo hKU
  let w₁ : 𝓓'((⊤ : Opens E), ℂ) := smulLeftCLM hψ w
  have hw₁_cpt : IsCompact (dsupport w₁) :=
    hψ_cpt.of_isClosed_subset isClosed_dsupport
      ((dsupport_smulLeftCLM_subset_inter hψ w).trans inter_subset_left)
  have hrest_w₁ : (restrictCLM w₁ : 𝓓'(Ustar, ℂ)) = restrictCLM w := by
    ext φ
    rw [restrictCLM_apply, restrictCLM_apply, smulLeftCLM_apply]
    refine map_eq_map_of_eventuallyEq w (mem_nhdsSet_iff_forall.mpr fun y hyw ↦ ?_)
    let φ_top : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ φ
    by_cases hyφ : y ∈ tsupport (φ_top : E → ℝ)
    · have hcoe : (φ_top : E → ℝ) = ⇑φ := by ext z; simp [φ_top]
      have hy_Ustar : y ∈ Ustar := φ.tsupport_subset (hcoe ▸ hyφ)
      have hyK : y ∈ K := hmem_K hy_Ustar (ht_min y hyw)
      filter_upwards [isOpen_interior.mem_nhds (hψ_one hyK)] with z hz
      have hψz : ψ z = 1 := interior_subset hz
      rw [TestFunction.smulLeftCLM_apply, hψz, one_smul]
    · filter_upwards [(isClosed_tsupport (φ_top : E → ℝ)).isOpen_compl.mem_nhds hyφ] with z hz
      have hz0 : φ_top z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [TestFunction.smulLeftCLM_apply]
      change ψ z • φ_top z = φ_top z
      rw [hz0, smul_zero]
  have hwf_w₁ : w₁.waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ := by
    refine subset_empty_iff.mp ?_
    rintro ⟨y, ζ⟩ ⟨hy_wf, _, hζ⟩
    have hsub := waveFrontSet_smulLeftCLM_subset w hψ hy_wf
    exact eq_empty_iff_forall_notMem.mp hwf (y, ζ) ⟨hsub.1, hψ_supp hsub.2.1, hζ⟩
  have hwf_anti_w₁ : (dirAntideriv v w₁).waveFrontSet ∩ (Set.univ ×ˢ {η₀}) = ∅ :=
    waveFrontSet_dirAntideriv_inter_singleton_eq_empty_of_isCompact hv hw₁_cpt hη₀ hwf_w₁
  have hrest_anti :
      (restrictCLM (dirAntideriv v w₁) : 𝓓'(Ustar, ℂ)) = restrictCLM (dirAntideriv v w) :=
    restrictCLM_dirAntideriv_eq_of_restrictCLM_eq hv hUstar_inv
      (hasDirSupportLowerBound_of_isCompact hw₁_cpt v) hw hrest_w₁
  have hwf_loc := waveFrontSet_inter_eq_of_restrictCLM_eq (le_top : Ustar ≤ ⊤) hrest_anti
  have hmem₁ : (x₀, η₀) ∈ (dirAntideriv v w₁).waveFrontSet := by
    have hmem_rhs : (x₀, η₀) ∈ (dirAntideriv v w).waveFrontSet ∩ (Ustar : Set E) ×ˢ Set.univ :=
      ⟨hp_wf, hx₀_Ustar, trivial⟩
    rw [← hwf_loc] at hmem_rhs
    exact hmem_rhs.1
  exact eq_empty_iff_forall_notMem.mp hwf_anti_w₁ (x₀, η₀) ⟨hmem₁, mem_univ x₀, rfl⟩

/-- Compact-support specialization of
`waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty`. -/
theorem waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty_of_isCompact {v : E}
    (hv : ‖v‖ = 1) {U : Set E} (hUo : IsOpen U) (hU : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x - t • v ∈ U)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) (hwf : w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅) :
    (dirAntideriv v w).waveFrontSet ∩ (U ×ˢ {η₀}) = ∅ :=
  waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty hv hUo hU
    (hasDirSupportLowerBound_of_isCompact hw v) hη₀ hwf

end BackwardInvariantPropagation

/-! ### 5. Forward Rays and Propagation of Singularities along Rays -/

section ForwardRayDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward ray `R_v(x) = {x + t • v | 0 ≤ t}` from `x : E` in direction `v : E`. -/
@[expose] def forwardRay (v x : E) : Set E := {y : E | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • v}

/-- Definitional equation for `Distribution.forwardRay`. -/
theorem forwardRay_def (v x : E) :
    forwardRay v x = {y : E | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • v} := rfl

@[simp, grind =] theorem mem_forwardRay_iff {v x y : E} :
    y ∈ forwardRay v x ↔ ∃ t : ℝ, 0 ≤ t ∧ y = x + t • v := Iff.rfl

/-- Every base point `x` belongs to its forward ray `forwardRay v x` (at `t = 0`). -/
theorem self_mem_forwardRay (v x : E) : x ∈ forwardRay v x := ⟨0, le_rfl, by simp⟩

/-- A forward ray `forwardRay v x` is invariant under nonnegative translation along `v`. -/
theorem add_smul_mem_forwardRay {v x y : E} (hy : y ∈ forwardRay v x) {s : ℝ} (hs : 0 ≤ s) :
    y + s • v ∈ forwardRay v x := by
  obtain ⟨t, ht, rfl⟩ := hy; exact ⟨t + s, add_nonneg ht hs, by module⟩

end ForwardRayDefs

section GeneralRayLemmas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every distribution `w : 𝓓'((⊤ : Opens E), ℂ)` and covector `η₀ : E`, the spatial fiber
`{x : E | (x, η₀) ∈ w.waveFrontSet}` is closed in `E`. -/
theorem isClosed_setOf_mem_waveFrontSet_left (w : 𝓓'((⊤ : Opens E), ℂ)) (η₀ : E) :
    IsClosed {x : E | (x, η₀) ∈ w.waveFrontSet} := by
  rcases eq_or_ne η₀ 0 with rfl | hη₀
  · have hemp : {x : E | (x, (0 : E)) ∈ w.waveFrontSet} = ∅ := by ext x; simp
    rw [hemp]; exact isClosed_empty
  · have heq : {x : E | (x, η₀) ∈ w.waveFrontSet} =
        ((fun x : E ↦ (x, η₀)) ⁻¹' {p : E × E | w.IsMicrolocallySmoothAt p.1 p.2})ᶜ := by
      ext x; simp [mem_waveFrontSet_iff, hη₀]
    rw [heq]
    exact (w.isOpen_setOf_isMicrolocallySmoothAt.preimage
      (continuous_id.prodMk continuous_const)).isClosed_compl

private lemma sub_smul_mem_compl_closure_biUnion_forwardRay (v : E) (S : Set E) {y : E}
    (hy : y ∈ (closure (⋃ x ∈ S, forwardRay v x))ᶜ) {t : ℝ} (ht : 0 ≤ t) :
    y - t • v ∈ (closure (⋃ x ∈ S, forwardRay v x))ᶜ := by
  intro hmem
  have hmaps : (fun z : E ↦ z + t • v) '' (⋃ x ∈ S, forwardRay v x) ⊆
      ⋃ x ∈ S, forwardRay v x := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp hz
    exact mem_biUnion hxS (add_smul_mem_forwardRay hzx ht)
  have himg := image_closure_subset_closure_image
    (f := fun z : E ↦ z + t • v) (s := ⋃ x ∈ S, forwardRay v x)
    (continuous_id.add continuous_const)
  have hy_cl : y ∈ closure (⋃ x ∈ S, forwardRay v x) := by
    have : (y - t • v) + t • v ∈ (fun z : E ↦ z + t • v) ''
        closure (⋃ x ∈ S, forwardRay v x) := ⟨y - t • v, hmem, rfl⟩
    simpa using closure_mono hmaps (himg this)
  exact hy hy_cl

end GeneralRayLemmas

section RayPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Ray-closure wavefront propagation bound** under `HasDirSupportLowerBound v w`: for `‖v‖ = 1`,
`(dirAntideriv v w).waveFrontSet` is contained in `w.waveFrontSet` together with the closure of the
forward-ray sweep of each orthogonal fiber `{x : E | (x, η₀) ∈ w.waveFrontSet}`. -/
theorem waveFrontSet_dirAntideriv_subset_closure {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) :
    (dirAntideriv v w).waveFrontSet ⊆
      w.waveFrontSet ∪
        ⋃ η₀ ∈ ((ℝ ∙ v)ᗮ : Set E),
          closure (⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x) ×ˢ {η₀} := by
  rintro ⟨y, η₀⟩ hp
  rcases waveFrontSet_dirAntideriv_subset_union_orthogonal hv hw hp with h_w | ⟨_, hη₀_perp, _⟩
  · exact Or.inl h_w
  · refine Or.inr (mem_biUnion hη₀_perp ⟨?_, rfl⟩)
    by_contra hy_not
    let S : Set E := {x : E | (x, η₀) ∈ w.waveFrontSet}
    let U : Set E := (closure (⋃ x ∈ S, forwardRay v x))ᶜ
    have hU_inv (z : E) (hz : z ∈ U) (t : ℝ) (ht : 0 ≤ t) : z - t • v ∈ U :=
      sub_smul_mem_compl_closure_biUnion_forwardRay v S hz ht
    have hwf_U : w.waveFrontSet ∩ (U ×ˢ {η₀}) = ∅ := by
      refine subset_empty_iff.mp ?_
      rintro ⟨x, ζ⟩ ⟨hx_wf, hxU, hζ⟩
      have hζ_eq : ζ = η₀ := hζ
      rw [hζ_eq] at hx_wf
      exact hxU (subset_closure (mem_biUnion hx_wf (self_mem_forwardRay v x)))
    have hanti_U := waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty
      hv isClosed_closure.isOpen_compl hU_inv hw hη₀_perp hwf_U
    exact eq_empty_iff_forall_notMem.mp hanti_U (y, η₀) ⟨hp, hy_not, rfl⟩

/-- When `‖v‖ = 1` and `HasDirSupportLowerBound v w`, the forward-ray sweep
`⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x` is already closed in `E` for every
covector `η₀ : E`. -/
theorem isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) (η₀ : E) :
    IsClosed (⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x) := by
  obtain ⟨t_min, ht_min⟩ := hasDirSupportLowerBound_iff.mp hw
  let S : Set E := {x : E | (x, η₀) ∈ w.waveFrontSet}
  let V : Set E := ⋃ x ∈ S, forwardRay v x
  have hS_closed : IsClosed S := isClosed_setOf_mem_waveFrontSet_left w η₀
  refine closure_subset_iff_isClosed.mp fun y₀ hy₀ ↦ ?_
  let M : ℝ := max 0 (‖y₀‖ + 1 - t_min)
  let R : ℝ := ‖y₀‖ + 1 + M
  let K_loc : Set E :=
    (fun p : E × ℝ ↦ p.1 + p.2 • v) '' ((S ∩ closedBall 0 R) ×ˢ Set.Icc 0 M)
  have hK_loc_cpt : IsCompact K_loc :=
    (((ProperSpace.isCompact_closedBall (0 : E) R).inter_left hS_closed).prod isCompact_Icc).image
      (continuous_fst.add (continuous_snd.smul continuous_const))
  have hK_loc_sub : K_loc ⊆ V := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨hxS, _⟩, ht⟩, rfl⟩
    exact mem_biUnion hxS ⟨t, ht.1, rfl⟩
  have hball_inter : ball y₀ 1 ∩ V ⊆ K_loc := by
    rintro y ⟨hy_ball, hyV⟩
    obtain ⟨x, hxS, t, ht0, rfl⟩ := mem_iUnion₂.mp hyV
    have hxw : x ∈ dsupport w := (waveFrontSet_subset_dsupport w hxS).1
    have hx_in : t_min ≤ ⟪x, v⟫_ℝ := ht_min x hxw
    have hy_norm : ‖x + t • v‖ < ‖y₀‖ + 1 := by
      have hdist : ‖(x + t • v) - y₀‖ < 1 := by simpa [dist_eq_norm] using hy_ball
      linarith [norm_sub_norm_le (x + t • v) y₀]
    have hy_in : ⟪x + t • v, v⟫_ℝ ≤ ‖x + t • v‖ :=
      (le_abs_self _).trans (by simpa [hv] using abs_real_inner_le_norm (x + t • v) v)
    have ht_eq : ⟪x + t • v, v⟫_ℝ = ⟪x, v⟫_ℝ + t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have htM : t ≤ M := by
      dsimp [M]
      linarith [le_max_right 0 (‖y₀‖ + 1 - t_min)]
    have hxR : x ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff]
      have hx_sub : x = (x + t • v) - t • v := by abel
      calc ‖x‖ = ‖(x + t • v) - t • v‖ := congrArg norm hx_sub
        _ ≤ ‖x + t • v‖ + ‖t • v‖ := norm_sub_le _ _
        _ = ‖x + t • v‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht0, hv, mul_one]
        _ ≤ R := by dsimp [R]; linarith
    exact ⟨(x, t), ⟨⟨hxS, hxR⟩, ⟨ht0, htM⟩⟩, rfl⟩
  have hy₀_K : y₀ ∈ K_loc := by
    by_contra hnot
    have hnhds : ball y₀ 1 ∩ K_locᶜ ∈ 𝓝 y₀ :=
      Filter.inter_mem (ball_mem_nhds y₀ zero_lt_one)
        (hK_loc_cpt.isClosed.isOpen_compl.mem_nhds hnot)
    obtain ⟨z, ⟨hz_ball, hz_notK⟩, hzV⟩ := mem_closure_iff_nhds.mp hy₀ _ hnhds
    exact hz_notK (hball_inter ⟨hz_ball, hzV⟩)
  exact hK_loc_sub hy₀_K

/-- Compact-support specialization of `isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound`. -/
theorem isClosed_biUnion_forwardRay_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) (η₀ : E) :
    IsClosed (⋃ x ∈ {x : E | (x, η₀) ∈ w.waveFrontSet}, forwardRay v x) :=
  isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound hv
    (hasDirSupportLowerBound_of_isCompact hw v) η₀

/-- **Propagation of singularities of `dirAntideriv v w` along forward rays.** For `‖v‖ = 1` and
`HasDirSupportLowerBound v w`, every element of `(dirAntideriv v w).waveFrontSet` either already
lies in `w.waveFrontSet` or has the form `(x + t • v, η₀)` with `(x, η₀) ∈ w.waveFrontSet`,
`η₀ ∈ (ℝ ∙ v)ᗮ`, and `0 ≤ t`. -/
theorem waveFrontSet_dirAntideriv_subset {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) :
    (dirAntideriv v w).waveFrontSet ⊆
      w.waveFrontSet ∪
        {p : E × E | ∃ x : E, ∃ t : ℝ,
          (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} := by
  rintro ⟨y, η₀⟩ hp
  rcases waveFrontSet_dirAntideriv_subset_closure hv hw hp with h_w | h_cl
  · exact Or.inl h_w
  · obtain ⟨η, hη_perp, hy_cl, hη_eq⟩ := mem_iUnion₂.mp h_cl
    have hη_val : η₀ = η := hη_eq
    subst hη_val
    rw [(isClosed_biUnion_forwardRay_of_hasDirSupportLowerBound hv hw η₀).closure_eq] at hy_cl
    obtain ⟨x, hx_wf, t, ht0, rfl⟩ := mem_iUnion₂.mp hy_cl
    exact Or.inr ⟨x, t, hx_wf, hη_perp, ht0, rfl⟩

/-- Compact-support specialization of `waveFrontSet_dirAntideriv_subset`. -/
theorem waveFrontSet_dirAntideriv_subset_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    (dirAntideriv v w).waveFrontSet ⊆
      w.waveFrontSet ∪
        {p : E × E | ∃ x : E, ∃ t : ℝ,
          (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} :=
  waveFrontSet_dirAntideriv_subset hv (hasDirSupportLowerBound_of_isCompact hw v)

/-- Set-difference formulation of forward-ray propagation: every newly created wavefront element in
`(dirAntideriv v w).waveFrontSet \ w.waveFrontSet` lies on a forward ray `x + t • v` (`0 ≤ t`)
from some `(x, η₀) ∈ w.waveFrontSet` with `η₀ ∈ (ℝ ∙ v)ᗮ`. -/
theorem waveFrontSet_dirAntideriv_diff_subset {v : E} (hv : ‖v‖ = 1) {w : 𝓓'((⊤ : Opens E), ℂ)}
    (hw : HasDirSupportLowerBound v w) :
    (dirAntideriv v w).waveFrontSet \ w.waveFrontSet ⊆
      {p : E × E | ∃ x : E, ∃ t : ℝ,
        (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} := fun _ ⟨hp, hnot⟩ ↦
  (waveFrontSet_dirAntideriv_subset hv hw hp).resolve_left hnot

/-- Compact-support specialization of `waveFrontSet_dirAntideriv_diff_subset`. -/
theorem waveFrontSet_dirAntideriv_diff_subset_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) :
    (dirAntideriv v w).waveFrontSet \ w.waveFrontSet ⊆
      {p : E × E | ∃ x : E, ∃ t : ℝ,
        (x, p.2) ∈ w.waveFrontSet ∧ p.2 ∈ (ℝ ∙ v)ᗮ ∧ 0 ≤ t ∧ p.1 = x + t • v} :=
  waveFrontSet_dirAntideriv_diff_subset hv (hasDirSupportLowerBound_of_isCompact hw v)

end RayPropagation

/-! ### 6. Propagation across Finite Translation Slabs -/

section SlabHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isOpen_biUnion_add_smul (v : E) {O : Set E} (hO : IsOpen O) (I : Set ℝ) :
    IsOpen (⋃ t ∈ I, (· + t • v) '' O) := by
  refine isOpen_biUnion fun t _ ↦ ?_
  have heq : (· + t • v) '' O = (fun z : E ↦ z - t • v) ⁻¹' O := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨z - t • v, hz, sub_add_cancel z (t • v)⟩
  rw [heq]
  exact hO.preimage (continuous_id.sub continuous_const)

private lemma inter_neg_pos_translates_ball_subset (v : E) (x₀ : E) (r t₁ : ℝ) :
    (⋃ τ ∈ Set.Iic (0 : ℝ), (· + τ • v) '' ball x₀ r) ∩
      (⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' ball x₀ r) ⊆ ball x₀ r := by
  rintro z ⟨hz_neg, hz_pos⟩
  obtain ⟨τ₁, hτ₁, b₁, hb₁, hzb₁⟩ := mem_iUnion₂.mp hz_neg
  obtain ⟨τ₂, hτ₂, b₂, hb₂, hzb₂⟩ := mem_iUnion₂.mp hz_pos
  have hτ₁_le : τ₁ ≤ 0 := mem_Iic.mp hτ₁
  rcases eq_or_lt_of_le hτ₁_le with rfl | hτ₁_lt
  · dsimp only at hzb₁
    rw [zero_smul, add_zero] at hzb₁
    exact hzb₁ ▸ hb₁
  · have hden_pos : 0 < τ₂ - τ₁ := by linarith [hτ₂.1]
    let a : ℝ := τ₂ / (τ₂ - τ₁)
    let b : ℝ := (-τ₁) / (τ₂ - τ₁)
    have ha : 0 ≤ a := div_nonneg hτ₂.1 hden_pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]; field_simp [hden_pos.ne']; ring
    have hb₁_eq : b₁ = z - τ₁ • v := eq_sub_of_add_eq hzb₁
    have hb₂_eq : b₂ = z - τ₂ • v := eq_sub_of_add_eq hzb₂
    have hcomb : a • b₁ + b • b₂ = z := by
      rw [hb₁_eq, hb₂_eq, smul_sub, smul_sub]
      have h1 : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
      have h2 : a * τ₁ + b * τ₂ = 0 := by
        dsimp [a, b]; field_simp [hden_pos.ne']; ring
      calc (a • z - a • (τ₁ • v)) + (b • z - b • (τ₂ • v))
          = (a • z + b • z) - (a * τ₁ + b * τ₂) • v := by
            rw [smul_smul, smul_smul]; module
        _ = z := by rw [h1, h2, zero_smul, sub_zero]
    exact hcomb ▸ (convex_ball x₀ r) hb₁ hb₂ ha hb hab

end SlabHelpers

section SlabPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Microlocal propagation across finite translation slabs.** Let `‖v‖ = 1`,
`HasDirSupportLowerBound v w`, `η₀ ∈ (ℝ ∙ v)ᗮ`, `U₀ ⊆ E` be open, and `0 ≤ t₁`. Set
`U = ⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀`. If `(dirAntideriv v w).waveFrontSet` omits
`U₀ ×ˢ {η₀}` and `w.waveFrontSet` omits `U ×ˢ {η₀}`, then `(dirAntideriv v w).waveFrontSet` omits
all of `U ×ˢ {η₀}`. -/
theorem waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : HasDirSupportLowerBound v w) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) {U₀ : Set E} (hU₀ : IsOpen U₀) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hwf_U₀ : (dirAntideriv v w).waveFrontSet ∩ (U₀ ×ˢ {η₀}) = ∅)
    (hwf_U : w.waveFrontSet ∩ ((⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀) ×ˢ {η₀}) = ∅) :
    (dirAntideriv v w).waveFrontSet ∩
      ((⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀) ×ˢ {η₀}) = ∅ := by
  let U : Set E := ⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀
  refine subset_empty_iff.mp ?_
  rintro ⟨y, η⟩ ⟨hp_wf, hyU, hη_eq⟩
  have hη_val : η = η₀ := hη_eq; rw [hη_val] at hp_wf
  obtain ⟨s₀, hs₀, x₀, hx₀, rfl⟩ := mem_iUnion₂.mp hyU
  obtain ⟨r, hr, hrU₀⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀
  let B : Set E := ball x₀ r
  let Bstar : Set E := ball x₀ (r / 2)
  let W : Set E := ⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' B
  let Wstar : Set E := ⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' Bstar
  let Kstar : Set E :=
    (fun p : E × ℝ ↦ p.1 + p.2 • v) '' (closedBall x₀ (r / 2) ×ˢ Set.Icc 0 t₁)
  have hW_open : IsOpen W := isOpen_biUnion_add_smul v isOpen_ball (Set.Icc 0 t₁)
  have hWstar_open : IsOpen Wstar := isOpen_biUnion_add_smul v isOpen_ball (Set.Icc 0 t₁)
  have hWU : W ⊆ U := by
    rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨ht, rfl⟩, b, hb, rfl⟩; exact mem_biUnion ht ⟨b, hrU₀ hb, rfl⟩
  have hy_Wstar : x₀ + s₀ • v ∈ Wstar := mem_biUnion hs₀ ⟨x₀, mem_ball_self (half_pos hr), rfl⟩
  have hWstar_Kstar : Wstar ⊆ Kstar := by
    rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨ht, rfl⟩, b, hb, rfl⟩
    exact ⟨(b, t), ⟨ball_subset_closedBall hb, ht⟩, rfl⟩
  have hKstar_W : Kstar ⊆ W := by
    rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    exact mem_biUnion ht ⟨b, closedBall_subset_ball (half_lt_self hr) hb, rfl⟩
  have hKstar_cpt : IsCompact Kstar :=
    ((ProperSpace.isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc).image
      (continuous_fst.add (continuous_snd.smul continuous_const))
  obtain ⟨ψ, hψ, -, hψ_one, hψ_cpt, hψ_supp⟩ := hKstar_cpt.exists_contDiff_cutoff hW_open hKstar_W
  let dψ : E → ℝ := fun x ↦ fderiv ℝ ψ x v
  have hdψ : ContDiff ℝ ∞ dψ :=
    (contDiff_infty_iff_fderiv.mp hψ).2.clm_apply (contDiff_const (c := v))
  let g : 𝓓'((⊤ : Opens E), ℂ) := smulLeftCLM hψ (dirAntideriv v w)
  have hg_cpt : IsCompact (dsupport g) :=
    hψ_cpt.of_isClosed_subset isClosed_dsupport
      ((dsupport_smulLeftCLM_subset_inter hψ (dirAntideriv v w)).trans inter_subset_left)
  have hdg_cpt : IsCompact (dsupport (∂_{v} g : 𝓓'((⊤ : Opens E), ℂ))) :=
    hg_cpt.of_isClosed_subset isClosed_dsupport (dsupport_lineDerivOp_subset v)
  have hdg_eq : (∂_{v} g : 𝓓'((⊤ : Opens E), ℂ)) =
      smulLeftCLM hdψ (dirAntideriv v w) + smulLeftCLM hψ w := by
    dsimp only [g, dψ]
    rw [lineDerivOp_smulLeftCLM hψ v (dirAntideriv v w), lineDerivOp_dirAntideriv hv hw]
  let V : Set E := (⋃ τ ∈ Set.Iic (0 : ℝ), (· + τ • v) '' B) ∪ Wstar
  have hV_open : IsOpen V :=
    (isOpen_biUnion_add_smul v isOpen_ball (Set.Iic 0)).union hWstar_open
  have hV_inv (z : E) (hz : z ∈ V) (s : ℝ) (hs : 0 ≤ s) : z - s • v ∈ V := by
    rcases hz with hz_neg | hz_wstar
    · obtain ⟨τ, hτ, b, hb, rfl⟩ := mem_iUnion₂.mp hz_neg
      exact Or.inl (mem_biUnion (x := τ - s) (mem_Iic.mpr (by linarith [mem_Iic.mp hτ]))
        ⟨b, hb, by module⟩)
    · obtain ⟨t, ht, b, hb, rfl⟩ := mem_iUnion₂.mp hz_wstar
      by_cases hts : 0 ≤ t - s
      · exact Or.inr (mem_biUnion (x := t - s) ⟨hts, by linarith [ht.2]⟩ ⟨b, hb, by module⟩)
      · exact Or.inl (mem_biUnion (x := t - s) (mem_Iic.mpr (by linarith))
          ⟨b, ball_subset_ball (by linarith) hb, by module⟩)
  have hdg_wf : (∂_{v} g : 𝓓'((⊤ : Opens E), ℂ)).waveFrontSet ∩ (V ×ˢ {η₀}) = ∅ := by
    refine subset_empty_iff.mp ?_
    rintro ⟨z, ζ⟩ ⟨hz_wf, hzV, hζ⟩
    have hζ_val : ζ = η₀ := hζ; rw [hζ_val] at hz_wf
    rcases hzV with hz_neg | hz_wstar
    · by_cases hzB : z ∈ B
      · rw [hdg_eq] at hz_wf
        rcases waveFrontSet_add_subset _ _ hz_wf with h₁ | h₂
        · exact eq_empty_iff_forall_notMem.mp hwf_U₀ (z, η₀)
            ⟨(waveFrontSet_smulLeftCLM_subset _ hdψ h₁).1, hrU₀ hzB, rfl⟩
        · have hzU : z ∈ U := mem_biUnion (x := (0 : ℝ)) ⟨le_rfl, ht₁⟩ ⟨z, hrU₀ hzB, by simp⟩
          exact eq_empty_iff_forall_notMem.mp hwf_U (z, η₀)
            ⟨(waveFrontSet_smulLeftCLM_subset _ hψ h₂).1, hzU, rfl⟩
      · have hz_notW : z ∉ W := fun hzW ↦
          hzB (inter_neg_pos_translates_ball_subset v x₀ r t₁ ⟨hz_neg, hzW⟩)
        have hz_supp : z ∈ dsupport (∂_{v} g : 𝓓'((⊤ : Opens E), ℂ)) :=
          (waveFrontSet_subset_dsupport (∂_{v} g : 𝓓'((⊤ : Opens E), ℂ)) hz_wf).1
        exact hz_notW (hψ_supp (((dsupport_lineDerivOp_subset v).trans
          ((dsupport_smulLeftCLM_subset_inter hψ (dirAntideriv v w)).trans
            inter_subset_left)) hz_supp))
    · rw [hdg_eq] at hz_wf
      rcases waveFrontSet_add_subset _ _ hz_wf with h₁ | h₂
      · have hz_int : z ∈ interior (ψ ⁻¹' {1}) := hψ_one (hWstar_Kstar hz_wstar)
        have hdψ_zero : dψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_interior.mem_nhds hz_int] with q hq
          have hψ_q : ψ =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) fun _ hy' ↦ interior_subset hy'
          dsimp [dψ]; rw [hψ_q.fderiv_eq, fderiv_const_apply]; simp
        exact (notMem_tsupport_iff_eventuallyEq.mpr hdψ_zero)
          (waveFrontSet_smulLeftCLM_subset _ hdψ h₁).2.1
      · exact eq_empty_iff_forall_notMem.mp hwf_U (z, η₀)
          ⟨(waveFrontSet_smulLeftCLM_subset _ hψ h₂).1, hWU (hKstar_W (hWstar_Kstar hz_wstar)),
            rfl⟩
  have hg_wf : g.waveFrontSet ∩ (V ×ˢ {η₀}) = ∅ := by
    have hanti := waveFrontSet_dirAntideriv_inter_prod_singleton_eq_empty hv hV_open hV_inv
      (hasDirSupportLowerBound_of_isCompact hdg_cpt v) hη₀ hdg_wf
    rwa [dirAntideriv_lineDerivOp_of_isCompact hv hg_cpt] at hanti
  have hψ_y : ψ (x₀ + s₀ • v) ≠ 0 := by
    rw [interior_subset (hψ_one (hWstar_Kstar hy_Wstar))]; exact one_ne_zero
  exact eq_empty_iff_forall_notMem.mp hg_wf (x₀ + s₀ • v, η₀)
    ⟨(mem_waveFrontSet_smulLeftCLM_iff hψ hψ_y).mpr hp_wf, Or.inr hy_Wstar, rfl⟩

/-- Compact-support specialization of
`waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty`. -/
theorem waveFrontSet_dirAntideriv_inter_iUnion_eq_empty_of_isCompact {v : E} (hv : ‖v‖ = 1)
    {w : 𝓓'((⊤ : Opens E), ℂ)} (hw : IsCompact (dsupport w)) {η₀ : E}
    (hη₀ : η₀ ∈ (ℝ ∙ v)ᗮ) {U₀ : Set E} (hU₀ : IsOpen U₀) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hwf_U₀ : (dirAntideriv v w).waveFrontSet ∩ (U₀ ×ˢ {η₀}) = ∅)
    (hwf_U : w.waveFrontSet ∩ ((⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀) ×ˢ {η₀}) = ∅) :
    (dirAntideriv v w).waveFrontSet ∩
      ((⋃ t ∈ Set.Icc 0 t₁, (· + t • v) '' U₀) ×ˢ {η₀}) = ∅ :=
  waveFrontSet_dirAntideriv_inter_iUnion_translate_eq_empty hv
    (hasDirSupportLowerBound_of_isCompact hw v) hη₀ hU₀ ht₁ hwf_U₀ hwf_U

end SlabPropagation
end Distribution
end Papers.arxiv_1507_06704
end
