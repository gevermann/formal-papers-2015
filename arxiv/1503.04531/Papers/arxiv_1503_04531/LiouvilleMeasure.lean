module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_1503_04531.Defs
public import Papers.arxiv_1503_04531.MarkovDoeblin
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Pushforward
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Liouville Surface Measure, Invariance, and Weak Feller Property

This module establishes the area-formula pushforward identification of the Liouville measure
`liouvilleMeasure V h` on the energy surface `energySurface V h` with the pushforward of the
normalized round sphere probability measure `normalizedToSphere N` under `sphereEquivEnergy`,
proves invariance of `liouvilleMeasure V h` under Hamiltonian flows `hamFlow V t`, velocity flips
`velFlip`, jump maps `jumpMap V t`, and the embedded Markov kernel `embeddedKernel hV h ρ`, and
proves the weak Feller property `IsAssumpA2 (embeddedKernel hV h ρ)`.

## Main declarations

- `Papers.arxiv_1503_04531.normalizedToSphere`,
  `Papers.arxiv_1503_04531.isProbabilityMeasure_normalizedToSphere`,
  `Papers.arxiv_1503_04531.isOpenPosMeasure_normalizedToSphere`
- `Papers.arxiv_1503_04531.adjoint_energyToSphereCLE`,
  `Papers.arxiv_1503_04531.gradHamiltonian_symm_energyToSphereCLE`,
  `Papers.arxiv_1503_04531.liouvilleUnnormalized_eq_smul_map_toSphere`,
  `Papers.arxiv_1503_04531.liouvilleMeasure_eq_map_normalizedToSphere`,
  `Papers.arxiv_1503_04531.isProbabilityMeasure_liouvilleMeasure`,
  `Papers.arxiv_1503_04531.isOpenPosMeasure_liouvilleMeasure`,
  `Papers.arxiv_1503_04531.liouvilleUnnormalized_univ_pos`,
  `Papers.arxiv_1503_04531.liouvilleUnnormalized_univ_ne_top`
- `Papers.arxiv_1503_04531.measurePreserving_toSphere_of_linearIsometryEquiv`,
  `Papers.arxiv_1503_04531.measurePreserving_normalizedToSphere_of_linearIsometryEquiv`,
  `Papers.arxiv_1503_04531.measurePreserving_liouvilleMeasure_of_preserves_hamiltonian`,
  `Papers.arxiv_1503_04531.measurePreserving_hamFlow_onEnergy`,
  `Papers.arxiv_1503_04531.measurePreserving_velFlip_onEnergy`,
  `Papers.arxiv_1503_04531.measurePreserving_jumpMap_onEnergy`,
  `Papers.arxiv_1503_04531.invariant_embeddedKernel_liouvilleMeasure`
- `Papers.arxiv_1503_04531.isAssumpA2_embeddedKernel`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.04531`):

- Section 2 (`main.tex:302-305`): Liouville measure $\pi$ on $\mathcal{M}_h$ and its invariance
  under Hamiltonian dynamics $e^{tA}$ and velocity flips $I$.
- Section 4.1 (Lemma 8, `main.tex:1158-1188`): proof of weak Feller property `A2)` for the
  embedded Markov chain transition kernel `embeddedKernel`.
-/

public section

open MeasureTheory Measure Module Set Filter Metric Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Pointwise Matrix MatrixOrder

namespace Papers.arxiv_1503_04531

noncomputable section

section NormalizedSphere

/-- Normalized surface probability measure on the unit sphere $S^{2N-1}(1) \subseteq L$. -/
def normalizedToSphere (N : ℕ) : Measure (Metric.sphere (0 : PhaseSpace N) 1) :=
  ((volume : Measure (PhaseSpace N)).toSphere Set.univ)⁻¹ •
    (volume : Measure (PhaseSpace N)).toSphere

/-- Unfolding lemma for `normalizedToSphere`. -/
lemma normalizedToSphere_def (N : ℕ) :
    normalizedToSphere N =
      ((volume : Measure (PhaseSpace N)).toSphere Set.univ)⁻¹ •
        (volume : Measure (PhaseSpace N)).toSphere := by
  rfl

private lemma nontrivial_phaseSpace (N : ℕ) [NeZero N] : Nontrivial (PhaseSpace N) := by
  refine ⟨⟨EuclideanSpace.single (Sum.inl (0 : Fin N)) 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun ψ : PhaseSpace N ↦ ψ (Sum.inl 0)) h
  simp at h0

private lemma finrank_phaseSpace (N : ℕ) : finrank ℝ (PhaseSpace N) = 2 * N := by
  simp [two_mul]

/-- When `N ≠ 0`, the unnormalized sphere surface measure has strictly positive total mass. -/
lemma toSphere_volume_univ_pos (N : ℕ) [NeZero N] :
    0 < (volume : Measure (PhaseSpace N)).toSphere Set.univ := by
  have : Nontrivial (PhaseSpace N) := nontrivial_phaseSpace N
  exact Measure.measure_univ_pos.mpr
    (Measure.toSphere_ne_zero (μ := (volume : Measure (PhaseSpace N))))

/-- The unnormalized sphere surface measure has finite total mass. -/
lemma toSphere_volume_univ_lt_top (N : ℕ) :
    (volume : Measure (PhaseSpace N)).toSphere Set.univ < ⊤ :=
  measure_lt_top _ Set.univ

/-- When `N ≠ 0`, `normalizedToSphere N` is a probability measure. -/
lemma isProbabilityMeasure_normalizedToSphere (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (normalizedToSphere N) := by
  refine ⟨?_⟩
  rw [normalizedToSphere_def, _root_.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (toSphere_volume_univ_pos N).ne' (toSphere_volume_univ_lt_top N).ne]

/-- `normalizedToSphere N` is positive on nonempty open sets. -/
lemma isOpenPosMeasure_normalizedToSphere (N : ℕ) :
    (normalizedToSphere N).IsOpenPosMeasure := by
  rw [normalizedToSphere_def]
  exact Measure.isOpenPosMeasure_smul _
    (ENNReal.inv_ne_zero.mpr (toSphere_volume_univ_lt_top N).ne)

end NormalizedSphere

section AreaFormulaLiouville

variable {N : ℕ}

/-- The energy-to-sphere linear isomorphism `energyToSphereCLE hV hh` is self-adjoint on
`PhaseSpace N`. -/
lemma adjoint_energyToSphereCLE {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) :
    (energyToSphereCLE hV hh).toContinuousLinearMap.adjoint =
      (energyToSphereCLE hV hh).toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u w
  simp only [ContinuousLinearEquiv.coe_coe, energyToSphereCLE_apply, energyToSphereCLM_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  congr 1
  rw [inner_phaseSpace_eq, inner_phaseSpace_eq, qPart_mkPhase, pPart_mkPhase, qPart_mkPhase,
    pPart_mkPhase]
  congr 1
  have hs : (CFC.sqrt V)ᴴ = CFC.sqrt V :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg V)).isHermitian.eq
  calc ⟪Matrix.toEuclideanLin (CFC.sqrt V) (qPart u), qPart w⟫_ℝ
      = ⟪Matrix.toEuclideanLin (CFC.sqrt V)ᴴ (qPart u), qPart w⟫_ℝ := by rw [hs]
    _ = ⟪(Matrix.toEuclideanLin (CFC.sqrt V)).adjoint (qPart u), qPart w⟫_ℝ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪qPart u, Matrix.toEuclideanLin (CFC.sqrt V) (qPart w)⟫_ℝ :=
        LinearMap.adjoint_inner_left _ _ _

/-- Gradient identity along `(energyToSphereCLE hV hh).symm`:
`∇H(M u) = 2h · (M⁻¹)† u`. -/
lemma gradHamiltonian_symm_energyToSphereCLE {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (u : PhaseSpace N) :
    gradHamiltonian V ((energyToSphereCLE hV hh).symm u) =
      (2 * h) • ((energyToSphereCLE hV hh).symm.symm.toContinuousLinearMap.adjoint u) := by
  rw [ContinuousLinearEquiv.symm_symm, adjoint_energyToSphereCLE hV hh]
  simp only [ContinuousLinearEquiv.coe_coe, energyToSphereCLE_apply, energyToSphereCLM_apply,
    energyToSphereCLE_symm_apply hV hh, gradHamiltonian_def, qPart_mkPhase, pPart_mkPhase,
    map_smul, ← mkPhase_smul]
  have hunit : IsUnit (CFC.sqrt V).det := by
    have hdet : (CFC.sqrt V).det ^ 2 = V.det := by
      have hm := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg)
      rw [Matrix.det_mul, ← sq] at hm
      exact hm
    have hVdet : V.det ≠ 0 := hV.det_pos.ne'
    exact isUnit_iff_ne_zero.mpr (fun h0 ↦ hVdet (by rw [← hdet, h0]; norm_num))
  have hmul : V * (CFC.sqrt V)⁻¹ = CFC.sqrt V := by
    calc V * (CFC.sqrt V)⁻¹
        = (CFC.sqrt V * CFC.sqrt V) * (CFC.sqrt V)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]
      _ = CFC.sqrt V * (CFC.sqrt V * (CFC.sqrt V)⁻¹) := mul_assoc _ _ _
      _ = CFC.sqrt V := by rw [Matrix.mul_nonsing_inv _ hunit, mul_one]
  have hq : Matrix.toEuclideanLin V (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart u)) =
      Matrix.toEuclideanLin (CFC.sqrt V) (qPart u) := by
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) V).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹)) (qPart u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) (qPart u)
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) V *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) := by
      rw [← map_mul, hmul]
    exact congrArg (· (qPart u)) hcomp
  have h2h : 0 < 2 * h := by positivity
  have hsqrt : Real.sqrt (2 * h) ≠ 0 := (Real.sqrt_pos.mpr h2h).ne'
  have hcoeff : Real.sqrt (2 * h) = (2 * h) * (Real.sqrt (2 * h))⁻¹ := by
    calc Real.sqrt (2 * h)
        = (Real.sqrt (2 * h) * Real.sqrt (2 * h)) * (Real.sqrt (2 * h))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hsqrt, mul_one]
      _ = (2 * h) * (Real.sqrt (2 * h))⁻¹ := by rw [Real.mul_self_sqrt h2h.le]
  rw [hq, smul_smul, smul_smul]
  conv_lhs => rw [hcoeff]

private lemma lintegral_gradHamiltonian_inv_of_forall_ne {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) {v : PhaseSpace N} (hv : ‖v‖ = 1)
    {s : Set (Metric.sphere (0 : PhaseSpace N) 1)} (hs : MeasurableSet s)
    (hvs : ∀ x ∈ s, (x : PhaseSpace N) ≠ v) :
    ∫⁻ y in ((energyToSphereCLE hV hh).symm '' (((↑) : Metric.sphere (0 : PhaseSpace N) 1 →
        PhaseSpace N) '' s)), ENNReal.ofReal ‖gradHamiltonian V y‖⁻¹ ∂μHE[2 * N - 1] =
      ENNReal.ofReal (|(energyToSphereCLE hV hh).symm.toLinearMap.det| * (2 * h)⁻¹) *
        μHE[2 * N - 1] (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s) := by
  let M : PhaseSpace N ≃L[ℝ] PhaseSpace N := (energyToSphereCLE hV hh).symm
  let ψ : (ℝ ∙ v)ᗮ → PhaseSpace N := stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → PhaseSpace N)
  let A : Set (PhaseSpace N) := ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s
  let S : Set (ℝ ∙ v)ᗮ := ψ ⁻¹' A
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hdim : finrank ℝ (ℝ ∙ v)ᗮ = 2 * N - 1 := by
    have horth := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv_ne, finrank_phaseSpace] at horth
    omega
  have hA : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.2 hs
  have hd : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hS : MeasurableSet S := hA.preimage hd.continuous.measurable
  have hψ_image : ψ '' S = A := by
    refine image_preimage_eq_of_subset fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨stereoToFun v y, congrArg Subtype.val (stereo_left_inv hv (hvs y hy))⟩
  have hMψ_image : (M ∘ ψ) '' S = M '' A := by
    rw [image_comp, hψ_image]
  have hd_Mψ : Differentiable ℝ (M ∘ ψ) := M.differentiable.comp hd
  have hfderiv_Mψ : ∀ w, fderiv ℝ (M ∘ ψ) w = M.toContinuousLinearMap.comp (fderiv ℝ ψ w) :=
    fun w ↦ (M.toContinuousLinearMap.hasFDerivAt.comp w (hd w).hasFDerivAt).fderiv
  have hinj_ψ : ∀ w, Injective (fderiv ℝ ψ w) :=
    fun w ↦ TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv w
  have hinj_Mψ : ∀ w, Injective (fderiv ℝ (M ∘ ψ) w) := fun w ↦ by
    rw [hfderiv_Mψ w]
    exact M.injective.comp (hinj_ψ w)
  have hψ_injOn : InjOn ψ S := (Function.LeftInverse.injective (stereo_right_inv hv)).injOn
  have hMψ_injOn : InjOn (M ∘ ψ) S := fun w₁ hw₁ w₂ hw₂ heq ↦
    hψ_injOn hw₁ hw₂ (M.injective heq)
  have hL := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hS
    (fun w _ ↦ hd_Mψ w) (fun w _ ↦ hinj_Mψ w) hMψ_injOn
    (fun y ↦ ENNReal.ofReal ‖gradHamiltonian V y‖⁻¹)
  rw [hMψ_image, hdim] at hL
  have hR := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hS
    (fun w _ ↦ hd w) (fun w _ ↦ hinj_ψ w) hψ_injOn (fun _ ↦ (1 : ℝ≥0∞))
  rw [hψ_image, hdim, setLIntegral_one] at hR
  simp only [mul_one] at hR
  have hint_eq : ∀ w : (ℝ ∙ v)ᗮ,
      ENNReal.ofReal (fderiv ℝ (M ∘ ψ) w).normDet * ENNReal.ofReal ‖gradHamiltonian V (M (ψ w))‖⁻¹ =
        ENNReal.ofReal (|M.toLinearMap.det| * (2 * h)⁻¹) *
          ENNReal.ofReal (fderiv ℝ ψ w).normDet := fun w ↦ by
    let u : PhaseSpace N := ψ w
    have hu_mem : u ∈ Metric.sphere (0 : PhaseSpace N) 1 := stereoInvFunAux_mem hv w.2
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.trans_ne one_ne_zero)
    have hnorm_nhds : ∀ᶠ y in 𝓝 w, ‖ψ y‖ = ‖ψ w‖ := Eventually.of_forall fun y ↦ by
      have hy_norm : ‖ψ y‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv y.2)
      rw [hy_norm, hu_norm]
    have horth : ∀ z, fderiv ℝ ψ w z ∈ (ℝ ∙ u)ᗮ := fun z ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (IsLocalExtr.inner_fderiv_eq_zero (Or.inl (hnorm_nhds.mono fun _ hy ↦ hy.ge)) z)
    let L : (ℝ ∙ v)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ := (fderiv ℝ ψ w).toLinearMap.codRestrict (ℝ ∙ u)ᗮ horth
    have hcomp_lin :
        (M.toContinuousLinearMap.comp (ℝ ∙ u)ᗮ.subtypeL).toLinearMap ∘ₗ L =
          (fderiv ℝ (M ∘ ψ) w).toLinearMap := by
      ext z
      simp [L, hfderiv_Mψ w]
    have hdim_u : finrank ℝ (ℝ ∙ v)ᗮ = finrank ℝ (ℝ ∙ u)ᗮ := by
      have horth_u := (ℝ ∙ u).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hu_ne, finrank_phaseSpace] at horth_u
      omega
    have hdet_comp :
        (fderiv ℝ (M ∘ ψ) w).normDet =
          (M.toContinuousLinearMap.comp (ℝ ∙ u)ᗮ.subtypeL).normDet * (fderiv ℝ ψ w).normDet := by
      rw [← hcomp_lin, LinearMap.normDet_comp_of_finrank_eq _ _ hdim_u,
        LinearMap.normDet_codRestrict]
    have hdet_orth := MeasureTheory.normDet_comp_orthogonal_span_singleton_subtypeL hu_norm M
    have hgrad := gradHamiltonian_symm_energyToSphereCLE hV hh u
    have hgrad_ne : gradHamiltonian V (M u) ≠ 0 := by
      refine gradHamiltonian_ne_zero hh ?_
      rw [mem_energySurface_iff_energyToSphereCLM_mem_sphere hV hh, ← energyToSphereCLE_apply hV hh]
      simpa [M] using hu_mem
    have hgrad_norm : 0 < ‖gradHamiltonian V (M u)‖ := norm_pos_iff.mpr hgrad_ne
    have hadj : M.symm.toContinuousLinearMap.adjoint u =
        (2 * h)⁻¹ • gradHamiltonian V (M u) := by
      rw [hgrad, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hadj_norm : ‖M.symm.toContinuousLinearMap.adjoint u‖ =
        (2 * h)⁻¹ * ‖gradHamiltonian V (M u)‖ := by
      rw [hadj, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hscalar :
        (fderiv ℝ (M ∘ ψ) w).normDet * ‖gradHamiltonian V (M u)‖⁻¹ =
          (|M.toLinearMap.det| * (2 * h)⁻¹) * (fderiv ℝ ψ w).normDet := by
      rw [hdet_comp, hdet_orth, hadj_norm]
      calc (|M.toLinearMap.det| * ((2 * h)⁻¹ * ‖gradHamiltonian V (M u)‖) *
              (fderiv ℝ ψ w).normDet) * ‖gradHamiltonian V (M u)‖⁻¹
          = (|M.toLinearMap.det| * (2 * h)⁻¹) * (fderiv ℝ ψ w).normDet *
              (‖gradHamiltonian V (M u)‖ * ‖gradHamiltonian V (M u)‖⁻¹) := by ring
        _ = (|M.toLinearMap.det| * (2 * h)⁻¹) * (fderiv ℝ ψ w).normDet := by
              rw [mul_inv_cancel₀ hgrad_norm.ne', mul_one]
    rw [← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), hscalar,
      ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (by positivity))]
  have hmeas_ψ : Measurable fun w ↦ ENNReal.ofReal (fderiv ℝ ψ w).normDet :=
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ ψ)).ennreal_ofReal
  rw [hL]
  refine (setLIntegral_congr_fun hS fun w _ ↦ hint_eq w).trans ?_
  rw [lintegral_const_mul _ hmeas_ψ, ← hR]

/-- Area-formula identification of `liouvilleUnnormalized V h` with a constant multiple of the
pushforward of `(volume : Measure (PhaseSpace N)).toSphere` under `sphereEquivEnergy hV hh`. -/
theorem liouvilleUnnormalized_eq_smul_map_toSphere {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) :
    liouvilleUnnormalized V h =
      ENNReal.ofReal (|(energyToSphereCLE hV hh).symm.toLinearMap.det| * (2 * h)⁻¹) •
        ((volume : Measure (PhaseSpace N)).toSphere.map (sphereEquivEnergy hV hh)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have : IsEmpty (energySurface V h) := ⟨fun ⟨ψ, hψ⟩ ↦ by
      have h0 : ψ = 0 := Subsingleton.elim ψ 0
      rw [mem_energySurface_iff, h0] at hψ
      simp [hamiltonian_def] at hψ
      linarith⟩
    ext s
    simp [Set.eq_empty_of_isEmpty s]
  have : NeZero N := ⟨hNpos.ne'⟩
  let φ := sphereEquivEnergy hV hh
  let M := (energyToSphereCLE hV hh).symm
  let c : ℝ≥0∞ := ENNReal.ofReal (|M.toLinearMap.det| * (2 * h)⁻¹)
  have hEnergy_eq : energySurface V h = hamiltonian V ⁻¹' {h} :=
    Set.ext fun ψ ↦ mem_energySurface_iff V h ψ
  have hEnergy_closed : IsClosed (energySurface V h) :=
    hEnergy_eq ▸ isClosed_singleton.preimage (continuous_hamiltonian V)
  have hEnergy_meas : MeasurableSet (energySurface V h) := hEnergy_closed.measurableSet
  ext B hB
  let s : Set (Metric.sphere (0 : PhaseSpace N) 1) := φ ⁻¹' B
  have hs : MeasurableSet s := hB.preimage φ.continuous.measurable
  have hB_eq : φ '' s = B := φ.image_preimage B
  have hlhs : liouvilleUnnormalized V h B =
      ∫⁻ y in M '' (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s),
        ENNReal.ofReal ‖gradHamiltonian V y‖⁻¹ ∂μHE[2 * N - 1] := by
    rw [liouvilleUnnormalized_def, withDensity_apply _ hB,
      setLIntegral_subtype hEnergy_meas B fun y ↦ ENNReal.ofReal ‖gradHamiltonian V y‖⁻¹]
    congr 1
    rw [← hB_eq, image_image, image_image]
    ext y
    simp [φ, M, coe_sphereEquivEnergy_apply]
  have hrhs : (c • ((volume : Measure (PhaseSpace N)).toSphere.map φ)) B =
      c * μHE[2 * N - 1] (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s) := by
    rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply φ.continuous.measurable hB,
      TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_phaseSpace,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply]
  rw [hlhs, hrhs]
  let v : PhaseSpace N := gUnit
  have hv : ‖v‖ = 1 := norm_gUnit
  have hvneg : v ≠ -v := fun h0 ↦ by
    have h2 := congrArg (‖· + v‖) h0
    simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v, norm_smul, hv] at h2
    norm_num at h2
  let t : Set (Metric.sphere (0 : PhaseSpace N) 1) := {x | (x : PhaseSpace N) = v}
  have ht : MeasurableSet t := measurableSet_eq_fun measurable_subtype_coe measurable_const
  let s₁ := s ∩ t
  let s₂ := s \ t
  have hs₁ : MeasurableSet s₁ := hs.inter ht
  have hs₂ : MeasurableSet s₂ := hs.diff ht
  let A₁ := ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s₁
  let A₂ := ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s₂
  have hA₁ : MeasurableSet A₁ :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.2 hs₁
  have hA₂ : MeasurableSet A₂ :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.2 hs₂
  have hA_union : ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s = A₁ ∪ A₂ := by
    rw [← image_union, inter_union_sdiff]
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
    exact hx₂.2 (hx_eq ▸ hx₁.2)
  have hMA₁ : MeasurableSet (M '' A₁) :=
    M.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hA₁
  have hMA₂ : MeasurableSet (M '' A₂) :=
    M.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hA₂
  have hMA_disj : Disjoint (M '' A₁) (M '' A₂) :=
    Set.disjoint_iff.2 fun _ ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩ ↦
      Set.disjoint_left.1 hA_disj hy₁ (M.injective (h1.trans h2.symm) ▸ hy₂)
  have h1 := lintegral_gradHamiltonian_inv_of_forall_ne hV hh (v := -v) (by simpa using hv) hs₁
    fun x hx ↦ hx.2.symm ▸ hvneg
  have h2 := lintegral_gradHamiltonian_inv_of_forall_ne hV hh hv hs₂ fun x hx ↦ hx.2
  rw [hA_union, image_union, lintegral_union hMA₂ hMA_disj, measure_union hA_disj hA₂, mul_add]
  dsimp only [c, M, A₁, A₂] at h1 h2 ⊢
  rw [h1, h2]

/-- When `N ≠ 0`, `hV : V.PosDef`, and `0 < h`, the unnormalized Liouville measure has strictly
positive total mass. -/
lemma liouvilleUnnormalized_univ_pos (N : ℕ) [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    0 < liouvilleUnnormalized V h Set.univ := by
  let M := (energyToSphereCLE hV hh).symm
  have hdet_ne : M.toLinearMap.det ≠ 0 := by
    intro h0
    have hker : M.toLinearMap.ker ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0
    exact hker (LinearMap.ker_eq_bot.mpr M.injective)
  have hc_pos : 0 < |M.toLinearMap.det| * (2 * h)⁻¹ :=
    mul_pos (abs_pos.mpr hdet_ne) (inv_pos.mpr (by positivity))
  rw [liouvilleUnnormalized_eq_smul_map_toSphere hV hh, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply (sphereEquivEnergy hV hh).continuous.measurable MeasurableSet.univ,
    preimage_univ]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (toSphere_volume_univ_pos N).ne'

/-- When `hV : V.PosDef` and `0 < h`, the unnormalized Liouville measure has finite total mass. -/
lemma liouvilleUnnormalized_univ_ne_top (N : ℕ) {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    liouvilleUnnormalized V h Set.univ ≠ ⊤ := by
  rw [liouvilleUnnormalized_eq_smul_map_toSphere hV hh, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply (sphereEquivEnergy hV hh).continuous.measurable MeasurableSet.univ,
    preimage_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (toSphere_volume_univ_lt_top N).ne

/-- The normalized Liouville measure `liouvilleMeasure V h` equals the pushforward of
`normalizedToSphere N` along `sphereEquivEnergy hV hh`. -/
theorem liouvilleMeasure_eq_map_normalizedToSphere {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) :
    liouvilleMeasure V h = (normalizedToSphere N).map (sphereEquivEnergy hV hh) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have : IsEmpty (energySurface V h) := ⟨fun ⟨ψ, hψ⟩ ↦ by
      have h0 : ψ = 0 := Subsingleton.elim ψ 0
      rw [mem_energySurface_iff, h0] at hψ
      simp [hamiltonian_def] at hψ
      linarith⟩
    ext s
    simp [Set.eq_empty_of_isEmpty s]
  have : NeZero N := ⟨hNpos.ne'⟩
  let M := (energyToSphereCLE hV hh).symm
  let c : ℝ≥0∞ := ENNReal.ofReal (|M.toLinearMap.det| * (2 * h)⁻¹)
  let S₀ : ℝ≥0∞ := (volume : Measure (PhaseSpace N)).toSphere Set.univ
  have hdet_ne : M.toLinearMap.det ≠ 0 := by
    intro h0
    have hker : M.toLinearMap.ker ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0
    exact hker (LinearMap.ker_eq_bot.mpr M.injective)
  have hc_pos : 0 < |M.toLinearMap.det| * (2 * h)⁻¹ :=
    mul_pos (abs_pos.mpr hdet_ne) (inv_pos.mpr (by positivity))
  have hc_ne : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have huniv : liouvilleUnnormalized V h Set.univ = c * S₀ := by
    rw [liouvilleUnnormalized_eq_smul_map_toSphere hV hh, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply (sphereEquivEnergy hV hh).continuous.measurable MeasurableSet.univ,
      preimage_univ]
  rw [liouvilleMeasure_def, huniv, liouvilleUnnormalized_eq_smul_map_toSphere hV hh, smul_smul,
    ENNReal.mul_inv (Or.inl hc_ne) (Or.inl hc_top)]
  change (c⁻¹ * S₀⁻¹ * c) •
      ((volume : Measure (PhaseSpace N)).toSphere.map (sphereEquivEnergy hV hh)) =
    (normalizedToSphere N).map (sphereEquivEnergy hV hh)
  rw [mul_comm c⁻¹ S₀⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc_ne hc_top, mul_one,
    ← Measure.map_smul S₀⁻¹ (sphereEquivEnergy hV hh).continuous.measurable.aemeasurable,
    ← normalizedToSphere_def]

/-- When `N ≠ 0`, `hV : V.PosDef`, and `0 < h`, `liouvilleMeasure V h` is a probability
measure on `energySurface V h`. -/
lemma isProbabilityMeasure_liouvilleMeasure (N : ℕ) [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (liouvilleMeasure V h) := by
  have := isProbabilityMeasure_normalizedToSphere N
  rw [liouvilleMeasure_eq_map_normalizedToSphere hV hh]
  exact (Measure.isProbabilityMeasure_map_iff
    (sphereEquivEnergy hV hh).continuous.measurable.aemeasurable).mpr inferInstance

/-- When `hV : V.PosDef` and `0 < h`, `liouvilleMeasure V h` is positive on nonempty open subsets
of `energySurface V h`. -/
lemma isOpenPosMeasure_liouvilleMeasure (N : ℕ) {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    (liouvilleMeasure V h).IsOpenPosMeasure := by
  have := isOpenPosMeasure_normalizedToSphere N
  rw [liouvilleMeasure_eq_map_normalizedToSphere hV hh]
  exact (sphereEquivEnergy hV hh).continuous.isOpenPosMeasure_map
    (sphereEquivEnergy hV hh).surjective

end AreaFormulaLiouville

section Invariance

variable {N : ℕ}

/-- Every linear isometry equivalence of `PhaseSpace N` induces a measure-preserving
self-map of the unit sphere w.r.t. `(volume : Measure (PhaseSpace N)).toSphere`. -/
theorem measurePreserving_toSphere_of_linearIsometryEquiv
    (e : PhaseSpace N ≃ₗᵢ[ℝ] PhaseSpace N) :
    MeasurePreserving e.unitSphereEquiv
      (volume : Measure (PhaseSpace N)).toSphere
      (volume : Measure (PhaseSpace N)).toSphere := by
  refine ⟨e.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  ext s hs
  have hpre_meas : MeasurableSet (e.unitSphereEquiv ⁻¹' s) :=
    hs.preimage e.isometry_unitSphereEquiv.continuous.measurable
  rw [Measure.map_apply e.isometry_unitSphereEquiv.continuous.measurable hs,
    Measure.toSphere_apply' _ hpre_meas, Measure.toSphere_apply' _ hs]
  congr 1
  have himg : ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ''
      (e.unitSphereEquiv ⁻¹' s) =
      e.symm '' (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s) := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.unitSphereEquiv x, ⟨e.unitSphereEquiv x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e.symm.unitSphereEquiv x, ?_, by simp⟩
      have heq : e.unitSphereEquiv (e.symm.unitSphereEquiv x) = x := Subtype.ext (by simp)
      rwa [heq]
  have hcone : Ioo (0 : ℝ) 1 •
      (e.symm '' (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s)) =
      e.symm '' (Ioo (0 : ℝ) 1 •
        (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s)) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨r • z, ⟨r, hr, z, hz, rfl⟩, by dsimp; rw [map_smul]⟩
    · rintro ⟨_, ⟨r, hr, z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, e.symm z, ⟨z, hz, rfl⟩, by dsimp; rw [map_smul]⟩
  rw [himg, hcone]
  have hpre_eq : e.symm '' (Ioo (0 : ℝ) 1 •
      (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 •
        (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) '' s)) := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨e y, hy, by simp⟩⟩
  rw [hpre_eq, show (⇑e : PhaseSpace N → PhaseSpace N) = e.toMeasurableEquiv from rfl,
    ← e.toMeasurableEquiv.measurableEmbedding.map_apply,
    show (⇑e.toMeasurableEquiv : PhaseSpace N → PhaseSpace N) = e from rfl,
    e.measurePreserving.map_eq]

/-- Every linear isometry equivalence of `PhaseSpace N` induces a measure-preserving
self-map of the unit sphere w.r.t. `normalizedToSphere N`. -/
theorem measurePreserving_normalizedToSphere_of_linearIsometryEquiv
    (e : PhaseSpace N ≃ₗᵢ[ℝ] PhaseSpace N) :
    MeasurePreserving e.unitSphereEquiv (normalizedToSphere N) (normalizedToSphere N) := by
  refine ⟨e.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  rw [normalizedToSphere_def,
    Measure.map_smul _ e.isometry_unitSphereEquiv.continuous.measurable.aemeasurable,
    (measurePreserving_toSphere_of_linearIsometryEquiv e).map_eq]

/-- Any continuous linear automorphism `T : PhaseSpace N ≃L[ℝ] PhaseSpace N` preserving the
Hamiltonian `H` preserves `liouvilleMeasure V h` on `energySurface V h`. -/
theorem measurePreserving_liouvilleMeasure_of_preserves_hamiltonian
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ} (hh : 0 < h)
    (T : PhaseSpace N ≃L[ℝ] PhaseSpace N) (hT : ∀ ψ, hamiltonian V (T ψ) = hamiltonian V ψ) :
    MeasurePreserving
      (fun ψ : energySurface V h ↦
        (⟨T ψ.1, by
          rw [mem_energySurface_iff, hT, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h))
      (liouvilleMeasure V h) (liouvilleMeasure V h) := by
  let E := energyToSphereCLE hV hh
  let Ocle : PhaseSpace N ≃L[ℝ] PhaseSpace N := (E.symm.trans T).trans E
  have hOnorm : ∀ u : PhaseSpace N, ‖Ocle u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖Ocle u‖ ^ 2 = ‖u‖ ^ 2 := by
      calc ‖Ocle u‖ ^ 2
          = ‖energyToSphereCLM V h (T (E.symm u))‖ ^ 2 := by
              simp [Ocle, E, energyToSphereCLE_apply]
        _ = hamiltonian V (T (E.symm u)) / h := norm_sq_energyToSphereCLM hV hh _
        _ = hamiltonian V (E.symm u) / h := by rw [hT]
        _ = ‖energyToSphereCLM V h (E.symm u)‖ ^ 2 := (norm_sq_energyToSphereCLM hV hh _).symm
        _ = ‖E (E.symm u)‖ ^ 2 := by rw [← energyToSphereCLE_apply hV hh]
        _ = ‖u‖ ^ 2 := by simp [E]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let O : PhaseSpace N ≃ₗᵢ[ℝ] PhaseSpace N :=
    { Ocle.toLinearEquiv with norm_map' := hOnorm }
  let φ := sphereEquivEnergy hV hh
  let Ton : energySurface V h → energySurface V h := fun ψ ↦
    ⟨T ψ.1, by rw [mem_energySurface_iff, hT, ← mem_energySurface_iff]; exact ψ.2⟩
  have hTon_cont : Continuous Ton :=
    (T.continuous.comp continuous_subtype_val).subtype_mk _
  have hcomm : Ton ∘ φ = φ ∘ O.unitSphereEquiv := by
    funext u
    apply Subtype.ext
    change T ((sphereEquivEnergy hV hh u : energySurface V h) : PhaseSpace N) =
      ((sphereEquivEnergy hV hh (O.unitSphereEquiv u) : energySurface V h) : PhaseSpace N)
    rw [coe_sphereEquivEnergy_apply, coe_sphereEquivEnergy_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    change T ((energyToSphereCLE hV hh).symm u.1) =
      (energyToSphereCLE hV hh).symm
        (energyToSphereCLE hV hh (T ((energyToSphereCLE hV hh).symm u.1)))
    rw [(energyToSphereCLE hV hh).symm_apply_apply]
  refine ⟨hTon_cont.measurable, ?_⟩
  rw [liouvilleMeasure_eq_map_normalizedToSphere hV hh,
    Measure.map_map hTon_cont.measurable φ.continuous.measurable, hcomm,
    ← Measure.map_map φ.continuous.measurable O.isometry_unitSphereEquiv.continuous.measurable,
    (measurePreserving_normalizedToSphere_of_linearIsometryEquiv O).map_eq]

/-- The Hamiltonian flow `hamFlow V t` as a continuous linear equivalence on `PhaseSpace N`. -/
def hamFlowCLE (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : PhaseSpace N ≃L[ℝ] PhaseSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := hamFlow V t
      invFun := hamFlow V (-t)
      left_inv := fun ψ ↦ by
        change ((hamFlow V (-t)).comp (hamFlow V t)) ψ = ψ
        rw [hamFlow_neg_comp, ContinuousLinearMap.id_apply]
      right_inv := fun ψ ↦ by
        change ((hamFlow V t).comp (hamFlow V (-t))) ψ = ψ
        rw [hamFlow_comp_neg, ContinuousLinearMap.id_apply]
      map_add' := map_add (hamFlow V t)
      map_smul' := map_smul (hamFlow V t) }

@[simp] lemma hamFlowCLE_apply (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (ψ : PhaseSpace N) :
    hamFlowCLE V t ψ = hamFlow V t ψ := by rfl

/-- The velocity flip `velFlip` as a continuous linear equivalence on `PhaseSpace N`. -/
def velFlipCLE [NeZero N] : PhaseSpace N ≃L[ℝ] PhaseSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := velFlip
      invFun := velFlip
      left_inv := velFlip_velFlip
      right_inv := velFlip_velFlip
      map_add' := map_add velFlip
      map_smul' := map_smul velFlip }

@[simp] lemma velFlipCLE_apply [NeZero N] (ψ : PhaseSpace N) :
    velFlipCLE ψ = velFlip ψ := by rfl

/-- The one-step jump map `jumpMap V t` as a continuous linear equivalence on `PhaseSpace N`. -/
def jumpMapCLE [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    PhaseSpace N ≃L[ℝ] PhaseSpace N :=
  (hamFlowCLE V t).trans velFlipCLE

@[simp] lemma jumpMapCLE_apply [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (ψ : PhaseSpace N) : jumpMapCLE V t ψ = jumpMap V t ψ := by
  rw [jumpMap_apply]
  rfl

/-- Liouville measure `liouvilleMeasure V h` is invariant under the Hamiltonian flow `hamFlow V t`
(`main.tex:304-305`). -/
theorem measurePreserving_hamFlow_onEnergy {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    MeasurePreserving
      (fun ψ : energySurface V h ↦
        (⟨hamFlow V t ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_hamFlow V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h))
      (liouvilleMeasure V h) (liouvilleMeasure V h) :=
  measurePreserving_liouvilleMeasure_of_preserves_hamiltonian hV hh (hamFlowCLE V t)
    (fun ψ ↦ hamiltonian_hamFlow V hV.isHermitian t ψ)

/-- Liouville measure `liouvilleMeasure V h` is invariant under the velocity flip `velFlip`
(`main.tex:304-305`). -/
theorem measurePreserving_velFlip_onEnergy [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving
      (fun ψ : energySurface V h ↦
        (⟨velFlip ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_velFlip, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h))
      (liouvilleMeasure V h) (liouvilleMeasure V h) :=
  measurePreserving_liouvilleMeasure_of_preserves_hamiltonian hV hh velFlipCLE
    (fun ψ ↦ hamiltonian_velFlip V ψ)

/-- Liouville measure `liouvilleMeasure V h` is invariant under the jump map `jumpMap V t`
(`main.tex:304-305`). -/
theorem measurePreserving_jumpMap_onEnergy [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    MeasurePreserving
      (fun ψ : energySurface V h ↦
        (⟨jumpMap V t ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h))
      (liouvilleMeasure V h) (liouvilleMeasure V h) := by
  have hcomp := (measurePreserving_velFlip_onEnergy hV hh).comp
    (measurePreserving_hamFlow_onEnergy hV hh t)
  have heq :
      (fun ψ : energySurface V h ↦
        (⟨velFlip ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_velFlip, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h)) ∘
      (fun ψ : energySurface V h ↦
        (⟨hamFlow V t ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_hamFlow V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h)) =
      (fun ψ : energySurface V h ↦
        (⟨jumpMap V t ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h)) := by
    funext ψ
    exact Subtype.ext (jumpMap_apply V t ψ.1).symm
  exact heq ▸ hcomp

/-- Liouville measure `liouvilleMeasure V h` is invariant for the embedded Markov chain transition
kernel `embeddedKernel hV h ρ`. -/
theorem invariant_embeddedKernel_liouvilleMeasure [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    (embeddedKernel hV h ρ).Invariant (liouvilleMeasure V h) := by
  have := isProbabilityMeasure_liouvilleMeasure N hV hh
  have := isProbabilityMeasure_tauLaw hρ
  rw [ProbabilityTheory.Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  let J : energySurface V h × ℝ → energySurface V h := fun p ↦
    ⟨jumpMap V p.2 p.1.1, by
      rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
      exact p.1.2⟩
  have hJ_cont : Continuous J :=
    ((continuous_jumpMap V).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  let F : energySurface V h → ℝ → ℝ≥0∞ := fun ψ t ↦
    B.indicator (1 : energySurface V h → ℝ≥0∞) (J (ψ, t))
  have hF_meas : Measurable (uncurry F) :=
    (measurable_one.indicator hB).comp hJ_cont.measurable
  have heval : ∀ ψ : energySurface V h,
      embeddedKernel hV h ρ ψ B = ∫⁻ t, F ψ t ∂(tauLaw ρ) := fun ψ ↦ by
    rw [embeddedKernel_apply_eval hV h ρ ψ hB]
    have hmeas_t : Measurable (fun t ↦ J (ψ, t)) :=
      hJ_cont.measurable.comp (measurable_const.prodMk measurable_id)
    have hpre : {t : ℝ | (⟨jumpMap V t ψ.1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ.2⟩ : energySurface V h) ∈ B} = (fun t ↦ J (ψ, t)) ⁻¹' B := rfl
    rw [hpre, ← Measure.map_apply hmeas_t hB, ← lintegral_indicator_one hB,
      lintegral_map (measurable_one.indicator hB) hmeas_t]
  simp_rw [heval]
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hinner : ∀ t : ℝ, ∫⁻ ψ, F ψ t ∂(liouvilleMeasure V h) = liouvilleMeasure V h B :=
    fun t ↦ by
      have hmp := measurePreserving_jumpMap_onEnergy hV hh t
      exact (hmp.lintegral_comp (measurable_one.indicator hB)).trans
        (lintegral_indicator_one hB)
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]

end Invariance

section WeakFeller

/-- Assumption `A2)` (`main.tex:1158-1188`): the embedded Markov kernel `embeddedKernel hV h ρ`
is weak Feller (`IsAssumpA2`), i.e., `ψ ↦ embeddedKernel hV h ρ ψ O` is lower semicontinuous
for every open set `O ⊆ energySurface V h`. -/
theorem isAssumpA2_embeddedKernel {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) (h : ℝ) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    IsAssumpA2 (embeddedKernel hV h ρ) := by
  rw [isAssumpA2_iff]
  intro O hO
  rw [lowerSemicontinuous_iff_le_liminf]
  intro ψ
  let J : energySurface V h × ℝ → energySurface V h := fun p ↦
    ⟨jumpMap V p.2 p.1.1, by
      rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
      exact p.1.2⟩
  have hJ_cont : Continuous J :=
    ((continuous_jumpMap V).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  let f : energySurface V h → ℝ → ℝ≥0∞ := fun ψ' t ↦
    O.indicator (1 : energySurface V h → ℝ≥0∞) (J (ψ', t))
  have hf_meas : ∀ ψ', Measurable (f ψ') := fun ψ' ↦
    (measurable_one.indicator hO.measurableSet).comp
      (hJ_cont.measurable.comp (measurable_const.prodMk measurable_id))
  let g : energySurface V h → ℝ → ℝ≥0∞ := fun ψ' t ↦ ENNReal.ofReal (ρ t) * f ψ' t
  have hg_meas : ∀ ψ', Measurable (g ψ') := fun ψ' ↦
    hρ.measurable.ennreal_ofReal.mul (hf_meas ψ')
  have heval : ∀ ψ' : energySurface V h,
      embeddedKernel hV h ρ ψ' O = ∫⁻ t in Set.Ioi (0 : ℝ), g ψ' t := fun ψ' ↦ by
    rw [embeddedKernel_apply_eval hV h ρ ψ' hO.measurableSet]
    have hmeas_t : Measurable (fun t ↦ J (ψ', t)) :=
      hJ_cont.measurable.comp (measurable_const.prodMk measurable_id)
    have hpre : {t : ℝ | (⟨jumpMap V t ψ'.1, by
          rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
          exact ψ'.2⟩ : energySurface V h) ∈ O} = (fun t ↦ J (ψ', t)) ⁻¹' O := rfl
    rw [hpre, ← Measure.map_apply hmeas_t hO.measurableSet,
      ← lintegral_indicator_one hO.measurableSet,
      lintegral_map (measurable_one.indicator hO.measurableSet) hmeas_t,
      tauLaw_def,
      lintegral_withDensity_eq_lintegral_mul _ hρ.measurable.ennreal_ofReal (hf_meas ψ')]
    rfl
  have hpt : ∀ t : ℝ, g ψ t ≤ liminf (fun ψ' ↦ g ψ' t) (𝓝 ψ) := fun t ↦ by
    by_cases hmem : J (ψ, t) ∈ O
    · have hcont_ψ : Continuous (fun ψ' : energySurface V h ↦ J (ψ', t)) :=
        hJ_cont.comp (continuous_id.prodMk continuous_const)
      have hev : ∀ᶠ ψ' in 𝓝 ψ, ENNReal.ofReal (ρ t) ≤ g ψ' t := by
        filter_upwards [hO.preimage hcont_ψ |>.mem_nhds hmem] with ψ' hψ'
        have hmem' : J (ψ', t) ∈ O := hψ'
        simp [g, f, hmem']
      calc g ψ t = ENNReal.ofReal (ρ t) := by simp [g, f, hmem]
        _ ≤ liminf (fun ψ' ↦ g ψ' t) (𝓝 ψ) := le_liminf_of_le (by isBoundedDefault) hev
    · simp [g, f, hmem]
  calc embeddedKernel hV h ρ ψ O
      = ∫⁻ t in Set.Ioi (0 : ℝ), g ψ t := heval ψ
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), liminf (fun ψ' ↦ g ψ' t) (𝓝 ψ) := lintegral_mono hpt
    _ ≤ liminf (fun ψ' ↦ ∫⁻ t in Set.Ioi (0 : ℝ), g ψ' t) (𝓝 ψ) := lintegral_liminf_le hg_meas
    _ = liminf (fun ψ' ↦ embeddedKernel hV h ρ ψ' O) (𝓝 ψ) := by simp_rw [← heval]

end WeakFeller

end

end Papers.arxiv_1503_04531
