/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the Ambarzumyan's
   theorem for the Quasi-periodic Problem", arXiv:1503.01869v1, https://arxiv.org/abs/1503.01869.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import Papers.arxiv_1503_01869.QuasiPeriodicOperator
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

/-!
# Quadratic Form Bridge for the Quasi-Periodic Sturm–Liouville Operator `L_t(q)`

Connects the quasi-periodic Sturm–Liouville problem on `L²(0, 1)` to a semibounded closed Hermitian
sesquilinear form on `CircleSobolev 1 ℂ` via the unitary gauge `u(x) = e^{itx} w(x)`,
establishing KLMN self-adjointness and compact resolvent for the associated Kato form operator.

## Main declarations

* `Papers.arxiv_1503_01869.circleLpToIoc`: unitary equivalence
  `L²(UnitAddCircle) ≃ₗᵢ[ℂ] L²(Ioc 0 1)`.
* `Papers.arxiv_1503_01869.gaugeUnitary`: unitary gauge `(gaugeUnitary t u)(x) = e^{itx} u(x)`.
* `Papers.arxiv_1503_01869.sobolevInclusion`: compact injective dense-range embedding
  `CircleSobolev 1 ℂ →L[ℂ] L2UnitInterval` twisted by `e^{itx}`.
* `Papers.arxiv_1503_01869.quasiPeriodicForm`: bounded Hermitian sesquilinear form
  `∫_0^1 (conj((D_t u)(x)) (D_t v)(x) + q(x) conj(u(x)) v(x)) dx` on `CircleSobolev 1 ℂ`.
* `Papers.arxiv_1503_01869.isSelfAdjoint_formOperator_quasiPeriodic` and
  `Papers.arxiv_1503_01869.hasCompactResolvent_formOperator_quasiPeriodic`: KLMN
  self-adjointness, lower bound, coercive shift, and compact resolvent of the form operator.

## Source correspondence

Supports the spectral setup for `main.tex` (`arXiv:1503.01869v1`),
Section 1 (self-adjointness of `L_t(q)`, line 127) and Section 2 (Rayleigh variational lower bound
Eq. (6), lines 169–172).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real Topology

namespace Papers.arxiv_1503_01869

/-- Haar measure on the unit circle `ℝ / ℤ`. -/
abbrev HaarUnitCircle : Measure UnitAddCircle :=
  AddCircle.haarAddCircle (T := 1)

/-- Lebesgue measure restricted to `(0, 1]`. -/
abbrev VolUnitInterval : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

lemma fact_one_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma haarUnitCircle_eq_volume : HaarUnitCircle = (volume : Measure UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma measurePreserving_mk_unitCircle :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) VolUnitInterval HaarUnitCircle := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  rw [haarUnitCircle_eq_volume]
  simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0

private lemma measurePreserving_equivIoc_unitCircle :
    MeasurePreserving (fun z : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ))
      HaarUnitCircle VolUnitInterval := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have h1 : MeasurePreserving (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Ioc (0 : ℝ) (0 + 1))) :=
    measurePreserving_subtype_coe (μa := volume) measurableSet_Ioc
  have h2 := AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (0 : ℝ))
  have hcomp := h1.comp h2
  have hvol : volume.restrict (Ioc (0 : ℝ) (0 + 1)) = VolUnitInterval := by
    rw [zero_add]
  rw [← haarUnitCircle_eq_volume, hvol] at hcomp
  exact hcomp

private lemma comp_equivIoc_mk_unitCircle :
    (((↑) : ℝ → UnitAddCircle) ∘ fun z : UnitAddCircle ↦
      (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)) =ᵐ[HaarUnitCircle] id :=
  Eventually.of_forall fun z ↦ by
    have : Fact (0 < (1 : ℝ)) := fact_one_pos
    simpa only [Function.comp_apply, id_eq] using AddCircle.coe_equivIoc (p := 1) (a := 0) (y := z)

/-- Canonical unitary identification between `L²(UnitAddCircle)` and `L²(Ioc 0 1)`. -/
def circleLpToIoc : Lp ℂ 2 HaarUnitCircle ≃ₗᵢ[ℂ] L2UnitInterval :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_mk_unitCircle
    measurePreserving_equivIoc_unitCircle comp_equivIoc_mk_unitCircle

lemma coeFn_circleLpToIoc (F : Lp ℂ 2 HaarUnitCircle) :
    ⇑(circleLpToIoc F) =ᵐ[VolUnitInterval] fun x : ℝ ↦ F (x : UnitAddCircle) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_mk_unitCircle
    measurePreserving_equivIoc_unitCircle comp_equivIoc_mk_unitCircle F

lemma fourierCoeffOn_circleLpToIoc (F : Lp ℂ 2 HaarUnitCircle) (n : ℤ) :
    fourierCoeffOn zero_lt_one (⇑(circleLpToIoc F)) n = fourierCoeff F n := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have hfc := TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 1) 0 (F : UnitAddCircle → ℂ) n
  have hcongr : fourierCoeffOn zero_lt_one (⇑(circleLpToIoc F)) n =
      fourierCoeffOn zero_lt_one (fun x : ℝ ↦ F (x : UnitAddCircle)) n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_circleLpToIoc F] with x hx
    rw [hx]
  rw [hcongr]
  simpa only [zero_add] using hfc.symm

/-- Multiplicative quasi-periodic gauge factor `e^{itx}`. -/
def gaugeFun (t x : ℝ) : ℂ := exp (I * (t : ℂ) * (x : ℂ))

@[simp]
lemma gaugeFun_apply (t x : ℝ) : gaugeFun t x = exp (I * (t : ℂ) * (x : ℂ)) := by
  unfold gaugeFun; rfl

lemma gaugeFun_continuous (t : ℝ) : Continuous (gaugeFun t) := by
  unfold gaugeFun; fun_prop

lemma gaugeFun_contDiff (t : ℝ) : ContDiff ℝ 1 (gaugeFun t) := by
  unfold gaugeFun
  have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ I * (t : ℂ) * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact (Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp hlin

lemma gaugeFun_hasDerivAt (t x : ℝ) :
    HasDerivAt (gaugeFun t) (I * (t : ℂ) * gaugeFun t x) x := by
  unfold gaugeFun
  have hlin : HasDerivAt (fun z : ℝ ↦ I * (t : ℂ) * (z : ℂ)) (I * (t : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (I * (t : ℂ))
  simpa only [mul_comm (I * (t : ℂ)) _] using hlin.cexp

lemma norm_gaugeFun (t x : ℝ) : ‖gaugeFun t x‖ = 1 := by
  simpa only [gaugeFun, show I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * I by
    push_cast; ring] using Complex.norm_exp_ofReal_mul_I (t * x)

lemma gaugeFun_mul_neg (t x : ℝ) : gaugeFun t x * gaugeFun (-t) x = 1 := by
  simp only [gaugeFun, ← exp_add]; push_cast
  rw [show I * (t : ℂ) * (x : ℂ) + I * -(t : ℂ) * (x : ℂ) = 0 by ring, exp_zero]

lemma conj_gaugeFun (t x : ℝ) : conj (gaugeFun t x) = gaugeFun (-t) x := by
  simp only [gaugeFun, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring_nf

private lemma memLp_gaugeMul (t : ℝ) (u : L2UnitInterval) :
    MemLp (fun x : ℝ ↦ gaugeFun t x * u x) 2 VolUnitInterval := by
  refine MemLp.of_le_mul (c := 1) (Lp.memLp u)
    (((gaugeFun_continuous t).aestronglyMeasurable).mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [one_mul, norm_mul, norm_gaugeFun, one_mul]

private def gaugeLinear (t : ℝ) : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun u := (memLp_gaugeMul t u).toLp _
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_gaugeMul t (u + v)).coeFn_toLp,
      (memLp_gaugeMul t u).coeFn_toLp, (memLp_gaugeMul t v).coeFn_toLp,
      Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_gaugeMul t u).toLp _) ((memLp_gaugeMul t v).toLp _)]
      with x h1 h2 h3 hadd1 hadd2
    rw [h1, hadd1, Pi.add_apply, mul_add, ← h2, ← h3, hadd2, Pi.add_apply]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_gaugeMul t (c • u)).coeFn_toLp,
      (memLp_gaugeMul t u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_gaugeMul t u).toLp _)] with x h1 h2 hsm1 hsm2
    simp only [RingHom.id_apply]
    rw [h1, hsm1, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← h2, hsm2, Pi.smul_apply, smul_eq_mul]

/-- Unitary multiplication operator `(gaugeUnitary t u)(x) = e^{itx} u(x)` on `L²(0, 1)`. -/
def gaugeUnitary (t : ℝ) : L2UnitInterval ≃ₗᵢ[ℂ] L2UnitInterval where
  toLinearMap := gaugeLinear t
  invFun := gaugeLinear (-t)
  left_inv u := Lp.ext <| by
    filter_upwards [(memLp_gaugeMul (-t) (gaugeLinear t u)).coeFn_toLp,
      (memLp_gaugeMul t u).coeFn_toLp] with x h1 h2
    dsimp [gaugeLinear] at h1 ⊢
    rw [h1, h2, ← mul_assoc, mul_comm (gaugeFun (-t) x) (gaugeFun t x),
      gaugeFun_mul_neg, one_mul]
  right_inv u := Lp.ext <| by
    filter_upwards [(memLp_gaugeMul t (gaugeLinear (-t) u)).coeFn_toLp,
      (memLp_gaugeMul (-t) u).coeFn_toLp] with x h1 h2
    dsimp [gaugeLinear] at h1 ⊢
    rw [h1, h2, ← mul_assoc, gaugeFun_mul_neg, one_mul]
  norm_map' u := by
    have hsq : ‖gaugeLinear t u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gaugeLinear t u),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u]
      congr 1
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_gaugeMul t u).coeFn_toLp] with x hx
      dsimp only [gaugeLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, RCLike.inner_apply, RCLike.inner_apply, Complex.mul_conj', Complex.mul_conj',
        norm_mul, norm_gaugeFun, one_mul]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

lemma coeFn_gaugeUnitary (t : ℝ) (u : L2UnitInterval) :
    ⇑(gaugeUnitary t u) =ᵐ[VolUnitInterval] fun x : ℝ ↦ gaugeFun t x * u x :=
  (memLp_gaugeMul t u).coeFn_toLp

lemma coeFn_circleSobolev_H1 (w : TauCeti.CircleSobolev 1 ℂ) :
    ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
      (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w))) =ᵐ[VolUnitInterval]
      fun x : ℝ ↦ TauCeti.CircleSobolev.toContinuousMap 1
        (by norm_num : (1 : ℝ) / 2 < 1) w (x : UnitAddCircle) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have htoLp := TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (T := 1)
    (s := 1) (by norm_num : (1 : ℝ) / 2 < 1) w
  have hcont : ⇑(ContinuousMap.toLp 2 HaarUnitCircle ℂ
      (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w)) =ᵐ[HaarUnitCircle]
      ⇑(TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w) :=
    ContinuousMap.coeFn_toLp HaarUnitCircle _
  filter_upwards [coeFn_circleLpToIoc _,
    measurePreserving_mk_unitCircle.quasiMeasurePreserving.ae_eq_comp hcont] with x hx1 hx2
  rw [hx1, htoLp]
  exact hx2

/-- Compact, injective, dense-range embedding `CircleSobolev 1 ℂ →L[ℂ] L2UnitInterval` twisted
by the quasi-periodic gauge `e^{itx}`. -/
def sobolevInclusion (t : ℝ) : TauCeti.CircleSobolev 1 ℂ →L[ℂ] L2UnitInterval :=
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  (gaugeUnitary t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (circleLpToIoc.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((TauCeti.CircleSobolev.toLpₗᵢ (T := 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1))))

lemma sobolevInclusion_injective (t : ℝ) : Function.Injective (sobolevInclusion t) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  exact (gaugeUnitary t).injective.comp
    (circleLpToIoc.injective.comp
      ((TauCeti.CircleSobolev.toLpₗᵢ 1).injective.comp
        (TauCeti.CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 1))))

lemma denseRange_sobolevInclusion (t : ℝ) : DenseRange (sobolevInclusion t) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have hinc : DenseRange
      (TauCeti.CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)) := by
    rw [denseRange_iff_closure_range]
    refine eq_univ_of_subset ?_ TauCeti.CircleSobolev.dense_finite_support_coeff.closure_eq
    refine closure_mono ?_
    rintro a (hfin : (Function.support a.coeff).Finite)
    have hmem : Memℓp
        (fun n ↦ TauCeti.CircleSobolev.weight 1 n • a.coeff n) 2 := by
      rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ ?_
      have h0 : a.coeff n = 0 := by
        by_contra hne
        exact hn (hfin.mem_toFinset.mpr hne)
      simp [h0]
    refine ⟨⟨a.coeff, hmem⟩, TauCeti.CircleSobolev.coeff_injective ?_⟩
    rw [TauCeti.CircleSobolev.coeff_inclusion]
  exact (((gaugeUnitary t).toHomeomorph.surjective.denseRange.comp
    (circleLpToIoc.toHomeomorph.surjective.denseRange.comp
      ((TauCeti.CircleSobolev.toLpₗᵢ 1).toHomeomorph.surjective.denseRange)
      circleLpToIoc.continuous)
    (gaugeUnitary t).continuous).comp hinc
    ((gaugeUnitary t).continuous.comp
      (circleLpToIoc.continuous.comp (TauCeti.CircleSobolev.toLpₗᵢ 1).continuous)))

lemma isCompactOperator_sobolevInclusion (t : ℝ) : IsCompactOperator (sobolevInclusion t) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have hcomp : IsCompactOperator
      (TauCeti.CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)) :=
    TauCeti.CircleSobolev.isCompactOperator_inclusion (E := ℂ) (by norm_num : (0 : ℝ) < 1)
  have h1 := hcomp.clm_comp
    (TauCeti.CircleSobolev.toLpₗᵢ (T := 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have h2 := h1.clm_comp circleLpToIoc.toContinuousLinearEquiv.toContinuousLinearMap
  exact h2.clm_comp (gaugeUnitary t).toContinuousLinearEquiv.toContinuousLinearMap

lemma sobolevInclusion_apply_ae (t : ℝ) (w : TauCeti.CircleSobolev 1 ℂ) :
    ⇑(sobolevInclusion t w) =ᵐ[VolUnitInterval] fun x : ℝ ↦
      gaugeFun t x * TauCeti.CircleSobolev.toContinuousMap 1
        (by norm_num : (1 : ℝ) / 2 < 1) w (x : UnitAddCircle) := by
  unfold sobolevInclusion
  filter_upwards [coeFn_gaugeUnitary t _, coeFn_circleSobolev_H1 w] with x hx1 hx2
  simp only [ContinuousLinearMap.comp_apply] at hx1 ⊢
  exact hx1.trans (congrArg (gaugeFun t x * ·) hx2)

lemma norm_sobolevInclusion (t : ℝ) (w : TauCeti.CircleSobolev 1 ℂ) :
    ‖sobolevInclusion t w‖ = ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  simp [sobolevInclusion]

lemma ae_hasDerivAt_circleSobolev (w : TauCeti.CircleSobolev 1 ℂ) :
    let φ : ℝ → ℂ := fun x ↦
      TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) w (x : UnitAddCircle)
    let g : ℝ → ℂ := ⇑(circleLpToIoc (@TauCeti.CircleSobolev.toLpₗᵢ 1 fact_one_pos
      (@TauCeti.CircleSobolev.derivative 0 1 ℂ _ _ 1 fact_one_pos
        (by norm_num : (0 : ℝ) + 1 ≤ 1) w)))
    AbsolutelyContinuousOnInterval φ 0 1 ∧
      IntervalIntegrable g volume 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ x = φ 0 + ∫ s in (0 : ℝ)..x, g s) ∧
      (∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt φ (g x) x) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  intro φ g
  set F := TauCeti.CircleSobolev.toLpₗᵢ 1
    (TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) w)
  have hg_memLp : MemLp g 2 VolUnitInterval := Lp.memLp _
  have hg_int : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg_memLp.integrable one_le_two
  have hg_fc (n : ℤ) : fourierCoeffOn zero_lt_one g n = (2 * π * I * n : ℂ) * w.coeff n := by
    rw [fourierCoeffOn_circleLpToIoc F n, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ,
      TauCeti.CircleSobolev.coeff_derivative]
    simp [smul_eq_mul]
  have hφ_cont : Continuous φ :=
    (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) w).continuous.comp
      (AddCircle.continuous_mk' 1)
  have hφ_fc (n : ℤ) : fourierCoeffOn zero_lt_one φ n = w.coeff n := by
    have hfc := TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 1) 0
      (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) w :
        UnitAddCircle → ℂ) n
    simpa only [zero_add] using hfc.symm.trans
      (TauCeti.CircleSobolev.fourierCoeff_toContinuousMap 1 (by norm_num) w n)
  let ψ₀ : ℝ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  let c : ℂ := fourierCoeffOn zero_lt_one φ 0 - fourierCoeffOn zero_lt_one ψ₀ 0
  let ψ : ℝ → ℂ := fun x ↦ c + ψ₀ x
  have hψ₀_ac : AbsolutelyContinuousOnInterval ψ₀ 0 1 :=
    hg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) (by simp)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 := by
    have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 1 := by
      simp only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
      exact tendsto_const_nhds
    exact hc_ac.add hψ₀_ac
  have hψ_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt ψ (g x) x := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with x hx hxmem
    exact (hx (uIoc_subset_uIcc hxmem) 0 (by simp)).const_add c
  have hψ_per : ψ 0 = ψ 1 := by
    have hg0 : ∫ x in (0 : ℝ)..1, g x = 0 := by
      have h0 := hg_fc 0
      rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at h0
      simpa using h0
    simp only [ψ, ψ₀, intervalIntegral.integral_same, hg0, add_zero]
  have hψ_fc (n : ℤ) : fourierCoeffOn zero_lt_one ψ n = fourierCoeffOn zero_lt_one φ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hconst : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 := intervalIntegrable_const
      rw [TauCeti.fourierCoeffOn_add zero_lt_one hconst hψ₀_ac.continuousOn.intervalIntegrable]
      have hc0 : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ c) 0 = c := by
        simp [fourierCoeffOn_eq_integral]
      rw [hc0]; simp [c]
    · have hd := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hψ_ac hψ_deriv
        hψ_per n
      rw [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, div_one, smul_eq_mul,
        hg_fc n, ← hφ_fc n] at hd
      have hne : (2 * π * I * (n : ℂ)) ≠ 0 := by
        simp [hn, Real.pi_ne_zero, I_ne_zero]
      exact mul_left_cancel₀ hne hd.symm
  have heq : EqOn φ ψ (Icc (0 : ℝ) 1) :=
    TauCeti.eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one (by simpa using hφ_cont.continuousOn)
      hψ_ac.continuousOn (fun n ↦ (hψ_fc n).symm)
  have hc_eq : c = φ 0 := by
    have h0 := heq (left_mem_Icc.mpr zero_le_one)
    simpa [ψ, ψ₀] using h0.symm
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hψ_ac.congr (fun x hx ↦ (heq (by simpa using hx)).symm)
  have hφ_int : ∀ x ∈ Icc (0 : ℝ) 1, φ x = φ 0 + ∫ s in (0 : ℝ)..x, g s := fun x hx ↦ by
    rw [heq hx]
    dsimp only [ψ, ψ₀]
    rw [hc_eq]
  have hφ_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt φ (g x) x := by
    have hae1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hψ_deriv, hae1] with x hx hx1 hxmem
    rw [uIoc_of_le zero_le_one] at hxmem
    have hmem_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx1⟩
    have hd := hx (by rwa [uIoc_of_le zero_le_one])
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hmem_oo.1 hmem_oo.2] with z hz
    exact heq hz
  exact ⟨hφ_ac, hg_int, hφ_int, hφ_deriv⟩

/-- Gauge-covariant derivative `D_t = d/dx + i t` from `CircleSobolev 1 ℂ` to `CircleSobolev 0 ℂ`.
-/
def covariantDeriv (t : ℝ) : TauCeti.CircleSobolev 1 ℂ →L[ℂ] TauCeti.CircleSobolev 0 ℂ :=
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) +
    (I * (t : ℂ)) • TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)

lemma covariantDeriv_apply (t : ℝ) (w : TauCeti.CircleSobolev 1 ℂ) :
    covariantDeriv t w =
      @TauCeti.CircleSobolev.derivative 0 1 ℂ _ _ 1 fact_one_pos
        (by norm_num : (0 : ℝ) + 1 ≤ 1) w +
      (I * (t : ℂ)) • TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w := by
  unfold covariantDeriv
  rfl

/-- Free quadratic form `q₀(u, v) = ∫_0^1 conj(D_t u) (D_t v)` on `CircleSobolev 1 ℂ`. -/
def freeForm (t : ℝ) :
    TauCeti.CircleSobolev 1 ℂ →L⋆[ℂ] TauCeti.CircleSobolev 1 ℂ →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compSL (TauCeti.CircleSobolev 1 ℂ) (TauCeti.CircleSobolev 0 ℂ)
      (TauCeti.CircleSobolev 1 ℂ →L[ℂ] ℂ) (RingHom.id ℂ) (starRingEnd ℂ))
    (ContinuousLinearMap.toSesqForm (covariantDeriv t))) (covariantDeriv t)

@[simp]
lemma freeForm_apply (t : ℝ) (u v : TauCeti.CircleSobolev 1 ℂ) :
    freeForm t u v = ⟪covariantDeriv t u, covariantDeriv t v⟫_ℂ := by
  simp [freeForm, ContinuousLinearMap.compSL_apply, ContinuousLinearMap.toSesqForm_apply_coe]

lemma freeForm_herm (t : ℝ) (u v : TauCeti.CircleSobolev 1 ℂ) :
    conj (freeForm t u v) = freeForm t v u := by
  simp [freeForm_apply, inner_conj_symm]

lemma freeForm_nonneg (t : ℝ) (u : TauCeti.CircleSobolev 1 ℂ) :
    0 ≤ (freeForm t u u).re := by
  rw [freeForm_apply, ← RCLike.re_to_complex]
  exact inner_self_nonneg

private lemma freeForm_shifted_coercive (t : ℝ) :
    (MagneticSchrodinger.shiftedForm (sobolevInclusion t) (freeForm t) 1).IsSesqCoercive := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  set C₀ : ℝ := 2 + 2 * (1 / (2 * π)) ^ 2 * (2 + 2 * t ^ 2)
  have hC₀ : 0 < C₀ := by positivity
  set α : ℝ := C₀⁻¹
  have hα : 0 < α := inv_pos.mpr hC₀
  refine ⟨α, hα, fun u ↦ ?_⟩
  have hnorm_u : ‖u‖ ^ 2 ≤
      2 * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
      2 * (1 / (2 * π)) ^ 2 *
        ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 :=
    TauCeti.CircleSobolev.norm_sq_le_of_derivative 1 (by norm_num : (0 : ℝ) + 1 = 1) u
  have hder : TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u =
      covariantDeriv t u - (I * (t : ℂ)) •
        TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u := by
    simp [covariantDeriv]
  have hnorm_der : ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 ≤
      2 * ‖covariantDeriv t u‖ ^ 2 + 2 * t ^ 2 *
        ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 := by
    rw [hder]
    have htri := norm_sub_le (covariantDeriv t u)
      ((I * (t : ℂ)) • TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
    have hnorm_it : ‖(I * (t : ℂ))‖ = |t| := by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_smul, hnorm_it] at htri
    have hsq_tri :
        ‖covariantDeriv t u - (I * (t : ℂ)) •
            TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 ≤
          (‖covariantDeriv t u‖ + |t| *
            ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖covariantDeriv t u‖ - |t| *
      ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖), sq_abs t]
  have hfree : (freeForm t u u).re = ‖covariantDeriv t u‖ ^ 2 := by
    rw [freeForm_apply]
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (covariantDeriv t u)).symm
  have hshift : (MagneticSchrodinger.shiftedForm (sobolevInclusion t) (freeForm t) 1 u u).re =
      ‖covariantDeriv t u‖ ^ 2 +
        ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 := by
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.ofReal_one, one_mul,
      hfree, ← norm_sobolevInclusion t u]
    simpa only [RCLike.re_to_complex] using
      congrArg (‖covariantDeriv t u‖ ^ 2 + ·)
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t u)).symm
  rw [RCLike.re_to_complex, hshift]
  have hM : ‖u‖ ^ 2 ≤ C₀ *
      (‖covariantDeriv t u‖ ^ 2 +
        ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2) := by
    have hstep : 2 * (1 / (2 * π)) ^ 2 *
        ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 ≤
        2 * (1 / (2 * π)) ^ 2 * (2 * ‖covariantDeriv t u‖ ^ 2 + 2 * t ^ 2 *
          ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_der (by positivity)
    have hnonneg1 : 0 ≤ (2 + 2 * (1 / (2 * π)) ^ 2 * (2 * t ^ 2)) *
        ‖covariantDeriv t u‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hnonneg2 : 0 ≤ (2 * (1 / (2 * π)) ^ 2 * 2) *
        ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    dsimp only [C₀]
    linarith
  calc α * ‖u‖ ^ 2 ≤ α * (C₀ *
        (‖covariantDeriv t u‖ ^ 2 +
          ‖TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hM hα.le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC₀.ne', one_mul]

private lemma integrable_potential_prod (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    IntervalIntegrable (fun x : ℝ ↦ (q x : ℂ) *
      conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) u
        (x : UnitAddCircle)) *
      TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) v
        (x : UnitAddCircle)) volume 0 1 := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  have hqI : IntervalIntegrable (fun x : ℝ ↦ (q x : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hq.ofReal
  have hc1 : ContinuousOn (fun x : ℝ ↦ conj (TauCeti.CircleSobolev.toContinuousMap 1
      (by norm_num) u (x : UnitAddCircle))) (uIcc 0 1) :=
    (Complex.continuous_conj.comp ((TauCeti.CircleSobolev.toContinuousMap 1
      (by norm_num) u).continuous.comp (AddCircle.continuous_mk' 1))).continuousOn
  have hc2 : ContinuousOn (fun x : ℝ ↦ TauCeti.CircleSobolev.toContinuousMap 1
      (by norm_num) v (x : UnitAddCircle)) (uIcc 0 1) :=
    ((TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v).continuous.comp
      (AddCircle.continuous_mk' 1)).continuousOn
  exact ((hqI.mul_continuousOn hc1).mul_continuousOn hc2).congr fun x _ ↦ rfl

private def potentialSesqLinear (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    TauCeti.CircleSobolev 1 ℂ →ₛₗ[starRingEnd ℂ] TauCeti.CircleSobolev 1 ℂ →ₗ[ℂ] ℂ :=
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  { toFun := fun u ↦
      { toFun := fun v ↦
          ∫ x in (0 : ℝ)..1, (q x : ℂ) *
            conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u (x : UnitAddCircle)) *
            TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle)
        map_add' := fun v₁ v₂ ↦ by
          have hi₁ := integrable_potential_prod q hq u v₁
          have hi₂ := integrable_potential_prod q hq u v₂
          rw [← intervalIntegral.integral_add hi₁ hi₂]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [map_add, ContinuousMap.add_apply]; ring
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          ring }
    map_add' := fun u₁ u₂ ↦ by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      have hi₁ := integrable_potential_prod q hq u₁ v
      have hi₂ := integrable_potential_prod q hq u₂ v
      rw [← intervalIntegral.integral_add hi₁ hi₂]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [map_add, ContinuousMap.add_apply]; ring
    map_smul' := fun c u ↦ by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, map_mul]
      ring }

private lemma norm_potentialSesqLinear_le (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    ‖potentialSesqLinear q hq u v‖ ≤
      (∫ x in (0 : ℝ)..1, |q x|) *
        (√(∑' n, TauCeti.CircleSobolev.weight (-(2 * (1 : ℝ))) n)) ^ 2 * ‖u‖ * ‖v‖ := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  set C₁ := √(∑' n, TauCeti.CircleSobolev.weight (-(2 * (1 : ℝ))) n)
  have hC₁ : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hu := TauCeti.CircleSobolev.norm_toContinuousMap_le 1 (by norm_num : (1 : ℝ) / 2 < 1) u
  have hv := TauCeti.CircleSobolev.norm_toContinuousMap_le 1 (by norm_num : (1 : ℝ) / 2 < 1) v
  have hqnorm : IntervalIntegrable (fun x : ℝ ↦ |q x|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hq.norm
  have hpt : ∀ x : ℝ,
      ‖(q x : ℂ) * conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u
          (x : UnitAddCircle)) *
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle)‖ ≤
        |q x| * (C₁ ^ 2 * ‖u‖ * ‖v‖) := fun x ↦ by
    have hbu : ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u (x : UnitAddCircle)‖ ≤
        C₁ * ‖u‖ :=
      (ContinuousMap.norm_coe_le_norm _ _).trans hu
    have hbv : ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle)‖ ≤
        C₁ * ‖v‖ :=
      (ContinuousMap.norm_coe_le_norm _ _).trans hv
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    calc |q x| * ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u (x : UnitAddCircle)‖ *
          ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle)‖
        ≤ |q x| * (C₁ * ‖u‖) * (C₁ * ‖v‖) := by
          gcongr
      _ = |q x| * (C₁ ^ 2 * ‖u‖ * ‖v‖) := by ring
  have hint := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ ↦ (q x : ℂ) *
      conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u (x : UnitAddCircle)) *
      TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle))
    zero_le_one
  have hle : ∫ x in (0 : ℝ)..1,
      ‖(q x : ℂ) * conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u
          (x : UnitAddCircle)) *
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) v (x : UnitAddCircle)‖ ≤
      ∫ x in (0 : ℝ)..1, |q x| * (C₁ ^ 2 * ‖u‖ * ‖v‖) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (hqnorm.mul_const _) fun x _ ↦
      hpt x
    exact (integrable_potential_prod q hq u v).norm
  have heq : ∫ x in (0 : ℝ)..1, |q x| * (C₁ ^ 2 * ‖u‖ * ‖v‖) =
      (∫ x in (0 : ℝ)..1, |q x|) * (C₁ ^ 2 * ‖u‖ * ‖v‖) :=
    intervalIntegral.integral_mul_const _ _
  calc ‖potentialSesqLinear q hq u v‖ ≤ _ := hint
    _ ≤ _ := hle.trans_eq (by rw [heq]; ring)

/-- Potential sesquilinear form `b_q(u, v) = ∫_0^1 q(x) conj(u(x)) v(x) dx` on `CircleSobolev 1 ℂ`.
-/
def potentialForm (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    TauCeti.CircleSobolev 1 ℂ →L⋆[ℂ] TauCeti.CircleSobolev 1 ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (potentialSesqLinear q hq)
    ((∫ x in (0 : ℝ)..1, |q x|) *
      (√(∑' n, TauCeti.CircleSobolev.weight (-(2 * (1 : ℝ))) n)) ^ 2)
    (norm_potentialSesqLinear_le q hq)

@[simp]
lemma potentialForm_apply (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    potentialForm q hq u v =
      ∫ x in (0 : ℝ)..1, (q x : ℂ) *
        conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) u
          (x : UnitAddCircle)) *
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) v
          (x : UnitAddCircle) := by
  unfold potentialForm potentialSesqLinear
  simp [LinearMap.mkContinuous₂_apply]

lemma potentialForm_herm (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    conj (potentialForm q hq u v) = potentialForm q hq v u := by
  rw [potentialForm_apply, potentialForm_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

private lemma potentialForm_relBound (t : ℝ) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    ∃ c : ℝ, ∀ u : TauCeti.CircleSobolev 1 ℂ,
      |(potentialForm q hq u u).re| ≤
        (1 / 2 : ℝ) * (freeForm t u u).re + c * ‖sobolevInclusion t u‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  set Q : ℝ := ∫ x in (0 : ℝ)..1, |q x|
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  set M₀ : ℝ := √(∑' n, TauCeti.CircleSobolev.weight (-(2 * (3 / 4 : ℝ))) n)
  set K₀ : ℝ := 2 + 2 * (1 / (2 * π)) ^ 2 * (2 * t ^ 2)
  set K₁ : ℝ := 4 * (1 / (2 * π)) ^ 2
  set A : ℝ := 2 * Q * M₀ ^ 2 * K₁ + 1
  have hA : 0 < A := by positivity
  set ε : ℝ := (2 * √A)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨C, _, hEhr⟩ := TauCeti.CircleSobolev.exists_norm_inclusion_le (E := ℂ)
    (r := 0) (t := 3 / 4) (s := 1) (by norm_num) (by norm_num) hε
  set c : ℝ := Q * M₀ ^ 2 * (2 * ε ^ 2 * K₀ + 2 * C ^ 2)
  refine ⟨c, fun u ↦ ?_⟩
  have hdiag : |(potentialForm q hq u u).re| ≤
      Q * ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) u‖ ^ 2 := by
    rw [potentialForm_apply]
    refine ((Complex.abs_re_le_norm _).trans
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one)).trans ?_
    have hpt : ∀ x : ℝ,
        ‖(q x : ℂ) * conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u
            (x : UnitAddCircle)) *
          TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u (x : UnitAddCircle)‖ ≤
          |q x| * ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num) u‖ ^ 2 := fun x ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
        mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm _ _) 2) (abs_nonneg _)
    have hqnorm : IntervalIntegrable (fun x : ℝ ↦ |q x|) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hq.norm
    exact (intervalIntegral.integral_mono_on zero_le_one
      (integrable_potential_prod q hq u u).norm (hqnorm.mul_const _) fun x _ ↦ hpt x).trans_eq
      (intervalIntegral.integral_mul_const _ _)
  have hM₀ : ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) u‖ ≤
      M₀ * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) u‖ := by
    rw [← TauCeti.CircleSobolev.toContinuousMap_inclusion (T := 1)
      (by norm_num : (1 : ℝ) / 2 < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) u]
    exact TauCeti.CircleSobolev.norm_toContinuousMap_le 1 (by norm_num : (1 : ℝ) / 2 < 3 / 4) _
  have hinc_sq : ‖TauCeti.CircleSobolev.inclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) u‖ ^ 2 ≤
      2 * ε ^ 2 * ‖u‖ ^ 2 + 2 * C ^ 2 * ‖sobolevInclusion t u‖ ^ 2 := by
    have h1 := hEhr u; rw [← norm_sobolevInclusion t u] at h1
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (ε * ‖u‖ - C * ‖sobolevInclusion t u‖)]
  have hu_sq : ‖u‖ ^ 2 ≤ K₁ * (freeForm t u u).re + K₀ * ‖sobolevInclusion t u‖ ^ 2 := by
    have hnorm_u :=
      TauCeti.CircleSobolev.norm_sq_le_of_derivative 1 (by norm_num : (0 : ℝ) + 1 = 1) u
    have hder : TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u =
        covariantDeriv t u - (I * (t : ℂ)) •
          TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u := by simp [covariantDeriv]
    have hnorm_der : ‖TauCeti.CircleSobolev.derivative 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 ≤
        2 * ‖covariantDeriv t u‖ ^ 2 + 2 * t ^ 2 * ‖sobolevInclusion t u‖ ^ 2 := by
      rw [hder]
      have htri := norm_sub_le (covariantDeriv t u)
        ((I * (t : ℂ)) • TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
      have hnorm_it : ‖(I * (t : ℂ))‖ = |t| := by
        rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_smul, hnorm_it, ← norm_sobolevInclusion t u] at htri
      have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖covariantDeriv t u‖ - |t| * ‖sobolevInclusion t u‖), sq_abs t]
    have hfree : (freeForm t u u).re = ‖covariantDeriv t u‖ ^ 2 := by
      rw [freeForm_apply]
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (covariantDeriv t u)).symm
    rw [← norm_sobolevInclusion t u] at hnorm_u
    have hstep := mul_le_mul_of_nonneg_left hnorm_der (by positivity : 0 ≤ 2 * (1 / (2 * π)) ^ 2)
    rw [hfree]; dsimp only [K₁, K₀]; linarith
  have heps_sq : Q * M₀ ^ 2 * (2 * ε ^ 2 * K₁) ≤ (1 / 2 : ℝ) := by
    have hsqA : ε ^ 2 = (4 * A)⁻¹ := by
      dsimp only [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hA.le]; norm_num
    rw [show Q * M₀ ^ 2 * (2 * ε ^ 2 * K₁) = (2 * Q * M₀ ^ 2 * K₁) * ε ^ 2 by ring, hsqA]
    have hle : 2 * Q * M₀ ^ 2 * K₁ ≤ 2 * A := by
      dsimp only [A]; linarith [mul_nonneg hQ (sq_nonneg M₀)]
    calc (2 * Q * M₀ ^ 2 * K₁) * (4 * A)⁻¹ ≤ (2 * A) * (4 * A)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / 2 := by field_simp [hA.ne']; norm_num
  have hbound_cont :
      Q * ‖TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) u‖ ^ 2 ≤
        Q * M₀ ^ 2 * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hM₀ 2; rw [mul_pow] at hsq; nlinarith [hQ]
  have h1 : Q * M₀ ^ 2 * ‖TauCeti.CircleSobolev.inclusion (by norm_num : (3 / 4 : ℝ) ≤ 1) u‖ ^ 2 ≤
      Q * M₀ ^ 2 * (2 * ε ^ 2 * (K₁ * (freeForm t u u).re + K₀ * ‖sobolevInclusion t u‖ ^ 2) +
        2 * C ^ 2 * ‖sobolevInclusion t u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left
      (hinc_sq.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu_sq (by positivity)) _))
      (mul_nonneg hQ (sq_nonneg M₀))
  calc |(potentialForm q hq u u).re| ≤ _ := hdiag.trans (hbound_cont.trans h1)
    _ = (Q * M₀ ^ 2 * (2 * ε ^ 2 * K₁)) * (freeForm t u u).re + c * ‖sobolevInclusion t u‖ ^ 2 := by
        dsimp only [c]; ring
    _ ≤ (1 / 2 : ℝ) * (freeForm t u u).re + c * ‖sobolevInclusion t u‖ ^ 2 := by
        gcongr; exact freeForm_nonneg t u

/-- Full quadratic form of `L_t(q)` on `CircleSobolev 1 ℂ`:
`q_t(u, v) = ∫_0^1 (conj((D_t u)(x)) (D_t v)(x) + q(x) conj(u(x)) v(x)) dx`. -/
def quasiPeriodicForm (t : ℝ) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    TauCeti.CircleSobolev 1 ℂ →L⋆[ℂ] TauCeti.CircleSobolev 1 ℂ →L[ℂ] ℂ :=
  freeForm t + potentialForm q hq

@[simp]
lemma quasiPeriodicForm_apply (t : ℝ) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    quasiPeriodicForm t q hq u v = freeForm t u v + potentialForm q hq u v := by
  unfold quasiPeriodicForm
  rfl

lemma quasiPeriodicForm_herm (t : ℝ) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc (0 : ℝ) 1))
    (u v : TauCeti.CircleSobolev 1 ℂ) :
    conj (quasiPeriodicForm t q hq u v) = quasiPeriodicForm t q hq v u := by
  simp only [quasiPeriodicForm_apply, map_add, freeForm_herm, potentialForm_herm]

/-- The Kato form operator of `quasiPeriodicForm` is self-adjoint, bounded below, and admits a
coercive shift. -/
theorem isSelfAdjoint_formOperator_quasiPeriodic (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    IsSelfAdjoint (MagneticSchrodinger.formOperator (sobolevInclusion t)
        (quasiPeriodicForm t q hq) (sobolevInclusion_injective t)
        (denseRange_sobolevInclusion t)) ∧
      ∃ c : ℝ,
        (MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
          (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)).HasLowerBound (-c) ∧
        (MagneticSchrodinger.shiftedForm (sobolevInclusion t)
          (quasiPeriodicForm t q hq) (max 1 (1 / 2 + c))).IsSesqCoercive := by
  obtain ⟨c, hc⟩ := potentialForm_relBound t q hq
  have hklmn := MagneticSchrodinger.isSelfAdjoint_formOperator_add_of_abs_re_le
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) (freeForm_herm t)
    (potentialForm_herm q hq) (γ := 0) (μ := 1) (a := 1 / 2) (c := c)
    (fun v ↦ by simpa only [zero_mul] using freeForm_nonneg t v)
    (freeForm_shifted_coercive t) (by norm_num) hc
  have hcoer : (MagneticSchrodinger.shiftedForm (sobolevInclusion t)
      (quasiPeriodicForm t q hq) (max 1 (1 / 2 + c))).IsSesqCoercive :=
    MagneticSchrodinger.isSesqCoercive_shiftedForm_add_of_abs_re_le
      (freeForm_shifted_coercive t) (by norm_num : (1 / 2 : ℝ) < 1) hc
      (by linarith [le_max_right (1 : ℝ) (1 / 2 + c)])
  rw [show (1 - (1 / 2 : ℝ)) * 0 - c = -c by ring] at hklmn
  exact ⟨hklmn.1, c, hklmn.2, hcoer⟩

/-- The Kato form operator of `quasiPeriodicForm` has compact resolvent. -/
theorem hasCompactResolvent_formOperator_quasiPeriodic (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    (MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)).HasCompactResolvent := by
  obtain ⟨_, c, _, hcoer⟩ := isSelfAdjoint_formOperator_quasiPeriodic t q hq
  set μ : ℝ := max 1 (1 / 2 + c)
  have hres := MagneticSchrodinger.isResolventAt_neg_formInv_shiftedForm
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
    (quasiPeriodicForm_herm t q hq) hcoer
  have hcomp : IsCompactOperator
      (-MagneticSchrodinger.formInv (sobolevInclusion t)
        (MagneticSchrodinger.shiftedForm (sobolevInclusion t) (quasiPeriodicForm t q hq) μ)
        (MagneticSchrodinger.shiftedForm_herm (quasiPeriodicForm_herm t q hq) μ) hcoer) :=
    (MagneticSchrodinger.isCompactOperator_formInv (isCompactOperator_sobolevInclusion t)
      (MagneticSchrodinger.shiftedForm_herm (quasiPeriodicForm_herm t q hq) μ) hcoer).neg
  exact LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet
    (by rwa [LinearPMap.resolvent_eq_of_isResolventAt hres])

end Papers.arxiv_1503_01869
