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

public import Papers.arxiv_1503_01869.OperatorIdentity

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Eigenvalue and Variational Principle for `L_t(q)`

Defines the first (lowest) eigenvalue `firstEigenvalue t q` (`λ_0(t)`) of the quasi-periodic
Sturm–Liouville operator `L_t(q)` and proves its identification with the Rayleigh–Ritz ground state
of `quasiPeriodicForm`, the Rayleigh upper bound for Fourier modes `e^{i(2πm + t)x}`, and the
extremizer-is-eigenfunction characterization showing `q = 0` a.e. when a mode attains `λ_0(t)` for
a mean-zero potential.

## Main declarations

* `Papers.arxiv_1503_01869.firstEigenvalue`: lowest eigenvalue `λ_0(t)` of `L_t(q)`.
* `Papers.arxiv_1503_01869.firstEigenvalue_eq_formGroundState_and_mem_pointSpectrum`:
  identification of `λ_0(t)` with `formGroundState` and membership in `σ_p(L_t(q))`.
* `Papers.arxiv_1503_01869.firstEigenvalue_mul_norm_sq_le` and
  `Papers.arxiv_1503_01869.eigenfunction_of_rayleigh_eq_firstEigenvalue`: Rayleigh–Ritz lower
  bound and extremizer-is-eigenfunction principle on `CircleSobolev 1 ℂ`.
* `Papers.arxiv_1503_01869.firstEigenvalue_le_rayleigh_mode` and
  `Papers.arxiv_1503_01869.mode_eigenfunction_and_potential_ae_zero_of_firstEigenvalue_eq`:
  explicit Fourier-mode variational bound and `q = 0` a.e. conclusion for Eq. (6).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.01869v1`):
* Variational bound Eq. (6) and first-eigenfunction characterization (Section 2,
  lines 169–175): `firstEigenvalue_le_rayleigh_mode`,
  `mode_eigenfunction_and_potential_ae_zero_of_firstEigenvalue_eq`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real Topology

namespace Papers.arxiv_1503_01869

/-! ### First eigenvalue `λ_0(t)` and variational principle -/

/-- The **first (lowest) eigenvalue `λ_0(t)`** of `L_t(q)`, defined as the infimum of its real
spectrum `{r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum}`. -/
def firstEigenvalue (t : ℝ) (q : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum}

lemma firstEigenvalue_def (t : ℝ) (q : ℝ → ℝ) :
    firstEigenvalue t q = sInf {r : ℝ | (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum} := by
  unfold firstEigenvalue; rfl

/-- Every real point in the spectrum of `L_t(q)` is at least `firstEigenvalue t q`. -/
lemma firstEigenvalue_le_of_mem_spectrum {t : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) {r : ℝ}
    (hr : (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum) :
    firstEigenvalue t q ≤ r := by
  rw [firstEigenvalue_def]
  exact csInf_le (spectrum_quasiPeriodicSLOperator_eq_pointSpectrum t q hq).2.2 hr

/-- Any lower bound `c` for all real spectral values of `L_t(q)` is at most
`firstEigenvalue t q`. -/
lemma le_firstEigenvalue_of_forall_mem_spectrum {t : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) {c : ℝ}
    (hc : ∀ r : ℝ, (r : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum → c ≤ r) :
    c ≤ firstEigenvalue t q := by
  rw [firstEigenvalue_def]
  exact le_csInf (spectrum_quasiPeriodicSLOperator_eq_pointSpectrum t q hq).2.1 hc

/-- **Identification of `firstEigenvalue` with the Rayleigh–Ritz ground state** of
`quasiPeriodicForm` and membership of `firstEigenvalue t q` in the point spectrum of `L_t(q)`. -/
theorem firstEigenvalue_eq_formGroundState_and_mem_pointSpectrum (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) :
    firstEigenvalue t q =
      MagneticSchrodinger.formGroundState (sobolevInclusion t) (quasiPeriodicForm t q hq) ∧
      ((firstEigenvalue t q : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum) := by
  have : Nontrivial L2UnitInterval := nontrivial_L2UnitInterval
  have hne : ∃ v : TauCeti.CircleSobolev 1 ℂ, sobolevInclusion t v ≠ 0 :=
    MagneticSchrodinger.exists_map_ne_zero_of_denseRange (denseRange_sobolevInclusion t)
  obtain ⟨hSA_form, c, hlb_form, hcoer_shift⟩ := isSelfAdjoint_formOperator_quasiPeriodic t q hq
  set μ : ℝ := max (1 : ℝ) (1 / 2 + c)
  set qS := MagneticSchrodinger.shiftedForm (sobolevInclusion t) (quasiPeriodicForm t q hq) μ
  have hqS_herm : ∀ u v, conj (qS u v) = qS v u :=
    MagneticSchrodinger.shiftedForm_herm (quasiPeriodicForm_herm t q hq) μ
  have hqS_nonneg : ∀ u, 0 ≤ (qS u u).re := hcoer_shift.re_apply_self_nonneg
  have hqS_shift : ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ (qS u u).re + ‖sobolevInclusion t u‖ ^ 2 := by
    obtain ⟨α, hα, hcoer⟩ := hcoer_shift
    exact ⟨α, hα, fun u ↦ (hcoer u).trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  obtain ⟨v₀, hv₀_ne, _, hv₀_weak⟩ :=
    MagneticSchrodinger.exists_formGroundState_eigenfunction hne
      (isCompactOperator_sobolevInclusion t) hqS_herm hqS_nonneg hqS_shift
  set gs := MagneticSchrodinger.formGroundState (sobolevInclusion t) (quasiPeriodicForm t q hq)
  have hgs_shift : MagneticSchrodinger.formGroundState (sobolevInclusion t) qS = gs + μ := by
    obtain ⟨w₀, hw₀⟩ := hne
    have hbdd_q : BddBelow {r : ℝ | ∃ v, sobolevInclusion t v ≠ 0 ∧
        r = (quasiPeriodicForm t q hq v v).re / ‖sobolevInclusion t v‖ ^ 2} :=
      ⟨-μ, by
        rintro _ ⟨v, hv, rfl⟩
        have hnonneg := hqS_nonneg v
        dsimp only [qS] at hnonneg
        rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnonneg
        have hre : (⟪sobolevInclusion t v, sobolevInclusion t v⟫_ℂ).re =
            ‖sobolevInclusion t v‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t v)).symm
        rw [hre] at hnonneg
        exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mpr (by linarith)⟩
    have hbdd_qS : BddBelow {r : ℝ | ∃ v, sobolevInclusion t v ≠ 0 ∧
        r = (qS v v).re / ‖sobolevInclusion t v‖ ^ 2} :=
      ⟨0, by
        rintro _ ⟨v, _, rfl⟩
        exact div_nonneg (hqS_nonneg v) (sq_nonneg _)⟩
    have hquot : ∀ v, sobolevInclusion t v ≠ 0 →
        (qS v v).re / ‖sobolevInclusion t v‖ ^ 2 =
          (quasiPeriodicForm t q hq v v).re / ‖sobolevInclusion t v‖ ^ 2 + μ := fun v hv ↦ by
      dsimp only [qS]
      rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hre : (⟪sobolevInclusion t v, sobolevInclusion t v⟫_ℂ).re =
          ‖sobolevInclusion t v‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t v)).symm
      rw [hre, add_div, mul_div_cancel_right₀ μ (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne']
    rw [MagneticSchrodinger.formGroundState_def]
    dsimp only [gs]
    rw [MagneticSchrodinger.formGroundState_def]
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]
      refine le_csInf ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨v, hv, hr⟩ ↦ ?_
      rw [hr, sub_le_iff_le_add, ← hquot v hv]
      exact csInf_le hbdd_qS ⟨v, hv, rfl⟩
    · refine le_csInf ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨v, hv, hr⟩ ↦ ?_
      rw [hr, hquot v hv]
      exact add_le_add_left (csInf_le hbdd_q ⟨v, hv, rfl⟩) μ
  -- `v₀` solves the unshifted weak eigenvalue equation with eigenvalue `gs`
  have hv₀_unshifted : ∀ w, quasiPeriodicForm t q hq w v₀ =
      (gs : ℂ) * ⟪sobolevInclusion t w, sobolevInclusion t v₀⟫_ℂ := fun w ↦ by
    have hw := hv₀_weak w
    rw [hgs_shift] at hw
    dsimp only [qS] at hw
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.ofReal_add, add_mul] at hw
    exact add_right_cancel hw
  -- Hence `sobolevInclusion t v₀` is an eigenfunction of `formOperator = quasiPeriodicSLOperator`
  set FOp := MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
  have hv₀_dom : sobolevInclusion t v₀ ∈ FOp.domain := by
    rw [MagneticSchrodinger.mem_formOperator_domain_iff]
    refine ⟨v₀, rfl, (gs : ℂ) • sobolevInclusion t v₀, fun w ↦ ?_⟩
    rw [inner_smul_right, hv₀_unshifted w]
  have hv₀_eig : FOp ⟨sobolevInclusion t v₀, hv₀_dom⟩ = (gs : ℂ) • sobolevInclusion t v₀ := by
    refine MagneticSchrodinger.formOperator_apply_eq
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
      ⟨sobolevInclusion t v₀, hv₀_dom⟩ rfl fun w ↦ ?_
    rw [inner_smul_right, hv₀_unshifted w]
  have hgs_pt : (gs : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum := by
    rw [← formOperator_eq_quasiPeriodicSLOperator t q hq, LinearPMap.mem_pointSpectrum_iff]
    exact ⟨⟨sobolevInclusion t v₀, hv₀_dom⟩, hv₀_ne, hv₀_eig⟩
  have hgs_spec : (gs : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum :=
    LinearPMap.pointSpectrum_subset_spectrum _ hgs_pt
  -- Lower bound: `gs * ‖ι v‖ ^ 2 ≤ (quasiPeriodicForm v v).re` for all `v`
  have hgs_lb_form : ∀ v, gs * ‖sobolevInclusion t v‖ ^ 2 ≤ (quasiPeriodicForm t q hq v v).re := by
    intro v
    have h1 := MagneticSchrodinger.formGroundState_mul_norm_sq_le (ι := sobolevInclusion t)
      hqS_nonneg v
    rw [hgs_shift] at h1
    dsimp only [qS] at h1
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h1
    have hre : (⟪sobolevInclusion t v, sobolevInclusion t v⟫_ℂ).re =
        ‖sobolevInclusion t v‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t v)).symm
    rw [hre] at h1
    linarith
  have hFOp_lb : FOp.HasLowerBound gs :=
    MagneticSchrodinger.formOperator_hasLowerBound
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) hgs_lb_form
  have hSL_lb : (quasiPeriodicSLOperator t q).HasLowerBound gs := by
    dsimp only [FOp] at hFOp_lb
    rwa [formOperator_eq_quasiPeriodicSLOperator t q hq] at hFOp_lb
  have hSA_SL := isSelfAdjoint_quasiPeriodicSLOperator t q hq
  have hgs_le_first : gs ≤ firstEigenvalue t q :=
    le_firstEigenvalue_of_forall_mem_spectrum hq fun r hr ↦
      hSA_SL.hasLowerBound_imp_bddBelow_realSpectrum hSL_lb r hr
  have hfirst_le_gs : firstEigenvalue t q ≤ gs :=
    firstEigenvalue_le_of_mem_spectrum hq hgs_spec
  have heq : firstEigenvalue t q = gs := le_antisymm hfirst_le_gs hgs_le_first
  exact ⟨heq, heq ▸ hgs_pt⟩

/-- **General Rayleigh–Ritz inequality** for `L_t(q)`: for every `v ∈ CircleSobolev 1 ℂ`,
`firstEigenvalue t q * ‖sobolevInclusion t v‖ ^ 2 ≤ (quasiPeriodicForm t q hq v v).re`. -/
theorem firstEigenvalue_mul_norm_sq_le (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) (v : TauCeti.CircleSobolev 1 ℂ) :
    firstEigenvalue t q * ‖sobolevInclusion t v‖ ^ 2 ≤ (quasiPeriodicForm t q hq v v).re := by
  obtain ⟨_, c, _, hcoer_shift⟩ := isSelfAdjoint_formOperator_quasiPeriodic t q hq
  set μ : ℝ := max (1 : ℝ) (1 / 2 + c)
  set qS := MagneticSchrodinger.shiftedForm (sobolevInclusion t) (quasiPeriodicForm t q hq) μ
  have hqS_nonneg : ∀ u, 0 ≤ (qS u u).re := hcoer_shift.re_apply_self_nonneg
  by_cases hv : sobolevInclusion t v = 0
  · rw [hv, norm_zero, sq, mul_zero, mul_zero]
    have hv0 : v = 0 := sobolevInclusion_injective t (hv.trans (map_zero _).symm)
    rw [hv0, map_zero, Complex.zero_re]
  · have hfirst_eq := (firstEigenvalue_eq_formGroundState_and_mem_pointSpectrum t q hq).1
    rw [hfirst_eq, MagneticSchrodinger.formGroundState_def]
    have hbdd_q : BddBelow {r : ℝ | ∃ w, sobolevInclusion t w ≠ 0 ∧
        r = (quasiPeriodicForm t q hq w w).re / ‖sobolevInclusion t w‖ ^ 2} :=
      ⟨-μ, by
        rintro _ ⟨w, hw, rfl⟩
        have hnonneg := hqS_nonneg w
        dsimp only [qS] at hnonneg
        rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnonneg
        have hre : (⟪sobolevInclusion t w, sobolevInclusion t w⟫_ℂ).re =
            ‖sobolevInclusion t w‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t w)).symm
        rw [hre] at hnonneg
        exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr (by linarith)⟩
    have hle := csInf_le hbdd_q ⟨v, hv, rfl⟩
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mp hle

private lemma sesq_eq_zero_of_nonneg_of_diag_eq_zero
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hB_herm : ∀ u v : V, conj (B u v) = B v u)
    (hB_nonneg : ∀ u : V, 0 ≤ (B u u).re)
    {w : V} (hw : (B w w).re = 0) (v : V) :
    B v w = 0 := by
  have hre_zero : ∀ u : V, (B u w).re = 0 := fun u ↦ by
    by_contra hne
    set s : ℝ := -(((B u u).re + 1) / (2 * (B u w).re))
    have h0 := hB_nonneg (u + (s : ℂ) • w)
    have hexp : B (u + (s : ℂ) • w) (u + (s : ℂ) • w) =
        B u u + (s : ℂ) * (B u w + B w u) + ((s : ℂ) * (s : ℂ)) * B w w := by
      simp only [map_add, add_apply, map_smulₛₗ, smul_apply, RingHom.id_apply,
        Complex.conj_ofReal, smul_eq_mul]
      ring
    have hsym : (B u w + B w u).re = 2 * (B u w).re := by
      rw [← hB_herm u w, Complex.add_re, Complex.conj_re]; ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsym, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hw, mul_zero, add_zero] at h0
    have hcalc : s * (2 * (B u w).re) = -((B u u).re + 1) := by
      dsimp only [s]; field_simp
    linarith
  have him_zero : (B v w).im = 0 := by
    have h1 := hre_zero (I • v)
    rw [map_smulₛₗ, smul_apply, Complex.conj_I, smul_eq_mul,
      neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h1
    exact h1
  exact Complex.ext (hre_zero v) him_zero

/-- **Extremizer-is-eigenfunction principle**: if `w ∈ CircleSobolev 1 ℂ` attains the Rayleigh
lower bound `(quasiPeriodicForm t q hq w w).re = firstEigenvalue t q * ‖sobolevInclusion t w‖ ^ 2`,
then `sobolevInclusion t w ∈ dom(L_t(q))` satisfies
`L_t(q) (sobolevInclusion t w) = firstEigenvalue t q • sobolevInclusion t w`. -/
theorem eigenfunction_of_rayleigh_eq_firstEigenvalue (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) (w : TauCeti.CircleSobolev 1 ℂ)
    (hw_eq : (quasiPeriodicForm t q hq w w).re =
      firstEigenvalue t q * ‖sobolevInclusion t w‖ ^ 2) :
    ∃ hu : sobolevInclusion t w ∈ (quasiPeriodicSLOperator t q).domain,
      quasiPeriodicSLOperator t q ⟨sobolevInclusion t w, hu⟩ =
        (firstEigenvalue t q : ℂ) • sobolevInclusion t w := by
  set lam := firstEigenvalue t q
  set B := MagneticSchrodinger.shiftedForm (sobolevInclusion t) (quasiPeriodicForm t q hq) (-lam)
  have hB_herm : ∀ u v, conj (B u v) = B v u :=
    MagneticSchrodinger.shiftedForm_herm (quasiPeriodicForm_herm t q hq) (-lam)
  have hB_nonneg : ∀ u, 0 ≤ (B u u).re := fun u ↦ by
    dsimp only [B]
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hre : (⟪sobolevInclusion t u, sobolevInclusion t u⟫_ℂ).re =
        ‖sobolevInclusion t u‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t u)).symm
    rw [hre]
    linarith [firstEigenvalue_mul_norm_sq_le t q hq u]
  have hBw_zero : (B w w).re = 0 := by
    dsimp only [B]
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hre : (⟪sobolevInclusion t w, sobolevInclusion t w⟫_ℂ).re =
        ‖sobolevInclusion t w‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevInclusion t w)).symm
    rw [hre, hw_eq]
    ring
  have hweak : ∀ v, quasiPeriodicForm t q hq v w =
      (lam : ℂ) * ⟪sobolevInclusion t v, sobolevInclusion t w⟫_ℂ := fun v ↦ by
    have hz := sesq_eq_zero_of_nonneg_of_diag_eq_zero B hB_herm hB_nonneg hBw_zero v
    dsimp only [B] at hz
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.ofReal_neg, neg_mul,
      ← sub_eq_add_neg] at hz
    exact sub_eq_zero.mp hz
  set FOp := MagneticSchrodinger.formOperator (sobolevInclusion t) (quasiPeriodicForm t q hq)
    (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
  have hu_FOp : sobolevInclusion t w ∈ FOp.domain := by
    rw [MagneticSchrodinger.mem_formOperator_domain_iff]
    refine ⟨w, rfl, (lam : ℂ) • sobolevInclusion t w, fun v ↦ ?_⟩
    rw [inner_smul_right, hweak v]
  have heig_FOp : FOp ⟨sobolevInclusion t w, hu_FOp⟩ = (lam : ℂ) • sobolevInclusion t w := by
    refine MagneticSchrodinger.formOperator_apply_eq
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t)
      ⟨sobolevInclusion t w, hu_FOp⟩ rfl fun v ↦ ?_
    rw [inner_smul_right, hweak v]
  have hEqOp : FOp = quasiPeriodicSLOperator t q := by
    dsimp only [FOp]
    exact formOperator_eq_quasiPeriodicSLOperator t q hq
  have hu_SL : sobolevInclusion t w ∈ (quasiPeriodicSLOperator t q).domain := by
    rwa [← hEqOp]
  refine ⟨hu_SL, ?_⟩
  have hle : FOp ≤ quasiPeriodicSLOperator t q := hEqOp.le
  have hval : FOp ⟨sobolevInclusion t w, hu_FOp⟩ =
      quasiPeriodicSLOperator t q ⟨sobolevInclusion t w, hu_SL⟩ := hle.2 rfl
  exact hval.symm.trans heig_FOp

/-! ### Explicit evaluation on Fourier modes `e^{i(2πm + t)x}` -/

private lemma norm_sobolevInclusion_single_one (t : ℝ) (m : ℤ) :
    ‖sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ))‖ = 1 := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  rw [norm_sobolevInclusion, TauCeti.CircleSobolev.inclusion_single,
    TauCeti.CircleSobolev.norm_single, TauCeti.CircleSobolev.weight_zero_left, norm_one, mul_one]

private lemma sobolevInclusion_single_apply_ae (t : ℝ) (m : ℤ) :
    ⇑(sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ))) =ᵐ[VolUnitInterval]
      fun x : ℝ ↦ exp (I * ((2 * π * (m : ℝ) + t : ℝ) : ℂ) * (x : ℂ)) := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  filter_upwards [sobolevInclusion_apply_ae t (TauCeti.CircleSobolev.single m (1 : ℂ))] with x hx
  rw [hx, single_eval_continuousMap, gaugeFun_apply, fourier_coe_apply, Complex.ofReal_one,
    div_one, ← exp_add]
  congr 1
  push_cast
  ring

private lemma quasiPeriodicForm_single_re (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) (m : ℤ) :
    (quasiPeriodicForm t q hq (TauCeti.CircleSobolev.single m (1 : ℂ))
      (TauCeti.CircleSobolev.single m (1 : ℂ))).re =
      (2 * π * (m : ℝ) + t) ^ 2 + ∫ x in (0 : ℝ)..1, q x := by
  have : Fact (0 < (1 : ℝ)) := fact_one_pos
  rw [quasiPeriodicForm_apply, Complex.add_re]
  have hfree : (freeForm t (TauCeti.CircleSobolev.single m (1 : ℂ))
      (TauCeti.CircleSobolev.single m (1 : ℂ))).re = (2 * π * (m : ℝ) + t) ^ 2 := by
    rw [freeForm_apply]
    have hnorm : (⟪covariantDeriv t (TauCeti.CircleSobolev.single m (1 : ℂ)),
        covariantDeriv t (TauCeti.CircleSobolev.single m (1 : ℂ))⟫_ℂ).re =
        ‖covariantDeriv t (TauCeti.CircleSobolev.single m (1 : ℂ))‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
          (covariantDeriv t (TauCeti.CircleSobolev.single m (1 : ℂ)))).symm
    have hcov : covariantDeriv t (TauCeti.CircleSobolev.single m (1 : ℂ)) =
        TauCeti.CircleSobolev.single m (2 * π * I * (m : ℂ) + I * (t : ℂ)) := by
      simp only [covariantDeriv_apply, TauCeti.CircleSobolev.derivative_single,
        TauCeti.CircleSobolev.inclusion_single, Complex.ofReal_one, div_one, smul_eq_mul, mul_one,
        ← map_smul, ← map_add]
    rw [hnorm, hcov, TauCeti.CircleSobolev.norm_single, TauCeti.CircleSobolev.weight_zero_left,
      one_mul]
    have hval : 2 * π * I * (m : ℂ) + I * (t : ℂ) = I * ((2 * π * (m : ℝ) + t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpot : (potentialForm q hq (TauCeti.CircleSobolev.single m (1 : ℂ))
      (TauCeti.CircleSobolev.single m (1 : ℂ))).re = ∫ x in (0 : ℝ)..1, q x := by
    rw [potentialForm_apply]
    have hcongr : ∫ x in (0 : ℝ)..1, (q x : ℂ) *
        conj (TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1)
          (TauCeti.CircleSobolev.single m (1 : ℂ)) (x : UnitAddCircle)) *
        TauCeti.CircleSobolev.toContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1)
          (TauCeti.CircleSobolev.single m (1 : ℂ)) (x : UnitAddCircle) =
        ∫ x in (0 : ℝ)..1, (q x : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [single_eval_continuousMap, mul_assoc, Complex.conj_mul']
      have hf1 : ‖fourier (T := 1) m (x : UnitAddCircle)‖ = 1 := by
        rw [fourier_coe_apply, Complex.ofReal_one, div_one]
        simpa only [show 2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ) =
          ((2 * π * (m : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring] using
          Complex.norm_exp_ofReal_mul_I (2 * π * (m : ℝ) * x)
      rw [hf1, Complex.ofReal_one, one_pow, mul_one]
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hfree, hpot]

/-- **Rayleigh inequality for Fourier modes `e^{i(2πm + t)x}`** (Eq. (6), line 170):
`firstEigenvalue t q ≤ (2πm + t)² + ∫_0^1 q(x) dx` for every `m : ℤ`. -/
theorem firstEigenvalue_le_rayleigh_mode (t : ℝ) (q : ℝ → ℝ)
    (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) (m : ℤ) :
    firstEigenvalue t q ≤ (2 * π * (m : ℝ) + t) ^ 2 + ∫ x in (0 : ℝ)..1, q x := by
  have h := firstEigenvalue_mul_norm_sq_le t q hq (TauCeti.CircleSobolev.single m (1 : ℂ))
  rwa [norm_sobolevInclusion_single_one, one_pow, mul_one,
    quasiPeriodicForm_single_re t q hq m] at h

/-- **Mode extremizer implies `q = 0` a.e.** (Section 2, lines 173–175): if `∫_0^1 q(x) dx = 0`
and `firstEigenvalue t q = (2πm + t)²` for some `m : ℤ`, then `e^{i(2πm + t)x}` is a first
eigenfunction of `L_t(q)` and substituting into `-y'' + q(x) y = λ_0(t) y` yields `q = 0` a.e. on
`(0, 1]`. -/
theorem mode_eigenfunction_and_potential_ae_zero_of_firstEigenvalue_eq
    {t : ℝ} {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc (0 : ℝ) 1)) (m : ℤ)
    (hq0 : ∫ x in (0 : ℝ)..1, q x = 0)
    (hfirst : (2 * π * (m : ℝ) + t) ^ 2 ≤ firstEigenvalue t q) :
    firstEigenvalue t q = (2 * π * (m : ℝ) + t) ^ 2 ∧
      (∃ hu : sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ)) ∈
          (quasiPeriodicSLOperator t q).domain,
        quasiPeriodicSLOperator t q
          ⟨sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ)), hu⟩ =
          (((2 * π * (m : ℝ) + t) ^ 2 : ℝ) : ℂ) •
            sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ))) ∧
      (q =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) := by
  set k : ℝ := 2 * π * (m : ℝ) + t
  have hle_rayleigh : firstEigenvalue t q ≤ k ^ 2 := by
    simpa only [hq0, add_zero] using firstEigenvalue_le_rayleigh_mode t q hq m
  have hfirst_eq : firstEigenvalue t q = k ^ 2 := le_antisymm hle_rayleigh hfirst
  have hform_eq : (quasiPeriodicForm t q hq (TauCeti.CircleSobolev.single m (1 : ℂ))
      (TauCeti.CircleSobolev.single m (1 : ℂ))).re =
      firstEigenvalue t q *
        ‖sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ))‖ ^ 2 := by
    rw [quasiPeriodicForm_single_re t q hq m, hq0, add_zero, hfirst_eq,
      norm_sobolevInclusion_single_one, one_pow, mul_one]
  obtain ⟨hu, heig⟩ := eigenfunction_of_rayleigh_eq_firstEigenvalue t q hq
    (TauCeti.CircleSobolev.single m (1 : ℂ)) hform_eq
  rw [hfirst_eq] at heig
  -- Unpack classical `IsQuasiPeriodicSLFun` representative of `u_m` and compare with `e^{ikx}`
  obtain ⟨y, y', y'', f, hSL, hy_toLp, hf_toLp⟩ :=
    exists_isQuasiPeriodicSLFun ⟨sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ)), hu⟩
  set y₀ : ℝ → ℂ := fun x ↦ exp (I * (k : ℂ) * (x : ℂ))
  set y₀' : ℝ → ℂ := fun x ↦ (I * (k : ℂ)) * y₀ x
  set y₀'' : ℝ → ℂ := fun x ↦ -((k : ℂ) ^ 2) * y₀ x
  set f₀ : ℝ → ℂ := fun x ↦ ((k ^ 2 : ℝ) : ℂ) * y₀ x
  have hSL₀ : IsQuasiPeriodicSLFun t 0 y₀ y₀' y₀'' f₀ :=
    isQuasiPeriodicSLFun_exp_zero_potential t m
  -- First show `EqOn y y₀ (Icc 0 1)`, then `EqOn y' y₀' (Icc 0 1)`, then `y'' =ᵐ y₀''`!
  have hy_ae : y =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] y₀ := by
    have h1 := hSL.memLp_val.coeFn_toLp
    rw [hy_toLp hSL.memLp_val] at h1
    exact h1.symm.trans (sobolevInclusion_single_apply_ae t m)
  have hy_eqOn : EqOn y y₀ (Icc (0 : ℝ) 1) := by
    have hy_cc : y =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] y₀ := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hy_ae
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hy_cc
      hSL.continuousOn_val hSL₀.continuousOn_val
  have hy'_oo : EqOn y' y₀' (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    have hd₁ := hSL.hasDerivAt_val_Ioo hx
    have hd₂ := (hSL₀.hasDerivAt_val_Ioo hx).congr_of_eventuallyEq
      (Filter.Eventually.mono (Icc_mem_nhds hx.1 hx.2) fun z hz ↦ hy_eqOn hz)
    exact hd₁.unique hd₂
  have hy'_eqOn : EqOn y' y₀' (Icc (0 : ℝ) 1) := by
    have hy'_cc : y' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] y₀' := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Filter.EventuallyEq,
        ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ hy'_oo hx
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hy'_cc
      hSL.continuousOn_deriv hSL₀.continuousOn_deriv
  have hy''_ae : y'' =ᵐ[VolUnitInterval] y₀'' := by
    have hderiv₁ := hSL.ae_hasDerivAt_deriv
    have hderiv₂ := hSL₀.ae_hasDerivAt_deriv
    have hae1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hderiv₁, hderiv₂, hae1] with x hx₁ hx₂ hx1 hxmem
    have hxu : x ∈ uIoc (0 : ℝ) 1 := by rwa [uIoc_of_le zero_le_one]
    have hd₁ := hx₁ hxu
    have hd₂ := (hx₂ hxu).congr_of_eventuallyEq
      (Filter.Eventually.mono (Icc_mem_nhds hxmem.1 (lt_of_le_of_ne hxmem.2 hx1))
        fun z hz ↦ hy'_eqOn hz)
    exact hd₁.unique hd₂
  -- Also `f =ᵐ ((k ^ 2 : ℝ) : ℂ) * y₀` from `heig`!
  have hf_ae : f =ᵐ[VolUnitInterval] f₀ := by
    have h1 := hSL.memLp_rhs.coeFn_toLp
    rw [hf_toLp hSL.memLp_rhs, heig] at h1
    have hsm := Lp.coeFn_smul ((k ^ 2 : ℝ) : ℂ)
      (sobolevInclusion t (TauCeti.CircleSobolev.single m (1 : ℂ)))
    filter_upwards [h1.symm, hsm, sobolevInclusion_single_apply_ae t m] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
  -- Substitute into `-y'' x + q x * y x = f x` to deduce `q x * e^{ikx} = 0`, hence `q x = 0` a.e.
  have hq_zero : q =ᵐ[VolUnitInterval] 0 := by
    filter_upwards [hSL.eq_ae, hy_ae, hy''_ae, hf_ae] with x hde hyx hy''x hfx
    rw [hyx, hy''x, hfx] at hde
    dsimp only [y₀'', f₀] at hde
    have hmul0 : (q x : ℂ) * y₀ x = 0 := by
      push_cast at hde
      linear_combination hde
    have hy0_ne : y₀ x ≠ 0 := Complex.exp_ne_zero _
    have hqxC : (q x : ℂ) = 0 := (mul_eq_zero.mp hmul0).resolve_right hy0_ne
    exact Complex.ofReal_eq_zero.mp hqxC
  exact ⟨hfirst_eq, ⟨hu, heig⟩, hq_zero⟩

end Papers.arxiv_1503_01869
