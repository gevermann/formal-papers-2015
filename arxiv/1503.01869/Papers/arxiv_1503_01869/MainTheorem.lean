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

public import Papers.arxiv_1503_01869.MeanZeroAsymptotics
public import Papers.arxiv_1503_01869.VariationalSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ambarzumyan's Theorem for the Quasi-Periodic Sturm–Liouville Problem

Proves Theorem 1 and Remark 1 of Kıraç (`arXiv:1503.01869v1`), characterizing the
zero potential `q = 0` a.e. on `[0, 1]` from the first eigenvalue lower bound
`firstEigenvalue t q ≥ min(t², (2π - t)²)` together with inclusion of a single quasi-periodic
branch of unperturbed eigenvalues in `σ(L_t(q))` for fixed `t ∈ [0, 2π)`. Also proves the exact
unperturbed formula `firstEigenvalue t 0 = min(t², (2π - t)²)` and verifies joint non-vacuity of all
hypotheses on the intended quasi-periodic Sturm–Liouville operator.

## Main declarations

* `Papers.arxiv_1503_01869.firstEigenvalue_zero_potential`: for `t ∈ [0, 2π)`,
  `firstEigenvalue t 0 = min (t ^ 2) ((2 * π - t) ^ 2)`.
* `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic` and
  `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic_nat`: Theorem 1, proving
  `q = 0` a.e. on `[0, 1]` under `{(2nπ - t)² : n ≥ 1} ⊆ σ(L_t(q))` (and `n : ℕ`).
* `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic_add`,
  `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic_add_nat`,
  `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic_mixed`, and
  `Papers.arxiv_1503_01869.ambarzumyan_quasiPeriodic_mixed_nat`: Remark 1 for the `2nπ + t` and
  mixed `2nπ ∓ t` eigenvalue branches.
* `Papers.arxiv_1503_01869.zero_potential_satisfies_hypotheses` and
  `Papers.arxiv_1503_01869.exists_quasiPeriodic_ambarzumyan_witness`: joint non-vacuity of all
  hypotheses of Theorem 1 and Remark 1 on `L_t(0)` for every `t ∈ [0, 2π)` and specifically for the
  non-periodic parameter `t = π / 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1503.01869v1`):
* Theorem 1 (Section 1, lines 148–151; proof in Section 2, lines 164–175):
  `ambarzumyan_quasiPeriodic`, `ambarzumyan_quasiPeriodic_nat`.
* Remark 1 (Section 2, lines 176–178):
  `ambarzumyan_quasiPeriodic_add`, `ambarzumyan_quasiPeriodic_add_nat`,
  `ambarzumyan_quasiPeriodic_mixed`, `ambarzumyan_quasiPeriodic_mixed_nat`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real Topology

namespace Papers.arxiv_1503_01869

/-! ### Unperturbed ground-state eigenvalue `λ_0(t) = min(t², (2π - t)²)` -/

private lemma min_brillouin_eq_mode {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π)) :
    (t ≤ π ∧ min (t ^ 2) ((2 * π - t) ^ 2) = (2 * π * ((0 : ℤ) : ℝ) + t) ^ 2) ∨
      (π < t ∧ min (t ^ 2) ((2 * π - t) ^ 2) = (2 * π * ((-1 : ℤ) : ℝ) + t) ^ 2) := by
  rcases le_or_gt t π with hle | hgt
  · left
    refine ⟨hle, ?_⟩
    have hsq : t ^ 2 ≤ (2 * π - t) ^ 2 :=
      pow_le_pow_left₀ ht.1 (by linarith : t ≤ 2 * π - t) 2
    rw [min_eq_left hsq]
    push_cast
    ring
  · right
    refine ⟨hgt, ?_⟩
    have h2t_nonneg : 0 ≤ 2 * π - t := by linarith [ht.2]
    have hsq : (2 * π - t) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ h2t_nonneg (by linarith : 2 * π - t ≤ t) 2
    rw [min_eq_right hsq]
    push_cast
    ring

private lemma potential_ae_zero_of_mean_zero_and_min_le_firstEigenvalue
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π)) {q : ℝ → ℝ}
    (hq_ioc : IntegrableOn q (Ioc (0 : ℝ) 1))
    (hq0 : ∫ x in (0 : ℝ)..1, q x = 0)
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q) :
    firstEigenvalue t q = min (t ^ 2) ((2 * π - t) ^ 2) ∧
      (q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) ∧
      (q =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) := by
  rcases min_brillouin_eq_mode ht with ⟨_, hmin⟩ | ⟨_, hmin⟩
  · have hfirst₀ : (2 * π * ((0 : ℤ) : ℝ) + t) ^ 2 ≤ firstEigenvalue t q := by
      rwa [← hmin]
    obtain ⟨heq₀, _, hq_ioc_zero⟩ :=
      mode_eigenfunction_and_potential_ae_zero_of_firstEigenvalue_eq hq_ioc 0 hq0 hfirst₀
    have hq_icc_zero : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hq_ioc_zero
    exact ⟨heq₀.trans hmin.symm, hq_icc_zero, hq_ioc_zero⟩
  · have hfirst₁ : (2 * π * ((-1 : ℤ) : ℝ) + t) ^ 2 ≤ firstEigenvalue t q := by
      rwa [← hmin]
    obtain ⟨heq₁, _, hq_ioc_zero⟩ :=
      mode_eigenfunction_and_potential_ae_zero_of_firstEigenvalue_eq hq_ioc (-1) hq0 hfirst₁
    have hq_icc_zero : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hq_ioc_zero
    exact ⟨heq₁.trans hmin.symm, hq_icc_zero, hq_ioc_zero⟩

/-- For `t ∈ [0, 2π)`, the first eigenvalue of the free quasi-periodic Sturm–Liouville operator
`L_t(0)` equals `min(t², (2π - t)²)`. -/
theorem firstEigenvalue_zero_potential {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π)) :
    firstEigenvalue t 0 = min (t ^ 2) ((2 * π - t) ^ 2) := by
  have h0_int : IntegrableOn (0 : ℝ → ℝ) (Ioc (0 : ℝ) 1) := integrableOn_zero
  have hupper : firstEigenvalue t 0 ≤ min (t ^ 2) ((2 * π - t) ^ 2) := by
    refine le_min ?_ ?_
    · have h0 := firstEigenvalue_le_of_mem_spectrum h0_int (zero_potential_mem_spectrum t 0).2
      simpa using h0
    · have hm1 := firstEigenvalue_le_of_mem_spectrum h0_int (zero_potential_mem_spectrum t (-1)).2
      have hrew : (2 * π * ((-1 : ℤ) : ℝ) + t) ^ 2 = (2 * π - t) ^ 2 := by
        push_cast; ring
      rwa [hrew] at hm1
  have hlower : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t 0 := by
    have hptwise : ∀ v : TauCeti.CircleSobolev 1 ℂ,
        min (t ^ 2) ((2 * π - t) ^ 2) * ‖sobolevInclusion t v‖ ^ 2 ≤
          (quasiPeriodicForm t 0 h0_int v v).re := by
      intro v
      have : Fact (0 < (1 : ℝ)) := fact_one_pos
      have hpot0 : potentialForm 0 h0_int v v = 0 := by
        simp [potentialForm_apply]
      rw [quasiPeriodicForm_apply, hpot0, add_zero, freeForm_apply]
      have hre : (⟪covariantDeriv t v, covariantDeriv t v⟫_ℂ).re = ‖covariantDeriv t v‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (covariantDeriv t v)).symm
      rw [hre, norm_sobolevInclusion]
      have hsum_cov := TauCeti.CircleSobolev.hasSum_norm_sq (covariantDeriv t v)
      have hsum_inc := (TauCeti.CircleSobolev.hasSum_norm_sq
        (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v)).mul_left
        (min (t ^ 2) ((2 * π - t) ^ 2))
      rw [← hsum_cov.tsum_eq, ← hsum_inc.tsum_eq]
      refine hsum_inc.summable.tsum_le_tsum (fun n ↦ ?_) hsum_cov.summable
      simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
      have hcoeff_cov : (covariantDeriv t v).coeff n =
          (I * ((2 * π * (n : ℝ) + t : ℝ) : ℂ)) * v.coeff n := by
        rw [covariantDeriv_apply, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
          TauCeti.CircleSobolev.coeff_derivative, TauCeti.CircleSobolev.coeff_smul,
          Pi.smul_apply, TauCeti.CircleSobolev.coeff_inclusion, Complex.ofReal_one, div_one,
          smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      have hcoeff_inc : (TauCeti.CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v).coeff n =
          v.coeff n := by
        rw [TauCeti.CircleSobolev.coeff_inclusion]
      rw [hcoeff_cov, hcoeff_inc, norm_mul, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases le_or_gt n (-1) with hle_n | hgt_n
      · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast hle_n
        have hneg : 2 * π * (n : ℝ) + t ≤ -(2 * π - t) := by
          nlinarith [Real.pi_pos]
        have h2t_nonneg : 0 ≤ 2 * π - t := by linarith [ht.2]
        have hsq : (2 * π - t) ^ 2 ≤ (2 * π * (n : ℝ) + t) ^ 2 := by
          have habs : 2 * π - t ≤ |2 * π * (n : ℝ) + t| := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          exact (pow_le_pow_left₀ h2t_nonneg habs 2).trans_eq (sq_abs _)
        exact (min_le_right _ _).trans hsq
      · have hn_ge : (0 : ℝ) ≤ (n : ℝ) := by
          have h0n : (0 : ℤ) ≤ n := by omega
          exact_mod_cast h0n
        have hge_t : t ≤ 2 * π * (n : ℝ) + t := by
          nlinarith [Real.pi_pos]
        have hsq : t ^ 2 ≤ (2 * π * (n : ℝ) + t) ^ 2 :=
          pow_le_pow_left₀ ht.1 hge_t 2
        exact (min_le_left _ _).trans hsq
    have hFOp_lb := MagneticSchrodinger.formOperator_hasLowerBound
      (sobolevInclusion_injective t) (denseRange_sobolevInclusion t) hptwise
    rw [formOperator_eq_quasiPeriodicSLOperator t 0 h0_int] at hFOp_lb
    have hSA := isSelfAdjoint_quasiPeriodicSLOperator t 0 h0_int
    exact le_firstEigenvalue_of_forall_mem_spectrum h0_int fun r hr ↦
      hSA.hasLowerBound_imp_bddBelow_realSpectrum hFOp_lb r hr
  exact le_antisymm hupper hlower

/-! ### Theorem 1: Ambarzumyan's theorem for the quasi-periodic problem -/

/-- **Theorem 1 (Kıraç `arXiv:1503.01869v1`)**: Let `t ∈ [0, 2π)` and let
`q ∈ L¹[0, 1]` be a real-valued integrable potential. If the first eigenvalue `firstEigenvalue t q`
of `L_t(q)` satisfies `min(t², (2π - t)²) ≤ firstEigenvalue t q` and the spectrum `σ(L_t(q))`
contains `{(2nπ - t)² : n ∈ ℕ, n ≥ 1}`, then `q = 0` almost everywhere on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = (((2 * (n : ℝ) * π - t) ^ 2 : ℝ) : ℂ)} ⊆
      (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hq_ioc : IntegrableOn q (Ioc (0 : ℝ) 1) := hq.mono_set Ioc_subset_Icc_self
  have hspec_eq := (spectrum_quasiPeriodicSLOperator_eq_pointSpectrum t q hq_ioc).1
  have hk_eig : ∀ᶠ n : ℕ in atTop,
      (((2 * π * (n : ℝ) - t) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum := by
    rw [← hspec_eq]
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply hspec
    refine ⟨n, hn, ?_⟩
    congr 1
    ring
  have hq0 : ∫ x in (0 : ℝ)..1, q x = 0 :=
    integral_potential_eq_zero_sub_branch hq_ioc hk_eig
  exact (potential_ae_zero_of_mean_zero_and_min_le_firstEigenvalue ht hq_ioc hq0 hfirst).2.1

/-- Variant of **Theorem 1** indexed over all `n : ℕ` (`0 ∈ ℕ`): if `t ∈ [0, 2π)`,
`q ∈ L¹[0, 1]`, `min(t², (2π - t)²) ≤ firstEigenvalue t q`, and
`Set.range (fun n : ℕ ↦ ((2nπ - t)² : ℂ)) ⊆ σ(L_t(q))`, then `q = 0` a.e. on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic_nat
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : Set.range (fun n : ℕ ↦ (((2 * (n : ℝ) * π - t) ^ 2 : ℝ) : ℂ)) ⊆
      (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  refine ambarzumyan_quasiPeriodic ht hq hfirst fun z ⟨n, _, hz⟩ ↦ ?_
  exact hspec ⟨n, hz.symm⟩

/-! ### Remark 1: Alternative eigenvalue branches `2nπ + t` and mixed `2nπ ∓ t` -/

/-- **Remark 1 (`2nπ + t` branch, `n ≥ 1`)**: replacing `{(2nπ - t)² : n ≥ 1}` in Theorem 1 by
`{(2nπ + t)² : n ∈ ℕ, n ≥ 1}` still forces `q = 0` almost everywhere on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic_add
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = (((2 * (n : ℝ) * π + t) ^ 2 : ℝ) : ℂ)} ⊆
      (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hq_ioc : IntegrableOn q (Ioc (0 : ℝ) 1) := hq.mono_set Ioc_subset_Icc_self
  have hspec_eq := (spectrum_quasiPeriodicSLOperator_eq_pointSpectrum t q hq_ioc).1
  have hk_eig : ∀ᶠ n : ℕ in atTop,
      (((2 * π * (n : ℝ) + t) ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum := by
    rw [← hspec_eq]
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply hspec
    refine ⟨n, hn, ?_⟩
    congr 1
    ring
  have hq0 : ∫ x in (0 : ℝ)..1, q x = 0 :=
    integral_potential_eq_zero_add_branch hq_ioc hk_eig
  exact (potential_ae_zero_of_mean_zero_and_min_le_firstEigenvalue ht hq_ioc hq0 hfirst).2.1

/-- **Remark 1 (`2nπ + t` branch, `n : ℕ`)**: `Set.range (fun n : ℕ ↦ ((2nπ + t)² : ℂ)) ⊆ σ(L_t(q))`
together with `min(t², (2π - t)²) ≤ firstEigenvalue t q` implies `q = 0` a.e. on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic_add_nat
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : Set.range (fun n : ℕ ↦ (((2 * (n : ℝ) * π + t) ^ 2 : ℝ) : ℂ)) ⊆
      (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
  ambarzumyan_quasiPeriodic_add ht hq hfirst fun _ ⟨n, _, hz⟩ ↦ hspec ⟨n, hz.symm⟩

/-- **Remark 1 (mixed `2nπ ∓ t` branch, `n ≥ 1`)**: if `t ∈ [0, 2π)`, `q ∈ L¹[0, 1]`,
`min(t², (2π - t)²) ≤ firstEigenvalue t q`, and for every `n ≥ 1` at least one of `(2nπ - t)²` or
`(2nπ + t)²` belongs to `σ(L_t(q))`, then `q = 0` almost everywhere on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic_mixed
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : ∀ n : ℕ, 1 ≤ n →
      ∃ m ∈ ({2 * (n : ℝ) * π - t, 2 * (n : ℝ) * π + t} : Set ℝ),
        ((m ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hq_ioc : IntegrableOn q (Ioc (0 : ℝ) 1) := hq.mono_set Ioc_subset_Icc_self
  have hspec_eq := (spectrum_quasiPeriodicSLOperator_eq_pointSpectrum t q hq_ioc).1
  have hk_eig : ∀ᶠ n : ℕ in atTop, ∃ s : Bool,
      let m : ℝ := if s then 2 * π * (n : ℝ) - t else 2 * π * (n : ℝ) + t
      ((m ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).pointSpectrum := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, hm_set, hm_spec⟩ := hspec n hn
    rw [hspec_eq] at hm_spec
    rcases hm_set with rfl | rfl
    · refine ⟨true, ?_⟩
      simpa only [↓reduceIte, show 2 * π * (n : ℝ) - t = 2 * (n : ℝ) * π - t by ring] using hm_spec
    · refine ⟨false, ?_⟩
      simpa only [Bool.false_eq_true, ↓reduceIte,
        show 2 * π * (n : ℝ) + t = 2 * (n : ℝ) * π + t by ring] using hm_spec
  have hq0 : ∫ x in (0 : ℝ)..1, q x = 0 :=
    integral_potential_eq_zero_mixed_branch hq_ioc hk_eig
  exact (potential_ae_zero_of_mean_zero_and_min_le_firstEigenvalue ht hq_ioc hq0 hfirst).2.1

/-- **Remark 1 (mixed `2nπ ∓ t` branch, `n : ℕ`)**: if for every `n : ℕ` at least one of
`(2nπ - t)²` or `(2nπ + t)²` belongs to `σ(L_t(q))` and `min(t², (2π - t)²) ≤ firstEigenvalue t q`,
then `q = 0` almost everywhere on `[0, 1]`. -/
theorem ambarzumyan_quasiPeriodic_mixed_nat
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π))
    {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0 : ℝ) 1))
    (hfirst : min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q)
    (hspec : ∀ n : ℕ,
      ∃ m ∈ ({2 * (n : ℝ) * π - t, 2 * (n : ℝ) * π + t} : Set ℝ),
        ((m ^ 2 : ℝ) : ℂ) ∈ (quasiPeriodicSLOperator t q).spectrum) :
    q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
  ambarzumyan_quasiPeriodic_mixed ht hq hfirst fun n _ ↦ hspec n

/-! ### Joint hypothesis non-vacuity on `L_t(0)` -/

/-- For every `t ∈ [0, 2π)`, the unperturbed potential `q = 0` on `[0, 1]` jointly satisfies all
hypotheses of Theorem 1 (`ambarzumyan_quasiPeriodic`, `ambarzumyan_quasiPeriodic_nat`) and Remark 1
(`ambarzumyan_quasiPeriodic_add`, `ambarzumyan_quasiPeriodic_mixed`). -/
theorem zero_potential_satisfies_hypotheses {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * π)) :
    IntegrableOn (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) ∧
      min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t 0 ∧
      Set.range (fun n : ℕ ↦ (((2 * (n : ℝ) * π - t) ^ 2 : ℝ) : ℂ)) ⊆
        (quasiPeriodicSLOperator t 0).spectrum ∧
      Set.range (fun n : ℕ ↦ (((2 * (n : ℝ) * π + t) ^ 2 : ℝ) : ℂ)) ⊆
        (quasiPeriodicSLOperator t 0).spectrum := by
  refine ⟨integrableOn_zero, (firstEigenvalue_zero_potential ht).symm.le, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have hm := (zero_potential_mem_spectrum t (-(n : ℤ))).2
    have hrew : (2 * π * ((-(n : ℤ) : ℤ) : ℝ) + t) ^ 2 = (2 * (n : ℝ) * π - t) ^ 2 := by
      push_cast; ring
    rwa [hrew] at hm
  · rintro _ ⟨n, rfl⟩
    have hm := (zero_potential_mem_spectrum t (n : ℤ)).2
    have hrew : (2 * π * ((n : ℤ) : ℝ) + t) ^ 2 = (2 * (n : ℝ) * π + t) ^ 2 := by
      push_cast; ring
    rwa [hrew] at hm

/-- Concrete non-periodic witness (`t = π / 3 ∈ (0, 2π)` with `t ≠ 0` and `t ≠ π`) jointly
instantiating all hypotheses of Theorem 1 and Remark 1 on the canonical Sturm–Liouville operator
`quasiPeriodicSLOperator (π / 3) 0`. -/
theorem exists_quasiPeriodic_ambarzumyan_witness :
    ∃ (t : ℝ) (q : ℝ → ℝ),
      t ∈ Ico (0 : ℝ) (2 * π) ∧ t ≠ 0 ∧ t ≠ π ∧
      IntegrableOn q (Icc (0 : ℝ) 1) ∧
      min (t ^ 2) ((2 * π - t) ^ 2) ≤ firstEigenvalue t q ∧
      {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = (((2 * (n : ℝ) * π - t) ^ 2 : ℝ) : ℂ)} ⊆
        (quasiPeriodicSLOperator t q).spectrum ∧
      {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = (((2 * (n : ℝ) * π + t) ^ 2 : ℝ) : ℂ)} ⊆
        (quasiPeriodicSLOperator t q).spectrum := by
  refine ⟨π / 3, 0, ?_, ?_, ?_, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · have ht : π / 3 ∈ Ico (0 : ℝ) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨hq, hfirst, hsub, hadd⟩ := zero_potential_satisfies_hypotheses ht
    exact ⟨hq, hfirst, fun _ ⟨n, _, hz⟩ ↦ hsub ⟨n, hz.symm⟩,
      fun _ ⟨n, _, hz⟩ ↦ hadd ⟨n, hz.symm⟩⟩

end Papers.arxiv_1503_01869
