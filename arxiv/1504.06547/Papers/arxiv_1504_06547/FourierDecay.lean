module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Hill.Asymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_1504_06547.PotentialRegularity
public import Papers.arxiv_1504_06547.SpectralDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1504_06547.EigenfunctionFourier
import Papers.arxiv_1504_06547.IterationAlgebra
import Papers.arxiv_1504_06547.SeriesAsymptotics
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Fourier Decay and Inverse Gap-Length Theorem for Hill's Operator

Unified spectral-pair iteration, regularity bootstrap, Coskun's $O(n^{-2})$ inverse theorem,
$o(n^{-2})$ Fourier decay theorem, and Mathieu witness `2 cos(2πx)` (`arXiv:1504.06547v1`),
under standard Lean axioms. Source correspondence: (1.3), Theorem 1.1,
(2.41), (2.23), (2.24).
-/

public section
open Asymptotics Complex Filter MeasureTheory Set
open scoped FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

/-- Lower eigenvalue of the `K`-th instability gap (`0`, `μ_{2m}`, or `λ_{2m+1}`). -/
noncomputable def hillPairEigLower (q : ℝ → ℝ) (K : ℕ) : ℝ :=
  if K = 0 then 0 else if (K - 1) % 2 = 0 then ODE.hillAntiperiodicEig q (K - 1)
  else ODE.hillPeriodicEig q (K - 1)
theorem hillPairEigLower_def (q : ℝ → ℝ) (K : ℕ) :
    hillPairEigLower q K = if K = 0 then 0 else if (K - 1) % 2 = 0 then
      ODE.hillAntiperiodicEig q (K - 1) else ODE.hillPeriodicEig q (K - 1) := by rfl
@[simp] theorem hillPairEigLower_zero (q : ℝ → ℝ) : hillPairEigLower q 0 = 0 := by
  rw [hillPairEigLower_def]; simp
@[simp] theorem hillPairEigLower_odd (q : ℝ → ℝ) (m : ℕ) :
    hillPairEigLower q (2 * m + 1) = ODE.hillAntiperiodicEig q (2 * m) := by
  rw [hillPairEigLower_def]; simp
@[simp] theorem hillPairEigLower_even (q : ℝ → ℝ) (m : ℕ) :
    hillPairEigLower q (2 * m + 2) = ODE.hillPeriodicEig q (2 * m + 1) := by
  rw [hillPairEigLower_def]; simp
/-- Upper eigenvalue of the `K`-th instability gap (`0`, `μ_{2m+1}`, or `λ_{2m+2}`). -/
noncomputable def hillPairEigUpper (q : ℝ → ℝ) (K : ℕ) : ℝ :=
  if K = 0 then 0 else if (K - 1) % 2 = 0 then ODE.hillAntiperiodicEig q K
  else ODE.hillPeriodicEig q K
theorem hillPairEigUpper_def (q : ℝ → ℝ) (K : ℕ) :
    hillPairEigUpper q K = if K = 0 then 0 else if (K - 1) % 2 = 0 then
      ODE.hillAntiperiodicEig q K else ODE.hillPeriodicEig q K := by rfl
@[simp] theorem hillPairEigUpper_zero (q : ℝ → ℝ) : hillPairEigUpper q 0 = 0 := by
  rw [hillPairEigUpper_def]; simp
@[simp] theorem hillPairEigUpper_odd (q : ℝ → ℝ) (m : ℕ) :
    hillPairEigUpper q (2 * m + 1) = ODE.hillAntiperiodicEig q (2 * m + 1) := by
  rw [hillPairEigUpper_def]; simp
@[simp] theorem hillPairEigUpper_even (q : ℝ → ℝ) (m : ℕ) :
    hillPairEigUpper q (2 * m + 2) = ODE.hillPeriodicEig q (2 * m + 2) := by
  rw [hillPairEigUpper_def]; simp
/-- Ordering `hillPairEigLower q K ≤ hillPairEigUpper q K` for integrable potentials. -/
theorem hillPairEigLower_le_upper {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (K : ℕ) :
    hillPairEigLower q K ≤ hillPairEigUpper q K := by
  rcases K with _ | n; · simp
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [ODE.hillAntiperiodicEig_even_le_odd hq m]
  · simp [ODE.hillPeriodicEig_odd_le_even hq m]
/-- Exact relation `hillPairEigUpper q K - hillPairEigLower q K = ODE.hillGapLength q K`. -/
theorem hillPairEigUpper_sub_lower (q : ℝ → ℝ) (K : ℕ) :
    hillPairEigUpper q K - hillPairEigLower q K = ODE.hillGapLength q K := by
  rcases K with _ | n; · simp
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp
private lemma tendsto_parity_atTop {f : ℕ → ℝ} {L : ℝ}
    (ho : Tendsto (fun m : ℕ ↦ f (2 * m + 1)) atTop (𝓝 L))
    (he : Tendsto (fun m : ℕ ↦ f (2 * m + 2)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ho he ⊢; intro ε hε
  obtain ⟨M₁, hM₁⟩ := ho ε hε; obtain ⟨M₂, hM₂⟩ := he ε hε
  refine ⟨2 * max M₁ M₂ + 2, fun K hK ↦ ?_⟩; rcases K with _ | n; · omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;>
    [exact hM₁ m (by omega); exact hM₂ m (by omega)]
/-- High-frequency asymptotic for `hillPairEigLower`. -/
theorem tendsto_hillPairEigLower_sub_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun K : ℕ ↦ hillPairEigLower q K -
      (((K : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_parity_atTop
    (by simpa [hillPairEigLower_odd] using ODE.tendsto_hillAntiperiodicEig_even_sub_atTop hq)
    (by simpa [hillPairEigLower_even] using ODE.tendsto_hillPeriodicEig_odd_sub_atTop hq)
/-- High-frequency asymptotic for `hillPairEigUpper`. -/
theorem tendsto_hillPairEigUpper_sub_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun K : ℕ ↦ hillPairEigUpper q K -
      (((K : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)) atTop (𝓝 0) :=
  tendsto_parity_atTop
    (by simpa [hillPairEigUpper_odd] using ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop hq)
    (by simpa [hillPairEigUpper_even] using ODE.tendsto_hillPeriodicEig_even_sub_atTop hq)
private lemma neg_one_pow_odd (m : ℕ) : ((-1 : ℂ) ^ (2 * m + 1)) = -1 := by
  rw [pow_succ, pow_mul]; norm_num
private lemma neg_one_pow_even (m : ℕ) : ((-1 : ℂ) ^ (2 * m + 2)) = 1 := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
/-- Existence of a normalized twisted `(-1)^K`-eigenpair at `hillPairEigLower q K`. -/
theorem exists_normalized_twisted_eigenpair_hillPairEigLower {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ Ψ Ψ' : ℝ → ℂ, ODE.IsTwistedHillEigenpair q (hillPairEigLower q K : ℂ) ((-1 : ℂ) ^ K)
      Ψ Ψ' ∧ ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1 := by
  rcases K with _ | n; · omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simpa [hillPairEigLower_odd, neg_one_pow_odd] using
      ODE.exists_normalized_antiperiodic_eigenpair hq
        (ODE.hillDiscriminant_hillAntiperiodicEig hq (2 * m))
  · simpa [hillPairEigLower_even, neg_one_pow_even] using
      ODE.exists_normalized_periodic_eigenpair hq
        (ODE.hillDiscriminant_hillPeriodicEig hq (2 * m + 1))
/-- Existence of a normalized twisted `(-1)^K`-eigenpair at `hillPairEigUpper q K`. -/
theorem exists_normalized_twisted_eigenpair_hillPairEigUpper {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {K : ℕ} (hK : 1 ≤ K) :
    ∃ Ψ Ψ' : ℝ → ℂ, ODE.IsTwistedHillEigenpair q (hillPairEigUpper q K : ℂ) ((-1 : ℂ) ^ K)
      Ψ Ψ' ∧ ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1 := by
  rcases K with _ | n; · omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simpa [hillPairEigUpper_odd, neg_one_pow_odd] using
      ODE.exists_normalized_antiperiodic_eigenpair hq
        (ODE.hillDiscriminant_hillAntiperiodicEig hq (2 * m + 1))
  · simpa [hillPairEigUpper_even, neg_one_pow_even] using
      ODE.exists_normalized_periodic_eigenpair hq
        (ODE.hillDiscriminant_hillPeriodicEig hq (2 * m + 2))
/-- Existence of two orthonormal twisted `(-1)^K`-eigenpairs when a spectral gap closes. -/
theorem exists_two_orthonormal_twisted_eigenpairs_of_eq {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {K : ℕ} (hK : 1 ≤ K)
    (heq : hillPairEigLower q K = hillPairEigUpper q K) :
    ∃ Ψ₁ Ψ₁' Ψ₂ Ψ₂' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (hillPairEigLower q K : ℂ) ((-1 : ℂ) ^ K) Ψ₁ Ψ₁' ∧
      ODE.IsTwistedHillEigenpair q (hillPairEigLower q K : ℂ) ((-1 : ℂ) ^ K) Ψ₂ Ψ₂' ∧
      (∫ x in (0 : ℝ)..1, ‖Ψ₁ x‖ ^ 2 = 1) ∧ (∫ x in (0 : ℝ)..1, ‖Ψ₂ x‖ ^ 2 = 1) ∧
      (∫ x in (0 : ℝ)..1, Ψ₁ x * star (Ψ₂ x) = 0) := by
  rcases K with _ | n; · omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [hillPairEigLower_odd, hillPairEigUpper_odd] at heq
    simpa [hillPairEigLower_odd, neg_one_pow_odd] using
      (ODE.exists_two_orthonormal_antiperiodic_eigenpairs_iff hq _).mp
        ((ODE.hillAntiperiodicEig_even_eq_odd_iff_hillFundMat hq m).mp heq)
  · simp only [hillPairEigLower_even, hillPairEigUpper_even] at heq
    simpa [hillPairEigLower_even, neg_one_pow_even] using
      (ODE.exists_two_orthonormal_periodic_eigenpairs_iff hq _).mp
        ((ODE.hillPeriodicEig_odd_eq_even_iff_hillFundMat hq m).mp heq)
/-- Unit-sphere linear combinations of orthonormal twisted eigenpairs stay normalized. -/
theorem twisted_eigenpair_linear_comb {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {lam : ℝ} {ε : ℂ} {Ψ₁ Ψ₁' Ψ₂ Ψ₂' : ℝ → ℂ}
    (h₁ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ε Ψ₁ Ψ₁')
    (h₂ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ε Ψ₂ Ψ₂')
    (hn₁ : ∫ x in (0 : ℝ)..1, ‖Ψ₁ x‖ ^ 2 = 1) (hn₂ : ∫ x in (0 : ℝ)..1, ‖Ψ₂ x‖ ^ 2 = 1)
    (horth : ∫ x in (0 : ℝ)..1, Ψ₁ x * star (Ψ₂ x) = 0)
    {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ODE.IsTwistedHillEigenpair q (lam : ℂ) ε
      (fun x ↦ α * Ψ₁ x + β * Ψ₂ x) (fun x ↦ α * Ψ₁' x + β * Ψ₂' x) ∧
    ∫ x in (0 : ℝ)..1, ‖α * Ψ₁ x + β * Ψ₂ x‖ ^ 2 = 1 := by
  let Ψ : ℝ → ℂ := fun x ↦ α * Ψ₁ x + β * Ψ₂ x
  have h1c : ContinuousOn Ψ₁ [[0, 1]] :=
    uIcc_of_le (zero_le_one (α := ℝ)) ▸ h₁.isHillSolOn.continuousOn
  have h2c : ContinuousOn Ψ₂ [[0, 1]] :=
    uIcc_of_le (zero_le_one (α := ℝ)) ▸ h₂.isHillSolOn.continuousOn
  have hi1 : IntervalIntegrable (fun x ↦ ‖α‖ ^ 2 * ‖Ψ₁ x‖ ^ 2) volume 0 1 :=
    (h1c.norm.pow 2).intervalIntegrable.const_mul _
  have hi2 : IntervalIntegrable (fun x ↦ ‖β‖ ^ 2 * ‖Ψ₂ x‖ ^ 2) volume 0 1 :=
    (h2c.norm.pow 2).intervalIntegrable.const_mul _
  have hic_c : IntervalIntegrable (fun x ↦ (α * star β) * (Ψ₁ x * star (Ψ₂ x))) volume 0 1 :=
    ((h1c.mul (continuous_star.comp_continuousOn h2c)).intervalIntegrable).const_mul _
  have hic : IntervalIntegrable
      (fun x ↦ 2 * ((α * star β) * (Ψ₁ x * star (Ψ₂ x))).re) volume 0 1 :=
    ((Complex.reCLM.continuous.comp_continuousOn (continuousOn_const.mul
      (h1c.mul (continuous_star.comp_continuousOn h2c)))).intervalIntegrable).const_mul 2
  have hre : ∫ x in (0 : ℝ)..1, ((α * star β) * (Ψ₁ x * star (Ψ₂ x))).re = 0 := by
    change ∫ x in (0 : ℝ)..1, Complex.reCLM ((α * star β) * (Ψ₁ x * star (Ψ₂ x))) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm hic_c]; dsimp
    rw [intervalIntegral.integral_const_mul,
      show (∫ x in (0 : ℝ)..1, Ψ₁ x * starRingEnd ℂ (Ψ₂ x)) = 0 from horth,
      mul_zero, Complex.zero_re]
  have hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1 := by
    rw [show (fun x ↦ ‖Ψ x‖ ^ 2) = fun x ↦ (‖α‖ ^ 2 * ‖Ψ₁ x‖ ^ 2 + ‖β‖ ^ 2 * ‖Ψ₂ x‖ ^ 2) +
        2 * ((α * star β) * (Ψ₁ x * star (Ψ₂ x))).re from funext fun x ↦ by
      simp only [Ψ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring,
      intervalIntegral.integral_add (hi1.add hi2) hic, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hn₁, hn₂, hre]; linarith
  have hne : ∃ t ∈ Icc (0 : ℝ) 1, Ψ t ≠ 0 := by
    by_contra hz; push Not at hz
    have h0 : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 0 := (intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; simp [hz x hx]).trans intervalIntegral.integral_zero
    linarith
  exact ⟨⟨hne, (h₁.isHillSolOn.const_mul α).add (h₂.isHillSolOn.const_mul β) hq,
    by simp only [h₁.boundary_eq, h₂.boundary_eq]; ring,
    by simp only [h₁.deriv_boundary_eq, h₂.deriv_boundary_eq]; ring⟩, hnorm⟩
private lemma hillInner_halfMode_comb {Ψ₁ Ψ₂ : ℝ → ℂ} (hΨ₁ : ContinuousOn Ψ₁ (Icc 0 1))
    (hΨ₂ : ContinuousOn Ψ₂ (Icc 0 1)) (N : ℤ) (α β : ℂ) :
    hillInner (fun x ↦ α * Ψ₁ x + β * Ψ₂ x) (ODE.hillHalfMode N) =
      α * hillInner Ψ₁ (ODE.hillHalfMode N) + β * hillInner Ψ₂ (ODE.hillHalfMode N) := by
  have he : ContinuousOn (fun x ↦ star (ODE.hillHalfMode N x)) [[0, 1]] := (continuous_star.comp
    (by rw [show ODE.hillHalfMode N = fun x : ℝ ↦ Complex.exp (I * Real.pi * (N : ℂ) * x) from
      funext (ODE.hillHalfMode_def N)]; fun_prop)).continuousOn
  have hi {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (c : ℂ) : IntervalIntegrable
      (fun x ↦ c * (f x * star (ODE.hillHalfMode N x))) volume 0 1 := (((uIcc_of_le
    (zero_le_one (α := ℝ)) ▸ hf).intervalIntegrable).mul_continuousOn he).const_mul c
  simp only [hillInner_apply]
  rw [show (fun x ↦ (α * Ψ₁ x + β * Ψ₂ x) * star (ODE.hillHalfMode N x)) = fun x ↦
      α * (Ψ₁ x * star (ODE.hillHalfMode N x)) + β * (Ψ₂ x * star (ODE.hillHalfMode N x)) from
    funext fun _ ↦ by ring, intervalIntegral.integral_add (hi hΨ₁ α) (hi hΨ₂ β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
private lemma tendsto_log_pow_div_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.log x ^ k / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
private lemma eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (c : ℝ)
    (hc : 0 < c) : ∀ᶠ K : ℕ in atTop, f K ≤ c :=
  (Metric.tendsto_nhds.1 hf c hc).mono fun _ hK ↦
    (le_abs_self _).trans (by simpa [dist_zero_right] using hK.le)
private lemma eventually_abs_sub_sq_pi_le {lam : ℕ → ℝ} {Q₀ : ℝ}
    (hlim : Tendsto (fun K : ℕ ↦ lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀)) atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ |Q₀| + 1 :=
  (Metric.tendsto_nhds.1 hlim 1 one_pos).mono fun K hK ↦ by
    rw [dist_zero_right, Real.norm_eq_abs] at hK
    exact (by ring_nf : |lam K - ((K : ℝ) * Real.pi) ^ 2| =
      |(lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀)) + Q₀|).trans_le ((abs_add_le _ _).trans
      (by linarith))
private lemma eventually_nonresonant_conds (q : ℝ → ℝ) {lam : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlam : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C) :
    ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ (∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
        (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift (lam K) K k|) ∧
      (∫ x in (0 : ℝ)..1, |q x|) * (8 * (Real.log K + 1) / ((Real.pi ^ 2 / 2) * K)) ≤ 1 / 2 := by
  have hlog : Tendsto (fun K : ℕ ↦ (Real.log K + 1) / (K : ℝ)) atTop (𝓝 0) :=
    (by simpa [add_div] using (tendsto_log_pow_div_atTop 1).add (tendsto_log_pow_div_atTop 0) :
      Tendsto (fun x : ℝ ↦ (Real.log x + 1) / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun K : ℕ ↦ (∫ x in (0 : ℝ)..1, |q x|) *
      (8 * (Real.log K + 1) / ((Real.pi ^ 2 / 2) * K))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hlog.const_mul
      ((∫ x in (0 : ℝ)..1, |q x|) * 8 / (Real.pi ^ 2 / 2))).congr fun K ↦ by ring
  filter_upwards [eventually_ge_atTop 2, eventually_nonresonant_hillModeShift hC hlam,
    eventually_le_of_tendsto_zero hsmall (1 / 2) (by norm_num)] with K hK2 hΛ hs
  exact ⟨hK2, hΛ, hs⟩
private lemma eventually_rem_sq_le (q : ℝ → ℝ) : ∀ᶠ K : ℕ in atTop,
    (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / (Real.pi ^ 2 / 2) ^ 2) / (K : ℝ) ^ 2 ≤ 1 / 32 :=
  eventually_le_of_tendsto_zero (tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)) (1 / 32)
    (by norm_num)
/-- Eventually in `K`, the two-mode projection normalization error is `O(K⁻²)`. -/
theorem eventually_abs_norm_sq_hillProj_sub_one_le {q : ℝ → ℝ} {lam : ℕ → ℝ} {C : ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hC : 0 ≤ C)
    (hlam : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' →
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
      |‖hillProjPos Ψ K‖ ^ 2 + ‖hillProjNeg Ψ K‖ ^ 2 - 1| ≤
        (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / (Real.pi ^ 2 / 2) ^ 2) / (K : ℝ) ^ 2 := by
  filter_upwards [eventually_nonresonant_conds q hC hlam] with K ⟨hK2, hΛ, hsmall⟩ Ψ Ψ' hΨ hnorm
  exact abs_norm_sq_hillProj_sub_one_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
/-- Unified master spectral-pair Fourier coefficient bound combining the double-eigenvalue and
simple-eigenvalue dichotomy bounds. -/
theorem eventually_norm_hillFourierCoeff_le_of_pair_bounds {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (s ε : ℕ → ℝ)
    (hL : ∀ᶠ K : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (hillPairEigLower q K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' →
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
      let d := hillModeShift (hillPairEigLower q K) K 0 - s K
      ‖(d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤ ε K ∧
      ‖(d : ℂ) * hillProjNeg Ψ K - star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ ≤ ε K)
    (hU : ∀ᶠ K : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (hillPairEigUpper q K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' →
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
      let d := hillModeShift (hillPairEigUpper q K) K 0 - s K
      ‖(d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤ ε K ∧
      ‖(d : ℂ) * hillProjNeg Ψ K - star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ ≤ ε K) :
    ∀ᶠ K : ℕ in atTop, ‖hillFourierCoeff q (K : ℤ)‖ ≤
      max (32 * (2 * ε K)) (ODE.hillGapLength q K / 2 + 4 * (2 * ε K)) := by
  let C : ℝ := |∫ t in (0 : ℝ)..1, q t| + 1
  let d₀ : ℝ := Real.pi ^ 2 / 2; have hd₀ : 0 < d₀ := by positivity
  filter_upwards [eventually_nonresonant_conds q (by positivity : 0 ≤ C)
      (eventually_abs_sub_sq_pi_le (tendsto_hillPairEigLower_sub_atTop hq)),
    eventually_nonresonant_conds q (by positivity : 0 ≤ C)
      (eventually_abs_sub_sq_pi_le (tendsto_hillPairEigUpper_sub_atTop hq)),
    eventually_rem_sq_le q, hL, hU] with K ⟨hK2, hΛL, hsmall⟩ ⟨_, hΛU, _⟩ hε_le hLK hUK
  let ε₀ : ℝ := (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d₀ ^ 2) / (K : ℝ) ^ 2
  by_cases heq : hillPairEigLower q K = hillPairEigUpper q K
  · obtain ⟨Ψ₁, Ψ₁', Ψ₂, Ψ₂', hΨ₁, hΨ₂, hn₁, hn₂, horth⟩ :=
      exists_two_orthonormal_twisted_eigenpairs_of_eq hq (by omega) heq
    have hdbl := doubleEigenvalue_coeff_bound (u₁ := hillProjPos Ψ₁ K)
      (v₁ := hillProjNeg Ψ₁ K) (u₂ := hillProjPos Ψ₂ K) (v₂ := hillProjNeg Ψ₂ K)
      (c := hillFourierCoeff q (K : ℤ)) (d := hillModeShift (hillPairEigLower q K) K 0 - s K)
      (ε_u := ε K) (ε_v := ε K) (ε_n := ε₀) (by linarith) fun α β hαβ ↦ by
        obtain ⟨hΨ, hnorm⟩ := twisted_eigenpair_linear_comb hq hΨ₁ hΨ₂ hn₁ hn₂ horth hαβ
        have hc := hillInner_halfMode_comb hΨ₁.isHillSolOn.continuousOn
          hΨ₂.isHillSolOn.continuousOn
        have hu := hc (K : ℤ) α β; have hv := hc (-(K : ℤ)) α β
        simp only [← hillProjPos_apply, ← hillProjNeg_apply] at hu hv
        obtain ⟨he1, he2⟩ := hLK _ _ hΨ hnorm
        have hlow := (abs_le.mp (abs_norm_sq_hillProj_sub_one_le
          hq hΨ hnorm hK2 hd₀ hΛL hsmall)).1
        rw [hu, hv] at he1 he2 hlow; exact ⟨by linarith, he1, he2⟩
    exact (hdbl.1.trans (by linarith [norm_nonneg (hillFourierCoeff q (K : ℤ)), hdbl.1])).trans
      (le_max_left _ _)
  · obtain ⟨Ψ₁, Ψ₁', hΨ₁, hn₁⟩ :=
      exists_normalized_twisted_eigenpair_hillPairEigLower hq (by omega : 1 ≤ K)
    obtain ⟨Ψ₂, Ψ₂', hΨ₂, hn₂⟩ :=
      exists_normalized_twisted_eigenpair_hillPairEigUpper hq (by omega : 1 ≤ K)
    obtain ⟨hu₁, hv₁⟩ := hLK Ψ₁ Ψ₁' hΨ₁ hn₁; obtain ⟨hu₂, hv₂⟩ := hUK Ψ₂ Ψ₂' hΨ₂ hn₂
    have hcross : ‖hillProjPos Ψ₂ K * hillProjNeg Ψ₁ K +
        hillProjPos Ψ₁ K * hillProjNeg Ψ₂ K‖ ≤ ε₀ := (norm_hillProj_cross_le hq hΨ₁ hΨ₂
      (by omega : 1 ≤ K) heq).trans ((mul_le_mul (Real.sqrt_le_sqrt
        (integral_norm_sq_hillEigenRemainder_le hq hΨ₁ hn₁ hK2 hd₀ hΛL hsmall))
      (Real.sqrt_le_sqrt (integral_norm_sq_hillEigenRemainder_le hq hΨ₂ hn₂ hK2 hd₀ hΛU hsmall))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity)))
    have hd_le : hillModeShift (hillPairEigLower q K) K 0 - s K ≤
        hillModeShift (hillPairEigUpper q K) K 0 - s K := by
      have := hillPairEigLower_le_upper hq K
      rw [hillModeShift_zero, hillModeShift_zero]; linarith
    have hsimp := simpleEigenvalue_coeff_bound
      (abs_norm_sq_hillProj_sub_one_le hq hΨ₁ hn₁ hK2 hd₀ hΛL hsmall)
      (abs_norm_sq_hillProj_sub_one_le hq hΨ₂ hn₂ hK2 hd₀ hΛU hsmall)
      hu₁ hv₁ hu₂ hv₂ hcross (by linarith) hε_le hd_le
    rwa [show (hillModeShift (hillPairEigUpper q K) K 0 - s K) -
        (hillModeShift (hillPairEigLower q K) K 0 - s K) = ODE.hillGapLength q K by
      rw [hillModeShift_zero, hillModeShift_zero, ← hillPairEigUpper_sub_lower]; ring,
      show ε K + ε K = 2 * ε K by ring] at hsimp
/-- First-order Fourier coefficient bound (`O(log K / K) + l_K / 2`). -/
theorem eventually_norm_hillFourierCoeff_le_firstOrder {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    ∀ᶠ K : ℕ in atTop,
      let ε₁ : ℕ → ℝ := fun n ↦
        (64 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / Real.pi ^ 2) * (Real.log n + 1) / n
      ‖hillFourierCoeff q (K : ℤ)‖ ≤
        max (32 * (2 * ε₁ K)) (ODE.hillGapLength q K / 2 + 4 * (2 * ε₁ K)) := by
  let Q₀ : ℝ := ∫ t in (0 : ℝ)..1, q t
  have hc0_eq : hillFourierCoeff q 0 = (Q₀ : ℂ) := by
    rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal]
  refine eventually_norm_hillFourierCoeff_le_of_pair_bounds hq (fun _ ↦ Q₀) _ ?_ ?_ <;> [
    refine (eventually_nonresonant_conds q (by positivity : 0 ≤ |Q₀| + 1)
      (eventually_abs_sub_sq_pi_le (tendsto_hillPairEigLower_sub_atTop hq))).mono ?_;
    refine (eventually_nonresonant_conds q (by positivity : 0 ≤ |Q₀| + 1)
      (eventually_abs_sub_sq_pi_le (tendsto_hillPairEigUpper_sub_atTop hq))).mono ?_] <;>
    (intro K ⟨hK2, hΛ, hsmall⟩ Ψ Ψ' hΨ hnorm
     have hp := norm_oneStep_pos_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
     have hn := norm_oneStep_neg_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
     rw [hc0_eq, ← Complex.ofReal_sub] at hp hn; rw [hillFourierCoeff_neg] at hn
     exact ⟨hp.trans_eq (by ring), hn.trans_eq (by ring)⟩)
/-- Logarithmic Fourier decay `‖c_k‖ ≤ C₁ (log |k| + 1) / |k|` whenever `l_n = O(n⁻²)`. -/
theorem exists_norm_hillFourierCoeff_le_log_div {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    ∃ C₁ > 0, ∀ k : ℤ, k ≠ 0 →
      ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)| := by
  obtain ⟨M₀, hM⟩ := Asymptotics.isBigO_iff.mp hl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_norm_hillFourierCoeff_le_firstOrder hq).and (hM.and (eventually_ge_atTop 1)))
  let A : ℝ := 64 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / Real.pi ^ 2
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
  let B : ℝ := max (64 * A) (M / 2 + 8 * A)
  let C₁ : ℝ := max B (max ((∫ x in (0 : ℝ)..1, |q x|) * N₀) 1)
  refine ⟨C₁, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)),
    fun k hk ↦ ?_⟩
  have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc_abs : ‖hillFourierCoeff q k‖ = ‖hillFourierCoeff q (k.natAbs : ℤ)‖ := by
    rcases Int.natAbs_eq k with h | h; · rw [← h]
    · conv_lhs => rw [h, norm_hillFourierCoeff_neg]
  rw [hk_abs, hc_abs]; set K : ℕ := k.natAbs
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)
  have hlog0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hK_div : (K : ℝ)⁻¹ ≤ (Real.log K + 1) / K := by
    rw [← one_div (K : ℝ)]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hKN : N₀ ≤ K
  · obtain ⟨hfst, hgap, _⟩ := hN₀ K hKN
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hgap
    have hgap' : ODE.hillGapLength q K ≤ M * ((K : ℝ) ^ 2)⁻¹ := (le_abs_self _).trans
      (hgap.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    have hinv_le : ((K : ℝ) ^ 2)⁻¹ ≤ (Real.log K + 1) / K :=
      (inv_anti₀ (by positivity) (by nlinarith)).trans hK_div
    have h1 : 32 * (2 * (A * (Real.log K + 1) / K)) ≤ B * ((Real.log K + 1) / K) :=
      (by ring : _ = (64 * A) * ((Real.log K + 1) / K)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : ODE.hillGapLength q K / 2 + 4 * (2 * (A * (Real.log K + 1) / K)) ≤
        B * ((Real.log K + 1) / K) := by
      have hd : ODE.hillGapLength q K / 2 ≤ (M / 2) * ((K : ℝ) ^ 2)⁻¹ :=
        (div_le_div_of_nonneg_right hgap' zero_le_two).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ M / 2)
      have h8 : 4 * (2 * (A * (Real.log K + 1) / K)) = (8 * A) * ((Real.log K + 1) / K) := by ring
      exact (by linarith : _ ≤ (M / 2 + 8 * A) * ((Real.log K + 1) / K)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact (hfst.trans (max_le h1 h2)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq (by ring))
  · have h1 : (1 : ℝ) ≤ N₀ * ((Real.log K + 1) / K) :=
      (mul_inv_cancel₀ (by positivity : (K : ℝ) ≠ 0)).symm.trans_le
        (mul_le_mul (Nat.cast_le.mpr (by omega)) hK_div (by positivity) (by positivity))
    have hq_nn : 0 ≤ ∫ x in (0 : ℝ)..1, |q x| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hle1 : ∫ x in (0 : ℝ)..1, |q x| ≤
        ((∫ x in (0 : ℝ)..1, |q x|) * N₀) * ((Real.log K + 1) / K) := by
      simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left h1 hq_nn
    have hle2 : ((∫ x in (0 : ℝ)..1, |q x|) * N₀) * ((Real.log K + 1) / K) ≤
        C₁ * (Real.log K + 1) / K := (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)).trans_eq (by ring)
    exact (norm_hillFourierCoeff_le q (K : ℤ)).trans (hle1.trans hle2)
private lemma isBigO_add_of_le_max {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {f : ι → E} {a b : ι → ℝ} (hf : ∀ᶠ x in l, ‖f x‖ ≤ max (a x) (b x)) :
    f =O[l] (fun x ↦ ‖a x‖ + ‖b x‖) :=
  Asymptotics.IsBigO.of_bound 1 (hf.mono fun _ h ↦ by
    rw [one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact h.trans (max_le ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _)))))
private lemma isBigO_of_le_max {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {f : ι → E} {a b g : ι → ℝ} (hf : ∀ᶠ x in l, ‖f x‖ ≤ max (a x) (b x))
    (ha : a =O[l] g) (hb : b =O[l] g) : f =O[l] g :=
  (isBigO_add_of_le_max hf).trans (ha.norm_left.add hb.norm_left)
private lemma isLittleO_of_le_max {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {f : ι → E} {a b g : ι → ℝ} (hf : ∀ᶠ x in l, ‖f x‖ ≤ max (a x) (b x))
    (ha : a =o[l] g) (hb : b =o[l] g) : f =o[l] g :=
  (isBigO_add_of_le_max hf).trans_isLittleO (ha.norm_left.add hb.norm_left)
private lemma norm_max_le_max_norm (a b : ℝ) : ‖max a b‖ ≤ max ‖a‖ ‖b‖ := by
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left a b, le_max_left |a| |b|],
    max_le ((le_abs_self a).trans (le_max_left _ _)) ((le_abs_self b).trans (le_max_right _ _))⟩
private noncomputable def hillReducedErr (q : ℝ → ℝ) (lam : ℕ → ℝ) (K : ℕ) : ℝ :=
  ‖hillSeriesA1 q (lam K) K - hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K‖ +
    ‖hillSeriesA2 q (lam K) K - hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K‖ +
    max (‖hillSeriesB1 q (lam K) K‖ + ‖hillSeriesB2 q (lam K) K‖)
      (‖hillSeriesB1Prime q (lam K) K‖ + ‖hillSeriesB2Prime q (lam K) K‖) +
    (4 * ∫ t in (0 : ℝ)..1, |q t|) *
      (((∫ t in (0 : ℝ)..1, |q t|) / (Real.pi ^ 2 / 2)) * (8 * (Real.log K + 1) / K)) ^ 3
private lemma isLittleO_hillRemBound (q : ℝ → ℝ) :
    (fun K : ℕ ↦ (4 * ∫ t in (0 : ℝ)..1, |q t|) *
      (((∫ t in (0 : ℝ)..1, |q t|) / (Real.pi ^ 2 / 2)) *
        (8 * (Real.log K + 1) / K)) ^ 3) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hsum : Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x + 3 * (Real.log x ^ 2 / x) +
      3 * (Real.log x ^ 1 / x) + Real.log x ^ 0 / x) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_log_pow_div_atTop 3).add ((tendsto_log_pow_div_atTop 2).const_mul 3)).add
        ((tendsto_log_pow_div_atTop 1).const_mul 3)).add (tendsto_log_pow_div_atTop 0)
  have hcube : Tendsto (fun K : ℕ ↦ (Real.log K + 1) ^ 3 / (K : ℝ)) atTop (𝓝 0) :=
    (hsum.congr (fun x ↦ by simp only [pow_zero, pow_one]; ring) :
      Tendsto (fun x : ℝ ↦ (Real.log x + 1) ^ 3 / x) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
  have h3 : (fun K : ℕ ↦ ((Real.log K + 1) / K) ^ 3) =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (hcube.congr' ?_)
    · filter_upwards [eventually_ge_atTop 1] with K hK h0
      have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; exact absurd h0 (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK; field_simp
  exact (h3.const_mul_left ((4 * ∫ t in (0 : ℝ)..1, |q t|) *
    (((∫ t in (0 : ℝ)..1, |q t|) / (Real.pi ^ 2 / 2)) * 8) ^ 3)).congr_left fun _ ↦ by ring
private lemma isBigO_inv_sq_to_log_div_sq {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹)) :
    f =O[atTop] (fun K : ℕ ↦ Real.log K / (K : ℝ) ^ 2) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (max 1 ⌈Real.exp 1⌉₊)] with K hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_left 1 _) hK
  have hlog : 1 ≤ Real.log (K : ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr
    ((Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast le_trans (le_max_right 1 _) hK))
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))]
  exact (div_le_div_of_nonneg_right hlog (sq_nonneg _)).trans_eq' (by ring)
private lemma reduced_iteration_bound {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' →
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
      let d := hillModeShift (lam K) K 0 - (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
        hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re
      ‖(d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤
        hillReducedErr q lam K ∧
      ‖(d : ℂ) * hillProjNeg Ψ K - star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ ≤
        hillReducedErr q lam K := by
  have hbd : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ 1 :=
    (Metric.tendsto_nhds.1 hlam 1 one_pos).mono fun _ hK ↦ by
      simpa [dist_zero_right, Real.norm_eq_abs] using hK.le
  filter_upwards [eventually_nonresonant_conds q zero_le_one hbd] with
      K ⟨hK2, hΛ, hsmall⟩ Ψ Ψ' hΨ hnorm
  have hpar := norm_sq_hillProj_add_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
  have hts0 : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hu_le : ‖hillProjPos Ψ K‖ ≤ 1 := by
    nlinarith [norm_nonneg (hillProjPos Ψ K), sq_nonneg ‖hillProjNeg Ψ K‖]
  have hv_le : ‖hillProjNeg Ψ K‖ ≤ 1 := by
    nlinarith [norm_nonneg (hillProjNeg Ψ K), sq_nonneg ‖hillProjPos Ψ K‖]
  have ha_real : ((hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
      hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re : ℂ) =
      hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
        hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K :=
    Complex.ext rfl (by simp [im_hillSeriesA1_eq_zero, im_hillSeriesA2_eq_zero])
  have hp := lemmaitera_pos hq hΨ hK2 (by positivity) hΛ
  have hn := lemmaitera_neg hq hΨ hK2 (by positivity) hΛ
  rw [hc0, sub_zero] at hp hn
  rw [hillSeriesA1Prime_eq_hillSeriesA1, hillSeriesA2Prime_eq_hillSeriesA2] at hn
  let dA1 := hillSeriesA1 q (lam K) K - hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K
  let dA2 := hillSeriesA2 q (lam K) K - hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K
  have hstep_bd {lhs b1 b2 w y r : ℂ} (heq : lhs = (dA1 + dA2) * w + (b1 + b2) * y + r)
      (hw : ‖w‖ ≤ 1) (hy : ‖y‖ ≤ 1)
      (hb : ‖b1‖ + ‖b2‖ ≤ max (‖hillSeriesB1 q (lam K) K‖ + ‖hillSeriesB2 q (lam K) K‖)
        (‖hillSeriesB1Prime q (lam K) K‖ + ‖hillSeriesB2Prime q (lam K) K‖))
      (hr : ‖r‖ ≤ (4 * ∫ t in (0 : ℝ)..1, |q t|) *
        (((∫ t in (0 : ℝ)..1, |q t|) / (Real.pi ^ 2 / 2)) * (8 * (Real.log K + 1) / K)) ^ 3) :
      ‖lhs‖ ≤ hillReducedErr q lam K := by
    have hA : ‖(dA1 + dA2) * w‖ ≤ ‖dA1‖ + ‖dA2‖ := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (norm_add_le _ _)
    have hB : ‖(b1 + b2) * y‖ ≤ ‖b1‖ + ‖b2‖ := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans (norm_add_le _ _)
    rw [heq]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hA (hB.trans hb))) hr)).trans_eq rfl
  exact ⟨hstep_bd (by rw [Complex.ofReal_sub, ha_real]; linear_combination hp) hu_le hv_le
      (le_max_left _ _) (norm_hillRemainderR2_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall),
    hstep_bd (by rw [Complex.ofReal_sub, ha_real, ← hillFourierCoeff_neg]; linear_combination hn)
      hv_le hu_le (le_max_right _ _)
      (norm_hillRemainderR2Prime_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall)⟩
private lemma integral_eq_zero_of_hc0 {q : ℝ → ℝ} (hc0 : hillFourierCoeff q 0 = 0) :
    ∫ t in (0 : ℝ)..1, q t = 0 := by
  have h0 := hillFourierCoeff_zero_eq_integral q
  rw [hc0, intervalIntegral.integral_ofReal] at h0; exact Complex.ofReal_eq_zero.mp h0.symm
private lemma isBigO_hillReducedErr_of_log_div {q : ℝ → ℝ} {lam : ℕ → ℝ} {C₁ : ℝ}
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0))
    (hc : ∀ k : ℤ, k ≠ 0 → ‖hillFourierCoeff q k‖ ≤ C₁ * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    hillReducedErr q lam =O[atTop] (fun K : ℕ ↦ Real.log K / (K : ℝ) ^ 2) := by
  have hbd : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ 1 :=
    (Metric.tendsto_nhds.1 hlam 1 one_pos).mono fun _ hK ↦ by
      simpa [dist_zero_right, Real.norm_eq_abs] using hK.le
  have hB := isBigO_of_le_max (Eventually.of_forall fun _ ↦ norm_max_le_max_norm _ _)
    ((isBigO_hillSeriesB1_of_log_div hbd hc).norm_left.add
      (isBigO_inv_sq_to_log_div_sq
        (isLittleO_hillSeriesB2_of_log_div hbd hc).isBigO.norm_left)).norm_left
    ((isBigO_hillSeriesB1Prime_of_log_div hbd hc).norm_left.add
      (isBigO_inv_sq_to_log_div_sq
        (isLittleO_hillSeriesB2Prime_of_log_div hbd hc).isBigO.norm_left)).norm_left
  exact ((((isBigO_inv_sq_to_log_div_sq
      (isLittleO_hillSeriesA1_sub_unperturbed q hlam).isBigO.norm_left).add
    (isBigO_inv_sq_to_log_div_sq
      (isLittleO_hillSeriesA2_sub_unperturbed q hlam).isBigO.norm_left)).add hB).add
    (isBigO_inv_sq_to_log_div_sq (isLittleO_hillRemBound q).isBigO)).congr_left
    fun _ ↦ by dsimp only [hillReducedErr]
/-- Reduced third-order eigenpair iteration relations with `o(K⁻²)` error for any `a.e.`
periodic absolutely continuous mean-zero potential. -/
theorem isLittleO_reduced_iteration_of_ae_ac {q : ℝ → ℝ} {lam : ℕ → ℝ}
    (hac : ∃ qReg, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q)
    (hc0 : hillFourierCoeff q 0 = 0)
    (hlam : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ K, 0 ≤ ε K) ∧ ε =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) ∧
      ∀ᶠ K : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
        ODE.IsTwistedHillEigenpair q (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' →
        (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
        let d := hillModeShift (lam K) K 0 -
          (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
            hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re
        ‖(d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤ ε K ∧
        ‖(d : ℂ) * hillProjNeg Ψ K -
            star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ ≤ ε K := by
  obtain ⟨_, _, hacReg, hae⟩ := id hac
  have hq : IntervalIntegrable q volume 0 1 := hacReg.continuousOn.intervalIntegrable.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ hx _ ↦ hx))
  have hq0 : 0 ≤ ∫ t in (0 : ℝ)..1, |q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hnn (K : ℕ) : 0 ≤ hillReducedErr q lam K := by
    have hmax : 0 ≤ max (‖hillSeriesB1 q (lam K) K‖ + ‖hillSeriesB2 q (lam K) K‖)
        (‖hillSeriesB1Prime q (lam K) K‖ + ‖hillSeriesB2Prime q (lam K) K‖) :=
      le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hdiv : 0 ≤ (Real.log K + 1) / K := by
      cases K <;> [simp; exact div_nonneg (add_nonneg (Real.log_nonneg (by simp)) zero_le_one)
        (Nat.cast_nonneg _)]
    dsimp only [hillReducedErr]; positivity
  have hB := isLittleO_of_le_max (Eventually.of_forall fun _ ↦ norm_max_le_max_norm _ _)
    ((isLittleO_hillSeriesB1_of_ae_ac hac hc0 hlam).norm_left.add
      (isLittleO_hillSeriesB2_of_ae_ac hac hlam).norm_left).norm_left
    ((isLittleO_hillSeriesB1Prime_of_ae_ac hac hc0 hlam).norm_left.add
      (isLittleO_hillSeriesB2Prime_of_ae_ac hac hlam).norm_left).norm_left
  have ho : hillReducedErr q lam =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) :=
    ((((isLittleO_hillSeriesA1_sub_unperturbed q hlam).norm_left.add
        (isLittleO_hillSeriesA2_sub_unperturbed q hlam).norm_left).add hB).add
      (isLittleO_hillRemBound q)).congr_left fun _ ↦ by dsimp only [hillReducedErr]
  exact ⟨hillReducedErr q lam, hnn, ho, reduced_iteration_bound hq hc0 hlam⟩
private lemma zeroMeanShift_props {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1) :
    let q₀ : ℝ → ℝ := fun x ↦ q x - ∫ t in (0 : ℝ)..1, q t
    Function.Periodic q₀ 1 ∧ IntervalIntegrable q₀ volume 0 1 ∧
      hillFourierCoeff q₀ 0 = 0 ∧ ODE.hillGapLength q₀ = ODE.hillGapLength q := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, q t
  refine ⟨fun x ↦ by dsimp only; rw [hper x], hq.sub intervalIntegrable_const, ?_, ?_⟩
  · rw [hillFourierCoeff_sub_const_zero hq c, hillFourierCoeff_zero_eq_integral,
      intervalIntegral.integral_ofReal, sub_self]
  · exact funext fun n ↦ by
      simpa only [sub_eq_add_neg] using ODE.hillGapLength_add_const hq (-c) n
private lemma exists_ac_periodic_of_isBigO_of_zero_mean {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hc0 : hillFourierCoeff q 0 = 0)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    ∃ qReg : ℝ → ℝ, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q := by
  obtain ⟨C₁, _, hc⟩ := exists_norm_hillFourierCoeff_le_log_div hq hl
  have hmean := integral_eq_zero_of_hc0 hc0
  have hlimL : Tendsto (fun K : ℕ ↦ hillPairEigLower q K - ((K : ℝ) * Real.pi) ^ 2)
      atTop (𝓝 0) := by simpa [hmean] using tendsto_hillPairEigLower_sub_atTop hq
  have hlimU : Tendsto (fun K : ℕ ↦ hillPairEigUpper q K - ((K : ℝ) * Real.pi) ^ 2)
      atTop (𝓝 0) := by simpa [hmean] using tendsto_hillPairEigUpper_sub_atTop hq
  have hεO := isBigO_of_le_max (Eventually.of_forall fun _ ↦ norm_max_le_max_norm _ _)
    (isBigO_hillReducedErr_of_log_div hlimL hc).norm_left
    (isBigO_hillReducedErr_of_log_div hlimU hc).norm_left
  have hbd := eventually_norm_hillFourierCoeff_le_of_pair_bounds hq _
    (fun K ↦ max (hillReducedErr q (hillPairEigLower q) K)
      (hillReducedErr q (hillPairEigUpper q) K))
    ((reduced_iteration_bound hq hc0 hlimL).mono fun _ h Ψ Ψ' hΨ hn ↦
      ⟨(h Ψ Ψ' hΨ hn).1.trans (le_max_left _ _), (h Ψ Ψ' hΨ hn).2.trans (le_max_left _ _)⟩)
    ((reduced_iteration_bound hq hc0 hlimU).mono fun _ h Ψ Ψ' hΨ hn ↦
      ⟨(h Ψ Ψ' hΨ hn).1.trans (le_max_right _ _), (h Ψ Ψ' hΨ hn).2.trans (le_max_right _ _)⟩)
  have hO : (fun n : ℕ ↦ ‖hillFourierCoeff q n‖) =O[atTop]
      (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ 2) := (isBigO_of_le_max hbd
    ((hεO.const_mul_left 2).const_mul_left 32)
    ((((isBigO_inv_sq_to_log_div_sq hl).const_mul_left (1 / 2)).congr_left fun _ ↦ by ring).add
      ((hεO.const_mul_left 2).const_mul_left 4))).norm_left
  obtain ⟨qReg, hperReg, hacReg, _, _, _, _, _, hae⟩ :=
    exists_ac_periodic_of_summable_mul_sq hper hq (summable_mul_sq_of_isBigO_log_div_sq hO)
  exact ⟨qReg, hperReg, hacReg, hae⟩
/-- Any `1`-periodic integrable potential with `l_n = O(n⁻²)` admits an `a.e.` equal
`1`-periodic absolutely continuous representative. -/
theorem exists_ac_periodic_of_isBigO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    ∃ qReg : ℝ → ℝ, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      qReg =ᵐ[volume] q := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, q t
  obtain ⟨hper₀, hq₀, hc0₀, hgap⟩ := zeroMeanShift_props hper hq
  obtain ⟨q₀Reg, hperReg, hacReg, hae⟩ :=
    exists_ac_periodic_of_isBigO_of_zero_mean hper₀ hq₀ hc0₀ (hgap ▸ hl)
  exact ⟨fun x ↦ q₀Reg x + c, fun x ↦ by dsimp only; rw [hperReg x],
    hacReg.add (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval,
    hae.mono fun x hx ↦ by dsimp only; linarith⟩
private lemma cocompact_int_natAbs_step {f : ℤ → ℂ} (hf : ∀ k : ℤ, ‖f (-k)‖ = ‖f k‖)
    {C : ℝ} {N : ℕ} (hN : ∀ b : ℕ, N ≤ b → ‖f b‖ ≤ C * ‖((b : ℝ) ^ 2)⁻¹‖) :
    ∀ᶠ k : ℤ in cocompact ℤ, ‖f k‖ ≤ C * ‖((k : ℝ) ^ 2)⁻¹‖ := by
  rw [cocompact_eq_cofinite, eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun k hk ↦ ?_
  simp only [Set.mem_Icc]; by_contra hnot
  have hk_bd := hN k.natAbs (by omega)
  have hf_eq : ‖f k‖ = ‖f (k.natAbs : ℤ)‖ := by
    rcases Int.natAbs_eq k with h1 | h1; · rw [← h1]
    · conv_lhs => rw [h1, hf]
  have hinv : ‖(((k.natAbs : ℕ) : ℝ) ^ 2)⁻¹‖ = ‖((k : ℝ) ^ 2)⁻¹‖ := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  rw [← hf_eq, hinv] at hk_bd; exact hk hk_bd
private lemma master_bound_of_isBigO {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) ∧
      ∀ᶠ K : ℕ in atTop, ‖hillFourierCoeff q (K : ℤ)‖ ≤
        max (32 * (2 * ε K)) (ODE.hillGapLength q K / 2 + 4 * (2 * ε K)) := by
  obtain ⟨hper₀, hq₀, hc0₀, hgap⟩ := zeroMeanShift_props hper hq
  have hac := exists_ac_periodic_of_isBigO_of_zero_mean hper₀ hq₀ hc0₀ (hgap ▸ hl)
  have hmean := integral_eq_zero_of_hc0 hc0₀
  obtain ⟨εL, _, hεLo, hL⟩ := isLittleO_reduced_iteration_of_ae_ac hac hc0₀
    (by simpa [hmean] using tendsto_hillPairEigLower_sub_atTop hq₀)
  obtain ⟨εU, _, hεUo, hU⟩ := isLittleO_reduced_iteration_of_ae_ac hac hc0₀
    (by simpa [hmean] using tendsto_hillPairEigUpper_sub_atTop hq₀)
  refine ⟨fun K ↦ max (εL K) (εU K), isLittleO_of_le_max
    (Eventually.of_forall fun _ ↦ norm_max_le_max_norm _ _) hεLo.norm_left hεUo.norm_left, ?_⟩
  have hbd := eventually_norm_hillFourierCoeff_le_of_pair_bounds hq₀ _ (fun K ↦ max (εL K) (εU K))
    (hL.mono fun _ h Ψ Ψ' hΨ hn ↦
      ⟨(h Ψ Ψ' hΨ hn).1.trans (le_max_left _ _), (h Ψ Ψ' hΨ hn).2.trans (le_max_left _ _)⟩)
    (hU.mono fun _ h Ψ Ψ' hΨ hn ↦
      ⟨(h Ψ Ψ' hΨ hn).1.trans (le_max_right _ _), (h Ψ Ψ' hΨ hn).2.trans (le_max_right _ _)⟩)
  filter_upwards [hbd, eventually_ge_atTop 1] with K hK h1
  rwa [hillFourierCoeff_sub_const_of_ne_zero hq _ (by omega), hgap] at hK
/-- Coskun's theorem (one-sided): if `l_n = O(n⁻²)`, then `c_n = O(n⁻²)` as `n → ∞`. -/
theorem isBigO_hillFourierCoeff_of_isBigO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    (fun n : ℕ ↦ hillFourierCoeff q n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  obtain ⟨ε, hεo, hbd⟩ := master_bound_of_isBigO hper hq hl
  exact isBigO_of_le_max hbd ((hεo.isBigO.const_mul_left 2).const_mul_left 32)
    (((hl.const_mul_left (1 / 2)).congr_left fun _ ↦ by ring).add
      ((hεo.isBigO.const_mul_left 2).const_mul_left 4))
/-- Coskun's theorem (two-sided): if `l_n = O(n⁻²)`, then `c_n = O(n⁻²)` along `cocompact ℤ`. -/
theorem isBigO_hillFourierCoeff_cocompact_of_isBigO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    (fun n : ℤ ↦ hillFourierCoeff q n) =O[cocompact ℤ] (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (isBigO_hillFourierCoeff_of_isBigO_hillGapLength hper hq hl)
  exact Asymptotics.isBigO_iff.mpr ⟨C, cocompact_int_natAbs_step
    (norm_hillFourierCoeff_neg q) (eventually_atTop.mp hC).choose_spec⟩
/-- Inverse Fourier decay theorem (one-sided): if `l_n = o(n⁻²)`, then `c_n = o(n⁻²)` as
`n → ∞`. -/
theorem isLittleO_hillFourierCoeff_of_isLittleO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    (fun n : ℕ ↦ hillFourierCoeff q n) =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  obtain ⟨ε, hεo, hbd⟩ := master_bound_of_isBigO hper hq hl.isBigO
  exact isLittleO_of_le_max hbd ((hεo.const_mul_left 2).const_mul_left 32)
    (((hl.const_mul_left (1 / 2)).congr_left fun _ ↦ by ring).add
      ((hεo.const_mul_left 2).const_mul_left 4))
/-- Inverse Fourier decay theorem (two-sided): if `l_n = o(n⁻²)`, then `c_n = o(n⁻²)` along
`cocompact ℤ`. -/
theorem isLittleO_hillFourierCoeff_cocompact_of_isLittleO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) :
    (fun n : ℤ ↦ hillFourierCoeff q n) =o[cocompact ℤ] (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]; intro C hC
  exact cocompact_int_natAbs_step (norm_hillFourierCoeff_neg q)
    (eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp
      (isLittleO_hillFourierCoeff_of_isLittleO_hillGapLength hper hq hl)) hC)).choose_spec
/-- Non-constant smooth `1`-periodic Mathieu witness `q(x) = 2 cos(2π x)` satisfying
`l_n = o(n⁻²)`. -/
theorem isLittleO_hillGapLength_two_mul_cos :
    let q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    Function.Periodic q 1 ∧ IntervalIntegrable q volume 0 1 ∧ ¬ (q =ᵐ[volume] 0) ∧
      ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  set q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  obtain ⟨hper, hac, hc0, hsq, -⟩ := not_lemmaa12_printed_neg_sign
  have hq : IntervalIntegrable q volume 0 1 := hac.continuousOn.intervalIntegrable
  have hnz : ¬ (q =ᵐ[volume] 0) := fun h0 ↦ by
    have hz : ∫ x in (0 : ℝ)..1, q x ^ 2 = 0 :=
      (intervalIntegral.integral_congr_ae (h0.mono fun x hx _ ↦ by simp [hx])).trans
        intervalIntegral.integral_zero
    linarith
  have hcK : ∀ K : ℕ, 2 ≤ K → hillFourierCoeff q (K : ℤ) = 0 := fun K hK ↦ by
    have hi (n : ℤ) : IntervalIntegrable (fun x : ℝ ↦
        fourier n (x : AddCircle (1 - (0 : ℝ)))) volume 0 1 := ((fourier n).continuous.comp
      (AddCircle.continuous_mk' (1 - 0))).continuousOn.intervalIntegrable
    have hq_exp : (fun x : ℝ ↦ (q x : ℂ)) = fun x : ℝ ↦
        fourier (1 : ℤ) (x : AddCircle (1 - (0 : ℝ))) +
          fourier (-1 : ℤ) (x : AddCircle (1 - (0 : ℝ))) := funext fun x ↦ by
      simp only [q, fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one, Int.cast_one,
        mul_one, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
        Complex.cos]
      rw [show (2 : ℂ) * Real.pi * I * x = ↑(2 * Real.pi * x) * I by push_cast; ring,
        show (2 : ℂ) * Real.pi * I * -1 * x = -↑(2 * Real.pi * x) * I by push_cast; ring]
      push_cast; ring
    rw [hillFourierCoeff_def, hq_exp, TauCeti.fourierCoeffOn_add zero_lt_one (hi 1) (hi (-1)) K,
      TauCeti.fourierCoeffOn_fourier zero_lt_one 1 K,
      TauCeti.fourierCoeffOn_fourier zero_lt_one (-1) K]
    simp [show (1 : ℤ) ≠ (K : ℤ) by omega]
  have hmean : ∫ t in (0 : ℝ)..1, q t = 0 := integral_eq_zero_of_hc0 hc0
  have heig_bd (lam : ℕ → ℝ)
      (hlim : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0))
      (hex : ∀ K : ℕ, 1 ≤ K → ∃ Ψ Ψ' : ℝ → ℂ, ODE.IsTwistedHillEigenpair q
        (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' ∧ ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) :
      (fun K : ℕ ↦ hillModeShift (lam K) K 0 - (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
        hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re) =o[atTop]
        (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    obtain ⟨ε, hεnn, hεo, hiter⟩ := isLittleO_reduced_iteration_of_ae_ac
      ⟨q, hper, hac, EventuallyEq.rfl⟩ hc0 hlim
    have hbd : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ 1 :=
      (Metric.tendsto_nhds.1 hlim 1 one_pos).mono fun _ hK ↦ by
        simpa [dist_zero_right, Real.norm_eq_abs] using hK.le
    refine (Asymptotics.IsBigO.of_bound 2 ?_).trans_isLittleO hεo
    filter_upwards [eventually_nonresonant_conds q zero_le_one hbd, eventually_rem_sq_le q,
      hiter] with K ⟨hK2, hΛ, hsmall⟩ hε_le hK
    obtain ⟨Ψ, Ψ', hΨ, hnorm⟩ := hex K (by omega)
    obtain ⟨hu, hv⟩ := hK Ψ Ψ' hΨ hnorm
    have hna := abs_norm_sq_hillProj_sub_one_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
    have hhalf : 1 / 2 ≤ ‖hillProjPos Ψ K‖ ∨ 1 / 2 ≤ ‖hillProjNeg Ψ K‖ := by
      by_contra hlt; push Not at hlt
      nlinarith [(abs_le.mp hna).1, norm_nonneg (hillProjPos Ψ K), norm_nonneg (hillProjNeg Ψ K)]
    simp only [hcK K hK2, zero_mul, star_zero, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at hu hv
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hεnn K)]
    rcases hhalf with h | h <;>
      [have := (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hu;
       have := (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hv] <;> linarith
  refine ⟨hper, hq, hnz, ((heig_bd (hillPairEigUpper q)
    (by simpa [hmean] using tendsto_hillPairEigUpper_sub_atTop hq)
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigUpper hq hK)).sub
    (heig_bd (hillPairEigLower q)
      (by simpa [hmean] using tendsto_hillPairEigLower_sub_atTop hq)
      (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigLower hq hK))).congr_left
    fun K ↦ by rw [← hillPairEigUpper_sub_lower, hillModeShift_zero, hillModeShift_zero]; ring⟩

end Papers.arxiv_1504_06547
end
