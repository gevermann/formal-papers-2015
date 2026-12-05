module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1504_06547.SpectralDefs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1504_06547.IterationAlgebra
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Twisted Eigenfunction Fourier Expansions, Remainder Bounds, and Two-Mode Iteration

Fourier-analytic expansion of twisted Hill eigenfunctions on `[0, 1]`, Parseval and $L^\infty$
remainder bounds, cross-eigenfunction orthogonality, and third-order two-mode perturbation
iteration in Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*
(`arXiv:1504.06547v1`, public domain), proved under standard Lean axioms.

## Main declarations

* Half-mode integration by parts and Fourier expansion:
  `Papers.arxiv_1504_06547.hillModeShift_mul_hillInner_eq`,
  `Papers.arxiv_1504_06547.hillModeShift_neg_mul_hillInner_eq`,
  `Papers.arxiv_1504_06547.summable_norm_hillInner_hillHalfMode`,
  `Papers.arxiv_1504_06547.eigenfun_eq_tsum_hillHalfMode`,
  `Papers.arxiv_1504_06547.hasSum_fourierCoeff_mul_hillInner`,
  `Papers.arxiv_1504_06547.hillInner_mul_potential_eq_tsum`.
* Parseval identities, $L^\infty$/$L^2$ bounds, and cross-orthogonality:
  `Papers.arxiv_1504_06547.hillInner_hillEigenRemainder_pos_eq_zero`,
  `Papers.arxiv_1504_06547.hillInner_hillEigenRemainder_neg_eq_zero`,
  `Papers.arxiv_1504_06547.norm_sq_hillProj_add_tsum`,
  `Papers.arxiv_1504_06547.integral_norm_sq_hillEigenRemainder_eq_tsum`,
  `Papers.arxiv_1504_06547.norm_eigenfun_le_four`,
  `Papers.arxiv_1504_06547.norm_hillInner_mul_potential_le`,
  `Papers.arxiv_1504_06547.norm_hillEigenRemainder_le`,
  `Papers.arxiv_1504_06547.tsum_norm_sq_nonresonant_le`,
  `Papers.arxiv_1504_06547.integral_norm_sq_hillEigenRemainder_le`,
  `Papers.arxiv_1504_06547.abs_norm_sq_hillProj_sub_one_le`,
  `Papers.arxiv_1504_06547.norm_hillInner_mul_potential_le_three_mul_sup`,
  `Papers.arxiv_1504_06547.norm_hillInner_mul_potential_lt_three_mul_sup`,
  `Papers.arxiv_1504_06547.norm_hillProj_cross_le`,
  `Papers.arxiv_1504_06547.norm_oneStep_pos_le`,
  `Papers.arxiv_1504_06547.norm_oneStep_neg_le`.
* Third-order two-mode iteration and spectral specializations:
  `Papers.arxiv_1504_06547.lemmaitera_pos`, `Papers.arxiv_1504_06547.lemmaitera_neg`,
  `Papers.arxiv_1504_06547.norm_hillRemainderR2_le`,
  `Papers.arxiv_1504_06547.norm_hillRemainderR2Prime_le`,
  `Papers.arxiv_1504_06547.eventually_nonresonant_hillModeShift`,
  `Papers.arxiv_1504_06547.eventually_nonresonant_hillModeShift_neg`,
  `Papers.arxiv_1504_06547.eventually_nonresonant_periodic`,
  `Papers.arxiv_1504_06547.eventually_nonresonant_antiperiodic`,
  `Papers.arxiv_1504_06547.eventually_lemmaitera_periodic`,
  `Papers.arxiv_1504_06547.eventually_lemmaitera_antiperiodic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, (2.2),
(2.3), (2.4), (2.5), Lemma 2.1, (2.6), (2.9),
(2.12), (2.13), (2.14), (2.15), (2.29), (2.41)).

## Implementation notes

See `Papers.arxiv_1504_06547.SpectralDefs` for the negative-phase exponent in (2.10).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Twisted Half-Mode Integration by Parts -/

private lemma intervalIntegrable_ofReal {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) : IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

private lemma continuous_hillHalfMode (N : ℤ) : Continuous (ODE.hillHalfMode N) := by
  rw [show ODE.hillHalfMode N = fun x : ℝ ↦ Complex.exp (I * Real.pi * (N : ℂ) * x) from
    funext (ODE.hillHalfMode_def N)]
  fun_prop

private lemma ac_hillHalfMode (N : ℤ) :
    AbsolutelyContinuousOnInterval (ODE.hillHalfMode N) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval; apply ContDiff.contDiffOn (𝕜 := ℝ) (n := 1)
  rw [show ODE.hillHalfMode N = fun x : ℝ ↦ Complex.exp (I * Real.pi * (N : ℂ) * x) from
    funext (ODE.hillHalfMode_def N)]
  have : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

private lemma hasDerivAt_hillHalfMode (N : ℤ) (x : ℝ) :
    HasDerivAt (ODE.hillHalfMode N) ((I * Real.pi * (N : ℂ)) * ODE.hillHalfMode N x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (I * Real.pi * (N : ℂ)) * (t : ℂ))
      (I * Real.pi * (N : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * Real.pi * (N : ℂ))
  convert hd.cexp using 1
  · ext t; rw [ODE.hillHalfMode_def]
  · rw [ODE.hillHalfMode_def]; ring

private lemma twist_mul_hillHalfMode_one (K : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ K * ODE.hillHalfMode (-((K : ℤ) - 2 * k)) 1 = 1 := by
  rw [ODE.hillHalfMode_one, ← zpow_natCast (-1 : ℂ) K,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (K : ℤ) + -((K : ℤ) - 2 * k) = (2 : ℤ) * k by ring, zpow_mul]
  norm_num

private lemma hillInner_add_left {f₁ f₂ : ℝ → ℂ} (hf₁ : IntervalIntegrable f₁ volume 0 1)
    (hf₂ : IntervalIntegrable f₂ volume 0 1) (N : ℤ) :
    hillInner (fun x ↦ f₁ x + f₂ x) (ODE.hillHalfMode N) =
      hillInner f₁ (ODE.hillHalfMode N) + hillInner f₂ (ODE.hillHalfMode N) := by
  have he : ContinuousOn (fun x ↦ star (ODE.hillHalfMode N x)) [[0, 1]] :=
    (continuous_star.comp (continuous_hillHalfMode N)).continuousOn
  simp only [hillInner_apply, add_mul]
  exact intervalIntegral.integral_add (hf₁.mul_continuousOn he) (hf₂.mul_continuousOn he)

private lemma hillInner_const_mul_left (c : ℂ) (f : ℝ → ℂ) (N : ℤ) :
    hillInner (fun x ↦ c * f x) (ODE.hillHalfMode N) = c * hillInner f (ODE.hillHalfMode N) := by
  simp only [hillInner_apply, mul_assoc, intervalIntegral.integral_const_mul]

private lemma hillInner_sub_left {f₁ f₂ : ℝ → ℂ} (hf₁ : IntervalIntegrable f₁ volume 0 1)
    (hf₂ : IntervalIntegrable f₂ volume 0 1) (N : ℤ) :
    hillInner (fun x ↦ f₁ x - f₂ x) (ODE.hillHalfMode N) =
      hillInner f₁ (ODE.hillHalfMode N) - hillInner f₂ (ODE.hillHalfMode N) := by
  have he : ContinuousOn (fun x ↦ star (ODE.hillHalfMode N x)) [[0, 1]] :=
    (continuous_star.comp (continuous_hillHalfMode N)).continuousOn
  simp only [hillInner_apply, sub_mul]
  exact intervalIntegral.integral_sub (hf₁.mul_continuousOn he) (hf₂.mul_continuousOn he)

private lemma continuousOn_hillEigenRemainder {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (K : ℕ) : ContinuousOn (hillEigenRemainder Ψ K) (Icc 0 1) := by
  rw [hillEigenRemainder_def]
  exact (hΨ.sub (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn)).sub
    (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn)

/-- Integration-by-parts identity relating the inner product of a twisted Hill eigenfunction
against `e^{i (K - 2k) \pi x}` to the potential inner product `(q \Psi, e^{i (K - 2k) \pi x})`. -/
theorem hillModeShift_mul_hillInner_eq {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (k : ℤ) :
    (hillModeShift lam K k : ℂ) * hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k)) =
      hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k)) := by
  let N : ℤ := (K : ℤ) - 2 * k
  let ω : ℂ := I * Real.pi * ((-N : ℤ) : ℂ)
  let F : ℝ → ℂ := fun x ↦ (Ψ' x - ω * Ψ x) * ODE.hillHalfMode (-N) x
  have hsol := hΨ.isHillSolOn
  have hF_ac : AbsolutelyContinuousOnInterval F 0 1 :=
    ((hsol.absolutelyContinuousOnInterval_deriv hq).sub
      ((LipschitzWith.const ω).lipschitzOnWith.absolutelyContinuousOnInterval.smul
        (hsol.absolutelyContinuousOnInterval hq))).smul (ac_hillHalfMode (-N))
  have hF_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt F
      (((q t : ℂ) * Ψ t - (hillModeShift lam K k : ℂ) * Ψ t) * ODE.hillHalfMode (-N) t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt hq),
      (ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_deriv hq)] with t ht1 ht2 hmem
    have ht : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hmem)
    convert ((ht2 ht).sub ((ht1 ht).const_mul ω)).mul (hasDerivAt_hillHalfMode (-N) t) using 1
    dsimp only [Pi.sub_apply, ω, N]; rw [hillModeShift_apply]; push_cast
    linear_combination (Ψ t * ODE.hillHalfMode (-((K : ℤ) - 2 * k)) t *
      ((Real.pi : ℂ) ^ 2 * ((K : ℂ) - 2 * k) ^ 2)) * (I_sq : (I : ℂ) ^ 2 = -1)
  have hftc := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_der
  have hF01 : F 1 - F 0 = 0 := by
    dsimp only [F, N]; rw [hΨ.boundary_eq, hΨ.deriv_boundary_eq, ODE.hillHalfMode_eval_zero]
    calc ((-1 : ℂ) ^ K * Ψ' 0 - ω * ((-1 : ℂ) ^ K * Ψ 0)) *
            ODE.hillHalfMode (-((K : ℤ) - 2 * k)) 1 - (Ψ' 0 - ω * Ψ 0) * 1
        = (Ψ' 0 - ω * Ψ 0) * ((-1 : ℂ) ^ K * ODE.hillHalfMode (-((K : ℤ) - 2 * k)) 1 - 1) := by
          ring
      _ = 0 := by rw [twist_mul_hillHalfMode_one K k, sub_self, mul_zero]
  have hΨ_u : ContinuousOn Ψ [[0, 1]] := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hsol.continuousOn
  have hzero : hillInner (fun t ↦ (q t : ℂ) * Ψ t - (hillModeShift lam K k : ℂ) * Ψ t)
      (ODE.hillHalfMode N) = 0 := by
    rw [hillInner_apply]; simpa only [← ODE.hillHalfMode_neg N, hF01] using hftc
  rw [hillInner_sub_left ((intervalIntegrable_ofReal hq).mul_continuousOn hΨ_u)
      (hΨ_u.intervalIntegrable.const_mul _), hillInner_const_mul_left, sub_eq_zero] at hzero
  exact hzero.symm

/-- Negative-phase integration-by-parts corollary against `e^{-i (K + 2m) \pi x}`. -/
theorem hillModeShift_neg_mul_hillInner_eq {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (m : ℤ) :
    (hillModeShift lam K (-m) : ℂ) * hillInner Ψ (ODE.hillHalfMode (-((K : ℤ) + 2 * m))) =
      hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode (-((K : ℤ) + 2 * m))) := by
  have h := hillModeShift_mul_hillInner_eq hq hΨ ((K : ℤ) + m)
  have hs : hillModeShift lam K ((K : ℤ) + m) = hillModeShift lam K (-m) := by
    rw [hillModeShift_apply, hillModeShift_apply]; push_cast; ring
  rwa [show (K : ℤ) - 2 * ((K : ℤ) + m) = -((K : ℤ) + 2 * m) by ring, hs] at h

/-! ### 2. Uniform Fourier Expansion and Potential Convolution -/

private lemma hasSum_intervalIntegral_of_bound {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℂ} {f : ℝ → ℂ} {a : ι → ℝ} {φ : ℝ → ℝ}
    (hF_meas : ∀ i, AEStronglyMeasurable (F i) (volume.restrict (Ioc 0 1)))
    (ha : Summable a) (hφ : IntervalIntegrable φ volume 0 1)
    (hbound : ∀ i, ∀ x ∈ Ioc (0 : ℝ) 1, ‖F i x‖ ≤ a i * φ x)
    (hlim : ∀ x ∈ Ioc (0 : ℝ) 1, HasSum (fun i ↦ F i x) (f x)) :
    HasSum (fun i ↦ ∫ x in (0 : ℝ)..1, F i x) (∫ x in (0 : ℝ)..1, f x) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
  refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun i x ↦ a i * φ x) hF_meas
    (fun i ↦ ae_restrict_of_forall_mem measurableSet_Ioc (hbound i))
    (Filter.Eventually.of_forall fun x ↦ ha.mul_right (φ x)) ?_
    (ae_restrict_of_forall_mem measurableSet_Ioc hlim)
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hφ).const_mul
    (∑' i, a i)).congr (Filter.Eventually.of_forall fun x ↦ (ha.tsum_mul_right (φ x)).symm)

private lemma fourierCoeffOn_modulated_eq {Ψ : ℝ → ℂ} (K : ℕ) (n : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ Ψ x * ODE.hillHalfMode (-(K : ℤ)) x) n =
      hillInner Ψ (ODE.hillHalfMode ((K : ℤ) + 2 * n)) := by
  rw [fourierCoeffOn_eq_integral, hillInner_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← ODE.hillHalfMode_neg ((K : ℤ) + 2 * n) x, ODE.hillHalfMode_def, ODE.hillHalfMode_def,
    mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Absolute summability of the twisted half-mode Fourier coefficients of a Hill eigenfunction. -/
theorem summable_norm_hillInner_hillHalfMode {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') :
    Summable (fun k : ℤ ↦ ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖) := by
  let g : ℝ → ℂ := fun x ↦ Ψ x * ODE.hillHalfMode (-(K : ℤ)) x
  let g' : ℝ → ℂ := fun x ↦ Ψ' x * ODE.hillHalfMode (-(K : ℤ)) x +
    Ψ x * ((I * Real.pi * ((-(K : ℤ) : ℤ) : ℂ)) * ODE.hillHalfMode (-(K : ℤ)) x)
  have hsol := hΨ.isHillSolOn
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    (hsol.absolutelyContinuousOnInterval hq).smul (ac_hillHalfMode (-(K : ℤ)))
  have hg_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt g (g' t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt hq)] with
      t ht hmem
    exact (ht (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hmem))).mul
      (hasDerivAt_hillHalfMode (-(K : ℤ)) t)
  have hg_01 : g 0 = g 1 := by
    have htw := twist_mul_hillHalfMode_one K 0
    simp only [mul_zero, sub_zero] at htw
    dsimp only [g]
    rw [ODE.hillHalfMode_eval_zero, mul_one, hΨ.boundary_eq, mul_comm ((-1 : ℂ) ^ K), mul_assoc,
      htw, mul_one]
  have hg'_cont : ContinuousOn g' (Icc 0 1) :=
    (hsol.continuousOn_deriv.mul (continuous_hillHalfMode _).continuousOn).add
      (hsol.continuousOn.mul (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn))
  have hfreq := (TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn zero_lt_one hg_ac hg_der hg_01
    ((hg'_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)).summable
  have hsq : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖fourierCoeffOn zero_lt_one g n‖ ^ 2) :=
    (hfreq.mul_left ((2 * Real.pi) ^ 2)⁻¹).congr fun n ↦ by
      have : (2 * Real.pi) ≠ 0 := by positivity
      simp only [sub_zero, div_one]; field_simp
  let inv2 : ℤ → ℝ := fun n ↦ if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹
  have hinv : Summable inv2 := by
    have hsub : Summable (inv2 ∘ Subtype.val : {n : ℤ | n ≠ 0} → ℝ) :=
      summable_inv_sq_nonzero_int.congr fun m ↦ by simp [inv2, m.2]
    rwa [← indicator_eq_self.mpr (show Function.support inv2 ⊆ {n : ℤ | n ≠ 0} from
      fun n hn h0 ↦ hn (by simp [inv2, show n = 0 by simpa using h0])),
      ← summable_subtype_iff_indicator]
  have hg_sum : Summable (fun n : ℤ ↦ ‖fourierCoeffOn zero_lt_one g n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hasSum_ite_eq 0 ‖fourierCoeffOn zero_lt_one g 0‖).summable.add (hsq.add hinv))
    rcases eq_or_ne n 0 with rfl | hn
    · simp [inv2]
    · simp only [inv2, hn, ↓reduceIte, zero_add]
      have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      have h1 : (|(n : ℝ)| * ‖fourierCoeffOn zero_lt_one g n‖) * |(n : ℝ)|⁻¹ =
          ‖fourierCoeffOn zero_lt_one g n‖ := by field_simp
      have h2 : (|(n : ℝ)| * ‖fourierCoeffOn zero_lt_one g n‖) ^ 2 =
          (n : ℝ) ^ 2 * ‖fourierCoeffOn zero_lt_one g n‖ ^ 2 := by rw [mul_pow, sq_abs]
      have h3 : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      nlinarith [sq_nonneg (|(n : ℝ)| * ‖fourierCoeffOn zero_lt_one g n‖ - |(n : ℝ)|⁻¹),
        norm_nonneg (fourierCoeffOn zero_lt_one g n)]
  rw [← (Equiv.neg ℤ).summable_iff]
  refine hg_sum.congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, g, fourierCoeffOn_modulated_eq K n,
    show (K : ℤ) + 2 * n = (K : ℤ) - 2 * -n by ring]

/-- Uniform pointwise half-mode Fourier series expansion of a twisted Hill eigenfunction on
`[0, 1]`. -/
theorem eigenfun_eq_tsum_hillHalfMode {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ')
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Ψ x = ∑' k : ℤ, hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k)) *
        ODE.hillHalfMode ((K : ℤ) - 2 * k) x := by
  let g : ℝ → ℂ := fun t ↦ Ψ t * ODE.hillHalfMode (-(K : ℤ)) t
  let c : ℤ → ℂ := fun n ↦ fourierCoeffOn zero_lt_one g n
  have hc_sum : Summable (fun n : ℤ ↦ ‖c n‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr (summable_norm_hillInner_hillHalfMode hq hΨ)).congr fun n ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, c, g, fourierCoeffOn_modulated_eq K n,
        show (K : ℤ) - 2 * -n = (K : ℤ) + 2 * n by ring]
  have hnorm_f (k : ℤ) (t : ℝ) : ‖fourier k (t : AddCircle (1 - (0 : ℝ)))‖ = 1 := by
    rw [fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * I * k * t).re = 0 by norm_cast; simp, Real.exp_zero]
  let S : ℝ → ℂ := fun t ↦ ∑' n : ℤ, c n * fourier n (t : AddCircle (1 - (0 : ℝ)))
  have hterm_cont (n : ℤ) :
      Continuous (fun t : ℝ ↦ c n * fourier n (t : AddCircle (1 - (0 : ℝ)))) :=
    continuous_const.mul ((fourier n).continuous.comp (AddCircle.continuous_mk' (1 - 0)))
  have hterm_bd (n : ℤ) (t : ℝ) : ‖c n * fourier n (t : AddCircle (1 - (0 : ℝ)))‖ ≤ ‖c n‖ := by
    rw [norm_mul, hnorm_f, mul_one]
  have hS_cont : Continuous S := continuous_tsum hterm_cont hc_sum hterm_bd
  have hS_coeff (m : ℤ) : fourierCoeffOn zero_lt_one S m = c m := by
    rw [fourierCoeffOn_eq_integral]; simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    let Fm : ℤ → ℝ → ℂ := fun n t ↦
      fourier (-m) (t : AddCircle (1 - (0 : ℝ))) * (c n * fourier n (t : AddCircle (1 - (0 : ℝ))))
    have hint := hasSum_intervalIntegral_of_bound (F := Fm) (a := fun n ↦ ‖c n‖) (φ := fun _ ↦ 1)
      (fun n ↦ (((fourier (-m)).continuous.comp (AddCircle.continuous_mk' (1 - 0))).mul
        (hterm_cont n)).aestronglyMeasurable) hc_sum intervalIntegrable_const
      (fun n t _ ↦ by
        dsimp only [Fm]; rw [norm_mul, hnorm_f, one_mul, mul_one]; exact hterm_bd n t)
      (fun t _ ↦ ((Summable.of_norm_bounded hc_sum fun n ↦ hterm_bd n t).hasSum).mul_left _)
    rw [← hint.tsum_eq]
    have hsingle (n : ℤ) : (∫ t in (0 : ℝ)..1, Fm n t) = (Pi.single m (c m) : ℤ → ℂ) n := by
      have h1 : (∫ t in (0 : ℝ)..1, Fm n t) = c n * fourierCoeffOn zero_lt_one
          (fun t : ℝ ↦ fourier n (t : AddCircle (1 - (0 : ℝ)))) m := by
        rw [fourierCoeffOn_eq_integral]; simp only [sub_zero, div_one, one_smul, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Fm]; ring
      rw [h1, TauCeti.fourierCoeffOn_fourier zero_lt_one n m]
      rcases eq_or_ne n m with rfl | hnm <;> simp [*]
    rw [tsum_congr hsingle, tsum_pi_single]
  have hg_cont : ContinuousOn g [[0, 1]] := uIcc_of_le (zero_le_one (α := ℝ)) ▸
    hΨ.isHillSolOn.continuousOn.mul (continuous_hillHalfMode _).continuousOn
  have hgS := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hg_cont hS_cont.continuousOn
    (fun m ↦ (hS_coeff m).symm) hx
  rw [show Ψ x = g x * ODE.hillHalfMode (K : ℤ) x from by
      dsimp only [g]; rw [mul_assoc, ← ODE.hillHalfMode_add, neg_add_cancel,
        ODE.hillHalfMode_zero, mul_one],
    hgS, ← (Summable.of_norm_bounded hc_sum fun n ↦ hterm_bd n x).tsum_mul_right,
    ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, c, g, fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one]
  rw [fourierCoeffOn_modulated_eq K (-k), mul_assoc, ODE.hillHalfMode_def, ODE.hillHalfMode_def,
    ← Complex.exp_add]
  congr 1
  · congr 2; ring
  · congr 1; push_cast; ring

/-- Convolution expansion of the potential inner product `(q \Psi, e^{i (K - 2s) \pi x})` at any
integer shift `s`. -/
theorem hasSum_fourierCoeff_mul_hillInner {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (s : ℤ) :
    HasSum (fun m₁ : ℤ ↦ hillFourierCoeff q m₁ *
        hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * (s + m₁))))
      (hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * s))) := by
  have ha : Summable (fun m₁ : ℤ ↦ ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * (s + m₁)))‖) :=
    (Equiv.addLeft s).summable_iff.mpr (summable_norm_hillInner_hillHalfMode hq hΨ)
  let F : ℤ → ℝ → ℂ := fun m₁ x ↦
    hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * (s + m₁))) *
      ((q x : ℂ) * ODE.hillHalfMode ((K : ℤ) - 2 * (s + m₁)) x *
        star (ODE.hillHalfMode ((K : ℤ) - 2 * s) x))
  have hq_meas : AEStronglyMeasurable (fun x : ℝ ↦ (q x : ℂ)) (volume.restrict (Ioc 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_ofReal hq)).aestronglyMeasurable
  have hint := hasSum_intervalIntegral_of_bound (F := F)
    (f := fun x ↦ (q x : ℂ) * Ψ x * star (ODE.hillHalfMode ((K : ℤ) - 2 * s) x))
    (fun m₁ ↦ aestronglyMeasurable_const.mul ((hq_meas.mul
      (continuous_hillHalfMode _).aestronglyMeasurable).mul
      (continuous_star.comp (continuous_hillHalfMode _)).aestronglyMeasurable))
    ha hq.abs
    (fun m₁ x _ ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ODE.norm_hillHalfMode, norm_star, ODE.norm_hillHalfMode, mul_one, mul_one])
    (fun x hx ↦ by
      have h1 : HasSum (fun k : ℤ ↦ hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k)) *
          ODE.hillHalfMode ((K : ℤ) - 2 * k) x) (Ψ x) := by
        rw [eigenfun_eq_tsum_hillHalfMode hq hΨ (Ioc_subset_Icc_self hx)]
        exact (Summable.of_norm_bounded (summable_norm_hillInner_hillHalfMode hq hΨ) fun k ↦ by
          rw [norm_mul, ODE.norm_hillHalfMode, mul_one]).hasSum
      exact ((((Equiv.addLeft s).hasSum_iff.mpr h1).mul_left (q x : ℂ)).mul_right _).congr_fun
        fun m₁ ↦ by simp only [F, Function.comp_apply, Equiv.coe_addLeft]; ring)
  rw [← hillInner_apply] at hint
  refine hint.congr_fun fun m₁ ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, mul_comm (hillFourierCoeff q m₁)]
  congr 1; rw [hillFourierCoeff_eq_hillInner, hillInner_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← ODE.hillHalfMode_neg ((K : ℤ) - 2 * s) x, ← ODE.hillHalfMode_neg (2 * m₁) x, mul_assoc,
    ← ODE.hillHalfMode_add, show (K : ℤ) - 2 * (s + m₁) + -((K : ℤ) - 2 * s) = -(2 * m₁) by ring]

/-- Infinite-series representation of `(q \Psi, e^{i (K - 2s) \pi x})`. -/
theorem hillInner_mul_potential_eq_tsum {q : ℝ → ℝ} {lam : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (s : ℤ) :
    hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * s)) =
      ∑' m₁ : ℤ, hillFourierCoeff q m₁ *
        hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * (s + m₁))) :=
  (hasSum_fourierCoeff_mul_hillInner hq hΨ s).tsum_eq.symm

/-! ### 3. Parseval, $L^\infty$ Bound, Remainder Estimates, and Cross-Orthogonality -/

private lemma tsum_split_two {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a b : ℤ} (hab : a ≠ b) {f : ℤ → E} (hf : Summable f) :
    Summable (fun m : {m : ℤ // m ≠ a ∧ m ≠ b} ↦ f m.1) ∧
      ∑' m : ℤ, f m = f a + f b + ∑' m : {m : ℤ // m ≠ a ∧ m ≠ b}, f m.1 := by
  let e : (Unit ⊕ Unit) ⊕ {m : ℤ // m ≠ a ∧ m ≠ b} ≃ ℤ :=
    { toFun := Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) Subtype.val
      invFun m := if ha : m = a then .inl (.inl ()) else if hb : m = b then .inl (.inr ())
        else .inr ⟨m, ha, hb⟩
      left_inv := by rintro ((⟨⟩ | ⟨⟩) | ⟨m, h1, h2⟩) <;> simp [hab.symm, *]
      right_inv m := by dsimp; split_ifs <;> simp [*] }
  have hsub := (e.summable_iff.mpr hf).comp_injective Sum.inr_injective
  have hfin : HasSum ((f ∘ e) ∘ Sum.inl) (f a + f b) := by
    simpa [Fintype.sum_sum_type, e] using hasSum_fintype ((f ∘ e) ∘ Sum.inl)
  exact ⟨hsub, ((e.hasSum_iff (f := f)).mp (HasSum.sum (f := f ∘ e) hfin hsub.hasSum)).tsum_eq⟩

private lemma hillInner_hillHalfMode_of_even_diff {M N k : ℤ} (hMN : M - N = 2 * k) :
    hillInner (ODE.hillHalfMode M) (ODE.hillHalfMode N) = if k = 0 then 1 else 0 := by
  have heq : hillInner (ODE.hillHalfMode M) (ODE.hillHalfMode N) =
      fourierCoeffOn zero_lt_one (fun x : ℝ ↦ fourier k (x : AddCircle (1 - (0 : ℝ)))) 0 := by
    rw [hillInner_apply, fourierCoeffOn_eq_integral]
    simp only [sub_zero, Complex.ofReal_one, Int.cast_zero, neg_zero, mul_zero, zero_mul,
      Complex.exp_zero, div_one, one_smul, smul_eq_mul, one_mul, fourier_coe_apply]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← ODE.hillHalfMode_neg, ← ODE.hillHalfMode_sub, hMN, ODE.hillHalfMode_def]
    congr 1; push_cast; ring
  rw [heq, TauCeti.fourierCoeffOn_fourier zero_lt_one k 0]
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*, ne_comm]

private lemma hillInner_hillEigenRemainder_eq {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (K : ℕ) (N : ℤ) :
    hillInner (hillEigenRemainder Ψ K) (ODE.hillHalfMode N) =
      hillInner Ψ (ODE.hillHalfMode N) -
        hillProjPos Ψ K * hillInner (ODE.hillHalfMode (K : ℤ)) (ODE.hillHalfMode N) -
        hillProjNeg Ψ K * hillInner (ODE.hillHalfMode (-(K : ℤ))) (ODE.hillHalfMode N) := by
  have hΨi : IntervalIntegrable Ψ volume 0 1 :=
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hΨ).intervalIntegrable
  have hi (a : ℂ) (M : ℤ) : IntervalIntegrable (fun x ↦ a * ODE.hillHalfMode M x) volume 0 1 :=
    ((continuous_hillHalfMode M).continuousOn.intervalIntegrable).const_mul a
  rw [hillEigenRemainder_def, hillInner_sub_left (hΨi.sub (hi _ _)) (hi _ _),
    hillInner_sub_left hΨi (hi _ _), hillInner_const_mul_left, hillInner_const_mul_left]

/-- Orthogonality of `hillEigenRemainder` to the positive resonant half-mode `e^{i K \pi x}`. -/
theorem hillInner_hillEigenRemainder_pos_eq_zero {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    hillInner (hillEigenRemainder Ψ K) (ODE.hillHalfMode (K : ℤ)) = 0 := by
  rw [hillInner_hillEigenRemainder_eq hΨ K (K : ℤ),
    hillInner_hillHalfMode_of_even_diff (k := 0) (by ring),
    hillInner_hillHalfMode_of_even_diff (k := -(K : ℤ)) (by ring),
    ite_eq_left rfl, ite_eq_right (by omega), hillProjPos_apply]
  ring

/-- Orthogonality of `hillEigenRemainder` to the negative resonant half-mode `e^{-i K \pi x}`. -/
theorem hillInner_hillEigenRemainder_neg_eq_zero {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    hillInner (hillEigenRemainder Ψ K) (ODE.hillHalfMode (-(K : ℤ))) = 0 := by
  rw [hillInner_hillEigenRemainder_eq hΨ K (-(K : ℤ)),
    hillInner_hillHalfMode_of_even_diff (k := (K : ℤ)) (by ring),
    hillInner_hillHalfMode_of_even_diff (k := 0) (by ring),
    ite_eq_right (by omega), ite_eq_left rfl, hillProjNeg_apply]
  ring

private lemma parseval_hillHalfMode_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} ↦
      ‖hillInner f (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2) ∧
    ‖hillProjPos f K‖ ^ 2 + ‖hillProjNeg f K‖ ^ 2 +
      (∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        ‖hillInner f (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  let g : ℝ → ℂ := fun x ↦ f x * ODE.hillHalfMode (-(K : ℤ)) x
  have hpar := hasSum_sq_fourierCoeffOn zero_lt_one
    (((hf.mul (continuous_hillHalfMode (-(K : ℤ))).continuousOn)
      |>.memLp_top_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  have hnorm_g : ((1 - (0 : ℝ))⁻¹ • ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
    simp only [sub_zero, inv_one, one_smul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [g]; rw [norm_mul, ODE.norm_hillHalfMode, mul_one]
  rw [show (1 - (0 : ℝ))⁻¹ • ∫ x in (0 : ℝ)..1, ‖(f * ODE.hillHalfMode (-(K : ℤ))) x‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 from hnorm_g] at hpar
  have hfull : HasSum
      (fun k : ℤ ↦ ‖hillInner f (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖ ^ 2)
      (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) :=
    ((Equiv.neg ℤ).hasSum_iff.mpr hpar).congr_fun fun k ↦ by
      change _ = ‖fourierCoeffOn zero_lt_one g (-k)‖ ^ 2
      rw [fourierCoeffOn_modulated_eq K (-k), show (K : ℤ) + 2 * -k = (K : ℤ) - 2 * k by ring]
  obtain ⟨hsub, hsplit⟩ := tsum_split_two (by omega : (0 : ℤ) ≠ (K : ℤ)) hfull.summable
  refine ⟨hsub, ?_⟩
  rw [← hfull.tsum_eq, hsplit, mul_zero, sub_zero,
    show (K : ℤ) - 2 * (K : ℤ) = -(K : ℤ) by ring, ← hillProjPos_apply, ← hillProjNeg_apply]

/-- Parseval identity decomposing the unit $L^2([0, 1])$ norm of `\Psi` into its two resonant
projections and the non-resonant Fourier series. -/
theorem norm_sq_hillProj_add_tsum {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) (hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) :
    ‖hillProjPos Ψ K‖ ^ 2 + ‖hillProjNeg Ψ K‖ ^ 2 +
      (∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2) = 1 := by
  rw [(parseval_hillHalfMode_of_continuousOn hΨ hK).2, hnorm]

/-- Exact $L^2([0, 1])$ norm-square expansion of `hillEigenRemainder` over non-resonant modes. -/
theorem integral_norm_sq_hillEigenRemainder_eq_tsum {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) :
    (∫ x in (0 : ℝ)..1, ‖hillEigenRemainder Ψ K x‖ ^ 2) =
      ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 := by
  have hpar := (parseval_hillHalfMode_of_continuousOn (continuousOn_hillEigenRemainder hΨ K) hK).2
  rw [hillProjPos_apply, hillInner_hillEigenRemainder_pos_eq_zero hΨ hK,
    hillProjNeg_apply, hillInner_hillEigenRemainder_neg_eq_zero hΨ hK,
    norm_zero, zero_pow (by norm_num), zero_add, zero_add] at hpar
  rw [← hpar]
  refine tsum_congr fun k ↦ by
    congr 2
    rw [hillInner_hillEigenRemainder_eq hΨ K ((K : ℤ) - 2 * k.1),
      hillInner_hillHalfMode_of_even_diff (k := k.1) (by ring),
      hillInner_hillHalfMode_of_even_diff (k := k.1 - (K : ℤ)) (by ring),
      ite_eq_right k.2.1, ite_eq_right (sub_ne_zero.mpr k.2.2)]
    ring

private lemma norm_hillProj_le_one {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 1 ≤ K) (hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) :
    ‖hillProjPos Ψ K‖ ≤ 1 ∧ ‖hillProjNeg Ψ K‖ ≤ 1 := by
  have hpar := norm_sq_hillProj_add_tsum hΨ hK hnorm
  have hts : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  constructor <;> nlinarith [norm_nonneg (hillProjPos Ψ K), norm_nonneg (hillProjNeg Ψ K),
    sq_nonneg ‖hillProjPos Ψ K‖, sq_nonneg ‖hillProjNeg Ψ K‖]

private lemma norm_hillInner_mul_le_of_sup {q : ℝ → ℝ} {f : ℝ → ℂ} {M : ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hf : ContinuousOn f (Icc 0 1))
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M) (N : ℤ) :
    ‖hillInner (fun x ↦ (q x : ℂ) * f x) (ODE.hillHalfMode N)‖ ≤
      (∫ x in (0 : ℝ)..1, |q x|) * M := by
  rw [hillInner_apply]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  rw [show (∫ x in (0 : ℝ)..1, ‖(q x : ℂ) * f x * star (ODE.hillHalfMode N x)‖) =
      ∫ x in (0 : ℝ)..1, |q x| * ‖f x‖ from intervalIntegral.integral_congr fun x _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
          ODE.norm_hillHalfMode, mul_one],
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on zero_le_one
    (hq.abs.mul_continuousOn (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hf.norm))
    (hq.abs.mul_const M) fun x hx ↦ mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

private lemma norm_hillInner_nonresonant_le_of_sup {q : ℝ → ℝ} {lam d M : ℝ} {K : ℕ}
    {Ψ Ψ' : ℝ → ℂ} (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖Ψ x‖ ≤ M) (k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)}) :
    ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ≤
      ((∫ t in (0 : ℝ)..1, |q t|) * M / d) * (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹ := by
  have hM0 : 0 ≤ M := (norm_nonneg (Ψ 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hq0 : 0 ≤ ∫ t in (0 : ℝ)..1, |q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hpos : 0 < d * |(k.1 : ℝ) * ((K : ℝ) - k.1)| := by
    have : (k.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.2.1
    have : (K : ℝ) - k.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast k.2.2.symm)
    positivity
  have hΛk := hΛ k.1 k.2.1 k.2.2
  have hid := congrArg norm (hillModeShift_mul_hillInner_eq hq hΨ k.1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hid
  have heq : ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ =
      ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ *
        (|hillModeShift lam K k.1|)⁻¹ := by
    rw [← hid, mul_comm |hillModeShift lam K k.1|, mul_assoc,
      mul_inv_cancel₀ (hpos.trans_le hΛk).ne', mul_one]
  rw [heq]
  calc ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ *
        (|hillModeShift lam K k.1|)⁻¹
      ≤ ((∫ t in (0 : ℝ)..1, |q t|) * M) * (d⁻¹ * (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹) :=
        mul_le_mul (norm_hillInner_mul_le_of_sup hq hΨ.isHillSolOn.continuousOn hM _)
          ((inv_anti₀ hpos hΛk).trans_eq (mul_inv d _))
          (inv_nonneg.mpr (abs_nonneg _)) (mul_nonneg hq0 hM0)
    _ = ((∫ t in (0 : ℝ)..1, |q t|) * M / d) * (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹ := by ring

private lemma norm_hillEigenRemainder_le_of_sup {q : ℝ → ℝ} {lam d M : ℝ} {K : ℕ}
    {Ψ Ψ' : ℝ → ℂ} (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (hK : 2 ≤ K) (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖Ψ x‖ ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖hillEigenRemainder Ψ K x‖ ≤
      ((∫ t in (0 : ℝ)..1, |q t|) * M / d) * (8 * (Real.log K + 1) / K) := by
  have hM0 : 0 ≤ M := (norm_nonneg (Ψ 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hq0 : 0 ≤ ∫ t in (0 : ℝ)..1, |q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hsum : Summable (fun k : ℤ ↦ hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k)) *
      ODE.hillHalfMode ((K : ℤ) - 2 * k) x) :=
    Summable.of_norm_bounded (summable_norm_hillInner_hillHalfMode hq hΨ) fun k ↦ by
      rw [norm_mul, ODE.norm_hillHalfMode, mul_one]
  obtain ⟨_, hsplit⟩ := tsum_split_two (by omega : (0 : ℤ) ≠ (K : ℤ)) hsum
  have hrem_eq : hillEigenRemainder Ψ K x =
      ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1)) *
          ODE.hillHalfMode ((K : ℤ) - 2 * k.1) x := by
    rw [hillEigenRemainder_apply, eigenfun_eq_tsum_hillHalfMode hq hΨ hx, hsplit, mul_zero,
      sub_zero, show (K : ℤ) - 2 * (K : ℤ) = -(K : ℤ) by ring, ← hillProjPos_apply,
      ← hillProjNeg_apply]
    abel
  let C : ℝ := (∫ t in (0 : ℝ)..1, |q t|) * M / d
  have hmaj := (summable_inv_abs_mul_sub K hK).mul_left C
  have hdom : ∀ k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1)) *
        ODE.hillHalfMode ((K : ℤ) - 2 * k.1) x‖ ≤ C * (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹ := by
    intro k
    rw [norm_mul, ODE.norm_hillHalfMode, mul_one]
    exact norm_hillInner_nonresonant_le_of_sup hq hΨ hd hΛ hM k
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmaj
  rw [hrem_eq]
  calc ‖∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1)) *
            ODE.hillHalfMode ((K : ℤ) - 2 * k.1) x‖
      ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1)) *
            ODE.hillHalfMode ((K : ℤ) - 2 * k.1) x‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)}, C * (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹ :=
        hns.tsum_le_tsum hdom hmaj
    _ = C * ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)}, (|(k.1 : ℝ) * ((K : ℝ) - k.1)|)⁻¹ :=
        (summable_inv_abs_mul_sub K hK).tsum_mul_left C
    _ ≤ C * (8 * (Real.log K + 1) / K) :=
        mul_le_mul_of_nonneg_left (tsum_inv_abs_mul_sub_le K hK)
          (div_nonneg (mul_nonneg hq0 hM0) hd.le)

private lemma hillInner_mul_potential_decomp {q : ℝ → ℝ} {Ψ : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1) (hΨ : ContinuousOn Ψ (Icc 0 1)) (K : ℕ) (k : ℤ) :
    hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k)) =
      hillProjPos Ψ K * hillFourierCoeff q (-k) +
        hillProjNeg Ψ K * hillFourierCoeff q ((K : ℤ) - k) +
        hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x)
          (ODE.hillHalfMode ((K : ℤ) - 2 * k)) := by
  let N : ℤ := (K : ℤ) - 2 * k
  have hqC := intervalIntegrable_ofReal hq
  have hi (a : ℂ) (M : ℤ) : IntervalIntegrable (fun x ↦ a * ((q x : ℂ) * ODE.hillHalfMode M x))
      volume 0 1 := (hqC.mul_continuousOn (continuous_hillHalfMode M).continuousOn).const_mul a
  have hiR : IntervalIntegrable (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x) volume 0 1 :=
    hqC.mul_continuousOn
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ continuousOn_hillEigenRemainder hΨ K)
  have hfn : (fun x ↦ (q x : ℂ) * Ψ x) = fun x ↦
      (hillProjPos Ψ K * ((q x : ℂ) * ODE.hillHalfMode (K : ℤ) x) +
        hillProjNeg Ψ K * ((q x : ℂ) * ODE.hillHalfMode (-(K : ℤ)) x)) +
        (q x : ℂ) * hillEigenRemainder Ψ K x := by
    ext x; rw [hillEigenRemainder_apply]; ring
  rw [hfn, hillInner_add_left ((hi _ _).add (hi _ _)) hiR, hillInner_add_left (hi _ _) (hi _ _),
    hillInner_const_mul_left, hillInner_const_mul_left]
  have hmode (M m : ℤ) (h : M - N = -(2 * m)) :
      hillInner (fun x ↦ (q x : ℂ) * ODE.hillHalfMode M x) (ODE.hillHalfMode N) =
        hillFourierCoeff q m := by
    rw [hillFourierCoeff_eq_hillInner, hillInner_apply, hillInner_apply]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← ODE.hillHalfMode_neg N x, ← ODE.hillHalfMode_neg (2 * m) x, mul_assoc,
      ← ODE.hillHalfMode_add, show M + -N = -(2 * m) by omega]
  rw [hmode (K : ℤ) (-k) (by dsimp [N]; ring),
    hmode (-(K : ℤ)) ((K : ℤ) - k) (by dsimp [N]; ring)]

section NonresonantNormalized

variable {q : ℝ → ℝ} {lam d : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
  (hq : IntervalIntegrable q volume 0 1)
  (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ')
  (hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) (hK : 2 ≤ K) (hd : 0 < d)
  (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
  (hsmall : (∫ x in (0 : ℝ)..1, |q x|) * (8 * (Real.log K + 1) / (d * K)) ≤ 1 / 2)

include hq hΨ hnorm hK hd hΛ hsmall

/-- Uniform $L^\infty([0, 1])$ bound `‖\Psi(x)‖ \le 4` for a normalized twisted Hill eigenfunction
at non-resonant high frequencies. -/
theorem norm_eigenfun_le_four : ∀ x ∈ Icc (0 : ℝ) 1, ‖Ψ x‖ ≤ 4 := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one (α := ℝ)))
    hΨ.isHillSolOn.continuousOn.norm
  rw [isMaxOn_iff] at hmax
  obtain ⟨hu, hv⟩ := norm_hillProj_le_one hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
  have hrem := (norm_hillEigenRemainder_le_of_sup hq hΨ hK hd hΛ hmax hx₀).trans_eq (by ring :
    ((∫ t in (0 : ℝ)..1, |q t|) * ‖Ψ x₀‖ / d) * (8 * (Real.log K + 1) / K) =
      ‖Ψ x₀‖ * ((∫ t in (0 : ℝ)..1, |q t|) * (8 * (Real.log K + 1) / (d * K))))
  have htri : ‖Ψ x₀‖ ≤ ‖hillProjPos Ψ K‖ + ‖hillProjNeg Ψ K‖ + ‖hillEigenRemainder Ψ K x₀‖ := by
    rw [show Ψ x₀ = hillProjPos Ψ K * ODE.hillHalfMode (K : ℤ) x₀ +
        hillProjNeg Ψ K * ODE.hillHalfMode (-(K : ℤ)) x₀ + hillEigenRemainder Ψ K x₀ by
      rw [hillEigenRemainder_apply]; ring]
    exact norm_add₃_le.trans_eq (by
      rw [norm_mul, norm_mul, ODE.norm_hillHalfMode, ODE.norm_hillHalfMode, mul_one, mul_one])
  have hhalf := mul_le_mul_of_nonneg_left hsmall (norm_nonneg (Ψ x₀))
  exact fun x hx ↦ (hmax x hx).trans (by linarith)

/-- Uniform $L^1$-potential bound on `(q \Psi, e^{i (K - 2k) \pi x})`. -/
theorem norm_hillInner_mul_potential_le (k : ℤ) :
    ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖ ≤
      4 * ∫ x in (0 : ℝ)..1, |q x| :=
  (norm_hillInner_mul_le_of_sup hq hΨ.isHillSolOn.continuousOn
    (norm_eigenfun_le_four hq hΨ hnorm hK hd hΛ hsmall) ((K : ℤ) - 2 * k)).trans_eq (by ring)

/-- Uniform $L^\infty([0, 1])$ bound on the non-resonant eigenfunction remainder `h_K`. -/
theorem norm_hillEigenRemainder_le :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖hillEigenRemainder Ψ K x‖ ≤
      (32 * (∫ t in (0 : ℝ)..1, |q t|) / d) * (Real.log K + 1) / K := fun x hx ↦
  (norm_hillEigenRemainder_le_of_sup hq hΨ hK hd hΛ
    (norm_eigenfun_le_four hq hΨ hnorm hK hd hΛ hsmall) hx).trans_eq (by ring)

/-- Mean-square bound `O(K^{-2})` on the non-resonant Fourier coefficients of `\Psi`. -/
theorem tsum_norm_sq_nonresonant_le :
    (∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2) ≤
      (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d ^ 2) / (K : ℝ) ^ 2 := by
  have hsup := norm_eigenfun_le_four hq hΨ hnorm hK hd hΛ hsmall
  let C : ℝ := (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d ^ 2
  have hmaj := (summable_inv_sq_mul_sub_sq K hK).mul_left C
  have hdom : ∀ k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 ≤
        C * ((k.1 : ℝ) ^ 2 * ((K : ℝ) - k.1) ^ 2)⁻¹ := fun k ↦
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_hillInner_nonresonant_le_of_sup hq hΨ hd hΛ hsup k) 2).trans_eq (by
        dsimp only [C]; rw [mul_pow, inv_pow, sq_abs, mul_pow]; ring)
  have hs := (parseval_hillHalfMode_of_continuousOn hΨ.isHillSolOn.continuousOn
    (by omega : 1 ≤ K)).1
  exact (hs.tsum_le_tsum hdom hmaj).trans (by
    rw [(summable_inv_sq_mul_sub_sq K hK).tsum_mul_left C]
    exact (mul_le_mul_of_nonneg_left (tsum_inv_sq_mul_sub_sq_le K hK) (by positivity)).trans_eq
      (by dsimp only [C]; ring))

/-- $L^2([0, 1])$ norm-square bound `O(K^{-2})` on `hillEigenRemainder`. -/
theorem integral_norm_sq_hillEigenRemainder_le :
    (∫ x in (0 : ℝ)..1, ‖hillEigenRemainder Ψ K x‖ ^ 2) ≤
      (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d ^ 2) / (K : ℝ) ^ 2 := by
  rw [integral_norm_sq_hillEigenRemainder_eq_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K)]
  exact tsum_norm_sq_nonresonant_le hq hΨ hnorm hK hd hΛ hsmall

/-- Asymptotic two-mode normalization `|‖u‖^2 + ‖v‖^2 - 1| = O(K^{-2})`. -/
theorem abs_norm_sq_hillProj_sub_one_le :
    |‖hillProjPos Ψ K‖ ^ 2 + ‖hillProjNeg Ψ K‖ ^ 2 - 1| ≤
      (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d ^ 2) / (K : ℝ) ^ 2 := by
  have hpar := norm_sq_hillProj_add_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
  have hts0 : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  rw [show ‖hillProjPos Ψ K‖ ^ 2 + ‖hillProjNeg Ψ K‖ ^ 2 - 1 =
      -(∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2) by linarith,
    abs_neg, abs_of_nonneg hts0]
  exact tsum_norm_sq_nonresonant_le hq hΨ hnorm hK hd hΛ hsmall

private lemma norm_hillInner_mul_potential_le_two_mul_sup_add (k : ℤ) :
    ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖ ≤
      2 * (⨆ n : ℤ, ‖hillFourierCoeff q n‖) + (∫ t in (0 : ℝ)..1, |q t|) *
        ((32 * (∫ t in (0 : ℝ)..1, |q t|) / d) * (Real.log K + 1) / K) := by
  let M : ℝ := ⨆ n : ℤ, ‖hillFourierCoeff q n‖
  have hbdd : BddAbove (Set.range fun n : ℤ ↦ ‖hillFourierCoeff q n‖) :=
    ⟨∫ x in (0 : ℝ)..1, |q x|, by rintro _ ⟨n, rfl⟩; exact norm_hillFourierCoeff_le q n⟩
  obtain ⟨hu, hv⟩ := norm_hillProj_le_one hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
  have hrem := norm_hillInner_mul_le_of_sup hq
    (continuousOn_hillEigenRemainder hΨ.isHillSolOn.continuousOn K)
    (norm_hillEigenRemainder_le hq hΨ hnorm hK hd hΛ hsmall) ((K : ℤ) - 2 * k)
  have hc1 : ‖hillProjPos Ψ K * hillFourierCoeff q (-k)‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul hu (le_ciSup hbdd (-k)) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hc2 : ‖hillProjNeg Ψ K * hillFourierCoeff q ((K : ℤ) - k)‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul hv (le_ciSup hbdd ((K : ℤ) - k)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul M)
  rw [hillInner_mul_potential_decomp hq hΨ.isHillSolOn.continuousOn K k]
  exact norm_add₃_le.trans (by linarith)

/-- Refined `3 \sup_n ‖c_n‖` bound on `(q \Psi, e^{i (K - 2k) \pi x})` (weak inequality). -/
theorem norm_hillInner_mul_potential_le_three_mul_sup
    (hm3 : (∫ t in (0 : ℝ)..1, |q t|) *
      ((32 * (∫ t in (0 : ℝ)..1, |q t|) / d) * (Real.log K + 1) / K) ≤
        ⨆ n : ℤ, ‖hillFourierCoeff q n‖) (k : ℤ) :
    ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖ ≤
      3 * ⨆ n : ℤ, ‖hillFourierCoeff q n‖ := by
  linarith [norm_hillInner_mul_potential_le_two_mul_sup_add hq hΨ hnorm hK hd hΛ hsmall k]

/-- Strict `3 \sup_n ‖c_n‖` bound on `(q \Psi, e^{i (K - 2k) \pi x})`. -/
theorem norm_hillInner_mul_potential_lt_three_mul_sup
    (hm3 : (∫ t in (0 : ℝ)..1, |q t|) *
      ((32 * (∫ t in (0 : ℝ)..1, |q t|) / d) * (Real.log K + 1) / K) <
        ⨆ n : ℤ, ‖hillFourierCoeff q n‖) (k : ℤ) :
    ‖hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k))‖ <
      3 * ⨆ n : ℤ, ‖hillFourierCoeff q n‖ := by
  linarith [norm_hillInner_mul_potential_le_two_mul_sup_add hq hΨ hnorm hK hd hΛ hsmall k]

/-- First-step positive-mode projection bound `O(\log K / K)`. -/
theorem norm_oneStep_pos_le :
    ‖((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0) * hillProjPos Ψ K -
        hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤
      (32 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d) * (Real.log K + 1) / K := by
  have hm1 := hillModeShift_mul_hillInner_eq hq hΨ 0
  have hdec := hillInner_mul_potential_decomp hq hΨ.isHillSolOn.continuousOn K 0
  simp only [mul_zero, sub_zero, neg_zero] at hm1 hdec
  rw [← hillProjPos_apply] at hm1
  rw [show ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0) * hillProjPos Ψ K -
      hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K =
      hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x) (ODE.hillHalfMode (K : ℤ)) by
    linear_combination hm1.trans hdec]
  exact (norm_hillInner_mul_le_of_sup hq
    (continuousOn_hillEigenRemainder hΨ.isHillSolOn.continuousOn K)
    (norm_hillEigenRemainder_le hq hΨ hnorm hK hd hΛ hsmall) (K : ℤ)).trans_eq (by ring)

/-- First-step negative-mode projection bound `O(\log K / K)`. -/
theorem norm_oneStep_neg_le :
    ‖((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0) * hillProjNeg Ψ K -
        hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K‖ ≤
      (32 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / d) * (Real.log K + 1) / K := by
  have hm1 := hillModeShift_mul_hillInner_eq hq hΨ (K : ℤ)
  have hdec := hillInner_mul_potential_decomp hq hΨ.isHillSolOn.continuousOn K (K : ℤ)
  rw [show (K : ℤ) - 2 * (K : ℤ) = -(K : ℤ) by ring] at hm1 hdec
  rw [sub_self] at hdec; rw [hillModeShift_self, ← hillModeShift_zero, ← hillProjNeg_apply] at hm1
  rw [show ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0) * hillProjNeg Ψ K -
      hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K =
      hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x) (ODE.hillHalfMode (-(K : ℤ))) by
    linear_combination hm1.trans hdec]
  exact (norm_hillInner_mul_le_of_sup hq
    (continuousOn_hillEigenRemainder hΨ.isHillSolOn.continuousOn K)
    (norm_hillEigenRemainder_le hq hΨ hnorm hK hd hΛ hsmall) (-(K : ℤ))).trans_eq (by ring)

end NonresonantNormalized

private lemma intervalIntegral_norm_mul_le_sqrt {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
  have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hf.norm.memLp_top_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
    ((hg.norm.memLp_top_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h1

private lemma integral_hillHalfMode_mul {M N k : ℤ} (h : M + N = 2 * k) :
    (∫ x in (0 : ℝ)..1, ODE.hillHalfMode M x * ODE.hillHalfMode N x) =
      if k = 0 then 1 else 0 := by
  simpa only [hillInner_apply, ← ODE.hillHalfMode_neg (-N), neg_neg] using
    hillInner_hillHalfMode_of_even_diff (M := M) (N := -N) (k := k) (by omega)

/-- Cross-projection orthogonality bound `‖u_2 v_1 + u_1 v_2‖ \le ‖h_1‖_{L^2} ‖h_2‖_{L^2}` for
distinct twisted Hill eigenvalues sharing the boundary twist `(-1)^K`. -/
theorem norm_hillProj_cross_le {q : ℝ → ℝ} {lam₁ lam₂ : ℝ} {K : ℕ}
    {Ψ₁ Ψ₁' Ψ₂ Ψ₂' : ℝ → ℂ} (hq : IntervalIntegrable q volume 0 1)
    (hΨ₁ : ODE.IsTwistedHillEigenpair q (lam₁ : ℂ) ((-1 : ℂ) ^ K) Ψ₁ Ψ₁')
    (hΨ₂ : ODE.IsTwistedHillEigenpair q (lam₂ : ℂ) ((-1 : ℂ) ^ K) Ψ₂ Ψ₂')
    (hK : 1 ≤ K) (hne : lam₁ ≠ lam₂) :
    ‖hillProjPos Ψ₂ K * hillProjNeg Ψ₁ K + hillProjPos Ψ₁ K * hillProjNeg Ψ₂ K‖ ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, ‖hillEigenRemainder Ψ₁ K x‖ ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1, ‖hillEigenRemainder Ψ₂ K x‖ ^ 2) := by
  have horth := hΨ₁.integral_mul_eq_zero hΨ₂ hq (Complex.ofReal_injective.ne hne)
    (by rw [← mul_pow]; norm_num)
  let h₁ := hillEigenRemainder Ψ₁ K; let h₂ := hillEigenRemainder Ψ₂ K
  have hh₁ := continuousOn_hillEigenRemainder hΨ₁.isHillSolOn.continuousOn K
  have hh₂ := continuousOn_hillEigenRemainder hΨ₂.isHillSolOn.continuousOn K
  let P₁ : ℝ → ℂ := fun x ↦ hillProjPos Ψ₁ K * ODE.hillHalfMode (K : ℤ) x +
    hillProjNeg Ψ₁ K * ODE.hillHalfMode (-(K : ℤ)) x
  let P₂ : ℝ → ℂ := fun x ↦ hillProjPos Ψ₂ K * ODE.hillHalfMode (K : ℤ) x +
    hillProjNeg Ψ₂ K * ODE.hillHalfMode (-(K : ℤ)) x
  have hP₁ : ContinuousOn P₁ [[0, 1]] :=
    (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn).add
      (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn)
  have hP₂ : ContinuousOn P₂ [[0, 1]] :=
    (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn).add
      (continuousOn_const.mul (continuous_hillHalfMode _).continuousOn)
  have hmul_zero (c₁ c₂ : ℂ) {Ψ : ℝ → ℂ} (hΨc : ContinuousOn Ψ (Icc 0 1)) :
      (∫ x in (0 : ℝ)..1, (c₁ * ODE.hillHalfMode (K : ℤ) x +
        c₂ * ODE.hillHalfMode (-(K : ℤ)) x) * hillEigenRemainder Ψ K x) = 0 := by
    have hR : IntervalIntegrable (hillEigenRemainder Ψ K) volume 0 1 :=
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ continuousOn_hillEigenRemainder hΨc K)
        |>.intervalIntegrable
    have hi (c : ℂ) (M : ℤ) : IntervalIntegrable (fun x ↦
        c * (hillEigenRemainder Ψ K x * star (ODE.hillHalfMode M x))) volume 0 1 :=
      (hR.mul_continuousOn (continuous_star.comp (continuous_hillHalfMode M)).continuousOn)
        |>.const_mul c
    rw [show (fun x ↦ (c₁ * ODE.hillHalfMode (K : ℤ) x + c₂ * ODE.hillHalfMode (-(K : ℤ)) x) *
          hillEigenRemainder Ψ K x) = fun x ↦
          c₁ * (hillEigenRemainder Ψ K x * star (ODE.hillHalfMode (-(K : ℤ)) x)) +
          c₂ * (hillEigenRemainder Ψ K x * star (ODE.hillHalfMode (K : ℤ) x)) from by
        ext x; rw [← ODE.hillHalfMode_neg (K : ℤ) x, ← ODE.hillHalfMode_neg (-(K : ℤ)) x, neg_neg]
        ring,
      intervalIntegral.integral_add (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hillInner_apply, ← hillInner_apply,
      hillInner_hillEigenRemainder_neg_eq_zero hΨc hK,
      hillInner_hillEigenRemainder_pos_eq_zero hΨc hK, mul_zero, mul_zero, add_zero]
  have hP₁P₂ : (∫ x in (0 : ℝ)..1, P₁ x * P₂ x) =
      hillProjPos Ψ₂ K * hillProjNeg Ψ₁ K + hillProjPos Ψ₁ K * hillProjNeg Ψ₂ K := by
    have hi (a : ℂ) (M N : ℤ) : IntervalIntegrable
        (fun x ↦ a * (ODE.hillHalfMode M x * ODE.hillHalfMode N x)) volume 0 1 :=
      (((continuous_hillHalfMode M).mul (continuous_hillHalfMode N)).continuousOn
        |>.intervalIntegrable).const_mul a
    rw [show (fun x ↦ P₁ x * P₂ x) = fun x ↦
        ((hillProjPos Ψ₁ K * hillProjPos Ψ₂ K * (ODE.hillHalfMode (K : ℤ) x *
            ODE.hillHalfMode (K : ℤ) x) +
          hillProjPos Ψ₁ K * hillProjNeg Ψ₂ K * (ODE.hillHalfMode (K : ℤ) x *
            ODE.hillHalfMode (-(K : ℤ)) x)) +
          hillProjNeg Ψ₁ K * hillProjPos Ψ₂ K * (ODE.hillHalfMode (-(K : ℤ)) x *
            ODE.hillHalfMode (K : ℤ) x)) +
          hillProjNeg Ψ₁ K * hillProjNeg Ψ₂ K * (ODE.hillHalfMode (-(K : ℤ)) x *
            ODE.hillHalfMode (-(K : ℤ)) x) from by ext x; dsimp only [P₁, P₂]; ring,
      intervalIntegral.integral_add (((hi _ _ _).add (hi _ _ _)).add (hi _ _ _)) (hi _ _ _),
      intervalIntegral.integral_add ((hi _ _ _).add (hi _ _ _)) (hi _ _ _),
      intervalIntegral.integral_add (hi _ _ _) (hi _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_hillHalfMode_mul (k := (K : ℤ)) (by ring),
      integral_hillHalfMode_mul (k := 0) (by ring),
      integral_hillHalfMode_mul (k := 0) (by ring),
      integral_hillHalfMode_mul (k := -(K : ℤ)) (by ring),
      ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    ring
  have hh₁_u : ContinuousOn h₁ [[0, 1]] := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hh₁
  have hh₂_u : ContinuousOn h₂ [[0, 1]] := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hh₂
  have hi1 : IntervalIntegrable (fun x ↦ P₁ x * P₂ x) volume 0 1 :=
    (hP₁.mul hP₂).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ P₁ x * h₂ x) volume 0 1 :=
    (hP₁.mul hh₂_u).intervalIntegrable
  have hi3 : IntervalIntegrable (fun x ↦ P₂ x * h₁ x) volume 0 1 :=
    (hP₂.mul hh₁_u).intervalIntegrable
  have hi4 : IntervalIntegrable (fun x ↦ h₁ x * h₂ x) volume 0 1 :=
    (hh₁_u.mul hh₂_u).intervalIntegrable
  have hexp : (∫ x in (0 : ℝ)..1, Ψ₁ x * Ψ₂ x) =
      (∫ x in (0 : ℝ)..1, P₁ x * P₂ x) + (∫ x in (0 : ℝ)..1, P₁ x * h₂ x) +
        (∫ x in (0 : ℝ)..1, P₂ x * h₁ x) + ∫ x in (0 : ℝ)..1, h₁ x * h₂ x := by
    rw [show (fun x ↦ Ψ₁ x * Ψ₂ x) =
        fun x ↦ ((P₁ x * P₂ x + P₁ x * h₂ x) + P₂ x * h₁ x) + h₁ x * h₂ x from by
          ext x; dsimp only [P₁, P₂, h₁, h₂]
          rw [hillEigenRemainder_apply, hillEigenRemainder_apply]; ring,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  rw [horth, hP₁P₂, hmul_zero _ _ hΨ₂.isHillSolOn.continuousOn,
    hmul_zero _ _ hΨ₁.isHillSolOn.continuousOn, add_zero, add_zero] at hexp
  rw [eq_neg_of_add_eq_zero_left hexp.symm, norm_neg]
  exact ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
    (intervalIntegral.integral_congr fun x _ ↦ norm_mul _ _)).trans
    (intervalIntegral_norm_mul_le_sqrt hh₁ hh₂)

/-! ### 4. Third-Order Two-Mode Perturbation Iteration and Spectral Specializations -/

private lemma three_step_iteration {K₀ : ℤ} (hK₀ : K₀ ≠ 0) {c w α Λ : ℤ → ℂ} {M B : ℝ}
    (hc : ∀ m : ℤ, ‖c m‖ ≤ M) (hw : ∀ m : ℤ, ‖w m‖ ≤ B)
    (hΛ_ne : ∀ k : ℤ, k ≠ 0 → k ≠ K₀ → Λ k ≠ 0)
    (hinv : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K₀} ↦ (‖Λ k.1‖)⁻¹))
    (hΛ_eq : ∀ k : ℤ, Λ k * α k = w k)
    (hconv : ∀ s : ℤ, HasSum (fun m : ℤ ↦ c m * α (s + m)) (w s)) :
    (Λ 0 - c 0 -
      ((∑' m₁ : {m : ℤ // m ≠ 0 ∧ m ≠ K₀}, c m₁.1 * c (-m₁.1) / Λ m₁.1) +
       ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K₀},
         c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2)))) * α 0 =
    (c K₀ +
      ((∑' m₁ : {m : ℤ // m ≠ 0 ∧ m ≠ K₀}, c m₁.1 * c (K₀ - m₁.1) / Λ m₁.1) +
       ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K₀},
         c p.1.1 * c p.1.2 * c (K₀ - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2)))) * α K₀ +
    ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ K₀ ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ K₀},
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2)) := by
  let S1 := {k : ℤ // k ≠ 0 ∧ k ≠ K₀}
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hc 0)
  have hB : 0 ≤ B := (norm_nonneg (w 0)).trans (hw 0)
  have hinv_n : Summable (fun k : S1 ↦ ‖(‖Λ k.1‖)⁻¹‖) :=
    hinv.congr fun k ↦ (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))).symm
  have hstep (s : ℤ) : w s = c (-s) * α 0 + c (K₀ - s) * α K₀ +
      ∑' k : S1, c (k.1 - s) * w k.1 / Λ k.1 := by
    have hs : HasSum (fun k : ℤ ↦ c (k - s) * α k) (w s) :=
      ((Equiv.subRight s).hasSum_iff.mpr (hconv s)).congr_fun fun k ↦ by
        simp only [Function.comp_apply, Equiv.subRight_apply, add_sub_cancel]
    obtain ⟨_, hsp⟩ := tsum_split_two hK₀.symm hs.summable
    rw [← hs.tsum_eq, hsp, zero_sub]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hα : α k.1 = w k.1 / Λ k.1 :=
      eq_div_of_mul_eq (hΛ_ne k.1 k.2.1 k.2.2) (by rw [mul_comm, hΛ_eq])
    rw [hα, mul_div_assoc]
  have hexpand {ι : Type} (g : ι → ℂ) (idx : ι → ℤ) (hg : Summable (fun i ↦ ‖g i‖)) :
      ∑' i, g i * w (idx i) =
        (∑' i, g i * c (-(idx i))) * α 0 + (∑' i, g i * c (K₀ - idx i)) * α K₀ +
          ∑' p : ι × S1, g p.1 * (c (p.2.1 - idx p.1) / Λ p.2.1) * w p.2.1 := by
    have hA : Summable (fun i ↦ g i * c (-(idx i))) := Summable.of_norm_bounded (hg.mul_right M)
      fun i ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
    have hBs : Summable (fun i ↦ g i * c (K₀ - idx i)) :=
      Summable.of_norm_bounded (hg.mul_right M)
        fun i ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
    let G : ι × S1 → ℂ := fun p ↦ g p.1 * (c (p.2.1 - idx p.1) / Λ p.2.1) * w p.2.1
    have hgn : Summable (fun i ↦ ‖‖g i‖‖) :=
      hg.congr fun i ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hG : Summable G := Summable.of_norm_bounded
      ((summable_mul_of_summable_norm hgn hinv_n).mul_right (M * B)) fun p ↦ by
        dsimp only [G]; rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv]
        calc ‖g p.1‖ * (‖c (p.2.1 - idx p.1)‖ * (‖Λ p.2.1‖)⁻¹) * ‖w p.2.1‖
            ≤ ‖g p.1‖ * (M * (‖Λ p.2.1‖)⁻¹) * B := by gcongr; exacts [hc _, hw _]
          _ = ‖g p.1‖ * (‖Λ p.2.1‖)⁻¹ * (M * B) := by ring
    have hG_iter : HasSum (fun i ↦ ∑' k : S1, G (i, k)) (∑' p : ι × S1, G p) :=
      hG.hasSum.prod_fiberwise fun i ↦
        (hG.comp_injective (Prod.mk_right_injective i)).hasSum
    have hrow (i : ι) : g i * w (idx i) = (g i * c (-(idx i))) * α 0 +
        (g i * c (K₀ - idx i)) * α K₀ + ∑' k : S1, G (i, k) := by
      conv_lhs => rw [hstep (idx i)]
      have hs1 : Summable (fun k : S1 ↦ c (k.1 - idx i) * w k.1 / Λ k.1) :=
        Summable.of_norm_bounded (hinv.mul_left (M * B)) fun k ↦ by
          rw [norm_div, norm_mul, div_eq_mul_inv]
          calc ‖c (k.1 - idx i)‖ * ‖w k.1‖ * (‖Λ k.1‖)⁻¹
              ≤ M * B * (‖Λ k.1‖)⁻¹ := by gcongr; exacts [hc _, hw _]
            _ = M * B * (‖Λ k.1‖)⁻¹ := rfl
      rw [mul_add, mul_add, ← hs1.tsum_mul_left]
      congr 1
      · ring
      · exact tsum_congr fun k ↦ by dsimp only [G]; ring
    rw [tsum_congr hrow,
      (((hA.hasSum.mul_right (α 0)).add (hBs.hasSum.mul_right (α K₀))).add hG_iter).tsum_eq]
  have hstep1 : Λ 0 * α 0 = c 0 * α 0 + c K₀ * α K₀ + ∑' k : S1, (c k.1 / Λ k.1) * w k.1 := by
    have h0 := (hΛ_eq 0).trans (hstep 0)
    simp only [neg_zero, sub_zero] at h0
    rw [h0]; congr 1; exact tsum_congr fun k : S1 ↦ by ring
  have hg1 : Summable (fun k : S1 ↦ ‖c k.1 / Λ k.1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k : S1 ↦ by
      rw [norm_div, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hc _) (by positivity))
      (hinv.mul_left M)
  have hstep2 := hexpand (fun k : S1 ↦ c k.1 / Λ k.1) (fun k : S1 ↦ k.1) hg1
  have hg2 : Summable (fun q : S1 × S1 ↦ ‖c q.1.1 / Λ q.1.1 * (c (q.2.1 - q.1.1) / Λ q.2.1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q : S1 × S1 ↦ by
      rw [norm_mul, norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv]
      calc ‖c q.1.1‖ * (‖Λ q.1.1‖)⁻¹ * (‖c (q.2.1 - q.1.1)‖ * (‖Λ q.2.1‖)⁻¹)
          ≤ M * (‖Λ q.1.1‖)⁻¹ * (M * (‖Λ q.2.1‖)⁻¹) := by gcongr; exacts [hc _, hc _]
        _ = M * M * ((‖Λ q.1.1‖)⁻¹ * (‖Λ q.2.1‖)⁻¹) := by ring)
      ((summable_mul_of_summable_norm hinv_n hinv_n).mul_left (M * M))
  have hstep3 := hexpand (fun q : S1 × S1 ↦ c q.1.1 / Λ q.1.1 * (c (q.2.1 - q.1.1) / Λ q.2.1))
    (fun q : S1 × S1 ↦ q.2.1) hg2
  have hA1 : (∑' k : S1, c k.1 / Λ k.1 * c (-k.1)) = ∑' k : S1, c k.1 * c (-k.1) / Λ k.1 :=
    tsum_congr fun _ ↦ by ring
  have hB1 : (∑' k : S1, c k.1 / Λ k.1 * c (K₀ - k.1)) =
      ∑' k : S1, c k.1 * c (K₀ - k.1) / Λ k.1 := tsum_congr fun _ ↦ by ring
  have hA2 : (∑' q : S1 × S1, c q.1.1 / Λ q.1.1 * (c (q.2.1 - q.1.1) / Λ q.2.1) * c (-q.2.1)) =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K₀},
        c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2)) := by
    rw [← (forbidTwoPairEquiv K₀).symm.tsum_eq]
    exact tsum_congr fun q ↦ by
      simp only [forbidTwoPairEquiv_symm_apply, add_sub_cancel,
        show -q.1.1 - (q.2.1 - q.1.1) = -q.2.1 by ring]; ring
  have hB2 : (∑' q : S1 × S1,
        c q.1.1 / Λ q.1.1 * (c (q.2.1 - q.1.1) / Λ q.2.1) * c (K₀ - q.2.1)) =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K₀},
        c p.1.1 * c p.1.2 * c (K₀ - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2)) := by
    rw [← (forbidTwoPairEquiv K₀).symm.tsum_eq]
    exact tsum_congr fun q ↦ by
      simp only [forbidTwoPairEquiv_symm_apply, add_sub_cancel,
        show K₀ - q.1.1 - (q.2.1 - q.1.1) = K₀ - q.2.1 by ring]; ring
  have hR2 : (∑' t : (S1 × S1) × S1, c t.1.1.1 / Λ t.1.1.1 *
        (c (t.1.2.1 - t.1.1.1) / Λ t.1.2.1) * (c (t.2.1 - t.1.2.1) / Λ t.2.1) * w t.2.1) =
      ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K₀ ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ K₀ ∧
          p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ K₀},
        c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
          (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2)) := by
    rw [← ((Equiv.prodAssoc S1 S1 S1).trans (forbidTwoTripleEquiv K₀).symm).tsum_eq]
    exact tsum_congr fun t ↦ by
      simp only [Equiv.trans_apply, Equiv.prodAssoc_apply]
      rw [forbidTwoTripleEquiv_symm_apply]
      dsimp only
      rw [show t.1.1.1 + (t.1.2.1 - t.1.1.1) = t.1.2.1 by ring,
        show t.1.2.1 + (t.2.1 - t.1.2.1) = t.2.1 by ring]
      ring
  rw [hstep2, hstep3, hA1, hB1, hA2, hB2, hR2] at hstep1
  linear_combination hstep1

private lemma hillModeShift_neg_lb {lam d : ℝ} {K : ℕ}
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
    {r : ℤ} (hr0 : r ≠ 0) (hrK : r ≠ -(K : ℤ)) :
    d * |(r : ℝ) * ((K : ℝ) + r)| ≤ |hillModeShift lam K (-r)| := by
  have h := hΛ ((K : ℤ) + r) (by omega) (by omega)
  rw [show hillModeShift lam K ((K : ℤ) + r) = hillModeShift lam K (-r) by
      rw [hillModeShift_apply, hillModeShift_apply]; push_cast; ring,
    show (((K : ℤ) + r : ℤ) : ℝ) * ((K : ℝ) - (((K : ℤ) + r : ℤ) : ℝ)) =
      -((r : ℝ) * ((K : ℝ) + r)) by push_cast; ring, abs_neg] at h
  exact h

/-- Positive-mode third-order perturbation identity for twisted Hill eigenfunctions. -/
theorem lemmaitera_pos {q : ℝ → ℝ} {lam d : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (hK : 2 ≤ K) (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
      d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|) :
    ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
        (hillSeriesA1 q lam K + hillSeriesA2 q lam K)) * hillProjPos Ψ K =
      (hillFourierCoeff q (K : ℤ) + (hillSeriesB1 q lam K + hillSeriesB2 q lam K)) *
        hillProjNeg Ψ K + hillRemainderR2 q lam Ψ K := by
  obtain ⟨_, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one (α := ℝ)))
    hΨ.isHillSolOn.continuousOn.norm
  rw [isMaxOn_iff] at hmax
  have hinv : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)} ↦
      (‖(hillModeShift lam K k.1 : ℂ)‖)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (fun k ↦ inv_norm_lambda_le K hd (fun j ↦ (hillModeShift lam K j : ℂ))
        (fun j hj0 hjK ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hΛ j hj0 hjK) k)
      ((summable_inv_abs_mul_sub K hK).mul_left d⁻¹)
  have hne (k : ℤ) (hk0 : k ≠ 0) (hkK : k ≠ (K : ℤ)) : (hillModeShift lam K k : ℂ) ≠ 0 := by
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have : (K : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkK.symm)
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le (by positivity) (hΛ k hk0 hkK)))
  have hiter := three_step_iteration (K₀ := (K : ℤ)) (by omega)
    (c := hillFourierCoeff q)
    (w := fun k ↦ hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k)))
    (α := fun k ↦ hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k)))
    (Λ := fun k ↦ (hillModeShift lam K k : ℂ)) (norm_hillFourierCoeff_le q)
    (fun _ ↦ norm_hillInner_mul_le_of_sup hq hΨ.isHillSolOn.continuousOn hmax _)
    hne hinv (hillModeShift_mul_hillInner_eq hq hΨ) (hasSum_fourierCoeff_mul_hillInner hq hΨ)
  rw [hillSeriesA1_def, hillSeriesA2_def, hillSeriesB1_def, hillSeriesB2_def, hillRemainderR2_def,
    hillProjPos_apply, hillProjNeg_apply]
  simpa only [mul_zero, sub_zero, show (K : ℤ) - 2 * (K : ℤ) = -(K : ℤ) by ring] using hiter

/-- Negative-mode third-order perturbation identity for twisted Hill eigenfunctions. -/
theorem lemmaitera_neg {q : ℝ → ℝ} {lam d : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ') (hK : 2 ≤ K) (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
      d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|) :
    ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
        (hillSeriesA1Prime q lam K + hillSeriesA2Prime q lam K)) * hillProjNeg Ψ K =
      (hillFourierCoeff q (-(K : ℤ)) + (hillSeriesB1Prime q lam K + hillSeriesB2Prime q lam K)) *
        hillProjPos Ψ K + hillRemainderR2Prime q lam Ψ K := by
  obtain ⟨_, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one (α := ℝ)))
    hΨ.isHillSolOn.continuousOn.norm
  rw [isMaxOn_iff] at hmax
  have hinv : Summable (fun r : {r : ℤ // r ≠ 0 ∧ r ≠ -(K : ℤ)} ↦
      (‖(hillModeShift lam K (-r.1) : ℂ)‖)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) (fun r ↦ ?_)
      ((summable_inv_abs_mul_add_neg K hK).mul_left d⁻¹)
    have : (r.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr r.2.1
    have : (K : ℝ) + r.1 ≠ 0 := by exact_mod_cast (by omega : ((K : ℤ) + r.1 : ℤ) ≠ 0)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (inv_anti₀ (by positivity) (hillModeShift_neg_lb hΛ r.2.1 r.2.2)).trans_eq (mul_inv d _)
  have hne (r : ℤ) (hr0 : r ≠ 0) (hrK : r ≠ -(K : ℤ)) : (hillModeShift lam K (-r) : ℂ) ≠ 0 := by
    have : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
    have : (K : ℝ) + r ≠ 0 := by exact_mod_cast (by omega : ((K : ℤ) + r : ℤ) ≠ 0)
    exact Complex.ofReal_ne_zero.mpr
      (abs_pos.mp (lt_of_lt_of_le (by positivity) (hillModeShift_neg_lb hΛ hr0 hrK)))
  have hconv' (r : ℤ) : HasSum (fun m : ℤ ↦ hillFourierCoeff q m *
        hillInner Ψ (ODE.hillHalfMode (-((K : ℤ) + 2 * (r + m)))))
      (hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode (-((K : ℤ) + 2 * r)))) := by
    have h := hasSum_fourierCoeff_mul_hillInner hq hΨ ((K : ℤ) + r)
    rw [show (K : ℤ) - 2 * ((K : ℤ) + r) = -((K : ℤ) + 2 * r) by ring] at h
    exact h.congr_fun fun m ↦ by
      rw [show (K : ℤ) - 2 * ((K : ℤ) + r + m) = -((K : ℤ) + 2 * (r + m)) by ring]
  have hiter := three_step_iteration (K₀ := -(K : ℤ)) (by omega)
    (c := hillFourierCoeff q)
    (w := fun r ↦ hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode (-((K : ℤ) + 2 * r))))
    (α := fun r ↦ hillInner Ψ (ODE.hillHalfMode (-((K : ℤ) + 2 * r))))
    (Λ := fun r ↦ (hillModeShift lam K (-r) : ℂ)) (norm_hillFourierCoeff_le q)
    (fun _ ↦ norm_hillInner_mul_le_of_sup hq hΨ.isHillSolOn.continuousOn hmax _)
    hne hinv (hillModeShift_neg_mul_hillInner_eq hq hΨ) hconv'
  rw [hillSeriesA1Prime_def, hillSeriesA2Prime_def, hillSeriesB1Prime_def, hillSeriesB2Prime_def,
    hillRemainderR2Prime_def, hillProjPos_apply, hillProjNeg_apply]
  simpa only [neg_zero, mul_zero, add_zero,
    show -((K : ℤ) + 2 * -(K : ℤ)) = (K : ℤ) by ring] using hiter

/-- Cubic logarithmic remainder bound `O((\log K / K)^3)` for `hillRemainderR2`. -/
theorem norm_hillRemainderR2_le {q : ℝ → ℝ} {lam d : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ')
    (hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) (hK : 2 ≤ K) (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
    (hsmall : (∫ x in (0 : ℝ)..1, |q x|) * (8 * (Real.log K + 1) / (d * K)) ≤ 1 / 2) :
    ‖hillRemainderR2 q lam Ψ K‖ ≤
      (4 * ∫ t in (0 : ℝ)..1, |q t|) *
        (((∫ t in (0 : ℝ)..1, |q t|) / d) * (8 * (Real.log K + 1) / K)) ^ 3 := by
  rw [hillRemainderR2_def]
  have h1 := (norm_tsum_triple_remainder_le K hK (hillFourierCoeff q)
    (fun k ↦ hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode ((K : ℤ) - 2 * k)))
    (fun k ↦ (hillModeShift lam K k : ℂ)) hd (norm_hillFourierCoeff_le q)
    (norm_hillInner_mul_potential_le hq hΨ hnorm hK hd hΛ hsmall)
    (fun k hk0 hkK ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hΛ k hk0 hkK)).2
  have hq0 : 0 ≤ ∫ t in (0 : ℝ)..1, |q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hinv := tsum_inv_abs_mul_sub_le K hK
  exact h1.trans (by gcongr)

/-- Cubic logarithmic remainder bound `O((\log K / K)^3)` for `hillRemainderR2Prime`. -/
theorem norm_hillRemainderR2Prime_le {q : ℝ → ℝ} {lam d : ℝ} {K : ℕ} {Ψ Ψ' : ℝ → ℂ}
    (hq : IntervalIntegrable q volume 0 1)
    (hΨ : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ')
    (hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) (hK : 2 ≤ K) (hd : 0 < d)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k|)
    (hsmall : (∫ x in (0 : ℝ)..1, |q x|) * (8 * (Real.log K + 1) / (d * K)) ≤ 1 / 2) :
    ‖hillRemainderR2Prime q lam Ψ K‖ ≤
      (4 * ∫ t in (0 : ℝ)..1, |q t|) *
        (((∫ t in (0 : ℝ)..1, |q t|) / d) * (8 * (Real.log K + 1) / K)) ^ 3 := by
  rw [hillRemainderR2Prime_def]
  exact norm_tsum_triple_remainder_neg_le K hK (hillFourierCoeff q)
    (fun r ↦ hillInner (fun x ↦ (q x : ℂ) * Ψ x) (ODE.hillHalfMode (-((K : ℤ) + 2 * r))))
    (fun r ↦ (hillModeShift lam K (-r) : ℂ)) hd (norm_hillFourierCoeff_le q)
    (fun r ↦ by
      have h := norm_hillInner_mul_potential_le hq hΨ hnorm hK hd hΛ hsmall ((K : ℤ) + r)
      rwa [show (K : ℤ) - 2 * ((K : ℤ) + r) = -((K : ℤ) + 2 * r) by ring] at h)
    (fun r hr0 hrK ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hillModeShift_neg_lb hΛ hr0 hrK)

private lemma nonresonant_hillModeShift_of_bound {K : ℕ} (hK : 1 ≤ K) {lam C : ℝ} (hC : 0 ≤ C)
    (hlam : |lam - ((K : ℝ) * Real.pi) ^ 2| ≤ C)
    (hKbd : 2 * C ≤ Real.pi ^ 2 * ((K : ℝ) - 1)) {k : ℤ} (hk0 : k ≠ 0) (hkK : k ≠ (K : ℤ)) :
    (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k| := by
  have hge := ODE.abs_sub_shift_sq_pi_ge hK hC hlam hKbd (k := 2 * k) (by omega) (by omega)
  have h1 : (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) - k)| ≤
      (Real.pi ^ 2 / 2) * |((2 * k : ℤ) : ℝ) * (2 * (K : ℝ) - (2 * k : ℤ))| := by
    rw [show ((2 * k : ℤ) : ℝ) * (2 * (K : ℝ) - (2 * k : ℤ)) =
        4 * ((k : ℝ) * ((K : ℝ) - k)) by push_cast; ring,
      abs_mul 4, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_pos_of_pos Real.pi_pos, abs_nonneg ((k : ℝ) * ((K : ℝ) - k))]
  exact h1.trans (hge.trans_eq (by rw [hillModeShift_apply]; congr 1; push_cast; ring))

/-- Uniform non-resonant spectral separation for any sequence `\lambda_K = (K \pi)^2 + O(1)`. -/
theorem eventually_nonresonant_hillModeShift {lam : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlam : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
      (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift (lam K) K k| := by
  have hbd : ∀ᶠ K : ℕ in atTop, 2 * C ≤ Real.pi ^ 2 * ((K : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * C / Real.pi ^ 2) + 1)] with K hK
    have h1 : 2 * C / Real.pi ^ 2 ≤ (K : ℝ) - 1 := by
      have : (Nat.ceil (2 * C / Real.pi ^ 2) : ℝ) + 1 ≤ K := by exact_mod_cast hK
      linarith [Nat.le_ceil (2 * C / Real.pi ^ 2)]
    exact ((div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp h1).trans_eq (mul_comm _ _)
  filter_upwards [eventually_ge_atTop 1, hlam, hbd] with K hK hlamK hKbd k hk0 hkK
  exact nonresonant_hillModeShift_of_bound hK hC hlamK hKbd hk0 hkK

/-- Negative-index non-resonant spectral separation for `\lambda_K = (K \pi)^2 + O(1)`. -/
theorem eventually_nonresonant_hillModeShift_neg {lam : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlam : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ k : ℤ, k ≠ 0 → k ≠ -(K : ℤ) →
      (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) + k)| ≤ |hillModeShift (lam K) K (-k)| := by
  filter_upwards [eventually_nonresonant_hillModeShift hC hlam] with K hK k hk0 hkK
  exact hillModeShift_neg_lb hK hk0 hkK

private lemma eventually_nonresonant_of_tendsto {K : ℕ → ℕ} {lam : ℕ → ℝ} {c₀ : ℝ}
    (hK : Tendsto K atTop atTop)
    (hlim : Tendsto (fun m : ℕ ↦ lam m - (((K m : ℝ) * Real.pi) ^ 2 + c₀)) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℤ, k ≠ 0 → k ≠ (K m : ℤ) →
      (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K m : ℝ) - k)| ≤ |hillModeShift (lam m) (K m) k| := by
  let C : ℝ := |c₀| + 1
  have hC : 0 ≤ C := by positivity
  have hlam : ∀ᶠ m : ℕ in atTop, |lam m - ((K m : ℝ) * Real.pi) ^ 2| ≤ C := by
    filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with m hm
    rw [Real.dist_eq, sub_zero] at hm
    have htri := abs_add_le (lam m - (((K m : ℝ) * Real.pi) ^ 2 + c₀)) c₀
    rw [show lam m - (((K m : ℝ) * Real.pi) ^ 2 + c₀) + c₀ =
        lam m - ((K m : ℝ) * Real.pi) ^ 2 by ring] at htri
    linarith
  have hKbd : ∀ᶠ m : ℕ in atTop, 2 * C ≤ Real.pi ^ 2 * ((K m : ℝ) - 1) := by
    filter_upwards [hK.eventually_ge_atTop (Nat.ceil (2 * C / Real.pi ^ 2) + 1)] with m hm
    have h1 : 2 * C / Real.pi ^ 2 ≤ (K m : ℝ) - 1 := by
      have : (Nat.ceil (2 * C / Real.pi ^ 2) : ℝ) + 1 ≤ K m := by exact_mod_cast hm
      linarith [Nat.le_ceil (2 * C / Real.pi ^ 2)]
    exact ((div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp h1).trans_eq (mul_comm _ _)
  filter_upwards [hK.eventually_ge_atTop 1, hlam, hKbd] with m hm hlam_m hbd_m k hk0 hkK
  exact nonresonant_hillModeShift_of_bound hm hC hlam_m hbd_m hk0 hkK

/-- Non-resonant spectral separation for periodic eigenvalues `\lambda_{2m+1}, \lambda_{2m+2}` at
large `m`. -/
theorem eventually_nonresonant_periodic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (j = 1 ∨ j = 2) → ∀ k : ℤ, k ≠ 0 → k ≠ ((2 * m + 2 : ℕ) : ℤ) →
      (Real.pi ^ 2 / 2) * |(k : ℝ) * (((2 * m + 2 : ℕ) : ℝ) - k)| ≤
        |hillModeShift (ODE.hillPeriodicEig q (2 * m + j)) (2 * m + 2) k| := by
  have hK : Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m + 2) tendsto_id
  filter_upwards [
    eventually_nonresonant_of_tendsto hK (ODE.tendsto_hillPeriodicEig_odd_sub_atTop hq),
    eventually_nonresonant_of_tendsto hK (ODE.tendsto_hillPeriodicEig_even_sub_atTop hq)] with
    m h1 h2 j hj k hk0 hkK
  rcases hj with rfl | rfl
  · exact h1 k hk0 hkK
  · exact h2 k hk0 hkK

/-- Non-resonant spectral separation for antiperiodic Hill eigenvalues `\mu_{2m}, \mu_{2m+1}` at
large `m`. -/
theorem eventually_nonresonant_antiperiodic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (j = 0 ∨ j = 1) → ∀ k : ℤ, k ≠ 0 → k ≠ ((2 * m + 1 : ℕ) : ℤ) →
      (Real.pi ^ 2 / 2) * |(k : ℝ) * (((2 * m + 1 : ℕ) : ℝ) - k)| ≤
        |hillModeShift (ODE.hillAntiperiodicEig q (2 * m + j)) (2 * m + 1) k| := by
  have hK : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id
  filter_upwards [
    eventually_nonresonant_of_tendsto hK (ODE.tendsto_hillAntiperiodicEig_even_sub_atTop hq),
    eventually_nonresonant_of_tendsto hK (ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop hq)] with
    m h0 h1 j hj k hk0 hkK
  rcases hj with rfl | rfl
  · exact h0 k hk0 hkK
  · exact h1 k hk0 hkK

/-- Periodic specialization of the third-order two-mode perturbation identities for
`\lambda_{2m+j}` (`j = 1, 2`) at sufficiently large `m`. -/
theorem eventually_lemmaitera_periodic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (j = 1 ∨ j = 2) → ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsPeriodicHillEigenpair q (ODE.hillPeriodicEig q (2 * m + j) : ℂ) Ψ Ψ' →
      let lam := ODE.hillPeriodicEig q (2 * m + j)
      let K := 2 * m + 2
      ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
          (hillSeriesA1 q lam K + hillSeriesA2 q lam K)) * hillProjPos Ψ K =
        (hillFourierCoeff q (K : ℤ) + (hillSeriesB1 q lam K + hillSeriesB2 q lam K)) *
          hillProjNeg Ψ K + hillRemainderR2 q lam Ψ K ∧
      ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
          (hillSeriesA1Prime q lam K + hillSeriesA2Prime q lam K)) * hillProjNeg Ψ K =
        (hillFourierCoeff q (-(K : ℤ)) +
          (hillSeriesB1Prime q lam K + hillSeriesB2Prime q lam K)) *
          hillProjPos Ψ K + hillRemainderR2Prime q lam Ψ K := by
  filter_upwards [eventually_nonresonant_periodic hq] with m hm j hj Ψ Ψ' hΨ
  have htw : ODE.IsTwistedHillEigenpair q (ODE.hillPeriodicEig q (2 * m + j) : ℂ)
      ((-1 : ℂ) ^ (2 * m + 2)) Ψ Ψ' := by
    have : (-1 : ℂ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rwa [this]
  exact ⟨lemmaitera_pos hq htw (by omega) (by positivity) (hm j hj),
    lemmaitera_neg hq htw (by omega) (by positivity) (hm j hj)⟩

/-- Antiperiodic specialization of the third-order two-mode perturbation identities for
`\mu_{2m+j}` (`j = 0, 1`) at sufficiently large `m`. -/
theorem eventually_lemmaitera_antiperiodic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, (j = 0 ∨ j = 1) → ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsAntiperiodicHillEigenpair q (ODE.hillAntiperiodicEig q (2 * m + j) : ℂ) Ψ Ψ' →
      let lam := ODE.hillAntiperiodicEig q (2 * m + j)
      let K := 2 * m + 1
      ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
          (hillSeriesA1 q lam K + hillSeriesA2 q lam K)) * hillProjPos Ψ K =
        (hillFourierCoeff q (K : ℤ) + (hillSeriesB1 q lam K + hillSeriesB2 q lam K)) *
          hillProjNeg Ψ K + hillRemainderR2 q lam Ψ K ∧
      ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
          (hillSeriesA1Prime q lam K + hillSeriesA2Prime q lam K)) * hillProjNeg Ψ K =
        (hillFourierCoeff q (-(K : ℤ)) +
          (hillSeriesB1Prime q lam K + hillSeriesB2Prime q lam K)) *
          hillProjPos Ψ K + hillRemainderR2Prime q lam Ψ K := by
  filter_upwards [eventually_ge_atTop 1, eventually_nonresonant_antiperiodic hq] with
    m hm1 hm j hj Ψ Ψ' hΨ
  have htw : ODE.IsTwistedHillEigenpair q (ODE.hillAntiperiodicEig q (2 * m + j) : ℂ)
      ((-1 : ℂ) ^ (2 * m + 1)) Ψ Ψ' := by
    have : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rwa [this]
  exact ⟨lemmaitera_pos hq htw (by omega) (by positivity) (hm j hj),
    lemmaitera_neg hq htw (by omega) (by positivity) (hm j hj)⟩

end Papers.arxiv_1504_06547

end
