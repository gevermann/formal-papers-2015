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
public import Papers.arxiv_1504_06547.SpectralDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1504_06547.EigenfunctionFourier
import Papers.arxiv_1504_06547.PotentialRegularity
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Counterexample to the Printed Sign in the Negative-Mode Third-Order Remainder

Smooth `1`-periodic mean-zero potential `q(x) = 4 cos(2π x) + 2 sin(2π x)` refuting the printed
`+i(2(m+m_1+m_2+m_3)+2)π x` phase in the negative-mode third-order remainder of Alp Arslan Kıraç,
*Some inverse problems associated with Hill operator* (`arXiv:1504.06547v1`, public domain), under
standard Lean axioms. Main declarations: `exists_real_normalized_periodic_eigenpair`,
`hillProjNeg_eq_star_hillProjPos_of_im_zero`, `counterexamplePotential`,
`hillRemainderR2PrimePrinted`, `not_lemmaitera_neg_printed_sign`,
`exists_potential_not_lemmaitera_neg_printed_sign` (erratum on `main.tex` Lemma 2.1 /
(2.10)).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Real-Valued Normalized Periodic Eigenpairs and Conjugate Symmetry -/

private lemma real_periodic_eigenpair_normalize {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (hsol : ODE.IsRealHillSolOn q lam u u' 0 1) (hu1 : u 1 = u 0) (hu'1 : u' 1 = u' 0)
    (hpos : 0 < ∫ x in (0 : ℝ)..1, u x ^ 2) :
    ∃ Ψ Ψ' : ℝ → ℂ, ODE.IsPeriodicHillEigenpair q (lam : ℂ) Ψ Ψ' ∧
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) ∧ (∀ x : ℝ, (Ψ x).im = 0) := by
  let c : ℝ := (Real.sqrt (∫ x in (0 : ℝ)..1, u x ^ 2))⁻¹
  let Ψ : ℝ → ℂ := fun x ↦ ((c * u x : ℝ) : ℂ)
  have hnorm : ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1 := by
    rw [show (fun x ↦ ‖Ψ x‖ ^ 2) = fun x ↦ c ^ 2 * u x ^ 2 from funext fun x ↦ by
        simp only [Ψ, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
      intervalIntegral.integral_const_mul, inv_pow, Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hne : ∃ t ∈ Icc (0 : ℝ) 1, Ψ t ≠ 0 := by
    by_contra h0; push Not at h0
    have h0eq : (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; simp [h0 x hx] , intervalIntegral.integral_zero]
    linarith
  exact ⟨Ψ, fun x ↦ ((c * u' x : ℝ) : ℂ), ODE.isPeriodicHillEigenpair_iff.mpr ⟨hne,
    (hsol.const_mul c).complex, by dsimp [Ψ]; rw [hu1], by rw [hu'1]⟩,
    hnorm, fun _ ↦ Complex.ofReal_im _⟩

/-- Existence of a real-valued unit-$L^2$ normalized periodic Hill eigenpair when the discriminant
equals `2`. -/
theorem exists_real_normalized_periodic_eigenpair {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ} (hΔ : ODE.hillDiscriminant q lam = 2) :
    ∃ Ψ Ψ' : ℝ → ℂ, ODE.IsPeriodicHillEigenpair q (lam : ℂ) Ψ Ψ' ∧
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) ∧ (∀ x : ℝ, (Ψ x).im = 0) := by
  obtain ⟨y, y', hy, hnorm⟩ := ODE.exists_normalized_periodic_eigenpair hq hΔ
  have hsol := hy.isHillSolOn; have hbd := (ODE.isPeriodicHillEigenpair_iff.mp hy).2.2
  have hint (f : ℂ → ℝ) (hf : Continuous f) :
      IntervalIntegrable (fun x ↦ f (y x) ^ 2) volume 0 1 :=
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸
      ((hf.comp_continuousOn hsol.continuousOn).pow 2)).intervalIntegrable
  have hsum : (∫ x in (0 : ℝ)..1, (y x).re ^ 2) + (∫ x in (0 : ℝ)..1, (y x).im ^ 2) = 1 := by
    rw [← intervalIntegral.integral_add
      (hint _ Complex.continuous_re) (hint _ Complex.continuous_im)]
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans hnorm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  by_cases hre : 0 < ∫ x in (0 : ℝ)..1, (y x).re ^ 2
  · exact real_periodic_eigenpair_normalize (hsol.re hq) (congrArg Complex.re hbd.1)
      (congrArg Complex.re hbd.2) hre
  · exact real_periodic_eigenpair_normalize (hsol.im hq) (congrArg Complex.im hbd.1)
      (congrArg Complex.im hbd.2) (by linarith)

/-- Conjugate symmetry `v = star u` for the resonant projections of a real-valued function. -/
theorem hillProjNeg_eq_star_hillProjPos_of_im_zero {Ψ : ℝ → ℂ}
    (hreal : ∀ x : ℝ, (Ψ x).im = 0) (K : ℕ) : hillProjNeg Ψ K = star (hillProjPos Ψ K) := by
  rw [hillProjNeg_apply, hillProjPos_apply, hillInner_apply, hillInner_apply,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [map_mul, starRingEnd_apply, Complex.conj_eq_iff_im.mpr (hreal x), ← Complex.star_def,
    ODE.hillHalfMode_neg, star_star]

/-! ### 2. The Counterexample Potential and Its Fourier Coefficients -/

/-- Explicit smooth `1`-periodic real potential `q(x) = 4 cos(2π x) + 2 sin(2π x)`. -/
noncomputable def counterexamplePotential (x : ℝ) : ℝ :=
  4 * Real.cos (2 * Real.pi * x) + 2 * Real.sin (2 * Real.pi * x)

theorem counterexamplePotential_def : counterexamplePotential = fun x ↦
    4 * Real.cos (2 * Real.pi * x) + 2 * Real.sin (2 * Real.pi * x) := by rfl

@[simp] theorem counterexamplePotential_apply (x : ℝ) : counterexamplePotential x =
    4 * Real.cos (2 * Real.pi * x) + 2 * Real.sin (2 * Real.pi * x) := by rfl

/-- The counterexample potential is `1`-periodic. -/
theorem periodic_counterexamplePotential : Function.Periodic counterexamplePotential 1 :=
  fun x ↦ by simp only [counterexamplePotential_apply, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The counterexample potential is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_counterexamplePotential :
    IntervalIntegrable counterexamplePotential volume 0 1 :=
  (show Continuous counterexamplePotential from by rw [counterexamplePotential_def]; fun_prop)
    |>.intervalIntegrable 0 1

/-- Exact Fourier coefficients of `counterexamplePotential`: `c_1 = 2 - i`, `c_{-1} = 2 + i`,
and `c_n = 0` for all `n ∉ {1, -1}`. -/
theorem hillFourierCoeff_counterexamplePotential (n : ℤ) :
    hillFourierCoeff counterexamplePotential n =
      if n = 1 then 2 - I else if n = -1 then 2 + I else 0 := by
  have hfc (k : ℤ) (hk : k = 1 ∨ k = -1) (x : ℝ) : fourier k (x : AddCircle (1 - (0 : ℝ))) =
      (Real.cos (2 * Real.pi * x) : ℂ) + (k : ℂ) * (Real.sin (2 * Real.pi * x) : ℂ) * I := by
    rw [fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one,
      show (2 : ℂ) * Real.pi * I * (k : ℂ) * x = (((k : ℝ) * (2 * Real.pi * x) : ℝ) : ℂ) * I
        by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hk with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg]
  have hfun : (fun x : ℝ ↦ (counterexamplePotential x : ℂ)) = fun x : ℝ ↦
      (2 - I) * fourier (1 : ℤ) (x : AddCircle (1 - (0 : ℝ))) +
        (2 + I) * fourier (-1 : ℤ) (x : AddCircle (1 - (0 : ℝ))) := by
    ext x; have h1x := hfc 1 (Or.inl rfl) x; have hmx := hfc (-1) (Or.inr rfl) x
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1x hmx
    rw [h1x, hmx, counterexamplePotential_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
    calc (4 : ℂ) * (Real.cos (2 * Real.pi * x) : ℂ) + 2 * (Real.sin (2 * Real.pi * x) : ℂ)
        = 4 * (Real.cos (2 * Real.pi * x) : ℂ) -
            2 * (Real.sin (2 * Real.pi * x) : ℂ) * I ^ 2 := by rw [I_sq]; ring
      _ = _ := by ring
  have hcont (k : ℤ) :
      IntervalIntegrable (fun x : ℝ ↦ fourier k (x : AddCircle (1 - (0 : ℝ)))) volume 0 1 :=
    ((fourier k).continuous.comp (AddCircle.continuous_mk' (1 - (0 : ℝ)))).intervalIntegrable 0 1
  rw [hillFourierCoeff_def, hfun, TauCeti.fourierCoeffOn_add zero_lt_one
      ((hcont 1).const_mul _) ((hcont (-1)).const_mul _) n, fourierCoeffOn.const_mul,
    fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier zero_lt_one 1 n,
    TauCeti.fourierCoeffOn_fourier zero_lt_one (-1) n]
  rcases eq_or_ne n 1 with rfl | h1
  · simp
  · rcases eq_or_ne n (-1) with rfl | h2 <;> simp [*]

/-- The counterexample potential has mean zero (`c_0 = 0`). -/
theorem hillFourierCoeff_counterexamplePotential_zero :
    hillFourierCoeff counterexamplePotential 0 = 0 := by
  rw [hillFourierCoeff_counterexamplePotential]; simp

/-! ### 3. Printed Positive-Phase Remainder and Mode Projections -/

/-- The printed positive-phase variant of `hillRemainderR2Prime` with inner-product half-mode
`e^{+i (K + 2(m_1 + m_2 + m_3))\pi x}`. -/
noncomputable def hillRemainderR2PrimePrinted (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧
      p.1 + p.2.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
      hillInner (fun x ↦ (q x : ℂ) * Ψ x)
        (ODE.hillHalfMode ((K : ℤ) + 2 * (p.1.1 + p.1.2.1 + p.1.2.2))) /
      ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2.1)) : ℂ) *
        (hillModeShift lam K (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ))

theorem hillRemainderR2PrimePrinted_def (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) :
    hillRemainderR2PrimePrinted q lam Ψ K = ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧
        p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧
        p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
      hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
        hillInner (fun x ↦ (q x : ℂ) * Ψ x)
          (ODE.hillHalfMode ((K : ℤ) + 2 * (p.1.1 + p.1.2.1 + p.1.2.2))) /
        ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2.1)) : ℂ) *
          (hillModeShift lam K (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ)) := by rfl

private lemma continuous_hillHalfMode_local (M : ℤ) : Continuous (ODE.hillHalfMode M) := by
  rw [show ODE.hillHalfMode M = fun x : ℝ ↦ Complex.exp (I * Real.pi * (M : ℂ) * x) from
    funext (ODE.hillHalfMode_def M)]; fun_prop

private lemma continuousOn_hillEigenRemainder_local {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (K : ℕ) : ContinuousOn (hillEigenRemainder Ψ K) (Icc 0 1) := by
  rw [hillEigenRemainder_def]
  exact (hΨ.sub (continuousOn_const.mul (continuous_hillHalfMode_local _).continuousOn)).sub
    (continuousOn_const.mul (continuous_hillHalfMode_local _).continuousOn)

private lemma hillInner_counterexample_mode {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (K : ℕ) (k : ℤ) : hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x)
        (ODE.hillHalfMode ((K : ℤ) - 2 * k)) =
      hillProjPos Ψ K * hillFourierCoeff counterexamplePotential (-k) +
        hillProjNeg Ψ K * hillFourierCoeff counterexamplePotential ((K : ℤ) - k) +
        hillInner (fun x ↦ (counterexamplePotential x : ℂ) * hillEigenRemainder Ψ K x)
          (ODE.hillHalfMode ((K : ℤ) - 2 * k)) := by
  let q := counterexamplePotential; let N : ℤ := (K : ℤ) - 2 * k
  have hqC : IntervalIntegrable (fun x ↦ (q x : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp intervalIntegrable_counterexamplePotential.1,
     Complex.ofRealCLM.integrable_comp intervalIntegrable_counterexamplePotential.2⟩
  have hstar : ContinuousOn (fun x ↦ star (ODE.hillHalfMode N x)) (uIcc 0 1) :=
    (continuous_star.comp (continuous_hillHalfMode_local N)).continuousOn
  have hi (a : ℂ) (M : ℤ) : IntervalIntegrable (fun x ↦
      a * ((q x : ℂ) * ODE.hillHalfMode M x) * star (ODE.hillHalfMode N x)) volume 0 1 :=
    ((hqC.mul_continuousOn (continuous_hillHalfMode_local M).continuousOn).const_mul
      a).mul_continuousOn hstar
  have hiR : IntervalIntegrable (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x *
      star (ODE.hillHalfMode N x)) volume 0 1 :=
    (hqC.mul_continuousOn (uIcc_of_le (zero_le_one (α := ℝ)) ▸
      continuousOn_hillEigenRemainder_local hΨ K)).mul_continuousOn hstar
  have hmode (M m : ℤ) (h : M - N = -(2 * m)) :
      hillInner (fun x ↦ (q x : ℂ) * ODE.hillHalfMode M x) (ODE.hillHalfMode N) =
        hillFourierCoeff q m := by
    rw [hillFourierCoeff_eq_hillInner, hillInner_apply, hillInner_apply]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← ODE.hillHalfMode_neg N x, ← ODE.hillHalfMode_neg (2 * m) x, mul_assoc,
      ← ODE.hillHalfMode_add, show M + -N = -(2 * m) by omega]
  rw [← hmode (K : ℤ) (-k) (by dsimp [N]; ring),
    ← hmode (-(K : ℤ)) ((K : ℤ) - k) (by dsimp [N]; ring)]; simp only [hillInner_apply]
  rw [show (fun x ↦ (q x : ℂ) * Ψ x * star (ODE.hillHalfMode N x)) = fun x ↦
        (hillProjPos Ψ K * ((q x : ℂ) * ODE.hillHalfMode (K : ℤ) x) *
            star (ODE.hillHalfMode N x) +
          hillProjNeg Ψ K * ((q x : ℂ) * ODE.hillHalfMode (-(K : ℤ)) x) *
            star (ODE.hillHalfMode N x)) +
          (q x : ℂ) * hillEigenRemainder Ψ K x * star (ODE.hillHalfMode N x) from
      funext fun x ↦ by rw [hillEigenRemainder_apply]; ring,
    intervalIntegral.integral_add ((hi _ _).add (hi _ _)) hiR,
    intervalIntegral.integral_add (hi _ _) (hi _ _)]
  congr 1; congr 1 <;>
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma hillInner_ce_quad {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    {K : ℕ} (hK : 6 ≤ K) :
    let F := fun M ↦
      hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x) (ODE.hillHalfMode M)
    let R := fun M ↦
      hillInner (fun x ↦ (counterexamplePotential x : ℂ) * hillEigenRemainder Ψ K x)
        (ODE.hillHalfMode M)
    (F (-((K : ℤ) + 2 * 3)) = R (-((K : ℤ) + 2 * 3)) ∧
     F (-((K : ℤ) + 2 * -3)) = R (-((K : ℤ) + 2 * -3)) ∧
     F (-((K : ℤ) + 2 * 1)) = hillProjNeg Ψ K * (2 + I) + R (-((K : ℤ) + 2 * 1)) ∧
     F (-((K : ℤ) + 2 * -1)) = hillProjNeg Ψ K * (2 - I) + R (-((K : ℤ) + 2 * -1))) ∧
    (F ((K : ℤ) + 2 * 3) = R ((K : ℤ) + 2 * 3) ∧
     F ((K : ℤ) + 2 * -3) = R ((K : ℤ) + 2 * -3) ∧
     F ((K : ℤ) + 2 * 1) = hillProjPos Ψ K * (2 - I) + R ((K : ℤ) + 2 * 1) ∧
     F ((K : ℤ) + 2 * -1) = hillProjPos Ψ K * (2 + I) + R ((K : ℤ) + 2 * -1)) := by
  have hn (s : ℤ) (hs1 : -3 ≤ s) (hs2 : s ≤ 3) :
      hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x)
          (ODE.hillHalfMode (-((K : ℤ) + 2 * s))) =
        hillProjNeg Ψ K * hillFourierCoeff counterexamplePotential (-s) +
          hillInner (fun x ↦ (counterexamplePotential x : ℂ) * hillEigenRemainder Ψ K x)
            (ODE.hillHalfMode (-((K : ℤ) + 2 * s))) := by
    have h := hillInner_counterexample_mode hΨ K ((K : ℤ) + s)
    rw [show (K : ℤ) - 2 * ((K : ℤ) + s) = -((K : ℤ) + 2 * s) by ring,
      show (K : ℤ) - ((K : ℤ) + s) = -s by ring] at h
    rw [h, hillFourierCoeff_counterexamplePotential (-((K : ℤ) + s)),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
  have hp (s : ℤ) (hs1 : -3 ≤ s) (hs2 : s ≤ 3) :
      hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x)
          (ODE.hillHalfMode ((K : ℤ) + 2 * s)) =
        hillProjPos Ψ K * hillFourierCoeff counterexamplePotential s +
          hillInner (fun x ↦ (counterexamplePotential x : ℂ) * hillEigenRemainder Ψ K x)
            (ODE.hillHalfMode ((K : ℤ) + 2 * s)) := by
    have h := hillInner_counterexample_mode hΨ K (-s)
    rw [show (K : ℤ) - 2 * -s = (K : ℤ) + 2 * s by ring, neg_neg,
      show (K : ℤ) - -s = (K : ℤ) + s by ring] at h
    rw [h, hillFourierCoeff_counterexamplePotential ((K : ℤ) + s),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, add_zero]
  have hc1 : hillFourierCoeff counterexamplePotential 1 = 2 - I := by
    rw [hillFourierCoeff_counterexamplePotential]; simp
  have hcm1 : hillFourierCoeff counterexamplePotential (-1) = 2 + I := by
    rw [hillFourierCoeff_counterexamplePotential]; simp
  have hc3 : hillFourierCoeff counterexamplePotential 3 = 0 := by
    rw [hillFourierCoeff_counterexamplePotential]; simp
  have hcm3 : hillFourierCoeff counterexamplePotential (-3) = 0 := by
    rw [hillFourierCoeff_counterexamplePotential]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only; rw [hn 3 (by omega) (by omega), hcm3, mul_zero, zero_add]
  · dsimp only; rw [hn (-3) (by omega) (by omega), show -(-3 : ℤ) = 3 by rfl, hc3, mul_zero,
      zero_add]
  · dsimp only; rw [hn 1 (by omega) (by omega), hcm1]
  · dsimp only; rw [hn (-1) (by omega) (by omega), show -(-1 : ℤ) = 1 by rfl, hc1]
  · dsimp only; rw [hp 3 (by omega) (by omega), hc3, mul_zero, zero_add]
  · dsimp only; rw [hp (-3) (by omega) (by omega), hcm3, mul_zero, zero_add]
  · dsimp only; rw [hp 1 (by omega) (by omega), hc1]
  · dsimp only; rw [hp (-1) (by omega) (by omega), hcm1]

/-! ### 4. Scaled Denominator Asymptotics and Four-Term Reduction -/

private noncomputable abbrev ceEig (m : ℕ) : ℝ :=
  ODE.hillPeriodicEig counterexamplePotential (2 * m + 1)

private abbrev CeIdx (K : ℕ) := {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧
  p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ -(K : ℤ) ∧
  p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)}

private noncomputable def denomRatio (m : ℕ) (a b c : ℤ) : ℂ :=
  ((4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ)) ^ 3 : ℂ) /
    ((hillModeShift (ceEig m) (2 * m + 2) (-a) : ℂ) *
      (hillModeShift (ceEig m) (2 * m + 2) (-(a + b)) : ℂ) *
      (hillModeShift (ceEig m) (2 * m + 2) (-(a + b + c)) : ℂ))

private noncomputable def fourErrSum (m : ℕ) (E : ℤ → ℂ) : ℂ :=
  (2 - I) ^ 3 * E 3 * denomRatio m 1 1 1 + (2 - I) ^ 2 * (2 + I) * E 1 * denomRatio m 1 1 (-1) +
    (2 + I) ^ 2 * (2 - I) * E (-1) * denomRatio m (-1) (-1) 1 +
    (2 + I) ^ 3 * E (-3) * denomRatio m (-1) (-1) (-1)

private lemma tendsto_two_mul_add_two_atTop :
    Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m + 2) tendsto_id)

private lemma tendsto_scaled_inv_hillModeShift (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun m : ℕ ↦ ((4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ)) : ℂ) /
      (hillModeShift (ceEig m) (2 * m + 2) (-k) : ℂ)) atTop (𝓝 (-((k : ℂ)⁻¹))) := by
  have hint0 : ∫ t in (0 : ℝ)..1, counterexamplePotential t = 0 := by
    have hc := hillFourierCoeff_counterexamplePotential_zero
    rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal] at hc
    exact Complex.ofReal_eq_zero.mp hc
  have hlam :=
    ODE.tendsto_hillPeriodicEig_odd_sub_atTop intervalIntegrable_counterexamplePotential
  simp only [hint0, add_zero] at hlam
  have h1 : Tendsto (fun m : ℕ ↦ (ceEig m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2) /
      (4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hlam.mul
      (tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_two_mul_add_two_atTop))
  have h2 : Tendsto (fun m : ℕ ↦ (k : ℝ) * (1 + (k : ℝ) * (((2 * m + 2 : ℕ) : ℝ))⁻¹))
      atTop (𝓝 (k : ℝ)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, mul_one] using
      (tendsto_const_nhds (x := (k : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (k : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_two_mul_add_two_atTop)))
  have hq : Tendsto (fun m : ℕ ↦ hillModeShift (ceEig m) (2 * m + 2) (-k) /
      (4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ))) atTop (𝓝 (-(k : ℝ))) := by
    refine ((zero_sub (k : ℝ)) ▸ h1.sub h2).congr fun m ↦ ?_
    have hK_ne : (4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hK0 : (((2 * m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [hillModeShift_neg]; push_cast; field_simp; ring
  have hinv := hq.inv₀ (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)); rw [inv_neg] at hinv
  rw [← show (Complex.ofReal (-((k : ℝ)⁻¹)) : ℂ) = -((k : ℂ)⁻¹) by push_cast; rfl]
  exact ((Complex.continuous_ofReal.tendsto (-((k : ℝ)⁻¹))).comp
    (hinv.congr fun m ↦ inv_div _ _)).congr fun m ↦ by
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]

private lemma eventually_denomRatio_near (a b c : ℤ) (ha : a ≠ 0) (hab : a + b ≠ 0)
    (habc : a + b + c ≠ 0) (L : ℂ) (hL : L = -((a : ℂ)⁻¹ * (a + b : ℂ)⁻¹ * (a + b + c : ℂ)⁻¹))
    (hL_bd : ‖L‖ ≤ 1 / 2) :
    ∀ᶠ m : ℕ in atTop, ‖denomRatio m a b c - L‖ < 1 / 200 ∧ ‖denomRatio m a b c‖ ≤ 1 := by
  have ht : Tendsto (fun m : ℕ ↦ denomRatio m a b c) atTop (𝓝 L) := by
    rw [hL, ← show -((a : ℂ)⁻¹) * -(((a + b : ℤ) : ℂ)⁻¹) * -(((a + b + c : ℤ) : ℂ)⁻¹) =
        -((a : ℂ)⁻¹ * (a + b : ℂ)⁻¹ * (a + b + c : ℂ)⁻¹) by push_cast; ring]
    exact (((tendsto_scaled_inv_hillModeShift a ha).mul (tendsto_scaled_inv_hillModeShift
      (a + b) hab)).mul (tendsto_scaled_inv_hillModeShift (a + b + c) habc)).congr fun m ↦ by
        dsimp only [denomRatio]; push_cast; ring
  filter_upwards [Metric.tendsto_nhds.mp ht (1 / 200) (by norm_num)] with m hm
  have hd : ‖denomRatio m a b c - L‖ < 1 / 200 := by simpa [Complex.dist_eq] using hm
  have htri := norm_add_le (denomRatio m a b c - L) L
  rw [sub_add_cancel] at htri; exact ⟨hd, by linarith⟩

private lemma eventually_denom_bounds : ∀ᶠ m : ℕ in atTop,
    ‖denomRatio m 1 1 1‖ ≤ 1 ∧ ‖denomRatio m (-1) (-1) (-1)‖ ≤ 1 ∧
    ‖denomRatio m 1 1 (-1)‖ ≤ 1 ∧ ‖denomRatio m (-1) (-1) 1‖ ≤ 1 ∧
    ‖denomRatio m 1 1 (-1) - -(1 / 2)‖ < 1 / 200 ∧
    ‖denomRatio m (-1) (-1) 1 - 1 / 2‖ < 1 / 200 := by
  filter_upwards [eventually_denomRatio_near 1 1 1 (by omega) (by omega) (by omega) (-(1 / 6))
      (by norm_num) (by norm_num),
    eventually_denomRatio_near (-1) (-1) (-1) (by omega) (by omega) (by omega) (1 / 6)
      (by norm_num) (by norm_num),
    eventually_denomRatio_near 1 1 (-1) (by omega) (by omega) (by omega) (-(1 / 2))
      (by norm_num) (by norm_num),
    eventually_denomRatio_near (-1) (-1) 1 (by omega) (by omega) (by omega) (1 / 2)
      (by norm_num) (by norm_num)] with m ⟨_, h1⟩ ⟨_, h4⟩ ⟨h2d, h2⟩ ⟨h3d, h3⟩
  exact ⟨h1, h4, h2, h3, h2d, h3d⟩

private lemma scaled_tsum_counterexample_split (m : ℕ) (hm : 4 ≤ 2 * m + 2)
    (g E : ℤ → ℂ) (a b : ℂ) (hg3 : g 3 = E 3) (hgm3 : g (-3) = E (-3))
    (hg1 : g 1 = a + E 1) (hgm1 : g (-1) = b + E (-1)) :
    ((4 * Real.pi ^ 2 * ((2 * m + 2 : ℕ) : ℝ)) ^ 3 : ℂ) * (∑' p : CeIdx (2 * m + 2),
      hillFourierCoeff counterexamplePotential p.1.1 *
        hillFourierCoeff counterexamplePotential p.1.2.1 *
        hillFourierCoeff counterexamplePotential p.1.2.2 * g (p.1.1 + p.1.2.1 + p.1.2.2) /
        ((hillModeShift (ceEig m) (2 * m + 2) (-p.1.1) : ℂ) *
          (hillModeShift (ceEig m) (2 * m + 2) (-(p.1.1 + p.1.2.1)) : ℂ) *
          (hillModeShift (ceEig m) (2 * m + 2) (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ))) =
      (2 - I) ^ 2 * (2 + I) * a * denomRatio m 1 1 (-1) +
      (2 + I) ^ 2 * (2 - I) * b * denomRatio m (-1) (-1) 1 + fourErrSum m E := by
  let Idx := CeIdx (2 * m + 2)
  let p₁ : Idx := ⟨(1, 1, 1), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega⟩
  let p₂ : Idx := ⟨(1, 1, -1), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega⟩
  let p₃ : Idx := ⟨(-1, -1, 1), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega⟩
  let p₄ : Idx := ⟨(-1, -1, -1), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega⟩
  let S : Finset Idx := {p₁, p₂, p₃, p₄}
  let F : Idx → ℂ := fun p ↦ hillFourierCoeff counterexamplePotential p.1.1 *
    hillFourierCoeff counterexamplePotential p.1.2.1 *
    hillFourierCoeff counterexamplePotential p.1.2.2 * g (p.1.1 + p.1.2.1 + p.1.2.2) /
    ((hillModeShift (ceEig m) (2 * m + 2) (-p.1.1) : ℂ) *
      (hillModeShift (ceEig m) (2 * m + 2) (-(p.1.1 + p.1.2.1)) : ℂ) *
      (hillModeShift (ceEig m) (2 * m + 2) (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ))
  have hcoeff {k : ℤ} (hk : hillFourierCoeff counterexamplePotential k ≠ 0) : k = 1 ∨ k = -1 := by
    rw [hillFourierCoeff_counterexamplePotential] at hk
    split_ifs at hk with h1 h2 <;> [exact Or.inl h1; exact Or.inr h2; exact (hk rfl).elim]
  have hsupp : ∀ p : Idx, p ∉ S → F p = 0 := by
    intro p hp; by_contra hne; dsimp only [F] at hne
    have h1 := hcoeff (k := p.1.1) fun h ↦ hne (by rw [h]; ring)
    have h2 := hcoeff (k := p.1.2.1) fun h ↦ hne (by rw [h]; ring)
    have h3 := hcoeff (k := p.1.2.2) fun h ↦ hne (by rw [h]; ring)
    have hmem (q0 : Idx) (h0 : p.1 = q0.1) (hqS : q0 ∈ S) : False :=
      hp (by rw [Subtype.ext h0]; exact hqS)
    rcases h1 with ha | ha <;> rcases h2 with hb | hb
    · rcases h3 with hc | hc <;> [exact hmem p₁ (Prod.ext ha (Prod.ext hb hc)) (by simp [S]);
        exact hmem p₂ (Prod.ext ha (Prod.ext hb hc)) (by simp [S])]
    · exact p.2.2.2.1 (by rw [ha, hb]; norm_num)
    · exact p.2.2.2.1 (by rw [ha, hb]; norm_num)
    · rcases h3 with hc | hc <;> [exact hmem p₃ (Prod.ext ha (Prod.ext hb hc)) (by simp [S]);
        exact hmem p₄ (Prod.ext ha (Prod.ext hb hc)) (by simp [S])]
  have hni {x : Idx} {A : Finset Idx} (h : ∀ y ∈ A, x.1 ≠ y.1) : x ∉ A := fun hx ↦ h x hx rfl
  rw [tsum_eq_sum hsupp]; change _ * (∑ p ∈ S, F p) = _
  rw [Finset.sum_insert (hni <| by simp [p₁, p₂, p₃, p₄]),
    Finset.sum_insert (hni <| by simp [p₂, p₃, p₄]),
    Finset.sum_insert (hni <| by simp [p₃, p₄]), Finset.sum_singleton]
  dsimp only [F, p₁, p₂, p₃, p₄, denomRatio, fourErrSum]
  simp only [hillFourierCoeff_counterexamplePotential]; norm_num [hg3, hgm3, hg1, hgm1]; ring

private lemma err_four_terms_norm_le {m : ℕ} {B : ℝ} {E : ℤ → ℂ} (hE : ∀ N, ‖E N‖ ≤ B)
    (h1 : ‖denomRatio m 1 1 1‖ ≤ 1) (h2 : ‖denomRatio m 1 1 (-1)‖ ≤ 1)
    (h3 : ‖denomRatio m (-1) (-1) 1‖ ≤ 1) (h4 : ‖denomRatio m (-1) (-1) (-1)‖ ≤ 1) :
    ‖fourErrSum m E‖ ≤ 108 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hE 3)
  have hsub : ‖(2 - I : ℂ)‖ ≤ 3 := (norm_sub_le (2 : ℂ) I).trans_eq (by norm_num)
  have hadd : ‖(2 + I : ℂ)‖ ≤ 3 := (norm_add_le (2 : ℂ) I).trans_eq (by norm_num)
  have hb (x y r : ℂ) (N : ℤ) (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) (hr : ‖r‖ ≤ 1) :
      ‖x ^ 2 * y * E N * r‖ ≤ 27 * B := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hxy : ‖x‖ ^ 2 * ‖y‖ ≤ 27 := (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2) hy
      (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
    exact (mul_le_mul (mul_le_mul hxy (hE N) (norm_nonneg _) (by positivity))
      hr (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h1t : ‖(2 - I) ^ 3 * E 3 * denomRatio m 1 1 1‖ ≤ 27 * B := by
    rw [show (2 - I : ℂ) ^ 3 = (2 - I) ^ 2 * (2 - I) by ring]; exact hb _ _ _ 3 hsub hsub h1
  have h2t := hb _ _ _ 1 hsub hadd h2; have h3t := hb _ _ _ (-1) hadd hsub h3
  have h4t : ‖(2 + I) ^ 3 * E (-3) * denomRatio m (-1) (-1) (-1)‖ ≤ 27 * B := by
    rw [show (2 + I : ℂ) ^ 3 = (2 + I) ^ 2 * (2 + I) by ring]; exact hb _ _ _ (-3) hadd hadd h4
  dsimp only [fourErrSum]
  refine (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_; linarith

private lemma eventually_mul_log_lt (c b : ℝ) (hb : 0 < b) : ∀ᶠ m : ℕ in atTop,
    c * ((Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) / ((2 * m + 2 : ℕ) : ℝ)) < b := by
  have hlog' : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _; rw [Real.rpow_one])
  have hdiv : Tendsto (fun m : ℕ ↦ (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) /
      ((2 * m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_div, one_div, add_zero] using
      (hlog'.comp tendsto_two_mul_add_two_atTop).add
        (tendsto_inv_atTop_zero.comp tendsto_two_mul_add_two_atTop)
  have h0 := hdiv.const_mul c; rw [mul_zero] at h0; exact h0.eventually (eventually_lt_nhds hb)

/-! ### 5. Main Refutation Theorems -/

/-- Explicit disproof of the printed positive-phase negative-mode remainder formula
using `counterexamplePotential`. -/
theorem not_lemmaitera_neg_printed_sign :
    let q := counterexamplePotential
    ¬ ∀ᶠ m : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
      ODE.IsPeriodicHillEigenpair q (ODE.hillPeriodicEig q (2 * m + 1) : ℂ) Ψ Ψ' →
      (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
      let lam := ODE.hillPeriodicEig q (2 * m + 1)
      let K := 2 * m + 2
      ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
        (hillSeriesA1Prime q lam K + hillSeriesA2Prime q lam K)) * hillProjNeg Ψ K =
        (hillFourierCoeff q (-(K : ℤ)) +
          (hillSeriesB1Prime q lam K + hillSeriesB2Prime q lam K)) * hillProjPos Ψ K +
        hillRemainderR2PrimePrinted q lam Ψ K := by
  intro q h_printed
  have hq : IntervalIntegrable q volume 0 1 := intervalIntegrable_counterexamplePotential
  let d : ℝ := Real.pi ^ 2 / 2; have hd : 0 < d := by positivity
  let Lq : ℝ := ∫ x in (0 : ℝ)..1, |q x|
  have hsmall_ev : ∀ᶠ m : ℕ in atTop,
      Lq * (8 * (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) / (d * ((2 * m + 2 : ℕ) : ℝ))) ≤ 1 / 2 :=
    (eventually_mul_log_lt (Lq * (8 / d)) (1 / 2) (by norm_num)).mono fun m hm ↦ by
      linarith [show Lq * (8 * (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) /
        (d * ((2 * m + 2 : ℕ) : ℝ))) = Lq * (8 / d) * ((Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) /
        ((2 * m + 2 : ℕ) : ℝ)) by ring]
  have hnorm_ev : ∀ᶠ m : ℕ in atTop,
      (16 * (4 * Lq) ^ 2 / d ^ 2) / ((2 * m + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
    have ht : Tendsto (fun m : ℕ ↦ (16 * (4 * Lq) ^ 2 / d ^ 2) *
        (((2 * m + 2 : ℕ) : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_pow (OfNat.ofNat_ne_zero 2), mul_zero] using
        (tendsto_const_nhds (x := 16 * (4 * Lq) ^ 2 / d ^ 2)).mul
          ((tendsto_inv_atTop_zero.comp tendsto_two_mul_add_two_atTop).pow 2)
    exact (ht.congr fun m ↦ by rw [inv_pow, ← div_eq_mul_inv]).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hrem_small : ∀ᶠ m : ℕ in atTop, 108 * (Lq * ((32 * Lq / d) *
      (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) / ((2 * m + 2 : ℕ) : ℝ))) < 1 / 2 :=
    (eventually_mul_log_lt (108 * (Lq * (32 * Lq / d))) (1 / 2) (by norm_num)).mono fun m hm ↦ by
      linarith [show 108 * (Lq * ((32 * Lq / d) * (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) /
        ((2 * m + 2 : ℕ) : ℝ))) = 108 * (Lq * (32 * Lq / d)) *
        ((Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) / ((2 * m + 2 : ℕ) : ℝ)) by ring]
  obtain ⟨m, hm_pr, hm_it, hm_sep, hm2, hsm, hnm, hrem_bd, h1, h4, h2, h3, h2d, h3d⟩ :=
    (h_printed.and ((eventually_lemmaitera_periodic hq).and
      ((eventually_nonresonant_periodic hq).and ((eventually_ge_atTop 2).and (hsmall_ev.and
        (hnorm_ev.and (hrem_small.and eventually_denom_bounds))))))).exists
  let K : ℕ := 2 * m + 2; let lam : ℝ := ceEig m
  obtain ⟨Ψ, Ψ', hΨ, hnorm, hreal⟩ := exists_real_normalized_periodic_eigenpair hq
    (ODE.hillDiscriminant_hillPeriodicEig hq (2 * m + 1))
  have htw : ODE.IsTwistedHillEigenpair q (lam : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' := by
    rwa [show (-1 : ℂ) ^ K = 1 by rw [show K = 2 * (m + 1) by omega, pow_mul]; norm_num]
  have hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
      d * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift lam K k| := hm_sep 1 (Or.inl rfl)
  let u : ℂ := hillProjPos Ψ K; let v : ℂ := hillProjNeg Ψ K
  have hv_norm : ‖v‖ = ‖u‖ := by
    rw [show v = star u from hillProjNeg_eq_star_hillProjPos_of_im_zero hreal K, norm_star]
  have hu_le : ‖u‖ ≤ 1 := by
    have hpar := norm_sq_hillProj_add_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
    have hts : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
        ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg u, sq_nonneg ‖v‖]
  have hv_le : ‖v‖ ≤ 1 := hv_norm.symm ▸ hu_le
  have hu_ge : 1 / 2 ≤ ‖u‖ := by
    have habs := abs_norm_sq_hillProj_sub_one_le hq htw hnorm (by omega) hd hΛ hsm
    have h2' : |2 * ‖u‖ ^ 2 - 1| ≤ 1 / 2 := by
      rw [show 2 * ‖u‖ ^ 2 - 1 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 1 by rw [hv_norm]; ring]
      exact habs.trans hnm
    nlinarith [norm_nonneg u, (abs_le.mp h2').1]
  let scale : ℂ := ((4 * Real.pi ^ 2 * (K : ℝ)) ^ 3 : ℂ)
  have heq_scaled : scale * hillRemainderR2PrimePrinted q lam Ψ K =
      scale * hillRemainderR2Prime q lam Ψ K := by
    have h1eq := hm_pr Ψ Ψ' hΨ hnorm; have h2eq := (hm_it 1 (Or.inl rfl) Ψ Ψ' hΨ).2
    rw [show hillRemainderR2PrimePrinted q lam Ψ K = hillRemainderR2Prime q lam Ψ K by
      linear_combination -h1eq + h2eq]
  have hrem_bound (N : ℤ) :
      ‖hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x) (ODE.hillHalfMode N)‖ ≤
        Lq * ((32 * Lq / d) * (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) / ((2 * m + 2 : ℕ) : ℝ)) := by
    rw [hillInner_apply]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    rw [show (∫ x in (0 : ℝ)..1, ‖(q x : ℂ) * hillEigenRemainder Ψ K x *
          star (ODE.hillHalfMode N x)‖) = ∫ x in (0 : ℝ)..1, |q x| * ‖hillEigenRemainder Ψ K x‖
        from intervalIntegral.integral_congr (E := ℝ) fun x _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
            ODE.norm_hillHalfMode, mul_one] ]
    rw [show Lq * ((32 * Lq / d) * (Real.log ((2 * m + 2 : ℕ) : ℝ) + 1) /
        ((2 * m + 2 : ℕ) : ℝ)) = (∫ x in (0 : ℝ)..1, |q x|) * _ from rfl,
      ← intervalIntegral.integral_mul_const]
    have hrc := continuousOn_hillEigenRemainder_local hΨ.isHillSolOn.continuousOn K
    exact intervalIntegral.integral_mono_on zero_le_one
      (hq.abs.mul_continuousOn (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hrc.norm))
      (hq.abs.mul_const _) fun x hx ↦ mul_le_mul_of_nonneg_left
        (norm_hillEigenRemainder_le hq htw hnorm (by omega) hd hΛ hsm x hx) (abs_nonneg _)
  let Eneg : ℤ → ℂ := fun s ↦ hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x)
    (ODE.hillHalfMode (-((K : ℤ) + 2 * s)))
  let Epos : ℤ → ℂ := fun s ↦ hillInner (fun x ↦ (q x : ℂ) * hillEigenRemainder Ψ K x)
    (ODE.hillHalfMode ((K : ℤ) + 2 * s))
  have hc_sq_5 : (2 - I : ℂ) * (2 + I) = 5 := by linear_combination -I_sq
  obtain ⟨⟨hn3, hnm3, hn1, hnm1⟩, ⟨hp3, hpm3, hp1, hpm1⟩⟩ :=
    hillInner_ce_quad hΨ.isHillSolOn.continuousOn (K := K) (by omega)
  have htrue_decomp : scale * hillRemainderR2Prime q lam Ψ K =
      25 * v * (denomRatio m 1 1 (-1) + denomRatio m (-1) (-1) 1) + fourErrSum m Eneg := by
    rw [hillRemainderR2Prime_def]; dsimp only [q, lam, K, scale]
    rw [scaled_tsum_counterexample_split m (by omega) (fun s ↦
        hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x)
          (ODE.hillHalfMode (-((2 * m + 2 : ℕ) + 2 * s)))) Eneg (v * (2 + I)) (v * (2 - I))
      hn3 hnm3 hn1 hnm1]
    have hc1 : (2 - I : ℂ) ^ 2 * (2 + I) * (2 + I) = 25 := by
      rw [show (2 - I : ℂ) ^ 2 * (2 + I) * (2 + I) = ((2 - I) * (2 + I)) ^ 2 by ring, hc_sq_5]
      norm_num
    rw [show (2 - I) ^ 2 * (2 + I) * (v * (2 + I)) = 25 * v by linear_combination v * hc1,
      show (2 + I) ^ 2 * (2 - I) * (v * (2 - I)) = 25 * v by linear_combination v * hc1]; ring
  have hprinted_decomp : scale * hillRemainderR2PrimePrinted q lam Ψ K - (20 * I) * u =
      ((15 - 20 * I) * u * (denomRatio m 1 1 (-1) - -(1 / 2)) +
       (15 + 20 * I) * u * (denomRatio m (-1) (-1) 1 - 1 / 2)) + fourErrSum m Epos := by
    rw [hillRemainderR2PrimePrinted_def]; dsimp only [q, lam, K, scale]
    rw [scaled_tsum_counterexample_split m (by omega) (fun s ↦
        hillInner (fun x ↦ (counterexamplePotential x : ℂ) * Ψ x)
          (ODE.hillHalfMode ((2 * m + 2 : ℕ) + 2 * s))) Epos (u * (2 - I)) (u * (2 + I))
      hp3 hpm3 hp1 hpm1]
    have h15m : (2 - I : ℂ) ^ 2 * (2 + I) * (2 - I) = 15 - 20 * I := by
      linear_combination (2 - I) ^ 2 * hc_sq_5 + 5 * I_sq
    have h15p : (2 + I : ℂ) ^ 2 * (2 - I) * (2 + I) = 15 + 20 * I := by
      linear_combination (2 + I) ^ 2 * hc_sq_5 + 5 * I_sq
    linear_combination (denomRatio m 1 1 (-1) * u) * h15m + (denomRatio m (-1) (-1) 1 * u) * h15p
  have htrue_lt : ‖scale * hillRemainderR2Prime q lam Ψ K‖ < 1 := by
    have hbd : ‖denomRatio m 1 1 (-1) + denomRatio m (-1) (-1) 1‖ ≤ 1 / 100 := by
      rw [show denomRatio m 1 1 (-1) + denomRatio m (-1) (-1) 1 =
        (denomRatio m 1 1 (-1) - -(1 / 2)) + (denomRatio m (-1) (-1) 1 - 1 / 2) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    have hmain : ‖25 * v * (denomRatio m 1 1 (-1) + denomRatio m (-1) (-1) 1)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hv_le (by norm_num)) hbd (norm_nonneg _)
        (by norm_num)).trans_eq (by norm_num)
    rw [htrue_decomp]; exact (norm_add_le _ _).trans_lt (by
      linarith [err_four_terms_norm_le (E := Eneg) (fun N ↦ hrem_bound _) h1 h2 h3 h4])
  have hpr_diff_lt : ‖scale * hillRemainderR2PrimePrinted q lam Ψ K - (20 * I) * u‖ < 1 := by
    have hb (z d0 : ℂ) (hz : ‖z‖ ≤ 35) (hd0 : ‖d0‖ < 1 / 200) : ‖z * u * d0‖ ≤ 7 / 40 := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hz hu_le (norm_nonneg _) (by positivity)) hd0.le
        (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
    have hmain : ‖(15 - 20 * I) * u * (denomRatio m 1 1 (-1) - -(1 / 2)) +
        (15 + 20 * I) * u * (denomRatio m (-1) (-1) 1 - 1 / 2)‖ ≤ 7 / 20 :=
      (norm_add_le _ _).trans <| (add_le_add
        (hb _ _ ((norm_sub_le (15 : ℂ) (20 * I)).trans_eq (by simp; norm_num)) h2d)
        (hb _ _ ((norm_add_le (15 : ℂ) (20 * I)).trans_eq (by simp; norm_num)) h3d)).trans_eq
        (by norm_num)
    rw [hprinted_decomp]; exact (norm_add_le _ _).trans_lt (by
      linarith [err_four_terms_norm_le (E := Epos) (fun N ↦ hrem_bound _) h1 h2 h3 h4])
  have h20u : 10 ≤ ‖(20 * I) * u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; linarith
  have hpr_gt : 9 < ‖scale * hillRemainderR2PrimePrinted q lam Ψ K‖ := by
    have htri := norm_add_le (scale * hillRemainderR2PrimePrinted q lam Ψ K)
      ((20 * I) * u - scale * hillRemainderR2PrimePrinted q lam Ψ K)
    rw [add_sub_cancel, norm_sub_rev] at htri; linarith
  rw [heq_scaled] at hpr_gt; linarith

/-- Existence of a smooth `1`-periodic mean-zero potential refuting the printed positive-phase
negative-mode third-order remainder formula. -/
theorem exists_potential_not_lemmaitera_neg_printed_sign :
    ∃ q : ℝ → ℝ, Function.Periodic q 1 ∧ IntervalIntegrable q volume 0 1 ∧
      hillFourierCoeff q 0 = 0 ∧
      ¬ ∀ᶠ m : ℕ in atTop, ∀ Ψ Ψ' : ℝ → ℂ,
        ODE.IsPeriodicHillEigenpair q (ODE.hillPeriodicEig q (2 * m + 1) : ℂ) Ψ Ψ' →
        (∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) →
        let lam := ODE.hillPeriodicEig q (2 * m + 1)
        let K := 2 * m + 2
        ((hillModeShift lam K 0 : ℂ) - hillFourierCoeff q 0 -
          (hillSeriesA1Prime q lam K + hillSeriesA2Prime q lam K)) * hillProjNeg Ψ K =
          (hillFourierCoeff q (-(K : ℤ)) +
            (hillSeriesB1Prime q lam K + hillSeriesB2Prime q lam K)) * hillProjPos Ψ K +
          ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧
              p.1 + p.2.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧
              p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
            hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 *
              hillFourierCoeff q p.1.2.2 *
              hillInner (fun x ↦ (q x : ℂ) * Ψ x)
                (ODE.hillHalfMode ((K : ℤ) + 2 * (p.1.1 + p.1.2.1 + p.1.2.2))) /
              ((hillModeShift lam K (-p.1.1) : ℂ) *
                (hillModeShift lam K (-(p.1.1 + p.1.2.1)) : ℂ) *
                (hillModeShift lam K (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ)) := by
  refine ⟨counterexamplePotential, periodic_counterexamplePotential,
    intervalIntegrable_counterexamplePotential, hillFourierCoeff_counterexamplePotential_zero, ?_⟩
  simpa only [hillRemainderR2PrimePrinted_def] using not_lemmaitera_neg_printed_sign

end Papers.arxiv_1504_06547

end
