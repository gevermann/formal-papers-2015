module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Potential Regularity and Fourier Estimates for Hill's Operator

This module develops the Fourier-analytic and regularity prerequisites on `[0, 1]` for Alp Arslan
Kıraç, *Some inverse problems associated with Hill operator* (`arXiv:1504.06547v1`, public domain),
under standard Lean axioms:

1. **Fourier coefficients on `[0, 1]`** (`hillFourierCoeff`): definition via `fourierCoeffOn`,
   integral representation, conjugate symmetry `c_{-n} = star c_n`, `L¹` bound, and constant-shift
   behavior.
2. **Riemann–Lebesgue lemmas on `[0, 1]`**: continuous-frequency decay for `cexp (±I s t)`,
   `cos (s t)`, `sin (s t)`, discrete-frequency decay of `hillFourierCoeff q n`, and the
   two-dimensional triangular integral decay needed for eigenvalue asymptotics.
3. **Hochstadt's Lemma 5**: `H¹`-type Fourier decay `∑ n² ‖c_n‖² < ∞` yields a `1`-periodic
   absolutely continuous representative `qReg` with square-integrable derivative agreeing a.e.
   with `q`, together with `O(log n / n²)` summability and `o(|n|⁻¹)` decay for periodic `AC`
   potentials.

## Main declarations

* `Papers.arxiv_1504_06547.hillFourierCoeff`, `Papers.arxiv_1504_06547.hillFourierCoeff_neg`,
  `Papers.arxiv_1504_06547.norm_hillFourierCoeff_le`,
  `Papers.arxiv_1504_06547.hillFourierCoeff_sub_const`.
* `Papers.arxiv_1504_06547.tendsto_integral_Icc_mul_cexp_atTop`,
  `Papers.arxiv_1504_06547.tendsto_integral_Icc_mul_cexp_neg_atTop`,
  `Papers.arxiv_1504_06547.tendsto_integral_Icc_mul_cos_atTop`,
  `Papers.arxiv_1504_06547.tendsto_integral_Icc_mul_sin_atTop`,
  `Papers.arxiv_1504_06547.tendsto_hillFourierCoeff_cocompact`,
  `Papers.arxiv_1504_06547.tendsto_integral_triangle_mul_cos_atTop`.
* `Papers.arxiv_1504_06547.exists_ac_periodic_of_summable_mul_sq`,
  `Papers.arxiv_1504_06547.summable_mul_sq_of_isBigO_log_div_sq`,
  `Papers.arxiv_1504_06547.summable_mul_sq_of_isBigO_inv_sq`,
  `Papers.arxiv_1504_06547.tendsto_mul_norm_hillFourierCoeff_cocompact_of_ac`,
  `Papers.arxiv_1504_06547.isLittleO_inv_hillFourierCoeff_of_ac`.

## Source correspondence

Corresponds to the Fourier-analytic and regularity prerequisites in
`main.tex` (`arXiv:1504.06547v1`, (1.3), Theorem 1.1).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Fourier Coefficients on `[0, 1]` -/

/-- The `n`-th Fourier coefficient of a real potential `q` on `[0, 1]`, normalized as
`∫₀¹ e^{-2π i n x} q(x) dx`. -/
@[expose]
noncomputable def hillFourierCoeff (q : ℝ → ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun x ↦ (q x : ℂ)) n

theorem hillFourierCoeff_def (q : ℝ → ℝ) (n : ℤ) :
    hillFourierCoeff q n = fourierCoeffOn zero_lt_one (fun x ↦ (q x : ℂ)) n :=
  rfl

@[simp]
theorem hillFourierCoeff_eq_integral (q : ℝ → ℝ) (n : ℤ) :
    hillFourierCoeff q n =
      ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * π * I * n * x)) * q x := by
  rw [hillFourierCoeff_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  push_cast
  ring_nf

theorem hillFourierCoeff_eq_integral_neg_mul (q : ℝ → ℝ) (n : ℤ) :
    hillFourierCoeff q n =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * n * x) * q x := by
  rw [hillFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [neg_mul]

theorem hillFourierCoeff_zero_eq_integral (q : ℝ → ℝ) :
    hillFourierCoeff q 0 = ∫ x in (0 : ℝ)..1, (q x : ℂ) := by
  simp

/-- Conjugate symmetry of Fourier coefficients for a real-valued potential. -/
theorem hillFourierCoeff_neg (q : ℝ → ℝ) (n : ℤ) :
    hillFourierCoeff q (-n) = star (hillFourierCoeff q n) := by
  rw [hillFourierCoeff_eq_integral, hillFourierCoeff_eq_integral, star_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Complex.conj_ofNat, map_intCast, Int.cast_neg]
  congr 2
  ring_nf

theorem norm_hillFourierCoeff_neg (q : ℝ → ℝ) (n : ℤ) :
    ‖hillFourierCoeff q (-n)‖ = ‖hillFourierCoeff q n‖ := by
  rw [hillFourierCoeff_neg, norm_star]

/-- Uniform `L¹` bound on the Fourier coefficients of `q` over `[0, 1]`. -/
theorem norm_hillFourierCoeff_le (q : ℝ → ℝ) (n : ℤ) :
    ‖hillFourierCoeff q n‖ ≤ ∫ x in (0 : ℝ)..1, |q x| := by
  rw [hillFourierCoeff_eq_integral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hre : (-(2 * (π : ℂ) * I * n * x)).re = 0 := by
    norm_cast
    simp
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

private lemma intervalIntegrable_ofReal {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) :
    IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

theorem hillFourierCoeff_sub_const_zero {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) : hillFourierCoeff (fun x ↦ q x - c) 0 = hillFourierCoeff q 0 - c := by
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (c : ℂ)) volume 0 1 := intervalIntegrable_const
  have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one (intervalIntegrable_ofReal hq) hc 0
  have hfc : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (c : ℂ)) 0 = c := by
    simpa using TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one (c : ℂ) 0 0 0
  rw [hillFourierCoeff_def, hillFourierCoeff_def]
  rw [show (fun x ↦ ((q x - c : ℝ) : ℂ)) = fun x ↦ (q x : ℂ) - (c : ℂ) from by
    ext x; push_cast; rfl]
  rw [hsub, hfc]

theorem hillFourierCoeff_sub_const_of_ne_zero {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) {n : ℤ} (hn : n ≠ 0) :
    hillFourierCoeff (fun x ↦ q x - c) n = hillFourierCoeff q n := by
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (c : ℂ)) volume 0 1 := intervalIntegrable_const
  have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one (intervalIntegrable_ofReal hq) hc n
  have hfc : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (c : ℂ)) n = 0 := by
    simpa [hn] using TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one (c : ℂ) 0 0 n
  rw [hillFourierCoeff_def, hillFourierCoeff_def]
  rw [show (fun x ↦ ((q x - c : ℝ) : ℂ)) = fun x ↦ (q x : ℂ) - (c : ℂ) from by
    ext x; push_cast; rfl]
  rw [hsub, hfc, sub_zero]

/-- Shifting a potential by a real constant `c` shifts only its zeroth Fourier coefficient. -/
theorem hillFourierCoeff_sub_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) (n : ℤ) :
    hillFourierCoeff (fun x ↦ q x - c) n =
      if n = 0 then hillFourierCoeff q 0 - c else hillFourierCoeff q n := by
  split_ifs with hn
  · subst hn; exact hillFourierCoeff_sub_const_zero hq c
  · exact hillFourierCoeff_sub_const_of_ne_zero hq c hn

/-! ### 2. Riemann–Lebesgue Lemmas on `[0, 1]` -/

private theorem tendsto_cocompact_comp_continuous {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {l : Filter ι} {φ : X → Y} (hφ : Continuous φ) {f : ι → X}
    (hf : Tendsto (φ ∘ f) l (cocompact Y)) :
    Tendsto f l (cocompact X) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  have hKc : IsCompact (φ '' K) := hK.image hφ
  filter_upwards [(hasBasis_cocompact.tendsto_right_iff.1 hf) (φ '' K) hKc] with i hi
  exact fun hmem ↦ hi ⟨f i, hmem, rfl⟩

private theorem tendsto_intervalIntegral_mul_cexp_cocompact {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun s : ℝ ↦ ∫ t in a..b, f t * Complex.exp (I * s * t)) (cocompact ℝ) (𝓝 0) := by
  have _ := hf
  let g : ℝ → ℂ := (Ioc a b).indicator f
  have hrl := Real.tendsto_integral_exp_smul_cocompact g
  have hscale : Tendsto (fun s : ℝ ↦ -s / (2 * π)) (cocompact ℝ) (cocompact ℝ) := by
    have hmul : Continuous (fun w : ℝ ↦ (-2 * π) * w) := continuous_const.mul continuous_id
    refine tendsto_cocompact_comp_continuous hmul ?_
    refine (tendsto_id : Tendsto id (cocompact ℝ) (cocompact ℝ)).congr fun s ↦ ?_
    dsimp [Function.comp_apply]
    field_simp
  refine (hrl.comp hscale).congr fun s ↦ ?_
  rw [Function.comp_apply, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc a b
  · simp only [g, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm (Complex.exp _) (f t)]
    congr 2
    push_cast
    field_simp
  · simp [g, indicator_of_notMem ht]

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `exp (I s t)`. -/
theorem tendsto_integral_Icc_mul_cexp_atTop {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, f t * Complex.exp (I * s * t)) atTop (𝓝 0) :=
  (tendsto_intervalIntegral_mul_cexp_cocompact zero_le_one hf).mono_left atTop_le_cocompact

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `exp (-I s t)`. -/
theorem tendsto_integral_Icc_mul_cexp_neg_atTop {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, f t * Complex.exp (-I * s * t)) atTop (𝓝 0) := by
  have h := (tendsto_intervalIntegral_mul_cexp_cocompact zero_le_one hf).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr fun s ↦ ?_
  rw [Function.comp_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2
  simp [neg_mul]

private lemma intervalIntegrable_mul_cexp {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (c : ℂ) :
    IntervalIntegrable (fun t ↦ f t * Complex.exp (c * t)) volume a b := by
  refine hf.mul_continuousOn ?_
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `cos (s t)` with complex
integrand. -/
theorem tendsto_integral_Icc_mul_cos_atTop {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, f t * Real.cos (s * t)) atTop (𝓝 0) := by
  have hsum := ((tendsto_integral_Icc_mul_cexp_atTop hf).add
    (tendsto_integral_Icc_mul_cexp_neg_atTop hf)).const_mul (1 / 2 : ℂ)
  simp only [add_zero, mul_zero] at hsum
  refine hsum.congr fun s ↦ ?_
  rw [← intervalIntegral.integral_add (intervalIntegrable_mul_cexp hf _)
    (intervalIntegrable_mul_cexp hf _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.exp (I * (s : ℂ) * t) = Complex.exp (↑(s * t) * I) := by
    push_cast; congr 1; ring
  have h2 : Complex.exp (-I * (s : ℂ) * t) = Complex.exp (-↑(s * t) * I) := by
    push_cast; congr 1; ring
  rw [← h1, ← h2]
  ring

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `sin (s t)` with complex
integrand. -/
theorem tendsto_integral_Icc_mul_sin_atTop {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, f t * Real.sin (s * t)) atTop (𝓝 0) := by
  have hsub := ((tendsto_integral_Icc_mul_cexp_neg_atTop hf).sub
    (tendsto_integral_Icc_mul_cexp_atTop hf)).const_mul (I / 2 : ℂ)
  simp only [sub_self, mul_zero] at hsub
  refine hsub.congr fun s ↦ ?_
  rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_cexp hf _)
    (intervalIntegrable_mul_cexp hf _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Complex.exp (I * (s : ℂ) * t) = Complex.exp (↑(s * t) * I) := by
    push_cast; congr 1; ring
  have h2 : Complex.exp (-I * (s : ℂ) * t) = Complex.exp (-↑(s * t) * I) := by
    push_cast; congr 1; ring
  rw [← h1, ← h2]
  ring

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `cos (s t)` with real
integrand. -/
theorem tendsto_integral_Icc_real_mul_cos_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.cos (s * t)) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp
    (tendsto_integral_Icc_mul_cos_atTop (intervalIntegrable_ofReal hq))
  simp only [Complex.zero_re] at h
  refine h.congr fun s ↦ ?_
  have heq : (fun t ↦ (q t : ℂ) * Real.cos (s * t)) =
      fun t ↦ ((q t * Real.cos (s * t) : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [Function.comp_apply, heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- Continuous-frequency Riemann–Lebesgue lemma on `[0, 1]` for `sin (s t)` with real
integrand. -/
theorem tendsto_integral_Icc_real_mul_sin_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, q t * Real.sin (s * t)) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp
    (tendsto_integral_Icc_mul_sin_atTop (intervalIntegrable_ofReal hq))
  simp only [Complex.zero_re] at h
  refine h.congr fun s ↦ ?_
  have heq : (fun t ↦ (q t : ℂ) * Real.sin (s * t)) =
      fun t ↦ ((q t * Real.sin (s * t) : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [Function.comp_apply, heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- Discrete-frequency Riemann–Lebesgue lemma for `hillFourierCoeff q n` along `cocompact ℤ`. -/
theorem tendsto_hillFourierCoeff_cocompact {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun n : ℤ ↦ hillFourierCoeff q n) (cocompact ℤ) (𝓝 0) := by
  have hcast : Tendsto (fun n : ℤ ↦ -(2 * π * (n : ℝ))) (cocompact ℤ) (cocompact ℝ) := by
    have h1 : Tendsto (Int.cast : ℤ → ℝ) (cocompact ℤ) (cocompact ℝ) := by
      rw [cocompact_eq_cofinite]
      exact Int.tendsto_coe_cofinite
    have hmul : Continuous (fun x : ℝ ↦ -(2 * π)⁻¹ * x) := continuous_const.mul continuous_id
    refine tendsto_cocompact_comp_continuous hmul ?_
    refine h1.congr fun n ↦ ?_
    dsimp [Function.comp_apply]
    field_simp
  have h := (tendsto_intervalIntegral_mul_cexp_cocompact zero_le_one
    (intervalIntegrable_ofReal hq)).comp hcast
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, hillFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_comm (q x : ℂ) _]
  congr 2
  push_cast
  ring

theorem tendsto_hillFourierCoeff_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun n : ℕ ↦ hillFourierCoeff q n) atTop (𝓝 0) :=
  (tendsto_hillFourierCoeff_cocompact hq).comp
    (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)

private lemma integrable_triangle_phase {F : ℝ × ℝ → ℂ} (hFi : Integrable F volume) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F p * Complex.exp (I * s * (1 - 2 * p.1 + 2 * p.2)))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  have heq : (fun p : ℝ × ℝ ↦ F p * Complex.exp (I * s * (1 - 2 * p.1 + 2 * p.2))) =
      fun p : ℝ × ℝ ↦ Complex.exp (I * s * (1 - 2 * p.1 + 2 * p.2)) * F p := by
    ext p; ring
  rw [heq]
  refine hFi.bdd_mul (c := 1) ?_ (.of_forall fun p ↦ ?_)
  · exact (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).aestronglyMeasurable
  · have hre : (I * (s : ℂ) * (1 - 2 * p.1 + 2 * p.2)).re = 0 := by norm_cast; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integral_triangle_phase_eq {q : ℝ → ℝ} (s : ℝ) :
    let S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
    let F : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((q p.1 * q p.2 : ℝ) : ℂ)
    let G : ℝ × ℝ → ℂ := fun p ↦ F p * Complex.exp (I * s * (1 - 2 * p.1 + 2 * p.2))
    (∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ u : ℝ, G (t, u)) = ∫ u in (0 : ℝ)..t,
        ((q t * q u : ℝ) : ℂ) * Complex.exp (I * s * (1 - 2 * t + 2 * u))) ∧
    (∀ t ∉ Ioc (0 : ℝ) 1, (∫ u : ℝ, G (t, u)) = 0) := by
  intro S F G
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [intervalIntegral.integral_of_le ht.1.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc 0 t)
      fun u hu ↦ ?_).symm.trans (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
    · have hmem : (t, u) ∉ S := fun h ↦ hu ⟨h.1.2.1, h.2⟩
      simp [G, F, indicator_of_notMem hmem]
    · have hmem : (t, u) ∈ S := ⟨⟨ht, hu.1, hu.2.trans ht.2⟩, hu.2⟩
      simp [G, F, indicator_of_mem hmem]
  · have h0 : (fun u ↦ G (t, u)) = 0 := by
      ext u
      have hmem : (t, u) ∉ S := fun h ↦ ht h.1.1
      simp [G, F, indicator_of_notMem hmem]
    simp [h0]

/-- Two-dimensional Riemann–Lebesgue lemma on the triangle `0 ≤ u ≤ t ≤ 1`, used in the
eigenvalue asymptotic formula. -/
theorem tendsto_integral_triangle_mul_cos_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..t, q t * q u * Real.cos (s * (1 - 2 * t + 2 * u))) atTop (𝓝 0) := by
  let S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1 ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_snd measurable_fst)
  let F : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((q p.1 * q p.2 : ℝ) : ℂ)
  have hqIoc : IntegrableOn q (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hq
  have hFi : Integrable F volume := by
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (Ioc 0 1 ×ˢ Ioc 0 1) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hqIoc.mul_prod hqIoc
    exact (integrable_indicator_iff hSm).2
      (Complex.ofRealCLM.integrable_comp (hprod.mono_set inter_subset_left))
  let Fpi : (Fin 2 → ℝ) → ℂ := fun x ↦ F (MeasurableEquiv.finTwoArrow x)
  let D : StrongDual ℝ (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let w : ℝ → StrongDual ℝ (Fin 2 → ℝ) := fun s ↦ (s / π) • D
  have hw : Tendsto w atTop (cocompact (StrongDual ℝ (Fin 2 → ℝ))) := by
    let φ : StrongDual ℝ (Fin 2 → ℝ) → ℝ := fun L ↦ L (Pi.single (0 : Fin 2) (1 : ℝ))
    have hφ : Continuous φ :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)).continuous
    refine tendsto_cocompact_comp_continuous hφ ?_
    have hlim : Tendsto (fun s : ℝ ↦ s / π) atTop (cocompact ℝ) :=
      (tendsto_id.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact
    refine hlim.congr fun s ↦ ?_
    simp [φ, w, D]
  have hrl := (tendsto_integral_exp_smul_cocompact Fpi (volume : Measure (Fin 2 → ℝ))).comp hw
  have hnorm : Tendsto (fun s : ℝ ↦
      ‖∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t,
        ((q t * q u : ℝ) : ℂ) * Complex.exp (I * s * (1 - 2 * t + 2 * u))‖) atTop (𝓝 0) := by
    have hnorm0 := (continuous_norm.tendsto 0).comp hrl
    rw [norm_zero] at hnorm0
    refine hnorm0.congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    have hmul : ‖Complex.exp (I * s) *
        ∫ x : Fin 2 → ℝ, Real.fourierChar (-(w s x)) • Fpi x‖ =
        ‖∫ x : Fin 2 → ℝ, Real.fourierChar (-(w s x)) • Fpi x‖ := by
      have hre : (I * (s : ℂ)).re = 0 := by simp
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
    rw [← hmul, ← integral_const_mul]
    congr 1
    let G : ℝ × ℝ → ℂ := fun p ↦ F p * Complex.exp (I * s * (1 - 2 * p.1 + 2 * p.2))
    have hGi := integrable_triangle_phase hFi s
    have heq_pi : (fun x : Fin 2 → ℝ ↦
        Complex.exp (I * s) * (Real.fourierChar (-(w s x)) • Fpi x)) =
        fun x ↦ G (MeasurableEquiv.finTwoArrow x) := by
      ext x
      simp only [G, Fpi, MeasurableEquiv.finTwoArrow_apply, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, w, D, smul_apply,
        sub_apply, ContinuousLinearMap.proj_apply]
      rw [← mul_assoc, ← Complex.exp_add, mul_comm _ (F (x 0, x 1))]
      congr 2
      push_cast
      field_simp
      ring
    obtain ⟨h_in, h_out⟩ := integral_triangle_phase_eq (q := q) s
    rw [heq_pi, (volume_preserving_finTwoArrow ℝ).integral_comp' G, Measure.volume_eq_prod,
      MeasureTheory.integral_prod G hGi, intervalIntegral.integral_of_le zero_le_one]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc 0 1)
      h_out).symm.trans (setIntegral_congr_fun measurableSet_Ioc h_in)
  have hc : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..t, ((q t * q u : ℝ) : ℂ) * Complex.exp (I * s * (1 - 2 * t + 2 * u)))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have hre := (Complex.continuous_re.tendsto 0).comp hc
  simp only [Complex.zero_re] at hre
  refine hre.congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  have hGi := integrable_triangle_phase hFi s
  obtain ⟨h_in, _⟩ := integral_triangle_phase_eq (q := q) s
  have houter : IntervalIntegrable (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t,
      ((q t * q u : ℝ) : ℂ) * Complex.exp (I * s * (1 - 2 * t + 2 * u))) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    exact hGi.integral_prod_left.integrableOn.congr_fun h_in measurableSet_Ioc
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm houter]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hinner : IntervalIntegrable (fun u : ℝ ↦
      ((q t * q u : ℝ) : ℂ) * Complex.exp (I * s * (1 - 2 * t + 2 * u))) volume 0 t := by
    have hqu : IntervalIntegrable (fun u ↦ ((q t * q u : ℝ) : ℂ)) volume 0 t := by
      simpa [Complex.ofReal_mul] using (intervalIntegrable_ofReal
        (hq.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)))).const_mul (q t : ℂ)
    exact hqu.mul_continuousOn (by fun_prop)
  rw [← Complex.reCLM.intervalIntegral_comp_comm hinner]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have harg : (I * (s : ℂ) * (1 - 2 * t + 2 * u)) = ((s * (1 - 2 * t + 2 * u) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one]
  ring

/-! ### 3. Hochstadt's Lemma 5: `H¹` Regularity from Fourier Decay -/

private lemma integrable_lift_haarAddCircle {q : ℝ → ℝ} (hp : Function.Periodic q 1)
    (hi : IntervalIntegrable q volume 0 1) :
    Integrable (fun x : AddCircle (1 : ℝ) ↦ (hp.lift x : ℂ)) AddCircle.haarAddCircle := by
  have heq : (fun x : AddCircle (1 : ℝ) ↦ (hp.lift x : ℂ)) =
      AddCircle.liftIoc 1 0 (fun x ↦ (q x : ℂ)) := by
    ext x
    have hcoe : ((AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) : AddCircle (1 : ℝ)) = x := by simp
    change (hp.lift x : ℂ) = (q (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) : ℂ)
    nth_rw 1 [← hcoe]
    rw [Function.Periodic.lift_coe]
  rw [heq]
  have hIoc : IntegrableOn (fun x ↦ (q x : ℂ)) (Ioc 0 (0 + 1)) := by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_ofReal hi)
  exact memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 hIoc).memLp_liftIoc.haarAddCircle

/-- Two `1`-periodic interval-integrable real functions with identical Fourier coefficients on
`[0, 1]` agree almost everywhere on `ℝ`. -/
theorem ae_eq_of_forall_hillFourierCoeff_eq {q₁ q₂ : ℝ → ℝ}
    (hp₁ : Function.Periodic q₁ 1) (hi₁ : IntervalIntegrable q₁ volume 0 1)
    (hp₂ : Function.Periodic q₂ 1) (hi₂ : IntervalIntegrable q₂ volume 0 1)
    (hcoeff : ∀ n : ℤ, hillFourierCoeff q₁ n = hillFourierCoeff q₂ n) :
    q₁ =ᵐ[volume] q₂ := by
  let f₁ : AddCircle (1 : ℝ) → ℂ := fun x ↦ (hp₁.lift x : ℂ)
  let f₂ : AddCircle (1 : ℝ) → ℂ := fun x ↦ (hp₂.lift x : ℂ)
  have hf_coeff (q : ℝ → ℝ) (hp : Function.Periodic q 1) (n : ℤ) :
      fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (hp.lift x : ℂ)) n = hillFourierCoeff q n := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 _ n]
    simp only [zero_add, Function.Periodic.lift_coe, hillFourierCoeff_def]
  have hae_circle : f₁ =ᵐ[AddCircle.haarAddCircle] f₂ :=
    (integrable_lift_haarAddCircle hp₁ hi₁).ae_eq_of_forall_fourierCoeff_eq
      (integrable_lift_haarAddCircle hp₂ hi₂) fun n ↦ by
        rw [hf_coeff q₁ hp₁ n, hf_coeff q₂ hp₂ n, hcoeff n]
  have hae_Ioc : q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add] at hmp
    have hae_vol : f₁ =ᵐ[(volume : Measure (AddCircle (1 : ℝ)))] f₂ := by
      simpa [AddCircle.volume_eq_smul_haarAddCircle] using hae_circle
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_vol] with x hx
    simp only [f₁, f₂, Function.Periodic.lift_coe, Complex.ofReal_inj] at hx
    exact hx
  change volume {x : ℝ | ¬q₁ x = q₂ x} = 0
  have hcov : {x : ℝ | ¬q₁ x = q₂ x} ⊆
      ⋃ k : ℤ, {x ∈ Ioc (k : ℝ) ((k : ℝ) + 1) | ¬q₁ x = q₂ x} := by
    intro x hx
    refine mem_iUnion.2 ⟨⌈x⌉ - 1, ⟨⟨?_, ?_⟩, hx⟩⟩
    · have : (⌈x⌉ : ℝ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
      exact_mod_cast this
    · have : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
      push_cast
      linarith
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  have hper_z (q : ℝ → ℝ) (hp : Function.Periodic q 1) (m : ℤ) (x : ℝ) : q (x + m) = q x := by
    simpa [zsmul_eq_mul] using hp.zsmul m x
  have hshift : {x ∈ Ioc (k : ℝ) ((k : ℝ) + 1) | ¬q₁ x = q₂ x} =
      (fun x : ℝ ↦ x + (-k : ℝ)) ⁻¹' {y ∈ Ioc (0 : ℝ) 1 | ¬q₁ y = q₂ y} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioc]
    have hq1 : q₁ (x + -(k : ℝ)) = q₁ x := by simpa using hper_z q₁ hp₁ (-k) x
    have hq2 : q₂ (x + -(k : ℝ)) = q₂ x := by simpa using hper_z q₂ hp₂ (-k) x
    rw [hq1, hq2]
    constructor <;> rintro ⟨⟨h1, h2⟩, hne⟩ <;> refine ⟨⟨by linarith, by linarith⟩, hne⟩
  rw [hshift, measure_preimage_add_right]
  have hae_set : (volume.restrict (Ioc (0 : ℝ) 1)) {a | ¬q₁ a = q₂ a} = 0 := ae_iff.1 hae_Ioc
  have hae_set' : volume ({a | ¬q₁ a = q₂ a} ∩ Ioc (0 : ℝ) 1) = 0 := by
    rwa [Measure.restrict_apply₀ (NullMeasurableSet.of_null hae_set)] at hae_set
  convert hae_set' using 2
  ext y
  simp [mem_Ioc, and_comm]

theorem ae_eq_Icc_of_forall_hillFourierCoeff_eq {q₁ q₂ : ℝ → ℝ}
    (hp₁ : Function.Periodic q₁ 1) (hi₁ : IntervalIntegrable q₁ volume 0 1)
    (hp₂ : Function.Periodic q₂ 1) (hi₂ : IntervalIntegrable q₂ volume 0 1)
    (hcoeff : ∀ n : ℤ, hillFourierCoeff q₁ n = hillFourierCoeff q₂ n) :
    q₁ =ᵐ[volume.restrict (Icc 0 1)] q₂ :=
  ae_restrict_of_ae (ae_eq_of_forall_hillFourierCoeff_eq hp₁ hi₁ hp₂ hi₂ hcoeff)

private lemma exists_complex_ac_periodic_of_summable {c : ℤ → ℂ}
    (hs : Summable (fun n : ℤ ↦ ((n : ℝ) * ‖c n‖) ^ 2)) :
    ∃ (Q : ℝ → ℂ) (g : ℝ → ℂ), Function.Periodic Q 1 ∧ Continuous Q ∧
      AbsolutelyContinuousOnInterval Q 0 1 ∧ MemLp g 2 (volume.restrict (Ioc 0 1)) ∧
      (∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt Q (g t) t) ∧
      ∀ n : ℤ, fourierCoeffOn zero_lt_one Q n = c n := by
  let d : ℤ → ℂ := fun n ↦ 2 * π * I * n * c n
  have hd_mem : Memℓp d 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (hs.mul_left ((2 * π) ^ 2)).congr fun n ↦ ?_
    simp only [d, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast, ENNReal.toReal_ofNat,
      Real.rpow_two]
    rw [mul_pow, mul_pow, mul_pow, ← sq_abs (n : ℝ)]
    ring
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierBasis.repr.symm ⟨d, hd_mem⟩
  let g : ℝ → ℂ := fun x ↦ (G : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ))
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp only [g]
    congr 1
    simp
  have hg_memLp : MemLp g 2 (volume.restrict (Ioc 0 1)) := by
    have hG_vol : MemLp (G : AddCircle (1 : ℝ) → ℂ) 2 (volume : Measure (AddCircle (1 : ℝ))) := by
      simpa [AddCircle.volume_eq_smul_haarAddCircle] using Lp.memLp G
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add] at hmp
    exact hG_vol.comp_measurePreserving hmp
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hg_memLp.integrable (by norm_num))
  have hg_coeff (n : ℤ) : fourierCoeffOn zero_lt_one g n = d n := by
    have hcf := TauCeti.fourierCoeff_eq_fourierCoeffOn 0 (G : AddCircle (1 : ℝ) → ℂ) n
    simp only [zero_add] at hcf
    change fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (G : AddCircle (1 : ℝ) → ℂ) ↑x) n = d n
    rw [← hcf, ← fourierBasis_repr]
    simp [G]
  have hg_int0 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have h0 := hg_coeff 0
    rw [fourierCoeffOn_eq_integral] at h0
    simpa [d] using h0
  let P : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hP_per : Function.Periodic P 1 := fun x ↦ by
    have hg_all := hg_per.intervalIntegrable₀ one_ne_zero hg_int
    dsimp only [P]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_all 0 x) (hg_all x (x + 1)),
      hg_per.intervalIntegral_add_eq x 0, zero_add, hg_int0, add_zero]
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 :=
    hg_int.absolutelyContinuousOnInterval_intervalIntegral' (by simp)
  have hP_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt P (g t) t := by
    filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hg_int] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem) 0 (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  have hP_01 : P 0 = P 1 := by simp [P, hg_int0]
  have hP_coeff (n : ℤ) (hn : n ≠ 0) : fourierCoeffOn zero_lt_one P n = c n := by
    have hder := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hP_ac hP_deriv
      hP_01 n
    rw [hg_coeff n, smul_eq_mul] at hder
    have hl : (2 * π * I * n : ℂ) ≠ 0 := by simp [hn, Real.pi_ne_zero]
    have h1 : (2 * π * I * n : ℂ) * c n = (2 * π * I * n : ℂ) * fourierCoeffOn zero_lt_one P n := by
      simpa [d] using hder
    exact (mul_left_cancel₀ hl h1).symm
  let C₀ : ℂ := c 0 - fourierCoeffOn zero_lt_one P 0
  let Q : ℝ → ℂ := fun x ↦ P x + C₀
  have hQ_per : Function.Periodic Q 1 := fun x ↦ by simp [Q, hP_per x]
  have hQ_ac : AbsolutelyContinuousOnInterval Q 0 1 :=
    hP_ac.add (LipschitzWith.const C₀).lipschitzOnWith.absolutelyContinuousOnInterval
  have hQ_cont : Continuous Q :=
    (intervalIntegral.continuous_primitive (hg_per.intervalIntegrable₀ one_ne_zero hg_int) 0).add
      continuous_const
  have hQ_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt Q (g t) t := by
    filter_upwards [hP_deriv] with t ht hmem
    exact (ht hmem).add_const C₀
  have hQ_coeff (n : ℤ) : fourierCoeffOn zero_lt_one Q n = c n := by
    have hP_int : IntervalIntegrable P volume 0 1 := hP_ac.continuousOn.intervalIntegrable
    rw [show Q = fun x ↦ P x + C₀ from rfl,
      TauCeti.fourierCoeffOn_add zero_lt_one hP_int intervalIntegrable_const n]
    have hc0 : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ C₀) n = (Pi.single 0 C₀ : ℤ → ℂ) n := by
      simpa using TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one C₀ 0 0 n
    rw [hc0]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [C₀]
    · simp [hn, hP_coeff n hn]
  exact ⟨Q, g, hQ_per, hQ_cont, hQ_ac, hg_memLp, hQ_deriv, hQ_coeff⟩

private lemma im_eq_zero_of_fourierCoeffOn_neg_eq_star {Q : ℝ → ℂ}
    (hper : Function.Periodic Q 1) (hcont : Continuous Q)
    (hneg : ∀ n : ℤ, fourierCoeffOn zero_lt_one Q (-n) = star (fourierCoeffOn zero_lt_one Q n))
    (x : ℝ) : (Q x).im = 0 := by
  let Qc : AddCircle (1 : ℝ) → ℂ := hper.lift
  have hQc_cont : Continuous Qc := by
    refine continuous_coinduced_dom.2 ?_
    convert hcont using 1
    ext t
    exact hper.lift_coe t
  have hdiff_int : Integrable (fun z ↦ star (Qc z) - Qc z) AddCircle.haarAddCircle :=
    ((continuous_star.comp hQc_cont).sub hQc_cont).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hae : (fun z ↦ star (Qc z) - Qc z) =ᵐ[AddCircle.haarAddCircle] 0 := by
    refine hdiff_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ ?_
    have hi1 : Integrable (fun z ↦ star (Qc z)) AddCircle.haarAddCircle :=
      (continuous_star.comp hQc_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable Qc AddCircle.haarAddCircle :=
      hQc_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub : fourierCoeff (fun z ↦ star (Qc z) - Qc z) n =
        fourierCoeff (fun z ↦ star (Qc z)) n - fourierCoeff Qc n := by
      have heq : (fun z ↦ star (Qc z) - Qc z) =
          (fun z ↦ star (Qc z)) + (fun z ↦ (-1 : ℂ) * Qc z) := by
        ext z; simp [sub_eq_add_neg]
      rw [heq, congrFun (fourierCoeff.add hi1 (hi2.const_mul (-1))) n, Pi.add_apply,
        fourierCoeff.const_mul Qc (-1) n]
      ring
    have hconj : fourierCoeff (fun z ↦ star (Qc z)) n = star (fourierCoeff Qc (-n)) := by
      rw [fourierCoeff, fourierCoeff, star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [smul_eq_mul]
    have hQc_coeff (m : ℤ) : fourierCoeff Qc m = fourierCoeffOn zero_lt_one Q m := by
      rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 Qc m]
      simp [Qc, Function.Periodic.lift_coe]
    rw [hsub, hconj, hQc_coeff (-n), hQc_coeff n, hneg n, star_star, sub_self]
  have hzero : (fun z ↦ star (Qc z) - Qc z) = 0 :=
    ((continuous_star.comp hQc_cont).sub hQc_cont).ae_eq_iff_eq continuous_const
      (μ := AddCircle.haarAddCircle) |>.1 hae
  have hx := congrFun hzero (x : AddCircle (1 : ℝ))
  simp only [Pi.zero_apply, sub_eq_zero, Qc, Function.Periodic.lift_coe, star_def] at hx
  exact Complex.conj_eq_iff_im.1 hx

/-- **Hochstadt's Lemma 5**: if a `1`-periodic integrable potential `q` satisfies
`∑ₙ n² ‖cₙ‖² < ∞`, then `q` agrees a.e. with a `1`-periodic absolutely continuous function `qReg`
whose derivative lies in `L²([0, 1])`. -/
theorem exists_ac_periodic_of_summable_mul_sq {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1)
    (hs : Summable (fun n : ℤ ↦ ((n : ℝ) * ‖hillFourierCoeff q n‖) ^ 2)) :
    ∃ qReg : ℝ → ℝ, Function.Periodic qReg 1 ∧ AbsolutelyContinuousOnInterval qReg 0 1 ∧
      MemLp (deriv qReg) 2 (volume.restrict (Ioc 0 1)) ∧
      IntervalIntegrable (deriv qReg) volume 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt qReg (deriv qReg t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, qReg t = qReg 0 + ∫ s in (0 : ℝ)..t, deriv qReg s) ∧
      qReg =ᵐ[volume.restrict (Icc 0 1)] q ∧ qReg =ᵐ[volume] q := by
  obtain ⟨Q, g, hQ_per, hQ_cont, hQ_ac, hg_memLp, hQ_deriv, hQ_coeff⟩ :=
    exists_complex_ac_periodic_of_summable hs
  have hQ_real (x : ℝ) : (Q x).im = 0 :=
    im_eq_zero_of_fourierCoeffOn_neg_eq_star hQ_per hQ_cont
      (fun n ↦ by rw [hQ_coeff (-n), hQ_coeff n, hillFourierCoeff_neg]) x
  let qReg : ℝ → ℝ := fun x ↦ (Q x).re
  have hqReg_coe (x : ℝ) : (qReg x : ℂ) = Q x := Complex.ext rfl (by simp [hQ_real x])
  have hqReg_per : Function.Periodic qReg 1 := fun x ↦ by simp [qReg, hQ_per x]
  have hqReg_ac : AbsolutelyContinuousOnInterval qReg 0 1 :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hQ_ac
  have hderiv_eq : deriv qReg =ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ (g t).re := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hQ_deriv] with t ht hmem
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (ht (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hmem))).deriv
  have hqReg_memLp : MemLp (deriv qReg) 2 (volume.restrict (Ioc 0 1)) :=
    (Complex.reCLM.comp_memLp' hg_memLp).ae_eq hderiv_eq.symm
  have hqReg_ae_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt qReg (deriv qReg t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hqReg_ac.ae_differentiableAt] with t ht hmem
    exact (ht (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hmem)).hasDerivAt
  have hqReg_ftc : ∀ t ∈ Icc (0 : ℝ) 1, qReg t = qReg 0 + ∫ s in (0 : ℝ)..t, deriv qReg s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 1 :=
      uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
        (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
    have hftc := (hqReg_ac.mono hsub).integral_deriv_eq_sub
    linarith
  have hqReg_coeff (n : ℤ) : hillFourierCoeff qReg n = hillFourierCoeff q n := by
    rw [hillFourierCoeff_def, show (fun x ↦ (qReg x : ℂ)) = Q from funext hqReg_coe]
    exact hQ_coeff n
  have hqReg_ae : qReg =ᵐ[volume] q :=
    ae_eq_of_forall_hillFourierCoeff_eq hqReg_per hqReg_ac.continuousOn.intervalIntegrable hper hq
      hqReg_coeff
  exact ⟨qReg, hqReg_per, hqReg_ac, hqReg_memLp, hqReg_ac.intervalIntegrable_deriv,
    hqReg_ae_deriv, hqReg_ftc, ae_restrict_of_ae hqReg_ae, hqReg_ae⟩

/-- Polynomial-logarithmic decay `‖cₙ‖ = O(log n / n²)` gives `∑ₙ n² ‖cₙ‖² < ∞`. -/
theorem summable_mul_sq_of_isBigO_log_div_sq {q : ℝ → ℝ}
    (hO : (fun n : ℕ ↦ ‖hillFourierCoeff q n‖) =O[atTop]
      (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ 2)) :
    Summable (fun n : ℤ ↦ ((n : ℝ) * ‖hillFourierCoeff q n‖) ^ 2) := by
  have hlog : (fun n : ℕ ↦ Real.log n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).isBigO.comp_tendsto
      tendsto_natCast_atTop_atTop
  have hdivO : (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hlog.mul (isBigO_refl (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop)
  have h1 : (fun n : ℕ ↦ (n : ℝ) * ‖hillFourierCoeff q n‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ 2)) :=
    (isBigO_refl _ _).mul (hO.trans hdivO)
  have h2 : (fun n : ℕ ↦ ((n : ℝ) * ‖hillFourierCoeff q n‖) ^ 2) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    refine (h1.pow 2).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hpow2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (n : ℝ) 2
    have hsq14 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn0.le]
      norm_num
    have hsq4 : ((n : ℝ) ^ (2 : ℕ)) ^ 2 = (n : ℝ) ^ (4 : ℝ) := by
      rw [← hpow2, ← Real.rpow_natCast ((n : ℝ) ^ (2 : ℝ)) 2, ← Real.rpow_mul hn0.le]
      norm_num
    rw [mul_pow, div_pow, hsq14, hsq4, ← hpow2, mul_div_assoc', ← Real.rpow_add hn0,
      ← Real.rpow_sub hn0, show (2 : ℝ) + 1 / 2 - 4 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hn0.le, one_div]
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) * ‖hillFourierCoeff q n‖) ^ 2) :=
    summable_of_isBigO_nat ((Real.summable_one_div_nat_rpow (p := 3 / 2)).2 (by norm_num)) h2
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun n ↦ ?_⟩
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_sq, norm_hillFourierCoeff_neg]

/-- Decay `‖cₙ‖ = O(1 / n²)` gives `∑ₙ n² ‖cₙ‖² < ∞`. -/
theorem summable_mul_sq_of_isBigO_inv_sq {q : ℝ → ℝ}
    (hO : (fun n : ℕ ↦ ‖hillFourierCoeff q n‖) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) :
    Summable (fun n : ℤ ↦ ((n : ℝ) * ‖hillFourierCoeff q n‖) ^ 2) := by
  refine summable_mul_sq_of_isBigO_log_div_sq (hO.trans ?_)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈Real.exp 1⌉₊)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left 1 _) hn)
  have hexp : Real.exp 1 ≤ n :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (le_trans (le_max_right 1 _) hn))
  have hlog : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le (by linarith)).2 hexp
  have hnn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  exact div_le_div_of_nonneg_right hlog (sq_nonneg _)

/-- For a `1`-periodic absolutely continuous potential `qReg`, `n * ‖cₙ‖ → 0` along
`cocompact ℤ`. -/
theorem tendsto_mul_norm_hillFourierCoeff_cocompact_of_ac {qReg : ℝ → ℝ}
    (hper : Function.Periodic qReg 1) (hac : AbsolutelyContinuousOnInterval qReg 0 1) :
    Tendsto (fun n : ℤ ↦ (n : ℝ) * ‖hillFourierCoeff qReg n‖) (cocompact ℤ) (𝓝 0) := by
  have hq_c : AbsolutelyContinuousOnInterval (fun x ↦ (qReg x : ℂ)) 0 1 :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hderiv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ (qReg x : ℂ)) ((deriv qReg t : ℝ) : ℂ) t := by
    filter_upwards [hac.ae_differentiableAt] with t ht hmem
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  have heq01 : (qReg 0 : ℂ) = (qReg 1 : ℂ) := by
    simpa using congrArg Complex.ofReal (hper 0).symm
  have hcoeff (n : ℤ) : hillFourierCoeff (deriv qReg) n =
      (2 * π * I * n : ℂ) * hillFourierCoeff qReg n := by
    have h := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints (f := fun x ↦ (qReg x : ℂ))
      (f' := fun t ↦ ((deriv qReg t : ℝ) : ℂ)) zero_lt_one hq_c hderiv heq01 n
    simpa only [hillFourierCoeff_def, Complex.ofReal_one, Complex.ofReal_zero, sub_zero,
      div_one, smul_eq_mul] using h
  have hrl := tendsto_hillFourierCoeff_cocompact hac.intervalIntegrable_deriv
  have hnorm : Tendsto (fun n : ℤ ↦ 2 * π * |(n : ℝ)| * ‖hillFourierCoeff qReg n‖)
      (cocompact ℤ) (𝓝 0) := by
    have h0 := (continuous_norm.tendsto 0).comp hrl
    rw [norm_zero] at h0
    refine h0.congr fun n ↦ ?_
    rw [Function.comp_apply, hcoeff n, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_intCast]
  have hlim : Tendsto (fun n : ℤ ↦ |(n : ℝ)| * ‖hillFourierCoeff qReg n‖) (cocompact ℤ) (𝓝 0) := by
    have hdiv := hnorm.const_mul (2 * π)⁻¹
    rw [mul_zero] at hdiv
    refine hdiv.congr fun n ↦ ?_
    field_simp
  refine tendsto_zero_iff_norm_tendsto_zero.2 (hlim.congr fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]

/-- For a `1`-periodic absolutely continuous potential `qReg`, `cₙ = o(|n|⁻¹)` along
`cocompact ℤ`. -/
theorem isLittleO_inv_hillFourierCoeff_of_ac {qReg : ℝ → ℝ}
    (hper : Function.Periodic qReg 1) (hac : AbsolutelyContinuousOnInterval qReg 0 1) :
    (fun n : ℤ ↦ hillFourierCoeff qReg n) =o[cocompact ℤ] (fun n : ℤ ↦ (n : ℝ)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(Metric.tendsto_nhds.1
    (tendsto_mul_norm_hillFourierCoeff_cocompact_of_ac hper hac) c hc),
    (cocompact_eq_cofinite (ℤ) ▸ eventually_cofinite_ne (0 : ℤ))] with n hn hne
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)] at hn
  have hpos : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hne)
  rw [Real.norm_eq_abs, abs_inv, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hn.le

end Papers.arxiv_1504_06547
