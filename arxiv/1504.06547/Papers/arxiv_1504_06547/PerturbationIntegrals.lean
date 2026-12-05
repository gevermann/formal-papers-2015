module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1504_06547.HarmonicSums
public import Papers.arxiv_1504_06547.IterationAlgebra
public import Papers.arxiv_1504_06547.PotentialRegularity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Primitives `Q`, `G^±` and First-Order Perturbation Series Asymptotics

This module develops the primitive-function identities, Parseval convolutions, integration-by-parts
formulas, and high-frequency asymptotics as `K → ∞` for Alp Arslan Kıraç, *Some inverse problems
associated with Hill operator* (`arXiv:1504.06547v1`, public domain), proved under standard Lean
axioms:

1. **Primitives `Q` and `G^±` on `[0, 1]`**: indefinite integral `hillPrimQ`, centered primitive
   `hillPrimQCentered`, modulated primitives `hillPrimGPos` and `hillPrimGNeg`, centered modulated
   primitives `hillPrimGPosCentered` and `hillPrimGNegCentered`, endpoint identities, Fourier
   coefficients, regularity, and uniform `o(1)` decay on `[0, 1]`.
2. **Convolution asymptotics for `b₁` and `b'₁`**: exact Parseval / integration-by-parts formula
   `tsum_b1_eq_integral_of_ac` and `o(K⁻²)` decay `isLittleO_tsum_b1_of_ac` and
   `isLittleO_tsum_b1_neg_of_ac` for `1`-periodic absolutely continuous potentials with `c₀ = 0`.
3. **Series asymptotics for `a₁`**: exact Parseval / integration-by-parts formula
   `tsum_a1_eq_integral_of_ac` and `+(∫₀¹ q²) / (2π K)² + o(K⁻²)` asymptotics
   `isLittleO_tsum_a1_of_ac` ((2.32), (2.33)).

## Main declarations

* `Papers.arxiv_1504_06547.hillPrimQ`, `Papers.arxiv_1504_06547.hillPrimQCentered`,
  `Papers.arxiv_1504_06547.hillPrimGPos`, `Papers.arxiv_1504_06547.hillPrimGNeg`,
  `Papers.arxiv_1504_06547.hillPrimGPosCentered`,
  `Papers.arxiv_1504_06547.hillPrimGNegCentered`.
* `Papers.arxiv_1504_06547.ac_and_deriv_hillPrimQ`,
  `Papers.arxiv_1504_06547.ac_and_deriv_hillPrimQCentered`,
  `Papers.arxiv_1504_06547.ac_and_deriv_hillPrimGPosCentered`,
  `Papers.arxiv_1504_06547.ac_and_deriv_hillPrimGNegCentered`.
* `Papers.arxiv_1504_06547.fourierCoeffOn_hillPrimQCentered`,
  `Papers.arxiv_1504_06547.fourierCoeffOn_hillPrimGPosCentered`,
  `Papers.arxiv_1504_06547.fourierCoeffOn_hillPrimGNegCentered`,
  `Papers.arxiv_1504_06547.tendstoUniformlyOn_hillPrimGPosCentered_cocompact`,
  `Papers.arxiv_1504_06547.tendstoUniformlyOn_hillPrimGNegCentered_cocompact`,
  `Papers.arxiv_1504_06547.tendsto_integral_hillPrimGPosCentered_mul_atTop`,
  `Papers.arxiv_1504_06547.tendsto_integral_hillPrimGNegCentered_mul_atTop`.
* `Papers.arxiv_1504_06547.tsum_b1_eq_integral_of_ac`,
  `Papers.arxiv_1504_06547.isLittleO_tsum_b1_of_ac`,
  `Papers.arxiv_1504_06547.isLittleO_tsum_b1_neg_of_ac`.
* `Papers.arxiv_1504_06547.tsum_a1_eq_integral_of_ac`,
  `Papers.arxiv_1504_06547.isLittleO_tsum_a1_of_ac`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, (2.18),
(2.19), (2.20), (2.21), Lemma 2.2, (2.32),
(2.33), (2.34), (2.35), (2.36), (2.37)).

## Implementation notes

In (2.32), (2.33), (2.45), and (2.46) of `arXiv:1504.06547v1`,
passing from the symmetrized sum `(1 / (2π²)) ∑ c_{m₁} c_{-m₁} / ((K + m₁)(K - m₁))` to the
integral `∫₀¹ (G⁺ - G⁺₀)² e^{i 4Kπ x} dx` omits an overall minus sign, so the leading `K⁻²` term
of `a₁(λ_{2m+j})` is `+(1 / (2π K)²) ∫₀¹ q²` rather than `-(1 / (2π K)²) ∫₀¹ q²` (which leaves the
final vanishing-potential deduction `∫₀¹ q² = 0` unchanged).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped FourierTransform Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Primitives `Q` and `G^±`, Fourier Coefficients, and Uniform Decay -/

/-- Indefinite integral `Q(x) = ∫₀ˣ q(t) dt` of a real potential `q` on `[0, 1]`. -/
@[expose]
noncomputable def hillPrimQ (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, q t

theorem hillPrimQ_def (q : ℝ → ℝ) (x : ℝ) : hillPrimQ q x = ∫ t in (0 : ℝ)..x, q t := rfl

/-- Centered primitive `Q(x) - Q₀ = Q(x) - ∫₀¹ Q(u) du` ((2.19)). -/
@[expose]
noncomputable def hillPrimQCentered (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  hillPrimQ q x - ∫ u in (0 : ℝ)..1, hillPrimQ q u

theorem hillPrimQCentered_def (q : ℝ → ℝ) (x : ℝ) :
    hillPrimQCentered q x = hillPrimQ q x - ∫ u in (0 : ℝ)..1, hillPrimQ q u := rfl

/-- Modulated primitive `G⁺(x, K) = ∫₀ˣ q(t) e^{-2π i K t} dt - c_K x` ((2.35)). -/
@[expose]
noncomputable def hillPrimGPos (q : ℝ → ℝ) (K : ℤ) (x : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (-2 * π * I * K * t)) - hillFourierCoeff q K * x

theorem hillPrimGPos_def (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGPos q K x = (∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (-2 * π * I * K * t)) -
      hillFourierCoeff q K * x := rfl

/-- Modulated primitive `G⁻(x, K) = ∫₀ˣ q(t) e^{2π i K t} dt - c_{-K} x` ((2.35)). -/
@[expose]
noncomputable def hillPrimGNeg (q : ℝ → ℝ) (K : ℤ) (x : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (2 * π * I * K * t)) - hillFourierCoeff q (-K) * x

theorem hillPrimGNeg_def (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGNeg q K x = (∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (2 * π * I * K * t)) -
      hillFourierCoeff q (-K) * x := rfl

/-- Centered modulated primitive `G⁺(x, K) - G⁺₀(K)` ((2.36)). -/
@[expose]
noncomputable def hillPrimGPosCentered (q : ℝ → ℝ) (K : ℤ) (x : ℝ) : ℂ :=
  hillPrimGPos q K x - ∫ u in (0 : ℝ)..1, hillPrimGPos q K u

theorem hillPrimGPosCentered_def (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGPosCentered q K x = hillPrimGPos q K x - ∫ u in (0 : ℝ)..1, hillPrimGPos q K u := rfl

/-- Centered modulated primitive `G⁻(x, K) - G⁻₀(K)` ((2.36)). -/
@[expose]
noncomputable def hillPrimGNegCentered (q : ℝ → ℝ) (K : ℤ) (x : ℝ) : ℂ :=
  hillPrimGNeg q K x - ∫ u in (0 : ℝ)..1, hillPrimGNeg q K u

theorem hillPrimGNegCentered_def (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGNegCentered q K x = hillPrimGNeg q K x - ∫ u in (0 : ℝ)..1, hillPrimGNeg q K u := rfl

@[simp] theorem hillPrimQ_zero (q : ℝ → ℝ) : hillPrimQ q 0 = 0 := by simp [hillPrimQ_def]

/-- When `c₀ = 0`, the primitive `Q` vanishes at `1`. -/
theorem hillPrimQ_one_of_zero {q : ℝ → ℝ} (hc0 : hillFourierCoeff q 0 = 0) :
    hillPrimQ q 1 = 0 := by
  have h := congrArg Complex.re hc0
  rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal,
    Complex.ofReal_re, Complex.zero_re] at h
  simpa [hillPrimQ_def] using h

@[simp] theorem hillPrimGPos_zero (q : ℝ → ℝ) (K : ℤ) : hillPrimGPos q K 0 = 0 := by
  simp [hillPrimGPos_def]

/-- Endpoint vanishing `G⁺(1, K) = 0` ((2.37)). -/
@[simp] theorem hillPrimGPos_one (q : ℝ → ℝ) (K : ℤ) : hillPrimGPos q K 1 = 0 := by
  rw [hillPrimGPos_def, hillFourierCoeff_eq_integral_neg_mul]
  simp only [Complex.ofReal_one, mul_one, sub_eq_zero]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

/-- Reflection identity `G⁻(x, K) = G⁺(x, -K)`. -/
theorem hillPrimGNeg_eq_pos_neg (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGNeg q K x = hillPrimGPos q (-K) x := by
  rw [hillPrimGNeg_def, hillPrimGPos_def]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by congr 2; push_cast; ring

/-- Reflection identity `G⁻(x, K) - G⁻₀(K) = G⁺(x, -K) - G⁺₀(-K)`. -/
theorem hillPrimGNegCentered_eq_pos_neg (q : ℝ → ℝ) (K : ℤ) (x : ℝ) :
    hillPrimGNegCentered q K x = hillPrimGPosCentered q (-K) x := by
  simp only [hillPrimGNegCentered_def, hillPrimGPosCentered_def, hillPrimGNeg_eq_pos_neg]

@[simp] theorem hillPrimGNeg_zero (q : ℝ → ℝ) (K : ℤ) : hillPrimGNeg q K 0 = 0 := by
  rw [hillPrimGNeg_eq_pos_neg, hillPrimGPos_zero]

/-- Endpoint vanishing `G⁻(1, K) = 0` ((2.37)). -/
@[simp] theorem hillPrimGNeg_one (q : ℝ → ℝ) (K : ℤ) : hillPrimGNeg q K 1 = 0 := by
  rw [hillPrimGNeg_eq_pos_neg, hillPrimGPos_one]

private lemma intervalIntegrable_ofReal {q : ℝ → ℝ} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) : IntervalIntegrable (fun x ↦ (q x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

private theorem tendsto_cocompact_comp_continuous {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {l : Filter ι} {φ : X → Y} (hφ : Continuous φ) {f : ι → X}
    (hf : Tendsto (φ ∘ f) l (cocompact Y)) : Tendsto f l (cocompact X) := by
  rw [hasBasis_cocompact.tendsto_right_iff]; intro K hK
  filter_upwards [(hasBasis_cocompact.tendsto_right_iff.1 hf) (φ '' K) (hK.image hφ)] with i hi
  exact fun hmem ↦ hi ⟨f i, hmem, rfl⟩

private theorem tendsto_intervalIntegral_mul_cexp_cocompact {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun s : ℝ ↦ ∫ t in a..b, f t * Complex.exp (I * s * t)) (cocompact ℝ) (𝓝 0) := by
  have _ := hf; let g : ℝ → ℂ := (Ioc a b).indicator f
  have hscale : Tendsto (fun s : ℝ ↦ -s / (2 * π)) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_comp_continuous (continuous_neg.const_mul (2 * π))
      ((tendsto_id : Tendsto id (cocompact ℝ) (cocompact ℝ)).congr fun s ↦ by
        dsimp [Function.comp_apply]; have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp)
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hscale).congr fun s ↦ ?_
  rw [Function.comp_apply, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc a b
  · simp only [g, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm (Complex.exp _) (f t)]; congr 2; push_cast; field_simp
  · simp [g, indicator_of_notMem ht]

/-- Absolute continuity and a.e. derivative `q` of the indefinite integral `hillPrimQ q`. -/
theorem ac_and_deriv_hillPrimQ {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    AbsolutelyContinuousOnInterval (hillPrimQ q) 0 1 ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillPrimQ q) (q t) t := by
  refine ⟨hq.absolutelyContinuousOnInterval_intervalIntegral' (by simp), ?_⟩
  filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hq] with t ht hmem using
    ht (uIoc_subset_uIcc hmem) 0 (left_mem_uIcc (a := (0 : ℝ)) (b := 1))

private lemma ac_and_deriv_hillPrimGPos {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (K : ℤ) :
    AbsolutelyContinuousOnInterval (hillPrimGPos q K) 0 1 ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (hillPrimGPos q K)
          ((q t : ℂ) * Complex.exp (-2 * π * I * K * t) - hillFourierCoeff q K) t := by
  let g : ℝ → ℂ := fun t ↦ (q t : ℂ) * Complex.exp (-2 * π * I * K * t)
  have hg : IntervalIntegrable g volume 0 1 := (intervalIntegrable_ofReal hq).mul_continuousOn
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ hillFourierCoeff q K * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  refine ⟨(hg.absolutelyContinuousOnInterval_intervalIntegral' (by simp)).sub
    hlin.contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [_root_.IntervalIntegrable.ae_hasDerivAt_integral hg] with t ht hmem using
    (ht (uIoc_subset_uIcc hmem) 0 (left_mem_uIcc (a := (0 : ℝ)) (b := 1))).sub
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (hillFourierCoeff q K))

/-- Fourier coefficients of `Q` and `Q - Q₀` ((2.19)). -/
theorem fourierCoeffOn_hillPrimQCentered {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (hc0 : hillFourierCoeff q 0 = 0) (m : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (hillPrimQCentered q x : ℂ)) m =
      if m = 0 then 0 else hillFourierCoeff q m / (2 * π * I * m) := by
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimQ hq
  have hac_c := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hder_c : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ (hillPrimQ q x : ℂ)) ((q t : ℝ) : ℂ) t := by
    filter_upwards [hder] with t ht hmem using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (ht hmem)
  have h01 : (hillPrimQ q 0 : ℂ) = (hillPrimQ q 1 : ℂ) := by
    rw [hillPrimQ_zero, hillPrimQ_one_of_zero hc0]
  let Q0 : ℝ := ∫ u in (0 : ℝ)..1, hillPrimQ q u
  have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one
    (intervalIntegrable_ofReal hac.continuousOn.intervalIntegrable)
    (intervalIntegrable_const (c := (Q0 : ℂ))) m
  have heq : (fun x ↦ (hillPrimQCentered q x : ℂ)) = fun x ↦ (hillPrimQ q x : ℂ) - (Q0 : ℂ) := by
    ext x; simp [hillPrimQCentered_def, Q0]
  rw [heq, hsub]; rcases eq_or_ne m 0 with rfl | hm
  · simp only [↓reduceIte, fourierCoeffOn_eq_integral, neg_zero, fourier_zero, one_smul,
      sub_zero, div_one]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_ofReal]; simp [Q0]
  · simp only [hm, ↓reduceIte]
    have hc_zero : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (Q0 : ℂ)) m = 0 := by
      simpa [hm] using TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one (Q0 : ℂ) 0 0 m
    have hcoeff := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hac_c hder_c
      h01 m
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul] at hcoeff
    have hne : (2 * π * I * m : ℂ) ≠ 0 := by simp [hm, Real.pi_ne_zero]
    rw [hc_zero, sub_zero, hillFourierCoeff_def,
      show (fun x ↦ (hillPrimQ q x : ℂ)) = ⇑Complex.ofRealCLM ∘ hillPrimQ q from rfl, hcoeff]
    field_simp

/-- Fourier coefficients of `G⁺(·, K) - G⁺₀(K)` ((2.34)). -/
theorem fourierCoeffOn_hillPrimGPosCentered {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (K m : ℤ) :
    fourierCoeffOn zero_lt_one (hillPrimGPosCentered q K) m =
      if m = 0 then 0 else hillFourierCoeff q (m + K) / (2 * π * I * m) := by
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimGPos hq K
  have h01 : hillPrimGPos q K 0 = hillPrimGPos q K 1 := by simp
  let G0 : ℂ := ∫ u in (0 : ℝ)..1, hillPrimGPos q K u
  have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one hac.continuousOn.intervalIntegrable
    (intervalIntegrable_const (c := G0)) m
  rw [show hillPrimGPosCentered q K = fun x ↦ hillPrimGPos q K x - G0 from rfl, hsub]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [fourierCoeffOn_eq_integral, G0]
  · simp only [hm, ↓reduceIte]
    have hc_zero : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ G0) m = 0 := by
      simpa [hm] using TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one G0 0 0 m
    have hcoeff := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hac hder h01 m
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul] at hcoeff
    have hg_int : IntervalIntegrable
        (fun t ↦ (q t : ℂ) * Complex.exp (-2 * π * I * K * t)) volume 0 1 :=
      (intervalIntegrable_ofReal hq).mul_continuousOn
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    have hshift : fourierCoeffOn zero_lt_one
        (fun t ↦ (q t : ℂ) * Complex.exp (-2 * π * I * K * t) - hillFourierCoeff q K) m =
        hillFourierCoeff q (m + K) := by
      rw [TauCeti.fourierCoeffOn_sub zero_lt_one hg_int intervalIntegrable_const m]
      have hc2 : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ hillFourierCoeff q K) m = 0 := by
        simpa [hm] using
          TauCeti.fourierCoeffOn_const_add_mul_fourier zero_lt_one (hillFourierCoeff q K) 0 0 m
      rw [hc2, sub_zero, fourierCoeffOn_eq_integral, hillFourierCoeff_eq_integral]
      simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← mul_assoc, mul_comm _ (q t : ℂ), mul_comm (Complex.exp _) (q t : ℂ),
        mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hne : (2 * π * I * m : ℂ) ≠ 0 := by simp [hm, Real.pi_ne_zero]
    rw [hshift] at hcoeff
    rw [hc_zero, sub_zero, show hillPrimGPos q K = fun t ↦ hillPrimGPos q K t from rfl, hcoeff]
    field_simp

/-- Fourier coefficients of `G⁻(·, K) - G⁻₀(K)` ((2.34)). -/
theorem fourierCoeffOn_hillPrimGNegCentered {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (K m : ℤ) :
    fourierCoeffOn zero_lt_one (hillPrimGNegCentered q K) m =
      if m = 0 then 0 else hillFourierCoeff q (m - K) / (2 * π * I * m) := by
  rw [show hillPrimGNegCentered q K = hillPrimGPosCentered q (-K) from
    funext (hillPrimGNegCentered_eq_pos_neg q K),
    fourierCoeffOn_hillPrimGPosCentered hq (-K) m, sub_eq_add_neg]

private lemma tendstoUniformlyOn_integral_mul_cexp_Icc {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    TendstoUniformlyOn
      (fun (K : ℤ) (x : ℝ) ↦ ∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (-2 * π * I * K * t))
      0 (cocompact ℤ) (Icc 0 1) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx; let P : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, |q t|
  have hP_cont : ContinuousOn P (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hq.abs
        (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  have hnhds : {y ∈ Icc (0 : ℝ) 1 | dist (P y) (P x) < ε / 2} ∈ 𝓝[Icc 0 1] x := by
    filter_upwards [(hP_cont x hx).tendsto (Metric.ball_mem_nhds (P x) (half_pos hε)),
      self_mem_nhdsWithin] with y hy1 hy2 using ⟨hy2, hy1⟩
  have hcast : Tendsto (fun K : ℤ ↦ -(2 * π * (K : ℝ))) (cocompact ℤ) (cocompact ℝ) := by
    have h1 : Tendsto (Int.cast : ℤ → ℝ) (cocompact ℤ) (cocompact ℝ) := by
      rw [cocompact_eq_cofinite]; exact Int.tendsto_coe_cofinite
    exact tendsto_cocompact_comp_continuous (continuous_neg.div_const (2 * π))
      (h1.congr fun K ↦ by
        dsimp [Function.comp_apply]; have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp)
  have hqx := (intervalIntegrable_ofReal hq).mono_set (uIcc_subset_uIcc
    (left_mem_uIcc (a := (0 : ℝ)) (b := 1)) (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx))
  have hpt : Tendsto
      (fun K : ℤ ↦ ∫ t in (0 : ℝ)..x, (q t : ℂ) * Complex.exp (-2 * π * I * K * t))
      (cocompact ℤ) (𝓝 0) :=
    ((tendsto_intervalIntegral_mul_cexp_cocompact hx.1 hqx).comp hcast).congr fun K ↦ by
      rw [Function.comp_apply]
      exact intervalIntegral.integral_congr fun t _ ↦ by congr 2; push_cast; ring
  refine ⟨{y ∈ Icc (0 : ℝ) 1 | dist (P y) (P x) < ε / 2}, hnhds, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hpt (ε / 2) (half_pos hε)] with K hK y hy
  rw [Pi.zero_apply, dist_zero_left]; rw [dist_zero_right] at hK
  let g : ℝ → ℂ := fun t ↦ (q t : ℂ) * Complex.exp (-2 * π * I * K * t)
  have hg_int : IntervalIntegrable g volume 0 1 := (intervalIntegrable_ofReal hq).mul_continuousOn
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hsub_x : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)
  have hsub_xy : uIcc x y ⊆ uIcc 0 1 := uIcc_subset_uIcc (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hy.1)
  have hadj := (intervalIntegral.integral_add_adjacent_intervals (hg_int.mono_set hsub_x)
    (hg_int.mono_set hsub_xy)).symm
  have hnorm_xy : ‖∫ t in x..y, g t‖ ≤ |P y - P x| := by
    have hn := intervalIntegral.norm_integral_le_abs_integral_norm (f := g) (μ := volume)
      (a := x) (b := y)
    have hgn : (∫ t in x..y, ‖g t‖) = ∫ t in x..y, |q t| :=
      intervalIntegral.integral_congr fun t _ ↦ by
        have hre : (-2 * (π : ℂ) * I * K * t).re = 0 := by norm_cast; simp
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
    have hadj_abs := (intervalIntegral.integral_add_adjacent_intervals (hq.abs.mono_set hsub_x)
      (hq.abs.mono_set hsub_xy)).symm
    have hPdiff : P y - P x = ∫ t in x..y, |q t| := by dsimp [P]; linarith
    rwa [hgn, ← hPdiff] at hn
  have hPyPx : |P y - P x| < ε / 2 := by simpa [Real.dist_eq] using hy.2
  calc ‖∫ t in (0 : ℝ)..y, g t‖ = ‖(∫ t in (0 : ℝ)..x, g t) + ∫ t in x..y, g t‖ := by rw [hadj]
    _ ≤ ‖∫ t in (0 : ℝ)..x, g t‖ + ‖∫ t in x..y, g t‖ := norm_add_le _ _
    _ ≤ ‖∫ t in (0 : ℝ)..x, g t‖ + |P y - P x| := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hK hPyPx
    _ = ε := add_halves ε

/-- Uniform `o(1)` decay of `G⁺(·, K)` on `[0, 1]` along `cocompact ℤ`. -/
theorem tendstoUniformlyOn_hillPrimGPos_cocompact {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    TendstoUniformlyOn (hillPrimGPos q) 0 (cocompact ℤ) (Icc 0 1) := by
  have h1 := tendstoUniformlyOn_integral_mul_cexp_Icc hq
  have h2 : TendstoUniformlyOn (fun (K : ℤ) (x : ℝ) ↦ hillFourierCoeff q K * (x : ℂ))
      0 (cocompact ℤ) (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_hillFourierCoeff_cocompact hq) ε hε]
      with K hK x hx
    rw [Pi.zero_apply, dist_zero_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx.1]; rw [dist_zero_right] at hK
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.2).trans_lt hK
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 ⊢; intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε)] with K hK1 hK2 x hx
  have h1x := hK1 x hx; have h2x := hK2 x hx
  rw [Pi.zero_apply, dist_zero_left] at h1x h2x ⊢; rw [hillPrimGPos_def]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h1x h2x).trans_eq (add_halves ε))

/-- Uniform `o(1)` decay of `G⁺(·, K) - G⁺₀(K)` on `[0, 1]` along `cocompact ℤ` ((2.36)). -/
theorem tendstoUniformlyOn_hillPrimGPosCentered_cocompact {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    TendstoUniformlyOn (hillPrimGPosCentered q) 0 (cocompact ℤ) (Icc 0 1) := by
  have hpos := tendstoUniformlyOn_hillPrimGPos_cocompact hq
  have pos_uIcc : TendstoUniformlyOn (hillPrimGPos q) 0 (cocompact ℤ) (uIcc 0 1) := by
    rwa [uIcc_of_le (zero_le_one (α := ℝ))]
  have hint := pos_uIcc.tendsto_intervalIntegral_nhds_zero (μ := volume)
  rw [Metric.tendstoUniformlyOn_iff] at hpos ⊢; intro ε hε
  filter_upwards [hpos (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hint (ε / 2) (half_pos hε)] with K hK1 hK2 x hx
  have h1x := hK1 x hx; rw [Pi.zero_apply, dist_zero_left] at h1x ⊢; rw [dist_zero_right] at hK2
  rw [hillPrimGPosCentered_def]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h1x hK2).trans_eq (add_halves ε))

/-- Uniform `o(1)` decay of `G⁻(·, K) - G⁻₀(K)` on `[0, 1]` along `cocompact ℤ` ((2.36)). -/
theorem tendstoUniformlyOn_hillPrimGNegCentered_cocompact {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    TendstoUniformlyOn (hillPrimGNegCentered q) 0 (cocompact ℤ) (Icc 0 1) := by
  have hneg : Tendsto (fun K : ℤ ↦ -K) (cocompact ℤ) (cocompact ℤ) :=
    tendsto_cocompact_comp_continuous continuous_neg
      ((tendsto_id : Tendsto id (cocompact ℤ) (cocompact ℤ)).congr fun K ↦ (neg_neg K).symm)
  have hpos := tendstoUniformlyOn_hillPrimGPosCentered_cocompact hq
  rw [Metric.tendstoUniformlyOn_iff] at hpos ⊢; intro ε hε
  filter_upwards [hneg.eventually (hpos ε hε)] with K hK x hx
  simpa [hillPrimGNegCentered_eq_pos_neg] using hK x hx

/-! ### 2. Parseval Convolutions and Asymptotics for `b₁`, `b'₁`, and `a₁` -/

private lemma hasSum_fourierCoeffOn_mul {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) (n : ℤ) :
    HasSum (fun m : ℤ ↦ fourierCoeffOn zero_lt_one f m * fourierCoeffOn zero_lt_one g (n - m))
      (fourierCoeffOn zero_lt_one (fun x ↦ f x * g x) n) := by
  have h1 : MemLp f 2 (volume.restrict (Ioc 0 (0 + 1))) := by rwa [zero_add]
  have h2 : MemLp g 2 (volume.restrict (Ioc 0 (0 + 1))) := by rwa [zero_add]
  have hconv := h1.memLp_liftIoc.haarAddCircle.hasSum_fourierCoeff_mul
    h2.memLp_liftIoc.haarAddCircle n
  have hfc (h : ℝ → ℂ) (k : ℤ) :
      fourierCoeff (AddCircle.liftIoc 1 0 h) k = fourierCoeffOn zero_lt_one h k := by
    simpa [zero_add] using fourierCoeff_liftIoc_eq (T := 1) (a := 0) h k
  have hmul_eq : AddCircle.liftIoc 1 0 f * AddCircle.liftIoc 1 0 g =
      AddCircle.liftIoc 1 0 (fun x ↦ f x * g x) := rfl
  rw [hmul_eq, hfc] at hconv; exact hconv.congr_fun fun m ↦ by rw [hfc, hfc]

private lemma memLp_two_of_ac {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    MemLp f 2 (volume.restrict (Ioc 0 1)) :=
  (hf.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
    (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).mono_exponent le_top

/-- Absolute continuity and a.e. derivative `q` of `(hillPrimQCentered q · : ℂ)`. -/
theorem ac_and_deriv_hillPrimQCentered {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    AbsolutelyContinuousOnInterval (fun x ↦ (hillPrimQCentered q x : ℂ)) 0 1 ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun x ↦ (hillPrimQCentered q x : ℂ)) ((q t : ℝ) : ℂ) t := by
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimQ hq
  refine ⟨Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hac.sub (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval), ?_⟩
  filter_upwards [hder] with t ht hmem using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((ht hmem).sub_const _)

/-- Absolute continuity and a.e. derivative of `hillPrimGPosCentered q K`. -/
theorem ac_and_deriv_hillPrimGPosCentered {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (K : ℤ) :
    AbsolutelyContinuousOnInterval (hillPrimGPosCentered q K) 0 1 ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (hillPrimGPosCentered q K)
          ((q t : ℂ) * Complex.exp (-2 * π * I * K * t) - hillFourierCoeff q K) t := by
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimGPos hq K
  refine ⟨hac.sub (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hder] with t ht hmem using (ht hmem).sub_const _

/-- Absolute continuity and a.e. derivative of `hillPrimGNegCentered q K`. -/
theorem ac_and_deriv_hillPrimGNegCentered {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (K : ℤ) :
    AbsolutelyContinuousOnInterval (hillPrimGNegCentered q K) 0 1 ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (hillPrimGNegCentered q K)
          ((q t : ℂ) * Complex.exp (2 * π * I * K * t) - hillFourierCoeff q (-K)) t := by
  rw [show hillPrimGNegCentered q K = hillPrimGPosCentered q (-K) from
    funext (hillPrimGNegCentered_eq_pos_neg q K)]
  obtain ⟨hac, hder⟩ := ac_and_deriv_hillPrimGPosCentered hq (-K)
  refine ⟨hac, ?_⟩
  filter_upwards [hder] with t ht hmem using
    (ht hmem).congr_deriv (by congr 1; congr 1; congr 2; push_cast; ring)

private lemma tsum_subtype_eq_tsum_of_zero_compl {p : ℤ → Prop} {f : ℤ → ℂ}
    (h0 : ∀ m : ℤ, ¬p m → f m = 0) :
    (∑' m : {m : ℤ // p m}, f m.1) = ∑' m : ℤ, f m := by
  classical
  have h1 : (∑' m : {m : ℤ // p m}, f m.1) = ∑' m : ({m : ℤ | p m} : Set ℤ), f m.1 := rfl
  rw [h1, tsum_subtype ({m : ℤ | p m} : Set ℤ) f]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : p m
  · exact indicator_of_mem hm f
  · rw [indicator_of_notMem hm f, h0 m hm]

private lemma tendsto_integral_uniform_mul_l1 {F : ℤ → ℝ → ℂ} {w : ℝ → ℂ}
    (hF : TendstoUniformlyOn F 0 (cocompact ℤ) (Icc 0 1))
    (hFc : ∀ K : ℤ, ContinuousOn (F K) (uIcc 0 1))
    (hw : IntervalIntegrable w volume 0 1) (φ : ℕ → ℤ)
    (hφ : Tendsto φ atTop (cocompact ℤ)) (θ : ℕ → ℝ → ℂ)
    (hθc : ∀ K : ℕ, ContinuousOn (θ K) (uIcc 0 1))
    (hθ1 : ∀ (K : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ‖θ K x‖ ≤ 1) :
    Tendsto (fun K : ℕ ↦ ∫ x in (0 : ℝ)..1, F (φ K) x * w x * θ K x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let L1 : ℝ := ∫ x in (0 : ℝ)..1, ‖w x‖
  have hL1_nn : 0 ≤ L1 := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hu := Metric.tendstoUniformlyOn_iff.1 hF (ε / (L1 + 1)) (by positivity)
  filter_upwards [hφ.eventually hu] with K hK; rw [dist_zero_right]
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun x ↦ F (φ K) x * w x * θ K x) zero_le_one
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖F (φ K) x * w x * θ K x‖ ≤ (ε / (L1 + 1)) * ‖w x‖ := fun x hx ↦ by
    have hKx := hK x hx; rw [Pi.zero_apply, dist_zero_left] at hKx; rw [norm_mul, norm_mul]
    calc ‖F (φ K) x‖ * ‖w x‖ * ‖θ K x‖ ≤ ‖F (φ K) x‖ * ‖w x‖ * 1 :=
          mul_le_mul_of_nonneg_left (hθ1 K x hx) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖F (φ K) x‖ * ‖w x‖ := mul_one _
      _ ≤ (ε / (L1 + 1)) * ‖w x‖ := mul_le_mul_of_nonneg_right hKx.le (norm_nonneg _)
  have hint_f : IntervalIntegrable (fun x ↦ ‖F (φ K) x * w x * θ K x‖) volume 0 1 :=
    ((hw.continuousOn_mul (hFc (φ K))).mul_continuousOn (hθc K)).norm
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_f (hw.norm.const_mul _) hbound
  rw [intervalIntegral.integral_const_mul] at hmono
  calc ‖∫ x in (0 : ℝ)..1, F (φ K) x * w x * θ K x‖ ≤ (ε / (L1 + 1)) * L1 := hn.trans hmono
    _ < (ε / (L1 + 1)) * (L1 + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- High-frequency integral decay of `(G⁺(·, K) - G⁺₀(K)) * w(·) * e^{i 2π s K ·}` on `[0, 1]`. -/
theorem tendsto_integral_hillPrimGPosCentered_mul_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {w : ℝ → ℂ} (hw : IntervalIntegrable w volume 0 1)
    (s : ℤ) :
    Tendsto (fun K : ℕ ↦
      ∫ x in (0 : ℝ)..1,
        hillPrimGPosCentered q (K : ℤ) x * w x * Complex.exp (2 * π * I * s * (K : ℂ) * x))
      atTop (𝓝 0) :=
  tendsto_integral_uniform_mul_l1
    (tendstoUniformlyOn_hillPrimGPosCentered_cocompact hq)
    (fun K ↦ (ac_and_deriv_hillPrimGPosCentered hq K).1.continuousOn)
    hw Nat.cast
    ((tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℤ)).mono_right
      atTop_le_cocompact)
    (fun K x ↦ Complex.exp (2 * π * I * s * (K : ℂ) * x))
    (fun _ ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    (fun K x _ ↦ by
      have hre : (2 * (π : ℂ) * I * (s : ℂ) * (K : ℂ) * x).re = 0 := by norm_cast; simp
      rw [Complex.norm_exp, hre, Real.exp_zero])

/-- High-frequency integral decay of `(G⁻(·, K) - G⁻₀(K)) * w(·) * e^{i 2π s K ·}` on `[0, 1]`. -/
theorem tendsto_integral_hillPrimGNegCentered_mul_atTop {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {w : ℝ → ℂ} (hw : IntervalIntegrable w volume 0 1)
    (s : ℤ) :
    Tendsto (fun K : ℕ ↦
      ∫ x in (0 : ℝ)..1,
        hillPrimGNegCentered q (K : ℤ) x * w x * Complex.exp (2 * π * I * s * (K : ℂ) * x))
      atTop (𝓝 0) :=
  tendsto_integral_uniform_mul_l1
    (tendstoUniformlyOn_hillPrimGNegCentered_cocompact hq)
    (fun K ↦ (ac_and_deriv_hillPrimGNegCentered hq K).1.continuousOn)
    hw Nat.cast
    ((tendsto_natCast_atTop_atTop : Tendsto Nat.cast atTop (atTop : Filter ℤ)).mono_right
      atTop_le_cocompact)
    (fun K x ↦ Complex.exp (2 * π * I * s * (K : ℂ) * x))
    (fun _ ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
    (fun K x _ ↦ by
      have hre : (2 * (π : ℂ) * I * (s : ℂ) * (K : ℂ) * x).re = 0 := by norm_cast; simp
      rw [Complex.norm_exp, hre, Real.exp_zero])

/-- Exact Parseval / integration-by-parts formula for the `b₁` convolution sum ((2.18)). -/
theorem tsum_b1_eq_integral_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0)
    (K : ℤ) (hK : K ≠ 0) :
    (1 / (4 * (π : ℂ) ^ 2)) *
        ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ K},
          hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (K - m₁) /
            ((m₁ : ℂ) * ((K : ℂ) - m₁)) =
      (1 / (2 * (π : ℂ) ^ 2 * (K : ℂ) ^ 2)) *
        ∫ x in (0 : ℝ)..1,
          ((qReg x : ℂ) ^ 2 + (hillPrimQCentered qReg x : ℂ) * ((deriv qReg x : ℝ) : ℂ)) *
            Complex.exp (-2 * π * I * K * x) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  obtain ⟨hQ_ac, hQ_der⟩ := ac_and_deriv_hillPrimQCentered hq_int
  let Qc : ℝ → ℂ := fun x ↦ (hillPrimQCentered qReg x : ℂ)
  have hconv := hasSum_fourierCoeffOn_mul (memLp_two_of_ac hQ_ac) (memLp_two_of_ac hQ_ac) K
  let g : ℤ → ℂ := fun m ↦ if m = 0 ∨ m = K then 0
    else hillFourierCoeff qReg m * hillFourierCoeff qReg (K - m) / ((m : ℂ) * ((K : ℂ) - m))
  have hterm (m : ℤ) : fourierCoeffOn zero_lt_one Qc m * fourierCoeffOn zero_lt_one Qc (K - m) =
      (-1 / (4 * (π : ℂ) ^ 2)) * g m := by
    rw [fourierCoeffOn_hillPrimQCentered hq_int hc0 m,
      fourierCoeffOn_hillPrimQCentered hq_int hc0 (K - m)]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [g]
    · rcases eq_or_ne m K with rfl | hmK
      · simp [g]
      · have hsub0 : K - m ≠ 0 := sub_ne_zero.mpr hmK.symm
        simp only [g, hm0, hmK, hsub0, or_self, ↓reduceIte, Int.cast_sub]
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
        have hKmC : (K : ℂ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmK.symm)
        field_simp; ring_nf; rw [I_sq]; ring
  have hneg4pi : (-1 / (4 * (π : ℂ) ^ 2) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hg_sum : Summable g :=
    ((hconv.summable.congr hterm).mul_left (-1 / (4 * (π : ℂ) ^ 2))⁻¹).congr fun m ↦
      inv_mul_cancel_left₀ hneg4pi (g m)
  have hparseval : (1 / (4 * (π : ℂ) ^ 2)) *
      (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ K},
        hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (K - m₁) /
          ((m₁ : ℂ) * ((K : ℂ) - m₁))) =
      -fourierCoeffOn zero_lt_one (fun x ↦ Qc x * Qc x) K := by
    have hsub_eq : (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ K},
        hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (K - m₁) /
          ((m₁ : ℂ) * ((K : ℂ) - m₁))) = ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ K}, g m₁.1 :=
      tsum_congr fun m₁ ↦ by simp [g, m₁.2.1, m₁.2.2]
    have hcompl : ∀ m : ℤ, ¬(m ≠ 0 ∧ m ≠ K) → g m = 0 := fun m hm ↦ by
      rcases not_and_or.1 hm with h1 | h2 <;> simp [g, not_ne_iff.1 ‹_›]
    rw [hsub_eq, tsum_subtype_eq_tsum_of_zero_compl hcompl]
    have hhas := hg_sum.hasSum.mul_left (-1 / (4 * (π : ℂ) ^ 2))
    have heq := hhas.unique (hconv.congr_fun fun m ↦ (hterm m).symm)
    have hpi : (4 * (π : ℂ) ^ 2) ≠ 0 := by simp [Real.pi_ne_zero]
    change (1 / (4 * (π : ℂ) ^ 2)) * ∑' m : ℤ, g m =
      -fourierCoeffOn zero_lt_one (fun x ↦ Qc x * Qc x) K
    rw [← heq]; field_simp
  rw [hparseval]
  have hQ01 : Qc 0 = Qc 1 := by simp [Qc, hillPrimQCentered_def, hillPrimQ_one_of_zero hc0]
  have hQ2_ac : AbsolutelyContinuousOnInterval (fun x ↦ Qc x * Qc x) 0 1 :=
    (hQ_ac.prodMk hQ_ac).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hQ2_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ Qc x * Qc x) (2 * Qc t * (qReg t : ℂ)) t := by
    filter_upwards [hQ_der] with t ht hmem using by convert (ht hmem).mul (ht hmem) using 1; ring
  have hibp1 := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hQ2_ac hQ2_der
    (show Qc 0 * Qc 0 = Qc 1 * Qc 1 by rw [hQ01]) K
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul] at hibp1
  let F : ℝ → ℂ := fun x ↦ Qc x * (qReg x : ℂ)
  have hq_ac_c := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hq_der_c : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ (qReg x : ℂ)) ((deriv qReg t : ℝ) : ℂ) t := by
    filter_upwards [hac.ae_differentiableAt] with t ht hmem using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  have hF_ac : AbsolutelyContinuousOnInterval F 0 1 :=
    (hQ_ac.prodMk hq_ac_c).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hF_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt F ((qReg t : ℂ) ^ 2 + Qc t * ((deriv qReg t : ℝ) : ℂ)) t := by
    filter_upwards [hQ_der, hq_der_c] with t ht1 ht2 hmem using by
      convert (ht1 hmem).mul (ht2 hmem) using 1; ring
  have hF01 : F 0 = F 1 := by
    have hq01 : qReg 0 = qReg 1 := by simpa using (hper 0).symm
    simp [F, hQ01, hq01]
  have hibp2 := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hF_ac hF_der hF01 K
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul] at hibp2
  have h2F : fourierCoeffOn zero_lt_one (fun x ↦ 2 * Qc x * (qReg x : ℂ)) K =
      2 * fourierCoeffOn zero_lt_one F K := by
    simpa [F, mul_assoc] using fourierCoeffOn.const_mul F 2 K zero_lt_one
  rw [h2F] at hibp1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKC : (K : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hK
  have hneK : (2 * π * I * K : ℂ) ≠ 0 := by simp [hpi, hKC]
  have hFK : fourierCoeffOn zero_lt_one F K =
      fourierCoeffOn zero_lt_one
        (fun t ↦ (qReg t : ℂ) ^ 2 + Qc t * ((deriv qReg t : ℝ) : ℂ)) K / (2 * π * I * K) :=
    eq_div_of_mul_eq hneK (by linear_combination -hibp2)
  have hQ2K : -fourierCoeffOn zero_lt_one (fun x ↦ Qc x * Qc x) K =
      (1 / (2 * (π : ℂ) ^ 2 * (K : ℂ) ^ 2)) *
        fourierCoeffOn zero_lt_one
          (fun t ↦ (qReg t : ℂ) ^ 2 + Qc t * ((deriv qReg t : ℝ) : ℂ)) K := by
    have h1 : fourierCoeffOn zero_lt_one (fun x ↦ Qc x * Qc x) K =
        (2 * fourierCoeffOn zero_lt_one F K) / (2 * π * I * K) :=
      eq_div_of_mul_eq hneK (by linear_combination -hibp1)
    rw [h1, hFK]; field_simp; ring_nf; rw [I_sq]; ring
  rw [hQ2K, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_comm (Complex.exp _) _]; congr 2; push_cast; ring

/-- For a `1`-periodic absolutely continuous potential with `c₀ = 0`, the `b₁` convolution sum is
`o(K⁻²)` as `K → ∞` ((2.18)–(2.20)). -/
theorem isLittleO_tsum_b1_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    (fun K : ℕ ↦ ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      hillFourierCoeff qReg m₁ * hillFourierCoeff qReg ((K : ℤ) - m₁) /
        ((m₁ : ℂ) * ((K : ℂ) - m₁))) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  let g : ℝ → ℂ := fun x ↦
    (qReg x : ℂ) ^ 2 + (hillPrimQCentered qReg x : ℂ) * ((deriv qReg x : ℝ) : ℂ)
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  obtain ⟨hQ_ac, _⟩ := ac_and_deriv_hillPrimQCentered hq_int
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (((Complex.continuous_ofReal.comp_continuousOn hac.continuousOn).pow 2).intervalIntegrable).add
      ((intervalIntegrable_ofReal hac.intervalIntegrable_deriv).continuousOn_mul
        hQ_ac.continuousOn)
  have hrl : Tendsto (fun K : ℕ ↦
      ∫ x in (0 : ℝ)..1, g x * Complex.exp (-2 * π * I * (K : ℂ) * x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun K : ℕ ↦ 2 * π * (K : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact ((tendsto_integral_Icc_mul_cexp_neg_atTop hg_int).comp hmul).congr fun K ↦ by
      rw [Function.comp_apply]
      exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; push_cast; ring
  have hlim := hrl.const_mul 2; rw [mul_zero] at hlim
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε, eventually_ge_atTop 1] with K hK1 hKge
  rw [dist_zero_right] at hK1
  have hid := tsum_b1_eq_integral_of_ac hper hac hc0 (K : ℤ) (by omega)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
      hillFourierCoeff qReg m₁ * hillFourierCoeff qReg ((K : ℤ) - m₁) /
        ((m₁ : ℂ) * ((K : ℂ) - m₁))) =
      ((K : ℂ) ^ 2)⁻¹ *
        (2 * ∫ x in (0 : ℝ)..1, g x * Complex.exp (-2 * π * I * (K : ℂ) * x)) := by
    have hmul := congrArg (fun z : ℂ ↦ 4 * (π : ℂ) ^ 2 * z) hid
    simp only [Int.cast_natCast] at hmul
    have hmul' : (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff qReg m₁ * hillFourierCoeff qReg ((K : ℤ) - m₁) /
          ((m₁ : ℂ) * ((K : ℂ) - m₁))) =
        (4 * (π : ℂ) ^ 2) * ((1 / (2 * (π : ℂ) ^ 2 * (K : ℂ) ^ 2)) *
          ∫ x in (0 : ℝ)..1, g x * Complex.exp (-2 * π * I * (K : ℂ) * x)) := by
      calc _ = 4 * (π : ℂ) ^ 2 * ((1 / (4 * (π : ℂ) ^ 2)) * _) := by field_simp
        _ = _ := hmul
    rw [hmul']; field_simp; ring
  rw [hsum_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hK1.le (by positivity)

/-- Reflected `-K` asymptotics for the `b'₁` convolution sum ((2.21)). -/
theorem isLittleO_tsum_b1_neg_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    (fun K : ℕ ↦ ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
      hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (-(K : ℤ) - m₁) /
        ((m₁ : ℂ) * (-(K : ℂ) - m₁))) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hb1 := isLittleO_tsum_b1_of_ac hper hac hc0
  rw [Asymptotics.isLittleO_iff] at hb1 ⊢; intro ε hε
  filter_upwards [hb1 hε] with K hK
  have hconj : (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
      hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (-(K : ℤ) - m₁) /
        ((m₁ : ℂ) * (-(K : ℂ) - m₁))) =
      star (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff qReg m₁ * hillFourierCoeff qReg ((K : ℤ) - m₁) /
          ((m₁ : ℂ) * ((K : ℂ) - m₁))) := by
    rw [← (forbidTwoNegEquiv (K : ℤ)).tsum_eq, Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [forbidTwoNegEquiv_apply, hillFourierCoeff_neg]
    have h2 : hillFourierCoeff qReg (-(K : ℤ) - -m₁.1) =
        (starRingEnd ℂ) (hillFourierCoeff qReg ((K : ℤ) - m₁.1)) := by
      rw [show -(K : ℤ) - -m₁.1 = -((K : ℤ) - m₁.1) by ring]; exact hillFourierCoeff_neg qReg _
    rw [h2]; simp only [map_div₀, map_mul, map_sub, map_intCast, map_natCast, Int.cast_neg]
    congr 1; ring
  rw [hconj, norm_star]; exact hK

private lemma tsum_forbidPm_symm {K : ℤ} (hK : K ≠ 0) {f : ℤ → ℂ} (hf : ∀ m : ℤ, f (-m) = f m)
    (hs : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ K} ↦ f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1)))) :
    (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1))) =
      -(f K / (2 * (K : ℂ) ^ 2)) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K},
          f m.1 / (((K : ℂ) - m.1) * ((K : ℂ) + m.1)) := by
  let g : {m : ℤ // m ≠ 0 ∧ m ≠ K} → ℂ := fun m ↦ f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1))
  let e : Unit ⊕ {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} ≃ {m : ℤ // m ≠ 0 ∧ m ≠ K} :=
    { toFun := fun
        | .inl () => ⟨-K, neg_ne_zero.mpr hK, fun h ↦ hK (by omega)⟩
        | .inr m => ⟨m.1, m.2.1, m.2.2.1⟩
      invFun := fun m ↦ if hm : m.1 = -K then .inl () else .inr ⟨m.1, m.2.1, m.2.2, hm⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | m
        · dsimp; rw [dite_eq_left rfl]
        · dsimp; rw [dite_eq_right m.2.2.2]
      right_inv := fun m ↦ by
        ext; rcases m with ⟨m, hm0, hmK⟩; dsimp; split_ifs <;> subst_vars <;> rfl }
  have hs_pm : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} ↦ g (e (.inr m))) :=
    (e.summable_iff.mpr hs).comp_injective Sum.inr_injective
  have hunit : HasSum ((fun x ↦ g (e x)) ∘ Sum.inl) (g (e (.inl ()))) := by
    have h1 := hasSum_fintype ((fun x ↦ g (e x)) ∘ Sum.inl)
    rwa [Finset.univ_unique, Finset.sum_singleton] at h1
  have hsplit : (∑' m, g m) = g (e (.inl ())) +
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K}, g ⟨m.1, m.2.1, m.2.2.1⟩ :=
    ((e.hasSum_iff (f := g)).mp (HasSum.sum hunit hs_pm.hasSum)).tsum_eq
  have hnegK : g (e (.inl ())) = -(f K / (2 * (K : ℂ) ^ 2)) := by
    simp only [g, e, Equiv.coe_fn_mk, Int.cast_neg, hf, sub_neg_eq_add]
    have hKC : (K : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hK; field_simp; ring
  let negPm : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} ≃ {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} :=
    { toFun := fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2.1,
        fun h ↦ m.2.2.2 (by omega), fun h ↦ m.2.2.1 (by omega)⟩
      invFun := fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2.1,
        fun h ↦ m.2.2.2 (by omega), fun h ↦ m.2.2.1 (by omega)⟩
      left_inv := fun m ↦ Subtype.ext (neg_neg _)
      right_inv := fun m ↦ Subtype.ext (neg_neg _) }
  let gp : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} → ℂ := fun m ↦ g ⟨m.1, m.2.1, m.2.2.1⟩
  let hsym_fn : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} → ℂ :=
    fun m ↦ f m.1 / (((K : ℂ) - m.1) * ((K : ℂ) + m.1))
  have hgp_neg_sum : Summable (fun m ↦ gp (negPm m)) := negPm.summable_iff.mpr hs_pm
  have hpair (m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K}) : gp m + gp (negPm m) = 2 * hsym_fn m := by
    simp only [gp, g, hsym_fn, negPm, Equiv.coe_fn_mk, Int.cast_neg, hf, sub_neg_eq_add]
    have hm0 : (m.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr m.2.1
    have hKm : (K : ℂ) - m.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast m.2.2.1.symm)
    have hKpm : (K : ℂ) + m.1 ≠ 0 := fun h ↦
      m.2.2.2 (by exact_mod_cast eq_neg_of_add_eq_zero_right h)
    field_simp; ring
  have h2s : Summable hsym_fn := ((hs_pm.add hgp_neg_sum).congr hpair).mul_left (2⁻¹ : ℂ) |>.congr
    fun _ ↦ inv_mul_cancel_left₀ (two_ne_zero (α := ℂ)) _
  have h2eq : 2 * (∑' m, gp m) = 2 * ∑' m, hsym_fn m := by
    calc 2 * (∑' m, gp m) = (∑' m, gp m) + ∑' m, gp (negPm m) := by rw [negPm.tsum_eq]; ring
      _ = ∑' m, (gp m + gp (negPm m)) := (hs_pm.hasSum.add hgp_neg_sum.hasSum).tsum_eq.symm
      _ = ∑' m, 2 * hsym_fn m := tsum_congr hpair
      _ = 2 * ∑' m, hsym_fn m := (h2s.hasSum.mul_left 2).tsum_eq
  change (∑' m, g m) = _; rw [hsplit, hnegK, mul_left_cancel₀ (two_ne_zero (α := ℂ)) h2eq]

/-- Exact Parseval / integration-by-parts formula for the `a₁` series ((2.33)). -/
theorem tsum_a1_eq_integral_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0)
    (K : ℤ) (hK : K ≠ 0) :
    (1 / (4 * (π : ℂ) ^ 2)) *
        ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ K},
          hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (-m₁) /
            ((m₁ : ℂ) * ((K : ℂ) - m₁)) =
      ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2 -
        2 * (hillFourierCoeff qReg K * hillFourierCoeff qReg (-K)) /
          (2 * (π : ℂ) * (K : ℂ)) ^ 2 +
        (1 / (2 * (π : ℂ) * (K : ℂ)) ^ 2) *
          ∫ x in (0 : ℝ)..1,
            hillPrimGPosCentered qReg K x * ((deriv qReg x : ℝ) : ℂ) *
              Complex.exp (2 * π * I * K * x) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  have hc_sq := (hasSum_sq_fourierCoeffOn zero_lt_one (memLp_two_of_ac
    (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac))).summable
  have hsa1 : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ K} ↦
      (hillFourierCoeff qReg m.1 * hillFourierCoeff qReg (-m.1)) /
        ((m.1 : ℂ) * ((K : ℂ) - m.1))) := by
    refine Summable.of_norm_bounded (hc_sq.comp_injective Subtype.val_injective) fun m ↦ ?_
    have hm1 : 1 ≤ |(m.1 : ℝ)| := by exact_mod_cast Int.one_le_abs m.2.1
    have hKm1 : 1 ≤ |(K : ℝ) - m.1| := by
      have : K - m.1 ≠ 0 := sub_ne_zero.mpr m.2.2.symm; exact_mod_cast Int.one_le_abs this
    have hden : (1 : ℝ) ≤ |(m.1 : ℝ)| * |(K : ℝ) - m.1| := by nlinarith
    rw [norm_div, norm_mul, norm_hillFourierCoeff_neg, ← sq, Complex.norm_mul,
      Complex.norm_intCast, show ((K : ℂ) - m.1) = ((K - m.1 : ℤ) : ℂ) by push_cast; rfl,
      Complex.norm_intCast, Int.cast_sub]
    exact div_le_self (sq_nonneg _) hden
  have hsym := tsum_forbidPm_symm hK
    (f := fun m ↦ hillFourierCoeff qReg m * hillFourierCoeff qReg (-m))
    (fun m ↦ by rw [neg_neg, mul_comm]) hsa1
  let Gc : ℝ → ℂ := hillPrimGPosCentered qReg K
  obtain ⟨hG_ac, hG_der⟩ := ac_and_deriv_hillPrimGPosCentered hq_int K
  have hconv := hasSum_fourierCoeffOn_mul (memLp_two_of_ac hG_ac) (memLp_two_of_ac hG_ac) (-2 * K)
  let hpm : ℤ → ℂ := fun m ↦ if m = 0 ∨ m = K ∨ m = -K then 0
    else hillFourierCoeff qReg m * hillFourierCoeff qReg (-m) / (((K : ℂ) - m) * ((K : ℂ) + m))
  have hterm (j : ℤ) :
      fourierCoeffOn zero_lt_one Gc j * fourierCoeffOn zero_lt_one Gc (-2 * K - j) =
        (-1 / (4 * (π : ℂ) ^ 2)) * hpm (j + K) := by
    rw [fourierCoeffOn_hillPrimGPosCentered hq_int K j,
      fourierCoeffOn_hillPrimGPosCentered hq_int K (-2 * K - j)]
    by_cases hj0 : j = 0
    · simp [hj0, hpm]
    · by_cases hj2 : -2 * K - j = 0
      · have hjK : j + K = -K := by omega
        simp only [hj0, hj2, ↓reduceIte, mul_zero, hpm, hjK, or_true]
      · by_cases hjK0 : j + K = 0
        · simp only [hj0, hj2, ↓reduceIte, hpm, hjK0, true_or, hc0, zero_div, zero_mul, mul_zero]
        · have hmK : j + K ≠ K := fun h ↦ hj0 (by omega)
          have hmnK : j + K ≠ -K := fun h ↦ hj2 (by omega)
          simp only [hj0, hj2, hjK0, hmK, hmnK, or_self, ↓reduceIte, hpm]
          rw [show -2 * K - j + K = -(j + K) by ring]
          have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hjC : (j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj0
          have h2Kj : 2 * (K : ℂ) + j ≠ 0 := by
            have : 2 * K + j ≠ 0 := by omega
            exact_mod_cast this
          have hj2_eq : ((-2 * K - j : ℤ) : ℂ) = -(2 * (K : ℂ) + j) := by push_cast; ring
          have h1_eq : (K : ℂ) - ((j + K : ℤ) : ℂ) = -(j : ℂ) := by push_cast; ring
          have h2_eq : (K : ℂ) + ((j + K : ℤ) : ℂ) = 2 * (K : ℂ) + j := by push_cast; ring
          rw [hj2_eq, h1_eq, h2_eq]; field_simp; ring_nf; rw [I_sq]; ring
  have hneg4pi : (-1 / (4 * (π : ℂ) ^ 2) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hhpm_shift_sum : Summable (fun j : ℤ ↦ hpm (j + K)) :=
    ((hconv.summable.congr hterm).mul_left (-1 / (4 * (π : ℂ) ^ 2))⁻¹).congr fun j ↦
      inv_mul_cancel_left₀ hneg4pi (hpm (j + K))
  have hpm_tsum : (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K},
      hillFourierCoeff qReg m.1 * hillFourierCoeff qReg (-m.1) /
        (((K : ℂ) - m.1) * ((K : ℂ) + m.1))) =
      -(4 * (π : ℂ) ^ 2) * fourierCoeffOn zero_lt_one (fun x ↦ Gc x * Gc x) (-2 * K) := by
    have heq1 : (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K},
        hillFourierCoeff qReg m.1 * hillFourierCoeff qReg (-m.1) /
          (((K : ℂ) - m.1) * ((K : ℂ) + m.1))) =
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K}, hpm m.1 :=
      tsum_congr fun m ↦ by simp [hpm, m.2.1, m.2.2.1, m.2.2.2]
    have hcompl : ∀ m : ℤ, ¬(m ≠ 0 ∧ m ≠ K ∧ m ≠ -K) → hpm m = 0 := fun m hm ↦ by
      push Not at hm; by_cases h0 : m = 0
      · simp [hpm, h0]
      · by_cases h1 : m = K
        · simp [hpm, h1]
        · simp [hpm, hm h0 h1]
    have hsub : (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K},
        hillFourierCoeff qReg m.1 * hillFourierCoeff qReg (-m.1) /
          (((K : ℂ) - m.1) * ((K : ℂ) + m.1))) = ∑' m : ℤ, hpm m := by
      rw [heq1, tsum_subtype_eq_tsum_of_zero_compl hcompl]
    have hhas' : HasSum (fun j : ℤ ↦ (-1 / (4 * (π : ℂ) ^ 2)) * hpm (j + K))
        ((-1 / (4 * (π : ℂ) ^ 2)) * ∑' m : ℤ, hpm m) := by
      rw [← (Equiv.addRight K).tsum_eq hpm]
      exact hhpm_shift_sum.hasSum.mul_left (-1 / (4 * (π : ℂ) ^ 2))
    have heq := hhas'.unique (hconv.congr_fun fun j ↦ (hterm j).symm)
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hsub]
    change ∑' m : ℤ, hpm m = -(4 * (π : ℂ) ^ 2) *
      fourierCoeffOn zero_lt_one (fun x ↦ Gc x * Gc x) (-2 * K)
    rw [← heq]; field_simp
  have hG01 : Gc 0 = Gc 1 := by simp [Gc, hillPrimGPosCentered_def]
  have hG2_ac : AbsolutelyContinuousOnInterval (fun x ↦ Gc x * Gc x) 0 1 :=
    (hG_ac.prodMk hG_ac).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  let dGc : ℝ → ℂ := fun t ↦
    (qReg t : ℂ) * Complex.exp (-2 * π * I * K * t) - hillFourierCoeff qReg K
  have hG2_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ Gc x * Gc x) (2 * Gc t * dGc t) t := by
    filter_upwards [hG_der] with t ht hmem using by
      convert (ht hmem).mul (ht hmem) using 1; dsimp [dGc]; ring
  have hibp1 := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hG2_ac hG2_der
    (show Gc 0 * Gc 0 = Gc 1 * Gc 1 by rw [hG01]) (-2 * K)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hibp1
  let H : ℝ → ℂ := fun x ↦ Gc x * (qReg x : ℂ)
  have hq_ac_c := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hq_der_c : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun x ↦ (qReg x : ℂ)) ((deriv qReg t : ℝ) : ℂ) t := by
    filter_upwards [hac.ae_differentiableAt] with t ht hmem using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem)).hasDerivAt
  have hH_ac : AbsolutelyContinuousOnInterval H 0 1 :=
    (hG_ac.prodMk hq_ac_c).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hH_der : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt H (dGc t * (qReg t : ℂ) + Gc t * ((deriv qReg t : ℝ) : ℂ)) t := by
    filter_upwards [hG_der, hq_der_c] with t ht1 ht2 hmem using (ht1 hmem).mul (ht2 hmem)
  have hH01 : H 0 = H 1 := by
    have hq01 : qReg 0 = qReg 1 := by simpa using (hper 0).symm
    simp [H, hG01, hq01]
  have hibp2 := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints zero_lt_one hH_ac hH_der
    hH01 (-K)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, smul_eq_mul,
    Int.cast_neg] at hibp2
  have hsplit_fc : fourierCoeffOn zero_lt_one (fun t ↦ 2 * Gc t * dGc t) (-2 * K) =
      2 * fourierCoeffOn zero_lt_one H (-K) -
        2 * hillFourierCoeff qReg K * fourierCoeffOn zero_lt_one Gc (-2 * K) := by
    have hcexp : Continuous (fun t : ℝ ↦ Complex.exp (-2 * π * I * K * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have he1 : IntervalIntegrable (fun t ↦ 2 * (H t * Complex.exp (-2 * π * I * K * t)))
        volume 0 1 :=
      ((hH_ac.continuousOn.intervalIntegrable (μ := volume)).mul_continuousOn
        hcexp.continuousOn).const_mul 2
    have he2 : IntervalIntegrable (fun t ↦ 2 * hillFourierCoeff qReg K * Gc t) volume 0 1 :=
      (hG_ac.continuousOn.intervalIntegrable (μ := volume)).const_mul
        (2 * hillFourierCoeff qReg K)
    have hfun : (fun t ↦ 2 * Gc t * dGc t) =
        fun t ↦ 2 * (H t * Complex.exp (-2 * π * I * K * t)) -
          2 * hillFourierCoeff qReg K * Gc t := by ext t; dsimp [H, dGc]; ring
    rw [hfun, TauCeti.fourierCoeffOn_sub zero_lt_one he1 he2 (-2 * K),
      fourierCoeffOn.const_mul, fourierCoeffOn.const_mul]
    congr 2; rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← mul_assoc, mul_comm _ (H t), mul_assoc, ← Complex.exp_add, mul_comm (H t) _]
    congr 2; push_cast; ring
  have hGc_2K : fourierCoeffOn zero_lt_one Gc (-2 * K) =
      hillFourierCoeff qReg (-K) / (-4 * π * I * K) := by
    have h2K0 : -2 * K ≠ 0 := by omega
    rw [fourierCoeffOn_hillPrimGPosCentered hq_int K (-2 * K)]
    simp only [h2K0, ↓reduceIte, show -2 * K + K = -K by ring]; congr 1; push_cast; ring
  have hdGc_fc : fourierCoeffOn zero_lt_one
      (fun t ↦ dGc t * (qReg t : ℂ) + Gc t * ((deriv qReg t : ℝ) : ℂ)) (-K) =
      ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) -
        hillFourierCoeff qReg K * hillFourierCoeff qReg (-K) +
        ∫ x in (0 : ℝ)..1, Gc x * ((deriv qReg x : ℝ) : ℂ) * Complex.exp (2 * π * I * K * x) := by
    have hcexp : Continuous (fun t : ℝ ↦ Complex.exp (-2 * π * I * K * t)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hi1 : IntervalIntegrable (fun t ↦ dGc t * (qReg t : ℂ)) volume 0 1 :=
      (((intervalIntegrable_ofReal hq_int).mul_continuousOn hcexp.continuousOn).sub
        (intervalIntegrable_const (c := hillFourierCoeff qReg K))).mul_continuousOn
        hq_ac_c.continuousOn
    have hi2 := (intervalIntegrable_ofReal hac.intervalIntegrable_deriv).continuousOn_mul
      hG_ac.continuousOn
    rw [TauCeti.fourierCoeffOn_add zero_lt_one hi1 hi2 (-K)]
    have hpart2 : fourierCoeffOn zero_lt_one (fun t ↦ Gc t * ((deriv qReg t : ℝ) : ℂ)) (-K) =
        ∫ x in (0 : ℝ)..1, Gc x * ((deriv qReg x : ℝ) : ℂ) * Complex.exp (2 * π * I * K * x) := by
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply, neg_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [mul_comm (Complex.exp _) _]; congr 2; push_cast; ring
    have hpart1 : fourierCoeffOn zero_lt_one (fun t ↦ dGc t * (qReg t : ℂ)) (-K) =
        ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) -
          hillFourierCoeff qReg K * hillFourierCoeff qReg (-K) := by
      have hj1 : IntervalIntegrable
          (fun t ↦ (qReg t : ℂ) ^ 2 * Complex.exp (-2 * π * I * K * t)) volume 0 1 :=
        (hq_ac_c.continuousOn.pow 2).intervalIntegrable.mul_continuousOn
          hcexp.continuousOn
      have hj2 := (intervalIntegrable_ofReal hq_int).const_mul (hillFourierCoeff qReg K)
      have hd_eq : (fun t ↦ dGc t * (qReg t : ℂ)) =
          fun t ↦ (qReg t : ℂ) ^ 2 * Complex.exp (-2 * π * I * K * t) -
            hillFourierCoeff qReg K * (qReg t : ℂ) := by ext t; dsimp [dGc]; ring
      rw [hd_eq, TauCeti.fourierCoeffOn_sub zero_lt_one hj1 hj2 (-K),
        fourierCoeffOn.const_mul, ← hillFourierCoeff_def]
      congr 1; rw [fourierCoeffOn_eq_integral, ← intervalIntegral.integral_ofReal]
      simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply, neg_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [mul_comm _ ((qReg x : ℂ) ^ 2 * _), mul_assoc, ← Complex.exp_add]
      have hexp0 : Complex.exp ((-2 * π * I * (K : ℂ) * x) +
          (2 * π * I * (K : ℂ) * x / ((1 : ℝ) : ℂ))) = 1 := by
        have : (-2 * (π : ℂ) * I * K * x) + (2 * π * I * K * x / ((1 : ℝ) : ℂ)) = 0 := by
          simp
        rw [this, Complex.exp_zero]
      rw [hexp0, mul_one]; push_cast; rfl
    rw [hpart1, hpart2]
  rw [hsym, hpm_tsum]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKC : (K : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hK
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  rw [hdGc_fc] at hibp2; rw [hsplit_fc, hGc_2K] at hibp1
  have hH_val : fourierCoeffOn zero_lt_one H (-K) =
      (((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) -
        hillFourierCoeff qReg K * hillFourierCoeff qReg (-K) +
        ∫ x in (0 : ℝ)..1, Gc x * ((deriv qReg x : ℝ) : ℂ) * Complex.exp (2 * π * I * K * x)) /
      (2 * π * I * -(K : ℂ)) :=
    eq_div_of_mul_eq (by simp [hpi, hKC]) (by linear_combination -hibp2)
  have hG2_val : fourierCoeffOn zero_lt_one (fun x ↦ Gc x * Gc x) (-2 * K) =
      (2 * fourierCoeffOn zero_lt_one H (-K) -
        2 * hillFourierCoeff qReg K * (hillFourierCoeff qReg (-K) / (-4 * π * I * K))) /
      (2 * π * I * (-2 * (K : ℂ))) :=
    eq_div_of_mul_eq (by simp [hpi, hKC]) (by linear_combination -hibp1)
  rw [hG2_val, hH_val]; dsimp only [Gc]; field_simp; ring_nf; rw [I_sq]; ring

/-- For a `1`-periodic absolutely continuous potential with `c₀ = 0`, the `a₁` series satisfies
`(4π²)⁻¹ ∑_{m₁ ≠ 0, K} c_{m₁} c_{-m₁} / (m₁ (K - m₁)) = +(∫₀¹ q²) / (2π K)² + o(K⁻²)` as `K → ∞`
((2.32), (2.33)). -/
theorem isLittleO_tsum_a1_of_ac {qReg : ℝ → ℝ} (hper : Function.Periodic qReg 1)
    (hac : AbsolutelyContinuousOnInterval qReg 0 1) (hc0 : hillFourierCoeff qReg 0 = 0) :
    (fun K : ℕ ↦
      (1 / (4 * (π : ℂ) ^ 2)) *
        (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
          hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (-m₁) /
            ((m₁ : ℂ) * ((K : ℂ) - m₁))) -
      ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hq_int : IntervalIntegrable qReg volume 0 1 := hac.continuousOn.intervalIntegrable
  have hrem_int : Tendsto (fun K : ℕ ↦
      ∫ x in (0 : ℝ)..1, hillPrimGPosCentered qReg (K : ℤ) x * ((deriv qReg x : ℝ) : ℂ) *
        Complex.exp (2 * π * I * (K : ℂ) * x)) atTop (𝓝 0) :=
    (tendsto_integral_hillPrimGPosCentered_mul_atTop hq_int
      (intervalIntegrable_ofReal hac.intervalIntegrable_deriv) 1).congr fun K ↦ by
        simp [mul_one]
  have hcK : Tendsto (fun K : ℕ ↦
      hillFourierCoeff qReg (K : ℤ) * hillFourierCoeff qReg (-(K : ℤ))) atTop (𝓝 0) := by
    have h1 := tendsto_hillFourierCoeff_atTop hq_int
    have h2 : Tendsto (fun K : ℕ ↦ hillFourierCoeff qReg (-(K : ℤ))) atTop (𝓝 0) := by
      have hs := (continuous_star.tendsto (0 : ℂ)).comp h1
      rw [star_zero] at hs
      exact hs.congr fun K ↦ (hillFourierCoeff_neg qReg (K : ℤ)).symm
    simpa using h1.mul h2
  have hnum : Tendsto (fun K : ℕ ↦
      (1 / (4 * (π : ℂ) ^ 2)) *
        (-2 * (hillFourierCoeff qReg (K : ℤ) * hillFourierCoeff qReg (-(K : ℤ))) +
          ∫ x in (0 : ℝ)..1, hillPrimGPosCentered qReg (K : ℤ) x * ((deriv qReg x : ℝ) : ℂ) *
            Complex.exp (2 * π * I * (K : ℂ) * x))) atTop (𝓝 0) := by
    have h3 := hcK.const_mul (-2 : ℂ); rw [mul_zero] at h3
    have h34 := (h3.add hrem_int).const_mul (1 / (4 * (π : ℂ) ^ 2) : ℂ)
    rw [zero_add, mul_zero] at h34
    exact h34.congr fun K ↦ by simp [mul_assoc]
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hnum ε hε, eventually_ge_atTop 1] with K hK1 hKge
  rw [dist_zero_right] at hK1
  have hid := tsum_a1_eq_integral_of_ac hper hac hc0 (K : ℤ) (by omega)
  simp only [Int.cast_natCast] at hid
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (1 / (4 * (π : ℂ) ^ 2)) *
        (∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
          hillFourierCoeff qReg m₁ * hillFourierCoeff qReg (-m₁) /
            ((m₁ : ℂ) * ((K : ℂ) - m₁))) -
      ((∫ x in (0 : ℝ)..1, qReg x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2 =
      ((K : ℂ) ^ 2)⁻¹ *
        ((1 / (4 * (π : ℂ) ^ 2)) *
          (-2 * (hillFourierCoeff qReg (K : ℤ) * hillFourierCoeff qReg (-(K : ℤ))) +
            ∫ x in (0 : ℝ)..1, hillPrimGPosCentered qReg (K : ℤ) x * ((deriv qReg x : ℝ) : ℂ) *
              Complex.exp (2 * π * I * (K : ℂ) * x))) := by
    rw [hid]; field_simp; ring
  rw [hdiff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hK1.le (by positivity)

end Papers.arxiv_1504_06547
