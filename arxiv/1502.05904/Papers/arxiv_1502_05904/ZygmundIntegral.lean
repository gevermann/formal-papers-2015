module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Pukhta, "Zygmund's type inequality to
   the polar derivative of a polynomial", arXiv:1502.05904, https://arxiv.org/abs/1502.05904.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.Analysis.Polynomial.Flat
public import PaperLib.Analysis.Polynomial.RootsUnityLagrange
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1502_05904.ArestovInequality

/-!
# Unit-Circle $L^p$ Integrals, Shifted-Root Quadrature, and Zygmund's Inequality

This module formalizes the unit-circle $L^p$ integral infrastructure, De Bruijn's constant,
shifted-root-of-unity derivative quadrature, Zygmund's $L^p$ derivative inequality with its
$p \to \infty$ Bernstein limit, the circle translation lower bound, and product-domain Minkowski
estimates from M. S. Pukhta, *Zygmund's type inequality to the polar derivative of a polynomial*
(`arXiv:1502.05904`), proved under standard Lean axioms:

1. **Unit-circle $L^p$ functional and De Bruijn's constant**: `circleLpIntegral` and
   `deBruijnConst`, rotation invariance, positivity of `deBruijnConst`, and exact bridges to
   `Polynomial.circleLpNorm` and `Real.circleAverage`.
2. **Shifted-root quadrature and Lemma 3**: the positive-weight interpolation formula over
   `Complex.shiftedRootsOfUnity n u`, the pointwise-in-$u$ polar derivative operator bound
   `integral_polar_deriv_op_le`, and the repaired double-integral bound
   `double_integral_conjReverse_deriv_add_le`.
3. **Zygmund's $L^p$ inequality**: `zygmund_circleLpNorm_derivative_le`, monomial sharpness
   `zygmund_circleLpNorm_derivative_monomial_eq`, and convergence `tendsto_circleLpNorm_atTop`
   recovering Bernstein's supremum bound.
4. **Translation lower bound and product Minkowski inequality**: `norm_one_add_exp_le_of_one_le`,
   `integral_rpow_norm_one_add_le_of_one_le_norm`, `double_integral_rpow_norm_add_le`, and
   `double_integral_conjReverse_add_le`.
5. **Counterexample to literal Lemma 3**: `counterexample_lemma3_literal` showing that the
   unrepaired printed Lemma 3 fails on $P(z) = z + 1$ at $n = 1, p = 2$.

## Main declarations

- `circleLpIntegral`, `circleLpIntegral_def`, `circleLpIntegral_eq_circleMap`,
  `circleLpIntegral_nonneg`, `circleLpIntegral_mul_right`, `circleLpIntegral_eval_eq`.
- `deBruijnConst`, `deBruijnConst_def`, `deBruijnConst_eq_inv_circleLpNorm`,
  `deBruijnConst_pos`, `deBruijnConst_mul_circleLpIntegral`.
- `sum_weight_smul_pow_shiftedRootsOfUnity`, `polar_deriv_op_eq_sum_shiftedRootsOfUnity`,
  `integral_polar_deriv_op_le`, `double_integral_conjReverse_deriv_add_le`,
  `double_integral_conjReverse_deriv_add_rpow_le`.
- `zygmund_integral_derivative_le`, `zygmund_circleLpIntegral_derivative_le`,
  `zygmund_circleLpNorm_derivative_le`, `zygmund_circleLpNorm_derivative_monomial_eq`,
  `tendsto_circleLpNorm_atTop`, `bernstein_circleSupNorm_of_zygmund`.
- `norm_one_add_exp_le_of_one_le`, `integral_rpow_norm_one_add_le_of_one_le_norm`,
  `mul_integral_rpow_one_add_le`, `double_integral_rpow_norm_add_le`,
  `double_integral_conjReverse_add_le`.
- `counterexample_lemma3_literal`.

## Source correspondence

- Section 1, Eq. (1.2) and lines 56–63: `zygmund_circleLpNorm_derivative_le`,
  `zygmund_circleLpNorm_derivative_monomial_eq`, `tendsto_circleLpNorm_atTop`,
  `bernstein_circleSupNorm_of_zygmund`.
- Section 1, Eq. (1.7): `deBruijnConst`, `deBruijnConst_pos`, `deBruijnConst_eq_inv_circleLpNorm`.
- Section 2, Lemma 3 (lines 220–225, repaired double integral with $e^{i\phi}$ and $2\pi$ factor):
  `double_integral_conjReverse_deriv_add_le`, `double_integral_conjReverse_deriv_add_rpow_le`,
  and `counterexample_lemma3_literal`.
- Section 3, Eq. (3.2) and lines 236–258: `norm_one_add_exp_le_of_one_le`,
  `integral_rpow_norm_one_add_le_of_one_le_norm`, `mul_integral_rpow_one_add_le`.
- Section 3, lines 295–305: `double_integral_rpow_norm_add_le`,
  `double_integral_conjReverse_add_le`.
  See `README.md#formalization-notes` for details on the statement discrepancy in Lemma 3
  (lines 220–225), which prints $e^{i\theta} P'(e^{i\theta})$ in place of
  $e^{i\phi} P'(e^{i\theta})$ inside the double integral and omits the factor $2\pi$ on the
  right-hand side (`counterexample_lemma3_literal`).
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_1502_05904

/-! ### Unit-Circle $L^p$ Integral Functional and De Bruijn's Constant -/

section CircleLpIntegral

private lemma circleMap_zero_one (θ : ℝ) :
    circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [circleMap]

/-- Unnormalized unit-circle $L^p$ integral functional
$\bigl(\int_0^{2\pi} |g(e^{i\theta})|^p\,d\theta\bigr)^{1/p}$. -/
@[expose] def circleLpIntegral (p : ℝ) (g : ℂ → ℂ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p)

/-- Unfolding equation for `circleLpIntegral`. -/
theorem circleLpIntegral_def (p : ℝ) (g : ℂ → ℂ) :
    circleLpIntegral p g =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := rfl

/-- Expression of `circleLpIntegral` using `circleMap 0 1`. -/
theorem circleLpIntegral_eq_circleMap (p : ℝ) (g : ℂ → ℂ) :
    circleLpIntegral p g =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 1 θ)‖ ^ p) ^ (1 / p) := by
  simp_rw [circleLpIntegral_def, circleMap_zero_one]

private lemma intervalIntegral_rpow_norm_nonneg (p : ℝ) (g : ℂ → ℂ) :
    0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _

/-- `circleLpIntegral` is always nonnegative. -/
@[simp] theorem circleLpIntegral_nonneg (p : ℝ) (g : ℂ → ℂ) : 0 ≤ circleLpIntegral p g :=
  Real.rpow_nonneg (intervalIntegral_rpow_norm_nonneg p g) _

/-- Raising `circleLpIntegral p g` to the power `p > 0` recovers the unit-circle integral. -/
theorem circleLpIntegral_rpow {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) :
    circleLpIntegral p g ^ p =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  rw [circleLpIntegral_def, one_div]
  exact Real.rpow_inv_rpow (intervalIntegral_rpow_norm_nonneg p g) hp.ne'

/-- For `p > 0`, the zero function has `circleLpIntegral` zero. -/
@[simp, grind =] theorem circleLpIntegral_zero {p : ℝ} (hp : 0 < p) :
    circleLpIntegral p (fun _ ↦ 0) = 0 := by
  simp [circleLpIntegral_def, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Negating a function preserves `circleLpIntegral`. -/
@[simp] theorem circleLpIntegral_neg (p : ℝ) (g : ℂ → ℂ) :
    circleLpIntegral p (fun z ↦ -g z) = circleLpIntegral p g := by
  simp [circleLpIntegral_def]

/-- Scalar homogeneity of `circleLpIntegral` for `p > 0`. -/
theorem circleLpIntegral_const_mul {p : ℝ} (hp : 0 < p) (c : ℂ) (g : ℂ → ℂ) :
    circleLpIntegral p (fun z ↦ c * g z) = ‖c‖ * circleLpIntegral p g := by
  rw [circleLpIntegral_def, circleLpIntegral_def]
  have hfun : (fun θ : ℝ ↦ ‖c * g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) =
      fun θ : ℝ ↦ ‖c‖ ^ p * ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
    ext θ
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [hfun, intervalIntegral.integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (intervalIntegral_rpow_norm_nonneg p g),
    one_div, Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- Rotation invariance of the unit-circle integral under right multiplication by a unimodular
complex number. -/
theorem integral_comp_exp_mul_eq {f : ℂ → ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I) * u) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hu_exp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at h
  have harg : (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I) * u)) =
      fun θ : ℝ ↦ f (circleMap 0 1 (θ + u.arg)) := by
    ext θ
    rw [circleMap_zero_one]
    congr 1
    conv_lhs => rhs; rw [← hu_exp]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have havg := Real.circleAverage_eq_integral_add (f := f) (c := (0 : ℂ)) (R := (1 : ℝ)) u.arg
  rw [Real.circleAverage_def, smul_eq_mul, smul_eq_mul] at havg
  have h2pi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have heq := mul_left_cancel₀ h2pi havg
  rw [harg, ← heq]
  simp_rw [circleMap_zero_one]

/-- Rotation invariance of `circleLpIntegral` under right multiplication by a unimodular factor. -/
theorem circleLpIntegral_mul_right (p : ℝ) (g : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    circleLpIntegral p (fun z ↦ g (z * u)) = circleLpIntegral p g := by
  rw [circleLpIntegral_def, circleLpIntegral_def]
  congr 1
  exact integral_comp_exp_mul_eq (f := fun z ↦ ‖g z‖ ^ p) hu

/-- Rotation invariance of `circleLpIntegral` under left multiplication by a unimodular factor. -/
theorem circleLpIntegral_mul_left (p : ℝ) (g : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    circleLpIntegral p (fun z ↦ g (u * z)) = circleLpIntegral p g := by
  simpa only [mul_comm] using circleLpIntegral_mul_right p g hu

/-- Relation between the unnormalized unit-circle integral of `|P(e^{iθ})|^p` and
`Real.circleAverage`. -/
theorem integral_rpow_norm_eval_eq_two_pi_mul_circleAverage (P : ℂ[X]) (p : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p =
      2 * Real.pi * Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ p) 0 1 := by
  rw [Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  simp_rw [circleMap_zero_one]

/-- Bridge between `circleLpIntegral` and `Polynomial.circleLpNorm`. -/
theorem circleLpIntegral_eval_eq (P : ℂ[X]) (p : ℝ) :
    circleLpIntegral p (fun z ↦ P.eval z) = (2 * Real.pi) ^ (1 / p) * P.circleLpNorm p := by
  rw [circleLpIntegral_def, integral_rpow_norm_eval_eq_two_pi_mul_circleAverage,
    Polynomial.circleLpNorm_def, one_div, Real.mul_rpow Real.two_pi_pos.le
      (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- De Bruijn's constant
$C_p = \bigl(\frac{1}{2\pi}\int_0^{2\pi} |1 + e^{i\theta}|^p\,d\theta\bigr)^{-1/p}$. -/
@[expose] def deBruijnConst (p : ℝ) : ℝ :=
  ((2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p) ^ (-1 / p)

/-- Unfolding equation for `deBruijnConst`. -/
theorem deBruijnConst_def (p : ℝ) :
    deBruijnConst p =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p) ^ (-1 / p) := rfl

/-- De Bruijn's constant is nonnegative for all `p : ℝ`. -/
@[simp] theorem deBruijnConst_nonneg (p : ℝ) : 0 ≤ deBruijnConst p := by
  rw [deBruijnConst_def]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral_rpow_norm_nonneg p (fun z ↦ 1 + z))) _

/-- Characterization of De Bruijn's constant as the reciprocal of `(1 + X).circleLpNorm p`. -/
theorem deBruijnConst_eq_inv_circleLpNorm (p : ℝ) :
    deBruijnConst p = ((1 + Polynomial.X : ℂ[X]).circleLpNorm p)⁻¹ := by
  rw [deBruijnConst_def, Polynomial.circleLpNorm_def]
  have havg : (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p =
      Real.circleAverage (fun z ↦ ‖(1 + Polynomial.X : ℂ[X]).eval z‖ ^ p) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [circleMap_zero_one]
  rw [havg, neg_div, one_div]
  exact Real.rpow_neg (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) p⁻¹

/-- Strict positivity of `circleLpIntegral p (fun z ↦ 1 + z)` for `p > 0`. -/
theorem circleLpIntegral_one_add_pos {p : ℝ} (hp : 0 < p) :
    0 < circleLpIntegral p (fun z ↦ 1 + z) := by
  have hcont : Continuous fun θ : ℝ ↦ ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hpos_on : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      0 < ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p := fun θ hθ ↦ by
    have him : 0 < ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)).im := by
      simpa [Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hne : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_im] at him
      exact lt_irrefl 0 him
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p
  have hhalf : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable 0 Real.pi) hpos_on Real.pi_pos
  have hrest : 0 ≤ ∫ θ in Real.pi..2 * Real.pi,
      ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  have hsplit : ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p =
      (∫ θ in (0 : ℝ)..Real.pi, ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p) +
        ∫ θ in Real.pi..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi)
      (hcont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  rw [circleLpIntegral_def]
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Strict positivity of De Bruijn's constant for `p > 0`. -/
theorem deBruijnConst_pos {p : ℝ} (hp : 0 < p) : 0 < deBruijnConst p := by
  have hint : 0 < circleLpIntegral p (fun z ↦ 1 + z) := circleLpIntegral_one_add_pos hp
  have hpoly : circleLpIntegral p (fun z ↦ (1 + Polynomial.X : ℂ[X]).eval z) =
      (2 * Real.pi) ^ (1 / p) * (1 + Polynomial.X : ℂ[X]).circleLpNorm p :=
    circleLpIntegral_eval_eq (1 + Polynomial.X) p
  have heq : circleLpIntegral p (fun z ↦ 1 + z) =
      circleLpIntegral p (fun z ↦ (1 + Polynomial.X : ℂ[X]).eval z) := by
    simp [circleLpIntegral_def]
  rw [heq, hpoly] at hint
  have hnorm_pos : 0 < (1 + Polynomial.X : ℂ[X]).circleLpNorm p :=
    pos_of_mul_pos_right hint (Real.rpow_nonneg Real.two_pi_pos.le _)
  rw [deBruijnConst_eq_inv_circleLpNorm p]
  exact inv_pos.mpr hnorm_pos

/-- Relation `deBruijnConst p * circleLpIntegral p (fun z ↦ 1 + z) = (2 * Real.pi) ^ (1 / p)`
linking De Bruijn's constant to the unnormalized unit-circle integral. -/
theorem deBruijnConst_mul_circleLpIntegral {p : ℝ} (hp : 0 < p) :
    deBruijnConst p * circleLpIntegral p (fun z ↦ 1 + z) = (2 * Real.pi) ^ (1 / p) := by
  have heq : circleLpIntegral p (fun z ↦ 1 + z) =
      circleLpIntegral p (fun z ↦ (1 + Polynomial.X : ℂ[X]).eval z) := by
    simp [circleLpIntegral_def]
  rw [heq, circleLpIntegral_eval_eq (1 + Polynomial.X) p, deBruijnConst_eq_inv_circleLpNorm p]
  have hpos : 0 < (1 + Polynomial.X : ℂ[X]).circleLpNorm p := by
    have hde := deBruijnConst_pos hp
    rwa [deBruijnConst_eq_inv_circleLpNorm p, inv_pos] at hde
  rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Quotient form `deBruijnConst p = (2 * Real.pi) ^ (1 / p) / circleLpIntegral p (fun z ↦ 1 + z)`
mediating between unnormalized integral estimates and normalized norm-ratio estimates. -/
theorem deBruijnConst_eq_two_pi_rpow_div_circleLpIntegral {p : ℝ} (hp : 0 < p) :
    deBruijnConst p = (2 * Real.pi) ^ (1 / p) / circleLpIntegral p (fun z ↦ 1 + z) :=
  eq_div_of_mul_eq (circleLpIntegral_one_add_pos hp).ne' (deBruijnConst_mul_circleLpIntegral hp)

end CircleLpIntegral

/-! ### Shifted-Root Positive-Weight Quadrature and Polar Derivative Operator Bound -/

section ShiftedRootQuadrature

private lemma ne_one_of_mem_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u ω : ℂ} (hu1 : u ≠ 1)
    (hω : ω ∈ Complex.shiftedRootsOfUnity n u) : ω ≠ 1 := by
  rintro rfl
  have hpow := (Complex.mem_shiftedRootsOfUnity (by omega : n ≠ 0)).mp hω
  rw [one_pow] at hpow
  exact hu1 hpow.symm

private lemma normSq_one_sub_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ((‖1 - w‖ : ℂ) ^ 2) = -(1 - w) ^ 2 / w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw.symm ▸ one_ne_zero)
  have hconj : starRingEnd ℂ w = w⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one])
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one,
    hconj]
  field_simp [hw0]
  ring

private lemma sum_inv_one_sub_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu0 : u ≠ 0)
    (hu1 : u ≠ 1) :
    ∑ ω ∈ Complex.shiftedRootsOfUnity n u, (1 - ω)⁻¹ = (n : ℂ) / (1 - u) := by
  classical
  let Ω := Complex.shiftedRootsOfUnity n u
  have hnodal : Lagrange.nodal Ω id = Polynomial.X ^ n - Polynomial.C u :=
    Complex.prod_X_sub_C_shiftedRootsOfUnity hn hu0
  have hderiv := congrArg (fun q : ℂ[X] ↦ q.derivative.eval 1) hnodal
  rw [Lagrange.derivative_nodal, Polynomial.eval_finsetSum, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hderiv
  have hprod : ∏ ϖ ∈ Ω, (1 - ϖ) = 1 - u := by
    have hev := congrArg (Polynomial.eval 1) (Complex.prod_X_sub_C_shiftedRootsOfUnity hn hu0)
    simpa [Polynomial.eval_prod] using hev
  have hu_sub : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hterm : ∑ ω ∈ Ω, (1 - u) * (1 - ω)⁻¹ = (n : ℂ) := by
    rw [← hderiv]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hω_sub : 1 - ω ≠ 0 :=
      sub_ne_zero.mpr (ne_one_of_mem_shiftedRootsOfUnity hn hu1 hω).symm
    have hmul : (∏ ϖ ∈ Ω.erase ω, (1 - ϖ)) * (1 - ω) = 1 - u := by
      rw [mul_comm, Finset.mul_prod_erase Ω (fun ϖ ↦ 1 - ϖ) hω, hprod]
    rw [← div_eq_mul_inv]
    simpa [Lagrange.eval_nodal, id_eq] using (eq_div_of_mul_eq hω_sub hmul).symm
  rw [← Finset.mul_sum, mul_comm] at hterm
  exact eq_div_of_mul_eq hu_sub hterm

private lemma sum_pow_div_one_sub_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu0 : u ≠ 0)
    (hu1 : u ≠ 1) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∑ ω ∈ Complex.shiftedRootsOfUnity n u, ω ^ m / (1 - ω) = (n : ℂ) * u / (1 - u) := by
  let Ω := Complex.shiftedRootsOfUnity n u
  have hn0 : n ≠ 0 := by omega
  have hu_sub : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · have hterm : ∀ ω ∈ Ω, ω ^ m / (1 - ω) = u * (1 - ω)⁻¹ := fun ω hω ↦ by
      rw [(Complex.mem_shiftedRootsOfUnity hn0).mp hω, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_inv_one_sub_shiftedRootsOfUnity hn hu0 hu1]
    ring
  · have hsplit : ∀ ω ∈ Ω,
        ω ^ m / (1 - ω) = (1 - ω)⁻¹ - ∑ r ∈ Finset.range m, ω ^ r := fun ω hω ↦ by
      have hω_sub : 1 - ω ≠ 0 :=
        sub_ne_zero.mpr (ne_one_of_mem_shiftedRootsOfUnity hn hu1 hω).symm
      have hgeom : (1 - ω) * ∑ r ∈ Finset.range m, ω ^ r = 1 - ω ^ m := by
        rw [mul_comm, geom_sum_mul_neg]
      field_simp [hω_sub]
      linear_combination hgeom
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
      sum_inv_one_sub_shiftedRootsOfUnity hn hu0 hu1, Finset.sum_comm]
    have hr_sum : ∑ r ∈ Finset.range m, ∑ ω ∈ Ω, ω ^ r = (n : ℂ) := by
      have hm_pos : Finset.range m = insert 0 ((Finset.range m).erase 0) :=
        (Finset.insert_erase (Finset.mem_range.mpr hm1)).symm
      rw [hm_pos, Finset.sum_insert (Finset.notMem_erase 0 _)]
      have h0 : ∑ ω ∈ Ω, ω ^ (0 : ℕ) = (n : ℂ) := by
        simp [Ω, Complex.card_shiftedRootsOfUnity hn hu0]
      have hrest : ∑ r ∈ (Finset.range m).erase 0, ∑ ω ∈ Ω, ω ^ r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        have hr_lt : r < n := (Finset.mem_range.mp (Finset.mem_erase.mp hr).2).trans hlt
        have hndvd_n : ¬ n ∣ r := fun hd ↦ by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd
          omega
        rw [Complex.sum_pow_shiftedRootsOfUnity hn hu0 r, ite_eq_right hndvd_n]
      rw [h0, hrest, add_zero]
    rw [hr_sum]
    field_simp [hu_sub]
    ring

/-- **Exact positive-weight quadrature identity** on `Complex.shiftedRootsOfUnity n u`: for `n ≥ 1`,
`‖u‖ = 1` with `u ≠ 1`, and `k ≤ n`,
$\sum_{\omega^n = u} \frac{|1 - u|^2}{n |1 - \omega|^2}\,\omega^k = (n - k) + k u$. -/
theorem sum_weight_smul_pow_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : ‖u‖ = 1)
    (hu1 : u ≠ 1) {k : ℕ} (hk : k ≤ n) :
    ∑ ω ∈ Complex.shiftedRootsOfUnity n u,
        (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • ω ^ k =
      ((n - k : ℕ) : ℂ) + (k : ℂ) * u := by
  let Ω := Complex.shiftedRootsOfUnity n u
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_sub : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hweight_c : ∀ ω ∈ Ω,
      (((‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) : ℂ)) =
        (-(1 - u) ^ 2 / ((n : ℂ) * u)) * (-ω / (1 - ω) ^ 2) := fun ω hω ↦ by
    have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_mem_shiftedRootsOfUnity hu hω
    have hω0 : ω ≠ 0 := Complex.ne_zero_of_mem_shiftedRootsOfUnity hu0 hω
    have hω_sub : 1 - ω ≠ 0 :=
      sub_ne_zero.mpr (ne_one_of_mem_shiftedRootsOfUnity hn hu1 hω).symm
    push_cast
    rw [normSq_one_sub_of_norm_eq_one hu, normSq_one_sub_of_norm_eq_one hω_norm]
    field_simp [hn_c, hu0, hω0, hu_sub, hω_sub]
  have hsum_zero : ∑ ω ∈ Ω, (-ω / (1 - ω) ^ 2) = -(n : ℂ) ^ 2 * u / (1 - u) ^ 2 := by
    have hpf := Complex.sum_div_sq_shiftedRootsOfUnity hn hu0 (z := 1) (by simpa using hu1.symm)
    simp only [one_pow, mul_one] at hpf
    have hterm : ∀ ω ∈ Ω, (-ω / (1 - ω) ^ 2) = -(ω / (1 - ω) ^ 2) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hpf]
    ring
  have hconst_sum : ∑ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (1 : ℂ) = (n : ℂ) := by
    have h1 : ∀ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (1 : ℂ) =
        (-(1 - u) ^ 2 / ((n : ℂ) * u)) * (-ω / (1 - ω) ^ 2) := fun ω hω ↦ by
      rw [Complex.real_smul, mul_one, hweight_c ω hω]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum_zero]
    field_simp [hn_c, hu0, hu_sub]
  have hdiff_sum : ∑ ω ∈ Ω,
      (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (ω ^ k - 1) =
      (k : ℂ) * u - (k : ℂ) := by
    have hterm : ∀ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (ω ^ k - 1) =
        (-(1 - u) ^ 2 / ((n : ℂ) * u)) *
          ∑ j ∈ Finset.range k, ω ^ (j + 1) / (1 - ω) := fun ω hω ↦ by
      have hω_sub : 1 - ω ≠ 0 :=
        sub_ne_zero.mpr (ne_one_of_mem_shiftedRootsOfUnity hn hu1 hω).symm
      rw [Complex.real_smul, hweight_c ω hω, mul_assoc]
      congr 1
      have hgeom : (1 - ω) * ∑ j ∈ Finset.range k, ω ^ j = 1 - ω ^ k := by
        rw [mul_comm, geom_sum_mul_neg]
      have hsum_j : ∑ j ∈ Finset.range k, ω ^ (j + 1) / (1 - ω) =
          (ω / (1 - ω)) * ∑ j ∈ Finset.range k, ω ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hsum_j]
      calc
        (-ω / (1 - ω) ^ 2) * (ω ^ k - 1) = (ω / (1 - ω) ^ 2) * (1 - ω ^ k) := by ring
        _ = (ω / (1 - ω) ^ 2) * ((1 - ω) * ∑ j ∈ Finset.range k, ω ^ j) := by rw [hgeom]
        _ = (ω / (1 - ω)) * ∑ j ∈ Finset.range k, ω ^ j := by field_simp [hω_sub]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ j ∈ Finset.range k, ∑ ω ∈ Ω, ω ^ (j + 1) / (1 - ω) =
        (k : ℂ) * ((n : ℂ) * u / (1 - u)) := by
      have hj : ∀ j ∈ Finset.range k,
          ∑ ω ∈ Ω, ω ^ (j + 1) / (1 - ω) = (n : ℂ) * u / (1 - u) := fun j hj ↦
        sum_pow_div_one_sub_shiftedRootsOfUnity hn hu0 hu1 (by omega)
          (by rw [Finset.mem_range] at hj; omega)
      rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hinner]
    field_simp [hn_c, hu0, hu_sub]
    ring
  have hsplit : ∑ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • ω ^ k =
      (∑ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (ω ^ k - 1)) +
        ∑ ω ∈ Ω, (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • (1 : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← smul_add, sub_add_cancel]
  rw [hsplit, hdiff_sum, hconst_sum, Nat.cast_sub hk]
  ring

/-- The shifted-root quadrature weights sum to `n`. -/
theorem sum_weight_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : ‖u‖ = 1)
    (hu1 : u ≠ 1) :
    ∑ ω ∈ Complex.shiftedRootsOfUnity n u, ‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) = (n : ℝ) := by
  have hc := sum_weight_smul_pow_shiftedRootsOfUnity hn hu hu1 (Nat.zero_le n)
  simp only [pow_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hc
  have hc' : ((∑ ω ∈ Complex.shiftedRootsOfUnity n u,
      ‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) : ℂ) = (n : ℂ) := by
    simpa [Complex.real_smul] using hc
  exact Complex.ofReal_inj.mp hc'

private lemma eq_sum_range_coeff_mul_X_pow {P : ℂ[X]} {n : ℕ} (hdeg : ∀ k > n, P.coeff k = 0) :
    P = ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff k) := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_monomial]
    · intro k _ hkm
      simp [Polynomial.coeff_monomial, hkm.symm]
    · intro hm_nmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm_nmem
  · rw [hdeg m (by omega), Finset.sum_eq_zero fun k hk ↦ ?_]
    have hkm : m ≠ k := by rw [Finset.mem_range] at hk; omega
    simp [Polynomial.coeff_monomial, hkm]

private lemma eval_eq_sum_range {P : ℂ[X]} {n : ℕ} (hdeg : ∀ k > n, P.coeff k = 0) (z : ℂ) :
    P.eval z = ∑ k ∈ Finset.range (n + 1), P.coeff k * z ^ k := by
  conv_lhs => rw [eq_sum_range_coeff_mul_X_pow hdeg]
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.eval_monomial

private lemma mul_eval_derivative_eq_sum_range {P : ℂ[X]} {n : ℕ}
    (hdeg : ∀ k > n, P.coeff k = 0) (z : ℂ) :
    z * P.derivative.eval z = ∑ k ∈ Finset.range (n + 1), (k : ℂ) * P.coeff k * z ^ k := by
  conv_lhs => rw [eq_sum_range_coeff_mul_X_pow hdeg]
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases k with _ | k
  · simp
  · simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial, pow_succ]
    push_cast
    ring

/-- **Polar-operator quadrature representation**: for `1 ≤ n`, `‖u‖ = 1` (`u ≠ 1`), and any
polynomial `P` with vanishing coefficients above `n`,
$n P(z) + (u - 1) z P'(z) = \sum_{\omega^n = u} \frac{|1 - u|^2}{n |1 - \omega|^2}\,P(z\omega)$. -/
theorem polar_deriv_op_eq_sum_shiftedRootsOfUnity {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : ‖u‖ = 1)
    (hu1 : u ≠ 1) {P : ℂ[X]} (hdeg : ∀ k > n, P.coeff k = 0) (z : ℂ) :
    (n : ℂ) * P.eval z + (u - 1) * z * P.derivative.eval z =
      ∑ ω ∈ Complex.shiftedRootsOfUnity n u,
        (‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2) : ℝ) • P.eval (z * ω) := by
  let Ω := Complex.shiftedRootsOfUnity n u
  let w : ℂ → ℝ := fun ω ↦ ‖1 - u‖ ^ 2 / ((n : ℝ) * ‖1 - ω‖ ^ 2)
  calc
    (n : ℂ) * P.eval z + (u - 1) * z * P.derivative.eval z
      = (n : ℂ) * (∑ k ∈ Finset.range (n + 1), P.coeff k * z ^ k) +
          (u - 1) * (∑ k ∈ Finset.range (n + 1), (k : ℂ) * P.coeff k * z ^ k) := by
        rw [mul_assoc (u - 1) z, eval_eq_sum_range hdeg, mul_eval_derivative_eq_sum_range hdeg]
    _ = ∑ k ∈ Finset.range (n + 1),
          P.coeff k * z ^ k * (((n - k : ℕ) : ℂ) + (k : ℂ) * u) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.cast_sub hkn]
        ring
    _ = ∑ k ∈ Finset.range (n + 1),
          P.coeff k * z ^ k * ∑ ω ∈ Ω, (w ω : ℝ) • ω ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [sum_weight_smul_pow_shiftedRootsOfUnity hn hu hu1 hkn]
    _ = ∑ ω ∈ Ω, (w ω : ℝ) • (∑ k ∈ Finset.range (n + 1), P.coeff k * (z * ω) ^ k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.real_smul, mul_pow]
        ring
    _ = ∑ ω ∈ Ω, w ω • P.eval (z * ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [eval_eq_sum_range hdeg]

/-- **Pointwise-in-$u$ polar derivative operator bound** ($p \ge 0$): for `‖u‖ = 1`, `0 ≤ p`,
and any polynomial `P` with vanishing coefficients above `n`,
$\int_0^{2\pi} |n P(e^{i\theta}) + (u - 1) e^{i\theta} P'(e^{i\theta})|^p\,d\theta
\le n^p \int_0^{2\pi} |P(e^{i\theta})|^p\,d\theta$. -/
theorem integral_polar_deriv_op_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (u - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
      (n : ℝ) ^ p *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
  arestov_integral_polarDerivOp_le hp hdeg hu

/-- Circle-average invariance of `∫_0^{2π} |A + e^{iφ} B|^p dφ` under modulus-preserving
rotations of `A` and `B`. -/
theorem integral_rpow_norm_add_exp_mul_eq_of_norm_eq {A A' B B' : ℂ} (hA : ‖A‖ = ‖A'‖)
    (hB : ‖B‖ = ‖B'‖) (p : ℝ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, ‖A + Complex.exp ((φ : ℂ) * Complex.I) * B‖ ^ p =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖A' + Complex.exp ((φ : ℂ) * Complex.I) * B'‖ ^ p := by
  by_cases hA0 : A = 0
  · have hA'0 : A' = 0 := norm_eq_zero.mp (hA ▸ hA0 ▸ norm_zero)
    simp [hA0, hA'0, Complex.norm_exp_ofReal_mul_I, hB]
  by_cases hB0 : B = 0
  · have hB'0 : B' = 0 := norm_eq_zero.mp (hB ▸ hB0 ▸ norm_zero)
    simp [hB0, hB'0, hA]
  have hA'0 : A' ≠ 0 := norm_ne_zero_iff.mp (hA ▸ norm_ne_zero_iff.mpr hA0)
  have hB'0 : B' ≠ 0 := norm_ne_zero_iff.mp (hB ▸ norm_ne_zero_iff.mpr hB0)
  let u : ℂ := A' / A
  let v : ℂ := B' / B
  have hu : ‖u‖ = 1 := by
    rw [norm_div, hA, div_self (norm_ne_zero_iff.mpr hA'0)]
  have hv : ‖v‖ = 1 := by
    rw [norm_div, hB, div_self (norm_ne_zero_iff.mpr hB'0)]
  have hvu : ‖v / u‖ = 1 := by simp [hu, hv]
  have hfun : (fun φ : ℝ ↦ ‖A' + Complex.exp ((φ : ℂ) * Complex.I) * B'‖ ^ p) =
      fun φ : ℝ ↦ ‖A + (Complex.exp ((φ : ℂ) * Complex.I) * (v / u)) * B‖ ^ p := by
    ext φ
    have hnorm_eq : ‖A' + Complex.exp ((φ : ℂ) * Complex.I) * B'‖ =
        ‖A + (Complex.exp ((φ : ℂ) * Complex.I) * (v / u)) * B‖ := by
      have hid : A' + Complex.exp ((φ : ℂ) * Complex.I) * B' =
          u * (A + (Complex.exp ((φ : ℂ) * Complex.I) * (v / u)) * B) := by
        dsimp only [u, v]
        field_simp [hA0, hB0, hA'0]
      rw [hid, norm_mul, hu, one_mul]
    rw [hnorm_eq]
  rw [hfun]
  exact (integral_comp_exp_mul_eq (f := fun w ↦ ‖A + w * B‖ ^ p) hvu).symm

/-- Double-integral $L^p$ bound ($p \ge 0$) for the conjugate-reciprocal derivative sum:
$\int_0^{2\pi}\int_0^{2\pi} |(P^{*,n})'(e^{i\theta}) + e^{i\phi} P'(e^{i\theta})|^p\,d\theta\,d\phi
\le 2\pi n^p \int_0^{2\pi} |P(e^{i\theta})|^p\,d\theta$. -/
theorem double_integral_conjReverse_deriv_add_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    ∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
           ‖(P.conjReverse n).derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
      2 * Real.pi * (n : ℝ) ^ p *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  let F : ℝ → ℝ → ℝ := fun φ θ ↦
    ‖(P.conjReverse n).derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
      Complex.exp ((φ : ℂ) * Complex.I) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  let G : ℝ → ℝ → ℝ := fun φ θ ↦
    ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
      (Complex.exp ((φ : ℂ) * Complex.I) - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  have hF_cont : Continuous (Function.uncurry F) :=
    (Real.continuous_rpow_const hp).comp (by fun_prop)
  have hG_cont : Continuous (Function.uncurry G) :=
    (Real.continuous_rpow_const hp).comp (by fun_prop)
  have hbox : Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi) ⊆
      Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hF_int : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
    (hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hbox
  have hG_int : MeasureTheory.IntegrableOn (Function.uncurry G)
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
    (hG_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hbox
  have htheta_eq : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..2 * Real.pi, F φ θ = ∫ φ in (0 : ℝ)..2 * Real.pi, G φ θ := fun θ ↦ by
    set z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hA : ‖(P.conjReverse n).derivative.eval z‖ =
        ‖(n : ℂ) * P.eval z - z * P.derivative.eval z‖ :=
      Polynomial.norm_eval_derivative_conjReverse_of_norm_eq_one hdeg hz
    have hB : ‖P.derivative.eval z‖ = ‖z * P.derivative.eval z‖ := by
      rw [norm_mul, hz, one_mul]
    have heq := integral_rpow_norm_add_exp_mul_eq_of_norm_eq hA hB p
    have hG_simp : (fun φ : ℝ ↦
        ‖((n : ℂ) * P.eval z - z * P.derivative.eval z) +
          Complex.exp ((φ : ℂ) * Complex.I) * (z * P.derivative.eval z)‖ ^ p) =
        fun φ : ℝ ↦ G φ θ := by
      ext φ
      dsimp only [G]
      congr 2
      ring
    rwa [hG_simp] at heq
  have hswap : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F φ θ =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, G φ θ := by
    calc
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F φ θ
        = ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F φ θ :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, G φ θ :=
          intervalIntegral.integral_congr fun θ _ ↦ htheta_eq θ
      _ = ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, G φ θ :=
          (MeasureTheory.intervalIntegral_intervalIntegral_swap hG_int).symm
  let I : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  have hinner_cont : Continuous fun φ : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G φ θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hG_cont 0 (2 * Real.pi)
  have hphi_le : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..2 * Real.pi, G φ θ ≤ (n : ℝ) ^ p * I := fun φ ↦
    integral_polar_deriv_op_le hp hdeg (Complex.norm_exp_ofReal_mul_I φ)
  change ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F φ θ ≤
    2 * Real.pi * (n : ℝ) ^ p * I
  rw [hswap]
  calc
    ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, G φ θ
      ≤ ∫ _φ in (0 : ℝ)..2 * Real.pi, (n : ℝ) ^ p * I :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hinner_cont.intervalIntegrable 0 (2 * Real.pi))
          intervalIntegrable_const
          fun φ _ ↦ hphi_le φ
    _ = 2 * Real.pi * (n : ℝ) ^ p * I := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring

/-- $(1/p)$-th power form of the double-integral conjugate-derivative sum bound ($p > 0$). -/
theorem double_integral_conjReverse_deriv_add_rpow_le {p : ℝ} (hp : 0 < p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖(P.conjReverse n).derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (2 * Real.pi *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
  have h1p_nonneg : 0 ≤ 1 / p := div_nonneg zero_le_one hp.le
  have hI_nonneg : 0 ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    intervalIntegral_rpow_norm_nonneg p (fun z ↦ P.eval z)
  have hLHS_nonneg : 0 ≤ ∫ φ in (0 : ℝ)..2 * Real.pi,
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(P.conjReverse n).derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.exp ((φ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  have hle := double_integral_conjReverse_deriv_add_le hp.le hdeg
  have hrpow := Real.rpow_le_rpow hLHS_nonneg hle h1p_nonneg
  have hprod : (2 * Real.pi * (n : ℝ) ^ p *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) =
      (n : ℝ) * (2 * Real.pi *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
    rw [show 2 * Real.pi * (n : ℝ) ^ p *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p =
        (n : ℝ) ^ p * (2 * Real.pi *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) by ring,
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) p)
        (mul_nonneg Real.two_pi_pos.le hI_nonneg),
      one_div, Real.rpow_rpow_inv (Nat.cast_nonneg n) hp.ne']
  exact hrpow.trans_eq hprod

end ShiftedRootQuadrature

/-! ### Zygmund's Unit-Circle $L^p$ Inequality and Bernstein Limit -/

section ZygmundInequality

/-- **Zygmund's $L^p$ derivative inequality** (integral $p$-th power form, $p \ge 1$): if all
coefficients of `P` above `n` vanish, then
$\int_0^{2\pi} |P'(e^{i\theta})|^p\,d\theta \le n^p \int_0^{2\pi} |P(e^{i\theta})|^p\,d\theta$. -/
theorem zygmund_integral_derivative_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
      (n : ℝ) ^ p *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 := integral_polar_deriv_op_le (u := 1) hp_pos.le hdeg norm_one
  have h2 := integral_polar_deriv_op_le (u := -1) hp_pos.le hdeg (by simp)
  have hpt : ∀ θ : ℝ,
      ‖P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
        (1 / 2 : ℝ) *
          ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            (1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p +
        (1 / 2 : ℝ) *
          ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            (-1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := fun θ ↦ by
    set z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    let A := (n : ℂ) * P.eval z + (1 - 1) * z * P.derivative.eval z
    let B := (n : ℂ) * P.eval z + (-1 - 1) * z * P.derivative.eval z
    have hAB : 2 * (z * P.derivative.eval z) = A - B := by
      dsimp only [A, B]
      ring
    have hnorm : ‖P.derivative.eval z‖ ≤ (1 / 2 : ℝ) * ‖A‖ + (1 / 2 : ℝ) * ‖B‖ := by
      have hzP : ‖P.derivative.eval z‖ = ‖z * P.derivative.eval z‖ := by rw [norm_mul, hz, one_mul]
      rw [hzP]
      have h2norm : ‖(2 : ℂ) * (z * P.derivative.eval z)‖ ≤ ‖A‖ + ‖B‖ := by
        rw [hAB]
        exact norm_sub_le A B
      rw [norm_mul, Complex.norm_ofNat] at h2norm
      linarith
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le
    have hconv := (_root_.convexOn_rpow hp).2
      (Set.mem_Ici.mpr (norm_nonneg A)) (Set.mem_Ici.mpr (norm_nonneg B))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    exact hpow.trans hconv
  have hcontL : Continuous fun θ : ℝ ↦
      ‖P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
  have hcontA : Continuous fun θ : ℝ ↦
      ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
        (1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
  have hcontB : Continuous fun θ : ℝ ↦
      ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
        (-1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
  have hintA : IntervalIntegrable (fun θ : ℝ ↦
      (1 / 2 : ℝ) *
        ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcontA).intervalIntegrable 0 (2 * Real.pi)
  have hintB : IntervalIntegrable (fun θ : ℝ ↦
      (1 / 2 : ℝ) *
        ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (-1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcontB).intervalIntegrable 0 (2 * Real.pi)
  have hmono :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((1 / 2 : ℝ) *
              ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
                (1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
                  P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p +
            (1 / 2 : ℝ) *
              ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
                (-1 - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
                  P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcontL.intervalIntegrable 0 (2 * Real.pi)) (hintA.add hintB) fun θ _ ↦ hpt θ
  rw [intervalIntegral.integral_add hintA hintB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_eq ?_)
  ring

/-- **Zygmund's $L^p$ derivative inequality** (`circleLpIntegral` form, $p \ge 1$). -/
theorem zygmund_circleLpIntegral_derivative_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    circleLpIntegral p (fun z ↦ P.derivative.eval z) ≤
      (n : ℝ) * circleLpIntegral p (fun z ↦ P.eval z) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrpow := Real.rpow_le_rpow
    (intervalIntegral_rpow_norm_nonneg p (fun z ↦ P.derivative.eval z))
    (zygmund_integral_derivative_le hp hdeg)
    (div_nonneg zero_le_one hp_pos.le)
  rw [circleLpIntegral_def, circleLpIntegral_def]
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) p)
      (intervalIntegral_rpow_norm_nonneg p (fun z ↦ P.eval z)),
    one_div, Real.rpow_rpow_inv (Nat.cast_nonneg n) hp_pos.ne']

/-- **Zygmund's unit-circle $L^p$ derivative inequality** (`Polynomial.circleLpNorm` form,
$p \ge 1$): $\|P'\|_p \le n \|P\|_p$ whenever all coefficients of `P` above `n` vanish. -/
theorem zygmund_circleLpNorm_derivative_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    P.derivative.circleLpNorm p ≤ (n : ℝ) * P.circleLpNorm p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2pi_pos : 0 < (2 * Real.pi) ^ (1 / p) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hint := zygmund_circleLpIntegral_derivative_le hp hdeg
  rw [circleLpIntegral_eval_eq P.derivative p, circleLpIntegral_eval_eq P p, mul_left_comm] at hint
  exact le_of_mul_le_mul_left hint h2pi_pos

/-- Degree-equality specialization of Zygmund's inequality: if `P.degree = n` and `p ≥ 1`, then
$\|P'\|_p \le n \|P\|_p$. -/
theorem zygmund_circleLpNorm_derivative_le_of_degree_eq {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree = (n : WithBot ℕ)) :
    P.derivative.circleLpNorm p ≤ (n : ℝ) * P.circleLpNorm p :=
  zygmund_circleLpNorm_derivative_le hp fun _ hk ↦
    Polynomial.coeff_eq_zero_of_degree_lt (hdeg ▸ Nat.cast_lt.mpr hk)

/-- Equality in Zygmund's inequality for monomials $P(X) = \alpha X^n$ (`p > 0`). -/
theorem zygmund_circleLpNorm_derivative_monomial_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (α : ℂ) :
    (Polynomial.C α * Polynomial.X ^ n).derivative.circleLpNorm p =
      (n : ℝ) * (Polynomial.C α * Polynomial.X ^ n).circleLpNorm p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_monomial,
    Polynomial.circleLpNorm_monomial _ _ hp, Polynomial.circleLpNorm_monomial _ _ hp,
    norm_mul, Complex.norm_natCast, mul_comm]

/-- Integral form of monomial equality in Zygmund's inequality (`p > 0`). -/
theorem zygmund_circleLpIntegral_derivative_monomial_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (α : ℂ) :
    circleLpIntegral p (fun z ↦ (Polynomial.C α * Polynomial.X ^ n).derivative.eval z) =
      (n : ℝ) * circleLpIntegral p (fun z ↦ (Polynomial.C α * Polynomial.X ^ n).eval z) := by
  rw [circleLpIntegral_eval_eq _ p, circleLpIntegral_eval_eq _ p,
    zygmund_circleLpNorm_derivative_monomial_eq hp n α]
  ring

/-- **Convergence of $L^p$ norms to the supremum norm**: for every complex polynomial `P`,
$\|P\|_p \to \|P\|_{\mathbb{T}}$ as $p \to \infty$. -/
theorem tendsto_circleLpNorm_atTop (P : ℂ[X]) :
    Filter.Tendsto (fun p : ℝ ↦ P.circleLpNorm p) Filter.atTop (nhds P.circleSupNorm) := by
  by_cases hP : P = 0
  · subst hP
    rw [Polynomial.circleSupNorm_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    exact (Polynomial.circleLpNorm_zero hp).symm
  have hM : 0 < P.circleSupNorm := Polynomial.circleSupNorm_pos_iff.mpr hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (P.circleSupNorm / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hM)
  have hε'_lt : ε' < P.circleSupNorm := (min_le_right _ _).trans_lt (half_lt_self hM)
  obtain ⟨z₀, hz₀, hz₀_max⟩ := P.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  let θ₀ : ℝ := z₀.arg
  have hθ₀_exp : circleMap 0 1 θ₀ = z₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rwa [hz₀, Complex.ofReal_one, one_mul, ← circleMap_zero_one] at h
  let g : ℝ → ℝ := fun θ ↦ ‖P.eval (circleMap 0 1 (θ + θ₀))‖
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = P.circleSupNorm := by simp [g, hθ₀_exp, hz₀_max]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp (hg_cont.tendsto 0) (ε' / 2)
    (half_pos hε'_pos)
  let δ : ℝ := min (δ₀ / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) Real.pi_pos
  have hδ_le_2pi : δ ≤ 2 * Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hg_low : ∀ θ ∈ Set.Icc (0 : ℝ) δ, P.circleSupNorm - ε' / 2 ≤ g θ := fun θ hθ ↦ by
    have hdist : dist θ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
      exact hθ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
    have hdiff := hδ₀ hdist
    rw [hg0, Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  have hm_pos : 0 < P.circleSupNorm - ε' / 2 := by linarith
  let c : ℝ := δ / (2 * Real.pi)
  have hc_pos : 0 < c := div_pos hδ_pos Real.two_pi_pos
  have hc_lim : Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p) * (P.circleSupNorm - ε' / 2))
      Filter.atTop (nhds (P.circleSupNorm - ε' / 2)) := by
    have h1p : Filter.Tendsto (fun p : ℝ ↦ 1 / p) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hrpow : Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p)) Filter.atTop (nhds 1) := by
      have hcomp : Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p)) Filter.atTop (nhds (c ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hc_pos.ne' (b := (0 : ℝ))).tendsto.comp h1p
      rwa [Real.rpow_zero] at hcomp
    simpa using hrpow.mul_const (P.circleSupNorm - ε' / 2)
  have hlt_ev : ∀ᶠ p : ℝ in Filter.atTop,
      P.circleSupNorm - ε' < c ^ (1 / p) * (P.circleSupNorm - ε' / 2) :=
    hc_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlt_ev.and (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨N, fun p hpN ↦ ?_⟩
  obtain ⟨hlow_p, hp_pos⟩ := hN p hpN
  have hcont_g : Continuous fun θ : ℝ ↦ g θ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp hg_cont
  have hI_split : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ ^ p =
      (∫ θ in (0 : ℝ)..δ, g θ ^ p) + ∫ θ in δ..2 * Real.pi, g θ ^ p :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 δ) (hcont_g.intervalIntegrable δ (2 * Real.pi))).symm
  have hI_rest : 0 ≤ ∫ θ in δ..2 * Real.pi, g θ ^ p :=
    intervalIntegral.integral_nonneg hδ_le_2pi fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hI_sub : δ * (P.circleSupNorm - ε' / 2) ^ p ≤ ∫ θ in (0 : ℝ)..δ, g θ ^ p := by
    calc
      δ * (P.circleSupNorm - ε' / 2) ^ p
        = ∫ _θ in (0 : ℝ)..δ, (P.circleSupNorm - ε' / 2) ^ p := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ θ in (0 : ℝ)..δ, g θ ^ p :=
          intervalIntegral.integral_mono_on hδ_pos.le
            intervalIntegrable_const (hcont_g.intervalIntegrable 0 δ)
            fun θ hθ ↦ Real.rpow_le_rpow hm_pos.le (hg_low θ hθ) hp_pos.le
  have havg_low : c * (P.circleSupNorm - ε' / 2) ^ p ≤
      Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ p) 0 1 := by
    rw [Real.circleAverage_eq_integral_add θ₀, smul_eq_mul]
    have hle : δ * (P.circleSupNorm - ε' / 2) ^ p ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, g θ ^ p := by
      linarith
    calc
      c * (P.circleSupNorm - ε' / 2) ^ p
        = (2 * Real.pi)⁻¹ * (δ * (P.circleSupNorm - ε' / 2) ^ p) := by dsimp [c]; ring
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ ^ p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.two_pi_pos.le)
  have hnorm_low : c ^ (1 / p) * (P.circleSupNorm - ε' / 2) ≤ P.circleLpNorm p := by
    have hr := Real.rpow_le_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg hm_pos.le p))
      havg_low (inv_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hm_pos.le p),
      Real.rpow_rpow_inv hm_pos.le hp_pos.ne', ← Polynomial.circleLpNorm_def, ← one_div] at hr
    exact hr
  have hnorm_up : P.circleLpNorm p ≤ P.circleSupNorm :=
    Polynomial.circleLpNorm_le_circleSupNorm P hp_pos
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hnorm_up), neg_sub]
  linarith

/-- Recovering Bernstein's unit-circle derivative inequality from Zygmund's $L^p$ inequality in the
limit $p \to \infty$. -/
theorem bernstein_circleSupNorm_of_zygmund {n : ℕ} {P : ℂ[X]} (hdeg : ∀ k > n, P.coeff k = 0) :
    P.derivative.circleSupNorm ≤ (n : ℝ) * P.circleSupNorm := by
  have hL : Filter.Tendsto (fun p : ℝ ↦ P.derivative.circleLpNorm p) Filter.atTop
      (nhds P.derivative.circleSupNorm) := tendsto_circleLpNorm_atTop P.derivative
  have hR : Filter.Tendsto (fun p : ℝ ↦ (n : ℝ) * P.circleLpNorm p) Filter.atTop
      (nhds ((n : ℝ) * P.circleSupNorm)) :=
    (tendsto_circleLpNorm_atTop P).const_mul (n : ℝ)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
  exact zygmund_circleLpNorm_derivative_le hp hdeg

end ZygmundInequality

/-! ### Circle Translation Lower Bound and Product-Domain Minkowski Inequality -/

section CircleTranslationAndMinkowski

/-- Pointwise circle translation monotonicity for real `r ≥ 1`:
$|1 + e^{i\phi}| \le |r + e^{i\phi}|$ for every $\phi \in \mathbb{R}$. -/
theorem norm_one_add_exp_le_of_one_le {r : ℝ} (hr : 1 ≤ r) (φ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
      ‖(r : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  set w := Complex.exp ((φ : ℂ) * Complex.I)
  have hw_re : -1 ≤ w.re := by
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.neg_one_le_cos φ
  have hdiff : Complex.normSq ((r : ℂ) + w) - Complex.normSq ((1 : ℂ) + w) =
      (r - 1) * (r + 1 + 2 * w.re) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hpos : 0 ≤ (r - 1) * (r + 1 + 2 * w.re) :=
    mul_nonneg (sub_nonneg.mpr hr) (by linarith)
  linarith

/-- Circle translation lower bound for complex shifts `ξ` with `1 ≤ ‖ξ‖` and `0 ≤ p`:
$\int_0^{2\pi} |1 + e^{i\phi}|^p\,d\phi \le \int_0^{2\pi} |\xi + e^{i\phi}|^p\,d\phi$. -/
theorem integral_rpow_norm_one_add_le_of_one_le_norm {ξ : ℂ} (hξ : 1 ≤ ‖ξ‖) {p : ℝ} (hp : 0 ≤ p) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p ≤
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖ξ + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  let u : ℂ := Complex.exp ((ξ.arg : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I ξ.arg
  have hξ_eq : ξ = (‖ξ‖ : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I ξ).symm
  have hrot : ∫ φ in (0 : ℝ)..2 * Real.pi, ‖ξ + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p := by
    have hfun : (fun φ : ℝ ↦ ‖ξ + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p) =
        fun φ : ℝ ↦ ‖(‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I) * u⁻¹‖ ^ p := by
      ext φ
      have hnorm : ‖ξ + Complex.exp ((φ : ℂ) * Complex.I)‖ =
          ‖(‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I) * u⁻¹‖ := by
        have hu0 : u ≠ 0 := Complex.exp_ne_zero _
        have hid : ξ + Complex.exp ((φ : ℂ) * Complex.I) =
            u * ((‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I) * u⁻¹) := by
          calc
            ξ + Complex.exp ((φ : ℂ) * Complex.I)
              = u * (‖ξ‖ : ℂ) + u * (Complex.exp ((φ : ℂ) * Complex.I) * u⁻¹) := by
                rw [mul_comm u (‖ξ‖ : ℂ), ← hξ_eq, mul_left_comm, mul_inv_cancel₀ hu0, mul_one]
            _ = u * ((‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I) * u⁻¹) := (mul_add _ _ _).symm
        rw [hid, norm_mul, hu, one_mul]
      rw [hnorm]
    rw [hfun]
    exact integral_comp_exp_mul_eq (f := fun z ↦ ‖(‖ξ‖ : ℂ) + z‖ ^ p) (by simp [hu])
  rw [hrot]
  have hcontL : Continuous fun φ : ℝ ↦ ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
  have hcontR : Continuous fun φ : ℝ ↦ ‖(‖ξ‖ : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p :=
    (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
  exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hcontL.intervalIntegrable 0 (2 * Real.pi))
    (hcontR.intervalIntegrable 0 (2 * Real.pi))
    fun φ _ ↦ Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_exp_le_of_one_le hξ φ) hp_pos.le

/-- `circleLpIntegral` form of the circle translation lower bound for `1 ≤ ‖ξ‖` and `0 < p`. -/
theorem circleLpIntegral_one_add_le_of_one_le_norm {ξ : ℂ} (hξ : 1 ≤ ‖ξ‖) {p : ℝ} (hp : 0 < p) :
    circleLpIntegral p (fun z ↦ 1 + z) ≤ circleLpIntegral p (fun z ↦ ξ + z) := by
  rw [circleLpIntegral_def, circleLpIntegral_def]
  exact Real.rpow_le_rpow (intervalIntegral_rpow_norm_nonneg p (fun z ↦ 1 + z))
    (integral_rpow_norm_one_add_le_of_one_le_norm hξ hp.le)
    (div_nonneg zero_le_one hp.le)

/-- Homogeneous circle translation lower bound: for any `A B : ℂ` with `‖B‖ ≤ ‖A‖` and `0 ≤ p`,
$\|B\|^p \int_0^{2\pi} |1 + e^{i\phi}|^p\,d\phi \le \int_0^{2\pi} |A + e^{i\phi} B|^p\,d\phi$. -/
theorem mul_integral_rpow_one_add_le {A B : ℂ} (hBA : ‖B‖ ≤ ‖A‖) {p : ℝ} (hp : 0 ≤ p) :
    ‖B‖ ^ p * ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p ≤
      ∫ φ in (0 : ℝ)..2 * Real.pi, ‖A + Complex.exp ((φ : ℂ) * Complex.I) * B‖ ^ p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : ‖(0 : ℂ)‖ ^ p *
        ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p = 0 := by
      rw [norm_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    rw [h0]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hξ : 1 ≤ ‖A / B‖ := by
    rw [norm_div]
    exact (one_le_div hB_pos).mpr hBA
  have hlow := mul_le_mul_of_nonneg_left (integral_rpow_norm_one_add_le_of_one_le_norm hξ hp_pos.le)
    (Real.rpow_nonneg (norm_nonneg B) p)
  have hrewrite :
      ‖B‖ ^ p * ∫ φ in (0 : ℝ)..2 * Real.pi, ‖A / B + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p =
        ∫ φ in (0 : ℝ)..2 * Real.pi, ‖A + Complex.exp ((φ : ℂ) * Complex.I) * B‖ ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← Real.mul_rpow (norm_nonneg B) (norm_nonneg _), ← norm_mul, mul_add,
      mul_div_cancel₀ _ hB0, mul_comm B]
  exact hlow.trans_eq hrewrite

/-- **Continuous iterated-integral Minkowski triangle inequality** on `[0, 2π] × [0, 2π]` for
$p \ge 1$. -/
theorem double_integral_rpow_norm_add_le {p : ℝ} (hp : 1 ≤ p) {F G : ℝ → ℝ → ℂ}
    (hF : Continuous fun x : ℝ × ℝ ↦ F x.1 x.2)
    (hG : Continuous fun x : ℝ × ℝ ↦ G x.1 x.2) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ + G φ θ‖ ^ p) ^ (1 / p) ≤
      (∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p) ^ (1 / p) +
        (∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G φ θ‖ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_nonneg : 0 ≤ p := hp_pos.le
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hbridge : ∀ {H : ℝ → ℝ → ℂ}, Continuous (fun x : ℝ × ℝ ↦ H x.1 x.2) →
      (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p) =
        (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H x.1 x.2‖) ^ p ∂(μ.prod μ)).toReal ∧
        (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H x.1 x.2‖) ^ p ∂(μ.prod μ)) ≠ ⊤ := by
    intro H hH
    have hcont_rpow : Continuous fun x : ℝ × ℝ ↦ ‖H x.1 x.2‖ ^ p :=
      (Real.continuous_rpow_const hp_nonneg).comp hH.norm
    have hint_box : MeasureTheory.Integrable (fun x : ℝ × ℝ ↦ ‖H x.1 x.2‖ ^ p) (μ.prod μ) := by
      have hcomp : MeasureTheory.IntegrableOn (fun x : ℝ × ℝ ↦ ‖H x.1 x.2‖ ^ p)
          (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
          MeasureTheory.volume :=
        hcont_rpow.continuousOn.integrableOn_compact
          ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))
      have hsub := hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict] at hsub
      exact hsub
    have hiter : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p =
        ∫ x : ℝ × ℝ, ‖H x.1 x.2‖ ^ p ∂(μ.prod μ) := by
      simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact (MeasureTheory.integral_prod (fun x : ℝ × ℝ ↦ ‖H x.1 x.2‖ ^ p) hint_box).symm
    have hlin : ∫ x : ℝ × ℝ, ‖H x.1 x.2‖ ^ p ∂(μ.prod μ) =
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (‖H x.1 x.2‖ ^ p) ∂(μ.prod μ)).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_box.aestronglyMeasurable
    have hofReal : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (‖H x.1 x.2‖ ^ p)) =
        fun x : ℝ × ℝ ↦ (ENNReal.ofReal ‖H x.1 x.2‖) ^ p := by
      ext x
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nonneg).symm
    have hne_top : ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H x.1 x.2‖) ^ p ∂(μ.prod μ) ≠ ⊤ := by
      rw [← hofReal]
      have hfin := hint_box.hasFiniteIntegral
      have hen : (fun x : ℝ × ℝ ↦ ‖‖H x.1 x.2‖ ^ p‖ₑ) =
          fun x : ℝ × ℝ ↦ ENNReal.ofReal (‖H x.1 x.2‖ ^ p) := by
        ext x
        exact Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      rw [MeasureTheory.HasFiniteIntegral, hen] at hfin
      exact hfin.ne
    exact ⟨hiter.trans (hlin.trans (by rw [hofReal])), hne_top⟩
  obtain ⟨hFG_eq, _⟩ := hbridge (H := fun φ θ ↦ F φ θ + G φ θ) (hF.add hG)
  obtain ⟨hF_eq, hF_top⟩ := hbridge hF
  obtain ⟨hG_eq, hG_top⟩ := hbridge hG
  let f : ℝ × ℝ → ENNReal := fun x ↦ ENNReal.ofReal ‖F x.1 x.2‖
  let g : ℝ × ℝ → ENNReal := fun x ↦ ENNReal.ofReal ‖G x.1 x.2‖
  have hf_meas : AEMeasurable f (μ.prod μ) :=
    (ENNReal.continuous_ofReal.comp hF.norm).measurable.aemeasurable
  have hg_meas : AEMeasurable g (μ.prod μ) :=
    (ENNReal.continuous_ofReal.comp hG.norm).measurable.aemeasurable
  have hmono_int :
      ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖F x.1 x.2 + G x.1 x.2‖) ^ p ∂(μ.prod μ) ≤
        ∫⁻ x : ℝ × ℝ, (f + g) x ^ p ∂(μ.prod μ) := by
    refine MeasureTheory.lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp_nonneg
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
      (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
  have hmink :
      (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖F x.1 x.2 + G x.1 x.2‖) ^ p ∂(μ.prod μ)) ^ (1 / p) ≤
        (∫⁻ x : ℝ × ℝ, f x ^ p ∂(μ.prod μ)) ^ (1 / p) +
          (∫⁻ x : ℝ × ℝ, g x ^ p ∂(μ.prod μ)) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow hmono_int (div_nonneg zero_le_one hp_pos.le)).trans
      (ENNReal.lintegral_Lp_add_le hf_meas hg_meas hp)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hF_top,
       ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hG_top⟩) hmink
  rw [ENNReal.toReal_add
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hF_top)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hG_top),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
  simpa only [hFG_eq, hF_eq, hG_eq, f, g] using htoReal

/-- Scalar homogeneity for continuous iterated $L^p$ integrals on `[0, 2π] × [0, 2π]`
(`p > 0`). -/
theorem double_integral_rpow_norm_const_mul {p : ℝ} (hp : 0 < p) (c : ℂ) {F : ℝ → ℝ → ℂ} :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖c * F φ θ‖ ^ p) ^ (1 / p) =
      ‖c‖ * (∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p) ^ (1 / p) := by
  have hnonneg : 0 ≤ ∫ φ in (0 : ℝ)..2 * Real.pi,
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  have hinner : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖c * F φ θ‖ ^ p =
      ‖c‖ ^ p * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p := fun φ ↦ by
    have hfun : (fun θ : ℝ ↦ ‖c * F φ θ‖ ^ p) = fun θ : ℝ ↦ ‖c‖ ^ p * ‖F φ θ‖ ^ p := by
      ext θ
      rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) hnonneg, one_div,
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- Double-integral $L^p$ bound on `P^{*,n}(e^{i\theta}) + e^{i\phi} P(e^{i\theta})`
for $p \ge 1$. -/
theorem double_integral_conjReverse_add_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖(P.conjReverse n).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      2 * (2 * Real.pi *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
  let F : ℝ → ℝ → ℂ := fun _ θ ↦ (P.conjReverse n).eval (Complex.exp ((θ : ℂ) * Complex.I))
  let G : ℝ → ℝ → ℂ := fun φ θ ↦
    Complex.exp ((φ : ℂ) * Complex.I) * P.eval (Complex.exp ((θ : ℂ) * Complex.I))
  have hF_cont : Continuous fun x : ℝ × ℝ ↦ F x.1 x.2 := by dsimp [F]; fun_prop
  have hG_cont : Continuous fun x : ℝ × ℝ ↦ G x.1 x.2 := by dsimp [G]; fun_prop
  have hmink := double_integral_rpow_norm_add_le hp hF_cont hG_cont
  let I : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  have hF_eq : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p =
      2 * Real.pi * I := by
    have hnorm : ∀ θ : ℝ, ‖(P.conjReverse n).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := fun θ ↦
      Polynomial.norm_eval_conjReverse_of_norm_eq_one hdeg (Complex.norm_exp_ofReal_mul_I θ)
    simp only [F, hnorm, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  have hG_eq : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G φ θ‖ ^ p =
      2 * Real.pi * I := by
    simp only [G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  calc
    (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ + G φ θ‖ ^ p) ^ (1 / p)
      ≤ (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F φ θ‖ ^ p) ^ (1 / p) +
          (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G φ θ‖ ^ p) ^ (1 / p) :=
        hmink
    _ = 2 * (2 * Real.pi * I) ^ (1 / p) := by rw [hF_eq, hG_eq]; ring

end CircleTranslationAndMinkowski

/-! ### Counterexample to Literal Unrepaired Lemma 3 -/

section CounterexampleLemma3

/-- Counterexample showing that the literal conjugate-derivative double-integral inequality (both
with the $e^{i\theta} P'(e^{i\theta})$ integrand and with $e^{i\phi} P'(e^{i\theta})$ without
the $2\pi$ factor on the right-hand side) fails for $P(X) = X + 1$, $n = 1$, $p = 2$. -/
theorem counterexample_lemma3_literal :
    let P : ℂ[X] := Polynomial.X + 1
    let Q : ℂ[X] := P.conjReverse 1
    let n : ℕ := 1
    let p : ℝ := 2
    P.degree = (n : WithBot ℕ) ∧ P.eval 0 ≠ 0 ∧ 0 ≤ p ∧
      ((n : ℝ) ^ p *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p <
        ∫ _φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
              Complex.exp ((θ : ℂ) * Complex.I) *
                P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ∧
      ((n : ℝ) ^ p *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p <
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
              Complex.exp ((φ : ℂ) * Complex.I) *
                P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := by
  dsimp only
  let P : ℂ[X] := Polynomial.X + 1
  let Q : ℂ[X] := P.conjReverse 1
  have hP_deg : P.degree = ((1 : ℕ) : WithBot ℕ) := by
    simpa [P] using Polynomial.degree_X_add_C (1 : ℂ)
  have hP_eval0 : P.eval 0 ≠ 0 := by simp [P]
  have hQ_eq : Q = Polynomial.X + 1 := by
    dsimp [Q, P]
    rw [Polynomial.conjReverse_add, ← pow_one Polynomial.X,
      Polynomial.conjReverse_X_pow (by omega), Polynomial.conjReverse_one]
    simp [add_comm]
  have hP_deriv : P.derivative = 1 := by simp [P]
  have hQ_deriv : Q.derivative = 1 := by simp [hQ_eq]
  let I : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi,
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 : ℝ)
  have hI_pos : 0 < I := by
    have hcirc := circleLpIntegral_one_add_pos (p := (2 : ℝ)) two_pos
    rw [circleLpIntegral_def] at hcirc
    have hI_eq : I = circleLpIntegral 2 (fun z ↦ 1 + z) ^ (2 : ℝ) :=
      (circleLpIntegral_rpow two_pos _).symm
    rw [hI_eq]
    exact Real.rpow_pos_of_pos hcirc 2
  have hRHS : ((1 : ℕ) : ℝ) ^ (2 : ℝ) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 : ℝ) = I := by
    have hfun : (fun θ : ℝ ↦ ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 : ℝ)) =
        fun θ : ℝ ↦ ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 : ℝ) := by
      ext θ
      simp [P, add_comm]
    rw [Nat.cast_one, Real.one_rpow, one_mul, hfun]
  have hLHS1 :
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((θ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 : ℝ) =
        2 * Real.pi * I := by
    simp only [hQ_deriv, hP_deriv, Polynomial.eval_one, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  have hLHS2 :
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 : ℝ) =
        2 * Real.pi * I := by
    simp only [hQ_deriv, hP_deriv, Polynomial.eval_one, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
  have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨hP_deg, hP_eval0, by norm_num, ?_, ?_⟩
  · rw [hRHS, hLHS1]
    nlinarith
  · rw [hRHS, hLHS2]
    nlinarith

end CounterexampleLemma3

end Papers.arxiv_1502_05904

end
