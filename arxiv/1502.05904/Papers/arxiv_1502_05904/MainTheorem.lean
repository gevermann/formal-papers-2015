module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Pukhta, "Zygmund's type inequality to
   the polar derivative of a polynomial", arXiv:1502.05904, https://arxiv.org/abs/1502.05904.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1502_05904.LacunaryPolarDerivative
public import Papers.arxiv_1502_05904.ZygmundIntegral

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zygmund-Type $L^p$ Inequalities for Polar Derivatives of Lacunary Polynomials

This module formalizes the main Zygmund-type $L^p$ inequalities for the polar derivative of
polynomials with restricted zeros from M. S. Pukhta, *Zygmund's type inequality to the polar
derivative of a polynomial* (`arXiv:1502.05904`), together with the Section 1 background theorems,
exact norm-ratio reformulations, counterexamples to statement discrepancies, and a non-degenerate
joint witness, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1502.05904».circleLpAvg`: normalized unit-circle $L^p$ average functional,
  with `_def`, bridge to `Polynomial.circleLpNorm`, and reciprocal characterization of
  `deBruijnConst`.
- `Papers.«arxiv-1502.05904».polarDeriv_zygmund_of_pointwise_le`: the double-integral
  polar-derivative $L^p$ inequality driven by any pointwise unit-circle comparison against
  `P.conjReverse n`.
- `Papers.«arxiv-1502.05904».pointwise_polarDeriv_le_conjReverse`,
  `Papers.«arxiv-1502.05904».polarDeriv_zygmund_of_eval_ne_zero_ball`: exterior-disk pointwise
  and $L^p$ polar-derivative Zygmund bounds for `0 ≤ γ ≤ (‖α‖ - 1) / 2`.
- `Papers.«arxiv-1502.05904».polarDeriv_zygmund_lacunary_integral_le`,
  `Papers.«arxiv-1502.05904».polarDeriv_zygmund_upperLacunary_integral_le`,
  `Papers.«arxiv-1502.05904».polarDeriv_zygmund_lacunary_norm_ratio_le`,
  `Papers.«arxiv-1502.05904».polarDeriv_zygmund_upperLacunary_norm_ratio_le`: integral and
  normalized norm-ratio forms of the main lacunary polar-derivative Zygmund inequality.
- `Papers.«arxiv-1502.05904».irshad_liman_shah_polarDeriv_lp_le`,
  `Papers.«arxiv-1502.05904».aziz_rather_polarDeriv_diskFree_lp_le`,
  `Papers.«arxiv-1502.05904».de_bruijn_derivative_lp_le`,
  `Papers.«arxiv-1502.05904».aziz_rather_polarDeriv_lp_le`: Section 1 inequalities of Irshad et al.,
  Aziz–Rather, and De Bruijn.
- `Papers.«arxiv-1502.05904».counterexample_theorem1_literal_K_lt_one`,
  `Papers.«arxiv-1502.05904».counterexample_theorem1_alpha_lt_pow`,
  `Papers.«arxiv-1502.05904».counterexample_eq111_literal_sub_norm`,
  `Papers.«arxiv-1502.05904».witness_polarDeriv_zygmund_lacunary`,
  `Papers.«arxiv-1502.05904».witness_polarDeriv_zygmund_upperLacunary`: explicit $L^2$
  counterexamples and non-degenerate cubic lower- and upper-lacunary witnesses.

## Source correspondence

- Section 1, Theorem A, Eq. (1.5): `aziz_rather_polarDeriv_lp_le` (generalized to all `α : ℂ`).
- Section 1, Theorem A, Eq. (1.6): `de_bruijn_derivative_lp_le`.
- Section 1, Theorem B, Eq. (1.8) (with `P` on the right-hand side matching Remark 1):
  `aziz_rather_polarDeriv_diskFree_lp_le`.
- Section 1, Theorem C, Eq. (1.9) and Remark 1 (`1 ≤ K`): `irshad_liman_shah_polarDeriv_lp_le`.
- Section 1, Theorem 1, Eq. (1.10) (`1 ≤ K`, `K ^ μ ≤ ‖α‖`):
  `polarDeriv_zygmund_lacunary_integral_le`, `polarDeriv_zygmund_upperLacunary_integral_le`.
- Section 1, Theorem 1, Eq. (1.11) (`1 ≤ K`, `K ^ μ ≤ ‖α‖`, numerator `‖α‖ - K ^ μ`):
  `polarDeriv_zygmund_lacunary_norm_ratio_le`, `polarDeriv_zygmund_upperLacunary_norm_ratio_le`.
- Section 3, lines 231–320: `polarDeriv_zygmund_of_pointwise_le`.
  See `README.md#formalization-notes` for details on the statement discrepancies verified by
  `counterexample_theorem1_literal_K_lt_one`, `counterexample_theorem1_alpha_lt_pow`, and
  `counterexample_eq111_literal_sub_norm`.
-/

public section

noncomputable section

open Polynomial
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1502_05904

/-! ### Normalized Circle $L^p$ Average and Auxiliary Integral Helpers -/

section CircleLpAvg

/-- Normalized unit-circle $L^p$ average functional
$\bigl(\frac{1}{2\pi}\int_0^{2\pi} |g(e^{i\theta})|^p\,d\theta\bigr)^{1/p}$. -/
@[expose] def circleLpAvg (p : ℝ) (g : ℂ → ℂ) : ℝ :=
  ((2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p)

/-- Unfolding equation for `circleLpAvg`. -/
theorem circleLpAvg_def (p : ℝ) (g : ℂ → ℂ) :
    circleLpAvg p g =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) :=
  rfl

private lemma intervalIntegral_rpow_norm_nonneg' (p : ℝ) (g : ℂ → ℂ) :
    0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _

/-- `circleLpAvg` is always nonnegative. -/
@[simp] theorem circleLpAvg_nonneg (p : ℝ) (g : ℂ → ℂ) : 0 ≤ circleLpAvg p g :=
  Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral_rpow_norm_nonneg' p g)) _

/-- Bridge between `circleLpAvg` of a polynomial evaluation and `Polynomial.circleLpNorm`. -/
theorem circleLpAvg_eval_eq_circleLpNorm (P : ℂ[X]) (p : ℝ) :
    circleLpAvg p (fun z ↦ P.eval z) = P.circleLpNorm p := by
  rw [circleLpAvg_def, integral_rpow_norm_eval_eq_two_pi_mul_circleAverage, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, Polynomial.circleLpNorm_def, one_div]

/-- Relation between `circleLpAvg` and `circleLpIntegral`:
`circleLpAvg p g = ((2 * Real.pi) ^ (1 / p))⁻¹ * circleLpIntegral p g`. -/
theorem circleLpAvg_eq_inv_two_pi_rpow_mul_circleLpIntegral (p : ℝ) (g : ℂ → ℂ) :
    circleLpAvg p g = ((2 * Real.pi) ^ (1 / p))⁻¹ * circleLpIntegral p g := by
  rw [circleLpAvg_def, circleLpIntegral_def,
    Real.mul_rpow (inv_nonneg.mpr Real.two_pi_pos.le) (intervalIntegral_rpow_norm_nonneg' p g),
    Real.inv_rpow Real.two_pi_pos.le]

/-- Reciprocal characterization of De Bruijn's constant via `circleLpAvg`:
`deBruijnConst p = (circleLpAvg p (fun z ↦ 1 + z))⁻¹`. -/
theorem deBruijnConst_eq_inv_circleLpAvg (p : ℝ) :
    deBruijnConst p = (circleLpAvg p (fun z ↦ 1 + z))⁻¹ := by
  have heq : circleLpAvg p (fun z ↦ 1 + z) = (1 + Polynomial.X : ℂ[X]).circleLpNorm p := by
    rw [← circleLpAvg_eval_eq_circleLpNorm]
    simp [circleLpAvg_def]
  rw [deBruijnConst_eq_inv_circleLpNorm, heq]

/-- Strict positivity of `circleLpAvg p (fun z ↦ 1 + z)` for `p > 0`. -/
theorem circleLpAvg_one_add_pos {p : ℝ} (hp : 0 < p) :
    0 < circleLpAvg p (fun z ↦ 1 + z) := by
  have hde : 0 < deBruijnConst p := deBruijnConst_pos hp
  rw [deBruijnConst_eq_inv_circleLpAvg p, inv_pos] at hde
  exact hde

private lemma circleLpIntegral_congr_norm (p : ℝ) {f g : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = ‖g z‖) :
    circleLpIntegral p f = circleLpIntegral p g := by
  rw [circleLpIntegral_def, circleLpIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [h _ (Complex.norm_exp_ofReal_mul_I θ)]

private lemma circleLpIntegral_conjReverse_eval {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (p : ℝ) :
    circleLpIntegral p (fun z ↦ (P.conjReverse n).eval z) =
      circleLpIntegral p (fun z ↦ P.eval z) :=
  circleLpIntegral_congr_norm p fun _ hz ↦ norm_eval_conjReverse_of_norm_eq_one hdeg hz

private lemma circleLpIntegral_add_le {p : ℝ} (hp : 1 ≤ p) (f g : ℂ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    circleLpIntegral p (fun z ↦ f z + g z) ≤ circleLpIntegral p f + circleLpIntegral p g := by
  let F : ℝ → ℝ → ℂ := fun _ θ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))
  let G : ℝ → ℝ → ℂ := fun _ θ ↦ g (Complex.exp ((θ : ℂ) * Complex.I))
  have hF_cont : Continuous fun x : ℝ × ℝ ↦ F x.1 x.2 := hf.comp (by fun_prop)
  have hG_cont : Continuous fun x : ℝ × ℝ ↦ G x.1 x.2 := hg.comp (by fun_prop)
  have hmink := double_integral_rpow_norm_add_le hp hF_cont hG_cont
  have hconst : ∀ h : ℂ → ℂ,
      (∫ _φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) =
        (2 * Real.pi) ^ (1 / p) * circleLpIntegral p h := fun h ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.mul_rpow Real.two_pi_pos.le (intervalIntegral_rpow_norm_nonneg' p h),
      ← circleLpIntegral_def]
  have hmink' : (2 * Real.pi) ^ (1 / p) * circleLpIntegral p (fun z ↦ f z + g z) ≤
      (2 * Real.pi) ^ (1 / p) * (circleLpIntegral p f + circleLpIntegral p g) := by
    rw [mul_add, ← hconst (fun z ↦ f z + g z), ← hconst f, ← hconst g]
    exact hmink
  exact le_of_mul_le_mul_left hmink' (Real.rpow_pos_of_pos Real.two_pi_pos _)

end CircleLpAvg

/-! ### Section 3: Double-Integral Polar-Derivative Zygmund Engine -/

section Section3Engine

private lemma mul_eval_polarDeriv_conjReverse_identity {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) {z : ℂ} (hz : ‖z‖ = 1) (α : ℂ) :
    z * (polarDeriv n α (P.conjReverse n)).eval z =
      z ^ n * starRingEnd ℂ (P.derivative.eval z) +
        α * z * (P.conjReverse n).derivative.eval z := by
  have hid := mul_eval_derivative_conjReverse_of_norm_eq_one hdeg hz
  have hz_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hterm : z * ((n : ℂ) * (P.conjReverse n).eval z -
      z * (P.conjReverse n).derivative.eval z) =
      z ^ n * starRingEnd ℂ (P.derivative.eval z) := by
    have hsub : (n : ℂ) * (P.conjReverse n).eval z - z * (P.conjReverse n).derivative.eval z =
        z ^ n * starRingEnd ℂ (z * P.derivative.eval z) := by
      linear_combination -hid
    rw [hsub, map_mul]
    calc
      z * (z ^ n * (starRingEnd ℂ z * starRingEnd ℂ (P.derivative.eval z)))
          = z ^ n * (z * starRingEnd ℂ z) * starRingEnd ℂ (P.derivative.eval z) := by ring
      _ = z ^ n * starRingEnd ℂ (P.derivative.eval z) := by rw [hz_conj, mul_one]
  rw [eval_polarDeriv]
  linear_combination hterm

private lemma norm_mul_add_mul_star_eq {n : ℕ} {z w a b : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z ^ n * (starRingEnd ℂ a + w * starRingEnd ℂ b)‖ = ‖b + w * a‖ := by
  have hw_conj : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  have hid : starRingEnd ℂ a + w * starRingEnd ℂ b = w * starRingEnd ℂ (b + w * a) := by
    rw [map_add, map_mul]
    calc
      starRingEnd ℂ a + w * starRingEnd ℂ b
          = (w * starRingEnd ℂ w) * starRingEnd ℂ a + w * starRingEnd ℂ b := by
            rw [hw_conj, one_mul]
      _ = w * (starRingEnd ℂ b + starRingEnd ℂ w * starRingEnd ℂ a) := by ring
  rw [hid, norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul, hw, one_mul, Complex.norm_conj]

/-- **Double-integral polar-derivative Zygmund engine**: any polynomial `P` with vanishing
coefficients above `n` whose unit-circle polar-derivative combination is pointwise dominated by
that of `P.conjReverse n` satisfies the Zygmund-type $L^p$ inequality for `p ≥ 1` and `γ ≥ 0`. -/
theorem polarDeriv_zygmund_of_pointwise_le {n : ℕ} {P : ℂ[X]} (hdeg : ∀ k > n, P.coeff k = 0)
    {α β : ℂ} {γ p : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ)
    (hpt : ∀ z : ℂ, ‖z‖ = 1 →
      ‖z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z‖ ≤
        ‖z * (polarDeriv n α (P.conjReverse n)).eval z +
          (n : ℂ) * (γ : ℂ) * β * (P.conjReverse n).eval z‖) :
    circleLpIntegral p
        (fun z ↦ z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖) * deBruijnConst p *
        circleLpIntegral p (fun z ↦ P.eval z) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_nn : 0 ≤ p := hp_pos.le
  let Q : ℂ[X] := P.conjReverse n
  have hQdeg : ∀ k > n, Q.coeff k = 0 := fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk
  have hQQ : Q.conjReverse n = P := conjReverse_conjReverse hdeg
  let B : ℂ → ℂ := fun z ↦ z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z
  let A : ℂ → ℂ := fun z ↦ z * (polarDeriv n α Q).eval z + (n : ℂ) * (γ : ℂ) * β * Q.eval z
  let c : ℂ := (n : ℂ) * (γ : ℂ) * β
  let H : ℝ → ℝ → ℂ := fun φ θ ↦
    A (Complex.exp ((θ : ℂ) * Complex.I)) +
      Complex.exp ((φ : ℂ) * Complex.I) * B (Complex.exp ((θ : ℂ) * Complex.I))
  have hpt_theta : ∀ θ : ℝ,
      ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
          ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p ≤
        ∫ φ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p := fun θ ↦
    mul_integral_rpow_one_add_le (hpt _ (Complex.norm_exp_ofReal_mul_I θ)) hp_nn
  have hB_cont : Continuous B := by dsimp [B]; fun_prop
  have hA_cont : Continuous A := by dsimp [A]; fun_prop
  have hH_cont : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2 := by dsimp [H, A, B]; fun_prop
  have hL_cont : Continuous fun θ : ℝ ↦
      ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
        ∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p :=
    ((Real.continuous_rpow_const hp_nn).comp (hB_cont.comp (by fun_prop)).norm).mul
      continuous_const
  let Hp : ℝ → ℝ → ℝ := fun φ θ ↦ ‖H φ θ‖ ^ p
  have hHp_cont : Continuous (Function.uncurry Hp) :=
    (Real.continuous_rpow_const hp_nn).comp hH_cont.norm
  have hHp_flip_cont : Continuous (Function.uncurry fun θ φ ↦ ‖H φ θ‖ ^ p) := by
    change Continuous ((Function.uncurry Hp) ∘ Prod.swap)
    exact hHp_cont.comp continuous_swap
  have hR_cont : Continuous fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hHp_flip_cont 0 (2 * Real.pi)
  have hbox : Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi) ⊆
      Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hH_int : MeasureTheory.IntegrableOn (Function.uncurry Hp)
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
    (hHp_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hbox
  have hprod_le :
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) *
          (∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p) ≤
        ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p := by
    calc
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) *
          (∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p)
          = ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
                ∫ φ in (0 : ℝ)..2 * Real.pi,
                  ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p := by
            rw [intervalIntegral.integral_mul_const]
      _ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hL_cont.intervalIntegrable 0 (2 * Real.pi))
            (hR_cont.intervalIntegrable 0 (2 * Real.pi))
            fun θ _ ↦ hpt_theta θ
      _ = ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p :=
          (MeasureTheory.intervalIntegral_intervalIntegral_swap hH_int).symm
  let T1 : ℝ → ℝ → ℂ := fun φ θ ↦
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp ((φ : ℂ) * Complex.I)
    z ^ n * (starRingEnd ℂ (P.derivative.eval z) + w * starRingEnd ℂ (Q.derivative.eval z))
  let T2 : ℝ → ℝ → ℂ := fun φ θ ↦
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp ((φ : ℂ) * Complex.I)
    α * z * (Q.derivative.eval z + w * P.derivative.eval z)
  let T3 : ℝ → ℝ → ℂ := fun φ θ ↦
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp ((φ : ℂ) * Complex.I)
    c * (Q.eval z + w * P.eval z)
  have hH_split : ∀ φ θ : ℝ, H φ θ = (T1 φ θ + T2 φ θ) + T3 φ θ := by
    intro φ θ
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp ((φ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hAQ := mul_eval_polarDeriv_conjReverse_identity hdeg hz α
    have hBP : z * (polarDeriv n α P).eval z =
        z ^ n * starRingEnd ℂ (Q.derivative.eval z) + α * z * P.derivative.eval z := by
      have hid := mul_eval_polarDeriv_conjReverse_identity hQdeg hz α
      rwa [hQQ] at hid
    change A z + w * B z = (T1 φ θ + T2 φ θ) + T3 φ θ
    dsimp [A, B, T1, T2, T3, c]
    rw [hAQ, hBP]
    ring
  have hT1_cont : Continuous fun x : ℝ × ℝ ↦ T1 x.1 x.2 := by dsimp [T1]; fun_prop
  have hT2_cont : Continuous fun x : ℝ × ℝ ↦ T2 x.1 x.2 := by dsimp [T2]; fun_prop
  have hT3_cont : Continuous fun x : ℝ × ℝ ↦ T3 x.1 x.2 := by dsimp [T3]; fun_prop
  have hT12_cont : Continuous fun x : ℝ × ℝ ↦ T1 x.1 x.2 + T2 x.1 x.2 :=
    hT1_cont.add hT2_cont
  have hM12 := double_integral_rpow_norm_add_le hp (F := fun φ θ ↦ T1 φ θ + T2 φ θ) (G := T3)
    hT12_cont hT3_cont
  have hM1 := double_integral_rpow_norm_add_le hp hT1_cont hT2_cont
  have hH_eq_rpow :
      (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p) ^ (1 / p) =
        (∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖(T1 φ θ + T2 φ θ) + T3 φ θ‖ ^ p) ^ (1 / p) := by
    congr 2; ext φ; congr 1; ext θ; rw [hH_split φ θ]
  let D : ℝ := ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
    ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
      Complex.exp ((φ : ℂ) * Complex.I) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  have hT1_norm :
      (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T1 φ θ‖ ^ p) ^ (1 / p) =
        D ^ (1 / p) := by
    congr 2; ext φ; congr 1; ext θ
    dsimp [T1]
    rw [norm_mul_add_mul_star_eq (Complex.norm_exp_ofReal_mul_I θ)
      (Complex.norm_exp_ofReal_mul_I φ)]
  have hT2_norm :
      (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T2 φ θ‖ ^ p) ^ (1 / p) =
        ‖α‖ * D ^ (1 / p) := by
    have hpt2 : ∀ φ θ : ℝ, ‖T2 φ θ‖ =
        ‖α‖ * ‖Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.exp ((φ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := fun φ θ ↦ by
      dsimp [T2]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have heq2 : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T2 φ θ‖ ^ p =
        ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖α * (Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I)))‖ ^ p := by
      congr 1; ext φ; congr 1; ext θ
      rw [hpt2 φ θ, norm_mul]
    rw [heq2, double_integral_rpow_norm_const_mul hp_pos α]
  let I : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p
  have hD_le : D ^ (1 / p) ≤ (n : ℝ) * (2 * Real.pi * I) ^ (1 / p) :=
    double_integral_conjReverse_deriv_add_rpow_le hp_pos hdeg
  have hT3_norm :
      (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T3 φ θ‖ ^ p) ^ (1 / p) =
        ‖c‖ * (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            Complex.exp ((φ : ℂ) * Complex.I) *
              P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
    exact double_integral_rpow_norm_const_mul hp_pos c
  have hQ_le := double_integral_conjReverse_add_le hp hdeg
  have hc_norm : ‖c‖ = (n : ℝ) * γ * ‖β‖ := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hγ]
  have h2piI_eq : (2 * Real.pi * I) ^ (1 / p) =
      (2 * Real.pi) ^ (1 / p) * circleLpIntegral p (fun z ↦ P.eval z) := by
    dsimp [I]
    rw [Real.mul_rpow Real.two_pi_pos.le (intervalIntegral_rpow_norm_nonneg' p (fun z ↦ P.eval z)),
      circleLpIntegral_def]
  have hprod_nn : 0 ≤ (∫ θ in (0 : ℝ)..2 * Real.pi, ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) *
      (∫ φ in (0 : ℝ)..2 * Real.pi, ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p) :=
    mul_nonneg (intervalIntegral_rpow_norm_nonneg' p B)
      (intervalIntegral_rpow_norm_nonneg' p (fun z ↦ 1 + z))
  have hLHS_rpow :
      ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) *
          (∫ φ in (0 : ℝ)..2 * Real.pi,
            ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p)) ^ (1 / p) =
        circleLpIntegral p B * circleLpIntegral p (fun z ↦ 1 + z) := by
    rw [Real.mul_rpow (intervalIntegral_rpow_norm_nonneg' p B)
        (intervalIntegral_rpow_norm_nonneg' p (fun z ↦ 1 + z)),
      ← circleLpIntegral_def, ← circleLpIntegral_def]
  have hRHS_bound :
      circleLpIntegral p B * circleLpIntegral p (fun z ↦ 1 + z) ≤
        ((n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖)) *
          ((2 * Real.pi) ^ (1 / p) * circleLpIntegral p (fun z ↦ P.eval z)) := by
    calc
      circleLpIntegral p B * circleLpIntegral p (fun z ↦ 1 + z)
          = ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖B (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) *
              (∫ φ in (0 : ℝ)..2 * Real.pi,
                ‖(1 : ℂ) + Complex.exp ((φ : ℂ) * Complex.I)‖ ^ p)) ^ (1 / p) := hLHS_rpow.symm
      _ ≤ (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H φ θ‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hprod_nn hprod_le (div_nonneg zero_le_one hp_pos.le)
      _ ≤ (∫ φ in (0 : ℝ)..2 * Real.pi,
            ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T1 φ θ + T2 φ θ‖ ^ p) ^ (1 / p) +
            (∫ φ in (0 : ℝ)..2 * Real.pi,
              ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T3 φ θ‖ ^ p) ^ (1 / p) := by
          rw [hH_eq_rpow]; exact hM12
      _ ≤ ((∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T1 φ θ‖ ^ p) ^ (1 / p) +
            (∫ φ in (0 : ℝ)..2 * Real.pi,
              ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T2 φ θ‖ ^ p) ^ (1 / p)) +
            (∫ φ in (0 : ℝ)..2 * Real.pi,
              ∫ θ in (0 : ℝ)..2 * Real.pi, ‖T3 φ θ‖ ^ p) ^ (1 / p) :=
          add_le_add hM1 le_rfl
      _ = (1 + ‖α‖) * D ^ (1 / p) +
            ‖c‖ * (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
                Complex.exp ((φ : ℂ) * Complex.I) *
                  P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
          rw [hT1_norm, hT2_norm, hT3_norm]; ring
      _ ≤ (1 + ‖α‖) * ((n : ℝ) * (2 * Real.pi * I) ^ (1 / p)) +
            ((n : ℝ) * γ * ‖β‖) * (2 * (2 * Real.pi * I) ^ (1 / p)) := by
          rw [hc_norm]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hD_le (by positivity))
            (mul_le_mul_of_nonneg_left hQ_le (by positivity))
      _ = ((n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖)) *
            ((2 * Real.pi) ^ (1 / p) * circleLpIntegral p (fun z ↦ P.eval z)) := by
          rw [h2piI_eq]; ring
  have h1add_pos : 0 < circleLpIntegral p (fun z ↦ 1 + z) := circleLpIntegral_one_add_pos hp_pos
  calc
    circleLpIntegral p B
        ≤ (((n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖)) *
            ((2 * Real.pi) ^ (1 / p) * circleLpIntegral p (fun z ↦ P.eval z))) /
            circleLpIntegral p (fun z ↦ 1 + z) :=
          (le_div_iff₀ h1add_pos).mpr hRHS_bound
    _ = (n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖) *
          ((2 * Real.pi) ^ (1 / p) / circleLpIntegral p (fun z ↦ 1 + z)) *
          circleLpIntegral p (fun z ↦ P.eval z) := by ring
    _ = (n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z) := by
        rw [← deBruijnConst_eq_two_pi_rpow_div_circleLpIntegral hp_pos]

end Section3Engine

/-! ### Exterior-Disk Pointwise Comparison and Master Zygmund Inequality -/

section ExteriorDiskPointwise

private lemma norm_conjReverse_le_of_norm_lt_one {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) :
    ‖(P.conjReverse n).eval u‖ ≤ ‖P.eval u‖ := by
  have hle_pos : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < 1 → ‖(P.conjReverse n).eval w‖ ≤ ‖P.eval w‖ := by
    intro w hw0 hw1
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
    let v : ℂ := (starRingEnd ℂ w)⁻¹
    have hv_gt : 1 < ‖v‖ := by
      dsimp [v]
      rw [norm_inv, Complex.norm_conj]
      exact one_lt_inv_iff₀.mpr ⟨hw0, hw1⟩
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv : (starRingEnd ℂ v)⁻¹ = w := by
      dsimp [v]
      rw [map_inv₀, Complex.conj_conj, inv_inv]
    have hext := norm_eval_le_norm_eval_conjReverse hdeg hzero hv_gt.le
    have hP_eq : ‖(P.conjReverse n).eval w‖ = ‖w‖ ^ n * ‖P.eval v‖ := by
      rw [eval_conjReverse_of_ne_zero hdeg hw_ne, norm_mul, norm_pow, Complex.norm_conj]
    have hQ_eq : ‖P.eval w‖ = ‖w‖ ^ n * ‖(P.conjReverse n).eval v‖ := by
      have hcr := congrArg norm (eval_conjReverse_of_ne_zero
        (fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk) hw_ne (p := P.conjReverse n))
      rw [conjReverse_conjReverse hdeg, norm_mul, norm_pow, Complex.norm_conj] at hcr
      exact hcr
    rw [hP_eq, hQ_eq]
    exact mul_le_mul_of_nonneg_left hext (pow_nonneg hw0.le n)
  by_cases hu0 : u = 0
  · subst hu0
    let seq : ℕ → ℂ := fun m ↦ ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hL : Filter.Tendsto (fun m ↦ ‖(P.conjReverse n).eval (seq m)‖)
        Filter.atTop (𝓝 ‖(P.conjReverse n).eval 0‖) :=
      (P.conjReverse n).continuous.norm.tendsto 0 |>.comp hseq_tend
    have hR : Filter.Tendsto (fun m ↦ ‖P.eval (seq m)‖) Filter.atTop (𝓝 ‖P.eval 0‖) :=
      P.continuous.norm.tendsto 0 |>.comp hseq_tend
    refine le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m ↦ ?_)
    have hm_pos : 0 < ‖seq m‖ := by
      dsimp [seq]
      rw [Complex.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      positivity
    have hm_lt : ‖seq m‖ < 1 := by
      dsimp [seq]
      rw [Complex.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_lt_one_iff₀]
      right; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hle_pos (seq m) hm_pos hm_lt
  · exact hle_pos u (norm_pos_iff.mpr hu0) hu

private lemma pointwise_polarDeriv_le_conjReverse_strict {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (hzero : ∀ w : ℂ, ‖w‖ ≤ 1 → P.eval w ≠ 0)
    {α β : ℂ} (hα : 1 < ‖α‖) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < (‖α‖ - 1) / 2)
    (hβ : ‖β‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z‖ ≤
      ‖z * (polarDeriv n α (P.conjReverse n)).eval z +
        (n : ℂ) * (γ : ℂ) * β * (P.conjReverse n).eval z‖ := by
  let Q : ℂ[X] := P.conjReverse n
  let c : ℂ := (n : ℂ) * (γ : ℂ) * β
  let B : ℂ := z * (polarDeriv n α P).eval z + c * P.eval z
  let A : ℂ := z * (polarDeriv n α Q).eval z + c * Q.eval z
  change ‖B‖ ≤ ‖A‖
  by_contra! hgt
  have hB0 : B ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg A).trans_lt hgt).ne'
  let lam : ℂ := A / B
  have hlam_lt : ‖lam‖ < 1 := by
    dsimp [lam]; rw [norm_div, div_lt_one (norm_pos_iff.mpr hB0)]; exact hgt
  let F : ℂ[X] := Q - C lam * P
  let G : ℂ[X] := F.conjReverse n
  have hF_deg : ∀ k > n, F.coeff k = 0 := fun k hk ↦ by
    simp [F, Q, coeff_conjReverse_eq_zero_of_gt hk, hdeg k hk]
  have hG_deg : ∀ k > n, G.coeff k = 0 := fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk
  have hG_eq : G = P - C (starRingEnd ℂ lam) * Q := by
    dsimp [G, F, Q]
    rw [conjReverse_sub, conjReverse_conjReverse hdeg, conjReverse_C_mul]
  have hG_nzero : ∀ u : ℂ, ‖u‖ < 1 → G.eval u ≠ 0 := by
    intro u hu hG0
    have hP_u_ne : P.eval u ≠ 0 := hzero u hu.le
    have hQ_le_P : ‖Q.eval u‖ ≤ ‖P.eval u‖ :=
      norm_conjReverse_le_of_norm_lt_one hdeg (fun w hw ↦ hzero w hw.le) hu
    have heq : P.eval u = starRingEnd ℂ lam * Q.eval u := by
      rw [hG_eq, eval_sub, eval_mul, eval_C] at hG0
      exact sub_eq_zero.mp hG0
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_conj] at hnorm
    have hlt : ‖P.eval u‖ < ‖P.eval u‖ := by
      calc
        ‖P.eval u‖ = ‖lam‖ * ‖Q.eval u‖ := hnorm
        _ ≤ ‖lam‖ * ‖P.eval u‖ := mul_le_mul_of_nonneg_left hQ_le_P (norm_nonneg lam)
        _ < 1 * ‖P.eval u‖ := mul_lt_mul_of_pos_right hlam_lt (norm_pos_iff.mpr hP_u_ne)
        _ = ‖P.eval u‖ := one_mul _
    exact lt_irrefl _ hlt
  have hmalik := mul_norm_eval_derivative_le_conjReverse hG_deg le_rfl hG_nzero hz
  rw [one_mul] at hmalik
  have hG_cr : G.conjReverse n = F := conjReverse_conjReverse hF_deg
  rw [hG_cr, norm_eval_derivative_conjReverse_of_norm_eq_one hF_deg hz] at hmalik
  have hP_ne_z : P.eval z ≠ 0 := hzero z hz.le
  have hFz_ne : F.eval z ≠ 0 := by
    intro hF0
    have heq : Q.eval z = lam * P.eval z :=
      sub_eq_zero.mp (by simpa [F] using hF0)
    have hnorm := congrArg norm heq
    rw [norm_mul, norm_eval_conjReverse_of_norm_eq_one hdeg hz] at hnorm
    have hlt : ‖P.eval z‖ < ‖P.eval z‖ := by
      calc
        ‖P.eval z‖ = ‖lam‖ * ‖P.eval z‖ := hnorm
        _ < 1 * ‖P.eval z‖ := mul_lt_mul_of_pos_right hlam_lt (norm_pos_iff.mpr hP_ne_z)
        _ = ‖P.eval z‖ := one_mul _
    exact lt_irrefl _ hlt
  have hP_le : (n : ℝ) * ‖F.eval z‖ ≤ 2 * ‖F.derivative.eval z‖ := by
    have hsplit : (n : ℂ) * F.eval z =
        ((n : ℂ) * F.eval z - z * F.derivative.eval z) + z * F.derivative.eval z := by ring
    have hnorm := congrArg norm hsplit
    rw [norm_mul, Complex.norm_natCast] at hnorm
    have htri := norm_add_le ((n : ℂ) * F.eval z - z * F.derivative.eval z)
      (z * F.derivative.eval z)
    rw [← hnorm, norm_mul, hz, one_mul] at htri
    linarith
  have hD_ge : (‖α‖ - 1) * ‖F.derivative.eval z‖ ≤ ‖(polarDeriv n α F).eval z‖ := by
    have hsplit : α * F.derivative.eval z =
        (polarDeriv n α F).eval z - ((n : ℂ) * F.eval z - z * F.derivative.eval z) := by
      rw [eval_polarDeriv]; ring
    have htri := norm_sub_le ((polarDeriv n α F).eval z)
      ((n : ℂ) * F.eval z - z * F.derivative.eval z)
    rw [← hsplit, norm_mul] at htri
    linarith
  have hα_sub : 0 < ‖α‖ - 1 := sub_pos.mpr hα
  have hF_lower : (n : ℝ) * ((‖α‖ - 1) / 2) * ‖F.eval z‖ ≤ ‖(polarDeriv n α F).eval z‖ := by
    calc
      (n : ℝ) * ((‖α‖ - 1) / 2) * ‖F.eval z‖
          = ((‖α‖ - 1) / 2) * ((n : ℝ) * ‖F.eval z‖) := by ring
      _ ≤ ((‖α‖ - 1) / 2) * (2 * ‖F.derivative.eval z‖) :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ = (‖α‖ - 1) * ‖F.derivative.eval z‖ := by ring
      _ ≤ ‖(polarDeriv n α F).eval z‖ := hD_ge
  have hcancel : z * (polarDeriv n α F).eval z + c * F.eval z = 0 := by
    have hlin : (polarDeriv n α F).eval z =
        (polarDeriv n α Q).eval z - lam * (polarDeriv n α P).eval z := by
      simp only [F, map_sub]
      rw [← smul_eq_C_mul, map_smul, eval_sub, eval_smul, smul_eq_mul]
    have hFeval : F.eval z = Q.eval z - lam * P.eval z := by simp [F]
    rw [hlin, hFeval]
    have halg : z * ((polarDeriv n α Q).eval z - lam * (polarDeriv n α P).eval z) +
        c * (Q.eval z - lam * P.eval z) = A - lam * B := by
      dsimp [A, B]; ring
    rw [halg]
    dsimp [lam]
    rw [div_mul_cancel₀ _ hB0, sub_self]
  have hD_eq : z * (polarDeriv n α F).eval z = -(c * F.eval z) :=
    eq_neg_of_add_eq_zero_left hcancel
  have hD_norm : ‖(polarDeriv n α F).eval z‖ = (n : ℝ) * γ * ‖β‖ * ‖F.eval z‖ := by
    calc
      ‖(polarDeriv n α F).eval z‖ = ‖z * (polarDeriv n α F).eval z‖ := by
          rw [norm_mul, hz, one_mul]
      _ = ‖-(c * F.eval z)‖ := by rw [hD_eq]
      _ = (n : ℝ) * γ * ‖β‖ * ‖F.eval z‖ := by
          dsimp [c]
          rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_of_nonneg hγ0]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hFz_pos : 0 < ‖F.eval z‖ := norm_pos_iff.mpr hFz_ne
  have hγβ_lt : γ * ‖β‖ < (‖α‖ - 1) / 2 :=
    (mul_le_of_le_one_right hγ0 hβ).trans_lt hγ1
  have hstrict : (n : ℝ) * (γ * ‖β‖) * ‖F.eval z‖ < (n : ℝ) * ((‖α‖ - 1) / 2) * ‖F.eval z‖ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hγβ_lt hn_pos) hFz_pos
  linarith

/-- **Pointwise exterior-disk comparison**: if `P` has vanishing coefficients above `n` and no
zeros in the open unit disk `‖w‖ < 1`, then for `1 ≤ ‖α‖`, `0 ≤ γ ≤ (‖α‖ - 1) / 2`, `‖β‖ ≤ 1`,
and `‖z‖ = 1`, `‖z D_α P(z) + n γ β P(z)‖ ≤ ‖z D_α (P^{*,n})(z) + n γ β P^{*,n}(z)‖`. -/
theorem pointwise_polarDeriv_le_conjReverse {n : ℕ} {P : ℂ[X]} (hdeg : ∀ k > n, P.coeff k = 0)
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {α β : ℂ} (hα : 1 ≤ ‖α‖) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ (‖α‖ - 1) / 2) (hβ : ‖β‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z‖ ≤
      ‖z * (polarDeriv n α (P.conjReverse n)).eval z +
        (n : ℂ) * (γ : ℂ) * β * (P.conjReverse n).eval z‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hP_eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero
      (Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr hdeg))
    have hQ_eq : P.conjReverse 0 = C (starRingEnd ℂ (P.coeff 0)) := by
      conv_lhs => rw [hP_eq, conjReverse_C, monomial_zero_left]
    rw [hQ_eq, hP_eq]
    simp [polarDeriv_C]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let u : ℂ := α / (‖α‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg α), div_self (norm_ne_zero_iff.mpr hα0)]
  let rseq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  let Pseq : ℕ → ℂ[X] := fun m ↦ P.comp (C (rseq m : ℂ) * X)
  let αseq : ℕ → ℂ := fun m ↦ α + ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u
  have hr_pos : ∀ m : ℕ, 0 < rseq m := fun m ↦ by
    dsimp [rseq]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 :=
      (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    linarith
  have hr_lt : ∀ m : ℕ, rseq m < 1 := fun m ↦ by
    dsimp [rseq]
    have hinv : 0 < ((m : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hPseq_deg : ∀ m : ℕ, ∀ k > n, (Pseq m).coeff k = 0 := fun m k hk ↦ by
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hP_nat : P.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hdeg
    have hcx_nat : (C (rseq m : ℂ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    calc
      (Pseq m).natDegree ≤ P.natDegree * (C (rseq m : ℂ) * X).natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hP_nat hcx_nat
      _ = n := mul_one n
      _ < k := hk
  have hPseq_nzero : ∀ m : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1 → (Pseq m).eval w ≠ 0 := fun m w hw ↦ by
    dsimp [Pseq]
    rw [eval_comp, eval_mul, eval_C, eval_X]
    refine hzero _ ?_
    rw [norm_mul, Complex.norm_of_nonneg (hr_pos m).le]
    calc
      rseq m * ‖w‖ ≤ rseq m * 1 := mul_le_mul_of_nonneg_left hw (hr_pos m).le
      _ = rseq m := mul_one _
      _ < 1 := hr_lt m
  have hαseq_norm : ∀ m : ℕ, ‖αseq m‖ = ‖α‖ + ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    have hfac : αseq m = ((‖α‖ + ((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u := by
      dsimp [αseq, u]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0)]
    rw [hfac, norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg (by positivity)]
  have hαseq_gt : ∀ m : ℕ, 1 < ‖αseq m‖ := fun m ↦ by
    rw [hαseq_norm m]
    have hinv : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hγ_lt : ∀ m : ℕ, γ < (‖αseq m‖ - 1) / 2 := fun m ↦ by
    rw [hαseq_norm m]
    have hinv : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hr_tend : Filter.Tendsto rseq Filter.atTop (𝓝 (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rseq] using tendsto_const_nhds.sub hinv
  have hα_tend : Filter.Tendsto αseq Filter.atTop (𝓝 α) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))
        Filter.atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [αseq] using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
  have hr_complex : Filter.Tendsto (fun m : ℕ ↦ (rseq m : ℂ)) Filter.atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
  have hrz_tend : Filter.Tendsto (fun m : ℕ ↦ (rseq m : ℂ) * z) Filter.atTop (𝓝 z) := by
    simpa using hr_complex.mul tendsto_const_nhds
  have hP_tend : Filter.Tendsto (fun m : ℕ ↦ (Pseq m).eval z) Filter.atTop (𝓝 (P.eval z)) := by
    have hev : (fun m : ℕ ↦ (Pseq m).eval z) = fun m ↦ P.eval ((rseq m : ℂ) * z) := by
      ext m; simp [Pseq]
    rw [hev]
    exact (P.continuous.tendsto z).comp hrz_tend
  have hPd_tend : Filter.Tendsto (fun m : ℕ ↦ (Pseq m).derivative.eval z)
      Filter.atTop (𝓝 (P.derivative.eval z)) := by
    have hev : (fun m : ℕ ↦ (Pseq m).derivative.eval z) =
        fun m ↦ (rseq m : ℂ) * P.derivative.eval ((rseq m : ℂ) * z) := by
      ext m
      simp [Pseq, derivative_comp]
    rw [hev]
    simpa using hr_complex.mul ((P.derivative.continuous.tendsto z).comp hrz_tend)
  have hQ_tend : Filter.Tendsto (fun m : ℕ ↦ ((Pseq m).conjReverse n).eval z)
      Filter.atTop (𝓝 ((P.conjReverse n).eval z)) := by
    have hev : (fun m : ℕ ↦ ((Pseq m).conjReverse n).eval z) =
        fun m ↦ z ^ n * starRingEnd ℂ ((Pseq m).eval z) := by
      ext m
      exact eval_conjReverse_of_norm_eq_one (hPseq_deg m) hz
    rw [hev, eval_conjReverse_of_norm_eq_one hdeg hz]
    exact tendsto_const_nhds.mul (Complex.continuous_conj.tendsto _ |>.comp hP_tend)
  have hQd_tend : Filter.Tendsto (fun m : ℕ ↦ ((Pseq m).conjReverse n).derivative.eval z)
      Filter.atTop (𝓝 ((P.conjReverse n).derivative.eval z)) := by
    have hform : ∀ R : ℂ[X], (∀ k > n, R.coeff k = 0) →
        (R.conjReverse n).derivative.eval z =
          z⁻¹ * ((n : ℂ) * (R.conjReverse n).eval z -
            z ^ n * starRingEnd ℂ (z * R.derivative.eval z)) := fun R hR ↦ by
      have hid := mul_eval_derivative_conjReverse_of_norm_eq_one hR hz
      exact (eq_inv_mul_iff_mul_eq₀ hz0).mpr hid
    have hev : (fun m : ℕ ↦ ((Pseq m).conjReverse n).derivative.eval z) =
        fun m ↦ z⁻¹ * ((n : ℂ) * ((Pseq m).conjReverse n).eval z -
          z ^ n * starRingEnd ℂ (z * (Pseq m).derivative.eval z)) := by
      ext m; exact hform (Pseq m) (hPseq_deg m)
    rw [hev, hform P hdeg]
    refine tendsto_const_nhds.mul ((tendsto_const_nhds.mul hQ_tend).sub
      (tendsto_const_nhds.mul (Complex.continuous_conj.tendsto _ |>.comp
        (tendsto_const_nhds.mul hPd_tend))))
  have hLHS_tend : Filter.Tendsto (fun m : ℕ ↦
      ‖z * (polarDeriv n (αseq m) (Pseq m)).eval z +
        (n : ℂ) * (γ : ℂ) * β * (Pseq m).eval z‖)
      Filter.atTop
      (𝓝 ‖z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z‖) := by
    simp_rw [eval_polarDeriv]
    exact (((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hP_tend).add
      ((hα_tend.sub tendsto_const_nhds).mul hPd_tend))).add
      (tendsto_const_nhds.mul hP_tend)).norm)
  have hRHS_tend : Filter.Tendsto (fun m : ℕ ↦
      ‖z * (polarDeriv n (αseq m) ((Pseq m).conjReverse n)).eval z +
        (n : ℂ) * (γ : ℂ) * β * ((Pseq m).conjReverse n).eval z‖)
      Filter.atTop
      (𝓝 ‖z * (polarDeriv n α (P.conjReverse n)).eval z +
        (n : ℂ) * (γ : ℂ) * β * (P.conjReverse n).eval z‖) := by
    simp_rw [eval_polarDeriv]
    exact (((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hQ_tend).add
      ((hα_tend.sub tendsto_const_nhds).mul hQd_tend))).add
      (tendsto_const_nhds.mul hQ_tend)).norm)
  refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Filter.Eventually.of_forall fun m ↦ ?_)
  exact pointwise_polarDeriv_le_conjReverse_strict hn (hPseq_deg m) (hPseq_nzero m)
    (hαseq_gt m) hγ0 (hγ_lt m) hβ hz

/-- **Master exterior-disk polar-derivative Zygmund inequality**: if `P` has vanishing
coefficients above `n` and no zeros in `‖w‖ < 1`, then for `1 ≤ ‖α‖`, `0 ≤ γ ≤ (‖α‖ - 1) / 2`,
`‖β‖ ≤ 1`, and `p ≥ 1`, `circleLpIntegral p (z * D_α P(z) + n γ β P(z))` is at most
`n (1 + ‖α‖ + 2 γ ‖β‖) C_p circleLpIntegral p P`. -/
theorem polarDeriv_zygmund_of_eval_ne_zero_ball {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {α β : ℂ} (hα : 1 ≤ ‖α‖) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ (‖α‖ - 1) / 2)
    (hβ : ‖β‖ ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    circleLpIntegral p
        (fun z ↦ z * (polarDeriv n α P).eval z + (n : ℂ) * (γ : ℂ) * β * P.eval z) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * γ * ‖β‖) * deBruijnConst p *
        circleLpIntegral p (fun z ↦ P.eval z) :=
  polarDeriv_zygmund_of_pointwise_le hdeg hp hγ0
    (fun _ hz ↦ pointwise_polarDeriv_le_conjReverse hdeg hzero hα hγ0 hγ1 hβ hz)

end ExteriorDiskPointwise

/-! ### Main Lacunary Polar-Derivative Zygmund Theorems and Section 1 Inequalities -/

section MainAndSection1

private lemma coeff_eq_zero_of_degree_eq_nat {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n) :
    ∀ k > n, P.coeff k = 0 := fun _ hk ↦
  coeff_eq_zero_of_degree_lt (hdeg ▸ WithBot.coe_lt_coe.mpr hk)

private lemma gamma_bounds_of_pow_le {K : ℝ} {μ : ℕ} (hK : 1 ≤ K) {α : ℂ} (hα : K ^ μ ≤ ‖α‖) :
    1 ≤ ‖α‖ ∧ 0 ≤ (‖α‖ - K ^ μ) / (K ^ μ + 1) ∧
      (‖α‖ - K ^ μ) / (K ^ μ + 1) ≤ (‖α‖ - 1) / 2 := by
  have hKμ1 : 1 ≤ K ^ μ := one_le_pow₀ hK
  have hα1 : 1 ≤ ‖α‖ := hKμ1.trans hα
  have hden : 0 < K ^ μ + 1 := by positivity
  have hγ0 : 0 ≤ (‖α‖ - K ^ μ) / (K ^ μ + 1) := div_nonneg (sub_nonneg.mpr hα) hden.le
  have hdiff : (‖α‖ - 1) / 2 - (‖α‖ - K ^ μ) / (K ^ μ + 1) =
      ((K ^ μ - 1) * (‖α‖ + 1)) / (2 * (K ^ μ + 1)) := by
    field_simp [hden.ne']
    ring
  have hdiff_nn : 0 ≤ (‖α‖ - 1) / 2 - (‖α‖ - K ^ μ) / (K ^ μ + 1) := by
    rw [hdiff]
    have hnum : 0 ≤ (K ^ μ - 1) * (‖α‖ + 1) :=
      mul_nonneg (sub_nonneg.mpr hKμ1) (by positivity)
    exact div_nonneg hnum (by positivity)
  exact ⟨hα1, hγ0, sub_nonneg.mp hdiff_nn⟩

/-- **Main lacunary polar-derivative Zygmund inequality (integral form, lower-lacunary)**:
if `P : ℂ[X]` satisfies `IsLowerLacunary n μ P`, `1 ≤ K`, `P` has no zeros in `‖w‖ < K`,
`K ^ μ ≤ ‖α‖`, `‖β‖ ≤ 1`, and `1 ≤ p`, then
`circleLpIntegral p (e^{iθ} D_α P(e^{iθ}) + n ((‖α‖ - K^μ)/(K^μ + 1)) β P(e^{iθ})) ≤
n (1 + ‖α‖ + 2 ((‖α‖ - K^μ)/(K^μ + 1)) ‖β‖) C_p circleLpIntegral p P`. -/
theorem polarDeriv_zygmund_lacunary_integral_le {P : ℂ[X]} {n μ : ℕ}
    (hPlac : IsLowerLacunary n μ P) {K : ℝ} (hK : 1 ≤ K)
    (hzero : ∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) {α β : ℂ} (hα : K ^ μ ≤ ‖α‖) (hβ : ‖β‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
            (polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β *
            P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  obtain ⟨hα1, hγ0, hγ1⟩ := gamma_bounds_of_pow_le hK hα
  exact polarDeriv_zygmund_of_eval_ne_zero_ball hPlac.1
    (fun w hw ↦ hzero w (hw.trans_le hK)) hα1 hγ0 hγ1 hβ hp

/-- **Main lacunary polar-derivative Zygmund inequality (integral form, upper-lacunary)**:
if `P : ℂ[X]` satisfies `IsUpperLacunary n μ P`, `1 ≤ K`, `P` has no zeros in `‖w‖ < K`,
`K ^ μ ≤ ‖α‖`, `‖β‖ ≤ 1`, and `1 ≤ p`, then
`circleLpIntegral p (e^{iθ} D_α P(e^{iθ}) + n ((‖α‖ - K^μ)/(K^μ + 1)) β P(e^{iθ})) ≤
n (1 + ‖α‖ + 2 ((‖α‖ - K^μ)/(K^μ + 1)) ‖β‖) C_p circleLpIntegral p P`. -/
theorem polarDeriv_zygmund_upperLacunary_integral_le {P : ℂ[X]} {n μ : ℕ}
    (hPlac : IsUpperLacunary n μ P) {K : ℝ} (hK : 1 ≤ K)
    (hzero : ∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) {α β : ℂ} (hα : K ^ μ ≤ ‖α‖) (hβ : ‖β‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
            (polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β *
            P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  obtain ⟨hα1, hγ0, hγ1⟩ := gamma_bounds_of_pow_le hK hα
  exact polarDeriv_zygmund_of_eval_ne_zero_ball hPlac.1
    (fun w hw ↦ hzero w (hw.trans_le hK)) hα1 hγ0 hγ1 hβ hp

private theorem norm_ratio_of_circleLpIntegral_le {F P : ℂ → ℂ} {M p : ℝ}
    (h : circleLpIntegral p F ≤ M * deBruijnConst p * circleLpIntegral p P) :
    circleLpAvg p F ≤ M * (circleLpAvg p P / circleLpAvg p (fun z ↦ 1 + z)) := by
  have hinv_pos : 0 < ((2 * Real.pi) ^ (1 / p))⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _)
  have hmul := mul_le_mul_of_nonneg_left h hinv_pos.le
  rw [← circleLpAvg_eq_inv_two_pi_rpow_mul_circleLpIntegral] at hmul
  calc
    circleLpAvg p F ≤ ((2 * Real.pi) ^ (1 / p))⁻¹ *
        (M * deBruijnConst p * circleLpIntegral p P) := hmul
    _ = M * deBruijnConst p * (((2 * Real.pi) ^ (1 / p))⁻¹ * circleLpIntegral p P) := by ring
    _ = M * (circleLpAvg p (fun z ↦ 1 + z))⁻¹ * circleLpAvg p P := by
        rw [← circleLpAvg_eq_inv_two_pi_rpow_mul_circleLpIntegral,
          deBruijnConst_eq_inv_circleLpAvg p]
    _ = M * (circleLpAvg p P / circleLpAvg p (fun z ↦ 1 + z)) := by
        rw [div_eq_mul_inv]; ring

/-- **Main lacunary polar-derivative Zygmund inequality (normalized norm-ratio form,
lower-lacunary)**: for `P : ℂ[X]` satisfying `IsLowerLacunary n μ P`, `1 ≤ K`, no zeros in
`‖w‖ < K`, `K ^ μ ≤ ‖α‖`, `‖β‖ ≤ 1`, and `1 ≤ p`, normalized $L^p$ average form with denominator
`circleLpAvg p (1 + ·)` and numerator `‖α‖ - K ^ μ`. -/
theorem polarDeriv_zygmund_lacunary_norm_ratio_le {P : ℂ[X]} {n μ : ℕ}
    (hPlac : IsLowerLacunary n μ P) {K : ℝ} (hK : 1 ≤ K)
    (hzero : ∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) {α β : ℂ} (hα : K ^ μ ≤ ‖α‖) (hβ : ‖β‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    circleLpAvg p
        (fun z ↦ z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) *
        (circleLpAvg p (fun z ↦ P.eval z) / circleLpAvg p (fun z ↦ 1 + z)) :=
  norm_ratio_of_circleLpIntegral_le
    (polarDeriv_zygmund_lacunary_integral_le hPlac hK hzero hα hβ hp)

/-- **Main lacunary polar-derivative Zygmund inequality (normalized norm-ratio form,
upper-lacunary)**: twin norm-ratio statement under `IsUpperLacunary n μ P`. -/
theorem polarDeriv_zygmund_upperLacunary_norm_ratio_le {P : ℂ[X]} {n μ : ℕ}
    (hPlac : IsUpperLacunary n μ P) {K : ℝ} (hK : 1 ≤ K)
    (hzero : ∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) {α β : ℂ} (hα : K ^ μ ≤ ‖α‖) (hβ : ‖β‖ ≤ 1)
    {p : ℝ} (hp : 1 ≤ p) :
    circleLpAvg p
        (fun z ↦ z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) *
        (circleLpAvg p (fun z ↦ P.eval z) / circleLpAvg p (fun z ↦ 1 + z)) :=
  norm_ratio_of_circleLpIntegral_le
    (polarDeriv_zygmund_upperLacunary_integral_le hPlac hK hzero hα hβ hp)

/-- **Irshad–Liman–Shah polar-derivative $L^p$ inequality**: specialization at `μ = 1` for
polynomials `P` of degree `n` with no zeros in `‖w‖ < K` (`1 ≤ K`), `K ≤ ‖α‖`, `‖β‖ ≤ 1`, and
`1 ≤ p`. -/
theorem irshad_liman_shah_polarDeriv_lp_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n)
    {K : ℝ} (hK : 1 ≤ K) (hzero : ∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0)
    {α β : ℂ} (hα : K ≤ ‖α‖) (hβ : ‖β‖ ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
            (polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (n : ℂ) * (((‖α‖ - K) / (K + 1) : ℝ) : ℂ) * β *
            P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K) / (K + 1)) * ‖β‖) * deBruijnConst p *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  have hPlac : IsLowerLacunary n 1 P :=
    (isLowerLacunary_one n P).mpr (coeff_eq_zero_of_degree_eq_nat hdeg)
  simpa only [pow_one] using
    polarDeriv_zygmund_lacunary_integral_le hPlac hK hzero
      (by simpa only [pow_one] using hα) hβ hp

/-- **Aziz–Rather disk-free polar-derivative $L^p$ inequality**: if `P : ℂ[X]` has degree `n` and
no zeros in `‖w‖ < 1`, then for `1 ≤ ‖α‖` and `1 ≤ p`,
`circleLpIntegral p (D_α P) ≤ n (‖α‖ + 1) C_p circleLpIntegral p P`. -/
theorem aziz_rather_polarDeriv_diskFree_lp_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n)
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {α : ℂ} (hα : 1 ≤ ‖α‖) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (‖α‖ + 1) * deBruijnConst p *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  have hirsh := irshad_liman_shah_polarDeriv_lp_le hdeg le_rfl hzero hα (β := 0) (by norm_num) hp
  have hnorm_lhs :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖(polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) =
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖Complex.exp ((θ : ℂ) * Complex.I) *
              (polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
            (n : ℂ) * (((‖α‖ - 1) / (1 + 1) : ℝ) : ℂ) * 0 *
              P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
    congr 2; ext θ
    rw [mul_zero, zero_mul, add_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_lhs]
  refine hirsh.trans_eq ?_
  simp only [norm_zero, mul_zero, add_zero]
  ring

/-- **De Bruijn's $L^p$ derivative inequality**: if `P : ℂ[X]` has degree `n` and no zeros in
`‖w‖ < 1`, then for `1 ≤ p`, `circleLpIntegral p P' ≤ n C_p circleLpIntegral p P`. -/
theorem de_bruijn_derivative_lp_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n)
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * deBruijnConst p *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  let αseq : ℕ → ℂ := fun m ↦ (((m : ℝ) + 1 : ℝ) : ℂ)
  have hα_pos : ∀ m : ℕ, 0 < (m : ℝ) + 1 := fun m ↦ by positivity
  have hα_ge : ∀ m : ℕ, 1 ≤ ‖αseq m‖ := fun m ↦ by
    dsimp [αseq]
    rw [Complex.norm_of_nonneg (hα_pos m).le]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbound : ∀ m : ℕ,
      circleLpIntegral p (fun z ↦ P.derivative.eval z) ≤
        ((m : ℝ) + 1)⁻¹ * ((n : ℝ) * ((m : ℝ) + 2) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z)) +
          ((m : ℝ) + 1)⁻¹ *
            circleLpIntegral p (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z) := by
    intro m
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hαm_ne : αseq m ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_pos m).ne'
    have hsplit : (fun z : ℂ ↦ P.derivative.eval z) =
        fun z ↦ (polarDeriv n (αseq m) P).eval z / αseq m +
          (-(αseq m)⁻¹ * ((n : ℂ) * P.eval z - z * P.derivative.eval z)) := by
      ext z
      rw [eval_polarDeriv]
      field_simp [hαm_ne]
      ring
    have htri := circleLpIntegral_add_le hp
      (fun z ↦ (polarDeriv n (αseq m) P).eval z / αseq m)
      (fun z ↦ -(αseq m)⁻¹ * ((n : ℂ) * P.eval z - z * P.derivative.eval z))
      (by fun_prop) (by fun_prop)
    rw [← hsplit] at htri
    have h1 : circleLpIntegral p (fun z ↦ (polarDeriv n (αseq m) P).eval z / αseq m) ≤
        ((m : ℝ) + 1)⁻¹ * ((n : ℝ) * ((m : ℝ) + 2) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z)) := by
      have hconst : (fun z : ℂ ↦ (polarDeriv n (αseq m) P).eval z / αseq m) =
          fun z ↦ (αseq m)⁻¹ * (polarDeriv n (αseq m) P).eval z := by
        ext z; rw [div_eq_inv_mul]
      rw [hconst, circleLpIntegral_const_mul hp_pos, norm_inv]
      have hnorm : ‖αseq m‖ = (m : ℝ) + 1 := Complex.norm_of_nonneg (hα_pos m).le
      rw [hnorm]
      have hdb := aziz_rather_polarDeriv_diskFree_lp_le hdeg hzero (hα_ge m) hp
      change circleLpIntegral p (fun z ↦ (polarDeriv n (αseq m) P).eval z) ≤ _ at hdb
      rw [hnorm] at hdb
      calc
        ((m : ℝ) + 1)⁻¹ * circleLpIntegral p (fun z ↦ (polarDeriv n (αseq m) P).eval z)
            ≤ ((m : ℝ) + 1)⁻¹ * ((n : ℝ) * ((m : ℝ) + 1 + 1) * deBruijnConst p *
                circleLpIntegral p (fun z ↦ P.eval z)) :=
              mul_le_mul_of_nonneg_left hdb (inv_nonneg.mpr (hα_pos m).le)
        _ = ((m : ℝ) + 1)⁻¹ * ((n : ℝ) * ((m : ℝ) + 2) * deBruijnConst p *
              circleLpIntegral p (fun z ↦ P.eval z)) := by ring_nf
    have h2 : circleLpIntegral p
        (fun z ↦ -(αseq m)⁻¹ * ((n : ℂ) * P.eval z - z * P.derivative.eval z)) =
        ((m : ℝ) + 1)⁻¹ *
          circleLpIntegral p (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z) := by
      rw [circleLpIntegral_const_mul hp_pos, norm_neg, norm_inv,
        Complex.norm_of_nonneg (hα_pos m).le]
    linarith
  have hinv_tend : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrat_tend : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 2))
      Filter.atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 2)) =
        fun m : ℕ ↦ 1 + ((m : ℝ) + 1)⁻¹ := by
      ext m
      have hm0 : (m : ℝ) + 1 ≠ 0 := (hα_pos m).ne'
      field_simp [hm0]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add hinv_tend
  let C1 : ℝ := (n : ℝ) * deBruijnConst p * circleLpIntegral p (fun z ↦ P.eval z)
  let C2 : ℝ := circleLpIntegral p (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z)
  have hR_tend : Filter.Tendsto
      (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 2)) * C1 + ((m : ℝ) + 1)⁻¹ * C2)
      Filter.atTop (𝓝 C1) := by
    simpa using (hrat_tend.mul tendsto_const_nhds).add (hinv_tend.mul tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hR_tend
    (Filter.Eventually.of_forall fun m ↦ ?_)
  refine (hbound m).trans_eq ?_
  dsimp [C1, C2]
  ring

/-- **Aziz–Rather unrestricted polar-derivative Zygmund inequality**: for any polynomial
`P : ℂ[X]` of degree `n`, `α : ℂ`, and `1 ≤ p`,
`circleLpIntegral p (D_α P) ≤ n (‖α‖ + 1) circleLpIntegral p P`. -/
theorem aziz_rather_polarDeriv_lp_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n)
    (α : ℂ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(polarDeriv n α P).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) ≤
      (n : ℝ) * (‖α‖ + 1) *
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hle := coeff_eq_zero_of_degree_eq_nat hdeg
  have hsplit : (fun z : ℂ ↦ (polarDeriv n α P).eval z) =
      fun z ↦ ((n : ℂ) * P.eval z - z * P.derivative.eval z) + α * P.derivative.eval z := by
    ext z; rw [eval_polarDeriv]; ring
  have htri := circleLpIntegral_add_le hp
    (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z)
    (fun z ↦ α * P.derivative.eval z)
    (by fun_prop) (by fun_prop)
  rw [← hsplit] at htri
  have hcr_eq : circleLpIntegral p (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z) =
      circleLpIntegral p (fun z ↦ (P.conjReverse n).derivative.eval z) :=
    circleLpIntegral_congr_norm p fun z hz ↦
      (norm_eval_derivative_conjReverse_of_norm_eq_one hle hz).symm
  have hcr_le : circleLpIntegral p (fun z ↦ (P.conjReverse n).derivative.eval z) ≤
      (n : ℝ) * circleLpIntegral p (fun z ↦ P.eval z) := by
    have hzyg := zygmund_circleLpIntegral_derivative_le (n := n) (P := P.conjReverse n) hp
      (fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk)
    rwa [circleLpIntegral_conjReverse_eval hle p] at hzyg
  have hderiv_le : circleLpIntegral p (fun z ↦ α * P.derivative.eval z) ≤
      ‖α‖ * ((n : ℝ) * circleLpIntegral p (fun z ↦ P.eval z)) := by
    rw [circleLpIntegral_const_mul hp_pos]
    exact mul_le_mul_of_nonneg_left (zygmund_circleLpIntegral_derivative_le hp hle) (norm_nonneg α)
  change circleLpIntegral p (fun z ↦ (polarDeriv n α P).eval z) ≤
    (n : ℝ) * (‖α‖ + 1) * circleLpIntegral p (fun z ↦ P.eval z)
  calc
    circleLpIntegral p (fun z ↦ (polarDeriv n α P).eval z)
        ≤ circleLpIntegral p (fun z ↦ (n : ℂ) * P.eval z - z * P.derivative.eval z) +
            circleLpIntegral p (fun z ↦ α * P.derivative.eval z) := htri
    _ ≤ (n : ℝ) * circleLpIntegral p (fun z ↦ P.eval z) +
          ‖α‖ * ((n : ℝ) * circleLpIntegral p (fun z ↦ P.eval z)) := by
        rw [hcr_eq]; exact add_le_add hcr_le hderiv_le
    _ = (n : ℝ) * (‖α‖ + 1) * circleLpIntegral p (fun z ↦ P.eval z) := by ring

end MainAndSection1

/-! ### Counterexamples and Non-Degenerate Joint Witness -/

section CounterexamplesAndWitness

private lemma l2Norm_one_add_X : (1 + X : ℂ[X]).l2Norm = √2 := by
  have hsq : (1 + X : ℂ[X]).l2Norm ^ 2 = 2 := by
    have hnat : (1 + X : ℂ[X]).natDegree = 1 := by
      rw [add_comm, ← C_1, natDegree_X_add_C]
    rw [sq_l2Norm_eq_sum_range, hnat, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff_add, coeff_one, coeff_X]
    norm_num
  rw [← Real.sqrt_sq (1 + X : ℂ[X]).l2Norm_nonneg, hsq]

private lemma deBruijnConst_two : deBruijnConst 2 = (√2)⁻¹ := by
  rw [deBruijnConst_eq_inv_circleLpNorm, circleLpNorm_two, l2Norm_one_add_X]

/-- Counterexample refuting the literal sub-unit disk hypothesis `0 < K < 1` for the
polar-derivative Zygmund inequality at `n = 1`, `μ = 1`, `K = 1 / 2`, `P = X - C (1 / 2)`,
`α = -2`, `β = 0`, and `p = 2`. -/
theorem counterexample_theorem1_literal_K_lt_one :
    let P : ℂ[X] := X - C (1 / 2 : ℂ)
    let n : ℕ := 1
    let μ : ℕ := 1
    let K : ℝ := 1 / 2
    let α : ℂ := -2
    let β : ℂ := 0
    let p : ℝ := 2
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsLowerLacunary n μ P ∧ IsUpperLacunary n μ P ∧
      0 < K ∧ K < 1 ∧ (∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) ∧
      K ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ 1 ≤ p ∧
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z) <
        circleLpIntegral p
          (fun z ↦ z * (polarDeriv n α P).eval z +
            (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) := by
  intro P n μ K α β p
  have hP_deg : P.degree = (1 : ℕ) := by simp [P]
  have hcoeff_gt : ∀ k > 1, P.coeff k = 0 := coeff_eq_zero_of_degree_eq_nat hP_deg
  refine ⟨le_rfl, le_rfl, hP_deg, (isLowerLacunary_one 1 P).mpr hcoeff_gt,
    (isUpperLacunary_one 1 P).mpr hcoeff_gt, by norm_num [K], by norm_num [K], ?_,
    by norm_num [α, K], by norm_num [β], by norm_num [p], ?_⟩
  · intro w hw h0
    have hweq : w = (1 / 2 : ℂ) := by
      simp only [P, eval_sub, eval_X, eval_C] at h0
      exact sub_eq_zero.mp h0
    rw [hweq] at hw
    norm_num [K] at hw
  · have hD_eq : polarDeriv n α P = C (-5 / 2 : ℂ) := by
      dsimp [n, α]
      rw [polarDeriv_apply]
      have hPd : P.derivative = 1 := by simp [P]
      rw [hPd]
      ext k
      rcases k with _ | _ | k <;> simp [P]
      norm_num
    have hLHS_poly : (fun z : ℂ ↦ z * (polarDeriv n α P).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        fun z ↦ (X * C (-5 / 2 : ℂ)).eval z := by
      ext z
      rw [hD_eq]
      dsimp [n, β]
      simp only [eval_C, eval_mul, eval_X, mul_zero, zero_mul, add_zero]
    have hLHS_l2 : (X * C (-5 / 2 : ℂ) : ℂ[X]).l2Norm = 5 / 2 := by
      rw [mul_comm, l2Norm_C_mul, l2Norm_X, mul_one]
      norm_num
    have hP_l2 : P.l2Norm = √(5 / 4) := by
      have hsq : P.l2Norm ^ 2 = 5 / 4 := by
        have hnat : P.natDegree = 1 := natDegree_eq_of_degree_eq_some hP_deg
        rw [sq_l2Norm_eq_sum_range, hnat, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [P, coeff_sub, coeff_X, coeff_C]
        norm_num
      rw [← Real.sqrt_sq P.l2Norm_nonneg, hsq]
    have hLHS_val : circleLpIntegral p
        (fun z ↦ z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) * (5 / 2) := by
      rw [hLHS_poly]
      dsimp [p]
      rw [circleLpIntegral_eval_eq, circleLpNorm_two, hLHS_l2]
    have hP_val : circleLpIntegral p (fun z ↦ P.eval z) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) * √(5 / 4) := by
      dsimp [p]
      rw [circleLpIntegral_eval_eq, circleLpNorm_two, hP_l2]
    have hC2_val : deBruijnConst p = (√2)⁻¹ := deBruijnConst_two
    have hcoeff_val :
        (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) = 3 := by
      dsimp [n, μ, K, α, β]
      norm_num
    rw [hcoeff_val, hC2_val, hP_val, hLHS_val]
    have h2pi_pos : 0 < (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.two_pi_pos _
    have hnum_lt : 3 * (√2)⁻¹ * √(5 / 4) < 5 / 2 := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      rw [← sq_lt_sq₀ (by positivity) (by positivity)]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith

/-- Counterexample showing that for `μ ≥ 2` and `K > 1`, assuming only `K ≤ ‖α‖` instead of
`K ^ μ ≤ ‖α‖` allows `‖α‖ - K ^ μ < 0` and refutes the lacunary polar-derivative Zygmund
inequality at `n = 3`, `μ = 3`, `K = 2`, `P = X ^ 3 - C 8`, `α = 2`, `β = 1`, `p = 2`. -/
theorem counterexample_theorem1_alpha_lt_pow :
    let P : ℂ[X] := X ^ 3 - C 8
    let n : ℕ := 3
    let μ : ℕ := 3
    let K : ℝ := 2
    let α : ℂ := 2
    let β : ℂ := 1
    let p : ℝ := 2
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsLowerLacunary n μ P ∧ IsUpperLacunary n μ P ∧
      1 ≤ K ∧ (∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) ∧ K ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ 1 ≤ p ∧
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z) <
        circleLpIntegral p
          (fun z ↦ z * (polarDeriv n α P).eval z +
            (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) := by
  intro P n μ K α β p
  have hP_deg : P.degree = (3 : ℕ) := by
    dsimp [P]
    rw [degree_sub_eq_left_of_degree_lt]
    · simp
    · exact degree_C_le.trans_lt (by simp)
  have hcoeff_gt : ∀ k > 3, P.coeff k = 0 := coeff_eq_zero_of_degree_eq_nat hP_deg
  have hP_low : IsLowerLacunary 3 3 P := by
    refine ⟨hcoeff_gt, fun j hj1 hj3 ↦ ?_⟩
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl <;> simp [P, coeff_X_pow]
  have hP_up : IsUpperLacunary 3 3 P := by
    refine ⟨hcoeff_gt, fun j hj1 hj3 ↦ ?_⟩
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl <;> simp [P, coeff_X_pow]
  refine ⟨by omega, le_rfl, hP_deg, hP_low, hP_up, by norm_num [K], ?_, by norm_num [α, K],
    by norm_num [β], by norm_num [p], ?_⟩
  · intro w hw h0
    have hw3 : w ^ 3 = 8 := by
      simp only [P, eval_sub, eval_pow, eval_X, eval_C] at h0
      exact sub_eq_zero.mp h0
    have hnorm3 : ‖w‖ ^ 3 = 8 := by
      simpa only [← norm_pow, hw3] using (by norm_num : ‖(8 : ℂ)‖ = 8)
    have hlt3 : ‖w‖ ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ hw (norm_nonneg w) (by norm_num)
    linarith
  · have hD_eq : polarDeriv n α P = C 6 * X ^ 2 - C 24 := by
      dsimp [n, α]
      rw [polarDeriv_apply]
      have hPd : P.derivative = C 3 * X ^ 2 := by
        dsimp [P]; rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]; norm_num
      rw [hPd]
      dsimp [P]
      simp only [map_ofNat]
      ring
    have hgam_eq : (‖α‖ - K ^ μ) / (K ^ μ + 1) = -2 / 3 := by
      dsimp [α, K, μ]; norm_num
    have hLHS_poly : (fun z : ℂ ↦ z * (polarDeriv n α P).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        fun z ↦ (C (16 : ℂ) - C 24 * X + C 4 * X ^ 3 : ℂ[X]).eval z := by
      ext z
      rw [hD_eq, hgam_eq]
      dsimp [n, β, P]
      push_cast
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    have hLHS_l2 : (C (16 : ℂ) - C 24 * X + C 4 * X ^ 3 : ℂ[X]).l2Norm = √848 := by
      have hsq : (C (16 : ℂ) - C 24 * X + C 4 * X ^ 3 : ℂ[X]).l2Norm ^ 2 = 848 := by
        have hnat : (C (16 : ℂ) - C 24 * X + C 4 * X ^ 3 : ℂ[X]).natDegree ≤ 3 := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (natDegree_C_mul_le _ _).trans (by simp)
          · exact (natDegree_C_mul_le _ _).trans (by simp)
        rw [sq_l2Norm_eq_sum_of_support_subset (s := Finset.range 4) _ fun k hk ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hnat))]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_sub,
          coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      rw [← Real.sqrt_sq (C (16 : ℂ) - C 24 * X + C 4 * X ^ 3 : ℂ[X]).l2Norm_nonneg, hsq]
    have hP_l2 : P.l2Norm = √65 := by
      have hsq : P.l2Norm ^ 2 = 65 := by
        have hnat : P.natDegree = 3 := natDegree_eq_of_degree_eq_some hP_deg
        rw [sq_l2Norm_eq_sum_range, hnat]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, P, coeff_sub, coeff_X_pow, coeff_C]
        norm_num
      rw [← Real.sqrt_sq P.l2Norm_nonneg, hsq]
    have hLHS_val : circleLpIntegral p
        (fun z ↦ z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) * √848 := by
      rw [hLHS_poly]; dsimp [p]; rw [circleLpIntegral_eval_eq, circleLpNorm_two, hLHS_l2]
    have hP_val : circleLpIntegral p (fun z ↦ P.eval z) = (2 * Real.pi) ^ (1 / 2 : ℝ) * √65 := by
      dsimp [p]; rw [circleLpIntegral_eval_eq, circleLpNorm_two, hP_l2]
    have hC2_val : deBruijnConst p = (√2)⁻¹ := deBruijnConst_two
    have hcoeff_val : (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) = 5 := by
      dsimp [n, μ, K, α, β]; norm_num
    rw [hcoeff_val, hC2_val, hP_val, hLHS_val]
    have h2pi_pos : 0 < (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.two_pi_pos _
    have hnum_lt : 5 * (√2)⁻¹ * √65 < √848 := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      rw [← sq_lt_sq₀ (by positivity) (by positivity)]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith

/-- Counterexample refuting the printed numerator `‖α - K ^ μ‖` (instead of `‖α‖ - K ^ μ`) in the
norm-ratio inequality at `K = 1`, `n = 1`, `μ = 1`, `P = X - 1`, `α = -1`, `β = -1`, `p = 2`. -/
theorem counterexample_eq111_literal_sub_norm :
    let P : ℂ[X] := X - 1
    let n : ℕ := 1
    let μ : ℕ := 1
    let K : ℝ := 1
    let α : ℂ := -1
    let β : ℂ := -1
    let p : ℝ := 2
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsLowerLacunary n μ P ∧ IsUpperLacunary n μ P ∧
      1 ≤ K ∧ (∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) ∧ K ^ μ ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ 1 ≤ p ∧
      (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) *
          (circleLpAvg p (fun z ↦ P.eval z) / circleLpAvg p (fun z ↦ 1 + z)) <
        circleLpAvg p
          (fun z ↦ z * (polarDeriv n α P).eval z +
            (n : ℂ) * ((‖α - ((K ^ μ : ℝ) : ℂ)‖ / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) := by
  intro P n μ K α β p
  have hP_deg : P.degree = (1 : ℕ) := by dsimp [P]; rw [← C_1, degree_X_sub_C, Nat.cast_one]
  have hcoeff_gt : ∀ k > 1, P.coeff k = 0 := coeff_eq_zero_of_degree_eq_nat hP_deg
  refine ⟨le_rfl, le_rfl, hP_deg, (isLowerLacunary_one 1 P).mpr hcoeff_gt,
    (isUpperLacunary_one 1 P).mpr hcoeff_gt, le_rfl, ?_, by norm_num [α, K, μ],
    by norm_num [β], by norm_num [p], ?_⟩
  · intro w hw h0
    have hweq : w = 1 := by
      simp only [P, eval_sub, eval_X, eval_one] at h0
      exact sub_eq_zero.mp h0
    rw [hweq, norm_one] at hw
    exact lt_irrefl 1 hw
  · have hD_eq : polarDeriv n α P = C (-2 : ℂ) := by
      dsimp [n, α]
      rw [polarDeriv_apply]
      have hPd : P.derivative = 1 := by simp [P]
      rw [hPd]
      ext k
      rcases k with _ | _ | k <;> simp [P, coeff_one]
      norm_num
    have hnum_eq : ‖α - ((K ^ μ : ℝ) : ℂ)‖ / (K ^ μ + 1) = 1 := by
      dsimp [α, K, μ]; norm_num
    have hLHS_poly : (fun z : ℂ ↦ z * (polarDeriv n α P).eval z +
        (n : ℂ) * ((‖α - ((K ^ μ : ℝ) : ℂ)‖ / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        fun z ↦ (1 - C (3 : ℂ) * X).eval z := by
      ext z
      rw [hD_eq, hnum_eq]
      dsimp [n, β, P]
      simp only [eval_C, eval_sub, eval_X, eval_one, eval_mul]
      ring
    have hLHS_l2 : (1 - C (3 : ℂ) * X : ℂ[X]).l2Norm = √10 := by
      have hsq : (1 - C (3 : ℂ) * X : ℂ[X]).l2Norm ^ 2 = 10 := by
        have hnat : (1 - C (3 : ℂ) * X : ℂ[X]).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (natDegree_C_mul_le _ _).trans (by simp)
        rw [sq_l2Norm_eq_sum_of_support_subset _ fun k hk ↦ ?_]
        · rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
          norm_num
        · exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hnat))
      rw [← Real.sqrt_sq (1 - C (3 : ℂ) * X : ℂ[X]).l2Norm_nonneg, hsq]
    have hP_l2 : P.l2Norm = √2 := by
      have hsq : P.l2Norm ^ 2 = 2 := by
        have hnat : P.natDegree = 1 := natDegree_eq_of_degree_eq_some hP_deg
        rw [sq_l2Norm_eq_sum_range, hnat, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [P, coeff_sub, coeff_X, coeff_one]
        norm_num
      rw [← Real.sqrt_sq P.l2Norm_nonneg, hsq]
    have hLHS_avg : circleLpAvg p
        (fun z ↦ z * (polarDeriv n α P).eval z +
          (n : ℂ) * ((‖α - ((K ^ μ : ℝ) : ℂ)‖ / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) =
        √10 := by
      rw [hLHS_poly]
      dsimp [p]
      rw [circleLpAvg_eval_eq_circleLpNorm, circleLpNorm_two, hLHS_l2]
    have hP_avg : circleLpAvg p (fun z ↦ P.eval z) = √2 := by
      dsimp [p]; rw [circleLpAvg_eval_eq_circleLpNorm, circleLpNorm_two, hP_l2]
    have h1_avg : circleLpAvg p (fun z : ℂ ↦ 1 + z) = √2 := by
      have heq : (fun z : ℂ ↦ 1 + z) = fun z ↦ (1 + X : ℂ[X]).eval z := by simp
      dsimp [p]
      rw [heq, circleLpAvg_eval_eq_circleLpNorm, circleLpNorm_two, l2Norm_one_add_X]
    have hcoeff_val : (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) = 2 := by
      dsimp [n, μ, K, α, β]; norm_num
    rw [hcoeff_val, hP_avg, h1_avg, hLHS_avg, div_self (by positivity), mul_one]
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 10), Real.sq_sqrt (by norm_num)]
    norm_num

/-- Non-degenerate intended-domain joint witness for the main lacunary polar-derivative Zygmund
inequality (both integral and norm-ratio forms) on the non-monomial cubic lower-lacunary
polynomial `P(z) = -32 + 6 z^2 + z^3 = (z - 2) (z + 4)^2` with `n = 3`, `μ = 2`, `K = 2`,
`α = 5 + 12 i`, `β = (3 + 4 i) / 5`, and `p = 2`, showing strict positivity of the upper
bound. -/
theorem witness_polarDeriv_zygmund_lacunary :
    let P : ℂ[X] := -C 32 + C 6 * X ^ 2 + X ^ 3
    let n : ℕ := 3
    let μ : ℕ := 2
    let K : ℝ := 2
    let α : ℂ := 5 + 12 * Complex.I
    let β : ℂ := (3 + 4 * Complex.I) / 5
    let p : ℝ := 2
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsLowerLacunary n μ P ∧ P.coeff 2 ≠ 0 ∧
      1 ≤ K ∧ (∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) ∧ K ^ μ ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ 1 ≤ p ∧
      0 < (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
        circleLpIntegral p (fun z ↦ P.eval z) ∧
      circleLpIntegral p
          (fun z ↦ z * (polarDeriv n α P).eval z +
            (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) ≤
        (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) * deBruijnConst p *
          circleLpIntegral p (fun z ↦ P.eval z) ∧
      circleLpAvg p
          (fun z ↦ z * (polarDeriv n α P).eval z +
            (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z) ≤
        (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖) *
          (circleLpAvg p (fun z ↦ P.eval z) / circleLpAvg p (fun z ↦ 1 + z)) := by
  intro P n μ K α β p
  have hP_fac : P = (X - C 2) * (X + C 4) ^ 2 := by dsimp [P]; simp only [map_ofNat]; ring
  have hP_monic : P.Monic := hP_fac ▸ (monic_X_sub_C 2).mul ((monic_X_add_C 4).pow 2)
  have hP_deg : P.degree = (3 : ℕ) := by
    rw [hP_fac, show (X - C 2 : ℂ[X]) = X - C (2 : ℂ) from rfl,
      show (X + C 4 : ℂ[X]) = X + C (4 : ℂ) from rfl,
      degree_mul, degree_pow, degree_X_sub_C, degree_X_add_C]; norm_num
  have hP_lac : IsLowerLacunary 3 2 P := ⟨coeff_eq_zero_of_degree_eq_nat hP_deg, fun j hj1 hj2 ↦ by
    obtain rfl : j = 1 := by omega
    simp [P]⟩
  have hP_nzero : ∀ w : ℂ, ‖w‖ < 2 → P.eval w ≠ 0 := fun w hw h0 ↦ by
    rcases (by simpa [hP_fac] using h0 : w - 2 = 0 ∨ w + 4 = 0) with h2 | h4
    · rw [sub_eq_zero.mp h2] at hw; norm_num at hw
    · rw [eq_neg_of_add_eq_zero_left h4, norm_neg] at hw; norm_num at hw
  have hα_norm : ‖α‖ = 13 := by
    have hsq : Complex.normSq α = 13 ^ 2 := by simp [α, Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hsq, Real.sqrt_sq (by norm_num)]
  have hβ_norm : ‖β‖ = 1 := by
    have hsq : Complex.normSq ((3 : ℂ) + 4 * Complex.I) = 5 ^ 2 := by
      simp [Complex.normSq_apply]; norm_num
    rw [norm_div, Complex.norm_def, hsq, Real.sqrt_sq (by norm_num)]; norm_num
  have hα_ge : K ^ μ ≤ ‖α‖ := by rw [hα_norm]; norm_num [K, μ]
  have hβ_le : ‖β‖ ≤ 1 := hβ_norm.le
  have hP_int_pos : 0 < circleLpIntegral p (fun z ↦ P.eval z) := by
    dsimp [p]; rw [circleLpIntegral_eval_eq, circleLpNorm_two]
    exact mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _) (l2Norm_pos_iff.mpr hP_monic.ne_zero)
  refine ⟨by omega, by omega, hP_deg, hP_lac, by simp [P], by norm_num [K], hP_nzero, hα_ge,
    hβ_le, by norm_num [p], ?_,
    polarDeriv_zygmund_lacunary_integral_le hP_lac (by norm_num [K]) hP_nzero hα_ge hβ_le
      (by norm_num [p]),
    polarDeriv_zygmund_lacunary_norm_ratio_le hP_lac (by norm_num [K]) hP_nzero hα_ge hβ_le
      (by norm_num [p])⟩
  exact mul_pos (mul_pos (by rw [hα_norm, hβ_norm]; norm_num [n, K, μ])
    (deBruijnConst_pos two_pos)) hP_int_pos

/-- Non-degenerate intended-domain joint witness for the upper-lacunary polar-derivative Zygmund
inequality on `P(z) = (z - 2)^2 (z + 4) = z^3 - 12 z + 16` with `n = 3`, `μ = 2`, `K = 2`,
`α = 5 + 12 i`, `β = (3 + 4 i) / 5`, and `p = 2`. -/
theorem witness_polarDeriv_zygmund_upperLacunary :
    let P : ℂ[X] := (X - C 2) ^ 2 * (X + C 4)
    let n : ℕ := 3; let μ : ℕ := 2; let K : ℝ := 2; let p : ℝ := 2
    let α : ℂ := 5 + 12 * Complex.I; let β : ℂ := (3 + 4 * Complex.I) / 5
    let F : ℂ → ℂ := fun z ↦ z * (polarDeriv n α P).eval z +
      (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z
    let M : ℝ := (n : ℝ) * (1 + ‖α‖ + 2 * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖β‖)
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsUpperLacunary n μ P ∧ P.coeff 1 ≠ 0 ∧
      1 ≤ K ∧ (∀ w : ℂ, ‖w‖ < K → P.eval w ≠ 0) ∧ K ^ μ ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ 1 ≤ p ∧
      0 < M * deBruijnConst p * circleLpIntegral p (fun z ↦ P.eval z) ∧
      circleLpIntegral p F ≤ M * deBruijnConst p * circleLpIntegral p (fun z ↦ P.eval z) ∧
      circleLpAvg p F ≤ M * (circleLpAvg p (fun z ↦ P.eval z) / circleLpAvg p (fun z ↦ 1 + z)) := by
  intro P n μ K p α β F M
  have hP_exp : P = X ^ 3 - C 12 * X + C 16 := by dsimp [P]; simp only [map_ofNat]; ring
  have hP_deg : P.degree = (3 : ℕ) := by
    rw [show P = (X - C (2 : ℂ)) ^ 2 * (X + C (4 : ℂ)) from rfl, degree_mul, degree_pow,
      degree_X_sub_C, degree_X_add_C]; norm_num
  have hP_lac : IsUpperLacunary 3 2 P := ⟨coeff_eq_zero_of_degree_eq_nat hP_deg, fun j hj1 hj2 ↦ by
    obtain rfl : j = 1 := by omega
    rw [hP_exp]; simp⟩
  have hP_nz : ∀ w : ℂ, ‖w‖ < 2 → P.eval w ≠ 0 := fun w hw h0 ↦ by
    rcases (by simpa [P] using h0 : w - 2 = 0 ∨ w + 4 = 0) with h2 | h4
    · rw [sub_eq_zero.mp h2] at hw; norm_num at hw
    · rw [eq_neg_of_add_eq_zero_left h4, norm_neg] at hw; norm_num at hw
  have hα : ‖α‖ = 13 := by
    have hsq : Complex.normSq α = 13 ^ 2 := by simp [α, Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hsq, Real.sqrt_sq (by norm_num)]
  have hβ : ‖β‖ = 1 := by
    have hsq : Complex.normSq ((3 : ℂ) + 4 * Complex.I) = 5 ^ 2 := by
      simp [Complex.normSq_apply]; norm_num
    rw [norm_div, Complex.norm_def, hsq, Real.sqrt_sq (by norm_num)]; norm_num
  have hα_ge : K ^ μ ≤ ‖α‖ := by rw [hα]; norm_num [K, μ]
  have hP_pos : 0 < circleLpIntegral p (fun z ↦ P.eval z) := by
    dsimp [p]; rw [circleLpIntegral_eval_eq, circleLpNorm_two]
    exact mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)
      (l2Norm_pos_iff.mpr (((monic_X_sub_C 2).pow 2).mul (monic_X_add_C 4)).ne_zero)
  refine ⟨by omega, by omega, hP_deg, hP_lac, by rw [hP_exp]; simp, by norm_num [K], hP_nz,
    hα_ge, hβ.le, by norm_num [p], ?_,
    polarDeriv_zygmund_upperLacunary_integral_le hP_lac (by norm_num [K]) hP_nz hα_ge hβ.le
      (by norm_num [p]),
    polarDeriv_zygmund_upperLacunary_norm_ratio_le hP_lac (by norm_num [K]) hP_nz hα_ge hβ.le
      (by norm_num [p])⟩
  exact mul_pos (mul_pos (by dsimp [M]; rw [hα, hβ]; norm_num [n, K, μ])
    (deBruijnConst_pos two_pos)) hP_pos

end CounterexamplesAndWitness

end Papers.arxiv_1502_05904

end
