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
public import PaperLib.Analysis.Polynomial.PolarDerivative
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Lacunary Polynomials, Polar Derivatives, and Pointwise Bounds

This module formalizes the lacunary polynomial predicates and the pointwise polar-derivative
bounds from M. S. Pukhta, *Zygmund's type inequality to the polar derivative of a polynomial*
(`arXiv:1502.05904`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1502.05904».IsUpperLacunary`, `Papers.«arxiv-1502.05904».IsLowerLacunary`:
  lacunary vanishing predicates for high-degree and low-degree blocks of coefficients, with `_def`,
  `_iff`, linear-combination closure, and conjugate-reciprocal duality.
- `Papers.«arxiv-1502.05904».bernstein_circleSupNorm_derivative_le`,
  `Papers.«arxiv-1502.05904».bernstein_circleSupNorm_derivative_eq_iff_roots_zero`:
  Bernstein's unit-circle derivative inequality and characterization of equality via roots at `0`.
- `Papers.«arxiv-1502.05904».tendsto_polarDeriv_div_atTop`,
  `Papers.«arxiv-1502.05904».aziz_shah_norm_polarDeriv_le`:
  the polar-derivative asymptotic limit and the Aziz–Shah unit-circle bound.
- `Papers.«arxiv-1502.05904».norm_eval_derivative_conjReverse_le_pow_mul`,
  `Papers.«arxiv-1502.05904».norm_eval_polarDeriv_ge_of_upperLacunary`:
  the lacunary derivative comparison and the Singh–Shah–Liman polar-derivative lower bound.
- `Papers.«arxiv-1502.05904».norm_add_polarDeriv_le_of_upperLacunary`:
  the Rouché-type lacunary polar-derivative comparison on the unit circle.
- `Papers.«arxiv-1502.05904».counterexample_lemma1_literal_denom`,
  `Papers.«arxiv-1502.05904».counterexample_lemma2_off_unit_circle`,
  `Papers.«arxiv-1502.05904».counterexample_lemma2_non_lacunary`:
  explicit witnesses demonstrating the necessity of the repaired denominator `K ^ μ + 1`, the
  unit-circle hypothesis `‖z‖ = 1`, and the lacunarity hypothesis.

## Source correspondence

- Section 1, Eq. (1.1): `bernstein_circleSupNorm_derivative_le`,
  `bernstein_circleSupNorm_derivative_eq_iff_roots_zero`.
- Section 1, Eq. (1.3): `tendsto_polarDeriv_div_atTop`.
- Section 1, Eq. (1.4): `aziz_shah_norm_polarDeriv_le`.
- Section 2, Lemma 1 (with denominator `K ^ μ + 1` matching Eq. (2.1)):
  `norm_eval_polarDeriv_ge_of_upperLacunary`.
- Section 2, Lemma 2 (with `‖z‖ = 1` and upper-lacunary hypotheses on `P` and `Q`):
  `norm_add_polarDeriv_le_of_upperLacunary`.
  See `README.md#formalization-notes` for details on the counterexamples formalized in
  `counterexample_lemma1_literal_denom`, `counterexample_lemma2_off_unit_circle`, and
  `counterexample_lemma2_non_lacunary`.
-/

public section

namespace Papers.arxiv_1502_05904

open Polynomial
open scoped ComplexConjugate Topology

/-! ### Lacunary Polynomial Predicates -/

/-- Upper-lacunary predicate of order `(n, μ)`: all coefficients of `P` of degree strictly above
`n` vanish, and `P.coeff (n - j) = 0` for every `1 ≤ j < μ`. When `P.degree = n`, this means
$P(z) = a_n z^n + \sum_{j=\mu}^n a_{n-j} z^{n-j}$. -/
@[expose] def IsUpperLacunary (n μ : ℕ) (P : ℂ[X]) : Prop :=
  (∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff (n - j) = 0

/-- Unfolding equation for `IsUpperLacunary`. -/
theorem isUpperLacunary_def (n μ : ℕ) (P : ℂ[X]) :
    IsUpperLacunary n μ P =
      ((∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff (n - j) = 0) :=
  rfl

/-- Logical equivalence characterization of `IsUpperLacunary`. -/
@[simp, grind =]
theorem isUpperLacunary_iff (n μ : ℕ) (P : ℂ[X]) :
    IsUpperLacunary n μ P ↔
      (∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff (n - j) = 0 :=
  Iff.rfl

/-- Lower-lacunary predicate of order `(n, μ)`: all coefficients of `P` of degree strictly above
`n` vanish, and `P.coeff j = 0` for every `1 ≤ j < μ`. This is the conjugate-reciprocal dual of
`IsUpperLacunary`. -/
@[expose] def IsLowerLacunary (n μ : ℕ) (P : ℂ[X]) : Prop :=
  (∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff j = 0

/-- Unfolding equation for `IsLowerLacunary`. -/
theorem isLowerLacunary_def (n μ : ℕ) (P : ℂ[X]) :
    IsLowerLacunary n μ P =
      ((∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff j = 0) :=
  rfl

/-- Logical equivalence characterization of `IsLowerLacunary`. -/
@[simp, grind =]
theorem isLowerLacunary_iff (n μ : ℕ) (P : ℂ[X]) :
    IsLowerLacunary n μ P ↔
      (∀ k > n, P.coeff k = 0) ∧ ∀ j : ℕ, 1 ≤ j → j < μ → P.coeff j = 0 :=
  Iff.rfl

/-- The zero polynomial is upper-lacunary of any order `(n, μ)`. -/
theorem IsUpperLacunary.zero (n μ : ℕ) : IsUpperLacunary n μ (0 : ℂ[X]) := by
  simp

/-- Sums of upper-lacunary polynomials of the same order `(n, μ)` are upper-lacunary. -/
theorem IsUpperLacunary.add {n μ : ℕ} {P Q : ℂ[X]} (hP : IsUpperLacunary n μ P)
    (hQ : IsUpperLacunary n μ Q) : IsUpperLacunary n μ (P + Q) := by
  refine ⟨fun k hk ↦ ?_, fun j hj1 hjμ ↦ ?_⟩
  · simp [hP.1 k hk, hQ.1 k hk]
  · simp [hP.2 j hj1 hjμ, hQ.2 j hj1 hjμ]

/-- Negation preserves `IsUpperLacunary n μ`. -/
theorem IsUpperLacunary.neg {n μ : ℕ} {P : ℂ[X]} (hP : IsUpperLacunary n μ P) :
    IsUpperLacunary n μ (-P) := by
  refine ⟨fun k hk ↦ ?_, fun j hj1 hjμ ↦ ?_⟩
  · simp [hP.1 k hk]
  · simp [hP.2 j hj1 hjμ]

/-- Differences of upper-lacunary polynomials of the same order `(n, μ)` are upper-lacunary. -/
theorem IsUpperLacunary.sub {n μ : ℕ} {P Q : ℂ[X]} (hP : IsUpperLacunary n μ P)
    (hQ : IsUpperLacunary n μ Q) : IsUpperLacunary n μ (P - Q) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

/-- Scalar multiples of upper-lacunary polynomials remain upper-lacunary. -/
theorem IsUpperLacunary.smul {n μ : ℕ} (c : ℂ) {P : ℂ[X]} (hP : IsUpperLacunary n μ P) :
    IsUpperLacunary n μ (c • P) := by
  refine ⟨fun k hk ↦ ?_, fun j hj1 hjμ ↦ ?_⟩
  · simp [hP.1 k hk]
  · simp [hP.2 j hj1 hjμ]

/-- Constant-polynomial multiples of upper-lacunary polynomials remain upper-lacunary. -/
theorem IsUpperLacunary.C_mul {n μ : ℕ} (c : ℂ) {P : ℂ[X]} (hP : IsUpperLacunary n μ P) :
    IsUpperLacunary n μ (C c * P) := by
  simpa only [← smul_eq_C_mul] using hP.smul c

/-- The zero polynomial is lower-lacunary of any order `(n, μ)`. -/
theorem IsLowerLacunary.zero (n μ : ℕ) : IsLowerLacunary n μ (0 : ℂ[X]) := by
  simp

/-- Differences of lower-lacunary polynomials of the same order `(n, μ)` are lower-lacunary. -/
theorem IsLowerLacunary.sub {n μ : ℕ} {P Q : ℂ[X]} (hP : IsLowerLacunary n μ P)
    (hQ : IsLowerLacunary n μ Q) : IsLowerLacunary n μ (P - Q) := by
  refine ⟨fun k hk ↦ ?_, fun j hj1 hjμ ↦ ?_⟩
  · simp [hP.1 k hk, hQ.1 k hk]
  · simp [hP.2 j hj1 hjμ, hQ.2 j hj1 hjμ]

/-- Scalar multiples of lower-lacunary polynomials remain lower-lacunary. -/
theorem IsLowerLacunary.smul {n μ : ℕ} (c : ℂ) {P : ℂ[X]} (hP : IsLowerLacunary n μ P) :
    IsLowerLacunary n μ (c • P) := by
  refine ⟨fun k hk ↦ ?_, fun j hj1 hjμ ↦ ?_⟩
  · simp [hP.1 k hk]
  · simp [hP.2 j hj1 hjμ]

/-- At `μ = 1`, `IsUpperLacunary n 1 P` reduces to vanishing of coefficients above `n`. -/
theorem isUpperLacunary_one (n : ℕ) (P : ℂ[X]) :
    IsUpperLacunary n 1 P ↔ ∀ k > n, P.coeff k = 0 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj1 hjμ ↦ by omega⟩⟩

/-- At `μ = 1`, `IsLowerLacunary n 1 P` reduces to vanishing of coefficients above `n`. -/
theorem isLowerLacunary_one (n : ℕ) (P : ℂ[X]) :
    IsLowerLacunary n 1 P ↔ ∀ k > n, P.coeff k = 0 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj1 hjμ ↦ by omega⟩⟩

/-- Conjugate-reciprocal reflection sends lower-lacunary polynomials to upper-lacunary polynomials
when all coefficients of `P` above `n` vanish and `μ ≤ n + 1`. -/
theorem isUpperLacunary_conjReverse_iff {n μ : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (hμ : μ ≤ n + 1) :
    IsUpperLacunary n μ (P.conjReverse n) ↔ IsLowerLacunary n μ P := by
  refine ⟨fun ⟨_, hgap⟩ ↦ ⟨hdeg, fun j hj1 hjμ ↦ ?_⟩,
    fun ⟨_, hgap⟩ ↦ ⟨fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk, fun j hj1 hjμ ↦ ?_⟩⟩
  · have hjn : j ≤ n := by omega
    have hnj : n - j ≤ n := Nat.sub_le n j
    have heq := hgap j hj1 hjμ
    rw [coeff_conjReverse, ite_eq_left hnj, show n - (n - j) = j by omega, map_eq_zero] at heq
    exact heq
  · have hjn : j ≤ n := by omega
    have hnj : n - j ≤ n := Nat.sub_le n j
    rw [coeff_conjReverse, ite_eq_left hnj, show n - (n - j) = j by omega, map_eq_zero]
    exact hgap j hj1 hjμ

/-- Conjugate-reciprocal reflection sends upper-lacunary polynomials to lower-lacunary polynomials
when all coefficients of `P` above `n` vanish and `μ ≤ n + 1`. -/
theorem isLowerLacunary_conjReverse_iff {n μ : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) (hμ : μ ≤ n + 1) :
    IsLowerLacunary n μ (P.conjReverse n) ↔ IsUpperLacunary n μ P := by
  have hcr : ∀ k > n, (P.conjReverse n).coeff k = 0 :=
    fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk
  rw [← isUpperLacunary_conjReverse_iff hcr hμ, conjReverse_conjReverse hdeg]

/-! ### Section 1: Background Polar-Derivative and Bernstein Inequalities -/

private lemma coeff_eq_zero_of_degree_le_nat {P : ℂ[X]} {n : ℕ} (hdeg : P.degree ≤ n) :
    ∀ k > n, P.coeff k = 0 := fun _ hk ↦
  coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr hk))

/-- **Bernstein's inequality on the unit circle**: if `P : ℂ[X]` has degree `n`, then
`‖P'‖_𝕋 ≤ n * ‖P‖_𝕋`. -/
theorem bernstein_circleSupNorm_derivative_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n) :
    P.derivative.circleSupNorm ≤ (n : ℝ) * P.circleSupNorm :=
  circleSupNorm_derivative_le (coeff_eq_zero_of_degree_le_nat hdeg.le)

/-- **Characterization of equality in Bernstein's inequality**: for a polynomial `P : ℂ[X]` of
degree `n`, `‖P'‖_𝕋 = n * ‖P‖_𝕋` holds if and only if all complex roots of `P` lie at `0`. -/
theorem bernstein_circleSupNorm_derivative_eq_iff_roots_zero {P : ℂ[X]} {n : ℕ}
    (hdeg : P.degree = n) :
    P.derivative.circleSupNorm = (n : ℝ) * P.circleSupNorm ↔ ∀ z : ℂ, P.eval z = 0 → z = 0 := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hP_eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hnat
    have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [hP_eq, hc, C_0])
    have hderiv0 : P.derivative = 0 := by rw [hP_eq, derivative_C]
    simp only [hderiv0, circleSupNorm_zero, Nat.cast_zero, zero_mul, true_iff]
    intro z hz
    rw [hP_eq, eval_C] at hz
    exact absurd hz hc0
  · rw [circleSupNorm_derivative_eq_iff hn (coeff_eq_zero_of_degree_le_nat hdeg.le)]
    refine ⟨fun hP z hz ↦ ?_, fun hroots ↦ ?_⟩
    · rw [hP, eval_monomial] at hz
      have hcn : P.coeff n ≠ 0 := by
        simpa [← hnat] using leadingCoeff_ne_zero.mpr hP0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hcn)
    · have hsp : P.Splits := IsAlgClosed.splits P
      have hroots_zero : ∀ r ∈ P.roots, r = 0 :=
        fun r hr ↦ hroots r ((mem_roots hP0).mp hr)
      have hprod : (P.roots.map fun r ↦ X - C r).prod = X ^ n := by
        have hmap : (P.roots.map fun r ↦ X - C r) = Multiset.replicate P.roots.card X := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq ↦ ?_⟩
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
          simp [hroots_zero r hr]
        rw [hmap, Multiset.prod_replicate, ← hsp.natDegree_eq_card_roots, hnat]
      have hP_fac : P = C P.leadingCoeff * X ^ n := by
        conv_lhs => rw [hsp.eq_prod_roots, hprod]
      simpa [hnat, leadingCoeff, C_mul_X_pow_eq_monomial] using hP_fac

/-- **Asymptotic derivative limit of the polar derivative**: for any `n : ℕ`, `P : ℂ[X]`, and
`z : ℂ`, `D_α P(z) / α → P'(z)` as `α → ∞` (`Bornology.cobounded ℂ`). -/
theorem tendsto_polarDeriv_div_atTop (n : ℕ) (P : ℂ[X]) (z : ℂ) :
    Filter.Tendsto (fun α : ℂ ↦ (polarDeriv n α P).eval z / α)
      (Bornology.cobounded ℂ) (𝓝 (P.derivative.eval z)) := by
  have hinv : Filter.Tendsto (fun α : ℂ ↦ α⁻¹) (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have hlim : Filter.Tendsto
      (fun α : ℂ ↦ P.derivative.eval z +
        ((n : ℂ) * P.eval z - z * P.derivative.eval z) * α⁻¹)
      (Bornology.cobounded ℂ) (𝓝 (P.derivative.eval z)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with α hα
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp hα.ne'
  rw [eval_polarDeriv]
  field_simp [hα0]
  ring

/-- **Aziz–Shah polar-derivative bound**: if `P : ℂ[X]` has degree `n`, `1 ≤ ‖α‖`, and `‖z‖ = 1`,
then `‖D_α P(z)‖ ≤ n * ‖α‖ * ‖P‖_𝕋`. -/
theorem aziz_shah_norm_polarDeriv_le {P : ℂ[X]} {n : ℕ} (hdeg : P.degree = n)
    {α : ℂ} (hα : 1 ≤ ‖α‖) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(polarDeriv n α P).eval z‖ ≤ (n : ℝ) * ‖α‖ * P.circleSupNorm := by
  have hle := coeff_eq_zero_of_degree_le_nat hdeg.le
  have hsplit : (polarDeriv n α P).eval z =
      ((n : ℂ) * P.eval z - z * P.derivative.eval z) + α * P.derivative.eval z := by
    rw [eval_polarDeriv]; ring
  have htri : ‖(polarDeriv n α P).eval z‖ ≤
      ‖(P.conjReverse n).derivative.eval z‖ + ‖α‖ * ‖P.derivative.eval z‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (by rw [norm_eval_derivative_conjReverse_of_norm_eq_one hle hz, norm_mul])
  have hsum := norm_eval_derivative_add_conjReverse_le hle hz
  have hα0 : 0 ≤ ‖α‖ := norm_nonneg α
  have h1 : ‖(P.conjReverse n).derivative.eval z‖ ≤
      ‖α‖ * ‖(P.conjReverse n).derivative.eval z‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hα
  calc
    ‖(polarDeriv n α P).eval z‖
        ≤ ‖α‖ * ‖(P.conjReverse n).derivative.eval z‖ + ‖α‖ * ‖P.derivative.eval z‖ := by
          linarith
    _ = ‖α‖ * (‖P.derivative.eval z‖ + ‖(P.conjReverse n).derivative.eval z‖) := by ring
    _ ≤ ‖α‖ * ((n : ℝ) * P.circleSupNorm) := mul_le_mul_of_nonneg_left hsum hα0
    _ = (n : ℝ) * ‖α‖ * P.circleSupNorm := by ring

/-! ### Section 2: Lacunary Derivative Comparison and Lemma 1 -/

private lemma isLowerLacunary_X_mul_derivative_eq {n μ : ℕ} {Q : ℂ[X]}
    (hQ : IsLowerLacunary n μ Q) :
    X * Q.derivative =
      X ^ μ * ∑ k ∈ Finset.Icc μ n, monomial (k - μ) ((k : ℂ) * Q.coeff k) := by
  ext m
  rcases m with _ | m'
  · rw [coeff_X_mul_zero, coeff_X_pow_mul']
    split_ifs with h0
    · rw [finsetSum_coeff, eq_comm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hne : 0 ≠ k - μ := by omega
        simp [Polynomial.coeff_monomial, hne]
    · rfl
  · rw [coeff_X_mul, coeff_X_pow_mul']
    split_ifs with hm
    · rw [finsetSum_coeff]
      by_cases hmn : m' + 1 ≤ n
      · have hmem : m' + 1 ∈ Finset.Icc μ n := Finset.mem_Icc.mpr ⟨hm, hmn⟩
        rw [Finset.sum_eq_single (m' + 1)]
        · simp [Polynomial.coeff_monomial, coeff_derivative]
          ring
        · intro k hkmem hkm
          rw [Finset.mem_Icc] at hkmem
          have hne : m' + 1 - μ ≠ k - μ := by omega
          simp [Polynomial.coeff_monomial, hne]
        · intro hm_nmem
          exact absurd hmem hm_nmem
      · have hm_gt : m' + 1 > n := by omega
        have hm_zero : Q.coeff (m' + 1) = 0 := hQ.1 (m' + 1) hm_gt
        have hLHS : Q.derivative.coeff m' = 0 := by
          simp [coeff_derivative, hm_zero]
        rw [hLHS, eq_comm]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hne : m' + 1 - μ ≠ k - μ := by omega
        simp [Polynomial.coeff_monomial, hne]
    · have hm1 : 1 ≤ m' + 1 := by omega
      have hmμ : m' + 1 < μ := by omega
      simp [coeff_derivative, hQ.2 (m' + 1) hm1 hmμ]

private lemma conjReverse_derivative_eq {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X]) :
    P.derivative.conjReverse (n - 1) =
      (n : ℂ) • P.conjReverse n - X * (P.conjReverse n).derivative := by
  ext m
  rw [coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_conjReverse]
  rcases m with _ | m'
  · rw [coeff_X_mul_zero, sub_zero, ite_eq_left (Nat.zero_le (n - 1)), Nat.sub_zero,
      coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero, coeff_derivative]
    have hsucc : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [hsucc, hcast, map_mul, map_natCast]
    ring
  · rw [coeff_X_mul]
    rcases Nat.lt_trichotomy (m' + 1) n with hm_lt | hm_eq | hm_gt
    · have hm1 : m' + 1 ≤ n - 1 := by omega
      have hmn : m' + 1 ≤ n := by omega
      rw [ite_eq_left hm1, coeff_conjReverse, ite_eq_left hmn, coeff_derivative,
        coeff_derivative, coeff_conjReverse, ite_eq_left hmn]
      have hidx1 : n - 1 - (m' + 1) + 1 = n - (m' + 1) := by omega
      have hcast : ((n - 1 - (m' + 1) : ℕ) : ℂ) + 1 = (n : ℂ) - ((m' : ℂ) + 1) := by
        have hle : m' + 1 ≤ n := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
        ring
      rw [hidx1, hcast, map_mul, map_sub, map_natCast, map_add, map_natCast, map_one]
      ring
    · rw [← hm_eq]
      have hm1 : ¬ m' + 1 ≤ m' + 1 - 1 := by omega
      rw [ite_eq_right hm1, coeff_conjReverse, ite_eq_left (le_refl _),
        coeff_derivative, coeff_conjReverse, ite_eq_left (le_refl _), Nat.sub_self]
      push_cast; ring
    · have hm1 : ¬ m' + 1 ≤ n - 1 := by omega
      have hm2 : ¬ m' + 1 ≤ n := by omega
      simp [hm1, hm2, coeff_conjReverse, coeff_derivative]

private lemma eval_conjReverse_ne_zero_of_lt {n : ℕ} {P : ℂ[X]} (hdeg : P.degree = n)
    {K : ℝ} (hroots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K) :
    ∀ w : ℂ, ‖w‖ < K⁻¹ → (P.conjReverse n).eval w ≠ 0 := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  have hcn : P.coeff n ≠ 0 := by simpa [← hnat] using leadingCoeff_ne_zero.mpr hP0
  have hle := coeff_eq_zero_of_degree_le_nat hdeg.le
  intro w hw h0
  by_cases hw0 : w = 0
  · subst hw0
    have hcoeff0 : (P.conjReverse n).eval 0 = star (P.coeff n) := by
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero]
      rfl
    rw [h0] at hcoeff0
    exact hcn (star_eq_zero.mp hcoeff0.symm)
  · rw [eval_conjReverse_eq_zero_iff hle hw0] at h0
    have hlt := hroots _ h0
    rw [norm_inv, Complex.norm_conj] at hlt
    exact (lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hw0) hw).not_ge hlt

private lemma eval_conjReverse_derivative_ne_zero_of_lt {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hdeg : P.degree = n) {K : ℝ} (hroots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K) :
    ∀ w : ℂ, ‖w‖ < K⁻¹ → (P.derivative.conjReverse (n - 1)).eval w ≠ 0 := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  have hcn : P.coeff n ≠ 0 := by simpa [← hnat] using leadingCoeff_ne_zero.mpr hP0
  have hderiv_le : ∀ k > n - 1, P.derivative.coeff k = 0 := fun k hk ↦ by
    rw [coeff_derivative]
    have hgt : k + 1 > n := by omega
    rw [coeff_eq_zero_of_degree_le_nat hdeg.le (k + 1) hgt, zero_mul]
  intro w hw h0
  by_cases hw0 : w = 0
  · subst hw0
    have hcoeff0 : (P.derivative.conjReverse (n - 1)).eval 0 =
        star (P.derivative.coeff (n - 1)) := by
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le (n - 1)),
        Nat.sub_zero]
      rfl
    have hsucc : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [coeff_derivative, hsucc, hcast] at hcoeff0
    rw [h0] at hcoeff0
    have hmul0 : P.coeff n * (n : ℂ) = 0 := star_eq_zero.mp hcoeff0.symm
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hcn ((mul_eq_zero.mp hmul0).resolve_right hn0)
  · rw [eval_conjReverse_eq_zero_iff hderiv_le hw0] at h0
    have hnorm_gt : K < ‖(star w)⁻¹‖ := by
      rw [norm_inv, norm_star]
      exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hw0) hw
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hP_eq : P = C (P.coeff 0) + C (P.coeff 1) * X := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · simp [coeff_eq_zero_of_degree_le_nat hdeg.le (k + 2) (by omega)]
      have hderiv_eq : P.derivative = C (P.coeff 1) := by
        conv_lhs => rw [hP_eq]
        rw [derivative_add, derivative_C, derivative_C_mul_X, zero_add]
      rw [hderiv_eq, eval_C] at h0
      exact hcn h0
    · have hP_pos : 0 < P.degree := by rw [hdeg]; exact_mod_cast (by omega : 0 < n)
      have hderiv_ne : P.derivative ≠ 0 :=
        derivative_ne_zero.mpr (by rw [hnat]; omega)
      have hmem_deriv : (star w)⁻¹ ∈ P.derivative.rootSet ℂ := by
        rw [mem_rootSet_of_ne hderiv_ne, coe_aeval_eq_eval]
        exact h0
      have hsub_roots : P.rootSet ℂ ⊆ Metric.closedBall 0 K := fun r hr ↦ by
        rw [mem_rootSet_of_ne hP0, coe_aeval_eq_eval] at hr
        simpa [Metric.mem_closedBall, dist_zero_right] using hroots r hr
      have hmem_ball : (star w)⁻¹ ∈ Metric.closedBall (0 : ℂ) K :=
        (convex_closedBall (0 : ℂ) K).convexHull_subset_iff.mpr hsub_roots
          (rootSet_derivative_subset_convexHull_rootSet hP_pos hmem_deriv)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
      exact hnorm_gt.not_ge hmem_ball

private lemma norm_mul_derivative_conjReverse_le_of_lt {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : P.degree = n) {K : ℝ} (hroots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K)
    {r : ℝ} (hr0 : 0 < r) (hrK : r < K⁻¹) {ζ : ℂ} (hζ : ‖ζ‖ = r) :
    ‖ζ * (P.conjReverse n).derivative.eval ζ‖ ≤ ‖(P.derivative.conjReverse (n - 1)).eval ζ‖ := by
  let Q : ℂ[X] := P.conjReverse n
  let Qr : ℂ[X] := Q.comp (C (r : ℂ) * X)
  have hQ_le : ∀ k > n, Q.coeff k = 0 := fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk
  have hQr_le : ∀ k > n, Qr.coeff k = 0 := fun k hk ↦ by
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hQ_nat : Q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hQ_le
    have hcx_nat : (C (r : ℂ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    calc
      Qr.natDegree ≤ Q.natDegree * (C (r : ℂ) * X).natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hQ_nat hcx_nat
      _ = n := mul_one n
      _ < k := hk
  have hQr_nzero : ∀ w : ℂ, ‖w‖ < 1 → Qr.eval w ≠ 0 := fun w hw ↦ by
    rw [eval_comp, eval_mul, eval_C, eval_X]
    refine eval_conjReverse_ne_zero_of_lt hdeg hroots ((r : ℂ) * w) ?_
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    nlinarith
  let w : ℂ := ((r⁻¹ : ℝ) : ℂ) * ζ
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr0.le), hζ, inv_mul_cancel₀ hr0.ne']
  have hmalik := mul_norm_eval_derivative_le_conjReverse hQr_le le_rfl hQr_nzero hw_norm
  rw [one_mul, norm_eval_derivative_conjReverse_of_norm_eq_one hQr_le hw_norm] at hmalik
  have hrw : (r : ℂ) * w = ζ := by
    dsimp [w]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne', Complex.ofReal_one, one_mul]
  have hQr_deriv : Qr.derivative.eval w = (r : ℂ) * Q.derivative.eval ζ := by
    rw [derivative_comp, derivative_C_mul_X, eval_mul, eval_comp, eval_mul, eval_C, eval_X, hrw]
  have hLHS : ‖Qr.derivative.eval w‖ = ‖ζ * Q.derivative.eval ζ‖ := by
    rw [hQr_deriv, norm_mul, norm_mul, hζ, Complex.norm_of_nonneg hr0.le]
  have hRHS_eq : (n : ℂ) * Qr.eval w - w * Qr.derivative.eval w =
      (P.derivative.conjReverse (n - 1)).eval ζ := by
    rw [eval_comp, eval_mul, eval_C, eval_X, hrw, hQr_deriv]
    have hw_r : w * (r : ℂ) = ζ := by rw [mul_comm, hrw]
    rw [conjReverse_derivative_eq hn P, eval_sub, eval_smul, smul_eq_mul, eval_mul, eval_X,
      ← mul_assoc, hw_r]
  rwa [hLHS, hRHS_eq] at hmalik

/-- **Lacunary derivative comparison on the unit circle**: if `P : ℂ[X]` has degree `n`,
`1 ≤ μ ≤ n`, `IsUpperLacunary n μ P`, `K ≤ 1`, and all roots of `P` satisfy `‖w‖ ≤ K`, then
`‖(P.conjReverse n).derivative.eval z‖ ≤ K ^ μ * ‖P.derivative.eval z‖` on `‖z‖ = 1`. -/
theorem norm_eval_derivative_conjReverse_le_pow_mul {P : ℂ[X]} {n μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hdeg : P.degree = n) (hPlac : IsUpperLacunary n μ P) {K : ℝ}
    (hK1 : K ≤ 1) (hroots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(P.conjReverse n).derivative.eval z‖ ≤ K ^ μ * ‖P.derivative.eval z‖ := by
  have hn : 1 ≤ n := hμ1.trans hμn
  have hP_pos : 0 < P.degree := by rw [hdeg]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_pos)
  have hK0 : 0 ≤ K := (norm_nonneg w₀).trans (hroots w₀ hw₀)
  have hle_P := coeff_eq_zero_of_degree_le_nat hdeg.le
  rcases eq_or_lt_of_le hK0 with rfl | hK_pos
  · have hP_eq : P = monomial n (P.coeff n) := by
      have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
      have hsp : P.Splits := IsAlgClosed.splits P
      have hroots_zero : ∀ r ∈ P.roots, r = 0 :=
        fun r hr ↦ norm_eq_zero.mp (le_antisymm (hroots r ((mem_roots hP0).mp hr)) (norm_nonneg _))
      have hprod : (P.roots.map fun r ↦ X - C r).prod = X ^ n := by
        have hmap : (P.roots.map fun r ↦ X - C r) = Multiset.replicate P.roots.card X := by
          refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq ↦ ?_⟩
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
          simp [hroots_zero r hr]
        rw [hmap, Multiset.prod_replicate, ← hsp.natDegree_eq_card_roots, hnat]
      have hP_fac : P = C P.leadingCoeff * X ^ n := by
        conv_lhs => rw [hsp.eq_prod_roots, hprod]
      simpa [hnat, leadingCoeff, C_mul_X_pow_eq_monomial] using hP_fac
    rw [hP_eq, conjReverse_monomial le_rfl, Nat.sub_self, monomial_zero_left, derivative_C,
      eval_zero, norm_zero, zero_pow (by omega), zero_mul]
  · rcases eq_or_lt_of_le hK1 with rfl | hK_lt
    · rw [one_pow, one_mul]
      have hle := mul_norm_eval_derivative_le_conjReverse
        (fun _ hk ↦ coeff_conjReverse_eq_zero_of_gt hk) le_rfl
        (by simpa using eval_conjReverse_ne_zero_of_lt hdeg hroots) hz
      rwa [one_mul, conjReverse_conjReverse hle_P] at hle
    · set Q : ℂ[X] := P.conjReverse n
      set H : ℂ[X] := P.derivative.conjReverse (n - 1)
      have hQ_lac : IsLowerLacunary n μ Q :=
        (isLowerLacunary_conjReverse_iff hle_P (by omega)).mpr hPlac
      set F : ℂ[X] := ∑ k ∈ Finset.Icc μ n, monomial (k - μ) ((k : ℂ) * Q.coeff k)
      have hX_mul : X * Q.derivative = X ^ μ * F := isLowerLacunary_X_mul_derivative_eq hQ_lac
      have hH_nzero : ∀ w : ℂ, ‖w‖ < K⁻¹ → H.eval w ≠ 0 :=
        eval_conjReverse_derivative_ne_zero_of_lt hn hdeg hroots
      have hH_deriv_norm : ‖H.eval z‖ = ‖P.derivative.eval z‖ := by
        have hderiv_le : ∀ k > n - 1, P.derivative.coeff k = 0 := fun k hk ↦ by
          rw [coeff_derivative, hle_P (k + 1) (by omega), zero_mul]
        exact norm_eval_conjReverse_of_norm_eq_one hderiv_le hz
      have hQ_deriv_norm : ‖Q.derivative.eval z‖ = ‖F.eval z‖ := by
        have hev := congrArg (fun p : ℂ[X] ↦ ‖p.eval z‖) hX_mul
        simpa [eval_mul, eval_X, eval_pow, norm_mul, norm_pow, hz] using hev
      have hbound_r : ∀ r : ℝ, 1 < r → r < K⁻¹ →
          r ^ μ * ‖Q.derivative.eval z‖ ≤ ‖P.derivative.eval z‖ := fun r hr1 hrK ↦ by
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hdiff : DiffContOnCl ℂ (fun ζ ↦ F.eval ζ / H.eval ζ) (Metric.ball 0 r) := by
          have hsub : closure (Metric.ball (0 : ℂ) r) ⊆ {ζ : ℂ | H.eval ζ ≠ 0} := by
            intro ζ hζ
            rw [closure_ball (0 : ℂ) hr0.ne', Metric.mem_closedBall, dist_zero_right] at hζ
            exact hH_nzero ζ (hζ.trans_lt hrK)
          have hd_on : DifferentiableOn ℂ (fun ζ ↦ F.eval ζ / H.eval ζ) {ζ | H.eval ζ ≠ 0} :=
            fun ζ hζ ↦ (F.differentiable.differentiableAt.div
              H.differentiable.differentiableAt hζ).differentiableWithinAt
          exact ⟨hd_on.mono (Metric.ball_subset_closedBall.trans
            (closure_ball (0 : ℂ) hr0.ne' ▸ hsub)), hd_on.continuousOn.mono hsub⟩
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
          (C := r⁻¹ ^ μ) (fun ζ hζ ↦ ?_) (z := z) ?_
        · have hHz : H.eval z ≠ 0 := hH_nzero z (by rw [hz]; exact hr1.trans hrK)
          have hP_pos : 0 < ‖P.derivative.eval z‖ := hH_deriv_norm ▸ norm_pos_iff.mpr hHz
          rw [norm_div, hH_deriv_norm, ← hQ_deriv_norm, div_le_iff₀ hP_pos] at hmax
          have hle := mul_le_mul_of_nonneg_left hmax (pow_nonneg hr0.le μ)
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, one_mul] at hle
        · rw [frontier_ball (0 : ℂ) hr0.ne', Metric.mem_sphere, dist_zero_right] at hζ
          have hHζ : H.eval ζ ≠ 0 := hH_nzero ζ (hζ.symm ▸ hrK)
          have hmul_le := norm_mul_derivative_conjReverse_le_of_lt hn hdeg hroots hr0 hrK hζ
          have hev_ζ : ‖ζ * Q.derivative.eval ζ‖ = r ^ μ * ‖F.eval ζ‖ := by
            have hev := congrArg (fun p : ℂ[X] ↦ ‖p.eval ζ‖) hX_mul
            simpa [eval_mul, eval_X, eval_pow, norm_mul, norm_pow, hζ] using hev
          rw [hev_ζ] at hmul_le
          rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hHζ)]
          have hpow_le := mul_le_mul_of_nonneg_left hmul_le (pow_nonneg (inv_nonneg.mpr hr0.le) μ)
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow, one_mul] at hpow_le
          exact hpow_le.trans_eq (by rw [mul_comm])
        · rw [closure_ball (0 : ℂ) hr0.ne', Metric.mem_closedBall, dist_zero_right, hz]
          exact hr1.le
      have hK_gt1 : 1 < K⁻¹ := (one_lt_inv₀ hK_pos).mpr hK_lt
      let seq : ℕ → ℝ := fun m ↦ K⁻¹ - (K⁻¹ - 1) / ((m : ℝ) + 2)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 K⁻¹) := by
        have hdiv : Filter.Tendsto (fun m : ℕ ↦ (K⁻¹ - 1) / ((m : ℝ) + 2))
            Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub hdiv
      have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ seq m ^ μ * ‖Q.derivative.eval z‖)
          Filter.atTop (𝓝 ((K⁻¹) ^ μ * ‖Q.derivative.eval z‖)) :=
        (hseq_tend.pow μ).mul tendsto_const_nhds
      have hle_lim : (K⁻¹) ^ μ * ‖Q.derivative.eval z‖ ≤ ‖P.derivative.eval z‖ := by
        refine le_of_tendsto hpow_tend (Filter.Eventually.of_forall fun m ↦ ?_)
        have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
        have hdiff_pos : 0 < K⁻¹ - 1 := sub_pos.mpr hK_gt1
        have hr1 : 1 < seq m := by
          dsimp [seq]
          have hlt : (K⁻¹ - 1) / ((m : ℝ) + 2) < K⁻¹ - 1 := by
            rw [div_lt_iff₀ hm_pos]
            nlinarith
          linarith
        have hrK : seq m < K⁻¹ := by
          dsimp [seq]
          have hpos : 0 < (K⁻¹ - 1) / ((m : ℝ) + 2) := div_pos hdiff_pos hm_pos
          linarith
        exact hbound_r (seq m) hr1 hrK
      have hK_mul := mul_le_mul_of_nonneg_left hle_lim (pow_nonneg hK_pos.le μ)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hK_pos.ne', one_pow, one_mul] at hK_mul
      exact hK_mul

/-- **Polar-derivative lower bound for upper-lacunary polynomials**: if `P : ℂ[X]` has degree `n`,
`1 ≤ μ ≤ n`, `IsUpperLacunary n μ P`, `K ≤ 1`, all complex roots of `P` satisfy `‖w‖ ≤ K`,
`K ≤ ‖α‖`, and `‖z‖ = 1`, then
`n * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖P.eval z‖ ≤ ‖D_α P(z)‖`. -/
theorem norm_eval_polarDeriv_ge_of_upperLacunary {P : ℂ[X]} {n μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hdeg : P.degree = n) (hPlac : IsUpperLacunary n μ P) {K : ℝ}
    (hK1 : K ≤ 1) (hroots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K) {α : ℂ} (hα : K ≤ ‖α‖)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (n : ℝ) * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖P.eval z‖ ≤
      ‖(polarDeriv n α P).eval z‖ := by
  have hP_pos : 0 < P.degree := by rw [hdeg]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_pos)
  have hK0 : 0 ≤ K := (norm_nonneg w₀).trans (hroots w₀ hw₀)
  have hle_P := coeff_eq_zero_of_degree_le_nat hdeg.le
  have hcr := norm_eval_derivative_conjReverse_le_pow_mul hμ1 hμn hdeg hPlac hK1 hroots hz
  rw [norm_eval_derivative_conjReverse_of_norm_eq_one hle_P hz] at hcr
  have hKμ_le : K ^ μ ≤ K := by
    rcases eq_or_lt_of_le hK0 with rfl | hK_pos
    · simp [show μ ≠ 0 by omega]
    · calc
        K ^ μ ≤ K ^ 1 := pow_le_pow_of_le_one hK0 hK1 hμ1
        _ = K := pow_one K
  have hα_sub : 0 ≤ ‖α‖ - K ^ μ := sub_nonneg.mpr (hKμ_le.trans hα)
  have hden_pos : 0 < K ^ μ + 1 := by positivity
  have hP_le : (n : ℝ) * ‖P.eval z‖ ≤ (K ^ μ + 1) * ‖P.derivative.eval z‖ := by
    have hsplit : (n : ℂ) * P.eval z =
        ((n : ℂ) * P.eval z - z * P.derivative.eval z) + z * P.derivative.eval z := by ring
    have hnorm := congrArg norm hsplit
    rw [norm_mul, Complex.norm_natCast] at hnorm
    have htri := (norm_add_le ((n : ℂ) * P.eval z - z * P.derivative.eval z)
      (z * P.derivative.eval z))
    rw [← hnorm, norm_mul, hz, one_mul] at htri
    linarith
  have hD_ge : (‖α‖ - K ^ μ) * ‖P.derivative.eval z‖ ≤ ‖(polarDeriv n α P).eval z‖ := by
    have hsplit : α * P.derivative.eval z =
        (polarDeriv n α P).eval z - ((n : ℂ) * P.eval z - z * P.derivative.eval z) := by
      rw [eval_polarDeriv]; ring
    have htri : ‖α * P.derivative.eval z‖ ≤
        ‖(polarDeriv n α P).eval z‖ + ‖(n : ℂ) * P.eval z - z * P.derivative.eval z‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    rw [norm_mul] at htri
    linarith
  calc
    (n : ℝ) * ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ‖P.eval z‖
        = ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ((n : ℝ) * ‖P.eval z‖) := by ring
    _ ≤ ((‖α‖ - K ^ μ) / (K ^ μ + 1)) * ((K ^ μ + 1) * ‖P.derivative.eval z‖) :=
        mul_le_mul_of_nonneg_left hP_le (div_nonneg hα_sub hden_pos.le)
    _ = (‖α‖ - K ^ μ) * ‖P.derivative.eval z‖ := by
        rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
    _ ≤ ‖(polarDeriv n α P).eval z‖ := hD_ge

/-! ### Section 2: Rouché Comparison and Lemma 2 -/

private lemma analyticOnNhd_poly (G : ℂ[X]) : AnalyticOnNhd ℂ (fun w ↦ G.eval w) Set.univ :=
  G.differentiable.differentiableOn.analyticOnNhd isOpen_univ

private lemma analyticOrderNatAt_poly_eq_rootMultiplicity {G : ℂ[X]} (hG : G ≠ 0) (z₀ : ℂ) :
    analyticOrderNatAt (fun w ↦ G.eval w) z₀ = G.rootMultiplicity z₀ := by
  obtain ⟨H, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG z₀
  have hH0 : H.eval z₀ ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  have hG_an : AnalyticAt ℂ (fun w ↦ G.eval w) z₀ := analyticOnNhd_poly G z₀ (Set.mem_univ z₀)
  have hH_an : AnalyticAt ℂ (fun w ↦ H.eval w) z₀ := analyticOnNhd_poly H z₀ (Set.mem_univ z₀)
  have hord_cast : analyticOrderAt (fun w ↦ G.eval w) z₀ = (G.rootMultiplicity z₀ : ℕ∞) := by
    rw [hG_an.analyticOrderAt_eq_natCast]
    refine ⟨fun w ↦ H.eval w, hH_an, hH0, Filter.Eventually.of_forall fun w ↦ ?_⟩
    conv_lhs => rw [hfac]
    simp [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]
  have hne_top : analyticOrderAt (fun w ↦ G.eval w) z₀ ≠ ⊤ := by
    rw [hord_cast]; exact WithTop.coe_ne_top
  rw [hG_an.analyticOrderNatAt_eq_iff hne_top]
  refine ⟨fun w ↦ H.eval w, hH_an, hH0, Filter.Eventually.of_forall fun w ↦ ?_⟩
  conv_lhs => rw [hfac]
  simp [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]

private lemma finsum_analyticOrderNatAt_ball_eq_natDegree_of_subset {Q : ℂ[X]} (hQ : Q ≠ 0)
    {K : ℝ} (hsub : ∀ w ∈ Q.roots, w ∈ Metric.ball (0 : ℂ) K) :
    (∑ᶠ w ∈ Metric.ball (0 : ℂ) K, analyticOrderNatAt (fun z ↦ Q.eval z) w) = Q.natDegree := by
  classical
  have hsupp : Metric.ball (0 : ℂ) K ∩
      Function.support (analyticOrderNatAt fun z ↦ Q.eval z) ⊆ Q.roots.toFinset := by
    intro z ⟨_, hzs⟩
    rw [Function.mem_support, analyticOrderNatAt_poly_eq_rootMultiplicity hQ z,
      ← Q.count_roots] at hzs
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hzs))
  rw [finsum_mem_eq_sum_of_subset _ hsupp fun z hz ↦ hsub z (Multiset.mem_toFinset.mp hz)]
  simp_rw [analyticOrderNatAt_poly_eq_rootMultiplicity hQ, ← Q.count_roots]
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]

private lemma subset_ball_of_finsum_analyticOrderNatAt_ball_ge {F : ℂ[X]} (hF : F ≠ 0)
    {n : ℕ} (hn : F.natDegree ≤ n) {K : ℝ}
    (hge : n ≤ ∑ᶠ w ∈ Metric.ball (0 : ℂ) K, analyticOrderNatAt (fun z ↦ F.eval z) w) :
    F.natDegree = n ∧ ∀ w : ℂ, F.eval w = 0 → ‖w‖ < K := by
  classical
  set S : Finset ℂ := F.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) K)
  have hsub : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) K := fun z hz ↦ by
    simp only [S, Finset.coe_filter, Multiset.mem_toFinset, Set.mem_ofPred_eq] at hz
    exact hz.2
  have hsupp : Metric.ball (0 : ℂ) K ∩
      Function.support (analyticOrderNatAt fun z ↦ F.eval z) ⊆ S := by
    intro z ⟨hzb, hzs⟩
    rw [Function.mem_support, analyticOrderNatAt_poly_eq_rootMultiplicity hF z,
      ← F.count_roots] at hzs
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (Nat.pos_of_ne_zero hzs)), hzb⟩
  rw [finsum_mem_eq_sum_of_subset _ hsupp hsub] at hge
  have hsum_eq : ∑ z ∈ S, analyticOrderNatAt (fun w ↦ F.eval w) z =
      ∑ z ∈ S, F.roots.count z := by
    simp_rw [analyticOrderNatAt_poly_eq_rootMultiplicity hF, ← F.count_roots]
  rw [hsum_eq] at hge
  have hsum_le : ∑ z ∈ S, F.roots.count z ≤ F.natDegree := by
    calc
      ∑ z ∈ S, F.roots.count z ≤ ∑ z ∈ F.roots.toFinset, F.roots.count z :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = F.natDegree := by
        rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  refine ⟨le_antisymm hn (hge.trans hsum_le), fun w hw ↦ ?_⟩
  by_contra! hw_ge
  have hw_mem : w ∈ F.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hF).mpr hw)
  have hw_pos : 1 ≤ F.roots.count w := Multiset.count_pos.mpr ((mem_roots hF).mpr hw)
  have hw_nmem : w ∉ S := by
    simp only [S, Finset.mem_filter, Metric.mem_ball, dist_zero_right]
    exact fun h ↦ h.2.not_ge hw_ge
  have hS_add : ∑ z ∈ S, F.roots.count z + F.roots.count w ≤
      ∑ z ∈ F.roots.toFinset, F.roots.count z := by
    rw [add_comm, ← Finset.sum_insert (f := fun z ↦ F.roots.count z) hw_nmem]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hw_mem,
      Finset.filter_subset _ _⟩)
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree] at hS_add
  omega

private lemma norm_add_polarDeriv_le_of_strict {P Q : ℂ[X]} {n μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hQdeg : Q.degree = n) (hPdeg : P.degree ≤ n)
    (hQlac : IsUpperLacunary n μ Q) (hPlac : IsUpperLacunary n μ P) {K : ℝ} (hK1 : K ≤ 1)
    (hQroots : ∀ w : ℂ, Q.eval w = 0 → ‖w‖ < K)
    (hPQ : ∀ w : ℂ, ‖w‖ = K → ‖P.eval w‖ ≤ ‖Q.eval w‖)
    {α β : ℂ} (hα : K < ‖α‖) (hβ : ‖β‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z * (polarDeriv n α P).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z‖ ≤
      ‖z * (polarDeriv n α Q).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * Q.eval z‖ := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQdeg
  have hQnat : Q.natDegree = n := natDegree_eq_of_degree_eq_some hQdeg
  have hQ_pos : 0 < Q.degree := by rw [hQdeg]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root Q (ne_of_gt hQ_pos)
  have hK0 : 0 < K := (norm_nonneg w₀).trans_lt (hQroots w₀ hw₀)
  let cr : ℝ := (‖α‖ - K ^ μ) / (K ^ μ + 1)
  let c : ℂ := (n : ℂ) * (cr : ℂ)
  let A : ℂ := z * (polarDeriv n α P).eval z + c * β * P.eval z
  let B : ℂ := z * (polarDeriv n α Q).eval z + c * β * Q.eval z
  change ‖A‖ ≤ ‖B‖
  by_contra! hgt
  have hA0 : A ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg B).trans_lt hgt).ne'
  let lam : ℂ := B / A
  have hlam_lt : ‖lam‖ < 1 := by
    dsimp [lam]; rw [norm_div, div_lt_one (norm_pos_iff.mpr hA0)]; exact hgt
  let F : ℂ[X] := Q - C lam * P
  have hsphere_ne : ∀ w ∈ Metric.sphere (0 : ℂ) K, Q.eval w ≠ 0 := fun w hw h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    linarith [hQroots w h0]
  have hsphere_lt : ∀ w ∈ Metric.sphere (0 : ℂ) K, ‖Q.eval w - F.eval w‖ < ‖Q.eval w‖ := by
    intro w hw
    have hwK : ‖w‖ = K := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hQpos : 0 < ‖Q.eval w‖ := norm_pos_iff.mpr (hsphere_ne w hw)
    have hsub : Q.eval w - F.eval w = lam * P.eval w := by simp [F]
    rw [hsub, norm_mul]
    calc
      ‖lam‖ * ‖P.eval w‖ ≤ ‖lam‖ * ‖Q.eval w‖ :=
          mul_le_mul_of_nonneg_left (hPQ w hwK) (norm_nonneg lam)
      _ < 1 * ‖Q.eval w‖ := mul_lt_mul_of_pos_right hlam_lt hQpos
      _ = ‖Q.eval w‖ := one_mul _
  have hF0 : F ≠ 0 := fun h0 ↦ by
    have hmem : (K : ℂ) ∈ Metric.sphere (0 : ℂ) K := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_of_nonneg hK0.le]
    have hlt := hsphere_lt (K : ℂ) hmem
    simp only [h0, eval_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  have hrouche := TauCeti.rouche
    ((analyticOnNhd_poly Q).mono (Set.subset_univ _))
    ((analyticOnNhd_poly F).mono (Set.subset_univ _))
    hsphere_lt
  have hQ_sub : ∀ w ∈ Q.roots, w ∈ Metric.ball (0 : ℂ) K := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact hQroots w ((mem_roots hQ0).mp hw)
  rw [finsum_analyticOrderNatAt_ball_eq_natDegree_of_subset hQ0 hQ_sub, hQnat] at hrouche
  have hF_deg_le : F.degree ≤ n :=
    (degree_sub_le Q (C lam * P)).trans
      (max_le hQdeg.le ((degree_mul_le (C lam) P).trans
        (by simpa using add_le_add degree_C_le hPdeg)))
  have hF_nat_le : F.natDegree ≤ n := natDegree_le_of_degree_le hF_deg_le
  obtain ⟨hF_nat, hF_roots_ball⟩ :=
    subset_ball_of_finsum_analyticOrderNatAt_ball_ge hF0 hF_nat_le hrouche.le
  have hF_deg : F.degree = n := by rw [degree_eq_natDegree hF0, hF_nat]
  have hF_roots_le : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ K := fun w hw ↦ (hF_roots_ball w hw).le
  have hF_lac : IsUpperLacunary n μ F := hQlac.sub (hPlac.C_mul lam)
  have hlem1 := norm_eval_polarDeriv_ge_of_upperLacunary hμ1 hμn hF_deg hF_lac hK1
    hF_roots_le hα.le hz
  have hFz_ne : F.eval z ≠ 0 := fun h0 ↦ by
    have := hF_roots_ball z h0
    linarith [hz]
  have hlin_D : (polarDeriv n α F).eval z =
      (polarDeriv n α Q).eval z - lam * (polarDeriv n α P).eval z := by
    simp only [F, map_sub]
    rw [← smul_eq_C_mul, map_smul, eval_sub, eval_smul, smul_eq_mul]
  have hcancel : z * (polarDeriv n α F).eval z + c * β * F.eval z = 0 := by
    have hF_eval : F.eval z = Q.eval z - lam * P.eval z := by simp [F]
    rw [hlin_D, hF_eval]
    have hcalc : z * ((polarDeriv n α Q).eval z - lam * (polarDeriv n α P).eval z) +
        c * β * (Q.eval z - lam * P.eval z) = B - lam * A := by
      dsimp [A, B]; ring
    rw [hcalc]
    dsimp [lam]
    rw [div_mul_cancel₀ _ hA0, sub_self]
  have hD_eq : z * (polarDeriv n α F).eval z = -(c * β * F.eval z) :=
    eq_neg_of_add_eq_zero_left hcancel
  have hcr_pos : 0 < cr := by
    have hKμ_le : K ^ μ ≤ K := (pow_le_pow_of_le_one hK0.le hK1 hμ1).trans_eq (pow_one K)
    have hsub_pos : 0 < ‖α‖ - K ^ μ := by linarith
    dsimp [cr]; positivity
  have hD_norm : ‖(polarDeriv n α F).eval z‖ = (n : ℝ) * cr * ‖β‖ * ‖F.eval z‖ := by
    calc
      ‖(polarDeriv n α F).eval z‖ = ‖z * (polarDeriv n α F).eval z‖ := by
          rw [norm_mul, hz, one_mul]
      _ = ‖-(c * β * F.eval z)‖ := by rw [hD_eq]
      _ = (n : ℝ) * cr * ‖β‖ * ‖F.eval z‖ := by
          dsimp [c]
          rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_of_nonneg hcr_pos.le]
  have hstrict : (n : ℝ) * cr * ‖β‖ * ‖F.eval z‖ < (n : ℝ) * cr * ‖F.eval z‖ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hncr_pos : 0 < (n : ℝ) * cr := mul_pos hn_pos hcr_pos
    have hFz_pos : 0 < ‖F.eval z‖ := norm_pos_iff.mpr hFz_ne
    have h1 : (n : ℝ) * cr * ‖β‖ < (n : ℝ) * cr := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hβ hncr_pos
    exact mul_lt_mul_of_pos_right h1 hFz_pos
  change (n : ℝ) * cr * ‖F.eval z‖ ≤ ‖(polarDeriv n α F).eval z‖ at hlem1
  linarith

/-- **Lacunary Rouché polar-derivative comparison on the unit circle**: if `Q : ℂ[X]` has degree
`n` with all complex roots in `‖w‖ < K` (`K ≤ 1`), `P : ℂ[X]` has degree at most `n`, both `P`
and `Q` are upper-lacunary of order `(n, μ)` (`1 ≤ μ ≤ n`), `‖P(w)‖ ≤ ‖Q(w)‖` on `‖w‖ = K`,
`K ≤ ‖α‖`, `‖β‖ ≤ 1`, and `‖z‖ = 1`, then
`‖z D_α P(z) + n ((‖α‖ - K^μ)/(K^μ + 1)) β P(z)‖ ≤
‖z D_α Q(z) + n ((‖α‖ - K^μ)/(K^μ + 1)) β Q(z)‖`. -/
theorem norm_add_polarDeriv_le_of_upperLacunary {P Q : ℂ[X]} {n μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμn : μ ≤ n) (hQdeg : Q.degree = n) (hPdeg : P.degree ≤ n)
    (hQlac : IsUpperLacunary n μ Q) (hPlac : IsUpperLacunary n μ P) {K : ℝ} (hK1 : K ≤ 1)
    (hQroots : ∀ w : ℂ, Q.eval w = 0 → ‖w‖ < K)
    (hPQ : ∀ w : ℂ, ‖w‖ = K → ‖P.eval w‖ ≤ ‖Q.eval w‖)
    {α β : ℂ} (hα : K ≤ ‖α‖) (hβ : ‖β‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z * (polarDeriv n α P).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z‖ ≤
      ‖z * (polarDeriv n α Q).eval z +
        (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * Q.eval z‖ := by
  have hQ_pos : 0 < Q.degree := by rw [hQdeg]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root Q (ne_of_gt hQ_pos)
  have hK0 : 0 < K := (norm_nonneg w₀).trans_lt (hQroots w₀ hw₀)
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hK0.trans_le hα).ne'
  let u : ℂ := α / (‖α‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg α), div_self (norm_ne_zero_iff.mpr hα0)]
  let αseq : ℕ → ℂ := fun m ↦ α + (((((m : ℝ) + 1)⁻¹) : ℝ) : ℂ) * u
  let βseq : ℕ → ℂ := fun m ↦ (((1 - ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)) * β
  have hαseq_norm : ∀ m : ℕ, ‖αseq m‖ = ‖α‖ + ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    have hm1 : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hfac : αseq m = ((‖α‖ + ((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u := by
      dsimp [αseq, u]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0)]
    rw [hfac, norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg (by positivity)]
  have hαseq_gt : ∀ m : ℕ, K < ‖αseq m‖ := fun m ↦ by
    rw [hαseq_norm m]
    have hm1 : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hβseq_lt : ∀ m : ℕ, ‖βseq m‖ < 1 := fun m ↦ by
    have hm2_inv : 0 < ((m : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have hm2_le : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcoeff_nn : 0 ≤ 1 - ((m : ℝ) + 2)⁻¹ := by linarith
    dsimp [βseq]
    rw [norm_mul, Complex.norm_of_nonneg hcoeff_nn]
    nlinarith [norm_nonneg β]
  have hαseq_tend : Filter.Tendsto αseq Filter.atTop (𝓝 α) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))
        Filter.atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [αseq] using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
  have hβseq_tend : Filter.Tendsto βseq Filter.atTop (𝓝 β) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ))
        Filter.atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hmul : Filter.Tendsto (fun m : ℕ ↦ (1 - ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)) * β)
        Filter.atTop (𝓝 ((1 - (0 : ℂ)) * β)) :=
      (tendsto_const_nhds.sub hinv).mul tendsto_const_nhds
    simpa [βseq] using hmul
  let Fterm : ℂ[X] → ℂ → ℂ → ℝ := fun R α' β' ↦
    ‖z * (polarDeriv n α' R).eval z +
      (n : ℂ) * (((‖α'‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β' * R.eval z‖
  have hF_tend : ∀ R : ℂ[X],
      Filter.Tendsto (fun m : ℕ ↦ Fterm R (αseq m) (βseq m)) Filter.atTop (𝓝 (Fterm R α β)) := by
    intro R
    have hev : ∀ α' : ℂ, (polarDeriv n α' R).eval z =
        (n : ℂ) * R.eval z + (α' - z) * R.derivative.eval z := fun α' ↦ eval_polarDeriv n α' z R
    have hcont : Continuous (fun p : ℂ × ℂ ↦
        ‖z * ((n : ℂ) * R.eval z + (p.1 - z) * R.derivative.eval z) +
          (n : ℂ) * (((‖p.1‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * p.2 * R.eval z‖) := by
      fun_prop
    have hcomp := (hcont.tendsto (α, β)).comp (hαseq_tend.prodMk_nhds hβseq_tend)
    dsimp only [Fterm]
    simp_rw [hev]
    exact hcomp
  refine le_of_tendsto_of_tendsto (hF_tend P) (hF_tend Q) (Filter.Eventually.of_forall fun m ↦ ?_)
  exact norm_add_polarDeriv_le_of_strict hμ1 hμn hQdeg hPdeg hQlac hPlac hK1 hQroots hPQ
    (hαseq_gt m) (hβseq_lt m) hz

/-! ### Counterexamples to Unrepaired Hypotheses and Constants -/

/-- Counterexample showing that replacing the denominator `K ^ μ + 1` by the literal `K ^ μ` makes
the lacunary polar-derivative lower bound false even for `n = 1`, `μ = 1`, `K = 1 / 2`,
`P = X + C (1 / 2)`, `α = 2`, and `z = 1`. -/
theorem counterexample_lemma1_literal_denom :
    let P : ℂ[X] := X + C (1 / 2 : ℂ)
    let n : ℕ := 1
    let μ : ℕ := 1
    let K : ℝ := 1 / 2
    let α : ℂ := 2
    let z : ℂ := 1
    1 ≤ μ ∧ μ ≤ n ∧ P.degree = n ∧ IsUpperLacunary n μ P ∧
      0 ≤ K ∧ K ≤ 1 ∧ (∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ K) ∧ K ≤ ‖α‖ ∧ ‖z‖ = 1 ∧
      ‖(polarDeriv n α P).eval z‖ <
        (n : ℝ) * ((‖α‖ - K ^ μ) / K ^ μ) * ‖P.eval z‖ := by
  intro P n μ K α z
  have hdeg : P.degree = (1 : ℕ) := by
    simp [P]
  refine ⟨le_rfl, le_rfl, hdeg, (isUpperLacunary_one 1 P).mpr ?_, by norm_num, by norm_num, ?_,
    by norm_num [α, K], by norm_num [z], ?_⟩
  · intro k hk
    rw [coeff_add, coeff_X, coeff_C, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · intro w hw
    have hweq : w = -(1 / 2 : ℂ) := by
      simp only [P, eval_add, eval_X, eval_C] at hw
      linear_combination hw
    rw [hweq, norm_neg]
    norm_num [K]
  · have hD : (polarDeriv 1 2 P).eval 1 = (5 / 2 : ℂ) := by
      simp only [P, eval_polarDeriv, derivative_add, derivative_X, derivative_C, add_zero,
        eval_add, eval_X, eval_C, eval_one, Nat.cast_one]
      norm_num
    have hP1 : P.eval 1 = (3 / 2 : ℂ) := by
      simp only [P, eval_add, eval_X, eval_C]
      norm_num
    change ‖(polarDeriv 1 2 P).eval 1‖ <
      ((1 : ℕ) : ℝ) * ((‖(2 : ℂ)‖ - (1 / 2 : ℝ) ^ 1) / (1 / 2 : ℝ) ^ 1) * ‖P.eval 1‖
    rw [hD, hP1]
    norm_num

/-- Counterexample showing that the lacunary Rouché polar-derivative comparison fails off the unit
circle (`‖z‖ = 1` omitted) for `n = 2`, `μ = 1`, `K = 1 / 2`, `Q = X ^ 2`, `P = C (1 / 4)`,
`α = 1 / 2`, `β = 0`, and `z = 1 / 4`. -/
theorem counterexample_lemma2_off_unit_circle :
    let Q : ℂ[X] := X ^ 2
    let P : ℂ[X] := C (1 / 4 : ℂ)
    let n : ℕ := 2
    let μ : ℕ := 1
    let K : ℝ := 1 / 2
    let α : ℂ := 1 / 2
    let β : ℂ := 0
    let z : ℂ := 1 / 4
    1 ≤ μ ∧ μ ≤ n ∧ Q.degree = n ∧ P.degree ≤ n ∧
      IsUpperLacunary n μ Q ∧ IsUpperLacunary n μ P ∧
      K ≤ 1 ∧ (∀ w : ℂ, Q.eval w = 0 → ‖w‖ < K) ∧
      (∀ w : ℂ, ‖w‖ = K → ‖P.eval w‖ ≤ ‖Q.eval w‖) ∧ K ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧
      ‖z * (polarDeriv n α Q).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * Q.eval z‖ <
        ‖z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z‖ := by
  intro Q P n μ K α β z
  have hQdeg : Q.degree = (2 : ℕ) := by simp [Q]
  have hPdeg : P.degree ≤ (2 : ℕ) := (degree_C_le).trans (by simp)
  refine ⟨le_rfl, by omega, hQdeg, hPdeg,
    (isUpperLacunary_one 2 Q).mpr fun k hk ↦ by simp [Q, coeff_X_pow, show k ≠ 2 by omega],
    (isUpperLacunary_one 2 P).mpr fun k hk ↦ by simp [P, coeff_C, show k ≠ 0 by omega],
    by norm_num [K], ?_, ?_, by norm_num [α, K], by norm_num [β], ?_⟩
  · intro w hw
    have hw0 : w = 0 := by simpa [Q] using hw
    simp [hw0, K]
  · intro w hw
    simp only [P, Q, eval_C, eval_pow, eval_X, norm_pow, hw]
    norm_num [K]
  · have hDQ : (polarDeriv 2 (1 / 2) Q).eval (1 / 4) = (1 / 4 : ℂ) := by
      simp only [Q, eval_polarDeriv, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      norm_num
    have hDP : (polarDeriv 2 (1 / 2) P).eval (1 / 4) = (1 / 2 : ℂ) := by
      simp only [P, eval_polarDeriv, derivative_C, eval_zero, mul_zero, add_zero, eval_C]
      norm_num
    change ‖(1 / 4 : ℂ) * (polarDeriv 2 (1 / 2) Q).eval (1 / 4) +
        (2 : ℂ) * (((‖(1 / 2 : ℂ)‖ - (1 / 2 : ℝ) ^ 1) / ((1 / 2 : ℝ) ^ 1 + 1) : ℝ) : ℂ) * 0 *
          Q.eval (1 / 4)‖ <
      ‖(1 / 4 : ℂ) * (polarDeriv 2 (1 / 2) P).eval (1 / 4) +
        (2 : ℂ) * (((‖(1 / 2 : ℂ)‖ - (1 / 2 : ℝ) ^ 1) / ((1 / 2 : ℝ) ^ 1 + 1) : ℝ) : ℂ) * 0 *
          P.eval (1 / 4)‖
    rw [hDQ, hDP]
    norm_num

/-- Counterexample showing that the lacunary Rouché polar-derivative comparison for `μ = 2` fails on
the unit circle when the upper-lacunary hypotheses on `P` and `Q` are omitted, using `n = 2`,
`μ = 2`, `K = 3 / 4`, `Q = (X + C (1 / 2)) ^ 2`, `P = (C (3 / 4) + C (2 / 3) * X) ^ 2`, `α = -2`,
`β = 1`, and `z = 1`. -/
theorem counterexample_lemma2_non_lacunary :
    let Q : ℂ[X] := (X + C (1 / 2 : ℂ)) ^ 2
    let P : ℂ[X] := (C (3 / 4 : ℂ) + C (2 / 3 : ℂ) * X) ^ 2
    let n : ℕ := 2
    let μ : ℕ := 2
    let K : ℝ := 3 / 4
    let α : ℂ := -2
    let β : ℂ := 1
    let z : ℂ := 1
    1 ≤ μ ∧ μ ≤ n ∧ Q.degree = n ∧ P.degree ≤ n ∧
      K ≤ 1 ∧ (∀ w : ℂ, Q.eval w = 0 → ‖w‖ < K) ∧
      (∀ w : ℂ, ‖w‖ = K → ‖P.eval w‖ ≤ ‖Q.eval w‖) ∧
      K ≤ ‖α‖ ∧ ‖β‖ ≤ 1 ∧ ‖z‖ = 1 ∧
      ‖z * (polarDeriv n α Q).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * Q.eval z‖ <
        ‖z * (polarDeriv n α P).eval z +
          (n : ℂ) * (((‖α‖ - K ^ μ) / (K ^ μ + 1) : ℝ) : ℂ) * β * P.eval z‖ := by
  intro Q P n μ K α β z
  have hQdeg : Q.degree = (2 : ℕ) := by
    have hlin : (X + C (1 / 2 : ℂ)).degree = 1 := degree_X_add_C (1 / 2 : ℂ)
    simp only [Q, degree_pow, hlin]
    norm_num
  have hPdeg : P.degree ≤ (2 : ℕ) := by
    have hlin : (C (3 / 4 : ℂ) + C (2 / 3 : ℂ) * X).degree ≤ 1 := by
      refine (degree_add_le _ _).trans (max_le ?_ ?_)
      · exact (degree_C_le : (C (3 / 4 : ℂ)).degree ≤ 0).trans (zero_le_one : (0 : WithBot ℕ) ≤ 1)
      · exact (degree_mul_le (C (2 / 3 : ℂ)) X).trans
          (by simp)
    calc
      P.degree = (2 : ℕ) • (C (3 / 4 : ℂ) + C (2 / 3 : ℂ) * X).degree := by
        simp [P, degree_pow]
      _ ≤ (2 : ℕ) • (1 : WithBot ℕ) := nsmul_le_nsmul_right hlin 2
      _ = (2 : ℕ) := by norm_num
  refine ⟨by omega, le_rfl, hQdeg, hPdeg, by norm_num [K], ?_, ?_,
    by norm_num [α, K], by norm_num [β], by norm_num [z], ?_⟩
  · intro w hw
    have hw0 : w + 1 / 2 = 0 := by simpa [Q] using hw
    have hweq : w = -(1 / 2 : ℂ) := by linear_combination hw0
    rw [hweq, norm_neg]
    norm_num [K]
  · intro w hw
    have hw_sq : Complex.normSq w = 9 / 16 := by
      rw [Complex.normSq_eq_norm_sq, hw]
      norm_num [K]
    have hreim : w.re * w.re + w.im * w.im = 9 / 16 := by
      simpa [Complex.normSq_apply] using hw_sq
    have hP_sq : ‖(3 / 4 : ℂ) + (2 / 3 : ℂ) * w‖ ^ 2 = 13 / 16 + w.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      norm_num
      linarith
    have hQ_sq : ‖w + (1 / 2 : ℂ)‖ ^ 2 = 13 / 16 + w.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      norm_num
      linarith
    have hnorm_eq : ‖(3 / 4 : ℂ) + (2 / 3 : ℂ) * w‖ = ‖w + (1 / 2 : ℂ)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hP_sq.trans hQ_sq.symm)
    simp only [P, Q, eval_pow, eval_add, eval_C, eval_mul, eval_X, norm_pow, hnorm_eq, le_refl]
  · have hQ1 : Q.eval 1 = (9 / 4 : ℂ) := by
      simp only [Q, eval_pow, eval_add, eval_X, eval_C]; norm_num
    have hP1 : P.eval 1 = (289 / 144 : ℂ) := by
      simp only [P, eval_pow, eval_add, eval_C, eval_mul, eval_X]; norm_num
    have hDQ1 : (polarDeriv 2 (-2) Q).eval 1 = (-9 / 2 : ℂ) := by
      simp only [Q, eval_polarDeriv, derivative_pow, derivative_add, derivative_X, derivative_C,
        add_zero, mul_one, eval_mul, eval_pow, eval_add, eval_X, eval_C]
      norm_num
    have hDP1 : (polarDeriv 2 (-2) P).eval 1 = (-119 / 72 : ℂ) := by
      simp only [P, eval_polarDeriv, derivative_pow, derivative_add, derivative_C,
        derivative_C_mul_X, zero_add, eval_mul, eval_pow, eval_add, eval_C, eval_X]
      norm_num
    change ‖(1 : ℂ) * (polarDeriv 2 (-2) Q).eval 1 +
        (2 : ℂ) * (((‖(-2 : ℂ)‖ - (3 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 + 1) : ℝ) : ℂ) * 1 *
          Q.eval 1‖ <
      ‖(1 : ℂ) * (polarDeriv 2 (-2) P).eval 1 +
        (2 : ℂ) * (((‖(-2 : ℂ)‖ - (3 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 + 1) : ℝ) : ℂ) * 1 *
          P.eval 1‖
    rw [hQ1, hP1, hDQ1, hDP1]
    norm_num

end Papers.arxiv_1502_05904
