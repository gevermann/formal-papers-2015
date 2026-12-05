module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Vijay Gupta, "Approximation
   by Complex Baskakov-Szasz-Durrmeyer Operators in Compact Disks", arXiv:1506.07010v1,
   https://arxiv.org/abs/1506.07010, DOI: https://doi.org/10.4208/ata.2015.v31.n2.9. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_07010.DiskNorm
public import Papers.arxiv_1506_07010.Moments
public import Papers.arxiv_1506_07010.UpperBounds

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Injectivity Modulo Low-Degree Polynomials and Theorem 3(ii) Counterexample

This module proves the Taylor-coefficient representation of `starOperator n f`, characterizes the
kernel of `iteratedDeriv p (starOperator n f - f)` on closed disks inside $\mathbb{D}_{1/A}$,
deduces strict positivity of the closed-disk supremum norm when `f` is not a polynomial of degree
at most `max 1 (p - 1)`, and establishes the counterexample at `p = 1`, `f(z) = z` to the
unrepaired statement of Theorem 3(ii) in Sorin G. Gal and Vijay Gupta, *"Approximation by Complex
Baskakov-Szász-Durrmeyer Operators in Compact Disks"* (`arXiv:1506.07010v1`). All results use
only standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07010.taylorCoeff_starOperator`: termwise Taylor coefficient formula
  `taylorCoeff (starOperator n f) j = ∑' k, taylorCoeff f k * (momentPoly n k).coeff j`.
- `Papers.arxiv_1506_07010.exists_poly_deg_le_of_iteratedDeriv_starOperator_eq`: if
  `iteratedDeriv p (starOperator n f)` and `iteratedDeriv p f` agree on `Metric.closedBall 0 r`,
  then `f` agrees on `Metric.ball 0 R` with a polynomial of degree at most `max 1 (p - 1)`.
- `Papers.arxiv_1506_07010.diskNorm_iteratedDeriv_starOperator_sub_pos`: strict positivity of
  `diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z)` whenever `f`
  is not a polynomial of degree at most `max 1 (p - 1)`.
- `Papers.arxiv_1506_07010.theorem_3_ii_counterexample`: counterexample at `p = 1` and
  `f(z) = z` where all hypotheses of Theorem 3(ii) hold yet the `1`-st derivative error norm
  vanishes identically for every `n ≥ 1`.

## Source correspondence

- Section 3, Theorem 3(i): `exists_poly_deg_le_of_iteratedDeriv_starOperator_eq`
  and `diskNorm_iteratedDeriv_starOperator_sub_pos` at `p = 0`.
- Section 3, Theorem 3(ii): `exists_poly_deg_le_of_iteratedDeriv_starOperator_eq`,
  `diskNorm_iteratedDeriv_starOperator_sub_pos` for `p ≥ 2`, and `theorem_3_ii_counterexample` for
  `p = 1`.

## Formalization notes

In Theorem 3(ii), the case `p = 1` asserts that if `f` is not a polynomial of degree at most
`p - 1 = 0`, then `‖[L_n^*(f)]' - f'‖_r ~ 1 / n`. However, `L_n^*` reproduces affine functions
(`starOperator_eq_eval_of_eqOn_poly_deg_le_one`), so `f(z) = z` satisfies all hypotheses at
`p = 1` while `[L_n^*(f)]'(z) - f'(z) = 0` for every `n ≥ 1`. Formalized in
`theorem_3_ii_counterexample`.
-/

public section

namespace Papers.arxiv_1506_07010

open Complex Filter Finset Metric Polynomial Set Topology

/-! ### Taylor Coefficients of `starOperator` -/

private lemma momentPoly_coeff_nonneg_real {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ (momentPoly n k).coeff j = (c : ℂ) := by
  cases k with
  | zero =>
    rw [momentPoly_zero]
    cases j with
    | zero => exact ⟨1, zero_le_one, by simp⟩
    | succ j => exact ⟨0, le_rfl, by simp [Polynomial.coeff_one]⟩
  | succ k =>
    rw [momentPoly_coeff hn (Nat.succ_pos k) j]
    split_ifs with hjk
    · refine ⟨(Nat.choose (n + j - 1) j : ℝ) * (Nat.choose (k + 1 - 1) (j - 1) : ℝ) *
          ((k + 1).factorial : ℝ) / (n : ℝ) ^ (k + 1), by positivity, ?_⟩
      push_cast
      rfl
    · exact ⟨0, le_rfl, by simp⟩

private lemma momentPoly_coeff_eq_norm_ofReal {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    (momentPoly n k).coeff j = (‖(momentPoly n k).coeff j‖ : ℂ) := by
  obtain ⟨c, hc0, hcj⟩ := momentPoly_coeff_nonneg_real hn k j
  rw [hcj, Complex.norm_real, Real.norm_of_nonneg hc0]

private lemma sum_norm_momentPoly_coeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ‖(momentPoly n k).coeff j‖ = ‖(momentPoly n k).eval 1‖ := by
  have heval : (momentPoly n k).eval (1 : ℂ) =
      ((∑ j ∈ Finset.range (k + 1), ‖(momentPoly n k).coeff j‖ : ℝ) : ℂ) := by
    rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by rw [natDegree_momentPoly hn k]; omega)]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← momentPoly_coeff_eq_norm_ofReal hn k j]
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

private lemma norm_momentPoly_eval_one_le {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    ‖(momentPoly n k).eval 1‖ ≤ 3 * ((k + 1).factorial : ℝ) + 1 := by
  have h1 : ‖(momentDiffPoly n k).eval 1‖ ≤ 3 * ((k + 1).factorial : ℝ) := by
    have hmem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hnorm := (norm_le_diskNorm (momentDiffPoly n k).continuous.continuousOn hmem).trans
      (diskNorm_momentDiffPoly_le (r := 1) le_rfl hn k)
    have hnorm' : ‖(momentDiffPoly n k).eval 1‖ ≤
        (1 + 2 : ℝ) * ((k + 1).factorial : ℝ) / (n : ℝ) := by
      simpa only [one_pow, mul_one] using hnorm
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hdiv : (1 + 2 : ℝ) * ((k + 1).factorial : ℝ) / (n : ℝ) ≤
        3 * ((k + 1).factorial : ℝ) := by
      rw [show (1 + 2 : ℝ) = 3 by norm_num]
      exact div_le_self (by positivity) hn1
    exact hnorm'.trans hdiv
  have heq : (momentPoly n k).eval 1 = (momentDiffPoly n k).eval 1 + 1 := by
    rw [momentDiffPoly_eval]; ring
  rw [heq]
  calc ‖(momentDiffPoly n k).eval 1 + 1‖
    _ ≤ ‖(momentDiffPoly n k).eval 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 * ((k + 1).factorial : ℝ) + 1 := by rw [norm_one]; linarith [h1]

private lemma summable_linear_mul_pow {C A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1) :
    Summable (fun k : ℕ ↦ C * (3 * ((k : ℝ) + 1) + 1) * A ^ k) := by
  have hnormA : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg hA0]
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * A ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnormA).summable
  have hs2 : Summable (fun k : ℕ ↦ A ^ k) := summable_geometric_of_lt_one hA0 hA1
  have hs : Summable (fun k : ℕ ↦ 3 * C * ((k : ℝ) * A ^ k) + 4 * C * A ^ k) :=
    (hs1.mul_left (3 * C)).add (hs2.mul_left (4 * C))
  convert hs using 1
  ext k; ring

private lemma summable_uncurry_starOperator_coeff {M A : ℝ} {f : ℂ → ℂ} (hA0 : 0 < A)
    (hA1 : A < 1) (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    {n : ℕ} (hn : 4 ≤ n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable (Function.uncurry
      fun k j : ℕ ↦ taylorCoeff f k * (momentPoly n k).coeff j * z ^ j) := by
  have hn1 : 1 ≤ n := by omega
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg (taylorCoeff f 0)).trans (hc 0)
  let F : ℕ → ℕ → ℂ := fun k j ↦ taylorCoeff f k * (momentPoly n k).coeff j * z ^ j
  have hrow : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖F k j‖) := fun k ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_
    have hklt : (momentPoly n k).natDegree < j := by
      rw [natDegree_momentPoly hn1 k]; simpa [Finset.mem_range] using hj
    simp [F, Polynomial.coeff_eq_zero_of_natDegree_lt hklt]
  have hrow_le : ∀ k : ℕ, (∑' j : ℕ, ‖F k j‖) ≤ M * (3 * ((k : ℝ) + 1) + 1) * A ^ k := fun k ↦ by
    have hsum_eq : ∑' j : ℕ, ‖F k j‖ = ∑ j ∈ Finset.range (k + 1), ‖F k j‖ := by
      refine tsum_eq_sum fun j hj ↦ ?_
      have hklt : (momentPoly n k).natDegree < j := by
        rw [natDegree_momentPoly hn1 k]; simpa [Finset.mem_range] using hj
      simp [F, Polynomial.coeff_eq_zero_of_natDegree_lt hklt]
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hkf_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hfac_div : (3 * ((k + 1).factorial : ℝ) + 1) / (k.factorial : ℝ) ≤
        3 * ((k : ℝ) + 1) + 1 := by
      rw [add_div, mul_div_assoc, hfac_succ, mul_div_cancel_right₀ _ hkf_pos.ne']
      have : 1 / (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hkf_ge hkf_pos.le
      linarith
    rw [hsum_eq]
    calc ∑ j ∈ Finset.range (k + 1), ‖F k j‖
      _ = ∑ j ∈ Finset.range (k + 1),
            ‖taylorCoeff f k‖ * ‖(momentPoly n k).coeff j‖ * ‖z‖ ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [F, norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖taylorCoeff f k‖ * ‖(momentPoly n k).coeff j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (pow_le_one₀ (norm_nonneg _) hz1)
      _ = ‖taylorCoeff f k‖ * ∑ j ∈ Finset.range (k + 1), ‖(momentPoly n k).coeff j‖ := by
          rw [← Finset.mul_sum]
      _ = ‖taylorCoeff f k‖ * ‖(momentPoly n k).eval 1‖ := by
          rw [sum_norm_momentPoly_coeff hn1 k]
      _ ≤ (M * A ^ k / (k.factorial : ℝ)) * (3 * ((k + 1).factorial : ℝ) + 1) :=
          mul_le_mul (hc k) (norm_momentPoly_eval_one_le hn k) (norm_nonneg _) (by positivity)
      _ = M * ((3 * ((k + 1).factorial : ℝ) + 1) / (k.factorial : ℝ)) * A ^ k := by ring
      _ ≤ M * (3 * ((k : ℝ) + 1) + 1) * A ^ k := by gcongr
  have hcol : Summable (fun k : ℕ ↦ ∑' j : ℕ, ‖F k j‖) :=
    (summable_linear_mul_pow (C := M) hA0.le hA1).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun j ↦ norm_nonneg _) hrow_le
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (F p.1 p.2))).mpr ⟨hrow, hcol⟩
  exact hprod_norm.of_norm

/-- Termwise Taylor coefficient formula for `starOperator n f` when `n ≥ 4`. -/
theorem taylorCoeff_starOperator {M A : ℝ} {f : ℂ → ℂ} (hA0 : 0 < A) (hA1 : A < 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    {n : ℕ} (hn : 4 ≤ n) {j : ℕ} :
    taylorCoeff (starOperator n f) j =
      ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).coeff j := by
  have hn1 : 1 ≤ n := by omega
  have h1A : 1 < 1 / A := (one_lt_div hA0).mpr hA1
  have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_starOperator hA0 hA1 hc hn).mono (Metric.ball_subset_ball h1A.le)
  let b : ℕ → ℂ := fun m ↦ ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).coeff m
  have hfps1 : HasFPowerSeriesAt (starOperator n f)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff (starOperator n f))) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hs := Complex.hasSum_taylorSeries_on_ball hdiff_star hz
    simp only [sub_zero, zero_add] at hs ⊢
    convert hs using 2 with m
    rw [FormalMultilinearSeries.coeff_ofScalars, taylorCoeff_def, smul_eq_mul, smul_eq_mul]
    ring
  have hfps2 : HasFPowerSeriesAt (starOperator n f)
      (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hunc :=
      summable_uncurry_starOperator_coeff hA0 hA1 hc hn (Metric.ball_subset_closedBall hz)
    have houter : Summable (fun m : ℕ ↦
        ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).coeff m * z ^ m) :=
      hunc.prod_symm.prod
    have hstar_eq : starOperator n f z =
        ∑' m : ℕ, ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).coeff m * z ^ m := by
      rw [starOperator_def, hunc.tsum_comm]
      congr 1 with k
      rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by rw [natDegree_momentPoly hn1 k]; omega),
        tsum_eq_sum (s := Finset.range (k + 1)), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun m _ ↦ by ring
      · intro m hm
        have hklt : (momentPoly n k).natDegree < m := by
          rw [natDegree_momentPoly hn1 k]; simpa [Finset.mem_range] using hm
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hklt]
    rw [zero_add, hstar_eq]
    convert houter.hasSum using 2 with m
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    dsimp only [b]
    rw [mul_comm, ← tsum_mul_right]
  have hser := (FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ) _ _).mp
    (hfps1.eq_formalMultilinearSeries hfps2)
  exact congr_fun hser j

/-! ### Injectivity Modulo Low-Degree Polynomials -/

private lemma iteratedDeriv_add_eq (k m : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv (k + m) g = iteratedDeriv k (iteratedDeriv m g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) + m = (k + m) + 1 by omega, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma differentiableOn_iteratedDeriv_ball {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g) (Metric.ball (0 : ℂ) R)
  | 0 => by simpa using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_ball hg k).deriv Metric.isOpen_ball

private lemma choose_add_sub_one_mul_factorial {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    Nat.choose (n + j - 1) j * j.factorial = ∏ i ∈ Finset.range j, (n + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec : (n + j) * Nat.choose (n + j - 1) j = (j + 1) * Nat.choose (n + j) (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (n + j - 1) j
      rw [show n + j - 1 + 1 = n + j by omega] at h
      linarith
    rw [show n + (j + 1) - 1 = n + j by omega, Nat.factorial_succ,
      show Nat.choose (n + j) (j + 1) * ((j + 1) * j.factorial) =
        ((j + 1) * Nat.choose (n + j) (j + 1)) * j.factorial by ring,
      ← hrec, mul_assoc, ih, Finset.prod_range_succ, mul_comm]

private lemma choose_add_sub_one_mul_factorial_le_prod (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    Nat.choose (j - 1 + r) (j - 1) * r.factorial ≤ ∏ i ∈ Finset.range r, (n + j + i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hid : Nat.choose (m + r) m * r.factorial = ∏ i ∈ Finset.range r, (1 + m + i) := by
    rw [Nat.choose_symm_add]
    induction r with
    | zero => simp
    | succ r ih =>
      have hrec : (1 + m + r) * Nat.choose (m + r) r =
          (r + 1) * Nat.choose (1 + m + r) (r + 1) := by
        have h := Nat.add_one_mul_choose_eq (m + r) r
        rw [show m + r + 1 = 1 + m + r by omega] at h
        linarith
      rw [show m + (r + 1) = 1 + m + r by omega, Nat.factorial_succ,
        show Nat.choose (1 + m + r) (r + 1) * ((r + 1) * r.factorial) =
          ((r + 1) * Nat.choose (1 + m + r) (r + 1)) * r.factorial by ring,
        ← hrec, mul_assoc, ih, Finset.prod_range_succ, mul_comm]
  rw [show 1 + m - 1 = m by omega]
  rw [hid]
  exact Finset.prod_le_prod fun i _ ↦ by omega

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    exact Nat.zero_le _

private lemma prod_ratio_le_half {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj : 2 * n ≤ j) :
    Real.exp 1 * ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : ℕ → ℝ := fun k ↦ (n : ℝ) ^ k / ∏ i ∈ Finset.range k, ((n + i : ℕ) : ℝ)
  have hφ_nn : ∀ k : ℕ, 0 ≤ φ k := fun k ↦ by dsimp only [φ]; positivity
  have hφ_step : ∀ k : ℕ, φ (k + 1) = φ k * ((n : ℝ) / ((n + k : ℕ) : ℝ)) := fun k ↦ by
    dsimp only [φ]; rw [pow_succ, Finset.prod_range_succ]; ring
  have hφ_anti : ∀ {a b : ℕ}, a ≤ b → φ b ≤ φ a := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hφ_step]
      have hle1 : (n : ℝ) / ((n + (a + m) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : n ≤ n + (a + m))
      exact (mul_le_of_le_one_right (hφ_nn _) hle1).trans (ih (Nat.le_add_right a m))
  have hφ_n : φ n ≤ 1 := by simpa [φ] using hφ_anti (Nat.zero_le n)
  have hφ_2n_aux : ∀ m : ℕ, φ (n + m) ≤ φ n * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hφ_step, pow_succ]
      have hle_half : (n : ℝ) / ((n + (n + m) : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
        have : (2 * n : ℝ) ≤ ((n + (n + m) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * n ≤ n + (n + m))
        linarith
      calc φ (n + m) * ((n : ℝ) / ((n + (n + m) : ℕ) : ℝ))
        _ ≤ φ (n + m) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle_half (hφ_nn _)
        _ ≤ (φ n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = φ n * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  have hφ_j : φ j ≤ 1 / 16 := by
    have h1 : φ (2 * n) ≤ (1 / 2 : ℝ) ^ n := by
      rw [two_mul]
      exact (hφ_2n_aux n).trans (mul_le_of_le_one_left (by positivity) hφ_n)
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 / 16 := by
      have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      norm_num at this ⊢
      exact this
    exact (hφ_anti hj).trans (h1.trans h2)
  calc Real.exp 1 * φ j
    _ ≤ 3 * (1 / 16) := mul_le_mul Real.exp_one_lt_three.le hφ_j (hφ_nn j) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

private lemma taylorCoeff_eq_zero_large_of_fixed {M A : ℝ} {f : ℂ → ℂ}
    (hM : 0 < M) (hA0 : 0 < A) (hA1 : A < 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    {n : ℕ} (hn : 4 ≤ n) (p : ℕ)
    (hcoeff : ∀ j : ℕ, max 2 p ≤ j → taylorCoeff (starOperator n f) j = taylorCoeff f j) :
    ∀ k : ℕ, max (2 * n) (max 2 p) ≤ k → taylorCoeff f k = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM0 : 0 ≤ M := hM.le
  let d : ℕ → ℂ := fun k ↦ (k.factorial : ℂ) * taylorCoeff f k
  have hd_bound : ∀ k : ℕ, ‖d k‖ ≤ M * A ^ k := fun k ↦ by
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [d]
    rw [norm_mul, Complex.norm_natCast]
    calc (k.factorial : ℝ) * ‖taylorCoeff f k‖
      _ ≤ (k.factorial : ℝ) * (M * A ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hc k) hkf_pos.le
      _ = M * A ^ k := mul_div_cancel₀ _ hkf_pos.ne'
  have hd_le_M : ∀ k : ℕ, ‖d k‖ ≤ M := fun k ↦
    (hd_bound k).trans (mul_le_of_le_one_right hM0 (pow_le_one₀ hA0.le hA1.le))
  have hd_eq : ∀ j : ℕ, max 2 p ≤ j →
      d j = (∏ i ∈ Finset.range j, ((n + i : ℕ) : ℂ)) *
        ∑' k : ℕ, if j ≤ k then (Nat.choose (k - 1) (j - 1) : ℂ) * d k / (n : ℂ) ^ k else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hts : taylorCoeff f j = ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).coeff j := by
      rw [← hcoeff j hj]
      exact taylorCoeff_starOperator hA0 hA1 hc hn
    dsimp only [d]
    rw [hts, ← tsum_mul_left, ← tsum_mul_left]
    congr 1 with k
    by_cases hjk : j ≤ k
    · have hk1 : 1 ≤ k := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h), momentPoly_coeff hn1 hk1 j,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj1, hjk⟩ h)]
      have hprod_cast : ((Nat.choose (n + j - 1) j : ℂ) * (j.factorial : ℂ)) =
          ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℂ) := by
        exact_mod_cast choose_add_sub_one_mul_factorial hn1 j
      rw [← hprod_cast]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), mul_zero]
      have hcoeff0 : (momentPoly n k).coeff j = 0 := by
        have hklt : (momentPoly n k).natDegree < j := by
          rw [natDegree_momentPoly hn1 k]; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hklt
      simp [hcoeff0]
  let a : ℕ → ℂ := fun m ↦ ∑' k : ℕ,
    if m + 1 ≤ k then (Nat.choose (k - 1) m : ℂ) * d k / (n : ℂ) ^ (k - 1 - m) else 0
  have ha_eq : ∀ m : ℕ, max 2 p ≤ m + 1 →
      a m = (n : ℂ) ^ (m + 1) / (∏ i ∈ Finset.range (m + 1), ((n + i : ℕ) : ℂ)) * d (m + 1) := by
    intro m hm
    have hprod_ne : (∏ i ∈ Finset.range (m + 1), ((n + i : ℕ) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Nat.cast_ne_zero.mpr (by omega)
    have hinv_a : ((n : ℂ) ^ (m + 1))⁻¹ * a m = ∑' k : ℕ,
        if m + 1 ≤ k then (Nat.choose (k - 1) m : ℂ) * d k / (n : ℂ) ^ k else 0 := by
      dsimp only [a]
      rw [← tsum_mul_left]
      congr 1 with k
      split_ifs with hmk
      · have hpow_k : (n : ℂ) ^ k = (n : ℂ) ^ (m + 1) * (n : ℂ) ^ (k - 1 - m) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_k]
        field_simp [hn0, pow_ne_zero (k - 1 - m) hn0]
      · simp
    have hd_m1 := hd_eq (m + 1) hm
    simp only [Nat.add_sub_cancel] at hd_m1
    rw [← hinv_a] at hd_m1
    rw [hd_m1]
    field_simp [pow_ne_zero (m + 1) hn0, hprod_ne]
  have hd_inv : ∀ j : ℕ, max 2 p ≤ j →
      d j = ∑' r : ℕ, (Nat.choose (j - 1 + r) (j - 1) : ℂ) *
        (-((n : ℂ)⁻¹)) ^ r * a (j - 1 + r) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    let G : ℕ → ℕ → ℂ := fun r k ↦
      if j + r ≤ k then
        (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
          ((Nat.choose (k - 1) (j - 1 + r) : ℂ) * d k / (n : ℂ) ^ (k - 1 - (j - 1 + r)))
      else 0
    have hrow : ∀ k : ℕ, Summable (fun r : ℕ ↦ ‖G r k‖) := fun k ↦ by
      refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun r hr ↦ ?_
      have hrgt : ¬ j + r ≤ k := by simp only [Finset.mem_range, not_lt] at hr; omega
      simp [G, hrgt]
    have h4An : 4 * A / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrow_le : ∀ k : ℕ, (∑' r : ℕ, ‖G r k‖) ≤
        if j ≤ k then M * A ^ j * (2 : ℝ) ^ (j - 1) * (4 * A / (n : ℝ)) ^ (k - j) else 0 := by
      intro k
      split_ifs with hjk
      · set q : ℕ := k - j
        have hsum_eq : ∑' r : ℕ, ‖G r k‖ = ∑ r ∈ Finset.range (q + 1), ‖G r k‖ := by
          refine tsum_eq_sum fun r hr ↦ ?_
          have hrgt : ¬ j + r ≤ k := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [G, hrgt]
        have hterm : ∀ r ∈ Finset.range (q + 1), ‖G r k‖ =
            ((Nat.choose (k - 1) (j - 1) : ℝ) * ‖d k‖ / (n : ℝ) ^ q) *
              (Nat.choose q r : ℝ) := fun r hr ↦ by
          have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hjrk : j + r ≤ k := by omega
          have hch : Nat.choose (k - 1) (j - 1 + r) * Nat.choose (j - 1 + r) (j - 1) =
              Nat.choose (k - 1) (j - 1) * Nat.choose q r := by
            have h := Nat.choose_mul (n := k - 1) (k := j - 1 + r) (s := j - 1)
              (Nat.le_add_right (j - 1) r)
            rw [show k - 1 - (j - 1) = q by omega, show j - 1 + r - (j - 1) = r by omega] at h
            exact h
          have hchR :
              (Nat.choose (j - 1 + r) (j - 1) : ℝ) * (Nat.choose (k - 1) (j - 1 + r) : ℝ) =
              (Nat.choose (k - 1) (j - 1) : ℝ) * (Nat.choose q r : ℝ) := by
            exact_mod_cast (mul_comm _ _).trans hch
          have hG : G r k = (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
              ((Nat.choose (k - 1) (j - 1 + r) : ℂ) * d k / (n : ℂ) ^ (q - r)) := by
            dsimp only [G]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjrk h),
              show k - 1 - (j - 1 + r) = q - r by omega]
          rw [hG]
          simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_inv, Complex.norm_natCast]
          have hpow_R : (n : ℝ) ^ r * (n : ℝ) ^ (q - r) = (n : ℝ) ^ q := by
            rw [← pow_add, show r + (q - r) = q by omega]
          calc (Nat.choose (j - 1 + r) (j - 1) : ℝ) * ((n : ℝ)⁻¹) ^ r *
                ((Nat.choose (k - 1) (j - 1 + r) : ℝ) * ‖d k‖ / (n : ℝ) ^ (q - r))
            _ = ((Nat.choose (j - 1 + r) (j - 1) : ℝ) *
                  (Nat.choose (k - 1) (j - 1 + r) : ℝ)) * ‖d k‖ /
                  ((n : ℝ) ^ r * (n : ℝ) ^ (q - r)) := by
                rw [inv_pow]
                field_simp [hn_pos.ne']
            _ = ((Nat.choose (k - 1) (j - 1) : ℝ) * (Nat.choose q r : ℝ)) * ‖d k‖ /
                  (n : ℝ) ^ q := by
                rw [hchR, hpow_R]
            _ = (Nat.choose (k - 1) (j - 1) : ℝ) * ‖d k‖ / (n : ℝ) ^ q *
                  (Nat.choose q r : ℝ) := by ring
        rw [hsum_eq, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hsum_bin : ∑ r ∈ Finset.range (q + 1), (Nat.choose q r : ℝ) = (2 : ℝ) ^ q := by
          exact_mod_cast Nat.sum_range_choose q
        have hchoose_le : (Nat.choose (k - 1) (j - 1) : ℝ) ≤ (2 : ℝ) ^ (j - 1 + q) := by
          have : k - 1 = j - 1 + q := by omega
          rw [this]
          exact_mod_cast choose_le_two_pow (j - 1 + q) (j - 1)
        have hdk_le : ‖d k‖ ≤ M * A ^ j * A ^ q := by
          have hkq : k = j + q := by omega
          have hbd := hd_bound (j + q)
          rw [pow_add] at hbd
          rw [hkq]
          exact hbd.trans (le_of_eq (by ring))
        rw [hsum_bin]
        calc (Nat.choose (k - 1) (j - 1) : ℝ) * ‖d k‖ / (n : ℝ) ^ q * (2 : ℝ) ^ q
          _ ≤ (2 : ℝ) ^ (j - 1 + q) * (M * A ^ j * A ^ q) / (n : ℝ) ^ q * (2 : ℝ) ^ q := by
              gcongr
          _ = M * A ^ j * (2 : ℝ) ^ (j - 1) * (4 * A / (n : ℝ)) ^ q := by
              rw [pow_add, div_pow, mul_pow]
              have h4 : (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by
                rw [← mul_pow]; norm_num
              rw [h4]; ring
      · have h0 : ∀ r : ℕ, ‖G r k‖ = 0 := fun r ↦ by
          have hnr : ¬ j + r ≤ k := by omega
          simp [G, hnr]
        simp [h0]
    have hmaj_sum : Summable (fun k : ℕ ↦
        if j ≤ k then M * A ^ j * (2 : ℝ) ^ (j - 1) * (4 * A / (n : ℝ)) ^ (k - j) else 0) := by
      rw [← summable_nat_add_iff j]
      have hgeom : Summable (fun q : ℕ ↦ M * A ^ j * (2 : ℝ) ^ (j - 1) * (4 * A / (n : ℝ)) ^ q) :=
        (summable_geometric_of_lt_one (by positivity) h4An).mul_left _
      refine hgeom.congr fun q ↦ ?_
      simp
    have hcol : Summable (fun k : ℕ ↦ ∑' r : ℕ, ‖G r k‖) :=
      hmaj_sum.of_nonneg_of_le (fun k ↦ tsum_nonneg fun r ↦ norm_nonneg _) hrow_le
    have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖G p.2 p.1‖) :=
      (summable_prod_of_nonneg (fun p ↦ norm_nonneg (G p.2 p.1))).mpr ⟨hrow, hcol⟩
    have hunc : Summable (Function.uncurry G) := hprod_norm.prod_symm.of_norm
    have heval_k : ∀ k : ℕ, ∑' r : ℕ, G r k = if k = j then d j else 0 := fun k ↦ by
      by_cases hjk : j ≤ k
      · set q : ℕ := k - j
        have hsum_eq : ∑' r : ℕ, G r k = ∑ r ∈ Finset.range (q + 1), G r k := by
          refine tsum_eq_sum fun r hr ↦ ?_
          have hrgt : ¬ j + r ≤ k := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [G, hrgt]
        have hterm : ∀ r ∈ Finset.range (q + 1), G r k =
            ((Nat.choose (k - 1) (j - 1) : ℂ) * d k / (n : ℂ) ^ q) *
              ((-1 : ℂ) ^ r * (Nat.choose q r : ℂ)) := fun r hr ↦ by
          have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hjrk : j + r ≤ k := by omega
          have hch : Nat.choose (k - 1) (j - 1 + r) * Nat.choose (j - 1 + r) (j - 1) =
              Nat.choose (k - 1) (j - 1) * Nat.choose q r := by
            have h := Nat.choose_mul (n := k - 1) (k := j - 1 + r) (s := j - 1)
              (Nat.le_add_right (j - 1) r)
            rw [show k - 1 - (j - 1) = q by omega, show j - 1 + r - (j - 1) = r by omega] at h
            exact h
          have hchC :
              (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (Nat.choose (k - 1) (j - 1 + r) : ℂ) =
              (Nat.choose (k - 1) (j - 1) : ℂ) * (Nat.choose q r : ℂ) := by
            exact_mod_cast (mul_comm _ _).trans hch
          dsimp only [G]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjrk h),
            show k - 1 - (j - 1 + r) = q - r by omega, neg_pow, inv_pow]
          have hpow : (n : ℂ) ^ r * (n : ℂ) ^ (q - r) = (n : ℂ) ^ q := by
            rw [← pow_add, show r + (q - r) = q by omega]
          calc (Nat.choose (j - 1 + r) (j - 1) : ℂ) * ((-1 : ℂ) ^ r * ((n : ℂ) ^ r)⁻¹) *
                ((Nat.choose (k - 1) (j - 1 + r) : ℂ) * d k / (n : ℂ) ^ (q - r))
            _ = ((Nat.choose (j - 1 + r) (j - 1) : ℂ) * (Nat.choose (k - 1) (j - 1 + r) : ℂ)) *
                  d k * (-1 : ℂ) ^ r / ((n : ℂ) ^ r * (n : ℂ) ^ (q - r)) := by
                field_simp [pow_ne_zero r hn0, pow_ne_zero (q - r) hn0]
            _ = (Nat.choose (k - 1) (j - 1) : ℂ) * d k / (n : ℂ) ^ q *
                  ((-1 : ℂ) ^ r * (Nat.choose q r : ℂ)) := by
                rw [hchC, hpow]; ring
        have halt : (∑ r ∈ Finset.range (q + 1), (-1 : ℂ) ^ r * (Nat.choose q r : ℂ)) =
            if q = 0 then 1 else 0 := by
          have hInt := congrArg (Int.cast (R := ℂ)) (Int.alternating_sum_range_choose (n := q))
          simpa using hInt
        rw [hsum_eq, Finset.sum_congr rfl hterm, ← Finset.mul_sum, halt]
        by_cases hkj : k = j
        · have hq0 : q = 0 := by omega
          subst hkj
          simp [hq0]
        · have hq0 : q ≠ 0 := by omega
          simp [hq0, hkj]
      · have h0 : ∀ r : ℕ, G r k = 0 := fun r ↦ by
          have hnr : ¬ j + r ≤ k := by omega
          simp [G, hnr]
        have hkj : k ≠ j := by omega
        simp [h0, hkj]
    have hd_comm : d j = ∑' r : ℕ, ∑' k : ℕ, G r k := by
      rw [← hunc.tsum_comm]
      calc d j
        _ = ∑' k : ℕ, (if k = j then d j else 0) := (tsum_ite_eq j (fun _ ↦ d j)).symm
        _ = ∑' k : ℕ, ∑' r : ℕ, G r k := by congr 1 with k; exact (heval_k k).symm
    rw [hd_comm]
    congr 1 with r
    dsimp only [a, G]
    rw [← tsum_mul_left]
    congr 1 with k
    have hidx : (j - 1 + r) + 1 = j + r := by omega
    rw [hidx]
    split_ifs <;> simp
  let J₀ : ℕ := max (2 * n) (max 2 p)
  let s : Set ℝ := (fun k : ℕ ↦ ‖d k‖) '' Set.Ici J₀
  have hs_ne : s.Nonempty := ⟨‖d J₀‖, J₀, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hs_bdd : BddAbove s := ⟨M, by rintro _ ⟨k, _, rfl⟩; exact hd_le_M k⟩
  let S : ℝ := sSup s
  have hS_nn : 0 ≤ S :=
    (norm_nonneg (d J₀)).trans (le_csSup hs_bdd ⟨J₀, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hd_half : ∀ j : ℕ, J₀ ≤ j → ‖d j‖ ≤ (1 / 2 : ℝ) * S := by
    intro j hj
    have hj_mp : max 2 p ≤ j := le_trans (le_max_right _ _) hj
    have hj_2n : 2 * n ≤ j := le_trans (le_max_left _ _) hj
    have hj1 : 1 ≤ j := by omega
    have hterm_eq : ∀ r : ℕ, (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
          a (j - 1 + r) =
        (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
          ((n : ℂ) ^ (j + r) / (∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℂ)) * d (j + r)) :=
      fun r ↦ by
        have hm : max 2 p ≤ (j - 1 + r) + 1 := by omega
        rw [ha_eq (j - 1 + r) hm, show (j - 1 + r) + 1 = j + r by omega]
    have hterm_norm : ∀ r : ℕ,
        ‖(Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r * a (j - 1 + r)‖ ≤
          ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) * S *
            (1 / (r.factorial : ℝ)) := fun r ↦ by
      rw [hterm_eq r]
      have hpow_norm : ‖(-((n : ℂ)⁻¹)) ^ r * (n : ℂ) ^ (j + r)‖ = (n : ℝ) ^ j := by
        rw [neg_pow, inv_pow, pow_add (n : ℂ) j r]
        have : (-1 : ℂ) ^ r * ((n : ℂ) ^ r)⁻¹ * ((n : ℂ) ^ j * (n : ℂ) ^ r) =
            (-1 : ℂ) ^ r * (n : ℂ) ^ j := by
          field_simp [pow_ne_zero r hn0]
        rw [this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast]
      have hprod_norm : ‖∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℂ)‖ =
          ∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℝ) := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun i _ ↦ Complex.norm_natCast _
      have hd_S : ‖d (j + r)‖ ≤ S :=
        le_csSup hs_bdd ⟨j + r, Set.mem_Ici.mpr (le_trans hj (Nat.le_add_right j r)), rfl⟩
      have hprod_split : ∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℝ) =
          (∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) *
            ∏ i ∈ Finset.range r, ((n + j + i : ℕ) : ℝ) := by
        rw [Finset.prod_range_add]
        refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
        exact_mod_cast (by omega : n + (j + i) = n + j + i)
      have hch_le : (Nat.choose (j - 1 + r) (j - 1) : ℝ) * (r.factorial : ℝ) ≤
          ∏ i ∈ Finset.range r, ((n + j + i : ℕ) : ℝ) := by
        exact_mod_cast choose_add_sub_one_mul_factorial_le_prod n hj1 r
      have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hprod_r_pos : 0 < ∏ i ∈ Finset.range r, ((n + j + i : ℕ) : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by omega)
      have hprod_j_pos : 0 < ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by omega)
      have hratio_le : (Nat.choose (j - 1 + r) (j - 1) : ℝ) /
            (∏ i ∈ Finset.range r, ((n + j + i : ℕ) : ℝ)) ≤ 1 / (r.factorial : ℝ) := by
        rw [div_le_div_iff₀ hprod_r_pos hr_fac_pos, one_mul]
        exact hch_le
      calc ‖(Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
              ((n : ℂ) ^ (j + r) / (∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℂ)) * d (j + r))‖
        _ = (Nat.choose (j - 1 + r) (j - 1) : ℝ) *
              (‖(-((n : ℂ)⁻¹)) ^ r * (n : ℂ) ^ (j + r)‖ /
                ‖∏ i ∈ Finset.range (j + r), ((n + i : ℕ) : ℂ)‖) * ‖d (j + r)‖ := by
            simp only [norm_mul, norm_div, Complex.norm_natCast]
            ring
        _ = ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) *
              ((Nat.choose (j - 1 + r) (j - 1) : ℝ) /
                (∏ i ∈ Finset.range r, ((n + j + i : ℕ) : ℝ))) * ‖d (j + r)‖ := by
            rw [hpow_norm, hprod_norm, hprod_split]
            field_simp [hprod_j_pos.ne', hprod_r_pos.ne']
        _ ≤ ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) *
              (1 / (r.factorial : ℝ)) * S := by
            gcongr
        _ = ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) * S *
              (1 / (r.factorial : ℝ)) := by ring
    have hexp_sum : Summable (fun r : ℕ ↦ (1 : ℝ) / (r.factorial : ℝ)) := by
      simpa using Real.summable_pow_div_factorial (1 : ℝ)
    have hexp_tsum : (∑' r : ℕ, (1 : ℝ) / (r.factorial : ℝ)) = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simp
    have hmaj : Summable (fun r : ℕ ↦
        ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) * S *
          (1 / (r.factorial : ℝ))) :=
      hexp_sum.mul_left _
    have hnorm_sum : Summable (fun r : ℕ ↦
        ‖(Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r * a (j - 1 + r)‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
    rw [hd_inv j hj_mp]
    calc ‖∑' r : ℕ, (Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r * a (j - 1 + r)‖
      _ ≤ ∑' r : ℕ, ‖(Nat.choose (j - 1 + r) (j - 1) : ℂ) * (-((n : ℂ)⁻¹)) ^ r *
            a (j - 1 + r)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' r : ℕ, ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ)) * S *
            (1 / (r.factorial : ℝ)) := hnorm_sum.tsum_le_tsum hterm_norm hmaj
      _ = (Real.exp 1 * ((n : ℝ) ^ j / ∏ i ∈ Finset.range j, ((n + i : ℕ) : ℝ))) * S := by
          rw [tsum_mul_left, hexp_tsum]; ring
      _ ≤ (1 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right (prod_ratio_le_half hn hj_2n) hS_nn
  have hS_le : S ≤ (1 / 2 : ℝ) * S :=
    csSup_le hs_ne (by rintro _ ⟨j, hj, rfl⟩; exact hd_half j hj)
  have hS0 : S = 0 := by linarith
  intro k hk
  have hdk_norm : ‖d k‖ = 0 :=
    le_antisymm ((le_csSup hs_bdd ⟨k, hk, rfl⟩).trans hS0.le) (norm_nonneg _)
  have hdk : d k = 0 := norm_eq_zero.mp hdk_norm
  have hkf0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (mul_eq_zero.mp hdk).resolve_left hkf0

/-- If `iteratedDeriv p (starOperator n f)` and `iteratedDeriv p f` agree on
`Metric.closedBall 0 r` (`0 < r < 1 / A`, `n ≥ 4`), then `f` agrees on `Metric.ball 0 R` with a
polynomial of degree at most `max 1 (p - 1)`. -/
theorem exists_poly_deg_le_of_iteratedDeriv_starOperator_eq {R M A r : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M)
    (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 0 < r) (hrA : r < 1 / A) {n : ℕ} (hn : 4 ≤ n) (p : ℕ)
    (heq : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      iteratedDeriv p (starOperator n f) z = iteratedDeriv p f z) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ max 1 (p - 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have h1AR : 1 / A ≤ R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_le_iff₀ hA_pos]; linarith
  have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) :=
    differentiableOn_starOperator hA_pos hA.2 hc hn
  have hdiff_f : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / A)) :=
    hf.mono (Metric.ball_subset_ball h1AR)
  have hanal_star : AnalyticOnNhd ℂ (iteratedDeriv p (starOperator n f))
      (Metric.ball (0 : ℂ) (1 / A)) :=
    (differentiableOn_iteratedDeriv_ball hdiff_star p).analyticOnNhd Metric.isOpen_ball
  have hanal_f : AnalyticOnNhd ℂ (iteratedDeriv p f) (Metric.ball (0 : ℂ) (1 / A)) :=
    (differentiableOn_iteratedDeriv_ball hdiff_f p).analyticOnNhd Metric.isOpen_ball
  have hev_p : iteratedDeriv p (starOperator n f) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv p f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    exact heq z (Metric.ball_subset_closedBall hz)
  have heq_ball : Set.EqOn (iteratedDeriv p (starOperator n f)) (iteratedDeriv p f)
      (Metric.ball (0 : ℂ) (1 / A)) :=
    hanal_star.eqOn_of_preconnected_of_eventuallyEq hanal_f
      (convex_ball (0 : ℂ) (1 / A)).isPreconnected
      (Metric.mem_ball_self (lt_trans hr hrA)) hev_p
  have hev_nhds : iteratedDeriv p (starOperator n f) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv p f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_trans hr hrA)] with z hz
    exact heq_ball hz
  have hcoeff_eq : ∀ j : ℕ, max 2 p ≤ j → taylorCoeff (starOperator n f) j = taylorCoeff f j := by
    intro j hj
    have hpj : p ≤ j := le_trans (le_max_right _ _) hj
    have hadd : iteratedDeriv j (starOperator n f) 0 = iteratedDeriv j f 0 := by
      rw [show j = (j - p) + p by omega, iteratedDeriv_add_eq, iteratedDeriv_add_eq]
      exact hev_nhds.iteratedDeriv_eq (j - p)
    simp only [taylorCoeff_def, hadd]
  let J₀ : ℕ := max (2 * n) (max 2 p)
  have hzero_large := taylorCoeff_eq_zero_large_of_fixed hM hA_pos hA.2 hc hn p hcoeff_eq
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range J₀, Polynomial.monomial k (taylorCoeff f k)
  have hP_coeff : ∀ k : ℕ, P.coeff k = taylorCoeff f k := fun k ↦ by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k < J₀
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
    · have hk_ge : J₀ ≤ k := not_lt.mp hk
      rw [Finset.sum_eq_zero fun i hi ↦ ?_, (hzero_large k hk_ge).symm]
      have hij : i ≠ k := by have := Finset.mem_range.mp hi; omega
      simp [hij]
  have hfP : ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := by
    intro z hz
    have heval_sum : P.eval z =
        ∑ k ∈ Finset.range J₀, (Polynomial.monomial k (taylorCoeff f k)).eval z :=
      map_sum (Polynomial.evalRingHom z) _ _
    rw [← Complex.taylorSeries_eq_on_ball' hz hf, tsum_eq_sum (s := Finset.range J₀)]
    · rw [heval_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [taylorCoeff_def, Polynomial.eval_monomial]
    · intro k hk
      have hk_ge : J₀ ≤ k := by simpa [Finset.mem_range] using hk
      rw [← taylorCoeff_def, hzero_large k hk_ge, zero_mul]
  refine ⟨P, ?_, hfP⟩
  by_contra hdeg_gt
  have hdeg_lt := Nat.lt_of_not_ge hdeg_gt
  have hN2 : 2 ≤ P.natDegree := by
    have h1 : 1 < P.natDegree := lt_of_le_of_lt (le_max_left 1 (p - 1)) hdeg_lt
    omega
  have hNp : p ≤ P.natDegree := by
    have h2 : p - 1 < P.natDegree := lt_of_le_of_lt (le_max_right 1 (p - 1)) hdeg_lt
    omega
  have hN_ge : max 2 p ≤ P.natDegree := max_le hN2 hNp
  set N : ℕ := P.natDegree
  have hN1 : 1 ≤ N := by omega
  have hn1 : 1 ≤ n := by omega
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega)
  have hcN_ne : taylorCoeff f N ≠ 0 := by
    rw [← hP_coeff N]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hstar_N : taylorCoeff (starOperator n f) N =
      taylorCoeff f N * (momentPoly n N).coeff N := by
    rw [taylorCoeff_starOperator hA_pos hA.2 hc hn, tsum_eq_single N]
    intro k hk
    rcases lt_or_gt_of_ne hk with hkN | hNk
    · have hdeg_lt : (momentPoly n k).natDegree < N := by
        rw [natDegree_momentPoly hn1 k]; exact hkN
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · have hfk : taylorCoeff f k = 0 := by
        rw [← hP_coeff k]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hNk
      rw [hfk, zero_mul]
  have hcoeff_one : (momentPoly n N).coeff N = 1 := by
    have hmul := (hcoeff_eq N hN_ge).symm.trans hstar_N
    exact mul_left_cancel₀ hcN_ne (by simpa using hmul.symm)
  rw [momentPoly_coeff hn1 hN1 N, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hN1, le_rfl⟩ h),
    Nat.choose_self, Nat.cast_one, mul_one] at hcoeff_one
  have hprod_cast : (Nat.choose (n + N - 1) N : ℂ) * (N.factorial : ℂ) =
      ∏ i ∈ Finset.range N, ((n + i : ℕ) : ℂ) := by
    exact_mod_cast choose_add_sub_one_mul_factorial hn1 N
  have hprod_eqC : ((∏ i ∈ Finset.range N, (n + i) : ℕ) : ℂ) = ((n ^ N : ℕ) : ℂ) := by
    have hpow0 : (n : ℂ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega))
    have hnum : (Nat.choose (n + N - 1) N : ℂ) * (N.factorial : ℂ) = (n : ℂ) ^ N := by
      exact (div_eq_one_iff_eq hpow0).mp hcoeff_one
    rw [Nat.cast_prod, hprod_cast.symm, hnum, Nat.cast_pow]
  have hprod_eq : ∏ i ∈ Finset.range N, (n + i) = n ^ N := Nat.cast_injective hprod_eqC
  have hprod_gt : n ^ N < ∏ i ∈ Finset.range N, (n + i) := by
    have hsplit : ∏ i ∈ Finset.range N, (n + i) =
        n * (n + 1) * ∏ i ∈ Finset.range (N - 2), (n + 2 + i) := by
      conv_lhs => rw [show N = 2 + (N - 2) by omega, Finset.prod_range_add]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
      rw [Finset.prod_congr rfl fun i _ ↦ (by omega : n + (2 + i) = n + 2 + i)]
    have htail_ge : n ^ (N - 2) ≤ ∏ i ∈ Finset.range (N - 2), (n + 2 + i) := by
      calc n ^ (N - 2)
        _ = ∏ _i ∈ Finset.range (N - 2), n := by simp
        _ ≤ ∏ i ∈ Finset.range (N - 2), (n + 2 + i) :=
            Finset.prod_le_prod fun _ _ ↦ by omega
    have hpowN : n ^ N = n * n * n ^ (N - 2) := by
      rw [← pow_two, ← pow_add, show 2 + (N - 2) = N by omega]
    have hstrict : n * n < n * (n + 1) := by nlinarith
    have hpow_pos : 0 < n ^ (N - 2) := pow_pos (by omega) _
    calc n ^ N
      _ = (n * n) * n ^ (N - 2) := hpowN
      _ < (n * (n + 1)) * n ^ (N - 2) := Nat.mul_lt_mul_of_pos_right hstrict hpow_pos
      _ ≤ (n * (n + 1)) * ∏ i ∈ Finset.range (N - 2), (n + 2 + i) :=
          Nat.mul_le_mul_left _ htail_ge
      _ = ∏ i ∈ Finset.range N, (n + i) := hsplit.symm
  exact (ne_of_lt hprod_gt) hprod_eq.symm

/-! ### Strict Positivity of `diskNorm` Modulo Low-Degree Polynomials -/

/-- If `f` is analytic on `Metric.ball 0 R` with Taylor coefficient bounds
`‖taylorCoeff f k‖ ≤ M * A ^ k / k!`, `1 ≤ r < 1 / A`, `n ≥ 4`, and `f` does not agree on
`Metric.ball 0 R` with any polynomial of degree at most `max 1 (p - 1)`, then
`0 < diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z)`. -/
theorem diskNorm_iteratedDeriv_starOperator_sub_pos {R M A r : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r < 1 / A) {n : ℕ} (hn : 4 ≤ n) (p : ℕ)
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ max 1 (p - 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    0 < diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have h1AR : 1 / A ≤ R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_le_iff₀ hA_pos]; linarith
  have hdiff_star := differentiableOn_iteratedDeriv_ball
    (differentiableOn_starOperator hA_pos hA.2 hc hn) p
  have hdiff_f := differentiableOn_iteratedDeriv_ball (hf.mono (Metric.ball_subset_ball h1AR)) p
  have hcont : ContinuousOn (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z)
      (Metric.closedBall (0 : ℂ) r) :=
    (hdiff_star.sub hdiff_f).continuousOn.mono (Metric.closedBall_subset_ball hrA)
  by_contra hle
  have hd0 :
      diskNorm r (fun z ↦ iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z) = 0 :=
    le_antisymm (not_lt.mp hle) (diskNorm_nonneg r _)
  have heq : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      iteratedDeriv p (starOperator n f) z = iteratedDeriv p f z := fun z hz ↦
    sub_eq_zero.mp (eqOn_zero_closedBall_of_diskNorm_eq_zero hcont hd0 hz)
  exact hnot (exists_poly_deg_le_of_iteratedDeriv_starOperator_eq
    hR hf hM hA hc (by linarith) hrA hn p heq)

/-! ### Counterexample to Theorem 3(ii) at `p = 1`, `f(z) = z` -/

/-- At `p = 1`, the function `f(z) = z` satisfies every hypothesis of Theorem 3(ii) in Gal–Gupta
(with `R = 5`, `A = 1/3`, `M = 3`, `r = 1`, `r₁ = 3/2`, and `f` not a polynomial of degree `≤ 0`),
yet `[L_n^*(f)]'(z) - f'(z) = 0` identically for every `n ≥ 1`, refuting any `c / n` lower
bound. -/
theorem theorem_3_ii_counterexample :
    let f : ℂ → ℂ := fun z ↦ z
    let R : ℝ := 5
    let A : ℝ := 1 / 3
    let M : ℝ := 3
    let r : ℝ := 1
    let r₁ : ℝ := 3 / 2
    2 < R ∧ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) ∧ 0 < M ∧ A ∈ Set.Ioo (1 / R) 1 ∧
      (∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ)) ∧
      1 ≤ r ∧ r < r₁ ∧ r₁ + 1 < 1 / A ∧
      (¬ ∃ P : Polynomial ℂ, P.natDegree ≤ 1 - 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) ∧
      (∀ n : ℕ, 1 ≤ n →
        diskNorm r (fun z ↦ iteratedDeriv 1 (starOperator n f) z - iteratedDeriv 1 f z) = 0) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, r + 2 < (n : ℝ) →
        c / (n : ℝ) ≤
          diskNorm r (fun z ↦ iteratedDeriv 1 (starOperator n f) z - iteratedDeriv 1 f z)) := by
  intro f R A M r r₁
  have hstar_id : ∀ n : ℕ, ∀ z : ℂ, starOperator n f z = z := fun n z ↦ by
    simpa [f] using starOperator_eq_eval_of_eqOn_poly_deg_le_one (R := R) (f := f) (by norm_num)
      (P := Polynomial.X) Polynomial.natDegree_X_le (fun _ _ ↦ by simp [f]) n z
  have hdisk0 : ∀ n : ℕ,
      diskNorm r (fun z ↦ iteratedDeriv 1 (starOperator n f) z - iteratedDeriv 1 f z) = 0 := by
    intro n
    have hfun : (fun z ↦ iteratedDeriv 1 (starOperator n f) z - iteratedDeriv 1 f z) = 0 := by
      ext z
      have hfun_star : starOperator n f = f := funext (hstar_id n)
      simp [hfun_star]
    rw [hfun]
    exact le_antisymm (diskNorm_le_of_forall_mem le_rfl fun _ _ ↦ by simp) (diskNorm_nonneg r _)
  refine ⟨by norm_num, differentiable_id.differentiableOn, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · simp only [taylorCoeff_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
        one_mul, pow_zero, mul_one, div_one, norm_zero, f]
      norm_num
    · rw [taylorCoeff_def, iteratedDeriv_one]
      have hd1 : deriv f 0 = 1 := by simp [f]
      rw [hd1]
      norm_num [M, A]
    · have hid2 : iteratedDeriv (k + 2) f = 0 := by
        rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ']
        have hderiv : deriv f = fun _ : ℂ ↦ (1 : ℂ) := by ext z; simp [f]
        rw [hderiv]
        ext z
        simp [iteratedDeriv_const]
      simp only [taylorCoeff_def, hid2, Pi.zero_apply, mul_zero, norm_zero]
      positivity
  · rintro ⟨P, hdeg, heq⟩
    have hC : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (by simpa using hdeg)
    have h0 := heq 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < R))
    have h1 := heq 1 (by simp [Metric.mem_ball, dist_zero_right, R])
    rw [hC, Polynomial.eval_C] at h0 h1
    have h01 : (0 : ℂ) = 1 := h0.trans h1.symm
    norm_num at h01
  · intro n _
    exact hdisk0 n
  · rintro ⟨c, hc0, hc_lb⟩
    have h4 := hc_lb 4 (by norm_num [r])
    rw [hdisk0 4] at h4
    linarith

end Papers.arxiv_1506_07010
