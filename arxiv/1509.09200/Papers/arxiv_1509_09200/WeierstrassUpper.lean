module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Quantitative Weierstrass Polynomial Approximation of the Positive Part

Positive-part function $x_+ = \max(x, 0)$, polynomial coefficient height and $\ell^1$ norm, and
sharp uniform polynomial approximation of $x_+$ on $[-1, 1]$ at exponent $\varepsilon^{-1}$ via
even Chebyshev expansions, formalizing the constructive bound of Appendix D (`\label{Weier}`) of
Sean Prendiville, *Four variants of the Fourier-analytic transference principle*
(`arXiv:1509.09200v1`), strictly inside `namespace Papers.arxiv_1509_09200`.

## Main declarations

- `Papers.arxiv_1509_09200.posPart`: the positive part $\max(x, 0)$ of a real number $x$,
  satisfying `posPart_eq_half_add_abs` ($x_+ = (x + |x|) / 2$).
- `Papers.arxiv_1509_09200.polyHeight`: the $\ell^\infty$ coefficient height $\max_i |P_i|$ of
  a real polynomial $P$.
- `Papers.arxiv_1509_09200.l1CoeffNorm`: the $\ell^1$ coefficient norm $\sum_i |P_i|$ of a real
  polynomial $P$, satisfying subadditivity (`l1CoeffNorm_add_le`) and submultiplicativity
  (`l1CoeffNorm_mul_le`).
- `Papers.arxiv_1509_09200.exists_posPart_approx`: quantitative uniform approximation of
  `posPart` on $[-1, 1]$ within $\varepsilon \in (0, 1)$ by a real polynomial of degree at most
  $C \varepsilon^{-1}$ and height and $\ell^1$ coefficient norm at most $\exp(C \varepsilon^{-1})$.

## Source correspondence

- `BoundedApproximation.tex` (`arXiv:1509.09200v1`), Appendix D
  (`\label{Weier}`, lines 1194--1235): `posPart`, `polyHeight`, `l1CoeffNorm`, and repaired
  approximation theorem `exists_posPart_approx`.
-/

public section

namespace Papers.arxiv_1509_09200

open Polynomial

/-! ### Positive part function -/

/-- The positive part $\max(x, 0)$ of a real number $x$. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional equality for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

@[simp] theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  rw [posPart_def]; exact le_max_right x 0

@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := by rw [posPart_def]; exact max_self 0

theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by
  rw [posPart_def]; exact max_eq_left hx

theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by
  rw [posPart_def]; exact max_eq_right hx

/-- The positive part satisfies $x_+ = (x + |x|) / 2$ for every $x \in \mathbb{R}$. -/
theorem posPart_eq_half_add_abs (x : ℝ) : posPart x = (x + |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_of_nonneg hx, abs_of_nonneg hx]; ring
  · rw [posPart_of_nonpos hx, abs_of_nonpos hx]; ring

/-- Symmetrizing the positive part gives $x_+ + (-x)_+ = |x|$. -/
theorem posPart_add_posPart_neg (x : ℝ) : posPart x + posPart (-x) = |x| := by
  rw [posPart_eq_half_add_abs, posPart_eq_half_add_abs, abs_neg]; ring

/-! ### Polynomial height and $\ell^1$ coefficient norm -/

/-- The height $\max_{0 \le i \le \deg P} |P_i|$ of a real polynomial $P$. -/
noncomputable def polyHeight (P : Polynomial ℝ) : ℝ :=
  (Finset.range (P.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun i ↦ |P.coeff i|)

/-- Definitional equality for `polyHeight`. -/
theorem polyHeight_def (P : Polynomial ℝ) : polyHeight P =
    (Finset.range (P.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun i ↦ |P.coeff i|) := by
  rfl

@[simp, grind =] theorem polyHeight_zero : polyHeight (0 : Polynomial ℝ) = 0 := by
  simp [polyHeight_def]

@[simp] theorem polyHeight_nonneg (P : Polynomial ℝ) : 0 ≤ polyHeight P := by
  rw [polyHeight_def]
  exact (abs_nonneg (P.coeff 0)).trans <|
    Finset.le_sup' (fun i ↦ |P.coeff i|) (Finset.mem_range.mpr (Nat.zero_lt_succ _))

/-- Every coefficient of $P$ is bounded in absolute value by `polyHeight P`. -/
theorem abs_coeff_le_polyHeight (P : Polynomial ℝ) (i : ℕ) : |P.coeff i| ≤ polyHeight P := by
  rcases le_or_gt i P.natDegree with hi | hi
  · rw [polyHeight_def]
    exact Finset.le_sup' (fun j ↦ |P.coeff j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [P.coeff_eq_zero_of_natDegree_lt hi, abs_zero]; exact polyHeight_nonneg P

/-- `polyHeight P ≤ M` holds if and only if every coefficient satisfies $|P_i| \le M$. -/
theorem polyHeight_le_iff {P : Polynomial ℝ} {M : ℝ} :
    polyHeight P ≤ M ↔ ∀ i : ℕ, |P.coeff i| ≤ M := by
  rw [polyHeight_def]
  refine ⟨fun h i ↦ (abs_coeff_le_polyHeight P i).trans ?_,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
  simpa [polyHeight_def] using h

/-- The $\ell^1$ norm $\sum_{i \in \mathrm{supp}(P)} |P_i|$ of the coefficients of $P$. -/
noncomputable def l1CoeffNorm (P : Polynomial ℝ) : ℝ := ∑ i ∈ P.support, |P.coeff i|

/-- Definitional equality for `l1CoeffNorm`. -/
theorem l1CoeffNorm_def (P : Polynomial ℝ) :
    l1CoeffNorm P = ∑ i ∈ P.support, |P.coeff i| := by
  rfl

@[simp, grind =] theorem l1CoeffNorm_zero : l1CoeffNorm (0 : Polynomial ℝ) = 0 := by
  simp [l1CoeffNorm_def]

@[simp] theorem l1CoeffNorm_nonneg (P : Polynomial ℝ) : 0 ≤ l1CoeffNorm P := by
  rw [l1CoeffNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^\infty$ coefficient height is bounded above by the $\ell^1$ coefficient norm. -/
theorem polyHeight_le_l1CoeffNorm (P : Polynomial ℝ) : polyHeight P ≤ l1CoeffNorm P := by
  rw [polyHeight_le_iff]; intro i
  by_cases hi : i ∈ P.support
  · rw [l1CoeffNorm_def]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (P.coeff j)) hi
  · rw [notMem_support_iff.mp hi, abs_zero]; exact l1CoeffNorm_nonneg P

private lemma sum_abs_coeff_of_support_subset (P : Polynomial ℝ) {s : Finset ℕ}
    (hs : P.support ⊆ s) : ∑ i ∈ s, |P.coeff i| = l1CoeffNorm P := by
  rw [l1CoeffNorm_def]
  exact (Finset.sum_subset hs fun i _ hi ↦ by rw [notMem_support_iff.mp hi, abs_zero]).symm

/-- Triangle inequality for the $\ell^1$ coefficient norm of real polynomials. -/
theorem l1CoeffNorm_add_le (P Q : Polynomial ℝ) :
    l1CoeffNorm (P + Q) ≤ l1CoeffNorm P + l1CoeffNorm Q := by
  classical
  rw [← sum_abs_coeff_of_support_subset (P + Q) Polynomial.support_add,
    ← sum_abs_coeff_of_support_subset P Finset.subset_union_left,
    ← sum_abs_coeff_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by rw [coeff_add]; exact abs_add_le _ _

@[simp, grind =] theorem l1CoeffNorm_neg (P : Polynomial ℝ) : l1CoeffNorm (-P) = l1CoeffNorm P := by
  simp [l1CoeffNorm_def]

theorem l1CoeffNorm_sub_le (P Q : Polynomial ℝ) :
    l1CoeffNorm (P - Q) ≤ l1CoeffNorm P + l1CoeffNorm Q := by
  simpa only [sub_eq_add_neg, l1CoeffNorm_neg] using l1CoeffNorm_add_le P (-Q)

private lemma l1CoeffNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    l1CoeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1CoeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1CoeffNorm_add_le _ _).trans (by gcongr)

@[simp, grind =] theorem l1CoeffNorm_monomial (n : ℕ) (a : ℝ) :
    l1CoeffNorm (monomial n a) = |a| := by
  by_cases ha : a = 0 <;> simp [l1CoeffNorm_def, ha, support_monomial]

/-- Submultiplicativity of the $\ell^1$ coefficient norm on real polynomials. -/
theorem l1CoeffNorm_mul_le (P Q : Polynomial ℝ) :
    l1CoeffNorm (P * Q) ≤ l1CoeffNorm P * l1CoeffNorm Q := by
  conv_lhs => rw [P.as_sum_support, Q.as_sum_support, Finset.sum_mul]
  refine (l1CoeffNorm_finset_sum_le _ _).trans ?_
  calc
    (∑ i ∈ P.support,
        l1CoeffNorm (monomial i (P.coeff i) * ∑ j ∈ Q.support, monomial j (Q.coeff j)))
      ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          l1CoeffNorm (monomial i (P.coeff i) * monomial j (Q.coeff j)) :=
      Finset.sum_le_sum fun i _ ↦ by rw [Finset.mul_sum]; exact l1CoeffNorm_finset_sum_le _ _
    _ = l1CoeffNorm P * l1CoeffNorm Q := by
      rw [l1CoeffNorm_def, l1CoeffNorm_def, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [monomial_mul_monomial, l1CoeffNorm_monomial, abs_mul]

@[simp, grind =] theorem l1CoeffNorm_smul (c : ℝ) (P : Polynomial ℝ) :
    l1CoeffNorm (c • P) = |c| * l1CoeffNorm P := by
  rw [← sum_abs_coeff_of_support_subset (c • P) (support_smul c P), l1CoeffNorm_def, Finset.mul_sum]
  simp [abs_mul]

@[simp, grind =] theorem l1CoeffNorm_X : l1CoeffNorm (X : Polynomial ℝ) = 1 := by
  rw [← monomial_one_one_eq_X, l1CoeffNorm_monomial, abs_one]

@[simp, grind =] theorem l1CoeffNorm_C (a : ℝ) : l1CoeffNorm (C a) = |a| := by
  rw [← monomial_zero_left, l1CoeffNorm_monomial]

@[simp, grind =] theorem l1CoeffNorm_one : l1CoeffNorm (1 : Polynomial ℝ) = 1 := by
  rw [← C_1, l1CoeffNorm_C, abs_one]

/-- The $\ell^1$ coefficient norm of $P$ is at most $(\deg P + 1)$ times its height. -/
theorem l1CoeffNorm_le_mul_polyHeight (P : Polynomial ℝ) :
    l1CoeffNorm P ≤ (P.natDegree + 1 : ℝ) * polyHeight P := by
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
  rw [← sum_abs_coeff_of_support_subset P hsub]
  exact (Finset.sum_le_sum fun i _ ↦ abs_coeff_le_polyHeight P i).trans_eq
    (by simp [Nat.cast_add])

/-! ### Fourier-Chebyshev polynomial approximation of `posPart` -/

private lemma chebyshev_l1CoeffNorm_pair (n : ℕ) :
    l1CoeffNorm (Chebyshev.T ℝ n) ≤ 3 ^ n ∧
      l1CoeffNorm (Chebyshev.T ℝ (n + 1 : ℕ)) ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
      (2 : ℝ) • X * Chebyshev.T ℝ (n + 1 : ℕ) - Chebyshev.T ℝ n by simp [two_smul, two_mul]]
    calc
      l1CoeffNorm ((2 : ℝ) • X * Chebyshev.T ℝ (n + 1 : ℕ) - Chebyshev.T ℝ n)
        ≤ l1CoeffNorm ((2 : ℝ) • X * Chebyshev.T ℝ (n + 1 : ℕ)) +
            l1CoeffNorm (Chebyshev.T ℝ n) := l1CoeffNorm_sub_le _ _
      _ ≤ 2 * l1CoeffNorm (Chebyshev.T ℝ (n + 1 : ℕ)) + l1CoeffNorm (Chebyshev.T ℝ n) := by
        gcongr; exact (l1CoeffNorm_mul_le _ _).trans_eq (by simp)
      _ ≤ 2 * 3 ^ (n + 1) + 3 ^ n := by gcongr; exacts [ih.2, ih.1]
      _ ≤ 3 ^ (n + 2) := by ring_nf; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]

private lemma chebyshev_l1CoeffNorm_le (n : ℕ) : l1CoeffNorm (Chebyshev.T ℝ n) ≤ 3 ^ n :=
  (chebyshev_l1CoeffNorm_pair n).1

private lemma chebyshev_even_eval_sin (k : ℕ) (θ : ℝ) :
    (-1 : ℝ) ^ k * (Chebyshev.T ℝ (2 * (k : ℕ))).eval (Real.sin θ) = Real.cos (2 * k * θ) := by
  rw [← Real.cos_pi_div_two_sub θ, Chebyshev.T_real_cos]
  rw [show (2 * (k : ℕ) : ℤ) * (Real.pi / 2 - θ) = (k : ℝ) * Real.pi - 2 * k * θ by
    push_cast; ring, Real.cos_nat_mul_pi_sub, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

private lemma chebyshev_even_eval_abs (k : ℕ) (x : ℝ) :
    (Chebyshev.T ℝ (2 * (k : ℕ))).eval |x| = (Chebyshev.T ℝ (2 * (k : ℕ))).eval x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    simpa only [Int.negOnePow_even _ (even_two_mul _), Units.val_one, Int.cast_one, one_mul] using
      Chebyshev.T_eval_neg ℝ (2 * (k : ℕ)) x

private lemma four_mul_sq_sub_one_ne_zero (n : ℤ) : (4 * (n : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [sq_abs n] : (1 : ℤ) ≤ n ^ 2)
    linarith

private lemma integral_fourier_neg_mul_abs_sin (n : ℤ) :
    ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * ((|Real.sin (Real.pi * t)| : ℝ) : ℂ) =
      (-2 : ℂ) / (Real.pi * (4 * (n : ℂ) ^ 2 - 1)) := by
  have hcongr : ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * ((|Real.sin (Real.pi * t)| : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, @fourier 1 (-n) t * (Real.sin (Real.pi * t) : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
        ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [ht.2, Real.pi_pos]⟩)]
  rw [hcongr]
  let F (t : ℝ) : ℂ :=
    @fourier 1 (-n) t * (Real.cos (Real.pi * t) + 2 * Complex.I * n * Real.sin (Real.pi * t)) /
      (Real.pi * (4 * (n : ℂ) ^ 2 - 1))
  have hdenom : (Real.pi * (4 * (n : ℂ) ^ 2 - 1) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by exact_mod_cast four_mul_sq_sub_one_ne_zero n)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (@fourier 1 (-n) t * (Real.sin (Real.pi * t) : ℂ)) t := fun t _ ↦ by
    have hf := hasDerivAt_fourier_neg (1 : ℝ) n t
    simp only [Complex.ofReal_one, div_one] at hf
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have htrig := hlin.cos.ofReal_comp.add (hlin.sin.ofReal_comp.const_mul (2 * Complex.I * n))
    refine ((hf.mul htrig).div_const (Real.pi * (4 * (n : ℂ) ^ 2 - 1))).congr_deriv ?_
    rw [div_eq_iff hdenom]; simp only [Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (@fourier 1 (-n) t) * (Real.pi : ℂ) * (Real.sin (Real.pi * t) : ℂ) *
      (-4 * (n : ℂ) ^ 2) * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  have hf1 : @fourier 1 (-n) (1 : ℝ) = 1 := by rw [AddCircle.coe_period, fourier_eval_zero]
  have hf0 : @fourier 1 (-n) (0 : ℝ) = 1 := by rw [QuotientAddGroup.mk_zero, fourier_eval_zero]
  rw [hf1, hf0, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero]; ring

private noncomputable def absSinCircle : C(AddCircle (1 : ℝ), ℂ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (fun t ↦ ((|Real.sin (Real.pi * t)| : ℝ) : ℂ))
  continuous_toFun := AddCircle.liftIco_zero_continuous (by simp [Real.sin_pi])
    (Continuous.continuousOn (by fun_prop))

private lemma fourierCoeff_absSinCircle (n : ℤ) :
    @fourierCoeff 1 ⟨zero_lt_one⟩ _ _ _ (absSinCircle : AddCircle (1 : ℝ) → ℂ) n =
      (-2 : ℂ) / (Real.pi * (4 * (n : ℂ) ^ 2 - 1)) := by
  let instFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral _ n 0, div_one, zero_add, one_smul]
  refine (intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_).trans
    (integral_fourier_neg_mul_abs_sin n)
  rw [smul_eq_mul]; congr 1
  change AddCircle.liftIco (1 : ℝ) 0 (fun s ↦ ((|Real.sin (Real.pi * s)| : ℝ) : ℂ)) t = _
  exact AddCircle.liftIco_zero_coe_apply (Set.Ioo_subset_Ico_self ht)

private lemma hasSum_absSinFourier_tail (M : ℕ) :
    HasSum (fun k : ℕ ↦ (4 : ℝ) / (Real.pi * (4 * (k + M + 1 : ℝ) ^ 2 - 1)))
      (2 / (Real.pi * (2 * M + 1))) := by
  have hterm (k : ℕ) : (4 : ℝ) / (Real.pi * (4 * (k + M + 1 : ℝ) ^ 2 - 1)) =
      2 / (Real.pi * (2 * (k + M : ℝ) + 1)) - 2 / (Real.pi * (2 * ((k + 1 : ℕ) + M : ℝ) + 1)) := by
    have h1 : (2 * (k + M : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((k + 1 : ℕ) + M : ℝ) + 1) ≠ 0 := by positivity
    rw [show (4 * (k + M + 1 : ℝ) ^ 2 - 1) =
      (2 * (k + M : ℝ) + 1) * (2 * ((k + 1 : ℕ) + M : ℝ) + 1) by push_cast; ring]
    field_simp [Real.pi_ne_zero]; push_cast; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [hterm, Finset.sum_range_sub']; simp only [Nat.cast_zero, zero_add]
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ 2 / (Real.pi * (2 * ((n : ℝ) + M) + 1))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop <| Filter.Tendsto.const_mul_atTop Real.pi_pos <|
        (Filter.Tendsto.const_mul_atTop zero_lt_two <|
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub htend
  · intro k
    have hk1 : (1 : ℝ) ≤ (k + M + 1 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) M]
    exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by linarith))

private lemma hasSum_abs_sin_cos_series {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦
      (4 / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) * Real.cos (2 * Real.pi * (k + 1) * t))
      (2 / Real.pi - |Real.sin (Real.pi * t)|) := by
  let instFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c (n : ℤ) : ℝ := -2 / (Real.pi * (4 * (n : ℝ) ^ 2 - 1))
  have hc_eq : fourierCoeff (absSinCircle : AddCircle (1 : ℝ) → ℂ) = fun n ↦ (c n : ℂ) := by
    ext n; rw [fourierCoeff_absSinCircle]; dsimp only [c]; push_cast; rfl
  have hc_neg (n : ℤ) : c (-n) = c n := by dsimp only [c]; push_cast; ring_nf
  have hsum_nat : Summable (fun n : ℕ ↦ c n) := (summable_nat_add_iff 1).mp <|
    ((hasSum_absSinFourier_tail 0).summable.mul_left (-1 / 2 : ℝ)).congr
      fun k ↦ by dsimp only [c]; push_cast; ring
  have hsum_int : Summable c := Summable.of_nat_of_neg_add_one hsum_nat <| by
    have hcongr : (fun n : ℕ ↦ c (-(↑n + 1))) = fun n : ℕ ↦ c ↑(n + 1) := by
      ext n; simpa only [Nat.cast_add, Nat.cast_one, neg_add] using hc_neg (n + 1 : ℕ)
    rw [hcongr]; exact (summable_nat_add_iff 1).mpr hsum_nat
  have hsumC : Summable (fourierCoeff (absSinCircle : AddCircle (1 : ℝ) → ℂ)) := by
    rw [hc_eq]; exact Complex.summable_ofReal.mpr hsum_int
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumC (t : AddCircle (1 : ℝ))
  have hval : absSinCircle (t : AddCircle (1 : ℝ)) = ((|Real.sin (Real.pi * t)| : ℝ) : ℂ) := by
    change AddCircle.liftIco (1 : ℝ) 0 (fun s ↦ ((|Real.sin (Real.pi * s)| : ℝ) : ℂ)) t = _
    exact AddCircle.liftIco_zero_coe_apply ht
  rw [hval] at hpt
  have hre := Complex.reCLM.hasSum hpt
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hre_term : (fun i : ℤ ↦ (fourierCoeff (absSinCircle : AddCircle (1 : ℝ) → ℂ) i •
      @fourier 1 i t).re) = fun i : ℤ ↦ c i * Real.cos (2 * Real.pi * i * t) := by
    ext i; rw [smul_eq_mul, congr_fun hc_eq i, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    rw [show 2 * ↑Real.pi * Complex.I * ↑i * ↑t = ((2 * Real.pi * i * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre_term] at hre
  let g (n : ℕ) : ℝ :=
    c n * Real.cos (2 * Real.pi * n * t) + c (-n) * Real.cos (2 * Real.pi * (-n : ℤ) * t)
  have hfold : HasSum g (|Real.sin (Real.pi * t)| + c 0 * Real.cos (2 * Real.pi * (0 : ℤ) * t)) :=
    hre.nat_add_neg
  have hc0 : c 0 = 2 / Real.pi := by dsimp only [c]; norm_num
  have hshift : HasSum (fun k : ℕ ↦ g (k + 1)) (|Real.sin (Real.pi * t)| - 2 / Real.pi) := by
    rw [hasSum_nat_add_iff 1]
    simpa only [g, Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul,
      Real.cos_zero, mul_one, neg_zero, hc0, show |Real.sin (Real.pi * t)| - 2 / Real.pi +
        (2 / Real.pi + 2 / Real.pi) = |Real.sin (Real.pi * t)| + 2 / Real.pi by ring] using hfold
  have hneg := hshift.neg
  rw [show -(|Real.sin (Real.pi * t)| - 2 / Real.pi) =
    2 / Real.pi - |Real.sin (Real.pi * t)| by ring] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  dsimp only [g, c]
  rw [Int.cast_neg, show 2 * Real.pi * -(((k + 1 : ℕ) : ℤ) : ℝ) * t =
    -(2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) * t) by ring, Real.cos_neg]; push_cast; ring

private lemma abs_sin_cos_series_tail (M : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    |(|Real.sin (Real.pi * t)| - (2 / Real.pi - ∑ k ∈ Finset.range M,
        (4 / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) * Real.cos (2 * Real.pi * (k + 1) * t)))| ≤
      2 / (Real.pi * (2 * M + 1)) := by
  let f (k : ℕ) : ℝ :=
    (4 / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) * Real.cos (2 * Real.pi * (k + 1) * t)
  have htail : HasSum (fun k : ℕ ↦ f (k + M))
      ((2 / Real.pi - |Real.sin (Real.pi * t)|) - ∑ k ∈ Finset.range M, f k) := by
    rw [hasSum_nat_add_iff M, sub_add_cancel]; exact hasSum_abs_sin_cos_series ht
  rw [show |Real.sin (Real.pi * t)| - (2 / Real.pi - ∑ k ∈ Finset.range M, f k) =
    -(∑' k : ℕ, f (k + M)) by rw [htail.tsum_eq]; ring, abs_neg, ← Real.norm_eq_abs]
  have hmaj := hasSum_absSinFourier_tail M
  have hle (k : ℕ) : ‖f (k + M)‖ ≤ 4 / (Real.pi * (4 * (k + M + 1 : ℝ) ^ 2 - 1)) := by
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, Nat.cast_add]
    have hk1 : (1 : ℝ) ≤ (k + M + 1 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) M]
    have hpos : 0 ≤ 4 / (Real.pi * (4 * (k + M + 1 : ℝ) ^ 2 - 1)) :=
      div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by linarith))
    rw [abs_of_nonneg hpos]; exact mul_le_of_le_one_right hpos (Real.abs_cos_le_one _)
  have hsum_f := hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum_f).trans
    ((Summable.tsum_le_tsum hle hsum_f hmaj.summable).trans_eq hmaj.tsum_eq)

private noncomputable def absApproxPoly (M : ℕ) : Polynomial ℝ :=
  C (2 / Real.pi) - ∑ k ∈ Finset.range M,
    ((4 * (-1 : ℝ) ^ (k + 1)) / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) •
      Chebyshev.T ℝ (2 * (k + 1 : ℕ))

private lemma absApproxPoly_natDegree_le (M : ℕ) : (absApproxPoly M).natDegree ≤ 2 * M := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_smul_le _ _).trans ?_
  rw [Finset.mem_range] at hk; rw [Chebyshev.natDegree_T]; omega

private lemma absApproxPoly_l1CoeffNorm_le (M : ℕ) :
    l1CoeffNorm (absApproxPoly M) ≤ 1 + M * 9 ^ M := by
  refine (l1CoeffNorm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [l1CoeffNorm_C, abs_of_pos (div_pos zero_lt_two Real.pi_pos), div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · refine (l1CoeffNorm_finset_sum_le _ _).trans ?_
    calc
      (∑ k ∈ Finset.range M,
          l1CoeffNorm (((4 * (-1 : ℝ) ^ (k + 1)) / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) •
            Chebyshev.T ℝ (2 * (k + 1 : ℕ))))
        ≤ ∑ _k ∈ Finset.range M, (9 : ℝ) ^ M := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [l1CoeffNorm_smul]
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hden : 9 ≤ Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1) := by nlinarith [Real.pi_gt_three]
          have hcoef : |(4 * (-1 : ℝ) ^ (k + 1)) / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))| ≤ 1 := by
            rw [abs_div, abs_mul, abs_neg_one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by linarith), div_le_one (by linarith)]; linarith
          have hcheb : l1CoeffNorm (Chebyshev.T ℝ (2 * (k + 1 : ℕ))) ≤ 9 ^ M :=
            (chebyshev_l1CoeffNorm_le (2 * (k + 1))).trans <| by
              rw [show (3 : ℝ) ^ (2 * (k + 1)) = 9 ^ (k + 1) by rw [pow_mul]; norm_num]
              exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)
          exact (mul_le_mul hcoef hcheb (l1CoeffNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = M * 9 ^ M := by simp

private lemma absApproxPoly_eval_sub_abs_le (M : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(absApproxPoly M).eval x - (|x|)| ≤ 2 / (Real.pi * (2 * M + 1)) := by
  let t : ℝ := Real.arcsin |x| / Real.pi
  have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.arcsin_nonneg.mpr (abs_nonneg x)) Real.pi_pos.le,
      (div_lt_one Real.pi_pos).mpr (by linarith [Real.arcsin_le_pi_div_two |x|, Real.pi_pos])⟩
  have hsin : Real.sin (Real.pi * t) = |x| := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.sin_arcsin (by linarith [abs_nonneg x]) (abs_le.mpr hx)]
  have heval : (absApproxPoly M).eval x = 2 / Real.pi - ∑ k ∈ Finset.range M,
      (4 / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) * Real.cos (2 * Real.pi * (k + 1) * t) := by
    dsimp only [absApproxPoly]; rw [eval_sub, eval_C, ← coe_evalRingHom, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_evalRingHom, eval_smul, smul_eq_mul, ← chebyshev_even_eval_abs (k + 1) x, ← hsin]
    rw [show 4 * (-1 : ℝ) ^ (k + 1) / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1)) *
        (Chebyshev.T ℝ (2 * (k + 1 : ℕ))).eval (Real.sin (Real.pi * t)) =
      (4 / (Real.pi * (4 * (k + 1 : ℝ) ^ 2 - 1))) * ((-1 : ℝ) ^ (k + 1) *
        (Chebyshev.T ℝ (2 * (k + 1 : ℕ))).eval (Real.sin (Real.pi * t))) by ring,
      chebyshev_even_eval_sin]
    congr 2; push_cast; ring
  rw [heval, ← abs_sub_comm]
  simpa only [hsin, abs_of_nonneg (abs_nonneg x)] using abs_sin_cos_series_tail M ht

/-- Quantitative Weierstrass approximation of `posPart` on $[-1, 1]$ with sharp exponent
$\varepsilon^{-1}$: there exists an absolute constant $C > 0$ such that for every
$\varepsilon \in (0, 1)$, some real polynomial $P$ of degree at most $C \varepsilon^{-1}$ and
height and $\ell^1$ coefficient norm at most $\exp(C \varepsilon^{-1})$ satisfies
$|P(x) - x_+| \le \varepsilon$ for all $x \in [-1, 1]$. -/
theorem exists_posPart_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ P : Polynomial ℝ,
      (P.natDegree : ℝ) ≤ C * ε⁻¹ ∧ polyHeight P ≤ Real.exp (C * ε⁻¹) ∧
      l1CoeffNorm P ≤ Real.exp (C * ε⁻¹) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x - posPart x| ≤ ε := by
  refine ⟨10, by norm_num, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hinv_gt_one : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  let M : ℕ := ⌈ε⁻¹⌉₊
  have hM_ge : ε⁻¹ ≤ M := Nat.le_ceil _
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_lt : (M : ℝ) < 2 * ε⁻¹ := by linarith [Nat.ceil_lt_add_one (inv_nonneg.mpr hε0.le)]
  let P : Polynomial ℝ := (1 / 2 : ℝ) • (absApproxPoly M + X)
  have hdeg : (P.natDegree : ℝ) ≤ 10 * ε⁻¹ := by
    have hPdeg : P.natDegree ≤ 2 * M := (natDegree_smul_le _ _).trans <|
      (natDegree_add_le _ _).trans <| max_le (absApproxPoly_natDegree_le M)
        (by rw [natDegree_X]; omega)
    have hcast : (P.natDegree : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hPdeg
    linarith
  have hl1 : l1CoeffNorm P ≤ Real.exp (10 * ε⁻¹) := by
    have hPl1 : l1CoeffNorm P ≤ (M + 1 : ℝ) * 9 ^ M := by
      rw [l1CoeffNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hadd := (l1CoeffNorm_add_le (absApproxPoly M) X).trans
        (add_le_add (absApproxPoly_l1CoeffNorm_le M) l1CoeffNorm_X.le)
      have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ M := by exact_mod_cast Nat.one_le_pow M 9 (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have h9_exp : (9 : ℝ) ≤ Real.exp 4 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two hexp1 4
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have h9M : (9 : ℝ) ^ M ≤ Real.exp (4 * M) :=
      (pow_le_pow_left₀ (by norm_num) h9_exp M).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    calc
      l1CoeffNorm P ≤ (M + 1 : ℝ) * 9 ^ M := hPl1
      _ ≤ Real.exp M * Real.exp (4 * M) :=
        mul_le_mul (Real.add_one_le_exp M) h9M (by positivity) (Real.exp_pos M).le
      _ = Real.exp (5 * M) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (10 * ε⁻¹) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨P, hdeg, (polyHeight_le_l1CoeffNorm P).trans hl1, hl1, fun x hx ↦ ?_⟩
  rw [show P.eval x - posPart x = (1 / 2 : ℝ) * ((absApproxPoly M).eval x - |x|) by
      dsimp only [P]; rw [eval_smul, eval_add, eval_X, smul_eq_mul, posPart_eq_half_add_abs]
      ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (absApproxPoly_eval_sub_abs_le M hx) (by norm_num)).trans ?_
  rw [show (1 / 2 : ℝ) * (2 / (Real.pi * (2 * M + 1))) = 1 / (Real.pi * (2 * M + 1)) by ring,
    div_le_iff₀ (mul_pos Real.pi_pos (by positivity))]
  have hεM : 1 ≤ ε * M := (inv_le_iff_one_le_mul₀' hε0).mp hM_ge
  nlinarith [Real.pi_gt_three]

end Papers.arxiv_1509_09200
