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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of Complex Baskakov–Szász–Durrmeyer Operators

This module defines the Baskakov and Szász basis functions, the integral-series operator $L_n$,
and the moment polynomials $T_{n,k}$ from Sorin G. Gal and Vijay Gupta, *"Approximation by
Complex Baskakov-Szász-Durrmeyer Operators in Compact Disks"* (`arXiv:1506.07010v1`). It proves
the differential-difference recurrence and exact degree of $T_{n,k}$, evaluates $L_n(e_k)$ on the
half-plane $\mathrm{Re}(z) > -1/2$, and establishes the polynomial recurrences for the
approximation error $T_{n,k}(z) - z^k$ and the Voronovskaja remainder.

## Main declarations

- `Papers.arxiv_1506_07010.baskakovBasis`: the complex Baskakov basis $b_{n,k}(z)$.
- `Papers.arxiv_1506_07010.szaszBasis`: the real Szász basis $s_{n,k}(t)$.
- `Papers.arxiv_1506_07010.rawOperator`: the Baskakov–Szász–Durrmeyer operator $L_n(f)(z)$.
- `Papers.arxiv_1506_07010.momentPoly`: the moment polynomials $T_{n,k} \in \mathbb{C}[X]$.
- `Papers.arxiv_1506_07010.momentPoly_eval_succ`,
  `Papers.arxiv_1506_07010.natDegree_momentPoly`,
  `Papers.arxiv_1506_07010.momentPoly_coeff`: recurrence, degree, and coefficients of $T_{n,k}$.
- `Papers.arxiv_1506_07010.integral_szaszBasis_mul_pow`,
  `Papers.arxiv_1506_07010.rawOperator_monomial_eq_momentPoly`,
  `Papers.arxiv_1506_07010.rawOperator_monomial_recurrence`: monomial moments and Lemma 1 for
  $L_n$.
- `Papers.arxiv_1506_07010.momentDiffPoly_eval_succ`,
  `Papers.arxiv_1506_07010.voronovskajaErrorPoly_eval_succ`: recurrences for error polynomials.

## Source correspondence

- Section 1, Eq. (1.1): `baskakovBasis`, `szaszBasis`, `rawOperator`.
- Section 2, Lemma 1: `momentPoly`, `momentPoly_eval_succ`, `natDegree_momentPoly`,
  `rawOperator_monomial_eq_momentPoly`, `rawOperator_monomial_recurrence`,
  `exists_poly_natDegree_eq_rawOperator_monomial`.
- Section 3, Theorem 1 and Theorem 2 (polynomial recurrences): `momentDiffPoly`,
  `momentDiffPoly_eval_succ`, `voronovskajaErrorPoly`, `voronovskajaRemPoly`,
  `voronovskajaErrorPoly_eval_succ`.
-/

public section

namespace Papers.arxiv_1506_07010

open Filter MeasureTheory Polynomial Set Topology

/-! ### Basis Functions and Raw Integral-Series Operator -/

/-- The complex Baskakov basis function
$b_{n,k}(z) = \binom{n + k - 1}{k} \frac{z^k}{(1 + z)^{n + k}}$. -/
noncomputable def baskakovBasis (n k : ℕ) (z : ℂ) : ℂ :=
  ((Nat.choose (n + k - 1) k : ℂ)) * z ^ k / (1 + z) ^ (n + k)

theorem baskakovBasis_def (n k : ℕ) (z : ℂ) :
    baskakovBasis n k z = ((Nat.choose (n + k - 1) k : ℂ)) * z ^ k / (1 + z) ^ (n + k) := by
  rfl

/-- The real Szász basis function $s_{n,k}(t) = e^{-nt} \frac{(nt)^k}{k!}$. -/
noncomputable def szaszBasis (n k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * t) * ((n : ℝ) * t) ^ k / (k.factorial : ℝ)

theorem szaszBasis_def (n k : ℕ) (t : ℝ) :
    szaszBasis n k t = Real.exp (-(n : ℝ) * t) * ((n : ℝ) * t) ^ k / (k.factorial : ℝ) := by
  rfl

/-- The complex Baskakov–Szász–Durrmeyer operator
$L_n(f)(z) = n \sum_{v=0}^\infty b_{n,v+1}(z) \int_0^\infty s_{n,v}(t) f(t)\,dt
+ (1+z)^{-n} f(0)$. -/
noncomputable def rawOperator (n : ℕ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (n : ℂ) * (∑' v : ℕ, baskakovBasis n (v + 1) z *
      ∫ t in Set.Ioi (0 : ℝ), (szaszBasis n v t : ℂ) * f t) +
    (1 + z) ^ (-(n : ℤ)) * f 0

theorem rawOperator_def (n : ℕ) (f : ℝ → ℂ) (z : ℂ) :
    rawOperator n f z =
      (n : ℂ) * (∑' v : ℕ, baskakovBasis n (v + 1) z *
          ∫ t in Set.Ioi (0 : ℝ), (szaszBasis n v t : ℂ) * f t) +
        (1 + z) ^ (-(n : ℤ)) * f 0 := by
  rfl

/-! ### Moment Polynomials $T_{n,k}$ -/

/-- The $k$-th moment polynomial $T_{n,k} \in \mathbb{C}[X]$ defined recursively by
$T_{n,0} = 1$ and $T_{n,k+1} = \frac{X(1+X)}{n} T_{n,k}' + (X + \frac{k}{n}) T_{n,k}$. -/
noncomputable def momentPoly (n : ℕ) : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 =>
    (Polynomial.X * (1 + Polynomial.X)) *
        (Polynomial.C ((n : ℂ)⁻¹) * (momentPoly n k).derivative) +
      (Polynomial.X + Polynomial.C ((k : ℂ) / (n : ℂ))) * momentPoly n k

@[simp]
theorem momentPoly_zero (n : ℕ) : momentPoly n 0 = 1 := by
  rfl

@[simp]
theorem momentPoly_succ (n k : ℕ) :
    momentPoly n (k + 1) =
      (Polynomial.X * (1 + Polynomial.X)) *
          (Polynomial.C ((n : ℂ)⁻¹) * (momentPoly n k).derivative) +
        (Polynomial.X + Polynomial.C ((k : ℂ) / (n : ℂ))) * momentPoly n k := by
  rfl

/-- The first moment polynomial is $T_{n,1} = X$. -/
theorem momentPoly_one (n : ℕ) : momentPoly n 1 = Polynomial.X := by
  simp

/-- The second moment polynomial is $T_{n,2} = X^2 + n^{-1} X (X + 2)$. -/
theorem momentPoly_two (n : ℕ) :
    momentPoly n 2 =
      Polynomial.X ^ 2 + Polynomial.C ((n : ℂ)⁻¹) * Polynomial.X * (Polynomial.X + 2) := by
  have h1 : momentPoly n 1 = Polynomial.X := by simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, momentPoly_succ, h1]
  simp only [derivative_X, mul_one, Nat.cast_one, one_div]
  ring

/-- Pointwise evaluation recurrence for the moment polynomials $T_{n,k}$ when $n \ge 1$. -/
theorem momentPoly_eval_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z : ℂ) :
    (momentPoly n (k + 1)).eval z =
      z * (1 + z) / (n : ℂ) * (momentPoly n k).derivative.eval z +
        ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentPoly n k).eval z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [momentPoly_succ, eval_add, eval_mul, eval_X, eval_one, eval_C]
  field_simp [hn0]

private lemma momentPoly_natDegree_and_leadingCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ (momentPoly n k).leadingCoeff = (c : ℂ) ∧ (momentPoly n k).natDegree = k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k with
  | zero => exact ⟨1, zero_lt_one, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc_pos, hc_lc, hdeg⟩
    have hp_ne : momentPoly n k ≠ 0 := by
      intro hp0
      rw [hp0, leadingCoeff_zero] at hc_lc
      exact (Complex.ofReal_ne_zero.mpr hc_pos.ne') hc_lc.symm
    let p := momentPoly n k
    let term1 := (Polynomial.X * (1 + Polynomial.X)) *
      (Polynomial.C ((n : ℂ)⁻¹) * p.derivative)
    let term2 := (Polynomial.X + Polynomial.C ((k : ℂ) / (n : ℂ))) * p
    have hmonic2 : (Polynomial.X + Polynomial.C ((k : ℂ) / (n : ℂ))).Monic := monic_X_add_C _
    have hdeg2 : term2.natDegree = k + 1 := by
      rw [Polynomial.Monic.natDegree_mul' hmonic2 hp_ne, natDegree_X_add_C, hdeg, add_comm]
    have hlc2 : term2.leadingCoeff = (c : ℂ) := by
      dsimp only [term2]
      rw [Polynomial.leadingCoeff_mul, hmonic2, one_mul, hc_lc]
    have hdeg1_le : term1.natDegree ≤ k + 1 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [term1, p]
      · have h1 : (Polynomial.X * (1 + Polynomial.X) : Polynomial ℂ).natDegree ≤ 2 :=
          natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; simp)
        have h2 : (Polynomial.C ((n : ℂ)⁻¹) * p.derivative).natDegree ≤ k - 1 :=
          (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le p).trans (by rw [hdeg]))
        have h2k : 2 + (k - 1) ≤ k + 1 := by omega
        exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans h2k)
    have hcoeff1 : term1.coeff (k + 1) = (((k : ℝ) / (n : ℝ) * c : ℝ) : ℂ) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [term1, p]
      · have hstep : term1 =
            Polynomial.C ((n : ℂ)⁻¹) * (Polynomial.X ^ 2 * p.derivative) +
              Polynomial.C ((n : ℂ)⁻¹) * (Polynomial.X * p.derivative) := by
          dsimp only [term1]
          ring
        rw [hstep, coeff_add, coeff_C_mul, coeff_C_mul,
          show k + 1 = (k - 1) + 2 by omega, coeff_X_pow_mul, coeff_derivative,
          show k - 1 + 1 = k by omega, ← hdeg, ← Polynomial.leadingCoeff, hdeg, hc_lc]
        have hsmall : (Polynomial.X * p.derivative).coeff (k - 1 + 2) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have hd1 : (Polynomial.X * p.derivative).natDegree ≤ 1 + (p.natDegree - 1) :=
            natDegree_mul_le.trans (by simp)
          rw [hdeg] at hd1
          omega
        have hcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
        rw [hsmall, mul_zero, add_zero, hcast]
        push_cast
        ring
    let c' : ℝ := (1 + (k : ℝ) / (n : ℝ)) * c
    have hc'_pos : 0 < c' := mul_pos (by positivity) hc_pos
    have hcoeff_sum : (momentPoly n (k + 1)).coeff (k + 1) = (c' : ℂ) := by
      change (term1 + term2).coeff (k + 1) = (c' : ℂ)
      rw [coeff_add, hcoeff1, ← hdeg2, ← Polynomial.leadingCoeff, hlc2]
      dsimp only [c']
      push_cast
      ring
    have hdeg_sum : (momentPoly n (k + 1)).natDegree = k + 1 :=
      le_antisymm ((natDegree_add_le _ _).trans (max_le hdeg1_le hdeg2.le))
        (le_natDegree_of_ne_zero (hcoeff_sum ▸ Complex.ofReal_ne_zero.mpr hc'_pos.ne'))
    refine ⟨c', hc'_pos, ?_, hdeg_sum⟩
    rw [leadingCoeff, hdeg_sum, hcoeff_sum]

/-- For $n \ge 1$, the moment polynomial $T_{n,k}$ has exact degree $k$. -/
theorem natDegree_momentPoly {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (momentPoly n k).natDegree = k := by
  rcases momentPoly_natDegree_and_leadingCoeff hn k with ⟨_, _, _, hdeg⟩
  exact hdeg

/-! ### Moment Evaluation for $L_n(e_k)$ on $\mathrm{Re}(z) > -1/2$ -/

private lemma integral_Ioi_exp_neg_mul_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ m = (m.factorial : ℝ) / a ^ (m + 1) := by
  have hgamma : (m.factorial : ℝ) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ m := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    have hsub : ((m : ℝ) + 1 - 1) = (m : ℝ) := by ring
    rw [hsub, Real.rpow_natCast]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-x) * x ^ m) (0 : ℝ) ha
  rw [mul_zero, smul_eq_mul] at hcomp
  have hscale : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ m =
      a ^ (m + 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ m := by
    have hmul : a * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (a * x) ^ m =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ m := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [← hmul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1 with t
    rw [mul_pow, pow_succ, neg_mul]
    ring
  rw [hgamma, hscale]
  field_simp [pow_ne_zero _ ha.ne']

/-- Exact value of the Szász monomial moment $\int_0^\infty s_{n,v}(t) t^k\,dt$ for $n \ge 1$. -/
theorem integral_szaszBasis_mul_pow {n : ℕ} (hn : 1 ≤ n) (v k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), szaszBasis n v t * t ^ k =
      ((v + k).factorial : ℝ) / ((v.factorial : ℝ) * (n : ℝ) ^ (k + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : ∫ t in Set.Ioi (0 : ℝ), szaszBasis n v t * t ^ k =
      ((n : ℝ) ^ v / (v.factorial : ℝ)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * t ^ (v + k) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1 with t
    simp only [szaszBasis_def, mul_pow, pow_add]
    ring
  rw [hrew, integral_Ioi_exp_neg_mul_pow hn_pos (v + k),
    show v + k + 1 = v + (k + 1) by omega, pow_add]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v), hn_pos.ne']

private lemma one_add_ne_zero_of_re_gt {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) : 1 + z ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma norm_div_one_add_lt_one {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    ‖z / (1 + z)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (one_add_ne_zero_of_re_gt hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  nlinarith

private lemma sum_range_choose_add (n v : ℕ) :
    (∑ a ∈ Finset.range (v + 1), Nat.choose (n + a) a) = Nat.choose (n + v + 1) v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, show n + (v + 1) + 1 = (n + v + 1) + 1 by omega,
      show n + (v + 1) = n + v + 1 by omega, Nat.choose_succ_succ (n + v + 1) v,
      Nat.succ_eq_add_one]

private lemma neg_binomial_tsum (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun v : ℕ ↦ ‖(Nat.choose (n + v - 1) v : ℂ) * w ^ v‖) ∧
      (∑' v : ℕ, (Nat.choose (n + v - 1) v : ℂ) * w ^ v) = (1 - w) ^ (-(n : ℤ)) := by
  induction n with
  | zero =>
    have hterm : ∀ v : ℕ, (Nat.choose (0 + v - 1) v : ℂ) * w ^ v = if v = 0 then 1 else 0 := by
      intro v
      cases v with
      | zero => simp
      | succ v =>
        simp only [zero_add, add_tsub_cancel_right, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, mul_eq_zero, Nat.cast_eq_zero]
        exact Or.inl (Nat.choose_eq_zero_of_lt (Nat.lt_succ_self v))
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun v hv ↦ ?_), ?_⟩
    · have hv0 : v ≠ 0 := by simpa using hv
      rw [hterm v, ite_eq_right_iff.mpr (fun h ↦ absurd h hv0), norm_zero]
    · rw [tsum_eq_single 0 (fun v hv ↦ by rw [hterm v, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)])]
      simp
  | succ n ih =>
    rcases ih with ⟨hsn, hsum_n⟩
    have hs_geom : Summable (fun v : ℕ ↦ ‖w ^ v‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hconv := summable_norm_sum_mul_range_of_summable_norm hsn hs_geom
    have hterm_eq : ∀ v : ℕ,
        (∑ a ∈ Finset.range (v + 1),
          ((Nat.choose (n + a - 1) a : ℂ) * w ^ a) * w ^ (v - a)) =
          (Nat.choose (n + v) v : ℂ) * w ^ v := by
      intro v
      have hpow : ∀ a ∈ Finset.range (v + 1),
          ((Nat.choose (n + a - 1) a : ℂ) * w ^ a) * w ^ (v - a) =
            (Nat.choose (n + a - 1) a : ℂ) * w ^ v := by
        intro a ha
        rw [Finset.mem_range] at ha
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
      congr 1
      cases n with
      | zero =>
        rw [Finset.sum_eq_single 0]
        · simp
        · intro a _ ha0
          simp only [zero_add, Nat.cast_eq_zero]
          exact Nat.choose_eq_zero_of_lt (Nat.pred_lt ha0)
        · intro h0; simp at h0
      | succ m =>
        have hidx : ∀ a : ℕ, m + 1 + a - 1 = m + a := fun a ↦ by omega
        simp_rw [hidx]
        rw [show m + 1 + v = m + v + 1 by omega]
        exact_mod_cast sum_range_choose_add m v
    have hsub : ∀ v : ℕ, n + 1 + v - 1 = n + v := fun v ↦ by omega
    refine ⟨by simpa only [hsub, hterm_eq] using hconv, ?_⟩
    simp_rw [hsub, ← hterm_eq]
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsn hs_geom, hsum_n,
      tsum_geometric_of_norm_lt_one hw, ← zpow_neg_one, ← zpow_add₀]
    · congr 1
      omega
    · intro h1w
      have hw1 : w = 1 := (sub_eq_zero.mp h1w).symm
      rw [hw1, norm_one] at hw
      exact lt_irrefl 1 hw

private noncomputable def termMajorant (n k : ℕ) (ρ : ℝ) (v : ℕ) : ℝ :=
  (Nat.choose (n + v) (v + 1) : ℝ) * (((v + k).factorial : ℝ) / (v.factorial : ℝ)) * ρ ^ v

private lemma summable_termMajorant {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : Summable (termMajorant n k ρ) := by
  rcases eq_or_lt_of_le hρ0 with rfl | _hρ_pos
  · refine summable_of_ne_finset_zero (s := {0}) (fun v hv ↦ ?_)
    have hv0 : v ≠ 0 := by simpa using hv
    simp [termMajorant, hv0]
  · have hshift : Tendsto (fun v : ℕ ↦ ((v : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hshift2 : Tendsto (fun v : ℕ ↦ ((v : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun v : ℕ ↦ ((n : ℝ) + (v : ℝ) + 1) / ((v : ℝ) + 2)) atTop (𝓝 1) := by
      have hrew : (fun v : ℕ ↦ ((n : ℝ) + (v : ℝ) + 1) / ((v : ℝ) + 2)) =
          fun v : ℕ ↦ 1 + ((n : ℝ) - 1) * ((v : ℝ) + 2)⁻¹ := by
        ext v; have hv : (v : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hv]; ring
      rw [hrew]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hshift2.const_mul ((n : ℝ) - 1))
    have h2 : Tendsto (fun v : ℕ ↦ ((v : ℝ) + (k : ℝ) + 1) / ((v : ℝ) + 1)) atTop (𝓝 1) := by
      have hrew : (fun v : ℕ ↦ ((v : ℝ) + (k : ℝ) + 1) / ((v : ℝ) + 1)) =
          fun v : ℕ ↦ 1 + (k : ℝ) * ((v : ℝ) + 1)⁻¹ := by
        ext v; have hv : (v : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hv]; ring
      rw [hrew]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hshift.const_mul (k : ℝ))
    have htend : Tendsto (fun v : ℕ ↦ ((n : ℝ) + (v : ℝ) + 1) / ((v : ℝ) + 2) *
        (((v : ℝ) + (k : ℝ) + 1) / ((v : ℝ) + 1)) * ρ) atTop (𝓝 ρ) := by
      simpa using ((h1.mul h2).mul_const ρ)
    refine summable_of_ratio_norm_eventually_le (r := (ρ + 1) / 2) (by linarith) ?_
    filter_upwards [htend.eventually_le_const (by linarith : ρ < (ρ + 1) / 2)] with v hv
    have hm_nonneg : ∀ m : ℕ, 0 ≤ termMajorant n k ρ m := fun m ↦ by
      dsimp only [termMajorant]; positivity
    rw [Real.norm_of_nonneg (hm_nonneg (v + 1)), Real.norm_of_nonneg (hm_nonneg v)]
    have hchoose : (Nat.choose (n + (v + 1)) (v + 2) : ℝ) * ((v : ℝ) + 2) =
        (Nat.choose (n + v) (v + 1) : ℝ) * ((n : ℝ) + (v : ℝ) + 1) := by
      have hnat : Nat.choose (n + (v + 1)) (v + 2) * (v + 2) =
          Nat.choose (n + v) (v + 1) * (n + v + 1) := by
        rw [show n + (v + 1) = (n + v) + 1 by omega, ← Nat.add_one_mul_choose_eq (n + v) (v + 1)]
        ring
      exact_mod_cast hnat
    have hfac : ((v + 1 + k).factorial : ℝ) =
        ((v + k).factorial : ℝ) * ((v : ℝ) + (k : ℝ) + 1) := by
      rw [show v + 1 + k = (v + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hv1 : (v : ℝ) + 1 ≠ 0 := by positivity
    have hv2 : (v : ℝ) + 2 ≠ 0 := by positivity
    have hvf : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
    have hratio : termMajorant n k ρ (v + 1) = (((n : ℝ) + (v : ℝ) + 1) / ((v : ℝ) + 2) *
        (((v : ℝ) + (k : ℝ) + 1) / ((v : ℝ) + 1)) * ρ) * termMajorant n k ρ v := by
      dsimp only [termMajorant]
      rw [Nat.factorial_succ v, Nat.cast_mul, hfac, pow_succ,
        (eq_div_iff hv2).mpr hchoose]
      push_cast; field_simp [hv1, hv2, hvf]
    rw [hratio]
    exact mul_le_mul_of_nonneg_right hv (hm_nonneg v)

private noncomputable def momentTerm (n k v : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * baskakovBasis n (v + 1) z *
    (((v + k).factorial : ℂ) / ((v.factorial : ℂ) * (n : ℂ) ^ (k + 1)))

private noncomputable def momentTermDeriv (n k v : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) *
    (((Nat.choose (n + v) (v + 1) : ℂ)) * (((v + 1 : ℂ) - (n : ℂ) * z) * z ^ v) /
      (1 + z) ^ (n + v + 2)) *
    (((v + k).factorial : ℂ) / ((v.factorial : ℂ) * (n : ℂ) ^ (k + 1)))

private lemma hasDerivAt_momentTerm {n : ℕ} (k v : ℕ) {z : ℂ} (h1z : 1 + z ≠ 0) :
    HasDerivAt (momentTerm n k v) (momentTermDeriv n k v z) z := by
  let c : ℂ := (n : ℂ) * (Nat.choose (n + v) (v + 1) : ℂ) *
    (((v + k).factorial : ℂ) / ((v.factorial : ℂ) * (n : ℂ) ^ (k + 1)))
  have hnum : HasDerivAt (fun y : ℂ ↦ y ^ (v + 1)) (((v + 1 : ℕ) : ℂ) * z ^ v) z := by
    simpa using hasDerivAt_pow (v + 1) z
  have hden : HasDerivAt (fun y : ℂ ↦ (1 + y) ^ (n + v + 1))
      (((n + v + 1 : ℕ) : ℂ) * (1 + z) ^ (n + v)) z := by
    have h1 : HasDerivAt (fun y : ℂ ↦ 1 + y) 1 z := (hasDerivAt_id z).const_add 1
    simpa [Function.comp_def] using (hasDerivAt_pow (n + v + 1) (1 + z)).comp z h1
  have hconst := (hnum.div hden (pow_ne_zero _ h1z)).const_mul c
  dsimp only [Pi.div_apply] at hconst
  have hfun : (fun y : ℂ ↦ c * (y ^ (v + 1) / (1 + y) ^ (n + v + 1))) = momentTerm n k v := by
    funext y; dsimp only [c, momentTerm, baskakovBasis]
    rw [show n + (v + 1) - 1 = n + v by omega]; ring
  rw [hfun] at hconst
  convert hconst using 1
  dsimp only [c, momentTermDeriv]
  field_simp [pow_ne_zero (n + v + 2) h1z, pow_ne_zero 2 (pow_ne_zero (n + v + 1) h1z)]
  push_cast; ring

private lemma momentTerm_succ_identity {n : ℕ} (hn : 1 ≤ n) (k v : ℕ) {z : ℂ} (h1z : 1 + z ≠ 0) :
    momentTerm n (k + 1) v z =
      z * (1 + z) / (n : ℂ) * momentTermDeriv n k v z +
        ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * momentTerm n k v z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have hfac : (((v + (k + 1)).factorial : ℂ)) =
      ((v + 1 : ℂ) + (k : ℂ)) * ((v + k).factorial : ℂ) := by
    have hnat : (v + (k + 1)).factorial = (v + 1 + k) * (v + k).factorial := by
      rw [show v + (k + 1) = (v + k) + 1 by omega, Nat.factorial_succ]; ring
    exact_mod_cast hnat
  dsimp only [momentTerm, momentTermDeriv, baskakovBasis]
  rw [show n + (v + 1) - 1 = n + v by omega, hfac]
  field_simp [hn0, hv0, pow_ne_zero (n + v + 2) h1z, pow_ne_zero (n + (v + 1)) h1z]
  ring

private lemma momentTerm_norm_bound {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℕ) (y : ℂ),
      ‖y / (1 + y)‖ ≤ ρ → c0 ≤ ‖1 + y‖ →
        ‖momentTerm n k v y‖ ≤ C * termMajorant n k ρ v ∧
        ‖momentTermDeriv n k v y‖ ≤ C * termMajorant n (k + 1) ρ v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (n : ℝ) / ((n : ℝ) ^ (k + 1) * c0 ^ n)
  let C : ℝ := α * (1 + 1 / c0 ^ 2 + (n : ℝ) / c0)
  refine ⟨C, by positivity, fun v y hyρ hyc0 ↦ ?_⟩
  have h1y : 1 + y ≠ 0 := norm_pos_iff.mp (hc0.trans_le hyc0)
  have hy_le : ‖y‖ ≤ ‖1 + y‖ :=
    (div_le_one (norm_pos_iff.mpr h1y)).mp ((norm_div y (1 + y)) ▸ hyρ.trans hρ1)
  have hpow_y : ‖y ^ v / (1 + y) ^ (n + v)‖ ≤ ρ ^ v / c0 ^ n := by
    rw [pow_add (1 + y) n v]; simp only [norm_div, norm_mul, norm_pow]
    rw [← div_div, div_right_comm, ← div_pow, ← norm_div]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hyρ v)
      (pow_pos hc0 _) (pow_le_pow_left₀ hc0.le hyc0 _)
  have hmaj_nonneg : 0 ≤ termMajorant n k ρ v := by dsimp only [termMajorant]; positivity
  refine ⟨?_, ?_⟩
  · have hnorm1 : ‖momentTerm n k v y‖ =
        (n : ℝ) * ((Nat.choose (n + v) (v + 1) : ℝ) *
          (‖y ^ v / (1 + y) ^ (n + v)‖ * (‖y‖ / ‖1 + y‖))) *
          (((v + k).factorial : ℝ) / (v.factorial : ℝ) / (n : ℝ) ^ (k + 1)) := by
      dsimp only [momentTerm, baskakovBasis]
      rw [show n + (v + 1) - 1 = n + v by omega, show n + (v + 1) = (n + v) + 1 by omega]
      simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow]; ring
    have hy1 : ‖y‖ / ‖1 + y‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr h1y)).mpr hy_le
    rw [hnorm1]
    calc
      _ ≤ (n : ℝ) * ((Nat.choose (n + v) (v + 1) : ℝ) * ((ρ ^ v / c0 ^ n) * 1)) *
            (((v + k).factorial : ℝ) / (v.factorial : ℝ) / (n : ℝ) ^ (k + 1)) := by gcongr
      _ = (α * 1) * termMajorant n k ρ v := by dsimp only [α, termMajorant]; ring
      _ ≤ C * termMajorant n k ρ v := by
          have : (1 : ℝ) ≤ 1 + 1 / c0 ^ 2 + (n : ℝ) / c0 := by
            have : 0 ≤ 1 / c0 ^ 2 + (n : ℝ) / c0 := by positivity
            linarith
          dsimp only [C]; gcongr
  · have hnorm2 : ‖momentTermDeriv n k v y‖ =
        (n : ℝ) * ((Nat.choose (n + v) (v + 1) : ℝ) *
          (‖y ^ v / (1 + y) ^ (n + v)‖ *
            (‖((v + 1 : ℂ) - (n : ℂ) * y)‖ / ‖1 + y‖ ^ 2))) *
          (((v + k).factorial : ℝ) / (v.factorial : ℝ) / (n : ℝ) ^ (k + 1)) := by
      dsimp only [momentTermDeriv]; rw [show n + v + 2 = (n + v) + 2 by omega]
      simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow]; ring
    have htri : ‖((v + 1 : ℂ) - (n : ℂ) * y)‖ ≤ ((v : ℝ) + 1) + (n : ℝ) * ‖1 + y‖ := by
      calc
        ‖((v + 1 : ℂ) - (n : ℂ) * y)‖ ≤ ‖(v + 1 : ℂ)‖ + ‖(n : ℂ) * y‖ := norm_sub_le _ _
        _ = ((v : ℝ) + 1) + (n : ℝ) * ‖y‖ := by
          rw [show (v + 1 : ℂ) = ((v + 1 : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast, norm_mul, Complex.norm_natCast]; push_cast; ring
        _ ≤ ((v : ℝ) + 1) + (n : ℝ) * ‖1 + y‖ := by gcongr
    have hlin : ‖((v + 1 : ℂ) - (n : ℂ) * y)‖ / ‖1 + y‖ ^ 2 ≤
        (1 / c0 ^ 2 + (n : ℝ) / c0) * ((v : ℝ) + 1) := by
      calc
        _ ≤ (((v : ℝ) + 1) + (n : ℝ) * ‖1 + y‖) / ‖1 + y‖ ^ 2 := by gcongr
        _ = ((v : ℝ) + 1) / ‖1 + y‖ ^ 2 + (n : ℝ) / ‖1 + y‖ := by
            field_simp [(norm_pos_iff.mpr h1y).ne']
        _ ≤ ((v : ℝ) + 1) / c0 ^ 2 + (n : ℝ) / c0 := by gcongr
        _ = ((v : ℝ) + 1) / c0 ^ 2 + (n : ℝ) / c0 * 1 := by ring
        _ ≤ ((v : ℝ) + 1) / c0 ^ 2 + (n : ℝ) / c0 * ((v : ℝ) + 1) := by
            have hv_ge : (1 : ℝ) ≤ (v : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) v]
            gcongr
        _ = (1 / c0 ^ 2 + (n : ℝ) / c0) * ((v : ℝ) + 1) := by ring
    have hmaj_le : ((v : ℝ) + 1) * termMajorant n k ρ v ≤ termMajorant n (k + 1) ρ v := by
      dsimp only [termMajorant]
      rw [show v + (k + 1) = (v + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hv_le : ((v : ℝ) + 1) ≤ ((v + k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : ((v : ℝ) + 1) * (((v + k).factorial : ℝ) / (v.factorial : ℝ)) ≤
          (((v + k + 1 : ℕ) : ℝ) * ((v + k).factorial : ℝ)) / (v.factorial : ℝ) := by
        rw [mul_div_assoc']; gcongr
      calc
        _ = (Nat.choose (n + v) (v + 1) : ℝ) *
              (((v : ℝ) + 1) * (((v + k).factorial : ℝ) / (v.factorial : ℝ))) * ρ ^ v := by ring
        _ ≤ (Nat.choose (n + v) (v + 1) : ℝ) *
              ((((v + k + 1 : ℕ) : ℝ) * ((v + k).factorial : ℝ)) / (v.factorial : ℝ)) * ρ ^ v := by
            gcongr
    rw [hnorm2]
    calc
      _ ≤ (n : ℝ) * ((Nat.choose (n + v) (v + 1) : ℝ) *
            ((ρ ^ v / c0 ^ n) * ((1 / c0 ^ 2 + (n : ℝ) / c0) * ((v : ℝ) + 1)))) *
            (((v + k).factorial : ℝ) / (v.factorial : ℝ) / (n : ℝ) ^ (k + 1)) := by gcongr
      _ = (α * (1 / c0 ^ 2 + (n : ℝ) / c0)) * (((v : ℝ) + 1) * termMajorant n k ρ v) := by
          dsimp only [α, termMajorant]; ring
      _ ≤ C * termMajorant n (k + 1) ρ v := by
          have hc_le : α * (1 / c0 ^ 2 + (n : ℝ) / c0) ≤ C := by
            dsimp only [C]; have : 0 ≤ α := by positivity
            nlinarith
          exact mul_le_mul hc_le hmaj_le (mul_nonneg (by positivity) hmaj_nonneg) (by positivity)

private lemma rawOperator_monomial_eq_tsum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z : ℂ) :
    rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) z =
      (∑' v : ℕ, momentTerm n k v z) + (1 + z) ^ (-(n : ℤ)) * (0 : ℂ) ^ k := by
  dsimp only [rawOperator, momentTerm]
  rw [← tsum_mul_left]; simp_rw [← mul_assoc]
  congr 1; congr 1; funext v; congr 1
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  change (∫ t in Set.Ioi (0 : ℝ), RCLike.ofReal (szaszBasis n v t * t ^ k) : ℂ) = _
  rw [integral_ofReal, integral_szaszBasis_mul_pow hn v k]; simp

private lemma rawOperator_monomial_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ 0) z = 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_re_gt hz
  have hw : ‖z / (1 + z)‖ < 1 := norm_div_one_add_lt_one hz
  set w : ℂ := z / (1 + z)
  have hterm : ∀ v : ℕ, momentTerm n 0 v z =
      (1 + z) ^ (-(n : ℤ)) * ((Nat.choose (n + (v + 1) - 1) (v + 1) : ℂ) * w ^ (v + 1)) := by
    intro v
    have hv0 : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
    dsimp only [momentTerm, baskakovBasis, w]
    rw [pow_add (1 + z) n (v + 1), zpow_neg, zpow_natCast, div_pow, zero_add, add_zero, pow_one]
    field_simp [hn0, hv0, h1z]
  rw [rawOperator_monomial_eq_tsum hn 0 z]
  simp_rw [hterm]
  rw [tsum_mul_left, pow_zero, mul_one, add_comm, ← mul_one_add]
  obtain ⟨hsn, hsum⟩ := neg_binomial_tsum n hw
  have hsplit : (∑' m : ℕ, (Nat.choose (n + m - 1) m : ℂ) * w ^ m) =
      1 + ∑' v : ℕ, (Nat.choose (n + (v + 1) - 1) (v + 1) : ℂ) * w ^ (v + 1) := by
    rw [hsn.of_norm.tsum_eq_zero_add]
    simp
  rw [← hsplit, hsum]
  have h1w : 1 - w = (1 + z)⁻¹ := by
    dsimp only [w]
    field_simp [h1z]
    ring
  rw [h1w, inv_zpow, zpow_neg, inv_inv, inv_mul_cancel₀ (zpow_ne_zero _ h1z)]

/-- On the open half-plane $\mathrm{Re}(z) > -1/2$, the operator $L_n$ maps the monomial
$e_k(t) = t^k$ to the moment polynomial $T_{n,k}(z)$. -/
theorem rawOperator_monomial_eq_momentPoly {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : -(1 / 2 : ℝ) < z.re) :
    rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) z = (momentPoly n k).eval z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k generalizing z with
  | zero => rw [rawOperator_monomial_zero hn hz, momentPoly_zero, eval_one]
  | succ k ih =>
    have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_re_gt hz
    have hw : ‖z / (1 + z)‖ < 1 := norm_div_one_add_lt_one hz
    set ρ : ℝ := (‖z / (1 + z)‖ + 1) / 2
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg (z / (1 + z))]
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hwρ : ‖z / (1 + z)‖ < ρ := by dsimp only [ρ]; linarith
    set c0 : ℝ := ‖1 + z‖ / 2
    have hc0 : 0 < c0 := by dsimp only [c0]; exact half_pos (norm_pos_iff.mpr h1z)
    have hc0_lt : c0 < ‖1 + z‖ := half_lt_self (norm_pos_iff.mpr h1z)
    have hcont_w : ContinuousAt (fun y : ℂ ↦ y / (1 + y)) z :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) h1z
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (((continuous_norm.continuousAt.comp hcont_w).eventually (gt_mem_nhds hwρ)).and
        ((Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)).and
          ((continuous_norm.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually
            (lt_mem_nhds hc0_lt))))
    obtain ⟨C, _, hbound⟩ := momentTerm_norm_bound hn k hρ0 hρ1.le hc0
    have hsum_u0 : Summable (fun v : ℕ ↦ C * termMajorant n k ρ v) :=
      (summable_termMajorant hn k hρ0 hρ1).mul_left C
    have hsum_u1 : Summable (fun v : ℕ ↦ C * termMajorant n (k + 1) ρ v) :=
      (summable_termMajorant hn (k + 1) hρ0 hρ1).mul_left C
    have hsum_term_z : Summable (fun v : ℕ ↦ momentTerm n k v z) :=
      Summable.of_norm_bounded hsum_u0 fun v ↦
        let ⟨hyw, _, hyc⟩ := hball z (Metric.mem_ball_self hδ_pos); (hbound v z hyw.le hyc.le).1
    have hsum_deriv_z : Summable (fun v : ℕ ↦ momentTermDeriv n k v z) :=
      Summable.of_norm_bounded hsum_u1 fun v ↦
        let ⟨hyw, _, hyc⟩ := hball z (Metric.mem_ball_self hδ_pos); (hbound v z hyw.le hyc.le).2
    have hderiv_tsum : HasDerivAt (fun y : ℂ ↦ ∑' v : ℕ, momentTerm n k v y)
        (∑' v : ℕ, momentTermDeriv n k v z) z :=
      hasDerivAt_tsum_of_isPreconnected hsum_u1 Metric.isOpen_ball
        (convex_ball z δ).isPreconnected
        (fun v y hy ↦ hasDerivAt_momentTerm k v (norm_pos_iff.mp (hc0.trans (hball y hy).2.2)))
        (fun v y hy ↦ let ⟨hyw, _, hyc⟩ := hball y hy; (hbound v y hyw.le hyc.le).2)
        (Metric.mem_ball_self hδ_pos) hsum_term_z (Metric.mem_ball_self hδ_pos)
    have hderiv_bnd : HasDerivAt (fun y : ℂ ↦ (1 + y) ^ (-(n : ℤ)) * (0 : ℂ) ^ k)
        (((-(n : ℤ) : ℂ) * (1 + z) ^ (-(n : ℤ) - 1)) * (0 : ℂ) ^ k) z := by
      have h1 : HasDerivAt (fun y : ℂ ↦ 1 + y) 1 z := (hasDerivAt_id z).const_add 1
      have hzp : HasDerivAt (fun y : ℂ ↦ (1 + y) ^ (-(n : ℤ)))
          ((-(n : ℤ) : ℂ) * (1 + z) ^ (-(n : ℤ) - 1)) z := by
        simpa [Function.comp_def] using (hasDerivAt_zpow (-(n : ℤ)) (1 + z) (Or.inl h1z)).comp z h1
      exact hzp.mul_const ((0 : ℂ) ^ k)
    have hderiv_op : HasDerivAt (fun y : ℂ ↦ rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) y)
        ((∑' v : ℕ, momentTermDeriv n k v z) +
          ((-(n : ℤ) : ℂ) * (1 + z) ^ (-(n : ℤ) - 1)) * (0 : ℂ) ^ k) z := by
      rw [show (fun y : ℂ ↦ rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) y) =
          fun y : ℂ ↦ (∑' v : ℕ, momentTerm n k v y) + (1 + y) ^ (-(n : ℤ)) * (0 : ℂ) ^ k from
          funext (rawOperator_monomial_eq_tsum hn k)]
      exact hderiv_tsum.add hderiv_bnd
    have hev : (fun y : ℂ ↦ rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) y) =ᶠ[𝓝 z]
        fun y : ℂ ↦ (momentPoly n k).eval y := by
      filter_upwards [Metric.ball_mem_nhds z hδ_pos] with y hy
      exact ih (hball y hy).2.1
    have hderiv_eq := hderiv_op.unique
      (((momentPoly n k).hasDerivAt z).congr_of_eventuallyEq hev)
    rw [rawOperator_monomial_eq_tsum hn (k + 1) z, momentPoly_eval_succ hn k z]
    simp_rw [fun v ↦ momentTerm_succ_identity hn k v h1z]
    rw [Summable.tsum_add (hsum_deriv_z.mul_left _) (hsum_term_z.mul_left _),
      tsum_mul_left, tsum_mul_left,
      eq_sub_of_add_eq ((rawOperator_monomial_eq_tsum hn k z).symm.trans (ih hz)),
      eq_sub_of_add_eq hderiv_eq]
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, mul_zero, add_zero, Nat.cast_zero, Int.cast_natCast,
        zero_pow (Nat.succ_ne_zero 0)]
      have hzp : (1 + z) ^ (-(n : ℤ) - 1) * (1 + z) = (1 + z) ^ (-(n : ℤ)) := by
        rw [← zpow_add_one₀ h1z]; congr 1; omega
      calc
        _ = z * (1 + z) / (n : ℂ) * (momentPoly n 0).derivative.eval z +
              (n : ℂ) * z / (n : ℂ) * (momentPoly n 0).eval z +
              z * ((1 + z) ^ (-(n : ℤ) - 1) * (1 + z) - (1 + z) ^ (-(n : ℤ))) := by
            field_simp [hn0]; ring
        _ = z * (1 + z) / (n : ℂ) * (momentPoly n 0).derivative.eval z +
              (n : ℂ) * z / (n : ℂ) * (momentPoly n 0).eval z := by
            rw [hzp, sub_self, mul_zero, add_zero]
    | succ k =>
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, add_zero]

/-- On the open half-plane $\mathrm{Re}(z) > -1/2$, the derivative of $L_n(e_k)$ equals
$T_{n,k}'(z)$. -/
theorem rawOperator_monomial_deriv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : -(1 / 2 : ℝ) < z.re) :
    deriv (rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k)) z = (momentPoly n k).derivative.eval z := by
  have hev : rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) =ᶠ[𝓝 z]
      fun y ↦ (momentPoly n k).eval y := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)]
      with y hy
    exact rawOperator_monomial_eq_momentPoly hn k hy
  rw [hev.deriv_eq, ((momentPoly n k).hasDerivAt z).deriv]

/-- **Lemma 1** (recurrence on $L_n$): for $n \ge 1$ and $\mathrm{Re}(z) > -1/2$,
$L_n(e_{k+1})(z) = \frac{z(1+z)}{n} (L_n(e_k))'(z) + \frac{nz + k}{n} L_n(e_k)(z)$. -/
theorem rawOperator_monomial_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : -(1 / 2 : ℝ) < z.re) :
    rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) z =
      z * (1 + z) / (n : ℂ) * deriv (rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k)) z +
        ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) z := by
  rw [rawOperator_monomial_eq_momentPoly hn (k + 1) hz,
    rawOperator_monomial_deriv hn k hz,
    rawOperator_monomial_eq_momentPoly hn k hz,
    momentPoly_eval_succ hn k z]

/-- **Lemma 1** (polynomiality and exact degree): for $n \ge 1$ and $k \in \mathbb{N}$,
$L_n(e_k)$ agrees on $\mathrm{Re}(z) > -1/2$ with a polynomial of exact degree $k$. -/
theorem exists_poly_natDegree_eq_rawOperator_monomial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree = k ∧
      ∀ z : ℂ, -(1 / 2 : ℝ) < z.re → rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) z = P.eval z :=
  ⟨momentPoly n k, natDegree_momentPoly hn k, fun _ hz ↦ rawOperator_monomial_eq_momentPoly hn k hz⟩

/-- Closed-form coefficients of the moment polynomials $T_{n,k}$ for $n \ge 1$ and $k \ge 1$:
$[X^j] T_{n,k} = \binom{n+j-1}{j} \binom{k-1}{j-1} \frac{k!}{n^k}$ for $1 \le j \le k$, and $0$
otherwise. -/
theorem momentPoly_coeff {n : ℕ} (hn : 1 ≤ n) : ∀ {k : ℕ}, 1 ≤ k → ∀ j : ℕ,
    (momentPoly n k).coeff j =
      if 1 ≤ j ∧ j ≤ k then
        ((Nat.choose (n + j - 1) j : ℂ) * (Nat.choose (k - 1) (j - 1) : ℂ) *
          (k.factorial : ℂ) / (n : ℂ) ^ k)
      else 0
  | 0, hk, _ => by omega
  | m + 1, _, j => by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    induction m generalizing j with
    | zero =>
      rw [momentPoly_one n]
      rcases eq_or_ne j 1 with rfl | hj1
      · simp [hn0]
      · rw [coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj1),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : j = 1) hj1)]
    | succ m ih =>
      set P := momentPoly n (m + 1)
      have hP_coeff : ∀ i : ℕ, P.coeff i = if 1 ≤ i ∧ i ≤ m + 1 then
          ((Nat.choose (n + i - 1) i : ℂ) * (Nat.choose m (i - 1) : ℂ) *
            ((m + 1).factorial : ℂ) / (n : ℂ) ^ (m + 1)) else 0 := by
        intro i
        simpa [P] using ih (by omega) i
      have hsucc : momentPoly n (m + 2) =
          Polynomial.C ((n : ℂ)⁻¹) * (Polynomial.X * P.derivative) +
            Polynomial.C ((n : ℂ)⁻¹) * (Polynomial.X * (Polynomial.X * P.derivative)) +
            Polynomial.X * P +
            Polynomial.C (((m + 1 : ℕ) : ℂ) / (n : ℂ)) * P := by
        rw [momentPoly_succ]
        ring
      rw [hsucc, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      cases j with
      | zero =>
        have hp0 : P.coeff 0 = 0 := by simp [hP_coeff]
        simp [hp0]
      | succ j' =>
        rw [coeff_X_mul, coeff_X_mul, coeff_X_mul, coeff_derivative]
        have hterm2 : (Polynomial.X * P.derivative).coeff j' = (j' : ℂ) * P.coeff j' := by
          cases j' with
          | zero => simp
          | succ j'' => simp [coeff_derivative, mul_comm]
        rw [hterm2]
        rcases eq_or_ne j' 0 with rfl | hj'0
        · have hp0 : P.coeff 0 = 0 := by simp [hP_coeff]
          have hp1 : P.coeff 1 = (n : ℂ) * ((m + 1).factorial : ℂ) / (n : ℂ) ^ (m + 1) := by
            rw [hP_coeff 1, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, by omega⟩ h)]
            simp
          rw [hp0, hp1, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, by omega⟩ h)]
          have hfac : ((m + 2).factorial : ℂ) = ((m : ℂ) + 2) * ((m + 1).factorial : ℂ) := by
            rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; push_cast; ring
          have hpow : (n : ℂ) ^ (m + 2) = (n : ℂ) ^ (m + 1) * (n : ℂ) := pow_succ (n : ℂ) (m + 1)
          simp only [Nat.add_sub_cancel, Nat.choose_one_right, Nat.sub_self,
            Nat.choose_zero_right, Nat.cast_one, mul_one, CharP.cast_eq_zero, zero_mul, add_zero,
            zero_add, hfac, hpow]
          push_cast
          field_simp [hn0]
          ring
        · rcases lt_trichotomy j' (m + 1) with hj_lt | rfl | hj_gt
          · have hlt1 : 1 ≤ j' ∧ j' ≤ m + 1 := ⟨by omega, by omega⟩
            have hlt2 : 1 ≤ j' + 1 ∧ j' + 1 ≤ m + 1 := ⟨by omega, by omega⟩
            have hlt3 : 1 ≤ j' + 1 ∧ j' + 1 ≤ m + 2 := ⟨by omega, by omega⟩
            rw [hP_coeff j', ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
              hP_coeff (j' + 1), ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt3 h)]
            have hc1 : ((n + j' : ℕ) : ℂ) * (Nat.choose (n + j' - 1) j' : ℂ) =
                ((j' + 1 : ℕ) : ℂ) * (Nat.choose (n + j') (j' + 1) : ℂ) := by
              have h := Nat.add_one_mul_choose_eq (n + j' - 1) j'
              rw [show n + j' - 1 + 1 = n + j' by omega] at h
              exact_mod_cast h.trans (mul_comm _ _)
            have hc2 : (j' : ℂ) * (Nat.choose m j' : ℂ) =
                ((m + 1 - j' : ℕ) : ℂ) * (Nat.choose m (j' - 1) : ℂ) := by
              have h' := Nat.choose_succ_right_eq m (j' - 1)
              rw [show j' - 1 + 1 = j' by omega, show m - (j' - 1) = m + 1 - j' by omega] at h'
              exact_mod_cast (mul_comm _ _).trans (h'.trans (mul_comm _ _))
            have hpas : (Nat.choose (m + 1) j' : ℂ) =
                (Nat.choose m j' : ℂ) + (Nat.choose m (j' - 1) : ℂ) := by
              obtain ⟨a, ha⟩ : ∃ a, j' = a + 1 := ⟨j' - 1, by omega⟩
              subst ha
              rw [Nat.add_sub_cancel, Nat.choose_succ_succ m a]
              push_cast; ring
            have hm_sub : ((m + 1 - j' : ℕ) : ℂ) = (m : ℂ) + 1 - (j' : ℂ) := by
              rw [Nat.cast_sub (by omega : j' ≤ m + 1)]; push_cast; ring
            have hc1' : ((n : ℂ) + (j' : ℂ)) * (Nat.choose (n + j' - 1) j' : ℂ) =
                ((j' : ℂ) + 1) * (Nat.choose (n + j') (j' + 1) : ℂ) := by
              simpa [Nat.cast_add, Nat.cast_one] using hc1
            have hc2' : (j' : ℂ) * (Nat.choose m j' : ℂ) =
                ((m : ℂ) + 1 - (j' : ℂ)) * (Nat.choose m (j' - 1) : ℂ) := by
              simpa [hm_sub] using hc2
            have hfac : ((m + 2).factorial : ℂ) = ((m : ℂ) + 2) * ((m + 1).factorial : ℂ) := by
              rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; push_cast; ring
            have hpow : (n : ℂ) ^ (m + 2) = (n : ℂ) ^ (m + 1) * (n : ℂ) := pow_succ (n : ℂ) (m + 1)
            have hchoose_sub : n + (j' + 1) - 1 = n + j' := by omega
            have hj_sub : j' + 1 - 1 = j' := by omega
            have hm_sub_nat : m + 2 - 1 = m + 1 := by omega
            rw [hchoose_sub, hj_sub, hm_sub_nat, hpas, hfac, hpow]
            set A₁ : ℂ := (Nat.choose (n + j') (j' + 1) : ℂ)
            set A₀ : ℂ := (Nat.choose (n + j' - 1) j' : ℂ)
            set B₁ : ℂ := (Nat.choose m j' : ℂ)
            set B₀ : ℂ := (Nat.choose m (j' - 1) : ℂ)
            set F : ℂ := ((m + 1).factorial : ℂ)
            set D : ℂ := (n : ℂ) ^ (m + 1)
            have hD : D ≠ 0 := pow_ne_zero _ hn0
            have hcomb :
                ((n : ℂ)⁻¹ * ((A₁ * B₁ * F / D) * ((j' : ℂ) + 1)) +
                  (n : ℂ)⁻¹ * ((j' : ℂ) * (A₀ * B₀ * F / D)) + (A₀ * B₀ * F / D) +
                  ((m + 1 : ℕ) : ℂ) / (n : ℂ) * (A₁ * B₁ * F / D)) =
                A₁ * (B₁ + B₀) * (((m : ℂ) + 2) * F) / (D * (n : ℂ)) := by
              have hstep : ((n : ℂ) + (j' : ℂ)) * A₀ = ((j' : ℂ) + 1) * A₁ := hc1'
              have hstep2 : (j' : ℂ) * B₁ = ((m : ℂ) + 1 - (j' : ℂ)) * B₀ := hc2'
              field_simp [hn0, hD]
              push_cast
              linear_combination F * B₀ * hstep + F * A₁ * hstep2
            exact hcomb
          · have hlt1 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨by omega, le_rfl⟩
            have hnot2 : ¬ (1 ≤ m + 2 ∧ m + 2 ≤ m + 1) := by omega
            have hlt3 : 1 ≤ m + 2 ∧ m + 2 ≤ m + 2 := ⟨by omega, le_rfl⟩
            rw [hP_coeff (m + 1), ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
              hP_coeff (m + 2), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt3 h)]
            have hchoose1 : (n + (m + 1)) * Nat.choose (n + m) (m + 1) =
                (m + 2) * Nat.choose (n + m + 1) (m + 2) := by
              have h := Nat.add_one_mul_choose_eq (n + m) (m + 1)
              rw [show n + m + 1 = n + (m + 1) by omega] at h ⊢
              linarith
            have hc1 : ((n : ℂ) + ((m : ℂ) + 1)) * (Nat.choose (n + m) (m + 1) : ℂ) =
                ((m : ℂ) + 2) * (Nat.choose (n + m + 1) (m + 2) : ℂ) := by
              exact_mod_cast hchoose1
            have hfac : ((m + 2).factorial : ℂ) = ((m : ℂ) + 2) * ((m + 1).factorial : ℂ) := by
              rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; push_cast; ring
            have hpow : (n : ℂ) ^ (m + 2) = (n : ℂ) ^ (m + 1) * (n : ℂ) := pow_succ (n : ℂ) (m + 1)
            have h1 : n + (m + 1) - 1 = n + m := by omega
            have h2 : n + (m + 2) - 1 = n + m + 1 := by omega
            have h3 : m + 2 - 1 = m + 1 := by omega
            have h4 : m + 1 - 1 = m := by omega
            rw [h1, h2, h3, h4, Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
              hfac, hpow]
            set A₀ : ℂ := (Nat.choose (n + m) (m + 1) : ℂ)
            set A₁ : ℂ := (Nat.choose (n + m + 1) (m + 2) : ℂ)
            set F : ℂ := ((m + 1).factorial : ℂ)
            set D : ℂ := (n : ℂ) ^ (m + 1)
            have hD : D ≠ 0 := pow_ne_zero _ hn0
            field_simp [hn0, hD]
            push_cast
            linear_combination F * hc1
          · have hnot1 : ¬ (1 ≤ j' ∧ j' ≤ m + 1) := by omega
            have hnot2 : ¬ (1 ≤ j' + 1 ∧ j' + 1 ≤ m + 1) := by omega
            have hnot3 : ¬ (1 ≤ j' + 1 ∧ j' + 1 ≤ m + 2) := by omega
            rw [hP_coeff j', ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
              hP_coeff (j' + 1), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3)]
            simp

/-! ### Polynomial Recurrences for Approximation Error and Voronovskaja Remainder -/

/-- The error polynomial $T_{n,k} - X^k$. -/
noncomputable def momentDiffPoly (n k : ℕ) : Polynomial ℂ :=
  momentPoly n k - Polynomial.X ^ k

/-- Unfolding lemma for `momentDiffPoly`. -/
theorem momentDiffPoly_def (n k : ℕ) :
    momentDiffPoly n k = momentPoly n k - Polynomial.X ^ k := by
  rfl

/-- Pointwise evaluation of `momentDiffPoly`. -/
@[simp]
theorem momentDiffPoly_eval (n k : ℕ) (z : ℂ) :
    (momentDiffPoly n k).eval z = (momentPoly n k).eval z - z ^ k := by
  simp [momentDiffPoly_def]

/-- At $k = 0$, $T_{n,0} - X^0 = 0$. -/
theorem momentDiffPoly_zero (n : ℕ) : momentDiffPoly n 0 = 0 := by simp [momentDiffPoly]

/-- At $k = 1$, $T_{n,1} - X^1 = 0$. -/
theorem momentDiffPoly_one (n : ℕ) : momentDiffPoly n 1 = 0 := by
  simp [momentDiffPoly]

/-- For $n \ge 1$, the degree of $T_{n,k} - X^k$ is at most $k$. -/
theorem natDegree_momentDiffPoly_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (momentDiffPoly n k).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_momentPoly hn k).le (natDegree_X_pow_le k))

/-- Pointwise evaluation recurrence for $T_{n,k}(z) - z^k$. -/
theorem momentDiffPoly_eval_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z : ℂ) :
    (momentDiffPoly n (k + 1)).eval z =
      z * (1 + z) / (n : ℂ) * (momentDiffPoly n k).derivative.eval z +
        ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentDiffPoly n k).eval z +
        (k : ℂ) / (n : ℂ) * z ^ k * (2 + z) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [momentDiffPoly, eval_sub, eval_pow, eval_X, derivative_sub, derivative_X_pow,
    eval_mul, eval_C]
  rw [momentPoly_eval_succ hn k z]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, sub_zero, zero_tsub, pow_zero, mul_one]
    field_simp [hn0]; ring
  | succ k =>
    rw [show k + 1 - 1 = k by omega]; push_cast; field_simp [hn0]; ring

/-- The Voronovskaja remainder polynomial
$E_{n,k}(X) = T_{n,k}(X) - X^k - \frac{k(k-1)}{2n}(X + 2) X^{k-1}$. -/
noncomputable def voronovskajaErrorPoly (n k : ℕ) : Polynomial ℂ :=
  momentPoly n k - Polynomial.X ^ k -
    Polynomial.C (((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) *
      (Polynomial.X + 2) * Polynomial.X ^ (k - 1)

/-- Unfolding lemma for `voronovskajaErrorPoly`. -/
theorem voronovskajaErrorPoly_def (n k : ℕ) :
    voronovskajaErrorPoly n k =
      momentPoly n k - Polynomial.X ^ k -
        Polynomial.C (((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) *
          (Polynomial.X + 2) * Polynomial.X ^ (k - 1) := by
  rfl

/-- Pointwise evaluation of `voronovskajaErrorPoly`. -/
@[simp]
theorem voronovskajaErrorPoly_eval (n k : ℕ) (z : ℂ) :
    (voronovskajaErrorPoly n k).eval z =
      (momentPoly n k).eval z - z ^ k -
        (((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1) := by
  simp [voronovskajaErrorPoly_def]

/-- The inhomogeneous polynomial $X_{n,k}(X)$ appearing in the recurrence for $E_{n,k}$. -/
noncomputable def voronovskajaRemPoly (n k : ℕ) : Polynomial ℂ :=
  Polynomial.C (1 / (2 * (n : ℂ) ^ 2)) * Polynomial.X ^ (k - 2) *
    (Polynomial.C (((k - 1) ^ 2 * (k - 2) : ℕ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ) * Polynomial.X +
      Polynomial.C ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ))

/-- Unfolding lemma for `voronovskajaRemPoly`. -/
theorem voronovskajaRemPoly_def (n k : ℕ) :
    voronovskajaRemPoly n k =
      Polynomial.C (1 / (2 * (n : ℂ) ^ 2)) * Polynomial.X ^ (k - 2) *
        (Polynomial.C (((k - 1) ^ 2 * (k - 2) : ℕ) : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ) * Polynomial.X +
          Polynomial.C ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `voronovskajaRemPoly`. -/
@[simp]
theorem voronovskajaRemPoly_eval (n k : ℕ) (z : ℂ) :
    (voronovskajaRemPoly n k).eval z =
      (1 / (2 * (n : ℂ) ^ 2)) * z ^ (k - 2) *
        ((((k - 1) ^ 2 * (k - 2) : ℕ) : ℂ) * z ^ 2 +
          ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ) * z +
          ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℂ)) := by
  simp [voronovskajaRemPoly_def]

/-- At $k = 0$, the Voronovskaja remainder polynomial $E_{n,0}$ vanishes. -/
theorem voronovskajaErrorPoly_zero (n : ℕ) : voronovskajaErrorPoly n 0 = 0 := by
  simp [voronovskajaErrorPoly]

/-- At $k = 1$, the Voronovskaja remainder polynomial $E_{n,1}$ vanishes. -/
theorem voronovskajaErrorPoly_one (n : ℕ) : voronovskajaErrorPoly n 1 = 0 := by
  simp [voronovskajaErrorPoly]

/-- For $n \ge 1$, the degree of $E_{n,k}$ is at most $k$. -/
theorem natDegree_voronovskajaErrorPoly_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (voronovskajaErrorPoly n k).natDegree ≤ k := by
  change (momentDiffPoly n k -
    Polynomial.C (((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) *
      (Polynomial.X + 2) * Polynomial.X ^ (k - 1)).natDegree ≤ k
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_momentDiffPoly_le hn k) ?_)
  cases k with
  | zero => simp
  | succ k =>
    rw [show k + 1 - 1 = k by omega]
    calc
      (Polynomial.C ((((k + 1) * k : ℕ) : ℂ) / (2 * (n : ℂ))) *
          (Polynomial.X + 2) * Polynomial.X ^ k).natDegree
        ≤ (Polynomial.C ((((k + 1) * k : ℕ) : ℂ) / (2 * (n : ℂ))) *
            (Polynomial.X + 2)).natDegree + (Polynomial.X ^ k : Polynomial ℂ).natDegree :=
          natDegree_mul_le
      _ ≤ (Polynomial.X + 2 : Polynomial ℂ).natDegree + k :=
          Nat.add_le_add (natDegree_C_mul_le _ _) (natDegree_X_pow_le k)
      _ ≤ 1 + k := Nat.add_le_add_right (natDegree_X_add_C (2 : ℂ)).le k
      _ = k + 1 := by omega

/-- Pointwise evaluation recurrence for the Voronovskaja remainder polynomial $E_{n,k}$ when
$n \ge 1$ and $k \ge 1$. -/
theorem voronovskajaErrorPoly_eval_succ {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (voronovskajaErrorPoly n (k + 1)).eval z =
      z * (1 + z) / (n : ℂ) * (voronovskajaErrorPoly n k).derivative.eval z +
        ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (voronovskajaErrorPoly n k).eval z +
        (voronovskajaRemPoly n (k + 1)).eval z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [voronovskajaErrorPoly_one n]
    simp only [voronovskajaErrorPoly, voronovskajaRemPoly, momentPoly_two n, eval_add, eval_sub,
      eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, derivative_zero, eval_zero, mul_zero,
      zero_add, Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_one, mul_one]
    field_simp [hn0]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    let c2 : ℂ := (((m + 2) * (m + 1) : ℕ) : ℂ) / (2 * (n : ℂ))
    let c3 : ℂ := (((m + 3) * (m + 2) : ℕ) : ℂ) / (2 * (n : ℂ))
    have hE_def : voronovskajaErrorPoly n (m + 2) =
        momentDiffPoly n (m + 2) -
          Polynomial.C c2 * (Polynomial.X + 2) * Polynomial.X ^ (m + 1) := by
      simp [voronovskajaErrorPoly, momentDiffPoly, c2]
    have hE_succ : voronovskajaErrorPoly n (m + 3) =
        momentDiffPoly n (m + 3) -
          Polynomial.C c3 * (Polynomial.X + 2) * Polynomial.X ^ (m + 2) := by
      simp [voronovskajaErrorPoly, momentDiffPoly, c3]
    have hderiv :
        (Polynomial.C c2 * (Polynomial.X + 2) * Polynomial.X ^ (m + 1)).derivative =
        Polynomial.C c2 * (Polynomial.X ^ (m + 1) +
          (Polynomial.X + 2) * (Polynomial.C ((m + 1 : ℕ) : ℂ) * Polynomial.X ^ m)) := by
      rw [mul_assoc, derivative_C_mul, derivative_mul, derivative_add, derivative_X,
        derivative_ofNat, add_zero, one_mul, derivative_X_pow]
      simp
    rw [hE_succ, hE_def, eval_sub, derivative_sub, hderiv, eval_sub, eval_sub,
      momentDiffPoly_eval_succ hn (m + 2) z]
    simp only [voronovskajaRemPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
      show 2 * (m + 3) - 3 = 2 * m + 3 by omega]
    dsimp only [c2, c3]
    rw [pow_succ z m, pow_add z m 2]
    push_cast
    field_simp [hn0]
    ring

end Papers.arxiv_1506_07010
