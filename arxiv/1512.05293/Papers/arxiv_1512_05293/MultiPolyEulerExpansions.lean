module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Hassan Jolany, Cristina
   B. Corcino, Takao Komatsu, "On Generalized Multi Poly-Euler and Multi Poly-Bernoulli
   Polynomials", arXiv:1512.05293v1, https://arxiv.org/abs/1512.05293v1. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05293.MultiPolyEuler

/-!
# Section 2 (Part II): Bernoulli, Frobenius–Euler, and Differential Recurrences

This module formalizes the remaining results of Section 2 of `arXiv:1512.05293`:
* **Theorem 2.4** (`\label{add4}`, `\eqref{add1eq33}`): higher-order Bernoulli expansion
  (`multiPolyEulerVal_eq_sum_higherOrderBernoulli` and
  `multiPolyEulerReal_eq_sum_higherOrderBernoulli`);
* **Theorem 2.5** (`\label{add5}`, `\eqref{add1eq44}` repaired): higher-order Frobenius–Euler
  expansion evaluated at $j / r$ in place of the misprinted $j$
  (`multiPolyEulerVal_eq_sum_frobeniusEuler` and `multiPolyEulerReal_eq_sum_frobeniusEuler`);
* **Theorem 2.1** (`\label{add1}`, `\eqref{add1eq1}`–`\eqref{add1eq4}`): single-index ($r = 1$,
  $c = e$) specializations of Theorems 2.2–2.5 (`polyEulerTwoParamReal_eq_sum_ascPochhammer`,
  `polyEulerTwoParamReal_eq_sum_descPochhammer`,
  `polyEulerTwoParamReal_eq_sum_higherOrderBernoulli`,
  `polyEulerTwoParamReal_eq_sum_frobeniusEuler`);
* **Theorem 2.6** (`\label{add6}`): formal generating-series differential recurrences
  for $k_r \ne 1$ and $k_r = 1$ (`multiPolyEulerSeries_deriv_recurrence` and
  `multiPolyEulerSeries_deriv_recurrence_concat_one`).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionTwoPartTwo

variable (K : Type*) [Field K] [CharZero K]

/-! ### Theorem 2.4 (`\label{add4}`, `\eqref{add1eq33}`): Higher-Order Bernoulli Expansion -/

/-- Shifted Stirling series $T_s(X) = \sum_{l=0}^\infty \frac{\{l+s\}_s}{\binom{l+s}{l}}
\frac{X^l}{l!}$ satisfying $X^s T_s(X) = (e^X - 1)^s$. -/
private noncomputable def shiftedStirlingSeries (s : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun l ↦
    ((Nat.stirlingSecond (l + s) s : K) / ((l + s).choose l : K)) / (l.factorial : K)

private lemma X_pow_mul_shiftedStirlingSeries (s : ℕ) :
    X ^ s * shiftedStirlingSeries K s = (exp K - 1) ^ s := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  ext m
  rw [coeff_X_pow_mul', coeff_smul, smul_eq_mul, coeff_stirlingSecondPow, map_div₀,
    map_natCast, map_natCast]
  split_ifs with hsm
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hsm
    rw [Nat.add_sub_cancel_left, shiftedStirlingSeries, coeff_mk]
    rw [Nat.add_comm s l]
    have hch : ((l + s).choose l : K) * (l.factorial : K) * (s.factorial : K) =
        ((l + s).factorial : K) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ l + s)
      rw [Nat.add_sub_cancel_left] at h1
      exact mod_cast h1
    have hl0 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hs0 : (s.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hch0 : ((l + s).choose l : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    rw [← hch]
    field_simp [hl0, hs0, hch0]
  · have hlt : m < s := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_div, mul_zero]

/-- **Theorem 2.4** (`\label{add4}`, `\eqref{add1eq33}`) in algebraic parameters:
$E_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \binom{n}{m} \sum_{l=0}^{n-m}
\frac{\binom{n-m}{l}}{\binom{l+s}{l}} \begin{Bmatrix} l+s \\ s \end{Bmatrix}
E_{n-m-l}^{(k)}(0; \alpha, \beta, 1) B_m^{(s)}(r\gamma x)$. -/
theorem multiPolyEulerVal_eq_sum_higherOrderBernoulli (k : List ℤ) (α β γ x : K) (s n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              multiPolyEulerVal K k α β 1 0 (n - m - l) *
              Polynomial.aeval (k.length * γ * x) (Polynomial.higherOrderBernoulli s m) := by
  have hber :
      (exp K - 1) ^ s * PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x) =
        X ^ s * rescale (k.length * γ * x) (exp K) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, ← mul_assoc, ← mul_pow,
      mul_comm (exp K - 1), bernoulliPowerSeries_mul_exp_sub_one]
  have hps :
      X ^ s * multiPolyEulerSeries K k α β γ x =
        X ^ s * (shiftedStirlingSeries K s *
          (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x) *
            multiPolyEulerSeries K k α β 1 0)) := by
    calc
      X ^ s * multiPolyEulerSeries K k α β γ x
          = multiPolyEulerSeries K k α β 1 0 *
              (X ^ s * rescale (k.length * γ * x) (exp K)) := by
            rw [multiPolyEulerSeries_eq_zero_mul_exp]
            ring
      _ = multiPolyEulerSeries K k α β 1 0 *
            ((exp K - 1) ^ s *
              PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x)) := by
            rw [← hber]
      _ = X ^ s * (shiftedStirlingSeries K s *
            (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x) *
              multiPolyEulerSeries K k α β 1 0)) := by
            rw [← X_pow_mul_shiftedStirlingSeries]
            ring
  have hps' :
      multiPolyEulerSeries K k α β γ x =
        shiftedStirlingSeries K s *
          (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x) *
            multiPolyEulerSeries K k α β 1 0) := by
    ext m
    have hm := congrArg (coeff (m + s)) hps
    simpa only [coeff_X_pow_mul, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel] using hm
  rw [multiPolyEulerVal_def, hps', coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hswap :
      (∑ l ∈ Finset.range (n + 1),
        (n.factorial : K) *
          (coeff l (shiftedStirlingSeries K s) *
            coeff (n - l)
              (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x) *
                multiPolyEulerSeries K k α β 1 0))) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              multiPolyEulerVal K k α β 1 0 (n - m - l) *
              Polynomial.aeval (k.length * γ * x) (Polynomial.higherOrderBernoulli s m) := by
    simp_rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    have hsigma :
        (∑ p ∈ (Finset.range (n + 1)).sigma (fun l ↦ Finset.range (n - l + 1)),
          (n.factorial : K) *
            (coeff p.1 (shiftedStirlingSeries K s) *
              (coeff p.2 (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x)) *
                coeff (n - p.1 - p.2) (multiPolyEulerSeries K k α β 1 0)))) =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (n - m + 1)),
          (n.choose p.1 : K) *
            ((((n - p.1).choose p.2 : K) / ((p.2 + s).choose p.2 : K)) *
              (Nat.stirlingSecond (p.2 + s) s : K) *
              multiPolyEulerVal K k α β 1 0 (n - p.1 - p.2) *
              Polynomial.aeval (k.length * γ * x) (Polynomial.higherOrderBernoulli s p.1)) := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨l, m⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
        dsimp at hp ⊢
        omega
      · rintro ⟨l₁, m₁⟩ _ ⟨l₂, m₂⟩ _ h
        cases h
        rfl
      · rintro ⟨m, l⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        dsimp at hp
        refine ⟨⟨l, m⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp
        omega
      · rintro ⟨l, m⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        dsimp at hp ⊢
        have hlm : l + m ≤ n := by omega
        rw [shiftedStirlingSeries, coeff_mk, PowerSeries.coeff_higherOrderBernoulliPoly,
          Algebra.smul_def, coeff_multiPolyEulerSeries, show n - l - m = n - m - l by omega]
        have hch1 := choose_factorial_ratio K n m (by omega)
        have hch2 := choose_factorial_ratio K (n - m) l (by omega)
        have hfact : (n.factorial : K) *
            ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹)) =
            (n.choose m : K) * ((n - m).choose l : K) := by
          calc
            (n.factorial : K) *
                ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹))
                = ((n.factorial : K) * ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹)) *
                    (((n - m).factorial : K) *
                      ((l.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹)) := by
                  have hnm0 : ((n - m).factorial : K) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  field_simp [hnm0]
            _ = (n.choose m : K) * ((n - m).choose l : K) := by rw [hch1, hch2]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          map_inv₀ (algebraMap ℚ K), map_natCast]
        calc
          (n.factorial : K) *
              (((Nat.stirlingSecond (l + s) s : K) * ((l + s).choose l : K)⁻¹ *
                  (l.factorial : K)⁻¹) *
                ((m.factorial : K)⁻¹ *
                    Polynomial.aeval (k.length * γ * x) (Polynomial.higherOrderBernoulli s m) *
                  (((n - m - l).factorial : K)⁻¹ *
                    multiPolyEulerVal K k α β 1 0 (n - m - l))))
              = ((n.factorial : K) *
                  ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹))) *
                  (((l + s).choose l : K)⁻¹ * (Nat.stirlingSecond (l + s) s : K) *
                    multiPolyEulerVal K k α β 1 0 (n - m - l) *
                    Polynomial.aeval (k.length * γ * x)
                      (Polynomial.higherOrderBernoulli s m)) := by ring
          _ = (n.choose m : K) *
                (((n - m).choose l : K) * ((l + s).choose l : K)⁻¹ *
                  (Nat.stirlingSecond (l + s) s : K) *
                  multiPolyEulerVal K k α β 1 0 (n - m - l) *
                  Polynomial.aeval (k.length * γ * x)
                    (Polynomial.higherOrderBernoulli s m)) := by
                rw [hfact]
                ring
    have hLHS :
        (∑ l ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n - l + 1),
            (n.factorial : K) *
              (coeff l (shiftedStirlingSeries K s) *
                (coeff m (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x)) *
                  coeff (n - l - m) (multiPolyEulerSeries K k α β 1 0)))) =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun l ↦ Finset.range (n - l + 1)),
          (n.factorial : K) *
            (coeff p.1 (shiftedStirlingSeries K s) *
              (coeff p.2 (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x)) *
                coeff (n - p.1 - p.2) (multiPolyEulerSeries K k α β 1 0))) :=
      (Finset.sum_sigma (Finset.range (n + 1)) (fun l ↦ Finset.range (n - l + 1))
        (fun p ↦ (n.factorial : K) *
          (coeff p.1 (shiftedStirlingSeries K s) *
            (coeff p.2 (PowerSeries.higherOrderBernoulliPoly (R := K) s (k.length * γ * x)) *
              coeff (n - p.1 - p.2) (multiPolyEulerSeries K k α β 1 0))))).symm
    simp only [Nat.succ_eq_add_one]
    rw [hLHS, hsigma, Finset.sum_sigma]
  exact hswap

/-- Real specialization of **Theorem 2.4** (`\label{add4}`, `\eqref{add1eq33}`). -/
theorem multiPolyEulerReal_eq_sum_higherOrderBernoulli (k : List ℤ) (x a b c : ℝ) (s n : ℕ) :
    multiPolyEulerReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : ℝ) / ((l + s).choose l : ℝ)) *
              (Nat.stirlingSecond (l + s) s : ℝ) *
              multiPolyEulerTwoParamReal k 0 a b (n - m - l) *
              Polynomial.aeval ((k.length : ℝ) * Real.log c * x)
                (Polynomial.higherOrderBernoulli s m) := by
  simp only [multiPolyEulerReal_def, multiPolyEulerTwoParamReal_eq_val]
  exact multiPolyEulerVal_eq_sum_higherOrderBernoulli ℝ k (Real.log a) (Real.log b) (Real.log c)
    x s n

/-! ### Theorem 2.5 (`\label{add5}`, `\eqref{add1eq44}` repaired): Frobenius–Euler Expansion -/

/-- **Theorem 2.5** (`\label{add5}`, `\eqref{add1eq44}` repaired with $j / r$) in algebraic
parameters for $r = k.\text{length} \ge 1$ and $\lambda \ne 1$:
$E_n^{(k)}(x; \alpha, \beta, \gamma) = \frac{1}{(1 - \lambda)^s} \sum_{m=0}^n \binom{n}{m}
\sum_{j=0}^s \binom{s}{j} (-\lambda)^{s-j} E_{n-m}^{(k)}(j / r; \alpha, \beta, 1)
H_m^{(s)}(r\gamma x; \lambda)$. -/
theorem multiPolyEulerVal_eq_sum_frobeniusEuler (k : List ℤ) (hk : k ≠ []) (α β γ x : K)
    {lam : K} (hlam : lam ≠ 1) (s n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : K) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : K) * (-lam) ^ (s - j) *
                multiPolyEulerVal K k α β 1 ((j : K) / (k.length : K)) (n - m) *
                frobeniusEulerVal K s lam (k.length * γ * x) m := by
  have hr0 : (k.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hk).ne'
  have h1lam : (1 - lam) ^ s ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr (Ne.symm hlam))
  have hbin : (exp K - C lam) ^ s =
      ∑ j ∈ Finset.range (s + 1),
        C ((s.choose j : K) * (-lam) ^ (s - j)) * rescale (j : K) (exp K) := by
    have hsub : exp K - C lam = exp K + C (-lam) := by
      rw [map_neg, sub_eq_add_neg]
    have hexp1 : exp K = rescale (1 : K) (exp K) := by simp
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hexp1]
    rw [rescale_exp_pow, mul_one, map_mul, map_pow, map_natCast]
    ring
  have hps :
      C ((1 - lam) ^ s) * multiPolyEulerSeries K k α β γ x =
        ∑ j ∈ Finset.range (s + 1),
          C ((s.choose j : K) * (-lam) ^ (s - j)) *
            (frobeniusEulerSeries K s lam (k.length * γ * x) *
              multiPolyEulerSeries K k α β 1 ((j : K) / (k.length : K))) := by
    calc
      C ((1 - lam) ^ s) * multiPolyEulerSeries K k α β γ x
          = multiPolyEulerSeries K k α β 1 0 *
              (C ((1 - lam) ^ s) * rescale (k.length * γ * x) (exp K)) := by
            rw [multiPolyEulerSeries_eq_zero_mul_exp]
            ring
      _ = multiPolyEulerSeries K k α β 1 0 *
            ((exp K - C lam) ^ s * frobeniusEulerSeries K s lam (k.length * γ * x)) := by
            rw [mul_frobeniusEulerSeries K hlam]
      _ = (∑ j ∈ Finset.range (s + 1),
            C ((s.choose j : K) * (-lam) ^ (s - j)) * rescale (j : K) (exp K)) *
            (frobeniusEulerSeries K s lam (k.length * γ * x) *
              multiPolyEulerSeries K k α β 1 0) := by
            rw [hbin]
            ring
      _ = ∑ j ∈ Finset.range (s + 1),
            C ((s.choose j : K) * (-lam) ^ (s - j)) *
              (frobeniusEulerSeries K s lam (k.length * γ * x) *
                (multiPolyEulerSeries K k α β 1 0 * rescale (j : K) (exp K))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ j ∈ Finset.range (s + 1),
            C ((s.choose j : K) * (-lam) ^ (s - j)) *
              (frobeniusEulerSeries K s lam (k.length * γ * x) *
                multiPolyEulerSeries K k α β 1 ((j : K) / (k.length : K))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have harg : (k.length : K) * 1 * ((j : K) / (k.length : K)) = (j : K) := by
              field_simp [hr0]
            rw [multiPolyEulerSeries_eq_zero_mul_exp K k α β 1 ((j : K) / (k.length : K)), harg]
  have hc := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * coeff n F) hps
  rw [coeff_C_mul, ← mul_assoc, mul_comm (n.factorial : K), mul_assoc,
    ← multiPolyEulerVal_def, map_sum, Finset.mul_sum] at hc
  apply mul_left_cancel₀ h1lam
  rw [← mul_assoc, mul_inv_cancel₀ h1lam, one_mul, hc]
  simp_rw [coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch := choose_factorial_ratio K n m hle
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_frobeniusEulerSeries, coeff_multiPolyEulerSeries]
  calc
    (n.factorial : K) *
        (((s.choose j : K) * (-lam) ^ (s - j)) *
          (((m.factorial : K)⁻¹ * frobeniusEulerVal K s lam (k.length * γ * x) m) *
            (((n - m).factorial : K)⁻¹ *
              multiPolyEulerVal K k α β 1 ((j : K) / (k.length : K)) (n - m))))
        = ((n.factorial : K) * ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹)) *
            ((s.choose j : K) * (-lam) ^ (s - j) *
              multiPolyEulerVal K k α β 1 ((j : K) / (k.length : K)) (n - m) *
              frobeniusEulerVal K s lam (k.length * γ * x) m) := by ring
    _ = (n.choose m : K) *
          ((s.choose j : K) * (-lam) ^ (s - j) *
            multiPolyEulerVal K k α β 1 ((j : K) / (k.length : K)) (n - m) *
            frobeniusEulerVal K s lam (k.length * γ * x) m) := by rw [hch]

/-- Real specialization of **Theorem 2.5** (`\label{add5}`, `\eqref{add1eq44}` repaired). -/
theorem multiPolyEulerReal_eq_sum_frobeniusEuler (k : List ℤ) (hk : k ≠ []) (x a b c : ℝ)
    {lam : ℝ} (hlam : lam ≠ 1) (s n : ℕ) :
    multiPolyEulerReal k x a b c n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : ℝ) * (-lam) ^ (s - j) *
                multiPolyEulerTwoParamReal k ((j : ℝ) / (k.length : ℝ)) a b (n - m) *
                frobeniusEulerVal ℝ s lam ((k.length : ℝ) * Real.log c * x) m := by
  simp only [multiPolyEulerReal_def, multiPolyEulerTwoParamReal_eq_val]
  exact multiPolyEulerVal_eq_sum_frobeniusEuler ℝ k hk (Real.log a) (Real.log b) (Real.log c)
    x hlam s n

/-! ### Theorem 2.1 (`\label{add1}`, `\eqref{add1eq1}`–`\eqref{add1eq4}`): Single-Index Case -/

/-- **Theorem 2.1, Eq. 1** (`\label{add1}`, `\eqref{add1eq1}`): single-index ($r = 1$, $c = e$)
rising-factorial Stirling expansion. -/
theorem polyEulerTwoParamReal_eq_sum_ascPochhammer (k₁ : ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyEulerTwoParamReal [k₁] x a b n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyEulerTwoParamReal [k₁] (-(m : ℝ)) a b (n - l) *
            (ascPochhammer ℝ m).eval x := by
  have h := multiPolyEulerReal_eq_sum_ascPochhammer [k₁] x a b (Real.exp 1) n
  rw [multiPolyEulerTwoParamReal_def]
  simpa [multiPolyEulerTwoParamReal_def, Real.log_exp] using h

/-- **Theorem 2.1, Eq. 2** (`\label{add1}`, `\eqref{add1eq2}`): single-index ($r = 1$, $c = e$)
falling-factorial Stirling expansion. -/
theorem polyEulerTwoParamReal_eq_sum_descPochhammer (k₁ : ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyEulerTwoParamReal [k₁] x a b n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyEulerTwoParamReal [k₁] 0 a b (n - l) *
            (descPochhammer ℝ m).eval x := by
  have h := multiPolyEulerReal_eq_sum_descPochhammer [k₁] x a b (Real.exp 1) n
  rw [multiPolyEulerTwoParamReal_def]
  simpa [multiPolyEulerTwoParamReal_def, Real.log_exp] using h

/-- **Theorem 2.1, Eq. 3** (`\label{add1}`, `\eqref{add1eq3}`): single-index ($r = 1$, $c = e$)
higher-order Bernoulli expansion. -/
theorem polyEulerTwoParamReal_eq_sum_higherOrderBernoulli (k₁ : ℤ) (x a b : ℝ) (s n : ℕ) :
    multiPolyEulerTwoParamReal [k₁] x a b n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : ℝ) / ((l + s).choose l : ℝ)) *
              (Nat.stirlingSecond (l + s) s : ℝ) *
              multiPolyEulerTwoParamReal [k₁] 0 a b (n - m - l) *
              Polynomial.aeval x (Polynomial.higherOrderBernoulli s m) := by
  have h := multiPolyEulerReal_eq_sum_higherOrderBernoulli [k₁] x a b (Real.exp 1) s n
  rw [multiPolyEulerTwoParamReal_def]
  simpa [multiPolyEulerTwoParamReal_def, Real.log_exp] using h

/-- **Theorem 2.1, Eq. 4** (`\label{add1}`, `\eqref{add1eq4}`): single-index ($r = 1$, $c = e$)
higher-order Frobenius–Euler expansion. -/
theorem polyEulerTwoParamReal_eq_sum_frobeniusEuler (k₁ : ℤ) (x a b : ℝ)
    {lam : ℝ} (hlam : lam ≠ 1) (s n : ℕ) :
    multiPolyEulerTwoParamReal [k₁] x a b n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : ℝ) * (-lam) ^ (s - j) *
                multiPolyEulerTwoParamReal [k₁] (j : ℝ) a b (n - m) *
                frobeniusEulerVal ℝ s lam x m := by
  have h := multiPolyEulerReal_eq_sum_frobeniusEuler [k₁] (List.cons_ne_nil _ _)
    x a b (Real.exp 1) hlam s n
  rw [multiPolyEulerTwoParamReal_def]
  simpa [multiPolyEulerTwoParamReal_def, Real.log_exp] using h

/-! ### Theorem 2.6 (`\label{add6}`): Formal Differential Recurrences -/

private lemma derivative_rescale_exp (c : K) :
    d⁄dX (rescale c (exp K)) = C c * rescale c (exp K) := by
  ext m
  rw [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, coeff_rescale, coeff_exp]
  rw [map_div₀, map_one, map_natCast, map_div₀, map_one, map_natCast,
    Nat.factorial_succ m, Nat.cast_mul, pow_succ]
  have hm0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hf0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hm0, hf0]

private lemma derivative_subst_one_sub_rescale_exp (F : K⟦X⟧) (c : K) :
    d⁄dX (F.subst (1 - rescale (-c) (exp K))) =
      C c * rescale (-c) (exp K) * ((d⁄dX F).subst (1 - rescale (-c) (exp K))) := by
  have hG : MvPowerSeries.constantCoeff (1 - rescale (-c) (exp K)) = 0 := by
    rw [← constantCoeff_eq, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hsub : HasSubst (1 - rescale (-c) (exp K)) := HasSubst.of_constantCoeff_zero hG
  rw [derivative_subst hsub, map_sub, derivative_one, zero_sub, derivative_rescale_exp]
  simp only [map_neg]
  ring

/-- **Theorem 2.6, First Case** (`\label{add6}` repaired): for any index tuple $k' ++ [k_r]$,
the formal generating series $\mathcal{E}^{(k)}(x; \alpha, \beta, \gamma; X)$ satisfies
$(1 - e^{-(\alpha+\beta)X})(e^{-\alpha X} + e^{\beta X})
\bigl(\frac{\mathrm{d}}{\mathrm{d}X} \mathcal{E}^{(k)}(x) - r\gamma x \mathcal{E}^{(k)}(x)\bigr) =
(\alpha+\beta) e^{-(\alpha+\beta)X} (e^{-\alpha X} + e^{\beta X})
\mathcal{E}^{(k' ++ [k_r - 1])}(x) -
r(1 - e^{-(\alpha+\beta)X})(-\alpha e^{-\alpha X} + \beta e^{\beta X}) \mathcal{E}^{(k)}(x)$. -/
theorem multiPolyEulerSeries_deriv_recurrence (k' : List ℤ) (k_r : ℤ) (α β γ x : K) :
    let k := k' ++ [k_r]
    let r : ℕ := k.length
    let U : K⟦X⟧ := 1 - rescale (-(α + β)) (exp K)
    let D : K⟦X⟧ := rescale (-α) (exp K) + rescale β (exp K)
    U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x) =
      C (α + β) * rescale (-(α + β)) (exp K) * D *
          multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x -
        C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x := by
  intro k r U D
  have hr_eq : (k' ++ [k_r - 1]).length = r := by simp [r, k]
  have hD0 : constantCoeff (D ^ r) ≠ 0 := constantCoeff_eulerDenom_ne_zero K r α β
  have hmul := mul_multiPolyEulerSeries K k α β γ x
  have hmul_prev := mul_multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x
  rw [hr_eq] at hmul_prev
  have hderiv := congrArg d⁄dX hmul
  have h2 : d⁄dX (2 : K⟦X⟧) = 0 := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, derivative_C]
  rw [Derivation.leibniz, derivative_pow, Derivation.leibniz, Derivation.leibniz,
    derivative_subst_one_sub_rescale_exp, derivative_rescale_exp, h2,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hderiv
  have hD_deriv : d⁄dX D = C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K) := by
    dsimp [D]
    rw [map_add, derivative_rescale_exp, derivative_rescale_exp]
  rw [hD_deriv] at hderiv
  have hpoly_df : U * ((d⁄dX (multiPolylogTupleSeries K k)).subst U) =
      (multiPolylogTupleSeries K (k' ++ [k_r - 1])).subst U := by
    have hU0 : MvPowerSeries.constantCoeff U = 0 := by
      rw [← constantCoeff_eq, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
    have hsubU : HasSubst U := HasSubst.of_constantCoeff_zero hU0
    have h1 := congrArg (fun F : K⟦X⟧ ↦ F.subst U)
      (X_mul_derivative_multiPolylogTupleSeries_concat K k' k_r)
    rw [subst_mul hsubU, subst_X hsubU] at h1
    exact h1
  have hstep :
      D ^ r * (U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) =
      D ^ r * (C (α + β) * rescale (-(α + β)) (exp K) * D *
          multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x -
        C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x) := by
    have hD_pow : D ^ r = D ^ (r - 1) * D := by
      have hr_pos : 1 ≤ r := by simp [r, k]
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    calc
      D ^ r * (U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x))
          = U * D * (D ^ r * d⁄dX (multiPolyEulerSeries K k α β γ x)) -
              C ((r : K) * γ * x) * U * D *
                (D ^ r * multiPolyEulerSeries K k α β γ x) := by ring
      _ = U * D * ((2 : K⟦X⟧) * (C (α + β) * rescale (-(α + β)) (exp K) *
              ((d⁄dX (multiPolylogTupleSeries K k)).subst U)) *
              rescale ((r : K) * γ * x) (exp K) +
            (2 : K⟦X⟧) * ((multiPolylogTupleSeries K k).subst U) *
              (C ((r : K) * γ * x) * rescale ((r : K) * γ * x) (exp K)) -
            (r : K⟦X⟧) * D ^ (r - 1) *
              (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
              multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * U * D *
            ((2 : K⟦X⟧) * ((multiPolylogTupleSeries K k).subst U) *
              rescale ((r : K) * γ * x) (exp K)) := by
            rw [hmul]
            linear_combination U * D * hderiv
      _ = C (α + β) * rescale (-(α + β)) (exp K) * D *
            ((2 : K⟦X⟧) * ((multiPolylogTupleSeries K (k' ++ [k_r - 1])).subst U) *
              rescale ((r : K) * γ * x) (exp K)) -
          C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            ((D ^ (r - 1) * D) * multiPolyEulerSeries K k α β γ x) := by
            rw [← hpoly_df, ← map_natCast C r]
            ring
      _ = D ^ r * (C (α + β) * rescale (-(α + β)) (exp K) * D *
            multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x -
          C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            multiPolyEulerSeries K k α β γ x) := by
            rw [← hD_pow, ← hmul_prev]
            ring
  have hinv := PowerSeries.inv_mul_cancel (D ^ r) hD0
  calc
    U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)
        = ((D ^ r)⁻¹ * D ^ r) *
            (U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
              C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) := by
          rw [hinv, one_mul]
    _ = (D ^ r)⁻¹ *
          (D ^ r * (U * D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
            C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x))) := by rw [mul_assoc]
    _ = (D ^ r)⁻¹ *
          (D ^ r * (C (α + β) * rescale (-(α + β)) (exp K) * D *
            multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x -
          C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            multiPolyEulerSeries K k α β γ x)) := by rw [hstep]
    _ = C (α + β) * rescale (-(α + β)) (exp K) * D *
          multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x -
        C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x := by
          rw [← mul_assoc, hinv, one_mul]

/-- **Theorem 2.6, Second Case ($k_r = 1$)** (`\label{add6}` repaired): when $k = k' ++ [1]$,
$(e^{-\alpha X} + e^{\beta X})
\bigl(\frac{\mathrm{d}}{\mathrm{d}X} \mathcal{E}^{(k' ++ [1])}(x) -
r\gamma x \mathcal{E}^{(k' ++ [1])}(x)\bigr) =
(\alpha+\beta) e^{\gamma x X} \mathcal{E}^{(k')}(x) -
r(-\alpha e^{-\alpha X} + \beta e^{\beta X}) \mathcal{E}^{(k' ++ [1])}(x)$. -/
theorem multiPolyEulerSeries_deriv_recurrence_concat_one (k' : List ℤ) (α β γ x : K) :
    let k := k' ++ [1]
    let r : ℕ := k.length
    let D : K⟦X⟧ := rescale (-α) (exp K) + rescale β (exp K)
    D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x) =
      C (α + β) * rescale (γ * x) (exp K) * multiPolyEulerSeries K k' α β γ x -
        C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x := by
  intro k r D
  let U : K⟦X⟧ := 1 - rescale (-(α + β)) (exp K)
  have hr_eq : r = k'.length + 1 := by simp [r, k]
  have hD0 : constantCoeff (D ^ k'.length) ≠ 0 :=
    constantCoeff_eulerDenom_ne_zero K k'.length α β
  have hmul := mul_multiPolyEulerSeries K k α β γ x
  have hmul_short := mul_multiPolyEulerSeries K k' α β γ x
  have hderiv := congrArg d⁄dX hmul
  have h2 : d⁄dX (2 : K⟦X⟧) = 0 := by
    rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, derivative_C]
  rw [Derivation.leibniz, derivative_pow, Derivation.leibniz, Derivation.leibniz,
    derivative_subst_one_sub_rescale_exp, derivative_rescale_exp, h2,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hderiv
  have hD_deriv : d⁄dX D = C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K) := by
    dsimp [D]
    rw [map_add, derivative_rescale_exp, derivative_rescale_exp]
  rw [hD_deriv] at hderiv
  have hpoly_df1 : rescale (-(α + β)) (exp K) * ((d⁄dX (multiPolylogTupleSeries K k)).subst U) =
      (multiPolylogTupleSeries K k').subst U := by
    have hU0 : MvPowerSeries.constantCoeff U = 0 := by
      rw [← constantCoeff_eq, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
    have hsubU : HasSubst U := HasSubst.of_constantCoeff_zero hU0
    have h1 := congrArg (fun F : K⟦X⟧ ↦ F.subst U)
      (one_sub_X_mul_derivative_multiPolylogTupleSeries_concat_one K k')
    rw [subst_mul hsubU, subst_sub hsubU,
      show (1 : K⟦X⟧).subst U = 1 by
        rw [PowerSeries.subst, ← MvPowerSeries.substAlgHom_apply (HasSubst.const hsubU), map_one],
      subst_X hsubU] at h1
    have h1U : (1 : K⟦X⟧) - U = rescale (-(α + β)) (exp K) := by
      dsimp [U]
      ring
    rwa [h1U] at h1
  have hD_pow : D ^ r = D ^ k'.length * D := by
    rw [hr_eq, pow_succ]
  have hD_sub : D ^ (r - 1) = D ^ k'.length := by
    rw [hr_eq, Nat.add_sub_cancel]
  have hstep :
      D ^ k'.length * (D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) =
      D ^ k'.length * (C (α + β) * rescale (γ * x) (exp K) *
          multiPolyEulerSeries K k' α β γ x -
        C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x) := by
    have hexp_arg : (r : K) * γ * x = (k'.length : K) * γ * x + γ * x := by
      rw [hr_eq]
      push_cast
      ring
    calc
      D ^ k'.length * (D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x))
          = D ^ r * d⁄dX (multiPolyEulerSeries K k α β γ x) -
              C ((r : K) * γ * x) * (D ^ r * multiPolyEulerSeries K k α β γ x) := by
            rw [hD_pow]
            ring
      _ = (2 : K⟦X⟧) * (C (α + β) * rescale (-(α + β)) (exp K) *
              ((d⁄dX (multiPolylogTupleSeries K k)).subst U)) *
              rescale ((r : K) * γ * x) (exp K) +
            (2 : K⟦X⟧) * ((multiPolylogTupleSeries K k).subst U) *
              (C ((r : K) * γ * x) * rescale ((r : K) * γ * x) (exp K)) -
            (r : K⟦X⟧) * D ^ (r - 1) *
              (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
              multiPolyEulerSeries K k α β γ x -
          C ((r : K) * γ * x) *
            ((2 : K⟦X⟧) * ((multiPolylogTupleSeries K k).subst U) *
              rescale ((r : K) * γ * x) (exp K)) := by
            rw [hmul]
            linear_combination hderiv
      _ = C (α + β) * rescale (γ * x) (exp K) *
            ((2 : K⟦X⟧) * ((multiPolylogTupleSeries K k').subst U) *
              rescale ((k'.length : K) * γ * x) (exp K)) -
          C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            (D ^ k'.length * multiPolyEulerSeries K k α β γ x) := by
            rw [← hpoly_df1, ← map_natCast C r, hD_sub, hexp_arg,
              ← PowerSeries.exp_mul_exp_eq_exp_add]
            ring
      _ = D ^ k'.length * (C (α + β) * rescale (γ * x) (exp K) *
            multiPolyEulerSeries K k' α β γ x -
          C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            multiPolyEulerSeries K k α β γ x) := by
            rw [← hmul_short]
            ring
  have hinv := PowerSeries.inv_mul_cancel (D ^ k'.length) hD0
  calc
    D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)
        = ((D ^ k'.length)⁻¹ * D ^ k'.length) *
            (D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
              C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) := by
          rw [hinv, one_mul]
    _ = (D ^ k'.length)⁻¹ *
          (D ^ k'.length * (D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
            C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x))) := by rw [mul_assoc]
    _ = (D ^ k'.length)⁻¹ *
          (D ^ k'.length * (C (α + β) * rescale (γ * x) (exp K) *
            multiPolyEulerSeries K k' α β γ x -
          C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
            multiPolyEulerSeries K k α β γ x)) := by rw [hstep]
    _ = C (α + β) * rescale (γ * x) (exp K) * multiPolyEulerSeries K k' α β γ x -
        C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) *
          multiPolyEulerSeries K k α β γ x := by
          rw [← mul_assoc, hinv, one_mul]

private lemma factorial_mul_coeff_sub_deriv_multiPolyEulerSeries
    (k : List ℤ) (α β γ x : K) (n : ℕ) :
    (n.factorial : K) *
      coeff n (d⁄dX (multiPolyEulerSeries K k α β γ x) -
        C ((k.length : K) * γ * x) * multiPolyEulerSeries K k α β γ x) =
      multiPolyEulerVal K k α β γ x (n + 1) -
        (k.length : K) * γ * x * multiPolyEulerVal K k α β γ x n := by
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn10 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [map_sub, coeff_derivative, coeff_C_mul, coeff_multiPolyEulerSeries,
    coeff_multiPolyEulerSeries, mul_sub, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hn0, hn10]
  push_cast
  ring

private lemma choose_factorial_mul_eq (n ν : ℕ) (hν : ν ≤ n) :
    (n.factorial : K) = (n.choose ν : K) * (ν.factorial : K) * ((n - ν).factorial : K) := by
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hν).symm

/-- Repaired `[X^n]` coefficient recurrence for **Theorem 2.6, First Case** (`\label{add6}`):
finite binomial convolution identity relating
$E_{\nu+1}^{(k)}(x; \alpha, \beta, \gamma) - r\gamma x E_\nu^{(k)}(x; \alpha, \beta, \gamma)$
to $E_\nu^{(k' ++ [k_r - 1])}(x; \alpha, \beta, \gamma)$ without the divergent infinite $j$-series
of the preprint's displayed coefficient formula. -/
theorem multiPolyEulerVal_deriv_recurrence (k' : List ℤ) (k_r : ℤ) (α β γ x : K) (n : ℕ) :
    let k := k' ++ [k_r]
    let r : ℕ := k.length
    let U : K⟦X⟧ := 1 - rescale (-(α + β)) (exp K)
    let D : K⟦X⟧ := rescale (-α) (exp K) + rescale β (exp K)
    ∑ ν ∈ Finset.range (n + 1),
      (n.choose ν : K) * ((n - ν).factorial : K) * coeff (n - ν) (U * D) *
        (multiPolyEulerVal K k α β γ x (ν + 1) -
          (r : K) * γ * x * multiPolyEulerVal K k α β γ x ν) =
      (α + β) *
        ∑ ν ∈ Finset.range (n + 1),
          (n.choose ν : K) * ((n - ν).factorial : K) *
            coeff (n - ν) (rescale (-(α + β)) (exp K) * D) *
            multiPolyEulerVal K (k' ++ [k_r - 1]) α β γ x ν -
      (r : K) *
        ∑ ν ∈ Finset.range (n + 1),
          (n.choose ν : K) * ((n - ν).factorial : K) *
            coeff (n - ν) (U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
            multiPolyEulerVal K k α β γ x ν := by
  intro k r U D
  have hser := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * coeff n F)
    (multiPolyEulerSeries_deriv_recurrence K k' k_r α β γ x)
  rw [map_sub, coeff_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (U * D) *
        coeff b (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (C (α + β) * rescale (-(α + β)) (exp K) * D) *
        coeff b (multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a
          (C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
        coeff b (multiPolyEulerSeries K k α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a (U * D) *
        coeff (n - a) (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a (C (α + β) * rescale (-(α + β)) (exp K) * D) *
        coeff (n - a) (multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a
          (C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
        coeff (n - a) (multiPolyEulerSeries K k α β γ x)),
    mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hser
  have hterm1 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν) (U * D) *
          coeff (n - (n - ν)) (d⁄dX (multiPolyEulerSeries K k α β γ x) -
            C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) =
      (n.choose ν : K) * ((n - ν).factorial : K) * coeff (n - ν) (U * D) *
        (multiPolyEulerVal K k α β γ x (ν + 1) -
          (r : K) * γ * x * multiPolyEulerVal K k α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [Nat.sub_sub_self hνle,
      ← factorial_mul_coeff_sub_deriv_multiPolyEulerSeries K k α β γ x ν,
      choose_factorial_mul_eq K n ν hνle]
    ring
  have hterm2 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν) (C (α + β) * rescale (-(α + β)) (exp K) * D) *
          coeff (n - (n - ν)) (multiPolyEulerSeries K (k' ++ [k_r - 1]) α β γ x)) =
      (α + β) * ((n.choose ν : K) * ((n - ν).factorial : K) *
        coeff (n - ν) (rescale (-(α + β)) (exp K) * D) *
        multiPolyEulerVal K (k' ++ [k_r - 1]) α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hν0 : (ν.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
    rw [Nat.sub_sub_self hνle, mul_assoc (C (α + β)), coeff_C_mul, coeff_multiPolyEulerSeries,
      choose_factorial_mul_eq K n ν hνle]
    field_simp [hν0]
  have hterm3 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν)
            (C (r : K) * U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
          coeff (n - (n - ν)) (multiPolyEulerSeries K k α β γ x)) =
      (r : K) * ((n.choose ν : K) * ((n - ν).factorial : K) *
        coeff (n - ν) (U * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
        multiPolyEulerVal K k α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hν0 : (ν.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
    rw [Nat.sub_sub_self hνle, mul_assoc (C (r : K)), coeff_C_mul, coeff_multiPolyEulerSeries,
      choose_factorial_mul_eq K n ν hνle]
    field_simp [hν0]
  rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2, Finset.sum_congr rfl hterm3,
    ← Finset.mul_sum, ← Finset.mul_sum] at hser
  exact hser

/-- Repaired `[X^n]` coefficient recurrence for **Theorem 2.6, Second Case ($k_r = 1$)**
(`\label{add6}`): finite binomial convolution identity relating
$E_{\nu+1}^{(k' ++ [1])}(x; \alpha, \beta, \gamma) -
r\gamma x E_\nu^{(k' ++ [1])}(x; \alpha, \beta, \gamma)$
to $E_\nu^{(k')}(x; \alpha, \beta, \gamma)$ without the divergent infinite $j$-series of the
preprint's displayed coefficient formula. -/
theorem multiPolyEulerVal_deriv_recurrence_concat_one (k' : List ℤ) (α β γ x : K) (n : ℕ) :
    let k := k' ++ [1]
    let r : ℕ := k.length
    ∑ ν ∈ Finset.range (n + 1),
      (n.choose ν : K) * ((-α) ^ (n - ν) + β ^ (n - ν)) *
        (multiPolyEulerVal K k α β γ x (ν + 1) -
          (r : K) * γ * x * multiPolyEulerVal K k α β γ x ν) =
      (α + β) *
        ∑ ν ∈ Finset.range (n + 1),
          (n.choose ν : K) * (γ * x) ^ (n - ν) * multiPolyEulerVal K k' α β γ x ν -
      (r : K) *
        ∑ ν ∈ Finset.range (n + 1),
          (n.choose ν : K) * (-α * (-α) ^ (n - ν) + β * β ^ (n - ν)) *
            multiPolyEulerVal K k α β γ x ν := by
  intro k r
  let D : K⟦X⟧ := rescale (-α) (exp K) + rescale β (exp K)
  have hser := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * coeff n F)
    (multiPolyEulerSeries_deriv_recurrence_concat_one K k' α β γ x)
  change (n.factorial : K) *
    coeff n (D * (d⁄dX (multiPolyEulerSeries K k α β γ x) -
      C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) = _ at hser
  rw [map_sub, coeff_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a D *
        coeff b (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (C (α + β) * rescale (γ * x) (exp K)) *
        coeff b (multiPolyEulerSeries K k' α β γ x)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a
          (C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
        coeff b (multiPolyEulerSeries K k α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a D *
        coeff (n - a) (d⁄dX (multiPolyEulerSeries K k α β γ x) -
          C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a (C (α + β) * rescale (γ * x) (exp K)) *
        coeff (n - a) (multiPolyEulerSeries K k' α β γ x)),
    ← Finset.sum_flip
      (fun a ↦ coeff a
          (C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
        coeff (n - a) (multiPolyEulerSeries K k α β γ x)),
    mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hser
  have hD_coeff : ∀ m : ℕ, (m.factorial : K) * coeff m D = (-α) ^ m + β ^ m := by
    intro m
    dsimp [D]
    rw [map_add, coeff_rescale, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_add]
    have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]
  have hD'_coeff : ∀ m : ℕ,
      (m.factorial : K) * coeff m (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K)) =
        -α * (-α) ^ m + β * β ^ m := by
    intro m
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp,
      map_div₀, map_one, map_natCast, mul_add]
    have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]
  have hE_coeff : ∀ m : ℕ,
      (m.factorial : K) * coeff m (rescale (γ * x) (exp K)) = (γ * x) ^ m := by
    intro m
    rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
    have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]
  have hterm1 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν) D *
          coeff (n - (n - ν)) (d⁄dX (multiPolyEulerSeries K k α β γ x) -
            C ((r : K) * γ * x) * multiPolyEulerSeries K k α β γ x)) =
      (n.choose ν : K) * ((-α) ^ (n - ν) + β ^ (n - ν)) *
        (multiPolyEulerVal K k α β γ x (ν + 1) -
          (r : K) * γ * x * multiPolyEulerVal K k α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [Nat.sub_sub_self hνle,
      ← factorial_mul_coeff_sub_deriv_multiPolyEulerSeries K k α β γ x ν,
      choose_factorial_mul_eq K n ν hνle, ← hD_coeff (n - ν)]
    ring
  have hterm2 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν) (C (α + β) * rescale (γ * x) (exp K)) *
          coeff (n - (n - ν)) (multiPolyEulerSeries K k' α β γ x)) =
      (α + β) * ((n.choose ν : K) * (γ * x) ^ (n - ν) *
        multiPolyEulerVal K k' α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hν0 : (ν.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
    rw [Nat.sub_sub_self hνle, coeff_C_mul, coeff_multiPolyEulerSeries,
      choose_factorial_mul_eq K n ν hνle, ← hE_coeff (n - ν)]
    field_simp [hν0]
  have hterm3 : ∀ ν ∈ Finset.range (n + 1),
      (n.factorial : K) *
        (coeff (n - ν)
            (C (r : K) * (C (-α) * rescale (-α) (exp K) + C β * rescale β (exp K))) *
          coeff (n - (n - ν)) (multiPolyEulerSeries K k α β γ x)) =
      (r : K) * ((n.choose ν : K) * (-α * (-α) ^ (n - ν) + β * β ^ (n - ν)) *
        multiPolyEulerVal K k α β γ x ν) := by
    intro ν hν
    have hνle : ν ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    have hν0 : (ν.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
    rw [Nat.sub_sub_self hνle, coeff_C_mul, coeff_multiPolyEulerSeries,
      choose_factorial_mul_eq K n ν hνle, ← hD'_coeff (n - ν)]
    field_simp [hν0]
  rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2, Finset.sum_congr rfl hterm3,
    ← Finset.mul_sum, ← Finset.mul_sum] at hser
  exact hser

end SectionTwoPartTwo

end Papers.arxiv_1512_05293
