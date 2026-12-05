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

public import Papers.arxiv_1512_05293.Basic

/-!
# Section 2 (Part I): Generalized Multi Poly-Euler Stirling–Pochhammer Expansions

This module formalizes Theorems 2.2 and 2.3 of Section 2 of `arXiv:1512.05293` (with Theorems 2.4,
2.5, 2.1, and 2.6 in `Papers.arxiv_1512_05293.MultiPolyEulerExpansions`):
* **Theorem 2.2** (`\label{add2}`, `\eqref{add1eq11}`): rising-factorial Stirling expansion of
  $E_n^{(k_1,\dots,k_r)}(x; \alpha, \beta, \gamma)$ (`multiPolyEulerVal_eq_sum_ascPochhammer` and
  real specialization `multiPolyEulerReal_eq_sum_ascPochhammer`);
* **Theorem 2.3** (`\label{add3}`, `\eqref{add1eq22}` repaired): falling-factorial Stirling
  expansion with $(x)_m$ in place of the misprinted $(x)^{(m)}$
  (`multiPolyEulerVal_eq_sum_descPochhammer` and `multiPolyEulerReal_eq_sum_descPochhammer`).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionTwo

variable (K : Type*) [Field K] [CharZero K]

/-! ### Helper identities for Stirling expansions and Pochhammer evaluations -/

private lemma coeff_stirlingSecondPow_rescale (c : K) (m l : ℕ) :
    coeff l (rescale c (stirlingSecondPow K m)) =
      c ^ l * ((Nat.stirlingSecond l m : K) / (l.factorial : K)) := by
  rw [coeff_rescale, coeff_stirlingSecondPow, map_div₀, map_natCast, map_natCast]

omit [CharZero K] in
private lemma ascPochhammer_eval_neg_natCast (m s : ℕ) :
    (ascPochhammer K m).eval (-(s : K)) =
      (-1 : K) ^ m * (m.factorial : K) * (s.choose m : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    by_cases hms : m < s
    · have hch : (s.choose (m + 1) : K) * ((m : K) + 1) =
          (s.choose m : K) * ((s : K) - (m : K)) := by
        have hnat : s.choose (m + 1) * (m + 1) = s.choose m * (s - m) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ s)
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ s)
          have hsub : s - m = (s - (m + 1)) + 1 := by omega
          rw [Nat.factorial_succ m] at h1
          rw [hsub, Nat.factorial_succ (s - (m + 1))] at h2
          ring_nf at h1 h2
          have hpos : 0 < m.factorial * (s - (1 + m)).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)
          refine Nat.eq_of_mul_eq_mul_right hpos ?_
          rw [hsub, show m + 1 = 1 + m by omega, show s - (1 + m) + 1 = 1 + (s - (1 + m)) by omega]
          ring_nf
          linear_combination h1 - h2
        have hcast : ((s.choose (m + 1) * (m + 1) : ℕ) : K) =
            ((s.choose m * (s - m) : ℕ) : K) := congrArg Nat.cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : m ≤ s)] at hcast
        exact hcast
      rw [Nat.factorial_succ m, pow_succ]
      push_cast
      linear_combination (-1 : K) ^ m * (m.factorial : K) * hch
    · have hge : s ≤ m := by omega
      have hch1 : s.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch1, Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · ring
      · have hch0 : s.choose m = 0 := Nat.choose_eq_zero_of_lt hlt
        rw [hch0, Nat.cast_zero]
        ring

omit [CharZero K] in
private lemma descPochhammer_eval_natCast (m s : ℕ) :
    (descPochhammer K m).eval (s : K) =
      (m.factorial : K) * (s.choose m : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    by_cases hms : m < s
    · have hch : (s.choose (m + 1) : K) * ((m : K) + 1) =
          (s.choose m : K) * ((s : K) - (m : K)) := by
        have hnat : s.choose (m + 1) * (m + 1) = s.choose m * (s - m) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ s)
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ s)
          have hsub : s - m = (s - (m + 1)) + 1 := by omega
          rw [Nat.factorial_succ m] at h1
          rw [hsub, Nat.factorial_succ (s - (m + 1))] at h2
          ring_nf at h1 h2
          have hpos : 0 < m.factorial * (s - (1 + m)).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos _)
          refine Nat.eq_of_mul_eq_mul_right hpos ?_
          rw [hsub, show m + 1 = 1 + m by omega, show s - (1 + m) + 1 = 1 + (s - (1 + m)) by omega]
          ring_nf
          linear_combination h1 - h2
        have hcast : ((s.choose (m + 1) * (m + 1) : ℕ) : K) =
            ((s.choose m * (s - m) : ℕ) : K) := congrArg Nat.cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : m ≤ s)] at hcast
        exact hcast
      rw [Nat.factorial_succ m]
      push_cast
      linear_combination -(m.factorial : K) * hch
    · have hge : s ≤ m := by omega
      have hch1 : s.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch1, Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · ring
      · have hch0 : s.choose m = 0 := Nat.choose_eq_zero_of_lt hlt
        rw [hch0, Nat.cast_zero]
        ring

/-- Binomial coefficient as ratio of factorials in a characteristic-zero field:
`n! * (l!⁻¹ * (n - l)!⁻¹) = n.choose l` for `l ≤ n`. -/
lemma choose_factorial_ratio (n l : ℕ) (hl : l ≤ n) :
    (n.factorial : K) * ((l.factorial : K)⁻¹ * ((n - l).factorial : K)⁻¹) =
      (n.choose l : K) := by
  have hch : (n.choose l : K) * (l.factorial : K) * ((n - l).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have hl0 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  rw [← hch]
  field_simp [hl0, hnl0]

/-! ### Theorem 2.2 (`\label{add2}`, `\eqref{add1eq11}`): Rising-Factorial Stirling Expansion -/

/-- **Theorem 2.2** (`\label{add2}`, `\eqref{add1eq11}`) in algebraic parameters:
$E_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \sum_{l=m}^n (r\gamma)^l
\begin{Bmatrix} l \\ m \end{Bmatrix} \binom{n}{l} E_{n-l}^{(k)}(-m\gamma; \alpha, \beta, 1)
(x)^{(m)}$. -/
theorem multiPolyEulerVal_eq_sum_ascPochhammer (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l) *
            (ascPochhammer K m).eval x := by
  -- Define LHS and RHS as polynomials in K[X] and check equality on x = -(s : K) for all s ∈ ℕ.
  let lhsPoly : K[X] := multiPolyEulerPoly K k α β γ n
  let rhsPoly : K[X] :=
    ∑ m ∈ Finset.range (n + 1),
      (∑ l ∈ Finset.Icc m n,
        Polynomial.C ((k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
          multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l))) * ascPochhammer K m
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly ?_
    have hinf : (Set.range fun s : ℕ ↦ -(s : K)).Infinite :=
      Set.infinite_range_of_injective fun s₁ s₂ h ↦ Nat.cast_injective (neg_inj.mp h)
    refine hinf.mono ?_
    rintro _ ⟨s, rfl⟩
    dsimp only [lhsPoly, rhsPoly, Set.mem_ofPred_eq]
    simp only [eval_multiPolyEulerPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, ascPochhammer_eval_neg_natCast]
    have hps :
        multiPolyEulerSeries K k α β γ (-(s : K)) =
          ∑ m ∈ Finset.range (s + 1),
            ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) •
              (rescale (k.length * γ) (stirlingSecondPow K m) *
                multiPolyEulerSeries K k α β 1 (-(m : K) * γ)) := by
      have hterm : ∀ m : ℕ,
          (m.factorial : K) •
            (rescale (k.length * γ) (stirlingSecondPow K m) *
              multiPolyEulerSeries K k α β 1 (-(m : K) * γ)) =
            (rescale (k.length * γ) (exp K) - 1) ^ m *
              multiPolyEulerSeries K k α β 1 (-(m : K) * γ) := by
        intro m
        rw [← smul_mul_assoc, smul_eq_C_mul, map_natCast C,
          ← map_natCast (rescale (k.length * γ)), ← map_mul (rescale (k.length * γ)),
          ← nsmul_eq_mul m.factorial (stirlingSecondPow K m),
          ← Nat.cast_smul_eq_nsmul K m.factorial (stirlingSecondPow K m),
          ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
          map_pow, map_sub, map_one]
      have hbin :
          (∑ m ∈ Finset.range (s + 1),
            ((-1 : K) ^ m * (s.choose m : K)) •
              ((rescale (k.length * γ) (exp K) - 1) ^ m *
                rescale (-(k.length * (m : K) * γ)) (exp K))) =
            rescale (k.length * γ * -(s : K)) (exp K) := by
        have hstep : ∀ m : ℕ,
            ((-1 : K) ^ m * (s.choose m : K)) •
              ((rescale (k.length * γ) (exp K) - 1) ^ m *
                rescale (-(k.length * (m : K) * γ)) (exp K)) =
              (rescale (-(k.length * γ)) (exp K) - 1) ^ m * 1 ^ (s - m) *
                (s.choose m : K⟦X⟧) := by
          intro m
          rw [one_pow, mul_one, smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
            map_natCast C, mul_comm ((-1 : K⟦X⟧) ^ m), mul_assoc (s.choose m : K⟦X⟧),
            ← mul_assoc ((-1 : K⟦X⟧) ^ m), ← mul_pow, mul_comm (s.choose m : K⟦X⟧)]
          congr 1
          have harg1 : (m : K) * -(k.length * γ) = -(k.length * (m : K) * γ) := by ring
          have hpow : rescale ((m : K) * -(k.length * γ)) (exp K) =
              (rescale (-(k.length * γ)) (exp K)) ^ m :=
            (rescale_exp_pow K (-(k.length * γ)) m).symm
          rw [← harg1, hpow, ← mul_pow, mul_assoc (-1 : K⟦X⟧), sub_mul,
            mul_comm (rescale (k.length * γ) (exp K)),
            PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_exp]
          ring
        simp_rw [hstep]
        rw [← add_pow, sub_add_cancel, rescale_exp_pow]
        exact congrArg (fun c : K ↦ rescale c (exp K)) (by ring)
      calc
        multiPolyEulerSeries K k α β γ (-(s : K))
            = multiPolyEulerSeries K k α β 1 0 *
                rescale (k.length * γ * -(s : K)) (exp K) :=
              multiPolyEulerSeries_eq_zero_mul_exp K k α β γ (-(s : K))
        _ = multiPolyEulerSeries K k α β 1 0 *
              ∑ m ∈ Finset.range (s + 1),
                ((-1 : K) ^ m * (s.choose m : K)) •
                  ((rescale (k.length * γ) (exp K) - 1) ^ m *
                    rescale (-(k.length * (m : K) * γ)) (exp K)) := by rw [← hbin]
        _ = ∑ m ∈ Finset.range (s + 1),
              ((-1 : K) ^ m * (s.choose m : K)) •
                ((rescale (k.length * γ) (exp K) - 1) ^ m *
                  (multiPolyEulerSeries K k α β 1 0 *
                    rescale (-(k.length * (m : K) * γ)) (exp K))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_smul_comm]
              congr 1
              ring
        _ = ∑ m ∈ Finset.range (s + 1),
              ((-1 : K) ^ m * (s.choose m : K)) •
                ((rescale (k.length * γ) (exp K) - 1) ^ m *
                  multiPolyEulerSeries K k α β 1 (-(m : K) * γ)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have harg : (k.length : K) * 1 * (-(m : K) * γ) =
                  -(k.length * (m : K) * γ) := by ring
              rw [multiPolyEulerSeries_eq_zero_mul_exp K k α β 1 (-(m : K) * γ), harg]
        _ = ∑ m ∈ Finset.range (s + 1),
              ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) •
                (rescale (k.length * γ) (stirlingSecondPow K m) *
                  multiPolyEulerSeries K k α β 1 (-(m : K) * γ)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← hterm m, smul_smul]
              congr 1
              ring
    rw [multiPolyEulerVal_def, hps, map_sum, Finset.mul_sum]
    let N := max n s
    have h1 :
        (∑ m ∈ Finset.range (s + 1),
          (n.factorial : K) *
            coeff n (((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) •
              (rescale (k.length * γ) (stirlingSecondPow K m) *
                multiPolyEulerSeries K k α β 1 (-(m : K) * γ)))) =
          ∑ m ∈ Finset.range (N + 1),
            (n.factorial : K) *
              coeff n (((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) •
                (rescale (k.length * γ) (stirlingSecondPow K m) *
                  multiPolyEulerSeries K k α β 1 (-(m : K) * γ))) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N + 1)) ?_
      intro m hm hms
      rw [Finset.mem_range] at hms
      rw [Nat.choose_eq_zero_of_lt (by omega : s < m), Nat.cast_zero, mul_zero, zero_smul,
        map_zero, mul_zero]
    have h2 :
        (∑ m ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.Icc m n,
            (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
              multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l)) *
          ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K))) =
          ∑ m ∈ Finset.range (N + 1),
            (∑ l ∈ Finset.Icc m n,
              (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
                multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l)) *
            ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
      intro m hm hmn
      rw [Finset.mem_range] at hmn
      rw [Finset.Icc_eq_empty_of_lt (by omega : n < m), Finset.sum_empty, zero_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
    have hicc :
        (∑ l ∈ Finset.range (n + 1),
          (n.factorial : K) *
            (((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) *
              (coeff l (rescale (k.length * γ) (stirlingSecondPow K m)) *
                coeff (n - l) (multiPolyEulerSeries K k α β 1 (-(m : K) * γ))))) =
          ∑ l ∈ Finset.Icc m n,
            (n.factorial : K) *
              (((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) *
                (coeff l (rescale (k.length * γ) (stirlingSecondPow K m)) *
                  coeff (n - l) (multiPolyEulerSeries K k α β 1 (-(m : K) * γ)))) := by
      refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) ?_).symm
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hlt : l < m := by omega
      rw [coeff_stirlingSecondPow_rescale, Nat.stirlingSecond_eq_zero_of_lt hlt,
        Nat.cast_zero, zero_div, mul_zero, zero_mul, mul_zero, mul_zero]
    rw [hicc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ n := (Finset.mem_Icc.mp hl).2
    rw [coeff_stirlingSecondPow_rescale, coeff_multiPolyEulerSeries]
    have hch := choose_factorial_ratio K n l hle
    calc
      (n.factorial : K) *
          (((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) *
            ((k.length * γ) ^ l * ((Nat.stirlingSecond l m : K) / (l.factorial : K)) *
              (((n - l).factorial : K)⁻¹ *
                multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l))))
          = ((n.factorial : K) * ((l.factorial : K)⁻¹ * ((n - l).factorial : K)⁻¹)) *
              ((k.length * γ) ^ l * (Nat.stirlingSecond l m : K) *
                multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l) *
                ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K))) := by
            rw [div_eq_mul_inv]
            ring
      _ = (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyEulerVal K k α β 1 (-(m : K) * γ) (n - l) *
            ((-1 : K) ^ m * (m.factorial : K) * (s.choose m : K)) := by
          rw [hch]
          ring
  have heval := congrArg (fun p : K[X] ↦ p.eval x) hpoly_eq
  dsimp only [lhsPoly, rhsPoly] at heval
  rw [eval_multiPolyEulerPoly] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.sum_mul] at heval ⊢
  exact heval

/-- Real specialization of **Theorem 2.2** (`\label{add2}`, `\eqref{add1eq11}`). -/
theorem multiPolyEulerReal_eq_sum_ascPochhammer (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyEulerReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          ((k.length : ℝ) * Real.log c) ^ l * (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyEulerTwoParamReal k (-(m : ℝ) * Real.log c) a b (n - l) *
            (ascPochhammer ℝ m).eval x := by
  simp only [multiPolyEulerReal_def, multiPolyEulerTwoParamReal_eq_val]
  exact multiPolyEulerVal_eq_sum_ascPochhammer ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-! ### Theorem 2.3 (`\label{add3}`, `\eqref{add1eq22}` repaired): Falling-Factorial Expansion -/

/-- **Theorem 2.3** (`\label{add3}`, `\eqref{add1eq22}` repaired with falling factorial $(x)_m$)
in algebraic parameters:
$E_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \sum_{l=m}^n (r\gamma)^l
\begin{Bmatrix} l \\ m \end{Bmatrix} \binom{n}{l} E_{n-l}^{(k)}(0; \alpha, \beta, 1) (x)_m$. -/
theorem multiPolyEulerVal_eq_sum_descPochhammer (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyEulerVal K k α β 1 0 (n - l) *
            (descPochhammer K m).eval x := by
  let lhsPoly : K[X] := multiPolyEulerPoly K k α β γ n
  let rhsPoly : K[X] :=
    ∑ m ∈ Finset.range (n + 1),
      (∑ l ∈ Finset.Icc m n,
        Polynomial.C ((k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
          multiPolyEulerVal K k α β 1 0 (n - l))) * descPochhammer K m
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly ?_
    have hinf : (Set.range fun s : ℕ ↦ (s : K)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    refine hinf.mono ?_
    rintro _ ⟨s, rfl⟩
    dsimp only [lhsPoly, rhsPoly, Set.mem_ofPred_eq]
    simp only [eval_multiPolyEulerPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, descPochhammer_eval_natCast]
    have hps :
        multiPolyEulerSeries K k α β γ (s : K) =
          ∑ m ∈ Finset.range (s + 1),
            ((m.factorial : K) * (s.choose m : K)) •
              (rescale (k.length * γ) (stirlingSecondPow K m) *
                multiPolyEulerSeries K k α β 1 0) := by
      have hterm : ∀ m : ℕ,
          (m.factorial : K) •
            (rescale (k.length * γ) (stirlingSecondPow K m) *
              multiPolyEulerSeries K k α β 1 0) =
            (rescale (k.length * γ) (exp K) - 1) ^ m *
              multiPolyEulerSeries K k α β 1 0 := by
        intro m
        rw [← smul_mul_assoc, smul_eq_C_mul, map_natCast C,
          ← map_natCast (rescale (k.length * γ)), ← map_mul (rescale (k.length * γ)),
          ← nsmul_eq_mul m.factorial (stirlingSecondPow K m),
          ← Nat.cast_smul_eq_nsmul K m.factorial (stirlingSecondPow K m),
          ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
          map_pow, map_sub, map_one]
      have hbin :
          (∑ m ∈ Finset.range (s + 1),
            (s.choose m : K) • (rescale (k.length * γ) (exp K) - 1) ^ m) =
            rescale (k.length * γ * (s : K)) (exp K) := by
        have hstep : ∀ m : ℕ,
            (s.choose m : K) • (rescale (k.length * γ) (exp K) - 1) ^ m =
              (rescale (k.length * γ) (exp K) - 1) ^ m * 1 ^ (s - m) *
                (s.choose m : K⟦X⟧) := by
          intro m
          rw [one_pow, mul_one, smul_eq_C_mul, map_natCast C, mul_comm]
        simp_rw [hstep]
        rw [← add_pow, sub_add_cancel, rescale_exp_pow]
        exact congrArg (fun c : K ↦ rescale c (exp K)) (by ring)
      calc
        multiPolyEulerSeries K k α β γ (s : K)
            = multiPolyEulerSeries K k α β 1 0 *
                rescale (k.length * γ * (s : K)) (exp K) :=
              multiPolyEulerSeries_eq_zero_mul_exp K k α β γ (s : K)
        _ = multiPolyEulerSeries K k α β 1 0 *
              ∑ m ∈ Finset.range (s + 1),
                (s.choose m : K) • (rescale (k.length * γ) (exp K) - 1) ^ m := by rw [← hbin]
        _ = ∑ m ∈ Finset.range (s + 1),
              (s.choose m : K) •
                ((rescale (k.length * γ) (exp K) - 1) ^ m *
                  multiPolyEulerSeries K k α β 1 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_smul_comm, mul_comm]
        _ = ∑ m ∈ Finset.range (s + 1),
              ((m.factorial : K) * (s.choose m : K)) •
                (rescale (k.length * γ) (stirlingSecondPow K m) *
                  multiPolyEulerSeries K k α β 1 0) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← hterm m, smul_smul, mul_comm]
    rw [multiPolyEulerVal_def, hps, map_sum, Finset.mul_sum]
    let N := max n s
    have h1 :
        (∑ m ∈ Finset.range (s + 1),
          (n.factorial : K) *
            coeff n (((m.factorial : K) * (s.choose m : K)) •
              (rescale (k.length * γ) (stirlingSecondPow K m) *
                multiPolyEulerSeries K k α β 1 0))) =
          ∑ m ∈ Finset.range (N + 1),
            (n.factorial : K) *
              coeff n (((m.factorial : K) * (s.choose m : K)) •
                (rescale (k.length * γ) (stirlingSecondPow K m) *
                  multiPolyEulerSeries K k α β 1 0)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N + 1)) ?_
      intro m hm hms
      rw [Finset.mem_range] at hms
      rw [Nat.choose_eq_zero_of_lt (by omega : s < m), Nat.cast_zero, mul_zero, zero_smul,
        map_zero, mul_zero]
    have h2 :
        (∑ m ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.Icc m n,
            (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
              multiPolyEulerVal K k α β 1 0 (n - l)) *
          ((m.factorial : K) * (s.choose m : K))) =
          ∑ m ∈ Finset.range (N + 1),
            (∑ l ∈ Finset.Icc m n,
              (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
                multiPolyEulerVal K k α β 1 0 (n - l)) *
            ((m.factorial : K) * (s.choose m : K)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
      intro m hm hmn
      rw [Finset.mem_range] at hmn
      rw [Finset.Icc_eq_empty_of_lt (by omega : n < m), Finset.sum_empty, zero_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
    have hicc :
        (∑ l ∈ Finset.range (n + 1),
          (n.factorial : K) *
            (((m.factorial : K) * (s.choose m : K)) *
              (coeff l (rescale (k.length * γ) (stirlingSecondPow K m)) *
                coeff (n - l) (multiPolyEulerSeries K k α β 1 0)))) =
          ∑ l ∈ Finset.Icc m n,
            (n.factorial : K) *
              (((m.factorial : K) * (s.choose m : K)) *
                (coeff l (rescale (k.length * γ) (stirlingSecondPow K m)) *
                  coeff (n - l) (multiPolyEulerSeries K k α β 1 0))) := by
      refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) ?_).symm
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or] at hnot
      have hlt : l < m := by omega
      rw [coeff_stirlingSecondPow_rescale, Nat.stirlingSecond_eq_zero_of_lt hlt,
        Nat.cast_zero, zero_div, mul_zero, zero_mul, mul_zero, mul_zero]
    rw [hicc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ n := (Finset.mem_Icc.mp hl).2
    rw [coeff_stirlingSecondPow_rescale, coeff_multiPolyEulerSeries]
    have hch := choose_factorial_ratio K n l hle
    calc
      (n.factorial : K) *
          (((m.factorial : K) * (s.choose m : K)) *
            ((k.length * γ) ^ l * ((Nat.stirlingSecond l m : K) / (l.factorial : K)) *
              (((n - l).factorial : K)⁻¹ *
                multiPolyEulerVal K k α β 1 0 (n - l))))
          = ((n.factorial : K) * ((l.factorial : K)⁻¹ * ((n - l).factorial : K)⁻¹)) *
              ((k.length * γ) ^ l * (Nat.stirlingSecond l m : K) *
                multiPolyEulerVal K k α β 1 0 (n - l) *
                ((m.factorial : K) * (s.choose m : K))) := by
            rw [div_eq_mul_inv]
            ring
      _ = (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyEulerVal K k α β 1 0 (n - l) *
            ((m.factorial : K) * (s.choose m : K)) := by
          rw [hch]
          ring
  have heval := congrArg (fun p : K[X] ↦ p.eval x) hpoly_eq
  dsimp only [lhsPoly, rhsPoly] at heval
  rw [eval_multiPolyEulerPoly] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.sum_mul] at heval ⊢
  exact heval

/-- Real specialization of **Theorem 2.3** (`\label{add3}`, `\eqref{add1eq22}` repaired). -/
theorem multiPolyEulerReal_eq_sum_descPochhammer (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyEulerReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          ((k.length : ℝ) * Real.log c) ^ l * (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyEulerTwoParamReal k 0 a b (n - l) *
            (descPochhammer ℝ m).eval x := by
  simp only [multiPolyEulerReal_def, multiPolyEulerTwoParamReal_eq_val]
  exact multiPolyEulerVal_eq_sum_descPochhammer ℝ k (Real.log a) (Real.log b) (Real.log c) x n


end SectionTwo

end Papers.arxiv_1512_05293
