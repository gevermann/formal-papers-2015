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

public import Papers.arxiv_1512_05293.BivariateSeries

/-!
# Section 3 (Part I): Symmetrized Multi Poly-Euler Polynomials and Bivariate Generating Function

This module formalizes Definition 3.1 and Theorem 3.2 of Section 3 of `arXiv:1512.05293` (with
Theorem 3.3 formalized in `Papers.arxiv_1512_05293.SymmetrizedExplicit`):
* **Definition 3.1** (`\label{defn5}`, `\eqref{symgen}`): symmetrized multi poly-Euler
  polynomials $\mathcal{D}_n^{(m)}(x, y; a, b, c)$ of order $r = s + 1 \ge 1$
  (`symmMultiPolyEulerVal` and real specialization `symmMultiPolyEulerReal`);
* **Theorem 3.2** (`\label{thmm4}`, `\eqref{eqnnnew6}` repaired): bivariate exponential
  generating function identity in $K\llbracket X_0, X_1 \rrbracket$, correcting the misprinted
  extra $(r - 1)$ factor inside $(r - 1)x \ln c$ (`symmMultiPolyEulerBivariateSeries_eq`).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionThree

/-! ### Definition 3.1 (`\label{defn5}`, `\eqref{symgen}`):
Symmetrized Multi Poly-Euler Polynomials -/

/-- The $(r - 1)$-tuple $(-k_0, -k_1, \dots, -k_{s-1}) \in \mathbb{Z}^s$ (where $r = s + 1$)
extracted from a tuple $k \in \mathbb{N}^{s+1}$ in Definition 3.1 (`\eqref{symgen}`). -/
def symmMultiPolyEulerIndex (s : ℕ) (k : Fin (s + 1) → ℕ) : List ℤ :=
  List.ofFn fun i : Fin s ↦ -(k i.castSucc : ℤ)

/-- Definitional formula for `symmMultiPolyEulerIndex`. -/
theorem symmMultiPolyEulerIndex_def (s : ℕ) (k : Fin (s + 1) → ℕ) :
    symmMultiPolyEulerIndex s k = List.ofFn fun i : Fin s ↦ -(k i.castSucc : ℤ) := rfl

@[simp]
theorem length_symmMultiPolyEulerIndex (s : ℕ) (k : Fin (s + 1) → ℕ) :
    (symmMultiPolyEulerIndex s k).length = s := by
  simp [symmMultiPolyEulerIndex]

@[simp]
theorem symmMultiPolyEulerIndex_zero (k : Fin 1 → ℕ) :
    symmMultiPolyEulerIndex 0 k = [] := by
  simp [symmMultiPolyEulerIndex]

/-- **Definition 3.1** (`\label{defn5}`, `\eqref{symgen}`) in algebraic parameters
$(\alpha, \beta, \gamma)$ for order $r = s + 1 \ge 1$:
$\mathcal{D}_n^{(m)}(x, y; \alpha, \beta, \gamma) = \sum_{k_0 + \dots + k_s = m}
\binom{m}{k_0, \dots, k_s}
\frac{E_n^{(-k_0, \dots, -k_{s-1})}(x; \alpha, \beta, \gamma)}{(\alpha + \beta)^n}
\left(\frac{s \gamma y + \alpha}{\alpha + \beta}\right)^{k_s}$. -/
noncomputable def symmMultiPolyEulerVal (K : Type*) [Field K] [CharZero K] (s : ℕ)
    (α β γ x y : K) (n m : ℕ) : K :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple (s + 1) m,
    (Nat.multinomial Finset.univ k : K) *
      (multiPolyEulerVal K (symmMultiPolyEulerIndex s k) α β γ x n / (α + β) ^ n) *
      (((s : K) * γ * y + α) / (α + β)) ^ k (Fin.last s)

/-- Definitional formula for `symmMultiPolyEulerVal`. -/
theorem symmMultiPolyEulerVal_def (K : Type*) [Field K] [CharZero K] (s : ℕ)
    (α β γ x y : K) (n m : ℕ) :
    symmMultiPolyEulerVal K s α β γ x y n m =
      ∑ k ∈ Finset.Nat.antidiagonalTuple (s + 1) m,
        (Nat.multinomial Finset.univ k : K) *
          (multiPolyEulerVal K (symmMultiPolyEulerIndex s k) α β γ x n / (α + β) ^ n) *
          (((s : K) * γ * y + α) / (α + β)) ^ k (Fin.last s) := rfl

/-- Real specialization of **Definition 3.1** (`\label{defn5}`, `\eqref{symgen}`) at
$\alpha = \ln a$, $\beta = \ln b$, $\gamma = \ln c$. -/
noncomputable def symmMultiPolyEulerReal (s : ℕ) (x y a b c : ℝ) (n m : ℕ) : ℝ :=
  symmMultiPolyEulerVal ℝ s (Real.log a) (Real.log b) (Real.log c) x y n m

/-- Definitional formula for `symmMultiPolyEulerReal`. -/
theorem symmMultiPolyEulerReal_def (s : ℕ) (x y a b c : ℝ) (n m : ℕ) :
    symmMultiPolyEulerReal s x y a b c n m =
      symmMultiPolyEulerVal ℝ s (Real.log a) (Real.log b) (Real.log c) x y n m := rfl

/-- Base case $r = 1$ ($s = 0$) of **Definition 3.1**:
$\mathcal{D}_n^{(m)}(x, y; \alpha, \beta, \gamma) =
2 \delta_{n, 0} \left(\frac{\alpha}{\alpha + \beta}\right)^m$. -/
theorem symmMultiPolyEulerVal_zero (K : Type*) [Field K] [CharZero K]
    (α β γ x y : K) (n m : ℕ) :
    symmMultiPolyEulerVal K 0 α β γ x y n m =
      (if n = 0 then (2 : K) else 0) * (α / (α + β)) ^ m := by
  rw [symmMultiPolyEulerVal, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
  have hmult : Nat.multinomial Finset.univ (![m] : Fin 1 → ℕ) = 1 := by
    simp [Nat.multinomial, Nat.div_self (Nat.factorial_pos m)]
  have heul : multiPolyEulerVal K [] α β γ x n = if n = 0 then (2 : K) else 0 := by
    have hsubst1 : subst (1 - rescale (-(α + β)) (exp K)) (1 : K⟦X⟧) = 1 := by
      have h0 : MvPowerSeries.constantCoeff (1 - rescale (-(α + β)) (exp K)) = 0 := by
        rw [← constantCoeff_eq]
        simp
      ext k
      rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero h0)]
      cases k
      · rw [finsum_eq_single _ 0]
        · simp
        · intro d hd
          simp [hd]
      · rw [finsum_eq_single _ 0]
        · simp
        · intro d hd
          simp [hd]
    have hmul := mul_multiPolyEulerSeries K [] α β γ x
    simp only [List.length_nil, pow_zero, one_mul, multiPolylogTupleSeries_nil,
      mul_one, Nat.cast_zero, zero_mul, rescale_zero_exp, hsubst1] at hmul
    rw [multiPolyEulerVal_def, hmul]
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm]
      simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, coeff_C,
        ite_eq_right (Nat.succ_ne_zero n), mul_zero]
  simp only [symmMultiPolyEulerIndex_zero, hmult, Nat.cast_one, one_mul, heul,
    Fin.last_zero, Matrix.cons_val_zero, Nat.cast_zero, zero_mul, zero_add]
  split_ifs with hn
  · subst hn
    simp
  · simp

/-! ### Multinomial and Antidiagonal Tuple Decomposition Helpers -/

/-- Multinomial coefficient of `Fin.snoc k' i` splits as `m.choose i * multinomial k'`. -/
theorem multinomial_snoc (s m i : ℕ) (hi : i ≤ m) (k' : Fin s → ℕ)
    (hk' : ∑ u : Fin s, k' u = m - i) :
    Nat.multinomial Finset.univ (Fin.snoc k' i) =
      m.choose i * Nat.multinomial Finset.univ k' := by
  have hsum : ∑ u : Fin (s + 1), Fin.snoc k' i u = m := by
    rw [Fin.sum_univ_castSucc]
    simp [hk', Nat.sub_add_cancel hi]
  have hprod : ∏ u : Fin (s + 1), Nat.factorial (Fin.snoc (α := fun _ ↦ ℕ) k' i u) =
      (∏ u : Fin s, (k' u).factorial) * i.factorial := by
    rw [Fin.prod_univ_castSucc]
    simp
  have hm1 := Nat.multinomial_spec Finset.univ (Fin.snoc k' i)
  have hm2 := Nat.multinomial_spec Finset.univ k'
  rw [hsum, hprod] at hm1
  rw [hk'] at hm2
  have hch := Nat.choose_mul_factorial_mul_factorial hi
  have hpos : 0 < (∏ u : Fin s, (k' u).factorial) * (i.factorial * (m - i).factorial) :=
    Nat.mul_pos (Finset.prod_pos fun u _ ↦ Nat.factorial_pos _)
      (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (m - i)))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    Nat.multinomial Finset.univ (Fin.snoc k' i) *
        ((∏ u : Fin s, (k' u).factorial) * (i.factorial * (m - i).factorial))
        = (Nat.multinomial Finset.univ (Fin.snoc k' i) *
            ((∏ u : Fin s, (k' u).factorial) * i.factorial)) * (m - i).factorial := by ring
    _ = m.factorial * (m - i).factorial := by rw [mul_comm (Nat.multinomial _ _), hm1]
    _ = (m.choose i * (i.factorial * (m - i).factorial)) * (m - i).factorial := by
          rw [← mul_assoc, hch]
    _ = (m.choose i * ((m - i).factorial)) * (i.factorial * (m - i).factorial) := by ring
    _ = (m.choose i * (Nat.multinomial Finset.univ k' * ∏ u : Fin s, (k' u).factorial)) *
          (i.factorial * (m - i).factorial) := by
          rw [mul_comm (Nat.multinomial _ _), hm2]
    _ = (m.choose i * Nat.multinomial Finset.univ k') *
          ((∏ u : Fin s, (k' u).factorial) * (i.factorial * (m - i).factorial)) := by ring

/-- Decomposition of `Finset.Nat.antidiagonalTuple (s + 1) m` by the last entry `k (Fin.last s)`. -/
theorem sum_antidiagonalTuple_succ (s m : ℕ) {M : Type*} [AddCommMonoid M]
    (f : (Fin (s + 1) → ℕ) → M) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple (s + 1) m, f k =
      ∑ i ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple s (m - i), f (Fin.snoc k' i) := by
  have hsig :
      (∑ i ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple s (m - i), f (Fin.snoc k' i)) =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun i ↦ Finset.Nat.antidiagonalTuple s (m - i)),
        f (Fin.snoc p.2 p.1) := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_bij
    (fun (k : Fin (s + 1) → ℕ) _ ↦ ⟨k (Fin.last s), fun u ↦ k u.castSucc⟩)
    ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ heq
    have hi : k₁ (Fin.last s) = k₂ (Fin.last s) := congrArg Sigma.fst heq
    have hk : (fun u : Fin s ↦ k₁ u.castSucc) = (fun u : Fin s ↦ k₂ u.castSucc) :=
      eq_of_heq (Sigma.mk.inj heq).2
    ext u
    refine Fin.lastCases ?_ ?_ u
    · exact hi
    · intro j
      exact congrFun hk j
  · rintro ⟨i, k'⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
    dsimp only at hp
    refine ⟨Fin.snoc k' i, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · ext
      · simp
      · simp
  · intro k _
    congr 1
    ext u
    refine Fin.lastCases ?_ ?_ u
    · simp
    · intro j
      simp

/-! ### Auxiliary Formal Series $L_s(V, U)$ for Theorem 3.2 -/

/-- Recursive $U$-series coefficients $c_s(N) \in K\llbracket X \rrbracket$ of $L_s(V, U)$:
$c_0(N) = \delta_{N, 0}$, $c_{s+1}(0) = 0$, and $c_{s+1}(N) = e^{N X} \sum_{j=0}^{N-1} c_s(j)$. -/
private noncomputable def auxPolylogExpSlice (K : Type*) [Field K] [CharZero K] : ℕ → ℕ → K⟦X⟧
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | s + 1, N + 1 =>
    rescale ((N + 1 : ℕ) : K) (exp K) * ∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j

/-- Slice recurrence: for every $s, N \in \mathbb{N}$,
$c_{s+1}(N + 1) - e^{(s + 1) X} c_{s+1}(N) = e^{(s + 1) X} c_s(N)$. -/
private lemma auxPolylogExpSlice_rec (K : Type*) [Field K] [CharZero K] (s N : ℕ) :
    auxPolylogExpSlice K (s + 1) (N + 1) -
        rescale ((s + 1 : ℕ) : K) (exp K) * auxPolylogExpSlice K (s + 1) N =
      rescale ((s + 1 : ℕ) : K) (exp K) * auxPolylogExpSlice K s N := by
  induction s generalizing N with
  | zero =>
    cases N with
    | zero => simp [auxPolylogExpSlice]
    | succ N =>
      have hsum : ∀ M : ℕ, (∑ j ∈ Finset.range (M + 1), auxPolylogExpSlice K 0 j) = 1 := by
        intro M
        induction M with
        | zero => simp [auxPolylogExpSlice]
        | succ M ih => rw [Finset.sum_range_succ, ih]; simp [auxPolylogExpSlice]
      simp only [auxPolylogExpSlice, hsum, mul_one, zero_add, Nat.cast_add, Nat.cast_one]
      have harg : (1 : K) + ((N : K) + 1) = (N : K) + 1 + 1 := by ring
      rw [PowerSeries.exp_mul_exp_eq_exp_add, harg, sub_self, mul_zero]
  | succ s ih =>
    cases N with
    | zero => simp [auxPolylogExpSlice]
    | succ N =>
      have hsplit : (∑ j ∈ Finset.range (N + 2), auxPolylogExpSlice K (s + 1) j) =
          ∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) (j + 1) := by
        rw [Finset.sum_range_succ', auxPolylogExpSlice, add_zero]
      have hstep :
          (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) (j + 1)) =
            rescale ((s + 1 : ℕ) : K) (exp K) *
              (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) j) +
            rescale ((s + 1 : ℕ) : K) (exp K) *
              (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j) := by
        calc
          (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) (j + 1))
              = ∑ j ∈ Finset.range (N + 1),
                  (rescale ((s + 1 : ℕ) : K) (exp K) * auxPolylogExpSlice K (s + 1) j +
                    rescale ((s + 1 : ℕ) : K) (exp K) * auxPolylogExpSlice K s j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hj := ih j
                linear_combination hj
          _ = rescale ((s + 1 : ℕ) : K) (exp K) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) j) +
              rescale ((s + 1 : ℕ) : K) (exp K) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      simp only [auxPolylogExpSlice]
      rw [hsplit, hstep]
      have harg : ((N + 2 : ℕ) : K) + ((s + 1 : ℕ) : K) =
          ((s + 2 : ℕ) : K) + ((N + 1 : ℕ) : K) := by
        push_cast
        ring
      calc
        rescale ((N + 2 : ℕ) : K) (exp K) *
              (rescale ((s + 1 : ℕ) : K) (exp K) *
                  (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) j) +
                rescale ((s + 1 : ℕ) : K) (exp K) *
                  (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j)) -
            rescale ((s + 2 : ℕ) : K) (exp K) *
              (rescale ((N + 1 : ℕ) : K) (exp K) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) j))
            = (rescale ((N + 2 : ℕ) : K) (exp K) * rescale ((s + 1 : ℕ) : K) (exp K) -
                rescale ((s + 2 : ℕ) : K) (exp K) * rescale ((N + 1 : ℕ) : K) (exp K)) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K (s + 1) j) +
              (rescale ((N + 2 : ℕ) : K) (exp K) * rescale ((s + 1 : ℕ) : K) (exp K)) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j) := by ring
        _ = rescale ((s + 2 : ℕ) : K) (exp K) *
              (rescale ((N + 1 : ℕ) : K) (exp K) *
                (∑ j ∈ Finset.range (N + 1), auxPolylogExpSlice K s j)) := by
            rw [PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add,
              harg, sub_self, zero_mul, zero_add, ← mul_assoc,
              PowerSeries.exp_mul_exp_eq_exp_add]

/-- Coefficient identity for `k' ++ [0]` at `N + 1` from Eq. `\eqref{df}`. -/
private lemma multiPolylogTupleCoeff_concat_zero_succ (k' : List ℤ) (N : ℕ) :
    multiPolylogTupleCoeff (k' ++ [0]) (N + 1) =
      ∑ j ∈ Finset.range (N + 1), multiPolylogTupleCoeff k' j := by
  have h1 := one_sub_X_mul_derivative_multiPolylogTupleSeries_concat_one ℚ k'
  have h2 := X_mul_derivative_multiPolylogTupleSeries_concat ℚ k' 1
  have h2' : X * d⁄dX (multiPolylogTupleSeries ℚ (k' ++ [1])) =
      multiPolylogTupleSeries ℚ (k' ++ [0]) := by
    simpa using h2
  have hrec : ∀ M : ℕ,
      ((M + 1 : ℕ) : ℚ) * multiPolylogTupleCoeff (k' ++ [1]) (M + 1) =
        ∑ j ∈ Finset.range (M + 1), multiPolylogTupleCoeff k' j := by
    intro M
    induction M with
    | zero =>
      have hc0 := congrArg (coeff 0) h1
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_derivative,
        coeff_multiPolylogTupleSeries, coeff_multiPolylogTupleSeries] at hc0
      dsimp at hc0 ⊢
      simp only [Finset.sum_singleton, zero_add] at hc0 ⊢
      linarith
    | succ M ih =>
      have hcm := congrArg (coeff (M + 1)) h1
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
        coeff_multiPolylogTupleSeries, coeff_multiPolylogTupleSeries,
        coeff_multiPolylogTupleSeries] at hcm
      dsimp at hcm
      rw [Finset.sum_range_succ, ← ih]
      push_cast at hcm ⊢
      linarith
  have hN := congrArg (coeff (N + 1)) h2'
  rw [coeff_succ_X_mul, coeff_derivative, coeff_multiPolylogTupleSeries,
    coeff_multiPolylogTupleSeries] at hN
  dsimp at hN
  rw [← hN, mul_comm]
  have h := hrec N
  push_cast at h
  exact h

/-- Coefficient identity for `k' ++ [-(i : ℤ)]` at `N + 1` by iterated `X * d/dX`. -/
private lemma multiPolylogTupleCoeff_concat_neg_natCast_succ
    (k' : List ℤ) (i N : ℕ) :
    multiPolylogTupleCoeff (k' ++ [-(i : ℤ)]) (N + 1) =
      ((N + 1 : ℚ) ^ i) * ∑ j ∈ Finset.range (N + 1), multiPolylogTupleCoeff k' j := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul]
    exact multiPolylogTupleCoeff_concat_zero_succ k' N
  | succ i ih =>
    have hstep := X_mul_derivative_multiPolylogTupleSeries_concat ℚ k' (-(i : ℤ))
    have heq : (-(i : ℤ)) - 1 = -((i + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [heq] at hstep
    have hc := congrArg (coeff (N + 1)) hstep
    rw [coeff_succ_X_mul, coeff_derivative, coeff_multiPolylogTupleSeries,
      coeff_multiPolylogTupleSeries] at hc
    dsimp at hc
    push_cast at hc ⊢
    rw [← hc, ih, pow_succ']
    ring

/-- The $m$-th coefficient of `auxPolylogExpSlice K s N` equals the multinomial sum of
`multiPolylogTupleCoeff` at $N$. -/
private lemma coeff_auxPolylogExpSlice (K : Type*) [Field K] [CharZero K] (s N m : ℕ) :
    coeff m (auxPolylogExpSlice K s N) =
      ((m.factorial : K)⁻¹) *
        ∑ k ∈ Finset.Nat.antidiagonalTuple s m,
          (Nat.multinomial Finset.univ k : K) *
            algebraMap ℚ K
              (multiPolylogTupleCoeff (List.ofFn fun i : Fin s ↦ -(k i : ℤ)) N) := by
  induction s generalizing N m with
  | zero =>
    cases m with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_right]
      cases N <;> simp [auxPolylogExpSlice, Nat.multinomial]
    | succ m =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ]
      cases N <;> simp [auxPolylogExpSlice]
  | succ s ih =>
    cases N with
    | zero =>
      simp only [auxPolylogExpSlice, map_zero]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [multiPolylogTupleCoeff_zero_of_ne_nil (by simp), map_zero, mul_zero]
    | succ N =>
      simp only [auxPolylogExpSlice]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [map_sum]
      simp_rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, ih]
      rw [sum_antidiagonalTuple_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.mul_sum, Finset.mul_sum]
      have hfac : ((m.factorial : K)⁻¹) * (m.choose i : K) =
          (i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹ := by
        have hch := choose_factorial_ratio K m i him
        have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        calc
          ((m.factorial : K)⁻¹) * (m.choose i : K)
              = ((m.factorial : K)⁻¹) *
                  ((m.factorial : K) * ((i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹)) := by
                rw [hch]
          _ = (i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹ := by
                rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      have hswap :
          (((N + 1 : ℕ) : K) ^ i * (1 / (i.factorial : K))) *
              ∑ j ∈ Finset.range (N + 1),
                ((m - i).factorial : K)⁻¹ *
                  ∑ k' ∈ Finset.Nat.antidiagonalTuple s (m - i),
                    (Nat.multinomial Finset.univ k' : K) *
                      algebraMap ℚ K
                        (multiPolylogTupleCoeff (List.ofFn fun u : Fin s ↦ -(k' u : ℤ)) j) =
          (((m.factorial : K)⁻¹) * (m.choose i : K)) * (((N + 1 : ℕ) : K) ^ i) *
              ∑ k' ∈ Finset.Nat.antidiagonalTuple s (m - i),
                (Nat.multinomial Finset.univ k' : K) *
                  algebraMap ℚ K
                    (∑ j ∈ Finset.range (N + 1),
                      multiPolylogTupleCoeff (List.ofFn fun u : Fin s ↦ -(k' u : ℤ)) j) := by
        simp_rw [Finset.mul_sum]
        rw [hfac, Finset.sum_comm]
        simp only [map_sum, Finset.mul_sum, one_div]
        refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) hk' ↦ ?_
      have hk'_sum : ∑ u : Fin s, k' u = m - i :=
        Finset.Nat.mem_antidiagonalTuple.mp hk'
      have hmult := multinomial_snoc s m i him k' hk'_sum
      have hlist :
          (List.ofFn fun u : Fin (s + 1) ↦ -((Fin.snoc (α := fun _ ↦ ℕ) k' i u : ℕ) : ℤ)) =
            (List.ofFn fun u : Fin s ↦ -(k' u : ℤ)) ++ [-(i : ℤ)] := by
        rw [List.ofFn_succ']
        simp
      rw [hmult, Nat.cast_mul, hlist,
        multiPolylogTupleCoeff_concat_neg_natCast_succ, map_mul, map_pow,
        map_add, map_natCast, map_one]
      push_cast
      ring

/-! ### Partial Sums and Generating-Series Identity for Theorem 3.2 -/

/-- $M$-th partial sum $S_s(M) = \sum_{N=0}^M c_s(N)(U) (1 - e^{-T})^N \in
K\llbracket T, U\rrbracket$. -/
private noncomputable def auxPolylogExpPartial (K : Type*) [Field K] [CharZero K] (s M : ℕ) :
    MvPowerSeries (Fin 2) K :=
  ∑ N ∈ Finset.range (M + 1),
    embedU K (auxPolylogExpSlice K s N) * embedT K (1 - rescale (-1) (exp K)) ^ N

/-- $(1 - e^{-T})^N$ has zero $[T^n]$-coefficient whenever $n < N$. -/
private lemma coeff_pow_one_sub_rescale_neg_one_exp_eq_zero (K : Type*) [Field K] [CharZero K]
    {N n : ℕ} (hn : n < N) :
    coeff n ((1 - rescale (-1) (exp K)) ^ N) = 0 := by
  have h0 : constantCoeff (1 - rescale (-1) (exp K)) = 0 := by
    simp only [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  exact coeff_pow_eq_zero_of_lt h0 hn

/-- Coefficient $[T^n U^{m'}]$ of `auxPolylogExpPartial K s M` for $n \le M$. -/
private lemma coeff_auxPolylogExpPartial_of_le (K : Type*) [Field K] [CharZero K] (s M : ℕ)
    (d : Fin 2 →₀ ℕ) (hd : d 0 ≤ M) :
    MvPowerSeries.coeff d (auxPolylogExpPartial K s M) =
      ((d 1).factorial : K)⁻¹ *
        ∑ k' ∈ Finset.Nat.antidiagonalTuple s (d 1),
          (Nat.multinomial Finset.univ k' : K) *
            coeff (d 0)
              ((multiPolylogTupleSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ))).subst
                (1 - rescale (-1) (exp K))) := by
  rw [auxPolylogExpPartial, map_sum]
  have hterm_lhs :
      (∑ N ∈ Finset.range (M + 1),
        MvPowerSeries.coeff d
          (embedU K (auxPolylogExpSlice K s N) * embedT K (1 - rescale (-1) (exp K)) ^ N)) =
      ∑ N ∈ Finset.range (M + 1),
        (((d 1).factorial : K)⁻¹ *
          ∑ k' ∈ Finset.Nat.antidiagonalTuple s (d 1),
            (Nat.multinomial Finset.univ k' : K) *
              algebraMap ℚ K
                (multiPolylogTupleCoeff (List.ofFn fun i : Fin s ↦ -(k' i : ℤ)) N)) *
        coeff (d 0) ((1 - rescale (-1) (exp K)) ^ N) := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [mul_comm, ← embedT_pow, coeff_embedT_mul_embedU, coeff_auxPolylogExpSlice, mul_comm]
  rw [hterm_lhs]
  have h0 : MvPowerSeries.constantCoeff (1 - rescale (-1) (exp K)) = 0 := by
    rw [← constantCoeff_eq]
    simp only [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hsub : HasSubst (1 - rescale (-1) (exp K)) := HasSubst.of_constantCoeff_zero h0
  have hsubst : ∀ k' : Fin s → ℕ,
      coeff (d 0)
        ((multiPolylogTupleSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ))).subst
          (1 - rescale (-1) (exp K))) =
      ∑ N ∈ Finset.range (M + 1),
        algebraMap ℚ K
          (multiPolylogTupleCoeff (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) N) *
          coeff (d 0) ((1 - rescale (-1) (exp K)) ^ N) := by
    intro k'
    rw [PowerSeries.coeff_subst' hsub,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1))]
    · refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [coeff_multiPolylogTupleSeries, smul_eq_mul]
    · intro N hN
      rw [Function.mem_support, ne_eq] at hN
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      apply hN
      rw [coeff_pow_one_sub_rescale_neg_one_exp_eq_zero K (by omega), smul_zero]
  simp_rw [hsubst, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) _ ↦ ?_
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  ring

/-- Product recurrence for `auxPolylogExpPartial K s M` up to $T$-degree $M$. -/
private lemma prod_one_sub_mul_auxPolylogExpPartial (K : Type*) [Field K] [CharZero K] (s M : ℕ)
    (d : Fin 2 →₀ ℕ) (hd : d 0 ≤ M) :
    MvPowerSeries.coeff d
      ((∏ j ∈ Finset.range s,
        (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) *
          embedT K (1 - rescale (-1) (exp K)))) *
        auxPolylogExpPartial K s M) =
      MvPowerSeries.coeff d
        (embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) *
          embedT K ((1 - rescale (-1) (exp K)) ^ s)) := by
  have hvanish : ∀ (F : MvPowerSeries (Fin 2) K) (e : Fin 2 →₀ ℕ), e 0 ≤ M →
      MvPowerSeries.coeff e (F * embedT K (1 - rescale (-1) (exp K)) ^ (M + 1)) = 0 := by
    intro F e he
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hv0 : v 0 ≤ M := by
      have : u 0 + v 0 = e 0 := by simpa using DFunLike.congr_fun huv 0
      omega
    dsimp only
    rw [← embedT_pow, coeff_embedT]
    split_ifs with hv1
    · rw [coeff_pow_one_sub_rescale_neg_one_exp_eq_zero K (by omega), mul_zero]
    · rw [mul_zero]
  induction s generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, zero_mul, Nat.zero_div,
      Nat.cast_zero, pow_zero, embedT_one, mul_one, auxPolylogExpPartial]
    rw [Finset.sum_eq_single 0]
    · simp [auxPolylogExpSlice]
    · intro N _ hN
      cases N with
      | zero => exact absurd rfl hN
      | succ N => simp [auxPolylogExpSlice]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0
  | succ s ih =>
    let W := embedT K (1 - rescale (-1) (exp K))
    let E := embedU K (rescale ((s + 1 : ℕ) : K) (exp K))
    have hstep :
        (1 - E * W) * auxPolylogExpPartial K (s + 1) M =
          E * W * auxPolylogExpPartial K s M -
            (E * embedU K (auxPolylogExpSlice K (s + 1) M + auxPolylogExpSlice K s M)) *
              W ^ (M + 1) := by
      have hS1 : auxPolylogExpPartial K (s + 1) M =
          ∑ N ∈ Finset.range M, embedU K (auxPolylogExpSlice K (s + 1) (N + 1)) * W ^ (N + 1) := by
        rw [auxPolylogExpPartial, Finset.sum_range_succ']
        simp [auxPolylogExpSlice, W]
      have hS_sum :
          auxPolylogExpPartial K (s + 1) M + auxPolylogExpPartial K s M =
            (∑ N ∈ Finset.range M,
              embedU K (auxPolylogExpSlice K (s + 1) N + auxPolylogExpSlice K s N) * W ^ N) +
              embedU K (auxPolylogExpSlice K (s + 1) M + auxPolylogExpSlice K s M) * W ^ M := by
        calc
          auxPolylogExpPartial K (s + 1) M + auxPolylogExpPartial K s M
              = (∑ N ∈ Finset.range M, embedU K (auxPolylogExpSlice K (s + 1) N) * W ^ N) +
                  embedU K (auxPolylogExpSlice K (s + 1) M) * W ^ M +
                  ((∑ N ∈ Finset.range M, embedU K (auxPolylogExpSlice K s N) * W ^ N) +
                    embedU K (auxPolylogExpSlice K s M) * W ^ M) := by
                rw [auxPolylogExpPartial, auxPolylogExpPartial, Finset.sum_range_succ,
                  Finset.sum_range_succ]
          _ = (∑ N ∈ Finset.range M,
                (embedU K (auxPolylogExpSlice K (s + 1) N) * W ^ N +
                  embedU K (auxPolylogExpSlice K s N) * W ^ N)) +
                (embedU K (auxPolylogExpSlice K (s + 1) M) * W ^ M +
                  embedU K (auxPolylogExpSlice K s M) * W ^ M) := by
                rw [Finset.sum_add_distrib]
                ring
          _ = _ := by
                simp only [embedU_add, add_mul]
      have hS1_rec :
          auxPolylogExpPartial K (s + 1) M =
            E * W * ∑ N ∈ Finset.range M,
              embedU K (auxPolylogExpSlice K (s + 1) N + auxPolylogExpSlice K s N) * W ^ N := by
        rw [hS1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        have hrec := auxPolylogExpSlice_rec K s N
        have hrec' : auxPolylogExpSlice K (s + 1) (N + 1) =
            rescale ((s + 1 : ℕ) : K) (exp K) *
              (auxPolylogExpSlice K (s + 1) N + auxPolylogExpSlice K s N) := by
          linear_combination hrec
        rw [hrec', embedU_mul]
        dsimp [E]
        rw [pow_succ']
        ring
      calc
        (1 - E * W) * auxPolylogExpPartial K (s + 1) M
            = auxPolylogExpPartial K (s + 1) M -
                E * W * (auxPolylogExpPartial K (s + 1) M + auxPolylogExpPartial K s M) +
                E * W * auxPolylogExpPartial K s M := by ring
        _ = E * W * auxPolylogExpPartial K s M -
              (E * embedU K (auxPolylogExpSlice K (s + 1) M + auxPolylogExpSlice K s M)) *
                W ^ (M + 1) := by
            rw [hS_sum, hS1_rec, pow_succ']
            ring
    have hprod_split :
        (∏ j ∈ Finset.range (s + 1),
          (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
          auxPolylogExpPartial K (s + 1) M =
        (∏ j ∈ Finset.range s,
          (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
          ((1 - E * W) * auxPolylogExpPartial K (s + 1) M) := by
      rw [Finset.prod_range_succ]
      ring
    have hcomm :
        (∏ j ∈ Finset.range s,
          (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
          (E * W) * auxPolylogExpPartial K s M =
        (E * W) * ((∏ j ∈ Finset.range s,
          (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
          auxPolylogExpPartial K s M) := by ring
    have hv_term := hvanish
      ((∏ j ∈ Finset.range s,
        (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
        (E * embedU K (auxPolylogExpSlice K (s + 1) M + auxPolylogExpSlice K s M)))
      d hd
    have hv_term' :
        MvPowerSeries.coeff d
          ((∏ j ∈ Finset.range s,
            (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)) *
            (E * embedU K (auxPolylogExpSlice K (s + 1) M + auxPolylogExpSlice K s M) *
              W ^ (M + 1))) = 0 := by
      rw [← mul_assoc]
      exact hv_term
    have htri : ((s + 1) * (s + 1 + 1) / 2 : ℕ) = s * (s + 1) / 2 + (s + 1) := by
      induction s with
      | zero => rfl
      | succ k _ =>
        have hquad : (k + 1 + 1) * (k + 1 + 1 + 1) = (k + 1) * (k + 1 + 1) + 2 * (k + 1 + 1) := by
          ring
        omega
    have heq_rhs :
        (E * W) *
          (embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) *
            embedT K ((1 - rescale (-1) (exp K)) ^ s)) =
        embedU K (rescale ((((s + 1) * (s + 1 + 1) / 2 : ℕ) : K)) (exp K)) *
          embedT K ((1 - rescale (-1) (exp K)) ^ (s + 1)) := by
      rw [htri, Nat.cast_add, ← PowerSeries.exp_mul_exp_eq_exp_add, embedU_mul,
        pow_succ, embedT_mul]
      dsimp [E, W]
      ring
    rw [show embedT K (1 - rescale (-1) (exp K)) = W from rfl, hprod_split, hstep, mul_sub,
      map_sub, hv_term', sub_zero, ← mul_assoc, hcomm, ← heq_rhs]
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hv0 : v 0 ≤ M := by
      have : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
      omega
    rw [ih v hv0]

/-- Antidiagonal sum reduction when the left factor is embedded along variable $0$ (`embedT`). -/
private lemma sum_antidiagonal_embedT_mul (K : Type*) [Field K]
    (F : K⟦X⟧) (H : MvPowerSeries (Fin 2) K) (e : Fin 2 →₀ ℕ) :
    (∑ p ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff p.1 (embedT K F) * MvPowerSeries.coeff p.2 H) =
    ∑ a ∈ Finset.range (e 0 + 1),
      coeff a F * MvPowerSeries.coeff (Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1)) H := by
  refine Finset.sum_bij_ne_zero
    (fun p _ _ ↦ p.1 0)
    (fun p hp _ ↦ ?_)
    (fun p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq ↦ ?_)
    (fun a ha hne ↦ ?_)
    (fun p hp hne ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = e 0 := by simpa using DFunLike.congr_fun hp 0
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_antidiagonal] at hp₁ hp₂
    have hu1_1 : p₁.1 1 = 0 := by
      by_contra h1
      apply hne₁
      simp [coeff_embedT, h1]
    have hu2_1 : p₂.1 1 = 0 := by
      by_contra h1
      apply hne₂
      simp [coeff_embedT, h1]
    have hu_eq : p₁.1 = p₂.1 := by
      ext j
      fin_cases j
      · simp [heq]
      · simp [hu1_1, hu2_1]
    have hv_eq : p₁.2 = p₂.2 := by
      ext j
      have h1 := DFunLike.congr_fun hp₁ j
      have h2 := DFunLike.congr_fun hp₂ j
      simp only [Finsupp.add_apply] at h1 h2
      have := DFunLike.congr_fun hu_eq j
      omega
    exact Prod.ext hu_eq hv_eq
  · refine ⟨(Finsupp.single 0 a, Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1)),
      ?_, ?_, by simp⟩
    · rw [Finset.mem_antidiagonal]
      rw [Finset.mem_range] at ha
      ext j
      fin_cases j
      · simp
        omega
      · simp
    · intro hzero
      apply hne
      simpa using hzero
  · rw [Finset.mem_antidiagonal] at hp
    have hu1 : p.1 1 = 0 := by
      by_contra h1
      apply hne
      simp [coeff_embedT, h1]
    have hu_eq : p.1 = Finsupp.single 0 (p.1 0) := by
      ext j
      fin_cases j
      · simp
      · simp [hu1]
    have hv_eq : p.2 = Finsupp.single 0 (e 0 - p.1 0) + Finsupp.single 1 (e 1) := by
      ext j
      have hj := DFunLike.congr_fun hp j
      simp only [Finsupp.add_apply] at hj
      fin_cases j <;> simp at hj ⊢ <;> omega
    rw [hu_eq, hv_eq, coeff_embedT]
    simp

/-! ### Theorem 3.2 (`\label{thmm4}`, `\eqref{eqnnnew6}` repaired): Bivariate Generating Function -/

/-- Cleared-denominator bivariate exponential generating function identity (**Theorem 3.2**
`\label{thmm4}`, `\eqref{eqnnnew6}` repaired) in $K\llbracket X_0, X_1\rrbracket$ for order
$r = s + 1 \ge 1$ and $\alpha + \beta \ne 0$:
$$(1 + e^{X_0})^s \Bigl(\prod_{j=0}^{s-1} (e^{X_0} + e^{(j+1)X_1} - e^{X_0 + (j+1)X_1})\Bigr)
\sum_{n,m \ge 0} \mathcal{D}_n^{(m)}(x, y; \alpha, \beta, \gamma) \frac{X_0^n}{n!}\frac{X_1^m}{m!}$$
$$= 2 e^{\left(\frac{s \gamma y + \alpha}{\alpha + \beta} + \frac{s(s+1)}{2}\right) X_1}
e^{\left(s \frac{x \gamma + \alpha}{\alpha + \beta} + s\right) X_0} (1 - e^{-X_0})^s.$$ -/
theorem symmMultiPolyEulerBivariateSeries_mul_denom (K : Type*) [Field K] [CharZero K]
    (s : ℕ) {α β : K} (hab : α + β ≠ 0) (γ x y : K) :
    ((1 + embedT K (rescale 1 (exp K))) ^ s *
      ∏ j ∈ Finset.range s,
        (embedT K (rescale 1 (exp K)) + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
          embedT K (rescale 1 (exp K)) * embedU K (rescale ((j + 1 : ℕ) : K) (exp K)))) *
      bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) =
    (2 : MvPowerSeries (Fin 2) K) *
      embedU K (rescale (((s : K) * γ * y + α) / (α + β) +
        (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) *
      embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
      embedT K ((1 - rescale (-1) (exp K)) ^ s) := by
  set ξ : K := (x * γ - β) / (α + β)
  set η : K := ((s : K) * γ * y + α) / (α + β)
  set E_T1 := embedT K (rescale 1 (exp K))
  set E_Tm1 := embedT K (rescale (-1) (exp K))
  let W : MvPowerSeries (Fin 2) K := embedT K (1 - rescale (-1) (exp K))
  let G : MvPowerSeries (Fin 2) K := fun e ↦
    (((e 0).factorial : K)⁻¹ * ((e 1).factorial : K)⁻¹) *
      ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1),
        (Nat.multinomial Finset.univ k' : K) *
          multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0)
  have hbivar : bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) =
      embedU K (rescale η (exp K)) * G := by
    ext e
    rw [coeff_bivarExpGenSeries, MvPowerSeries.coeff_mul]
    simp only [symmMultiPolyEulerVal, sum_antidiagonalTuple_succ]
    have hsplit :
        (∑ p ∈ Finset.antidiagonal e,
          MvPowerSeries.coeff p.1 (embedU K (rescale η (exp K))) *
            MvPowerSeries.coeff p.2 G) =
        ∑ i ∈ Finset.range (e 1 + 1),
          MvPowerSeries.coeff (Finsupp.single 1 i) (embedU K (rescale η (exp K))) *
            MvPowerSeries.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 - i)) G := by
      refine Finset.sum_bij_ne_zero
        (fun p _ _ ↦ p.1 1)
        (fun p hp _ ↦ ?_)
        (fun p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq ↦ ?_)
        (fun i hi hne ↦ ?_)
        (fun p hp hne ↦ ?_)
      · rw [Finset.mem_antidiagonal] at hp
        have h1 : p.1 1 + p.2 1 = e 1 := by simpa using DFunLike.congr_fun hp 1
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_antidiagonal] at hp₁ hp₂
        have hu1_0 : p₁.1 0 = 0 := by
          by_contra h0
          apply hne₁
          simp [coeff_embedU, h0]
        have hu2_0 : p₂.1 0 = 0 := by
          by_contra h0
          apply hne₂
          simp [coeff_embedU, h0]
        have hu_eq : p₁.1 = p₂.1 := by
          ext j
          fin_cases j
          · simp [hu1_0, hu2_0]
          · simp [heq]
        have hv_eq : p₁.2 = p₂.2 := by
          ext j
          have h1 := DFunLike.congr_fun hp₁ j
          have h2 := DFunLike.congr_fun hp₂ j
          simp only [Finsupp.add_apply] at h1 h2
          have := DFunLike.congr_fun hu_eq j
          omega
        exact Prod.ext hu_eq hv_eq
      · refine ⟨(Finsupp.single 1 i, Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 - i)),
          ?_, ?_, by simp⟩
        · rw [Finset.mem_antidiagonal]
          rw [Finset.mem_range] at hi
          ext j
          fin_cases j
          · simp
          · simp
            omega
        · intro hzero
          apply hne
          simpa using hzero
      · rw [Finset.mem_antidiagonal] at hp
        have hu0 : p.1 0 = 0 := by
          by_contra h0
          apply hne
          simp [coeff_embedU, h0]
        have hu_eq : p.1 = Finsupp.single 1 (p.1 1) := by
          ext j
          fin_cases j <;> simp [hu0]
        have hv_eq : p.2 = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 - p.1 1) := by
          ext j
          have hj := DFunLike.congr_fun hp j
          simp only [Finsupp.add_apply] at hj
          fin_cases j <;> simp at hj ⊢ <;> omega
        rw [← hu_eq, ← hv_eq]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ e 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hG_entry :
        MvPowerSeries.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 - i)) G =
          (((e 0).factorial : K)⁻¹ * ((e 1 - i).factorial : K)⁻¹) *
            ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1 - i),
              (Nat.multinomial Finset.univ k' : K) *
                multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0) := by
      change G _ = _
      simp [G]
    rw [hG_entry]
    simp only [coeff_embedU, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte,
      Finsupp.single_eq_same, coeff_rescale, coeff_exp]
    rw [map_div₀, map_one (algebraMap ℚ K), map_natCast, one_div]
    have hfac : ((e 1).factorial : K)⁻¹ * ((e 1).choose i : K) =
        (i.factorial : K)⁻¹ * ((e 1 - i).factorial : K)⁻¹ := by
      have hch := choose_factorial_ratio K (e 1) i him
      have he10 : ((e 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc
        ((e 1).factorial : K)⁻¹ * ((e 1).choose i : K)
            = ((e 1).factorial : K)⁻¹ *
                (((e 1).factorial : K) * ((i.factorial : K)⁻¹ * ((e 1 - i).factorial : K)⁻¹)) := by
              rw [hch]
        _ = (i.factorial : K)⁻¹ * ((e 1 - i).factorial : K)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ he10, one_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) hk' ↦ ?_
    have hk'_sum : ∑ u : Fin s, k' u = e 1 - i := Finset.Nat.mem_antidiagonalTuple.mp hk'
    have hmult := multinomial_snoc s (e 1) i him k' hk'_sum
    have hidx : symmMultiPolyEulerIndex s (Fin.snoc k' i) =
        List.ofFn fun j : Fin s ↦ -(k' j : ℤ) := by
      ext j
      simp [symmMultiPolyEulerIndex]
    have hshift := multiPolyEulerVal_eq_rescale_shift K
      (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) hab γ x (e 0)
    have hpowA : (α + β) ^ e 0 ≠ 0 := pow_ne_zero _ hab
    have hdivA : multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) α β γ x (e 0) /
        (α + β) ^ e 0 =
        multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0) := by
      rw [hshift, mul_div_cancel_left₀ _ hpowA]
    rw [hmult, Nat.cast_mul, hidx, hdivA, Fin.snoc_last, div_eq_mul_inv]
    dsimp [η]
    rw [div_eq_mul_inv]
    calc
      (((e 0).factorial : K)⁻¹ * ((e 1).factorial : K)⁻¹) *
          (((e 1).choose i : K) * (Nat.multinomial Finset.univ k' : K) *
            multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0) *
            (((s : K) * γ * y + α) * (α + β)⁻¹) ^ i)
          = (((e 0).factorial : K)⁻¹ * (((e 1).factorial : K)⁻¹ * ((e 1).choose i : K))) *
              (Nat.multinomial Finset.univ k' : K) *
              multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0) *
              (((s : K) * γ * y + α) * (α + β)⁻¹) ^ i := by
            ring
      _ = ((((s : K) * γ * y + α) * (α + β)⁻¹) ^ i * (i.factorial : K)⁻¹) *
            (((e 0).factorial : K)⁻¹ * ((e 1 - i).factorial : K)⁻¹ *
              ((Nat.multinomial Finset.univ k' : K) *
                multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ (e 0))) := by
            rw [hfac]
            ring
  have hG_step : ∀ (M : ℕ) (e : Fin 2 →₀ ℕ), e 0 ≤ M →
      MvPowerSeries.coeff e ((E_Tm1 + 1) ^ s * G) =
        MvPowerSeries.coeff e
          ((2 : MvPowerSeries (Fin 2) K) *
            embedT K (rescale ((s : K) * ξ) (exp K)) *
            auxPolylogExpPartial K s M) := by
    intro M e he
    have hpow : (E_Tm1 + 1) ^ s = embedT K ((rescale (-1) (exp K) + 1) ^ s) := by
      rw [embedT_pow, embedT_add, embedT_one]
    rw [hpow, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    have h2eq : (2 : MvPowerSeries (Fin 2) K) * embedT K (rescale ((s : K) * ξ) (exp K)) =
        embedT K ((2 : K⟦X⟧) * rescale ((s : K) * ξ) (exp K)) := by
      rw [show (2 : MvPowerSeries (Fin 2) K) = MvPowerSeries.C (2 : K) from
        (map_ofNat MvPowerSeries.C 2).symm, ← embedT_C, ← embedT_mul,
        show C (2 : K) = (2 : K⟦X⟧) from map_ofNat C 2]
    rw [h2eq, sum_antidiagonal_embedT_mul, sum_antidiagonal_embedT_mul]
    have hlhs :
        (∑ a ∈ Finset.range (e 0 + 1),
          coeff a ((rescale (-1) (exp K) + 1) ^ s) *
            MvPowerSeries.coeff (Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1)) G) =
        ((e 1).factorial : K)⁻¹ *
          ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1),
            (Nat.multinomial Finset.univ k' : K) *
              coeff (e 0)
                ((rescale (-1) (exp K) + 1) ^ s *
                  multiPolyEulerSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ) := by
      have hG_entry : ∀ a : ℕ,
          MvPowerSeries.coeff (Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1)) G =
            (((e 0 - a).factorial : K)⁻¹ * ((e 1).factorial : K)⁻¹) *
              ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1),
                (Nat.multinomial Finset.univ k' : K) *
                  multiPolyEulerVal K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ))
                    1 0 1 ξ (e 0 - a) := by
        intro a
        change G _ = _
        simp [G]
      simp_rw [hG_entry, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) _ ↦ ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [coeff_multiPolyEulerSeries]
      ring
    have hrhs :
        (∑ a ∈ Finset.range (e 0 + 1),
          coeff a ((2 : K⟦X⟧) * rescale ((s : K) * ξ) (exp K)) *
            MvPowerSeries.coeff (Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1))
              (auxPolylogExpPartial K s M)) =
        ((e 1).factorial : K)⁻¹ *
          ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1),
            (Nat.multinomial Finset.univ k' : K) *
              coeff (e 0)
                (((2 : K⟦X⟧) * rescale ((s : K) * ξ) (exp K)) *
                  ((multiPolylogTupleSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ))).subst
                    (1 - rescale (-1) (exp K)))) := by
      have ha_le : ∀ a ∈ Finset.range (e 0 + 1),
          ((Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1) : Fin 2 →₀ ℕ)) 0 ≤ M := by
        intro a _
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
        omega
      have hterm : ∀ a ∈ Finset.range (e 0 + 1),
          coeff a ((2 : K⟦X⟧) * rescale ((s : K) * ξ) (exp K)) *
            MvPowerSeries.coeff (Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1))
              (auxPolylogExpPartial K s M) =
          coeff a ((2 : K⟦X⟧) * rescale ((s : K) * ξ) (exp K)) *
            (((e 1).factorial : K)⁻¹ *
              ∑ k' ∈ Finset.Nat.antidiagonalTuple s (e 1),
                (Nat.multinomial Finset.univ k' : K) *
                  coeff (e 0 - a)
                    ((multiPolylogTupleSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ))).subst
                      (1 - rescale (-1) (exp K)))) := by
        intro a ha
        rw [coeff_auxPolylogExpPartial_of_le K s M _ (ha_le a ha)]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) _ ↦ ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hlhs, hrhs]
    congr 1
    refine Finset.sum_congr rfl fun (k' : Fin s → ℕ) _ ↦ ?_
    congr 2
    have hmul_eul := mul_multiPolyEulerSeries K (List.ofFn fun j : Fin s ↦ -(k' j : ℤ)) 1 0 1 ξ
    simp only [List.length_ofFn, add_zero, mul_one, rescale_zero_exp] at hmul_eul
    rw [hmul_eul]
    ring
  let P : MvPowerSeries (Fin 2) K :=
    ∏ j ∈ Finset.range s,
      (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)
  have hP_step : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (P * ((E_Tm1 + 1) ^ s * G)) =
        MvPowerSeries.coeff d
          (P * ((2 : MvPowerSeries (Fin 2) K) *
            embedT K (rescale ((s : K) * ξ) (exp K)) *
            auxPolylogExpPartial K s (d 0))) := by
    intro d
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hv0 : v 0 ≤ d 0 := by
      have : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
      omega
    rw [hG_step (d 0) v hv0]
  have hP_eval : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d
        (P * ((2 : MvPowerSeries (Fin 2) K) *
          embedT K (rescale ((s : K) * ξ) (exp K)) *
          auxPolylogExpPartial K s (d 0))) =
      MvPowerSeries.coeff d
        ((2 : MvPowerSeries (Fin 2) K) *
          embedT K (rescale ((s : K) * ξ) (exp K)) *
          (embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) *
            embedT K ((1 - rescale (-1) (exp K)) ^ s))) := by
    intro d
    have hassoc : P * ((2 : MvPowerSeries (Fin 2) K) *
        embedT K (rescale ((s : K) * ξ) (exp K)) *
        auxPolylogExpPartial K s (d 0)) =
        ((2 : MvPowerSeries (Fin 2) K) * embedT K (rescale ((s : K) * ξ) (exp K))) *
          (P * auxPolylogExpPartial K s (d 0)) := by ring
    rw [hassoc, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hv0 : v 0 ≤ d 0 := by
      have : u 0 + v 0 = d 0 := by simpa using DFunLike.congr_fun huv 0
      omega
    rw [prod_one_sub_mul_auxPolylogExpPartial K s (d 0) v hv0]
  have hET1_factor :
      E_T1 * (E_Tm1 + 1) = 1 + E_T1 := by
    dsimp [E_T1, E_Tm1]
    rw [mul_add, mul_one, ← embedT_mul, PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel,
      rescale_zero_exp, embedT_one, add_comm]
  have hET1_prod :
      E_T1 ^ s * P =
        ∏ j ∈ Finset.range s,
          (E_T1 + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
            E_T1 * embedU K (rescale ((j + 1 : ℕ) : K) (exp K))) := by
    have hpow_prod : E_T1 ^ s = ∏ _j ∈ Finset.range s, E_T1 := by simp
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc
      E_T1 * (1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * W)
          = E_T1 - embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) * (E_T1 * W) := by ring
      _ = E_T1 + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
            E_T1 * embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) := by
          have hEW : E_T1 * W = E_T1 - 1 := by
            dsimp [E_T1, W]
            rw [← embedT_mul, mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add,
              add_neg_cancel, rescale_zero_exp, embedT_sub, embedT_one]
          rw [hEW]
          ring
  have hlhs_full :
      ((1 + E_T1) ^ s *
        ∏ j ∈ Finset.range s,
          (E_T1 + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
            E_T1 * embedU K (rescale ((j + 1 : ℕ) : K) (exp K)))) *
        bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) =
      (embedU K (rescale η (exp K)) * E_T1 ^ (2 * s)) * (P * ((E_Tm1 + 1) ^ s * G)) := by
    rw [hbivar, ← hET1_factor, mul_pow, ← hET1_prod, two_mul, pow_add]
    ring
  have hrhs_full :
      (embedU K (rescale η (exp K)) * E_T1 ^ (2 * s)) *
        ((2 : MvPowerSeries (Fin 2) K) *
          embedT K (rescale ((s : K) * ξ) (exp K)) *
          (embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) *
            embedT K ((1 - rescale (-1) (exp K)) ^ s))) =
      (2 : MvPowerSeries (Fin 2) K) *
        embedU K (rescale (η + (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) *
        embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
        embedT K ((1 - rescale (-1) (exp K)) ^ s) := by
    have hEU_comb :
        embedU K (rescale η (exp K)) *
          embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) =
        embedU K (rescale (η + (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) := by
      rw [← embedU_mul, PowerSeries.exp_mul_exp_eq_exp_add]
    have hET_pow : E_T1 ^ (2 * s) = embedT K (rescale ((2 * s : ℕ) : K) (exp K)) := by
      dsimp [E_T1]
      rw [← embedT_pow, rescale_exp_pow]
      simp
    have hET_comb :
        E_T1 ^ (2 * s) * embedT K (rescale ((s : K) * ξ) (exp K)) =
          embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) := by
      rw [hET_pow, ← embedT_mul, PowerSeries.exp_mul_exp_eq_exp_add]
      congr 3
      dsimp [ξ]
      push_cast
      have h1 : (s : K) * ((x * γ - β) / (α + β)) + (s : K) =
          (s : K) * ((x * γ + α) / (α + β)) := by
        rw [← mul_add_one, ← div_self hab, ← add_div]
        have hnum : x * γ - β + (α + β) = x * γ + α := by ring
        rw [hnum]
      linear_combination h1
    calc
      (embedU K (rescale η (exp K)) * E_T1 ^ (2 * s)) *
          ((2 : MvPowerSeries (Fin 2) K) *
            embedT K (rescale ((s : K) * ξ) (exp K)) *
            (embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K)) *
              embedT K ((1 - rescale (-1) (exp K)) ^ s)))
          = (2 : MvPowerSeries (Fin 2) K) *
              (embedU K (rescale η (exp K)) *
                embedU K (rescale (((s * (s + 1) / 2 : ℕ) : K)) (exp K))) *
              (E_T1 ^ (2 * s) * embedT K (rescale ((s : K) * ξ) (exp K))) *
              embedT K ((1 - rescale (-1) (exp K)) ^ s) := by ring
      _ = (2 : MvPowerSeries (Fin 2) K) *
            embedU K (rescale (η + (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) *
            embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
            embedT K ((1 - rescale (-1) (exp K)) ^ s) := by
          rw [hEU_comb, hET_comb]
  ext d
  rw [hlhs_full, ← hrhs_full, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  rw [hP_step v, hP_eval]

/-- **Theorem 3.2** (`\label{thmm4}`, `\eqref{eqnnnew6}` repaired): explicit bivariate generating
series of $\mathcal{D}_n^{(m)}(x, y; \alpha, \beta, \gamma)$ in $K\llbracket X_0, X_1\rrbracket$
for order $r = s + 1 \ge 1$ and $\alpha + \beta \ne 0$. -/
theorem symmMultiPolyEulerBivariateSeries_eq (K : Type*) [Field K] [CharZero K]
    (s : ℕ) {α β : K} (hab : α + β ≠ 0) (γ x y : K) :
    bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) =
      (2 : MvPowerSeries (Fin 2) K) *
        embedU K (rescale (((s : K) * γ * y + α) / (α + β) +
          (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) *
        embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
        embedT K ((1 - rescale (-1) (exp K)) ^ s) *
        (((1 + embedT K (rescale 1 (exp K))) ^ s *
          ∏ j ∈ Finset.range s,
            (embedT K (rescale 1 (exp K)) + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
              embedT K (rescale 1 (exp K)) *
                embedU K (rescale ((j + 1 : ℕ) : K) (exp K))))⁻¹) := by
  let D := (1 + embedT K (rescale 1 (exp K))) ^ s *
    ∏ j ∈ Finset.range s,
      (embedT K (rescale 1 (exp K)) + embedU K (rescale ((j + 1 : ℕ) : K) (exp K)) -
        embedT K (rescale 1 (exp K)) * embedU K (rescale ((j + 1 : ℕ) : K) (exp K)))
  have hconst : MvPowerSeries.constantCoeff D ≠ 0 := by
    dsimp [D]
    rw [map_mul, map_pow, map_add, map_one, map_prod]
    have ht0 : MvPowerSeries.constantCoeff (embedT K (rescale 1 (exp K))) = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_embedT]
      simp
    have hu0 : ∀ j : ℕ,
        MvPowerSeries.constantCoeff (embedU K (rescale ((j + 1 : ℕ) : K) (exp K))) = 1 := by
      intro j
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_embedU]
      simp
    simp only [map_sub, map_add, map_mul, ht0, hu0]
    norm_num
  have hmul := symmMultiPolyEulerBivariateSeries_mul_denom K s hab γ x y
  change D * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) = _ at hmul
  calc
    bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y)
        = (D⁻¹ * D) * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y) := by
          rw [MvPowerSeries.inv_mul_cancel D hconst, one_mul]
    _ = D⁻¹ * (D * bivarExpGenSeries K (symmMultiPolyEulerVal K s α β γ x y)) := by ring
    _ = (2 : MvPowerSeries (Fin 2) K) *
          embedU K (rescale (((s : K) * γ * y + α) / (α + β) +
            (((s * (s + 1) / 2 : ℕ) : K))) (exp K)) *
          embedT K (rescale ((s : K) * ((x * γ + α) / (α + β)) + (s : K)) (exp K)) *
          embedT K ((1 - rescale (-1) (exp K)) ^ s) * D⁻¹ := by
        rw [hmul]
        ring

/-- Real specialization of **Theorem 3.2** (`\label{thmm4}`, `\eqref{eqnnnew6}` repaired) for
$a, b, c > 0$ with $ab \ne 1$ and order $r = s + 1 \ge 1$. -/
theorem symmMultiPolyEulerBivariateSeriesReal_eq (s : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a * b ≠ 1) (x y : ℝ) :
    bivarExpGenSeries ℝ (symmMultiPolyEulerReal s x y a b c) =
      (2 : MvPowerSeries (Fin 2) ℝ) *
        embedU ℝ (rescale (((s : ℝ) * Real.log c * y + Real.log a) /
          (Real.log a + Real.log b) + (((s * (s + 1) / 2 : ℕ) : ℝ))) (exp ℝ)) *
        embedT ℝ (rescale ((s : ℝ) * ((x * Real.log c + Real.log a) /
          (Real.log a + Real.log b)) + (s : ℝ)) (exp ℝ)) *
        embedT ℝ ((1 - rescale (-1) (exp ℝ)) ^ s) *
        (((1 + embedT ℝ (rescale 1 (exp ℝ))) ^ s *
          ∏ j ∈ Finset.range s,
            (embedT ℝ (rescale 1 (exp ℝ)) + embedU ℝ (rescale ((j + 1 : ℕ) : ℝ) (exp ℝ)) -
              embedT ℝ (rescale 1 (exp ℝ)) *
                embedU ℝ (rescale ((j + 1 : ℕ) : ℝ) (exp ℝ))))⁻¹) := by
  have hlog : Real.log a + Real.log b ≠ 0 := by
    rw [← Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
    intro hzero
    have hab_pos : 0 < a * b := mul_pos ha hb
    rcases Real.log_eq_zero.mp hzero with h | h | h
    · linarith
    · exact hab h
    · linarith
  exact symmMultiPolyEulerBivariateSeries_eq ℝ s hlog (Real.log c) x y

end SectionThree

end Papers.arxiv_1512_05293
