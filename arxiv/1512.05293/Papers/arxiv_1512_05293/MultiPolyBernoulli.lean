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

public import Papers.arxiv_1512_05293.MultiPolyEulerExpansions

/-!
# Section 4 (Part I): Generalized Multi Poly-Bernoulli Polynomials and Expansions

This module formalizes Definition 4.1, Theorem 4.2, and Theorem 4.4 of `arXiv:1512.05293`
(lines 472–560):
* **Definition 4.1** (`\label{multipolybernoulli}`, `\eqref{multipolybern}`): the formal
  exponential generating series `multiPolyBernoulliSeries` and polynomials
  `multiPolyBernoulliPoly` ($B_n^{(k_1,\dots,k_r)}(x; \alpha, \beta, \gamma)$), together with
  real specializations `multiPolyBernoulliReal` ($B_n^{(k_1,\dots,k_r)}(x; a, b, c)$) and
  `multiPolyBernoulliTwoParamReal` ($B_n^{(k_1,\dots,k_r)}(x; a, b)$);
* **Theorem 4.4** (`\label{thm41}`, `\eqref{eqnnew1}` repaired): binomial expansion in $x$
  (`multiPolyBernoulliVal_eq_sum_binomial` and `multiPolyBernoulliReal_eq_sum_binomial`);
* **Theorem 4.2** (`\label{addd}`): rising-factorial Stirling, falling-factorial Stirling
  (repaired with $(x)_m$), higher-order Bernoulli, and higher-order Frobenius–Euler (repaired
  with $j/r$) expansions (`multiPolyBernoulliVal_eq_sum_ascPochhammer`,
  `multiPolyBernoulliVal_eq_sum_descPochhammer`,
  `multiPolyBernoulliVal_eq_sum_higherOrderBernoulli`,
  `multiPolyBernoulliVal_eq_sum_frobeniusEuler`, and their real specializations).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionFourSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Shifted formal multiple polylogarithm series
$\widetilde{\mathrm{Li}}_k(X) = \sum_{m=0}^\infty [X^{m+r}]\,\mathrm{Li}_k(X)\,X^m$
($r = k.\text{length}$), satisfying $X^r \widetilde{\mathrm{Li}}_k(X) = \mathrm{Li}_k(X)$. -/
noncomputable def shiftedMultiPolylogSeries (k : List ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ algebraMap ℚ R (multiPolylogTupleCoeff k (m + k.length))

/-- Definitional formula for `shiftedMultiPolylogSeries`. -/
theorem shiftedMultiPolylogSeries_def (k : List ℤ) :
    shiftedMultiPolylogSeries R k =
      PowerSeries.mk fun m ↦ algebraMap ℚ R (multiPolylogTupleCoeff k (m + k.length)) := rfl

/-- Factoring $X^r$ out of `multiPolylogTupleSeries R k` for all $k : \text{List }\mathbb{Z}$. -/
theorem X_pow_mul_shiftedMultiPolylogSeries (k : List ℤ) :
    X ^ k.length * shiftedMultiPolylogSeries R k = multiPolylogTupleSeries R k := by
  ext m
  rw [coeff_X_pow_mul', coeff_multiPolylogTupleSeries]
  split_ifs with hkm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [Nat.add_sub_cancel_left, Nat.add_comm k.length d, shiftedMultiPolylogSeries_def, coeff_mk]
  · rw [multiPolylogTupleCoeff_eq_zero_of_lt (by omega), map_zero]

end SectionFourSeries

section SectionFourField

variable (K : Type*) [Field K] [CharZero K]

/-! ### Definition 4.1 (`\label{multipolybernoulli}`, `\eqref{multipolybern}`) -/

/-- Formal exponential generating series of the generalized multi poly-Bernoulli polynomials
$\sum_{n=0}^\infty B_n^{(k)}(x; \alpha, \beta, \gamma) \frac{X^n}{n!} =
\frac{\mathrm{Li}_k(1 - e^{-(\alpha+\beta)X})}{(e^{\beta X} - e^{-\alpha X})^r} e^{r\gamma x X}$
over a characteristic-zero field `K` (defined via divided exponentials so $X^r$ cancels
explicitly without division by $X$). -/
noncomputable def multiPolyBernoulliSeries (k : List ℤ) (α β γ x : K) : K⟦X⟧ :=
  (-1 : K⟦X⟧) ^ k.length *
    (divExpOne K (α + β) ^ k.length)⁻¹ *
    (divExpOne K (-(α + β)) ^ k.length *
      ((shiftedMultiPolylogSeries K k).subst (1 - rescale (-(α + β)) (exp K)))) *
    rescale (k.length * α + k.length * γ * x) (exp K)

/-- Definitional formula for `multiPolyBernoulliSeries`. -/
theorem multiPolyBernoulliSeries_def (k : List ℤ) (α β γ x : K) :
    multiPolyBernoulliSeries K k α β γ x =
      (-1 : K⟦X⟧) ^ k.length *
        (divExpOne K (α + β) ^ k.length)⁻¹ *
        (divExpOne K (-(α + β)) ^ k.length *
          ((shiftedMultiPolylogSeries K k).subst (1 - rescale (-(α + β)) (exp K)))) *
        rescale (k.length * α + k.length * γ * x) (exp K) := rfl

/-- Constant coefficient of `divExpOne K c ^ r` is `c ^ r ≠ 0` when `c ≠ 0`. -/
theorem constantCoeff_divExpOne_pow_ne_zero (r : ℕ) {c : K} (hc : c ≠ 0) :
    constantCoeff (divExpOne K c ^ r) ≠ 0 := by
  rw [map_pow, constantCoeff_divExpOne]
  exact pow_ne_zero r hc

/-- Factorization of $(e^{\beta X} - e^{-\alpha X})^r$ isolating $X^r$. -/
theorem bernoulliDenom_eq (r : ℕ) (α β : K) :
    (rescale β (exp K) - rescale (-α) (exp K)) ^ r =
      rescale (-(r * α)) (exp K) * (X ^ r * divExpOne K (α + β) ^ r) := by
  have hbase : rescale β (exp K) - rescale (-α) (exp K) =
      rescale (-α) (exp K) * (X * divExpOne K (α + β)) := by
    have hba : -α + (α + β) = β := by ring
    rw [X_mul_divExpOne, mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, hba]
  have harg : (r : K) * (-α) = -(r * α) := by ring
  rw [hbase, mul_pow, mul_pow, rescale_exp_pow, harg]

/-- Factorization of $(1 - e^{-cX})^r$ isolating $(-1)^r X^r$. -/
theorem subst_one_sub_rescale_exp_pow (r : ℕ) (c : K) :
    (1 - rescale (-c) (exp K)) ^ r =
      (-1 : K⟦X⟧) ^ r * (X ^ r * divExpOne K (-c) ^ r) := by
  have h1 : 1 - rescale (-c) (exp K) = (-1 : K⟦X⟧) * (X * divExpOne K (-c)) := by
    rw [X_mul_divExpOne]
    ring
  rw [h1, mul_pow, mul_pow]

/-- Defining functional equation (`\eqref{multipolybern}`): for $\alpha + \beta \ne 0$,
$(e^{\beta X} - e^{-\alpha X})^r \cdot \mathcal{B}^{(k)}(x; \alpha, \beta, \gamma; X) =
\mathrm{Li}_k(1 - e^{-(\alpha+\beta)X}) e^{r\gamma x X}$. -/
theorem mul_multiPolyBernoulliSeries (k : List ℤ) {α β : K} (hab : α + β ≠ 0) (γ x : K) :
    (rescale β (exp K) - rescale (-α) (exp K)) ^ k.length *
      multiPolyBernoulliSeries K k α β γ x =
      ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
        rescale (k.length * γ * x) (exp K) := by
  set U : K⟦X⟧ := 1 - rescale (-(α + β)) (exp K)
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by
    rw [← constantCoeff_eq, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hsubU : HasSubst U := HasSubst.of_constantCoeff_zero hU0
  have hli : (multiPolylogTupleSeries K k).subst U =
      (-1 : K⟦X⟧) ^ k.length * (X ^ k.length * divExpOne K (-(α + β)) ^ k.length) *
        ((shiftedMultiPolylogSeries K k).subst U) := by
    rw [← X_pow_mul_shiftedMultiPolylogSeries K k, subst_mul hsubU, subst_pow hsubU,
      subst_X hsubU, subst_one_sub_rescale_exp_pow]
  have hc := constantCoeff_divExpOne_pow_ne_zero K k.length hab
  have hinv := PowerSeries.mul_inv_cancel (divExpOne K (α + β) ^ k.length) hc
  have hexp : rescale (-(k.length * α)) (exp K) *
      rescale (k.length * α + k.length * γ * x) (exp K) =
      rescale (k.length * γ * x) (exp K) := by
    have harg : -(k.length * α) + (k.length * α + k.length * γ * x) =
        k.length * γ * x := by ring
    rw [PowerSeries.exp_mul_exp_eq_exp_add, harg]
  rw [bernoulliDenom_eq, multiPolyBernoulliSeries_def, hli]
  calc
    rescale (-(k.length * α)) (exp K) * (X ^ k.length * divExpOne K (α + β) ^ k.length) *
        ((-1 : K⟦X⟧) ^ k.length * (divExpOne K (α + β) ^ k.length)⁻¹ *
          (divExpOne K (-(α + β)) ^ k.length * ((shiftedMultiPolylogSeries K k).subst U)) *
          rescale (k.length * α + k.length * γ * x) (exp K))
        = (divExpOne K (α + β) ^ k.length * (divExpOne K (α + β) ^ k.length)⁻¹) *
            (rescale (-(k.length * α)) (exp K) *
              rescale (k.length * α + k.length * γ * x) (exp K)) *
            ((-1 : K⟦X⟧) ^ k.length *
              (X ^ k.length * divExpOne K (-(α + β)) ^ k.length) *
              ((shiftedMultiPolylogSeries K k).subst U)) := by ring
    _ = ((-1 : K⟦X⟧) ^ k.length * (X ^ k.length * divExpOne K (-(α + β)) ^ k.length) *
          ((shiftedMultiPolylogSeries K k).subst U)) *
          rescale (k.length * γ * x) (exp K) := by
        rw [hinv, one_mul, hexp]
        ring

/-- Left cancellation of $(e^{\beta X} - e^{-\alpha X})^r$ on `K⟦X⟧` when $\alpha + \beta \ne 0$. -/
theorem eq_of_bernoulliDenom_mul_eq (r : ℕ) {α β : K} (hab : α + β ≠ 0) {F G : K⟦X⟧}
    (h : (rescale β (exp K) - rescale (-α) (exp K)) ^ r * F =
      (rescale β (exp K) - rescale (-α) (exp K)) ^ r * G) : F = G := by
  rw [bernoulliDenom_eq] at h
  have hexp0 : rescale (r * α) (exp K) * rescale (-(r * α)) (exp K) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_exp]
  have hcancel : ∀ H : K⟦X⟧,
      rescale (r * α) (exp K) *
        (rescale (-(r * α)) (exp K) * (X ^ r * divExpOne K (α + β) ^ r) * H) =
        X ^ r * (divExpOne K (α + β) ^ r * H) := fun H ↦ by
    calc
      rescale (r * α) (exp K) *
          (rescale (-(r * α)) (exp K) * (X ^ r * divExpOne K (α + β) ^ r) * H)
          = (rescale (r * α) (exp K) * rescale (-(r * α)) (exp K)) *
              (X ^ r * (divExpOne K (α + β) ^ r * H)) := by ring
      _ = X ^ r * (divExpOne K (α + β) ^ r * H) := by rw [hexp0, one_mul]
  have h1 : X ^ r * (divExpOne K (α + β) ^ r * F) = X ^ r * (divExpOne K (α + β) ^ r * G) := by
    rw [← hcancel F, ← hcancel G]
    exact congrArg (fun P : K⟦X⟧ ↦ rescale (r * α) (exp K) * P) h
  have h2 : divExpOne K (α + β) ^ r * F = divExpOne K (α + β) ^ r * G := by
    ext m
    have hm := congrArg (coeff (m + r)) h1
    simpa only [coeff_X_pow_mul, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel] using hm
  have hc := constantCoeff_divExpOne_pow_ne_zero K r hab
  have hinv := PowerSeries.inv_mul_cancel (divExpOne K (α + β) ^ r) hc
  calc
    F = ((divExpOne K (α + β) ^ r)⁻¹ * divExpOne K (α + β) ^ r) * F := by rw [hinv, one_mul]
    _ = (divExpOne K (α + β) ^ r)⁻¹ * (divExpOne K (α + β) ^ r * F) := by rw [mul_assoc]
    _ = (divExpOne K (α + β) ^ r)⁻¹ * (divExpOne K (α + β) ^ r * G) := by rw [h2]
    _ = G := by rw [← mul_assoc, hinv, one_mul]

/-- The $n$-th generalized multi poly-Bernoulli value
$B_n^{(k)}(x; \alpha, \beta, \gamma) \in K$ (`\eqref{multipolybern}`). -/
noncomputable def multiPolyBernoulliVal (k : List ℤ) (α β γ x : K) (n : ℕ) : K :=
  (n.factorial : K) * coeff n (multiPolyBernoulliSeries K k α β γ x)

/-- Definitional formula for `multiPolyBernoulliVal`. -/
theorem multiPolyBernoulliVal_def (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      (n.factorial : K) * coeff n (multiPolyBernoulliSeries K k α β γ x) := rfl

/-- Coefficient of $X^n$ in `multiPolyBernoulliSeries K k α β γ x`. -/
@[simp]
theorem coeff_multiPolyBernoulliSeries (k : List ℤ) (α β γ x : K) (n : ℕ) :
    coeff n (multiPolyBernoulliSeries K k α β γ x) =
      (n.factorial : K)⁻¹ * multiPolyBernoulliVal K k α β γ x n := by
  rw [multiPolyBernoulliVal_def, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $n$-th generalized multi poly-Bernoulli polynomial
$B_n^{(k)}(X; \alpha, \beta, \gamma) \in K[X]$ (`\eqref{eqnnew1}`):
$B_n^{(k)}(X; \alpha, \beta, \gamma) = \sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i}
B_i^{(k)}(0; \alpha, \beta, 1) X^{n-i}$. -/
noncomputable def multiPolyBernoulliPoly (k : List ℤ) (α β γ : K) (n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.monomial (n - i)
      ((n.choose i : K) * (k.length * γ) ^ (n - i) * multiPolyBernoulliVal K k α β 1 0 i)

/-- Definitional formula for `multiPolyBernoulliPoly`. -/
theorem multiPolyBernoulliPoly_def (k : List ℤ) (α β γ : K) (n : ℕ) :
    multiPolyBernoulliPoly K k α β γ n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.monomial (n - i)
          ((n.choose i : K) * (k.length * γ) ^ (n - i) * multiPolyBernoulliVal K k α β 1 0 i) := rfl

/-- Real generalized multi poly-Bernoulli polynomial evaluation
$B_n^{(k)}(x; a, b, c) \in \mathbb{R}$ (`\eqref{multipolybern}`). -/
noncomputable def multiPolyBernoulliReal (k : List ℤ) (x a b c : ℝ) (n : ℕ) : ℝ :=
  multiPolyBernoulliVal ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-- Two-parameter real specialization $B_n^{(k)}(x; a, b) := B_n^{(k)}(x; a, b, e)$
(line 587). -/
noncomputable def multiPolyBernoulliTwoParamReal (k : List ℤ) (x a b : ℝ) (n : ℕ) : ℝ :=
  multiPolyBernoulliReal k x a b (Real.exp 1) n

/-- Definitional formula for `multiPolyBernoulliReal`. -/
theorem multiPolyBernoulliReal_def (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      multiPolyBernoulliVal ℝ k (Real.log a) (Real.log b) (Real.log c) x n := rfl

/-- Definitional formula for `multiPolyBernoulliTwoParamReal`. -/
theorem multiPolyBernoulliTwoParamReal_def (k : List ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyBernoulliTwoParamReal k x a b n = multiPolyBernoulliReal k x a b (Real.exp 1) n := rfl

/-- At $c = e$, `multiPolyBernoulliTwoParamReal k x a b n` simplifies to
`multiPolyBernoulliVal ℝ k (Real.log a) (Real.log b) 1 x n`. -/
@[simp]
theorem multiPolyBernoulliTwoParamReal_eq_val (k : List ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyBernoulliTwoParamReal k x a b n =
      multiPolyBernoulliVal ℝ k (Real.log a) (Real.log b) 1 x n := by
  simp [multiPolyBernoulliTwoParamReal_def, multiPolyBernoulliReal_def, Real.log_exp]

/-- At $a = c = e$ and $b = 1$, `multiPolyBernoulliReal` reduces to the classical multi
poly-Bernoulli polynomial $B_n^{(k)}(x)$ (`\eqref{multipolybernpolynomial}`). -/
@[simp]
theorem multiPolyBernoulliReal_exp_one_exp (k : List ℤ) (x : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x (Real.exp 1) 1 (Real.exp 1) n =
      multiPolyBernoulliVal ℝ k 1 0 1 x n := by
  simp [multiPolyBernoulliReal_def, Real.log_exp, Real.log_one]

/-- Exponential factorization of `multiPolyBernoulliSeries`:
$\mathcal{B}^{(k)}(x; \alpha, \beta, \gamma; X) =
\mathcal{B}^{(k)}(0; \alpha, \beta, 1; X) \cdot \exp(r\gamma x X)$. -/
theorem multiPolyBernoulliSeries_eq_zero_mul_exp (k : List ℤ) (α β γ x : K) :
    multiPolyBernoulliSeries K k α β γ x =
      multiPolyBernoulliSeries K k α β 1 0 * rescale (k.length * γ * x) (exp K) := by
  have harg : k.length * α + k.length * γ * x =
      (k.length * α + k.length * 1 * 0) + k.length * γ * x := by ring
  rw [multiPolyBernoulliSeries_def, multiPolyBernoulliSeries_def, harg,
    ← PowerSeries.exp_mul_exp_eq_exp_add]
  ring

/-! ### Theorem 4.4 (`\label{thm41}`, `\eqref{eqnnew1}` repaired) -/

/-- **Theorem 4.4** (`\label{thm41}`, `\eqref{eqnnew1}` repaired with $(r\gamma)^{n-i}$):
$B_n^{(k)}(x; \alpha, \beta, \gamma) =
\sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i} B_i^{(k)}(0; \alpha, \beta, 1) x^{n-i}$. -/
theorem multiPolyBernoulliVal_eq_sum_binomial (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : K) * (k.length * γ) ^ (n - i) *
          multiPolyBernoulliVal K k α β 1 0 i * x ^ (n - i) := by
  rw [multiPolyBernoulliVal_def, multiPolyBernoulliSeries_eq_zero_mul_exp, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_multiPolyBernoulliSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast,
    mul_pow, ← choose_factorial_ratio K n i hle]
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hi0, hni0]

/-- Evaluating `multiPolyBernoulliPoly K k α β γ n` at `x` recovers
`multiPolyBernoulliVal K k α β γ x n`. -/
@[simp]
theorem eval_multiPolyBernoulliPoly (k : List ℤ) (α β γ x : K) (n : ℕ) :
    (multiPolyBernoulliPoly K k α β γ n).eval x = multiPolyBernoulliVal K k α β γ x n := by
  rw [multiPolyBernoulliPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  rw [multiPolyBernoulliVal_eq_sum_binomial]

/-- Real specialization of **Theorem 4.4** (`\label{thm41}`, `\eqref{eqnnew1}` repaired):
$B_n^{(k)}(x; a, b, c) = \sum_{i=0}^n \binom{n}{i} (r \log c)^{n-i} B_i^{(k)}(0; a, b) x^{n-i}$. -/
theorem multiPolyBernoulliReal_eq_sum_binomial (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((k.length : ℝ) * Real.log c) ^ (n - i) *
          multiPolyBernoulliTwoParamReal k 0 a b i * x ^ (n - i) := by
  simp only [multiPolyBernoulliReal_def, multiPolyBernoulliTwoParamReal_eq_val]
  exact multiPolyBernoulliVal_eq_sum_binomial ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-! ### Theorem 4.2 (`\label{addd}`): Stirling, Bernoulli, and Frobenius–Euler Expansions -/

private noncomputable def expFamilyVal (F₀ : K⟦X⟧) (c : K) (n : ℕ) : K :=
  (n.factorial : K) * coeff n (F₀ * rescale c (exp K))

private lemma coeff_expFamily (F₀ : K⟦X⟧) (c : K) (n : ℕ) :
    coeff n (F₀ * rescale c (exp K)) = (n.factorial : K)⁻¹ * expFamilyVal K F₀ c n := by
  rw [expFamilyVal, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma multiPolyBernoulliVal_eq_expFamilyVal (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      expFamilyVal K (multiPolyBernoulliSeries K k α β 1 0) (k.length * γ * x) n := by
  rw [multiPolyBernoulliVal_def, multiPolyBernoulliSeries_eq_zero_mul_exp, expFamilyVal]

omit [CharZero K] in
private lemma descPochhammer_eval_natCast (m s : ℕ) :
    (descPochhammer K m).eval (s : K) = (m.factorial : K) * (s.choose m : K) := by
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
          rw [hsub, show m + 1 = 1 + m by omega,
            show s - (1 + m) + 1 = 1 + (s - (1 + m)) by omega]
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
      rw [Nat.choose_eq_zero_of_lt (by omega : s < m + 1), Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · ring
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
        ring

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
          rw [hsub, show m + 1 = 1 + m by omega,
            show s - (1 + m) + 1 = 1 + (s - (1 + m)) by omega]
          ring_nf
          linear_combination h1 - h2
        have hcast : ((s.choose (m + 1) * (m + 1) : ℕ) : K) =
            ((s.choose m * (s - m) : ℕ) : K) := congrArg Nat.cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : m ≤ s)] at hcast
        exact hcast
      rw [pow_succ, Nat.factorial_succ m]
      push_cast
      linear_combination ((-1 : K) ^ m * (m.factorial : K)) * hch
    · have hge : s ≤ m := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : s < m + 1), Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · ring
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
        ring

private lemma expFamilyVal_eq_sum_ascPochhammer (F₀ : K⟦X⟧) (a x : K) (n : ℕ) :
    expFamilyVal K F₀ (a * x) n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            expFamilyVal K F₀ (a * -(m : K)) (n - l) *
            (ascPochhammer K m).eval x := by
  let lhsPoly : K[X] := ∑ i ∈ Finset.range (n + 1),
    Polynomial.monomial (n - i) ((n.choose i : K) * a ^ (n - i) * expFamilyVal K F₀ 0 i)
  let rhsPoly : K[X] := ∑ m ∈ Finset.range (n + 1),
    (∑ l ∈ Finset.Icc m n,
      Polynomial.C (a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
        expFamilyVal K F₀ (a * -(m : K)) (n - l))) * ascPochhammer K m
  have heval_lhs : ∀ y : K, lhsPoly.eval y = expFamilyVal K F₀ (a * y) n := by
    intro y
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    rw [expFamilyVal, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h0 : F₀ = F₀ * rescale (0 : K) (exp K) := by rw [rescale_zero_exp, mul_one]
    have hci : coeff i F₀ = (i.factorial : K)⁻¹ * expFamilyVal K F₀ 0 i := by
      conv_lhs => rw [h0]
      exact coeff_expFamily K F₀ 0 i
    rw [hci, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_pow,
      ← choose_factorial_ratio K n i hle]
    have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni0 : ((n - i).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hi0, hni0]
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly ?_
    have hinf : (Set.range fun s : ℕ ↦ -(s : K)).Infinite :=
      Set.infinite_range_of_injective fun s₁ s₂ h ↦ Nat.cast_injective (neg_inj.mp h)
    refine hinf.mono ?_
    rintro _ ⟨s, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [heval_lhs]
    dsimp only [rhsPoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hbin :
        (∑ m ∈ Finset.range (s + 1),
          ((ascPochhammer K m).eval (-(s : K)) * (m.factorial : K)⁻¹) •
            ((rescale a (exp K) - 1) ^ m * rescale (a * -(m : K)) (exp K))) =
          rescale (a * -(s : K)) (exp K) := by
      have hstep : ∀ m ∈ Finset.range (s + 1),
          ((ascPochhammer K m).eval (-(s : K)) * (m.factorial : K)⁻¹) •
            ((rescale a (exp K) - 1) ^ m * rescale (a * -(m : K)) (exp K)) =
            (rescale (-a) (exp K) - 1) ^ m * 1 ^ (s - m) * (s.choose m : K⟦X⟧) := by
        intro m _
        have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hcoeff : (ascPochhammer K m).eval (-(s : K)) * (m.factorial : K)⁻¹ =
            (-1 : K) ^ m * (s.choose m : K) := by
          rw [ascPochhammer_eval_neg_natCast]
          field_simp [hm0]
        rw [hcoeff, one_pow, mul_one, smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
          map_natCast C, mul_comm ((-1 : K⟦X⟧) ^ m), mul_assoc (s.choose m : K⟦X⟧),
          ← mul_assoc ((-1 : K⟦X⟧) ^ m), ← mul_pow, mul_comm (s.choose m : K⟦X⟧)]
        congr 1
        have harg1 : (m : K) * (-a) = a * -(m : K) := by ring
        rw [← harg1, ← rescale_exp_pow, ← mul_pow, mul_assoc (-1 : K⟦X⟧), sub_mul,
          mul_comm (rescale a (exp K)), PowerSeries.exp_mul_exp_eq_exp_add,
          neg_add_cancel, rescale_zero_exp]
        ring
      rw [Finset.sum_congr rfl hstep, ← add_pow, sub_add_cancel, rescale_exp_pow]
      exact congrArg (fun c : K ↦ rescale c (exp K)) (by ring)
    have hps :
        F₀ * rescale (a * -(s : K)) (exp K) =
          ∑ m ∈ Finset.range (s + 1),
            ((ascPochhammer K m).eval (-(s : K))) •
              (rescale a (stirlingSecondPow K m) * (F₀ * rescale (a * -(m : K)) (exp K))) := by
      have hterm : ∀ m : ℕ,
          (m.factorial : K) • rescale a (stirlingSecondPow K m) =
            (rescale a (exp K) - 1) ^ m := by
        intro m
        have h0 := congrArg (rescale a)
          (PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := K) m)
        rw [map_pow, map_sub, map_one, smul_eq_C_mul, map_mul] at h0
        have hrc : rescale a (C (m.factorial : K)) = C (m.factorial : K) := by
          ext d; cases d <;> simp
        rw [hrc, ← smul_eq_C_mul] at h0
        exact h0.symm
      calc
        F₀ * rescale (a * -(s : K)) (exp K)
            = F₀ * ∑ m ∈ Finset.range (s + 1),
                ((ascPochhammer K m).eval (-(s : K)) * (m.factorial : K)⁻¹) •
                  ((rescale a (exp K) - 1) ^ m * rescale (a * -(m : K)) (exp K)) := by
              rw [hbin]
        _ = ∑ m ∈ Finset.range (s + 1),
              ((ascPochhammer K m).eval (-(s : K)) * (m.factorial : K)⁻¹) •
                ((rescale a (exp K) - 1) ^ m * (F₀ * rescale (a * -(m : K)) (exp K))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_smul_comm]
              congr 1
              ring
        _ = ∑ m ∈ Finset.range (s + 1),
              ((ascPochhammer K m).eval (-(s : K))) •
                (rescale a (stirlingSecondPow K m) * (F₀ * rescale (a * -(m : K)) (exp K))) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              rw [← hterm m, smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    rw [expFamilyVal, hps, map_sum, Finset.mul_sum]
    let N := max n s
    have hsum1 :
        (∑ m ∈ Finset.range (s + 1),
          (n.factorial : K) *
            coeff n (((ascPochhammer K m).eval (-(s : K))) •
              (rescale a (stirlingSecondPow K m) * (F₀ * rescale (a * -(m : K)) (exp K))))) =
          ∑ m ∈ Finset.range (N + 1),
            (n.factorial : K) *
              coeff n (((ascPochhammer K m).eval (-(s : K))) •
                (rescale a (stirlingSecondPow K m) * (F₀ * rescale (a * -(m : K)) (exp K)))) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N + 1)) ?_
      intro m _ hms
      rw [Finset.mem_range] at hms
      rw [ascPochhammer_eval_neg_natCast, Nat.choose_eq_zero_of_lt (by omega : s < m),
        Nat.cast_zero, mul_zero, zero_smul, map_zero, mul_zero]
    have hsum2 :
        (∑ m ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.Icc m n,
            a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
              expFamilyVal K F₀ (a * -(m : K)) (n - l)) *
          (ascPochhammer K m).eval (-(s : K))) =
          ∑ m ∈ Finset.range (N + 1),
            (∑ l ∈ Finset.Icc m n,
              a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
                expFamilyVal K F₀ (a * -(m : K)) (n - l)) *
            (ascPochhammer K m).eval (-(s : K)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
      intro m _ hmn
      rw [Finset.mem_range] at hmn
      rw [Finset.Icc_eq_empty_of_lt (by omega : n < m), Finset.sum_empty, zero_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
    have hicc :
        (∑ l ∈ Finset.range (n + 1),
          (n.factorial : K) *
            ((ascPochhammer K m).eval (-(s : K)) *
              (coeff l (rescale a (stirlingSecondPow K m)) *
                coeff (n - l) (F₀ * rescale (a * -(m : K)) (exp K))))) =
          ∑ l ∈ Finset.Icc m n,
            (n.factorial : K) *
              ((ascPochhammer K m).eval (-(s : K)) *
                (coeff l (rescale a (stirlingSecondPow K m)) *
                  coeff (n - l) (F₀ * rescale (a * -(m : K)) (exp K)))) := by
      refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) ?_).symm
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or] at hnot
      rw [coeff_rescale, coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt (by omega),
        Nat.cast_zero, zero_div, map_zero, mul_zero, zero_mul, mul_zero, mul_zero]
    rw [hicc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ n := (Finset.mem_Icc.mp hl).2
    rw [coeff_rescale, coeff_stirlingSecondPow, map_div₀, map_natCast, map_natCast,
      coeff_expFamily, div_eq_mul_inv]
    have hch := choose_factorial_ratio K n l hle
    calc
      (n.factorial : K) *
          ((ascPochhammer K m).eval (-(s : K)) *
            (a ^ l * ((Nat.stirlingSecond l m : K) * (l.factorial : K)⁻¹) *
              (((n - l).factorial : K)⁻¹ * expFamilyVal K F₀ (a * -(m : K)) (n - l))))
          = ((n.factorial : K) * ((l.factorial : K)⁻¹ * ((n - l).factorial : K)⁻¹)) *
              (a ^ l * (Nat.stirlingSecond l m : K) *
                expFamilyVal K F₀ (a * -(m : K)) (n - l) *
                (ascPochhammer K m).eval (-(s : K))) := by ring
      _ = a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            expFamilyVal K F₀ (a * -(m : K)) (n - l) *
            (ascPochhammer K m).eval (-(s : K)) := by rw [hch]; ring
  have heval := congrArg (fun p : K[X] ↦ p.eval x) hpoly_eq
  rw [heval_lhs] at heval
  dsimp only [rhsPoly] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.sum_mul] at heval ⊢
  exact heval

private lemma expFamilyVal_eq_sum_descPochhammer (F₀ : K⟦X⟧) (a x : K) (n : ℕ) :
    expFamilyVal K F₀ (a * x) n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            expFamilyVal K F₀ 0 (n - l) *
            (descPochhammer K m).eval x := by
  let lhsPoly : K[X] := ∑ i ∈ Finset.range (n + 1),
    Polynomial.monomial (n - i) ((n.choose i : K) * a ^ (n - i) * expFamilyVal K F₀ 0 i)
  let rhsPoly : K[X] := ∑ m ∈ Finset.range (n + 1),
    (∑ l ∈ Finset.Icc m n,
      Polynomial.C (a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
        expFamilyVal K F₀ 0 (n - l))) * descPochhammer K m
  have heval_lhs : ∀ y : K, lhsPoly.eval y = expFamilyVal K F₀ (a * y) n := by
    intro y
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    rw [expFamilyVal, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h0 : F₀ = F₀ * rescale (0 : K) (exp K) := by rw [rescale_zero_exp, mul_one]
    have hci : coeff i F₀ = (i.factorial : K)⁻¹ * expFamilyVal K F₀ 0 i := by
      conv_lhs => rw [h0]
      exact coeff_expFamily K F₀ 0 i
    rw [hci, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_pow,
      ← choose_factorial_ratio K n i hle]
    have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni0 : ((n - i).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hi0, hni0]
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine Polynomial.eq_of_infinite_eval_eq lhsPoly rhsPoly ?_
    have hinf : (Set.range fun s : ℕ ↦ (s : K)).Infinite :=
      Set.infinite_range_of_injective Nat.cast_injective
    refine hinf.mono ?_
    rintro _ ⟨s, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [heval_lhs]
    dsimp only [rhsPoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hbin :
        (∑ m ∈ Finset.range (s + 1),
          ((descPochhammer K m).eval (s : K) * (m.factorial : K)⁻¹) •
            (rescale a (exp K) - 1) ^ m) = rescale (a * (s : K)) (exp K) := by
      have hstep : ∀ m ∈ Finset.range (s + 1),
          ((descPochhammer K m).eval (s : K) * (m.factorial : K)⁻¹) •
            (rescale a (exp K) - 1) ^ m =
            (rescale a (exp K) - 1) ^ m * 1 ^ (s - m) * (s.choose m : K⟦X⟧) := by
        intro m _
        have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [descPochhammer_eval_natCast, mul_comm (m.factorial : K), mul_assoc,
          mul_inv_cancel₀ hm0, mul_one, one_pow, mul_one, smul_eq_C_mul, map_natCast C, mul_comm]
      rw [Finset.sum_congr rfl hstep, ← add_pow, sub_add_cancel, rescale_exp_pow]
      exact congrArg (fun c : K ↦ rescale c (exp K)) (by ring)
    have hps :
        F₀ * rescale (a * (s : K)) (exp K) =
          ∑ m ∈ Finset.range (s + 1),
            ((descPochhammer K m).eval (s : K)) •
              (rescale a (stirlingSecondPow K m) * (F₀ * rescale (0 : K) (exp K))) := by
      have hterm : ∀ m : ℕ,
          (m.factorial : K) • rescale a (stirlingSecondPow K m) =
            (rescale a (exp K) - 1) ^ m := by
        intro m
        have h0 := congrArg (rescale a)
          (PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := K) m)
        rw [map_pow, map_sub, map_one, smul_eq_C_mul, map_mul] at h0
        have hrc : rescale a (C (m.factorial : K)) = C (m.factorial : K) := by
          ext d; cases d <;> simp
        rw [hrc, ← smul_eq_C_mul] at h0
        exact h0.symm
      calc
        F₀ * rescale (a * (s : K)) (exp K)
            = F₀ * ∑ m ∈ Finset.range (s + 1),
                ((descPochhammer K m).eval (s : K) * (m.factorial : K)⁻¹) •
                  (rescale a (exp K) - 1) ^ m := by rw [hbin]
        _ = ∑ m ∈ Finset.range (s + 1),
              ((descPochhammer K m).eval (s : K) * (m.factorial : K)⁻¹) •
                ((rescale a (exp K) - 1) ^ m * (F₀ * rescale (0 : K) (exp K))) := by
              rw [rescale_zero_exp, mul_one, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [mul_smul_comm]
              congr 1
              ring
        _ = ∑ m ∈ Finset.range (s + 1),
              ((descPochhammer K m).eval (s : K)) •
                (rescale a (stirlingSecondPow K m) * (F₀ * rescale (0 : K) (exp K))) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              rw [← hterm m, smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
    rw [expFamilyVal, hps, map_sum, Finset.mul_sum]
    let N := max n s
    have hsum1 :
        (∑ m ∈ Finset.range (s + 1),
          (n.factorial : K) *
            coeff n (((descPochhammer K m).eval (s : K)) •
              (rescale a (stirlingSecondPow K m) * (F₀ * rescale (0 : K) (exp K))))) =
          ∑ m ∈ Finset.range (N + 1),
            (n.factorial : K) *
              coeff n (((descPochhammer K m).eval (s : K)) •
                (rescale a (stirlingSecondPow K m) * (F₀ * rescale (0 : K) (exp K)))) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N + 1)) ?_
      intro m _ hms
      rw [Finset.mem_range] at hms
      rw [descPochhammer_eval_natCast, Nat.choose_eq_zero_of_lt (by omega : s < m),
        Nat.cast_zero, mul_zero, zero_smul, map_zero, mul_zero]
    have hsum2 :
        (∑ m ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.Icc m n,
            a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
              expFamilyVal K F₀ 0 (n - l)) *
          (descPochhammer K m).eval (s : K)) =
          ∑ m ∈ Finset.range (N + 1),
            (∑ l ∈ Finset.Icc m n,
              a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
                expFamilyVal K F₀ 0 (n - l)) *
            (descPochhammer K m).eval (s : K) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
      intro m _ hmn
      rw [Finset.mem_range] at hmn
      rw [Finset.Icc_eq_empty_of_lt (by omega : n < m), Finset.sum_empty, zero_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
    have hicc :
        (∑ l ∈ Finset.range (n + 1),
          (n.factorial : K) *
            ((descPochhammer K m).eval (s : K) *
              (coeff l (rescale a (stirlingSecondPow K m)) *
                coeff (n - l) (F₀ * rescale (0 : K) (exp K))))) =
          ∑ l ∈ Finset.Icc m n,
            (n.factorial : K) *
              ((descPochhammer K m).eval (s : K) *
                (coeff l (rescale a (stirlingSecondPow K m)) *
                  coeff (n - l) (F₀ * rescale (0 : K) (exp K)))) := by
      refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)) ?_).symm
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or] at hnot
      rw [coeff_rescale, coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt (by omega),
        Nat.cast_zero, zero_div, map_zero, mul_zero, zero_mul, mul_zero, mul_zero]
    rw [hicc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ n := (Finset.mem_Icc.mp hl).2
    rw [coeff_rescale, coeff_stirlingSecondPow, map_div₀, map_natCast, map_natCast,
      coeff_expFamily, div_eq_mul_inv]
    have hch := choose_factorial_ratio K n l hle
    calc
      (n.factorial : K) *
          ((descPochhammer K m).eval (s : K) *
            (a ^ l * ((Nat.stirlingSecond l m : K) * (l.factorial : K)⁻¹) *
              (((n - l).factorial : K)⁻¹ * expFamilyVal K F₀ 0 (n - l))))
          = ((n.factorial : K) * ((l.factorial : K)⁻¹ * ((n - l).factorial : K)⁻¹)) *
              (a ^ l * (Nat.stirlingSecond l m : K) * expFamilyVal K F₀ 0 (n - l) *
                (descPochhammer K m).eval (s : K)) := by ring
      _ = a ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            expFamilyVal K F₀ 0 (n - l) * (descPochhammer K m).eval (s : K) := by rw [hch]; ring
  have heval := congrArg (fun p : K[X] ↦ p.eval x) hpoly_eq
  rw [heval_lhs] at heval
  dsimp only [rhsPoly] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.sum_mul] at heval ⊢
  exact heval

private noncomputable def shiftedStirlingSeriesBernoulli (s : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun l ↦
    ((Nat.stirlingSecond (l + s) s : K) / ((l + s).choose l : K)) / (l.factorial : K)

private lemma X_pow_mul_shiftedStirlingSeriesBernoulli (s : ℕ) :
    X ^ s * shiftedStirlingSeriesBernoulli K s = (exp K - 1) ^ s := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  ext m
  rw [coeff_X_pow_mul', coeff_smul, smul_eq_mul, coeff_stirlingSecondPow, map_div₀,
    map_natCast, map_natCast]
  split_ifs with hsm
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hsm
    rw [Nat.add_sub_cancel_left, shiftedStirlingSeriesBernoulli, coeff_mk, Nat.add_comm s l]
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
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < s), Nat.cast_zero, zero_div, mul_zero]

private lemma expFamilyVal_eq_sum_higherOrderBernoulli (F₀ : K⟦X⟧) (c : K) (s n : ℕ) :
    expFamilyVal K F₀ c n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              expFamilyVal K F₀ 0 (n - m - l) *
              Polynomial.aeval c (Polynomial.higherOrderBernoulli s m) := by
  have hber :
      (exp K - 1) ^ s * PowerSeries.higherOrderBernoulliPoly (R := K) s c =
        X ^ s * rescale c (exp K) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, ← mul_assoc, ← mul_pow,
      mul_comm (exp K - 1), bernoulliPowerSeries_mul_exp_sub_one]
  have hps :
      X ^ s * (F₀ * rescale c (exp K)) =
        X ^ s * (shiftedStirlingSeriesBernoulli K s *
          (PowerSeries.higherOrderBernoulliPoly (R := K) s c * F₀)) := by
    calc
      X ^ s * (F₀ * rescale c (exp K)) = F₀ * (X ^ s * rescale c (exp K)) := by ring
      _ = F₀ * ((exp K - 1) ^ s * PowerSeries.higherOrderBernoulliPoly (R := K) s c) := by
            rw [← hber]
      _ = X ^ s * (shiftedStirlingSeriesBernoulli K s *
            (PowerSeries.higherOrderBernoulliPoly (R := K) s c * F₀)) := by
            rw [← X_pow_mul_shiftedStirlingSeriesBernoulli]; ring
  have hps' :
      F₀ * rescale c (exp K) =
        shiftedStirlingSeriesBernoulli K s *
          (PowerSeries.higherOrderBernoulliPoly (R := K) s c * F₀) := by
    ext m
    have hm := congrArg (coeff (m + s)) hps
    simpa only [coeff_X_pow_mul, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel] using hm
  rw [expFamilyVal, hps', coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  simp_rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hsigma :
      (∑ p ∈ (Finset.range (n + 1)).sigma (fun l ↦ Finset.range (n - l + 1)),
        (n.factorial : K) *
          (coeff p.1 (shiftedStirlingSeriesBernoulli K s) *
            (coeff p.2 (PowerSeries.higherOrderBernoulliPoly (R := K) s c) *
              coeff (n - p.1 - p.2) F₀))) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (n - m + 1)),
        (n.choose p.1 : K) *
          ((((n - p.1).choose p.2 : K) / ((p.2 + s).choose p.2 : K)) *
            (Nat.stirlingSecond (p.2 + s) s : K) *
            expFamilyVal K F₀ 0 (n - p.1 - p.2) *
            Polynomial.aeval c (Polynomial.higherOrderBernoulli s p.1)) := by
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
      have h0 : F₀ = F₀ * rescale (0 : K) (exp K) := by rw [rescale_zero_exp, mul_one]
      have hcf : coeff (n - m - l) F₀ =
          ((n - m - l).factorial : K)⁻¹ * expFamilyVal K F₀ 0 (n - m - l) := by
        conv_lhs => rw [h0]
        exact coeff_expFamily K F₀ 0 (n - m - l)
      rw [shiftedStirlingSeriesBernoulli, coeff_mk, PowerSeries.coeff_higherOrderBernoulliPoly,
        Algebra.smul_def, show n - l - m = n - m - l by omega, hcf]
      have hch1 := choose_factorial_ratio K n m (by omega)
      have hch2 := choose_factorial_ratio K (n - m) l (by omega)
      have hfact : (n.factorial : K) *
          ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹)) =
          (n.choose m : K) * ((n - m).choose l : K) := by
        have hnm0 : ((n - m).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc
          (n.factorial : K) *
              ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹))
              = ((n.factorial : K) * ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹)) *
                  (((n - m).factorial : K) *
                    ((l.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹)) := by
                field_simp [hnm0]
          _ = (n.choose m : K) * ((n - m).choose l : K) := by rw [hch1, hch2]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        map_inv₀ (algebraMap ℚ K), map_natCast]
      calc
        (n.factorial : K) *
            (((Nat.stirlingSecond (l + s) s : K) * ((l + s).choose l : K)⁻¹ *
                (l.factorial : K)⁻¹) *
              ((m.factorial : K)⁻¹ *
                  Polynomial.aeval c (Polynomial.higherOrderBernoulli s m) *
                (((n - m - l).factorial : K)⁻¹ * expFamilyVal K F₀ 0 (n - m - l))))
            = ((n.factorial : K) *
                ((l.factorial : K)⁻¹ * ((m.factorial : K)⁻¹ * ((n - m - l).factorial : K)⁻¹))) *
                (((l + s).choose l : K)⁻¹ * (Nat.stirlingSecond (l + s) s : K) *
                  expFamilyVal K F₀ 0 (n - m - l) *
                  Polynomial.aeval c (Polynomial.higherOrderBernoulli s m)) := by ring
        _ = (n.choose m : K) *
              (((n - m).choose l : K) * ((l + s).choose l : K)⁻¹ *
                (Nat.stirlingSecond (l + s) s : K) *
                expFamilyVal K F₀ 0 (n - m - l) *
                Polynomial.aeval c (Polynomial.higherOrderBernoulli s m)) := by
              rw [hfact]
              ring
  simp only [Finset.sum_sigma] at hsigma
  exact hsigma

private lemma expFamilyVal_eq_sum_frobeniusEuler (F₀ : K⟦X⟧) (c : K)
    {lam : K} (hlam : lam ≠ 1) (s n : ℕ) :
    expFamilyVal K F₀ c n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : K) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : K) * (-lam) ^ (s - j) *
                expFamilyVal K F₀ (j : K) (n - m) *
                frobeniusEulerVal K s lam c m := by
  have h1lam : (1 - lam) ^ s ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr (Ne.symm hlam))
  have hbin : (exp K - C lam) ^ s =
      ∑ j ∈ Finset.range (s + 1),
        C ((s.choose j : K) * (-lam) ^ (s - j)) * rescale (j : K) (exp K) := by
    have hsub : exp K - C lam = exp K + C (-lam) := by rw [map_neg, sub_eq_add_neg]
    have hexp1 : exp K = rescale (1 : K) (exp K) := by simp
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hexp1]
    rw [rescale_exp_pow, mul_one, map_mul, map_pow, map_natCast]
    ring
  have hps :
      C ((1 - lam) ^ s) * (F₀ * rescale c (exp K)) =
        ∑ j ∈ Finset.range (s + 1),
          C ((s.choose j : K) * (-lam) ^ (s - j)) *
            (frobeniusEulerSeries K s lam c * (F₀ * rescale (j : K) (exp K))) := by
    calc
      C ((1 - lam) ^ s) * (F₀ * rescale c (exp K))
          = F₀ * (C ((1 - lam) ^ s) * rescale c (exp K)) := by ring
      _ = F₀ * ((exp K - C lam) ^ s * frobeniusEulerSeries K s lam c) := by
            rw [mul_frobeniusEulerSeries K hlam]
      _ = (∑ j ∈ Finset.range (s + 1),
            C ((s.choose j : K) * (-lam) ^ (s - j)) * rescale (j : K) (exp K)) *
            (frobeniusEulerSeries K s lam c * F₀) := by rw [hbin]; ring
      _ = ∑ j ∈ Finset.range (s + 1),
            C ((s.choose j : K) * (-lam) ^ (s - j)) *
              (frobeniusEulerSeries K s lam c * (F₀ * rescale (j : K) (exp K))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  have hc := congrArg (fun F : K⟦X⟧ ↦ (n.factorial : K) * coeff n F) hps
  rw [coeff_C_mul, ← mul_assoc, mul_comm (n.factorial : K), mul_assoc,
    ← expFamilyVal, map_sum, Finset.mul_sum] at hc
  apply mul_left_cancel₀ h1lam
  rw [← mul_assoc, mul_inv_cancel₀ h1lam, one_mul, hc]
  simp_rw [coeff_C_mul, coeff_mul (φ := frobeniusEulerSeries K s lam c),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch := choose_factorial_ratio K n m hle
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_frobeniusEulerSeries, coeff_expFamily]
  calc
    (n.factorial : K) *
        (((s.choose j : K) * (-lam) ^ (s - j)) *
          (((m.factorial : K)⁻¹ * frobeniusEulerVal K s lam c m) *
            (((n - m).factorial : K)⁻¹ * expFamilyVal K F₀ (j : K) (n - m))))
        = ((n.factorial : K) * ((m.factorial : K)⁻¹ * ((n - m).factorial : K)⁻¹)) *
            ((s.choose j : K) * (-lam) ^ (s - j) *
              expFamilyVal K F₀ (j : K) (n - m) * frobeniusEulerVal K s lam c m) := by ring
    _ = (n.choose m : K) *
          ((s.choose j : K) * (-lam) ^ (s - j) *
            expFamilyVal K F₀ (j : K) (n - m) * frobeniusEulerVal K s lam c m) := by rw [hch]

/-- **Theorem 4.2, Eq. 1** (`\label{addd}`, line 486): rising-factorial Stirling expansion
$B_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \sum_{l=m}^n (r\gamma)^l
\begin{Bmatrix} l \\ m \end{Bmatrix} \binom{n}{l} B_{n-l}^{(k)}(-m\gamma; \alpha, \beta, 1)
(x)^{(m)}$. -/
theorem multiPolyBernoulliVal_eq_sum_ascPochhammer (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyBernoulliVal K k α β 1 (-(m : K) * γ) (n - l) *
            (ascPochhammer K m).eval x := by
  simp_rw [multiPolyBernoulliVal_eq_expFamilyVal]
  have h := expFamilyVal_eq_sum_ascPochhammer K
    (multiPolyBernoulliSeries K k α β 1 0) (k.length * γ) x n
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  have harg : (k.length : K) * γ * -(m : K) = (k.length : K) * 1 * (-(m : K) * γ) := by ring
  rw [harg]

/-- Real specialization of **Theorem 4.2, Eq. 1** (`\label{addd}`, line 486). -/
theorem multiPolyBernoulliReal_eq_sum_ascPochhammer (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          ((k.length : ℝ) * Real.log c) ^ l * (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyBernoulliTwoParamReal k (-(m : ℝ) * Real.log c) a b (n - l) *
            (ascPochhammer ℝ m).eval x := by
  simp only [multiPolyBernoulliReal_def, multiPolyBernoulliTwoParamReal_eq_val]
  exact multiPolyBernoulliVal_eq_sum_ascPochhammer ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-- **Theorem 4.2, Eq. 2** (`\label{addd}`, line 487, repaired with falling factorial $(x)_m$):
$B_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \sum_{l=m}^n (r\gamma)^l
\begin{Bmatrix} l \\ m \end{Bmatrix} \binom{n}{l} B_{n-l}^{(k)}(0; \alpha, \beta, 1) (x)_m$. -/
theorem multiPolyBernoulliVal_eq_sum_descPochhammer (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          (k.length * γ) ^ l * (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            multiPolyBernoulliVal K k α β 1 0 (n - l) *
            (descPochhammer K m).eval x := by
  simp_rw [multiPolyBernoulliVal_eq_expFamilyVal, mul_zero]
  exact expFamilyVal_eq_sum_descPochhammer K
    (multiPolyBernoulliSeries K k α β 1 0) (k.length * γ) x n

/-- Real specialization of **Theorem 4.2, Eq. 2** (`\label{addd}`, line 487 repaired). -/
theorem multiPolyBernoulliReal_eq_sum_descPochhammer (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc m n,
          ((k.length : ℝ) * Real.log c) ^ l * (Nat.stirlingSecond l m : ℝ) * (n.choose l : ℝ) *
            multiPolyBernoulliTwoParamReal k 0 a b (n - l) *
            (descPochhammer ℝ m).eval x := by
  simp only [multiPolyBernoulliReal_def, multiPolyBernoulliTwoParamReal_eq_val]
  exact multiPolyBernoulliVal_eq_sum_descPochhammer ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-- **Theorem 4.2, Eq. 3** (`\label{addd}`, line 488): higher-order Bernoulli expansion
$B_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m=0}^n \binom{n}{m} \sum_{l=0}^{n-m}
\frac{\binom{n-m}{l}}{\binom{l+s}{l}} \begin{Bmatrix} l+s \\ s \end{Bmatrix}
B_{n-m-l}^{(k)}(0; \alpha, \beta, 1) B_m^{(s)}(r\gamma x)$. -/
theorem multiPolyBernoulliVal_eq_sum_higherOrderBernoulli (k : List ℤ) (α β γ x : K) (s n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              multiPolyBernoulliVal K k α β 1 0 (n - m - l) *
              Polynomial.aeval (k.length * γ * x) (Polynomial.higherOrderBernoulli s m) := by
  simp_rw [multiPolyBernoulliVal_eq_expFamilyVal, mul_zero]
  exact expFamilyVal_eq_sum_higherOrderBernoulli K
    (multiPolyBernoulliSeries K k α β 1 0) (k.length * γ * x) s n

/-- Real specialization of **Theorem 4.2, Eq. 3** (`\label{addd}`, line 488). -/
theorem multiPolyBernoulliReal_eq_sum_higherOrderBernoulli (k : List ℤ) (x a b c : ℝ) (s n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          ∑ l ∈ Finset.range (n - m + 1),
            (((n - m).choose l : ℝ) / ((l + s).choose l : ℝ)) *
              (Nat.stirlingSecond (l + s) s : ℝ) *
              multiPolyBernoulliTwoParamReal k 0 a b (n - m - l) *
              Polynomial.aeval ((k.length : ℝ) * Real.log c * x)
                (Polynomial.higherOrderBernoulli s m) := by
  simp only [multiPolyBernoulliReal_def, multiPolyBernoulliTwoParamReal_eq_val]
  exact multiPolyBernoulliVal_eq_sum_higherOrderBernoulli ℝ k (Real.log a) (Real.log b)
    (Real.log c) x s n

/-- **Theorem 4.2, Eq. 4** (`\label{addd}`, line 489, repaired with $j/r$ for $r \ge 1$ and
$\lambda \ne 1$):
$B_n^{(k)}(x; \alpha, \beta, \gamma) = \frac{1}{(1 - \lambda)^s} \sum_{m=0}^n \binom{n}{m}
\sum_{j=0}^s \binom{s}{j} (-\lambda)^{s-j} B_{n-m}^{(k)}(j / r; \alpha, \beta, 1)
H_m^{(s)}(r\gamma x; \lambda)$. -/
theorem multiPolyBernoulliVal_eq_sum_frobeniusEuler (k : List ℤ) (hk : k ≠ []) (α β γ x : K)
    {lam : K} (hlam : lam ≠ 1) (s n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : K) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : K) * (-lam) ^ (s - j) *
                multiPolyBernoulliVal K k α β 1 ((j : K) / (k.length : K)) (n - m) *
                frobeniusEulerVal K s lam (k.length * γ * x) m := by
  have hr0 : (k.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hk).ne'
  simp_rw [multiPolyBernoulliVal_eq_expFamilyVal]
  have h := expFamilyVal_eq_sum_frobeniusEuler K
    (multiPolyBernoulliSeries K k α β 1 0) (k.length * γ * x) hlam s n
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (k.length : K) * 1 * ((j : K) / (k.length : K)) = (j : K) := by
    field_simp [hr0]
  rw [harg]

/-- Real specialization of **Theorem 4.2, Eq. 4** (`\label{addd}`, line 489 repaired). -/
theorem multiPolyBernoulliReal_eq_sum_frobeniusEuler (k : List ℤ) (hk : k ≠ []) (x a b c : ℝ)
    {lam : ℝ} (hlam : lam ≠ 1) (s n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ((1 - lam) ^ s)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) *
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : ℝ) * (-lam) ^ (s - j) *
                multiPolyBernoulliTwoParamReal k ((j : ℝ) / (k.length : ℝ)) a b (n - m) *
                frobeniusEulerVal ℝ s lam ((k.length : ℝ) * Real.log c * x) m := by
  simp only [multiPolyBernoulliReal_def, multiPolyBernoulliTwoParamReal_eq_val]
  exact multiPolyBernoulliVal_eq_sum_frobeniusEuler ℝ k hk (Real.log a) (Real.log b) (Real.log c)
    x hlam s n

end SectionFourField

end Papers.arxiv_1512_05293
