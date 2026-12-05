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

public import Papers.arxiv_1512_05293.MultiPolyBernoulli

/-!
# Section 4 (Part II): Explicit Formula, Rescaled Translation, and Appell Identities

This module formalizes Theorems 4.3, 4.5, 4.6, 4.9 and Corollaries 4.7, 4.8 of `arXiv:1512.05293`
(lines 515–623):
* **Theorem 4.3** (`\label{thm40}` repaired): explicit finite-sum expansion in terms of
  `multiPolylogTupleCoeff` (`multiPolyBernoulliVal_eq_sum_explicit` and
  `multiPolyBernoulliReal_eq_sum_explicit`);
* **Theorem 4.5** (`\label{thm42}`, `\eqref{eqnnew2}`): rescaled translation identity reducing
  arbitrary $(\alpha, \beta, \gamma)$ to $(1, 0, 1)$ (`multiPolyBernoulliVal_eq_rescale_shift`
  and `multiPolyBernoulliReal_eq_rescale_shift`);
* **Theorem 4.6** (`\label{thm43}`, `\eqref{eqnnew3}` repaired) and **Corollary 4.7**
  (`\label{cor1}`, `\eqref{eqnnew4}`): Appell derivative identities
  (`derivative_multiPolyBernoulliPoly_succ`, `derivative_multiPolyBernoulliPoly_real_succ`,
  `derivative_multiPolyBernoulliPoly_twoParam_succ`, `derivative_polyBernoulliPoly_twoParam_succ`);
* **Corollary 4.8** (`\label{cor2}`, `\eqref{eqnnew5}`) and **Theorem 4.9**
  (`\label{multithm2}`): Appell addition formulas (`multiPolyBernoulliVal_add`,
  `multiPolyBernoulliReal_add`, `multiPolyBernoulliTwoParamReal_add`,
  `polyBernoulliTwoParamReal_add`).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section SectionFourIdentities

variable (K : Type*) [Field K] [CharZero K]

/-! ### Theorem 4.3 (`\label{thm40}` repaired): Explicit Formula -/

omit [CharZero K] in
private lemma coeff_subst_eq_sum_range {b : K⟦X⟧} (hb0 : constantCoeff b = 0)
    (f : K⟦X⟧) (e : ℕ) :
    coeff e (f.subst b) = ∑ d ∈ Finset.range (e + 1), coeff d f • coeff e (b ^ d) := by
  have hb0' : MvPowerSeries.constantCoeff b = 0 := by rwa [← constantCoeff_eq]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero hb0'
  rw [coeff_subst' hb]
  let b' : K⟦X⟧ := PowerSeries.mk fun m ↦ coeff (m + 1) b
  have hxb : b = X * b' := by
    ext m
    cases m with
    | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, hb0]
    | succ m => rw [coeff_succ_X_mul, coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt : ¬ d ≤ e := by omega
  have hpow0 : coeff e (b ^ d) = 0 := by
    rw [hxb, mul_pow, coeff_X_pow_mul', ite_eq_right hlt]
  rw [hpow0, smul_zero] at hd
  exact hd rfl

omit [CharZero K] in
private lemma coeff_eq_zero_of_unit_mul_coeff_eq_zero {G F : K⟦X⟧} (hG : constantCoeff G ≠ 0)
    {n : ℕ} (h : ∀ d ≤ n, coeff d (G * F) = 0) : ∀ d ≤ n, coeff d F = 0 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have h0 := h d hd
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h0
    dsimp only at h0
    rw [Nat.sub_zero, coeff_zero_eq_constantCoeff] at h0
    have hprev : ∑ x ∈ Finset.range d, coeff (x + 1) G * coeff (d - (x + 1)) F = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxd : x < d := Finset.mem_range.mp hx
      rw [ih (d - (x + 1)) (by omega) (by omega), mul_zero]
    rw [hprev, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hG

/-- **Theorem 4.3** (`\label{thm40}` repaired with $r\gamma x$ and $(j + r)\beta$, truncated to
$r \le m_r \le n + r$): for $\alpha + \beta \ne 0$ and $n \ge 0$,
$B_n^{(k)}(x; \alpha, \beta, \gamma) = \sum_{m_r = r}^{n + r} [X^{m_r}]\,\mathrm{Li}_k(X)
\sum_{j=0}^{m_r - r} (-1)^j \binom{m_r - r}{j} (r\gamma x - j\alpha - (j + r)\beta)^n$. -/
theorem multiPolyBernoulliVal_eq_sum_explicit (k : List ℤ) {α β : K} (hab : α + β ≠ 0)
    (γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      ∑ m_r ∈ Finset.Icc k.length (n + k.length),
        (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) *
          ∑ j ∈ Finset.range (m_r - k.length + 1),
            (-1 : K) ^ j * ((m_r - k.length).choose j : K) *
              (k.length * γ * x - (j : K) * α - ((j : K) + k.length) * β) ^ n := by
  set r : ℕ := k.length
  set U : K⟦X⟧ := 1 - rescale (-(α + β)) (exp K)
  have hU0 : constantCoeff U = 0 := by
    simp only [U, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  let S : K⟦X⟧ :=
    ∑ m_r ∈ Finset.Icc r (n + r),
      C (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) *
        (U ^ (m_r - r) * rescale ((r : K) * γ * x - (r : K) * β) (exp K))
  have hS_val :
      (n.factorial : K) * coeff n S =
        ∑ m_r ∈ Finset.Icc r (n + r),
          (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) *
            ∑ j ∈ Finset.range (m_r - r + 1),
              (-1 : K) ^ j * ((m_r - r).choose j : K) *
                ((r : K) * γ * x - (j : K) * α - ((j : K) + (r : K)) * β) ^ n := by
    dsimp [S]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m_r _ ↦ ?_
    rw [coeff_C_mul, ← mul_assoc, mul_comm (n.factorial : K), mul_assoc]
    congr 1
    have hbin : U ^ (m_r - r) =
        ∑ j ∈ Finset.range (m_r - r + 1),
          C ((-1 : K) ^ j * ((m_r - r).choose j : K)) *
            rescale ((j : K) * -(α + β)) (exp K) := by
      have hUeq : U = (-rescale (-(α + β)) (exp K)) + 1 := by dsimp [U]; ring
      rw [hUeq, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← rescale_exp_pow, map_mul,
        map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hbin, Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_sum : (j : K) * -(α + β) + ((r : K) * γ * x - (r : K) * β) =
        (r : K) * γ * x - (j : K) * α - ((j : K) + (r : K)) * β := by ring
    rw [mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add, hexp_sum, coeff_C_mul, coeff_rescale,
      coeff_exp, map_div₀, map_one, map_natCast]
    have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn0]
  have hS_mul :
      (rescale β (exp K) - rescale (-α) (exp K)) ^ r * S =
        (∑ m_r ∈ Finset.Icc r (n + r),
          C (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) * U ^ m_r) *
          rescale ((r : K) * γ * x) (exp K) := by
    have hbase : rescale β (exp K) - rescale (-α) (exp K) = rescale β (exp K) * U := by
      have hba : β + -(α + β) = -α := by ring
      dsimp [U]
      rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, hba]
    rw [hbase, mul_pow, rescale_exp_pow]
    dsimp [S]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m_r hm_r ↦ ?_
    have hrm : r ≤ m_r := (Finset.mem_Icc.mp hm_r).1
    have hexp_r : (r : K) * β + ((r : K) * γ * x - (r : K) * β) = (r : K) * γ * x := by ring
    calc
      rescale ((r : K) * β) (exp K) * U ^ r *
          (C (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) *
            (U ^ (m_r - r) * rescale ((r : K) * γ * x - (r : K) * β) (exp K)))
          = C (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) *
              (U ^ r * U ^ (m_r - r)) *
              (rescale ((r : K) * β) (exp K) *
                rescale ((r : K) * γ * x - (r : K) * β) (exp K)) := by ring
      _ = C (algebraMap ℚ K (multiPolylogTupleCoeff k m_r)) * U ^ m_r *
            rescale ((r : K) * γ * x) (exp K) := by
          rw [← pow_add, Nat.add_sub_of_le hrm, PowerSeries.exp_mul_exp_eq_exp_add, hexp_r]
  have hdiff_mul : ∀ m ≤ n + r,
      coeff m ((rescale β (exp K) - rescale (-α) (exp K)) ^ r *
        (multiPolyBernoulliSeries K k α β γ x - S)) = 0 := by
    intro m hm
    rw [mul_sub, map_sub, mul_multiPolyBernoulliSeries K k hab γ x, hS_mul, sub_eq_zero]
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ n + r := le_trans (Finset.mem_antidiagonal.mp hp ▸ Nat.le_add_right _ _) hm
    congr 1
    rw [coeff_subst_eq_sum_range K hU0, map_sum]
    simp_rw [coeff_C_mul, smul_eq_mul]
    have hsub1 : Finset.Icc r (n + r) ⊆ Finset.range (n + r + 1) := fun d hd ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)
    have hsum1 :
        (∑ d ∈ Finset.range (p.1 + 1),
          coeff d (multiPolylogTupleSeries K k) * coeff p.1 (U ^ d)) =
        ∑ d ∈ Finset.range (n + r + 1),
          coeff d (multiPolylogTupleSeries K k) * coeff p.1 (U ^ d) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ n + r + 1)) ?_
      intro d _ hdp
      rw [Finset.mem_range] at hdp
      have hUeq : U ^ d = (-1 : K⟦X⟧) ^ d * (X ^ d * divExpOne K (-(α + β)) ^ d) :=
        subst_one_sub_rescale_exp_pow K d (α + β)
      rw [hUeq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hzero : ∀ i ∈ Finset.range (p.1 + 1),
          coeff i ((-1 : K⟦X⟧) ^ d) *
            coeff (p.1 - i) (X ^ d * divExpOne K (-(α + β)) ^ d) = 0 := by
        intro i _
        have hlti : ¬ d ≤ p.1 - i := by omega
        rw [coeff_X_pow_mul', ite_eq_right hlti, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    have hsub_eq :
        (∑ d ∈ Finset.Icc r (n + r),
          coeff d (multiPolylogTupleSeries K k) * coeff p.1 (U ^ d)) =
        ∑ d ∈ Finset.range (n + r + 1),
          coeff d (multiPolylogTupleSeries K k) * coeff p.1 (U ^ d) := by
      refine Finset.sum_subset hsub1 ?_
      intro d hd hnot
      rw [Finset.mem_range] at hd
      rw [Finset.mem_Icc, not_and_or] at hnot
      rw [coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_eq_zero_of_lt (by omega : d < r),
        map_zero, zero_mul]
    rw [hsum1, ← hsub_eq]
    simp only [coeff_multiPolylogTupleSeries]
  let G : K⟦X⟧ := rescale (-(r * α)) (exp K) * divExpOne K (α + β) ^ r
  have hG0 : constantCoeff G ≠ 0 := by
    dsimp [G]
    rw [map_mul, constantCoeff_rescale_exp, one_mul]
    exact constantCoeff_divExpOne_pow_ne_zero K r hab
  have hGF : ∀ d ≤ n, coeff d (G * (multiPolyBernoulliSeries K k α β γ x - S)) = 0 := by
    intro d hd
    have h1 := hdiff_mul (d + r) (by omega)
    rw [bernoulliDenom_eq] at h1
    have hassoc : rescale (-(r * α)) (exp K) * (X ^ r * divExpOne K (α + β) ^ r) *
        (multiPolyBernoulliSeries K k α β γ x - S) =
        X ^ r * (G * (multiPolyBernoulliSeries K k α β γ x - S)) := by
      dsimp [G]
      ring
    rw [hassoc, coeff_X_pow_mul] at h1
    exact h1
  have hcoeff_eq : coeff n (multiPolyBernoulliSeries K k α β γ x) = coeff n S := by
    have h0 := coeff_eq_zero_of_unit_mul_coeff_eq_zero K hG0 hGF n le_rfl
    rwa [map_sub, sub_eq_zero] at h0
  rw [multiPolyBernoulliVal_def, hcoeff_eq, hS_val]

/-- Real specialization of **Theorem 4.3** (`\label{thm40}` repaired): for $a, b > 0$ with
$ab \ne 1$,
$B_n^{(k)}(x; a, b, c) = \sum_{m_r = r}^{n + r} [X^{m_r}]\,\mathrm{Li}_k(X)
\sum_{j=0}^{m_r - r} (-1)^j \binom{m_r - r}{j} (rx \log c - j \log a - (j + r) \log b)^n$. -/
theorem multiPolyBernoulliReal_eq_sum_explicit (k : List ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≠ 1) (x c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      ∑ m_r ∈ Finset.Icc k.length (n + k.length),
        (multiPolylogTupleCoeff k m_r : ℝ) *
          ∑ j ∈ Finset.range (m_r - k.length + 1),
            (-1 : ℝ) ^ j * ((m_r - k.length).choose j : ℝ) *
              ((k.length : ℝ) * Real.log c * x - (j : ℝ) * Real.log a -
                ((j : ℝ) + (k.length : ℝ)) * Real.log b) ^ n := by
  have hlog_ne : Real.log a + Real.log b ≠ 0 := by
    rw [← Real.log_mul ha.ne' hb.ne']
    have hab_pos : 0 < a * b := mul_pos ha hb
    exact Real.log_ne_zero.mpr ⟨hab_pos.ne', hab, by linarith⟩
  rw [multiPolyBernoulliReal_def, multiPolyBernoulliVal_eq_sum_explicit ℝ k hlog_ne]
  rfl

/-! ### Theorem 4.5 (`\label{thm42}`, `\eqref{eqnnew2}`): Rescaled Translation Identity -/

/-- **Theorem 4.5** (`\label{thm42}`, `\eqref{eqnnew2}`): for $\alpha + \beta \ne 0$,
$B_n^{(k)}(x; \alpha, \beta, \gamma) =
(\alpha + \beta)^n B_n^{(k)}\!\left(\frac{x\gamma - \beta}{\alpha + \beta}; 1, 0, 1\right)$. -/
theorem multiPolyBernoulliVal_eq_rescale_shift (k : List ℤ) {α β : K} (hab : α + β ≠ 0)
    (γ x : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ x n =
      (α + β) ^ n *
        multiPolyBernoulliVal K k 1 0 1 ((x * γ - β) / (α + β)) n := by
  have hseries :
      multiPolyBernoulliSeries K k α β γ x =
        rescale (α + β)
          (multiPolyBernoulliSeries K k 1 0 1 ((x * γ - β) / (α + β))) := by
    have h1 := mul_multiPolyBernoulliSeries K k hab γ x
    have h2 := congrArg (rescale (α + β))
      (mul_multiPolyBernoulliSeries K k (by norm_num : (1 : K) + 0 ≠ 0) 1 ((x * γ - β) / (α + β)))
    have h0sub : constantCoeff (1 - rescale (-(1 + 0 : K)) (exp K)) = 0 := by
      simp only [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
    rw [map_mul, map_mul, map_pow, map_sub, rescale_rescale, rescale_rescale,
      rescale_subst_of_constantCoeff_zero h0sub, map_sub, map_one, rescale_rescale,
      rescale_rescale] at h2
    have harg : (k.length : K) * 1 * ((x * γ - β) / (α + β)) * (α + β) =
        (k.length : K) * γ * x - (k.length : K) * β := by
      field_simp [hab]
    have hres0 : rescale (0 : K) (exp K) = 1 := rescale_zero_exp (R := K)
    have hneg1 : -(1 + (0 : K)) * (α + β) = -(α + β) := by ring
    have hneg2 : -1 * (α + β) = -(α + β) := by ring
    have hzero : (0 : K) * (α + β) = 0 := by ring
    rw [hneg1, hneg2, hzero, hres0, harg] at h2
    have hdenom :
        (rescale β (exp K) - rescale (-α) (exp K)) ^ k.length =
          rescale (k.length * β) (exp K) *
            (1 - rescale (-(α + β)) (exp K)) ^ k.length := by
      have hbase : rescale β (exp K) - rescale (-α) (exp K) =
          rescale β (exp K) * (1 - rescale (-(α + β)) (exp K)) := by
        have hba : β + -(α + β) = -α := by ring
        rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, hba]
      rw [hbase, mul_pow, rescale_exp_pow]
    have h2' :
        (rescale β (exp K) - rescale (-α) (exp K)) ^ k.length *
          rescale (α + β) (multiPolyBernoulliSeries K k 1 0 1 ((x * γ - β) / (α + β))) =
        ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
          rescale (k.length * γ * x) (exp K) := by
      rw [hdenom]
      have hmul := congrArg (fun P : K⟦X⟧ ↦ rescale (k.length * β) (exp K) * P) h2
      have hexp_sum : (k.length : K) * γ * x - (k.length : K) * β + (k.length : K) * β =
          (k.length : K) * γ * x := by ring
      calc
        rescale (k.length * β) (exp K) * (1 - rescale (-(α + β)) (exp K)) ^ k.length *
            rescale (α + β) (multiPolyBernoulliSeries K k 1 0 1 ((x * γ - β) / (α + β)))
            = rescale (k.length * β) (exp K) *
                ((1 - rescale (-(α + β)) (exp K)) ^ k.length *
                  rescale (α + β)
                    (multiPolyBernoulliSeries K k 1 0 1 ((x * γ - β) / (α + β)))) := by ring
        _ = rescale (k.length * β) (exp K) *
              (((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
                rescale (k.length * γ * x - (k.length : K) * β) (exp K)) := hmul
        _ = ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              (rescale (k.length * γ * x - (k.length : K) * β) (exp K) *
                rescale (k.length * β) (exp K)) := by ring
        _ = ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x) (exp K) := by
            rw [PowerSeries.exp_mul_exp_eq_exp_add, hexp_sum]
    exact eq_of_bernoulliDenom_mul_eq K k.length hab (h1.trans h2'.symm)
  rw [multiPolyBernoulliVal_def, hseries, coeff_rescale, multiPolyBernoulliVal_def]
  ring

/-- Real specialization of **Theorem 4.5** (`\label{thm42}`, `\eqref{eqnnew2}`): for $a, b > 0$
with $ab \ne 1$,
$B_n^{(k)}(x; a, b, c) = (\log a + \log b)^n
B_n^{(k)}\!\left(\frac{x \log c - \log b}{\log a + \log b}; e, 1, e\right)$. -/
theorem multiPolyBernoulliReal_eq_rescale_shift (k : List ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≠ 1) (x c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k x a b c n =
      (Real.log a + Real.log b) ^ n *
        multiPolyBernoulliReal k
          ((x * Real.log c - Real.log b) / (Real.log a + Real.log b))
          (Real.exp 1) 1 (Real.exp 1) n := by
  have hlog_ne : Real.log a + Real.log b ≠ 0 := by
    rw [← Real.log_mul ha.ne' hb.ne']
    have hab_pos : 0 < a * b := mul_pos ha hb
    exact Real.log_ne_zero.mpr ⟨hab_pos.ne', hab, by linarith⟩
  rw [multiPolyBernoulliReal_def, multiPolyBernoulliReal_exp_one_exp]
  exact multiPolyBernoulliVal_eq_rescale_shift ℝ k hlog_ne (Real.log c) x n

/-! ### Theorem 4.6 (`\label{thm43}`) & Corollary 4.7 (`\label{cor1}`) -/

/-- **Theorem 4.6** (`\label{thm43}`, `\eqref{eqnnew3}` repaired with $(n+1)r\gamma$):
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(k)}(X; \alpha, \beta, \gamma) =
(n + 1) r \gamma B_n^{(k)}(X; \alpha, \beta, \gamma)$. -/
theorem derivative_multiPolyBernoulliPoly_succ (k : List ℤ) (α β γ : K) (n : ℕ) :
    Polynomial.derivative (multiPolyBernoulliPoly K k α β γ (n + 1)) =
      ((n + 1 : K) * (k.length * γ)) • multiPolyBernoulliPoly K k α β γ n := by
  ext d
  rw [Polynomial.coeff_derivative, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
    multiPolyBernoulliPoly_def, multiPolyBernoulliPoly_def,
    ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply,
    map_sum (Polynomial.lcoeff K (d + 1)), map_sum (Polynomial.lcoeff K d)]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_range_succ]
  split_ifs with h0
  · omega
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub' : n + 1 - i = (n - i) + 1 := by omega
  split_ifs with hd1 hd2 hd3
  · subst hd2
    rw [hsub', pow_succ]
    have hch : ((n + 1).choose i : K) * (((n - i : ℕ) : K) + 1) =
        ((n : K) + 1) * (n.choose i : K) := by
      have hnat : (n + 1).choose i * (n - i + 1) = (n + 1) * n.choose i := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n + 1)
        have h2 := congrArg (fun m ↦ (n + 1) * m) (Nat.choose_mul_factorial_mul_factorial hle)
        rw [hsub', Nat.factorial_succ (n - i), Nat.factorial_succ n] at h1
        have hprod : 0 < i.factorial * (n - i).factorial :=
          Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (n - i))
        exact Nat.eq_of_mul_eq_mul_right hprod (by linarith)
      have hcast : (((n + 1).choose i * (n - i + 1) : ℕ) : K) =
          (((n + 1) * n.choose i : ℕ) : K) := congrArg Nat.cast hnat
      push_cast at hcast
      exact hcast
    calc
      ((n + 1).choose i : K) * ((k.length * γ) ^ (n - i) * (k.length * γ)) *
          multiPolyBernoulliVal K k α β 1 0 i * (((n - i : ℕ) : K) + 1)
          = (((n + 1).choose i : K) * (((n - i : ℕ) : K) + 1)) *
              ((k.length * γ) ^ (n - i) * (k.length * γ) *
                multiPolyBernoulliVal K k α β 1 0 i) := by ring
      _ = (((n : K) + 1) * (n.choose i : K)) *
            ((k.length * γ) ^ (n - i) * (k.length * γ) *
              multiPolyBernoulliVal K k α β 1 0 i) := by rw [hch]
      _ = ((n + 1 : K) * (k.length * γ)) *
            ((n.choose i : K) * (k.length * γ) ^ (n - i) *
              multiPolyBernoulliVal K k α β 1 0 i) := by ring
  · omega
  · omega
  · simp only [zero_mul, mul_zero]

/-- Real specialization of **Theorem 4.6** (`\label{thm43}`, `\eqref{eqnnew3}` repaired):
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(k)}(X; a, b, c) =
(n + 1) r \log c \, B_n^{(k)}(X; a, b, c)$. -/
theorem derivative_multiPolyBernoulliPoly_real_succ (k : List ℤ) (a b c : ℝ) (n : ℕ) :
    Polynomial.derivative
        (multiPolyBernoulliPoly ℝ k (Real.log a) (Real.log b) (Real.log c) (n + 1)) =
      ((n + 1 : ℝ) * ((k.length : ℝ) * Real.log c)) •
        multiPolyBernoulliPoly ℝ k (Real.log a) (Real.log b) (Real.log c) n :=
  derivative_multiPolyBernoulliPoly_succ ℝ k (Real.log a) (Real.log b) (Real.log c) n

/-- **Corollary 4.7** (`\label{cor1}`, `\eqref{eqnnew4}`): specialization at $c = e$,
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(k)}(X; a, b) = (n + 1) r B_n^{(k)}(X; a, b)$. -/
theorem derivative_multiPolyBernoulliPoly_twoParam_succ (k : List ℤ) (a b : ℝ) (n : ℕ) :
    Polynomial.derivative
        (multiPolyBernoulliPoly ℝ k (Real.log a) (Real.log b) (Real.log (Real.exp 1)) (n + 1)) =
      ((n + 1 : ℝ) * (k.length : ℝ)) •
        multiPolyBernoulliPoly ℝ k (Real.log a) (Real.log b) (Real.log (Real.exp 1)) n := by
  have h := derivative_multiPolyBernoulliPoly_real_succ k a b (Real.exp 1) n
  simpa [Real.log_exp] using h

/-- Single-index ($r = 1$) form of **Corollary 4.7** (`\label{cor1}`, `\eqref{eqnnew4}`):
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(k_1)}(X; a, b) = (n + 1) B_n^{(k_1)}(X; a, b)$. -/
theorem derivative_polyBernoulliPoly_twoParam_succ (k₁ : ℤ) (a b : ℝ) (n : ℕ) :
    Polynomial.derivative
        (multiPolyBernoulliPoly ℝ [k₁] (Real.log a) (Real.log b) (Real.log (Real.exp 1)) (n + 1)) =
      (n + 1 : ℝ) •
        multiPolyBernoulliPoly ℝ [k₁] (Real.log a) (Real.log b) (Real.log (Real.exp 1)) n := by
  have h := derivative_multiPolyBernoulliPoly_twoParam_succ [k₁] a b n
  simpa using h

/-! ### Corollary 4.8 (`\label{cor2}`, `\eqref{eqnnew5}`) and Theorem 4.9 (`\label{multithm2}`) -/

/-- **Theorem 4.9** (`\label{multithm2}`) in algebraic parameters:
$B_n^{(k)}(x + y; \alpha, \beta, \gamma) =
\sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i} B_i^{(k)}(x; \alpha, \beta, \gamma) y^{n-i}$. -/
theorem multiPolyBernoulliVal_add (k : List ℤ) (α β γ x y : K) (n : ℕ) :
    multiPolyBernoulliVal K k α β γ (x + y) n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : K) * (k.length * γ) ^ (n - i) *
          multiPolyBernoulliVal K k α β γ x i * y ^ (n - i) := by
  have hps : multiPolyBernoulliSeries K k α β γ (x + y) =
      multiPolyBernoulliSeries K k α β γ x * rescale (k.length * γ * y) (exp K) := by
    have hlin : (k.length : K) * γ * (x + y) =
        (k.length : K) * γ * x + (k.length : K) * γ * y := by ring
    rw [multiPolyBernoulliSeries_eq_zero_mul_exp, hlin, ← PowerSeries.exp_mul_exp_eq_exp_add,
      ← mul_assoc, ← multiPolyBernoulliSeries_eq_zero_mul_exp]
  rw [multiPolyBernoulliVal_def, hps, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_multiPolyBernoulliSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast,
    mul_pow, ← choose_factorial_ratio K n i hle]
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hi0, hni0]

/-- **Theorem 4.9** (`\label{multithm2}`) in real parameters:
$B_n^{(k)}(x + y; a, b, c) =
\sum_{i=0}^n \binom{n}{i} (r \log c)^{n-i} B_i^{(k)}(x; a, b, c) y^{n-i}$. -/
theorem multiPolyBernoulliReal_add (k : List ℤ) (x y a b c : ℝ) (n : ℕ) :
    multiPolyBernoulliReal k (x + y) a b c n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((k.length : ℝ) * Real.log c) ^ (n - i) *
          multiPolyBernoulliReal k x a b c i * y ^ (n - i) :=
  multiPolyBernoulliVal_add ℝ k (Real.log a) (Real.log b) (Real.log c) x y n

/-- **Corollary 4.8** (`\label{cor2}`, `\eqref{eqnnew5}`): specialization at $c = e$,
$B_n^{(k)}(x + y; a, b) = \sum_{i=0}^n \binom{n}{i} r^{n-i} B_i^{(k)}(x; a, b) y^{n-i}$. -/
theorem multiPolyBernoulliTwoParamReal_add (k : List ℤ) (x y a b : ℝ) (n : ℕ) :
    multiPolyBernoulliTwoParamReal k (x + y) a b n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (k.length : ℝ) ^ (n - i) *
          multiPolyBernoulliTwoParamReal k x a b i * y ^ (n - i) := by
  rw [multiPolyBernoulliTwoParamReal_def, multiPolyBernoulliReal_add]
  simp [multiPolyBernoulliReal_def, Real.log_exp]

/-- Single-index ($r = 1$) form of **Corollary 4.8** (`\label{cor2}`, `\eqref{eqnnew5}`):
$B_n^{(k_1)}(x + y; a, b) = \sum_{i=0}^n \binom{n}{i} B_i^{(k_1)}(x; a, b) y^{n-i}$. -/
theorem polyBernoulliTwoParamReal_add (k₁ : ℤ) (x y a b : ℝ) (n : ℕ) :
    multiPolyBernoulliTwoParamReal [k₁] (x + y) a b n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * multiPolyBernoulliTwoParamReal [k₁] x a b i * y ^ (n - i) := by
  have h := multiPolyBernoulliTwoParamReal_add [k₁] x y a b n
  simpa using h

end SectionFourIdentities

end Papers.arxiv_1512_05293
