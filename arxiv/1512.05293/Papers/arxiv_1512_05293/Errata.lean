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
public import Papers.arxiv_1512_05293.Symmetrized
public import Papers.arxiv_1512_05293.MultiPolyBernoulliIdentities
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Counterexamples for Source Discrepancies in `arXiv:1512.05293`

This module constructs explicit, compiling counterexamples on the paper's genuine carriers
(`multiPolyEulerReal`, `multiPolyEulerTwoParamReal`, `multiPolyEulerSeries`,
`multiPolyBernoulliReal`, `multiPolyBernoulliTwoParamReal`, `frobeniusEulerVal`,
`ascPochhammer`, `descPochhammer`) with valid positive parameters $a, b, c > 0$, $ab \ne 1$,
and $r \ge 2$ for misprinted formulas in `main.tex` (`arXiv:1512.05293`):

1. **Theorem 2.2 proof typo** (proof line 191 vs. true statement line 181):
   refutes the proof's misprinted $-mr \log c$ shift (`erratum_thm2_2_counterexample`).
2. **Theorem 2.3** (line 201):
   prints rising factorial $(x)^{(m)}$ instead of falling factorial $(x)_m$
   (`erratum_thm2_3_counterexample`).
3. **Theorem 2.5** (line 236):
   evaluates $E_{n-m}^{(k)}(j; a, b)$ instead of $E_{n-m}^{(k)}(j/r; a, b)$
   (`erratum_thm2_5_counterexample`).
4. **Theorem 3.2** (line 368):
   carries an extraneous $(r - 1)$ factor inside $(r - 1) x \ln c$ in the $t$-exponent
   (`erratum_thm3_2_counterexample`).
5. **Theorem 4.2** (lines 486–489):
   Eqs. 2 and 4 repeat the discrepancies of Theorems 2.3 and 2.5
   (`erratum_thm4_2_eq2_counterexample`, `erratum_thm4_2_eq4_counterexample`);
   Eq. 1 (line 486) is mathematically correct with $-m \log c$, and
   `erratum_thm4_2_eq1_counterexample` refutes the $-mr \log c$ variant.
6. **Theorem 4.3** (line 500):
   prints $(rx - j\ln a - (j + 1)\ln b)^n$ instead of $(rx\ln c - j\ln a - (j + r)\ln b)^n$
   (`erratum_thm4_3_counterexample`).
7. **Theorem 4.4** (line 529) & **Theorem 4.6** (line 571):
   omit the order factor $r$ in $(\ln c)^{n-i}$ and $(n + 1)(\ln c)$
   (`erratum_thm4_4_counterexample`, `erratum_thm4_6_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

section LowDegreeEvaluations

private lemma sum_powersetCard_one_two {β : Type*} [AddCommMonoid β]
    (f : {t : Finset ℕ // t ∈ Finset.powersetCard 1 ({1, 2} : Finset ℕ)} → β) :
    ∑ x ∈ (Finset.powersetCard 1 ({1, 2} : Finset ℕ)).attach, f x =
      f ⟨{1}, by decide⟩ + f ⟨{2}, by decide⟩ := by
  let a : {t : Finset ℕ // t ∈ Finset.powersetCard 1 ({1, 2} : Finset ℕ)} := ⟨{1}, by decide⟩
  let b : {t : Finset ℕ // t ∈ Finset.powersetCard 1 ({1, 2} : Finset ℕ)} := ⟨{2}, by decide⟩
  have hatt : (Finset.powersetCard 1 ({1, 2} : Finset ℕ)).attach = {a, b} := by
    ext ⟨s, hs⟩
    have hpc : Finset.powersetCard 1 ({1, 2} : Finset ℕ) = {{1}, {2}} := by decide
    simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, a, b]
    rwa [hpc, Finset.mem_insert, Finset.mem_singleton] at hs
  rw [hatt, Finset.sum_pair (by decide : a ≠ b)]

private lemma sum_powersetCard_one_one {β : Type*} [AddCommMonoid β]
    (f : {x // x ∈ Finset.powersetCard 1 ({1} : Finset ℕ)} → β) :
    ∑ x ∈ (Finset.powersetCard 1 ({1} : Finset ℕ)).attach, f x =
      f ⟨{1}, by decide⟩ := by
  let a : {x // x ∈ Finset.powersetCard 1 ({1} : Finset ℕ)} := ⟨{1}, by decide⟩
  have hatt : (Finset.powersetCard 1 ({1} : Finset ℕ)).attach = {a} := by
    ext ⟨s, hs⟩
    have hpc : Finset.powersetCard 1 ({1} : Finset ℕ) = {{1}} := by decide
    simp only [Finset.mem_attach, true_iff, Finset.mem_singleton, Subtype.mk.injEq, a]
    rwa [hpc, Finset.mem_singleton] at hs
  rw [hatt, Finset.sum_singleton]

private lemma multiPolylogTupleCoeff_one_one_two :
    multiPolylogTupleCoeff [1, 1] 2 = 1 / 2 := by
  have h1 : ([1, 1] : List ℤ) = [1] ++ [1] := rfl
  rw [h1, multiPolylogTupleCoeff_concat_succ, show Finset.Ico 1 2 = {1} by decide]
  simp only [List.length_singleton, sum_powersetCard_one_one, Fin.prod_univ_one, Fin.getElem_fin]
  have h1' : (({1} : Finset ℕ).orderIsoOfFin (Finset.card_singleton 1)).1 0 =
      ⟨1, Finset.mem_singleton_self 1⟩ := Subsingleton.elim _ _
  rw [h1']
  norm_num

private lemma multiPolylogTupleCoeff_one_one_three :
    multiPolylogTupleCoeff [1, 1] 3 = 1 / 2 := by
  have h1 : ([1, 1] : List ℤ) = [1] ++ [1] := rfl
  rw [h1, multiPolylogTupleCoeff_concat_succ, show Finset.Ico 1 3 = {1, 2} by decide]
  simp only [List.length_singleton]
  rw [sum_powersetCard_one_two]
  simp only [Fin.prod_univ_one, Fin.getElem_fin]
  have h1' : (({1} : Finset ℕ).orderIsoOfFin (Finset.card_singleton 1)).1 0 =
      ⟨1, Finset.mem_singleton_self 1⟩ := Subsingleton.elim _ _
  have h2' : (({2} : Finset ℕ).orderIsoOfFin (Finset.card_singleton 2)).1 0 =
      ⟨2, Finset.mem_singleton_self 2⟩ := Subsingleton.elim _ _
  rw [h1', h2']
  norm_num

private lemma coeff_subst_one_sub_neg_exp_zero {R : Type*} [CommRing R] [Algebra ℚ R] (F : R⟦X⟧) :
    coeff 0 (F.subst (1 - rescale (-1 : R) (exp R))) = coeff 0 F := by
  have hG : MvPowerSeries.constantCoeff (1 - rescale (-1 : R) (exp R)) = 0 := by
    rw [← constantCoeff_eq, map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hG),
    finsum_eq_single _ 0 (fun d hd ↦ by
      cases d with
      | zero => exact absurd rfl hd
      | succ d =>
        rw [pow_succ', coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          coeff_zero_eq_constantCoeff, map_sub, map_one, constantCoeff_rescale_exp,
          sub_self, zero_mul, smul_zero])]
  simp

private lemma coeff_subst_one_sub_neg_exp_one {R : Type*} [CommRing R] [Algebra ℚ R] (F : R⟦X⟧) :
    coeff 1 (F.subst (1 - rescale (-1 : R) (exp R))) = coeff 1 F := by
  have hG0 : constantCoeff (1 - rescale (-1 : R) (exp R)) = 0 := by
    rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hG : MvPowerSeries.constantCoeff (1 - rescale (-1 : R) (exp R)) = 0 := by
    rwa [← constantCoeff_eq]
  have hG1 : coeff 1 (1 - rescale (-1 : R) (exp R)) = 1 := by
    rw [map_sub, coeff_one, coeff_rescale, coeff_exp]
    norm_num
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hG1]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hd2 : 2 ≤ d := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd2
    have h0 : coeff 1 ((1 - rescale (-1 : R) (exp R)) ^ (2 + m)) = 0 := by
      rw [pow_add, pow_two, mul_assoc, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      cases hp1 : p.1 with
      | zero => rw [coeff_zero_eq_constantCoeff, hG0, zero_mul]
      | succ a =>
        have hp2 : p.2 = 0 := by omega
        rw [hp2, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          coeff_zero_eq_constantCoeff, hG0, zero_mul, mul_zero]
    exact hd (by rw [h0, smul_zero])

private lemma coeff_subst_one_sub_neg_exp_two {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (hF0 : coeff 0 F = 0) (hF1 : coeff 1 F = 0) :
    coeff 2 (F.subst (1 - rescale (-1 : R) (exp R))) = coeff 2 F := by
  have hG0 : constantCoeff (1 - rescale (-1 : R) (exp R)) = 0 := by
    rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hG : MvPowerSeries.constantCoeff (1 - rescale (-1 : R) (exp R)) = 0 := by
    rwa [← constantCoeff_eq]
  have hG1 : coeff 1 (1 - rescale (-1 : R) (exp R)) = 1 := by
    rw [map_sub, coeff_one, coeff_rescale, coeff_exp]
    norm_num
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset _ (s := Finset.range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hF0, hF1, zero_smul, zero_add, pow_two, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, hG0, hG1]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hd3 : 3 ≤ d := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd3
    have h0 : coeff 2 ((1 - rescale (-1 : R) (exp R)) ^ (3 + m)) = 0 := by
      rw [show 3 + m = 1 + (1 + (1 + m)) by omega, pow_add, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      cases hp1 : p.1 with
      | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
      | succ a =>
        rw [pow_add, coeff_mul]
        have hzero2 : ∑ q ∈ Finset.antidiagonal p.2,
            coeff q.1 ((1 - rescale (-1 : R) (exp R)) ^ 1) *
              coeff q.2 ((1 - rescale (-1 : R) (exp R)) ^ (1 + m)) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hq_sum := Finset.mem_antidiagonal.mp hq
          cases hq1 : q.1 with
          | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
          | succ b =>
            have hq2 : q.2 = 0 := by omega
            rw [hq2, pow_add, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
              pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul, mul_zero]
        rw [hzero2, mul_zero]
    exact hd (by rw [h0, smul_zero])

private lemma multiPolyEulerVal_singleton_one (y : ℝ) :
    multiPolyEulerVal ℝ [1] 1 0 1 y 1 = 1 := by
  have hmul := congrArg (coeff 1) (mul_multiPolyEulerSeries ℝ [1] 1 0 1 y)
  simp only [List.length_singleton, pow_one, add_zero, mul_one, Nat.cast_one, one_mul,
    rescale_zero_exp] at hmul
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at hmul
  have hd0 : coeff 0 (rescale (-1 : ℝ) (exp ℝ) + 1) = 2 := by
    rw [map_add, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, map_one]
    norm_num
  have h0 : coeff 0 (multiPolyEulerSeries ℝ [1] 1 0 1 y) = 0 := by
    have hmul0 := congrArg (coeff 0) (mul_multiPolyEulerSeries ℝ [1] 1 0 1 y)
    simp only [List.length_singleton, pow_one, add_zero, mul_one, Nat.cast_one, one_mul,
      rescale_zero_exp] at hmul0
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hd0, mul_assoc,
      show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_subst_one_sub_neg_exp_zero,
      coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (1 : ℤ) []),
      map_zero, zero_mul, mul_zero] at hmul0
    linarith
  have hrhs : coeff 1
      ((2 : ℝ⟦X⟧) * ((multiPolylogTupleSeries ℝ [1]).subst (1 - rescale (-1) (exp ℝ))) *
        rescale y (exp ℝ)) = 2 := by
    rw [mul_assoc, show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one]
    simp only [Nat.sub_self, Nat.sub_zero, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_singleton, ↓reduceIte, one_ne_zero, map_zero,
      coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp]
    norm_num
  rw [h0, hd0, hrhs] at hmul
  rw [multiPolyEulerVal_def, Nat.factorial_one, Nat.cast_one, one_mul]
  linarith

private lemma multiPolyEulerVal_one_one_low (y : ℝ) :
    multiPolyEulerVal ℝ [1, 1] 1 0 1 y 0 = 0 ∧
    multiPolyEulerVal ℝ [1, 1] 1 0 1 y 1 = 0 ∧
    multiPolyEulerVal ℝ [1, 1] 1 0 1 y 2 = 1 / 2 := by
  have hmul := mul_multiPolyEulerSeries ℝ [1, 1] 1 0 1 y
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, add_zero, mul_one,
    rescale_zero_exp, Nat.cast_ofNat] at hmul
  have hd0 : coeff 0 ((rescale (-1 : ℝ) (exp ℝ) + 1) ^ 2) = 4 := by
    rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add,
      coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, map_one]
    norm_num
  have hc0 : coeff 0 (multiPolyEulerSeries ℝ [1, 1] 1 0 1 y) = 0 := by
    have h0 := congrArg (coeff 0) hmul
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hd0] at h0
    have hr0 : coeff 0
        ((2 : ℝ⟦X⟧) * ((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) *
          rescale (2 * y) (exp ℝ)) = 0 := by
      rw [mul_assoc, show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul,
        coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        coeff_subst_one_sub_neg_exp_zero, coeff_multiPolylogTupleSeries,
        multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (1 : ℤ) _)]
      simp
    linarith
  have hc1 : coeff 1 (multiPolyEulerSeries ℝ [1, 1] 1 0 1 y) = 0 := by
    have h1 := congrArg (coeff 1) hmul
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hd0, hc0] at h1
    have hr1 : coeff 1
        ((2 : ℝ⟦X⟧) * ((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) *
          rescale (2 * y) (exp ℝ)) = 0 := by
      rw [mul_assoc, show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_one, coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one,
        coeff_multiPolylogTupleSeries, coeff_multiPolylogTupleSeries,
        multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (1 : ℤ) _),
        multiPolylogTupleCoeff_eq_zero_of_lt (by decide : 1 < ([1, 1] : List ℤ).length)]
      simp
    linarith
  have hc2 : coeff 2 (multiPolyEulerSeries ℝ [1, 1] 1 0 1 y) = 1 / 4 := by
    have h2 := congrArg (coeff 2) hmul
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hc0, hc1] at h2
    have hli0 : coeff 0 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by simp
    have hli1 : coeff 1 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by
      rw [coeff_multiPolylogTupleSeries,
        multiPolylogTupleCoeff_eq_zero_of_lt (by decide : 1 < ([1, 1] : List ℤ).length),
        map_zero]
    have hr2 : coeff 2
        ((2 : ℝ⟦X⟧) * ((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) *
          rescale (2 * y) (exp ℝ)) = 1 := by
      rw [mul_assoc, show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one,
        coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one,
        coeff_subst_one_sub_neg_exp_two _ hli0 hli1, hli0, hli1,
        coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_one_one_two,
        coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp]
      norm_num
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [multiPolyEulerVal_def, hc0]
  · simp [multiPolyEulerVal_def, hc1]
  · simp only [multiPolyEulerVal_def, hc2]
    norm_num

private lemma multiPolyEulerVal_one_one_three_sub (y₁ y₂ : ℝ) :
    multiPolyEulerVal ℝ [1, 1] 1 0 1 y₁ 3 - multiPolyEulerVal ℝ [1, 1] 1 0 1 y₂ 3 =
      3 * (y₁ - y₂) := by
  have h0 := multiPolyEulerVal_one_one_low 0
  have heq : ∀ y : ℝ,
      multiPolyEulerVal ℝ [1, 1] 1 0 1 y 3 =
        3 * y + multiPolyEulerVal ℝ [1, 1] 1 0 1 0 3 := by
    intro y
    rw [multiPolyEulerVal_eq_sum_binomial, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, mul_one,
      h0.1, h0.2.1, h0.2.2]
    norm_num
  rw [heq y₁, heq y₂]
  ring

private lemma multiPolyBernoulliVal_one_one_zero (y : ℝ) :
    multiPolyBernoulliVal ℝ [1, 1] 1 0 1 y 0 = 1 / 2 := by
  have hmul := congrArg (coeff 0) (mul_multiPolyBernoulliSeries ℝ [1, 1]
    (by norm_num : (1 : ℝ) + 0 ≠ 0) 1 y)
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, add_zero, mul_one] at hmul
  have hd0 : coeff 0 ((rescale (0 : ℝ) (exp ℝ) - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_sub,
      coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, constantCoeff_rescale_exp, sub_self,
      zero_mul]
  have hd1 : coeff 1 ((rescale (0 : ℝ) (exp ℝ) - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, map_sub, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp,
      constantCoeff_rescale_exp, sub_self]
    ring
  have hd2 : coeff 2 ((rescale (0 : ℝ) (exp ℝ) - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, coeff_rescale, coeff_exp]
  have h2 := congrArg (coeff 2) (mul_multiPolyBernoulliSeries ℝ [1, 1]
    (by norm_num : (1 : ℝ) + 0 ≠ 0) 1 y)
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, add_zero, mul_one] at h2
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hd2] at h2
  have hli0 : coeff 0 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by simp
  have hli1 : coeff 1 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by
    rw [coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_eq_zero_of_lt (by decide : 1 < ([1, 1] : List ℤ).length), map_zero]
  have hr2 : coeff 2
      (((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) *
        rescale (2 * y) (exp ℝ)) = 1 / 2 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one,
      coeff_subst_one_sub_neg_exp_two _ hli0 hli1, hli0, hli1,
      coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_one_one_two,
      coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp]
    norm_num
  simp only [Nat.cast_ofNat] at h2
  rw [hr2] at h2
  rw [multiPolyBernoulliVal_def, Nat.factorial_zero, Nat.cast_one, one_mul]
  linarith

private lemma multiPolyBernoulliVal_one_one_one_sub (y₁ y₂ : ℝ) :
    multiPolyBernoulliVal ℝ [1, 1] 1 0 1 y₁ 1 -
      multiPolyBernoulliVal ℝ [1, 1] 1 0 1 y₂ 1 = y₁ - y₂ := by
  have heq : ∀ y : ℝ,
      multiPolyBernoulliVal ℝ [1, 1] 1 0 1 y 1 =
        y + multiPolyBernoulliVal ℝ [1, 1] 1 0 1 0 1 := by
    intro y
    rw [multiPolyBernoulliVal_eq_sum_binomial, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, mul_one,
      multiPolyBernoulliVal_one_one_zero]
    norm_num
  rw [heq y₁, heq y₂]
  ring

private lemma multiPolyBernoulliVal_one_one_alt_one :
    multiPolyBernoulliVal ℝ [1, 1] 0 1 0 1 1 = -1 / 2 := by
  have hmul := mul_multiPolyBernoulliSeries ℝ [1, 1] (by norm_num : (0 : ℝ) + 1 ≠ 0) 0 1
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, neg_zero,
    rescale_zero_exp, mul_zero, mul_one] at hmul
  have hd0 : coeff 0 ((rescale (1 : ℝ) (exp ℝ) - 1) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_sub,
      coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, map_one, sub_self, zero_mul]
  have hd1 : coeff 1 ((rescale (1 : ℝ) (exp ℝ) - 1) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, map_sub, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp,
      map_one, sub_self]
    ring
  have hd2 : coeff 2 ((rescale (1 : ℝ) (exp ℝ) - 1) ^ 2) = 1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, coeff_exp]
  have hd3 : coeff 3 ((rescale (1 : ℝ) (exp ℝ) - 1) ^ 2) = 1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, coeff_exp]
    norm_num
  have h2 := congrArg (coeff 2) hmul
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hd2] at h2
  have hli0 : coeff 0 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by simp
  have hli1 : coeff 1 (multiPolylogTupleSeries ℝ [1, 1]) = 0 := by
    rw [coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_eq_zero_of_lt (by decide : 1 < ([1, 1] : List ℤ).length), map_zero]
  have hli2 : coeff 2 (multiPolylogTupleSeries ℝ [1, 1]) = 1 / 2 := by
    rw [coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_one_one_two]
    norm_num
  have hli3 : coeff 3 (multiPolylogTupleSeries ℝ [1, 1]) = 1 / 2 := by
    rw [coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_one_one_three]
    norm_num
  have hsub2 : coeff 2 ((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) =
      1 / 2 := by
    rw [coeff_subst_one_sub_neg_exp_two _ hli0 hli1, hli2]
  have hsub3 : coeff 3 ((multiPolylogTupleSeries ℝ [1, 1]).subst (1 - rescale (-1) (exp ℝ))) =
      0 := by
    have hG0 : constantCoeff (1 - rescale (-1 : ℝ) (exp ℝ)) = 0 := by
      rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
    have hG : MvPowerSeries.constantCoeff (1 - rescale (-1 : ℝ) (exp ℝ)) = 0 := by
      rwa [← constantCoeff_eq]
    have hG1 : coeff 1 (1 - rescale (-1 : ℝ) (exp ℝ)) = 1 := by
      rw [map_sub, coeff_one, coeff_rescale, coeff_exp]; norm_num
    have hG2 : coeff 2 (1 - rescale (-1 : ℝ) (exp ℝ)) = -1 / 2 := by
      rw [map_sub, coeff_one, coeff_rescale, coeff_exp]; norm_num
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero hG),
      finsum_eq_sum_of_support_subset _ (s := Finset.range 4)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hli0, hli1, hli2, hli3, zero_smul, zero_smul, zero_add, zero_add]
      have hsq3 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = -1 := by
        rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [Nat.sub_self, Nat.sub_zero, coeff_zero_eq_constantCoeff, hG0, zero_mul,
          zero_add, hG1, hG2]
        norm_num
      have hp3 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 3) = 1 := by
        rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [Nat.sub_self, Nat.sub_zero, coeff_zero_eq_constantCoeff, hG0, zero_mul,
          zero_add, hG1, hG2, pow_two, coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [coeff_zero_eq_constantCoeff, hG0, hG1]
      rw [hsq3, hp3]
      simp only [Algebra.smul_def]
      norm_num
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      have hd4 : 4 ≤ d := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd4
      have h0 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ (4 + m)) = 0 := by
        rw [show 4 + m = 1 + (1 + (1 + (1 + m))) by omega, pow_add, coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_sum := Finset.mem_antidiagonal.mp hp
        cases hp1 : p.1 with
        | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
        | succ a =>
          rw [pow_add, coeff_mul]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq ↦ ?_)
          have hq_sum := Finset.mem_antidiagonal.mp hq
          cases hq1 : q.1 with
          | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
          | succ b =>
            rw [pow_add, coeff_mul]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr ↦ ?_)
            have hr_sum := Finset.mem_antidiagonal.mp hr
            cases hr1 : r.1 with
            | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
            | succ c =>
              have hr2 : r.2 = 0 := by omega
              rw [hr2, pow_add, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
                pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul, mul_zero]
      exact hd (by rw [h0, smul_zero])
  have hc0 : coeff 0 (multiPolyBernoulliSeries ℝ [1, 1] 0 1 0 1) = 1 / 2 := by
    rw [hsub2] at h2
    linarith
  have h3 := congrArg (coeff 3) hmul
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hd0, hd1, hd2, hd3, hc0, hsub3] at h3
  rw [multiPolyBernoulliVal_def, Nat.factorial_one, Nat.cast_one, one_mul]
  linarith

private lemma validParams_exp_one_exp :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * 1 ≠ 1 :=
  ⟨Real.exp_pos 1, zero_lt_one, Real.exp_pos 1, by
    rw [mul_one]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)⟩

end LowDegreeEvaluations

/-! ### 1. Theorem 2.2 Proof Typo (line 191 vs. statement line 181) -/

/-- Counterexample to the proof typo in **Theorem 2.2** (proof line 191 vs. true statement
line 181 of `arXiv:1512.05293`): for $k = [1, 1]$ ($r = 2$), $x = 1$, $a = e$, $b = 1$,
$c = e$, $n = 4$, evaluating $E_{n-l}^{(k)}$ at $-m r \ln c = -2m$ (proof line 191) differs
from the true expansion at $-m \ln c = -m$ (statement line 181) by $24 \ne 0$. -/
theorem erratum_thm2_2_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      multiPolyEulerReal [1, 1] 1 (Real.exp 1) 1 (Real.exp 1) 4 ≠
        ∑ m ∈ Finset.range 5,
          ∑ l ∈ Finset.Icc m 4,
            ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
              (Nat.stirlingSecond l m : ℝ) * ((4 : ℕ).choose l : ℝ) *
              multiPolyEulerTwoParamReal [1, 1]
                (-(m : ℝ) * (([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (4 - l) *
              (ascPochhammer ℝ m).eval 1 := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  intro heq
  rw [multiPolyEulerReal_eq_sum_ascPochhammer] at heq
  have hdiff :
      (∑ m ∈ Finset.range 5,
        ∑ l ∈ Finset.Icc m 4,
          ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
            (Nat.stirlingSecond l m : ℝ) * ((4 : ℕ).choose l : ℝ) *
            (multiPolyEulerTwoParamReal [1, 1] (-(m : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (4 - l) -
              multiPolyEulerTwoParamReal [1, 1]
                (-(m : ℝ) * (([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (4 - l)) *
            (ascPochhammer ℝ m).eval 1) = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
    multiPolyEulerTwoParamReal_eq_val, Real.log_one] at hdiff
  have hlow0 := multiPolyEulerVal_one_one_low 0
  have hlow1 := multiPolyEulerVal_one_one_low (-1)
  have hlow2 := multiPolyEulerVal_one_one_low (-2)
  have hlow3 := multiPolyEulerVal_one_one_low (-3)
  have hlow4 := multiPolyEulerVal_one_one_low (-4)
  have hlow6 := multiPolyEulerVal_one_one_low (-6)
  have hlow8 := multiPolyEulerVal_one_one_low (-8)
  have h3 : multiPolyEulerVal ℝ [1, 1] 1 0 1 (-1) 3 -
      multiPolyEulerVal ℝ [1, 1] 1 0 1 (-2) 3 = 3 := by
    rw [multiPolyEulerVal_one_one_three_sub]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hdiff
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.choose_self,
    Nat.sub_self] at hdiff
  have h_m0 : ∑ l ∈ Finset.Icc 0 4,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 0 : ℝ) * ((4 : ℕ).choose l : ℝ) *
        (multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(0 : ℕ) * 1) (4 - l) -
          multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(0 : ℕ) * 2 * 1) (4 - l)) *
        (ascPochhammer ℝ 0).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ by simp
  have h_m1 : ∑ l ∈ Finset.Icc 1 4,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 1 : ℝ) * ((4 : ℕ).choose l : ℝ) *
        (multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(1 : ℕ) * 1) (4 - l) -
          multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(1 : ℕ) * 2 * 1) (4 - l)) *
        (ascPochhammer ℝ 1).eval 1 = 24 := by
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_one, neg_mul, one_mul, ascPochhammer_one,
      Polynomial.eval_X, hlow1.1, hlow1.2.1, hlow1.2.2]
    have hst11 : Nat.stirlingSecond 1 1 = 1 := rfl
    have hst21 : Nat.stirlingSecond 2 1 = 1 := rfl
    have hst31 : Nat.stirlingSecond 3 1 = 1 := rfl
    have hst41 : Nat.stirlingSecond 4 1 = 1 := rfl
    have hch41 : Nat.choose 4 1 = 4 := rfl
    have hch42 : Nat.choose 4 2 = 6 := rfl
    rw [hst11, hst21, hst31, hst41, hch41, hch42]
    norm_num
    linarith [h3]
  have h_m2 : ∑ l ∈ Finset.Icc 2 4,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 2 : ℝ) * ((4 : ℕ).choose l : ℝ) *
        (multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(2 : ℕ) * 1) (4 - l) -
          multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(2 : ℕ) * 2 * 1) (4 - l)) *
        (ascPochhammer ℝ 2).eval 1 = 0 := by
    rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_ofNat, Nat.reduceSub]
    rw [show -(2 : ℝ) * 1 = -2 by norm_num, show -(2 : ℝ) * 2 * 1 = -4 by norm_num,
      hlow2.1, hlow2.2.1, hlow2.2.2, hlow4.1, hlow4.2.1, hlow4.2.2]
    have hst22 : Nat.stirlingSecond 2 2 = 1 := rfl
    have hst32 : Nat.stirlingSecond 3 2 = 3 := rfl
    have hst42 : Nat.stirlingSecond 4 2 = 7 := rfl
    have hch42 : Nat.choose 4 2 = 6 := rfl
    have hch43 : Nat.choose 4 3 = 4 := rfl
    have hch44 : Nat.choose 4 4 = 1 := rfl
    rw [hst22, hst32, hst42, hch42, hch43, hch44]
    norm_num
  have h_m3 : ∑ l ∈ Finset.Icc 3 4,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 3 : ℝ) * ((4 : ℕ).choose l : ℝ) *
        (multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(3 : ℕ) * 1) (4 - l) -
          multiPolyEulerVal ℝ [1, 1] 1 0 1 (-(3 : ℕ) * 2 * 1) (4 - l)) *
        (ascPochhammer ℝ 3).eval 1 = 0 := by
    rw [show Finset.Icc 3 4 = {3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_ofNat, Nat.reduceSub]
    rw [show -(3 : ℝ) * 1 = -3 by norm_num, show -(3 : ℝ) * 2 * 1 = -6 by norm_num,
      hlow3.1, hlow3.2.1, hlow6.1, hlow6.2.1]
    have hst33 : Nat.stirlingSecond 3 3 = 1 := rfl
    have hst43 : Nat.stirlingSecond 4 3 = 6 := rfl
    have hch43 : Nat.choose 4 3 = 4 := rfl
    have hch44 : Nat.choose 4 4 = 1 := rfl
    rw [hst33, hst43, hch43, hch44]
    norm_num
  simp only [Nat.cast_ofNat] at h_m2 h_m3 hdiff
  rw [h_m0, h_m1, h_m2, h_m3,
    show -(4 : ℝ) * 1 = -4 by norm_num, show -(4 : ℝ) * 2 * 1 = -8 by norm_num,
    hlow4.1, hlow8.1] at hdiff
  norm_num at hdiff

/-! ### 2. Theorem 2.3 (`\label{add3}`, `\eqref{add1eq22}`, line 201) -/

/-- Counterexample to the literal statement of **Theorem 2.3** (`\label{add3}`,
`\eqref{add1eq22}`, line 201 of `arXiv:1512.05293`), which prints the rising factorial $(x)^{(m)}$
instead of the falling factorial $(x)_m$: at $k = [1]$, $n = 3$, $x = 1$, $a = e$, $b = 1$,
$c = e$, the literal right-hand side exceeds $E_3^{[1]}(1; e, 1, e)$ by $6 \ne 0$. -/
theorem erratum_thm2_3_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      multiPolyEulerReal [1] 1 (Real.exp 1) 1 (Real.exp 1) 3 ≠
        ∑ m ∈ Finset.range 4,
          ∑ l ∈ Finset.Icc m 3,
            ((([1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
              (Nat.stirlingSecond l m : ℝ) * ((3 : ℕ).choose l : ℝ) *
              multiPolyEulerTwoParamReal [1] 0 (Real.exp 1) 1 (3 - l) *
              (ascPochhammer ℝ m).eval 1 := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  intro heq
  rw [multiPolyEulerReal_eq_sum_descPochhammer] at heq
  have hdiff :
      (∑ m ∈ Finset.range 4,
        ∑ l ∈ Finset.Icc m 3,
          ((([1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
            (Nat.stirlingSecond l m : ℝ) * ((3 : ℕ).choose l : ℝ) *
            multiPolyEulerTwoParamReal [1] 0 (Real.exp 1) 1 (3 - l) *
            ((ascPochhammer ℝ m).eval 1 - (descPochhammer ℝ m).eval 1)) = 0 := by
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [List.length_singleton, Nat.cast_one, Real.log_exp, mul_one, one_pow,
    multiPolyEulerTwoParamReal_eq_val, Real.log_one] at hdiff
  have he1 := multiPolyEulerVal_singleton_one 0
  have he0 : multiPolyEulerVal ℝ [1] 1 0 1 0 0 = 0 := by
    have hd0 : coeff 0 (rescale (-1 : ℝ) (exp ℝ) + 1) = 2 := by
      rw [map_add, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, map_one]
      norm_num
    have hmul0 := congrArg (coeff 0) (mul_multiPolyEulerSeries ℝ [1] 1 0 1 0)
    simp only [List.length_singleton, pow_one, add_zero, mul_one, Nat.cast_one, one_mul,
      rescale_zero_exp] at hmul0
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hd0,
      show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm, coeff_C_mul,
      coeff_subst_one_sub_neg_exp_zero, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (1 : ℤ) []),
      map_zero, mul_zero] at hmul0
    rw [multiPolyEulerVal_def, Nat.factorial_zero, Nat.cast_one, one_mul]
    linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hdiff
  have hp0 : (ascPochhammer ℝ 0).eval 1 - (descPochhammer ℝ 0).eval 1 = 0 := by simp
  have hp1 : (ascPochhammer ℝ 1).eval 1 - (descPochhammer ℝ 1).eval 1 = 0 := by simp
  have hp2 : (ascPochhammer ℝ 2).eval 1 - (descPochhammer ℝ 2).eval 1 = 2 := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, descPochhammer_succ_right,
      descPochhammer_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    norm_num
  simp only [hp0, hp1, hp2, mul_zero, one_mul, Finset.sum_const_zero, zero_add] at hdiff
  have h2 : ∑ l ∈ Finset.Icc 2 3,
      (Nat.stirlingSecond l 2 : ℝ) * ((3 : ℕ).choose l : ℝ) *
        multiPolyEulerVal ℝ [1] 1 0 1 0 (3 - l) * 2 = 6 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, Nat.stirlingSecond_self, Nat.cast_one, one_mul, he1, he0]
    have hch32 : Nat.choose 3 2 = 3 := rfl
    rw [hch32]
    norm_num
  have h3 : ∑ l ∈ Finset.Icc 3 3,
      (Nat.stirlingSecond l 3 : ℝ) * ((3 : ℕ).choose l : ℝ) *
        multiPolyEulerVal ℝ [1] 1 0 1 0 (3 - l) *
        ((ascPochhammer ℝ 3).eval 1 - (descPochhammer ℝ 3).eval 1) = 0 := by
    simp [he0]
  rw [h2, h3] at hdiff
  norm_num at hdiff

/-! ### 3. Theorem 2.5 (`\label{add5}`, `\eqref{add1eq44}`, line 236) -/

/-- Counterexample to the literal statement of **Theorem 2.5** (`\label{add5}`,
`\eqref{add1eq44}`, line 236 of `arXiv:1512.05293`), which evaluates $E_{n-m}^{(k)}(j; a, b)$
instead of $E_{n-m}^{(k)}(j / r; a, b)$: for $k = [1, 1]$ ($r = 2$), $s = 1$, $\lambda = -1$,
$x = 0$, $a = e$, $b = 1$, $c = e$, $n = 3$, the literal right-hand side exceeds
$E_3^{[1,1]}(0; e, 1, e)$ by $3/4 \ne 0$. -/
theorem erratum_thm2_5_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      (-1 : ℝ) ≠ 1 ∧
      multiPolyEulerReal [1, 1] 0 (Real.exp 1) 1 (Real.exp 1) 3 ≠
        ((1 - (-1 : ℝ)) ^ 1)⁻¹ *
          ∑ m ∈ Finset.range 4,
            ((3 : ℕ).choose m : ℝ) *
              ∑ j ∈ Finset.range 2,
                ((1 : ℕ).choose j : ℝ) * (-(-1 : ℝ)) ^ (1 - j) *
                  multiPolyEulerTwoParamReal [1, 1] (j : ℝ) (Real.exp 1) 1 (3 - m) *
                  frobeniusEulerVal ℝ 1 (-1)
                    ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1) * 0) m := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, by norm_num, ?_⟩
  intro heq
  rw [multiPolyEulerReal_eq_sum_frobeniusEuler [1, 1] (List.cons_ne_nil _ _)
    0 (Real.exp 1) 1 (Real.exp 1) (by norm_num : (-1 : ℝ) ≠ 1) 1 3] at heq
  have hdiff :
      (((1 - (-1 : ℝ)) ^ 1)⁻¹ *
        ∑ m ∈ Finset.range 4,
          ((3 : ℕ).choose m : ℝ) *
            ∑ j ∈ Finset.range 2,
              ((1 : ℕ).choose j : ℝ) * (-(-1 : ℝ)) ^ (1 - j) *
                (multiPolyEulerTwoParamReal [1, 1] (j : ℝ) (Real.exp 1) 1 (3 - m) -
                  multiPolyEulerTwoParamReal [1, 1]
                    ((j : ℝ) / (([1, 1] : List ℤ).length : ℝ)) (Real.exp 1) 1 (3 - m)) *
                frobeniusEulerVal ℝ 1 (-1)
                  ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1) * 0) m) = 0 := by
    rw [eq_comm, ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
    mul_zero, multiPolyEulerTwoParamReal_eq_val, Real.log_one] at hdiff
  have hf0 : frobeniusEulerVal ℝ 1 (-1) 0 0 = 1 := by
    rw [frobeniusEulerVal_def, frobeniusEulerSeries_def, rescale_zero_exp, mul_one, pow_one,
      coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C,
      PowerSeries.constantCoeff_inv, map_sub, constantCoeff_exp, constantCoeff_C]
    norm_num
  have hlow1 := multiPolyEulerVal_one_one_low 1
  have hlowh := multiPolyEulerVal_one_one_low (1 / 2)
  have h3 : multiPolyEulerVal ℝ [1, 1] 1 0 1 1 3 -
      multiPolyEulerVal ℝ [1, 1] 1 0 1 (1 / 2) 3 = 3 / 2 := by
    rw [multiPolyEulerVal_one_one_three_sub]; norm_num
  have hch31 : Nat.choose 3 1 = 3 := rfl
  have hch32 : Nat.choose 3 2 = 3 := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hdiff
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Nat.reduceSub, zero_div, sub_self, mul_zero, zero_mul, one_mul, mul_one,
    zero_add, hlow1.1, hlow1.2.1, hlow1.2.2, hlowh.1, hlowh.2.1, hlowh.2.2, hf0,
    Nat.choose_zero_right, Nat.choose_self, hch31, hch32] at hdiff
  norm_num at hdiff
  linarith [h3]

/-! ### 4. Theorem 3.2 (`\label{thmm4}`, `\eqref{eqnnnew6}`, line 368) -/

/-- Counterexample to the literal statement of **Theorem 3.2** (`\label{thmm4}`,
`\eqref{eqnnnew6}`, line 368 of `arXiv:1512.05293`), which places an extraneous $(r - 1)$
factor in $(r - 1) x \ln c$ inside the $t$-exponent: for $r = 3$ ($s = 2$), $x = 1$, $y = 0$,
$a = e$, $b = 1$, $c = e$, specializing at $u = 0$ ($m = 0$) where Definition 3.1 gives
$\mathcal{D}_n^{(0)}(1, 0; e, 1, e) = E_n^{[0, 0]}(1; e, 1, e) / (\ln e + \ln 1)^n =
E_n^{[0, 0]}(1; e, 1, e)$, the literal right-hand side of `\eqref{eqnnnew6}` has $t$-exponent
$2 \cdot \frac{2 \cdot 1 \cdot 1 + 1}{1 + 0} + 2 = 8$ instead of $6$ and differs from
$\sum_{n=0}^\infty \mathcal{D}_n^{(0)}(1, 0; e, 1, e) \frac{t^n}{n!}$ at $n = 3$. -/
theorem erratum_thm3_2_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      rescale ((Real.log (Real.exp 1) + Real.log 1)⁻¹)
        (multiPolyEulerSeries ℝ [0, 0] (Real.log (Real.exp 1)) (Real.log 1)
          (Real.log (Real.exp 1)) 1) ≠
      (2 : ℝ⟦X⟧) *
        rescale ((2 : ℝ) * (((2 : ℝ) * 1 * Real.log (Real.exp 1) + Real.log (Real.exp 1)) /
          (Real.log (Real.exp 1) + Real.log 1)) + (2 : ℝ)) (exp ℝ) *
        (1 - rescale (-1) (exp ℝ)) ^ 2 *
        (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹) := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  intro heq
  have hlog : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlog1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hsymm :
      rescale ((Real.log (Real.exp 1) + Real.log 1)⁻¹)
        (multiPolyEulerSeries ℝ [0, 0] (Real.log (Real.exp 1)) (Real.log 1)
          (Real.log (Real.exp 1)) 1) =
      multiPolyEulerSeries ℝ [0, 0] 1 0 1 1 := by
    simp [hlog, hlog1]
  have hrhs_simp :
      (2 : ℝ⟦X⟧) *
        rescale ((2 : ℝ) * (((2 : ℝ) * 1 * Real.log (Real.exp 1) + Real.log (Real.exp 1)) /
          (Real.log (Real.exp 1) + Real.log 1)) + (2 : ℝ)) (exp ℝ) *
        (1 - rescale (-1) (exp ℝ)) ^ 2 *
        (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹) =
      (2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2 *
        (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹) := by
    simp only [hlog, hlog1]
    norm_num
  rw [hsymm, hrhs_simp] at heq
  have hd0 : constantCoeff ((1 + rescale (1 : ℝ) (exp ℝ)) ^ 2) ≠ 0 := by
    simp only [map_pow, map_add, map_one, constantCoeff_rescale_exp]
    norm_num
  have hmul_lhs := mul_multiPolyEulerSeries ℝ [0, 0] 1 0 1 1
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, add_zero, mul_one,
    rescale_zero_exp, Nat.cast_ofNat] at hmul_lhs
  have hden_rel :
      (1 + rescale (1 : ℝ) (exp ℝ)) ^ 2 =
        rescale (2 : ℝ) (exp ℝ) * (rescale (-1 : ℝ) (exp ℝ) + 1) ^ 2 := by
    have hbase : 1 + rescale (1 : ℝ) (exp ℝ) =
        rescale (1 : ℝ) (exp ℝ) * (rescale (-1 : ℝ) (exp ℝ) + 1) := by
      rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel,
        rescale_zero_exp, add_comm]
    rw [hbase, mul_pow, rescale_exp_pow]
    norm_num
  have hprod := congrArg (fun F : ℝ⟦X⟧ ↦ (1 + rescale (1 : ℝ) (exp ℝ)) ^ 2 * F) heq
  conv_lhs at hprod =>
    lhs
    rw [hden_rel]
  rw [mul_assoc (rescale (2 : ℝ) (exp ℝ)), hmul_lhs] at hprod
  have hinv := PowerSeries.mul_inv_cancel ((1 + rescale (1 : ℝ) (exp ℝ)) ^ 2) hd0
  have hrhs_prod :
      (1 + rescale (1 : ℝ) (exp ℝ)) ^ 2 *
        ((2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2 *
          (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹)) =
      (2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2 := by
    calc
      (1 + rescale (1 : ℝ) (exp ℝ)) ^ 2 *
          ((2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2 *
            (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹))
          = ((1 + rescale (1 : ℝ) (exp ℝ)) ^ 2 * (((1 + rescale 1 (exp ℝ)) ^ 2)⁻¹)) *
              ((2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2) := by ring
      _ = (2 : ℝ⟦X⟧) * rescale (8 : ℝ) (exp ℝ) * (1 - rescale (-1) (exp ℝ)) ^ 2 := by
            rw [hinv, one_mul]
  rw [hrhs_prod] at hprod
  have h2 : (2 : ℝ⟦X⟧) = C (2 : ℝ) := (map_ofNat C 2).symm
  have hc3 := congrArg (coeff 3) hprod
  rw [mul_assoc (2 : ℝ⟦X⟧), mul_assoc (2 : ℝ⟦X⟧), h2,
    mul_left_comm (rescale (2 : ℝ) (exp ℝ)), coeff_C_mul, coeff_C_mul] at hc3
  have hli0 : coeff 0 (multiPolylogTupleSeries ℝ [0, 0]) = 0 := by simp
  have hli1 : coeff 1 (multiPolylogTupleSeries ℝ [0, 0]) = 0 := by
    rw [coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_eq_zero_of_lt (by decide : 1 < ([0, 0] : List ℤ).length), map_zero]
  have hli2 : coeff 2 (multiPolylogTupleSeries ℝ [0, 0]) = 1 := by
    rw [coeff_multiPolylogTupleSeries,
      show ([0, 0] : List ℤ) = [0] ++ [0] from rfl, multiPolylogTupleCoeff_concat_succ,
      show Finset.Ico 1 2 = {1} by decide]
    simp only [List.length_singleton, sum_powersetCard_one_one]
    simp
  have hli3 : coeff 3 (multiPolylogTupleSeries ℝ [0, 0]) = 2 := by
    rw [coeff_multiPolylogTupleSeries,
      show ([0, 0] : List ℤ) = [0] ++ [0] from rfl, multiPolylogTupleCoeff_concat_succ,
      show Finset.Ico 1 3 = {1, 2} by decide]
    simp only [List.length_singleton, sum_powersetCard_one_two]
    simp
    norm_num
  have hG0 : constantCoeff (1 - rescale (-1 : ℝ) (exp ℝ)) = 0 := by
    rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
  have hG1 : coeff 1 (1 - rescale (-1 : ℝ) (exp ℝ)) = 1 := by
    rw [map_sub, coeff_one, coeff_rescale, coeff_exp]; norm_num
  have hG2 : coeff 2 (1 - rescale (-1 : ℝ) (exp ℝ)) = -1 / 2 := by
    rw [map_sub, coeff_one, coeff_rescale, coeff_exp]; norm_num
  have hsq0 : coeff 0 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_zero_eq_constantCoeff, hG0, zero_mul]
  have hsq1 : coeff 1 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, hG0]
  have hsq2 : coeff 2 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = 1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, hG0, hG1]
  have hsq3 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = -1 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff, hG0, hG1, hG2]
  have heval : ∀ d : ℝ,
      coeff 3 (rescale d (exp ℝ) * (1 - rescale (-1 : ℝ) (exp ℝ)) ^ 2) = d - 1 := by
    intro d
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hsq0, hsq1, hsq2, hsq3]
    simp [coeff_rescale, coeff_exp]
    ring
  have hsub2 : coeff 2 ((multiPolylogTupleSeries ℝ [0, 0]).subst (1 - rescale (-1) (exp ℝ))) =
      1 := by
    rw [coeff_subst_one_sub_neg_exp_two _ hli0 hli1, hli2]
  have hsub3 : coeff 3 ((multiPolylogTupleSeries ℝ [0, 0]).subst (1 - rescale (-1) (exp ℝ))) =
      1 := by
    have hG : MvPowerSeries.constantCoeff (1 - rescale (-1 : ℝ) (exp ℝ)) = 0 := by
      rwa [← constantCoeff_eq]
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero hG),
      finsum_eq_sum_of_support_subset _ (s := Finset.range 4)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hli0, hli1, hli2, hli3, zero_smul, zero_smul, zero_add, zero_add]
      have hp3 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 3) = 1 := by
        rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [Nat.sub_self, Nat.sub_zero, coeff_zero_eq_constantCoeff, hG0, zero_mul,
          zero_add, hG1, hG2, pow_two, coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [coeff_zero_eq_constantCoeff, hG0, hG1]
      rw [hsq3, hp3]
      simp only [Algebra.smul_def]
      norm_num
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      have hd4 : 4 ≤ d := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd4
      have h0 : coeff 3 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ (4 + m)) = 0 := by
        rw [show 4 + m = 1 + (1 + (1 + (1 + m))) by omega, pow_add, coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_sum := Finset.mem_antidiagonal.mp hp
        cases hp1 : p.1 with
        | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
        | succ a =>
          rw [pow_add, coeff_mul]
          have hzero2 : ∑ q ∈ Finset.antidiagonal p.2,
              coeff q.1 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 1) *
                coeff q.2 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ (1 + (1 + m))) = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hq_sum := Finset.mem_antidiagonal.mp hq
            cases hq1 : q.1 with
            | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
            | succ b =>
              rw [pow_add, coeff_mul]
              have hzero3 : ∑ r ∈ Finset.antidiagonal q.2,
                  coeff r.1 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ 1) *
                    coeff r.2 ((1 - rescale (-1 : ℝ) (exp ℝ)) ^ (1 + m)) = 0 := by
                refine Finset.sum_eq_zero fun r hr ↦ ?_
                have hr_sum := Finset.mem_antidiagonal.mp hr
                cases hr1 : r.1 with
                | zero => rw [pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul]
                | succ c =>
                  have hr2 : r.2 = 0 := by omega
                  rw [hr2, pow_add, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
                    pow_one, coeff_zero_eq_constantCoeff, hG0, zero_mul, mul_zero]
              rw [hzero3, mul_zero]
          rw [hzero2, mul_zero]
      exact hd (by rw [h0, smul_zero])
  have hlhs3 :
      coeff 3
        (rescale (2 : ℝ) (exp ℝ) *
          (((multiPolylogTupleSeries ℝ [0, 0]).subst (1 - rescale (-1) (exp ℝ))) *
            rescale (2 : ℝ) (exp ℝ))) = 5 := by
    rw [← mul_assoc, mul_comm (rescale (2 : ℝ) (exp ℝ)), mul_assoc,
      PowerSeries.exp_mul_exp_eq_exp_add]
    have harg4 : (2 : ℝ) + 2 = 4 := by norm_num
    rw [harg4, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one,
      hli0, hli1, hsub2, hsub3]
    simp [coeff_rescale, coeff_exp]
    norm_num
  rw [hlhs3, heval 8] at hc3
  norm_num at hc3

/-! ### 5. Theorem 4.2 (lines 486–489) -/

/-- Counterexample to the $-mr \log c$ variant of **Theorem 4.2, Eq. 1** (the statement at
line 486 of `arXiv:1512.05293` is mathematically correct with $-m \log c$, whereas replacing
$-m \log c$ by $-mr \log c$ as in the proof typo of Theorem 2.2 fails): for $k = [1, 1]$
($r = 2$), $x = 1$, $a = e$, $b = 1$, $c = e$, $n = 2$, the $-mr \log c$ evaluation differs
from $B_2^{[1,1]}(1; e, 1, e)$ by $4 \ne 0$. -/
theorem erratum_thm4_2_eq1_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      multiPolyBernoulliReal [1, 1] 1 (Real.exp 1) 1 (Real.exp 1) 2 ≠
        ∑ m ∈ Finset.range 3,
          ∑ l ∈ Finset.Icc m 2,
            ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
              (Nat.stirlingSecond l m : ℝ) * ((2 : ℕ).choose l : ℝ) *
              multiPolyBernoulliTwoParamReal [1, 1]
                (-(m : ℝ) * (([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (2 - l) *
              (ascPochhammer ℝ m).eval 1 := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  intro heq
  rw [multiPolyBernoulliReal_eq_sum_ascPochhammer] at heq
  have hdiff :
      (∑ m ∈ Finset.range 3,
        ∑ l ∈ Finset.Icc m 2,
          ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
            (Nat.stirlingSecond l m : ℝ) * ((2 : ℕ).choose l : ℝ) *
            (multiPolyBernoulliTwoParamReal [1, 1] (-(m : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (2 - l) -
              multiPolyBernoulliTwoParamReal [1, 1]
                (-(m : ℝ) * (([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1))
                (Real.exp 1) 1 (2 - l)) *
            (ascPochhammer ℝ m).eval 1) = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
    multiPolyBernoulliTwoParamReal_eq_val, Real.log_one] at hdiff
  have hb1 : multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-1) 1 -
      multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-2) 1 = 1 := by
    rw [multiPolyBernoulliVal_one_one_one_sub]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdiff
  have hm0 : ∑ l ∈ Finset.Icc 0 2,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 0 : ℝ) * ((2 : ℕ).choose l : ℝ) *
        (multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-(0 : ℕ) * 1) (2 - l) -
          multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-(0 : ℕ) * 2 * 1) (2 - l)) *
        (ascPochhammer ℝ 0).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ by simp
  have hm1 : ∑ l ∈ Finset.Icc 1 2,
      ((2 : ℝ) * 1) ^ l * (Nat.stirlingSecond l 1 : ℝ) * ((2 : ℕ).choose l : ℝ) *
        (multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-(1 : ℕ) * 1) (2 - l) -
          multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (-(1 : ℕ) * 2 * 1) (2 - l)) *
        (ascPochhammer ℝ 1).eval 1 = 4 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_one, neg_mul, one_mul, ascPochhammer_one,
      Polynomial.eval_X, Nat.reduceSub, multiPolyBernoulliVal_one_one_zero, sub_self,
      mul_zero, zero_mul, add_zero]
    have hst11 : Nat.stirlingSecond 1 1 = 1 := rfl
    have hch21 : Nat.choose 2 1 = 2 := rfl
    rw [hst11, hch21]
    norm_num
    linarith [hb1]
  simp only [Nat.cast_ofNat] at hdiff
  rw [hm0, hm1] at hdiff
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.choose_self,
    Nat.sub_self, multiPolyBernoulliVal_one_one_zero, sub_self, mul_zero, zero_mul,
    add_zero] at hdiff
  norm_num at hdiff

/-- Counterexample to the second equation of **Theorem 4.2** (`\label{addd}`, line 487 of
`arXiv:1512.05293`), which prints $(x)^{(m)}$ instead of $(x)_m$: at $k = [1]$, $n = 2$,
$x = 1$, $a = e$, $b = 1$, $c = e$, the literal right-hand side exceeds $B_2^{[1]}(1; e, 1, e)$
by $2 \ne 0$. -/
theorem erratum_thm4_2_eq2_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      multiPolyBernoulliReal [1] 1 (Real.exp 1) 1 (Real.exp 1) 2 ≠
        ∑ m ∈ Finset.range 3,
          ∑ l ∈ Finset.Icc m 2,
            ((([1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
              (Nat.stirlingSecond l m : ℝ) * ((2 : ℕ).choose l : ℝ) *
              multiPolyBernoulliTwoParamReal [1] 0 (Real.exp 1) 1 (2 - l) *
              (ascPochhammer ℝ m).eval 1 := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  intro heq
  rw [multiPolyBernoulliReal_eq_sum_descPochhammer] at heq
  have hdiff :
      (∑ m ∈ Finset.range 3,
        ∑ l ∈ Finset.Icc m 2,
          ((([1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) ^ l *
            (Nat.stirlingSecond l m : ℝ) * ((2 : ℕ).choose l : ℝ) *
            multiPolyBernoulliTwoParamReal [1] 0 (Real.exp 1) 1 (2 - l) *
            ((ascPochhammer ℝ m).eval 1 - (descPochhammer ℝ m).eval 1)) = 0 := by
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [List.length_singleton, Nat.cast_one, Real.log_exp, mul_one, one_pow,
    multiPolyBernoulliTwoParamReal_eq_val, Real.log_one] at hdiff
  have hb0 : multiPolyBernoulliVal ℝ [1] 1 0 1 0 0 = 1 := by
    have h1 := congrArg (coeff 1) (mul_multiPolyBernoulliSeries ℝ [1]
      (by norm_num : (1 : ℝ) + 0 ≠ 0) 1 0)
    simp only [List.length_singleton, pow_one, add_zero, Nat.cast_one, mul_zero,
      rescale_zero_exp, mul_one] at h1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one] at h1
    have hd0 : coeff 0 (1 - rescale (-1 : ℝ) (exp ℝ)) = 0 := by
      simp [coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp]
    have hd1 : coeff 1 (1 - rescale (-1 : ℝ) (exp ℝ)) = 1 := by
      simp [coeff_one, coeff_rescale, coeff_exp]
    rw [hd0, hd1, coeff_subst_one_sub_neg_exp_one, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_singleton] at h1
    simp only [one_ne_zero, ↓reduceIte] at h1
    norm_num at h1
    exact h1
  have hp0 : (ascPochhammer ℝ 0).eval 1 - (descPochhammer ℝ 0).eval 1 = 0 := by simp
  have hp1 : (ascPochhammer ℝ 1).eval 1 - (descPochhammer ℝ 1).eval 1 = 0 := by simp
  have hp2 : (ascPochhammer ℝ 2).eval 1 - (descPochhammer ℝ 2).eval 1 = 2 := by
    rw [ascPochhammer_succ_right, ascPochhammer_one, descPochhammer_succ_right,
      descPochhammer_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdiff
  simp only [hp0, hp1, hp2, mul_zero, Finset.sum_const_zero, zero_add,
    Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.choose_self,
    Nat.cast_one, Nat.sub_self, hb0] at hdiff
  norm_num at hdiff

/-- Counterexample to the fourth equation of **Theorem 4.2** (`\label{addd}`, line 489 of
`arXiv:1512.05293`), which evaluates $B_{n-m}^{(k)}(j; a, b)$ instead of
$B_{n-m}^{(k)}(j / r; a, b)$: for $k = [1, 1]$ ($r = 2$), $s = 1$, $\lambda = -1$, $x = 0$,
$a = e$, $b = 1$, $c = e$, $n = 1$, the literal right-hand side exceeds
$B_1^{[1,1]}(0; e, 1, e)$ by $1/4 \ne 0$. -/
theorem erratum_thm4_2_eq4_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      (-1 : ℝ) ≠ 1 ∧
      multiPolyBernoulliReal [1, 1] 0 (Real.exp 1) 1 (Real.exp 1) 1 ≠
        ((1 - (-1 : ℝ)) ^ 1)⁻¹ *
          ∑ m ∈ Finset.range 2,
            ((1 : ℕ).choose m : ℝ) *
              ∑ j ∈ Finset.range 2,
                ((1 : ℕ).choose j : ℝ) * (-(-1 : ℝ)) ^ (1 - j) *
                  multiPolyBernoulliTwoParamReal [1, 1] (j : ℝ) (Real.exp 1) 1 (1 - m) *
                  frobeniusEulerVal ℝ 1 (-1)
                    ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1) * 0) m := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, by norm_num, ?_⟩
  intro heq
  rw [multiPolyBernoulliReal_eq_sum_frobeniusEuler [1, 1] (List.cons_ne_nil _ _)
    0 (Real.exp 1) 1 (Real.exp 1) (by norm_num : (-1 : ℝ) ≠ 1) 1 1] at heq
  have hdiff :
      (((1 - (-1 : ℝ)) ^ 1)⁻¹ *
        ∑ m ∈ Finset.range 2,
          ((1 : ℕ).choose m : ℝ) *
            ∑ j ∈ Finset.range 2,
              ((1 : ℕ).choose j : ℝ) * (-(-1 : ℝ)) ^ (1 - j) *
                (multiPolyBernoulliTwoParamReal [1, 1] (j : ℝ) (Real.exp 1) 1 (1 - m) -
                  multiPolyBernoulliTwoParamReal [1, 1]
                    ((j : ℝ) / (([1, 1] : List ℤ).length : ℝ)) (Real.exp 1) 1 (1 - m)) *
                frobeniusEulerVal ℝ 1 (-1)
                  ((([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1) * 0) m) = 0 := by
    rw [eq_comm, ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib] at heq
    refine Eq.trans ?_ heq
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
    mul_zero, multiPolyBernoulliTwoParamReal_eq_val, Real.log_one] at hdiff
  have hf0 : frobeniusEulerVal ℝ 1 (-1) 0 0 = 1 := by
    rw [frobeniusEulerVal_def, frobeniusEulerSeries_def, rescale_zero_exp, mul_one, pow_one,
      coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C,
      PowerSeries.constantCoeff_inv, map_sub, constantCoeff_exp, constantCoeff_C]
    norm_num
  have hb1 : multiPolyBernoulliVal ℝ [1, 1] 1 0 1 1 1 -
      multiPolyBernoulliVal ℝ [1, 1] 1 0 1 (1 / 2) 1 = 1 / 2 := by
    rw [multiPolyBernoulliVal_one_one_one_sub]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hdiff
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Nat.reduceSub, zero_div, sub_self, mul_zero, zero_mul, one_mul, mul_one,
    zero_add, multiPolyBernoulliVal_one_one_zero, hf0, Nat.choose_zero_right,
    Nat.choose_self] at hdiff
  norm_num at hdiff
  linarith [hb1]

/-! ### 6. Theorem 4.3 (`\label{thm40}`, line 500) -/

/-- Counterexample to the literal statement of **Theorem 4.3** (`\label{thm40}`, line 500 of
`arXiv:1512.05293`), which prints $(r x - j \ln a - (j + 1) \ln b)^n$ instead of
$(r x \ln c - j \ln a - (j + r) \ln b)^n$: for $k = [1, 1]$ ($r = 2$), $n = 1$, $x = 1$,
$a = 1$, $b = e$, $c = 1$, the literal infinite series over $m_2 \ge 2$ converges (`HasSum`)
to $1$, whereas $B_1^{[1,1]}(1; 1, e, 1) = -1/2 \ne 1$. -/
theorem erratum_thm4_3_counterexample :
    let term : ℕ → ℝ := fun m₂ ↦
      if m₂ < 2 then 0
      else
        (∑ m₁ ∈ Finset.Ico 1 m₂, ((m₁ : ℝ) * (m₂ : ℝ))⁻¹) *
          ∑ j ∈ Finset.range (m₂ - 2 + 1),
            (-1 : ℝ) ^ j * ((m₂ - 2).choose j : ℝ) *
              ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1
    0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) * Real.exp 1 ≠ 1 ∧
      HasSum term 1 ∧
      multiPolyBernoulliReal [1, 1] 1 1 (Real.exp 1) 1 1 ≠ 1 := by
  refine ⟨zero_lt_one, Real.exp_pos 1, zero_lt_one, ?_, ?_, ?_⟩
  · rw [one_mul]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)
  · have hvanish : ∀ m₂ ∉ Finset.range 4,
        (if m₂ < 2 then (0 : ℝ)
        else
          (∑ m₁ ∈ Finset.Ico 1 m₂, ((m₁ : ℝ) * (m₂ : ℝ))⁻¹) *
            ∑ j ∈ Finset.range (m₂ - 2 + 1),
              (-1 : ℝ) ^ j * ((m₂ - 2).choose j : ℝ) *
                ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                  ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1) = 0 := by
      intro m₂ hm₂
      rw [Finset.mem_range] at hm₂
      have hm2_ge : 4 ≤ m₂ := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      suffices hinner :
          (∑ j ∈ Finset.range (m₂ - 2 + 1),
            (-1 : ℝ) ^ j * ((m₂ - 2).choose j : ℝ) *
              ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1) = 0 by
        rw [hinner, mul_zero]
      set M : ℕ := m₂ - 2
      have hM : 2 ≤ M := by omega
      have hlin : ∀ j : ℕ,
          (-1 : ℝ) ^ j * (M.choose j : ℝ) *
            ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
              ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1 =
          (-1 : ℝ) ^ j * (M.choose j : ℝ) -
            (-1 : ℝ) ^ j * ((M.choose j * j : ℕ) : ℝ) := by
        intro j
        simp only [Real.log_one, Real.log_exp, pow_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hlin, Finset.sum_sub_distrib]
      have h0 : (∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (M.choose j : ℝ)) = 0 := by
        have hbin := add_pow (-1 : ℝ) (1 : ℝ) M
        simpa [zero_pow (by omega : M ≠ 0)] using hbin.symm
      have h1 : (∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * ((M.choose j * j : ℕ) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ', Nat.mul_zero, Nat.cast_zero, mul_zero, add_zero]
        have hterm : ∀ i ∈ Finset.range M,
            (-1 : ℝ) ^ (i + 1) * ((M.choose (i + 1) * (i + 1) : ℕ) : ℝ) =
            -(M : ℝ) * ((-1 : ℝ) ^ i * ((M - 1).choose i : ℝ)) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hch : M.choose (i + 1) * (i + 1) = M * (M - 1).choose i := by
            have := Nat.add_one_mul_choose_eq (M - 1) i
            rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at this
            linarith
          rw [hch, Nat.cast_mul, pow_succ]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hbin := add_pow (-1 : ℝ) (1 : ℝ) (M - 1)
        have hbin' : (∑ i ∈ Finset.range (M - 1 + 1), (-1 : ℝ) ^ i * ((M - 1).choose i : ℝ)) =
            0 := by
          simpa [zero_pow (by omega : M - 1 ≠ 0)] using hbin.symm
        have hsum0 : (∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * ((M - 1).choose i : ℝ)) = 0 := by
          rwa [show M = M - 1 + 1 by omega]
        rw [hsum0, mul_zero]
      rw [h0, h1, sub_self]
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hvanish
    have hval :
        (∑ b ∈ Finset.range 4,
          if b < 2 then 0
          else
            (∑ m₁ ∈ Finset.Ico 1 b, ((m₁ : ℝ) * (b : ℕ))⁻¹) *
              ∑ j ∈ Finset.range (b - 2 + 1),
                (-1 : ℝ) ^ j * ((b - 2).choose j : ℝ) *
                  ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                    ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, Nat.cast_ofNat]
      have ht2 :
          (∑ m₁ ∈ Finset.Ico (1 : ℕ) 2, ((m₁ : ℝ) * (2 : ℝ))⁻¹) *
            ∑ j ∈ Finset.range (2 - 2 + 1),
              (-1 : ℝ) ^ j * ((2 - 2).choose j : ℝ) *
                ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                  ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1 = 1 / 2 := by
        rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
        simp [Real.log_one, Real.log_exp]
        norm_num
      have ht3 :
          (∑ m₁ ∈ Finset.Ico (1 : ℕ) 3, ((m₁ : ℝ) * (3 : ℝ))⁻¹) *
            ∑ j ∈ Finset.range (3 - 2 + 1),
              (-1 : ℝ) ^ j * ((3 - 2).choose j : ℝ) *
                ((2 : ℝ) * 1 - (j : ℝ) * Real.log 1 -
                  ((j + 1 : ℕ) : ℝ) * Real.log (Real.exp 1)) ^ 1 = 1 / 2 := by
        rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        simp only [Nat.reduceSub, Finset.sum_range_succ, Real.log_one, Real.log_exp]
        norm_num
      rw [ht2, ht3]
      norm_num
    rwa [hval] at hs
  · simp only [multiPolyBernoulliReal_def, Real.log_one, Real.log_exp,
      multiPolyBernoulliVal_one_one_alt_one]
    norm_num

/-! ### 7. Theorems 4.4 (`\label{thm41}`) & 4.6 (`\label{thm43}`) -/

/-- Counterexample to the literal statement of **Theorem 4.4** (`\label{thm41}`,
`\eqref{eqnnew1}`, line 529 of `arXiv:1512.05293`), which omits the factor $r$ in
$(r \ln c)^{n - i}$: for $k = [1, 1]$ ($r = 2$), $n = 1$, $x = 1$, $a = e$, $b = 1$, $c = e$,
$B_1^{[1,1]}(1; e, 1, e)$ exceeds the literal right-hand side by $1/2 \ne 0$. -/
theorem erratum_thm4_4_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      multiPolyBernoulliReal [1, 1] 1 (Real.exp 1) 1 (Real.exp 1) 1 ≠
        ∑ i ∈ Finset.range 2,
          ((1 : ℕ).choose i : ℝ) * (Real.log (Real.exp 1)) ^ (1 - i) *
            multiPolyBernoulliTwoParamReal [1, 1] 0 (Real.exp 1) 1 i * (1 : ℝ) ^ (1 - i) := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  rw [multiPolyBernoulliReal_eq_sum_binomial, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
    multiPolyBernoulliTwoParamReal_eq_val, Real.log_one, multiPolyBernoulliVal_one_one_zero]
  norm_num

/-- Counterexample to the literal statement of **Theorem 4.6** (`\label{thm43}`,
`\eqref{eqnnew3}`, line 571 of `arXiv:1512.05293`), which omits the factor $r$ in
$(n + 1)(r \ln c)$: for $k = [1, 1]$ ($r = 2$), $n = 0$, $x = 0$, $a = e$, $b = 1$, $c = e$,
$\frac{d}{dx} B_1^{[1,1]}(x; e, 1, e)\big|_{x=0} = 1$, whereas the literal right-hand side is
$1 \cdot \ln e \cdot B_0^{[1,1]}(0; e, 1, e) = 1/2 \ne 1$. -/
theorem erratum_thm4_6_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      deriv (fun t : ℝ ↦ multiPolyBernoulliReal [1, 1] t (Real.exp 1) 1 (Real.exp 1) 1) 0 ≠
        ((0 + 1 : ℕ) : ℝ) * Real.log (Real.exp 1) *
          multiPolyBernoulliReal [1, 1] 0 (Real.exp 1) 1 (Real.exp 1) 0 := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2, ?_⟩
  have hfn : (fun t : ℝ ↦ multiPolyBernoulliReal [1, 1] t (Real.exp 1) 1 (Real.exp 1) 1) =
      fun t : ℝ ↦ t + multiPolyBernoulliVal ℝ [1, 1] 1 0 1 0 1 := by
    ext t
    rw [multiPolyBernoulliReal_eq_sum_binomial, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_exp,
      multiPolyBernoulliTwoParamReal_eq_val, Real.log_one, multiPolyBernoulliVal_one_one_zero]
    norm_num
  have hderiv : deriv (fun t : ℝ ↦ t + multiPolyBernoulliVal ℝ [1, 1] 1 0 1 0 1) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).add_const _).deriv
  rw [hfn, hderiv]
  simp only [multiPolyBernoulliReal_def, Real.log_exp, Real.log_one,
    multiPolyBernoulliVal_one_one_zero]
  norm_num

/-! ### 8. Theorems 2.6 (`\label{add6}`), 3.3 (`\label{thm555}`), & 4.5 (`\label{thm42}`) -/

/-- Counterexample to the displayed coefficient formula of **Theorem 2.6** (`\label{add6}`,
lines 266–267 and 272 of `arXiv:1512.05293`): for valid parameters $a = e, b = 1$ ($a, b > 0$,
$ab \ne 1$) and $n = \nu = 0$, the inner series $\sum_{j=0}^\infty (\pm j \log(ab))^{n - \nu}$
has every term equal to $1$ and is therefore not `Summable`. -/
theorem erratum_thm2_6_not_summable :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      ¬ Summable (fun j : ℕ ↦ (-(j : ℝ) * Real.log (Real.exp 1 * 1)) ^ (0 : ℕ)) ∧
      ¬ Summable (fun j : ℕ ↦ ((j : ℝ) * Real.log (Real.exp 1 * 1)) ^ (0 : ℕ)) := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.2, ?_, ?_⟩
  · intro hsum
    have hlim := hsum.tendsto_cofinite_zero
    simp only [pow_zero] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)
  · intro hsum
    have hlim := hsum.tendsto_cofinite_zero
    simp only [pow_zero] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim tendsto_const_nhds)

private lemma symmMultiPolyEulerReal_one_zero_zero_one_zero :
    symmMultiPolyEulerReal 1 0 0 (Real.exp 1) 1 (Real.exp 1) 1 0 = 1 := by
  rw [symmMultiPolyEulerReal_def, symmMultiPolyEulerVal_def,
    Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton]
  have hmult : Nat.multinomial Finset.univ (0 : Fin 2 → ℕ) = 1 := by
    simp [Nat.multinomial]
  have hidx : symmMultiPolyEulerIndex 1 (0 : Fin 2 → ℕ) = [0] := by
    ext i
    simp [symmMultiPolyEulerIndex_def]
  have heul : multiPolyEulerVal ℝ [0] 1 0 1 0 1 = 1 := by
    have hd0 : coeff 0 (rescale (-1 : ℝ) (exp ℝ) + 1) = 2 := by
      rw [map_add, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp, map_one]
      norm_num
    have hmul0 := congrArg (coeff 0) (mul_multiPolyEulerSeries ℝ [0] 1 0 1 0)
    simp only [List.length_singleton, pow_one, add_zero, mul_one, Nat.cast_one,
      rescale_zero_exp] at hmul0
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hd0,
      show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm,
      mul_assoc (C (2 : ℝ)), coeff_C_mul, coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_subst_one_sub_neg_exp_zero, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (0 : ℤ) []),
      map_zero, zero_mul, mul_zero] at hmul0
    have hc0 : coeff 0 (multiPolyEulerSeries ℝ [0] 1 0 1 0) = 0 := by linarith
    have hmul1 := congrArg (coeff 1) (mul_multiPolyEulerSeries ℝ [0] 1 0 1 0)
    simp only [List.length_singleton, pow_one, add_zero, mul_one, Nat.cast_one,
      rescale_zero_exp] at hmul1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one, hd0, hc0,
      show (2 : ℝ⟦X⟧) = C (2 : ℝ) from (map_ofNat C 2).symm,
      mul_assoc (C (2 : ℝ)), coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one,
      coeff_subst_one_sub_neg_exp_zero, coeff_subst_one_sub_neg_exp_one,
      coeff_multiPolylogTupleSeries, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_zero_of_ne_nil (List.cons_ne_nil (0 : ℤ) []),
      multiPolylogTupleCoeff_singleton] at hmul1
    simp only [Nat.sub_self, Nat.sub_zero, one_ne_zero, ↓reduceIte, zpow_zero,
      inv_one, map_zero, map_one, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp,
      mul_zero, mul_one] at hmul1
    rw [multiPolyEulerVal_def, Nat.factorial_one, Nat.cast_one, one_mul]
    linarith
  simp only [Real.log_exp, Real.log_one, hmult, Nat.cast_one, one_mul, hidx, add_zero, pow_one,
    div_one, Pi.zero_apply, pow_zero, mul_one, heul]

private lemma factorial_le_prod_range_add (m c : ℕ) (hc : 1 ≤ c) :
    m.factorial ≤ (Finset.range m).prod fun i ↦ c + i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, mul_comm (m + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Counterexample to the literal statement of **Theorem 3.3** (`\label{thm555}`,
lines 461–470 of `arXiv:1512.05293`): for $r = 2$ ($s = 1$), $n = 1, m = 0, x = 0, y = 0,
a = e, b = 1, c = e$, $\mathcal{D}_1^{(0)}(0, 0; e, 1, e) = 1$, whereas the $p = 0, j = 0$
series $\sum_{q=0}^\infty \sum_{k=0}^1 (-1)^{k+q} \binom{1}{k}
\frac{\prod_{i=0}^{q-2}(q+1+i)}{(q-1)!} F_q^0$ simplifies to
$\sum_{q=0}^\infty (-1)^q \frac{\prod_{i=0}^{q-2}(q+1+i)}{(q-1)!}$ and is not `Summable`. -/
theorem erratum_thm3_3_counterexample :
    0 < Real.exp 1 ∧ 0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ Real.exp 1 * (1 : ℝ) ≠ 1 ∧
      symmMultiPolyEulerReal 1 0 0 (Real.exp 1) 1 (Real.exp 1) 1 0 = 1 ∧
      ¬ Summable (fun q : ℕ ↦
        ∑ k ∈ Finset.range 2,
          (((1 : ℕ).choose k : ℝ) * (-1 : ℝ) ^ (k + q) *
            (((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
              ((q - 1).factorial : ℝ)) *
            ((0 : ℕ).factorial : ℝ) * (Nat.stirlingSecond 0 0 : ℝ) *
            ((((1 : ℝ) * 0 * Real.log (Real.exp 1) +
              ((q - k : ℤ) : ℝ) * Real.log 1 +
              ((q - k + 1 : ℤ) : ℝ) * Real.log (Real.exp 1)) /
              (Real.log (Real.exp 1) + Real.log 1)) ^ 1))) := by
  refine ⟨validParams_exp_one_exp.1, validParams_exp_one_exp.2.1,
    validParams_exp_one_exp.2.2.1, validParams_exp_one_exp.2.2.2,
    symmMultiPolyEulerReal_one_zero_zero_one_zero, ?_⟩
  intro hsum
  have hlim := hsum.tendsto_cofinite_zero
  have hge : ∀ᶠ q : ℕ in Filter.cofinite,
      (1 : ℝ) ≤ ‖∑ k ∈ Finset.range 2,
        (((1 : ℕ).choose k : ℝ) * (-1 : ℝ) ^ (k + q) *
          (((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
            ((q - 1).factorial : ℝ)) *
          ((0 : ℕ).factorial : ℝ) * (Nat.stirlingSecond 0 0 : ℝ) *
          ((((1 : ℝ) * 0 * Real.log (Real.exp 1) +
            ((q - k : ℤ) : ℝ) * Real.log 1 +
            ((q - k + 1 : ℤ) : ℝ) * Real.log (Real.exp 1)) /
            (Real.log (Real.exp 1) + Real.log 1)) ^ 1))‖ := by
    rw [Filter.eventually_cofinite]
    refine Set.Finite.subset (Set.finite_Iio 2) fun q hq ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iio] at hq ⊢
    by_contra hq2
    have hq_ge2 : 2 ≤ q := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hq
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.factorial_zero,
      Nat.stirlingSecond_zero, Real.log_exp, Real.log_one, mul_zero, zero_add, add_zero,
      div_one, pow_one, one_mul, mul_one] at hq
    push_cast at hq
    rw [sub_zero] at hq
    have hlin :
        (-1 : ℝ) ^ q *
            (((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
              ((q - 1).factorial : ℝ)) * ((q : ℝ) + 1) +
          (-1 : ℝ) ^ (1 + q) *
            (((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
              ((q - 1).factorial : ℝ)) * ((q : ℝ) - 1 + 1) =
        (-1 : ℝ) ^ q *
          (((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
            ((q - 1).factorial : ℝ)) := by
      rw [pow_add, pow_one]; ring
    rw [hlin, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hq
    have hprod_ge : ((q - 1).factorial : ℝ) ≤
        (Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ) := by
      have hnat : (q - 1).factorial ≤ (Finset.range (q - 1)).prod fun i ↦ q + 1 + i :=
        factorial_le_prod_range_add (q - 1) (q + 1) (by omega)
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < ((q - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hrat_ge : (1 : ℝ) ≤
        ((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
          ((q - 1).factorial : ℝ) :=
      (one_le_div hfac_pos).mpr hprod_ge
    have habs_ge : (1 : ℝ) ≤
        |((Finset.range (q - 1)).prod fun i ↦ (q + 1 + i : ℝ)) /
          ((q - 1).factorial : ℝ)| :=
      le_trans hrat_ge (le_abs_self _)
    linarith
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm hge
  norm_num at h10

/-- Counterexample to the literal statement of **Theorem 4.5** (`\label{thm42}`,
`\eqref{eqnnew2}`, line 553 of `arXiv:1512.05293`), which places an extraneous factor $r$ in
$\frac{x \ln c - r \ln b}{\ln a + \ln b}$: for $k = [1, 1]$ ($r = 2$), $n = 1$, $x = 0$,
$a = 1$, $b = e$, $c = e$, $B_1^{[1,1]}(0; 1, e, e) = -1/2$, whereas the literal right-hand
side evaluates at $-2$ and equals $-3/2 \ne -1/2$. -/
theorem erratum_thm4_5_counterexample :
    0 < (1 : ℝ) ∧ 0 < Real.exp 1 ∧ 0 < Real.exp 1 ∧ (1 : ℝ) * Real.exp 1 ≠ 1 ∧
      multiPolyBernoulliReal [1, 1] 0 1 (Real.exp 1) (Real.exp 1) 1 ≠
        (Real.log 1 + Real.log (Real.exp 1)) ^ 1 *
          multiPolyBernoulliReal [1, 1]
            (((0 : ℝ) * Real.log (Real.exp 1) -
              (([1, 1] : List ℤ).length : ℝ) * Real.log (Real.exp 1)) /
              (Real.log 1 + Real.log (Real.exp 1)))
            (Real.exp 1) 1 (Real.exp 1) 1 := by
  refine ⟨zero_lt_one, Real.exp_pos 1, Real.exp_pos 1, ?_, ?_⟩
  · rw [one_mul]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)
  · rw [@multiPolyBernoulliReal_eq_rescale_shift [1, 1] 1 (Real.exp 1) zero_lt_one
      (Real.exp_pos 1) (by rw [one_mul]; exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one))
      0 (Real.exp 1) 1]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Real.log_one,
      Real.log_exp, zero_mul, zero_sub, one_pow, one_mul, multiPolyBernoulliReal_def]
    have hdiff := multiPolyBernoulliVal_one_one_one_sub (-1) (-2)
    intro heq
    linarith

end Papers.arxiv_1512_05293
