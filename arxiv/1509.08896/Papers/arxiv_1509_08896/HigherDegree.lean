/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_08896.Defs
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Higher-degree rank and the Bogdanov–Viola Lemma (Section 6)

This module formalizes the Bogdanov–Viola Lemma (Lemma 24 of Bogdanov–Viola) cited in Section 6
of Holden Lee, *"Quadratic polynomials of small modulus cannot represent OR"* (`arXiv:1509.08896`),
unconditionally under standard Lean axioms:

* `totalDegree_shift_sub_le`: for any multivariate polynomial `P` of total degree `≤ d` (`d ≥ 1`)
  and any shift `y`, the discrete derivative `x ↦ P(x + y) - P(x)` is a polynomial of total degree
  at most `d - 1`.
* `bogdanov_viola_lemma24` (**Bogdanov–Viola Lemma 24**, `or_poly.tex:634-640`): for any prime
  field `ZMod p`, `δ, σ ∈ (0, 1]`, and polynomial `P : MvPolynomial (Fin n) (ZMod p)` of total
  degree `≤ d`, if `‖𝔼_{x ∈ (ZMod p)^n} e_p(P(x))‖ ≥ δ`, then there exists a function
  `P̃ : (Fin n → ZMod p) → ZMod p` agreeing with `P` on at least a `1 - σ` fraction of inputs with
  `degreeRank (d - 1) P̃ ≤ ⌈p² / (4 δ² σ)⌉`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators

/-! ### 1. Discrete derivative reduces polynomial total degree by `1` -/

/-- The shift-difference polynomial `Δ_y P(X) = P(X + y) - P(X)`. -/
@[expose] noncomputable def shiftDiffPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (y : Fin n → R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (y i)) P - P

theorem eval_shiftDiffPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (y x : Fin n → R) :
    MvPolynomial.eval x (shiftDiffPoly P y) =
      MvPolynomial.eval (x + y) P - MvPolynomial.eval x P := by
  unfold shiftDiffPoly
  rw [map_sub]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, map_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply, hp]

private lemma totalDegree_sum_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_prod_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Expanding `(X + C y)^s - X^s` has total degree at most `s.sum (fun _ k => k) - 1`. -/
private lemma totalDegree_monomial_shift_sub_le {R : Type*} [CommRing R] {n : ℕ}
    (s : Fin n →₀ ℕ) (c : R) (y : Fin n → R) :
    (shiftDiffPoly (MvPolynomial.monomial s c) y).totalDegree ≤
      (s.sum fun _ k => k) - 1 := by
  induction s using Finsupp.induction with
  | zero =>
    have hconst : MvPolynomial.monomial (0 : Fin n →₀ ℕ) c = MvPolynomial.C c :=
      MvPolynomial.C_apply.symm
    simp [shiftDiffPoly, hconst]
  | single_add i k s hi hk ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single i k + s) c =
        MvPolynomial.X i ^ k * MvPolynomial.monomial s c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsum : ((Finsupp.single i k + s).sum fun _ m => m) =
        k + (s.sum fun _ m => m) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [hmon, hsum]
    set A : MvPolynomial (Fin n) R := MvPolynomial.X i ^ k
    set A' : MvPolynomial (Fin n) R := (MvPolynomial.X i + MvPolynomial.C (y i)) ^ k
    set B : MvPolynomial (Fin n) R := MvPolynomial.monomial s c
    set B' : MvPolynomial (Fin n) R :=
      MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (y j)) B
    have hsplit : shiftDiffPoly (A * B) y = (A' - A) * B' + A * shiftDiffPoly B y := by
      unfold shiftDiffPoly
      rw [map_mul]
      have hA' : MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (y j)) A = A' := by
        simp [A, A']
      rw [hA']
      ring
    rw [hsplit]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · -- Bound `totalDegree ((A' - A) * B') ≤ (k - 1) + deg(s) = k + deg(s) - 1` (since `k ≥ 1`).
      have hA_diff : (A' - A).totalDegree ≤ k - 1 := by
        have hbinom : A' = ∑ j ∈ Finset.range (k + 1),
            MvPolynomial.X i ^ j * MvPolynomial.C (y i) ^ (k - j) *
              (k.choose j : MvPolynomial (Fin n) R) := by
          simpa [A'] using add_pow (MvPolynomial.X i) (MvPolynomial.C (y i)) k
        have hsub : A' - A = ∑ j ∈ Finset.range k,
            MvPolynomial.X i ^ j * MvPolynomial.C (y i) ^ (k - j) *
              (k.choose j : MvPolynomial (Fin n) R) := by
          rw [hbinom, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
            Nat.cast_one, mul_one]
          simp [A]
        rw [hsub]
        have hsum_deg := totalDegree_sum_le (Finset.range k)
          (fun j => MvPolynomial.X i ^ j * MvPolynomial.C (y i) ^ (k - j) *
            (k.choose j : MvPolynomial (Fin n) R))
        refine hsum_deg.trans (Finset.sup_le fun j hj => ?_)
        have hjlt : j < k := Finset.mem_range.mp hj
        have h1 : (MvPolynomial.X i ^ j * MvPolynomial.C (y i) ^ (k - j) *
            (k.choose j : MvPolynomial (Fin n) R)).totalDegree ≤
            (MvPolynomial.X i ^ j : MvPolynomial (Fin n) R).totalDegree +
              (MvPolynomial.C (y i) ^ (k - j) : MvPolynomial (Fin n) R).totalDegree +
              ((k.choose j : MvPolynomial (Fin n) R)).totalDegree := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          exact Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
        have hX : (MvPolynomial.X i ^ j : MvPolynomial (Fin n) R).totalDegree ≤ j := by
          rw [MvPolynomial.X_pow_eq_monomial]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        have hC : (MvPolynomial.C (y i) ^ (k - j) : MvPolynomial (Fin n) R).totalDegree = 0 := by
          rw [← map_pow, MvPolynomial.totalDegree_C]
        have hN : ((k.choose j : MvPolynomial (Fin n) R)).totalDegree = 0 := by
          rw [← map_natCast MvPolynomial.C, MvPolynomial.totalDegree_C]
        omega
      have hB'_deg : B'.totalDegree ≤ s.sum fun _ m => m := by
        have hBmon : B = MvPolynomial.C c * ∏ j ∈ s.support, MvPolynomial.X j ^ (s j) := by
          rw [show B = MvPolynomial.monomial s c from rfl, MvPolynomial.monomial_eq, Finsupp.prod]
        have hB'_eq : B' = MvPolynomial.C c * ∏ j ∈ s.support,
            (MvPolynomial.X j + MvPolynomial.C (y j)) ^ (s j) := by
          rw [show B' = MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (y j)) B
            from rfl, hBmon, map_mul, MvPolynomial.aeval_C, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun j _ => by rw [map_pow, MvPolynomial.aeval_X]
        rw [hB'_eq]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (totalDegree_prod_le _ _).trans ?_
        rw [Finsupp.sum]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hlin : (MvPolynomial.X j + MvPolynomial.C (y j) :
            MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [show (MvPolynomial.X j : MvPolynomial (Fin n) R) = MvPolynomial.X j ^ 1 by simp,
              MvPolynomial.X_pow_eq_monomial]
            exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          · simp
        exact le_trans (Nat.mul_le_mul_left _ hlin) (by omega)
      have hmul := (MvPolynomial.totalDegree_mul (A' - A) B').trans (Nat.add_le_add hA_diff hB'_deg)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      omega
    · -- Bound `totalDegree (A * shiftDiffPoly B y) ≤ k + (deg(s) - 1)`.
      by_cases hs0 : (s.sum fun _ m => m) = 0
      · have hs_eq : s = 0 := by
          ext j
          have hle : s j ≤ s.sum fun _ m => m := by
            by_cases hj : j ∈ s.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            · simp [Finsupp.notMem_support_iff.mp hj]
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        have hB0 : shiftDiffPoly B y = 0 := by
          have hconst : B = MvPolynomial.C c := by
            rw [show B = MvPolynomial.monomial 0 c by simp [B, hs_eq], MvPolynomial.C_apply]
          simp [shiftDiffPoly, hconst]
        simp [hB0]
      · have hA_deg : A.totalDegree ≤ k := by
          rw [show A = MvPolynomial.X i ^ k from rfl, MvPolynomial.X_pow_eq_monomial]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        have hmul := (MvPolynomial.totalDegree_mul A (shiftDiffPoly B y)).trans
          (Nat.add_le_add hA_deg ih)
        omega

/-- For any multivariate polynomial `P` over a commutative ring `R`, the discrete derivative
`shiftDiffPoly P y` has total degree at most `P.totalDegree - 1`. -/
theorem totalDegree_shiftDiffPoly_le {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (y : Fin n → R) :
    (shiftDiffPoly P y).totalDegree ≤ P.totalDegree - 1 := by
  have hP : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) :=
    (MvPolynomial.as_sum P)
  have hdiff : shiftDiffPoly P y = ∑ s ∈ P.support,
      shiftDiffPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    conv_lhs => rw [hP]
    simp only [shiftDiffPoly, map_sum, Finset.sum_sub_distrib]
  rw [hdiff]
  have hsum_deg := totalDegree_sum_le P.support
    (fun s => shiftDiffPoly (MvPolynomial.monomial s (P.coeff s)) y)
  refine hsum_deg.trans (Finset.sup_le fun s hs => ?_)
  refine (totalDegree_monomial_shift_sub_le s (P.coeff s) y).trans ?_
  have hle : (s.sum fun _ k => k) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hs
  exact Nat.sub_le_sub_right hle 1

/-! ### 2. Separation of distinct values of `ZMod.stdAddChar` -/

/-- For any nonzero `a : ZMod m` (`m ≥ 2`), `‖1 - ZMod.stdAddChar a‖ ≥ 4 / m`. -/
private lemma norm_one_sub_stdAddChar_ge {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    4 / (m : ℝ) ≤ ‖(1 : ℂ) - ZMod.stdAddChar a‖ := by
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by have := NeZero.ne m; omega
    subst hm1
    exact ha (Subsingleton.elim a 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have haval_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have haval_lt : a.val < m := ZMod.val_lt a
  set θ : ℝ := Real.pi * (a.val : ℝ) / (m : ℝ)
  have hexp : ZMod.stdAddChar a = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [← ZMod.natCast_zmod_val a, show ((a.val : ℕ) : ZMod m) = ((a.val : ℤ) : ZMod m) by simp,
      ZMod.stdAddChar_coe]
    congr 1; simp only [θ]; push_cast; ring
  have hfact : (1 : ℂ) - ZMod.stdAddChar a =
      Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
    rw [hexp, Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
    rw [h1, hneg]
    linear_combination -h2 +
      (Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I))) *
        Complex.I_sq
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- `θ ∈ [π / m, π - π / m]`, so `sin θ ≥ sin (π / m) ≥ (2 / π) * (π / m) = 2 / m` (for `m ≥ 2`).
  have hθ_lo : Real.pi / (m : ℝ) ≤ θ := by
    simp only [θ]
    have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast haval_pos
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
  have hθ_hi : θ ≤ Real.pi - Real.pi / (m : ℝ) := by
    simp only [θ]
    have h1 : (a.val : ℝ) ≤ (m : ℝ) - 1 := by
      have : a.val + 1 ≤ m := haval_lt
      have : (a.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    calc
      Real.pi * (a.val : ℝ) / (m : ℝ)
          ≤ Real.pi * ((m : ℝ) - 1) / (m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hm_pos.le
      _ = Real.pi - Real.pi / (m : ℝ) := by field_simp [hm_pos.ne']
  have hsin_ge : Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin θ := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [div_pos Real.pi_pos hm_pos]) hhalf hθ_lo
    · have hgt : Real.pi / 2 ≤ θ := le_of_not_ge hhalf
      rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [div_pos Real.pi_pos hm_pos]) (by linarith) (by linarith)
  have hsin_pi_m : 2 / (m : ℝ) ≤ Real.sin (Real.pi / (m : ℝ)) := by
    have hle : Real.pi / (m : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm_ge2)
    have hjord := Real.mul_le_sin (by positivity) hle
    have heq : 2 / Real.pi * (Real.pi / (m : ℝ)) = 2 / (m : ℝ) := by
      field_simp [Real.pi_ne_zero, hm_pos.ne']
    linarith
  have habs_ge : 2 / (m : ℝ) ≤ |Real.sin θ| :=
    (hsin_pi_m.trans hsin_ge).trans (le_abs_self _)
  have h24 : 2 * (2 / (m : ℝ)) = 4 / (m : ℝ) := by ring
  linarith

/-! ### 3. Bogdanov–Viola Lemma 24 -/

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- **Bogdanov–Viola Lemma 24 (`or_poly.tex:634-640`)**:
Let `p` be prime (so `ZMod p` is a finite prime field), `δ, σ ∈ (0, 1]`, and `P` a polynomial of
total degree `≤ d` over `ZMod p` in `n` variables such that
`‖𝔼_{x ∈ (ZMod p)^n} e_p(P(x))‖ ≥ δ`. Then there exists a function
`P̃ : (Fin n → ZMod p) → ZMod p` agreeing with `P` on at least a `1 - σ` fraction of inputs and
satisfying `degreeRank (d - 1) P̃ ≤ ⌈p² / (4 δ² σ)⌉` (which is `poly(|𝔽|, 1/δ, 1/σ)`). -/
theorem bogdanov_viola_lemma24 {p n d : ℕ} (hp : p.Prime)
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    {δ σ : ℝ} (hδ0 : 0 < δ) (hσ0 : 0 < σ)
    (hbias : have : NeZero p := ⟨hp.ne_zero⟩;
      δ ≤ ‖𝔼 x : Fin n → ZMod p, ZMod.stdAddChar (MvPolynomial.eval x P)‖) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ Ptilde : (Fin n → ZMod p) → ZMod p,
      (1 - σ) * ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun x : Fin n → ZMod p =>
          Ptilde x = MvPolynomial.eval x P).card : ℝ) ∧
      degreeRank (d - 1) Ptilde ≤ Nat.ceil ((p : ℝ) ^ 2 / (4 * δ ^ 2 * σ)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set k : ℕ := Nat.ceil ((p : ℝ) ^ 2 / (4 * δ ^ 2 * σ))
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk_ge : (p : ℝ) ^ 2 / (4 * δ ^ 2 * σ) ≤ (k : ℝ) := Nat.le_ceil _
  set μ : ℂ := 𝔼 x : Fin n → ZMod p, ZMod.stdAddChar (MvPolynomial.eval x P)
  have hμ_ge : δ ≤ ‖μ‖ := hbias
  -- Empirical shift estimator `A x ys = (1 / k) * ∑ j, e_p(Δ_{ys j} P(x))`.
  let A : (Fin n → ZMod p) → (Fin k → Fin n → ZMod p) → ℂ := fun x ys =>
    ((k : ℂ))⁻¹ * ∑ j : Fin k, ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P (ys j)))
  -- For every fixed `x`, `𝔼_y e_p(Δ_y P(x)) = e_p(-P(x)) * μ`.
  have hexp_one : ∀ x : Fin n → ZMod p,
      (𝔼 y : Fin n → ZMod p, ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y))) =
        ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ := by
    intro x
    have hshift : ∀ y : Fin n → ZMod p,
        ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y)) =
          ZMod.stdAddChar (-(MvPolynomial.eval x P)) *
            ZMod.stdAddChar (MvPolynomial.eval (x + y) P) := fun y => by
      rw [eval_shiftDiffPoly, ← AddChar.map_add_eq_mul]
      congr 1; abel
    simp_rw [hshift]
    rw [← Finset.mul_expect]
    congr 1
    let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) := Equiv.addLeft x
    simp only [μ, Fintype.expect_eq_sum_div_card]
    congr 1
    exact Fintype.sum_equiv e (fun y => ZMod.stdAddChar (MvPolynomial.eval (x + y) P))
      (fun z => ZMod.stdAddChar (MvPolynomial.eval z P)) (fun _ => rfl)
  -- For every fixed `x`, `𝔼_{ys} ‖A x ys - e_p(-P x) * μ‖² ≤ 1 / k`.
  have hvar_x : ∀ x : Fin n → ZMod p,
      (𝔼 ys : Fin k → Fin n → ZMod p,
        ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2) ≤ 1 / (k : ℝ) := by
    intro x
    set m0 : ℂ := ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ
    let Z : (Fin n → ZMod p) → ℂ := fun y =>
      ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y)) - m0
    have hZ_mean : (𝔼 y : Fin n → ZMod p, Z y) = 0 := by
      simp only [Z, Finset.expect_sub_distrib, hexp_one x, Fintype.expect_const]
      exact sub_self m0
    have hZ_sq : (𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2) ≤ 1 := by
      have hre : (𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ)) =
          (1 : ℂ) - ((‖m0‖ ^ 2 : ℝ) : ℂ) := by
        have hpt : ∀ y, ((‖Z y‖ ^ 2 : ℝ) : ℂ) =
            1 - starRingEnd ℂ m0 * ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y)) -
              m0 * starRingEnd ℂ (ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y))) +
              ((‖m0‖ ^ 2 : ℝ) : ℂ) := fun y => by
          rw [← conj_mul_self_eq_norm_sq (Z y), ← conj_mul_self_eq_norm_sq m0]
          have hu : starRingEnd ℂ (ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y))) *
              ZMod.stdAddChar (MvPolynomial.eval x (shiftDiffPoly P y)) = 1 := by
            rw [conj_mul_self_eq_norm_sq, AddChar.norm_apply]
            norm_num
          simp only [Z, map_sub]
          linear_combination hu
        simp_rw [hpt]
        rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
          Fintype.expect_const, Fintype.expect_const, ← Finset.mul_expect, hexp_one x,
          ← Finset.mul_expect, ← map_expect, hexp_one x]
        have hm0_def : ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ = m0 := rfl
        rw [hm0_def]
        have hm0_sq : starRingEnd ℂ m0 * m0 = ((‖m0‖ ^ 2 : ℝ) : ℂ) := conj_mul_self_eq_norm_sq m0
        have hm0_sq' : m0 * starRingEnd ℂ m0 = ((‖m0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; exact hm0_sq
        linear_combination -hm0_sq - hm0_sq'
      have hcast : ((𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2 : ℝ) : ℂ) =
          𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
          Complex.ofReal_natCast]
      have hreal : (𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2) = 1 - ‖m0‖ ^ 2 := by
        have h := congrArg Complex.re (hcast.trans hre)
        rw [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h
        exact h
      rw [hreal]
      have : 0 ≤ ‖m0‖ ^ 2 := sq_nonneg _
      linarith
    -- Expand `‖A x ys - m0‖² = (1 / k²) * ∑_{j, l} conj(Z(ys j)) * Z(ys l)` in `ℂ`.
    have hexpand : (𝔼 ys : Fin k → Fin n → ZMod p,
        ((‖A x ys - m0‖ ^ 2 : ℝ) : ℂ)) =
        ((k : ℂ) ^ 2)⁻¹ * ∑ j : Fin k, ∑ l : Fin k,
          𝔼 ys : Fin k → Fin n → ZMod p, starRingEnd ℂ (Z (ys j)) * Z (ys l) := by
      have hdiff : ∀ ys, A x ys - m0 = ((k : ℂ))⁻¹ * ∑ j : Fin k, Z (ys j) := fun ys => by
        simp only [A, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        field_simp [hk0]
      have hnorm : ∀ ys, ((‖A x ys - m0‖ ^ 2 : ℝ) : ℂ) =
          ((k : ℂ) ^ 2)⁻¹ * ∑ j : Fin k, ∑ l : Fin k, starRingEnd ℂ (Z (ys j)) * Z (ys l) := by
        intro ys
        rw [hdiff ys, ← conj_mul_self_eq_norm_sq, map_mul, map_inv₀,
          map_natCast, map_sum, mul_mul_mul_comm,
          show ((k : ℂ))⁻¹ * ((k : ℂ))⁻¹ = ((k : ℂ) ^ 2)⁻¹ by ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      simp_rw [hnorm]
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.expect_sum_comm _ _ _
    -- Evaluate `𝔼_{ys} conj(Z (ys j)) * Z (ys l)` for `j = l` vs `j ≠ l`.
    have hcross : ∀ j l : Fin k,
        (𝔼 ys : Fin k → Fin n → ZMod p, starRingEnd ℂ (Z (ys j)) * Z (ys l)) =
          if j = l then 𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j l
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte]
        simp_rw [conj_mul_self_eq_norm_sq]
        -- Coordinate projection `ys ↦ ys j` has uniform fibers of size `|F^n|^(k-1)`.
        let e : (Fin k → Fin n → ZMod p) ≃
            (Fin n → ZMod p) × ({i : Fin k // i ≠ j} → Fin n → ZMod p) :=
          { toFun := fun ys => (ys j, fun i => ys i.1)
            invFun := fun ⟨y0, rest⟩ i => if h : i = j then y0 else rest ⟨i, h⟩
            left_inv := fun ys => funext fun i => by by_cases h : i = j <;> simp [h]
            right_inv := fun ⟨y0, rest⟩ => by
              ext i
              · simp
              · simp [i.2] }
        have hsum := Fintype.sum_equiv e
          (fun ys => ((‖Z (ys j)‖ ^ 2 : ℝ) : ℂ))
          (fun t => ((‖Z t.1‖ ^ 2 : ℝ) : ℂ))
          (fun _ => rfl)
        simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul] at hsum ⊢
        rw [hsum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
        have hne0 : (Fintype.card ({i : Fin k // i ≠ j} → Fin n → ZMod p) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne0]
      · simp only [hjl, ↓reduceIte]
        -- Split off coordinate `l` (independent of `j ≠ l`), where `𝔼_{y_l} Z(y_l) = 0`!
        let e : (Fin k → Fin n → ZMod p) ≃
            (Fin n → ZMod p) × ({i : Fin k // i ≠ l} → Fin n → ZMod p) :=
          { toFun := fun ys => (ys l, fun i => ys i.1)
            invFun := fun ⟨y0, rest⟩ i => if h : i = l then y0 else rest ⟨i, h⟩
            left_inv := fun ys => funext fun i => by by_cases h : i = l <;> simp [h]
            right_inv := fun ⟨y0, rest⟩ => by
              ext i
              · simp
              · simp [i.2] }
        have hsum := Fintype.sum_equiv e
          (fun ys => starRingEnd ℂ (Z (ys j)) * Z (ys l))
          (fun t => starRingEnd ℂ (Z (t.2 ⟨j, hjl⟩)) * Z t.1)
          (fun _ => rfl)
        simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type] at hsum ⊢
        rw [hsum, Finset.sum_comm]
        have hsum0 : ∑ rest : {i : Fin k // i ≠ l} → Fin n → ZMod p,
            ∑ y0 : Fin n → ZMod p, starRingEnd ℂ (Z (rest ⟨j, hjl⟩)) * Z y0 = 0 := by
          refine Finset.sum_eq_zero fun rest _ => ?_
          rw [← Finset.mul_sum]
          have hZsum : ∑ y0 : Fin n → ZMod p, Z y0 = 0 := by
            rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hZ_mean
            exact hZ_mean.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          rw [hZsum, mul_zero]
        rw [hsum0, zero_div]
    simp_rw [hcross] at hexpand
    have hdiag : (∑ j : Fin k, ∑ l : Fin k,
        if j = l then 𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ) else 0) =
        (k : ℂ) * 𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ) := by
      simp [Finset.sum_ite_eq]
    rw [hdiag] at hexpand
    have hcastL : ((𝔼 ys : Fin k → Fin n → ZMod p, ‖A x ys - m0‖ ^ 2 : ℝ) : ℂ) =
        𝔼 ys : Fin k → Fin n → ZMod p, ((‖A x ys - m0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    have hcastR : ((𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2 : ℝ) : ℂ) =
        𝔼 y : Fin n → ZMod p, ((‖Z y‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    have hreal : (𝔼 ys : Fin k → Fin n → ZMod p, ‖A x ys - m0‖ ^ 2) =
        (1 / (k : ℝ)) * (𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2) := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hsimp : (((k : ℂ) ^ 2)⁻¹ * ((k : ℂ) * ((𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2 : ℝ) : ℂ))) =
          (((1 / (k : ℝ)) * (𝔼 y : Fin n → ZMod p, ‖Z y‖ ^ 2) : ℝ) : ℂ) := by
        push_cast; field_simp [hk0]
      have h' := congrArg Complex.re (hcastL.trans (hexpand.trans (by rw [← hcastR, hsimp])))
      rw [Complex.ofReal_re, Complex.ofReal_re] at h'
      exact h'
    rw [hreal]
    have h1k : 0 ≤ 1 / (k : ℝ) := by positivity
    nlinarith
  -- Swap expectations over `x` and `ys`, and pick `ys₀` achieving average `≤ 1 / k`.
  have havg : (𝔼 ys : Fin k → Fin n → ZMod p,
      𝔼 x : Fin n → ZMod p, ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2) ≤
      1 / (k : ℝ) := by
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    have hsum : ∑ x : Fin n → ZMod p,
        𝔼 ys : Fin k → Fin n → ZMod p,
          ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 ≤
        ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) * (1 / (k : ℝ)) := by
      calc
        _ ≤ ∑ _x : Fin n → ZMod p, (1 / (k : ℝ)) := Finset.sum_le_sum fun x _ => hvar_x x
        _ = ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) * (1 / (k : ℝ)) := by simp
    exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr (by linarith)
  have hex_ys : ∃ ys : Fin k → Fin n → ZMod p,
      (𝔼 x : Fin n → ZMod p, ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2) ≤
        1 / (k : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : 1 / (k : ℝ) < 𝔼 ys : Fin k → Fin n → ZMod p,
        𝔼 x : Fin n → ZMod p, ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
      have hsum : (Fintype.card (Fin k → Fin n → ZMod p) : ℝ) * (1 / (k : ℝ)) <
          ∑ ys : Fin k → Fin n → ZMod p,
            𝔼 x : Fin n → ZMod p,
              ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 := by
        calc
          (Fintype.card (Fin k → Fin n → ZMod p) : ℝ) * (1 / (k : ℝ))
              = ∑ _ys : Fin k → Fin n → ZMod p, (1 / (k : ℝ)) := by simp
          _ < ∑ ys : Fin k → Fin n → ZMod p,
                𝔼 x : Fin n → ZMod p,
                  ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ys _ => hnone ys
      linarith
    linarith
  obtain ⟨ys, hys⟩ := hex_ys
  -- Define nearest-root-of-unity rounding function `F_round : (Fin k → ZMod p) → ZMod p`.
  let est : (Fin k → ZMod p) → ℂ := fun z => ((k : ℂ))⁻¹ * ∑ j : Fin k, ZMod.stdAddChar (z j)
  have hex_min : ∀ z : Fin k → ZMod p, ∃ a : ZMod p,
      ∀ b : ZMod p, ‖est z - ZMod.stdAddChar (-a) * μ‖ ≤ ‖est z - ZMod.stdAddChar (-b) * μ‖ := by
    intro z
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod p))
      (fun a : ZMod p => ‖est z - ZMod.stdAddChar (-a) * μ‖) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose Fround hFround using hex_min
  let Q : Fin k → MvPolynomial (Fin n) (ZMod p) := fun j => shiftDiffPoly P (ys j)
  let Ptilde : (Fin n → ZMod p) → ZMod p := fun x =>
    Fround (fun j => MvPolynomial.eval x (Q j))
  refine ⟨Ptilde, ?_, ?_⟩
  · -- Markov bound: whenever `Ptilde x ≠ P x`, `‖A x ys - e_p(-P x) * μ‖ ≥ 2 * δ / p`.
    let bad := Finset.univ.filter fun x : Fin n → ZMod p => Ptilde x ≠ MvPolynomial.eval x P
    have hbad_pt : ∀ x ∈ bad,
        (2 * δ / (p : ℝ)) ^ 2 ≤ ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 := by
      intro x hx
      have hne : Ptilde x ≠ MvPolynomial.eval x P := (Finset.mem_filter.mp hx).2
      have hsep : 4 / (p : ℝ) ≤ ‖ZMod.stdAddChar (-(Ptilde x)) -
          ZMod.stdAddChar (-(MvPolynomial.eval x P))‖ := by
        have hfac : ZMod.stdAddChar (-(Ptilde x)) - ZMod.stdAddChar (-(MvPolynomial.eval x P)) =
            ZMod.stdAddChar (-(Ptilde x)) *
              (1 - ZMod.stdAddChar (Ptilde x - MvPolynomial.eval x P)) := by
          rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]
          congr 2; ring
        rw [hfac, norm_mul, AddChar.norm_apply, one_mul]
        exact norm_one_sub_stdAddChar_ge (sub_ne_zero.mpr hne)
      have hsep_μ : 4 * δ / (p : ℝ) ≤
          ‖ZMod.stdAddChar (-(Ptilde x)) * μ - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ := by
        rw [← sub_mul, norm_mul]
        calc
          4 * δ / (p : ℝ) = (4 / (p : ℝ)) * δ := by ring
          _ ≤ ‖ZMod.stdAddChar (-(Ptilde x)) - ZMod.stdAddChar (-(MvPolynomial.eval x P))‖ *
                ‖μ‖ := mul_le_mul hsep hμ_ge hδ0.le (norm_nonneg _)
      have hmin : ‖A x ys - ZMod.stdAddChar (-(Ptilde x)) * μ‖ ≤
          ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ :=
        hFround (fun j => MvPolynomial.eval x (Q j)) (MvPolynomial.eval x P)
      have htri : ‖ZMod.stdAddChar (-(Ptilde x)) * μ -
          ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ≤
          ‖A x ys - ZMod.stdAddChar (-(Ptilde x)) * μ‖ +
          ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ := by
        have heq : ZMod.stdAddChar (-(Ptilde x)) * μ -
            ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ =
            (A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ) -
            (A x ys - ZMod.stdAddChar (-(Ptilde x)) * μ) := by ring
        rw [heq]
        linarith [norm_sub_le (A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ)
          (A x ys - ZMod.stdAddChar (-(Ptilde x)) * μ)]
      have h24 : 2 * (2 * δ / (p : ℝ)) = 4 * δ / (p : ℝ) := by ring
      have hge : 2 * δ / (p : ℝ) ≤ ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ := by
        linarith
      exact pow_le_pow_left₀ (by positivity) hge 2
    have hbad_le : (bad.card : ℝ) * (2 * δ / (p : ℝ)) ^ 2 ≤
        ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) * (1 / (k : ℝ)) := by
      have hsum_le : (bad.card : ℝ) * (2 * δ / (p : ℝ)) ^ 2 ≤
          ∑ x : Fin n → ZMod p,
            ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 := by
        calc
          (bad.card : ℝ) * (2 * δ / (p : ℝ)) ^ 2
              = ∑ _x ∈ bad, (2 * δ / (p : ℝ)) ^ 2 := by simp
          _ ≤ ∑ x ∈ bad, ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 :=
            Finset.sum_le_sum hbad_pt
          _ ≤ ∑ x : Fin n → ZMod p,
                ‖A x ys - ZMod.stdAddChar (-(MvPolynomial.eval x P)) * μ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
              (fun _ _ _ => sq_nonneg _)
      rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at hys
      linarith
    have hbad_frac : (bad.card : ℝ) ≤ σ * ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) := by
      have hdp_pos : 0 < (2 * δ / (p : ℝ)) ^ 2 := by positivity
      have hk_inv : 1 / (k : ℝ) ≤ σ * (2 * δ / (p : ℝ)) ^ 2 := by
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        rw [div_le_iff₀ hk_pos_r]
        have hmul := mul_le_mul_of_nonneg_left hk_ge (by positivity : 0 ≤ σ * (2 * δ / (p : ℝ)) ^ 2)
        have hcancel : σ * (2 * δ / (p : ℝ)) ^ 2 * ((p : ℝ) ^ 2 / (4 * δ ^ 2 * σ)) = 1 := by
          field_simp [hp_pos.ne', hδ0.ne', hσ0.ne']; ring
        linarith
      have hmul : ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) * (1 / (k : ℝ)) ≤
          ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) * (σ * (2 * δ / (p : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hk_inv (Nat.cast_nonneg _)
      have hle_prod : (bad.card : ℝ) * (2 * δ / (p : ℝ)) ^ 2 ≤
          (σ * ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ)) * (2 * δ / (p : ℝ)) ^ 2 := by
        linarith
      exact le_of_mul_le_mul_right hle_prod hdp_pos
    have htot : (Finset.univ.filter fun x : Fin n → ZMod p =>
        Ptilde x = MvPolynomial.eval x P).card + bad.card = Fintype.card (Fin n → ZMod p) := by
      simpa [bad] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : Fin n → ZMod p => Ptilde x = MvPolynomial.eval x P)
    have htot_r : ((Finset.univ.filter fun x : Fin n → ZMod p =>
        Ptilde x = MvPolynomial.eval x P).card : ℝ) + (bad.card : ℝ) =
        ((Fintype.card (Fin n → ZMod p) : ℕ) : ℝ) := by exact_mod_cast htot
    linarith
  · -- `degreeRank (d - 1) Ptilde ≤ k` since `Ptilde = Fround ∘ (eval Q_1, ..., eval Q_k)`!
    refine degreeRank_le_of_factorsThroughDegree ⟨Q, Fround, fun j =>
      (totalDegree_shiftDiffPoly_le P (ys j)).trans (Nat.sub_le_sub_right hdeg 1),
      fun _ => rfl⟩

end Papers.arxiv_1509_08896
