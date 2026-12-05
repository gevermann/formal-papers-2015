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

public import Papers.arxiv_1509_08896.LinearAlgebraZMod
public import Mathlib.Algebra.BigOperators.Expect

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units

/-!
# Quadratic polynomial expansion, Weyl differencing, and Proposition 4.3 (`pr:rr2`)

This module proves the quadratic structural foundations of Section 4 of Holden Lee, *"Quadratic
polynomials of small modulus cannot represent OR"* (`arXiv:1509.08896`):

* `eval_of_mem_lowDegree_two`: canonical expansion
  `f(x) = f(0) + ∑ᵢ (f(eᵢ) - f(0)) xᵢ + ∑_{i < j} (B_f)_{i, j} xᵢ xⱼ` on `{0, 1}^n`.
* `norm_expect_stdAddChar_sq_le`: Weyl differencing for quadratic Boolean polynomials.
* **Proposition 4.3 (`pr:rr2`)**:
  - `boolRank_le_of_not_isDiagonalRigid` and `boolRank_le_diagRigidity_add_one`: sharp repair for
    odd prime powers `q = p ^ α`.
  - `exists_factors_two_mul_of_diagRigidity`: for `q = 2 ^ α`, `f` factors through at most
    `diagRigidity (B_f) + 1` linear forms over `ZMod (2 * q)`.
  - `even_lowRigidity_decomp_with_diag` and `even_lowRigidity_decomp`: exact decomposition
    `f(x) = triInt(w · x) + Q₀(x)` over `ZMod (2 ^ α)` with `boolRank Q₀ ≤ 5 * s + 1` and
    `D ≡ w (mod 2)`.
  - `prop_rr2_literal_counterexample`: compiling counterexample to the literal reversed implication
    in `or_poly.tex:319-325`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators DirectSum Matrix

/-! ### 1. Expansion of quadratic Boolean polynomials and Weyl differencing -/

/-- Partition of `Finset.univ.erase i` into `i < j` and `j < i`. -/
private lemma union_filter_lt_gt_eq_erase {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => i < j) ∪
      (Finset.univ.filter fun j : Fin n => j < i) = Finset.univ.erase i := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_iff_lt_or_gt, or_comm, and_true]

/-- Swapping `i < j` and `j < i` in a double sum over `Fin n`. -/
private lemma sum_filter_gt_comm {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), g i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), g j i := by
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

/-- Every function `f ∈ lowDegree (ZMod m) (Fin n) 2` has the canonical expansion
`f(x) = f(0) + ∑ᵢ (f(eᵢ) - f(0)) xᵢ + ∑_{i < j} (B_f)_{i, j} xᵢ xⱼ` on `{0, 1}^n`. -/
theorem eval_of_mem_lowDegree_two {n m : ℕ} {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2) (x : Cslib.BitString n) :
    f x = f (fun _ => false) +
      (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) * bitVec (ZMod m) x i) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        quadOffDiagMatrix f i j * bitVec (ZMod m) x i * bitVec (ZMod m) x j := by
  classical
  let P : (Cslib.BitString n → ZMod m) → Prop := fun g =>
    ∀ y : Cslib.BitString n, g y = g (fun _ => false) +
      (∑ i : Fin n, (g (fun k => decide (k = i)) - g (fun _ => false)) * bitVec (ZMod m) y i) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        quadOffDiagMatrix g i j * bitVec (ZMod m) y i * bitVec (ZMod m) y j
  suffices hP : P f from hP x
  have hzero : P 0 := fun y => by simp [quadOffDiagMatrix_apply]
  have hadd : ∀ g₁ g₂, P g₁ → P g₂ → P (g₁ + g₂) := fun g₁ g₂ h₁ h₂ y => by
    have hmat : ∀ i j, quadOffDiagMatrix (g₁ + g₂) i j =
        quadOffDiagMatrix g₁ i j + quadOffDiagMatrix g₂ i j := fun i j => by
      simp only [quadOffDiagMatrix_apply, Pi.add_apply]
      split_ifs <;> ring
    simp only [Pi.add_apply, h₁ y, h₂ y, hmat]
    simp only [add_sub_add_comm, add_mul, Finset.sum_add_distrib]
    ring
  have hsmul : ∀ (c : ZMod m) g, P g → P (c • g) := fun c g hg y => by
    have hmat : ∀ i j, quadOffDiagMatrix (c • g) i j = c * quadOffDiagMatrix g i j := fun i j => by
      simp only [quadOffDiagMatrix_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [Pi.smul_apply, smul_eq_mul, hg y, hmat]
    simp only [← mul_sub, mul_assoc, ← Finset.mul_sum, mul_add]
  refine Submodule.span_induction (p := fun g _ => P g) ?_ hzero (fun _ _ _ _ => hadd _ _)
    (fun c _ _ => hsmul c _) hf
  rintro _ ⟨S, hS, rfl⟩ y
  have hSle : S.card ≤ 2 := hS
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp [Cslib.BitString.monomial_empty, quadOffDiagMatrix_apply]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hm0 : Cslib.BitString.monomial (ZMod m) {a} (fun _ => false) = 0 := by
      simp [Cslib.BitString.monomial_singleton, Cslib.BitString.bitVal]
    have hms : ∀ i, Cslib.BitString.monomial (ZMod m) {a} (fun k => decide (k = i)) =
        if a = i then 1 else 0 := fun i => by
      simp only [Cslib.BitString.monomial_singleton, Cslib.BitString.bitVal]
      by_cases h : a = i <;> simp [h]
    have hmq : ∀ i j, quadOffDiagMatrix (Cslib.BitString.monomial (ZMod m) {a}) i j = 0 :=
      fun i j => by
        by_cases hij : i = j
        · simp [quadOffDiagMatrix_apply, hij]
        · simp only [quadOffDiagMatrix_apply, hij, ↓reduceIte,
            Cslib.BitString.monomial_singleton, Cslib.BitString.bitVal]
          by_cases ha : a = i
          · subst ha; simp [hij]
          · by_cases hb : a = j
            · subst hb; simp [ha]
            · simp [ha, hb]
    simp only [hm0, sub_zero, hms, hmq, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single a]
    · simp [Cslib.BitString.monomial_singleton, bitVec_apply]
    · intro i _ hia; simp [hia.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    clear hS hSle h2
    wlog hlt : a < b generalizing a b
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      rw [Finset.pair_comm]
      exact this b a hab.symm hba
    have hm0 : Cslib.BitString.monomial (ZMod m) {a, b} (fun _ => false) = 0 := by
      have hnot : ¬ ∀ k ∈ ({a, b} : Finset (Fin n)), false = true := fun hall => by
        simpa using hall a (by simp)
      simp only [Cslib.BitString.monomial_apply, hnot, ↓reduceIte]
    have hms : ∀ i, Cslib.BitString.monomial (ZMod m) {a, b} (fun k => decide (k = i)) = 0 :=
      fun i => by
        have hnot : ¬ ∀ k ∈ ({a, b} : Finset (Fin n)), decide (k = i) = true := fun hall => by
          have ha : a = i := by simpa using hall a (by simp)
          have hb : b = i := by simpa using hall b (by simp)
          exact hab (ha.trans hb.symm)
        simp only [Cslib.BitString.monomial_apply, hnot, ↓reduceIte]
    have hmq : ∀ i j, i < j →
        quadOffDiagMatrix (Cslib.BitString.monomial (ZMod m) {a, b}) i j =
          if i = a ∧ j = b then 1 else 0 := fun i j hij => by
      have hne : i ≠ j := ne_of_lt hij
      simp only [quadOffDiagMatrix_apply, hne, ↓reduceIte, hm0, hms, sub_zero, add_zero]
      rw [Cslib.BitString.monomial_apply]
      by_cases hpair : i = a ∧ j = b
      · rcases hpair with ⟨rfl, rfl⟩
        simp
      · have hnot : ¬ ∀ k ∈ ({a, b} : Finset (Fin n)), decide (k = i ∨ k = j) = true := by
          intro hall
          have ha : a = i ∨ a = j := by simpa using hall a (by simp)
          have hb : b = i ∨ b = j := by simpa using hall b (by simp)
          rcases ha with rfl | rfl <;> rcases hb with h1 | h2
          · exact hab h1.symm
          · exact hpair ⟨rfl, h2.symm⟩
          · exact (not_lt_of_gt hlt) (h1 ▸ hij)
          · exact hab h2.symm
        simp only [hnot, hpair, ↓reduceIte]
    simp only [hm0, hms, sub_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hsum : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        quadOffDiagMatrix (Cslib.BitString.monomial (ZMod m) {a, b}) i j *
          bitVec (ZMod m) y i * bitVec (ZMod m) y j) =
        bitVec (ZMod m) y a * bitVec (ZMod m) y b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hmq a b hlt]
        · intro j hj hjb
          have haj : a < j := (Finset.mem_filter.mp hj).2
          simp [hmq a j haj, hjb]
        · intro hb
          exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        simp [hmq i j hij, hia]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hsum]
    simp [Cslib.BitString.monomial, bitVec_apply, hab]

theorem quadOffDiagMatrix_map_castHom {n m d : ℕ} (hd : d ∣ m)
    (f : Cslib.BitString n → ZMod m) :
    quadOffDiagMatrix (fun x => ZMod.castHom hd (ZMod d) (f x)) =
      (quadOffDiagMatrix f).map (ZMod.castHom hd (ZMod d)) := by
  ext i j
  simp only [quadOffDiagMatrix_apply, Matrix.map_apply]
  split_ifs
  · simp
  · simp [map_sub, map_add]

theorem mem_lowDegree_map_castHom {n m d D : ℕ} (hd : d ∣ m)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) D) :
    (fun x => ZMod.castHom hd (ZMod d) (f x)) ∈ Cslib.BitString.lowDegree (ZMod d) (Fin n) D := by
  let φ := ZMod.castHom hd (ZMod d)
  refine Submodule.span_induction (p := fun g _ =>
    (fun x => φ (g x)) ∈ Cslib.BitString.lowDegree (ZMod d) (Fin n) D) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hmon : (fun x => φ (Cslib.BitString.monomial (ZMod m) S x)) =
        Cslib.BitString.monomial (ZMod d) S := by
      funext x
      simp only [Cslib.BitString.monomial_apply]
      split_ifs
      · exact map_one φ
      · exact map_zero φ
    rw [hmon]
    exact Cslib.BitString.monomial_mem_lowDegree hS
  · have hzero : (fun x : Cslib.BitString n => φ ((0 : Cslib.BitString n → ZMod m) x)) = 0 :=
      funext fun _ => map_zero φ
    rw [hzero]
    exact (Cslib.BitString.lowDegree (ZMod d) (Fin n) D).zero_mem
  · intro g₁ g₂ _ _ h₁ h₂
    have : (fun x => φ ((g₁ + g₂) x)) = (fun x => φ (g₁ x)) + (fun x => φ (g₂ x)) :=
      funext fun x => map_add φ (g₁ x) (g₂ x)
    rw [this]
    exact (Cslib.BitString.lowDegree (ZMod d) (Fin n) D).add_mem h₁ h₂
  · intro c g _ hg
    have : (fun x => φ ((c • g) x)) = φ c • (fun x => φ (g x)) :=
      funext fun x => map_mul φ c (g x)
    rw [this]
    exact (Cslib.BitString.lowDegree (ZMod d) (Fin n) D).smul_mem (φ c) hg

/-- Sign vector in `{-1, 0, 1}^n` over `R`: `signedMask R a s i = ±1` when `a i = true`,
else `0`. -/
@[expose] def signedMask (R : Type*) [Ring R] {n : ℕ} (a s : Cslib.BitString n) : Fin n → R :=
  fun i => if a i then (if s i then -1 else 1) else 0

theorem signedMask_apply (R : Type*) [Ring R] {n : ℕ} (a s : Cslib.BitString n) (i : Fin n) :
    signedMask R a s i = if a i then (if s i then -1 else 1) else 0 := rfl

/-- **Weyl differencing for quadratic Boolean polynomials**:
`‖𝔼_x e_m(f(x))‖² ≤ 𝔼_a 𝔼_s ‖𝔼_u e_m(∑_{i : a i = false} (B_f *ᵥ signedMask a s)ᵢ uᵢ)‖`. -/
theorem norm_expect_stdAddChar_sq_le {n m : ℕ} [NeZero m]
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2) :
    ‖(𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x))‖ ^ 2 ≤
      𝔼 a : Cslib.BitString n, 𝔼 s : Cslib.BitString n,
        ‖𝔼 u : Cslib.BitString n, ZMod.stdAddChar
          (∑ i : Fin n, if a i then 0 else
            (quadOffDiagMatrix f *ᵥ signedMask (ZMod m) a s) i * bitVec (ZMod m) u i)‖ := by
  classical
  have hnorm_sq :
      ((‖(𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x))‖ ^ 2 : ℝ) : ℂ) =
        𝔼 x : Cslib.BitString n, 𝔼 x' : Cslib.BitString n,
          ZMod.stdAddChar (f x' - f x) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_expect, Fintype.expect_mul_expect]
    have hconj : ∀ x x' : Cslib.BitString n,
        starRingEnd ℂ (ZMod.stdAddChar (f x)) * ZMod.stdAddChar (f x') =
          ZMod.stdAddChar (f x' - f x) := fun x x' => by
      rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
      congr 1; abel
    simp_rw [hconj]
  let pairOf : Cslib.BitString n → Cslib.BitString n → Cslib.BitString n →
      Cslib.BitString n × Cslib.BitString n := fun a s u =>
    (fun i => if a i then s i else u i, fun i => if a i then !(s i) else u i)
  have hreindex :
      (𝔼 x : Cslib.BitString n, 𝔼 x' : Cslib.BitString n, ZMod.stdAddChar (f x' - f x)) =
        𝔼 a : Cslib.BitString n, 𝔼 s : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a s u).2 - f (pairOf a s u).1) := by
    let e : (Cslib.BitString n × Cslib.BitString n × Cslib.BitString n) ≃
        ((Cslib.BitString n × Cslib.BitString n) × Cslib.BitString n) :=
      { toFun := fun ⟨a, s, u⟩ =>
          (pairOf a s u, fun i => if a i then u i else s i)
        invFun := fun ⟨⟨x, x'⟩, w⟩ =>
          (fun i => xor (x i) (x' i),
           fun i => if xor (x i) (x' i) then x i else w i,
           fun i => if xor (x i) (x' i) then w i else x i)
        left_inv := fun ⟨a, s, u⟩ => by
          ext i <;> cases ha : a i <;> cases hs : s i <;> cases hu : u i <;>
            simp [pairOf, ha, hs, hu]
        right_inv := fun ⟨⟨x, x'⟩, w⟩ => by
          ext i <;> cases hx : x i <;> cases hx' : x' i <;> cases hw : w i <;>
            simp [pairOf, hx, hx', hw] }
    have hsum := Fintype.sum_equiv e
      (fun t : Cslib.BitString n × Cslib.BitString n × Cslib.BitString n =>
        ZMod.stdAddChar (f (pairOf t.1 t.2.1 t.2.2).2 - f (pairOf t.1 t.2.1 t.2.2).1))
      (fun t : (Cslib.BitString n × Cslib.BitString n) × Cslib.BitString n =>
        ZMod.stdAddChar (f t.1.2 - f t.1.1))
      (fun ⟨_, _, _⟩ => rfl)
    simp only [Fintype.sum_prod_type] at hsum
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
    have hcard : (Fintype.card (Cslib.BitString n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_const : ∑ x : Cslib.BitString n, ∑ x' : Cslib.BitString n,
        ∑ _w : Cslib.BitString n, ZMod.stdAddChar (f x' - f x) =
        (Fintype.card (Cslib.BitString n) : ℂ) *
          ∑ x : Cslib.BitString n, ∑ x' : Cslib.BitString n, ZMod.stdAddChar (f x' - f x) := by
      simp [Finset.sum_const, Finset.mul_sum]
    rw [hsum_const] at hsum
    field_simp [hcard]
    linear_combination hsum.symm
  have hdiff_eq : ∀ a s : Cslib.BitString n, ∃ C : ZMod m, ∀ u : Cslib.BitString n,
      f (pairOf a s u).2 - f (pairOf a s u).1 =
        C + ∑ i : Fin n, if a i then 0 else
          (quadOffDiagMatrix f *ᵥ signedMask (ZMod m) a s) i * bitVec (ZMod m) u i := by
    intro a s
    let hvec : Fin n → ZMod m := signedMask (ZMod m) a s
    let x0 : Fin n → ZMod m := fun i => if a i then bitVec (ZMod m) s i else 0
    let x0' : Fin n → ZMod m := fun i => if a i then bitVec (ZMod m) (fun k => !(s k)) i else 0
    refine ⟨(∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) * hvec i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * (x0' i * x0' j - x0 i * x0 j), fun u => ?_⟩
    rw [eval_of_mem_lowDegree_two hf (pairOf a s u).2,
        eval_of_mem_lowDegree_two hf (pairOf a s u).1]
    have hbv : ∀ i, bitVec (ZMod m) (pairOf a s u).2 i - bitVec (ZMod m) (pairOf a s u).1 i =
        hvec i := fun i => by
      cases ha : a i <;> cases hs : s i <;>
        simp [pairOf, hvec, signedMask, bitVec_apply, Cslib.BitString.bitVal, ha, hs]
    have hlin : (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
          bitVec (ZMod m) (pairOf a s u).2 i) -
        (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
          bitVec (ZMod m) (pairOf a s u).1 i) =
        ∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) * hvec i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hbv i]
    have hprod_diff : ∀ i j : Fin n,
        bitVec (ZMod m) (pairOf a s u).2 i * bitVec (ZMod m) (pairOf a s u).2 j -
          bitVec (ZMod m) (pairOf a s u).1 i * bitVec (ZMod m) (pairOf a s u).1 j =
        (x0' i * x0' j - x0 i * x0 j) +
          (if a i then 0 else hvec j * bitVec (ZMod m) u i) +
          (if a j then 0 else hvec i * bitVec (ZMod m) u j) := fun i j => by
      cases hai : a i <;> cases haj : a j <;> cases hsi : s i <;> cases hsj : s j <;>
        cases hui : u i <;> cases huj : u j <;>
        simp [pairOf, x0, x0', hvec, signedMask, bitVec_apply, Cslib.BitString.bitVal,
          hai, haj, hsi, hsj, hui, huj]
    have hquad :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * bitVec (ZMod m) (pairOf a s u).2 i *
            bitVec (ZMod m) (pairOf a s u).2 j) -
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * bitVec (ZMod m) (pairOf a s u).1 i *
            bitVec (ZMod m) (pairOf a s u).1 j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * (x0' i * x0' j - x0 i * x0 j)) +
        ∑ i : Fin n, if a i then 0 else
          (quadOffDiagMatrix f *ᵥ hvec) i * bitVec (ZMod m) u i := by
      simp_rw [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub, hprod_diff, mul_add,
        Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      have hswap :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            quadOffDiagMatrix f i j * (if a j then 0 else hvec i * bitVec (ZMod m) u j)) =
          ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
            quadOffDiagMatrix f j i * (if a j then 0 else hvec i * bitVec (ZMod m) u j) := by
        calc
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              quadOffDiagMatrix f i j * (if a j then 0 else hvec i * bitVec (ZMod m) u j))
              = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
                  quadOffDiagMatrix f i j * (if a j then 0 else hvec i * bitVec (ZMod m) u j) :=
                (sum_filter_gt_comm (fun j i =>
                  quadOffDiagMatrix f i j *
                    (if a j then 0 else hvec i * bitVec (ZMod m) u j))).symm
          _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                rw [Matrix.IsSymm.apply (quadOffDiagMatrix_isSymm f) j i]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hai : a i
      · simp [hai]
      · simp only [hai, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_mul]
        have hpart : ∀ g : Fin n → ZMod m, g i = 0 →
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), g j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), g j) =
            ∑ j : Fin n, g j := fun g hgi => by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2),
            union_filter_lt_gt_eq_erase i, Finset.sum_erase_eq_sub (Finset.mem_univ i), hgi,
            sub_zero]
        have hmul_comm : ∀ j, quadOffDiagMatrix f i j * (hvec j * bitVec (ZMod m) u i) =
            quadOffDiagMatrix f i j * hvec j * bitVec (ZMod m) u i := fun j => by ring
        simp_rw [hmul_comm]
        exact hpart (fun j => quadOffDiagMatrix f i j * hvec j * bitVec (ZMod m) u i)
          (by simp [quadOffDiagMatrix_diag])
    linear_combination hlin + hquad
  have hreal : ‖(𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x))‖ ^ 2 =
      ‖𝔼 a : Cslib.BitString n, 𝔼 s : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
        ZMod.stdAddChar (f (pairOf a s u).2 - f (pairOf a s u).1)‖ := by
    rw [← hreindex, ← hnorm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hreal]
  refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
  refine Finset.expect_le_expect fun a _ => ?_
  refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
  refine Finset.expect_le_expect fun s _ => ?_
  obtain ⟨C, hC⟩ := hdiff_eq a s
  have hpull : (𝔼 u : Cslib.BitString n,
      ZMod.stdAddChar (f (pairOf a s u).2 - f (pairOf a s u).1)) =
      ZMod.stdAddChar C * 𝔼 u : Cslib.BitString n, ZMod.stdAddChar
        (∑ i : Fin n, if a i then 0 else
          (quadOffDiagMatrix f *ᵥ signedMask (ZMod m) a s) i * bitVec (ZMod m) u i) := by
    simp_rw [hC, AddChar.map_add_eq_mul]
    rw [Finset.mul_expect]
  rw [hpull, norm_mul, AddChar.norm_apply, one_mul]

/-! ### 2. Proposition 4.3 (`pr:rr2`) and even-prime-power decomposition -/

/-- **Proposition 4.3 (`pr:rr2`, sharp repair for odd prime powers)**: Over an odd prime power
`q = p ^ α`, if `quadOffDiagMatrix f` is NOT `(r + 1)`-diagonal rigid, then `boolRank f ≤ r + 1`. -/
theorem boolRank_le_of_not_isDiagonalRigid {p α n r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {f : Cslib.BitString n → ZMod (p ^ α)}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod (p ^ α)) (Fin n) 2)
    (hnot : ¬ IsDiagonalRigid (r + 1) (quadOffDiagMatrix f)) :
    boolRank f ≤ r + 1 := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rw [isDiagonalRigid_iff] at hnot
  push Not at hnot
  obtain ⟨D, hD⟩ := hnot
  have hDle : matrixRank (quadOffDiagMatrix f + Matrix.diagonal D) ≤ r := Nat.lt_succ_iff.mp hD
  have hcop : Nat.Coprime 2 (p ^ α) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_two hp).mp h).symm).pow_right α
  obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime 2 (p ^ α)).mpr hcop
  let inv2 : ZMod (p ^ α) := (u2⁻¹ : (ZMod (p ^ α))ˣ).1
  have h2inv : (2 : ZMod (p ^ α)) * inv2 = 1 := by
    have hu2' : (2 : ZMod (p ^ α)) = (u2 : ZMod (p ^ α)) := by simpa using hu2.symm
    rw [hu2']
    exact_mod_cast u2.mul_inv
  let M := quadOffDiagMatrix f + Matrix.diagonal D
  have hMsymm : M.IsSymm := (quadOffDiagMatrix_isSymm f).add (Matrix.isSymm_diagonal D)
  let A := inv2 • M
  have hAsymm : A.IsSymm := by ext i j; simp [A, Matrix.IsSymm.apply hMsymm]
  have hrankA : matrixRank A ≤ r := by
    have hcol : colSpace A = colSpace M := by
      ext y
      simp only [mem_colSpace_iff, A, Matrix.smul_mulVec]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨inv2 • x, by rw [Matrix.mulVec_smul]⟩
      · rintro ⟨x, rfl⟩
        refine ⟨(2 : ZMod (p ^ α)) • x, ?_⟩
        rw [Matrix.mulVec_smul, smul_smul, mul_comm inv2 2, h2inv, one_smul]
    change groupRank (colSpace A) ≤ r
    rw [hcol]
    exact hDle
  obtain ⟨v, F, hF⟩ := factorsThroughLinear_polyRank (quadForm A)
  have hpr : polyRank (quadForm A) ≤ r := (polyRank_quadForm_le_matrixRank hp hAsymm).trans hrankA
  let lin : Fin n → ZMod (p ^ α) := fun i =>
    (f (fun k => decide (k = i)) - f (fun _ => false)) - inv2 * D i
  have hfx : ∀ x : Cslib.BitString n,
      f x = quadForm A (bitVec (ZMod (p ^ α)) x) + lin ⬝ᵥ bitVec (ZMod (p ^ α)) x +
        f (fun _ => false) := by
    intro x
    rw [eval_of_mem_lowDegree_two hf x]
    have hquad_exp : quadForm A (bitVec (ZMod (p ^ α)) x) =
        (∑ i : Fin n, inv2 * D i * bitVec (ZMod (p ^ α)) x i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * bitVec (ZMod (p ^ α)) x i * bitVec (ZMod (p ^ α)) x j := by
      rw [quadForm_apply, show A = inv2 • M from rfl, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul,
        show M = quadOffDiagMatrix f + Matrix.diagonal D from rfl, Matrix.add_mulVec,
        dotProduct_add]
      have hdiag :
          inv2 * (bitVec (ZMod (p ^ α)) x ⬝ᵥ (Matrix.diagonal D *ᵥ bitVec (ZMod (p ^ α)) x)) =
            ∑ i : Fin n, inv2 * D i * bitVec (ZMod (p ^ α)) x i := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hx : x i <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
      have hoff : inv2 * (bitVec (ZMod (p ^ α)) x ⬝ᵥ
            (quadOffDiagMatrix f *ᵥ bitVec (ZMod (p ^ α)) x)) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            quadOffDiagMatrix f i j * bitVec (ZMod (p ^ α)) x i * bitVec (ZMod (p ^ α)) x j := by
        let term : Fin n → Fin n → ZMod (p ^ α) := fun i j =>
          quadOffDiagMatrix f i j * bitVec (ZMod (p ^ α)) x i * bitVec (ZMod (p ^ α)) x j
        have h1 : (bitVec (ZMod (p ^ α)) x ⬝ᵥ
              (quadOffDiagMatrix f *ᵥ bitVec (ZMod (p ^ α)) x)) =
            ∑ i : Fin n, ∑ j : Fin n, term i j := by
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [term]; ring
        have hsplit : (∑ i : Fin n, ∑ j : Fin n, term i j) =
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), term i j) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), term i j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2),
            union_filter_lt_gt_eq_erase i, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
          have hdiag0 : term i i = 0 := by simp [term, quadOffDiagMatrix_diag]
          rw [hdiag0, sub_zero]
        have hlower :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), term i j) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), term i j := by
          rw [sum_filter_gt_comm term]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [term]
          rw [Matrix.IsSymm.apply (quadOffDiagMatrix_isSymm f) j i]
          ring
        rw [h1, hsplit, hlower, ← two_mul, ← mul_assoc, mul_comm inv2 2, h2inv, one_mul]
      rw [mul_add, hdiag, hoff, add_comm]
    rw [hquad_exp]
    have hlin_sum : lin ⬝ᵥ bitVec (ZMod (p ^ α)) x +
        (∑ i : Fin n, inv2 * D i * bitVec (ZMod (p ^ α)) x i) =
        ∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
          bitVec (ZMod (p ^ α)) x i := by
      simp only [dotProduct, lin, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linear_combination -hlin_sum
  have hbr : boolRank f ≤ polyRank (quadForm A) + 1 := by
    refine boolRank_le_of_factors ⟨Fin.snoc v lin,
      fun y => F (fun i => y i.castSucc) + y (Fin.last _) + f (fun _ => false), fun x => ?_⟩
    rw [hfx x, hF (bitVec (ZMod (p ^ α)) x)]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  exact hbr.trans (Nat.add_le_add_right hpr 1)

theorem boolRank_le_diagRigidity_add_one {p α n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {f : Cslib.BitString n → ZMod (p ^ α)}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod (p ^ α)) (Fin n) 2) :
    boolRank f ≤ diagRigidity (quadOffDiagMatrix f) + 1 := by
  refine boolRank_le_of_not_isDiagonalRigid hp hp2 hf fun h => ?_
  have := le_diagRigidity_iff.mpr h
  omega

/-- Integer triangular number `k * (k - 1) / 2`. -/
@[expose] def triInt (k : ℤ) : ℤ := k * (k - 1) / 2

private lemma two_mul_triInt (k : ℤ) : 2 * triInt k = k * (k - 1) := by
  unfold triInt
  have heven : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · exact ⟨(2 * t + 1) * t, by ring⟩
  exact Int.mul_ediv_cancel' heven

/-- Exact integer identity for the off-diagonal sum of a lifted symmetric matrix factorization
`M̃ = P̃ * M̃_{I,I} * P̃ᵀ` evaluated on Boolean vectors `x ∈ {0, 1}^n`. -/
private lemma int_offdiag_factor_identity {n s : ℕ}
    (P : Matrix (Fin n) (Fin s) ℤ) (C : Matrix (Fin s) (Fin s) ℤ) (hCsymm : C.IsSymm) :
    ∃ d : Fin n → ℤ, ∀ x : Cslib.BitString n,
      let M := P * C * Pᵀ
      let y : Fin s → ℤ := fun a => ∑ i : Fin n, P i a * bitVec ℤ x i
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          M i j * bitVec ℤ x i * bitVec ℤ x j) =
        (∑ a : Fin s, C a a * triInt (y a)) +
        (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
          C a b * y a * y b) +
        ∑ i : Fin n, d i * bitVec ℤ x i := by
  let M : Matrix (Fin n) (Fin n) ℤ := P * C * Pᵀ
  have hMsymm : M.IsSymm := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.IsSymm.apply hCsymm b a]
    ring
  have h2eq : ∀ x : Cslib.BitString n,
      let y : Fin s → ℤ := fun a => ∑ i : Fin n, P i a * bitVec ℤ x i
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          M i j * bitVec ℤ x i * bitVec ℤ x j) =
        (∑ a : Fin s, 2 * C a a * triInt (y a)) +
        (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
          2 * C a b * y a * y b) +
        ∑ i : Fin n, ((∑ a : Fin s, C a a * P i a) - M i i) * bitVec ℤ x i := by
    intro x y
    have hquad_left : (∑ i : Fin n, ∑ j : Fin n, M i j * bitVec ℤ x i * bitVec ℤ x j) =
        (∑ i : Fin n, M i i * bitVec ℤ x i) +
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          M i j * bitVec ℤ x i * bitVec ℤ x j) := by
      let term : Fin n → Fin n → ℤ := fun i j => M i j * bitVec ℤ x i * bitVec ℤ x j
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, term i j) =
          (∑ i : Fin n, term i i) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), term i j) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), term i j) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_assoc,
          ← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2),
          union_filter_lt_gt_eq_erase i, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hlower : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), term i j) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), term i j := by
        rw [sum_filter_gt_comm term]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [term]
        rw [Matrix.IsSymm.apply hMsymm j i]; ring
      have hdiag : (∑ i : Fin n, term i i) = ∑ i : Fin n, M i i * bitVec ℤ x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hx : x i <;> simp [term, hx, bitVec_apply, Cslib.BitString.bitVal]
      rw [hsplit, hlower, hdiag]; ring
    have hquad_right : (∑ i : Fin n, ∑ j : Fin n, M i j * bitVec ℤ x i * bitVec ℤ x j) =
        ∑ a : Fin s, ∑ b : Fin s, C a b * y a * y b := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, M i j * bitVec ℤ x i * bitVec ℤ x j) =
          bitVec ℤ x ⬝ᵥ (M *ᵥ bitVec ℤ x) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ a : Fin s, ∑ b : Fin s, C a b * y a * y b) = y ⬝ᵥ (C *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hy_eq : y = Pᵀ *ᵥ bitVec ℤ x := by
        funext a; simp [y, Matrix.mulVec, dotProduct]
      rw [h1, h2, hy_eq, show M = P * C * Pᵀ from rfl]
      calc
        bitVec ℤ x ⬝ᵥ ((P * C * Pᵀ) *ᵥ bitVec ℤ x)
            = bitVec ℤ x ⬝ᵥ (P *ᵥ (C *ᵥ (Pᵀ *ᵥ bitVec ℤ x))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (bitVec ℤ x ᵥ* P) ⬝ᵥ (C *ᵥ (Pᵀ *ᵥ bitVec ℤ x)) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (Pᵀ *ᵥ bitVec ℤ x) ⬝ᵥ (C *ᵥ (Pᵀ *ᵥ bitVec ℤ x)) := by
              rw [← Matrix.mulVec_transpose]
    have hCsplit : (∑ a : Fin s, ∑ b : Fin s, C a b * y a * y b) =
        (∑ a : Fin s, C a a * (y a * y a)) +
        2 * (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
          C a b * y a * y b) := by
      let term : Fin s → Fin s → ℤ := fun a b => C a b * y a * y b
      have hsplit : (∑ a : Fin s, ∑ b : Fin s, term a b) =
          (∑ a : Fin s, term a a) +
          (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b), term a b) +
          (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => b < a), term a b) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [add_assoc,
          ← Finset.sum_union (Finset.disjoint_filter.mpr fun b _ h1 h2 => lt_asymm h1 h2),
          union_filter_lt_gt_eq_erase a, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hlower : (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => b < a), term a b) =
          ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b), term a b := by
        rw [sum_filter_gt_comm term]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [term]
        rw [Matrix.IsSymm.apply hCsymm b a]; ring
      have hdiag : (∑ a : Fin s, term a a) = ∑ a : Fin s, C a a * (y a * y a) := by
        refine Finset.sum_congr rfl fun a _ => by simp only [term]; ring
      rw [hsplit, hlower, hdiag]; ring
    have hsq : ∀ a : Fin s, C a a * (y a * y a) = 2 * C a a * triInt (y a) + C a a * y a := by
      intro a
      have h := two_mul_triInt (y a)
      linarith [show C a a * (2 * triInt (y a)) = C a a * (y a * (y a - 1)) from
        congrArg (C a a * ·) h]
    have hlin_y : (∑ a : Fin s, C a a * y a) - (∑ i : Fin n, M i i * bitVec ℤ x i) =
        ∑ i : Fin n, ((∑ a : Fin s, C a a * P i a) - M i i) * bitVec ℤ x i := by
      have hswap : (∑ a : Fin s, C a a * y a) =
          ∑ i : Fin n, (∑ a : Fin s, C a a * P i a) * bitVec ℤ x i := by
        simp only [y, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2ab : 2 * (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
        C a b * y a * y b) =
        ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b), 2 * C a b * y a * y b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsq, Finset.sum_add_distrib] at hCsplit
    linarith [hquad_left, hquad_right, hCsplit, hlin_y, h2ab]
  have heven : ∀ i : Fin n, (2 : ℤ) ∣ (∑ a : Fin s, C a a * P i a) - M i i := by
    intro i
    let e_i : Cslib.BitString n := fun k => decide (k = i)
    have hi := h2eq e_i
    have hlhs : (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
        M k j * bitVec ℤ e_i k * bitVec ℤ e_i j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j hj => ?_
      have hkj : k < j := (Finset.mem_filter.mp hj).2
      by_cases hki : k = i
      · subst hki
        have hji : j ≠ k := ne_of_gt hkj
        simp [e_i, hji, bitVec_apply, Cslib.BitString.bitVal]
      · simp [e_i, hki, bitVec_apply, Cslib.BitString.bitVal]
    have hlin_i : (∑ k : Fin n, ((∑ a : Fin s, C a a * P k a) - M k k) *
        bitVec ℤ e_i k) = (∑ a : Fin s, C a a * P i a) - M i i := by
      rw [Finset.sum_eq_single i]
      · simp [e_i, bitVec_apply, Cslib.BitString.bitVal]
      · intro k _ hki; simp [e_i, hki, bitVec_apply, Cslib.BitString.bitVal]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hlhs, mul_zero, hlin_i] at hi
    refine ⟨-(∑ a : Fin s, C a a * triInt (∑ k : Fin n, P k a * bitVec ℤ e_i k)) -
        ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
          C a b * (∑ k : Fin n, P k a * bitVec ℤ e_i k) *
            (∑ k : Fin n, P k b * bitVec ℤ e_i k), ?_⟩
    have h2a : (∑ a : Fin s, 2 * C a a *
        triInt (∑ k : Fin n, P k a * bitVec ℤ e_i k)) =
        2 * ∑ a : Fin s, C a a * triInt (∑ k : Fin n, P k a * bitVec ℤ e_i k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have h2b : (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
        2 * C a b * (∑ k : Fin n, P k a * bitVec ℤ e_i k) *
          (∑ k : Fin n, P k b * bitVec ℤ e_i k)) =
        2 * ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
          C a b * (∑ k : Fin n, P k a * bitVec ℤ e_i k) *
            (∑ k : Fin n, P k b * bitVec ℤ e_i k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  choose d hd using heven
  refine ⟨d, fun x => ?_⟩
  have h := h2eq x
  have hd_sum : (∑ i : Fin n, ((∑ a : Fin s, C a a * P i a) - M i i) * bitVec ℤ x i) =
      2 * ∑ i : Fin n, d i * bitVec ℤ x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hd i]; ring
  have h2a : (∑ a : Fin s, 2 * C a a * triInt (∑ i : Fin n, P i a * bitVec ℤ x i)) =
      2 * ∑ a : Fin s, C a a * triInt (∑ i : Fin n, P i a * bitVec ℤ x i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have h2b : (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
      2 * C a b * (∑ i : Fin n, P i a * bitVec ℤ x i) * (∑ i : Fin n, P i b * bitVec ℤ x i)) =
      2 * ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
        C a b * (∑ i : Fin n, P i a * bitVec ℤ x i) * (∑ i : Fin n, P i b * bitVec ℤ x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  dsimp only at h ⊢
  linarith

/-- For `q = 2 ^ α`, if `diagRigidity (quadOffDiagMatrix f) ≤ s`, then `f` factors through at most
`s + 1` linear forms over `ZMod (2 * q) = ZMod (2 ^ (α + 1))`. -/
theorem exists_factors_two_mul_of_diagRigidity {α n : ℕ}
    {f : Cslib.BitString n → ZMod (2 ^ α)}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod (2 ^ α)) (Fin n) 2) :
    let s := diagRigidity (quadOffDiagMatrix f)
    ∃ (v : Fin (s + 1) → Fin n → ZMod (2 ^ (α + 1)))
      (F : (Fin (s + 1) → ZMod (2 ^ (α + 1))) → ZMod (2 ^ α)),
      ∀ x : Cslib.BitString n, f x = F (fun i => v i ⬝ᵥ bitVec (ZMod (2 ^ (α + 1))) x) := by
  intro s
  have : NeZero (2 ^ α) := ⟨pow_ne_zero α (by norm_num)⟩
  have : NeZero (2 ^ (α + 1)) := ⟨pow_ne_zero (α + 1) (by norm_num)⟩
  obtain ⟨D, hD⟩ := exists_diagonal_matrixRank_eq_diagRigidity (quadOffDiagMatrix f)
  let M := quadOffDiagMatrix f + Matrix.diagonal D
  have hMsymm : M.IsSymm := (quadOffDiagMatrix_isSymm f).add (Matrix.isSymm_diagonal D)
  obtain ⟨e, P, hP⟩ := symm_eq_mul_submatrix_mul_transpose Nat.prime_two hMsymm
  let eFin : Fin s ≃ Fin (matrixRank M) := (Fin.castOrderIso hD.symm).toEquiv
  let Pint : Matrix (Fin n) (Fin s) ℤ := Matrix.of fun i a => (P i (eFin a)).val
  let Cint : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun a b => (M (e (eFin a)) (e (eFin b))).val
  have hCsymm : Cint.IsSymm := by
    ext a b
    change ((M (e (eFin b)) (e (eFin a))).val : ℤ) = ((M (e (eFin a)) (e (eFin b))).val : ℤ)
    rw [Matrix.IsSymm.apply hMsymm]
  obtain ⟨d, hd⟩ := int_offdiag_factor_identity Pint Cint hCsymm
  let triMod : ZMod (2 ^ (α + 1)) → ZMod (2 ^ α) := fun z =>
    ((triInt (z.val : ℤ) : ℤ) : ZMod (2 ^ α))
  have htriMod : ∀ k : ℤ, ((triInt k : ℤ) : ZMod (2 ^ α)) = triMod (k : ZMod (2 ^ (α + 1))) := by
    intro k
    dsimp only [triMod]
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdiv2 : ((2 ^ (α + 1) : ℕ) : ℤ) ∣ k - ((k : ZMod (2 ^ (α + 1))).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rcases hdiv2 with ⟨t, ht⟩
    have h2 : 2 * (triInt k - triInt ((k : ZMod (2 ^ (α + 1))).val : ℤ)) =
        (k - ((k : ZMod (2 ^ (α + 1))).val : ℤ)) *
          (k + ((k : ZMod (2 ^ (α + 1))).val : ℤ) - 1) := by
      have h1 := two_mul_triInt k
      have h2' := two_mul_triInt ((k : ZMod (2 ^ (α + 1))).val : ℤ)
      linarith
    rw [ht] at h2
    have hpow : ((2 ^ (α + 1) : ℕ) : ℤ) = 2 * ((2 ^ α : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow] at h2
    refine ⟨t * (k + ((k : ZMod (2 ^ (α + 1))).val : ℤ) - 1), ?_⟩
    linarith
  let castDown := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ α)) (ZMod (2 ^ α))
  let linInt : Fin n → ℤ := fun i =>
    ((f (fun k => decide (k = i)) - f (fun _ => false)).val : ℤ) + d i
  let v : Fin (s + 1) → Fin n → ZMod (2 ^ (α + 1)) :=
    Fin.snoc (fun a i => (Pint i a : ZMod (2 ^ (α + 1))))
      (fun i => (linInt i : ZMod (2 ^ (α + 1))))
  let F : (Fin (s + 1) → ZMod (2 ^ (α + 1))) → ZMod (2 ^ α) := fun z =>
    f (fun _ => false) +
    (∑ a : Fin s, ((Cint a a : ℤ) : ZMod (2 ^ α)) * triMod (z a.castSucc)) +
    (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
      ((Cint a b : ℤ) : ZMod (2 ^ α)) * castDown (z a.castSucc) * castDown (z b.castSucc)) +
    castDown (z (Fin.last s))
  refine ⟨v, F, fun x => ?_⟩
  rw [eval_of_mem_lowDegree_two hf x]
  have hMint_eq : ∀ i j : Fin n, i ≠ j →
      (((Pint * Cint * Pintᵀ) i j : ℤ) : ZMod (2 ^ α)) = quadOffDiagMatrix f i j := by
    intro i j hij
    have hMij : M i j = quadOffDiagMatrix f i j := by
      simp [M, Matrix.diagonal_apply_ne _ hij]
    rw [← hMij, hP]
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Pint, Cint, Matrix.transpose_apply,
      Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.submatrix_apply]
    have hinner : ∀ a : Fin s,
        (∑ b : Fin s, P i (eFin b) * M (e (eFin b)) (e (eFin a))) =
          ∑ b : Fin (matrixRank M), P i b * M (e b) (e (eFin a)) := fun a =>
      Equiv.sum_comp eFin (fun b => P i b * M (e b) (e (eFin a)))
    simp_rw [hinner]
    exact Equiv.sum_comp eFin
      (fun a => (∑ b : Fin (matrixRank M), P i b * M (e b) (e a)) * P j a)
  have hoff_cast :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        quadOffDiagMatrix f i j * bitVec (ZMod (2 ^ α)) x i * bitVec (ZMod (2 ^ α)) x j) =
      (((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (Pint * Cint * Pintᵀ) i j * bitVec ℤ x i * bitVec ℤ x j : ℤ)) : ZMod (2 ^ α)) := by
    simp only [Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    rw [hMint_eq i j hij]
    have hbv : ∀ k, ((bitVec ℤ x k : ℤ) : ZMod (2 ^ α)) = bitVec (ZMod (2 ^ α)) x k := fun k => by
      cases x k <;> simp [bitVec_apply, Cslib.BitString.bitVal]
    rw [hbv i, hbv j]
  rw [hoff_cast, hd x]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, F, v, Fin.snoc_castSucc, Fin.snoc_last]
  have hy_cast : ∀ a : Fin s,
      ((∑ i : Fin n, Pint i a * bitVec ℤ x i : ℤ) : ZMod (2 ^ (α + 1))) =
        (fun i => (Pint i a : ZMod (2 ^ (α + 1)))) ⬝ᵥ bitVec (ZMod (2 ^ (α + 1))) x := fun a => by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [bitVec_apply, Cslib.BitString.bitVal]
  have hy_down : ∀ a : Fin s,
      castDown ((fun i => (Pint i a : ZMod (2 ^ (α + 1)))) ⬝ᵥ bitVec (ZMod (2 ^ (α + 1))) x) =
        ∑ i : Fin n, ((Pint i a : ℤ) : ZMod (2 ^ α)) * ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) :=
    fun a => by
      rw [← hy_cast a, map_intCast]
      simp only [Int.cast_sum, Int.cast_mul]
  have hlin_down :
      castDown ((fun i => (linInt i : ZMod (2 ^ (α + 1)))) ⬝ᵥ bitVec (ZMod (2 ^ (α + 1))) x) =
        (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
          bitVec (ZMod (2 ^ α)) x i) +
        ∑ i : Fin n, ((d i : ℤ) : ZMod (2 ^ α)) * ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := by
    rw [dotProduct, map_sum]
    have hterm : ∀ i : Fin n,
        castDown ((linInt i : ZMod (2 ^ (α + 1))) * bitVec (ZMod (2 ^ (α + 1))) x i) =
          (f (fun k => decide (k = i)) - f (fun _ => false)) * bitVec (ZMod (2 ^ α)) x i +
          ((d i : ℤ) : ZMod (2 ^ α)) * ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := fun i => by
      rw [map_mul, map_intCast]
      have hbv1 : castDown (bitVec (ZMod (2 ^ (α + 1))) x i) = bitVec (ZMod (2 ^ α)) x i := by
        cases hx : x i <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
      have hbv2 : ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) = bitVec (ZMod (2 ^ α)) x i := by
        cases hx : x i <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
      rw [hbv1, hbv2]
      simp only [linInt, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_mul]
    simp_rw [hterm, Finset.sum_add_distrib]
  simp_rw [htriMod, hy_cast, hy_down, hlin_down]
  ring

/-- Helper: collapsing a sum of `k` triangular terms `∑_{a=1}^k triInt(w_a · x)` mod `q` into a
single term `triInt(w · x)` plus a function of `boolRank ≤ 3 * k`, tracking `w = XOR_a w_a`. -/
private lemma collapse_triInt_sum {n q : ℕ} (hq : 1 ≤ q) :
    ∀ (k : ℕ) (ws : Fin k → Cslib.BitString n),
      ∃ (w : Cslib.BitString n) (Q : Cslib.BitString n → ZMod q),
        boolRank Q ≤ 3 * k ∧
        (∀ i : Fin n, bitVec (ZMod 2) w i = ∑ a : Fin k, bitVec (ZMod 2) (ws a) i) ∧
        ∀ x : Cslib.BitString n,
          (∑ a : Fin k, ((triInt (∑ i : Fin n, bitVec ℤ (ws a) i * bitVec ℤ x i) : ℤ) : ZMod q)) =
            ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod q) + Q x := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => false, fun _ => 0, ?_, fun _ => by simp [bitVec_apply, Cslib.BitString.bitVal],
      fun x => ?_⟩
    · exact boolRank_le_of_factors ⟨Fin.elim0, fun _ => 0, fun _ => rfl⟩
    · simp [bitVec_apply, Cslib.BitString.bitVal, triInt]
  | succ k ih =>
    intro ws
    obtain ⟨w₁, Q₁, hQ₁_rank, hQ₁_mod2, hQ₁⟩ := ih (fun a => ws a.castSucc)
    let w₂ := ws (Fin.last k)
    let wXor : Cslib.BitString n := fun i => xor (w₁ i) (w₂ i)
    let wAnd : Cslib.BitString n := fun i => (w₁ i) && (w₂ i)
    have hdot_xor : ∀ x : Cslib.BitString n,
        (∑ i : Fin n, bitVec ℤ wXor i * bitVec ℤ x i) =
          (∑ i : Fin n, bitVec ℤ w₁ i * bitVec ℤ x i) +
          (∑ i : Fin n, bitVec ℤ w₂ i * bitVec ℤ x i) -
          2 * (∑ i : Fin n, bitVec ℤ wAnd i * bitVec ℤ x i) := fun x => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> cases hx : x i <;>
        simp [wXor, wAnd, bitVec_apply, Cslib.BitString.bitVal, hw1, hw2, hx]
    have htri_xor : ∀ A B C : ℤ,
        triInt A + triInt B =
          triInt (A + B - 2 * C) + (-A * B + 2 * C * (A + B) - C * (2 * C + 1)) := by
      intro A B C
      have h1 := two_mul_triInt A
      have h2 := two_mul_triInt B
      have h3 := two_mul_triInt (A + B - 2 * C)
      linarith
    obtain ⟨u₁, F₁, hF₁⟩ := factorsThroughBoolLinear_boolRank hq Q₁
    let extra : Cslib.BitString n → ZMod q := fun x =>
      let A := (fun i => bitVec (ZMod q) w₁ i) ⬝ᵥ bitVec (ZMod q) x
      let B := (fun i => bitVec (ZMod q) w₂ i) ⬝ᵥ bitVec (ZMod q) x
      let C := (fun i => bitVec (ZMod q) wAnd i) ⬝ᵥ bitVec (ZMod q) x
      (-A * B + 2 * C * (A + B) - C * (2 * C + 1))
    let Q : Cslib.BitString n → ZMod q := fun x => Q₁ x + extra x
    have hQ_rank : boolRank Q ≤ boolRank Q₁ + 3 := by
      let v : Fin (boolRank Q₁ + 3) → Fin n → ZMod q := fun idx =>
        if h : idx.1 < boolRank Q₁ then u₁ ⟨idx.1, h⟩
        else if idx.1 = boolRank Q₁ then fun i => bitVec (ZMod q) w₁ i
        else if idx.1 = boolRank Q₁ + 1 then fun i => bitVec (ZMod q) w₂ i
        else fun i => bitVec (ZMod q) wAnd i
      let F : (Fin (boolRank Q₁ + 3) → ZMod q) → ZMod q := fun z =>
        let A := z ⟨boolRank Q₁, by omega⟩
        let B := z ⟨boolRank Q₁ + 1, by omega⟩
        let C := z ⟨boolRank Q₁ + 2, by omega⟩
        F₁ (fun j => z ⟨j.1, by omega⟩) + (-A * B + 2 * C * (A + B) - C * (2 * C + 1))
      refine boolRank_le_of_factors ⟨v, F, fun x => ?_⟩
      simp only [Q, extra, F, hF₁ x]
      congr 1
      · congr 1; funext j; simp [v, j.isLt]
      · have h0 : v ⟨boolRank Q₁, by omega⟩ = fun i => bitVec (ZMod q) w₁ i := by simp [v]
        have h1 : v ⟨boolRank Q₁ + 1, by omega⟩ = fun i => bitVec (ZMod q) w₂ i := by simp [v]
        have h2 : v ⟨boolRank Q₁ + 2, by omega⟩ = fun i => bitVec (ZMod q) wAnd i := by simp [v]
        rw [h0, h1, h2]
    have hmod2 : ∀ i : Fin n,
        bitVec (ZMod 2) wXor i = ∑ a : Fin (k + 1), bitVec (ZMod 2) (ws a) i := by
      intro i
      rw [Fin.sum_univ_castSucc, ← hQ₁_mod2 i]
      change bitVec (ZMod 2) wXor i = bitVec (ZMod 2) w₁ i + bitVec (ZMod 2) w₂ i
      cases h1 : w₁ i <;> cases h2 : w₂ i <;>
        simp only [wXor, bitVec_apply, Cslib.BitString.bitVal, h1, h2] <;> decide
    refine ⟨wXor, Q, by omega, hmod2, fun x => ?_⟩
    rw [Fin.sum_univ_castSucc, hQ₁ x]
    have hcast_bv : ∀ (u : Cslib.BitString n),
        ((∑ i : Fin n, bitVec ℤ u i * bitVec ℤ x i : ℤ) : ZMod q) =
          (fun i => bitVec (ZMod q) u i) ⬝ᵥ bitVec (ZMod q) x := fun u => by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hu : u i <;> cases hx : x i <;> simp [hu, hx, bitVec_apply, Cslib.BitString.bitVal]
    have htri := congrArg (Int.cast : ℤ → ZMod q)
      (htri_xor (∑ i : Fin n, bitVec ℤ w₁ i * bitVec ℤ x i)
        (∑ i : Fin n, bitVec ℤ w₂ i * bitVec ℤ x i)
        (∑ i : Fin n, bitVec ℤ wAnd i * bitVec ℤ x i))
    rw [← hdot_xor x] at htri
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      Int.cast_one, hcast_bv] at htri
    simp only [Q, extra, w₂]
    linear_combination htri

/-- **Even prime-power low-rigidity structure theorem with diagonal coupling**:
For `q = 2 ^ α` (`1 ≤ α`) and `f ∈ lowDegree (ZMod q) (Fin n) 2` with
`s = diagRigidity (quadOffDiagMatrix f)`, there exist `w : BitString n`, `Q₀`, and a diagonal
`D : Fin n → ZMod q` achieving `matrixRank (quadOffDiagMatrix f + diagonal D) = s` such that
`boolRank Q₀ ≤ 5 * s + 1`, `D i ≡ bitVec (ZMod 2) w i (mod 2)` for all `i`, and
`f(x) = ((triInt (∑ i, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod q) + Q₀(x)`. -/
theorem even_lowRigidity_decomp_with_diag {α n : ℕ} (hα : 1 ≤ α)
    {f : Cslib.BitString n → ZMod (2 ^ α)}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod (2 ^ α)) (Fin n) 2) :
    let s := diagRigidity (quadOffDiagMatrix f)
    ∃ (w : Cslib.BitString n) (Q₀ : Cslib.BitString n → ZMod (2 ^ α))
      (D : Fin n → ZMod (2 ^ α)),
      boolRank Q₀ ≤ 5 * s + 1 ∧
      matrixRank (quadOffDiagMatrix f + Matrix.diagonal D) = s ∧
      (∀ i : Fin n,
        ZMod.castHom (dvd_pow_self 2 (by omega : α ≠ 0)) (ZMod 2) (D i) = bitVec (ZMod 2) w i) ∧
      ∀ x : Cslib.BitString n,
        f x = ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α)) + Q₀ x := by
  intro s
  have hq1 : 1 ≤ 2 ^ α := Nat.one_le_pow α 2 (by norm_num)
  have : NeZero (2 ^ α) := ⟨by omega⟩
  obtain ⟨D, hD⟩ := exists_diagonal_matrixRank_eq_diagRigidity (quadOffDiagMatrix f)
  let M := quadOffDiagMatrix f + Matrix.diagonal D
  have hMsymm : M.IsSymm := (quadOffDiagMatrix_isSymm f).add (Matrix.isSymm_diagonal D)
  obtain ⟨e, P, hP⟩ := symm_eq_mul_submatrix_mul_transpose Nat.prime_two hMsymm
  let eFin : Fin s ≃ Fin (matrixRank M) := (Fin.castOrderIso hD.symm).toEquiv
  let Pint : Matrix (Fin n) (Fin s) ℤ := Matrix.of fun i a => (P i (eFin a)).val
  let Cint : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun a b => (M (e (eFin a)) (e (eFin b))).val
  have hCsymm : Cint.IsSymm := by
    ext a b
    change ((M (e (eFin b)) (e (eFin a))).val : ℤ) = ((M (e (eFin a)) (e (eFin b))).val : ℤ)
    rw [Matrix.IsSymm.apply hMsymm]
  obtain ⟨d, hd⟩ := int_offdiag_factor_identity Pint Cint hCsymm
  let wa : Fin s → Cslib.BitString n := fun a i => decide ((Pint i a) % 2 = 1)
  let qa : Fin s → Fin n → ℤ := fun a i => Pint i a / 2
  have hPsplit : ∀ a i, Pint i a = bitVec ℤ (wa a) i + 2 * qa a i := fun a i => by
    have hmod : Pint i a % 2 = 0 ∨ Pint i a % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [wa, qa, h0, bitVec_apply, Cslib.BitString.bitVal]; omega
    · simp [wa, qa, h1, bitVec_apply, Cslib.BitString.bitVal]; omega
  let wKeep : Fin s → Cslib.BitString n := fun a =>
    if Cint a a % 2 = 1 then wa a else fun _ => false
  obtain ⟨w, Qtri, hQtri_rank, hQtri_mod2, hQtri⟩ := collapse_triInt_sum (q := 2 ^ α) hq1 s wKeep
  have htri_parity : ∀ (c A B : ℤ),
      c * triInt (A + 2 * B) =
        (if c % 2 = 1 then triInt A else 0) +
          ((c / 2) * A * (A - 1) + c * (2 * A * B + 2 * B * B - B)) := by
    intro c A B
    have h1 := two_mul_triInt (A + 2 * B)
    have h2 := two_mul_triInt A
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases hc with h0 | h1'
    · have hne : c % 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, zero_add]
      have hdiv : c = 2 * (c / 2) := by omega
      have hmul : 2 * (c * triInt (A + 2 * B)) =
          2 * ((c / 2) * A * (A - 1) + c * (2 * A * B + 2 * B * B - B)) := by
        calc
          2 * (c * triInt (A + 2 * B)) = c * (2 * triInt (A + 2 * B)) := by ring
          _ = c * ((A + 2 * B) * (A + 2 * B - 1)) := by rw [h1]
          _ = 2 * (c / 2) * (A * (A - 1)) + c * (2 * (2 * A * B + 2 * B * B - B)) := by
            conv_lhs => rw [show (A + 2 * B) * (A + 2 * B - 1) =
              A * (A - 1) + 2 * (2 * A * B + 2 * B * B - B) by ring]
            rw [mul_add, ← hdiv]
          _ = _ := by ring
      linarith
    · simp only [h1', ↓reduceIte]
      have hdiv : c = 2 * (c / 2) + 1 := by omega
      have hmul : 2 * (c * triInt (A + 2 * B)) =
          2 * (triInt A + ((c / 2) * A * (A - 1) + c * (2 * A * B + 2 * B * B - B))) := by
        linear_combination c * h1 + (A * (A - 1)) * hdiv - h2
      linarith
  -- Verify `D i ≡ bitVec (ZMod 2) w i (mod 2)` directly from `M = P * C * Pᵀ`!
  have hD_mod2 : ∀ i : Fin n,
      ZMod.castHom (dvd_pow_self 2 (by omega : α ≠ 0)) (ZMod 2) (D i) = bitVec (ZMod 2) w i := by
    intro i
    let φ2 := ZMod.castHom (dvd_pow_self 2 (by omega : α ≠ 0)) (ZMod 2)
    have hMii : M i i = D i := by simp [M, quadOffDiagMatrix_diag]
    have hMint_ii : (((Pint * Cint * Pintᵀ) i i : ℤ) : ZMod (2 ^ α)) = D i := by
      rw [← hMii, hP]
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Pint, Cint, Matrix.transpose_apply,
        Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.submatrix_apply]
      have hinner : ∀ a : Fin s,
          (∑ b : Fin s, P i (eFin b) * M (e (eFin b)) (e (eFin a))) =
            ∑ b : Fin (matrixRank M), P i b * M (e b) (e (eFin a)) := fun a =>
        Equiv.sum_comp eFin (fun b => P i b * M (e b) (e (eFin a)))
      simp_rw [hinner]
      exact Equiv.sum_comp eFin
        (fun a => (∑ b : Fin (matrixRank M), P i b * M (e b) (e a)) * P i a)
    have hφ_eq : φ2 (D i) = (((Pint * Cint * Pintᵀ) i i : ℤ) : ZMod 2) := by
      rw [← hMint_ii, map_intCast]
    rw [hφ_eq, hQtri_mod2 i]
    have hmat_ii : (((Pint * Cint * Pintᵀ) i i : ℤ) : ZMod 2) =
        ∑ a : Fin s, ∑ b : Fin s,
          ((Pint i a : ℤ) : ZMod 2) * ((Cint a b : ℤ) : ZMod 2) * ((Pint i b : ℤ) : ZMod 2) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmat_ii]
    let term : Fin s → Fin s → ZMod 2 := fun a b =>
      ((Pint i a : ℤ) : ZMod 2) * ((Cint a b : ℤ) : ZMod 2) * ((Pint i b : ℤ) : ZMod 2)
    have hsplit : (∑ a : Fin s, ∑ b : Fin s, term a b) =
        (∑ a : Fin s, term a a) +
        (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b), term a b) +
        (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => b < a), term a b) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [add_assoc,
        ← Finset.sum_union (Finset.disjoint_filter.mpr fun b _ h1 h2 => lt_asymm h1 h2),
        union_filter_lt_gt_eq_erase a, Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hlower : (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => b < a), term a b) =
        ∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b), term a b := by
      rw [sum_filter_gt_comm term]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [term]
      rw [Matrix.IsSymm.apply hCsymm b a]; ring
    have hcancel : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
    have hdiag_only : (∑ a : Fin s, ∑ b : Fin s, term a b) = ∑ a : Fin s, term a a := by
      rw [hsplit, hlower, add_assoc, hcancel, add_zero]
    change (∑ a : Fin s, ∑ b : Fin s, term a b) = ∑ a : Fin s, bitVec (ZMod 2) (wKeep a) i
    rw [hdiag_only]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hPmod : ((Pint i a : ℤ) : ZMod 2) = bitVec (ZMod 2) (wa a) i := by
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [hPsplit a i, Int.cast_add, Int.cast_mul, h2z, zero_mul, add_zero]
      cases wa a i <;> simp [bitVec_apply, Cslib.BitString.bitVal]
    have hCmod : ((Cint a a : ℤ) : ZMod 2) = if Cint a a % 2 = 1 then 1 else 0 := by
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
      have hmod : Cint a a % 2 = 0 ∨ Cint a a % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : Cint a a = 2 * (Cint a a / 2) := by omega
        rw [this, Int.cast_mul, h2z, zero_mul]
        simp
      · have : Cint a a = 2 * (Cint a a / 2) + 1 := by omega
        rw [this, Int.cast_add, Int.cast_mul, h2z, zero_mul, zero_add]
        simp
    simp only [term, hPmod, hCmod, wKeep]
    by_cases hc : Cint a a % 2 = 1
    · cases hwa : wa a i <;> simp [hc, hwa, bitVec_apply, Cslib.BitString.bitVal]
    · simp [hc, bitVec_apply, Cslib.BitString.bitVal]
  let Q₀ : Cslib.BitString n → ZMod (2 ^ α) := fun x =>
    f x - ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α))
  refine ⟨w, Q₀, D, ?_, hD, hD_mod2, fun x => by simp [Q₀]⟩
  obtain ⟨uTri, FTri, hFTri⟩ := factorsThroughBoolLinear_boolRank hq1 Qtri
  let lin : Fin n → ZMod (2 ^ α) := fun i =>
    (f (fun k => decide (k = i)) - f (fun _ => false)) + ((d i : ℤ) : ZMod (2 ^ α))
  let R := boolRank Qtri + s + s + 1
  let v : Fin R → Fin n → ZMod (2 ^ α) := fun idx =>
    if h1 : idx.1 < boolRank Qtri then uTri ⟨idx.1, h1⟩
    else if h2 : idx.1 < boolRank Qtri + s then
      fun i => bitVec (ZMod (2 ^ α)) (wa ⟨idx.1 - boolRank Qtri, by omega⟩) i
    else if h3 : idx.1 < boolRank Qtri + s + s then
      fun i => ((qa ⟨idx.1 - (boolRank Qtri + s), by omega⟩ i : ℤ) : ZMod (2 ^ α))
    else lin
  let F : (Fin R → ZMod (2 ^ α)) → ZMod (2 ^ α) := fun z =>
    let qTriVal := FTri (fun j => z ⟨j.1, by omega⟩)
    let Aval : Fin s → ZMod (2 ^ α) := fun a => z ⟨boolRank Qtri + a.1, by omega⟩
    let Bval : Fin s → ZMod (2 ^ α) := fun a => z ⟨boolRank Qtri + s + a.1, by omega⟩
    let Yval : Fin s → ZMod (2 ^ α) := fun a => Aval a + 2 * Bval a
    let linVal := z ⟨boolRank Qtri + s + s, by omega⟩
    f (fun _ => false) + qTriVal +
      (∑ a : Fin s, (((Cint a a / 2 : ℤ) : ZMod (2 ^ α)) * Aval a * (Aval a - 1) +
        ((Cint a a : ℤ) : ZMod (2 ^ α)) *
          (2 * Aval a * Bval a + 2 * Bval a * Bval a - Bval a))) +
      (∑ a : Fin s, ∑ b ∈ Finset.univ.filter (fun b : Fin s => a < b),
        ((Cint a b : ℤ) : ZMod (2 ^ α)) * Yval a * Yval b) +
      linVal
  have hleR : boolRank Q₀ ≤ R := by
    refine boolRank_le_of_factors ⟨v, F, fun x => ?_⟩
    have hMint_eq : ∀ i j : Fin n, i ≠ j →
        (((Pint * Cint * Pintᵀ) i j : ℤ) : ZMod (2 ^ α)) = quadOffDiagMatrix f i j := by
      intro i j hij
      have hMij : M i j = quadOffDiagMatrix f i j := by
        simp [M, Matrix.diagonal_apply_ne _ hij]
      rw [← hMij, hP]
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Pint, Cint, Matrix.transpose_apply,
        Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.submatrix_apply]
      have hinner : ∀ a : Fin s,
          (∑ b : Fin s, P i (eFin b) * M (e (eFin b)) (e (eFin a))) =
            ∑ b : Fin (matrixRank M), P i b * M (e b) (e (eFin a)) := fun a =>
        Equiv.sum_comp eFin (fun b => P i b * M (e b) (e (eFin a)))
      simp_rw [hinner]
      exact Equiv.sum_comp eFin
        (fun a => (∑ b : Fin (matrixRank M), P i b * M (e b) (e a)) * P j a)
    have hoff_cast :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * bitVec (ZMod (2 ^ α)) x i * bitVec (ZMod (2 ^ α)) x j) =
        (((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (Pint * Cint * Pintᵀ) i j * bitVec ℤ x i * bitVec ℤ x j : ℤ)) : ZMod (2 ^ α)) := by
      simp only [Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      rw [hMint_eq i j (ne_of_lt (Finset.mem_filter.mp hj).2)]
      have hbv : ∀ k, ((bitVec ℤ x k : ℤ) : ZMod (2 ^ α)) = bitVec (ZMod (2 ^ α)) x k := fun k => by
        cases hx : x k <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
      rw [hbv i, hbv j]
    have hy_split : ∀ a : Fin s,
        (∑ i : Fin n, Pint i a * bitVec ℤ x i) =
          (∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i) +
            2 * (∑ i : Fin n, qa a i * bitVec ℤ x i) := fun a => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hPsplit a i]; ring
    have hA_eq : ∀ a : Fin s,
        v ⟨boolRank Qtri + a.1, by omega⟩ ⬝ᵥ bitVec (ZMod (2 ^ α)) x =
          ((∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := fun a => by
      have hv : v ⟨boolRank Qtri + a.1, by omega⟩ = fun i => bitVec (ZMod (2 ^ α)) (wa a) i := by
        simp only [v, show ¬ (boolRank Qtri + a.1 < boolRank Qtri) by omega, ↓reduceDIte,
          show boolRank Qtri + a.1 < boolRank Qtri + s by omega]
        ext; simp
      rw [hv]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => by
        cases hwa : wa a i <;> cases hx : x i <;>
          simp [hwa, hx, bitVec_apply, Cslib.BitString.bitVal]
    have hB_eq : ∀ a : Fin s,
        v ⟨boolRank Qtri + s + a.1, by omega⟩ ⬝ᵥ bitVec (ZMod (2 ^ α)) x =
          ((∑ i : Fin n, qa a i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := fun a => by
      have hv : v ⟨boolRank Qtri + s + a.1, by omega⟩ =
          fun i => ((qa a i : ℤ) : ZMod (2 ^ α)) := by
        simp only [v, show ¬ (boolRank Qtri + s + a.1 < boolRank Qtri) by omega, ↓reduceDIte,
          show ¬ (boolRank Qtri + s + a.1 < boolRank Qtri + s) by omega,
          show boolRank Qtri + s + a.1 < boolRank Qtri + s + s by omega]
        ext; simp
      rw [hv]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => by
        cases hx : x i <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
    have hL_eq : v ⟨boolRank Qtri + s + s, by omega⟩ ⬝ᵥ bitVec (ZMod (2 ^ α)) x =
        lin ⬝ᵥ bitVec (ZMod (2 ^ α)) x := by
      have hv : v ⟨boolRank Qtri + s + s, by omega⟩ = lin := by
        simp only [v, show ¬ (boolRank Qtri + s + s < boolRank Qtri) by omega, ↓reduceDIte,
          show ¬ (boolRank Qtri + s + s < boolRank Qtri + s) by omega,
          show ¬ (boolRank Qtri + s + s < boolRank Qtri + s + s) by omega]
      rw [hv]
    have hFTri_eq : FTri (fun j => v ⟨j.1, by omega⟩ ⬝ᵥ bitVec (ZMod (2 ^ α)) x) = Qtri x := by
      rw [hFTri x]; congr 1; funext j; simp [v, j.isLt]
    have hsum_tri : (∑ a : Fin s,
        ((Cint a a * triInt (∑ i : Fin n, Pint i a * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α))) =
        ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α)) + Qtri x +
        ∑ a : Fin s,
          (((Cint a a / 2 : ℤ) : ZMod (2 ^ α)) *
            ((∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) *
            (((∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) - 1) +
          ((Cint a a : ℤ) : ZMod (2 ^ α)) *
            (2 * ((∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) *
              ((∑ i : Fin n, qa a i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) +
            2 * ((∑ i : Fin n, qa a i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) *
              ((∑ i : Fin n, qa a i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) -
            ((∑ i : Fin n, qa a i * bitVec ℤ x i : ℤ) : ZMod (2 ^ α)))) := by
      rw [← hQtri x, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hy_split a, htri_parity]
      push_cast
      have hwkeep : (if Cint a a % 2 = 1 then
            ((triInt (∑ i : Fin n, bitVec ℤ (wa a) i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α))
          else 0) =
          ((triInt (∑ i : Fin n, bitVec ℤ (wKeep a) i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α)) := by
        by_cases hodd : Cint a a % 2 = 1
        · simp [wKeep, hodd]
        · simp [wKeep, hodd, bitVec_apply, Cslib.BitString.bitVal, triInt]
      rw [hwkeep]
    dsimp only [Q₀, F]
    rw [eval_of_mem_lowDegree_two hf x, hoff_cast, hd x]
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hFTri_eq, hA_eq, hB_eq, hL_eq]
    have hY_eq : ∀ a : Fin s,
        (∑ i : Fin n, ((bitVec ℤ (wa a) i : ℤ) : ZMod (2 ^ α)) *
            ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) +
          2 * (∑ i : Fin n, ((qa a i : ℤ) : ZMod (2 ^ α)) *
            ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) =
        ∑ i : Fin n, ((Pint i a : ℤ) : ZMod (2 ^ α)) *
          ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := fun a => by
      have h := congrArg (Int.cast : ℤ → ZMod (2 ^ α)) (hy_split a)
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] using h.symm
    simp_rw [hY_eq]
    have hlin_comb : lin ⬝ᵥ bitVec (ZMod (2 ^ α)) x =
        (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
          bitVec (ZMod (2 ^ α)) x i) +
        ∑ i : Fin n, ((d i : ℤ) : ZMod (2 ^ α)) * ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α)) := by
      simp only [dotProduct, lin, add_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by
        cases hx : x i <;> simp [hx, bitVec_apply, Cslib.BitString.bitVal]
    have hsum_tri' : (∑ a : Fin s, ((Cint a a : ℤ) : ZMod (2 ^ α)) *
        ((triInt (∑ i : Fin n, Pint i a * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α))) =
        ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α)) + Qtri x +
        ∑ a : Fin s,
          (((Cint a a / 2 : ℤ) : ZMod (2 ^ α)) *
            (∑ i : Fin n, ((bitVec ℤ (wa a) i : ℤ) : ZMod (2 ^ α)) *
              ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) *
            ((∑ i : Fin n, ((bitVec ℤ (wa a) i : ℤ) : ZMod (2 ^ α)) *
              ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) - 1) +
          ((Cint a a : ℤ) : ZMod (2 ^ α)) *
            (2 * (∑ i : Fin n, ((bitVec ℤ (wa a) i : ℤ) : ZMod (2 ^ α)) *
              ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) *
              (∑ i : Fin n, ((qa a i : ℤ) : ZMod (2 ^ α)) *
                ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) +
            2 * (∑ i : Fin n, ((qa a i : ℤ) : ZMod (2 ^ α)) *
              ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) *
              (∑ i : Fin n, ((qa a i : ℤ) : ZMod (2 ^ α)) *
                ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))) -
            (∑ i : Fin n, ((qa a i : ℤ) : ZMod (2 ^ α)) *
              ((bitVec ℤ x i : ℤ) : ZMod (2 ^ α))))) := by
      simpa only [Int.cast_sum, Int.cast_mul] using hsum_tri
    rw [hlin_comb, hsum_tri']
    ring
  exact hleR.trans (by omega)

/-- **Even prime-power low-rigidity structure theorem** (for all `α : ℕ`). -/
theorem even_lowRigidity_decomp {α n : ℕ}
    {f : Cslib.BitString n → ZMod (2 ^ α)}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod (2 ^ α)) (Fin n) 2) :
    let s := diagRigidity (quadOffDiagMatrix f)
    ∃ (w : Cslib.BitString n) (Q₀ : Cslib.BitString n → ZMod (2 ^ α)),
      boolRank Q₀ ≤ 5 * s + 1 ∧
      ∀ x : Cslib.BitString n,
        f x = ((triInt (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) : ℤ) : ZMod (2 ^ α)) + Q₀ x := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    refine ⟨fun _ => false, fun _ => 0, ?_, fun _ => Subsingleton.elim _ _⟩
    exact (boolRank_le_of_factors ⟨Fin.elim0, fun _ => 0, fun _ => rfl⟩).trans (Nat.zero_le _)
  · obtain ⟨w, Q₀, _, hQ, _, _, heq⟩ := even_lowRigidity_decomp_with_diag hα hf
    exact ⟨w, Q₀, hQ, heq⟩

/-- **Compiling counterexample to literal Proposition 4.3 (`or_poly.tex:319-325`)**:
Over `ZMod 3`, for `n = 3`, `r = 0`, and `f(x₀, x₁, x₂) = x₀ x₁ + x₂`, `quadOffDiagMatrix f` is
trivially `0`-diagonal rigid (`IsDiagonalRigid 0`), yet `boolRank f = 2 > 0 + 1`. -/
theorem prop_rr2_literal_counterexample :
    let f : Cslib.BitString 3 → ZMod 3 := fun x =>
      bitVec (ZMod 3) x 0 * bitVec (ZMod 3) x 1 + bitVec (ZMod 3) x 2
    f ∈ Cslib.BitString.lowDegree (ZMod 3) (Fin 3) 2 ∧
      IsDiagonalRigid 0 (quadOffDiagMatrix f) ∧
      boolRank f = 2 := by
  intro f
  have hmem : f ∈ Cslib.BitString.lowDegree (ZMod 3) (Fin 3) 2 := by
    have h01_eq : (fun x : Cslib.BitString 3 => bitVec (ZMod 3) x 0 * bitVec (ZMod 3) x 1) =
        Cslib.BitString.monomial (ZMod 3) ({0, 1} : Finset (Fin 3)) := by
      funext x
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [bitVec_apply, Cslib.BitString.bitVal, Cslib.BitString.monomial_apply, h0, h1]
    have h2_eq : (fun x : Cslib.BitString 3 => bitVec (ZMod 3) x 2) =
        Cslib.BitString.monomial (ZMod 3) ({2} : Finset (Fin 3)) := by
      funext x
      cases h2 : x 2 <;>
        simp [bitVec_apply, Cslib.BitString.bitVal, Cslib.BitString.monomial_apply, h2]
    have h01 : (fun x : Cslib.BitString 3 => bitVec (ZMod 3) x 0 * bitVec (ZMod 3) x 1) ∈
        Cslib.BitString.lowDegree (ZMod 3) (Fin 3) 2 := by
      rw [h01_eq]
      exact Cslib.BitString.monomial_mem_lowDegree (by decide)
    have h2 : (fun x : Cslib.BitString 3 => bitVec (ZMod 3) x 2) ∈
        Cslib.BitString.lowDegree (ZMod 3) (Fin 3) 2 := by
      rw [h2_eq]
      exact Cslib.BitString.monomial_mem_lowDegree (by decide)
    exact (Cslib.BitString.lowDegree (ZMod 3) (Fin 3) 2).add_mem h01 h2
  have hrig0 : IsDiagonalRigid 0 (quadOffDiagMatrix f) := fun _ => Nat.zero_le _
  have hle2 : boolRank f ≤ 2 := by
    refine boolRank_le_of_factors ⟨![![1, 1, 0], ![0, 0, 1]],
      fun y => (if y 0 = 2 then 1 else 0) + y 1, fun x => ?_⟩
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp only [f, bitVec_apply, Cslib.BitString.bitVal, dotProduct, Fin.sum_univ_three,
        hx0, hx1, hx2]
      <;> decide
  have hgt1 : ¬ boolRank f ≤ 1 := by
    intro hle1
    obtain ⟨v, F, hF⟩ := factorsThroughBoolLinear_boolRank (by omega : 1 ≤ 3) f
    have hcases : boolRank f = 0 ∨ boolRank f = 1 := by omega
    rcases hcases with h0 | h1
    · have heq : f ![false, false, false] = f ![false, false, true] := by
        rw [hF ![false, false, false], hF ![false, false, true]]
        congr 1; funext i; exact absurd i.isLt (by omega)
      have hne : f ![false, false, false] ≠ f ![false, false, true] := by decide
      exact hne heq
    · let idx0 : Fin (boolRank f) := ⟨0, by omega⟩
      have hfun : ∀ x : Cslib.BitString 3,
          (fun i : Fin (boolRank f) => v i ⬝ᵥ bitVec (ZMod 3) x) =
            fun _ => v idx0 ⬝ᵥ bitVec (ZMod 3) x := fun x =>
        funext fun j => by
          have hj : j = idx0 := Fin.ext (by have := j.isLt; omega)
          rw [hj]
      set a : ZMod 3 := v idx0 0
      set b : ZMod 3 := v idx0 1
      set c : ZMod 3 := v idx0 2
      have hF0 : F (fun _ => 0) = 0 := by
        have h := hF ![false, false, false]
        rw [hfun] at h
        simpa [f, bitVec_apply, Cslib.BitString.bitVal, dotProduct, Fin.sum_univ_three] using h.symm
      have hFa : F (fun _ => a) = 0 := by
        have h := hF ![true, false, false]
        rw [hfun] at h
        simpa [f, a, bitVec_apply, Cslib.BitString.bitVal, dotProduct, Fin.sum_univ_three] using
          h.symm
      have hFb : F (fun _ => b) = 0 := by
        have h := hF ![false, true, false]
        rw [hfun] at h
        simpa [f, b, bitVec_apply, Cslib.BitString.bitVal, dotProduct, Fin.sum_univ_three] using
          h.symm
      have hFab : F (fun _ => a + b) = 1 := by
        have h := hF ![true, true, false]
        rw [hfun] at h
        simpa [f, a, b, bitVec_apply, Cslib.BitString.bitVal, dotProduct, Fin.sum_univ_three] using
          h.symm
      have hFabc : F (fun _ => a + b + c) = 2 := by
        have h := hF ![true, true, true]
        rw [hfun] at h
        have h11 : (1 : ZMod 3) + 1 = 2 := by decide
        simpa [f, a, b, c, bitVec_apply, Cslib.BitString.bitVal, dotProduct,
          Fin.sum_univ_three, h11]
          using h.symm
      have h0_ne_ab : (0 : ZMod 3) ≠ a + b := fun h => by
        have : (0 : ZMod 3) = 1 := by rw [← hF0, h, hFab]
        exact absurd this (by decide)
      have h0_ne_abc : (0 : ZMod 3) ≠ a + b + c := fun h => by
        have : (0 : ZMod 3) = 2 := by rw [← hF0, h, hFabc]
        exact absurd this (by decide)
      have hab_ne_abc : a + b ≠ a + b + c := fun h => by
        have : (1 : ZMod 3) = 2 := by rw [← hFab, h, hFabc]
        exact absurd this (by decide)
      have ha_ne_ab : a ≠ a + b := fun h => by
        have : (0 : ZMod 3) = 1 := by rw [← hFa, h, hFab]
        exact absurd this (by decide)
      have ha_ne_abc : a ≠ a + b + c := fun h => by
        have : (0 : ZMod 3) = 2 := by rw [← hFa, h, hFabc]
        exact absurd this (by decide)
      have hb_ne_ab : b ≠ a + b := fun h => by
        have : (0 : ZMod 3) = 1 := by rw [← hFb, h, hFab]
        exact absurd this (by decide)
      have hb_ne_abc : b ≠ a + b + c := fun h => by
        have : (0 : ZMod 3) = 2 := by rw [← hFb, h, hFabc]
        exact absurd this (by decide)
      have hcontra : ∀ x y z : ZMod 3,
          (0 : ZMod 3) ≠ x + y → (0 : ZMod 3) ≠ x + y + z → x + y ≠ x + y + z →
            x ≠ x + y → x ≠ x + y + z → y ≠ x + y → y ≠ x + y + z → False := by decide
      exact hcontra a b c h0_ne_ab h0_ne_abc hab_ne_abc ha_ne_ab ha_ne_abc hb_ne_ab hb_ne_abc
  exact ⟨hmem, hrig0, by omega⟩

end Papers.arxiv_1509_08896
