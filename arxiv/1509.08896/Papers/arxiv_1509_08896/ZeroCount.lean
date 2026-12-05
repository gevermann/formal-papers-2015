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

public import Papers.arxiv_1509_08896.HighRank
public import Papers.arxiv_1509_08896.LowRank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units

/-!
# Zero-counting character identities and diagonal-rigidity low-rank bridge (Sections 2 & 5)

This module proves the Fourier zero-counting identities and unified low-rank bridge used in the
proof of Theorem 1.2 in Holden Lee, *"Quadratic polynomials of small modulus cannot represent OR"*
(`arXiv:1509.08896`) unconditionally under standard Lean axioms:

* `card_zeros_eq_expect_stdAddChar` and `card_zeros_eq_one_div_add_expect_stdAddChar` (`eq:ct`):
  character-orthogonality formula for the fraction of Boolean zeros of `f : {0, 1}^n → ZMod m`.
* `card_zeros_split_factor` (`eq:split`): factoring `m = m₁ * m₂` to separate `m₁ ∣ j` terms into
  the zero count modulo `m₂`.
* `card_zeros_ge_two_of_diagRigidity` and `card_zeros_ge_of_diagRigidity`: unified low-rank zero
  lower bounds in terms of `diagRigidity` across all prime powers `q ‖ m` (both odd and even).
* `exists_decreasing_equiv`: sorting a finite set in decreasing order of an `ℕ`-valued weight.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators Matrix

/-! ### 1. Zero-counting character identities (`eq:ct` and `eq:split`) -/

/-- Character orthogonality on `ZMod m`: `∑ j : ZMod m, e_m(j * y) = if y = 0 then m else 0`. -/
private lemma sum_stdAddChar_mul_eq_ite {m : ℕ} [NeZero m] (y : ZMod m) :
    (∑ j : ZMod m, ZMod.stdAddChar (j * y)) = if y = 0 then (m : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [ZMod.card]
  · simp only [hy, ↓reduceIte]
    have hne1 : ZMod.stdAddChar y ≠ (1 : ℂ) := by
      intro h1
      have hbd := norm_one_add_stdAddChar_div_two_le hy
      rw [h1] at hbd
      have hnorm : ‖((1 : ℂ) + 1) / 2‖ = 1 := by norm_num
      rw [hnorm] at hbd
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := NeZero.ne m; exact_mod_cast (by omega : 0 < m)
      have hinv : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
      linarith
    have hshift : ZMod.stdAddChar y * ∑ j : ZMod m, ZMod.stdAddChar (j * y) =
        ∑ j : ZMod m, ZMod.stdAddChar (j * y) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : ZMod m,
          ZMod.stdAddChar y * ZMod.stdAddChar (j * y) = ZMod.stdAddChar ((j + 1) * y) := fun j => by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)
    have hmul0 : (ZMod.stdAddChar y - 1) * ∑ j : ZMod m, ZMod.stdAddChar (j * y) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- **Equation (`eq:ct`, `or_poly.tex:147-152`)**: For any `m ≥ 1` and `f : {0, 1}^n → ZMod m`,
`(1 / 2^n) * #{x | f x = 0} = (1 / m) * ∑_{j : ZMod m} 𝔼_x e_m(j * f(x))`. -/
theorem card_zeros_eq_expect_stdAddChar {n m : ℕ} (hm : 1 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      (1 / (m : ℂ)) * ∑ j : ZMod m, 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n : (Fintype.card (Cslib.BitString n) : ℂ) = (2 : ℂ) ^ n := by
    rw [card_bitString]
    norm_cast
  simp_rw [Fintype.expect_eq_sum_div_card, h2n, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Cslib.BitString n,
      (∑ j : ZMod m, ZMod.stdAddChar (j * f x)) = if f x = 0 then (m : ℂ) else 0 :=
    fun x => sum_stdAddChar_mul_eq_ite (f x)
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp [hm0]

/-- **Equation (`eq:ct`, split `j = 0` form)**:
`(1 / 2^n) * #{x | f x = 0} = 1/m + (1/m) * ∑_{j ≠ 0} 𝔼_x e_m(j * f(x))`. -/
theorem card_zeros_eq_one_div_add_expect_stdAddChar {n m : ℕ} (hm : 1 ≤ m)
    (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      (1 / (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.erase (0 : ZMod m),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
  have : NeZero m := ⟨by omega⟩
  rw [card_zeros_eq_expect_stdAddChar hm f,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod m))]
  have h0 : (𝔼 x : Cslib.BitString n, ZMod.stdAddChar ((0 : ZMod m) * f x)) = 1 := by
    simp [AddChar.map_zero_eq_one]
  rw [h0, mul_add, mul_one]

/-- Key scaling identity for `ZMod.stdAddChar`: for `m = m₁ * m₂` (`m₁, m₂ ≥ 1`),
`e_m((m₁ * k.val) * y) = e_{m₂}(k * (y mod m₂))`. -/
private lemma stdAddChar_mul_factor {m m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm : m = m₁ * m₂) (k : ZMod m₂) (y : ZMod m) :
    have : NeZero m := ⟨by rw [hm]; positivity⟩
    have : NeZero m₂ := ⟨by omega⟩
    ZMod.stdAddChar (((m₁ * k.val : ℕ) : ZMod m) * y) =
      ZMod.stdAddChar (k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) y) := by
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have : NeZero m₂ := ⟨by omega⟩
  dsimp only
  have hL : ((m₁ * k.val : ℕ) : ZMod m) * y = (((m₁ * k.val * y.val : ℕ) : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; ring
  have hR : k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) y =
      (((k.val * y.val : ℕ) : ℤ) : ZMod m₂) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val y]
    rw [map_natCast]; push_cast; ring
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₂0 : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) = (m₁ : ℂ) * (m₂ : ℂ) := by exact_mod_cast hm
  push_cast
  rw [hmC]
  field_simp [hm₁0, hm₂0]

/-- **Equation (`eq:split`, `or_poly.tex:553-560`)**: For `m = m₁ * m₂` (`m₁, m₂ ≥ 1`),
`(1 / 2^n) * #{x | f x = 0} = (1 / m) * ∑_{¬(m₁ ∣ j.val)} 𝔼_x e_m(j * f x) +
  (1 / (m₁ * 2^n)) * #{x | f x ≡ 0 (mod m₂)}`. -/
theorem card_zeros_split_factor {n m m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm : m = m₁ * m₂) (f : Cslib.BitString n → ZMod m) :
    have : NeZero m := ⟨by rw [hm]; positivity⟩
    have : NeZero m₂ := ⟨by omega⟩
    (((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℂ) / ((2 : ℂ) ^ n)) =
      ((1 / (m : ℂ)) *
        ∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) +
      (1 / ((m₁ : ℂ) * (2 : ℂ) ^ n)) *
        ((Finset.univ.filter fun x : Cslib.BitString n =>
          ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x) = 0).card : ℂ) := by
  classical
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have : NeZero m₂ := ⟨by omega⟩
  rw [card_zeros_eq_expect_stdAddChar (by rw [hm]; nlinarith) f]
  have hsplit_sum : (∑ j : ZMod m, 𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) =
      (∑ j ∈ Finset.univ.filter (fun j : ZMod m => ¬ (m₁ ∣ j.val)),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) +
      ∑ j ∈ Finset.univ.filter (fun j : ZMod m => m₁ ∣ j.val),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ZMod m => m₁ ∣ j.val) _).symm
  rw [hsplit_sum, mul_add]
  congr 1
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : ZMod m => m₁ ∣ j.val),
        𝔼 x : Cslib.BitString n, ZMod.stdAddChar (j * f x)) =
      ∑ k : ZMod m₂, 𝔼 x : Cslib.BitString n,
        ZMod.stdAddChar (k * ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x)) := by
    refine (Finset.sum_bij (fun (k : ZMod m₂) _ => ((m₁ * k.val : ℕ) : ZMod m)) ?_ ?_ ?_ ?_).symm
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : m₁ * k.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) (by omega)
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right m₁ k.val
    · intro k₁ _ k₂ _ heq
      have hlt₁ : m₁ * k₁.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₁) (by omega)
      have hlt₂ : m₁ * k₂.val < m := by
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₂) (by omega)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have hkval : k₁.val = k₂.val := Nat.eq_of_mul_eq_mul_left (by omega) hval
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hkval]
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨q, hq⟩
      have hqlt : q < m₂ := by
        have hjlt : j.val < m₁ * m₂ := hm ▸ ZMod.val_lt j
        rw [hq] at hjlt
        exact Nat.lt_of_mul_lt_mul_left hjlt
      refine ⟨(q : ZMod m₂), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    · intro k _
      refine Finset.expect_congr rfl fun x _ => (stdAddChar_mul_factor hm₁ hm₂ hm k (f x)).symm
  rw [hbij]
  have hct₂ := card_zeros_eq_expect_stdAddChar hm₂
    (fun x => ZMod.castHom (hm ▸ dvd_mul_left m₂ m₁) (ZMod m₂) (f x))
  have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₂0 : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfact : (1 / (m : ℂ)) = (1 / (m₁ : ℂ)) * (1 / (m₂ : ℂ)) := by
    rw [hm]; push_cast; field_simp [hm₁0, hm₂0]
  rw [hfact, mul_assoc, ← hct₂]
  field_simp [hm₁0, h2n0]

/-! ### 2. Unit scaling, modulus reduction by `gcd`, and `diagRigidity` low-rank bridge -/

/-- Multiplying a matrix by a unit over `ZMod q` preserves `diagRigidity`. -/
theorem diagRigidity_smul_unit {q n : ℕ} (u : (ZMod q)ˣ)
    (B : Matrix (Fin n) (Fin n) (ZMod q)) :
    diagRigidity ((u : ZMod q) • B) = diagRigidity B := by
  have hrank_unit : ∀ (c : (ZMod q)ˣ) (M : Matrix (Fin n) (Fin n) (ZMod q)),
      matrixRank ((c : ZMod q) • M) = matrixRank M := fun c M => by
    have hcol : colSpace ((c : ZMod q) • M) = colSpace M := by
      ext y
      simp only [mem_colSpace_iff, Matrix.smul_mulVec]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨(c : ZMod q) • x, by rw [Matrix.mulVec_smul]⟩
      · rintro ⟨x, rfl⟩
        refine ⟨(c⁻¹ : (ZMod q)ˣ).1 • x, ?_⟩
        rw [Matrix.mulVec_smul, smul_smul]
        change (c * c⁻¹ : (ZMod q)ˣ).1 • (M *ᵥ x) = M *ᵥ x
        simp
    rw [matrixRank_eq_groupRank_colSpace, hcol, ← matrixRank_eq_groupRank_colSpace]
  have hle : ∀ (c : (ZMod q)ˣ) (M : Matrix (Fin n) (Fin n) (ZMod q)),
      diagRigidity ((c : ZMod q) • M) ≤ diagRigidity M := fun c M => by
    obtain ⟨D, hD⟩ := exists_diagonal_matrixRank_eq_diagRigidity M
    have h1 := isDiagonalRigid_diagRigidity ((c : ZMod q) • M) ((c : ZMod q) • D)
    have hsum : (c : ZMod q) • M + Matrix.diagonal ((c : ZMod q) • D) =
        (c : ZMod q) • (M + Matrix.diagonal D) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal, mul_add]
      · simp [hij, Matrix.diagonal]
    rw [hsum, hrank_unit c, hD] at h1
    exact h1
  refine le_antisymm (hle u B) ?_
  have hinv := hle u⁻¹ ((u : ZMod q) • B)
  have hcancel : (u⁻¹ : (ZMod q)ˣ).1 • ((u : ZMod q) • B) = B := by
    rw [smul_smul]; change (u⁻¹ * u : (ZMod q)ˣ).1 • B = B; simp
  rwa [hcancel] at hinv

/-- Reducing `e_m(j * f x)` to modulus `m' = m / gcd(m, j.val)` with coprime multiplier `j'`. -/
theorem stdAddChar_mul_eq_div_gcd {m : ℕ} [NeZero m] (j y : ZMod m) :
    let g := Nat.gcd m j.val
    let m' := m / g
    let j' := j.val / g
    have : NeZero m' := ⟨by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hgle : g ≤ m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m j.val)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm_pos
      exact (Nat.div_pos hgle hg_pos).ne'⟩
    ZMod.stdAddChar (j * y) =
      ZMod.stdAddChar ((j' : ZMod m') *
        ZMod.castHom (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m j.val)) (ZMod m') y) := by
  intro g m' j'
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm_pos
  have hgm : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m j.val)
  have hgj : g * j' = j.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right m j.val)
  have hm'_pos : 0 < m' := by nlinarith
  have : NeZero m' := ⟨hm'_pos.ne'⟩
  dsimp only
  have hL : j * y = (((j.val * y.val : ℕ) : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val y]
    push_cast; ring
  have hR : (j' : ZMod m') *
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m j.val)) (ZMod m') y =
      (((j' * y.val : ℕ) : ℤ) : ZMod m') := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]; push_cast; ring
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hm'0 : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
  have hgmC : (m : ℂ) = (g : ℂ) * (m' : ℂ) := by exact_mod_cast hgm.symm
  have hgjC : (j.val : ℂ) = (g : ℂ) * (j' : ℂ) := by exact_mod_cast hgj.symm
  push_cast
  rw [hgmC, hgjC]
  field_simp [hg0, hm'0]

/-- Helper: Chinese remainder theorem check for `ZMod m`. -/
private lemma zmod_eq_zero_of_forall_modPrimePow {m : ℕ} (hm : 1 ≤ m) (a : ZMod m)
    (h : ∀ p : m.primeFactors,
      ZMod.castHom (Nat.ordProj_dvd m p.1) (ZMod (primePowMod m p.1)) a = 0) :
    a = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  have hprod : ∏ p ∈ m.primeFactors, primePowMod m p = m := by
    have hfac := Nat.factorization_prod_pow_eq_self (f := m.factorization) (fun p hp =>
      Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp))
    have hne : m.factorization.prod (· ^ ·) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)).ne_zero
    have heq := Nat.factorization_inj hne (by omega : m ≠ 0) hfac
    simpa [Finsupp.prod, primePowMod_eq, Nat.support_factorization] using heq
  have hdvd_prod : (∏ p ∈ m.primeFactors, primePowMod m p) ∣ a.val := by
    have haux : ∀ s : Finset ℕ, s ⊆ m.primeFactors → (∏ p ∈ s, primePowMod m p) ∣ a.val := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert q s hq ih =>
        intro hsub
        rw [Finset.prod_insert hq]
        have hqm : q ∈ m.primeFactors := hsub (Finset.mem_insert_self q s)
        have hs : s ⊆ m.primeFactors := (Finset.subset_insert q s).trans hsub
        have hdvdq : primePowMod m q ∣ a.val := by
          have h0 := h ⟨q, hqm⟩
          rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at h0
          exact h0
        have hcop : Nat.Coprime (primePowMod m q) (∏ p ∈ s, primePowMod m p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqm)
              (Nat.prime_of_mem_primeFactors (hs hp))).mpr (fun heq => hq (heq ▸ hp))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd hdvdq (ih hs)
    exact haux m.primeFactors Finset.Subset.rfl
  rwa [hprod] at hdvd_prod

/-- Unified low-rank system extraction over modulus `2 * m` from `diagRigidity` across all prime
powers `q ‖ m` (handling BOTH odd and even prime powers seamlessly). -/
private lemma exists_linearSystem_two_mul_of_diagRigidity {n m : ℕ} (hm : 2 ≤ m)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hf0 : f (fun _ => false) = 0) :
    ∃ (r : (2 * m).primeFactors → ℕ)
      (v : ∀ p : (2 * m).primeFactors, Fin (r p) → Fin n → ZMod (primePowMod (2 * m) p.1)),
      (∑ p : (2 * m).primeFactors, r p) =
        ∑ p : m.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) + 1) ∧
      (linearSystemSolns r v).card ≤
        (Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card := by
  classical
  set M := 2 * m
  have hprime_eq : ∀ p : M.primeFactors, p.1 ∈ m.primeFactors →
      (p.1 ≠ 2 → primePowMod M p.1 = primePowMod m p.1) ∧
      (p.1 = 2 → primePowMod M p.1 = 2 ^ (m.factorization 2 + 1)) := fun p _ => by
    have hfac : M.factorization p.1 = (2 : ℕ).factorization p.1 + m.factorization p.1 := by
      simp [M, Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : m ≠ 0)]
    constructor
    · intro hp2
      have h2fac : (2 : ℕ).factorization p.1 = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2]
      simp [primePowMod_eq, hfac, h2fac]
    · intro hp2
      have h2fac : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
      rw [hp2] at hfac
      rw [primePowMod_eq, hp2, hfac, h2fac, add_comm]
  let r : M.primeFactors → ℕ := fun p =>
    if hp : p.1 ∈ m.primeFactors then
      diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨p.1, hp⟩)) + 1
    else 0
  have hbuild : ∀ p : M.primeFactors,
      ∃ v : Fin (r p) → Fin n → ZMod (primePowMod M p.1),
        ∀ x : Cslib.BitString n,
          (∀ j : Fin (r p), v j ⬝ᵥ bitVec (ZMod (primePowMod M p.1)) x = 0) →
          ∀ hp : p.1 ∈ m.primeFactors, modPrimePow f ⟨p.1, hp⟩ x = 0 := by
    rintro ⟨pv, hpM⟩
    by_cases hp : pv ∈ m.primeFactors
    · have hprime : pv.Prime := Nat.prime_of_mem_primeFactors hp
      have hfq_deg : modPrimePow f ⟨pv, hp⟩ ∈
          Cslib.BitString.lowDegree (ZMod (primePowMod m pv)) (Fin n) 2 :=
        mem_lowDegree_map_castHom (Nat.ordProj_dvd m pv) hf
      have hfq0 : modPrimePow f ⟨pv, hp⟩ (fun _ => false) = 0 := by
        simp [modPrimePow_apply, hf0]
      have hrp : r ⟨pv, hpM⟩ = diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨pv, hp⟩)) + 1 := by
        simp only [r, hp, ↓reduceDIte]
      by_cases hp2 : pv = 2
      · subst hp2
        have hqM : primePowMod M 2 = 2 ^ (m.factorization 2 + 1) :=
          (hprime_eq ⟨2, hpM⟩ hp).2 rfl
        have hqm : primePowMod m 2 = 2 ^ (m.factorization 2) := rfl
        let f2 : Cslib.BitString n → ZMod (2 ^ m.factorization 2) :=
          fun x => cast (congrArg ZMod hqm) (modPrimePow f ⟨2, hp⟩ x)
        have hf2_deg : f2 ∈ Cslib.BitString.lowDegree (ZMod (2 ^ m.factorization 2)) (Fin n) 2 :=
          hfq_deg
        obtain ⟨u, F, hF⟩ := exists_factors_two_mul_of_diagRigidity hf2_deg
        have hdiag_eq : diagRigidity (quadOffDiagMatrix f2) =
            diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨2, hp⟩)) := rfl
        let eIdx : Fin (r ⟨2, hpM⟩) ≃ Fin (diagRigidity (quadOffDiagMatrix f2) + 1) :=
          (Fin.castOrderIso (by omega : r ⟨2, hpM⟩ =
            diagRigidity (quadOffDiagMatrix f2) + 1)).toEquiv
        let v : Fin (r ⟨2, hpM⟩) → Fin n → ZMod (primePowMod M 2) := fun j i =>
          cast (congrArg ZMod hqM.symm) (u (eIdx j) i)
        refine ⟨v, fun x hv hp' => ?_⟩
        have hsub : (⟨2, hp'⟩ : m.primeFactors) = ⟨2, hp⟩ := rfl
        rw [hsub]
        have hu0 : ∀ k : Fin (diagRigidity (quadOffDiagMatrix f2) + 1),
            u k ⬝ᵥ bitVec (ZMod (2 ^ (m.factorization 2 + 1))) x = 0 := by
          intro k
          have hvk := hv (eIdx.symm k)
          have heq_v : v (eIdx.symm k) = fun i => cast (congrArg ZMod hqM.symm) (u k i) := by
            funext i; simp [v]
          rw [heq_v] at hvk
          have htr : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (w : Fin n → ZMod q₂),
              (fun i => cast (congrArg ZMod hq.symm) (w i)) ⬝ᵥ bitVec (ZMod q₁) x = 0 →
              w ⬝ᵥ bitVec (ZMod q₂) x = 0 := by
            rintro q₁ _ rfl w hw; exact hw
          exact htr _ _ hqM (u k) hvk
        have hf2x : f2 x = f2 (fun _ => false) := by
          rw [hF x, hF (fun _ => false)]
          congr 1; funext k
          rw [hu0 k]
          simp [bitVec_apply, Cslib.BitString.bitVal, dotProduct]
        have hf20 : f2 (fun _ => false) = 0 := hfq0
        exact hf2x.trans hf20
      · have hqM : primePowMod M pv = primePowMod m pv := (hprime_eq ⟨pv, hpM⟩ hp).1 hp2
        have hbr := boolRank_le_diagRigidity_add_one hprime hp2 hfq_deg
        obtain ⟨u, F, hF⟩ := factorsThroughBoolLinear_boolRank
          (Nat.one_le_pow _ _ hprime.pos) (modPrimePow f ⟨pv, hp⟩)
        let v : Fin (r ⟨pv, hpM⟩) → Fin n → ZMod (primePowMod M pv) := fun j i =>
          if h : j.1 < boolRank (modPrimePow f ⟨pv, hp⟩) then
            cast (congrArg ZMod hqM.symm) (u ⟨j.1, h⟩ i)
          else 0
        refine ⟨v, fun x hv hp' => ?_⟩
        have hsub : (⟨pv, hp'⟩ : m.primeFactors) = ⟨pv, hp⟩ := rfl
        rw [hsub, ← hfq0, hF x, hF (fun _ => false)]
        congr 1; funext k
        have hklt : k.1 < r ⟨pv, hpM⟩ := by
          rw [hrp]; exact lt_of_lt_of_le k.2 hbr
        have hvk := hv ⟨k.1, hklt⟩
        have heq_v : v ⟨k.1, hklt⟩ = fun i => cast (congrArg ZMod hqM.symm) (u k i) := by
          funext i; dsimp only [v]; split_ifs with h
          · rfl
          · exact (h k.2).elim
        rw [heq_v] at hvk
        have htr : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂) (w : Fin n → ZMod q₂),
            (fun i => cast (congrArg ZMod hq.symm) (w i)) ⬝ᵥ bitVec (ZMod q₁) x = 0 →
            w ⬝ᵥ bitVec (ZMod q₂) x = 0 := by
          rintro q₁ _ rfl w hw; exact hw
        have huk0 : u k ⬝ᵥ bitVec (ZMod (primePowMod m pv)) x = 0 := htr _ _ hqM (u k) hvk
        change u k ⬝ᵥ bitVec (ZMod (primePowMod m pv)) x = _
        rw [huk0]
        simp [bitVec_apply, Cslib.BitString.bitVal, dotProduct]
    · refine ⟨fun _ _ => 0, fun _ _ hp' => (hp hp').elim⟩
  choose v hv using hbuild
  refine ⟨r, v, ?_, ?_⟩
  · have hsub : m.primeFactors ⊆ M.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 2, by omega⟩
    have hsum_eq : ∑ p : M.primeFactors, r p =
        ∑ p ∈ (Finset.univ : Finset M.primeFactors).filter (fun p => p.1 ∈ m.primeFactors),
          r p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpnot => ?_
      have hp' : p.1 ∉ m.primeFactors := by simpa using hpnot
      simp only [r, hp', ↓reduceDIte]
    rw [hsum_eq]
    refine Finset.sum_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : m.primeFactors))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : m.primeFactors → ℕ) h))
      (fun p _ => ⟨⟨p.1, hsub p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      (fun p hp => by simp only [r, (Finset.mem_filter.mp hp).2, ↓reduceDIte])
  · refine Finset.card_le_card fun x hx => ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine zmod_eq_zero_of_forall_modPrimePow (by omega) (f x) fun p => ?_
    have hpM : p.1 ∈ M.primeFactors := by
      rw [Nat.mem_primeFactors]
      have hp := Nat.mem_primeFactors.mp p.2
      exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 2, by omega⟩
    exact hv ⟨p.1, hpM⟩ x (fun j => (Finset.mem_filter.mp hx).2 ⟨p.1, hpM⟩ j) p.2

/-- Low-rank zero lower bound (Part 1, `≥ 2` zeros) in terms of `diagRigidity` across `q ‖ m`. -/
theorem card_zeros_ge_two_of_diagRigidity {n m : ℕ} (hm : 2 ≤ m) (hn1 : 1 ≤ n)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hf0 : f (fun _ => false) = 0)
    (hn : (2 * m : ℝ) *
      ((∑ p : m.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) + 1) : ℕ) : ℝ) *
      Real.logb 2 (2 * m : ℝ) ≤ (n : ℝ)) :
    2 ≤ (Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card := by
  obtain ⟨r, v, hsum, hle⟩ := exists_linearSystem_two_mul_of_diagRigidity hm hf hf0
  have hge := card_linearSystem_solns_ge_two (by omega : 2 ≤ 2 * m) hn1 r v (by
    rw [hsum]; simpa [Nat.cast_mul, Nat.cast_ofNat] using hn)
  exact hge.trans hle

/-- Low-rank zero lower bound (Part 2, quantitative) in terms of `diagRigidity` across `q ‖ m`. -/
theorem card_zeros_ge_of_diagRigidity {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hf0 : f (fun _ => false) = 0) :
    (2 : ℝ) ^ ((n : ℝ) - (2 * m : ℝ) *
      ((∑ p : m.primeFactors, (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) + 1) : ℕ) : ℝ) *
      Real.logb 2 (2 * m : ℝ) * Real.logb 2 (n : ℝ)) ≤
      ((Finset.univ.filter fun x : Cslib.BitString n => f x = 0).card : ℝ) := by
  obtain ⟨r, v, hsum, hle⟩ := exists_linearSystem_two_mul_of_diagRigidity hm hf hf0
  have hge := card_linearSystem_solns_ge (by omega : 2 ≤ 2 * m) hn r v
  rw [hsum] at hge
  have hcast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
  rw [hcast] at hge
  exact hge.trans (by exact_mod_cast hle)

/-! ### 3. Sorting a finite set in decreasing order of a weight function -/

/-- Any finite set `s : Finset α` admits an enumeration `e : Fin s.card ≃ s` sorted in decreasing
order of `w : α → ℕ`. -/
theorem exists_decreasing_equiv {α : Type*} (w : α → ℕ) :
    ∀ s : Finset α, ∃ e : Fin s.card ≃ s,
      ∀ i j : Fin s.card, i ≤ j → w (e j).1 ≤ w (e i).1 := by
  classical
  intro s
  induction hcard : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    refine ⟨⟨fun i => Fin.elim0 i, fun x => (Finset.notMem_empty x.1 x.2).elim,
      fun i => Fin.elim0 i, fun x => (Finset.notMem_empty x.1 x.2).elim⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s w hne
    let s' := s.erase a
    have hcard' : s'.card = k := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    obtain ⟨e', he'⟩ := ih s' hcard'
    let e : Fin (k + 1) ≃ s :=
      { toFun := fun i =>
          if h : i.1 = 0 then ⟨a, ha⟩
          else ⟨(e' ⟨i.1 - 1, by omega⟩).1,
            Finset.mem_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2⟩
        invFun := fun x =>
          if h : x.1 = a then ⟨0, Nat.succ_pos k⟩
          else ⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩).1 + 1, by omega⟩
        left_inv := fun i => by
          by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceDIte]; ext; exact h0.symm
          · have hne_a : (e' ⟨i.1 - 1, by omega⟩).1 ≠ a :=
              (Finset.mem_erase.mp (e' ⟨i.1 - 1, by omega⟩).2).1
            simp only [h0, ↓reduceDIte, hne_a]
            have hsymm : e'.symm ⟨(e' ⟨i.1 - 1, by omega⟩).1,
                Finset.mem_erase.mpr ⟨hne_a,
                  Finset.mem_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2⟩⟩ =
                ⟨i.1 - 1, by omega⟩ := e'.symm_apply_apply _
            ext; dsimp only; rw [hsymm]; dsimp only; omega
        right_inv := fun x => by
          by_cases hxa : x.1 = a
          · apply Subtype.ext; simp [hxa]
          · apply Subtype.ext
            simp only [hxa, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
            have := e'.apply_symm_apply ⟨x.1, Finset.mem_erase.mpr ⟨hxa, x.2⟩⟩
            exact congrArg Subtype.val this }
    refine ⟨e, fun i j hij => ?_⟩
    by_cases hi0 : i.1 = 0
    · simp only [e, hi0, ↓reduceDIte, Equiv.coe_fn_mk]
      exact hmax (e j).1 (e j).2
    · have hj0 : j.1 ≠ 0 := by have : i.1 ≤ j.1 := hij; omega
      simp only [e, hi0, hj0, ↓reduceDIte, Equiv.coe_fn_mk]
      have hle' : (⟨i.1 - 1, by omega⟩ : Fin s'.card) ≤ ⟨j.1 - 1, by omega⟩ := by
        change i.1 - 1 ≤ j.1 - 1; have : i.1 ≤ j.1 := hij; omega
      exact he' _ _ hle'

end Papers.arxiv_1509_08896
