/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 Holden Lee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_08896.LowRank
public import Papers.arxiv_1509_08896.Rigidity

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Even prime-power two-sided Weyl differencing (Section 4)

This module proves the low-rigidity / high-`boolRank` case of **Theorem 4.1 (`thm:rigid`)** for
even maximal prime powers `q = 2 ^ α ‖ m` of Holden Lee, *"Quadratic polynomials of small modulus
cannot represent OR"* (`arXiv:1509.08896`):

* `binEntropyBits_eighth_le`: elementary rational bound `H₂(1 / 8) ≤ 13 / 16`.
* `norm_expect_stdAddChar_sq_le_of_even_boolRank`: for `q = 2 ^ α ‖ m` when
  `diagRigidity (B_f mod q) < r` and `boolRank (f mod q) ≥ 22 * r + 1`, two-sided Weyl
  differencing over `(s, u)` gives
  `‖𝔼_x e_m(f(x))‖² ≤ 2 ^ (-2 r) + (1 - 2 ^ (-2 r)) * exp(-r / m²)`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators Matrix

/-- Elementary binary-entropy bound `H₂(1 / 8) ≤ 13 / 16` (from `2^5 ≤ 7^2`). -/
theorem binEntropyBits_eighth_le : binEntropyBits (1 / 8 : ℝ) ≤ 13 / 16 := by
  have hlog2_7 : (5 / 2 : ℝ) ≤ Real.logb 2 7 := by
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (7 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith
  have hlog_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.logb_inv,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have hlog_seven_eighths : Real.logb 2 (7 / 8 : ℝ) = Real.logb 2 7 - 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  rw [binEntropyBits_eq]
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, hlog_eighth, hlog_seven_eighths]
  linarith

/-- Two-sided Weyl differencing bound for even maximal prime powers `q = 2 ^ α ‖ m`:
when `diagRigidity (B_f mod q) < r` and `boolRank (f mod q) ≥ 22 * r + 1`,
`‖𝔼_x e_m(f x)‖² ≤ pBad + (1 - pBad) * exp(-r / m²)` with `pBad ≤ 2 ^ (-2 * r)`. -/
theorem norm_expect_stdAddChar_sq_le_of_even_boolRank {n m r : ℕ} (hm : 2 ≤ m)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hp2 : 2 ∈ m.primeFactors)
    (hlow : diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨2, hp2⟩)) < r)
    (hbr : 22 * r + 1 ≤ boolRank (modPrimePow f ⟨2, hp2⟩)) :
    have : NeZero m := ⟨by omega⟩
    ∃ pBad : ℝ, 0 ≤ pBad ∧ pBad ≤ (2 : ℝ) ^ (-(2 * (r : ℝ))) ∧
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 ≤
        pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (m : ℝ) ^ 2) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let α := m.factorization 2
  have hα_pos : 1 ≤ α :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
      (Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
        (Nat.dvd_of_mem_primeFactors hp2)))
  have hqdvd : 2 ^ α ∣ m := Nat.ordProj_dvd m 2
  have h2dvdq : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega : α ≠ 0)
  have h2dvdm : 2 ∣ m := h2dvdq.trans hqdvd
  have : NeZero (2 ^ α) := ⟨pow_ne_zero α (by norm_num)⟩
  let fq : Cslib.BitString n → ZMod (2 ^ α) := modPrimePow f ⟨2, hp2⟩
  have hfq_br : 22 * r + 1 ≤ boolRank fq := hbr
  have hfq_low : diagRigidity (quadOffDiagMatrix fq) < r := hlow
  have hfq_deg : fq ∈ Cslib.BitString.lowDegree (ZMod (2 ^ α)) (Fin n) 2 :=
    mem_lowDegree_map_castHom hqdvd hf
  let s := diagRigidity (quadOffDiagMatrix fq)
  obtain ⟨w, Q₀, D, hQ₀_rank, hD_rank, hD_mod2, hfq_eq⟩ :=
    even_lowRigidity_decomp_with_diag hα_pos hfq_deg
  let S : Finset (Fin n) := Finset.univ.filter fun i => w i = true
  have hbr_le : boolRank fq ≤ boolRank Q₀ + S.card := by
    obtain ⟨uQ, FQ, hFQ⟩ := factorsThroughBoolLinear_boolRank
      (Nat.one_le_pow α 2 (by norm_num)) Q₀
    let eS : Fin S.card ↪ Fin n :=
      ⟨fun k => ((Finset.equivFin S).symm k).1,
       fun _ _ h => (Finset.equivFin S).symm.injective (Subtype.ext h)⟩
    have heS_apply : ∀ k, eS k = ((Finset.equivFin S).symm k).1 := fun _ => rfl
    let v : Fin (boolRank Q₀ + S.card) → Fin n → ZMod (2 ^ α) := fun idx =>
      if h : idx.1 < boolRank Q₀ then uQ ⟨idx.1, h⟩
      else Pi.single (eS ⟨idx.1 - boolRank Q₀, by omega⟩) 1
    let F : (Fin (boolRank Q₀ + S.card) → ZMod (2 ^ α)) → ZMod (2 ^ α) := fun z =>
      let kInt : ℤ := ∑ t : Fin S.card,
        if z ⟨boolRank Q₀ + t.1, by omega⟩ = 0 then 0 else 1
      ((triInt kInt : ℤ) : ZMod (2 ^ α)) + FQ (fun j => z ⟨j.1, by omega⟩)
    refine boolRank_le_of_factors ⟨v, F, fun x => ?_⟩
    rw [hfq_eq x]
    dsimp only [F]
    congr 1
    · congr 2
      have hsum_w : (∑ i : Fin n, bitVec ℤ w i * bitVec ℤ x i) =
          ∑ t : Fin S.card, bitVec ℤ x (eS t) := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
          have hwi : w i = false := by cases h : w i <;> simp_all [S]
          simp [hwi, bitVec_apply, Cslib.BitString.bitVal])]
        have hmap : Finset.univ.map eS = S := by
          ext i
          simp only [Finset.mem_map, Finset.mem_univ, true_and, heS_apply]
          exact ⟨fun ⟨k, hk⟩ => hk ▸ ((Finset.equivFin S).symm k).2,
                 fun hi => ⟨Finset.equivFin S ⟨i, hi⟩, by simp⟩⟩
        conv_lhs => rw [← hmap]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hwt : w (eS t) = true := (Finset.mem_filter.mp ((Finset.equivFin S).symm t).2).2
        simp [hwt, bitVec_apply, Cslib.BitString.bitVal]
      rw [hsum_w]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hv : v ⟨boolRank Q₀ + t.1, by omega⟩ = Pi.single (eS t) 1 := by
        simp only [v, show ¬ (boolRank Q₀ + t.1 < boolRank Q₀) by omega, ↓reduceDIte]
        congr 2; ext; simp
      have hdot :
          v ⟨boolRank Q₀ + t.1, by omega⟩ ⬝ᵥ bitVec (ZMod (2 ^ α)) x =
            bitVec (ZMod (2 ^ α)) x (eS t) := by
        rw [hv]; simp [dotProduct, Pi.single_apply]
      simp only [hdot]
      have hq2 : 2 ≤ 2 ^ α := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hα_pos
      have : Nontrivial (ZMod (2 ^ α)) := ZMod.nontrivial_iff.mpr (by omega)
      cases hx : x (eS t) <;> simp [bitVec_apply, Cslib.BitString.bitVal, hx]
    · rw [hFQ x]; congr 1; funext j; simp [v, j.isLt]
  have hS_ge : 17 * r ≤ S.card := by omega
  let φ2m := ZMod.castHom h2dvdm (ZMod 2)
  let φ2q := ZMod.castHom h2dvdq (ZMod 2)
  let Mq := quadOffDiagMatrix fq + Matrix.diagonal D
  let M2 : Matrix (Fin n) (Fin n) (ZMod 2) := Mq.map φ2q
  have hM2_rank : matrixRank M2 ≤ s := by
    have hpow : 1 ≤ α := hα_pos
    have hle := matrixRank_map_castHom_le Nat.prime_two hpow Mq
    have heq : M2 = Mq.map (ZMod.castHom (Nat.pow_dvd_pow 2 hpow) (ZMod (2 ^ 1))) := by
      ext i j; simp [M2, φ2q]
    rw [heq]; exact hle.trans hD_rank.le
  have hcolM2_card : Fintype.card (colSpace M2) ≤ 2 ^ s := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have h2tor : ∀ y : colSpace M2, 2 • y = 0 := fun y =>
      Subtype.ext (funext fun i => by
        change (2 : ℕ) • (y.1 i) = 0; rw [nsmul_eq_mul, h2z, zero_mul])
    have htor : Nat.card (pTorsion 2 (colSpace M2)) = Nat.card (colSpace M2) := by
      refine Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun y => ⟨y, h2tor y⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hpow := natCard_pTorsion_eq_pow_groupRank Nat.prime_two (α := 1)
      (fun y : colSpace M2 => by simpa using h2tor y)
    rw [htor, Nat.card_eq_fintype_card] at hpow
    rw [hpow]
    exact Nat.pow_le_pow_right (by norm_num) hM2_rank
  let B := quadOffDiagMatrix f
  have hBsymm : B.IsSymm := quadOffDiagMatrix_isSymm f
  let B2 : Matrix (Fin n) (Fin n) (ZMod 2) := B.map φ2m
  have hM2_eq : M2 = B2 + Matrix.diagonal (bitVec (ZMod 2) w) := by
    ext i j
    simp only [M2, Mq, B2, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply]
    have hBq_ij : φ2q (quadOffDiagMatrix fq i j) = φ2m (B i j) := by
      have hfq_def : fq = fun x => ZMod.castHom hqdvd (ZMod (2 ^ α)) (f x) := rfl
      rw [hfq_def, quadOffDiagMatrix_map_castHom hqdvd f, Matrix.map_apply]
      change φ2q (ZMod.castHom hqdvd (ZMod (2 ^ α)) (B i j)) = φ2m (B i j)
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rw [map_add, hBq_ij]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact hD_mod2 i
    · simp [hij]
  let badA : Finset (Cslib.BitString n) := Finset.univ.filter fun a =>
    (S.filter fun i => bitVec (ZMod 2) a i ≠ (M2 *ᵥ bitVec (ZMod 2) a) i).card < 2 * r
  let pBad : ℝ := (badA.card : ℝ) / ((Fintype.card (Cslib.BitString n) : ℕ) : ℝ)
  have hpBad_nonneg : 0 ≤ pBad := by positivity
  let pairOf : Cslib.BitString n → Cslib.BitString n → Cslib.BitString n →
      Cslib.BitString n × Cslib.BitString n := fun a sgn u =>
    (fun i => if a i then sgn i else u i, fun i => if a i then !(sgn i) else u i)
  have hweyl_exact : ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 =
      ‖𝔼 a : Cslib.BitString n, 𝔼 sgn : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
        ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)‖ := by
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
    let e : (Cslib.BitString n × Cslib.BitString n × Cslib.BitString n) ≃
        ((Cslib.BitString n × Cslib.BitString n) × Cslib.BitString n) :=
      { toFun := fun ⟨a, sgn, u⟩ => (pairOf a sgn u, fun i => if a i then u i else sgn i)
        invFun := fun ⟨⟨x, x'⟩, w'⟩ =>
          (fun i => xor (x i) (x' i),
           fun i => if xor (x i) (x' i) then x i else w' i,
           fun i => if xor (x i) (x' i) then w' i else x i)
        left_inv := fun ⟨a, sgn, u⟩ => by
          ext i <;> cases ha : a i <;> cases hs : sgn i <;> cases hu : u i <;>
            simp [pairOf, ha, hs, hu]
        right_inv := fun ⟨⟨x, x'⟩, w'⟩ => by
          ext i <;> cases hx : x i <;> cases hx' : x' i <;> cases hw : w' i <;>
            simp [pairOf, hx, hx', hw] }
    have hsum := Fintype.sum_equiv e
      (fun t => ZMod.stdAddChar (f (pairOf t.1 t.2.1 t.2.2).2 - f (pairOf t.1 t.2.1 t.2.2).1))
      (fun t => ZMod.stdAddChar (f t.1.2 - f t.1.1))
      (fun ⟨_, _, _⟩ => rfl)
    simp only [Fintype.sum_prod_type] at hsum
    have hreindex : (𝔼 x : Cslib.BitString n, 𝔼 x' : Cslib.BitString n,
        ZMod.stdAddChar (f x' - f x)) =
        𝔼 a : Cslib.BitString n, 𝔼 sgn : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1) := by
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
    rw [← hreindex, ← hnorm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hinner_bound : ∀ a : Cslib.BitString n, a ∉ badA →
      ‖𝔼 sgn : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
        ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)‖ ≤
      Real.exp (-(r : ℝ) / (m : ℝ) ^ 2) := by
    intro a ha
    have hge2r : 2 * r ≤ (S.filter fun i =>
        bitVec (ZMod 2) a i ≠ (M2 *ᵥ bitVec (ZMod 2) a) i).card :=
      not_lt.mp (fun hlt => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    let S₁ := S.filter fun i => a i = false ∧ (M2 *ᵥ bitVec (ZMod 2) a) i = 1
    let S₂ := S.filter fun i => a i = true ∧ (M2 *ᵥ bitVec (ZMod 2) a) i = 0
    have hdisj12 : Disjoint S₁ S₂ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.1] at h2
    have hunion12 : S₁ ∪ S₂ = S.filter fun i =>
        bitVec (ZMod 2) a i ≠ (M2 *ᵥ bitVec (ZMod 2) a) i := by
      ext i
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, ha0, hm1⟩ | ⟨hi, ha1, hm0⟩)
        · exact ⟨hi, by simp [ha0, hm1, bitVec_apply, Cslib.BitString.bitVal]⟩
        · exact ⟨hi, by simp [ha1, hm0, bitVec_apply, Cslib.BitString.bitVal]⟩
      · rintro ⟨hi, hne⟩
        cases hai : a i
        · left
          refine ⟨hi, rfl, ?_⟩
          have hz : (M2 *ᵥ bitVec (ZMod 2) a) i ≠ 0 := by
            simpa [hai, bitVec_apply, Cslib.BitString.bitVal, eq_comm] using hne
          have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact h2 _ hz
        · right
          refine ⟨hi, rfl, ?_⟩
          have hz : (M2 *ᵥ bitVec (ZMod 2) a) i ≠ 1 := by
            simpa [hai, bitVec_apply, Cslib.BitString.bitVal, eq_comm] using hne
          have h2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
          exact h2 _ hz
    have hsum12 : S₁.card + S₂.card ≥ 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]; exact hge2r
    by_cases h1 : r ≤ S₁.card
    · refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
      refine (Finset.expect_le_expect fun sgn _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      let coeff_u : Fin n → ZMod m := fun i =>
        if a i then 0 else (B *ᵥ signedMask (ZMod m) a sgn) i
      have hdecomp_u : ∃ C : ZMod m, ∀ u : Cslib.BitString n,
          f (pairOf a sgn u).2 - f (pairOf a sgn u).1 =
            C + ∑ i : Fin n, coeff_u i * bitVec (ZMod m) u i := by
        let hvec : Fin n → ZMod m := signedMask (ZMod m) a sgn
        let x0 : Fin n → ZMod m := fun i => if a i then bitVec (ZMod m) sgn i else 0
        let x0' : Fin n → ZMod m :=
          fun i => if a i then bitVec (ZMod m) (fun k => !(sgn k)) i else 0
        refine ⟨(∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) * hvec i) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              B i j * (x0' i * x0' j - x0 i * x0 j), fun u => ?_⟩
        rw [eval_of_mem_lowDegree_two hf (pairOf a sgn u).2,
          eval_of_mem_lowDegree_two hf (pairOf a sgn u).1]
        have hbv : ∀ i, bitVec (ZMod m) (pairOf a sgn u).2 i -
            bitVec (ZMod m) (pairOf a sgn u).1 i = hvec i := fun i => by
          cases hai : a i <;> cases hs : sgn i <;>
            simp [pairOf, hvec, signedMask_apply, bitVec_apply, Cslib.BitString.bitVal, hai, hs]
        have hlin : (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
              bitVec (ZMod m) (pairOf a sgn u).2 i) -
            (∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) *
              bitVec (ZMod m) (pairOf a sgn u).1 i) =
            ∑ i : Fin n, (f (fun k => decide (k = i)) - f (fun _ => false)) * hvec i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hbv i]
        have hprod_diff : ∀ i j : Fin n,
            bitVec (ZMod m) (pairOf a sgn u).2 i * bitVec (ZMod m) (pairOf a sgn u).2 j -
              bitVec (ZMod m) (pairOf a sgn u).1 i * bitVec (ZMod m) (pairOf a sgn u).1 j =
            (x0' i * x0' j - x0 i * x0 j) +
              (if a i then 0 else hvec j * bitVec (ZMod m) u i) +
              (if a j then 0 else hvec i * bitVec (ZMod m) u j) := fun i j => by
          cases hai : a i <;> cases haj : a j <;> cases hsi : sgn i <;> cases hsj : sgn j <;>
            cases hui : u i <;> cases huj : u j <;>
            simp [pairOf, x0, x0', hvec, signedMask_apply, bitVec_apply,
              Cslib.BitString.bitVal,
              hai, haj, hsi, hsj, hui, huj]
        have hquad :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              B i j * bitVec (ZMod m) (pairOf a sgn u).2 i *
                bitVec (ZMod m) (pairOf a sgn u).2 j) -
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              B i j * bitVec (ZMod m) (pairOf a sgn u).1 i *
                bitVec (ZMod m) (pairOf a sgn u).1 j) =
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              B i j * (x0' i * x0' j - x0 i * x0 j)) +
            ∑ i : Fin n, coeff_u i * bitVec (ZMod m) u i := by
          simp_rw [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub, hprod_diff, mul_add,
            Finset.sum_add_distrib]
          rw [add_assoc]; congr 1
          have hswap :
              (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                B i j * (if a j then 0 else hvec i * bitVec (ZMod m) u j)) =
              ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
                B j i * (if a j then 0 else hvec i * bitVec (ZMod m) u j) := by
            simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            by_cases hlt : i < j
            · simp only [hlt, ↓reduceIte]
              rw [Matrix.IsSymm.apply hBsymm j i]
            · simp only [hlt, ↓reduceIte]
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : a i
          · simp [coeff_u, hai]
          · simp only [coeff_u, hai, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct,
              Finset.sum_mul]
            have hpart : ∀ g : Fin n → ZMod m, g i = 0 →
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), g j) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), g j) =
                ∑ j : Fin n, g j := fun g hgi => by
              rw [← Finset.sum_union
                (Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2)]
              have hunion : (Finset.univ.filter (fun j : Fin n => i < j)) ∪
                  (Finset.univ.filter (fun j : Fin n => j < i)) = Finset.univ.erase i := by
                ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, ne_iff_lt_or_gt, or_comm, and_true]
              rw [hunion, Finset.sum_erase_eq_sub (Finset.mem_univ i), hgi, sub_zero]
            have hmc : ∀ j, B i j * (hvec j * bitVec (ZMod m) u i) =
                B i j * hvec j * bitVec (ZMod m) u i := fun j => by ring
            simp_rw [hmc]
            exact hpart (fun j => B i j * hvec j * bitVec (ZMod m) u i)
              (by simp [B, quadOffDiagMatrix_diag])
        linear_combination hlin + hquad
      obtain ⟨C, hC⟩ := hdecomp_u
      have hpull : (𝔼 u : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)) =
          ZMod.stdAddChar C *
            𝔼 u : Cslib.BitString n,
              ZMod.stdAddChar (∑ i : Fin n, coeff_u i * bitVec (ZMod m) u i) := by
        simp_rw [hC, AddChar.map_add_eq_mul]; rw [Finset.mul_expect]
      rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
      have hlin := (norm_expect_stdAddChar_linear_le coeff_u).1.trans
        (norm_expect_stdAddChar_linear_le coeff_u).2
      have hS₁_sub : S₁ ⊆ Finset.univ.filter fun i : Fin n => coeff_u i ≠ 0 := by
        intro i hi
        have hai : a i = false := (Finset.mem_filter.mp hi).2.1
        have hm1 : (M2 *ᵥ bitVec (ZMod 2) a) i = 1 := (Finset.mem_filter.mp hi).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
        have hφ0 : φ2m (coeff_u i) = 0 := by rw [h0, map_zero]
        have hφ1 : φ2m (coeff_u i) = 1 := by
          simp only [coeff_u, hai, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct,
            map_sum, map_mul]
          have hsm : ∀ j, φ2m (signedMask (ZMod m) a sgn j) = bitVec (ZMod 2) a j := fun j => by
            have hneg1 : (-1 : ZMod 2) = 1 := by decide
            cases ha : a j <;> cases hs : sgn j <;>
              simp [ha, hs, signedMask_apply, bitVec_apply, Cslib.BitString.bitVal, hneg1]
          simp_rw [hsm]
          have hM : (M2 *ᵥ bitVec (ZMod 2) a) i =
              ∑ j : Fin n, φ2m (B i j) * bitVec (ZMod 2) a j := by
            rw [hM2_eq, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
            simp [B2, Matrix.mulVec, dotProduct, hai, bitVec_apply, Cslib.BitString.bitVal]
          rw [← hM, hm1]
        exact absurd (hφ1.symm.trans hφ0) (by decide)
      refine hlin.trans (Real.exp_le_exp.mpr ?_)
      have hcard_ge :
          (r : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => coeff_u i ≠ 0).card : ℝ) := by
        exact_mod_cast h1.trans (Finset.card_le_card hS₁_sub)
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hcard_ge hm2_pos.le)
    · have h2 : r ≤ S₂.card := by omega
      have hswap_exp : (𝔼 sgn : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)) =
          𝔼 u : Cslib.BitString n, 𝔼 sgn : Cslib.BitString n,
            ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1) := by
        simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div]
        rw [Finset.sum_comm]
      rw [hswap_exp]
      refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
      refine (Finset.expect_le_expect fun u _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      let coeff_s : Fin n → ZMod m := fun j =>
        if a j then
          -2 * (f (fun k => decide (k = j)) - f (fun _ => false)) -
            (∑ k : Fin n, if a k then B j k else 0) -
            2 * ∑ i : Fin n, if a i then 0 else B j i * bitVec (ZMod m) u i
        else 0
      have hdecomp_s : ∃ C : ZMod m, ∀ sgn : Cslib.BitString n,
          f (pairOf a sgn u).2 - f (pairOf a sgn u).1 =
            C + ∑ j : Fin n, coeff_s j * bitVec (ZMod m) sgn j := by
        refine ⟨(∑ j : Fin n,
              if a j then f (fun k => decide (k = j)) - f (fun _ => false) else 0) +
            (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
              B j k * (if a j ∧ a k then 1
                else if a j ∧ !a k then bitVec (ZMod m) u k
                else if !a j ∧ a k then bitVec (ZMod m) u j else 0)), fun sgn => ?_⟩
        rw [eval_of_mem_lowDegree_two hf (pairOf a sgn u).2,
          eval_of_mem_lowDegree_two hf (pairOf a sgn u).1]
        have hlin_s : (∑ j : Fin n, (f (fun k => decide (k = j)) - f (fun _ => false)) *
              bitVec (ZMod m) (pairOf a sgn u).2 j) -
            (∑ j : Fin n, (f (fun k => decide (k = j)) - f (fun _ => false)) *
              bitVec (ZMod m) (pairOf a sgn u).1 j) =
            (∑ j : Fin n, if a j then f (fun k => decide (k = j)) - f (fun _ => false) else 0) +
            ∑ j : Fin n,
              (if a j then -2 * (f (fun k => decide (k = j)) - f (fun _ => false)) else 0) *
                bitVec (ZMod m) sgn j := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases haj : a j
          · simp [pairOf, bitVec_apply, haj]
          · cases hs : sgn j
            · simp [pairOf, haj, hs, bitVec_apply, Cslib.BitString.bitVal]
            · simp only [pairOf, haj, hs, ↓reduceIte, Bool.not_true, bitVec_apply,
                Cslib.BitString.bitVal, Bool.false_eq_true, mul_zero, zero_sub, mul_one]
              ring
        have hpair_s : ∀ j k : Fin n,
            bitVec (ZMod m) (pairOf a sgn u).2 j * bitVec (ZMod m) (pairOf a sgn u).2 k -
              bitVec (ZMod m) (pairOf a sgn u).1 j * bitVec (ZMod m) (pairOf a sgn u).1 k =
            (if a j ∧ a k then 1
              else if a j ∧ !a k then bitVec (ZMod m) u k
              else if !a j ∧ a k then bitVec (ZMod m) u j else 0) +
            (if a j ∧ a k then -bitVec (ZMod m) sgn j - bitVec (ZMod m) sgn k
              else if a j ∧ !a k then -2 * bitVec (ZMod m) u k * bitVec (ZMod m) sgn j
              else if !a j ∧ a k then -2 * bitVec (ZMod m) u j * bitVec (ZMod m) sgn k else 0) :=
          fun j k => by
            cases haj : a j <;> cases hak : a k <;> cases hsj : sgn j <;> cases hsk : sgn k <;>
              cases huj : u j <;> cases huk : u k <;>
              simp [pairOf, haj, hak, hsj, hsk, huj, huk, bitVec_apply,
                Cslib.BitString.bitVal] <;> ring
        have hquad_s :
            (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
              B j k * bitVec (ZMod m) (pairOf a sgn u).2 j *
                bitVec (ZMod m) (pairOf a sgn u).2 k) -
            (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
              B j k * bitVec (ZMod m) (pairOf a sgn u).1 j *
                bitVec (ZMod m) (pairOf a sgn u).1 k) =
            (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
              B j k * (if a j ∧ a k then 1
                else if a j ∧ !a k then bitVec (ZMod m) u k
                else if !a j ∧ a k then bitVec (ZMod m) u j else 0)) +
            ∑ j : Fin n, (if a j then
              -(∑ k : Fin n, if a k then B j k else 0) -
              2 * ∑ i : Fin n, if a i then 0 else B j i * bitVec (ZMod m) u i else 0) *
                bitVec (ZMod m) sgn j := by
          simp_rw [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub, hpair_s, mul_add,
            Finset.sum_add_distrib]
          congr 1
          have hdecomp_jk : ∀ j k : Fin n,
              B j k * (if a j ∧ a k then -bitVec (ZMod m) sgn j - bitVec (ZMod m) sgn k
                else if a j ∧ !a k then -2 * bitVec (ZMod m) u k * bitVec (ZMod m) sgn j
                else if !a j ∧ a k then -2 * bitVec (ZMod m) u j * bitVec (ZMod m) sgn k else 0) =
              (if a j then (if a k then -B j k else -2 * B j k * bitVec (ZMod m) u k) *
                bitVec (ZMod m) sgn j else 0) +
              (if a k then (if a j then -B k j else -2 * B k j * bitVec (ZMod m) u j) *
                bitVec (ZMod m) sgn k else 0) := fun j k => by
            rw [Matrix.IsSymm.apply hBsymm k j]
            cases a j <;> cases a k <;> simp <;> ring
          simp_rw [hdecomp_jk, Finset.sum_add_distrib]
          have hswap :
              (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
                if a k then (if a j then -B k j else -2 * B k j * bitVec (ZMod m) u j) *
                  bitVec (ZMod m) sgn k else 0) =
              ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k),
                if a k then (if a j then -B k j else -2 * B k j * bitVec (ZMod m) u j) *
                  bitVec (ZMod m) sgn k else 0 := by
            simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases haj : a j
          · simp only [haj, ↓reduceIte]
            have hpart : ∀ g : Fin n → ZMod m, g j = 0 →
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), g k) +
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), g k) =
                ∑ k : Fin n, g k := fun g hgj => by
              rw [← Finset.sum_union
                (Finset.disjoint_filter.mpr fun k _ h1 h2 => lt_asymm h1 h2)]
              have hunion : (Finset.univ.filter (fun k : Fin n => j < k)) ∪
                  (Finset.univ.filter (fun k : Fin n => k < j)) = Finset.univ.erase j := by
                ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, ne_iff_lt_or_gt, or_comm, and_true]
              rw [hunion, Finset.sum_erase_eq_sub (Finset.mem_univ j), hgj, sub_zero]
            rw [hpart (fun k => (if a k then -B j k else -2 * B j k * bitVec (ZMod m) u k) *
              bitVec (ZMod m) sgn j) (by simp [B, quadOffDiagMatrix_diag])]
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            cases a k
            · simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, zero_sub]
              ring
            · simp
          · simp [haj]
        have hcomb : (∑ j : Fin n, coeff_s j * bitVec (ZMod m) sgn j) =
            (∑ j : Fin n,
              (if a j then -2 * (f (fun k => decide (k = j)) - f (fun _ => false)) else 0) *
                bitVec (ZMod m) sgn j) +
            ∑ j : Fin n, (if a j then
              -(∑ k : Fin n, if a k then B j k else 0) -
              2 * ∑ i : Fin n, if a i then 0 else B j i * bitVec (ZMod m) u i else 0) *
                bitVec (ZMod m) sgn j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases h : a j
          · simp [coeff_s, h]
          · simp only [coeff_s, h, ↓reduceIte]
            ring
        linear_combination hlin_s + hquad_s - hcomb
      obtain ⟨C, hC⟩ := hdecomp_s
      have hpull : (𝔼 sgn : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)) =
          ZMod.stdAddChar C *
            𝔼 sgn : Cslib.BitString n,
              ZMod.stdAddChar (∑ j : Fin n, coeff_s j * bitVec (ZMod m) sgn j) := by
        simp_rw [hC, AddChar.map_add_eq_mul]; rw [Finset.mul_expect]
      rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
      have hlin := (norm_expect_stdAddChar_linear_le coeff_s).1.trans
        (norm_expect_stdAddChar_linear_le coeff_s).2
      have hS₂_sub : S₂ ⊆ Finset.univ.filter fun j : Fin n => coeff_s j ≠ 0 := by
        intro j hj
        have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
        have hwj : w j = true := (Finset.mem_filter.mp hjS).2
        have haj : a j = true := (Finset.mem_filter.mp hj).2.1
        have hm0 : (M2 *ᵥ bitVec (ZMod 2) a) j = 0 := (Finset.mem_filter.mp hj).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
        have hφ0 : φ2m (coeff_s j) = 0 := by rw [h0, map_zero]
        have hφ1 : φ2m (coeff_s j) = 1 := by
          have h2zero : φ2m (2 : ZMod m) = 0 := by
            rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, map_natCast]
            decide
          simp only [coeff_s, haj, ↓reduceIte, map_sub, map_mul, map_neg, h2zero, neg_zero,
            zero_mul, zero_sub, sub_zero, map_sum]
          have hsum_B2 : (∑ k : Fin n, φ2m (if a k then B j k else 0)) =
              (B2 *ᵥ bitVec (ZMod 2) a) j := by
            simp only [B2, Matrix.mulVec, dotProduct, Matrix.map_apply]
            refine Finset.sum_congr rfl fun k _ => by
              cases hk : a k <;> simp [hk, bitVec_apply, Cslib.BitString.bitVal]
          rw [hsum_B2]
          have hM : (M2 *ᵥ bitVec (ZMod 2) a) j = (B2 *ᵥ bitVec (ZMod 2) a) j + 1 := by
            rw [hM2_eq, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
            simp [hwj, haj, bitVec_apply, Cslib.BitString.bitVal]
          rw [hm0] at hM
          have hB2j : (B2 *ᵥ bitVec (ZMod 2) a) j = 1 := by
            have h2 : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
            exact h2 _ hM.symm
          rw [hB2j]; decide
        exact absurd (hφ1.symm.trans hφ0) (by decide)
      refine hlin.trans (Real.exp_le_exp.mpr ?_)
      have hcard_ge :
          (r : ℝ) ≤ ((Finset.univ.filter fun j : Fin n => coeff_s j ≠ 0).card : ℝ) := by
        exact_mod_cast h2.trans (Finset.card_le_card hS₂_sub)
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hcard_ge hm2_pos.le)
  have hmain_le : ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 ≤
      pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (m : ℝ) ^ 2) := by
    rw [hweyl_exact]
    refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
    have hstep : (𝔼 a : Cslib.BitString n,
        ‖𝔼 sgn : Cslib.BitString n, 𝔼 u : Cslib.BitString n,
          ZMod.stdAddChar (f (pairOf a sgn u).2 - f (pairOf a sgn u).1)‖) ≤
        𝔼 a : Cslib.BitString n,
          if a ∈ badA then (1 : ℝ) else Real.exp (-(r : ℝ) / (m : ℝ) ^ 2) := by
      refine Finset.expect_le_expect fun a _ => ?_
      split_ifs with ha
      · refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
        refine (Finset.expect_le_expect fun sgn _ =>
          le_trans (RCLike.norm_expect_le (K := ℂ)) ?_).trans (le_of_eq (Fintype.expect_const _))
        refine le_of_eq ?_
        calc
          𝔼 u : Cslib.BitString n, ‖ZMod.stdAddChar _‖
              = 𝔼 _u : Cslib.BitString n, (1 : ℝ) :=
            Finset.expect_congr rfl fun _ _ => AddChar.norm_apply _ _
          _ = 1 := Fintype.expect_const _
      · exact hinner_bound a ha
    refine hstep.trans_eq ?_
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have htot : (Finset.univ.filter fun a => a ∈ badA).card +
        (Finset.univ.filter fun a => a ∉ badA).card = Fintype.card (Cslib.BitString n) :=
      Finset.card_filter_add_card_filter_not _
    have h1 : (Finset.univ.filter fun a => a ∈ badA) = badA := by ext a; simp
    rw [h1] at htot ⊢
    have hcard_pos : (0 : ℝ) < (Fintype.card (Cslib.BitString n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Cslib.BitString n)
    have hnot : ((Finset.univ.filter fun a => a ∉ badA).card : ℝ) =
        (Fintype.card (Cslib.BitString n) : ℝ) - (badA.card : ℝ) := by
      have : (badA.card : ℝ) + ((Finset.univ.filter fun a => a ∉ badA).card : ℝ) =
          (Fintype.card (Cslib.BitString n) : ℝ) := by exact_mod_cast htot
      linarith
    simp only [pBad]
    rw [hnot]
    field_simp [hcard_pos.ne']
  have hpBad_le : pBad ≤ (2 : ℝ) ^ (-(2 * (r : ℝ))) := by
    let ballZ : colSpace M2 → Finset (Cslib.BitString n) := fun z =>
      Finset.univ.filter fun a => (S.filter fun i => bitVec (ZMod 2) a i ≠ z.1 i).card ≤ S.card / 8
    have hcover : badA ⊆ (Finset.univ : Finset (colSpace M2)).biUnion ballZ := by
      intro a ha
      have hlt : (S.filter fun i => bitVec (ZMod 2) a i ≠ (M2 *ᵥ bitVec (ZMod 2) a) i).card <
          2 * r := (Finset.mem_filter.mp ha).2
      refine Finset.mem_biUnion.mpr ⟨⟨M2 *ᵥ bitVec (ZMod 2) a, ⟨bitVec (ZMod 2) a, rfl⟩⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only
      omega
    have hball_le : ∀ z : colSpace M2,
        (ballZ z).card ≤
          2 ^ (n - S.card) * ∑ j ∈ Finset.range (S.card / 8 + 1), S.card.choose j := by
      intro z
      let eS : Fin S.card ↪ Fin n :=
        ⟨fun k => ((Finset.equivFin S).symm k).1,
         fun _ _ h => (Finset.equivFin S).symm.injective (Subtype.ext h)⟩
      have heS_apply : ∀ k, eS k = ((Finset.equivFin S).symm k).1 := fun _ => rfl
      let Sc : Finset (Fin n) := Sᶜ
      let eSplit : Cslib.BitString n ≃ (Sc → Bool) × Cslib.BitString S.card :=
        { toFun := fun a => (fun i => a i.1, fun t => xor (a (eS t)) (decide (z.1 (eS t) = 1)))
          invFun := fun ⟨aOut, aIn⟩ i =>
            if hi : i ∈ S then
              xor (aIn (Finset.equivFin S ⟨i, hi⟩)) (decide (z.1 i = 1))
            else aOut ⟨i, Finset.mem_compl.mpr hi⟩
          left_inv := fun a => by
            funext i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte, heS_apply]
              have hsymm : ((Finset.equivFin S).symm (Finset.equivFin S ⟨i, hi⟩)).1 = i := by
                simp
              rw [hsymm]
              cases a i <;> cases decide (z.1 i = 1) <;> rfl
            · simp [hi]
          right_inv := fun ⟨aOut, aIn⟩ => by
            ext i
            · have hni : i.1 ∉ S := Finset.mem_compl.mp i.2
              simp [hni]
            · have hi : eS i ∈ S := ((Finset.equivFin S).symm i).2
              simp only [hi, ↓reduceDIte]
              have heq : Finset.equivFin S ⟨eS i, hi⟩ = i := by simp [heS_apply]
              rw [heq]
              cases aIn i <;> cases decide (z.1 (eS i) = 1) <;> rfl }
      have hcard_eq : (ballZ z).card =
          Fintype.card (Sc → Bool) *
            (Finset.univ.filter fun u : Cslib.BitString S.card =>
              Cslib.BitString.weight u ≤ S.card / 8).card := by
        have hxor_iff : ∀ (b : Bool) (zv : ZMod 2),
            (xor b (decide (zv = 1))) = true ↔ Cslib.BitString.bitVal (ZMod 2) b ≠ zv := by
          decide
        have hxor_symm : ∀ (b : Bool) (zv : ZMod 2),
            Cslib.BitString.bitVal (ZMod 2) (xor b (decide (zv = 1))) ≠ zv ↔ b = true := by
          decide
        rw [← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun a _ => eSplit a) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_
        · intro a ha
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hwt : Cslib.BitString.weight (eSplit a).2 =
              (S.filter fun i => bitVec (ZMod 2) a i ≠ z.1 i).card := by
            unfold Cslib.BitString.weight
            refine Finset.card_bij (fun t _ => eS t) ?_ (fun _ _ _ _ h => eS.injective h) ?_
            · intro t ht
              have hxt : xor (a (eS t)) (decide (z.1 (eS t) = 1)) = true :=
                (Finset.mem_filter.mp ht).2
              refine Finset.mem_filter.mpr ⟨((Finset.equivFin S).symm t).2, ?_⟩
              exact (hxor_iff (a (eS t)) (z.1 (eS t))).mp hxt
            · intro i hi
              refine ⟨Finset.equivFin S ⟨i, (Finset.mem_filter.mp hi).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [heS_apply]⟩
              have hne : Cslib.BitString.bitVal (ZMod 2) (a i) ≠ z.1 i :=
                (Finset.mem_filter.mp hi).2
              have hesi : eS (Finset.equivFin S ⟨i, (Finset.mem_filter.mp hi).1⟩) = i := by
                simp [heS_apply]
              change xor (a (eS (Finset.equivFin S ⟨i, (Finset.mem_filter.mp hi).1⟩)))
                (decide (z.1 (eS (Finset.equivFin S ⟨i, (Finset.mem_filter.mp hi).1⟩)) = 1)) = true
              rw [hesi]
              exact (hxor_iff (a i) (z.1 i)).mpr hne
          rw [hwt]
          exact (Finset.mem_filter.mp ha).2
        · intro ⟨aOut, aIn⟩ hmem
          refine ⟨eSplit.symm (aOut, aIn), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            eSplit.apply_symm_apply _⟩
          have hle := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
          have hwt :
              (S.filter fun i => bitVec (ZMod 2) (eSplit.symm (aOut, aIn)) i ≠ z.1 i).card =
                Cslib.BitString.weight aIn := by
            unfold Cslib.BitString.weight
            refine Finset.card_bij (fun i hi => Finset.equivFin S ⟨i, (Finset.mem_filter.mp hi).1⟩)
              ?_ ?_ ?_
            · intro i hi
              have hiS := (Finset.mem_filter.mp hi).1
              have hne : Cslib.BitString.bitVal (ZMod 2) (eSplit.symm (aOut, aIn) i) ≠ z.1 i :=
                (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hval : eSplit.symm (aOut, aIn) i =
                  xor (aIn (Finset.equivFin S ⟨i, hiS⟩)) (decide (z.1 i = 1)) := by
                simp [eSplit, hiS]
              rw [hval] at hne
              exact (hxor_symm _ _).mp hne
            · intro i₁ hi₁ i₂ hi₂ h
              exact congrArg Subtype.val ((Finset.equivFin S).injective h)
            · intro t ht
              have ht1 : aIn t = true := (Finset.mem_filter.mp ht).2
              have hiS : eS t ∈ S := ((Finset.equivFin S).symm t).2
              refine ⟨eS t, Finset.mem_filter.mpr ⟨hiS, ?_⟩, by simp [heS_apply]⟩
              have hval : eSplit.symm (aOut, aIn) (eS t) =
                  xor (aIn t) (decide (z.1 (eS t) = 1)) := by
                have : Finset.equivFin S ⟨eS t, hiS⟩ = t := by simp [heS_apply]
                simp [eSplit, hiS, this]
              change Cslib.BitString.bitVal (ZMod 2) (eSplit.symm (aOut, aIn) (eS t)) ≠ z.1 (eS t)
              rw [hval]
              exact (hxor_symm _ _).mpr ht1
          rw [hwt]; exact hle
      rw [hcard_eq, Cslib.BitString.card_filter_weight_le, Fintype.card_fin]
      have hSc : Sc.card = n - S.card := by simp [Sc, Finset.card_compl]
      simp [Fintype.card_bool, hSc]
    have hbadA_le : (badA.card : ℝ) ≤
        ((2 ^ s : ℕ) : ℝ) * (((2 ^ (n - S.card) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((S.card : ℝ) * (13 / 16 : ℝ))) := by
      have h1 : badA.card ≤ Fintype.card (colSpace M2) *
          (2 ^ (n - S.card) * ∑ j ∈ Finset.range (S.card / 8 + 1), S.card.choose j) := by
        calc
          badA.card ≤ ((Finset.univ : Finset (colSpace M2)).biUnion ballZ).card :=
            Finset.card_le_card hcover
          _ ≤ ∑ z : colSpace M2, (ballZ z).card := Finset.card_biUnion_le
          _ ≤ ∑ _z : colSpace M2,
                (2 ^ (n - S.card) * ∑ j ∈ Finset.range (S.card / 8 + 1), S.card.choose j) :=
            Finset.sum_le_sum fun z _ => hball_le z
          _ = _ := by simp
      have h2 := h1.trans (Nat.mul_le_mul_right _ hcolM2_card)
      have hchoose := sum_choose_le_rpow_binEntropyBits (r := S.card) (d := S.card / 8)
        (t := 1 / 8) (by norm_num) (by norm_num) (by
          have : 8 * (S.card / 8) ≤ S.card := Nat.mul_div_le S.card 8
          have : (8 : ℝ) * ((S.card / 8 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast this
          linarith)
      have hbin : (2 : ℝ) ^ ((S.card : ℝ) * binEntropyBits (1 / 8 : ℝ)) ≤
          (2 : ℝ) ^ ((S.card : ℝ) * (13 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left binEntropyBits_eighth_le (Nat.cast_nonneg _))
      have hcast : (badA.card : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) * (((2 ^ (n - S.card) : ℕ) : ℝ) *
          ((∑ j ∈ Finset.range (S.card / 8 + 1), S.card.choose j : ℕ) : ℝ)) := by
        exact_mod_cast h2
      exact hcast.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hchoose.trans hbin) (by positivity)) (by positivity))
    have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hcard_eq : (Fintype.card (Cslib.BitString n) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [card_bitString]
      simp
    simp only [pBad, hcard_eq]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ))]
    refine hbadA_le.trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub hSn]
    have hs_lt : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlow.le
    have hS_r : 17 * (r : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge
    linarith
  exact ⟨pBad, hpBad_nonneg, hpBad_le, hmain_le⟩

end Papers.arxiv_1509_08896
