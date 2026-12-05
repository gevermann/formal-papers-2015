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

public import Papers.arxiv_1509_08896.QuadraticStructure
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Group.AddChar

/-!
# Linear exponential sums, disjoint rigid submatrices, and weight bounds (Lemmas 4.4–4.6)

This module proves Lemmas 4.4, 4.5, and 4.6 of Holden Lee, *"Quadratic polynomials of small modulus
cannot represent OR"* (`arXiv:1509.08896`):

* **Lemma 4.4 (`lem:linear-sum`)**: `norm_one_add_stdAddChar_div_two_le` and
  `norm_expect_stdAddChar_linear_le`, bounding the character sum of a linear function with `t`
  nonzero coefficients by `(1 - 1 / m ^ 2) ^ t ≤ exp(-t / m ^ 2)`.
* **Lemma 4.5 (`lem:rigid`)**: `exists_disjoint_fullRank_submatrix_of_isDiagonalRigid`, extracting
  a disjoint `s × s` full-rank off-diagonal submatrix with `r ≤ 4 * s` (in fact `r ≤ 3 * s`).
* **Lemma 4.6 (`lem:wt`)**: `binEntropyBits`, `sum_choose_le_rpow_binEntropyBits`, and
  `card_hammingWeight_add_mulVec_le`, proving the exact (zero `o(1)`) upper bound
  `#{w ∈ {0, 1}^k | ‖v + A w‖₀ ≤ t r} ≤ 2 ^ (k + (t + H₂(t) - 1) * r)` for all `0 ≤ t ≤ 1`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators Matrix

/-! ### 1. Lemma 4.4 (`lem:linear-sum`): Exponential sum of a linear Boolean function -/

/-- Norm of `(1 + e_m(a)) / 2` for a nonzero `a : ZMod m` is at most `1 - 1 / m^2`. -/
theorem norm_one_add_stdAddChar_div_two_le {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    ‖((1 : ℂ) + ZMod.stdAddChar a) / 2‖ ≤ 1 - 1 / (m : ℝ) ^ 2 := by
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
    congr 1
    simp only [θ]
    push_cast
    ring
  have hfact : ((1 : ℂ) + ZMod.stdAddChar a) / 2 =
      Complex.exp ((θ : ℂ) * Complex.I) * (Real.cos θ : ℂ) := by
    rw [hexp]
    have h1 : Complex.exp (2 * (θ : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [h1]
    calc
      (1 + Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) / 2
          = Complex.exp ((θ : ℂ) * Complex.I) *
              ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2) := by
            linear_combination (1 / 2 : ℂ) * h2.symm
      _ = Complex.exp ((θ : ℂ) * Complex.I) * (Real.cos θ : ℂ) := by
            rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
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
    have hmul : Real.pi * (a.val : ℝ) ≤ Real.pi * ((m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    calc
      Real.pi * (a.val : ℝ) / (m : ℝ)
          ≤ Real.pi * ((m : ℝ) - 1) / (m : ℝ) := div_le_div_of_nonneg_right hmul hm_pos.le
      _ = Real.pi - Real.pi / (m : ℝ) := by field_simp [hm_pos.ne']
  have habs_cos : |Real.cos θ| ≤ Real.cos (Real.pi / (m : ℝ)) := by
    rw [abs_le]
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hpi_le : Real.pi / (m : ℝ) ≤ Real.pi :=
      (div_le_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
    have hcos_dec : Real.cos θ ≤ Real.cos (Real.pi / (m : ℝ)) :=
      Real.antitoneOn_cos
        ⟨div_nonneg Real.pi_pos.le hm_pos.le, hpi_le⟩
        ⟨by linarith [div_pos Real.pi_pos hm_pos], by linarith [div_pos Real.pi_pos hm_pos]⟩
        hθ_lo
    have hcos_inc : -Real.cos (Real.pi / (m : ℝ)) ≤ Real.cos θ := by
      rw [← Real.cos_pi_sub]
      exact Real.antitoneOn_cos
        ⟨by linarith [div_pos Real.pi_pos hm_pos], by linarith [div_pos Real.pi_pos hm_pos]⟩
        ⟨by linarith, by linarith [div_pos Real.pi_pos hm_pos]⟩
        hθ_hi
    exact ⟨hcos_inc, hcos_dec⟩
  have hcos_half :
      Real.cos (Real.pi / (m : ℝ)) = 1 - 2 * Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2 := by
    have h2 : Real.pi / (m : ℝ) = 2 * (Real.pi / (2 * (m : ℝ))) := by ring
    rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / (2 * (m : ℝ)))
    linarith
  have hsin_ge : 1 / (m : ℝ) ≤ Real.sin (Real.pi / (2 * (m : ℝ))) := by
    have hle_half_pi : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 := by
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      linarith
    have hjord := Real.mul_le_sin (by positivity) hle_half_pi
    have heq : 2 / Real.pi * (Real.pi / (2 * (m : ℝ))) = 1 / (m : ℝ) := by
      field_simp [Real.pi_ne_zero, hm_pos.ne']
    linarith
  have hsin_sq : 1 / (m : ℝ) ^ 2 ≤ Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    calc
      1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hnonneg hsin_ge 2
  calc
    |Real.cos θ| ≤ Real.cos (Real.pi / (m : ℝ)) := habs_cos
    _ = 1 - 2 * Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2 := hcos_half
    _ ≤ 1 - 2 * (1 / (m : ℝ) ^ 2) := by linarith
    _ ≤ 1 - 1 / (m : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
      linarith

/-- **Lemma 4.4 (`lem:linear-sum`)**: For a linear function `x ↦ ∑ i, a i * x i` on `{0, 1}^n`
modulo `m ≥ 1` with `t = #{i | a i ≠ 0}` nonzero coefficients,
`‖𝔼_x e_m(∑ i, a i * x i)‖ ≤ (1 - 1 / m²) ^ t ≤ exp(-t / m²)`. -/
theorem norm_expect_stdAddChar_linear_le {n m : ℕ} [NeZero m] (a : Fin n → ZMod m) :
    let t := (Finset.univ.filter fun i : Fin n => a i ≠ 0).card
    ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (∑ i : Fin n, a i * bitVec (ZMod m) x i)‖ ≤
      (1 - 1 / (m : ℝ) ^ 2) ^ t ∧
    (1 - 1 / (m : ℝ) ^ 2) ^ t ≤ Real.exp (-(t : ℝ) / (m : ℝ) ^ 2) := by
  classical
  intro t
  have hprod : (𝔼 x : Cslib.BitString n,
      ZMod.stdAddChar (∑ i : Fin n, a i * bitVec (ZMod m) x i)) =
      ∏ i : Fin n, (((1 : ℂ) + ZMod.stdAddChar (a i)) / 2) := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hsum_prod : (∑ x : Cslib.BitString n,
        ZMod.stdAddChar (∑ i : Fin n, a i * bitVec (ZMod m) x i)) =
        ∏ i : Fin n, ((1 : ℂ) + ZMod.stdAddChar (a i)) := by
      have hchar : ∀ x : Cslib.BitString n,
          ZMod.stdAddChar (∑ i : Fin n, a i * bitVec (ZMod m) x i) =
            ∏ i : Fin n, ZMod.stdAddChar (a i * Cslib.BitString.bitVal (ZMod m) (x i)) := fun x =>
        AddChar.map_sum_eq_prod _ _ _
      simp_rw [hchar]
      change (∑ x : Fin n → Bool,
          ∏ i : Fin n, ZMod.stdAddChar (a i * Cslib.BitString.bitVal (ZMod m) (x i))) = _
      rw [← Fintype.prod_sum (fun i b => ZMod.stdAddChar (a i * Cslib.BitString.bitVal (ZMod m) b))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Cslib.BitString.bitVal, add_comm]
    rw [hsum_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖𝔼 x : Cslib.BitString n,
      ZMod.stdAddChar (∑ i : Fin n, a i * bitVec (ZMod m) x i)‖ ≤
      (1 - 1 / (m : ℝ) ^ 2) ^ t := by
    rw [hprod, norm_prod]
    calc
      ∏ i : Fin n, ‖((1 : ℂ) + ZMod.stdAddChar (a i)) / 2‖
          ≤ ∏ i : Fin n, (if a i ≠ 0 then (1 - 1 / (m : ℝ) ^ 2) else 1) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        split_ifs with hi
        · exact norm_one_add_stdAddChar_div_two_le hi
        · push Not at hi; rw [hi, AddChar.map_zero_eq_one]; norm_num
      _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => a i ≠ 0), (1 - 1 / (m : ℝ) ^ 2) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ = (1 - 1 / (m : ℝ) ^ 2) ^ t := by rw [Finset.prod_const]
  have h2 : (1 - 1 / (m : ℝ) ^ 2) ^ t ≤ Real.exp (-(t : ℝ) / (m : ℝ) ^ 2) := by
    have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have := NeZero.ne m; exact_mod_cast (by omega : 1 ≤ m)
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have : 1 / (m : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
      linarith
    have hexp1 : 1 - 1 / (m : ℝ) ^ 2 ≤ Real.exp (-(1 / (m : ℝ) ^ 2)) := by
      linarith [Real.add_one_le_exp (-(1 / (m : ℝ) ^ 2))]
    calc
      (1 - 1 / (m : ℝ) ^ 2) ^ t
          ≤ (Real.exp (-(1 / (m : ℝ) ^ 2))) ^ t := pow_le_pow_left₀ hnonneg hexp1 t
      _ = Real.exp ((t : ℝ) * (-(1 / (m : ℝ) ^ 2))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(t : ℝ) / (m : ℝ) ^ 2) := by congr 1; ring
  exact ⟨h1, h2⟩

/-! ### 2. Lemma 4.5 (`lem:rigid`): Disjoint full-rank off-diagonal submatrix -/

/-- Canonical embedding of a `Finset (Fin n)` via `equivFin`. -/
private noncomputable def finsetEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  ⟨fun i => ((Finset.equivFin S).symm i).1, fun _ _ h =>
    (Finset.equivFin S).symm.injective (Subtype.ext h)⟩

private lemma finsetEmb_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    finsetEmb S i = ((Finset.equivFin S).symm i).1 := rfl

private lemma finsetEmb_map_univ {n : ℕ} (S : Finset (Fin n)) :
    Finset.univ.map (finsetEmb S) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, finsetEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ((Finset.equivFin S).symm i).2
  · intro hx; exact ⟨Finset.equivFin S ⟨x, hx⟩, by simp⟩

/-- Matrix rank of the submatrix indexed by two `Finset`s. -/
private noncomputable def finsetSubRank {n m : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod m))
    (I J : Finset (Fin n)) : ℕ :=
  matrixRank (A.submatrix (finsetEmb I) (finsetEmb J))

/-- Cardinality of the row space of the submatrix indexed by two `Finset`s. -/
private noncomputable def finsetSubRowCard {n m : ℕ} [NeZero m]
    (A : Matrix (Fin n) (Fin n) (ZMod m)) (I J : Finset (Fin n)) : ℕ := by
  classical
  exact Fintype.card (rowSpace (A.submatrix (finsetEmb I) (finsetEmb J)))

private lemma finsetSubRowCard_mono_left {n m : ℕ} [NeZero m]
    (A : Matrix (Fin n) (Fin n) (ZMod m)) {I₁ I₂ J : Finset (Fin n)} (hI : I₁ ⊆ I₂) :
    finsetSubRowCard A I₁ J ≤ finsetSubRowCard A I₂ J := by
  classical
  have hsub : rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb J)) ≤
      rowSpace (A.submatrix (finsetEmb I₂) (finsetEmb J)) := by
    rintro _ ⟨x, rfl⟩
    let f : Fin I₁.card → Fin I₂.card := fun i =>
      Finset.equivFin I₂ ⟨(finsetEmb I₁ i), hI ((Finset.equivFin I₁).symm i).2⟩
    refine ⟨fun k => ∑ i : Fin I₁.card, if f i = k then x i else 0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (f i)]
    · have hfi : finsetEmb I₂ (f i) = finsetEmb I₁ i := by simp [f, finsetEmb_apply]
      simp [hfi]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact Fintype.card_le_of_injective
    (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective _)

private lemma finsetSubRowCard_mono_right {n m : ℕ} [NeZero m]
    (A : Matrix (Fin n) (Fin n) (ZMod m)) {I J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂) :
    finsetSubRowCard A I J₁ ≤ finsetSubRowCard A I J₂ := by
  classical
  let g : Fin J₁.card → Fin J₂.card := fun j =>
    Finset.equivFin J₂ ⟨(finsetEmb J₁ j), hJ ((Finset.equivFin J₁).symm j).2⟩
  let proj : rowSpace (A.submatrix (finsetEmb I) (finsetEmb J₂)) →
      rowSpace (A.submatrix (finsetEmb I) (finsetEmb J₁)) := fun ⟨y, hy⟩ =>
    ⟨fun j => y (g j), by
      rcases hy with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      funext j
      have hj := congrFun hx (g j)
      have hgj : finsetEmb J₂ (g j) = finsetEmb J₁ j := by simp [g, finsetEmb_apply]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hgj] using hj⟩
  have hsurj : Function.Surjective proj := by
    rintro ⟨y, x, hx⟩
    refine ⟨⟨(A.submatrix (finsetEmb I) (finsetEmb J₂))ᵀ *ᵥ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    funext j
    have hj := congrFun hx j
    have hgj : finsetEmb J₂ (g j) = finsetEmb J₁ j := by simp [g, finsetEmb_apply]
    simpa [proj, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hgj] using hj
  exact Fintype.card_le_of_surjective proj hsurj

/-- **Lemma 4.5 (`lem:rigid`)**: If a matrix `A` over a prime power `ZMod (p ^ α)` is
`r`-diagonal rigid (for any `r ≥ 0`), then there exist disjoint sets of indices
`e₁, e₂ : Fin s ↪ Fin n` such that `A.submatrix e₁ e₂` is an `s × s` matrix of full rank `s`
with `r ≤ 4 * s` (in fact `r ≤ 3 * s`). -/
theorem exists_disjoint_fullRank_submatrix_of_isDiagonalRigid {p α n r : ℕ} (hp : p.Prime)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ α))} (hrig : IsDiagonalRigid r A) :
    ∃ (s : ℕ) (e₁ e₂ : Fin s ↪ Fin n),
      Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂) ∧
      matrixRank (A.submatrix e₁ e₂) = s ∧
      r ≤ 4 * s := by
  classical
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  let disjPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => Disjoint p.1 p.2
  have hdisj_ne : disjPairs.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _⟩⟩
  obtain ⟨⟨Imax, Jmax⟩, hmax_mem, hmax_rank⟩ :=
    Finset.exists_max_image disjPairs (fun p => finsetSubRank A p.1 p.2) hdisj_ne
  let s := finsetSubRank A Imax Jmax
  let topPairs := disjPairs.filter fun p => finsetSubRank A p.1 p.2 = s
  have htop_ne : topPairs.Nonempty :=
    ⟨(Imax, Jmax), Finset.mem_filter.mpr ⟨hmax_mem, rfl⟩⟩
  obtain ⟨⟨I₀, J₀⟩, h₀_mem, h₀_card⟩ :=
    Finset.exists_max_image topPairs (fun p => finsetSubRowCard A p.1 p.2) htop_ne
  have h₀_disj : Disjoint I₀ J₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₀_mem).1).2
  have h₀_rank : finsetSubRank A I₀ J₀ = s := (Finset.mem_filter.mp h₀_mem).2
  obtain ⟨fI, hrowI⟩ := exists_spanning_rows_of_primePow hp
    (A.submatrix (finsetEmb I₀) (finsetEmb J₀))
  let I₁ : Finset (Fin n) := Finset.univ.map (fI.trans (finsetEmb I₀))
  have hI₁_card : I₁.card = s := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact h₀_rank
  have hI₁_sub : I₁ ⊆ I₀ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact ((Finset.equivFin I₀).symm (fI i)).2
  have hI₁_rowcard : finsetSubRowCard A I₁ J₀ = finsetSubRowCard A I₀ J₀ := by
    refine le_antisymm (finsetSubRowCard_mono_left A hI₁_sub) ?_
    have hcard_eq :
        Fintype.card (rowSpace ((A.submatrix (finsetEmb I₀) (finsetEmb J₀)).submatrix fI id)) =
          finsetSubRowCard A I₀ J₀ := by
      simp only [finsetSubRowCard, hrowI]
    rw [← hcard_eq]
    have heq_sub : rowSpace ((A.submatrix (finsetEmb I₀) (finsetEmb J₀)).submatrix fI id) =
        rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₀)) := by
      let σ : Fin (matrixRank (A.submatrix (finsetEmb I₀) (finsetEmb J₀))) ≃ Fin I₁.card :=
        Equiv.ofBijective (fun i => Finset.equivFin I₁ ⟨finsetEmb I₀ (fI i),
            Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
          ⟨fun a b h => by
            have hval : finsetEmb I₀ (fI a) = finsetEmb I₀ (fI b) :=
              congrArg (Subtype.val : ↥I₁ → Fin n) ((Finset.equivFin I₁).injective h)
            exact fI.injective ((finsetEmb I₀).injective hval),
           fun k => by
            have hk := ((Finset.equivFin I₁).symm k).2
            obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hk
            refine ⟨i, ?_⟩
            apply (Finset.equivFin I₁).symm.injective
            apply Subtype.ext
            simpa using hi⟩
      ext y
      simp only [mem_rowSpace_iff]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ σ.symm, ?_⟩
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hσ : finsetEmb I₁ (σ i) = finsetEmb I₀ (fI i) := by
          simp [σ, finsetEmb_apply]
        simp only [Function.comp_apply, hσ, σ.symm_apply_apply]
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ σ, ?_⟩
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hσ : finsetEmb I₁ (σ i) = finsetEmb I₀ (fI i) := by
          simp [σ, finsetEmb_apply]
        simp only [Function.comp_apply, hσ]
    rw [finsetSubRowCard, ← heq_sub]
  obtain ⟨fJ, hcolJ⟩ := exists_spanning_rows_of_primePow hp
    (A.submatrix (finsetEmb I₁) (finsetEmb J₀))ᵀ
  let J₁ : Finset (Fin n) := Finset.univ.map (fJ.trans (finsetEmb J₀))
  have hI₁J₀_rank : finsetSubRank A I₁ J₀ = s := by
    refine le_antisymm ?_ ?_
    · exact hmax_rank (I₁, J₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Disjoint.mono_left hI₁_sub h₀_disj⟩)
    · have h1 : matrixRank ((A.submatrix (finsetEmb I₀) (finsetEmb J₀)).submatrix fI id) = s := by
        rw [← matrixRowRank_eq_matrixRank, matrixRowRank_eq_groupRank_rowSpace, hrowI,
          ← matrixRowRank_eq_groupRank_rowSpace, matrixRowRank_eq_matrixRank]
        exact h₀_rank
      have hcard_le : matrixRank ((A.submatrix (finsetEmb I₀) (finsetEmb J₀)).submatrix fI id) ≤
          finsetSubRank A I₁ J₀ := by
        let σ : Fin (matrixRank (A.submatrix (finsetEmb I₀) (finsetEmb J₀))) → Fin I₁.card :=
          fun i => Finset.equivFin I₁ ⟨finsetEmb I₀ (fI i),
            Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        have hsub : (A.submatrix (finsetEmb I₀) (finsetEmb J₀)).submatrix fI id =
            (A.submatrix (finsetEmb I₁) (finsetEmb J₀)).submatrix σ id := by
          ext i j
          simp only [Matrix.submatrix_apply, id_eq, σ, finsetEmb_apply, Equiv.symm_apply_apply]
        rw [hsub]
        exact matrixRank_submatrix_le hp _ σ id
      omega
  have hJ₁_card : J₁.card = s := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, matrixRank_transpose]
    exact hI₁J₀_rank
  have hJ₁_sub : J₁ ⊆ J₀ := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact ((Finset.equivFin J₀).symm (fJ j)).2
  have hI₁J₁_disj : Disjoint I₁ J₁ := Disjoint.mono hI₁_sub hJ₁_sub h₀_disj
  have hI₁J₁_col_eq : colSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₁)) =
      colSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₀)) := by
    have h1 : colSpace ((A.submatrix (finsetEmb I₁) (finsetEmb J₀)).submatrix id fJ) =
        colSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₀)) := by
      simpa [rowSpace_eq_colSpace_transpose, Matrix.transpose_submatrix] using hcolJ
    rw [← h1]
    let τ : Fin (matrixRank (A.submatrix (finsetEmb I₁) (finsetEmb J₀))ᵀ) ≃ Fin J₁.card :=
      Equiv.ofBijective (fun j => Finset.equivFin J₁ ⟨finsetEmb J₀ (fJ j),
          Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun a b h => by
          have hval : finsetEmb J₀ (fJ a) = finsetEmb J₀ (fJ b) :=
            congrArg (Subtype.val : ↥J₁ → Fin n) ((Finset.equivFin J₁).injective h)
          exact fJ.injective ((finsetEmb J₀).injective hval),
         fun k => by
          have hk := ((Finset.equivFin J₁).symm k).2
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk
          refine ⟨j, ?_⟩
          apply (Finset.equivFin J₁).symm.injective
          apply Subtype.ext
          simpa using hj⟩
    ext y
    simp only [mem_colSpace_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ τ, ?_⟩
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ => by
        have hτ : finsetEmb J₁ (τ j) = finsetEmb J₀ (fJ j) := by simp [τ, finsetEmb_apply]
        simp only [Function.comp_apply, hτ]
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ τ.symm, ?_⟩
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ => by
        have hτ : finsetEmb J₁ (τ j) = finsetEmb J₀ (fJ j) := by simp [τ, finsetEmb_apply]
        simp only [Function.comp_apply, hτ, τ.symm_apply_apply]
  have hI₁J₁_rank : finsetSubRank A I₁ J₁ = s := by
    rw [finsetSubRank, matrixRank_eq_groupRank_colSpace, hI₁J₁_col_eq]
    exact hI₁J₀_rank
  have hI₁J₁_rowcard : finsetSubRowCard A I₁ J₁ = finsetSubRowCard A I₀ J₀ := by
    rw [← hI₁_rowcard]
    obtain ⟨e1⟩ := rowSpace_equiv_colSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₁))
    obtain ⟨e2⟩ := rowSpace_equiv_colSpace (A.submatrix (finsetEmb I₁) (finsetEmb J₀))
    simp only [finsetSubRowCard, Fintype.card_congr e1.toEquiv, Fintype.card_congr e2.toEquiv,
      hI₁J₁_col_eq]
  let U : Finset (Fin n) := J₁ᶜ
  have hcoeff : ∀ t : Fin n, t ∈ U \ I₁ →
      ∃ a : Fin I₁.card → ZMod (p ^ α),
        ∀ j : Fin n, j ∉ I₁ → j ≠ t →
          A t j = ∑ i : Fin I₁.card, a i * A (finsetEmb I₁ i) j := by
    intro t ht
    have htU : t ∈ U := (Finset.mem_sdiff.mp ht).1
    have htJ : t ∉ J₁ := Finset.mem_compl.mp htU
    let Rt : Finset (Fin n) := insert t I₁
    let Kt : Finset (Fin n) := Rtᶜ
    have hRtKt_disj : Disjoint Rt Kt := disjoint_compl_right
    have hI₁_Rt : I₁ ⊆ Rt := Finset.subset_insert t I₁
    have hJ₁_Kt : J₁ ⊆ Kt := by
      intro x hx
      rw [Finset.mem_compl, Finset.mem_insert]
      rintro (rfl | hxI)
      · exact htJ hx
      · exact Finset.disjoint_left.mp hI₁J₁_disj hxI hx
    have hRtKt_rank_le : finsetSubRank A Rt Kt ≤ s :=
      hmax_rank (Rt, Kt) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRtKt_disj⟩)
    have hRtKt_rank_ge : s ≤ finsetSubRank A Rt Kt := by
      rw [← hI₁J₁_rank]
      let f : Fin I₁.card → Fin Rt.card := fun i =>
        Finset.equivFin Rt ⟨finsetEmb I₁ i, hI₁_Rt ((Finset.equivFin I₁).symm i).2⟩
      let g : Fin J₁.card → Fin Kt.card := fun j =>
        Finset.equivFin Kt ⟨finsetEmb J₁ j, hJ₁_Kt ((Finset.equivFin J₁).symm j).2⟩
      have hsub : A.submatrix (finsetEmb I₁) (finsetEmb J₁) =
          (A.submatrix (finsetEmb Rt) (finsetEmb Kt)).submatrix f g := by
        ext i j; simp [f, g, finsetEmb_apply]
      rw [finsetSubRank, hsub]
      exact matrixRank_submatrix_le hp _ f g
    have hRtKt_top : (Rt, Kt) ∈ topPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRtKt_disj⟩,
        le_antisymm hRtKt_rank_le hRtKt_rank_ge⟩
    have hcard_chain1 : finsetSubRowCard A I₁ J₁ ≤ finsetSubRowCard A I₁ Kt :=
      finsetSubRowCard_mono_right A hJ₁_Kt
    have hcard_chain2 : finsetSubRowCard A I₁ Kt ≤ finsetSubRowCard A Rt Kt :=
      finsetSubRowCard_mono_left A hI₁_Rt
    have hcard_chain3 : finsetSubRowCard A Rt Kt ≤ finsetSubRowCard A I₁ J₁ := by
      rw [hI₁J₁_rowcard]; exact h₀_card (Rt, Kt) hRtKt_top
    have hcard_eq : finsetSubRowCard A I₁ Kt = finsetSubRowCard A Rt Kt := by omega
    have hsub_row : rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb Kt)) ≤
        rowSpace (A.submatrix (finsetEmb Rt) (finsetEmb Kt)) := by
      rintro _ ⟨x, rfl⟩
      let f : Fin I₁.card → Fin Rt.card := fun i =>
        Finset.equivFin Rt ⟨finsetEmb I₁ i, hI₁_Rt ((Finset.equivFin I₁).symm i).2⟩
      refine ⟨fun k => ∑ i : Fin I₁.card, if f i = k then x i else 0, ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (f i)]
      · have hfi : finsetEmb Rt (f i) = finsetEmb I₁ i := by simp [f, finsetEmb_apply]
        simp [hfi]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrow_eq : rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb Kt)) =
        rowSpace (A.submatrix (finsetEmb Rt) (finsetEmb Kt)) := by
      have hfin : (SetLike.coe (rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb Kt)))).toFinset =
          (SetLike.coe (rowSpace (A.submatrix (finsetEmb Rt) (finsetEmb Kt)))).toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => by
          rw [Set.mem_toFinset] at hx ⊢; exact hsub_row hx) ?_
        simp only [Set.toFinset_card]
        exact le_of_eq hcard_eq.symm
      ext y
      have := Finset.ext_iff.mp hfin y
      simpa only [Set.mem_toFinset, SetLike.mem_coe] using this
    let kt : Fin Rt.card := Finset.equivFin Rt ⟨t, Finset.mem_insert_self t I₁⟩
    have hrow_t : (fun j : Fin Kt.card => A t (finsetEmb Kt j)) ∈
        rowSpace (A.submatrix (finsetEmb I₁) (finsetEmb Kt)) := by
      rw [hrow_eq]
      refine ⟨Pi.single kt 1, ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      rw [Finset.sum_eq_single kt]
      · simp [kt, finsetEmb_apply]
      · intro k _ hkt; simp [Pi.single_eq_of_ne hkt]
      · intro h; exact (h (Finset.mem_univ kt)).elim
    rcases hrow_t with ⟨a, ha⟩
    refine ⟨a, fun j hjI hjt => ?_⟩
    have hjKt : j ∈ Kt := by
      rw [Finset.mem_compl, Finset.mem_insert]
      rintro (rfl | hj')
      · exact hjt rfl
      · exact hjI hj'
    let kj : Fin Kt.card := Finset.equivFin Kt ⟨j, hjKt⟩
    have hkj := congrFun ha.symm kj
    have hkj_val : finsetEmb Kt kj = j := by simp [kj, finsetEmb_apply]
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hkj_val, mul_comm] using hkj
  let D : Fin n → ZMod (p ^ α) := fun t =>
    if ht : t ∈ U \ I₁ then
      (∑ i : Fin I₁.card, (hcoeff t ht).choose i * A (finsetEmb I₁ i) t) - A t t
    else 0
  let B := A + Matrix.diagonal D
  let M₁ : Matrix (Fin n) (Fin n) (ZMod (p ^ α)) := Matrix.of fun t j =>
    if t ∈ U ∧ j ∉ I₁ then B t j else 0
  let M₂ : Matrix (Fin n) (Fin n) (ZMod (p ^ α)) := Matrix.of fun t j =>
    if t ∈ U ∧ j ∈ I₁ then B t j else 0
  let M₃ : Matrix (Fin n) (Fin n) (ZMod (p ^ α)) := Matrix.of fun t j =>
    if t ∉ U then B t j else 0
  have hBsplit : B = M₁ + M₂ + M₃ := by
    ext t j
    simp only [M₁, M₂, M₃, Matrix.add_apply, Matrix.of_apply]
    by_cases ht : t ∈ U <;> by_cases hj : j ∈ I₁ <;> simp [ht, hj]
  have hM₁_rank : matrixRank M₁ ≤ s := by
    rw [← matrixRowRank_eq_matrixRank]
    have hrowM₁ : rowSpace M₁ ≤ rowSpace (M₁.submatrix (finsetEmb I₁) id) := by
      rintro _ ⟨x, rfl⟩
      have hrow_t : ∀ t : Fin n, ∃ c : Fin I₁.card → ZMod (p ^ α),
          M₁ t = (M₁.submatrix (finsetEmb I₁) id)ᵀ *ᵥ c := by
        intro t
        by_cases htU : t ∈ U
        · by_cases htI : t ∈ I₁
          · let ki : Fin I₁.card := Finset.equivFin I₁ ⟨t, htI⟩
            refine ⟨Pi.single ki 1, ?_⟩
            funext j
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
              id_eq]
            rw [Finset.sum_eq_single ki]
            · simp [ki, finsetEmb_apply]
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro h; exact (h (Finset.mem_univ ki)).elim
          · have htS : t ∈ U \ I₁ := Finset.mem_sdiff.mpr ⟨htU, htI⟩
            refine ⟨(hcoeff t htS).choose, ?_⟩
            funext j
            simp only [M₁, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Matrix.submatrix_apply, id_eq]
            by_cases hjI : j ∈ I₁
            · simp [hjI]
            · simp only [htU, hjI, not_false_eq_true, and_self, ↓reduceIte]
              have hfinU : ∀ i : Fin I₁.card, finsetEmb I₁ i ∈ U := fun i =>
                Finset.mem_compl.mpr (Finset.disjoint_left.mp hI₁J₁_disj
                  ((Finset.equivFin I₁).symm i).2)
              have hfinNe : ∀ i : Fin I₁.card, finsetEmb I₁ i ≠ j := fun i h =>
                hjI (h ▸ ((Finset.equivFin I₁).symm i).2)
              have hrhs : ∀ i : Fin I₁.card,
                  (if finsetEmb I₁ i ∈ U ∧ True then B (finsetEmb I₁ i) j else 0) =
                    A (finsetEmb I₁ i) j := fun i => by
                simp only [hfinU i, and_self, ↓reduceIte]
                simp [B, Matrix.diagonal_apply_ne _ (hfinNe i)]
              have hsum_rhs :
                  (∑ i : Fin I₁.card,
                    (if finsetEmb I₁ i ∈ U ∧ True then B (finsetEmb I₁ i) j else 0) *
                      (hcoeff t htS).choose i) =
                  ∑ i : Fin I₁.card, A (finsetEmb I₁ i) j * (hcoeff t htS).choose i :=
                Finset.sum_congr rfl fun i _ => by rw [hrhs i]
              rw [hsum_rhs]
              by_cases hjt : j = t
              · subst hjt
                simp only [B, Matrix.add_apply, Matrix.diagonal_apply_eq, D, htS, ↓reduceDIte]
                have hcomm : (∑ i : Fin I₁.card, A (finsetEmb I₁ i) j * (hcoeff j htS).choose i) =
                    ∑ i : Fin I₁.card, (hcoeff j htS).choose i * A (finsetEmb I₁ i) j :=
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
                rw [hcomm]
                ring
              · have hB : B t j = A t j := by simp [B, Matrix.diagonal_apply_ne _ (Ne.symm hjt)]
                rw [hB, (hcoeff t htS).choose_spec j hjI hjt]
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        · refine ⟨0, ?_⟩
          funext j; simp [M₁, htU]
      choose c hc using hrow_t
      refine ⟨fun i => ∑ t : Fin n, x t * c t i, ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
      have hx : ∀ t, M₁ t j = ∑ i : Fin I₁.card, M₁ (finsetEmb I₁ i) j * c t i := fun t => by
        simpa [Matrix.mulVec, dotProduct] using congrFun (hc t) j
      calc
        ∑ i : Fin I₁.card, M₁ (finsetEmb I₁ i) j * ∑ t : Fin n, x t * c t i
            = ∑ i : Fin I₁.card, ∑ t : Fin n, M₁ (finsetEmb I₁ i) j * (x t * c t i) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ t : Fin n, ∑ i : Fin I₁.card, M₁ (finsetEmb I₁ i) j * (x t * c t i) :=
              Finset.sum_comm
        _ = ∑ t : Fin n, (∑ i : Fin I₁.card, M₁ (finsetEmb I₁ i) j * c t i) * x t :=
              Finset.sum_congr rfl fun t _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ t : Fin n, M₁ t j * x t := Finset.sum_congr rfl fun t _ => by rw [← hx t]
    exact (groupRank_le_of_le_primePow (α := α) hp
      (fun y => funext fun i => by simp [nsmul_eq_mul]) hrowM₁).trans
      (by
        rw [← matrixRowRank_eq_groupRank_rowSpace, matrixRowRank_eq_matrixRank, ← hI₁_card]
        exact matrixRank_le_rows hp _)
  have hM₂_rank : matrixRank M₂ ≤ s := by
    have hcolM₂ : colSpace M₂ ≤ colSpace (M₂.submatrix id (finsetEmb I₁)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun i => x (finsetEmb I₁ i), ?_⟩
      funext t
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ I₁) (fun j _ hj => by simp [M₂, hj])]
      conv_rhs => rw [← finsetEmb_map_univ I₁]
      rw [Finset.sum_map]
    exact (groupRank_le_of_le_primePow (α := α) hp
      (fun y => funext fun i => by simp [nsmul_eq_mul]) hcolM₂).trans
      (by rw [← hI₁_card]; exact matrixRank_le_cols hp _)
  have hM₃_rank : matrixRank M₃ ≤ s := by
    rw [← matrixRowRank_eq_matrixRank]
    have hrowM₃ : rowSpace M₃ ≤ rowSpace (M₃.submatrix (finsetEmb J₁) id) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun i => x (finsetEmb J₁ i), ?_⟩
      funext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ J₁) (fun t _ ht => by
        have htU : t ∈ U := Finset.mem_compl.mpr ht
        simp [M₃, htU])]
      conv_rhs => rw [← finsetEmb_map_univ J₁]
      rw [Finset.sum_map]
    exact (groupRank_le_of_le_primePow (α := α) hp
      (fun y => funext fun i => by simp [nsmul_eq_mul]) hrowM₃).trans
      (by
        rw [← matrixRowRank_eq_groupRank_rowSpace, matrixRowRank_eq_matrixRank, ← hJ₁_card]
        exact matrixRank_le_rows hp _)
  have hBrank : matrixRank B ≤ 3 * s := by
    rw [hBsplit]
    have h1 := matrixRank_add_le hp (M₁ + M₂) M₃
    have h2 := matrixRank_add_le hp M₁ M₂
    omega
  have hr_le : r ≤ 3 * s := (hrig D).trans hBrank
  let e₁ : Fin s ↪ Fin n := (Fin.castOrderIso hI₁_card.symm).toEmbedding.trans (finsetEmb I₁)
  let e₂ : Fin s ↪ Fin n := (Fin.castOrderIso hJ₁_card.symm).toEmbedding.trans (finsetEmb J₁)
  have hmap₁ : Finset.univ.map e₁ = I₁ := by
    rw [← finsetEmb_map_univ I₁]
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e₁, Function.Embedding.trans_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩,
      fun ⟨j, hj⟩ => ⟨⟨j.1, hI₁_card ▸ j.2⟩, by simpa using hj⟩⟩
  have hmap₂ : Finset.univ.map e₂ = J₁ := by
    rw [← finsetEmb_map_univ J₁]
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e₂, Function.Embedding.trans_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩,
      fun ⟨j, hj⟩ => ⟨⟨j.1, hJ₁_card ▸ j.2⟩, by simpa using hj⟩⟩
  have hrank_e : matrixRank (A.submatrix e₁ e₂) = s := by
    refine le_antisymm (matrixRank_le_rows hp _) ?_
    have hsub : A.submatrix (finsetEmb I₁) (finsetEmb J₁) =
        (A.submatrix e₁ e₂).submatrix (Fin.castOrderIso hI₁_card) (Fin.castOrderIso hJ₁_card) := by
      ext i j; simp [e₁, e₂]
    have hge : finsetSubRank A I₁ J₁ ≤ matrixRank (A.submatrix e₁ e₂) := by
      rw [finsetSubRank, hsub]
      exact matrixRank_submatrix_le hp _ _ _
    omega
  refine ⟨s, e₁, e₂, ?_, hrank_e, by omega⟩
  rw [hmap₁, hmap₂]
  exact hI₁J₁_disj

/-! ### 3. Lemma 4.6 (`lem:wt`): Hamming weight bound for `v + A w` -/

/-- Base-2 binary entropy `H₂(t) = -t log₂ t - (1 - t) log₂ (1 - t)` (with `0 * log₂ 0 = 0`). -/
@[expose] noncomputable def binEntropyBits (t : ℝ) : ℝ :=
  -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t)

theorem binEntropyBits_eq (t : ℝ) :
    binEntropyBits t = -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t) := rfl

/-- Elementary binomial tail bound: for `0 ≤ t ≤ 1/2` and `d ≤ t * r`,
`∑_{j ≤ d} r.choose j ≤ 2 ^ (r * binEntropyBits t)`. -/
theorem sum_choose_le_rpow_binEntropyBits {r d : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (hthalf : t ≤ 1 / 2) (hd : (d : ℝ) ≤ t * (r : ℝ)) :
    ((∑ j ∈ Finset.range (d + 1), r.choose j : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((r : ℝ) * binEntropyBits t) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · have hd0 : d = 0 := by
      have : (d : ℝ) ≤ 0 := by simpa using hd
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hd0
    simp [binEntropyBits]
  · have h1mt_pos : 0 < 1 - t := by linarith
    have hratio_le1 : t / (1 - t) ≤ 1 := (div_le_one h1mt_pos).mpr (by linarith)
    have hratio_pos : 0 < t / (1 - t) := div_pos htpos h1mt_pos
    have hterm_ge : ∀ j ∈ Finset.range (d + 1),
        t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ)) ≤
          t ^ j * (1 - t) ^ (r - j) := by
      intro j hj
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjr : (j : ℝ) ≤ t * (r : ℝ) := le_trans (by exact_mod_cast hjle) hd
      have hjr_nat : j ≤ r := by
        have : (j : ℝ) ≤ (r : ℝ) := by nlinarith
        exact_mod_cast this
      have hpow_le : (t / (1 - t)) ^ (t * (r : ℝ)) ≤ (t / (1 - t)) ^ (j : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hjr
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg h1mt_pos.le (r : ℝ))
      have hlhs : (t / (1 - t)) ^ (t * (r : ℝ)) * (1 - t) ^ (r : ℝ) =
          t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ)) := by
        rw [Real.div_rpow htpos.le h1mt_pos.le, div_mul_eq_mul_div,
          mul_div_assoc, ← Real.rpow_sub h1mt_pos]
        congr 2; ring
      have hrhs : (t / (1 - t)) ^ (j : ℝ) * (1 - t) ^ (r : ℝ) =
          t ^ j * (1 - t) ^ (r - j) := by
        rw [Real.div_rpow htpos.le h1mt_pos.le, div_mul_eq_mul_div,
          mul_div_assoc, ← Real.rpow_sub h1mt_pos, Real.rpow_natCast,
          ← Nat.cast_sub hjr_nat, Real.rpow_natCast]
      linarith
    have hbinom :
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (t ^ j * (1 - t) ^ (r - j)) = 1 := by
      have h := add_pow t (1 - t) r
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdr : d ≤ r := by
      have : (d : ℝ) ≤ (r : ℝ) := by nlinarith
      exact_mod_cast this
    have hsum_le : (∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ)) *
        (t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ))) ≤ 1 := by
      rw [Finset.sum_mul]
      calc
        ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) *
            (t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ)))
            ≤ ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) * (t ^ j * (1 - t) ^ (r - j)) :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hterm_ge j hj) (Nat.cast_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (t ^ j * (1 - t) ^ (r - j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hdr 1))
            (fun _ _ _ => by positivity)
        _ = 1 := hbinom
    have hbase_pos : 0 < t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ)) := by positivity
    have hbase_eq : (t ^ (t * (r : ℝ)) * (1 - t) ^ ((1 - t) * (r : ℝ)))⁻¹ =
        (2 : ℝ) ^ ((r : ℝ) * binEntropyBits t) := by
      have ht_eq : t ^ (t * (r : ℝ)) = (2 : ℝ) ^ (Real.logb 2 t * (t * (r : ℝ))) := by
        conv_lhs =>
          arg 1
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) htpos]
        rw [← Real.rpow_mul (by norm_num)]
      have h1mt_eq : (1 - t) ^ ((1 - t) * (r : ℝ)) =
          (2 : ℝ) ^ (Real.logb 2 (1 - t) * ((1 - t) * (r : ℝ))) := by
        conv_lhs =>
          arg 1
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1mt_pos]
        rw [← Real.rpow_mul (by norm_num)]
      rw [ht_eq, h1mt_eq, ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1
      unfold binEntropyBits
      ring
    have hcast : ((∑ j ∈ Finset.range (d + 1), r.choose j : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (d + 1), (r.choose j : ℝ) := by push_cast; rfl
    rw [hcast, ← hbase_eq, ← one_div]
    exact (le_div_iff₀ hbase_pos).mpr hsum_le

/-- For a full-rank `r × r` matrix `A` over `ZMod (p ^ α)`, no nonzero `u ∈ {-1, 0, 1}^r` lies in
`ker A`. -/
private lemma fullRank_ker_signed_eq_zero {p α r : ℕ} (hp : p.Prime)
    {A : Matrix (Fin r) (Fin r) (ZMod (p ^ α))} (hA : matrixRank A = r)
    {w₁ w₂ : Cslib.BitString r}
    (heq : A *ᵥ bitVec (ZMod (p ^ α)) w₁ = A *ᵥ bitVec (ZMod (p ^ α)) w₂) :
    w₁ = w₂ := by
  classical
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  by_contra hne
  have hex : ∃ j₀ : Fin r, w₁ j₀ ≠ w₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let u : Fin r → ZMod (p ^ α) := bitVec (ZMod (p ^ α)) w₁ - bitVec (ZMod (p ^ α)) w₂
  have hAu : A *ᵥ u = 0 := by
    simp only [u, Matrix.mulVec_sub, heq, sub_self]
  have huj₀ : u j₀ = 1 ∨ u j₀ = -1 := by
    cases hw1 : w₁ j₀ <;> cases hw2 : w₂ j₀ <;>
      simp_all [u, bitVec_apply, Cslib.BitString.bitVal]
  have hcol_j₀ : ∀ i : Fin r,
      A i j₀ = ∑ j ∈ Finset.univ.erase j₀, (-(u j₀ * u j)) * A i j := by
    intro i
    have hi := congrFun hAu i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hi
    rcases huj₀ with h1 | hm1
    · rw [h1, mul_one] at hi
      have : A i j₀ = -(∑ j ∈ Finset.univ.erase j₀, A i j * u j) :=
        eq_neg_of_add_eq_zero_left hi
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [h1]; ring
    · rw [hm1, mul_neg_one] at hi
      have : A i j₀ = ∑ j ∈ Finset.univ.erase j₀, A i j * u j := by
        linear_combination -hi
      rw [this]
      refine Finset.sum_congr rfl fun j _ => by rw [hm1]; ring
  let e : Fin (r - 1) ↪ Fin r :=
    ⟨fun k => if h : k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩, by
      intro a b hab
      ext
      simp only at hab
      split_ifs at hab <;> have hval := congrArg Fin.val hab <;> dsimp at hval <;> omega⟩
  have hcol_sub : colSpace A ≤ colSpace (A.submatrix id e) := by
    rintro _ ⟨x, rfl⟩
    let y : Fin (r - 1) → ZMod (p ^ α) := fun k => x (e k) + x j₀ * (-(u j₀ * u (e k)))
    refine ⟨y, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    have hmap : Finset.univ.map e = Finset.univ.erase j₀ := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨k, rfl⟩
        change (if h : k.1 < j₀.1 then (⟨k.1, _⟩ : Fin r) else ⟨k.1 + 1, _⟩) ≠ j₀
        split_ifs <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega
      · intro hjne
        by_cases hlt : j.1 < j₀.1
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          change (if h : j.1 < j₀.1 then (⟨j.1, _⟩ : Fin r) else ⟨j.1 + 1, _⟩) = j
          simp only [hlt, ↓reduceDIte]
        · have hgt : j₀.1 < j.1 := by
            have : j.1 ≠ j₀.1 := fun h => hjne (Fin.ext h)
            omega
          refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          change (if h : j.1 - 1 < j₀.1 then (⟨j.1 - 1, _⟩ : Fin r) else ⟨j.1 - 1 + 1, _⟩) = j
          have hnot : ¬ (j.1 - 1 < j₀.1) := by omega
          simp only [hnot, ↓reduceDIte]
          ext; dsimp; omega
    calc
      ∑ k : Fin (r - 1), A i (e k) * y k
          = ∑ j ∈ Finset.univ.map e, A i j * (x j + x j₀ * (-(u j₀ * u j))) := by
            rw [Finset.sum_map]
      _ = ∑ j ∈ Finset.univ.erase j₀, (A i j * x j + x j₀ * ((-(u j₀ * u j)) * A i j)) := by
            rw [hmap]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j ∈ Finset.univ.erase j₀, A i j * x j) +
            x j₀ * ∑ j ∈ Finset.univ.erase j₀, (-(u j₀ * u j)) * A i j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ j ∈ Finset.univ.erase j₀, A i j * x j) + A i j₀ * x j₀ := by
            rw [← hcol_j₀ i, mul_comm (x j₀)]
      _ = ∑ j : Fin r, A i j * x j := by
            rw [add_comm]
            exact Finset.add_sum_erase Finset.univ (fun j => A i j * x j) (Finset.mem_univ j₀)
  have hle := (groupRank_le_of_le_primePow (α := α) hp
    (fun y => funext fun i => by simp [nsmul_eq_mul]) hcol_sub).trans
    (matrixRank_le_cols hp (A.submatrix id e))
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by subst hr0; exact Fin.elim0 j₀
  rw [← matrixRank_eq_groupRank_colSpace, hA] at hle
  omega

/-- **Lemma 4.6 (`lem:wt`, exact with zero `o(1)` error)**:
For `A : Matrix (Fin l) (Fin k) (ZMod (p ^ α))` of rank `r = matrixRank A`, any
`v : Fin l → ZMod (p ^ α)`, and any `0 ≤ t ≤ 1`:
`#{w ∈ {0, 1}^k | #{i | (v + A *ᵥ bitVec w) i ≠ 0} ≤ ⌊t * r⌋} ≤ 2 ^ (k + (t + H₂(t) - 1) * r)`. -/
theorem card_hammingWeight_add_mulVec_le {p α l k : ℕ} (hp : p.Prime)
    (A : Matrix (Fin l) (Fin k) (ZMod (p ^ α))) (v : Fin l → ZMod (p ^ α))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let r := matrixRank A
    ((Finset.univ.filter fun w : Cslib.BitString k =>
        ((Finset.univ.filter fun i : Fin l =>
          (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) + (t + binEntropyBits t - 1) * (r : ℝ)) := by
  classical
  intro r
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  by_cases hthalf : 1 / 2 ≤ t
  · have hexp_nonneg : 0 ≤ t + binEntropyBits t - 1 := by
      rcases eq_or_lt_of_le ht1 with rfl | htlt1
      · simp [binEntropyBits]
      · have h1mt_pos : 0 < 1 - t := by linarith
        have h1mt_le : 1 - t ≤ 1 / 2 := by linarith
        have hlogt : Real.logb 2 t ≤ 0 :=
          Real.logb_nonpos (by norm_num) (by linarith) ht1
        have hlog1mt : Real.logb 2 (1 - t) ≤ -1 := by
          have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h1mt_pos h1mt_le
          have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
            rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
          linarith
        unfold binEntropyBits
        nlinarith
    have hcard_le : ((Finset.univ.filter fun w : Cslib.BitString k =>
        ((Finset.univ.filter fun i : Fin l =>
          (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)).card : ℝ) ≤
        (2 : ℝ) ^ (k : ℝ) := by
      have h1 : (Finset.univ.filter fun w : Cslib.BitString k =>
          ((Finset.univ.filter fun i : Fin l =>
            (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)).card ≤ 2 ^ k := by
        calc
          _ ≤ (Finset.univ : Finset (Cslib.BitString k)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ k := by rw [Finset.card_univ, card_bitString]
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    refine hcard_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have htle : t ≤ 1 / 2 := le_of_not_ge hthalf
  let d : ℕ := Nat.floor (t * (r : ℝ))
  have hd_le_tr : (d : ℝ) ≤ t * (r : ℝ) := Nat.floor_le (by positivity)
  have hd_le_r : d ≤ r := by
    have : (d : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨eI, eJ, hA'⟩ := exists_fullRank_submatrix_of_primePow hp A
  let A' := A.submatrix eI eJ
  have hsquare_bound : ∀ v' : Fin r → ZMod (p ^ α),
      (Finset.univ.filter fun u : Cslib.BitString r =>
        (Finset.univ.filter fun i : Fin r =>
          (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u) i ≠ 0).card ≤ d).card ≤
        r.choose d * 2 ^ d := by
    intro v'
    let goodS : Finset (Fin r) → Finset (Cslib.BitString r) := fun S =>
      Finset.univ.filter fun u => ∀ i : Fin r, i ∉ S → (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u) i = 0
    have hcover : (Finset.univ.filter fun u : Cslib.BitString r =>
        (Finset.univ.filter fun i : Fin r =>
          (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u) i ≠ 0).card ≤ d) ⊆
        (Finset.univ.powersetCard d).biUnion goodS := by
      intro u hu
      have hcard := (Finset.mem_filter.mp hu).2
      let supp := Finset.univ.filter fun i : Fin r =>
        (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u) i ≠ 0
      obtain ⟨S, hsuppS, hScard⟩ :=
        Finset.exists_superset_card_eq (s := supp) hcard (by simp [hd_le_r])
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
      by_contra hne
      exact hi (hsuppS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hgoodS_card : ∀ S ∈ Finset.univ.powersetCard d, (goodS S).card ≤ 2 ^ d := by
      intro S hS
      have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
      let Sc : Finset (Fin r) := Sᶜ
      have hSccard : Sc.card = r - d := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      let eSc : Fin (r - d) ↪ Fin r :=
        (Fin.castOrderIso hSccard.symm).toEmbedding.trans (finsetEmb Sc)
      have hrank_Sc : matrixRank (A'.submatrix eSc id) = r - d :=
        matrixRank_submatrix_rows_of_fullRank hp hA' eSc
      obtain ⟨eRow, eCol, hBfull⟩ :=
        exists_fullRank_submatrix_of_primePow hp (A'.submatrix eSc id)
      let eRow' : Fin (r - d) ↪ Fin (r - d) :=
        (Fin.castOrderIso hrank_Sc.symm).toEmbedding.trans eRow
      let eCol' : Fin (r - d) ↪ Fin r :=
        (Fin.castOrderIso hrank_Sc.symm).toEmbedding.trans eCol
      let B : Matrix (Fin (r - d)) (Fin (r - d)) (ZMod (p ^ α)) :=
        A'.submatrix (eRow'.trans eSc) eCol'
      have hBrank : matrixRank B = r - d := by
        refine le_antisymm (matrixRank_le_rows hp B) ?_
        have hsub : (A'.submatrix eSc id).submatrix eRow eCol =
            B.submatrix (Fin.castOrderIso hrank_Sc) (Fin.castOrderIso hrank_Sc) := by
          ext i j; simp [B, eRow', eCol']
        have hge : matrixRank ((A'.submatrix eSc id).submatrix eRow eCol) ≤ matrixRank B := by
          rw [hsub]
          exact matrixRank_submatrix_le hp B _ _
        omega
      let T : Finset (Fin r) := Finset.univ.map eCol'
      let Tc : Finset (Fin r) := Tᶜ
      have hTcard : T.card = r - d := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hTccard : Tc.card = d := by rw [Finset.card_compl, Fintype.card_fin, hTcard]; omega
      let proj : Cslib.BitString r → (Tc → Bool) := fun u i => u i.1
      have hinj : Set.InjOn proj (goodS S : Set (Cslib.BitString r)) := by
        intro u₁ hu₁ u₂ hu₂ hproj
        have hzero : ∀ k : Fin (r - d),
            (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u₁) (eSc (eRow' k)) = 0 ∧
            (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u₂) (eSc (eRow' k)) = 0 := fun k => by
          have hknot : eSc (eRow' k) ∉ S := by
            have hkSc : eSc (eRow' k) ∈ Sc := ((Finset.equivFin Sc).symm _).2
            exact Finset.mem_compl.mp hkSc
          exact ⟨(Finset.mem_filter.mp hu₁).2 _ hknot, (Finset.mem_filter.mp hu₂).2 _ hknot⟩
        have hBeq : B *ᵥ bitVec (ZMod (p ^ α)) (u₁ ∘ eCol') =
            B *ᵥ bitVec (ZMod (p ^ α)) (u₂ ∘ eCol') := by
          funext k
          have h1 := (hzero k).1
          have h2 := (hzero k).2
          have hdiff : (A' *ᵥ bitVec (ZMod (p ^ α)) u₁) (eSc (eRow' k)) =
              (A' *ᵥ bitVec (ZMod (p ^ α)) u₂) (eSc (eRow' k)) := by
            simp only [Pi.add_apply] at h1 h2
            linear_combination h1 - h2
          simp only [Matrix.mulVec, dotProduct] at hdiff ⊢
          have hsplit : ∀ u : Cslib.BitString r,
              ∑ j : Fin r, A' (eSc (eRow' k)) j * bitVec (ZMod (p ^ α)) u j =
                (∑ j : Fin (r - d), B k j * bitVec (ZMod (p ^ α)) (u ∘ eCol') j) +
                ∑ j ∈ Tc, A' (eSc (eRow' k)) j * bitVec (ZMod (p ^ α)) u j := fun u => by
            rw [← Finset.sum_add_sum_compl T]
            congr 1
            rw [Finset.sum_map]
            rfl
          rw [hsplit u₁, hsplit u₂] at hdiff
          have hTc_eq : (∑ j ∈ Tc, A' (eSc (eRow' k)) j * bitVec (ZMod (p ^ α)) u₁ j) =
              ∑ j ∈ Tc, A' (eSc (eRow' k)) j * bitVec (ZMod (p ^ α)) u₂ j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have huj : u₁ j = u₂ j := congrFun hproj ⟨j, hj⟩
            simp only [bitVec_apply, huj]
          rw [hTc_eq] at hdiff
          exact add_right_cancel hdiff
        have hcomp := fullRank_ker_signed_eq_zero hp hBrank hBeq
        funext j
        by_cases hjT : j ∈ T
        · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hjT
          exact congrFun hcomp t
        · exact congrFun hproj ⟨j, Finset.mem_compl.mpr hjT⟩
      have hcard_le := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_fun, Fintype.card_bool, hTccard] using hcard_le
    calc
      (Finset.univ.filter fun u : Cslib.BitString r =>
          (Finset.univ.filter fun i : Fin r =>
            (v' + A' *ᵥ bitVec (ZMod (p ^ α)) u) i ≠ 0).card ≤ d).card
          ≤ ((Finset.univ.powersetCard d).biUnion goodS).card := Finset.card_le_card hcover
      _ ≤ ∑ S ∈ Finset.univ.powersetCard d, (goodS S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ Finset.univ.powersetCard d, 2 ^ d := Finset.sum_le_sum hgoodS_card
      _ = r.choose d * 2 ^ d := by simp [Finset.card_powersetCard, Fintype.card_fin]
  let J : Finset (Fin k) := Finset.univ.map eJ
  let Jc : Finset (Fin k) := Jᶜ
  have hJcard : J.card = r := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hJccard : Jc.card = k - r := by
    rw [Finset.card_compl, Fintype.card_fin, hJcard]
  have hrk : r ≤ k := matrixRank_le_cols hp A
  let splitEquiv : Cslib.BitString k ≃ (Jc → Bool) × Cslib.BitString r :=
    { toFun := fun w => (fun j => w j.1, fun t => w (eJ t))
      invFun := fun ⟨wOut, wIn⟩ j =>
        if hj : j ∈ J then
          wIn (Finset.mem_map.mp hj).choose
        else wOut ⟨j, Finset.mem_compl.mpr hj⟩
      left_inv := fun w => by
        funext j
        by_cases hj : j ∈ J
        · simp only [hj, ↓reduceDIte]
          exact congrArg w (Finset.mem_map.mp hj).choose_spec.2
        · simp [hj]
      right_inv := fun ⟨wOut, wIn⟩ => by
        ext j
        · have hj : j.1 ∉ J := Finset.mem_compl.mp j.2
          simp [hj]
        · have hj : eJ j ∈ J := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [hj, ↓reduceDIte]
          exact congrArg wIn (eJ.injective (Finset.mem_map.mp hj).choose_spec.2) }
  have hcard_split :
      (Finset.univ.filter fun w : Cslib.BitString k =>
        ((Finset.univ.filter fun i : Fin l =>
          (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)).card ≤
      2 ^ (k - r) * (r.choose d * 2 ^ d) := by
    let target := Finset.univ.filter fun w : Cslib.BitString k =>
      ((Finset.univ.filter fun i : Fin l =>
        (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)
    have hfib : ∀ wOut : Jc → Bool,
        (Finset.univ.filter fun wIn : Cslib.BitString r =>
          splitEquiv.symm (wOut, wIn) ∈ target).card ≤ r.choose d * 2 ^ d := by
      intro wOut
      let v'' : Fin r → ZMod (p ^ α) := fun i =>
        v (eI i) + ∑ j : Jc, A (eI i) j.1 * Cslib.BitString.bitVal (ZMod (p ^ α)) (wOut j)
      refine (Finset.card_le_card ?_).trans (hsquare_bound v'')
      intro wIn hwIn
      have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hwIn).2).2
      have hwt_le_d : (Finset.univ.filter fun i : Fin l =>
          (v + A *ᵥ bitVec (ZMod (p ^ α)) (splitEquiv.symm (wOut, wIn))) i ≠ 0).card ≤ d :=
        Nat.le_floor hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine le_trans ?_ hwt_le_d
      refine Finset.card_le_card_of_injOn eI ?_ (fun _ _ _ _ h => eI.injective h)
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq_coord : (v'' + A' *ᵥ bitVec (ZMod (p ^ α)) wIn) i =
          (v + A *ᵥ bitVec (ZMod (p ^ α)) (splitEquiv.symm (wOut, wIn))) (eI i) := by
        simp only [Pi.add_apply, v'', A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rw [add_assoc]
        congr 1
        rw [← Finset.sum_add_sum_compl J, add_comm]
        congr 1
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun t _ => ?_
          have ht : splitEquiv.symm (wOut, wIn) (eJ t) = wIn t :=
            congrFun (congrArg Prod.snd (splitEquiv.apply_symm_apply (wOut, wIn))) t
          rw [bitVec_apply, bitVec_apply, ht]
        · rw [← Finset.sum_coe_sort Jc]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : splitEquiv.symm (wOut, wIn) j.1 = wOut j :=
            congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (wOut, wIn))) j
          rw [bitVec_apply, hj]
      rwa [← heq_coord]
    have htotal : target.card =
        ∑ wOut : Jc → Bool,
          (Finset.univ.filter fun wIn : Cslib.BitString r =>
            splitEquiv.symm (wOut, wIn) ∈ target).card := by
      have hcard_sigma : target.card =
          (Finset.univ.sigma fun wOut : Jc → Bool =>
            Finset.univ.filter fun wIn : Cslib.BitString r =>
              splitEquiv.symm (wOut, wIn) ∈ target).card := by
        refine Finset.card_bij (fun w _ => ⟨(splitEquiv w).1, (splitEquiv w).2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          simpa using hw
        · intro w₁ _ w₂ _ h
          apply splitEquiv.injective
          exact Prod.ext (congrArg Sigma.fst h) (by
            have h2 := congrArg Sigma.snd h
            simpa using h2)
        · rintro ⟨wOut, wIn⟩ hmem
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
          refine ⟨splitEquiv.symm (wOut, wIn), hmem, ?_⟩
          simp [splitEquiv.apply_symm_apply]
      rw [hcard_sigma, Finset.card_sigma]
    rw [htotal]
    calc
      ∑ wOut : Jc → Bool,
          (Finset.univ.filter fun wIn : Cslib.BitString r =>
            splitEquiv.symm (wOut, wIn) ∈ target).card
          ≤ ∑ _wOut : Jc → Bool, (r.choose d * 2 ^ d) :=
        Finset.sum_le_sum fun wOut _ => hfib wOut
      _ = Fintype.card (Jc → Bool) * (r.choose d * 2 ^ d) := by simp
      _ = 2 ^ (k - r) * (r.choose d * 2 ^ d) := by
        simp [Fintype.card_bool, hJccard]
  have hchoose_le : (r.choose d : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) * binEntropyBits t) := by
    have h1 : r.choose d ≤ ∑ j ∈ Finset.range (d + 1), r.choose j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact (by exact_mod_cast h1 : (r.choose d : ℝ) ≤ _).trans
      (sum_choose_le_rpow_binEntropyBits ht0 htle hd_le_tr)
  have h2d_le : ((2 ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t * (r : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le_tr
  calc
    ((Finset.univ.filter fun w : Cslib.BitString k =>
        ((Finset.univ.filter fun i : Fin l =>
          (v + A *ᵥ bitVec (ZMod (p ^ α)) w) i ≠ 0).card : ℝ) ≤ t * (r : ℝ)).card : ℝ)
        ≤ ((2 ^ (k - r) * (r.choose d * 2 ^ d) : ℕ) : ℝ) := by exact_mod_cast hcard_split
    _ = ((2 ^ (k - r) : ℕ) : ℝ) * ((r.choose d : ℝ) * ((2 ^ d : ℕ) : ℝ)) := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ ((k - r : ℕ) : ℝ) *
          ((2 : ℝ) ^ ((r : ℝ) * binEntropyBits t) * (2 : ℝ) ^ (t * (r : ℝ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hchoose_le h2d_le (by positivity) (by positivity))
          (by positivity)
    _ = (2 : ℝ) ^ (((k - r : ℕ) : ℝ) + ((r : ℝ) * binEntropyBits t + t * (r : ℝ))) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    _ = (2 : ℝ) ^ ((k : ℝ) + (t + binEntropyBits t - 1) * (r : ℝ)) := by
        congr 1; rw [Nat.cast_sub hrk]; ring

end Papers.arxiv_1509_08896
