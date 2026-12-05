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

public import Papers.arxiv_1509_08896.HighRankEven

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
# High rank implies equidistribution (Section 4, Theorem 4.1)

This module proves **Theorem 4.1 (`thm:rigid`)** of Holden Lee, *"Quadratic polynomials of small
modulus cannot represent OR"* (`arXiv:1509.08896`) unconditionally under standard Lean axioms for
all `m > 1`, all prime powers `q ‖ m` (both odd and even), and all `0 < ε < 1`:

* `norm_expect_stdAddChar_le_of_nonconstant`: any nonconstant quadratic Boolean polynomial `f`
  modulo `m ≥ 2` satisfies `‖𝔼_x e_m(f(x))‖ ≤ 1 - 1 / (2 m²)`.
* `norm_expect_stdAddChar_sq_le_of_diagRigidity`: if `quadOffDiagMatrix (f mod q)` has diagonal
  rigidity `r` for some `q ‖ m`, then
  `‖𝔼_x e_m(f(x))‖² ≤ p_bad + (1 - p_bad) * exp(-r / (128 m²))` with `p_bad ≤ 2 * 2 ^ (-r / 256)`.
* `norm_expect_stdAddChar_lt_of_diagRigidity_ge`: rigid-case equidistribution bound for Section 5.
* `norm_expect_stdAddChar_lt_of_boolRank_ge` (**Theorem 4.1, `thm:rigid`**): there exists an
  explicit constant `C > 0` (`C = 100000`) such that for all `m > 1`, `n`,
  `f ∈ lowDegree (ZMod m) (Fin n) 2`, `p ∈ m.primeFactors`, and `ε ∈ (0, 1)`, if
  `C * m² * log₂(1 / ε) ≤ boolRank (modPrimePow f p)`, then `‖𝔼_x e_m(f(x))‖ < ε`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped BigOperators Matrix

/-! ### 1. Numerical binary-entropy bound -/

private lemma binEntropyBits_quarter_le : binEntropyBits (1 / 4 : ℝ) ≤ 7 / 8 := by
  have hlog2_3 : (3 / 2 : ℝ) ≤ Real.logb 2 3 := by
    have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    norm_num at hlog
    linarith
  have hlog_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.logb_inv,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have hlog_three_quarters : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  rw [binEntropyBits_eq]
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, hlog_quarter, hlog_three_quarters]
  linarith

/-! ### 2. Nonconstant quadratic bound (`ε` near `1`) -/

/-- Any nonconstant function `h : Bool × Bool → ZMod m` (`m ≥ 2`) has character expectation norm
at most `1 - 1 / (2 m²)`. -/
private lemma norm_expect_bool_pair_le {m : ℕ} [NeZero m] (h : Bool × Bool → ZMod m)
    (hnc : ∃ p q : Bool × Bool, h p ≠ h q) :
    ‖𝔼 t : Bool × Bool, ZMod.stdAddChar (h t)‖ ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := by
  classical
  obtain ⟨p, q, hpq⟩ := hnc
  have hne : p ≠ q := fun heq => hpq (congrArg h heq)
  have hsum_split : (∑ t : Bool × Bool, ZMod.stdAddChar (h t)) =
      (ZMod.stdAddChar (h p) + ZMod.stdAddChar (h q)) +
      ∑ t ∈ (Finset.univ.erase p).erase q, ZMod.stdAddChar (h t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩)]
    ring
  have hpair_norm : ‖ZMod.stdAddChar (h p) + ZMod.stdAddChar (h q)‖ ≤
      2 * (1 - 1 / (m : ℝ) ^ 2) := by
    have hfact : ZMod.stdAddChar (h p) + ZMod.stdAddChar (h q) =
        2 * ZMod.stdAddChar (h p) * (((1 : ℂ) + ZMod.stdAddChar (h q - h p)) / 2) := by
      have hadd : ZMod.stdAddChar (h p) * ZMod.stdAddChar (h q - h p) = ZMod.stdAddChar (h q) := by
        rw [← AddChar.map_add_eq_mul, add_sub_cancel]
      linear_combination -hadd
    rw [hfact, norm_mul, norm_mul, Complex.norm_ofNat, AddChar.norm_apply, mul_one]
    exact mul_le_mul_of_nonneg_left
      (norm_one_add_stdAddChar_div_two_le (sub_ne_zero.mpr hpq.symm)) (by norm_num)
  have hrem_card : ((Finset.univ.erase p).erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p)]
    decide
  have hrem_norm : ‖∑ t ∈ (Finset.univ.erase p).erase q, ZMod.stdAddChar (h t)‖ ≤ 2 := by
    calc
      ‖∑ t ∈ (Finset.univ.erase p).erase q, ZMod.stdAddChar (h t)‖
          ≤ ∑ t ∈ (Finset.univ.erase p).erase q, ‖ZMod.stdAddChar (h t)‖ := norm_sum_le _ _
      _ = ∑ _t ∈ (Finset.univ.erase p).erase q, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => AddChar.norm_apply _ _
      _ = 2 := by simp [hrem_card]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  rw [Fintype.expect_eq_sum_div_card, hcard, norm_div, Complex.norm_natCast, Nat.cast_ofNat,
    hsum_split]
  have htri := (norm_add_le _ _).trans (add_le_add hpair_norm hrem_norm)
  have hdiv : (2 * (1 - 1 / (m : ℝ) ^ 2) + 2) / 4 = 1 - 1 / (2 * (m : ℝ) ^ 2) := by ring
  linarith

/-- Any nonconstant quadratic polynomial `f ∈ lowDegree (ZMod m) (Fin n) 2` (`m ≥ 2`) satisfies
`‖𝔼_x e_m(f(x))‖ ≤ 1 - 1 / (2 m²)`. -/
theorem norm_expect_stdAddChar_le_of_nonconstant {n m : ℕ} [NeZero m]
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (hnc : ∃ x : Cslib.BitString n, f x ≠ f (fun _ => false)) :
    ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := by
  classical
  by_cases hquad : ∃ i j : Fin n, i < j ∧ quadOffDiagMatrix f i j ≠ 0
  · obtain ⟨i₀, j₀, hij, hbij⟩ := hquad
    have hne : i₀ ≠ j₀ := ne_of_lt hij
    let S : Finset (Fin n) := {i₀, j₀}
    let Sc : Finset (Fin n) := Sᶜ
    let combine : (Sc → Bool) → Bool × Bool → Cslib.BitString n := fun z t k =>
      if k = i₀ then t.1 else if k = j₀ then t.2 else
        if hk : k ∈ Sc then z ⟨k, hk⟩ else false
    let split : Cslib.BitString n ≃ (Sc → Bool) × (Bool × Bool) :=
      { toFun := fun x => (fun k => x k.1, (x i₀, x j₀))
        invFun := fun ⟨z, t⟩ => combine z t
        left_inv := fun x => by
          funext k
          simp only [combine]
          by_cases h1 : k = i₀
          · simp [h1]
          · by_cases h2 : k = j₀
            · subst h2; simp [hne.symm]
            · have hk : k ∈ Sc := by simp [Sc, S, h1, h2]
              simp [h1, h2, hk]
        right_inv := fun ⟨z, t⟩ => by
          ext k
          · have hk1 : k.1 ≠ i₀ := fun h => (Finset.mem_compl.mp k.2) (by simp [S, h])
            have hk2 : k.1 ≠ j₀ := fun h => (Finset.mem_compl.mp k.2) (by simp [S, h])
            simp [combine, hk1, hk2, k.2]
          · simp [combine]
          · simp [combine, hne.symm] }
    have hre : (𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)) =
        𝔼 z : Sc → Bool, 𝔼 t : Bool × Bool, ZMod.stdAddChar (f (combine z t)) := by
      have hsum := Fintype.sum_equiv split (fun x => ZMod.stdAddChar (f x))
        (fun p => ZMod.stdAddChar (f (combine p.1 p.2)))
        (fun x => by rw [show combine (split x).1 (split x).2 = x from split.left_inv x])
      simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type] at hsum ⊢
      rw [hsum, Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul, Finset.sum_div,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hre]
    refine le_trans (RCLike.norm_expect_le (K := ℂ)) ?_
    refine (Finset.expect_le_expect fun z _ => norm_expect_bool_pair_le
      (fun t => f (combine z t)) ?_).trans (le_of_eq (Fintype.expect_const _))
    by_contra hconst
    push Not at hconst
    have hdiff0 : f (combine z (true, true)) - f (combine z (true, false)) -
        f (combine z (false, true)) + f (combine z (false, false)) = 0 := by
      rw [hconst (true, true) (false, false), hconst (true, false) (false, false),
        hconst (false, true) (false, false)]
      ring
    have hmix : f (combine z (true, true)) - f (combine z (true, false)) -
        f (combine z (false, true)) + f (combine z (false, false)) = quadOffDiagMatrix f i₀ j₀ := by
      rw [eval_of_mem_lowDegree_two hf (combine z (true, true)),
          eval_of_mem_lowDegree_two hf (combine z (true, false)),
          eval_of_mem_lowDegree_two hf (combine z (false, true)),
          eval_of_mem_lowDegree_two hf (combine z (false, false))]
      let c0 : Fin n → ZMod m := fun k => bitVec (ZMod m) (combine z (false, false)) k
      have hbv : ∀ (k : Fin n) (a b : Bool),
          bitVec (ZMod m) (combine z (a, b)) k =
            if k = i₀ then Cslib.BitString.bitVal (ZMod m) a
            else if k = j₀ then Cslib.BitString.bitVal (ZMod m) b
            else c0 k := fun k a b => by
        by_cases h1 : k = i₀
        · simp [combine, bitVec_apply, h1]
        · by_cases h2 : k = j₀
          · subst h2; simp [combine, bitVec_apply, hne.symm]
          · simp [combine, bitVec_apply, c0, h1, h2]
      have hlin : ∀ k : Fin n,
          bitVec (ZMod m) (combine z (true, true)) k -
          bitVec (ZMod m) (combine z (true, false)) k -
          bitVec (ZMod m) (combine z (false, true)) k +
          bitVec (ZMod m) (combine z (false, false)) k = 0 := fun k => by
        rw [hbv k true true, hbv k true false, hbv k false true, hbv k false false]
        by_cases h1 : k = i₀
        · simp [h1]
        · by_cases h2 : k = j₀
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      have hpair : ∀ k l : Fin n, k < l →
          bitVec (ZMod m) (combine z (true, true)) k * bitVec (ZMod m) (combine z (true, true)) l -
          bitVec (ZMod m) (combine z (true, false)) k *
            bitVec (ZMod m) (combine z (true, false)) l -
          bitVec (ZMod m) (combine z (false, true)) k *
            bitVec (ZMod m) (combine z (false, true)) l +
          bitVec (ZMod m) (combine z (false, false)) k *
            bitVec (ZMod m) (combine z (false, false)) l =
            if k = i₀ ∧ l = j₀ then 1 else 0 := fun k l hkl => by
        rw [hbv k true true, hbv l true true, hbv k true false, hbv l true false,
            hbv k false true, hbv l false true, hbv k false false, hbv l false false]
        by_cases hk1 : k = i₀
        · subst hk1
          by_cases hl2 : l = j₀
          · subst hl2
            simp only [↓reduceIte, hne.symm, and_self, Cslib.BitString.bitVal, Bool.false_eq_true]
            ring
          · have hl1 : l ≠ k := ne_of_gt hkl
            simp only [↓reduceIte, hl1, hl2, and_false, Cslib.BitString.bitVal, Bool.false_eq_true]
            ring
        · by_cases hk2 : k = j₀
          · subst hk2
            have hl1 : l ≠ i₀ := ne_of_gt (lt_trans hij hkl)
            have hl2 : l ≠ k := ne_of_gt hkl
            simp only [↓reduceIte, hk1, hl1, hl2, false_and, Cslib.BitString.bitVal,
              Bool.false_eq_true]
            ring
          · by_cases hl1 : l = i₀
            · subst hl1
              simp only [↓reduceIte, hk1, hk2, false_and, Cslib.BitString.bitVal,
                Bool.false_eq_true]
              ring
            · by_cases hl2 : l = j₀
              · subst hl2
                simp only [↓reduceIte, hk1, hk2, hl1, false_and, Cslib.BitString.bitVal,
                  Bool.false_eq_true]
                ring
              · simp only [↓reduceIte, hk1, hk2, hl1, hl2, false_and]
                ring
      have hlin_zero : (∑ k : Fin n, (f (fun r => decide (r = k)) - f (fun _ => false)) *
            bitVec (ZMod m) (combine z (true, true)) k) -
          (∑ k : Fin n, (f (fun r => decide (r = k)) - f (fun _ => false)) *
            bitVec (ZMod m) (combine z (true, false)) k) -
          (∑ k : Fin n, (f (fun r => decide (r = k)) - f (fun _ => false)) *
            bitVec (ZMod m) (combine z (false, true)) k) +
          (∑ k : Fin n, (f (fun r => decide (r = k)) - f (fun _ => false)) *
            bitVec (ZMod m) (combine z (false, false)) k) = 0 := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := hlin k
        linear_combination (f (fun r => decide (r = k)) - f (fun _ => false)) * hk
      have hquad_val :
          (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (true, true)) k *
              bitVec (ZMod m) (combine z (true, true)) l) -
          (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (true, false)) k *
              bitVec (ZMod m) (combine z (true, false)) l) -
          (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (false, true)) k *
              bitVec (ZMod m) (combine z (false, true)) l) +
          (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (false, false)) k *
              bitVec (ZMod m) (combine z (false, false)) l) =
          quadOffDiagMatrix f i₀ j₀ := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        have hterm : ∀ k : Fin n, ∀ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (true, true)) k *
              bitVec (ZMod m) (combine z (true, true)) l -
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (true, false)) k *
              bitVec (ZMod m) (combine z (true, false)) l -
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (false, true)) k *
              bitVec (ZMod m) (combine z (false, true)) l +
            quadOffDiagMatrix f k l * bitVec (ZMod m) (combine z (false, false)) k *
              bitVec (ZMod m) (combine z (false, false)) l =
            if k = i₀ ∧ l = j₀ then quadOffDiagMatrix f i₀ j₀ else 0 := fun k l hl => by
          have hp := hpair k l (Finset.mem_filter.mp hl).2
          by_cases hkl : k = i₀ ∧ l = j₀
          · rcases hkl with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte] at hp ⊢
            linear_combination quadOffDiagMatrix f k l * hp
          · simp only [hkl, ↓reduceIte] at hp ⊢
            linear_combination quadOffDiagMatrix f k l * hp
        calc
          _ = ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k < l),
                if k = i₀ ∧ l = j₀ then quadOffDiagMatrix f i₀ j₀ else 0 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => hterm k l hl
          _ = quadOffDiagMatrix f i₀ j₀ := by
            rw [Finset.sum_eq_single i₀]
            · rw [Finset.sum_eq_single j₀]
              · simp
              · intro l _ hlj; simp [hlj]
              · intro hj; exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hij⟩)).elim
            · intro k _ hki
              refine Finset.sum_eq_zero fun l _ => by simp [hki]
            · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      linear_combination hlin_zero + hquad_val
    exact hbij (hmix.symm.trans hdiff0)
  · push Not at hquad
    let c : Fin n → ZMod m := fun i => f (fun k => decide (k = i)) - f (fun _ => false)
    have hlin_f : ∀ x : Cslib.BitString n,
        f x = f (fun _ => false) + ∑ i : Fin n, c i * bitVec (ZMod m) x i := fun x => by
      rw [eval_of_mem_lowDegree_two hf x]
      have hq0 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          quadOffDiagMatrix f i j * bitVec (ZMod m) x i * bitVec (ZMod m) x j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        rw [hquad i j (Finset.mem_filter.mp hj).2, zero_mul, zero_mul]
      rw [hq0, add_zero]
    have hc_ne : ∃ i : Fin n, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨x, hx⟩ := hnc
      apply hx
      rw [hlin_f x]
      simp [hall]
    obtain ⟨i0, hi0⟩ := hc_ne
    have ht_ge1 : 1 ≤ (Finset.univ.filter fun i : Fin n => c i ≠ 0).card :=
      Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    have hpull : (𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)) =
        ZMod.stdAddChar (f (fun _ => false)) *
          𝔼 x : Cslib.BitString n, ZMod.stdAddChar (∑ i : Fin n, c i * bitVec (ZMod m) x i) := by
      have hfun : (fun x : Cslib.BitString n => ZMod.stdAddChar (f x)) =
          fun x => ZMod.stdAddChar (f (fun _ => false)) *
            ZMod.stdAddChar (∑ i : Fin n, c i * bitVec (ZMod m) x i) :=
        funext fun x => by rw [hlin_f x, AddChar.map_add_eq_mul]
      rw [hfun, Finset.mul_expect]
    rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
    have hbd := (norm_expect_stdAddChar_linear_le c).1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have := NeZero.ne m; exact_mod_cast (by omega : 1 ≤ m)
    have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have : 1 / (m : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
      linarith
    have hle1 : 1 - 1 / (m : ℝ) ^ 2 ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
      linarith
    have hpow_le : (1 - 1 / (m : ℝ) ^ 2) ^ (Finset.univ.filter fun i : Fin n => c i ≠ 0).card ≤
        1 - 1 / (m : ℝ) ^ 2 := by
      simpa using pow_le_pow_of_le_one hnonneg hle1 ht_ge1
    have hhalf : 1 - 1 / (m : ℝ) ^ 2 ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := by
      have : 1 / (2 * (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    exact hbd.trans (hpow_le.trans hhalf)

/-! ### 3. Rigid case (`diagRigidity ≥ r` for any prime power `q ‖ m`) -/

/-- **Rigid-case equidistribution bound**: If `q = p ^ α ‖ m` (`p ∈ m.primeFactors`) and
`r = diagRigidity (quadOffDiagMatrix (modPrimePow f p))`, then
`‖𝔼_x e_m(f(x))‖² ≤ p_bad + (1 - p_bad) * exp(-r / (128 m²))` with
`0 ≤ p_bad ≤ 2 * 2 ^ (-r / 256)`. -/
theorem norm_expect_stdAddChar_sq_le_of_diagRigidity {n m : ℕ} (hm : 2 ≤ m)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (p : m.primeFactors) :
    let r := diagRigidity (quadOffDiagMatrix (modPrimePow f p))
    have : NeZero m := ⟨by omega⟩
    ∃ pBad : ℝ, 0 ≤ pBad ∧ pBad ≤ 2 * (2 : ℝ) ^ (-(r : ℝ) / 256) ∧
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 ≤
        pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := by
  classical
  intro r
  have : NeZero m := ⟨by omega⟩
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  set α := m.factorization p.1
  set q := primePowMod m p.1
  have hqdvd : q ∣ m := Nat.ordProj_dvd m p.1
  have : NeZero q := ⟨pow_ne_zero α hp.ne_zero⟩
  let φ := ZMod.castHom hqdvd (ZMod q)
  let B := quadOffDiagMatrix f
  let Bq := quadOffDiagMatrix (modPrimePow f p)
  have hBq_eq : Bq = B.map φ := quadOffDiagMatrix_map_castHom hqdvd f
  obtain ⟨s, e₁, e₂, hdisj, hfull, hr4s⟩ :=
    exists_disjoint_fullRank_submatrix_of_isDiagonalRigid hp (isDiagonalRigid_diagRigidity Bq)
  let I₁ : Finset (Fin n) := Finset.univ.map e₁
  let I₂ : Finset (Fin n) := Finset.univ.map e₂
  let I₁c : Finset (Fin n) := I₁ᶜ
  let I₂c : Finset (Fin n) := I₂ᶜ
  have hI₁_card : I₁.card = s := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hI₂_card : I₂.card = s := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let good : Cslib.BitString n × Cslib.BitString n → Prop := fun ⟨a, sgn⟩ =>
    (r : ℝ) / 128 ≤
      ((Finset.univ.filter fun i : Fin n =>
        a i = false ∧ (B *ᵥ signedMask (ZMod m) a sgn) i ≠ 0).card : ℝ)
  let badFinset : Finset (Cslib.BitString n × Cslib.BitString n) :=
    Finset.univ.filter fun p => ¬ good p
  let pBad : ℝ :=
    (badFinset.card : ℝ) / ((Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℕ) : ℝ)
  have hpBad_nonneg : 0 ≤ pBad := by positivity
  have hweyl : ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 ≤
      pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := by
    have h1 := norm_expect_stdAddChar_sq_le hf
    have h2 : (𝔼 a : Cslib.BitString n, 𝔼 sgn : Cslib.BitString n,
        ‖𝔼 u : Cslib.BitString n, ZMod.stdAddChar
          (∑ i : Fin n, if a i then 0 else
            (B *ᵥ signedMask (ZMod m) a sgn) i * bitVec (ZMod m) u i)‖) ≤
        𝔼 pair : Cslib.BitString n × Cslib.BitString n,
          if good pair then Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) else 1 := by
      have hprod_exp : (𝔼 a : Cslib.BitString n, 𝔼 sgn : Cslib.BitString n,
          ‖𝔼 u : Cslib.BitString n, ZMod.stdAddChar
            (∑ i : Fin n, if a i then 0 else
              (B *ᵥ signedMask (ZMod m) a sgn) i * bitVec (ZMod m) u i)‖) =
          𝔼 pair : Cslib.BitString n × Cslib.BitString n,
            ‖𝔼 u : Cslib.BitString n, ZMod.stdAddChar
              (∑ i : Fin n, if pair.1 i then 0 else
                (B *ᵥ signedMask (ZMod m) pair.1 pair.2) i * bitVec (ZMod m) u i)‖ := by
        simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
          Nat.cast_mul, Finset.sum_div, div_mul_eq_div_div]
      rw [hprod_exp]
      refine Finset.expect_le_expect fun ⟨a, sgn⟩ _ => ?_
      split_ifs with hg
      · let coeff : Fin n → ZMod m := fun i =>
          if a i then 0 else (B *ᵥ signedMask (ZMod m) a sgn) i
        have hlin := (norm_expect_stdAddChar_linear_le coeff).1.trans
          (norm_expect_stdAddChar_linear_le coeff).2
        have hcnt : (Finset.univ.filter fun i : Fin n => coeff i ≠ 0) =
            Finset.univ.filter fun i : Fin n =>
              a i = false ∧ (B *ᵥ signedMask (ZMod m) a sgn) i ≠ 0 := by
          ext i
          cases hai : a i <;> simp [coeff, hai]
        have hfun : (fun u : Cslib.BitString n => ZMod.stdAddChar
            (∑ i : Fin n, if a i then 0 else
              (B *ᵥ signedMask (ZMod m) a sgn) i * bitVec (ZMod m) u i)) =
            fun u => ZMod.stdAddChar (∑ i : Fin n, coeff i * bitVec (ZMod m) u i) := by
          funext u; congr 1
          refine Finset.sum_congr rfl fun i _ => by cases hai : a i <;> simp [coeff, hai]
        rw [hfun]
        refine hlin.trans ?_
        rw [hcnt]
        refine Real.exp_le_exp.mpr ?_
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have h128 : (r : ℝ) / (128 * (m : ℝ) ^ 2) = ((r : ℝ) / 128) / (m : ℝ) ^ 2 := by ring
        rw [neg_div, neg_div, h128]
        exact neg_le_neg (div_le_div_of_nonneg_right hg hm2_pos.le)
      · refine le_trans (RCLike.norm_expect_le (K := ℂ)) (le_of_eq ?_)
        calc
          𝔼 u : Cslib.BitString n, ‖ZMod.stdAddChar _‖
              = 𝔼 _u : Cslib.BitString n, (1 : ℝ) :=
            Finset.expect_congr rfl fun _ _ => AddChar.norm_apply _ _
          _ = 1 := Fintype.expect_const _
    have heval : (𝔼 pair : Cslib.BitString n × Cslib.BitString n,
        if good pair then Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) else 1) =
        pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have htot : (Finset.univ.filter good).card + badFinset.card =
          Fintype.card (Cslib.BitString n × Cslib.BitString n) := by
        simpa [badFinset] using Finset.card_filter_add_card_filter_not (s := Finset.univ) good
      have hcard_pos : (0 : ℝ) < (Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Cslib.BitString n × Cslib.BitString n)
      have hgood_cast : ((Finset.univ.filter good).card : ℝ) =
          (Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℝ) - (badFinset.card : ℝ) := by
        have : ((Finset.univ.filter good).card : ℝ) + (badFinset.card : ℝ) =
            (Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℝ) := by exact_mod_cast htot
        linarith
      simp only [pBad]
      rw [hgood_cast]
      field_simp [hcard_pos.ne']
      ring
    exact h1.trans (h2.trans heval.le)
  have hpBad_le : pBad ≤ 2 * (2 : ℝ) ^ (-(r : ℝ) / 256) := by
    let bad1 : Finset (Cslib.BitString n × Cslib.BitString n) :=
      Finset.univ.filter fun pair =>
        ((I₁.filter fun i => pair.1 i = false).card : ℝ) < (s : ℝ) / 4
    let bad2 : Finset (Cslib.BitString n × Cslib.BitString n) :=
      Finset.univ.filter fun pair =>
        (s : ℝ) / 4 ≤ ((I₁.filter fun i => pair.1 i = false).card : ℝ) ∧ ¬ good pair
    have hsub : badFinset ⊆ bad1 ∪ bad2 := by
      intro pair hpair
      rw [Finset.mem_union]
      by_cases h1 : ((I₁.filter fun i => pair.1 i = false).card : ℝ) < (s : ℝ) / 4
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, not_lt.mp h1, (Finset.mem_filter.mp hpair).2⟩)
    have hbad1 : (bad1.card : ℝ) ≤
        ((Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(s : ℝ) / 8) := by
      let d := Nat.floor ((1 / 4 : ℝ) * (s : ℝ))
      let eSplit : Cslib.BitString n ≃ (I₁c → Bool) × Cslib.BitString s :=
        { toFun := fun a => (fun i => a i.1, fun t => a (e₁ t))
          invFun := fun ⟨aOut, aIn⟩ i =>
            if hi : i ∈ I₁ then aIn (Finset.mem_map.mp hi).choose
            else aOut ⟨i, Finset.mem_compl.mpr hi⟩
          left_inv := fun a => by
            funext i
            by_cases hi : i ∈ I₁
            · simp only [hi, ↓reduceDIte]
              exact congrArg a (Finset.mem_map.mp hi).choose_spec.2
            · simp [hi]
          right_inv := fun ⟨aOut, aIn⟩ => by
            ext i
            · have hi : i.1 ∉ I₁ := Finset.mem_compl.mp i.2
              simp [hi]
            · have hi : e₁ i ∈ I₁ := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
              simp only [hi, ↓reduceDIte]
              exact congrArg aIn (e₁.injective (Finset.mem_map.mp hi).choose_spec.2) }
      have hbad1_card : bad1.card ≤
          Fintype.card (Cslib.BitString n) *
            (Fintype.card (I₁c → Bool) *
              (Finset.univ.filter fun u : Cslib.BitString s =>
                (Finset.univ.filter fun t : Fin s => u t = false).card ≤ d).card) := by
        have hprod_le : bad1.card ≤
            ((Finset.univ.filter fun a : Cslib.BitString n =>
              (Finset.univ.filter fun t : Fin s => a (e₁ t) = false).card ≤ d) ×ˢ
              (Finset.univ : Finset (Cslib.BitString n))).card := by
          refine Finset.card_le_card fun ⟨a, sgn⟩ hmem => ?_
          have hlt := (Finset.mem_filter.mp hmem).2
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have hbij : (Finset.univ.filter fun t : Fin s => a (e₁ t) = false).card =
              (I₁.filter fun i => a i = false).card := by
            refine Finset.card_bij (fun t _ => e₁ t) ?_ (fun _ _ _ _ h => e₁.injective h) ?_
            · intro t ht
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp ht).2⟩
            · intro i hi
              obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi).1
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
          rw [hbij]
          exact Nat.le_floor (by linarith)
        have ha_card : (Finset.univ.filter fun a : Cslib.BitString n =>
              (Finset.univ.filter fun t : Fin s => a (e₁ t) = false).card ≤ d).card =
            Fintype.card (I₁c → Bool) *
              (Finset.univ.filter fun u : Cslib.BitString s =>
                (Finset.univ.filter fun t : Fin s => u t = false).card ≤ d).card := by
          rw [← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun a _ => eSplit a) (fun a ha => ?_)
            (fun _ _ _ _ h => eSplit.injective h) (fun ⟨aOut, aIn⟩ h => ?_)
          · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩
          · refine ⟨eSplit.symm (aOut, aIn), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              eSplit.apply_symm_apply _⟩
            have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
            have heq : ∀ t : Fin s, eSplit.symm (aOut, aIn) (e₁ t) = aIn t := fun t =>
              congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (aOut, aIn))) t
            simpa [heq] using h2
        rw [Finset.card_product, Finset.card_univ, ha_card, mul_comm] at hprod_le
        exact hprod_le
      have hwt_card : (Finset.univ.filter fun u : Cslib.BitString s =>
            (Finset.univ.filter fun t : Fin s => u t = false).card ≤ d).card =
          ∑ j ∈ Finset.range (d + 1), s.choose j := by
        have hnot : (Finset.univ.filter fun u : Cslib.BitString s =>
              (Finset.univ.filter fun t : Fin s => u t = false).card ≤ d).card =
            (Finset.univ.filter fun u : Cslib.BitString s =>
              Cslib.BitString.weight u ≤ d).card := by
          refine Finset.card_bij (fun u _ => fun t => !(u t)) ?_ ?_ ?_
          · intro u hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [Cslib.BitString.weight] using (Finset.mem_filter.mp hu).2
          · intro u₁ _ u₂ _ h; funext t
            have ht := congrFun h t
            cases h1 : u₁ t <;> cases h2 : u₂ t <;> simp_all
          · intro v hv
            refine ⟨fun t => !(v t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              funext fun t => Bool.not_not _⟩
            simpa [Cslib.BitString.weight] using (Finset.mem_filter.mp hv).2
        rw [hnot, Cslib.BitString.card_filter_weight_le, Fintype.card_fin]
      have hchoose := sum_choose_le_rpow_binEntropyBits (r := s) (d := d) (t := 1 / 4)
        (by norm_num) (by norm_num) (Nat.floor_le (by positivity))
      have hbin : (2 : ℝ) ^ ((s : ℝ) * binEntropyBits (1 / 4 : ℝ)) ≤
          (2 : ℝ) ^ ((s : ℝ) * (7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left binEntropyBits_quarter_le (Nat.cast_nonneg s))
      have hcard_eq : ((Fintype.card (Cslib.BitString n) * Fintype.card (I₁c → Bool) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((s : ℝ) * (7 / 8 : ℝ)) =
          ((Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(s : ℝ) / 8) := by
        have hsn : s ≤ n := by rw [← hI₁_card]; simpa using Finset.card_le_univ I₁
        have hI₁c : I₁c.card = n - s := by
          rw [Finset.card_compl, Fintype.card_fin, hI₁_card]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
          Fintype.card_fin, hI₁c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Real.rpow_natCast (2 : ℝ) (n - s), ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        rw [Nat.cast_sub hsn]
        ring
      have hcast : (bad1.card : ℝ) ≤
          (Fintype.card (Cslib.BitString n) : ℝ) * (Fintype.card (I₁c → Bool) : ℝ) *
            ((Finset.univ.filter fun u : Cslib.BitString s =>
              (Finset.univ.filter fun t : Fin s => u t = false).card ≤ d).card : ℝ) := by
        rw [← mul_assoc] at hbad1_card
        exact_mod_cast hbad1_card
      rw [hwt_card] at hcast
      calc
        (bad1.card : ℝ)
            ≤ (Fintype.card (Cslib.BitString n) : ℝ) * (Fintype.card (I₁c → Bool) : ℝ) *
                ((∑ j ∈ Finset.range (d + 1), s.choose j : ℕ) : ℝ) := by
              simpa [mul_assoc] using hcast
        _ ≤ (Fintype.card (Cslib.BitString n) : ℝ) * (Fintype.card (I₁c → Bool) : ℝ) *
              (2 : ℝ) ^ ((s : ℝ) * (7 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hchoose.trans hbin) (by positivity)
        _ = ((Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℕ) : ℝ) *
              (2 : ℝ) ^ (-(s : ℝ) / 8) := by
              simpa [Nat.cast_mul] using hcard_eq
    have hbad2 : (bad2.card : ℝ) ≤
        ((Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(s : ℝ) / 64) := by
      let eSplit2 : Cslib.BitString n ≃ (I₂c → Bool) × Cslib.BitString s :=
        { toFun := fun a => (fun i => a i.1, fun t => a (e₂ t))
          invFun := fun ⟨aOut, aIn⟩ i =>
            if hi : i ∈ I₂ then aIn (Finset.mem_map.mp hi).choose
            else aOut ⟨i, Finset.mem_compl.mpr hi⟩
          left_inv := fun a => by
            funext i
            by_cases hi : i ∈ I₂
            · simp only [hi, ↓reduceDIte]
              exact congrArg a (Finset.mem_map.mp hi).choose_spec.2
            · simp [hi]
          right_inv := fun ⟨aOut, aIn⟩ => by
            ext i
            · have hi : i.1 ∉ I₂ := Finset.mem_compl.mp i.2
              simp [hi]
            · have hi : e₂ i ∈ I₂ := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
              simp only [hi, ↓reduceDIte]
              exact congrArg aIn (e₂.injective (Finset.mem_map.mp hi).choose_spec.2) }
      have hfib : ∀ (sgn : Cslib.BitString n) (aOut : I₂c → Bool),
          ((Finset.univ.filter fun aIn : Cslib.BitString s =>
            (eSplit2.symm (aOut, aIn), sgn) ∈ bad2).card : ℝ) ≤
          (2 : ℝ) ^ ((s : ℝ) - (s : ℝ) / 64) := by
        intro sgn aOut
        let I₁' : Finset (Fin s) := Finset.univ.filter fun t =>
          aOut ⟨e₁ t, Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj
            (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩))⟩ = false
        by_cases hI₁'_small : (I₁'.card : ℝ) < (s : ℝ) / 4
        · have hemp : (Finset.univ.filter fun aIn : Cslib.BitString s =>
              (eSplit2.symm (aOut, aIn), sgn) ∈ bad2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro aIn _ hmem
            have hge := (Finset.mem_filter.mp hmem).2.1
            have hcard_eq : (I₁.filter fun i => eSplit2.symm (aOut, aIn) i = false).card =
                I₁'.card := by
              refine Finset.card_bij
                (fun i hi => (Finset.mem_map.mp (Finset.mem_filter.mp hi).1).choose) ?_ ?_ ?_
              · intro i hi
                have hiI₁ := (Finset.mem_filter.mp hi).1
                set t := (Finset.mem_map.mp hiI₁).choose
                have ht : e₁ t = i := (Finset.mem_map.mp hiI₁).choose_spec.2
                have hiI₂ : i ∉ I₂ := Finset.disjoint_left.mp hdisj hiI₁
                have hval : eSplit2.symm (aOut, aIn) i = aOut ⟨i, Finset.mem_compl.mpr hiI₂⟩ :=
                  congrFun (congrArg Prod.fst (eSplit2.apply_symm_apply (aOut, aIn)))
                    ⟨i, Finset.mem_compl.mpr hiI₂⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hsub : (⟨e₁ t, Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj
                    (Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩))⟩ : I₂c) =
                    ⟨i, Finset.mem_compl.mpr hiI₂⟩ := Subtype.ext ht
                rw [hsub, ← hval]
                exact (Finset.mem_filter.mp hi).2
              · intro i₁ hi₁ i₂ hi₂ h
                have h1 := (Finset.mem_map.mp (Finset.mem_filter.mp hi₁).1).choose_spec.2
                have h2 := (Finset.mem_map.mp (Finset.mem_filter.mp hi₂).1).choose_spec.2
                rw [← h1, ← h2, h]
              · intro t ht
                have hiI₁ : e₁ t ∈ I₁ := Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
                have hiI₂ : e₁ t ∉ I₂ := Finset.disjoint_left.mp hdisj hiI₁
                have hval : eSplit2.symm (aOut, aIn) (e₁ t) =
                    aOut ⟨e₁ t, Finset.mem_compl.mpr hiI₂⟩ :=
                  congrFun (congrArg Prod.fst (eSplit2.apply_symm_apply (aOut, aIn)))
                    ⟨e₁ t, Finset.mem_compl.mpr hiI₂⟩
                refine ⟨e₁ t, Finset.mem_filter.mpr ⟨hiI₁, by
                  rw [hval]; exact (Finset.mem_filter.mp ht).2⟩, ?_⟩
                exact e₁.injective (Finset.mem_map.mp hiI₁).choose_spec.2
            rw [hcard_eq] at hge
            linarith
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hI₁'_ge : (s : ℝ) / 4 ≤ (I₁'.card : ℝ) := not_lt.mp hI₁'_small
          let eI₁' : Fin I₁'.card ↪ Fin s :=
            ⟨fun i => ((Finset.equivFin I₁').symm i).1,
             fun a b h => (Finset.equivFin I₁').symm.injective (Subtype.ext h)⟩
          let colSign : Fin s → ZMod q := fun t => if sgn (e₂ t) then -1 else 1
          let Amat : Matrix (Fin I₁'.card) (Fin s) (ZMod q) :=
            Matrix.of fun i t => Bq (e₁ (eI₁' i)) (e₂ t) * colSign t
          have hAmat_rank : matrixRank Amat = I₁'.card := by
            let Udiag : GL (Fin s) (ZMod q) :=
              { val := Matrix.diagonal colSign
                inv := Matrix.diagonal colSign
                val_inv := by
                  rw [Matrix.diagonal_mul_diagonal]
                  ext i j; by_cases hij : i = j
                  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, colSign]
                    cases sgn (e₂ i) <;> simp
                  · simp [hij]
                inv_val := by
                  rw [Matrix.diagonal_mul_diagonal]
                  ext i j; by_cases hij : i = j
                  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, colSign]
                    cases sgn (e₂ i) <;> simp
                  · simp [hij] }
            have hAeq : Amat = (Bq.submatrix e₁ e₂).submatrix eI₁' id * (Udiag : Matrix _ _ _) := by
              ext i t
              simp [Amat, Udiag, Matrix.mul_diagonal]
            rw [hAeq, matrixRank_mul_unit_right]
            exact matrixRank_submatrix_rows_of_fullRank hp hfull eI₁'
          let vVec : Fin I₁'.card → ZMod q := fun i =>
            ∑ j : I₂c, Bq (e₁ (eI₁' i)) j.1 *
              (if aOut j then (if sgn j.1 then -1 else 1) else 0)
          have hsub_wt : (Finset.univ.filter fun aIn : Cslib.BitString s =>
              (eSplit2.symm (aOut, aIn), sgn) ∈ bad2) ⊆
            Finset.univ.filter fun aIn : Cslib.BitString s =>
              ((Finset.univ.filter fun i : Fin I₁'.card =>
                (vVec + Amat *ᵥ bitVec (ZMod q) aIn) i ≠ 0).card : ℝ) ≤
                (1 / 8 : ℝ) * (matrixRank Amat : ℝ) := by
            intro aIn haIn
            have hngood : ¬ good (eSplit2.symm (aOut, aIn), sgn) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp haIn).2).2.2
            have hlt : ((Finset.univ.filter fun i : Fin n =>
                eSplit2.symm (aOut, aIn) i = false ∧
                (B *ᵥ signedMask (ZMod m) (eSplit2.symm (aOut, aIn)) sgn) i ≠ 0).card : ℝ) <
                (r : ℝ) / 128 := not_le.mp hngood
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hinj_le : (Finset.univ.filter fun i : Fin I₁'.card =>
                (vVec + Amat *ᵥ bitVec (ZMod q) aIn) i ≠ 0).card ≤
              (Finset.univ.filter fun i : Fin n =>
                eSplit2.symm (aOut, aIn) i = false ∧
                (B *ᵥ signedMask (ZMod m) (eSplit2.symm (aOut, aIn)) sgn) i ≠ 0).card := by
              refine Finset.card_le_card_of_injOn (fun i => e₁ (eI₁' i)) ?_
                (fun _ _ _ _ h => eI₁'.injective (e₁.injective h))
              intro i hi
              have hne_q := (Finset.mem_filter.mp hi).2
              have hiI₁ : e₁ (eI₁' i) ∈ I₁ := Finset.mem_map.mpr ⟨eI₁' i, Finset.mem_univ _, rfl⟩
              have hiI₂ : e₁ (eI₁' i) ∉ I₂ := Finset.disjoint_left.mp hdisj hiI₁
              have ha_false : eSplit2.symm (aOut, aIn) (e₁ (eI₁' i)) = false := by
                have hval : eSplit2.symm (aOut, aIn) (e₁ (eI₁' i)) =
                    aOut ⟨e₁ (eI₁' i), Finset.mem_compl.mpr hiI₂⟩ :=
                  congrFun (congrArg Prod.fst (eSplit2.apply_symm_apply (aOut, aIn)))
                    ⟨e₁ (eI₁' i), Finset.mem_compl.mpr hiI₂⟩
                rw [hval]
                exact (Finset.mem_filter.mp ((Finset.equivFin I₁').symm i).2).2
              have hφ_eq :
                  φ ((B *ᵥ signedMask (ZMod m) (eSplit2.symm (aOut, aIn)) sgn) (e₁ (eI₁' i))) =
                    (vVec + Amat *ᵥ bitVec (ZMod q) aIn) i := by
                simp only [Pi.add_apply, vVec, Amat, Matrix.mulVec, dotProduct, Matrix.of_apply,
                  map_sum, map_mul, hBq_eq, Matrix.map_apply]
                rw [← Finset.sum_add_sum_compl I₂, add_comm]
                congr 1
                · change ∑ x ∈ I₂c, _ = _
                  rw [← Finset.sum_coe_sort I₂c]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hj : eSplit2.symm (aOut, aIn) j.1 = aOut j :=
                    congrFun (congrArg Prod.fst (eSplit2.apply_symm_apply (aOut, aIn))) j
                  cases ha : aOut j <;> cases hs : sgn j.1 <;>
                    simp [signedMask_apply, hj, ha, hs]
                · rw [Finset.sum_map]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  have ht : eSplit2.symm (aOut, aIn) (e₂ t) = aIn t :=
                    congrFun (congrArg Prod.snd (eSplit2.apply_symm_apply (aOut, aIn))) t
                  cases ha : aIn t <;> cases hs : sgn (e₂ t) <;>
                    simp [signedMask_apply, ht, ha, hs, colSign, bitVec_apply,
                      Cslib.BitString.bitVal]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_false, fun h0 => ?_⟩
              rw [h0, map_zero] at hφ_eq
              exact hne_q hφ_eq.symm
            have hcast_le : ((Finset.univ.filter fun i : Fin I₁'.card =>
                (vVec + Amat *ᵥ bitVec (ZMod q) aIn) i ≠ 0).card : ℝ) ≤ (r : ℝ) / 128 :=
              le_trans (by exact_mod_cast hinj_le) hlt.le
            have hr_le : (r : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hr4s
            rw [hAmat_rank]
            linarith
          have hwt_bd := card_hammingWeight_add_mulVec_le hp Amat vVec
            (t := 1 / 8) (by norm_num) (by norm_num)
          have h1 : ((Finset.univ.filter fun aIn : Cslib.BitString s =>
              (eSplit2.symm (aOut, aIn), sgn) ∈ bad2).card : ℝ) ≤
              (2 : ℝ) ^ ((s : ℝ) + ((1 / 8 : ℝ) + binEntropyBits (1 / 8 : ℝ) - 1) *
                (matrixRank Amat : ℝ)) :=
            (by exact_mod_cast Finset.card_le_card hsub_wt : _ ≤ _).trans hwt_bd
          refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          rw [hAmat_rank]
          have hbe := binEntropyBits_eighth_le
          nlinarith
      have hsum_card : bad2.card =
          ∑ p0 : Cslib.BitString n × (I₂c → Bool),
            (Finset.univ.filter fun aIn : Cslib.BitString s =>
              (eSplit2.symm (p0.2, aIn), p0.1) ∈ bad2).card := by
        have hsig : bad2.card =
            (Finset.univ.sigma fun p0 : Cslib.BitString n × (I₂c → Bool) =>
              Finset.univ.filter fun aIn : Cslib.BitString s =>
                (eSplit2.symm (p0.2, aIn), p0.1) ∈ bad2).card := by
          refine Finset.card_bij
            (fun pair _ => ⟨(pair.2, (eSplit2 pair.1).1), (eSplit2 pair.1).2⟩) ?_ ?_ ?_
          · intro ⟨a, sgn⟩ hmem
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
            simpa [eSplit2.left_inv] using hmem
          · intro ⟨a₁, sgn₁⟩ _ ⟨a₂, sgn₂⟩ _ h
            have h1 := congrArg Sigma.fst h
            have h2 := congrArg Sigma.snd h
            have hsgn : sgn₁ = sgn₂ := congrArg Prod.fst h1
            have ha : a₁ = a₂ :=
              eSplit2.injective (Prod.ext (congrArg Prod.snd h1) (by simpa using h2))
            exact Prod.ext ha hsgn
          · rintro ⟨⟨sgn, aOut⟩, aIn⟩ hmem
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
            refine ⟨(eSplit2.symm (aOut, aIn), sgn), hmem, ?_⟩
            simp [eSplit2.apply_symm_apply]
        rw [hsig, Finset.card_sigma]
      have hcast_sum : (bad2.card : ℝ) ≤
          (Fintype.card (Cslib.BitString n × (I₂c → Bool)) : ℝ) *
            (2 : ℝ) ^ ((s : ℝ) - (s : ℝ) / 64) := by
        rw [hsum_card, Nat.cast_sum]
        calc
          ∑ p0 : Cslib.BitString n × (I₂c → Bool),
              ((Finset.univ.filter fun aIn : Cslib.BitString s =>
                (eSplit2.symm (p0.2, aIn), p0.1) ∈ bad2).card : ℝ)
              ≤ ∑ _p0 : Cslib.BitString n × (I₂c → Bool), (2 : ℝ) ^ ((s : ℝ) - (s : ℝ) / 64) :=
            Finset.sum_le_sum fun p0 _ => hfib p0.1 p0.2
          _ = (Fintype.card (Cslib.BitString n × (I₂c → Bool)) : ℝ) *
                (2 : ℝ) ^ ((s : ℝ) - (s : ℝ) / 64) := by simp
      refine hcast_sum.trans_eq ?_
      have hsn : s ≤ n := by rw [← hI₂_card]; simpa using Finset.card_le_univ I₂
      have hI₂c : I₂c.card = n - s := by
        rw [Finset.card_compl, Fintype.card_fin, hI₂_card]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
        Fintype.card_fin, hI₂c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) (n - s), ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hsn]
      ring
    have hcard_pos : (0 : ℝ) < (Fintype.card (Cslib.BitString n × Cslib.BitString n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Cslib.BitString n × Cslib.BitString n)
    have hsum_bad : (badFinset.card : ℝ) ≤ (bad1.card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le bad1 bad2)
    have hr_le_4s : (r : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hr4s
    have h1 : (2 : ℝ) ^ (-(s : ℝ) / 8) ≤ (2 : ℝ) ^ (-(r : ℝ) / 256) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(s : ℝ) / 64) ≤ (2 : ℝ) ^ (-(r : ℝ) / 256) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simp only [pBad]
    rw [div_le_iff₀ hcard_pos]
    nlinarith
  exact ⟨pBad, hpBad_nonneg, hpBad_le, hweyl⟩

/-! ### 4. Theorem 4.1 (`thm:rigid`): High rank implies equidistribution -/

/-- Helper turning `pBad + (1 - pBad) * exp(-r / (128 m²))` into `< ε²` across all `ε ∈ (0, 1)`. -/
private lemma rigid_bound_lt_sq {m r : ℕ} (hm : 2 ≤ m) {ε pBad : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 - 1 / (2 * (m : ℝ) ^ 2))
    (hpBad_nonneg : 0 ≤ pBad) (hpBad_le : pBad ≤ 2 * (2 : ℝ) ^ (-(r : ℝ) / 256))
    (hr : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤ (r : ℝ)) :
    pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) < ε ^ 2 := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1mε_le_logb : 1 - ε ≤ Real.logb 2 (1 / ε) := by
    have h1 : 1 - ε ≤ Real.log (1 / ε) := by
      have := Real.log_le_sub_one_of_pos hε0
      rw [one_div, Real.log_inv]
      linarith
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr
        (by linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 2) by positivity]))
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hm2_logb_ge : (1 / 2 : ℝ) ≤ (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) := by
    have h1 : 1 / (2 * (m : ℝ) ^ 2) ≤ 1 - ε := by linarith
    have h2 := mul_le_mul_of_nonneg_left (h1.trans h1mε_le_logb) hm2_pos.le
    have hcancel : (m : ℝ) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) = 1 / 2 := by field_simp [hm2_pos.ne']
    linarith
  have hr_ge2000 : (2000 : ℝ) ≤ (r : ℝ) := by nlinarith
  by_cases hε34 : ε ≤ 3 / 4
  · have hlogb_ge : (1 / 4 : ℝ) ≤ Real.logb 2 (1 / ε) := by linarith
    have h2r_lt : 2 * (2 : ℝ) ^ (-(r : ℝ) / 256) < ε ^ 2 / 2 := by
      have hexp : 2 * Real.logb 2 (1 / ε) + 3 ≤ (r : ℝ) / 256 := by
        have hm2_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hpow : (2 : ℝ) ^ (-(r : ℝ) / 256) ≤ (2 : ℝ) ^ (-(2 * Real.logb 2 (1 / ε) + 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hval : (2 : ℝ) ^ (-(2 * Real.logb 2 (1 / ε) + 3)) = ε ^ 2 / 8 := by
        rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_neg (by norm_num), mul_comm (2 : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        norm_num
        field_simp [hε0.ne']
      have : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε0
      linarith
    have hexp_lt : Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) < ε ^ 2 / 2 := by
      have hlog_le_logb : Real.log (1 / ε) ≤ Real.logb 2 (1 / ε) := by
        have hnonneg : 0 ≤ Real.log (1 / ε) :=
          Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        nlinarith
      have hdiv_ge : 31 * Real.logb 2 (1 / ε) ≤ (r : ℝ) / (128 * (m : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hlog_ge : 2 * Real.log (1 / ε) + 1 < (r : ℝ) / (128 * (m : ℝ) ^ 2) := by nlinarith
      have h1 : Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) <
          Real.exp (-(2 * Real.log (1 / ε) + 1)) :=
        Real.exp_lt_exp.mpr (by rw [neg_div]; linarith)
      have hval : Real.exp (-(2 * Real.log (1 / ε) + 1)) = ε ^ 2 * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, show -(2 * Real.log (1 / ε)) = Real.log (ε ^ 2) by
          rw [Real.log_pow, one_div, Real.log_inv]; ring, Real.exp_log (sq_pos_of_pos hε0)]
      have he1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      rw [hval] at h1
      nlinarith [sq_pos_of_pos hε0]
    have h1m : 1 - pBad ≤ 1 := by linarith
    have hexp_pos : 0 < Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := Real.exp_pos _
    nlinarith
  · have hεgt : 3 / 4 < ε := not_le.mp hε34
    have hpBad_small : pBad ≤ 1 / 4 := by
      refine hpBad_le.trans ?_
      have hpow : (2 : ℝ) ^ (-(r : ℝ) / 256) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2m3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
      linarith
    set u := (r : ℝ) / (128 * (m : ℝ) ^ 2)
    rw [neg_div]
    change pBad + (1 - pBad) * Real.exp (-u) < ε ^ 2
    have hu_pos : 0 ≤ u := by positivity
    by_cases hu2 : 2 ≤ u
    · have hexp_le : Real.exp (-u) ≤ 1 / 4 := by
        have h1 : Real.exp (-u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-2) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
          have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
          rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
          linarith
        exact h1.trans h2
      have h1m : 1 - pBad ≤ 1 := by linarith
      have : pBad + (1 - pBad) * Real.exp (-u) ≤ 1 / 4 + 1 * (1 / 4) := by
        nlinarith [Real.exp_pos (-u)]
      nlinarith
    · have hu_lt2 : u < 2 := not_le.mp hu2
      have hexp_le : Real.exp (-u) ≤ 1 - u / 3 := by
        have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) h1
        have h3 : (1 + u)⁻¹ ≤ 1 - u / 3 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        exact h2.trans h3
      have h1m_ge : 3 / 4 ≤ 1 - pBad := by linarith
      have hprod : pBad + (1 - pBad) * Real.exp (-u) ≤ 1 - u / 4 := by
        have : pBad + (1 - pBad) * (1 - u / 3) = 1 - (1 - pBad) * (u / 3) := by ring
        nlinarith
      have hu_ge : 31 * (1 - ε) ≤ u := by
        have h1 : 4000 * (m : ℝ) ^ 2 * (1 - ε) ≤ (r : ℝ) := by
          nlinarith [h1mε_le_logb, hm2_pos]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hε_lt1 : ε < 1 := by linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 2) by positivity]
      have h1mε_pos : 0 < 1 - ε := by linarith
      nlinarith

/-- **Rigid-case equidistribution theorem** (used directly in Section 5 for all prime powers
`q ‖ m`): if `diagRigidity (quadOffDiagMatrix (modPrimePow f p)) ≥ 4000 * m² * log₂(1 / ε)`
for `0 < ε < 1`, then `‖𝔼_x e_m(f(x))‖ < ε`. -/
theorem norm_expect_stdAddChar_lt_of_diagRigidity_ge {n m : ℕ} (hm : 2 ≤ m)
    {f : Cslib.BitString n → ZMod m}
    (hf : f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2)
    (p : m.primeFactors) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrig : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤
      (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) : ℝ)) :
    have : NeZero m := ⟨by omega⟩
    ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ < ε := by
  have : NeZero m := ⟨by omega⟩
  by_cases hε_hi : 1 - 1 / (2 * (m : ℝ) ^ 2) < ε
  · have hlogb_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr hε1)
    have hrig_pos : 0 < diagRigidity (quadOffDiagMatrix (modPrimePow f p)) := by
      have : (0 : ℝ) < (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) : ℝ) := by
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        nlinarith
      exact_mod_cast this
    have hnc : ∃ x : Cslib.BitString n, f x ≠ f (fun _ => false) := by
      by_contra hconst
      push Not at hconst
      have hB0 : quadOffDiagMatrix (modPrimePow f p) = 0 := by
        ext i j
        simp only [quadOffDiagMatrix_apply, modPrimePow_apply, Matrix.zero_apply]
        split_ifs
        · rfl
        · simp [hconst]
      have hrig0 : diagRigidity (quadOffDiagMatrix (modPrimePow f p)) = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        have hle := isDiagonalRigid_diagRigidity (quadOffDiagMatrix (modPrimePow f p)) 0
        have hdz : Matrix.diagonal (0 : Fin n → ZMod (primePowMod m p.1)) = 0 := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hB0, hdz, add_zero] at hle
        have hsub :
            Subsingleton (colSpace (0 : Matrix (Fin n) (Fin n) (ZMod (primePowMod m p.1)))) := by
          refine ⟨fun ⟨_, x₁, hx₁⟩ ⟨_, x₂, hx₂⟩ => Subtype.ext ?_⟩
          dsimp only
          rw [← hx₁, ← hx₂]; simp
        rw [matrixRank_eq_groupRank_colSpace, groupRank_of_subsingleton] at hle
        rw [hB0]
        exact hle
      omega
    exact (norm_expect_stdAddChar_le_of_nonconstant hf hnc).trans_lt hε_hi
  · have hε_le : ε ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := not_lt.mp hε_hi
    obtain ⟨pBad, hp0, hp_le, hsq⟩ := norm_expect_stdAddChar_sq_le_of_diagRigidity hm hf p
    have hlt := hsq.trans_lt (rigid_bound_lt_sq hm hε0 hε_le hp0 hp_le hrig)
    have hnorm_nonneg : 0 ≤ ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ := norm_nonneg _
    nlinarith

/-- **Theorem 4.1 (`thm:rigid`, High rank implies equidistribution)**:
There exists a universal constant `C > 0` (`C = 100000`) such that for every `m > 1`, every
quadratic polynomial `f ∈ lowDegree (ZMod m) (Fin n) 2`, every maximal prime power `q ‖ m`
(`p ∈ m.primeFactors`), and every `0 < ε < 1`, if
`boolRank (modPrimePow f p) ≥ C * m² * log₂(1 / ε)`, then `‖𝔼_x e_m(f(x))‖ < ε`. -/
theorem norm_expect_stdAddChar_lt_of_boolRank_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (f : Cslib.BitString n → ZMod m),
      f ∈ Cslib.BitString.lowDegree (ZMod m) (Fin n) 2 →
      ∀ (p : m.primeFactors) (ε : ℝ), 0 < ε → ε < 1 →
      C * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤ (boolRank (modPrimePow f p) : ℝ) →
      have : NeZero m := ⟨by omega⟩
      ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ < ε := by
  refine ⟨100000, by norm_num, fun m hm n f hf p ε hε0 hε1 hbr => ?_⟩
  have : NeZero m := ⟨by omega⟩
  by_cases hε_hi : 1 - 1 / (2 * (m : ℝ) ^ 2) < ε
  · have hlogb_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos (by norm_num) ((one_lt_div hε0).mpr hε1)
    have hbr_pos : 0 < boolRank (modPrimePow f p) := by
      have : (0 : ℝ) < (boolRank (modPrimePow f p) : ℝ) := by
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        nlinarith
      exact_mod_cast this
    have hnc : ∃ x : Cslib.BitString n, f x ≠ f (fun _ => false) := by
      by_contra hconst
      push Not at hconst
      have hbr0 : boolRank (modPrimePow f p) = 0 := by
        refine Nat.eq_zero_of_le_zero (boolRank_le_of_factors ⟨Fin.elim0,
          fun _ => modPrimePow f p (fun _ => false), fun x => ?_⟩)
        simp [modPrimePow_apply, hconst x]
      omega
    exact (norm_expect_stdAddChar_le_of_nonconstant hf hnc).trans_lt hε_hi
  · have hε_le : ε ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := not_lt.mp hε_hi
    have hm2_logb_ge : (1 / 2 : ℝ) ≤ (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1mε_le_logb : 1 - ε ≤ Real.logb 2 (1 / ε) := by
        have h1 : 1 - ε ≤ Real.log (1 / ε) := by
          have := Real.log_le_sub_one_of_pos hε0
          rw [one_div, Real.log_inv]; linarith
        have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
          Real.log_nonneg ((one_le_div hε0).mpr
            (by linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 2) by positivity]))
        rw [Real.logb, le_div_iff₀ hlog2_pos]; nlinarith
      have h1 : 1 / (2 * (m : ℝ) ^ 2) ≤ 1 - ε := by linarith
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (h1.trans h1mε_le_logb) hm2_pos.le
      have hcancel : (m : ℝ) ^ 2 * (1 / (2 * (m : ℝ) ^ 2)) = 1 / 2 := by field_simp [hm2_pos.ne']
      linarith
    by_cases hrig : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤
        (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) : ℝ)
    · exact norm_expect_stdAddChar_lt_of_diagRigidity_ge hm hf p hε0 hε1 hrig
    · have hrig_lt : (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) : ℝ) <
          4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) := not_le.mp hrig
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      by_cases hp2 : p.1 = 2
      · let r : ℕ := Nat.ceil (4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε))
        have hr_ge : 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) ≤ (r : ℝ) := Nat.le_ceil _
        have hr_lt : (r : ℝ) < 4000 * (m : ℝ) ^ 2 * Real.logb 2 (1 / ε) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hlow : diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨2, hp2 ▸ p.2⟩)) < r := by
          have : (diagRigidity (quadOffDiagMatrix (modPrimePow f ⟨2, hp2 ▸ p.2⟩)) : ℝ) <
              (r : ℝ) := by
            have heq : (⟨2, hp2 ▸ p.2⟩ : m.primeFactors) = p := Subtype.ext hp2.symm
            rw [heq]; linarith
          exact_mod_cast this
        have hbr2 : 22 * r + 1 ≤ boolRank (modPrimePow f ⟨2, hp2 ▸ p.2⟩) := by
          have heq : (⟨2, hp2 ▸ p.2⟩ : m.primeFactors) = p := Subtype.ext hp2.symm
          rw [heq]
          have : ((22 * r + 1 : ℕ) : ℝ) ≤ (boolRank (modPrimePow f p) : ℝ) := by
            push_cast
            nlinarith
          exact_mod_cast this
        obtain ⟨pBad, hp0, hp_le, hsq⟩ :=
          norm_expect_stdAddChar_sq_le_of_even_boolRank hm hf (hp2 ▸ p.2) hlow hbr2
        have hp_le' : pBad ≤ 2 * (2 : ℝ) ^ (-(r : ℝ) / 256) := by
          refine hp_le.trans ?_
          have h1 : (2 : ℝ) ^ (-(2 * (r : ℝ))) ≤ (2 : ℝ) ^ (-(r : ℝ) / 256) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℝ) / 256) by positivity]
        have hsq' : ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ ^ 2 ≤
            pBad + (1 - pBad) * Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := by
          refine hsq.trans ?_
          have h1m : 0 ≤ 1 - pBad := by
            have : (2 : ℝ) ^ (-(2 * (r : ℝ))) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity])
            linarith
          have hexp_le : Real.exp (-(r : ℝ) / (m : ℝ) ^ 2) ≤
              Real.exp (-(r : ℝ) / (128 * (m : ℝ) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            rw [neg_div, neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_left hr0 (by positivity) (by nlinarith))
          nlinarith
        have hlt := hsq'.trans_lt (rigid_bound_lt_sq hm hε0 hε_le hp0 hp_le' hr_ge)
        have hnorm_nonneg : 0 ≤ ‖𝔼 x : Cslib.BitString n, ZMod.stdAddChar (f x)‖ := norm_nonneg _
        nlinarith
      · exfalso
        have hfq_deg := mem_lowDegree_map_castHom (Nat.ordProj_dvd m p.1) hf
        have hle := boolRank_le_diagRigidity_add_one hp hp2 hfq_deg
        have hle_r : (boolRank (modPrimePow f p) : ℝ) ≤
            (diagRigidity (quadOffDiagMatrix (modPrimePow f p)) : ℝ) + 1 := by exact_mod_cast hle
        nlinarith

end Papers.arxiv_1509_08896
