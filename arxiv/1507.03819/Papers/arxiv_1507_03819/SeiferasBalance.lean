module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.SeiferasPurity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Seiferas (2009) Global Balance Lemma

This module proves the Seiferas (2009) global balance lemma (`seif_global_balance`), bounding how
far the split around the midpoint `M = (2 * bP + 1) * 2 ^ (h - d)` of an active parent bag
`(d - 1, bP)` can deviate from half its bag size under `SeifStrangerInv h t x`.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

private theorem nat_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem nat_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (nat_sum_union_le _ _ _).trans (Nat.add_le_add_left ih _)

/-! ## Binary LCA decomposition for `RightTree` and `LeftTree` -/

/-- Binary LCA helper: if `b' / 2^(d' - dR) = bP / 2^(d - 1 - dR)` and `b'` lies strictly to the
right of `M = (2 * bP + 1) * 2^(h - d)`, then `(d', b')` lies in `Sub(d, 2*bP + 1)` or in a right
side-subtree `Sub(d - (k + 1), (bP / 2^(k + 1)) * 2 + 1)` for some `k < d - 1 - dR`. -/
private theorem lca_right_decomp {h d dR d' bP b' : ℕ}
    (hdR : dR < d) (hd : d < h) (hd'_ge : dR ≤ d') (hd'_lt : d' < h)
    (hright : (2 * bP + 1) * 2 ^ (h - d) ≤ b' * 2 ^ (h - d'))
    (hsame : b' / 2 ^ (d' - dR) = bP / 2 ^ (d - 1 - dR)) :
    (d ≤ d' ∧ b' / 2 ^ (d' - d) = 2 * bP + 1) ∨
    ∃ k < d - 1 - dR,
      d - (k + 1) ≤ d' ∧
      b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2 + 1 ∧
      (2 * bP + 1) * 2 ^ (h - d) ≤ ((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ (h - (d - (k + 1))) := by
  let S := (Finset.range (min d' (d - 1) - dR + 1)).filter
    (fun s => b' / 2 ^ (d' - (dR + s)) = bP / 2 ^ (d - 1 - (dR + s)))
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.add_zero]
    exact ⟨by omega, hsame⟩
  let sMax := S.max' ⟨0, h0_mem⟩
  have hsMax_mem : sMax ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hsMax_lt : sMax ≤ min d' (d - 1) - dR := by
    have := (Finset.mem_filter.mp hsMax_mem).1; rw [Finset.mem_range] at this; omega
  have hsMax_eq : b' / 2 ^ (d' - (dR + sMax)) = bP / 2 ^ (d - 1 - (dR + sMax)) :=
    (Finset.mem_filter.mp hsMax_mem).2
  set a := dR + sMax
  have ha_le : a ≤ min d' (d - 1) := by omega
  by_cases ha_top : a = min d' (d - 1)
  · by_cases hdd' : d ≤ d'
    · left
      refine ⟨hdd', ?_⟩
      have ha_eq : a = d - 1 := by omega
      have hpa : b' / 2 ^ (d' - (d - 1)) = bP := by
        simpa [a, ha_eq] using hsMax_eq
      have hdiv2 : (b' / 2 ^ (d' - d)) / 2 = bP := by
        have : d' - (d - 1) = (d' - d) + 1 := by omega
        rw [← hpa, this, pow_succ, ← Nat.div_div_eq_div_mul]
      have hge : 2 * bP + 1 ≤ b' / 2 ^ (d' - d) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have hpow : 2 ^ (h - d) = 2 ^ (d' - d) * 2 ^ (h - d') := by rw [← pow_add]; congr 1; omega
        rw [hpow, ← mul_assoc] at hright
        exact Nat.le_of_mul_le_mul_right hright (by positivity)
      omega
    · exfalso
      have ha_eq : a = d' := by omega
      have hbp : b' = bP / 2 ^ (d - 1 - d') := by simpa [a, ha_eq] using hsMax_eq
      have hpow : 2 ^ (h - d') = 2 * 2 ^ (d - 1 - d') * 2 ^ (h - d) := by
        have : h - d' = (1 + (d - 1 - d')) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      rw [hpow, ← mul_assoc] at hright
      have hle : 2 * bP + 1 ≤ b' * (2 * 2 ^ (d - 1 - d')) :=
        Nat.le_of_mul_le_mul_right hright (by positivity)
      have hdm : b' * 2 ^ (d - 1 - d') ≤ bP := by rw [hbp]; exact Nat.div_mul_le_self bP _
      nlinarith
  · right
    have ha_lt_d' : a + 1 ≤ d' := by omega
    have ha_lt_d1 : a + 1 ≤ d - 1 := by omega
    have hnot_mem : sMax + 1 ∉ S := fun hm => by
      have := Finset.le_max' S (sMax + 1) hm; omega
    have hne : b' / 2 ^ (d' - (a + 1)) ≠ bP / 2 ^ (d - 1 - (a + 1)) := by
      intro heq; apply hnot_mem
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [a, Nat.add_assoc] using heq⟩
    have hdiv_b' : (b' / 2 ^ (d' - (a + 1))) / 2 = b' / 2 ^ (d' - a) := by
      have : d' - a = (d' - (a + 1)) + 1 := by omega
      rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
    have hdiv_bP : (bP / 2 ^ (d - 1 - (a + 1))) / 2 = bP / 2 ^ (d - 1 - a) := by
      have : d - 1 - a = (d - 1 - (a + 1)) + 1 := by omega
      rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
    have hq_eq : (b' / 2 ^ (d' - (a + 1))) / 2 = (bP / 2 ^ (d - 1 - (a + 1))) / 2 := by
      rw [hdiv_b', hdiv_bP]; exact hsMax_eq
    -- Compare `b' / 2^(d' - (a+1))` and `bP / 2^(d - 1 - (a+1))`: by `hright`, `b'` is `2q + 1`.
    have hgt : bP / 2 ^ (d - 1 - (a + 1)) < b' / 2 ^ (d' - (a + 1)) := by
      by_contra hle; push Not at hle
      have hlt : b' / 2 ^ (d' - (a + 1)) + 1 ≤ bP / 2 ^ (d - 1 - (a + 1)) := by omega
      have h1 : b' < (b' / 2 ^ (d' - (a + 1)) + 1) * 2 ^ (d' - (a + 1)) := by
        have := Nat.div_add_mod b' (2 ^ (d' - (a + 1)))
        have := Nat.mod_lt b' (by positivity : 0 < 2 ^ (d' - (a + 1)))
        nlinarith
      have h2 : (b' / 2 ^ (d' - (a + 1)) + 1) * 2 ^ (d - 1 - (a + 1)) ≤ bP :=
        (Nat.le_div_iff_mul_le (by positivity)).mp hlt
      have hpow1 : 2 ^ (h - (a + 1)) = 2 ^ (d' - (a + 1)) * 2 ^ (h - d') := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ^ (h - (a + 1)) = 2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d) := by
        have : h - (a + 1) = (1 + (d - 1 - (a + 1))) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      have hb'_bound : b' * 2 ^ (h - d') < (b' / 2 ^ (d' - (a + 1)) + 1) * 2 ^ (h - (a + 1)) := by
        rw [hpow1, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      have hM_bound : (b' / 2 ^ (d' - (a + 1)) + 1) * 2 ^ (h - (a + 1)) ≤
          2 * bP * 2 ^ (h - d) := by
        rw [hpow2]
        have : (b' / 2 ^ (d' - (a + 1)) + 1) * (2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d)) =
            2 * ((b' / 2 ^ (d' - (a + 1)) + 1) * 2 ^ (d - 1 - (a + 1))) * 2 ^ (h - d) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
      have hM_gt : 2 * bP * 2 ^ (h - d) < (2 * bP + 1) * 2 ^ (h - d) := by
        have : 0 < 2 ^ (h - d) := by positivity
        nlinarith
      omega
    refine ⟨d - 2 - a, by omega, by omega, ?_, ?_⟩
    · have hk1 : d - (d - 2 - a + 1) = a + 1 := by omega
      have hk2 : d - 2 - a + 1 = d - 1 - a := by omega
      rw [hk1, hk2]
      have : b' / 2 ^ (d' - (a + 1)) = (b' / 2 ^ (d' - (a + 1))) / 2 * 2 + 1 := by omega
      rw [this, hdiv_b', hsMax_eq]
    · have hk1 : d - (d - 2 - a + 1) = a + 1 := by omega
      have hk2 : d - 2 - a + 1 = d - 1 - a := by omega
      rw [hk1, hk2]
      have hpow2 : 2 ^ (h - (a + 1)) = 2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d) := by
        have : h - (a + 1) = (1 + (d - 1 - (a + 1))) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      rw [hpow2]
      have hbp_lt : bP < ((bP / 2 ^ (d - 1 - a)) * 2 + 1) * 2 ^ (d - 1 - (a + 1)) := by
        have hq : bP / 2 ^ (d - 1 - (a + 1)) = (bP / 2 ^ (d - 1 - a)) * 2 := by omega
        have hdm := Nat.div_add_mod bP (2 ^ (d - 1 - (a + 1)))
        have hml := Nat.mod_lt bP (by positivity : 0 < 2 ^ (d - 1 - (a + 1)))
        rw [hq] at hdm; nlinarith
      have : ((bP / 2 ^ (d - 1 - a)) * 2 + 1) * (2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d)) =
          (2 * (((bP / 2 ^ (d - 1 - a)) * 2 + 1) * 2 ^ (d - 1 - (a + 1)))) * 2 ^ (h - d) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Symmetric binary LCA helper for `LeftTree`: if `b' / 2^(d' - dR) = bP / 2^(d - 1 - dR)` and
`(b' + 1) * 2^(h - d') ≤ M`, then `(d', b')` lies in `Sub(d, 2*bP)` or in a left side-subtree
`Sub(d - (k + 1), (bP / 2^(k + 1)) * 2)` for some `k < d - 1 - dR`. -/
private theorem lca_left_decomp {h d dR d' bP b' : ℕ}
    (hdR : dR < d) (hd : d < h) (hd'_ge : dR ≤ d') (hd'_lt : d' < h)
    (hleft : (b' + 1) * 2 ^ (h - d') ≤ (2 * bP + 1) * 2 ^ (h - d))
    (hsame : b' / 2 ^ (d' - dR) = bP / 2 ^ (d - 1 - dR)) :
    (d ≤ d' ∧ b' / 2 ^ (d' - d) = 2 * bP) ∨
    ∃ k < d - 1 - dR,
      d - (k + 1) ≤ d' ∧
      b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2 ∧
      ((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ (h - (d - (k + 1))) ≤ (2 * bP + 1) * 2 ^ (h - d) := by
  let S := (Finset.range (min d' (d - 1) - dR + 1)).filter
    (fun s => b' / 2 ^ (d' - (dR + s)) = bP / 2 ^ (d - 1 - (dR + s)))
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.add_zero]
    exact ⟨by omega, hsame⟩
  let sMax := S.max' ⟨0, h0_mem⟩
  have hsMax_mem : sMax ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hsMax_lt : sMax ≤ min d' (d - 1) - dR := by
    have := (Finset.mem_filter.mp hsMax_mem).1; rw [Finset.mem_range] at this; omega
  have hsMax_eq : b' / 2 ^ (d' - (dR + sMax)) = bP / 2 ^ (d - 1 - (dR + sMax)) :=
    (Finset.mem_filter.mp hsMax_mem).2
  set a := dR + sMax
  have ha_le : a ≤ min d' (d - 1) := by omega
  by_cases ha_top : a = min d' (d - 1)
  · by_cases hdd' : d ≤ d'
    · left
      refine ⟨hdd', ?_⟩
      have ha_eq : a = d - 1 := by omega
      have hpa : b' / 2 ^ (d' - (d - 1)) = bP := by simpa [a, ha_eq] using hsMax_eq
      have hdiv2 : (b' / 2 ^ (d' - d)) / 2 = bP := by
        have : d' - (d - 1) = (d' - d) + 1 := by omega
        rw [← hpa, this, pow_succ, ← Nat.div_div_eq_div_mul]
      have hlt_q : b' / 2 ^ (d' - d) < 2 * bP + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hpow : 2 ^ (h - d) = 2 ^ (d' - d) * 2 ^ (h - d') := by rw [← pow_add]; congr 1; omega
        rw [hpow, ← mul_assoc] at hleft
        have := Nat.le_of_mul_le_mul_right hleft (by positivity)
        omega
      omega
    · exfalso
      have ha_eq : a = d' := by omega
      have hbp : b' = bP / 2 ^ (d - 1 - d') := by simpa [a, ha_eq] using hsMax_eq
      have hpow : 2 ^ (h - d') = 2 * 2 ^ (d - 1 - d') * 2 ^ (h - d) := by
        have : h - d' = (1 + (d - 1 - d')) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      rw [hpow, ← mul_assoc] at hleft
      have hle : (b' + 1) * (2 * 2 ^ (d - 1 - d')) ≤ 2 * bP + 1 :=
        Nat.le_of_mul_le_mul_right hleft (by positivity)
      have hlt_bp : bP < (b' + 1) * 2 ^ (d - 1 - d') := by
        rw [hbp]
        have := Nat.div_add_mod bP (2 ^ (d - 1 - d'))
        have := Nat.mod_lt bP (by positivity : 0 < 2 ^ (d - 1 - d'))
        nlinarith
      nlinarith
  · right
    have ha_lt_d' : a + 1 ≤ d' := by omega
    have ha_lt_d1 : a + 1 ≤ d - 1 := by omega
    have hnot_mem : sMax + 1 ∉ S := fun hm => by
      have := Finset.le_max' S (sMax + 1) hm; omega
    have hne : b' / 2 ^ (d' - (a + 1)) ≠ bP / 2 ^ (d - 1 - (a + 1)) := by
      intro heq; apply hnot_mem
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [a, Nat.add_assoc] using heq⟩
    have hdiv_b' : (b' / 2 ^ (d' - (a + 1))) / 2 = b' / 2 ^ (d' - a) := by
      have : d' - a = (d' - (a + 1)) + 1 := by omega
      rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
    have hdiv_bP : (bP / 2 ^ (d - 1 - (a + 1))) / 2 = bP / 2 ^ (d - 1 - a) := by
      have : d - 1 - a = (d - 1 - (a + 1)) + 1 := by omega
      rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
    have hq_eq : (b' / 2 ^ (d' - (a + 1))) / 2 = (bP / 2 ^ (d - 1 - (a + 1))) / 2 := by
      rw [hdiv_b', hdiv_bP]; exact hsMax_eq
    have hlt : b' / 2 ^ (d' - (a + 1)) < bP / 2 ^ (d - 1 - (a + 1)) := by
      by_contra hge; push Not at hge
      have hgt : bP / 2 ^ (d - 1 - (a + 1)) + 1 ≤ b' / 2 ^ (d' - (a + 1)) := by omega
      have h1 : (b' / 2 ^ (d' - (a + 1))) * 2 ^ (d' - (a + 1)) ≤ b' := Nat.div_mul_le_self b' _
      have h2 : bP < (bP / 2 ^ (d - 1 - (a + 1)) + 1) * 2 ^ (d - 1 - (a + 1)) := by
        have := Nat.div_add_mod bP (2 ^ (d - 1 - (a + 1)))
        have := Nat.mod_lt bP (by positivity : 0 < 2 ^ (d - 1 - (a + 1)))
        nlinarith
      have hpow1 : 2 ^ (h - (a + 1)) = 2 ^ (d' - (a + 1)) * 2 ^ (h - d') := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ^ (h - (a + 1)) = 2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d) := by
        have : h - (a + 1) = (1 + (d - 1 - (a + 1))) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      have hM_bound : (2 * bP + 1) * 2 ^ (h - d) ≤
          (bP / 2 ^ (d - 1 - (a + 1)) + 1) * 2 ^ (h - (a + 1)) := by
        rw [hpow2]
        have : (bP / 2 ^ (d - 1 - (a + 1)) + 1) * (2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d)) =
            (2 * ((bP / 2 ^ (d - 1 - (a + 1)) + 1) * 2 ^ (d - 1 - (a + 1)))) * 2 ^ (h - d) := by
          ring
        rw [this]
        exact Nat.mul_le_mul_right _ (by omega)
      have hb'_bound : (bP / 2 ^ (d - 1 - (a + 1)) + 1) * 2 ^ (h - (a + 1)) <
          (b' + 1) * 2 ^ (h - d') := by
        rw [hpow1, ← mul_assoc]
        have hle1 : (bP / 2 ^ (d - 1 - (a + 1)) + 1) * 2 ^ (d' - (a + 1)) ≤ b' :=
          (Nat.mul_le_mul_right _ hgt).trans h1
        have hpos : 0 < 2 ^ (h - d') := by positivity
        nlinarith
      omega
    refine ⟨d - 2 - a, by omega, by omega, ?_, ?_⟩
    · have hk1 : d - (d - 2 - a + 1) = a + 1 := by omega
      have hk2 : d - 2 - a + 1 = d - 1 - a := by omega
      rw [hk1, hk2]
      have : b' / 2 ^ (d' - (a + 1)) = (b' / 2 ^ (d' - (a + 1))) / 2 * 2 := by omega
      rw [this, hdiv_b', hsMax_eq]
    · have hk1 : d - (d - 2 - a + 1) = a + 1 := by omega
      have hk2 : d - 2 - a + 1 = d - 1 - a := by omega
      rw [hk1, hk2]
      have hpow2 : 2 ^ (h - (a + 1)) = 2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d) := by
        have : h - (a + 1) = (1 + (d - 1 - (a + 1))) + (h - d) := by omega
        rw [this, pow_add, pow_add, pow_one]
      rw [hpow2]
      have hbp_ge : ((bP / 2 ^ (d - 1 - a)) * 2 + 1) * 2 ^ (d - 1 - (a + 1)) ≤ bP := by
        have hq : bP / 2 ^ (d - 1 - (a + 1)) = (bP / 2 ^ (d - 1 - a)) * 2 + 1 := by omega
        rw [← hq]; exact Nat.div_mul_le_self bP _
      have : ((bP / 2 ^ (d - 1 - a)) * 2 + 1) * (2 * 2 ^ (d - 1 - (a + 1)) * 2 ^ (h - d)) =
          (2 * (((bP / 2 ^ (d - 1 - a)) * 2 + 1) * 2 ^ (d - 1 - (a + 1)))) * 2 ^ (h - d) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)

/-! ## Global balance helper lemmas -/

private theorem seif_balance_counting {h t d bP : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (inv : SeifScheduleInv h t)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (hbij : Function.Bijective x)
    (hd_gt : seifDRoot h t < d) (hd_lt : d < h) (hbP : bP < 2 ^ (d - 1))
    (hsP_pos : 0 < seifBagSize h t (d - 1)) :
    let M := (2 * bP + 1) * 2 ^ (h - d)
    let rP := seifBagSize h t (d - 1) / 2
    let errRight : ℕ := ∑ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M))
    let errLeft : ℕ := ∑ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
        (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1))
    ((seifWires h t (d - 1) bP).countP (fun w => decide (M ≤ (x w).1)) : ℝ) - (rP : ℝ) ≤
      (errRight : ℝ) + (2 / 31 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d ∧
    ((seifWires h t (d - 1) bP).countP (fun w => decide ((x w).1 < M)) : ℝ) - (rP : ℝ) ≤
      (errLeft : ℝ) + (2 / 31 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
  dsimp only
  set M := (2 * bP + 1) * 2 ^ (h - d)
  set rP := seifBagSize h t (d - 1) / 2
  have hM_le : M ≤ 2 ^ h := by
    have hpow : 2 ^ h = 2 ^ d * 2 ^ (h - d) := by rw [← pow_add]; congr 1; omega
    have h2b : 2 * bP + 1 ≤ 2 ^ d := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    rw [hpow]; exact Nat.mul_le_mul_right _ h2b
  have hsP_supp := (inv.active_support (d - 1)).resolve_left (by omega)
  have hevP := inv.even_size (d - 1)
  have hlenP : (seifWires h t (d - 1) bP).length = 2 * rP := by
    rw [seifWires_length hh t hlt (d - 1) bP, ite_eq_left ⟨by omega, hbP⟩]; omega
  have htot_ltM : #{w : Fin (2 ^ h) | (x w).1 < M} = M := by
    calc #{w : Fin (2 ^ h) | (x w).1 < M}
        = #{v : Fin (2 ^ h) | v.1 < M} := by
          refine Finset.card_bij (fun w _ => x w) ?_ (fun _ _ _ _ h => hbij.1 h) ?_
          · intro w hw; simpa using hw
          · intro v hv; obtain ⟨w, rfl⟩ := hbij.2 v; exact ⟨w, by simpa using hv, rfl⟩
      _ = (Finset.range M).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
          · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact Finset.mem_range.mpr hv
          · intro k hk; have hkM := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, by simp [hkM], rfl⟩
      _ = M := Finset.card_range M
  let leftCnt (d' : ℕ) : ℕ :=
    if d ≤ d' then (2 * bP + 1) * 2 ^ (d' - d) else bP / 2 ^ (d - 1 - d')
  have hleft_iff : ∀ d' < h, ∀ b' < 2 ^ d',
      (b' + 1) * 2 ^ (h - d') ≤ M ↔ b' < leftCnt d' := by
    intro d' hd' b' hb'
    dsimp only [leftCnt]
    by_cases hdd' : d ≤ d'
    · rw [ite_eq_left hdd']
      have hM_eq : M = ((2 * bP + 1) * 2 ^ (d' - d)) * 2 ^ (h - d') := by
        dsimp only [M]; rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hM_eq, Nat.mul_le_mul_right_iff (by positivity)]; omega
    · rw [ite_eq_right hdd']
      have hpow : 2 ^ (h - d') = 2 ^ (d - d') * 2 ^ (h - d) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc]
      dsimp only [M]
      rw [Nat.mul_le_mul_right_iff (by positivity)]
      have h2k : 2 ^ (d - d') = 2 * 2 ^ (d - 1 - d') := by
        have : d - d' = (d - 1 - d') + 1 := by omega
        rw [this, pow_succ]; ring
      rw [h2k, ← mul_assoc]
      have hdiv_le : (b' + 1) * 2 * 2 ^ (d - 1 - d') ≤ 2 * bP + 1 ↔
          b' + 1 ≤ bP / 2 ^ (d - 1 - d') := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have : (b' + 1) * 2 * 2 ^ (d - 1 - d') = 2 * ((b' + 1) * 2 ^ (d - 1 - d')) := by ring
        omega
      omega
  have hright_iff : ∀ d' < h, ∀ b' < 2 ^ d',
      M ≤ b' * 2 ^ (h - d') ↔ (if d ≤ d' then leftCnt d' else leftCnt d' + 1) ≤ b' := by
    intro d' hd' b' hb'
    dsimp only [leftCnt]
    by_cases hdd' : d ≤ d'
    · rw [ite_eq_left hdd', ite_eq_left hdd']
      have hM_eq : M = ((2 * bP + 1) * 2 ^ (d' - d)) * 2 ^ (h - d') := by
        dsimp only [M]; rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hM_eq, Nat.mul_le_mul_right_iff (by positivity)]
    · rw [ite_eq_right hdd', ite_eq_right hdd']
      have hpow : 2 ^ (h - d') = 2 ^ (d - d') * 2 ^ (h - d) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc]
      dsimp only [M]
      rw [Nat.mul_le_mul_right_iff (by positivity)]
      have h2k : 2 ^ (d - d') = 2 * 2 ^ (d - 1 - d') := by
        have : d - d' = (d - 1 - d') + 1 := by omega
        rw [this, pow_succ]; ring
      rw [h2k, ← mul_assoc]
      have : b' * 2 * 2 ^ (d - 1 - d') = 2 * (b' * 2 ^ (d - 1 - d')) := by ring
      rw [this]
      have hiff : 2 * bP + 1 ≤ 2 * (b' * 2 ^ (d - 1 - d')) ↔ bP < b' * 2 ^ (d - 1 - d') := by omega
      rw [hiff, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by positivity)]
  let leftWires : ℕ := ∑ d' ∈ Finset.range h, leftCnt d' * seifBagSize h t d'
  let ancWires : ℕ := ∑ d' ∈ Finset.range (d - 1), seifBagSize h t d'
  have hM_bounds : (leftWires : ℝ) + (rP : ℝ) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (leftWires : ℝ) + (rP : ℝ) + (ancWires : ℝ) := by
    have hM_sum : (M : ℝ) =
        ∑ d' ∈ Finset.range h,
          ((M : ℝ) / (2 ^ h : ℝ)) * ((2 ^ d' : ℝ) * (seifBagSize h t d' : ℝ)) := by
      rw [← Finset.mul_sum]
      have htotR :
          (∑ d' ∈ Finset.range h, (2 ^ d' : ℝ) * (seifBagSize h t d' : ℝ)) = (2 ^ h : ℝ) := by
        exact_mod_cast inv.total_items
      rw [htotR]
      have h2pos : (2 ^ h : ℝ) ≠ 0 := by positivity
      field_simp
    have hleft_sum : (leftWires : ℝ) + (rP : ℝ) =
        ∑ d' ∈ Finset.range h,
          ((leftCnt d' : ℝ) + (if d' = d - 1 then (1 / 2 : ℝ) else 0)) *
            (seifBagSize h t d' : ℝ) := by
      have hrP_eq : (rP : ℝ) = (1 / 2 : ℝ) * (seifBagSize h t (d - 1) : ℝ) := by
        have : 2 * rP = seifBagSize h t (d - 1) := by omega
        have : (2 * rP : ℝ) = (seifBagSize h t (d - 1) : ℝ) := by exact_mod_cast this
        linarith
      have hterm_rP : ∑ d' ∈ Finset.range h,
          (if d' = d - 1 then (1 / 2 : ℝ) else 0) * (seifBagSize h t d' : ℝ) = (rP : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : d - 1 < h))]
        have hrest : ∑ d' ∈ (Finset.range h).erase (d - 1),
            (if d' = d - 1 then (1 / 2 : ℝ) else 0) * (seifBagSize h t d' : ℝ) = 0 := by
          apply Finset.sum_eq_zero; intro d' hd'
          have hne := (Finset.mem_erase.mp hd').1; simp [hne]
        rw [hrest, add_zero, ite_eq_left rfl, hrP_eq]
      rw [← hterm_rP]; dsimp only [leftWires]; push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d' _ => by ring
    have hanc_sum : (ancWires : ℝ) =
        ∑ d' ∈ Finset.range h, (if d' < d - 1 then (1 : ℝ) else 0) * (seifBagSize h t d' : ℝ) := by
      dsimp only [ancWires]
      have hsub : Finset.range (d - 1) ⊆ Finset.range h := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have hout : ∑ d' ∈ Finset.range h \ Finset.range (d - 1),
          (if d' < d - 1 then (1 : ℝ) else 0) * (seifBagSize h t d' : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro d' hd'
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hd'
        simp [hd'.2]
      rw [hout, zero_add]; push_cast
      refine Finset.sum_congr rfl fun d' hd' => by rw [Finset.mem_range] at hd'; simp [hd']
    have hcoef : ∀ d' ∈ Finset.range h,
        ((leftCnt d' : ℝ) + (if d' = d - 1 then (1 / 2 : ℝ) else 0)) ≤
          ((M : ℝ) / (2 ^ h : ℝ)) * (2 ^ d' : ℝ) ∧
        ((M : ℝ) / (2 ^ h : ℝ)) * (2 ^ d' : ℝ) ≤
          ((leftCnt d' : ℝ) + (if d' = d - 1 then (1 / 2 : ℝ) else 0)) +
            (if d' < d - 1 then (1 : ℝ) else 0) := by
      intro d' hd'
      have hd'_lt := Finset.mem_range.mp hd'
      have hM_ratio : ((M : ℝ) / (2 ^ h : ℝ)) * (2 ^ d' : ℝ) =
          ((2 * bP + 1 : ℝ) * (2 ^ d' : ℝ)) / (2 ^ d : ℝ) := by
        have hMcast : (M : ℝ) = (2 * bP + 1 : ℝ) * (2 ^ (h - d) : ℝ) := by
          dsimp only [M]; push_cast; rfl
        have h2h : (2 ^ h : ℝ) = (2 ^ d : ℝ) * (2 ^ (h - d) : ℝ) := by
          rw [← pow_add]; congr 1; omega
        rw [hMcast, h2h]
        have h1 : (2 ^ (h - d) : ℝ) ≠ 0 := by positivity
        have h2 : (2 ^ d : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hM_ratio]
      by_cases hdd' : d ≤ d'
      · have hne : d' ≠ d - 1 := by omega
        have hnotlt : ¬d' < d - 1 := by omega
        simp only [leftCnt, hdd', ↓reduceIte, hne, hnotlt, add_zero]
        have heq : (((2 * bP + 1) * 2 ^ (d' - d) : ℕ) : ℝ) =
            ((2 * bP + 1 : ℝ) * (2 ^ d' : ℝ)) / (2 ^ d : ℝ) := by
          have hpow : (2 ^ d' : ℝ) = (2 ^ d : ℝ) * (2 ^ (d' - d) : ℝ) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; push_cast
          have h2 : (2 ^ d : ℝ) ≠ 0 := by positivity
          field_simp
        rw [heq]; exact ⟨le_rfl, le_rfl⟩
      · by_cases heq1 : d' = d - 1
        · subst heq1
          have hnotlt : ¬(d - 1 < d - 1) := lt_irrefl _
          simp only [leftCnt, hdd', ↓reduceIte, Nat.sub_self, pow_zero, Nat.div_one, hnotlt,
            add_zero]
          have hpow : (2 ^ d : ℝ) = (2 ^ (d - 1) : ℝ) * 2 := by
            have : d = (d - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          rw [hpow]
          have h2 : (2 ^ (d - 1) : ℝ) ≠ 0 := by positivity
          have heq : (bP : ℝ) + 1 / 2 =
              ((2 * bP + 1 : ℝ) * (2 ^ (d - 1) : ℝ)) / ((2 ^ (d - 1) : ℝ) * 2) := by
            field_simp
          rw [heq]; exact ⟨le_rfl, le_rfl⟩
        · have hlt1 : d' < d - 1 := by omega
          simp only [leftCnt, hdd', ↓reduceIte, heq1, add_zero, hlt1]
          set k := d - 1 - d'
          have hpow : (2 ^ d : ℝ) = (2 ^ d' : ℝ) * (2 * (2 ^ k : ℝ)) := by
            have : d = d' + (k + 1) := by omega
            rw [this, pow_add, pow_succ]; ring
          rw [hpow]
          have h2d' : (2 ^ d' : ℝ) ≠ 0 := by positivity
          have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
          have hsimp : ((2 * bP + 1 : ℝ) * (2 ^ d' : ℝ)) / ((2 ^ d' : ℝ) * (2 * (2 ^ k : ℝ))) =
              (2 * bP + 1 : ℝ) / (2 * (2 ^ k : ℝ)) := by field_simp
          rw [hsimp]
          have hdiv1 : (bP / 2 ^ k) * 2 ^ k ≤ bP := Nat.div_mul_le_self bP (2 ^ k)
          have hdiv2 : bP + 1 ≤ (bP / 2 ^ k + 1) * 2 ^ k := by
            have := Nat.div_add_mod bP (2 ^ k)
            have := Nat.mod_lt bP (by positivity : 0 < 2 ^ k)
            nlinarith
          have hdiv1R : ((bP / 2 ^ k : ℕ) : ℝ) * (2 ^ k : ℝ) ≤ (bP : ℝ) := by exact_mod_cast hdiv1
          have hdiv2R : (bP : ℝ) + 1 ≤ (((bP / 2 ^ k : ℕ) : ℝ) + 1) * (2 ^ k : ℝ) := by
            exact_mod_cast hdiv2
          constructor
          · rw [le_div_iff₀ (by positivity)]; linarith
          · rw [div_le_iff₀ (by positivity)]; linarith
    constructor
    · rw [hleft_sum, hM_sum]
      refine Finset.sum_le_sum fun d' hd' => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoef d' hd').1 (Nat.cast_nonneg _)
    · rw [hM_sum, hleft_sum, hanc_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d' hd' => ?_
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hcoef d' hd').2 (Nat.cast_nonneg _)
  have hanc_le : (ancWires : ℝ) ≤ (2 / 31 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
    have hanc_term : ∀ d' ∈ Finset.range (d - 1),
        (seifBagSize h t d' : ℝ) ≤
          if d' ≤ d - 3 then (1 / 32 : ℝ) ^ (d - d') * seifCap h t d else 0 := by
      intro d' hd'
      have hd'_lt := Finset.mem_range.mp hd'
      by_cases hs0 : seifBagSize h t d' = 0
      · rw [hs0, Nat.cast_zero]; have := seifCap_pos h t d; split_ifs <;> positivity
      · have hsupp := (inv.active_support d').resolve_left hs0
        have hd'_le3 : d' ≤ d - 3 := by omega
        rw [ite_eq_left hd'_le3]
        have hcap := inv.size_le_cap d' hsupp.1
        have hcap_eq : seifCap h t d = (32 : ℝ) ^ (d - d') * seifCap h t d' := by
          have : d = d' + (d - d') := by omega
          conv_lhs => rw [this, seifCap_add_d]
        rw [hcap_eq, ← mul_assoc, ← mul_pow]
        have : (1 / 32 : ℝ) * 32 = 1 := by norm_num
        rw [this, one_pow, one_mul]; exact hcap
    by_cases hd3 : d < 3
    · have h0 : ancWires = 0 := by
        apply Finset.sum_eq_zero; intro d' hd'
        have hd'_lt := Finset.mem_range.mp hd'
        by_contra hne
        have hsupp := (inv.active_support d').resolve_left hne; omega
      rw [h0, Nat.cast_zero]; have := seifCap_pos h t d; positivity
    · push Not at hd3
      dsimp only [ancWires]; push_cast
      calc ∑ d' ∈ Finset.range (d - 1), (seifBagSize h t d' : ℝ)
          ≤ ∑ d' ∈ Finset.range (d - 1),
              if d' ≤ d - 3 then (1 / 32 : ℝ) ^ (d - d') * seifCap h t d else 0 :=
            Finset.sum_le_sum hanc_term
        _ = ∑ k ∈ Finset.range (d - 2), (1 / 32 : ℝ) ^ (k + 3) * seifCap h t d := by
            have hsplit : Finset.range (d - 1) = insert (d - 2) (Finset.range (d - 2)) := by
              have : d - 1 = (d - 2) + 1 := by omega
              rw [this, Finset.range_add_one]
            rw [hsplit, Finset.sum_insert (by simp),
              ite_eq_right (by omega : ¬d - 2 ≤ d - 3), zero_add]
            refine Finset.sum_bij (fun d' _ => d - 3 - d') ?_ ?_ ?_ ?_
            · intro d' hd'; rw [Finset.mem_range] at hd' ⊢; omega
            · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨d - 3 - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro d' hd'; rw [Finset.mem_range] at hd'
              rw [ite_eq_left (by omega : d' ≤ d - 3)]
              congr 2; omega
        _ = (1 / 32 : ℝ) ^ 3 * seifCap h t d * ∑ k ∈ Finset.range (d - 2), (1 / 32 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        _ ≤ (1 / 32 : ℝ) ^ 3 * seifCap h t d * (1 / (1 - 1 / 32)) := by
            refine mul_le_mul_of_nonneg_left (geom_sum_le (by norm_num) (by norm_num) _) ?_
            have := seifCap_pos h t d; positivity
        _ = (2 / 31 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by ring
  let errRight : ℕ := ∑ d' ∈ Finset.range h,
    ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
      (seifWires h t d' b').countP (fun w => decide ((x w).1 < M))
  let errLeft : ℕ := ∑ d' ∈ Finset.range h,
    ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
      (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1))
  have hFL_eq_aux : ∀ d' < h,
      (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M) =
        Finset.range (leftCnt d') := by
    intro d' hd'_lt
    ext b'; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hb', hle⟩; exact (hleft_iff d' hd'_lt b' hb').mp hle
    · intro hlt_l
      have hl_le : leftCnt d' ≤ 2 ^ d' := by
        dsimp only [leftCnt]; split_ifs with hdd'
        · have h2b : 2 * bP + 1 ≤ 2 ^ d := by
            have : 2 ^ d = 2 ^ (d - 1) * 2 := by
              have : d = (d - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            omega
          have hpow : 2 ^ d' = 2 ^ d * 2 ^ (d' - d) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact Nat.mul_le_mul_right _ h2b
        · have hpow : 2 ^ (d - 1) = 2 ^ (d - 1 - d') * 2 ^ d' := by
            rw [← pow_add]; congr 1; omega
          exact Nat.div_le_of_le_mul (by omega)
      exact ⟨lt_of_lt_of_le hlt_l hl_le,
        (hleft_iff d' hd'_lt b' (lt_of_lt_of_le hlt_l hl_le)).mpr hlt_l⟩
  have hsplit_level : ∀ d' ∈ Finset.range h,
      ((∑ b' ∈ Finset.range (2 ^ d'),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) =
      ((leftCnt d' * seifBagSize h t d' : ℕ) : ℝ) -
      ((∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
        (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) : ℕ) : ℝ) +
      ((∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) +
      ((if d' < d then
        (seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M))
       else 0 : ℕ) : ℝ) := by
    intro d' hd'
    have hd'_lt := Finset.mem_range.mp hd'
    set FL := (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M)
    set FR := (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d'))
    have hFL_eq : FL = Finset.range (leftCnt d') := hFL_eq_aux d' hd'_lt
    have hFL_len : ∑ b' ∈ FL, (seifWires h t d' b').length = leftCnt d' * seifBagSize h t d' := by
      rw [hFL_eq]
      calc ∑ b' ∈ Finset.range (leftCnt d'), (seifWires h t d' b').length
          = ∑ _b' ∈ Finset.range (leftCnt d'), seifBagSize h t d' := by
            refine Finset.sum_congr rfl fun b' hb' => ?_
            have hb'_lt := Finset.mem_range.mp (Finset.mem_filter.mp (hFL_eq.symm ▸ hb')).1
            rw [seifWires_length hh t hlt d' b', ite_eq_left ⟨hd'_lt, hb'_lt⟩]
        _ = leftCnt d' * seifBagSize h t d' := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hFL_compl :
        ∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) +
        ∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) =
          leftCnt d' * seifBagSize h t d' := by
      rw [← Finset.sum_add_distrib, ← hFL_len]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have heq : (fun w => decide (M ≤ (x w).1)) = (fun w => !decide ((x w).1 < M)) := by
        funext w; by_cases hltM : (x w).1 < M <;> simp [hltM, not_lt.mp, not_le.mpr]
      rw [heq, countP_add_compl]
    have hFL_complR :
        ((∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) =
        ((leftCnt d' * seifBagSize h t d' : ℕ) : ℝ) -
        ((∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) : ℕ) : ℝ) := by
      have hR :
          ((∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) +
          ((∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) : ℕ) : ℝ) =
          ((leftCnt d' * seifBagSize h t d' : ℕ) : ℝ) := by exact_mod_cast hFL_compl
      linarith
    by_cases hd'lt : d' < d
    · rw [ite_eq_left hd'lt]
      have hlc_lt : leftCnt d' < 2 ^ d' := by
        dsimp only [leftCnt]; rw [ite_eq_right (by omega : ¬d ≤ d')]
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        simpa [show d' + (d - 1 - d') = d - 1 by omega] using hbP
      have hpart : Finset.range (2 ^ d') = FL ∪ FR ∪ {leftCnt d'} := by
        ext b'; simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · intro hb'
          rw [hleft_iff d' hd'_lt b' hb', hright_iff d' hd'_lt b' hb',
            ite_eq_right (by omega : ¬d ≤ d')]
          omega
        · rintro ((⟨hb', _⟩ | ⟨hb', _⟩) | rfl) <;> assumption
      have hd1 : Disjoint FL FR := by
        rw [Finset.disjoint_left]; intro b' h1 h2
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have := (hleft_iff d' hd'_lt b' hb').mp (Finset.mem_filter.mp h1).2
        have := (hright_iff d' hd'_lt b' hb').mp (Finset.mem_filter.mp h2).2
        rw [ite_eq_right (by omega : ¬d ≤ d')] at this; omega
      have hd2 : Disjoint (FL ∪ FR) {leftCnt d'} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]; rintro (h1 | h2)
        · have := (hleft_iff d' hd'_lt _ hlc_lt).mp (Finset.mem_filter.mp h1).2; omega
        · have := (hright_iff d' hd'_lt _ hlc_lt).mp (Finset.mem_filter.mp h2).2
          rw [ite_eq_right (by omega : ¬d ≤ d')] at this; omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        Nat.cast_add, Nat.cast_add, hFL_complR]
    · rw [ite_eq_right hd'lt, Nat.cast_zero, add_zero]
      have hpart : Finset.range (2 ^ d') = FL ∪ FR := by
        ext b'; simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hb'
          rw [hleft_iff d' hd'_lt b' hb', hright_iff d' hd'_lt b' hb',
            ite_eq_left (by omega : d ≤ d')]
          omega
        · rintro (⟨hb', _⟩ | ⟨hb', _⟩) <;> assumption
      have hd1 : Disjoint FL FR := by
        rw [Finset.disjoint_left]; intro b' h1 h2
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have := (hleft_iff d' hd'_lt b' hb').mp (Finset.mem_filter.mp h1).2
        have := (hright_iff d' hd'_lt b' hb').mp (Finset.mem_filter.mp h2).2
        rw [ite_eq_left (by omega : d ≤ d')] at this; omega
      rw [hpart, Finset.sum_union hd1, Nat.cast_add, hFL_complR]
  have hsum_R : (M : ℝ) = ((leftWires : ℝ) - (errLeft : ℝ)) + (errRight : ℝ) +
      ((seifWires h t (d - 1) bP).countP (fun w => decide ((x w).1 < M)) : ℝ) +
      (∑ d' ∈ Finset.range (d - 1),
        ((seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) : ℝ)) := by
    have htot := countP_allWires_eq hh hlt (fun w => decide ((x w).1 < M))
    have htot' : ∑ d' ∈ Finset.range h, ∑ b' ∈ Finset.range (2 ^ d'),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) = M := by
      simpa [htot_ltM] using htot
    have htot_real : (M : ℝ) = ∑ d' ∈ Finset.range h,
        ((∑ b' ∈ Finset.range (2 ^ d'),
          (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast htot'.symm
    rw [htot_real, Finset.sum_congr rfl hsplit_level, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid_split : ∑ d' ∈ Finset.range h,
        ((if d' < d then
            (seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M))
          else 0 : ℕ) : ℝ) =
        ((seifWires h t (d - 1) bP).countP (fun w => decide ((x w).1 < M)) : ℝ) +
        ∑ d' ∈ Finset.range (d - 1),
          ((seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) : ℝ) := by
      have hsub : Finset.range d ⊆ Finset.range h := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have hout : ∑ d' ∈ Finset.range h \ Finset.range d,
          ((if d' < d then
              (seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M))
            else 0 : ℕ) : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro d' hd'
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hd'
        simp [hd'.2]
      rw [hout, zero_add]
      have hin : ∑ d' ∈ Finset.range d,
          ((if d' < d then
              (seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M))
            else 0 : ℕ) : ℝ) =
          ∑ d' ∈ Finset.range d,
            ((seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) : ℝ) :=
        Finset.sum_congr rfl fun d' hd' => by rw [Finset.mem_range] at hd'; simp [hd']
      rw [hin]
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, Finset.sum_range_succ]
      have hlc_P : leftCnt (d - 1) = bP := by
        dsimp only [leftCnt]; rw [ite_eq_right (by omega : ¬d ≤ d - 1)]; simp
      rw [hlc_P, add_comm]
    rw [hmid_split]
    dsimp only [leftWires, errLeft, errRight]
    push_cast; ring
  have hP_compl :
      ((seifWires h t (d - 1) bP).countP (fun w => decide ((x w).1 < M)) : ℝ) +
      ((seifWires h t (d - 1) bP).countP (fun w => decide (M ≤ (x w).1)) : ℝ) = 2 * (rP : ℝ) := by
    have heq : (fun w => decide (M ≤ (x w).1)) = (fun w => !decide ((x w).1 < M)) := by
      funext w; by_cases hltM : (x w).1 < M <;> simp [hltM, not_lt.mp, not_le.mpr]
    have hnat := countP_add_compl (seifWires h t (d - 1) bP) (fun w => decide ((x w).1 < M))
    rw [← heq, hlenP] at hnat
    exact_mod_cast hnat
  have hanc_cnt_le : ∑ d' ∈ Finset.range (d - 1),
      ((seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) : ℝ) ≤
      (ancWires : ℝ) := by
    dsimp only [ancWires]; push_cast
    refine Finset.sum_le_sum fun d' hd' => ?_
    have hd'_lt := Finset.mem_range.mp hd'
    have hle : (seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) ≤
        seifBagSize h t d' := by
      calc _ ≤ (seifWires h t d' (leftCnt d')).length := List.countP_le_length
        _ ≤ seifBagSize h t d' := by
            rw [seifWires_length hh t hlt d' (leftCnt d')]; split_ifs <;> omega
    exact_mod_cast hle
  have hanc_nn : (0 : ℝ) ≤ ∑ d' ∈ Finset.range (d - 1),
      ((seifWires h t d' (leftCnt d')).countP (fun w => decide ((x w).1 < M)) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hEL_nn : (0 : ℝ) ≤ (errLeft : ℝ) := Nat.cast_nonneg _
  have hER_nn : (0 : ℝ) ≤ (errRight : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

private theorem seif_balance_errRight_le {h t d bP : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (inv : SeifScheduleInv h t)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (str : SeifStrangerInv h t x)
    (hd_gt : seifDRoot h t < d) (hd_lt : d < h) (hbP : bP < 2 ^ (d - 1))
    (hs_d_zero : seifBagSize h t d = 0) :
    let M := (2 * bP + 1) * 2 ^ (h - d)
    ((∑ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) ≤
      (1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
  dsimp only
  set M := (2 * bP + 1) * 2 ^ (h - d)
  set dR := seifDRoot h t
  have hlevel_le : ∀ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
        (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) ≤
      (if d ≤ d' then
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d) = 2 * bP + 1),
          (seifWires h t d' b').countP (fun w => decide (isStranger h d (2 * bP + 1) 1 (x w)))
       else 0) +
      ∑ k ∈ Finset.range (d - 1 - dR),
        if d - (k + 1) ≤ d' then
          ∑ b' ∈ (Finset.range (2 ^ d')).filter
              (fun b' => b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2 + 1),
            (seifWires h t d' b').countP
              (fun w => decide (isStranger h (d - (k + 1)) ((bP / 2 ^ (k + 1)) * 2 + 1) 1 (x w)))
        else 0 := by
    intro d' hd'
    have hd'_lt := Finset.mem_range.mp hd'
    by_cases hd'_ge : dR ≤ d'
    · set FR := (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d'))
      set FR_same := FR.filter (fun b' => b' / 2 ^ (d' - dR) = bP / 2 ^ (d - 1 - dR))
      have hFR_eq : ∑ b' ∈ FR, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) =
          ∑ b' ∈ FR_same, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) := by
        rw [← Finset.sum_sdiff (show FR_same ⊆ FR from Finset.filter_subset _ FR)]
        have hout : ∑ b' ∈ FR \ FR_same,
            (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) = 0 := by
          apply Finset.sum_eq_zero; intro b' hb'
          rw [Finset.mem_sdiff] at hb'
          have h1 := Finset.mem_filter.mp hb'.1
          have hb'_lt := Finset.mem_range.mp h1.1
          have hne : b' / 2 ^ (d' - dR) ≠ bP / 2 ^ (d - 1 - dR) := fun heq =>
            hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, heq⟩)
          have hgt : bP / 2 ^ (d - 1 - dR) < b' / 2 ^ (d' - dR) := by
            by_contra hle; push Not at hle
            have hlt1 : b' / 2 ^ (d' - dR) + 1 ≤ bP / 2 ^ (d - 1 - dR) := by omega
            have hb'1 : b' < (b' / 2 ^ (d' - dR) + 1) * 2 ^ (d' - dR) := by
              have := Nat.div_add_mod b' (2 ^ (d' - dR))
              have := Nat.mod_lt b' (by positivity : 0 < 2 ^ (d' - dR)); nlinarith
            have hbP1 : (b' / 2 ^ (d' - dR) + 1) * 2 ^ (d - 1 - dR) ≤ bP :=
              (Nat.le_div_iff_mul_le (by positivity)).mp hlt1
            have hpow1 : 2 ^ (h - dR) = 2 ^ (d' - dR) * 2 ^ (h - d') := by
              rw [← pow_add]; congr 1; omega
            have hpow2 : 2 ^ (h - dR) = 2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d) := by
              have : h - dR = (1 + (d - 1 - dR)) + (h - d) := by omega
              rw [this, pow_add, pow_add, pow_one]
            have hc1 : b' * 2 ^ (h - d') < (b' / 2 ^ (d' - dR) + 1) * 2 ^ (h - dR) := by
              rw [hpow1, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hb'1 (by positivity)
            have hc2 : (b' / 2 ^ (d' - dR) + 1) * 2 ^ (h - dR) ≤ 2 * bP * 2 ^ (h - d) := by
              rw [hpow2]
              have : (b' / 2 ^ (d' - dR) + 1) * (2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d)) =
                  2 * ((b' / 2 ^ (d' - dR) + 1) * 2 ^ (d - 1 - dR)) * 2 ^ (h - d) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hbP1)
            have hc3 : 2 * bP * 2 ^ (h - d) < M :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            omega
          rw [countP_eq_zero_iff]; intro w hw
          rw [decide_eq_false_iff_not]; intro hltM
          have hpur := str.pure_root d' hd'_lt b' hb'_lt hd'_ge w hw
          change (x w).1 / 2 ^ (h - dR) = b' / 2 ^ (d' - dR) at hpur
          have hxw_ge : (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (h - dR) ≤ (x w).1 := by
            have hle1 : bP / 2 ^ (d - 1 - dR) + 1 ≤ (x w).1 / 2 ^ (h - dR) := by omega
            exact (Nat.le_div_iff_mul_le (by positivity)).mp hle1
          have hM_le_blk : M ≤ (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (h - dR) := by
            have hbp_lt : bP < (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (d - 1 - dR) := by
              have := Nat.div_add_mod bP (2 ^ (d - 1 - dR))
              have := Nat.mod_lt bP (by positivity : 0 < 2 ^ (d - 1 - dR)); nlinarith
            have hpow2 : 2 ^ (h - dR) = 2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d) := by
              have : h - dR = (1 + (d - 1 - dR)) + (h - d) := by omega
              rw [this, pow_add, pow_add, pow_one]
            rw [hpow2]
            have : (bP / 2 ^ (d - 1 - dR) + 1) * (2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d)) =
                (2 * ((bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (d - 1 - dR))) * 2 ^ (h - d) := by ring
            rw [this]; dsimp only [M]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hout, zero_add]
      rw [hFR_eq]
      set Smain := if d ≤ d' then
        (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d) = 2 * bP + 1) else ∅
      let Sside (k : ℕ) :=
        if d - (k + 1) ≤ d' ∧ M ≤ ((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ (h - (d - (k + 1))) then
          (Finset.range (2 ^ d')).filter
            (fun b' => b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2 + 1)
        else ∅
      have hsub_cov : FR_same ⊆ Smain ∪ (Finset.range (d - 1 - dR)).biUnion Sside := by
        intro b' hb'
        rw [Finset.mem_union, Finset.mem_biUnion]
        have h1 := Finset.mem_filter.mp hb'
        have h2 := Finset.mem_filter.mp h1.1
        rcases lca_right_decomp hd_gt hd_lt hd'_ge hd'_lt h2.2 h1.2 with
          ⟨hdd', hq⟩ | ⟨k, hk, hdk, hq, hMle⟩
        · left; dsimp only [Smain]; rw [ite_eq_left hdd']; exact Finset.mem_filter.mpr ⟨h2.1, hq⟩
        · right; refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
          dsimp only [Sside]; rw [ite_eq_left ⟨hdk, hMle⟩]; exact Finset.mem_filter.mpr ⟨h2.1, hq⟩
      have hstep1 : ∑ b' ∈ FR_same, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) ≤
          ∑ b' ∈ Smain, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) +
          ∑ k ∈ Finset.range (d - 1 - dR),
            ∑ b' ∈ Sside k, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) := by
        calc _ ≤ ∑ b' ∈ Smain ∪ (Finset.range (d - 1 - dR)).biUnion Sside,
              (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) :=
              Finset.sum_le_sum_of_subset hsub_cov
          _ ≤ ∑ b' ∈ Smain, (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) +
              ∑ b' ∈ (Finset.range (d - 1 - dR)).biUnion Sside,
                (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) :=
              nat_sum_union_le _ _ _
          _ ≤ _ := Nat.add_le_add_left (nat_sum_biUnion_le _ _ _) _
      refine hstep1.trans (Nat.add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
      · dsimp only [Smain]; split_ifs with hdd'
        · refine Finset.sum_le_sum fun b' _ => countP_mono _ fun w _ hw => ?_
          simp only [decide_eq_true_eq] at hw ⊢
          exact (isStranger_iff_lt_or_ge (Nat.zero_le d) (x w)).mpr
            (Or.inl (by simpa [strangerLo_eq] using hw))
        · simp
      · dsimp only [Sside]; split_ifs with hcond hdk
        · refine Finset.sum_le_sum fun b' _ => countP_mono _ fun w _ hw => ?_
          simp only [decide_eq_true_eq] at hw ⊢
          exact (isStranger_iff_lt_or_ge (Nat.zero_le _) (x w)).mpr
            (Or.inl (lt_of_lt_of_le hw (by simpa [strangerLo_eq] using hcond.2)))
        · exact absurd hcond.1 hdk
        · exact Nat.zero_le _
        · simp
    · have h0 : ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
          (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) = 0 := by
        apply Finset.sum_eq_zero; intro b' hb'
        have hb'_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb').1
        have hs0 : seifBagSize h t d' = 0 := by
          rcases inv.active_support d' with h0 | ⟨hle, _, _⟩
          · exact h0
          · omega
        have hlen0 : (seifWires h t d' b').length = 0 := by
          rw [seifWires_length hh t hlt d' b', ite_eq_left ⟨hd'_lt, hb'_lt⟩, hs0]
        rw [List.length_eq_zero_iff] at hlen0; simp [hlen0]
      rw [h0]; exact Nat.zero_le _
  have hsum_cov :
      (∑ d' ∈ Finset.range h,
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
          (seifWires h t d' b').countP (fun w => decide ((x w).1 < M))) ≤
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP + 1) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP + 1) 1 (x w)))) +
      ∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2 + 1) 1 (x w))) := by
    have h1 := (Finset.sum_le_sum hlevel_le).trans_eq (Finset.sum_add_distrib)
    have hb_main : 2 * bP + 1 < 2 ^ d := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    rw [subtree_sum_eq_level_sum hd_lt hb_main, Finset.sum_comm] at h1
    refine h1.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_))
    have hk_lt := Finset.mem_range.mp hk
    have hb_side : (bP / 2 ^ (k + 1)) * 2 + 1 < 2 ^ (d - (k + 1)) := by
      have hpow : 2 ^ (d - 1) = 2 ^ (d - (k + 1) - 1) * 2 ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq : bP / 2 ^ (k + 1) < 2 ^ (d - (k + 1) - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hbP
      have hpow2 : 2 ^ (d - (k + 1)) = 2 ^ (d - (k + 1) - 1) * 2 := by
        have : d - (k + 1) = (d - (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    exact subtree_sum_eq_level_sum (by omega) hb_side _
  have hmain_le :
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP + 1) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP + 1) 1 (x w))) : ℝ) ≤
        (1 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
    have hb_main : 2 * bP + 1 < 2 ^ d := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    have h := subtree_nonNative_le (d0 := d) (b0 := 2 * bP + 1) hh hlt str hd_gt.le hd_lt hb_main
    rwa [ite_eq_left hs_d_zero] at h
  have hside_le :
      (∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2 + 1) 1 (x w))) : ℝ) ≤
        (10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
    calc ∑ k ∈ Finset.range (d - 1 - dR),
          ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
            ((seifWires h t (d - (k + 1) + m)
                (((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ m + c)).countP
              (fun w => decide (isStranger h (d - (k + 1))
                ((bP / 2 ^ (k + 1)) * 2 + 1) 1 (x w))) : ℝ)
        ≤ ∑ k ∈ Finset.range (d - 1 - dR),
            (10 / 9 : ℝ) * (1 / 2048 : ℝ) * ((1 / 32 : ℝ) ^ (k + 1) * seifCap h t d) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt := Finset.mem_range.mp hk
          have hb_side : (bP / 2 ^ (k + 1)) * 2 + 1 < 2 ^ (d - (k + 1)) := by
            have hpow : 2 ^ (d - 1) = 2 ^ (d - (k + 1) - 1) * 2 ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            have hq : bP / 2 ^ (k + 1) < 2 ^ (d - (k + 1) - 1) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hbP
            have hpow2 : 2 ^ (d - (k + 1)) = 2 ^ (d - (k + 1) - 1) * 2 := by
              have : d - (k + 1) = (d - (k + 1) - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            omega
          have hsub := subtree_nonNative_le (d0 := d - (k + 1))
            (b0 := (bP / 2 ^ (k + 1)) * 2 + 1) hh hlt str (by omega) (by omega) hb_side
          have hite : (if seifBagSize h t (d - (k + 1)) = 0 then (1 / 9 : ℝ) else (10 / 9 : ℝ)) ≤
              (10 / 9 : ℝ) := by split_ifs <;> norm_num
          have hcap_eq : seifCap h t (d - (k + 1)) = (1 / 32 : ℝ) ^ (k + 1) * seifCap h t d := by
            have h1 : seifCap h t d = (32 : ℝ) ^ (k + 1) * seifCap h t (d - (k + 1)) := by
              have : d = (d - (k + 1)) + (k + 1) := by omega
              conv_lhs => rw [this, seifCap_add_d]
            rw [h1, ← mul_assoc, ← mul_pow]
            have : (1 / 32 : ℝ) * 32 = 1 := by norm_num
            rw [this, one_pow, one_mul]
          have hpos := seifCap_pos h t (d - (k + 1))
          have hstep :
              (if seifBagSize h t (d - (k + 1)) = 0 then (1 / 9 : ℝ) else (10 / 9 : ℝ)) *
                (1 / 2048 : ℝ) * seifCap h t (d - (k + 1)) ≤
              (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t (d - (k + 1)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hite (by norm_num)) hpos.le
          rw [← hcap_eq]; exact hsub.trans hstep
      _ = (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d *
            ∑ k ∈ Finset.range (d - 1 - dR), (1 / 32 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d * ((1 / 32 : ℝ) / (1 - 1 / 32)) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_pos_le (by norm_num) (by norm_num) _) ?_
          have := seifCap_pos h t d; positivity
      _ = (10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by ring
  have hcast :
      ((∑ d' ∈ Finset.range h,
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => M ≤ b' * 2 ^ (h - d')),
          (seifWires h t d' b').countP (fun w => decide ((x w).1 < M)) : ℕ) : ℝ) ≤
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP + 1) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP + 1) 1 (x w))) : ℝ) +
      (∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2 + 1) 1 (x w))) : ℝ) := by
    exact_mod_cast hsum_cov
  linarith

private theorem seif_balance_errLeft_le {h t d bP : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (inv : SeifScheduleInv h t)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (str : SeifStrangerInv h t x)
    (hd_gt : seifDRoot h t < d) (hd_lt : d < h) (hbP : bP < 2 ^ (d - 1))
    (hs_d_zero : seifBagSize h t d = 0) :
    let M := (2 * bP + 1) * 2 ^ (h - d)
    ((∑ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
        (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) : ℕ) : ℝ) ≤
      (1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
  dsimp only
  set M := (2 * bP + 1) * 2 ^ (h - d)
  set dR := seifDRoot h t
  have hlevel_le : ∀ d' ∈ Finset.range h,
      ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
        (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) ≤
      (if d ≤ d' then
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d) = 2 * bP),
          (seifWires h t d' b').countP (fun w => decide (isStranger h d (2 * bP) 1 (x w)))
       else 0) +
      ∑ k ∈ Finset.range (d - 1 - dR),
        if d - (k + 1) ≤ d' then
          ∑ b' ∈ (Finset.range (2 ^ d')).filter
              (fun b' => b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2),
            (seifWires h t d' b').countP
              (fun w => decide (isStranger h (d - (k + 1)) ((bP / 2 ^ (k + 1)) * 2) 1 (x w)))
        else 0 := by
    intro d' hd'
    have hd'_lt := Finset.mem_range.mp hd'
    by_cases hd'_ge : dR ≤ d'
    · set FL := (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M)
      set FL_same := FL.filter (fun b' => b' / 2 ^ (d' - dR) = bP / 2 ^ (d - 1 - dR))
      have hFL_eq : ∑ b' ∈ FL, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) =
          ∑ b' ∈ FL_same, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) := by
        rw [← Finset.sum_sdiff (show FL_same ⊆ FL from Finset.filter_subset _ FL)]
        have hout : ∑ b' ∈ FL \ FL_same,
            (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) = 0 := by
          apply Finset.sum_eq_zero; intro b' hb'
          rw [Finset.mem_sdiff] at hb'
          have h1 := Finset.mem_filter.mp hb'.1
          have hb'_lt := Finset.mem_range.mp h1.1
          have hne : b' / 2 ^ (d' - dR) ≠ bP / 2 ^ (d - 1 - dR) := fun heq =>
            hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, heq⟩)
          have hlt : b' / 2 ^ (d' - dR) < bP / 2 ^ (d - 1 - dR) := by
            by_contra hge; push Not at hge
            have hgt1 : bP / 2 ^ (d - 1 - dR) + 1 ≤ b' / 2 ^ (d' - dR) := by omega
            have hb'1 : (b' / 2 ^ (d' - dR)) * 2 ^ (d' - dR) ≤ b' := Nat.div_mul_le_self b' _
            have hbP1 : bP < (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (d - 1 - dR) := by
              have := Nat.div_add_mod bP (2 ^ (d - 1 - dR))
              have := Nat.mod_lt bP (by positivity : 0 < 2 ^ (d - 1 - dR)); nlinarith
            have hpow1 : 2 ^ (h - dR) = 2 ^ (d' - dR) * 2 ^ (h - d') := by
              rw [← pow_add]; congr 1; omega
            have hpow2 : 2 ^ (h - dR) = 2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d) := by
              have : h - dR = (1 + (d - 1 - dR)) + (h - d) := by omega
              rw [this, pow_add, pow_add, pow_one]
            have hc1 : M ≤ (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (h - dR) := by
              rw [hpow2]
              have : (bP / 2 ^ (d - 1 - dR) + 1) * (2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d)) =
                  (2 * ((bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (d - 1 - dR))) * 2 ^ (h - d) := by ring
              rw [this]; dsimp only [M]; exact Nat.mul_le_mul_right _ (by omega)
            have hc2 : (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (h - dR) < (b' + 1) * 2 ^ (h - d') := by
              rw [hpow1, ← mul_assoc]
              have hle1 : (bP / 2 ^ (d - 1 - dR) + 1) * 2 ^ (d' - dR) ≤ b' :=
                (Nat.mul_le_mul_right _ hgt1).trans hb'1
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            omega
          rw [countP_eq_zero_iff]; intro w hw
          rw [decide_eq_false_iff_not]; intro hgeM
          have hpur := str.pure_root d' hd'_lt b' hb'_lt hd'_ge w hw
          change (x w).1 / 2 ^ (h - dR) = b' / 2 ^ (d' - dR) at hpur
          have hxw_lt : (x w).1 < (bP / 2 ^ (d - 1 - dR)) * 2 ^ (h - dR) := by
            rw [← Nat.div_lt_iff_lt_mul (by positivity)]; omega
          have hblk_le_M : (bP / 2 ^ (d - 1 - dR)) * 2 ^ (h - dR) ≤ M := by
            have hbp_ge : (bP / 2 ^ (d - 1 - dR)) * 2 ^ (d - 1 - dR) ≤ bP :=
              Nat.div_mul_le_self bP _
            have hpow2 : 2 ^ (h - dR) = 2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d) := by
              have : h - dR = (1 + (d - 1 - dR)) + (h - d) := by omega
              rw [this, pow_add, pow_add, pow_one]
            rw [hpow2]
            have : (bP / 2 ^ (d - 1 - dR)) * (2 * 2 ^ (d - 1 - dR) * 2 ^ (h - d)) =
                (2 * ((bP / 2 ^ (d - 1 - dR)) * 2 ^ (d - 1 - dR))) * 2 ^ (h - d) := by ring
            rw [this]; dsimp only [M]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hout, zero_add]
      rw [hFL_eq]
      set Smain := if d ≤ d' then
        (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d) = 2 * bP) else ∅
      let Sside (k : ℕ) :=
        if d - (k + 1) ≤ d' ∧ ((bP / 2 ^ (k + 1)) * 2 + 1) * 2 ^ (h - (d - (k + 1))) ≤ M then
          (Finset.range (2 ^ d')).filter
            (fun b' => b' / 2 ^ (d' - (d - (k + 1))) = (bP / 2 ^ (k + 1)) * 2)
        else ∅
      have hsub_cov : FL_same ⊆ Smain ∪ (Finset.range (d - 1 - dR)).biUnion Sside := by
        intro b' hb'
        rw [Finset.mem_union, Finset.mem_biUnion]
        have h1 := Finset.mem_filter.mp hb'
        have h2 := Finset.mem_filter.mp h1.1
        rcases lca_left_decomp hd_gt hd_lt hd'_ge hd'_lt h2.2 h1.2 with
          ⟨hdd', hq⟩ | ⟨k, hk, hdk, hq, hMge⟩
        · left; dsimp only [Smain]; rw [ite_eq_left hdd']; exact Finset.mem_filter.mpr ⟨h2.1, hq⟩
        · right; refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
          dsimp only [Sside]; rw [ite_eq_left ⟨hdk, hMge⟩]; exact Finset.mem_filter.mpr ⟨h2.1, hq⟩
      have hstep1 : ∑ b' ∈ FL_same, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) ≤
          ∑ b' ∈ Smain, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) +
          ∑ k ∈ Finset.range (d - 1 - dR),
            ∑ b' ∈ Sside k, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) := by
        calc _ ≤ ∑ b' ∈ Smain ∪ (Finset.range (d - 1 - dR)).biUnion Sside,
              (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) :=
              Finset.sum_le_sum_of_subset hsub_cov
          _ ≤ ∑ b' ∈ Smain, (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) +
              ∑ b' ∈ (Finset.range (d - 1 - dR)).biUnion Sside,
                (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) :=
              nat_sum_union_le _ _ _
          _ ≤ _ := Nat.add_le_add_left (nat_sum_biUnion_le _ _ _) _
      refine hstep1.trans (Nat.add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
      · dsimp only [Smain]; split_ifs with hdd'
        · refine Finset.sum_le_sum fun b' _ => countP_mono _ fun w _ hw => ?_
          simp only [decide_eq_true_eq] at hw ⊢
          exact (isStranger_iff_lt_or_ge (Nat.zero_le d) (x w)).mpr
            (Or.inr (by simpa [strangerHi_eq] using hw))
        · simp
      · dsimp only [Sside]; split_ifs with hcond hdk
        · refine Finset.sum_le_sum fun b' _ => countP_mono _ fun w _ hw => ?_
          simp only [decide_eq_true_eq] at hw ⊢
          exact (isStranger_iff_lt_or_ge (Nat.zero_le _) (x w)).mpr
            (Or.inr (le_trans (by simpa [strangerHi_eq] using hcond.2) hw))
        · exact absurd hcond.1 hdk
        · exact Nat.zero_le _
        · simp
    · have h0 : ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
          (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) = 0 := by
        apply Finset.sum_eq_zero; intro b' hb'
        have hb'_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb').1
        have hs0 : seifBagSize h t d' = 0 := by
          rcases inv.active_support d' with h0 | ⟨hle, _, _⟩
          · exact h0
          · omega
        have hlen0 : (seifWires h t d' b').length = 0 := by
          rw [seifWires_length hh t hlt d' b', ite_eq_left ⟨hd'_lt, hb'_lt⟩, hs0]
        rw [List.length_eq_zero_iff] at hlen0; simp [hlen0]
      rw [h0]; exact Nat.zero_le _
  have hsum_cov :
      (∑ d' ∈ Finset.range h,
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
          (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1))) ≤
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP) 1 (x w)))) +
      ∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2) 1 (x w))) := by
    have h1 := (Finset.sum_le_sum hlevel_le).trans_eq (Finset.sum_add_distrib)
    have hb_main : 2 * bP < 2 ^ d := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    rw [subtree_sum_eq_level_sum hd_lt hb_main, Finset.sum_comm] at h1
    refine h1.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_))
    have hk_lt := Finset.mem_range.mp hk
    have hb_side : (bP / 2 ^ (k + 1)) * 2 < 2 ^ (d - (k + 1)) := by
      have hpow : 2 ^ (d - 1) = 2 ^ (d - (k + 1) - 1) * 2 ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq : bP / 2 ^ (k + 1) < 2 ^ (d - (k + 1) - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hbP
      have hpow2 : 2 ^ (d - (k + 1)) = 2 ^ (d - (k + 1) - 1) * 2 := by
        have : d - (k + 1) = (d - (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    exact subtree_sum_eq_level_sum (by omega) hb_side _
  have hmain_le :
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP) 1 (x w))) : ℝ) ≤
        (1 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
    have hb_main : 2 * bP < 2 ^ d := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    have h := subtree_nonNative_le (d0 := d) (b0 := 2 * bP) hh hlt str hd_gt.le hd_lt hb_main
    rwa [ite_eq_left hs_d_zero] at h
  have hside_le :
      (∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2) 1 (x w))) : ℝ) ≤
        (10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
    calc ∑ k ∈ Finset.range (d - 1 - dR),
          ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
            ((seifWires h t (d - (k + 1) + m)
                (((bP / 2 ^ (k + 1)) * 2) * 2 ^ m + c)).countP
              (fun w => decide (isStranger h (d - (k + 1))
                ((bP / 2 ^ (k + 1)) * 2) 1 (x w))) : ℝ)
        ≤ ∑ k ∈ Finset.range (d - 1 - dR),
            (10 / 9 : ℝ) * (1 / 2048 : ℝ) * ((1 / 32 : ℝ) ^ (k + 1) * seifCap h t d) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt := Finset.mem_range.mp hk
          have hb_side : (bP / 2 ^ (k + 1)) * 2 < 2 ^ (d - (k + 1)) := by
            have hpow : 2 ^ (d - 1) = 2 ^ (d - (k + 1) - 1) * 2 ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            have hq : bP / 2 ^ (k + 1) < 2 ^ (d - (k + 1) - 1) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hbP
            have hpow2 : 2 ^ (d - (k + 1)) = 2 ^ (d - (k + 1) - 1) * 2 := by
              have : d - (k + 1) = (d - (k + 1) - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            omega
          have hsub := subtree_nonNative_le (d0 := d - (k + 1))
            (b0 := (bP / 2 ^ (k + 1)) * 2) hh hlt str (by omega) (by omega) hb_side
          have hite : (if seifBagSize h t (d - (k + 1)) = 0 then (1 / 9 : ℝ) else (10 / 9 : ℝ)) ≤
              (10 / 9 : ℝ) := by split_ifs <;> norm_num
          have hcap_eq : seifCap h t (d - (k + 1)) = (1 / 32 : ℝ) ^ (k + 1) * seifCap h t d := by
            have h1 : seifCap h t d = (32 : ℝ) ^ (k + 1) * seifCap h t (d - (k + 1)) := by
              have : d = (d - (k + 1)) + (k + 1) := by omega
              conv_lhs => rw [this, seifCap_add_d]
            rw [h1, ← mul_assoc, ← mul_pow]
            have : (1 / 32 : ℝ) * 32 = 1 := by norm_num
            rw [this, one_pow, one_mul]
          have hpos := seifCap_pos h t (d - (k + 1))
          have hstep :
              (if seifBagSize h t (d - (k + 1)) = 0 then (1 / 9 : ℝ) else (10 / 9 : ℝ)) *
                (1 / 2048 : ℝ) * seifCap h t (d - (k + 1)) ≤
              (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t (d - (k + 1)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hite (by norm_num)) hpos.le
          rw [← hcap_eq]; exact hsub.trans hstep
      _ = (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d *
            ∑ k ∈ Finset.range (d - 1 - dR), (1 / 32 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d * ((1 / 32 : ℝ) / (1 - 1 / 32)) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_pos_le (by norm_num) (by norm_num) _) ?_
          have := seifCap_pos h t d; positivity
      _ = (10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by ring
  have hcast :
      ((∑ d' ∈ Finset.range h,
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => (b' + 1) * 2 ^ (h - d') ≤ M),
          (seifWires h t d' b').countP (fun w => decide (M ≤ (x w).1)) : ℕ) : ℝ) ≤
      (∑ m ∈ Finset.range (h - d), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d + m) ((2 * bP) * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d (2 * bP) 1 (x w))) : ℝ) +
      (∑ k ∈ Finset.range (d - 1 - dR),
        ∑ m ∈ Finset.range (h - (d - (k + 1))), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (d - (k + 1) + m) (((bP / 2 ^ (k + 1)) * 2) * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (d - (k + 1))
              ((bP / 2 ^ (k + 1)) * 2) 1 (x w))) : ℝ) := by
    exact_mod_cast hsum_cov
  linarith

/-! ## Global balance lemma for `j = 1` -/

/-- Global balance around the midpoint `M = (2 * bP + 1) * 2 ^ (h - d)` of parent bag
`P = (d - 1, bP)` (where `seifDRoot h t ≤ d - 1`, `d < h`, `0 < seifBagSize h t (d - 1)`). -/
theorem seif_global_balance {h t d bP : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (inv : SeifScheduleInv h t)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (hbij : Function.Bijective x)
    (str : SeifStrangerInv h t x)
    (hd_gt : seifDRoot h t < d) (hd_lt : d < h) (hbP : bP < 2 ^ (d - 1))
    (hsP_pos : 0 < seifBagSize h t (d - 1)) :
    let M := (2 * bP + 1) * 2 ^ (h - d)
    let rP := seifBagSize h t (d - 1) / 2
    ((seifWires h t (d - 1) bP).countP (fun w => decide (M ≤ (x w).1)) : ℝ) - (rP : ℝ) ≤
      (2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d ∧
    ((seifWires h t (d - 1) bP).countP (fun w => decide ((x w).1 < M)) : ℝ) - (rP : ℝ) ≤
      (2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
  have hsP_supp := (inv.active_support (d - 1)).resolve_left (by omega)
  have hs_d_zero : seifBagSize h t d = 0 := by
    rcases inv.active_support d with h0 | ⟨_, _, hpar⟩
    · exact h0
    · omega
  have hcnt := seif_balance_counting hh hlt inv hbij hd_gt hd_lt hbP hsP_pos
  have hR := seif_balance_errRight_le hh hlt inv str hd_gt hd_lt hbP hs_d_zero
  have hL := seif_balance_errLeft_le hh hlt inv str hd_gt hd_lt hbP hs_d_zero
  dsimp only at hcnt hR hL ⊢
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_1507_03819
