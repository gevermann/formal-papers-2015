module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_ccc_2015_264.ValBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bucketing Analysis and Concentration of `Ã(y)` (Propositions 2.14 & 2.8)

Formalizes Proposition 2.14 (`prop_2_14_m`, `prop_2_14`) and Proposition 2.8 (`prop_2_8_eta`,
`prop_2_8`) from Sections 2.3 and 2.4.2 of "Adaptivity Helps for Testing Juntas".
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

/-! ### 4. Bucketing and Concentration of `Ã(y)` (Propositions 2.14 & 2.8) -/

/-- Number of dyadic buckets `M = ⌊((23 + c) / 24) · log₂ k⌋`. -/
def bucketM (k : ℕ) (c : ℝ) : ℕ :=
  Nat.floor (((23 + c) / 24) * Real.logb 2 k)

/-- Membership in the `m`-th bucket interval `I_m` (`I₀ = [0,1)`, `I_m = [2^{m-1},2^m)`,
`I_{M+1} = [2^M, ∞)`). -/
def inBucketInterval (M m : ℕ) (x : ℝ) : Prop :=
  if m = 0 then 0 ≤ x ∧ x < 1
  else if m ≤ M then (2 : ℝ) ^ (m - 1) ≤ x ∧ x < (2 : ℝ) ^ m
  else (2 : ℝ) ^ M ≤ x

/-- `bucket(b, m) = { j : Fin q | val(b, j) ∈ I_m }`. -/
def bucket {q : ℕ} (val : (Fin q → Bool) → Fin q → ℝ) (M m : ℕ) (b : Fin q → Bool) :
    Finset (Fin q) :=
  by classical exact Finset.univ.filter fun j ↦ inBucketInterval M m (val b j)

/-- Bucket energy `C(b, m) = ∑_{j ∈ bucket(b, m)} val(b, j)^2`. -/
def bucketEnergy {q : ℕ} (val : (Fin q → Bool) → Fin q → ℝ) (M m : ℕ) (b : Fin q → Bool) : ℝ :=
  ∑ j ∈ bucket val M m b, (val b j) ^ 2

/-- Bad set `B_m = { b | C(b, m) > k^{(23 + c)/12} }`. -/
def badSetM {q : ℕ} (val : (Fin q → Bool) → Fin q → ℝ) (k : ℕ) (c : ℝ) (M m : ℕ) :
    Finset (Fin q → Bool) :=
  by classical exact Finset.univ.filter fun b ↦ (k : ℝ) ^ ((23 + c) / 12) < bucketEnergy val M m b

/-- Total bad set `B = ⋃_{m ≤ M+1} B_m`. -/
def badSet {q : ℕ} (val : (Fin q → Bool) → Fin q → ℝ) (k : ℕ) (c : ℝ) (M : ℕ) :
    Finset (Fin q → Bool) :=
  (Finset.range (M + 2)).biUnion (badSetM val k c M)

private lemma exists_inBucketInterval (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ m ∈ Finset.range (M + 2), inBucketInterval M m x := by
  by_cases hM : (2 : ℝ) ^ M ≤ x
  · exact ⟨M + 1, Finset.mem_range.mpr (by omega), by simp [inBucketInterval, hM]⟩
  · push Not at hM
    by_cases hx1 : x < 1
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [inBucketInterval, hx, hx1]⟩
    · push Not at hx1
      have haux : ∀ n : ℕ, 1 ≤ x → x < (2 : ℝ) ^ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          (2 : ℝ) ^ (m - 1) ≤ x ∧ x < (2 : ℝ) ^ m := by
        intro n; induction n with
        | zero => intro h1 h2; simp at h2; linarith [h1, h2]
        | succ n ih =>
          intro h1 h2; by_cases hn : (2 : ℝ) ^ n ≤ x
          · exact ⟨n + 1, by omega, le_rfl, hn, h2⟩
          · obtain ⟨m, hm1, hmn, hlo, hhi⟩ := ih h1 (lt_of_not_ge hn)
            exact ⟨m, hm1, Nat.le_succ_of_le hmn, hlo, hhi⟩
      obtain ⟨m, hm1, hmM, hlo, hhi⟩ := haux M hx1 hM
      exact ⟨m, Finset.mem_range.mpr (by omega),
        by simp [inBucketInterval, show m ≠ 0 by omega, hmM, hlo, hhi]⟩

/-- **Proposition 2.14 (single bucket)**: `Pr[b ∈ B_m] ≤ 4 * k ^ ((c - 1) / 12)`. -/
theorem prop_2_14_m {k q : ℕ} {p : I} {c ν : ℝ}
    (hk2 : 2 ≤ k) (hc0 : 0 ≤ c) (hc1 : c < 1) (_hν0 : 0 ≤ ν)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (U : Finset (Fin (k + 1))) (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v)
    (hE : ∀ i ∈ U, ((iEdges v i).card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c)
    (hprec : ∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k)
    (hq_bound : (q : ℝ) * (2 * Real.logb 2 k) ≤ (k : ℝ) ^ ((7 - c) / 6))
    (hlogk : 1 / Real.logb 2 k ≤ (1 - c) / 48)
    (hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2))
    (hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * 0.31))
    (hαν_lo : 0.3 * Real.logb 2 k ≤ (0.31 - ν) * Real.logb 2 k - 1)
    (hp_ν : (p : ℝ)⁻¹ * (1 - (p : ℝ)) ^ (-(Real.logb 2 k / (p : ℝ) ^ c)) ≤ (k : ℝ) ^ ν)
    (m : ℕ) (hm : m ≤ bucketM k c + 1) :
    (∑ b : Fin q → Bool,
      if b ∈ badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤ 4 * (k : ℝ) ^ ((c - 1) / 12) := by
  classical
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_ge1 : 1 ≤ Real.logb 2 k := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
  have hq_le : (q : ℝ) ≤ (k : ℝ) ^ ((7 - c) / 6) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith)) hq_bound
  by_cases hm_small : (m : ℝ) ≤ 0.31 * Real.logb 2 k
  · have hM_pos : 0.31 * Real.logb 2 k < ((23 + c) / 24) * Real.logb 2 k :=
      mul_lt_mul_of_pos_right (by linarith) (lt_of_lt_of_le zero_lt_one hlogk_ge1)
    have hbad_empty : badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro b hb; rw [badSetM, Finset.mem_filter] at hb
      have hC_le : bucketEnergy (fun b j ↦ valMax p U v j b) (bucketM k c) m b ≤
          (k : ℝ) ^ ((23 + c) / 12) := by
        by_cases hm0 : m = 0
        · calc _ ≤ ∑ _j ∈ bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b, (1 : ℝ) :=
                  Finset.sum_le_sum fun j hj ↦ by
                    have hj' := (Finset.mem_filter.mp hj).2
                    simp only [inBucketInterval, hm0, ↓reduceIte] at hj'; nlinarith [hj'.1, hj'.2]
            _ ≤ (q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin q)
            _ ≤ (k : ℝ) ^ ((7 - c) / 6) := hq_le
            _ ≤ (k : ℝ) ^ ((23 + c) / 12) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        · have hmM : m ≤ bucketM k c := Nat.le_floor (le_trans hm_small hM_pos.le)
          have h2m_le : (2 : ℝ) ^ (2 * m) ≤ (k : ℝ) ^ (0.62 : ℝ) := by
            rw [← Real.rpow_natCast, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring,
              ← two_rpow_mul_logb hk_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by nlinarith [show (0 : ℝ) < Real.logb 2 k from by linarith])
          calc _ ≤ ∑ _j ∈ bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b,
                    (2 : ℝ) ^ (2 * m) := Finset.sum_le_sum fun j hj ↦ by
                  have hj' := (Finset.mem_filter.mp hj).2
                  simp only [inBucketInterval, hm0, hmM, ↓reduceIte] at hj'
                  have hj2 := pow_le_pow_left₀ (valMax_nonneg p U v j b) hj'.2.le 2
                  rwa [← pow_mul, mul_comm m 2] at hj2
            _ ≤ (q : ℝ) * (2 : ℝ) ^ (2 * m) := by
                rw [Finset.sum_const,
                  nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin q)
            _ ≤ (k : ℝ) ^ ((7 - c) / 6) * (k : ℝ) ^ (0.62 : ℝ) :=
                mul_le_mul hq_le h2m_le (by positivity) (by positivity)
            _ = (k : ℝ) ^ ((7 - c) / 6 + 0.62) := (Real.rpow_add hk_pos _ _).symm
            _ ≤ (k : ℝ) ^ ((23 + c) / 12) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      linarith [hb.2]
    rw [hbad_empty]; simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero]; positivity
  · push Not at hm_small
    have hm_pos : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero] at hm_small
      linarith
    let α : ℝ := (m : ℝ) / Real.logb 2 k
    have hα_lo : 0.31 < α := (lt_div_iff₀ (by linarith)).mpr hm_small
    have hα_hi : α ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hfl := Nat.floor_le (by positivity : 0 ≤ ((23 + c) / 24) * Real.logb 2 k)
      have hmb : (m : ℝ) ≤ (bucketM k c : ℝ) + 1 := by exact_mod_cast hm
      dsimp only [bucketM] at hmb
      have h1_le : 1 ≤ ((1 - c) / 48) * Real.logb 2 k := (div_le_iff₀ (by linarith)).mp hlogk
      linarith
    have hp_k_α := hp_k.trans (Real.rpow_le_rpow_of_exponent_le hk1
      (mul_le_mul_of_nonneg_left hα_lo.le (by linarith)))
    have hαν_α : 0.3 * Real.logb 2 k ≤ (α - ν) * Real.logb 2 k - 1 :=
      hαν_lo.trans (by nlinarith [show 0 ≤ Real.logb 2 k from by linarith])
    let N : (Fin q → Bool) → ℝ := fun b ↦
      ((Finset.univ.filter fun j : Fin q ↦ (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b).card : ℝ)
    have hN_ge : ∀ b ∈ badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m,
        (k : ℝ) ^ ((23 + c) / 12 - 2 * α) ≤ N b := fun b hb ↦ by
      rw [badSetM, Finset.mem_filter] at hb
      have hbucket_sub : bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b ⊆
          Finset.univ.filter fun j : Fin q ↦ (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b := by
        intro j hj; rw [bucket, Finset.mem_filter] at hj; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h2m1 : (2 : ℝ) ^ (m - 1) = (1 / 2 : ℝ) * (k : ℝ) ^ α := by
          rw [← Real.rpow_natCast, Nat.cast_sub hm_pos, Nat.cast_one,
            show (m : ℝ) - 1 = -1 + α * Real.logb 2 k by
              dsimp only [α]; field_simp [show Real.logb 2 k ≠ 0 by linarith]; ring,
            Real.rpow_add (by norm_num), two_rpow_mul_logb hk_pos]; norm_num
        simp only [inBucketInterval, show m ≠ 0 by omega, ↓reduceIte] at hj
        split_ifs at hj
        · exact h2m1 ▸ hj.2.1
        · have hm_eq : m - 1 = bucketM k c := by omega
          rw [← h2m1, hm_eq]; exact hj.2
      have hcard_ge : (k : ℝ) ^ ((23 + c) / 12 - 2 * α) ≤
          ((bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b).card : ℝ) := by
        by_cases hmM : m ≤ bucketM k c
        · have h2m : (2 : ℝ) ^ (2 * m) = (k : ℝ) ^ (2 * α) := by
            rw [← Real.rpow_natCast, show ((2 * m : ℕ) : ℝ) = 2 * (α * Real.logb 2 k) by
              dsimp only [α]; push_cast; field_simp [show Real.logb 2 k ≠ 0 by linarith],
              ← mul_assoc, two_rpow_mul_logb hk_pos]
          have hC_le : bucketEnergy (fun b j ↦ valMax p U v j b) (bucketM k c) m b ≤
              ((bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b).card : ℝ) *
                (2 : ℝ) ^ (2 * m) := by
            calc _ ≤ ∑ _j ∈ bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b,
                    (2 : ℝ) ^ (2 * m) := Finset.sum_le_sum fun j hj ↦ by
                  have hj' := (Finset.mem_filter.mp hj).2
                  simp only [inBucketInterval, show m ≠ 0 by omega, hmM, ↓reduceIte] at hj'
                  have hj2 := pow_le_pow_left₀ (valMax_nonneg p U v j b) hj'.2.le 2
                  rwa [← pow_mul, mul_comm m 2] at hj2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hlt := hb.2.trans_le hC_le
          rw [h2m, ← div_lt_iff₀ (by positivity), ← Real.rpow_sub hk_pos] at hlt; exact hlt.le
        · have hm_eq : m = bucketM k c + 1 := by omega
          have hexp_neg : (23 + c) / 12 - 2 * α ≤ 0 := by
            have hfl : ((23 + c) / 24) * Real.logb 2 k < (m : ℝ) := by
              rw [hm_eq]; dsimp only [bucketM]; push_cast
              exact Nat.lt_floor_add_one (((23 + c) / 24) * Real.logb 2 k)
            have : (23 + c) / 24 < α := (lt_div_iff₀ (by linarith)).mpr hfl; linarith
          have hne : (bucket (fun b j ↦ valMax p U v j b) (bucketM k c) m b).Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : bucketEnergy (fun b j ↦ valMax p U v j b) (bucketM k c) m b = 0 := by
              simp [bucketEnergy, hempty]
            linarith [hb.2, show (0 : ℝ) < (k : ℝ) ^ ((23 + c) / 12) by positivity]
          exact (Real.rpow_le_one_of_one_le_of_nonpos hk1 hexp_neg).trans
            (by exact_mod_cast hne.card_pos)
      dsimp only [N]; exact hcard_ge.trans (by exact_mod_cast Finset.card_le_card hbucket_sub)
    have hmarkov : (∑ b : Fin q → Bool,
          if b ∈ badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤
        (k : ℝ) ^ (-((23 + c) / 12 - 2 * α)) *
          ∑ b : Fin q → Bool, (productCoinPMF (fun _ ↦ p) b).toReal * N b := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs with hb
      · have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (-((23 + c) / 12 - 2 * α)) * N b := by
          rw [Real.rpow_neg hk_pos.le, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
          exact hN_ge b hb
        calc _ = (productCoinPMF (fun _ ↦ p) b).toReal * 1 := (mul_one _).symm
          _ ≤ (productCoinPMF (fun _ ↦ p) b).toReal *
                ((k : ℝ) ^ (-((23 + c) / 12 - 2 * α)) * N b) :=
              mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
          _ = _ := by ring
      · exact mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    have hEN : (∑ b : Fin q → Bool, (productCoinPMF (fun _ ↦ p) b).toReal * N b) =
        ∑ j : Fin q, ∑ b : Fin q → Bool,
          if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0 := by
      have hN_sum : ∀ b : Fin q → Bool, N b = ∑ j : Fin q,
          if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b then (1 : ℝ) else 0 := fun b ↦ by
        dsimp only [N]; rw [Finset.card_filter, Nat.cast_sum]; simp
      simp_rw [hN_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    have hj_bound : ∀ j : Fin q, (∑ b : Fin q → Bool,
          if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤
        (2 * Real.logb 2 k) * (4 * (k : ℝ) ^ (-((4 - c) / 3) * α)) := fun j ↦ by
      have hfold_exists : ∀ (s : Finset (Fin (k + 1))) (b : Fin q → Bool),
          0 < (1 / 2 : ℝ) * (k : ℝ) ^ α →
          (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ s.fold max (0 : ℝ)
            (fun i ↦ max (valProd p v i j b) (valProd p v i j (flipCoord b j))) →
          ∃ i ∈ s, (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b := by
        intro s b hpos hs; induction s using Finset.induction_on with
        | empty => simp at hs; linarith
        | @insert a s ha ih =>
          rw [Finset.fold_insert ha] at hs
          rcases le_max_iff.mp hs with ha_le | hs_le
          · refine ⟨a, Finset.mem_insert_self a s, ha_le.trans (max_le ?_ ?_)⟩
            · exact valProd_le_valProdStrict p hp0 hp1 v hv a j b
            · rw [← valProdStrict_flipCoord p v a j b]
              exact valProd_le_valProdStrict p hp0 hp1 v hv a j (flipCoord b j)
          · obtain ⟨i, hi, his⟩ := ih hs_le; exact ⟨i, Finset.mem_insert_of_mem hi, his⟩
      have hle_sum : ∀ b : Fin q → Bool,
          (if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤
          ∑ i ∈ precedingDirs U v j,
            if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b then
              (productCoinPMF (fun _ ↦ p) b).toReal else 0 := fun b ↦ by
        by_cases hb : (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ valMax p U v j b
        · obtain ⟨i, hi, hib⟩ := hfold_exists (precedingDirs U v j) b (by positivity) hb
          simp only [hb, ↓reduceIte]
          have hle := Finset.single_le_sum (f := fun i' ↦ if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤
            (p : ℝ)⁻¹ * valProdStrict p v i' j b then (productCoinPMF (fun _ ↦ p) b).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hi
          rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hib))] at hle
        · simp only [hb, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      calc _ ≤ ∑ i ∈ precedingDirs U v j, ∑ b : Fin q → Bool,
              if (1 / 2 : ℝ) * (k : ℝ) ^ α ≤ (p : ℝ)⁻¹ * valProdStrict p v i j b then
                (productCoinPMF (fun _ ↦ p) b).toReal else 0 := by
            rw [← Finset.sum_comm]; exact Finset.sum_le_sum fun b _ ↦ hle_sum b
        _ ≤ ∑ _i ∈ precedingDirs U v j, 4 * (k : ℝ) ^ (-((4 - c) / 3) * α) :=
            Finset.sum_le_sum fun i hi ↦ valProdStrict_tail_le hk2 hc0 hp0 hp1 v hv i
              (hE i (Finset.mem_filter.mp hi).1) hp_log hp_k_α hαν_α hp_ν j
        _ ≤ (2 * Real.logb 2 k) * (4 * (k : ℝ) ^ (-((4 - c) / 3) * α)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hprec j).le (by positivity)
    calc _ ≤ (k : ℝ) ^ (-((23 + c) / 12 - 2 * α)) *
            ((q : ℝ) * ((2 * Real.logb 2 k) * (4 * (k : ℝ) ^ (-((4 - c) / 3) * α)))) := by
          refine hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [hEN]
          calc _ ≤ ∑ _j : Fin q, (2 * Real.logb 2 k) * (4 * (k : ℝ) ^ (-((4 - c) / 3) * α)) :=
                Finset.sum_le_sum fun j _ ↦ hj_bound j
            _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ (-((23 + c) / 12 - 2 * α)) *
            (4 * (k : ℝ) ^ ((7 - c) / 6) * (k : ℝ) ^ (-((4 - c) / 3) * α)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ = 4 * ((q : ℝ) * (2 * Real.logb 2 k)) * (k : ℝ) ^ (-((4 - c) / 3) * α) := by ring
            _ ≤ 4 * (k : ℝ) ^ ((7 - c) / 6) * (k : ℝ) ^ (-((4 - c) / 3) * α) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hq_bound (by norm_num)) (by positivity)
      _ = 4 * (k : ℝ) ^ (-((23 + c) / 12 - 2 * α) + (7 - c) / 6 + (-((4 - c) / 3) * α)) := by
          rw [← mul_assoc, mul_comm ((k : ℝ) ^ _), mul_assoc 4, ← Real.rpow_add hk_pos,
            mul_assoc 4, ← Real.rpow_add hk_pos]; ring_nf
      _ ≤ 4 * (k : ℝ) ^ ((c - 1) / 12) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 ?_) (by norm_num)
          have hlin : -((23 + c) / 12 - 2 * α) + (7 - c) / 6 + (-((4 - c) / 3) * α) =
              (-9 - 3 * c) / 12 + ((2 + c) / 3) * α := by ring
          rw [hlin]; nlinarith [show 0 ≤ (2 + c) / 3 from by linarith, hα_hi]

/-- **Proposition 2.14 (union bound)**: `Pr[b ∈ B] ≤ (M + 2) * 4 * k ^ ((c - 1) / 12)`. -/
theorem prop_2_14 {k q : ℕ} {p : I} {c ν : ℝ}
    (hk2 : 2 ≤ k) (hc0 : 0 ≤ c) (hc1 : c < 1) (hν0 : 0 ≤ ν)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (U : Finset (Fin (k + 1))) (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v)
    (hE : ∀ i ∈ U, ((iEdges v i).card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c)
    (hprec : ∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k)
    (hq_bound : (q : ℝ) * (2 * Real.logb 2 k) ≤ (k : ℝ) ^ ((7 - c) / 6))
    (hlogk : 1 / Real.logb 2 k ≤ (1 - c) / 48)
    (hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2))
    (hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * 0.31))
    (hαν_lo : 0.3 * Real.logb 2 k ≤ (0.31 - ν) * Real.logb 2 k - 1)
    (hp_ν : (p : ℝ)⁻¹ * (1 - (p : ℝ)) ^ (-(Real.logb 2 k / (p : ℝ) ^ c)) ≤ (k : ℝ) ^ ν) :
    (∑ b : Fin q → Bool,
      if b ∈ badSet (fun b j ↦ valMax p U v j b) k c (bucketM k c) then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤
      ((bucketM k c : ℝ) + 2) * (4 * (k : ℝ) ^ ((c - 1) / 12)) := by
  classical
  have hsub : ∀ b : Fin q → Bool,
      (if b ∈ badSet (fun b j ↦ valMax p U v j b) k c (bucketM k c) then
        (productCoinPMF (fun _ ↦ p) b).toReal else 0) ≤
      ∑ m ∈ Finset.range (bucketM k c + 2),
        if b ∈ badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m then
          (productCoinPMF (fun _ ↦ p) b).toReal else 0 := fun b ↦ by
    by_cases hb : b ∈ badSet (fun b j ↦ valMax p U v j b) k c (bucketM k c)
    · have hb' := hb; rw [badSet, Finset.mem_biUnion] at hb'
      obtain ⟨m, hm, hbm⟩ := hb'
      simp only [hb, ↓reduceIte]
      have hle := Finset.single_le_sum (f := fun m' ↦ if b ∈ badSetM (fun b j ↦ valMax p U v j b)
        k c (bucketM k c) m' then (productCoinPMF (fun _ ↦ p) b).toReal else 0)
        (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hm
      rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbm))] at hle
    · simp only [hb, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc _ ≤ ∑ m ∈ Finset.range (bucketM k c + 2), ∑ b : Fin q → Bool,
          if b ∈ badSetM (fun b j ↦ valMax p U v j b) k c (bucketM k c) m then
            (productCoinPMF (fun _ ↦ p) b).toReal else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_le_sum fun b _ ↦ hsub b
    _ ≤ ∑ _m ∈ Finset.range (bucketM k c + 2), 4 * (k : ℝ) ^ ((c - 1) / 12) :=
        Finset.sum_le_sum fun m hm ↦ prop_2_14_m hk2 hc0 hc1 hν0 hp0 hp1 U v hv hE hprec
          hq_bound hlogk hp_log hp_k hαν_lo hp_ν m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    _ = ((bucketM k c : ℝ) + 2) * (4 * (k : ℝ) ^ ((c - 1) / 12)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma tildeAModel_expect_eq_one {n q : ℕ} (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (U : Finset (Fin n)) (hU : U.Nonempty)
    (v : Fin q → (Fin n → Bool)) (hv : Function.Injective v) :
    (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * tildeAModel p U v z) = 1 := by
  simp_rw [tildeAModel_eq, mul_left_comm _ (1 / (U.card : ℝ)), ← Finset.mul_sum]
  have hswap : (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal *
      ∑ i ∈ U, monoBiasSummand p v i z) =
      ∑ i ∈ U, ∑ z : Fin q → Bool,
        (productCoinPMF (fun _ ↦ p) z).toReal * monoBiasSummand p v i z := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ i ∈ U,
      (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * monoBiasSummand p v i z) = 1 :=
    fun i _ ↦ by
      simp_rw [monoBiasSummand_eq_prod]
      rw [sum_product_disjoint_edges (fun _ ↦ p) (iEdges v i)
        (fun e₁ h1 e₂ h2 hne ↦ iEdges_disjoint hv h1 h2 hne)
        (fun e he ↦ (Finset.mem_filter.mp he).2.1) (fun e z ↦ edgeFactor p e z)
        (fun e _ z₁ z₂ h1 h2 ↦ by simp [edgeFactor_eq, h1, h2])]
      exact Finset.prod_eq_one fun e he ↦
        expect_edgeFactor p hp0 hp1 e (ne_of_lt (Finset.mem_filter.mp he).2.1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel
    (Nat.cast_ne_zero.mpr hU.card_pos.ne')]

private lemma prop_2_8_of_bad_bound {k q : ℕ} {p : I} {c η : ℝ}
    (hη0 : 0 < η) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    (U : Finset (Fin (k + 1))) (hU : U.Nonempty) (hU_card : 0.9 * k ≤ (U.card : ℝ))
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v)
    (hprec : ∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k)
    (hk_pos : (0 : ℝ) < k) (hlogk_nn : 0 ≤ Real.logb 2 k)
    (hΔ_small : 2 * Real.exp (-2 * η ^ 2 /
      ((2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((bucketM k c : ℝ) + 2) *
        (k : ℝ) ^ ((23 + c) / 12))) ≤ η / 2)
    (hB_prob : 2 * (∑ b ∈ badSet (fun b j ↦ valMax p U v j b) k c (bucketM k c),
      (productCoinPMF (fun _ ↦ p) b).toReal) ≤ η / 2)
    (f : (Fin q → Bool) → ℝ) (hf : ∀ y, f y = tildeAModel p U v y) :
    1 - η ≤ ∑ y : Fin q → Bool,
      if f y ∈ Set.Icc (1 - η) (1 + η) then (productCoinPMF (fun _ ↦ p) y).toReal else 0 := by
  classical
  let M := bucketM k c
  let B := badSet (fun b j ↦ valMax p U v j b) k c M
  let Δ : ℝ := (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((M : ℝ) + 2) * (k : ℝ) ^ ((23 + c) / 12)
  have hbd : ∀ b ∉ B, ∑ j : Fin q, (suffixDiff (fun _ ↦ p) f j b) ^ 2 ≤ Δ := fun b hb ↦ by
    have h1 : ∀ j : Fin q, (suffixDiff (fun _ ↦ p) f j b) ^ 2 ≤
        (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * (valMax p U v j b) ^ 2 := fun j ↦ by
      have hd := diff_le_valProd p hp0 (by linarith) U hU v hv hprec f hf j b
      have hdiv : 2 * Real.logb 2 k / (U.card : ℝ) ≤ 2 * Real.logb 2 k / (0.9 * k) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hU_card
      simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
        (hd.trans (mul_le_mul_of_nonneg_right hdiv (valMax_nonneg p U v j b))) 2
    have hpart : (∑ j : Fin q, (valMax p U v j b) ^ 2) ≤
        ∑ m ∈ Finset.range (M + 2), bucketEnergy (fun b j ↦ valMax p U v j b) M m b := by
      have hpart1 : (∑ j : Fin q, (valMax p U v j b) ^ 2) ≤
          ∑ j : Fin q, ∑ m ∈ Finset.range (M + 2),
            if inBucketInterval M m (valMax p U v j b) then (valMax p U v j b) ^ 2 else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨m, hm, hbm⟩ := exists_inBucketInterval M (valMax_nonneg p U v j b)
        have hle := Finset.single_le_sum (f := fun m' ↦ if inBucketInterval M m'
          (valMax p U v j b) then (valMax p U v j b) ^ 2 else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hm
        rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hbm))] at hle
      refine hpart1.trans_eq ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [bucketEnergy, bucket, Finset.sum_filter]
    have hB_le : ∑ m ∈ Finset.range (M + 2), bucketEnergy (fun b j ↦ valMax p U v j b) M m b ≤
        ((M : ℝ) + 2) * (k : ℝ) ^ ((23 + c) / 12) := by
      calc _ ≤ ∑ _m ∈ Finset.range (M + 2), (k : ℝ) ^ ((23 + c) / 12) :=
            Finset.sum_le_sum fun m hm ↦ by
              by_contra hgt; push Not at hgt
              exact hb (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hgt⟩⟩)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    calc _ ≤ ∑ j : Fin q, (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * (valMax p U v j b) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ∑ j : Fin q, (valMax p U v j b) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * (((M : ℝ) + 2) * (k : ℝ) ^ ((23 + c) / 12)) :=
          mul_le_mul_of_nonneg_left (hpart.trans hB_le) (sq_nonneg _)
      _ = Δ := by ring
  have hmean : (∑ z : Fin q → Bool, (productCoinPMF (fun _ ↦ p) z).toReal * f z) = 1 := by
    simp_rw [hf]; exact tildeAModel_expect_eq_one p hp0 (by linarith) U hU v hv
  have htail := thm_2_9 (fun _ ↦ p) f B (by positivity : 0 ≤ Δ) hη0.le hbd
  rw [hmean] at htail; dsimp only [B, M, Δ] at htail
  have htot : (∑ y : Fin q → Bool, (productCoinPMF (fun _ ↦ p) y).toReal) = 1 :=
    sum_productCoinPMF_toReal (fun _ ↦ p)
  have hcongr : (∑ y : Fin q → Bool,
      ((if f y ∈ Set.Icc (1 - η) (1 + η) then (productCoinPMF (fun _ ↦ p) y).toReal else 0) +
        if η < |f y - 1| then (productCoinPMF (fun _ ↦ p) y).toReal else 0)) =
      ∑ y : Fin q → Bool, (productCoinPMF (fun _ ↦ p) y).toReal := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : f y ∈ Set.Icc (1 - η) (1 + η)
    · have hnot : ¬(η < |f y - 1|) := by
        rw [not_lt, abs_sub_le_iff]; constructor <;> linarith [hy.1, hy.2]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), add_zero]
    · have hgt : η < |f y - 1| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rw [lt_abs]; rcases hy with h | h <;> [right; left] <;> linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt)), zero_add]
  rw [Finset.sum_add_distrib] at hcongr
  rw [← hcongr] at htot
  linarith [htail, hΔ_small, hB_prob]

private lemma log_le_rpow_div (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ a / a := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) a)
  rw [Real.log_rpow (by linarith)] at h1; rw [le_div_iff₀ ha]; linarith

private lemma exists_nat_rpow_logb_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (m : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * (Real.logb 2 k) ^ m ≤ (k : ℝ) ^ a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a' : ℝ := a / (m + 1 : ℕ); have ha' : 0 < a' := div_pos ha (by positivity)
  let B : ℝ := max 1 ((C / (a' * Real.log 2) ^ m) ^ (1 / a'))
  refine ⟨Nat.ceil (max 2 B), fun k hk ↦ ?_⟩
  have hk_r : max 2 B ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk1 : (1 : ℝ) ≤ k := by linarith [(le_max_left 2 B).trans hk_r]
  have hlog_le : Real.logb 2 k ≤ (k : ℝ) ^ a' / (a' * Real.log 2) := by
    rw [Real.logb,
      ← div_div]; exact div_le_div_of_nonneg_right (log_le_rpow_div a' ha' hk1) hlog2.le
  have hk_a' : C / (a' * Real.log 2) ^ m ≤ (k : ℝ) ^ a' := by
    have h := Real.rpow_le_rpow (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hk_r)) ha'.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ha'.ne', Real.rpow_one] at h
  calc C * (Real.logb 2 k) ^ m
      ≤ C * ((k : ℝ) ^ a' / (a' * Real.log 2)) ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hk1) hlog2.le) hlog_le m) hC
    _ = (C / (a' * Real.log 2) ^ m) * ((k : ℝ) ^ a') ^ m := by rw [div_pow]; ring
    _ ≤ (k : ℝ) ^ a' * ((k : ℝ) ^ a') ^ m := mul_le_mul_of_nonneg_right hk_a' (by positivity)
    _ = (k : ℝ) ^ a := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ a') m, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 1; dsimp only [a']; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring

/-- **Proposition 2.8 (general `η`)**: For any `0 ≤ c < 1` and `0 < η`, there exist `K₀`, `p₀`,
`δ > 0` such that for all `k ≥ K₀` and `k^{-δ} ≤ ε ≤ p₀`, `Ã(y) ∈ [1 - η, 1 + η]` with
probability at least `1 - η`. -/
theorem prop_2_8_eta {c η : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hη0 : 0 < η) :
    ∃ (K₀ : ℕ) (p₀ δ : ℝ), 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ 0 < δ ∧
      ∀ {k q : ℕ} {p : I}, K₀ ≤ k → (k : ℝ) ^ (-δ) ≤ (p : ℝ) → (p : ℝ) ≤ p₀ →
        ∀ (U : Finset (Fin (k + 1))), U.Nonempty → 0.9 * k ≤ (U.card : ℝ) →
        ∀ (v : Fin q → (Fin (k + 1) → Bool)), Function.Injective v →
        (∀ i ∈ U, ((iEdges v i).card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c) →
        (∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k) →
        (q : ℝ) * (2 * Real.logb 2 k) ≤ (k : ℝ) ^ ((7 - c) / 6) →
        ∀ (f : (Fin q → Bool) → ℝ), (∀ y, f y = tildeAModel p U v y) →
        1 - η ≤ ∑ y : Fin q → Bool,
          if f y ∈ Set.Icc (1 - η) (1 + η) then (productCoinPMF (fun _ ↦ p) y).toReal else 0 := by
  let ν : ℝ := min ((1 - c) / 60) 0.005
  have hν_pos : 0 < ν := lt_min (by linarith) (by norm_num)
  let δ : ℝ := min (ν / 2) ((1 - c) / (20 * (1 + c)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (sub_pos.mpr hc1) (by linarith))
  let a : ℝ := (1 - c) / 4
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hc1) (by norm_num)
  let C₁ : ℝ := (Real.exp 1 / 0.3) / (a * Real.log 2)
  have hC₁_pos : 0 < C₁ := div_pos (by positivity) (mul_pos ha_pos (Real.log_pos (by norm_num)))
  let p₀ : ℝ := min (1 / 2) (min ((ν * Real.log 2 / 4) ^ (1 / (1 - c))) (C₁ ^ (-1 / a)))
  have hp₀_pos : 0 < p₀ := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos
      (mul_pos (mul_pos hν_pos (Real.log_pos (by norm_num))) (by norm_num)) _)
      (Real.rpow_pos_of_pos hC₁_pos _))
  let e1 : ℝ := (1 - c) / 24
  have he1_pos : 0 < e1 := div_pos (sub_pos.mpr hc1) (by norm_num)
  let K₁ : ℕ := max 2 (max (Nat.ceil (Real.exp (200 * Real.log 2)))
    (Nat.ceil (Real.exp ((48 / (1 - c)) * Real.log 2))))
  obtain ⟨KΔ, hKΔ⟩ := exists_nat_rpow_logb_le (a := e1)
    (C := (2 / 0.9) ^ 2 * max 1 (Real.log (4 / η) + 1) / η ^ 2) he1_pos (by positivity) 3
  obtain ⟨KB, hKB⟩ := exists_nat_rpow_logb_le (a := e1) (C := 32 / η) he1_pos (by positivity) 1
  refine ⟨max K₁ (max KΔ KB), p₀, δ, hp₀_pos, min_le_left _ _, hδ_pos, ?_⟩
  intro k q p hk hk_lo hp_hi U hU hU_card v hv hE hprec hq_bound f hf
  have hk_K₁ : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk_K₁
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk2
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) hk_lo
  have hp1 : (p : ℝ) ≤ 1 / 2 := hp_hi.trans (min_le_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_200 : 200 ≤ Real.logb 2 k := by
    have hexp : Real.exp (200 * Real.log 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hk_K₁))
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    calc 200 * Real.log 2 = Real.log (Real.exp (200 * Real.log 2)) := (Real.log_exp _).symm
      _ ≤ Real.log k := Real.log_le_log (Real.exp_pos _) hexp
  have hlogk_48 : 1 / Real.logb 2 k ≤ (1 - c) / 48 := by
    have hexp : Real.exp ((48 / (1 - c)) * Real.log 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hk_K₁))
    have h48 : 48 / (1 - c) ≤ Real.logb 2 k := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      calc (48 / (1 - c)) * Real.log 2 = Real.log (Real.exp _) := (Real.log_exp _).symm
        _ ≤ Real.log k := Real.log_le_log (Real.exp_pos _) hexp
    rw [div_le_iff₀ (by linarith), mul_comm, ← div_le_iff₀ (by linarith : 0 < (1 - c) / 48)]
    simpa [one_div, div_div_eq_mul_div] using h48
  have hp_log : (Real.exp 1 / 0.3) * Real.logb 2 (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-(1 - c) / 2) := by
    have hp_inv_ge : C₁ ^ (1 / a) ≤ (p : ℝ)⁻¹ := by
      have := inv_anti₀ hp0 (hp_hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [← Real.rpow_neg hC₁_pos.le, neg_div, neg_neg, one_div, inv_eq_one_div] at this
    have hp_a : C₁ ≤ (p : ℝ)⁻¹ ^ a := by
      have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos hC₁_pos _).le hp_inv_ge ha_pos.le
      rwa [← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel ha_pos.ne', Real.rpow_one] at h
    calc _ = (Real.exp 1 / 0.3) * (Real.log (p : ℝ)⁻¹ / Real.log 2) := by simp [Real.logb]
      _ ≤ (Real.exp 1 / 0.3) * (((p : ℝ)⁻¹ ^ a / a) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (log_le_rpow_div a ha_pos (one_le_inv₀ hp0 |>.mpr (by linarith))) hlog2_pos.le)
              (by positivity)
      _ = C₁ * (p : ℝ)⁻¹ ^ a := by dsimp only [C₁]; ring_nf
      _ ≤ (p : ℝ)⁻¹ ^ a * (p : ℝ)⁻¹ ^ a := mul_le_mul_of_nonneg_right hp_a (by positivity)
      _ = (p : ℝ) ^ (-(1 - c) / 2) := by
          rw [← Real.rpow_add (inv_pos.mpr hp0), Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
          congr 1; dsimp only [a]; ring
  have hp_k : (p : ℝ) ^ (-(1 + c) / 2) * (k : ℝ) ^ ((3 - c) / 2 * ν) ≤
      (k : ℝ) ^ ((1 - c) / 6 * 0.31) := by
    have h1 : (p : ℝ) ^ (-(1 + c) / 2) ≤ (k : ℝ) ^ (δ * ((1 + c) / 2)) := by
      calc _ = ((p : ℝ)⁻¹) ^ ((1 + c) / 2) := by
            rw [Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]; congr 1; ring
        _ ≤ ((k : ℝ) ^ δ) ^ ((1 + c) / 2) := Real.rpow_le_rpow (by positivity) (by
            have := inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hk_lo
            rwa [← Real.rpow_neg hk_pos.le, neg_neg] at this) (by linarith)
        _ = (k : ℝ) ^ (δ * ((1 + c) / 2)) := (Real.rpow_mul hk_pos.le _ _).symm
    have h1' : δ * ((1 + c) / 2) ≤ (1 - c) / 40 :=
      calc _ ≤ ((1 - c) / (20 * (1 + c))) * ((1 + c) / 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (1 - c) / 40 := by field_simp [show 1 + c ≠ 0 by linarith]; ring
    have h2' : (3 - c) / 2 * ν ≤ (3 / 2) * ((1 - c) / 60) :=
      mul_le_mul (by linarith) (min_le_left _ _) hν_pos.le (by linarith)
    calc _ ≤ (k : ℝ) ^ (δ * ((1 + c) / 2)) * (k : ℝ) ^ ((3 - c) / 2 * ν) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) ^ (δ * ((1 + c) / 2) + (3 - c) / 2 * ν) := (Real.rpow_add hk_pos _ _).symm
      _ ≤ (k : ℝ) ^ ((1 - c) / 6 * 0.31) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hαν_lo : 0.3 * Real.logb 2 k ≤ (0.31 - ν) * Real.logb 2 k - 1 := by
    have : ν ≤ 0.005 := min_le_right _ _; nlinarith
  have hp_ν : (p : ℝ)⁻¹ * (1 - (p : ℝ)) ^ (-(Real.logb 2 k / (p : ℝ) ^ c)) ≤ (k : ℝ) ^ ν := by
    have h1 : (p : ℝ)⁻¹ ≤ (k : ℝ) ^ (ν / 2) := by
      have h := inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hk_lo
      rw [← Real.rpow_neg hk_pos.le, neg_neg] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hk1 (min_le_left _ _))
    have h2 : (1 - (p : ℝ)) ^ (-(Real.logb 2 k / (p : ℝ) ^ c)) ≤ (k : ℝ) ^ (ν / 2) := by
      have hp_small : (p : ℝ) ^ (1 - c) ≤ ν * Real.log 2 / 4 := by
        have h := Real.rpow_le_rpow hp0.le
          (hp_hi.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith : 0 ≤ 1 - c)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 - c ≠ 0),
          Real.rpow_one] at h
      have h1mp : (1 - (p : ℝ))⁻¹ ≤ Real.exp (2 * (p : ℝ)) :=
        (by rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - (p : ℝ))]; nlinarith :
          (1 - (p : ℝ))⁻¹ ≤ 1 + 2 * (p : ℝ)).trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ))])
      have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) h1mp
        (div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hk1)
          (Real.rpow_nonneg hp0.le c))
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), ← Real.exp_mul] at hpow
      refine hpow.trans ?_
      rw [show (k : ℝ) ^ (ν / 2) = Real.exp ((ν / 2) * Real.log k) by
        rw [Real.rpow_def_of_pos hk_pos, mul_comm]]
      refine Real.exp_le_exp.mpr ?_
      rw [show 2 * (p : ℝ) * (Real.logb 2 k / (p : ℝ) ^ c) =
          (2 * (p : ℝ) ^ (1 - c) / Real.log 2) * Real.log k by
        rw [Real.logb, show (p : ℝ) ^ (1 - c) = (p : ℝ) / (p : ℝ) ^ c by
          rw [Real.rpow_sub hp0, Real.rpow_one]]; ring]
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog2_pos).mpr
        (by linarith : 2 * (p : ℝ) ^ (1 - c) ≤ ν / 2 * Real.log 2)) (Real.log_nonneg hk1)
    calc _ ≤ (k : ℝ) ^ (ν / 2) * (k : ℝ) ^ (ν / 2) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (k : ℝ) ^ ν := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hM_ub : (bucketM k c : ℝ) + 2 ≤ 2 * Real.logb 2 k := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ ((23 + c) / 24) * Real.logb 2 k)
    dsimp only [bucketM] at *; nlinarith [hlogk_200, hc1]
  have hk_e1_le1 : (k : ℝ) ^ (-e1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
  have heq_pow : (k : ℝ) ^ e1 * (k : ℝ) ^ ((c - 1) / 12) = (k : ℝ) ^ (-e1) := by
    rw [← Real.rpow_add hk_pos]; congr 1; dsimp only [e1]; ring
  have hΔ_small : 2 * Real.exp (-2 * η ^ 2 /
      ((2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((bucketM k c : ℝ) + 2) *
        (k : ℝ) ^ ((23 + c) / 12))) ≤ η / 2 := by
    by_cases hη4 : 4 ≤ η
    · have hΔp : 0 < (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((bucketM k c : ℝ) + 2) *
          (k : ℝ) ^ ((23 + c) / 12) := by positivity
      have hexp1 : Real.exp (-2 * η ^ 2 / ((2 * Real.logb 2 k / (0.9 * k)) ^ 2 *
          ((bucketM k c : ℝ) + 2) * (k : ℝ) ^ ((23 + c) / 12))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg η]) hΔp.le)
      linarith
    · push Not at hη4
      have hlog4_pos : 0 < Real.log (4 / η) := Real.log_pos ((one_lt_div hη0).mpr hη4)
      have hC_ge : (2 / 0.9) ^ 2 * Real.log (4 / η) / η ^ 2 ≤
          (2 / 0.9) ^ 2 * max 1 (Real.log (4 / η) + 1) / η ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_trans (by linarith) (le_max_right _ _)) (by positivity)) (by positivity)
      have hkΔ' := (mul_le_mul_of_nonneg_right hC_ge (by positivity)).trans
        (hKΔ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)))
      have hΔp : 0 < (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((bucketM k c : ℝ) + 2) *
          (k : ℝ) ^ ((23 + c) / 12) := by positivity
      have hkr : (k : ℝ) ^ ((23 + c) / 12) / (k : ℝ) ^ 2 = (k : ℝ) ^ ((c - 1) / 12) := by
        rw [← Real.rpow_natCast k 2, ← Real.rpow_sub hk_pos]; congr 1; ring
      have hΔ_le : (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * ((bucketM k c : ℝ) + 2) *
          (k : ℝ) ^ ((23 + c) / 12) ≤ 2 * η ^ 2 / Real.log (4 / η) :=
        calc _ ≤ (2 * Real.logb 2 k / (0.9 * k)) ^ 2 * (2 * Real.logb 2 k) *
                (k : ℝ) ^ ((23 + c) / 12) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub (sq_nonneg _))
                (by positivity)
          _ = 2 * (2 / 0.9) ^ 2 * (Real.logb 2 k) ^ 3 *
                ((k : ℝ) ^ ((23 + c) / 12) / (k : ℝ) ^ 2) := by ring
          _ = (2 * η ^ 2 / Real.log (4 / η)) * (((2 / 0.9) ^ 2 * Real.log (4 / η) / η ^ 2) *
                (Real.logb 2 k) ^ 3 * (k : ℝ) ^ ((c - 1) / 12)) := by
              rw [hkr]; field_simp [hη0.ne', hlog4_pos.ne']
          _ ≤ (2 * η ^ 2 / Real.log (4 / η)) * ((k : ℝ) ^ e1 * (k : ℝ) ^ ((c - 1) / 12)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkΔ' (by positivity))
                (by positivity)
          _ ≤ (2 * η ^ 2 / Real.log (4 / η)) * 1 := by
              rw [heq_pow]; exact mul_le_mul_of_nonneg_left hk_e1_le1 (by positivity)
          _ = 2 * η ^ 2 / Real.log (4 / η) := mul_one _
      have hexp_le : -2 * η ^ 2 / ((2 * Real.logb 2 k / (0.9 * k)) ^ 2 *
          ((bucketM k c : ℝ) + 2) * (k : ℝ) ^ ((23 + c) / 12)) ≤ Real.log (η / 4) := by
        rw [show Real.log (η / 4) = -Real.log (4 / η) by rw [← Real.log_inv, inv_div],
          neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hΔp]
        have := mul_le_mul_of_nonneg_left hΔ_le hlog4_pos.le
        rwa [mul_div_cancel₀ _ hlog4_pos.ne'] at this
      calc _ ≤ 2 * Real.exp (Real.log (η / 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = η / 2 := by rw [Real.exp_log (by positivity)]; ring
  have hB_prob : 2 * (∑ b ∈ badSet (fun b j ↦ valMax p U v j b) k c (bucketM k c),
      (productCoinPMF (fun _ ↦ p) b).toReal) ≤ η / 2 := by
    have hkB := hKB k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
    have hB0 := prop_2_14 hk2 hc0 hc1 hν_pos.le hp0 hp1 U v hv hE hprec
      hq_bound hlogk_48 hp_log hp_k hαν_lo hp_ν
    rw [Finset.sum_ite_mem, Finset.univ_inter] at hB0
    calc _ ≤ 2 * (((bucketM k c : ℝ) + 2) * (4 * (k : ℝ) ^ ((c - 1) / 12))) :=
          mul_le_mul_of_nonneg_left hB0 (by norm_num)
      _ ≤ 2 * ((2 * Real.logb 2 k) * (4 * (k : ℝ) ^ ((c - 1) / 12))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ub (by positivity)) (by norm_num)
      _ = (η / 2) * ((32 / η) * (Real.logb 2 k) ^ 1 * (k : ℝ) ^ ((c - 1) / 12)) := by
          field_simp [hη0.ne']; ring
      _ ≤ (η / 2) * ((k : ℝ) ^ e1 * (k : ℝ) ^ ((c - 1) / 12)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkB (by positivity)) (by positivity)
      _ ≤ (η / 2) * 1 := by rw [heq_pow]; exact mul_le_mul_of_nonneg_left hk_e1_le1 (by positivity)
      _ = η / 2 := mul_one _
  exact prop_2_8_of_bad_bound hη0 hp0 hp1 U hU hU_card v hv hprec hk_pos (by linarith)
    hΔ_small hB_prob f hf

/-- **Proposition 2.8** (`η = 0.1`): `Pr[Ã(y) ∈ [0.9, 1.1]] ≥ 0.9`. -/
theorem prop_2_8 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ (K₀ : ℕ) (p₀ δ : ℝ), 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ 0 < δ ∧
      ∀ {k q : ℕ} {p : I}, K₀ ≤ k → (k : ℝ) ^ (-δ) ≤ (p : ℝ) → (p : ℝ) ≤ p₀ →
        ∀ (U : Finset (Fin (k + 1))), U.Nonempty → 0.9 * k ≤ (U.card : ℝ) →
        ∀ (v : Fin q → (Fin (k + 1) → Bool)), Function.Injective v →
        (∀ i ∈ U, ((iEdges v i).card : ℝ) ≤ Real.logb 2 k / (p : ℝ) ^ c) →
        (∀ j : Fin q, ((precedingDirs U v j).card : ℝ) < 2 * Real.logb 2 k) →
        (q : ℝ) * (2 * Real.logb 2 k) ≤ (k : ℝ) ^ ((7 - c) / 6) →
        ∀ (f : (Fin q → Bool) → ℝ), (∀ y, f y = tildeAModel p U v y) →
        0.9 ≤ ∑ y : Fin q → Bool,
          if f y ∈ Set.Icc (0.9 : ℝ) 1.1 then (productCoinPMF (fun _ ↦ p) y).toReal else 0 := by
  obtain ⟨K₀, p₀, δ, hp₀, hp_half, hδ, h⟩ := prop_2_8_eta hc0 hc1 (by norm_num : (0 : ℝ) < 0.1)
  refine ⟨K₀, p₀, δ, hp₀, hp_half, hδ, fun hk hk_lo hp_hi U hU hU_card v hv hE hprec hq_b f hf ↦ ?_⟩
  have h' := h hk hk_lo hp_hi U hU hU_card v hv hE hprec hq_b f hf
  norm_num at h' ⊢; exact h'

end Papers.lipics_ccc_2015_264
