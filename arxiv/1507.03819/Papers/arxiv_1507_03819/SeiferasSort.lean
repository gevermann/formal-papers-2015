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

public import Papers.arxiv_1507_03819.SeiferasBalance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Seiferas (2009) Sorting Network Correctness Proof

This module proves that `seiferasSortNet h : ComparatorNet (2 ^ h)` sorts every input in every
linear order (`seiferasSortNet_sorts`). For `h ≥ 6`, we maintain the Seiferas (2009) inductive
stranger-count invariant (`SeifStrangerInv h t x`):
1. Root-subtree purity: every item in any bag at `d ≥ dRoot t` is native to its `dRoot t`-ancestor.
2. Quantitative stranger bound: for every `d ≥ dRoot t`, `b < 2 ^ d`, `j ≥ 1`, the number of
   `j`-strangers in bag `(d, b)` is at most `(1 / 2048) * (1 / 640) ^ (j - 1) * seifCap h t d`.
At `t_end = seifEndTime h` (`dRoot = h - 4`), every `16`-wire subtree holds its exact native block,
so `seifEndgameNet h` and `relabelNet (seifFinalEquiv hh).symm` sort every permutation to the
identity; `sorts_of_sorts_perm` lifts this to arbitrary linear orders.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

private theorem seifStrangerInv_step {h t : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (hlt_t : seifDRoot h t < h - 4)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (hbij : Function.Bijective x)
    (str : SeifStrangerInv h t x) :
    SeifStrangerInv h (t + 1) (applyNet (seifStepNet h t) x) := by
  have hpure' := seif_pure_root_step hh hlt hlt_t hbij str
  refine ⟨hpure', ?_⟩
  have inv := seifSchedule_inv_while hh t hlt
  set x' := applyNet (seifStepNet h t) x
  intro d hd b hb j hj hdge
  -- If `d = seifDRoot h (t + 1)`, `hpure'` yields 0 strangers of every order `j ≥ 1`
  by_cases hd_eq_R' : d = seifDRoot h (t + 1)
  · have h0 : strangerCount h (t + 1) d b j x' = 0 := by
      rw [strangerCount_eq, countP_eq_zero_iff]
      intro w hw
      rw [decide_eq_false_iff_not]
      intro hst
      rw [isStranger_iff] at hst
      rcases hst with ⟨_, hne⟩
      have hpur := hpure' d hd b hb hdge w hw
      rw [← hd_eq_R', Nat.sub_self, pow_zero, Nat.div_one] at hpur
      have hdiv : (x' w).1 / 2 ^ (h - d + (j - 1)) = ((x' w).1 / 2 ^ (h - d)) / 2 ^ (j - 1) := by
        rw [pow_add, ← Nat.div_div_eq_div_mul]
      rw [hdiv, hpur] at hne
      exact hne rfl
    rw [h0, Nat.cast_zero]
    have := seifCap_pos h (t + 1) d; positivity
  have hd_gt_R' : seifDRoot h (t + 1) < d := by omega
  have hd_gt_R : seifDRoot h t < d := by
    have := seifDRoot_mono h (show t ≤ t + 1 by omega); omega
  -- If `seifWires h (t + 1) d b` is inactive, `strangerCount = 0`
  by_cases hcond : d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
  · rw [strangerCount_eq, seifWires_succ_eq, ite_eq_left hcond, ite_eq_left hd_gt_R,
      List.countP_append]
    set bP := b / 2
    have hbP : bP < 2 ^ (d - 1) := by
      have : 2 ^ d = 2 ^ (d - 1) * 2 := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      omega
    -- Children contribution: `≤ (1 / 10) * μ * δ^(j - 1) * cap(t, d)` (same proof for all `j ≥ 1`!)
    have hchildren_le :
        ((if d + 1 < h then
            let L0 := seifWires h t (d + 1) (2 * b)
            let L1 := seifWires h t (d + 1) (2 * b + 1)
            let r := seifBagSize h t (d + 1) / 2
            let f := seifFringe h t (d + 1)
            let down := seifDown h t (d + 1)
            L0.take f ++ L0.drop (r + down) ++ L1.take f ++ L1.drop (r + down)
          else []).countP (fun w => decide (isStranger h d b j (x' w))) : ℝ) ≤
        (1 / 10 : ℝ) * ((1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ (j - 1) * seifCap h t d) := by
      by_cases hd1 : d + 1 < h
      · rw [ite_eq_left hd1]
        dsimp only
        simp only [List.countP_append]
        have hfd := seifFringe_add_seifDown inv hlt_t (d := d + 1)
        have hc0_le := countP_fringes_le (seifWires h t (d + 1) (2 * b)) hfd
          (fun w => decide (isStranger h d b j (x' w)))
        have hc1_le := countP_fringes_le (seifWires h t (d + 1) (2 * b + 1)) hfd
          (fun w => decide (isStranger h d b j (x' w)))
        have hb0 : 2 * b < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hb1 : 2 * b + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hp0 : (seifWires h t (d + 1) (2 * b)).countP
            (fun w => decide (isStranger h d b j (x' w))) =
            strangerCount h t (d + 1) (2 * b) (j + 1) x := by
          dsimp only [x']
          rw [seifStepNet_bag_perm hh hlt hlt_t hd1 hb0 x
            (fun v => decide (isStranger h d b j v)), strangerCount_eq]
          congr 1; funext w
          exact decide_eq_decide.mpr
            (isStranger_child (d := d) (b := b) (c := 0) (by omega) (by omega) hj (x w)).symm
        have hp1 : (seifWires h t (d + 1) (2 * b + 1)).countP
            (fun w => decide (isStranger h d b j (x' w))) =
            strangerCount h t (d + 1) (2 * b + 1) (j + 1) x := by
          dsimp only [x']
          rw [seifStepNet_bag_perm hh hlt hlt_t hd1 hb1 x
            (fun v => decide (isStranger h d b j v)), strangerCount_eq]
          congr 1; funext w
          exact decide_eq_decide.mpr
            (isStranger_child (d := d) (b := b) (c := 1) (by omega) (by omega) hj (x w)).symm
        have hsum_nat :
            ((seifWires h t (d + 1) (2 * b)).take (seifFringe h t (d + 1))).countP
              (fun w => decide (isStranger h d b j (x' w))) +
            ((seifWires h t (d + 1) (2 * b)).drop
              (seifBagSize h t (d + 1) / 2 + seifDown h t (d + 1))).countP
              (fun w => decide (isStranger h d b j (x' w))) +
            ((seifWires h t (d + 1) (2 * b + 1)).take (seifFringe h t (d + 1))).countP
              (fun w => decide (isStranger h d b j (x' w))) +
            ((seifWires h t (d + 1) (2 * b + 1)).drop
              (seifBagSize h t (d + 1) / 2 + seifDown h t (d + 1))).countP
              (fun w => decide (isStranger h d b j (x' w))) ≤
            strangerCount h t (d + 1) (2 * b) (j + 1) x +
            strangerCount h t (d + 1) (2 * b + 1) (j + 1) x := by
          rw [← hp0, ← hp1]; omega
        have hsum_R :
            (((((seifWires h t (d + 1) (2 * b)).take (seifFringe h t (d + 1))).countP
                (fun w => decide (isStranger h d b j (x' w))) +
              ((seifWires h t (d + 1) (2 * b)).drop
                (seifBagSize h t (d + 1) / 2 + seifDown h t (d + 1))).countP
                (fun w => decide (isStranger h d b j (x' w))) +
              ((seifWires h t (d + 1) (2 * b + 1)).take (seifFringe h t (d + 1))).countP
                (fun w => decide (isStranger h d b j (x' w))) +
              ((seifWires h t (d + 1) (2 * b + 1)).drop
                (seifBagSize h t (d + 1) / 2 + seifDown h t (d + 1))).countP
                (fun w => decide (isStranger h d b j (x' w)))) : ℕ) : ℝ) ≤
            (strangerCount h t (d + 1) (2 * b) (j + 1) x : ℝ) +
            (strangerCount h t (d + 1) (2 * b + 1) (j + 1) x : ℝ) := by
          simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hsum_nat
        have hst0 := str.stranger_le (d + 1) hd1 (2 * b) hb0 (j + 1) (by omega) (by omega)
        have hst1 := str.stranger_le (d + 1) hd1 (2 * b + 1) hb1 (j + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel, seifCap_succ_d] at hst0 hst1
        have hpow_j : (1 / 640 : ℝ) ^ j = (1 / 640 : ℝ) ^ (j - 1) * (1 / 640 : ℝ) := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [hpow_j] at hst0 hst1
        linarith
      · rw [ite_eq_right hd1, List.countP_nil, Nat.cast_zero]
        have := seifCap_pos h t d; positivity
    -- Parent `P = (d - 1, bP)` is NOT root-split (if `d - 1 = dR`, then `dR' < d` and `isSp`
    -- would imply `dR' = dR + 1 < d`, i.e., `d - 1 > dR`!)
    have hnotspP : ¬(d - 1 = seifDRoot h t ∧ seifIsSplit h t (d - 1) = true) := by
      rintro ⟨heqR, hspP⟩
      have hdR'_succ : seifDRoot h (t + 1) = seifDRoot h t + 1 := by
        rw [seifDRoot_succ, ite_eq_left (heqR ▸ hspP)]
      omega
    set LP := seifWires h t (d - 1) bP
    set rP := seifBagSize h t (d - 1) / 2
    set fP := seifFringe h t (d - 1)
    set downP := seifDown h t (d - 1)
    have hfdP : fP + downP = rP := seifFringe_add_seifDown inv hlt_t (d := d - 1)
    have hlenLP : LP.length = 2 * rP := by
      rw [seifWires_length hh t hlt (d - 1) bP, ite_eq_left ⟨by omega, hbP⟩]
      have := inv.even_size (d - 1); omega
    have hcap_P : seifCap h t d = 32 * seifCap h t (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, seifCap_succ_d]
    -- Bound `< τ` or `≥ τ` in `fromParent` when `count ≤ fP`, `0 < downP`, and `dR < d - 1`
    have hparent_fringe_lt : ∀ (τ : ℕ), seifDRoot h t < d - 1 → 0 < downP →
        (LP.countP (fun w => decide ((x w).1 < τ)) : ℝ) ≤ (1 / 2048 : ℝ) * seifCap h t (d - 1) →
        ((if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
            (fun w => decide ((x' w).1 < τ)) : ℝ) ≤
          (1024 / 10 ^ 8 : ℝ) * (LP.countP (fun w => decide ((x w).1 < τ)) : ℝ) := by
      intro τ hdP_gt hdown_pos hcnt_le
      have hfp := (seifFringe_props inv hlt_t hdP_gt).2.2.2 hdown_pos
      have hfP_pos : 0 < fP := hfp.2.1
      have h2fP : 2 * fP ≤ rP := hfp.2.2.1
      have hdivP : (rP + fP - 1) / fP ≤ 1024 := hfp.2.2.2
      let bx : Fin (2 * rP) → Bool := fun i => decide (τ ≤ (x (LP[i.1]'(by omega))).1)
      have hbx_cnt : #{i : Fin (2 * rP) | bx i = false} =
          LP.countP (fun w => decide ((x w).1 < τ)) := by
        rw [countP_eq_card_fin LP hlenLP]
        congr 1; ext i; simp only [bx, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (x (LP[i.1]'(by omega))).1 < τ <;> simp [h, not_le.mpr, not_lt.mp]
      have hbx_le_f : #{i : Fin (2 * rP) | bx i = false} ≤ fP := by
        have hlt_R : (#{i : Fin (2 * rP) | bx i = false} : ℝ) < (fP : ℝ) := by
          rw [hbx_cnt]; linarith [hfp.1]
        have : #{i : Fin (2 * rP) | bx i = false} < fP := by exact_mod_cast hlt_R
        omega
      have hns := nearSeparatorNet_leftFringe_false hfP_pos h2fP bx hbx_le_f
      have hslice_le :
          (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
            (fun w => decide ((x' w).1 < τ)) ≤
          #{i : Fin (2 * rP) | fP ≤ i.1 ∧ applyNet (nearSeparatorNet rP fP) bx i = false} := by
        have hthresh := seifStepNet_bag_thresh_eval hh hlt hlt_t (by omega) hbP hnotspP x τ
        have hcast_pred : ∀ i : Fin (2 * rP),
            decide ((x' (LP[i.1]'(by omega))).1 < τ) = true ↔
              applyNet (nearSeparatorNet rP fP) bx i = false := by
          intro i
          have h1 := hthresh i
          change decide (τ ≤ (x' (LP[i.1]'(by omega))).1) =
            applyNet (nearSeparatorNet rP fP) bx i at h1
          rw [← h1]
          by_cases h : (x' (LP[i.1]'(by omega))).1 < τ <;> simp [h, not_le.mpr, not_lt.mp]
        split_ifs
        · refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => fP ≤ k)
            (fun k _ => by omega)).trans_eq ?_
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_pred]
        · refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => fP ≤ k)
            (fun k _ => by omega)).trans_eq ?_
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_pred]
      have hslice_R := (Nat.cast_le (α := ℝ)).mpr hslice_le
      have hdivR : (((rP + fP - 1) / fP : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast hdivP
      rw [hbx_cnt] at hns
      have hnn : (0 : ℝ) ≤ (LP.countP (fun w => decide ((x w).1 < τ)) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hparent_fringe_ge : ∀ (τ : ℕ), seifDRoot h t < d - 1 → 0 < downP →
        (LP.countP (fun w => decide (τ ≤ (x w).1)) : ℝ) ≤ (1 / 2048 : ℝ) * seifCap h t (d - 1) →
        ((if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
            (fun w => decide (τ ≤ (x' w).1)) : ℝ) ≤
          (1024 / 10 ^ 8 : ℝ) * (LP.countP (fun w => decide (τ ≤ (x w).1)) : ℝ) := by
      intro τ hdP_gt hdown_pos hcnt_le
      have hfp := (seifFringe_props inv hlt_t hdP_gt).2.2.2 hdown_pos
      have hfP_pos : 0 < fP := hfp.2.1
      have h2fP : 2 * fP ≤ rP := hfp.2.2.1
      have hdivP : (rP + fP - 1) / fP ≤ 1024 := hfp.2.2.2
      let bx : Fin (2 * rP) → Bool := fun i => decide (τ ≤ (x (LP[i.1]'(by omega))).1)
      have hbx_cnt : #{i : Fin (2 * rP) | bx i = true} =
          LP.countP (fun w => decide (τ ≤ (x w).1)) := by
        rw [countP_eq_card_fin LP hlenLP]
      have hbx_le_f : #{i : Fin (2 * rP) | bx i = true} ≤ fP := by
        have hlt_R : (#{i : Fin (2 * rP) | bx i = true} : ℝ) < (fP : ℝ) := by
          rw [hbx_cnt]; linarith [hfp.1]
        have : #{i : Fin (2 * rP) | bx i = true} < fP := by exact_mod_cast hlt_R
        omega
      have hns := nearSeparatorNet_rightFringe_true hfP_pos h2fP bx hbx_le_f
      have hslice_le :
          (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
            (fun w => decide (τ ≤ (x' w).1)) ≤
          #{i : Fin (2 * rP) |
              i.1 < 2 * rP - fP ∧ applyNet (nearSeparatorNet rP fP) bx i = true} := by
        have hthresh := seifStepNet_bag_thresh_eval hh hlt hlt_t (by omega) hbP hnotspP x τ
        have hcast_pred : ∀ i : Fin (2 * rP),
            decide (τ ≤ (x' (LP[i.1]'(by omega))).1) = true ↔
              applyNet (nearSeparatorNet rP fP) bx i = true := by
          intro i
          have h1 := hthresh i
          change decide (τ ≤ (x' (LP[i.1]'(by omega))).1) =
            applyNet (nearSeparatorNet rP fP) bx i at h1
          rw [h1]
        split_ifs
        · refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => k < 2 * rP - fP)
            (fun k hk => by omega)).trans_eq ?_
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_pred]
        · refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => k < 2 * rP - fP)
            (fun k hk => by omega)).trans_eq ?_
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_pred]
      have hslice_R := (Nat.cast_le (α := ℝ)).mpr hslice_le
      have hdivR : (((rP + fP - 1) / fP : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast hdivP
      rw [hbx_cnt] at hns
      have hnn : (0 : ℝ) ≤ (LP.countP (fun w => decide (τ ≤ (x w).1)) : ℝ) := Nat.cast_nonneg _
      nlinarith
    -- Now split `j ≥ 2` vs `j = 1`!
    have hparent_le :
        ((if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
            (fun w => decide (isStranger h d b j (x' w))) : ℝ) ≤
        (1 / 2 : ℝ) * ((1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ (j - 1) * seifCap h t d) := by
      by_cases hdown_pos : 0 < downP
      · by_cases hj2 : 2 ≤ j
        · -- Subcase `j ≥ 2`: every `j`-stranger of `(d, b)` is a `(j - 1)`-stranger of `P`!
          by_cases hdP_eq_R : d - 1 = seifDRoot h t
          · -- `P` is the root at time `t`, so `P` has 0 `(j - 1)`-strangers!
            have h0 :
                (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
                (fun w => decide (isStranger h d b j (x' w))) = 0 := by
              rw [countP_eq_zero_iff]; intro w hw
              have hw_inP : w ∈ LP := by
                split_ifs at hw <;> exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
              have hpur := seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hbP x
                (fun v => v.1 / 2 ^ (h - (d - 1)) = bP)
                (fun u hu => by
                  have := str.pure_root (d - 1) (by omega) bP hbP (by omega) u hu
                  rwa [← hdP_eq_R, Nat.sub_self, pow_zero, Nat.div_one] at this) w hw_inP
              rw [decide_eq_false_iff_not]; intro hst
              have hst' : isStranger h d b (j - 1 + 1) (x' w) := by
                rwa [show j - 1 + 1 = j by omega]
              have hstP : isStranger h (d - 1) bP (j - 1) (x' w) :=
                (isStranger_succ_parent (h := h) (d := d) (b := b) (j := j - 1)
                  (by omega) (by omega) (by omega) (x' w)).mp hst'
              rw [isStranger_iff] at hstP
              have hdiv : (x' w).1 / 2 ^ (h - (d - 1) + (j - 1 - 1)) =
                  ((x' w).1 / 2 ^ (h - (d - 1))) / 2 ^ (j - 1 - 1) := by
                rw [pow_add, ← Nat.div_div_eq_div_mul]
              exact hstP.2 (by rw [hdiv, hpur])
            rw [h0, Nat.cast_zero]; have := seifCap_pos h t d; positivity
          · have hdP_gt : seifDRoot h t < d - 1 := by omega
            by_cases hjd : j - 1 ≤ d
            · have hjdP : j - 1 - 1 ≤ d - 1 := by omega
              set lo := strangerLo h (d - 1) bP (j - 1)
              set hi := strangerHi h (d - 1) bP (j - 1)
              have hiff_st : ∀ v : Fin (2 ^ h),
                  isStranger h d b j v ↔ v.1 < lo ∨ hi ≤ v.1 := by
                intro v
                have h1 : isStranger h d b j v ↔ isStranger h (d - 1) bP (j - 1) v := by
                  have := isStranger_succ_parent (h := h) (d := d) (b := b) (j := j - 1)
                    (by omega) (by omega) (by omega) v
                  simpa [show j - 1 + 1 = j by omega] using this
                rw [h1, isStranger_iff_lt_or_ge hjdP v]
              have hsplit_slice :
                  (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
                    (fun w => decide (isStranger h d b j (x' w))) ≤
                  (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
                    (fun w => decide ((x' w).1 < lo)) +
                  (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
                    (fun w => decide (hi ≤ (x' w).1)) := by
                have heq : (fun w => decide (isStranger h d b j (x' w))) =
                    (fun w => decide ((x' w).1 < lo) || decide (hi ≤ (x' w).1)) := by
                  funext w; rw [Bool.eq_iff_iff]; simp [hiff_st]
                rw [heq]; exact countP_or_le _ _ _
              have hLP_decomp :
                  LP.countP (fun w => decide ((x w).1 < lo)) +
                  LP.countP (fun w => decide (hi ≤ (x w).1)) =
                    strangerCount h t (d - 1) bP (j - 1) x := by
                rw [strangerCount_eq]
                have heq : (fun w => decide (isStranger h (d - 1) bP (j - 1) (x w))) =
                    (fun w => decide ((x w).1 < lo) || decide (hi ≤ (x w).1)) := by
                  funext w; rw [Bool.eq_iff_iff]; simp [lo, hi, isStranger_iff_lt_or_ge hjdP]
                rw [heq, countP_or_eq_of_disj]
                intro w _; simp only [decide_eq_true_eq]; rintro ⟨h1, h2⟩
                have hle : lo ≤ hi := by
                  dsimp only [lo, hi]; rw [strangerLo_eq, strangerHi_eq]
                  exact Nat.mul_le_mul_right _ (by omega)
                omega
              have hstrP := str.stranger_le (d - 1) (by omega) bP hbP (j - 1) (by omega) (by omega)
              have hdel_le1 : (1 / 640 : ℝ) ^ (j - 1 - 1) ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              have hcap_nn := (seifCap_pos h t (d - 1)).le
              have hstrP_le_mu : (strangerCount h t (d - 1) bP (j - 1) x : ℝ) ≤
                  (1 / 2048 : ℝ) * seifCap h t (d - 1) := by nlinarith
              have hlo_le_mu : (LP.countP (fun w => decide ((x w).1 < lo)) : ℝ) ≤
                  (1 / 2048 : ℝ) * seifCap h t (d - 1) := by
                have : LP.countP (fun w => decide ((x w).1 < lo)) ≤
                    strangerCount h t (d - 1) bP (j - 1) x := by omega
                have := (Nat.cast_le (α := ℝ)).mpr this
                linarith
              have hhi_le_mu : (LP.countP (fun w => decide (hi ≤ (x w).1)) : ℝ) ≤
                  (1 / 2048 : ℝ) * seifCap h t (d - 1) := by
                have : LP.countP (fun w => decide (hi ≤ (x w).1)) ≤
                    strangerCount h t (d - 1) bP (j - 1) x := by omega
                have := (Nat.cast_le (α := ℝ)).mpr this
                linarith
              have hb1 := hparent_fringe_lt lo hdP_gt hdown_pos hlo_le_mu
              have hb2 := hparent_fringe_ge hi hdP_gt hdown_pos hhi_le_mu
              have hsum_R := (Nat.cast_le (α := ℝ)).mpr hsplit_slice
              rw [Nat.cast_add] at hsum_R
              have hdecR : (LP.countP (fun w => decide ((x w).1 < lo)) : ℝ) +
                  (LP.countP (fun w => decide (hi ≤ (x w).1)) : ℝ) =
                  (strangerCount h t (d - 1) bP (j - 1) x : ℝ) := by exact_mod_cast hLP_decomp
              have hpow_j : (1 / 640 : ℝ) ^ (j - 1) =
                  (1 / 640 : ℝ) * (1 / 640 : ℝ) ^ (j - 1 - 1) := by
                have : j - 1 = (j - 1 - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ']; rfl
              have hnn_del : (0 : ℝ) ≤ (1 / 640 : ℝ) ^ (j - 1 - 1) * seifCap h t (d - 1) := by
                positivity
              rw [hcap_P, hpow_j]
              nlinarith
            · -- `d < j - 1`: `isStranger` is `False`
              have h0 :
                (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP).countP
                  (fun w => decide (isStranger h d b j (x' w))) = 0 := by
                rw [countP_eq_zero_iff]; intro w _; rw [decide_eq_false_iff_not]; intro hst
                rw [isStranger_iff] at hst; omega
              rw [h0, Nat.cast_zero]; have := seifCap_pos h t d; positivity
        · -- Subcase `j = 1`: split into Type I (fringe) and Type II (half + global balance)!
          have hj1 : j = 1 := by omega
          subst hj1
          simp only [Nat.sub_self, pow_zero, mul_one]
          set M := (2 * bP + 1) * 2 ^ (h - d)
          have hfd_sP_pos : 0 < seifBagSize h t (d - 1) := by omega
          have hbal := seif_global_balance hh hlt inv hbij str hd_gt_R hd hbP hfd_sP_pos
          have hrP_le_cap : (rP : ℝ) ≤ (1 / 64 : ℝ) * seifCap h t d := by
            have h1 : 2 * rP ≤ seifBagSize h t (d - 1) := Nat.mul_div_le _ 2
            have h2 : (2 * rP : ℝ) ≤ (seifBagSize h t (d - 1) : ℝ) := by exact_mod_cast h1
            have h3 := inv.size_le_cap (d - 1) (by omega)
            linarith
          have hthreshM := seifStepNet_bag_thresh_eval hh hlt hlt_t (by omega) hbP hnotspP x M
          let bxM : Fin (2 * rP) → Bool := fun i => decide (M ≤ (x (LP[i.1]'(by omega))).1)
          by_cases hpar_b : b % 2 = 0
          · -- Left child `b = 2 * bP`: `isStranger h d b 1 v ↔ v.1 < loP ∨ M ≤ v.1`!
            rw [ite_eq_left hpar_b]
            set loP := strangerLo h (d - 1) bP 1
            have hiff1 : ∀ v : Fin (2 ^ h), isStranger h d b 1 v ↔ v.1 < loP ∨ M ≤ v.1 := by
              intro v; rw [isStranger_iff_lt_or_ge (Nat.zero_le d)]
              have hlo_eq : strangerLo h d b 1 = loP := by
                dsimp only [loP]; rw [strangerLo_eq, strangerLo_eq]
                have hb2 : b = 2 * bP := by omega
                have hpow : 2 ^ (h - (d - 1)) = 2 * 2 ^ (h - d) := by
                  have : h - (d - 1) = (h - d) + 1 := by omega
                  rw [this, pow_succ]; ring
                simp only [Nat.sub_self, pow_zero, Nat.div_one, add_zero, hb2, hpow]; ring
              have hhi_eq : strangerHi h d b 1 = M := by
                dsimp only [M]; rw [strangerHi_eq]
                have hb2 : b = 2 * bP := by omega
                simp only [Nat.sub_self, pow_zero, Nat.div_one, add_zero, hb2]
              rw [hlo_eq, hhi_eq]
            have hsplit_L : ((LP.drop fP).take downP).countP
                  (fun w => decide (isStranger h d b 1 (x' w))) ≤
                ((LP.drop fP).take downP).countP (fun w => decide ((x' w).1 < loP)) +
                ((LP.drop fP).take downP).countP (fun w => decide (M ≤ (x' w).1)) := by
              have heq : (fun w => decide (isStranger h d b 1 (x' w))) =
                  (fun w => decide ((x' w).1 < loP) || decide (M ≤ (x' w).1)) := by
                funext w; rw [Bool.eq_iff_iff]; simp [hiff1]
              rw [heq]; exact countP_or_le _ _ _
            -- Type I (`< loP`): `≤ (32 / 10^8) * μ * cap(t, d)`
            have htype1 : (((LP.drop fP).take downP).countP
                (fun w => decide ((x' w).1 < loP)) : ℝ) ≤
                (32 / 10 ^ 8 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
              by_cases hdP_eq_R : d - 1 = seifDRoot h t
              · have h0 :
                    ((LP.drop fP).take downP).countP (fun w => decide ((x' w).1 < loP)) = 0 := by
                  rw [countP_eq_zero_iff]; intro w hw
                  have hw_inP : w ∈ LP := List.mem_of_mem_drop (List.mem_of_mem_take hw)
                  have hpur := seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hbP x
                    (fun v => v.1 / 2 ^ (h - (d - 1)) = bP)
                    (fun u hu => by
                      have := str.pure_root (d - 1) (by omega) bP hbP (by omega) u hu
                      rwa [← hdP_eq_R, Nat.sub_self, pow_zero, Nat.div_one] at this) w hw_inP
                  rw [decide_eq_false_iff_not]; intro hlt_lo
                  have hlt_q : (x' w).1 / 2 ^ (h - (d - 1)) < bP := by
                    rw [Nat.div_lt_iff_lt_mul (by positivity)]
                    simpa [loP, strangerLo_eq] using hlt_lo
                  change (x' w).1 / 2 ^ (h - (d - 1)) = bP at hpur
                  omega
                rw [h0, Nat.cast_zero]; have := seifCap_pos h t d; positivity
              · have hdP_gt : seifDRoot h t < d - 1 := by omega
                have hlo_le : LP.countP (fun w => decide ((x w).1 < loP)) ≤
                    strangerCount h t (d - 1) bP 1 x := by
                  rw [strangerCount_eq]
                  refine countP_mono LP fun w _ hw => ?_
                  simp only [decide_eq_true_eq] at hw ⊢
                  exact (isStranger_iff_lt_or_ge (Nat.zero_le _) (x w)).mpr (Or.inl hw)
                have hstrP := str.stranger_le (d - 1) (by omega) bP hbP 1 le_rfl (by omega)
                simp only [Nat.sub_self, pow_zero, mul_one] at hstrP
                have hlo_R : (LP.countP (fun w => decide ((x w).1 < loP)) : ℝ) ≤
                    (1 / 2048 : ℝ) * seifCap h t (d - 1) := by
                  have := (Nat.cast_le (α := ℝ)).mpr hlo_le
                  linarith
                have hfr := hparent_fringe_lt loP hdP_gt hdown_pos hlo_R
                rw [ite_eq_left hpar_b] at hfr
                rw [hcap_P]; linarith
            -- Type II (`M ≤ x' w`): `nearSeparatorNet_leftHalf_true` + `hbal.1`!
            have htype2 : (((LP.drop fP).take downP).countP
                (fun w => decide (M ≤ (x' w).1)) : ℝ) ≤
                (32 / 10 ^ 8 + 2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
              have hns := nearSeparatorNet_leftHalf_true rP fP bxM
              have hbx_cnt : #{i : Fin (2 * rP) | bxM i = true} =
                  LP.countP (fun w => decide (M ≤ (x w).1)) := by
                rw [countP_eq_card_fin LP hlenLP]
              have hsl : ((LP.drop fP).take downP).countP (fun w => decide (M ≤ (x' w).1)) ≤
                  #{i : Fin (2 * rP) |
                      i.1 < rP ∧ applyNet (nearSeparatorNet rP fP) bxM i = true} := by
                refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => k < rP)
                  (fun k hk => by omega)).trans_eq ?_
                congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have h1 := hthreshM i
                change decide (M ≤ (x' (LP[i.1]'(by omega))).1) =
                  applyNet (nearSeparatorNet rP fP) bxM i at h1
                rw [h1]
              have hsl_R := (Nat.cast_le (α := ℝ)).mpr hsl
              rw [hbx_cnt] at hns
              have hmax_le :
                  max (0 : ℝ) ((LP.countP (fun w => decide (M ≤ (x w).1)) : ℝ) - (rP : ℝ)) ≤
                  (2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d :=
                max_le (by have := seifCap_pos h t d; positivity) hbal.1
              linarith
            have hsplit_R := (Nat.cast_le (α := ℝ)).mpr hsplit_L
            rw [Nat.cast_add] at hsplit_R
            linarith [seifCap_pos h t d]
          · -- Right child `b = 2 * bP + 1`: `isStranger h d b 1 v ↔ v.1 < M ∨ hiP ≤ v.1`!
            rw [ite_eq_right hpar_b]
            set hiP := strangerHi h (d - 1) bP 1
            have hiff1 : ∀ v : Fin (2 ^ h), isStranger h d b 1 v ↔ v.1 < M ∨ hiP ≤ v.1 := by
              intro v; rw [isStranger_iff_lt_or_ge (Nat.zero_le d)]
              have hlo_eq : strangerLo h d b 1 = M := by
                dsimp only [M]; rw [strangerLo_eq]
                have hb2 : b = 2 * bP + 1 := by omega
                simp only [Nat.sub_self, pow_zero, Nat.div_one, add_zero, hb2]
              have hhi_eq : strangerHi h d b 1 = hiP := by
                dsimp only [hiP]; rw [strangerHi_eq, strangerHi_eq]
                have hb2 : b = 2 * bP + 1 := by omega
                have hpow : 2 ^ (h - (d - 1)) = 2 * 2 ^ (h - d) := by
                  have : h - (d - 1) = (h - d) + 1 := by omega
                  rw [this, pow_succ]; ring
                simp only [Nat.sub_self, pow_zero, Nat.div_one, add_zero, hb2, hpow]; ring
              rw [hlo_eq, hhi_eq]
            have hsplit_R' : ((LP.drop rP).take downP).countP
                  (fun w => decide (isStranger h d b 1 (x' w))) ≤
                ((LP.drop rP).take downP).countP (fun w => decide ((x' w).1 < M)) +
                ((LP.drop rP).take downP).countP (fun w => decide (hiP ≤ (x' w).1)) := by
              have heq : (fun w => decide (isStranger h d b 1 (x' w))) =
                  (fun w => decide ((x' w).1 < M) || decide (hiP ≤ (x' w).1)) := by
                funext w; rw [Bool.eq_iff_iff]; simp [hiff1]
              rw [heq]; exact countP_or_le _ _ _
            -- Type I (`hiP ≤ x' w`): `≤ (32 / 10^8) * μ * cap(t, d)`
            have htype1 : (((LP.drop rP).take downP).countP
                (fun w => decide (hiP ≤ (x' w).1)) : ℝ) ≤
                (32 / 10 ^ 8 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
              by_cases hdP_eq_R : d - 1 = seifDRoot h t
              · have h0 :
                    ((LP.drop rP).take downP).countP (fun w => decide (hiP ≤ (x' w).1)) = 0 := by
                  rw [countP_eq_zero_iff]; intro w hw
                  have hw_inP : w ∈ LP := List.mem_of_mem_drop (List.mem_of_mem_take hw)
                  have hpur := seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hbP x
                    (fun v => v.1 / 2 ^ (h - (d - 1)) = bP)
                    (fun u hu => by
                      have := str.pure_root (d - 1) (by omega) bP hbP (by omega) u hu
                      rwa [← hdP_eq_R, Nat.sub_self, pow_zero, Nat.div_one] at this) w hw_inP
                  rw [decide_eq_false_iff_not]; intro hge_hi
                  have hge_q : bP + 1 ≤ (x' w).1 / 2 ^ (h - (d - 1)) := by
                    rw [Nat.le_div_iff_mul_le (by positivity)]
                    simpa [hiP, strangerHi_eq] using hge_hi
                  change (x' w).1 / 2 ^ (h - (d - 1)) = bP at hpur
                  omega
                rw [h0, Nat.cast_zero]; have := seifCap_pos h t d; positivity
              · have hdP_gt : seifDRoot h t < d - 1 := by omega
                have hhi_le : LP.countP (fun w => decide (hiP ≤ (x w).1)) ≤
                    strangerCount h t (d - 1) bP 1 x := by
                  rw [strangerCount_eq]
                  refine countP_mono LP fun w _ hw => ?_
                  simp only [decide_eq_true_eq] at hw ⊢
                  exact (isStranger_iff_lt_or_ge (Nat.zero_le _) (x w)).mpr (Or.inr hw)
                have hstrP := str.stranger_le (d - 1) (by omega) bP hbP 1 le_rfl (by omega)
                simp only [Nat.sub_self, pow_zero, mul_one] at hstrP
                have hhi_R : (LP.countP (fun w => decide (hiP ≤ (x w).1)) : ℝ) ≤
                    (1 / 2048 : ℝ) * seifCap h t (d - 1) := by
                  have := (Nat.cast_le (α := ℝ)).mpr hhi_le
                  linarith
                have hfr := hparent_fringe_ge hiP hdP_gt hdown_pos hhi_R
                rw [ite_eq_right hpar_b] at hfr
                rw [hcap_P]; linarith
            -- Type II (`x' w < M`): `nearSeparatorNet_rightHalf_false` + `hbal.2`!
            have htype2 : (((LP.drop rP).take downP).countP
                (fun w => decide ((x' w).1 < M)) : ℝ) ≤
                (32 / 10 ^ 8 + 2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d := by
              have hns := nearSeparatorNet_rightHalf_false rP fP bxM
              have hbx_cnt : #{i : Fin (2 * rP) | bxM i = false} =
                  LP.countP (fun w => decide ((x w).1 < M)) := by
                rw [countP_eq_card_fin LP hlenLP]
                congr 1; ext i; simp only [bxM, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases h : (x (LP[i.1]'(by omega))).1 < M <;> simp [h, not_le.mpr, not_lt.mp]
              have hsl : ((LP.drop rP).take downP).countP (fun w => decide ((x' w).1 < M)) ≤
                  #{i : Fin (2 * rP) |
                      rP ≤ i.1 ∧ applyNet (nearSeparatorNet rP fP) bxM i = false} := by
                refine (countP_slice_le_card LP hlenLP (by omega) _ (fun k => rP ≤ k)
                  (fun k _ => by omega)).trans_eq ?_
                congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have h1 := hthreshM i
                change decide (M ≤ (x' (LP[i.1]'(by omega))).1) =
                  applyNet (nearSeparatorNet rP fP) bxM i at h1
                rw [← h1]
                by_cases h : (x' (LP[i.1]'(by omega))).1 < M <;> simp [h, not_le.mpr, not_lt.mp]
              have hsl_R := (Nat.cast_le (α := ℝ)).mpr hsl
              rw [hbx_cnt] at hns
              have hmax_le :
                  max (0 : ℝ) ((LP.countP (fun w => decide ((x w).1 < M)) : ℝ) - (rP : ℝ)) ≤
                  (2 / 31 + 1 / 9 + 10 / 279 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d :=
                max_le (by have := seifCap_pos h t d; positivity) hbal.2
              linarith
            have hsplit_R := (Nat.cast_le (α := ℝ)).mpr hsplit_R'
            rw [Nat.cast_add] at hsplit_R
            linarith [seifCap_pos h t d]
      · -- `downP = 0`: parent sends `[]`!
        have hdown0 : downP = 0 := by omega
        have hnil :
            (if b % 2 = 0 then (LP.drop fP).take downP else (LP.drop rP).take downP) = [] := by
          split_ifs <;> simp [hdown0]
        rw [hnil, List.countP_nil, Nat.cast_zero]
        have := seifCap_pos h t d; positivity
    -- Combine parent (`≤ 0.5`) + children (`≤ 0.1`) `= 0.6 < 0.75 = ν`!
    rw [Nat.cast_add, seifCap_succ_t]
    have hnn : (0 : ℝ) ≤ (1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ (j - 1) * seifCap h t d := by
      have := seifCap_pos h t d; positivity
    linarith
  · rw [strangerCount_eq, seifWires_succ_eq, ite_eq_right hcond, List.countP_nil, Nat.cast_zero]
    have := seifCap_pos h (t + 1) d; positivity

/-! ## Endgame and Main Theorem: `seiferasSortNet_sorts` -/

private theorem seifStrangerInv_prefix {h : ℕ} (hh : 6 ≤ h) (π : Equiv.Perm (Fin (2 ^ h))) :
    ∀ k : ℕ, (∀ s < k, seifDRoot h s < h - 4) →
      SeifStrangerInv h k (applyNet (seifMainNetPrefix h k) (fun i => π i))
  | 0, _ => by
    rw [seifMainNetPrefix_zero, applyNet_nil]
    exact seifStrangerInv_zero _
  | k + 1, hlt => by
    rw [seifMainNetPrefix_succ, applyNet_append]
    have ih := seifStrangerInv_prefix hh π k (fun s hs => hlt s (by omega))
    obtain ⟨σ, hσ⟩ := applyNet_exists_perm (seifMainNetPrefix h k) (fun i => π i)
    have hbij : Function.Bijective (applyNet (seifMainNetPrefix h k) (fun i => π i)) := by
      rw [hσ]; exact π.bijective.comp σ.bijective
    exact seifStrangerInv_step hh (fun s hs => hlt s (by omega)) (hlt k (Nat.lt_succ_self k))
      hbij ih

/-- **Seiferas (2009) Sorting Network Correctness**: `seiferasSortNet h` sorts every input in every
linear order (and preserves the multiset of elements). -/
theorem seiferasSortNet_sorts (h : ℕ) {α : Type*} [LinearOrder α] (x : Fin (2 ^ h) → α) :
    Monotone (applyNet (seiferasSortNet h) x) ∧
      (List.ofFn (applyNet (seiferasSortNet h) x)).Perm (List.ofFn x) := by
  by_cases hh : 6 ≤ h
  · refine sorts_of_sorts_perm (seiferasSortNet h) (fun π => ?_) x
    rw [seiferasSortNet_eq_relabel hh, applyNet_relabelNet, applyNet_append]
    funext i
    simp only [Function.comp_apply, Equiv.symm_symm]
    -- Let `π' := π ∘ (seifFinalEquiv hh).symm`, a permutation of `Fin (2 ^ h)`
    let π' : Equiv.Perm (Fin (2 ^ h)) := (seifFinalEquiv hh).symm.trans π
    have hπ'_eq : ((fun j => π j) ∘ ⇑(seifFinalEquiv hh).symm) = (fun j => π' j) := rfl
    rw [hπ'_eq]
    obtain ⟨_, hdR_eq, hlt_end, _⟩ := seifEndTime_spec hh
    have hstr := seifStrangerInv_prefix hh π' (seifEndTime h) hlt_end
    rw [← seifMainNet_eq_prefix] at hstr
    set y := applyNet (seifMainNet h) (fun j => π' j)
    obtain ⟨σ, hσ⟩ := applyNet_exists_perm (seifMainNet h) (fun j => π' j)
    have hy_bij : Function.Bijective y := by
      dsimp only [y]; rw [hσ]; exact π'.bijective.comp σ.bijective
    -- Write `i = b * 16 + k` with `b < 2^(h - 4)` and `k < 16`
    have hpow : 2 ^ h = 2 ^ (h - 4) * 16 := by
      have : h = (h - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    set b := i.1 / 16
    set k : Fin 16 := ⟨i.1 % 16, Nat.mod_lt _ (by norm_num)⟩
    have hb : b < 2 ^ (h - 4) := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    have hi_eq : i = ⟨b * 16 + k.1, by nlinarith [k.2]⟩ := by
      apply Fin.ext; dsimp only [b, k]; have := Nat.div_add_mod i.1 16; omega
    conv_lhs => rw [hi_eq, seifFinalEquiv_apply_subtree hh b hb k]
    rw [(seifEndgameNet_props hh).2.2 y b hb k]
    -- The `16` values `y ((seifSubtreeWires h b)[j])` are distinct and lie in `[b*16, (b+1)*16)`
    set f : Fin 16 → Fin (2 ^ h) := fun j =>
      y ((seifSubtreeWires h b)[j.1]'(by rw [seifSubtreeWires_length hh hb]; exact j.2))
    set g : Fin 16 → Fin (2 ^ h) := applyNet (bubbleSortNet 16) f
    have hf_inj : Function.Injective f := by
      intro a c hac
      have heq_w := hy_bij.1 hac
      rw [← seifFinalEquiv_apply_subtree hh b hb a, ← seifFinalEquiv_apply_subtree hh b hb c]
        at heq_w
      have hfin := congrArg Fin.val ((seifFinalEquiv hh).injective heq_w)
      dsimp only at hfin
      exact Fin.ext (by omega)
    have hf_blk : ∀ j : Fin 16, (f j).1 / 16 = b := by
      intro j
      have hlen_sub := seifSubtreeWires_length hh hb
      have hw_mem : (seifSubtreeWires h b)[j.1]'(by rw [hlen_sub]; exact j.2) ∈
          seifSubtreeWires h b := List.getElem_mem _
      obtain ⟨m, hm, c, hc, hwm⟩ := mem_seifSubtreeWires_iff.mp hw_mem
      have hbc : b * 2 ^ m + c < 2 ^ (h - 4 + m) := by rw [pow_add]; nlinarith
      have hpur := hstr.pure_root (h - 4 + m) (by omega) (b * 2 ^ m + c) hbc (by omega) _ hwm
      rw [hdR_eq] at hpur
      have h1 : h - (h - 4) = 4 := by omega
      have h2 : h - 4 + m - (h - 4) = m := by omega
      rw [h1, h2, mul_comm b (2 ^ m), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc,
        add_zero] at hpur
      simpa [f] using hpur
    obtain ⟨τ, hτ⟩ := applyNet_exists_perm (bubbleSortNet 16) f
    have hg_inj : Function.Injective g := by dsimp only [g]; rw [hτ]; exact hf_inj.comp τ.injective
    have hg_blk : ∀ j : Fin 16, (g j).1 / 16 = b := fun j => by
      dsimp only [g]; rw [hτ]; exact hf_blk (τ j)
    have hg_mono : Monotone g := bubbleSortNet_sorts 16 f
    have hg_strict : StrictMono (fun j : Fin 16 => (g j).1) := fun a c hac =>
      lt_of_le_of_ne (hg_mono hac.le) (fun heq => ne_of_lt hac (hg_inj (Fin.ext heq)))
    -- Strictly increasing map `Fin 16 → [b * 16, b * 16 + 15]` MUST equal `j ↦ b * 16 + j`!
    have hg_ge : ∀ j : Fin 16, b * 16 + j.1 ≤ (g j).1 := by
      rintro ⟨j, hj⟩
      induction j with
      | zero =>
        have h0 := hg_blk ⟨0, hj⟩
        have := Nat.div_add_mod (g ⟨0, hj⟩).1 16
        dsimp only; omega
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 : (g ⟨j, by omega⟩).1 < (g ⟨j + 1, hj⟩).1 := hg_strict (by simp [Fin.lt_def])
        dsimp only at h1 ⊢; omega
    have hg_le : ∀ j : Fin 16, (g j).1 ≤ b * 16 + j.1 := by
      intro j
      have hstep : ∀ d : ℕ, d ≤ 15 - j.1 →
          (g ⟨15 - d, by omega⟩).1 ≤ b * 16 + (15 - d) := by
        intro d
        induction d with
        | zero =>
          intro _
          have h15 := hg_blk ⟨15, by omega⟩
          have := Nat.div_add_mod (g ⟨15, by omega⟩).1 16
          have := Nat.mod_lt (g ⟨15, by omega⟩).1 (by norm_num : 0 < 16)
          have hsub : (⟨15 - 0, by omega⟩ : Fin 16) = ⟨15, by omega⟩ := rfl
          rw [hsub, Nat.sub_zero]; omega
        | succ d ih =>
          intro hd'
          have h1 := ih (by omega)
          have h2 : (g ⟨15 - (d + 1), by omega⟩).1 < (g ⟨15 - d, by omega⟩).1 :=
            hg_strict (by simp [Fin.lt_def]; omega)
          omega
      have hres := hstep (15 - j.1) le_rfl
      have heq_j : (⟨15 - (15 - j.1), by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
      rw [heq_j] at hres
      omega
    apply Fin.ext
    have h1 := hg_ge k; have h2 := hg_le k
    change (g k).1 = i.1
    have hi_val : i.1 = b * 16 + k.1 := by dsimp only [b, k]; have := Nat.div_add_mod i.1 16; omega
    omega
  · rw [seiferasSortNet_eq_bubble hh]
    refine ⟨bubbleSortNet_sorts (2 ^ h) x, ?_⟩
    obtain ⟨σ, hσ⟩ := applyNet_exists_perm (bubbleSortNet (2 ^ h)) x
    rw [hσ]
    exact Equiv.Perm.ofFn_comp_perm σ x

end Papers.arxiv_1507_03819

