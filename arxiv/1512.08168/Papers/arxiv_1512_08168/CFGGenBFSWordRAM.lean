module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.CFGGenBFSBase

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Linear-Time Generating-Nonterminal & Capped-Length Word-RAM BFS (Section 7)

Shared `O(|g|)`-instruction standard-basis Word-RAM subroutine `cfgGenBFSCode (dropTerm : Bool)`
used by both **Theorem 7.1** (`CFGAlwaysWordRAM.lean`) and **Corollary 7.2**
(`CFGPerfectWordRAM.lean`).

## Main definitions

* `cfgGenBFSCode`: linear-time generating-nonterminal and capped-length BFS Word-RAM code.

## Main results

* `cfgGenBFSCode_spec`: exact `O(|g|)` correctness, capped witness-length, and step-bound
  specification for both `dropTerm = false` and `dropTerm = true`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM CFGWRReg

/-! ### Generating-BFS Loop Code -/

/-- Inner BFS loop over `j ∈ [occOff[A], occOff[A+1])` for popped nonterminal `rCur = A`. -/
private def genBFSInnerBody : Code .standard 37 :=
  (ram[ rAddr ← rOccRuleB + rJ; rI ← *rAddr;
        rAddr ← rRemB + rI; rTmp1 ← *rAddr;
        rTmp2 ← rSNT + cOne ]).seq
    ((Code.branch (.lt cZero rTmp1)
      (Code.branch (.lt rTmp1 rTmp2)
        ((ram[ rTmp1 ← rTmp1 - cOne; *rAddr ← rTmp1;
               rAddr ← rLenB + rCur; rTmp2 ← *rAddr;
               rAddr ← rSumB + rI; rTmp1 ← *rAddr;
               rTmp1 ← rTmp1 + rTmp2;
               rTmp2 ← rAlpha + cOne ]).seq
          ((Code.branch (.lt rTmp2 rTmp1) (ram[ rTmp1 ← rTmp2 ]) (ram[ rJ ← rJ ])).seq
            ((ram[ *rAddr ← rTmp1; rAddr ← rRemB + rI; rTmp2 ← *rAddr ]).seq
              (Code.branch (.eq rTmp2 cZero)
                ((ram[ rAddr ← rLhsB + rI; rTmp1 ← *rAddr;
                       rAddr ← rGenB + rTmp1; rTmp2 ← *rAddr ]).seq
                  (Code.branch (.eq rTmp2 cZero)
                    (ram[ *rAddr ← cOne;
                          rAddr ← rSumB + rI; rTmp2 ← *rAddr;
                          rAddr ← rLenB + rTmp1; *rAddr ← rTmp2;
                          rAddr ← rQueueB + rQTail; *rAddr ← rTmp1;
                          rQTail ← rQTail + cOne ])
                    (ram[ rJ ← rJ ])))
                (ram[ rJ ← rJ ])))))
        (ram[ rJ ← rJ ]))
      (ram[ rJ ← rJ ])).seq
      (ram[ rJ ← rJ + cOne ]))

/-- Outer generating BFS loop (`while rQHead < rQTail`). -/
private def genBFSOuterBody : Code .standard 37 :=
  (ram[ rAddr ← rQueueB + rQHead; rCur ← *rAddr;
        rQHead ← rQHead + cOne;
        rAddr ← rOccOffB + rCur; rJ ← *rAddr;
        rAddr ← rAddr + cOne; rJEnd ← *rAddr ]).seq
    (Code.loop (.lt rJ rJEnd) genBFSInnerBody)

/-- Full generating-NT + bottom-up capped-length BFS on the grammar (`dropTerm = false`) or with
terminal `rSigma` dropped (`dropTerm = true`). Runs in `O(|g|)` instructions. -/
def cfgGenBFSCode (dropTerm : Bool) : Code .standard 37 :=
  (ram[ rI ← cZero ]).seq
  ((Code.loop (.lt rI rNumR) initRulesBody).seq
  ((ram[ rI ← cZero ]).seq
  ((Code.loop (.lt rI rNumNT) zeroGenBody).seq
  ((if dropTerm then
      (ram[ rAddr ← rTermOffB + rSigma; rJ ← *rAddr;
            rAddr ← rAddr + cOne; rJEnd ← *rAddr ]).seq
        (Code.loop (.lt rJ rJEnd) disableTermBody)
    else ram[ rI ← rI ]).seq
  ((ram[ rQHead ← cZero; rQTail ← cZero; rI ← cZero ]).seq
  ((Code.loop (.lt rI rNumR) seedQueueBody).seq
    (Code.loop (.lt rQHead rQTail) genBFSOuterBody)))))))

private theorem genBFSInnerLoop_spec (g : CFGInstance) (dropTerm : Bool) (σ qh A : ℕ)
    (hA_lt : A < g.numNT + 1) {w : ℕ} (hfit : Fits w (cfgWordBound g)) :
    let off := ((List.range A).map fun B => (cfgNTOccList g B).length).sum
    let L := (cfgNTOccList g A).length
    ∀ (rem j : ℕ) (x : Data 37) (_ : j + rem = L),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rQHead = qh + 1 → x.regs rCur = A →
      x.regs rJ = off + j → x.regs rJEnd = off + L →
      GenBFSInnerInv g dropTerm σ qh A j x →
      ∃ y, ExecWithin w (.loop (.lt rJ rJEnd) genBFSInnerBody) x y (38 * rem + 2) ∧
        CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
        y.regs rQHead = qh + 1 ∧
        GenBFSInv g dropTerm σ y ∧
        (∀ idx < qh + 1, y.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgWorkBase g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r) := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro j x hj hL hR hqh _ hrJ hrJE hI
    have hj_eq : j = (cfgNTOccList g A).length := by omega
    have hend : ¬ (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    have hpop_eq : (List.range (qh + 1)).map (fun idx => x.mem (cfgQueueB g + idx)) =
        (List.range qh).map (fun idx => x.mem (cfgQueueB g + idx)) ++ [A] := by
      rw [List.range_succ, List.map_append, List.map_singleton, hI.q_at_qh]
    have hA_not : A ∉ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) := by
      intro hmem; obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hmem
      simp only [List.mem_range] at hidx
      have := hI.q_nodup idx (by have := hI.qh_lt_qt; omega) qh (by have := hI.qh_lt_qt; omega)
        (hEq.trans hI.q_at_qh.symm)
      omega
    refine ⟨x, ExecWithin.loop_exit hend, hL, hR, hqh,
      { qh_le_qt := by rw [hqh]; exact hI.qh_lt_qt
        qt_le_m := hI.qt_le_m
        q_lt := hI.q_lt
        q_nodup := hI.q_nodup
        gen_iff := hI.gen_iff
        sound_gen := hI.sound_gen
        rem_inactive := hI.rem_inactive
        rem_active := fun rIdx hrIdx hact => by
          dsimp only
          rw [hqh, hpop_eq]
          have h1 := hI.rem_active rIdx hrIdx hact
          dsimp only at h1
          rw [hj_eq, List.take_length, count_cfgNTOccList_eq g A hrIdx] at h1
          have h2 := filter_not_mem_append_singleton_length
            (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])))
            ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) A hA_not
          omega
        sum_le := hI.sum_le
        sum_active := fun rIdx hrIdx hact => by
          dsimp only
          rw [hqh, hpop_eq]
          have h1 := hI.sum_active rIdx hrIdx hact
          dsimp only at h1
          rw [hj_eq, List.take_length, count_cfgNTOccList_eq g A hrIdx] at h1
          have h2 := filter_mem_append_singleton_sum
            (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])))
            ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) A hA_not
            (fun B => x.mem (cfgLenB g + B))
          rw [h1, h2]; congr 1; omega
        ready_enqueued := hI.ready_enqueued },
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro j x hj hL hR hqh hcur hrJ hrJE hI
    have hj_lt : j < (cfgNTOccList g A).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hocc := cfgTotalOcc_le g
    let rI_val := (cfgNTOccList g A).getD j 0
    have hrI_mem : rI_val ∈ cfgNTOccList g A := by
      dsimp only [rI_val]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hrI_lt : rI_val < (cfgValidRules g).length := (mem_cfgNTOccList_iff g).mp hrI_mem |>.1
    have hpop_A_not : A ∉ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) := by
      intro hmem; obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hmem
      simp only [List.mem_range] at hidx
      have := hI.q_nodup idx (by have := hI.qh_lt_qt; omega) qh (by have := hI.qh_lt_qt; omega)
        (hEq.trans hI.q_at_qh.symm)
      omega
    have hmocc : x.mem (cfgOccRuleB g + (((List.range A).map fun B =>
        (cfgNTOccList g B).length).sum + j)) = rI_val := by
      rw [← Nat.add_assoc]; exact hL.mem_occRule A hA_lt j hj_lt
    have hoff_lt : ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j <
        cfgTotalNTOcc g := by
      have h1 : ((List.range (A + 1)).map fun B => (cfgNTOccList g B).length).sum ≤
          cfgTotalNTOcc g := by
        rw [← sum_length_cfgNTOccList g]
        have htake : List.range (A + 1) = (List.range (g.numNT + 1)).take (A + 1) := by
          apply List.ext_getElem <;> simp [Nat.min_eq_left (show A + 1 ≤ g.numNT + 1 by omega)]
        conv_rhs =>
          rw [← List.take_append_drop (A + 1) (List.range (g.numNT + 1)), List.map_append,
            List.sum_append]
        rw [htake]; exact Nat.le_add_right _ _
      rw [List.range_succ, List.map_append, List.sum_append] at h1
      simp only [List.map_singleton, List.sum_singleton] at h1; omega
    have hfit_occ : Fits w (cfgOccRuleB g + (((List.range A).map fun B =>
        (cfgNTOccList g B).length).sum + j)) := hfit.of_le (by
      have hlen := length_encodeCFGWordRAM_eq g
      simp only [cfgOccRuleB_eq_add]
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
        cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
      omega)
    have hfit_rem : Fits w (cfgRemB g + rI_val) := hfit.of_le (by
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
        cfgSumB_eq_add] at hwb; omega)
    have hfit_s1 : Fits w (cfgTotalNTOcc g + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    have hfit_j1 : Fits w (((List.range A).map fun B =>
        (cfgNTOccList g B).length).sum + j + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let remVal := x.mem (cfgRemB g + rI_val)
    let x0 := ((((x.set rAddr (cfgOccRuleB g + (((List.range A).map fun B =>
        (cfgNTOccList g B).length).sum + j))).set rI rI_val).set
        rAddr (cfgRemB g + rI_val)).set rTmp1 remVal).set rTmp2 (cfgTotalNTOcc g + 1)
    have h0_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rOccRuleB + rJ; rI ← *rAddr;
              rAddr ← rRemB + rI; rTmp1 ← *rAddr;
              rTmp2 ← rSNT + cOne ]) x x0 5 := by
      wram_exec [hR.rOccRuleB, hR.rRemB, hR.rSNT, hR.rcOne, hrJ, hmocc,
        hfit_occ, hfit_rem, hfit_s1]
    have hstep : ∃ x₁, ExecWithin w genBFSInnerBody x x₁ 36 ∧
        x₁.regs rQHead = qh + 1 ∧ x₁.regs rCur = A ∧
        x₁.regs rJ = ((List.range A).map fun B => (cfgNTOccList g B).length).sum + (j + 1) ∧
        x₁.regs rJEnd = ((List.range A).map fun B => (cfgNTOccList g B).length).sum +
          (cfgNTOccList g A).length ∧
        GenBFSInnerInv g dropTerm σ qh A (j + 1) x₁ ∧
        (∀ idx < qh + 1, x₁.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgWorkBase g, x₁.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → x₁.regs r = x.regs r) := by
      unfold genBFSInnerBody
      by_cases hact : ruleActive g dropTerm σ rI_val
      · -- Active rule: `0 < remVal < sNT + 1`.
        have hrem_eq := hI.rem_active rI_val hrI_lt hact
        dsimp only at hrem_eq
        have hcnt_succ : ((cfgNTOccList g A).take (j + 1)).count rI_val =
            ((cfgNTOccList g A).take j).count rI_val + 1 := by
          rw [count_take_succ _ hj_lt]
          have hget : (cfgNTOccList g A)[j]'hj_lt = rI_val := by
            dsimp only [rI_val]; rw [List.getD_eq_getElem _ _ hj_lt]
          simp [hget]
        have hcnt_le : ((cfgNTOccList g A).take (j + 1)).count rI_val ≤
            (ruleRHSNTs ((cfgValidRules g).getD rI_val (0, []))).count A := by
          rw [← count_cfgNTOccList_eq g A hrI_lt]
          exact count_take_le _ _ _
        have hsplit := filter_not_mem_append_singleton_length
          (ruleRHSNTs ((cfgValidRules g).getD rI_val (0, [])))
          ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) A hpop_A_not
        have hrem_pos : 0 < remVal := by dsimp only [remVal]; omega
        have hrem_le_snt : remVal ≤ cfgTotalNTOcc g := by
          have hle1 : remVal ≤ (ruleRHSNTs ((cfgValidRules g).getD rI_val (0, []))).length := by
            dsimp only [remVal]; rw [hrem_eq]
            exact (Nat.sub_le _ _).trans (List.length_filter_le _ _)
          have hle2 := ruleRHSNTs_length_le_cfgTotalNTOcc g hrI_lt
          omega
        have hc_pos : (Cond.lt cZero rTmp1).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0, hR.rcZero]; exact hrem_pos
        have hc_lt : (Cond.lt rTmp1 rTmp2).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0]; omega
        have hA_gen : x.mem (cfgGenB g + A) = 1 := by
          rw [hI.gen_iff A hA_lt, wr_ite_true ⟨qh, by have := hI.qh_lt_qt; omega, hI.q_at_qh⟩]
        have hlenA_le : x.mem (cfgLenB g + A) ≤ g.alphaSize + 1 :=
          (hI.sound_gen A hA_lt hA_gen).2.1
        have hsum_le : x.mem (cfgSumB g + rI_val) ≤ g.alphaSize + 1 := hI.sum_le rI_val hrI_lt
        let lenA := x.mem (cfgLenB g + A)
        let sumOld := x.mem (cfgSumB g + rI_val)
        let sumRaw := sumOld + lenA
        let sumNew := min (g.alphaSize + 1) sumRaw
        have hfit_lenA : Fits w (cfgLenB g + A) := hfit.of_le (by
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add] at hwb; omega)
        have hfit_sumI : Fits w (cfgSumB g + rI_val) := hfit.of_le (by
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add,
            cfgGenB_eq_add] at hwb; omega)
        have hfit_sumRaw : Fits w sumRaw := hfit.of_le (by
          dsimp only [sumRaw]; simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
        have hfit_a1 : Fits w (g.alphaSize + 1) := hfit.of_le (by
          simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
        have hmlenA :
            ((x0.set rTmp1 (remVal - 1)).write (cfgRemB g + rI_val) (remVal - 1)).mem
              (cfgLenB g + A) = lenA := by
          rw [wr_write_mem_ne _ _ _ _ (by
            simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]; rfl
        have hmsumOld :
            ((x0.set rTmp1 (remVal - 1)).write (cfgRemB g + rI_val) (remVal - 1)).mem
              (cfgSumB g + rI_val) = sumOld := by
          rw [wr_write_mem_ne _ _ _ _ (by simp only [cfgSumB_eq_add]; omega)]; rfl
        let x1 := (((((((x0.set rTmp1 (remVal - 1)).write (cfgRemB g + rI_val) (remVal - 1)).set
          rAddr (cfgLenB g + A)).set rTmp2 lenA).set rAddr (cfgSumB g + rI_val)).set
          rTmp1 sumOld).set rTmp1 sumRaw).set rTmp2 (g.alphaSize + 1)
        have h1_ex : ExecWithin (B := .standard) w
            (ram[ rTmp1 ← rTmp1 - cOne; *rAddr ← rTmp1;
                  rAddr ← rLenB + rCur; rTmp2 ← *rAddr;
                  rAddr ← rSumB + rI; rTmp1 ← *rAddr;
                  rTmp1 ← rTmp1 + rTmp2;
                  rTmp2 ← rAlpha + cOne ]) x0 x1 8 := by
          wram_exec [x0, hR.rcOne, hR.rLenB, hR.rSumB, hR.rAlpha, hcur, hmlenA, hmsumOld,
            hfit_lenA, hfit_sumI, hfit_sumRaw, hfit_a1, show 1 ≤ remVal by omega]
        -- Cap branch: `rTmp1 := min(a + 1, sumRaw) = sumNew`.
        have hcap_ex : ∃ x2, ExecWithin (B := .standard) w
            (Code.branch (.lt rTmp2 rTmp1) (ram[ rTmp1 ← rTmp2 ]) (ram[ rJ ← rJ ])) x1 x2 3 ∧
            x2.mem = x1.mem ∧ x2.regs rTmp1 = sumNew ∧ x2.regs rAddr = cfgSumB g + rI_val ∧
            x2.regs rI = rI_val ∧ x2.regs rQHead = qh + 1 ∧ x2.regs rQTail = x.regs rQTail ∧
            x2.regs rCur = A ∧ x2.regs rJ = x.regs rJ ∧ x2.regs rJEnd = x.regs rJEnd ∧
            (∀ r : Fin 37, r.val < 27 → x2.regs r = x.regs r) := by
          have hx1_fr : ∀ r : Fin 37, r.val < 27 → x1.regs r = x.regs r := fun r hr => by
            simp (disch := decide) only [x1, x0, wr_set_regs_lt27 hr, wr_write_regs_eq]
          by_cases hlt : g.alphaSize + 1 < sumRaw
          · have hcc : (Cond.lt rTmp2 rTmp1).Holds x1 := by rw [Cond.holds_lt]; wram_simp [x1, hlt]
            let x2 := x1.set rTmp1 (g.alphaSize + 1)
            have hex : ExecWithin (B := .standard) w (ram[ rTmp1 ← rTmp2 ]) x1 x2 1 := by
              wram_exec [x1]
            refine ⟨x2, (hex.branch_pos hcc).mono (by omega), rfl,
              by dsimp only [sumNew]; rw [Nat.min_eq_left (by omega)]; wram_simp [x2],
              by wram_simp [x2, x1], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0, hqh], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0, hcur], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0], fun r hr =>
                (wr_set_regs_lt27 hr (by decide)).trans (hx1_fr r hr)⟩
          · have hcc : ¬ (Cond.lt rTmp2 rTmp1).Holds x1 := by
              rw [Cond.holds_lt]; wram_simp [x1, hlt]
            let x2 := x1.set rJ (x.regs rJ)
            have hex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x1 x2 1 := by
              wram_exec [x1, x0]
            refine ⟨x2, (hex.branch_neg hcc).mono (by omega), rfl,
              by dsimp only [sumNew]; rw [Nat.min_eq_right (by omega)]; wram_simp [x2, x1],
              by wram_simp [x2, x1], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0, hqh], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0, hcur], by wram_simp [x2, x1, x0],
              by wram_simp [x2, x1, x0], fun r hr =>
                (wr_set_regs_lt27 hr (by decide)).trans (hx1_fr r hr)⟩
        obtain ⟨x2, hx2_ex, hx2_mem, hx2_t1, hx2_ad, hx2_i, hx2_qh, hx2_qt, hx2_cur, hx2_j,
          hx2_je, hx2_fr⟩ := hcap_ex
        -- Write `ruleSum[rI] := sumNew` and reload `rTmp2 := rem[rI] = remVal - 1`.
        have hx2_remI : (x2.write (cfgSumB g + rI_val) sumNew).mem (cfgRemB g + rI_val) =
            remVal - 1 := by
          rw [wr_write_mem_ne _ _ _ _ (by simp only [cfgSumB_eq_add]; omega), hx2_mem]
          simp only [x1, x0, wr_set_mem_eq, Data.write_mem, Function.update_self]
        let x3 := ((x2.write (cfgSumB g + rI_val) sumNew).set rAddr (cfgRemB g + rI_val)).set
          rTmp2 (remVal - 1)
        have h3_ex : ExecWithin (B := .standard) w
            (ram[ *rAddr ← rTmp1; rAddr ← rRemB + rI; rTmp2 ← *rAddr ]) x2 x3 3 := by
          wram_exec [hx2_ad, hx2_t1, hx2_i, hx2_fr rRemB (by decide), hR.rRemB,
            hx2_remI, hfit_rem]
        have hx3_mem : x3.mem = Function.update (Function.update x.mem (cfgRemB g + rI_val)
            (remVal - 1)) (cfgSumB g + rI_val) sumNew := by
          change Function.update x2.mem (cfgSumB g + rI_val) sumNew = _
          rw [hx2_mem]; rfl
        have hx3_fr : ∀ r : Fin 37, r.val < 27 → x3.regs r = x.regs r := fun r hr => by
          simp (disch := decide) only [x3, wr_set_regs_lt27 hr, wr_write_regs_eq]
          exact hx2_fr r hr
        -- Check `remVal - 1 == 0` and possibly enqueue `lhs[rI]`.
        have hpop_mem_eq : ∀ idx < qh + 1, x3.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx) :=
          fun idx _ => by
            rw [hx3_mem, Function.update_of_ne (by
              simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
              Function.update_of_ne (by
                simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                  cfgSumB_eq_add]; omega)]
        have hsum_active_eq : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
            x3.mem (cfgSumB g + rIdx) =
              min (g.alphaSize + 1)
                ((ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
                  (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                    decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                    fun B => x.mem (cfgLenB g + B)).sum +
                  ((cfgNTOccList g A).take (j + 1)).count rIdx * x.mem (cfgLenB g + A)) := by
          intro rIdx hrIdx hact'
          rw [hx3_mem]
          rcases eq_or_ne rIdx rI_val with rfl | hne
          · rw [Function.update_self, hcnt_succ]
            have hs0 := hI.sum_active rI_val hrI_lt hact
            dsimp only at hs0
            dsimp only [sumNew, sumRaw, sumOld, lenA]
            rw [hs0, Nat.add_mul, Nat.one_mul]
            omega
          · rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega)]
            have hcnt_same : ((cfgNTOccList g A).take (j + 1)).count rIdx =
                ((cfgNTOccList g A).take j).count rIdx := by
              rw [count_take_succ _ hj_lt]
              have hget : (cfgNTOccList g A)[j]'hj_lt = rI_val := by
                dsimp only [rI_val]; rw [List.getD_eq_getElem _ _ hj_lt]
              have hbeq : (rI_val == rIdx) = false := beq_false_of_ne hne.symm
              simp [hget, hbeq]
            rw [hcnt_same]
            exact hI.sum_active rIdx hrIdx hact'
        have hrem_active_eq : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
            x3.mem (cfgRemB g + rIdx) =
              ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                decide (B ∉ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).length -
              ((cfgNTOccList g A).take (j + 1)).count rIdx := by
          intro rIdx hrIdx hact'
          rw [hx3_mem, Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega)]
          rcases eq_or_ne rIdx rI_val with rfl | hne
          · rw [Function.update_self, hcnt_succ]; dsimp only [remVal]; rw [hrem_eq]; omega
          · rw [Function.update_of_ne (by omega)]
            have hcnt_same : ((cfgNTOccList g A).take (j + 1)).count rIdx =
                ((cfgNTOccList g A).take j).count rIdx := by
              rw [count_take_succ _ hj_lt]
              have hget : (cfgNTOccList g A)[j]'hj_lt = rI_val := by
                dsimp only [rI_val]; rw [List.getD_eq_getElem _ _ hj_lt]
              have hbeq : (rI_val == rIdx) = false := beq_false_of_ne hne.symm
              simp [hget, hbeq]
            rw [hcnt_same]; exact hI.rem_active rIdx hrIdx hact'
        have henq_ex : ∃ x4, ExecWithin w
            (Code.branch (.eq rTmp2 cZero)
              ((ram[ rAddr ← rLhsB + rI; rTmp1 ← *rAddr;
                     rAddr ← rGenB + rTmp1; rTmp2 ← *rAddr ]).seq
                (Code.branch (.eq rTmp2 cZero)
                  (ram[ *rAddr ← cOne;
                        rAddr ← rSumB + rI; rTmp2 ← *rAddr;
                        rAddr ← rLenB + rTmp1; *rAddr ← rTmp2;
                        rAddr ← rQueueB + rQTail; *rAddr ← rTmp1;
                        rQTail ← rQTail + cOne ])
                  (ram[ rJ ← rJ ])))
              (ram[ rJ ← rJ ])) x3 x4 14 ∧
            x4.regs rQHead = qh + 1 ∧ x4.regs rCur = A ∧
            x4.regs rJ = x.regs rJ ∧ x4.regs rJEnd = x.regs rJEnd ∧
            GenBFSInnerInv g dropTerm σ qh A (j + 1) x4 ∧
            (∀ idx < qh + 1, x4.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
            (∀ a < cfgWorkBase g, x4.mem a = x.mem a) ∧
            (∀ r : Fin 37, r.val < 27 → x4.regs r = x.regs r) := by
          by_cases hrem0 : remVal - 1 = 0
          · have hce0 : (Cond.eq rTmp2 cZero).Holds x3 := by
              rw [Cond.holds_eq]; wram_simp [x3, hx2_fr cZero (by decide), hR.rcZero, hrem0]
            -- When `remVal - 1 = 0`, every RHS NT of `rI_val` is in `popped ++ [A]` (`gen = 1`).
            have hrhs_in_popA : ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rI_val (0, [])),
                B ∈ (List.range qh).map (fun idx => x.mem (cfgQueueB g + idx)) ++ [A] := by
              have h0 : ((ruleRHSNTs ((cfgValidRules g).getD rI_val (0, []))).filter
                  fun B => decide (B ∉ (List.range qh).map
                    (fun idx => x.mem (cfgQueueB g + idx)) ++ [A])).length = 0 := by
                dsimp only [remVal] at hrem0; omega
              exact (filter_not_mem_eq_zero_iff _ _).mp h0
            have hcnt_eq : ((cfgNTOccList g A).take (j + 1)).count rI_val =
                (ruleRHSNTs ((cfgValidRules g).getD rI_val (0, []))).count A := by
              dsimp only [remVal] at hrem0; omega
            have hrhs_gen : ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rI_val (0, [])),
                B < g.numNT + 1 ∧ x.mem (cfgGenB g + B) = 1 := by
              intro B hB
              have hBlt : B < g.numNT + 1 := by
                rw [List.getD_eq_getElem _ _ hrI_lt] at hB
                exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrI_lt) hB
              refine ⟨hBlt, ?_⟩
              rw [hI.gen_iff B hBlt, wr_ite_true]
              have hmem := hrhs_in_popA B hB
              rw [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with hpop | rfl
              · obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hpop
                exact ⟨idx, by simp at hidx; have := hI.qh_lt_qt; omega, hEq⟩
              · exact ⟨qh, by have := hI.qh_lt_qt; omega, hI.q_at_qh⟩
            let lhsI := ((cfgValidRules g).getD rI_val (0, [])).1
            have hlhs_lt : lhsI < g.numNT + 1 := by
              dsimp only [lhsI]; rw [List.getD_eq_getElem _ _ hrI_lt]
              exact cfgValidRules_lhs_lt g (List.getElem_mem hrI_lt)
            have hmlhs : x3.mem (cfgLhsB g + rI_val) = lhsI := by
              rw [hx3_mem,
                Function.update_of_ne (by
                  have := length_encodeCFGWordRAM_eq g
                  simp only [cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ,
                    cfgLhsB_eq_seven]; omega),
                Function.update_of_ne (by
                  have := length_encodeCFGWordRAM_eq g
                  simp only [cfgRemB_eq_work, cfgWorkBase_eq_succ, cfgLhsB_eq_seven]; omega)]
              exact hL.mem_lhs rI_val hrI_lt
            have hmgenI : x3.mem (cfgGenB g + lhsI) = x.mem (cfgGenB g + lhsI) := by
              rw [hx3_mem, Function.update_of_ne (by
                simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                Function.update_of_ne (by
                  simp only [cfgGenB_eq_add, cfgSumB_eq_add, cfgRemB_eq_work]; omega)]
            have hfit_lhs : Fits w (cfgLhsB g + rI_val) := hfit.of_le (by
              have := length_cfgValidRules_le g; simp only [cfgLhsB_eq_seven, cfgWordBound_eq_mul,
                cfgSize_eq_sum]; omega)
            have hfit_gen : Fits w (cfgGenB g + lhsI) := hfit.of_le (by
              simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add] at hwb; omega)
            let genI := x.mem (cfgGenB g + lhsI)
            let x3a := (((x3.set rAddr (cfgLhsB g + rI_val)).set rTmp1 lhsI).set
              rAddr (cfgGenB g + lhsI)).set rTmp2 genI
            have h3a_ex : ExecWithin (B := .standard) w
                (ram[ rAddr ← rLhsB + rI; rTmp1 ← *rAddr;
                      rAddr ← rGenB + rTmp1; rTmp2 ← *rAddr ]) x3 x3a 4 := by
              wram_exec [x3, hx2_fr rLhsB (by decide), hx2_fr rGenB (by decide),
                hR.rLhsB, hR.rGenB, hx2_i, hmlhs, hmgenI, hfit_lhs, hfit_gen]
            by_cases hgen0 : genI = 0
            · have hnotQ : ¬ ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = lhsI := by
                intro hex; have := hI.gen_iff lhsI hlhs_lt; simp only [hex, ↓reduceIte] at this
                dsimp only [genI] at hgen0; omega
              have hqt_lt : x.regs rQTail < g.numNT + 1 :=
                queue_lt_of_not_mem (fun idx => x.mem (cfgQueueB g + idx)) hI.qt_le_m hlhs_lt
                  hI.q_lt hI.q_nodup hnotQ
              have hce1 : (Cond.eq rTmp2 cZero).Holds x3a := by
                rw [Cond.holds_eq]; wram_simp [x3a, x3, hx2_fr cZero (by decide), hR.rcZero, hgen0]
              have hfit_lenI : Fits w (cfgLenB g + lhsI) := hfit.of_le (by
                simp only [cfgReachB_eq_add, cfgQueueB_eq_add] at hwb; omega)
              have hfit_q : Fits w (cfgQueueB g + x.regs rQTail) := hfit.of_le (by
                simp only [cfgReachB_eq_add] at hwb; omega)
              have hfit_qt1 : Fits w (x.regs rQTail + 1) := hfit.of_le (by
                simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
              have hmsum3a :
                  (x3a.write (cfgGenB g + lhsI) 1).mem (cfgSumB g + rI_val) = sumNew := by
                rw [wr_write_mem_ne _ _ _ _ (by simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
                simp only [x3a, wr_set_mem_eq, hx3_mem, Function.update_self]
              let x4 := (((((((x3a.write (cfgGenB g + lhsI) 1).set rAddr (cfgSumB g + rI_val)).set
                rTmp2 sumNew).set rAddr (cfgLenB g + lhsI)).write (cfgLenB g + lhsI) sumNew).set
                rAddr (cfgQueueB g + x.regs rQTail)).write (cfgQueueB g + x.regs rQTail) lhsI).set
                rQTail (x.regs rQTail + 1)
              have h4_ex : ExecWithin (B := .standard) w
                  (ram[ *rAddr ← cOne;
                        rAddr ← rSumB + rI; rTmp2 ← *rAddr;
                        rAddr ← rLenB + rTmp1; *rAddr ← rTmp2;
                        rAddr ← rQueueB + rQTail; *rAddr ← rTmp1;
                        rQTail ← rQTail + cOne ]) x3a x4 8 := by
                wram_exec [x3a, x3, hx2_fr cOne (by decide), hx2_fr rSumB (by decide),
                  hx2_fr rLenB (by decide), hx2_fr rQueueB (by decide), hR.rcOne, hR.rSumB,
                  hR.rLenB, hR.rQueueB, hx2_i, hx2_qt, hmsum3a,
                  hfit_sumI, hfit_lenI, hfit_q, hfit_qt1]
              have hx4_mem : x4.mem =
                  Function.update (Function.update (Function.update x3.mem (cfgGenB g + lhsI) 1)
                    (cfgLenB g + lhsI) sumNew) (cfgQueueB g + x.regs rQTail) lhsI := rfl
              have hqt4 : x4.regs rQTail = x.regs rQTail + 1 := by wram_simp [x4]
              have hq_at : ∀ idx < x.regs rQTail + 1,
                  x4.mem (cfgQueueB g + idx) =
                    if idx = x.regs rQTail then lhsI else x.mem (cfgQueueB g + idx) := by
                intro idx hidx; rw [hx4_mem]
                rcases eq_or_ne idx (x.regs rQTail) with rfl | hne
                · simp
                · rw [wr_ite_false hne, Function.update_of_ne (by omega),
                    Function.update_of_ne (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                    Function.update_of_ne (by
                      simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                    hx3_mem, Function.update_of_ne (by
                      simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                    Function.update_of_ne (by
                      simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                        cfgSumB_eq_add]; omega)]
              have hpop4 : ((List.range qh).map fun idx => x4.mem (cfgQueueB g + idx)) =
                  (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) :=
                List.map_congr_left fun idx hidx => by
                  simp only [List.mem_range] at hidx
                  rw [hq_at idx (by have := hI.qh_lt_qt; omega),
                    wr_ite_false (by have := hI.qh_lt_qt; omega)]
              have hlen_old : ∀ B < g.numNT + 1, x.mem (cfgGenB g + B) = 1 →
                  x4.mem (cfgLenB g + B) = x.mem (cfgLenB g + B) := fun B hB hBg => by
                have hne : B ≠ lhsI := fun h => by
                  subst h; dsimp only [genI] at hgen0; omega
                rw [hx4_mem, Function.update_of_ne (by
                  simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                  Function.update_of_ne (by omega),
                  Function.update_of_ne (by simp only [cfgLenB_eq_add]; omega),
                  hx3_mem, Function.update_of_ne (by
                    simp only [cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                  Function.update_of_ne (by
                    simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
              have hx4_fr : ∀ r : Fin 37, r.val < 27 → x4.regs r = x.regs r := fun r hr => by
                simp (disch := decide) only [x4, x3a, wr_set_regs_lt27 hr, wr_write_regs_eq]
                exact hx3_fr r hr
              refine ⟨x4, ((h3a_ex.seq (h4_ex.branch_pos hce1)).branch_pos hce0).mono (by omega),
                by wram_simp [x4, x3a, x3, hx2_qh], by wram_simp [x4, x3a, x3, hx2_cur],
                by wram_simp [x4, x3a, x3, hx2_j], by wram_simp [x4, x3a, x3, hx2_je],
                { qh_lt_qt := by have := hI.qh_lt_qt; omega
                  qt_le_m := by omega
                  q_at_qh := by
                    rw [hq_at qh (by have := hI.qh_lt_qt; omega),
                      wr_ite_false (by have := hI.qh_lt_qt; omega), hI.q_at_qh]
                  q_lt := fun idx hidx => by
                    rw [hqt4] at hidx; rw [hq_at idx hidx]
                    split_ifs
                    · exact hlhs_lt
                    · exact hI.q_lt idx (by omega)
                  q_nodup := fun i hi' k hk' hik => by
                    rw [hqt4] at hi' hk'; rw [hq_at i hi', hq_at k hk'] at hik
                    split_ifs at hik with hiE hkE
                    · omega
                    · exact absurd ⟨k, by omega, hik.symm⟩ hnotQ
                    · exact absurd ⟨i, by omega, hik⟩ hnotQ
                    · exact hI.q_nodup i (by omega) k (by omega) hik
                  gen_iff := fun B hB => by
                    rw [hqt4]
                    conv_lhs =>
                      rw [hx4_mem,
                        Function.update_of_ne (by
                          simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                        Function.update_of_ne (by simp only [cfgLenB_eq_add]; omega)]
                    rcases eq_or_ne B lhsI with rfl | hne
                    · rw [Function.update_self, wr_ite_true ⟨x.regs rQTail, by omega,
                        by rw [hq_at _ (by omega)]; simp⟩]
                    · rw [Function.update_of_ne (by omega), hx3_mem,
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                        hI.gen_iff B hB]
                      have hiff : (∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = B) ↔
                          (∃ idx < x.regs rQTail + 1, x4.mem (cfgQueueB g + idx) = B) := by
                        constructor
                        · rintro ⟨idx, hidx, hEq⟩
                          exact ⟨idx, by omega,
                            by rw [hq_at idx (by omega), wr_ite_false (by omega)]; exact hEq⟩
                        · rintro ⟨idx, hidx, hEq⟩
                          rw [hq_at idx hidx] at hEq
                          by_cases he : idx = x.regs rQTail
                          · rw [wr_ite_true he] at hEq; exact absurd hEq.symm hne
                          · rw [wr_ite_false he] at hEq; exact ⟨idx, by omega, hEq⟩
                      simp [hiff]
                  sound_gen := fun B hB hBg => by
                    rcases eq_or_ne B lhsI with rfl | hne
                    · rw [hx4_mem, Function.update_of_ne (by
                      simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                        Function.update_self]
                      refine ⟨ActiveGen.rule rI_val hact fun C hC =>
                          (hI.sound_gen C (hrhs_gen C hC).1 (hrhs_gen C hC).2).1,
                        Nat.min_le_left _ _, fun hdt => ?_⟩
                      have hrm : (cfgValidRules g)[rI_val] ∈ cfgValidRules g :=
                        List.getElem_mem hrI_lt
                      let cr := decodeValidRule g ((cfgValidRules g)[rI_val]) hrm
                      have hcr_mem : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
                      have hcr_in : cr.input = ⟨lhsI, hB⟩ := by
                        apply Fin.ext
                        dsimp only
                        dsimp only [lhsI]
                        rw [List.getD_eq_getElem _ _ hrI_lt]
                        exact decodeValidRule_input g _ hrm
                      obtain ⟨wB, hwB, hminB⟩ := derives_of_rule_rhs g hcr_mem
                        (fun C => x.mem (cfgLenB g + C)) fun C hC => by
                          have hC' :
                              C.val ∈ ruleRHSNTs ((cfgValidRules g).getD rI_val (0, [])) := by
                            rw [List.getD_eq_getElem _ _ hrI_lt]
                            exact (decodeValidRule_rhsNT_mem_iff g hrm C).mp hC
                          exact (hI.sound_gen C.val C.isLt (hrhs_gen C.val hC').2).2.2 hdt
                      refine ⟨wB, hcr_in ▸ hwB, ?_⟩
                      rw [← hminB]
                      have hsum_full := hsum_active_eq rI_val hrI_lt hact
                      rw [hx3_mem, Function.update_self] at hsum_full
                      rw [hsum_full, hcnt_eq, Nat.add_assoc,
                        ← filter_mem_append_singleton_sum _ _ A hpop_A_not
                          (fun C => x.mem (cfgLenB g + C)),
                        filter_mem_all_eq _ _ hrhs_in_popA]
                      congr 1
                      have hsum0 :=
                        decodeValidRule_sum_len g hrm (fun C => x.mem (cfgLenB g + C))
                      have hsum1 : (ruleRHSTerms (cfgValidRules g)[rI_val]).length +
                          ((ruleRHSNTs (cfgValidRules g)[rI_val]).map
                            fun C => x.mem (cfgLenB g + C)).sum =
                          (ruleRHSTerms ((cfgValidRules g).getD rI_val (0, []))).length +
                          ((ruleRHSNTs ((cfgValidRules g).getD rI_val (0, []))).map
                            fun C => x.mem (cfgLenB g + C)).sum := by
                        rw [← List.getD_eq_getElem _ _ hrI_lt]
                      exact (hsum0.trans hsum1).symm
                    · rw [hx4_mem, Function.update_of_ne (by
                      simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                        Function.update_of_ne (by simp only [cfgLenB_eq_add]; omega),
                        Function.update_of_ne (by omega), hx3_mem,
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add,
                            cfgRemB_eq_work]; omega)] at hBg
                      rw [hlen_old B hB hBg]
                      exact hI.sound_gen B hB hBg
                  rem_inactive := fun rIdx hrIdx hna => by
                    rw [hx4_mem,
                      Function.update_of_ne (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                          cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by
                        simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                      hx3_mem, Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                      Function.update_of_ne (show cfgRemB g + rIdx ≠ cfgRemB g + rI_val from
                        fun h => hna ((by omega : rIdx = rI_val) ▸ hact))]
                    exact hI.rem_inactive rIdx hrIdx hna
                  rem_active := fun rIdx hrIdx hact' => by
                    dsimp only; rw [hpop4, hx4_mem,
                      Function.update_of_ne (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                          cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by
                        simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
                    exact hrem_active_eq rIdx hrIdx hact'
                  sum_le := fun rIdx hrIdx => by
                    rw [hx4_mem,
                      Function.update_of_ne (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                      Function.update_of_ne (by simp only [cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                      Function.update_of_ne (by simp only [cfgGenB_eq_add]; omega), hx3_mem]
                    rcases eq_or_ne rIdx rI_val with rfl | hne
                    · rw [Function.update_self]; exact Nat.min_le_left _ _
                    · rw [Function.update_of_ne (by omega),
                        Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega)]
                      exact hI.sum_le rIdx hrIdx
                  sum_active := fun rIdx hrIdx hact' => by
                    dsimp only
                    rw [hpop4, hlen_old A hA_lt hA_gen]
                    conv_lhs =>
                      rw [hx4_mem,
                        Function.update_of_ne (by
                          simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                        Function.update_of_ne (by
                          simp only [cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                        Function.update_of_ne (by simp only [cfgGenB_eq_add]; omega)]
                    have hmap : (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                        decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                        fun B => x4.mem (cfgLenB g + B)) =
                      (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                        decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                        fun B => x.mem (cfgLenB g + B)) :=
                      List.map_congr_left fun B hB => by
                        simp only [List.mem_filter, decide_eq_true_eq, List.mem_map,
                          List.mem_range] at hB
                        obtain ⟨_, idx, hidx, hEq⟩ := hB
                        have hBlt : B < g.numNT + 1 :=
                          hEq ▸ hI.q_lt idx (by have := hI.qh_lt_qt; omega)
                        have hBgen : x.mem (cfgGenB g + B) = 1 := by
                          rw [hI.gen_iff B hBlt,
                            wr_ite_true ⟨idx, by have := hI.qh_lt_qt; omega, hEq⟩]
                        exact hlen_old B hBlt hBgen
                    rw [hmap]
                    exact hsum_active_eq rIdx hrIdx hact'
                  ready_enqueued := fun rIdx hrIdx hact' h0 => by
                    have hlhs_r : ((cfgValidRules g).getD rIdx (0, [])).1 < g.numNT + 1 := by
                      rw [List.getD_eq_getElem _ _ hrIdx]
                      exact cfgValidRules_lhs_lt g (List.getElem_mem hrIdx)
                    rw [hx4_mem,
                      Function.update_of_ne (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                          cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by
                        simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by
                        simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega)] at h0
                    rw [hx4_mem,
                      Function.update_of_ne (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                      Function.update_of_ne (by simp only [cfgLenB_eq_add]; omega)]
                    rcases eq_or_ne ((cfgValidRules g).getD rIdx (0, [])).1 lhsI with hEq | hne
                    · rw [hEq, Function.update_self]
                    · rw [Function.update_of_ne (by omega), hx3_mem,
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega),
                        Function.update_of_ne (by
                          simp only [cfgGenB_eq_add, cfgSumB_eq_add, cfgRemB_eq_work]; omega)]
                      have hneR : rIdx ≠ rI_val := fun h => hne (by subst h; rfl)
                      rw [hx3_mem, Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                        Function.update_of_ne (by omega)] at h0
                      exact hI.ready_enqueued rIdx hrIdx hact' h0 },
                fun idx hidx => by
                  rw [hq_at idx (by have := hI.qh_lt_qt; omega),
                    wr_ite_false (by have := hI.qh_lt_qt; omega)],
                fun a ha => by
                  rw [hx4_mem,
                    Function.update_of_ne
                      (by
                        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                          cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                    Function.update_of_ne (by
                      simp only [cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add,
                        cfgRemB_eq_work]; omega),
                    Function.update_of_ne (by
                      simp only [cfgGenB_eq_add, cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                    hx3_mem, Function.update_of_ne (by
                      simp only [cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                    Function.update_of_ne (by simp only [cfgRemB_eq_work]; omega)],
                hx4_fr⟩
            · -- Already enqueued (`gen[lhsI] = 1`): takes `else` branch.
              have hce1 : ¬ (Cond.eq rTmp2 cZero).Holds x3a := by
                rw [Cond.holds_eq]; wram_simp [x3a, x3, hx2_fr cZero (by decide), hR.rcZero, hgen0]
              let x4 := x3a.set rJ (x.regs rJ)
              have h4_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x3a x4 1 := by
                wram_exec [x3a, x3, hx2_j]
              have hgen1 : x.mem (cfgGenB g + lhsI) = 1 := by
                have := hI.gen_iff lhsI hlhs_lt
                split_ifs at this
                · exact this
                · exact absurd this hgen0
              have hx4_mem : x4.mem = x3.mem := rfl
              have hx4_fr : ∀ r : Fin 37, r.val < 27 → x4.regs r = x.regs r := fun r hr => by
                simp (disch := decide) only [x4, x3a, wr_set_regs_lt27 hr]
                exact hx3_fr r hr
              have habove : ∀ a, cfgGenB g ≤ a → x4.mem a = x.mem a := fun a ha => by
                rw [hx4_mem, hx3_mem,
                  Function.update_of_ne (by simp only [cfgGenB_eq_add] at ha; omega),
                  Function.update_of_ne (by
                    simp only [cfgGenB_eq_add, cfgSumB_eq_add] at ha; omega)]
              have hpop4 : ((List.range qh).map fun idx => x4.mem (cfgQueueB g + idx)) =
                  (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) :=
                List.map_congr_left fun idx _ => hpop_mem_eq idx (by simp at *; omega)
              refine ⟨x4, ((h3a_ex.seq (h4_ex.branch_neg hce1)).branch_pos hce0).mono (by omega),
                by wram_simp [x4, x3a, x3, hx2_qh], by wram_simp [x4, x3a, x3, hx2_cur],
                by wram_simp [x4], by wram_simp [x4, x3a, x3, hx2_je],
                { qh_lt_qt := by wram_simp [x4, x3a, x3, hx2_qt]; exact hI.qh_lt_qt
                  qt_le_m := by wram_simp [x4, x3a, x3, hx2_qt]; exact hI.qt_le_m
                  q_at_qh := (hpop_mem_eq qh (by omega)).trans hI.q_at_qh
                  q_lt := fun idx hidx => by
                    rw [habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)]
                    exact hI.q_lt idx (by simpa [x4, x3a, x3, hx2_qt] using hidx)
                  q_nodup := fun i hi' k hk' hik => by
                    rw [habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                      habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)] at hik
                    exact hI.q_nodup i (by simpa [x4, x3a, x3, hx2_qt] using hi')
                      k (by simpa [x4, x3a, x3, hx2_qt] using hk') hik
                  gen_iff := fun B hB => by
                    rw [habove _ (by omega), hI.gen_iff B hB]
                    have hqt4 : x4.regs rQTail = x.regs rQTail := by wram_simp [x4, x3a, x3, hx2_qt]
                    have hq4 : ∀ idx, x4.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx) :=
                      fun idx => habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)
                    simp only [hqt4, hq4]
                  sound_gen := fun B hB hBg => by
                    rw [habove _ (by omega)] at hBg
                    rw [habove _ (by simp only [cfgLenB_eq_add]; omega)]
                    exact hI.sound_gen B hB hBg
                  rem_inactive := fun rIdx hrIdx hna => by
                    rw [hx4_mem, hx3_mem,
                      Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                      Function.update_of_ne (show cfgRemB g + rIdx ≠ cfgRemB g + rI_val from
                        fun h => hna ((by omega : rIdx = rI_val) ▸ hact))]
                    exact hI.rem_inactive rIdx hrIdx hna
                  rem_active := fun rIdx hrIdx hact' => by
                    dsimp only; rw [hpop4, hx4_mem]; exact hrem_active_eq rIdx hrIdx hact'
                  sum_le := fun rIdx hrIdx => by
                    rw [hx4_mem, hx3_mem]
                    rcases eq_or_ne rIdx rI_val with rfl | hne
                    · rw [Function.update_self]; exact Nat.min_le_left _ _
                    · rw [Function.update_of_ne (by omega),
                        Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega)]
                      exact hI.sum_le rIdx hrIdx
                  sum_active := fun rIdx hrIdx hact' => by
                    dsimp only
                    rw [hpop4, habove (cfgLenB g + A) (by simp only [cfgLenB_eq_add]; omega),
                      hx4_mem]
                    have hmap : (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                        decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                        fun B => x3.mem (cfgLenB g + B)) =
                      (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                        decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                        fun B => x.mem (cfgLenB g + B)) :=
                      List.map_congr_left fun B _ => habove _ (by simp only [cfgLenB_eq_add]; omega)
                    rw [hmap]; exact hsum_active_eq rIdx hrIdx hact'
                  ready_enqueued := fun rIdx hrIdx hact' h0 => by
                    rw [habove _ (by omega)]
                    rcases eq_or_ne rIdx rI_val with rfl | hne
                    · exact hgen1
                    · rw [hx4_mem, hx3_mem,
                      Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                        Function.update_of_ne (by omega)] at h0
                      exact hI.ready_enqueued rIdx hrIdx hact' h0 },
                hpop_mem_eq,
                fun a ha => by
                  rw [hx4_mem, hx3_mem, Function.update_of_ne (by
                    simp only [cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                    Function.update_of_ne (by simp only [cfgRemB_eq_work]; omega)],
                hx4_fr⟩
          · -- `remVal - 1 ≠ 0`: takes `else` branch.
            have hce0 : ¬ (Cond.eq rTmp2 cZero).Holds x3 := by
              rw [Cond.holds_eq]; wram_simp [x3, hx2_fr cZero (by decide), hR.rcZero, hrem0]
            let x4 := x3.set rJ (x.regs rJ)
            have h4_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x3 x4 1 := by
              wram_exec [x3, hx2_j]
            have hx4_mem : x4.mem = x3.mem := rfl
            have hx4_fr : ∀ r : Fin 37, r.val < 27 → x4.regs r = x.regs r := fun r hr =>
              (wr_set_regs_lt27 hr (by decide)).trans (hx3_fr r hr)
            have habove : ∀ a, cfgGenB g ≤ a → x4.mem a = x.mem a := fun a ha => by
              rw [hx4_mem, hx3_mem,
                Function.update_of_ne (by simp only [cfgGenB_eq_add] at ha; omega),
                Function.update_of_ne (by simp only [cfgGenB_eq_add, cfgSumB_eq_add] at ha; omega)]
            have hpop4 : ((List.range qh).map fun idx => x4.mem (cfgQueueB g + idx)) =
                (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) :=
              List.map_congr_left fun idx _ => hpop_mem_eq idx (by simp at *; omega)
            refine ⟨x4, (h4_ex.branch_neg hce0).mono (by omega),
              by wram_simp [x4, x3, hx2_qh], by wram_simp [x4, x3, hx2_cur],
              by wram_simp [x4], by wram_simp [x4, x3, hx2_je],
              { qh_lt_qt := by wram_simp [x4, x3, hx2_qt]; exact hI.qh_lt_qt
                qt_le_m := by wram_simp [x4, x3, hx2_qt]; exact hI.qt_le_m
                q_at_qh := (hpop_mem_eq qh (by omega)).trans hI.q_at_qh
                q_lt := fun idx hidx => by
                  rw [habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)]
                  exact hI.q_lt idx (by simpa [x4, x3, hx2_qt] using hidx)
                q_nodup := fun i hi' k hk' hik => by
                  rw [habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega),
                    habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)] at hik
                  exact hI.q_nodup i (by simpa [x4, x3, hx2_qt] using hi')
                    k (by simpa [x4, x3, hx2_qt] using hk') hik
                gen_iff := fun B hB => by
                  rw [habove _ (by omega), hI.gen_iff B hB]
                  have hqt4 : x4.regs rQTail = x.regs rQTail := by wram_simp [x4, x3, hx2_qt]
                  have hq4 : ∀ idx, x4.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx) :=
                    fun idx => habove _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add]; omega)
                  simp only [hqt4, hq4]
                sound_gen := fun B hB hBg => by
                  rw [habove _ (by omega)] at hBg
                  rw [habove _ (by simp only [cfgLenB_eq_add]; omega)]
                  exact hI.sound_gen B hB hBg
                rem_inactive := fun rIdx hrIdx hna => by
                  rw [hx4_mem, hx3_mem,
                    Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                    Function.update_of_ne (show cfgRemB g + rIdx ≠ cfgRemB g + rI_val from
                      fun h => hna ((by omega : rIdx = rI_val) ▸ hact))]
                  exact hI.rem_inactive rIdx hrIdx hna
                rem_active := fun rIdx hrIdx hact' => by
                  dsimp only; rw [hpop4, hx4_mem]; exact hrem_active_eq rIdx hrIdx hact'
                sum_le := fun rIdx hrIdx => by
                  rw [hx4_mem, hx3_mem]
                  rcases eq_or_ne rIdx rI_val with rfl | hne
                  · rw [Function.update_self]; exact Nat.min_le_left _ _
                  · rw [Function.update_of_ne (by omega),
                      Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega)]
                    exact hI.sum_le rIdx hrIdx
                sum_active := fun rIdx hrIdx hact' => by
                  dsimp only
                  rw [hpop4, habove (cfgLenB g + A) (by simp only [cfgLenB_eq_add]; omega), hx4_mem]
                  have hmap : (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                      decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                      fun B => x3.mem (cfgLenB g + B)) =
                    (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter fun B =>
                      decide (B ∈ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx))).map
                      fun B => x.mem (cfgLenB g + B)) :=
                    List.map_congr_left fun B _ => habove _ (by simp only [cfgLenB_eq_add]; omega)
                  rw [hmap]; exact hsum_active_eq rIdx hrIdx hact'
                ready_enqueued := fun rIdx hrIdx hact' h0 => by
                  rw [habove _ (by omega)]
                  rcases eq_or_ne rIdx rI_val with rfl | hne
                  · rw [hx4_mem, hx3_mem,
                    Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                      Function.update_self] at h0
                    exact absurd h0 hrem0
                  · rw [hx4_mem, hx3_mem,
                    Function.update_of_ne (by simp only [cfgSumB_eq_add]; omega),
                      Function.update_of_ne (by omega)] at h0
                    exact hI.ready_enqueued rIdx hrIdx hact' h0 },
              hpop_mem_eq,
              fun a ha => by
                rw [hx4_mem, hx3_mem, Function.update_of_ne (by
                  simp only [cfgSumB_eq_add, cfgRemB_eq_work]; omega),
                  Function.update_of_ne (by simp only [cfgRemB_eq_work]; omega)],
              hx4_fr⟩
        obtain ⟨x4, hx4_ex, hx4_qh, hx4_cur, hx4_j, hx4_je, hx4_I, hx4_pop, hx4_low, hx4_fr⟩ :=
          henq_ex
        let x5 := x4.set rJ (((List.range A).map fun B => (cfgNTOccList g B).length).sum + (j + 1))
        have h5_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ + cOne ]) x4 x5 1 := by
          have hrJ4 : x4.regs rJ =
              ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j := hx4_j.trans hrJ
          have hadd : ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j + 1 =
              ((List.range A).map fun B => (cfgNTOccList g B).length).sum + (j + 1) := by omega
          wram_exec [hrJ4, hx4_fr cOne (by decide), hR.rcOne, hfit_j1, hadd]
        have htot : ExecWithin w genBFSInnerBody x x5 36 := by
          have hinner := h1_ex.seq (hx2_ex.seq (h3_ex.seq hx4_ex))
          exact (h0_ex.seq (((hinner.branch_pos hc_lt).branch_pos hc_pos).seq h5_ex)).mono
            (by omega)
        refine ⟨x5, htot, by wram_simp [x5, hx4_qh], by wram_simp [x5, hx4_cur],
          by wram_simp [x5], by wram_simp [x5, hx4_je, hrJE],
          { qh_lt_qt := by wram_simp [x5]; exact hx4_I.qh_lt_qt
            qt_le_m := by wram_simp [x5]; exact hx4_I.qt_le_m
            q_at_qh := hx4_I.q_at_qh
            q_lt := by wram_simp [x5]; exact hx4_I.q_lt
            q_nodup := by wram_simp [x5]; exact hx4_I.q_nodup
            gen_iff := by wram_simp [x5]; exact hx4_I.gen_iff
            sound_gen := hx4_I.sound_gen
            rem_inactive := hx4_I.rem_inactive
            rem_active := hx4_I.rem_active
            sum_le := hx4_I.sum_le
            sum_active := hx4_I.sum_active
            ready_enqueued := hx4_I.ready_enqueued },
          hx4_pop, hx4_low, fun r hr => (wr_set_regs_lt27 hr (by decide)).trans (hx4_fr r hr)⟩
      · -- Inactive rule: `remVal = sNT + 1`, so `0 < remVal` holds and `remVal < sNT + 1` is false.
        have hrem_eq : remVal = cfgTotalNTOcc g + 1 := hI.rem_inactive rI_val hrI_lt hact
        have hc_pos : (Cond.lt cZero rTmp1).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0, hR.rcZero]; omega
        have hc_nlt : ¬ (Cond.lt rTmp1 rTmp2).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0]; omega
        let x1 := x0.set rJ (x.regs rJ)
        have h1_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x0 x1 1 := by
          wram_exec [x0]
        let x2 := x1.set rJ (((List.range A).map fun B => (cfgNTOccList g B).length).sum + (j + 1))
        have h2_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ + cOne ]) x1 x2 1 := by
          have hadd : ((List.range A).map fun B => (cfgNTOccList g B).length).sum + j + 1 =
              ((List.range A).map fun B => (cfgNTOccList g B).length).sum + (j + 1) := by omega
          wram_exec [x1, x0, hrJ, hR.rcOne, hfit_j1, hadd]
        have hcnt_same : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
            ((cfgNTOccList g A).take (j + 1)).count rIdx =
              ((cfgNTOccList g A).take j).count rIdx := by
          intro rIdx _ hact'
          rw [count_take_succ _ hj_lt]
          have hget : (cfgNTOccList g A)[j]'hj_lt = rI_val := by
            dsimp only [rI_val]; rw [List.getD_eq_getElem _ _ hj_lt]
          have hne : rI_val ≠ rIdx := fun h => hact (h ▸ hact')
          have hbeq : (rI_val == rIdx) = false := beq_false_of_ne hne
          simp [hget, hbeq]
        refine ⟨x2, (h0_ex.seq (((h1_ex.branch_neg hc_nlt).branch_pos hc_pos).seq h2_ex)).mono
            (by omega),
          by wram_simp [x2, x1, x0, hqh], by wram_simp [x2, x1, x0, hcur],
          by wram_simp [x2], by wram_simp [x2, x1, x0, hrJE],
          { qh_lt_qt := by wram_simp [x2, x1, x0]; exact hI.qh_lt_qt
            qt_le_m := by wram_simp [x2, x1, x0]; exact hI.qt_le_m
            q_at_qh := hI.q_at_qh
            q_lt := by wram_simp [x2, x1, x0]; exact hI.q_lt
            q_nodup := by wram_simp [x2, x1, x0]; exact hI.q_nodup
            gen_iff := by wram_simp [x2, x1, x0]; exact hI.gen_iff
            sound_gen := hI.sound_gen
            rem_inactive := hI.rem_inactive
            rem_active := fun rIdx hrIdx hact' => by
              dsimp only; rw [hcnt_same rIdx hrIdx hact']; exact hI.rem_active rIdx hrIdx hact'
            sum_le := hI.sum_le
            sum_active := fun rIdx hrIdx hact' => by
              dsimp only; rw [hcnt_same rIdx hrIdx hact']; exact hI.sum_active rIdx hrIdx hact'
            ready_enqueued := hI.ready_enqueued },
          fun _ _ => rfl, fun _ _ => rfl, fun r hr => by
            simp (disch := decide) only [x2, x1, x0, wr_set_regs_lt27 hr]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_qh, hx₁_cur, hx₁_j, hx₁_je, hx₁_I, hx₁_pop, hx₁_low, hx₁_fr⟩ := hstep
    obtain ⟨y, hy_ex, hy_L, hy_R, hy_qh, hy_I, hy_pop, hy_low, hy_fr⟩ :=
      ih (j + 1) x₁ (by omega) (hL.of_eq_below hx₁_low)
        (hR.of_eq_lt25 fun r hr => hx₁_fr r (by omega)) hx₁_qh hx₁_cur hx₁_j hx₁_je hx₁_I
    have hlt_loop : (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_L, hy_R, hy_qh, hy_I,
      fun idx hidx => (hy_pop idx hidx).trans (hx₁_pop idx hidx),
      fun a ha => (hy_low a ha).trans (hx₁_low a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

private def remOccSum (g : CFGInstance) (popped : List ℕ) : ℕ :=
  (((List.range (g.numNT + 1)).filter fun B => decide (B ∉ popped)).map
    fun B => (cfgNTOccList g B).length).sum

private theorem genBFSOuterLoop_spec (g : CFGInstance) (dropTerm : Bool) (σ : ℕ) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem : ℕ) (x : Data 37) (_ : x.regs rQHead + rem = g.numNT + 1),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      GenBFSInv g dropTerm σ x →
      let popped := (List.range (x.regs rQHead)).map fun idx => x.mem (cfgQueueB g + idx)
      ∃ y, ExecWithin w (.loop (.lt rQHead rQTail) genBFSOuterBody) x y
          (12 * rem + 38 * remOccSum g popped + 2) ∧
        CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
        y.regs rQHead = y.regs rQTail ∧
        GenBFSInv g dropTerm σ y ∧
        (∀ a < cfgWorkBase g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r)
  | 0, x, hrem, hL, hR, hI => by
    have hqt : x.regs rQHead = x.regs rQTail := by
      have := hI.qh_le_qt; have := hI.qt_le_m; omega
    have hend : ¬ (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hL, hR, hqt, hI,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, x, hrem, hL, hR, hI => by
    dsimp only
    by_cases hlt : x.regs rQHead < x.regs rQTail
    · let qh := x.regs rQHead
      let A := x.mem (cfgQueueB g + qh)
      have hA_lt : A < g.numNT + 1 := hI.q_lt qh hlt
      have hwb := cfgReachB_add_le_wordBound g
      have hocc := cfgTotalOcc_le g
      let offA := ((List.range A).map fun B => (cfgNTOccList g B).length).sum
      let L_A := (cfgNTOccList g A).length
      have hoff_end : ((List.range (A + 1)).map fun B => (cfgNTOccList g B).length).sum =
          offA + L_A := by
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, offA, L_A]
      have hm_off : x.mem (cfgOccOffB g + A) = offA := hL.mem_occOff A (by omega)
      have hm_end : x.mem (cfgOccOffB g + A + 1) = offA + L_A := by
        rw [show cfgOccOffB g + A + 1 = cfgOccOffB g + (A + 1) by omega,
          hL.mem_occOff (A + 1) (by omega), hoff_end]
      have hfit_q : Fits w (cfgQueueB g + qh) := hfit.of_le (by
        simp only [cfgReachB_eq_add] at hwb; omega)
      have hfit_qh1 : Fits w (qh + 1) := hfit.of_le (by
        simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
      have hfit_oo : Fits w (cfgOccOffB g + A) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgOccOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      have hfit_oo1 : Fits w (cfgOccOffB g + A + 1) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgOccOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      let x0 := ((((((x.set rAddr (cfgQueueB g + qh)).set rCur A).set rQHead (qh + 1)).set
        rAddr (cfgOccOffB g + A)).set rJ offA).set rAddr (cfgOccOffB g + A + 1)).set
        rJEnd (offA + L_A)
      have h0_ex : ExecWithin (B := .standard) w
          (ram[ rAddr ← rQueueB + rQHead; rCur ← *rAddr;
                rQHead ← rQHead + cOne;
                rAddr ← rOccOffB + rCur; rJ ← *rAddr;
                rAddr ← rAddr + cOne; rJEnd ← *rAddr ]) x x0 7 := by
        have hqh_eq : x.regs rQHead = qh := rfl
        have hA_eq : x.mem (cfgQueueB g + qh) = A := rfl
        wram_exec [hR.rQueueB, hR.rcOne, hR.rOccOffB, hqh_eq, hA_eq, hm_off, hm_end,
          hfit_q, hfit_qh1, hfit_oo, hfit_oo1]
      have hx0_fr : ∀ r : Fin 37, r.val < 27 → x0.regs r = x.regs r := fun r hr => by
        simp (disch := decide) only [x0, wr_set_regs_lt27 hr]
      have hI0 : GenBFSInnerInv g dropTerm σ qh A 0 x0 :=
        { qh_lt_qt := by wram_simp [x0]; omega
          qt_le_m := by wram_simp [x0]; exact hI.qt_le_m
          q_at_qh := rfl
          q_lt := by wram_simp [x0]; exact hI.q_lt
          q_nodup := by wram_simp [x0]; exact hI.q_nodup
          gen_iff := by wram_simp [x0]; exact hI.gen_iff
          sound_gen := hI.sound_gen
          rem_inactive := hI.rem_inactive
          rem_active := fun rIdx hrIdx hact => by
            dsimp only; simp only [List.take_zero, List.count_nil, Nat.sub_zero]
            exact hI.rem_active rIdx hrIdx hact
          sum_le := hI.sum_le
          sum_active := fun rIdx hrIdx hact => by
            dsimp only; simp only [List.take_zero, List.count_nil, Nat.zero_mul, Nat.add_zero]
            exact hI.sum_active rIdx hrIdx hact
          ready_enqueued := hI.ready_enqueued }
      obtain ⟨x₁, hx₁_ex, hx₁_L, hx₁_R, hx₁_qh, hx₁_I, hx₁_pop, hx₁_low, hx₁_fr⟩ :=
        genBFSInnerLoop_spec g dropTerm σ qh A hA_lt hfit L_A 0 x0 (by omega) hL
          (hR.of_eq_lt25 fun r hr => hx0_fr r (by omega))
          (by wram_simp [x0]) (by wram_simp [x0]) (by wram_simp [x0]; rfl) (by wram_simp [x0]; rfl)
          hI0
      obtain ⟨y, hy_ex, hy_L, hy_R, hy_eq, hy_I, hy_low, hy_fr⟩ :=
        genBFSOuterLoop_spec g dropTerm σ hfit rem x₁ (by rw [hx₁_qh]; omega) hx₁_L hx₁_R hx₁_I
      have hA_not : A ∉ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) := by
        intro hmem; obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hmem
        simp only [List.mem_range] at hidx
        have := hI.q_nodup idx (by omega) qh (by omega) hEq
        omega
      have hpop_eq : (List.range (x₁.regs rQHead)).map (fun idx => x₁.mem (cfgQueueB g + idx)) =
          (List.range qh).map (fun idx => x.mem (cfgQueueB g + idx)) ++ [A] := by
        rw [hx₁_qh, List.range_succ, List.map_append, List.map_singleton,
          hx₁_pop qh (by omega)]
        congr 1
        exact List.map_congr_left fun idx hidx => hx₁_pop idx (by simp at hidx; omega)
      have hrem_sum : remOccSum g ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) =
          remOccSum g ((List.range (x₁.regs rQHead)).map fun idx => x₁.mem (cfgQueueB g + idx)) +
          L_A := by
        rw [hpop_eq]
        exact sum_range_filter_not_mem (g.numNT + 1) (fun B => (cfgNTOccList g B).length) _ A
          hA_lt hA_not
      have hlt_loop : (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; exact hlt
      have hbody : ExecWithin w genBFSOuterBody x x₁ (38 * L_A + 9) := by
        unfold genBFSOuterBody
        exact (h0_ex.seq hx₁_ex).mono (by omega)
      refine ⟨y, (hbody.loop_iter hlt_loop hy_ex).mono (by rw [hrem_sum]; omega),
        hy_L, hy_R, hy_eq, hy_I,
        fun a ha => (hy_low a ha).trans (hx₁_low a ha),
        fun r hr => (hy_fr r hr).trans ((hx₁_fr r hr).trans (hx0_fr r hr))⟩
    · have hqt : x.regs rQHead = x.regs rQTail := by have := hI.qh_le_qt; omega
      have hend : ¬ (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; omega
      exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hL, hR, hqt, hI,
        fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Top-Level Specification of `cfgGenBFSCode` (`O(|g|)` Instructions) -/

/-- Exact `O(|g|)` specification of `cfgGenBFSCode dropTerm`:
1. Computes `gen[A] = 1 ↔ ActiveGen g dropTerm σ A` for every `A < g.numNT + 1`.
2. When `dropTerm = false`, every generating `A` has `len[A] = min (a + 1, |w_A|)` for a concrete
   terminal derivation `A ⇒* w_A`, and every valid rule `r` with all RHS nonterminals generating
   has `rem[r] = 0` and `ruleSum[r] = min (a + 1, |terms(r)| + ∑_{B ∈ rhsNT(r)} len[B])`.
3. Runs in at most `50 * cfgSize g` instructions while preserving `CFGMemLayout g`,
   `CFGSetupRegs g`, and registers `< 27`. -/
theorem cfgGenBFSCode_spec (g : CFGInstance) (dropTerm : Bool) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) (x : Data 37)
    (hL : CFGMemLayout g x.mem) (hR : CFGSetupRegs g x)
    (hσ : dropTerm = true → x.regs rSigma < g.alphaSize) :
    let σ := x.regs rSigma
    ∃ y, ExecWithin w (cfgGenBFSCode dropTerm) x y (50 * cfgSize g) ∧
      CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
      (∀ a < cfgWorkBase g, y.mem a = x.mem a) ∧
      (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r) ∧
      (∀ A < g.numNT + 1,
        (y.mem (cfgGenB g + A) = 0 ∨ y.mem (cfgGenB g + A) = 1) ∧
        (y.mem (cfgGenB g + A) = 1 ↔ ActiveGen g dropTerm σ A)) ∧
      (∀ A (hA : A < g.numNT + 1), y.mem (cfgGenB g + A) = 1 →
        y.mem (cfgLenB g + A) ≤ g.alphaSize + 1 ∧
        (dropTerm = false → ∃ w : List (Fin g.alphaSize),
          g.toCFG.Derives [.nonterminal ⟨A, hA⟩] (w.map .terminal) ∧
            y.mem (cfgLenB g + A) = min (g.alphaSize + 1) w.length)) ∧
      (∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
        (y.mem (cfgRemB g + rIdx) = 0 ↔
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g dropTerm σ B)) ∧
      (∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
        y.mem (cfgRemB g + rIdx) = 0 →
        y.mem (cfgSumB g + rIdx) =
          min (g.alphaSize + 1)
            ((ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
              ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map
                fun B => y.mem (cfgLenB g + B)).sum)) := by
  dsimp only
  set σ := x.regs rSigma
  have hwb := cfgReachB_add_le_wordBound g
  have hRle := length_cfgValidRules_le g
  have hocc := cfgTotalOcc_le g
  -- Step 1: `rI ← cZero; loop (.lt rI rNumR) initRulesBody`
  let x1 := x.set rI 0
  have hx1_ex : ExecWithin (B := .standard) w (ram[ rI ← cZero ]) x x1 1 := by
    wram_exec [hR.rcZero]
  have hx1_fr : ∀ r : Fin 37, r.val < 27 → x1.regs r = x.regs r := fun r hr =>
    wr_set_regs_lt27 hr (by decide)
  obtain ⟨x2, hx2_ex, hx2_inv, hx2_low, hx2_fr⟩ :=
    initRulesLoop_spec g hfit (cfgValidRules g).length 0 x1 (by omega) hL
      (hR.of_eq_lt25 fun r hr => hx1_fr r (by omega)) (by wram_simp [x1])
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
  -- Step 2: `rI ← cZero; loop (.lt rI rNumNT) zeroGenBody`
  let x3 := x2.set rI 0
  have hx3_ex : ExecWithin (B := .standard) w (ram[ rI ← cZero ]) x2 x3 1 := by
    wram_exec [hx2_fr cZero (by decide), hx1_fr cZero (by decide), hR.rcZero]
  have hx3_fr : ∀ r : Fin 37, r.val < 27 → x3.regs r = x.regs r := fun r hr =>
    (wr_set_regs_lt27 hr (by decide)).trans ((hx2_fr r hr).trans (hx1_fr r hr))
  obtain ⟨x4, hx4_ex, hx4_gen, hx4_out, hx4_fr⟩ :=
    zeroGenLoop_spec g hfit (g.numNT + 1) 0 x3 (by omega)
      (hR.of_eq_lt25 fun r hr => hx3_fr r (by omega)) (by wram_simp [x3])
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hx4_fr_x : ∀ r : Fin 37, r.val < 27 → x4.regs r = x.regs r := fun r hr =>
    (hx4_fr r hr).trans (hx3_fr r hr)
  have hx4_low : ∀ a < cfgWorkBase g, x4.mem a = x.mem a := fun a ha =>
    (hx4_out a (Or.inl (by
      simp only [cfgGenB_eq_add, cfgSumB_eq_add, cfgRemB_eq_work]; omega))).trans (hx2_low a ha)
  have hx4_remSum : ∀ i < (cfgValidRules g).length,
      x4.mem (cfgRemB g + i) = (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length ∧
      x4.mem (cfgSumB g + i) =
        min (g.alphaSize + 1) (ruleRHSTerms ((cfgValidRules g).getD i (0, []))).length :=
    fun i hi => by
      rw [hx4_out _ (Or.inl (by simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega)),
        hx4_out _ (Or.inl (by simp only [cfgGenB_eq_add]; omega))]
      exact hx2_inv i hi
  -- Step 3: optional `disableTermLoop`
  have hstep3 : ∃ x5, ExecWithin w
      (if dropTerm then
        (ram[ rAddr ← rTermOffB + rSigma; rJ ← *rAddr;
              rAddr ← rAddr + cOne; rJEnd ← *rAddr ]).seq
          (Code.loop (.lt rJ rJEnd) disableTermBody)
      else ram[ rI ← rI ]) x4 x5 (8 * cfgTotalTermOcc g + 6) ∧
      (∀ rIdx < (cfgValidRules g).length, ¬ ruleActive g dropTerm σ rIdx →
        x5.mem (cfgRemB g + rIdx) = cfgTotalNTOcc g + 1) ∧
      (∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
        x5.mem (cfgRemB g + rIdx) =
          (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length) ∧
      (∀ rIdx < (cfgValidRules g).length,
        x5.mem (cfgSumB g + rIdx) =
          min (g.alphaSize + 1) (ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length) ∧
      (∀ A < g.numNT + 1, x5.mem (cfgGenB g + A) = 0) ∧
      (∀ a < cfgWorkBase g, x5.mem a = x.mem a) ∧
      (∀ r : Fin 37, r.val < 27 → x5.regs r = x.regs r) := by
    cases dropTerm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let x5 := x4.set rI (x4.regs rI)
      have hx5_ex : ExecWithin (B := .standard) w (ram[ rI ← rI ]) x4 x5 1 := by wram_exec []
      refine ⟨x5, hx5_ex.mono (by omega),
        fun rIdx hrIdx hna => absurd ⟨hrIdx, fun h => absurd h (by decide)⟩ hna,
        fun rIdx hrIdx _ => (hx4_remSum rIdx hrIdx).1,
        fun rIdx hrIdx => (hx4_remSum rIdx hrIdx).2, hx4_gen, hx4_low,
        fun r hr => (wr_set_regs_lt27 hr (by decide)).trans (hx4_fr_x r hr)⟩
    | true =>
      simp only [↓reduceIte]
      have hσ_lt : σ < g.alphaSize := hσ rfl
      have hL4 : CFGMemLayout g x4.mem := hL.of_eq_below hx4_low
      have hR4 : CFGSetupRegs g x4 := hR.of_eq_lt25 fun r hr => hx4_fr_x r (by omega)
      have hsig4 : x4.regs rSigma = σ := hx4_fr_x rSigma (by decide)
      let offS := ((List.range σ).map fun t => (cfgTermOccList g t).length).sum
      let L_S := (cfgTermOccList g σ).length
      have hLS_le : L_S ≤ cfgTotalTermOcc g := by
        rw [← sum_length_cfgTermOccList g]
        exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.mpr ⟨σ, List.mem_range.mpr hσ_lt, rfl⟩)
      have hoff_end : ((List.range (σ + 1)).map fun t => (cfgTermOccList g t).length).sum =
          offS + L_S := by
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, offS, L_S]
      have hm_to : x4.mem (cfgTermOffB g + σ) = offS := hL4.mem_termOff σ (by omega)
      have hm_te : x4.mem (cfgTermOffB g + σ + 1) = offS + L_S := by
        rw [show cfgTermOffB g + σ + 1 = cfgTermOffB g + (σ + 1) by omega,
          hL4.mem_termOff (σ + 1) (by omega), hoff_end]
      have hfit_to : Fits w (cfgTermOffB g + σ) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgTermOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      have hfit_to1 : Fits w (cfgTermOffB g + σ + 1) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgTermOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      let x4a := (((x4.set rAddr (cfgTermOffB g + σ)).set rJ offS).set
        rAddr (cfgTermOffB g + σ + 1)).set rJEnd (offS + L_S)
      have h4a_ex : ExecWithin (B := .standard) w
          (ram[ rAddr ← rTermOffB + rSigma; rJ ← *rAddr;
                rAddr ← rAddr + cOne; rJEnd ← *rAddr ]) x4 x4a 4 := by
        wram_exec [hR4.rTermOffB, hR4.rcOne, hsig4, hm_to, hm_te, hfit_to, hfit_to1]
      have hx4a_fr : ∀ r : Fin 37, r.val < 27 → x4a.regs r = x.regs r := fun r hr => by
        simp (disch := decide) only [x4a, wr_set_regs_lt27 hr]; exact hx4_fr_x r hr
      obtain ⟨x5, hx5_ex, hx5_rem, hx5_out, hx5_fr⟩ :=
        disableTermLoop_spec g hfit σ hσ_lt L_S 0 x4a (by omega) hL4
          (hR.of_eq_lt25 fun r hr => hx4a_fr r (by omega))
          (by wram_simp [x4a]; rfl) (by wram_simp [x4a]; rfl)
          (fun rIdx hrIdx => by
            simp only [List.take_zero, List.not_mem_nil, ↓reduceIte]
            exact (hx4_remSum rIdx hrIdx).1)
      refine ⟨x5, (h4a_ex.seq hx5_ex).mono (by omega),
        fun rIdx hrIdx hna => by
          rw [hx5_rem rIdx hrIdx, wr_ite_true]
          rw [mem_cfgTermOccList_iff g]
          refine ⟨hrIdx, ?_⟩
          by_contra hnot; exact hna ⟨hrIdx, fun _ => hnot⟩,
        fun rIdx hrIdx hact => by
          rw [hx5_rem rIdx hrIdx, wr_ite_false]
          rw [mem_cfgTermOccList_iff g]
          exact fun h => hact.2 rfl h.2,
        fun rIdx hrIdx => (hx5_out _ (Or.inr (by simp only [cfgSumB_eq_add]; omega))).trans
          (hx4_remSum rIdx hrIdx).2,
        fun A hA => (hx5_out _ (Or.inr (by
          simp only [cfgGenB_eq_add, cfgSumB_eq_add]; omega))).trans (hx4_gen A hA),
        fun a ha => (hx5_out a (Or.inl (by
          simp only [cfgRemB_eq_work]; omega))).trans (hx4_low a ha),
        fun r hr => (hx5_fr r hr).trans (hx4a_fr r hr)⟩
  obtain ⟨x5, hx5_ex, hx5_remI, hx5_remA, hx5_sum, hx5_gen, hx5_low, hx5_fr⟩ := hstep3
  -- Step 4: `rQHead ← cZero; rQTail ← cZero; rI ← cZero; seedQueueLoop`
  let x6 := ((x5.set rQHead 0).set rQTail 0).set rI 0
  have hx6_ex : ExecWithin (B := .standard) w
      (ram[ rQHead ← cZero; rQTail ← cZero; rI ← cZero ]) x5 x6 3 := by
    wram_exec [hx5_fr cZero (by decide), hR.rcZero]
  have hx6_fr : ∀ r : Fin 37, r.val < 27 → x6.regs r = x.regs r := fun r hr => by
    simp (disch := decide) only [x6, wr_set_regs_lt27 hr]; exact hx5_fr r hr
  obtain ⟨x7, hx7_ex, hx7_L, hx7_R, hx7_I, hx7_low, hx7_fr⟩ :=
    seedQueueLoop_spec g dropTerm σ hfit (cfgValidRules g).length 0 x6 (by omega)
      (hL.of_eq_below hx5_low) (hR.of_eq_lt25 fun r hr => hx6_fr r (by omega))
      (by wram_simp [x6]) (by wram_simp [x6]) (by wram_simp [x6])
      (fun _ hi => by simp [x6] at hi)
      (fun _ hi => by simp [x6] at hi)
      (fun A hA => by simp [x6, hx5_gen A hA])
      (fun A hA hAg => by simp [x6, hx5_gen A hA] at hAg)
      hx5_remI hx5_remA hx5_sum (fun _ hi => absurd hi (Nat.not_lt_zero _))
  -- Step 5: `genBFSOuterLoop`
  have hrem_sum_le : remOccSum g ((List.range (x7.regs rQHead)).map
      fun idx => x7.mem (cfgQueueB g + idx)) ≤ cfgTotalNTOcc g := by
    rw [← sum_length_cfgNTOccList g]
    unfold remOccSum
    have hfilt : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ),
        ((l.filter p).map f).sum ≤ (l.map f).sum := by
      intro l p f; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
    exact hfilt _ _ _
  have hqh_le_m : x7.regs rQHead ≤ g.numNT + 1 := hx7_I.qh_le_qt.trans hx7_I.qt_le_m
  obtain ⟨y, hy_ex, hy_L, hy_R, hy_eq, hy_I, hy_low, hy_fr⟩ :=
    genBFSOuterLoop_spec g dropTerm σ hfit ((g.numNT + 1) - x7.regs rQHead) x7
      (by omega) hx7_L hx7_R hx7_I
  have htot : ExecWithin w (cfgGenBFSCode dropTerm) x y (50 * cfgSize g) := by
    unfold cfgGenBFSCode
    exact (hx1_ex.seq (hx2_ex.seq (hx3_ex.seq (hx4_ex.seq (hx5_ex.seq
      (hx6_ex.seq (hx7_ex.seq hy_ex))))))).mono (by
        simp only [cfgSize_eq_sum]; omega)
  -- Completeness: since `y.regs rQHead = y.regs rQTail`, `popped = Q`!
  have hgen_compl : ∀ A, ActiveGen g dropTerm σ A →
      ∀ hA : A < g.numNT + 1, y.mem (cfgGenB g + A) = 1 := by
    intro A hact
    induction hact with
    | rule rIdx hact _ ih =>
      intro hlt
      have hrIdx : rIdx < (cfgValidRules g).length := hact.1
      have hrem0 : y.mem (cfgRemB g + rIdx) = 0 := by
        rw [hy_I.rem_active rIdx hrIdx hact, filter_not_mem_eq_zero_iff]
        intro B hB
        have hBlt : B < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx] at hB
          exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hB
        have hBg := ih B hB hBlt
        rw [hy_I.gen_iff B hBlt] at hBg
        split_ifs at hBg with hex
        obtain ⟨idx, hidx, hEq⟩ := hex
        rw [hy_eq]
        exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, hEq⟩
      exact hy_I.ready_enqueued rIdx hrIdx hact hrem0
  have hgen_iff : ∀ A < g.numNT + 1,
      (y.mem (cfgGenB g + A) = 0 ∨ y.mem (cfgGenB g + A) = 1) ∧
      (y.mem (cfgGenB g + A) = 1 ↔ ActiveGen g dropTerm σ A) := fun A hA => by
    refine ⟨by rw [hy_I.gen_iff A hA]; split_ifs <;> simp,
      ⟨fun h1 => (hy_I.sound_gen A hA h1).1, fun ha => hgen_compl A ha hA⟩⟩
  refine ⟨y, htot, hy_L, hy_R,
    fun a ha => (hy_low a ha).trans ((hx7_low a ha).trans (hx5_low a ha)),
    fun r hr => (hy_fr r hr).trans ((hx7_fr r hr).trans (hx6_fr r hr)),
    hgen_iff,
    fun A hA h1 => (hy_I.sound_gen A hA h1).2,
    fun rIdx hrIdx hact => by
      rw [hy_I.rem_active rIdx hrIdx hact, filter_not_mem_eq_zero_iff]
      constructor
      · intro hall B hB
        have hBlt : B < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx] at hB
          exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hB
        obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp (hall B hB)
        simp only [List.mem_range] at hidx
        have h1 : y.mem (cfgGenB g + B) = 1 := by
          rw [hy_I.gen_iff B hBlt, wr_ite_true ⟨idx, by omega, hEq⟩]
        exact (hgen_iff B hBlt).2.mp h1
      · intro hall B hB
        have hBlt : B < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx] at hB
          exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hB
        have h1 := (hgen_iff B hBlt).2.mpr (hall B hB)
        rw [hy_I.gen_iff B hBlt] at h1
        split_ifs at h1 with hex
        obtain ⟨idx, hidx, hEq⟩ := hex
        rw [hy_eq]; exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, hEq⟩,
    fun rIdx hrIdx hact h0 => by
      have hall : ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
          B ∈ (List.range (y.regs rQHead)).map fun idx => y.mem (cfgQueueB g + idx) := by
        rw [hy_I.rem_active rIdx hrIdx hact, filter_not_mem_eq_zero_iff] at h0
        exact h0
      have hs := hy_I.sum_active rIdx hrIdx hact
      dsimp only at hs
      rw [hs, filter_mem_all_eq _ _ hall]⟩

end Papers.arxiv_1512_08168
