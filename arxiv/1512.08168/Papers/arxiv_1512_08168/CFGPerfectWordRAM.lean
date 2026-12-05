module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.CFGReachBFSWordRAM

import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Exact `O(|Σ| · |g|)` Word-RAM Algorithm for CFG Always-Perfect-Pangram (Corollary 7.2)

Standard-basis Word-RAM implementation and complete verification of **Corollary 7.2**
(`main.tex:495-506`): given a context-free grammar `g` in its `O(|g|)`-word CSR incidence
representation `encodeCFGWordRAM g`, `cfgAlwaysPerfectPangramProgram` decides `L(g) ⊆ E_Σ`
(`CFGAlwaysPerfectPangram`) in `O(|Σ| · |g|)` instructions under `w ≥ logWidth 6 (cfgSize g)`.

After running `cfgAlwaysPangramCode` (`O(|Σ| · |g|)`), if `L(g) ⊆ P_Σ` holds, the algorithm
runs `cfgGenBFSCode false` (`O(|g|)`) to compute `gen[A]`, `rem[r]`, and capped bottom-up
lengths `len[A]` and `ruleSum[r]`, and then performs a single `O(|g|)` reachability BFS over
`GenReach` nonterminals checking `len[S] = |Σ|` and `ruleSum[r] = len[A]` for every generating
rule of every useful nonterminal.

## Main definitions

* `cfgAlwaysPerfectPangramCode`, `cfgAlwaysPerfectPangramProgram`: standard-basis Word-RAM
  program for **Corollary 7.2**.

## Main results

* `cfgAlwaysPerfectPangramCode_spec`: exact `O(|Σ| · |g|)` step bound and decision soundness
  and completeness.
* `cfgAlwaysPerfectPangram_uniformDecidableInTimeLogWord`,
  `cfgAlwaysPerfectPangram_uniformDecidableInO`: uniform `O(|Σ| · |g|)` Word-RAM certificates
  for **Corollary 7.2**.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM CFGWRReg

/-! ### Top-Level Corollary 7.2 Word-RAM Code -/

/-- Length-consistency phase (`O(|g|)` instructions), invoked when `g ∈ CFGAlwaysPangram` and
`g.IsGenerating S`. -/
private def reachUniqueLenCode : Code .standard 37 :=
  (ram[ rAddr ← rLenB + rInit; rTmp1 ← *rAddr ]).seq
  ((Code.branch (.eq rTmp1 rAlpha) (ram[ rI ← rI ]) (ram[ rOut ← cZero ])).seq
  ((ram[ rI ← cZero ]).seq
  ((Code.loop (.lt rI rNumNT) zeroReachBody).seq
  ((ram[ rAddr ← rReachB + rInit; *rAddr ← cOne;
         rQHead ← cZero; rQTail ← cOne;
         rAddr ← rQueueB; *rAddr ← rInit ]).seq
    (Code.loop (.lt rQHead rQTail) reachBFSOuterBody)))))

/-- Corollary 7.2 Word-RAM code (`O(|Σ| · |g|)` instructions). -/
def cfgAlwaysPerfectPangramCode : Code .standard 37 :=
  cfgAlwaysPangramCode.seq
    (Code.branch (.eq rOut cOne)
      ((cfgGenBFSCode false).seq
        ((ram[ rAddr ← rGenB + rInit; rTmp1 ← *rAddr ]).seq
          (Code.branch (.eq rTmp1 cOne) reachUniqueLenCode (ram[ rI ← rI ]))))
      (ram[ rOut ← cZero ]))

/-- Flat Word-RAM program for Corollary 7.2 (`L(g) ⊆ E_Σ` in `O(|Σ| · |g|)` time). -/
def cfgAlwaysPerfectPangramProgram : Program .standard 37 :=
  cfgAlwaysPerfectPangramCode.program rOut

/-! ### Top-Level Specification of `reachUniqueLenCode` & `cfgAlwaysPerfectPangramCode` -/

private theorem reachUniqueLenCode_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) (x : Data 37)
    (hL : CFGMemLayout g x.mem) (hR : CFGSetupRegs g x)
    (hout : x.regs rOut = 1) (hgenS : g.IsGenerating g.toCFG.initial)
    (hlen : ∀ A (hA : A < g.numNT + 1), ActiveGen g false 0 A →
      x.mem (cfgLenB g + A) ≤ g.alphaSize + 1 ∧
      ∃ w : List (Fin g.alphaSize),
        g.toCFG.Derives [.nonterminal ⟨A, hA⟩] (w.map .terminal) ∧
          x.mem (cfgLenB g + A) = min (g.alphaSize + 1) w.length)
    (hrem : ∀ rIdx < (cfgValidRules g).length,
      x.mem (cfgRemB g + rIdx) = 0 ↔
        ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g false 0 B)
    (hsum : ∀ rIdx < (cfgValidRules g).length, x.mem (cfgRemB g + rIdx) = 0 →
      x.mem (cfgSumB g + rIdx) =
        min (g.alphaSize + 1)
          ((ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
            ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map
              fun B => x.mem (cfgLenB g + B)).sum)) :
    ∃ y, ExecWithin w reachUniqueLenCode x y (35 * cfgSize g) ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔
        ∃ len : Fin (g.numNT + 1) → ℕ,
          len g.toCFG.initial = g.alphaSize ∧
          ∀ r ∈ g.toCFG.rules, g.GenReach r.input →
            (∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B) →
            len r.input = (r.output.map fun s =>
              match s with | .terminal _ => 1 | .nonterminal B => len B).sum) := by
  have hwb := cfgReachB_add_le_wordBound g
  have hRle := length_cfgValidRules_le g
  have hocc := cfgTotalOcc_le g
  let S := g.initial % (g.numNT + 1)
  have hS_lt : S < g.numNT + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hS_eq : (g.toCFG.initial : Fin (g.numNT + 1)) = ⟨S, hS_lt⟩ := rfl
  have hfit_lenS : Fits w (cfgLenB g + S) := hfit.of_le (by
    simp only [cfgReachB_eq_add, cfgQueueB_eq_add] at hwb; omega)
  let lenS := x.mem (cfgLenB g + S)
  let x1 := (x.set rAddr (cfgLenB g + S)).set rTmp1 lenS
  have hx1_ex : ExecWithin (B := .standard) w
      (ram[ rAddr ← rLenB + rInit; rTmp1 ← *rAddr ]) x x1 2 := by
    wram_exec [hR.rLenB, hR.rInit, hfit_lenS]
  let ok0 := if lenS = g.alphaSize then 1 else 0
  have hstep1 : ∃ x2, ExecWithin (B := .standard) w
      (Code.branch (.eq rTmp1 rAlpha) (ram[ rI ← rI ]) (ram[ rOut ← cZero ])) x1 x2 3 ∧
      x2.mem = x.mem ∧ CFGSetupRegs g x2 ∧ x2.regs rOut = ok0 := by
    by_cases hEq : lenS = g.alphaSize
    · have hc : (Cond.eq rTmp1 rAlpha).Holds x1 := by
        rw [Cond.holds_eq]; wram_simp [x1, hR.rAlpha, hEq]
      let x2 := x1.set rI (x.regs rI)
      have hex : ExecWithin (B := .standard) w (ram[ rI ← rI ]) x1 x2 1 := by wram_exec [x1]
      refine ⟨x2, (hex.branch_pos hc).mono (by omega), rfl,
        hR.of_eq_lt25 (fun r hr => by simp (disch := decide) only [x2, x1, wr_set_regs_lt25 hr]),
        by wram_simp [x2, x1, hout, ok0, hEq]⟩
    · have hc : ¬ (Cond.eq rTmp1 rAlpha).Holds x1 := by
        rw [Cond.holds_eq]; wram_simp [x1, hR.rAlpha, hEq]
      let x2 := x1.set rOut 0
      have hex : ExecWithin (B := .standard) w (ram[ rOut ← cZero ]) x1 x2 1 := by
        wram_exec [x1, hR.rcZero]
      refine ⟨x2, (hex.branch_neg hc).mono (by omega), rfl,
        hR.of_eq_lt25 (fun r hr => by simp (disch := decide) only [x2, x1, wr_set_regs_lt25 hr]),
        by wram_simp [x2, ok0, hEq]⟩
  obtain ⟨x2, hx2_ex, hx2_mem, hx2_R, hx2_out⟩ := hstep1
  let x3 := x2.set rI 0
  have hx3_ex : ExecWithin (B := .standard) w (ram[ rI ← cZero ]) x2 x3 1 := by
    wram_exec [hx2_R.rcZero]
  have hx3_R : CFGSetupRegs g x3 :=
    hx2_R.of_eq_lt25 fun r hr => by simp (disch := decide) only [x3, wr_set_regs_lt25 hr]
  obtain ⟨x4, hx4_ex, hx4_reach0, hx4_low, hx4_fr⟩ :=
    zeroReachLoop_spec g hfit (g.numNT + 1) 0 x3 (by omega) hx3_R (by wram_simp [x3])
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hx4_R : CFGSetupRegs g x4 :=
    hx3_R.of_eq_lt25 fun r hr => hx4_fr r (by omega)
  have hx4_out : x4.regs rOut = ok0 := (hx4_fr rOut (by decide)).trans (by wram_simp [x3, hx2_out])
  have hx4_belowQ : ∀ a < cfgQueueB g, x4.mem a = x.mem a := fun a ha =>
    (hx4_low a (by simp only [cfgReachB_eq_add]; omega)).trans (congrFun hx2_mem a)
  have hfit_rS : Fits w (cfgReachB g + S) := hfit.of_le (by omega)
  let x5 := (((((x4.set rAddr (cfgReachB g + S)).write (cfgReachB g + S) 1).set rQHead 0).set
    rQTail 1).set rAddr (cfgQueueB g)).write (cfgQueueB g) S
  have hx5_ex : ExecWithin (B := .standard) w
      (ram[ rAddr ← rReachB + rInit; *rAddr ← cOne;
            rQHead ← cZero; rQTail ← cOne;
            rAddr ← rQueueB; *rAddr ← rInit ]) x4 x5 6 := by
    wram_exec [hx4_R.rReachB, hx4_R.rInit, hx4_R.rcOne, hx4_R.rcZero, hx4_R.rQueueB, hfit_rS]
  have hx5_mem : x5.mem =
      Function.update (Function.update x4.mem (cfgReachB g + S) 1) (cfgQueueB g) S := rfl
  have hx5_q0 : x5.mem (cfgQueueB g + 0) = S := by
    rw [Nat.add_zero, hx5_mem, Function.update_self]
  have hx5_belowQ : ∀ a < cfgQueueB g, x5.mem a = x.mem a := fun a ha => by
    rw [hx5_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)]
    exact hx4_belowQ a ha
  have hx5_R : CFGSetupRegs g x5 :=
    hx4_R.of_eq_lt25 fun r hr => by
      simp (disch := decide) only [x5, wr_set_regs_lt25 hr, wr_write_regs_eq]
  have hx5_out : x5.regs rOut = ok0 := by
    have : x5.regs rOut = x4.regs rOut := by
      simp (disch := decide) only [x5, wr_set_regs_lt27 (show rOut.val < 27 by decide),
        wr_write_regs_eq]
    exact this.trans hx4_out
  have hx5_I : ReachQueueInv g (x5.regs rQHead) x5 :=
    { qh_le_qt := by wram_simp [x5]
      qt_le_m := by wram_simp [x5]
      q_lt := fun idx hidx => by
        have h0 : idx = 0 := by wram_simp [x5] at hidx; omega
        subst h0; rw [hx5_q0]; exact hS_lt
      q_nodup := fun i hi j hj _ => by wram_simp [x5] at hi hj; omega
      reach_iff := fun B hB => by
        have hqt5 : x5.regs rQTail = 1 := by wram_simp [x5]
        rw [hqt5]
        conv_lhs => rw [hx5_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)]
        rcases eq_or_ne B S with rfl | hne
        · rw [Function.update_self, wr_ite_true ⟨0, by omega, hx5_q0⟩]
        · rw [Function.update_of_ne (by omega), hx4_reach0 B hB, wr_ite_false]
          rintro ⟨idx, hidx, hEq⟩
          have h0 : idx = 0 := by omega
          subst h0; rw [hx5_q0] at hEq; exact hne hEq.symm
      sound_reach := fun B hB hBr => by
        rw [hx5_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)] at hBr
        rcases eq_or_ne B S with rfl | hne
        · exact hS_eq ▸ CFGInstance.GenReach.init hgenS
        · rw [Function.update_of_ne (by omega), hx4_reach0 B hB] at hBr; omega }
  have hrem5 : ∀ rIdx < (cfgValidRules g).length,
      x5.mem (cfgRemB g + rIdx) = 0 ↔
        ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g false 0 B :=
    fun rIdx hrIdx => by
      rw [hx5_belowQ _ (by
        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
      exact hrem rIdx hrIdx
  have hL5 : CFGMemLayout g x5.mem :=
    hL.of_eq_below fun a ha =>
      hx5_belowQ a (by
        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add,
          cfgRemB_eq_work]; omega)
  have hok0_01 : ok0 = 0 ∨ ok0 = 1 := by dsimp only [ok0]; split_ifs <;> simp
  obtain ⟨y, hy_ex, hy_I, hy_eq, _, _, hy_mono, hy_closed, hy_out01, hy_outIff, hy_low⟩ :=
    reachBFSOuterLoop_spec g hfit (g.numNT + 1) x5 (by wram_simp [x5]) hL5 hx5_R
      (hx5_out ▸ hok0_01) hrem5 hx5_I (fun _ hi => by wram_simp [x5] at hi)
  have hfilt_le : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ),
      ((l.filter p).map f).sum ≤ (l.map f).sum := by
    intro l p f; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega
  have hrr_le : remReachRules g ((List.range (x5.regs rQHead)).map
      fun idx => x5.mem (cfgQueueB g + idx)) ≤ (cfgValidRules g).length := by
    rw [← sum_length_cfgLHSRulesList g]; exact hfilt_le _ _ _
  have hro_le : remReachOcc g ((List.range (x5.regs rQHead)).map
      fun idx => x5.mem (cfgQueueB g + idx)) ≤ cfgTotalNTOcc g := by
    rw [← sum_lhsRules_rhsNTs_eq g]; exact hfilt_le _ _ _
  have htot : ExecWithin w reachUniqueLenCode x y (35 * cfgSize g) := by
    unfold reachUniqueLenCode
    exact (hx1_ex.seq (hx2_ex.seq (hx3_ex.seq (hx4_ex.seq (hx5_ex.seq hy_ex))))).mono (by
      simp only [cfgSize_eq_sum]; omega)
  -- Reachability completeness: `y.mem (cfgReachB g + A) = 1 ↔ g.GenReach ⟨A, hA⟩`.
  have hreach_compl : ∀ A : Fin (g.numNT + 1),
      g.GenReach A → y.mem (cfgReachB g + A.val) = 1 := by
    intro A hA
    induction hA with
    | init _ =>
      exact hy_mono S hS_lt (by
        rw [hx5_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega),
          Function.update_self])
    | @step A B r _ hr hin hgenR hmem ih =>
      have hAq := ih
      rw [hy_I.reach_iff A.val A.isLt] at hAq
      split_ifs at hAq with hex
      obtain ⟨idx, hidx, hEq⟩ := hex
      obtain ⟨rIdx, hrIdx, hdec⟩ := exists_validRule_of_mem_toCFG g hr
      have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
      have hrMem : rIdx ∈ cfgLHSRulesList g A.val := by
        rw [mem_cfgLHSRulesList_iff g, List.getD_eq_getElem _ _ hrIdx]
        refine ⟨hrIdx, ?_⟩
        have := congrArg (fun cr => cr.input.val) hdec
        rw [decodeValidRule_input g _ hrm, hin] at this
        exact this
      have hrem0 : x5.mem (cfgRemB g + rIdx) = 0 := by
        rw [hrem5 rIdx hrIdx]
        intro C hC
        have hClt : C < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx] at hC
          exact cfgValidRules_rhsNT_lt g hrm hC
        have hCmem : (Symbol.nonterminal ⟨C, hClt⟩ :
            Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ r.output := by
          rw [← hdec, decodeValidRule_rhsNT_mem_iff g hrm ⟨C, hClt⟩,
            ← List.getD_eq_getElem _ _ hrIdx]
          exact hC
        exact (activeGen_false_iff g 0 ⟨C, hClt⟩).mpr (hgenR ⟨C, hClt⟩ hCmem)
      have hBmem : B.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
        rw [List.getD_eq_getElem _ _ hrIdx, ← decodeValidRule_rhsNT_mem_iff g hrm B, hdec]
        exact hmem
      exact hy_closed idx (hy_eq ▸ hidx) rIdx (hEq.symm ▸ hrMem) hrem0 B.val hBmem
  -- Simplify `hy_outIff` to clean grammar-level conditions on `x.mem (cfgLenB g + _)`.
  have hout_clean : y.regs rOut = 1 ↔
      x.mem (cfgLenB g + S) = g.alphaSize ∧
      ∀ A : Fin (g.numNT + 1), g.GenReach A →
        ∀ rIdx ∈ cfgLHSRulesList g A.val, x.mem (cfgRemB g + rIdx) = 0 →
          x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A.val) := by
    rw [hy_outIff, hx5_out]
    have hqh5 : x5.regs rQHead = 0 := by wram_simp [x5]
    rw [hqh5]
    have hok0_iff : ok0 = 1 ↔ x.mem (cfgLenB g + S) = g.alphaSize := by
      dsimp only [ok0, lenS]; split_ifs with h <;> simp [h]
    rw [hok0_iff]
    constructor
    · rintro ⟨hS, hall⟩
      refine ⟨hS, fun A hA rIdx hrMem hrem0 => ?_⟩
      have hAr := hreach_compl A hA
      rw [hy_I.reach_iff A.val A.isLt] at hAr
      split_ifs at hAr with hex
      obtain ⟨idx, hidx, hEq⟩ := hex
      have hrIdx_lt : rIdx < (cfgValidRules g).length := (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
      have hrem5' : x5.mem (cfgRemB g + rIdx) = 0 := by
        rwa [hx5_belowQ _ (by
          simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
      have hRes := hall idx (Nat.zero_le _) (hy_eq ▸ hidx) rIdx (hEq.symm ▸ hrMem) hrem5'
      rwa [hEq, hx5_belowQ _ (by
        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
        hx5_belowQ _ (by simp only [cfgQueueB_eq_add]; omega)] at hRes
    · rintro ⟨hS, hall⟩
      refine ⟨hS, fun idx _ hidx rIdx hrMem hrem5' => ?_⟩
      have hC_lt : y.mem (cfgQueueB g + idx) < g.numNT + 1 := hy_I.q_lt idx (hy_eq ▸ hidx)
      have hC_reach : g.GenReach ⟨y.mem (cfgQueueB g + idx), hC_lt⟩ :=
        hy_I.sound_reach _ hC_lt
          (by rw [hy_I.reach_iff _ hC_lt, wr_ite_true ⟨idx, hy_eq ▸ hidx, rfl⟩])
      have hrIdx_lt : rIdx < (cfgValidRules g).length := (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
      rw [hx5_belowQ _ (by
        simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add]; omega)] at hrem5'
      rw [hx5_belowQ _ (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
        hx5_belowQ _ (Nat.add_lt_add_left hC_lt (cfgLenB g))]
      exact hall ⟨y.mem (cfgQueueB g + idx), hC_lt⟩ hC_reach rIdx hrMem hrem5'
  -- Equivalence with `∃ len, len S = a ∧ consistent`.
  refine ⟨y, htot, by rcases hy_out01 with h | h <;> omega, ?_⟩
  rw [hout_clean]
  constructor
  · rintro ⟨hS, hall⟩
    have hle_a : ∀ A : Fin (g.numNT + 1), g.GenReach A →
        x.mem (cfgLenB g + A.val) ≤ g.alphaSize := by
      intro A hA
      induction hA with
      | init _ => exact le_of_eq hS
      | @step A B r hAr hr hin hgenR hmem ih =>
        obtain ⟨rIdx, hrIdx, hdec⟩ := exists_validRule_of_mem_toCFG g hr
        have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
        have hrMem : rIdx ∈ cfgLHSRulesList g A.val := by
          rw [mem_cfgLHSRulesList_iff g, List.getD_eq_getElem _ _ hrIdx]
          refine ⟨hrIdx, ?_⟩
          have := congrArg (fun cr => cr.input.val) hdec
          rw [decodeValidRule_input g _ hrm, hin] at this
          exact this
        have hrem0 : x.mem (cfgRemB g + rIdx) = 0 := by
          rw [hrem rIdx hrIdx]
          intro C hC
          have hClt : C < g.numNT + 1 := by
            rw [List.getD_eq_getElem _ _ hrIdx] at hC
            exact cfgValidRules_rhsNT_lt g hrm hC
          have hCmem : (Symbol.nonterminal ⟨C, hClt⟩ :
              Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ r.output := by
            rw [← hdec, decodeValidRule_rhsNT_mem_iff g hrm ⟨C, hClt⟩,
              ← List.getD_eq_getElem _ _ hrIdx]
            exact hC
          exact (activeGen_false_iff g 0 ⟨C, hClt⟩).mpr (hgenR ⟨C, hClt⟩ hCmem)
        have hEq := hall A hAr rIdx hrMem hrem0
        rw [hsum rIdx hrIdx hrem0] at hEq
        have hBmem : B.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
          rw [List.getD_eq_getElem _ _ hrIdx, ← decodeValidRule_rhsNT_mem_iff g hrm B, hdec]
          exact hmem
        have hBle : x.mem (cfgLenB g + B.val) ≤
            ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map
              fun C => x.mem (cfgLenB g + C)).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨B.val, hBmem, rfl⟩)
        omega
    refine ⟨fun A => x.mem (cfgLenB g + A.val), hS, fun r hr hAr hgenR => ?_⟩
    obtain ⟨rIdx, hrIdx, hdec⟩ := exists_validRule_of_mem_toCFG g hr
    have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
    have hrMem : rIdx ∈ cfgLHSRulesList g r.input.val := by
      rw [mem_cfgLHSRulesList_iff g, List.getD_eq_getElem _ _ hrIdx]
      refine ⟨hrIdx, ?_⟩
      have := congrArg (fun cr => cr.input.val) hdec
      rw [decodeValidRule_input g _ hrm] at this
      exact this
    have hrem0 : x.mem (cfgRemB g + rIdx) = 0 := by
      rw [hrem rIdx hrIdx]
      intro C hC
      have hClt : C < g.numNT + 1 := by
        rw [List.getD_eq_getElem _ _ hrIdx] at hC
        exact cfgValidRules_rhsNT_lt g hrm hC
      have hCmem : Symbol.nonterminal ⟨C, hClt⟩ ∈
          (decodeValidRule g ((cfgValidRules g)[rIdx]) hrm).output :=
        (decodeValidRule_rhsNT_mem_iff g hrm ⟨C, hClt⟩).mpr
          (by rw [← List.getD_eq_getElem _ _ hrIdx]; exact hC)
      exact (activeGen_false_iff g 0 ⟨C, hClt⟩).mpr (hgenR ⟨C, hClt⟩ (hdec ▸ hCmem))
    have hEq := hall r.input hAr rIdx hrMem hrem0
    rw [hsum rIdx hrIdx hrem0] at hEq
    have hle := hle_a r.input hAr
    have huncap : x.mem (cfgLenB g + r.input.val) =
        (ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
          ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map
            fun B => x.mem (cfgLenB g + B)).sum := by omega
    dsimp only
    rw [huncap, List.getD_eq_getElem _ _ hrIdx]
    have hs0 := decodeValidRule_sum_len g hrm (fun B => x.mem (cfgLenB g + B))
    rw [hdec] at hs0
    exact hs0.symm
  · rintro ⟨len', hlenS, hcons⟩
    have hle' : ∀ A : Fin (g.numNT + 1), g.GenReach A → len' A ≤ g.alphaSize := by
      intro A hA
      induction hA with
      | init _ => exact le_of_eq hlenS
      | @step A B r hAr hr hin hgenR hmem ih =>
        have hEq := hcons r hr (hin.symm ▸ hAr) hgenR
        rw [hin] at hEq
        have hBle : len' B ≤ len' A := by
          rw [hEq]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨.nonterminal B, hmem, rfl⟩)
        exact hBle.trans ih
    have hlen_eq : ∀ A : Fin (g.numNT + 1), g.GenReach A →
        x.mem (cfgLenB g + A.val) = len' A := by
      intro A hA
      have hAgen : g.IsGenerating A := by
        cases hA with
        | init h0 => exact h0
        | step _ _ _ _ hg hm => exact hg A hm
      obtain ⟨_, wA, hwA, hminA⟩ :=
        hlen A.val A.isLt ((activeGen_false_iff g 0 A).mpr hAgen)
      have hwLen : wA.length = len' A := by
        have h1 := derives_length_eq_wr len' hcons hwA
          (fun C hC => by
            simp only [List.mem_singleton] at hC
            have hCA : C = A := Fin.ext (congrArg Fin.val (Symbol.nonterminal.inj hC))
            exact hCA ▸ hA)
        simpa using h1
      have hleA := hle' A hA
      rw [hminA, hwLen]
      omega
    refine ⟨(hlen_eq g.toCFG.initial (CFGInstance.GenReach.init hgenS)).trans hlenS,
      fun A hA rIdx hrMem hrem0 => ?_⟩
    have ⟨hrIdx, hlhs⟩ := (mem_cfgLHSRulesList_iff g).mp hrMem
    have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
    let cr := decodeValidRule g ((cfgValidRules g)[rIdx]) hrm
    have hcr_mem : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
    have hcr_in : cr.input = A := by
      apply Fin.ext; dsimp only [cr]
      rw [decodeValidRule_input g _ hrm, ← List.getD_eq_getElem _ _ hrIdx, hlhs]
    have hcr_gen : ∀ B : Fin (g.numNT + 1),
        Symbol.nonterminal B ∈ cr.output → g.IsGenerating B :=
      fun B hB => by
        have hB' : B.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
          rw [List.getD_eq_getElem _ _ hrIdx]
          exact (decodeValidRule_rhsNT_mem_iff g hrm B).mp hB
        exact (activeGen_false_iff g 0 B).mp ((hrem rIdx hrIdx).mp hrem0 B.val hB')
    have hEq_cr := hcons cr hcr_mem (hcr_in.symm ▸ hA) hcr_gen
    rw [hcr_in] at hEq_cr
    rw [hsum rIdx hrIdx hrem0, hlen_eq A hA]
    have hmap_eq : ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map
          fun B => x.mem (cfgLenB g + B)) =
        ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).map fun B =>
          if hB : B < g.numNT + 1 then len' ⟨B, hB⟩ else 0) :=
      List.map_congr_left fun B hB => by
        have hBlt : B < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx] at hB
          exact cfgValidRules_rhsNT_lt g hrm hB
        have hBmem : Symbol.nonterminal ⟨B, hBlt⟩ ∈ cr.output := by
          rw [decodeValidRule_rhsNT_mem_iff g hrm ⟨B, hBlt⟩, ← List.getD_eq_getElem _ _ hrIdx]
          exact hB
        have hBreach : g.GenReach ⟨B, hBlt⟩ :=
          CFGInstance.GenReach.step cr hA hcr_mem hcr_in hcr_gen hBmem
        simp only [hBlt, ↓reduceDIte]
        exact hlen_eq ⟨B, hBlt⟩ hBreach
    rw [hmap_eq]
    have hs0 := decodeValidRule_sum_len g hrm
      (fun B => if hB : B < g.numNT + 1 then len' ⟨B, hB⟩ else 0)
    have hs_eq : (cr.output.map fun s =>
        match s with
        | .terminal _ => 1
        | .nonterminal B => if hB : B.val < g.numNT + 1 then len' ⟨B.val, hB⟩ else 0).sum =
      (cr.output.map fun s =>
        match s with | .terminal _ => 1 | .nonterminal B => len' B).sum := by
      congr 1; apply List.map_congr_left; intro s _
      cases s with
      | terminal _ => rfl
      | nonterminal B => simp [B.isLt]
    rw [List.getD_eq_getElem _ _ hrIdx, ← hs0]
    exact (congrArg (min (g.alphaSize + 1)) (hs_eq.trans hEq_cr.symm)).trans
      (Nat.min_eq_right (by have := hle' A hA; omega))

/-- **Corollary 7.2 Word-RAM specification (`main.tex:495-506`)**:
`cfgAlwaysPerfectPangramCode` decides `g ∈ CFGAlwaysPerfectPangram` in at most
`160 * ((g.alphaSize + 1) * cfgSize g) - 1` instructions at every word width admitting
`cfgWordBound g`. -/
theorem cfgAlwaysPerfectPangramCode_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∃ y, ExecWithin w cfgAlwaysPerfectPangramCode (Data.init (encodeCFGWordRAM g)) y
        (160 * ((g.alphaSize + 1) * cfgSize g) - 1) ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ g ∈ CFGAlwaysPerfectPangram) := by
  obtain ⟨y1, hy1_ex, hy1_L, hy1_R, hy1_le, hy1_iff⟩ := cfgAlwaysPangramCode_spec g hfit
  have hcs_pos : 1 ≤ cfgSize g := by simp only [cfgSize_eq_sum]; omega
  have hprod_ge : cfgSize g ≤ (g.alphaSize + 1) * cfgSize g :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  by_cases hAP : y1.regs rOut = 1
  · have hc0 : (Cond.eq rOut cOne).Holds y1 := by rw [Cond.holds_eq, hAP, hy1_R.rcOne]
    have hgAP : g ∈ CFGAlwaysPangram := hy1_iff.mp hAP
    obtain ⟨y2, hy2_ex, hy2_L, hy2_R, _, hy2_fr, hy2_gen, hy2_len, hy2_rem, hy2_sum⟩ :=
      cfgGenBFSCode_spec g false hfit y1 hy1_L hy1_R (fun h => absurd h (by decide))
    let S := g.initial % (g.numNT + 1)
    have hS_lt : S < g.numNT + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hwb := cfgReachB_add_le_wordBound g
    have hfit_gS : Fits w (cfgGenB g + S) := hfit.of_le (by
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add] at hwb; omega)
    let genS := y2.mem (cfgGenB g + S)
    let y3 := (y2.set rAddr (cfgGenB g + S)).set rTmp1 genS
    have hy3_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rGenB + rInit; rTmp1 ← *rAddr ]) y2 y3 2 := by
      wram_exec [hy2_R.rGenB, hy2_R.rInit, hfit_gS]
    have hy3_R : CFGSetupRegs g y3 :=
      hy2_R.of_eq_lt25 fun r hr => by simp (disch := decide) only [y3, wr_set_regs_lt25 hr]
    have hy3_out : y3.regs rOut = 1 := by
      have : y3.regs rOut = y2.regs rOut := by
        simp (disch := decide) only [y3, wr_set_regs_lt27 (show rOut.val < 27 by decide)]
      exact this.trans ((hy2_fr rOut (by decide)).trans hAP)
    have hgenS_iff : genS = 1 ↔ g.IsGenerating g.toCFG.initial := by
      have h1 := (hy2_gen S hS_lt).2
      have h2 := activeGen_false_iff g (y1.regs rSigma) g.toCFG.initial
      have hSval : (g.toCFG.initial : Fin (g.numNT + 1)).val = S := rfl
      rw [hSval] at h2
      exact h1.trans h2
    by_cases hgS : genS = 1
    · have hc1 : (Cond.eq rTmp1 cOne).Holds y3 := by
        rw [Cond.holds_eq]; wram_simp [y3, hy2_R.rcOne, hgS]
      have hgenS : g.IsGenerating g.toCFG.initial := hgenS_iff.mp hgS
      have hact_eq : ∀ A, ActiveGen g false (y1.regs rSigma) A ↔ ActiveGen g false 0 A := by
        intro A
        suffices ∀ (σ₁ σ₂ : ℕ),
            ActiveGen g false σ₁ A → ActiveGen g false σ₂ A from
          ⟨this _ _, this _ _⟩
        intro σ₁ σ₂ h
        induction h with
        | rule rIdx hact _ ih =>
          exact ActiveGen.rule rIdx ⟨hact.1, fun h => absurd h (by decide)⟩ ih
      obtain ⟨y4, hy4_ex, hy4_le, hy4_iff⟩ :=
        reachUniqueLenCode_spec g hfit y3 hy2_L hy3_R hy3_out hgenS
          (fun A hA hact => by
            have hgA : y2.mem (cfgGenB g + A) = 1 :=
              (hy2_gen A hA).2.mpr ((hact_eq A).mpr hact)
            obtain ⟨hle, hder⟩ := hy2_len A hA hgA
            exact ⟨hle, hder rfl⟩)
          (fun rIdx hrIdx => by
            have hact : ruleActive g false (y1.regs rSigma) rIdx :=
              ⟨hrIdx, fun h => absurd h (by decide)⟩
            have hr := hy2_rem rIdx hrIdx hact
            change y2.mem (cfgRemB g + rIdx) = 0 ↔ _
            rw [hr]
            constructor
            · intro h B hB; exact (hact_eq B).mp (h B hB)
            · intro h B hB; exact (hact_eq B).mpr (h B hB))
          (fun rIdx hrIdx h0 =>
            hy2_sum rIdx hrIdx ⟨hrIdx, fun h => absurd h (by decide)⟩ h0)
      have htot : ExecWithin w cfgAlwaysPerfectPangramCode (Data.init (encodeCFGWordRAM g)) y4
          (160 * ((g.alphaSize + 1) * cfgSize g) - 1) := by
        unfold cfgAlwaysPerfectPangramCode
        exact (hy1_ex.seq
          (((hy2_ex.seq (hy3_ex.seq (hy4_ex.branch_pos hc1))).branch_pos hc0))).mono (by omega)
      refine ⟨y4, htot, hy4_le, ?_⟩
      rw [hy4_iff, cfgAlwaysPerfectPangram_iff_uniqueLength]
      exact ⟨fun h => ⟨hgAP, Or.inr h⟩, fun h => h.2.resolve_left (not_not.mpr hgenS)⟩
    · have hc1 : ¬ (Cond.eq rTmp1 cOne).Holds y3 := by
        rw [Cond.holds_eq]; wram_simp [y3, hy2_R.rcOne, hgS]
      let y4 := y3.set rI (y3.regs rI)
      have hy4_ex : ExecWithin (B := .standard) w (ram[ rI ← rI ]) y3 y4 1 := by wram_exec []
      have hy4_out : y4.regs rOut = 1 :=
        (wr_set_regs_ne (by decide)).trans hy3_out
      have htot : ExecWithin w cfgAlwaysPerfectPangramCode (Data.init (encodeCFGWordRAM g)) y4
          (160 * ((g.alphaSize + 1) * cfgSize g) - 1) := by
        unfold cfgAlwaysPerfectPangramCode
        exact (hy1_ex.seq
          (((hy2_ex.seq (hy3_ex.seq (hy4_ex.branch_neg hc1))).branch_pos hc0))).mono (by omega)
      refine ⟨y4, htot, by omega, ?_⟩
      rw [hy4_out, cfgAlwaysPerfectPangram_iff_uniqueLength]
      exact ⟨fun _ => ⟨hgAP, Or.inl (mt hgenS_iff.mpr hgS)⟩, fun _ => rfl⟩
  · have hc0 : ¬ (Cond.eq rOut cOne).Holds y1 := by rw [Cond.holds_eq, hy1_R.rcOne]; exact hAP
    let y2 := y1.set rOut 0
    have hy2_ex : ExecWithin (B := .standard) w (ram[ rOut ← cZero ]) y1 y2 1 := by
      wram_exec [hy1_R.rcZero]
    have htot : ExecWithin w cfgAlwaysPerfectPangramCode (Data.init (encodeCFGWordRAM g)) y2
        (160 * ((g.alphaSize + 1) * cfgSize g) - 1) := by
      unfold cfgAlwaysPerfectPangramCode
      exact (hy1_ex.seq (hy2_ex.branch_neg hc0)).mono (by omega)
    refine ⟨y2, htot, by wram_simp [y2], ?_⟩
    rw [show y2.regs rOut = 0 by wram_simp [y2], cfgAlwaysPerfectPangram_iff_uniqueLength]
    exact ⟨fun h => absurd h (by decide), fun h => absurd (hy1_iff.mpr h.1) hAP⟩

private theorem cfgAlwaysPerfectPangram_decidesInTime :
    cfgAlwaysPerfectPangramProgram.DecidesInTime (fun _ => encodeCFGWordRAM)
      CFGAlwaysPerfectPangram
      (fun g _ => 160 * ((g.alphaSize + 1) * cfgSize g))
      (fun g w => logWidth 6 (cfgSize g) ≤ w) := by
  intro g w hw _
  have hfit := fits_cfgWordBound_of_logWidth g hw
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hy_le, hy_iff⟩ :=
    cfgAlwaysPerfectPangramCode_spec g hfit
  have hpos : 1 ≤ (g.alphaSize + 1) * cfgSize g :=
    Nat.mul_pos (Nat.succ_pos _) (by simp only [cfgSize_eq_sum]; omega)
  exact ⟨y.regs rOut, steps + 1, hexec.executes rOut, by dsimp only; omega, hy_le, hy_iff⟩

private theorem cfgAlwaysPerfectPangram_inputAdmissible :
    InputAdmissible (fun _ => encodeCFGWordRAM)
      (fun g w => logWidth 6 (cfgSize g) ≤ w) :=
  InputAdmissible.of_width (fun g => logWidth 6 (cfgSize g))
    (fun _ => le_rfl)
    (fun g => inputFits_encodeCFGWordRAM g (fits_cfgWordBound_of_logWidth g le_rfl))

/-- **Corollary 7.2 (`main.tex:495-506`)**: the always-perfect-pangram problem for context-free
grammars (`CFGAlwaysPerfectPangram`) is decidable in uniform `O(|Σ| · |g|)` time on the
standard-basis Word RAM under logarithmic word width `w ≥ logWidth 6 (cfgSize g)`. -/
theorem cfgAlwaysPerfectPangram_uniformDecidableInTimeLogWord :
    UniformDecidableInTimeLogWord .standard CFGAlwaysPerfectPangram (fun _ => encodeCFGWordRAM)
      cfgSize (fun g _ => 160 * ((g.alphaSize + 1) * cfgSize g)) :=
  ⟨6, by decide, 37, cfgAlwaysPerfectPangramProgram,
    cfgAlwaysPerfectPangram_decidesInTime, cfgAlwaysPerfectPangram_inputAdmissible⟩

/-- **Corollary 7.2 (`main.tex:495-506`, asymptotic `UniformDecidableInO` form)**:
`CFGAlwaysPerfectPangram` is uniformly decidable in `O(|Σ| · |g|)` instructions on the
standard-basis Word RAM. -/
theorem cfgAlwaysPerfectPangram_uniformDecidableInO :
    UniformDecidableInO .standard CFGAlwaysPerfectPangram (fun _ => encodeCFGWordRAM)
      (fun g => (g.alphaSize + 1) * cfgSize g) (fun n _ => n)
      (fun g w => logWidth 6 (cfgSize g) ≤ w) :=
  ⟨fun g _ => 160 * ((g.alphaSize + 1) * cfgSize g),
    ⟨37, cfgAlwaysPerfectPangramProgram, cfgAlwaysPerfectPangram_decidesInTime,
      cfgAlwaysPerfectPangram_inputAdmissible⟩,
    160, 0, by omega, fun _ _ _ _ => le_rfl⟩

end Papers.arxiv_1512_08168
