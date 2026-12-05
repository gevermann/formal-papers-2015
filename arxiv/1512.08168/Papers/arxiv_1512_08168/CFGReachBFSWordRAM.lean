module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.CFGAlwaysWordRAM
public import Papers.arxiv_1512_08168.AlwaysPerfectPangram

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Linear-Time Reachability & Length-Consistency Word-RAM BFS (Corollary 7.2)

Shared `O(|g|)`-instruction standard-basis Word-RAM reachability BFS and length-consistency
subroutines used by `CFGPerfectWordRAM.lean` (**Corollary 7.2**, `main.tex:495-506`).

## Main definitions

* `zeroReachBody`, `reachPushRHSBody`, `reachCheckRuleBody`, `reachBFSOuterBody`: Word-RAM loop
  bodies for the `O(|g|)` reachability and rule-length consistency BFS.
* `ReachQueueInv`, `remReachRules`, `remReachOcc`: BFS invariants and linear-time potentials.

## Main results

* `zeroReachLoop_spec`, `reachBFSOuterLoop_spec`: exact `O(|g|)` loop specifications.
* `sum_lhsRules_rhsNTs_eq`, `derives_length_eq_wr`, `wr_set_regs_ne`: CSR accounting,
  derivation-length, and register-frame helpers.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM CFGWRReg

/-! ### Reachability BFS Loop Bodies -/

/-- Zero `reach[i] := 0` for `i < m`. -/
def zeroReachBody : Code .standard 37 := ram[
  rAddr ← rReachB + rI; *rAddr ← cZero; rI ← rI + cOne ]

/-- Enqueue unvisited RHS nonterminals `B` of rule `rI` for `rSigma ∈ [rhsOff[rI], rREnd)`. -/
def reachPushRHSBody : Code .standard 37 :=
  (ram[ rAddr ← rRhsNTB + rSigma; rTmp1 ← *rAddr;
        rAddr ← rReachB + rTmp1; rTmp2 ← *rAddr ]).seq
    ((Code.branch (.eq rTmp2 cZero)
      (ram[ *rAddr ← cOne;
            rAddr ← rQueueB + rQTail; *rAddr ← rTmp1;
            rQTail ← rQTail + cOne ])
      (ram[ rSigma ← rSigma ])).seq
      (ram[ rSigma ← rSigma + cOne ]))

/-- Check every generating rule `rI` with LHS `rCur`: verify `ruleSum[rI] == len[rCur]` and push
all RHS nonterminals of `rI` onto the reachability BFS queue. -/
def reachCheckRuleBody : Code .standard 37 :=
  (ram[ rAddr ← rLhsRuleB + rJ; rI ← *rAddr;
        rAddr ← rRemB + rI; rTmp1 ← *rAddr ]).seq
    ((Code.branch (.eq rTmp1 cZero)
      ((ram[ rAddr ← rSumB + rI; rTmp1 ← *rAddr;
             rAddr ← rLenB + rCur; rTmp2 ← *rAddr ]).seq
        ((Code.branch (.eq rTmp1 rTmp2)
            (ram[ rJ ← rJ ]) (ram[ rOut ← cZero ])).seq
          ((ram[ rAddr ← rRhsOffB + rI; rSigma ← *rAddr;
                 rAddr ← rAddr + cOne; rREnd ← *rAddr ]).seq
            (Code.loop (.lt rSigma rREnd) reachPushRHSBody))))
      (ram[ rJ ← rJ ])).seq
      (ram[ rJ ← rJ + cOne ]))

/-- Outer reachability BFS loop (`while rQHead < rQTail`). -/
def reachBFSOuterBody : Code .standard 37 :=
  (ram[ rAddr ← rQueueB + rQHead; rCur ← *rAddr;
        rQHead ← rQHead + cOne;
        rAddr ← rLhsOffB + rCur; rJ ← *rAddr;
        rAddr ← rAddr + cOne; rJEnd ← *rAddr ]).seq
    (Code.loop (.lt rJ rJEnd) reachCheckRuleBody)

/-! ### Auxiliary Register, List-Sum & Grammar Helpers -/

theorem wr_set_regs_ne {x : Data 37} {r s : Fin 37} {v : ℕ} (h : r ≠ s) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne h v

private theorem wr_set_regs_lt29 {x : Data 37} {r s : Fin 37} {v : ℕ}
    (hr : r.val < 29) (hs : 29 ≤ s.val) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne (show r ≠ s by intro h; subst h; omega) v

theorem fin37_ne_of_lt25 {r s : Fin 37} (hr : r.val < 25) (hs : 25 ≤ s.val) : r ≠ s :=
  fun h => by subst h; omega

theorem sum_lhsRules_rhsNTs_eq (g : CFGInstance) :
    ((List.range (g.numNT + 1)).map fun B =>
      ((cfgLHSRulesList g B).map fun rIdx =>
        (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum).sum =
      cfgTotalNTOcc g := by
  let f : ℕ → ℕ := fun rIdx => (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length
  have hpart : ∀ (l : List ℕ),
      (∀ rIdx ∈ l, ((cfgValidRules g).getD rIdx (0, [])).1 < g.numNT + 1) →
      ((List.range (g.numNT + 1)).map fun B =>
        ((l.filter fun rIdx => ((cfgValidRules g).getD rIdx (0, [])).1 == B).map f).sum).sum =
      (l.map f).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      exact List.sum_eq_zero (fun _ h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
    | cons a as ih =>
      intro hl
      have ha : ((cfgValidRules g).getD a (0, [])).1 < g.numNT + 1 := hl a List.mem_cons_self
      have hih := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons, List.sum_cons, ← hih]
      have hsplit : ∀ (bs : List ℕ),
          (bs.map fun B =>
            (((a :: as).filter fun rIdx =>
              ((cfgValidRules g).getD rIdx (0, [])).1 == B).map f).sum).sum =
          (bs.map fun B =>
            if ((cfgValidRules g).getD a (0, [])).1 = B then f a else 0).sum +
          (bs.map fun B =>
            ((as.filter fun rIdx =>
              ((cfgValidRules g).getD rIdx (0, [])).1 == B).map f).sum).sum := by
        intro bs
        induction bs with
        | nil => simp
        | cons b rest ihb =>
          simp only [List.map_cons, List.sum_cons, ihb]
          rw [List.filter_cons]
          by_cases hEq : ((cfgValidRules g).getD a (0, [])).1 = b
          · simp only [beq_iff_eq, hEq, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [beq_iff_eq, hEq, ↓reduceIte]; omega
      rw [hsplit]
      congr 1
      have hrange : ∀ n k, k < n →
          ((List.range n).map fun B => if k = B then f a else 0).sum = f a := by
        intro n
        induction n with
        | zero => intro _ h; omega
        | succ n ihn =>
          intro k hk
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [ihn k hlt, wr_ite_false (by omega), Nat.add_zero]
          · have h0 : ((List.range k).map fun B => if k = B then f a else 0).sum = 0 := by
              apply List.sum_eq_zero
              intro v hv
              obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hv
              simp only [List.mem_range] at hB
              exact wr_ite_false (by omega)
            rw [h0, wr_ite_true rfl, Nat.zero_add]
      exact hrange (g.numNT + 1) _ ha
  have h1 := hpart (List.range (cfgValidRules g).length) (fun rIdx hrIdx => by
    simp only [List.mem_range] at hrIdx
    rw [List.getD_eq_getElem _ _ hrIdx]
    exact cfgValidRules_lhs_lt g (List.getElem_mem hrIdx))
  have h2 : ((List.range (cfgValidRules g).length).map f).sum = cfgTotalNTOcc g :=
    sum_length_rhsNTs g
  have hperm : ∀ B,
      ((cfgLHSRulesList g B).map f).sum =
      (((List.range (cfgValidRules g).length).filter fun rIdx =>
        ((cfgValidRules g).getD rIdx (0, [])).1 == B).map f).sum := fun B =>
    (((List.perm_ext_iff_of_nodup (nodup_cfgLHSRulesList g B)
      (List.Nodup.filter _ List.nodup_range)).mpr fun rIdx => by
        simp [mem_cfgLHSRulesList_iff]).map f).sum_eq
  have hmap : ((List.range (g.numNT + 1)).map fun B => ((cfgLHSRulesList g B).map f).sum) =
      ((List.range (g.numNT + 1)).map fun B =>
        (((List.range (cfgValidRules g).length).filter fun rIdx =>
          ((cfgValidRules g).getD rIdx (0, [])).1 == B).map f).sum) :=
    List.map_congr_left fun B _ => hperm B
  exact (congrArg List.sum hmap).trans (h1.trans h2)

private theorem derives_all_gen_wr {g : CFGInstance}
    {α : List (Symbol (Fin g.alphaSize) g.toCFG.NT)} {w : List (Fin g.alphaSize)}
    (hder : g.toCFG.Derives α (w.map .terminal)) :
    ∀ C : g.toCFG.NT, Symbol.nonterminal C ∈ α → g.IsGenerating C := by
  have hgen : ∀ C : g.toCFG.NT, Symbol.nonterminal C ∈ α → GenInd g C := by
    refine Relation.ReflTransGen.head_induction_on hder ?_ ?_
    · intro C hC
      obtain ⟨_, _, h⟩ := List.mem_map.mp hC
      cases h
    · intro β γ hprod _ ih C hC
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      rw [hpq] at hC
      simp only [List.mem_append, List.mem_singleton] at hC
      rcases hC with (h1 | h2) | h3
      · exact ih C (by simp [h1])
      · have hCin : C = r.input := Symbol.nonterminal.inj h2
        subst hCin
        exact GenInd.rule r hr fun D hD =>
          ih D (List.mem_append_left _ (List.mem_append_right _ hD))
      · exact ih C (by simp [h3])
  exact fun C hC => (genInd_iff_isGenerating g C).mp (hgen C hC)

theorem derives_length_eq_wr {g : CFGInstance}
    (len' : Fin (g.numNT + 1) → ℕ)
    (hcons : ∀ r ∈ g.toCFG.rules, g.GenReach r.input →
      (∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B) →
      len' r.input = (r.output.map fun s =>
        match s with | .terminal _ => 1 | .nonterminal B => len' B).sum)
    {α : List (Symbol (Fin g.alphaSize) g.toCFG.NT)} {w : List (Fin g.alphaSize)}
    (hder : g.toCFG.Derives α (w.map .terminal))
    (hα : ∀ A : g.toCFG.NT, Symbol.nonterminal A ∈ α → g.GenReach A) :
    w.length = (α.map fun s =>
      match s with | .terminal _ => 1 | .nonterminal B => len' B).sum := by
  refine Relation.ReflTransGen.head_induction_on hder ?_ ?_ hα
  · intro _
    rw [List.map_map]
    have : (w.map fun _ => 1).sum = w.length := by
      induction w with | nil => simp | cons _ _ ih => simp; omega
    exact this.symm
  · intro β γ hprod hrest ih hβ
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    have hrin : g.GenReach r.input :=
      hβ r.input (hpq ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have hrgen : ∀ B : Fin (g.numNT + 1),
        Symbol.nonterminal B ∈ r.output → g.IsGenerating B :=
      fun B hB => derives_all_gen_wr hrest B
        (List.mem_append_left _ (List.mem_append_right _ hB))
    have hmid : ∀ C : g.toCFG.NT,
        Symbol.nonterminal C ∈ p ++ r.output ++ q → g.GenReach C := by
      intro C hC
      rw [List.mem_append, List.mem_append] at hC
      rcases hC with (hp | hro) | hq
      · exact hβ C (hpq ▸ List.mem_append_left _ (List.mem_append_left _ hp))
      · exact CFGInstance.GenReach.step r hrin hr rfl hrgen hro
      · exact hβ C (hpq ▸ List.mem_append_right _ hq)
    rw [hpq, ih hmid]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [hcons r hr hrin hrgen]

/-! ### Reachability BFS Loop Specifications (`O(|g|)` Instructions) -/

theorem zeroReachLoop_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem k : ℕ) (x : Data 37) (_ : k + rem = g.numNT + 1),
      CFGSetupRegs g x → x.regs rI = k →
      (∀ i < k, x.mem (cfgReachB g + i) = 0) →
      ∃ y, ExecWithin w (.loop (.lt rI rNumNT) zeroReachBody) x y (5 * rem + 2) ∧
        (∀ i < g.numNT + 1, y.mem (cfgReachB g + i) = 0) ∧
        (∀ a < cfgReachB g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 29 → y.regs r = x.regs r)
  | 0, k, x, hk, hR, hi, hinv => by
    have hend : ¬ (Cond.lt rI rNumNT).Holds x := by rw [Cond.holds_lt, hi, hR.rNumNT]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun i h => hinv i (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hR, hi, hinv => by
    have hwb := cfgReachB_add_le_wordBound g
    have hfit_r : Fits w (cfgReachB g + k) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let x1 := ((x.set rAddr (cfgReachB g + k)).write (cfgReachB g + k) 0).set rI (k + 1)
    have h1_ex : ExecWithin (B := .standard) w zeroReachBody x x1 3 := by
      unfold zeroReachBody
      wram_exec [hR.rReachB, hR.rcZero, hR.rcOne, hi, hfit_r, hfit_k1]
    have hx1_fr : ∀ r : Fin 37, r.val < 29 → x1.regs r = x.regs r := fun r hr => by
      simp (disch := decide) only [x1, wr_set_regs_lt29 hr, wr_write_regs_eq]
    have hx1_low : ∀ a < cfgReachB g, x1.mem a = x.mem a := fun a ha => by
      simp only [x1, wr_set_mem_eq, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
    obtain ⟨y, hy_ex, hy_inv, hy_low, hy_fr⟩ :=
      zeroReachLoop_spec g hfit rem (k + 1) x1 (by omega)
        (hR.of_eq_lt25 fun r hr => hx1_fr r (by omega)) (by wram_simp [x1])
        (fun i hi' => by
          simp only [x1, wr_set_mem_eq, Data.write_mem]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · rw [Function.update_of_ne (by omega)]; exact hinv i hlt
          · exact Function.update_self _ _ _)
    have hlt : (Cond.lt rI rNumNT).Holds x := by rw [Cond.holds_lt, hi, hR.rNumNT]; omega
    exact ⟨y, (h1_ex.loop_iter hlt hy_ex).mono (by omega), hy_inv,
      fun a ha => (hy_low a ha).trans (hx1_low a ha),
      fun r hr => (hy_fr r hr).trans (hx1_fr r hr)⟩

/-- Core queue-and-reachability invariant maintained throughout the Corollary 7.2 BFS. -/
structure ReachQueueInv (g : CFGInstance) (qh : ℕ) (x : Data 37) : Prop where
  qh_le_qt : qh ≤ x.regs rQTail
  qt_le_m : x.regs rQTail ≤ g.numNT + 1
  q_lt : ∀ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) < g.numNT + 1
  q_nodup : ∀ i < x.regs rQTail, ∀ j < x.regs rQTail,
    x.mem (cfgQueueB g + i) = x.mem (cfgQueueB g + j) → i = j
  reach_iff : ∀ B < g.numNT + 1,
    x.mem (cfgReachB g + B) =
      if ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = B then 1 else 0
  sound_reach : ∀ B (hB : B < g.numNT + 1),
    x.mem (cfgReachB g + B) = 1 → g.GenReach ⟨B, hB⟩

private theorem cfgMemLayout_of_eq_below_queueB {g : CFGInstance} {m₁ m₂ : ℕ → ℕ}
    (hL : CFGMemLayout g m₁) (h : ∀ a < cfgQueueB g, m₂ a = m₁ a) :
    CFGMemLayout g m₂ :=
  hL.of_eq_below fun a ha => h a (by
    simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add,
      cfgRemB_eq_work]; omega)

private theorem reachPushRHSLoop_spec (g : CFGInstance) (qh A rIdx : ℕ)
    (hA_lt : A < g.numNT + 1) (hrIdx : rIdx < (cfgValidRules g).length)
    (hA_reach : g.GenReach ⟨A, hA_lt⟩)
    (hlhs : ((cfgValidRules g).getD rIdx (0, [])).1 = A)
    (hgen : ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g false 0 B)
    {w : ℕ} (hfit : Fits w (cfgWordBound g)) :
    let off := ((List.range rIdx).map fun i =>
      (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum
    let L := (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length
    ∀ (rem k : ℕ) (x : Data 37) (_ : k + rem = L),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rSigma = off + k → x.regs rREnd = off + L →
      ReachQueueInv g qh x →
      (∀ k' < k, x.mem (cfgReachB g +
        (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k' 0) = 1) →
      ∃ y, ExecWithin w (.loop (.lt rSigma rREnd) reachPushRHSBody) x y (13 * rem + 2) ∧
        ReachQueueInv g qh y ∧
        (∀ B < g.numNT + 1, x.mem (cfgReachB g + B) = 1 → y.mem (cfgReachB g + B) = 1) ∧
        (∀ k' < L, y.mem (cfgReachB g +
          (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k' 0) = 1) ∧
        (∀ idx < qh, y.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgQueueB g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37,
          r ≠ rSigma → r ≠ rQTail → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rAddr →
          y.regs r = x.regs r) := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro k x hk _ _ hsig hre hI hdone
    have hend : ¬ (Cond.lt rSigma rREnd).Holds x := by rw [Cond.holds_lt, hsig, hre]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hI, fun _ _ h => h, fun k' hk' => hdone k' (by omega),
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | succ rem ih =>
    intro k x hk hL hR hsig hre hI hdone
    have hk_lt : k < (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hocc := cfgTotalOcc_le g
    let B := (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k 0
    have hB_mem : B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
      dsimp only [B]; rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt
    have hB_lt : B < g.numNT + 1 := by
      rw [List.getD_eq_getElem _ _ hrIdx] at hB_mem
      exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hB_mem
    have hB_reach : g.GenReach ⟨B, hB_lt⟩ := by
      have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
      let cr := decodeValidRule g ((cfgValidRules g)[rIdx]) hrm
      have hcr_mem : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
      have hcr_in : cr.input = ⟨A, hA_lt⟩ := by
        apply Fin.ext
        dsimp only [cr]
        rw [decodeValidRule_input g _ hrm, ← List.getD_eq_getElem _ _ hrIdx, hlhs]
      have hcr_gen : ∀ C : Fin (g.numNT + 1), Symbol.nonterminal C ∈ cr.output →
          g.IsGenerating C := fun C hC => by
        have hC' : C.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
          rw [List.getD_eq_getElem _ _ hrIdx]
          exact (decodeValidRule_rhsNT_mem_iff g hrm C).mp hC
        exact (activeGen_false_iff g 0 C).mp (hgen C.val hC')
      have hcr_B : Symbol.nonterminal ⟨B, hB_lt⟩ ∈ cr.output := by
        rw [decodeValidRule_rhsNT_mem_iff g hrm ⟨B, hB_lt⟩, ← List.getD_eq_getElem _ _ hrIdx]
        exact hB_mem
      exact CFGInstance.GenReach.step cr hA_reach hcr_mem hcr_in hcr_gen hcr_B
    have hoff_lt : ((List.range rIdx).map fun i =>
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k < cfgTotalNTOcc g := by
      have h1 : ((List.range (rIdx + 1)).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum ≤ cfgTotalNTOcc g := by
        rw [← sum_length_rhsNTs g]
        have htake : List.range (rIdx + 1) =
            (List.range (cfgValidRules g).length).take (rIdx + 1) := by
          apply List.ext_getElem <;>
            simp [Nat.min_eq_left (show rIdx + 1 ≤ (cfgValidRules g).length by omega)]
        conv_rhs =>
          rw [← List.take_append_drop (rIdx + 1) (List.range (cfgValidRules g).length),
            List.map_append, List.sum_append]
        rw [htake]; exact Nat.le_add_right _ _
      rw [List.range_succ, List.map_append, List.sum_append] at h1
      simp only [List.map_singleton, List.sum_singleton] at h1; omega
    have hm_rhs : x.mem (cfgRhsNTB g + (((List.range rIdx).map fun i =>
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k)) = B := by
      rw [← Nat.add_assoc]; exact hL.mem_rhsNT rIdx hrIdx k hk_lt
    have hfit_rn : Fits w (cfgRhsNTB g + (((List.range rIdx).map fun i =>
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k)) := hfit.of_le (by
      have := length_encodeCFGWordRAM_eq g
      simp only [cfgRhsNTB_eq_add]
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
        cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
      omega)
    have hfit_rb : Fits w (cfgReachB g + B) := hfit.of_le (by omega)
    have hfit_s1 : Fits w (((List.range rIdx).map fun i =>
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let rVal := x.mem (cfgReachB g + B)
    let x0 := (((x.set rAddr (cfgRhsNTB g + (((List.range rIdx).map fun i =>
        (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k))).set rTmp1 B).set
        rAddr (cfgReachB g + B)).set rTmp2 rVal
    have h0_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rRhsNTB + rSigma; rTmp1 ← *rAddr;
              rAddr ← rReachB + rTmp1; rTmp2 ← *rAddr ]) x x0 4 := by
      wram_exec [hR.rRhsNTB, hR.rReachB, hsig, hm_rhs, hfit_rn, hfit_rb]
    have hx0_fr : ∀ r : Fin 37,
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rAddr → x0.regs r = x.regs r :=
      fun r h1 h2 h3 => by simp only [x0, wr_set_regs_ne h1, wr_set_regs_ne h2, wr_set_regs_ne h3]
    have hstep : ∃ x₁, ExecWithin w reachPushRHSBody x x₁ 11 ∧
        x₁.regs rSigma = ((List.range rIdx).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + (k + 1) ∧
        ReachQueueInv g qh x₁ ∧
        (∀ C < g.numNT + 1, x.mem (cfgReachB g + C) = 1 → x₁.mem (cfgReachB g + C) = 1) ∧
        x₁.mem (cfgReachB g + B) = 1 ∧
        (∀ idx < qh, x₁.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgQueueB g, x₁.mem a = x.mem a) ∧
        (∀ r : Fin 37,
          r ≠ rSigma → r ≠ rQTail → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rAddr →
          x₁.regs r = x.regs r) := by
      unfold reachPushRHSBody
      by_cases hr0 : rVal = 0
      · have hnotQ : ¬ ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = B := by
          intro hex; have := hI.reach_iff B hB_lt; simp only [hex, ↓reduceIte] at this
          dsimp only [rVal] at hr0; omega
        have hqt_lt : x.regs rQTail < g.numNT + 1 :=
          queue_lt_of_not_mem (fun idx => x.mem (cfgQueueB g + idx)) hI.qt_le_m hB_lt
            hI.q_lt hI.q_nodup hnotQ
        have hce : (Cond.eq rTmp2 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hr0]
        have hfit_q : Fits w (cfgQueueB g + x.regs rQTail) := hfit.of_le (by
          simp only [cfgReachB_eq_add] at hwb; omega)
        have hfit_qt1 : Fits w (x.regs rQTail + 1) := hfit.of_le (by
          simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
        let x1 := (((x0.write (cfgReachB g + B) 1).set rAddr (cfgQueueB g + x.regs rQTail)).write
          (cfgQueueB g + x.regs rQTail) B).set rQTail (x.regs rQTail + 1)
        have h1_ex : ExecWithin (B := .standard) w
            (ram[ *rAddr ← cOne;
                  rAddr ← rQueueB + rQTail; *rAddr ← rTmp1;
                  rQTail ← rQTail + cOne ]) x0 x1 4 := by
          wram_exec [x0, hR.rcOne, hR.rQueueB, hfit_q, hfit_qt1]
        let x2 := x1.set rSigma (((List.range rIdx).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + (k + 1))
        have h2_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma + cOne ]) x1 x2 1 := by
          have hadd : ((List.range rIdx).map fun i =>
              (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k + 1 =
            ((List.range rIdx).map fun i =>
              (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + (k + 1) := by omega
          wram_exec [x1, x0, hsig, hR.rcOne, hfit_s1, hadd]
        have hx2_mem : x2.mem =
            Function.update (Function.update x.mem (cfgReachB g + B) 1)
              (cfgQueueB g + x.regs rQTail) B := rfl
        have hq_at : ∀ idx < x.regs rQTail + 1,
            x2.mem (cfgQueueB g + idx) =
              if idx = x.regs rQTail then B else x.mem (cfgQueueB g + idx) := by
          intro idx _
          rw [hx2_mem]
          rcases eq_or_ne idx (x.regs rQTail) with rfl | hne
          · simp
          · rw [wr_ite_false hne, Function.update_of_ne (by omega),
              Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)]
        have hqt2 : x2.regs rQTail = x.regs rQTail + 1 := by wram_simp [x2, x1]
        refine ⟨x2, (h0_ex.seq ((h1_ex.branch_pos hce).seq h2_ex)).mono (by omega),
          by wram_simp [x2],
          { qh_le_qt := by have := hI.qh_le_qt; omega
            qt_le_m := by omega
            q_lt := fun idx hidx => by
              rw [hqt2] at hidx; rw [hq_at idx hidx]
              split_ifs
              · exact hB_lt
              · exact hI.q_lt idx (by omega)
            q_nodup := fun i hi' j hj' hij => by
              rw [hqt2] at hi' hj'; rw [hq_at i hi', hq_at j hj'] at hij
              split_ifs at hij with hiE hjE
              · omega
              · exact absurd ⟨j, by omega, hij.symm⟩ hnotQ
              · exact absurd ⟨i, by omega, hij⟩ hnotQ
              · exact hI.q_nodup i (by omega) j (by omega) hij
            reach_iff := fun C hC => by
              rw [hqt2]
              conv_lhs => rw [hx2_mem,
                Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)]
              rcases eq_or_ne C B with rfl | hne
              · rw [Function.update_self, wr_ite_true ⟨x.regs rQTail, by omega,
                  by rw [hq_at _ (by omega)]; simp⟩]
              · rw [Function.update_of_ne (by omega), hI.reach_iff C hC]
                have hiff : (∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = C) ↔
                    (∃ idx < x.regs rQTail + 1, x2.mem (cfgQueueB g + idx) = C) := by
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
            sound_reach := fun C hC hCr => by
              rw [hx2_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)] at hCr
              rcases eq_or_ne C B with rfl | hne
              · exact hB_reach
              · rw [Function.update_of_ne (by omega)] at hCr
                exact hI.sound_reach C hC hCr },
          fun C _ hCr => by
            rw [hx2_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)]
            rcases eq_or_ne C B with rfl | hne
            · exact Function.update_self _ _ _
            · rw [Function.update_of_ne (by omega)]; exact hCr,
          by rw [hx2_mem, Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega),
            Function.update_self],
          fun idx hidx => by
            rw [hq_at idx (by have := hI.qh_le_qt; omega),
              wr_ite_false (by have := hI.qh_le_qt; omega)],
          fun a ha => by
            rw [hx2_mem, Function.update_of_ne (by omega),
              Function.update_of_ne (by simp only [cfgReachB_eq_add]; omega)],
          fun r hs hqt ht1 ht2 had => by
            simp only [x2, x1, wr_set_regs_ne hs, wr_set_regs_ne hqt, wr_set_regs_ne had,
              wr_write_regs_eq]
            exact hx0_fr r ht1 ht2 had⟩
      · have hce : ¬ (Cond.eq rTmp2 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hr0]
        have hr1 : x.mem (cfgReachB g + B) = 1 := by
          have := hI.reach_iff B hB_lt
          split_ifs at this
          · exact this
          · exact absurd this hr0
        let x1 := x0.set rSigma (x.regs rSigma)
        have h1_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma ]) x0 x1 1 := by
          wram_exec [x0]
        let x2 := x1.set rSigma (((List.range rIdx).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + (k + 1))
        have h2_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma + cOne ]) x1 x2 1 := by
          have hadd : ((List.range rIdx).map fun i =>
              (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + k + 1 =
            ((List.range rIdx).map fun i =>
              (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum + (k + 1) := by omega
          wram_exec [x1, x0, hsig, hR.rcOne, hfit_s1, hadd]
        refine ⟨x2, (h0_ex.seq ((h1_ex.branch_neg hce).seq h2_ex)).mono (by omega),
          by wram_simp [x2],
          { qh_le_qt := by wram_simp [x2, x1, x0]; exact hI.qh_le_qt
            qt_le_m := by wram_simp [x2, x1, x0]; exact hI.qt_le_m
            q_lt := by wram_simp [x2, x1, x0]; exact hI.q_lt
            q_nodup := by wram_simp [x2, x1, x0]; exact hI.q_nodup
            reach_iff := by wram_simp [x2, x1, x0]; exact hI.reach_iff
            sound_reach := hI.sound_reach },
          fun _ _ h => h, hr1, fun _ _ => rfl, fun _ _ => rfl,
          fun r hs _ ht1 ht2 had => by
            simp only [x2, x1, wr_set_regs_ne hs]
            exact hx0_fr r ht1 ht2 had⟩
    obtain ⟨x₁, hx₁_ex, hx₁_sig, hx₁_I, hx₁_mono,
      hx₁_B, hx₁_q, hx₁_low, hx₁_fr⟩ := hstep
    have hL₁ : CFGMemLayout g x₁.mem := cfgMemLayout_of_eq_below_queueB hL hx₁_low
    have hR₁ : CFGSetupRegs g x₁ :=
      hR.of_eq_lt25 fun r hr => hx₁_fr r
        (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
        (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
        (fin37_ne_of_lt25 hr (by decide))
    have hre₁ : x₁.regs rREnd =
        ((List.range rIdx).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum +
        (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length :=
      (hx₁_fr rREnd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hre
    obtain ⟨y, hy_ex, hy_I, hy_mono, hy_done, hy_q, hy_low, hy_fr⟩ :=
      ih (k + 1) x₁ (by omega) hL₁ hR₁ hx₁_sig hre₁ hx₁_I (fun k' hk' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
        · have hk'_len : k' < (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length := by omega
          have hm : (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k' 0 ∈
              ruleRHSNTs ((cfgValidRules g)[rIdx]) := by
            have h1 : (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k' 0 ∈
                ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
              rw [List.getD_eq_getElem _ _ hk'_len]; exact List.getElem_mem hk'_len
            rw [← List.getD_eq_getElem _ _ hrIdx]; exact h1
          have hlt_m : (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).getD k' 0 <
              g.numNT + 1 := cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx) hm
          exact hx₁_mono _ hlt_m (hdone k' hlt)
        · exact hx₁_B)
    have hlt_loop : (Cond.lt rSigma rREnd).Holds x := by rw [Cond.holds_lt, hsig, hre]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_I,
      fun C hC hCr => hy_mono C hC (hx₁_mono C hC hCr), hy_done,
      fun idx hidx => (hy_q idx hidx).trans (hx₁_q idx hidx),
      fun a ha => (hy_low a ha).trans (hx₁_low a ha),
      fun r h1 h2 h3 h4 h5 => (hy_fr r h1 h2 h3 h4 h5).trans (hx₁_fr r h1 h2 h3 h4 h5)⟩

private theorem reachCheckRuleLoop_spec (g : CFGInstance) (qh A : ℕ)
    (hA_lt : A < g.numNT + 1) (hA_reach : g.GenReach ⟨A, hA_lt⟩) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    let off := ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum
    let L := (cfgLHSRulesList g A).length
    ∀ (rem j : ℕ) (x : Data 37) (_ : j + rem = L),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rJ = off + j → x.regs rJEnd = off + L →
      x.regs rCur = A → x.regs rQHead = qh →
      (x.regs rOut = 0 ∨ x.regs rOut = 1) →
      (∀ rIdx < (cfgValidRules g).length,
        x.mem (cfgRemB g + rIdx) = 0 ↔
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g false 0 B) →
      ReachQueueInv g qh x →
      ∃ y, ExecWithin w (.loop (.lt rJ rJEnd) reachCheckRuleBody) x y
          (22 * rem + 13 * (((cfgLHSRulesList g A).drop j).map fun rIdx =>
            (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum + 2) ∧
        ReachQueueInv g qh y ∧
        (∀ B < g.numNT + 1, x.mem (cfgReachB g + B) = 1 → y.mem (cfgReachB g + B) = 1) ∧
        (∀ idx, j ≤ idx → idx < L →
          let rIdx := (cfgLHSRulesList g A).getD idx 0
          x.mem (cfgRemB g + rIdx) = 0 →
            ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
              y.mem (cfgReachB g + B) = 1) ∧
        (y.regs rOut = 0 ∨ y.regs rOut = 1) ∧
        (y.regs rOut = 1 ↔ x.regs rOut = 1 ∧
          ∀ idx, j ≤ idx → idx < L →
            let rIdx := (cfgLHSRulesList g A).getD idx 0
            x.mem (cfgRemB g + rIdx) = 0 →
              x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A)) ∧
        (∀ idx < qh, y.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgQueueB g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 25 → y.regs r = x.regs r) ∧
        y.regs rQHead = qh := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro j x hj _ _ hrJ hrJE _ hqh hout _ hI
    have hend : ¬ (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hI, fun _ _ h => h,
      fun idx h1 h2 => by omega, hout,
      ⟨fun h => ⟨h, fun idx h1 h2 => by omega⟩, fun h => h.1⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hqh⟩
  | succ rem ih =>
    intro j x hj hL hR hrJ hrJE hcur hqh hout hremIff hI
    have hj_lt : j < (cfgLHSRulesList g A).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hRle := length_cfgValidRules_le g
    have hocc := cfgTotalOcc_le g
    let rIdx := (cfgLHSRulesList g A).getD j 0
    have hrIdx_mem : rIdx ∈ cfgLHSRulesList g A := by
      dsimp only [rIdx]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have ⟨hrIdx_lt, hrIdx_lhs⟩ := (mem_cfgLHSRulesList_iff g).mp hrIdx_mem
    have hdrop : (cfgLHSRulesList g A).drop j = rIdx :: (cfgLHSRulesList g A).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj_lt]
      dsimp only [rIdx]; rw [List.getD_eq_getElem _ _ hj_lt]
    have hsum_drop :
        (((cfgLHSRulesList g A).drop j).map fun r =>
          (ruleRHSNTs ((cfgValidRules g).getD r (0, []))).length).sum =
        (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length +
        (((cfgLHSRulesList g A).drop (j + 1)).map fun r =>
          (ruleRHSNTs ((cfgValidRules g).getD r (0, []))).length).sum := by
      rw [hdrop, List.map_cons, List.sum_cons]
    have hoff_lt : ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j <
        (cfgValidRules g).length := by
      have h1 : ((List.range (A + 1)).map fun B => (cfgLHSRulesList g B).length).sum ≤
          (cfgValidRules g).length := by
        rw [← sum_length_cfgLHSRulesList g]
        have htake : List.range (A + 1) = (List.range (g.numNT + 1)).take (A + 1) := by
          apply List.ext_getElem <;> simp [Nat.min_eq_left (show A + 1 ≤ g.numNT + 1 by omega)]
        conv_rhs =>
          rw [← List.take_append_drop (A + 1) (List.range (g.numNT + 1)), List.map_append,
            List.sum_append]
        rw [htake]; exact Nat.le_add_right _ _
      rw [List.range_succ, List.map_append, List.sum_append] at h1
      simp only [List.map_singleton, List.sum_singleton] at h1; omega
    have hm_lr : x.mem (cfgLhsRuleB g + (((List.range A).map fun B =>
        (cfgLHSRulesList g B).length).sum + j)) = rIdx := by
      rw [← Nat.add_assoc]; exact hL.mem_lhsRule A hA_lt j hj_lt
    have hfit_lr : Fits w (cfgLhsRuleB g + (((List.range A).map fun B =>
        (cfgLHSRulesList g B).length).sum + j)) := hfit.of_le (by
      have := length_encodeCFGWordRAM_eq g
      simp only [cfgLhsRuleB_eq_add]
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
        cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
      omega)
    have hfit_rem : Fits w (cfgRemB g + rIdx) := hfit.of_le (by
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
        cfgSumB_eq_add] at hwb; omega)
    have hfit_j1 : Fits w (((List.range A).map fun B =>
        (cfgLHSRulesList g B).length).sum + j + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let remVal := x.mem (cfgRemB g + rIdx)
    let x0 := (((x.set rAddr (cfgLhsRuleB g + (((List.range A).map fun B =>
        (cfgLHSRulesList g B).length).sum + j))).set rI rIdx).set
        rAddr (cfgRemB g + rIdx)).set rTmp1 remVal
    have h0_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rLhsRuleB + rJ; rI ← *rAddr;
              rAddr ← rRemB + rI; rTmp1 ← *rAddr ]) x x0 4 := by
      wram_exec [hR.rLhsRuleB, hR.rRemB, hrJ, hm_lr, hfit_lr, hfit_rem]
    have hx0_fr : ∀ r : Fin 37,
        r ≠ rI → r ≠ rTmp1 → r ≠ rAddr → x0.regs r = x.regs r :=
      fun r h1 h2 h3 => by simp only [x0, wr_set_regs_ne h1, wr_set_regs_ne h2, wr_set_regs_ne h3]
    have hstep : ∃ x₁, ExecWithin w reachCheckRuleBody x x₁
        (20 + 13 * (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length) ∧
        x₁.regs rJ = ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + (j + 1) ∧
        x₁.regs rJEnd = x.regs rJEnd ∧ x₁.regs rCur = A ∧ x₁.regs rQHead = qh ∧
        ReachQueueInv g qh x₁ ∧
        (∀ B < g.numNT + 1, x.mem (cfgReachB g + B) = 1 → x₁.mem (cfgReachB g + B) = 1) ∧
        (x.mem (cfgRemB g + rIdx) = 0 →
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
            x₁.mem (cfgReachB g + B) = 1) ∧
        (x₁.regs rOut = 0 ∨ x₁.regs rOut = 1) ∧
        (x₁.regs rOut = 1 ↔ x.regs rOut = 1 ∧
          (x.mem (cfgRemB g + rIdx) = 0 → x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A))) ∧
        (∀ idx < qh, x₁.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ a < cfgQueueB g, x₁.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 25 → x₁.regs r = x.regs r) := by
      unfold reachCheckRuleBody
      by_cases hrem0 : remVal = 0
      · have hce0 : (Cond.eq rTmp1 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hrem0]
        have hfit_sum : Fits w (cfgSumB g + rIdx) := hfit.of_le (by
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add,
            cfgGenB_eq_add] at hwb; omega)
        have hfit_len : Fits w (cfgLenB g + A) := hfit.of_le (by
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add] at hwb; omega)
        let sVal := x.mem (cfgSumB g + rIdx)
        let lVal := x.mem (cfgLenB g + A)
        let x1 := (((x0.set rAddr (cfgSumB g + rIdx)).set rTmp1 sVal).set
          rAddr (cfgLenB g + A)).set rTmp2 lVal
        have h1_ex : ExecWithin (B := .standard) w
            (ram[ rAddr ← rSumB + rI; rTmp1 ← *rAddr;
                  rAddr ← rLenB + rCur; rTmp2 ← *rAddr ]) x0 x1 4 := by
          wram_exec [x0, hR.rSumB, hR.rLenB, hcur, hfit_sum, hfit_len]
        have hx1_fr : ∀ r : Fin 37, r ≠ rI → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rAddr →
            x1.regs r = x.regs r := fun r h1 h2 h3 h4 => by
          simp only [x1, wr_set_regs_ne h2, wr_set_regs_ne h3, wr_set_regs_ne h4]
          exact hx0_fr r h1 h2 h4
        let out' := if sVal = lVal then x.regs rOut else 0
        have hcmp : ∃ x2, ExecWithin (B := .standard) w
            (Code.branch (.eq rTmp1 rTmp2) (ram[ rJ ← rJ ]) (ram[ rOut ← cZero ])) x1 x2 3 ∧
            x2.mem = x.mem ∧ x2.regs rOut = out' ∧
            (∀ r : Fin 37,
              r ≠ rOut → r ≠ rI → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rAddr →
              x2.regs r = x.regs r) ∧
            x2.regs rI = rIdx := by
          by_cases heq : sVal = lVal
          · have hce1 : (Cond.eq rTmp1 rTmp2).Holds x1 := by
              rw [Cond.holds_eq]; wram_simp [x1, heq]
            let x2 := x1.set rJ (x.regs rJ)
            have hex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x1 x2 1 := by
              wram_exec [x1, x0]
            refine ⟨x2, (hex.branch_pos hce1).mono (by omega), rfl,
              by wram_simp [x2, x1, x0, out', heq],
              fun r h0 h1 h2 h3 h4 => by
                by_cases hJ : r = rJ
                · subst hJ; wram_simp [x2]
                · rw [wr_set_regs_ne hJ]; exact hx1_fr r h1 h2 h3 h4,
              by wram_simp [x2, x1, x0]⟩
          · have hce1 : ¬ (Cond.eq rTmp1 rTmp2).Holds x1 := by
              rw [Cond.holds_eq]; wram_simp [x1, heq]
            let x2 := x1.set rOut 0
            have hex : ExecWithin (B := .standard) w (ram[ rOut ← cZero ]) x1 x2 1 := by
              wram_exec [x1, x0, hR.rcZero]
            refine ⟨x2, (hex.branch_neg hce1).mono (by omega), rfl,
              by wram_simp [x2, out', heq],
              fun r h0 h1 h2 h3 h4 => by
                rw [wr_set_regs_ne h0]; exact hx1_fr r h1 h2 h3 h4,
              by wram_simp [x2, x1, x0]⟩
        obtain ⟨x2, hx2_ex, hx2_mem, hx2_out, hx2_fr, hx2_i⟩ := hcmp
        let offR := ((List.range rIdx).map fun i =>
          (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum
        let L_R := (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length
        have hoffR_end : ((List.range (rIdx + 1)).map fun i =>
            (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length).sum = offR + L_R := by
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton, offR, L_R]
        have hm_ro : x2.mem (cfgRhsOffB g + rIdx) = offR :=
          hx2_mem ▸ hL.mem_rhsOff rIdx (by omega)
        have hm_re : x2.mem (cfgRhsOffB g + rIdx + 1) = offR + L_R := by
          rw [hx2_mem, show cfgRhsOffB g + rIdx + 1 = cfgRhsOffB g + (rIdx + 1) by omega,
            hL.mem_rhsOff (rIdx + 1) (by omega), hoffR_end]
        have hfit_ro : Fits w (cfgRhsOffB g + rIdx) := hfit.of_le (by
          have := length_encodeCFGWordRAM_eq g
          simp only [cfgRhsOffB_eq_add]
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
            cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
          omega)
        have hfit_re : Fits w (cfgRhsOffB g + rIdx + 1) := hfit.of_le (by
          have := length_encodeCFGWordRAM_eq g
          simp only [cfgRhsOffB_eq_add]
          simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
            cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
          omega)
        let x3 := (((x2.set rAddr (cfgRhsOffB g + rIdx)).set rSigma offR).set
          rAddr (cfgRhsOffB g + rIdx + 1)).set rREnd (offR + L_R)
        have h3_ex : ExecWithin (B := .standard) w
            (ram[ rAddr ← rRhsOffB + rI; rSigma ← *rAddr;
                  rAddr ← rAddr + cOne; rREnd ← *rAddr ]) x2 x3 4 := by
          have hrRO : x2.regs rRhsOffB = cfgRhsOffB g :=
            (hx2_fr rRhsOffB (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              hR.rRhsOffB
          have hrC1 : x2.regs cOne = 1 :=
            (hx2_fr cOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.rcOne
          wram_exec [hrRO, hrC1, hx2_i, hm_ro, hm_re, hfit_ro, hfit_re]
        have hx3_fr : ∀ r : Fin 37, r ≠ rOut → r ≠ rSigma → r ≠ rI → r ≠ rTmp1 →
            r ≠ rTmp2 → r ≠ rAddr → r ≠ rREnd → x3.regs r = x.regs r :=
          fun r h0 hsig h1 h2 h3 h4 h5 => by
            simp only [x3, wr_set_regs_ne hsig, wr_set_regs_ne h4, wr_set_regs_ne h5]
            exact hx2_fr r h0 h1 h2 h3 h4
        have hI3 : ReachQueueInv g qh x3 := by
          have hqt3 : x3.regs rQTail = x.regs rQTail :=
            hx3_fr rQTail (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
          have hmem3 : x3.mem = x.mem := hx2_mem
          exact
            { qh_le_qt := hqt3 ▸ hI.qh_le_qt
              qt_le_m := hqt3 ▸ hI.qt_le_m
              q_lt := by rw [hqt3, hmem3]; exact hI.q_lt
              q_nodup := by rw [hqt3, hmem3]; exact hI.q_nodup
              reach_iff := by rw [hqt3, hmem3]; exact hI.reach_iff
              sound_reach := by rw [hmem3]; exact hI.sound_reach }
        obtain ⟨x4, hx4_ex, hx4_I, hx4_mono, hx4_done, hx4_q, hx4_low, hx4_fr⟩ :=
          reachPushRHSLoop_spec g qh A rIdx hA_lt hrIdx_lt hA_reach hrIdx_lhs
            ((hremIff rIdx hrIdx_lt).mp hrem0) hfit L_R 0 x3 (by omega)
            (hx2_mem ▸ hL)
            (hR.of_eq_lt25 fun r hr => hx3_fr r
              (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
              (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
              (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
              (fin37_ne_of_lt25 hr (by decide)))
            (by wram_simp [x3]; rfl) (by wram_simp [x3]; rfl) hI3
            (fun _ hk' => absurd hk' (Nat.not_lt_zero _))
        have hx4_j : x4.regs rJ =
            ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j :=
          (hx4_fr rJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hx3_fr rJ (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans hrJ)
        have hx4_c1 : x4.regs cOne = 1 :=
          (hx4_fr cOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hx3_fr cOne (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans hR.rcOne)
        let x5 := x4.set rJ (((List.range A).map fun B => (cfgLHSRulesList g B).length).sum +
          (j + 1))
        have h5_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ + cOne ]) x4 x5 1 := by
          have hadd : ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j + 1 =
              ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + (j + 1) := by omega
          wram_exec [hx4_j, hx4_c1, hfit_j1, hadd]
        have hx5_out : x5.regs rOut = out' := by
          rw [wr_set_regs_ne (by decide), hx4_fr rOut (by decide) (by decide) (by decide)
            (by decide) (by decide)]
          wram_simp [x3, hx2_out]
        have hx5_I : ReachQueueInv g qh x5 :=
          { qh_le_qt := by wram_simp [x5]; exact hx4_I.qh_le_qt
            qt_le_m := by wram_simp [x5]; exact hx4_I.qt_le_m
            q_lt := by wram_simp [x5]; exact hx4_I.q_lt
            q_nodup := by wram_simp [x5]; exact hx4_I.q_nodup
            reach_iff := by wram_simp [x5]; exact hx4_I.reach_iff
            sound_reach := hx4_I.sound_reach }
        have htot : ExecWithin w reachCheckRuleBody x x5 (20 + 13 * L_R) := by
          unfold reachCheckRuleBody
          exact (h0_ex.seq
            ((((h1_ex.seq (hx2_ex.seq (h3_ex.seq hx4_ex))).branch_pos hce0)).seq h5_ex)).mono
            (by omega)
        refine ⟨x5, htot, by wram_simp [x5],
          (wr_set_regs_ne (by decide)).trans
            ((hx4_fr rJEnd (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (hx3_fr rJEnd (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide))),
          (wr_set_regs_ne (by decide)).trans
            ((hx4_fr rCur (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hx3_fr rCur (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans hcur)),
          (wr_set_regs_ne (by decide)).trans
            ((hx4_fr rQHead (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hx3_fr rQHead (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans hqh)),
          hx5_I,
          fun B hB hBr => hx4_mono B hB (hx2_mem.symm ▸ hBr),
          fun _ B hB => by
            obtain ⟨k', hk', hget⟩ := List.mem_iff_getElem.mp hB
            have hk'' := hx4_done k' hk'
            rwa [List.getD_eq_getElem _ _ hk', hget] at hk'',
          by rw [hx5_out]; dsimp only [out']; split_ifs <;> simp [hout],
          by
            dsimp only [remVal] at hrem0
            rw [hx5_out]; dsimp only [out', sVal, lVal]
            by_cases heq : x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A)
            · simp [heq]
            · simp [heq, hrem0],
          fun idx hidx => (hx4_q idx hidx).trans (congrFun hx2_mem _),
          fun a ha => (hx4_low a ha).trans (congrFun hx2_mem _),
          fun r hr =>
            (wr_set_regs_ne (fin37_ne_of_lt25 hr (by decide))).trans
              ((hx4_fr r
                (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
                (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
                (fin37_ne_of_lt25 hr (by decide))).trans
                (hx3_fr r
                  (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
                  (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
                  (fin37_ne_of_lt25 hr (by decide)) (fin37_ne_of_lt25 hr (by decide))
                  (fin37_ne_of_lt25 hr (by decide))))⟩
      · have hce0 : ¬ (Cond.eq rTmp1 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hrem0]
        let x1 := x0.set rJ (x.regs rJ)
        have h1_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ ]) x0 x1 1 := by wram_exec [x0]
        let x2 := x1.set rJ (((List.range A).map fun B => (cfgLHSRulesList g B).length).sum +
          (j + 1))
        have h2_ex : ExecWithin (B := .standard) w (ram[ rJ ← rJ + cOne ]) x1 x2 1 := by
          have hadd : ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + j + 1 =
              ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum + (j + 1) := by omega
          wram_exec [x1, x0, hrJ, hR.rcOne, hfit_j1, hadd]
        refine ⟨x2, (h0_ex.seq ((h1_ex.branch_neg hce0).seq h2_ex)).mono (by omega),
          by wram_simp [x2], by wram_simp [x2, x1, x0], by wram_simp [x2, x1, x0, hcur],
          by wram_simp [x2, x1, x0, hqh],
          { qh_le_qt := by wram_simp [x2, x1, x0]; exact hI.qh_le_qt
            qt_le_m := by wram_simp [x2, x1, x0]; exact hI.qt_le_m
            q_lt := by wram_simp [x2, x1, x0]; exact hI.q_lt
            q_nodup := by wram_simp [x2, x1, x0]; exact hI.q_nodup
            reach_iff := by wram_simp [x2, x1, x0]; exact hI.reach_iff
            sound_reach := hI.sound_reach },
          fun _ _ h => h, fun h0 => absurd h0 hrem0,
          by wram_simp [x2, x1, x0]; exact hout,
          by
            dsimp only [remVal] at hrem0
            have hx2_out : x2.regs rOut = x.regs rOut := by wram_simp [x2, x1, x0]
            rw [hx2_out]; simp [hrem0],
          fun _ _ => rfl, fun _ _ => rfl,
          fun r hr => by
            simp (disch := decide) only [x2, x1, x0, wr_set_regs_lt25 hr]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_j, hx₁_je, hx₁_cur, hx₁_qh, hx₁_I, hx₁_mono, hx₁_rB,
      hx₁_out01, hx₁_outIff, hx₁_q, hx₁_low, hx₁_fr⟩ := hstep
    have hL₁ : CFGMemLayout g x₁.mem := cfgMemLayout_of_eq_below_queueB hL hx₁_low
    have hrem₁ : ∀ r < (cfgValidRules g).length,
        x₁.mem (cfgRemB g + r) = 0 ↔
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD r (0, [])), ActiveGen g false 0 B :=
      fun r hr => by
        rw [hx₁_low (cfgRemB g + r) (by
          simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
        exact hremIff r hr
    obtain ⟨y, hy_ex, hy_I, hy_mono, hy_rB, hy_out01, hy_outIff, hy_q, hy_low, hy_fr, hy_qh⟩ :=
      ih (j + 1) x₁ (by omega) hL₁ (hR.of_eq_lt25 hx₁_fr) hx₁_j (hx₁_je.trans hrJE)
        hx₁_cur hx₁_qh hx₁_out01 hrem₁ hx₁_I
    have hlt_loop : (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    refine ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by rw [hsum_drop]; omega),
      hy_I, fun B hB hBr => hy_mono B hB (hx₁_mono B hB hBr),
      fun idx hge hlt hrem0 B hB => by
        rcases eq_or_ne idx j with rfl | hne
        · have hBlt : B < g.numNT + 1 := by
            rw [List.getD_eq_getElem _ _ hrIdx_lt] at hB
            exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx_lt) hB
          exact hy_mono B hBlt (hx₁_rB hrem0 B hB)
        · have hrIdx_mem' : (cfgLHSRulesList g A).getD idx 0 ∈ cfgLHSRulesList g A := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          have hrIdx' : (cfgLHSRulesList g A).getD idx 0 < (cfgValidRules g).length :=
            ((mem_cfgLHSRulesList_iff g).mp hrIdx_mem').1
          have hrem0' : x₁.mem (cfgRemB g + (cfgLHSRulesList g A).getD idx 0) = 0 := by
            rw [hx₁_low (cfgRemB g + (cfgLHSRulesList g A).getD idx 0)
              (by
                simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                  cfgSumB_eq_add]; omega)]
            exact hrem0
          exact hy_rB idx (by omega) hlt hrem0' B hB,
      hy_out01,
      by
        rw [hy_outIff, hx₁_outIff]
        constructor
        · rintro ⟨⟨ho, hj_ok⟩, hrest⟩
          refine ⟨ho, fun idx hge hlt hrem0 => ?_⟩
          rcases eq_or_ne idx j with rfl | hne
          · exact hj_ok hrem0
          · have hrIdx_mem' : (cfgLHSRulesList g A).getD idx 0 ∈ cfgLHSRulesList g A := by
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
            have hrIdx' : (cfgLHSRulesList g A).getD idx 0 < (cfgValidRules g).length :=
              ((mem_cfgLHSRulesList_iff g).mp hrIdx_mem').1
            have hrem0' : x₁.mem (cfgRemB g + (cfgLHSRulesList g A).getD idx 0) = 0 := by
              rw [hx₁_low (cfgRemB g + (cfgLHSRulesList g A).getD idx 0)
                (by
                  simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                    cfgSumB_eq_add]; omega)]
              exact hrem0
            have hEq := hrest idx (by omega) hlt hrem0'
            rwa [hx₁_low (cfgSumB g + (cfgLHSRulesList g A).getD idx 0)
                (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
              hx₁_low (cfgLenB g + A) (by simp only [cfgQueueB_eq_add]; omega)] at hEq
        · rintro ⟨ho, hall⟩
          refine ⟨⟨ho, hall j le_rfl hj_lt⟩, fun idx hge hlt hrem0' => ?_⟩
          have hrIdx_mem' : (cfgLHSRulesList g A).getD idx 0 ∈ cfgLHSRulesList g A := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          have hrIdx' : (cfgLHSRulesList g A).getD idx 0 < (cfgValidRules g).length :=
            ((mem_cfgLHSRulesList_iff g).mp hrIdx_mem').1
          rw [hx₁_low (cfgRemB g + (cfgLHSRulesList g A).getD idx 0)
            (by
              simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                cfgSumB_eq_add]; omega)] at hrem0'
          rw [hx₁_low (cfgSumB g + (cfgLHSRulesList g A).getD idx 0)
              (by simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
            hx₁_low (cfgLenB g + A) (by simp only [cfgQueueB_eq_add]; omega)]
          exact hall idx (by omega) hlt hrem0',
      fun idx hidx => (hy_q idx hidx).trans (hx₁_q idx hidx),
      fun a ha => (hy_low a ha).trans (hx₁_low a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr), hy_qh⟩

/-- Total LHS rules remaining across nonterminals not yet popped by the reachability BFS. -/
@[expose] def remReachRules (g : CFGInstance) (popped : List ℕ) : ℕ :=
  (((List.range (g.numNT + 1)).filter fun B => decide (B ∉ popped)).map
    fun B => (cfgLHSRulesList g B).length).sum

/-- Total RHS nonterminal occurrences remaining across unpopped nonterminals' LHS rules. -/
@[expose] def remReachOcc (g : CFGInstance) (popped : List ℕ) : ℕ :=
  (((List.range (g.numNT + 1)).filter fun B => decide (B ∉ popped)).map
    fun B => ((cfgLHSRulesList g B).map fun rIdx =>
      (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum).sum

theorem reachBFSOuterLoop_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem : ℕ) (x : Data 37) (_ : x.regs rQHead + rem = g.numNT + 1),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      (x.regs rOut = 0 ∨ x.regs rOut = 1) →
      (∀ rIdx < (cfgValidRules g).length,
        x.mem (cfgRemB g + rIdx) = 0 ↔
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])), ActiveGen g false 0 B) →
      ReachQueueInv g (x.regs rQHead) x →
      (∀ idx < x.regs rQHead,
        let A := x.mem (cfgQueueB g + idx)
        ∀ rIdx ∈ cfgLHSRulesList g A, x.mem (cfgRemB g + rIdx) = 0 →
          ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
            x.mem (cfgReachB g + B) = 1) →
      let popped := (List.range (x.regs rQHead)).map fun idx => x.mem (cfgQueueB g + idx)
      ∃ y, ExecWithin w (.loop (.lt rQHead rQTail) reachBFSOuterBody) x y
          (11 * rem + 22 * remReachRules g popped + 13 * remReachOcc g popped + 2) ∧
        ReachQueueInv g (y.regs rQHead) y ∧
        y.regs rQHead = y.regs rQTail ∧
        x.regs rQHead ≤ y.regs rQHead ∧
        (∀ idx < x.regs rQHead, y.mem (cfgQueueB g + idx) = x.mem (cfgQueueB g + idx)) ∧
        (∀ B < g.numNT + 1, x.mem (cfgReachB g + B) = 1 → y.mem (cfgReachB g + B) = 1) ∧
        (∀ idx < y.regs rQHead,
          let A := y.mem (cfgQueueB g + idx)
          ∀ rIdx ∈ cfgLHSRulesList g A, x.mem (cfgRemB g + rIdx) = 0 →
            ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
              y.mem (cfgReachB g + B) = 1) ∧
        (y.regs rOut = 0 ∨ y.regs rOut = 1) ∧
        (y.regs rOut = 1 ↔ x.regs rOut = 1 ∧
          ∀ idx, x.regs rQHead ≤ idx → idx < y.regs rQHead →
            let A := y.mem (cfgQueueB g + idx)
            ∀ rIdx ∈ cfgLHSRulesList g A, x.mem (cfgRemB g + rIdx) = 0 →
              x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A)) ∧
        (∀ a < cfgQueueB g, y.mem a = x.mem a)
  | 0, x, hrem, _, _, hout, _, hI, hclosed => by
    have hqt : x.regs rQHead = x.regs rQTail := by
      have := hI.qh_le_qt; have := hI.qt_le_m; omega
    have hend : ¬ (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hI, hqt, le_rfl,
      fun _ _ => rfl, fun _ _ h => h, hclosed, hout,
      ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩, fun _ _ => rfl⟩
  | rem + 1, x, hrem, hL, hR, hout, hremIff, hI, hclosed => by
    dsimp only
    by_cases hlt : x.regs rQHead < x.regs rQTail
    · let qh := x.regs rQHead
      let A := x.mem (cfgQueueB g + qh)
      have hA_lt : A < g.numNT + 1 := hI.q_lt qh hlt
      have hA_reach : g.GenReach ⟨A, hA_lt⟩ :=
        hI.sound_reach A hA_lt (by rw [hI.reach_iff A hA_lt, wr_ite_true ⟨qh, hlt, rfl⟩])
      have hwb := cfgReachB_add_le_wordBound g
      let offA := ((List.range A).map fun B => (cfgLHSRulesList g B).length).sum
      let L_A := (cfgLHSRulesList g A).length
      have hoff_end : ((List.range (A + 1)).map fun B => (cfgLHSRulesList g B).length).sum =
          offA + L_A := by
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, offA, L_A]
      have hm_off : x.mem (cfgLhsOffB g + A) = offA := hL.mem_lhsOff A (by omega)
      have hm_end : x.mem (cfgLhsOffB g + A + 1) = offA + L_A := by
        rw [show cfgLhsOffB g + A + 1 = cfgLhsOffB g + (A + 1) by omega,
          hL.mem_lhsOff (A + 1) (by omega), hoff_end]
      have hfit_q : Fits w (cfgQueueB g + qh) := hfit.of_le (by
        simp only [cfgReachB_eq_add] at hwb; omega)
      have hfit_qh1 : Fits w (qh + 1) := hfit.of_le (by
        simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
      have hfit_lo : Fits w (cfgLhsOffB g + A) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgLhsOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      have hfit_lo1 : Fits w (cfgLhsOffB g + A + 1) := hfit.of_le (by
        have := length_encodeCFGWordRAM_eq g
        simp only [cfgLhsOffB_eq_add]
        simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
          cfgSumB_eq_add, cfgRemB_eq_work, cfgWorkBase_eq_succ] at hwb
        omega)
      let x0 := ((((((x.set rAddr (cfgQueueB g + qh)).set rCur A).set rQHead (qh + 1)).set
        rAddr (cfgLhsOffB g + A)).set rJ offA).set rAddr (cfgLhsOffB g + A + 1)).set
        rJEnd (offA + L_A)
      have h0_ex : ExecWithin (B := .standard) w
          (ram[ rAddr ← rQueueB + rQHead; rCur ← *rAddr;
                rQHead ← rQHead + cOne;
                rAddr ← rLhsOffB + rCur; rJ ← *rAddr;
                rAddr ← rAddr + cOne; rJEnd ← *rAddr ]) x x0 7 := by
        have hqh_eq : x.regs rQHead = qh := rfl
        have hA_eq : x.mem (cfgQueueB g + qh) = A := rfl
        wram_exec [hR.rQueueB, hR.rcOne, hR.rLhsOffB, hqh_eq, hA_eq, hm_off, hm_end,
          hfit_q, hfit_qh1, hfit_lo, hfit_lo1]
      have hx0_fr25 : ∀ r : Fin 37, r.val < 25 → x0.regs r = x.regs r := fun r hr => by
        simp (disch := decide) only [x0, wr_set_regs_lt25 hr]
      have hI0 : ReachQueueInv g (qh + 1) x0 :=
        { qh_le_qt := by wram_simp [x0]; omega
          qt_le_m := by wram_simp [x0]; exact hI.qt_le_m
          q_lt := by wram_simp [x0]; exact hI.q_lt
          q_nodup := by wram_simp [x0]; exact hI.q_nodup
          reach_iff := by wram_simp [x0]; exact hI.reach_iff
          sound_reach := hI.sound_reach }
      obtain ⟨x₁, hx₁_ex, hx₁_I, hx₁_mono, hx₁_rB, hx₁_out01, hx₁_outIff,
          hx₁_q, hx₁_low, hx₁_fr25, hx₁_qh⟩ :=
        reachCheckRuleLoop_spec g (qh + 1) A hA_lt hA_reach hfit L_A 0 x0 (by omega)
          hL (hR.of_eq_lt25 hx0_fr25) (by wram_simp [x0]; rfl) (by wram_simp [x0]; rfl)
          (by wram_simp [x0]) (by wram_simp [x0]) (by wram_simp [x0]; exact hout)
          hremIff hI0
      have hL₁ : CFGMemLayout g x₁.mem := cfgMemLayout_of_eq_below_queueB hL hx₁_low
      have hrem₁ : ∀ r < (cfgValidRules g).length,
          x₁.mem (cfgRemB g + r) = 0 ↔
            ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD r (0, [])), ActiveGen g false 0 B :=
        fun r hr => by
          rw [hx₁_low (cfgRemB g + r) (by
            simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
          exact hremIff r hr
      have hclosed₁ : ∀ idx < x₁.regs rQHead,
          let C := x₁.mem (cfgQueueB g + idx)
          ∀ rIdx ∈ cfgLHSRulesList g C, x₁.mem (cfgRemB g + rIdx) = 0 →
            ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
              x₁.mem (cfgReachB g + B) = 1 := by
        intro idx hidx C rIdx hrMem hrem0 B hB
        rw [hx₁_qh] at hidx
        have hC_eq : C = x.mem (cfgQueueB g + idx) := hx₁_q idx hidx
        have hrIdx_lt : rIdx < (cfgValidRules g).length := (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
        have hB_lt : B < g.numNT + 1 := by
          rw [List.getD_eq_getElem _ _ hrIdx_lt] at hB
          exact cfgValidRules_rhsNT_lt g (List.getElem_mem hrIdx_lt) hB
        rw [hx₁_low (cfgRemB g + rIdx)
          (by
            simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
              cfgSumB_eq_add]; omega)] at hrem0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | rfl
        · exact hx₁_mono B hB_lt (hclosed idx hlt' rIdx (hC_eq ▸ hrMem) hrem0 B hB)
        · rw [hC_eq] at hrMem
          obtain ⟨j', hj', hget⟩ := List.mem_iff_getElem.mp hrMem
          have hgetD : (cfgLHSRulesList g A).getD j' 0 = rIdx := by
            rw [List.getD_eq_getElem _ _ hj']; exact hget
          exact hx₁_rB j' (Nat.zero_le _) hj' (hgetD.symm ▸ hrem0) B (hgetD.symm ▸ hB)
      obtain ⟨y, hy_ex, hy_I, hy_eq, hy_qh_ge, hy_q, hy_mono, hy_closed, hy_out01, hy_outIff,
          hy_low⟩ :=
        reachBFSOuterLoop_spec g hfit rem x₁ (by rw [hx₁_qh]; omega)
          hL₁ (hR.of_eq_lt25 fun r hr => (hx₁_fr25 r hr).trans (hx0_fr25 r hr))
          hx₁_out01 hrem₁ (hx₁_qh ▸ hx₁_I) hclosed₁
      have hA_not : A ∉ (List.range qh).map fun idx => x.mem (cfgQueueB g + idx) := by
        intro hmem; obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hmem
        simp only [List.mem_range] at hidx
        have := hI.q_nodup idx (by omega) qh (by omega) hEq
        omega
      have hpop_eq : (List.range (x₁.regs rQHead)).map (fun idx => x₁.mem (cfgQueueB g + idx)) =
          (List.range qh).map (fun idx => x.mem (cfgQueueB g + idx)) ++ [A] := by
        rw [hx₁_qh, List.range_succ, List.map_append, List.map_singleton,
          hx₁_q qh (by omega)]
        congr 1
        exact List.map_congr_left fun idx hidx => hx₁_q idx (by simp at hidx; omega)
      have hrem_rules :
          remReachRules g ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) =
          remReachRules g ((List.range (x₁.regs rQHead)).map
            fun idx => x₁.mem (cfgQueueB g + idx)) + L_A := by
        rw [hpop_eq]
        exact sum_range_filter_not_mem (g.numNT + 1) (fun B => (cfgLHSRulesList g B).length) _ A
          hA_lt hA_not
      have hrem_occ :
          remReachOcc g ((List.range qh).map fun idx => x.mem (cfgQueueB g + idx)) =
          remReachOcc g ((List.range (x₁.regs rQHead)).map
            fun idx => x₁.mem (cfgQueueB g + idx)) +
            ((cfgLHSRulesList g A).map fun rIdx =>
              (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum := by
        rw [hpop_eq]
        exact sum_range_filter_not_mem (g.numNT + 1)
          (fun B => ((cfgLHSRulesList g B).map fun rIdx =>
            (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum) _ A hA_lt hA_not
      have hlt_loop : (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; exact hlt
      have hbody : ExecWithin w reachBFSOuterBody x x₁
          (9 + 22 * L_A + 13 * ((cfgLHSRulesList g A).map fun rIdx =>
            (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length).sum) := by
        unfold reachBFSOuterBody
        have hdrop0 : (cfgLHSRulesList g A).drop 0 = cfgLHSRulesList g A := List.drop_zero
        rw [hdrop0] at hx₁_ex
        exact (h0_ex.seq hx₁_ex).mono (by omega)
      have hy_q_qh : y.mem (cfgQueueB g + qh) = A :=
        (hy_q qh (by omega)).trans (hx₁_q qh (by omega))
      have hx₁_outIff' : x₁.regs rOut = 1 ↔ x.regs rOut = 1 ∧
          ∀ rIdx ∈ cfgLHSRulesList g A, x.mem (cfgRemB g + rIdx) = 0 →
            x.mem (cfgSumB g + rIdx) = x.mem (cfgLenB g + A) := by
        rw [hx₁_outIff]
        have hx0_out : x0.regs rOut = x.regs rOut := by wram_simp [x0]
        rw [hx0_out]
        constructor
        · rintro ⟨ho, hall⟩
          refine ⟨ho, fun rIdx hrMem hrem0 => ?_⟩
          obtain ⟨j', hj', hget⟩ := List.mem_iff_getElem.mp hrMem
          have hgetD : (cfgLHSRulesList g A).getD j' 0 = rIdx := by
            rw [List.getD_eq_getElem _ _ hj']; exact hget
          have hEq := hall j' (Nat.zero_le _) hj' (hgetD.symm ▸ hrem0)
          rwa [hgetD] at hEq
        · rintro ⟨ho, hall⟩
          refine ⟨ho, fun j' _ hj' hrem0 => ?_⟩
          have hrMem : (cfgLHSRulesList g A).getD j' 0 ∈ cfgLHSRulesList g A := by
            rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
          exact hall _ hrMem hrem0
      refine ⟨y, (hbody.loop_iter hlt_loop hy_ex).mono (by rw [hrem_rules, hrem_occ]; omega),
        hy_I, hy_eq, by omega,
        fun idx hidx => (hy_q idx (by omega)).trans (hx₁_q idx (by omega)),
        fun B hB hBr => hy_mono B hB (hx₁_mono B hB hBr),
        fun idx hidx rIdx hrMem hrem0 B hB => by
          have hrIdx_lt : rIdx < (cfgValidRules g).length :=
            (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
          have hrem0' : x₁.mem (cfgRemB g + rIdx) = 0 := by
            rw [hx₁_low (cfgRemB g + rIdx) (by
              simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add, cfgSumB_eq_add]; omega)]
            exact hrem0
          exact hy_closed idx hidx rIdx hrMem hrem0' B hB,
        hy_out01,
        by
          rw [hy_outIff, hx₁_outIff']
          constructor
          · rintro ⟨⟨ho, hA_ok⟩, hrest⟩
            refine ⟨ho, fun idx hge hlt' rIdx hrMem hrem0 => ?_⟩
            rcases eq_or_ne idx qh with rfl | hne
            · rw [hy_q_qh] at hrMem ⊢
              exact hA_ok rIdx hrMem hrem0
            · have hrIdx_lt : rIdx < (cfgValidRules g).length :=
                (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
              have hC_lt : y.mem (cfgQueueB g + idx) < g.numNT + 1 :=
                hy_I.q_lt idx (hy_eq ▸ hlt')
              have hrem0' : x₁.mem (cfgRemB g + rIdx) = 0 := by
                rw [hx₁_low (cfgRemB g + rIdx)
                  (by
                    simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                      cfgSumB_eq_add]; omega)]
                exact hrem0
              have hEq := hrest idx (by omega) hlt' rIdx hrMem hrem0'
              have hlen_lt : cfgLenB g + y.mem (cfgQueueB g + idx) < cfgQueueB g :=
                Nat.add_lt_add_left hC_lt (cfgLenB g)
              rwa [hx₁_low (cfgSumB g + rIdx) (by
                simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                hx₁_low (cfgLenB g + y.mem (cfgQueueB g + idx)) hlen_lt] at hEq
          · rintro ⟨ho, hall⟩
            refine ⟨⟨ho, fun rIdx hrMem hrem0 => ?_⟩,
              fun idx hge hlt' rIdx hrMem hrem0' => ?_⟩
            · have hEq := hall qh le_rfl (by omega) rIdx (hy_q_qh.symm ▸ hrMem) hrem0
              rwa [hy_q_qh] at hEq
            · have hrIdx_lt : rIdx < (cfgValidRules g).length :=
                (mem_cfgLHSRulesList_iff g).mp hrMem |>.1
              have hC_lt : y.mem (cfgQueueB g + idx) < g.numNT + 1 :=
                hy_I.q_lt idx (hy_eq ▸ hlt')
              have hlen_lt : cfgLenB g + y.mem (cfgQueueB g + idx) < cfgQueueB g :=
                Nat.add_lt_add_left hC_lt (cfgLenB g)
              rw [hx₁_low (cfgRemB g + rIdx)
                (by
                  simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add,
                    cfgSumB_eq_add]; omega)] at hrem0'
              rw [hx₁_low (cfgSumB g + rIdx) (by
                simp only [cfgQueueB_eq_add, cfgLenB_eq_add, cfgGenB_eq_add]; omega),
                hx₁_low (cfgLenB g + y.mem (cfgQueueB g + idx)) hlen_lt]
              exact hall idx (by omega) hlt' rIdx hrMem hrem0',
        fun a ha => (hy_low a ha).trans (hx₁_low a ha)⟩
    · have hqt : x.regs rQHead = x.regs rQTail := by have := hI.qh_le_qt; omega
      have hend : ¬ (Cond.lt rQHead rQTail).Holds x := by rw [Cond.holds_lt]; omega
      exact ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hI, hqt, le_rfl,
        fun _ _ => rfl, fun _ _ h => h, hclosed, hout,
        ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩, fun _ _ => rfl⟩

end Papers.arxiv_1512_08168
