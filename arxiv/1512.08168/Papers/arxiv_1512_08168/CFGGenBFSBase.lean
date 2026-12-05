module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.CFGWordRAMEncoding
public import Papers.arxiv_1512_08168.AlwaysPangram
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Generating-Nonterminal Word-RAM BFS Setup & Initialization (Section 7)

Shared `O(|g|)`-instruction standard-basis Word-RAM subroutine `cfgGenBFSCode (dropTerm : Bool)`
used by both **Theorem 7.1** (`CFGAlwaysWordRAM.lean`) and **Corollary 7.2**
(`CFGPerfectWordRAM.lean`).

Given `encodeCFGWordRAM g` in memory, `cfgSetupCode` loads header parameters and CSR base addresses
into permanent registers `0..24`. Then `cfgGenBFSCode dropTerm` runs an `O(|g|)` bottom-up
generating-nonterminal BFS (optionally disabling rules containing terminal `rSigma` when
`dropTerm = true`) and computes exact generating flags `gen[A]`, active rule remaining counts
`rem[r]`, and capped bottom-up witness lengths `len[A] = min (|Σ| + 1, |w_A|)` and `ruleSum[r]`.

## Main definitions

* `CFGWRReg`: 37-register file shared across Section 7 Word-RAM programs.
* `cfgRemB`, `cfgSumB`, `cfgGenB`, `cfgLenB`, `cfgQueueB`, `cfgReachB`: scratch base addresses.
* `cfgSetupCode`, `cfgGenBFSCode`: setup and linear-time generating BFS Word-RAM code.
* `CFGSetupRegs`, `ruleActive`, `ActiveGen`, `GenBFSInv`: verification invariants.

## Main results

* `cfgSetupCode_spec`: 35-instruction setup specification.
* `cfgGenBFSCode_spec`: exact `O(|g|)` correctness, capped witness-length, and step-bound
  specification for both `dropTerm = false` and `dropTerm = true`.
* Shared register/list helpers (`wr_set_regs_lt27`, `wr_ite_true`, `wr_ite_false`,
  `wr_write_regs_eq`, `filter_mem_all_eq`, `count_take_succ`) used across Section 7 proofs.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM

/-! ### Scratch Base Addresses & 37-Register File -/

/-- Scratch array base for remaining unsatisfied RHS nonterminal counts per rule. -/
@[expose] def cfgRemB (g : CFGInstance) : ℕ := cfgWorkBase g
/-- Scratch array base for accumulated terminal-length sums per rule. -/
@[expose] def cfgSumB (g : CFGInstance) : ℕ := cfgRemB g + (cfgValidRules g).length
/-- Scratch array base for generating-nonterminal flags. -/
@[expose] def cfgGenB (g : CFGInstance) : ℕ := cfgSumB g + (cfgValidRules g).length
/-- Scratch array base for unique derived terminal lengths per nonterminal. -/
@[expose] def cfgLenB (g : CFGInstance) : ℕ := cfgGenB g + (g.numNT + 1)
/-- Scratch array base for the BFS work queue of nonterminals. -/
@[expose] def cfgQueueB (g : CFGInstance) : ℕ := cfgLenB g + (g.numNT + 1)
/-- Scratch array base for reachability flags in the forward BFS. -/
@[expose] def cfgReachB (g : CFGInstance) : ℕ := cfgQueueB g + (g.numNT + 1)

theorem cfgRemB_eq_work (g : CFGInstance) : cfgRemB g = cfgWorkBase g := rfl
theorem cfgSumB_eq_add (g : CFGInstance) : cfgSumB g = cfgRemB g + (cfgValidRules g).length := rfl
theorem cfgGenB_eq_add (g : CFGInstance) : cfgGenB g = cfgSumB g + (cfgValidRules g).length := rfl
theorem cfgLenB_eq_add (g : CFGInstance) : cfgLenB g = cfgGenB g + (g.numNT + 1) := rfl
theorem cfgQueueB_eq_add (g : CFGInstance) : cfgQueueB g = cfgLenB g + (g.numNT + 1) := rfl
theorem cfgReachB_eq_add (g : CFGInstance) : cfgReachB g = cfgQueueB g + (g.numNT + 1) := rfl

theorem cfgReachB_add_le_wordBound (g : CFGInstance) :
    cfgReachB g + (g.numNT + 1) + 4 ≤ cfgWordBound g := by
  have hlen := length_encodeCFGWordRAM_le g
  have hR := length_cfgValidRules_le g
  unfold cfgReachB cfgQueueB cfgLenB cfgGenB cfgSumB cfgRemB
  simp only [cfgWorkBase_eq_succ, cfgWordBound_eq_mul]
  simp only [cfgSize_eq_sum] at hlen ⊢
  omega

-- Register names for the 37-register Section 7 Word-RAM programs (`0..24` permanent setup,
-- `25..26` outer control, `27..36` scratch/loop indices).
namespace CFGWRReg
/-- Constant register holding `0`. -/
abbrev cZero : Fin 37 := ⟨0, by decide⟩
/-- Constant register holding `1`. -/
abbrev cOne : Fin 37 := ⟨1, by decide⟩
/-- Register holding alphabet size `|Σ|`. -/
abbrev rAlpha : Fin 37 := ⟨2, by decide⟩
/-- Register holding number of nonterminals `numNT + 1`. -/
abbrev rNumNT : Fin 37 := ⟨3, by decide⟩
/-- Register holding start nonterminal index. -/
abbrev rInit : Fin 37 := ⟨4, by decide⟩
/-- Register holding valid-rule count `R`. -/
abbrev rNumR : Fin 37 := ⟨5, by decide⟩
/-- Register holding total RHS nonterminal occurrences `sNT`. -/
abbrev rSNT : Fin 37 := ⟨6, by decide⟩
/-- Register holding total RHS terminal occurrences `sT`. -/
abbrev rST : Fin 37 := ⟨7, by decide⟩
/-- Register holding `cfgLhsB`. -/
abbrev rLhsB : Fin 37 := ⟨8, by decide⟩
/-- Register holding `cfgNtCntB`. -/
abbrev rNtCntB : Fin 37 := ⟨9, by decide⟩
/-- Register holding `cfgTermCntB`. -/
abbrev rTermCntB : Fin 37 := ⟨10, by decide⟩
/-- Register holding `cfgOccOffB`. -/
abbrev rOccOffB : Fin 37 := ⟨11, by decide⟩
/-- Register holding `cfgOccRuleB`. -/
abbrev rOccRuleB : Fin 37 := ⟨12, by decide⟩
/-- Register holding `cfgTermOffB`. -/
abbrev rTermOffB : Fin 37 := ⟨13, by decide⟩
/-- Register holding `cfgTermRuleB`. -/
abbrev rTermRuleB : Fin 37 := ⟨14, by decide⟩
/-- Register holding `cfgLhsOffB`. -/
abbrev rLhsOffB : Fin 37 := ⟨15, by decide⟩
/-- Register holding `cfgLhsRuleB`. -/
abbrev rLhsRuleB : Fin 37 := ⟨16, by decide⟩
/-- Register holding `cfgRhsOffB`. -/
abbrev rRhsOffB : Fin 37 := ⟨17, by decide⟩
/-- Register holding `cfgRhsNTB`. -/
abbrev rRhsNTB : Fin 37 := ⟨18, by decide⟩
/-- Register holding `cfgRemB`. -/
abbrev rRemB : Fin 37 := ⟨19, by decide⟩
/-- Register holding `cfgSumB`. -/
abbrev rSumB : Fin 37 := ⟨20, by decide⟩
/-- Register holding `cfgGenB`. -/
abbrev rGenB : Fin 37 := ⟨21, by decide⟩
/-- Register holding `cfgLenB`. -/
abbrev rLenB : Fin 37 := ⟨22, by decide⟩
/-- Register holding `cfgQueueB`. -/
abbrev rQueueB : Fin 37 := ⟨23, by decide⟩
/-- Register holding `cfgReachB`. -/
abbrev rReachB : Fin 37 := ⟨24, by decide⟩
/-- Output accumulator register (`0` or `1`). -/
abbrev rOut : Fin 37 := ⟨25, by decide⟩
/-- Current dropped-terminal index `σ` in the outer loop. -/
abbrev rSigma : Fin 37 := ⟨26, by decide⟩
/-- BFS queue head pointer register. -/
abbrev rQHead : Fin 37 := ⟨27, by decide⟩
/-- BFS queue tail pointer register. -/
abbrev rQTail : Fin 37 := ⟨28, by decide⟩
/-- Outer loop index register `i`. -/
abbrev rI : Fin 37 := ⟨29, by decide⟩
/-- Inner loop index register `j`. -/
abbrev rJ : Fin 37 := ⟨30, by decide⟩
/-- Inner loop end-bound register `jEnd`. -/
abbrev rJEnd : Fin 37 := ⟨31, by decide⟩
/-- Current nonterminal or rule register. -/
abbrev rCur : Fin 37 := ⟨32, by decide⟩
/-- First general scratch register. -/
abbrev rTmp1 : Fin 37 := ⟨33, by decide⟩
/-- Second general scratch register. -/
abbrev rTmp2 : Fin 37 := ⟨34, by decide⟩
/-- Memory-address calculation register. -/
abbrev rAddr : Fin 37 := ⟨35, by decide⟩
/-- Auxiliary loop end-bound register. -/
abbrev rREnd : Fin 37 := ⟨36, by decide⟩
end CFGWRReg

open CFGWRReg

/-! ### Standard-Basis Word-RAM Code for Setup & `cfgGenBFSCode` -/

private def cfgSetupHeaderCode : Code .standard 37 := ram[
  cZero ← #0; cOne ← #1;
  rAlpha ← *cOne;
  rAddr ← cOne + cOne; rNumNT ← *rAddr;
  rAddr ← rAddr + cOne; rInit ← *rAddr;
  rAddr ← rAddr + cOne; rNumR ← *rAddr;
  rAddr ← rAddr + cOne; rSNT ← *rAddr;
  rAddr ← rAddr + cOne; rST ← *rAddr ]

private def cfgSetupInputBaseCode : Code .standard 37 := ram[
  rLhsB ← rAddr + cOne;
  rNtCntB ← rLhsB + rNumR;
  rTermCntB ← rNtCntB + rNumR;
  rOccOffB ← rTermCntB + rNumR;
  rOccRuleB ← rOccOffB + rNumNT; rOccRuleB ← rOccRuleB + cOne;
  rTermOffB ← rOccRuleB + rSNT;
  rTermRuleB ← rTermOffB + rAlpha; rTermRuleB ← rTermRuleB + cOne;
  rLhsOffB ← rTermRuleB + rST;
  rLhsRuleB ← rLhsOffB + rNumNT; rLhsRuleB ← rLhsRuleB + cOne;
  rRhsOffB ← rLhsRuleB + rNumR;
  rRhsNTB ← rRhsOffB + rNumR; rRhsNTB ← rRhsNTB + cOne ]

private def cfgSetupScratchBaseCode : Code .standard 37 := ram[
  rRemB ← *cZero; rRemB ← rRemB + cOne;
  rSumB ← rRemB + rNumR;
  rGenB ← rSumB + rNumR;
  rLenB ← rGenB + rNumNT;
  rQueueB ← rLenB + rNumNT;
  rReachB ← rQueueB + rNumNT ]

/-- Load the header scalars and all input/scratch CSR base addresses into registers `0..24`. -/
def cfgSetupCode : Code .standard 37 :=
  cfgSetupHeaderCode.seq (cfgSetupInputBaseCode.seq cfgSetupScratchBaseCode)

/-- Copy `rem[i] := ntCnt[i]` and `ruleSum[i] := min(a + 1, termCnt[i])` for `i < R`. -/
def initRulesBody : Code .standard 37 :=
  (ram[ rAddr ← rNtCntB + rI; rTmp1 ← *rAddr;
        rAddr ← rRemB + rI; *rAddr ← rTmp1;
        rAddr ← rTermCntB + rI; rTmp1 ← *rAddr;
        rTmp2 ← rAlpha + cOne ]).seq
    ((Code.branch (.lt rTmp2 rTmp1) (ram[ rTmp1 ← rTmp2 ]) (ram[ rI ← rI ])).seq
      (ram[ rAddr ← rSumB + rI; *rAddr ← rTmp1; rI ← rI + cOne ]))

/-- Zero `gen[i] := 0` for `i < m`. -/
def zeroGenBody : Code .standard 37 := ram[
  rAddr ← rGenB + rI; *rAddr ← cZero; rI ← rI + cOne ]

/-- Disable every rule `r ∈ termOcc[rSigma]` by setting `rem[r] := S_nt + 1`. -/
def disableTermBody : Code .standard 37 := ram[
  rAddr ← rTermRuleB + rJ; rTmp1 ← *rAddr;
  rTmp2 ← rSNT + cOne;
  rAddr ← rRemB + rTmp1; *rAddr ← rTmp2;
  rJ ← rJ + cOne ]

/-- Seed queue with every rule `i < R` having `rem[i] == 0`. -/
def seedQueueBody : Code .standard 37 :=
  (ram[ rAddr ← rRemB + rI; rTmp1 ← *rAddr ]).seq
    ((Code.branch (.eq rTmp1 cZero)
      ((ram[ rAddr ← rLhsB + rI; rCur ← *rAddr;
             rAddr ← rGenB + rCur; rTmp2 ← *rAddr ]).seq
        (Code.branch (.eq rTmp2 cZero)
          (ram[ *rAddr ← cOne;
                rAddr ← rSumB + rI; rTmp1 ← *rAddr;
                rAddr ← rLenB + rCur; *rAddr ← rTmp1;
                rAddr ← rQueueB + rQTail; *rAddr ← rCur;
                rQTail ← rQTail + cOne ])
          (ram[ rI ← rI ])))
      (ram[ rI ← rI ])).seq
      (ram[ rI ← rI + cOne ]))

/-! ### Permanent Register Invariant & Frame Helpers -/

/-- Values held in permanent setup registers `0..24` throughout Section 7 programs. -/
structure CFGSetupRegs (g : CFGInstance) (x : Data 37) : Prop where
  rcZero : x.regs cZero = 0
  rcOne : x.regs cOne = 1
  rAlpha : x.regs rAlpha = g.alphaSize
  rNumNT : x.regs rNumNT = g.numNT + 1
  rInit : x.regs rInit = g.initial % (g.numNT + 1)
  rNumR : x.regs rNumR = (cfgValidRules g).length
  rSNT : x.regs rSNT = cfgTotalNTOcc g
  rST : x.regs rST = cfgTotalTermOcc g
  rLhsB : x.regs rLhsB = cfgLhsB g
  rNtCntB : x.regs rNtCntB = cfgNtCntB g
  rTermCntB : x.regs rTermCntB = cfgTermCntB g
  rOccOffB : x.regs rOccOffB = cfgOccOffB g
  rOccRuleB : x.regs rOccRuleB = cfgOccRuleB g
  rTermOffB : x.regs rTermOffB = cfgTermOffB g
  rTermRuleB : x.regs rTermRuleB = cfgTermRuleB g
  rLhsOffB : x.regs rLhsOffB = cfgLhsOffB g
  rLhsRuleB : x.regs rLhsRuleB = cfgLhsRuleB g
  rRhsOffB : x.regs rRhsOffB = cfgRhsOffB g
  rRhsNTB : x.regs rRhsNTB = cfgRhsNTB g
  rRemB : x.regs rRemB = cfgRemB g
  rSumB : x.regs rSumB = cfgSumB g
  rGenB : x.regs rGenB = cfgGenB g
  rLenB : x.regs rLenB = cfgLenB g
  rQueueB : x.regs rQueueB = cfgQueueB g
  rReachB : x.regs rReachB = cfgReachB g

theorem CFGSetupRegs.of_eq_lt25 {g : CFGInstance} {x y : Data 37}
    (hx : CFGSetupRegs g x) (hfr : ∀ r : Fin 37, r.val < 25 → y.regs r = x.regs r) :
    CFGSetupRegs g y :=
  { rcZero := (hfr CFGWRReg.cZero (by decide)).trans hx.rcZero
    rcOne := (hfr CFGWRReg.cOne (by decide)).trans hx.rcOne
    rAlpha := (hfr CFGWRReg.rAlpha (by decide)).trans hx.rAlpha
    rNumNT := (hfr CFGWRReg.rNumNT (by decide)).trans hx.rNumNT
    rInit := (hfr CFGWRReg.rInit (by decide)).trans hx.rInit
    rNumR := (hfr CFGWRReg.rNumR (by decide)).trans hx.rNumR
    rSNT := (hfr CFGWRReg.rSNT (by decide)).trans hx.rSNT
    rST := (hfr CFGWRReg.rST (by decide)).trans hx.rST
    rLhsB := (hfr CFGWRReg.rLhsB (by decide)).trans hx.rLhsB
    rNtCntB := (hfr CFGWRReg.rNtCntB (by decide)).trans hx.rNtCntB
    rTermCntB := (hfr CFGWRReg.rTermCntB (by decide)).trans hx.rTermCntB
    rOccOffB := (hfr CFGWRReg.rOccOffB (by decide)).trans hx.rOccOffB
    rOccRuleB := (hfr CFGWRReg.rOccRuleB (by decide)).trans hx.rOccRuleB
    rTermOffB := (hfr CFGWRReg.rTermOffB (by decide)).trans hx.rTermOffB
    rTermRuleB := (hfr CFGWRReg.rTermRuleB (by decide)).trans hx.rTermRuleB
    rLhsOffB := (hfr CFGWRReg.rLhsOffB (by decide)).trans hx.rLhsOffB
    rLhsRuleB := (hfr CFGWRReg.rLhsRuleB (by decide)).trans hx.rLhsRuleB
    rRhsOffB := (hfr CFGWRReg.rRhsOffB (by decide)).trans hx.rRhsOffB
    rRhsNTB := (hfr CFGWRReg.rRhsNTB (by decide)).trans hx.rRhsNTB
    rRemB := (hfr CFGWRReg.rRemB (by decide)).trans hx.rRemB
    rSumB := (hfr CFGWRReg.rSumB (by decide)).trans hx.rSumB
    rGenB := (hfr CFGWRReg.rGenB (by decide)).trans hx.rGenB
    rLenB := (hfr CFGWRReg.rLenB (by decide)).trans hx.rLenB
    rQueueB := (hfr CFGWRReg.rQueueB (by decide)).trans hx.rQueueB
    rReachB := (hfr CFGWRReg.rReachB (by decide)).trans hx.rReachB }

private theorem wr_set_regs_lt8 {x : Data 37} {r s : Fin 37} {v : ℕ}
    (hr : r.val < 8) (hs : 8 ≤ s.val) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne (show r ≠ s by intro h; subst h; omega) v

private theorem wr_set_regs_lt19 {x : Data 37} {r s : Fin 37} {v : ℕ}
    (hr : r.val < 19) (hs : 19 ≤ s.val) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne (show r ≠ s by intro h; subst h; omega) v

theorem wr_set_regs_lt27 {x : Data 37} {r s : Fin 37} {v : ℕ}
    (hr : r.val < 27) (hs : 27 ≤ s.val) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne (show r ≠ s by intro h; subst h; omega) v

theorem wr_ite_true {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [h, ↓reduceIte]

theorem wr_ite_false {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [h, ↓reduceIte]

theorem wr_write_regs_eq {n : ℕ} (x : Data n) (a v : ℕ) (k : Fin n) :
    (x.write a v).regs k = x.regs k := rfl

theorem wr_set_mem_eq {n : ℕ} (x : Data n) (r : Fin n) (v a : ℕ) :
    (x.set r v).mem a = x.mem a := rfl

theorem wr_write_mem_ne {n : ℕ} (x : Data n) (a v b : ℕ) (h : b ≠ a) :
    (x.write a v).mem b = x.mem b := by
  rw [Data.write_mem]; exact Function.update_of_ne h v x.mem

/-! ### Active Rules, Inductive Generating Predicate & List-Counting Lemmas -/

/-- Valid rule `rIdx` is active in pass `(dropTerm, σ)`. -/
@[expose] def ruleActive (g : CFGInstance) (dropTerm : Bool) (σ rIdx : ℕ) : Prop :=
  rIdx < (cfgValidRules g).length ∧
    (dropTerm = true → σ ∉ ruleRHSTerms ((cfgValidRules g).getD rIdx (0, [])))

/-- Nonterminal `A` is inductively generating using only active valid rules. -/
inductive ActiveGen (g : CFGInstance) (dropTerm : Bool) (σ : ℕ) : ℕ → Prop where
  | rule (rIdx : ℕ) (hact : ruleActive g dropTerm σ rIdx)
      (hrhs : ∀ B ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])),
        ActiveGen g dropTerm σ B) :
      ActiveGen g dropTerm σ ((cfgValidRules g).getD rIdx (0, [])).1

private theorem cfgDerives_append_wr {T : Type*} {G : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)}
    (h1 : G.Derives u₁ v₁) (h2 : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h1.append_right u₂).trans (h2.append_left v₁)

theorem derives_of_rule_rhs (g : CFGInstance)
    {r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))} (hr : r ∈ g.toCFG.rules)
    (len : ℕ → ℕ)
    (hlen : ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output →
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal B] (w.map .terminal) ∧
        len B.val = min (g.alphaSize + 1) w.length) :
    ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal r.input] (w.map .terminal) ∧
      min (g.alphaSize + 1) ((r.output.map fun s =>
        match s with | .terminal _ => 1 | .nonterminal B => len B.val).sum) =
      min (g.alphaSize + 1) w.length := by
  have haux : ∀ l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))),
      (∀ B, Symbol.nonterminal B ∈ l →
        ∃ w : List (Fin g.alphaSize), g.toCFG.Derives [.nonterminal B] (w.map .terminal) ∧
          len B.val = min (g.alphaSize + 1) w.length) →
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) ∧
        min (g.alphaSize + 1) ((l.map fun s =>
          match s with | .terminal _ => 1 | .nonterminal B => len B.val).sum) =
        min (g.alphaSize + 1) w.length := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl, rfl⟩
    | cons s xs ih =>
      intro hl
      obtain ⟨w₂, hw₂, hmin₂⟩ := ih fun B hB => hl B (List.mem_cons_of_mem _ hB)
      cases s with
      | terminal c =>
        refine ⟨c :: w₂,
          cfgDerives_append_wr (u₁ := [.terminal c]) Relation.ReflTransGen.refl hw₂, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
      | nonterminal B =>
        obtain ⟨w₁, hw₁, hmin₁⟩ := hl B List.mem_cons_self
        refine ⟨w₁ ++ w₂, ?_, ?_⟩
        · have hcat := cfgDerives_append_wr hw₁ hw₂
          rw [← List.map_append] at hcat
          exact hcat
        · simp only [List.map_cons, List.sum_cons, List.length_append]
          rw [hmin₁]
          omega
  obtain ⟨w, hw, hmin⟩ := haux r.output hlen
  exact ⟨w, Relation.ReflTransGen.head ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hw, hmin⟩

private theorem derives_of_rule_rhs_simple (g : CFGInstance)
    {r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))} (hr : r ∈ g.toCFG.rules)
    (hgen : ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ r.output → g.IsGenerating B) :
    g.IsGenerating r.input := by
  have haux : ∀ l : List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))),
      (∀ B, Symbol.nonterminal B ∈ l → g.IsGenerating B) →
      ∃ w : List (Fin g.alphaSize), g.toCFG.Derives l (w.map .terminal) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], Relation.ReflTransGen.refl⟩
    | cons s xs ih =>
      intro hl
      obtain ⟨w₂, hw₂⟩ := ih fun B hB => hl B (List.mem_cons_of_mem _ hB)
      cases s with
      | terminal c =>
        exact ⟨c :: w₂, cfgDerives_append_wr (u₁ := [.terminal c]) Relation.ReflTransGen.refl hw₂⟩
      | nonterminal B =>
        obtain ⟨w₁, hw₁⟩ := hl B List.mem_cons_self
        refine ⟨w₁ ++ w₂, ?_⟩
        have hcat := cfgDerives_append_wr hw₁ hw₂
        rw [← List.map_append] at hcat
        exact hcat
  obtain ⟨w, hw⟩ := haux r.output hgen
  exact ⟨w, Relation.ReflTransGen.head ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hw⟩

theorem activeGen_false_iff (g : CFGInstance) (σ : ℕ) (A : Fin (g.numNT + 1)) :
    ActiveGen g false σ A.val ↔ g.IsGenerating A := by
  constructor
  · intro h
    suffices ∀ n, ActiveGen g false σ n → ∀ hn : n < g.numNT + 1, g.IsGenerating ⟨n, hn⟩ from
      this A.val h A.isLt
    intro n hn
    induction hn with
    | rule rIdx hact _ ih =>
      intro hlt
      have hrIdx : rIdx < (cfgValidRules g).length := hact.1
      have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
      let cr := decodeValidRule g ((cfgValidRules g)[rIdx]) hrm
      have hcr_mem : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
      have hcr_in : cr.input = ⟨((cfgValidRules g).getD rIdx (0, [])).1, hlt⟩ := by
        apply Fin.ext
        dsimp only
        rw [List.getD_eq_getElem _ _ hrIdx]
        exact decodeValidRule_input g _ hrm
      have hg := derives_of_rule_rhs_simple g hcr_mem fun B hB => by
        have hB' : B.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
          rw [List.getD_eq_getElem _ _ hrIdx]
          exact (decodeValidRule_rhsNT_mem_iff g hrm B).mp hB
        exact ih B.val hB' B.isLt
      exact hcr_in ▸ hg
  · rintro ⟨w, hw⟩
    have haux : ∀ {α : List (Symbol (Fin g.alphaSize) g.toCFG.NT)} {t : List (Fin g.alphaSize)},
        g.toCFG.Derives α (t.map .terminal) →
        ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ α → ActiveGen g false σ B.val := by
      intro α t hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro B hB
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hB
        cases hc
      | head hprod _ ih =>
        obtain ⟨cr, hcr, hrw⟩ := hprod
        obtain ⟨p, q, hpq, hβ⟩ := hrw.exists_parts
        intro B hB
        let bNT : g.toCFG.NT := B
        have hB' : Symbol.nonterminal bNT ∈ p ++ [Symbol.nonterminal cr.input] ++ q := hpq ▸ hB
        simp only [List.mem_append, List.mem_singleton] at hB'
        rcases hB' with (hp | hEq) | hq
        · exact ih B (hβ ▸ List.mem_append_left _ (List.mem_append_left _ hp))
        · have hB_eq : B = cr.input := Symbol.nonterminal.inj hEq
          obtain ⟨rIdx, hIdx, hdec⟩ := exists_validRule_of_mem_toCFG g hcr
          have hlhs : ((cfgValidRules g).getD rIdx (0, [])).1 = B.val := by
            rw [List.getD_eq_getElem _ _ hIdx, hB_eq, ← hdec]
            exact (decodeValidRule_input g _ (List.getElem_mem hIdx)).symm
          rw [← hlhs]
          refine ActiveGen.rule rIdx ⟨hIdx, fun h => absurd h (by decide)⟩ fun C hC => ?_
          rw [List.getD_eq_getElem _ _ hIdx] at hC
          have hClt : C < g.numNT + 1 := cfgValidRules_rhsNT_lt g (List.getElem_mem hIdx) hC
          have hCmem : Symbol.nonterminal (⟨C, hClt⟩ : Fin (g.numNT + 1)) ∈ cr.output := by
            rw [← hdec]
            exact (decodeValidRule_rhsNT_mem_iff g (List.getElem_mem hIdx) ⟨C, hClt⟩).mpr hC
          exact ih ⟨C, hClt⟩ (hβ ▸ List.mem_append_left _ (List.mem_append_right _ hCmem))
        · exact ih B (hβ ▸ List.mem_append_right _ hq)
    exact haux hw A List.mem_cons_self

theorem activeGen_true_iff (g : CFGInstance) (σ : Fin g.alphaSize) (A : Fin (g.numNT + 1)) :
    ActiveGen g true σ.val A.val ↔ (g.dropTerminal σ.val).IsGenerating A := by
  let h := g.dropTerminal σ.val
  have hrules : ∀ cr : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1)),
      cr ∈ h.toCFG.rules ↔ cr ∈ g.toCFG.rules ∧ Symbol.terminal σ ∉ cr.output := by
    intro cr
    have h1 : cr ∈ h.toCFG.rules ↔
        (cr.input.val, cr.output.map CFGInstance.encodeSymbol) ∈ h.rules :=
      h.mem_toCFG_rules_iff (r := cr)
    have h2 : cr ∈ g.toCFG.rules ↔
        (cr.input.val, cr.output.map CFGInstance.encodeSymbol) ∈ g.rules :=
      g.mem_toCFG_rules_iff (r := cr)
    rw [h1, h2]
    simp only [h, CFGInstance.dropTerminal_rules, List.mem_filter, List.all_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_imp]
    constructor
    · rintro ⟨hr, hall⟩
      refine ⟨hr, fun hmem => ?_⟩
      have := hall (false, σ.val)
        (List.mem_map.mpr ⟨Symbol.terminal σ, hmem, CFGInstance.encodeSymbol_terminal σ⟩)
      simp at this
    · rintro ⟨hr, hnot⟩
      refine ⟨hr, fun s hs => ?_⟩
      obtain ⟨sym, hsym, rfl⟩ := List.mem_map.mp hs
      intro hf
      cases sym with
      | nonterminal _ => simp [CFGInstance.encodeSymbol_nonterminal] at hf
      | terminal t =>
        simp only [CFGInstance.encodeSymbol_terminal, beq_eq_false_iff_ne, ne_eq]
        intro ht; exact hnot ((Fin.ext ht) ▸ hsym)
  constructor
  · intro hact
    suffices ∀ n, ActiveGen g true σ.val n → ∀ hn : n < g.numNT + 1, h.IsGenerating ⟨n, hn⟩ from
      this A.val hact A.isLt
    intro n hn
    induction hn with
    | rule rIdx hact _ ih =>
      intro hlt
      have hrIdx : rIdx < (cfgValidRules g).length := hact.1
      have hrm : (cfgValidRules g)[rIdx] ∈ cfgValidRules g := List.getElem_mem hrIdx
      let cr := decodeValidRule g ((cfgValidRules g)[rIdx]) hrm
      have hcr_g : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
      have hnoσ : Symbol.terminal σ ∉ cr.output := by
        rw [decodeValidRule_rhsTerm_mem_iff g hrm σ]
        have hno := hact.2 rfl
        rw [List.getD_eq_getElem _ _ hrIdx] at hno
        exact hno
      have hcr_h : cr ∈ h.toCFG.rules := (hrules cr).mpr ⟨hcr_g, hnoσ⟩
      have hcr_in : cr.input = ⟨((cfgValidRules g).getD rIdx (0, [])).1, hlt⟩ := by
        apply Fin.ext
        dsimp only
        rw [List.getD_eq_getElem _ _ hrIdx]
        exact decodeValidRule_input g _ hrm
      have hg := derives_of_rule_rhs_simple h hcr_h fun B hB => by
        have hB' : B.val ∈ ruleRHSNTs ((cfgValidRules g).getD rIdx (0, [])) := by
          rw [List.getD_eq_getElem _ _ hrIdx]
          exact (decodeValidRule_rhsNT_mem_iff g hrm B).mp hB
        exact ih B.val hB' B.isLt
      exact hcr_in ▸ hg
  · rintro ⟨w, hw⟩
    have haux : ∀ {α : List (Symbol (Fin h.alphaSize) h.toCFG.NT)} {t : List (Fin h.alphaSize)},
        h.toCFG.Derives α (t.map .terminal) →
        ∀ B : Fin (g.numNT + 1), Symbol.nonterminal B ∈ α → ActiveGen g true σ.val B.val := by
      intro α t hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro B hB
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hB
        cases hc
      | head hprod _ ih =>
        obtain ⟨cr, hcr, hrw⟩ := hprod
        obtain ⟨p, q, hpq, hβ⟩ := hrw.exists_parts
        obtain ⟨hcr_g, hnoσ⟩ := (hrules cr).mp hcr
        intro B hB
        let bNT : h.toCFG.NT := B
        have hB' : Symbol.nonterminal bNT ∈ p ++ [Symbol.nonterminal cr.input] ++ q := hpq ▸ hB
        simp only [List.mem_append, List.mem_singleton] at hB'
        rcases hB' with (hp | hEq) | hq
        · exact ih B (hβ ▸ List.mem_append_left _ (List.mem_append_left _ hp))
        · have hB_eq : B = cr.input := Symbol.nonterminal.inj hEq
          obtain ⟨rIdx, hIdx, hdec⟩ := exists_validRule_of_mem_toCFG g hcr_g
          have hlhs : ((cfgValidRules g).getD rIdx (0, [])).1 = B.val := by
            rw [List.getD_eq_getElem _ _ hIdx, hB_eq, ← hdec]
            exact (decodeValidRule_input g _ (List.getElem_mem hIdx)).symm
          have hnoσ' : σ.val ∉ ruleRHSTerms ((cfgValidRules g).getD rIdx (0, [])) := by
            rw [List.getD_eq_getElem _ _ hIdx, ← decodeValidRule_rhsTerm_mem_iff g
              (List.getElem_mem hIdx) σ, hdec]
            exact hnoσ
          rw [← hlhs]
          refine ActiveGen.rule rIdx ⟨hIdx, fun _ => hnoσ'⟩ fun C hC => ?_
          rw [List.getD_eq_getElem _ _ hIdx] at hC
          have hClt : C < g.numNT + 1 := cfgValidRules_rhsNT_lt g (List.getElem_mem hIdx) hC
          have hCmem : Symbol.nonterminal (⟨C, hClt⟩ : Fin (g.numNT + 1)) ∈ cr.output := by
            rw [← hdec]
            exact (decodeValidRule_rhsNT_mem_iff g (List.getElem_mem hIdx) ⟨C, hClt⟩).mpr hC
          exact ih ⟨C, hClt⟩ (hβ ▸ List.mem_append_left _ (List.mem_append_right _ hCmem))
        · exact ih B (hβ ▸ List.mem_append_right _ hq)
    exact haux hw A List.mem_cons_self

theorem filter_not_mem_append_singleton_length (l popped : List ℕ) (A : ℕ)
    (hA : A ∉ popped) :
    (l.filter fun B => decide (B ∉ popped)).length =
      (l.filter fun B => decide (B ∉ popped ++ [A])).length + l.count A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.count_cons]
    by_cases hxp : x ∈ popped
    · have hne : x ≠ A := fun h => hA (h ▸ hxp)
      have h1 : decide (x ∉ popped) = false := decide_eq_false (not_not.mpr hxp)
      have h2 : decide (x ∉ popped ++ [A]) = false :=
        decide_eq_false (not_not.mpr (List.mem_append_left _ hxp))
      have h3 : (x == A) = false := beq_false_of_ne hne
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    · by_cases hxa : x = A
      · subst hxa
        have h1 : decide (x ∉ popped) = true := decide_eq_true hxp
        have h2 : decide (x ∉ popped ++ [x]) = false :=
          decide_eq_false (not_not.mpr (List.mem_append_right _ List.mem_cons_self))
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons, beq_self_eq_true]
        omega
      · have h1 : decide (x ∉ popped) = true := decide_eq_true hxp
        have h2 : decide (x ∉ popped ++ [A]) = true :=
          decide_eq_true (by simp [hxp, hxa])
        have h3 : (x == A) = false := beq_false_of_ne hxa
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_zero]
        omega

theorem filter_mem_append_singleton_sum (l popped : List ℕ) (A : ℕ)
    (hA : A ∉ popped) (f : ℕ → ℕ) :
    ((l.filter fun B => decide (B ∈ popped ++ [A])).map f).sum =
      ((l.filter fun B => decide (B ∈ popped)).map f).sum + l.count A * f A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.count_cons]
    by_cases hxp : x ∈ popped
    · have hne : x ≠ A := fun h => hA (h ▸ hxp)
      have h1 : decide (x ∈ popped) = true := decide_eq_true hxp
      have h2 : decide (x ∈ popped ++ [A]) = true := decide_eq_true (List.mem_append_left _ hxp)
      have h3 : (x == A) = false := beq_false_of_ne hne
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.add_zero]
      omega
    · by_cases hxa : x = A
      · subst hxa
        have h1 : decide (x ∈ popped) = false := decide_eq_false hxp
        have h2 : decide (x ∈ popped ++ [x]) = true :=
          decide_eq_true (List.mem_append_right _ List.mem_cons_self)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
          beq_self_eq_true]
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have h1 : decide (x ∈ popped) = false := decide_eq_false hxp
        have h2 : decide (x ∈ popped ++ [A]) = false := decide_eq_false (by simp [hxp, hxa])
        have h3 : (x == A) = false := beq_false_of_ne hxa
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih

theorem filter_not_mem_eq_zero_iff (l popped : List ℕ) :
    (l.filter fun B => decide (B ∉ popped)).length = 0 ↔ ∀ B ∈ l, B ∈ popped := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

theorem filter_mem_all_eq (l popped : List ℕ) (h : ∀ B ∈ l, B ∈ popped) :
    l.filter (fun B => decide (B ∈ popped)) = l :=
  List.filter_eq_self.mpr fun B hB => decide_eq_true (h B hB)

theorem count_take_succ {α : Type*} [BEq α] (l : List α) {j : ℕ}
    (hj : j < l.length) (x : α) :
    (l.take (j + 1)).count x = (l.take j).count x + if l[j]'hj == x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hj, List.count_append, List.count_singleton]

theorem count_take_le {α : Type*} [BEq α] (l : List α) (j : ℕ) (x : α) :
    (l.take j).count x ≤ l.count x := by
  conv_rhs => rw [← List.take_append_drop j l, List.count_append]
  exact Nat.le_add_right _ _

theorem sum_range_filter_not_mem (m : ℕ) (f : ℕ → ℕ) (popped : List ℕ) (A : ℕ)
    (hA_lt : A < m) (hA_not : A ∉ popped) :
    (((List.range m).filter fun B => decide (B ∉ popped)).map f).sum =
      (((List.range m).filter fun B => decide (B ∉ popped ++ [A])).map f).sum + f A := by
  have haux : ∀ (l : List ℕ), l.Nodup → A ∈ l →
      ((l.filter fun B => decide (B ∉ popped)).map f).sum =
        ((l.filter fun B => decide (B ∉ popped ++ [A])).map f).sum + f A := by
    intro l
    induction l with
    | nil => intro _ hmem; cases hmem
    | cons x xs ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons, List.filter_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · have hsame : xs.filter (fun B => decide (B ∉ popped)) =
            xs.filter (fun B => decide (B ∉ popped ++ [A])) :=
          List.filter_congr fun y hy => by
            have hne : y ≠ A := fun h => hnd.1 (h ▸ hy)
            simp [hne]
        have h1 : decide (A ∉ popped) = true := decide_eq_true hA_not
        have h2 : decide (A ∉ popped ++ [A]) = false :=
          decide_eq_false (not_not.mpr (List.mem_append_right _ List.mem_cons_self))
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hsame]
        omega
      · have hne : x ≠ A := fun h => hnd.1 (h ▸ hxs)
        by_cases hxp : x ∈ popped
        · have h1 : decide (x ∉ popped) = false := decide_eq_false (not_not.mpr hxp)
          have h2 : decide (x ∉ popped ++ [A]) = false :=
            decide_eq_false (not_not.mpr (List.mem_append_left _ hxp))
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 hxs
        · have h1 : decide (x ∉ popped) = true := decide_eq_true hxp
          have h2 : decide (x ∉ popped ++ [A]) = true := decide_eq_true (by simp [hxp, hne])
          simp only [h1, h2, ↓reduceIte, List.map_cons, List.sum_cons, ih hnd.2 hxs]
          omega
  exact haux (List.range m) List.nodup_range (List.mem_range.mpr hA_lt)

theorem queue_lt_of_not_mem {m qt A : ℕ} (q : ℕ → ℕ) (hqt : qt ≤ m) (hA : A < m)
    (hqlt : ∀ idx < qt, q idx < m)
    (hqnd : ∀ i < qt, ∀ j < qt, q i = q j → i = j)
    (hnot : ¬ ∃ idx < qt, q idx = A) : qt < m := by
  by_contra hge
  have hqt_eq : qt = m := by omega
  let qList := (List.range m).map q
  have hq_nd : qList.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [qList, List.getElem_map, List.getElem_range] at hij
    exact Fin.ext (hqnd i.val (by simpa [qList, hqt_eq] using i.isLt)
      j.val (by simpa [qList, hqt_eq] using j.isLt) hij)
  have hsub : qList.toFinset ⊆ (List.range m).toFinset := by
    intro v hv; simp only [qList, List.mem_toFinset, List.mem_map, List.mem_range] at hv ⊢
    obtain ⟨idx, hidx, rfl⟩ := hv; exact hqlt idx (by omega)
  have hcard : qList.toFinset.card = (List.range m).toFinset.card := by
    rw [List.toFinset_card_of_nodup hq_nd, List.toFinset_card_of_nodup List.nodup_range]
    simp [qList]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : A ∈ qList := List.mem_toFinset.mp (by rw [heq]; simp [hA])
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_map.mp hmem
  exact hnot ⟨idx, by simp at hidx; omega, hidx_eq⟩

/-! ### Setup & Initialization Loop Specifications -/

/-- Exact specification of `cfgSetupCode`: runs in 35 instructions, preserves memory, and
populates all 25 permanent registers `CFGSetupRegs g st`. -/
theorem cfgSetupCode_spec (g : CFGInstance) {w : ℕ} (hfit : Fits w (cfgWordBound g)) :
    ∃ st, ExecWithin w cfgSetupCode (Data.init (encodeCFGWordRAM g)) st 35 ∧
      st.mem = (Data.init (encodeCFGWordRAM g) : Data 37).mem ∧
      CFGSetupRegs g st := by
  have hL : CFGMemLayout g (Data.init (r := 37) (encodeCFGWordRAM g)).mem := cfgMemLayout_init g
  have hR := length_cfgValidRules_le g
  have hocc := cfgTotalOcc_le g
  have hfit_le : ∀ v ≤ cfgWordBound g, Fits w v := fun _ hv => hfit.of_le hv
  let x0 : Data 37 := Data.init (encodeCFGWordRAM g)
  have h1_ex : ∃ x1, ExecWithin w cfgSetupHeaderCode x0 x1 13 ∧ x1.mem = x0.mem ∧
      x1.regs cZero = 0 ∧ x1.regs cOne = 1 ∧ x1.regs rAlpha = g.alphaSize ∧
      x1.regs rNumNT = g.numNT + 1 ∧ x1.regs rInit = g.initial % (g.numNT + 1) ∧
      x1.regs rNumR = (cfgValidRules g).length ∧ x1.regs rSNT = cfgTotalNTOcc g ∧
      x1.regs rST = cfgTotalTermOcc g ∧ x1.regs rAddr = 6 := by
    unfold cfgSetupHeaderCode
    wram_exec [x0, Data.init_regs, hL.mem_alpha, hL.mem_numNT, hL.mem_init, hL.mem_numR,
      hL.mem_sNT, hL.mem_sT]
    · refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    all_goals exact hfit_le _ (by simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
  obtain ⟨x1, hx1_ex, hx1_mem, hx1_0, hx1_1, hx1_a, hx1_m, hx1_in, hx1_R, hx1_sNT, hx1_sT,
    hx1_ad⟩ := h1_ex
  have h2_ex : ∃ x2, ExecWithin w cfgSetupInputBaseCode x1 x2 15 ∧ x2.mem = x0.mem ∧
      (∀ r : Fin 37, r.val < 8 → x2.regs r = x1.regs r) ∧
      x2.regs rLhsB = cfgLhsB g ∧ x2.regs rNtCntB = cfgNtCntB g ∧
      x2.regs rTermCntB = cfgTermCntB g ∧ x2.regs rOccOffB = cfgOccOffB g ∧
      x2.regs rOccRuleB = cfgOccRuleB g ∧ x2.regs rTermOffB = cfgTermOffB g ∧
      x2.regs rTermRuleB = cfgTermRuleB g ∧ x2.regs rLhsOffB = cfgLhsOffB g ∧
      x2.regs rLhsRuleB = cfgLhsRuleB g ∧ x2.regs rRhsOffB = cfgRhsOffB g ∧
      x2.regs rRhsNTB = cfgRhsNTB g := by
    unfold cfgSetupInputBaseCode
    wram_exec [hx1_1, hx1_a, hx1_m, hx1_R, hx1_sNT, hx1_sT, hx1_ad]
    · refine ⟨hx1_mem, fun r hr => ?_, by wram_simp; rfl, by wram_simp; rfl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := decide) only [wr_set_regs_lt8 hr]
      all_goals
        wram_simp
        simp only [cfgTermCntB_eq_add, cfgOccOffB_eq_add, cfgOccRuleB_eq_add,
          cfgTermOffB_eq_add, cfgTermRuleB_eq_add, cfgLhsOffB_eq_add,
          cfgLhsRuleB_eq_add, cfgRhsOffB_eq_add, cfgRhsNTB_eq_add]
        omega
    all_goals exact hfit_le _ (by simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
  obtain ⟨x2, hx2_ex, hx2_mem, hx2_fr, hx2_lhs, hx2_nt, hx2_tm, hx2_oo, hx2_or, hx2_to, hx2_tr,
    hx2_lo, hx2_lr, hx2_ro, hx2_rn⟩ := h2_ex
  have hx2_0 : x2.regs cZero = 0 := (hx2_fr cZero (by decide)).trans hx1_0
  have hx2_1 : x2.regs cOne = 1 := (hx2_fr cOne (by decide)).trans hx1_1
  have hx2_m : x2.regs rNumNT = g.numNT + 1 := (hx2_fr rNumNT (by decide)).trans hx1_m
  have hx2_R : x2.regs rNumR = (cfgValidRules g).length := (hx2_fr rNumR (by decide)).trans hx1_R
  have hx2_m0 : x2.mem 0 = (encodeCFGWordRAM g).length := hx2_mem ▸ hL.mem_len
  have h3_ex : ∃ x3, ExecWithin w cfgSetupScratchBaseCode x2 x3 7 ∧ x3.mem = x0.mem ∧
      (∀ r : Fin 37, r.val < 19 → x3.regs r = x2.regs r) ∧
      x3.regs rRemB = cfgRemB g ∧ x3.regs rSumB = cfgSumB g ∧ x3.regs rGenB = cfgGenB g ∧
      x3.regs rLenB = cfgLenB g ∧ x3.regs rQueueB = cfgQueueB g ∧
      x3.regs rReachB = cfgReachB g := by
    unfold cfgSetupScratchBaseCode
    wram_exec [hx2_0, hx2_1, hx2_m, hx2_R, hx2_m0]
    · refine ⟨hx2_mem, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := decide) only [wr_set_regs_lt19 hr]
      all_goals
        wram_simp
        simp only [cfgRemB, cfgSumB, cfgGenB, cfgLenB, cfgQueueB, cfgReachB, cfgWorkBase_eq_succ]
    all_goals
      exact hfit_le _ (by
        have hlen := length_encodeCFGWordRAM_le g
        simp only [cfgWordBound_eq_mul]
        simp only [cfgSize_eq_sum] at hlen ⊢
        omega)
  obtain ⟨x3, hx3_ex, hx3_mem, hx3_fr, hx3_rem, hx3_sum, hx3_gen, hx3_len, hx3_q, hx3_rch⟩ := h3_ex
  refine ⟨x3, hx1_ex.seq (hx2_ex.seq hx3_ex), hx3_mem,
    { rcZero := (hx3_fr cZero (by decide)).trans hx2_0
      rcOne := (hx3_fr cOne (by decide)).trans hx2_1
      rAlpha := (hx3_fr rAlpha (by decide)).trans ((hx2_fr rAlpha (by decide)).trans hx1_a)
      rNumNT := (hx3_fr rNumNT (by decide)).trans hx2_m
      rInit := (hx3_fr rInit (by decide)).trans ((hx2_fr rInit (by decide)).trans hx1_in)
      rNumR := (hx3_fr rNumR (by decide)).trans hx2_R
      rSNT := (hx3_fr rSNT (by decide)).trans ((hx2_fr rSNT (by decide)).trans hx1_sNT)
      rST := (hx3_fr rST (by decide)).trans ((hx2_fr rST (by decide)).trans hx1_sT)
      rLhsB := (hx3_fr rLhsB (by decide)).trans hx2_lhs
      rNtCntB := (hx3_fr rNtCntB (by decide)).trans hx2_nt
      rTermCntB := (hx3_fr rTermCntB (by decide)).trans hx2_tm
      rOccOffB := (hx3_fr rOccOffB (by decide)).trans hx2_oo
      rOccRuleB := (hx3_fr rOccRuleB (by decide)).trans hx2_or
      rTermOffB := (hx3_fr rTermOffB (by decide)).trans hx2_to
      rTermRuleB := (hx3_fr rTermRuleB (by decide)).trans hx2_tr
      rLhsOffB := (hx3_fr rLhsOffB (by decide)).trans hx2_lo
      rLhsRuleB := (hx3_fr rLhsRuleB (by decide)).trans hx2_lr
      rRhsOffB := (hx3_fr rRhsOffB (by decide)).trans hx2_ro
      rRhsNTB := (hx3_fr rRhsNTB (by decide)).trans hx2_rn
      rRemB := hx3_rem
      rSumB := hx3_sum
      rGenB := hx3_gen
      rLenB := hx3_len
      rQueueB := hx3_q
      rReachB := hx3_rch }⟩

theorem initRulesLoop_spec (g : CFGInstance) {w : ℕ} (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem k : ℕ) (x : Data 37) (_ : k + rem = (cfgValidRules g).length),
      CFGMemLayout g x.mem → CFGSetupRegs g x → x.regs rI = k →
      (∀ i < k, x.mem (cfgRemB g + i) = (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length ∧
        x.mem (cfgSumB g + i) =
          min (g.alphaSize + 1) (ruleRHSTerms ((cfgValidRules g).getD i (0, []))).length) →
      ∃ y, ExecWithin w (.loop (.lt rI rNumR) initRulesBody) x y (15 * rem + 2) ∧
        (∀ i < (cfgValidRules g).length,
          y.mem (cfgRemB g + i) = (ruleRHSNTs ((cfgValidRules g).getD i (0, []))).length ∧
          y.mem (cfgSumB g + i) =
            min (g.alphaSize + 1) (ruleRHSTerms ((cfgValidRules g).getD i (0, []))).length) ∧
        (∀ a < cfgWorkBase g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r)
  | 0, k, x, hk, _, hR, hi, hinv => by
    have hend : ¬ (Cond.lt rI rNumR).Holds x := by rw [Cond.holds_lt, hi, hR.rNumR]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun i hi' => hinv i (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hL, hR, hi, hinv => by
    have hk_lt : k < (cfgValidRules g).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hRle := length_cfgValidRules_le g
    let ntC := (ruleRHSNTs ((cfgValidRules g).getD k (0, []))).length
    let tmC := (ruleRHSTerms ((cfgValidRules g).getD k (0, []))).length
    have hmnt : x.mem (cfgNtCntB g + k) = ntC := hL.mem_ntCnt k hk_lt
    have hmtm : x.mem (cfgTermCntB g + k) = tmC := hL.mem_termCnt k hk_lt
    have hfit_ntB : Fits w (cfgNtCntB g + k) := hfit.of_le (by
      simp only [cfgNtCntB_eq_add, cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    have hfit_rem : Fits w (cfgRemB g + k) := hfit.of_le (by
      unfold cfgReachB cfgQueueB cfgLenB cfgGenB cfgSumB at hwb; omega)
    have hfit_tmB : Fits w (cfgTermCntB g + k) := hfit.of_le (by
      simp only [cfgTermCntB_eq_add, cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    have hfit_a1 : Fits w (g.alphaSize + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    have hfit_sum : Fits w (cfgSumB g + k) := hfit.of_le (by
      unfold cfgReachB cfgQueueB cfgLenB cfgGenB at hwb; omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let x0 := ((((((x.set rAddr (cfgNtCntB g + k)).set rTmp1 ntC).set
      rAddr (cfgRemB g + k)).write (cfgRemB g + k) ntC).set
      rAddr (cfgTermCntB g + k)).set rTmp1 tmC).set rTmp2 (g.alphaSize + 1)
    have h0_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rNtCntB + rI; rTmp1 ← *rAddr;
              rAddr ← rRemB + rI; *rAddr ← rTmp1;
              rAddr ← rTermCntB + rI; rTmp1 ← *rAddr;
              rTmp2 ← rAlpha + cOne ]) x x0 7 := by
      have hmtm' :
          ((((x.set rAddr (cfgNtCntB g + k)).set rTmp1 ntC).set rAddr (cfgRemB g + k)).write
            (cfgRemB g + k) ntC).mem (cfgTermCntB g + k) = tmC := by
        rw [wr_write_mem_ne]
        · exact hmtm
        · have := length_encodeCFGWordRAM_eq g
          simp only [cfgRemB, cfgWorkBase_eq_succ, cfgTermCntB_eq_add]; omega
      wram_exec [hR.rNtCntB, hR.rRemB, hR.rTermCntB, hR.rAlpha, hR.rcOne, hi, hmnt, hmtm',
        hfit_ntB, hfit_rem, hfit_tmB, hfit_a1]
    let cap := min (g.alphaSize + 1) tmC
    have hstep : ∃ x₁, ExecWithin w initRulesBody x x₁ 13 ∧
        x₁.mem = Function.update (Function.update x.mem (cfgRemB g + k) ntC) (cfgSumB g + k) cap ∧
        x₁.regs rI = k + 1 ∧ (∀ r : Fin 37, r.val < 27 → x₁.regs r = x.regs r) := by
      unfold initRulesBody
      by_cases hlt : g.alphaSize + 1 < tmC
      · have hcond : (Cond.lt rTmp2 rTmp1).Holds x0 := by rw [Cond.holds_lt]; wram_simp [x0, hlt]
        let x1 := x0.set rTmp1 (g.alphaSize + 1)
        have h1 : ExecWithin (B := .standard) w (ram[ rTmp1 ← rTmp2 ]) x0 x1 1 := by
          wram_exec [x0]
        let x2 := ((x1.set rAddr (cfgSumB g + k)).write (cfgSumB g + k) (g.alphaSize + 1)).set
          rI (k + 1)
        have h2 : ExecWithin (B := .standard) w
            (ram[ rAddr ← rSumB + rI; *rAddr ← rTmp1; rI ← rI + cOne ]) x1 x2 3 := by
          wram_exec [x1, x0, hR.rSumB, hR.rcOne, hi, hfit_sum, hfit_k1]
        refine ⟨x2, (h0_ex.seq ((h1.branch_pos hcond).seq h2)).mono (by omega), ?_,
          by wram_simp [x2], fun r hr => by
            simp (disch := decide) only [x2, x1, x0, wr_set_regs_lt27 hr, wr_write_regs_eq]⟩
        have hcap : cap = g.alphaSize + 1 := Nat.min_eq_left (by omega)
        simp only [x2, x1, x0, Data.set_mem, Data.write_mem, hcap]
      · have hcond : ¬ (Cond.lt rTmp2 rTmp1).Holds x0 := by rw [Cond.holds_lt]; wram_simp [x0, hlt]
        let x1 := x0.set rI k
        have h1 : ExecWithin (B := .standard) w (ram[ rI ← rI ]) x0 x1 1 := by
          wram_exec [x0, hi]
        let x2 := ((x1.set rAddr (cfgSumB g + k)).write (cfgSumB g + k) tmC).set rI (k + 1)
        have h2 : ExecWithin (B := .standard) w
            (ram[ rAddr ← rSumB + rI; *rAddr ← rTmp1; rI ← rI + cOne ]) x1 x2 3 := by
          wram_exec [x1, x0, hR.rSumB, hR.rcOne, hfit_sum, hfit_k1]
        refine ⟨x2, (h0_ex.seq ((h1.branch_neg hcond).seq h2)).mono (by omega), ?_,
          by wram_simp [x2], fun r hr => by
            simp (disch := decide) only [x2, x1, x0, wr_set_regs_lt27 hr, wr_write_regs_eq]⟩
        have hcap : cap = tmC := Nat.min_eq_right (by omega)
        simp only [x2, x1, x0, Data.set_mem, Data.write_mem, hcap]
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_i, hx₁_fr⟩ := hstep
    have hlow₁ : ∀ a < cfgWorkBase g, x₁.mem a = x.mem a := fun a ha => by
      rw [hx₁_mem, Function.update_of_ne (by unfold cfgSumB cfgRemB; omega),
        Function.update_of_ne (by unfold cfgRemB; omega)]
    obtain ⟨y, hy_ex, hy_inv, hy_low, hy_fr⟩ :=
      initRulesLoop_spec g hfit rem (k + 1) x₁ (by omega)
        (hL.of_eq_below hlow₁) (hR.of_eq_lt25 fun r hr => hx₁_fr r (by omega)) hx₁_i
        (fun i hi' => by
          rw [hx₁_mem]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · rw [Function.update_of_ne (by unfold cfgSumB cfgRemB; omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by unfold cfgSumB cfgRemB; omega)]
            exact hinv i hlt
          · rw [Function.update_of_ne (by unfold cfgSumB cfgRemB; omega),
              Function.update_self, Function.update_self]
            exact ⟨rfl, rfl⟩)
    have hlt_loop : (Cond.lt rI rNumR).Holds x := by rw [Cond.holds_lt, hi, hR.rNumR]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_inv,
      fun a ha => (hy_low a ha).trans (hlow₁ a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

theorem zeroGenLoop_spec (g : CFGInstance) {w : ℕ} (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem k : ℕ) (x : Data 37) (_ : k + rem = g.numNT + 1),
      CFGSetupRegs g x → x.regs rI = k →
      (∀ i < k, x.mem (cfgGenB g + i) = 0) →
      ∃ y, ExecWithin w (.loop (.lt rI rNumNT) zeroGenBody) x y (5 * rem + 2) ∧
        (∀ i < g.numNT + 1, y.mem (cfgGenB g + i) = 0) ∧
        (∀ a, a < cfgGenB g ∨ cfgGenB g + (g.numNT + 1) ≤ a → y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r)
  | 0, k, x, hk, hR, hi, hinv => by
    have hend : ¬ (Cond.lt rI rNumNT).Holds x := by rw [Cond.holds_lt, hi, hR.rNumNT]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun i hi' => hinv i (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hR, hi, hinv => by
    have hwb := cfgReachB_add_le_wordBound g
    have hfit_g : Fits w (cfgGenB g + k) := hfit.of_le (by
      unfold cfgReachB cfgQueueB cfgLenB at hwb; omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let x₁ := ((x.set rAddr (cfgGenB g + k)).write (cfgGenB g + k) 0).set rI (k + 1)
    have hstep : ExecWithin (B := .standard) w zeroGenBody x x₁ 3 := by
      unfold zeroGenBody
      wram_exec [hR.rGenB, hR.rcZero, hR.rcOne, hi, hfit_g, hfit_k1]
    have hx₁_fr : ∀ r : Fin 37, r.val < 27 → x₁.regs r = x.regs r := fun r hr => by
      simp (disch := decide) only [x₁, wr_set_regs_lt27 hr, wr_write_regs_eq]
    obtain ⟨y, hy_ex, hy_inv, hy_out, hy_fr⟩ :=
      zeroGenLoop_spec g hfit rem (k + 1) x₁ (by omega)
        (hR.of_eq_lt25 fun r hr => hx₁_fr r (by omega)) (by wram_simp [x₁])
        (fun i hi' => by
          have hx1m : x₁.mem = Function.update x.mem (cfgGenB g + k) 0 := rfl
          rw [hx1m]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · rw [Function.update_of_ne (by omega)]; exact hinv i hlt
          · exact Function.update_self _ _ _)
    have hlt_loop : (Cond.lt rI rNumNT).Holds x := by rw [Cond.holds_lt, hi, hR.rNumNT]; omega
    refine ⟨y, (hstep.loop_iter hlt_loop hy_ex).mono (by omega), hy_inv, fun a ha => ?_,
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩
    rw [hy_out a ha]
    have hx1m : x₁.mem = Function.update x.mem (cfgGenB g + k) 0 := rfl
    rw [hx1m]
    exact Function.update_of_ne (by omega) _ _

theorem disableTermLoop_spec (g : CFGInstance) {w : ℕ} (hfit : Fits w (cfgWordBound g))
    (σ : ℕ) (hσ : σ < g.alphaSize) :
    let off := ((List.range σ).map fun t => (cfgTermOccList g t).length).sum
    let L := (cfgTermOccList g σ).length
    ∀ (rem j : ℕ) (x : Data 37) (_ : j + rem = L),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rJ = off + j → x.regs rJEnd = off + L →
      (∀ rIdx < (cfgValidRules g).length,
        x.mem (cfgRemB g + rIdx) =
          if rIdx ∈ (cfgTermOccList g σ).take j then cfgTotalNTOcc g + 1
          else (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length) →
      ∃ y, ExecWithin w (.loop (.lt rJ rJEnd) disableTermBody) x y (8 * rem + 2) ∧
        (∀ rIdx < (cfgValidRules g).length,
          y.mem (cfgRemB g + rIdx) =
            if rIdx ∈ cfgTermOccList g σ then cfgTotalNTOcc g + 1
            else (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length) ∧
        (∀ a, a < cfgRemB g ∨ cfgRemB g + (cfgValidRules g).length ≤ a → y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r) := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro j x hj _ _ hrJ hrJE hinv
    have hend : ¬ (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    refine ⟨x, ExecWithin.loop_exit hend, fun rIdx hrIdx => ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩
    have htake : (cfgTermOccList g σ).take j = cfgTermOccList g σ :=
      List.take_of_length_le (by omega)
    simpa [htake] using hinv rIdx hrIdx
  | succ rem ih =>
    intro j x hj hL hR hrJ hrJE hinv
    have hj_lt : j < (cfgTermOccList g σ).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hocc := cfgTotalOcc_le g
    let rIdx := (cfgTermOccList g σ).getD j 0
    have hrIdx_mem : rIdx ∈ cfgTermOccList g σ := by
      dsimp only [rIdx]; rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hrIdx_lt : rIdx < (cfgValidRules g).length := (mem_cfgTermOccList_iff g).mp hrIdx_mem |>.1
    have hmrule : x.mem (cfgTermRuleB g + (((List.range σ).map fun t =>
        (cfgTermOccList g t).length).sum + j)) = rIdx := by
      rw [← Nat.add_assoc]; exact hL.mem_termRule σ hσ j hj_lt
    have hoff_le : ((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j <
        cfgTotalTermOcc g := by
      have h1 : ((List.range (σ + 1)).map fun t => (cfgTermOccList g t).length).sum ≤
          cfgTotalTermOcc g := by
        rw [← sum_length_cfgTermOccList g]
        have htake : List.range (σ + 1) = (List.range g.alphaSize).take (σ + 1) := by
          apply List.ext_getElem <;> simp [Nat.min_eq_left (show σ + 1 ≤ g.alphaSize by omega)]
        conv_rhs =>
          rw [← List.take_append_drop (σ + 1) (List.range g.alphaSize), List.map_append,
            List.sum_append]
        rw [htake]; exact Nat.le_add_right _ _
      rw [List.range_succ, List.map_append, List.sum_append] at h1
      simp only [List.map_singleton, List.sum_singleton] at h1; omega
    have hfit_tr : Fits w (cfgTermRuleB g + (((List.range σ).map fun t =>
        (cfgTermOccList g t).length).sum + j)) := hfit.of_le (by
      have hlen := length_encodeCFGWordRAM_eq g
      simp only [cfgTermRuleB_eq_add]
      simp only [cfgReachB, cfgQueueB, cfgLenB, cfgGenB, cfgSumB, cfgRemB,
        cfgWorkBase_eq_succ] at hwb
      omega)
    have hfit_s1 : Fits w (cfgTotalNTOcc g + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    have hfit_rem : Fits w (cfgRemB g + rIdx) := hfit.of_le (by
      unfold cfgReachB cfgQueueB cfgLenB cfgGenB cfgSumB at hwb; omega)
    have hfit_j1 : Fits w (((List.range σ).map fun t =>
        (cfgTermOccList g t).length).sum + j + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let x₁ := (((((x.set rAddr (cfgTermRuleB g + (((List.range σ).map fun t =>
        (cfgTermOccList g t).length).sum + j))).set rTmp1 rIdx).set
        rTmp2 (cfgTotalNTOcc g + 1)).set rAddr (cfgRemB g + rIdx)).write
        (cfgRemB g + rIdx) (cfgTotalNTOcc g + 1)).set rJ
        (((List.range σ).map fun t => (cfgTermOccList g t).length).sum + j + 1)
    have hstep : ExecWithin (B := .standard) w disableTermBody x x₁ 6 := by
      unfold disableTermBody
      wram_exec [hR.rTermRuleB, hR.rSNT, hR.rcOne, hR.rRemB, hrJ, hmrule,
        hfit_tr, hfit_s1, hfit_rem, hfit_j1]
    have hx₁_fr : ∀ r : Fin 37, r.val < 27 → x₁.regs r = x.regs r := fun r hr => by
      simp (disch := decide) only [x₁, wr_set_regs_lt27 hr, wr_write_regs_eq]
    have hx₁_low : ∀ a < cfgWorkBase g, x₁.mem a = x.mem a := fun a ha => by
      have hx1m : x₁.mem = Function.update x.mem (cfgRemB g + rIdx) (cfgTotalNTOcc g + 1) := rfl
      rw [hx1m]
      exact Function.update_of_ne (by unfold cfgRemB; omega) _ _
    obtain ⟨y, hy_ex, hy_inv, hy_out, hy_fr⟩ :=
      ih (j + 1) x₁ (by omega) (hL.of_eq_below hx₁_low)
        (hR.of_eq_lt25 fun r hr => hx₁_fr r (by omega))
        (by wram_simp [x₁]; omega) (by wram_simp [x₁, hrJE])
        (fun k hk => by
          have hx1m : x₁.mem = Function.update x.mem (cfgRemB g + rIdx) (cfgTotalNTOcc g + 1) := rfl
          rw [hx1m]
          have htake : (cfgTermOccList g σ).take (j + 1) =
              (cfgTermOccList g σ).take j ++ [rIdx] := by
            rw [List.take_succ_eq_append_getElem hj_lt]
            congr 1; simp only [rIdx, List.getD_eq_getElem _ _ hj_lt]
          rw [htake]
          rcases eq_or_ne k rIdx with rfl | hne
          · rw [Function.update_self]; simp
          · rw [Function.update_of_ne (by omega), hinv k hk]
            simp [hne])
    have hlt_loop : (Cond.lt rJ rJEnd).Holds x := by rw [Cond.holds_lt, hrJ, hrJE]; omega
    refine ⟨y, (hstep.loop_iter hlt_loop hy_ex).mono (by omega), hy_inv, fun a ha => ?_,
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩
    rw [hy_out a ha]
    have hx1m : x₁.mem = Function.update x.mem (cfgRemB g + rIdx) (cfgTotalNTOcc g + 1) := rfl
    rw [hx1m]
    exact Function.update_of_ne (by omega) _ _

/-! ### Generating-BFS Invariants & Loop Specifications -/

/-- Full invariant maintained by `seedQueueLoop` (at `qh = 0`) and `genBFSOuterLoop`. -/
structure GenBFSInv (g : CFGInstance) (dropTerm : Bool) (σ : ℕ) (x : Data 37) : Prop where
  qh_le_qt : x.regs rQHead ≤ x.regs rQTail
  qt_le_m : x.regs rQTail ≤ g.numNT + 1
  q_lt : ∀ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) < g.numNT + 1
  q_nodup : ∀ i < x.regs rQTail, ∀ j < x.regs rQTail,
    x.mem (cfgQueueB g + i) = x.mem (cfgQueueB g + j) → i = j
  gen_iff : ∀ A < g.numNT + 1,
    x.mem (cfgGenB g + A) =
      if ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = A then 1 else 0
  sound_gen : ∀ A (hA : A < g.numNT + 1), x.mem (cfgGenB g + A) = 1 →
    ActiveGen g dropTerm σ A ∧ x.mem (cfgLenB g + A) ≤ g.alphaSize + 1 ∧
      (dropTerm = false → ∃ w : List (Fin g.alphaSize),
        g.toCFG.Derives [.nonterminal ⟨A, hA⟩] (w.map .terminal) ∧
          x.mem (cfgLenB g + A) = min (g.alphaSize + 1) w.length)
  rem_inactive : ∀ rIdx < (cfgValidRules g).length, ¬ ruleActive g dropTerm σ rIdx →
    x.mem (cfgRemB g + rIdx) = cfgTotalNTOcc g + 1
  rem_active : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    let popped := (List.range (x.regs rQHead)).map fun idx => x.mem (cfgQueueB g + idx)
    x.mem (cfgRemB g + rIdx) =
      ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter
        fun B => decide (B ∉ popped)).length
  sum_le : ∀ rIdx < (cfgValidRules g).length, x.mem (cfgSumB g + rIdx) ≤ g.alphaSize + 1
  sum_active : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    let popped := (List.range (x.regs rQHead)).map fun idx => x.mem (cfgQueueB g + idx)
    x.mem (cfgSumB g + rIdx) =
      min (g.alphaSize + 1)
        ((ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
          (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter
            fun B => decide (B ∈ popped)).map fun B => x.mem (cfgLenB g + B)).sum)
  ready_enqueued : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    x.mem (cfgRemB g + rIdx) = 0 →
      x.mem (cfgGenB g + ((cfgValidRules g).getD rIdx (0, [])).1) = 1

/-- Inner-loop invariant while scanning occurrences `0 .. j` of popped nonterminal `A = Q[qh]`. -/
structure GenBFSInnerInv (g : CFGInstance) (dropTerm : Bool) (σ qh A j : ℕ)
    (x : Data 37) : Prop where
  qh_lt_qt : qh + 1 ≤ x.regs rQTail
  qt_le_m : x.regs rQTail ≤ g.numNT + 1
  q_at_qh : x.mem (cfgQueueB g + qh) = A
  q_lt : ∀ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) < g.numNT + 1
  q_nodup : ∀ i < x.regs rQTail, ∀ k < x.regs rQTail,
    x.mem (cfgQueueB g + i) = x.mem (cfgQueueB g + k) → i = k
  gen_iff : ∀ B < g.numNT + 1,
    x.mem (cfgGenB g + B) =
      if ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = B then 1 else 0
  sound_gen : ∀ B (hB : B < g.numNT + 1), x.mem (cfgGenB g + B) = 1 →
    ActiveGen g dropTerm σ B ∧ x.mem (cfgLenB g + B) ≤ g.alphaSize + 1 ∧
      (dropTerm = false → ∃ w : List (Fin g.alphaSize),
        g.toCFG.Derives [.nonterminal ⟨B, hB⟩] (w.map .terminal) ∧
          x.mem (cfgLenB g + B) = min (g.alphaSize + 1) w.length)
  rem_inactive : ∀ rIdx < (cfgValidRules g).length, ¬ ruleActive g dropTerm σ rIdx →
    x.mem (cfgRemB g + rIdx) = cfgTotalNTOcc g + 1
  rem_active : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    let popped := (List.range qh).map fun idx => x.mem (cfgQueueB g + idx)
    let done := ((cfgNTOccList g A).take j).count rIdx
    x.mem (cfgRemB g + rIdx) =
      ((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter
        fun B => decide (B ∉ popped)).length - done
  sum_le : ∀ rIdx < (cfgValidRules g).length, x.mem (cfgSumB g + rIdx) ≤ g.alphaSize + 1
  sum_active : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    let popped := (List.range qh).map fun idx => x.mem (cfgQueueB g + idx)
    let done := ((cfgNTOccList g A).take j).count rIdx
    x.mem (cfgSumB g + rIdx) =
      min (g.alphaSize + 1)
        ((ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length +
          (((ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).filter
            fun B => decide (B ∈ popped)).map fun B => x.mem (cfgLenB g + B)).sum +
          done * x.mem (cfgLenB g + A))
  ready_enqueued : ∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
    x.mem (cfgRemB g + rIdx) = 0 →
      x.mem (cfgGenB g + ((cfgValidRules g).getD rIdx (0, [])).1) = 1

theorem seedQueueLoop_spec (g : CFGInstance) (dropTerm : Bool) (σ : ℕ) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem k : ℕ) (x : Data 37) (_ : k + rem = (cfgValidRules g).length),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rI = k → x.regs rQHead = 0 →
      x.regs rQTail ≤ g.numNT + 1 →
      (∀ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) < g.numNT + 1) →
      (∀ i < x.regs rQTail, ∀ j < x.regs rQTail,
        x.mem (cfgQueueB g + i) = x.mem (cfgQueueB g + j) → i = j) →
      (∀ A < g.numNT + 1, x.mem (cfgGenB g + A) =
        if ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = A then 1 else 0) →
      (∀ A (hA : A < g.numNT + 1), x.mem (cfgGenB g + A) = 1 →
        ActiveGen g dropTerm σ A ∧ x.mem (cfgLenB g + A) ≤ g.alphaSize + 1 ∧
          (dropTerm = false → ∃ w : List (Fin g.alphaSize),
            g.toCFG.Derives [.nonterminal ⟨A, hA⟩] (w.map .terminal) ∧
              x.mem (cfgLenB g + A) = min (g.alphaSize + 1) w.length)) →
      (∀ rIdx < (cfgValidRules g).length, ¬ ruleActive g dropTerm σ rIdx →
        x.mem (cfgRemB g + rIdx) = cfgTotalNTOcc g + 1) →
      (∀ rIdx < (cfgValidRules g).length, ruleActive g dropTerm σ rIdx →
        x.mem (cfgRemB g + rIdx) =
          (ruleRHSNTs ((cfgValidRules g).getD rIdx (0, []))).length) →
      (∀ rIdx < (cfgValidRules g).length,
        x.mem (cfgSumB g + rIdx) =
          min (g.alphaSize + 1) (ruleRHSTerms ((cfgValidRules g).getD rIdx (0, []))).length) →
      (∀ rIdx < k, ruleActive g dropTerm σ rIdx → x.mem (cfgRemB g + rIdx) = 0 →
        x.mem (cfgGenB g + ((cfgValidRules g).getD rIdx (0, [])).1) = 1) →
      ∃ y, ExecWithin w (.loop (.lt rI rNumR) seedQueueBody) x y (19 * rem + 2) ∧
        CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
        GenBFSInv g dropTerm σ y ∧
        (∀ a < cfgWorkBase g, y.mem a = x.mem a) ∧
        (∀ r : Fin 37, r.val < 27 → y.regs r = x.regs r)
  | 0, k, x, hk, hL, hR, hi, hqh, hqt, hqlt, hqnd, hgen, hsound, hremI, hremA, hsum, hready => by
    have hend : ¬ (Cond.lt rI rNumR).Holds x := by rw [Cond.holds_lt, hi, hR.rNumR]; omega
    refine ⟨x, ExecWithin.loop_exit hend, hL, hR,
      { qh_le_qt := by omega
        qt_le_m := hqt
        q_lt := hqlt
        q_nodup := hqnd
        gen_iff := hgen
        sound_gen := hsound
        rem_inactive := hremI
        rem_active := fun rIdx hrIdx hact => by
          simp only [hqh, List.range_zero, List.map_nil, List.not_mem_nil, not_false_eq_true,
            decide_true, List.filter_true]
          exact hremA rIdx hrIdx hact
        sum_le := fun rIdx hrIdx => by rw [hsum rIdx hrIdx]; exact Nat.min_le_left _ _
        sum_active := fun rIdx hrIdx _ => by
          simp only [hqh, List.range_zero, List.map_nil, List.not_mem_nil, decide_false,
            List.filter_false, List.map_nil, List.sum_nil, Nat.add_zero]
          exact hsum rIdx hrIdx
        ready_enqueued := fun rIdx hrIdx => hready rIdx (by omega) },
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hL, hR, hi, hqh, hqt, hqlt, hqnd, hgen, hsound, hremI, hremA, hsum,
      hready => by
    have hk_lt : k < (cfgValidRules g).length := by omega
    have hwb := cfgReachB_add_le_wordBound g
    have hRle := length_cfgValidRules_le g
    have hfit_rem : Fits w (cfgRemB g + k) := hfit.of_le (by
      unfold cfgReachB cfgQueueB cfgLenB cfgGenB cfgSumB at hwb; omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let remK := x.mem (cfgRemB g + k)
    let x0 := (x.set rAddr (cfgRemB g + k)).set rTmp1 remK
    have h0_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rRemB + rI; rTmp1 ← *rAddr ]) x x0 2 := by
      wram_exec [hR.rRemB, hi, hfit_rem]
    have hstep : ∃ x₁, ExecWithin w seedQueueBody x x₁ 17 ∧
        x₁.regs rI = k + 1 ∧ x₁.regs rQHead = 0 ∧
        (∀ r : Fin 37, r.val < 27 → x₁.regs r = x.regs r) ∧
        (∀ a < cfgGenB g, x₁.mem a = x.mem a) ∧
        (∀ A < g.numNT + 1, x.mem (cfgGenB g + A) = 1 → x₁.mem (cfgGenB g + A) = 1) ∧
        x₁.regs rQTail ≤ g.numNT + 1 ∧
        (∀ idx < x₁.regs rQTail, x₁.mem (cfgQueueB g + idx) < g.numNT + 1) ∧
        (∀ i < x₁.regs rQTail, ∀ j < x₁.regs rQTail,
          x₁.mem (cfgQueueB g + i) = x₁.mem (cfgQueueB g + j) → i = j) ∧
        (∀ A < g.numNT + 1, x₁.mem (cfgGenB g + A) =
          if ∃ idx < x₁.regs rQTail, x₁.mem (cfgQueueB g + idx) = A then 1 else 0) ∧
        (∀ A (hA : A < g.numNT + 1), x₁.mem (cfgGenB g + A) = 1 →
          ActiveGen g dropTerm σ A ∧ x₁.mem (cfgLenB g + A) ≤ g.alphaSize + 1 ∧
            (dropTerm = false → ∃ w : List (Fin g.alphaSize),
              g.toCFG.Derives [.nonterminal ⟨A, hA⟩] (w.map .terminal) ∧
                x₁.mem (cfgLenB g + A) = min (g.alphaSize + 1) w.length)) ∧
        (ruleActive g dropTerm σ k → x.mem (cfgRemB g + k) = 0 →
          x₁.mem (cfgGenB g + ((cfgValidRules g).getD k (0, [])).1) = 1) := by
      unfold seedQueueBody
      by_cases hrem0 : remK = 0
      · have hactK : ruleActive g dropTerm σ k := by
          by_contra hna; have := hremI k hk_lt hna; dsimp only [remK] at hrem0; omega
        have hrhs_nil : ruleRHSNTs ((cfgValidRules g).getD k (0, [])) = [] := by
          have := hremA k hk_lt hactK; dsimp only [remK] at hrem0
          exact List.eq_nil_of_length_eq_zero (by omega)
        let lhsK := ((cfgValidRules g).getD k (0, [])).1
        have hlhs_lt : lhsK < g.numNT + 1 := by
          dsimp only [lhsK]; rw [List.getD_eq_getElem _ _ hk_lt]
          exact cfgValidRules_lhs_lt g (List.getElem_mem hk_lt)
        have hmlhs : x.mem (cfgLhsB g + k) = lhsK := hL.mem_lhs k hk_lt
        have hfit_lhs : Fits w (cfgLhsB g + k) := hfit.of_le (by
          simp only [cfgLhsB_eq_seven, cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
        have hfit_gen : Fits w (cfgGenB g + lhsK) := hfit.of_le (by
          unfold cfgReachB cfgQueueB cfgLenB at hwb; omega)
        let genK := x.mem (cfgGenB g + lhsK)
        let x1 := (((x0.set rAddr (cfgLhsB g + k)).set rCur lhsK).set
          rAddr (cfgGenB g + lhsK)).set rTmp2 genK
        have h1_ex : ExecWithin (B := .standard) w
            (ram[ rAddr ← rLhsB + rI; rCur ← *rAddr;
                  rAddr ← rGenB + rCur; rTmp2 ← *rAddr ]) x0 x1 4 := by
          wram_exec [x0, hR.rLhsB, hR.rGenB, hi, hmlhs, hfit_lhs, hfit_gen]
        have hc0 : (Cond.eq rTmp1 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hrem0]
        by_cases hgen0 : genK = 0
        · have hnotQ : ¬ ∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = lhsK := by
            intro hex; have := hgen lhsK hlhs_lt; simp only [hex, ↓reduceIte] at this
            dsimp only [genK] at hgen0; omega
          have hqt_lt : x.regs rQTail < g.numNT + 1 :=
            queue_lt_of_not_mem (fun idx => x.mem (cfgQueueB g + idx)) hqt hlhs_lt hqlt hqnd hnotQ
          let sumK := x.mem (cfgSumB g + k)
          have hfit_sum : Fits w (cfgSumB g + k) := hfit.of_le (by
            unfold cfgReachB cfgQueueB cfgLenB cfgGenB at hwb; omega)
          have hfit_len : Fits w (cfgLenB g + lhsK) := hfit.of_le (by
            unfold cfgReachB cfgQueueB at hwb; omega)
          have hfit_q : Fits w (cfgQueueB g + x.regs rQTail) := hfit.of_le (by
            unfold cfgReachB at hwb; omega)
          have hfit_qt1 : Fits w (x.regs rQTail + 1) := hfit.of_le (by
            simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
          have hmsum : ((x1.write (cfgGenB g + lhsK) 1).mem (cfgSumB g + k)) = sumK := by
            rw [wr_write_mem_ne _ _ _ _ (by unfold cfgGenB cfgSumB; omega)]; rfl
          let x2 := (((((((x1.write (cfgGenB g + lhsK) 1).set rAddr (cfgSumB g + k)).set
            rTmp1 sumK).set rAddr (cfgLenB g + lhsK)).write (cfgLenB g + lhsK) sumK).set
            rAddr (cfgQueueB g + x.regs rQTail)).write (cfgQueueB g + x.regs rQTail) lhsK).set
            rQTail (x.regs rQTail + 1)
          have h2_ex : ExecWithin (B := .standard) w
              (ram[ *rAddr ← cOne;
                    rAddr ← rSumB + rI; rTmp1 ← *rAddr;
                    rAddr ← rLenB + rCur; *rAddr ← rTmp1;
                    rAddr ← rQueueB + rQTail; *rAddr ← rCur;
                    rQTail ← rQTail + cOne ]) x1 x2 8 := by
            wram_exec [x1, x0, hR.rcOne, hR.rSumB, hR.rLenB, hR.rQueueB, hi, hmsum,
              hfit_sum, hfit_len, hfit_q, hfit_qt1]
          let x3 := x2.set rI (k + 1)
          have h3_ex : ExecWithin (B := .standard) w (ram[ rI ← rI + cOne ]) x2 x3 1 := by
            wram_exec [x2, x1, x0, hi, hR.rcOne, hfit_k1]
          have hc1 : (Cond.eq rTmp2 cZero).Holds x1 := by
            rw [Cond.holds_eq]; wram_simp [x1, x0, hR.rcZero, hgen0]
          have hx3_mem : x3.mem =
              Function.update (Function.update (Function.update x.mem (cfgGenB g + lhsK) 1)
                (cfgLenB g + lhsK) sumK) (cfgQueueB g + x.regs rQTail) lhsK := rfl
          have hqt3 : x3.regs rQTail = x.regs rQTail + 1 := by wram_simp [x3, x2]
          refine ⟨x3, (h0_ex.seq (((h1_ex.seq (h2_ex.branch_pos hc1)).branch_pos hc0).seq
            h3_ex)).mono (by omega), by wram_simp [x3], by wram_simp [x3, x2, x1, x0, hqh],
            fun r hr => by
              simp (disch := decide) only [x3, x2, x1, x0, wr_set_regs_lt27 hr, wr_write_regs_eq],
            fun a ha => by
              rw [hx3_mem,
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgLenB; omega),
                Function.update_of_ne (by omega)],
            fun A hA hAg => by
              rw [hx3_mem,
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgLenB; omega)]
              rcases eq_or_ne A lhsK with rfl | hne
              · exact Function.update_self _ _ _
              · rw [Function.update_of_ne (by omega)]; exact hAg,
            by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            rw [hqt3] at hidx; rw [hx3_mem]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega)]
              exact hqlt idx hlt
            · rw [Function.update_self]; exact hlhs_lt
          · intro i hi' j hj' hij
            rw [hqt3] at hi' hj'; rw [hx3_mem] at hij
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hli | rfl <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlj | rfl
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega)] at hij
              exact hqnd i hli j hlj hij
            · exfalso
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_self] at hij
              exact hnotQ ⟨i, hli, hij⟩
            · exfalso
              rw [Function.update_self, Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega)] at hij
              exact hnotQ ⟨j, hlj, hij.symm⟩
            · rfl
          · intro A hA
            rw [hx3_mem, hqt3]
            have hq_at : ∀ idx < x.regs rQTail + 1,
                x3.mem (cfgQueueB g + idx) =
                  if idx = x.regs rQTail then lhsK else x.mem (cfgQueueB g + idx) := by
              intro idx hidx; rw [hx3_mem]
              rcases eq_or_ne idx (x.regs rQTail) with rfl | hne
              · simp
              · rw [wr_ite_false hne, Function.update_of_ne (by omega),
                  Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                  Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega)]
            rcases eq_or_ne A lhsK with rfl | hne
            · rw [Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgLenB; omega), Function.update_self]
              have hex : ∃ idx < x.regs rQTail + 1, x3.mem (cfgQueueB g + idx) = lhsK :=
                ⟨x.regs rQTail, by omega, by rw [hq_at _ (by omega)]; simp⟩
              rw [hx3_mem] at hex; rw [wr_ite_true hex]
            · rw [Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgLenB; omega),
                Function.update_of_ne (by omega), hgen A hA]
              have hiff : (∃ idx < x.regs rQTail, x.mem (cfgQueueB g + idx) = A) ↔
                  (∃ idx < x.regs rQTail + 1, x3.mem (cfgQueueB g + idx) = A) := by
                constructor
                · rintro ⟨idx, hidx, hEq⟩
                  refine ⟨idx, by omega, ?_⟩
                  rw [hq_at idx (by omega), wr_ite_false (by omega)]; exact hEq
                · rintro ⟨idx, hidx, hEq⟩
                  rw [hq_at idx hidx] at hEq
                  by_cases he : idx = x.regs rQTail
                  · rw [wr_ite_true he] at hEq; exact absurd hEq.symm hne
                  · rw [wr_ite_false he] at hEq; exact ⟨idx, by omega, hEq⟩
              rw [hx3_mem] at hiff; simp [hiff]
          · intro A hA hAg
            rw [hx3_mem] at hAg ⊢
            rcases eq_or_ne A lhsK with rfl | hne
            · rw [Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega), Function.update_self]
              refine ⟨ActiveGen.rule k hactK (fun B hB => by rw [hrhs_nil] at hB; cases hB),
                by rw [show sumK = _ from hsum k hk_lt]; exact Nat.min_le_left _ _, fun _ => ?_⟩
              have hrm : (cfgValidRules g)[k] ∈ cfgValidRules g := List.getElem_mem hk_lt
              let cr := decodeValidRule g ((cfgValidRules g)[k]) hrm
              have hcr_mem : cr ∈ g.toCFG.rules := decodeValidRule_mem_toCFG g _ hrm
              have hcr_in : cr.input = ⟨lhsK, hA⟩ := by
                apply Fin.ext
                dsimp only [lhsK]
                rw [List.getD_eq_getElem _ _ hk_lt]
                exact decodeValidRule_input g _ hrm
              obtain ⟨wA, hwA, hminA⟩ := derives_of_rule_rhs g hcr_mem (fun _ => 0) fun B hB => by
                have := (decodeValidRule_rhsNT_mem_iff g hrm B).mp hB
                rw [← List.getD_eq_getElem _ _ hk_lt, hrhs_nil] at this
                cases this
              refine ⟨wA, hcr_in ▸ hwA, ?_⟩
              rw [show sumK = _ from hsum k hk_lt, ← hminA]
              congr 1
              have hsum0 := decodeValidRule_sum_len g hrm (fun _ => 0)
              have hsum1 : (ruleRHSTerms (cfgValidRules g)[k]).length +
                  ((ruleRHSNTs (cfgValidRules g)[k]).map fun _ => 0).sum =
                  (ruleRHSTerms ((cfgValidRules g).getD k (0, []))).length := by
                rw [← List.getD_eq_getElem _ _ hk_lt, hrhs_nil]; simp
              exact (hsum0.trans hsum1).symm
            · rw [Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by unfold cfgLenB; omega),
                Function.update_of_ne (by omega)] at hAg
              rw [Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by unfold cfgLenB; omega)]
              exact hsound A hA hAg
          · intro _ _
            rw [hx3_mem, Function.update_of_ne (by unfold cfgQueueB cfgLenB; omega),
              Function.update_of_ne (by unfold cfgLenB; omega), Function.update_self]
        · have hc1 : ¬ (Cond.eq rTmp2 cZero).Holds x1 := by
            rw [Cond.holds_eq]; wram_simp [x1, x0, hR.rcZero, hgen0]
          let x2 := x1.set rI k
          have h2_ex : ExecWithin (B := .standard) w (ram[ rI ← rI ]) x1 x2 1 := by
            wram_exec [x1, x0, hi]
          let x3 := x2.set rI (k + 1)
          have h3_ex : ExecWithin (B := .standard) w (ram[ rI ← rI + cOne ]) x2 x3 1 := by
            wram_exec [x2, x1, x0, hR.rcOne, hfit_k1]
          have hgen1 : x.mem (cfgGenB g + lhsK) = 1 := by
            have := hgen lhsK hlhs_lt
            split_ifs at this
            · exact this
            · exact absurd this hgen0
          refine ⟨x3, (h0_ex.seq (((h1_ex.seq (h2_ex.branch_neg hc1)).branch_pos hc0).seq
            h3_ex)).mono (by omega), by wram_simp [x3], by wram_simp [x3, x2, x1, x0, hqh],
            fun r hr => by simp (disch := decide) only [x3, x2, x1, x0, wr_set_regs_lt27 hr],
            fun _ _ => rfl, fun _ _ h => h, by wram_simp [x3, x2, x1, x0, hqt],
            by wram_simp [x3, x2, x1, x0]; exact hqlt,
            by wram_simp [x3, x2, x1, x0]; exact hqnd,
            by wram_simp [x3, x2, x1, x0]; exact hgen,
            hsound, fun _ _ => hgen1⟩
      · have hc0 : ¬ (Cond.eq rTmp1 cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hR.rcZero, hrem0]
        let x1 := x0.set rI k
        have h1_ex : ExecWithin (B := .standard) w (ram[ rI ← rI ]) x0 x1 1 := by
          wram_exec [x0, hi]
        let x2 := x1.set rI (k + 1)
        have h2_ex : ExecWithin (B := .standard) w (ram[ rI ← rI + cOne ]) x1 x2 1 := by
          wram_exec [x1, x0, hR.rcOne, hfit_k1]
        refine ⟨x2, (h0_ex.seq ((h1_ex.branch_neg hc0).seq h2_ex)).mono (by omega),
          by wram_simp [x2], by wram_simp [x2, x1, x0, hqh],
          fun r hr => by simp (disch := decide) only [x2, x1, x0, wr_set_regs_lt27 hr],
          fun _ _ => rfl, fun _ _ h => h, by wram_simp [x2, x1, x0, hqt],
          by wram_simp [x2, x1, x0]; exact hqlt,
          by wram_simp [x2, x1, x0]; exact hqnd,
          by wram_simp [x2, x1, x0]; exact hgen,
          hsound, fun _ h => absurd h hrem0⟩
    obtain ⟨x₁, hx₁_ex, hx₁_i, hx₁_qh, hx₁_fr, hx₁_lowG, hx₁_gmono, hx₁_qt, hx₁_qlt, hx₁_qnd,
      hx₁_gen, hx₁_sound, hx₁_readyK⟩ := hstep
    have hlow₁ : ∀ a < cfgWorkBase g, x₁.mem a = x.mem a := fun a ha =>
      hx₁_lowG a (by unfold cfgGenB cfgSumB cfgRemB; omega)
    obtain ⟨y, hy_ex, hy_L, hy_R, hy_inv, hy_low, hy_fr⟩ :=
      seedQueueLoop_spec g dropTerm σ hfit rem (k + 1) x₁ (by omega)
        (hL.of_eq_below hlow₁) (hR.of_eq_lt25 fun r hr => hx₁_fr r (by omega))
        hx₁_i hx₁_qh hx₁_qt hx₁_qlt hx₁_qnd hx₁_gen hx₁_sound
        (fun rIdx hrIdx hna => (hx₁_lowG _ (by unfold cfgGenB cfgSumB cfgRemB; omega)).trans
          (hremI rIdx hrIdx hna))
        (fun rIdx hrIdx ha => (hx₁_lowG _ (by unfold cfgGenB cfgSumB cfgRemB; omega)).trans
          (hremA rIdx hrIdx ha))
        (fun rIdx hrIdx =>
          (hx₁_lowG _ (by unfold cfgGenB cfgSumB cfgRemB; omega)).trans (hsum rIdx hrIdx))
        (fun rIdx hrIdx ha h0 => by
          have h0' : x.mem (cfgRemB g + rIdx) = 0 := by
            rwa [hx₁_lowG _ (by unfold cfgGenB cfgSumB cfgRemB; omega)] at h0
          rcases Nat.lt_succ_iff_lt_or_eq.mp hrIdx with hlt | rfl
          · have hlhs_lt : ((cfgValidRules g).getD rIdx (0, [])).1 < g.numNT + 1 := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              exact cfgValidRules_lhs_lt g (List.getElem_mem (by omega))
            exact hx₁_gmono _ hlhs_lt (hready rIdx hlt ha h0')
          · exact hx₁_readyK ha h0')
    have hlt_loop : (Cond.lt rI rNumR).Holds x := by rw [Cond.holds_lt, hi, hR.rNumR]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_L, hy_R, hy_inv,
      fun a ha => (hy_low a ha).trans (hlow₁ a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

end Papers.arxiv_1512_08168
