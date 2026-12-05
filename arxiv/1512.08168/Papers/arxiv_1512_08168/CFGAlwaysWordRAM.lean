module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.CFGGenBFSWordRAM

import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Exact `O(|Σ| · |g|)` Word-RAM Algorithm for CFG Always-Pangram (Theorem 7.1)

Standard-basis Word-RAM implementation and complete verification of **Theorem 7.1**
(`main.tex:482-493`): given a context-free grammar `g` in its `O(|g|)`-word CSR incidence
representation `encodeCFGWordRAM g`, `cfgAlwaysPangramProgram` decides `L(g) ⊆ P_Σ`
(`CFGAlwaysPangram`) in `O(|Σ| · |g|)` instructions under `w ≥ logWidth 6 (cfgSize g)`.

## Main definitions

* `cfgAlwaysPangramCode`, `cfgAlwaysPangramProgram`: standard-basis Word-RAM program running
  `cfgGenBFSCode true` once per terminal `σ < g.alphaSize`.

## Main results

* `cfgAlwaysPangramCode_spec`: exact `O(|Σ| · |g|)` step bound, memory/register preservation, and
  decision soundness/completeness.
* `cfgAlwaysPangram_uniformDecidableInTimeLogWord`, `cfgAlwaysPangram_uniformDecidableInO`:
  uniform `O(|Σ| · |g|)` Word-RAM certificates for **Theorem 7.1** (using shared register
  preservation lemma `wr_set_regs_lt25`).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.WordRAM CFGWRReg

/-- Outer loop of Theorem 7.1 over `rSigma = 0 .. a - 1`: checks every `g.dropTerminal σ` is
empty. -/
private def alwaysPangramLoopBody : Code .standard 37 :=
  (cfgGenBFSCode true).seq
    ((ram[ rAddr ← rGenB + rInit; rTmp1 ← *rAddr ]).seq
      ((Code.branch (.eq rTmp1 cOne) (ram[ rOut ← cZero ]) (ram[ rSigma ← rSigma ])).seq
        (ram[ rSigma ← rSigma + cOne ])))

/-- Theorem 7.1 Word-RAM code (`O(|Σ| · |g|)` instructions). -/
def cfgAlwaysPangramCode : Code .standard 37 :=
  cfgSetupCode.seq
    ((ram[ rOut ← cOne; rSigma ← cZero ]).seq
      (Code.loop (.lt rSigma rAlpha) alwaysPangramLoopBody))

/-- Flat Word-RAM program for Theorem 7.1 (`L(g) ⊆ P_Σ` in `O(|Σ| · |g|)` time). -/
def cfgAlwaysPangramProgram : Program .standard 37 :=
  cfgAlwaysPangramCode.program rOut

theorem wr_set_regs_lt25 {x : Data 37} {r s : Fin 37} {v : ℕ}
    (hr : r.val < 25) (hs : 25 ≤ s.val) :
    (x.set s v).regs r = x.regs r :=
  Data.set_regs_of_ne (show r ≠ s by intro h; subst h; omega) v

private theorem alwaysPangramLoop_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∀ (rem k ok : ℕ) (x : Data 37) (_ : k + rem = g.alphaSize),
      CFGMemLayout g x.mem → CFGSetupRegs g x →
      x.regs rSigma = k → x.regs rOut = ok →
      (ok = 0 ∨ ok = 1) →
      (ok = 1 ↔
        ∀ σ : Fin g.alphaSize, σ.val < k → (g.dropTerminal σ.val).language = ∅) →
      ∃ y, ExecWithin w (.loop (.lt rSigma rAlpha) alwaysPangramLoopBody) x y
          ((50 * cfgSize g + 8) * rem + 2) ∧
        CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
        y.regs rOut ≤ 1 ∧
        (y.regs rOut = 1 ↔ ∀ σ : Fin g.alphaSize, (g.dropTerminal σ.val).language = ∅)
  | 0, k, ok, x, hk, hL, hR, hsig, hout, hok01, hok_iff => by
    have hend : ¬ (Cond.lt rSigma rAlpha).Holds x := by rw [Cond.holds_lt, hsig, hR.rAlpha]; omega
    refine ⟨x, (ExecWithin.loop_exit hend).mono (by omega), hL, hR,
      by rw [hout]; rcases hok01 with rfl | rfl <;> omega, ?_⟩
    rw [hout, hok_iff]
    constructor
    · intro h σ; exact h σ (by omega)
    · intro h σ _; exact h σ
  | rem + 1, k, ok, x, hk, hL, hR, hsig, hout, hok01, hok_iff => by
    have hk_lt : k < g.alphaSize := by omega
    have hwb := cfgReachB_add_le_wordBound g
    obtain ⟨x1, hx1_ex, hx1_L, hx1_R, _, hx1_fr, hx1_gen, _, _, _⟩ :=
      cfgGenBFSCode_spec g true hfit x hL hR (fun _ => by omega)
    have hinit_lt : g.initial % (g.numNT + 1) < g.numNT + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hx1_out : x1.regs rOut = ok := (hx1_fr rOut (by decide)).trans hout
    have hx1_sig : x1.regs rSigma = k := (hx1_fr rSigma (by decide)).trans hsig
    let gen0 := x1.mem (cfgGenB g + g.initial % (g.numNT + 1))
    have hgen0_01 : gen0 = 0 ∨ gen0 = 1 := (hx1_gen _ hinit_lt).1
    have hgen0_iff : gen0 = 1 ↔ (g.dropTerminal k).language.Nonempty := by
      have h1 := (hx1_gen _ hinit_lt).2
      rw [hsig] at h1
      have h2 := activeGen_true_iff g ⟨k, hk_lt⟩ g.toCFG.initial
      have hinit_eq : (g.toCFG.initial : Fin (g.numNT + 1)).val = g.initial % (g.numNT + 1) := rfl
      rw [hinit_eq] at h2
      rw [h1, h2]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨w, ((g.dropTerminal k).mem_language_iff w).mpr hw⟩
      · rintro ⟨w, hw⟩; exact ⟨w, ((g.dropTerminal k).mem_language_iff w).mp hw⟩
    have hfit_g : Fits w (cfgGenB g + g.initial % (g.numNT + 1)) := hfit.of_le (by
      simp only [cfgReachB_eq_add, cfgQueueB_eq_add, cfgLenB_eq_add] at hwb; omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by
      simp only [cfgWordBound_eq_mul, cfgSize_eq_sum]; omega)
    let x2 := (x1.set rAddr (cfgGenB g + g.initial % (g.numNT + 1))).set rTmp1 gen0
    have hx2_ex : ExecWithin (B := .standard) w
        (ram[ rAddr ← rGenB + rInit; rTmp1 ← *rAddr ]) x1 x2 2 := by
      wram_exec [hx1_R.rGenB, hx1_R.rInit, hfit_g]
    let ok' := if gen0 = 1 then 0 else ok
    have hstep : ∃ x3, ExecWithin w
        ((Code.branch (.eq rTmp1 cOne) (ram[ rOut ← cZero ]) (ram[ rSigma ← rSigma ])).seq
          (ram[ rSigma ← rSigma + cOne ])) x2 x3 4 ∧
        x3.mem = x1.mem ∧ CFGSetupRegs g x3 ∧
          x3.regs rOut = ok' ∧ x3.regs rSigma = k + 1 := by
      by_cases hg1 : gen0 = 1
      · have hcond : (Cond.eq rTmp1 cOne).Holds x2 := by
          rw [Cond.holds_eq]; wram_simp [x2, hx1_R.rcOne, hg1]
        let x2a := x2.set rOut 0
        have h2a_ex : ExecWithin (B := .standard) w (ram[ rOut ← cZero ]) x2 x2a 1 := by
          wram_exec [x2, hx1_R.rcZero]
        let x3 := x2a.set rSigma (k + 1)
        have h3_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma + cOne ]) x2a x3 1 := by
          wram_exec [x2a, x2, hx1_sig, hx1_R.rcOne, hfit_k1]
        refine ⟨x3, ((h2a_ex.branch_pos hcond).seq h3_ex).mono (by omega), rfl,
          hx1_R.of_eq_lt25 (fun r hr => by
            simp (disch := decide) only [x3, x2a, x2, wr_set_regs_lt25 hr]),
          by wram_simp [x3, x2a, ok', hg1], by wram_simp [x3]⟩
      · have hcond : ¬ (Cond.eq rTmp1 cOne).Holds x2 := by
          rw [Cond.holds_eq]; wram_simp [x2, hx1_R.rcOne, hg1]
        let x2a := x2.set rSigma k
        have h2a_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma ]) x2 x2a 1 := by
          wram_exec [x2, hx1_sig]
        let x3 := x2a.set rSigma (k + 1)
        have h3_ex : ExecWithin (B := .standard) w (ram[ rSigma ← rSigma + cOne ]) x2a x3 1 := by
          wram_exec [x2a, x2, hx1_R.rcOne, hfit_k1]
        refine ⟨x3, ((h2a_ex.branch_neg hcond).seq h3_ex).mono (by omega), rfl,
          hx1_R.of_eq_lt25 (fun r hr => by
            simp (disch := decide) only [x3, x2a, x2, wr_set_regs_lt25 hr]),
          by wram_simp [x3, x2a, x2, hx1_out, ok', hg1], by wram_simp [x3]⟩
    obtain ⟨x3, hx3_ex, hx3_mem, hx3_R, hx3_out, hx3_sig⟩ := hstep
    have hok'_01 : ok' = 0 ∨ ok' = 1 := by
      dsimp only [ok']; split_ifs <;> simp [hok01]
    have hok'_iff : ok' = 1 ↔
        ∀ σ : Fin g.alphaSize, σ.val < k + 1 → (g.dropTerminal σ.val).language = ∅ := by
      dsimp only [ok']
      by_cases hg1 : gen0 = 1
      · simp only [hg1, ↓reduceIte, zero_ne_one, false_iff, not_forall]
        refine ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp (hgen0_iff.mp hg1)
      · have hEmp : (g.dropTerminal k).language = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (mt hgen0_iff.mpr hg1)
        simp only [hg1, ↓reduceIte, hok_iff]
        constructor
        · intro hall σ hσ
          rcases Nat.lt_succ_iff_lt_or_eq.mp hσ with hlt | hEq
          · exact hall σ hlt
          · rw [hEq]; exact hEmp
        · intro hall σ hσ; exact hall σ (Nat.lt_succ_of_lt hσ)
    obtain ⟨y, hy_ex, hy_L, hy_R, hy_le, hy_iff⟩ :=
      alwaysPangramLoop_spec g hfit rem (k + 1) ok' x3 (by omega)
        (hx3_mem ▸ hx1_L) hx3_R hx3_sig hx3_out hok'_01 hok'_iff
    have hlt_loop : (Cond.lt rSigma rAlpha).Holds x := by
      rw [Cond.holds_lt, hsig, hR.rAlpha]; omega
    have hbody : ExecWithin w alwaysPangramLoopBody x x3 (50 * cfgSize g + 6) := by
      unfold alwaysPangramLoopBody
      exact (hx1_ex.seq (hx2_ex.seq hx3_ex)).mono (by omega)
    exact ⟨y, (hbody.loop_iter hlt_loop hy_ex).mono (by
      have hmul : (50 * cfgSize g + 8) * (rem + 1) =
          (50 * cfgSize g + 8) * rem + (50 * cfgSize g + 8) := Nat.mul_succ _ _
      omega), hy_L, hy_R, hy_le, hy_iff⟩

/-- **Theorem 7.1 Word-RAM specification (`main.tex:482-493`)**:
`cfgAlwaysPangramCode` decides `g ∈ CFGAlwaysPangram` in at most
`65 * ((g.alphaSize + 1) * cfgSize g) - 1` instructions at every word width admitting
`cfgWordBound g`, while preserving `CFGMemLayout g` and `CFGSetupRegs g`. -/
theorem cfgAlwaysPangramCode_spec (g : CFGInstance) {w : ℕ}
    (hfit : Fits w (cfgWordBound g)) :
    ∃ y, ExecWithin w cfgAlwaysPangramCode (Data.init (encodeCFGWordRAM g)) y
        (65 * ((g.alphaSize + 1) * cfgSize g) - 1) ∧
      CFGMemLayout g y.mem ∧ CFGSetupRegs g y ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ g ∈ CFGAlwaysPangram) := by
  obtain ⟨st, hst_ex, hst_mem, hst_R⟩ := cfgSetupCode_spec g hfit
  let st1 := (st.set rOut 1).set rSigma 0
  have hst1_ex :
      ExecWithin (B := .standard) w (ram[ rOut ← cOne; rSigma ← cZero ]) st st1 2 := by
    wram_exec [hst_R.rcOne, hst_R.rcZero]
  have hst1_R : CFGSetupRegs g st1 :=
    hst_R.of_eq_lt25 fun r hr => by simp (disch := decide) only [st1, wr_set_regs_lt25 hr]
  obtain ⟨y, hy_ex, hy_L, hy_R, hy_le, hy_iff⟩ :=
    alwaysPangramLoop_spec g hfit g.alphaSize 0 1 st1 (by omega)
      (hst_mem ▸ cfgMemLayout_init g) hst1_R (by wram_simp [st1]) (by wram_simp [st1])
      (Or.inr rfl) (by simp)
  have htot : ExecWithin w cfgAlwaysPangramCode (Data.init (encodeCFGWordRAM g)) y
      (65 * ((g.alphaSize + 1) * cfgSize g) - 1) := by
    unfold cfgAlwaysPangramCode
    have hcs_pos : 1 ≤ cfgSize g := by simp only [cfgSize_eq_sum]; omega
    have hbd : 35 + (2 + ((50 * cfgSize g + 8) * g.alphaSize + 2)) ≤
        65 * ((g.alphaSize + 1) * cfgSize g) - 1 := by
      have h1 : (50 * cfgSize g + 8) * g.alphaSize ≤ 58 * (g.alphaSize * cfgSize g) := by
        have h58 : 50 * cfgSize g + 8 ≤ 58 * cfgSize g := by omega
        calc (50 * cfgSize g + 8) * g.alphaSize
            ≤ (58 * cfgSize g) * g.alphaSize := Nat.mul_le_mul_right _ h58
          _ = 58 * (g.alphaSize * cfgSize g) := by ring
      have h2 : (g.alphaSize + 1) * cfgSize g = g.alphaSize * cfgSize g + cfgSize g := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (hst_ex.seq (hst1_ex.seq hy_ex)).mono hbd
  exact ⟨y, htot, hy_L, hy_R, hy_le,
    hy_iff.trans (cfgAlwaysPangram_iff_dropTerminal_empty g).symm⟩

private theorem cfgAlwaysPangram_decidesInTime :
    cfgAlwaysPangramProgram.DecidesInTime (fun _ => encodeCFGWordRAM) CFGAlwaysPangram
      (fun g _ => 65 * ((g.alphaSize + 1) * cfgSize g))
      (fun g w => logWidth 6 (cfgSize g) ≤ w) := by
  intro g w hw _
  have hfit := fits_cfgWordBound_of_logWidth g hw
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, _, _, hy_le, hy_iff⟩ :=
    cfgAlwaysPangramCode_spec g hfit
  have hpos : 1 ≤ (g.alphaSize + 1) * cfgSize g :=
    Nat.mul_pos (Nat.succ_pos _) (by simp only [cfgSize_eq_sum]; omega)
  exact ⟨y.regs rOut, steps + 1, hexec.executes rOut, by dsimp only; omega, hy_le, hy_iff⟩

private theorem cfgAlwaysPangram_inputAdmissible :
    InputAdmissible (fun _ => encodeCFGWordRAM)
      (fun g w => logWidth 6 (cfgSize g) ≤ w) :=
  InputAdmissible.of_width (fun g => logWidth 6 (cfgSize g))
    (fun _ => le_rfl)
    (fun g => inputFits_encodeCFGWordRAM g (fits_cfgWordBound_of_logWidth g le_rfl))

/-- **Theorem 7.1 (`main.tex:482-493`)**: the always-pangram problem for context-free grammars
(`CFGAlwaysPangram`) is decidable in uniform `O(|Σ| · |g|)` time on the standard-basis Word RAM
under logarithmic word width `w ≥ logWidth 6 (cfgSize g)`. -/
theorem cfgAlwaysPangram_uniformDecidableInTimeLogWord :
    UniformDecidableInTimeLogWord .standard CFGAlwaysPangram (fun _ => encodeCFGWordRAM) cfgSize
      (fun g _ => 65 * ((g.alphaSize + 1) * cfgSize g)) :=
  ⟨6, by decide, 37, cfgAlwaysPangramProgram,
    cfgAlwaysPangram_decidesInTime, cfgAlwaysPangram_inputAdmissible⟩

/-- **Theorem 7.1 (`main.tex:482-493`, asymptotic `UniformDecidableInO` form)**:
`CFGAlwaysPangram` is uniformly decidable in `O(|Σ| · |g|)` instructions on the standard-basis
Word RAM. -/
theorem cfgAlwaysPangram_uniformDecidableInO :
    UniformDecidableInO .standard CFGAlwaysPangram (fun _ => encodeCFGWordRAM)
      (fun g => (g.alphaSize + 1) * cfgSize g) (fun n _ => n)
      (fun g w => logWidth 6 (cfgSize g) ≤ w) :=
  ⟨fun g _ => 65 * ((g.alphaSize + 1) * cfgSize g),
    ⟨37, cfgAlwaysPangramProgram, cfgAlwaysPangram_decidesInTime, cfgAlwaysPangram_inputAdmissible⟩,
    65, 0, by omega, fun _ _ _ _ => le_rfl⟩

end Papers.arxiv_1512_08168
