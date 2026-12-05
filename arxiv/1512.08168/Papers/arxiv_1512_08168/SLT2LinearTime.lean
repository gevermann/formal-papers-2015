module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.SLT2Graph
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.WordRAM.Time

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Turing
import Mathlib.Data.List.GetD

/-!
# Linear-Time Verification for `2-SLT` Pangram Problem (Theorem 5.2)

Correctness and `O(|Σ| + |S| + |I| + |E|)` Word-RAM runtime verification of `slt2PangramCode`
(`slt2Pangram_uniformLinearTime`) and Turing-machine corollary `slt2Pangram_mem_P`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.DFS.Reg Cslib.WordRAM Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Correctness & Linear-Time Verification of `slt2PangramCode` -/

/-! Loop verification helpers for `slt2PostSCCCode`. -/

private theorem maxCompLoop_spec {N w : ℕ} (C : ℕ) (hfit : Fits w (C + N + 1)) (f : ℕ → ℕ) :
    ∀ (rem k acc : ℕ) (x : Data 28) (_ : k + rem = N),
      (∀ i < N, x.mem (C + i) = f i) →
      (∀ i < k, f i ≤ acc) →
      (acc = 0 ∨ ∃ i < k, f i = acc) →
      x.regs cOne = 1 → x.regs nVerts = N → x.regs compB = C →
      x.regs iReg = k → x.regs finCnt = acc →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) maxCompBody) x y (8 * rem + 2) ∧
        y.mem = x.mem ∧
        (∀ i < N, f i ≤ y.regs finCnt) ∧
        (y.regs finCnt = 0 ∨ ∃ i < N, f i = y.regs finCnt) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, acc, x, hk, _, hle, heq, _, hN, _, hi, hacc => by
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, rfl, fun i hi' => hacc ▸ hle i (by omega),
      by rcases heq with h0 | ⟨i, hi', hfi⟩
         · left; exact hacc.trans h0
         · right; exact ⟨i, by omega, hfi.trans hacc.symm⟩,
      fun _ _ => rfl⟩
  | rem + 1, k, acc, x, hk, hmem, hle, heq, hc1, hN, hC, hi, hacc => by
    have hmk : x.mem (C + k) = f k := hmem k (by omega)
    let acc' := if acc < f k then f k else acc
    have hstep : ∃ x₁, ExecWithin w maxCompBody x x₁ 6 ∧
        x₁.mem = x.mem ∧ x₁.regs iReg = k + 1 ∧ x₁.regs finCnt = acc' ∧
        (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      by_cases hlt : acc < f k
      · have hfit_a : Fits w (C + k) := hfit.of_le (by omega)
        have hfit_k : Fits w (k + 1) := hfit.of_le (by omega)
        let x0 := (x.set addr (C + k)).set uReg (f k)
        have h0 : ExecWithin (B := .standard) w
            (ram[ addr ← compB + iReg; uReg ← *addr ]) x x0 2 := by
          wram_exec [hC, hi, hmk, hfit_a]
        have hcond : (Cond.lt finCnt uReg).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0, hacc, hlt]
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.lt finCnt uReg) (ram[ finCnt ← uReg ]) (ram[ iReg ← iReg ]))
            x0 (x0.set finCnt (f k)) 2 :=
          (by wram_exec [x0] :
            ExecWithin w (ram[ finCnt ← uReg ]) x0 (x0.set finCnt (f k)) 1).branch_pos hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set finCnt (f k)) ((x0.set finCnt (f k)).set iReg (k + 1)) 1 := by
          wram_exec [x0, hi, hc1, hfit_k]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp [x0],
          by wram_simp [x0, acc', hlt], fun r hr => by wram_simp [x0]⟩
      · have hfit_a : Fits w (C + k) := hfit.of_le (by omega)
        have hfit_k : Fits w (k + 1) := hfit.of_le (by omega)
        let x0 := (x.set addr (C + k)).set uReg (f k)
        have h0 : ExecWithin (B := .standard) w
            (ram[ addr ← compB + iReg; uReg ← *addr ]) x x0 2 := by
          wram_exec [hC, hi, hmk, hfit_a]
        have hcond : ¬ (Cond.lt finCnt uReg).Holds x0 := by
          rw [Cond.holds_lt]; wram_simp [x0, hacc, hlt]
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.lt finCnt uReg) (ram[ finCnt ← uReg ]) (ram[ iReg ← iReg ]))
            x0 (x0.set iReg k) 3 :=
          (by wram_exec [x0, hi] :
            ExecWithin w (ram[ iReg ← iReg ]) x0 (x0.set iReg k) 1).branch_neg hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set iReg k) ((x0.set iReg k).set iReg (k + 1)) 1 := by
          wram_exec [x0, hc1, hfit_k]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp [x0],
          by wram_simp [x0, hacc, acc', hlt], fun r hr => by wram_simp [x0]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_i, hx₁_acc, hx₁_fr⟩ := hstep
    obtain ⟨y, hy_ex, hy_mem, hy_le, hy_eq, hy_fr⟩ :=
      maxCompLoop_spec C hfit f rem (k + 1) acc' x₁ (by omega)
        (fun i hi' => hx₁_mem ▸ hmem i hi')
        (fun i hi' => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
          · dsimp only [acc']; split_ifs <;> have := hle i hlt <;> omega
          · dsimp only [acc']; split_ifs <;> omega)
        (by
          by_cases hlt : acc < f k
          · right; exact ⟨k, Nat.lt_succ_self k, by simp [acc', hlt]⟩
          · rcases heq with h0 | ⟨i, hi', hfi⟩
            · left; dsimp only [acc']; rw [ite_eq_right_iff.mpr fun h => absurd h hlt]; exact h0
            · right; exact ⟨i, Nat.lt_succ_of_lt hi', by simp [acc', hlt, hfi]⟩)
        (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hN]) (by wram_simp [hx₁_fr, hC])
        hx₁_i hx₁_acc
    have hlt_loop : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_mem.trans hx₁_mem, hy_le, hy_eq,
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

private theorem scanFlagLoop_spec {L N w : ℕ} (P C : ℕ) (lenR targetR flagR : Fin 28)
    (hlenR : lenR.val < 18) (htgt_ne_i : targetR ≠ iReg) (htgt_ne_addr : targetR ≠ addr)
    (htgt_ne_u : targetR ≠ uReg) (htgt_ne_v : targetR ≠ vReg) (htgt_ne_flag : targetR ≠ flagR)
    (hflag_ge : 18 ≤ flagR.val) (hflag_ne_i : flagR ≠ iReg) (hflag_ne_p : flagR ≠ pReg)
    (hflag_ne_addr : flagR ≠ addr) (hflag_ne_u : flagR ≠ uReg) (hflag_ne_v : flagR ≠ vReg)
    (hfit : Fits w (max (P + L + 1) (C + N + 1))) (arr comp : ℕ → ℕ)
    (harr_lt : ∀ i < L, arr i < N) (target : ℕ) :
    let body : Code .standard 28 :=
      (ram[ addr ← pReg + iReg; uReg ← *addr; addr ← compB + uReg; vReg ← *addr ]).seq
        ((Code.branch (.eq vReg targetR) (ram[ flagR ← cOne ]) (ram[ iReg ← iReg ])).seq
          (ram[ iReg ← iReg + cOne ]))
    ∀ (rem k fl : ℕ) (x : Data 28) (_ : k + rem = L),
      (∀ i < L, x.mem (P + i) = arr i) →
      (∀ u < N, x.mem (C + u) = comp u) →
      (fl = 0 ∨ fl = 1) →
      (fl = 1 ↔ ∃ i < k, comp (arr i) = target) →
      x.regs cOne = 1 → x.regs lenR = L → x.regs compB = C → x.regs pReg = P →
      x.regs targetR = target → x.regs iReg = k → x.regs flagR = fl →
      ∃ y, ExecWithin w (.loop (.lt iReg lenR) body) x y (10 * rem + 2) ∧
        y.mem = x.mem ∧
        (y.regs flagR = 0 ∨ y.regs flagR = 1) ∧
        (y.regs flagR = 1 ↔ ∃ i < L, comp (arr i) = target) ∧
        (∀ r : Fin 28, r ≠ addr → r ≠ uReg → r ≠ vReg → r ≠ flagR → r ≠ iReg →
          y.regs r = x.regs r) := by
  intro body rem
  induction rem with
  | zero =>
    intro k fl x hk _ _ hfl01 hfl_iff _ hL _ hP htgt hi hfl
    have hend : ¬ (Cond.lt iReg lenR).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, rfl, hfl ▸ hfl01,
      by rw [hfl, hfl_iff]; simp [show k = L by omega], fun _ _ _ _ _ _ => rfl⟩
  | succ rem ih =>
    intro k fl x hk harr hcomp hfl01 hfl_iff hc1 hL hC hP htgt hi hfl
    have hmk : x.mem (P + k) = arr k := harr k (by omega)
    have hmc : x.mem (C + arr k) = comp (arr k) := hcomp (arr k) (harr_lt k (by omega))
    let fl' := if comp (arr k) = target then 1 else fl
    have hfit_pk : Fits w (P + k) := hfit.of_le (le_trans (by omega) (le_max_left _ _))
    have hfit_cu : Fits w (C + arr k) :=
      hfit.of_le (le_trans (by have := harr_lt k (by omega); omega) (le_max_right _ _))
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (le_trans (by omega) (le_max_left _ _))
    let x0 := (((x.set addr (P + k)).set uReg (arr k)).set addr (C + arr k)).set vReg (comp (arr k))
    have h0 : ExecWithin (B := .standard) w
        (ram[ addr ← pReg + iReg; uReg ← *addr; addr ← compB + uReg; vReg ← *addr ]) x x0 4 := by
      wram_exec [hP, hi, hC, hmk, hmc, hfit_pk, hfit_cu]
    have hx0_tgt : x0.regs targetR = target := by
      simp [x0, Data.set_regs_of_ne htgt_ne_v, Data.set_regs_of_ne htgt_ne_addr,
        Data.set_regs_of_ne htgt_ne_u, htgt]
    have hx0_v : x0.regs vReg = comp (arr k) := by wram_simp [x0]
    have hx0_i : x0.regs iReg = k := by wram_simp [x0, hi]
    have hx0_c1 : x0.regs cOne = 1 := by wram_simp [x0, hc1]
    have hx0_fl : x0.regs flagR = fl := by
      simp [x0, Data.set_regs_of_ne hflag_ne_v, Data.set_regs_of_ne hflag_ne_addr,
        Data.set_regs_of_ne hflag_ne_u, hfl]
    have hstep : ∃ x₁, ExecWithin w body x x₁ 8 ∧
        x₁.mem = x.mem ∧ x₁.regs iReg = k + 1 ∧ x₁.regs flagR = fl' ∧
        (∀ r : Fin 28, r ≠ addr → r ≠ uReg → r ≠ vReg → r ≠ flagR → r ≠ iReg →
          x₁.regs r = x.regs r) := by
      by_cases heq : comp (arr k) = target
      · have hcond : (Cond.eq vReg targetR).Holds x0 := by rw [Cond.holds_eq, hx0_v, hx0_tgt, heq]
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.eq vReg targetR) (ram[ flagR ← cOne ]) (ram[ iReg ← iReg ]))
            x0 (x0.set flagR 1) 2 :=
          (by wram_exec [hx0_c1] :
            ExecWithin w (ram[ flagR ← cOne ]) x0 (x0.set flagR 1) 1).branch_pos hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set flagR 1) ((x0.set flagR 1).set iReg (k + 1)) 1 := by
          have hi' : (x0.set flagR 1).regs iReg = k := by
            rw [Data.set_regs_of_ne hflag_ne_i.symm]; exact hx0_i
          have hc1' : (x0.set flagR 1).regs cOne = 1 := by
            rw [Data.set_regs_of_ne (by intro h; subst h; exact absurd hflag_ge (by decide))]
            exact hx0_c1
          generalize x0.set flagR 1 = x0' at hi' hc1' ⊢
          wram_exec [hi', hc1', hfit_k1]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp,
          by simp [fl', heq, Data.set_regs_of_ne hflag_ne_i],
          fun r h1 h2 h3 h4 h5 => by
            simp [x0, Data.set_regs_of_ne h5, Data.set_regs_of_ne h4, Data.set_regs_of_ne h3,
              Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]⟩
      · have hcond : ¬ (Cond.eq vReg targetR).Holds x0 := by
          rw [Cond.holds_eq, hx0_v, hx0_tgt]; exact heq
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.eq vReg targetR) (ram[ flagR ← cOne ]) (ram[ iReg ← iReg ]))
            x0 (x0.set iReg k) 3 :=
          (by wram_exec [hx0_i] :
            ExecWithin w (ram[ iReg ← iReg ]) x0 (x0.set iReg k) 1).branch_neg hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set iReg k) ((x0.set iReg k).set iReg (k + 1)) 1 := by
          wram_exec [hx0_c1, hfit_k1]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp,
          by simp [fl', heq, Data.set_regs_of_ne hflag_ne_i, hx0_fl],
          fun r h1 h2 h3 _ h5 => by
            simp [x0, Data.set_regs_of_ne h5, Data.set_regs_of_ne h3, Data.set_regs_of_ne h1,
              Data.set_regs_of_ne h2]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_i, hx₁_fl, hx₁_fr⟩ := hstep
    have hlen_ne_fl : lenR ≠ flagR := by intro h; subst h; omega
    obtain ⟨y, hy_ex, hy_mem, hy_01, hy_iff, hy_fr⟩ :=
      ih (k + 1) fl' x₁ (by omega)
        (fun i hi' => hx₁_mem ▸ harr i hi')
        (fun u hu => hx₁_mem ▸ hcomp u hu)
        (by dsimp only [fl']; by_cases h : comp (arr k) = target <;> simp [h, hfl01])
        (by
          dsimp only [fl']
          by_cases heq : comp (arr k) = target
          · simp only [heq, ↓reduceIte, true_iff]
            exact ⟨k, Nat.lt_succ_self k, heq⟩
          · simp only [heq, ↓reduceIte, hfl_iff]
            constructor
            · rintro ⟨i, hi', hci⟩; exact ⟨i, Nat.lt_succ_of_lt hi', hci⟩
            · rintro ⟨i, hi', hci⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
              · exact ⟨i, hlt, hci⟩
              · exact absurd hci heq)
        ((hx₁_fr cOne (by decide) (by decide) (by decide)
          (by intro h; subst h; exact absurd hflag_ge (by decide)) (by decide)).trans hc1)
        ((hx₁_fr lenR (by intro h; subst h; exact absurd hlenR (by decide))
          (by intro h; subst h; exact absurd hlenR (by decide))
          (by intro h; subst h; exact absurd hlenR (by decide)) hlen_ne_fl
          (by intro h; subst h; exact absurd hlenR (by decide))).trans hL)
        ((hx₁_fr compB (by decide) (by decide) (by decide)
          (by intro h; subst h; exact absurd hflag_ge (by decide)) (by decide)).trans hC)
        ((hx₁_fr pReg (by decide) (by decide) (by decide) hflag_ne_p.symm (by decide)).trans hP)
        ((hx₁_fr targetR htgt_ne_addr htgt_ne_u htgt_ne_v htgt_ne_flag htgt_ne_i).trans htgt)
        hx₁_i hx₁_fl
    have hlt_loop : (Cond.lt iReg lenR).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_mem.trans hx₁_mem, hy_01,
      hy_iff, fun r h1 h2 h3 h4 h5 => (hy_fr r h1 h2 h3 h4 h5).trans (hx₁_fr r h1 h2 h3 h4 h5)⟩

private theorem zeroVisLoop_spec {N w : ℕ} (V : ℕ) (hfit : Fits w (V + N + 1)) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = N),
      (∀ j < k, x.mem (V + j) = 0) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs nVerts = N → x.regs visB = V →
      x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) zeroVisBody) x y (5 * rem + 2) ∧
        (∀ j < N, y.mem (V + j) = 0) ∧
        (∀ a, a < V ∨ V + N ≤ a → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r ≠ addr → r ≠ iReg → y.regs r = x.regs r)
  | 0, k, x, hk, hz, _, _, hN, _, hi => by
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun j hj => hz j (by omega), fun _ _ => rfl,
      fun _ _ _ => rfl⟩
  | rem + 1, k, x, hk, hz, hc0, hc1, hN, hV, hi => by
    have hfit_vk : Fits w (V + k) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    let x₁ := ((x.set addr (V + k)).write (V + k) 0).set iReg (k + 1)
    have hstep : ExecWithin (B := .standard) w zeroVisBody x x₁ 3 :=
      zeroVisBody_exec x hc0 hc1 hV hi hfit_vk hfit_k1
    obtain ⟨y, hy_ex, hy_z, hy_out, hy_fr⟩ :=
      zeroVisLoop_spec V hfit rem (k + 1) x₁ (by omega)
        (fun j hj => by
          simp only [x₁, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rcases eq_or_ne j k with rfl | hjk
          · exact Function.update_self _ _ _
          · exact (Function.update_of_ne (by omega) _ _).trans (hz j (by omega)))
        (by wram_simp [x₁, hc0]) (by wram_simp [x₁, hc1]) (by wram_simp [x₁, hN])
        (by wram_simp [x₁, hV]) (by wram_simp [x₁])
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    refine ⟨y, (hstep.loop_iter hlt hy_ex).mono (by omega), hy_z, fun a ha => ?_,
      fun r h1 h2 => (hy_fr r h1 h2).trans (by
        simp [x₁, Data.set_regs_of_ne h2, Data.write_regs, Data.set_regs_of_ne h1])⟩
    rw [hy_out a ha]
    simp only [x₁, Data.set_mem, Data.set_mem_apply, Data.write_mem]
    exact Function.update_of_ne (by omega) _ _

private theorem markBridgeLoop_spec {M N w : ℕ} (E V C : ℕ)
    (hEV : E + 2 * M ≤ V) (hVC : V + N ≤ C) (hfit : Fits w (C + N + 1))
    (edgeU edgeV comp : ℕ → ℕ)
    (heU : ∀ i < M, edgeU i < N) (heV : ∀ i < M, edgeV i < N)
    (hcomp_lt : ∀ u < N, comp u < N) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = M),
      (∀ i < M, x.mem (E + 2 * i) = edgeU i ∧ x.mem (E + 2 * i + 1) = edgeV i) →
      (∀ u < N, x.mem (C + u) = comp u) →
      (∀ j < N, x.mem (V + j) = 0 ∨ x.mem (V + j) = 1) →
      (∀ j < N, x.mem (V + j) = 1 ↔ ∃ i < k, comp (edgeU i) = j ∧ comp (edgeV i) = j + 1) →
      x.regs cOne = 1 → x.regs rMArcs = M → x.regs visB = V → x.regs compB = C →
      x.regs pReg = E + 2 * k → x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg rMArcs) markBridgeBody) x y (15 * rem + 2) ∧
        (∀ j < N, y.mem (V + j) = 0 ∨ y.mem (V + j) = 1) ∧
        (∀ j < N, y.mem (V + j) = 1 ↔ ∃ i < M, comp (edgeU i) = j ∧ comp (edgeV i) = j + 1) ∧
        (∀ a, a < V ∨ V + N ≤ a → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = finCnt ∨ r = compIdxReg ∨ r = oldFinReg →
          y.regs r = x.regs r)
  | 0, k, x, hk, _, _, hv01, hviff, _, hM, _, _, _, hi => by
    have hend : ¬ (Cond.lt iReg rMArcs).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, hv01,
      fun j hj => by simpa [show k = M by omega] using hviff j hj,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hedge, hcomp, hv01, hviff, hc1, hM, hV, hC, hp, hi => by
    have hmu : x.mem (E + 2 * k) = edgeU k := (hedge k (by omega)).1
    have hmv : x.mem (E + 2 * k + 1) = edgeV k := (hedge k (by omega)).2
    have hcu : x.mem (C + edgeU k) = comp (edgeU k) := hcomp _ (heU k (by omega))
    have hcv : x.mem (C + edgeV k) = comp (edgeV k) := hcomp _ (heV k (by omega))
    have hcu_lt : comp (edgeU k) < N := hcomp_lt _ (heU k (by omega))
    have hfit_p1 : Fits w (E + 2 * k + 1) := hfit.of_le (by omega)
    have hfit_p2 : Fits w (E + 2 * k + 2) := hfit.of_le (by omega)
    have hfit_cu : Fits w (C + edgeU k) := hfit.of_le (by have := heU k (by omega); omega)
    have hfit_cv : Fits w (C + edgeV k) := hfit.of_le (by have := heV k (by omega); omega)
    have hfit_c1 : Fits w (comp (edgeU k) + 1) := hfit.of_le (by omega)
    have hfit_vj : Fits w (V + comp (edgeU k)) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    let x0 := ((((((((x.set uReg (edgeU k)).set pReg (E + 2 * k + 1)).set vReg (edgeV k)).set
        pReg (E + 2 * k + 2)).set addr (C + edgeU k)).set jReg (comp (edgeU k))).set
        addr (C + edgeV k)).set jEndReg (comp (edgeV k))).set uReg (comp (edgeU k) + 1)
    have h0 : ExecWithin (B := .standard) w
        (ram[ uReg ← *pReg; pReg ← pReg + cOne; vReg ← *pReg; pReg ← pReg + cOne;
              addr ← compB + uReg; jReg ← *addr;
              addr ← compB + vReg; jEndReg ← *addr;
              uReg ← jReg + cOne ]) x x0 9 := by
      wram_exec [hp, hc1, hC, hmu, hmv, hcu, hcv, hfit_p1, hfit_p2, hfit_cu, hfit_cv, hfit_c1]
    have hstep : ∃ x₁, ExecWithin w markBridgeBody x x₁ 13 ∧
        (∀ j < N, x₁.mem (V + j) = 0 ∨ x₁.mem (V + j) = 1) ∧
        (∀ j < N, x₁.mem (V + j) = 1 ↔ ∃ i < k + 1, comp (edgeU i) = j ∧ comp (edgeV i) = j + 1) ∧
        (∀ a, a < V ∨ V + N ≤ a → x₁.mem a = x.mem a) ∧
        x₁.regs pReg = E + 2 * (k + 1) ∧ x₁.regs iReg = k + 1 ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = finCnt ∨ r = compIdxReg ∨ r = oldFinReg →
          x₁.regs r = x.regs r) := by
      by_cases hbr : comp (edgeV k) = comp (edgeU k) + 1
      · have hcond : (Cond.eq jEndReg uReg).Holds x0 := by rw [Cond.holds_eq]; wram_simp [x0, hbr]
        let x1 := (x0.set addr (V + comp (edgeU k))).write (V + comp (edgeU k)) 1
        have h1 : ExecWithin (B := .standard) w
            (ram[ addr ← visB + jReg; *addr ← cOne ]) x0 x1 2 := by
          wram_exec [x0, hV, hc1, hfit_vj]
        let x2 := x1.set iReg (k + 1)
        have h2 : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) x1 x2 1 := by
          wram_exec [x1, x0, hi, hc1, hfit_k1]
        refine ⟨x2, (h0.seq ((h1.branch_pos hcond).seq h2)).mono (by omega),
          fun j hj => ?_, fun j hj => ?_, fun a ha => ?_,
          by wram_simp [x2, x1, x0]; omega, by wram_simp [x2], fun r hr => ?_⟩
        · simp only [x2, x1, x0, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rcases eq_or_ne j (comp (edgeU k)) with rfl | hne
          · right; exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by omega)]; exact hv01 j hj
        · simp only [x2, x1, x0, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rcases eq_or_ne j (comp (edgeU k)) with rfl | hne
          · rw [Function.update_self]
            exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, rfl, hbr⟩, fun _ => rfl⟩
          · rw [Function.update_of_ne (by omega), hviff j hj]
            constructor
            · rintro ⟨i, hi', h1', h2'⟩; exact ⟨i, Nat.lt_succ_of_lt hi', h1', h2'⟩
            · rintro ⟨i, hi', h1', h2'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
              · exact ⟨i, hlt, h1', h2'⟩
              · exact absurd h1'.symm hne
        · simp only [x2, x1, x0, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          exact Function.update_of_ne (by omega) _ _
        · rcases hr with hr | rfl | rfl | rfl <;> wram_simp [x2, x1, x0]
      · have hcond : ¬ (Cond.eq jEndReg uReg).Holds x0 := by rw [Cond.holds_eq]; wram_simp [x0, hbr]
        let x1 := x0.set iReg k
        have h1 : ExecWithin (B := .standard) w (ram[ iReg ← iReg ]) x0 x1 1 := by
          wram_exec [x0, hi]
        let x2 := x1.set iReg (k + 1)
        have h2 : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) x1 x2 1 := by
          wram_exec [x1, x0, hc1, hfit_k1]
        refine ⟨x2, (h0.seq ((h1.branch_neg hcond).seq h2)).mono (by omega),
          hv01, fun j hj => ?_, fun _ _ => rfl,
          by wram_simp [x2, x1, x0]; omega, by wram_simp [x2], fun r hr => ?_⟩
        · dsimp only [x2, x1, x0]; simp only [Data.set_mem_apply]
          rw [hviff j hj]
          constructor
          · rintro ⟨i, hi', h1', h2'⟩; exact ⟨i, Nat.lt_succ_of_lt hi', h1', h2'⟩
          · rintro ⟨i, hi', h1', h2'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
            · exact ⟨i, hlt, h1', h2'⟩
            · exact absurd (h1' ▸ h2') hbr
        · rcases hr with hr | rfl | rfl | rfl <;> wram_simp [x2, x1, x0]
    obtain ⟨x₁, hx₁_ex, hx₁_v01, hx₁_viff, hx₁_out, hx₁_p, hx₁_i, hx₁_fr⟩ := hstep
    obtain ⟨y, hy_ex, hy_v01, hy_viff, hy_out, hy_fr⟩ :=
      markBridgeLoop_spec E V C hEV hVC hfit edgeU edgeV comp heU heV hcomp_lt rem (k + 1) x₁
        (by omega)
        (fun i hi' => ⟨(hx₁_out _ (Or.inl (by omega))).trans (hedge i hi').1,
          (hx₁_out _ (Or.inl (by omega))).trans (hedge i hi').2⟩)
        (fun u hu => (hx₁_out _ (Or.inr (by omega))).trans (hcomp u hu))
        hx₁_v01 hx₁_viff
        ((hx₁_fr cOne (Or.inl (by decide))).trans hc1)
        ((hx₁_fr rMArcs (Or.inl (by decide))).trans hM)
        ((hx₁_fr visB (Or.inl (by decide))).trans hV)
        ((hx₁_fr compB (Or.inl (by decide))).trans hC) hx₁_p hx₁_i
    have hlt_loop : (Cond.lt iReg rMArcs).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_v01, hy_viff,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

private theorem checkBridgeLoop_spec {L w : ℕ} (V : ℕ) (hfit : Fits w (V + L + 1)) (v : ℕ → ℕ) :
    ∀ (rem k ok : ℕ) (x : Data 28) (_ : k + rem = L),
      (∀ j < L, x.mem (V + j) = v j) →
      (∀ j < L, v j = 0 ∨ v j = 1) →
      (ok = 0 ∨ ok = 1) →
      (ok = 1 ↔ ∀ j < k, v j = 1) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs visB = V → x.regs finCnt = L →
      x.regs iReg = k → x.regs pReg = ok →
      ∃ y, ExecWithin w (.loop (.lt iReg finCnt) checkBridgeBody) x y (8 * rem + 2) ∧
        y.mem = x.mem ∧
        (y.regs pReg = 0 ∨ y.regs pReg = 1) ∧
        (y.regs pReg = 1 ↔ ∀ j < L, v j = 1) ∧
        y.regs oldFinReg = x.regs oldFinReg ∧
        y.regs compIdxReg = x.regs compIdxReg ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, ok, x, hk, _, _, hok01, hok_iff, _, _, _, hL, hi, hok => by
    have hend : ¬ (Cond.lt iReg finCnt).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, rfl, hok ▸ hok01,
      by rw [hok, hok_iff]; simp [show k = L by omega], rfl, rfl, fun _ _ => rfl⟩
  | rem + 1, k, ok, x, hk, hmem, hv01, hok01, hok_iff, hc0, hc1, hV, hL, hi, hok => by
    have hmk : x.mem (V + k) = v k := hmem k (by omega)
    let ok' := if v k = 0 then 0 else ok
    have hfit_vk : Fits w (V + k) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    let x0 := (x.set addr (V + k)).set uReg (v k)
    have h0 : ExecWithin (B := .standard) w (ram[ addr ← visB + iReg; uReg ← *addr ]) x x0 2 := by
      wram_exec [hV, hi, hmk, hfit_vk]
    have hstep : ∃ x₁, ExecWithin w checkBridgeBody x x₁ 6 ∧
        x₁.mem = x.mem ∧ x₁.regs iReg = k + 1 ∧ x₁.regs pReg = ok' ∧
        x₁.regs finCnt = L ∧ x₁.regs oldFinReg = x.regs oldFinReg ∧
        x₁.regs compIdxReg = x.regs compIdxReg ∧
        (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      by_cases hv0 : v k = 0
      · have hcond : (Cond.eq uReg cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hc0, hv0]
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.eq uReg cZero) (ram[ pReg ← cZero ]) (ram[ iReg ← iReg ]))
            x0 (x0.set pReg 0) 2 :=
          (by wram_exec [x0, hc0] :
            ExecWithin w (ram[ pReg ← cZero ]) x0 (x0.set pReg 0) 1).branch_pos hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set pReg 0) ((x0.set pReg 0).set iReg (k + 1)) 1 := by
          wram_exec [x0, hi, hc1, hfit_k1]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp,
          by wram_simp [ok', hv0], by wram_simp [x0, hL], by wram_simp [x0], by wram_simp [x0],
          fun r hr => by wram_simp [x0]⟩
      · have hcond : ¬ (Cond.eq uReg cZero).Holds x0 := by
          rw [Cond.holds_eq]; wram_simp [x0, hc0, hv0]
        have hbr : ExecWithin (B := .standard) w
            (Code.branch (.eq uReg cZero) (ram[ pReg ← cZero ]) (ram[ iReg ← iReg ]))
            x0 (x0.set iReg k) 3 :=
          (by wram_exec [x0, hi] :
            ExecWithin w (ram[ iReg ← iReg ]) x0 (x0.set iReg k) 1).branch_neg hcond
        have hinc : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ])
            (x0.set iReg k) ((x0.set iReg k).set iReg (k + 1)) 1 := by
          wram_exec [x0, hc1, hfit_k1]
        refine ⟨_, (h0.seq (hbr.seq hinc)).mono (by omega), rfl, by wram_simp,
          by wram_simp [x0, hok, ok', hv0], by wram_simp [x0, hL], by wram_simp [x0],
          by wram_simp [x0], fun r hr => by wram_simp [x0]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_i, hx₁_ok, hx₁_L, hx₁_of, hx₁_ci, hx₁_fr⟩ := hstep
    obtain ⟨y, hy_ex, hy_mem, hy_01, hy_iff, hy_of, hy_ci, hy_fr⟩ :=
      checkBridgeLoop_spec V hfit v rem (k + 1) ok' x₁ (by omega)
        (fun j hj => hx₁_mem ▸ hmem j hj) hv01
        (by dsimp only [ok']; by_cases h : v k = 0 <;> simp [h, hok01])
        (by
          dsimp only [ok']
          by_cases hv0 : v k = 0
          · simp only [hv0, ↓reduceIte, zero_ne_one, false_iff, not_forall]
            exact ⟨k, Nat.lt_succ_self k, by omega⟩
          · have hv1 : v k = 1 := by
              rcases hv01 k (by omega) with h | h
              · exact absurd h hv0
              · exact h
            simp only [hv0, ↓reduceIte, hok_iff]
            constructor
            · intro hall j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hall j hlt
              · exact hv1
            · intro hall j hj
              exact hall j (Nat.lt_succ_of_lt hj))
        (by wram_simp [hx₁_fr, hc0]) (by wram_simp [hx₁_fr, hc1]) (by wram_simp [hx₁_fr, hV])
        hx₁_L hx₁_i hx₁_ok
    have hlt_loop : (Cond.lt iReg finCnt).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_mem.trans hx₁_mem, hy_01,
      hy_iff, hy_of.trans hx₁_of, hy_ci.trans hx₁_ci, fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

/-- **Linear-time Word-RAM specification of `slt2PangramCode`** (`main.tex:366-382`):
decides `s ∈ SLTPangram 2` in at most `300 * (slt2Size s + 1) - 1` instructions at every word
width admitting `slt2WordBound s`. -/
theorem slt2PangramCode_spec (s : SLTInstance) {w : ℕ} (hfit : Fits w (slt2WordBound s)) :
    ∃ y, ExecWithin w slt2PangramCode (Data.init (encodeSLT2WordRAM s)) y
        (300 * (slt2Size s + 1) - 1) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ s ∈ SLTPangram 2) := by
  let n := s.alphaSize
  let m := csrOffset (slt2Adj s) s.alphaSize
  let wb := slt2WorkBase s
  have hs := length_slt2StartVerts_le s
  have he := length_slt2EndVerts_le s
  have hm := csrOffset_slt2Adj_le s
  obtain ⟨st, hst_ex, hst_mem, hst_n, hst_m, hst_sL, hst_eL, hst_wb, hst_dfs,
      hst_cur, hst_roff, hst_redge, hst_ord, hst_comp⟩ := slt2SetupCode_spec s hfit
  by_cases hn0 : n = 0
  · have hcond : (Cond.eq nVerts cZero).Holds st := by
      have hn0' : s.alphaSize = 0 := hn0
      rw [Cond.holds_eq, hst_n, hst_dfs.czero, hn0']
    let y := st.set outReg 0
    have hy_ex : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) st y 1 := by
      wram_exec [hst_dfs.czero]
    refine ⟨y, (hst_ex.seq (hy_ex.branch_pos hcond)).mono (by have := slt2Size_eq_sum s; omega),
      by wram_simp [y], ?_⟩
    rw [mem_sltPangram_iff]
    simp only [y, Data.set_regs_self, zero_ne_one, false_iff]
    rintro ⟨w0, hwL, -⟩
    have hlen : 2 - 1 ≤ w0.length := ((SLTInstance.mem_language_iff 2 s w0).mp hwL).1
    cases w0 with
    | nil => simp at hlen
    | cons c _ => exact absurd c.isLt (by omega)
  · have hN : 0 < n := Nat.pos_of_ne_zero hn0
    have hncond : ¬ (Cond.eq nVerts cZero).Holds st := by
      rw [Cond.holds_eq, hst_n, hst_dfs.czero]; exact hn0
    have hfit_top : Fits w (kTopAddr wb n m + m + 4) := hfit.of_le (by
      have h1 := slt2WorkBase_eq_header_add s
      have h2 := slt2WordBound_eq_mul s
      have h3 := slt2Size_eq_sum s
      simp only [kTopAddr, wb]; omega)
    obtain ⟨s₁, hs₁_ex, hs₁_comp, hs₁_low, hs₁_fr⟩ :=
      sccIndexCode_spec hN (slt2Adj s) wb m le_rfl hfit_top hst_dfs hst_n hst_cur hst_roff
        hst_redge hst_ord hst_comp (hst_mem ▸ slt2_csrAt_init s)
    let comps := sccs (slt2Adj s) (List.finRange n)
    let comp := indexComponents comps
    have hcond : IsSCCCondensation (slt2Adj s) comps :=
      isSCCCondensation_sccs (adj := slt2Adj s) List.mem_finRange
    have hCpos : 0 < comps.length := by have := hcond.indexComponents_lt ⟨0, hN⟩; omega
    have hCleN : comps.length ≤ n := by simpa using hcond.length_le_card
    let compNat : ℕ → ℕ := fun u => if hu : u < n then comp ⟨u, hu⟩ else 0
    have hs₁_compNat : ∀ u < n, s₁.mem (kCompAddr wb n m + u) = compNat u := fun u hu => by
      simp [compNat, hu, hs₁_comp ⟨u, hu⟩, comps, comp]
    have hfit_comp : Fits w (kCompAddr wb n m + n + 1) := hfit_top.of_le (by
      simp only [kCompAddr, kTopAddr]; omega)
    -- Loop 1: `finCnt = comps.length - 1`.
    let s₂ := (s₁.set finCnt 0).set iReg 0
    have hs₂_ex : ExecWithin (B := .standard) w (ram[ finCnt ← cZero; iReg ← cZero ]) s₁ s₂ 2 := by
      wram_exec [hs₁_fr, hst_dfs.czero]
    have hs₁_c1 : s₁.regs cOne = 1 :=
      (hs₁_fr cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₁_n : s₁.regs nVerts = n :=
      (hs₁_fr nVerts (by decide) (by decide) (by decide) (by decide)).trans hst_n
    have hs₁_compR : s₁.regs compB = kCompAddr wb n m :=
      (hs₁_fr compB (by decide) (by decide) (by decide) (by decide)).trans hst_comp
    obtain ⟨s₃, hs₃_ex, hs₃_mem, hs₃_le, hs₃_eq, hs₃_fr⟩ :=
      maxCompLoop_spec (kCompAddr wb n m) hfit_comp compNat n 0 0 s₂ (by omega)
        (fun i hi => hs₁_compNat i hi)
        (fun i hi => absurd hi (Nat.not_lt_zero i)) (Or.inl rfl)
        (by wram_simp [s₂, hs₁_c1]) (by wram_simp [s₂, hs₁_n])
        (by wram_simp [s₂, hs₁_compR]) (by wram_simp [s₂]) (by wram_simp [s₂])
    have hs₃_maxC : s₃.regs finCnt = comps.length - 1 := by
      have hne_last : comps[comps.length - 1]'(by omega) ≠ [] :=
        hcond.ne_nil _ (List.getElem_mem (by omega))
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hne_last
      have hv0_c : comp v0 = comps.length - 1 :=
        indexComponents_eq_of_mem hcond.nodup_flatten (by omega) hv0
      have hv0_lt : v0.val < n := v0.isLt
      have hge : comps.length - 1 ≤ s₃.regs finCnt := by
        have := hs₃_le v0.val hv0_lt
        simpa [compNat, hv0_lt, hv0_c] using this
      have hle : s₃.regs finCnt ≤ comps.length - 1 := by
        rcases hs₃_eq with h0 | ⟨i, hi, hfi⟩
        · omega
        · have hi' : comp ⟨i, hi⟩ < comps.length := hcond.indexComponents_lt ⟨i, hi⟩
          simp only [compNat, hi, ↓reduceDIte] at hfi
          omega
      omega
    have hs₃_fr1 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB →
        s₃.regs r = st.regs r := fun r hr h1 h2 h3 =>
      (hs₃_fr r hr).trans ((by wram_simp [s₂] : s₂.regs r = s₁.regs r).trans (hs₁_fr r hr h1 h2 h3))
    -- Loop 2: `oldFinReg = 1 ↔ ∃ u, [u] ∈ startSet ∧ comp u = 0`.
    have hfit_5 : Fits w 5 := hfit.of_le (by have := slt2WordBound_eq_mul s; omega)
    let s₄ := (((s₃.set pReg 4).set pReg 5).set oldFinReg 0).set iReg 0
    have hs₄_ex : ExecWithin (B := .standard) w
        (ram[ pReg ← cThree + cOne; pReg ← pReg + cOne;
              oldFinReg ← cZero; iReg ← cZero ]) s₃ s₄ 4 := by
      wram_exec [hs₃_fr1, hst_dfs.cthree, hst_dfs.cone, hst_dfs.czero,
        hfit_5.of_le (by decide : 4 ≤ 5), hfit_5]
    have hsv_lt : ∀ i < (slt2StartVerts s).length, (slt2StartVerts s).getD i 0 < n := fun i hi => by
      rw [List.getD_eq_getElem _ 0 hi]
      exact lt_alphaSize_of_mem_slt2StartVerts (List.getElem_mem hi)
    have hfit_l2 : Fits w (max (5 + (slt2StartVerts s).length + 1) (kCompAddr wb n m + n + 1)) :=
      hfit_comp.of_le (max_le (by
        have := slt2WorkBase_eq_header_add s; simp only [kCompAddr, wb]; omega) le_rfl)
    have hs₃_c1 : s₃.regs cOne = 1 :=
      (hs₃_fr1 cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₃_sL : s₃.regs rSLen = (slt2StartVerts s).length :=
      (hs₃_fr1 rSLen (by decide) (by decide) (by decide) (by decide)).trans hst_sL
    have hs₃_compR : s₃.regs compB = kCompAddr wb n m :=
      (hs₃_fr1 compB (by decide) (by decide) (by decide) (by decide)).trans hst_comp
    have hs₃_c0 : s₃.regs cZero = 0 :=
      (hs₃_fr1 cZero (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.czero
    obtain ⟨s₅, hs₅_ex, hs₅_mem, hs₅_01, hs₅_iff, hs₅_fr⟩ :=
      scanFlagLoop_spec 5 (kCompAddr wb n m) rSLen cZero oldFinReg
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hfit_l2 (fun i => (slt2StartVerts s).getD i 0) compNat hsv_lt 0
        (slt2StartVerts s).length 0 0 s₄ (by omega)
        (fun i hi => by
          rw [show s₄.mem _ = s₁.mem _ from congrFun hs₃_mem _,
            hs₁_low _ (by have := slt2WorkBase_eq_header_add s; simp only [wb]; omega),
            hst_mem, slt2_mem_startVert s hi, List.getD_eq_getElem _ 0 hi])
        (fun u hu => by
          rw [show s₄.mem _ = s₁.mem _ from congrFun hs₃_mem _]; exact hs₁_compNat u hu)
        (Or.inl rfl) (by simp)
        (by wram_simp [s₄, hs₃_c1]) (by wram_simp [s₄, hs₃_sL])
        (by wram_simp [s₄, hs₃_compR]) (by wram_simp [s₄])
        (by wram_simp [s₄, hs₃_c0]) (by wram_simp [s₄]) (by wram_simp [s₄])
    have hs₅_fr1 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB →
        s₅.regs r = st.regs r := fun r hr h1 h2 h3 =>
      (hs₅_fr r (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))).trans
        ((by wram_simp [s₄] : s₄.regs r = s₃.regs r).trans (hs₃_fr1 r hr h1 h2 h3))
    have hs₅_finCnt : s₅.regs finCnt = comps.length - 1 :=
      (hs₅_fr finCnt (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [s₄, hs₃_maxC])
    have hs₅_p : s₅.regs pReg = 5 :=
      (hs₅_fr pReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [s₄])
    -- Loop 3: `compIdxReg = 1 ↔ ∃ v, [v] ∈ endSet ∧ comp v = comps.length - 1`.
    have hfit_p3 : Fits w (5 + (slt2StartVerts s).length) :=
      hfit_top.of_le (by have := slt2WorkBase_eq_header_add s; simp only [kTopAddr, wb]; omega)
    let s₆ := ((s₅.set pReg (5 + (slt2StartVerts s).length)).set compIdxReg 0).set iReg 0
    have hs₆_ex : ExecWithin (B := .standard) w
        (ram[ pReg ← pReg + rSLen; compIdxReg ← cZero; iReg ← cZero ]) s₅ s₆ 3 := by
      wram_exec [hs₅_p, hs₅_fr1, hst_sL, hst_dfs.czero, hfit_p3]
    have hev_lt : ∀ i < (slt2EndVerts s).length, (slt2EndVerts s).getD i 0 < n := fun i hi => by
      rw [List.getD_eq_getElem _ 0 hi]
      exact lt_alphaSize_of_mem_slt2EndVerts (List.getElem_mem hi)
    have hfit_l3 : Fits w (max (5 + (slt2StartVerts s).length + (slt2EndVerts s).length + 1)
        (kCompAddr wb n m + n + 1)) :=
      hfit_comp.of_le (max_le (by
        have := slt2WorkBase_eq_header_add s; simp only [kCompAddr, wb]; omega) le_rfl)
    have hs₅_c1 : s₅.regs cOne = 1 :=
      (hs₅_fr1 cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₅_eL : s₅.regs rELen = (slt2EndVerts s).length :=
      (hs₅_fr1 rELen (by decide) (by decide) (by decide) (by decide)).trans hst_eL
    have hs₅_compR : s₅.regs compB = kCompAddr wb n m :=
      (hs₅_fr1 compB (by decide) (by decide) (by decide) (by decide)).trans hst_comp
    obtain ⟨s₇, hs₇_ex, hs₇_mem, hs₇_01, hs₇_iff, hs₇_fr⟩ :=
      scanFlagLoop_spec (5 + (slt2StartVerts s).length) (kCompAddr wb n m) rELen finCnt compIdxReg
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hfit_l3 (fun i => (slt2EndVerts s).getD i 0) compNat hev_lt (comps.length - 1)
        (slt2EndVerts s).length 0 0 s₆ (by omega)
        (fun i hi => by
          rw [show s₆.mem _ = s₁.mem _ from congrFun (hs₅_mem.trans hs₃_mem) _,
            hs₁_low _ (by have := slt2WorkBase_eq_header_add s; simp only [wb]; omega),
            hst_mem, slt2_mem_endVert s hi, List.getD_eq_getElem _ 0 hi])
        (fun u hu => by
          rw [show s₆.mem _ = s₁.mem _ from congrFun (hs₅_mem.trans hs₃_mem) _]
          exact hs₁_compNat u hu)
        (Or.inl rfl) (by simp)
        (by wram_simp [s₆, hs₅_c1]) (by wram_simp [s₆, hs₅_eL])
        (by wram_simp [s₆, hs₅_compR]) (by wram_simp [s₆])
        (by wram_simp [s₆, hs₅_finCnt]) (by wram_simp [s₆]) (by wram_simp [s₆])
    have hs₇_fr1 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB →
        s₇.regs r = st.regs r := fun r hr h1 h2 h3 =>
      (hs₇_fr r (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))).trans
        ((by wram_simp [s₆] : s₆.regs r = s₅.regs r).trans (hs₅_fr1 r hr h1 h2 h3))
    have hs₇_finCnt : s₇.regs finCnt = comps.length - 1 :=
      (hs₇_fr finCnt (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [s₆, hs₅_finCnt])
    have hs₇_p : s₇.regs pReg = 5 + (slt2StartVerts s).length :=
      (hs₇_fr pReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [s₆])
    have hs₇_of : s₇.regs oldFinReg = s₅.regs oldFinReg :=
      (hs₇_fr oldFinReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [s₆])
    -- Loop 4: zero `visB[0..n-1]`.
    let s₈ := s₇.set iReg 0
    have hs₈_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₇ s₈ 1 := by
      wram_exec [hs₇_fr1, hst_dfs.czero]
    have hfit_vis : Fits w (kVisAddr wb n m + n + 1) :=
      hfit_top.of_le (by simp only [kVisAddr, kTopAddr]; omega)
    have hs₇_c0 : s₇.regs cZero = 0 :=
      (hs₇_fr1 cZero (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.czero
    have hs₇_c1 : s₇.regs cOne = 1 :=
      (hs₇_fr1 cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₇_n : s₇.regs nVerts = n :=
      (hs₇_fr1 nVerts (by decide) (by decide) (by decide) (by decide)).trans hst_n
    have hs₇_vis : s₇.regs visB = kVisAddr wb n m :=
      (hs₇_fr1 visB (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.hvis
    obtain ⟨s₉, hs₉_ex, hs₉_z, hs₉_out, hs₉_fr⟩ :=
      zeroVisLoop_spec (kVisAddr wb n m) hfit_vis n 0 s₈ (by omega)
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
        (by wram_simp [s₈, hs₇_c0]) (by wram_simp [s₈, hs₇_c1])
        (by wram_simp [s₈, hs₇_n]) (by wram_simp [s₈, hs₇_vis])
        (by wram_simp [s₈])
    have hs₉_fr1 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB →
        s₉.regs r = st.regs r := fun r hr h1 h2 h3 =>
      (hs₉_fr r (by intro h; subst h; exact absurd hr (by decide))
        (by intro h; subst h; exact absurd hr (by decide))).trans
        ((by wram_simp [s₈] : s₈.regs r = s₇.regs r).trans (hs₇_fr1 r hr h1 h2 h3))
    have hs₉_p : s₉.regs pReg = 5 + (slt2StartVerts s).length :=
      (hs₉_fr pReg (by decide) (by decide)).trans (by wram_simp [s₈, hs₇_p])
    have hs₉_finCnt : s₉.regs finCnt = comps.length - 1 :=
      (hs₉_fr finCnt (by decide) (by decide)).trans (by wram_simp [s₈, hs₇_finCnt])
    have hs₉_of : s₉.regs oldFinReg = s₅.regs oldFinReg :=
      (hs₉_fr oldFinReg (by decide) (by decide)).trans (by wram_simp [s₈, hs₇_of])
    have hs₉_ci : s₉.regs compIdxReg = s₇.regs compIdxReg :=
      (hs₉_fr compIdxReg (by decide) (by decide)).trans (by wram_simp [s₈])
    -- Loop 5: mark bridges in `visB[0..n-1]`.
    set E := 5 + (slt2StartVerts s).length + (slt2EndVerts s).length
    have hfit_E : Fits w E :=
      hfit_top.of_le (by have := slt2WorkBase_eq_header_add s; simp only [kTopAddr, E, wb]; omega)
    let s₁₀ := (s₉.set pReg E).set iReg 0
    have hs₁₀_ex : ExecWithin (B := .standard) w
        (ram[ pReg ← pReg + rELen; iReg ← cZero ]) s₉ s₁₀ 2 := by
      wram_exec [hs₉_p, hs₉_fr1, hst_eL, hst_dfs.czero, hfit_E]
    let edgeU : ℕ → ℕ := fun i => (slt2FlatEdges s).getD (2 * i) 0
    let edgeV : ℕ → ℕ := fun i => (slt2FlatEdges s).getD (2 * i + 1) 0
    have hfe_pairs := slt2FlatEdges_pairs_iff s
    have heU : ∀ i < m, edgeU i < n := fun i hi => by
      obtain ⟨u, _, hu, _, _⟩ := hfe_pairs.1 i hi
      simp only [edgeU]
      rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hu]
      exact u.isLt
    have heV : ∀ i < m, edgeV i < n := fun i hi => by
      obtain ⟨_, v, _, hv, _⟩ := hfe_pairs.1 i hi
      simp only [edgeV]
      rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hv]
      exact v.isLt
    have hcomp_lt : ∀ u < n, compNat u < n := fun u hu => by
      simp only [compNat, hu, ↓reduceDIte]
      exact (hcond.indexComponents_lt ⟨u, hu⟩).trans_le hCleN
    have hEV : E + 2 * m ≤ kVisAddr wb n m := by
      have := slt2WorkBase_eq_header_add s; simp only [E, kVisAddr, wb]; omega
    have hVC : kVisAddr wb n m + n ≤ kCompAddr wb n m := by
      simp only [kVisAddr, kCompAddr]; omega
    have hs₉_c1 : s₉.regs cOne = 1 :=
      (hs₉_fr1 cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₉_m : s₉.regs rMArcs = m :=
      (hs₉_fr1 rMArcs (by decide) (by decide) (by decide) (by decide)).trans hst_m
    have hs₉_vis : s₉.regs visB = kVisAddr wb n m :=
      (hs₉_fr1 visB (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.hvis
    have hs₉_compR : s₉.regs compB = kCompAddr wb n m :=
      (hs₉_fr1 compB (by decide) (by decide) (by decide) (by decide)).trans hst_comp
    obtain ⟨s₁₁, hs₁₁_ex, hs₁₁_v01, hs₁₁_viff, _, hs₁₁_fr⟩ :=
      markBridgeLoop_spec E (kVisAddr wb n m) (kCompAddr wb n m) hEV hVC hfit_comp
        edgeU edgeV compNat heU heV hcomp_lt m 0 s₁₀ (by omega)
        (fun i hi => by
          have hmem_s9 : ∀ a < wb,
              s₁₀.mem a = (Data.init (encodeSLT2WordRAM s) : Data 28).mem a := fun a ha => by
            rw [show s₁₀.mem a = s₉.mem a from rfl,
              hs₉_out a (Or.inl (by simp only [kVisAddr]; omega)),
              show s₈.mem a = s₁.mem a from congrFun (hs₇_mem.trans (hs₅_mem.trans hs₃_mem)) a,
              hs₁_low a ha, hst_mem]
          constructor
          · dsimp only [edgeU]
            rw [hmem_s9 _ (by have := slt2WorkBase_eq_header_add s; simp only [E, wb]; omega),
              slt2_mem_flatEdges s (by omega),
              List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega)]
          · dsimp only [edgeV]
            rw [show E + 2 * i + 1 = E + (2 * i + 1) by omega,
              hmem_s9 _ (by have := slt2WorkBase_eq_header_add s; simp only [E, wb]; omega),
              slt2_mem_flatEdges s (by omega),
              List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega)])
        (fun u hu => by
          rw [show s₁₀.mem _ = s₉.mem _ from rfl,
            hs₉_out _ (Or.inr (by simp only [kVisAddr, kCompAddr]; omega)),
            show s₈.mem _ = s₁.mem _ from congrFun (hs₇_mem.trans (hs₅_mem.trans hs₃_mem)) _]
          exact hs₁_compNat u hu)
        (fun j hj => Or.inl (hs₉_z j hj))
        (fun j hj => by rw [show s₁₀.mem _ = s₉.mem _ from rfl, hs₉_z j hj]; simp)
        (by wram_simp [s₁₀, hs₉_c1]) (by wram_simp [s₁₀, hs₉_m])
        (by wram_simp [s₁₀, hs₉_vis]) (by wram_simp [s₁₀, hs₉_compR])
        (by wram_simp [s₁₀]) (by wram_simp [s₁₀])
    have hs₁₁_fr1 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB →
        s₁₁.regs r = st.regs r := fun r hr h1 h2 h3 =>
      (hs₁₁_fr r (Or.inl hr)).trans
        ((by wram_simp [s₁₀] : s₁₀.regs r = s₉.regs r).trans (hs₉_fr1 r hr h1 h2 h3))
    have hs₁₁_finCnt : s₁₁.regs finCnt = comps.length - 1 :=
      (hs₁₁_fr finCnt (Or.inr (Or.inl rfl))).trans (by wram_simp [s₁₀, hs₉_finCnt])
    have hs₁₁_of : s₁₁.regs oldFinReg = s₅.regs oldFinReg :=
      (hs₁₁_fr oldFinReg (Or.inr (Or.inr (Or.inr rfl)))).trans (by wram_simp [s₁₀, hs₉_of])
    have hs₁₁_ci : s₁₁.regs compIdxReg = s₇.regs compIdxReg :=
      (hs₁₁_fr compIdxReg (Or.inr (Or.inr (Or.inl rfl)))).trans (by wram_simp [s₁₀, hs₉_ci])
    -- Loop 6: check `visB[j] = 1` for all `j < comps.length - 1`.
    let s₁₂ := (s₁₁.set pReg 1).set iReg 0
    have hs₁₂_ex : ExecWithin (B := .standard) w (ram[ pReg ← cOne; iReg ← cZero ]) s₁₁ s₁₂ 2 := by
      wram_exec [hs₁₁_fr1, hst_dfs.cone, hst_dfs.czero]
    have hL_le : comps.length - 1 ≤ n := Nat.le_trans (Nat.sub_le _ _) hCleN
    have hfit_visL : Fits w (kVisAddr wb n m + (comps.length - 1) + 1) :=
      hfit_vis.of_le (by omega)
    have hs₁₁_c0 : s₁₁.regs cZero = 0 :=
      (hs₁₁_fr1 cZero (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.czero
    have hs₁₁_c1 : s₁₁.regs cOne = 1 :=
      (hs₁₁_fr1 cOne (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.cone
    have hs₁₁_vis : s₁₁.regs visB = kVisAddr wb n m :=
      (hs₁₁_fr1 visB (by decide) (by decide) (by decide) (by decide)).trans hst_dfs.hvis
    obtain ⟨s₁₃, hs₁₃_ex, _, hs₁₃_01, hs₁₃_iff, hs₁₃_of, hs₁₃_ci, hs₁₃_fr⟩ :=
      checkBridgeLoop_spec (kVisAddr wb n m) hfit_visL (fun j => s₁₁.mem (kVisAddr wb n m + j))
        (comps.length - 1) 0 1 s₁₂ (Nat.zero_add _)
        (fun j _ => by simp only [s₁₂, Data.set_mem])
        (fun j hj => hs₁₁_v01 j (Nat.lt_of_lt_of_le hj hL_le)) (Or.inr rfl) (by simp)
        (by simp only [s₁₂, Data.set_regs_of_ne (by decide : cZero ≠ iReg),
          Data.set_regs_of_ne (by decide : cZero ≠ pReg), hs₁₁_c0])
        (by simp only [s₁₂, Data.set_regs_of_ne (by decide : cOne ≠ iReg),
          Data.set_regs_of_ne (by decide : cOne ≠ pReg), hs₁₁_c1])
        (by simp only [s₁₂, Data.set_regs_of_ne (by decide : visB ≠ iReg),
          Data.set_regs_of_ne (by decide : visB ≠ pReg), hs₁₁_vis])
        (by simp only [s₁₂, Data.set_regs_of_ne (by decide : finCnt ≠ iReg),
          Data.set_regs_of_ne (by decide : finCnt ≠ pReg), hs₁₁_finCnt])
        (by simp only [s₁₂, Data.set_regs_self])
        (by simp only [s₁₂, Data.set_regs_of_ne (by decide : pReg ≠ iReg), Data.set_regs_self])
    have hs₁₃_c0 : s₁₃.regs cZero = 0 :=
      (hs₁₃_fr cZero (by decide)).trans (by wram_simp [s₁₂, hs₁₁_c0])
    have hs₁₃_c1 : s₁₃.regs cOne = 1 :=
      (hs₁₃_fr cOne (by decide)).trans (by wram_simp [s₁₂, hs₁₁_c1])
    -- Combine the three flags into `outReg`.
    let s₁₄ := s₁₃.set outReg 0
    have hs₁₄_ex : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) s₁₃ s₁₄ 1 := by
      wram_exec [hs₁₃_c0]
    let ans : ℕ :=
      if s₁₃.regs oldFinReg = 1 ∧ s₁₃.regs compIdxReg = 1 ∧ s₁₃.regs pReg = 1 then 1 else 0
    let y := s₁₄.set outReg ans
    have hcomb_ex : ExecWithin (B := .standard) w
        (Code.branch (.eq oldFinReg cOne)
          (Code.branch (.eq compIdxReg cOne)
            (Code.branch (.eq pReg cOne) (ram[ outReg ← cOne ]) (ram[ outReg ← cZero ]))
            (ram[ outReg ← cZero ]))
          (ram[ outReg ← cZero ])) s₁₄ y 5 := by
      by_cases h1 : s₁₃.regs oldFinReg = 1
      · have hc1 : (Cond.eq oldFinReg cOne).Holds s₁₄ := by
          rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h1]
        by_cases h2 : s₁₃.regs compIdxReg = 1
        · have hc2 : (Cond.eq compIdxReg cOne).Holds s₁₄ := by
            rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h2]
          by_cases h3 : s₁₃.regs pReg = 1
          · have hc3 : (Cond.eq pReg cOne).Holds s₁₄ := by
              rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h3]
            have hset : ExecWithin (B := .standard) w (ram[ outReg ← cOne ]) s₁₄ y 1 := by
              have hy : y = s₁₄.set outReg 1 := by simp [y, ans, h1, h2, h3]
              rw [hy]; wram_exec [s₁₄, hs₁₃_c1]
            exact (((hset.branch_pos hc3).branch_pos hc2).branch_pos hc1).mono (by omega)
          · have hc3 : ¬ (Cond.eq pReg cOne).Holds s₁₄ := by
              rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h3]
            have hset : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) s₁₄ y 1 := by
              have hy : y = s₁₄.set outReg 0 := by simp [y, ans, h3]
              rw [hy]; wram_exec [s₁₄, hs₁₃_c0]
            exact (((hset.branch_neg hc3).branch_pos hc2).branch_pos hc1).mono (by omega)
        · have hc2 : ¬ (Cond.eq compIdxReg cOne).Holds s₁₄ := by
            rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h2]
          have hset : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) s₁₄ y 1 := by
            have hy : y = s₁₄.set outReg 0 := by simp [y, ans, h2]
            rw [hy]; wram_exec [s₁₄, hs₁₃_c0]
          exact ((hset.branch_neg hc2).branch_pos hc1).mono (by omega)
      · have hc1 : ¬ (Cond.eq oldFinReg cOne).Holds s₁₄ := by
          rw [Cond.holds_eq]; wram_simp [s₁₄, hs₁₃_c1, h1]
        have hset : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) s₁₄ y 1 := by
          have hy : y = s₁₄.set outReg 0 := by simp [y, ans, h1]
          rw [hy]; wram_exec [s₁₄, hs₁₃_c0]
        exact (hset.branch_neg hc1).mono (by omega)
    have hpost_ex : ExecWithin w slt2PostSCCCode s₁ y
        (21 * n + 15 * m + 10 * (slt2StartVerts s).length + 10 * (slt2EndVerts s).length + 45) :=
      (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq (hs₅_ex.seq (hs₆_ex.seq (hs₇_ex.seq
        (hs₈_ex.seq (hs₉_ex.seq (hs₁₀_ex.seq (hs₁₁_ex.seq (hs₁₂_ex.seq (hs₁₃_ex.seq
          (hs₁₄_ex.seq hcomb_ex))))))))))))).mono (by omega)
    have htot_ex : ExecWithin w slt2PangramCode (Data.init (encodeSLT2WordRAM s)) y
        (300 * (slt2Size s + 1) - 1) :=
      (hst_ex.seq ((hs₁_ex.seq hpost_ex).branch_neg hncond)).mono
        (by have := slt2Size_eq_sum s; omega)
    refine ⟨y, htot_ex, by simp only [y, Data.set_regs_self, ans]; split_ifs <;> omega, ?_⟩
    have hchar := slt2Pangram_iff_sccCondensation s hN
    dsimp only at hchar
    rw [hchar]
    have hof_eq : s₁₃.regs oldFinReg = s₅.regs oldFinReg :=
      hs₁₃_of.trans (by wram_simp [s₁₂, hs₁₁_of])
    have hci_eq : s₁₃.regs compIdxReg = s₇.regs compIdxReg :=
      hs₁₃_ci.trans (by wram_simp [s₁₂, hs₁₁_ci])
    simp only [y, Data.set_regs_self, ans, hof_eq, hci_eq]
    have hcond1 : s₅.regs oldFinReg = 1 ↔ ∃ u : Fin n, [u.val] ∈ s.startSet ∧ comp u = 0 := by
      rw [hs₅_iff]
      constructor
      · rintro ⟨i, hi, hci⟩
        have hlt := hsv_lt i hi
        refine ⟨⟨(slt2StartVerts s).getD i 0, hlt⟩, ?_, ?_⟩
        · rw [← mem_slt2StartVerts_iff]
          dsimp only
          rw [List.getD_eq_getElem _ 0 hi]
          exact List.getElem_mem hi
        · simp only [compNat, hlt, ↓reduceDIte] at hci
          exact hci
      · rintro ⟨u, huS, huC⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_slt2StartVerts_iff.mpr huS)
        refine ⟨i, hi, ?_⟩
        rw [List.getD_eq_getElem _ 0 hi, hget]
        simpa [compNat, u.isLt] using huC
    have hcond2 : s₇.regs compIdxReg = 1 ↔
        ∃ v : Fin n, [v.val] ∈ s.endSet ∧ comp v = comps.length - 1 := by
      rw [hs₇_iff]
      constructor
      · rintro ⟨i, hi, hci⟩
        have hlt := hev_lt i hi
        refine ⟨⟨(slt2EndVerts s).getD i 0, hlt⟩, ?_, ?_⟩
        · rw [← mem_slt2EndVerts_iff]
          dsimp only
          rw [List.getD_eq_getElem _ 0 hi]
          exact List.getElem_mem hi
        · simp only [compNat, hlt, ↓reduceDIte] at hci
          exact hci
      · rintro ⟨v, hvE, hvC⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (mem_slt2EndVerts_iff.mpr hvE)
        refine ⟨i, hi, ?_⟩
        rw [List.getD_eq_getElem _ 0 hi, hget]
        simpa [compNat, v.isLt] using hvC
    have hcond3 : s₁₃.regs pReg = 1 ↔
        ∀ j, j + 1 < comps.length →
          ∃ u v : Fin n, Edge (slt2Adj s) u v ∧ comp u = j ∧ comp v = j + 1 := by
      rw [hs₁₃_iff]
      constructor
      · intro hall j hj
        have hj_sub : j < comps.length - 1 := Nat.lt_sub_of_add_lt hj
        have hj_n : j < n := Nat.lt_of_lt_of_le hj_sub hL_le
        have h1 := hall j hj_sub
        obtain ⟨i, hi, hcu, hcv⟩ := (hs₁₁_viff j hj_n).mp h1
        obtain ⟨u, v, hu, hv, huv⟩ := hfe_pairs.1 i hi
        have hu_eq : edgeU i = u.val := by
          simp only [edgeU]; rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hu]
        have hv_eq : edgeV i = v.val := by
          simp only [edgeV]; rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hv]
        have hcomp_eq : ∀ x : Fin s.alphaSize, compNat x.val = comp x := fun x => by
          dsimp only [compNat]
          split_ifs with h
          · rfl
          · exact absurd x.isLt h
        rw [hu_eq, hcomp_eq u] at hcu
        rw [hv_eq, hcomp_eq v] at hcv
        exact ⟨u, v, huv, hcu, hcv⟩
      · intro hall j hj
        have hj_n : j < n := Nat.lt_of_lt_of_le hj hL_le
        have hj_add : j + 1 < comps.length := by
          have : 0 < comps.length := hCpos
          exact Nat.add_lt_of_lt_sub hj
        obtain ⟨u, v, huv, hcu, hcv⟩ := hall j hj_add
        obtain ⟨i, hi, hu, hv⟩ := hfe_pairs.2 u v huv
        have hcomp_eq : ∀ x : Fin s.alphaSize, compNat x.val = comp x := fun x => by
          dsimp only [compNat]
          split_ifs with h
          · rfl
          · exact absurd x.isLt h
        refine (hs₁₁_viff j hj_n).mpr ⟨i, hi, ?_, ?_⟩
        · have hu_eq : edgeU i = u.val := by
            simp only [edgeU]
            rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hu]
          rw [hu_eq, hcomp_eq u]; exact hcu
        · have hv_eq : edgeV i = v.val := by
            simp only [edgeV]
            rw [List.getD_eq_getElem _ 0 (by rw [length_slt2FlatEdges]; omega), hv]
          rw [hv_eq, hcomp_eq v]; exact hcv
    split_ifs with h
    · simp only [true_iff]
      exact ⟨hcond1.mp h.1, hcond2.mp h.2.1, hcond3.mp h.2.2⟩
    · simp only [false_iff]
      intro h3
      exact h ⟨hcond1.mpr h3.1, hcond2.mpr h3.2.1, hcond3.mpr h3.2.2⟩

/-- **Theorem 5.2 (`main.tex:366-382`)**: the pangram problem for `2-SLT` is decidable in
uniform linear time (`O(|Σ| + |S| + |I| + |E|)` instructions) on the standard-basis Word RAM. -/
theorem slt2Pangram_uniformLinearTime :
    UniformLinearTime .standard (SLTPangram 2) (fun _ => encodeSLT2WordRAM) slt2Size := by
  refine ⟨300, 6, by decide, 28, slt2PangramProgram, ?_, ?_⟩
  · intro s w hw _
    have hfit := fits_slt2WordBound_of_logWidth s hw
    obtain ⟨y, ⟨steps, hsteps, hexec⟩, hy_le, hy_iff⟩ := slt2PangramCode_spec s hfit
    exact ⟨y.regs outReg, steps + 1, hexec.executes outReg, by dsimp only; omega, hy_le, hy_iff⟩
  · exact InputAdmissible.of_width (fun s => logWidth 6 (slt2Size s))
      (fun _ => le_rfl)
      (fun s => inputFits_encodeSLT2WordRAM s (fits_slt2WordBound_of_logWidth s le_rfl))

/-! ### Multi-Tape Turing-Machine Corollary (`SLTPangram 2 ∈ P encSLT`) -/

private theorem computableInPolyTime_slt2StartVerts :
    ComputableInPolyTime slt2StartVerts encSLT (encList encNat) := by
  let encP := encPair encUnary (encList encNat)
  have hlen1 : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.2.length = 1))
      encP encBool :=
    decide_eq' ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _)) (const 1)
  have hhd : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 0) 0
  have hlt : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.2.getD 0 0 < p.1))
      encP encBool :=
    binary_lt' hhd (unary_to_binary.comp (fst _ _))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        match p.2 with
        | [x] => if decide (x < p.1) then [x] else []
        | _ => []) encP (encList encNat) :=
    (ComputableInPolyTime.ite' (bool_and' hlen1 hlt)
      ((cons encNat).comp (hhd.prod (const []))) (const [])).of_enc_eq fun p =>
        congrArg (encList encNat) (by
          rcases p with ⟨a, w⟩
          cases w with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | nil => simp
            | cons _ _ => rfl)
  exact (flatMapWith hstep computableInPolyTime_slt_alphaSize
    computableInPolyTime_slt_startSet).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_slt2EndVerts :
    ComputableInPolyTime slt2EndVerts encSLT (encList encNat) := by
  let encP := encPair encUnary (encList encNat)
  have hlen1 : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.2.length = 1))
      encP encBool :=
    decide_eq' ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _)) (const 1)
  have hhd : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 0) 0
  have hlt : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.2.getD 0 0 < p.1))
      encP encBool :=
    binary_lt' hhd (unary_to_binary.comp (fst _ _))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        match p.2 with
        | [x] => if decide (x < p.1) then [x] else []
        | _ => []) encP (encList encNat) :=
    (ComputableInPolyTime.ite' (bool_and' hlen1 hlt)
      ((cons encNat).comp (hhd.prod (const []))) (const [])).of_enc_eq fun p =>
        congrArg (encList encNat) (by
          rcases p with ⟨a, w⟩
          cases w with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | nil => simp
            | cons _ _ => rfl)
  exact (flatMapWith hstep computableInPolyTime_slt_alphaSize
    computableInPolyTime_slt_endSet).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_slt2AdjRaw :
    ComputableInPolyTime (fun p : SLTInstance × ℕ => slt2AdjRaw p.1 p.2)
      (encPair encSLT encUnary) (encList encNat) := by
  let encP := encPair (encPair encUnary encUnary) (encList encNat)
  have hlen2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => decide (p.2.length = 2))
      encP encBool :=
    decide_eq' ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _)) (const 2)
  have h0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 0) 0
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 1 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 1) 0
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        decide (p.2.length = 2) &&
          (decide (p.2.getD 0 0 = p.1.2) && decide (p.2.getD 1 0 < p.1.1)))
      encP encBool :=
    bool_and' hlen2
      (bool_and' (decide_eq' h0 (unary_to_binary.comp (fst _ _).snd'))
        (binary_lt' h1 (unary_to_binary.comp (fst _ _).fst')))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        match p.2 with
        | [x, y] => if decide (x = p.1.2) && decide (y < p.1.1) then [y] else []
        | _ => []) encP (encList encNat) :=
    (ComputableInPolyTime.ite' hcond
      ((cons encNat).comp (h1.prod (const []))) (const [])).of_enc_eq fun p =>
        congrArg (encList encNat) (by
          rcases p with ⟨⟨a, u⟩, f⟩
          cases f with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | nil => rfl
            | cons y rest' =>
              cases rest' with
              | nil => simp
              | cons _ _ => rfl)
  exact (flatMapWith hstep
    ((computableInPolyTime_slt_alphaSize.comp (fst encSLT encUnary)).prod (snd encSLT encUnary))
    (computableInPolyTime_slt_interiorSet.comp (fst encSLT encUnary))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_encodeSLT2WordRAM :
    ComputableInPolyTime encodeSLT2WordRAM encSLT (encList encNat) := by
  have hn : ComputableInPolyTime SLTInstance.alphaSize encSLT encUnary :=
    computableInPolyTime_slt_alphaSize
  have hsv := computableInPolyTime_slt2StartVerts
  have hev := computableInPolyTime_slt2EndVerts
  have hslen : ComputableInPolyTime (fun s : SLTInstance => (slt2StartVerts s).length)
      encSLT encNat :=
    unary_to_binary.comp ((length (enc := encNat) (encL := encList encNat)).comp hsv)
  have helen : ComputableInPolyTime (fun s : SLTInstance => (slt2EndVerts s).length)
      encSLT encNat :=
    unary_to_binary.comp ((length (enc := encNat) (encL := encList encNat)).comp hev)
  have hdeg : ComputableInPolyTime (fun p : SLTInstance × ℕ => (slt2AdjRaw p.1 p.2).length)
      (encPair encSLT encUnary) encNat :=
    unary_to_binary.comp
      ((length (enc := encNat) (encL := encList encNat)).comp computableInPolyTime_slt2AdjRaw)
  have hoff_at : ComputableInPolyTime
      (fun p : SLTInstance × ℕ => ((List.range p.2).map fun u => (slt2AdjRaw p.1 u).length).sum)
      (encPair encSLT encUnary) encNat := by
    have hdegs : ComputableInPolyTime
        (fun p : SLTInstance × ℕ => (List.range p.2).map fun u => (slt2AdjRaw p.1 u).length)
        (encPair encSLT encUnary) (encList encNat) :=
      mapWith hdeg (fst _ _) (ComputableInPolyTime.range.comp (snd _ _))
    exact binary_sum.comp hdegs
  have hoff_eq : ∀ (s : SLTInstance) (k : ℕ) (hk : k ≤ s.alphaSize),
      ((List.range k).map fun u => (slt2AdjRaw s u).length).sum = csrOffset (slt2Adj s) k := by
    intro s k hk
    simp only [csrOffset]
    congr 1
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi1 hi2
      have hi_lt : i < s.alphaSize := by simp at hi1; omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_finRange]
      have := slt2AdjRaw_eq_map s ⟨i, hi_lt⟩
      simpa using congrArg List.length this
  have hoffs : ComputableInPolyTime
      (fun s : SLTInstance => (List.range (s.alphaSize + 1)).map (csrOffset (slt2Adj s)))
      encSLT (encList encNat) := by
    have h1 : ComputableInPolyTime
        (fun s : SLTInstance =>
          (List.range (s.alphaSize + 1)).map fun k =>
            ((List.range k).map fun u => (slt2AdjRaw s u).length).sum)
        encSLT (encList encNat) :=
      mapWith hoff_at id' (ComputableInPolyTime.range.comp (unary_add' hn (const 1)))
    refine h1.of_enc_eq fun s => congrArg (encList encNat) (List.map_congr_left fun k hk => ?_)
    exact (hoff_eq s k (by simp at hk; omega)).symm
  have hm : ComputableInPolyTime (fun s : SLTInstance => csrOffset (slt2Adj s) s.alphaSize)
      encSLT encNat :=
    (hoff_at.comp (id'.prod hn)).of_enc_eq fun s =>
      congrArg encNat (hoff_eq s s.alphaSize le_rfl).symm
  have harcs : ComputableInPolyTime
      (fun s : SLTInstance =>
        (List.finRange s.alphaSize).flatMap fun u => (slt2Adj s u).map Fin.val)
      encSLT (encList encNat) := by
    have h1 : ComputableInPolyTime
        (fun s : SLTInstance => (List.range s.alphaSize).flatMap fun u => slt2AdjRaw s u)
        encSLT (encList encNat) :=
      flatMapWith computableInPolyTime_slt2AdjRaw id' (ComputableInPolyTime.range.comp hn)
    refine h1.of_enc_eq fun s => congrArg (encList encNat) ?_
    have hr : List.range s.alphaSize = (List.finRange s.alphaSize).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hr, List.flatMap_map]
    congr 1; funext u; exact (slt2AdjRaw_eq_map s u).symm
  have hflat : ComputableInPolyTime slt2FlatEdges encSLT (encList encNat) := by
    have hpair : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1, p.2])
        (encPair encNat encNat) (encList encNat) :=
      (cons encNat).comp ((fst encNat encNat).prod
        ((cons encNat).comp ((snd encNat encNat).prod (const []))))
    have hinner := flatMapWith hpair (unary_to_binary.comp (snd encSLT encUnary))
      computableInPolyTime_slt2AdjRaw
    have h1 : ComputableInPolyTime
        (fun s : SLTInstance =>
          (List.range s.alphaSize).flatMap fun u =>
            (slt2AdjRaw s u).flatMap fun v => [u, v])
        encSLT (encList encNat) :=
      (flatMapWith hinner (id' (encIn := encSLT))
        (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
    refine h1.of_enc_eq fun s => congrArg (encList encNat) (slt2FlatEdges_eq_range_flatMap s)
  exact ((cons encNat).comp ((unary_to_binary.comp hn).prod
    ((cons encNat).comp (hm.prod
      ((cons encNat).comp (hslen.prod
        ((cons encNat).comp (helen.prod
          ((listAppend encNat).comp
            (((listAppend encNat).comp
              (((listAppend encNat).comp
                (((listAppend encNat).comp (hsv.prod hev)).prod hflat)).prod hoffs)).prod
              harcs)))))))))).of_enc_eq fun _ => rfl

/-- **Theorem 5.2 / Table 1 corollary (`main.tex:366, 535`)**: `SLTPangram 2 ∈ P encSLT`. -/
theorem slt2Pangram_mem_P :
    SLTPangram 2 ∈ P encSLT := by
  classical
  obtain ⟨c, k, _, r, p, hp, _⟩ := slt2Pangram_uniformLinearTime
  have hsize : PolyBounded (fun s : SLTInstance => (encSLT s).length) slt2Size := by
    have hcomp : ComputableInPolyTime slt2Size encSLT encUnary :=
      unary_add'
        (unary_add'
          (unary_add' computableInPolyTime_slt_alphaSize
            ((length (enc := encList encNat) (encL := encList (encList encNat))).comp
              computableInPolyTime_slt_startSet))
          ((length (enc := encList encNat) (encL := encList (encList encNat))).comp
            computableInPolyTime_slt_interiorSet))
        ((length (enc := encList encNat) (encL := encList (encList encNat))).comp
          computableInPolyTime_slt_endSet)
    exact hcomp.polyBounded
  have hcomp_ind : ComputableInPolyTime
      (fun s : SLTInstance => if s ∈ SLTPangram 2 then 1 else 0) encSLT encNat :=
    hp.computesInTime.turingComputableInPolyTime checkedOp_polyTime (T := fun n => c * (n + 1))
      (Cslib.polynomiallyBounded_iff_le.2 ⟨c, 1, fun n => by simp⟩)
      hsize computableInPolyTime_encodeSLT2WordRAM
  refine ⟨fun s => decide ((if s ∈ SLTPangram 2 then (1 : ℕ) else 0) = 1),
    decide_eq' hcomp_ind (const 1), fun s => by dsimp only; split_ifs <;> simp [*]⟩

end Papers.arxiv_1512_08168
