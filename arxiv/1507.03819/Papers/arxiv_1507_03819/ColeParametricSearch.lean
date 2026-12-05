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

public import Papers.arxiv_1507_03819.ColeDrain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cole (1987) Weighted-Median Parametric Search

This module completes Cole's (1987) Theorem 1 (`coleNetParametricTimeM`, `coleSortParametricTimeM`)
built on `ColeDrain` and `SeiferasSort`:
- Every weighted-median round (`coleRound`) shrinks `Ψ = Φ + W_roots` by `8 * Ψ' ≤ 7 * Ψ`.
- After `11 * (D + Nat.clog 2 (N + 1) + 2)` rounds, all wires reach depth `D`.
- A final `binarySearchListTimeM` pass on the `≤ 2 * N` adjacent sorted-pair roots establishes
  all-pairs `OrderConstantOn eval a b lo' hi'` for every `a, b ∈ xs` in
  `O((k + T_dec) * (Nat.clog 2 k + 1))` `TimeM ℕ` time.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ## Single weighted-median round and iterated Cole simulation -/

/-- One Cole (1987) weighted-median round: finds the `4^(D - lvl)`-weighted median of all active
roots, queries `dec`, filters active roots, and drains newly zero-root gates. -/
private noncomputable def coleRound {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool)
    (st : ColeState N α) : TimeM ℕ (ColeState N α) :=
  if st.active.isEmpty then
    return st
  else do
    TimeM.tick (2 * st.active.length + 1)
    let wts : List WeightedVal :=
      st.active.flatMap fun c => c.roots.map fun r => ⟨r, 4 ^ (net.length - c.lvl)⟩
    let mw := weightedMedianTimeM wts
    TimeM.tick mw.time
    let m := mw.ret
    let dm := dec m
    TimeM.tick dm.time
    let b := dm.ret
    TimeM.tick 1
    let lo' := if b then st.lo else m
    let hi' := if b then m else st.hi
    TimeM.tick (2 * st.active.length + 1)
    let updated := st.active.map fun c =>
      ⟨c.lvl, c.u, c.v, c.roots.filter fun r => decide (lo' < r ∧ r < hi')⟩
    let ready := updated.filter fun c => c.roots.isEmpty
    let pending := updated.filter fun c => !c.roots.isEmpty
    drainLoop net eval roots lo' hi' st.wireVal st.wireLvl ready pending

private theorem coleRound_spec {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (hvalid : NetValid net) (x₀ : Fin N → α) (eval : α → ℝ → ℝ) (roots : α → α → List ℝ)
    (dec : ℝ → TimeM ℕ Bool) (T_dec : ℕ) (lo₀ hi₀ : ℝ)
    (hroots_len : ∀ a b, (roots a b).length ≤ 2)
    (hroots_const : ∀ a b l r, lo₀ ≤ l → l < r → r ≤ hi₀ →
      (∀ x ∈ roots a b, ¬(l < x ∧ x < r)) → OrderConstantOn eval a b l r)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec)
    (st : ColeState N α) (hinv : ColeInv net x₀ eval roots dec lo₀ hi₀ st)
    (hpos : ∀ c ∈ st.active, 1 ≤ c.roots.length) :
    let res := coleRound net eval roots dec st
    ColeInv net x₀ eval roots dec lo₀ hi₀ res.ret ∧
    (∀ c ∈ res.ret.active, 1 ≤ c.roots.length) ∧
    8 * colePot net.length res.ret ≤ 7 * colePot net.length st ∧
    remWires net.length res.ret ≤ remWires net.length st ∧
    res.time ≤ 405 * N + T_dec + 3 +
      2 * (remWires net.length st - remWires net.length res.ret) := by
  dsimp only
  unfold coleRound
  by_cases hemp : st.active.isEmpty = true
  · rw [ite_eq_left hemp, ret_pure, time_pure]
    have hnil : st.active = [] := List.isEmpty_iff.mp hemp
    have hr0 : rootPot net.length st = 0 := by simp [rootPot_eq, hnil]
    have hc0 : colePot net.length st = 0 := by
      have := colePot_le_four_mul_rootPot hvalid hinv hpos; omega
    exact ⟨hinv, hpos, by omega, le_rfl, Nat.zero_le _⟩
  · rw [ite_eq_right hemp]
    simp only [ret_bind, time_bind, time_tick]
    set D := net.length
    set wts : List WeightedVal :=
      st.active.flatMap fun c => c.roots.map fun r => ⟨r, 4 ^ (D - c.lvl)⟩
    have hwts_tot : totalWeight wts = rootPot D st := by
      dsimp only [wts]; rw [rootPot_eq]
      induction st.active with
      | nil => simp [totalWeight_nil]
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons, totalWeight_append, ih]
        congr 1
        induction c.roots with
        | nil => simp [totalWeight_nil]
        | cons r rs ihr =>
          simp only [List.map_cons, totalWeight_cons, ihr, List.length_cons]
          ring
    have hwts_len : wts.length ≤ 2 * st.active.length := by
      have haux : ∀ L : List (ActiveGate N), (∀ c ∈ L, c.roots.length ≤ 2) →
          (L.flatMap fun c => c.roots.map fun r =>
            (⟨r, 4 ^ (D - c.lvl)⟩ : WeightedVal)).length ≤ 2 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          have hc := hL c List.mem_cons_self
          have ih' := ih fun g hg => hL g (List.mem_cons_of_mem c hg)
          omega
      exact haux st.active fun c hc => (hinv.active_valid c hc).2.2.2.2.1
    have h2act_le_N : 2 * st.active.length ≤ N := (active_wires_nodup_and_sum hvalid hinv).2.1
    have hW_pos : 0 < totalWeight wts := by
      rw [hwts_tot]
      cases hact : st.active with
      | nil => simp [hact] at hemp
      | cons c cs =>
        have hc := hpos c (by simp [hact])
        simp only [rootPot_eq, hact, List.map_cons, List.sum_cons]
        have hpos_mul : 0 < c.roots.length * 4 ^ (D - c.lvl) :=
          Nat.mul_pos hc (by positivity)
        omega
    obtain ⟨hm_lt, hm_gt, hm_time⟩ := weightedMedianTimeM_spec wts hW_pos
    set m := (weightedMedianTimeM wts).ret
    have hm_bounds : st.lo < m ∧ m < st.hi := by
      have hall_in : ∀ p ∈ wts, st.lo < p.val ∧ p.val < st.hi := by
        intro p hp
        rw [List.mem_flatMap] at hp; obtain ⟨c, hc, hp'⟩ := hp
        rw [List.mem_map] at hp'; obtain ⟨r, hr, rfl⟩ := hp'
        exact (hinv.active_valid c hc).2.2.2.2.2.1 r hr
      constructor
      · by_contra hle; push Not at hle
        have hgt_all : wGt wts m = totalWeight wts :=
          wGt_eq_totalWeight_of_forall_gt fun p hp => lt_of_le_of_lt hle (hall_in p hp).1
        omega
      · by_contra hge; push Not at hge
        have hlt_all : wLt wts m = totalWeight wts :=
          wLt_eq_totalWeight_of_forall_lt fun p hp => lt_of_lt_of_le (hall_in p hp).2 hge
        omega
    set b := (dec m).ret
    set lo' := if b then st.lo else m
    set hi' := if b then m else st.hi
    set updated : List (ActiveGate N) := st.active.map fun c =>
      ⟨c.lvl, c.u, c.v, c.roots.filter fun r => decide (lo' < r ∧ r < hi')⟩
    set ready := updated.filter fun c => c.roots.isEmpty
    set pending := updated.filter fun c => !c.roots.isEmpty
    have hperm_rp : (ready ++ pending).Perm updated := by
      have haux : ∀ (L : List (ActiveGate N)) (p : ActiveGate N → Bool),
          (L.filter p ++ L.filter (fun x => !p x)).Perm L := by
        intro L p
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons]
          cases hp : p x
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact (List.perm_middle (l₁ := xs.filter p) (l₂ := xs.filter fun x => !p x)
              (a := x)).trans
              (List.Perm.cons x ih)
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
            exact List.Perm.cons x ih
      exact haux updated fun c => c.roots.isEmpty
    -- Root-potential shrinks by at least half!
    have hroot_half : 2 * rootPot D ⟨lo', hi', st.wireVal, st.wireLvl, ready ++ pending⟩ ≤
        rootPot D st := by
      have hrp_eq : rootPot D ⟨lo', hi', st.wireVal, st.wireLvl, ready ++ pending⟩ =
          totalWeight (wts.filter fun p => decide (lo' < p.val ∧ p.val < hi')) := by
        rw [rootPot_eq]; dsimp only
        rw [(hperm_rp.map _).sum_eq]
        dsimp only [updated, wts]
        induction st.active with
        | nil => simp [totalWeight_nil]
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
            totalWeight_append, ih]
          congr 1
          induction c.roots with
          | nil => simp [totalWeight_nil]
          | cons r rs ihr =>
            simp only [List.filter_cons, List.map_cons]
            by_cases hr : lo' < r ∧ r < hi'
            · simp only [hr, and_self, decide_true, ↓reduceIte, List.length_cons, totalWeight_cons]
              rw [← ihr]; ring
            · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihr
      rw [hrp_eq, ← hwts_tot]
      cases hb : b
      · have hle : totalWeight (wts.filter fun p => decide (lo' < p.val ∧ p.val < hi')) ≤
            wGt wts m :=
          totalWeight_filter_le_wGt wts m _ fun p _ hp => by
            have := of_decide_eq_true hp
            simp only [lo', hi', hb, Bool.false_eq_true, ↓reduceIte] at this
            exact this.1
        omega
      · have hle : totalWeight (wts.filter fun p => decide (lo' < p.val ∧ p.val < hi')) ≤
            wLt wts m :=
          totalWeight_filter_le_wLt wts m _ fun p _ hp => by
            have := of_decide_eq_true hp
            simp only [lo', hi', hb, ↓reduceIte] at this
            exact this.2
        omega
    -- Verify `ColeInv` on the pre-drain state `st_mid`
    set st_mid : ColeState N α := ⟨lo', hi', st.wireVal, st.wireLvl, ready ++ pending⟩
    have hinv_mid : ColeInv net x₀ eval roots dec lo₀ hi₀ st_mid := by
      have hlo_ge' : st.lo ≤ lo' := by dsimp only [lo']; split_ifs <;> linarith
      have hhi_le' : hi' ≤ st.hi := by dsimp only [hi']; split_ifs <;> linarith
      have hlt' : lo' < hi' := by dsimp only [lo', hi']; split_ifs <;> linarith
      have hdec_lo' : (dec lo').ret = false := by
        dsimp only [lo']; cases hb : b
        · simp [Bool.eq_false_iff.mpr (by simpa [b] using hb)]
        · simpa using hinv.dec_lo
      have hdec_hi' : (dec hi').ret = true := by
        dsimp only [hi']; cases hb : b
        · simpa using hinv.dec_hi
        · simpa [b] using hb
      refine ⟨hinv.lo_ge.trans hlo_ge', hlt', hhi_le'.trans hinv.hi_le, hdec_lo', hdec_hi',
        hinv.lvl_le, hinv.non_idle, hinv.partner_sync, ?_, hinv.perm_val, ?_, ?_, ?_⟩
      · intro ε hε1 hε2 w
        exact hinv.sim_eq ε (lt_of_le_of_lt hlo_ge' hε1) (lt_of_lt_of_le hε2 hhi_le') w
      · intro c hc
        have hc' := hperm_rp.mem_iff.mp hc
        rw [List.mem_map] at hc'; obtain ⟨c₀, hc₀, rfl⟩ := hc'
        obtain ⟨hl, hm, h1, h2, hlen_r, _, hcov⟩ := hinv.active_valid c₀ hc₀
        refine ⟨hl, hm, h1, h2, (List.length_filter_le _ _).trans hlen_r, ?_, ?_⟩
        · intro r hr; exact of_decide_eq_true (List.mem_filter.mp hr).2
        · intro r hr hr1 hr2
          exact List.mem_filter.mpr
            ⟨hcov r hr (lt_of_le_of_lt hlo_ge' hr1) (lt_of_lt_of_le hr2 hhi_le'),
             decide_eq_true ⟨hr1, hr2⟩⟩
      · rw [(hperm_rp.map ActiveGate.u).nodup_iff]
        have heq_u : updated.map ActiveGate.u = st.active.map ActiveGate.u := by
          simp [updated, List.map_map, Function.comp_def]
        rw [heq_u]; exact hinv.active_nodup
      · intro l hl u v huv hlu hlv
        obtain ⟨c₀, hc₀, hcl, hcu, hcv⟩ := hinv.active_complete l hl u v huv hlu hlv
        exact ⟨⟨c₀.lvl, c₀.u, c₀.v, c₀.roots.filter fun r => decide (lo' < r ∧ r < hi')⟩,
          hperm_rp.mem_iff.mpr (List.mem_map_of_mem hc₀), hcl, hcu, hcv⟩
    have hready_nil : ∀ c ∈ ready, c.roots = [] := fun c hc =>
      List.isEmpty_iff.mp (List.mem_filter.mp hc).2
    have hpend_pos : ∀ c ∈ pending, 1 ≤ c.roots.length := fun c hc => by
      have hne := (List.mem_filter.mp hc).2
      cases hr : c.roots with
      | nil => simp [hr] at hne
      | cons _ _ => simp
    obtain ⟨r_inv, _, _, r_pos, r_pot, r_rem, r_time⟩ :=
      drainLoop_spec net hvalid x₀ eval roots dec lo₀ hi₀ hroots_len hroots_const
        (remWires D st) lo' hi' st.wireVal st.wireLvl ready pending
        (by rw [remWires_eq, remWires_eq]) hinv_mid hready_nil hpend_pos
    have hcole_le4 := colePot_le_four_mul_rootPot hvalid hinv hpos
    have hpot_step : 8 * colePot D st_mid ≤ 7 * colePot D st := by
      have hwire_eq : wirePot D st_mid = wirePot D st := by rw [wirePot_eq, wirePot_eq]
      rw [colePot_eq] at hcole_le4
      rw [colePot_eq, colePot_eq]
      dsimp only [D] at hwire_eq hroot_half ⊢
      omega
    have hdt := hdec_time m
    dsimp only [D, st_mid] at hpot_step r_pot r_rem r_time ⊢
    refine ⟨r_inv, r_pos, by omega, r_rem, ?_⟩
    omega

/-- Run `k` rounds of Cole's weighted-median simulation. -/
private noncomputable def coleLoop {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool) :
    ℕ → ColeState N α → TimeM ℕ (ColeState N α)
  | 0, st => return st
  | k + 1, st => do
    let st' ← coleRound net eval roots dec st
    coleLoop net eval roots dec k st'

private theorem coleLoop_spec {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (hvalid : NetValid net) (x₀ : Fin N → α) (eval : α → ℝ → ℝ) (roots : α → α → List ℝ)
    (dec : ℝ → TimeM ℕ Bool) (T_dec : ℕ) (lo₀ hi₀ : ℝ)
    (hroots_len : ∀ a b, (roots a b).length ≤ 2)
    (hroots_const : ∀ a b l r, lo₀ ≤ l → l < r → r ≤ hi₀ →
      (∀ x ∈ roots a b, ¬(l < x ∧ x < r)) → OrderConstantOn eval a b l r)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec) :
    ∀ (k : ℕ) (st : ColeState N α),
      ColeInv net x₀ eval roots dec lo₀ hi₀ st →
      (∀ c ∈ st.active, 1 ≤ c.roots.length) →
      let res := coleLoop net eval roots dec k st
      ColeInv net x₀ eval roots dec lo₀ hi₀ res.ret ∧
      (∀ c ∈ res.ret.active, 1 ≤ c.roots.length) ∧
      8 ^ k * colePot net.length res.ret ≤ 7 ^ k * colePot net.length st ∧
      remWires net.length res.ret ≤ remWires net.length st ∧
      res.time ≤ k * (405 * N + T_dec + 3) +
        2 * (remWires net.length st - remWires net.length res.ret) := by
  intro k
  induction k with
  | zero =>
    intro st hinv hpos
    dsimp only; unfold coleLoop; rw [ret_pure, time_pure]
    exact ⟨hinv, hpos, by simp, le_rfl, Nat.zero_le _⟩
  | succ k ih =>
    intro st hinv hpos
    dsimp only; unfold coleLoop; simp only [ret_bind, time_bind]
    obtain ⟨hinv1, hpos1, hpot1, hrem1, htime1⟩ :=
      coleRound_spec net hvalid x₀ eval roots dec T_dec lo₀ hi₀ hroots_len hroots_const
        hdec_time st hinv hpos
    obtain ⟨hinv2, hpos2, hpot2, hrem2, htime2⟩ :=
      ih (coleRound net eval roots dec st).ret hinv1 hpos1
    refine ⟨hinv2, hpos2, ?_, hrem2.trans hrem1, ?_⟩
    · calc 8 ^ (k + 1) * colePot net.length (coleLoop net eval roots dec k
              (coleRound net eval roots dec st).ret).ret
          = 8 * (8 ^ k * colePot net.length (coleLoop net eval roots dec k
              (coleRound net eval roots dec st).ret).ret) := by rw [pow_succ]; ring
        _ ≤ 8 * (7 ^ k * colePot net.length (coleRound net eval roots dec st).ret) :=
            Nat.mul_le_mul_left 8 hpot2
        _ = 7 ^ k * (8 * colePot net.length (coleRound net eval roots dec st).ret) := by ring
        _ ≤ 7 ^ k * (7 * colePot net.length st) := Nat.mul_le_mul_left (7 ^ k) hpot1
        _ = 7 ^ (k + 1) * colePot net.length st := by rw [pow_succ]; ring
    · have : (k + 1) * (405 * N + T_dec + 3) =
          k * (405 * N + T_dec + 3) + (405 * N + T_dec + 3) := by ring
      omega

private theorem pow_four_mul_seven_le_eight (m : ℕ) :
    4 ^ m * 7 ^ (11 * m) ≤ 8 ^ (11 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbase : 4 * 7 ^ 11 ≤ 8 ^ 11 := by decide
    have h1 : 4 ^ (m + 1) * 7 ^ (11 * (m + 1)) = (4 ^ m * 7 ^ (11 * m)) * (4 * 7 ^ 11) := by
      rw [pow_succ, show 11 * (m + 1) = 11 * m + 11 by omega, pow_add]; ring
    have h2 : 8 ^ (11 * (m + 1)) = 8 ^ (11 * m) * 8 ^ 11 := by
      rw [show 11 * (m + 1) = 11 * m + 11 by omega, pow_add]
    rw [h1, h2]
    exact Nat.mul_le_mul ih hbase

/-! ## Full network parametric simulation (`coleNetParametricTimeM`) -/

/-- Simulate an arbitrary valid comparator network `net` parametrically over `(lo₀, hi₀)` in
`O((N + T_dec) * (D + log(N + 1)))` `TimeM ℕ` time. -/
noncomputable def coleNetParametricTimeM {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (x₀ : Fin N → α) (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool)
    (lo₀ hi₀ : ℝ) : TimeM ℕ (ℝ × ℝ × (Fin N → α)) := do
  TimeM.tick (N * net.length + N + 1)
  let wireLvl₀ : Fin N → ℕ := fun w => nextActiveLvl net w 0
  let initGates : List (ActiveGate N) :=
    (List.finRange N).filterMap fun w =>
      let l := wireLvl₀ w
      if h : l < net.length then
        match gateOfLayer net[l] w with
        | some (v, true) =>
          if wireLvl₀ v = l then some (makeGate roots lo₀ hi₀ x₀ l w v) else none
        | _ => none
      else none
  let ready₀ := initGates.filter fun c => c.roots.isEmpty
  let pending₀ := initGates.filter fun c => !c.roots.isEmpty
  let st₀ ← drainLoop net eval roots lo₀ hi₀ x₀ wireLvl₀ ready₀ pending₀
  let rounds := 11 * (net.length + Nat.clog 2 (N + 1) + 2)
  let stEnd ← coleLoop net eval roots dec rounds st₀
  return (stEnd.lo, stEnd.hi, stEnd.wireVal)

theorem coleNetParametricTimeM_spec {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (hvalid : NetValid net) (x₀ : Fin N → α) (eval : α → ℝ → ℝ) (roots : α → α → List ℝ)
    (dec : ℝ → TimeM ℕ Bool) (T_dec : ℕ) (lo₀ hi₀ : ℝ)
    (hlt : lo₀ < hi₀) (hlo : (dec lo₀).ret = false) (hhi : (dec hi₀).ret = true)
    (hroots_len : ∀ a b, (roots a b).length ≤ 2)
    (hroots_const : ∀ a b l r, lo₀ ≤ l → l < r → r ≤ hi₀ →
      (∀ x ∈ roots a b, ¬(l < x ∧ x < r)) → OrderConstantOn eval a b l r)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec) :
    let res := coleNetParametricTimeM net x₀ eval roots dec lo₀ hi₀
    let lo' := res.ret.1
    let hi' := res.ret.2.1
    let y := res.ret.2.2
    lo₀ ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi₀ ∧
    (dec lo').ret = false ∧ (dec hi').ret = true ∧
    (∃ σ : Equiv.Perm (Fin N), y = x₀ ∘ σ) ∧
    (∀ ε, lo' < ε → ε < hi' → ∀ w, eval (y w) ε = applyNet net (fun j => eval (x₀ j) ε) w) ∧
    res.time ≤ 3 * N * net.length + N + 1 +
      11 * (net.length + Nat.clog 2 (N + 1) + 2) * (405 * N + T_dec + 3) := by
  dsimp only
  unfold coleNetParametricTimeM
  simp only [ret_bind, time_bind, time_tick, ret_pure, time_pure, add_zero]
  set D := net.length
  set wireLvl₀ : Fin N → ℕ := fun w => nextActiveLvl net w 0
  set initGates : List (ActiveGate N) :=
    (List.finRange N).filterMap fun w =>
      let l := wireLvl₀ w
      if h : l < D then
        match gateOfLayer net[l] w with
        | some (v, true) =>
          if wireLvl₀ v = l then some (makeGate roots lo₀ hi₀ x₀ l w v) else none
        | _ => none
      else none
  set ready₀ := initGates.filter fun c => c.roots.isEmpty
  set pending₀ := initGates.filter fun c => !c.roots.isEmpty
  have hperm₀ : (ready₀ ++ pending₀).Perm initGates := by
    have haux : ∀ (L : List (ActiveGate N)) (p : ActiveGate N → Bool),
        (L.filter p ++ L.filter (fun x => !p x)).Perm L := by
      intro L p
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact (List.perm_middle (l₁ := xs.filter p) (l₂ := xs.filter fun x => !p x)
            (a := x)).trans
            (List.Perm.cons x ih)
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
          exact List.Perm.cons x ih
    exact haux initGates fun c => c.roots.isEmpty
  have hvalid' := (netValid_iff net).mp hvalid
  have hinv_init : ColeInv net x₀ eval roots dec lo₀ hi₀
      ⟨lo₀, hi₀, x₀, wireLvl₀, ready₀ ++ pending₀⟩ := by
    refine ⟨le_rfl, hlt, le_rfl, hlo, hhi, ?_, ?_, ?_, ?_, ⟨Equiv.refl _, rfl⟩, ?_, ?_, ?_⟩
    · intro w; exact (nextActiveLvl_bounds net w 0 (Nat.zero_le _)).2
    · intro w hw; exact nextActiveLvl_active net w 0 hw
    · intro l hl u v huv
      have hnot : ∀ w, (w = u ∨ w = v) → ¬l < wireLvl₀ w := by
        intro w hw hltw
        have hnone := nextActiveLvl_none_between net w 0 l hl (Nat.zero_le _) hltw
        have hnot_mem := (gateOfLayer_eq_none_iff net[l] w).mp hnone
        rcases hw with rfl | rfl
        · exact (hnot_mem (w, v) huv).1 rfl
        · exact (hnot_mem (u, w) huv).2 rfl
      exact ⟨fun h => absurd h (hnot u (Or.inl rfl)), fun h => absurd h (hnot v (Or.inr rfl))⟩
    · intro ε _ _ w
      rw [applyNet_take_eq_of_idle net _ w 0 (wireLvl₀ w) (Nat.zero_le _)
        (nextActiveLvl_bounds net w 0 (Nat.zero_le _)).2
        (fun k hk _ hk2 => nextActiveLvl_none_between net w 0 k hk (Nat.zero_le _) hk2),
        List.take_zero, applyNet_nil]
    · intro c hc
      have hc' := hperm₀.mem_iff.mp hc
      rw [List.mem_filterMap] at hc'
      obtain ⟨w, _, hmap⟩ := hc'
      by_cases hl : wireLvl₀ w < D
      · rw [dite_eq_left hl] at hmap
        cases hg : gateOfLayer net[wireLvl₀ w] w with
        | none => rw [hg] at hmap; cases hmap
        | some pair =>
          obtain ⟨v, isMin⟩ := pair
          rw [hg] at hmap
          cases isMin
          · dsimp only at hmap; cases hmap
          · dsimp only at hmap
            by_cases hv : wireLvl₀ v = wireLvl₀ w
            · rw [ite_eq_left hv] at hmap
              injection hmap with hc_eq; subst hc_eq
              have hm := (gateOfLayer_eq_some_true_iff
                (hvalid' net[wireLvl₀ w] (List.getElem_mem hl)) w v).mp hg
              rw [makeGate_eq]
              refine ⟨hl, hm, rfl, hv, (List.length_filter_le _ _).trans (hroots_len _ _), ?_, ?_⟩
              · intro r hr; exact of_decide_eq_true (List.mem_filter.mp hr).2
              · intro r hr hr1 hr2; exact List.mem_filter.mpr ⟨hr, decide_eq_true ⟨hr1, hr2⟩⟩
            · rw [ite_eq_right hv] at hmap; cases hmap
      · rw [dite_eq_right hl] at hmap; cases hmap
    · rw [(hperm₀.map ActiveGate.u).nodup_iff]
      have hsub : (initGates.map ActiveGate.u).Sublist (List.finRange N) := by
        have haux : ∀ (L : List (Fin N)) (f : Fin N → Option (ActiveGate N)),
            (∀ w g, f w = some g → g.u = w) → ((L.filterMap f).map ActiveGate.u).Sublist L := by
          intro L f hf
          induction L with
          | nil => simp
          | cons a as ih =>
            rw [List.filterMap_cons]
            cases hfa : f a with
            | none => exact List.Sublist.cons a ih
            | some g =>
              simp only [List.map_cons, hf a g hfa]
              exact List.Sublist.cons_cons a ih
        refine haux (List.finRange N) _ fun w g hg => ?_
        by_cases hl : wireLvl₀ w < D
        · rw [dite_eq_left hl] at hg
          cases hgt : gateOfLayer net[wireLvl₀ w] w with
          | none => rw [hgt] at hg; cases hg
          | some pair =>
            obtain ⟨v, isMin⟩ := pair
            rw [hgt] at hg
            cases isMin
            · dsimp only at hg; cases hg
            · dsimp only at hg
              by_cases hv : wireLvl₀ v = wireLvl₀ w
              · rw [ite_eq_left hv] at hg; injection hg with h; subst h; rw [makeGate_eq]
              · rw [ite_eq_right hv] at hg; cases hg
        · rw [dite_eq_right hl] at hg; cases hg
      exact (List.nodup_finRange N).sublist hsub
    · intro l hl u v huv hlu hlv
      dsimp only at hlu hlv
      have hgt : gateOfLayer net[wireLvl₀ u] u = some (v, true) := by
        simpa [hlu] using (gateOfLayer_eq_some_true_iff
          (hvalid' net[l] (List.getElem_mem hl)) u v).mpr huv
      have hmem_init : makeGate roots lo₀ hi₀ x₀ l u v ∈ initGates := by
        dsimp only [initGates]
        rw [List.mem_filterMap]
        refine ⟨u, List.mem_finRange u, ?_⟩
        rw [dite_eq_left (by omega : wireLvl₀ u < D), hgt]
        dsimp only
        rw [ite_eq_left (by omega : wireLvl₀ v = wireLvl₀ u), hlu]
      refine ⟨makeGate roots lo₀ hi₀ x₀ l u v, hperm₀.mem_iff.mpr hmem_init, ?_, ?_, ?_⟩
      · rw [makeGate_eq]
      · rw [makeGate_eq]
      · rw [makeGate_eq]
  have hready₀_nil : ∀ c ∈ ready₀, c.roots = [] := fun c hc =>
    List.isEmpty_iff.mp (List.mem_filter.mp hc).2
  have hpend₀_pos : ∀ c ∈ pending₀, 1 ≤ c.roots.length := fun c hc => by
    have hne := (List.mem_filter.mp hc).2
    cases hr : c.roots with
    | nil => simp [hr] at hne
    | cons _ _ => simp
  have hrem₀_le : remWires D ⟨lo₀, hi₀, x₀, wireLvl₀, ready₀ ++ pending₀⟩ ≤ N * D := by
    rw [remWires_eq]; dsimp only
    calc ∑ w : Fin N, (D - wireLvl₀ w) ≤ ∑ _w : Fin N, D := Finset.sum_le_sum fun _ _ => by omega
      _ = N * D := by simp
  obtain ⟨hinv_st0, _, _, hpos_st0, _, hrem_st0, htime_st0⟩ :=
    drainLoop_spec net hvalid x₀ eval roots dec lo₀ hi₀ hroots_len hroots_const
      (remWires D ⟨lo₀, hi₀, x₀, wireLvl₀, ready₀ ++ pending₀⟩) lo₀ hi₀ x₀ wireLvl₀
      ready₀ pending₀ rfl hinv_init hready₀_nil hpend₀_pos
  set st₀ := (drainLoop net eval roots lo₀ hi₀ x₀ wireLvl₀ ready₀ pending₀).ret
  set m := D + Nat.clog 2 (N + 1) + 2
  obtain ⟨hinv_end, _, hpot_end, hrem_end, htime_end⟩ :=
    coleLoop_spec net hvalid x₀ eval roots dec T_dec lo₀ hi₀ hroots_len hroots_const
      hdec_time (11 * m) st₀ hinv_st0 hpos_st0
  set stEnd := (coleLoop net eval roots dec (11 * m) st₀).ret
  -- Prove `colePot D st₀ < 4 ^ m`, hence `colePot D stEnd = 0`, hence `∀ w, stEnd.wireLvl w = D`!
  have hpot₀_lt : colePot D st₀ < 4 ^ m := by
    have hwp_le : wirePot D st₀ ≤ N * 4 ^ D := by
      rw [wirePot_eq]
      calc ∑ w : Fin N, (if st₀.wireLvl w < D then 4 ^ (D - st₀.wireLvl w) else 0)
          ≤ ∑ _w : Fin N, 4 ^ D := Finset.sum_le_sum fun w _ => by
            split_ifs
            · exact Nat.pow_le_pow_right (by norm_num) (by omega)
            · exact Nat.zero_le _
        _ = N * 4 ^ D := by simp
    have hrp_le : rootPot D st₀ ≤ N * 4 ^ D := by
      have hact := (active_wires_nodup_and_sum hvalid hinv_st0).2.1
      have haux : ∀ L : List (ActiveGate N), (∀ c ∈ L, c.roots.length ≤ 2) →
          (L.map fun c => c.roots.length * 4 ^ (D - c.lvl)).sum ≤ 2 * L.length * 4 ^ D := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hc := hL c List.mem_cons_self
          have ih' := ih fun g hg => hL g (List.mem_cons_of_mem c hg)
          have h1 : c.roots.length * 4 ^ (D - c.lvl) ≤ 2 * 4 ^ D :=
            Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h2 : 2 * (cs.length + 1) * 4 ^ D = 2 * cs.length * 4 ^ D + 2 * 4 ^ D := by ring
          omega
      have h1 := haux st₀.active fun c hc => (hinv_st0.active_valid c hc).2.2.2.2.1
      rw [rootPot_eq]
      exact h1.trans (Nat.mul_le_mul_right _ hact)
    have h2N_lt : 2 * N < 4 ^ (Nat.clog 2 (N + 1) + 2) := by
      have hclog : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by norm_num) (N + 1)
      have h2_le_4 : 2 ^ Nat.clog 2 (N + 1) ≤ 4 ^ Nat.clog 2 (N + 1) :=
        Nat.pow_le_pow_left (by norm_num) _
      have hpow4 : 4 ^ (Nat.clog 2 (N + 1) + 2) = 16 * 4 ^ Nat.clog 2 (N + 1) := by
        rw [pow_add]; ring
      omega
    have hpow_m : 4 ^ m = 4 ^ (Nat.clog 2 (N + 1) + 2) * 4 ^ D := by
      dsimp only [m]; rw [show D + Nat.clog 2 (N + 1) + 2 = (Nat.clog 2 (N + 1) + 2) + D by omega,
        pow_add]
    rw [colePot_eq]
    have h2N_mul : (2 * N) * 4 ^ D = N * 4 ^ D + N * 4 ^ D := by ring
    have : wirePot D st₀ + rootPot D st₀ ≤ (2 * N) * 4 ^ D := by omega
    exact this.trans_lt (hpow_m ▸ Nat.mul_lt_mul_of_pos_right h2N_lt (by positivity))
  have hpot_end_zero : colePot D stEnd = 0 := by
    change 8 ^ (11 * m) * colePot D stEnd ≤ 7 ^ (11 * m) * colePot D st₀ at hpot_end
    by_contra hne
    have hge1 : 1 ≤ colePot D stEnd := by omega
    have h1 : 8 ^ (11 * m) ≤ 8 ^ (11 * m) * colePot D stEnd := Nat.le_mul_of_pos_right _ hge1
    have h2 : 7 ^ (11 * m) * colePot D st₀ < 7 ^ (11 * m) * 4 ^ m :=
      Nat.mul_lt_mul_of_pos_left hpot₀_lt (by positivity)
    have h3 : 4 ^ m * 7 ^ (11 * m) ≤ 8 ^ (11 * m) := pow_four_mul_seven_le_eight m
    have h4 : 7 ^ (11 * m) * 4 ^ m = 4 ^ m * 7 ^ (11 * m) := mul_comm _ _
    omega
  have hall_done : ∀ w : Fin N, stEnd.wireLvl w = D := by
    intro w
    have hle := hinv_end.lvl_le w
    by_contra hne
    have hltD : stEnd.wireLvl w < D := by omega
    have hpos_w : 0 < if stEnd.wireLvl w < D then 4 ^ (D - stEnd.wireLvl w) else 0 := by
      rw [ite_eq_left hltD]; positivity
    have hle_sum : (if stEnd.wireLvl w < D then 4 ^ (D - stEnd.wireLvl w) else 0) ≤
        wirePot D stEnd := by
      rw [wirePot_eq]
      exact Finset.single_le_sum
        (f := fun u : Fin N => if stEnd.wireLvl u < D then 4 ^ (D - stEnd.wireLvl u) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    rw [colePot_eq] at hpot_end_zero
    omega
  refine ⟨hinv_end.lo_ge, hinv_end.lo_lt_hi, hinv_end.hi_le, hinv_end.dec_lo, hinv_end.dec_hi,
    hinv_end.perm_val, ?_, ?_⟩
  · intro ε hε1 hε2 w
    have hsim := hinv_end.sim_eq ε hε1 hε2 w
    rwa [hall_done w, List.take_length] at hsim
  · have ht0 : (drainLoop net eval roots lo₀ hi₀ x₀ wireLvl₀ ready₀ pending₀).time ≤
        2 * (remWires D ⟨lo₀, hi₀, x₀, wireLvl₀, ready₀ ++ pending₀⟩ - remWires D st₀) := htime_st0
    have hr0 : remWires D st₀ ≤ remWires D ⟨lo₀, hi₀, x₀, wireLvl₀, ready₀ ++ pending₀⟩ := hrem_st0
    have hre : remWires D stEnd ≤ remWires D st₀ := hrem_end
    have hte : (coleLoop net eval roots dec (11 * m) st₀).time ≤
        11 * m * (405 * N + T_dec + 3) + 2 * (remWires D st₀ - remWires D stEnd) := htime_end
    have h3ND : 3 * N * D = N * D + 2 * (N * D) := by ring
    dsimp only [D, wireLvl₀] at hrem₀_le ht0 hr0 hre hte h3ND ⊢
    omega

/-! ## All-pairs sorting parametric search via `seiferasSortNet` (`coleSortParametricTimeM`) -/

/-- Run Cole's parametric search on `seiferasSortNet (Nat.clog 2 xs.length)` followed by a single
`binarySearchListTimeM` pass on the `≤ 2 * N` adjacent sorted-pair roots, returning an interval
`(lo', hi') ⊆ (lo₀, hi₀)` on which `OrderConstantOn eval a b lo' hi'` holds for EVERY pair
`a ∈ xs, b ∈ xs`, in `O((k + T_dec) * (Nat.clog 2 k + 1))` `TimeM ℕ` time. -/
noncomputable def coleSortParametricTimeM {α : Type*} (xs : List α)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool)
    (lo₀ hi₀ : ℝ) : TimeM ℕ (ℝ × ℝ) :=
  match xs with
  | [] => return (lo₀, hi₀)
  | a₀ :: rest => do
    let k := (a₀ :: rest).length
    let h := Nat.clog 2 k
    let N := 2 ^ h
    let x₀ : Fin N → α := fun i => (a₀ :: rest).getD i.1 a₀
    let r := coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀
    TimeM.tick r.time
    let lo₁ := r.ret.1
    let hi₁ := r.ret.2.1
    let y := r.ret.2.2
    TimeM.tick (2 * N + 1)
    let adjRoots : List ℝ :=
      (List.range (N - 1)).flatMap fun i =>
        if h1 : i + 1 < N then
          roots (y ⟨i, by omega⟩) (y ⟨i + 1, h1⟩)
        else []
    binarySearchListTimeM adjRoots dec lo₁ hi₁

/-- Constant factor for the `O((k + T_dec) * (Nat.clog 2 k + 1))` time bound of
`coleSortParametricTimeM`. -/
noncomputable def coleSortConst : ℕ :=
  10000 * (seiferasDepthConst + 4)

theorem coleSortParametricTimeM_spec {α : Type*} (xs : List α)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool)
    (T_dec : ℕ) (lo₀ hi₀ : ℝ)
    (hlt : lo₀ < hi₀) (hlo : (dec lo₀).ret = false) (hhi : (dec hi₀).ret = true)
    (hroots_len : ∀ a b, (roots a b).length ≤ 2)
    (hroots_const : ∀ a b l r, lo₀ ≤ l → l < r → r ≤ hi₀ →
      (∀ x ∈ roots a b, ¬(l < x ∧ x < r)) → OrderConstantOn eval a b l r)
    (hdec_time : ∀ ε, (dec ε).time ≤ T_dec) :
    let res := coleSortParametricTimeM xs eval roots dec lo₀ hi₀
    lo₀ ≤ res.ret.1 ∧ res.ret.1 < res.ret.2 ∧ res.ret.2 ≤ hi₀ ∧
    (dec res.ret.1).ret = false ∧ (dec res.ret.2).ret = true ∧
    (∀ a ∈ xs, ∀ b ∈ xs, OrderConstantOn eval a b res.ret.1 res.ret.2) ∧
    res.time ≤ coleSortConst * (xs.length + T_dec + 1) * (Nat.clog 2 xs.length + 1) := by
  cases xs with
  | nil =>
    dsimp only; unfold coleSortParametricTimeM; rw [ret_pure, time_pure]
    exact ⟨le_rfl, hlt, le_rfl, hlo, hhi, fun _ ha => absurd ha List.not_mem_nil, Nat.zero_le _⟩
  | cons a₀ rest =>
    dsimp only; unfold coleSortParametricTimeM
    simp only [ret_bind, time_bind, time_tick]
    set L := a₀ :: rest
    set k := L.length
    set h := Nat.clog 2 k
    set N := 2 ^ h
    set x₀ : Fin N → α := fun i => L.getD i.1 a₀
    have hk_pos : 1 ≤ k := by simp [k, L]
    have hk_le_N : k ≤ N := Nat.le_pow_clog (by norm_num) k
    have hN_lt_2k : N ≤ 2 * k := by
      by_cases hk1 : k = 1
      · simp [N, h, hk1]
      · have hh_pos : 1 ≤ h := by
          have : Nat.clog 2 2 ≤ Nat.clog 2 k := Nat.clog_monotone 2 (by omega)
          have h2 : Nat.clog 2 2 = 1 := by decide
          omega
        have hlt_prev : 2 ^ (h - 1) < k := by
          by_contra hge; push Not at hge
          have hle : Nat.clog 2 k ≤ h - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
          omega
        have hpow : N = 2 * 2 ^ (h - 1) := by
          dsimp only [N]; have : h = (h - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        omega
    obtain ⟨h1, h2, h3, h4, h5, ⟨σ, hσ⟩, hsim, htime_net⟩ :=
      coleNetParametricTimeM_spec (seiferasSortNet h) (seiferasSortNet_valid h)
        x₀ eval roots dec T_dec lo₀ hi₀ hlt hlo hhi hroots_len hroots_const hdec_time
    set lo₁ := (coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀).ret.1
    set hi₁ := (coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀).ret.2.1
    set y := (coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀).ret.2.2
    set adjRoots : List ℝ :=
      (List.range (N - 1)).flatMap fun i =>
        if h1' : i + 1 < N then roots (y ⟨i, by omega⟩) (y ⟨i + 1, h1'⟩) else []
    have hadj_len : adjRoots.length ≤ 2 * N := by
      have haux : ∀ (ls : List ℕ),
          (ls.flatMap fun i =>
            if h1' : i + 1 < N then roots (y ⟨i, by omega⟩) (y ⟨i + 1, h1'⟩) else []).length ≤
            2 * ls.length := by
        intro ls
        induction ls with
        | nil => simp
        | cons i is ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          split_ifs
          · have := hroots_len (y ⟨i, by omega⟩) (y ⟨i + 1, ‹_›⟩); omega
          · simp only [List.length_nil]; omega
      exact (haux (List.range (N - 1))).trans (by simp only [List.length_range]; omega)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ :=
      binarySearchListTimeM_spec adjRoots dec T_dec lo₁ hi₁ h2 h4 h5 hdec_time
    set lo' := (binarySearchListTimeM adjRoots dec lo₁ hi₁).ret.1
    set hi' := (binarySearchListTimeM adjRoots dec lo₁ hi₁).ret.2
    refine ⟨h1.trans b1, b2, b3.trans h3, b4, b5, ?_, ?_⟩
    · -- All-pairs `OrderConstantOn` via sortedness of `y` + root-free adjacent pairs!
      have hy_mono : ∀ ε, lo' < ε → ε < hi' → Monotone fun i : Fin N => eval (y i) ε := by
        intro ε hε1 hε2 i j hij
        have h1' := hsim ε (lt_of_le_of_lt b1 hε1) (lt_of_lt_of_le hε2 b3) i
        have h2' := hsim ε (lt_of_le_of_lt b1 hε1) (lt_of_lt_of_le hε2 b3) j
        dsimp only; rw [h1', h2']
        exact (seiferasSortNet_sorts h (fun w => eval (x₀ w) ε)).1 hij
      have hadj_const : ∀ (i : ℕ) (hi1 : i + 1 < N),
          (∀ ε, lo' < ε → ε < hi' → eval (y ⟨i, by omega⟩) ε < eval (y ⟨i + 1, hi1⟩) ε) ∨
          (∀ ε, lo' < ε → ε < hi' → eval (y ⟨i, by omega⟩) ε = eval (y ⟨i + 1, hi1⟩) ε) := by
        intro i hi1
        have hconst := orderConstantOn_iff.mp <| hroots_const (y ⟨i, by omega⟩) (y ⟨i + 1, hi1⟩)
          lo' hi' (h1.trans b1) b2 (b3.trans h3) fun r hr => by
            apply b6 r
            rw [List.mem_flatMap]
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            rw [dite_eq_left hi1]; exact hr
        rcases hconst with hlt' | hgt' | heq'
        · exact Or.inl hlt'
        · exfalso
          have hm1 : lo' < (lo' + hi') / 2 := by linarith
          have hm2 : (lo' + hi') / 2 < hi' := by linarith
          have hle := hy_mono _ hm1 hm2 (show (⟨i, by omega⟩ : Fin N) ≤ ⟨i + 1, hi1⟩ by
            simp [Fin.le_def])
          linarith [hgt' _ hm1 hm2]
        · exact Or.inr heq'
      have hpair_le : ∀ (i j : Fin N), i ≤ j →
          (∀ ε, lo' < ε → ε < hi' → eval (y i) ε < eval (y j) ε) ∨
          (∀ ε, lo' < ε → ε < hi' → eval (y i) ε = eval (y j) ε) := by
        intro i j hij
        have haux : ∀ d (hd : i.1 + d < N),
            (∀ ε, lo' < ε → ε < hi' → eval (y i) ε < eval (y ⟨i.1 + d, hd⟩) ε) ∨
            (∀ ε, lo' < ε → ε < hi' → eval (y i) ε = eval (y ⟨i.1 + d, hd⟩) ε) := by
          intro d
          induction d with
          | zero => intro _; exact Or.inr fun _ _ _ => rfl
          | succ d ih =>
            intro hd
            rcases ih (by omega) with h1' | h1' <;>
              rcases hadj_const (i.1 + d) (by omega) with h2' | h2'
            · exact Or.inl fun ε hε1 hε2 => (h1' ε hε1 hε2).trans (h2' ε hε1 hε2)
            · exact Or.inl fun ε hε1 hε2 => (h2' ε hε1 hε2) ▸ h1' ε hε1 hε2
            · exact Or.inl fun ε hε1 hε2 => (h1' ε hε1 hε2) ▸ h2' ε hε1 hε2
            · exact Or.inr fun ε hε1 hε2 => (h1' ε hε1 hε2).trans (h2' ε hε1 hε2)
        have hres := haux (j.1 - i.1) (by omega)
        have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
        rwa [hj_eq] at hres
      have hmem_y : ∀ a ∈ L, ∃ i : Fin N, y i = a := by
        intro a ha
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
        refine ⟨σ.symm ⟨idx, lt_of_lt_of_le hidx hk_le_N⟩, ?_⟩
        rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]
        simp [x₀, List.getD_eq_getElem?_getD, hidx]
      intro a ha b hb
      obtain ⟨i, rfl⟩ := hmem_y a ha
      obtain ⟨j, rfl⟩ := hmem_y b hb
      rw [orderConstantOn_iff]
      rcases le_total i j with hij | hji
      · rcases hpair_le i j hij with hlt' | heq'
        · exact Or.inl hlt'
        · exact Or.inr (Or.inr heq')
      · rcases hpair_le j i hji with hlt' | heq'
        · exact Or.inr (Or.inl hlt')
        · exact Or.inr (Or.inr fun ε hε1 hε2 => (heq' ε hε1 hε2).symm)
    · -- Time bound: `O((k + T_dec + 1) * (h + 1))`
      have hD_le : (seiferasSortNet h).length ≤ seiferasDepthConst * (h + 1) :=
        seiferasSortNet_length_le h
      have hclog_N1 : Nat.clog 2 (N + 1) ≤ h + 1 := by
        have hle : N + 1 ≤ 2 ^ (h + 1) := by
          dsimp only [N]; rw [pow_succ]; have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
          omega
        exact (Nat.clog_monotone 2 hle).trans_eq (Nat.clog_pow 2 (h + 1) (by norm_num))
      have hclog_adj : Nat.clog 2 adjRoots.length ≤ h + 2 := by
        have hle : adjRoots.length ≤ 2 ^ (h + 2) := by
          calc adjRoots.length ≤ 2 * N := hadj_len
            _ ≤ 4 * 2 ^ h := by omega
            _ = 2 ^ (h + 2) := by rw [pow_add]; ring
        exact (Nat.clog_monotone 2 hle).trans_eq (Nat.clog_pow 2 (h + 2) (by norm_num))
      have hclog_adj1 : Nat.clog 2 (adjRoots.length + 1) ≤ h + 3 := by
        have hle : adjRoots.length + 1 ≤ 2 ^ (h + 3) := by
          have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by norm_num)
          calc adjRoots.length + 1 ≤ 2 * N + 1 := by omega
            _ ≤ 8 * 2 ^ h := by omega
            _ = 2 ^ (h + 3) := by rw [pow_add]; ring
        exact (Nat.clog_monotone 2 hle).trans_eq (Nat.clog_pow 2 (h + 3) (by norm_num))
      set D := (seiferasSortNet h).length
      set S := k + T_dec + 1
      have h1 : 3 * N * D ≤ 6 * seiferasDepthConst * S * (h + 1) := by
        have ha : 3 * N ≤ 6 * S := by omega
        calc 3 * N * D ≤ (6 * S) * (seiferasDepthConst * (h + 1)) := Nat.mul_le_mul ha hD_le
          _ = 6 * seiferasDepthConst * S * (h + 1) := by ring
      have h2 : 11 * (D + Nat.clog 2 (N + 1) + 2) * (405 * N + T_dec + 3) ≤
          9000 * (seiferasDepthConst + 3) * S * (h + 1) := by
        have ha : D + Nat.clog 2 (N + 1) + 2 ≤ (seiferasDepthConst + 3) * (h + 1) := by
          have h3' : 3 ≤ 3 * (h + 1) := by omega
          have hdist : (seiferasDepthConst + 3) * (h + 1) =
              seiferasDepthConst * (h + 1) + 3 * (h + 1) := by ring
          omega
        have hb : 405 * N + T_dec + 3 ≤ 813 * S := by omega
        calc 11 * (D + Nat.clog 2 (N + 1) + 2) * (405 * N + T_dec + 3)
            ≤ 11 * ((seiferasDepthConst + 3) * (h + 1)) * (813 * S) := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_left 11 ha) hb
          _ = 8943 * (seiferasDepthConst + 3) * S * (h + 1) := by ring
          _ ≤ 9000 * (seiferasDepthConst + 3) * S * (h + 1) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by norm_num)))
      have h3 : adjRoots.length * Nat.clog 2 adjRoots.length ≤ 8 * S * (h + 1) := by
        have ha : adjRoots.length ≤ 4 * S := by omega
        have hb : Nat.clog 2 adjRoots.length ≤ 2 * (h + 1) := by omega
        calc adjRoots.length * Nat.clog 2 adjRoots.length
            ≤ (4 * S) * (2 * (h + 1)) := Nat.mul_le_mul ha hb
          _ = 8 * S * (h + 1) := by ring
      have h4 : Nat.clog 2 (adjRoots.length + 1) * (T_dec + 2) ≤ 6 * S * (h + 1) := by
        have ha : Nat.clog 2 (adjRoots.length + 1) ≤ 3 * (h + 1) := by omega
        have hb : T_dec + 2 ≤ 2 * S := by omega
        calc Nat.clog 2 (adjRoots.length + 1) * (T_dec + 2)
            ≤ (3 * (h + 1)) * (2 * S) := Nat.mul_le_mul ha hb
          _ = 6 * S * (h + 1) := by ring
      have h5 : 3 * N + adjRoots.length + 2 ≤ 15 * S * (h + 1) := by
        have ha : 3 * N + adjRoots.length + 2 ≤ 15 * S := by omega
        calc 3 * N + adjRoots.length + 2 ≤ 15 * S * 1 := by omega
          _ ≤ 15 * S * (h + 1) := Nat.mul_le_mul_left _ (by omega)
      have htot :
          (coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀).time +
            (2 * N + 1 + (binarySearchListTimeM adjRoots dec lo₁ hi₁).time) ≤
          (6 * seiferasDepthConst + 9000 * (seiferasDepthConst + 3) + 29) * S * (h + 1) := by
        have hdist :
            (6 * seiferasDepthConst + 9000 * (seiferasDepthConst + 3) + 29) * S * (h + 1) =
            6 * seiferasDepthConst * S * (h + 1) +
            9000 * (seiferasDepthConst + 3) * S * (h + 1) +
            8 * S * (h + 1) + 6 * S * (h + 1) + 15 * S * (h + 1) := by ring
        rw [hdist]
        have hnet' : (coleNetParametricTimeM (seiferasSortNet h) x₀ eval roots dec lo₀ hi₀).time ≤
            3 * N * D + N + 1 + 11 * (D + Nat.clog 2 (N + 1) + 2) * (405 * N + T_dec + 3) :=
          htime_net
        omega
      have hcoef :
          6 * seiferasDepthConst + 9000 * (seiferasDepthConst + 3) + 29 ≤ coleSortConst := by
        unfold coleSortConst
        calc 6 * seiferasDepthConst + 9000 * (seiferasDepthConst + 3) + 29
            = 9006 * seiferasDepthConst + 27029 := by ring
          _ ≤ 10000 * seiferasDepthConst + 40000 :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
          _ = 10000 * (seiferasDepthConst + 4) := by ring
      exact htot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef))

end Papers.arxiv_1507_03819
