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

public import Papers.arxiv_1507_03819.SeiferasSort
public import Papers.arxiv_1507_03819.WeightedMedian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cole (1987) Network Gate Draining and Wire-Root Potential

This module formalizes Cole's (1987) Theorem 1 (`coleNetParametricTimeM`,
`coleSortParametricTimeM`) for simulating any valid layered comparator network `net` on `N`
wires (specifically `seiferasSortNet`) whose comparisons are parameterized by `ε ∈ (lo, hi)`
with at most `2` crossing roots per pair (`OrderConstantOn`).

Using the wire-and-root potential `Ψ = Φ + W_roots`, where `Φ = ∑_{wireLvl w < D} 4^(D - wireLvl w)`
and `W_roots = ∑_{c ∈ active} c.roots.length * 4^(D - c.lvl)`:
- Every ready gate drain decreases `Ψ` while charging at most `2 * Δ(remWires)` ticks.
- Every active-root weighted-median round (`weightedMedianTimeM`) satisfies `8 * Ψ' ≤ 7 * Ψ`,
  halting in at most `11 * (D + Nat.clog 2 (N + 1) + 2)` rounds.
- A final `binarySearchListTimeM` pass on the `≤ 2 * N` adjacent sorted-pair roots upgrades
  monotone sorting into all-pairs `OrderConstantOn eval a b lo' hi'` for every `a, b ∈ xs`, in
  total `TimeM ℕ` time `O((k + T_dec) * (Nat.clog 2 k + 1))`.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ## Layer gate lookup and idle-wire advancement -/

/-- Look up the comparator touching wire `w` in a single parallel layer: returns
`some (partner, true)` if `(w, partner) ∈ layer`, `some (partner, false)` if `(partner, w) ∈ layer`,
and `none` if `w` is idle in `layer`. -/
def gateOfLayer {N : ℕ} : List (Fin N × Fin N) → Fin N → Option (Fin N × Bool)
  | [], _ => none
  | p :: ps, w =>
    if w = p.1 then some (p.2, true)
    else if w = p.2 then some (p.1, false)
    else gateOfLayer ps w

private theorem layerValid_cons_flatMap_iff {N : ℕ} (p : Fin N × Fin N)
    (ps : List (Fin N × Fin N)) :
    LayerValid (p :: ps) ↔
      p.1 ≠ p.2 ∧ (∀ q ∈ ps, p.1 ≠ q.1 ∧ p.1 ≠ q.2) ∧
      (∀ q ∈ ps, p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ LayerValid ps := by
  simp only [layerValid_iff, List.flatMap_cons, List.cons_append, List.nil_append,
    List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and,
    List.not_mem_nil, or_false]
  tauto

theorem gateOfLayer_eq_none_iff {N : ℕ} (layer : List (Fin N × Fin N)) (w : Fin N) :
    gateOfLayer layer w = none ↔ ∀ p ∈ layer, w ≠ p.1 ∧ w ≠ p.2 := by
  induction layer with
  | nil => simp [gateOfLayer]
  | cons p ps ih =>
    simp only [gateOfLayer, List.mem_cons, forall_eq_or_imp]
    by_cases h1 : w = p.1
    · rw [ite_eq_left h1]; simp [h1]
    · rw [ite_eq_right h1]
      by_cases h2 : w = p.2
      · rw [ite_eq_left h2]; simp [h2]
      · rw [ite_eq_right h2, ih]
        exact ⟨fun h => ⟨⟨h1, h2⟩, h⟩, fun h => h.2⟩

theorem gateOfLayer_eq_some_true_iff {N : ℕ} {layer : List (Fin N × Fin N)}
    (hv : LayerValid layer) (w v : Fin N) :
    gateOfLayer layer w = some (v, true) ↔ (w, v) ∈ layer := by
  induction layer with
  | nil => simp [gateOfLayer]
  | cons p ps ih =>
    rw [layerValid_cons_flatMap_iff] at hv
    obtain ⟨hne, hp1, hp2, hvps⟩ := hv
    simp only [gateOfLayer, List.mem_cons]
    by_cases h1 : w = p.1
    · rw [ite_eq_left h1]
      constructor
      · intro h; injection h with hpair; injection hpair with hv' _
        left; exact Prod.ext h1 hv'.symm
      · rintro (heq | hmem)
        · cases heq; rfl
        · exfalso; exact (hp1 (w, v) hmem).1 h1.symm
    · rw [ite_eq_right h1]
      by_cases h2 : w = p.2
      · rw [ite_eq_left h2]
        constructor
        · intro h; injection h with hpair; injection hpair with _ htf; cases htf
        · rintro (heq | hmem)
          · exact absurd (congrArg Prod.fst heq) h1
          · exfalso; exact (hp2 (w, v) hmem).1 h2.symm
      · rw [ite_eq_right h2, ih hvps]
        exact ⟨Or.inr, fun h => h.resolve_left fun heq => h1 (congrArg Prod.fst heq)⟩

private theorem gateOfLayer_eq_some_false_iff {N : ℕ} {layer : List (Fin N × Fin N)}
    (hv : LayerValid layer) (w u : Fin N) :
    gateOfLayer layer w = some (u, false) ↔ (u, w) ∈ layer := by
  induction layer with
  | nil => simp [gateOfLayer]
  | cons p ps ih =>
    rw [layerValid_cons_flatMap_iff] at hv
    obtain ⟨hne, hp1, hp2, hvps⟩ := hv
    simp only [gateOfLayer, List.mem_cons]
    by_cases h1 : w = p.1
    · rw [ite_eq_left h1]
      constructor
      · intro h; injection h with hpair; injection hpair with _ htf; cases htf
      · rintro (heq | hmem)
        · exact absurd (h1.symm.trans (congrArg Prod.snd heq)) hne
        · exfalso; exact (hp1 (u, w) hmem).2 h1.symm
    · rw [ite_eq_right h1]
      by_cases h2 : w = p.2
      · rw [ite_eq_left h2]
        constructor
        · intro h; injection h with hpair; injection hpair with hu' _
          left; exact Prod.ext hu'.symm h2
        · rintro (heq | hmem)
          · cases heq; rfl
          · exfalso; exact (hp2 (u, w) hmem).2 h2.symm
      · rw [ite_eq_right h2, ih hvps]
        exact ⟨Or.inr, fun h => h.resolve_left fun heq => h2 (congrArg Prod.snd heq)⟩

private theorem applyLayer_eq_of_not_mem {N : ℕ} {α : Type*} [LinearOrder α]
    (layer : List (Fin N × Fin N)) (x : Fin N → α) {w : Fin N}
    (hw : ∀ p ∈ layer, w ≠ p.1 ∧ w ≠ p.2) :
    applyLayer layer x w = x w := by
  induction layer generalizing x with
  | nil => rw [applyLayer_nil]
  | cons p ps ih =>
    have hp := hw p List.mem_cons_self
    have hps : ∀ q ∈ ps, w ≠ q.1 ∧ w ≠ q.2 := fun q hq => hw q (List.mem_cons_of_mem p hq)
    rw [applyLayer_cons, ih (applyComp p x) hps, applyComp_eq_of_ne hp.1 hp.2]

private theorem applyLayer_mem_pair {N : ℕ} {α : Type*} [LinearOrder α]
    {layer : List (Fin N × Fin N)} (hv : LayerValid layer) (x : Fin N → α)
    {u v : Fin N} (hmem : (u, v) ∈ layer) :
    applyLayer layer x u = min (x u) (x v) ∧ applyLayer layer x v = max (x u) (x v) := by
  induction layer generalizing x with
  | nil => cases hmem
  | cons p ps ih =>
    rw [layerValid_cons_flatMap_iff] at hv
    obtain ⟨hne, hp1, hp2, hvps⟩ := hv
    rw [applyLayer_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [applyLayer_eq_of_not_mem ps _ hp1, applyLayer_eq_of_not_mem ps _ hp2,
        applyComp_fst, applyComp_snd hne]
      exact ⟨rfl, rfl⟩
    · have hu1 : u ≠ p.1 := (hp1 (u, v) hmem').1.symm
      have hu2 : u ≠ p.2 := (hp2 (u, v) hmem').1.symm
      have hv1 : v ≠ p.1 := (hp1 (u, v) hmem').2.symm
      have hv2 : v ≠ p.2 := (hp2 (u, v) hmem').2.symm
      obtain ⟨h1, h2⟩ := ih hvps (applyComp p x) hmem'
      rw [applyComp_eq_of_ne hu1 hu2, applyComp_eq_of_ne hv1 hv2] at h1 h2
      exact ⟨h1, h2⟩

private theorem pair_ne_of_layerValid {N : ℕ} {layer : List (Fin N × Fin N)}
    (hv : LayerValid layer) {u v : Fin N} (hmem : (u, v) ∈ layer) : u ≠ v := by
  induction layer with
  | nil => cases hmem
  | cons p ps ih =>
    rw [layerValid_cons_flatMap_iff] at hv
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hv.1
    · exact ih hv.2.2.2 hmem'

private theorem layer_pair_unique {N : ℕ} {layer : List (Fin N × Fin N)}
    (hv : LayerValid layer) {u₁ v₁ u₂ v₂ : Fin N}
    (h1 : (u₁, v₁) ∈ layer) (h2 : (u₂, v₂) ∈ layer) :
    (u₁ = u₂ → v₁ = v₂) ∧ (v₁ = v₂ → u₁ = u₂) ∧ u₁ ≠ v₂ := by
  have ht1 := (gateOfLayer_eq_some_true_iff hv u₁ v₁).mpr h1
  have ht2 := (gateOfLayer_eq_some_true_iff hv u₂ v₂).mpr h2
  have hf1 := (gateOfLayer_eq_some_false_iff hv v₁ u₁).mpr h1
  have hf2 := (gateOfLayer_eq_some_false_iff hv v₂ u₂).mpr h2
  refine ⟨fun hu => ?_, fun hv_eq => ?_, fun hne => ?_⟩
  · subst hu; rw [ht1] at ht2; injection ht2 with hp; injection hp
  · subst hv_eq; rw [hf1] at hf2; injection hf2 with hp; injection hp
  · subst hne; rw [ht1] at hf2; injection hf2 with hp; injection hp with _ htf; cases htf

/-- First layer `≥ lvl` in `net` where wire `w` participates in a comparator, or `net.length`. -/
def nextActiveLvl {N : ℕ} (net : ComparatorNet N) (w : Fin N) (lvl : ℕ) : ℕ :=
  if h : lvl < net.length then
    match gateOfLayer net[lvl] w with
    | none => nextActiveLvl net w (lvl + 1)
    | some _ => lvl
  else net.length
termination_by net.length - lvl

theorem nextActiveLvl_bounds {N : ℕ} (net : ComparatorNet N) (w : Fin N) :
    ∀ lvl, lvl ≤ net.length →
      lvl ≤ nextActiveLvl net w lvl ∧ nextActiveLvl net w lvl ≤ net.length := by
  intro lvl hle
  unfold nextActiveLvl
  by_cases hlt : lvl < net.length
  · rw [dite_eq_left hlt]
    cases hg : gateOfLayer net[lvl] w
    · dsimp only
      obtain ⟨h1, h2⟩ := nextActiveLvl_bounds net w (lvl + 1) (by omega)
      exact ⟨by omega, h2⟩
    · dsimp only; exact ⟨le_rfl, hle⟩
  · rw [dite_eq_right hlt]; exact ⟨by omega, le_rfl⟩
termination_by lvl => net.length - lvl

theorem nextActiveLvl_none_between {N : ℕ} (net : ComparatorNet N) (w : Fin N) :
    ∀ lvl k (hk : k < net.length),
      lvl ≤ k → k < nextActiveLvl net w lvl → gateOfLayer net[k] w = none := by
  intro lvl k hk h1 h2
  unfold nextActiveLvl at h2
  by_cases hlt : lvl < net.length
  · rw [dite_eq_left hlt] at h2
    cases hg : gateOfLayer net[lvl] w with
    | none =>
      simp only [hg] at h2
      by_cases heq : k = lvl
      · subst heq; exact hg
      · exact nextActiveLvl_none_between net w (lvl + 1) k hk (by omega) h2
    | some _ => simp only [hg] at h2; omega
  · omega
termination_by lvl => net.length - lvl

theorem nextActiveLvl_active {N : ℕ} (net : ComparatorNet N) (w : Fin N) :
    ∀ lvl (h : nextActiveLvl net w lvl < net.length),
      gateOfLayer net[nextActiveLvl net w lvl] w ≠ none := by
  have haux : ∀ k lvl, net.length - lvl = k →
      ∀ (h : nextActiveLvl net w lvl < net.length),
        gateOfLayer net[nextActiveLvl net w lvl] w ≠ none := by
    intro k
    induction k with
    | zero =>
      intro lvl hk h
      have hge : ¬lvl < net.length := by omega
      have heq : nextActiveLvl net w lvl = net.length := by
        unfold nextActiveLvl; rw [dite_eq_right hge]
      omega
    | succ k ih =>
      intro lvl hk h
      have hlt : lvl < net.length := by omega
      cases hg : gateOfLayer net[lvl] w with
      | none =>
        have hstep : nextActiveLvl net w lvl = nextActiveLvl net w (lvl + 1) := by
          conv_lhs => unfold nextActiveLvl
          rw [dite_eq_left hlt, hg]
        simp only [hstep] at h ⊢
        exact ih (lvl + 1) (by omega) h
      | some p =>
        have hstep : nextActiveLvl net w lvl = lvl := by
          conv_lhs => unfold nextActiveLvl
          rw [dite_eq_left hlt, hg]
        simp only [hstep]; rw [hg]; simp
  intro lvl h
  exact haux (net.length - lvl) lvl rfl h

private theorem applyNet_take_succ {N : ℕ} {α : Type*} [LinearOrder α]
    (net : ComparatorNet N) (x : Fin N → α) {l : ℕ} (hl : l < net.length) :
    applyNet (net.take (l + 1)) x = applyLayer net[l] (applyNet (net.take l) x) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some,
    applyNet_append, applyNet_cons, applyNet_nil]

theorem applyNet_take_eq_of_idle {N : ℕ} {α : Type*} [LinearOrder α]
    (net : ComparatorNet N) (x : Fin N → α) (w : Fin N) :
    ∀ l₁ l₂, l₁ ≤ l₂ → l₂ ≤ net.length →
      (∀ k (hk : k < net.length), l₁ ≤ k → k < l₂ → gateOfLayer net[k] w = none) →
      applyNet (net.take l₂) x w = applyNet (net.take l₁) x w := by
  intro l₁ l₂ h12 h2 hidle
  induction l₂ with
  | zero =>
    have : l₁ = 0 := by omega
    subst this; rfl
  | succ l₂ ih =>
    by_cases heq : l₁ = l₂ + 1
    · subst heq; rfl
    · have hl2 : l₂ < net.length := by omega
      rw [applyNet_take_succ net x hl2]
      have hnone := hidle l₂ hl2 (by omega) (by omega)
      rw [applyLayer_eq_of_not_mem net[l₂] _ ((gateOfLayer_eq_none_iff _ _).mp hnone)]
      exact ih (by omega) (by omega) (fun k hk hk1 hk2 => hidle k hk hk1 (by omega))

/-! ## Order constancy on an open interval -/

/-- Two symbolic items `a, b` have a constant relative order on `(lo, hi)`. -/
def OrderConstantOn {α : Type*} (eval : α → ℝ → ℝ) (a b : α) (lo hi : ℝ) : Prop :=
  (∀ ε, lo < ε → ε < hi → eval a ε < eval b ε) ∨
  (∀ ε, lo < ε → ε < hi → eval b ε < eval a ε) ∨
  (∀ ε, lo < ε → ε < hi → eval a ε = eval b ε)

theorem orderConstantOn_iff {α : Type*} {eval : α → ℝ → ℝ} {a b : α} {lo hi : ℝ} :
    OrderConstantOn eval a b lo hi ↔
      (∀ ε, lo < ε → ε < hi → eval a ε < eval b ε) ∨
      (∀ ε, lo < ε → ε < hi → eval b ε < eval a ε) ∨
      (∀ ε, lo < ε → ε < hi → eval a ε = eval b ε) := Iff.rfl

theorem orderConstantOn_symm {α : Type*} {eval : α → ℝ → ℝ} {a b : α} {lo hi : ℝ}
    (h : OrderConstantOn eval a b lo hi) : OrderConstantOn eval b a lo hi := by
  rcases h with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr fun ε h1 h2 => (h3 ε h1 h2).symm)

theorem orderConstantOn_refl {α : Type*} (eval : α → ℝ → ℝ) (a : α) (lo hi : ℝ) :
    OrderConstantOn eval a a lo hi :=
  Or.inr (Or.inr fun _ _ _ => rfl)

theorem orderConstantOn_mono {α : Type*} {eval : α → ℝ → ℝ} {a b : α} {lo hi lo' hi' : ℝ}
    (h : OrderConstantOn eval a b lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    OrderConstantOn eval a b lo' hi' := by
  rcases h with h1 | h2 | h3
  · exact Or.inl fun ε hε1 hε2 => h1 ε (lt_of_le_of_lt hlo hε1) (lt_of_lt_of_le hε2 hhi)
  · exact Or.inr (Or.inl fun ε hε1 hε2 => h2 ε (lt_of_le_of_lt hlo hε1) (lt_of_lt_of_le hε2 hhi))
  · exact Or.inr (Or.inr fun ε hε1 hε2 => h3 ε (lt_of_le_of_lt hlo hε1) (lt_of_lt_of_le hε2 hhi))

private theorem orderConstantOn_eval_mid {α : Type*} {eval : α → ℝ → ℝ} {a b : α} {lo hi : ℝ}
    (h : OrderConstantOn eval a b lo hi) (hlt : lo < hi) :
    let mid := (lo + hi) / 2
    (eval b mid < eval a mid → ∀ ε, lo < ε → ε < hi → eval b ε ≤ eval a ε) ∧
    (¬eval b mid < eval a mid → ∀ ε, lo < ε → ε < hi → eval a ε ≤ eval b ε) := by
  have hm1 : lo < (lo + hi) / 2 := by linarith
  have hm2 : (lo + hi) / 2 < hi := by linarith
  constructor
  · intro hltm ε h1 h2
    rcases h with hlt' | hgt' | heq'
    · exfalso; linarith [hlt' _ hm1 hm2]
    · exact (hgt' ε h1 h2).le
    · exfalso; linarith [heq' _ hm1 hm2]
  · intro hge ε h1 h2
    rcases h with hlt' | hgt' | heq'
    · exact (hlt' ε h1 h2).le
    · exfalso; exact hge (hgt' _ hm1 hm2)
    · exact (heq' ε h1 h2).le

/-! ## Cole (1987) simulation state, potential, and draining loop -/

/-- An active comparator gate `(u, v)` at layer `lvl` together with its remaining unresolved
crossing roots inside the current interval `(lo, hi)`. -/
@[ext]
structure ActiveGate (N : ℕ) where
  /-- Network layer index of this comparator gate. -/
  lvl : ℕ
  /-- Lower (minimum-output) wire index. -/
  u : Fin N
  /-- Upper (maximum-output) wire index. -/
  v : Fin N
  /-- Remaining unresolved crossing roots in `(lo, hi)`. -/
  roots : List ℝ

/-- Simulation state of Cole's weighted-median parametric search on an `N`-wire network. -/
structure ColeState (N : ℕ) (α : Type*) where
  /-- Current strict lower endpoint of the search interval (`(dec lo).ret = false`). -/
  lo : ℝ
  /-- Current upper endpoint of the search interval (`(dec hi).ret = true`). -/
  hi : ℝ
  /-- Current branch assigned to each wire at its current level. -/
  wireVal : Fin N → α
  /-- Current resolved layer level of each wire (`≤ net.length`). -/
  wireLvl : Fin N → ℕ
  /-- Active gates currently ready to fire once their crossing roots are resolved. -/
  active : List (ActiveGate N)

/-- Total remaining unresolved wire-layers across all wires. -/
def remWires {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) : ℕ :=
  ∑ w : Fin N, (D - st.wireLvl w)

/-- Exponentially weighted wire-layer potential for Cole's amortized analysis. -/
def wirePot {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) : ℕ :=
  ∑ w : Fin N, if st.wireLvl w < D then 4 ^ (D - st.wireLvl w) else 0

/-- Exponentially weighted unresolved-root potential across active gates. -/
def rootPot {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) : ℕ :=
  (st.active.map fun c => c.roots.length * 4 ^ (D - c.lvl)).sum

/-- Combined Cole potential `wirePot + rootPot`. -/
def colePot {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) : ℕ :=
  wirePot D st + rootPot D st

/-- Invariant maintained across rounds of Cole's slowed-down parametric search. -/
structure ColeInv {N : ℕ} {α : Type*} (net : ComparatorNet N) (x₀ : Fin N → α)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (dec : ℝ → TimeM ℕ Bool)
    (lo₀ hi₀ : ℝ) (st : ColeState N α) : Prop where
  lo_ge : lo₀ ≤ st.lo
  lo_lt_hi : st.lo < st.hi
  hi_le : st.hi ≤ hi₀
  dec_lo : (dec st.lo).ret = false
  dec_hi : (dec st.hi).ret = true
  lvl_le : ∀ w, st.wireLvl w ≤ net.length
  non_idle : ∀ w (h : st.wireLvl w < net.length), gateOfLayer net[st.wireLvl w] w ≠ none
  partner_sync : ∀ (l : ℕ) (hl : l < net.length) (u v : Fin N),
    (u, v) ∈ net[l] → (l < st.wireLvl u ↔ l < st.wireLvl v)
  sim_eq : ∀ ε, st.lo < ε → ε < st.hi → ∀ w,
    eval (st.wireVal w) ε = applyNet (net.take (st.wireLvl w)) (fun j => eval (x₀ j) ε) w
  perm_val : ∃ σ : Equiv.Perm (Fin N), st.wireVal = x₀ ∘ σ
  active_valid : ∀ c ∈ st.active,
    ∃ _hl : c.lvl < net.length,
      (c.u, c.v) ∈ net[c.lvl] ∧
      st.wireLvl c.u = c.lvl ∧
      st.wireLvl c.v = c.lvl ∧
      c.roots.length ≤ 2 ∧
      (∀ r ∈ c.roots, st.lo < r ∧ r < st.hi) ∧
      (∀ r ∈ roots (st.wireVal c.u) (st.wireVal c.v), st.lo < r → r < st.hi → r ∈ c.roots)
  active_nodup : (st.active.map ActiveGate.u).Nodup
  active_complete : ∀ (l : ℕ) (hl : l < net.length) (u v : Fin N),
    (u, v) ∈ net[l] → st.wireLvl u = l → st.wireLvl v = l →
    ∃ c ∈ st.active, c.lvl = l ∧ c.u = u ∧ c.v = v

/-- Construct an active gate `(u, v)` at layer `l` keeping only roots strictly inside `(lo, hi)`. -/
noncomputable def makeGate {N : ℕ} {α : Type*} (roots : α → α → List ℝ)
    (lo hi : ℝ) (wireVal : Fin N → α) (l : ℕ) (u v : Fin N) : ActiveGate N :=
  ⟨l, u, v, (roots (wireVal u) (wireVal v)).filter fun r => decide (lo < r ∧ r < hi)⟩

private noncomputable def maybeActivate {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (roots : α → α → List ℝ) (lo hi : ℝ) (wireVal : Fin N → α) (wireLvl : Fin N → ℕ)
    (w : Fin N) (skipPartner : Option (Fin N)) : Option (ActiveGate N) :=
  let l := wireLvl w
  if h : l < net.length then
    match gateOfLayer net[l] w with
    | none => none
    | some (p, isMin) =>
      if wireLvl p = l ∧ skipPartner ≠ some p then
        let u := if isMin then w else p
        let v := if isMin then p else w
        some (makeGate roots lo hi wireVal l u v)
      else none
  else none

private def insertMaybe {N : ℕ} (gOpt : Option (ActiveGate N))
    (rp : List (ActiveGate N) × List (ActiveGate N)) :
    List (ActiveGate N) × List (ActiveGate N) :=
  match gOpt with
  | none => rp
  | some g => if g.roots.isEmpty then (g :: rp.1, rp.2) else (rp.1, g :: rp.2)

private theorem insertMaybe_spec {N : ℕ} (gOpt : Option (ActiveGate N))
    (rp : List (ActiveGate N) × List (ActiveGate N))
    (h1 : ∀ g ∈ rp.1, g.roots = []) (h2 : ∀ g ∈ rp.2, 1 ≤ g.roots.length) :
    ((insertMaybe gOpt rp).1 ++ (insertMaybe gOpt rp).2).Perm (gOpt.toList ++ (rp.1 ++ rp.2)) ∧
    (∀ g ∈ (insertMaybe gOpt rp).1, g.roots = []) ∧
    (∀ g ∈ (insertMaybe gOpt rp).2, 1 ≤ g.roots.length) := by
  cases gOpt with
  | none => exact ⟨by simp [insertMaybe], h1, h2⟩
  | some g =>
    dsimp only [insertMaybe]
    by_cases he : g.roots.isEmpty
    · rw [ite_eq_left he]
      refine ⟨by simp, fun x hx => ?_, h2⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.isEmpty_iff.mp he
      · exact h1 x hx'
    · rw [ite_eq_right he]
      refine ⟨?_, h1, fun x hx => ?_⟩
      · exact List.perm_middle (l₁ := rp.1) (l₂ := rp.2) (a := g)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · cases hr : x.roots with
          | nil => exact absurd (by simp [hr]) he
          | cons _ _ => simp
        · exact h2 x hx'

/-- Drain all zero-root active gates (`ready`), resolving each gate, advancing both wires past
idle layers, and activating any newly ready/pending downstream gates. -/
noncomputable def drainLoop {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (eval : α → ℝ → ℝ) (roots : α → α → List ℝ) (lo hi : ℝ)
    (wireVal : Fin N → α) (wireLvl : Fin N → ℕ)
    (ready pending : List (ActiveGate N)) : TimeM ℕ (ColeState N α) :=
  match ready with
  | [] => return ⟨lo, hi, wireVal, wireLvl, pending⟩
  | c :: rest =>
    if hc : wireLvl c.u < net.length ∧ wireLvl c.v < net.length then do
      let mid := (lo + hi) / 2
      let swap := decide (eval (wireVal c.v) mid < eval (wireVal c.u) mid)
      let wireVal' : Fin N → α := fun w =>
        if w = c.u then (if swap then wireVal c.v else wireVal c.u)
        else if w = c.v then (if swap then wireVal c.u else wireVal c.v)
        else wireVal w
      let lu := nextActiveLvl net c.u (wireLvl c.u + 1)
      let lv := nextActiveLvl net c.v (wireLvl c.v + 1)
      let wireLvl' : Fin N → ℕ := fun w =>
        if w = c.u then lu else if w = c.v then lv else wireLvl w
      TimeM.tick (2 + (lu - wireLvl c.u) + (lv - wireLvl c.v))
      let gU := maybeActivate net roots lo hi wireVal' wireLvl' c.u none
      let gV := maybeActivate net roots lo hi wireVal' wireLvl' c.v (some c.u)
      let rp₁ := insertMaybe gU (rest, pending)
      let rp₂ := insertMaybe gV rp₁
      drainLoop net eval roots lo hi wireVal' wireLvl' rp₂.1 rp₂.2
    else
      return ⟨lo, hi, wireVal, wireLvl, pending⟩
termination_by ∑ w : Fin N, (net.length - wireLvl w)
decreasing_by
  have hlu : wireLvl c.u + 1 ≤ nextActiveLvl net c.u (wireLvl c.u + 1) :=
    (nextActiveLvl_bounds net c.u (wireLvl c.u + 1) (by omega)).1
  have hlv : wireLvl c.v + 1 ≤ nextActiveLvl net c.v (wireLvl c.v + 1) :=
    (nextActiveLvl_bounds net c.v (wireLvl c.v + 1) (by omega)).1
  refine Finset.sum_lt_sum (fun w _ => ?_) ⟨c.u, Finset.mem_univ _, ?_⟩
  · split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · omega
  · rw [dite_eq_left rfl]; omega

/-! ## Potential bounds for `ColeInv` -/

private theorem nodup_of_map_nodup {α β : Type*} {f : α → β} {L : List α}
    (h : (L.map f).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

private theorem eq_of_map_nodup {α β : Type*} {f : α → β} {L : List α}
    (h : (L.map f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (heq : f a = f b) : a = b := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact h.1 (heq ▸ List.mem_map_of_mem hb')
    · exfalso; exact h.1 (heq.symm ▸ List.mem_map_of_mem ha')
    · exact ih h.2 ha' hb'

private theorem sum_pow_four_lt (k : ℕ) :
    3 * (∑ m ∈ Finset.range k, 4 ^ m) + 1 = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem active_wires_nodup_and_sum {N : ℕ} {α : Type*} {net : ComparatorNet N}
    {x₀ : Fin N → α} {eval : α → ℝ → ℝ} {roots : α → α → List ℝ} {dec : ℝ → TimeM ℕ Bool}
    {lo₀ hi₀ : ℝ} {st : ColeState N α}
    (hvalid : NetValid net) (hinv : ColeInv net x₀ eval roots dec lo₀ hi₀ st) :
    let actWires := st.active.flatMap fun c => [c.u, c.v]
    actWires.Nodup ∧
    2 * st.active.length ≤ N ∧
    (∑ w ∈ actWires.toFinset, 4 ^ (net.length - st.wireLvl w)) =
      2 * (st.active.map fun c => 4 ^ (net.length - c.lvl)).sum := by
  have hvalid' := (netValid_iff net).mp hvalid
  have hpair_disj : ∀ c₁ ∈ st.active, ∀ c₂ ∈ st.active,
      c₁ ≠ c₂ → c₁.u ≠ c₂.u ∧ c₁.u ≠ c₂.v ∧ c₁.v ≠ c₂.u ∧ c₁.v ≠ c₂.v := by
    intro c₁ h1 c₂ h2 hne
    obtain ⟨hl1, hm1, hu1, hv1, _⟩ := hinv.active_valid c₁ h1
    obtain ⟨hl2, hm2, hu2, hv2, _⟩ := hinv.active_valid c₂ h2
    have huv_ne1 : c₁.u ≠ c₂.u := fun heq => hne (eq_of_map_nodup hinv.active_nodup h1 h2 heq)
    have hlayer := fun (l : ℕ) (hl : l < net.length) => hvalid' net[l] (List.getElem_mem hl)
    refine ⟨huv_ne1, ?_, ?_, ?_⟩
    · intro heq
      have hlv : c₁.lvl = c₂.lvl := by rw [← hu1, ← hv2, heq]
      have hm2' : (c₂.u, c₂.v) ∈ net[c₁.lvl] := by simpa [hlv] using hm2
      exact (layer_pair_unique (hlayer c₁.lvl hl1) hm1 hm2').2.2 heq
    · intro heq
      have hlv : c₁.lvl = c₂.lvl := by rw [← hv1, ← hu2, heq]
      have hm2' : (c₂.u, c₂.v) ∈ net[c₁.lvl] := by simpa [hlv] using hm2
      exact (layer_pair_unique (hlayer c₁.lvl hl1) hm2' hm1).2.2 heq.symm
    · intro heq
      have hlv : c₁.lvl = c₂.lvl := by rw [← hv1, ← hv2, heq]
      have hm2' : (c₂.u, c₂.v) ∈ net[c₁.lvl] := by simpa [hlv] using hm2
      exact huv_ne1 ((layer_pair_unique (hlayer c₁.lvl hl1) hm1 hm2').2.1 heq)
  have hnd : (st.active.flatMap fun c => [c.u, c.v]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨hl, hm, _⟩ := hinv.active_valid c hc
      have hne := pair_ne_of_layerValid (hvalid' net[c.lvl] (List.getElem_mem hl)) hm
      simp [hne]
    · have hpw : st.active.Pairwise (· ≠ ·) := nodup_of_map_nodup hinv.active_nodup
      refine hpw.imp_of_mem fun {c₁ c₂} h1 h2 hne => ?_
      obtain ⟨d1, d2, d3, d4⟩ := hpair_disj c₁ h1 c₂ h2 hne
      intro w hw1 hw2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact d1 h
      · exact d2 h
      · exact d3 h
      · exact d4 h
  have hlen : (st.active.flatMap fun c => [c.u, c.v]).length = 2 * st.active.length := by
    induction st.active with
    | nil => simp
    | cons c cs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil]; omega
  have hleN : 2 * st.active.length ≤ N := by
    rw [← hlen, ← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hsum : (∑ w ∈ (st.active.flatMap fun c => [c.u, c.v]).toFinset,
      4 ^ (net.length - st.wireLvl w)) =
      2 * (st.active.map fun c => 4 ^ (net.length - c.lvl)).sum := by
    have haux : ∀ (L : List (ActiveGate N)),
        (L.flatMap fun c => [c.u, c.v]).Nodup →
        (∀ c ∈ L, st.wireLvl c.u = c.lvl ∧ st.wireLvl c.v = c.lvl) →
        (∑ w ∈ (L.flatMap fun c => [c.u, c.v]).toFinset, 4 ^ (net.length - st.wireLvl w)) =
          2 * (L.map fun c => 4 ^ (net.length - c.lvl)).sum := by
      intro L hndL hlvL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hndL
        obtain ⟨⟨hne, hu_out⟩, hv_out, hnd_cs⟩ := hndL
        obtain ⟨hu_eq, hv_eq⟩ := hlvL c List.mem_cons_self
        have ih' := ih hnd_cs fun g hg => hlvL g (List.mem_cons_of_mem c hg)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.toFinset_cons,
          List.map_cons, List.sum_cons]
        rw [Finset.sum_insert (by simp [hne, hu_out]), Finset.sum_insert (by simp [hv_out]),
          hu_eq, hv_eq, ih']
        omega
    exact haux st.active hnd fun c hc => by
      obtain ⟨_, _, hu, hv, _⟩ := hinv.active_valid c hc; exact ⟨hu, hv⟩
  exact ⟨hnd, hleN, hsum⟩

/-- Key Cole (1987) wire-potential lemma: when every active gate has at least one remaining root,
`wirePot D st ≤ 3 * rootPot D st`, and hence `colePot D st ≤ 4 * rootPot D st`. -/
theorem colePot_le_four_mul_rootPot {N : ℕ} {α : Type*} {net : ComparatorNet N}
    {x₀ : Fin N → α} {eval : α → ℝ → ℝ} {roots : α → α → List ℝ} {dec : ℝ → TimeM ℕ Bool}
    {lo₀ hi₀ : ℝ} {st : ColeState N α}
    (hvalid : NetValid net) (hinv : ColeInv net x₀ eval roots dec lo₀ hi₀ st)
    (hnonempty : ∀ c ∈ st.active, 1 ≤ c.roots.length) :
    colePot net.length st ≤ 4 * rootPot net.length st := by
  have hvalid' := (netValid_iff net).mp hvalid
  set D := net.length
  set actWires := (st.active.flatMap fun c => [c.u, c.v]).toFinset
  set U := Finset.univ.filter fun w : Fin N => st.wireLvl w < D
  have hact_sub : actWires ⊆ U := by
    intro w hw
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [List.mem_toFinset, List.mem_flatMap] at hw
    obtain ⟨c, hc, hwc⟩ := hw
    obtain ⟨hl, _, hu, hv, _⟩ := hinv.active_valid c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwc
    rcases hwc with rfl | rfl <;> omega
  set B := U \ actWires
  have hwire_split : wirePot D st =
      (∑ w ∈ actWires, 4 ^ (D - st.wireLvl w)) + ∑ w ∈ B, 4 ^ (D - st.wireLvl w) := by
    have hU_eq : wirePot D st = ∑ w ∈ U, 4 ^ (D - st.wireLvl w) := by
      unfold wirePot; rw [Finset.sum_filter]
    rw [hU_eq, ← Finset.sum_union (Finset.disjoint_sdiff (s := actWires) (t := U)),
      Finset.union_sdiff_of_subset hact_sub]
  -- Every `w ∈ B` has a unique partner `p` at `st.wireLvl w` with `st.wireLvl p < st.wireLvl w`.
  have hpartner : ∀ w (hw : w ∈ B), ∃ p : Fin N,
      st.wireLvl p < st.wireLvl w ∧
      ((w, p) ∈ net[st.wireLvl w]'(Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 ∨
       (p, w) ∈ net[st.wireLvl w]'(Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2) := by
    intro w hw
    have hwU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have hwA : w ∉ actWires := (Finset.mem_sdiff.mp hw).2
    have hne_none := hinv.non_idle w hwU
    cases hg : gateOfLayer net[st.wireLvl w] w with
    | none => exact absurd hg hne_none
    | some pair =>
      obtain ⟨p, isMin⟩ := pair
      have hv := hvalid' net[st.wireLvl w] (List.getElem_mem hwU)
      have hpair : (w, p) ∈ net[st.wireLvl w] ∨ (p, w) ∈ net[st.wireLvl w] := by
        cases isMin
        · exact Or.inr ((gateOfLayer_eq_some_false_iff hv w p).mp hg)
        · exact Or.inl ((gateOfLayer_eq_some_true_iff hv w p).mp hg)
      have hsync : st.wireLvl w < st.wireLvl p → False := by
        intro hgt
        rcases hpair with hm | hm
        · have := (hinv.partner_sync (st.wireLvl w) hwU w p hm).mpr hgt; omega
        · have := (hinv.partner_sync (st.wireLvl w) hwU p w hm).mp hgt; omega
      have hne_lvl : st.wireLvl p ≠ st.wireLvl w := by
        intro heq
        rcases hpair with hm | hm
        · obtain ⟨c, hc, _, hcu, _⟩ := hinv.active_complete (st.wireLvl w) hwU w p hm rfl heq
          apply hwA; rw [List.mem_toFinset, List.mem_flatMap]
          exact ⟨c, hc, by simp [hcu]⟩
        · obtain ⟨c, hc, _, _, hcv⟩ := hinv.active_complete (st.wireLvl w) hwU p w hm heq rfl
          apply hwA; rw [List.mem_toFinset, List.mem_flatMap]
          exact ⟨c, hc, by simp [hcv]⟩
      have hle_lvl : st.wireLvl p ≤ st.wireLvl w := Nat.le_of_not_lt hsync
      exact ⟨p, by omega, hpair⟩
  -- Inject `B` into `S := {(p, l) | p ∈ U ∧ st.wireLvl p < l < D}` via `w ↦ (partner w, wireLvl w)`
  let partnerFn (w : Fin N) : Fin N :=
    if hw : w ∈ B then (hpartner w hw).choose else w
  let S : Finset (Fin N × ℕ) :=
    U.biUnion fun p => ((Finset.range D).filter (fun l => st.wireLvl p < l)).map
      ⟨fun l => (p, l), fun _ _ h => congrArg Prod.snd h⟩
  have hB_le_S : ∑ w ∈ B, 4 ^ (D - st.wireLvl w) ≤ ∑ pl ∈ S, 4 ^ (D - pl.2) := by
    have hinj : Set.InjOn (fun w : Fin N => (partnerFn w, st.wireLvl w)) ↑B := by
      intro w₁ hw1 w₂ hw2 heq
      have hlv_eq : st.wireLvl w₁ = st.wireLvl w₂ := congrArg Prod.snd heq
      have hp_eq : partnerFn w₁ = partnerFn w₂ := congrArg Prod.fst heq
      have hw1B : w₁ ∈ B := hw1
      have hw2B : w₂ ∈ B := hw2
      have h1 := (hpartner w₁ hw1B).choose_spec
      have h2 := (hpartner w₂ hw2B).choose_spec
      have hp1 : partnerFn w₁ = (hpartner w₁ hw1B).choose := dite_eq_left hw1B
      have hp2 : partnerFn w₂ = (hpartner w₂ hw2B).choose := dite_eq_left hw2B
      set p := partnerFn w₁
      have hp_eq' : (hpartner w₂ hw2B).choose = p := hp2.symm.trans hp_eq.symm
      have hwU1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw1B).1).2
      have hv := hvalid' net[st.wireLvl w₁] (List.getElem_mem hwU1)
      have hm1 : (w₁, p) ∈ net[st.wireLvl w₁] ∨ (p, w₁) ∈ net[st.wireLvl w₁] := by
        simpa [p, hp1] using h1.2
      have hm2 : (w₂, p) ∈ net[st.wireLvl w₁] ∨ (p, w₂) ∈ net[st.wireLvl w₁] := by
        have := h2.2; rw [hp_eq'] at this; simpa [hlv_eq] using this
      rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
      · exact (layer_pair_unique hv h1' h2').2.1 rfl
      · exact absurd rfl (layer_pair_unique hv h2' h1').2.2
      · exact absurd rfl (layer_pair_unique hv h1' h2').2.2
      · exact (layer_pair_unique hv h1' h2').1 rfl
    have hsub : B.image (fun w => (partnerFn w, st.wireLvl w)) ⊆ S := by
      intro pl hpl
      rw [Finset.mem_image] at hpl
      obtain ⟨w, hw, rfl⟩ := hpl
      have hwU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hlt_p := (hpartner w hw).choose_spec.1
      have hp_eq : partnerFn w = (hpartner w hw).choose := dite_eq_left hw
      have hlt_p' : st.wireLvl (partnerFn w) < st.wireLvl w := by rw [hp_eq]; exact hlt_p
      rw [Finset.mem_biUnion]
      refine ⟨partnerFn w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      rw [Finset.mem_map]
      exact ⟨st.wireLvl w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwU, hlt_p'⟩, rfl⟩
    calc ∑ w ∈ B, 4 ^ (D - st.wireLvl w)
        = ∑ pl ∈ B.image (fun w => (partnerFn w, st.wireLvl w)), 4 ^ (D - pl.2) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ pl ∈ S, 4 ^ (D - pl.2) := Finset.sum_le_sum_of_subset hsub
  have hS_le : 3 * (∑ pl ∈ S, 4 ^ (D - pl.2)) ≤ wirePot D st := by
    have hdisj : Set.PairwiseDisjoint (↑U : Set (Fin N))
        (fun p => ((Finset.range D).filter (fun l => st.wireLvl p < l)).map
          ⟨fun l => (p, l), fun _ _ h => congrArg Prod.snd h⟩) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro pl h1 h2
      rw [Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      exact hne (congrArg Prod.fst h2').symm
    have hS_eq : ∑ pl ∈ S, 4 ^ (D - pl.2) =
        ∑ p ∈ U, ∑ l ∈ (Finset.range D).filter (fun l => st.wireLvl p < l), 4 ^ (D - l) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_map]; rfl
    have hU_eq : wirePot D st = ∑ p ∈ U, 4 ^ (D - st.wireLvl p) := by
      unfold wirePot; rw [Finset.sum_filter]
    rw [hS_eq, hU_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpU := (Finset.mem_filter.mp hp).2
    have hbij : ∑ l ∈ (Finset.range D).filter (fun l => st.wireLvl p < l), 4 ^ (D - l) ≤
        ∑ m ∈ Finset.range (D - st.wireLvl p), 4 ^ m := by
      have hinj : ∀ a ∈ (Finset.range D).filter (fun l => st.wireLvl p < l),
          ∀ b ∈ (Finset.range D).filter (fun l => st.wireLvl p < l),
          D - a = D - b → a = b := by
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        omega
      calc ∑ l ∈ (Finset.range D).filter (fun l => st.wireLvl p < l), 4 ^ (D - l)
          = ∑ m ∈ ((Finset.range D).filter (fun l => st.wireLvl p < l)).image (fun l => D - l),
              4 ^ m := by rw [Finset.sum_image hinj]
        _ ≤ ∑ m ∈ Finset.range (D - st.wireLvl p), 4 ^ m := by
            refine Finset.sum_le_sum_of_subset fun m hm => ?_
            rw [Finset.mem_image] at hm; obtain ⟨l, hl, rfl⟩ := hm
            have hl1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
            have hl2 := (Finset.mem_filter.mp hl).2
            exact Finset.mem_range.mpr (by omega)
    have hgeom := sum_pow_four_lt (D - st.wireLvl p)
    omega
  have hact_sum : (∑ w ∈ actWires, 4 ^ (D - st.wireLvl w)) =
      2 * (st.active.map fun c => 4 ^ (D - c.lvl)).sum :=
    (active_wires_nodup_and_sum hvalid hinv).2.2
  have hact_le_roots : (st.active.map fun c => 4 ^ (D - c.lvl)).sum ≤ rootPot D st := by
    unfold rootPot
    have haux : ∀ L : List (ActiveGate N), (∀ c ∈ L, 1 ≤ c.roots.length) →
        (L.map fun c => 4 ^ (D - c.lvl)).sum ≤
          (L.map fun c => c.roots.length * 4 ^ (D - c.lvl)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hc := hL c List.mem_cons_self
        have ih' := ih fun g hg => hL g (List.mem_cons_of_mem c hg)
        have hmul : 4 ^ (D - c.lvl) ≤ c.roots.length * 4 ^ (D - c.lvl) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    exact haux st.active hnonempty
  unfold colePot
  omega

/-! ## Single-step drain invariant, potential monotonicity, and time bound -/

theorem drainLoop_spec {N : ℕ} {α : Type*} (net : ComparatorNet N)
    (hvalid : NetValid net) (x₀ : Fin N → α) (eval : α → ℝ → ℝ) (roots : α → α → List ℝ)
    (dec : ℝ → TimeM ℕ Bool) (lo₀ hi₀ : ℝ)
    (hroots_len : ∀ a b, (roots a b).length ≤ 2)
    (hroots_const : ∀ a b l r, lo₀ ≤ l → l < r → r ≤ hi₀ →
      (∀ x ∈ roots a b, ¬(l < x ∧ x < r)) → OrderConstantOn eval a b l r) :
    ∀ (rem : ℕ) (lo hi : ℝ) (wireVal : Fin N → α) (wireLvl : Fin N → ℕ)
      (ready pending : List (ActiveGate N)),
      remWires net.length (⟨lo, hi, wireVal, wireLvl, ready ++ pending⟩ : ColeState N α) = rem →
      ColeInv net x₀ eval roots dec lo₀ hi₀ ⟨lo, hi, wireVal, wireLvl, ready ++ pending⟩ →
      (∀ c ∈ ready, c.roots = []) →
      (∀ c ∈ pending, 1 ≤ c.roots.length) →
      let res := drainLoop net eval roots lo hi wireVal wireLvl ready pending
      ColeInv net x₀ eval roots dec lo₀ hi₀ res.ret ∧
      res.ret.lo = lo ∧ res.ret.hi = hi ∧
      (∀ c ∈ res.ret.active, 1 ≤ c.roots.length) ∧
      colePot net.length res.ret ≤
        colePot net.length ⟨lo, hi, wireVal, wireLvl, ready ++ pending⟩ ∧
      remWires net.length res.ret ≤ rem ∧
      res.time ≤ 2 * (rem - remWires net.length res.ret) := by
  have hvalid' := (netValid_iff net).mp hvalid
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro lo hi wireVal wireLvl ready pending hrem hinv hready_nil hpend_pos
    cases ready with
    | nil =>
      dsimp only
      unfold drainLoop
      simp only [List.nil_append] at hinv hrem ⊢
      rw [ret_pure, time_pure]
      exact ⟨hinv, rfl, rfl, hpend_pos, le_rfl, hrem.le, Nat.zero_le _⟩
    | cons c rest =>
      dsimp only
      unfold drainLoop
      obtain ⟨hlc, hmem_c, hlu_eq, hlv_eq, _, _, hroots_c⟩ :=
        hinv.active_valid c (List.mem_append_left pending List.mem_cons_self)
      dsimp only at hlu_eq hlv_eq
      have hc_nil : c.roots = [] := hready_nil c List.mem_cons_self
      have hcond : wireLvl c.u < net.length ∧ wireLvl c.v < net.length := ⟨by omega, by omega⟩
      rw [dite_eq_left hcond]
      simp only [ret_bind, time_bind, time_tick]
      have hlayer_c := hvalid' net[c.lvl] (List.getElem_mem hlc)
      have huv_ne : c.u ≠ c.v := pair_ne_of_layerValid hlayer_c hmem_c
      have hconst_c : OrderConstantOn eval (wireVal c.u) (wireVal c.v) lo hi :=
        hroots_const _ _ lo hi hinv.lo_ge hinv.lo_lt_hi hinv.hi_le fun r hr ⟨hr1, hr2⟩ => by
          have := hroots_c r hr hr1 hr2; rw [hc_nil] at this; cases this
      set mid := (lo + hi) / 2
      set swap := decide (eval (wireVal c.v) mid < eval (wireVal c.u) mid)
      set wireVal' : Fin N → α := fun w =>
        if w = c.u then (if swap then wireVal c.v else wireVal c.u)
        else if w = c.v then (if swap then wireVal c.u else wireVal c.v)
        else wireVal w
      set lu := nextActiveLvl net c.u (wireLvl c.u + 1)
      set lv := nextActiveLvl net c.v (wireLvl c.v + 1)
      set wireLvl' : Fin N → ℕ := fun w =>
        if w = c.u then lu else if w = c.v then lv else wireLvl w
      have hlu_b := nextActiveLvl_bounds net c.u (wireLvl c.u + 1) (by omega)
      have hlv_b := nextActiveLvl_bounds net c.v (wireLvl c.v + 1) (by omega)
      set gU := maybeActivate net roots lo hi wireVal' wireLvl' c.u none
      set gV := maybeActivate net roots lo hi wireVal' wireLvl' c.v (some c.u)
      -- Collect newly activated gates (0, 1, or 2)
      let newList : List (ActiveGate N) := gU.toList ++ gV.toList
      set rp₁ := insertMaybe gU (rest, pending)
      set rp₂ := insertMaybe gV rp₁
      have hpart₁ := insertMaybe_spec gU (rest, pending)
        (fun g hg => hready_nil g (List.mem_cons_of_mem c hg)) hpend_pos
      have hpart₂ := insertMaybe_spec gV rp₁ hpart₁.2.1 hpart₁.2.2
      have hperm_act : (rp₂.1 ++ rp₂.2).Perm (newList ++ (rest ++ pending)) := by
        have h1 : (rp₂.1 ++ rp₂.2).Perm (gV.toList ++ (gU.toList ++ (rest ++ pending))) :=
          hpart₂.1.trans (List.Perm.append_left gV.toList hpart₁.1)
        have h2 : (gV.toList ++ gU.toList).Perm (gU.toList ++ gV.toList) :=
          List.perm_append_comm
        simpa [newList, List.append_assoc] using
          h1.trans (by simpa [List.append_assoc] using List.Perm.append_right (rest ++ pending) h2)
      have hready₂_nil : ∀ g ∈ rp₂.1, g.roots = [] := hpart₂.2.1
      have hpend₂_pos : ∀ g ∈ rp₂.2, 1 ≤ g.roots.length := hpart₂.2.2
      set st' : ColeState N α := ⟨lo, hi, wireVal', wireLvl', rp₂.1 ++ rp₂.2⟩
      -- Helper for `maybeActivate` correctness
      have hmaybe_spec : ∀ (w : Fin N) (skip : Option (Fin N)) (g : ActiveGate N),
          maybeActivate net roots lo hi wireVal' wireLvl' w skip = some g →
          ∃ hl : g.lvl < net.length,
            (g.u, g.v) ∈ net[g.lvl] ∧
            wireLvl' g.u = g.lvl ∧ wireLvl' g.v = g.lvl ∧
            (g.u = w ∨ g.v = w) ∧
            g.roots.length ≤ 2 ∧
            (∀ r ∈ g.roots, lo < r ∧ r < hi) ∧
            (∀ r ∈ roots (wireVal' g.u) (wireVal' g.v), lo < r → r < hi → r ∈ g.roots) := by
        intro w skip g hg
        unfold maybeActivate at hg
        dsimp only at hg
        by_cases hlt : wireLvl' w < net.length
        · rw [dite_eq_left hlt] at hg
          cases hgt : gateOfLayer net[wireLvl' w] w with
          | none => rw [hgt] at hg; cases hg
          | some pair =>
            obtain ⟨p, isMin⟩ := pair
            rw [hgt] at hg; dsimp only at hg
            by_cases hcond_p : wireLvl' p = wireLvl' w ∧ skip ≠ some p
            · rw [ite_eq_left hcond_p] at hg
              injection hg with hg_eq; subst hg_eq
              have hlv_w := hvalid' net[wireLvl' w] (List.getElem_mem hlt)
              have hpair_mem : ((if isMin then w else p), (if isMin then p else w)) ∈
                  net[wireLvl' w] := by
                cases isMin
                · exact (gateOfLayer_eq_some_false_iff hlv_w w p).mp hgt
                · exact (gateOfLayer_eq_some_true_iff hlv_w w p).mp hgt
              refine ⟨hlt, hpair_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · cases isMin <;> simp [makeGate, hcond_p.1]
              · cases isMin <;> simp [makeGate, hcond_p.1]
              · cases isMin <;> simp [makeGate]
              · exact (List.length_filter_le _ _).trans (hroots_len _ _)
              · intro r hr; exact of_decide_eq_true (List.mem_filter.mp hr).2
              · intro r hr hr1 hr2; exact List.mem_filter.mpr ⟨hr, decide_eq_true ⟨hr1, hr2⟩⟩
            · rw [ite_eq_right hcond_p] at hg; cases hg
        · rw [dite_eq_right hlt] at hg; cases hg
      -- Prove `ColeInv` on `st'`
      have hinv' : ColeInv net x₀ eval roots dec lo₀ hi₀ st' := by
        have hrest_disj : ∀ g ∈ rest ++ pending, g.u ≠ c.u ∧ g.u ≠ c.v ∧ g.v ≠ c.u ∧ g.v ≠ c.v := by
          intro g hg
          have hnd_u : (c.u :: (rest ++ pending).map ActiveGate.u).Nodup := by
            simpa using hinv.active_nodup
          have hgu_ne : g.u ≠ c.u := fun heq =>
            (List.nodup_cons.mp hnd_u).1 (heq ▸ List.mem_map_of_mem hg)
          obtain ⟨hlg, hmg, hgu_lv, hgv_lv, _⟩ :=
            hinv.active_valid g (List.mem_cons_of_mem c hg)
          refine ⟨hgu_ne, ?_, ?_, ?_⟩
          · intro heq
            have hglv : g.lvl = c.lvl := by rw [← hgu_lv, ← hlv_eq, heq]
            have hmg' : (g.u, g.v) ∈ net[c.lvl] := by simpa [hglv] using hmg
            exact (layer_pair_unique hlayer_c hmg' hmem_c).2.2 heq
          · intro heq
            have hglv : g.lvl = c.lvl := by rw [← hgv_lv, ← hlu_eq, heq]
            have hmg' : (g.u, g.v) ∈ net[c.lvl] := by simpa [hglv] using hmg
            exact (layer_pair_unique hlayer_c hmem_c hmg').2.2 heq.symm
          · intro heq
            have hglv : g.lvl = c.lvl := by rw [← hgv_lv, ← hlv_eq, heq]
            have hmg' : (g.u, g.v) ∈ net[c.lvl] := by simpa [hglv] using hmg
            exact hgu_ne ((layer_pair_unique hlayer_c hmg' hmem_c).2.1 heq)
        refine ⟨hinv.lo_ge, hinv.lo_lt_hi, hinv.hi_le, hinv.dec_lo, hinv.dec_hi, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro w; dsimp only [st', wireLvl']; split_ifs
          · exact hlu_b.2
          · exact hlv_b.2
          · exact hinv.lvl_le w
        · intro w hw
          dsimp only [st', wireLvl'] at hw ⊢
          by_cases h1 : w = c.u
          · subst h1; simp only [↓reduceIte] at hw ⊢
            exact nextActiveLvl_active net c.u (wireLvl c.u + 1) hw
          · by_cases h2 : w = c.v
            · subst h2; simp only [h1, ↓reduceIte] at hw ⊢
              exact nextActiveLvl_active net c.v (wireLvl c.v + 1) hw
            · simp only [h1, h2, ↓reduceIte] at hw ⊢
              exact hinv.non_idle w hw
        · intro l hl u v huv
          dsimp only [st', wireLvl']
          have hsync_old := hinv.partner_sync l hl u v huv
          have hstep_w : ∀ w, (w = c.u ∨ w = c.v) →
              ∀ p, ((w, p) ∈ net[l] ∨ (p, w) ∈ net[l]) →
                (l < (if w = c.u then lu else if w = c.v then lv else wireLvl w) ↔
                  l < wireLvl w + 1) := by
            intro w hw p hp
            have hne_none : gateOfLayer net[l] w ≠ none := by
              intro hnone
              have hnot := (gateOfLayer_eq_none_iff net[l] w).mp hnone
              rcases hp with h | h
              · exact (hnot (w, p) h).1 rfl
              · exact (hnot (p, w) h).2 rfl
            rcases hw with rfl | rfl
            · rw [ite_eq_left rfl]
              constructor
              · intro hlt_lu
                by_contra hge; push Not at hge
                exact hne_none
                  (nextActiveLvl_none_between net c.u (wireLvl c.u + 1) l hl hge hlt_lu)
              · intro hlt1; omega
            · rw [ite_eq_right huv_ne.symm, ite_eq_left rfl]
              constructor
              · intro hlt_lv
                by_contra hge; push Not at hge
                exact hne_none
                  (nextActiveLvl_none_between net c.v (wireLvl c.v + 1) l hl hge hlt_lv)
              · intro hlt1; omega
          by_cases hu : u = c.u ∨ u = c.v
          · rw [hstep_w u hu v (Or.inl huv)]
            by_cases hv : v = c.u ∨ v = c.v
            · rw [hstep_w v hv u (Or.inr huv)]
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
            · have hv1 : v ≠ c.u := fun h => hv (Or.inl h)
              have hv2 : v ≠ c.v := fun h => hv (Or.inr h)
              rw [ite_eq_right hv1, ite_eq_right hv2]
              have hne_l : l ≠ c.lvl := by
                intro heq; subst heq
                rcases hu with rfl | rfl
                · exact hv2 ((layer_pair_unique hlayer_c huv hmem_c).1 rfl)
                · exact absurd rfl (layer_pair_unique hlayer_c huv hmem_c).2.2
              have hiff : l < wireLvl u + 1 ↔ l < wireLvl u := by
                rcases hu with rfl | rfl <;> omega
              exact hiff.trans hsync_old
          · have hu1 : u ≠ c.u := fun h => hu (Or.inl h)
            have hu2 : u ≠ c.v := fun h => hu (Or.inr h)
            rw [ite_eq_right hu1, ite_eq_right hu2]
            by_cases hv : v = c.u ∨ v = c.v
            · rw [hstep_w v hv u (Or.inr huv)]
              have hne_l : l ≠ c.lvl := by
                intro heq; subst heq
                rcases hv with rfl | rfl
                · exact absurd rfl (layer_pair_unique hlayer_c hmem_c huv).2.2
                · exact hu1 ((layer_pair_unique hlayer_c huv hmem_c).2.1 rfl)
              have hiff : l < wireLvl v ↔ l < wireLvl v + 1 := by
                rcases hv with rfl | rfl <;> omega
              exact hsync_old.trans hiff
            · have hv1 : v ≠ c.u := fun h => hv (Or.inl h)
              have hv2 : v ≠ c.v := fun h => hv (Or.inr h)
              rw [ite_eq_right hv1, ite_eq_right hv2]; exact hsync_old
        · intro ε hε1 hε2 w
          dsimp only [st', wireVal', wireLvl']
          have hmid := orderConstantOn_eval_mid hconst_c hinv.lo_lt_hi
          by_cases h1 : w = c.u
          · subst h1; simp only [↓reduceIte]
            rw [applyNet_take_eq_of_idle net _ c.u (wireLvl c.u + 1) lu hlu_b.1 hlu_b.2
              (fun k hk hk1 hk2 => nextActiveLvl_none_between net c.u _ k hk hk1 hk2),
              applyNet_take_succ net _ (by omega : wireLvl c.u < net.length)]
            have hmem' : (c.u, c.v) ∈ net[wireLvl c.u]'(by omega) := by simpa [hlu_eq] using hmem_c
            have hvl' : LayerValid (net[wireLvl c.u]'(by omega)) := by simpa [hlu_eq] using hlayer_c
            rw [(applyLayer_mem_pair hvl' _ hmem').1,
              ← hinv.sim_eq ε hε1 hε2 c.u,
              show wireLvl c.u = wireLvl c.v by omega,
              ← hinv.sim_eq ε hε1 hε2 c.v]
            dsimp only [swap]
            by_cases hs : eval (wireVal c.v) mid < eval (wireVal c.u) mid
            · simp only [decide_eq_true hs, ↓reduceIte, min_eq_right (hmid.1 hs ε hε1 hε2)]
            · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                min_eq_left (hmid.2 hs ε hε1 hε2)]
          · by_cases h2 : w = c.v
            · subst h2; simp only [h1, ↓reduceIte]
              rw [applyNet_take_eq_of_idle net _ c.v (wireLvl c.v + 1) lv hlv_b.1 hlv_b.2
                (fun k hk hk1 hk2 => nextActiveLvl_none_between net c.v _ k hk hk1 hk2),
                applyNet_take_succ net _ (by omega : wireLvl c.v < net.length)]
              have hmem' : (c.u, c.v) ∈ net[wireLvl c.v]'(by omega) := by
                simpa [hlv_eq] using hmem_c
              have hvl' : LayerValid (net[wireLvl c.v]'(by omega)) := by
                simpa [hlv_eq] using hlayer_c
              rw [(applyLayer_mem_pair hvl' _ hmem').2,
                ← hinv.sim_eq ε hε1 hε2 c.v,
                show wireLvl c.v = wireLvl c.u by omega,
                ← hinv.sim_eq ε hε1 hε2 c.u]
              dsimp only [swap]
              by_cases hs : eval (wireVal c.v) mid < eval (wireVal c.u) mid
              · simp only [decide_eq_true hs, ↓reduceIte, max_eq_left (hmid.1 hs ε hε1 hε2)]
              · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                  max_eq_right (hmid.2 hs ε hε1 hε2)]
            · simp only [h1, h2, ↓reduceIte]; exact hinv.sim_eq ε hε1 hε2 w
        · obtain ⟨σ, hσ⟩ := hinv.perm_val
          dsimp only at hσ
          by_cases hs : swap = true
          · refine ⟨(Equiv.swap c.u c.v).trans σ, ?_⟩
            funext w; dsimp only [st', wireVal', Function.comp_apply, Equiv.trans_apply]
            rw [hs, hσ]; by_cases h1 : w = c.u
            · subst h1; simp [Equiv.swap_apply_left]
            · by_cases h2 : w = c.v
              · subst h2; simp [h1, Equiv.swap_apply_right]
              · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
          · refine ⟨σ, ?_⟩
            funext w; dsimp only [st', wireVal', Function.comp_apply]
            rw [Bool.eq_false_iff.mpr hs, hσ]
            by_cases h1 : w = c.u
            · subst h1; simp
            · by_cases h2 : w = c.v
              · subst h2; simp [h1]
              · simp [h1, h2]
        · intro g hg
          have hg' := hperm_act.mem_iff.mp hg
          rw [List.mem_append] at hg'
          rcases hg' with hnew | hold
          · rw [List.mem_append, Option.mem_toList, Option.mem_toList] at hnew
            rcases hnew with hgu | hgv
            · obtain ⟨hl, hm, h1, h2, _, h3, h4, h5⟩ := hmaybe_spec c.u none g hgu
              exact ⟨hl, hm, h1, h2, h3, h4, h5⟩
            · obtain ⟨hl, hm, h1, h2, _, h3, h4, h5⟩ := hmaybe_spec c.v (some c.u) g hgv
              exact ⟨hl, hm, h1, h2, h3, h4, h5⟩
          · obtain ⟨d1, d2, d3, d4⟩ := hrest_disj g hold
            obtain ⟨hl, hm, h1, h2, h3, h4, h5⟩ := hinv.active_valid g (List.mem_cons_of_mem c hold)
            refine ⟨hl, hm, ?_, ?_, h3, h4, ?_⟩
            · dsimp only [st', wireLvl']; rw [ite_eq_right d1, ite_eq_right d2]; exact h1
            · dsimp only [st', wireLvl']; rw [ite_eq_right d3, ite_eq_right d4]; exact h2
            · intro r hr hr1 hr2
              have hvu : wireVal' g.u = wireVal g.u := by
                dsimp only [wireVal']; rw [ite_eq_right d1, ite_eq_right d2]
              have hvv : wireVal' g.v = wireVal g.v := by
                dsimp only [wireVal']; rw [ite_eq_right d3, ite_eq_right d4]
              dsimp only [st'] at hr
              rw [hvu, hvv] at hr; exact h5 r hr hr1 hr2
        · -- `active_nodup` via `hperm_act`
          rw [(hperm_act.map ActiveGate.u).nodup_iff, List.map_append, List.nodup_append]
          have hnd_old : ((rest ++ pending).map ActiveGate.u).Nodup :=
            (List.nodup_cons.mp (by simpa using hinv.active_nodup)).2
          have hnew_not_old : ∀ g ∈ newList, g.u ∉ (rest ++ pending).map ActiveGate.u := by
            intro g hg hmem_u
            rw [List.mem_map] at hmem_u; obtain ⟨g', hg', heq_u⟩ := hmem_u
            obtain ⟨d1, d2, d3, d4⟩ := hrest_disj g' hg'
            obtain ⟨hlg', hmg', hgu', hgv', _⟩ := hinv.active_valid g' (List.mem_cons_of_mem c hg')
            rw [List.mem_append, Option.mem_toList, Option.mem_toList] at hg
            rcases hg with hgu | hgv
            · obtain ⟨hlg, hmg, h1, h2, htouch, _⟩ := hmaybe_spec c.u none g hgu
              have hlv_eq' : g.lvl = g'.lvl := by
                rw [← h1, ← heq_u]; dsimp only [wireLvl']
                rw [ite_eq_right d1, ite_eq_right d2]; exact hgu'
              have hmg'' : (g'.u, g'.v) ∈ net[g.lvl] := by simpa [hlv_eq'] using hmg'
              have hvp := (layer_pair_unique (hvalid' net[g.lvl] (List.getElem_mem hlg))
                hmg hmg'').1 heq_u.symm
              rcases htouch with hu_eq | hv_eq
              · exact d1 (heq_u.trans hu_eq)
              · exact d3 (hvp.symm.trans hv_eq)
            · obtain ⟨hlg, hmg, h1, h2, htouch, _⟩ := hmaybe_spec c.v (some c.u) g hgv
              have hlv_eq' : g.lvl = g'.lvl := by
                rw [← h1, ← heq_u]; dsimp only [wireLvl']
                rw [ite_eq_right d1, ite_eq_right d2]; exact hgu'
              have hmg'' : (g'.u, g'.v) ∈ net[g.lvl] := by simpa [hlv_eq'] using hmg'
              have hvp := (layer_pair_unique (hvalid' net[g.lvl] (List.getElem_mem hlg))
                hmg hmg'').1 heq_u.symm
              rcases htouch with hu_eq | hv_eq
              · exact d2 (heq_u.trans hu_eq)
              · exact d4 (hvp.symm.trans hv_eq)
          refine ⟨?_, hnd_old, fun u hu1 v hv2 heq => ?_⟩
          · -- `(newList.map ActiveGate.u).Nodup`
            cases hgU : gU with
            | none =>
              cases hgV : gV with
              | none => simp [newList, hgU, hgV]
              | some _ => simp [newList, hgU, hgV]
            | some gu =>
              cases hgV : gV with
              | none => simp [newList, hgU, hgV]
              | some gv =>
                dsimp only [newList]
                rw [hgU, hgV]
                simp only [Option.toList_some, List.singleton_append, List.map_cons, List.map_nil,
                  List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
                  not_false_eq_true, and_true]
                intro heq
                obtain ⟨hlu', hmu', h1u, h2u, htu, _⟩ := hmaybe_spec c.u none gu hgU
                obtain ⟨hlv', hmv', h1v, h2v, htv, _⟩ := hmaybe_spec c.v (some c.u) gv hgV
                have hl_eq : gu.lvl = gv.lvl := by rw [← h1u, ← h1v, heq]
                have hmv'' : (gv.u, gv.v) ∈ net[gu.lvl] := by simpa [hl_eq] using hmv'
                have hvp := (layer_pair_unique (hvalid' net[gu.lvl] (List.getElem_mem hlu'))
                  hmu' hmv'').1 heq
                -- `gu` touches `c.u`, `gv` touches `c.v`, and `gu = gv`, contradicting `skip = c.u`
                dsimp only [gV] at hgV
                unfold maybeActivate at hgV
                dsimp only at hgV
                by_cases hltV : wireLvl' c.v < net.length
                · rw [dite_eq_left hltV] at hgV
                  cases hgtV : gateOfLayer net[wireLvl' c.v] c.v with
                  | none => rw [hgtV] at hgV; cases hgV
                  | some pair =>
                    obtain ⟨p, isMin⟩ := pair
                    rw [hgtV] at hgV; dsimp only at hgV
                    by_cases hcondV : wireLvl' p = wireLvl' c.v ∧ some c.u ≠ some p
                    · rw [ite_eq_left hcondV] at hgV
                      injection hgV with hgv_eq
                      have hp_ne : p ≠ c.u := fun h => hcondV.2 (congrArg some h.symm)
                      have hgv_set : (gv.u = c.v ∧ gv.v = p) ∨ (gv.u = p ∧ gv.v = c.v) := by
                        cases isMin <;> simp [← hgv_eq, makeGate]
                      rcases htu with hcu | hcu <;> rcases hgv_set with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact huv_ne (hcu.symm.trans (heq.trans h1))
                      · exact hp_ne (h1.symm.trans (heq.symm.trans hcu))
                      · exact hp_ne (h2.symm.trans (hvp.symm.trans hcu))
                      · exact huv_ne (hcu.symm.trans (hvp.trans h2))
                    · rw [ite_eq_right hcondV] at hgV; cases hgV
                · rw [dite_eq_right hltV] at hgV; cases hgV
          · rw [List.mem_map] at hu1; obtain ⟨g, hg, rfl⟩ := hu1
            exact hnew_not_old g hg (heq ▸ hv2)
        · -- `active_complete`
          intro l hl u v huv hlu' hlv'
          dsimp only [st'] at hlu' hlv' ⊢
          by_cases hu_or : u = c.u ∨ v = c.u
          · have hlw : wireLvl' c.u = l := by rcases hu_or with rfl | rfl <;> assumption
            have hgl : gU ≠ none := by
              dsimp only [gU]; unfold maybeActivate; dsimp only
              rw [dite_eq_left (by omega : wireLvl' c.u < net.length)]
              rcases hu_or with heq | heq
              · have huv' : (c.u, v) ∈ net[l] := by simpa [heq] using huv
                have hgt : gateOfLayer net[wireLvl' c.u] c.u = some (v, true) := by
                  simpa [hlw] using (gateOfLayer_eq_some_true_iff
                    (hvalid' net[l] (List.getElem_mem hl)) c.u v).mpr huv'
                rw [hgt]; simp [hlw, hlv']
              · have huv' : (u, c.u) ∈ net[l] := by simpa [heq] using huv
                have hgt : gateOfLayer net[wireLvl' c.u] c.u = some (u, false) := by
                  simpa [hlw] using (gateOfLayer_eq_some_false_iff
                    (hvalid' net[l] (List.getElem_mem hl)) c.u u).mpr huv'
                rw [hgt]; simp [hlw, hlu']
            obtain ⟨gu, hgu⟩ := Option.ne_none_iff_exists'.mp hgl
            have hgu_mem : gu ∈ rp₂.1 ++ rp₂.2 :=
              hperm_act.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _
                (by simp [hgu])))
            obtain ⟨hl', hm', h1, h2, htouch, _⟩ := hmaybe_spec c.u none gu hgu
            have hl_eq : gu.lvl = l := by
              rcases htouch with ht | ht
              · rw [← h1, ht, hlw]
              · rw [← h2, ht, hlw]
            have hm'' : (gu.u, gu.v) ∈ net[l] := by simpa [hl_eq] using hm'
            have hlv_l := hvalid' net[l] (List.getElem_mem hl)
            refine ⟨gu, hgu_mem, hl_eq, ?_, ?_⟩
            · rcases hu_or with rfl | rfl <;> rcases htouch with ht | ht
              · exact ht
              · exact absurd ht.symm (layer_pair_unique hlv_l huv hm'').2.2
              · exact absurd ht (layer_pair_unique hlv_l hm'' huv).2.2
              · exact (layer_pair_unique hlv_l hm'' huv).2.1 ht
            · rcases hu_or with rfl | rfl <;> rcases htouch with ht | ht
              · exact (layer_pair_unique hlv_l hm'' huv).1 ht
              · exact absurd ht.symm (layer_pair_unique hlv_l huv hm'').2.2
              · exact absurd ht (layer_pair_unique hlv_l hm'' huv).2.2
              · exact ht
          · push Not at hu_or
            by_cases hv_or : u = c.v ∨ v = c.v
            · have hlw : wireLvl' c.v = l := by rcases hv_or with rfl | rfl <;> assumption
              have hgl : gV ≠ none := by
                dsimp only [gV]; unfold maybeActivate; dsimp only
                rw [dite_eq_left (by omega : wireLvl' c.v < net.length)]
                rcases hv_or with heq | heq
                · have huv' : (c.v, v) ∈ net[l] := by simpa [heq] using huv
                  have hgt : gateOfLayer net[wireLvl' c.v] c.v = some (v, true) := by
                    simpa [hlw] using (gateOfLayer_eq_some_true_iff
                      (hvalid' net[l] (List.getElem_mem hl)) c.v v).mpr huv'
                  rw [hgt]; simp [hlw, hlv', Ne.symm hu_or.2]
                · have huv' : (u, c.v) ∈ net[l] := by simpa [heq] using huv
                  have hgt : gateOfLayer net[wireLvl' c.v] c.v = some (u, false) := by
                    simpa [hlw] using (gateOfLayer_eq_some_false_iff
                      (hvalid' net[l] (List.getElem_mem hl)) c.v u).mpr huv'
                  rw [hgt]; simp [hlw, hlu', Ne.symm hu_or.1]
              obtain ⟨gv, hgv⟩ := Option.ne_none_iff_exists'.mp hgl
              have hgv_mem : gv ∈ rp₂.1 ++ rp₂.2 :=
                hperm_act.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _
                  (by simp [hgv])))
              obtain ⟨hl', hm', h1, h2, htouch, _⟩ := hmaybe_spec c.v (some c.u) gv hgv
              have hl_eq : gv.lvl = l := by
                rcases htouch with ht | ht
                · rw [← h1, ht, hlw]
                · rw [← h2, ht, hlw]
              have hm'' : (gv.u, gv.v) ∈ net[l] := by simpa [hl_eq] using hm'
              have hlv_l := hvalid' net[l] (List.getElem_mem hl)
              refine ⟨gv, hgv_mem, hl_eq, ?_, ?_⟩
              · rcases hv_or with rfl | rfl <;> rcases htouch with ht | ht
                · exact ht
                · exact absurd ht.symm (layer_pair_unique hlv_l huv hm'').2.2
                · exact absurd ht (layer_pair_unique hlv_l hm'' huv).2.2
                · exact (layer_pair_unique hlv_l hm'' huv).2.1 ht
              · rcases hv_or with rfl | rfl <;> rcases htouch with ht | ht
                · exact (layer_pair_unique hlv_l hm'' huv).1 ht
                · exact absurd ht.symm (layer_pair_unique hlv_l huv hm'').2.2
                · exact absurd ht (layer_pair_unique hlv_l hm'' huv).2.2
                · exact ht
            · push Not at hv_or
              have hlu_old : wireLvl u = l := by
                dsimp only [wireLvl'] at hlu'
                rw [ite_eq_right hu_or.1, ite_eq_right hv_or.1] at hlu'; exact hlu'
              have hlv_old : wireLvl v = l := by
                dsimp only [wireLvl'] at hlv'
                rw [ite_eq_right hu_or.2, ite_eq_right hv_or.2] at hlv'; exact hlv'
              obtain ⟨g, hg, hgl, hgu, hgv⟩ := hinv.active_complete l hl u v huv hlu_old hlv_old
              have hg_ne : g ≠ c := fun heq => hu_or.1 (heq ▸ hgu.symm)
              have hg_rest : g ∈ rest ++ pending := by
                rw [List.cons_append] at hg
                rcases List.mem_cons.mp hg with rfl | h
                · exact absurd rfl hg_ne
                · exact h
              exact ⟨g, hperm_act.mem_iff.mpr (List.mem_append_right _ hg_rest), hgl, hgu, hgv⟩
      -- Potential drop: `colePot D st' ≤ colePot D st` and `remWires D st' = rem - Δ`!
      have hrem_drop :
          remWires net.length st' + ((lu - wireLvl c.u) + (lv - wireLvl c.v)) = rem := by
        rw [← hrem]; unfold remWires; dsimp only [st']
        have hsum_eq : ∀ f g : Fin N → ℕ, (∀ w, w ≠ c.u → w ≠ c.v → f w = g w) →
            (∑ w : Fin N, f w) + (g c.u - f c.u) + (g c.v - f c.v) =
              (∑ w : Fin N, g w) + (f c.u - g c.u) + (f c.v - g c.v) := by
          intro f g hfg
          have hu_in : c.u ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
          have hv_in : c.v ∈ (Finset.univ : Finset (Fin N)).erase c.u :=
            Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ f hu_in, ← Finset.add_sum_erase _ g hu_in,
            ← Finset.add_sum_erase _ f hv_in, ← Finset.add_sum_erase _ g hv_in]
          have hrest_eq : ∑ w ∈ ((Finset.univ : Finset (Fin N)).erase c.u).erase c.v, f w =
              ∑ w ∈ ((Finset.univ : Finset (Fin N)).erase c.u).erase c.v, g w :=
            Finset.sum_congr rfl fun w hw =>
              hfg w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              (Finset.mem_erase.mp hw).1
          rw [hrest_eq]; omega
        have h := hsum_eq (fun w => net.length - wireLvl' w) (fun w => net.length - wireLvl w)
          fun w h1 h2 => by dsimp only [wireLvl']; simp [h1, h2]
        have hcu : wireLvl' c.u = lu := by dsimp only [wireLvl']; simp
        have hcv : wireLvl' c.v = lv := by dsimp only [wireLvl']; simp [huv_ne.symm]
        rw [hcu, hcv] at h
        omega
      have hpot_drop : colePot net.length st' ≤
          colePot net.length ⟨lo, hi, wireVal, wireLvl, (c :: rest) ++ pending⟩ := by
        set D := net.length
        have hwf_drop : wirePot D st' + 6 * 4 ^ (D - (c.lvl + 1)) ≤
            wirePot D ⟨lo, hi, wireVal, wireLvl, (c :: rest) ++ pending⟩ := by
          unfold wirePot; dsimp only [st']
          have hu_in : c.u ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
          have hv_in : c.v ∈ (Finset.univ : Finset (Fin N)).erase c.u :=
            Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ hv_in]
          conv_rhs => rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ hv_in]
          have hrest_eq :
              ∑ w ∈ ((Finset.univ : Finset (Fin N)).erase c.u).erase c.v,
                (if wireLvl' w < D then 4 ^ (D - wireLvl' w) else 0) =
              ∑ w ∈ ((Finset.univ : Finset (Fin N)).erase c.u).erase c.v,
                (if wireLvl w < D then 4 ^ (D - wireLvl w) else 0) :=
            Finset.sum_congr rfl fun w hw => by
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              have h2 := (Finset.mem_erase.mp hw).1
              dsimp only [wireLvl']; simp [h1, h2]
          rw [hrest_eq]
          have hcu : wireLvl' c.u = lu := by dsimp only [wireLvl']; simp
          have hcv : wireLvl' c.v = lv := by dsimp only [wireLvl']; simp [huv_ne.symm]
          simp only [hcu, hcv, hlu_eq, hlv_eq, show c.lvl < D from hlc, ↓reduceIte]
          have hpow : 4 ^ (D - c.lvl) = 4 * 4 ^ (D - (c.lvl + 1)) := by
            have : D - c.lvl = (D - (c.lvl + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          have hlu_le : (if lu < D then 4 ^ (D - lu) else 0) ≤ 4 ^ (D - (c.lvl + 1)) := by
            split_ifs
            · exact Nat.pow_le_pow_right (by norm_num) (by omega)
            · exact Nat.zero_le _
          have hlv_le : (if lv < D then 4 ^ (D - lv) else 0) ≤ 4 ^ (D - (c.lvl + 1)) := by
            split_ifs
            · exact Nat.pow_le_pow_right (by norm_num) (by omega)
            · exact Nat.zero_le _
          omega
        have hroot_inc : rootPot D st' ≤
            rootPot D ⟨lo, hi, wireVal, wireLvl, (c :: rest) ++ pending⟩ +
              4 * 4 ^ (D - (c.lvl + 1)) := by
          unfold rootPot; dsimp only [st']
          rw [(hperm_act.map _).sum_eq, List.map_append, List.sum_append]
          have hc_zero :
              ((c :: rest ++ pending).map fun g => g.roots.length * 4 ^ (D - g.lvl)).sum =
              ((rest ++ pending).map fun g => g.roots.length * 4 ^ (D - g.lvl)).sum := by
            simp [hc_nil]
          rw [hc_zero]
          have hnew_le : (newList.map fun g => g.roots.length * 4 ^ (D - g.lvl)).sum ≤
              4 * 4 ^ (D - (c.lvl + 1)) := by
            have h1 : (gU.toList.map fun g => g.roots.length * 4 ^ (D - g.lvl)).sum ≤
                2 * 4 ^ (D - (c.lvl + 1)) := by
              cases hgU : gU with
              | none => simp
              | some gu =>
                obtain ⟨_, _, h1, h2, htouch, hlen_r, _⟩ := hmaybe_spec c.u none gu hgU
                have hgl : c.lvl + 1 ≤ gu.lvl := by
                  have hcu : wireLvl' c.u = lu := by dsimp only [wireLvl']; simp
                  rcases htouch with h | h
                  · rw [← h1, h, hcu]; omega
                  · rw [← h2, h, hcu]; omega
                simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero]
                exact (Nat.mul_le_mul_right _ hlen_r).trans
                  (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
            have h2 : (gV.toList.map fun g => g.roots.length * 4 ^ (D - g.lvl)).sum ≤
                2 * 4 ^ (D - (c.lvl + 1)) := by
              cases hgV : gV with
              | none => simp
              | some gv =>
                obtain ⟨_, _, h1, h2, htouch, hlen_r, _⟩ := hmaybe_spec c.v (some c.u) gv hgV
                have hgl : c.lvl + 1 ≤ gv.lvl := by
                  have hcv : wireLvl' c.v = lv := by dsimp only [wireLvl']; simp [huv_ne.symm]
                  rcases htouch with h | h
                  · rw [← h1, h, hcv]; omega
                  · rw [← h2, h, hcv]; omega
                simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero]
                exact (Nat.mul_le_mul_right _ hlen_r).trans
                  (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
            dsimp only [newList]; rw [List.map_append, List.sum_append]; omega
          omega
        unfold colePot; omega
      have hrem_lt : remWires net.length st' < rem := by omega
      obtain ⟨r_inv, r_lo, r_hi, r_pos, r_pot, r_rem, r_time⟩ :=
        ih (remWires net.length st') hrem_lt lo hi wireVal' wireLvl' rp₂.1 rp₂.2
          rfl hinv' hready₂_nil hpend₂_pos
      refine ⟨r_inv, r_lo, r_hi, r_pos, r_pot.trans hpot_drop, by omega, ?_⟩
      omega


theorem remWires_eq {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) :
    remWires D st = ∑ w : Fin N, (D - st.wireLvl w) := by
  rw [remWires]

theorem wirePot_eq {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) :
    wirePot D st = ∑ w : Fin N, if st.wireLvl w < D then 4 ^ (D - st.wireLvl w) else 0 := by
  rw [wirePot]

theorem rootPot_eq {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) :
    rootPot D st = (st.active.map fun c => c.roots.length * 4 ^ (D - c.lvl)).sum := by
  rw [rootPot]

theorem colePot_eq {N : ℕ} {α : Type*} (D : ℕ) (st : ColeState N α) :
    colePot D st = wirePot D st + rootPot D st := by
  rw [colePot]

theorem makeGate_eq {N : ℕ} {α : Type*} (roots : α → α → List ℝ)
    (lo hi : ℝ) (wireVal : Fin N → α) (l : ℕ) (u v : Fin N) :
    makeGate roots lo hi wireVal l u v =
      ⟨l, u, v, (roots (wireVal u) (wireVal v)).filter fun r => decide (lo < r ∧ r < hi)⟩ := by
  rw [makeGate]

end Papers.arxiv_1507_03819
