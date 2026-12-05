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

public import Papers.arxiv_1507_03819.ComparatorNet
public import Papers.arxiv_1507_03819.ExpanderHalver
public import Papers.arxiv_1507_03819.NearSeparator
public import Papers.arxiv_1507_03819.SeiferasSchedule
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Seiferas (2009) Wire Partition and Constant-Depth Step Networks

This module tracks the dynamic bag-tree wire partition `seifWires h t d b` for the Seiferas (2009)
sorting network on `2 ^ h` wires (`h ≥ 6`), builds the constant-depth parallel step network
`seifStepNet h t` via `zipLayers`, constructs the final `16`-wire endgame sorting layer
`seifEndgameNet h`, and assembles `seiferasSortNet h : ComparatorNet (2 ^ h)` with
`NetValid` and `O(h)` depth bound.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Elementary list helpers -/

private theorem nodup_getElem_eq_of_eq {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := hinj heq
  exact congrArg Fin.val hfin

private theorem pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hp.1 b hb),
      ih hp.2 fun x hx y hy =>
        h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private theorem pairwise_forall_symm {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (hsym : ∀ a b, R a b → R b a) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsym _ _ (hp.1 a ha')
      · exact ih hp.2 a ha' b hb' hne

private theorem list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β)
    (g : β → List γ) : (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private theorem list_flatMap_length_const {α β : Type*} (ls : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ ls, (f a).length = c) : (ls.flatMap f).length = ls.length * c := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hc a List.mem_cons_self,
      ih fun x hx => hc x (List.mem_cons_of_mem a hx)]
    ring

/-! ## List-based network embedding -/

/-- Wire embedding from `Fin m` into `Fin N` given by indexing a list `L`. -/
def listEmbed {N m : ℕ} (hN : 0 < N) (L : List (Fin N)) (i : Fin m) : Fin N :=
  if h : i.1 < L.length then L[i.1] else ⟨0, hN⟩

/-- Embed a comparator network on `Fin m` onto the wires listed in `L`. -/
def embedByList {N m : ℕ} (hN : 0 < N) (L : List (Fin N)) (net : ComparatorNet m) :
    ComparatorNet N :=
  embedNet (listEmbed hN L) net

theorem listEmbed_injective {N m : ℕ} (hN : 0 < N) {L : List (Fin N)} (hnodup : L.Nodup)
    (hlen : L.length = m) : Function.Injective (listEmbed (m := m) hN L) := by
  intro i j hij
  have hi : i.1 < L.length := by omega
  have hj : j.1 < L.length := by omega
  simp only [listEmbed, hi, hj, ↓reduceDIte] at hij
  exact Fin.ext (nodup_getElem_eq_of_eq hnodup hi hj hij)

theorem embedByList_length {N m : ℕ} (hN : 0 < N) (L : List (Fin N)) (net : ComparatorNet m) :
    (embedByList hN L net).length = net.length :=
  embedNet_length _ _

theorem embedByList_valid {N m : ℕ} (hN : 0 < N) {L : List (Fin N)} (hnodup : L.Nodup)
    (hlen : L.length = m) {net : ComparatorNet m} (hnet : NetValid net) :
    NetValid (embedByList hN L net) :=
  embedNet_valid (listEmbed_injective hN hnodup hlen) hnet

theorem netWires_embedByList_subset {N m : ℕ} (hN : 0 < N) {L : List (Fin N)}
    (hlen : L.length = m) (net : ComparatorNet m) :
    ∀ w ∈ netWires (embedByList hN L net), w ∈ L := by
  intro w hw
  obtain ⟨i, rfl⟩ := mem_netWires_embedNet (listEmbed hN L) net hw
  have hi : i.1 < L.length := by omega
  simp only [listEmbed, hi, ↓reduceDIte]
  exact List.getElem_mem hi

theorem applyNet_embedByList_getElem {N m : ℕ} {α : Type*} [LinearOrder α] (hN : 0 < N)
    {L : List (Fin N)} (hnodup : L.Nodup) (hlen : L.length = m) (net : ComparatorNet m)
    (x : Fin N → α) (i : Fin m) :
    applyNet (embedByList hN L net) x (L[i.1]'(by omega)) =
      applyNet net (fun j : Fin m => x (L[j.1]'(by omega))) i := by
  have hi : i.1 < L.length := by omega
  have h1 : listEmbed hN L i = L[i.1]'hi := by simp [listEmbed, hi]
  rw [← h1, embedByList, applyNet_embedNet_mem (listEmbed_injective hN hnodup hlen)]
  congr 1; funext j
  have hj : j.1 < L.length := by omega
  simp [listEmbed, hj]

theorem applyNet_embedByList_notMem {N m : ℕ} {α : Type*} [LinearOrder α] (hN : 0 < N)
    {L : List (Fin N)} (hlen : L.length = m) (net : ComparatorNet m)
    (x : Fin N → α) {w : Fin N} (hw : w ∉ L) :
    applyNet (embedByList hN L net) x w = x w := by
  apply applyNet_embedNet_notMem
  intro i hi
  have hlt : i.1 < L.length := by omega
  simp only [listEmbed, hlt, ↓reduceDIte] at hi
  exact hw (hi ▸ List.getElem_mem hlt)

/-! ## Dynamic bag-tree wire partition -/

/-- Wire list assigned to bag `(d, b)` at step `t` in the `2 ^ h`-wire Seiferas bag tree. -/
def seifWires (h : ℕ) : ℕ → ℕ → ℕ → List (Fin (2 ^ h))
  | 0, d, b => if d = 0 ∧ b = 0 then List.finRange (2 ^ h) else []
  | t + 1, d, b =>
    let dR := seifDRoot h t
    let dR' := seifDRoot h (t + 1)
    if d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ dR' ≤ d then
      let fromParent :=
        if dR < d then
          let L := seifWires h t (d - 1) (b / 2)
          let r := seifBagSize h t (d - 1) / 2
          let f := seifFringe h t (d - 1)
          let down := seifDown h t (d - 1)
          if b % 2 = 0 then (L.drop f).take down
          else (L.drop r).take down
        else []
      let fromChildren :=
        if d + 1 < h then
          let L0 := seifWires h t (d + 1) (2 * b)
          let L1 := seifWires h t (d + 1) (2 * b + 1)
          let r := seifBagSize h t (d + 1) / 2
          let f := seifFringe h t (d + 1)
          let down := seifDown h t (d + 1)
          L0.take f ++ L0.drop (r + down) ++ L1.take f ++ L1.drop (r + down)
        else []
      fromParent ++ fromChildren
    else []

/-- Canonical list of all bag coordinates `(d, b)` with `d < h` and `b < 2 ^ d`. -/
def seifAllBags (h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).flatMap fun d => (List.range (2 ^ d)).map fun b => (d, b)

/-- Concatenation of all bag wire lists at step `t`. -/
def seifAllWires (h t : ℕ) : List (Fin (2 ^ h)) :=
  (seifAllBags h).flatMap fun p => seifWires h t p.1 p.2

theorem seifAllBags_nodup (h : ℕ) : (seifAllBags h).Nodup := by
  rw [seifAllBags, List.nodup_flatMap]
  refine ⟨fun d _ => List.nodup_range.map (fun _ _ hab => by simpa using hab), ?_⟩
  refine pairwise_imp_of_mem List.nodup_range ?_
  intro d₁ _ d₂ _ hne p hp1 hp2
  rw [List.mem_map] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, heq⟩ := hp2
  exact hne (congrArg Prod.fst heq).symm

theorem mem_seifAllBags_iff {h d b : ℕ} :
    (d, b) ∈ seifAllBags h ↔ d < h ∧ b < 2 ^ d := by
  simp [seifAllBags]

theorem seifWires_length {h : ℕ} (hh : 6 ≤ h) :
    ∀ t, (∀ s < t, seifDRoot h s < h - 4) →
      ∀ d b, (seifWires h t d b).length =
        if d < h ∧ b < 2 ^ d then seifBagSize h t d else 0
  | 0, _, d, b => by
    rw [seifWires, seifBagSize_zero]
    split_ifs with h1 h2 h3 <;> simp_all
  | t + 1, hlt, d, b => by
    have ih := seifWires_length hh t (fun s hs => hlt s (by omega))
    have inv := seifSchedule_inv_while hh t (fun s hs => hlt s (by omega))
    have hlt_t : seifDRoot h t < h - 4 := hlt t (Nat.lt_succ_self t)
    have hfd_sum : ∀ d', seifFringe h t d' + seifDown h t d' = seifBagSize h t d' / 2 :=
      fun _ => seifFringe_add_seifDown inv hlt_t
    rw [seifWires, seifBagSize_succ]
    by_cases hdb : d < h ∧ b < 2 ^ d
    · rw [ite_eq_left hdb]
      by_cases hcond : (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
      · have hcond4 : d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d :=
          ⟨hdb.1, hdb.2, hcond.1, hcond.2⟩
        have hcond3 : d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d :=
          ⟨hdb.1, hcond.1, hcond.2⟩
        rw [ite_eq_left hcond4, ite_eq_left hcond3, List.length_append]
        congr 1
        · by_cases hgt : seifDRoot h t < d
          · rw [ite_eq_left hgt, ite_eq_left hgt]
            have hb2 : b / 2 < 2 ^ (d - 1) := by
              have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
                have : d = (d - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
              omega
            have hlenP : (seifWires h t (d - 1) (b / 2)).length = seifBagSize h t (d - 1) := by
              rw [ih (d - 1) (b / 2), ite_eq_left ⟨by omega, hb2⟩]
            have hev := inv.even_size (d - 1)
            have hfd := hfd_sum (d - 1)
            dsimp only
            split_ifs <;> simp only [List.length_take, List.length_drop, hlenP] <;> omega
          · rw [ite_eq_right hgt, ite_eq_right hgt]; rfl
        · by_cases hd1 : d + 1 < h
          · rw [ite_eq_left hd1, ite_eq_left hd1]
            have hb0 : 2 * b < 2 ^ (d + 1) := by rw [pow_succ]; omega
            have hb1 : 2 * b + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
            have hlen0 : (seifWires h t (d + 1) (2 * b)).length = seifBagSize h t (d + 1) := by
              rw [ih (d + 1) (2 * b), ite_eq_left ⟨hd1, hb0⟩]
            have hlen1 : (seifWires h t (d + 1) (2 * b + 1)).length = seifBagSize h t (d + 1) := by
              rw [ih (d + 1) (2 * b + 1), ite_eq_left ⟨hd1, hb1⟩]
            have hev := inv.even_size (d + 1)
            have hfd := hfd_sum (d + 1)
            dsimp only
            simp only [List.length_append, List.length_take, List.length_drop, hlen0, hlen1]
            omega
          · rw [ite_eq_right hd1, ite_eq_right hd1]; rfl
      · have hnot4 : ¬(d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d) :=
          fun hc => hcond ⟨hc.2.2.1, hc.2.2.2⟩
        have hnot3 : ¬(d < h ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d) :=
          fun hc => hcond ⟨hc.2.1, hc.2.2⟩
        rw [ite_eq_right hnot4, ite_eq_right hnot3]; rfl
    · have hnot4 : ¬(d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d) :=
        fun hc => hdb ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right hdb, ite_eq_right hnot4]; rfl

private theorem list_four_split {α : Type*} (L : List α) {r f down : ℕ}
    (hfd : f + down = r) :
    L = L.take f ++ (L.drop f).take down ++ (L.drop r).take down ++ L.drop (r + down) := by
  have h1 : L = L.take f ++ L.drop f := (List.take_append_drop f L).symm
  have h2 : L.drop f = (L.drop f).take down ++ (L.drop f).drop down :=
    (List.take_append_drop down (L.drop f)).symm
  have h3 : (L.drop f).drop down = L.drop r := by rw [List.drop_drop, hfd]
  have h4 : L.drop r = (L.drop r).take down ++ (L.drop r).drop down :=
    (List.take_append_drop down (L.drop r)).symm
  have h5 : (L.drop r).drop down = L.drop (r + down) := by rw [List.drop_drop]
  conv_lhs => rw [h1, h2, h3, h4, h5]
  simp [List.append_assoc]

private theorem flatMap_range_mul_two {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.range (n * 2)).flatMap f =
      (List.range n).flatMap fun b => f (2 * b) ++ f (2 * b + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * 2 = n * 2 + 1 + 1 := by omega
    rw [hmul, List.range_succ, List.range_succ, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_singleton, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
    congr 1
    have h1 : n * 2 = 2 * n := by omega
    rw [h1]

private theorem flatMap_perm_congr {α β : Type*} (ls : List α) {f g : α → List β}
    (h : ∀ a ∈ ls, (f a).Perm (g a)) : (ls.flatMap f).Perm (ls.flatMap g) := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem flatMap_append_perm {α β : Type*} (ls : List α) (f g : α → List β) :
    (ls.flatMap fun a => f a ++ g a).Perm (ls.flatMap f ++ ls.flatMap g) := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (f a) ?_
    refine (List.Perm.append_left (g a) ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- The four pieces of each bag at step `t` permute into the exact union of all bags at step
`t + 1`, so `seifAllWires h t` is always a permutation of `List.finRange (2 ^ h)`. -/
theorem seifAllWires_perm {h : ℕ} (hh : 6 ≤ h) :
    ∀ t, (∀ s < t, seifDRoot h s < h - 4) → (seifAllWires h t).Perm (List.finRange (2 ^ h))
  | 0, _ => by
    rw [seifAllWires, seifAllBags]
    have hrange : List.range h = 0 :: (List.range (h - 1)).map (· + 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, List.range_succ_eq_map]
    rw [hrange, List.flatMap_cons, List.flatMap_append]
    have h0 : ((List.range (2 ^ 0)).map fun b => (0, b)).flatMap (fun p => seifWires h 0 p.1 p.2) =
        List.finRange (2 ^ h) := by
      simp [seifWires]
    have hrest : (((List.range (h - 1)).map (· + 1)).flatMap fun d =>
        (List.range (2 ^ d)).map fun b => (d, b)).flatMap
          (fun p => seifWires h 0 p.1 p.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨d, hd, hp'⟩ := hp
      rw [List.mem_map] at hd hp'
      obtain ⟨d', _, rfl⟩ := hd
      obtain ⟨b, _, rfl⟩ := hp'
      simp [seifWires]
    rw [h0, hrest, List.append_nil]
  | t + 1, hlt => by
    have ih := seifAllWires_perm hh t (fun s hs => hlt s (by omega))
    refine List.Perm.trans ?_ ih
    have inv := seifSchedule_inv_while hh t (fun s hs => hlt s (by omega))
    have hlt_t : seifDRoot h t < h - 4 := hlt t (Nat.lt_succ_self t)
    have hdown_bot := seifDown_bottom_zero hh inv hlt_t
    have hlen_t := seifWires_length hh t (fun s hs => hlt s (by omega))
    have hfd_sum : ∀ d', seifFringe h t d' + seifDown h t d' = seifBagSize h t d' / 2 :=
      fun _ => seifFringe_add_seifDown inv hlt_t
    let pieceLF (d b : ℕ) := (seifWires h t d b).take (seifFringe h t d)
    let pieceLM (d b : ℕ) :=
      ((seifWires h t d b).drop (seifFringe h t d)).take (seifDown h t d)
    let pieceRM (d b : ℕ) :=
      ((seifWires h t d b).drop (seifBagSize h t d / 2)).take (seifDown h t d)
    let pieceRF (d b : ℕ) :=
      (seifWires h t d b).drop (seifBagSize h t d / 2 + seifDown h t d)
    let fromP (d b : ℕ) :=
      if 0 < d then
        if b % 2 = 0 then pieceLM (d - 1) (b / 2) else pieceRM (d - 1) (b / 2)
      else []
    let fromC (d b : ℕ) :=
      if d + 1 < h then
        pieceLF (d + 1) (2 * b) ++ pieceRF (d + 1) (2 * b) ++
        pieceLF (d + 1) (2 * b + 1) ++ pieceRF (d + 1) (2 * b + 1)
      else []
    have hbag_eq : ∀ p ∈ seifAllBags h,
        seifWires h (t + 1) p.1 p.2 = fromP p.1 p.2 ++ fromC p.1 p.2 := by
      rintro ⟨d, b⟩ hp
      obtain ⟨hdh, hb2⟩ := mem_seifAllBags_iff.mp hp
      rw [seifWires]
      have hfromP_eq :
          (if seifDRoot h t < d then
              if b % 2 = 0 then pieceLM (d - 1) (b / 2) else pieceRM (d - 1) (b / 2)
            else []) = fromP d b := by
        dsimp only [fromP]
        by_cases h0 : 0 < d
        · rw [ite_eq_left h0]
          by_cases hdR : seifDRoot h t < d
          · rw [ite_eq_left hdR]
          · rw [ite_eq_right hdR]
            have hs0 : seifBagSize h t (d - 1) = 0 := by
              rcases inv.active_support (d - 1) with hzero | ⟨hle, _, _⟩
              · exact hzero
              · omega
            have hdw0 : seifDown h t (d - 1) = 0 := seifDown_eq_zero_of_bagSize_zero hs0
            split_ifs <;> simp [pieceLM, pieceRM, hdw0]
        · have hnotR : ¬(seifDRoot h t < d) := by omega
          rw [ite_eq_right h0, ite_eq_right hnotR]
      by_cases hcond : d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
      · rw [ite_eq_left hcond]
        exact congrArg (· ++ fromC d b) hfromP_eq
      · rw [ite_eq_right hcond]
        have hP0 : fromP d b = [] := by
          dsimp only [fromP]
          by_cases h0 : 0 < d
          · rw [ite_eq_left h0]
            by_contra hne
            have hdw_ne : seifDown h t (d - 1) ≠ 0 := by
              intro hdw0
              by_cases hp2 : b % 2 = 0
              · rw [ite_eq_left hp2] at hne; simp [pieceLM, hdw0] at hne
              · rw [ite_eq_right hp2] at hne; simp [pieceRM, hdw0] at hne
            have hs_ne : seifBagSize h t (d - 1) ≠ 0 :=
              fun hs0 => hdw_ne (seifDown_eq_zero_of_bagSize_zero hs0)
            have hs := (inv.active_support (d - 1)).resolve_left hs_ne
            have hdR'_le : seifDRoot h (t + 1) ≤ d := by
              rw [seifDRoot_succ]; split_ifs <;> omega
            exact hcond ⟨hdh, hb2, by omega, hdR'_le⟩
          · rw [ite_eq_right h0]
        have hC0 : fromC d b = [] := by
          dsimp only [fromC]
          by_cases hd1 : d + 1 < h
          · rw [ite_eq_left hd1]
            by_contra hne
            have hf_ne : seifFringe h t (d + 1) ≠ 0 := by
              intro hf0
              have hev := inv.even_size (d + 1)
              have hfd := hfd_sum (d + 1)
              have hlen0 : (seifWires h t (d + 1) (2 * b)).length = seifBagSize h t (d + 1) := by
                rw [hlen_t, ite_eq_left ⟨hd1, by rw [pow_succ]; omega⟩]
              have hlen1 : (seifWires h t (d + 1) (2 * b + 1)).length =
                  seifBagSize h t (d + 1) := by
                rw [hlen_t, ite_eq_left ⟨hd1, by rw [pow_succ]; omega⟩]
              have hr0 : pieceRF (d + 1) (2 * b) = [] := by
                rw [List.eq_nil_iff_length_eq_zero, List.length_drop, hlen0]; omega
              have hr1 : pieceRF (d + 1) (2 * b + 1) = [] := by
                rw [List.eq_nil_iff_length_eq_zero, List.length_drop, hlen1]; omega
              simp [pieceLF, hf0, hr0, hr1] at hne
            have hs_ne : seifBagSize h t (d + 1) ≠ 0 :=
              fun hs0 => hf_ne (seifFringe_eq_zero_of_bagSize_zero hs0)
            have hs := (inv.active_support (d + 1)).resolve_left hs_ne
            have hgtR : seifDRoot h t < d + 1 := by
              by_contra hle; push Not at hle
              exact hf_ne (seifFringe_eq_zero_of_le_dRoot hle)
            have hdR'_le : seifDRoot h (t + 1) ≤ d := by
              rw [seifDRoot_succ]; split_ifs with hsp
              · have hsp' := seifIsSplit_iff.mp hsp
                omega
              · omega
            exact hcond ⟨hdh, hb2, by omega, hdR'_le⟩
          · rw [ite_eq_right hd1]
        rw [hP0, hC0]; rfl
    have hrange_left : List.range h = 0 :: (List.range (h - 1)).map (· + 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, List.range_succ_eq_map]
    have hrange_right : List.range h = List.range (h - 1) ++ [h - 1] := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, List.range_succ]
    have hP_eq : (seifAllBags h).flatMap (fun p => fromP p.1 p.2) =
        (seifAllBags h).flatMap (fun p => pieceLM p.1 p.2 ++ pieceRM p.1 p.2) := by
      rw [seifAllBags, list_flatMap_flatMap, list_flatMap_flatMap]
      conv_lhs => rw [hrange_left, List.flatMap_cons]
      conv_rhs => rw [hrange_right, List.flatMap_append, List.flatMap_singleton]
      have hl0 : ((List.range (2 ^ 0)).map fun b => (0, b)).flatMap
          (fun p => fromP p.1 p.2) = [] := by simp [fromP]
      have hrbot : ((List.range (2 ^ (h - 1))).map fun b => (h - 1, b)).flatMap
          (fun p => pieceLM p.1 p.2 ++ pieceRM p.1 p.2) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp
        simp [pieceLM, pieceRM, hdown_bot]
      rw [hl0, List.nil_append, hrbot, List.append_nil, List.flatMap_map]
      refine List.flatMap_congr fun d _ => ?_
      simp only [List.flatMap_map, fromP, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      rw [flatMap_range_mul_two]
      refine List.flatMap_congr fun b _ => ?_
      have h1 : (2 * b) % 2 = 0 := by omega
      have h3 : (2 * b) / 2 = b := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      simp [h1, h3, h4]
    have hC_eq : (seifAllBags h).flatMap (fun p => fromC p.1 p.2) =
        (seifAllBags h).flatMap (fun p => pieceLF p.1 p.2 ++ pieceRF p.1 p.2) := by
      rw [seifAllBags, list_flatMap_flatMap, list_flatMap_flatMap]
      conv_lhs => rw [hrange_right, List.flatMap_append, List.flatMap_singleton]
      conv_rhs => rw [hrange_left, List.flatMap_cons]
      have hlbot : ((List.range (2 ^ (h - 1))).map fun b => (h - 1, b)).flatMap
          (fun p => fromC p.1 p.2) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro p hp
        rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp
        simp [fromC, show ¬(h - 1 + 1 < h) by omega]
      have hr0 : ((List.range (2 ^ 0)).map fun b => (0, b)).flatMap
          (fun p => pieceLF p.1 p.2 ++ pieceRF p.1 p.2) = [] := by
        have hf0 : seifFringe h t 0 = 0 := seifFringe_eq_zero_of_le_dRoot (Nat.zero_le _)
        have hfd0 := hfd_sum 0
        have hev0 := inv.even_size 0
        have hlen0 : (seifWires h t 0 0).length = seifBagSize h t 0 := by
          rw [hlen_t, ite_eq_left ⟨by omega, by simp⟩]
        have hrf0 : pieceRF 0 0 = [] := by
          rw [List.eq_nil_iff_length_eq_zero, List.length_drop, hlen0]; omega
        simp [pieceLF, hf0, hrf0]
      rw [hlbot, List.append_nil, hr0, List.nil_append, List.flatMap_map]
      refine List.flatMap_congr fun d hd => ?_
      have hd1 : d + 1 < h := by have := List.mem_range.mp hd; omega
      simp only [List.flatMap_map, fromC, hd1, ↓reduceIte, pow_succ]
      rw [flatMap_range_mul_two]
      refine List.flatMap_congr fun b _ => ?_
      simp [List.append_assoc]
    have hLHS : seifAllWires h (t + 1) =
        (seifAllBags h).flatMap fun p => fromP p.1 p.2 ++ fromC p.1 p.2 :=
      List.flatMap_congr hbag_eq
    have hRHS_perm :
        ((seifAllBags h).flatMap fun p =>
            (pieceLM p.1 p.2 ++ pieceRM p.1 p.2) ++ (pieceLF p.1 p.2 ++ pieceRF p.1 p.2)).Perm
          (seifAllWires h t) := by
      rw [seifAllWires]
      refine flatMap_perm_congr (seifAllBags h) fun p _ => ?_
      have h4 := list_four_split (seifWires h t p.1 p.2) (hfd_sum p.1)
      conv_rhs => rw [h4]
      change ((pieceLM p.1 p.2 ++ pieceRM p.1 p.2) ++ (pieceLF p.1 p.2 ++ pieceRF p.1 p.2)).Perm
        (pieceLF p.1 p.2 ++ pieceLM p.1 p.2 ++ pieceRM p.1 p.2 ++ pieceRF p.1 p.2)
      have hcomm1 : ((pieceLM p.1 p.2 ++ pieceRM p.1 p.2) ++ pieceLF p.1 p.2).Perm
          (pieceLF p.1 p.2 ++ (pieceLM p.1 p.2 ++ pieceRM p.1 p.2)) := List.perm_append_comm
      simpa [List.append_assoc] using hcomm1.append_right (pieceRF p.1 p.2)
    rw [hLHS]
    refine (flatMap_append_perm (seifAllBags h) _ _).trans ?_
    rw [hP_eq, hC_eq]
    exact (flatMap_append_perm (seifAllBags h) _ _).symm.trans hRHS_perm

theorem seifAllWires_nodup {h t : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4) :
    (seifAllWires h t).Nodup :=
  (seifAllWires_perm hh t hlt).nodup_iff.mpr (List.nodup_finRange (2 ^ h))

theorem seifWires_nodup {h t d b : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4) :
    (seifWires h t d b).Nodup := by
  by_cases hdb : d < h ∧ b < 2 ^ d
  · have hnd := List.nodup_flatMap.mp (seifAllWires_nodup hh hlt)
    exact hnd.1 (d, b) (mem_seifAllBags_iff.mpr hdb)
  · have hlen := seifWires_length hh t hlt d b
    rw [ite_eq_right hdb, List.length_eq_zero_iff] at hlen
    rw [hlen]; exact List.nodup_nil

theorem seifWires_disjoint {h t d₁ b₁ d₂ b₂ : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (hne : (d₁, b₁) ≠ (d₂, b₂)) :
    ∀ w ∈ seifWires h t d₁ b₁, w ∉ seifWires h t d₂ b₂ := by
  by_cases h1 : d₁ < h ∧ b₁ < 2 ^ d₁
  · by_cases h2 : d₂ < h ∧ b₂ < 2 ^ d₂
    · have hnd := (List.nodup_flatMap.mp (seifAllWires_nodup hh hlt)).2
      exact pairwise_forall_symm hnd (fun _ _ hab w hw1 hw2 => hab hw2 hw1)
        (d₁, b₁) (mem_seifAllBags_iff.mpr h1) (d₂, b₂) (mem_seifAllBags_iff.mpr h2) hne
    · intro w _ hw2
      have hlen := seifWires_length hh t hlt d₂ b₂
      rw [ite_eq_right h2, List.length_eq_zero_iff] at hlen
      rw [hlen] at hw2; exact List.not_mem_nil hw2
  · intro w hw1 _
    have hlen := seifWires_length hh t hlt d₁ b₁
    rw [ite_eq_right h1, List.length_eq_zero_iff] at hlen
    rw [hlen] at hw1; exact List.not_mem_nil hw1

theorem exists_unique_bag_of_wire {h t : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (w : Fin (2 ^ h)) :
    ∃ p ∈ seifAllBags h, w ∈ seifWires h t p.1 p.2 := by
  have hmem : w ∈ seifAllWires h t :=
    (seifAllWires_perm hh t hlt).mem_iff.mpr (List.mem_finRange w)
  exact List.mem_flatMap.mp hmem

/-! ## Step network, endgame network, and full `seiferasSortNet` -/

/-- Comparator network applied to a single bag `(d, b)` at step `t`. -/
noncomputable def seifBagNet (h t d b : ℕ) : ComparatorNet (2 ^ h) :=
  let L := seifWires h t d b
  let s := seifBagSize h t d
  if d = seifDRoot h t ∧ seifIsSplit h t d = true then
    embedByList (by positivity) L (bubbleSortNet s)
  else
    embedByList (by positivity) L (nearSeparatorNet (s / 2) (seifFringe h t d))

/-- Parallel comparator network executing all bags at step `t` simultaneously via `zipLayers`. -/
noncomputable def seifStepNet (h t : ℕ) : ComparatorNet (2 ^ h) :=
  zipLayers ((seifAllBags h).map fun p => seifBagNet h t p.1 p.2)

/-- Uniform constant depth bound for a single step `seifStepNet h t`. -/
noncomputable def seifStepDepth : ℕ := max 4096 (2049 * halverDepth)

theorem seifBagNet_valid {h t d b : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (hd : d < h) (hb : b < 2 ^ d) : NetValid (seifBagNet h t d b) := by
  have inv := seifSchedule_inv_while hh t hlt
  have hnd := seifWires_nodup (d := d) (b := b) hh hlt
  have hlen : (seifWires h t d b).length = seifBagSize h t d := by
    rw [seifWires_length hh t hlt d b, ite_eq_left ⟨hd, hb⟩]
  have hlen2 : (seifWires h t d b).length = 2 * (seifBagSize h t d / 2) := by
    have := inv.even_size d; omega
  unfold seifBagNet
  split_ifs
  · exact embedByList_valid (by positivity) hnd hlen (bubbleSortNet_valid _)
  · exact embedByList_valid (by positivity) hnd hlen2 (nearSeparatorNet_valid _ _)

theorem seifBagNet_length_le {h t d b : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (hlt_t : seifDRoot h t < h - 4) : (seifBagNet h t d b).length ≤ seifStepDepth := by
  have inv := seifSchedule_inv_while hh t hlt
  unfold seifBagNet seifStepDepth
  split_ifs with hsp
  · rw [embedByList_length]
    have hsp' := seifIsSplit_iff.mp hsp.2
    have hs_le : seifBagSize h t d ≤ 64 := by
      have h1 : (seifBagSize h t d : ℝ) ≤ seifCap h t d := inv.size_le_cap d (by omega)
      have h2 : (seifBagSize h t d : ℝ) < 64 := by linarith
      have : seifBagSize h t d < 64 := by exact_mod_cast h2
      omega
    have hbl := bubbleSortNet_length_le (seifBagSize h t d)
    have : seifBagSize h t d * seifBagSize h t d ≤ 4096 := by nlinarith
    exact (hbl.trans this).trans (le_max_left _ _)
  · rw [embedByList_length]
    refine (nearSeparatorNet_length_le _ _).trans ?_
    set r := seifBagSize h t d / 2
    set f := seifFringe h t d
    by_cases hcond : 0 < f ∧ 2 * f ≤ r
    · rw [ite_eq_left hcond]
      have hdgt : seifDRoot h t < d := by
        by_contra hle; push Not at hle
        have hf0 : f = 0 := seifFringe_eq_zero_of_le_dRoot hle
        omega
      have hprops := seifFringe_props inv hlt_t hdgt
      have hfd := seifFringe_add_seifDown inv hlt_t (d := d)
      have hdown_pos : 0 < seifDown h t d := by omega
      have hdiv : (r + f - 1) / f ≤ 1024 := (hprops.2.2.2 hdown_pos).2.2.2
      have hmul : (1 + 2 * ((r + f - 1) / f)) * halverDepth ≤ 2049 * halverDepth :=
        Nat.mul_le_mul_right halverDepth (by omega)
      exact hmul.trans (le_max_right _ _)
    · rw [ite_eq_right hcond]
      have hmul : 1 * halverDepth ≤ 2049 * halverDepth :=
        Nat.mul_le_mul_right halverDepth (by omega)
      exact hmul.trans (le_max_right _ _)

theorem seifBagNet_wires_subset {h t d b : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (hd : d < h) (hb : b < 2 ^ d) :
    ∀ w ∈ netWires (seifBagNet h t d b), w ∈ seifWires h t d b := by
  have inv := seifSchedule_inv_while hh t hlt
  have hlen : (seifWires h t d b).length = seifBagSize h t d := by
    rw [seifWires_length hh t hlt d b, ite_eq_left ⟨hd, hb⟩]
  have hlen2 : (seifWires h t d b).length = 2 * (seifBagSize h t d / 2) := by
    have := inv.even_size d; omega
  unfold seifBagNet
  split_ifs
  · exact netWires_embedByList_subset (by positivity) hlen _
  · exact netWires_embedByList_subset (by positivity) hlen2 _

theorem seifStepNet_props {h t : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (hlt_t : seifDRoot h t < h - 4) :
    NetValid (seifStepNet h t) ∧
    (seifStepNet h t).length ≤ seifStepDepth ∧
    ∀ {α : Type*} [LinearOrder α] (x : Fin (2 ^ h) → α) (d b : ℕ),
      d < h → b < 2 ^ d → ∀ w ∈ seifWires h t d b,
        applyNet (seifStepNet h t) x w = applyNet (seifBagNet h t d b) x w := by
  set nets := (seifAllBags h).map fun p => seifBagNet h t p.1 p.2
  have hvalid : ∀ net ∈ nets, NetValid net := by
    intro net hnet
    rw [List.mem_map] at hnet
    obtain ⟨⟨d, b⟩, hdb, rfl⟩ := hnet
    obtain ⟨hd, hb⟩ := mem_seifAllBags_iff.mp hdb
    exact seifBagNet_valid hh hlt hd hb
  have hdisj : nets.Pairwise fun n₁ n₂ => ∀ w ∈ netWires n₁, w ∉ netWires n₂ := by
    rw [List.pairwise_map]
    refine pairwise_imp_of_mem (seifAllBags_nodup h) ?_
    intro p₁ hp₁ p₂ hp₂ hne w hw1 hw2
    obtain ⟨hd1, hb1⟩ := mem_seifAllBags_iff.mp hp₁
    obtain ⟨hd2, hb2⟩ := mem_seifAllBags_iff.mp hp₂
    exact seifWires_disjoint hh hlt hne w
      (seifBagNet_wires_subset hh hlt hd1 hb1 w hw1)
      (seifBagNet_wires_subset hh hlt hd2 hb2 w hw2)
  obtain ⟨hzip_valid, hzip_eval⟩ := zipLayers_valid_and_eval hvalid hdisj
  have hlen_le : (seifStepNet h t).length ≤ seifStepDepth := by
    rw [seifStepNet]
    refine zipLayers_length_le fun n hn => ?_
    rw [List.mem_map] at hn
    obtain ⟨⟨d, b⟩, _, rfl⟩ := hn
    exact seifBagNet_length_le hh hlt hlt_t
  refine ⟨hzip_valid, hlen_le, fun {α} _ x d b hd hb w hw => ?_⟩
  rw [seifStepNet, hzip_eval x]
  have hfold_eval : ∀ (ps : List (ℕ × ℕ)) (y : Fin (2 ^ h) → α),
      ps.Nodup → (∀ p ∈ ps, p ∈ seifAllBags h) →
      ((ps.map fun p => seifBagNet h t p.1 p.2).foldl (fun acc net => applyNet net acc) y) w =
        if (d, b) ∈ ps then applyNet (seifBagNet h t d b) y w else y w := by
    intro ps
    induction ps with
    | nil => intro y _ _; simp
    | cons p ps' ih =>
      intro y hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.foldl_cons]
      have hsub' : ∀ q ∈ ps', q ∈ seifAllBags h := fun q hq => hsub q (List.mem_cons_of_mem p hq)
      by_cases hpeq : p = (d, b)
      · subst hpeq
        rw [ih _ hnd.2 hsub', ite_eq_right hnd.1, ite_eq_left List.mem_cons_self]
      · have hfix_p : ∀ u ∈ seifWires h t d b,
            applyNet (seifBagNet h t p.1 p.2) y u = y u := by
          intro u hu
          have hp_mem := mem_seifAllBags_iff.mp (hsub p List.mem_cons_self)
          have hu_notp : u ∉ seifWires h t p.1 p.2 :=
            seifWires_disjoint hh hlt (Ne.symm hpeq) u hu
          have hinv_t := seifSchedule_inv_while hh t hlt
          have hlenp : (seifWires h t p.1 p.2).length = seifBagSize h t p.1 := by
            rw [seifWires_length hh t hlt p.1 p.2, ite_eq_left hp_mem]
          have hlenp2 : (seifWires h t p.1 p.2).length = 2 * (seifBagSize h t p.1 / 2) := by
            have := hinv_t.even_size p.1; omega
          unfold seifBagNet
          split_ifs
          · exact applyNet_embedByList_notMem (by positivity) hlenp _ y hu_notp
          · exact applyNet_embedByList_notMem (by positivity) hlenp2 _ y hu_notp
        set y' := applyNet (seifBagNet h t p.1 p.2) y
        have hbag_agree :
            applyNet (seifBagNet h t d b) y' w = applyNet (seifBagNet h t d b) y w := by
          have hnd_db := seifWires_nodup (d := d) (b := b) hh hlt
          have hinv_t := seifSchedule_inv_while hh t hlt
          have hlen_db : (seifWires h t d b).length = seifBagSize h t d := by
            rw [seifWires_length hh t hlt d b, ite_eq_left ⟨hd, hb⟩]
          have hlen_db2 : (seifWires h t d b).length = 2 * (seifBagSize h t d / 2) := by
            have := hinv_t.even_size d; omega
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          unfold seifBagNet
          dsimp only
          split_ifs
          · have hi' : i < seifBagSize h t d := by omega
            have h1 := applyNet_embedByList_getElem (by positivity) hnd_db hlen_db
              (bubbleSortNet (seifBagSize h t d)) y' ⟨i, hi'⟩
            have h2 := applyNet_embedByList_getElem (by positivity) hnd_db hlen_db
              (bubbleSortNet (seifBagSize h t d)) y ⟨i, hi'⟩
            rw [h1, h2]
            congr 1; funext j; exact hfix_p _ (List.getElem_mem _)
          · have hi' : i < 2 * (seifBagSize h t d / 2) := by omega
            have h1 := applyNet_embedByList_getElem (by positivity) hnd_db hlen_db2
              (nearSeparatorNet (seifBagSize h t d / 2) (seifFringe h t d)) y' ⟨i, hi'⟩
            have h2 := applyNet_embedByList_getElem (by positivity) hnd_db hlen_db2
              (nearSeparatorNet (seifBagSize h t d / 2) (seifFringe h t d)) y ⟨i, hi'⟩
            rw [h1, h2]
            congr 1; funext j; exact hfix_p _ (List.getElem_mem _)
        rw [ih y' hnd.2 hsub']
        have hmem_iff : (d, b) ∈ p :: ps' ↔ (d, b) ∈ ps' := by
          simp [List.mem_cons, Ne.symm hpeq]
        by_cases hmem' : (d, b) ∈ ps'
        · rw [ite_eq_left hmem', ite_eq_left (hmem_iff.mpr hmem'), hbag_agree]
        · rw [ite_eq_right hmem', ite_eq_right (mt hmem_iff.mp hmem'), hfix_p w hw]
  rw [hfold_eval (seifAllBags h) x (seifAllBags_nodup h) (fun _ hp => hp),
    ite_eq_left (mem_seifAllBags_iff.mpr ⟨hd, hb⟩)]

/-- Concatenation of all `seifStepNet h t` for `t = 0 .. seifEndTime h - 1`. -/
noncomputable def seifMainNet (h : ℕ) : ComparatorNet (2 ^ h) :=
  (List.range (seifEndTime h)).flatMap (seifStepNet h)

/-- Wires in the final subtree `Sub(h - 4, b)` at `t_end = seifEndTime h`. -/
def seifSubtreeWires (h b : ℕ) : List (Fin (2 ^ h)) :=
  (List.range 4).flatMap fun m =>
    (List.range (2 ^ m)).flatMap fun c =>
      seifWires h (seifEndTime h) (h - 4 + m) (b * 2 ^ m + c)

/-- Concatenation of all `2 ^ (h - 4)` final subtrees at `t_end = seifEndTime h`. -/
def seifFinalWires (h : ℕ) : List (Fin (2 ^ h)) :=
  (List.range (2 ^ (h - 4))).flatMap (seifSubtreeWires h)

private theorem flatMap_range_mul_pow {α : Type*} (n k : ℕ) (f : ℕ → List α) :
    (List.range (n * 2 ^ k)).flatMap f =
      (List.range n).flatMap fun b =>
        (List.range (2 ^ k)).flatMap fun c => f (b * 2 ^ k + c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : (n + 1) * 2 ^ k = n * 2 ^ k + 2 ^ k := by ring
    rw [hadd, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_map]

private theorem flatMap_swap_perm {α β γ : Type*} (la : List α) (lb : List β) (g : α → β → List γ) :
    (la.flatMap fun a => lb.flatMap fun b => g a b).Perm
      (lb.flatMap fun b => la.flatMap fun a => g a b) := by
  induction la with
  | nil =>
    simp only [List.flatMap_nil]
    have : (lb.flatMap fun _ => ([] : List γ)) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro _ _; rfl
    rw [this]
  | cons a as ih =>
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ ih).trans ?_
    exact (flatMap_append_perm lb (fun b => g a b) (fun b => as.flatMap fun x => g x b)).symm

theorem seifFinalWires_perm {h : ℕ} (hh : 6 ≤ h) :
    (seifFinalWires h).Perm (List.finRange (2 ^ h)) := by
  obtain ⟨_, hdR_eq, hlt_end, hinv_end⟩ := seifEndTime_spec hh
  refine List.Perm.trans ?_ (seifAllWires_perm hh (seifEndTime h) hlt_end)
  rw [seifFinalWires]
  refine (flatMap_swap_perm _ _ _).trans ?_
  have hstep_m :
      ((List.range 4).flatMap fun m =>
          (List.range (2 ^ (h - 4))).flatMap fun b =>
            (List.range (2 ^ m)).flatMap fun c =>
              seifWires h (seifEndTime h) (h - 4 + m) (b * 2 ^ m + c)) =
      (List.range 4).flatMap fun m =>
        (List.range (2 ^ (h - 4 + m))).flatMap fun b' =>
          seifWires h (seifEndTime h) (h - 4 + m) b' := by
    refine List.flatMap_congr fun m _ => ?_
    rw [pow_add, flatMap_range_mul_pow]
  rw [hstep_m, seifAllWires, seifAllBags, list_flatMap_flatMap]
  have hsplit_h : List.range h = List.range (h - 4) ++ (List.range 4).map (fun m => h - 4 + m) := by
    have : h = (h - 4) + 4 := by omega
    conv_lhs => rw [this, List.range_add]
  rw [hsplit_h, List.flatMap_append]
  have hprefix_nil : ((List.range (h - 4)).flatMap fun d =>
      ((List.range (2 ^ d)).map fun b => (d, b)).flatMap
        (fun p => seifWires h (seifEndTime h) p.1 p.2)) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro d hd
    rw [List.flatMap_eq_nil_iff]; intro p hp
    rw [List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp
    have hdlt : d < h - 4 := List.mem_range.mp hd
    have hs0 : seifBagSize h (seifEndTime h) d = 0 := by
      rcases hinv_end.active_support d with h0 | ⟨hle, _, _⟩
      · exact h0
      · omega
    have hlen := seifWires_length hh (seifEndTime h) hlt_end d b
    rw [ite_eq_left ⟨by omega, List.mem_range.mp hb⟩, hs0, List.length_eq_zero_iff] at hlen
    exact hlen
  rw [hprefix_nil, List.nil_append, List.flatMap_map]
  have heq : ((List.range 4).flatMap fun m =>
        ((List.range (2 ^ (h - 4 + m))).map fun b => (h - 4 + m, b)).flatMap
          (fun p => seifWires h (seifEndTime h) p.1 p.2)) =
      ((List.range 4).flatMap fun m =>
        (List.range (2 ^ (h - 4 + m))).flatMap fun b' =>
          seifWires h (seifEndTime h) (h - 4 + m) b') := by
    refine List.flatMap_congr fun m _ => ?_
    simp [List.flatMap_map]
  rw [heq]

theorem seifSubtreeWires_length {h b : ℕ} (hh : 6 ≤ h) (hb : b < 2 ^ (h - 4)) :
    (seifSubtreeWires h b).length = 16 := by
  obtain ⟨_, _, hlt_end, _⟩ := seifEndTime_spec hh
  have hlen_const : ∀ b' < 2 ^ (h - 4), (seifSubtreeWires h b').length =
      (seifSubtreeWires h 0).length := by
    intro b' hb'
    rw [seifSubtreeWires, seifSubtreeWires, List.length_flatMap, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hm4 : m < 4 := List.mem_range.mp hm
    rw [list_flatMap_length_const _ _ (seifBagSize h (seifEndTime h) (h - 4 + m)),
      list_flatMap_length_const _ _ (seifBagSize h (seifEndTime h) (h - 4 + m))]
    · intro c hc
      have hc2 : c < 2 ^ m := List.mem_range.mp hc
      have hbound : 0 * 2 ^ m + c < 2 ^ (h - 4 + m) := by
        rw [pow_add]
        have : 1 ≤ 2 ^ (h - 4) := Nat.one_le_two_pow
        nlinarith
      rw [seifWires_length hh (seifEndTime h) hlt_end, ite_eq_left ⟨by omega, hbound⟩]
    · intro c hc
      have hc2 : c < 2 ^ m := List.mem_range.mp hc
      have hbound : b' * 2 ^ m + c < 2 ^ (h - 4 + m) := by rw [pow_add]; nlinarith
      rw [seifWires_length hh (seifEndTime h) hlt_end, ite_eq_left ⟨by omega, hbound⟩]
  have htot : (seifFinalWires h).length = 2 ^ (h - 4) * (seifSubtreeWires h 0).length := by
    rw [seifFinalWires]
    have := list_flatMap_length_const (List.range (2 ^ (h - 4))) (seifSubtreeWires h)
      (seifSubtreeWires h 0).length (fun b' hb' => hlen_const b' (List.mem_range.mp hb'))
    simpa [List.length_range] using this
  have hperm_len : (seifFinalWires h).length = 2 ^ h := by
    rw [(seifFinalWires_perm hh).length_eq, List.length_finRange]
  have hpow : 2 ^ h = 2 ^ (h - 4) * 16 := by
    have : h = (h - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have h0_eq : (seifSubtreeWires h 0).length = 16 := by
    have hmul : 2 ^ (h - 4) * (seifSubtreeWires h 0).length = 2 ^ (h - 4) * 16 := by
      rw [← htot, hperm_len, hpow]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  rw [hlen_const b hb, h0_eq]

/-- Parallel endgame network sorting each `16`-wire final subtree via `bubbleSortNet 16`. -/
def seifEndgameNet (h : ℕ) : ComparatorNet (2 ^ h) :=
  zipLayers ((List.range (2 ^ (h - 4))).map fun b =>
    embedByList (by positivity) (seifSubtreeWires h b) (bubbleSortNet 16))

/-- Bijection `Fin (2 ^ h) ≃ Fin (2 ^ h)` reading off the final wire ordering of `seifFinalWires h`
for `6 ≤ h`. -/
noncomputable def seifFinalEquiv {h : ℕ} (hh : 6 ≤ h) : Fin (2 ^ h) ≃ Fin (2 ^ h) :=
  Equiv.ofBijective
    (fun i : Fin (2 ^ h) =>
      (seifFinalWires h)[i.1]'(by
        rw [(seifFinalWires_perm hh).length_eq, List.length_finRange]; exact i.2))
    (by
      have hperm := seifFinalWires_perm hh
      have hnd : (seifFinalWires h).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
      refine ⟨fun i j hij => Fin.ext (nodup_getElem_eq_of_eq hnd _ _ hij), fun w => ?_⟩
      have hw : w ∈ seifFinalWires h := hperm.mem_iff.mpr (List.mem_finRange w)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      have hidx' : idx < 2 ^ h := by
        rw [hperm.length_eq, List.length_finRange] at hidx; exact hidx
      exact ⟨⟨idx, hidx'⟩, rfl⟩)

/-- **Seiferas (2009) `O(h)`-depth sorting network on `2 ^ h` wires**: exact `bubbleSortNet` for
`h < 6` (`N ≤ 32`), and relabeled `seifMainNet h ++ seifEndgameNet h` for `h ≥ 6`. -/
noncomputable def seiferasSortNet (h : ℕ) : ComparatorNet (2 ^ h) :=
  if hh : 6 ≤ h then
    relabelNet (seifFinalEquiv hh).symm (seifMainNet h ++ seifEndgameNet h)
  else
    bubbleSortNet (2 ^ h)

/-- Explicit linear depth constant for `seiferasSortNet`. -/
noncomputable def seiferasDepthConst : ℕ := 15 * seifStepDepth + 256

theorem seifMainNet_valid_and_length {h : ℕ} (hh : 6 ≤ h) :
    NetValid (seifMainNet h) ∧ (seifMainNet h).length ≤ (15 * h + 2) * seifStepDepth := by
  obtain ⟨ht_le, _, hlt_end, _⟩ := seifEndTime_spec hh
  have hval : NetValid (seifMainNet h) := by
    rw [netValid_iff]
    intro layer hlayer
    rw [seifMainNet, List.mem_flatMap] at hlayer
    obtain ⟨t, ht, hl⟩ := hlayer
    have ht' : t < seifEndTime h := List.mem_range.mp ht
    exact (netValid_iff _).mp
      (seifStepNet_props.{0} hh (fun s hs => hlt_end s (by omega)) (hlt_end t ht')).1 layer hl
  have hlen : (seifMainNet h).length ≤ seifEndTime h * seifStepDepth := by
    rw [seifMainNet]
    have hstep : ∀ k ≤ seifEndTime h,
        ((List.range k).flatMap (seifStepNet h)).length ≤ k * seifStepDepth := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have h1 := ih (by omega)
        have h2 := (seifStepNet_props.{0} hh (fun s hs => hlt_end s (by omega))
          (hlt_end k (by omega))).2.1
        nlinarith
    exact hstep (seifEndTime h) le_rfl
  exact ⟨hval, hlen.trans (Nat.mul_le_mul_right _ ht_le)⟩

theorem seifEndgameNet_props {h : ℕ} (hh : 6 ≤ h) :
    NetValid (seifEndgameNet h) ∧
    (seifEndgameNet h).length ≤ 256 ∧
    ∀ {α : Type*} [LinearOrder α] (x : Fin (2 ^ h) → α) (b : ℕ) (hb : b < 2 ^ (h - 4))
        (k : Fin 16),
      applyNet (seifEndgameNet h) x
          ((seifSubtreeWires h b)[k.1]'(by rw [seifSubtreeWires_length hh hb]; exact k.2)) =
        applyNet (bubbleSortNet 16)
          (fun j : Fin 16 => x ((seifSubtreeWires h b)[j.1]'(by
            rw [seifSubtreeWires_length hh hb]; exact j.2))) k := by
  have hnd_all : (seifFinalWires h).Nodup :=
    (seifFinalWires_perm hh).nodup_iff.mpr (List.nodup_finRange _)
  have hnd_parts := List.nodup_flatMap.mp hnd_all
  have hnd_sub : ∀ b < 2 ^ (h - 4), (seifSubtreeWires h b).Nodup := fun b hb =>
    hnd_parts.1 b (List.mem_range.mpr hb)
  have hdisj_sub : ∀ b₁ b₂, b₁ < 2 ^ (h - 4) → b₂ < 2 ^ (h - 4) → b₁ ≠ b₂ →
      ∀ w ∈ seifSubtreeWires h b₁, w ∉ seifSubtreeWires h b₂ := by
    intro b₁ b₂ hb1 hb2 hne
    exact pairwise_forall_symm hnd_parts.2 (fun _ _ hab w hw1 hw2 => hab hw2 hw1)
      b₁ (List.mem_range.mpr hb1) b₂ (List.mem_range.mpr hb2) hne
  set nets := (List.range (2 ^ (h - 4))).map fun b =>
    embedByList (by positivity) (seifSubtreeWires h b) (bubbleSortNet 16)
  have hvalid : ∀ net ∈ nets, NetValid net := by
    intro net hnet
    rw [List.mem_map] at hnet
    obtain ⟨b, hb, rfl⟩ := hnet
    have hb' := List.mem_range.mp hb
    exact embedByList_valid (by positivity) (hnd_sub b hb') (seifSubtreeWires_length hh hb')
      (bubbleSortNet_valid 16)
  have hdisj : nets.Pairwise fun n₁ n₂ => ∀ w ∈ netWires n₁, w ∉ netWires n₂ := by
    rw [List.pairwise_map]
    refine pairwise_imp_of_mem List.nodup_range ?_
    intro b₁ hb1 b₂ hb2 hne w hw1 hw2
    exact hdisj_sub b₁ b₂ (List.mem_range.mp hb1) (List.mem_range.mp hb2) hne w
      (netWires_embedByList_subset (by positivity)
        (seifSubtreeWires_length hh (List.mem_range.mp hb1)) _ w hw1)
      (netWires_embedByList_subset (by positivity)
        (seifSubtreeWires_length hh (List.mem_range.mp hb2)) _ w hw2)
  obtain ⟨hzip_valid, hzip_eval⟩ := zipLayers_valid_and_eval hvalid hdisj
  have hlen_le : (seifEndgameNet h).length ≤ 256 := by
    rw [seifEndgameNet]
    refine zipLayers_length_le fun n hn => ?_
    rw [List.mem_map] at hn
    obtain ⟨b, _, rfl⟩ := hn
    rw [embedByList_length]
    exact bubbleSortNet_length_le 16
  refine ⟨hzip_valid, hlen_le, fun {α} _ x b hb k => ?_⟩
  rw [seifEndgameNet, hzip_eval x]
  set w0 := (seifSubtreeWires h b)[k.1]'(by rw [seifSubtreeWires_length hh hb]; exact k.2)
  have hw0_mem : w0 ∈ seifSubtreeWires h b := List.getElem_mem _
  have hfold : ∀ (bs : List ℕ) (y : Fin (2 ^ h) → α),
      bs.Nodup → (∀ b' ∈ bs, b' < 2 ^ (h - 4)) →
      ((bs.map fun b' =>
          embedByList (by positivity) (seifSubtreeWires h b') (bubbleSortNet 16)).foldl
        (fun acc net => applyNet net acc) y) w0 =
        if b ∈ bs then
          applyNet (embedByList (by positivity) (seifSubtreeWires h b) (bubbleSortNet 16)) y w0
        else y w0 := by
    intro bs
    induction bs with
    | nil => intro y _ _; simp
    | cons b' bs' ih =>
      intro y hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.foldl_cons]
      have hsub' : ∀ c ∈ bs', c < 2 ^ (h - 4) := fun c hc => hsub c (List.mem_cons_of_mem b' hc)
      by_cases hbeq : b' = b
      · subst hbeq
        rw [ih _ hnd.2 hsub', ite_eq_right hnd.1, ite_eq_left List.mem_cons_self]
      · have hfix : ∀ u ∈ seifSubtreeWires h b,
            applyNet (embedByList (by positivity) (seifSubtreeWires h b') (bubbleSortNet 16)) y u =
              y u := fun u hu =>
          applyNet_embedByList_notMem (by positivity)
            (seifSubtreeWires_length hh (hsub b' List.mem_cons_self)) _ y
            (hdisj_sub b b' hb (hsub b' List.mem_cons_self) (Ne.symm hbeq) u hu)
        set y' :=
          applyNet (embedByList (by positivity) (seifSubtreeWires h b') (bubbleSortNet 16)) y
        have hagree :
            applyNet (embedByList (by positivity) (seifSubtreeWires h b) (bubbleSortNet 16))
              y' w0 =
            applyNet (embedByList (by positivity) (seifSubtreeWires h b) (bubbleSortNet 16))
              y w0 := by
          rw [applyNet_embedByList_getElem (by positivity) (hnd_sub b hb)
              (seifSubtreeWires_length hh hb),
            applyNet_embedByList_getElem (by positivity) (hnd_sub b hb)
              (seifSubtreeWires_length hh hb)]
          congr 1; funext j; exact hfix _ (List.getElem_mem _)
        rw [ih y' hnd.2 hsub']
        have hmem_iff : b ∈ b' :: bs' ↔ b ∈ bs' := by simp [List.mem_cons, Ne.symm hbeq]
        by_cases hm' : b ∈ bs'
        · rw [ite_eq_left hm', ite_eq_left (hmem_iff.mpr hm'), hagree]
        · rw [ite_eq_right hm', ite_eq_right (mt hmem_iff.mp hm'), hfix w0 hw0_mem]
  rw [hfold (List.range (2 ^ (h - 4))) x List.nodup_range (fun _ hc => List.mem_range.mp hc),
    ite_eq_left (List.mem_range.mpr hb)]
  exact applyNet_embedByList_getElem (by positivity) (hnd_sub b hb)
    (seifSubtreeWires_length hh hb) (bubbleSortNet 16) x k

theorem seiferasSortNet_valid (h : ℕ) : NetValid (seiferasSortNet h) := by
  unfold seiferasSortNet
  split_ifs with hh
  · exact relabelNet_valid _
      (netValid_append (seifMainNet_valid_and_length hh).1 (seifEndgameNet_props.{0} hh).1)
  · exact bubbleSortNet_valid (2 ^ h)

theorem seiferasSortNet_length_le (h : ℕ) :
    (seiferasSortNet h).length ≤ seiferasDepthConst * (h + 1) := by
  unfold seiferasSortNet seiferasDepthConst
  split_ifs with hh
  · rw [relabelNet_length, List.length_append]
    have h1 := (seifMainNet_valid_and_length hh).2
    have h2 := (seifEndgameNet_props.{0} hh).2.1
    nlinarith
  · have hpow : 2 ^ h ≤ 32 := by
      have : h ≤ 5 := by omega
      calc 2 ^ h ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) this
        _ = 32 := by norm_num
    have h1 := bubbleSortNet_length_le (2 ^ h)
    have hsq : 2 ^ h * 2 ^ h ≤ 1024 := Nat.mul_le_mul hpow hpow
    have h2 : 4096 ≤ seifStepDepth := le_max_left _ _
    have h3 : 1 ≤ h + 1 := by omega
    nlinarith

/-! ## Semantic API lemmas for `SeiferasSort` -/

theorem seifWires_zero_eq (h d b : ℕ) :
    seifWires h 0 d b = if d = 0 ∧ b = 0 then List.finRange (2 ^ h) else [] := by
  rw [seifWires]

theorem seifWires_succ_eq (h t d b : ℕ) :
    seifWires h (t + 1) d b =
      if d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d then
        (if seifDRoot h t < d then
            let L := seifWires h t (d - 1) (b / 2)
            if b % 2 = 0 then (L.drop (seifFringe h t (d - 1))).take (seifDown h t (d - 1))
            else (L.drop (seifBagSize h t (d - 1) / 2)).take (seifDown h t (d - 1))
          else []) ++
        (if d + 1 < h then
            let L0 := seifWires h t (d + 1) (2 * b)
            let L1 := seifWires h t (d + 1) (2 * b + 1)
            let r := seifBagSize h t (d + 1) / 2
            let f := seifFringe h t (d + 1)
            let down := seifDown h t (d + 1)
            L0.take f ++ L0.drop (r + down) ++ L1.take f ++ L1.drop (r + down)
          else [])
      else [] := by
  rw [seifWires]

theorem seifBagNet_eq_bubble {h t d b : ℕ}
    (hsp : d = seifDRoot h t ∧ seifIsSplit h t d = true) :
    seifBagNet h t d b =
      embedByList (by positivity) (seifWires h t d b) (bubbleSortNet (seifBagSize h t d)) := by
  rw [seifBagNet, ite_eq_left hsp]

theorem seifBagNet_eq_nearSep {h t d b : ℕ}
    (hsp : ¬(d = seifDRoot h t ∧ seifIsSplit h t d = true)) :
    seifBagNet h t d b =
      embedByList (by positivity) (seifWires h t d b)
        (nearSeparatorNet (seifBagSize h t d / 2) (seifFringe h t d)) := by
  rw [seifBagNet, ite_eq_right hsp]

/-- Prefix of `seifMainNet` executing steps `0 .. k - 1`. -/
noncomputable def seifMainNetPrefix (h k : ℕ) : ComparatorNet (2 ^ h) :=
  (List.range k).flatMap (seifStepNet h)

theorem seifMainNetPrefix_zero (h : ℕ) : seifMainNetPrefix h 0 = [] := by
  simp [seifMainNetPrefix]

theorem seifMainNetPrefix_succ (h k : ℕ) :
    seifMainNetPrefix h (k + 1) = seifMainNetPrefix h k ++ seifStepNet h k := by
  simp [seifMainNetPrefix, List.range_succ, List.flatMap_append]

theorem seifMainNet_eq_prefix (h : ℕ) : seifMainNet h = seifMainNetPrefix h (seifEndTime h) := by
  rfl

theorem mem_seifSubtreeWires_iff {h b : ℕ} {w : Fin (2 ^ h)} :
    w ∈ seifSubtreeWires h b ↔
      ∃ m < 4, ∃ c < 2 ^ m, w ∈ seifWires h (seifEndTime h) (h - 4 + m) (b * 2 ^ m + c) := by
  simp [seifSubtreeWires]

private theorem flatMap_getElem_const_len {α : Type*} (n c : ℕ) (f : ℕ → List α)
    (hlen : ∀ b < n, (f b).length = c) (b k : ℕ) (hb : b < n) (hk : k < c) :
    ((List.range n).flatMap f)[b * c + k]'(by
      rw [list_flatMap_length_const _ _ c (fun a ha => hlen a (List.mem_range.mp ha)),
        List.length_range]
      nlinarith) = (f b)[k]'(by rw [hlen b hb]; exact hk) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    have hlen_prefix : ((List.range n).flatMap f).length = n * c := by
      rw [list_flatMap_length_const _ _ c (fun a ha => hlen a (by
        have := List.mem_range.mp ha; omega)), List.length_range]
    have hsplit : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlt_all : b * c + k < ((List.range (n + 1)).flatMap f).length := by
      rw [hsplit, List.length_append, hlen_prefix, hlen n (by omega)]
      nlinarith
    trans ((List.range n).flatMap f ++ f n)[b * c + k]'(by rwa [← hsplit])
    · congr 1
    · by_cases hbn : b < n
      · have hlt_pre : b * c + k < ((List.range n).flatMap f).length := by
          rw [hlen_prefix]; nlinarith
        rw [List.getElem_append_left hlt_pre]
        exact ih (fun a ha => hlen a (by omega)) b hbn
      · have hbeq : b = n := by omega
        subst hbeq
        have hge_pre : ((List.range b).flatMap f).length ≤ b * c + k := by
          rw [hlen_prefix]; omega
        rw [List.getElem_append_right hge_pre]
        congr 1; omega

theorem seifFinalEquiv_apply_subtree {h : ℕ} (hh : 6 ≤ h) (b : ℕ) (hb : b < 2 ^ (h - 4))
    (k : Fin 16) :
    seifFinalEquiv hh ⟨b * 16 + k.1, by
        have hpow : 2 ^ h = 2 ^ (h - 4) * 16 := by
          have : h = (h - 4) + 4 := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        nlinarith [k.2]⟩ =
      (seifSubtreeWires h b)[k.1]'(by rw [seifSubtreeWires_length hh hb]; exact k.2) := by
  change ((List.range (2 ^ (h - 4))).flatMap (seifSubtreeWires h))[b * 16 + k.1]'_ = _
  exact flatMap_getElem_const_len (2 ^ (h - 4)) 16 (seifSubtreeWires h)
    (fun b' hb' => seifSubtreeWires_length hh hb') b k.1 hb k.2

theorem seiferasSortNet_eq_relabel {h : ℕ} (hh : 6 ≤ h) :
    seiferasSortNet h =
      relabelNet (seifFinalEquiv hh).symm (seifMainNet h ++ seifEndgameNet h) := by
  rw [seiferasSortNet, dite_eq_left hh]

theorem seiferasSortNet_eq_bubble {h : ℕ} (hh : ¬6 ≤ h) :
    seiferasSortNet h = bubbleSortNet (2 ^ h) := by
  rw [seiferasSortNet, dite_eq_right hh]

theorem seifAllWires_eq (h t : ℕ) :
    seifAllWires h t =
      ((List.range h).flatMap fun d => (List.range (2 ^ d)).map fun b => (d, b)).flatMap
        fun p => seifWires h t p.1 p.2 := by
  rw [seifAllWires, seifAllBags]

end Papers.arxiv_1507_03819
