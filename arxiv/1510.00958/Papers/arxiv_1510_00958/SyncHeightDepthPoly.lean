module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00958.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Papers.arxiv_1510_00958.CompleteTree
import Papers.arxiv_1510_00958.DepthPoly
import Papers.arxiv_1510_00958.ParentArray
import Papers.arxiv_1510_00958.TreeNP

/-!
# Synchronized Height-Depth & Complete/Degenerate Combined Algorithms (`arXiv:1510.00958`, §5.1)

This module formalizes the polynomial-time realizability results from Section 5.1 (`sect:combined`)
of `arXiv:1510.00958`:

* Exact combinatorial characterizations and `P` membership for synchronized `(height, depth)`
  realizability on `k`-ary trees (`SyncHeightDepthRealizable k`) and full `k`-ary trees
  (`FullSyncHeightDepthRealizable k`).
* Polynomial-time realizability of complete `k`-ary trees and degenerate trees given synchronized
  `(size, (height, depth))` triples (`CompleteSyncSizeHeightDepthRealizable k` and
  `DegenerateSyncSizeHeightDepthRealizable`).

## Main results

* `mem_syncHeightDepthRealizable_iff`, `SyncHeightDepthRealizable_mem_P`
* `mem_fullSyncHeightDepthRealizable_iff`, `FullSyncHeightDepthRealizable_mem_P`
* `CompleteSyncSizeHeightDepthRealizable_mem_P`, `DegenerateSyncSizeHeightDepthRealizable_mem_P`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 5.1: Synchronized Height and Depth (`E(I_{H,D})`) -/

private theorem countP_flatMap {α : Type*} (p : α → Bool) {β : Type*}
    (f : β → List α) : ∀ l : List β,
    (l.flatMap f).countP p = (l.map fun x => (f x).countP p).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons,
      countP_flatMap p f xs]

private theorem countP_level_eq_countP_heightDepthsFrom (P : ℕ → Bool) :
    ∀ (d0 d : ℕ) (t : RootedTree),
      (t.level d).countP (fun u => P u.height) =
        (t.heightDepthsFrom d0).countP (fun p => P p.1 && (p.2 == d0 + d)) := by
  intro d0 d
  induction d generalizing d0 with
  | zero =>
    intro t
    cases t with
    | node cs =>
      simp only [RootedTree.level_zero, RootedTree.heightDepthsFrom_node, List.countP_cons,
        List.countP_nil, Nat.add_zero, beq_self_eq_true, Bool.and_true]
      have hzero : (cs.flatMap (RootedTree.heightDepthsFrom (d0 + 1))).countP
          (fun p => P p.1 && (p.2 == d0)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        obtain ⟨c, _, hcp⟩ := List.mem_flatMap.mp hp
        have hge : d0 + 1 ≤ p.2 := by
          have hd : p.2 ∈ c.depthsFrom (d0 + 1) := by
            rw [← RootedTree.map_snd_heightDepthsFrom]
            exact List.mem_map_of_mem hcp
          rw [RootedTree.depthsFrom_eq_map] at hd
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hd
          omega
        have hne : p.2 ≠ d0 := by omega
        simp [beq_eq_false_iff_ne.mpr hne]
      omega
  | succ d ih =>
    intro t
    cases t with
    | node cs =>
      have hne : (d0 == d0 + (d + 1)) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [RootedTree.level_succ, RootedTree.heightDepthsFrom_node, List.countP_cons, hne,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, countP_flatMap]
      congr 1
      apply List.map_congr_left
      intro c _
      have := ih (d0 + 1) c
      rwa [show d0 + 1 + d = d0 + (d + 1) by omega] at this

private theorem countP_level_eq_countP_heightDepths (P : ℕ → Bool) (d : ℕ) (t : RootedTree) :
    (t.level d).countP (fun u => P u.height) =
      t.heightDepths.countP (fun p => P p.1 && (p.2 == d)) := by
  simpa [RootedTree.heightDepths_eq_heightDepthsFrom] using
    countP_level_eq_countP_heightDepthsFrom P 0 d t

private theorem count_heightDepths_eq_countP_level (h d : ℕ) (t : RootedTree) :
    t.heightDepths.count (h, d) = (t.level d).countP (fun u => u.height == h) := by
  rw [countP_level_eq_countP_heightDepths (fun x => x == h) d t, List.count_eq_countP]
  have hfn : (fun p : ℕ × ℕ => p == (h, d)) = (fun p => (p.1 == h) && (p.2 == d)) := by
    funext ⟨a, b⟩; rfl
  rw [hfn]

private theorem level_isKary {k : ℕ} {t : RootedTree} (ht : t.IsKary k) :
    ∀ d, ∀ u ∈ t.level d, u.IsKary k := by
  intro d
  induction d generalizing t with
  | zero =>
    intro u hu; simp only [RootedTree.level_zero, List.mem_singleton] at hu; rwa [hu]
  | succ d ih =>
    cases t with
    | node cs =>
      rw [RootedTree.isKary_node] at ht
      intro u hu
      simp only [RootedTree.level_succ, List.mem_flatMap] at hu
      obtain ⟨c, hc, hcu⟩ := hu
      exact ih (ht.2 c hc) u hcu

private theorem level_isFullKary {k : ℕ} {t : RootedTree} (ht : t.IsFullKary k) :
    ∀ d, ∀ u ∈ t.level d, u.IsFullKary k := by
  intro d
  induction d generalizing t with
  | zero =>
    intro u hu; simp only [RootedTree.level_zero, List.mem_singleton] at hu; rwa [hu]
  | succ d ih =>
    cases t with
    | node cs =>
      rw [RootedTree.isFullKary_node] at ht
      intro u hu
      simp only [RootedTree.level_succ, List.mem_flatMap] at hu
      obtain ⟨c, hc, hcu⟩ := hu
      exact ih (ht.2 c hc) u hcu

private theorem flatMap_level_children_eq (d : ℕ) (t : RootedTree) :
    (t.level d).flatMap RootedTree.children = t.level (d + 1) := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    cases d with
    | zero =>
      clear ih
      simp only [RootedTree.level_zero, RootedTree.level_succ, List.flatMap_singleton,
        RootedTree.children_node]
      induction cs with
      | nil => rfl
      | cons _ _ ihc => rw [List.flatMap_cons, RootedTree.level_zero, List.singleton_append, ← ihc]
    | succ d =>
      simp only [RootedTree.level_succ, List.flatMap_assoc]
      exact List.flatMap_congr fun c hc => ih c hc d

private theorem height_lt_numNodes (t : RootedTree) : t.height < t.numNodes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    cases cs with
    | nil => simp
    | cons c cs' =>
      rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil c cs'), RootedTree.numNodes_node]
      have hmem : listMax ((c :: cs').map RootedTree.height) ∈
          (c :: cs').map RootedTree.height := listMax_mem_of_ne_nil (by simp)
      obtain ⟨u, hu, hue⟩ := List.mem_map.mp hmem
      have h1 : u.height < u.numNodes := ih u hu
      have h2 : u.numNodes ≤ ((c :: cs').map RootedTree.numNodes).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hu)
      omega

private theorem range_reverse_split (Hmax h : ℕ) (hle : h ≤ Hmax) :
    (List.range (Hmax + 1)).reverse =
      ((List.range (Hmax - h)).map fun t => Hmax - t) ++ (List.range (h + 1)).reverse := by
  have h1 : Hmax + 1 = (h + 1) + (Hmax - h) := by omega
  rw [h1, List.range_add, List.reverse_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < Hmax - h := by simpa using hi
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    omega

private theorem sum_range_count_eq_countP_ge (HD : List (ℕ × ℕ)) (Hmax d h : ℕ)
    (hH : ∀ p ∈ HD, p.1 ≤ Hmax) :
    ((List.range (Hmax + 1 - h)).map fun t => HD.count (h + t, d)).sum =
      HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d)) := by
  induction HD with
  | nil => simp
  | cons p ps ih =>
    have hp_le : p.1 ≤ Hmax := hH p List.mem_cons_self
    have hps_le : ∀ q ∈ ps, q.1 ≤ Hmax := fun q hq => hH q (List.mem_cons_of_mem p hq)
    have hsplit : ∀ m : ℕ,
        ((List.range m).map fun t => (p :: ps).count (h + t, d)).sum =
        ((List.range m).map fun t => if p == (h + t, d) then 1 else 0).sum +
          ((List.range m).map fun t => ps.count (h + t, d)).sum := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.sum_append,
          List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
          List.map_singleton, List.sum_singleton, List.sum_singleton, List.sum_singleton, ihm,
          List.count_cons]
        have hsymm : (p == (h + m, d)) = ((h + m, d) == p) := by
          cases p with | mk a b => simp [eq_comm]
        rw [hsymm]; split_ifs <;> omega
    rw [hsplit, ih hps_le, List.countP_cons]
    have hind : ((List.range (Hmax + 1 - h)).map fun t => if p == (h + t, d) then 1 else 0).sum =
        if decide (h ≤ p.1) && (p.2 == d) then 1 else 0 := by
      by_cases hcond : h ≤ p.1 ∧ p.2 = d
      · obtain ⟨h1, h2⟩ := hcond
        have hlt : p.1 - h < Hmax + 1 - h := by omega
        have hpos : ∀ m : ℕ, ((List.range m).map fun t => if p == (h + t, d) then 1 else 0).sum =
            if p.1 - h < m then 1 else 0 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihm]
            by_cases heq : m = p.1 - h
            · have hpeq : p = (h + m, d) := by
                cases p with | mk a b => simp only [Prod.mk.injEq] at h1 h2 ⊢; omega
              have hbt : (p == (h + m, d)) = true := beq_iff_eq.mpr hpeq
              simp only [hbt, ↓reduceIte, show ¬ (p.1 - h < m) by omega,
                show p.1 - h < m + 1 by omega]
            · have hpne : p ≠ (h + m, d) := by
                intro he; cases p with | mk a b => simp only [Prod.mk.injEq] at he; omega
              have hbf : (p == (h + m, d)) = false := beq_eq_false_iff_ne.mpr hpne
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              by_cases hltm : p.1 - h < m
              · simp [hltm, show p.1 - h < m + 1 by omega]
              · simp [hltm, show ¬ (p.1 - h < m + 1) by omega]
        rw [hpos]
        simp only [hlt, h1, h2, decide_true, beq_self_eq_true, Bool.and_true, ↓reduceIte]
      · have hzero : ∀ m : ℕ,
            ((List.range m).map fun t => if p == (h + t, d) then 1 else 0).sum = 0 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihm, Nat.zero_add]
            have hpne : p ≠ (h + m, d) := by
              intro he; apply hcond; cases p with | mk a b => simp only [Prod.mk.injEq] at he; omega
            simp [beq_eq_false_iff_ne.mpr hpne]
        rw [hzero]
        have hbf : (decide (h ≤ p.1) && (p.2 == d)) = false := by
          by_cases h1 : h ≤ p.1
          · have h2 : p.2 ≠ d := fun he => hcond ⟨h1, he⟩
            simp [h1, beq_eq_false_iff_ne.mpr h2]
          · simp [h1]
        simp [hbf]
    rw [hind]; split_ifs <;> omega

private theorem perm_flatMap_compat {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem flatMap_chunks_eq {α : Type*} (L : List α) (m c : ℕ)
    (hlen : L.length ≤ m * c) :
    ((List.range m).flatMap fun idx => (L.drop (idx * c)).take c) = L := by
  have haux : ∀ n : ℕ,
      ((List.range n).flatMap fun idx => (L.drop (idx * c)).take c) = L.take (n * c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihn]
      have h1 : (n + 1) * c = n * c + c := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1]
      apply List.ext_getElem
      · simp; omega
      · intro i hi _
        simp only [List.getElem_take]
        by_cases hlt : i < (L.take (n * c)).length
        · rw [List.getElem_append_left hlt, List.getElem_take]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take,
            List.getElem_drop]
          simp only [List.length_take] at hlt
          have hle : n * c ≤ L.length := by
            simp only [List.length_append, List.length_take, List.length_drop] at hi; omega
          have heq : min (n * c) L.length = n * c := Nat.min_eq_left hle
          congr 1; simp [heq]; omega
  rw [haux m, List.take_of_length_le hlen]

/-- Bottom-up forest construction for both `SyncHeightDepthRealizable` (`full = false`) and
`FullSyncHeightDepthRealizable` (`full = true`). -/
private theorem build_syncHeightDepth_forest {k : ℕ} (hk : 1 ≤ k) (full : Bool)
    (HD : List (ℕ × ℕ))
    (hspine : ∀ h d, HD.count (h + 1, d) ≤ HD.count (h, d + 1))
    (hhall : ∀ h d,
      HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d + 1)) ≤
        k * HD.countP (fun p => decide (h + 1 ≤ p.1) && (p.2 == d)))
    (hfull : full = true → ∀ d,
      HD.countP (fun p => p.2 == d + 1) =
        k * HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d))) :
    let Hmax := listMax (HD.map Prod.fst)
    let Dmax := listMax (HD.map Prod.snd)
    ∀ t ≤ Dmax + 1,
      let d := Dmax + 1 - t
      ∃ B : ℕ → List RootedTree,
        (∀ h, (B h).length = HD.count (h, d)) ∧
        (∀ h, ∀ u ∈ B h, (if full then u.IsFullKary k else u.IsKary k) ∧ u.height = h) ∧
        (((List.range (Hmax + 1)).flatMap fun h =>
          (B h).flatMap fun u => u.heightDepthsFrom d).Perm
            (HD.filter fun p => decide (d ≤ p.2))) := by
  intro Hmax Dmax
  have hHmax : ∀ p ∈ HD, p.1 ≤ Hmax := fun p hp =>
    le_listMax_of_mem (List.mem_map_of_mem hp)
  have hDmax : ∀ p ∈ HD, p.2 ≤ Dmax := fun p hp =>
    le_listMax_of_mem (List.mem_map_of_mem hp)
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => [], fun h => ?_, fun _ _ hu => absurd hu List.not_mem_nil, ?_⟩
    · simp only [List.length_nil]
      symm
      rw [List.count_eq_zero]
      intro hmem
      have := hDmax _ hmem
      omega
    · have hnil : HD.filter (fun p => decide (Dmax + 1 - 0 ≤ p.2)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          have := hDmax p hp; simp [show ¬ (Dmax + 1 ≤ p.2) by omega]
      rw [hnil]
      simp
  | succ t iht =>
    intro ht
    obtain ⟨B1, hB1_len, hB1_spec, hB1_perm⟩ := iht (by omega)
    set d := Dmax + 1 - (t + 1)
    have hd1 : Dmax + 1 - t = d + 1 := by omega
    rw [hd1] at hB1_len hB1_perm
    let spine : ℕ → List RootedTree := fun h => (B1 h).take (HD.count (h + 1, d))
    let rem : ℕ → List RootedTree := fun h => (B1 h).drop (HD.count (h + 1, d))
    have hsp_len : ∀ h, (spine h).length = HD.count (h + 1, d) := fun h => by
      simp only [spine, List.length_take, hB1_len h, Nat.min_eq_left (hspine h d)]
    have hrem_len : ∀ h, (rem h).length = HD.count (h, d + 1) - HD.count (h + 1, d) := fun h => by
      simp only [rem, List.length_drop, hB1_len h]
    have hsp_rem_eq : ∀ h, spine h ++ rem h = B1 h := fun h => List.take_append_drop _ _
    let C_rem : List RootedTree := (List.range (Hmax + 1)).reverse.flatMap rem
    let off : ℕ → ℕ := fun h =>
      ((List.range (Hmax - h)).map fun r => HD.count (Hmax - r + 1, d)).sum
    let totalParents : ℕ :=
      ((List.range (Hmax + 1)).map fun h => HD.count (h + 1, d)).sum
    have hsum_hi : ∀ h ≤ Hmax,
        off h = HD.countP (fun p => decide (h + 2 ≤ p.1) && (p.2 == d)) := by
      intro h hh
      dsimp only [off]
      have h1 := sum_range_count_eq_countP_ge HD Hmax d (h + 2) hHmax
      rw [← h1]
      have hlen_eq : Hmax + 1 - (h + 2) = Hmax - h - 1 := by omega
      by_cases hlt : h = Hmax
      · subst hlt; simp
      · have hstep : Hmax - h = 1 + (Hmax - h - 1) := by omega
        have htop0 : HD.count (Hmax + 1, d) = 0 :=
          List.count_eq_zero.mpr fun hm => by have := hHmax _ hm; omega
        rw [hstep, List.range_add, List.map_append, List.sum_append, List.range_one,
          List.map_singleton, List.sum_singleton, Nat.sub_zero, htop0, Nat.zero_add, hlen_eq]
        have hrev2 : ((List.range (Hmax - h - 1)).map fun r => HD.count (Hmax - (1 + r) + 1, d)) =
            ((List.range (Hmax - h - 1)).map fun r => HD.count (h + 2 + r, d)).reverse := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < Hmax - h - 1 := by simpa using hi
            simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range,
              List.getElem_range]
            congr 2; omega
        rw [List.map_map]
        change ((List.range (Hmax - h - 1)).map fun r => HD.count (Hmax - (1 + r) + 1, d)).sum = _
        rw [hrev2, List.sum_reverse]
    have htotalParents_eq : totalParents =
        HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d)) := by
      have h1 := sum_range_count_eq_countP_ge HD Hmax d 1 hHmax
      rw [← h1]
      dsimp only [totalParents]
      have htop0 : HD.count (Hmax + 1, d) = 0 :=
        List.count_eq_zero.mpr fun hm => by have := hHmax _ hm; omega
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, htop0, Nat.add_zero]
      have heq : Hmax + 1 - 1 = Hmax := by omega
      rw [heq]
      congr 1; apply List.map_congr_left; intro r _; congr 2; omega
    have hCrem_hi_len : ∀ h ≤ Hmax,
        (((List.range (Hmax - h)).map fun r => Hmax - r).flatMap rem).length ≤
          (k - 1) * off h := by
      intro h hh
      rw [List.length_flatMap, List.map_map]
      have hsub_sum : ∀ m : ℕ, (∀ r < m, HD.count (Hmax - r + 1, d) ≤ HD.count (Hmax - r, d + 1)) →
          ((List.range m).map fun r => (rem (Hmax - r)).length).sum +
            ((List.range m).map fun r => HD.count (Hmax - r + 1, d)).sum =
          ((List.range m).map fun r => HD.count (Hmax - r, d + 1)).sum := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.sum_append,
            List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
            List.map_singleton, List.sum_singleton, List.sum_singleton, List.sum_singleton,
            hrem_len]
          have h1 := ihm fun r hr => hm r (Nat.lt_succ_of_lt hr)
          have h2 := hm m (Nat.lt_succ_self m)
          omega
      have hsum_rem := hsub_sum (Hmax - h) fun r _ => hspine (Hmax - r) d
      have hsum_d1 : ((List.range (Hmax - h)).map fun r => HD.count (Hmax - r, d + 1)).sum =
          HD.countP (fun p => decide (h + 1 ≤ p.1) && (p.2 == d + 1)) := by
        have h1 := sum_range_count_eq_countP_ge HD Hmax (d + 1) (h + 1) hHmax
        rw [← h1]
        have heq : Hmax + 1 - (h + 1) = Hmax - h := by omega
        rw [heq]
        have hrev2 : ((List.range (Hmax - h)).map fun r => HD.count (Hmax - r, d + 1)) =
            ((List.range (Hmax - h)).map fun r => HD.count (h + 1 + r, d + 1)).reverse := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < Hmax - h := by simpa using hi
            simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range,
              List.getElem_range]
            congr 2; omega
        rw [hrev2, List.sum_reverse]
      have hh_inst := hhall (h + 1) d
      rw [← hsum_hi h hh] at hh_inst
      change ((List.range (Hmax - h)).map
        fun r => (rem (Hmax - r)).length).sum + off h = _ at hsum_rem
      rw [hsum_d1] at hsum_rem
      have hkm1 : (k - 1) * off h + off h = k * off h := by
        have hk1 : (k - 1) + 1 = k := by omega
        calc (k - 1) * off h + off h = ((k - 1) + 1) * off h := by ring
          _ = k * off h := by rw [hk1]
      change ((List.range (Hmax - h)).map fun r => (rem (Hmax - r)).length).sum ≤ _
      omega
    have hCrem_len_sub : C_rem.length + totalParents =
        HD.countP (fun p => p.2 == d + 1) := by
      dsimp only [C_rem]
      rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
      have hsub : ∀ m : ℕ,
          ((List.range m).map fun h => (rem h).length).sum +
            ((List.range m).map fun h => HD.count (h + 1, d)).sum =
          ((List.range m).map fun h => HD.count (h, d + 1)).sum := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.sum_append,
            List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
            List.map_singleton, List.sum_singleton, List.sum_singleton, List.sum_singleton,
            hrem_len]
          have h2 := hspine m d
          omega
      have h1 := hsub (Hmax + 1)
      have h2 := sum_range_count_eq_countP_ge HD Hmax (d + 1) 0 hHmax
      simp only [Nat.sub_zero, Nat.zero_add, Nat.zero_le, decide_true, Bool.true_and] at h2
      change ((List.range (Hmax + 1)).map fun h => (rem h).length).sum + totalParents = _ at h1
      rw [h2] at h1
      exact h1
    have hkm1_tot : totalParents * (k - 1) + totalParents = k * totalParents := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc totalParents * (k - 1) + totalParents = ((k - 1) + 1) * totalParents := by ring
        _ = k * totalParents := by rw [hk1]
    have hCrem_len_le : C_rem.length ≤ totalParents * (k - 1) := by
      have h3 := hhall 0 d
      simp only [Nat.zero_le, decide_true, Bool.true_and] at h3
      rw [← htotalParents_eq] at h3
      omega
    have hCrem_len_eq : full = true → C_rem.length = totalParents * (k - 1) := by
      intro hf
      have h3 := hfull hf d
      rw [← htotalParents_eq] at h3
      omega
    have hoff_bound : ∀ h ≤ Hmax, off h + HD.count (h + 1, d) ≤ totalParents := by
      intro h hh
      rw [hsum_hi h hh, htotalParents_eq]
      have h1 : HD.count (h + 1, d) =
          HD.countP (fun p => (p.1 == h + 1) && (p.2 == d)) := by
        rw [List.count_eq_countP]
        have hfn :
            (fun p : ℕ × ℕ => p == (h + 1, d)) = (fun p => (p.1 == h + 1) && (p.2 == d)) := by
          funext ⟨a, b⟩; rfl
        rw [hfn]
      rw [h1]
      have haux : ∀ l : List (ℕ × ℕ),
          l.countP (fun p => decide (h + 2 ≤ p.1) && (p.2 == d)) +
          l.countP (fun p => (p.1 == h + 1) && (p.2 == d)) ≤
          l.countP (fun p => decide (1 ≤ p.1) && (p.2 == d)) := by
        intro l
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.countP_cons]
          by_cases hd_eq : p.2 = d
          · simp only [hd_eq, beq_self_eq_true, Bool.and_true]
            by_cases h1p : h + 2 ≤ p.1
            · have hne : (p.1 == h + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
              simp only [h1p, decide_true, ↓reduceIte, hne, Bool.false_eq_true,
                show 1 ≤ p.1 by omega]
              omega
            · by_cases h2p : p.1 = h + 1
              · have h1f : decide (h + 2 ≤ p.1) = false := decide_eq_false h1p
                rw [h1f]
                simp only [Bool.false_eq_true, ↓reduceIte, h2p, beq_self_eq_true,
                  show 1 ≤ h + 1 by omega, decide_true]
                omega
              · have hne : (p.1 == h + 1) = false := beq_eq_false_iff_ne.mpr h2p
                simp only [h1p, decide_false, Bool.false_eq_true, ↓reduceIte, hne]
                split_ifs <;> omega
          · have hne : (p.2 == d) = false := beq_eq_false_iff_ne.mpr hd_eq
            simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
      exact haux HD
    let extraAt : ℕ → List RootedTree := fun idx => (C_rem.drop (idx * (k - 1))).take (k - 1)
    let B0 : ℕ → List RootedTree := fun h =>
      match h with
      | 0 => List.replicate (HD.count (0, d)) (.node [])
      | h' + 1 =>
        (List.range (HD.count (h' + 1, d))).map fun j =>
          .node (((spine h').getD j (.node [])) :: extraAt (off h' + j))
    have hB0_len : ∀ h, (B0 h).length = HD.count (h, d) := fun h => by cases h <;> simp [B0]
    have hB0_spec : ∀ h, ∀ u ∈ B0 h,
        (if full then u.IsFullKary k else u.IsKary k) ∧ u.height = h := by
      intro h u hu
      cases h with
      | zero =>
        rw [List.eq_of_mem_replicate hu]
        refine ⟨?_, RootedTree.height_leaf⟩
        cases full <;> simp
      | succ h' =>
        simp only [B0, List.mem_map, List.mem_range] at hu
        obtain ⟨j, hj, rfl⟩ := hu
        have hh'_le : h' ≤ Hmax := by
          have hpos : 0 < HD.count (h' + 1, d) := by omega
          have hmem : (h' + 1, d) ∈ HD := List.count_pos_iff.mp hpos
          have := hHmax _ hmem; omega
        have hsp_j : (spine h').getD j (.node []) ∈ B1 h' := by
          have hlt : j < (spine h').length := by rw [hsp_len]; exact hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          have hm : (spine h')[j] ∈ spine h' := List.getElem_mem hlt
          rw [← hsp_rem_eq h']
          exact List.mem_append_left _ hm
        have hex_mem : ∀ v ∈ extraAt (off h' + j),
            (if full then v.IsFullKary k else v.IsKary k) ∧ v.height ≤ h' := by
          intro v hv
          obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hv
          have hr_lt : r < k - 1 := by
            dsimp only [extraAt] at hr
            have := List.length_take_le (k - 1) (C_rem.drop ((off h' + j) * (k - 1)))
            omega
          have hpos_lt : (off h' + j) * (k - 1) + r < C_rem.length := by
            simp only [extraAt, List.length_take, List.length_drop] at hr; omega
          have hv_eq : v = C_rem[(off h' + j) * (k - 1) + r] := by
            rw [← hr_eq]
            simp only [extraAt, List.getElem_take, List.getElem_drop]
          have hv_mem_C : v ∈ C_rem := by rw [hv_eq]; exact List.getElem_mem hpos_lt
          have hv_valid : if full then v.IsFullKary k else v.IsKary k := by
            obtain ⟨r', _, hvr'⟩ := List.mem_flatMap.mp hv_mem_C
            have hvb : v ∈ B1 r' := by rw [← hsp_rem_eq r']; exact List.mem_append_right _ hvr'
            exact (hB1_spec r' v hvb).1
          refine ⟨hv_valid, ?_⟩
          by_contra hgt
          push Not at hgt
          have hsplit := range_reverse_split Hmax h' hh'_le
          have hC_split : C_rem =
              (((List.range (Hmax - h')).map fun t => Hmax - t).flatMap rem) ++
              ((List.range (h' + 1)).reverse.flatMap rem) := by
            dsimp only [C_rem]; rw [hsplit, List.flatMap_append]
          set hiPart := ((List.range (Hmax - h')).map fun t => Hmax - t).flatMap rem
          set loPart := (List.range (h' + 1)).reverse.flatMap rem
          have hhi_le : hiPart.length ≤ (k - 1) * off h' := hCrem_hi_len h' hh'_le
          have hpos_ge : hiPart.length ≤ (off h' + j) * (k - 1) + r := by
            have : (k - 1) * off h' ≤ (off h' + j) * (k - 1) := by
              rw [Nat.mul_comm (k - 1) (off h')]
              exact Nat.mul_le_mul_right (k - 1) (Nat.le_add_right _ _)
            omega
          have hv_lo : v ∈ loPart := by
            have hidx_lo : (off h' + j) * (k - 1) + r - hiPart.length < loPart.length := by
              have hlen_C : C_rem.length = hiPart.length + loPart.length := by
                rw [hC_split, List.length_append]
              omega
            have heq_lo : C_rem[(off h' + j) * (k - 1) + r] =
                loPart[(off h' + j) * (k - 1) + r - hiPart.length] := by
              simp only [hC_split, List.getElem_append_right hpos_ge]
            rw [hv_eq, heq_lo]
            exact List.getElem_mem hidx_lo
          obtain ⟨r0, hr0_mem, hvr0⟩ := List.mem_flatMap.mp hv_lo
          have hr0_le : r0 ≤ h' := by
            rw [List.mem_reverse, List.mem_range] at hr0_mem; omega
          have hvb : v ∈ B1 r0 := by rw [← hsp_rem_eq r0]; exact List.mem_append_right _ hvr0
          have hv_ht : v.height = r0 := (hB1_spec r0 v hvb).2
          omega
        have hex_len_le : (extraAt (off h' + j)).length ≤ k - 1 := List.length_take_le _ _
        have hvalid : if full then
            (RootedTree.node (((spine h').getD j (.node [])) :: extraAt (off h' + j))).IsFullKary k
            else
            (RootedTree.node (((spine h').getD j (.node [])) ::
              extraAt (off h' + j))).IsKary k := by
          cases hf : full
          · simp only [Bool.false_eq_true, ↓reduceIte, RootedTree.isKary_node, List.length_cons]
            refine ⟨by omega, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc'
            · simpa [hf] using (hB1_spec h' _ hsp_j).1
            · simpa [hf] using (hex_mem c hc').1
          · simp only [↓reduceIte, RootedTree.isFullKary_node, List.length_cons]
            have hCeq := hCrem_len_eq hf
            have hidx_lt : off h' + j < totalParents := by
              have := hoff_bound h' hh'_le; omega
            have hex_len_eq : (extraAt (off h' + j)).length = k - 1 := by
              simp only [extraAt, List.length_take, List.length_drop, hCeq]
              have hge : (off h' + j + 1) * (k - 1) ≤ totalParents * (k - 1) :=
                Nat.mul_le_mul_right _ hidx_lt
              rw [Nat.add_mul, Nat.one_mul] at hge
              omega
            refine ⟨Or.inr (by omega), fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc'
            · simpa [hf] using (hB1_spec h' _ hsp_j).1
            · simpa [hf] using (hex_mem c hc').1
        have hht : (RootedTree.node (((spine h').getD j (.node [])) ::
            extraAt (off h' + j))).height = h' + 1 := by
          rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil _ _), List.map_cons, listMax_cons]
          have hsp_ht : ((spine h').getD j (.node [])).height = h' := (hB1_spec h' _ hsp_j).2
          rw [hsp_ht]
          have hex_max : listMax ((extraAt (off h' + j)).map RootedTree.height) ≤ h' := by
            rw [listMax_le_iff]
            intro x hx
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
            exact (hex_mem v hv).2
          rw [max_eq_left hex_max]; omega
        exact ⟨hvalid, hht⟩
    refine ⟨B0, hB0_len, hB0_spec, ?_⟩
    -- Prove multiset preservation for `heightDepthsFrom d`.
    have hB0_split :
        ((List.range (Hmax + 1)).flatMap fun h =>
          (B0 h).flatMap fun u => u.heightDepthsFrom d).Perm
        (((List.range (Hmax + 1)).flatMap fun h => List.replicate (HD.count (h, d)) (h, d)) ++
        ((List.range (Hmax + 1)).flatMap fun h =>
          (B0 h).flatMap fun u => u.children.flatMap (RootedTree.heightDepthsFrom (d + 1)))) := by
      have haux : ∀ hs : List ℕ,
          (hs.flatMap fun h => (B0 h).flatMap fun u => u.heightDepthsFrom d).Perm
          ((hs.flatMap fun h => List.replicate (HD.count (h, d)) (h, d)) ++
           (hs.flatMap fun h =>
              (B0 h).flatMap fun u =>
                u.children.flatMap (RootedTree.heightDepthsFrom (d + 1)))) := by
        intro hs
        induction hs with
        | nil => simp
        | cons h hs' ihs =>
          simp only [List.flatMap_cons]
          have hone : ((B0 h).flatMap fun u => u.heightDepthsFrom d).Perm
              (List.replicate (HD.count (h, d)) (h, d) ++
                (B0 h).flatMap fun u =>
                  u.children.flatMap (RootedTree.heightDepthsFrom (d + 1))) := by
            have hinner : ∀ ls : List RootedTree, (∀ u ∈ ls, u.height = h) →
                (ls.flatMap fun u => u.heightDepthsFrom d).Perm
                (List.replicate ls.length (h, d) ++
                  ls.flatMap fun u =>
                    u.children.flatMap (RootedTree.heightDepthsFrom (d + 1))) := by
              intro ls hls
              induction ls with
              | nil => simp
              | cons u us ihu =>
                have huh := hls u List.mem_cons_self
                cases u with
                | node cs =>
                  simp only [List.flatMap_cons, RootedTree.heightDepthsFrom_node, huh,
                    List.length_cons, List.replicate_succ, RootedTree.children_node,
                    List.cons_append]
                  refine List.Perm.cons (h, d) ?_
                  refine (List.Perm.append_left _
                    (ihu fun x hx => hls x (List.mem_cons_of_mem _ hx))).trans ?_
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.Perm.append_right _ List.perm_append_comm
            have hres := hinner (B0 h) (fun u hu => (hB0_spec h u hu).2)
            rwa [hB0_len h] at hres
          refine (hone.append ihs).trans ?_
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
      exact haux (List.range (Hmax + 1))
    have htop_perm :
        ((List.range (Hmax + 1)).flatMap fun h => List.replicate (HD.count (h, d)) (h, d)).Perm
        (HD.filter fun p => p.2 == d) := by
      rw [List.perm_iff_count]
      intro p
      have hcnt_flat : ∀ (hs : List ℕ), hs.Nodup →
          (hs.flatMap fun h => List.replicate (HD.count (h, d)) (h, d)).count p =
            if p.1 ∈ hs ∧ p.2 = d then HD.count (p.1, d) else 0 := by
        intro hs hnd
        induction hs with
        | nil => simp
        | cons h hs' ihs =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.count_append, ihs hnd.2]
          by_cases heq : p = (h, d)
          · subst heq; simp [hnd.1]
          · have hrep0 : (List.replicate (HD.count (h, d)) (h, d)).count p = 0 :=
              List.count_eq_zero.mpr fun hm => heq (List.eq_of_mem_replicate hm)
            rw [hrep0, Nat.zero_add]
            by_cases hp1 : p.1 = h
            · have hp2 : p.2 ≠ d := fun h2 => heq (by cases p; simp_all)
              simp [hp2]
            · simp [hp1]
      rw [hcnt_flat _ List.nodup_range]
      have hcf : ∀ l : List (ℕ × ℕ), (l.filter fun q : ℕ × ℕ => q.2 == d).count p =
          if p.2 = d then l.count p else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ih =>
          simp only [List.filter_cons]
          by_cases hqd : q.2 = d
          · simp only [hqd, beq_self_eq_true, ↓reduceIte, List.count_cons]
            rw [ih]
            by_cases hqp : q = p
            · subst hqp; simp [hqd]
            · have hbf1 : (q == p) = false := beq_eq_false_iff_ne.mpr hqp
              simp [hbf1]
          · have hbf : (q.2 == d) = false := beq_eq_false_iff_ne.mpr hqd
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [ih, List.count_cons]
            by_cases hpd : p.2 = d
            · have hne1 : q ≠ p := fun h => hqd (by rw [h, hpd])
              simp [hpd, beq_eq_false_iff_ne.mpr hne1]
            · simp [hpd]
      rw [hcf HD]
      by_cases hp2 : p.2 = d
      · have hpeq : (p.1, d) = p := by cases p; simp_all
        by_cases hmem : p ∈ HD
        · have hlt : p.1 < Hmax + 1 := Nat.lt_succ_of_le (hHmax p hmem)
          simp [hp2, hlt, hpeq]
        · have hc0 : HD.count p = 0 := List.count_eq_zero.mpr hmem
          simp [hp2, hpeq, hc0]
      · simp [hp2]
    have hch_perm :
        ((List.range (Hmax + 1)).flatMap fun h => (B0 h).flatMap RootedTree.children).Perm
        ((List.range (Hmax + 1)).flatMap B1) := by
      have hch_each : ∀ h' : ℕ,
          ((B0 (h' + 1)).flatMap RootedTree.children).Perm
          (spine h' ++ (List.range (HD.count (h' + 1, d))).flatMap fun j =>
            extraAt (off h' + j)) := by
        intro h'
        simp only [B0, List.flatMap_map, RootedTree.children_node]
        have hsp_eq : spine h' =
            (List.range (HD.count (h' + 1, d))).map fun j => (spine h').getD j (.node []) := by
          apply List.ext_getElem
          · simp [hsp_len]
          · intro j hj _
            have hj' : j < (spine h').length := by simpa [hsp_len] using hj
            simp only [List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
        conv_rhs => rw [hsp_eq]
        have haux : ∀ l : List ℕ,
            (l.flatMap fun j => ((spine h').getD j (.node [])) :: extraAt (off h' + j)).Perm
            ((l.map fun j => (spine h').getD j (.node [])) ++
              l.flatMap fun j => extraAt (off h' + j)) := by
          intro l
          induction l with
          | nil => simp
          | cons j js ihj =>
            simp only [List.flatMap_cons, List.map_cons, List.cons_append]
            refine List.Perm.cons _ ?_
            refine (List.Perm.append_left _ ihj).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
        exact haux _
      have hch0 : (B0 0).flatMap RootedTree.children = [] := by
        have haux : ∀ n : ℕ,
            (List.replicate n (RootedTree.node [])).flatMap RootedTree.children = [] := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, ihn, RootedTree.children_node]
        exact haux _
      have hsplit0 : ((List.range (Hmax + 1)).flatMap fun h => (B0 h).flatMap RootedTree.children) =
          (List.range Hmax).flatMap fun h' => (B0 (h' + 1)).flatMap RootedTree.children := by
        rw [List.range_succ_eq_map, List.flatMap_cons, hch0, List.nil_append, List.flatMap_map]
      rw [hsplit0]
      have htop0 : HD.count (Hmax + 1, d) = 0 :=
        List.count_eq_zero.mpr fun hm => by have := hHmax _ hm; omega
      have haddTop :
          ((List.range Hmax).flatMap fun h' => (B0 (h' + 1)).flatMap RootedTree.children) =
          ((List.range (Hmax + 1)).flatMap fun h' =>
            (B0 (h' + 1)).flatMap RootedTree.children) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp [B0, htop0]
      rw [haddTop]
      have hcomb : ∀ hs : List ℕ,
          (hs.flatMap fun h' => (B0 (h' + 1)).flatMap RootedTree.children).Perm
          ((hs.flatMap spine) ++
            (hs.flatMap fun h' =>
              (List.range (HD.count (h' + 1, d))).flatMap fun j => extraAt (off h' + j))) := by
        intro hs
        induction hs with
        | nil => simp
        | cons h' hs' ihs =>
          simp only [List.flatMap_cons]
          refine ((hch_each h').append ihs).trans ?_
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
      refine (hcomb (List.range (Hmax + 1))).trans ?_
      have hex_rev :
          ((List.range (Hmax + 1)).flatMap fun h' =>
            (List.range (HD.count (h' + 1, d))).flatMap fun j => extraAt (off h' + j)).Perm
          C_rem := by
        have hrev_p : ((List.range (Hmax + 1)).flatMap fun h' =>
            (List.range (HD.count (h' + 1, d))).flatMap fun j => extraAt (off h' + j)).Perm
          ((List.range (Hmax + 1)).reverse.flatMap fun h' =>
            (List.range (HD.count (h' + 1, d))).flatMap fun j => extraAt (off h' + j)) :=
          perm_flatMap_compat _ (List.reverse_perm _).symm
        refine hrev_p.trans ?_
        have hrev_eq : (List.range (Hmax + 1)).reverse =
            (List.range (Hmax + 1)).map fun r => Hmax - r := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < Hmax + 1 := by simpa using hi
            simp only [List.getElem_reverse, List.length_range, List.getElem_map,
              List.getElem_range]
            omega
        rw [hrev_eq, List.flatMap_map]
        have hpref : ∀ m ≤ Hmax + 1,
            ((List.range m).flatMap fun r =>
              (List.range (HD.count (Hmax - r + 1, d))).flatMap fun j =>
                extraAt (off (Hmax - r) + j)) =
            (List.range ((List.range m).map fun r => HD.count (Hmax - r + 1, d)).sum).flatMap
              extraAt := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihm (by omega)]
            conv_rhs =>
              rw [List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, List.range_add, List.flatMap_append, List.flatMap_map]
            congr 1
            have hoff_eq : off (Hmax - m) =
                ((List.range m).map fun r => HD.count (Hmax - r + 1, d)).sum := by
              have hsub : Hmax - (Hmax - m) = m := by omega
              dsimp only [off]
              rw [hsub]
            rw [hoff_eq]
        rw [hpref (Hmax + 1) le_rfl]
        have hsum_eq : ((List.range (Hmax + 1)).map fun r => HD.count (Hmax - r + 1, d)).sum =
            totalParents := by
          dsimp only [totalParents]
          rw [← List.sum_reverse, ← List.map_reverse, hrev_eq, List.map_map]
          congr 1
          apply List.map_congr_left
          intro r hr
          have := List.mem_range.mp hr
          simp only [Function.comp_apply]
          congr 2; omega
        rw [hsum_eq, flatMap_chunks_eq C_rem totalParents (k - 1) hCrem_len_le]
      have hC_perm_rem : C_rem.Perm ((List.range (Hmax + 1)).flatMap rem) :=
        perm_flatMap_compat rem (List.reverse_perm _)
      refine (List.Perm.append_left _ (hex_rev.trans hC_perm_rem)).trans ?_
      have hmerge : ∀ hs : List ℕ,
          ((hs.flatMap spine) ++ (hs.flatMap rem)).Perm (hs.flatMap B1) := by
        intro hs
        induction hs with
        | nil => simp
        | cons h hs' ihs =>
          simp only [List.flatMap_cons]
          rw [← hsp_rem_eq h, List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          refine List.Perm.trans ?_ (ihs.append_left _)
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
      exact hmerge (List.range (Hmax + 1))
    have hbot_perm :
        ((List.range (Hmax + 1)).flatMap fun h =>
          (B0 h).flatMap fun u => u.children.flatMap (RootedTree.heightDepthsFrom (d + 1))).Perm
        (HD.filter fun p => decide (d + 1 ≤ p.2)) := by
      have h1 : ((List.range (Hmax + 1)).flatMap fun h =>
          (B0 h).flatMap fun u => u.children.flatMap (RootedTree.heightDepthsFrom (d + 1))) =
          ((List.range (Hmax + 1)).flatMap fun h => (B0 h).flatMap RootedTree.children).flatMap
            (RootedTree.heightDepthsFrom (d + 1)) := by
        rw [List.flatMap_assoc]
        apply List.flatMap_congr; intro h _; rw [List.flatMap_assoc]
      have h2 : ((List.range (Hmax + 1)).flatMap fun h =>
          (B1 h).flatMap fun u => u.heightDepthsFrom (d + 1)) =
          ((List.range (Hmax + 1)).flatMap B1).flatMap (RootedTree.heightDepthsFrom (d + 1)) := by
        rw [List.flatMap_assoc]
      rw [h1]
      refine (perm_flatMap_compat _ hch_perm).trans ?_
      rwa [← h2]
    refine hB0_split.trans ((htop_perm.append hbot_perm).trans ?_)
    have hfilt_merge : ∀ l : List (ℕ × ℕ),
        ((l.filter fun p => p.2 == d) ++ (l.filter fun p => decide (d + 1 ≤ p.2))).Perm
          (l.filter fun p => decide (d ≤ p.2)) := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.filter_cons]
        by_cases hpd : p.2 = d
        · simp only [hpd, beq_self_eq_true, ↓reduceIte, show ¬ (d + 1 ≤ d) by omega,
            decide_false, Bool.false_eq_true, le_refl, decide_true, List.cons_append]
          exact List.Perm.cons p ih
        · have hbf : (p.2 == d) = false := beq_eq_false_iff_ne.mpr hpd
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : d + 1 ≤ p.2
          · have hge : d ≤ p.2 := by omega
            simp only [hgt, decide_true, ↓reduceIte, hge]
            exact List.perm_middle.trans (List.Perm.cons p ih)
          · have hge : ¬ (d ≤ p.2) := by omega
            simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, hge]
            exact ih
    exact hfilt_merge HD

/-- **Section 5.1**: Exact combinatorial characterization of synchronized `(height, depth)`
realizability for `k`-ary trees (`k ≥ 1`). -/
theorem mem_syncHeightDepthRealizable_iff {k : ℕ} (hk : 1 ≤ k) (HD : List (ℕ × ℕ)) :
    HD ∈ SyncHeightDepthRealizable k ↔
      (HD.map Prod.snd).count 0 = 1 ∧
      (∀ h d, HD.count (h + 1, d) ≤ HD.count (h, d + 1)) ∧
      (∀ h d,
        HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d + 1)) ≤
          k * HD.countP (fun p => decide (h + 1 ≤ p.1) && (p.2 == d))) := by
  constructor
  · rintro ⟨t, htK, hperm⟩
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hperm.map Prod.snd
      rw [RootedTree.map_snd_heightDepths] at h1
      rw [← h1.count_eq]
      exact RootedTree.count_zero_depths t
    · intro h d
      rw [← hperm.count_eq, ← hperm.count_eq, count_heightDepths_eq_countP_level,
        count_heightDepths_eq_countP_level, ← flatMap_level_children_eq d t, countP_flatMap]
      have haux : ∀ ls : List RootedTree,
          ls.countP (fun u => u.height == h + 1) ≤
            (ls.map fun u => u.children.countP (fun v => v.height == h)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons u us ih =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons]
          by_cases hu : u.height = h + 1
          · simp only [hu, beq_self_eq_true, ↓reduceIte]
            cases u with
            | node cs =>
              have hne : cs ≠ [] := by intro hnil; subst hnil; simp at hu
              rw [RootedTree.height_node_of_ne_nil hne] at hu
              have hmem : listMax (cs.map RootedTree.height) ∈ cs.map RootedTree.height :=
                listMax_mem_of_ne_nil (by simp [hne])
              obtain ⟨v, hv, hvh⟩ := List.mem_map.mp hmem
              have hpos : 0 < cs.countP (fun w => w.height == h) :=
                List.countP_pos_iff.mpr ⟨v, hv, beq_iff_eq.mpr (by omega)⟩
              have hch : (RootedTree.node cs).children = cs := rfl
              rw [hch]; omega
          · simp only [beq_eq_false_iff_ne.mpr hu, Bool.false_eq_true, ↓reduceIte]; omega
      exact haux (t.level d)
    · intro h d
      rw [← hperm.countP_eq, ← hperm.countP_eq,
        ← countP_level_eq_countP_heightDepths (fun x => decide (h ≤ x)) (d + 1) t,
        ← countP_level_eq_countP_heightDepths (fun x => decide (h + 1 ≤ x)) d t,
        ← flatMap_level_children_eq d t, countP_flatMap]
      have haux : ∀ ls : List RootedTree, (∀ u ∈ ls, u.IsKary k) →
          (ls.map fun u => u.children.countP (fun v => decide (h ≤ v.height))).sum ≤
            k * ls.countP (fun u => decide (h + 1 ≤ u.height)) := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons u us ih =>
          have huK := hls u List.mem_cons_self
          have hus := ih fun x hx => hls x (List.mem_cons_of_mem u hx)
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          cases u with
          | node cs =>
            rw [RootedTree.isKary_node] at huK
            have hch : (RootedTree.node cs).children = cs := rfl
            rw [hch]
            by_cases hh1 : h + 1 ≤ (RootedTree.node cs).height
            · simp only [hh1, decide_true, ↓reduceIte, Nat.mul_add, Nat.mul_one]
              have hle : cs.countP (fun v => decide (h ≤ v.height)) ≤ cs.length :=
                List.countP_le_length
              have := huK.1; omega
            · simp only [hh1, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hzero : cs.countP (fun v => decide (h ≤ v.height)) = 0 := by
                rw [List.countP_eq_zero]
                intro v hv
                have hlt := RootedTree.height_lt_of_mem hv
                simp [show ¬ (h ≤ v.height) by omega]
              omega
      exact haux (t.level d) (level_isKary htK d)
  · rintro ⟨hroot, hspine, hhall⟩
    obtain ⟨B, hB_len, hB_spec, hB_perm⟩ :=
      build_syncHeightDepth_forest hk false HD hspine hhall (fun h => by cases h)
        (listMax (HD.map Prod.snd) + 1) le_rfl
    simp only [Nat.sub_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, decide_true,
      List.filter_true] at hB_len hB_spec hB_perm
    set Hmax := listMax (HD.map Prod.fst)
    have hHmax : ∀ p ∈ HD, p.1 ≤ Hmax := fun p hp =>
      le_listMax_of_mem (List.mem_map_of_mem hp)
    have hlen1 : ((List.range (Hmax + 1)).flatMap B).length = 1 := by
      rw [List.length_flatMap]
      have hmap : ((List.range (Hmax + 1)).map fun h => (B h).length) =
          (List.range (Hmax + 1)).map fun h => HD.count (h, 0) :=
        List.map_congr_left fun h _ => hB_len h
      rw [hmap]
      have h1 := sum_range_count_eq_countP_ge HD Hmax 0 0 hHmax
      simp only [Nat.sub_zero, Nat.zero_add, Nat.zero_le, decide_true, Bool.true_and] at h1
      rw [h1]
      have h2 : HD.countP (fun p => p.2 == 0) = (HD.map Prod.snd).count 0 := by
        rw [List.count_eq_countP, List.countP_map]; rfl
      rw [h2, hroot]
    obtain ⟨T, hT_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hT_mem : T ∈ (List.range (Hmax + 1)).flatMap B := by rw [hT_eq]; simp
    obtain ⟨h0, _, hT_B⟩ := List.mem_flatMap.mp hT_mem
    refine ⟨T, (hB_spec h0 T hT_B).1, ?_⟩
    have hflat : ((List.range (Hmax + 1)).flatMap fun h =>
        (B h).flatMap fun u => u.heightDepthsFrom 0) =
        ((List.range (Hmax + 1)).flatMap B).flatMap fun u => u.heightDepthsFrom 0 := by
      rw [List.flatMap_assoc]
    rw [hflat, hT_eq, List.flatMap_singleton] at hB_perm
    exact hB_perm

/-- **Section 5.1 / Section 6**: Exact combinatorial characterization of synchronized
`(height, depth)` realizability for full `k`-ary trees (`k ≥ 1`). -/
theorem mem_fullSyncHeightDepthRealizable_iff {k : ℕ} (hk : 1 ≤ k) (HD : List (ℕ × ℕ)) :
    HD ∈ FullSyncHeightDepthRealizable k ↔
      HD ∈ SyncHeightDepthRealizable k ∧
      (∀ d, HD.countP (fun p => p.2 == d + 1) =
        k * HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d))) := by
  constructor
  · rintro ⟨t, htF, hperm⟩
    refine ⟨⟨t, RootedTree.IsFullKary.isKary htF, hperm⟩, fun d => ?_⟩
    rw [← hperm.countP_eq, ← hperm.countP_eq]
    have h1 := countP_level_eq_countP_heightDepths (fun _ => true) (d + 1) t
    simp only [Bool.true_and, List.countP_true] at h1
    have h2 := countP_level_eq_countP_heightDepths (fun x => decide (1 ≤ x)) d t
    rw [← h1, ← h2, ← flatMap_level_children_eq d t, List.length_flatMap]
    have haux : ∀ ls : List RootedTree, (∀ u ∈ ls, u.IsFullKary k) →
        (ls.map fun u => u.children.length).sum =
          k * ls.countP (fun u => decide (1 ≤ u.height)) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons u us ih =>
        have huF := hls u List.mem_cons_self
        have hus := ih fun x hx => hls x (List.mem_cons_of_mem u hx)
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        cases u with
        | node cs =>
          rw [RootedTree.isFullKary_node] at huF
          rcases huF.1 with h0 | hk'
          · have hnil : cs = [] := List.eq_nil_of_length_eq_zero h0
            subst hnil
            have hch : (RootedTree.node []).children = [] := rfl
            rw [hch]
            simp only [List.length_nil, RootedTree.height_leaf,
              Nat.not_le_of_lt Nat.zero_lt_one, decide_false, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add, Nat.add_zero]
            exact hus
          · have hne : cs ≠ [] := fun hnil => by subst hnil; simp at hk'; omega
            have hpos : 1 ≤ (RootedTree.node cs).height := by
              rw [RootedTree.height_node_of_ne_nil hne]; omega
            have hch : (RootedTree.node cs).children = cs := rfl
            rw [hch]
            simp only [hk', hpos, decide_true, ↓reduceIte, Nat.mul_add, Nat.mul_one]
            omega
    exact haux (t.level d) (level_isFullKary htF d)
  · rintro ⟨hmem, hfull⟩
    obtain ⟨hroot, hspine, hhall⟩ := (mem_syncHeightDepthRealizable_iff hk HD).mp hmem
    obtain ⟨B, hB_len, hB_spec, hB_perm⟩ :=
      build_syncHeightDepth_forest hk true HD hspine hhall (fun _ => hfull)
        (listMax (HD.map Prod.snd) + 1) le_rfl
    simp only [Nat.sub_self, ↓reduceIte, Nat.zero_le, decide_true,
      List.filter_true] at hB_len hB_spec hB_perm
    set Hmax := listMax (HD.map Prod.fst)
    have hHmax : ∀ p ∈ HD, p.1 ≤ Hmax := fun p hp =>
      le_listMax_of_mem (List.mem_map_of_mem hp)
    have hlen1 : ((List.range (Hmax + 1)).flatMap B).length = 1 := by
      rw [List.length_flatMap]
      have hmap : ((List.range (Hmax + 1)).map fun h => (B h).length) =
          (List.range (Hmax + 1)).map fun h => HD.count (h, 0) :=
        List.map_congr_left fun h _ => hB_len h
      rw [hmap]
      have h1 := sum_range_count_eq_countP_ge HD Hmax 0 0 hHmax
      simp only [Nat.sub_zero, Nat.zero_add, Nat.zero_le, decide_true, Bool.true_and] at h1
      rw [h1]
      have h2 : HD.countP (fun p => p.2 == 0) = (HD.map Prod.snd).count 0 := by
        rw [List.count_eq_countP, List.countP_map]; rfl
      rw [h2, hroot]
    obtain ⟨T, hT_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hT_mem : T ∈ (List.range (Hmax + 1)).flatMap B := by rw [hT_eq]; simp
    obtain ⟨h0, _, hT_B⟩ := List.mem_flatMap.mp hT_mem
    refine ⟨T, (hB_spec h0 T hT_B).1, ?_⟩
    have hflat : ((List.range (Hmax + 1)).flatMap fun h =>
        (B h).flatMap fun u => u.heightDepthsFrom 0) =
        ((List.range (Hmax + 1)).flatMap B).flatMap fun u => u.heightDepthsFrom 0 := by
      rw [List.flatMap_assoc]
    rw [hflat, hT_eq, List.flatMap_singleton] at hB_perm
    exact hB_perm

/-- **Section 5.1**: Synchronized `(height, depth)` realizability for `k`-ary trees is in `P`
for every `k ≥ 1`. -/
theorem SyncHeightDepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    SyncHeightDepthRealizable k ∈ P encPairList := by
  let decideHD : List (ℕ × ℕ) → Bool := fun HD =>
    let n := HD.length
    HD.all (fun p => decide (p.1 < n) && decide (p.2 < n)) &&
    (HD.countP (fun p => p.2 == 0) == 1) &&
    ((List.range n).all fun d =>
      (List.range n).all fun h =>
        decide (HD.count (h + 1, d) ≤ HD.count (h, d + 1)) &&
        decide (HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d + 1)) ≤
          k * HD.countP (fun p => decide (h + 1 ≤ p.1) && (p.2 == d))))
  rw [mem_P]
  refine ⟨decideHD, ?_, fun HD => ?_⟩
  · unfold decideHD
    have hlen : ComputableInPolyTime (fun HD : List (ℕ × ℕ) => HD.length)
        encPairList encUnary := by fun_prop
    have hrng : ComputableInPolyTime (fun HD : List (ℕ × ℕ) => List.range HD.length)
        encPairList (encList encUnary) := ComputableInPolyTime.unary_range' hlen
    have hbnd : ComputableInPolyTime
        (fun HD : List (ℕ × ℕ) =>
          HD.all fun p => decide (p.1 < HD.length) && decide (p.2 < HD.length))
        encPairList encBool := by
      refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
      have h1 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.1 < q.1.length))
          (encPair encPairList (encPair encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.fst encNat encNat).comp'
            (ComputableInPolyTime.snd encPairList (encPair encNat encNat)))
          (ComputableInPolyTime.unary_to_binary.comp'
            (hlen.comp' (ComputableInPolyTime.fst encPairList (encPair encNat encNat))))
      have h2 : ComputableInPolyTime (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.2 < q.1.length))
          (encPair encPairList (encPair encNat encNat)) encBool :=
        ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.snd encNat encNat).comp'
            (ComputableInPolyTime.snd encPairList (encPair encNat encNat)))
          (ComputableInPolyTime.unary_to_binary.comp'
            (hlen.comp' (ComputableInPolyTime.fst encPairList (encPair encNat encNat))))
      exact ComputableInPolyTime.bool_and.comp' (h1.prod h2)
    have hroot : ComputableInPolyTime
        (fun HD : List (ℕ × ℕ) => HD.countP (fun p => p.2 == 0) == 1)
        encPairList encBool := by
      have hc : ComputableInPolyTime (fun HD : List (ℕ × ℕ) => HD.countP fun p => p.2 == 0)
          encPairList encUnary :=
        ComputableInPolyTime.countPWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.beq
            ((ComputableInPolyTime.snd encNat encNat).comp'
              (ComputableInPolyTime.snd encPairList (encPair encNat encNat)))
            (ComputableInPolyTime.const 0))
      exact ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 1)
    have hloop : ComputableInPolyTime
        (fun HD : List (ℕ × ℕ) => (List.range HD.length).all fun d =>
          (List.range HD.length).all fun h =>
            decide (HD.count (h + 1, d) ≤ HD.count (h, d + 1)) &&
            decide (HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d + 1)) ≤
              k * HD.countP (fun p => decide (h + 1 ≤ p.1) && (p.2 == d))))
        encPairList encBool := by
      refine ComputableInPolyTime.allWithInput hrng ?_
      let enc1 := encPair encPairList encUnary
      refine ComputableInPolyTime.allWithInput
        (hrng.comp' (ComputableInPolyTime.fst encPairList encUnary)) ?_
      let enc2 := encPair enc1 encUnary
      have hHD : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1)
          enc2 encPairList :=
        (ComputableInPolyTime.fst encPairList encUnary).comp'
          (ComputableInPolyTime.fst enc1 encUnary)
      have hd : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.2)
          enc2 encUnary :=
        (ComputableInPolyTime.snd encPairList encUnary).comp'
          (ComputableInPolyTime.fst enc1 encUnary)
      have hh : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2)
          enc2 encUnary := ComputableInPolyTime.snd enc1 encUnary
      have hh1 := ComputableInPolyTime.unary_add' hh (ComputableInPolyTime.const 1)
      have hd1 := ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)
      have hc1 : ComputableInPolyTime
          (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1.count (q.2 + 1, q.1.2))
          enc2 encUnary :=
        ComputableInPolyTime.countWithInput hHD
          ((ComputableInPolyTime.unary_to_binary.comp' hh1).prod
            (ComputableInPolyTime.unary_to_binary.comp' hd))
      have hc2 : ComputableInPolyTime
          (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1.count (q.2, q.1.2 + 1))
          enc2 encUnary :=
        ComputableInPolyTime.countWithInput hHD
          ((ComputableInPolyTime.unary_to_binary.comp' hh).prod
            (ComputableInPolyTime.unary_to_binary.comp' hd1))
      have hsp := ComputableInPolyTime.unary_le' hc1 hc2
      have hcp1 : ComputableInPolyTime
          (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
            q.1.1.countP fun p => decide (q.2 ≤ p.1) && (p.2 == q.1.2 + 1))
          enc2 encUnary := by
        refine ComputableInPolyTime.countPWithInput hHD ?_
        have hq := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
        have hp := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
        have hle := ComputableInPolyTime.binary_le'
          (ComputableInPolyTime.unary_to_binary.comp' (hh.comp' hq))
          ((ComputableInPolyTime.fst encNat encNat).comp' hp)
        have heq := ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encNat encNat).comp' hp)
          (ComputableInPolyTime.unary_to_binary.comp' (hd1.comp' hq))
        exact ComputableInPolyTime.bool_and.comp' (hle.prod heq)
      have hcp2 : ComputableInPolyTime
          (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
            q.1.1.countP fun p => decide (q.2 + 1 ≤ p.1) && (p.2 == q.1.2))
          enc2 encUnary := by
        refine ComputableInPolyTime.countPWithInput hHD ?_
        have hq := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
        have hp := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
        have hle := ComputableInPolyTime.binary_le'
          (ComputableInPolyTime.unary_to_binary.comp' (hh1.comp' hq))
          ((ComputableInPolyTime.fst encNat encNat).comp' hp)
        have heq := ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encNat encNat).comp' hp)
          (ComputableInPolyTime.unary_to_binary.comp' (hd.comp' hq))
        exact ComputableInPolyTime.bool_and.comp' (hle.prod heq)
      have hhl := ComputableInPolyTime.unary_le' hcp1
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hcp2)
      exact ComputableInPolyTime.bool_and.comp' (hsp.prod hhl)
    exact ComputableInPolyTime.bool_and.comp'
      ((ComputableInPolyTime.bool_and.comp' (hbnd.prod hroot)).prod hloop)
  · simp only [decideHD, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      beq_iff_eq]
    rw [mem_syncHeightDepthRealizable_iff hk]
    have hroot_eq : HD.countP (fun p => p.2 == 0) = (HD.map Prod.snd).count 0 := by
      rw [List.count_eq_countP, List.countP_map]; rfl
    rw [hroot_eq]
    constructor
    · rintro ⟨hroot, hspine, hhall⟩
      obtain ⟨t, _, hperm⟩ := (mem_syncHeightDepthRealizable_iff hk HD).mpr ⟨hroot, hspine, hhall⟩
      have hlen_t : t.numNodes = HD.length := by
        rw [← RootedTree.length_depths, ← RootedTree.map_snd_heightDepths, List.length_map]
        exact hperm.length_eq
      refine ⟨⟨fun p hp => ?_, hroot⟩, fun d _ h _ => ⟨hspine h d, hhall h d⟩⟩
      have hp1 : p.1 ∈ t.heights := by
        rw [← RootedTree.map_fst_heightDepths]
        exact List.mem_map_of_mem (hperm.symm.subset hp)
      have hp2 : p.2 ∈ t.depths := by
        rw [← RootedTree.map_snd_heightDepths]
        exact List.mem_map_of_mem (hperm.symm.subset hp)
      have h1 : p.1 ≤ t.height := RootedTree.mem_heights_le hp1
      have h2 : p.2 ≤ t.height := by
        rw [← RootedTree.listMax_depths]; exact le_listMax_of_mem hp2
      have h3 := height_lt_numNodes t
      omega
    · rintro ⟨⟨hbnd, hroot⟩, hloop⟩
      refine ⟨hroot, fun h d => ?_, fun h d => ?_⟩
      · by_cases hlt : d < HD.length ∧ h < HD.length
        · exact (hloop d hlt.1 h hlt.2).1
        · have hc0 : HD.count (h + 1, d) = 0 := List.count_eq_zero.mpr fun hm => by
            obtain ⟨h1, h2⟩ := hbnd _ hm; omega
          omega
      · by_cases hlt : d < HD.length ∧ h < HD.length
        · exact (hloop d hlt.1 h hlt.2).2
        · have hc0 : HD.countP (fun p => decide (h ≤ p.1) && (p.2 == d + 1)) = 0 := by
            rw [List.countP_eq_zero]
            intro p hp
            obtain ⟨h1, h2⟩ := hbnd p hp
            by_cases hh : h ≤ p.1
            · have hne : p.2 ≠ d + 1 := by omega
              simp [hh, beq_eq_false_iff_ne.mpr hne]
            · simp [hh]
          omega

/-- **Section 5.1 / Section 6**: Synchronized `(height, depth)` realizability for full `k`-ary
trees is in `P` for every `k ≥ 1`. -/
theorem FullSyncHeightDepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    FullSyncHeightDepthRealizable k ∈ P encPairList := by
  obtain ⟨hDec, hDecP, hDecIff⟩ := mem_P.mp (SyncHeightDepthRealizable_mem_P hk)
  let decideFull : List (ℕ × ℕ) → Bool := fun HD =>
    hDec HD &&
    ((List.range HD.length).all fun d =>
      HD.countP (fun p => p.2 == d + 1) ==
        k * HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d)))
  rw [mem_P]
  refine ⟨decideFull, ?_, fun HD => ?_⟩
  · unfold decideFull
    have hlen : ComputableInPolyTime (fun HD : List (ℕ × ℕ) => HD.length)
        encPairList encUnary := by fun_prop
    have hrng := ComputableInPolyTime.unary_range' hlen
    have hloop : ComputableInPolyTime
        (fun HD : List (ℕ × ℕ) => (List.range HD.length).all fun d =>
          HD.countP (fun p => p.2 == d + 1) ==
            k * HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d)))
        encPairList encBool := by
      refine ComputableInPolyTime.allWithInput hrng ?_
      let enc1 := encPair encPairList encUnary
      have hHD := ComputableInPolyTime.fst encPairList encUnary
      have hd := ComputableInPolyTime.snd encPairList encUnary
      have hd1 := ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)
      have hcp1 : ComputableInPolyTime
          (fun q : List (ℕ × ℕ) × ℕ => q.1.countP fun p => p.2 == q.2 + 1) enc1 encUnary :=
        ComputableInPolyTime.countPWithInput hHD
          (ComputableInPolyTime.beq
            ((ComputableInPolyTime.snd encNat encNat).comp'
              (ComputableInPolyTime.snd enc1 (encPair encNat encNat)))
            (ComputableInPolyTime.unary_to_binary.comp'
              (hd1.comp' (ComputableInPolyTime.fst enc1 (encPair encNat encNat)))))
      have hcp2 : ComputableInPolyTime
          (fun q : List (ℕ × ℕ) × ℕ => q.1.countP fun p => decide (1 ≤ p.1) && (p.2 == q.2))
          enc1 encUnary := by
        refine ComputableInPolyTime.countPWithInput hHD ?_
        have hq := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
        have hp := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
        exact ComputableInPolyTime.bool_and.comp'
          ((ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1)
            ((ComputableInPolyTime.fst encNat encNat).comp' hp)).prod
            (ComputableInPolyTime.beq ((ComputableInPolyTime.snd encNat encNat).comp' hp)
              (ComputableInPolyTime.unary_to_binary.comp' (hd.comp' hq))))
      exact ComputableInPolyTime.unary_beq hcp1
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hcp2)
    exact ComputableInPolyTime.bool_and.comp' (hDecP.prod hloop)
  · simp only [decideFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      ← hDecIff]
    rw [mem_fullSyncHeightDepthRealizable_iff hk]
    constructor
    · rintro ⟨hmem, hfull⟩
      exact ⟨hmem, fun d _ => hfull d⟩
    · rintro ⟨hmem, hloop⟩
      refine ⟨hmem, fun d => ?_⟩
      by_cases hd : d < HD.length
      · exact hloop d hd
      · obtain ⟨t, _, hperm⟩ := hmem
        have hlen_t : t.numNodes = HD.length := by
          rw [← RootedTree.length_depths, ← RootedTree.map_snd_heightDepths, List.length_map]
          exact hperm.length_eq
        have hlt_all : ∀ p ∈ HD, p.2 < HD.length := fun p hp => by
          have hp2 : p.2 ∈ t.depths := by
            rw [← RootedTree.map_snd_heightDepths]
            exact List.mem_map_of_mem (hperm.symm.subset hp)
          have h1 : p.2 ≤ t.height := by
            rw [← RootedTree.listMax_depths]; exact le_listMax_of_mem hp2
          have h2 := height_lt_numNodes t; omega
        have hc1 : HD.countP (fun p => p.2 == d + 1) = 0 :=
          List.countP_eq_zero.mpr fun p hp => by
            have := hlt_all p hp
            have hne : p.2 ≠ d + 1 := by omega
            simp [beq_eq_false_iff_ne.mpr hne]
        have hc2 : HD.countP (fun p => decide (1 ≤ p.1) && (p.2 == d)) = 0 :=
          List.countP_eq_zero.mpr fun p hp => by
            have := hlt_all p hp
            have hne : p.2 ≠ d := by omega
            simp [beq_eq_false_iff_ne.mpr hne]
        rw [hc1, hc2, Nat.mul_zero]

/-! ### Section 5.1: Complete and Degenerate Combined `(S, H, D)` Realizability -/

/-- **Section 5.1**: Complete `k`-ary tree realization from synchronized `(size, (height, depth))`
is in `P` for every `k ≥ 1`. -/
theorem CompleteSyncSizeHeightDepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    CompleteSyncSizeHeightDepthRealizable k ∈ P encTripleList := by
  let decideFn : List (ℕ × (ℕ × ℕ)) → Bool := fun SHD =>
    decide (0 < SHD.length) && checkPerm (parentSizeHeightDepths (heapParents k SHD.length)) SHD
  rw [mem_P]
  refine ⟨decideFn, ?_, fun SHD => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun SHD : List (ℕ × (ℕ × ℕ)) => decide (0 < SHD.length))
        encTripleList encBool := by fun_prop
    have hshd : ComputableInPolyTime
        (fun SHD : List (ℕ × (ℕ × ℕ)) => parentSizeHeightDepths (heapParents k SHD.length))
        encTripleList encTripleList :=
      computableInPolyTime_parentSizeHeightDepths.comp'
        ((computableInPolyTime_heapParents hk).comp' (by fun_prop))
    have hchk : ComputableInPolyTime
        (fun SHD : List (ℕ × (ℕ × ℕ)) =>
          checkPerm (parentSizeHeightDepths (heapParents k SHD.length)) SHD)
        encTripleList encBool :=
      (computableInPolyTime_checkPerm (encPair encNat (encPair encNat encNat))).comp'
        (hshd.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp' (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    constructor
    · rintro ⟨t, ⟨_, ht⟩, hperm⟩
      have hlen : t.numNodes = SHD.length := by
        rw [← RootedTree.length_subtreeSizes, ← RootedTree.map_fst_sizeHeightDepths,
          List.length_map]
        exact hperm.length_eq
      have hpos : 0 < SHD.length := by rw [← hlen]; exact RootedTree.numNodes_pos t
      refine ⟨hpos, (parentSizeHeightDepths_heapParents_perm hk hpos).trans ?_⟩
      rw [← hlen, ← ht]; exact hperm
    · rintro ⟨hpos, hperm⟩
      exact ⟨completeKaryTree k SHD.length, ⟨hk, by rw [numNodes_completeKaryTree hk hpos]⟩,
        (parentSizeHeightDepths_heapParents_perm hk hpos).symm.trans hperm⟩

private theorem pathTree_shd_eq (m d : ℕ) :
    (pathTree m).sizeHeightDepthsFrom d =
      (List.range (m + 1)).map fun j => (m + 1 - j, (m - j, d + j)) := by
  induction m generalizing d with
  | zero => simp [pathTree_zero, RootedTree.sizeHeightDepthsFrom_node]
  | succ m ih =>
    rw [pathTree_succ, RootedTree.sizeHeightDepthsFrom_node, List.flatMap_singleton, ih (d + 1)]
    have hnum : (RootedTree.node [pathTree m]).numNodes = m + 2 := by
      simpa [pathTree_succ] using numNodes_pathTree (m + 1)
    have hht : (RootedTree.node [pathTree m]).height = m + 1 := by
      rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil _ _), List.map_singleton,
        listMax_singleton]
      have h1 : (pathTree m).height = m := by
        have hp := heights_pathTree_perm m
        have hmax := perm_listMax_eq hp
        rw [RootedTree.listMax_heights] at hmax
        rw [hmax]
        apply le_antisymm
        · rw [listMax_le_iff]; intro x hx; have := List.mem_range.mp hx; omega
        · exact le_listMax_of_mem (List.mem_range.mpr (Nat.lt_succ_self m))
      omega
    rw [hnum, hht]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.sub_zero, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Prod.mk.injEq]
    omega

/-- **Section 5.1**: Degenerate tree realization from synchronized `(size, (height, depth))`
is in `P`. -/
theorem DegenerateSyncSizeHeightDepthRealizable_mem_P :
    DegenerateSyncSizeHeightDepthRealizable ∈ P encTripleList := by
  let expected : List (ℕ × (ℕ × ℕ)) → List (ℕ × (ℕ × ℕ)) := fun SHD =>
    (List.range SHD.length).map fun j => (SHD.length - j, (SHD.length - 1 - j, j))
  let decideFn : List (ℕ × (ℕ × ℕ)) → Bool := fun SHD =>
    decide (0 < SHD.length) && checkPerm (expected SHD) SHD
  rw [mem_P]
  refine ⟨decideFn, ?_, fun SHD => ?_⟩
  · unfold decideFn expected
    have hpos : ComputableInPolyTime (fun SHD : List (ℕ × (ℕ × ℕ)) => decide (0 < SHD.length))
        encTripleList encBool := by fun_prop
    have hlen : ComputableInPolyTime (fun SHD : List (ℕ × (ℕ × ℕ)) => SHD.length)
        encTripleList encUnary := by fun_prop
    have hexp : ComputableInPolyTime
        (fun SHD : List (ℕ × (ℕ × ℕ)) =>
          (List.range SHD.length).map fun j => (SHD.length - j, (SHD.length - 1 - j, j)))
        encTripleList encTripleList := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hlen) ?_
      have hL := hlen.comp' (ComputableInPolyTime.fst encTripleList encUnary)
      have hj := ComputableInPolyTime.snd encTripleList encUnary
      have hs := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.unary_sub' hL hj)
      have hh := ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' hL (ComputableInPolyTime.const 1)) hj)
      have hd := ComputableInPolyTime.unary_to_binary.comp' hj
      exact hs.prod (hh.prod hd)
    have hchk := (computableInPolyTime_checkPerm (encPair encNat (encPair encNat encNat))).comp'
      (hexp.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp' (hpos.prod hchk)
  · simp only [decideFn, expected, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    constructor
    · rintro ⟨t, hd, hperm⟩
      have hlen : t.numNodes = SHD.length := by
        rw [← RootedTree.length_subtreeSizes, ← RootedTree.map_fst_sizeHeightDepths,
          List.length_map]
        exact hperm.length_eq
      have hpos : 0 < SHD.length := by rw [← hlen]; exact RootedTree.numNodes_pos t
      refine ⟨hpos, ?_⟩
      rw [isDegenerate_eq_pathTree hd] at hperm
      have heq := pathTree_shd_eq (t.numNodes - 1) 0
      change (pathTree (t.numNodes - 1)).sizeHeightDepths = _ at heq
      rw [heq] at hperm
      have hcongr : ((List.range (t.numNodes - 1 + 1)).map fun j =>
          (t.numNodes - 1 + 1 - j, (t.numNodes - 1 - j, 0 + j))) =
          (List.range SHD.length).map fun j => (SHD.length - j, (SHD.length - 1 - j, j)) := by
        rw [show t.numNodes - 1 + 1 = SHD.length by omega, hlen]
        apply List.map_congr_left; intro j _; simp
      rwa [hcongr] at hperm
    · rintro ⟨hpos, hperm⟩
      refine ⟨pathTree (SHD.length - 1), pathTree_isDegenerate _, ?_⟩
      have heq := pathTree_shd_eq (SHD.length - 1) 0
      change (pathTree (SHD.length - 1)).sizeHeightDepths = _ at heq
      rw [heq]
      have hcongr : ((List.range (SHD.length - 1 + 1)).map fun j =>
          (SHD.length - 1 + 1 - j, (SHD.length - 1 - j, 0 + j))) =
          (List.range SHD.length).map fun j => (SHD.length - j, (SHD.length - 1 - j, j)) := by
        rw [show SHD.length - 1 + 1 = SHD.length by omega]
        apply List.map_congr_left; intro j _; simp
      rwa [hcongr]

end Papers.arxiv_1510_00958
