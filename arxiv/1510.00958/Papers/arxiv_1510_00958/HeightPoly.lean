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

public import Papers.arxiv_1510_00958.DepthPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Papers.arxiv_1510_00958.NMTSBase
import Papers.arxiv_1510_00958.StrongNP

/-!
# Height Sequence Realizability (`arXiv:1510.00958`, Section 4.2)

This module formalizes Section 4.2 (`sect:height`) of `arXiv:1510.00958`: exact strand-decomposition
characterizations and polynomial-time decision procedures for `k`-ary, full `k`-ary, complete
`k`-ary, and degenerate trees given a height sequence, together with compiling counterexamples for
the `i = 0` loop endpoint and missing strand-monotonicity check in the paper pseudocode.

## Main results

* `mem_heightRealizable_iff`, `HeightRealizable_mem_P`
* `mem_fullHeightRealizable_iff`, `FullHeightRealizable_mem_P`
* `mem_completeHeightRealizable_iff`, `CompleteHeightRealizable_mem_P`
* `mem_degenerateHeightRealizable_iff`, `DegenerateHeightRealizable_mem_P`
* `height_pseudocode_without_strands_counterexample`, `height_pseudocode_zero_step_counterexample`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 4.2: Height Sequence Realizability (`sect:height`) -/

/-- Number of nodes in `t` with height strictly greater than `h`. -/
private def nodesAbove (h : ℕ) : RootedTree → ℕ
  | .node cs =>
    (if h < (RootedTree.node cs).height then 1 else 0) + (cs.map (nodesAbove h)).sum

/-- Total number of child edges leaving nodes of height strictly greater than `h`. -/
private def edgesFromAbove (h : ℕ) : RootedTree → ℕ
  | .node cs =>
    (if h < (RootedTree.node cs).height then cs.length else 0) + (cs.map (edgesFromAbove h)).sum

private theorem edgesFromAbove_le_mul_nodesAbove {k : ℕ} (h : ℕ) :
    ∀ {t : RootedTree}, t.IsKary k → edgesFromAbove h t ≤ k * nodesAbove h t := by
  intro t
  induction t using RootedTree.ind with
  | h cs ih =>
    intro ht
    rw [RootedTree.isKary_node] at ht
    simp only [edgesFromAbove, nodesAbove, Nat.mul_add]
    have hhead : (if h < (RootedTree.node cs).height then cs.length else 0) ≤
        k * (if h < (RootedTree.node cs).height then 1 else 0) := by
      split_ifs <;> simp [ht.1]
    have htail : ∀ ls : List RootedTree,
        (∀ c ∈ ls, edgesFromAbove h c ≤ k * nodesAbove h c) →
        (ls.map (edgesFromAbove h)).sum ≤ k * (ls.map (nodesAbove h)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons c cs' ihc =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add (hls c List.mem_cons_self)
          (ihc fun x hx => hls x (List.mem_cons_of_mem c hx))
    exact Nat.add_le_add hhead (htail cs fun c hc => ih c hc (ht.2 c hc))

private theorem isFullKary_of_edgesFromAbove_zero_eq {k : ℕ} :
    ∀ {t : RootedTree}, t.IsKary k → edgesFromAbove 0 t = k * nodesAbove 0 t → t.IsFullKary k := by
  intro t
  induction t using RootedTree.ind with
  | h cs ih =>
    intro ht heq
    rw [RootedTree.isKary_node] at ht
    rw [RootedTree.isFullKary_node]
    simp only [edgesFromAbove, nodesAbove, Nat.mul_add] at heq
    have htail_le : ∀ ls : List RootedTree, (∀ c ∈ ls, c.IsKary k) →
        (ls.map (edgesFromAbove 0)).sum ≤ k * (ls.map (nodesAbove 0)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons c cs' ihc =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add (edgesFromAbove_le_mul_nodesAbove 0 (hls c List.mem_cons_self))
          (ihc fun x hx => hls x (List.mem_cons_of_mem c hx))
    have hhead_le : (if 0 < (RootedTree.node cs).height then cs.length else 0) ≤
        k * (if 0 < (RootedTree.node cs).height then 1 else 0) := by
      split_ifs <;> simp [ht.1]
    have htl := htail_le cs ht.2
    have hhead_eq : (if 0 < (RootedTree.node cs).height then cs.length else 0) =
        k * (if 0 < (RootedTree.node cs).height then 1 else 0) := by omega
    have htail_eq : (cs.map (edgesFromAbove 0)).sum = k * (cs.map (nodesAbove 0)).sum := by omega
    constructor
    · cases cs with
      | nil => exact Or.inl rfl
      | cons c cs' =>
        right
        have hpos : 0 < (RootedTree.node (c :: cs')).height := by
          rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil c cs')]; omega
        simp only [hpos, ↓reduceIte, Nat.mul_one] at hhead_eq
        exact hhead_eq
    · have hall : ∀ ls : List RootedTree, (∀ c ∈ ls, c.IsKary k) →
          (∀ c ∈ ls, c.IsKary k → edgesFromAbove 0 c = k * nodesAbove 0 c → c.IsFullKary k) →
          (ls.map (edgesFromAbove 0)).sum = k * (ls.map (nodesAbove 0)).sum →
          ∀ c ∈ ls, c.IsFullKary k := by
        intro ls hls hih hsum
        induction ls with
        | nil => intro _ hc; exact absurd hc List.not_mem_nil
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add] at hsum
          have hc_le := edgesFromAbove_le_mul_nodesAbove 0 (hls c List.mem_cons_self)
          have hcs_le := htail_le cs' fun x hx => hls x (List.mem_cons_of_mem c hx)
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hih x List.mem_cons_self (hls x List.mem_cons_self) (by omega)
          · exact ihc (fun y hy => hls y (List.mem_cons_of_mem c hy))
              (fun y hy => hih y (List.mem_cons_of_mem c hy)) (by omega) x hx'
      exact hall cs ht.2 ih htail_eq

private theorem count_heights_succ_le (t : RootedTree) (i : ℕ) :
    t.heights.count (i + 1) ≤ t.heights.count i := by
  induction t using RootedTree.ind with
  | h cs ih =>
    have hflat : ∀ (ls : List RootedTree) (v : ℕ),
        (ls.flatMap RootedTree.heights).count v = (ls.map fun c => c.heights.count v).sum :=
      fun ls v => count_flatMap_eq_sum ls RootedTree.heights v
    simp only [RootedTree.heights_node, List.count_cons, hflat]
    by_cases hroot : (RootedTree.node cs).height = i + 1
    · have hne : (i + 1 == i) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [hroot, beq_self_eq_true, hne, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have hne_nil : cs ≠ [] := by
        intro h; subst h; simp at hroot
      rw [RootedTree.height_node_of_ne_nil hne_nil] at hroot
      have hmem_max : listMax (cs.map RootedTree.height) ∈ cs.map RootedTree.height :=
        listMax_mem_of_ne_nil (by simpa using hne_nil)
      obtain ⟨c₀, hc₀, hc₀_h⟩ := List.mem_map.mp hmem_max
      have hc₀_eq : c₀.height = i := by omega
      have hstrict : c₀.heights.count (i + 1) + 1 ≤ c₀.heights.count i := by
        have h0 : c₀.heights.count (i + 1) = 0 := by
          rw [List.count_eq_zero]
          intro hm; have := RootedTree.mem_heights_le hm; omega
        have h1 : c₀.heights.count i = 1 := by
          rw [← hc₀_eq]; exact RootedTree.count_height_heights c₀
        omega
      have hsum_step : ∀ ls : List RootedTree,
          (∀ c ∈ ls, c.heights.count (i + 1) ≤ c.heights.count i) →
          c₀ ∈ ls →
          (ls.map fun c => c.heights.count (i + 1)).sum + 1 ≤
            (ls.map fun c => c.heights.count i).sum := by
        intro ls hls hmem
        induction ls with
        | nil => simp at hmem
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hrest : ∀ ls' : List RootedTree,
                (∀ x ∈ ls', x.heights.count (i + 1) ≤ x.heights.count i) →
                (ls'.map fun x => x.heights.count (i + 1)).sum ≤
                  (ls'.map fun x => x.heights.count i).sum := by
              intro ls' hls'
              induction ls' with
              | nil => simp
              | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hls' y List.mem_cons_self)
                  (ihy fun z hz => hls' z (List.mem_cons_of_mem y hz))
            have hr := hrest cs' fun x hx => hls x (List.mem_cons_of_mem c₀ hx)
            omega
          · have h1 := hls c List.mem_cons_self
            have h2 := ihc (fun x hx => hls x (List.mem_cons_of_mem c hx)) hmem'
            omega
      exact hsum_step cs ih hc₀
    · have hne : ((RootedTree.node cs).height == i + 1) = false :=
        beq_eq_false_iff_ne.mpr hroot
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsum : ∀ ls : List RootedTree,
          (∀ c ∈ ls, c.heights.count (i + 1) ≤ c.heights.count i) →
          (ls.map fun c => c.heights.count (i + 1)).sum ≤
            (ls.map fun c => c.heights.count i).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hls c List.mem_cons_self)
            (ihc fun x hx => hls x (List.mem_cons_of_mem c hx))
      have hle := hsum cs ih
      split_ifs <;> omega

private theorem nodesAbove_eq_countP (h : ℕ) (t : RootedTree) :
    nodesAbove h t = t.heights.countP fun x => decide (h < x) := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [nodesAbove, RootedTree.heights_node, List.countP_cons]
    have hflat : ∀ ls : List RootedTree,
        (ls.flatMap RootedTree.heights).countP (fun x => decide (h < x)) =
          (ls.map fun c => c.heights.countP fun x => decide (h < x)).sum := by
      intro ls; induction ls with | nil => simp | cons c cs' ihc =>
        simp [List.flatMap_cons, List.countP_append, ihc]
    rw [hflat]
    have hmap : cs.map (nodesAbove h) = cs.map fun c => c.heights.countP fun x => decide (h < x) :=
      List.map_congr_left ih
    rw [hmap]
    split_ifs <;> simp_all <;> omega

private theorem countP_ge_le_succ_edgesFromAbove (h : ℕ) (t : RootedTree) :
    (t.heights.countP fun x => decide (h ≤ x)) - 1 ≤ edgesFromAbove h t := by
  induction t using RootedTree.ind with
  | h cs ih =>
    have hflat : ∀ ls : List RootedTree,
        (ls.flatMap RootedTree.heights).countP (fun x => decide (h ≤ x)) =
          (ls.map fun c => c.heights.countP fun x => decide (h ≤ x)).sum := by
      intro ls; induction ls with | nil => simp | cons c cs' ihc =>
        simp [List.flatMap_cons, List.countP_append, ihc]
    simp only [edgesFromAbove, RootedTree.heights_node, List.countP_cons, hflat]
    by_cases hgt : h < (RootedTree.node cs).height
    · simp only [hgt, ↓reduceIte, decide_eq_true (by omega : h ≤ (RootedTree.node cs).height),
        Nat.add_sub_cancel]
      have hsum : ∀ ls : List RootedTree,
          (∀ c ∈ ls, (c.heights.countP fun x => decide (h ≤ x)) - 1 ≤ edgesFromAbove h c) →
          (ls.map fun c => c.heights.countP fun x => decide (h ≤ x)).sum ≤
            ls.length + (ls.map (edgesFromAbove h)).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hls c List.mem_cons_self
          have h2 := ihc fun x hx => hls x (List.mem_cons_of_mem c hx)
          omega
      exact hsum cs ih
    · have hzero : ∀ c ∈ cs, (c.heights.countP fun x => decide (h ≤ x)) = 0 := by
        intro c hc
        rw [List.countP_eq_zero]
        intro x hx
        have h1 := RootedTree.mem_heights_le hx
        have h2 := RootedTree.height_lt_of_mem hc
        simp; omega
      have hsum0 : (cs.map fun c => c.heights.countP fun x => decide (h ≤ x)).sum = 0 := by
        have hmap : (cs.map fun c => c.heights.countP fun x => decide (h ≤ x)) =
            List.replicate cs.length 0 := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hik : i < cs.length := by simpa using hi
            simp only [List.getElem_map, List.getElem_replicate]
            exact hzero cs[i] (List.getElem_mem hik)
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
      rw [hsum0]
      split_ifs <;> simp

private theorem edgesFromAbove_zero_eq_numNodes_sub_one (t : RootedTree) :
    edgesFromAbove 0 t = t.numNodes - 1 := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [edgesFromAbove, RootedTree.numNodes_node, Nat.add_sub_cancel_left]
    cases cs with
    | nil => simp
    | cons c cs' =>
      have hpos : 0 < (RootedTree.node (c :: cs')).height := by
        rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil c cs')]; omega
      simp only [hpos, ↓reduceIte]
      have haux : ∀ ls : List RootedTree,
          (∀ x ∈ ls, edgesFromAbove 0 x = x.numNodes - 1) →
          ls.length + (ls.map (edgesFromAbove 0)).sum = (ls.map RootedTree.numNodes).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hls x List.mem_cons_self
          have hpos' := RootedTree.numNodes_pos x
          have h2 := ihx fun y hy => hls y (List.mem_cons_of_mem x hy)
          omega
      exact haux (c :: cs') ih

/-- Attach a subtree `u` to the first node of `t` with height strictly above `u.height` and
fewer than `k` children. -/
private def attachAtHeight (k : ℕ) (u : RootedTree) : RootedTree → Option RootedTree
  | .node cs =>
    if u.height < (RootedTree.node cs).height ∧ cs.length < k then
      some (.node (u :: cs))
    else
      match attachInChildren k u cs with
      | some cs' => some (.node cs')
      | none => none
where
  attachInChildren (k : ℕ) (u : RootedTree) : List RootedTree → Option (List RootedTree)
    | [] => none
    | c :: cs =>
      match attachAtHeight k u c with
      | some c' => some (c' :: cs)
      | none =>
        match attachInChildren k u cs with
        | some cs' => some (c :: cs')
        | none => none

/-- Unconditional soundness of `attachAtHeight`: whenever `attachAtHeight k u t = some t'`,
`t'` preserves height, adds `u`'s heights, remains `k`-ary, and increments `edgesFromAbove h`. -/
private theorem attachAtHeight_sound {k : ℕ} (u : RootedTree) (huK : u.IsKary k) :
    ∀ {t t' : RootedTree}, t.IsKary k → attachAtHeight k u t = some t' →
      t'.IsKary k ∧
      t'.height = t.height ∧
      t'.heights.Perm (u.heights ++ t.heights) ∧
      ∀ h ≤ u.height, edgesFromAbove h t' = edgesFromAbove h t + edgesFromAbove h u + 1 := by
  intro t
  induction t using RootedTree.ind with
  | h cs ih =>
    intro t' htK hsome
    rw [RootedTree.isKary_node] at htK
    rw [attachAtHeight] at hsome
    split_ifs at hsome with hroot
    · injection hsome with ht'
      subst ht'
      have hne : cs ≠ [] := by intro h; subst h; simp at hroot
      have hht : (RootedTree.node (u :: cs)).height = (RootedTree.node cs).height := by
        rw [RootedTree.height_node_of_ne_nil (List.cons_ne_nil u cs)]
        rw [RootedTree.height_node_of_ne_nil hne] at hroot ⊢
        simp only [List.map_cons, listMax_cons]
        rw [max_eq_right (by omega)]
      refine ⟨by rw [RootedTree.isKary_node]; exact ⟨by simp; omega, fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact huK
          · exact htK.2 c hc'⟩,
        hht,
        by simp only [RootedTree.heights_node, hht, List.flatMap_cons]; exact List.perm_middle.symm,
        fun h hhu => by
          have hgt : h < (RootedTree.node cs).height := by omega
          simp only [edgesFromAbove, hht, hgt, ↓reduceIte, List.length_cons, List.map_cons,
            List.sum_cons]
          omega⟩
    · cases hch : attachAtHeight.attachInChildren k u cs with
      | none => rw [hch] at hsome; cases hsome
      | some cs' =>
        rw [hch] at hsome
        injection hsome with ht'
        subst ht'
        have hlist : ∀ (ls ls' : List RootedTree), (∀ c ∈ ls, c.IsKary k) →
            (∀ c ∈ ls, ∀ c', attachAtHeight k u c = some c' →
              c'.IsKary k ∧ c'.height = c.height ∧
              c'.heights.Perm (u.heights ++ c.heights) ∧
              ∀ h ≤ u.height, edgesFromAbove h c' = edgesFromAbove h c + edgesFromAbove h u + 1) →
            attachAtHeight.attachInChildren k u ls = some ls' →
            ls'.length = ls.length ∧
            (∀ c ∈ ls', c.IsKary k) ∧
            ls'.map RootedTree.height = ls.map RootedTree.height ∧
            (ls'.flatMap RootedTree.heights).Perm (u.heights ++ ls.flatMap RootedTree.heights) ∧
            ∀ h ≤ u.height,
              (ls'.map (edgesFromAbove h)).sum =
                (ls.map (edgesFromAbove h)).sum + edgesFromAbove h u + 1 := by
          intro ls
          induction ls with
          | nil => intro _ _ _ h; cases h
          | cons c cs'' ihc =>
            intro ls' hls hih hsome'
            rw [attachAtHeight.attachInChildren] at hsome'
            cases hca : attachAtHeight k u c with
            | some c' =>
              rw [hca] at hsome'
              injection hsome' with hls'
              subst hls'
              obtain ⟨hK', hht', hpm', hed'⟩ := hih c List.mem_cons_self c' hca
              refine ⟨rfl, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hK'
                  · exact hls x (List.mem_cons_of_mem c hx'),
                by simp [hht'],
                by simp only [List.flatMap_cons]
                   exact (hpm'.append_right _).trans (by simp [List.append_assoc]),
                fun h hhu => by simp [hed' h hhu]; omega⟩
            | none =>
              rw [hca] at hsome'
              cases hrest : attachAtHeight.attachInChildren k u cs'' with
              | none => rw [hrest] at hsome'; cases hsome'
              | some rest' =>
                rw [hrest] at hsome'
                injection hsome' with hls'
                subst hls'
                obtain ⟨hlen'', hK'', hht'', hpm'', hed''⟩ := ihc rest'
                  (fun x hx => hls x (List.mem_cons_of_mem c hx))
                  (fun x hx => hih x (List.mem_cons_of_mem c hx)) hrest
                refine ⟨by simp [hlen''], fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hls x List.mem_cons_self
                    · exact hK'' x hx',
                  by simp [hht''], ?_, fun h hhu => by simp [hed'' h hhu]; omega⟩
                simp only [List.flatMap_cons]
                exact (List.Perm.append_left _ hpm'').trans
                  (by rw [← List.append_assoc, ← List.append_assoc]
                      exact List.Perm.append_right _ List.perm_append_comm)
        obtain ⟨hlen', hK', hht', hpm', hed'⟩ := hlist cs cs' htK.2
          (fun c hc c' => ih c hc (htK.2 c hc)) hch
        have hht_eq : (RootedTree.node cs').height = (RootedTree.node cs).height := by
          cases cs with
          | nil => simp [List.length_eq_zero_iff.mp hlen']
          | cons a as =>
            have hne' : cs' ≠ [] := by intro h; subst h; simp at hlen'
            rw [RootedTree.height_node_of_ne_nil hne',
              RootedTree.height_node_of_ne_nil (List.cons_ne_nil a as), hht']
        refine ⟨by rw [RootedTree.isKary_node]; exact ⟨by omega, hK'⟩, hht_eq,
          by
            simp only [RootedTree.heights_node, hht_eq]
            exact (List.Perm.cons _ hpm').trans List.perm_middle.symm,
          fun h hhu => by simp only [edgesFromAbove, hht_eq, hlen', hed' h hhu]; omega⟩

private theorem attachAtHeight_isSome {k : ℕ} (u : RootedTree) :
    ∀ {t : RootedTree}, t.IsKary k →
      edgesFromAbove u.height t < k * nodesAbove u.height t →
      ∃ t', attachAtHeight k u t = some t' := by
  intro t
  induction t using RootedTree.ind with
  | h cs ih =>
    intro htK hlt
    rw [RootedTree.isKary_node] at htK
    by_cases hroot : u.height < (RootedTree.node cs).height ∧ cs.length < k
    · exact ⟨.node (u :: cs), by rw [attachAtHeight]; simp [hroot]⟩
    · have htail_lt : (cs.map (edgesFromAbove u.height)).sum <
          k * (cs.map (nodesAbove u.height)).sum := by
        simp only [edgesFromAbove, nodesAbove, Nat.mul_add] at hlt
        by_cases hh : u.height < (RootedTree.node cs).height
        · have hcl : cs.length = k := by have := htK.1; omega
          simp only [hh, ↓reduceIte, hcl, Nat.mul_one] at hlt; omega
        · simp only [hh, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hlt; exact hlt
      have hex : ∀ ls : List RootedTree, (∀ c ∈ ls, c.IsKary k) →
          (∀ c ∈ ls, edgesFromAbove u.height c < k * nodesAbove u.height c →
            ∃ c', attachAtHeight k u c = some c') →
          (ls.map (edgesFromAbove u.height)).sum < k * (ls.map (nodesAbove u.height)).sum →
          ∃ ls', attachAtHeight.attachInChildren k u ls = some ls' := by
        intro ls
        induction ls with
        | nil => intro _ _ h; simp at h
        | cons c cs' ihc =>
          intro hls hih hsum
          simp only [List.map_cons, List.sum_cons, Nat.mul_add] at hsum
          cases hca : attachAtHeight k u c with
          | some c' => exact ⟨c' :: cs', by simp [attachAtHeight.attachInChildren, hca]⟩
          | none =>
            have hge_c : ¬ (edgesFromAbove u.height c < k * nodesAbove u.height c) := fun h => by
              obtain ⟨c', hc'⟩ := hih c List.mem_cons_self h
              rw [hca] at hc'; cases hc'
            have hc_le := edgesFromAbove_le_mul_nodesAbove u.height (hls c List.mem_cons_self)
            obtain ⟨cs'', hcs''⟩ := ihc (fun x hx => hls x (List.mem_cons_of_mem c hx))
              (fun x hx => hih x (List.mem_cons_of_mem c hx)) (by omega)
            exact ⟨c :: cs'', by simp [attachAtHeight.attachInChildren, hca, hcs'']⟩
      obtain ⟨cs', hcs'⟩ := hex cs htK.2 (fun c hc => ih c hc (htK.2 c hc)) htail_lt
      exact ⟨.node cs', by rw [attachAtHeight]; simp [hroot, hcs']⟩

private theorem edgesFromAbove_pathTree (h m : ℕ) :
    edgesFromAbove h (pathTree m) = m - h := by
  induction m with
  | zero => simp [pathTree_zero, edgesFromAbove]
  | succ m ih =>
    simp only [pathTree_succ, edgesFromAbove, List.length_singleton,
      List.map_singleton, List.sum_singleton, ih]
    have hgt : (RootedTree.node [pathTree m]).height = m + 1 := by
      simpa [pathTree_succ] using height_pathTree (m + 1)
    rw [hgt]
    split_ifs <;> omega

/-- Counting elements `≥ i` in a list bounded by `M` equals summing `L.count (i + t)` over
`t < M + 1 - i`. -/
private theorem countP_ge_eq_sum_range (L : List ℕ) (M i : ℕ) (hM : ∀ x ∈ L, x ≤ M) (hiM : i ≤ M) :
    (L.countP fun x => decide (i ≤ x)) =
      ((List.range (M + 1 - i)).map fun t => L.count (i + t)).sum := by
  have h1 : L.countP (fun x => decide (i ≤ x)) =
      ((List.range (M + 1)).map fun x => if i ≤ x then L.count x else 0).sum := by
    induction L with
    | nil => simp
    | cons a t iht =>
      have ha : a ≤ M := hM a List.mem_cons_self
      rw [List.countP_cons, iht fun y hy => hM y (List.mem_cons_of_mem a hy)]
      have hstep : ∀ rs : List ℕ, rs.Nodup → a ∈ rs →
          (rs.map fun x => if i ≤ x then (a :: t).count x else 0).sum =
            (rs.map fun x => if i ≤ x then t.count x else 0).sum +
              (if decide (i ≤ a) = true then 1 else 0) := by
        intro rs hnd hmem
        induction rs with
        | nil => simp at hmem
        | cons r rs ihr =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [List.count_cons_self]
            have hrest : (rs.map fun x => if i ≤ x then (a :: t).count x else 0) =
                rs.map fun x => if i ≤ x then t.count x else 0 := by
              apply List.map_congr_left
              intro x hx
              have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
              simp [List.count_cons_of_ne hne]
            rw [hrest]
            by_cases hia : i ≤ a <;> simp [hia]
            omega
          · have hne : a ≠ r := fun h => hnd.1 (h ▸ hmem')
            rw [List.count_cons_of_ne hne, ihr hnd.2 hmem']; omega
      exact (hstep (List.range (M + 1)) List.nodup_range (List.mem_range.mpr (by omega))).symm
  rw [h1]
  have hsplit : M + 1 = i + (M + 1 - i) := by omega
  conv_lhs => rw [hsplit, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hleft0 : ((List.range i).map fun x => if i ≤ x then L.count x else 0).sum = 0 := by
    have : ((List.range i).map fun x => if i ≤ x then L.count x else 0) =
        List.replicate i 0 := by
      apply List.ext_getElem
      · simp
      · intro x hx _
        have hxi : x < i := by simpa using hx
        simp [show ¬ (i ≤ x) by omega]
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
  rw [hleft0, Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, show i ≤ i + t by omega, ↓reduceIte]

/-- Exact strand-decomposition characterization of `HeightRealizable k` (Section 4.2):
`H` is nonempty, has unique maximum height `h_max`, satisfies strand monotonicity
`C_{i+1} ≤ C_i` for all `i < h_max`, and has non-negative `places` at every internal level
`1 ≤ i ≤ h_max` (`∑_{j=i}^{h_max - 1} C_j ≤ k * ∑_{j=i+1}^{h_max} C_j`). -/
theorem mem_heightRealizable_iff {k : ℕ} (hk : 1 ≤ k) (H : List ℕ) :
    H ∈ HeightRealizable k ↔
      H ≠ [] ∧
      H.count (listMax H) = 1 ∧
      (∀ i < listMax H, H.count (i + 1) ≤ H.count i) ∧
      (∀ i < listMax H,
        ((List.range (listMax H - i)).map fun t => H.count (i + t)).sum ≤
          k * ((List.range (listMax H - i)).map fun t => H.count (i + t + 1)).sum) := by
  constructor
  · rintro ⟨t, htK, hperm⟩
    have hne : H ≠ [] := by
      intro h; subst h; have := hperm.length_eq
      rw [RootedTree.length_heights, List.length_nil] at this
      have := RootedTree.numNodes_pos t; omega
    have hmax_eq : listMax H = t.height := by
      rw [← RootedTree.listMax_heights]
      apply le_antisymm
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mpr hx)
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mp hx)
    refine ⟨hne, ?_, ?_, ?_⟩
    · rw [← hperm.count_eq, hmax_eq]; exact RootedTree.count_height_heights t
    · intro i _
      rw [← hperm.count_eq, ← hperm.count_eq]
      exact count_heights_succ_le t i
    · intro i hi
      have h1 := countP_ge_le_succ_edgesFromAbove i t
      have h2 := edgesFromAbove_le_mul_nodesAbove i htK
      rw [nodesAbove_eq_countP] at h2
      have h3 : (t.heights.countP fun x => decide (i ≤ x)) - 1 ≤
          k * (t.heights.countP fun x => decide (i < x)) := h1.trans h2
      have hgt_eq : (t.heights.countP fun x => decide (i < x)) =
          t.heights.countP fun x => decide (i + 1 ≤ x) := rfl
      rw [hgt_eq] at h3
      have hle_t : ∀ x ∈ t.heights, x ≤ t.height := fun _ hx => RootedTree.mem_heights_le hx
      rw [countP_ge_eq_sum_range t.heights t.height i hle_t (by omega),
        countP_ge_eq_sum_range t.heights t.height (i + 1) hle_t (by omega)] at h3
      have htop : t.height + 1 - i = (t.height - i) + 1 := by omega
      rw [htop, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, show i + (t.height - i) = t.height by omega,
        RootedTree.count_height_heights t, Nat.add_sub_cancel] at h3
      have hr : t.height + 1 - (i + 1) = t.height - i := by omega
      rw [hr] at h3
      rw [hmax_eq]
      have hlhs : ((List.range (t.height - i)).map fun t' => H.count (i + t')) =
          (List.range (t.height - i)).map fun t' => t.heights.count (i + t') :=
        List.map_congr_left fun t' _ => (hperm.count_eq _).symm
      have hrhs : ((List.range (t.height - i)).map fun t' => H.count (i + t' + 1)) =
          (List.range (t.height - i)).map fun t' => t.heights.count (i + 1 + t') := by
        apply List.map_congr_left
        intro t' _
        rw [show i + t' + 1 = i + 1 + t' by omega, hperm.count_eq]
      rw [hlhs, hrhs]
      exact h3
  · rintro ⟨hne, htop1, hmono, hplaces⟩
    set hM := listMax H
    have hle_H : ∀ x ∈ H, x ≤ hM := fun _ hx => le_listMax_of_mem hx
    -- Build tree by attaching `s j = H.count j - H.count (j + 1)` copies of `pathTree j`
    -- in descending order `j = hM - 1, ..., 0` onto `pathTree hM`.
    have hstage : ∀ m ≤ hM, ∃ t : RootedTree,
        t.IsKary k ∧
        t.height = hM ∧
        (∀ x, hM - m ≤ x → t.heights.count x = H.count x) ∧
        (∀ x, x < hM - m → t.heights.count x = H.count (hM - m)) ∧
        (∀ h ≤ hM - m, edgesFromAbove h t =
          ((List.range (hM - h)).map fun r => t.heights.count (h + r)).sum) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨pathTree hM, pathTree_isKary hk hM, height_pathTree hM, ?_, ?_, ?_⟩
        · intro x hx
          rw [(heights_pathTree_perm hM).count_eq, List.count_range]
          by_cases hxM : x = hM
          · subst hxM; simp [htop1]
          · have hgt : hM < x := by omega
            have hnot : x ∉ H := fun hm => by have := hle_H x hm; omega
            simp [show ¬ (x < hM + 1) by omega, List.count_eq_zero.mpr hnot]
        · intro x hx
          rw [(heights_pathTree_perm hM).count_eq, List.count_range, Nat.sub_zero, htop1]
          simp [show x < hM + 1 by omega]
        · intro h hh
          rw [edgesFromAbove_pathTree]
          have hones : ((List.range (hM - h)).map fun r => (pathTree hM).heights.count (h + r)) =
              List.replicate (hM - h) 1 := by
            apply List.ext_getElem
            · simp
            · intro r hr _
              have hr' : r < hM - h := by simpa using hr
              simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
              rw [(heights_pathTree_perm hM).count_eq, List.count_range]
              simp [show h + r < hM + 1 by omega]
          rw [hones, List.sum_replicate, smul_eq_mul, Nat.mul_one]
      | succ m ihm =>
        intro hm
        obtain ⟨t₀, ht₀K, ht₀h, hcnt_hi, hcnt_lo, hed₀⟩ := ihm (by omega)
        set lvl := hM - (m + 1)
        have hlvl_succ : lvl + 1 = hM - m := by omega
        have hstep_cnt : H.count (lvl + 1) ≤ H.count lvl := hmono lvl (by omega)
        set need := H.count lvl - H.count (lvl + 1)
        have hattach_many : ∀ r ≤ need, ∃ t : RootedTree,
            t.IsKary k ∧
            t.height = hM ∧
            (∀ x, lvl < x → t.heights.count x = H.count x) ∧
            (∀ x, x ≤ lvl → t.heights.count x = H.count (lvl + 1) + r) ∧
            (∀ h ≤ lvl, edgesFromAbove h t =
              ((List.range (hM - h)).map fun j => t.heights.count (h + j)).sum) := by
          intro r
          induction r with
          | zero =>
            intro _
            refine ⟨t₀, ht₀K, ht₀h, fun x hx => hcnt_hi x (by omega),
              fun x hx => by simpa [hlvl_succ] using hcnt_lo x (by omega),
              fun h hh => hed₀ h (by omega)⟩
          | succ r ihr =>
            intro hr
            obtain ⟨t, htK, hth, hhi, hlo, hed⟩ := ihr (by omega)
            have hnodes : nodesAbove lvl t =
                ((List.range (hM - lvl)).map fun j => H.count (lvl + j + 1)).sum := by
              rw [nodesAbove_eq_countP]
              have hgt_eq : (t.heights.countP fun x => decide (lvl < x)) =
                  t.heights.countP fun x => decide (lvl + 1 ≤ x) := rfl
              rw [hgt_eq, countP_ge_eq_sum_range t.heights hM (lvl + 1)
                (fun x hx => by rw [← hth]; exact RootedTree.mem_heights_le hx) (by omega),
                show hM + 1 - (lvl + 1) = hM - lvl by omega]
              congr 1
              apply List.map_congr_left
              intro j _
              rw [show lvl + 1 + j = lvl + j + 1 by omega]
              exact hhi _ (by omega)
            have hedges_lt : edgesFromAbove lvl t < k * nodesAbove lvl t := by
              rw [hed lvl le_rfl, hnodes]
              have hlvl_lt : lvl < hM := by clear hhi hlo hed hnodes; omega
              have hp := hplaces lvl hlvl_lt
              have hsplit_range : hM - lvl = 1 + (hM - lvl - 1) := by
                clear hhi hlo hed hnodes hp; omega
              have hlt_sum : ((List.range (hM - lvl)).map fun j => t.heights.count (lvl + j)).sum <
                  ((List.range (hM - lvl)).map fun j => H.count (lvl + j)).sum := by
                rw [hsplit_range, List.range_add, List.map_append, List.map_append,
                  List.sum_append, List.sum_append, List.range_one, List.map_singleton,
                  List.map_singleton, List.sum_singleton, List.sum_singleton, Nat.add_zero]
                have hrest_eq : ((List.range (hM - lvl - 1)).map fun j =>
                    t.heights.count (lvl + (1 + j))) =
                    (List.range (hM - lvl - 1)).map fun j => H.count (lvl + (1 + j)) := by
                  apply List.map_congr_left
                  intro j _
                  exact hhi _ (by omega)
                rw [List.map_map, List.map_map]
                change t.heights.count lvl + ((List.range (hM - lvl - 1)).map fun j =>
                    t.heights.count (lvl + (1 + j))).sum <
                  H.count lvl + ((List.range (hM - lvl - 1)).map fun j =>
                    H.count (lvl + (1 + j))).sum
                rw [hrest_eq, hlo lvl le_rfl]
                omega
              omega
            have huK := pathTree_isKary hk lvl
            have huh := height_pathTree lvl
            obtain ⟨t', ht'eq⟩ := attachAtHeight_isSome (pathTree lvl) htK (by rwa [huh])
            obtain ⟨ht'K, ht'h, ht'pm, ht'ed⟩ := attachAtHeight_sound (pathTree lvl) huK htK ht'eq
            refine ⟨t', ht'K, ht'h.trans hth, ?_, ?_, ?_⟩
            · intro x hx
              rw [ht'pm.count_eq, List.count_append, (heights_pathTree_perm lvl).count_eq,
                List.count_range]
              simp only [show ¬ (x < lvl + 1) by omega, ↓reduceIte, Nat.zero_add]
              exact hhi x hx
            · intro x hx
              rw [ht'pm.count_eq, List.count_append, (heights_pathTree_perm lvl).count_eq,
                List.count_range]
              simp only [show x < lvl + 1 by omega, ↓reduceIte, hlo x hx]
              omega
            · intro h hh
              rw [ht'ed h (by rw [huh]; exact hh), hed h hh, edgesFromAbove_pathTree]
              have hdiff : ((List.range (hM - h)).map fun j => t'.heights.count (h + j)).sum =
                  ((List.range (hM - h)).map fun j => t.heights.count (h + j)).sum +
                    (lvl - h + 1) := by
                have hsp : hM - h = (lvl - h + 1) + (hM - (lvl + 1)) :=
                  (fun A B C (h1 : C ≤ B) (h2 : B < A) => by omega :
                    ∀ A B C, C ≤ B → B < A → A - C = (B - C + 1) + (A - (B + 1)))
                    hM lvl h hh (by have : lvl = hM - (m + 1) := rfl; omega)
                conv_lhs => rw [hsp, List.range_add, List.map_append, List.sum_append, List.map_map]
                conv_rhs => rw [hsp, List.range_add, List.map_append, List.sum_append, List.map_map]
                have hlow : ((List.range (lvl - h + 1)).map fun j =>
                    t'.heights.count (h + j)).sum =
                    ((List.range (lvl - h + 1)).map fun j => t.heights.count (h + j)).sum +
                      (lvl - h + 1) := by
                  have haux : ∀ n ≤ lvl - h + 1,
                      ((List.range n).map fun j => t'.heights.count (h + j)).sum =
                      ((List.range n).map fun j => t.heights.count (h + j)).sum + n := by
                    intro n
                    induction n with
                    | zero => intro _; simp
                    | succ n ihn =>
                      intro hn
                      rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
                        List.sum_append, List.map_singleton, List.map_singleton,
                        List.sum_singleton, List.sum_singleton, ihn (by omega)]
                      have h1 : t'.heights.count (h + n) = t.heights.count (h + n) + 1 := by
                        rw [ht'pm.count_eq, List.count_append, (heights_pathTree_perm lvl).count_eq,
                          List.count_range]
                        simp only [show h + n < lvl + 1 by omega, ↓reduceIte]; omega
                      omega
                  exact haux _ le_rfl
                have hhigh : ((List.range (hM - (lvl + 1))).map
                    ((fun j => t'.heights.count (h + j)) ∘ (lvl - h + 1 + ·))) =
                    (List.range (hM - (lvl + 1))).map
                      ((fun j => t.heights.count (h + j)) ∘ (lvl - h + 1 + ·)) := by
                  apply List.map_congr_left
                  intro j _
                  simp only [Function.comp_apply]
                  rw [ht'pm.count_eq, List.count_append, (heights_pathTree_perm lvl).count_eq,
                    List.count_range]
                  simp only [show ¬ (h + (lvl - h + 1 + j) < lvl + 1) by omega, ↓reduceIte,
                    Nat.zero_add]
                rw [hlow, hhigh]; omega
              omega
        obtain ⟨t, htK, hth, hhi, hlo, hed⟩ := hattach_many need le_rfl
        refine ⟨t, htK, hth, ?_, ?_, hed⟩
        · intro x hx
          by_cases hxl : lvl < x
          · exact hhi x hxl
          · have hxe : x = lvl := by omega
            subst hxe
            rw [hlo lvl le_rfl]; omega
        · intro x hx
          rw [hlo x (by omega)]; omega
    obtain ⟨t, htK, _, hhi, _, _⟩ := hstage hM le_rfl
    refine ⟨t, htK, ?_⟩
    rw [List.perm_iff_count]
    intro x
    exact hhi x (by omega)

/-- Exact characterization of `FullHeightRealizable k` (Section 4.2):
the `HeightRealizable k` conditions plus `places = 0` at the end of the internal-level loop
(`∑_{j=0}^{h_max - 1} C_j = k * ∑_{j=1}^{h_max} C_j`). -/
theorem mem_fullHeightRealizable_iff {k : ℕ} (hk : 1 ≤ k) (H : List ℕ) :
    H ∈ FullHeightRealizable k ↔
      H ∈ HeightRealizable k ∧
      ((List.range (listMax H)).map fun t => H.count t).sum =
        k * ((List.range (listMax H)).map fun t => H.count (t + 1)).sum := by
  have htree_edges_eq : ∀ {t : RootedTree}, t.heights.Perm H →
      edgesFromAbove 0 t = ((List.range (listMax H)).map fun r => H.count r).sum ∧
      nodesAbove 0 t = ((List.range (listMax H)).map fun r => H.count (r + 1)).sum := by
    intro t hperm
    have hmax_eq : listMax H = t.height := by
      rw [← RootedTree.listMax_heights]
      apply le_antisymm
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mpr hx)
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mp hx)
    have hle_t : ∀ x ∈ t.heights, x ≤ t.height := fun _ hx => RootedTree.mem_heights_le hx
    constructor
    · rw [edgesFromAbove_zero_eq_numNodes_sub_one, ← RootedTree.length_heights,
        ← sum_count_range_eq_length (M := t.height + 1)
          (fun x hx => Nat.lt_succ_of_le (hle_t x hx)),
        List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        RootedTree.count_height_heights t, Nat.add_sub_cancel, hmax_eq]
      congr 1
      exact List.map_congr_left fun r _ => hperm.count_eq r
    · rw [nodesAbove_eq_countP]
      cases hh : t.height with
      | zero =>
        rw [hmax_eq, hh, List.range_zero, List.map_nil, List.sum_nil]
        rw [List.countP_eq_zero]
        intro x hx; have := hle_t x hx; simp; omega
      | succ m =>
        have hgt_eq : (t.heights.countP fun x => decide (0 < x)) =
            t.heights.countP fun x => decide (1 ≤ x) := rfl
        rw [hgt_eq, countP_ge_eq_sum_range t.heights t.height 1 hle_t (by omega),
          show t.height + 1 - 1 = t.height by omega, hmax_eq]
        congr 1
        apply List.map_congr_left
        intro r _
        rw [show 1 + r = r + 1 by omega, hperm.count_eq]
  constructor
  · rintro ⟨t, htF, hperm⟩
    refine ⟨⟨t, RootedTree.IsFullKary.isKary htF, hperm⟩, ?_⟩
    obtain ⟨he, hn⟩ := htree_edges_eq hperm
    rw [← he, ← hn]
    have hfull_eq : ∀ u : RootedTree, u.IsFullKary k → edgesFromAbove 0 u = k * nodesAbove 0 u := by
      intro u
      induction u using RootedTree.ind with
      | h cs ih =>
        intro huF
        rw [RootedTree.isFullKary_node] at huF
        simp only [edgesFromAbove, nodesAbove, Nat.mul_add]
        have hhead : (if 0 < (RootedTree.node cs).height then cs.length else 0) =
            k * (if 0 < (RootedTree.node cs).height then 1 else 0) := by
          rcases huF.1 with h0 | hk'
          · have hnil : cs = [] := List.eq_nil_of_length_eq_zero h0
            subst hnil; simp
          · have hne : cs ≠ [] := by intro h; subst h; simp at hk'; omega
            have hpos : 0 < (RootedTree.node cs).height := by
              rw [RootedTree.height_node_of_ne_nil hne]; omega
            simp [hpos, hk']
        have htail : ∀ ls : List RootedTree, (∀ c ∈ ls, edgesFromAbove 0 c = k * nodesAbove 0 c) →
            (ls.map (edgesFromAbove 0)).sum = k * (ls.map (nodesAbove 0)).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons c cs' ihc =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add]
            rw [hls c List.mem_cons_self, ihc fun x hx => hls x (List.mem_cons_of_mem c hx)]
        rw [hhead, htail cs fun c hc => ih c hc (huF.2 c hc)]
    exact hfull_eq t htF
  · rintro ⟨⟨t, htK, hperm⟩, heq⟩
    obtain ⟨he, hn⟩ := htree_edges_eq hperm
    exact ⟨t, isFullKary_of_edgesFromAbove_zero_eq htK (by rw [he, hn]; exact heq), hperm⟩

/-- **Case-1 Formalization Note (Section 4.2, L730–738)**:
Running the `places` loop alone (even with the corrected lower bound `i = 1`) without checking
strand monotonicity `C_{i+1} ≤ C_i` accepts `H = [2, 1, 1, 0]` for `k = 2`, even though no
`2`-ary tree realizes `[2, 1, 1, 0]` (two height-`1` nodes require at least two leaves). -/
theorem height_pseudocode_without_strands_counterexample :
    let H : List ℕ := [2, 1, 1, 0]
    (∀ i < listMax H,
      ((List.range (listMax H - i)).map fun t => H.count (i + t)).sum ≤
        2 * ((List.range (listMax H - i)).map fun t => H.count (i + t + 1)).sum) ∧
    H ∉ HeightRealizable 2 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hmax : listMax [2, 1, 1, 0] = 2 := rfl
    rw [hmax] at hi ⊢
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl <;> decide
  · intro hmem
    have hmono := ((mem_heightRealizable_iff (by omega : 1 ≤ 2) [2, 1, 1, 0]).mp hmem).2.2.1 0
      (by decide)
    exact absurd hmono (by decide)

/-- **Case-1 Formalization Note (Section 4.2, L733–737 & L751–752)**:
If the pseudocode loop runs down to `i = 0` (treating out-of-bounds `count[-1] = 0`), then for
any full `k`-ary tree (`k ≥ 1`) with height sequence `H`, the extra step adds `k * count[0] > 0`,
so `places` is strictly positive at termination rather than `0` (witnessed by the full binary
tree on 3 nodes with `H = [1, 0, 0]`). -/
theorem height_pseudocode_zero_step_counterexample :
    let H : List ℕ := [1, 0, 0]
    H ∈ FullHeightRealizable 2 ∧
    ((2 * H.count 1 - H.count 0) + 2 * H.count 0) ≠ 0 := by
  refine ⟨⟨.node [.node [], .node []], ?_, ?_⟩, by decide⟩
  · simp [RootedTree.isFullKary_node]
  · rw [RootedTree.heights_node, RootedTree.height_node_of_ne_nil (by simp)]
    simp [listMax_cons]

/-- **Section 4.2**: Realizing a `k`-ary tree from a height sequence is in `P`. -/
theorem HeightRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) : HeightRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun H =>
    decide (0 < H.length) &&
    (H.all fun x => decide (x < H.length)) &&
    (H.count (listMax H) == 1) &&
    ((List.range (listMax H)).all fun i => decide (H.count (i + 1) ≤ H.count i)) &&
    ((List.range (listMax H)).all fun i =>
      decide (((List.range (listMax H - i)).map fun t => H.count (i + t)).sum ≤
        k * ((List.range (listMax H - i)).map fun t => H.count (i + t + 1)).sum))
  have hmaxU : ComputableInPolyTime (fun H : List ℕ => min H.length (listMax H))
      encNatList encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) computableInPolyTime_listMax
  let decideFast : List ℕ → Bool := fun H =>
    let hm := min H.length (listMax H)
    decide (0 < H.length) &&
    (H.all fun x => decide (x < H.length)) &&
    (H.count hm == 1) &&
    ((List.range hm).all fun i => decide (H.count (i + 1) ≤ H.count i)) &&
    ((List.range hm).all fun i =>
      decide (((List.range (hm - i)).map fun t => H.count (i + t)).sum ≤
        k * ((List.range (hm - i)).map fun t => H.count (i + t + 1)).sum))
  have hsame : ∀ H, decideFast H = decideFn H := by
    intro H
    by_cases hlt : H.all (fun x => decide (x < H.length)) = true
    · have hle : listMax H ≤ H.length := by
        rw [listMax_le_iff]
        intro x hx
        exact le_of_lt (decide_eq_true_eq.mp (List.all_eq_true.mp hlt x hx))
      simp only [decideFast, decideFn, Nat.min_eq_right hle]
    · have hf : H.all (fun x => decide (x < H.length)) = false := Bool.eq_false_iff.mpr hlt
      simp only [decideFast, decideFn, hf, Bool.and_false, Bool.false_and]
  rw [mem_P]
  refine ⟨decideFast, ?_, fun H => ?_⟩
  · unfold decideFast
    have h1 : ComputableInPolyTime (fun H : List ℕ => decide (0 < H.length))
        encNatList encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun H : List ℕ => H.all fun x => decide (x < H.length))
        encNatList encBool :=
      ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNatList encNat)
          (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
    have h3 : ComputableInPolyTime (fun H : List ℕ => H.count (min H.length (listMax H)) == 1)
        encNatList encBool :=
      ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.countWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.unary_to_binary.comp hmaxU))
        (ComputableInPolyTime.const 1)
    have hrng : ComputableInPolyTime (fun H : List ℕ => List.range (min H.length (listMax H)))
        encNatList (encList encUnary) :=
      ComputableInPolyTime.unary_range' hmaxU
    have h4 : ComputableInPolyTime
        (fun H : List ℕ =>
          (List.range (min H.length (listMax H))).all fun i => decide (H.count (i + 1) ≤ H.count i))
        encNatList encBool := by
      refine ComputableInPolyTime.allWithInput hrng ?_
      have hc1 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count (q.2 + 1))
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encNatList encUnary)
              (ComputableInPolyTime.const 1)))
      have hc0 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count q.2)
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNatList encUnary))
      exact ComputableInPolyTime.unary_le' hc1 hc0
    have h5 : ComputableInPolyTime
        (fun H : List ℕ =>
          (List.range (min H.length (listMax H))).all fun i =>
            decide (((List.range (min H.length (listMax H) - i)).map fun t => H.count (i + t)).sum ≤
              k * ((List.range (min H.length (listMax H) - i)).map fun t =>
                H.count (i + t + 1)).sum))
        encNatList encBool := by
      refine ComputableInPolyTime.allWithInput hrng ?_
      have hsub : ComputableInPolyTime
          (fun q : List ℕ × ℕ => min q.1.length (listMax q.1) - q.2)
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.unary_sub' (hmaxU.comp (ComputableInPolyTime.fst encNatList encUnary))
          (ComputableInPolyTime.snd encNatList encUnary)
      have hrsub := ComputableInPolyTime.unary_range' hsub
      have hlist1 : ComputableInPolyTime
          (fun q : List ℕ × ℕ =>
            (List.range (min q.1.length (listMax q.1) - q.2)).map fun t => q.1.count (q.2 + t))
          (encPair encNatList encUnary) encNatList := by
        refine ComputableInPolyTime.mapWithInput hrsub ?_
        have hidx := ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.snd encNatList encUnary).comp
            (ComputableInPolyTime.fst (encPair encNatList encUnary) encUnary))
          (ComputableInPolyTime.snd (encPair encNatList encUnary) encUnary)
        exact ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.countWithInput
            ((ComputableInPolyTime.fst encNatList encUnary).comp
              (ComputableInPolyTime.fst (encPair encNatList encUnary) encUnary))
            (ComputableInPolyTime.unary_to_binary.comp hidx))
      have hlist2 : ComputableInPolyTime
          (fun q : List ℕ × ℕ =>
            (List.range (min q.1.length (listMax q.1) - q.2)).map fun t => q.1.count (q.2 + t + 1))
          (encPair encNatList encUnary) encNatList := by
        refine ComputableInPolyTime.mapWithInput hrsub ?_
        have hidx := ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.snd encNatList encUnary).comp
              (ComputableInPolyTime.fst (encPair encNatList encUnary) encUnary))
            (ComputableInPolyTime.snd (encPair encNatList encUnary) encUnary))
          (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.countWithInput
            ((ComputableInPolyTime.fst encNatList encUnary).comp
              (ComputableInPolyTime.fst (encPair encNatList encUnary) encUnary))
            (ComputableInPolyTime.unary_to_binary.comp hidx))
      have hs1 : ComputableInPolyTime
          (fun q : List ℕ × ℕ =>
            ((List.range (min q.1.length (listMax q.1) - q.2)).map fun t =>
              q.1.count (q.2 + t)).sum)
          (encPair encNatList encUnary) encNat :=
        ComputableInPolyTime.binary_sum.comp hlist1
      have hs2 : ComputableInPolyTime
          (fun q : List ℕ × ℕ =>
            ((List.range (min q.1.length (listMax q.1) - q.2)).map fun t =>
              q.1.count (q.2 + t + 1)).sum)
          (encPair encNatList encUnary) encNat :=
        ComputableInPolyTime.binary_sum.comp hlist2
      exact ComputableInPolyTime.binary_le' hs1
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k) hs2)
    have ha := ComputableInPolyTime.bool_and.comp (h1.prod h2)
    have hb := ComputableInPolyTime.bool_and.comp (ha.prod h3)
    have hc := ComputableInPolyTime.bool_and.comp (hb.prod h4)
    exact ComputableInPolyTime.bool_and.comp (hc.prod h5)
  · rw [hsame]
    simp only [decideFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range]
    rw [mem_heightRealizable_iff hk]
    constructor
    · rintro ⟨hne, htop, hmono, hpl⟩
      have hpos : 0 < H.length := List.length_pos_of_ne_nil hne
      have hlt : ∀ x ∈ H, x < H.length := by
        intro x hx
        have hpos_ge : ∀ i ≤ listMax H, 1 ≤ H.count i := by
          intro i hi
          have haux : ∀ d ≤ listMax H, 1 ≤ H.count (listMax H - d) := by
            intro d
            induction d with
            | zero => intro _; simp [htop]
            | succ d ihd =>
              intro hd
              have h1 := ihd (by omega)
              have h2 := hmono (listMax H - (d + 1)) (by omega)
              rw [show listMax H - (d + 1) + 1 = listMax H - d by omega] at h2
              omega
          have := haux (listMax H - i) (by omega)
          rwa [show listMax H - (listMax H - i) = i by omega] at this
        have hlen := sum_count_range_eq_length (D := H) (M := listMax H + 1)
          (fun y hy => Nat.lt_succ_of_le (le_listMax_of_mem hy))
        have hge : listMax H + 1 ≤ ((List.range (listMax H + 1)).map fun i => H.count i).sum := by
          have haux : ∀ m ≤ listMax H + 1, m ≤ ((List.range m).map fun i => H.count i).sum := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have := hpos_ge m (by omega)
              have := ihm (by omega)
              omega
          exact haux (listMax H + 1) le_rfl
        have := le_listMax_of_mem hx
        omega
      exact ⟨⟨⟨⟨hpos, hlt⟩, htop⟩, hmono⟩, hpl⟩
    · rintro ⟨⟨⟨⟨hpos, _⟩, htop⟩, hmono⟩, hpl⟩
      exact ⟨List.ne_nil_of_length_pos hpos, htop, hmono, hpl⟩

/-- **Section 4.2**: Realizing a full `k`-ary tree from a height sequence is in `P`. -/
theorem FullHeightRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    FullHeightRealizable k ∈ P encNatList := by
  obtain ⟨hDec, hDecP, hDecIff⟩ := mem_P.mp (HeightRealizable_mem_P hk)
  have hmaxU : ComputableInPolyTime (fun H : List ℕ => min H.length (listMax H))
      encNatList encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) computableInPolyTime_listMax
  let decideFull : List ℕ → Bool := fun H =>
    let hm := min H.length (listMax H)
    hDec H &&
      (((List.range hm).map fun t => H.count t).sum ==
        k * ((List.range hm).map fun t => H.count (t + 1)).sum)
  rw [mem_P]
  refine ⟨decideFull, ?_, fun H => ?_⟩
  · unfold decideFull
    have hrng := ComputableInPolyTime.unary_range' hmaxU
    have hl1 : ComputableInPolyTime
        (fun H : List ℕ => (List.range (min H.length (listMax H))).map fun t => H.count t)
        encNatList encNatList :=
      ComputableInPolyTime.mapWithInput hrng
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.snd encNatList encUnary))))
    have hl2 : ComputableInPolyTime
        (fun H : List ℕ => (List.range (min H.length (listMax H))).map fun t => H.count (t + 1))
        encNatList encNatList :=
      ComputableInPolyTime.mapWithInput hrng
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encNatList encUnary)
                (ComputableInPolyTime.const 1)))))
    have heq := ComputableInPolyTime.beq (ComputableInPolyTime.binary_sum.comp hl1)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k)
        (ComputableInPolyTime.binary_sum.comp hl2))
    exact ComputableInPolyTime.bool_and.comp (hDecP.prod heq)
  · simp only [decideFull, Bool.and_eq_true, beq_iff_eq, ← hDecIff]
    rw [mem_fullHeightRealizable_iff hk]
    constructor
    · rintro ⟨hmem, heq⟩
      have hmax_le : listMax H ≤ H.length := by
        obtain ⟨_, htop, hmono, _⟩ := (mem_heightRealizable_iff hk H).mp hmem
        have hlen := sum_count_range_eq_length (D := H) (M := listMax H + 1)
          (fun y hy => Nat.lt_succ_of_le (le_listMax_of_mem hy))
        have hpos_ge : ∀ i ≤ listMax H, 1 ≤ H.count i := by
          intro i hi
          have haux : ∀ d ≤ listMax H, 1 ≤ H.count (listMax H - d) := by
            intro d
            induction d with
            | zero => intro _; simp [htop]
            | succ d ihd =>
              intro hd
              have h1 := ihd (by omega)
              have h2 := hmono (listMax H - (d + 1)) (by omega)
              rw [show listMax H - (d + 1) + 1 = listMax H - d by omega] at h2; omega
          have := haux (listMax H - i) (by omega)
          rwa [show listMax H - (listMax H - i) = i by omega] at this
        have hge : listMax H + 1 ≤ ((List.range (listMax H + 1)).map fun i => H.count i).sum := by
          have haux : ∀ m ≤ listMax H + 1, m ≤ ((List.range m).map fun i => H.count i).sum := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have := hpos_ge m (by omega); have := ihm (by omega); omega
          exact haux (listMax H + 1) le_rfl
        omega
      rw [Nat.min_eq_right hmax_le]
      exact ⟨hmem, heq⟩
    · rintro ⟨hmem, heq⟩
      have hmax_le : listMax H ≤ H.length := by
        obtain ⟨_, htop, hmono, _⟩ := (mem_heightRealizable_iff hk H).mp hmem
        have hlen := sum_count_range_eq_length (D := H) (M := listMax H + 1)
          (fun y hy => Nat.lt_succ_of_le (le_listMax_of_mem hy))
        have hpos_ge : ∀ i ≤ listMax H, 1 ≤ H.count i := by
          intro i hi
          have haux : ∀ d ≤ listMax H, 1 ≤ H.count (listMax H - d) := by
            intro d
            induction d with
            | zero => intro _; simp [htop]
            | succ d ihd =>
              intro hd
              have h1 := ihd (by omega)
              have h2 := hmono (listMax H - (d + 1)) (by omega)
              rw [show listMax H - (d + 1) + 1 = listMax H - d by omega] at h2; omega
          have := haux (listMax H - i) (by omega)
          rwa [show listMax H - (listMax H - i) = i by omega] at this
        have hge : listMax H + 1 ≤ ((List.range (listMax H + 1)).map fun i => H.count i).sum := by
          have haux : ∀ m ≤ listMax H + 1, m ≤ ((List.range m).map fun i => H.count i).sum := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              have := hpos_ge m (by omega); have := ihm (by omega); omega
          exact haux (listMax H + 1) le_rfl
        omega
      rw [Nat.min_eq_right hmax_le] at heq
      exact ⟨hmem, heq⟩

/-- Exact characterization of `CompleteHeightRealizable k` (Section 4.2). -/
theorem mem_completeHeightRealizable_iff {k : ℕ} (hk : 1 ≤ k) (H : List ℕ) :
    H ∈ CompleteHeightRealizable k ↔
      H ≠ [] ∧ (completeKaryTree k H.length).heights.Perm H := by
  constructor
  · rintro ⟨t, ⟨_, ht⟩, hperm⟩
    have hlen : t.numNodes = H.length := by
      rw [← RootedTree.length_heights]; exact hperm.length_eq
    have hne : H ≠ [] := by
      intro h; subst h; simp only [List.length_nil] at hlen
      have := RootedTree.numNodes_pos t; omega
    exact ⟨hne, by rw [← hlen, ← ht]; exact hperm⟩
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ H.length := List.length_pos_of_ne_nil hne
    exact ⟨completeKaryTree k H.length, ⟨hk, by rw [numNodes_completeKaryTree hk hpos]⟩, hperm⟩

/-- **Section 4.2**: Complete `k`-ary tree realization from heights is in `P`. -/
theorem CompleteHeightRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    CompleteHeightRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun H =>
    decide (0 < H.length) && checkPerm (parentHeights (heapParents k H.length)) H
  rw [mem_P]
  refine ⟨decideFn, ?_, fun H => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun H : List ℕ => decide (0 < H.length))
        encNatList encBool := by fun_prop
    have hph : ComputableInPolyTime (fun H : List ℕ => parentHeights (heapParents k H.length))
        encNatList encNatList :=
      computableInPolyTime_parentHeights.comp
        ((computableInPolyTime_heapParents hk).comp (by fun_prop))
    have hchk : ComputableInPolyTime
        (fun H : List ℕ => checkPerm (parentHeights (heapParents k H.length)) H)
        encNatList encBool :=
      (computableInPolyTime_checkPerm encNat).comp (hph.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    rw [mem_completeHeightRealizable_iff hk]
    constructor
    · rintro ⟨hne, hperm⟩
      have hpos : 0 < H.length := List.length_pos_of_ne_nil hne
      exact ⟨hpos, (parentHeights_heapParents_perm hk hpos).trans hperm⟩
    · rintro ⟨hpos, hperm⟩
      exact ⟨List.ne_nil_of_length_pos hpos,
        (parentHeights_heapParents_perm hk hpos).symm.trans hperm⟩

/-- Exact characterization of `DegenerateHeightRealizable` (Section 4.2). -/
theorem mem_degenerateHeightRealizable_iff (H : List ℕ) :
    H ∈ DegenerateHeightRealizable ↔ H ≠ [] ∧ (List.range H.length).Perm H := by
  constructor
  · rintro ⟨t, hd, hperm⟩
    have hlen : t.numNodes = H.length := by
      rw [← RootedTree.length_heights]; exact hperm.length_eq
    have hpos := RootedTree.numNodes_pos t
    have hne : H ≠ [] := by intro h; subst h; simp only [List.length_nil] at hlen; omega
    refine ⟨hne, ?_⟩
    rw [isDegenerate_eq_pathTree hd] at hperm
    have hp := heights_pathTree_perm (t.numNodes - 1)
    rw [show t.numNodes - 1 + 1 = H.length by omega] at hp
    exact hp.symm.trans hperm
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ H.length := List.length_pos_of_ne_nil hne
    refine ⟨pathTree (H.length - 1), pathTree_isDegenerate _, ?_⟩
    have hp := heights_pathTree_perm (H.length - 1)
    rw [show H.length - 1 + 1 = H.length by omega] at hp
    exact hp.trans hperm

/-- **Section 4.2**: Degenerate tree realization from heights is in `P`. -/
theorem DegenerateHeightRealizable_mem_P : DegenerateHeightRealizable ∈ P encNatList := by
  have heq : DegenerateHeightRealizable = DegenerateDepthRealizable := by
    ext H; rw [mem_degenerateHeightRealizable_iff, mem_degenerateDepthRealizable_iff]
  rw [heq]
  exact DegenerateDepthRealizable_mem_P

end Papers.arxiv_1510_00958
