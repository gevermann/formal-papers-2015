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

public import Papers.arxiv_1510_00958.SubtreeSizeReduction
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Converse Correctness of the Unified Tree Reduction (`arXiv:1510.00958`, §3.1.3 & Cor. 3.2)

This module proves the downward-forcing converse `kpwtToTreeSHD_converse`: any `k`-ary tree whose
subtree sizes permute `(kpwtToTreeSHD k full I).map Prod.fst` witnesses `I ∈ KPwT k`.

## Main results

* `kpwtToTreeSHD_converse`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Converse direction: `t.IsKary k ∧ t.subtreeSizes.Perm S → I ∈ KPwT k` -/

/-- Flattened subtree sizes strictly below depth `d` in `t`. -/
private def subtreesBelow (d : ℕ) (t : RootedTree) : List ℕ :=
  (t.level d).flatMap fun u => u.children.flatMap RootedTree.subtreeSizes

private theorem flatMap_level_children (d : ℕ) (t : RootedTree) :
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

private theorem subtreesBelow_step_perm (d : ℕ) (t : RootedTree) :
    (subtreesBelow d t).Perm
      (((t.level (d + 1)).map RootedTree.numNodes) ++ subtreesBelow (d + 1) t) := by
  have haux : ∀ ls : List RootedTree,
      (ls.flatMap RootedTree.subtreeSizes).Perm
        ((ls.map RootedTree.numNodes) ++
          ls.flatMap fun u => u.children.flatMap RootedTree.subtreeSizes) := by
    intro ls
    induction ls with
    | nil => simp
    | cons u us ihu =>
      cases u with
      | node cs =>
        simp only [List.flatMap_cons, RootedTree.subtreeSizes_node, List.map_cons,
          RootedTree.children_node, List.cons_append]
        refine List.Perm.cons _ ?_
        refine (List.Perm.append_left _ ihu).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
  have h := haux (t.level (d + 1))
  have hlhs : (t.level (d + 1)).flatMap RootedTree.subtreeSizes = subtreesBelow d t := by
    rw [← flatMap_level_children d t, List.flatMap_assoc]; rfl
  rwa [hlhs] at h

private theorem subtreeSizes_perm_levels_append_below (d : ℕ) (t : RootedTree) :
    t.subtreeSizes.Perm
      (((List.range (d + 1)).flatMap fun s => (t.level s).map RootedTree.numNodes) ++
        subtreesBelow d t) := by
  induction d with
  | zero =>
    cases t with
    | node cs =>
      simp [RootedTree.subtreeSizes_node, subtreesBelow, RootedTree.children_node]
  | succ d ih =>
    refine ih.trans ?_
    refine (List.Perm.append_left _ (subtreesBelow_step_perm d t)).trans ?_
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.append_assoc]

/-- Reorder a list `xs` so that `xs'.map f = ys` whenever `(xs.map f).Perm ys`. -/
private theorem exists_perm_map_eq {α β : Type} (f : α → β) :
    ∀ {xs : List α} {ys : List β}, (xs.map f).Perm ys →
      ∃ xs' : List α, xs'.Perm xs ∧ xs'.map f = ys := by
  intro xs ys
  induction ys generalizing xs with
  | nil =>
    intro h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.length_eq)
    exact ⟨[], by rw [hnil], rfl⟩
  | cons y ys ih =>
    intro h
    have hy : y ∈ xs.map f := h.symm.subset List.mem_cons_self
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxs_split : ∃ l₁ l₂, xs = l₁ ++ x :: l₂ := List.append_of_mem hx
    obtain ⟨l₁, l₂, rfl⟩ := hxs_split
    have hperm_rem : ((l₁ ++ l₂).map f).Perm ys := by
      have h1 : ((l₁ ++ x :: l₂).map f).Perm (f x :: (l₁ ++ l₂).map f) := by
        simp only [List.map_append, List.map_cons]
        exact List.perm_middle
      exact (List.Perm.cons_inv (h1.symm.trans h))
    obtain ⟨xs', hxs'p, hxs'm⟩ := ih hperm_rem
    refine ⟨x :: xs', ?_, by simp [hxs'm]⟩
    exact (List.Perm.cons x hxs'p).trans List.perm_middle.symm

/-- If `(a ++ b).Perm c` and `a.length = c.length`, then `a.Perm c`. -/
private theorem perm_of_append_perm_of_length_eq {α : Type} {a b c : List α}
    (h : (a ++ b).Perm c) (hlen : a.length = c.length) : a.Perm c := by
  have hb0 : b.length = 0 := by have := h.length_eq; rw [List.length_append] at this; omega
  have hbnil : b = [] := List.eq_nil_of_length_eq_zero hb0
  rwa [hbnil, List.append_nil] at h

/-- Downward-forcing level induction: given the multiset decomposition `L 0 ++ ... ++ L d ++
D_sizes` with strict inter-level size gaps, every level `0 ≤ s ≤ d` of any `k`-ary tree realizing
those subtree sizes must match `L s` and every node at depth `< d` must have exactly `k`
children. -/
private theorem downward_forcing {k d c_lo Δ δ : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {L : ℕ → List ℕ} {D_sizes : List ℕ} {t : RootedTree} (htK : t.IsKary k)
    (hS_perm : t.subtreeSizes.Perm (((List.range (d + 1)).flatMap L) ++ D_sizes))
    (hL_len : ∀ s ≤ d, (L s).length = k ^ s)
    (hL_bounds : ∀ s ≤ d, ∀ x ∈ L s,
      k ^ (d - s) * c_lo + geomSum k (d - s) ≤ x ∧
      x ≤ k ^ (d - s) * c_lo + geomSum k (d - s) + Δ)
    (hD_bound : ∀ s ∈ D_sizes, 2 * s ≤ c_lo + 2 * δ + 2)
    (hgap_big : 2 * k * Δ + 2 * δ + 2 < c_lo) :
    ∀ s ≤ d,
      ((t.level s).map RootedTree.numNodes).Perm (L s) ∧
      ((List.range (s + 1)).flatMap fun j => (t.level j).map RootedTree.numNodes).Perm
        ((List.range (s + 1)).flatMap L) ∧
      (∀ u ∈ t.level s, u.IsKary k) ∧
      (∀ j < s, ∀ u ∈ t.level j, u.children.length = k) := by
  let lo : ℕ → ℕ := fun r => k ^ r * c_lo + geomSum k r
  have hlo_succ : ∀ r, lo (r + 1) = k * lo r + 1 := by
    intro r; dsimp only [lo]; rw [pow_succ', geomSum_succ_eq_one_add_mul]; ring
  have hlo_ge : ∀ r, c_lo ≤ lo r := by
    intro r; dsimp only [lo]
    have : 1 ≤ k ^ r := Nat.one_le_pow r k (by omega)
    nlinarith
  have hlo_mono : ∀ a b, a ≤ b → lo a ≤ lo b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [hlo_succ]
      have h1 : lo m ≤ k * lo m := Nat.le_mul_of_pos_left (lo m) (by omega)
      omega
  have hΔ_lt : Δ < c_lo := by nlinarith
  have h2δ_lt : 2 * δ + 2 < c_lo := by omega
  have hkΔ_lt : k * Δ < c_lo := by nlinarith
  have hkm1Δ_lt : (k - 1) * Δ < c_lo := by
    have : (k - 1) * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ (Nat.sub_le k 1)
    omega
  have hgap2 : 2 * (k - 1) * Δ + 2 * δ + 2 < c_lo := by
    have : 2 * (k - 1) * Δ ≤ 2 * k * Δ := by
      have h1 : (k - 1) * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ (Nat.sub_le k 1)
      nlinarith
    omega
  intro s
  induction s with
  | zero =>
    intro _
    have hroot_max : t.numNodes = listMax (((List.range (d + 1)).flatMap L) ++ D_sizes) := by
      rw [← RootedTree.listMax_subtreeSizes]
      exact perm_listMax_eq hS_perm
    have hL0_len : (L 0).length = 1 := by simpa using hL_len 0 (Nat.zero_le d)
    obtain ⟨r0, hr0⟩ := List.length_eq_one_iff.mp hL0_len
    have hr0_ge : lo d ≤ r0 := (hL_bounds 0 (Nat.zero_le d) r0 (by rw [hr0]; simp)).1
    have hbelow_lt : ∀ x ∈ (((List.range d).map (1 + ·)).flatMap L ++ D_sizes), x < lo d := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp h1
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hj
        have hs'd : 1 + s' ≤ d := by have := List.mem_range.mp hs'; omega
        have hxb : x ≤ lo (d - (1 + s')) + Δ := (hL_bounds (1 + s') hs'd x hxj).2
        have hmono := hlo_mono (d - (1 + s')) (d - 1) (by omega)
        have hstep : lo d = k * lo (d - 1) + 1 := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, hlo_succ]
        have hge_c : c_lo ≤ lo (d - 1) := hlo_ge _
        nlinarith
      · have h2s := hD_bound x h2
        have hge_c : c_lo ≤ lo d := hlo_ge d
        omega
    have hsplit0 : ((List.range (d + 1)).flatMap L) =
        r0 :: ((List.range d).map (1 + ·)).flatMap L := by
      rw [List.range_succ_eq_map, List.flatMap_cons, hr0, List.singleton_append]
      congr 2
      apply List.map_congr_left; intro x _; omega
    rw [hsplit0, List.cons_append] at hroot_max
    have hmax_eq : listMax (r0 :: (((List.range d).map (1 + ·)).flatMap L ++ D_sizes)) = r0 := by
      rw [listMax_cons, max_eq_left]
      rw [listMax_le_iff]
      intro x hx
      exact (hbelow_lt x hx).le.trans hr0_ge
    have hperm0 : ((t.level 0).map RootedTree.numNodes).Perm (L 0) := by
      simp only [RootedTree.level_zero, List.map_singleton]
      rw [hroot_max, hmax_eq, hr0]
    refine ⟨hperm0, by simpa using hperm0, fun u hu => by
      simp only [RootedTree.level_zero, List.mem_singleton] at hu; subst hu; exact htK,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ s ihs =>
    intro hsd
    obtain ⟨hLs_perm, hpref_perm, hLs_K, hch_prev⟩ := ihs (by omega)
    let rem := ((List.range (d - s)).map (s + 1 + ·)).flatMap L ++ D_sizes
    have hsplit_all : ((List.range (d + 1)).flatMap L) ++ D_sizes =
        ((List.range (s + 1)).flatMap L) ++ rem := by
      have hsp : d + 1 = (s + 1) + (d - s) := by omega
      rw [hsp, List.range_add, List.flatMap_append, List.append_assoc]
    have hbelow_perm : (subtreesBelow s t).Perm rem := by
      have h1 := (subtreeSizes_perm_levels_append_below s t).symm.trans hS_perm
      rw [hsplit_all] at h1
      have h2 := (hpref_perm.symm.append_right _).trans h1
      exact (List.perm_append_left_iff _).mp h2
    have hstep_perm :
        (((t.level (s + 1)).map RootedTree.numNodes) ++ subtreesBelow (s + 1) t).Perm rem :=
      (subtreesBelow_step_perm s t).symm.trans hbelow_perm
    have hrem_split : rem = L (s + 1) ++
        (((List.range (d - (s + 1))).map (s + 2 + ·)).flatMap L ++ D_sizes) := by
      have hsp : d - s = 1 + (d - (s + 1)) := by omega
      dsimp only [rem]
      rw [hsp, List.range_add, List.map_append, List.flatMap_append, List.range_one,
        List.map_singleton, List.flatMap_singleton, Nat.add_zero, List.append_assoc]
      congr 3
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]; omega
    have hrem_le : ∀ x ∈ rem, x ≤ lo (d - (s + 1)) + Δ := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp h1
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
        have hrd : s + 1 + r ≤ d := by have := List.mem_range.mp hr; omega
        have hb : x ≤ lo (d - (s + 1 + r)) + Δ := (hL_bounds (s + 1 + r) hrd x hxj).2
        have hm := hlo_mono (d - (s + 1 + r)) (d - (s + 1)) (by omega)
        omega
      · have h2s := hD_bound x h2
        have hge_c : c_lo ≤ lo (d - (s + 1)) := hlo_ge _
        omega
    have hbelow_gap : ∀ x ∈ (((List.range (d - (s + 1))).map (s + 2 + ·)).flatMap L ++ D_sizes),
        1 + x + (k - 1) * (lo (d - (s + 1)) + Δ) < lo (d - s) ∧ x < lo (d - (s + 1)) := by
      intro x hx
      have hlo_step : lo (d - s) = k * lo (d - (s + 1)) + 1 := by
        conv_lhs => rw [show d - s = (d - (s + 1)) + 1 by omega, hlo_succ]
      have hmul_sub : (k - 1) * (lo (d - (s + 1)) + Δ) + lo (d - (s + 1)) =
          k * lo (d - (s + 1)) + (k - 1) * Δ := by
        have h1 : (k - 1) * lo (d - (s + 1)) + lo (d - (s + 1)) = k * lo (d - (s + 1)) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add]; omega
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp h1
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
        have hrd : s + 2 + r ≤ d := by have := List.mem_range.mp hr; omega
        have hxb : x ≤ lo (d - (s + 2 + r)) + Δ := (hL_bounds (s + 2 + r) hrd x hxj).2
        have hpos_r : 1 ≤ d - (s + 1) := by omega
        have hm := hlo_mono (d - (s + 2 + r)) (d - (s + 1) - 1) (by omega)
        have hlo_prev : lo (d - (s + 1)) = k * lo (d - (s + 1) - 1) + 1 := by
          conv_lhs => rw [show d - (s + 1) = (d - (s + 1) - 1) + 1 by omega, hlo_succ]
        have hge_c : c_lo ≤ lo (d - (s + 1) - 1) := hlo_ge _
        constructor <;> nlinarith
      · have h2s := hD_bound x h2
        have hge_c : c_lo ≤ lo (d - (s + 1)) := hlo_ge _
        constructor <;> nlinarith
    have hforce_u : ∀ u ∈ t.level s,
        u.children.length = k ∧
        (∀ c ∈ u.children, c.IsKary k ∧ lo (d - (s + 1)) ≤ c.numNodes) := by
      intro u hu
      have huK : u.IsKary k := hLs_K u hu
      have hu_mem : u.numNodes ∈ L s := hLs_perm.subset (List.mem_map_of_mem hu)
      have hu_ge : lo (d - s) ≤ u.numNodes := (hL_bounds s (by omega) _ hu_mem).1
      have hlo_step : lo (d - s) = k * lo (d - (s + 1)) + 1 := by
        conv_lhs => rw [show d - s = (d - (s + 1)) + 1 by omega, hlo_succ]
      cases u with
      | node cs =>
        rw [RootedTree.isKary_node] at huK
        have hcs_mem_rem : ∀ c ∈ cs, c.numNodes ∈ rem := by
          intro c hc
          have hc_lvl : c ∈ t.level (s + 1) := by
            rw [← flatMap_level_children]
            exact List.mem_flatMap.mpr ⟨.node cs, hu, hc⟩
          exact hstep_perm.subset (List.mem_append_left _ (List.mem_map_of_mem hc_lvl))
        have hcs_le : ∀ c ∈ cs, c.numNodes ≤ lo (d - (s + 1)) + Δ := fun c hc =>
          hrem_le _ (hcs_mem_rem c hc)
        have hsum_ub : (cs.map RootedTree.numNodes).sum ≤
            cs.length * (lo (d - (s + 1)) + Δ) := by
          have haux : ∀ ls : List RootedTree,
              (∀ c ∈ ls, c.numNodes ≤ lo (d - (s + 1)) + Δ) →
              (ls.map RootedTree.numNodes).sum ≤ ls.length * (lo (d - (s + 1)) + Δ) := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons c cs' ihc =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hls c List.mem_cons_self
              have h2 := ihc fun x hx => hls x (List.mem_cons_of_mem c hx)
              omega
          exact haux cs hcs_le
        have hlen_eq_k : cs.length = k := by
          by_contra hne
          have hlt : cs.length ≤ k - 1 := by have := huK.1; omega
          have h1 : cs.length * (lo (d - (s + 1)) + Δ) ≤
              (k - 1) * (lo (d - (s + 1)) + Δ) := Nat.mul_le_mul_right _ hlt
          have hge_c : c_lo ≤ lo (d - (s + 1)) := hlo_ge _
          have hmul_sub : (k - 1) * (lo (d - (s + 1)) + Δ) + lo (d - (s + 1)) =
              k * lo (d - (s + 1)) + (k - 1) * Δ := by
            have h1' : (k - 1) * lo (d - (s + 1)) + lo (d - (s + 1)) = k * lo (d - (s + 1)) := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
            rw [Nat.mul_add]; omega
          rw [RootedTree.numNodes_node] at hu_ge
          nlinarith
        refine ⟨hlen_eq_k, fun c hc => ⟨huK.2 c hc, ?_⟩⟩
        change c ∈ cs at hc
        by_contra hlt_c
        push Not at hlt_c
        have hc_rem := hcs_mem_rem c hc
        rw [hrem_split] at hc_rem
        have hc_lower : c.numNodes ∈
            ((List.range (d - (s + 1))).map (s + 2 + ·)).flatMap L ++ D_sizes := by
          rcases List.mem_append.mp hc_rem with hL1 | hLow
          · have : lo (d - (s + 1)) ≤ c.numNodes := (hL_bounds (s + 1) hsd c.numNodes hL1).1
            omega
          · exact hLow
        have hgap_c := (hbelow_gap c.numNodes hc_lower).1
        obtain ⟨l₁, l₂, hcs_eq⟩ := List.append_of_mem hc
        have hrest_len : (l₁ ++ l₂).length = k - 1 := by
          have := congrArg List.length hcs_eq
          simp only [List.length_append, List.length_cons] at this ⊢; omega
        have hrest_sum : ((l₁ ++ l₂).map RootedTree.numNodes).sum ≤
            (k - 1) * (lo (d - (s + 1)) + Δ) := by
          rw [← hrest_len]
          have haux : ∀ ls : List RootedTree,
              (∀ x ∈ ls, x.numNodes ≤ lo (d - (s + 1)) + Δ) →
              (ls.map RootedTree.numNodes).sum ≤ ls.length * (lo (d - (s + 1)) + Δ) := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hls x List.mem_cons_self
              have h2 := ihx fun y hy => hls y (List.mem_cons_of_mem x hy)
              omega
          exact haux (l₁ ++ l₂) fun x hx => hcs_le x (by
            rw [hcs_eq]; rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem c h2))
        rw [hcs_eq, RootedTree.numNodes_node, List.map_append, List.map_cons,
          List.sum_append, List.sum_cons] at hu_ge
        rw [List.map_append, List.sum_append] at hrest_sum
        omega
    let p : ℕ → Bool := fun x => decide (lo (d - (s + 1)) ≤ x)
    have hfilt := hstep_perm.filter p
    rw [List.filter_append, hrem_split, List.filter_append] at hfilt
    have hfilt_L : (L (s + 1)).filter p = L (s + 1) :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hL_bounds (s + 1) hsd x hx).1
    have hfilt_low : (((List.range (d - (s + 1))).map (s + 2 + ·)).flatMap L ++ D_sizes).filter
        p = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        simp only [p, decide_eq_true_eq, not_le]
        exact (hbelow_gap x hx).2
    have hfilt_lvl : ((t.level (s + 1)).map RootedTree.numNodes).filter p =
        (t.level (s + 1)).map RootedTree.numNodes := by
      refine List.filter_eq_self.mpr fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      rw [← flatMap_level_children] at hc
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hc
      exact decide_eq_true ((hforce_u u hu).2 c hcu).2
    rw [hfilt_L, hfilt_low, List.append_nil, hfilt_lvl] at hfilt
    have hlvl_len : ((t.level (s + 1)).map RootedTree.numNodes).length = (L (s + 1)).length := by
      rw [List.length_map, ← flatMap_level_children, List.length_flatMap, hL_len (s + 1) hsd]
      have hconst : ((t.level s).map fun u => u.children.length) =
          List.replicate (t.level s).length k := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < (t.level s).length := by simpa using hi
          simp only [List.getElem_map, List.getElem_replicate]
          exact (hforce_u _ (List.getElem_mem hi')).1
      rw [hconst, List.sum_replicate, smul_eq_mul]
      have hts_len : (t.level s).length = k ^ s := by
        have := hLs_perm.length_eq
        rw [List.length_map, hL_len s (by omega)] at this
        exact this
      rw [hts_len, pow_succ]
    have hLs1_perm : ((t.level (s + 1)).map RootedTree.numNodes).Perm (L (s + 1)) :=
      perm_of_append_perm_of_length_eq hfilt hlvl_len
    refine ⟨hLs1_perm, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_append, List.flatMap_singleton]
      exact hpref_perm.append hLs1_perm
    · intro c hc
      rw [← flatMap_level_children] at hc
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hc
      exact ((hforce_u u hu).2 c hcu).1
    · intro j hj u hu
      by_cases hjs : j < s
      · exact hch_prev j hjs u hu
      · have hjeq : j = s := by omega
        subst hjeq
        exact (hforce_u u hu).1

/-- Extract a `KPwT k` partition from the forced parent level `us` (matching `P_vals`) and its
children (matching `C_vals`). -/
private theorem extract_kpwt_from_levels {k c_lo scale m'' : ℕ} {I : KPwTInstance}
    (hscale_pos : 1 ≤ scale) (hlenE : I.elems.length = k * I.targets.length)
    (hposE : ∀ x ∈ I.elems, 0 < x) (hposT : ∀ b ∈ I.targets, 0 < b)
    {us : List RootedTree} (hus_ch : ∀ u ∈ us, u.children.length = k)
    (hLP_perm : (us.map RootedTree.numNodes).Perm
      (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++ List.replicate m'' (k * c_lo + 1)))
    (hus_flat_perm : (us.flatMap fun u => u.children.map RootedTree.numNodes).Perm
      (I.elems.map (fun a => c_lo + scale * a) ++ List.replicate (k * m'') c_lo)) :
    I ∈ KPwT k := by
  let dummyUs := us.filter fun u => u.numNodes == k * c_lo + 1
  let realUs := us.filter fun u => u.numNodes != k * c_lo + 1
  have hus_split : us.Perm (dummyUs ++ realUs) := by
    have haux : ∀ ls : List RootedTree,
        ls.Perm ((ls.filter fun u => u.numNodes == k * c_lo + 1) ++
          (ls.filter fun u => u.numNodes != k * c_lo + 1)) := by
      intro ls
      induction ls with
      | nil => simp
      | cons u ls' ih =>
        simp only [List.filter_cons]
        by_cases heq : u.numNodes = k * c_lo + 1
        · simp [heq, ih]
        · have hbf : (u.numNodes == k * c_lo + 1) = false := beq_eq_false_iff_ne.mpr heq
          have hbt : (u.numNodes != k * c_lo + 1) = true := by simp [bne, hbf]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbt]
          exact (List.Perm.cons u ih).trans List.perm_middle.symm
    exact haux us
  have hdummy_map : (dummyUs.map RootedTree.numNodes).Perm
      (List.replicate m'' (k * c_lo + 1)) := by
    have h1 := hLP_perm.filter (fun x => x == k * c_lo + 1)
    have hlhs : (us.map RootedTree.numNodes).filter (fun x => x == k * c_lo + 1) =
        dummyUs.map RootedTree.numNodes := by
      dsimp only [dummyUs]; rw [List.filter_map]; rfl
    have hrhs : (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)).filter (fun x => x == k * c_lo + 1) =
        List.replicate m'' (k * c_lo + 1) := by
      rw [List.filter_append]
      have hnil : (I.targets.map fun b => k * c_lo + 1 + scale * b).filter
          (fun x => x == k * c_lo + 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        have hsp : 0 < scale * b := Nat.mul_pos hscale_pos (hposT b hb)
        have hne : k * c_lo + 1 + scale * b ≠ k * c_lo + 1 := by omega
        simp [beq_eq_false_iff_ne.mpr hne]
      have hall : (List.replicate m'' (k * c_lo + 1)).filter (fun x => x == k * c_lo + 1) =
          List.replicate m'' (k * c_lo + 1) :=
        List.filter_eq_self.mpr fun x hx => by rw [List.eq_of_mem_replicate hx]; simp
      rw [hnil, hall, List.nil_append]
    rwa [hlhs, hrhs] at h1
  have hreal_map : (realUs.map RootedTree.numNodes).Perm
      (I.targets.map fun b => k * c_lo + 1 + scale * b) := by
    have h1 := hLP_perm.filter (fun x => x != k * c_lo + 1)
    have hlhs : (us.map RootedTree.numNodes).filter (fun x => x != k * c_lo + 1) =
        realUs.map RootedTree.numNodes := by
      dsimp only [realUs]; rw [List.filter_map]; rfl
    have hrhs : (I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)).filter (fun x => x != k * c_lo + 1) =
        I.targets.map fun b => k * c_lo + 1 + scale * b := by
      rw [List.filter_append]
      have hall : (I.targets.map fun b => k * c_lo + 1 + scale * b).filter
          (fun x => x != k * c_lo + 1) =
          I.targets.map fun b => k * c_lo + 1 + scale * b := by
        refine List.filter_eq_self.mpr fun x hx => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        have hsp : 0 < scale * b := Nat.mul_pos hscale_pos (hposT b hb)
        have hne : k * c_lo + 1 + scale * b ≠ k * c_lo + 1 := by omega
        simp [bne, beq_eq_false_iff_ne.mpr hne]
      have hnil : (List.replicate m'' (k * c_lo + 1)).filter (fun x => x != k * c_lo + 1) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by rw [List.eq_of_mem_replicate hx]; simp
      rw [hall, hnil, List.append_nil]
    rwa [hlhs, hrhs] at h1
  have hdummy_children : (dummyUs.flatMap fun u => u.children.map RootedTree.numNodes) =
      List.replicate (k * m'') c_lo := by
    have hlen_d : dummyUs.length = m'' := by
      have := hdummy_map.length_eq; simpa using this
    have heach : ∀ u ∈ dummyUs, u.children.map RootedTree.numNodes = List.replicate k c_lo := by
      intro u hu
      have hu_us : u ∈ us := (List.mem_filter.mp hu).1
      have hu_eq : u.numNodes = k * c_lo + 1 := beq_iff_eq.mp (List.mem_filter.mp hu).2
      have hu_k : u.children.length = k := hus_ch u hu_us
      have hch_ge : ∀ c ∈ u.children, c_lo ≤ c.numNodes := by
        intro c hc
        have hmemC := hus_flat_perm.subset (List.mem_flatMap.mpr ⟨u, hu_us, List.mem_map_of_mem hc⟩)
        rcases List.mem_append.mp hmemC with h1 | h2
        · obtain ⟨_, _, ha_eq⟩ := List.mem_map.mp h1; omega
        · rw [List.eq_of_mem_replicate h2]
      cases u with
      | node cs =>
        rw [RootedTree.numNodes_node] at hu_eq
        have hsum_k : (cs.map RootedTree.numNodes).sum =
            (cs.map RootedTree.numNodes).length * c_lo := by
          rw [List.length_map]
          change cs.length = k at hu_k
          rw [hu_k]; omega
        have hall_eq : ∀ x ∈ cs.map RootedTree.numNodes, x = c_lo := by
          have haux : ∀ l : List ℕ, (∀ x ∈ l, c_lo ≤ x) → l.sum = l.length * c_lo →
              ∀ x ∈ l, x = c_lo := by
            intro l hge hsm
            induction l with
            | nil => intro _ hx; simp at hx
            | cons a as iha =>
              simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hsm
              have ha := hge a List.mem_cons_self
              have has_ge : as.length * c_lo ≤ as.sum := by
                have haux2 : ∀ r : List ℕ, (∀ y ∈ r, c_lo ≤ y) → r.length * c_lo ≤ r.sum := by
                  intro r hr
                  induction r with
                  | nil => simp
                  | cons y ys ihy =>
                    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
                    have := hr y List.mem_cons_self
                    have := ihy fun z hz => hr z (List.mem_cons_of_mem y hz)
                    omega
                exact haux2 as fun y hy => hge y (List.mem_cons_of_mem a hy)
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact iha (fun y hy => hge y (List.mem_cons_of_mem a hy)) (by omega) x hx'
          exact haux _ (fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hch_ge c hc) hsum_k
        apply List.ext_getElem
        · simpa using hu_k
        · intro i hi _
          simp only [List.getElem_replicate]
          exact hall_eq _ (List.getElem_mem hi)
    have haux : ∀ ls : List RootedTree,
        (∀ u ∈ ls, u.children.map RootedTree.numNodes = List.replicate k c_lo) →
        (ls.flatMap fun u => u.children.map RootedTree.numNodes) =
          List.replicate (k * ls.length) c_lo := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons u us' ihu =>
        simp only [List.flatMap_cons, List.length_cons, hls u List.mem_cons_self,
          ihu fun x hx => hls x (List.mem_cons_of_mem u hx), ← List.replicate_add]
        rw [Nat.mul_succ, Nat.add_comm]
    rw [haux dummyUs heach, hlen_d]
  have hperm_flat : ∀ {l₁ l₂ : List RootedTree} (f : RootedTree → List ℕ),
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro l₁ l₂ f hp
    induction hp with
    | nil => exact .nil
    | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hreal_children_perm :
      (realUs.flatMap fun u => u.children.map RootedTree.numNodes).Perm
        (I.elems.map fun a => c_lo + scale * a) := by
    have h1 := (hperm_flat _ hus_split).symm.trans hus_flat_perm
    rw [List.flatMap_append, hdummy_children] at h1
    have h2 : (List.replicate (k * m'') c_lo ++
        realUs.flatMap fun u => u.children.map RootedTree.numNodes).Perm
        (List.replicate (k * m'') c_lo ++ I.elems.map fun a => c_lo + scale * a) :=
      h1.trans List.perm_append_comm
    exact (List.perm_append_left_iff _).mp h2
  obtain ⟨orderedUs, hord_perm, hord_map⟩ := exists_perm_map_eq RootedTree.numNodes hreal_map
  let groups : List (List ℕ) := orderedUs.map fun u =>
    u.children.map fun c => (c.numNodes - c_lo) / scale
  have hord_sub_us : ∀ u ∈ orderedUs, u ∈ us := fun u hu =>
    (List.mem_filter.mp (hord_perm.subset hu)).1
  have hord_flat_perm :
      (orderedUs.flatMap fun u => u.children.map RootedTree.numNodes).Perm
        (I.elems.map fun a => c_lo + scale * a) :=
    (hperm_flat _ hord_perm).trans hreal_children_perm
  have hord_len : orderedUs.length = I.targets.length := by
    have := congrArg List.length hord_map; simpa using this
  refine ⟨hlenE, hposE, hposT, groups, by simp [groups, hord_len], ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    rw [List.length_map]
    exact hus_ch u (hord_sub_us u hu)
  · have hfl_eq : groups.flatten =
        (orderedUs.flatMap fun u => u.children.map RootedTree.numNodes).map
          fun x => (x - c_lo) / scale := by
      have haux : ∀ ls : List RootedTree,
          (ls.map fun u => u.children.map fun c => (c.numNodes - c_lo) / scale).flatten =
          (ls.flatMap fun u => u.children.map RootedTree.numNodes).map
            fun x => (x - c_lo) / scale := by
        intro ls
        induction ls with
        | nil => rfl
        | cons u us' ihu =>
          simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append,
            List.map_map, ihu]
          rfl
      exact haux orderedUs
    rw [hfl_eq]
    have hm1 := hord_flat_perm.map fun x => (x - c_lo) / scale
    rw [List.map_map] at hm1
    have hid : (I.elems.map ((fun x => (x - c_lo) / scale) ∘ fun a => c_lo + scale * a)) =
        I.elems := by
      conv_rhs => rw [← List.map_id I.elems]
      apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply, id_eq, Nat.add_sub_cancel_left,
        Nat.mul_div_cancel_left a hscale_pos]
    rwa [hid] at hm1
  · intro j hj
    have hgj : groups.getD j [] =
        (orderedUs[j]'(by omega)).children.map fun c => (c.numNodes - c_lo) / scale := by
      dsimp only [groups]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, hord_len]; exact hj),
        List.getElem_map]
      rfl
    rw [hgj]
    set u := orderedUs[j]'(by omega)
    have hu_mem : u ∈ orderedUs := List.getElem_mem _
    have hu_k : u.children.length = k := hus_ch u (hord_sub_us u hu_mem)
    have hu_num : u.numNodes = k * c_lo + 1 + scale * I.targets[j] := by
      have hget := congrArg (fun l : List ℕ => l.getD j 0) hord_map
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, hord_len]; exact hj),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hj),
        List.getElem_map, List.getElem_map] at hget
      exact hget
    have hch_form : ∀ c ∈ u.children,
        c.numNodes = c_lo + scale * ((c.numNodes - c_lo) / scale) := by
      intro c hc
      have hm : c.numNodes ∈ I.elems.map fun a => c_lo + scale * a :=
        hord_flat_perm.subset (List.mem_flatMap.mpr ⟨u, hu_mem, List.mem_map_of_mem hc⟩)
      obtain ⟨a, _, ha_eq⟩ := List.mem_map.mp hm
      rw [← ha_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left a hscale_pos]
    have hsum_ch : (u.children.map RootedTree.numNodes).sum =
        k * c_lo + scale * (u.children.map fun c => (c.numNodes - c_lo) / scale).sum := by
      have haux : ∀ ls : List RootedTree,
          (∀ c ∈ ls, c.numNodes = c_lo + scale * ((c.numNodes - c_lo) / scale)) →
          (ls.map RootedTree.numNodes).sum =
            ls.length * c_lo + scale * (ls.map fun c => (c.numNodes - c_lo) / scale).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons c cs' ihc =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
            Nat.mul_add]
          have h1 := hls c List.mem_cons_self
          have h2 := ihc fun x hx => hls x (List.mem_cons_of_mem c hx)
          omega
      rw [haux u.children hch_form, hu_k]
    have hu_eq2 : u.numNodes = 1 + (u.children.map RootedTree.numNodes).sum := by
      cases u with | node cs => exact RootedTree.numNodes_node cs
    have hmul_eq : scale * (u.children.map fun c => (c.numNodes - c_lo) / scale).sum =
        scale * I.targets[j] := by omega
    have htg_eq : I.targets.getD j 0 = I.targets[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [htg_eq]
    exact Nat.eq_of_mul_eq_mul_left hscale_pos hmul_eq

/-- **Converse correctness of `kpwtToTreeSHD`**: any `k`-ary tree realizing the subtree-size
projection `(kpwtToTreeSHD k full I).map Prod.fst` witnesses `I ∈ KPwT k`. -/
theorem kpwtToTreeSHD_converse {k : ℕ} (hk : 2 ≤ k) (full : Bool) {I : KPwTInstance}
    {t : RootedTree} (htK : t.IsKary k)
    (hperm : t.subtreeSizes.Perm ((kpwtToTreeSHD k full I).map Prod.fst)) :
    I ∈ KPwT k := by
  by_cases hval : isValidKPwTForTree k I = true
  · obtain ⟨hlenE, hposE, hposT, hsumEq⟩ := (isValidKPwTForTree_eq_true_iff k I).mp hval
    by_cases hm0 : I.targets.length = 0
    · have hE0 : I.elems = [] := by
        rw [hm0, Nat.mul_zero] at hlenE; exact List.eq_nil_of_length_eq_zero hlenE
      exact ⟨hlenE, hposE, hposT, [], by simp [hm0], fun _ h => absurd h List.not_mem_nil,
        by simp [hE0], fun _ hj => by omega⟩
    · rw [kpwtToTreeSHD_of_valid_pos hval hm0] at hperm
      set m := I.targets.length
      set scale := if full then k else 1
      set M₁ := maxValKPwT I
      set δ := scale * M₁
      set B := 4 * k * m * δ + 16
      set cpM := ceilPowTriple k B
      set h_base := cpM.2.1
      set M := cpM.2.2
      set h_c := if full then h_base + 1 else h_base
      set c_lo := if full then k * M + 1 else M
      set cpD := ceilPowTriple k m
      set d0 := cpD.2.1
      set P_pow := cpD.2.2
      set d := d0 + 1
      set m'' := P_pow - m
      set m' := k * m''
      have hm_pos : 1 ≤ m := by omega
      have hscale_pos : 1 ≤ scale := by dsimp only [scale]; split_ifs <;> omega
      have hM₁_pos : 1 ≤ M₁ := by
        have hne : I.targets ≠ [] := fun h => hm0 (by simp [m, h])
        have := hposT _ (listMax_mem_of_ne_nil hne)
        have : listMax I.targets ≤ M₁ := le_max_right _ _
        omega
      have hδ_pos : 1 ≤ δ := Nat.mul_pos hscale_pos hM₁_pos
      have hB_pos : 1 ≤ B := by dsimp only [B]; omega
      have hM_spec : M = k ^ h_base ∧ B ≤ M ∧ M ≤ k * B ∧ h_base ≤ B ∧
          (h_base = 0 ∨ k ^ (h_base - 1) < B) := ceilPowTriple_spec hk hB_pos
      obtain ⟨hM_pow, hB_le_M, _, _, _⟩ := hM_spec
      have hP_spec : P_pow = k ^ d0 ∧ m ≤ P_pow ∧ P_pow ≤ k * m ∧ d0 ≤ m ∧
          (d0 = 0 ∨ k ^ (d0 - 1) < m) := ceilPowTriple_spec hk hm_pos
      obtain ⟨hP_pow, hm_le_P, _, _, _⟩ := hP_spec
      have hbase_ge2 : 2 ≤ h_base := by
        by_contra hlt
        have hle1 : h_base ≤ 1 := by omega
        have hM_le_k : M ≤ k := by
          rw [hM_pow]
          exact (Nat.pow_le_pow_right (by omega) hle1).trans_eq (pow_one k)
        have hB_gt : k < B := by dsimp only [B]; nlinarith
        omega
      have hc_lo_bounds : k ^ h_c ≤ c_lo ∧ c_lo ≤ k ^ h_c + 1 := by
        dsimp only [h_c, c_lo]
        cases full
        · simp only [Bool.false_eq_true, ↓reduceIte, hM_pow]; omega
        · simp only [↓reduceIte, hM_pow, pow_succ']; omega
      have hhc_pos : 1 ≤ h_c := by dsimp only [h_c]; split_ifs <;> omega
      have hclo_ge_B : B ≤ c_lo := by
        have hle : M ≤ k ^ h_c := by
          dsimp only [h_c]; rw [hM_pow]; split_ifs
          · exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          · exact le_rfl
        omega
      have hgeom_ge : δ + 1 ≤ geomSum k h_c := by
        have hid := mul_geomSum_add_one (k := k) (by omega) h_c
        have hpow_ge : B ≤ k ^ h_c := by
          have hle : M ≤ k ^ h_c := by
            dsimp only [h_c]; rw [hM_pow]; split_ifs
            · exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
            · exact le_rfl
          omega
        have hmul : (k - 1) * (δ + 1) + 1 < B := by
          have h1 : (k - 1) * (δ + 1) ≤ k * δ + k := by
            have : k - 1 ≤ k := Nat.sub_le k 1
            nlinarith
          have h2a : k * δ ≤ k * m * δ := by
            have : k ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
            exact Nat.mul_le_mul_right δ this
          have h2 : k * δ + k + 1 < 4 * k * m * δ + 16 := by nlinarith
          dsimp only [B]; omega
        have : (k - 1) * (δ + 1) < (k - 1) * geomSum k h_c := by omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      let C_vals := I.elems.map (fun a => c_lo + scale * a) ++ List.replicate m' c_lo
      let P_vals := I.targets.map (fun b => k * c_lo + 1 + scale * b) ++
        List.replicate m'' (k * c_lo + 1)
      let Δ := scale * I.targets.sum
      have hΔ_le : Δ ≤ m * δ := by
        have hsum_le : I.targets.sum ≤ m * M₁ := by
          have haux : ∀ l : List ℕ, (∀ b ∈ l, b ≤ M₁) → l.sum ≤ l.length * M₁ := by
            intro l hl
            induction l with
            | nil => simp
            | cons b bs ihb =>
              simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hl b List.mem_cons_self
              have h2 := ihb fun x hx => hl x (List.mem_cons_of_mem b hx)
              omega
          exact haux I.targets fun b hb => (le_listMax_of_mem hb).trans (le_max_right _ _)
        dsimp only [Δ, δ]
        calc scale * I.targets.sum ≤ scale * (m * M₁) := Nat.mul_le_mul_left scale hsum_le
          _ = m * (scale * M₁) := by ring
      -- Level size lists `L s` for `0 ≤ s ≤ d`, with `L d = C_vals`, `L (d - 1) = P_vals`.
      let L : ℕ → List ℕ := fun s =>
        if s < d then
          let q := d - 1 - s
          (List.range (k ^ s)).map fun i =>
            geomSum k q + ((List.range (k ^ q)).map fun r => P_vals.getD (i * k ^ q + r) 0).sum
        else C_vals
      -- Proper descendants multiset `D_sizes`.
      let D_sizes : List ℕ := C_vals.flatMap fun c => (completeKaryTree k c).subtreeSizes.tail
      -- Lower bound sequence `lo r = k^r * c_lo + geomSum k r`.
      let lo : ℕ → ℕ := fun r => k ^ r * c_lo + geomSum k r
      have hlo_zero : lo 0 = c_lo := by simp [lo]
      have hlo_succ : ∀ r, lo (r + 1) = k * lo r + 1 := by
        intro r; dsimp only [lo]; rw [pow_succ', geomSum_succ_eq_one_add_mul]; ring
      have hlo_ge : ∀ r, c_lo ≤ lo r := by
        intro r; dsimp only [lo]
        have : 1 ≤ k ^ r := Nat.one_le_pow r k (by omega)
        nlinarith
      -- Rewrite `hperm` in terms of `L` and `D_sizes`.
      have hS_perm : t.subtreeSizes.Perm
          (((List.range (d + 1)).flatMap L) ++ D_sizes) := by
        refine hperm.trans ?_
        rw [List.map_append]
        conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
        have hL_d : L d = C_vals := by simp [L]
        rw [hL_d]
        have hup_eq : (((List.range d).flatMap fun s =>
            let q := d - 1 - s
            let step := min P_pow (k ^ q)
            let cnt := min P_pow (k ^ s)
            let gsum := ((List.range q).map fun j => k ^ j).sum
            (List.range cnt).map fun i =>
              (gsum + ((List.range step).map fun r => P_vals.getD (i * step + r) 0).sum,
                (d - s + h_c, s))).map Prod.fst) = (List.range d).flatMap L := by
          rw [List.map_flatMap]
          apply List.flatMap_congr
          intro s hs
          have hsd : s < d := List.mem_range.mp hs
          have hst_le : k ^ (d - 1 - s) ≤ P_pow := by
            rw [hP_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hcnt_le : k ^ s ≤ P_pow := by
            rw [hP_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
          simp only [L, hsd, ↓reduceIte, Nat.min_eq_right hst_le, Nat.min_eq_right hcnt_le,
            sum_pow_range_eq_geomSum, List.map_map, Function.comp_def]
        rw [hup_eq]
        refine List.Perm.append_left _ ?_
        have hC_bounds : ∀ c ∈ C_vals, c_lo ≤ c ∧ c ≤ c_lo + δ := by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
            have hale : a ≤ M₁ := (le_listMax_of_mem ha).trans (le_max_left _ _)
            exact ⟨by omega, by have := Nat.mul_le_mul_left scale hale; omega⟩
          · rw [List.eq_of_mem_replicate h2]; exact ⟨le_rfl, by omega⟩
        rw [List.map_flatMap]
        have haux : ∀ cs : List ℕ, (∀ c ∈ cs, c_lo ≤ c ∧ c ≤ c_lo + δ) →
            (cs.flatMap fun c =>
              (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map Prod.fst).Perm
            (cs ++ cs.flatMap fun c => (completeKaryTree k c).subtreeSizes.tail) := by
          intro cs hcs
          induction cs with
          | nil => simp
          | cons c cs' ihc =>
            obtain ⟨hc1, hc2⟩ := hcs c List.mem_cons_self
            have hcpos : 1 ≤ c := by have : 1 ≤ k ^ h_c := Nat.one_le_pow _ _ (by omega); omega
            simp only [List.flatMap_cons, List.cons_append, Nat.min_eq_right hc2]
            have h1 : ((parentSizeHeightDepths (heapParents k c)).map Prod.fst).Perm
                (c :: (completeKaryTree k c).subtreeSizes.tail) := by
              have hp1 :=
                (parentSizeHeightDepths_heapParents_perm (k := k) (n := c) (by omega) hcpos).map
                  Prod.fst
              rw [RootedTree.map_fst_sizeHeightDepths] at hp1
              have hhd : (completeKaryTree k c).subtreeSizes =
                  c :: (completeKaryTree k c).subtreeSizes.tail := by
                have hnum := numNodes_completeKaryTree (k := k) (n := c) (by omega) hcpos
                cases ht : completeKaryTree k c with
                | node children =>
                  rw [ht] at hnum
                  simp only [RootedTree.subtreeSizes_node, List.tail_cons, hnum]
              rwa [hhd] at hp1
            refine (h1.append (ihc fun x hx => hcs x (List.mem_cons_of_mem c hx))).trans ?_
            simp only [List.cons_append]
            refine List.Perm.cons c ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
        have hcongr_fst : (C_vals.flatMap fun c =>
            ((parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map fun x =>
              (x.1, (x.2.1, x.2.2 + d))).map Prod.fst) =
            C_vals.flatMap fun c =>
              (parentSizeHeightDepths (heapParents k (min (c_lo + δ) c))).map Prod.fst := by
          apply List.flatMap_congr; intro c _; rw [List.map_map]; rfl
        rw [hcongr_fst]
        exact haux C_vals hC_bounds
      clear hperm
      -- Bounds on every element of `L s` (`0 ≤ s ≤ d`) and `D_sizes`.
      have hL_len : ∀ s ≤ d, (L s).length = k ^ s := by
        intro s hs
        by_cases hsd : s < d
        · simp only [L, hsd, ↓reduceIte, List.length_map, List.length_range]
        · have hseq : s = d := by omega
          subst hseq
          simp only [L, lt_irrefl, ↓reduceIte, C_vals, List.length_append, List.length_map,
            List.length_replicate, hlenE, m', m'']
          have hkd : k ^ d = k * P_pow := by dsimp only [d]; rw [pow_succ', ← hP_pow]
          rw [hkd, ← Nat.mul_add, Nat.add_sub_of_le hm_le_P]
      have hP_bounds : ∀ j < P_pow, k * c_lo + 1 ≤ P_vals.getD j 0 := by
        intro j hj
        dsimp only [P_vals]
        by_cases hjm : j < m
        · have hjm' : j < I.targets.length := hjm
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjm']),
            List.getElem?_eq_getElem (by simp [hjm']), List.getElem_map]
          simp only [Option.getD_some]; omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
          simp only [List.length_map]
          rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
            List.getElem_replicate]
          simp only [Option.getD_some]; omega
      have hP_sum : P_vals.sum = P_pow * (k * c_lo + 1) + Δ := by
        dsimp only [P_vals, Δ]
        rw [List.sum_append, List.sum_replicate, smul_eq_mul]
        have hmap_sum : ∀ l : List ℕ,
            (l.map fun b => k * c_lo + 1 + scale * b).sum =
              l.length * (k * c_lo + 1) + scale * l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons b bs ihb => simp [ihb, Nat.add_mul, Nat.mul_add]; omega
        rw [hmap_sum]
        have : m + m'' = P_pow := by omega
        calc m * (k * c_lo + 1) + scale * I.targets.sum + m'' * (k * c_lo + 1)
            = (m + m'') * (k * c_lo + 1) + scale * I.targets.sum := by ring
          _ = P_pow * (k * c_lo + 1) + scale * I.targets.sum := by rw [this]
      have hL_bounds : ∀ s ≤ d, ∀ x ∈ L s, lo (d - s) ≤ x ∧ x ≤ lo (d - s) + Δ := by
        intro s hs x hx
        by_cases hsd : s < d
        · simp only [L, hsd, ↓reduceIte, List.mem_map, List.mem_range] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          set q := d - 1 - s
          have hq1 : d - s = q + 1 := by omega
          rw [hq1]
          have hblock_in : ∀ r < k ^ q, i * k ^ q + r < P_pow := by
            intro r hr
            have h1 : (i + 1) * k ^ q ≤ k ^ s * k ^ q := Nat.mul_le_mul_right _ hi
            have h2 : k ^ s * k ^ q = P_pow := by
              rw [← pow_add, show s + q = d0 by omega, hP_pow]
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hlo_block : k ^ q * (k * c_lo + 1) ≤
              ((List.range (k ^ q)).map fun r => P_vals.getD (i * k ^ q + r) 0).sum := by
            have haux : ∀ n ≤ k ^ q, n * (k * c_lo + 1) ≤
                ((List.range n).map fun r => P_vals.getD (i * k ^ q + r) 0).sum := by
              intro n
              induction n with
              | zero => intro _; simp
              | succ n ihn =>
                intro hn
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, Nat.add_mul, Nat.one_mul]
                have h1 := ihn (by omega)
                have h2 := hP_bounds (i * k ^ q + n) (hblock_in n (by omega))
                omega
            exact haux (k ^ q) le_rfl
          have hhi_block : ((List.range (k ^ q)).map fun r => P_vals.getD (i * k ^ q + r) 0).sum ≤
              k ^ q * (k * c_lo + 1) + Δ := by
            -- The sum of `(P_vals.getD idx 0 - (k * c_lo + 1))` over the block is `≤` over all
            -- `P_pow`.
            have htot_rem : ((List.range P_pow).map fun idx =>
                P_vals.getD idx 0 - (k * c_lo + 1)).sum = Δ := by
              have hadd : ((List.range P_pow).map fun idx => P_vals.getD idx 0).sum =
                  P_pow * (k * c_lo + 1) +
                    ((List.range P_pow).map fun idx => P_vals.getD idx 0 - (k * c_lo + 1)).sum := by
                have haux : ∀ n ≤ P_pow,
                    ((List.range n).map fun idx => P_vals.getD idx 0).sum =
                    n * (k * c_lo + 1) +
                      ((List.range n).map fun idx => P_vals.getD idx 0 - (k * c_lo + 1)).sum := by
                  intro n
                  induction n with
                  | zero => intro _; simp
                  | succ n ihn =>
                    intro hn
                    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
                      List.sum_append, List.map_singleton, List.map_singleton,
                      List.sum_singleton, List.sum_singleton, ihn (by omega), Nat.add_mul,
                      Nat.one_mul]
                    have hge := hP_bounds n (by omega)
                    omega
                exact haux P_pow le_rfl
              have hP_eq : (List.range P_pow).map (fun idx => P_vals.getD idx 0) = P_vals := by
                apply List.ext_getElem
                · simp [P_vals]; omega
                · intro idx hidx _
                  have hidx' : idx < P_pow := by simpa using hidx
                  simp only [List.getElem_map, List.getElem_range]
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [P_vals]; omega)]
                  rfl
              rw [hP_eq, hP_sum] at hadd
              omega
            have hrem_le : ((List.range (k ^ q)).map fun r =>
                P_vals.getD (i * k ^ q + r) 0 - (k * c_lo + 1)).sum ≤
                ((List.range P_pow).map fun idx => P_vals.getD idx 0 - (k * c_lo + 1)).sum := by
              have hsplit1 : P_pow = (i * k ^ q + k ^ q) + (P_pow - (i * k ^ q + k ^ q)) := by
                have h1 : (i + 1) * k ^ q ≤ P_pow := by
                  have := Nat.mul_le_mul_right (k ^ q) hi
                  rw [← pow_add, show s + q = d0 by omega, ← hP_pow] at this
                  exact this
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              conv_rhs => rw [hsplit1, List.range_add, List.map_append, List.sum_append]
              refine Nat.le_trans ?_ (Nat.le_add_right _ _)
              conv_rhs => rw [List.range_add, List.map_append, List.sum_append, List.map_map]
              exact Nat.le_add_left _ _
            have hblock_decomp :
                ((List.range (k ^ q)).map fun r => P_vals.getD (i * k ^ q + r) 0).sum =
                k ^ q * (k * c_lo + 1) +
                  ((List.range (k ^ q)).map fun r =>
                    P_vals.getD (i * k ^ q + r) 0 - (k * c_lo + 1)).sum := by
              have haux : ∀ n ≤ k ^ q,
                  ((List.range n).map fun r => P_vals.getD (i * k ^ q + r) 0).sum =
                  n * (k * c_lo + 1) +
                    ((List.range n).map fun r =>
                      P_vals.getD (i * k ^ q + r) 0 - (k * c_lo + 1)).sum := by
                intro n
                induction n with
                | zero => intro _; simp
                | succ n ihn =>
                  intro hn
                  rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
                    List.sum_append, List.map_singleton, List.map_singleton,
                    List.sum_singleton, List.sum_singleton, ihn (by omega), Nat.add_mul,
                    Nat.one_mul]
                  have hge := hP_bounds (i * k ^ q + n) (hblock_in n (by omega))
                  omega
              exact haux (k ^ q) le_rfl
            omega
          have hlo_eq : lo (q + 1) = geomSum k q + k ^ q * (k * c_lo + 1) := by
            dsimp only [lo]; rw [geomSum_succ, pow_succ']; ring
          omega
        · have hseq : s = d := by omega
          subst hseq
          simp only [L, lt_irrefl, ↓reduceIte, Nat.sub_self, hlo_zero] at hx ⊢
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
            have ha_le : a ≤ I.targets.sum := by
              rw [← hsumEq]; exact List.le_sum_of_mem ha
            exact ⟨by omega, by have := Nat.mul_le_mul_left scale ha_le; dsimp only [Δ]; omega⟩
          · rw [List.eq_of_mem_replicate h2]; exact ⟨le_rfl, by omega⟩
      have hD_bound : ∀ s ∈ D_sizes, 2 * s ≤ c_lo + 2 * δ + 2 := by
        intro s hs
        obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.mp hs
        have hcb : c_lo ≤ c ∧ c ≤ c_lo + δ := by
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
            have hale : a ≤ M₁ := (le_listMax_of_mem ha).trans (le_max_left _ _)
            exact ⟨by omega, by have := Nat.mul_le_mul_left scale hale; omega⟩
          · rw [List.eq_of_mem_replicate h2]; exact ⟨le_rfl, by omega⟩
        have hcpos : 1 ≤ c := by have : 1 ≤ k ^ h_c := Nat.one_le_pow _ _ (by omega); omega
        have hnh : c ≤ geomSum k (h_c + 1) := by rw [geomSum_succ]; omega
        have hle := mem_tail_subtreeSizes_completeKaryTree_le (by omega) hcpos hhc_pos hnh hcs
        by_cases hk2 : k = 2
        · subst hk2
          have hg1 := mul_geomSum_add_one (k := 2) (by omega) h_c
          have hg0 := mul_geomSum_add_one (k := 2) (by omega) (h_c - 1)
          have hpow2 : 2 ^ h_c = 2 * 2 ^ (h_c - 1) := by
            conv_lhs => rw [show h_c = (h_c - 1) + 1 by omega, pow_succ']
          have hle2 : s ≤ geomSum 2 (h_c - 1) + (c - geomSum 2 h_c) :=
            hle.trans (Nat.add_le_add_left (Nat.min_le_right _ _) _)
          omega
        · have hk3 : 3 ≤ k := by omega
          have hle1 : s ≤ geomSum k h_c := by
            have h1 : s ≤ geomSum k (h_c - 1) + k ^ (h_c - 1) :=
              hle.trans (Nat.add_le_add_left (Nat.min_le_left _ _) _)
            have h2 : geomSum k (h_c - 1) + k ^ (h_c - 1) = geomSum k h_c := by
              conv_rhs => rw [show h_c = (h_c - 1) + 1 by omega, geomSum_succ]
            omega
          have hg := mul_geomSum_add_one (k := k) (by omega) h_c
          have h2g : 2 * geomSum k h_c ≤ (k - 1) * geomSum k h_c :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      -- Gap bound for `downward_forcing`.
      have hgap_big : 2 * k * Δ + 2 * δ + 2 < c_lo := by
        have h1 : 2 * k * Δ ≤ 2 * k * (m * δ) := Nat.mul_le_mul_left _ hΔ_le
        have h2 : 2 * δ ≤ 2 * k * m * δ := by
          have hk1 : 1 ≤ k * m := Nat.mul_pos (by omega) hm_pos
          calc 2 * δ = 2 * 1 * δ := by ring
            _ ≤ 2 * (k * m) * δ :=
              Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 2 hk1)
            _ = 2 * k * m * δ := by ring
        have h3 : 2 * k * (m * δ) = 2 * k * m * δ := by ring
        have h4 : 2 * (2 * k * m * δ) = 4 * k * m * δ := by ring
        dsimp only [B] at hclo_ge_B; omega
      have hlevels := downward_forcing hk (by omega : 1 ≤ d) htK hS_perm hL_len hL_bounds
        hD_bound hgap_big
      obtain ⟨hLd_perm, _, _, hch_all⟩ := hlevels d le_rfl
      obtain ⟨hLP_perm, _, _, _⟩ := hlevels (d - 1) (by omega)
      have hLd_eq : L d = C_vals := by simp only [L, lt_irrefl, ↓reduceIte]
      have hLP_eq : L (d - 1) = P_vals := by
        have hdm : d - 1 < d := by omega
        simp only [L, hdm, ↓reduceIte, Nat.sub_self, pow_zero, geomSum_zero, List.range_one,
          List.map_singleton, List.sum_singleton, Nat.zero_add, Nat.mul_one, Nat.add_zero]
        have hkd1 : k ^ (d - 1) = P_pow := by
          rw [show d - 1 = d0 by omega, hP_pow]
        rw [hkd1]
        have hPlen : P_vals.length = P_pow := by
          simp only [P_vals, List.length_append, List.length_map, List.length_replicate, m'']
          omega
        apply List.ext_getElem
        · simp only [List.length_map, List.length_range, hPlen]
        · intro idx hidx _
          have hidx' : idx < P_pow := by simpa only [List.length_map, List.length_range] using hidx
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
      rw [hLd_eq] at hLd_perm
      rw [hLP_eq] at hLP_perm
      have hus_flat_perm :
          ((t.level (d - 1)).flatMap fun u => u.children.map RootedTree.numNodes).Perm C_vals := by
        have h1 : ((t.level (d - 1)).flatMap fun u => u.children.map RootedTree.numNodes) =
            (t.level d).map RootedTree.numNodes := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_rhs => rw [hd_eq, ← flatMap_level_children, List.map_flatMap]
        rwa [h1]
      exact extract_kpwt_from_levels hscale_pos hlenE hposE hposT
        (hch_all (d - 1) (by omega)) hLP_perm hus_flat_perm
  · have hvf : isValidKPwTForTree k I = false := Bool.eq_false_iff.mpr hval
    rw [kpwtToTreeSHD_of_invalid hvf] at hperm
    simp only [List.map_cons] at hperm
    have h0 : 0 ∈ t.subtreeSizes := hperm.symm.subset List.mem_cons_self
    have := (RootedTree.mem_subtreeSizes_bounds h0).1
    omega

end Papers.arxiv_1510_00958
