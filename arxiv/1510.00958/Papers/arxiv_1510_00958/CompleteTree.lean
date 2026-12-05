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
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of Complete `k`-ary Trees (`arXiv:1510.00958`)

This module proves the structural properties of the complete `k`-ary tree `T^c(n)`
(`completeKaryTree k n`, Definition 2.6 of `arXiv:1510.00958`):

* `completeKaryTree_isKary`: `T^c(n)` is a `k`-ary tree.
* `completeKaryTree_full`: `T^c(k * c + 1)` is a full `k`-ary tree (Corollary 3.2).
* `numNodes_completeKaryTree`: `T^c(n)` has exactly `n` nodes for `k ≥ 1, n ≥ 1`.
* `count_depths_completeKaryTree`: exact level sizes of `T^c(n)`.
* `height_completeKaryTree_eq_iff`: exact height characterization
  `geomSum k h < n ≤ geomSum k (h + 1)`.
* `numNodes_completeKarySubtree_proper_le`: sharp upper bound on proper-descendant subtree sizes
  of `T^c(n)` (Section 3.1.3 & Corollary 3.2).
* `mem_tail_subtreeSizes_completeKaryTree_le`: every non-root subtree size in `T^c(n)` satisfies
  that sharp upper bound.
-/

public section

namespace Papers.arxiv_1510_00958

/-- Unfolding equation for `completeKarySubtree` when `1 ≤ k` and `i < n`. -/
theorem completeKarySubtree_eq {k n i : ℕ} (hk : 1 ≤ k) (hi : i < n) :
    completeKarySubtree k n i =
      .node ((List.range k).filterMap fun r =>
        if k * i + r + 1 < n then some (completeKarySubtree k n (k * i + r + 1)) else none) :=
  completeKarySubtree_of_lt hk hi

/-- `completeKarySubtree k n i` is a `k`-ary tree. -/
theorem completeKarySubtree_isKary (k n i : ℕ) :
    (completeKarySubtree k n i).IsKary k := by
  have h : ∀ m i, n - i = m → (completeKarySubtree k n i).IsKary k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm
      by_cases hcond : 1 ≤ k ∧ i < n
      · rw [completeKarySubtree_eq hcond.1 hcond.2, RootedTree.isKary_node]
        constructor
        · exact (List.length_filterMap_le _ _).trans (by simp)
        · intro c hc
          obtain ⟨r, _, hsome⟩ := List.mem_filterMap.mp hc
          split_ifs at hsome with hlt
          injection hsome with hce
          subst hce
          have hlt' : i < k * i + r + 1 := by nlinarith [hcond.1]
          exact ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl
      · rw [completeKarySubtree_of_not_lt hcond]
        simp
  exact h (n - i) i rfl

/-- `completeKaryTree k n` is a `k`-ary tree. -/
theorem completeKaryTree_isKary (k n : ℕ) : (completeKaryTree k n).IsKary k :=
  completeKarySubtree_isKary k n 0

/-- For `n = k * c + 1` with `k ≥ 1`, every subtree of `completeKaryTree k (k * c + 1)` is a
full `k`-ary tree (Corollary 3.2). -/
theorem completeKarySubtree_full {k c : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (completeKarySubtree k (k * c + 1) i).IsFullKary k := by
  let n := k * c + 1
  have h : ∀ m i, n - i = m → (completeKarySubtree k n i).IsFullKary k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm
      by_cases hi : i < n
      · rw [completeKarySubtree_eq hk hi, RootedTree.isFullKary_node]
        constructor
        · by_cases hic : i < c
          · right
            have hfm : ∀ rs : List ℕ, (∀ r ∈ rs, r < k) →
                (rs.filterMap fun r =>
                  if k * i + r + 1 < n then
                    some (completeKarySubtree k n (k * i + r + 1))
                  else none) = rs.map (fun r => completeKarySubtree k n (k * i + r + 1)) := by
              intro rs hrs
              induction rs with
              | nil => rfl
              | cons r rs ihr =>
                have hrk : r < k := hrs r List.mem_cons_self
                have hlt : k * i + r + 1 < n := by
                  have : k * (i + 1) ≤ k * c := Nat.mul_le_mul_left k hic
                  dsimp only [n]; linarith
                simp only [List.filterMap_cons, hlt, ↓reduceIte, List.map_cons]
                rw [ihr fun x hx => hrs x (List.mem_cons_of_mem r hx)]
            rw [hfm (List.range k) (fun _ hr => List.mem_range.mp hr), List.length_map,
              List.length_range]
          · left
            have hfm : ∀ rs : List ℕ,
                (rs.filterMap fun r =>
                  if k * i + r + 1 < n then
                    some (completeKarySubtree k n (k * i + r + 1))
                  else none) = [] := by
              intro rs
              induction rs with
              | nil => rfl
              | cons r rs ihr =>
                have hnlt : ¬ (k * i + r + 1 < n) := by
                  have : k * c ≤ k * i := Nat.mul_le_mul_left k (Nat.le_of_not_lt hic)
                  dsimp only [n]; omega
                simp only [List.filterMap_cons, hnlt, ↓reduceIte]
                exact ihr
            rw [hfm]; rfl
        · intro child hc
          obtain ⟨r, _, hsome⟩ := List.mem_filterMap.mp hc
          split_ifs at hsome with hlt
          injection hsome with hce
          subst hce
          have hlt' : i < k * i + r + 1 := by nlinarith
          exact ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl
      · rw [completeKarySubtree_of_not_lt (by omega)]
        simp
  exact h (n - i) i rfl

/-- For `k ≥ 1`, `completeKaryTree k (k * c + 1)` is a full `k`-ary tree. -/
theorem completeKaryTree_full {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    (completeKaryTree k (k * c + 1)).IsFullKary k :=
  completeKarySubtree_full hk 0

/-- Heap-index list of vertices in the subtree rooted at `i` of `completeKaryTree k n`. -/
@[expose] def completeKaryIndices (k n i : ℕ) : List ℕ :=
  if h : 1 ≤ k ∧ i < n then
    i :: (List.range k).flatMap fun r =>
      if k * i + r + 1 < n then completeKaryIndices k n (k * i + r + 1) else []
  else []
termination_by n - i
decreasing_by
  have : i < k * i + r + 1 := by nlinarith
  omega

/-- Unfolding equation for `completeKaryIndices` when `1 ≤ k` and `i < n`. -/
theorem completeKaryIndices_eq {k n i : ℕ} (hk : 1 ≤ k) (hi : i < n) :
    completeKaryIndices k n i =
      i :: (List.range k).flatMap fun r =>
        if k * i + r + 1 < n then completeKaryIndices k n (k * i + r + 1) else [] := by
  rw [completeKaryIndices, dite_eq_left]
  exact ⟨hk, hi⟩

/-- Length of `completeKaryIndices k n i` equals `(completeKarySubtree k n i).numNodes` when
`1 ≤ k ∧ i < n`. -/
theorem length_completeKaryIndices {k n i : ℕ} (hk : 1 ≤ k) (hi : i < n) :
    (completeKaryIndices k n i).length = (completeKarySubtree k n i).numNodes := by
  have h : ∀ m i, n - i = m → i < n →
      (completeKaryIndices k n i).length = (completeKarySubtree k n i).numNodes := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm hi'
      rw [completeKaryIndices_eq hk hi', completeKarySubtree_eq hk hi',
        List.length_cons, List.length_flatMap, RootedTree.numNodes_node]
      have hsum : ∀ rs : List ℕ,
          (rs.map fun r => (if k * i + r + 1 < n then
              completeKaryIndices k n (k * i + r + 1) else []).length).sum =
          ((rs.filterMap fun r => if k * i + r + 1 < n then
              some (completeKarySubtree k n (k * i + r + 1)) else none).map
            RootedTree.numNodes).sum := by
        intro rs
        induction rs with
        | nil => rfl
        | cons r rs ihr =>
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
          split_ifs with hlt
          · simp only [List.map_cons, List.sum_cons]
            have hlt' : i < k * i + r + 1 := by nlinarith
            rw [ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl hlt, ihr]
          · simp [ihr]
      rw [hsum]
      omega
  exact h (n - i) i rfl hi

/-- Parent index in a `0`-indexed `k`-ary heap. -/
@[expose] def heapParent (k j : ℕ) : ℕ := (j - 1) / k

/-- Explicit division formula for `heapParent`. -/
theorem heapParent_eq_div (k j : ℕ) : heapParent k j = (j - 1) / k := rfl

/-- Reachability of `i` from `j` via `heapParent k` within `steps` steps. -/
@[expose] def heapReaches (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, j, i => j = i
  | s + 1, j, i => j = i ∨ (0 < j ∧ heapReaches k s (heapParent k j) i)

/-- Every `j > 0` has `heapParent k j < j` when `k ≥ 1`. -/
theorem heapParent_lt {k j : ℕ} (hk : 1 ≤ k) (hj : 0 < j) : heapParent k j < j := by
  simp only [heapParent]
  have h0 : j ≤ k * j := Nat.le_mul_of_pos_left j hk
  exact Nat.div_lt_of_lt_mul (by omega)

/-- `heapParent k (k * i + r + 1) = i` for `r < k`. -/
theorem heapParent_child {k i r : ℕ} (hr : r < k) :
    heapParent k (k * i + r + 1) = i := by
  simp only [heapParent, Nat.add_sub_cancel]
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- If `heapReaches k s j i`, then `i ≤ j`. -/
theorem le_of_heapReaches {k : ℕ} (hk : 1 ≤ k) :
    ∀ {s j i : ℕ}, heapReaches k s j i → i ≤ j
  | 0, _, _, h => by rw [heapReaches] at h; omega
  | s + 1, j, i, h => by
    rcases h with rfl | ⟨hj0, hrec⟩
    · exact le_rfl
    · exact (le_of_heapReaches hk hrec).trans (heapParent_lt hk hj0).le

/-- Every `j` reaches `0` under `heapParent k` when `k ≥ 1`. -/
theorem heapReaches_zero {k : ℕ} (hk : 1 ≤ k) : ∀ j, ∃ s, heapReaches k s j 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j = 0
    · exact ⟨0, hj⟩
    · obtain ⟨s, hs⟩ := ih (heapParent k j) (heapParent_lt hk (Nat.pos_of_ne_zero hj))
      exact ⟨s + 1, Or.inr ⟨Nat.pos_of_ne_zero hj, hs⟩⟩

/-- Every `j` in `completeKaryIndices k n i` satisfies `j < n` and reaches `i`. -/
theorem mem_completeKaryIndices_iff {k n : ℕ} (hk : 1 ≤ k) :
    ∀ {i j : ℕ} (_ : i < n),
      j ∈ completeKaryIndices k n i ↔ j < n ∧ ∃ s, heapReaches k s j i := by
  have h : ∀ m i, n - i = m → i < n →
      ∀ j, j ∈ completeKaryIndices k n i ↔ j < n ∧ ∃ s, heapReaches k s j i := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm hi j
      rw [completeKaryIndices_eq hk hi]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_range]
      constructor
      · rintro (rfl | ⟨r, hr, hmem⟩)
        · exact ⟨hi, 0, rfl⟩
        · split_ifs at hmem with hlt
          · have hlt' : i < k * i + r + 1 := by nlinarith
            obtain ⟨hjn, s, hs⟩ := (ih (n - (k * i + r + 1)) (by omega)
              (k * i + r + 1) rfl hlt j).mp hmem
            refine ⟨hjn, s + 1, ?_⟩
            have hstep : ∀ t u, heapReaches k t u (k * i + r + 1) →
                heapReaches k (t + 1) u i := by
              intro t
              induction t with
              | zero =>
                intro u hu
                subst hu
                exact Or.inr ⟨by omega, by simp [heapReaches, heapParent_child hr]⟩
              | succ t iht =>
                intro u hu
                rcases hu with rfl | ⟨hu0, hrec⟩
                · right
                  refine ⟨by omega, ?_⟩
                  rw [heapParent_child hr]
                  cases t <;> simp [heapReaches]
                · exact Or.inr ⟨hu0, iht _ hrec⟩
            exact hstep s j hs
          · simp at hmem
      · rintro ⟨hjn, s, hs⟩
        induction s generalizing j with
        | zero => exact Or.inl hs
        | succ s ihs =>
          rcases hs with rfl | ⟨hj0, hrec⟩
          · exact Or.inl rfl
          · by_cases hpi : heapParent k j = i
            · right
              refine ⟨(j - 1) % k, Nat.mod_lt _ (by omega), ?_⟩
              have hjeq : k * i + (j - 1) % k + 1 = j := by
                have hdm := Nat.div_add_mod (j - 1) k
                simp only [heapParent] at hpi
                rw [hpi] at hdm
                omega
              simp only [hjeq, hjn, ↓reduceIte]
              rw [completeKaryIndices_eq hk hjn]
              exact List.mem_cons_self
            · have hsub := ihs (heapParent k j) (lt_trans (heapParent_lt hk hj0) hjn) hrec
              rcases hsub with hEq | ⟨r, hr, hmem⟩
              · exact absurd hEq hpi
              · right
                refine ⟨r, hr, ?_⟩
                split_ifs at hmem with hlt
                · simp only [hlt, ↓reduceIte]
                  have hlt' : i < k * i + r + 1 := by nlinarith
                  have ihrec := ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl hlt
                  obtain ⟨_, s', hs'⟩ := (ihrec (heapParent k j)).mp hmem
                  exact (ihrec j).mpr ⟨hjn, s' + 1, Or.inr ⟨hj0, hs'⟩⟩
                · simp at hmem
  intro i j hi
  exact h (n - i) i rfl hi j

/-- `completeKaryIndices k n i` has no duplicate vertices. -/
theorem nodup_completeKaryIndices {k n : ℕ} (hk : 1 ≤ k) :
    ∀ {i : ℕ} (_ : i < n), (completeKaryIndices k n i).Nodup := by
  have h : ∀ m i, n - i = m → i < n → (completeKaryIndices k n i).Nodup := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm hi
      rw [completeKaryIndices_eq hk hi, List.nodup_cons]
      have hlt_of_mem : ∀ {a b : ℕ}, a < n → b ∈ completeKaryIndices k n a → a ≤ b := by
        intro a b ha hb
        obtain ⟨_, _, hs⟩ := (mem_completeKaryIndices_iff hk ha).mp hb
        exact le_of_heapReaches hk hs
      constructor
      · intro hmem
        obtain ⟨r, _, hcr⟩ := List.mem_flatMap.mp hmem
        split_ifs at hcr with hlt
        · have := hlt_of_mem hlt hcr
          nlinarith
        · simp at hcr
      · rw [List.nodup_flatMap]
        constructor
        · intro r _
          split_ifs with hlt
          · have hlt' : i < k * i + r + 1 := by nlinarith
            exact ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl hlt
          · exact List.nodup_nil
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_range] at ha hb
          simp only [List.getElem_range]
          dsimp only [Function.onFun]
          rw [List.disjoint_iff_ne]
          intro x hx y hy hxy
          subst hxy
          split_ifs at hx with h1
          · split_ifs at hy with h2
            · have hanc : ∀ s u v, heapReaches k s u v →
                  (u = v) ∨ (∃ t, heapReaches k t (heapParent k u) v) := by
                intro s u v hreach
                cases s with
                | zero => exact Or.inl hreach
                | succ s =>
                  rcases hreach with rfl | ⟨_, h'⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨s, h'⟩
              have hcontra : ∀ u, u ∈ completeKaryIndices k n (k * i + a + 1) →
                  u ∈ completeKaryIndices k n (k * i + b + 1) → False := by
                intro u
                induction u using Nat.strongRecOn with
                | ind u ihu =>
                  intro hua hub
                  obtain ⟨hun, t1, ht1⟩ := (mem_completeKaryIndices_iff hk h1).mp hua
                  obtain ⟨_, t2, ht2⟩ := (mem_completeKaryIndices_iff hk h2).mp hub
                  rcases hanc t1 u (k * i + a + 1) ht1 with rfl | ⟨p1, hp1⟩
                  · rcases hanc t2 (k * i + a + 1) (k * i + b + 1) ht2 with hEq | ⟨p2, hp2⟩
                    · omega
                    · rw [heapParent_child ha] at hp2
                      have := le_of_heapReaches hk hp2
                      nlinarith
                  · rcases hanc t2 u (k * i + b + 1) ht2 with rfl | ⟨p2, hp2⟩
                    · rw [heapParent_child hb] at hp1
                      have := le_of_heapReaches hk hp1
                      nlinarith
                    · have hu0 : 0 < u := by
                        have := hlt_of_mem h1 hua
                        omega
                      have hpu := heapParent_lt hk hu0
                      exact ihu (heapParent k u) hpu
                        ((mem_completeKaryIndices_iff hk h1).mpr ⟨lt_trans hpu hun, p1, hp1⟩)
                        ((mem_completeKaryIndices_iff hk h2).mpr ⟨lt_trans hpu hun, p2, hp2⟩)
              exact hcontra x hx hy
            · simp at hy
          · simp at hx
  intro i hi
  exact h (n - i) i rfl hi

/-- `completeKaryIndices k n 0` is a permutation of `List.range n` for `k ≥ 1, n ≥ 1`. -/
theorem completeKaryIndices_perm_range {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (completeKaryIndices k n 0).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup (nodup_completeKaryIndices hk hn) List.nodup_range).mpr ?_
  intro j
  rw [mem_completeKaryIndices_iff hk hn, List.mem_range]
  exact ⟨fun h => h.1, fun hj => ⟨hj, heapReaches_zero hk j⟩⟩

/-- The complete `k`-ary tree on `n` nodes has exactly `n` nodes (for `k ≥ 1, n ≥ 1`). -/
theorem numNodes_completeKaryTree {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (completeKaryTree k n).numNodes = n := by
  rw [completeKaryTree_eq_subtree, ← length_completeKaryIndices hk hn,
    (completeKaryIndices_perm_range hk hn).length_eq, List.length_range]

/-- Auxiliary lemma: `u.level (j + 1) = (u.level j).flatMap (RootedTree.level 1)`. -/
private theorem level_succ_eq_flatMap (u : RootedTree) (j : ℕ) :
    u.level (j + 1) = (u.level j).flatMap (RootedTree.level 1) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    cases u with
    | node cs =>
      simp only [RootedTree.level_succ, List.flatMap_assoc]
      exact List.flatMap_congr fun c _ => ih c

/-- Auxiliary lemma: `u.level (d + 1) = (u.level 1).flatMap (RootedTree.level d)`. -/
private theorem level_succ_eq_level_one_flatMap (u : RootedTree) (d : ℕ) :
    u.level (d + 1) = (u.level 1).flatMap (RootedTree.level d) := by
  cases u with
  | node cs =>
    simp only [RootedTree.level_succ]
    have hfl : (cs.flatMap (RootedTree.level 0)) = cs := by
      induction cs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [hfl]

/-- Level `d` of `completeKaryTree k n` contains `completeKarySubtree k n i` for each `i` in the
contiguous interval `[min n (geomSum k d), min n (geomSum k (d + 1)))`. -/
theorem completeKaryTree_level_eq_range {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (d : ℕ) :
    (completeKaryTree k n).level d =
      (List.range (min n (geomSum k (d + 1)) - min n (geomSum k d))).map fun t =>
        completeKarySubtree k n (min n (geomSum k d) + t) := by
  induction d with
  | zero =>
    simp only [completeKaryTree_eq_subtree, RootedTree.level_zero, geomSum_zero, geomSum_succ,
      pow_zero, Nat.zero_add, Nat.min_zero, Nat.min_eq_right hn, Nat.sub_zero, List.range_one,
      List.map_singleton]
  | succ m ih =>
    have hchildren : ∀ i, i < n →
        (completeKarySubtree k n i).level 1 =
          (List.range k).filterMap fun r =>
            if k * i + r + 1 < n then
              some (completeKarySubtree k n (k * i + r + 1))
            else none := by
      intro i hi
      rw [completeKarySubtree_eq hk hi, RootedTree.level_succ]
      have hfl : ∀ ls : List RootedTree, ls.flatMap (RootedTree.level 0) = ls := by
        intro ls; induction ls with | nil => rfl | cons _ _ h => simp [h]
      exact hfl _
    rw [level_succ_eq_flatMap, ih, List.flatMap_map]
    by_cases hnm : n ≤ geomSum k m
    · have hnm1 : n ≤ geomSum k (m + 1) := hnm.trans (geomSum_mono k (Nat.le_succ m))
      have hnm2 : n ≤ geomSum k (m + 2) := hnm1.trans (geomSum_mono k (Nat.le_succ _))
      rw [Nat.min_eq_left hnm, Nat.min_eq_left hnm1, Nat.min_eq_left hnm2]
      simp
    · push Not at hnm
      rw [Nat.min_eq_right hnm.le]
      have hcnt : ∀ (a len : ℕ), a + len ≤ n →
          ((List.range len).flatMap fun t =>
            (completeKarySubtree k n (a + t)).level 1) =
          (List.range (min n (k * (a + len) + 1) - min n (k * a + 1))).map fun s =>
            completeKarySubtree k n (min n (k * a + 1) + s) := by
        intro a len
        induction len with
        | zero => simp
        | succ len ihl =>
          intro hle
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            ihl (by omega), hchildren (a + len) (by omega)]
          have hfm : ∀ j ≤ k,
              ((List.range j).filterMap fun r =>
                if k * (a + len) + r + 1 < n then
                  some (completeKarySubtree k n (k * (a + len) + r + 1))
                else none) =
              (List.range (min n (k * (a + len) + j + 1) -
                  min n (k * (a + len) + 1))).map fun r =>
                completeKarySubtree k n (min n (k * (a + len) + 1) + r) := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro hjk
              rw [List.range_succ, List.filterMap_append, ihj (by omega)]
              simp only [List.filterMap_cons, List.filterMap_nil]
              split_ifs with hlt
              · have h1 : min n (k * (a + len) + 1) = k * (a + len) + 1 :=
                  Nat.min_eq_right (by omega)
                have h2 : min n (k * (a + len) + (j + 1) + 1) =
                    k * (a + len) + (j + 1) + 1 := Nat.min_eq_right (by omega)
                have h3 : min n (k * (a + len) + j + 1) =
                    k * (a + len) + j + 1 := Nat.min_eq_right (by omega)
                rw [h1, h2, h3]
                have heq1 : k * (a + len) + (j + 1) + 1 - (k * (a + len) + 1) = j + 1 := by omega
                have heq2 : k * (a + len) + j + 1 - (k * (a + len) + 1) = j := by omega
                rw [heq1, heq2, List.range_succ, List.map_append, List.map_singleton]
                congr 1
                simp only [List.cons.injEq, and_true]
                congr 1; omega
              · have hge1 : n ≤ k * (a + len) + j + 1 := Nat.le_of_not_lt hlt
                have hge2 : n ≤ k * (a + len) + (j + 1) + 1 := by omega
                have h2 : min n (k * (a + len) + (j + 1) + 1) =
                    min n (k * (a + len) + j + 1) := by
                  rw [Nat.min_eq_left hge2, Nat.min_eq_left hge1]
                rw [h2, List.append_nil]
          have hstep := hfm k le_rfl
          have hmul : k * (a + len) + k + 1 = k * (a + (len + 1)) + 1 := by
            have : a + (len + 1) = a + len + 1 := by omega
            rw [this]
            linarith
          rw [hmul] at hstep
          rw [hstep]
          have hbase1 : min n (k * a + 1) ≤ min n (k * (a + len) + 1) :=
            min_le_min_left n (by nlinarith)
          have hbase2 : min n (k * (a + len) + 1) ≤ min n (k * (a + (len + 1)) + 1) :=
            min_le_min_left n (by nlinarith)
          have hcat : ∀ p q r : ℕ, p ≤ q → q ≤ r →
              (List.range (q - p)).map (fun s => completeKarySubtree k n (p + s)) ++
              (List.range (r - q)).map (fun s => completeKarySubtree k n (q + s)) =
              (List.range (r - p)).map (fun s => completeKarySubtree k n (p + s)) := by
            intro p q r hpq hqr
            have hsplit : r - p = (q - p) + (r - q) := by omega
            rw [hsplit, List.range_add, List.map_append, List.map_map]
            congr 1
            apply List.map_congr_left
            intro s _
            simp only [Function.comp_apply]
            congr 1; omega
          exact hcat _ _ _ hbase1 hbase2
      have hlenle : geomSum k m + (min n (geomSum k (m + 1)) - geomSum k m) ≤ n := by
        have : geomSum k m ≤ min n (geomSum k (m + 1)) :=
          le_min hnm.le (geomSum_mono k (Nat.le_succ m))
        omega
      rw [hcnt (geomSum k m) _ hlenle]
      have hstart : k * geomSum k m + 1 = geomSum k (m + 1) := by
        rw [geomSum_succ_eq_one_add_mul]; omega
      have hend : min n (k * (geomSum k m + (min n (geomSum k (m + 1)) - geomSum k m)) + 1) =
          min n (geomSum k (m + 2)) := by
        by_cases hnm1 : n ≤ geomSum k (m + 1)
        · have hmin : min n (geomSum k (m + 1)) = n := Nat.min_eq_left hnm1
          rw [hmin, Nat.add_sub_cancel' hnm.le]
          have hnm2 : n ≤ geomSum k (m + 2) := hnm1.trans (geomSum_mono k (Nat.le_succ _))
          have hkn : n ≤ k * n + 1 := by nlinarith
          rw [Nat.min_eq_left hkn, Nat.min_eq_left hnm2]
        · push Not at hnm1
          rw [Nat.min_eq_right hnm1.le,
            Nat.add_sub_cancel' (geomSum_mono k (Nat.le_succ m))]
          have hgs : k * geomSum k (m + 1) + 1 = geomSum k (m + 2) := by
            have h := geomSum_succ_eq_one_add_mul k (m + 1)
            change k * geomSum k (m + 1) + 1 = geomSum k (m + 1 + 1)
            rw [h, Nat.add_comm]
          rw [hgs]
      rw [hstart, hend]

/-- Exact depth-level count of `completeKaryTree k n` for `k ≥ 1, n ≥ 1`. -/
theorem count_depths_completeKaryTree {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (d : ℕ) :
    (completeKaryTree k n).depths.count d =
      min n (geomSum k (d + 1)) - min n (geomSum k d) := by
  rw [← RootedTree.length_level_eq_count_depths, completeKaryTree_level_eq_range hk hn d,
    List.length_map, List.length_range]

/-- Exact height characterization of `completeKaryTree k n`:
`height = h` iff `geomSum k h < n ≤ geomSum k (h + 1)`. -/
theorem height_completeKaryTree_eq_iff {k n h : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (completeKaryTree k n).height = h ↔ geomSum k h < n ∧ n ≤ geomSum k (h + 1) := by
  rw [← RootedTree.listMax_depths]
  constructor
  · intro hmax
    have hmem : h ∈ (completeKaryTree k n).depths := by
      rw [← hmax]
      apply listMax_mem_of_ne_nil
      cases completeKaryTree k n; simp [RootedTree.depths_eq_depthsFrom]
    have hpos : 0 < (completeKaryTree k n).depths.count h := List.count_pos_iff.mpr hmem
    rw [count_depths_completeKaryTree hk hn h] at hpos
    have hzero : (completeKaryTree k n).depths.count (h + 1) = 0 := by
      rw [List.count_eq_zero]
      intro hmem1
      have := le_listMax_of_mem hmem1
      omega
    rw [count_depths_completeKaryTree hk hn (h + 1)] at hzero
    have hmono : geomSum k (h + 1) < geomSum k (h + 1 + 1) :=
      geomSum_strictMono hk (Nat.lt_succ_self (h + 1))
    omega
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · rw [listMax_le_iff]
      intro d hd
      by_contra hgt
      push Not at hgt
      have hpos : 0 < (completeKaryTree k n).depths.count d := List.count_pos_iff.mpr hd
      rw [count_depths_completeKaryTree hk hn d] at hpos
      have hmono : geomSum k (h + 1) ≤ geomSum k d := geomSum_mono k hgt
      omega
    · apply le_listMax_of_mem
      rw [← List.count_pos_iff, count_depths_completeKaryTree hk hn h]
      omega

/-- Exact upper bound on the subtree size of any proper descendant `i ≥ 1` of
`completeKaryTree k n` when `n ≤ geomSum k (h + 1)` and `h ≥ 1`. -/
theorem numNodes_completeKarySubtree_proper_le {k n h i : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hh : 1 ≤ h) (hnh : n ≤ geomSum k (h + 1)) (hi1 : 1 ≤ i) (hin : i < n) :
    (completeKarySubtree k n i).numNodes ≤
      geomSum k (h - 1) + min (k ^ (h - 1)) (n - geomSum k h) := by
  have hchild_bound : ∀ {u : RootedTree}, u ∈ (completeKaryTree k n).level 1 →
      u.numNodes ≤ geomSum k (h - 1) + min (k ^ (h - 1)) (n - geomSum k h) := by
    intro u hu
    have huKary : u.IsKary k := by
      rw [completeKaryTree_level_eq_range hk hn 1] at hu
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      exact completeKarySubtree_isKary k n _
    have hdep_le : ∀ d, u.depths.count d ≤ k ^ d := by
      intro d
      induction d with
      | zero => rw [RootedTree.count_zero_depths]; simp
      | succ d ih =>
        calc u.depths.count (d + 1) ≤ k * u.depths.count d :=
              RootedTree.count_depths_succ_le huKary d
          _ ≤ k * k ^ d := Nat.mul_le_mul_left k ih
          _ = k ^ (d + 1) := by rw [pow_succ']
    have hdep_zero : ∀ d, h ≤ d → u.depths.count d = 0 := by
      intro d hd
      rw [← RootedTree.length_level_eq_count_depths]
      have hsub : (u.level d).length ≤ ((completeKaryTree k n).level (d + 1)).length := by
        rw [level_succ_eq_level_one_flatMap, List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map_of_mem hu)
      rw [RootedTree.length_level_eq_count_depths (completeKaryTree k n),
        count_depths_completeKaryTree hk hn (d + 1)] at hsub
      have hmono : geomSum k (h + 1) ≤ geomSum k (d + 1) :=
        geomSum_mono k (Nat.add_le_add_right hd 1)
      omega
    have hdep_top : u.depths.count (h - 1) ≤ n - geomSum k h := by
      rw [← RootedTree.length_level_eq_count_depths]
      have hsub : (u.level (h - 1)).length ≤ ((completeKaryTree k n).level h).length := by
        have hpred : h = (h - 1) + 1 := by omega
        conv_rhs => rw [hpred, level_succ_eq_level_one_flatMap]
        rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map_of_mem hu)
      rw [RootedTree.length_level_eq_count_depths (completeKaryTree k n),
        count_depths_completeKaryTree hk hn h] at hsub
      omega
    have hsum_all : ∀ (l : List ℕ) (M : ℕ), (∀ x ∈ l, x < M) →
        l.length = ((List.range M).map fun d => l.count d).sum := by
      intro l M hM
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x < M := hM x List.mem_cons_self
        have hxs : ∀ y ∈ xs, y < M := fun y hy => hM y (List.mem_cons_of_mem x hy)
        rw [List.length_cons, ih hxs]
        have hsplit : ∀ (rs : List ℕ), rs.Nodup → x ∈ rs →
            (rs.map fun d => (x :: xs).count d).sum =
              (rs.map fun d => xs.count d).sum + 1 := by
          intro rs hnd hmem
          induction rs with
          | nil => simp at hmem
          | cons r rs ihr =>
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [List.map_cons, List.sum_cons, List.count_cons_self]
              have hrest : rs.map (fun d => (x :: xs).count d) =
                  rs.map (fun d => xs.count d) := by
                apply List.map_congr_left
                intro d hd
                have hne : x ≠ d := fun hEq => hnd.1 (hEq ▸ hd)
                simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
              rw [hrest]; omega
            · have hne : x ≠ r := fun hEq => hnd.1 (hEq ▸ hmem')
              rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
                List.count_cons, beq_eq_false_iff_ne.mpr hne, ite_eq_right,
                Nat.add_zero, ihr hnd.2 hmem']
              · omega
              · exact Bool.false_ne_true
        exact (hsplit (List.range M) List.nodup_range (List.mem_range.mpr hx)).symm
    have hlt_h : ∀ x ∈ u.depths, x < h := by
      intro x hx
      by_contra hge
      push Not at hge
      have hpos : 0 < u.depths.count x := List.count_pos_iff.mpr hx
      have := hdep_zero x hge
      omega
    rw [← RootedTree.length_depths, hsum_all u.depths h hlt_h]
    have hrange : h = (h - 1) + 1 := by omega
    conv_lhs => rw [hrange]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hprefix : ∀ m, ((List.range m).map fun d => u.depths.count d).sum ≤ geomSum k m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, geomSum_succ]
        exact Nat.add_le_add ihm (hdep_le m)
    exact Nat.add_le_add (hprefix (h - 1)) (le_min (hdep_le (h - 1)) hdep_top)
  have hanc1 : ∀ j, 1 ≤ j → j < n →
      ∃ r < k, r + 1 < n ∧
        (completeKarySubtree k n j).numNodes ≤ (completeKarySubtree k n (r + 1)).numNodes := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro hj1 hjn
      by_cases hjk : j ≤ k
      · exact ⟨j - 1, by omega, by omega, by simp [show j - 1 + 1 = j by omega]⟩
      · have hp1 : 1 ≤ heapParent k j := by
          simp only [heapParent]
          exact Nat.div_pos (by omega) (by omega)
        have hplt : heapParent k j < j := heapParent_lt hk (by omega)
        obtain ⟨r, hrk, hrn, hle⟩ := ihj (heapParent k j) hplt hp1 (lt_trans hplt hjn)
        have hchild : completeKarySubtree k n j ∈
            (completeKarySubtree k n (heapParent k j)).children := by
          rw [completeKarySubtree_eq hk (lt_trans hplt hjn)]
          simp only [RootedTree.children_node, List.mem_filterMap, List.mem_range]
          refine ⟨(j - 1) % k, Nat.mod_lt _ (by omega), ?_⟩
          have hjeq : k * heapParent k j + (j - 1) % k + 1 = j := by
            have := Nat.div_add_mod (j - 1) k
            simp only [heapParent]
            omega
          simp [hjeq, hjn]
        have hlt_num : (completeKarySubtree k n j).numNodes <
            (completeKarySubtree k n (heapParent k j)).numNodes := by
          cases hcs : completeKarySubtree k n (heapParent k j) with
          | node cs =>
            rw [hcs] at hchild
            exact RootedTree.numNodes_lt_of_mem hchild
        exact ⟨r, hrk, hrn, le_trans hlt_num.le hle⟩
  obtain ⟨r, hrk, hrn, hle⟩ := hanc1 i hi1 hin
  have hmem1 : completeKarySubtree k n (r + 1) ∈ (completeKaryTree k n).level 1 := by
    rw [completeKaryTree_level_eq_range hk hn 1]
    refine List.mem_map.mpr ⟨r, ?_, ?_⟩
    · simp only [List.mem_range, geomSum_succ, geomSum_zero, pow_zero, pow_one, Nat.zero_add]
      omega
    · simp only [geomSum_succ, geomSum_zero, pow_zero, Nat.zero_add, Nat.min_eq_right hn]
      congr 1; omega
  exact hle.trans (hchild_bound hmem1)

/-- Every subtree size in `completeKarySubtree k n i` equals the `numNodes` of
`completeKarySubtree k n j` for some `j ∈ completeKaryIndices k n i`. -/
theorem mem_subtreeSizes_completeKarySubtree {k n i s : ℕ} (hk : 1 ≤ k) (hi : i < n)
    (hs : s ∈ (completeKarySubtree k n i).subtreeSizes) :
    ∃ j ∈ completeKaryIndices k n i, s = (completeKarySubtree k n j).numNodes := by
  have h : ∀ m i, n - i = m → i < n →
      ∀ s ∈ (completeKarySubtree k n i).subtreeSizes,
        ∃ j ∈ completeKaryIndices k n i, s = (completeKarySubtree k n j).numNodes := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hm hi' s' hs'
      rw [completeKarySubtree_eq hk hi'] at hs'
      rw [completeKaryIndices_eq hk hi']
      simp only [RootedTree.subtreeSizes_node, List.mem_cons, List.mem_flatMap, List.mem_filterMap,
        List.mem_range] at hs' ⊢
      rcases hs' with rfl | ⟨c, ⟨r, hr, hsome⟩, hcs⟩
      · refine ⟨i, Or.inl rfl, ?_⟩
        rw [completeKarySubtree_eq hk hi']
      · split_ifs at hsome with hlt
        injection hsome with hce
        subst hce
        have hlt' : i < k * i + r + 1 := by nlinarith
        obtain ⟨j, hj, hjeq⟩ :=
          ih (n - (k * i + r + 1)) (by omega) (k * i + r + 1) rfl hlt s' hcs
        exact ⟨j, Or.inr ⟨r, hr, by simp [hlt, hj]⟩, hjeq⟩
  exact h (n - i) i rfl hi s hs

/-- Every non-root subtree size in `(completeKaryTree k n).subtreeSizes.tail` satisfies the
sharp proper-descendant upper bound. -/
theorem mem_tail_subtreeSizes_completeKaryTree_le {k n h s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hh : 1 ≤ h) (hnh : n ≤ geomSum k (h + 1))
    (hs : s ∈ (completeKaryTree k n).subtreeSizes.tail) :
    s ≤ geomSum k (h - 1) + min (k ^ (h - 1)) (n - geomSum k h) := by
  have h0 : 0 < n := by omega
  rw [completeKaryTree_eq_subtree, completeKarySubtree_eq hk h0, RootedTree.subtreeSizes_node,
    List.tail_cons, List.mem_flatMap] at hs
  obtain ⟨c, hc, hcs⟩ := hs
  obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp hc
  split_ifs at hsome with hlt
  injection hsome with hce
  subst hce
  obtain ⟨j, hj, rfl⟩ := mem_subtreeSizes_completeKarySubtree hk hlt hcs
  obtain ⟨hjn, _, hreach⟩ := (mem_completeKaryIndices_iff hk hlt).mp hj
  have hjpos : 1 ≤ j := by
    have := le_of_heapReaches hk hreach
    omega
  exact numNodes_completeKarySubtree_proper_le hk hn hh hnh hjpos hjn

end Papers.arxiv_1510_00958
