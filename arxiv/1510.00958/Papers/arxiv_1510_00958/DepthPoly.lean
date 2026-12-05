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

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_1510_00958.CompleteTree
public import Papers.arxiv_1510_00958.TreeNP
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

/-!
# Polynomial-Time Sub-Classes and Depth Sequences (`arXiv:1510.00958`, Sections 3.2 & 4.1)

This module formalizes the polynomial-time complete/degenerate subtree-size classes (Section 3.2),
all four depth-sequence realization problems (Section 4.1), the `O(n log n)` comparison bound via
`Cslib.Query.mergeSort_countQueries_le`, and the Case-1 counterexample theorem for `k ∣ C_0`.

## Main results

* `heapParents`, `isValidParentArray_heapParents`, `treeOfParents_heapParents`
* `CompleteSubtreeSizeRealizable_mem_P`, `DegenerateSubtreeSizeRealizable_mem_P`
* `mem_depthRealizable_iff`, `DepthRealizable_mem_P`
* `mem_fullDepthRealizable_iff`, `FullDepthRealizable_mem_P`,
  `depth_full_divisibility_at_zero_counterexample`
* `mem_completeDepthRealizable_iff`, `CompleteDepthRealizable_mem_P`
* `mem_degenerateDepthRealizable_iff`, `DegenerateDepthRealizable_mem_P`
* `mergeSort_sequence_countQueries_le`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Heap Parent Array for `completeKaryTree` -/

/-- `0`-indexed `k`-ary heap parent array on `n` vertices: vertex `0` maps to `0` and each
`v > 0` maps to `(v - 1) / k`. -/
@[expose] def heapParents (k n : ℕ) : List ℕ :=
  (List.range n).map fun v => if v == 0 then 0 else (v - 1) / k

/-- Length of `heapParents k n` is `n`. -/
theorem length_heapParents (k n : ℕ) : (heapParents k n).length = n := by
  simp [heapParents]

/-- `heapParents k n` is a valid parent array for `1 ≤ k` and `1 ≤ n`. -/
theorem isValidParentArray_heapParents {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsValidParentArray (heapParents k n) := by
  refine ⟨by simp [heapParents]; omega, ?_, ?_⟩
  · simp only [heapParents]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_map, List.getElem_range]
    rfl
  · intro i hi0 hi
    have hin : i < n := by simpa [heapParents] using hi
    simp only [heapParents]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hin]),
      List.getElem_map, List.getElem_range]
    simp only [Option.getD_some, beq_eq_false_iff_ne.mpr (by omega : i ≠ 0),
      Bool.false_eq_true, ↓reduceIte]
    exact heapParent_lt hk hi0

/-- Children of vertex `v` in `heapParents k n` are exactly the in-range heap children
`k * v + r + 1` (`0 ≤ r < k`). -/
theorem heapParents_children_filter {k n v : ℕ} (hk : 1 ≤ k) :
    ((List.range n).filter fun w => decide (v < w ∧ (heapParents k n).getD w 0 = v)) =
      (List.range k).filterMap fun r =>
        if k * v + r + 1 < n then some (k * v + r + 1) else none := by
  have h1 : ∀ m, m ≤ n →
      ((List.range m).filter fun w => decide (v < w ∧ (heapParents k n).getD w 0 = v)) =
      (List.range k).filterMap fun r =>
        if k * v + r + 1 < m then some (k * v + r + 1) else none := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.filter_nil]
      have hnil : ∀ rs : List ℕ, (rs.filterMap fun r =>
          if k * v + r + 1 < 0 then some (k * v + r + 1) else none) = [] := by
        intro rs; induction rs with | nil => rfl | cons _ _ _ => simp
      exact (hnil _).symm
    | succ m ihm =>
      intro hmn
      rw [List.range_succ, List.filter_append, ihm (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      have hm_lt : m < n := by omega
      have hget : (heapParents k n).getD m 0 = if m == 0 then 0 else (m - 1) / k := by
        simp only [heapParents]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hm_lt]),
          List.getElem_map, List.getElem_range]
        rfl
      rw [hget]
      by_cases hm_match : 0 < m ∧ (m - 1) / k = v
      · have hvm : v < m := by
          have := heapParent_lt hk hm_match.1
          rw [heapParent_eq_div] at this
          omega
        have hcond : decide (v < m ∧ (if m == 0 then 0 else (m - 1) / k) = v) = true := by
          simp [hvm, hm_match.2, beq_eq_false_iff_ne.mpr (by omega : m ≠ 0)]
        simp only [hcond, ↓reduceIte]
        set r₀ := (m - 1) % k
        have hr₀k : r₀ < k := Nat.mod_lt _ (by omega)
        have hmeq : k * v + r₀ + 1 = m := by
          have := Nat.div_add_mod (m - 1) k
          rw [hm_match.2] at this
          omega
        have hfm_step : ∀ j ≤ k,
            ((List.range j).filterMap fun r =>
              if k * v + r + 1 < m + 1 then some (k * v + r + 1) else none) =
            ((List.range j).filterMap fun r =>
              if k * v + r + 1 < m then some (k * v + r + 1) else none) ++
            (if r₀ < j then [m] else []) := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hjk
            rw [List.range_succ, List.filterMap_append, List.filterMap_append, ihj (by omega)]
            simp only [List.filterMap_cons, List.filterMap_nil]
            by_cases hjr : j = r₀
            · subst hjr
              simp only [hmeq, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, List.append_nil]
            · by_cases hlt : j < r₀
              · have h1' : k * v + j + 1 < m := by omega
                have h2' : k * v + j + 1 < m + 1 := by omega
                have h3' : ¬ (r₀ < j) := by omega
                have h4' : ¬ (r₀ < j + 1) := by omega
                simp [h1', h2', h3', h4']
              · have hgt : r₀ < j := by omega
                have h1' : ¬ (k * v + j + 1 < m) := by omega
                have h2' : ¬ (k * v + j + 1 < m + 1) := by omega
                have h4' : r₀ < j + 1 := by omega
                simp [h1', h2', hgt, h4']
        have hstep := hfm_step k le_rfl
        simp only [hr₀k, ↓reduceIte] at hstep
        exact hstep.symm
      · have hcond : decide (v < m ∧ (if m == 0 then 0 else (m - 1) / k) = v) = false := by
          rw [decide_eq_false_iff_not]
          rintro ⟨hvm, hpar⟩
          have hm0 : m ≠ 0 := by omega
          simp only [beq_eq_false_iff_ne.mpr hm0, Bool.false_eq_true, ↓reduceIte] at hpar
          exact hm_match ⟨by omega, hpar⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        symm
        apply List.filterMap_congr
        intro r hr
        have hrk : r < k := List.mem_range.mp hr
        have hne : k * v + r + 1 ≠ m := by
          intro heq
          apply hm_match
          refine ⟨by omega, ?_⟩
          have := heapParent_child (k := k) (i := v) hrk
          rw [heapParent_eq_div] at this
          rwa [heq] at this
        have hiff : (k * v + r + 1 < m + 1) ↔ (k * v + r + 1 < m) := by omega
        by_cases hlt : k * v + r + 1 < m
        · simp [hlt, hiff.mpr hlt]
        · simp [hlt, show ¬ (k * v + r + 1 < m + 1) by omega]
  exact h1 n le_rfl

/-- Decoding `heapParents k n` via `treeOfParents` produces `completeKaryTree k n` exactly. -/
theorem treeOfParents_heapParents {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    treeOfParents (heapParents k n) = completeKaryTree k n := by
  have haux : ∀ m v, n - v = m → v < n →
      treeOfParentsAux (heapParents k n) v = completeKarySubtree k n v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hm hv
      rw [treeOfParentsAux_eq (by rw [length_heapParents]; exact hv),
        completeKarySubtree_eq hk hv, length_heapParents]
      congr 1
      have hfm_eq : ∀ rs : List ℕ, (∀ w ∈ rs, w < n) →
          (rs.filterMap fun w =>
            if v < w ∧ w < n ∧ (heapParents k n).getD w 0 = v then
              some (treeOfParentsAux (heapParents k n) w) else none) =
          (rs.filter fun w => decide (v < w ∧ (heapParents k n).getD w 0 = v)).map
            (treeOfParentsAux (heapParents k n)) := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons w rs' ihr =>
          have hwn : w < n := hrs w List.mem_cons_self
          have hrs' : ∀ x ∈ rs', x < n := fun x hx => hrs x (List.mem_cons_of_mem w hx)
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hc : v < w ∧ (heapParents k n).getD w 0 = v
          · have hc' : v < w ∧ w < n ∧ (heapParents k n).getD w 0 = v := ⟨hc.1, hwn, hc.2⟩
            rw [decide_eq_true hc]
            simp only [hc', and_self, ↓reduceIte, List.map_cons, ihr hrs']
          · have hc' : ¬ (v < w ∧ w < n ∧ (heapParents k n).getD w 0 = v) :=
              fun h => hc ⟨h.1, h.2.2⟩
            simp only [hc', ↓reduceIte, decide_eq_false hc, Bool.false_eq_true, ihr hrs']
      rw [hfm_eq (List.range n) (fun _ hw => List.mem_range.mp hw),
        heapParents_children_filter hk]
      have hfm : ∀ rs : List ℕ, (∀ r ∈ rs, r < k) →
          ((rs.filterMap fun r =>
              if k * v + r + 1 < n then some (k * v + r + 1) else none).map
            (treeOfParentsAux (heapParents k n))) =
          rs.filterMap fun r =>
            if k * v + r + 1 < n then some (completeKarySubtree k n (k * v + r + 1)) else none := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons r rs ihr =>
          simp only [List.filterMap_cons]
          split_ifs with hlt
          · simp only [List.map_cons]
            have hvlt : v < k * v + r + 1 := by nlinarith
            rw [ih (n - (k * v + r + 1)) (by omega) (k * v + r + 1) rfl hlt,
              ihr fun x hx => hrs x (List.mem_cons_of_mem r hx)]
          · exact ihr fun x hx => hrs x (List.mem_cons_of_mem r hx)
      exact hfm (List.range k) fun _ hr => List.mem_range.mp hr
  rw [treeOfParents_eq_aux, completeKaryTree_eq_subtree]
  exact haux (n - 0) 0 rfl (by omega)

/-- `parentSizes (heapParents k n)` is a permutation of `(completeKaryTree k n).subtreeSizes`. -/
theorem parentSizes_heapParents_perm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (parentSizes (heapParents k n)).Perm (completeKaryTree k n).subtreeSizes := by
  have h := treeOfParents_subtreeSizes_perm (isValidParentArray_heapParents hk hn)
  rw [treeOfParents_heapParents hk hn] at h
  exact h.symm

/-- `parentHeights (heapParents k n)` is a permutation of `(completeKaryTree k n).heights`. -/
theorem parentHeights_heapParents_perm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (parentHeights (heapParents k n)).Perm (completeKaryTree k n).heights := by
  have h := treeOfParents_heights_perm (isValidParentArray_heapParents hk hn)
  rw [treeOfParents_heapParents hk hn] at h
  exact h.symm

/-- `parentDepths (heapParents k n)` is a permutation of `(completeKaryTree k n).depths`. -/
theorem parentDepths_heapParents_perm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (parentDepths (heapParents k n)).Perm (completeKaryTree k n).depths := by
  have h := treeOfParents_depths_perm (isValidParentArray_heapParents hk hn)
  rw [treeOfParents_heapParents hk hn] at h
  exact h.symm

/-- `parentSizeHeightDepths (heapParents k n)` is a permutation of
`(completeKaryTree k n).sizeHeightDepths`. -/
theorem parentSizeHeightDepths_heapParents_perm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (parentSizeHeightDepths (heapParents k n)).Perm (completeKaryTree k n).sizeHeightDepths := by
  have h := treeOfParents_sizeHeightDepths_perm (isValidParentArray_heapParents hk hn)
  rw [treeOfParents_heapParents hk hn] at h
  exact h.symm

/-- Unary division by a fixed positive constant `k` equals counting multiples `k * (j + 1) ≤ m`. -/
theorem div_eq_countP_range {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m / k = (List.range m).countP fun j => decide (k * (j + 1) ≤ m) := by
  rw [List.countP_eq_length_filter]
  have hfilt : ((List.range m).filter fun j => decide (k * (j + 1) ≤ m)) = List.range (m / k) := by
    have hnd1 : ((List.range m).filter fun j => decide (k * (j + 1) ≤ m)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hord1 : ((List.range m).filter fun j => decide (k * (j + 1) ≤ m)).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have hord2 : (List.range (m / k)).Pairwise (· < ·) := List.pairwise_lt_range
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.lt_asymm h1 h2 |>.elim) hord1 hord2
    refine (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr fun j => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hle⟩
      have h1 : j + 1 ≤ m / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    · intro hj
      have h1 : k * (j + 1) ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp (by omega : j + 1 ≤ m / k)
        linarith
      have h2 : j + 1 ≤ k * (j + 1) := Nat.le_mul_of_pos_left _ hk
      exact ⟨by omega, h1⟩
  rw [hfilt, List.length_range]

/-- `heapParents k` is computable in polynomial time from unary `n` (for `1 ≤ k`). -/
@[fun_prop]
theorem computableInPolyTime_heapParents {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime (heapParents k) encUnary (encList encUnary) := by
  have hdiv : ComputableInPolyTime (fun m : ℕ => m / k) encUnary encUnary := by
    have heq : (fun m : ℕ => m / k) =
        fun m => (List.range m).countP fun j => decide (k * (j + 1) ≤ m) :=
      funext (div_eq_countP_range hk)
    rw [heq]
    exact ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)
  unfold heapParents
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hv : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hv (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0)
    (hdiv.comp (ComputableInPolyTime.unary_sub' hv (ComputableInPolyTime.const 1)))

/-! ### Degenerate Trees (Paths) -/

/-- The unique degenerate tree (path) of height `n` (having `n + 1` nodes). -/
@[expose] def pathTree : ℕ → RootedTree
  | 0 => .node []
  | n + 1 => .node [pathTree n]

/-- Base equation `pathTree 0 = .node []`. -/
@[simp]
theorem pathTree_zero : pathTree 0 = .node [] := rfl

/-- Step equation `pathTree (n + 1) = .node [pathTree n]`. -/
theorem pathTree_succ (n : ℕ) : pathTree (n + 1) = .node [pathTree n] := rfl

/-- `pathTree n` is degenerate. -/
theorem pathTree_isDegenerate : ∀ n, (pathTree n).IsDegenerate
  | 0 => by simp [pathTree, RootedTree.IsDegenerate]
  | n + 1 => by
    rw [pathTree, RootedTree.IsDegenerate, RootedTree.isKary_node]
    exact ⟨by simp, fun c hc => by rw [List.mem_singleton.mp hc]; exact pathTree_isDegenerate n⟩

/-- `pathTree n` is `k`-ary for every `1 ≤ k`. -/
theorem pathTree_isKary {k : ℕ} (hk : 1 ≤ k) : ∀ n, (pathTree n).IsKary k
  | 0 => by simp [pathTree]
  | n + 1 => by
    rw [pathTree, RootedTree.isKary_node]
    exact ⟨by simpa using hk, fun c hc => by
      rw [List.mem_singleton.mp hc]; exact pathTree_isKary hk n⟩

/-- `pathTree n` has `n + 1` nodes. -/
theorem numNodes_pathTree : ∀ n, (pathTree n).numNodes = n + 1
  | 0 => by simp [pathTree]
  | n + 1 => by simp [pathTree, numNodes_pathTree n]; omega

/-- `pathTree n` has height `n`. -/
theorem height_pathTree : ∀ n, (pathTree n).height = n
  | 0 => by simp [pathTree]
  | n + 1 => by
    rw [pathTree, RootedTree.height_node_of_ne_nil (by simp), List.map_singleton,
      height_pathTree n, listMax_cons, listMax_nil]
    omega

/-- Every degenerate tree equals `pathTree (t.numNodes - 1)`. -/
theorem isDegenerate_eq_pathTree {t : RootedTree} (hd : t.IsDegenerate) :
    t = pathTree (t.numNodes - 1) := by
  induction t using RootedTree.ind with
  | h cs ih =>
    rw [RootedTree.isDegenerate_iff, RootedTree.isKary_node] at hd
    cases cs with
    | nil => simp
    | cons c cs' =>
      have hnil : cs' = [] := by
        have := hd.1; simp only [List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hc := ih c List.mem_cons_self (hd.2 c List.mem_cons_self)
      have hpos := RootedTree.numNodes_pos c
      simp only [RootedTree.numNodes_node, List.map_singleton, List.sum_singleton]
      rw [show 1 + c.numNodes - 1 = (c.numNodes - 1) + 1 by omega, pathTree]
      congr 1; exact List.cons.injEq .. |>.mpr ⟨hc, rfl⟩

/-- Exact `sizeHeightDepthsFrom` of `pathTree n`. -/
theorem sizeHeightDepthsFrom_pathTree (n d : ℕ) :
    (pathTree n).sizeHeightDepthsFrom d =
      (List.range (n + 1)).map fun j => (n + 1 - j, (n - j, d + j)) := by
  induction n generalizing d with
  | zero => simp [pathTree]
  | succ n ih =>
    have hnum : (RootedTree.node [pathTree n]).numNodes = n + 2 := numNodes_pathTree (n + 1)
    have hht : (RootedTree.node [pathTree n]).height = n + 1 := height_pathTree (n + 1)
    rw [pathTree, RootedTree.sizeHeightDepthsFrom_node, hnum, hht,
      List.flatMap_singleton, ih (d + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

/-- Subtree sizes of `pathTree n` permute `[1, ..., n + 1]`. -/
theorem subtreeSizes_pathTree_perm (n : ℕ) :
    (pathTree n).subtreeSizes.Perm ((List.range (n + 1)).map (· + 1)) := by
  induction n with
  | zero => simp [pathTree]
  | succ n ih =>
    have hnum : (RootedTree.node [pathTree n]).numNodes = n + 2 := numNodes_pathTree (n + 1)
    rw [pathTree, RootedTree.subtreeSizes_node, hnum, List.flatMap_singleton,
      List.range_succ, List.map_append, List.map_singleton]
    exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm

/-- Depths of `pathTree n` equal `List.range (n + 1)`. -/
theorem depths_pathTree (n : ℕ) : (pathTree n).depths = List.range (n + 1) := by
  have h := RootedTree.map_depth_sizeHeightDepths (pathTree n)
  rw [RootedTree.sizeHeightDepths_eq_sizeHeightDepthsFrom, sizeHeightDepthsFrom_pathTree,
    List.map_map] at h
  simpa [Function.comp_def] using h.symm

/-- Heights of `pathTree n` permute `List.range (n + 1)`. -/
theorem heights_pathTree_perm (n : ℕ) : (pathTree n).heights.Perm (List.range (n + 1)) := by
  induction n with
  | zero => simp [pathTree]
  | succ n ih =>
    have hht : (RootedTree.node [pathTree n]).height = n + 1 := height_pathTree (n + 1)
    rw [pathTree, RootedTree.heights_node, hht, List.flatMap_singleton, List.range_succ]
    exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm

/-! ### Section 3.2: Complete and Degenerate Subtree Sizes (`∈ P`) -/

/-- Exact characterization of `CompleteSubtreeSizeRealizable k` (Section 3.2). -/
theorem mem_completeSubtreeSizeRealizable_iff {k : ℕ} (hk : 1 ≤ k) (S : List ℕ) :
    S ∈ CompleteSubtreeSizeRealizable k ↔
      S ≠ [] ∧ (completeKaryTree k S.length).subtreeSizes.Perm S := by
  constructor
  · rintro ⟨t, ⟨_, ht⟩, hperm⟩
    have hlen : t.numNodes = S.length := by
      rw [← RootedTree.length_subtreeSizes]; exact hperm.length_eq
    have hne : S ≠ [] := by
      intro h; subst h; simp only [List.length_nil] at hlen
      have := RootedTree.numNodes_pos t; omega
    refine ⟨hne, ?_⟩
    rw [← hlen, ← ht]
    exact hperm
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero (by simpa using hne)
    exact ⟨completeKaryTree k S.length, ⟨hk, by rw [numNodes_completeKaryTree hk hpos]⟩, hperm⟩

/-- **Section 3.2**: Complete `k`-ary tree realization from subtree sizes is in `P`. -/
theorem CompleteSubtreeSizeRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    CompleteSubtreeSizeRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun S =>
    decide (0 < S.length) && checkPerm (parentSizes (heapParents k S.length)) S
  rw [mem_P]
  refine ⟨decideFn, ?_, fun S => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun S : List ℕ => decide (0 < S.length))
        encNatList encBool := by fun_prop
    have hps : ComputableInPolyTime (fun S : List ℕ => parentSizes (heapParents k S.length))
        encNatList encNatList :=
      computableInPolyTime_parentSizes.comp
        ((computableInPolyTime_heapParents hk).comp (by fun_prop))
    have hchk : ComputableInPolyTime
        (fun S : List ℕ => checkPerm (parentSizes (heapParents k S.length)) S)
        encNatList encBool :=
      (computableInPolyTime_checkPerm encNat).comp (hps.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    rw [mem_completeSubtreeSizeRealizable_iff hk]
    constructor
    · rintro ⟨hne, hperm⟩
      have hpos : 0 < S.length := List.length_pos_of_ne_nil hne
      exact ⟨hpos, (parentSizes_heapParents_perm hk hpos).trans hperm⟩
    · rintro ⟨hpos, hperm⟩
      exact ⟨List.ne_nil_of_length_pos hpos,
        (parentSizes_heapParents_perm hk hpos).symm.trans hperm⟩

/-- Exact characterization of `DegenerateSubtreeSizeRealizable` (Section 3.2):
`S` is nonempty and permutes `[1, 2, ..., |S|]`. -/
theorem mem_degenerateSubtreeSizeRealizable_iff (S : List ℕ) :
    S ∈ DegenerateSubtreeSizeRealizable ↔
      S ≠ [] ∧ ((List.range S.length).map (· + 1)).Perm S := by
  constructor
  · rintro ⟨t, hd, hperm⟩
    have hlen : t.numNodes = S.length := by
      rw [← RootedTree.length_subtreeSizes]; exact hperm.length_eq
    have hpos := RootedTree.numNodes_pos t
    have hne : S ≠ [] := by intro h; subst h; simp only [List.length_nil] at hlen; omega
    refine ⟨hne, ?_⟩
    rw [isDegenerate_eq_pathTree hd] at hperm
    have hp := subtreeSizes_pathTree_perm (t.numNodes - 1)
    rw [show t.numNodes - 1 + 1 = S.length by omega] at hp
    exact hp.symm.trans hperm
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ S.length := List.length_pos_of_ne_nil hne
    refine ⟨pathTree (S.length - 1), pathTree_isDegenerate _, ?_⟩
    have hp := subtreeSizes_pathTree_perm (S.length - 1)
    rw [show S.length - 1 + 1 = S.length by omega] at hp
    exact hp.trans hperm

/-- **Section 3.2**: Degenerate tree realization from subtree sizes is in `P`. -/
theorem DegenerateSubtreeSizeRealizable_mem_P :
    DegenerateSubtreeSizeRealizable ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun S =>
    decide (0 < S.length) && checkPerm ((List.range S.length).map (· + 1)) S
  rw [mem_P]
  refine ⟨decideFn, ?_, fun S => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun S : List ℕ => decide (0 < S.length))
        encNatList encBool := by fun_prop
    have hrng : ComputableInPolyTime (fun S : List ℕ => (List.range S.length).map (· + 1))
        encNatList encNatList :=
      (ComputableInPolyTime.map
        (ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary
          (ComputableInPolyTime.const 1))).comp (by fun_prop)
    have hchk : ComputableInPolyTime
        (fun S : List ℕ => checkPerm ((List.range S.length).map (· + 1)) S)
        encNatList encBool :=
      (computableInPolyTime_checkPerm encNat).comp (hrng.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    rw [mem_degenerateSubtreeSizeRealizable_iff]
    exact ⟨fun ⟨hn, hm⟩ => ⟨List.length_pos_of_ne_nil hn, hm⟩,
      fun ⟨hp, hm⟩ => ⟨List.ne_nil_of_length_pos hp, hm⟩⟩

/-! ### Section 4.1: Depth Sequence Realizability (`sect:depth`) -/

/-- Helper: build a canonical level-grouped parent array for any valid depth sequence `D`. -/
private def depthParentArray (k : ℕ) (D : List ℕ) : List ℕ :=
  let offset : ℕ → ℕ := fun d => ((List.range d).map fun j => D.count j).sum
  (List.range D.length).flatMap fun d =>
    (List.range (D.count d)).map fun pos =>
      if d == 0 then 0 else offset (d - 1) + pos / k

/-- Sum of `D.count j` over `j < M` equals `D.length` when every `x ∈ D` satisfies `x < M`. -/
theorem sum_count_range_eq_length {D : List ℕ} {M : ℕ} (hM : ∀ x ∈ D, x < M) :
    ((List.range M).map fun d => D.count d).sum = D.length := by
  induction D with
  | nil =>
    simp only [List.count_nil, List.length_nil]
    have : ((List.range M).map fun _ => 0) = List.replicate M 0 := by
      apply List.ext_getElem <;> simp
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
  | cons x xs ih =>
    have hx : x < M := hM x List.mem_cons_self
    rw [List.length_cons, ← ih fun y hy => hM y (List.mem_cons_of_mem x hy)]
    have hsplit : ∀ rs : List ℕ, rs.Nodup → x ∈ rs →
        (rs.map fun d => (x :: xs).count d).sum = (rs.map fun d => xs.count d).sum + 1 := by
      intro rs hnd hmem
      induction rs with
      | nil => simp at hmem
      | cons r rs ihr =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [List.count_cons_self]
          have hrest : (rs.map fun d => (x :: xs).count d) = rs.map fun d => xs.count d := by
            apply List.map_congr_left
            intro d hd
            have hne : x ≠ d := fun h => hnd.1 (h ▸ hd)
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
          rw [hrest]; omega
        · have hne : x ≠ r := fun h => hnd.1 (h ▸ hmem')
          rw [List.count_cons_of_ne hne, ihr hnd.2 hmem']; omega
    exact hsplit (List.range M) List.nodup_range (List.mem_range.mpr hx)

/-- If `D.count 0 = 1` and `∀ d, D.count (d + 1) ≤ k * D.count d`, every `x ∈ D` has
`x < D.length`. -/
private theorem mem_lt_length_of_depth_cond {k : ℕ} {D : List ℕ}
    (_h0 : D.count 0 = 1) (hstep : ∀ d, D.count (d + 1) ≤ k * D.count d) :
    ∀ x ∈ D, x < D.length := by
  intro x hx
  have hpos_le : ∀ d ≤ x, 1 ≤ D.count d := by
    intro d hdx
    by_contra hzero
    have hc0 : D.count d = 0 := by omega
    have hall0 : ∀ m, D.count (d + m) = 0 := by
      intro m
      induction m with
      | zero => simpa using hc0
      | succ m ihm =>
        have h1 := hstep (d + m)
        rw [ihm, Nat.mul_zero] at h1
        have h2 : D.count (d + (m + 1)) ≤ 0 := by simpa [Nat.add_assoc] using h1
        exact Nat.eq_zero_of_le_zero h2
    have hx0 : D.count x = 0 := by
      have := hall0 (x - d)
      rwa [show d + (x - d) = x by omega] at this
    have hxp : 0 < D.count x := List.count_pos_iff.mpr hx
    omega
  have hsum : ((List.range (x + 1)).map fun d => D.count d).sum ≤ D.length := by
    have hsub : ∀ (L rs : List ℕ), rs.Nodup → (rs.map fun d => L.count d).sum ≤ L.length := by
      intro L
      induction L with
      | nil =>
        intro rs _
        have : (rs.map fun _ => 0) = List.replicate rs.length 0 := by
          apply List.ext_getElem <;> simp
        simp [this]
      | cons a t iht =>
        intro rs hnd
        by_cases ha : a ∈ rs
        · have hstep' : (rs.map fun d => (a :: t).count d).sum =
              (rs.map fun d => t.count d).sum + 1 := by
            clear iht
            induction rs with
            | nil => simp at ha
            | cons r rs ihr =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp ha with rfl | ha'
              · rw [List.count_cons_self]
                have hrest : (rs.map fun d => (a :: t).count d) = rs.map fun d => t.count d := by
                  apply List.map_congr_left
                  intro d hd
                  have hne : a ≠ d := fun h => hnd.1 (h ▸ hd)
                  simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
                rw [hrest]; omega
              · have hne : a ≠ r := fun h => hnd.1 (h ▸ ha')
                rw [List.count_cons_of_ne hne, ihr hnd.2 ha']; omega
          rw [hstep', List.length_cons]
          exact Nat.add_le_add_right (iht rs hnd) 1
        · have hsame : (rs.map fun d => (a :: t).count d) = rs.map fun d => t.count d := by
            apply List.map_congr_left
            intro d hd
            have hne : a ≠ d := fun h => ha (h ▸ hd)
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
          rw [hsame, List.length_cons]
          exact (iht rs hnd).trans (Nat.le_succ _)
    exact hsub D (List.range (x + 1)) List.nodup_range
  have hge : x + 1 ≤ ((List.range (x + 1)).map fun d => D.count d).sum := by
    have haux : ∀ m ≤ x + 1, m ≤ ((List.range m).map fun d => D.count d).sum := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have h1 := hpos_le m (by omega)
        have h2 := ihm (by omega)
        omega
    exact haux (x + 1) le_rfl
  omega

/-- Constructive tree builder from a valid depth sequence `D`: returns a `k`-ary tree realizing
`D`, which is automatically full `k`-ary whenever `∀ d, k ∣ D.count (d + 1)`. -/
private theorem exists_tree_of_depth_cond {k : ℕ} (hk : 1 ≤ k) {D : List ℕ}
    (h0 : D.count 0 = 1) (hstep : ∀ d, D.count (d + 1) ≤ k * D.count d) :
    ∃ t : RootedTree, t.IsKary k ∧ t.depths.Perm D ∧
      ((∀ d, k ∣ D.count (d + 1)) → t.IsFullKary k) := by
  have hlt : ∀ x ∈ D, x < D.length := mem_lt_length_of_depth_cond h0 hstep
  let offset : ℕ → ℕ := fun d => ((List.range d).map fun j => D.count j).sum
  let p := depthParentArray k D
  have hoff_succ : ∀ d, offset (d + 1) = offset d + D.count d := fun d => by
    simp [offset, List.range_succ]
  have hoff_mono : ∀ a b, a ≤ b → offset a ≤ offset b := by
    intro a b hab
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    induction m with
    | zero => simp
    | succ m ihm => rw [← Nat.add_assoc, hoff_succ]; omega
  have hlen_p : p.length = D.length := by
    simp only [p, depthParentArray, List.length_flatMap, List.length_map, List.length_range]
    exact sum_count_range_eq_length hlt
  have hpos_len : 1 ≤ D.length := by
    have : 0 < D.count 0 := by omega
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.count_pos_iff.mp this))
  have hget_block : ∀ d < D.length, ∀ pos < D.count d,
      p.getD (offset d + pos) 0 = if d == 0 then 0 else offset (d - 1) + pos / k := by
    intro d hd pos hpos
    have haux : ∀ m ≤ D.length, ∀ d' < m, ∀ pos' < D.count d',
        ((List.range m).flatMap fun j =>
          (List.range (D.count j)).map fun r =>
            if j == 0 then 0 else offset (j - 1) + r / k).getD (offset d' + pos') 0 =
        if d' == 0 then 0 else offset (d' - 1) + pos' / k := by
      intro m
      induction m with
      | zero => intro _ _ hd'; exact absurd hd' (Nat.not_lt_zero _)
      | succ m ihm =>
        intro hm d' hd' pos' hpos'
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlen_left : ((List.range m).flatMap fun j =>
            (List.range (D.count j)).map fun r =>
              if j == 0 then 0 else offset (j - 1) + r / k).length = offset m := by
          simp [offset, List.length_flatMap]
        by_cases hdm : d' < m
        · have hidx_lt : offset d' + pos' < offset m := by
            have h1 : offset (d' + 1) ≤ offset m := hoff_mono _ _ hdm
            rw [hoff_succ] at h1; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          rw [← List.getD_eq_getElem?_getD]
          exact ihm (by omega) d' hdm pos' hpos'
        · have hdeq : d' = m := by omega
          subst hdeq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_left,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hpos']),
            List.getElem_map, List.getElem_range]
          rfl
    exact haux D.length le_rfl d hd pos hpos
  have hlocate : ∀ v < D.length, ∃ d < D.length, ∃ pos < D.count d, v = offset d + pos := by
    intro v hv
    have haux : ∀ m ≤ D.length, v < offset m →
        ∃ d < m, ∃ pos < D.count d, v = offset d + pos := by
      intro m
      induction m with
      | zero => intro _ h; simp [offset] at h
      | succ m ihm =>
        intro hm hltm
        by_cases hlt' : v < offset m
        · obtain ⟨d, hdm, pos, hpos, hv'⟩ := ihm (by omega) hlt'
          exact ⟨d, Nat.lt_succ_of_lt hdm, pos, hpos, hv'⟩
        · rw [hoff_succ] at hltm
          exact ⟨m, Nat.lt_succ_self m, v - offset m, by omega, by omega⟩
    exact haux D.length le_rfl (by simpa [offset, sum_count_range_eq_length hlt] using hv)
  have hvalid : IsValidParentArray p := by
    refine ⟨by omega, ?_, ?_⟩
    · have h0' := hget_block 0 hpos_len 0 (by omega)
      simpa [offset] using h0'
    · intro i hi0 hi
      have hil : i < D.length := by omega
      obtain ⟨d, hd, pos, hpos, rfl⟩ := hlocate i hil
      rw [hget_block d hd pos hpos]
      have hd0 : d ≠ 0 := by
        intro h; subst h; simp only [offset, List.range_zero, List.map_nil, List.sum_nil] at hi0
        omega
      simp only [beq_eq_false_iff_ne.mpr hd0, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : pos / k < D.count (d - 1) := by
        have hs := hstep (d - 1)
        rw [show d - 1 + 1 = d by omega] at hs
        exact Nat.div_lt_of_lt_mul (by omega)
      have h1 : offset (d - 1) + D.count (d - 1) = offset d := by
        rw [← hoff_succ, show d - 1 + 1 = d by omega]
      omega
  have hdepth_block : ∀ d < D.length, ∀ pos < D.count d, parentDepth p (offset d + pos) = d := by
    intro d
    induction d with
    | zero =>
      intro _ pos hpos
      have hp0 : pos = 0 := by omega
      subst hp0
      have h0eq : offset 0 + 0 = 0 := by simp [offset]
      rw [h0eq]
      exact parentDepth_zero hvalid
    | succ d ih =>
      intro hd pos hpos
      have hne0 : offset (d + 1) + pos ≠ 0 := by
        have h1 := hoff_mono 1 (d + 1) (by omega)
        have hoff1 : offset 1 = 1 := by simp [offset, h0]
        omega
      have hlt_len : offset (d + 1) + pos < p.length := by
        have h1 : offset (d + 1) + D.count (d + 1) = offset (d + 2) := (hoff_succ (d + 1)).symm
        have h2 : offset (d + 2) ≤ offset D.length := hoff_mono _ _ (by omega)
        have h3 : offset D.length = D.length := sum_count_range_eq_length hlt
        omega
      rw [parentDepth_pos hvalid (by omega) hlt_len, hget_block (d + 1) hd pos hpos]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel]
      have hdiv_lt : pos / k < D.count d := Nat.div_lt_of_lt_mul (by have := hstep d; omega)
      rw [ih (by omega) (pos / k) hdiv_lt]
  have hdepths_perm : (treeOfParents p).depths.Perm D := by
    refine (treeOfParents_depths_perm hvalid).trans ?_
    have hpd_eq : parentDepths p = (List.range D.length).flatMap fun d =>
        List.replicate (D.count d) d := by
      apply List.ext_getElem
      · simp only [length_parentDepths, List.length_flatMap, List.length_replicate, hlen_p]
        exact (sum_count_range_eq_length hlt).symm
      · intro i hi _
        have hil : i < D.length := by simpa [length_parentDepths, hlen_p] using hi
        rw [getElem_parentDepths p i hi]
        obtain ⟨d, hd, pos, hpos, rfl⟩ := hlocate i hil
        rw [hdepth_block d hd pos hpos]
        have hget_rep : ∀ m ≤ D.length, ∀ d' < m, ∀ pos' < D.count d',
            ((List.range m).flatMap fun j => List.replicate (D.count j) j).getD
              (offset d' + pos') 0 = d' := by
          intro m
          induction m with
          | zero => intro _ _ hd'; exact absurd hd' (Nat.not_lt_zero _)
          | succ m ihm =>
            intro hm d' hd' pos' hpos'
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            have hlenL : ((List.range m).flatMap fun j => List.replicate (D.count j) j).length =
                offset m := by simp [offset, List.length_flatMap]
            by_cases hdm : d' < m
            · have hidx : offset d' + pos' < offset m := by
                have := hoff_mono (d' + 1) m hdm; rw [hoff_succ] at this; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              exact ihm (by omega) d' hdm pos' hpos'
            · have hdeq : d' = m := by omega
              subst hdeq
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenL,
                Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hpos']),
                List.getElem_replicate]
              rfl
        have hr := hget_rep D.length le_rfl d hd pos hpos
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
          rw [List.length_flatMap]; simp only [List.length_replicate]
          rw [sum_count_range_eq_length hlt]; exact hil)] at hr
        exact hr.symm
    rw [hpd_eq, List.perm_iff_count]
    intro x
    rw [count_flatMap_eq_sum]
    by_cases hxl : x < D.length
    · rw [sum_ite_eq_single (a := x) List.nodup_range]
      · simp [hxl]
      · intro d _ hne
        rw [List.count_replicate]; simp [beq_eq_false_iff_ne.mpr hne]
    · have hnot : x ∉ D := fun hm => hxl (hlt x hm)
      rw [List.count_eq_zero.mpr hnot]
      have h0s : ((List.range D.length).map fun d => (List.replicate (D.count d) d).count x) =
          List.replicate D.length 0 := by
        apply List.ext_getElem
        · simp
        · intro d hd _
          have hdl : d < D.length := by simpa using hd
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
            List.count_replicate]
          simp [beq_eq_false_iff_ne.mpr (by omega : d ≠ x)]
      rw [h0s, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
  have hchild_cnt : ∀ d < D.length, ∀ j < D.count d,
      parentChildCount p (offset d + j) =
        min k (D.count (d + 1) - k * j) := by
    intro d hd j hj
    have htot : offset D.length = D.length := sum_count_range_eq_length hlt
    have hu_lt : offset d + j < D.length := by
      have h1 : offset (d + 1) ≤ offset D.length := hoff_mono _ _ (by omega)
      rw [hoff_succ, htot] at h1; omega
    rw [parentChildCount_eq_countP, List.countP_eq_length_filter, hlen_p]
    have hfilt : ((List.range D.length).filter fun w =>
          decide (offset d + j < w ∧ p.getD w 0 = offset d + j)) =
        (List.range (min k (D.count (d + 1) - k * j))).map fun r =>
          offset (d + 1) + (k * j + r) := by
      have hnd1 : ((List.range D.length).filter fun w =>
          decide (offset d + j < w ∧ p.getD w 0 = offset d + j)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hord1 : ((List.range D.length).filter fun w =>
          decide (offset d + j < w ∧ p.getD w 0 = offset d + j)).Pairwise (· < ·) :=
        List.Pairwise.filter _ List.pairwise_lt_range
      have hord2 : ((List.range (min k (D.count (d + 1) - k * j))).map fun r =>
          offset (d + 1) + (k * j + r)).Pairwise (· < ·) :=
        List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
      have hnd2 : ((List.range (min k (D.count (d + 1) - k * j))).map fun r =>
          offset (d + 1) + (k * j + r)).Nodup :=
        List.Nodup.map (fun _ _ h => by omega) List.nodup_range
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (Nat.lt_asymm h1 h2).elim) hord1 hord2
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun w => ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨hwl, hwgt, hpw⟩
        obtain ⟨dw, hdw, pos, hpos, rfl⟩ := hlocate w hwl
        rw [hget_block dw hdw pos hpos] at hpw
        have hdw0 : dw ≠ 0 := by
          intro h; subst h; simp only [offset, List.range_zero, List.map_nil, List.sum_nil] at hwgt
          omega
        simp only [beq_eq_false_iff_ne.mpr hdw0, Bool.false_eq_true, ↓reduceIte] at hpw
        have hdiv_lt : pos / k < D.count (dw - 1) := by
          have hs := hstep (dw - 1)
          rw [show dw - 1 + 1 = dw by omega] at hs
          exact Nat.div_lt_of_lt_mul (by omega)
        have hdw_eq : dw - 1 = d := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · have h1 : offset ((dw - 1) + 1) ≤ offset d := hoff_mono _ _ hlt'
            rw [hoff_succ] at h1
            have h2 : offset (dw - 1) + pos / k < offset (dw - 1) + D.count (dw - 1) :=
              Nat.add_lt_add_left hdiv_lt _
            omega
          · have h1 : offset (d + 1) ≤ offset (dw - 1) := hoff_mono _ _ hgt'
            rw [hoff_succ] at h1
            have h2 : offset d + j < offset d + D.count d := Nat.add_lt_add_left hj _
            have h3 : offset (dw - 1) ≤ offset (dw - 1) + pos / k := Nat.le_add_right _ _
            omega
        have hdw' : dw = d + 1 := by omega
        subst hdw'
        simp only [Nat.add_sub_cancel] at hpw
        have hdiv_eq : pos / k = j := by omega
        refine ⟨pos % k, ?_, ?_⟩
        · have hmod := Nat.mod_lt pos (by omega : 0 < k)
          have hdm := Nat.div_add_mod pos k
          rw [hdiv_eq] at hdm
          omega
        · have hdm := Nat.div_add_mod pos k
          rw [hdiv_eq] at hdm
          omega
      · rintro ⟨r, hr, rfl⟩
        have hpos_lt : k * j + r < D.count (d + 1) := by omega
        have hd1_lt : d + 1 < D.length := by
          have hmem : d + 1 ∈ D := List.count_pos_iff.mp (by omega)
          exact hlt (d + 1) hmem
        have hwl : offset (d + 1) + (k * j + r) < D.length := by
          have h1 : offset (d + 2) ≤ offset D.length := hoff_mono _ _ (by omega)
          rw [hoff_succ, htot] at h1; omega
        have hwgt : offset d + j < offset (d + 1) + (k * j + r) := by
          rw [hoff_succ]; omega
        refine ⟨hwl, hwgt, ?_⟩
        rw [hget_block (d + 1) hd1_lt (k * j + r) hpos_lt]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
          Nat.add_sub_cancel]
        have hrk : r < k := by omega
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrk, Nat.add_zero]
    rw [hfilt, List.length_map, List.length_range]
  refine ⟨treeOfParents p, ?_, hdepths_perm, ?_⟩
  · rw [treeOfParents_isKary_iff hvalid]
    intro u hu
    obtain ⟨d, hd, j, hj, rfl⟩ := hlocate u (by omega)
    rw [hchild_cnt d hd j hj]
    exact Nat.min_le_left _ _
  · intro hdvd
    rw [treeOfParents_isFullKary_iff hvalid]
    intro u hu
    obtain ⟨d, hd, j, hj, rfl⟩ := hlocate u (by omega)
    rw [hchild_cnt d hd j hj]
    obtain ⟨q, hq⟩ := hdvd d
    rw [hq]
    by_cases hjq : j < q
    · right
      have : k ≤ k * q - k * j := by
        have hmul : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hjq
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      exact Nat.min_eq_left this
    · left
      have : k * q ≤ k * j := Nat.mul_le_mul_left k (by omega)
      simp [Nat.sub_eq_zero_of_le this]

/-- Exact characterization of `DepthRealizable k` (Section 4.1, Eq. `eq:depth-condition`):
`C_0 = 1` and `C_{d+1} ≤ k * C_d` for all `d`. -/
theorem mem_depthRealizable_iff {k : ℕ} (hk : 1 ≤ k) (D : List ℕ) :
    D ∈ DepthRealizable k ↔ D.count 0 = 1 ∧ ∀ d, D.count (d + 1) ≤ k * D.count d := by
  constructor
  · rintro ⟨t, htK, hperm⟩
    refine ⟨by rw [← hperm.count_eq]; exact RootedTree.count_zero_depths t, fun d => ?_⟩
    rw [← hperm.count_eq, ← hperm.count_eq]
    exact RootedTree.count_depths_succ_le htK d
  · rintro ⟨h0, hstep⟩
    obtain ⟨t, htK, hperm, _⟩ := exists_tree_of_depth_cond hk h0 hstep
    exact ⟨t, htK, hperm⟩

/-- **Section 4.1**: Realizing a `k`-ary tree from a depth sequence is in `P`. -/
theorem DepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) : DepthRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun D =>
    (D.all fun x => decide (x < D.length)) &&
    (D.count 0 == 1) &&
    ((List.range D.length).all fun d => decide (D.count (d + 1) ≤ k * D.count d))
  rw [mem_P]
  refine ⟨decideFn, ?_, fun D => ?_⟩
  · unfold decideFn
    have h1 : ComputableInPolyTime (fun D : List ℕ => D.all fun x => decide (x < D.length))
        encNatList encBool :=
      ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNatList encNat)
          (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
    have h2 : ComputableInPolyTime (fun D : List ℕ => D.count 0 == 1) encNatList encBool :=
      ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.countWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const 1)
    have h3 : ComputableInPolyTime
        (fun D : List ℕ =>
          (List.range D.length).all fun d => decide (D.count (d + 1) ≤ k * D.count d))
        encNatList encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hd1 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count (q.2 + 1))
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encNatList encUnary)
              (ComputableInPolyTime.const 1)))
      have hd0 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count q.2)
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNatList encUnary))
      have hmul : ComputableInPolyTime (fun q : List ℕ × ℕ => k * q.1.count q.2)
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hd0
      exact ComputableInPolyTime.unary_le' hd1 hmul
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  · simp only [decideFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range]
    rw [mem_depthRealizable_iff hk]
    constructor
    · rintro ⟨h0, hstep⟩
      exact ⟨⟨mem_lt_length_of_depth_cond h0 hstep, h0⟩, fun d _ => hstep d⟩
    · rintro ⟨⟨hlt, h0⟩, hstep⟩
      refine ⟨h0, fun d => ?_⟩
      by_cases hd : d < D.length
      · exact hstep d hd
      · have hnot : d + 1 ∉ D := fun hm => by have := hlt (d + 1) hm; omega
        rw [List.count_eq_zero.mpr hnot]; exact Nat.zero_le _

/-- Exact characterization of `FullDepthRealizable k` (Section 4.1):
`C_0 = 1`, `C_{d+1} ≤ k * C_d`, and `k ∣ C_{d+1}` for all `d` (note `d ≥ 1` rather than `d = 0`). -/
theorem mem_fullDepthRealizable_iff {k : ℕ} (hk : 1 ≤ k) (D : List ℕ) :
    D ∈ FullDepthRealizable k ↔
      D.count 0 = 1 ∧ (∀ d, D.count (d + 1) ≤ k * D.count d) ∧ (∀ d, k ∣ D.count (d + 1)) := by
  constructor
  · rintro ⟨t, htF, hperm⟩
    refine ⟨by rw [← hperm.count_eq]; exact RootedTree.count_zero_depths t,
      fun d => by
        rw [← hperm.count_eq, ← hperm.count_eq]
        exact RootedTree.count_depths_succ_le (RootedTree.IsFullKary.isKary htF) d,
      fun d => by
        rw [← hperm.count_eq]
        exact RootedTree.dvd_count_depths_succ htF d⟩
  · rintro ⟨h0, hstep, hdvd⟩
    obtain ⟨t, _, hperm, hfull⟩ := exists_tree_of_depth_cond hk h0 hstep
    exact ⟨t, hfull hdvd, hperm⟩

/-- **Case-1 Formalization Note (Section 4.1, L686–687)**:
The paper states the full `k`-ary depth condition as `K | C_d` for all `d`, which literally
includes `d = 0`. For every `k ≥ 2`, a non-trivial full `k`-ary tree (root with `k` leaf children)
has `C_0 = 1`, which is not divisible by `k`; divisibility holds for all `d ≥ 1`
(`mem_fullDepthRealizable_iff`). -/
theorem depth_full_divisibility_at_zero_counterexample {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : RootedTree, t.IsFullKary k ∧ 1 < t.numNodes ∧ ¬ (k ∣ t.depths.count 0) := by
  refine ⟨.node (List.replicate k (.node [])), ?_, ?_, ?_⟩
  · rw [RootedTree.isFullKary_node]
    exact ⟨Or.inr (List.length_replicate), fun c hc => by
      rw [List.eq_of_mem_replicate hc]; simp⟩
  · simp [RootedTree.numNodes_node]; omega
  · rw [RootedTree.count_zero_depths]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Section 4.1**: Realizing a full `k`-ary tree from a depth sequence is in `P`. -/
theorem FullDepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) : FullDepthRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun D =>
    (D.all fun x => decide (x < D.length)) &&
    (D.count 0 == 1) &&
    ((List.range D.length).all fun d =>
      decide (D.count (d + 1) ≤ k * D.count d) &&
      (D.count (d + 1) == k * ((D.count (d + 1)) / k)))
  rw [mem_P]
  refine ⟨decideFn, ?_, fun D => ?_⟩
  · unfold decideFn
    have hdiv : ComputableInPolyTime (fun m : ℕ => m / k) encUnary encUnary := by
      have heq : (fun m : ℕ => m / k) =
          fun m => (List.range m).countP fun j => decide (k * (j + 1) ≤ m) :=
        funext (div_eq_countP_range hk)
      rw [heq]
      exact ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)
    have h1 : ComputableInPolyTime (fun D : List ℕ => D.all fun x => decide (x < D.length))
        encNatList encBool :=
      ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNatList encNat)
          (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
    have h2 : ComputableInPolyTime (fun D : List ℕ => D.count 0 == 1) encNatList encBool :=
      ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.countWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const 1)
    have h3 : ComputableInPolyTime
        (fun D : List ℕ =>
          (List.range D.length).all fun d =>
            decide (D.count (d + 1) ≤ k * D.count d) &&
            (D.count (d + 1) == k * ((D.count (d + 1)) / k)))
        encNatList encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hd1 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count (q.2 + 1))
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encNatList encUnary)
              (ComputableInPolyTime.const 1)))
      have hd0 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.count q.2)
          (encPair encNatList encUnary) encUnary :=
        ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst encNatList encUnary)
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNatList encUnary))
      have hle := ComputableInPolyTime.unary_le' hd1
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) hd0)
      have hmul_div :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) (hdiv.comp' hd1)
      have heq_dvd := ComputableInPolyTime.unary_beq hd1 hmul_div
      exact ComputableInPolyTime.bool_and.comp (hle.prod heq_dvd)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  · simp only [decideFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range]
    rw [mem_fullDepthRealizable_iff hk]
    constructor
    · rintro ⟨h0, hstep, hdvd⟩
      refine ⟨⟨mem_lt_length_of_depth_cond h0 hstep, h0⟩, fun d _ => ⟨hstep d, ?_⟩⟩
      obtain ⟨q, hq⟩ := hdvd d
      rw [hq, Nat.mul_div_cancel_left q (by omega)]
    · rintro ⟨⟨hlt, h0⟩, hall⟩
      refine ⟨h0, fun d => ?_, fun d => ?_⟩
      · by_cases hd : d < D.length
        · exact (hall d hd).1
        · have hnot : d + 1 ∉ D := fun hm => by have := hlt (d + 1) hm; omega
          rw [List.count_eq_zero.mpr hnot]; exact Nat.zero_le _
      · by_cases hd : d < D.length
        · exact ⟨D.count (d + 1) / k, (hall d hd).2⟩
        · have hnot : d + 1 ∉ D := fun hm => by have := hlt (d + 1) hm; omega
          rw [List.count_eq_zero.mpr hnot]; exact dvd_zero k

/-- Exact characterization of `CompleteDepthRealizable k` (Section 4.1):
`C_0 = 1`, `C_{d+1} = k * C_d` for all `d < listMax D - 1`, and `C_{d+1} ≤ k * C_d` for
`d = listMax D - 1` (equivalently `D ≠ []` and `(completeKaryTree k D.length).depths.Perm D`). -/
theorem mem_completeDepthRealizable_iff {k : ℕ} (hk : 1 ≤ k) (D : List ℕ) :
    D ∈ CompleteDepthRealizable k ↔
      D.count 0 = 1 ∧
      (∀ d < listMax D,
        (d + 1 < listMax D → D.count (d + 1) = k * D.count d) ∧
        (d + 1 = listMax D → D.count (d + 1) ≤ k * D.count d)) := by
  have heq_tree : D ∈ CompleteDepthRealizable k ↔
      D ≠ [] ∧ (completeKaryTree k D.length).depths.Perm D := by
    constructor
    · rintro ⟨t, ⟨_, ht⟩, hperm⟩
      have hlen : t.numNodes = D.length := by
        rw [← RootedTree.length_depths]; exact hperm.length_eq
      have hne : D ≠ [] := by
        intro h; subst h; simp only [List.length_nil] at hlen
        have := RootedTree.numNodes_pos t; omega
      exact ⟨hne, by rw [← hlen, ← ht]; exact hperm⟩
    · rintro ⟨hne, hperm⟩
      have hpos : 1 ≤ D.length := List.length_pos_of_ne_nil hne
      exact ⟨completeKaryTree k D.length, ⟨hk, by rw [numNodes_completeKaryTree hk hpos]⟩, hperm⟩
  rw [heq_tree]
  constructor
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ D.length := List.length_pos_of_ne_nil hne
    have hmax_eq : listMax D = (completeKaryTree k D.length).height := by
      rw [← RootedTree.listMax_depths]
      apply le_antisymm
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mpr hx)
      · rw [listMax_le_iff]; intro x hx; exact le_listMax_of_mem (hperm.mem_iff.mp hx)
    obtain ⟨hlo, hhi⟩ := (height_completeKaryTree_eq_iff hk hpos).mp hmax_eq.symm
    have hcnt : ∀ d, D.count d = min D.length (geomSum k (d + 1)) - min D.length (geomSum k d) := by
      intro d
      rw [← hperm.count_eq, count_depths_completeKaryTree hk hpos d]
    refine ⟨by rw [← hperm.count_eq]; exact RootedTree.count_zero_depths _, fun d hd => ?_⟩
    have hpow_d : D.count d = k ^ d := by
      rw [hcnt d]
      have h1 : geomSum k (d + 1) ≤ geomSum k (listMax D) := geomSum_mono k hd
      have h2 : geomSum k d ≤ geomSum k (d + 1) := geomSum_mono k (Nat.le_succ d)
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), geomSum_succ,
        Nat.add_sub_cancel_left]
    constructor
    · intro hd1
      rw [hpow_d, hcnt (d + 1)]
      have h1 : geomSum k (d + 1 + 1) ≤ geomSum k (listMax D) := geomSum_mono k hd1
      have h2 : geomSum k (d + 1) ≤ geomSum k (d + 1 + 1) := geomSum_mono k (Nat.le_succ _)
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), geomSum_succ,
        Nat.add_sub_cancel_left, pow_succ']
    · intro _
      rw [hpow_d, hcnt (d + 1)]
      have h1 : geomSum k (d + 1) ≤ D.length := by
        have h1' : geomSum k (d + 1) ≤ geomSum k (listMax D) := geomSum_mono k hd
        omega
      rw [Nat.min_eq_right h1]
      have h2 : min D.length (geomSum k (d + 1 + 1)) ≤ geomSum k (d + 1 + 1) := Nat.min_le_right _ _
      have h3 : geomSum k (d + 1 + 1) = geomSum k (d + 1) + k * k ^ d := by
        rw [geomSum_succ, pow_succ']
      omega
  · rintro ⟨h0, hcond⟩
    have hne : D ≠ [] := List.ne_nil_of_mem (List.count_pos_iff.mp (by omega : 0 < D.count 0))
    have hpos : 1 ≤ D.length := List.length_pos_of_ne_nil hne
    set H := listMax D
    have hpow : ∀ d < H, D.count d = k ^ d := by
      intro d
      induction d with
      | zero => intro _; simpa using h0
      | succ d ih =>
        intro hd
        have h1 := (hcond d (by omega)).1 hd
        rw [h1, ih (by omega), pow_succ']
    have hH_pos : 0 < D.count H := List.count_pos_iff.mpr (listMax_mem_of_ne_nil hne)
    have hH_le : D.count H ≤ k ^ H := by
      cases hH : H with
      | zero => simp [h0]
      | succ m =>
        have h1 := (hcond m (by omega)).2 (by omega)
        rw [hpow m (by omega), ← pow_succ'] at h1
        exact h1
    have hgt0 : ∀ d, H < d → D.count d = 0 := fun d hd =>
      List.count_eq_zero.mpr fun hm => by have := le_listMax_of_mem hm; omega
    have hlen_eq : D.length = geomSum k H + D.count H := by
      have hlt_all : ∀ x ∈ D, x < H + 1 := fun x hx =>
        Nat.lt_succ_of_le (le_listMax_of_mem hx)
      rw [← sum_count_range_eq_length hlt_all, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      congr 1
      have haux : ∀ m ≤ H, ((List.range m).map fun d => D.count d).sum = geomSum k m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, geomSum_succ, ihm (by omega), hpow m (by omega)]
      exact haux H le_rfl
    refine ⟨hne, ?_⟩
    rw [List.perm_iff_count]
    intro d
    rw [count_depths_completeKaryTree hk hpos d]
    by_cases hltH : d < H
    · have h1 : geomSum k (d + 1) ≤ geomSum k H := geomSum_mono k hltH
      have h2 : geomSum k d ≤ geomSum k (d + 1) := geomSum_mono k (Nat.le_succ d)
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), geomSum_succ,
        Nat.add_sub_cancel_left, hpow d hltH]
    · by_cases heqH : d = H
      · subst heqH
        rw [Nat.min_eq_right (by omega : geomSum k H ≤ D.length)]
        have hle1 : D.length ≤ geomSum k (H + 1) := by rw [geomSum_succ]; omega
        rw [Nat.min_eq_left hle1]; omega
      · have hgtH : H < d := by omega
        have h1 : D.length ≤ geomSum k d := by
          have : geomSum k (H + 1) ≤ geomSum k d := geomSum_mono k hgtH
          rw [geomSum_succ] at this; omega
        have h2 : D.length ≤ geomSum k (d + 1) := h1.trans (geomSum_mono k (Nat.le_succ d))
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.sub_self, hgt0 d hgtH]

/-- **Section 4.1**: Complete `k`-ary tree realization from depths is in `P`. -/
theorem CompleteDepthRealizable_mem_P {k : ℕ} (hk : 1 ≤ k) :
    CompleteDepthRealizable k ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun D =>
    decide (0 < D.length) && checkPerm (parentDepths (heapParents k D.length)) D
  rw [mem_P]
  refine ⟨decideFn, ?_, fun D => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun D : List ℕ => decide (0 < D.length))
        encNatList encBool := by fun_prop
    have hpd : ComputableInPolyTime (fun D : List ℕ => parentDepths (heapParents k D.length))
        encNatList encNatList :=
      computableInPolyTime_parentDepths.comp
        ((computableInPolyTime_heapParents hk).comp (by fun_prop))
    have hchk : ComputableInPolyTime
        (fun D : List ℕ => checkPerm (parentDepths (heapParents k D.length)) D)
        encNatList encBool :=
      (computableInPolyTime_checkPerm encNat).comp (hpd.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    constructor
    · rintro ⟨t, ⟨_, ht⟩, hperm⟩
      have hlen : t.numNodes = D.length := by
        rw [← RootedTree.length_depths]; exact hperm.length_eq
      have hpos : 0 < D.length := by rw [← hlen]; exact RootedTree.numNodes_pos t
      refine ⟨hpos, (parentDepths_heapParents_perm hk hpos).trans ?_⟩
      rw [← hlen, ← ht]; exact hperm
    · rintro ⟨hpos, hperm⟩
      exact ⟨completeKaryTree k D.length, ⟨hk, by rw [numNodes_completeKaryTree hk hpos]⟩,
        (parentDepths_heapParents_perm hk hpos).symm.trans hperm⟩

/-- Exact characterization of `DegenerateDepthRealizable` (Section 4.1). -/
theorem mem_degenerateDepthRealizable_iff (D : List ℕ) :
    D ∈ DegenerateDepthRealizable ↔ D ≠ [] ∧ (List.range D.length).Perm D := by
  constructor
  · rintro ⟨t, hd, hperm⟩
    have hlen : t.numNodes = D.length := by
      rw [← RootedTree.length_depths]; exact hperm.length_eq
    have hpos := RootedTree.numNodes_pos t
    have hne : D ≠ [] := by intro h; subst h; simp only [List.length_nil] at hlen; omega
    refine ⟨hne, ?_⟩
    rw [isDegenerate_eq_pathTree hd, depths_pathTree, show t.numNodes - 1 + 1 = D.length by omega]
      at hperm
    exact hperm
  · rintro ⟨hne, hperm⟩
    have hpos : 1 ≤ D.length := List.length_pos_of_ne_nil hne
    refine ⟨pathTree (D.length - 1), pathTree_isDegenerate _, ?_⟩
    rw [depths_pathTree, show D.length - 1 + 1 = D.length by omega]
    exact hperm

/-- **Section 4.1**: Degenerate tree realization from depths is in `P`. -/
theorem DegenerateDepthRealizable_mem_P : DegenerateDepthRealizable ∈ P encNatList := by
  let decideFn : List ℕ → Bool := fun D =>
    decide (0 < D.length) && checkPerm (List.range D.length) D
  rw [mem_P]
  refine ⟨decideFn, ?_, fun D => ?_⟩
  · unfold decideFn
    have hpos : ComputableInPolyTime (fun D : List ℕ => decide (0 < D.length))
        encNatList encBool := by fun_prop
    have hrng : ComputableInPolyTime (fun D : List ℕ => List.range D.length)
        encNatList encNatList := by
      have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.unary_range'
          (by fun_prop : ComputableInPolyTime (fun D : List ℕ => D.length) encNatList encUnary))
      have heq : ((List.map fun n : ℕ => n) ∘ fun D : List ℕ => List.range D.length) =
          fun D => List.range D.length := by funext D; simp
      rwa [heq] at h
    have hchk : ComputableInPolyTime (fun D : List ℕ => checkPerm (List.range D.length) D)
        encNatList encBool :=
      (computableInPolyTime_checkPerm encNat).comp (hrng.prod ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_and.comp (hpos.prod hchk)
  · simp only [decideFn, Bool.and_eq_true, decide_eq_true_eq, checkPerm_eq_true_iff]
    rw [mem_degenerateDepthRealizable_iff]
    exact ⟨fun ⟨hn, hm⟩ => ⟨List.length_pos_of_ne_nil hn, hm⟩,
      fun ⟨hp, hm⟩ => ⟨List.ne_nil_of_length_pos hp, hm⟩⟩

/-- **Sections 4.1–4.2 (`O(n log n)` comparison bound)**: Sorting any attribute sequence `xs`
via `Cslib.Query.mergeSort` uses at most `|xs| * ⌈log₂ |xs|⌉` comparisons and produces a
sorted permutation ready for a single-pass count scan. -/
theorem mergeSort_sequence_countQueries_le
    (oracle : {ι : Type} → Cslib.Query.LEQuery ℕ ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (a ≤ b)) (xs : List ℕ) :
    (Cslib.Query.mergeSort xs).countQueries oracle ≤ xs.length * Nat.clog 2 xs.length ∧
    ((Cslib.Query.mergeSort xs).eval oracle).Perm xs ∧
    ((Cslib.Query.mergeSort xs).eval oracle).Pairwise (· ≤ ·) :=
  ⟨Cslib.Query.mergeSort_countQueries_le oracle xs,
   Cslib.Query.mergeSort_perm oracle xs,
   Cslib.Query.mergeSort_sorted (· ≤ ·) oracle horacle xs⟩

end Papers.arxiv_1510_00958
