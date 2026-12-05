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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pareto Frontier Queries via Row Min-Segment Trees (Section 4.5)

This module formalizes Section 4.5 (`sec:pareto`, `main.tex:593–607`) of
Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* `MinSegTree`: augmented binary min-segment tree over a row of length `m`, built in `O(m)` time
  (`MinSegTree.buildTimeM`), answering leftmost `≤ t` range queries in `O(log m)` time
  (`MinSegTree.leftmostLeTimeM`).
* `ParetoGrid`: row-wise array of `n` min-segment trees built in `O(n m)` time
  (`ParetoGrid.buildTimeM`).
* `ParetoGrid.queryTimeM`: sweeps rows `y₀ ≤ y ≤ y₁` while shrinking the column upper bound
  `curHi` to `x* - 1` after each hit `x*`, computing the **exact minimal** Pareto frontier
  `F_t(R) ⊆ C_t(R)` of size `≤ n` in `O(n log m)` time.

## Main definitions

* `MinSegTree`, `MinSegTree.buildTimeM`, `MinSegTree.leftmostLeTimeM`.
* `ParetoGrid`, `ParetoGrid.buildTimeM`, `ParetoGrid.queryTimeM`.

## Main results

* `MinSegTree.leftmostLeTimeM_spec`: exact leftmost index correctness and `O(log m)` step bound.
* `ParetoGrid.buildTimeM_spec`: `O(n m)` preprocessing time.
* `ParetoGrid.queryTimeM_spec`: soundness, domination, strict Pareto minimality (antichain),
  size bound `≤ n`, and `O(n log m)` query time (`main.tex:595–607`).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 4.5 (`sec:pareto`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ## Augmented binary min-segment tree on a row -/

/-- Augmented binary tree storing the minimum value over each contiguous index range `[lo, hi)`. -/
inductive MinSegTree (α : Type*) where
  | leaf (idx : ℕ) (val : α) : MinSegTree α
  | node (lo hi : ℕ) (minVal : α) (left right : MinSegTree α) : MinSegTree α

namespace MinSegTree

/-- Left endpoint (inclusive) of the range covered by a segment-tree node. -/
def lo {α : Type*} : MinSegTree α → ℕ
  | .leaf i _ => i
  | .node l _ _ _ _ => l

/-- Right endpoint (exclusive) of the range covered by a segment-tree node. -/
def hi {α : Type*} : MinSegTree α → ℕ
  | .leaf i _ => i + 1
  | .node _ r _ _ _ => r

/-- Minimum stored value over the node's range. -/
def minVal {α : Type*} : MinSegTree α → α
  | .leaf _ v => v
  | .node _ _ v _ _ => v

/-- Height (depth) of the segment tree (0 for a leaf). -/
def depth {α : Type*} : MinSegTree α → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ l r => max l.depth r.depth + 1

private theorem lo_leaf {α : Type*} (i : ℕ) (v : α) : (leaf i v).lo = i := rfl
private theorem hi_leaf {α : Type*} (i : ℕ) (v : α) : (leaf i v).hi = i + 1 := rfl
private theorem minVal_leaf {α : Type*} (i : ℕ) (v : α) : (leaf i v).minVal = v := rfl
private theorem depth_leaf {α : Type*} (i : ℕ) (v : α) : (leaf i v).depth = 0 := rfl
private theorem lo_node {α : Type*} (l r : ℕ) (v : α) (a b : MinSegTree α) :
    (node l r v a b).lo = l := rfl
private theorem hi_node {α : Type*} (l r : ℕ) (v : α) (a b : MinSegTree α) :
    (node l r v a b).hi = r := rfl
private theorem minVal_node {α : Type*} (l r : ℕ) (v : α) (a b : MinSegTree α) :
    (node l r v a b).minVal = v := rfl
private theorem depth_node {α : Type*} (l r : ℕ) (v : α) (a b : MinSegTree α) :
    (node l r v a b).depth = max a.depth b.depth + 1 := rfl

/-- Structural invariant: `tree` represents `row` on `[lo, hi)` with exact subtree minima. -/
inductive Valid {α : Type*} [LinearOrder α] (row : ℕ → α) : MinSegTree α → Prop where
  | leaf (i : ℕ) : Valid row (.leaf i (row i))
  | node {lo mid hi : ℕ} {l r : MinSegTree α}
      (hlo : lo < mid) (hhi : mid < hi)
      (hl : Valid row l) (hr : Valid row r)
      (hll : l.lo = lo) (hlr : l.hi = mid)
      (hrl : r.lo = mid) (hrr : r.hi = hi) :
      Valid row (.node lo hi (min l.minVal r.minVal) l r)

theorem valid_lo_lt_hi {α : Type*} [LinearOrder α] {row : ℕ → α} {tree : MinSegTree α}
    (hv : Valid row tree) : tree.lo < tree.hi := by
  cases hv with
  | leaf i => simp [lo, hi]
  | node hlo hhi _ _ _ _ _ _ => simp [lo, hi]; omega

theorem valid_minVal_le {α : Type*} [LinearOrder α] {row : ℕ → α} {tree : MinSegTree α}
    (hv : Valid row tree) {x : ℕ} (hx1 : tree.lo ≤ x) (hx2 : x < tree.hi) :
    tree.minVal ≤ row x := by
  induction hv with
  | leaf i =>
    simp only [lo, hi] at hx1 hx2
    have : x = i := by omega
    subst this; exact le_rfl
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    simp only [MinSegTree.lo, MinSegTree.hi] at hx1 hx2
    simp only [minVal]
    by_cases hlt : x < mid
    · exact (min_le_left _ _).trans (ihl (by omega) (by omega))
    · exact (min_le_right _ _).trans (ihr (by omega) (by omega))

theorem valid_exists_eq_minVal {α : Type*} [LinearOrder α] {row : ℕ → α} {tree : MinSegTree α}
    (hv : Valid row tree) :
    ∃ x, tree.lo ≤ x ∧ x < tree.hi ∧ row x = tree.minVal := by
  induction hv with
  | leaf i => exact ⟨i, le_rfl, Nat.lt_succ_self i, rfl⟩
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    obtain ⟨x₁, h1a, h1b, h1eq⟩ := ihl
    obtain ⟨x₂, h2a, h2b, h2eq⟩ := ihr
    simp only [lo_node, hi_node, minVal_node]
    rcases le_total l.minVal r.minVal with hle | hge
    · rw [min_eq_left hle]; exact ⟨x₁, by omega, by omega, h1eq⟩
    · rw [min_eq_right hge]; exact ⟨x₂, by omega, by omega, h2eq⟩

/-- Build a balanced min-segment tree over `[l, r)` (`l < r`) in `2 * (r - l) - 1` steps. -/
noncomputable def buildTimeM {α : Type*} [LinearOrder α] (row : ℕ → α) (l r : ℕ) (h : l < r) :
    TimeM ℕ (MinSegTree α) :=
  if h1 : l + 1 = r then do
    TimeM.tick 1
    return .leaf l (row l)
  else do
    let mid := (l + r) / 2
    let left ← buildTimeM row l mid (by omega)
    let right ← buildTimeM row mid r (by omega)
    TimeM.tick 1
    return .node l r (min left.minVal right.minVal) left right
termination_by r - l

theorem buildTimeM_spec {α : Type*} [LinearOrder α] (row : ℕ → α) (l r : ℕ) (h : l < r) :
    let res := buildTimeM row l r h
    Valid row res.ret ∧
    res.ret.lo = l ∧ res.ret.hi = r ∧
    res.ret.depth ≤ Nat.clog 2 (r - l) ∧
    res.time ≤ 2 * (r - l) := by
  have haux : ∀ k l r (h : l < r), r - l = k →
      let res := buildTimeM row l r h
      Valid row res.ret ∧
      res.ret.lo = l ∧ res.ret.hi = r ∧
      res.ret.depth ≤ Nat.clog 2 (r - l) ∧
      res.time + 1 ≤ 2 * (r - l) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro l r h hk
      dsimp only
      unfold buildTimeM
      by_cases h1 : l + 1 = r
      · rw [dite_eq_left h1]
        simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero,
          lo_leaf, hi_leaf, depth_leaf]
        exact ⟨.leaf l, trivial, h1, Nat.zero_le _, by omega⟩
      · rw [dite_eq_right h1]
        simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero,
          lo_node, hi_node, depth_node]
        set mid := (l + r) / 2
        have hlt_lm : l < mid := by omega
        have hlt_mr : mid < r := by omega
        have hlt1 : mid - l < k := by omega
        have hlt2 : r - mid < k := by omega
        obtain ⟨vl, hll, hlr, hdl, htl⟩ := ih (mid - l) hlt1 l mid hlt_lm rfl
        obtain ⟨vr, hrl, hrr, hdr, htr⟩ := ih (r - mid) hlt2 mid r hlt_mr rfl
        have hclog_half : ∀ n, 2 * n ≤ r - l + 1 → 2 ≤ r - l →
            Nat.clog 2 n + 1 ≤ Nat.clog 2 (r - l) := by
          intro n hn hge2
          have hclog_pos : 1 ≤ Nat.clog 2 (r - l) := by
            have := Nat.clog_monotone 2 hge2
            have h2 : Nat.clog 2 2 = 1 := by decide
            omega
          have hle_pow : n ≤ 2 ^ (Nat.clog 2 (r - l) - 1) := by
            have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) (r - l)
            have h2 : 2 ^ Nat.clog 2 (r - l) = 2 * 2 ^ (Nat.clog 2 (r - l) - 1) := by
              have : Nat.clog 2 (r - l) = (Nat.clog 2 (r - l) - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ, mul_comm]
            omega
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle_pow
          omega
        have hdl' : (buildTimeM row l mid hlt_lm).ret.depth + 1 ≤ Nat.clog 2 (r - l) :=
          (Nat.add_le_add_right hdl 1).trans (hclog_half (mid - l) (by omega) (by omega))
        have hdr' : (buildTimeM row mid r hlt_mr).ret.depth + 1 ≤ Nat.clog 2 (r - l) :=
          (Nat.add_le_add_right hdr 1).trans (hclog_half (r - mid) (by omega) (by omega))
        have hdepth : max (buildTimeM row l mid hlt_lm).ret.depth
            (buildTimeM row mid r hlt_mr).ret.depth + 1 ≤ Nat.clog 2 (r - l) := by
          have : max (buildTimeM row l mid hlt_lm).ret.depth
              (buildTimeM row mid r hlt_mr).ret.depth ≤ Nat.clog 2 (r - l) - 1 :=
            max_le (by omega) (by omega)
          omega
        refine ⟨.node hlt_lm hlt_mr vl vr hll hlr hrl hrr, trivial, trivial, hdepth, ?_⟩
        dsimp only [mid] at htl htr; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := haux (r - l) l r h rfl
  exact ⟨h1, h2, h3, h4, by omega⟩

/-- Descend a single root-to-leaf path in a subtree whose range lies completely inside the query,
finding the leftmost index with value `≤ t` in `≤ depth + 1` steps. -/
private noncomputable def descendLeftmost {α : Type*} [LinearOrder α] (t : α) :
    MinSegTree α → TimeM ℕ (Option ℕ)
  | .leaf idx val => do
    TimeM.tick 1
    return if val ≤ t then some idx else none
  | .node _ _ mVal l r => do
    TimeM.tick 1
    if mVal ≤ t then
      if l.minVal ≤ t then
        descendLeftmost t l
      else
        descendLeftmost t r
    else
      return none

private theorem descendLeftmost_spec {α : Type*} [LinearOrder α] {row : ℕ → α} (t : α)
    {tree : MinSegTree α} (hv : Valid row tree) :
    let res := descendLeftmost t tree
    res.time ≤ tree.depth + 1 ∧
    match res.ret with
    | none => ∀ x, tree.lo ≤ x → x < tree.hi → t < row x
    | some x => tree.lo ≤ x ∧ x < tree.hi ∧ row x ≤ t ∧
        ∀ y, tree.lo ≤ y → y < x → t < row y := by
  induction hv with
  | leaf i =>
    dsimp only [descendLeftmost, depth, lo, hi]
    simp only [ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
    refine ⟨le_rfl, ?_⟩
    by_cases hle : row i ≤ t
    · rw [ite_eq_left hle]; exact ⟨le_rfl, Nat.lt_succ_self i, hle, fun _ h1 h2 => by omega⟩
    · rw [ite_eq_right hle]
      intro x h1 h2
      have : x = i := by omega
      subst this; exact lt_of_not_ge hle
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    dsimp only [descendLeftmost, depth, MinSegTree.lo, MinSegTree.hi]
    simp only [ret_bind, time_bind, time_tick]
    by_cases hm : min l.minVal r.minVal ≤ t
    · rw [ite_eq_left hm]
      by_cases hml : l.minVal ≤ t
      · rw [ite_eq_left hml]
        obtain ⟨htl, hretl⟩ := ihl
        refine ⟨by omega, ?_⟩
        cases hres : (descendLeftmost t l).ret with
        | none =>
          rw [hres] at hretl
          exfalso
          obtain ⟨x₀, hx1, hx2, hx_eq⟩ := valid_exists_eq_minVal hl
          have := hretl x₀ hx1 hx2
          rw [hx_eq] at this; exact not_lt_of_ge hml this
        | some x =>
          rw [hres] at hretl
          exact ⟨by omega, by omega, hretl.2.2.1, fun y hy1 hy2 => hretl.2.2.2 y (by omega) hy2⟩
      · rw [ite_eq_right hml]
        obtain ⟨htr, hretr⟩ := ihr
        refine ⟨by omega, ?_⟩
        have hmr : r.minVal ≤ t := by
          rcases le_total l.minVal r.minVal with hle | hge
          · rw [min_eq_left hle] at hm; exact absurd hm hml
          · rwa [min_eq_right hge] at hm
        cases hres : (descendLeftmost t r).ret with
        | none =>
          rw [hres] at hretr
          exfalso
          obtain ⟨x₀, hx1, hx2, hx_eq⟩ := valid_exists_eq_minVal hr
          have := hretr x₀ hx1 hx2
          rw [hx_eq] at this; exact not_lt_of_ge hmr this
        | some x =>
          rw [hres] at hretr
          refine ⟨by omega, by omega, hretr.2.2.1, fun y hy1 hy2 => ?_⟩
          by_cases hyl : y < mid
          · exact lt_of_lt_of_le (lt_of_not_ge hml) (valid_minVal_le hl (by omega) (by omega))
          · exact hretr.2.2.2 y (by omega) hy2
    · rw [ite_eq_right hm, ret_pure, time_pure, add_zero]
      refine ⟨by omega, fun x hx1 hx2 => ?_⟩
      exact lt_of_lt_of_le (lt_of_not_ge hm) (valid_minVal_le (.node hlo hhi hl hr hll hlr hrl hrr)
        (by simpa [MinSegTree.lo] using hx1) (by simpa [MinSegTree.hi] using hx2))

/-- Range query for the leftmost index `x ∈ [ql, qr]` (`ql ≤ x ≤ qr`) with `row x ≤ t`. -/
noncomputable def leftmostLeTimeM {α : Type*} [LinearOrder α] (t : α) (ql qr : ℕ)
    (tree : MinSegTree α) : TimeM ℕ (Option ℕ) :=
  if tree.hi ≤ ql ∨ qr < tree.lo ∨ t < tree.minVal then do
    TimeM.tick 1
    return none
  else if ql ≤ tree.lo ∧ tree.hi - 1 ≤ qr then
    descendLeftmost t tree
  else
    match tree with
    | .leaf idx val => do
      TimeM.tick 1
      return if val ≤ t then some idx else none
    | .node _ _ _ l r => do
      TimeM.tick 1
      let leftRes ← leftmostLeTimeM t ql qr l
      match leftRes with
      | some x => return some x
      | none => leftmostLeTimeM t ql qr r
termination_by tree.depth
decreasing_by all_goals (simp [depth]; omega)

private theorem leftmostLeTimeM_ret {α : Type*} [LinearOrder α] {row : ℕ → α} (t : α)
    (ql qr : ℕ) {tree : MinSegTree α} (hv : Valid row tree) :
    match (leftmostLeTimeM t ql qr tree).ret with
    | none => ∀ x, tree.lo ≤ x → x < tree.hi → ql ≤ x → x ≤ qr → t < row x
    | some x => tree.lo ≤ x ∧ x < tree.hi ∧ ql ≤ x ∧ x ≤ qr ∧ row x ≤ t ∧
        ∀ y, tree.lo ≤ y → y < x → ql ≤ y → y ≤ qr → t < row y := by
  induction hv with
  | leaf i =>
    unfold leftmostLeTimeM
    by_cases hout :
        (leaf i (row i)).hi ≤ ql ∨ qr < (leaf i (row i)).lo ∨ t < (leaf i (row i)).minVal
    · rw [ite_eq_left hout, ret_bind, ret_pure]
      simp only [lo_leaf, hi_leaf, minVal_leaf] at hout ⊢
      intro x hx1 hx2 hq1 hq2
      have : x = i := by omega
      subst this
      rcases hout with h1 | h2 | h3
      · omega
      · omega
      · exact h3
    · rw [ite_eq_right hout]
      simp only [lo_leaf, hi_leaf, minVal_leaf] at hout
      have hin : ql ≤ (leaf i (row i)).lo ∧ (leaf i (row i)).hi - 1 ≤ qr := by
        simp only [lo_leaf, hi_leaf]; omega
      rw [ite_eq_left hin]
      have hd := (descendLeftmost_spec t (.leaf (row := row) i)).2
      cases hres : (descendLeftmost t (.leaf i (row i))).ret with
      | none => rw [hres] at hd; exact fun x h1 h2 _ _ => hd x h1 h2
      | some x =>
        rw [hres] at hd
        simp only [lo_leaf, hi_leaf] at hd ⊢
        have : x = i := by omega
        subst this
        exact ⟨le_rfl, Nat.lt_succ_self x, by omega, by omega, hd.2.2.1,
          fun y hy1 hy2 _ _ => by omega⟩
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    unfold leftmostLeTimeM
    set nd : MinSegTree α := .node lo hi (min l.minVal r.minVal) l r
    by_cases hout : nd.hi ≤ ql ∨ qr < nd.lo ∨ t < nd.minVal
    · rw [ite_eq_left hout, ret_bind, ret_pure]
      simp only [nd, lo_node, hi_node, minVal_node] at hout ⊢
      intro x hx1 hx2 hq1 hq2
      rcases hout with h1 | h2 | h3
      · omega
      · omega
      · exact lt_of_lt_of_le h3
          (valid_minVal_le (.node hlo hhi hl hr hll hlr hrl hrr) hx1 hx2)
    · rw [ite_eq_right hout]
      by_cases hin : ql ≤ nd.lo ∧ nd.hi - 1 ≤ qr
      · rw [ite_eq_left hin]
        have hd := (descendLeftmost_spec t (.node hlo hhi hl hr hll hlr hrl hrr)).2
        cases hres : (descendLeftmost t nd).ret with
        | none => rw [hres] at hd; exact fun x h1 h2 _ _ => hd x h1 h2
        | some x =>
          rw [hres] at hd
          simp only [nd, lo_node, hi_node] at hin hd ⊢
          exact ⟨hd.1, hd.2.1, by omega, by omega, hd.2.2.1,
            fun y hy1 hy2 _ _ => hd.2.2.2 y hy1 hy2⟩
      · rw [ite_eq_right hin]
        simp only [ret_bind, nd, lo_node, hi_node]
        cases hresl : (leftmostLeTimeM t ql qr l).ret with
        | some x =>
          rw [hresl] at ihl
          rw [ret_pure]
          exact ⟨by omega, by omega, ihl.2.2.1, ihl.2.2.2.1, ihl.2.2.2.2.1,
            fun y hy1 hy2 hq1 hq2 => ihl.2.2.2.2.2 y (by omega) hy2 hq1 hq2⟩
        | none =>
          rw [hresl] at ihl
          cases hresr : (leftmostLeTimeM t ql qr r).ret with
          | none =>
            rw [hresr] at ihr
            intro x hx1 hx2 hq1 hq2
            by_cases hlt : x < mid
            · exact ihl x (by omega) (by omega) hq1 hq2
            · exact ihr x (by omega) (by omega) hq1 hq2
          | some x =>
            rw [hresr] at ihr
            refine ⟨by omega, by omega, ihr.2.2.1, ihr.2.2.2.1, ihr.2.2.2.2.1,
              fun y hy1 hy2 hq1 hq2 => ?_⟩
            by_cases hlt : y < mid
            · exact ihl y (by omega) (by omega) hq1 hq2
            · exact ihr.2.2.2.2.2 y (by omega) hy2 hq1 hq2

private theorem leftmostLeTimeM_time_oneSided {α : Type*} [LinearOrder α] {row : ℕ → α} (t : α)
    (ql qr : ℕ) {tree : MinSegTree α} (hv : Valid row tree)
    (hone : ql ≤ tree.lo ∨ tree.hi - 1 ≤ qr) :
    ((leftmostLeTimeM t ql qr tree).ret = none →
      (leftmostLeTimeM t ql qr tree).time ≤ 2 * tree.depth + 1) ∧
    (leftmostLeTimeM t ql qr tree).time ≤ 3 * tree.depth + 2 := by
  have hfull_none : ∀ {tr : MinSegTree α}, Valid row tr → ql ≤ tr.lo → tr.hi - 1 ≤ qr →
      (leftmostLeTimeM t ql qr tr).ret = none → (leftmostLeTimeM t ql qr tr).time ≤ 1 := by
    intro tr hvtr h1 h2 hnone
    have hret := leftmostLeTimeM_ret t ql qr hvtr
    rw [hnone] at hret
    obtain ⟨x₀, hx1, hx2, hxeq⟩ := valid_exists_eq_minVal hvtr
    have htlt : t < tr.minVal := by
      rw [← hxeq]; exact hret x₀ hx1 hx2 (by omega) (by omega)
    unfold leftmostLeTimeM
    rw [ite_eq_left (Or.inr (Or.inr htlt)), time_bind, time_tick, time_pure, add_zero]
  have hfull_time : ∀ {tr : MinSegTree α}, Valid row tr → ql ≤ tr.lo → tr.hi - 1 ≤ qr →
      (leftmostLeTimeM t ql qr tr).time ≤ tr.depth + 1 := by
    intro tr hvtr h1 h2
    unfold leftmostLeTimeM
    by_cases ho : tr.hi ≤ ql ∨ qr < tr.lo ∨ t < tr.minVal
    · rw [ite_eq_left ho, time_bind, time_tick, time_pure]; omega
    · rw [ite_eq_right ho, ite_eq_left ⟨h1, h2⟩]; exact (descendLeftmost_spec t hvtr).1
  induction hv with
  | leaf i =>
    unfold leftmostLeTimeM
    by_cases hout :
        (leaf i (row i)).hi ≤ ql ∨ qr < (leaf i (row i)).lo ∨ t < (leaf i (row i)).minVal
    · rw [ite_eq_left hout, time_bind, time_tick, time_pure, add_zero, depth_leaf]; omega
    · rw [ite_eq_right hout]
      by_cases hin : ql ≤ (leaf i (row i)).lo ∧ (leaf i (row i)).hi - 1 ≤ qr
      · rw [ite_eq_left hin]
        have := (descendLeftmost_spec t (.leaf (row := row) i)).1
        simp only [depth_leaf] at this ⊢; omega
      · rw [ite_eq_right hin, time_bind, time_tick, time_pure, add_zero, depth_leaf]; omega
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    unfold leftmostLeTimeM
    set nd : MinSegTree α := .node lo hi (min l.minVal r.minVal) l r
    simp only [nd, lo_node, hi_node] at hone
    by_cases hout : nd.hi ≤ ql ∨ qr < nd.lo ∨ t < nd.minVal
    · rw [ite_eq_left hout, time_bind, time_tick, time_pure, add_zero]
      exact ⟨fun _ => by omega, by omega⟩
    · rw [ite_eq_right hout]
      by_cases hin : ql ≤ nd.lo ∧ nd.hi - 1 ≤ qr
      · rw [ite_eq_left hin]
        have := (descendLeftmost_spec t (.node hlo hhi hl hr hll hlr hrl hrr)).1
        simp only [nd, depth_node] at this ⊢
        refine ⟨fun hnone => ?_, by omega⟩
        have hret := (descendLeftmost_spec t (.node hlo hhi hl hr hll hlr hrl hrr)).2
        rw [hnone] at hret
        obtain ⟨x₀, hx1, hx2, hxeq⟩ := valid_exists_eq_minVal (.node hlo hhi hl hr hll hlr hrl hrr)
        have htlt : t < nd.minVal := by rw [← hxeq]; exact hret x₀ hx1 hx2
        exact absurd (Or.inr (Or.inr htlt)) hout
      · rw [ite_eq_right hin, ret_bind, time_bind, time_tick, ret_bind, time_bind]
        simp only [nd, depth_node]
        cases hresl : (leftmostLeTimeM t ql qr l).ret with
        | some x =>
          dsimp only
          rw [ret_pure, time_pure, add_zero]
          refine ⟨fun h => absurd h (Option.some_ne_none x), ?_⟩
          rcases hone with hql | hqr
          · have := (ihl (Or.inl (by omega))).2; omega
          · have := (ihl (Or.inr (by omega))).2; omega
        | none =>
          dsimp only
          rcases hone with hql | hqr
          · by_cases hmid : qr < mid
            · have hright_none : (leftmostLeTimeM t ql qr r).ret = none ∧
                  (leftmostLeTimeM t ql qr r).time ≤ 1 := by
                unfold leftmostLeTimeM
                rw [ite_eq_left (Or.inr (Or.inl (by omega))), ret_bind, ret_pure,
                  time_bind, time_tick, time_pure, add_zero]
                exact ⟨rfl, le_rfl⟩
              have hl_none := (ihl (Or.inl (by omega))).1 hresl
              exact ⟨fun _ => by omega, by omega⟩
            · have hl1 := hfull_none hl (by omega) (by omega) hresl
              have hr_rec := ihr (Or.inl (by omega))
              exact ⟨fun hrn => by have := hr_rec.1 hrn; omega, by have := hr_rec.2; omega⟩
          · by_cases hmid : mid ≤ ql
            · have hl1 : (leftmostLeTimeM t ql qr l).time ≤ 1 := by
                unfold leftmostLeTimeM
                rw [ite_eq_left (Or.inl (by omega)), time_bind, time_tick, time_pure, add_zero]
              have hr_rec := ihr (Or.inr (by omega))
              exact ⟨fun hrn => by have := hr_rec.1 hrn; omega, by have := hr_rec.2; omega⟩
            · have hl_none := (ihl (Or.inr (by omega))).1 hresl
              have hr_full := hfull_time hr (by omega) (by omega)
              refine ⟨fun hrn => ?_, by omega⟩
              have hr1 := hfull_none hr (by omega) (by omega) hrn
              omega

private theorem leftmostLeTimeM_time_le {α : Type*} [LinearOrder α] {row : ℕ → α} (t : α)
    (ql qr : ℕ) {tree : MinSegTree α} (hv : Valid row tree) :
    (leftmostLeTimeM t ql qr tree).time ≤ 6 * tree.depth + 6 := by
  induction hv with
  | leaf i =>
    unfold leftmostLeTimeM
    by_cases hout :
        (leaf i (row i)).hi ≤ ql ∨ qr < (leaf i (row i)).lo ∨ t < (leaf i (row i)).minVal
    · rw [ite_eq_left hout, time_bind, time_tick, time_pure, add_zero, depth_leaf]; omega
    · rw [ite_eq_right hout]
      by_cases hin : ql ≤ (leaf i (row i)).lo ∧ (leaf i (row i)).hi - 1 ≤ qr
      · rw [ite_eq_left hin]
        have := (descendLeftmost_spec t (.leaf (row := row) i)).1
        simp only [depth_leaf] at this ⊢; omega
      · rw [ite_eq_right hin, time_bind, time_tick, time_pure, add_zero, depth_leaf]; omega
  | @node lo mid hi l r hlo hhi hl hr hll hlr hrl hrr ihl ihr =>
    by_cases hone : ql ≤ lo ∨ hi - 1 ≤ qr
    · have := (leftmostLeTimeM_time_oneSided t ql qr (.node hlo hhi hl hr hll hlr hrl hrr)
        (by simpa [lo_node, hi_node] using hone)).2
      simp only [depth_node] at this ⊢; omega
    · unfold leftmostLeTimeM
      set nd : MinSegTree α := .node lo hi (min l.minVal r.minVal) l r
      by_cases hout : nd.hi ≤ ql ∨ qr < nd.lo ∨ t < nd.minVal
      · rw [ite_eq_left hout, time_bind, time_tick, time_pure, add_zero]; omega
      · rw [ite_eq_right hout]
        have hnot_in : ¬(ql ≤ nd.lo ∧ nd.hi - 1 ≤ qr) := fun ⟨h1, _⟩ => hone (Or.inl h1)
        rw [ite_eq_right hnot_in, time_bind, time_tick, time_bind]
        simp only [nd, depth_node]
        cases hresl : (leftmostLeTimeM t ql qr l).ret with
        | some x =>
          dsimp only
          rw [time_pure, add_zero]; omega
        | none =>
          dsimp only
          by_cases h1 : qr < mid
          · have hr1 : (leftmostLeTimeM t ql qr r).time ≤ 1 := by
              unfold leftmostLeTimeM
              rw [ite_eq_left (Or.inr (Or.inl (by omega))), time_bind, time_tick, time_pure,
                add_zero]
            omega
          · by_cases h2 : mid ≤ ql
            · have hl1 : (leftmostLeTimeM t ql qr l).time ≤ 1 := by
                unfold leftmostLeTimeM
                rw [ite_eq_left (Or.inl (by omega)), time_bind, time_tick, time_pure, add_zero]
              omega
            · have htl := (leftmostLeTimeM_time_oneSided t ql qr hl (Or.inr (by omega))).2
              have htr := (leftmostLeTimeM_time_oneSided t ql qr hr (Or.inl (by omega))).2
              omega

/-- Combined correctness and `O(log m)` time specification for `MinSegTree.leftmostLeTimeM`. -/
theorem leftmostLeTimeM_spec {α : Type*} [LinearOrder α] {row : ℕ → α} (t : α) (ql qr : ℕ)
    {tree : MinSegTree α} (hv : Valid row tree) :
    let res := leftmostLeTimeM t ql qr tree
    res.time ≤ 6 * tree.depth + 6 ∧
    match res.ret with
    | none => ∀ x, tree.lo ≤ x → x < tree.hi → ql ≤ x → x ≤ qr → t < row x
    | some x => tree.lo ≤ x ∧ x < tree.hi ∧ ql ≤ x ∧ x ≤ qr ∧ row x ≤ t ∧
        ∀ y, tree.lo ≤ y → y < x → ql ≤ y → y ≤ qr → t < row y :=
  ⟨leftmostLeTimeM_time_le t ql qr hv, leftmostLeTimeM_ret t ql qr hv⟩

end MinSegTree

/-! ## `n × m` Pareto grid preprocessing (`O(n m)`) and frontier queries (`O(n log m)`) -/

/-- Row-wise min-segment tree data structure for an `n`-row, `m`-column matrix (`sec:pareto`). -/
structure ParetoGrid (n m : ℕ) (α : Type*) where
  /-- Augmented min-segment tree for each row `y : Fin n`. -/
  rows : Fin n → MinSegTree α

namespace ParetoGrid

/-- Structural validity of a `ParetoGrid` against a matrix `M : ℕ → ℕ → α` (`M y x`). -/
def Valid {n m : ℕ} {α : Type*} [LinearOrder α] (M : ℕ → ℕ → α) (G : ParetoGrid n m α) : Prop :=
  ∀ y : Fin n, MinSegTree.Valid (M y.1) (G.rows y) ∧
    (G.rows y).lo = 0 ∧ (G.rows y).hi = m ∧ (G.rows y).depth ≤ Nat.clog 2 m

private noncomputable def buildRowsAux {n m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m)
    (M : ℕ → ℕ → α) : ∀ (k : ℕ), k ≤ n → TimeM ℕ (∀ y : Fin n, y.1 < k → MinSegTree α)
  | 0, _ => return fun _ h => absurd h (Nat.not_lt_zero _)
  | k + 1, hk => do
    let prev ← buildRowsAux hm M k (Nat.le_of_succ_le hk)
    let tree ← MinSegTree.buildTimeM (M k) 0 m hm
    return fun y _hy =>
      if h : y.1 < k then prev y h else tree

/-- Preprocess an `n × m` matrix (`m > 0`) into a `ParetoGrid` in `≤ 2 * n * m` steps. -/
noncomputable def buildTimeM {n m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m)
    (M : ℕ → ℕ → α) : TimeM ℕ (ParetoGrid n m α) := do
  let f ← buildRowsAux (n := n) hm M n le_rfl
  return ⟨fun y => f y y.2⟩

theorem buildTimeM_spec {n m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m)
    (M : ℕ → ℕ → α) :
    let res := buildTimeM (n := n) hm M
    Valid M res.ret ∧ res.time ≤ 2 * n * m := by
  have haux : ∀ k (hk : k ≤ n),
      let res := buildRowsAux (n := n) hm M k hk
      (∀ (y : Fin n) (hy : y.1 < k),
        MinSegTree.Valid (M y.1) (res.ret y hy) ∧
        (res.ret y hy).lo = 0 ∧ (res.ret y hy).hi = m ∧
        (res.ret y hy).depth ≤ Nat.clog 2 m) ∧
      res.time ≤ 2 * k * m := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; unfold buildRowsAux; rw [ret_pure, time_pure]
      exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihv, iht⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [buildRowsAux]
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      obtain ⟨tv, tlo, thi, td, tt⟩ := MinSegTree.buildTimeM_spec (M k) 0 m hm
      rw [Nat.sub_zero] at td tt
      refine ⟨fun y hy => ?_, ?_⟩
      · by_cases hlt : y.1 < k
        · rw [dite_eq_left hlt]; exact ihv y hlt
        · rw [dite_eq_right hlt]
          have heq : y.1 = k := by omega
          rw [heq]; exact ⟨tv, tlo, thi, td⟩
      · have hdist : 2 * (k + 1) * m = 2 * k * m + 2 * m := by ring
        omega
  obtain ⟨hv, ht⟩ := haux n le_rfl
  dsimp only [buildTimeM]
  simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
  exact ⟨fun y => hv y y.2, ht⟩

/-- Row sweep computing the exact minimal Pareto frontier in `[x₀, x₁] × [y, y₁]`
(`main.tex:604–607`), maintaining the shrinking upper column bound `curHi`. -/
private noncomputable def querySweep {n m : ℕ} {α : Type*} [LinearOrder α] (G : ParetoGrid n m α)
    (t : α) (x₀ y₁ : ℕ) : ℕ → ℕ → TimeM ℕ (List (ℕ × ℕ))
  | y, curHi =>
    if hy : y ≤ y₁ ∧ y < n then do
      let xOpt ← MinSegTree.leftmostLeTimeM t x₀ curHi (G.rows ⟨y, hy.2⟩)
      TimeM.tick 1
      match xOpt with
      | none => querySweep G t x₀ y₁ (y + 1) curHi
      | some x =>
        if x = x₀ then
          return [(x, y)]
        else do
          let rest ← querySweep G t x₀ y₁ (y + 1) (x - 1)
          return (x, y) :: rest
    else
      return []
termination_by y _ => n - y

/-- **Section 4.5 (`main.tex:594–607`)**: Compute the exact minimal Pareto frontier
`F_t(R)` of `C_t(R) = {(x, y) ∈ [x₀, x₁] × [y₀, y₁] | M y x ≤ t}` in `O(n log m)` time. -/
noncomputable def queryTimeM {n m : ℕ} {α : Type*} [LinearOrder α] (G : ParetoGrid n m α)
    (t : α) (x₀ x₁ y₀ y₁ : ℕ) : TimeM ℕ (List (ℕ × ℕ)) :=
  if x₀ ≤ x₁ ∧ y₀ ≤ y₁ then
    querySweep G t x₀ y₁ y₀ x₁
  else
    return []

/-- Complete specification of Section 4.5 (`main.tex:594–607`):
1. Every `(x, y) ∈ F` lies in `[x₀, x₁] × [y₀, y₁]` (and `[0, m) × [0, n)`) with `M y x ≤ t`.
2. Domination: every `(x, y) ∈ [x₀, x₁] × [y₀, y₁]` with `x < m, y < n, M y x ≤ t` is dominated
   by some `(x', y') ∈ F` (`x' ≤ x ∧ y' ≤ y`).
3. Strict Pareto minimality (antichain): `F` is strictly increasing in `y` and strictly decreasing
   in `x`, so no two distinct points in `F` dominate each other.
4. Size & time bounds: `F.length ≤ n` and `res.time ≤ n * (6 * Nat.clog 2 m + 7)`. -/
theorem queryTimeM_spec {n m : ℕ} {α : Type*} [LinearOrder α] {M : ℕ → ℕ → α}
    {G : ParetoGrid n m α} (hG : Valid M G) (t : α) (x₀ x₁ y₀ y₁ : ℕ) :
    let res := queryTimeM G t x₀ x₁ y₀ y₁
    (∀ p ∈ res.ret, x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ p.1 < m ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₁ ∧ p.2 < n ∧
      M p.2 p.1 ≤ t) ∧
    (∀ x y, x₀ ≤ x → x ≤ x₁ → x < m → y₀ ≤ y → y ≤ y₁ → y < n → M y x ≤ t →
      ∃ p ∈ res.ret, p.1 ≤ x ∧ p.2 ≤ y) ∧
    (res.ret.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) ∧
    res.ret.length ≤ n ∧
    res.time ≤ n * (6 * Nat.clog 2 m + 7) := by
  have hsweep : ∀ k y curHi, n - y = k → x₀ ≤ curHi →
      let res := querySweep G t x₀ y₁ y curHi
      (∀ p ∈ res.ret, x₀ ≤ p.1 ∧ p.1 ≤ curHi ∧ p.1 < m ∧ y ≤ p.2 ∧ p.2 ≤ y₁ ∧ p.2 < n ∧
        M p.2 p.1 ≤ t) ∧
      (∀ x yr, x₀ ≤ x → x ≤ curHi → x < m → y ≤ yr → yr ≤ y₁ → yr < n → M yr x ≤ t →
        ∃ p ∈ res.ret, p.1 ≤ x ∧ p.2 ≤ yr) ∧
      (res.ret.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) ∧
      res.ret.length ≤ n - y ∧
      res.time ≤ (n - y) * (6 * Nat.clog 2 m + 7) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y curHi hk hcur
      dsimp only
      unfold querySweep
      by_cases hy : y ≤ y₁ ∧ y < n
      · rw [dite_eq_left hy]
        simp only [ret_bind, time_bind, time_tick]
        obtain ⟨hv_y, hlo_y, hhi_y, hd_y⟩ := hG ⟨y, hy.2⟩
        obtain ⟨ht_q, hret_q⟩ := MinSegTree.leftmostLeTimeM_spec t x₀ curHi hv_y
        cases hopt : (MinSegTree.leftmostLeTimeM t x₀ curHi (G.rows ⟨y, hy.2⟩)).ret with
        | none =>
          dsimp only
          rw [hopt] at hret_q
          obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih (n - (y + 1)) (by omega) (y + 1) curHi rfl hcur
          refine ⟨fun p hp => by
              obtain ⟨a, b, c, d, e, f, g⟩ := ih1 p hp
              exact ⟨a, b, c, by omega, e, f, g⟩,
            fun x yr hx1 hx2 hxm hy1 hy2 hyn hM => ?_, ih3, by omega, ?_⟩
          · by_cases hyy : yr = y
            · subst hyy
              have := hret_q x (by omega) (by omega) hx1 hx2
              exact absurd hM (not_le_of_gt this)
            · exact ih2 x yr hx1 hx2 hxm (by omega) hy2 hyn hM
          · have hdist : (n - y) * (6 * Nat.clog 2 m + 7) =
                (n - (y + 1)) * (6 * Nat.clog 2 m + 7) + (6 * Nat.clog 2 m + 7) := by
              have : n - y = (n - (y + 1)) + 1 := by omega
              rw [this]; ring
            omega
        | some x =>
          dsimp only
          rw [hopt] at hret_q
          obtain ⟨hxlo, hxhi, hxq1, hxq2, hxM, hxmin⟩ := hret_q
          by_cases hxeq : x = x₀
          · rw [ite_eq_left hxeq, ret_pure, time_pure, add_zero]
            refine ⟨fun p hp => ?_, fun x' yr hx1 hx2 hxm hy1 hy2 hyn hM => ?_, by simp,
              by simp only [List.length_singleton]; omega, ?_⟩
            · simp only [List.mem_singleton] at hp; subst hp
              exact ⟨hxq1, hxq2, by omega, le_rfl, hy.1, hy.2, hxM⟩
            · exact ⟨(x, y), List.mem_singleton.mpr rfl, by omega, hy1⟩
            · have hpos : 1 ≤ n - y := by omega
              have hstep : 6 * Nat.clog 2 m + 7 ≤ (n - y) * (6 * Nat.clog 2 m + 7) :=
                Nat.le_mul_of_pos_left _ hpos
              omega
          · rw [ite_eq_right hxeq]
            simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
            obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ :=
              ih (n - (y + 1)) (by omega) (y + 1) (x - 1) rfl (by omega)
            refine ⟨fun p hp => ?_, fun x' yr hx1 hx2 hxm hy1 hy2 hyn hM => ?_, ?_, by
              simp only [List.length_cons]; omega, ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hxq1, hxq2, by omega, le_rfl, hy.1, hy.2, hxM⟩
              · obtain ⟨a, b, c, d, e, f, g⟩ := ih1 p hp'
                exact ⟨a, by omega, c, by omega, e, f, g⟩
            · by_cases hxx : x ≤ x'
              · exact ⟨(x, y), List.mem_cons_self, hxx, hy1⟩
              · by_cases hyy : yr = y
                · subst hyy
                  have := hxmin x' (by omega) (by omega) hx1 hx2
                  exact absurd hM (not_le_of_gt this)
                · obtain ⟨p, hp, hp1, hp2⟩ := ih2 x' yr hx1 (by omega) hxm (by omega) hy2 hyn hM
                  exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩
            · rw [List.pairwise_cons]
              refine ⟨fun p hp => ?_, ih3⟩
              obtain ⟨_, hp_hi, _, hp_y, _, _, _⟩ := ih1 p hp
              exact ⟨by omega, by omega⟩
            · have hdist : (n - y) * (6 * Nat.clog 2 m + 7) =
                  (n - (y + 1)) * (6 * Nat.clog 2 m + 7) + (6 * Nat.clog 2 m + 7) := by
                have : n - y = (n - (y + 1)) + 1 := by omega
                rw [this]; ring
              omega
      · rw [dite_eq_right hy, ret_pure, time_pure]
        exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ hy1 hy2 hyn _ => by omega,
          by simp, Nat.zero_le _, Nat.zero_le _⟩
  dsimp only [queryTimeM]
  by_cases hbox : x₀ ≤ x₁ ∧ y₀ ≤ y₁
  · rw [ite_eq_left hbox]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsweep (n - y₀) y₀ x₁ rfl hbox.1
    exact ⟨h1, h2, h3, h4.trans (Nat.sub_le n y₀),
      h5.trans (Nat.mul_le_mul_right _ (Nat.sub_le n y₀))⟩
  · rw [ite_eq_right hbox, ret_pure, time_pure]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ hx1 hx2 _ hy1 hy2 _ _ => by omega,
      by simp, Nat.zero_le _, Nat.zero_le _⟩

end ParetoGrid

end Papers.arxiv_1507_03819

