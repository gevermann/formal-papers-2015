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

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deterministic Linear-Time Weighted Median (BFPRT) and Binary Search

This module provides two `TimeM ℕ` primitives used by Cole's (1987) parametric search and the
synchronous Fréchet-distance algorithms:
1. `weightedSelectTimeM` / `weightedMedianTimeM`: the deterministic BFPRT median-of-medians
   weighted selection algorithm in `O(n)` time (`≤ 400 * n` steps), proving exact lower/upper
   weight bounds `2 * wLt xs m ≤ totalWeight xs` and `2 * wGt xs m ≤ totalWeight xs`.
2. `binarySearchListTimeM`: sorting via `Cslib.Algorithms.Lean.TimeM.mergeSort` followed by
   binary search against a monotone decision oracle `dec : ℝ → TimeM ℕ Bool`, returning an
   open subinterval `(lo', hi')` free of all values in the list in
   `O(n log n + (T_dec + 1) log(n + 2))` time.
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ## Weighted values and lexicographic linear order -/

/-- A real key paired with a natural-number weight. -/
@[ext]
structure WeightedVal where
  /-- The real key value. -/
  val : ℝ
  /-- The natural-number weight associated with `val`. -/
  wt : ℕ

noncomputable instance : LinearOrder WeightedVal where
  le a b := a.val < b.val ∨ (a.val = b.val ∧ a.wt ≤ b.wt)
  lt a b := a.val < b.val ∨ (a.val = b.val ∧ a.wt < b.wt)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, w1⟩ <;> rcases hbc with h2 | ⟨e2, w2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, w1.trans w2⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨e, w⟩)
      · exact ⟨Or.inl h, by rintro (h' | ⟨e', _⟩) <;> linarith⟩
      · exact ⟨Or.inr ⟨e, w.le⟩, by rintro (h' | ⟨_, w'⟩) <;> [linarith; omega]⟩
    · rintro ⟨h | ⟨e, w⟩, hnot⟩
      · exact Or.inl h
      · refine Or.inr ⟨e, lt_of_le_of_ne w fun heq => hnot (Or.inr ⟨e.symm, heq.symm.le⟩)⟩
  le_antisymm a b hab hba := by
    ext
    · rcases hab with h1 | ⟨e1, _⟩ <;> rcases hba with h2 | ⟨e2, _⟩ <;> linarith
    · rcases hab with h1 | ⟨e1, w1⟩ <;> rcases hba with h2 | ⟨e2, w2⟩
      · linarith
      · linarith
      · linarith
      · exact le_antisymm w1 w2
  le_total a b := by
    rcases lt_trichotomy a.val b.val with h | e | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.wt b.wt with w | w
      · exact Or.inl (Or.inr ⟨e, w⟩)
      · exact Or.inr (Or.inr ⟨e.symm, w⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private theorem weightedVal_val_le_of_le {a b : WeightedVal} (h : a ≤ b) : a.val ≤ b.val := by
  rcases h with h1 | ⟨e, _⟩ <;> linarith

private theorem weightedVal_lt_of_val_lt {a b : WeightedVal} (h : a.val < b.val) : a < b :=
  Or.inl h

/-! ## Total weight and threshold weight sums -/

/-- Sum of weights of a list of `WeightedVal`. -/
def totalWeight (xs : List WeightedVal) : ℕ :=
  (xs.map WeightedVal.wt).sum

/-- Sum of weights of elements with `val < m`. -/
noncomputable def wLt (xs : List WeightedVal) (m : ℝ) : ℕ :=
  totalWeight (xs.filter fun p => decide (p.val < m))

/-- Sum of weights of elements with `val = m`. -/
noncomputable def wEq (xs : List WeightedVal) (m : ℝ) : ℕ :=
  totalWeight (xs.filter fun p => decide (p.val = m))

/-- Sum of weights of elements with `val ≤ m`. -/
noncomputable def wLe (xs : List WeightedVal) (m : ℝ) : ℕ :=
  totalWeight (xs.filter fun p => decide (p.val ≤ m))

/-- Sum of weights of elements with `m < val`. -/
noncomputable def wGt (xs : List WeightedVal) (m : ℝ) : ℕ :=
  totalWeight (xs.filter fun p => decide (m < p.val))

theorem totalWeight_nil : totalWeight [] = 0 := by
  rw [totalWeight]; rfl

theorem totalWeight_cons (a : WeightedVal) (as : List WeightedVal) :
    totalWeight (a :: as) = a.wt + totalWeight as := by
  simp [totalWeight]

theorem totalWeight_append (xs ys : List WeightedVal) :
    totalWeight (xs ++ ys) = totalWeight xs + totalWeight ys := by
  simp [totalWeight]

theorem totalWeight_perm {xs ys : List WeightedVal} (h : xs.Perm ys) :
    totalWeight xs = totalWeight ys :=
  (h.map WeightedVal.wt).sum_eq

theorem wLt_perm {xs ys : List WeightedVal} (h : xs.Perm ys) (m : ℝ) : wLt xs m = wLt ys m :=
  totalWeight_perm (h.filter _)

theorem wLe_perm {xs ys : List WeightedVal} (h : xs.Perm ys) (m : ℝ) : wLe xs m = wLe ys m :=
  totalWeight_perm (h.filter _)

theorem wGt_perm {xs ys : List WeightedVal} (h : xs.Perm ys) (m : ℝ) : wGt xs m = wGt ys m :=
  totalWeight_perm (h.filter _)

theorem wLt_eq_totalWeight_of_forall_lt {xs : List WeightedVal} {m : ℝ}
    (h : ∀ p ∈ xs, p.val < m) : wLt xs m = totalWeight xs := by
  unfold wLt; congr 1; rw [List.filter_eq_self]
  intro p hp; exact decide_eq_true (h p hp)

theorem wGt_eq_totalWeight_of_forall_gt {xs : List WeightedVal} {m : ℝ}
    (h : ∀ p ∈ xs, m < p.val) : wGt xs m = totalWeight xs := by
  unfold wGt; congr 1; rw [List.filter_eq_self]
  intro p hp; exact decide_eq_true (h p hp)

private theorem totalWeight_filter_le_filter (xs : List WeightedVal) (q₁ q₂ : WeightedVal → Bool)
    (hq : ∀ p ∈ xs, q₁ p = true → q₂ p = true) :
    totalWeight (xs.filter q₁) ≤ totalWeight (xs.filter q₂) := by
  induction xs with
  | nil => simp [totalWeight_nil]
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons]
    have ih' := ih fun p hp => hq p (List.mem_cons_of_mem a hp)
    cases h1 : q₁ a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rw [totalWeight_cons]; omega
      · exact ih'
    · have h2 := hq a List.mem_cons_self h1
      simp only [h2, ↓reduceIte, totalWeight_cons]; omega

theorem totalWeight_filter_le_wLt (xs : List WeightedVal) (m : ℝ) (q : WeightedVal → Bool)
    (hq : ∀ p ∈ xs, q p = true → p.val < m) :
    totalWeight (xs.filter q) ≤ wLt xs m :=
  totalWeight_filter_le_filter xs q _ fun p hp h => decide_eq_true (hq p hp h)

theorem totalWeight_filter_le_wGt (xs : List WeightedVal) (m : ℝ) (q : WeightedVal → Bool)
    (hq : ∀ p ∈ xs, q p = true → m < p.val) :
    totalWeight (xs.filter q) ≤ wGt xs m :=
  totalWeight_filter_le_filter xs q _ fun p hp h => decide_eq_true (hq p hp h)

theorem wLt_add_wEq (xs : List WeightedVal) (m : ℝ) : wLt xs m + wEq xs m = wLe xs m := by
  induction xs with
  | nil => simp [wLt, wEq, wLe, totalWeight]
  | cons a as ih =>
    simp only [wLt, wEq, wLe, List.filter_cons] at ih ⊢
    rcases lt_trichotomy a.val m with h | h | h
    · have h1 : a.val ≤ m := h.le
      have h2 : a.val ≠ m := ne_of_lt h
      simp [h, h1, h2, totalWeight_cons]; omega
    · simp [h, totalWeight_cons]; omega
    · have h1 : ¬a.val < m := by linarith
      have h2 : a.val ≠ m := ne_of_gt h
      have h3 : ¬a.val ≤ m := by linarith
      simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem wLe_add_wGt (xs : List WeightedVal) (m : ℝ) : wLe xs m + wGt xs m = totalWeight xs := by
  induction xs with
  | nil => simp [wLe, wGt, totalWeight]
  | cons a as ih =>
    simp only [wLe, wGt, List.filter_cons, totalWeight_cons] at ih ⊢
    by_cases h : a.val ≤ m
    · have h2 : ¬m < a.val := not_lt.mpr h
      simp [h, h2, totalWeight_cons]; omega
    · have h2 : m < a.val := lt_of_not_ge h
      simp [h, h2, totalWeight_cons]; omega

private theorem wLt_filter_lt (xs : List WeightedVal) {piv m : ℝ} (hm : m < piv) :
    wLt (xs.filter fun p => decide (p.val < piv)) m = wLt xs m := by
  unfold wLt; congr 1
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    by_cases h1 : a.val < piv
    · by_cases h2 : a.val < m
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]
    · have h2 : ¬a.val < m := by linarith
      simp [h1, h2, ih]

private theorem wLe_filter_lt (xs : List WeightedVal) {piv m : ℝ} (hm : m < piv) :
    wLe (xs.filter fun p => decide (p.val < piv)) m = wLe xs m := by
  unfold wLe; congr 1
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    by_cases h1 : a.val < piv
    · by_cases h2 : a.val ≤ m
      · simp [h1, h2, ih]
      · simp [h1, h2, ih]
    · have h2 : ¬a.val ≤ m := by linarith
      simp [h1, h2, ih]

private theorem wLt_filter_gt (xs : List WeightedVal) {piv m : ℝ} (hm : piv < m) :
    wLe xs piv + wLt (xs.filter fun p => decide (piv < p.val)) m = wLt xs m := by
  induction xs with
  | nil => simp [wLe, wLt, totalWeight]
  | cons a as ih =>
    simp only [wLe, wLt] at ih ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h1 : a.val ≤ piv
    · have h2 : ¬piv < a.val := not_lt.mpr h1
      have h3 : a.val < m := lt_of_le_of_lt h1 hm
      rw [ite_eq_left (decide_eq_true h1), ite_eq_right (by simp [h2]),
        ite_eq_left (decide_eq_true h3), totalWeight_cons, totalWeight_cons]
      omega
    · have h2 : piv < a.val := lt_of_not_ge h1
      rw [ite_eq_right (by simp [h1]), ite_eq_left (decide_eq_true h2), List.filter_cons]
      by_cases h3 : a.val < m
      · rw [ite_eq_left (decide_eq_true h3), ite_eq_left (decide_eq_true h3),
          totalWeight_cons, totalWeight_cons]
        omega
      · rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp [h3])]
        exact ih

private theorem wLe_filter_gt (xs : List WeightedVal) {piv m : ℝ} (hm : piv < m) :
    wLe xs piv + wLe (xs.filter fun p => decide (piv < p.val)) m = wLe xs m := by
  induction xs with
  | nil => simp [wLe, totalWeight]
  | cons a as ih =>
    simp only [wLe] at ih ⊢
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases h1 : a.val ≤ piv
    · have h2 : ¬piv < a.val := not_lt.mpr h1
      have h3 : a.val ≤ m := (lt_of_le_of_lt h1 hm).le
      rw [ite_eq_left (decide_eq_true h1), ite_eq_right (by simp [h2]),
        ite_eq_left (decide_eq_true h3), totalWeight_cons, totalWeight_cons]
      omega
    · have h2 : piv < a.val := lt_of_not_ge h1
      rw [ite_eq_right (by simp [h1]), ite_eq_left (decide_eq_true h2), List.filter_cons]
      by_cases h3 : a.val ≤ m
      · rw [ite_eq_left (decide_eq_true h3), ite_eq_left (decide_eq_true h3),
          totalWeight_cons, totalWeight_cons]
        omega
      · rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp [h3])]
        exact ih

/-! ## Sorted linear scan (base case) -/

/-- Scan a sorted list of `WeightedVal` for the first entry where cumulative weight `≥ target`. -/
def scanWeighted (target : ℕ) : List WeightedVal → TimeM ℕ ℝ
  | [] => return 0
  | [x] => do TimeM.tick 1; return x.val
  | x :: xs => do
    TimeM.tick 1
    if target ≤ x.wt then
      return x.val
    else
      scanWeighted (target - x.wt) xs

private theorem scanWeighted_time_le (target : ℕ) (xs : List WeightedVal) :
    (scanWeighted target xs).time ≤ xs.length := by
  induction xs generalizing target with
  | nil => simp [scanWeighted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [scanWeighted]
    | cons y ys =>
      simp only [scanWeighted, time_bind, time_tick, List.length_cons]
      split_ifs
      · simp
      · have := ih (target - x.wt); simp only [List.length_cons] at this; omega

private theorem scanWeighted_correct :
    ∀ (xs : List WeightedVal) (target : ℕ),
      xs.Pairwise (· ≤ ·) → 1 ≤ target → target ≤ totalWeight xs →
      let m := (scanWeighted target xs).ret
      wLt xs m < target ∧ target ≤ wLe xs m ∧ ∃ p ∈ xs, p.val = m
  | [], target, _, h1, h2 => by simp [totalWeight] at h2; omega
  | [x], target, _, h1, h2 => by
    simp only [scanWeighted, ret_bind, ret_pure]
    simp only [totalWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h2
    refine ⟨?_, ?_, x, List.mem_cons_self, rfl⟩
    · simp [wLt, totalWeight]; omega
    · simp [wLe, totalWeight]; omega
  | x :: y :: ys, target, hpw, h1, h2 => by
    rw [List.pairwise_cons] at hpw
    simp only [scanWeighted, ret_bind]
    by_cases hle : target ≤ x.wt
    · rw [ite_eq_left hle, ret_pure]
      refine ⟨?_, ?_, x, List.mem_cons_self, rfl⟩
      · have hzero : wLt (x :: y :: ys) x.val = 0 := by
          unfold wLt
          have hnil : ((x :: y :: ys).filter fun p => decide (p.val < x.val)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact lt_irrefl _
            · exact not_lt.mpr (weightedVal_val_le_of_le (hpw.1 p hp'))
          rw [hnil]; rfl
        omega
      · have hge : x.wt ≤ wLe (x :: y :: ys) x.val := by
          simp [wLe, totalWeight_cons]
        omega
    · rw [ite_eq_right hle]
      have htot' : target - x.wt ≤ totalWeight (y :: ys) := by
        rw [totalWeight_cons] at h2; omega
      obtain ⟨ih_lt, ih_le, p, hp, hp_val⟩ :=
        scanWeighted_correct (y :: ys) (target - x.wt) hpw.2 (by omega) htot'
      set m := (scanWeighted (target - x.wt) (y :: ys)).ret
      have hx_le_m : x.val ≤ m := hp_val ▸ weightedVal_val_le_of_le (hpw.1 p hp)
      refine ⟨?_, ?_, p, List.mem_cons_of_mem x hp, hp_val⟩
      · rw [wLt, List.filter_cons]
        by_cases hxlt : x.val < m
        · rw [ite_eq_left (decide_eq_true hxlt), totalWeight_cons]
          change x.wt + wLt (y :: ys) m < target; omega
        · rw [ite_eq_right (by simp [hxlt])]
          change wLt (y :: ys) m < target; omega
      · rw [wLe, List.filter_cons, ite_eq_left (decide_eq_true hx_le_m), totalWeight_cons]
        change target ≤ x.wt + wLe (y :: ys) m; omega

/-! ## Groups of 5 and median-of-5 -/

/-- Partition a list into consecutive chunks of length `5` (last chunk has length `1..5`). -/
def groupsOf5 {α : Type*} : List α → List (List α)
  | [] => []
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: groupsOf5 rest
  | xs => [xs]

private theorem groupsOf5_length {α : Type*} (xs : List α) :
    (groupsOf5 xs).length = (xs.length + 4) / 5 := by
  match xs with
  | [] => simp [groupsOf5]
  | [a] => simp [groupsOf5]
  | [a, b] => simp [groupsOf5]
  | [a, b, c] => simp [groupsOf5]
  | [a, b, c, d] => simp [groupsOf5]
  | a :: b :: c :: d :: e :: rest =>
    rw [groupsOf5, List.length_cons, groupsOf5_length rest]
    simp only [List.length_cons]
    omega

private theorem groupsOf5_flatten {α : Type*} (xs : List α) :
    (groupsOf5 xs).flatten = xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | a :: b :: c :: d :: e :: rest =>
    rw [groupsOf5, List.flatten_cons, groupsOf5_flatten rest]; rfl

private theorem groupsOf5_mem_nonempty_and_le5 {α : Type*} (xs : List α) :
    ∀ g ∈ groupsOf5 xs, 1 ≤ g.length ∧ g.length ≤ 5 := by
  match xs with
  | [] => intro g hg; cases hg
  | [a] => intro g hg; simp only [groupsOf5, List.mem_singleton] at hg; subst hg; simp
  | [a, b] => intro g hg; simp only [groupsOf5, List.mem_singleton] at hg; subst hg; simp
  | [a, b, c] => intro g hg; simp only [groupsOf5, List.mem_singleton] at hg; subst hg; simp
  | [a, b, c, d] => intro g hg; simp only [groupsOf5, List.mem_singleton] at hg; subst hg; simp
  | a :: b :: c :: d :: e :: rest =>
    intro g hg
    rw [groupsOf5, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · simp
    · exact groupsOf5_mem_nonempty_and_le5 rest g hg'

private theorem groupsOf5_count_lt5 {α : Type*} (xs : List α) :
    ((groupsOf5 xs).filter fun g => decide (g.length < 5)).length ≤ 1 := by
  match xs with
  | [] => simp [groupsOf5]
  | [a] => simp [groupsOf5]
  | [a, b] => simp [groupsOf5]
  | [a, b, c] => simp [groupsOf5]
  | [a, b, c, d] => simp [groupsOf5]
  | a :: b :: c :: d :: e :: rest =>
    rw [groupsOf5, List.filter_cons]
    have : ¬([a, b, c, d, e].length < 5) := by simp
    simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact groupsOf5_count_lt5 rest

/-- Exact median of a small group (`1 ≤ g.length ≤ 5`) via `mergeSort`. -/
noncomputable def medianOfGroup (g : List WeightedVal) : TimeM ℕ WeightedVal := do
  let s ← mergeSort g
  TimeM.tick 1
  return ⟨(s[g.length / 2]?.map WeightedVal.val).getD 0, 1⟩

private theorem medianOfGroup_time_le {g : List WeightedVal} (hg : g.length ≤ 5) :
    (medianOfGroup g).time ≤ 16 := by
  simp only [medianOfGroup, time_bind, time_tick, time_pure, add_zero]
  have hms := mergeSort_time g
  have hlog : Nat.clog 2 g.length ≤ 3 := by
    calc Nat.clog 2 g.length ≤ Nat.clog 2 5 := Nat.clog_monotone 2 hg
      _ ≤ 3 := by decide
  nlinarith

private theorem list_filter_length_mono {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons]
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [List.length_cons]; omega
      · exact ih'
    · have hq : q a = true := h a List.mem_cons_self hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega

private theorem medianOfGroup_props {g : List WeightedVal} (h1 : 1 ≤ g.length) :
    let m := (medianOfGroup g).ret.val
    (medianOfGroup g).ret.wt = 1 ∧
    (∃ p ∈ g, p.val = m) ∧
    (g.length = 5 →
      3 ≤ (g.filter fun p => decide (p.val ≤ m)).length ∧
      3 ≤ (g.filter fun p => decide (m ≤ p.val)).length) := by
  set s := (mergeSort g).ret
  have hlen : s.length = g.length := mergeSort_same_length g
  have hsort : s.Pairwise (· ≤ ·) := mergeSort_sorted g
  have hperm : s.Perm g := mergeSort_perm g
  have hidx : g.length / 2 < s.length := by omega
  have hget : s[g.length / 2]? = some s[g.length / 2] := List.getElem?_eq_getElem hidx
  have hret_eq : (medianOfGroup g).ret = ⟨s[g.length / 2].val, 1⟩ := by
    simp only [medianOfGroup, ret_bind, ret_pure]
    change WeightedVal.mk ((s[g.length / 2]?.map WeightedVal.val).getD 0) 1 = _
    rw [hget]; rfl
  dsimp only
  simp only [hret_eq]
  refine ⟨trivial, ⟨s[g.length / 2], hperm.mem_iff.mp (List.getElem_mem hidx), rfl⟩, fun h5 => ?_⟩
  have hidx5 : g.length / 2 = 2 := by omega
  have hs5 : s.length = 5 := by omega
  have hpw := List.pairwise_iff_getElem.mp hsort
  constructor
  · rw [← (hperm.filter _).length_eq]
    have hsub : (s.take 3).length ≤
        (s.filter fun p => decide (p.val ≤ s[g.length / 2].val)).length := by
      have htake_le : ∀ a ∈ s.take 3, decide (a.val ≤ s[g.length / 2].val) = true := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi3 : i < 3 := by simp only [List.length_take, hs5] at hi; omega
        simp only [List.getElem_take, decide_eq_true_eq]
        by_cases hlt2 : i < 2
        · exact weightedVal_val_le_of_le (hpw i (g.length / 2) (by omega) hidx (by omega))
        · have heq2 : i = g.length / 2 := by omega
          subst heq2; exact le_rfl
      have hsub_t : (s.take 3).Sublist s := List.take_sublist 3 s
      calc (s.take 3).length
          = ((s.take 3).filter fun p => decide (p.val ≤ s[g.length / 2].val)).length := by
            rw [List.filter_eq_self.mpr htake_le]
        _ ≤ _ := (hsub_t.filter _).length_le
    simp only [List.length_take, hs5] at hsub; omega
  · rw [← (hperm.filter _).length_eq]
    have hsub : (s.drop 2).length ≤
        (s.filter fun p => decide (s[g.length / 2].val ≤ p.val)).length := by
      have hdrop_ge : ∀ a ∈ s.drop 2, decide (s[g.length / 2].val ≤ a.val) = true := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi3 : i < 3 := by simp only [List.length_drop, hs5] at hi; omega
        simp only [List.getElem_drop, decide_eq_true_eq]
        by_cases h0 : i = 0
        · subst h0; simp [hidx5]
        · exact weightedVal_val_le_of_le (hpw (g.length / 2) (2 + i) hidx (by omega) (by omega))
      have hsub_d : (s.drop 2).Sublist s := List.drop_sublist 2 s
      calc (s.drop 2).length
          = ((s.drop 2).filter fun p => decide (s[g.length / 2].val ≤ p.val)).length := by
            rw [List.filter_eq_self.mpr hdrop_ge]
        _ ≤ _ := (hsub_d.filter _).length_le
    simp only [List.length_drop, hs5] at hsub; omega

/-- Compute the list of group medians for `gs : List (List WeightedVal)`. -/
noncomputable def mapMedians : List (List WeightedVal) → TimeM ℕ (List WeightedVal)
  | [] => return []
  | g :: gs => do
    let m ← medianOfGroup g
    let ms ← mapMedians gs
    return m :: ms

private theorem mapMedians_length (gs : List (List WeightedVal)) :
    (mapMedians gs).ret.length = gs.length := by
  induction gs with
  | nil => simp [mapMedians]
  | cons g gs ih => simp [mapMedians, ih]

private theorem mapMedians_time_le (gs : List (List WeightedVal))
    (hg : ∀ g ∈ gs, g.length ≤ 5) :
    (mapMedians gs).time ≤ 16 * gs.length := by
  induction gs with
  | nil => simp [mapMedians]
  | cons g gs ih =>
    simp only [mapMedians, time_bind, time_pure, add_zero, List.length_cons]
    have h1 := medianOfGroup_time_le (hg g List.mem_cons_self)
    have h2 := ih fun x hx => hg x (List.mem_cons_of_mem g hx)
    omega

private theorem mapMedians_wt_one (gs : List (List WeightedVal))
    (hg : ∀ g ∈ gs, 1 ≤ g.length) :
    ∀ m ∈ (mapMedians gs).ret, m.wt = 1 := by
  induction gs with
  | nil => intro m hm; simp [mapMedians] at hm
  | cons g gs ih =>
    intro m hm
    simp only [mapMedians, ret_bind, ret_pure, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact (medianOfGroup_props (hg g List.mem_cons_self)).1
    · exact ih (fun x hx => hg x (List.mem_cons_of_mem g hx)) m hm'

private theorem mapMedians_totalWeight (gs : List (List WeightedVal))
    (hg : ∀ g ∈ gs, 1 ≤ g.length) :
    totalWeight (mapMedians gs).ret = gs.length := by
  have hlen := mapMedians_length gs
  have hwt := mapMedians_wt_one gs hg
  suffices ∀ (ms : List WeightedVal), (∀ m ∈ ms, m.wt = 1) → totalWeight ms = ms.length by
    rw [this _ hwt, hlen]
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro hm
    rw [totalWeight_cons, hm m List.mem_cons_self,
      ih fun x hx => hm x (List.mem_cons_of_mem m hx), List.length_cons]
    omega

private theorem mapMedians_count_le_pivot (gs : List (List WeightedVal)) (piv : ℝ)
    (hg : ∀ g ∈ gs, 1 ≤ g.length ∧ g.length ≤ 5) :
    3 * (wLe (mapMedians gs).ret piv) ≤
      (gs.flatten.filter fun p => decide (p.val ≤ piv)).length +
      3 * (gs.filter fun g => decide (g.length < 5)).length ∧
    3 * (totalWeight (mapMedians gs).ret - wLt (mapMedians gs).ret piv) ≤
      (gs.flatten.filter fun p => decide (piv ≤ p.val)).length +
      3 * (gs.filter fun g => decide (g.length < 5)).length := by
  induction gs with
  | nil => simp [mapMedians, wLe, wLt, totalWeight]
  | cons g gs ih =>
    obtain ⟨ih1, ih2⟩ := ih fun x hx => hg x (List.mem_cons_of_mem g hx)
    have hg0 := hg g List.mem_cons_self
    obtain ⟨hwt, _, h5⟩ := medianOfGroup_props hg0.1
    have htot_g : totalWeight ((medianOfGroup g).ret :: (mapMedians gs).ret) =
        1 + totalWeight (mapMedians gs).ret := by rw [totalWeight_cons, hwt]
    simp only [mapMedians, ret_bind, ret_pure, List.flatten_cons, List.filter_append,
      List.length_append]
    have hle_lt : wLt (mapMedians gs).ret piv ≤ totalWeight (mapMedians gs).ret := by
      have := wLt_add_wEq (mapMedians gs).ret piv
      have := wLe_add_wGt (mapMedians gs).ret piv; omega
    by_cases hg5 : g.length < 5
    · rw [List.filter_cons, ite_eq_left (decide_eq_true hg5), List.length_cons]
      have hwLe_step : wLe ((medianOfGroup g).ret :: (mapMedians gs).ret) piv ≤
          1 + wLe (mapMedians gs).ret piv := by
        simp only [wLe, List.filter_cons]; split_ifs
        · rw [totalWeight_cons, hwt]
        · omega
      have hwLt_step : wLt (mapMedians gs).ret piv ≤
          wLt ((medianOfGroup g).ret :: (mapMedians gs).ret) piv := by
        simp only [wLt, List.filter_cons]; split_ifs
        · rw [totalWeight_cons, hwt]; omega
        · exact le_rfl
      omega
    · have hnotlt : ¬(decide (g.length < 5) = true) := by simp [hg5]
      rw [List.filter_cons, ite_eq_right hnotlt]
      obtain ⟨h3_le, h3_ge⟩ := h5 (by omega)
      constructor
      · simp only [wLe, List.filter_cons]
        by_cases hmp : (medianOfGroup g).ret.val ≤ piv
        · rw [ite_eq_left (decide_eq_true hmp), totalWeight_cons, hwt]
          have hsub : (g.filter fun p => decide (p.val ≤ (medianOfGroup g).ret.val)).length ≤
              (g.filter fun p => decide (p.val ≤ piv)).length :=
            list_filter_length_mono g fun p _ hp => by
              simp only [decide_eq_true_eq] at hp ⊢; exact hp.trans hmp
          change 3 * (1 + wLe (mapMedians gs).ret piv) ≤ _
          omega
        · rw [ite_eq_right (by simp [hmp])]
          change 3 * wLe (mapMedians gs).ret piv ≤ _
          omega
      · simp only [wLt, List.filter_cons]
        by_cases hmp : (medianOfGroup g).ret.val < piv
        · rw [htot_g, ite_eq_left (decide_eq_true hmp), totalWeight_cons, hwt]
          change 3 * (1 + totalWeight (mapMedians gs).ret - (1 + wLt (mapMedians gs).ret piv)) ≤ _
          omega
        · rw [htot_g, ite_eq_right (by simp [hmp])]
          have hpiv_le : piv ≤ (medianOfGroup g).ret.val := le_of_not_gt hmp
          have hsub : (g.filter fun p => decide ((medianOfGroup g).ret.val ≤ p.val)).length ≤
              (g.filter fun p => decide (piv ≤ p.val)).length :=
            list_filter_length_mono g fun p _ hp => by
              simp only [decide_eq_true_eq] at hp ⊢; exact hpiv_le.trans hp
          change 3 * (1 + totalWeight (mapMedians gs).ret - wLt (mapMedians gs).ret piv) ≤ _
          omega

/-! ## Deterministic `O(n)` BFPRT weighted selection and weighted median -/

/-- Partition `xs` into `(lt, eq, gt)` relative to `piv` in `xs.length` ticks. -/
noncomputable def partitionWeighted (piv : ℝ) (xs : List WeightedVal) :
    TimeM ℕ (List WeightedVal × List WeightedVal × List WeightedVal) := do
  TimeM.tick xs.length
  let lt := xs.filter fun p => decide (p.val < piv)
  let eq := xs.filter fun p => decide (p.val = piv)
  let gt := xs.filter fun p => decide (piv < p.val)
  return (lt, eq, gt)

/-- Deterministic `O(n)` BFPRT weighted selection: given `1 ≤ target ≤ totalWeight xs`, returns
`m : ℝ` with `wLt xs m < target ≤ wLe xs m` in `≤ 400 * xs.length` steps. -/
noncomputable def weightedSelectTimeM (xs : List WeightedVal) (target : ℕ) : TimeM ℕ ℝ :=
  if xs.length < 60 then do
    let s ← mergeSort xs
    scanWeighted target s
  else do
    TimeM.tick xs.length
    let gs := groupsOf5 xs
    let meds ← mapMedians gs
    let piv ←
      if hmed : meds.length < xs.length then
        weightedSelectTimeM meds ((meds.length + 1) / 2)
      else
        return 0
    let (lt, eq, gt) ← partitionWeighted piv xs
    TimeM.tick xs.length
    let wL := totalWeight lt
    let wE := totalWeight eq
    if lt.length < xs.length ∧ target ≤ wL then
      weightedSelectTimeM lt target
    else if gt.length < xs.length ∧ wL + wE < target then
      weightedSelectTimeM gt (target - wL - wE)
    else
      return piv
termination_by xs.length
decreasing_by
  · exact hmed
  · omega
  · omega

theorem weightedSelectTimeM_spec :
    ∀ (n : ℕ) (xs : List WeightedVal) (target : ℕ),
      xs.length = n → 1 ≤ target → target ≤ totalWeight xs →
      let res := weightedSelectTimeM xs target
      wLt xs res.ret < target ∧ target ≤ wLe xs res.ret ∧
      res.time ≤ 400 * xs.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs target hlen h1 htot
    unfold weightedSelectTimeM
    by_cases hsmall : xs.length < 60
    · rw [ite_eq_left hsmall]
      simp only [ret_bind, time_bind]
      set s := (mergeSort xs).ret
      have hsort : s.Pairwise (· ≤ ·) := mergeSort_sorted xs
      have hperm : s.Perm xs := mergeSort_perm xs
      have htot_s : target ≤ totalWeight s := by rwa [totalWeight_perm hperm]
      obtain ⟨h_lt, h_le, _⟩ := scanWeighted_correct s target hsort h1 htot_s
      rw [wLt_perm hperm] at h_lt
      rw [wLe_perm hperm] at h_le
      refine ⟨h_lt, h_le, ?_⟩
      have ht1 := mergeSort_time xs
      have ht2 : (scanWeighted target s).time ≤ xs.length := by
        calc (scanWeighted target s).time ≤ s.length := scanWeighted_time_le target s
          _ = xs.length := mergeSort_same_length xs
      have hlog : Nat.clog 2 xs.length ≤ 6 := by
        calc Nat.clog 2 xs.length ≤ Nat.clog 2 60 := Nat.clog_monotone 2 (by omega)
          _ ≤ 6 := by decide
      nlinarith
    · rw [ite_eq_right hsmall]
      simp only [ret_bind, time_bind, time_tick]
      set gs := groupsOf5 xs
      set meds := (mapMedians gs).ret
      have hgs_len : gs.length = (xs.length + 4) / 5 := groupsOf5_length xs
      have hmeds_len : meds.length = gs.length := mapMedians_length gs
      have hgs_prop : ∀ g ∈ gs, 1 ≤ g.length ∧ g.length ≤ 5 := groupsOf5_mem_nonempty_and_le5 xs
      have hmeds_tot : totalWeight meds = gs.length :=
        mapMedians_totalWeight gs (fun g hg => (hgs_prop g hg).1)
      have hmeds_lt_xs : meds.length < xs.length := by omega
      rw [dite_eq_left hmeds_lt_xs]
      simp only [ret_bind, time_bind, time_tick]
      have hmeds_lt : meds.length < n := by omega
      have hmeds_pos : 1 ≤ (meds.length + 1) / 2 := by omega
      have hmeds_le : (meds.length + 1) / 2 ≤ totalWeight meds := by omega
      obtain ⟨hpiv_lt, hpiv_le, hpiv_time⟩ :=
        ih meds.length hmeds_lt meds ((meds.length + 1) / 2) rfl hmeds_pos hmeds_le
      set piv := (weightedSelectTimeM meds ((meds.length + 1) / 2)).ret
      set lt := xs.filter fun p => decide (p.val < piv)
      set eq := xs.filter fun p => decide (p.val = piv)
      set gt := xs.filter fun p => decide (piv < p.val)
      have hlt_eq_w : totalWeight lt = wLt xs piv := rfl
      have heq_eq_w : totalWeight eq = wEq xs piv := rfl
      -- BFPRT pivot size bounds: `lt.length` and `gt.length` are both `≤ n - 3 * ((g + 1) / 2 - 1)`
      obtain ⟨hcnt_le, hcnt_ge⟩ := mapMedians_count_le_pivot gs piv hgs_prop
      have hlt5 : (gs.filter fun g => decide (g.length < 5)).length ≤ 1 := groupsOf5_count_lt5 xs
      have hflat : gs.flatten = xs := groupsOf5_flatten xs
      rw [hflat] at hcnt_le hcnt_ge
      change 3 * wLe meds piv ≤ _ at hcnt_le
      change 3 * (totalWeight meds - wLt meds piv) ≤ _ at hcnt_ge
      have hcompl_lt :
          lt.length + (xs.filter fun p => decide (piv ≤ p.val)).length = xs.length := by
        have h1 : ∀ l : List WeightedVal,
            (l.filter fun p => decide (p.val < piv)).length +
            (l.filter fun p => decide (piv ≤ p.val)).length = l.length := by
          intro l; induction l with
          | nil => rfl
          | cons a as ihl =>
            simp only [List.filter_cons, List.length_cons]
            by_cases h : a.val < piv
            · have h2 : ¬piv ≤ a.val := not_le.mpr h; simp [h, h2]; omega
            · have h2 : piv ≤ a.val := le_of_not_gt h; simp [h, h2]; omega
        exact h1 xs
      have hcompl_gt :
          gt.length + (xs.filter fun p => decide (p.val ≤ piv)).length = xs.length := by
        have h1 : ∀ l : List WeightedVal,
            (l.filter fun p => decide (piv < p.val)).length +
            (l.filter fun p => decide (p.val ≤ piv)).length = l.length := by
          intro l; induction l with
          | nil => rfl
          | cons a as ihl =>
            simp only [List.filter_cons, List.length_cons]
            by_cases h : piv < a.val
            · have h2 : ¬a.val ≤ piv := not_le.mpr h; simp [h, h2]; omega
            · have h2 : a.val ≤ piv := le_of_not_gt h; simp [h, h2]; omega
        exact h1 xs
      have hlt_len_le : 20 * (meds.length + lt.length) ≤ 19 * xs.length := by omega
      have hgt_len_le : 20 * (meds.length + gt.length) ≤ 19 * xs.length := by omega
      have hlt_strict : lt.length < xs.length := by omega
      have hgt_strict : gt.length < xs.length := by omega
      have hmed_time : (mapMedians gs).time ≤ 16 * gs.length :=
        mapMedians_time_le gs (fun g hg => (hgs_prop g hg).2)
      have hpart_ret : (partitionWeighted piv xs).ret = (lt, eq, gt) := by
        simp [partitionWeighted, lt, eq, gt]
      have hpart_time : (partitionWeighted piv xs).time = xs.length := by
        simp [partitionWeighted]
      rw [hpart_ret, hpart_time]
      dsimp only
      by_cases ht_lt : target ≤ wLt xs piv
      · have hcond1 : lt.length < xs.length ∧ target ≤ totalWeight lt := ⟨hlt_strict, ht_lt⟩
        rw [ite_eq_left hcond1]
        obtain ⟨ih_lt, ih_le, ih_time⟩ :=
          ih lt.length (by omega) lt target rfl h1 ht_lt
        set m := (weightedSelectTimeM lt target).ret
        have hm_lt_piv : m < piv := by
          by_contra hge; push Not at hge
          have hall : wLt lt m = totalWeight lt := by
            unfold wLt; congr 1
            rw [List.filter_eq_self]
            intro p hp
            have hp_lt : p.val < piv := of_decide_eq_true (List.mem_filter.mp hp).2
            exact decide_eq_true (lt_of_lt_of_le hp_lt hge)
          omega
        refine ⟨?_, ?_, ?_⟩
        · rwa [← wLt_filter_lt xs hm_lt_piv]
        · rwa [← wLe_filter_lt xs hm_lt_piv]
        · omega
      · have hnot1 : ¬(lt.length < xs.length ∧ target ≤ totalWeight lt) := fun h => ht_lt h.2
        rw [ite_eq_right hnot1]
        by_cases ht_gt : wLt xs piv + wEq xs piv < target
        · have hcond2 : gt.length < xs.length ∧ totalWeight lt + totalWeight eq < target :=
            ⟨hgt_strict, ht_gt⟩
          rw [ite_eq_left hcond2]
          have htot_gt : target - totalWeight lt - totalWeight eq ≤ totalWeight gt := by
            have := wLt_add_wEq xs piv; have := wLe_add_wGt xs piv
            change target - wLt xs piv - wEq xs piv ≤ wGt xs piv; omega
          obtain ⟨ih_lt, ih_le, ih_time⟩ :=
            ih gt.length (by omega) gt (target - totalWeight lt - totalWeight eq)
              rfl (by omega) htot_gt
          set m := (weightedSelectTimeM gt (target - totalWeight lt - totalWeight eq)).ret
          have hpiv_lt_m : piv < m := by
            by_contra hle; push Not at hle
            have h0 : wLe gt m = 0 := by
              unfold wLe
              have hnil : (gt.filter fun p => decide (p.val ≤ m)) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp
                have hp_gt : piv < p.val := of_decide_eq_true (List.mem_filter.mp hp).2
                simp [show ¬p.val ≤ m by linarith]
              rw [hnil]; rfl
            omega
          have hle_sum : wLe xs piv = totalWeight lt + totalWeight eq :=
            (wLt_add_wEq xs piv).symm
          have h1 := wLt_filter_gt xs hpiv_lt_m
          have h2 := wLe_filter_gt xs hpiv_lt_m
          change wLe xs piv + wLt gt m = wLt xs m at h1
          change wLe xs piv + wLe gt m = wLe xs m at h2
          refine ⟨by omega, by omega, by omega⟩
        · have hnot2 : ¬(gt.length < xs.length ∧ totalWeight lt + totalWeight eq < target) :=
            fun h => ht_gt h.2
          rw [ite_eq_right hnot2, ret_pure, time_pure]
          have := wLt_add_wEq xs piv
          refine ⟨by omega, by omega, ?_⟩
          omega

/-- Deterministic `O(n)` weighted median of a list of `WeightedVal`. -/
noncomputable def weightedMedianTimeM (xs : List WeightedVal) : TimeM ℕ ℝ := do
  TimeM.tick xs.length
  let W := totalWeight xs
  weightedSelectTimeM xs ((W + 1) / 2)

theorem weightedMedianTimeM_spec (xs : List WeightedVal) (hW : 0 < totalWeight xs) :
    let res := weightedMedianTimeM xs
    2 * wLt xs res.ret ≤ totalWeight xs ∧
    2 * wGt xs res.ret ≤ totalWeight xs ∧
    res.time ≤ 401 * xs.length := by
  simp only [weightedMedianTimeM, ret_bind, time_bind, time_tick]
  obtain ⟨hlt, hle, htime⟩ :=
    weightedSelectTimeM_spec xs.length xs ((totalWeight xs + 1) / 2) rfl (by omega) (by omega)
  have hcompl := wLe_add_wGt xs (weightedSelectTimeM xs ((totalWeight xs + 1) / 2)).ret
  refine ⟨by omega, by omega, by omega⟩

/-! ## Sorted and unsorted binary search via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

/-- Binary search on a sorted array `arr` within `[L, R)` maintaining `dec lo = false`,
`dec hi = true`, and every element outside `[L, R)` lies outside `(lo, hi)`. -/
noncomputable def binarySearchArr (arr : Array ℝ) (dec : ℝ → TimeM ℕ Bool)
    (L R : ℕ) (lo hi : ℝ) : TimeM ℕ (ℝ × ℝ) :=
  if h : L < R then
    let mid := (L + R) / 2
    if hmid : mid < arr.size then do
      TimeM.tick 1
      let v := arr[mid]
      if v ≤ lo then
        binarySearchArr arr dec (mid + 1) R lo hi
      else if hi ≤ v then
        binarySearchArr arr dec L mid lo hi
      else do
        let b ← dec v
        TimeM.tick 1
        if b then
          binarySearchArr arr dec L mid lo v
        else
          binarySearchArr arr dec (mid + 1) R v hi
    else
      return (lo, hi)
  else
    return (lo, hi)
termination_by R - L
decreasing_by
  all_goals omega

private theorem binarySearchArr_spec (arr : Array ℝ) (dec : ℝ → TimeM ℕ Bool) (T_dec : ℕ)
    (hsort : ∀ i j (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j])
    (htime : ∀ x, (dec x).time ≤ T_dec) :
    ∀ (d L R : ℕ) (lo hi : ℝ),
      R - L = d → L ≤ R → R ≤ arr.size →
      lo < hi → (dec lo).ret = false → (dec hi).ret = true →
      (∀ i (hi_sz : i < arr.size), i < L → arr[i] ≤ lo) →
      (∀ i (hi_sz : i < arr.size), R ≤ i → hi ≤ arr[i]) →
      let res := binarySearchArr arr dec L R lo hi
      lo ≤ res.ret.1 ∧ res.ret.1 < res.ret.2 ∧ res.ret.2 ≤ hi ∧
      (dec res.ret.1).ret = false ∧ (dec res.ret.2).ret = true ∧
      (∀ i (hi_sz : i < arr.size), ¬(res.ret.1 < arr[i] ∧ arr[i] < res.ret.2)) ∧
      res.time ≤ Nat.clog 2 (d + 1) * (T_dec + 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L R lo hi hd hLR hRsz hlt hlo hhi hleft hright
    unfold binarySearchArr
    by_cases hL : L < R
    · rw [dite_eq_left hL]
      set mid := (L + R) / 2
      have hmid_sz : mid < arr.size := by omega
      rw [dite_eq_left hmid_sz]
      simp only [ret_bind, time_bind, time_tick]
      set v := arr[mid]
      have hstep_clog : ∀ d', d' ≤ d / 2 → Nat.clog 2 (d' + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
        intro d' hd'
        have hd1 : 1 ≤ d := by omega
        have hclog_pos : 1 ≤ Nat.clog 2 (d + 1) := by
          have h1 : 1 ≤ Nat.clog 2 2 := by decide
          have h2 : Nat.clog 2 2 ≤ Nat.clog 2 (d + 1) := Nat.clog_monotone 2 (by omega)
          omega
        have hhalf := clog2_half_le (d + 1)
        have hle_arg : d' + 1 ≤ (d + 1 + 1) / 2 := by omega
        have hmono := Nat.clog_monotone 2 hle_arg
        omega
      by_cases hv_lo : v ≤ lo
      · rw [ite_eq_left hv_lo]
        have hleft' : ∀ i (hi_sz : i < arr.size), i < mid + 1 → arr[i] ≤ lo := by
          intro i hi_sz hi_lt
          exact (hsort i mid hi_sz hmid_sz (by omega)).trans hv_lo
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
          ih (R - (mid + 1)) (by omega) (mid + 1) R lo hi rfl (by omega) hRsz
            hlt hlo hhi hleft' hright
        have hcl := hstep_clog (R - (mid + 1)) (by omega)
        refine ⟨r1, r2, r3, r4, r5, r6, ?_⟩
        nlinarith
      · rw [ite_eq_right hv_lo]
        by_cases hv_hi : hi ≤ v
        · rw [ite_eq_left hv_hi]
          have hright' : ∀ i (hi_sz : i < arr.size), mid ≤ i → hi ≤ arr[i] := by
            intro i hi_sz hi_ge
            exact hv_hi.trans (hsort mid i hmid_sz hi_sz hi_ge)
          obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
            ih (mid - L) (by omega) L mid lo hi rfl (by omega) (by omega)
              hlt hlo hhi hleft hright'
          have hcl := hstep_clog (mid - L) (by omega)
          refine ⟨r1, r2, r3, r4, r5, r6, ?_⟩
          nlinarith
        · rw [ite_eq_right hv_hi]
          simp only [ret_bind, time_bind, time_tick]
          have hv_in : lo < v ∧ v < hi := ⟨lt_of_not_ge hv_lo, lt_of_not_ge hv_hi⟩
          have hdt := htime v
          by_cases hb : (dec v).ret = true
          · rw [ite_eq_left hb]
            have hright' : ∀ i (hi_sz : i < arr.size), mid ≤ i → v ≤ arr[i] := fun i hi_sz hi_ge =>
              hsort mid i hmid_sz hi_sz hi_ge
            obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
              ih (mid - L) (by omega) L mid lo v rfl (by omega) (by omega)
                hv_in.1 hlo hb hleft hright'
            have hcl := hstep_clog (mid - L) (by omega)
            refine ⟨r1, r2, r3.trans hv_in.2.le, r4, r5, r6, ?_⟩
            nlinarith
          · rw [ite_eq_right hb]
            have hbf : (dec v).ret = false := Bool.eq_false_iff.mpr hb
            have hleft' : ∀ i (hi_sz : i < arr.size), i < mid + 1 → arr[i] ≤ v :=
              fun i hi_sz hi_lt => hsort i mid hi_sz hmid_sz (by omega)
            obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
              ih (R - (mid + 1)) (by omega) (mid + 1) R v hi rfl (by omega) hRsz
                hv_in.2 hbf hhi hleft' hright
            have hcl := hstep_clog (R - (mid + 1)) (by omega)
            refine ⟨hv_in.1.le.trans r1, r2, r3, r4, r5, r6, ?_⟩
            nlinarith
    · dsimp only
      rw [dite_eq_right hL, ret_pure, time_pure]
      have hEq : L = R := by omega
      refine ⟨le_rfl, hlt, le_rfl, hlo, hhi, fun i hi_sz => ?_, Nat.zero_le _⟩
      rintro ⟨h1, h2⟩
      by_cases hiL : i < L
      · have := hleft i hi_sz hiL; linarith
      · have := hright i hi_sz (by omega); linarith

/-- Sort `xs` using `Cslib.Algorithms.Lean.TimeM.mergeSort`, then binary-search against `dec`
starting from `(lo, hi)`, returning `(lo', hi') ⊆ (lo, hi)` free of all points in `xs`. -/
noncomputable def binarySearchListTimeM (xs : List ℝ) (dec : ℝ → TimeM ℕ Bool) (lo hi : ℝ) :
    TimeM ℕ (ℝ × ℝ) := do
  let s ← mergeSort xs
  TimeM.tick s.length
  let arr := s.toArray
  binarySearchArr arr dec 0 arr.size lo hi

theorem binarySearchListTimeM_spec (xs : List ℝ) (dec : ℝ → TimeM ℕ Bool) (T_dec : ℕ)
    (lo hi : ℝ) (hlt : lo < hi) (hlo : (dec lo).ret = false) (hhi : (dec hi).ret = true)
    (htime : ∀ x, (dec x).time ≤ T_dec) :
    let res := binarySearchListTimeM xs dec lo hi
    lo ≤ res.ret.1 ∧ res.ret.1 < res.ret.2 ∧ res.ret.2 ≤ hi ∧
    (dec res.ret.1).ret = false ∧ (dec res.ret.2).ret = true ∧
    (∀ v ∈ xs, ¬(res.ret.1 < v ∧ v < res.ret.2)) ∧
    res.time ≤ xs.length * Nat.clog 2 xs.length + xs.length +
      Nat.clog 2 (xs.length + 1) * (T_dec + 2) := by
  dsimp only
  simp only [binarySearchListTimeM, ret_bind, time_bind, time_tick]
  set s := (mergeSort xs).ret
  have hsort_list : s.Pairwise (· ≤ ·) := mergeSort_sorted xs
  have hperm : s.Perm xs := mergeSort_perm xs
  have hlen : s.length = xs.length := mergeSort_same_length xs
  have hsort_arr : ∀ i j (hi_sz : i < s.toArray.size) (hj_sz : j < s.toArray.size),
      i ≤ j → s.toArray[i] ≤ s.toArray[j] := by
    intro i j hi_sz hj_sz hij
    have hi' : i < s.length := by simpa using hi_sz
    have hj' : j < s.length := by simpa using hj_sz
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hpw := List.pairwise_iff_getElem.mp hsort_list
      exact hpw i j hi' hj' (by omega)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
    binarySearchArr_spec s.toArray dec T_dec hsort_arr htime s.toArray.size 0 s.toArray.size
      lo hi (by omega) (Nat.zero_le _) le_rfl hlt hlo hhi
      (fun _ _ h => by omega) (fun _ hi_sz h => by omega)
  refine ⟨r1, r2, r3, r4, r5, fun v hv => ?_, ?_⟩
  · have hvs : v ∈ s := hperm.mem_iff.mpr hv
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hvs
    have hi_sz : i < s.toArray.size := by simpa using hi'
    exact r6 i hi_sz
  · have hms := mergeSort_time xs
    have hsz : s.toArray.size = xs.length := by simp [hlen]
    have hclog : Nat.clog 2 (s.toArray.size + 1) = Nat.clog 2 (xs.length + 1) := by rw [hsz]
    rw [hclog] at r7
    omega

end Papers.arxiv_1507_03819
