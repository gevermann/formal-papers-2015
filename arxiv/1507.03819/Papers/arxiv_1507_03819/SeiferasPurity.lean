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

public import Papers.arxiv_1507_03819.SeiferasWires
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Seiferas (2009) Stranger Invariant and Root-Subtree Purity

This module proves that `seiferasSortNet h : ComparatorNet (2 ^ h)` sorts every input in every
linear order (`seiferasSortNet_sorts`). For `h ≥ 6`, we maintain the Seiferas (2009) inductive
stranger-count invariant (`SeifStrangerInv h t x`):
1. Root-subtree purity: every item in any bag at `d ≥ dRoot t` is native to its `dRoot t`-ancestor.
2. Quantitative stranger bound: for every `d ≥ dRoot t`, `b < 2 ^ d`, `j ≥ 1`, the number of
   `j`-strangers in bag `(d, b)` is at most `(1 / 2048) * (1 / 640) ^ (j - 1) * seifCap h t d`.
At `t_end = seifEndTime h` (`dRoot = h - 4`), every `16`-wire subtree holds its exact native block,
so `seifEndgameNet h` and `relabelNet (seifFinalEquiv hh).symm` sort every permutation to the
identity; `sorts_of_sorts_perm` lifts this to arbitrary linear orders.
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Elementary geometric-series and `List.countP` helpers -/

theorem geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q)
  | 0 => by simp; linarith
  | n + 1 => by
    rw [Finset.sum_range_succ']
    have ih := geom_sum_le hq0 hq1 n
    have hmul : ∑ k ∈ Finset.range n, q ^ (k + 1) = q * ∑ k ∈ Finset.range n, q ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hmul, pow_zero]
    have h1q : (0 : ℝ) < 1 - q := by linarith
    have hstep : q * ∑ k ∈ Finset.range n, q ^ k ≤ q * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have halg : q * (1 / (1 - q)) + 1 = 1 / (1 - q) := by field_simp; ring
    linarith

theorem geom_sum_pos_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ q / (1 - q) := by
  have hmul : ∑ k ∈ Finset.range n, q ^ (k + 1) = q * ∑ k ∈ Finset.range n, q ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [hmul]
  have hstep := mul_le_mul_of_nonneg_left (geom_sum_le hq0 hq1 n) hq0
  linarith [show q * (1 / (1 - q)) = q / (1 - q) by ring]

theorem countP_eq_card_fin {α : Type*} (L : List α) {m : ℕ} (hlen : L.length = m)
    (p : α → Bool) :
    L.countP p = #{i : Fin m | p (L[i.1]'(by omega)) = true} := by
  induction L generalizing m with
  | nil => subst hlen; simp
  | cons a as ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.countP_cons, ih hlen, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      exact Nat.add_comm _ _

theorem countP_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool) :
    ((List.range n).flatMap f).countP p = ∑ k ∈ Finset.range n, (f k).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append, ih,
      Finset.sum_range_succ]

theorem countP_finRange {N : ℕ} (p : Fin N → Bool) :
    (List.finRange N).countP p = #{w : Fin N | p w = true} := by
  rw [countP_eq_card_fin (List.finRange N) (List.length_finRange) p]
  refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_finRange] at hi ⊢
    exact hi
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨w, by simp [hw], rfl⟩

theorem countP_slice_le_card {α : Type*} (L : List α) {m a len : ℕ}
    (hlen : L.length = m) (ha : a + len ≤ m) (p : α → Bool) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k < len, P (a + k)) :
    ((L.drop a).take len).countP p ≤ #{i : Fin m | P i.1 ∧ p (L[i.1]'(by omega)) = true} := by
  have hsl_len : ((L.drop a).take len).length = len := by
    simp only [List.length_take, List.length_drop, hlen]; omega
  rw [countP_eq_card_fin _ hsl_len p]
  refine Finset.card_le_card_of_injOn (fun k : Fin len => ⟨a + k.1, by omega⟩) ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨hP k.1 k.2, ?_⟩
    simpa [List.getElem_take, List.getElem_drop] using hk
  · intro x _ y _ hxy
    exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)

theorem countP_mono {α : Type*} (L : List α) {p q : α → Bool}
    (h : ∀ a ∈ L, p a = true → q a = true) : L.countP p ≤ L.countP q := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    by_cases hp : p a = true
    · have hq := h a List.mem_cons_self hp
      simp [hp, hq]; omega
    · simp [hp]; split_ifs <;> omega

theorem countP_add_compl {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p + L.countP (fun a => !p a) = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem countP_or_le {α : Type*} (L : List α) (p q : α → Bool) :
    L.countP (fun a => p a || q a) ≤ L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_or_eq_of_disj {α : Type*} (L : List α) (p q : α → Bool)
    (hd : ∀ a ∈ L, ¬(p a = true ∧ q a = true)) :
    L.countP (fun a => p a || q a) = L.countP p + L.countP q := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have h1 := ih fun x hx => hd x (List.mem_cons_of_mem a hx)
    have ha := hd a List.mem_cons_self
    cases hp : p a <;> cases hq : q a
    · simp; omega
    · simp; omega
    · simp; omega
    · exact absurd ⟨hp, hq⟩ ha

theorem countP_eq_zero_iff {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = 0 ↔ ∀ a ∈ L, p a = false := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.mem_cons, forall_eq_or_imp]
    cases p a <;> simp [ih]

theorem countP_fringes_le {α : Type*} (L : List α) {r f down : ℕ}
    (hfd : f + down = r) (p : α → Bool) :
    (L.take f).countP p + (L.drop (r + down)).countP p ≤ L.countP p := by
  have h1 : L = L.take f ++ (L.drop f).take down ++ (L.drop r).take down ++ L.drop (r + down) := by
    have a1 := (List.take_append_drop f L).symm
    have a2 := (List.take_append_drop down (L.drop f)).symm
    have a3 : (L.drop f).drop down = L.drop r := by rw [List.drop_drop, hfd]
    have a4 := (List.take_append_drop down (L.drop r)).symm
    have a5 : (L.drop r).drop down = L.drop (r + down) := by rw [List.drop_drop]
    conv_lhs => rw [a1, a2, a3, a4, a5]
    simp [List.append_assoc]
  conv_rhs => rw [h1]
  simp only [List.countP_append]
  omega

theorem countP_allWires_eq {h t : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (p : Fin (2 ^ h) → Bool) :
    ∑ d ∈ Finset.range h, ∑ b ∈ Finset.range (2 ^ d), (seifWires h t d b).countP p =
      #{w : Fin (2 ^ h) | p w = true} := by
  have h1 : (seifAllWires h t).countP p = (List.finRange (2 ^ h)).countP p :=
    (seifAllWires_perm hh t hlt).countP_eq p
  rw [← countP_finRange, ← h1, seifAllWires_eq]
  have hfl : ∀ (ds : List ℕ),
      ((ds.flatMap fun d => (List.range (2 ^ d)).map fun b => (d, b)).flatMap
          fun q => seifWires h t q.1 q.2).countP p =
        (ds.map fun d =>
          ((List.range (2 ^ d)).flatMap fun b => seifWires h t d b).countP p).sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds' ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.countP_append, List.map_cons,
        List.sum_cons, ih, List.flatMap_map]
  rw [hfl]
  have hsum : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hsum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [countP_flatMap_range]

theorem subtree_sum_eq_level_sum {h d0 b0 : ℕ} (hd0 : d0 < h) (hb0 : b0 < 2 ^ d0)
    (f : ℕ → ℕ → ℕ) :
    ∑ d' ∈ Finset.range h,
        (if d0 ≤ d' then
          ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d0) = b0), f d' b'
         else 0) =
      ∑ m ∈ Finset.range (h - d0), ∑ c ∈ Finset.range (2 ^ m), f (d0 + m) (b0 * 2 ^ m + c) := by
  have hsplit : Finset.range h =
      Finset.range d0 ∪ (Finset.range (h - d0)).image (fun m => d0 + m) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hk
      by_cases h1 : k < d0
      · exact Or.inl h1
      · exact Or.inr ⟨k - d0, by omega, by omega⟩
    · rintro (h1 | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range d0) ((Finset.range (h - d0)).image (fun m => d0 + m)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_image] at hk2
    obtain ⟨m, _, rfl⟩ := hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ d' ∈ Finset.range d0,
      (if d0 ≤ d' then
        ∑ b' ∈ (Finset.range (2 ^ d')).filter (fun b' => b' / 2 ^ (d' - d0) = b0), f d' b'
       else 0) = 0 := by
    apply Finset.sum_eq_zero; intro d' hd'
    rw [Finset.mem_range] at hd'
    rw [ite_eq_right (by omega : ¬d0 ≤ d')]
  rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ heq => by omega)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [ite_eq_left (by omega : d0 ≤ d0 + m), Nat.add_sub_cancel_left]
  refine Finset.sum_bij (fun b' _ => b' % 2 ^ m) ?_ ?_ ?_ ?_
  · intro b' _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h1 := Nat.div_add_mod a (2 ^ m)
    have h2 := Nat.div_add_mod b (2 ^ m)
    rw [ha'] at h1; rw [hb'] at h2; omega
  · intro c hc
    have hc2 := Finset.mem_range.mp hc
    refine ⟨b0 * 2 ^ m + c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by rw [pow_add]; nlinarith, ?_⟩
      rw [mul_comm b0, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc2, add_zero]
    · rw [mul_comm b0, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
  · intro b' hb'
    have hq := (Finset.mem_filter.mp hb').2
    have heq : b0 * 2 ^ m + b' % 2 ^ m = b' := by
      have := Nat.div_add_mod b' (2 ^ m); rw [hq] at this; linarith
    rw [heq]

/-! ## Strangers, thresholds, and `SeifStrangerInv` -/

/-- Item of rank `v` is a `j`-stranger (`j ≥ 1`) of bag `(d, b)` iff `j - 1 ≤ d` and `v` is not
native to the ancestor `(j - 1)` levels above `(d, b)`. -/
def isStranger (h d b j : ℕ) (v : Fin (2 ^ h)) : Prop :=
  j - 1 ≤ d ∧ v.1 / 2 ^ (h - d + (j - 1)) ≠ b / 2 ^ (j - 1)

instance (h d b j : ℕ) (v : Fin (2 ^ h)) : Decidable (isStranger h d b j v) :=
  inferInstanceAs (Decidable (j - 1 ≤ d ∧ v.1 / 2 ^ (h - d + (j - 1)) ≠ b / 2 ^ (j - 1)))

/-- Lower boundary of the native interval of the `(j - 1)`-th ancestor of `(d, b)`. -/
def strangerLo (h d b j : ℕ) : ℕ :=
  (b / 2 ^ (j - 1)) * 2 ^ (h - d + (j - 1))

/-- Upper boundary of the native interval of the `(j - 1)`-th ancestor of `(d, b)`. -/
def strangerHi (h d b j : ℕ) : ℕ :=
  (b / 2 ^ (j - 1) + 1) * 2 ^ (h - d + (j - 1))

theorem isStranger_iff_lt_or_ge {h d b j : ℕ} (hjd : j - 1 ≤ d) (v : Fin (2 ^ h)) :
    isStranger h d b j v ↔ v.1 < strangerLo h d b j ∨ strangerHi h d b j ≤ v.1 := by
  unfold isStranger strangerLo strangerHi
  have hpos : 0 < 2 ^ (h - d + (j - 1)) := by positivity
  simp only [hjd, true_and]
  have hdiv_lt : v.1 / 2 ^ (h - d + (j - 1)) < b / 2 ^ (j - 1) ↔
      v.1 < (b / 2 ^ (j - 1)) * 2 ^ (h - d + (j - 1)) :=
    Nat.div_lt_iff_lt_mul hpos
  have hdiv_gt : b / 2 ^ (j - 1) < v.1 / 2 ^ (h - d + (j - 1)) ↔
      (b / 2 ^ (j - 1) + 1) * 2 ^ (h - d + (j - 1)) ≤ v.1 := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos]
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (hdiv_lt.mp hlt)
    · exact Or.inr (hdiv_gt.mp hgt)
  · rintro (hlt | hge)
    · exact ne_of_lt (hdiv_lt.mpr hlt)
    · exact ne_of_gt (hdiv_gt.mpr hge)

theorem isStranger_succ_parent {h d b j : ℕ} (hd : 0 < d) (hdh : d ≤ h) (hj : 1 ≤ j)
    (v : Fin (2 ^ h)) :
    isStranger h d b (j + 1) v ↔ isStranger h (d - 1) (b / 2) j v := by
  unfold isStranger
  have hexp : h - d + j = h - (d - 1) + (j - 1) := by omega
  have hdiv : b / 2 ^ j = (b / 2) / 2 ^ (j - 1) := by
    have : j = 1 + (j - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
  have hle : j ≤ d ↔ j - 1 ≤ d - 1 := by omega
  simp only [Nat.add_sub_cancel, hle, hexp, hdiv]

theorem isStranger_child {h d b c j : ℕ} (hdh : d + 1 ≤ h) (hc : c < 2) (hj : 1 ≤ j)
    (v : Fin (2 ^ h)) :
    isStranger h (d + 1) (2 * b + c) (j + 1) v ↔ isStranger h d b j v := by
  rw [isStranger_succ_parent (by omega) hdh hj]
  have h1 : d + 1 - 1 = d := by omega
  have h2 : (2 * b + c) / 2 = b := by omega
  rw [h1, h2]

theorem isStranger_desc {h d b m c : ℕ} (hd : d + m < h) (hc : c < 2 ^ m)
    (v : Fin (2 ^ h)) :
    isStranger h (d + m) (b * 2 ^ m + c) (m + 1) v ↔ isStranger h d b 1 v := by
  unfold isStranger
  have hexp : h - (d + m) + m = h - d + 0 := by omega
  have hdiv : (b * 2 ^ m + c) / 2 ^ m = b := by
    rw [mul_comm b, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, add_zero]
  simp [hexp, hdiv]

/-- Number of `j`-strangers in bag `(d, b)` at step `t` under wire assignment `x`. -/
def strangerCount (h t d b j : ℕ) (x : Fin (2 ^ h) → Fin (2 ^ h)) : ℕ :=
  (seifWires h t d b).countP fun w => decide (isStranger h d b j (x w))

/-- Inductive Seiferas (2009) invariant at step `t` for wire assignment `x`. -/
structure SeifStrangerInv (h t : ℕ) (x : Fin (2 ^ h) → Fin (2 ^ h)) : Prop where
  pure_root : ∀ d < h, ∀ b < 2 ^ d, seifDRoot h t ≤ d → ∀ w ∈ seifWires h t d b,
    (x w).1 / 2 ^ (h - seifDRoot h t) = b / 2 ^ (d - seifDRoot h t)
  stranger_le : ∀ d < h, ∀ b < 2 ^ d, ∀ j ≥ 1, seifDRoot h t ≤ d →
    (strangerCount h t d b j x : ℝ) ≤
      (1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ (j - 1) * seifCap h t d

theorem seifStrangerInv_zero {h : ℕ} (x : Fin (2 ^ h) → Fin (2 ^ h)) :
    SeifStrangerInv h 0 x where
  pure_root d _ b _ _ w hw := by
    rw [seifWires_zero_eq] at hw
    split_ifs at hw with h0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [seifDRoot_zero, Nat.sub_zero, Nat.sub_zero, Nat.div_eq_of_lt (x w).2]
      simp
    · cases hw
  stranger_le d _ b _ j _ _ := by
    have h0 : strangerCount h 0 d b j x = 0 := by
      rw [strangerCount, seifWires_zero_eq]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩
        rw [countP_eq_zero_iff]
        intro w _
        rw [decide_eq_false_iff_not]
        intro ⟨hjd, hne⟩
        have hj1 : j - 1 = 0 := by omega
        rw [hj1, Nat.sub_zero, add_zero, pow_zero, Nat.div_one,
          Nat.div_eq_of_lt (x w).2] at hne
        exact hne rfl
      · simp
    rw [h0, Nat.cast_zero]
    have := seifCap_pos h 0 d
    positivity

/-! ## Subtree stranger sum bound -/

/-- Unified geometric upper bound on total non-native items in any subtree `Sub(d0, b0)`:
`(1/9) * μ * cap(t, d0)` when level `d0` is empty, and `(10/9) * μ * cap(t, d0)` in general. -/
theorem subtree_nonNative_le {h t d0 b0 : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4)
    {x : Fin (2 ^ h) → Fin (2 ^ h)} (str : SeifStrangerInv h t x)
    (hd0_ge : seifDRoot h t ≤ d0) (hd0_lt : d0 < h) (hb0 : b0 < 2 ^ d0) :
    (∑ m ∈ Finset.range (h - d0), ∑ c ∈ Finset.range (2 ^ m),
        (seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ) ≤
      (if seifBagSize h t d0 = 0 then (1 / 9 : ℝ) else (10 / 9 : ℝ)) *
        (1 / 2048 : ℝ) * seifCap h t d0 := by
  have hterm : ∀ m ∈ Finset.range (h - d0),
      (∑ c ∈ Finset.range (2 ^ m),
          ((seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
            (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ)) ≤
        (1 / 2048 : ℝ) * (1 / 10 : ℝ) ^ m * seifCap h t d0 := by
    intro m hm
    have hm_lt : m < h - d0 := Finset.mem_range.mp hm
    have hinner : ∀ c ∈ Finset.range (2 ^ m),
        ((seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
          (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ) ≤
          (1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ m * seifCap h t (d0 + m) := by
      intro c hc
      have hc2 : c < 2 ^ m := Finset.mem_range.mp hc
      have heq_cnt : (seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
            (fun w => decide (isStranger h d0 b0 1 (x w))) =
          strangerCount h t (d0 + m) (b0 * 2 ^ m + c) (m + 1) x := by
        rw [strangerCount]
        congr 1; funext w
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        exact (isStranger_desc (h := h) (by omega) hc2 (x w)).symm
      rw [heq_cnt]
      have hb' : b0 * 2 ^ m + c < 2 ^ (d0 + m) := by rw [pow_add]; nlinarith
      simpa using str.stranger_le (d0 + m) (by omega) (b0 * 2 ^ m + c) hb' (m + 1) (by omega)
        (by omega)
    calc ∑ c ∈ Finset.range (2 ^ m),
            ((seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
              (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ)
        ≤ ∑ _c ∈ Finset.range (2 ^ m),
            (1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ m * seifCap h t (d0 + m) :=
          Finset.sum_le_sum hinner
      _ = (2 : ℝ) ^ m * ((1 / 2048 : ℝ) * (1 / 640 : ℝ) ^ m * ((32 : ℝ) ^ m * seifCap h t d0)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, seifCap_add_d]
          push_cast; rfl
      _ = (1 / 2048 : ℝ) * (1 / 10 : ℝ) ^ m * seifCap h t d0 := by
          have hpow : (2 : ℝ) ^ m * (1 / 640 : ℝ) ^ m * (32 : ℝ) ^ m = (1 / 10 : ℝ) ^ m := by
            rw [← mul_pow, ← mul_pow]; norm_num
          linear_combination ((1 / 2048 : ℝ) * seifCap h t d0) * hpow
  by_cases hs0 : seifBagSize h t d0 = 0
  · rw [ite_eq_left hs0]
    have hpos_range : h - d0 = (h - d0 - 1) + 1 := by omega
    rw [hpos_range, Finset.sum_range_succ']
    have hm0 : (∑ c ∈ Finset.range (2 ^ 0),
        ((seifWires h t (d0 + 0) (b0 * 2 ^ 0 + c)).countP
          (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ)) = 0 := by
      have hlen0 : (seifWires h t d0 b0).length = 0 := by
        rw [seifWires_length hh t hlt d0 b0, ite_eq_left ⟨hd0_lt, hb0⟩, hs0]
      rw [List.length_eq_zero_iff] at hlen0
      simp [hlen0]
    rw [hm0, add_zero]
    calc ∑ k ∈ Finset.range (h - d0 - 1), ∑ c ∈ Finset.range (2 ^ (k + 1)),
            ((seifWires h t (d0 + (k + 1)) (b0 * 2 ^ (k + 1) + c)).countP
              (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ)
        ≤ ∑ k ∈ Finset.range (h - d0 - 1),
            (1 / 2048 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) * seifCap h t d0 :=
          Finset.sum_le_sum fun k hk =>
            hterm (k + 1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      _ = (1 / 2048 : ℝ) * seifCap h t d0 *
            ∑ k ∈ Finset.range (h - d0 - 1), (1 / 10 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 / 2048 : ℝ) * seifCap h t d0 * ((1 / 10 : ℝ) / (1 - 1 / 10)) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_pos_le (by norm_num) (by norm_num) _) ?_
          have := seifCap_pos h t d0; positivity
      _ = (1 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d0 := by ring
  · rw [ite_eq_right hs0]
    calc ∑ m ∈ Finset.range (h - d0), ∑ c ∈ Finset.range (2 ^ m),
            ((seifWires h t (d0 + m) (b0 * 2 ^ m + c)).countP
              (fun w => decide (isStranger h d0 b0 1 (x w))) : ℝ)
        ≤ ∑ m ∈ Finset.range (h - d0),
            (1 / 2048 : ℝ) * (1 / 10 : ℝ) ^ m * seifCap h t d0 :=
          Finset.sum_le_sum hterm
      _ = (1 / 2048 : ℝ) * seifCap h t d0 * ∑ m ∈ Finset.range (h - d0), (1 / 10 : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (1 / 2048 : ℝ) * seifCap h t d0 * (1 / (1 - 1 / 10)) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_le (by norm_num) (by norm_num) _) ?_
          have := seifCap_pos h t d0; positivity
      _ = (10 / 9 : ℝ) * (1 / 2048 : ℝ) * seifCap h t d0 := by ring

/-! ## Step network preservation and near-separator bridge within a bag -/

theorem seifStepNet_bag_perm {h t d b : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (hlt_t : seifDRoot h t < h - 4)
    (hd : d < h) (hb : b < 2 ^ d) (x : Fin (2 ^ h) → Fin (2 ^ h)) :
    ∀ p : Fin (2 ^ h) → Bool,
      (seifWires h t d b).countP (fun w => p (applyNet (seifStepNet h t) x w)) =
        (seifWires h t d b).countP (fun w => p (x w)) := by
  intro p
  have inv := seifSchedule_inv_while hh t hlt
  have hnd := seifWires_nodup (d := d) (b := b) hh hlt
  have hlen : (seifWires h t d b).length = seifBagSize h t d := by
    rw [seifWires_length hh t hlt d b, ite_eq_left ⟨hd, hb⟩]
  have hlen2 : (seifWires h t d b).length = 2 * (seifBagSize h t d / 2) := by
    have := inv.even_size d; omega
  have heval := (seifStepNet_props hh hlt hlt_t).2.2 x d b hd hb
  have hcongr : (seifWires h t d b).countP (fun w => p (applyNet (seifStepNet h t) x w)) =
      (seifWires h t d b).countP (fun w => p (applyNet (seifBagNet h t d b) x w)) :=
    List.countP_congr fun w hw => by rw [heval w hw]
  rw [hcongr]
  by_cases hsp : d = seifDRoot h t ∧ seifIsSplit h t d = true
  · rw [seifBagNet_eq_bubble hsp, countP_eq_card_fin _ hlen, countP_eq_card_fin _ hlen]
    have hrew : ∀ i : Fin (seifBagSize h t d),
        p (applyNet (embedByList (by positivity) (seifWires h t d b)
            (bubbleSortNet (seifBagSize h t d))) x ((seifWires h t d b)[i.1]'(by omega))) =
        p (applyNet (bubbleSortNet (seifBagSize h t d))
            (fun j : Fin (seifBagSize h t d) => x ((seifWires h t d b)[j.1]'(by omega))) i) :=
      fun i => congrArg p (applyNet_embedByList_getElem (by positivity) hnd hlen _ x i)
    simp_rw [hrew]
    exact applyNet_card_eq (bubbleSortNet (seifBagSize h t d)) _ (fun v => p v = true)
  · rw [seifBagNet_eq_nearSep hsp, countP_eq_card_fin _ hlen2, countP_eq_card_fin _ hlen2]
    have hrew : ∀ i : Fin (2 * (seifBagSize h t d / 2)),
        p (applyNet (embedByList (by positivity) (seifWires h t d b)
            (nearSeparatorNet (seifBagSize h t d / 2) (seifFringe h t d))) x
              ((seifWires h t d b)[i.1]'(by omega))) =
        p (applyNet (nearSeparatorNet (seifBagSize h t d / 2) (seifFringe h t d))
            (fun j : Fin (2 * (seifBagSize h t d / 2)) =>
              x ((seifWires h t d b)[j.1]'(by omega))) i) :=
      fun i => congrArg p (applyNet_embedByList_getElem (by positivity) hnd hlen2 _ x i)
    simp_rw [hrew]
    exact applyNet_card_eq (nearSeparatorNet _ _) _ (fun v => p v = true)

theorem seifStepNet_bag_mem_range {h t d b : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (hlt_t : seifDRoot h t < h - 4)
    (hd : d < h) (hb : b < 2 ^ d) (x : Fin (2 ^ h) → Fin (2 ^ h))
    (P : Fin (2 ^ h) → Prop)
    (hP : ∀ w ∈ seifWires h t d b, P (x w)) :
    ∀ w ∈ seifWires h t d b, P (applyNet (seifStepNet h t) x w) := by
  classical
  have h0 : (seifWires h t d b).countP (fun w => !decide (P (x w))) = 0 := by
    rw [countP_eq_zero_iff]
    intro w hw; simp [hP w hw]
  have h0' := (seifStepNet_bag_perm hh hlt hlt_t hd hb x (fun v => !decide (P v))).trans h0
  rw [countP_eq_zero_iff] at h0'
  intro w hw
  have := h0' w hw
  simpa using this

/-- Threshold monotone map `v ↦ decide (τ ≤ v.1)` commutes with `nearSeparatorNet` on any non-split
bag `(d, b)` at step `t`. -/
theorem seifStepNet_bag_thresh_eval {h t d b : ℕ} (hh : 6 ≤ h)
    (hlt : ∀ s < t, seifDRoot h s < h - 4) (hlt_t : seifDRoot h t < h - 4)
    (hd : d < h) (hb : b < 2 ^ d) (hnotsp : ¬(d = seifDRoot h t ∧ seifIsSplit h t d = true))
    (x : Fin (2 ^ h) → Fin (2 ^ h)) (τ : ℕ) :
    let r := seifBagSize h t d / 2
    let f := seifFringe h t d
    let L := seifWires h t d b
    have hlen2 : L.length = 2 * r := by
      have inv := seifSchedule_inv_while hh t hlt
      rw [seifWires_length hh t hlt d b, ite_eq_left ⟨hd, hb⟩]
      have := inv.even_size d; omega
    ∀ i : Fin (2 * r),
      decide (τ ≤ (applyNet (seifStepNet h t) x (L[i.1]'(by omega))).1) =
        applyNet (nearSeparatorNet r f)
          (fun j : Fin (2 * r) => decide (τ ≤ (x (L[j.1]'(by omega))).1)) i := by
  intro r f L hlen2 i
  have hnd := seifWires_nodup (d := d) (b := b) hh hlt
  have hmono : Monotone (fun v : Fin (2 ^ h) => decide (τ ≤ v.1)) := by
    intro u v huv
    by_cases hu : τ ≤ u.1
    · have hv : τ ≤ v.1 := le_trans hu huv
      simp [hu, hv]
    · simp [hu]
  rw [(seifStepNet_props hh hlt hlt_t).2.2 x d b hd hb _ (List.getElem_mem _),
    seifBagNet_eq_nearSep hnotsp,
    applyNet_embedByList_getElem (by positivity) hnd hlen2 _ x i]
  have hcomm := congrFun (applyNet_comp_monotone hmono (nearSeparatorNet r f)
    (fun j : Fin (2 * r) => x (L[j.1]'(by omega)))) i
  exact hcomm.symm

/-! ## Part A: Root-subtree purity inductive step -/

theorem subtree_wire_count {h t d0 : ℕ} (inv : SeifScheduleInv h t)
    (hd0_eq : d0 = seifDRoot h t) (hd0_lt : d0 < h) :
    ∑ m ∈ Finset.range (h - d0), 2 ^ m * seifBagSize h t (d0 + m) = 2 ^ (h - d0) := by
  have htot := inv.total_items
  have hsplit : Finset.range h =
      Finset.range d0 ∪ (Finset.range (h - d0)).image (fun m => d0 + m) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hk
      by_cases h1 : k < d0
      · exact Or.inl h1
      · exact Or.inr ⟨k - d0, by omega, by omega⟩
    · rintro (h1 | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range d0) ((Finset.range (h - d0)).image (fun m => d0 + m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_image] at hk2
    obtain ⟨m, _, rfl⟩ := hk2; omega
  rw [hsplit, Finset.sum_union hdisj] at htot
  have hzero : ∑ d ∈ Finset.range d0, 2 ^ d * seifBagSize h t d = 0 := by
    apply Finset.sum_eq_zero; intro d hd
    have hdlt : d < d0 := Finset.mem_range.mp hd
    have hs0 : seifBagSize h t d = 0 := by
      rcases inv.active_support d with h0 | ⟨hle, _, _⟩
      · exact h0
      · omega
    rw [hs0, mul_zero]
  rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ heq => by omega)] at htot
  have hfactor : ∑ m ∈ Finset.range (h - d0), 2 ^ (d0 + m) * seifBagSize h t (d0 + m) =
      2 ^ d0 * ∑ m ∈ Finset.range (h - d0), 2 ^ m * seifBagSize h t (d0 + m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [pow_add]; ring
  rw [hfactor] at htot
  have hpow : 2 ^ h = 2 ^ d0 * 2 ^ (h - d0) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at htot
  exact Nat.eq_of_mul_eq_mul_left (by positivity) htot

theorem seif_pure_root_step {h t : ℕ} (hh : 6 ≤ h) (hlt : ∀ s < t, seifDRoot h s < h - 4)
    (hlt_t : seifDRoot h t < h - 4) {x : Fin (2 ^ h) → Fin (2 ^ h)} (hbij : Function.Bijective x)
    (str : SeifStrangerInv h t x) :
    ∀ d < h, ∀ b < 2 ^ d, seifDRoot h (t + 1) ≤ d → ∀ w ∈ seifWires h (t + 1) d b,
      (applyNet (seifStepNet h t) x w).1 / 2 ^ (h - seifDRoot h (t + 1)) =
        b / 2 ^ (d - seifDRoot h (t + 1)) := by
  have inv := seifSchedule_inv_while hh t hlt
  set x' := applyNet (seifStepNet h t) x
  by_cases hsp : seifIsSplit h t (seifDRoot h t) = true
  · have hdR'_eq : seifDRoot h (t + 1) = seifDRoot h t + 1 := by
      rw [seifDRoot_succ, ite_eq_left hsp]
    have hsp' := seifIsSplit_iff.mp hsp
    set dR := seifDRoot h t
    have hs_dR1 : seifBagSize h t (dR + 1) = 0 := by
      rcases inv.active_support (dR + 1) with h0 | ⟨_, _, hpar⟩
      · exact h0
      · omega
    have hsub_pure : ∀ b1 < 2 ^ (dR + 1), ∀ m < h - (dR + 1), ∀ c < 2 ^ m,
        ∀ w ∈ seifWires h t (dR + 1 + m) (b1 * 2 ^ m + c),
          (x w).1 / 2 ^ (h - (dR + 1)) = b1 := by
      intro b1 hb1
      have hbound := subtree_nonNative_le (d0 := dR + 1) (b0 := b1) hh hlt str
        (by omega) (by omega) hb1
      rw [ite_eq_left hs_dR1, seifCap_succ_d] at hbound
      have hlt1 : (∑ m ∈ Finset.range (h - (dR + 1)), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (dR + 1 + m) (b1 * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (dR + 1) b1 1 (x w))) : ℝ) < 1 := by
        linarith [hsp'.2.2]
      have hnat_zero : ∑ m ∈ Finset.range (h - (dR + 1)), ∑ c ∈ Finset.range (2 ^ m),
          (seifWires h t (dR + 1 + m) (b1 * 2 ^ m + c)).countP
            (fun w => decide (isStranger h (dR + 1) b1 1 (x w))) = 0 := by
        have hlt1' : ∑ m ∈ Finset.range (h - (dR + 1)), ∑ c ∈ Finset.range (2 ^ m),
            (seifWires h t (dR + 1 + m) (b1 * 2 ^ m + c)).countP
              (fun w => decide (isStranger h (dR + 1) b1 1 (x w))) < 1 := by
          exact_mod_cast hlt1
        omega
      intro m hm c hc w hw
      have hm0 := (Finset.sum_eq_zero_iff.mp hnat_zero) m (Finset.mem_range.mpr hm)
      have hc0 := (Finset.sum_eq_zero_iff.mp hm0) c (Finset.mem_range.mpr hc)
      have hnot := (countP_eq_zero_iff _ _).mp hc0 w hw
      rw [decide_eq_false_iff_not] at hnot
      by_contra hne
      exact hnot ⟨Nat.zero_le _, by simpa using hne⟩
    have hroot_split : ∀ b0 < 2 ^ dR,
        (∀ w ∈ ((seifWires h t dR b0).drop (seifFringe h t dR)).take (seifDown h t dR),
          (x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0) ∧
        (∀ w ∈ ((seifWires h t dR b0).drop (seifBagSize h t dR / 2)).take (seifDown h t dR),
          (x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0 + 1) := by
      intro b0 hb0
      set r := seifBagSize h t dR / 2
      have hev := inv.even_size dR
      have hf0 : seifFringe h t dR = 0 := seifFringe_eq_zero_of_le_dRoot le_rfl
      have hdown_eq : seifDown h t dR = r := by
        have := seifFringe_add_seifDown inv hlt_t (d := dR); omega
      set L := seifWires h t dR b0
      have hlenL : L.length = seifBagSize h t dR := by
        rw [seifWires_length hh t hlt dR b0, ite_eq_left ⟨by omega, hb0⟩]
      have hndL : L.Nodup := seifWires_nodup hh hlt
      have htot_2b0 : #{w : Fin (2 ^ h) | (x w).1 / 2 ^ (h - (dR + 1)) = 2 * b0} =
          2 ^ (h - (dR + 1)) := by
        have hcard_id : #{v : Fin (2 ^ h) | v.1 / 2 ^ (h - (dR + 1)) = 2 * b0} =
            2 ^ (h - (dR + 1)) := by
          have hpow : 2 ^ h = 2 ^ (dR + 1) * 2 ^ (h - (dR + 1)) := by
            rw [← pow_add]; congr 1; omega
          have hb0_2 : 2 * b0 < 2 ^ (dR + 1) := by rw [pow_succ]; omega
          have hcard_univ : (Finset.univ : Finset (Fin (2 ^ (h - (dR + 1))))).card =
              2 ^ (h - (dR + 1)) := by simp
          conv_rhs => rw [← hcard_univ]
          refine Finset.card_bij (fun (v : Fin (2 ^ h)) _ => (⟨v.1 % 2 ^ (h - (dR + 1)),
              Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (h - (dR + 1))))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u hu v hv huv
            have hu' := (Finset.mem_filter.mp hu).2
            have hv' := (Finset.mem_filter.mp hv).2
            have hmod : u.1 % 2 ^ (h - (dR + 1)) = v.1 % 2 ^ (h - (dR + 1)) :=
              congrArg Fin.val huv
            have hu_eq := Nat.div_add_mod u.1 (2 ^ (h - (dR + 1)))
            have hv_eq := Nat.div_add_mod v.1 (2 ^ (h - (dR + 1)))
            rw [hu'] at hu_eq; rw [hv'] at hv_eq
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨2 * b0 * 2 ^ (h - (dR + 1)) + k.1, by nlinarith [k.2]⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [mul_comm (2 * b0), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt k.2,
                add_zero]
            · exact Fin.ext (by
                dsimp; rw [mul_comm (2 * b0), Nat.mul_add_mod, Nat.mod_eq_of_lt k.2])
        conv_rhs => rw [← hcard_id]
        refine Finset.card_bij (fun w _ => x w) ?_ (fun _ _ _ _ h => hbij.1 h) ?_
        · intro w hw; simpa using hw
        · intro v hv; obtain ⟨w, rfl⟩ := hbij.2 v; exact ⟨w, by simpa using hv, rfl⟩
      have hcnt_in_L : L.countP (fun w => decide ((x w).1 / 2 ^ (h - (dR + 1)) = 2 * b0)) = r := by
        set p := fun w : Fin (2 ^ h) => decide ((x w).1 / 2 ^ (h - (dR + 1)) = 2 * b0)
        have hsum_all := countP_allWires_eq hh hlt p
        have htot_p : #{w : Fin (2 ^ h) | p w = true} = 2 ^ (h - (dR + 1)) := by
          simpa [p] using htot_2b0
        rw [htot_p] at hsum_all
        have hsum_dR : ∑ b ∈ Finset.range (2 ^ dR), (seifWires h t dR b).countP p = L.countP p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb0)]
          have hrest :
              ∑ b ∈ (Finset.range (2 ^ dR)).erase b0, (seifWires h t dR b).countP p = 0 := by
            apply Finset.sum_eq_zero; intro b hb
            have hne : b ≠ b0 := (Finset.mem_erase.mp hb).1
            have hb_lt : b < 2 ^ dR := Finset.mem_range.mp (Finset.mem_of_mem_erase hb)
            rw [countP_eq_zero_iff]; intro w hw
            simp only [p, decide_eq_false_iff_not]
            have hpr := str.pure_root dR (by omega) b hb_lt le_rfl w hw
            change (x w).1 / 2 ^ (h - dR) = b / 2 ^ (dR - dR) at hpr
            rw [Nat.sub_self, pow_zero, Nat.div_one] at hpr
            have hdiv2 : (x w).1 / 2 ^ (h - dR) = ((x w).1 / 2 ^ (h - (dR + 1))) / 2 := by
              have : h - dR = (h - (dR + 1)) + 1 := by omega
              rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
            omega
          rw [hrest, add_zero]
        have hsum_gt : ∀ m < h - (dR + 1),
            ∑ b ∈ Finset.range (2 ^ (dR + 1 + m)), (seifWires h t (dR + 1 + m) b).countP p =
              2 ^ m * seifBagSize h t (dR + 1 + m) := by
          intro m hm
          set S := (Finset.range (2 ^ m)).image (fun c => 2 * b0 * 2 ^ m + c)
          have hS_sub : S ⊆ Finset.range (2 ^ (dR + 1 + m)) := by
            intro b hb
            rw [Finset.mem_image] at hb; obtain ⟨c, hc, rfl⟩ := hb
            rw [Finset.mem_range] at hc ⊢
            have hb02 : 2 * b0 < 2 ^ (dR + 1) := by rw [pow_succ]; omega
            rw [pow_add]; nlinarith
          rw [← Finset.sum_sdiff hS_sub]
          have hout : ∑ b ∈ Finset.range (2 ^ (dR + 1 + m)) \ S,
              (seifWires h t (dR + 1 + m) b).countP p = 0 := by
            apply Finset.sum_eq_zero; intro b hb
            rw [Finset.mem_sdiff, Finset.mem_range] at hb
            have hdiv_ne : b / 2 ^ m ≠ 2 * b0 := by
              intro heq; apply hb.2; rw [Finset.mem_image]
              refine ⟨b % 2 ^ m, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
              have := Nat.div_add_mod b (2 ^ m); rw [heq] at this; linarith
            rw [countP_eq_zero_iff]; intro w hw
            simp only [p, decide_eq_false_iff_not]
            have hq_lt : b / 2 ^ m < 2 ^ (dR + 1) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hb.1
            have hw_eq : b = (b / 2 ^ m) * 2 ^ m + b % 2 ^ m := by
              have := Nat.div_add_mod b (2 ^ m); linarith
            have hw' : w ∈ seifWires h t (dR + 1 + m) ((b / 2 ^ m) * 2 ^ m + b % 2 ^ m) :=
              hw_eq ▸ hw
            have hpur := hsub_pure (b / 2 ^ m) hq_lt m hm (b % 2 ^ m) (Nat.mod_lt _ (by positivity))
              w hw'
            omega
          have hin : ∑ b ∈ S, (seifWires h t (dR + 1 + m) b).countP p =
              2 ^ m * seifBagSize h t (dR + 1 + m) := by
            rw [Finset.sum_image (fun _ _ _ _ heq => by omega)]
            calc ∑ c ∈ Finset.range (2 ^ m),
                    (seifWires h t (dR + 1 + m) (2 * b0 * 2 ^ m + c)).countP p
                = ∑ _c ∈ Finset.range (2 ^ m), seifBagSize h t (dR + 1 + m) := by
                  refine Finset.sum_congr rfl fun c hc => ?_
                  have hc2 := Finset.mem_range.mp hc
                  have hb02 : 2 * b0 < 2 ^ (dR + 1) := by rw [pow_succ]; omega
                  have hbf : 2 * b0 * 2 ^ m + c < 2 ^ (dR + 1 + m) := by rw [pow_add]; nlinarith
                  have hall :
                      ∀ w ∈ seifWires h t (dR + 1 + m) (2 * b0 * 2 ^ m + c), p w = true := by
                    intro w hw; simp only [p, decide_eq_true_eq]
                    exact hsub_pure (2 * b0) hb02 m hm c hc2 w hw
                  rw [List.countP_eq_length.mpr hall, seifWires_length hh t hlt,
                    ite_eq_left ⟨by omega, hbf⟩]
              _ = 2 ^ m * seifBagSize h t (dR + 1 + m) := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          rw [hout, zero_add, hin]
        have hsplit_h : Finset.range h =
            Finset.range dR ∪
              ({dR} ∪ (Finset.range (h - (dR + 1))).image (fun m => dR + 1 + m)) := by
          ext k
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_image]
          constructor
          · intro hk
            by_cases h1 : k < dR
            · exact Or.inl h1
            · by_cases h2 : k = dR
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨k - (dR + 1), by omega, by omega⟩)
          · rintro (h1 | rfl | ⟨m, hm, rfl⟩) <;> omega
        rw [hsplit_h, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, hsum_dR,
          Finset.sum_image (fun _ _ _ _ heq => by omega)] at hsum_all
        · have hlt_dR : ∑ d ∈ Finset.range dR, ∑ b ∈ Finset.range (2 ^ d),
              (seifWires h t d b).countP p = 0 := by
            apply Finset.sum_eq_zero; intro d hd
            apply Finset.sum_eq_zero; intro b hb
            have hdlt := Finset.mem_range.mp hd
            have hs0 : seifBagSize h t d = 0 := by
              rcases inv.active_support d with h0 | ⟨hle, _, _⟩
              · exact h0
              · omega
            have hlen0 : (seifWires h t d b).length = 0 := by
              rw [seifWires_length hh t hlt, ite_eq_left ⟨by omega, Finset.mem_range.mp hb⟩, hs0]
            rw [List.length_eq_zero_iff] at hlen0; simp [hlen0]
          rw [hlt_dR, zero_add] at hsum_all
          have hgt_sum : ∑ m ∈ Finset.range (h - (dR + 1)),
                ∑ b ∈ Finset.range (2 ^ (dR + 1 + m)), (seifWires h t (dR + 1 + m) b).countP p =
              ∑ m ∈ Finset.range (h - (dR + 1)), 2 ^ m * seifBagSize h t (dR + 1 + m) :=
            Finset.sum_congr rfl fun m hm => hsum_gt m (Finset.mem_range.mp hm)
          rw [hgt_sum] at hsum_all
          have hsub_tot := subtree_wire_count (d0 := dR) inv rfl (by omega)
          have hshift : h - dR = (h - (dR + 1)) + 1 := by omega
          rw [hshift, Finset.sum_range_succ'] at hsub_tot
          simp only [pow_zero, one_mul, add_zero] at hsub_tot
          have hmul2 : ∑ m ∈ Finset.range (h - (dR + 1)),
                2 ^ (m + 1) * seifBagSize h t (dR + (m + 1)) =
              2 * ∑ m ∈ Finset.range (h - (dR + 1)), 2 ^ m * seifBagSize h t (dR + 1 + m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have : dR + (m + 1) = dR + 1 + m := by omega
            rw [this, pow_succ]; ring
          rw [hmul2] at hsub_tot
          have hpow2 : 2 ^ (h - dR) = 2 * 2 ^ (h - (dR + 1)) := by
            rw [hshift, pow_succ]; ring
          omega
        · rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨m, _, heq⟩; omega
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_range] at hk1
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hk2
          rcases hk2 with rfl | ⟨m, _, rfl⟩ <;> omega
      have hL_pure_x' : ∀ w ∈ L, (x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0 ∨
          (x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0 + 1 := by
        intro w hw
        have hpur := seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hb0 x
          (fun v => v.1 / 2 ^ (h - dR) = b0)
          (fun u hu => by
            have h1 := str.pure_root dR (by omega) b0 hb0 le_rfl u hu
            change (x u).1 / 2 ^ (h - dR) = b0 / 2 ^ (dR - dR) at h1
            simpa using h1) w hw
        change (x' w).1 / 2 ^ (h - dR) = b0 at hpur
        have hdiv2 : (x' w).1 / 2 ^ (h - dR) = ((x' w).1 / 2 ^ (h - (dR + 1))) / 2 := by
          have : h - dR = (h - (dR + 1)) + 1 := by omega
          rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      have hcnt_x' : L.countP (fun w => decide ((x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0)) = r := by
        dsimp only [L, x']
        exact (seifStepNet_bag_perm hh hlt hlt_t (by omega) hb0 x
          (fun v => decide (v.1 / 2 ^ (h - (dR + 1)) = 2 * b0))).trans hcnt_in_L
      have hmono_L : Monotone (fun i : Fin (seifBagSize h t dR) => x' (L[i.1]'(by omega))) := by
        have hsp_dR : dR = seifDRoot h t ∧ seifIsSplit h t dR = true := ⟨rfl, hsp⟩
        have heq_f : (fun i : Fin (seifBagSize h t dR) => x' (L[i.1]'(by omega))) =
            applyNet (bubbleSortNet (seifBagSize h t dR))
              (fun j : Fin (seifBagSize h t dR) => x (L[j.1]'(by omega))) := by
          funext i
          dsimp only [L, x']
          rw [(seifStepNet_props hh hlt hlt_t).2.2 x dR b0 (by omega) hb0 _ (List.getElem_mem _),
            seifBagNet_eq_bubble hsp_dR]
          exact applyNet_embedByList_getElem (by positivity) hndL hlenL _ x i
        rw [heq_f]
        exact bubbleSortNet_sorts (seifBagSize h t dR) _
      have hcard_x' : #{i : Fin (seifBagSize h t dR) |
          (x' (L[i.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0} = r := by
        have := countP_eq_card_fin L hlenL
          (fun w => decide ((x' w).1 / 2 ^ (h - (dR + 1)) = 2 * b0))
        simpa [hcnt_x'] using this.symm
      have hidx_classify : ∀ i : Fin (seifBagSize h t dR),
          (i.1 < r → (x' (L[i.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0) ∧
          (r ≤ i.1 → (x' (L[i.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0 + 1) := by
        have hlt_imp : ∀ i j : Fin (seifBagSize h t dR), i.1 ≤ j.1 →
            (x' (L[j.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0 →
            (x' (L[i.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0 := by
          intro i j hij hj
          have hle : (x' (L[i.1]'(by omega))).1 ≤ (x' (L[j.1]'(by omega))).1 := hmono_L hij
          have hdiv_le := Nat.div_le_div_right (c := 2 ^ (h - (dR + 1))) hle
          rcases hL_pure_x' _ (List.getElem_mem (by omega : i.1 < L.length)) with h1 | h2 <;> omega
        intro i
        constructor
        · intro hi
          by_contra hne
          have hsub : (Finset.univ.filter fun j : Fin (seifBagSize h t dR) =>
              (x' (L[j.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0) ⊆
              Finset.univ.filter (fun j : Fin (seifBagSize h t dR) => j.1 < i.1) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_contra hge; exact hne (hlt_imp i j (by omega) hj)
          have hle_i : #{j : Fin (seifBagSize h t dR) | j.1 < i.1} ≤ i.1 := by
            have hinj : #{j : Fin (seifBagSize h t dR) | j.1 < i.1} ≤ (Finset.range i.1).card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h => Fin.ext h)
            simpa using hinj
          have hcr := (Finset.card_le_card hsub).trans hle_i
          omega
        · intro hi
          rcases hL_pure_x' _ (List.getElem_mem (by omega : i.1 < L.length)) with h1 | h2
          · exfalso
            have hsub : (Finset.univ.filter fun j : Fin (seifBagSize h t dR) => j.1 ≤ i.1) ⊆
                Finset.univ.filter (fun j : Fin (seifBagSize h t dR) =>
                  (x' (L[j.1]'(by omega))).1 / 2 ^ (h - (dR + 1)) = 2 * b0) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hlt_imp j i hj h1
            have hge_i : i.1 + 1 ≤ #{j : Fin (seifBagSize h t dR) | j.1 ≤ i.1} := by
              have hcard_r : (Finset.univ : Finset (Fin (i.1 + 1))).card ≤
                  #{j : Fin (seifBagSize h t dR) | j.1 ≤ i.1} :=
                Finset.card_le_card_of_injOn (fun k : Fin (i.1 + 1) =>
                    (⟨k.1, by omega⟩ : Fin (seifBagSize h t dR)))
                  (fun k _ => by
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact Nat.le_of_lt_succ k.2)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              simpa using hcard_r
            have hcr := hge_i.trans (Finset.card_le_card hsub)
            omega
          · exact h2
      rw [hf0, hdown_eq]
      constructor
      · intro w hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        have hk_lt : k < r := by simp only [List.length_take, List.length_drop, hlenL] at hk; omega
        simp only [List.getElem_take, List.getElem_drop, Nat.zero_add]
        exact (hidx_classify ⟨k, by omega⟩).1 hk_lt
      · intro w hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        have hk_lt : k < r := by simp only [List.length_take, List.length_drop, hlenL] at hk; omega
        simp only [List.getElem_take, List.getElem_drop]
        exact (hidx_classify ⟨r + k, by omega⟩).2 (by dsimp; omega)
    intro d hd b hb hdge w hw
    rw [hdR'_eq] at hdge ⊢
    rw [seifWires_succ_eq] at hw
    by_cases hcond : d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
    · rw [ite_eq_left hcond, List.mem_append] at hw
      rcases hw with hwP | hwC
      · by_cases hgtP : seifDRoot h t < d
        · rw [ite_eq_left hgtP] at hwP
          by_cases hd_eq : d = dR + 1
          · subst hd_eq
            have hb0 : b / 2 < 2 ^ dR := by rw [pow_succ] at hb; omega
            simp only [Nat.add_sub_cancel] at hwP
            simp only [Nat.sub_self, pow_zero, Nat.div_one]
            by_cases hpar : b % 2 = 0
            · rw [ite_eq_left hpar] at hwP; rw [(hroot_split (b / 2) hb0).1 w hwP]; omega
            · rw [ite_eq_right hpar] at hwP; rw [(hroot_split (b / 2) hb0).2 w hwP]; omega
          · have hw_inP : w ∈ seifWires h t (d - 1) (b / 2) := by
              by_cases hpar : b % 2 = 0
              · rw [ite_eq_left hpar] at hwP; exact List.mem_of_mem_drop (List.mem_of_mem_take hwP)
              · rw [ite_eq_right hpar] at hwP; exact List.mem_of_mem_drop (List.mem_of_mem_take hwP)
            have hdm : d - 1 = dR + 1 + (d - 1 - (dR + 1)) := by omega
            have hbP : b / 2 < 2 ^ (d - 1) := by
              have : 2 ^ d = 2 ^ (d - 1) * 2 := by
                have : d = (d - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
              omega
            have hanc_eq : (b / 2) / 2 ^ (d - 1 - (dR + 1)) = b / 2 ^ (d - (dR + 1)) := by
              have : d - (dR + 1) = 1 + (d - 1 - (dR + 1)) := by omega
              conv_rhs => rw [this, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
            rw [← hanc_eq]
            refine seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hbP x
              (fun v => v.1 / 2 ^ (h - (dR + 1)) = (b / 2) / 2 ^ (d - 1 - (dR + 1)))
              (fun u hu => ?_) w hw_inP
            have hb1_lt : (b / 2) / 2 ^ (d - 1 - (dR + 1)) < 2 ^ (dR + 1) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
              simpa [← hdm] using hbP
            have hdecomp : b / 2 =
                ((b / 2) / 2 ^ (d - 1 - (dR + 1))) * 2 ^ (d - 1 - (dR + 1)) +
                (b / 2) % 2 ^ (d - 1 - (dR + 1)) := by
              have := Nat.div_add_mod (b / 2) (2 ^ (d - 1 - (dR + 1))); linarith
            have hu' : u ∈ seifWires h t (dR + 1 + (d - 1 - (dR + 1)))
                (((b / 2) / 2 ^ (d - 1 - (dR + 1))) * 2 ^ (d - 1 - (dR + 1)) +
                  (b / 2) % 2 ^ (d - 1 - (dR + 1))) := by
              rw [← hdm, ← hdecomp]; exact hu
            exact hsub_pure _ hb1_lt _ (by omega) _ (Nat.mod_lt _ (by positivity)) u hu'
        · rw [ite_eq_right hgtP] at hwP; cases hwP
      · by_cases hd1 : d + 1 < h
        · rw [ite_eq_left hd1] at hwC
          have hw_child : ∃ c < 2, w ∈ seifWires h t (d + 1) (2 * b + c) := by
            simp only [List.mem_append] at hwC
            rcases hwC with ((h1 | h2) | h3) | h4
            · exact ⟨0, by omega, by simpa using List.mem_of_mem_take h1⟩
            · exact ⟨0, by omega, by simpa using List.mem_of_mem_drop h2⟩
            · exact ⟨1, by omega, List.mem_of_mem_take h3⟩
            · exact ⟨1, by omega, List.mem_of_mem_drop h4⟩
          obtain ⟨c, hc, hwC'⟩ := hw_child
          have hbc_lt : 2 * b + c < 2 ^ (d + 1) := by rw [pow_succ]; omega
          have hanc_eq : (2 * b + c) / 2 ^ (d + 1 - (dR + 1)) = b / 2 ^ (d - (dR + 1)) := by
            have : d + 1 - (dR + 1) = 1 + (d - (dR + 1)) := by omega
            rw [this, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
              show (2 * b + c) / 2 = b by omega]
          rw [← hanc_eq]
          refine seifStepNet_bag_mem_range hh hlt hlt_t hd1 hbc_lt x
            (fun v => v.1 / 2 ^ (h - (dR + 1)) = (2 * b + c) / 2 ^ (d + 1 - (dR + 1)))
            (fun u hu => ?_) w hwC'
          have hdm : d + 1 = dR + 1 + (d + 1 - (dR + 1)) := by omega
          have hb1_lt : (2 * b + c) / 2 ^ (d + 1 - (dR + 1)) < 2 ^ (dR + 1) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← hdm]
            exact hbc_lt
          have hdecomp : 2 * b + c =
              ((2 * b + c) / 2 ^ (d + 1 - (dR + 1))) * 2 ^ (d + 1 - (dR + 1)) +
              (2 * b + c) % 2 ^ (d + 1 - (dR + 1)) := by
            have := Nat.div_add_mod (2 * b + c) (2 ^ (d + 1 - (dR + 1))); linarith
          have hu' : u ∈ seifWires h t (dR + 1 + (d + 1 - (dR + 1)))
              (((2 * b + c) / 2 ^ (d + 1 - (dR + 1))) * 2 ^ (d + 1 - (dR + 1)) +
                (2 * b + c) % 2 ^ (d + 1 - (dR + 1))) := by
            rw [← hdm, ← hdecomp]; exact hu
          exact hsub_pure _ hb1_lt _ (by omega) _ (Nat.mod_lt _ (by positivity)) u hu'
        · rw [ite_eq_right hd1] at hwC; cases hwC
    · rw [ite_eq_right hcond] at hw; cases hw
  · have hdR'_eq : seifDRoot h (t + 1) = seifDRoot h t := by
      rw [seifDRoot_succ, ite_eq_right hsp]
    intro d hd b hb hdge w hw
    rw [hdR'_eq] at hdge ⊢
    rw [seifWires_succ_eq] at hw
    by_cases hcond : d < h ∧ b < 2 ^ d ∧ (t + 1) % 2 = d % 2 ∧ seifDRoot h (t + 1) ≤ d
    · rw [ite_eq_left hcond, List.mem_append] at hw
      rcases hw with hwP | hwC
      · by_cases hgtP : seifDRoot h t < d
        · rw [ite_eq_left hgtP] at hwP
          have hw_inP : w ∈ seifWires h t (d - 1) (b / 2) := by
            by_cases hpar : b % 2 = 0
            · rw [ite_eq_left hpar] at hwP; exact List.mem_of_mem_drop (List.mem_of_mem_take hwP)
            · rw [ite_eq_right hpar] at hwP; exact List.mem_of_mem_drop (List.mem_of_mem_take hwP)
          have hbP : b / 2 < 2 ^ (d - 1) := by
            have : 2 ^ d = 2 ^ (d - 1) * 2 := by
              have : d = (d - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            omega
          have hanc_eq : (b / 2) / 2 ^ (d - 1 - seifDRoot h t) = b / 2 ^ (d - seifDRoot h t) := by
            have : d - seifDRoot h t = 1 + (d - 1 - seifDRoot h t) := by omega
            conv_rhs => rw [this, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
          rw [← hanc_eq]
          exact seifStepNet_bag_mem_range hh hlt hlt_t (by omega) hbP x
            (fun v => v.1 / 2 ^ (h - seifDRoot h t) = (b / 2) / 2 ^ (d - 1 - seifDRoot h t))
            (fun u hu => str.pure_root (d - 1) (by omega) (b / 2) hbP (by omega) u hu) w hw_inP
        · rw [ite_eq_right hgtP] at hwP; cases hwP
      · by_cases hd1 : d + 1 < h
        · rw [ite_eq_left hd1] at hwC
          have hw_child : ∃ c < 2, w ∈ seifWires h t (d + 1) (2 * b + c) := by
            simp only [List.mem_append] at hwC
            rcases hwC with ((h1 | h2) | h3) | h4
            · exact ⟨0, by omega, by simpa using List.mem_of_mem_take h1⟩
            · exact ⟨0, by omega, by simpa using List.mem_of_mem_drop h2⟩
            · exact ⟨1, by omega, List.mem_of_mem_take h3⟩
            · exact ⟨1, by omega, List.mem_of_mem_drop h4⟩
          obtain ⟨c, hc, hwC'⟩ := hw_child
          have hbc_lt : 2 * b + c < 2 ^ (d + 1) := by rw [pow_succ]; omega
          have hanc_eq : (2 * b + c) / 2 ^ (d + 1 - seifDRoot h t) =
              b / 2 ^ (d - seifDRoot h t) := by
            have : d + 1 - seifDRoot h t = 1 + (d - seifDRoot h t) := by omega
            rw [this, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
              show (2 * b + c) / 2 = b by omega]
          rw [← hanc_eq]
          exact seifStepNet_bag_mem_range hh hlt hlt_t hd1 hbc_lt x
            (fun v => v.1 / 2 ^ (h - seifDRoot h t) = (2 * b + c) / 2 ^ (d + 1 - seifDRoot h t))
            (fun u hu => str.pure_root (d + 1) hd1 (2 * b + c) hbc_lt (by omega) u hu) w hwC'
        · rw [ite_eq_right hd1] at hwC; cases hwC
    · rw [ite_eq_right hcond] at hw; cases hw

theorem isStranger_iff (h d b j : ℕ) (v : Fin (2 ^ h)) :
    isStranger h d b j v ↔ j - 1 ≤ d ∧ v.1 / 2 ^ (h - d + (j - 1)) ≠ b / 2 ^ (j - 1) := by
  rw [isStranger]

theorem strangerLo_eq (h d b j : ℕ) :
    strangerLo h d b j = (b / 2 ^ (j - 1)) * 2 ^ (h - d + (j - 1)) := by
  rw [strangerLo]

theorem strangerHi_eq (h d b j : ℕ) :
    strangerHi h d b j = (b / 2 ^ (j - 1) + 1) * 2 ^ (h - d + (j - 1)) := by
  rw [strangerHi]

theorem strangerCount_eq (h t d b j : ℕ) (x : Fin (2 ^ h) → Fin (2 ^ h)) :
    strangerCount h t d b j x =
      (seifWires h t d b).countP (fun w => decide (isStranger h d b j (x w))) := by
  rw [strangerCount]

end Papers.arxiv_1507_03819
