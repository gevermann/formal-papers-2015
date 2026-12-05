module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "On
   the Pythagorean Holes of Certain Graphs", arXiv:1504.07714 (v1),
   https://arxiv.org/abs/1504.07714. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_07714.JacoGraphs

/-!
# Typed and Central Pythagorean Holes of Jaco Graphs

This module continues Section 4 of `Paper-3-Revised.tex` (`arXiv:1504.07714v1`), formalizing
central typed Pythagorean holes, exact `(3, 4, 5)` counts and small-`n`/asymptotic boundary
counterexamples (Corollaries 4.4 and 4.5, Theorem 4.6), primitive-triple decomposition
(Theorem 4.8), and floor-division formulas (Corollary 4.9), proved under standard Lean axioms.

## Main declarations

- `IsCentralPythagoreanHoleOfType`, `centralPythagoreanHoleFinsetOfType`,
  `centralPythagoreanHoleNumberOfType`, `centralPythagoreanHoleNumberOfType_eq_card_scales`:
  central (full-degree) typed Pythagorean holes in `J*_n(1)` and their bijection with feasible
  scaling factors.
- `three_four_five_reach_iff`, `three_four_five_reach_counterexample_five`,
  `centralPythagoreanHoleNumberOfType_three_four_five_interval`,
  `centralPythagoreanHoleNumberOfType_three_four_five_exact`,
  `centralPythagoreanHoleNumberOfType_three_four_five_eq_div_eight`,
  `centralPythagoreanHoleNumberOfType_three_four_five_forty_counterexample`: Corollary 4.4
  (`\label{C-PHJG1c}`) and Theorem 4.6 (`\label{T-PHJG2}`) with boundary counterexamples at
  `k = 5` and `n = 40`.
- `pythagoreanHoleNumber_jacoGraph_eq_zero_of_le_seven`, `pythagoreanHoleNumber_jacoGraph_eight`,
  `pythagoreanHoleNumber_jacoGraph_nine`,
  `pythagoreanHoleNumber_jacoGraph_eq_one_of_ten_to_fifteen`,
  `two_le_pythagoreanHoleNumber_jacoGraph_of_sixteen_le`: Corollary 4.5 establishing the exact
  uniqueness range `10 ≤ n ≤ 15` and `n = 8, 9` counterexamples (`h^p = 3`).
- `pythagoreanHoleNumber_eq_sum_primitive`, `pythagoreanHoleNumber_jacoGraph_eq_sum_primitive`,
  `centralPythagoreanHoleNumberOfType_eq_div`: Theorem 4.8 (`\label{T-PHJG3}`) and Corollary 4.9.

## Source correspondence

- `Paper-3-Revised.tex:321-326`: Corollary 4.4 (`\label{C-PHJG1c}`).
- `Paper-3-Revised.tex:328-333`: Corollary 4.5.
- `Paper-3-Revised.tex:335-340`: Theorem 4.6 (`\label{T-PHJG2}`).
- `Paper-3-Revised.tex:436-438`: Theorem 4.8 (`\label{T-PHJG3}`).
- `Paper-3-Revised.tex:445-447`: Corollary 4.9.
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph

public section

/-- A Pythagorean hole of type `(a, b, c)` in `J*_n(1)` is central if each of its three vertices
has reached its full asymptotic degree `v.1 + 1` (`2 * (v.1 + 1) - d^-(v_{v.1 + 1}) ≤ n`). -/
def IsCentralPythagoreanHoleOfType (n a b c : ℕ) (s : Finset (Fin n)) : Prop :=
  IsPythagoreanHoleOfType (jacoGraph n) a b c s ∧
    ∀ v ∈ s, 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n

theorem isCentralPythagoreanHoleOfType_iff (n a b c : ℕ) (s : Finset (Fin n)) :
    IsCentralPythagoreanHoleOfType n a b c s ↔
      IsPythagoreanHoleOfType (jacoGraph n) a b c s ∧
        ∀ v ∈ s, 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n := by rfl

/-- The finset of central Pythagorean holes of type `(a, b, c)` in `J*_n(1)`. -/
def centralPythagoreanHoleFinsetOfType (n a b c : ℕ) : Finset (Finset (Fin n)) :=
  (pythagoreanHoleFinsetOfType (jacoGraph n) a b c).filter
    (fun s ↦ ∀ v ∈ s, 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n)

@[simp]
theorem mem_centralPythagoreanHoleFinsetOfType_iff {n a b c : ℕ} (ha : 0 < a)
    {s : Finset (Fin n)} :
    s ∈ centralPythagoreanHoleFinsetOfType n a b c ↔
      IsCentralPythagoreanHoleOfType n a b c s := by
  simp [centralPythagoreanHoleFinsetOfType, mem_pythagoreanHoleFinsetOfType_iff _ ha,
    isCentralPythagoreanHoleOfType_iff]

/-- The number of central Pythagorean holes of type `(a, b, c)` in `J*_n(1)`. -/
def centralPythagoreanHoleNumberOfType (n a b c : ℕ) : ℕ :=
  (centralPythagoreanHoleFinsetOfType n a b c).card

theorem centralPythagoreanHoleNumberOfType_def (n a b c : ℕ) :
    centralPythagoreanHoleNumberOfType n a b c =
      (centralPythagoreanHoleFinsetOfType n a b c).card := by rfl

/-- Every central Pythagorean hole of ordered type `(a, b, c)` is a Pythagorean hole of
`J*_n(1)`. -/
theorem centralPythagoreanHoleNumberOfType_le_pythagoreanHoleNumber {n a b c : ℕ}
    (ht : IsOrderedPythagoreanTriple a b c) :
    centralPythagoreanHoleNumberOfType n a b c ≤ pythagoreanHoleNumber (jacoGraph n) := by
  have ha : 0 < a := (isOrderedPythagoreanTriple_iff a b c).mp ht |>.1
  rw [centralPythagoreanHoleNumberOfType_def, pythagoreanHoleNumber_def]
  refine Finset.card_le_card (fun s hs ↦ ?_)
  rw [mem_centralPythagoreanHoleFinsetOfType_iff ha, isCentralPythagoreanHoleOfType_iff] at hs
  rw [mem_pythagoreanHoleFinset_iff]
  exact hs.1.isPythagoreanHole ht

private lemma scaleTriple_sum_div {n a b c l : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hl : 1 ≤ l) {u v w : Fin n} (hu : u.1 + 1 = l * a) (hv : v.1 + 1 = l * b)
    (hw : w.1 + 1 = l * c) :
    (∑ x ∈ ({u, v, w} : Finset (Fin n)), (x.1 + 1)) / (a + b + c) = l := by
  have h1 : l * a < l * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h2 : l * b < l * c := Nat.mul_lt_mul_of_pos_left hbc (by omega)
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have huw : u ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
  have hvw : v ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have heq : (u.1 + 1) + ((v.1 + 1) + (w.1 + 1)) = l * (a + b + c) := by rw [hu, hv, hw]; ring
    rw [heq, Nat.mul_div_cancel l (by omega)]
  · simp [hvw]
  · simp [huv, huw]

/-- Characterization of central Pythagorean holes of ordered type `(a, b, c)` in `J*_n(1)` by
feasible scaling factors `l ∈ Finset.Icc 1 n`. -/
theorem centralPythagoreanHoleNumberOfType_eq_card_scales {n a b c : ℕ}
    (ht : IsOrderedPythagoreanTriple a b c) :
    centralPythagoreanHoleNumberOfType n a b c =
      ((Finset.Icc 1 n).filter (fun l ↦
        l * c + jacoOutDegree (l * c) ≤ n ∧
          l * c ≤ l * a + jacoOutDegree (l * a))).card := by
  rw [isOrderedPythagoreanTriple_iff] at ht
  rcases ht with ⟨ha, hab, hbc, _⟩
  rw [centralPythagoreanHoleNumberOfType_def]
  refine Finset.card_bij
    (fun (s : Finset (Fin n)) _ ↦ (∑ x ∈ s, (x.1 + 1)) / (a + b + c)) ?_ ?_ ?_
  · intro s hs
    rw [mem_centralPythagoreanHoleFinsetOfType_iff ha, isCentralPythagoreanHoleOfType_iff,
      isPythagoreanHoleOfType_iff] at hs
    rcases hs with ⟨⟨hcl, l, hl, u, v, w, hset, hdu, hdv, hdw⟩, hfull⟩
    have hu_full : u.1 + 1 = l * a := by
      have := degree_jacoGraph_eq_self (hfull u (hset ▸ by simp)); omega
    have hv_full : v.1 + 1 = l * b := by
      have := degree_jacoGraph_eq_self (hfull v (hset ▸ by simp)); omega
    have hw_full : w.1 + 1 = l * c := by
      have := degree_jacoGraph_eq_self (hfull w (hset ▸ by simp)); omega
    rw [← hset, scaleTriple_sum_div ha hab hbc hl hu_full hv_full hw_full,
      Finset.mem_filter, Finset.mem_Icc]
    have hw_reach : l * c + jacoOutDegree (l * c) ≤ n := by
      have := hfull w (hset ▸ by simp); rw [hw_full, jacoReach_eq_add_outDegree] at this; exact this
    have hlt_ac : l * a < l * c := Nat.mul_lt_mul_of_pos_left (lt_trans hab hbc) (by omega : 0 < l)
    have huw_ne : u ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
    have hadj_uw : (jacoGraph n).Adj u w :=
      hcl.1 (Finset.mem_coe.mpr (hset ▸ by simp)) (Finset.mem_coe.mpr (hset ▸ by simp)) huw_ne
    rw [jacoGraph_adj_iff, infJacoAdj_iff, infJacoAdj_iff, hu_full, hw_full] at hadj_uw
    have hreach_ac : l * c ≤ l * a + jacoOutDegree (l * a) := by
      rw [← jacoReach_eq_add_outDegree]
      rcases hadj_uw.2 with h1 | h2
      · exact h1.2.2
      · exfalso; exact Nat.lt_asymm hlt_ac h2.2.1
    have hle_lc : l ≤ l * c := Nat.le_mul_of_pos_right l (by omega)
    exact ⟨⟨hl, by omega⟩, hw_reach, hreach_ac⟩
  · intro s₁ hs₁ s₂ hs₂ hdiv
    rw [mem_centralPythagoreanHoleFinsetOfType_iff ha, isCentralPythagoreanHoleOfType_iff,
      isPythagoreanHoleOfType_iff] at hs₁ hs₂
    rcases hs₁ with ⟨⟨_, l₁, hl₁, u₁, v₁, w₁, hset₁, hdu₁, hdv₁, hdw₁⟩, hfull₁⟩
    rcases hs₂ with ⟨⟨_, l₂, hl₂, u₂, v₂, w₂, hset₂, hdu₂, hdv₂, hdw₂⟩, hfull₂⟩
    have hu₁ : u₁.1 + 1 = l₁ * a := by
      have := degree_jacoGraph_eq_self (hfull₁ u₁ (hset₁ ▸ by simp)); omega
    have hv₁ : v₁.1 + 1 = l₁ * b := by
      have := degree_jacoGraph_eq_self (hfull₁ v₁ (hset₁ ▸ by simp)); omega
    have hw₁ : w₁.1 + 1 = l₁ * c := by
      have := degree_jacoGraph_eq_self (hfull₁ w₁ (hset₁ ▸ by simp)); omega
    have hu₂ : u₂.1 + 1 = l₂ * a := by
      have := degree_jacoGraph_eq_self (hfull₂ u₂ (hset₂ ▸ by simp)); omega
    have hv₂ : v₂.1 + 1 = l₂ * b := by
      have := degree_jacoGraph_eq_self (hfull₂ v₂ (hset₂ ▸ by simp)); omega
    have hw₂ : w₂.1 + 1 = l₂ * c := by
      have := degree_jacoGraph_eq_self (hfull₂ w₂ (hset₂ ▸ by simp)); omega
    rw [← hset₁, ← hset₂, scaleTriple_sum_div ha hab hbc hl₁ hu₁ hv₁ hw₁,
      scaleTriple_sum_div ha hab hbc hl₂ hu₂ hv₂ hw₂] at hdiv
    subst hdiv
    rw [← hset₁, ← hset₂, Fin.ext (by omega : u₁.1 = u₂.1), Fin.ext (by omega : v₁.1 = v₂.1),
      Fin.ext (by omega : w₁.1 = w₂.1)]
  · intro l hl_mem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl_mem
    rcases hl_mem with ⟨⟨hl1, _⟩, hw_reach, hreach_ac⟩
    have hlc_le_n : l * c ≤ n := by omega
    have hb_pos : 1 ≤ b := by omega
    have hc_pos : 1 ≤ c := by omega
    have hla_pos : 1 ≤ l * a := Nat.mul_pos hl1 ha
    have hlb_pos : 1 ≤ l * b := Nat.mul_pos hl1 hb_pos
    have hlc_pos : 1 ≤ l * c := Nat.mul_pos hl1 hc_pos
    set u : Fin n := ⟨l * a - 1, scale_index_lt hl1 ha (le_of_lt (lt_trans hab hbc)) hlc_le_n⟩
    set v : Fin n := ⟨l * b - 1, scale_index_lt hl1 hb_pos (le_of_lt hbc) hlc_le_n⟩
    set w : Fin n := ⟨l * c - 1, scale_index_lt hl1 hc_pos (le_refl c) hlc_le_n⟩
    have hu_val : u.1 + 1 = l * a := by dsimp [u]; omega
    have hv_val : v.1 + 1 = l * b := by dsimp [v]; omega
    have hw_val : w.1 + 1 = l * c := by dsimp [w]; omega
    have hw_full : 2 * (w.1 + 1) - jacoInDegree (w.1 + 1) ≤ n := by
      rw [hw_val, jacoReach_eq_add_outDegree]; exact hw_reach
    have hv_full : 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n := by
      have := jacoReach_strictMono hlb_pos (Nat.mul_lt_mul_of_pos_left hbc (by omega : 0 < l))
      rw [hv_val]; rw [hw_val] at hw_full; omega
    have hu_full : 2 * (u.1 + 1) - jacoInDegree (u.1 + 1) ≤ n := by
      have := jacoReach_strictMono hla_pos (Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < l))
      rw [hu_val]; rw [hv_val] at hv_full; omega
    have hlt_ac : l * a < l * c := Nat.mul_lt_mul_of_pos_left (lt_trans hab hbc) (by omega : 0 < l)
    have hadj_uw : (jacoGraph n).Adj u w := by
      rw [jacoGraph_adj_iff, infJacoAdj_iff, hu_val, hw_val, jacoReach_eq_add_outDegree]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, Or.inl ⟨hla_pos, hlt_ac, hreach_ac⟩⟩
    have hcl := jacoGraph_primitiveHole_scale hl1 ha hab hbc hlc_le_n hadj_uw
    refine ⟨{u, v, w}, ?_, scaleTriple_sum_div ha hab hbc hl1 hu_val hv_val hw_val⟩
    rw [mem_centralPythagoreanHoleFinsetOfType_iff ha, isCentralPythagoreanHoleOfType_iff,
      isPythagoreanHoleOfType_iff, ← mem_primitiveHoleFinset_iff]
    refine ⟨⟨hcl, l, hl1, u, v, w, rfl, ?_, ?_, ?_⟩, ?_⟩
    · rw [degree_jacoGraph_eq_self hu_full, hu_val]
    · rw [degree_jacoGraph_eq_self hv_full, hv_val]
    · rw [degree_jacoGraph_eq_self hw_full, hw_val]
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

/-! ### Corollary 4.4, Corollary 4.5, and Theorem 4.6 -/

private lemma jacoInDegree_step_identity {r : ℕ} (hr : 1 ≤ r) :
    jacoInDegree (r + 1) +
      ((Finset.Ico 1 r).filter (fun k ↦ 2 * k - jacoInDegree k = r)).card =
      jacoInDegree r + 1 := by
  rcases r with _ | m
  · omega
  · rw [jacoInDegree_succ (m + 1), jacoInDegree_succ m]
    set S₁ := (Finset.Ico 1 (m + 1)).filter (fun k ↦ m + 1 ≤ 2 * k - jacoInDegree k)
    set S₂ := (Finset.Ico 1 (m + 2)).filter (fun k ↦ m + 2 ≤ 2 * k - jacoInDegree k)
    set E := (Finset.Ico 1 (m + 1)).filter (fun k ↦ 2 * k - jacoInDegree k = m + 1)
    have hm_mem : m + 1 ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_Ico]
      have := jacoInDegree_lt (by omega : 1 ≤ m + 1); exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hE_sub : E ⊆ S₁ := fun k hk ↦ by
      simp only [E, S₁, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsdiff_eq : S₂.erase (m + 1) = S₁ \ E := by
      ext k
      simp only [S₁, S₂, E, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico]
      omega
    have h1 : (S₂.erase (m + 1)).card + 1 = S₂.card := Finset.card_erase_add_one hm_mem
    have h2 : (S₁ \ E).card + E.card = S₁.card := Finset.card_sdiff_add_card_eq_card hE_sub
    rw [hsdiff_eq] at h1; omega

private lemma jacoInDegree_no_double_step {r : ℕ} (hr : 1 ≤ r) :
    jacoInDegree (r + 2) ≤ jacoInDegree r + 1 := by
  by_contra hgt
  have hs1 := jacoInDegree_succ_le r
  have hs2 := jacoInDegree_succ_le (r + 1)
  rw [show r + 1 + 1 = r + 2 from rfl] at hs2
  have h1 : jacoInDegree (r + 1) = jacoInDegree r + 1 := by omega
  have h2 : jacoInDegree (r + 2) = jacoInDegree (r + 1) + 1 := by omega
  have hE1 : ((Finset.Ico 1 r).filter (fun k ↦ 2 * k - jacoInDegree k = r)).card = 0 := by
    have := jacoInDegree_step_identity hr; omega
  have hE2 : ((Finset.Ico 1 (r + 1)).filter
      (fun k ↦ 2 * k - jacoInDegree k = r + 1)).card = 0 := by
    have := jacoInDegree_step_identity (by omega : 1 ≤ r + 1)
    rw [show r + 1 + 1 = r + 2 from rfl] at this; omega
  have hno_r : ∀ k, 1 ≤ k → 2 * k - jacoInDegree k ≠ r := by
    intro k hk hfk
    by_cases hkr : k < r
    · have hmem : k ∈ (Finset.Ico 1 r).filter (fun k ↦ 2 * k - jacoInDegree k = r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk, hkr⟩, hfk⟩
      have := Finset.card_pos.mpr ⟨k, hmem⟩; omega
    · have := jacoReach_mono hr (by omega : r ≤ k); have := jacoInDegree_lt hr; omega
  have hno_r1 : ∀ k, 1 ≤ k → 2 * k - jacoInDegree k ≠ r + 1 := by
    intro k hk hfk
    by_cases hkr : k < r + 1
    · have hmem : k ∈ (Finset.Ico 1 (r + 1)).filter (fun k ↦ 2 * k - jacoInDegree k = r + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk, hkr⟩, hfk⟩
      have := Finset.card_pos.mpr ⟨k, hmem⟩; omega
    · have := jacoReach_mono (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ k)
      have := jacoInDegree_lt (by omega : 1 ≤ r + 1); omega
  cases r with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hd1 := jacoInDegree_one
      have hd2 := jacoInDegree_of_fisher adaptedFisherTable_values.2.1
      have hd3 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.1
      rw [show 0 + 1 + 2 = 3 from rfl, show 0 + 1 + 1 = 2 from rfl] at h2
      omega
    | succ m' =>
      set A := (Finset.Icc 1 (m' + 2)).filter (fun k ↦ 2 * k - jacoInDegree k ≤ m' + 2)
      have hA_ne : A.Nonempty := ⟨1, by simp [A, jacoInDegree_one]⟩
      set k := A.max' hA_ne
      have hk_mem : k ∈ A := Finset.max'_mem A hA_ne
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk_mem
      have hfk_le : 2 * k - jacoInDegree k ≤ m' + 2 := hk_mem.2
      have hfk_ne : 2 * k - jacoInDegree k ≠ m' + 2 := hno_r k hk_mem.1.1
      have hkr_lt : k < m' + 2 := by
        by_contra hge
        have hkeq : k = m' + 2 := by omega
        have := jacoInDegree_lt (by omega : 1 ≤ m' + 2)
        rw [hkeq] at hfk_le; omega
      have hk1_not_A : k + 1 ∉ A := fun hmem ↦ by
        have := Finset.le_max' A (k + 1) hmem; omega
      simp only [A, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hk1_not_A
      have hfk1_gt : m' + 2 < 2 * (k + 1) - jacoInDegree (k + 1) :=
        hk1_not_A ⟨by omega, by omega⟩
      have hd_step1 := jacoInDegree_le_succ hk_mem.1.1
      have hd_step2 := jacoInDegree_succ_le k
      have hfk1_ne : 2 * (k + 1) - jacoInDegree (k + 1) ≠ m' + 3 := hno_r1 (k + 1) (by omega)
      omega

private lemma jacoInDegree_add_three_ge {r : ℕ} (hr : 1 ≤ r) :
    jacoInDegree r + 1 ≤ jacoInDegree (r + 3) := by
  by_contra hlt
  have hmono1 := jacoInDegree_le_succ hr
  have hmono2 := jacoInDegree_le_succ (by omega : 1 ≤ r + 1)
  have hmono3 := jacoInDegree_le_succ (by omega : 1 ≤ r + 2)
  rw [show r + 1 + 1 = r + 2 from rfl] at hmono2
  rw [show r + 2 + 1 = r + 3 from rfl] at hmono3
  have hE1 : ((Finset.Ico 1 r).filter (fun k ↦ 2 * k - jacoInDegree k = r)).card = 1 := by
    have := jacoInDegree_step_identity hr; omega
  have hE2 : ((Finset.Ico 1 (r + 1)).filter
      (fun k ↦ 2 * k - jacoInDegree k = r + 1)).card = 1 := by
    have := jacoInDegree_step_identity (by omega : 1 ≤ r + 1)
    rw [show r + 1 + 1 = r + 2 from rfl] at this; omega
  have hE3 : ((Finset.Ico 1 (r + 2)).filter
      (fun k ↦ 2 * k - jacoInDegree k = r + 2)).card = 1 := by
    have := jacoInDegree_step_identity (by omega : 1 ≤ r + 2)
    rw [show r + 2 + 1 = r + 3 from rfl] at this; omega
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico 1 r).filter
    (fun k ↦ 2 * k - jacoInDegree k = r)).card)
  obtain ⟨k₂, hk₂⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico 1 (r + 1)).filter
    (fun k ↦ 2 * k - jacoInDegree k = r + 1)).card)
  obtain ⟨k₃, hk₃⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico 1 (r + 2)).filter
    (fun k ↦ 2 * k - jacoInDegree k = r + 2)).card)
  simp only [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂ hk₃
  have hk12 : k₁ < k₂ := by
    by_contra hge; have := jacoReach_mono hk₂.1.1 (by omega : k₂ ≤ k₁); omega
  have hk23 : k₂ < k₃ := by
    by_contra hge; have := jacoReach_mono hk₃.1.1 (by omega : k₃ ≤ k₂); omega
  have hd_step : jacoInDegree (k₁ + 2) ≤ jacoInDegree k₁ + 1 :=
    jacoInDegree_no_double_step hk₁.1.1
  have hreach_k3 : 2 * (k₁ + 2) - jacoInDegree (k₁ + 2) ≤ 2 * k₃ - jacoInDegree k₃ :=
    jacoReach_mono (by omega) (by omega : k₁ + 2 ≤ k₃)
  omega

private lemma jacoInDegree_fifteen_add_three_mul (m : ℕ) :
    6 + m ≤ jacoInDegree (15 + 3 * m) := by
  induction m with
  | zero =>
    have h15 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact le_of_eq h15.symm
  | succ m ih =>
    have hstep := jacoInDegree_add_three_ge (by omega : 1 ≤ 15 + 3 * m)
    have heq : 15 + 3 * (m + 1) = (15 + 3 * m) + 3 := by ring
    rw [heq]; omega

/-- Exact range of `k ≥ 1` where the reachability condition `5 * k ≤ 3 * k + d^+(v_{3k})` of
Corollary 4.4 holds: `1 ≤ k ≤ 4`. -/
theorem three_four_five_reach_iff {k : ℕ} (hk : 1 ≤ k) :
    5 * k ≤ 3 * k + jacoOutDegree (3 * k) ↔ k ≤ 4 := by
  constructor
  · intro hreach; by_contra hgt
    obtain ⟨m, rfl⟩ : ∃ m, k = 5 + m := ⟨k - 5, by omega⟩
    have hd := jacoInDegree_fifteen_add_three_mul m
    rw [jacoOutDegree_def] at hreach
    have heq : 3 * (5 + m) = 15 + 3 * m := by ring
    rw [heq] at hreach; omega
  · intro hle
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
    · have := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.1
      simp only [Nat.mul_one]; omega
    · have := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.1
      rw [show 3 * 2 = 6 from rfl]; omega
    · have := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.1
      rw [show 3 * 3 = 9 from rfl]; omega
    · have := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.1
      rw [show 3 * 4 = 12 from rfl]; omega

/-- Counterexample showing Corollary 4.4's reachability hypothesis fails at `k = 5`:
`3 * 5 + d^+(v_{15}) = 24 < 25 = 5 * 5`. -/
theorem three_four_five_reach_counterexample_five :
    ¬ (5 * 5 ≤ 3 * 5 + jacoOutDegree (3 * 5)) ∧ 3 * 5 + jacoOutDegree (3 * 5) = 24 := by
  have h15 := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show 3 * 5 = 15 from rfl]; omega

private lemma three_four_five_ordered : IsOrderedPythagoreanTriple 3 4 5 := by
  rw [isOrderedPythagoreanTriple_iff]; decide

private lemma five_mul_add_outDegree_values :
    5 * 1 + jacoOutDegree (5 * 1) = 8 ∧ 5 * 2 + jacoOutDegree (5 * 2) = 16 ∧
    5 * 3 + jacoOutDegree (5 * 3) = 24 ∧ 5 * 4 + jacoOutDegree (5 * 4) = 32 ∧
    5 * 5 + jacoOutDegree (5 * 5) = 41 := by
  have h5 := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.1
  have h10 := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.1
  have h15 := jacoOutDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h20 := jacoOutDegree_of_fisher
    adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h25 := jacoOutDegree_of_fisher
    adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show 5 * 1 = 5 from rfl, show 5 * 2 = 10 from rfl, show 5 * 3 = 15 from rfl,
    show 5 * 4 = 20 from rfl, show 5 * 5 = 25 from rfl]; omega

/-- Theorem 4.6 (`\label{T-PHJG2}`, `Paper-3-Revised.tex:335-340`), interval form: for `1 ≤ k ≤ 4`
and `5k + d^+(v_{5k}) ≤ n < 5(k+1) + d^+(v_{5(k+1)})`, `J*_n(1)` has `k` central Pythagorean
holes of type `(3, 4, 5)`. -/
theorem centralPythagoreanHoleNumberOfType_three_four_five_interval {k n : ℕ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hlo : 5 * k + jacoOutDegree (5 * k) ≤ n)
    (hhi : n < 5 * (k + 1) + jacoOutDegree (5 * (k + 1))) :
    centralPythagoreanHoleNumberOfType n 3 4 5 = k := by
  rw [centralPythagoreanHoleNumberOfType_eq_card_scales three_four_five_ordered]
  have hfilt :
      (Finset.Icc 1 n).filter (fun l ↦
        l * 5 + jacoOutDegree (l * 5) ≤ n ∧
          l * 5 ≤ l * 3 + jacoOutDegree (l * 3)) = Finset.Icc 1 k := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hl1, _⟩, hreach_n, hreach_35⟩
      have hreach_35' : 5 * l ≤ 3 * l + jacoOutDegree (3 * l) := by
        simpa [Nat.mul_comm] using hreach_35
      have hl4 : l ≤ 4 := (three_four_five_reach_iff hl1).mp hreach_35'
      refine ⟨hl1, ?_⟩; by_contra hgt
      have hreach_k1 : (k + 1) * 5 + jacoOutDegree ((k + 1) * 5) ≤
          l * 5 + jacoOutDegree (l * 5) := by
        rw [← jacoReach_eq_add_outDegree, ← jacoReach_eq_add_outDegree]
        exact jacoReach_mono (by omega) (by omega)
      have hcomm : 5 * (k + 1) + jacoOutDegree (5 * (k + 1)) =
          (k + 1) * 5 + jacoOutDegree ((k + 1) * 5) := by ring_nf
      omega
    · rintro ⟨hl1, hlk⟩
      have hreach_35 : l * 5 ≤ l * 3 + jacoOutDegree (l * 3) := by
        have := (three_four_five_reach_iff hl1).mpr (le_trans hlk hk4)
        simpa [Nat.mul_comm] using this
      have hreach_k : l * 5 + jacoOutDegree (l * 5) ≤ 5 * k + jacoOutDegree (5 * k) := by
        rw [← jacoReach_eq_add_outDegree, ← jacoReach_eq_add_outDegree]
        exact jacoReach_mono (by omega) (by omega)
      refine ⟨⟨hl1, ?_⟩, le_trans hreach_k hlo, hreach_35⟩
      have : l ≤ l * 5 := by omega
      omega
  rw [hfilt, Nat.card_Icc]; omega

/-- Corollary 4.4 (`\label{C-PHJG1c}`, `Paper-3-Revised.tex:321-326`): for `1 ≤ k`, when
`n = 5k + d^+(v_{5k})` and `5k ≤ 3k + d^+(v_{3k})` (equivalently `1 ≤ k ≤ 4`), `J*_n(1)` has
`k` central Pythagorean holes of type `(3, 4, 5)`. -/
theorem centralPythagoreanHoleNumberOfType_three_four_five_exact {k n : ℕ}
    (hk : 1 ≤ k) (hn : n = 5 * k + jacoOutDegree (5 * k))
    (hreach : 5 * k ≤ 3 * k + jacoOutDegree (3 * k)) :
    centralPythagoreanHoleNumberOfType n 3 4 5 = k := by
  have hk4 : k ≤ 4 := (three_four_five_reach_iff hk).mp hreach
  have hlt : 5 * k + jacoOutDegree (5 * k) <
      5 * (k + 1) + jacoOutDegree (5 * (k + 1)) := by
    rw [← jacoReach_eq_add_outDegree, ← jacoReach_eq_add_outDegree]
    exact jacoReach_strictMono (by omega) (by omega)
  exact centralPythagoreanHoleNumberOfType_three_four_five_interval hk hk4
    (le_of_eq hn.symm) (hn ▸ hlt)

/-- Theorem 4.6 (`\label{T-PHJG2}`, `Paper-3-Revised.tex:335-340`), closed-form floor division:
for `8 ≤ n ≤ 39`, `centralPythagoreanHoleNumberOfType n 3 4 5 = n / 8`. -/
theorem centralPythagoreanHoleNumberOfType_three_four_five_eq_div_eight {n : ℕ}
    (hlo : 8 ≤ n) (hhi : n ≤ 39) :
    centralPythagoreanHoleNumberOfType n 3 4 5 = n / 8 := by
  have hvals := five_mul_add_outDegree_values
  have h16 : 5 * (1 + 1) + jacoOutDegree (5 * (1 + 1)) = 16 := hvals.2.1
  have h24 : 5 * (2 + 1) + jacoOutDegree (5 * (2 + 1)) = 24 := hvals.2.2.1
  have h32 : 5 * (3 + 1) + jacoOutDegree (5 * (3 + 1)) = 32 := hvals.2.2.2.1
  have h41 : 5 * (4 + 1) + jacoOutDegree (5 * (4 + 1)) = 41 := hvals.2.2.2.2
  by_cases h1 : n < 16
  · have := centralPythagoreanHoleNumberOfType_three_four_five_interval (k := 1) (n := n)
      (by omega) (by omega) (by omega) (by omega); omega
  · by_cases h2 : n < 24
    · have := centralPythagoreanHoleNumberOfType_three_four_five_interval (k := 2) (n := n)
        (by omega) (by omega) (by omega) (by omega); omega
    · by_cases h3 : n < 32
      · have := centralPythagoreanHoleNumberOfType_three_four_five_interval (k := 3) (n := n)
          (by omega) (by omega) (by omega) (by omega); omega
      · have := centralPythagoreanHoleNumberOfType_three_four_five_interval (k := 4) (n := n)
          (by omega) (by omega) (by omega) (by omega); omega

/-- Asymptotic failure of the `⌊n / 8⌋` formula at `n = 40`: `40 / 8 = 5`, whereas
`5 * 5 + d^+(v_{25}) = 41 > 40`, so `J*_{40}(1)` has only `4` central `(3, 4, 5)` holes. -/
theorem centralPythagoreanHoleNumberOfType_three_four_five_forty_counterexample :
    centralPythagoreanHoleNumberOfType 40 3 4 5 = 4 ∧ 40 / 8 = 5 ∧
    5 * 5 + jacoOutDegree 25 = 41 := by
  have hvals := five_mul_add_outDegree_values
  have h41 : 5 * (4 + 1) + jacoOutDegree (5 * (4 + 1)) = 41 := hvals.2.2.2.2
  have h40 := centralPythagoreanHoleNumberOfType_three_four_five_interval (k := 4) (n := 40)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨h40, by decide, hvals.2.2.2.2⟩

/-- Corollary 4.5 (`Paper-3-Revised.tex:328-333`), part 1: `J*_n(1)` has no Pythagorean holes
for `1 ≤ n ≤ 7`, because every vertex has degree at most `4`. -/
theorem pythagoreanHoleNumber_jacoGraph_eq_zero_of_le_seven {n : ℕ} (_hn : 1 ≤ n) (hn7 : n ≤ 7) :
    pythagoreanHoleNumber (jacoGraph n) = 0 := by
  have hd5 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.1
  have hdeg_le4 : ∀ v : Fin n, (jacoGraph n).degree v ≤ 4 := by
    intro v
    by_cases hv : v.1 + 1 ≤ 4
    · exact le_trans (degree_jacoGraph_le_succ_val n v) hv
    · have htail := degree_jacoGraph_antitone_tail (n := n)
        (u := ⟨4, by omega⟩) (v := v) (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
      have hdeg5 : (jacoGraph n).degree ⟨4, by omega⟩ ≤ 4 := by
        rw [degree_jacoGraph, jacoOutDegree_def]; dsimp; omega
      exact le_trans htail hdeg5
  rw [pythagoreanHoleNumber_def, Finset.card_eq_zero]; ext s
  simp only [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff, Finset.notMem_empty,
    iff_false, not_and]
  rintro _ ⟨u, v, w, _, ht⟩
  have h3 := ht.three_le_left; have hord := (isOrderedPythagoreanTriple_iff _ _ _).mp ht
  have := hdeg_le4 w; omega

private lemma ordered_pythagorean_le_nine {a b c : ℕ}
    (ht : IsOrderedPythagoreanTriple a b c) (hc : c ≤ 9) :
    a = 3 ∧ b = 4 ∧ c = 5 := by
  have h3 := ht.three_le_left; rw [isOrderedPythagoreanTriple_iff] at ht
  rcases ht with ⟨_, hab, hbc, heq⟩
  rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9) with rfl | rfl | rfl | rfl | rfl <;>
    omega

private lemma pythagoreanHoleFinset_eq_of_deg_le_five {n : ℕ}
    (hdeg5 : ∀ v : Fin n, (jacoGraph n).degree v ≤ 5) :
    pythagoreanHoleFinset (jacoGraph n) =
      (((Finset.univ.filter (fun u : Fin n ↦ (jacoGraph n).degree u = 3)) ×ˢ
        (Finset.univ.filter (fun v : Fin n ↦ (jacoGraph n).degree v = 4)) ×ˢ
        (Finset.univ.filter (fun w : Fin n ↦ (jacoGraph n).degree w = 5))).filter
        (fun p : Fin n × Fin n × Fin n ↦
          (jacoGraph n).Adj p.1 p.2.1 ∧
          (jacoGraph n).Adj p.1 p.2.2 ∧
          (jacoGraph n).Adj p.2.1 p.2.2)).image
        (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin n))) := by
  ext s
  simp only [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hcl, _⟩, u, v, w, rfl, ht⟩
    rcases ordered_pythagorean_le_nine ht (le_trans (hdeg5 w) (by omega)) with ⟨hdu, hdv, hdw⟩
    refine ⟨(u, v, w), ⟨⟨hdu, hdv, hdw⟩, ?_, ?_, ?_⟩, rfl⟩
    · exact hcl (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))
        (fun h ↦ by dsimp at h; rw [h] at hdu; omega)
    · exact hcl (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))
        (fun h ↦ by dsimp at h; rw [h] at hdu; omega)
    · exact hcl (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))
        (fun h ↦ by dsimp at h; rw [h] at hdv; omega)
  · rintro ⟨⟨u, v, w⟩, ⟨⟨hdu, hdv, hdw⟩, huv, huw, hvw⟩, rfl⟩
    dsimp only at hdu hdv hdw huv huw hvw
    have hne_uv : u ≠ v := fun h ↦ by rw [h] at hdu; omega
    have hne_uw : u ≠ w := fun h ↦ by rw [h] at hdu; omega
    have hne_vw : v ≠ w := fun h ↦ by rw [h] at hdv; omega
    refine ⟨⟨?_, ?_⟩, u, v, w, rfl, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
      all_goals (rw [h1] at hxy ⊢; rw [h2] at hxy ⊢)
      all_goals first
        | exact (hxy rfl).elim | exact huv | exact huv.symm
        | exact huw | exact huw.symm | exact hvw | exact hvw.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_vw]
      · simp [hne_uv, hne_uw]
    · rw [hdu, hdv, hdw]; exact three_four_five_ordered

private lemma jacoInDegree_le_nine_vals :
    jacoInDegree 1 = 0 ∧ jacoInDegree 2 = 1 ∧ jacoInDegree 3 = 1 ∧
    jacoInDegree 4 = 1 ∧ jacoInDegree 5 = 2 ∧ jacoInDegree 6 = 2 ∧
    jacoInDegree 7 = 3 ∧ jacoInDegree 8 = 3 ∧ jacoInDegree 9 = 3 :=
  ⟨jacoInDegree_one,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.1,
   jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.1⟩

private lemma degree_jacoGraph_eight (v : Fin 8) :
    (jacoGraph 8).degree v = [1, 2, 3, 4, 5, 4, 4, 3][v.1]?.getD 0 := by
  rcases jacoInDegree_le_nine_vals with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  rw [degree_jacoGraph, jacoOutDegree_def]
  fin_cases v <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma jacoInDegree_succ_eight (v : Fin 8) :
    jacoInDegree (v.1 + 1) = [0, 1, 1, 1, 2, 2, 3, 3][v.1]?.getD 0 := by
  rcases jacoInDegree_le_nine_vals with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  fin_cases v <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma degree_jacoGraph_nine (v : Fin 9) :
    (jacoGraph 9).degree v = [1, 2, 3, 4, 5, 5, 5, 4, 3][v.1]?.getD 0 := by
  rcases jacoInDegree_le_nine_vals with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [degree_jacoGraph, jacoOutDegree_def]
  fin_cases v <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private lemma jacoInDegree_succ_nine (v : Fin 9) :
    jacoInDegree (v.1 + 1) = [0, 1, 1, 1, 2, 2, 3, 3, 3][v.1]?.getD 0 := by
  rcases jacoInDegree_le_nine_vals with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases v <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Boundary counterexample at `n = 8`: `J*_8(1)` has `3` Pythagorean holes (`{v_3, v_4, v_5}`,
`{v_5, v_6, v_8}`, and `{v_5, v_7, v_8}`), rather than a unique one. -/
theorem pythagoreanHoleNumber_jacoGraph_eight :
    pythagoreanHoleNumber (jacoGraph 8) = 3 := by
  have hdeg5 : ∀ v : Fin 8, (jacoGraph 8).degree v ≤ 5 := by
    intro v; rw [degree_jacoGraph_eight]; fin_cases v <;> decide
  rw [pythagoreanHoleNumber_def, pythagoreanHoleFinset_eq_of_deg_le_five hdeg5]
  simp only [degree_jacoGraph_eight, jacoGraph_adj_iff, infJacoAdj_iff, jacoInDegree_succ_eight]
  decide

/-- Boundary counterexample at `n = 9`: `J*_9(1)` has `3` Pythagorean holes (`{v_3, v_4, v_5}`,
`{v_6, v_7, v_9}`, and `{v_6, v_8, v_9}`), rather than a unique one. -/
theorem pythagoreanHoleNumber_jacoGraph_nine :
    pythagoreanHoleNumber (jacoGraph 9) = 3 := by
  have hdeg5 : ∀ v : Fin 9, (jacoGraph 9).degree v ≤ 5 := by
    intro v; rw [degree_jacoGraph_nine]; fin_cases v <;> decide
  rw [pythagoreanHoleNumber_def, pythagoreanHoleFinset_eq_of_deg_le_five hdeg5]
  simp only [degree_jacoGraph_nine, jacoGraph_adj_iff, infJacoAdj_iff, jacoInDegree_succ_nine]
  decide

/-- Corollary 4.5 (`Paper-3-Revised.tex:328-333`), part 2: for every `10 ≤ n ≤ 15`, `J*_n(1)` has
a unique Pythagorean hole (`{v_3, v_4, v_5}`). -/
theorem pythagoreanHoleNumber_jacoGraph_eq_one_of_ten_to_fifteen {n : ℕ}
    (hn10 : 10 ≤ n) (hn15 : n ≤ 15) :
    pythagoreanHoleNumber (jacoGraph n) = 1 := by
  have hd3 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.1
  have hd5 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.1
  have hd10 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.2.2.2.2.2.2.2.1
  have hdeg_le9 : ∀ v : Fin n, (jacoGraph n).degree v ≤ 9 := by
    intro v
    by_cases hv : v.1 + 1 ≤ 9
    · exact le_trans (degree_jacoGraph_le_succ_val n v) hv
    · have htail := degree_jacoGraph_antitone_tail (n := n)
        (u := ⟨9, by omega⟩) (v := v) (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
      have hdeg10 : (jacoGraph n).degree ⟨9, by omega⟩ ≤ 9 := by
        rw [degree_jacoGraph, jacoOutDegree_def]; dsimp; omega
      exact le_trans htail hdeg10
  have hdeg_three_iff : ∀ v : Fin n, (jacoGraph n).degree v = 3 ↔ v = ⟨2, by omega⟩ := by
    intro v; constructor
    · intro hdeg
      by_cases hv_lt : v.1 + 1 < 3
      · have := degree_jacoGraph_le_succ_val n v; omega
      · by_cases hv_eq : v.1 + 1 = 3
        · exact Fin.ext (show v.1 = 2 by omega)
        · by_cases hfull : 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n
          · have := degree_jacoGraph_eq_self hfull; omega
          · have htail := degree_jacoGraph_antitone_tail (n := n)
              (u := v) (v := ⟨n - 1, by omega⟩) (Fin.le_def.mpr (by dsimp; omega)) (by omega)
            have hdeg_last : (jacoGraph n).degree ⟨n - 1, by omega⟩ = jacoInDegree n := by
              rw [degree_jacoGraph]
              have hl_val : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
              rw [hl_val]; simp
            have hd_n : 4 ≤ jacoInDegree n := le_trans (by omega : 4 ≤ jacoInDegree 10)
              (jacoInDegree_mono (by omega) hn10)
            omega
    · rintro rfl; exact degree_jacoGraph_eq_self (by dsimp; omega)
  have hfinset : pythagoreanHoleFinset (jacoGraph n) =
      ({({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n))} :
        Finset (Finset (Fin n))) := by
    ext s; simp only [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcl, u, v, w, rfl, ht⟩
      rcases ordered_pythagorean_le_nine ht (hdeg_le9 w) with ⟨hdu, hdv, hdw⟩
      have hu_eq : u = ⟨2, by omega⟩ := (hdeg_three_iff u).mp hdu
      rw [hu_eq] at hcl ⊢
      have hadj_v : (jacoGraph n).Adj ⟨2, by omega⟩ v :=
        hcl.1 (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))
          (fun h ↦ by have := (hdeg_three_iff v).mpr h.symm; omega)
      have hadj_w : (jacoGraph n).Adj ⟨2, by omega⟩ w :=
        hcl.1 (Finset.mem_coe.mpr (by simp)) (Finset.mem_coe.mpr (by simp))
          (fun h ↦ by have := (hdeg_three_iff w).mpr h.symm; omega)
      rw [jacoGraph_adj_iff, infJacoAdj_iff, infJacoAdj_iff] at hadj_v hadj_w
      dsimp at hadj_v hadj_w
      have hv_le5 : v.1 + 1 ≤ 5 := by rcases hadj_v.2 with h1 | h2 <;> omega
      have hw_le5 : w.1 + 1 ≤ 5 := by rcases hadj_w.2 with h1 | h2 <;> omega
      have hv_full : (jacoGraph n).degree v = v.1 + 1 := by
        apply degree_jacoGraph_eq_self
        have := jacoReach_mono (by omega : 1 ≤ v.1 + 1) hv_le5; omega
      have hw_full : (jacoGraph n).degree w = w.1 + 1 := by
        apply degree_jacoGraph_eq_self
        have := jacoReach_mono (by omega : 1 ≤ w.1 + 1) hw_le5; omega
      have hv_eq : v = ⟨3, by omega⟩ := Fin.ext (show v.1 = 3 by omega)
      have hw_eq : w = ⟨4, by omega⟩ := Fin.ext (show w.1 = 4 by omega)
      rw [hv_eq, hw_eq]
    · rintro rfl
      have hcl : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)) ∈
          primitiveHoleFinset (jacoGraph n) := by
        refine jacoGraph_primitiveHole_scale (l := 1) (i := 3) (j := 4) (k := 5) (m := n)
          (by omega) (by omega) (by omega) (by omega) (by omega) ?_
        rw [jacoGraph_adj_iff, infJacoAdj_iff]
        refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
      rw [mem_primitiveHoleFinset_iff] at hcl
      refine ⟨hcl, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, rfl, ?_⟩
      have hd3' : (jacoGraph n).degree ⟨2, by omega⟩ = 3 :=
        degree_jacoGraph_eq_self (by dsimp; omega)
      have hd4' : (jacoGraph n).degree ⟨3, by omega⟩ = 4 := by
        apply degree_jacoGraph_eq_self
        have := jacoReach_mono (by omega : 1 ≤ 4) (by omega : 4 ≤ 5); dsimp; omega
      have hd5' : (jacoGraph n).degree ⟨4, by omega⟩ = 5 :=
        degree_jacoGraph_eq_self (by dsimp; omega)
      rw [hd3', hd4', hd5']; exact three_four_five_ordered
  rw [pythagoreanHoleNumber_def, hfinset, Finset.card_singleton]

/-- Corollary 4.5 (`Paper-3-Revised.tex:328-333`), part 3: for every `n ≥ 16`, `J*_n(1)` has at
least two Pythagorean holes (`{v_3, v_4, v_5}` and `{v_6, v_8, v_{10}}`), confirming `10 ≤ n ≤ 15`
is the exact uniqueness range. -/
theorem two_le_pythagoreanHoleNumber_jacoGraph_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    2 ≤ pythagoreanHoleNumber (jacoGraph n) := by
  have hvals := five_mul_add_outDegree_values
  have h8 : 5 + jacoOutDegree 5 = 8 := by simpa using hvals.1
  have h16 : 2 * 5 + jacoOutDegree (2 * 5) = 16 := by
    simpa [show 2 * 5 = 5 * 2 by ring] using hvals.2.1
  have hcard :
      ((Finset.Icc 1 n).filter (fun l ↦
        l * 5 + jacoOutDegree (l * 5) ≤ n ∧
          l * 5 ≤ l * 3 + jacoOutDegree (l * 3))).card ≥ 2 := by
    have hsub : Finset.Icc 1 2 ⊆
        (Finset.Icc 1 n).filter (fun l ↦
          l * 5 + jacoOutDegree (l * 5) ≤ n ∧
            l * 5 ≤ l * 3 + jacoOutDegree (l * 3)) := by
      intro l hl; simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      have h35 : l * 5 ≤ l * 3 + jacoOutDegree (l * 3) := by
        have := (three_four_five_reach_iff hl.1).mpr (by omega : l ≤ 4)
        simpa [Nat.mul_comm] using this
      rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
      · exact ⟨⟨by omega, by omega⟩, by simp only [one_mul]; omega, h35⟩
      · exact ⟨⟨by omega, by omega⟩, by omega, h35⟩
    calc
      2 = (Finset.Icc 1 2).card := by simp
      _ ≤ ((Finset.Icc 1 n).filter (fun l ↦
            l * 5 + jacoOutDegree (l * 5) ≤ n ∧
              l * 5 ≤ l * 3 + jacoOutDegree (l * 3))).card := Finset.card_le_card hsub
  calc
    2 ≤ centralPythagoreanHoleNumberOfType n 3 4 5 := by
      rw [centralPythagoreanHoleNumberOfType_eq_card_scales three_four_five_ordered]; exact hcard
    _ ≤ pythagoreanHoleNumber (jacoGraph n) :=
      centralPythagoreanHoleNumberOfType_le_pythagoreanHoleNumber three_four_five_ordered

/-! ### Decomposition by Primitive Triples (Theorem 4.8) and General Division (Corollary 4.9) -/

private lemma triple_components_eq_of_degrees {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {s : Finset V} {a₁ b₁ c₁ a₂ b₂ c₂ l₁ l₂ : ℕ}
    (ht₁ : IsPrimitivePythagoreanTriple a₁ b₁ c₁) (ht₂ : IsPrimitivePythagoreanTriple a₂ b₂ c₂)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    (hset₁ : ({u₁, v₁, w₁} : Finset V) = s) (hset₂ : ({u₂, v₂, w₂} : Finset V) = s)
    (hdu₁ : G.degree u₁ = l₁ * a₁) (hdv₁ : G.degree v₁ = l₁ * b₁) (hdw₁ : G.degree w₁ = l₁ * c₁)
    (hdu₂ : G.degree u₂ = l₂ * a₂) (hdv₂ : G.degree v₂ = l₂ * b₂) (hdw₂ : G.degree w₂ = l₂ * c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [isPrimitivePythagoreanTriple_iff, isOrderedPythagoreanTriple_iff] at ht₁ ht₂
  rcases ht₁ with ⟨⟨ha₁, hab₁, hbc₁, _⟩, hgcd₁⟩
  rcases ht₂ with ⟨⟨ha₂, hab₂, hbc₂, _⟩, hgcd₂⟩
  have hlt1_uv : G.degree u₁ < G.degree v₁ := by
    rw [hdu₁, hdv₁]; exact Nat.mul_lt_mul_of_pos_left hab₁ hl₁
  have hlt1_vw : G.degree v₁ < G.degree w₁ := by
    rw [hdv₁, hdw₁]; exact Nat.mul_lt_mul_of_pos_left hbc₁ hl₁
  have hlt2_uv : G.degree u₂ < G.degree v₂ := by
    rw [hdu₂, hdv₂]; exact Nat.mul_lt_mul_of_pos_left hab₂ hl₂
  have hlt2_vw : G.degree v₂ < G.degree w₂ := by
    rw [hdv₂, hdw₂]; exact Nat.mul_lt_mul_of_pos_left hbc₂ hl₂
  have hu2_mem : u₂ ∈ ({u₁, v₁, w₁} : Finset V) := by rw [hset₁, ← hset₂]; simp
  have hv2_mem : v₂ ∈ ({u₁, v₁, w₁} : Finset V) := by rw [hset₁, ← hset₂]; simp
  have hw2_mem : w₂ ∈ ({u₁, v₁, w₁} : Finset V) := by rw [hset₁, ← hset₂]; simp
  have hu1_mem : u₁ ∈ ({u₂, v₂, w₂} : Finset V) := by rw [hset₂, ← hset₁]; simp
  have hw1_mem : w₁ ∈ ({u₂, v₂, w₂} : Finset V) := by rw [hset₂, ← hset₁]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_mem hv2_mem hw2_mem hu1_mem hw1_mem
  have hu_eq : G.degree u₁ = G.degree u₂ := by
    have := (by rcases hu2_mem with rfl | rfl | rfl <;> omega : G.degree u₁ ≤ G.degree u₂)
    have := (by rcases hu1_mem with rfl | rfl | rfl <;> omega : G.degree u₂ ≤ G.degree u₁)
    omega
  have hw_eq : G.degree w₁ = G.degree w₂ := by
    have := (by rcases hw2_mem with rfl | rfl | rfl <;> omega : G.degree w₂ ≤ G.degree w₁)
    have := (by rcases hw1_mem with rfl | rfl | rfl <;> omega : G.degree w₁ ≤ G.degree w₂)
    omega
  have hv_eq : G.degree v₁ = G.degree v₂ := by
    rcases hv2_mem with h | h | h
    · rw [h] at hlt2_uv; omega
    · rw [h]
    · rw [h] at hlt2_vw; omega
  rw [hdu₁, hdu₂] at hu_eq; rw [hdv₁, hdv₂] at hv_eq; rw [hdw₁, hdw₂] at hw_eq
  have hl_eq : l₁ = l₂ := by
    calc
      l₁ = l₁ * Nat.gcd (Nat.gcd a₁ b₁) c₁ := by rw [hgcd₁, Nat.mul_one]
      _ = Nat.gcd (Nat.gcd (l₁ * a₁) (l₁ * b₁)) (l₁ * c₁) := by
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = Nat.gcd (Nat.gcd (l₂ * a₂) (l₂ * b₂)) (l₂ * c₂) := by rw [hu_eq, hv_eq, hw_eq]
      _ = l₂ * Nat.gcd (Nat.gcd a₂ b₂) c₂ := by rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = l₂ := by rw [hgcd₂, Nat.mul_one]
  subst hl_eq
  exact ⟨Nat.eq_of_mul_eq_mul_left hl₁ hu_eq, Nat.eq_of_mul_eq_mul_left hl₁ hv_eq,
    Nat.eq_of_mul_eq_mul_left hl₁ hw_eq⟩

/-- Theorem 4.8 (`\label{T-PHJG3}`, `Paper-3-Revised.tex:436-438`): for any finite simple graph `G`
and any finset `T` of distinct primitive Pythagorean triples covering all Pythagorean holes of
`G`, the Pythagorean hole number equals the sum of the typed counts `∑ t ∈ T, h^p_t(G)`. -/
theorem pythagoreanHoleNumber_eq_sum_primitive {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, IsPrimitivePythagoreanTriple t.1 t.2.1 t.2.2)
    (hcover : ∀ s ∈ pythagoreanHoleFinset G, ∃ t ∈ T, IsPythagoreanHoleOfType G t.1 t.2.1 t.2.2 s) :
    pythagoreanHoleNumber G = ∑ t ∈ T, pythagoreanHoleNumberOfType G t.1 t.2.1 t.2.2 := by
  rw [pythagoreanHoleNumber_def]
  have hunion : pythagoreanHoleFinset G =
      T.biUnion (fun t ↦ pythagoreanHoleFinsetOfType G t.1 t.2.1 t.2.2) := by
    ext s; rw [Finset.mem_biUnion]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨t, htT, htype⟩ := hcover s hs
      have ha : 0 < t.1 := ((isOrderedPythagoreanTriple_iff t.1 t.2.1 t.2.2).mp
        ((isPrimitivePythagoreanTriple_iff t.1 t.2.1 t.2.2).mp (hT t htT)).1).1
      exact ⟨t, htT, (mem_pythagoreanHoleFinsetOfType_iff G ha).mpr htype⟩
    · rintro ⟨t, htT, hs⟩
      have ht_ord := ((isPrimitivePythagoreanTriple_iff t.1 t.2.1 t.2.2).mp (hT t htT)).1
      have ha : 0 < t.1 := ((isOrderedPythagoreanTriple_iff t.1 t.2.1 t.2.2).mp ht_ord).1
      rw [mem_pythagoreanHoleFinset_iff]
      exact ((mem_pythagoreanHoleFinsetOfType_iff G ha).mp hs).isPythagoreanHole ht_ord
  have hdisj : (T : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint
      (fun t ↦ pythagoreanHoleFinsetOfType G t.1 t.2.1 t.2.2) := by
    intro t₁ ht₁ t₂ ht₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s hs₁ hs₂
    have ha₁ := ((isOrderedPythagoreanTriple_iff t₁.1 t₁.2.1 t₁.2.2).mp
      ((isPrimitivePythagoreanTriple_iff t₁.1 t₁.2.1 t₁.2.2).mp (hT t₁ ht₁)).1).1
    have ha₂ := ((isOrderedPythagoreanTriple_iff t₂.1 t₂.2.1 t₂.2.2).mp
      ((isPrimitivePythagoreanTriple_iff t₂.1 t₂.2.1 t₂.2.2).mp (hT t₂ ht₂)).1).1
    rw [mem_pythagoreanHoleFinsetOfType_iff G ha₁, isPythagoreanHoleOfType_iff] at hs₁
    rw [mem_pythagoreanHoleFinsetOfType_iff G ha₂, isPythagoreanHoleOfType_iff] at hs₂
    rcases hs₁ with ⟨_, l₁, hl₁, u₁, v₁, w₁, hset₁, hdu₁, hdv₁, hdw₁⟩
    rcases hs₂ with ⟨_, l₂, hl₂, u₂, v₂, w₂, hset₂, hdu₂, hdv₂, hdw₂⟩
    obtain ⟨ha_eq, hb_eq, hc_eq⟩ := triple_components_eq_of_degrees G
      (hT t₁ ht₁) (hT t₂ ht₂) hl₁ hl₂ hset₁ hset₂ hdu₁ hdv₁ hdw₁ hdu₂ hdv₂ hdw₂
    exact hne (Prod.ext ha_eq (Prod.ext hb_eq hc_eq))
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun t _ ↦ (pythagoreanHoleNumberOfType_def G t.1 t.2.1 t.2.2).symm)

/-- In `J*_{c + d^+(v_c)}(1)` (`1 ≤ c`), every vertex has degree at most `c`. -/
theorem degree_jacoGraph_le_of_eq_add_outDegree {c : ℕ} (hc : 1 ≤ c)
    (v : Fin (c + jacoOutDegree c)) :
    (jacoGraph (c + jacoOutDegree c)).degree v ≤ c := by
  by_cases hv : v.1 + 1 ≤ c
  · exact le_trans (degree_jacoGraph_le_succ_val (c + jacoOutDegree c) v) hv
  · have hreach_c : 2 * c - jacoInDegree c = c + jacoOutDegree c := jacoReach_eq_add_outDegree c
    have hc_lt : c - 1 < c + jacoOutDegree c := by have := jacoOutDegree_pos hc; omega
    have hsub : (⟨c - 1, hc_lt⟩ : Fin (c + jacoOutDegree c)).1 + 1 = c := by dsimp; omega
    have htail := degree_jacoGraph_antitone_tail (n := c + jacoOutDegree c)
      (u := ⟨c - 1, hc_lt⟩) (v := v) (Fin.le_def.mpr (by dsimp; omega)) (by rw [hsub]; omega)
    have hdeg_c : (jacoGraph (c + jacoOutDegree c)).degree ⟨c - 1, hc_lt⟩ = c := by
      have := degree_jacoGraph_eq_self (n := c + jacoOutDegree c) (v := ⟨c - 1, hc_lt⟩)
        (by rw [hsub]; omega)
      dsimp at this; omega
    exact le_trans htail (le_of_eq hdeg_c)

/-- Specialization of Theorem 4.8 to `J*_{c + d^+(v_c)}(1)`: since every vertex of
`J*_{c + d^+(v_c)}(1)` has degree at most `c`, any finset `T` of primitive Pythagorean triples
containing every primitive Pythagorean triple with hypotenuse at most `c` decomposes
`h^p(J*_{c + d^+(v_c)}(1))` as `∑ t ∈ T, h^p_t(J*_{c + d^+(v_c)}(1))`. -/
theorem pythagoreanHoleNumber_jacoGraph_eq_sum_primitive {c : ℕ} (hc : 1 ≤ c)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, IsPrimitivePythagoreanTriple t.1 t.2.1 t.2.2)
    (hmax : ∀ a b c₀, IsPrimitivePythagoreanTriple a b c₀ → c₀ ≤ c → (a, b, c₀) ∈ T) :
    pythagoreanHoleNumber (jacoGraph (c + jacoOutDegree c)) =
      ∑ t ∈ T, pythagoreanHoleNumberOfType (jacoGraph (c + jacoOutDegree c)) t.1 t.2.1 t.2.2 := by
  refine pythagoreanHoleNumber_eq_sum_primitive (jacoGraph (c + jacoOutDegree c)) T hT ?_
  intro s hs; rw [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff] at hs
  rcases hs with ⟨hcl, u, v, w, hset, hord⟩
  set du := (jacoGraph (c + jacoOutDegree c)).degree u
  set dv := (jacoGraph (c + jacoOutDegree c)).degree v
  set dw := (jacoGraph (c + jacoOutDegree c)).degree w
  set g := Nat.gcd (Nat.gcd du dv) dw with hg
  rcases (isOrderedPythagoreanTriple_iff du dv dw).mp hord with ⟨hdu_pos, hdu_dv, hdv_dw, hpyth⟩
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left dw (Nat.gcd_pos_of_pos_left dv hdu_pos)
  rcases Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd du dv) dw) (Nat.gcd_dvd_left du dv) with
    ⟨a₀, ha₀⟩
  rcases Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd du dv) dw) (Nat.gcd_dvd_right du dv) with
    ⟨b₀, hb₀⟩
  rcases Nat.gcd_dvd_right (Nat.gcd du dv) dw with ⟨c₀, hc₀⟩
  rw [← hg] at ha₀ hb₀ hc₀
  have hprim : IsPrimitivePythagoreanTriple a₀ b₀ c₀ := by
    rw [isPrimitivePythagoreanTriple_iff, isOrderedPythagoreanTriple_iff]
    refine ⟨⟨?_, Nat.lt_of_mul_lt_mul_left (by omega : g * a₀ < g * b₀),
      Nat.lt_of_mul_lt_mul_left (by omega : g * b₀ < g * c₀), ?_⟩, ?_⟩
    · by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at ha₀; omega
    · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos)
      calc g * g * (a₀ ^ 2 + b₀ ^ 2) = (g * a₀) ^ 2 + (g * b₀) ^ 2 := by ring
        _ = du ^ 2 + dv ^ 2 := by rw [ha₀, hb₀]
        _ = dw ^ 2 := hpyth
        _ = (g * c₀) ^ 2 := by rw [hc₀]
        _ = g * g * c₀ ^ 2 := by ring
    · apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * Nat.gcd (Nat.gcd a₀ b₀) c₀ =
            Nat.gcd (Nat.gcd (g * a₀) (g * b₀)) (g * c₀) := by
              rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd du dv) dw := by rw [ha₀, hb₀, hc₀]
        _ = g * 1 := by rw [← hg]; ring
  have hc₀_le : c₀ ≤ c := by
    have := degree_jacoGraph_le_of_eq_add_outDegree hc w
    have := Nat.le_mul_of_pos_left c₀ hg_pos; dsimp [dw] at hc₀; omega
  exact ⟨(a₀, b₀, c₀), hmax a₀ b₀ c₀ hprim hc₀_le,
    (isPythagoreanHoleOfType_iff _ _ _ _ _).mpr ⟨hcl, g, hg_pos, u, v, w, hset, ha₀, hb₀, hc₀⟩⟩

/-- Corollary 4.9 (`Paper-3-Revised.tex:445-447`): under the exact reachability conditions up to
`q = ⌊n / (c + d^+(v_c))⌋`, the number of central Pythagorean holes of ordered type `(a, b, c)`
in `J*_n(1)` equals `⌊n / (c + d^+(v_c))⌋`. -/
theorem centralPythagoreanHoleNumberOfType_eq_div {n a b c : ℕ}
    (ht : IsOrderedPythagoreanTriple a b c)
    (hreach : ∀ l ∈ Finset.Icc 1 (n / (c + jacoOutDegree c)),
      l * c + jacoOutDegree (l * c) ≤ n ∧ l * c ≤ l * a + jacoOutDegree (l * a))
    (hstop : n < (n / (c + jacoOutDegree c) + 1) * c +
      jacoOutDegree ((n / (c + jacoOutDegree c) + 1) * c)) :
    centralPythagoreanHoleNumberOfType n a b c = n / (c + jacoOutDegree c) := by
  have hc_pos : 1 ≤ c := by have := (isOrderedPythagoreanTriple_iff a b c).mp ht; omega
  rw [centralPythagoreanHoleNumberOfType_eq_card_scales ht]
  set q := n / (c + jacoOutDegree c) with hq
  set B := (q + 1) * c + jacoOutDegree ((q + 1) * c)
  change n < B at hstop
  have hfilt :
      (Finset.Icc 1 n).filter (fun l ↦
        l * c + jacoOutDegree (l * c) ≤ n ∧
          l * c ≤ l * a + jacoOutDegree (l * a)) = Finset.Icc 1 q := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hl1, _⟩, hlc_n, _⟩
      refine ⟨hl1, ?_⟩; change l ≤ q; by_contra hgt
      have hge : q + 1 ≤ l := Nat.not_le.mp hgt
      have hmono : B ≤ l * c + jacoOutDegree (l * c) := by
        dsimp [B]; rw [← jacoReach_eq_add_outDegree, ← jacoReach_eq_add_outDegree]
        exact jacoReach_mono (Nat.mul_pos (Nat.succ_pos q) hc_pos)
          (Nat.mul_le_mul_right c hge)
      omega
    · rintro ⟨hl1, hlq⟩
      obtain ⟨hlc_n, hreach_ac⟩ := hreach l (Finset.mem_Icc.mpr ⟨hl1, hlq⟩)
      have hl_le_n : l ≤ n := by have : l ≤ l * c := Nat.le_mul_of_pos_right l hc_pos; omega
      exact ⟨⟨hl1, hl_le_n⟩, hlc_n, hreach_ac⟩
  rw [hfilt, Nat.card_Icc]; simp

end

end Papers.arxiv_1504_07714
