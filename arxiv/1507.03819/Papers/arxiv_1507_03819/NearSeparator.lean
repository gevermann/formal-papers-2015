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

public import Papers.arxiv_1507_03819.ExpanderHalver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Near-Separator Built from Overlapping Expander ε-Halvers

This module builds `nearSeparatorNet r f` on `2 * r` wires splitting off `f` extreme elements on
each end via one full `ε`-halver on `2 * r` wires followed by `⌈r / f⌉ - 1` overlapping `2 * f`-wire
`ε`-halvers on the left half and symmetrically on the right half. It proves the four quantitative
near-separator bounds used in Seiferas's `O(\log N)`-depth sorting network (`SeiferasSort.lean`).
-/

public section

namespace Papers.arxiv_1507_03819

open Finset

/-! ## Peel embeddings and networks -/

/-- Embedding of `Fin (2 * f)` into `Fin (2 * r)` mapping left half to `0 .. f - 1` and right half
to `start .. start + f - 1` (requires `f ≤ start` and `start + f ≤ r`). -/
def leftPeelEmbed {r f : ℕ} (start : ℕ) (_hs1 : f ≤ start) (hs2 : start + f ≤ r) :
    Fin (2 * f) → Fin (2 * r) :=
  fun i => if _h : i.1 < f then ⟨i.1, by omega⟩ else ⟨start + (i.1 - f), by omega⟩

theorem leftPeelEmbed_injective {r f : ℕ} (start : ℕ) (hs1 : f ≤ start) (hs2 : start + f ≤ r) :
    Function.Injective (leftPeelEmbed start hs1 hs2) := by
  intro a b hab
  simp only [leftPeelEmbed] at hab
  split_ifs at hab with ha hb hb
  · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext this
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)

/-- Embedding of `Fin (2 * f)` into `Fin (2 * r)` mapping left half to `start .. start + f - 1`
and right half to `2 * r - f .. 2 * r - 1` (requires `r ≤ start` and `start + f ≤ 2 * r - f`). -/
def rightPeelEmbed {r f : ℕ} (start : ℕ) (_hs1 : r ≤ start) (hs2 : start + f ≤ 2 * r - f) :
    Fin (2 * f) → Fin (2 * r) :=
  fun i => if _h : i.1 < f then ⟨start + i.1, by omega⟩ else ⟨2 * r - f + (i.1 - f), by omega⟩

theorem rightPeelEmbed_injective {r f : ℕ} (start : ℕ) (hs1 : r ≤ start)
    (hs2 : start + f ≤ 2 * r - f) : Function.Injective (rightPeelEmbed start hs1 hs2) := by
  intro a b hab
  simp only [rightPeelEmbed] at hab
  split_ifs at hab with ha hb hb
  · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)

private def leftPeelStart (r f idx : ℕ) : ℕ :=
  if (idx + 2) * f ≤ r then (idx + 1) * f else r - f

private theorem leftPeelStart_ge {r f : ℕ} (h2f : 2 * f ≤ r) (idx : ℕ) :
    f ≤ leftPeelStart r f idx := by
  unfold leftPeelStart
  split_ifs
  · exact Nat.le_mul_of_pos_left f (by omega)
  · omega

private theorem leftPeelStart_le {r f : ℕ} (h2f : 2 * f ≤ r) (idx : ℕ) :
    leftPeelStart r f idx + f ≤ r := by
  unfold leftPeelStart
  split_ifs with h
  · have : (idx + 1) * f + f = (idx + 2) * f := by ring
    omega
  · omega

private def rightPeelStart (r f idx : ℕ) : ℕ :=
  if r + (idx + 2) * f ≤ 2 * r then 2 * r - (idx + 2) * f else r

private theorem rightPeelStart_ge {r f : ℕ} (idx : ℕ) :
    r ≤ rightPeelStart r f idx := by
  unfold rightPeelStart
  split_ifs with h
  · omega
  · exact le_rfl

private theorem rightPeelStart_le {r f : ℕ} (h2f : 2 * f ≤ r) (idx : ℕ) :
    rightPeelStart r f idx + f ≤ 2 * r - f := by
  unfold rightPeelStart
  split_ifs with h
  · have : 2 * f ≤ (idx + 2) * f := Nat.mul_le_mul_right f (by omega)
    omega
  · omega

/-- Single overlapping left-peel step `idx`. -/
noncomputable def leftPeelStep {r f : ℕ} (h2f : 2 * f ≤ r) (idx : ℕ) : ComparatorNet (2 * r) :=
  embedNet
    (leftPeelEmbed (leftPeelStart r f idx) (leftPeelStart_ge h2f idx) (leftPeelStart_le h2f idx))
    (epsHalverNet f)

/-- Single overlapping right-peel step `idx`. -/
noncomputable def rightPeelStep {r f : ℕ} (h2f : 2 * f ≤ r) (idx : ℕ) : ComparatorNet (2 * r) :=
  embedNet
    (rightPeelEmbed (rightPeelStart r f idx) (rightPeelStart_ge idx) (rightPeelStart_le h2f idx))
    (epsHalverNet f)

/-- Peeling network on the left half `0 .. r - 1` of `2 * r` wires. -/
noncomputable def leftPeelNet {r f : ℕ} (h2f : 2 * f ≤ r) : ComparatorNet (2 * r) :=
  (List.range ((r + f - 1) / f - 1)).flatMap (leftPeelStep h2f)

/-- Peeling network on the right half `r .. 2 * r - 1` of `2 * r` wires. -/
noncomputable def rightPeelNet {r f : ℕ} (h2f : 2 * f ≤ r) : ComparatorNet (2 * r) :=
  (List.range ((r + f - 1) / f - 1)).flatMap (rightPeelStep h2f)

/-- Full near-separator network on `2 * r` wires splitting off `f` elements on each side. When
`f = 0` or `2 * f > r`, it simply applies `epsHalverNet r`. -/
noncomputable def nearSeparatorNet (r f : ℕ) : ComparatorNet (2 * r) :=
  if h : 0 < f ∧ 2 * f ≤ r then
    epsHalverNet r ++ leftPeelNet h.2 ++ rightPeelNet h.2
  else
    epsHalverNet r

theorem nearSeparatorNet_valid (r f : ℕ) : NetValid (nearSeparatorNet r f) := by
  unfold nearSeparatorNet
  split_ifs with h
  · rw [netValid_iff]
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl1 | hl2) | hl3
    · exact (netValid_iff _).mp (epsHalverNet_valid r) l hl1
    · rw [leftPeelNet, List.mem_flatMap] at hl2
      obtain ⟨idx, _, hmem⟩ := hl2
      exact (netValid_iff _).mp
        (embedNet_valid (leftPeelEmbed_injective _ _ _) (epsHalverNet_valid f)) l hmem
    · rw [rightPeelNet, List.mem_flatMap] at hl3
      obtain ⟨idx, _, hmem⟩ := hl3
      exact (netValid_iff _).mp
        (embedNet_valid (rightPeelEmbed_injective _ _ _) (epsHalverNet_valid f)) l hmem
  · exact epsHalverNet_valid r

theorem nearSeparatorNet_length_le (r f : ℕ) :
    (nearSeparatorNet r f).length ≤
      (if 0 < f ∧ 2 * f ≤ r then 1 + 2 * ((r + f - 1) / f) else 1) * halverDepth := by
  unfold nearSeparatorNet
  split_ifs with h
  · simp only [List.length_append, epsHalverNet_length, leftPeelNet, rightPeelNet,
      leftPeelStep, rightPeelStep, List.length_flatMap, embedNet_length, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
    have hq : ((r + f - 1) / f - 1) ≤ (r + f - 1) / f := Nat.sub_le _ _
    have hmul : ((r + f - 1) / f - 1) * halverDepth ≤ ((r + f - 1) / f) * halverDepth :=
      Nat.mul_le_mul_right halverDepth hq
    linarith
  · simp [epsHalverNet_length]

/-! ## Disjointness and halving lemmas for left/right peeling -/

private theorem applyNet_leftPeelNet_ge {r f : ℕ} (h2f : 2 * f ≤ r)
    {α : Type*} [LinearOrder α] (x : Fin (2 * r) → α) {k : Fin (2 * r)} (hk : r ≤ k.1) :
    applyNet (leftPeelNet h2f) x k = x k := by
  unfold leftPeelNet
  suffices ∀ (ls : List ℕ) (y : Fin (2 * r) → α),
      applyNet (ls.flatMap (leftPeelStep h2f)) y k = y k from this _ x
  intro ls
  induction ls with
  | nil => intro y; rw [List.flatMap_nil, applyNet_nil]
  | cons idx idxs ih =>
    intro y
    rw [List.flatMap_cons, applyNet_append, ih, leftPeelStep, applyNet_embedNet_notMem]
    intro i
    simp only [leftPeelEmbed, ne_eq, Fin.ext_iff]
    have hle := leftPeelStart_le h2f idx
    split_ifs <;> dsimp <;> omega

private theorem applyNet_rightPeelNet_lt {r f : ℕ} (h2f : 2 * f ≤ r)
    {α : Type*} [LinearOrder α] (x : Fin (2 * r) → α) {k : Fin (2 * r)} (hk : k.1 < r) :
    applyNet (rightPeelNet h2f) x k = x k := by
  unfold rightPeelNet
  suffices ∀ (ls : List ℕ) (y : Fin (2 * r) → α),
      applyNet (ls.flatMap (rightPeelStep h2f)) y k = y k from this _ x
  intro ls
  induction ls with
  | nil => intro y; rw [List.flatMap_nil, applyNet_nil]
  | cons idx idxs ih =>
    intro y
    rw [List.flatMap_cons, applyNet_append, ih, rightPeelStep, applyNet_embedNet_notMem]
    intro i
    simp only [rightPeelEmbed, ne_eq, Fin.ext_iff]
    have hge := rightPeelStart_ge (r := r) (f := f) idx
    split_ifs <;> dsimp <;> omega

private theorem card_split_r {r : ℕ} (z : Fin (2 * r) → Bool) (b : Bool) :
    #{i : Fin (2 * r) | z i = b} =
      #{i : Fin (2 * r) | i.1 < r ∧ z i = b} + #{i : Fin (2 * r) | r ≤ i.1 ∧ z i = b} := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.1 < r
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega

private theorem leftPeelNet_false_bound {r f : ℕ} (hf : 0 < f) (h2f : 2 * f ≤ r)
    (x : Fin (2 * r) → Bool) {k : ℕ} (hk : #{i : Fin (2 * r) | i.1 < r ∧ x i = false} ≤ k)
    (hkf : k ≤ f) :
    (#{i : Fin (2 * r) | f ≤ i.1 ∧ i.1 < r ∧ applyNet (leftPeelNet h2f) x i = false} : ℝ) ≤
      (((r + f - 1) / f - 1 : ℕ) : ℝ) * (1 / 10 ^ 8 : ℝ) * k := by
  classical
  set q := (r + f - 1) / f
  have hqr : r ≤ q * f := by
    have h1 : q * f + (r + f - 1) % f = r + f - 1 := by
      have := Nat.div_add_mod (r + f - 1) f; rwa [mul_comm] at this
    have h2 : (r + f - 1) % f < f := Nat.mod_lt (r + f - 1) hf
    omega
  have hstep_pres_count : ∀ (idx : ℕ) (y : Fin (2 * r) → Bool),
      #{i : Fin (2 * r) | i.1 < r ∧ applyNet (leftPeelStep h2f idx) y i = false} =
        #{i : Fin (2 * r) | i.1 < r ∧ y i = false} := by
    intro idx y
    have htot := applyNet_card_eq (leftPeelStep h2f idx) y (· = false)
    have hge : #{i : Fin (2 * r) | r ≤ i.1 ∧ applyNet (leftPeelStep h2f idx) y i = false} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y i = false} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hi => ?_
      rw [leftPeelStep, applyNet_embedNet_notMem]
      intro j; simp only [leftPeelEmbed, ne_eq, Fin.ext_iff]
      have hle := leftPeelStart_le h2f idx
      split_ifs <;> dsimp <;> omega
    have h1 := card_split_r (applyNet (leftPeelStep h2f idx) y) false
    have h2 := card_split_r y false
    omega
  have hstep_mono_ge_f : ∀ (idx : ℕ) (y : Fin (2 * r) → Bool) (i : Fin (2 * r)),
      f ≤ i.1 → y i ≤ applyNet (leftPeelStep h2f idx) y i := by
    intro idx y i hi
    set ι := leftPeelEmbed (leftPeelStart r f idx)
      (leftPeelStart_ge h2f idx) (leftPeelStart_le h2f idx)
    by_cases hmem : ∃ j : Fin (2 * f), ι j = i
    · obtain ⟨j, rfl⟩ := hmem
      rw [leftPeelStep, applyNet_embedNet_mem (leftPeelEmbed_injective _ _ _)]
      have hjge : f ≤ j.1 := by
        by_contra hlt; push Not at hlt
        simp only [ι, leftPeelEmbed, hlt, ↓reduceDIte] at hi
        omega
      have hR := (applyNet_bipartite_mono (epsHalverNet_bipartite f) (y ∘ ι)).2
        ⟨j.1 - f, by omega⟩
      have hj_eq : (⟨f + (j.1 - f), by omega⟩ : Fin (2 * f)) = j := Fin.ext (by dsimp; omega)
      rw [hj_eq] at hR
      exact hR
    · push Not at hmem
      rw [leftPeelStep, applyNet_embedNet_notMem _ _ _ hmem]
  have hprefix : ∀ (m : ℕ), m ≤ q - 1 →
      #{i : Fin (2 * r) |
          i.1 < r ∧ applyNet ((List.range m).flatMap (leftPeelStep h2f)) x i = false} ≤ k ∧
      (#{i : Fin (2 * r) |
          (∃ idx < m, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
          applyNet ((List.range m).flatMap (leftPeelStep h2f)) x i = false} : ℝ) ≤
        (m : ℝ) * (1 / 10 ^ 8 : ℝ) * k := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil]
      refine ⟨by simpa [applyNet_nil] using hk, ?_⟩
      simp only [Nat.not_lt_zero, false_and, exists_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_mul, le_refl]
    | succ m ihm =>
      intro hm
      obtain ⟨ih_cnt, ih_bound⟩ := ihm (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, applyNet_append]
      set y := applyNet ((List.range m).flatMap (leftPeelStep h2f)) x
      refine ⟨by rw [hstep_pres_count]; exact ih_cnt, ?_⟩
      set z := applyNet (leftPeelStep h2f m) y
      have hsub : (Finset.univ.filter fun i : Fin (2 * r) =>
            (∃ idx < m + 1, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
            z i = false) ⊆
          (Finset.univ.filter fun i : Fin (2 * r) =>
            (∃ idx < m, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
            y i = false) ∪
          (Finset.univ.filter fun i : Fin (2 * r) =>
            leftPeelStart r f m ≤ i.1 ∧ i.1 < leftPeelStart r f m + f ∧ z i = false) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨⟨idx, hidx, hlo, hhi⟩, hzi⟩ := hi
        by_cases hidxm : idx = m
        · subst hidxm; exact Or.inr ⟨hlo, hhi, hzi⟩
        · refine Or.inl ⟨⟨idx, by omega, hlo, hhi⟩, ?_⟩
          have hge_f : f ≤ i.1 := (leftPeelStart_ge h2f idx).trans hlo
          have hle : y i ≤ z i := hstep_mono_ge_f m y i hge_f
          rw [hzi] at hle
          cases hy : y i with
          | false => rfl
          | true => rw [hy] at hle; exact absurd hle (by decide)
      have hcard_union : (#{i : Fin (2 * r) |
            (∃ idx < m + 1, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
            z i = false} : ℝ) ≤
          (#{i : Fin (2 * r) |
            (∃ idx < m, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
            y i = false} : ℝ) +
          (#{i : Fin (2 * r) |
            leftPeelStart r f m ≤ i.1 ∧ i.1 < leftPeelStart r f m + f ∧ z i = false} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      set ι := leftPeelEmbed (leftPeelStart r f m)
        (leftPeelStart_ge h2f m) (leftPeelStart_le h2f m)
      have hι_inj := leftPeelEmbed_injective (leftPeelStart r f m)
        (leftPeelStart_ge h2f m) (leftPeelStart_le h2f m)
      have hblock_in : #{j : Fin (2 * f) | (y ∘ ι) j = false} ≤ k := by
        have hle_cnt : #{j : Fin (2 * f) | (y ∘ ι) j = false} ≤
            #{i : Fin (2 * r) | i.1 < r ∧ y i = false} := by
          refine Finset.card_le_card_of_injOn ι (fun j hj => ?_) (fun a _ b _ h => hι_inj h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply] at hj ⊢
          refine ⟨?_, hj⟩
          have hle := leftPeelStart_le h2f m
          simp only [ι, leftPeelEmbed]; split_ifs <;> dsimp <;> omega
        exact hle_cnt.trans ih_cnt
      have hhalve := epsHalverNet_halves_false (y ∘ ι) (hblock_in.trans hkf)
      have hblock_eq :
          #{i : Fin (2 * r) |
            leftPeelStart r f m ≤ i.1 ∧ i.1 < leftPeelStart r f m + f ∧ z i = false} =
          #{j : Fin f | applyNet (epsHalverNet f) (y ∘ ι) ⟨f + j.1, by omega⟩ = false} := by
        refine Finset.card_bij (fun i hi => ⟨i.1 - leftPeelStart r f m, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hnotlt : ¬f + (i.1 - leftPeelStart r f m) < f := by omega
          have hι_val : ι ⟨f + (i.1 - leftPeelStart r f m), by omega⟩ = i := by
            simp only [ι, leftPeelEmbed, hnotlt, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          dsimp only [ι] at hι_val
          rw [← applyNet_embedNet_mem hι_inj (epsHalverNet f) y, hι_val]
          exact hi.2.2
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val hab; dsimp at this
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle := leftPeelStart_le h2f m
          refine ⟨⟨leftPeelStart r f m + j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, ?_⟩
          have hnotlt : ¬f + j.1 < f := by omega
          have hι_val : ι ⟨f + j.1, by omega⟩ = ⟨leftPeelStart r f m + j.1, by omega⟩ := by
            simp only [ι, leftPeelEmbed, hnotlt, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          change applyNet (embedNet ι (epsHalverNet f)) y ⟨leftPeelStart r f m + j.1, by omega⟩ =
            false
          rw [← hι_val, applyNet_embedNet_mem hι_inj (epsHalverNet f) y]
          exact hj
      have hblock_le : (#{i : Fin (2 * r) |
            leftPeelStart r f m ≤ i.1 ∧ i.1 < leftPeelStart r f m + f ∧ z i = false} : ℝ) ≤
          (1 / 10 ^ 8 : ℝ) * k := by
        rw [hblock_eq]
        refine hhalve.trans ?_
        have : (#{j : Fin (2 * f) | (y ∘ ι) j = false} : ℝ) ≤ k := by exact_mod_cast hblock_in
        nlinarith
      push_cast
      linarith
  obtain ⟨_, hmain⟩ := hprefix (q - 1) le_rfl
  rw [leftPeelNet]
  have hcover : (Finset.univ.filter fun i : Fin (2 * r) =>
        f ≤ i.1 ∧ i.1 < r ∧
        applyNet ((List.range (q - 1)).flatMap (leftPeelStep h2f)) x i = false) ⊆
      (Finset.univ.filter fun i : Fin (2 * r) =>
        (∃ idx < q - 1, leftPeelStart r f idx ≤ i.1 ∧ i.1 < leftPeelStart r f idx + f) ∧
        applyNet ((List.range (q - 1)).flatMap (leftPeelStep h2f)) x i = false) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, hi.2.2⟩
    by_cases hlast : r - f ≤ i.1
    · have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hf).mpr (by omega)
      refine ⟨q - 2, by omega, ?_⟩
      unfold leftPeelStart
      split_ifs with hif
      · have hmul : (q - 2 + 2) * f = q * f := by congr 1; omega
        rw [hmul] at hif
        have hqeq : q * f = r := by omega
        have h1 : (q - 2 + 1) * f + f = q * f := by
          calc (q - 2 + 1) * f + f = (q - 2 + 2) * f := by ring
            _ = q * f := hmul
        omega
      · omega
    · push Not at hlast
      let idx := i.1 / f - 1
      have hdiv_ge : 1 ≤ i.1 / f := (Nat.le_div_iff_mul_le hf).mpr (by omega)
      have hmod := Nat.div_add_mod i.1 f
      have hmod_lt := Nat.mod_lt i.1 hf
      have hidx_mul : (idx + 2) * f ≤ r := by
        have h1 : (idx + 1) * f ≤ i.1 := by
          have : idx + 1 = i.1 / f := by omega
          rw [this, mul_comm]; omega
        have : (idx + 2) * f = (idx + 1) * f + f := by ring
        omega
      have hidx_lt : idx < q - 1 := by
        have : (idx + 2) * f ≤ q * f := hidx_mul.trans hqr
        have : idx + 2 ≤ q := Nat.le_of_mul_le_mul_right this hf
        omega
      refine ⟨idx, hidx_lt, ?_⟩
      unfold leftPeelStart
      simp only [hidx_mul, ↓reduceIte]
      have : idx + 1 = i.1 / f := by omega
      rw [this, mul_comm]
      omega
  exact (by exact_mod_cast Finset.card_le_card hcover : (_ : ℝ) ≤ _).trans hmain

private theorem rightPeelNet_true_bound {r f : ℕ} (hf : 0 < f) (h2f : 2 * f ≤ r)
    (x : Fin (2 * r) → Bool) {k : ℕ} (hk : #{i : Fin (2 * r) | r ≤ i.1 ∧ x i = true} ≤ k)
    (hkf : k ≤ f) :
    (#{i : Fin (2 * r) | r ≤ i.1 ∧ i.1 < 2 * r - f ∧
        applyNet (rightPeelNet h2f) x i = true} : ℝ) ≤
      (((r + f - 1) / f - 1 : ℕ) : ℝ) * (1 / 10 ^ 8 : ℝ) * k := by
  classical
  set q := (r + f - 1) / f
  have hqr : r ≤ q * f := by
    have h1 : q * f + (r + f - 1) % f = r + f - 1 := by
      have := Nat.div_add_mod (r + f - 1) f; rwa [mul_comm] at this
    have h2 : (r + f - 1) % f < f := Nat.mod_lt (r + f - 1) hf
    omega
  have hstep_pres_count : ∀ (idx : ℕ) (y : Fin (2 * r) → Bool),
      #{i : Fin (2 * r) | r ≤ i.1 ∧ applyNet (rightPeelStep h2f idx) y i = true} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y i = true} := by
    intro idx y
    have htot := applyNet_card_eq (rightPeelStep h2f idx) y (· = true)
    have hlt : #{i : Fin (2 * r) | i.1 < r ∧ applyNet (rightPeelStep h2f idx) y i = true} =
        #{i : Fin (2 * r) | i.1 < r ∧ y i = true} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hi => ?_
      rw [rightPeelStep, applyNet_embedNet_notMem]
      intro j; simp only [rightPeelEmbed, ne_eq, Fin.ext_iff]
      have hge := rightPeelStart_ge (r := r) (f := f) idx
      split_ifs <;> dsimp <;> omega
    have h1 := card_split_r (applyNet (rightPeelStep h2f idx) y) true
    have h2 := card_split_r y true
    omega
  have hstep_mono_lt : ∀ (idx : ℕ) (y : Fin (2 * r) → Bool) (i : Fin (2 * r)),
      i.1 < 2 * r - f → applyNet (rightPeelStep h2f idx) y i ≤ y i := by
    intro idx y i hi
    set ι := rightPeelEmbed (rightPeelStart r f idx)
      (rightPeelStart_ge idx) (rightPeelStart_le h2f idx)
    by_cases hmem : ∃ j : Fin (2 * f), ι j = i
    · obtain ⟨j, rfl⟩ := hmem
      rw [rightPeelStep, applyNet_embedNet_mem (rightPeelEmbed_injective _ _ _)]
      have hjlt : j.1 < f := by
        by_contra hge; push Not at hge
        have hnotlt : ¬j.1 < f := not_lt.mpr hge
        simp only [ι, rightPeelEmbed, hnotlt, ↓reduceDIte] at hi
        omega
      exact (applyNet_bipartite_mono (epsHalverNet_bipartite f) (y ∘ ι)).1 ⟨j.1, hjlt⟩
    · push Not at hmem
      rw [rightPeelStep, applyNet_embedNet_notMem _ _ _ hmem]
  have hprefix : ∀ (m : ℕ), m ≤ q - 1 →
      #{i : Fin (2 * r) |
          r ≤ i.1 ∧ applyNet ((List.range m).flatMap (rightPeelStep h2f)) x i = true} ≤ k ∧
      (#{i : Fin (2 * r) |
          (∃ idx < m, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
          applyNet ((List.range m).flatMap (rightPeelStep h2f)) x i = true} : ℝ) ≤
        (m : ℝ) * (1 / 10 ^ 8 : ℝ) * k := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil]
      refine ⟨by simpa [applyNet_nil] using hk, ?_⟩
      simp only [Nat.not_lt_zero, false_and, exists_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_mul, le_refl]
    | succ m ihm =>
      intro hm
      obtain ⟨ih_cnt, ih_bound⟩ := ihm (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, applyNet_append]
      set y := applyNet ((List.range m).flatMap (rightPeelStep h2f)) x
      refine ⟨by rw [hstep_pres_count]; exact ih_cnt, ?_⟩
      set z := applyNet (rightPeelStep h2f m) y
      have hsub : (Finset.univ.filter fun i : Fin (2 * r) =>
            (∃ idx < m + 1, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
            z i = true) ⊆
          (Finset.univ.filter fun i : Fin (2 * r) =>
            (∃ idx < m, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
            y i = true) ∪
          (Finset.univ.filter fun i : Fin (2 * r) =>
            rightPeelStart r f m ≤ i.1 ∧ i.1 < rightPeelStart r f m + f ∧ z i = true) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨⟨idx, hidx, hlo, hhi⟩, hzi⟩ := hi
        by_cases hidxm : idx = m
        · subst hidxm; exact Or.inr ⟨hlo, hhi, hzi⟩
        · refine Or.inl ⟨⟨idx, by omega, hlo, hhi⟩, ?_⟩
          have hlt : i.1 < 2 * r - f := lt_of_lt_of_le hhi (rightPeelStart_le h2f idx)
          have hle : z i ≤ y i := hstep_mono_lt m y i hlt
          rw [hzi] at hle
          cases hy : y i with
          | true => rfl
          | false => rw [hy] at hle; exact absurd hle (by decide)
      have hcard_union : (#{i : Fin (2 * r) |
            (∃ idx < m + 1, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
            z i = true} : ℝ) ≤
          (#{i : Fin (2 * r) |
            (∃ idx < m, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
            y i = true} : ℝ) +
          (#{i : Fin (2 * r) |
            rightPeelStart r f m ≤ i.1 ∧ i.1 < rightPeelStart r f m + f ∧ z i = true} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      set ι := rightPeelEmbed (rightPeelStart r f m)
        (rightPeelStart_ge m) (rightPeelStart_le h2f m)
      have hι_inj := rightPeelEmbed_injective (rightPeelStart r f m)
        (rightPeelStart_ge m) (rightPeelStart_le h2f m)
      have hblock_in : #{j : Fin (2 * f) | (y ∘ ι) j = true} ≤ k := by
        have hle_cnt : #{j : Fin (2 * f) | (y ∘ ι) j = true} ≤
            #{i : Fin (2 * r) | r ≤ i.1 ∧ y i = true} := by
          refine Finset.card_le_card_of_injOn ι (fun j hj => ?_) (fun a _ b _ h => hι_inj h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply] at hj ⊢
          refine ⟨?_, hj⟩
          have hge := rightPeelStart_ge (r := r) (f := f) m
          simp only [ι, rightPeelEmbed]; split_ifs <;> dsimp <;> omega
        exact hle_cnt.trans ih_cnt
      have hhalve := epsHalverNet_halves_true (y ∘ ι) (hblock_in.trans hkf)
      have hblock_eq :
          #{i : Fin (2 * r) |
            rightPeelStart r f m ≤ i.1 ∧ i.1 < rightPeelStart r f m + f ∧ z i = true} =
          #{j : Fin f | applyNet (epsHalverNet f) (y ∘ ι) ⟨j.1, by omega⟩ = true} := by
        refine Finset.card_bij (fun i hi => ⟨i.1 - rightPeelStart r f m, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hltf : i.1 - rightPeelStart r f m < f := by omega
          have hι_val : ι ⟨i.1 - rightPeelStart r f m, by omega⟩ = i := by
            simp only [ι, rightPeelEmbed, hltf, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          dsimp only [ι] at hι_val
          rw [← applyNet_embedNet_mem hι_inj (epsHalverNet f) y, hι_val]
          exact hi.2.2
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val hab; dsimp at this
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle := rightPeelStart_le h2f m
          refine ⟨⟨rightPeelStart r f m + j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, ?_⟩
          have hι_val : ι ⟨j.1, by omega⟩ = ⟨rightPeelStart r f m + j.1, by omega⟩ := by
            simp only [ι, rightPeelEmbed, j.2, ↓reduceDIte]
          change applyNet (embedNet ι (epsHalverNet f)) y ⟨rightPeelStart r f m + j.1, by omega⟩ =
            true
          rw [← hι_val, applyNet_embedNet_mem hι_inj (epsHalverNet f) y]
          exact hj
      have hblock_le : (#{i : Fin (2 * r) |
            rightPeelStart r f m ≤ i.1 ∧ i.1 < rightPeelStart r f m + f ∧ z i = true} : ℝ) ≤
          (1 / 10 ^ 8 : ℝ) * k := by
        rw [hblock_eq]
        refine hhalve.trans ?_
        have : (#{j : Fin (2 * f) | (y ∘ ι) j = true} : ℝ) ≤ k := by exact_mod_cast hblock_in
        nlinarith
      push_cast
      linarith
  obtain ⟨_, hmain⟩ := hprefix (q - 1) le_rfl
  rw [rightPeelNet]
  have hcover : (Finset.univ.filter fun i : Fin (2 * r) =>
        r ≤ i.1 ∧ i.1 < 2 * r - f ∧
        applyNet ((List.range (q - 1)).flatMap (rightPeelStep h2f)) x i = true) ⊆
      (Finset.univ.filter fun i : Fin (2 * r) =>
        (∃ idx < q - 1, rightPeelStart r f idx ≤ i.1 ∧ i.1 < rightPeelStart r f idx + f) ∧
        applyNet ((List.range (q - 1)).flatMap (rightPeelStep h2f)) x i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, hi.2.2⟩
    by_cases hfirst : i.1 < r + f
    · have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hf).mpr (by omega)
      refine ⟨q - 2, by omega, ?_⟩
      unfold rightPeelStart
      split_ifs with hif
      · have hmul : (q - 2 + 2) * f = q * f := by congr 1; omega
        rw [hmul] at hif ⊢
        omega
      · omega
    · push Not at hfirst
      let d := 2 * r - 1 - i.1
      let idx := d / f - 1
      have hd_ge : f ≤ d := by omega
      have hdiv_ge : 1 ≤ d / f := (Nat.le_div_iff_mul_le hf).mpr (by omega)
      have hmod := Nat.div_add_mod d f
      have hmod_lt := Nat.mod_lt d hf
      have hidx_mul : r + (idx + 2) * f ≤ 2 * r := by
        have h1 : (idx + 1) * f ≤ d := by
          have : idx + 1 = d / f := by omega
          rw [this, mul_comm]; omega
        have : (idx + 2) * f = (idx + 1) * f + f := by ring
        omega
      have hidx_lt : idx < q - 1 := by
        have : (idx + 2) * f ≤ q * f := by omega
        have : idx + 2 ≤ q := Nat.le_of_mul_le_mul_right this hf
        omega
      refine ⟨idx, hidx_lt, ?_⟩
      unfold rightPeelStart
      simp only [hidx_mul, ↓reduceIte]
      have h1 : (idx + 1) * f = (d / f) * f := by congr 1; omega
      have h2 : (idx + 2) * f = (d / f) * f + f := by
        calc (idx + 2) * f = (idx + 1) * f + f := by ring
          _ = (d / f) * f + f := by rw [h1]
      rw [h2, mul_comm (d / f) f]
      omega
  exact (by exact_mod_cast Finset.card_le_card hcover : (_ : ℝ) ≤ _).trans hmain

/-! ## The four quantitative near-separator bounds -/

/-- **Near-Separator Bound 1 (left fringe captures small items)**: for `0 < f`, `2 * f ≤ r`, and
any `k ≤ f` `false`s in `0 .. 2 * r - 1`, at most `((r + f - 1) / f) * (1 / 10 ^ 8) * k` `false`s
end up outside the left fringe `0 .. f - 1`. -/
theorem nearSeparatorNet_leftFringe_false {r f : ℕ} (hf : 0 < f) (h2f : 2 * f ≤ r)
    (x : Fin (2 * r) → Bool) (hk : #{i : Fin (2 * r) | x i = false} ≤ f) :
    (#{i : Fin (2 * r) | f ≤ i.1 ∧ applyNet (nearSeparatorNet r f) x i = false} : ℝ) ≤
      (((r + f - 1) / f : ℕ) : ℝ) * (1 / 10 ^ 8 : ℝ) * #{i : Fin (2 * r) | x i = false} := by
  have hcond : 0 < f ∧ 2 * f ≤ r := ⟨hf, h2f⟩
  rw [nearSeparatorNet, dite_eq_left hcond, applyNet_append, applyNet_append]
  set k := #{i : Fin (2 * r) | x i = false}
  set y1 := applyNet (epsHalverNet r) x
  set y2 := applyNet (leftPeelNet h2f) y1
  set y3 := applyNet (rightPeelNet h2f) y2
  have h1 := epsHalverNet_halves_false x (hk.trans (by omega))
  have hy1_le : #{i : Fin (2 * r) | i.1 < r ∧ y1 i = false} ≤ k := by
    have htot1 : #{i : Fin (2 * r) | y1 i = false} = k :=
      applyNet_card_eq (epsHalverNet r) x (· = false)
    rw [← htot1]
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have h2 := leftPeelNet_false_bound hf h2f y1 hy1_le hk
  have hsplit : #{i : Fin (2 * r) | f ≤ i.1 ∧ y3 i = false} =
      #{i : Fin (2 * r) | f ≤ i.1 ∧ i.1 < r ∧ y3 i = false} +
      #{i : Fin (2 * r) | r ≤ i.1 ∧ y3 i = false} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hfi, hy⟩
        by_cases h : i.1 < r
        · exact Or.inl ⟨hfi, h, hy⟩
        · exact Or.inr ⟨le_of_not_gt h, hy⟩
      · rintro (⟨hfi, _, hy⟩ | ⟨hri, hy⟩)
        · exact ⟨hfi, hy⟩
        · exact ⟨by omega, hy⟩
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hleft_eq : #{i : Fin (2 * r) | f ≤ i.1 ∧ i.1 < r ∧ y3 i = false} =
      #{i : Fin (2 * r) | f ≤ i.1 ∧ i.1 < r ∧ y2 i = false} := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => and_congr_right fun hi => by
      rw [show y3 i = y2 i from applyNet_rightPeelNet_lt h2f y2 hi]
  have hright_eq : #{i : Fin (2 * r) | r ≤ i.1 ∧ y3 i = false} =
      #{j : Fin r | y1 ⟨r + j.1, by omega⟩ = false} := by
    have htot3 : #{i : Fin (2 * r) | y3 i = false} = #{i : Fin (2 * r) | y2 i = false} :=
      applyNet_card_eq (rightPeelNet h2f) y2 (· = false)
    have hlt3 : #{i : Fin (2 * r) | i.1 < r ∧ y3 i = false} =
        #{i : Fin (2 * r) | i.1 < r ∧ y2 i = false} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y3 i = y2 i from applyNet_rightPeelNet_lt h2f y2 hi]
    have hge32 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y3 i = false} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = false} := by
      have := card_split_r y3 false; have := card_split_r y2 false; omega
    have hge21 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = false} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y1 i = false} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y2 i = y1 i from applyNet_leftPeelNet_ge h2f y1 hi]
    rw [hge32, hge21]
    refine Finset.card_bij (fun i _ => ⟨i.1 - r, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have : (⟨r + (i.1 - r), by omega⟩ : Fin (2 * r)) = i := Fin.ext (by dsimp; omega)
      rw [this]; exact hi.2
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨r + j.1, by omega⟩, by simp [hj], Fin.ext (by dsimp; omega)⟩
  rw [hsplit, hleft_eq, hright_eq, Nat.cast_add]
  have hq1 : 1 ≤ (r + f - 1) / f := (Nat.le_div_iff_mul_le hf).mpr (by omega)
  have hcast : (((r + f - 1) / f - 1 : ℕ) : ℝ) + 1 = (((r + f - 1) / f : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hq1
  nlinarith

/-- **Near-Separator Bound 2 (right fringe captures large items)**: symmetric to
`nearSeparatorNet_leftFringe_false`. -/
theorem nearSeparatorNet_rightFringe_true {r f : ℕ} (hf : 0 < f) (h2f : 2 * f ≤ r)
    (x : Fin (2 * r) → Bool) (hk : #{i : Fin (2 * r) | x i = true} ≤ f) :
    (#{i : Fin (2 * r) | i.1 < 2 * r - f ∧ applyNet (nearSeparatorNet r f) x i = true} : ℝ) ≤
      (((r + f - 1) / f : ℕ) : ℝ) * (1 / 10 ^ 8 : ℝ) * #{i : Fin (2 * r) | x i = true} := by
  have hcond : 0 < f ∧ 2 * f ≤ r := ⟨hf, h2f⟩
  rw [nearSeparatorNet, dite_eq_left hcond, applyNet_append, applyNet_append]
  set k := #{i : Fin (2 * r) | x i = true}
  set y1 := applyNet (epsHalverNet r) x
  set y2 := applyNet (leftPeelNet h2f) y1
  set y3 := applyNet (rightPeelNet h2f) y2
  have h1 := epsHalverNet_halves_true x (hk.trans (by omega))
  have hy2_le : #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = true} ≤ k := by
    have htot2 : #{i : Fin (2 * r) | y2 i = true} = k :=
      (applyNet_card_eq (leftPeelNet h2f) y1 (· = true)).trans
        (applyNet_card_eq (epsHalverNet r) x (· = true))
    rw [← htot2]
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have h2 := rightPeelNet_true_bound hf h2f y2 hy2_le hk
  have hsplit : #{i : Fin (2 * r) | i.1 < 2 * r - f ∧ y3 i = true} =
      #{i : Fin (2 * r) | i.1 < r ∧ y3 i = true} +
      #{i : Fin (2 * r) | r ≤ i.1 ∧ i.1 < 2 * r - f ∧ y3 i = true} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hy⟩
        by_cases h : i.1 < r
        · exact Or.inl ⟨h, hy⟩
        · exact Or.inr ⟨le_of_not_gt h, hi, hy⟩
      · rintro (⟨h, hy⟩ | ⟨_, hi, hy⟩)
        · exact ⟨by omega, hy⟩
        · exact ⟨hi, hy⟩
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hleft_eq : #{i : Fin (2 * r) | i.1 < r ∧ y3 i = true} =
      #{j : Fin r | y1 ⟨j.1, by omega⟩ = true} := by
    have hlt32 : #{i : Fin (2 * r) | i.1 < r ∧ y3 i = true} =
        #{i : Fin (2 * r) | i.1 < r ∧ y2 i = true} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y3 i = y2 i from applyNet_rightPeelNet_lt h2f y2 hi]
    have htot2 : #{i : Fin (2 * r) | y2 i = true} = #{i : Fin (2 * r) | y1 i = true} :=
      applyNet_card_eq (leftPeelNet h2f) y1 (· = true)
    have hge21 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = true} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y1 i = true} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y2 i = y1 i from applyNet_leftPeelNet_ge h2f y1 hi]
    have hlt21 : #{i : Fin (2 * r) | i.1 < r ∧ y2 i = true} =
        #{i : Fin (2 * r) | i.1 < r ∧ y1 i = true} := by
      have := card_split_r y2 true; have := card_split_r y1 true; omega
    rw [hlt32, hlt21]
    refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, by omega⟩, by simp [j.2, hj], Fin.ext rfl⟩
  rw [hsplit, hleft_eq, Nat.cast_add]
  have hq1 : 1 ≤ (r + f - 1) / f := (Nat.le_div_iff_mul_le hf).mpr (by omega)
  have hcast : (((r + f - 1) / f - 1 : ℕ) : ℝ) + 1 = (((r + f - 1) / f : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hq1
  nlinarith

/-- **Near-Separator Bound 3 (left half excludes large items)**. -/
theorem nearSeparatorNet_leftHalf_true (r f : ℕ) (x : Fin (2 * r) → Bool) :
    (#{i : Fin (2 * r) | i.1 < r ∧ applyNet (nearSeparatorNet r f) x i = true} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * r + max (0 : ℝ) ((#{i : Fin (2 * r) | x i = true} : ℝ) - r) := by
  have heq_left : ∀ y : Fin (2 * r) → Bool,
      #{i : Fin (2 * r) | i.1 < r ∧ y i = true} = #{i : Fin r | y ⟨i.1, by omega⟩ = true} := by
    intro y
    refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨j.2, hj⟩,
        Fin.ext rfl⟩)
  unfold nearSeparatorNet
  split_ifs with h
  · rw [applyNet_append, applyNet_append]
    set y1 := applyNet (epsHalverNet r) x
    set y2 := applyNet (leftPeelNet h.2) y1
    set y3 := applyNet (rightPeelNet h.2) y2
    have hlt32 : #{i : Fin (2 * r) | i.1 < r ∧ y3 i = true} =
        #{i : Fin (2 * r) | i.1 < r ∧ y2 i = true} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y3 i = y2 i from applyNet_rightPeelNet_lt h.2 y2 hi]
    have htot2 : #{i : Fin (2 * r) | y2 i = true} = #{i : Fin (2 * r) | y1 i = true} :=
      applyNet_card_eq (leftPeelNet h.2) y1 (· = true)
    have hge21 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = true} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y1 i = true} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y2 i = y1 i from applyNet_leftPeelNet_ge h.2 y1 hi]
    have hlt21 : #{i : Fin (2 * r) | i.1 < r ∧ y2 i = true} =
        #{i : Fin (2 * r) | i.1 < r ∧ y1 i = true} := by
      have := card_split_r y2 true; have := card_split_r y1 true; omega
    rw [hlt32, hlt21, heq_left]
    exact epsHalverNet_left_true_any x
  · rw [heq_left]
    exact epsHalverNet_left_true_any x

/-- **Near-Separator Bound 4 (right half excludes small items)**. -/
theorem nearSeparatorNet_rightHalf_false (r f : ℕ) (x : Fin (2 * r) → Bool) :
    (#{i : Fin (2 * r) | r ≤ i.1 ∧ applyNet (nearSeparatorNet r f) x i = false} : ℝ) ≤
      (1 / 10 ^ 8 : ℝ) * r + max (0 : ℝ) ((#{i : Fin (2 * r) | x i = false} : ℝ) - r) := by
  have heq_right : ∀ y : Fin (2 * r) → Bool,
      #{i : Fin (2 * r) | r ≤ i.1 ∧ y i = false} =
      #{j : Fin r | y ⟨r + j.1, by omega⟩ = false} := by
    intro y
    refine Finset.card_bij (fun i _ => ⟨i.1 - r, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have : (⟨r + (i.1 - r), by omega⟩ : Fin (2 * r)) = i := Fin.ext (by dsimp; omega)
      rw [this]; exact hi.2
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨r + j.1, by omega⟩, by simp [hj], Fin.ext (by dsimp; omega)⟩
  unfold nearSeparatorNet
  split_ifs with h
  · rw [applyNet_append, applyNet_append]
    set y1 := applyNet (epsHalverNet r) x
    set y2 := applyNet (leftPeelNet h.2) y1
    set y3 := applyNet (rightPeelNet h.2) y2
    have hlt32 : #{i : Fin (2 * r) | i.1 < r ∧ y3 i = false} =
        #{i : Fin (2 * r) | i.1 < r ∧ y2 i = false} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y3 i = y2 i from applyNet_rightPeelNet_lt h.2 y2 hi]
    have htot3 : #{i : Fin (2 * r) | y3 i = false} = #{i : Fin (2 * r) | y2 i = false} :=
      applyNet_card_eq (rightPeelNet h.2) y2 (· = false)
    have hge32 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y3 i = false} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = false} := by
      have := card_split_r y3 false; have := card_split_r y2 false; omega
    have hge21 : #{i : Fin (2 * r) | r ≤ i.1 ∧ y2 i = false} =
        #{i : Fin (2 * r) | r ≤ i.1 ∧ y1 i = false} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by
        rw [show y2 i = y1 i from applyNet_leftPeelNet_ge h.2 y1 hi]
    rw [hge32, hge21, heq_right]
    exact epsHalverNet_right_false_any x
  · rw [heq_right]
    exact epsHalverNet_right_false_any x

end Papers.arxiv_1507_03819
