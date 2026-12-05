module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "A
   Study on Edge-Set Graphs of Certain Graphs", arXiv:1507.02546 (v1),
   https://arxiv.org/abs/1507.02546v1, DOI: https://doi.org/10.5120/ijca2015906385. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02546.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Papers.arxiv_1507_02546.EulerianAndMaxDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-Graph Maximum-Degree Vertex Counts (`Ppn-3.2(a)` Refutation)

Formalization and refutation of Proposition 2.16 (`Ppn-3.2(a)`, `L293`) on cycle graphs from
Johan Kok, N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs*
(`arXiv:1507.02546v1`), under standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.

## Main declarations

- Cycle-graph `maxDegCount` refutation (Proposition 2.16 / `Ppn-3.2(a)`):
  `maxDegCount_cycleGraph_three`, `maxDegCount_cycleGraph_four`, `maxDegCount_cycleGraph_five`,
  `maxDegCount_cycleGraph_six`, `le_maxDegCount_cycleGraph_of_seven_le`,
  `maxDegCount_cycleGraph_ne`, `nonvacuity_cycleGraph_standing`.

## Source correspondence

- Proposition 2.16 / `Ppn-3.2(a)` (`Edge_Set_Graphs_Sudev.tex:293-298`): refutation for all
  `n ≥ 3` (`maxDegCount_cycleGraph_ne`).
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

section CycleGraphMaxDegCount

private lemma cycle_two_ne_zero (n : ℕ) [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) + 1 ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
  omega

private noncomputable def cycleEdgeEquiv (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Fin n ≃ (cycleGraph n).edgeSet where
  toFun i := ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩
  invFun e := Sym2.lift
    ⟨fun a b : Fin n ↦ if b = a + 1 then a else if a = b + 1 then b else min a b, fun a b ↦ by
      have h20 : (1 : Fin n) + 1 ≠ 0 := cycle_two_ne_zero n hn
      by_cases h1 : b = a + 1 <;> by_cases h2 : a = b + 1
      · exfalso
        have hsum : a + (1 + 1) = a := by rw [← add_assoc, ← h1, ← h2]
        exact h20 (by simpa using sub_eq_zero.mpr hsum)
      · rw [h1]; simp only [↓reduceIte]
        split_ifs with h3
        · exfalso; exact h20 (by simpa [add_assoc] using sub_eq_zero.mpr h3.symm)
        · rfl
      · rw [h2]; simp only [↓reduceIte]
        split_ifs with h3
        · exfalso; exact h20 (by simpa [add_assoc] using sub_eq_zero.mpr h3.symm)
        · rfl
      · simp only [h1, h2, ↓reduceIte, min_comm]⟩ e.1
  left_inv i := by
    simp only [Sym2.lift_mk]
    split_ifs <;> rfl
  right_inv e := by
    have h20 : (1 : Fin n) + 1 ≠ 0 := cycle_two_ne_zero n hn
    rcases e with ⟨e_val, he⟩; apply Subtype.ext
    induction e_val using Sym2.ind with | _ a b =>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he with h | h
    · have hb : b = a + 1 := h; simp only [Sym2.lift_mk, hb]; split_ifs <;> rfl
    · have ha : a = b + 1 := h; simp only [Sym2.lift_mk, ha]
      split_ifs with h1
      · exfalso; exact h20 (by simpa [add_assoc] using sub_eq_zero.mpr h1.symm)
      · exact Sym2.eq_swap

private lemma cycleEdgeEquiv_lineGraph_adj_iff (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).lineGraph.Adj (cycleEdgeEquiv n hn i) (cycleEdgeEquiv n hn j) ↔
      (cycleGraph n).Adj i j := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg (cycleEdgeEquiv n hn) h)
    have hv1' : v = i ∨ v = i + 1 := by simpa [cycleEdgeEquiv, Sym2.mem_iff] using hv1
    have hv2' : v = j ∨ v = j + 1 := by simpa [cycleEdgeEquiv, Sym2.mem_iff] using hv2
    rcases hv1' with rfl | rfl <;> rcases hv2' with h | h
    · exact absurd h hij
    · have := TauCeti.cycleGraph_adj_add_one hn j; rwa [← h, adj_comm] at this
    · have := TauCeti.cycleGraph_adj_add_one hn i; rwa [h] at this
    · exact absurd (add_right_cancel h) hij
  · intro hij
    refine ⟨fun h ↦ hij.ne ((cycleEdgeEquiv n hn).injective h), ?_⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact ⟨i + 1, by simp [cycleEdgeEquiv], by simp [cycleEdgeEquiv]⟩
    · exact ⟨j + 1, by simp [cycleEdgeEquiv], by simp [cycleEdgeEquiv]⟩

private lemma maxDegCount_cycleGraph_eq_card_filter {n : ℕ} (hn : 3 ≤ n) :
    maxDegCount (cycleGraph n) = ((Finset.univ : Finset (Finset (Fin n))).filter
      fun T ↦ T.Nonempty ∧ ∀ j : Fin n, T ≠ {j} → ∃ i ∈ T, (cycleGraph n).Adj i j).card := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact @SimpleGraph.connected_cycleGraph_add_one (m + 2)
  have hcard : Fintype.card (cycleGraph n).edgeSet = n := by
    rw [Fintype.card_congr (cycleEdgeEquiv n hn).symm, Fintype.card_fin]
  have h2 : 2 ≤ Fintype.card (cycleGraph n).edgeSet := by omega
  rw [maxDegCount_def]
  simp_rw [edgeSetGraph_degree_eq_maxDegree_iff (cycleGraph n) hconn h2]
  refine Finset.card_bij (fun S _ ↦ S.1.map (cycleEdgeEquiv n hn).symm.toEmbedding)
    (fun S hS ↦ ?_) (fun _ _ _ _ h ↦
      Subtype.ext (Finset.map_injective (f := (cycleEdgeEquiv n hn).symm.toEmbedding) h))
    (fun T hT ↦ ?_)
  · have hS' := (Finset.mem_filter.mp hS).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨S.2.map, fun j hj ↦ ?_⟩
    have hne : S.1 ≠ {cycleEdgeEquiv n hn j} := fun heq ↦ hj (by
      rw [heq, Finset.map_singleton]; simp)
    obtain ⟨f, hfS, hadj⟩ := hS' (cycleEdgeEquiv n hn j) hne
    obtain ⟨i, rfl⟩ := (cycleEdgeEquiv n hn).surjective f
    exact ⟨i, Finset.mem_map.mpr ⟨cycleEdgeEquiv n hn i, hfS, by simp⟩,
      (cycleEdgeEquiv_lineGraph_adj_iff n hn i j).mp hadj.symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨⟨T.map (cycleEdgeEquiv n hn).toEmbedding, hT.1.map⟩, ?_, by
      ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he
    obtain ⟨j, rfl⟩ := (cycleEdgeEquiv n hn).surjective e
    have hj : T ≠ {j} := fun h ↦ he (by simp [h])
    obtain ⟨i, hiT, hadj⟩ := hT.2 j hj
    exact ⟨cycleEdgeEquiv n hn i, Finset.mem_map.mpr ⟨i, hiT, rfl⟩,
      (cycleEdgeEquiv_lineGraph_adj_iff n hn j i).mpr hadj.symm⟩

/-- Exact value `maxDegCount (cycleGraph 3) = 7` (`≠ 10`). -/
theorem maxDegCount_cycleGraph_three : maxDegCount (cycleGraph 3) = 7 := by
  rw [maxDegCount_cycleGraph_eq_card_filter (by decide)]; decide

/-- Exact value `maxDegCount (cycleGraph 4) = 9` (`≠ 13`). -/
theorem maxDegCount_cycleGraph_four : maxDegCount (cycleGraph 4) = 9 := by
  rw [maxDegCount_cycleGraph_eq_card_filter (by decide)]; decide

/-- Exact value `maxDegCount (cycleGraph 5) = 11` (`≠ 16`). -/
theorem maxDegCount_cycleGraph_five : maxDegCount (cycleGraph 5) = 11 := by
  rw [maxDegCount_cycleGraph_eq_card_filter (by decide)]; decide

/-- Exact value `maxDegCount (cycleGraph 6) = 16` (`≠ 19`). -/
theorem maxDegCount_cycleGraph_six : maxDegCount (cycleGraph 6) = 16 := by
  rw [maxDegCount_cycleGraph_eq_card_filter (by decide)]; decide

private lemma mem_cycleMaxFilter_of_compl {n : ℕ} [NeZero n] (hn : 7 ≤ n) {C : Finset (Fin n)}
    (hC : C.card ≤ 3) (hno2 : ∀ j : Fin n, ¬ (j - 1 ∈ C ∧ j + 1 ∈ C)) :
    (Finset.univ \ C) ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      fun T ↦ T.Nonempty ∧ ∀ j : Fin n, T ≠ {j} → ∃ i ∈ T, (cycleGraph n).Adj i j := by
  rw [Finset.mem_filter]
  have hcard_ge : 4 ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), fun j _ ↦ ?_⟩
  rcases not_and_or.mp (hno2 j) with hl | hr
  · refine ⟨j - 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩, ?_⟩
    have hadj := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) (j - 1)
    rwa [sub_add_cancel] at hadj
  · exact ⟨j + 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩,
      (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) j).symm⟩

private def cycleOffsetSet {n : ℕ} (hn : 7 ≤ n) (i : Fin n) (S : Finset (Fin 5)) :
    Finset (Fin n) :=
  S.image fun k : Fin 5 ↦ i + ⟨k.1, by omega⟩

private lemma cycleOffsetSet_card {n : ℕ} (hn : 7 ≤ n) (i : Fin n) (S : Finset (Fin 5)) :
    (cycleOffsetSet hn i S).card = S.card := by
  rw [cycleOffsetSet, Finset.card_image_of_injective _ fun a b h ↦ by
    have h1 := congrArg Fin.val (add_left_cancel h)
    exact Fin.ext h1]

private lemma cycleOffsetSet_no_dist_two {n : ℕ} [NeZero n] (hn : 7 ≤ n) (S : Finset (Fin 5))
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x.1 + 2 ≠ y.1) (i j : Fin n) :
    ¬ (j - 1 ∈ cycleOffsetSet hn i S ∧ j + 1 ∈ cycleOffsetSet hn i S) := by
  rintro ⟨hl, hr⟩
  rw [cycleOffsetSet, Finset.mem_image] at hl hr
  obtain ⟨x, hx, hxl⟩ := hl; obtain ⟨y, hy, hyr⟩ := hr
  have hdiff_fin : i + ⟨x.1, by omega⟩ + (1 + 1) = i + ⟨y.1, by omega⟩ := by
    calc i + ⟨x.1, by omega⟩ + (1 + 1) = (j - 1) + (1 + 1) := by rw [hxl]
      _ = j + 1 := by abel
      _ = i + ⟨y.1, by omega⟩ := hyr.symm
  have h2 : (1 : Fin n) + 1 = ⟨2, by omega⟩ := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)])
  have hxy : (⟨x.1, by omega⟩ : Fin n) + ⟨2, by omega⟩ = ⟨y.1, by omega⟩ := by
    have hsub := congrArg (· - i) hdiff_fin
    simpa [add_assoc, h2] using hsub
  have hval := congrArg Fin.val hxy
  simp only [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.1 + 2 < n)] at hval
  exact hdiff x hx y hy hval

private lemma cycleOffsetSet_mem_pair {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {S₁ S₂ : Finset (Fin 5)} {i j : Fin n} (h01 : 0 ∈ S₁) (h02 : 0 ∈ S₂)
    (heq : cycleOffsetSet hn i S₁ = cycleOffsetSet hn j S₂) :
    ∃ x ∈ S₂, ∃ y ∈ S₁, i - j = ⟨x.1, by omega⟩ ∧ j - i = ⟨y.1, by omega⟩ ∧
      (x.1 + y.1) % n = 0 := by
  have hi : i ∈ cycleOffsetSet hn j S₂ := heq ▸ Finset.mem_image.mpr ⟨0, h01, by simp⟩
  have hj : j ∈ cycleOffsetSet hn i S₁ := heq.symm ▸ Finset.mem_image.mpr ⟨0, h02, by simp⟩
  rw [cycleOffsetSet, Finset.mem_image] at hi hj
  obtain ⟨x, hx, hix⟩ := hi; obtain ⟨y, hy, hjy⟩ := hj
  have hx0 : i - j = ⟨x.1, by omega⟩ := by simpa using congrArg (· - j) hix.symm
  have hy0 : j - i = ⟨y.1, by omega⟩ := by simpa using congrArg (· - i) hjy.symm
  have hsum : (⟨x.1, by omega⟩ : Fin n) + ⟨y.1, by omega⟩ = 0 := by rw [← hx0, ← hy0]; abel
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_zero] at hv
  exact ⟨x, hx, y, hy, hx0, hy0, hv⟩

private lemma cycleOffsetSet_eq_iff_small {n : ℕ} [NeZero n] (hn : 7 ≤ n) {S : Finset (Fin 5)}
    (h0 : 0 ∈ S) (hmax : ∀ x ∈ S, x.1 ≤ 3) {i j : Fin n}
    (heq : cycleOffsetSet hn i S = cycleOffsetSet hn j S) : i = j := by
  obtain ⟨x, hx, y, hy, hx0, _, hv⟩ := cycleOffsetSet_mem_pair hn h0 h0 heq
  have hx3 := hmax x hx; have hy3 := hmax y hy
  rw [Nat.mod_eq_of_lt (by omega : x.1 + y.1 < n)] at hv
  exact sub_eq_zero.mp (hx0.trans (Fin.ext (by simp; omega)))

private lemma cycleOffsetSet_S3_inj {n : ℕ} [NeZero n] (hn : 7 ≤ n) {i j : Fin n}
    (hc : cycleOffsetSet hn i ({0, 1, 4} : Finset (Fin 5)) =
      cycleOffsetSet hn j ({0, 1, 4} : Finset (Fin 5))) : i = j := by
  obtain ⟨x, hx, y, hy, hx0, _, hv⟩ := cycleOffsetSet_mem_pair hn (by decide) (by decide) hc
  have hx_val : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hy_val : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp
  by_cases h4 : x.1 = 4 ∧ y.1 = 4
  · exfalso
    have hij4 : i = j + ⟨4, by omega⟩ := by
      simpa [add_comm] using congrArg (· + j) (hx0.trans (Fin.ext (by simp [h4.1])))
    have hi1 : i + ⟨1, by omega⟩ ∈ cycleOffsetSet hn j {0, 1, 4} :=
      hc ▸ Finset.mem_image.mpr ⟨1, by decide, by simp⟩
    rw [cycleOffsetSet, Finset.mem_image] at hi1
    obtain ⟨z, hz, hiz⟩ := hi1
    have h5 : (⟨4, by omega⟩ : Fin n) + ⟨1, by omega⟩ = ⟨5, by omega⟩ :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 5 < n)])
    have hz5 : (⟨5, by omega⟩ : Fin n) = ⟨z.1, by omega⟩ := by
      have hsub := congrArg (· - j) hiz
      rw [hij4, add_assoc] at hsub
      simpa [h5] using hsub.symm
    have hzv := congrArg Fin.val hz5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp at hzv
  · have hxlt : x.1 + y.1 < n := by omega
    rw [Nat.mod_eq_of_lt hxlt] at hv
    exact sub_eq_zero.mp (hx0.trans (Fin.ext (by simp; omega)))

/-- Lower bound for `n ≥ 7`: `4 * n + 1 ≤ maxDegCount (cycleGraph n)`. -/
theorem le_maxDegCount_cycleGraph_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    4 * n + 1 ≤ maxDegCount (cycleGraph n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [maxDegCount_cycleGraph_eq_card_filter (by omega)]
  let Target := (Finset.univ : Finset (Finset (Fin n))).filter
    fun T ↦ T.Nonempty ∧ ∀ j : Fin n, T ≠ {j} → ∃ i ∈ T, (cycleGraph n).Adj i j
  let S1 : Finset (Fin 5) := {0, 1}
  let S2 : Finset (Fin 5) := {0, 3}
  let S3 : Finset (Fin 5) := {0, 1, 4}
  let F1 := Finset.univ.image fun i : Fin n ↦ Finset.univ \ cycleOffsetSet hn i S1
  let F2 := Finset.univ.image fun i : Fin n ↦ Finset.univ \ cycleOffsetSet hn i S2
  let F3 := Finset.univ.image fun i : Fin n ↦ Finset.univ \ cycleOffsetSet hn i S3
  let F4 := Finset.univ.image fun i : Fin n ↦ Finset.univ \ ({i} : Finset (Fin n))
  let F5 : Finset (Finset (Fin n)) := {Finset.univ}
  have hcompl_eq : ∀ A B : Finset (Fin n), Finset.univ \ A = Finset.univ \ B → A = B := by
    intro A B h; ext x; simpa [not_iff_not] using congrArg (x ∈ ·) h
  have hS1_sub : F1 ⊆ Target := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    exact mem_cycleMaxFilter_of_compl hn (by rw [cycleOffsetSet_card]; decide)
      (cycleOffsetSet_no_dist_two hn S1 (by decide) i)
  have hS2_sub : F2 ⊆ Target := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    exact mem_cycleMaxFilter_of_compl hn (by rw [cycleOffsetSet_card]; decide)
      (cycleOffsetSet_no_dist_two hn S2 (by decide) i)
  have hS3_sub : F3 ⊆ Target := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    exact mem_cycleMaxFilter_of_compl hn (by rw [cycleOffsetSet_card]; decide)
      (cycleOffsetSet_no_dist_two hn S3 (by decide) i)
  have hS4_sub : F4 ⊆ Target := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    refine mem_cycleMaxFilter_of_compl hn (by simp) fun j ⟨h1, h2⟩ ↦ by
      have h1' : j - 1 = i := by simpa using h1
      have h2' : j + 1 = i := by simpa using h2
      have h20 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = (j + 1) - (j - 1) := by abel
          _ = i - i := by rw [h1', h2']
          _ = 0 := sub_self i
      exact cycle_two_ne_zero n (by omega) h20
  have hS5_sub : F5 ⊆ Target := by
    intro T hT; rw [Finset.mem_singleton] at hT; subst hT
    simpa [Target] using mem_cycleMaxFilter_of_compl hn (C := ∅) (by simp) (by simp)
  have hF1_card : F1.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ cycleOffsetSet_eq_iff_small hn (by decide)
      (by decide) (hcompl_eq _ _ h)), Finset.card_univ, Fintype.card_fin]
  have hF2_card : F2.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ cycleOffsetSet_eq_iff_small hn (by decide)
      (by decide) (hcompl_eq _ _ h)), Finset.card_univ, Fintype.card_fin]
  have hF3_card : F3.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ cycleOffsetSet_S3_inj hn (hcompl_eq _ _ h)),
      Finset.card_univ, Fintype.card_fin]
  have hF4_card : F4.card = n := by
    rw [Finset.card_image_of_injective _
        (fun i j h ↦ Finset.singleton_injective (hcompl_eq _ _ h)),
      Finset.card_univ, Fintype.card_fin]
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    rw [Finset.mem_image] at h1 h2; obtain ⟨i, _, rfl⟩ := h1; obtain ⟨j, _, heq⟩ := h2
    have hc := (hcompl_eq _ _ heq).symm
    obtain ⟨x, hx, y, hy, hx0, _, hv⟩ := cycleOffsetSet_mem_pair hn (by decide) (by decide) hc
    have hxy : x.1 + y.1 < n := by
      have hx3 : x.1 ≤ 3 := by
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> decide
      have hy1 : y.1 ≤ 1 := by
        simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> decide
      omega
    rw [Nat.mod_eq_of_lt hxy] at hv
    have hij : i = j := sub_eq_zero.mp (hx0.trans (Fin.ext (by simp; omega)))
    subst hij
    have hi1 : i + ⟨1, by omega⟩ ∈ cycleOffsetSet hn i S2 :=
      hc ▸ Finset.mem_image.mpr ⟨1, by decide, by simp⟩
    rw [cycleOffsetSet, Finset.mem_image] at hi1; obtain ⟨z, hz, hiz⟩ := hi1
    have h1v := congrArg Fin.val (add_left_cancel hiz.symm)
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp at h1v
  have hdisj_by_card : ∀ (k₁ k₂ : ℕ) (_ : k₁ ≠ k₂) (A B : Finset (Finset (Fin n))),
      (∀ T ∈ A, (Finset.univ \ T).card = k₁) → (∀ T ∈ B, (Finset.univ \ T).card = k₂) →
      Disjoint A B := fun _ _ hk _ _ hA hB ↦
    Finset.disjoint_left.mpr fun T hTA hTB ↦ hk ((hA T hTA).symm.trans (hB T hTB))
  have hsdiff_card : ∀ (C : Finset (Fin n)), Finset.univ \ (Finset.univ \ C) = C := fun C ↦ by
    ext x; simp
  have hF1_c : ∀ T ∈ F1, (Finset.univ \ T).card = 2 := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    rw [hsdiff_card, cycleOffsetSet_card]; decide
  have hF2_c : ∀ T ∈ F2, (Finset.univ \ T).card = 2 := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    rw [hsdiff_card, cycleOffsetSet_card]; decide
  have hF3_c : ∀ T ∈ F3, (Finset.univ \ T).card = 3 := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    rw [hsdiff_card, cycleOffsetSet_card]; decide
  have hF4_c : ∀ T ∈ F4, (Finset.univ \ T).card = 1 := by
    intro T hT; rw [Finset.mem_image] at hT; obtain ⟨i, _, rfl⟩ := hT
    rw [hsdiff_card, Finset.card_singleton]
  have hF5_c : ∀ T ∈ F5, (Finset.univ \ T).card = 0 := by
    intro T hT; rw [Finset.mem_singleton] at hT; subst hT; simp
  have hdisj13 := hdisj_by_card 2 3 (by decide) F1 F3 hF1_c hF3_c
  have hdisj23 := hdisj_by_card 2 3 (by decide) F2 F3 hF2_c hF3_c
  have hdisj14 := hdisj_by_card 2 1 (by decide) F1 F4 hF1_c hF4_c
  have hdisj24 := hdisj_by_card 2 1 (by decide) F2 F4 hF2_c hF4_c
  have hdisj34 := hdisj_by_card 3 1 (by decide) F3 F4 hF3_c hF4_c
  have hdisj15 := hdisj_by_card 2 0 (by decide) F1 F5 hF1_c hF5_c
  have hdisj25 := hdisj_by_card 2 0 (by decide) F2 F5 hF2_c hF5_c
  have hdisj35 := hdisj_by_card 3 0 (by decide) F3 F5 hF3_c hF5_c
  have hdisj45 := hdisj_by_card 1 0 (by decide) F4 F5 hF4_c hF5_c
  have hun_sub : F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ⊆ Target :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      hS1_sub hS2_sub) hS3_sub) hS4_sub) hS5_sub
  have hsum_card : (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5).card = 4 * n + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hdisj15, hdisj25⟩, hdisj35⟩, hdisj45⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj14, hdisj24⟩, hdisj34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12,
      hF1_card, hF2_card, hF3_card, hF4_card, Finset.card_singleton]
    omega
  exact hsum_card ▸ Finset.card_le_card hun_sub

/-- Universal refutation for cycle graphs:
`maxDegCount (cycleGraph n) ≠ 3 * n + 1` for all `n ≥ 3`. -/
theorem maxDegCount_cycleGraph_ne :
    ∀ n : ℕ, 3 ≤ n → maxDegCount (cycleGraph n) ≠ 3 * n + 1 := by
  intro n hn
  by_cases h3 : n = 3
  · subst h3; rw [maxDegCount_cycleGraph_three]; decide
  · by_cases h4 : n = 4
    · subst h4; rw [maxDegCount_cycleGraph_four]; decide
    · by_cases h5 : n = 5
      · subst h5; rw [maxDegCount_cycleGraph_five]; decide
      · by_cases h6 : n = 6
        · subst h6; rw [maxDegCount_cycleGraph_six]; decide
        · have h7 := le_maxDegCount_cycleGraph_of_seven_le (by omega : 7 ≤ n)
          omega

/-- Standing-hypothesis non-vacuity for `cycleGraph 3` and `cycleGraph 7`. -/
theorem nonvacuity_cycleGraph_standing :
    ((cycleGraph 3).Connected ∧ (cycleGraph 3).edgeSet.Nonempty) ∧
      ((cycleGraph 7).Connected ∧ (cycleGraph 7).edgeSet.Nonempty) :=
  ⟨⟨@SimpleGraph.connected_cycleGraph_add_one 2,
      ⟨s(0, 1), by simpa using TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 0⟩⟩,
   ⟨@SimpleGraph.connected_cycleGraph_add_one 6,
      ⟨s(0, 1), by simpa using TauCeti.cycleGraph_adj_add_one (m := 7) (by decide) 0⟩⟩⟩

end CycleGraphMaxDegCount

end

end Papers.arxiv_1507_02546
