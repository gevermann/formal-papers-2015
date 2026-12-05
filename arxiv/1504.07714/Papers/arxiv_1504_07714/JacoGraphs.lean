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

public import Papers.arxiv_1504_07714.Defs

/-!
# Structural Properties and Primitive Hole Counts of Jaco Graphs

This module formalizes the first half of Section 4 of `Paper-3-Revised.tex` (`arXiv:1504.07714v1`),
establishing degree and reach monotonicity in `J_∞(1)` and `J*_n(1)`, the primitive hole
recursions (Theorems 4.2 and 4.7), the exact adapted Fisher table for `1 ≤ n ≤ 35`, and primitive
hole scaling (Theorem 4.3), proved under standard Lean axioms.

## Main declarations

- `jacoInDegree_le_succ`, `jacoInDegree_succ_le`, `jacoReach_strictMono`, `degree_jacoGraph`,
  `degree_jacoGraph_eq_self`, `degree_jacoGraph_antitone_tail`: structural properties of
  in-degrees, out-degrees, reach bounds `2 * i - d^-(v_i)`, and vertex degrees in `J*_n(1)`.
- `primitiveHoleNumber_jacoGraph_succ_choose`, `primitiveHoleNumber_jacoGraph_succ`: exact
  primitive hole recursion `h(J*_{n+1}(1)) = h(J*_n(1)) + ∑ i ∈ Ico 1 (d^-(v_{n+1})), i`
  (Theorem 4.7, `Paper-3-Revised.tex:425-432`).
- `primitiveHoleNumber_jacoGraph_jaconian`, `jaconian_formula_counterexample_four`: tight-reach
  Jaconian formula (Theorem 4.2, `\label{T-PHNUJG}`, `Paper-3-Revised.tex:298-300`) and its
  failure at `n = 4, i = 3`.
- `fisherTableEntry`, `adaptedFisherTable_values`: exact verification of `d^-(v_n)`, `d^+(v_n)`,
  and `h(J*_n(1))` for `1 ≤ n ≤ 35` (`Paper-3-Revised.tex:345-419`).
- `scale_index_lt`, `jacoGraph_primitiveHole_scale`: scaling of primitive holes
  `(v_{li}, v_{lj}, v_{lk})` (Theorem 4.3, `\label{T-PHJG1}`, `Paper-3-Revised.tex:304-309`).
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph

public section

/-! ### Structural Lemmas for Infinite and Finite Jaco Graphs -/

/-- The in-degree of `v_{i+1}` exceeds that of `v_i` by at most `1`. -/
theorem jacoInDegree_succ_le (i : ℕ) :
    jacoInDegree (i + 1) ≤ jacoInDegree i + 1 := by
  cases i with
  | zero => simp [jacoInDegree_one, jacoInDegree_zero]
  | succ m =>
    rw [jacoInDegree_succ (m + 1), jacoInDegree_succ m]
    have hsub :
        (Finset.Ico 1 (m + 2)).filter (fun k ↦ m + 2 ≤ 2 * k - jacoInDegree k) ⊆
          insert (m + 1) ((Finset.Ico 1 (m + 1)).filter
            (fun k ↦ m + 1 ≤ 2 * k - jacoInDegree k)) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      by_cases hkm : k = m + 1
      · exact Or.inl hkm
      · exact Or.inr ⟨⟨hk.1.1, by omega⟩, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

private theorem jacoInDegree_induction (n : ℕ) :
    (∀ i, 1 ≤ i → i ≤ n → jacoInDegree i < i) ∧
    (∀ i, 1 ≤ i → i < n → jacoInDegree i ≤ jacoInDegree (i + 1)) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ n → 2 * i - jacoInDegree i < 2 * j - jacoInDegree j) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega
  | succ n ih =>
    rcases ih with ⟨hlt, hmono, hreach⟩
    have hlt' : ∀ i, 1 ≤ i → i ≤ n + 1 → jacoInDegree i < i := by
      intro i hi1 hin
      by_cases hin' : i ≤ n
      · exact hlt i hi1 hin'
      · obtain rfl : i = n + 1 := by omega
        rw [jacoInDegree_succ]; exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)
    have hstep_reach : ∀ a, 1 ≤ a → a ≤ n →
        2 * a - jacoInDegree a < 2 * (a + 1) - jacoInDegree (a + 1) := by
      intro a ha1 han; have := hlt a ha1 han; have := jacoInDegree_succ_le a; omega
    have hreach' : ∀ i j, 1 ≤ i → i < j → j ≤ n + 1 →
        2 * i - jacoInDegree i < 2 * j - jacoInDegree j := by
      intro i j hi1 hij hjn
      by_cases hjn' : j ≤ n
      · exact hreach i j hi1 hij hjn'
      · obtain rfl : j = n + 1 := by omega
        by_cases hin : i = n
        · subst hin; exact hstep_reach i hi1 (le_refl i)
        · exact lt_trans (hreach i n hi1 (by omega) (le_refl n))
            (hstep_reach n (by omega) (le_refl n))
    have hmono' : ∀ i, 1 ≤ i → i < n + 1 → jacoInDegree i ≤ jacoInDegree (i + 1) := by
      intro i hi1 hin
      by_cases hin' : i < n
      · exact hmono i hi1 hin'
      · obtain rfl : i = n := by omega
        rcases i with _ | m
        · omega
        · rw [jacoInDegree_succ (m + 1), jacoInDegree_succ m]
          set S₁ := (Finset.Ico 1 (m + 1)).filter (fun k ↦ m + 1 ≤ 2 * k - jacoInDegree k)
          set S₂ := (Finset.Ico 1 (m + 2)).filter (fun k ↦ m + 2 ≤ 2 * k - jacoInDegree k)
          set E := (Finset.Ico 1 (m + 1)).filter (fun k ↦ 2 * k - jacoInDegree k = m + 1)
          have hS1_sub : S₁ ⊆ S₂ ∪ E := by
            intro k hk; simp only [S₁, S₂, E, Finset.mem_union, Finset.mem_filter,
              Finset.mem_Ico] at hk ⊢
            by_cases hgt : m + 2 ≤ 2 * k - jacoInDegree k
            · exact Or.inl ⟨⟨hk.1.1, by omega⟩, hgt⟩
            · exact Or.inr ⟨hk.1, by omega⟩
          have hE_card : E.card ≤ 1 := by
            refine Finset.card_le_one.mpr (fun a ha b hb ↦ ?_)
            simp only [E, Finset.mem_filter, Finset.mem_Ico] at ha hb
            by_contra hab
            rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
            · have := hreach a b ha.1.1 hlt_ab (by omega); omega
            · have := hreach b a hb.1.1 hgt_ab (by omega); omega
          cases m with
          | zero => have h1 : S₁.card = 0 := by simp [S₁]
                    omega
          | succ m' =>
            have hm_mem : m' + 2 ∈ S₂ := by
              simp only [S₂, Finset.mem_filter, Finset.mem_Ico]
              have := hlt (m' + 2) (by omega) (by omega); exact ⟨⟨by omega, by omega⟩, by omega⟩
            have hm_not_S1 : m' + 2 ∉ S₁ := by simp [S₁]
            have hS1_sub' : S₁ ⊆ S₂.erase (m' + 2) ∪ E := by
              intro k hk
              rcases Finset.mem_union.mp (hS1_sub hk) with hk2 | hkE
              · exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_erase.mpr ⟨fun h ↦ hm_not_S1 (h ▸ hk), hk2⟩))
              · exact Finset.mem_union.mpr (Or.inr hkE)
            have herase : (S₂.erase (m' + 2)).card + 1 = S₂.card :=
              Finset.card_erase_add_one hm_mem
            calc
              S₁.card ≤ (S₂.erase (m' + 2) ∪ E).card := Finset.card_le_card hS1_sub'
              _ ≤ (S₂.erase (m' + 2)).card + E.card := Finset.card_union_le _ _
              _ ≤ (S₂.erase (m' + 2)).card + 1 := Nat.add_le_add_left hE_card _
              _ = S₂.card := herase
    exact ⟨hlt', hmono', hreach'⟩

/-- Every vertex `v_i` (`1 ≤ i`) in `J_∞(1)` has strictly fewer incoming arcs than its index `i`. -/
theorem jacoInDegree_lt {i : ℕ} (hi : 1 ≤ i) : jacoInDegree i < i :=
  (jacoInDegree_induction i).1 i hi (le_refl i)

/-- In-degrees in `J_∞(1)` are monotone: `d^-(v_i) ≤ d^-(v_{i+1})` for `1 ≤ i`. -/
theorem jacoInDegree_le_succ {i : ℕ} (hi : 1 ≤ i) :
    jacoInDegree i ≤ jacoInDegree (i + 1) :=
  (jacoInDegree_induction (i + 1)).2.1 i hi (Nat.lt_succ_self i)

/-- In-degrees in `J_∞(1)` are non-decreasing on positive indices. -/
theorem jacoInDegree_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    jacoInDegree i ≤ jacoInDegree j := by
  induction hij with
  | refl => exact le_refl _
  | step h ih => exact le_trans ih (jacoInDegree_le_succ (le_trans hi h))

/-- The forward reach `2 * i - d^-(v_i)` is strictly increasing in `i ≥ 1`. -/
theorem jacoReach_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    2 * i - jacoInDegree i < 2 * j - jacoInDegree j :=
  (jacoInDegree_induction j).2.2 i j hi hij (le_refl j)

/-- The forward reach `2 * i - d^-(v_i)` is monotone on positive indices. -/
theorem jacoReach_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    2 * i - jacoInDegree i ≤ 2 * j - jacoInDegree j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (jacoReach_strictMono hi hlt)

/-- Every vertex `v_i` (`1 ≤ i`) has strictly positive out-degree in `J_∞(1)`. -/
theorem jacoOutDegree_pos {i : ℕ} (hi : 1 ≤ i) : 0 < jacoOutDegree i := by
  rw [jacoOutDegree_def]; have := jacoInDegree_lt hi; omega

/-- Out-degrees in `J_∞(1)` are monotone. -/
theorem jacoOutDegree_mono {i j : ℕ} (hij : i ≤ j) :
    jacoOutDegree i ≤ jacoOutDegree j := by
  induction hij with
  | refl => exact le_refl _
  | @step m _ ih =>
    refine le_trans ih ?_
    rw [Nat.succ_eq_add_one, jacoOutDegree_def, jacoOutDegree_def]
    have := jacoInDegree_succ_le m; omega

/-- Identity `2 * i - d^-(v_i) = i + d^+(v_i)` for all `i : ℕ`. -/
theorem jacoReach_eq_add_outDegree (i : ℕ) :
    2 * i - jacoInDegree i = i + jacoOutDegree i := by
  rw [jacoOutDegree_def]
  cases i with
  | zero => simp [jacoInDegree_zero]
  | succ m => have := jacoInDegree_lt (by omega : 1 ≤ m + 1); omega

/-- Exact degree formula for vertex `v` (`1`-indexed `i = v.1 + 1`) in `J*_n(1)`. -/
theorem degree_jacoGraph (n : ℕ) (v : Fin n) :
    (jacoGraph n).degree v =
      jacoInDegree (v.1 + 1) + min (n - (v.1 + 1)) (jacoOutDegree (v.1 + 1)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  set N := (jacoGraph n).neighborFinset v
  set N_lo := N.filter (fun u : Fin n ↦ u < v)
  set N_hi := N.filter (fun u : Fin n ↦ v < u)
  have hpart : N.card = N_lo.card + N_hi.card := by
    have hunion : N = N_lo ∪ N_hi := by
      ext u; simp only [N, N_lo, N_hi, Finset.mem_union, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, jacoGraph_adj_iff]
      refine ⟨fun h ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      rcases lt_or_gt_of_ne h.1.symm with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
    have hdisj : Disjoint N_lo N_hi := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [N_lo, N_hi, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo : N_lo.card = jacoInDegree (v.1 + 1) := by
    rw [jacoInDegree_succ v.1]
    refine Finset.card_bij (fun (u : Fin n) _ ↦ u.1 + 1) ?_ ?_ ?_
    · intro u hu; simp only [N_lo, N, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        jacoGraph_adj_iff, infJacoAdj_iff, Finset.mem_Ico] at hu ⊢
      rcases hu with ⟨⟨_, hdir⟩, huv⟩; have huv' : u.1 < v.1 := huv
      rcases hdir with h1 | h2
      · omega
      · exact ⟨⟨by omega, by omega⟩, h2.2.2⟩
    · intro u₁ _ u₂ _ h; exact Fin.ext (by omega)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      rcases hk with ⟨⟨hk1, hkv⟩, hreach⟩
      have hsub_k : k - 1 + 1 = k := by omega
      refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [N_lo, N, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        jacoGraph_adj_iff, infJacoAdj_iff]
      refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        Or.inr ⟨by omega, by omega, by rw [hsub_k]; omega⟩⟩, ?_⟩
      change k - 1 < v.1; omega
  have hhi : N_hi.card = min (n - (v.1 + 1)) (jacoOutDegree (v.1 + 1)) := by
    set hiBound := min n (2 * (v.1 + 1) - jacoInDegree (v.1 + 1))
    have hbij : N_hi.card = (Finset.Icc (v.1 + 2) hiBound).card := by
      refine Finset.card_bij (fun (u : Fin n) _ ↦ u.1 + 1) ?_ ?_ ?_
      · intro u hu; simp only [N_hi, N, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          jacoGraph_adj_iff, infJacoAdj_iff, Finset.mem_Icc, hiBound] at hu ⊢
        rcases hu with ⟨⟨_, hdir⟩, hvu⟩; have hvu' : v.1 < u.1 := hvu
        rcases hdir with h1 | h2
        · exact ⟨by omega, le_min (by omega) h1.2.2⟩
        · omega
      · intro u₁ _ u₂ _ h; exact Fin.ext (by omega)
      · intro k hk; simp only [Finset.mem_Icc, hiBound, le_min_iff] at hk
        rcases hk with ⟨hk_lo, hkn, hk_reach⟩
        have hsub_k : k - 1 + 1 = k := by omega
        refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [N_hi, N, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          jacoGraph_adj_iff, infJacoAdj_iff]
        refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inl ⟨by omega, by omega, by rw [hsub_k]; omega⟩⟩, ?_⟩
        change v.1 < k - 1; omega
    rw [hbij, Nat.card_Icc]; have := jacoReach_eq_add_outDegree (v.1 + 1); dsimp [hiBound]; omega
  rw [hpart, hlo, hhi]

/-- Once `n ≥ 2 * (v.1 + 1) - d^-(v_{v.1 + 1})`, vertex `v` achieves its full degree `v.1 + 1`. -/
theorem degree_jacoGraph_eq_self {n : ℕ} {v : Fin n}
    (hv : 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) ≤ n) :
    (jacoGraph n).degree v = v.1 + 1 := by
  rw [degree_jacoGraph, jacoOutDegree_def]
  have := jacoInDegree_lt (by omega : 1 ≤ v.1 + 1); omega

/-- Every vertex `v` in `J*_n(1)` has degree at most `v.1 + 1`. -/
theorem degree_jacoGraph_le_succ_val (n : ℕ) (v : Fin n) :
    (jacoGraph n).degree v ≤ v.1 + 1 := by
  rw [degree_jacoGraph, jacoOutDegree_def]
  have := jacoInDegree_lt (by omega : 1 ≤ v.1 + 1); omega

/-- Degrees are antitone along the tail of `J*_n(1)` where
`2 * (u.1 + 1) - d^-(v_{u.1 + 1}) ≥ n`. -/
theorem degree_jacoGraph_antitone_tail {n : ℕ} {u v : Fin n} (huv : u ≤ v)
    (hu : n ≤ 2 * (u.1 + 1) - jacoInDegree (u.1 + 1)) :
    (jacoGraph n).degree v ≤ (jacoGraph n).degree u := by
  have huv' : u.1 + 1 ≤ v.1 + 1 := Nat.add_le_add_right huv 1
  have hv : n ≤ 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) :=
    le_trans hu (jacoReach_mono (by omega) huv')
  have hdu : (jacoGraph n).degree u = n - jacoOutDegree (u.1 + 1) := by
    rw [degree_jacoGraph, jacoOutDegree_def]
    have := jacoInDegree_lt (by omega : 1 ≤ u.1 + 1); omega
  have hdv : (jacoGraph n).degree v = n - jacoOutDegree (v.1 + 1) := by
    rw [degree_jacoGraph, jacoOutDegree_def]
    have := jacoInDegree_lt (by omega : 1 ≤ v.1 + 1); omega
  rw [hdu, hdv]
  exact Nat.sub_le_sub_left (jacoOutDegree_mono huv') n

/-! ### Primitive Hole Recursion (Theorem 4.7) and Jaconian Formula (Theorem 4.2) -/

private lemma sum_Ico_one_eq_choose (d : ℕ) :
    ∑ i ∈ Finset.Ico 1 d, i = d.choose 2 := by
  induction d with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih,
        Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, Nat.add_comm]

private lemma sum_Ico_one_sub_eq_choose (d : ℕ) :
    ∑ j ∈ Finset.Ico 1 d, (d - j) = d.choose 2 := by
  rw [← sum_Ico_one_eq_choose]
  refine Finset.sum_bij (fun j _ ↦ d - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    exact ⟨d - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Theorem 4.7 (`Paper-3-Revised.tex:425-432`), binomial form: adding `v_{n+1}` adds
`d^-(v_{n+1}).choose 2` primitive holes. -/
theorem primitiveHoleNumber_jacoGraph_succ_choose (n : ℕ) :
    primitiveHoleNumber (jacoGraph (n + 1)) =
      primitiveHoleNumber (jacoGraph n) + (jacoInDegree (n + 1)).choose 2 := by
  rw [primitiveHoleNumber_def, primitiveHoleNumber_def]
  set H := primitiveHoleFinset (jacoGraph (n + 1))
  set last : Fin (n + 1) := Fin.last n
  set H_without := H.filter (fun s ↦ last ∉ s)
  set H_with := H.filter (fun s ↦ last ∈ s)
  have hpart : H.card = H_without.card + H_with.card := by
    have hunion : H = H_without ∪ H_with := by
      ext s; simp only [H_without, H_with, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint H_without H_with := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [H_without, H_with, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hwithout : H_without.card = (primitiveHoleFinset (jacoGraph n)).card := by
    refine Finset.card_bij (fun s _ ↦ s.preimage Fin.castSucc
      (Fin.castSucc_injective n).injOn) ?_ ?_ ?_
    · intro s hs
      simp only [H_without, H, Finset.mem_filter, mem_primitiveHoleFinset_iff,
        SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise] at hs ⊢
      rcases hs with ⟨⟨hcl, hcard⟩, hnot⟩
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha hb
        simpa [jacoGraph_adj_iff] using hcl ha hb (fun h ↦ hab (Fin.castSucc_injective n h))
      · have himg : (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image
            Fin.castSucc = s := by
          ext x; simp only [Finset.mem_image, Finset.mem_preimage]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
          have hx_ne : x ≠ Fin.last n := fun h ↦ by subst h; exact hnot hx
          obtain ⟨a, ha_eq⟩ := Fin.exists_castSucc_eq.mpr hx_ne
          exact ⟨a, ha_eq ▸ hx, ha_eq⟩
        rw [← himg, Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hcard
        exact hcard
    · intro s₁ hs₁ s₂ hs₂ hpre
      simp only [H_without, Finset.mem_filter] at hs₁ hs₂; ext x
      by_cases hxl : x = last
      · subst hxl; simp [hs₁.2, hs₂.2]
      · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
        simpa using Finset.ext_iff.mp hpre a
    · intro t ht
      rw [mem_primitiveHoleFinset_iff, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
        Set.Pairwise] at ht
      refine ⟨t.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, ?_, by ext a; simp⟩
      simp only [H_without, H, Finset.mem_filter, mem_primitiveHoleFinset_iff,
        SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨⟨?_, by simp [ht.2]⟩, fun ⟨a, _, ha⟩ ↦ Fin.castSucc_ne_last a ha⟩
      intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      simpa [jacoGraph_adj_iff] using ht.1 ha hb (fun h ↦ hxy (congrArg _ h))
  set N := (jacoGraph (n + 1)).neighborFinset last
  have hN_card : N.card = jacoInDegree (n + 1) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, degree_jacoGraph]
    have hlast : last.1 + 1 = n + 1 := by simp [last]
    rw [hlast]; simp
  have hwith : H_with.card = (N.powersetCard 2).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase last) ?_ ?_ ?_
    · intro s hs
      simp only [H_with, H, Finset.mem_filter, mem_primitiveHoleFinset_iff,
        SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise] at hs ⊢
      rcases hs with ⟨⟨hcl, hcard⟩, hmem⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun u hu ↦ ?_, by rw [Finset.card_erase_of_mem hmem, hcard]⟩
      rcases Finset.mem_erase.mp hu with ⟨hne, hus⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcl hmem hus hne.symm)
    · intro s₁ hs₁ s₂ hs₂ her
      simp only [H_with, Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, her]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht; rcases ht with ⟨htN, htcard⟩
      have hnot : last ∉ t := fun hm ↦ by have := htN hm; simp [N] at this
      refine ⟨insert last t, ?_, Finset.erase_insert hnot⟩
      simp only [H_with, H, Finset.mem_filter, mem_primitiveHoleFinset_iff,
        SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_insert,
        true_or, and_true]
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hnot, htcard]⟩
      intro u hu v hv huv; rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | hut <;> rcases hv with rfl | hvt
      · exact (huv rfl).elim
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (htN hvt)
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (htN hut)).symm
      · have huN : (jacoGraph (n + 1)).Adj last u :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (htN hut)
        have hvN : (jacoGraph (n + 1)).Adj last v :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (htN hvt)
        have hlast_val : last.1 = n := rfl
        have hu_lt : u.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ u.2)
          (fun h ↦ hnot (by convert hut; exact Fin.ext h.symm))
        have hv_lt : v.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.2)
          (fun h ↦ hnot (by convert hvt; exact Fin.ext h.symm))
        rw [jacoGraph_adj_iff, infJacoAdj_iff, infJacoAdj_iff] at huN hvN ⊢
        have hu_reach : n + 1 ≤ 2 * (u.1 + 1) - jacoInDegree (u.1 + 1) := by
          rcases huN.2 with h1 | h2 <;> omega
        have hv_reach : n + 1 ≤ 2 * (v.1 + 1) - jacoInDegree (v.1 + 1) := by
          rcases hvN.2 with h1 | h2 <;> omega
        refine ⟨huv, ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt_uv | hgt_uv
        · exact Or.inl ⟨by omega, by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
  rw [hpart, hwithout, hwith, Finset.card_powersetCard, hN_card]

/-- Theorem 4.7 (`Paper-3-Revised.tex:425-432`), summation form: for every `n` (and in
particular `4 ≤ n`), `h(J*_{n+1}(1)) = h(J*_n(1)) + ∑ i ∈ Ico 1 (d^-(v_{n+1})), i`. -/
theorem primitiveHoleNumber_jacoGraph_succ (n : ℕ) :
    primitiveHoleNumber (jacoGraph (n + 1)) =
      primitiveHoleNumber (jacoGraph n) + ∑ i ∈ Finset.Ico 1 (jacoInDegree (n + 1)), i := by
  rw [primitiveHoleNumber_jacoGraph_succ_choose, sum_Ico_one_eq_choose]

/-- Theorem 4.2 (`\label{T-PHNUJG}`, `Paper-3-Revised.tex:298-300`): when the Jaconian vertex
`v_i` of `J*_n(1)` (`4 ≤ n`) has tight reach `2 * i - d^-(v_i) = n`, the primitive hole recursion
simplifies to `h(J*_{n+1}(1)) = h(J*_n(1)) + ∑ j ∈ Ico 1 (n - i), ((n - i) - j)`. -/
theorem primitiveHoleNumber_jacoGraph_jaconian {n i : ℕ} (_hn : 4 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (htight : 2 * i - jacoInDegree i = n) (hmin : ∀ r < i, 2 * r - jacoInDegree r < n) :
    primitiveHoleNumber (jacoGraph (n + 1)) =
      primitiveHoleNumber (jacoGraph n) + ∑ j ∈ Finset.Ico 1 (n - i), ((n - i) - j) := by
  have hd_eq : jacoInDegree (n + 1) = n - i := by
    rw [jacoInDegree_succ]
    have hfilt :
        (Finset.Ico 1 (n + 1)).filter (fun k ↦ n + 1 ≤ 2 * k - jacoInDegree k) =
          Finset.Ico (i + 1) (n + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, hreach⟩
        refine ⟨?_, hkn⟩
        by_contra hle
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hle) with hlt | rfl
        · have := hmin k hlt; omega
        · omega
      · rintro ⟨hik, hkn⟩
        have hreach := jacoReach_strictMono hi1 (by omega : i < k)
        exact ⟨⟨by omega, hkn⟩, by omega⟩
    rw [hfilt, Nat.card_Ico]; omega
  rw [primitiveHoleNumber_jacoGraph_succ_choose, hd_eq, sum_Ico_one_sub_eq_choose]

/-! ### Fast Memoized Evaluation and the Adapted Fisher Table (`1 ≤ n ≤ 35`) -/

private def countReach (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (if m ≤ 2 * (ds.length + 1) - d then 1 else 0) + countReach m ds

/-- Reversed prefix list `[d^-(v_n), ..., d^-(v_1)]` of Jaco in-degrees for fast evaluation. -/
def jacoInDegreeRev : ℕ → List ℕ
  | 0 => []
  | n + 1 => let prev := jacoInDegreeRev n; countReach (n + 1) prev :: prev

private lemma jacoInDegreeRev_length (n : ℕ) : (jacoInDegreeRev n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [jacoInDegreeRev, ih]

private lemma countReach_eq_card (m : ℕ) :
    ∀ n (l : List ℕ), l.length = n →
      (∀ k, k < n → l[k]?.getD 0 = jacoInDegree (n - k)) →
      countReach m l =
        ((Finset.Ico 1 (n + 1)).filter (fun r ↦ m ≤ 2 * r - jacoInDegree r)).card
  | 0, [], _, _ => by simp [countReach]
  | n + 1, d :: ds, hlen, hget => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hd : d = jacoInDegree (n + 1) := by simpa using hget 0 (by omega)
    have hds : ∀ k, k < n → ds[k]?.getD 0 = jacoInDegree (n - k) := fun k hk ↦ by
      simpa [Nat.succ_sub_succ] using hget (k + 1) (by omega)
    have ih := countReach_eq_card m n ds hlen hds
    have hsplit :
        ((Finset.Ico 1 (n + 2)).filter (fun r ↦ m ≤ 2 * r - jacoInDegree r)).card =
          (if m ≤ 2 * (n + 1) - jacoInDegree (n + 1) then 1 else 0) +
            ((Finset.Ico 1 (n + 1)).filter (fun r ↦ m ≤ 2 * r - jacoInDegree r)).card := by
      have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · simp
    simp only [countReach, hlen, hd, ih, hsplit]

/-- Entry `k < n` of `jacoInDegreeRev n` equals `d^-(v_{n - k})`. -/
lemma jacoInDegreeRev_spec (n : ℕ) :
    ∀ k, k < n → (jacoInDegreeRev n)[k]?.getD 0 = jacoInDegree (n - k) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [jacoInDegreeRev, List.getElem?_cons_zero, Option.getD_some, Nat.sub_zero]
      rw [jacoInDegree_succ]
      exact countReach_eq_card (n + 1) n (jacoInDegreeRev n) (jacoInDegreeRev_length n) ih
    | succ k' => simpa [jacoInDegreeRev, Nat.succ_sub_succ] using ih k' (by omega)

private lemma jacoInDegree_eq_headD (n : ℕ) (hn : 1 ≤ n) :
    jacoInDegree n = (jacoInDegreeRev n).headD 0 := by
  have h0 := jacoInDegreeRev_spec n 0 (by omega)
  cases hl : jacoInDegreeRev n with
  | nil => have := jacoInDegreeRev_length n; rw [hl] at this; simp at this; omega
  | cons d ds => rw [hl] at h0; simpa using h0.symm

/-- Evaluates `d^-(v_{k+1})` as the head of `jacoInDegreeRev (k + 1)`. -/
lemma jacoInDegree_succ_eq_headD (k : ℕ) :
    jacoInDegree (k + 1) = (jacoInDegreeRev (k + 1)).headD 0 :=
  jacoInDegree_eq_headD (k + 1) (by omega)

private def primitiveHoleRevFrom : List ℕ → List ℕ
  | [] => []
  | [_] => [0]
  | d :: ds => let prev := primitiveHoleRevFrom ds; (prev.headD 0 + d.choose 2) :: prev

private lemma primitiveHoleRevFrom_spec :
    ∀ (n : ℕ) (l : List ℕ), l.length = n + 1 →
      (∀ k, k < n + 1 → l[k]?.getD 0 = jacoInDegree (n + 1 - k)) →
      (primitiveHoleRevFrom l).headD 0 = primitiveHoleNumber (jacoGraph (n + 1))
  | 0, [_], _, _ => by
    simp only [primitiveHoleRevFrom, List.headD_cons, primitiveHoleNumber_def]
    symm; rw [Finset.card_eq_zero]; ext s
    simp only [mem_primitiveHoleFinset_iff, SimpleGraph.isNClique_iff, Finset.notMem_empty,
      iff_false, not_and]
    intro _ hcard
    have hle : s.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ s
    simp at hle; omega
  | n + 1, d :: d' :: ds, hlen, hget => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hd : d = jacoInDegree (n + 2) := by simpa using hget 0 (by omega)
    have htail : ∀ k, k < n + 1 → (d' :: ds)[k]?.getD 0 = jacoInDegree (n + 1 - k) := fun k hk ↦ by
      simpa [Nat.succ_sub_succ] using hget (k + 1) (by omega)
    have ih := primitiveHoleRevFrom_spec n (d' :: ds) (by simp [hlen]) htail
    simp only [primitiveHoleRevFrom, List.headD_cons, ih, hd]
    rw [primitiveHoleNumber_jacoGraph_succ_choose (n + 1)]

private lemma primitiveHoleNumber_jacoGraph_eq_headD (n : ℕ) (hn : 1 ≤ n) :
    primitiveHoleNumber (jacoGraph n) = (primitiveHoleRevFrom (jacoInDegreeRev n)).headD 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  exact (primitiveHoleRevFrom_spec m (jacoInDegreeRev (m + 1))
    (jacoInDegreeRev_length (m + 1)) (jacoInDegreeRev_spec (m + 1))).symm

/-- Triple `(d^-(v_n), d^+(v_n), h(J*_n(1)))` tabulated in the adapted Fisher table
(`Paper-3-Revised.tex:345-419`). -/
def fisherTableEntry (n : ℕ) : ℕ × ℕ × ℕ :=
  (jacoInDegree n, jacoOutDegree n, primitiveHoleNumber (jacoGraph n))

private lemma fisherTableEntry_eq_fast (n : ℕ) (hn : 1 ≤ n) :
    fisherTableEntry n =
      ((jacoInDegreeRev n).headD 0,
       n - (jacoInDegreeRev n).headD 0,
       (primitiveHoleRevFrom (jacoInDegreeRev n)).headD 0) := by
  simp only [fisherTableEntry, jacoOutDegree_def, jacoInDegree_eq_headD n hn,
    primitiveHoleNumber_jacoGraph_eq_headD n hn]

/-- Projects `d^-(v_n)` from a `fisherTableEntry n` equality. -/
lemma jacoInDegree_of_fisher {n d1 d2 h : ℕ}
    (hf : fisherTableEntry n = (d1, d2, h)) : jacoInDegree n = d1 := by
  simp only [fisherTableEntry, Prod.mk.injEq] at hf; exact hf.1

/-- Projects `d^+(v_n)` from a `fisherTableEntry n` equality. -/
lemma jacoOutDegree_of_fisher {n d1 d2 h : ℕ}
    (hf : fisherTableEntry n = (d1, d2, h)) : jacoOutDegree n = d2 := by
  simp only [fisherTableEntry, Prod.mk.injEq] at hf; exact hf.2.1

/-- Projects `h(J*_n(1))` from a `fisherTableEntry n` equality. -/
lemma primitiveHoleNumber_of_fisher {n d1 d2 h : ℕ}
    (hf : fisherTableEntry n = (d1, d2, h)) : primitiveHoleNumber (jacoGraph n) = h := by
  simp only [fisherTableEntry, Prod.mk.injEq] at hf; exact hf.2.2

/-- Exact verification of all `35` rows (`1 ≤ n ≤ 35`) of the adapted Fisher table
(`Paper-3-Revised.tex:345-419`). -/
theorem adaptedFisherTable_values :
    fisherTableEntry 1 = (0, 1, 0) ∧ fisherTableEntry 2 = (1, 1, 0) ∧
    fisherTableEntry 3 = (1, 2, 0) ∧ fisherTableEntry 4 = (1, 3, 0) ∧
    fisherTableEntry 5 = (2, 3, 1) ∧ fisherTableEntry 6 = (2, 4, 2) ∧
    fisherTableEntry 7 = (3, 4, 5) ∧ fisherTableEntry 8 = (3, 5, 8) ∧
    fisherTableEntry 9 = (3, 6, 11) ∧ fisherTableEntry 10 = (4, 6, 17) ∧
    fisherTableEntry 11 = (4, 7, 23) ∧ fisherTableEntry 12 = (4, 8, 29) ∧
    fisherTableEntry 13 = (5, 8, 39) ∧ fisherTableEntry 14 = (5, 9, 49) ∧
    fisherTableEntry 15 = (6, 9, 64) ∧ fisherTableEntry 16 = (6, 10, 79) ∧
    fisherTableEntry 17 = (6, 11, 94) ∧ fisherTableEntry 18 = (7, 11, 115) ∧
    fisherTableEntry 19 = (7, 12, 136) ∧ fisherTableEntry 20 = (8, 12, 164) ∧
    fisherTableEntry 21 = (8, 13, 192) ∧ fisherTableEntry 22 = (8, 14, 220) ∧
    fisherTableEntry 23 = (9, 14, 256) ∧ fisherTableEntry 24 = (9, 15, 292) ∧
    fisherTableEntry 25 = (9, 16, 328) ∧ fisherTableEntry 26 = (10, 16, 373) ∧
    fisherTableEntry 27 = (10, 17, 418) ∧ fisherTableEntry 28 = (11, 17, 473) ∧
    fisherTableEntry 29 = (11, 18, 528) ∧ fisherTableEntry 30 = (11, 19, 583) ∧
    fisherTableEntry 31 = (12, 19, 649) ∧ fisherTableEntry 32 = (12, 20, 715) ∧
    fisherTableEntry 33 = (12, 21, 781) ∧ fisherTableEntry 34 = (13, 21, 859) ∧
    fisherTableEntry 35 = (13, 22, 937) := by
  repeat' (first | refine ⟨?_, ?_⟩ | (rw [fisherTableEntry_eq_fast _ (by omega)]; decide))

/-- Boundary counterexample for Theorem 4.2 (`\label{T-PHNUJG}`) at `n = 4`: the Jaconian vertex
of `J*_4(1)` is `v_3` (`2 * 3 - d^-(v_3) = 5 > 4`, not tight), where the formula gives `0` while
`h(J*_5(1)) - h(J*_4(1)) = 1`. -/
theorem jaconian_formula_counterexample_four :
    2 * 3 - jacoInDegree 3 = 5 ∧
    (∀ r < 3, 2 * r - jacoInDegree r < 4) ∧
    ∑ j ∈ Finset.Ico 1 (4 - 3), ((4 - 3) - j) = 0 ∧
    primitiveHoleNumber (jacoGraph 5) - primitiveHoleNumber (jacoGraph 4) = 1 := by
  have h1 : jacoInDegree 1 = 0 := jacoInDegree_one
  have h2 := jacoInDegree_of_fisher adaptedFisherTable_values.2.1
  have h3 := jacoInDegree_of_fisher adaptedFisherTable_values.2.2.1
  have hh4 := primitiveHoleNumber_of_fisher adaptedFisherTable_values.2.2.2.1
  have hh5 := primitiveHoleNumber_of_fisher adaptedFisherTable_values.2.2.2.2.1
  refine ⟨by omega, ?_, by simp, by omega⟩
  intro r hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    simp [jacoInDegree_zero, h1, h2]

/-! ### Scaling of Primitive Holes (Theorem 4.3) and Central Pythagorean Holes -/

/-- Bounds check helper showing `l * x - 1 < m` whenever `1 ≤ l`, `1 ≤ x ≤ k`, and `l * k ≤ m`. -/
lemma scale_index_lt {l x k m : ℕ} (hl : 1 ≤ l) (hx : 1 ≤ x) (hxk : x ≤ k)
    (hkm : l * k ≤ m) : l * x - 1 < m := by
  have h1 : 1 ≤ l * x := Nat.mul_pos hl hx
  have h2 : l * x ≤ l * k := Nat.mul_le_mul_left l hxk
  omega

/-- Theorem 4.3 (`\label{T-PHJG1}`, `Paper-3-Revised.tex:304-309`): for `1 ≤ l`, `1 ≤ i < j < k`,
and `l * k ≤ m`, whenever `(v_{li}, v_{lk})` is an edge of `J*_m(1)`, `{v_{li}, v_{lj}, v_{lk}}`
is a primitive hole of `J*_m(1)`. -/
theorem jacoGraph_primitiveHole_scale {l i j k m : ℕ} (hl : 1 ≤ l) (hi : 1 ≤ i) (hij : i < j)
    (hjk : j < k) (hkm : l * k ≤ m)
    (hadj : (jacoGraph m).Adj ⟨l * i - 1, scale_index_lt hl hi (by omega) hkm⟩
      ⟨l * k - 1, scale_index_lt hl (by omega) (le_refl k) hkm⟩) :
    ({⟨l * i - 1, scale_index_lt hl hi (by omega) hkm⟩,
      ⟨l * j - 1, scale_index_lt hl (by omega) (by omega) hkm⟩,
      ⟨l * k - 1, scale_index_lt hl (by omega) (le_refl k) hkm⟩} : Finset (Fin m)) ∈
      primitiveHoleFinset (jacoGraph m) := by
  have hli_pos : 1 ≤ l * i := Nat.mul_pos hl hi
  have hlj_pos : 1 ≤ l * j := Nat.mul_pos hl (by omega)
  have hlk_pos : 1 ≤ l * k := Nat.mul_pos hl (by omega)
  have hli_lj : l * i < l * j := Nat.mul_lt_mul_of_pos_left hij hl
  have hlj_lk : l * j < l * k := Nat.mul_lt_mul_of_pos_left hjk hl
  rw [jacoGraph_adj_iff, infJacoAdj_iff, infJacoAdj_iff] at hadj
  have hsub_li : l * i - 1 + 1 = l * i := by omega
  have hsub_lk : l * k - 1 + 1 = l * k := by omega
  have hreach_ik : l * k ≤ 2 * (l * i) - jacoInDegree (l * i) := by
    rcases hadj.2 with h1 | h2
    · dsimp at h1; rw [hsub_li, hsub_lk] at h1; omega
    · dsimp at h2; rw [hsub_li, hsub_lk] at h2; omega
  have hreach_jk : l * k ≤ 2 * (l * j) - jacoInDegree (l * j) := by
    have := jacoReach_strictMono hli_pos hli_lj; omega
  set u : Fin m := ⟨l * i - 1, scale_index_lt hl hi (by omega) hkm⟩
  set v : Fin m := ⟨l * j - 1, scale_index_lt hl (by omega) (by omega) hkm⟩
  set w : Fin m := ⟨l * k - 1, scale_index_lt hl (by omega) (le_refl k) hkm⟩
  have hu_val : u.1 + 1 = l * i := by dsimp [u]; omega
  have hv_val : v.1 + 1 = l * j := by dsimp [v]; omega
  have hw_val : w.1 + 1 = l * k := by dsimp [w]; omega
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have huw : u ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
  have hvw : v ≠ w := fun h ↦ by have := congrArg Fin.val h; omega
  have hadj_uv : (jacoGraph m).Adj u v := by
    rw [jacoGraph_adj_iff, infJacoAdj_iff, hu_val, hv_val]
    exact ⟨huv, Or.inl ⟨hli_pos, hli_lj, by omega⟩⟩
  have hadj_vw : (jacoGraph m).Adj v w := by
    rw [jacoGraph_adj_iff, infJacoAdj_iff, hv_val, hw_val]
    exact ⟨hvw, Or.inl ⟨hlj_pos, hlj_lk, hreach_jk⟩⟩
  have hadj_uw : (jacoGraph m).Adj u w := by
    rw [jacoGraph_adj_iff, infJacoAdj_iff, hu_val, hw_val]
    exact ⟨huw, Or.inl ⟨hli_pos, lt_trans hli_lj hlj_lk, hreach_ik⟩⟩
  rw [mem_primitiveHoleFinset_iff, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
    Set.Pairwise]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
    all_goals (rw [h1] at hxy ⊢; rw [h2] at hxy ⊢)
    all_goals first
      | exact (hxy rfl).elim | exact hadj_uv | exact hadj_uv.symm
      | exact hadj_uw | exact hadj_uw.symm | exact hadj_vw | exact hadj_vw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw]
    · simp [huv, huw]

end

end Papers.arxiv_1504_07714
