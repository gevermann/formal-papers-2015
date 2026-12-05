module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Wang, Carole Delporte-Gallet, Hugues
   Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec, "Beyond One Third Byzantine Failures",
   arXiv:1511.08232, https://arxiv.org/abs/1511.08232. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_08232.UpperBound
import Mathlib.Tactic.Linarith

/-!
# Resilience Lower Bounds and Tight Characterization (Theorem 2)

Formalizes Section 4 (`sec-lower-bound`), Appendix A (`app-omitted`), and the Santoro–Widmayer
corollary (Section 6, `main.tex:1038-1042`) of Wang, Delporte-Gallet, Fauconnier, Guerraoui, and
Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), under standard Lean axioms.

All lower-bound scenarios constructed here are **static** (`IsStaticScenarioWith`), so they prove
impossibility for both the dynamic model of Section 4 and the static model of Appendix D.

## Main results

* `Papers.arxiv_1511_08232.not_solvesBA_of_le_two_m_add_d_add_two_b`: Lemma 3 (`lemma-impsb1`,
  `main.tex:676-716`) — impossibility whenever `n ≤ 2m + d + 2b` (with `m, d > 0`, `n ≥ 2`).
* `Papers.arxiv_1511_08232.not_solvesBA_of_le_two_d_add_m_add_two_b`: Lemma 4 (`lemma-impsb2`,
  `main.tex:718-721` and Appendix A `main.tex:1057-1091`) — impossibility whenever
  `n ≤ 2d + m + 2b` (with `m, d > 0`, `n ≥ 2`).
* `Papers.arxiv_1511_08232.not_solvesBA_of_le_three_b`: Lamport–Shostak–Pease `n ≤ 3b`
  impossibility for `n ≥ 3`.
* `Papers.arxiv_1511_08232.solvableBA_iff`: **Theorem 2 (`thm-bound`, `main.tex:729-732`)** —
  for `n ≥ 3`, `[Nontrivial V]`, and the paper's convention `m = 0 ↔ d = 0`, Byzantine agreement
  is solvable in an `(n, m, d, b)`-system if and only if
  `n > max {2m + d, 2d + m, b} + 2b`.
* `Papers.arxiv_1511_08232.santoro_widmayer_impossibility`: Section 6 corollary
  (`main.tex:1038-1042`) for `m = ⌈(n - 1) / 2⌉`, `d = 1`, `b = 0`.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Finite-set partition helpers -/

section Partitions

private structure Partition5 (P : Type*) (p₀ : P) (a₁ a₂ a₃ a₄ a₅ : ℕ) where
  G : Finset P
  H : Finset P
  I : Finset P
  J : Finset P
  K : Finset P
  mem_G : p₀ ∈ G
  nonempty_K : K.Nonempty
  card_G : G.card ≤ a₁
  card_H : H.card ≤ a₂
  card_I : I.card ≤ a₃
  card_J : J.card ≤ a₄
  card_K : K.card ≤ a₅
  disj_GH : Disjoint G H
  disj_GI : Disjoint G I
  disj_GJ : Disjoint G J
  disj_GK : Disjoint G K
  disj_HI : Disjoint H I
  disj_HJ : Disjoint H J
  disj_HK : Disjoint H K
  disj_IJ : Disjoint I J
  disj_IK : Disjoint I K
  disj_JK : Disjoint J K
  cover : ∀ x : P, x ∈ G ∨ x ∈ H ∨ x ∈ I ∨ x ∈ J ∨ x ∈ K

private lemma exists_partition5 {P : Type*} [Fintype P] (p₀ : P)
    {a₁ a₂ a₃ a₄ a₅ : ℕ} (ha₁ : 1 ≤ a₁) (ha₅ : 1 ≤ a₅) (hn2 : 2 ≤ Fintype.card P)
    (hsum : Fintype.card P ≤ a₁ + a₂ + a₃ + a₄ + a₅) :
    Nonempty (Partition5 P p₀ a₁ a₂ a₃ a₄ a₅) := by
  classical
  let L : List P := (Finset.univ.erase p₀).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLlen : L.length = Fintype.card P - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hLmem : ∀ x : P, x ∈ L ↔ x ≠ p₀ := fun x ↦ by
    simp [L]
  cases hL : L with
  | nil =>
    rw [hL] at hLlen
    simp at hLlen
    omega
  | cons k₀ rest =>
    rw [hL] at hLnodup hLlen hLmem
    have hk₀ne : k₀ ≠ p₀ := (hLmem k₀).mp (by simp)
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hLnodup).2
    have hk₀_not_rest : k₀ ∉ rest := (List.nodup_cons.mp hLnodup).1
    have hp₀_not_rest : p₀ ∉ rest := fun hp ↦ (hLmem p₀).mp (by simp [hp]) rfl
    let c₁ := a₁ - 1
    let c₂ := a₂
    let c₃ := a₃
    let c₄ := a₄
    let s₁ := rest.take c₁
    let r₁ := rest.drop c₁
    let s₂ := r₁.take c₂
    let r₂ := r₁.drop c₂
    let s₃ := r₂.take c₃
    let r₃ := r₂.drop c₃
    let s₄ := r₃.take c₄
    let s₅ := r₃.drop c₄
    have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by
      simp only [s₁, r₁, s₂, r₂, s₃, r₃, s₄, s₅, List.take_append_drop]
    have hnodup_all : (p₀ :: k₀ :: (s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))))).Nodup := by
      rw [← hcat]
      refine List.nodup_cons.mpr ⟨?_, hLnodup⟩
      simp [hk₀ne.symm, hp₀_not_rest]
    have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅)))).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnodup_all).2).2
    have hs12 : ∀ x, x ∈ s₁ → x ∉ s₂ := fun x hx1 hx2 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx2]) rfl
    have hs13 : ∀ x, x ∈ s₁ → x ∉ s₃ := fun x hx1 hx3 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx3]) rfl
    have hs14 : ∀ x, x ∈ s₁ → x ∉ s₄ := fun x hx1 hx4 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx4]) rfl
    have hs15 : ∀ x, x ∈ s₁ → x ∉ s₅ := fun x hx1 hx5 ↦
      (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx5]) rfl
    have hnd2 : (s₂ ++ (s₃ ++ (s₄ ++ s₅))).Nodup := (List.nodup_append.mp hnd1).2.1
    have hs23 : ∀ x, x ∈ s₂ → x ∉ s₃ := fun x hx2 hx3 ↦
      (List.nodup_append.mp hnd2).2.2 x hx2 x (by simp [hx3]) rfl
    have hs24 : ∀ x, x ∈ s₂ → x ∉ s₄ := fun x hx2 hx4 ↦
      (List.nodup_append.mp hnd2).2.2 x hx2 x (by simp [hx4]) rfl
    have hs25 : ∀ x, x ∈ s₂ → x ∉ s₅ := fun x hx2 hx5 ↦
      (List.nodup_append.mp hnd2).2.2 x hx2 x (by simp [hx5]) rfl
    have hnd3 : (s₃ ++ (s₄ ++ s₅)).Nodup := (List.nodup_append.mp hnd2).2.1
    have hs34 : ∀ x, x ∈ s₃ → x ∉ s₄ := fun x hx3 hx4 ↦
      (List.nodup_append.mp hnd3).2.2 x hx3 x (by simp [hx4]) rfl
    have hs35 : ∀ x, x ∈ s₃ → x ∉ s₅ := fun x hx3 hx5 ↦
      (List.nodup_append.mp hnd3).2.2 x hx3 x (by simp [hx5]) rfl
    have hnd4 : (s₄ ++ s₅).Nodup := (List.nodup_append.mp hnd3).2.1
    have hs45 : ∀ x, x ∈ s₄ → x ∉ s₅ := fun x hx4 hx5 ↦
      (List.nodup_append.mp hnd4).2.2 x hx4 x hx5 rfl
    have hp₀_not_s : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ ∧ p₀ ∉ s₄ ∧ p₀ ∉ s₅ := by
      have : p₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by rwa [← hcat]
      simpa [not_or] using this
    have hk₀_not_s : k₀ ∉ s₁ ∧ k₀ ∉ s₂ ∧ k₀ ∉ s₃ ∧ k₀ ∉ s₄ ∧ k₀ ∉ s₅ := by
      have : k₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by rwa [← hcat]
      simpa [not_or] using this
    refine ⟨{
      G := insert p₀ s₁.toFinset
      H := s₂.toFinset
      I := s₃.toFinset
      J := s₄.toFinset
      K := insert k₀ s₅.toFinset
      mem_G := Finset.mem_insert_self _ _
      nonempty_K := ⟨k₀, Finset.mem_insert_self _ _⟩
      card_G := by
        have h1 := Finset.card_insert_le p₀ s₁.toFinset
        have h2 := List.toFinset_card_le s₁
        have h3 : s₁.length ≤ c₁ := List.length_take_le _ _
        omega
      card_H := (List.toFinset_card_le s₂).trans (List.length_take_le _ _)
      card_I := (List.toFinset_card_le s₃).trans (List.length_take_le _ _)
      card_J := (List.toFinset_card_le s₄).trans (List.length_take_le _ _)
      card_K := by
        have h1 := Finset.card_insert_le k₀ s₅.toFinset
        have h2 := List.toFinset_card_le s₅
        have h3 : s₅.length = rest.length - (c₁ + c₂ + (c₃ + c₄)) := by
          simp [s₅, r₃, r₂, r₁]
        simp only [List.length_cons] at hLlen
        omega
      disj_GH := Finset.disjoint_left.mpr fun x hxG hxH ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxG hxH
        rcases hxG with rfl | hx1
        · exact hp₀_not_s.2.1 hxH
        · exact hs12 x hx1 hxH
      disj_GI := Finset.disjoint_left.mpr fun x hxG hxI ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxG hxI
        rcases hxG with rfl | hx1
        · exact hp₀_not_s.2.2.1 hxI
        · exact hs13 x hx1 hxI
      disj_GJ := Finset.disjoint_left.mpr fun x hxG hxJ ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxG hxJ
        rcases hxG with rfl | hx1
        · exact hp₀_not_s.2.2.2.1 hxJ
        · exact hs14 x hx1 hxJ
      disj_GK := Finset.disjoint_left.mpr fun x hxG hxK ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxG hxK
        rcases hxG with rfl | hx1 <;> rcases hxK with rfl | hx5
        · exact hk₀ne rfl
        · exact hp₀_not_s.2.2.2.2 hx5
        · exact hk₀_not_s.1 hx1
        · exact hs15 x hx1 hx5
      disj_HI := Finset.disjoint_left.mpr fun x hxH hxI ↦
        hs23 x (List.mem_toFinset.mp hxH) (List.mem_toFinset.mp hxI)
      disj_HJ := Finset.disjoint_left.mpr fun x hxH hxJ ↦
        hs24 x (List.mem_toFinset.mp hxH) (List.mem_toFinset.mp hxJ)
      disj_HK := Finset.disjoint_left.mpr fun x hxH hxK ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxH hxK
        rcases hxK with rfl | hx5
        · exact hk₀_not_s.2.1 hxH
        · exact hs25 x hxH hx5
      disj_IJ := Finset.disjoint_left.mpr fun x hxI hxJ ↦
        hs34 x (List.mem_toFinset.mp hxI) (List.mem_toFinset.mp hxJ)
      disj_IK := Finset.disjoint_left.mpr fun x hxI hxK ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxI hxK
        rcases hxK with rfl | hx5
        · exact hk₀_not_s.2.2.1 hxI
        · exact hs35 x hxI hx5
      disj_JK := Finset.disjoint_left.mpr fun x hxJ hxK ↦ by
        simp only [Finset.mem_insert, List.mem_toFinset] at hxJ hxK
        rcases hxK with rfl | hx5
        · exact hk₀_not_s.2.2.2.1 hxJ
        · exact hs45 x hxJ hx5
      cover := fun x ↦ by
        by_cases hxp : x = p₀
        · exact Or.inl (by simp [hxp])
        · have hxL : x ∈ k₀ :: rest := (hLmem x).mpr hxp
          rcases List.mem_cons.mp hxL with rfl | hxr
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
          · rw [hcat] at hxr
            simp only [List.mem_append] at hxr
            rcases hxr with h1 | h2 | h3 | h4 | h5
            · exact Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
            · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
            · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h3)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h4))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr
                (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h5)))))
    }⟩

private structure Partition3 (P : Type*) (p₀ : P) (b : ℕ) where
  A : Finset P
  B : Finset P
  C : Finset P
  mem_A : p₀ ∈ A
  nonempty_B : B.Nonempty
  nonempty_C : C.Nonempty
  card_A : A.card ≤ b
  card_B : B.card ≤ b
  card_C : C.card ≤ b
  disj_AB : Disjoint A B
  disj_AC : Disjoint A C
  disj_BC : Disjoint B C
  cover : ∀ x : P, x ∈ A ∨ x ∈ B ∨ x ∈ C

private lemma exists_partition3 {P : Type*} [Fintype P] (p₀ : P)
    {b : ℕ} (hn3 : 3 ≤ Fintype.card P) (hsum : Fintype.card P ≤ 3 * b) :
    Nonempty (Partition3 P p₀ b) := by
  classical
  let L : List P := (Finset.univ.erase p₀).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLlen : L.length = Fintype.card P - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hLmem : ∀ x : P, x ∈ L ↔ x ≠ p₀ := fun x ↦ by simp [L]
  cases hL : L with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons b₀ tl =>
    cases htl : tl with
    | nil => rw [hL, htl] at hLlen; simp at hLlen; omega
    | cons c₀ rest =>
      rw [hL, htl] at hLnodup hLlen hLmem
      have hb₀ne : b₀ ≠ p₀ := (hLmem b₀).mp (by simp)
      have hc₀ne : c₀ ≠ p₀ := (hLmem c₀).mp (by simp)
      have hbc : b₀ ≠ c₀ := fun h ↦ (List.nodup_cons.mp hLnodup).1 (by simp [h])
      have hb₀_not_rest : b₀ ∉ rest := fun h ↦ (List.nodup_cons.mp hLnodup).1 (by simp [h])
      have hc₀_not_rest : c₀ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hLnodup).2).1
      have hp₀_not_rest : p₀ ∉ rest := fun hp ↦ (hLmem p₀).mp (by simp [hp]) rfl
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hLnodup).2).2
      let c := b - 1
      let s₁ := rest.take c
      let r₁ := rest.drop c
      let s₂ := r₁.take c
      let s₃ := r₁.drop c
      have hcat : rest = s₁ ++ (s₂ ++ s₃) := by simp only [s₁, r₁, s₂, s₃, List.take_append_drop]
      have hnd1 : (s₁ ++ (s₂ ++ s₃)).Nodup := by rwa [← hcat]
      have hnd2 : (s₂ ++ s₃).Nodup := (List.nodup_append.mp hnd1).2.1
      have hs12 : ∀ x, x ∈ s₁ → x ∉ s₂ := fun x hx1 hx2 ↦
        (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx2]) rfl
      have hs13 : ∀ x, x ∈ s₁ → x ∉ s₃ := fun x hx1 hx3 ↦
        (List.nodup_append.mp hnd1).2.2 x hx1 x (by simp [hx3]) rfl
      have hs23 : ∀ x, x ∈ s₂ → x ∉ s₃ := fun x hx2 hx3 ↦
        (List.nodup_append.mp hnd2).2.2 x hx2 x hx3 rfl
      have hp_not : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ := by
        have : p₀ ∉ s₁ ++ (s₂ ++ s₃) := by rwa [← hcat]
        simpa [not_or] using this
      have hb_not : b₀ ∉ s₁ ∧ b₀ ∉ s₂ ∧ b₀ ∉ s₃ := by
        have : b₀ ∉ s₁ ++ (s₂ ++ s₃) := by rwa [← hcat]
        simpa [not_or] using this
      have hc_not : c₀ ∉ s₁ ∧ c₀ ∉ s₂ ∧ c₀ ∉ s₃ := by
        have : c₀ ∉ s₁ ++ (s₂ ++ s₃) := by rwa [← hcat]
        simpa [not_or] using this
      refine ⟨{
        A := insert p₀ s₁.toFinset
        B := insert b₀ s₂.toFinset
        C := insert c₀ s₃.toFinset
        mem_A := Finset.mem_insert_self _ _
        nonempty_B := ⟨b₀, Finset.mem_insert_self _ _⟩
        nonempty_C := ⟨c₀, Finset.mem_insert_self _ _⟩
        card_A := by
          have h1 := Finset.card_insert_le p₀ s₁.toFinset
          have h2 := List.toFinset_card_le s₁
          have h3 : s₁.length ≤ c := List.length_take_le _ _
          omega
        card_B := by
          have h1 := Finset.card_insert_le b₀ s₂.toFinset
          have h2 := List.toFinset_card_le s₂
          have h3 : s₂.length ≤ c := List.length_take_le _ _
          omega
        card_C := by
          have h1 := Finset.card_insert_le c₀ s₃.toFinset
          have h2 := List.toFinset_card_le s₃
          have h3 : s₃.length = rest.length - (c + c) := by simp [s₃, r₁]
          simp only [List.length_cons] at hLlen
          omega
        disj_AB := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          simp only [Finset.mem_insert, List.mem_toFinset] at hxA hxB
          rcases hxA with rfl | h1 <;> rcases hxB with rfl | h2
          · exact hb₀ne rfl
          · exact hp_not.2.1 h2
          · exact hb_not.1 h1
          · exact hs12 x h1 h2
        disj_AC := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
          simp only [Finset.mem_insert, List.mem_toFinset] at hxA hxC
          rcases hxA with rfl | h1 <;> rcases hxC with rfl | h3
          · exact hc₀ne rfl
          · exact hp_not.2.2 h3
          · exact hc_not.1 h1
          · exact hs13 x h1 h3
        disj_BC := Finset.disjoint_left.mpr fun x hxB hxC ↦ by
          simp only [Finset.mem_insert, List.mem_toFinset] at hxB hxC
          rcases hxB with rfl | h2 <;> rcases hxC with rfl | h3
          · exact hbc rfl
          · exact hb_not.2.2 h3
          · exact hc_not.2.1 h2
          · exact hs23 x h2 h3
        cover := fun x ↦ by
          by_cases hxp : x = p₀
          · exact Or.inl (by simp [hxp])
          · have hxL : x ∈ b₀ :: c₀ :: rest := (hLmem x).mpr hxp
            rcases List.mem_cons.mp hxL with rfl | hx2
            · exact Or.inr (Or.inl (by simp))
            · rcases List.mem_cons.mp hx2 with rfl | hxr
              · exact Or.inr (Or.inr (by simp))
              · rw [hcat] at hxr
                simp only [List.mem_append] at hxr
                rcases hxr with h1 | h2 | h3
                · exact Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
                · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2)))
                · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h3)))
      }⟩

end Partitions

/-! ### Indistinguishability scenarios for Lemmas 3, 4, and `n ≤ 3b` -/

section StaticIndistinguishability

private def foldPair {P V : Type*} (step : P → P → V × V → V × V) :
    P → V × V → List P → V × V
  | _, ab, [] => ab
  | x, ab, p :: rest => foldPair step p (step x p ab) rest

private lemma foldPair_append_singleton {P V : Type*} (step : P → P → V × V → V × V) :
    ∀ (u : List P) (x : P) (ab : V × V) (p : P),
      foldPair step x ab (u ++ [p]) = step (lastProc x u) p (foldPair step x ab u)
  | [], _, _, _ => rfl
  | a :: rest, x, ab, p => by
    simp only [List.cons_append, foldPair]
    rw [foldPair_append_singleton step rest a (step x a ab) p]
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)]

private def foldTriple {P V : Type*} (step : P → P → V × V × V → V × V × V) :
    P → V × V × V → List P → V × V × V
  | _, abc, [] => abc
  | x, abc, p :: rest => foldTriple step p (step x p abc) rest

private lemma foldTriple_append_singleton {P V : Type*} (step : P → P → V × V × V → V × V × V) :
    ∀ (u : List P) (x : P) (abc : V × V × V) (p : P),
      foldTriple step x abc (u ++ [p]) = step (lastProc x u) p (foldTriple step x abc u)
  | [], _, _, _ => rfl
  | a :: rest, x, abc, p => by
    simp only [List.cons_append, foldTriple]
    rw [foldTriple_append_singleton step rest a (step x a abc) p]
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp [lastProc, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)]

/-- Static indistinguishability pair for Lemma 3 (`lemma-impsb1`, `main.tex:676-716`):
constructs two static `(n, m, d, b)`-scenarios `α, β` with `α [] = v₀`, `β [] = v₁`, `p₀`
non-Byzantine in both, and a process `k₀` non-Byzantine in both whose full infinite views agree
(`α (u ++ [k₀]) = β (u ++ [k₀])` for every `u`). -/
theorem exists_static_indist_two_m_add_d_add_two_b {P V : Type*} [Fintype P] (p₀ : P)
    {m d b : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 2 * m + d + 2 * b) (v₀ v₁ : V) :
    ∃ (B₁ D₁ B₂ D₂ : Finset P) (T₁ T₂ : P → Finset P) (α β : Scenario P V) (k₀ : P),
      p₀ ∉ B₁ ∧ p₀ ∉ B₂ ∧ k₀ ∉ B₁ ∧ k₀ ∉ B₂ ∧
      α [] = v₀ ∧ β [] = v₁ ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ m d b k B₁ D₁ T₁ α) ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ m d b k B₂ D₂ T₂ β) ∧
      (∀ u : List P, α (u ++ [k₀]) = β (u ++ [k₀])) := by
  classical
  obtain ⟨P5⟩ := exists_partition5 p₀ (a₁ := m) (a₂ := m) (a₃ := b) (a₄ := b) (a₅ := d)
    hm hd hn2 (by omega)
  obtain ⟨k₀, hk₀K⟩ := P5.nonempty_K
  let step : P → P → V × V → V × V := fun x p ab ↦
    if x ∈ P5.G then (ab.1, if p ∈ P5.K then ab.1 else ab.2)
    else if x ∈ P5.H then (if p ∈ P5.K then ab.2 else ab.1, ab.2)
    else if x ∈ P5.I then (ab.1, ab.1)
    else if x ∈ P5.J then (ab.2, ab.2)
    else (ab.1, ab.2)
  let pair : List P → V × V := fun u ↦ foldPair step p₀ (v₀, v₁) u
  let α : Scenario P V := fun u ↦ (pair u).1
  let β : Scenario P V := fun u ↦ (pair u).2
  have hstep : ∀ (u : List P) (p : P), pair (u ++ [p]) = step (lastProc p₀ u) p (pair u) :=
    fun u p ↦ foldPair_append_singleton step u p₀ (v₀, v₁) p
  have hnot_in_G_of : ∀ {x}, x ∈ P5.H → x ∉ P5.G := fun hx hG ↦
    Finset.disjoint_left.mp P5.disj_GH hG hx
  have hnot_in_I : ∀ {x}, x ∈ P5.I → x ∉ P5.G ∧ x ∉ P5.H := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GI hG hx,
      fun hH ↦ Finset.disjoint_left.mp P5.disj_HI hH hx⟩
  have hnot_in_J : ∀ {x}, x ∈ P5.J → x ∉ P5.G ∧ x ∉ P5.H ∧ x ∉ P5.I := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GJ hG hx,
      fun hH ↦ Finset.disjoint_left.mp P5.disj_HJ hH hx,
      fun hI ↦ Finset.disjoint_left.mp P5.disj_IJ hI hx⟩
  have hnot_in_K : ∀ {x}, x ∈ P5.K → x ∉ P5.G ∧ x ∉ P5.H ∧ x ∉ P5.I ∧ x ∉ P5.J := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GK hG hx,
      fun hH ↦ Finset.disjoint_left.mp P5.disj_HK hH hx,
      fun hI ↦ Finset.disjoint_left.mp P5.disj_IK hI hx,
      fun hJ ↦ Finset.disjoint_left.mp P5.disj_JK hJ hx⟩
  have hind : ∀ (u : List P), ∀ k ∈ P5.K, α (u ++ [k]) = β (u ++ [k]) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro k hk
      simp only [List.nil_append, α, β, pair, foldPair, step, P5.mem_G, hk, ↓reduceIte]
    | append_singleton u' x ih =>
      intro k hk
      dsimp only [α, β]
      rw [hstep (u' ++ [x]) k, lastProc_append_singleton]
      dsimp only [step]
      rcases P5.cover x with hxG | hxH | hxI | hxJ | hxK
      · simp [hxG, hk]
      · simp [hnot_in_G_of hxH, hxH, hk]
      · have h := hnot_in_I hxI; simp [h.1, h.2, hxI]
      · have h := hnot_in_J hxJ; simp [h.1, h.2.1, h.2.2, hxJ]
      · have h := hnot_in_K hxK
        simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, ↓reduceIte]
        exact ih x hxK
  refine ⟨P5.J, P5.H, P5.I, P5.G, fun _ ↦ P5.K, fun _ ↦ P5.K, α, β, k₀,
    Finset.disjoint_left.mp P5.disj_GJ P5.mem_G,
    Finset.disjoint_left.mp P5.disj_GI P5.mem_G,
    Finset.disjoint_right.mp P5.disj_JK hk₀K,
    Finset.disjoint_right.mp P5.disj_IK hk₀K, rfl, rfl, ?_, ?_, ?_⟩
  · intro k
    refine ⟨P5.disj_HJ.symm, P5.card_J, P5.card_H, fun _ _ ↦ P5.card_K, ?_, ?_⟩
    · intro u _ hxJ hxH q
      simp only [α, hstep, step]
      rcases P5.cover (lastProc p₀ u) with hxG | hxH' | hxI | hxJ' | hxK
      · simp [hxG]
      · exact absurd hxH' hxH
      · have h := hnot_in_I hxI; simp [h.1, h.2, hxI]
      · exact absurd hxJ' hxJ
      · have h := hnot_in_K hxK; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · intro u _ hxH q hqK
      simp only [α, hstep, step, hnot_in_G_of hxH, hxH, hqK, ↓reduceIte]
  · intro k
    refine ⟨P5.disj_GI.symm, P5.card_I, P5.card_G, fun _ _ ↦ P5.card_K, ?_, ?_⟩
    · intro u _ hxI hxG q
      simp only [β, hstep, step]
      rcases P5.cover (lastProc p₀ u) with hxG' | hxH | hxI' | hxJ | hxK
      · exact absurd hxG' hxG
      · simp [hnot_in_G_of hxH, hxH]
      · exact absurd hxI' hxI
      · have h := hnot_in_J hxJ; simp [h.1, h.2.1, h.2.2, hxJ]
      · have h := hnot_in_K hxK; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · intro u _ hxG q hqK
      simp only [β, hstep, step, hxG, hqK, ↓reduceIte]
  · intro u
    exact hind u k₀ hk₀K

/-- **Lemma 3 (`lemma-impsb1`, `main.tex:676-716`)**: if `m, d ≥ 1`, `n ≥ 2`, `n ≤ 2m + d + 2b`,
and `|V| ≥ 2`, then no finite-round algorithm solves Byzantine agreement in an
`(n, m, d, b)`-system. -/
theorem not_solvesBA_of_le_two_m_add_d_add_two_b {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d b k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 2 * m + d + 2 * b) (F : Algorithm P V k) :
    ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨B₁, D₁, B₂, D₂, T₁, T₂, α, β, k₀, hp₁, hp₂, hk₁, hk₂, hα0, hβ0, hαs, hβs, heq⟩ :=
    exists_static_indist_two_m_add_d_add_two_b p₀ hm hd hn2 hle v₀ v₁
  have hv₁ : F k₀ (viewOf α k k₀) = v₀ := by
    simpa [hα0] using hsol.validity α B₁ D₁ (hαs k).toDynamic hp₁ k₀ hk₁
  have hv₂ : F k₀ (viewOf β k k₀) = v₁ := by
    simpa [hβ0] using hsol.validity β B₂ D₂ (hβs k).toDynamic hp₂ k₀ hk₂
  have hview : viewOf α k k₀ = viewOf β k k₀ := by
    funext u _
    exact heq u
  rw [hview, hv₂] at hv₁
  exact hne hv₁.symm

/-- Static indistinguishability pair for Lemma 4 (`lemma-impsb2`, Appendix A `main.tex:1057-1091`):
constructs two static `(n, m, d, b)`-scenarios `α, β` with `α [] = v₀`, `β [] = v₁`, `p₀`
non-Byzantine in both, and a process `h₀` non-Byzantine in both whose full views agree. -/
theorem exists_static_indist_two_d_add_m_add_two_b {P V : Type*} [Fintype P] (p₀ : P)
    {m d b : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 2 * d + m + 2 * b) (v₀ v₁ : V) :
    ∃ (B₁ D₁ B₂ D₂ : Finset P) (T₁ T₂ : P → Finset P) (α β : Scenario P V) (h₀ : P),
      p₀ ∉ B₁ ∧ p₀ ∉ B₂ ∧ h₀ ∉ B₁ ∧ h₀ ∉ B₂ ∧
      α [] = v₀ ∧ β [] = v₁ ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ m d b k B₁ D₁ T₁ α) ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ m d b k B₂ D₂ T₂ β) ∧
      (∀ u : List P, α (u ++ [h₀]) = β (u ++ [h₀])) := by
  classical
  -- Map Appendix A's (G, I, J, K, H) onto Partition5's (G, H, I, J, K) with sizes (m, d, b, b, d):
  -- P5.G = G (size ≤ m, contains p₀), P5.H = I (size ≤ d), P5.I = J (size ≤ b),
  -- P5.J = K (size ≤ b), P5.K = H (size ≤ d, nonempty).
  obtain ⟨P5⟩ := exists_partition5 p₀ (a₁ := m) (a₂ := d) (a₃ := b) (a₄ := b) (a₅ := d)
    hm hd hn2 (by omega)
  obtain ⟨h₀, hh₀⟩ := P5.nonempty_K
  let G := P5.G
  let Iset := P5.H
  let Jset := P5.I
  let Kset := P5.J
  let Hset := P5.K
  let step : P → P → V × V → V × V := fun x p ab ↦
    if x ∈ G then (if p ∈ Hset then ab.2 else ab.1, if p ∈ Iset then ab.1 else ab.2)
    else if x ∈ Jset then (ab.2, ab.2)
    else if x ∈ Kset then (ab.1, ab.1)
    else (ab.1, ab.2)
  let pair : List P → V × V := fun u ↦ foldPair step p₀ (v₀, v₁) u
  let α : Scenario P V := fun u ↦ (pair u).1
  let β : Scenario P V := fun u ↦ (pair u).2
  have hstep : ∀ (u : List P) (p : P), pair (u ++ [p]) = step (lastProc p₀ u) p (pair u) :=
    fun u p ↦ foldPair_append_singleton step u p₀ (v₀, v₁) p
  have hnot_G_of_J : ∀ {x}, x ∈ Jset → x ∉ G := fun hx hG ↦
    Finset.disjoint_left.mp P5.disj_GI hG hx
  have hnot_G_J_of_K : ∀ {x}, x ∈ Kset → x ∉ G ∧ x ∉ Jset := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GJ hG hx,
      fun hJ ↦ Finset.disjoint_left.mp P5.disj_IJ hJ hx⟩
  have hnot_G_J_K_of_I : ∀ {x}, x ∈ Iset → x ∉ G ∧ x ∉ Jset ∧ x ∉ Kset := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GH hG hx,
      fun hJ ↦ Finset.disjoint_left.mp P5.disj_HI hx hJ,
      fun hK ↦ Finset.disjoint_left.mp P5.disj_HJ hx hK⟩
  have hnot_G_J_K_of_H : ∀ {x}, x ∈ Hset → x ∉ G ∧ x ∉ Jset ∧ x ∉ Kset := fun hx ↦
    ⟨fun hG ↦ Finset.disjoint_left.mp P5.disj_GK hG hx,
      fun hJ ↦ Finset.disjoint_left.mp P5.disj_IK hJ hx,
      fun hK ↦ Finset.disjoint_left.mp P5.disj_JK hK hx⟩
  have hind : ∀ (u : List P), ∀ r, r ∈ Hset ∨ r ∈ Iset → α (u ++ [r]) = β (u ++ [r]) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro r hr
      simp only [List.nil_append, α, β, pair, foldPair, step, G, P5.mem_G, ↓reduceIte]
      rcases hr with hrH | hrI
      · have hrnI : r ∉ Iset := Finset.disjoint_right.mp P5.disj_HK hrH
        simp [hrH, hrnI]
      · have hrnH : r ∉ Hset := Finset.disjoint_left.mp P5.disj_HK hrI
        simp [hrI, hrnH]
    | append_singleton u' x ih =>
      intro r hr
      dsimp only [α, β]
      rw [hstep (u' ++ [x]) r, lastProc_append_singleton]
      dsimp only [step]
      rcases P5.cover x with hxG | hxI | hxJ | hxK | hxH
      · simp only [G, hxG, ↓reduceIte]
        rcases hr with hrH | hrI
        · have hrnI : r ∉ Iset := Finset.disjoint_right.mp P5.disj_HK hrH
          simp [hrH, hrnI]
        · have hrnH : r ∉ Hset := Finset.disjoint_left.mp P5.disj_HK hrI
          simp [hrI, hrnH]
      · have h := hnot_G_J_K_of_I hxI
        simp only [h.1, h.2.1, h.2.2, ↓reduceIte]
        exact ih x (Or.inr hxI)
      · have hxJ' : x ∈ Jset := hxJ
        simp [hnot_G_of_J hxJ', hxJ']
      · have hxK' : x ∈ Kset := hxK
        have h := hnot_G_J_of_K hxK'
        simp [h.1, h.2, hxK']
      · have h := hnot_G_J_K_of_H hxH
        simp only [h.1, h.2.1, h.2.2, ↓reduceIte]
        exact ih x (Or.inl hxH)
  refine ⟨Jset, G, Kset, G, fun _ ↦ Hset, fun _ ↦ Iset, α, β, h₀,
    Finset.disjoint_left.mp P5.disj_GI P5.mem_G,
    Finset.disjoint_left.mp P5.disj_GJ P5.mem_G,
    Finset.disjoint_right.mp P5.disj_IK hh₀,
    Finset.disjoint_right.mp P5.disj_JK hh₀, rfl, rfl, ?_, ?_, ?_⟩
  · intro k
    refine ⟨P5.disj_GI.symm, P5.card_I, P5.card_G, fun _ _ ↦ P5.card_K, ?_, ?_⟩
    · intro u _ hxJ hxG q
      simp only [α, hstep, step]
      rcases P5.cover (lastProc p₀ u) with hxG' | hxI | hxJ' | hxK | hxH
      · exact absurd hxG' hxG
      · have h := hnot_G_J_K_of_I hxI; simp [h.1, h.2.1, h.2.2]
      · exact absurd hxJ' hxJ
      · have hxK' : lastProc p₀ u ∈ Kset := hxK
        have h := hnot_G_J_of_K hxK'
        simp [h.1, h.2, hxK']
      · have h := hnot_G_J_K_of_H hxH; simp [h.1, h.2.1, h.2.2]
    · intro u _ hxG q hqH
      simp only [α, hstep, step, hxG, hqH, ↓reduceIte]
  · intro k
    refine ⟨P5.disj_GJ.symm, P5.card_J, P5.card_G, fun _ _ ↦ P5.card_H, ?_, ?_⟩
    · intro u _ hxK hxG q
      simp only [β, hstep, step]
      rcases P5.cover (lastProc p₀ u) with hxG' | hxI | hxJ | hxK' | hxH
      · exact absurd hxG' hxG
      · have h := hnot_G_J_K_of_I hxI; simp [h.1, h.2.1, h.2.2]
      · have hxJ' : lastProc p₀ u ∈ Jset := hxJ
        simp [hnot_G_of_J hxJ', hxJ']
      · exact absurd hxK' hxK
      · have h := hnot_G_J_K_of_H hxH; simp [h.1, h.2.1, h.2.2]
    · intro u _ hxG q hqI
      simp only [β, hstep, step, hxG, hqI, ↓reduceIte]
  · intro u
    exact hind u h₀ (Or.inl hh₀)

/-- **Lemma 4 (`lemma-impsb2`, `main.tex:718-721` and Appendix A `main.tex:1057-1091`)**:
if `m, d ≥ 1`, `n ≥ 2`, `n ≤ 2d + m + 2b`, and `|V| ≥ 2`, then no finite-round algorithm solves
Byzantine agreement in an `(n, m, d, b)`-system. -/
theorem not_solvesBA_of_le_two_d_add_m_add_two_b {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d b k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 2 * d + m + 2 * b) (F : Algorithm P V k) :
    ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨B₁, D₁, B₂, D₂, T₁, T₂, α, β, h₀, hp₁, hp₂, hh₁, hh₂, hα0, hβ0, hαs, hβs, heq⟩ :=
    exists_static_indist_two_d_add_m_add_two_b p₀ hm hd hn2 hle v₀ v₁
  have hv₁ : F h₀ (viewOf α k h₀) = v₀ := by
    simpa [hα0] using hsol.validity α B₁ D₁ (hαs k).toDynamic hp₁ h₀ hh₁
  have hv₂ : F h₀ (viewOf β k h₀) = v₁ := by
    simpa [hβ0] using hsol.validity β B₂ D₂ (hβs k).toDynamic hp₂ h₀ hh₂
  have hview : viewOf α k h₀ = viewOf β k h₀ := by
    funext u _
    exact heq u
  rw [hview, hv₂] at hv₁
  exact hne hv₁.symm

/-- Static 3-generals indistinguishability triple for `3 ≤ n ≤ 3b`: constructs three
`(n, 0, 0, b)`-scenarios `α, β, γ` with `α [] = v₀`, `β [] = v₁`, `b₀` indistinguishable between
`α` and `γ`, and `c₀` indistinguishable between `β` and `γ`. -/
theorem exists_static_indist_three_b {P V : Type*} [Fintype P] (p₀ : P)
    {b : ℕ} (hn3 : 3 ≤ Fintype.card P) (hle : Fintype.card P ≤ 3 * b) (v₀ v₁ : V) :
    ∃ (BA BB BC : Finset P) (α β γ : Scenario P V) (b₀ c₀ : P),
      p₀ ∉ BC ∧ p₀ ∉ BB ∧ b₀ ∉ BC ∧ b₀ ∉ BA ∧ c₀ ∉ BB ∧ c₀ ∉ BA ∧
      α [] = v₀ ∧ β [] = v₁ ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ 0 0 b k BC ∅ (fun _ ↦ ∅) α) ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ 0 0 b k BB ∅ (fun _ ↦ ∅) β) ∧
      (∀ k : ℕ, IsStaticScenarioWith p₀ 0 0 b k BA ∅ (fun _ ↦ ∅) γ) ∧
      (∀ u : List P, α (u ++ [b₀]) = γ (u ++ [b₀])) ∧
      (∀ u : List P, β (u ++ [c₀]) = γ (u ++ [c₀])) := by
  classical
  obtain ⟨P3⟩ := exists_partition3 p₀ hn3 hle
  obtain ⟨b₀, hb₀⟩ := P3.nonempty_B
  obtain ⟨c₀, hc₀⟩ := P3.nonempty_C
  let step : P → P → V × V × V → V × V × V := fun x p t ↦
    if x ∈ P3.A then (t.1, t.2.1, if p ∈ P3.B then t.1 else t.2.1)
    else if x ∈ P3.B then (t.1, t.2.2, t.2.2)
    else (t.2.2, t.2.1, t.2.2)
  let trip : List P → V × V × V := fun u ↦ foldTriple step p₀ (v₀, v₁, v₀) u
  let α : Scenario P V := fun u ↦ (trip u).1
  let β : Scenario P V := fun u ↦ (trip u).2.1
  let γ : Scenario P V := fun u ↦ (trip u).2.2
  have hstep : ∀ (u : List P) (p : P), trip (u ++ [p]) = step (lastProc p₀ u) p (trip u) :=
    fun u p ↦ foldTriple_append_singleton step u p₀ (v₀, v₁, v₀) p
  have hnot_A_of_B : ∀ {x}, x ∈ P3.B → x ∉ P3.A := fun hx hA ↦
    Finset.disjoint_left.mp P3.disj_AB hA hx
  have hnot_AB_of_C : ∀ {x}, x ∈ P3.C → x ∉ P3.A ∧ x ∉ P3.B := fun hx ↦
    ⟨fun hA ↦ Finset.disjoint_left.mp P3.disj_AC hA hx,
      fun hB ↦ Finset.disjoint_left.mp P3.disj_BC hB hx⟩
  have hind : ∀ (u : List P),
      (∀ p ∈ P3.B, α (u ++ [p]) = γ (u ++ [p])) ∧
      (∀ p ∈ P3.C, β (u ++ [p]) = γ (u ++ [p])) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      constructor
      · intro p hpB
        simp [α, γ, trip, foldTriple, step, P3.mem_A, hpB]
      · intro p hpC
        have hpnB : p ∉ P3.B := Finset.disjoint_right.mp P3.disj_BC hpC
        simp [β, γ, trip, foldTriple, step, P3.mem_A, hpnB]
    | append_singleton u' x ih =>
      rcases P3.cover x with hxA | hxB | hxC
      · constructor
        · intro p hpB
          dsimp only [α, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp [step, hxA, hpB]
        · intro p hpC
          have hpnB : p ∉ P3.B := Finset.disjoint_right.mp P3.disj_BC hpC
          dsimp only [β, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp [step, hxA, hpnB]
      · constructor
        · intro p _
          dsimp only [α, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp only [step, hnot_A_of_B hxB, hxB, ↓reduceIte]
          exact ih.1 x hxB
        · intro p _
          dsimp only [β, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp [step, hnot_A_of_B hxB, hxB]
      · have h := hnot_AB_of_C hxC
        constructor
        · intro p _
          dsimp only [α, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp [step, h.1, h.2]
        · intro p _
          dsimp only [β, γ]
          rw [hstep (u' ++ [x]) p, lastProc_append_singleton]
          simp only [step, h.1, h.2, ↓reduceIte]
          exact ih.2 x hxC
  refine ⟨P3.A, P3.B, P3.C, α, β, γ, b₀, c₀,
    Finset.disjoint_left.mp P3.disj_AC P3.mem_A,
    Finset.disjoint_left.mp P3.disj_AB P3.mem_A,
    Finset.disjoint_left.mp P3.disj_BC hb₀,
    Finset.disjoint_right.mp P3.disj_AB hb₀,
    Finset.disjoint_right.mp P3.disj_BC hc₀,
    Finset.disjoint_right.mp P3.disj_AC hc₀, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨Finset.disjoint_empty_right _, P3.card_C, by simp, fun _ h ↦ by simp at h, ?_,
      fun _ _ h ↦ by simp at h⟩
    intro u _ hxC _ q
    simp only [α, hstep, step]
    rcases P3.cover (lastProc p₀ u) with hxA | hxB | hxC'
    · simp [hxA]
    · simp [hnot_A_of_B hxB, hxB]
    · exact absurd hxC' hxC
  · intro k
    refine ⟨Finset.disjoint_empty_right _, P3.card_B, by simp, fun _ h ↦ by simp at h, ?_,
      fun _ _ h ↦ by simp at h⟩
    intro u _ hxB _ q
    simp only [β, hstep, step]
    rcases P3.cover (lastProc p₀ u) with hxA | hxB' | hxC
    · simp [hxA]
    · exact absurd hxB' hxB
    · have h := hnot_AB_of_C hxC; simp [h.1, h.2]
  · intro k
    refine ⟨Finset.disjoint_empty_right _, P3.card_A, by simp, fun _ h ↦ by simp at h, ?_,
      fun _ _ h ↦ by simp at h⟩
    intro u _ hxA _ q
    simp only [γ, hstep, step]
    rcases P3.cover (lastProc p₀ u) with hxA' | hxB | hxC
    · exact absurd hxA' hxA
    · simp [hnot_A_of_B hxB, hxB]
    · have h := hnot_AB_of_C hxC; simp [h.1, h.2]
  · intro u
    exact (hind u).1 b₀ hb₀
  · intro u
    exact (hind u).2 c₀ hc₀

/-- **Lamport–Shostak–Pease `n ≤ 3b` impossibility**: if `3 ≤ n ≤ 3b` and `|V| ≥ 2`, then no
finite-round algorithm solves Byzantine agreement in an `(n, m, d, b)`-system. -/
theorem not_solvesBA_of_le_three_b {P V : Type*} [Fintype P] [Nontrivial V]
    {p₀ : P} {m d b k : ℕ} (hn3 : 3 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 3 * b) (F : Algorithm P V k) :
    ¬ SolvesBA p₀ m d b k F := by
  intro hsol
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨BA, BB, BC, α, β, γ, b₀, c₀, hpC, hpB, hbC, hbA, hcB, hcA, hα0, hβ0,
    hαs, hβs, hγs, heqB, heqC⟩ := exists_static_indist_three_b p₀ hn3 hle v₀ v₁
  have hsol0 : SolvesBA p₀ 0 0 b k F := hsol.mono (Nat.zero_le m) (Nat.zero_le d) le_rfl
  have hv₁ : F b₀ (viewOf α k b₀) = v₀ := by
    simpa [hα0] using hsol0.validity α BC ∅ (hαs k).toDynamic hpC b₀ hbC
  have hv₂ : F c₀ (viewOf β k c₀) = v₁ := by
    simpa [hβ0] using hsol0.validity β BB ∅ (hβs k).toDynamic hpB c₀ hcB
  have hagr : F b₀ (viewOf γ k b₀) = F c₀ (viewOf γ k c₀) :=
    hsol0.agreement γ BA ∅ (hγs k).toDynamic b₀ hbA c₀ hcA
  have hviewB : viewOf α k b₀ = viewOf γ k b₀ := by funext u _; exact heqB u
  have hviewC : viewOf β k c₀ = viewOf γ k c₀ := by funext u _; exact heqC u
  rw [hviewB, hagr, ← hviewC, hv₂] at hv₁
  exact hne hv₁.symm

end StaticIndistinguishability

/-! ### Theorem 2 (`thm-bound`) and Corollaries -/

section MainCharacterization

/-- **Theorem 2 (`thm-bound`, `main.tex:729-732`)**:
for `n ≥ 3`, nontrivial value domain `V`, and the paper's convention `m = 0 ↔ d = 0`
(`main.tex:262, 669`), Byzantine agreement is solvable in an `(n, m, d, b)`-system if and only if
`n > max {2m + d, 2d + m, b} + 2b`. -/
theorem solvableBA_iff {P V : Type*} [Fintype P] [Nontrivial V] {p₀ : P} {m d b : ℕ}
    (hn3 : 3 ≤ Fintype.card P) (hmd : m = 0 ↔ d = 0) :
    SolvableBA P V p₀ m d b ↔ resilienceBound m d b < Fintype.card P := by
  constructor
  · rintro ⟨k, F, hF⟩
    by_contra hnot
    by_cases hm0 : m = 0
    · have hd0 : d = 0 := hmd.mp hm0
      subst hm0 hd0
      have h3b : Fintype.card P ≤ 3 * b := by
        rw [resilienceBound_lt_iff] at hnot
        omega
      exact not_solvesBA_of_le_three_b hn3 h3b F hF
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun hd0 ↦ hm0 (hmd.mpr hd0))
      rw [resilienceBound_lt_iff] at hnot
      have hcases : Fintype.card P ≤ 2 * m + d + 2 * b ∨
          Fintype.card P ≤ 2 * d + m + 2 * b ∨
          Fintype.card P ≤ 3 * b := by omega
      rcases hcases with h1 | h2 | h3
      · exact not_solvesBA_of_le_two_m_add_d_add_two_b hm1 hd1 (by omega) h1 F hF
      · exact not_solvesBA_of_le_two_d_add_m_add_two_b hm1 hd1 (by omega) h2 F hF
      · exact not_solvesBA_of_le_three_b hn3 h3 F hF
  · intro hn
    exact solvableBA_of_resilienceBound_lt hn

/-- **Santoro–Widmayer Corollary (Section 6, `main.tex:1038-1042`)**:
for any `n ≥ 2`, taking `m = ⌈(n - 1) / 2⌉ = n / 2`, `d = 1`, `b = 0` yields `n ≤ 2m + d + 2b`,
making Byzantine agreement impossible. -/
theorem santoro_widmayer_impossibility {P V : Type*} [Fintype P] [Nontrivial V] {p₀ : P}
    (hn2 : 2 ≤ Fintype.card P) :
    ¬ SolvableBA P V p₀ (Fintype.card P / 2) 1 0 := by
  rintro ⟨k, F, hF⟩
  have hm1 : 1 ≤ Fintype.card P / 2 := by omega
  have hle : Fintype.card P ≤ 2 * (Fintype.card P / 2) + 1 + 2 * 0 := by omega
  exact not_solvesBA_of_le_two_m_add_d_add_two_b hm1 le_rfl hn2 hle F hF

/-- Boundary remark on `n = 2`, `m = d = 0`, `b = 1`: single-transmitter BA is solvable in `1`
round even though `n = 2 ≤ 3b = 3`, showing that `3 ≤ Fintype.card P` is sharp in
`solvableBA_iff`. -/
theorem solvableBA_two_procs_zero_partial :
    SolvableBA (Fin 2) Bool 0 0 0 1 ∧ Fintype.card (Fin 2) ≤ resilienceBound 0 0 1 := by
  refine ⟨⟨1, trivialOneRoundAlg, solvesBA_trivialOneRound_of_card_le_two (by decide)⟩, ?_⟩
  rw [← not_lt, resilienceBound_lt_iff]
  decide

end MainCharacterization

end Papers.arxiv_1511_08232
