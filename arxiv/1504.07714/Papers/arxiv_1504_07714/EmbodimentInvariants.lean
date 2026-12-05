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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_1504_07714.Embodiment

/-!
# Invariants of Graphical Embodiments and Geometric Illustrations

This module continues Section 2 of Kok, Sudev, and Chithra (`arXiv:1504.07714v1`), proving the
Pythagorean hole count dichotomy (Theorem 2.4 and Figure 2), the primitive hole number formula
(Theorem 2.6), the chromatic, independence, vertex cover, and domination numbers (Theorem 2.7),
and the two Euclidean area-integral illustrations (Illustrations 1 and 2).

## Main declarations

- **Pythagorean hole count dichotomy (Theorem 2.4 & Figure 2)**:
  `pythagoreanHoleFinset_graphicalEmbodiment_3_4_5`,
  `pythagoreanHoleNumber_graphicalEmbodiment_3_4_5`,
  `altEmbodiment345_not_iso_graphicalEmbodiment`,
  `pythagoreanHoleFinset_graphicalEmbodiment_of_ne`,
  `pythagoreanHoleNumber_graphicalEmbodiment_of_ne`.
- **Primitive hole number (Theorem 2.6)**: `primitiveHoleNumber_graphicalEmbodiment`.
- **Chromatic, independence, vertex cover, and domination numbers (Theorem 2.7)**:
  `chromaticNumber_graphicalEmbodiment`, `indepNum_graphicalEmbodiment`,
  `vertexCoverNum_graphicalEmbodiment`, `dominationNumber_graphicalEmbodiment`.
- **Geometric integral illustrations (Illustrations 1 & 2)**: `semicircle_integral_eq`,
  `illustration1_semicircle_pythagorean`, `affine_line_integral_eq`,
  `illustration2_line_integral_pythagorean`.

## Source correspondence

- `Paper-3-Revised.tex:160-176` & Figure 2 (`fig-2.jpg`): Theorem 2.4 (`\label{Thm-2.4}`).
- `Paper-3-Revised.tex:199-206`: Theorem 2.6 (`\label{T-PGO2}`).
- `Paper-3-Revised.tex:210-232`: Theorem 2.7 (`\label{T-PGO3}`).
- `Paper-3-Revised.tex:239-265`: Illustrations 1 and 2.
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph MeasureTheory intervalIntegral

public section

private def triangleIndexMap (n₁ n₂ n₃ : ℕ) :
    Unit ⊕ (Fin 3 × Fin (n₁ - 2)) ⊕ Fin (n₂ - n₁) → Finset (EmbodimentVertex n₁ n₂ n₃)
  | .inl () => {.inl 0, .inl 1, .inl 2}
  | .inr (.inl (0, x)) => {.inl 1, .inl 2, .inr (.inl x)}
  | .inr (.inl (1, x)) => {.inl 0, .inl 2, .inr (.inl x)}
  | .inr (.inl (2, x)) => {.inl 0, .inl 1, .inr (.inl x)}
  | .inr (.inr y) => {.inl 1, .inl 2, .inr (.inr (.inl y))}

private lemma triangleIndexMap_injective (n₁ n₂ n₃ : ℕ) :
    Function.Injective (triangleIndexMap n₁ n₂ n₃) := by
  rintro (u | ⟨i, x⟩ | y) (v | ⟨j, x'⟩ | y') h
  · cases u; cases v; rfl
  · fin_cases j <;> simp only [triangleIndexMap, Finset.ext_iff] at h <;>
      exact absurd (h (.inr (.inl x'))) (by simp)
  · simp only [triangleIndexMap, Finset.ext_iff] at h
    exact absurd (h (.inr (.inr (.inl y')))) (by simp)
  · fin_cases i <;> simp only [triangleIndexMap, Finset.ext_iff] at h <;>
      exact absurd (h (.inr (.inl x))) (by simp)
  · fin_cases i <;> fin_cases j <;> simp only [triangleIndexMap, Finset.ext_iff] at h
    all_goals
      have hx := h (.inr (.inl x))
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, false_or, true_iff] at hx
      subst hx
      first
      | rfl
      | (have h0 := h (.inl 0); have h1 := h (.inl 1); simp at h0 h1)
  · fin_cases i <;> simp only [triangleIndexMap, Finset.ext_iff] at h <;>
      exact absurd (h (.inr (.inl x))) (by simp)
  · simp only [triangleIndexMap, Finset.ext_iff] at h
    exact absurd (h (.inr (.inr (.inl y)))) (by simp)
  · fin_cases j <;> simp only [triangleIndexMap, Finset.ext_iff] at h <;>
      exact absurd (h (.inr (.inl x'))) (by simp)
  · simp only [triangleIndexMap, Finset.ext_iff] at h
    have hy := h (.inr (.inr (.inl y)))
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, false_or, true_iff] at hy
    subst hy
    rfl

private lemma mem_primitiveHoleFinset_emb_iff {n₁ n₂ n₃ : ℕ}
    (s : Finset (EmbodimentVertex n₁ n₂ n₃)) :
    s ∈ primitiveHoleFinset (graphicalEmbodiment n₁ n₂ n₃) ↔
      ∃ k, triangleIndexMap n₁ n₂ n₃ k = s := by
  rw [mem_primitiveHoleFinset_iff]
  refine ⟨fun hcl ↦ ?_, ?_⟩
  · rw [is3Clique_iff] at hcl
    rcases hcl with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have not_two_inr : ∀ u v : Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂),
        ¬ (graphicalEmbodiment n₁ n₂ n₃).Adj (.inr u) (.inr v) :=
      graphicalEmbodiment_not_adj_inr_inr
    have pair_v1 : ∀ {i j : Fin 3} (hij : i ≠ j) (x : Fin (n₁ - 2)),
        ∃ k, triangleIndexMap n₁ n₂ n₃ k = {.inl i, .inl j, .inr (.inl x)} := by
      intro i j hij x
      fin_cases i <;> fin_cases j <;> simp at hij
      · refine ⟨.inr (.inl (2, x)), ?_⟩; simp [triangleIndexMap]
      · refine ⟨.inr (.inl (1, x)), ?_⟩; simp [triangleIndexMap]
      · refine ⟨.inr (.inl (2, x)), ?_⟩; ext w; simp [triangleIndexMap]; tauto
      · refine ⟨.inr (.inl (0, x)), ?_⟩; simp [triangleIndexMap]
      · refine ⟨.inr (.inl (1, x)), ?_⟩; ext w; simp [triangleIndexMap]; tauto
      · refine ⟨.inr (.inl (0, x)), ?_⟩; ext w; simp [triangleIndexMap]; tauto
    have pair_v2 : ∀ {i j : Fin 3} (hij : i ≠ j) (y : Fin (n₂ - n₁)),
        (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl i) (.inr (.inr (.inl y))) →
        (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl j) (.inr (.inr (.inl y))) →
        ∃ k, triangleIndexMap n₁ n₂ n₃ k = {.inl i, .inl j, .inr (.inr (.inl y))} := by
      intro i j hij y hi hj
      simp only [graphicalEmbodiment_adj_inl_v2] at hi hj
      fin_cases i <;> fin_cases j <;> simp at hij hi hj
      · refine ⟨.inr (.inr y), ?_⟩; simp [triangleIndexMap]
      · refine ⟨.inr (.inr y), ?_⟩; ext w; simp [triangleIndexMap]; tauto
    rcases a with ia | (x | y | z) <;>
    rcases b with ib | (x' | y' | z') <;>
    rcases c with ic | (x'' | y'' | z'')
    all_goals
      try exact absurd hbc (not_two_inr _ _)
      try exact absurd hac (not_two_inr _ _)
      try exact absurd hab (not_two_inr _ _)
    · have hij : ia ≠ ib := by simpa using hab
      have hik : ia ≠ ic := by simpa using hac
      have hjk : ib ≠ ic := by simpa using hbc
      refine ⟨.inl (), ?_⟩
      fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> simp at hij hik hjk <;>
        ext w <;> simp [triangleIndexMap] <;> tauto
    · obtain ⟨k, hk⟩ := pair_v1 (by simpa using hab) x''
      exact ⟨k, hk⟩
    · obtain ⟨k, hk⟩ := pair_v2 (by simpa using hab) y'' hac hbc
      exact ⟨k, hk⟩
    · exfalso
      simp only [graphicalEmbodiment_adj_inl_v3] at hac hbc
      subst hac hbc
      exact (graphicalEmbodiment n₁ n₂ n₃).irrefl hab
    · obtain ⟨k, hk⟩ := pair_v1 (by simpa using hac) x'
      refine ⟨k, hk.trans ?_⟩
      ext w; simp; tauto
    · obtain ⟨k, hk⟩ := pair_v2 (by simpa using hac) y' hab hbc.symm
      refine ⟨k, hk.trans ?_⟩
      ext w; simp; tauto
    · exfalso
      rw [adj_comm] at hbc
      simp only [graphicalEmbodiment_adj_inl_v3] at hab hbc
      subst hab hbc
      exact (graphicalEmbodiment n₁ n₂ n₃).irrefl hac
    · obtain ⟨k, hk⟩ := pair_v1 (by simpa using hbc) x
      refine ⟨k, hk.trans ?_⟩
      ext w; simp; tauto
    · obtain ⟨k, hk⟩ := pair_v2 (by simpa using hbc) y hab.symm hac.symm
      refine ⟨k, hk.trans ?_⟩
      ext w; simp; tauto
    · exfalso
      rw [adj_comm, graphicalEmbodiment_adj_inl_v3] at hab hac
      subst hab hac
      exact (graphicalEmbodiment n₁ n₂ n₃).irrefl hbc
  · rintro ⟨(u | ⟨i, x⟩ | y), rfl⟩
    · cases u; dsimp only [triangleIndexMap]; rw [is3Clique_triple_iff]; simp
    · fin_cases i <;> (dsimp only [triangleIndexMap]; rw [is3Clique_triple_iff]; simp)
    · dsimp only [triangleIndexMap]; rw [is3Clique_triple_iff]; simp

/-! ### Pythagorean Hole Count Dichotomy (Theorem 2.4 & Figure 2) -/

/-- The graphical embodiment of `(3, 4, 5)` has exactly two Pythagorean holes: the core triangle
`{.inl 0, .inl 1, .inl 2}` and the mirror triangle `{.inr (.inl 0), .inl 1, .inl 2}`
(Figure 2, `fig-2.jpg`, and Theorem 2.4 preamble). -/
theorem pythagoreanHoleFinset_graphicalEmbodiment_3_4_5 :
    pythagoreanHoleFinset (graphicalEmbodiment 3 4 5) =
      {({.inl 0, .inl 1, .inl 2} : Finset (EmbodimentVertex 3 4 5)),
       {.inr (.inl 0), .inl 1, .inl 2}} := by
  have hd0 := graphicalEmbodiment_degree_inl_zero (n₁ := 3) (n₂ := 4) (n₃ := 5) (by omega)
  have hd1 := graphicalEmbodiment_degree_inl_one (n₁ := 3) (n₂ := 4) (n₃ := 5)
    (by omega) (by omega)
  have hd2 := graphicalEmbodiment_degree_inl_two (n₁ := 3) (n₂ := 4) (n₃ := 5)
    (by omega) (by omega) (by omega)
  ext s
  rw [mem_pythagoreanHoleFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have hcl : s ∈ primitiveHoleFinset (graphicalEmbodiment 3 4 5) :=
      (mem_primitiveHoleFinset_iff _).mpr ((isPythagoreanHole_iff _ _).mp hs).1
    obtain ⟨k, rfl⟩ := (mem_primitiveHoleFinset_emb_iff s).mp hcl
    rcases (isPythagoreanHole_iff _ _).mp hs with ⟨_, u, v, w, hset, hp⟩
    have hp' := (isOrderedPythagoreanTriple_iff _ _ _).mp hp
    have hu : u ∈ triangleIndexMap 3 4 5 k := hset ▸ by simp
    have hv : v ∈ triangleIndexMap 3 4 5 k := hset ▸ by simp
    have hw : w ∈ triangleIndexMap 3 4 5 k := hset ▸ by simp
    rcases k with u0 | ⟨i, x⟩ | y
    · cases u0; left; rfl
    · have hv1 : (graphicalEmbodiment 3 4 5).degree (.inr (.inl x)) = 3 :=
        graphicalEmbodiment_degree_v1 x
      fin_cases i
      · right
        fin_cases x
        ext z; simp [triangleIndexMap]; tauto
      · exfalso
        simp only [triangleIndexMap, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl <;> simp [hd0, hd2, hv1] at hp'
      · exfalso
        simp only [triangleIndexMap, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl <;> simp [hd0, hd1, hv1] at hp'
    · have hv2 : (graphicalEmbodiment 3 4 5).degree (.inr (.inr (.inl y))) = 2 :=
        graphicalEmbodiment_degree_v2 y
      exfalso
      simp only [triangleIndexMap, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;> simp [hd1, hd2, hv2] at hp'
  · rintro (rfl | rfl)
    · exact graphicalEmbodiment_has_pythagoreanHole (by rw [isOrderedPythagoreanTriple_iff]; decide)
    · rw [isPythagoreanHole_iff]
      refine ⟨?_, .inr (.inl 0), .inl 1, .inl 2, rfl, ?_⟩
      · rw [is3Clique_triple_iff]
        exact ⟨(graphicalEmbodiment 3 4 5).symm.symm _ _ (graphicalEmbodiment_adj_inl_v1 1 0),
          (graphicalEmbodiment 3 4 5).symm.symm _ _ (graphicalEmbodiment_adj_inl_v1 2 0),
          (graphicalEmbodiment_adj_inl_inl 1 2).mpr (by decide)⟩
      · rw [graphicalEmbodiment_degree_v1, hd1, hd2, isOrderedPythagoreanTriple_iff]
        decide

/-- The Pythagorean hole number of the graphical embodiment of `(3, 4, 5)` is `2`. -/
theorem pythagoreanHoleNumber_graphicalEmbodiment_3_4_5 :
    pythagoreanHoleNumber (graphicalEmbodiment 3 4 5) = 2 := by
  rw [pythagoreanHoleNumber_def, pythagoreanHoleFinset_graphicalEmbodiment_3_4_5,
    Finset.card_pair]
  intro h
  have := Finset.ext_iff.mp h (.inl 0)
  simp at this

/-- Consequently, `altEmbodiment345` is not isomorphic to `graphicalEmbodiment 3 4 5`,
demonstrating that uniqueness up to isomorphism in Theorem 2.3 requires nested neighborhoods. -/
theorem altEmbodiment345_not_iso_graphicalEmbodiment :
    IsEmpty (altEmbodiment345 ≃g graphicalEmbodiment 3 4 5) := by
  refine ⟨fun e ↦ ?_⟩
  have hcongr : pythagoreanHoleNumber altEmbodiment345 =
      pythagoreanHoleNumber (graphicalEmbodiment 3 4 5) := by
    rw [pythagoreanHoleNumber_def, pythagoreanHoleNumber_def]
    refine Finset.card_bij (fun s _ ↦ s.map e.toEquiv.toEmbedding) ?_ ?_ ?_
    · intro s hs
      rw [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff] at hs ⊢
      rcases hs with ⟨hcl, u, v, w, rfl, hp⟩
      have hmap : ({u, v, w} : Finset (Fin 6)).map e.toEquiv.toEmbedding = {e u, e v, e w} := by
        ext x; simp
      refine ⟨⟨fun a ha b hb hab ↦ ?_, ?_⟩, e u, e v, e w, hmap.symm, ?_⟩
      · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        change (graphicalEmbodiment 3 4 5).Adj (e a') (e b')
        rw [e.map_adj_iff]
        exact hcl.isClique ha' hb' (fun h ↦ hab (congrArg e h))
      · rw [Finset.card_map]; exact hcl.card_eq
      · rwa [e.degree_eq u, e.degree_eq v, e.degree_eq w]
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective e.toEquiv.toEmbedding h
    · intro t ht
      rw [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff] at ht
      rcases ht with ⟨hcl, u, v, w, rfl, hp⟩
      refine ⟨({e.symm u, e.symm v, e.symm w} : Finset (Fin 6)), ?_, ?_⟩
      · rw [mem_pythagoreanHoleFinset_iff, isPythagoreanHole_iff]
        refine ⟨⟨fun a ha b hb hab ↦ ?_, ?_⟩, e.symm u, e.symm v, e.symm w, rfl, ?_⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          have ha' : e a ∈ ({u, v, w} : Finset (EmbodimentVertex 3 4 5)) := by
            rcases ha with rfl | rfl | rfl <;> simp
          have hb' : e b ∈ ({u, v, w} : Finset (EmbodimentVertex 3 4 5)) := by
            rcases hb with rfl | rfl | rfl <;> simp
          exact e.map_adj_iff.mp (hcl.isClique ha' hb' (fun h ↦ hab (e.injective h)))
        · have hmap : ({e.symm u, e.symm v, e.symm w} : Finset (Fin 6)).map
              e.toEquiv.toEmbedding = {u, v, w} := by ext x; simp
          rw [← Finset.card_map e.toEquiv.toEmbedding, hmap]
          exact hcl.card_eq
        · have hdu : (graphicalEmbodiment 3 4 5).degree u = altEmbodiment345.degree (e.symm u) := by
            simp
          have hdv : (graphicalEmbodiment 3 4 5).degree v = altEmbodiment345.degree (e.symm v) := by
            simp
          have hdw : (graphicalEmbodiment 3 4 5).degree w = altEmbodiment345.degree (e.symm w) := by
            simp
          rwa [← hdu, ← hdv, ← hdw]
      · ext x; simp
  rw [pythagoreanHoleNumber_altEmbodiment345, pythagoreanHoleNumber_graphicalEmbodiment_3_4_5]
    at hcongr
  omega

private lemma four_le_left_of_ne_345 {n₁ n₂ n₃ : ℕ}
    (ht : IsOrderedPythagoreanTriple n₁ n₂ n₃) (hne : (n₁, n₂, n₃) ≠ (3, 4, 5)) :
    4 ≤ n₁ := by
  have h3 := ht.three_le_left
  have ht' := (isOrderedPythagoreanTriple_iff n₁ n₂ n₃).mp ht
  by_contra hlt
  have hn1 : n₁ = 3 := by omega
  subst hn1
  rcases ht' with ⟨_, h2, h23, heq⟩
  have hprod : (n₃ - n₂) * (n₃ + n₂) = 9 := by
    zify [le_of_lt h23] at heq ⊢
    linarith
  have hsum_gt : 9 ≤ n₃ + n₂ := by omega
  have hdiff_pos : 1 ≤ n₃ - n₂ := by omega
  have hdiff_le : n₃ - n₂ ≤ 1 := by nlinarith
  have hn3_eq : n₃ = n₂ + 1 := by omega
  subst hn3_eq
  have hn2 : n₂ = 4 := by nlinarith
  exact hne (by simp [hn2])

private lemma not_pythagorean_small_deg {d₁ d₂ d₃ : ℕ}
    (hd1_le : d₁ ≤ 3) (hd2 : 4 ≤ d₂) (hd23 : d₂ < d₃)
    (heq : d₁ ^ 2 + d₂ ^ 2 = d₃ ^ 2) :
    d₁ = 3 ∧ d₂ = 4 ∧ d₃ = 5 := by
  have hprod : (d₃ - d₂) * (d₃ + d₂) = d₁ ^ 2 := by
    zify [le_of_lt hd23] at heq ⊢
    linarith
  have hd1_sq : d₁ ^ 2 ≤ 9 := by nlinarith
  have hsum_ge : 9 ≤ d₃ + d₂ := by omega
  have hdiff_ge : 1 ≤ d₃ - d₂ := by omega
  have hdiff_eq : d₃ - d₂ = 1 := by nlinarith
  have hsum_eq : d₃ + d₂ = 9 := by nlinarith
  have hd1_eq : d₁ = 3 := by nlinarith
  exact ⟨hd1_eq, by omega, by omega⟩

private lemma fin3_triple_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin 3)) = {0, 1, 2} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc <;> decide

/-- For any ordered Pythagorean triple `(n₁, n₂, n₃) ≠ (3, 4, 5)`, the core triangle
`{.inl 0, .inl 1, .inl 2}` is the unique Pythagorean hole in `graphicalEmbodiment n₁ n₂ n₃`
(Theorem 2.4, `\label{Thm-2.4}`). -/
theorem pythagoreanHoleFinset_graphicalEmbodiment_of_ne {n₁ n₂ n₃ : ℕ}
    (ht : IsOrderedPythagoreanTriple n₁ n₂ n₃) (hne : (n₁, n₂, n₃) ≠ (3, 4, 5)) :
    pythagoreanHoleFinset (graphicalEmbodiment n₁ n₂ n₃) =
      {({.inl 0, .inl 1, .inl 2} : Finset (EmbodimentVertex n₁ n₂ n₃))} := by
  have h4 : 4 ≤ n₁ := four_le_left_of_ne_345 ht hne
  have ht' := (isOrderedPythagoreanTriple_iff n₁ n₂ n₃).mp ht
  have h1 : 2 ≤ n₁ := by omega
  have h12 : n₁ ≤ n₂ := by omega
  have h23 : n₂ ≤ n₃ := by omega
  have hd0 := graphicalEmbodiment_degree_inl_zero (n₂ := n₂) (n₃ := n₃) h1
  have hd1 := graphicalEmbodiment_degree_inl_one (n₃ := n₃) h1 h12
  have hd2 := graphicalEmbodiment_degree_inl_two h1 h12 h23
  ext s
  rw [mem_pythagoreanHoleFinset_iff, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ graphicalEmbodiment_has_pythagoreanHole ht⟩
  rw [isPythagoreanHole_iff] at hs
  rcases hs with ⟨hcl, a, b, c, rfl, hp⟩
  have hp' := (isOrderedPythagoreanTriple_iff _ _ _).mp hp
  have h3 := (is3Clique_triple_iff).mp hcl
  have hdeg_inr : ∀ w : Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂),
      1 ≤ (graphicalEmbodiment n₁ n₂ n₃).degree (.inr w) ∧
      (graphicalEmbodiment n₁ n₂ n₃).degree (.inr w) ≤ 3 := by
    rintro (x | y | z)
    · rw [graphicalEmbodiment_degree_v1]; omega
    · rw [graphicalEmbodiment_degree_v2]; omega
    · rw [graphicalEmbodiment_degree_v3]; omega
  have hdeg_inl : ∀ i : Fin 3,
      (graphicalEmbodiment n₁ n₂ n₃).degree (.inl i) ∈ ({n₁, n₂, n₃} : Set ℕ) := by
    intro i
    fin_cases i
    · simp [hd0]
    · simp [hd1]
    · simp [hd2]
  have not_two_inr : ∀ u v : Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂),
      ¬ (graphicalEmbodiment n₁ n₂ n₃).Adj (.inr u) (.inr v) :=
    graphicalEmbodiment_not_adj_inr_inr
  rcases a with ia | wa <;> rcases b with ib | wb <;> rcases c with ic | wc
  · have hab : ia ≠ ib := by simpa using h3.1
    have hac : ia ≠ ic := by simpa using h3.2.1
    have hbc : ib ≠ ic := by simpa using h3.2.2
    have hset := fin3_triple_eq hab hac hbc
    let embL : Fin 3 ↪ EmbodimentVertex n₁ n₂ n₃ := ⟨Sum.inl, Sum.inl_injective⟩
    have hmap := congrArg (Finset.map embL) hset
    simpa [embL, Finset.map_insert, Finset.map_singleton] using hmap
  · have hca := hdeg_inr wc
    have hda := hdeg_inl ia
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hda
    omega
  · have hba := hdeg_inr wb
    have hda := hdeg_inl ia
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hda
    omega
  · exact absurd h3.2.2 (not_two_inr wb wc)
  · exfalso
    have hda := hdeg_inr wa
    have hdb := hdeg_inl ib
    have hdc := hdeg_inl ic
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdb hdc
    have hsmall := not_pythagorean_small_deg hda.2 (by omega) hp'.2.2.1 hp'.2.2.2
    rcases hsmall with ⟨_, hdb4, hdc5⟩
    rcases ht' with ⟨_, _, _, heq⟩
    rcases hdb with hdb_eq | hdb_eq | hdb_eq <;> rcases hdc with hdc_eq | hdc_eq | hdc_eq
    all_goals
      rw [hdb_eq] at hdb4
      rw [hdc_eq] at hdc5
      try omega
    have hn3_cases : n₃ = 6 ∨ 7 ≤ n₃ := by omega
    rcases hn3_cases with rfl | h7 <;> nlinarith
  · exact absurd h3.2.1 (not_two_inr wa wc)
  · exact absurd h3.1 (not_two_inr wa wb)
  · exact absurd h3.1 (not_two_inr wa wb)

/-- The Pythagorean hole number of `graphicalEmbodiment n₁ n₂ n₃` is `1` whenever
`(n₁, n₂, n₃) ≠ (3, 4, 5)` is an ordered Pythagorean triple (Theorem 2.4, `\label{Thm-2.4}`). -/
theorem pythagoreanHoleNumber_graphicalEmbodiment_of_ne {n₁ n₂ n₃ : ℕ}
    (ht : IsOrderedPythagoreanTriple n₁ n₂ n₃) (hne : (n₁, n₂, n₃) ≠ (3, 4, 5)) :
    pythagoreanHoleNumber (graphicalEmbodiment n₁ n₂ n₃) = 1 := by
  rw [pythagoreanHoleNumber_def, pythagoreanHoleFinset_graphicalEmbodiment_of_ne ht hne,
    Finset.card_singleton]

/-! ### Primitive Hole Number (Theorem 2.6) -/

/-- The primitive hole number `h(G)` of `graphicalEmbodiment n₁ n₂ n₃` equals
`2 * n₁ + n₂ - 5` whenever `3 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.6, `\label{T-PGO2}`). -/
theorem primitiveHoleNumber_graphicalEmbodiment {n₁ n₂ n₃ : ℕ}
    (h1 : 3 ≤ n₁) (h12 : n₁ ≤ n₂) (_h23 : n₂ ≤ n₃) :
    primitiveHoleNumber (graphicalEmbodiment n₁ n₂ n₃) = 2 * n₁ + n₂ - 5 := by
  rw [primitiveHoleNumber_def]
  have heq : primitiveHoleFinset (graphicalEmbodiment n₁ n₂ n₃) =
      Finset.univ.image (triangleIndexMap n₁ n₂ n₃) := by
    ext s
    rw [mem_primitiveHoleFinset_emb_iff, Finset.mem_image]
    simp
  rw [heq, Finset.card_image_of_injective _ (triangleIndexMap_injective n₁ n₂ n₃),
    Finset.card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-! ### Chromatic, Independence, Vertex Cover, and Domination Numbers (Theorem 2.7) -/

private def embColorFun (n₁ n₂ n₃ : ℕ) : EmbodimentVertex n₁ n₂ n₃ → Fin 4
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 2
  | .inr (.inl _) => 3
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 0

private def embColoring (n₁ n₂ n₃ : ℕ) : (graphicalEmbodiment n₁ n₂ n₃).Coloring (Fin 4) :=
  Coloring.mk (embColorFun n₁ n₂ n₃) (by
    intro u v hadj
    rcases u with i | x | y | z <;> rcases v with j | x' | y' | z'
    all_goals
      try exact absurd hadj (graphicalEmbodiment_not_adj_inr_inr _ _)
    · fin_cases i <;> fin_cases j <;> simp at hadj <;> simp [embColorFun]
    · fin_cases i <;> simp [embColorFun]
    · simp only [graphicalEmbodiment_adj_inl_v2] at hadj
      fin_cases i <;> simp at hadj <;> simp [embColorFun]
    · simp only [graphicalEmbodiment_adj_inl_v3] at hadj
      subst hadj; simp [embColorFun]
    · fin_cases j <;> simp [embColorFun]
    · rw [adj_comm, graphicalEmbodiment_adj_inl_v2] at hadj
      fin_cases j <;> simp at hadj <;> simp [embColorFun]
    · rw [adj_comm, graphicalEmbodiment_adj_inl_v3] at hadj
      subst hadj; simp [embColorFun])

/-- The chromatic number of `graphicalEmbodiment n₁ n₂ n₃` is `4` whenever `3 ≤ n₁`
(Theorem 2.7(i), `\label{T-PGO3}`). -/
theorem chromaticNumber_graphicalEmbodiment {n₁ n₂ n₃ : ℕ} (h1 : 3 ≤ n₁) :
    (graphicalEmbodiment n₁ n₂ n₃).chromaticNumber = 4 := by
  refine le_antisymm ((embColoring n₁ n₂ n₃).colorable.chromaticNumber_le) ?_
  have hge : ((4 : ℕ) : ℕ∞) ≤ (graphicalEmbodiment n₁ n₂ n₃).chromaticNumber := by
    rw [le_chromaticNumber_iff_coloring]
    intro m C
    let x₀ : Fin (n₁ - 2) := ⟨0, by omega⟩
    let S : Finset (EmbodimentVertex n₁ n₂ n₃) :=
      {.inl 0, .inl 1, .inl 2, .inr (.inl x₀)}
    have hScard : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
    have hinj : Set.InjOn C S := by
      intro a ha b hb hCab
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact absurd hCab (C.valid (by simp [adj_comm]))
    have hle := Finset.card_le_card_of_injOn
      (f := C) (fun a (_ : a ∈ S) ↦ Finset.mem_univ (C a)) hinj
    rw [Finset.card_univ, Fintype.card_fin, hScard] at hle
    exact hle
  simpa using hge

/-- The independence number of `graphicalEmbodiment n₁ n₂ n₃` is `n₃ - 2` whenever
`3 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.7(ii), `\label{T-PGO3}`). -/
theorem indepNum_graphicalEmbodiment {n₁ n₂ n₃ : ℕ}
    (h1 : 3 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).indepNum = n₃ - 2 := by
  let I : Finset (EmbodimentVertex n₁ n₂ n₃) :=
    Finset.univ.image (Sum.inr : Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂) → _)
  have hI_indep : (graphicalEmbodiment n₁ n₂ n₃).IsIndepSet (I : Set _) := by
    intro a ha b hb _ hadj
    simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    rcases ha with ⟨u, rfl⟩
    rcases hb with ⟨v, rfl⟩
    exact graphicalEmbodiment_not_adj_inr_inr u v hadj
  have hI_card : I.card = n₃ - 2 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  refine le_antisymm ?_ (hI_card ▸ hI_indep.card_le_indepNum)
  obtain ⟨S, hS⟩ := (graphicalEmbodiment n₁ n₂ n₃).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  by_cases hex : ∃ i : Fin 3, (.inl i : EmbodimentVertex n₁ n₂ n₃) ∈ S
  · rcases hex with ⟨i, hi⟩
    let J : Finset (EmbodimentVertex n₁ n₂ n₃) :=
      insert (.inl i) (Finset.univ.image fun u : Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂) ↦ .inr (.inr u))
    have hSJ : S ⊆ J := by
      intro w hw
      simp only [J, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      rcases w with j | x | y | z
      · by_cases hij : j = i
        · exact Or.inl (congrArg Sum.inl hij)
        · exact absurd (hS.isIndepSet hi hw (by simp [Ne.symm hij])) (by simp [Ne.symm hij])
      · exact absurd (hS.isIndepSet hi hw (by simp)) (by simp)
      · exact Or.inr ⟨.inl y, rfl⟩
      · exact Or.inr ⟨.inr z, rfl⟩
    have hJcard : J.card ≤ n₃ - 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      · omega
      · intro u v h; exact Sum.inr.inj (Sum.inr.inj h)
      · simp
    exact (Finset.card_le_card hSJ).trans hJcard
  · push Not at hex
    have hSI : S ⊆ I := by
      intro w hw
      simp only [I, Finset.mem_image, Finset.mem_univ, true_and]
      rcases w with i | u
      · exact absurd hw (hex i)
      · exact ⟨u, rfl⟩
    exact (Finset.card_le_card hSI).trans_eq hI_card

/-- The vertex covering number of `graphicalEmbodiment n₁ n₂ n₃` is `3` whenever
`3 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.7(iii), `\label{T-PGO3}`). -/
theorem vertexCoverNum_graphicalEmbodiment {n₁ n₂ n₃ : ℕ}
    (h1 : 3 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).vertexCoverNum = 3 := by
  let C : Finset (EmbodimentVertex n₁ n₂ n₃) := {.inl 0, .inl 1, .inl 2}
  have hC_cov : (graphicalEmbodiment n₁ n₂ n₃).IsVertexCover (C : Set _) := by
    intro a b hadj
    rcases a with i | u <;> rcases b with j | v
    · left; fin_cases i <;> simp [C]
    · left; fin_cases i <;> simp [C]
    · right; fin_cases j <;> simp [C]
    · exact absurd hadj (graphicalEmbodiment_not_adj_inr_inr u v)
  have hCcard_eq : C.card = 3 := by
    simp only [C]
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
  have hC_card : (C : Set (EmbodimentVertex n₁ n₂ n₃)).encard = 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard, hCcard_eq]
    rfl
  refine le_antisymm (hC_card ▸ hC_cov.vertexCoverNum_le) ?_
  obtain ⟨s, hs_card, hs_cov⟩ := (graphicalEmbodiment n₁ n₂ n₃).vertexCoverNum_exists
  rw [← hs_card]
  have hs_fin : s.Finite := Set.toFinite s
  let Sc : Finset (EmbodimentVertex n₁ n₂ n₃) := hs_fin.toFinsetᶜ
  have hSc_indep : (graphicalEmbodiment n₁ n₂ n₃).IsIndepSet (Sc : Set _) := by
    have hcompl := (graphicalEmbodiment n₁ n₂ n₃).isIndepSet_compl_iff_isVertexCover.mpr hs_cov
    convert hcompl using 1
    ext w
    simp [Sc]
  have hSc_le : Sc.card ≤ n₃ - 2 := by
    calc
      Sc.card ≤ (graphicalEmbodiment n₁ n₂ n₃).indepNum := hSc_indep.card_le_indepNum
      _ = n₃ - 2 := indepNum_graphicalEmbodiment h1 h12 h23
  have hsum := Finset.card_add_card_compl hs_fin.toFinset
  change hs_fin.toFinset.card + Sc.card = Fintype.card (EmbodimentVertex n₁ n₂ n₃) at hsum
  rw [card_embVertex (by omega) h12 h23] at hsum
  rw [← hs_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  have h3 : 3 ≤ n₃ := by omega
  have hcard3 : 3 ≤ hs_fin.toFinset.card := by omega
  exact Nat.cast_le.mpr hcard3

/-- The domination number of `graphicalEmbodiment n₁ n₂ n₃` is `1` whenever
`2 ≤ n₁ ≤ n₂ ≤ n₃` (Theorem 2.7(iv), `\label{T-PGO3}`). -/
theorem dominationNumber_graphicalEmbodiment {n₁ n₂ n₃ : ℕ}
    (_h1 : 2 ≤ n₁) (_h12 : n₁ ≤ n₂) (_h23 : n₂ ≤ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).dominationNumber = 1 := by
  have hdom : (graphicalEmbodiment n₁ n₂ n₃).IsDominatingSet
      (({.inl 2} : Finset (EmbodimentVertex n₁ n₂ n₃)) : Set _) := by
    intro u hu
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
    refine ⟨.inl 2, by simp, ?_⟩
    rcases u with i | x | y | z
    · simp only [graphicalEmbodiment_adj_inl_inl]
      exact fun h ↦ hu (congrArg Sum.inl h)
    · rw [adj_comm]; exact graphicalEmbodiment_adj_inl_v1 2 x
    · rw [adj_comm]; exact (graphicalEmbodiment_adj_inl_v2 2 y).mpr (Or.inr rfl)
    · rw [adj_comm]; exact (graphicalEmbodiment_adj_inl_v3 2 z).mpr rfl
  have hle := (graphicalEmbodiment n₁ n₂ n₃).dominationNumber_le_of_isDominatingSet hdom
  rw [Finset.card_singleton] at hle
  have : Nonempty (EmbodimentVertex n₁ n₂ n₃) := ⟨.inl 0⟩
  have hge := (graphicalEmbodiment n₁ n₂ n₃).one_le_dominationNumber_of_nonempty
  omega

/-! ### Geometric Area-Integral Illustrations (Illustrations 1 & 2) -/

/-- The area of a semicircle of diameter `a ≥ 0` is `π * a ^ 2 / 8` (Illustration 1,
`Paper-3-Revised.tex:239-254`). -/
theorem semicircle_integral_eq {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in (-a / 2)..(a / 2), Real.sqrt ((a / 2) ^ 2 - x ^ 2)) = Real.pi * a ^ 2 / 8 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · have hr : 0 < a / 2 := half_pos hpos
    have hsub := intervalIntegral.mul_integral_comp_mul_left
      (f := fun x : ℝ ↦ Real.sqrt ((a / 2) ^ 2 - x ^ 2)) (c := a / 2) (a := -1) (b := 1)
    have hlim1 : (a / 2) * (-1 : ℝ) = -a / 2 := by ring
    have hlim2 : (a / 2) * (1 : ℝ) = a / 2 := by ring
    rw [hlim1, hlim2] at hsub
    have hint_eq : (∫ t in (-1 : ℝ)..1, Real.sqrt ((a / 2) ^ 2 - ((a / 2) * t) ^ 2)) =
        (a / 2) * ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
      have hfn : (fun t : ℝ ↦ Real.sqrt ((a / 2) ^ 2 - ((a / 2) * t) ^ 2)) =
          fun t : ℝ ↦ (a / 2) * Real.sqrt (1 - t ^ 2) := by
        ext t
        have hfac : (a / 2) ^ 2 - ((a / 2) * t) ^ 2 = (a / 2) ^ 2 * (1 - t ^ 2) := by ring
        rw [hfac, Real.sqrt_mul (sq_nonneg (a / 2)), Real.sqrt_sq (le_of_lt hr)]
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [← hsub, hint_eq, integral_sqrt_one_sub_sq]
    ring

/-- Illustration 1 (`Paper-3-Revised.tex:239-254`): for an ordered Pythagorean triple `(a, b, c)`,
the semicircle area over diameter `c` equals the sum of the semicircle areas over diameters `a`
and `b`. -/
theorem illustration1_semicircle_pythagorean {a b c : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) :
    (∫ x in (-(a : ℝ) / 2)..((a : ℝ) / 2), Real.sqrt (((a : ℝ) / 2) ^ 2 - x ^ 2)) +
      (∫ x in (-(b : ℝ) / 2)..((b : ℝ) / 2), Real.sqrt (((b : ℝ) / 2) ^ 2 - x ^ 2)) =
      (∫ x in (-(c : ℝ) / 2)..((c : ℝ) / 2), Real.sqrt (((c : ℝ) / 2) ^ 2 - x ^ 2)) := by
  have hpyth := ((isOrderedPythagoreanTriple_iff a b c).mp h).2.2.2
  have hpythR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by
    exact_mod_cast hpyth
  rw [semicircle_integral_eq (Nat.cast_nonneg a),
    semicircle_integral_eq (Nat.cast_nonneg b),
    semicircle_integral_eq (Nat.cast_nonneg c)]
  linear_combination (Real.pi / 8) * hpythR

/-- Evaluation of the affine line integral `∫_{0}^{a} (x + b * c) dx = a ^ 2 / 2 + a * b * c`
(Illustration 2, `Paper-3-Revised.tex:256-265`). -/
theorem affine_line_integral_eq (a b c : ℝ) :
    (∫ x in (0 : ℝ)..a, (x + b * c)) = a ^ 2 / 2 + a * b * c := by
  rw [intervalIntegral.integral_add intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Illustration 2 (`Paper-3-Revised.tex:256-265`): for an ordered Pythagorean triple `(a, b, c)`,
the area under `x ↦ x + 2 * a * b` on `[0, c]` equals the sum of the areas under `x ↦ x + b * c`
on `[0, a]` and `x ↦ x + a * c` on `[0, b]`. -/
theorem illustration2_line_integral_pythagorean {a b c : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) :
    (∫ x in (0 : ℝ)..(a : ℝ), (x + (b : ℝ) * (c : ℝ))) +
      (∫ x in (0 : ℝ)..(b : ℝ), (x + (a : ℝ) * (c : ℝ))) =
      (∫ x in (0 : ℝ)..(c : ℝ), (x + 2 * (a : ℝ) * (b : ℝ))) := by
  have hpyth := ((isOrderedPythagoreanTriple_iff a b c).mp h).2.2.2
  have hpythR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by
    exact_mod_cast hpyth
  have h3 : (∫ x in (0 : ℝ)..(c : ℝ), (x + 2 * (a : ℝ) * (b : ℝ))) =
      (∫ x in (0 : ℝ)..(c : ℝ), (x + (2 * (a : ℝ)) * (b : ℝ))) := by
    congr 1
  rw [affine_line_integral_eq, affine_line_integral_eq, h3, affine_line_integral_eq]
  linear_combination (1 / 2 : ℝ) * hpythR

end

end Papers.arxiv_1504_07714
