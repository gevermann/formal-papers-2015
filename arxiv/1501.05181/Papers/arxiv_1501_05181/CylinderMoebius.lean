module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Pouzet, Hamza Si Kaddour,
   "Isomorphy up to complementation", arXiv:1501.05181v1, https://arxiv.org/abs/1501.05181.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1501_05181.ValuedHypergraphs

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-!
# Cylinder and Möbius Band Valued Graphs

This module formalizes the cylinder-versus-Möbius-band valued graphs of Section 5.1 of Maurice
Pouzet and Hamza Si Kaddour, *Isomorphy up to complementation* (`arXiv:1501.05181v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1501.05181».cylinderValuedGraph`, `moebiusValuedGraph`: `2`-uniform valued
  hypergraphs on `ZMod n × ZMod 2` (`3 ≤ n`) with palette `(ZMod n × ZMod 3) ⊕ Bool` of
  cardinality `3n + 2`.
- `Papers.«arxiv-1501.05181».not_isValuedIsoUpToGroup_cylinder_moebius`: non-isomorphy of
  `cylinderValuedGraph n` and `moebiusValuedGraph n` up to the full symmetric group `⊤` when
  `3 ≤ n`.
- `Papers.«arxiv-1501.05181».isValuedIsoUpToGroup_induce_cylinder_moebius`,
  `isValuedKHypomorphicUpToGroup_cylinder_moebius`, `card_cylinderPalette`,
  `natCard_cylinderPalette`, `two_mul_sub_one_lt_two_thirds_card_palette`: isomorphy up to `⊤` on
  every proper vertex subset, `(2n - 1)`-hypomorphy up to `⊤`, and the palette lower-bound
  inequality `(2 * n - 1 : ℚ) < (2 / 3 : ℚ) * Nat.card ((ZMod n × ZMod 3) ⊕ Bool) - 2`.

## Source correspondence

- `main.tex`, Section 5.1, `\label{3n+2}` (lines 628–690):
  `cylinderValuedGraph`, `moebiusValuedGraph`, `not_isValuedIsoUpToGroup_cylinder_moebius`,
  `isValuedIsoUpToGroup_induce_cylinder_moebius`,
  `isValuedKHypomorphicUpToGroup_cylinder_moebius`,
  `two_mul_sub_one_lt_two_thirds_card_palette`.
-/

public section

open Finset Function
open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### 1. `Lemma \ref{3n+2}` — Cylinder vs. Möbius Band Valued Graphs -/

section CylinderMoebius

/-- Pair coloring helper assigning symmetric vertex-pair functions to `2`-element subsets. -/
noncomputable def pairColor {n : ℕ}
    (f : (ZMod n × ZMod 2) → (ZMod n × ZMod 2) → (ZMod n × ZMod 3) ⊕ Bool)
    (e : Set.powersetCard (ZMod n × ZMod 2) 2) : (ZMod n × ZMod 3) ⊕ Bool := by
  classical
  let u := (e : Finset (ZMod n × ZMod 2)).toList
  exact if h : u.length = 2 then f (u[0]'(by omega)) (u[1]'(by omega)) else Sum.inr false

/-- Definitional unfolding of `pairColor`. -/
theorem pairColor_def {n : ℕ}
    (f : (ZMod n × ZMod 2) → (ZMod n × ZMod 2) → (ZMod n × ZMod 3) ⊕ Bool)
    (e : Set.powersetCard (ZMod n × ZMod 2) 2) :
    pairColor f e = (by
      classical
      let u := (e : Finset (ZMod n × ZMod 2)).toList
      exact if h : u.length = 2 then f (u[0]'(by omega)) (u[1]'(by omega))
        else Sum.inr false) := by
  rfl

/-- Evaluation of `pairColor f` on `{x, y}` for a symmetric pair function `f` and `x ≠ y`. -/
theorem pairColor_eq {n : ℕ}
    {f : (ZMod n × ZMod 2) → (ZMod n × ZMod 2) → (ZMod n × ZMod 3) ⊕ Bool}
    (hsym : ∀ x y, f x y = f y x) {x y : ZMod n × ZMod 2} (hxy : x ≠ y) :
    pairColor f ⟨{x, y}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hxy)⟩ = f x y := by
  classical
  dsimp [pairColor]
  have hlen : ({x, y} : Finset (ZMod n × ZMod 2)).toList.length = 2 := by
    rw [Finset.length_toList, Finset.card_pair hxy]
  simp only [hlen, ↓reduceDIte]
  have hmem0 : ({x, y} : Finset (ZMod n × ZMod 2)).toList[0] ∈
      ({x, y} : Finset (ZMod n × ZMod 2)) :=
    Finset.mem_toList.mp (List.getElem_mem _)
  have hmem1 : ({x, y} : Finset (ZMod n × ZMod 2)).toList[1] ∈
      ({x, y} : Finset (ZMod n × ZMod 2)) :=
    Finset.mem_toList.mp (List.getElem_mem _)
  have hnd : ({x, y} : Finset (ZMod n × ZMod 2)).toList.Nodup := Finset.nodup_toList _
  have hne : ({x, y} : Finset (ZMod n × ZMod 2)).toList[0] ≠
      ({x, y} : Finset (ZMod n × ZMod 2)).toList[1] :=
    (List.nodup_iff_getElem?_ne_getElem?.mp hnd) (i := 0) (j := 1) (by omega) (by omega) |>
      fun h0 hEq ↦ h0 (by simp [hEq])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
  rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · rw [h0, h1]
  · rw [h0, h1, hsym y x]
  · exact (hne (h0.trans h1.symm)).elim

private lemma zmod_ne_add_one {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i ≠ i + 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have h1 : (0 : ZMod n) = 1 := by
    have h0 : i + (0 : ZMod n) = i + 1 := by simpa using h
    exact add_left_cancel h0
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1.symm)
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma zmod_two_ne_add_one (j : ZMod 2) : j ≠ j + 1 := by
  fin_cases j
  · intro h; cases h
  · intro h; cases h

private lemma zmod_add_one_add_one_ne {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have h20 : (2 : ZMod n) = 0 := by
    have h' : i + (2 : ZMod n) = i + 0 := by simpa [add_assoc, one_add_one_eq_two] using h
    exact add_left_cancel h'
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h20)
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma zmod2_cases (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · left; rfl
  · right; rfl

/-- Symmetric pair-coloring function for the cylinder graph on `ZMod n × ZMod 2`. -/
noncomputable def cylPairFun (n : ℕ) (x y : ZMod n × ZMod 2) : (ZMod n × ZMod 3) ⊕ Bool :=
  if x.1 = y.1 ∧ x.2 ≠ y.2 then Sum.inr true
  else if y.1 = x.1 + 1 then
    if x.2 = y.2 then Sum.inl (x.1, 0)
    else if x.2 = 0 then Sum.inl (x.1, 1) else Sum.inl (x.1, 2)
  else if x.1 = y.1 + 1 then
    if y.2 = x.2 then Sum.inl (y.1, 0)
    else if y.2 = 0 then Sum.inl (y.1, 1) else Sum.inl (y.1, 2)
  else Sum.inr false

private lemma cylPairFun_symm {n : ℕ} (hn : 3 ≤ n) (x y : ZMod n × ZMod 2) :
    cylPairFun n x y = cylPairFun n y x := by
  dsimp [cylPairFun]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · simp [h1, h2]
    · have h2' : y.2 ≠ x.2 := Ne.symm h2
      simp [h1, h2, h2']
  · have h1' : y.1 ≠ x.1 := Ne.symm h1
    by_cases hyx : y.1 = x.1 + 1
    · simp only [hyx, zmod_ne_add_one hn x.1, (zmod_ne_add_one hn x.1).symm,
        (zmod_add_one_add_one_ne hn x.1).symm, false_and, ↓reduceIte]
    · by_cases hxy : x.1 = y.1 + 1
      · simp only [hxy, zmod_ne_add_one hn y.1, (zmod_ne_add_one hn y.1).symm,
          (zmod_add_one_add_one_ne hn y.1).symm, false_and, ↓reduceIte]
      · simp only [h1, Ne.symm h1, hyx, hxy, false_and, ↓reduceIte]

/-- Definitional unfolding of `cylPairFun`. -/
theorem cylPairFun_def (n : ℕ) (x y : ZMod n × ZMod 2) :
    cylPairFun n x y =
      if x.1 = y.1 ∧ x.2 ≠ y.2 then Sum.inr true
      else if y.1 = x.1 + 1 then
        if x.2 = y.2 then Sum.inl (x.1, 0)
        else if x.2 = 0 then Sum.inl (x.1, 1) else Sum.inl (x.1, 2)
      else if x.1 = y.1 + 1 then
        if y.2 = x.2 then Sum.inl (y.1, 0)
        else if y.2 = 0 then Sum.inl (y.1, 1) else Sum.inl (y.1, 2)
      else Sum.inr false := by
  rfl

/-- Symmetric pair-coloring function for the twisted Möbius band graph on `ZMod n × ZMod 2`. -/
noncomputable def moebiusPairFun (n : ℕ) (x y : ZMod n × ZMod 2) :
    (ZMod n × ZMod 3) ⊕ Bool :=
  if (x.1 = 0 ∧ y.1 = 1) then
    if x.2 ≠ y.2 then Sum.inl (0, 0)
    else if x.2 = 0 then Sum.inl (0, 1) else Sum.inl (0, 2)
  else if (y.1 = 0 ∧ x.1 = 1) then
    if y.2 ≠ x.2 then Sum.inl (0, 0)
    else if y.2 = 0 then Sum.inl (0, 1) else Sum.inl (0, 2)
  else cylPairFun n x y

/-- Definitional unfolding of `moebiusPairFun`. -/
theorem moebiusPairFun_def (n : ℕ) (x y : ZMod n × ZMod 2) :
    moebiusPairFun n x y =
      if (x.1 = 0 ∧ y.1 = 1) then
        if x.2 ≠ y.2 then Sum.inl (0, 0)
        else if x.2 = 0 then Sum.inl (0, 1) else Sum.inl (0, 2)
      else if (y.1 = 0 ∧ x.1 = 1) then
        if y.2 ≠ x.2 then Sum.inl (0, 0)
        else if y.2 = 0 then Sum.inl (0, 1) else Sum.inl (0, 2)
      else cylPairFun n x y := by
  rfl

private lemma moebiusPairFun_symm {n : ℕ} (hn : 3 ≤ n) (x y : ZMod n × ZMod 2) :
    moebiusPairFun n x y = moebiusPairFun n y x := by
  dsimp [moebiusPairFun]
  have h01_ne : (0 : ZMod n) ≠ 1 := by simpa using zmod_ne_add_one hn 0
  by_cases h01 : x.1 = 0 ∧ y.1 = 1
  · simp only [h01, h01_ne.symm, and_self, false_and, ↓reduceIte]
  · by_cases h10 : y.1 = 0 ∧ x.1 = 1
    · simp only [h10, h01_ne.symm, and_self, false_and, ↓reduceIte]
    · simp only [h01, h10, ↓reduceIte]
      exact cylPairFun_symm hn x y

/-- The cylinder `2`-uniform valued hypergraph on `ZMod n × ZMod 2` with palette
`(ZMod n × ZMod 3) ⊕ Bool` of cardinality `3n + 2`. -/
noncomputable def cylinderValuedGraph (n : ℕ) :
    ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool) where
  coloring := pairColor (cylPairFun n)

/-- Definitional unfolding of `cylinderValuedGraph`. -/
theorem cylinderValuedGraph_def (n : ℕ) :
    cylinderValuedGraph n = { coloring := pairColor (cylPairFun n) } := by
  rfl

@[simp, grind =]
theorem cylinderValuedGraph_coloring (n : ℕ) (e : Set.powersetCard (ZMod n × ZMod 2) 2) :
    (cylinderValuedGraph n).coloring e = pairColor (cylPairFun n) e := by
  rfl

/-- The Möbius band `2`-uniform valued hypergraph on `ZMod n × ZMod 2` obtained from
`cylinderValuedGraph n` by twisting pairs across `{0} × ZMod 2` and `{1} × ZMod 2`. -/
noncomputable def moebiusValuedGraph (n : ℕ) :
    ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool) where
  coloring := pairColor (moebiusPairFun n)

/-- Definitional unfolding of `moebiusValuedGraph`. -/
theorem moebiusValuedGraph_def (n : ℕ) :
    moebiusValuedGraph n = { coloring := pairColor (moebiusPairFun n) } := by
  rfl

@[simp, grind =]
theorem moebiusValuedGraph_coloring (n : ℕ) (e : Set.powersetCard (ZMod n × ZMod 2) 2) :
    (moebiusValuedGraph n).coloring e = pairColor (moebiusPairFun n) e := by
  rfl

/-- Evaluation of `(cylinderValuedGraph n).coloring` on `{x, y}` for `x ≠ y` (`3 ≤ n`). -/
theorem cylinderValuedGraph_coloring_pair {n : ℕ} (hn : 3 ≤ n)
    {x y : ZMod n × ZMod 2} (hxy : x ≠ y) :
    (cylinderValuedGraph n).coloring
        ⟨{x, y}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hxy)⟩ =
      cylPairFun n x y :=
  pairColor_eq (cylPairFun_symm hn) hxy

/-- Evaluation of `(moebiusValuedGraph n).coloring` on `{x, y}` for `x ≠ y` (`3 ≤ n`). -/
theorem moebiusValuedGraph_coloring_pair {n : ℕ} (hn : 3 ≤ n)
    {x y : ZMod n × ZMod 2} (hxy : x ≠ y) :
    (moebiusValuedGraph n).coloring
        ⟨{x, y}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hxy)⟩ =
      moebiusPairFun n x y :=
  pairColor_eq (moebiusPairFun_symm hn) hxy

private lemma cylPairFun_eval_rung {n : ℕ} (i : ZMod n) (j : ZMod 2) :
    cylPairFun n (i, j) (i, j + 1) = Sum.inr true := by
  dsimp [cylPairFun]
  simp [zmod_two_ne_add_one j]

private lemma cylPairFun_eval_parallel {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) (j : ZMod 2) :
    cylPairFun n (i, j) (i + 1, j) = Sum.inl (i, 0) := by
  dsimp [cylPairFun]
  simp [zmod_ne_add_one hn i]

private lemma cylPairFun_eval_diag01 {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    cylPairFun n (i, 0) (i + 1, 1) = Sum.inl (i, 1) := by
  dsimp [cylPairFun]
  have hne : i ≠ i + 1 := zmod_ne_add_one hn i
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [hne, h01]

private lemma cylPairFun_eval_diag10 {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    cylPairFun n (i, 1) (i + 1, 0) = Sum.inl (i, 2) := by
  dsimp [cylPairFun]
  have hne : i ≠ i + 1 := zmod_ne_add_one hn i
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne, h10]

private lemma moebiusPairFun_eval_ne_0 {n : ℕ} {x y : ZMod n × ZMod 2}
    (hx0 : ¬ (x.1 = 0 ∧ y.1 = 1)) (hy0 : ¬ (y.1 = 0 ∧ x.1 = 1)) :
    moebiusPairFun n x y = cylPairFun n x y := by
  dsimp [moebiusPairFun]
  simp [hx0, hy0]

private lemma moebiusPairFun_eval_01 {n : ℕ} (j j' : ZMod 2) :
    moebiusPairFun n (0, j) (1, j') =
      if j ≠ j' then Sum.inl (0, 0)
      else if j = 0 then Sum.inl (0, 1) else Sum.inl (0, 2) := by
  dsimp [moebiusPairFun]
  simp

private def auxEdgeCond {n : ℕ}
    (G : ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool))
    (e e' : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)) : Prop :=
  e.1 ≠ e.2 ∧ e'.1 ≠ e'.2 ∧
  ∃ h1 : e.1 ≠ e.2, ∃ h2 : e'.1 ≠ e'.2,
  ∃ h3 : e.1 ≠ e'.1, ∃ h4 : e.2 ≠ e'.2,
  ∃ h5 : e.1 ≠ e'.2, ∃ h6 : e.2 ≠ e'.1,
    let c12 := G.coloring ⟨{e.1, e.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h1)⟩
    let c12' := G.coloring ⟨{e'.1, e'.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h2)⟩
    let c11 := G.coloring ⟨{e.1, e'.1}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h3)⟩
    let c22 := G.coloring ⟨{e.2, e'.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h4)⟩
    let c12d := G.coloring ⟨{e.1, e'.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h5)⟩
    let c21d := G.coloring ⟨{e.2, e'.1}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h6)⟩
    c12 = c12' ∧ c11 = c22 ∧ c11 ≠ c12 ∧ c12d ≠ c21d ∧
      c12d ≠ c12 ∧ c12d ≠ c11 ∧ c21d ≠ c12 ∧ c21d ≠ c11

private lemma auxEdgeCond_iff_pairFun {n : ℕ}
    {G : ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool)}
    {pf : (ZMod n × ZMod 2) → (ZMod n × ZMod 2) → (ZMod n × ZMod 3) ⊕ Bool}
    (hcol : ∀ {x y} (hxy : x ≠ y),
      G.coloring ⟨{x, y}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hxy)⟩ = pf x y)
    (e e' : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)) :
    auxEdgeCond G e e' ↔
      (e.1 ≠ e.2 ∧ e'.1 ≠ e'.2 ∧ e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧
        pf e.1 e.2 = pf e'.1 e'.2 ∧
        pf e.1 e'.1 = pf e.2 e'.2 ∧
        pf e.1 e'.1 ≠ pf e.1 e.2 ∧
        pf e.1 e'.2 ≠ pf e.2 e'.1 ∧
        pf e.1 e'.2 ≠ pf e.1 e.2 ∧
        pf e.1 e'.2 ≠ pf e.1 e'.1 ∧
        pf e.2 e'.1 ≠ pf e.1 e.2 ∧
        pf e.2 e'.1 ≠ pf e.1 e'.1) := by
  constructor
  · rintro ⟨h1, h2, _, _, h3, h4, h5, h6, hcond⟩
    dsimp only at hcond
    rw [hcol h1, hcol h2, hcol h3, hcol h4, hcol h5, hcol h6] at hcond
    exact ⟨h1, h2, h3, h4, h5, h6, hcond⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hcond⟩
    refine ⟨h1, h2, h1, h2, h3, h4, h5, h6, ?_⟩
    dsimp only
    rw [hcol h1, hcol h2, hcol h3, hcol h4, hcol h5, hcol h6]
    exact hcond

private lemma cylPairFun_eq_inl_iff_ordered {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} {r : ZMod 3} (hc : cylPairFun n x y = Sum.inl (k, r)) :
    (x.1 = k ∧ y.1 = k + 1 ∧
        (if x.2 = y.2 then (0 : ZMod 3) else if x.2 = 0 then 1 else 2) = r) ∨
      (y.1 = k ∧ x.1 = k + 1 ∧
        (if y.2 = x.2 then (0 : ZMod 3) else if y.2 = 0 then 1 else 2) = r) := by
  have hpush (a b : ZMod 2) (p : ZMod n) :
      (if a = b then (Sum.inl (p, (0 : ZMod 3)) : (ZMod n × ZMod 3) ⊕ Bool)
        else if a = 0 then Sum.inl (p, 1) else Sum.inl (p, 2)) =
      Sum.inl (p, if a = b then 0 else if a = 0 then 1 else 2) := by
    split_ifs <;> rfl
  dsimp [cylPairFun] at hc
  by_cases h1 : x.1 = y.1 ∧ x.2 ≠ y.2
  · simp [h1] at hc
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)] at hc
    by_cases h2 : y.1 = x.1 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), hpush] at hc
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
      exact Or.inl ⟨hc.1, h2.trans (congrArg (· + 1) hc.1), hc.2⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)] at hc
      by_cases h5 : x.1 = y.1 + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h5).elim), hpush] at hc
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
        exact Or.inr ⟨hc.1, h5.trans (congrArg (· + 1) hc.1), hc.2⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h5 h).elim)] at hc; simp at hc

private lemma cylPairFun_eq_inl_diag1 {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} (hc : cylPairFun n x y = Sum.inl (k, 1)) :
    (x = (k, 0) ∧ y = (k + 1, 1)) ∨ (x = (k + 1, 1) ∧ y = (k, 0)) := by
  rcases cylPairFun_eq_inl_iff_ordered hc with ⟨hx1, hy1, hr⟩ | ⟨hy1, hx1, hr⟩ <;>
    rcases zmod2_cases x.2 with hx2 | hx2 <;> rcases zmod2_cases y.2 with hy2 | hy2 <;>
    simp only [hx2, hy2, ↓reduceIte] at hr <;>
    first | exact absurd hr (by decide) | exact Or.inl ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩ |
      exact Or.inr ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩

private lemma cylPairFun_eq_inl_diag2 {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} (hc : cylPairFun n x y = Sum.inl (k, 2)) :
    (x = (k, 1) ∧ y = (k + 1, 0)) ∨ (x = (k + 1, 0) ∧ y = (k, 1)) := by
  rcases cylPairFun_eq_inl_iff_ordered hc with ⟨hx1, hy1, hr⟩ | ⟨hy1, hx1, hr⟩ <;>
    rcases zmod2_cases x.2 with hx2 | hx2 <;> rcases zmod2_cases y.2 with hy2 | hy2 <;>
    simp only [hx2, hy2, ↓reduceIte] at hr <;>
    first | exact absurd hr (by decide) | exact Or.inl ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩ |
      exact Or.inr ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩

private lemma cylPairFun_eq_inr_true {n : ℕ} {x y : ZMod n × ZMod 2}
    (hc : cylPairFun n x y = Sum.inr true) :
    x.1 = y.1 ∧ x.2 ≠ y.2 := by
  dsimp [cylPairFun] at hc
  split_ifs at hc with h1 <;> simp_all

private lemma cylPairFun_eq_inl_zero {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} (hc : cylPairFun n x y = Sum.inl (k, 0)) :
    (x = (k, 0) ∧ y = (k + 1, 0)) ∨ (x = (k, 1) ∧ y = (k + 1, 1)) ∨
    (x = (k + 1, 0) ∧ y = (k, 0)) ∨ (x = (k + 1, 1) ∧ y = (k, 1)) := by
  rcases cylPairFun_eq_inl_iff_ordered hc with ⟨hx1, hy1, hr⟩ | ⟨hy1, hx1, hr⟩ <;>
    rcases zmod2_cases x.2 with hx2 | hx2 <;> rcases zmod2_cases y.2 with hy2 | hy2 <;>
    simp only [hx2, hy2, ↓reduceIte] at hr <;>
    first | exact absurd hr (by decide) | exact Or.inl ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩ |
      exact Or.inr (Or.inl ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩)) |
      exact Or.inr (Or.inr (Or.inr ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩))

private lemma cylPairFun_eq_cylPairFun_non_false {n : ℕ}
    {x y z w : ZMod n × ZMod 2}
    (hne : ({x, y} : Finset (ZMod n × ZMod 2)) ≠ {z, w})
    (hc : cylPairFun n x y = cylPairFun n z w)
    (hnf : cylPairFun n x y ≠ Sum.inr false) :
    (cylPairFun n x y = Sum.inr true) ∨ (∃ k, cylPairFun n x y = Sum.inl (k, 0)) := by
  cases hval : cylPairFun n x y with
  | inr b =>
    cases b
    · exact (hnf hval).elim
    · exact Or.inl rfl
  | inl p =>
    rcases p with ⟨k, r⟩
    fin_cases r
    · exact Or.inr ⟨k, rfl⟩
    · rcases cylPairFun_eq_inl_diag1 hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases cylPairFun_eq_inl_diag1 (hc.symm.trans hval) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact (hne rfl).elim | exact (hne (Finset.pair_comm _ _)).elim
    · rcases cylPairFun_eq_inl_diag2 hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases cylPairFun_eq_inl_diag2 (hc.symm.trans hval) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact (hne rfl).elim | exact (hne (Finset.pair_comm _ _)).elim

private lemma cylPairFun_eq_inr_false_fst_change {n : ℕ} {a b c d : ZMod n × ZMod 2}
    (h1 : a.1 = c.1) (h2 : b.1 = d.1) (hne : c ≠ d)
    (hf : cylPairFun n a b = Sum.inr false) :
    cylPairFun n c d = Sum.inr false ∨ (c.1 = d.1 ∧ c.2 ≠ d.2) := by
  dsimp [cylPairFun] at hf ⊢
  rw [← h1, ← h2]
  by_cases hab : a.1 = b.1
  · have ha2 : a.2 = b.2 := by
      by_contra h2ne
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hab, h2ne⟩).elim)] at hf; simp at hf
    by_cases hcd2 : c.2 = d.2
    · exact (hne (Prod.ext (h1.symm.trans (hab.trans h2)) hcd2)).elim
    · exact Or.inr ⟨hab, hcd2⟩
  · have hplus : ¬ b.1 = a.1 + 1 := by
      intro hp
      rw [ite_eq_right_iff.mpr (fun ha ↦ (hab ha.1).elim)] at hf
      rw [ite_eq_left_iff.mpr (fun ha ↦ (ha hp).elim)] at hf
      split_ifs at hf
    have hminus : ¬ a.1 = b.1 + 1 := by
      intro hm
      rw [ite_eq_right_iff.mpr (fun ha ↦ (hab ha.1).elim)] at hf
      rw [ite_eq_right_iff.mpr (fun ha ↦ (hplus ha).elim)] at hf
      rw [ite_eq_left_iff.mpr (fun ha ↦ (ha hm).elim)] at hf
      split_ifs at hf
    exact Or.inl (by simp [hab, hplus, hminus])

private lemma cylPairFun_eval_rung01 {n : ℕ} (k : ZMod n) :
    cylPairFun n (k, 0) (k, 1) = Sum.inr true := by simp [cylPairFun]

private lemma cylPairFun_eval_rung10 {n : ℕ} (k : ZMod n) :
    cylPairFun n (k, 1) (k, 0) = Sum.inr true := by simp [cylPairFun]

private lemma cyl_auxEdgeCond_of_cond {n : ℕ} (hn : 3 ≤ n)
    {u v : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)}
    (hcond : auxEdgeCond (cylinderValuedGraph n) u v) :
    ((u.1.1 = u.2.1 ∧ u.1.2 ≠ u.2.2) ∧ (v.1.1 = v.2.1 ∧ v.1.2 ≠ v.2.2) ∧
      ((v.1 = (u.1.1 + 1, u.1.2) ∧ v.2 = (u.1.1 + 1, u.2.2)) ∨
       (u.1 = (v.1.1 + 1, v.1.2) ∧ u.2 = (v.1.1 + 1, v.2.2)))) ∨
    (∃ k : ZMod n,
      (u.1 = (k, 0) ∧ u.2 = (k + 1, 0) ∧ v.1 = (k, 1) ∧ v.2 = (k + 1, 1)) ∨
      (u.1 = (k, 1) ∧ u.2 = (k + 1, 1) ∧ v.1 = (k, 0) ∧ v.2 = (k + 1, 0)) ∨
      (u.1 = (k + 1, 0) ∧ u.2 = (k, 0) ∧ v.1 = (k + 1, 1) ∧ v.2 = (k, 1)) ∨
      (u.1 = (k + 1, 1) ∧ u.2 = (k, 1) ∧ v.1 = (k + 1, 0) ∧ v.2 = (k, 0))) := by
  rw [auxEdgeCond_iff_pairFun (cylinderValuedGraph_coloring_pair hn)] at hcond
  rcases hcond with ⟨h1, h2, h3, h4, h5, h6, h12, h11, h11_12, hdiag, h1d_12, h1d_11, _, _⟩
  have hne_fin : ({u.1, u.2} : Finset (ZMod n × ZMod 2)) ≠ {v.1, v.2} := by
    intro heq
    have hu1 : u.1 ∈ ({v.1, v.2} : Finset (ZMod n × ZMod 2)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    exact hu1.elim h3 h5
  have hne11 : ({u.1, v.1} : Finset (ZMod n × ZMod 2)) ≠ {u.2, v.2} := by
    intro heq
    have h : u.1 ∈ ({u.2, v.2} : Finset (ZMod n × ZMod 2)) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim h1 h5
  have hnf12 : cylPairFun n u.1 u.2 ≠ Sum.inr false := by
    intro hf
    rcases cylPairFun_eq_cylPairFun_non_false hne11 h11
        (fun h ↦ h11_12 (h.trans hf.symm)) with h11t | ⟨k, h11z⟩
    · have hu1v1 := cylPairFun_eq_inr_true h11t
      have hu2v2 := cylPairFun_eq_inr_true (h11.symm.trans h11t)
      rcases cylPairFun_eq_inr_false_fst_change rfl hu2v2.1 h5 hf with hf' | ⟨huv1, _⟩
      · exact h1d_12 (hf'.trans hf.symm)
      · have hu1u2 : u.1.1 = u.2.1 := huv1.trans hu2v2.1.symm
        have hfalse : cylPairFun n u.1 u.2 = Sum.inr false := hf
        dsimp [cylPairFun] at hfalse
        have hu2 : u.1.2 = u.2.2 := by
          by_contra hne2; simp [hu1u2, hne2] at hfalse
        exact h1 (Prod.ext hu1u2 hu2)
    · have hc22 : cylPairFun n u.2 v.2 = Sum.inl (k, 0) := h11.symm.trans h11z
      rcases cylPairFun_eq_inl_zero h11z with
          ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases cylPairFun_eq_inl_zero hc22 with
          ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        first
        | exact (h1 (hu1.trans h2a.symm)).elim
        | (rw [hu1, h2a] at hf;
           try rw [cylPairFun_symm hn (k + 1, _)] at hf;
           first
           | rw [cylPairFun_eval_rung01] at hf
           | rw [cylPairFun_eval_rung10] at hf
           | rw [cylPairFun_eval_parallel hn] at hf
           | rw [cylPairFun_eval_diag01 hn] at hf
           | rw [cylPairFun_eval_diag10 hn] at hf;
           simp at hf)
  rcases cylPairFun_eq_cylPairFun_non_false hne_fin h12 hnf12 with h12t | ⟨k, h12z⟩
  · left
    have hu_rung := cylPairFun_eq_inr_true h12t
    have hv_rung := cylPairFun_eq_inr_true (h12.symm.trans h12t)
    refine ⟨hu_rung, hv_rung, ?_⟩
    have hnf11 : cylPairFun n u.1 v.1 ≠ Sum.inr false := by
      intro hf
      rcases cylPairFun_eq_inr_false_fst_change rfl hv_rung.1 h5 hf with hf' | ⟨huv1, huv2⟩
      · exact h1d_11 (hf'.trans hf.symm)
      · have htrue : cylPairFun n u.1 v.2 = Sum.inr true := by
          dsimp [cylPairFun]; simp [huv1, huv2]
        exact h1d_12 (htrue.trans h12t.symm)
    rcases cylPairFun_eq_cylPairFun_non_false hne11 h11 hnf11 with h11t | ⟨k, h11z⟩
    · exact (h11_12 (h11t.trans h12t.symm)).elim
    · have h22z : cylPairFun n u.2 v.2 = Sum.inl (k, 0) := h11.symm.trans h11z
      rcases cylPairFun_eq_inl_zero h11z with
          ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases cylPairFun_eq_inl_zero h22z with
          ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
        first
        | exact (h1 (hu1.trans hu2.symm)).elim
        | (exfalso; have := hu_rung.1; rw [hu1, hu2] at this;
           first | exact zmod_ne_add_one hn k this | exact zmod_ne_add_one hn k this.symm)
        | (rw [hu1, hv1, hu2, hv2]; exact Or.inl ⟨rfl, rfl⟩)
        | (rw [hu1, hv1, hu2, hv2]; exact Or.inr ⟨rfl, rfl⟩)
  · right
    have hv12z : cylPairFun n v.1 v.2 = Sum.inl (k, 0) := h12.symm.trans h12z
    rcases cylPairFun_eq_inl_zero h12z with
        ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      rcases cylPairFun_eq_inl_zero hv12z with
        ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
      first
      | exact (h3 (hu1.trans hv1.symm)).elim
      | exact ⟨k, Or.inl ⟨hu1, hu2, hv1, hv2⟩⟩
      | exact ⟨k, Or.inr (Or.inl ⟨hu1, hu2, hv1, hv2⟩)⟩
      | exact ⟨k, Or.inr (Or.inr (Or.inl ⟨hu1, hu2, hv1, hv2⟩))⟩
      | exact ⟨k, Or.inr (Or.inr (Or.inr ⟨hu1, hu2, hv1, hv2⟩))⟩
      | (exfalso; rw [h12z, hu1, hv1] at h11_12;
         try rw [cylPairFun_symm hn (k + 1, _)] at h11_12;
         rw [cylPairFun_eval_parallel hn] at h11_12; exact h11_12 rfl)
      | (exfalso; rw [hu1, hu2, hv1, hv2] at h11;
         try rw [cylPairFun_symm hn (k + 1, 0) (k, 1)] at h11;
         try rw [cylPairFun_symm hn (k + 1, 1) (k, 0)] at h11;
         rw [cylPairFun_eval_diag01 hn k, cylPairFun_eval_diag10 hn k] at h11;
         simp only [Sum.inl.injEq, Prod.mk.injEq] at h11; exact absurd h11.2 (by decide))

private lemma cyl_auxEdgeCond_rung_next {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) (j : ZMod 2) :
    auxEdgeCond (cylinderValuedGraph n)
      ((i, j), (i, j + 1)) ((i + 1, j), (i + 1, j + 1)) := by
  rw [auxEdgeCond_iff_pairFun (cylinderValuedGraph_coloring_pair hn)]
  have hj : j ≠ j + 1 := zmod_two_ne_add_one j
  have hi : i ≠ i + 1 := zmod_ne_add_one hn i
  refine ⟨by simp [hj], by simp [hj], by simp [hi], by simp [hi],
    by simp [hi], by simp [hi], ?_, ?_, ?_, ?_⟩
  · rw [cylPairFun_eval_rung i j, cylPairFun_eval_rung (i + 1) j]
  · rw [cylPairFun_eval_parallel hn i j, cylPairFun_eval_parallel hn i (j + 1)]
  · rw [cylPairFun_eval_parallel hn i j, cylPairFun_eval_rung i j]; simp
  · rcases zmod2_cases j with rfl | rfl
    · simp only [zero_add, cylPairFun_eval_diag01 hn i, cylPairFun_eval_diag10 hn i,
        cylPairFun_eval_rung01, cylPairFun_eval_parallel hn i 0, ne_eq, Sum.inl.injEq,
        Prod.mk.injEq, true_and, reduceCtorEq, not_false_eq_true]
      refine ⟨by decide, by decide, by decide⟩
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      dsimp only
      rw [h11]
      simp only [cylPairFun_eval_diag10 hn i, cylPairFun_eval_diag01 hn i,
        cylPairFun_eval_rung10, cylPairFun_eval_parallel hn i 1, ne_eq, Sum.inl.injEq,
        Prod.mk.injEq, true_and, reduceCtorEq, not_false_eq_true]
      refine ⟨by decide, by decide, by decide⟩

private lemma auxEdgeCond_map {n : ℕ}
    {G G' : ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool)}
    {f : (ZMod n × ZMod 2) ≃ (ZMod n × ZMod 2)}
    {σ : Equiv.Perm ((ZMod n × ZMod 3) ⊕ Bool)}
    (hcol : ∀ e, G'.coloring (powersetCardEquiv f 2 e) = σ (G.coloring e))
    {u v : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)}
    (hcond : auxEdgeCond G u v) :
    auxEdgeCond G' (f u.1, f u.2) (f v.1, f v.2) := by
  rcases hcond with ⟨h1, h2, _, _, h3, h4, h5, h6, h12, h11, h11_12, hdiag, h1d_12, h1d_11,
    h2d_12, h2d_11⟩
  refine ⟨f.injective.ne h1, f.injective.ne h2, f.injective.ne h1, f.injective.ne h2,
    f.injective.ne h3, f.injective.ne h4, f.injective.ne h5, f.injective.ne h6, ?_⟩
  have hmap : ∀ (a b : ZMod n × ZMod 2) (hab : a ≠ b) (hfab : f a ≠ f b),
      (⟨{f a, f b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hfab)⟩ :
        Set.powersetCard (ZMod n × ZMod 2) 2) =
      powersetCardEquiv f 2 ⟨{a, b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab)⟩ := by
    intro a b _ _; ext z; simp [powersetCardEquiv_val]
  dsimp only
  rw [hmap u.1 u.2 h1 (f.injective.ne h1), hmap v.1 v.2 h2 (f.injective.ne h2),
    hmap u.1 v.1 h3 (f.injective.ne h3), hmap u.2 v.2 h4 (f.injective.ne h4),
    hmap u.1 v.2 h5 (f.injective.ne h5), hmap u.2 v.1 h6 (f.injective.ne h6),
    hcol, hcol, hcol, hcol, hcol, hcol]
  exact ⟨congrArg σ h12, congrArg σ h11, σ.injective.ne h11_12, σ.injective.ne hdiag,
    σ.injective.ne h1d_12, σ.injective.ne h1d_11, σ.injective.ne h2d_12,
    σ.injective.ne h2d_11⟩

private lemma moebiusPairFun_eq_cylPairFun_swap1 {n : ℕ} (hn : 3 ≤ n)
    (x y : ZMod n × ZMod 2)
    (hx : x.1 = 0 ∨ x.1 = 1) (hy : y.1 = 0 ∨ y.1 = 1) :
    let sw : (ZMod n × ZMod 2) → (ZMod n × ZMod 2) :=
      fun p ↦ if p.1 = 1 then (p.1, p.2 + 1) else p
    moebiusPairFun n x y = cylPairFun n (sw x) (sw y) := by
  intro sw
  have h0_ne_1 : (0 : ZMod n) ≠ 1 := by simpa using zmod_ne_add_one hn 0
  have h01_case : ∀ (a b : ZMod 2),
      moebiusPairFun n (0, a) (1, b) = cylPairFun n (0, a) (1, b + 1) := by
    intro a b
    rw [moebiusPairFun_eval_01]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rw [show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod n) = 0 + 1 by simp,
        cylPairFun_eval_diag01 hn 0]; simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod n) = 0 + 1 by simp,
        cylPairFun_eval_parallel hn 0 0]; simp
    · rw [show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod n) = 0 + 1 by simp,
        cylPairFun_eval_parallel hn 0 1]; simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod n) = 0 + 1 by simp,
        cylPairFun_eval_diag10 hn 0]; simp
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · simp only [sw, hx0, hy0, h0_ne_1, ↓reduceIte]
    exact moebiusPairFun_eval_ne_0 (fun ⟨_, h⟩ ↦ h0_ne_1 (hy0.symm.trans h))
      (fun ⟨_, h⟩ ↦ h0_ne_1 (hx0.symm.trans h))
  · rw [show x = (0, x.2) from Prod.ext hx0 rfl, show y = (1, y.2) from Prod.ext hy1 rfl]
    simp only [sw, h0_ne_1, ↓reduceIte]
    exact h01_case x.2 y.2
  · rw [show x = (1, x.2) from Prod.ext hx1 rfl, show y = (0, y.2) from Prod.ext hy0 rfl,
      moebiusPairFun_symm hn, cylPairFun_symm hn]
    simp only [sw, h0_ne_1, ↓reduceIte]
    exact h01_case y.2 x.2
  · simp only [sw, hx1, hy1, ↓reduceIte]
    rw [moebiusPairFun_eval_ne_0 (fun ⟨h, _⟩ ↦ h0_ne_1 (h.symm.trans hx1))
      (fun ⟨h, _⟩ ↦ h0_ne_1 (h.symm.trans hy1))]
    dsimp [cylPairFun]
    have h10 : (1 : ZMod n) ≠ 1 + 1 := zmod_ne_add_one hn 1
    by_cases h2 : x.2 = y.2
    · simp [hx1, hy1, h2, h10]
    · simp [hx1, hy1, h2]

private lemma zmod2_add_one_add_one (j : ZMod 2) : j + 1 + 1 = j := by
  rcases zmod2_cases j with rfl | rfl <;> decide

private lemma zmod2_eq_add_one_of_ne {j j' : ZMod 2} (h : j ≠ j') : j' = j + 1 := by
  rcases zmod2_cases j with rfl | rfl <;> rcases zmod2_cases j' with rfl | rfl <;>
    first | contradiction | decide

private lemma zmod2_add_eq_iff {a b c : ZMod 2} : a + b = c ↔ a = c + b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> decide

private lemma auxEdgeCond_symm {n : ℕ}
    {G : ValuedHypergraph 2 (ZMod n × ZMod 2) ((ZMod n × ZMod 3) ⊕ Bool)}
    {u v : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)} (h : auxEdgeCond G u v) :
    auxEdgeCond G v u := by
  rcases h with ⟨h1, h2, _, _, h3, h4, h5, h6, h12, h11, h11_12, hdiag,
    h1d_12, h1d_11, h2d_12, h2d_11⟩
  refine ⟨h2, h1, h2, h1, h3.symm, h4.symm, h6.symm, h5.symm, ?_⟩
  have hcomm : ∀ (a b : ZMod n × ZMod 2) (hab : a ≠ b),
      (⟨{b, a}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab.symm)⟩ :
        Set.powersetCard (ZMod n × ZMod 2) 2) =
      ⟨{a, b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab)⟩ :=
    fun a b _ ↦ Subtype.ext (Finset.pair_comm b a)
  dsimp only
  rw [hcomm u.1 v.1 h3, hcomm u.2 v.2 h4, hcomm u.2 v.1 h6, hcomm u.1 v.2 h5]
  exact ⟨h12.symm, h11, fun heq ↦ h11_12 (heq.trans h12.symm), hdiag.symm,
    fun heq ↦ h2d_12 (heq.trans h12.symm), h2d_11,
    fun heq ↦ h1d_12 (heq.trans h12.symm), h1d_11⟩

private lemma cylPairFun_eq_inl_fst {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} {r : ZMod 3} (hc : cylPairFun n x y = Sum.inl (k, r)) :
    (x.1 = k ∧ y.1 = k + 1) ∨ (y.1 = k ∧ x.1 = k + 1) :=
  (cylPairFun_eq_inl_iff_ordered hc).imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)

private lemma moebiusPairFun_eq_inr_true {n : ℕ} {x y : ZMod n × ZMod 2}
    (hc : moebiusPairFun n x y = Sum.inr true) :
    x.1 = y.1 ∧ x.2 ≠ y.2 := by
  dsimp [moebiusPairFun] at hc
  by_cases h01 : x.1 = 0 ∧ y.1 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h01).elim)] at hc
    split_ifs at hc
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h01 h).elim)] at hc
    by_cases h10 : y.1 = 0 ∧ x.1 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h10).elim)] at hc
      split_ifs at hc
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim)] at hc
      exact cylPairFun_eq_inr_true hc

private lemma moebiusPairFun_eq_inl_fst {n : ℕ} {x y : ZMod n × ZMod 2}
    {k : ZMod n} {r : ZMod 3} (hc : moebiusPairFun n x y = Sum.inl (k, r)) :
    (x.1 = k ∨ x.1 = k + 1) ∧ (y.1 = k ∨ y.1 = k + 1) := by
  dsimp [moebiusPairFun] at hc
  by_cases h01 : x.1 = 0 ∧ y.1 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h01).elim)] at hc
    have hk : (0 : ZMod n) = k := by
      split_ifs at hc <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at hc <;> exact hc.1
    exact ⟨Or.inl (h01.1.trans hk), Or.inr (by rw [← hk, zero_add, h01.2])⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h01 h).elim)] at hc
    by_cases h10 : y.1 = 0 ∧ x.1 = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h10).elim)] at hc
      have hk : (0 : ZMod n) = k := by
        split_ifs at hc <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at hc <;> exact hc.1
      exact ⟨Or.inr (by rw [← hk, zero_add, h10.2]), Or.inl (h10.1.trans hk)⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h10 h).elim)] at hc
      rcases cylPairFun_eq_inl_fst hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨Or.inl hx, Or.inr hy⟩
      · exact ⟨Or.inr hx, Or.inl hy⟩

private lemma moebiusPairFun_eq_non_false_pair_fst {n : ℕ}
    {x y z w : ZMod n × ZMod 2}
    (hc : moebiusPairFun n x y = moebiusPairFun n z w)
    (hnf : moebiusPairFun n x y ≠ Sum.inr false) :
    ∃ p q : ZMod n, (x.1 = p ∨ x.1 = q) ∧ (y.1 = p ∨ y.1 = q) ∧
      (z.1 = p ∨ z.1 = q) ∧ (w.1 = p ∨ w.1 = q) := by
  cases hval : moebiusPairFun n x y with
  | inr b =>
    cases b
    · exact (hnf hval).elim
    · have hxy := moebiusPairFun_eq_inr_true hval
      have hzw := moebiusPairFun_eq_inr_true (hc.symm.trans hval)
      exact ⟨x.1, z.1, Or.inl rfl, Or.inl hxy.1.symm, Or.inr rfl, Or.inr hzw.1.symm⟩
  | inl pr =>
    rcases pr with ⟨k, r⟩
    have hxy := moebiusPairFun_eq_inl_fst hval
    have hzw := moebiusPairFun_eq_inl_fst (hc.symm.trans hval)
    exact ⟨k, k + 1, hxy.1, hxy.2, hzw.1, hzw.2⟩

private def swapCol1 {n : ℕ} (p : ZMod n × ZMod 2) : ZMod n × ZMod 2 :=
  if p.1 = 1 then (1, p.2 + 1) else p

private lemma swapCol1_fst {n : ℕ} (p : ZMod n × ZMod 2) : (swapCol1 p).1 = p.1 := by
  dsimp [swapCol1]; split_ifs with h; exacts [h.symm, rfl]

private lemma swapCol1_involutive {n : ℕ} (p : ZMod n × ZMod 2) :
    swapCol1 (swapCol1 p) = p := by
  dsimp [swapCol1]; split_ifs with h1 h2
  exacts [Prod.ext h1.symm (zmod2_add_one_add_one p.2), (h2 rfl).elim, rfl]

private lemma swapCol1_injective {n : ℕ} : Function.Injective (@swapCol1 n) :=
  Function.Involutive.injective swapCol1_involutive

private lemma swapCol1_shift2 {n : ℕ} (p : ZMod n × ZMod 2) :
    swapCol1 (p.1, p.2 + 1) = ((swapCol1 p).1, (swapCol1 p).2 + 1) := by
  dsimp [swapCol1]; split_ifs <;> rfl

private lemma moebiusPairFun_eq_cylPairFun_swapCol1_right {n : ℕ}
    {x y : ZMod n × ZMod 2} (hy0 : y.1 ≠ 0) (hy1 : y.1 ≠ 1) (hy2 : y.1 ≠ 2) :
    moebiusPairFun n x y = cylPairFun n (swapCol1 x) (swapCol1 y) := by
  have hswy : swapCol1 y = y := by simp [swapCol1, hy1]
  rw [hswy, moebiusPairFun_eval_ne_0 (fun h ↦ hy1 h.2) (fun h ↦ hy0 h.1)]
  by_cases hx1 : x.1 = 1
  · have hswx : (swapCol1 x).1 = 1 := by rw [swapCol1_fst, hx1]
    have h1y : (1 : ZMod n) ≠ y.1 := hy1.symm
    have hy12 : y.1 ≠ (1 : ZMod n) + 1 := by simpa [one_add_one_eq_two] using hy2
    have h1yp : (1 : ZMod n) ≠ y.1 + 1 := fun h ↦
      hy0 (add_right_cancel (by simpa using h : (0 : ZMod n) + 1 = y.1 + 1)).symm
    dsimp [cylPairFun]
    simp only [hx1, hswx, h1y, hy12, h1yp, false_and, ↓reduceIte]
  · rw [show swapCol1 x = x by simp [swapCol1, hx1]]

private lemma moebiusPairFun_eq_cylPairFun_swapCol1 {n : ℕ} (hn : 3 ≤ n)
    {x y : ZMod n × ZMod 2} (hx2 : x.1 ≠ 2) (hy2 : y.1 ≠ 2) :
    moebiusPairFun n x y = cylPairFun n (swapCol1 x) (swapCol1 y) := by
  by_cases hx01 : x.1 = 0 ∨ x.1 = 1
  · by_cases hy01 : y.1 = 0 ∨ y.1 = 1
    · have hsw (z : ZMod n × ZMod 2) :
          swapCol1 z = (if z.1 = 1 then (z.1, z.2 + 1) else z) := by
        dsimp [swapCol1]; split_ifs with hz; exacts [by rw [hz], rfl]
      rw [hsw x, hsw y]
      exact moebiusPairFun_eq_cylPairFun_swap1 hn x y hx01 hy01
    · push Not at hy01
      exact moebiusPairFun_eq_cylPairFun_swapCol1_right hy01.1 hy01.2 hy2
  · push Not at hx01
    rw [moebiusPairFun_symm hn, cylPairFun_symm hn (swapCol1 x) (swapCol1 y)]
    exact moebiusPairFun_eq_cylPairFun_swapCol1_right hx01.1 hx01.2 hx2

private lemma cyl_horiz_branch_unique {n : ℕ} (hn : 3 ≤ n)
    {u v : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)} {k : ZMod n}
    (h : (u.1 = (k, 0) ∧ u.2 = (k + 1, 0) ∧ v.1 = (k, 1) ∧ v.2 = (k + 1, 1)) ∨
      (u.1 = (k, 1) ∧ u.2 = (k + 1, 1) ∧ v.1 = (k, 0) ∧ v.2 = (k + 1, 0)) ∨
      (u.1 = (k + 1, 0) ∧ u.2 = (k, 0) ∧ v.1 = (k + 1, 1) ∧ v.2 = (k, 1)) ∨
      (u.1 = (k + 1, 1) ∧ u.2 = (k, 1) ∧ v.1 = (k + 1, 0) ∧ v.2 = (k, 0))) :
    u.1.1 ≠ u.2.1 ∧ v = ((u.1.1, u.1.2 + 1), (u.2.1, u.2.2 + 1)) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    exact ⟨by first | exact zmod_ne_add_one hn k | exact (zmod_ne_add_one hn k).symm,
      by simp [show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide]⟩

private lemma moebius_auxEdgeCond_of_cond {n : ℕ} (hn : 3 ≤ n)
    {u v : (ZMod n × ZMod 2) × (ZMod n × ZMod 2)}
    (hcond : auxEdgeCond (moebiusValuedGraph n) u v) :
    ((u.1.1 = u.2.1 ∧ u.1.2 ≠ u.2.2) ∧ (v.1.1 = v.2.1 ∧ v.1.2 ≠ v.2.2) ∧
      ((v.1.1 = u.1.1 + 1 ∧ v.1.2 = u.1.2 + if u.1.1 = 0 then 1 else 0) ∨
       (u.1.1 = v.1.1 + 1 ∧ u.1.2 = v.1.2 + if v.1.1 = 0 then 1 else 0))) ∨
    (u.1.1 ≠ u.2.1 ∧ v = ((u.1.1, u.1.2 + 1), (u.2.1, u.2.2 + 1))) := by
  have hm := (auxEdgeCond_iff_pairFun (moebiusValuedGraph_coloring_pair hn) u v).mp hcond
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h12, h11, h11_12, hdiag,
    h1d_12, h1d_11, h2d_12, h2d_11⟩
  have htwo : ∃ p q : ZMod n, (u.1.1 = p ∨ u.1.1 = q) ∧ (u.2.1 = p ∨ u.2.1 = q) ∧
      (v.1.1 = p ∨ v.1.1 = q) ∧ (v.2.1 = p ∨ v.2.1 = q) := by
    by_cases hnf12 : moebiusPairFun n u.1 u.2 = Sum.inr false
    · have hnf11 : moebiusPairFun n u.1 v.1 ≠ Sum.inr false :=
        fun h ↦ h11_12 (h.trans hnf12.symm)
      obtain ⟨p, q, hu1, hv1, hu2, hv2⟩ := moebiusPairFun_eq_non_false_pair_fst h11 hnf11
      exact ⟨p, q, hu1, hu2, hv1, hv2⟩
    · exact moebiusPairFun_eq_non_false_pair_fst h12 hnf12
  obtain ⟨p, q, hu1pq, hu2pq, hv1pq, hv2pq⟩ := htwo
  have h01 : (0 : ZMod n) ≠ 1 := by simpa using zmod_ne_add_one hn 0
  have h12_ne : (1 : ZMod n) ≠ 2 := by simpa [one_add_one_eq_two] using zmod_ne_add_one hn 1
  have h20 : (2 : ZMod n) ≠ 0 := by
    simpa [one_add_one_eq_two] using zmod_add_one_add_one_ne hn 0
  have hnot3 : ¬ (((0 : ZMod n) = p ∨ (0 : ZMod n) = q) ∧
      ((1 : ZMod n) = p ∨ (1 : ZMod n) = q) ∧
      ((2 : ZMod n) = p ∨ (2 : ZMod n) = q)) := by
    rintro ⟨h0, h1p, h2p⟩
    rcases h0 with h0 | h0 <;> rcases h1p with h1p | h1p <;> rcases h2p with h2p | h2p <;>
      first | exact h01 (h0.trans h1p.symm) | exact h12_ne (h1p.trans h2p.symm) |
        exact h20 (h2p.trans h0.symm)
  by_cases h01_both : ((0 : ZMod n) = p ∨ (0 : ZMod n) = q) ∧
      ((1 : ZMod n) = p ∨ (1 : ZMod n) = q)
  · have hno2 : ¬ ((2 : ZMod n) = p ∨ (2 : ZMod n) = q) :=
      fun h2p ↦ hnot3 ⟨h01_both.1, h01_both.2, h2p⟩
    have hn2 : ∀ z : ZMod n, (z = p ∨ z = q) → z ≠ 2 := by
      rintro z hzp rfl; exact hno2 hzp
    have hu1_2 := hn2 _ hu1pq
    have hu2_2 := hn2 _ hu2pq
    have hv1_2 := hn2 _ hv1pq
    have hv2_2 := hn2 _ hv2pq
    have heq12 := moebiusPairFun_eq_cylPairFun_swapCol1 hn hu1_2 hu2_2
    have heqv12 := moebiusPairFun_eq_cylPairFun_swapCol1 hn hv1_2 hv2_2
    have heq11 := moebiusPairFun_eq_cylPairFun_swapCol1 hn hu1_2 hv1_2
    have heq22 := moebiusPairFun_eq_cylPairFun_swapCol1 hn hu2_2 hv2_2
    have heq1d := moebiusPairFun_eq_cylPairFun_swapCol1 hn hu1_2 hv2_2
    have heq2d := moebiusPairFun_eq_cylPairFun_swapCol1 hn hu2_2 hv1_2
    have hcyl : auxEdgeCond (cylinderValuedGraph n)
        (swapCol1 u.1, swapCol1 u.2) (swapCol1 v.1, swapCol1 v.2) := by
      rw [auxEdgeCond_iff_pairFun (cylinderValuedGraph_coloring_pair hn)]
      refine ⟨swapCol1_injective.ne h1, swapCol1_injective.ne h2,
        swapCol1_injective.ne h3, swapCol1_injective.ne h4,
        swapCol1_injective.ne h5, swapCol1_injective.ne h6, ?_⟩
      dsimp only
      rw [← heq12, ← heqv12, ← heq11, ← heq22, ← heq1d, ← heq2d]
      exact ⟨h12, h11, h11_12, hdiag, h1d_12, h1d_11, h2d_12, h2d_11⟩
    have hstep_twist : ∀ {a b : ZMod n × ZMod 2}, b.1 ≠ 2 →
        swapCol1 b = ((swapCol1 a).1 + 1, (swapCol1 a).2) →
        b.1 = a.1 + 1 ∧ b.2 = a.2 + if a.1 = 0 then 1 else 0 := by
      intro a b hb2 hs
      have hb1 : b.1 = a.1 + 1 := by simpa [swapCol1_fst] using congrArg Prod.fst hs
      have ha_ne1 : a.1 ≠ 1 := fun h1e ↦ hb2 (by rw [hb1, h1e, one_add_one_eq_two])
      have hsnd : (swapCol1 b).2 = a.2 := by
        have := congrArg Prod.snd hs
        simpa [swapCol1, ha_ne1] using this
      refine ⟨hb1, ?_⟩
      by_cases ha0 : a.1 = 0
      · have hb_eq1 : b.1 = 1 := by rw [hb1, ha0, zero_add]
        have : b.2 + 1 = a.2 := by simpa [swapCol1, hb_eq1] using hsnd
        simpa [ha0] using zmod2_add_eq_iff.mp this
      · have hb_ne1 : b.1 ≠ 1 := fun h1e ↦ ha0 (add_right_cancel (by rw [← hb1, h1e, zero_add]))
        have : b.2 = a.2 := by simpa [swapCol1, hb_ne1] using hsnd
        simp [ha0, this]
    rcases cyl_auxEdgeCond_of_cond hn hcyl with ⟨hu_r, hv_r, hstep⟩ | ⟨k, hhor⟩
    · left
      have hur : u.1.1 = u.2.1 ∧ u.1.2 ≠ u.2.2 :=
        ⟨by simpa [swapCol1_fst] using hu_r.1, fun heq ↦ hu_r.2
          (congrArg (Prod.snd ∘ swapCol1) (Prod.ext (by simpa [swapCol1_fst] using hu_r.1) heq))⟩
      have hvr : v.1.1 = v.2.1 ∧ v.1.2 ≠ v.2.2 :=
        ⟨by simpa [swapCol1_fst] using hv_r.1, fun heq ↦ hv_r.2
          (congrArg (Prod.snd ∘ swapCol1) (Prod.ext (by simpa [swapCol1_fst] using hv_r.1) heq))⟩
      refine ⟨hur, hvr, ?_⟩
      rcases hstep with ⟨hs1, _⟩ | ⟨hs1, _⟩
      · exact Or.inl (hstep_twist hv1_2 hs1)
      · exact Or.inr (hstep_twist hu1_2 hs1)
    · right
      obtain ⟨hune, hv_eq⟩ := cyl_horiz_branch_unique hn hhor
      refine ⟨by simpa [swapCol1_fst] using hune, ?_⟩
      have hv1 := congrArg Prod.fst hv_eq
      have hv2 := congrArg Prod.snd hv_eq
      dsimp only at hv1 hv2
      rw [← swapCol1_shift2 u.1] at hv1
      rw [← swapCol1_shift2 u.2] at hv2
      exact Prod.ext (swapCol1_injective hv1) (swapCol1_injective hv2)
  · have hno01 : ∀ {a b : ZMod n × ZMod 2},
        (a.1 = p ∨ a.1 = q) → (b.1 = p ∨ b.1 = q) → moebiusPairFun n a b = cylPairFun n a b := by
      intro a b ha hb
      exact moebiusPairFun_eval_ne_0 (fun ⟨ha0, hb1⟩ ↦ h01_both ⟨ha0 ▸ ha, hb1 ▸ hb⟩)
        (fun ⟨hb0, ha1⟩ ↦ h01_both ⟨hb0 ▸ hb, ha1 ▸ ha⟩)
    have hcyl : auxEdgeCond (cylinderValuedGraph n) u v := by
      rw [auxEdgeCond_iff_pairFun (cylinderValuedGraph_coloring_pair hn)]
      refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
      rw [← hno01 hu1pq hu2pq, ← hno01 hv1pq hv2pq, ← hno01 hu1pq hv1pq,
        ← hno01 hu2pq hv2pq, ← hno01 hu1pq hv2pq, ← hno01 hu2pq hv1pq]
      exact ⟨h12, h11, h11_12, hdiag, h1d_12, h1d_11, h2d_12, h2d_11⟩
    rcases cyl_auxEdgeCond_of_cond hn hcyl with ⟨hu_r, hv_r, hstep⟩ | ⟨k, hhor⟩
    · refine Or.inl ⟨hu_r, hv_r, ?_⟩
      rcases hstep with ⟨hs1, _⟩ | ⟨hs1, _⟩
      · have hv11 : v.1.1 = u.1.1 + 1 := by simpa using congrArg Prod.fst hs1
        have hv12 : v.1.2 = u.1.2 := by simpa using congrArg Prod.snd hs1
        have hu0 : u.1.1 ≠ 0 := fun h0eq ↦
          h01_both ⟨h0eq ▸ hu1pq, (by rw [hv11, h0eq, zero_add] : v.1.1 = 1) ▸ hv1pq⟩
        exact Or.inl ⟨hv11, by simp [hu0, hv12]⟩
      · have hu11 : u.1.1 = v.1.1 + 1 := by simpa using congrArg Prod.fst hs1
        have hu12 : u.1.2 = v.1.2 := by simpa using congrArg Prod.snd hs1
        have hv0 : v.1.1 ≠ 0 := fun h0eq ↦
          h01_both ⟨h0eq ▸ hv1pq, (by rw [hu11, h0eq, zero_add] : u.1.1 = 1) ▸ hu1pq⟩
        exact Or.inr ⟨hu11, by simp [hv0, hu12]⟩
    · exact Or.inr (cyl_horiz_branch_unique hn hhor)

private lemma not_forall_moebius_fwd_step {n : ℕ} [NeZero n]
    (a : ZMod n → ZMod n) (b : ZMod n → ZMod 2)
    (hfwd : ∀ i : ZMod n, a (i + 1) = a i + 1 ∧ b (i + 1) = b i + if a i = 0 then 1 else 0) :
    False := by
  have ha_nat : ∀ k : ℕ, a (k : ZMod n) = a 0 + (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ((k + 1 : ℕ) : ZMod n) = a ((k : ZMod n) + 1) := by simp [Nat.cast_add]
        _ = a (k : ZMod n) + 1 := (hfwd (k : ZMod n)).1
        _ = a 0 + (k : ZMod n) + 1 := by rw [ih]
        _ = a 0 + ((k + 1 : ℕ) : ZMod n) := by simp [Nat.cast_add, add_assoc]
  have ha_eq : ∀ i : ZMod n, a i = a 0 + i := fun i ↦ by
    simpa [ZMod.natCast_zmod_val] using ha_nat i.val
  have hb_diff : ∀ i : ZMod n, b (i + 1) - b i = if i = -a 0 then 1 else 0 := by
    intro i
    have hsub : b (i + 1) - b i = if a i = 0 then 1 else 0 := by rw [(hfwd i).2]; ring
    have hai0 : a i = 0 ↔ i = -a 0 := by rw [ha_eq i, add_comm (a 0) i, add_eq_zero_iff_eq_neg]
    simpa [hai0] using hsub
  have hsum_zero : ∑ i : ZMod n, (b (i + 1) - b i) = 0 := by
    have hshift : (∑ i : ZMod n, b (i + 1)) = ∑ i : ZMod n, b i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) b
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hsum_one : ∑ i : ZMod n, (b (i + 1) - b i) = 1 := by simp [hb_diff]
  exact absurd (hsum_zero.symm.trans hsum_one) (by decide)

/-- For `3 ≤ n`, the cylinder valued graph `cylinderValuedGraph n` and the Möbius band valued
graph `moebiusValuedGraph n` are not isomorphic up to the full symmetric group `⊤`. -/
theorem not_isValuedIsoUpToGroup_cylinder_moebius {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsValuedIsoUpToGroup ⊤ (cylinderValuedGraph n) (moebiusValuedGraph n) := by
  have : NeZero n := ⟨by omega⟩
  intro hiso
  obtain ⟨f, σ, -, hcol⟩ := (isValuedIsoUpToGroup_iff ⊤ _ _).mp hiso
  let γ' : ZMod n → (ZMod n × ZMod 2) × (ZMod n × ZMod 2) := fun i ↦ (f (i, 0), f (i, 1))
  have hγ'_inj : Function.Injective γ' := fun i j hij ↦
    congrArg Prod.fst (f.injective (congrArg Prod.fst hij))
  have hadj : ∀ i : ZMod n, auxEdgeCond (moebiusValuedGraph n) (γ' i) (γ' (i + 1)) := by
    intro i
    have hcyl := cyl_auxEdgeCond_rung_next hn i 0
    simp only [zero_add] at hcyl
    exact auxEdgeCond_map hcol hcyl
  have hrung : ∀ i : ZMod n, (γ' i).1.1 = (γ' i).2.1 ∧ (γ' i).1.2 ≠ (γ' i).2.2 := by
    intro i
    have hprev : auxEdgeCond (moebiusValuedGraph n) (γ' i) (γ' (i - 1)) := by
      simpa [sub_add_cancel] using auxEdgeCond_symm (hadj (i - 1))
    rcases moebius_auxEdgeCond_of_cond hn (hadj i) with ⟨hr, _, _⟩ | ⟨_, huniq1⟩
    · exact hr
    · rcases moebius_auxEdgeCond_of_cond hn hprev with ⟨hr, _, _⟩ | ⟨_, huniq2⟩
      · exact hr
      · have heq : i + 1 = i - 1 := hγ'_inj (huniq1.trans huniq2.symm)
        exact (zmod_add_one_add_one_ne hn (i - 1) (by linear_combination heq)).elim
  let a : ZMod n → ZMod n := fun i ↦ (γ' i).1.1
  let b : ZMod n → ZMod 2 := fun i ↦ (γ' i).1.2
  have hγ'_eq : ∀ i : ZMod n, γ' i = ((a i, b i), (a i, b i + 1)) := fun i ↦
    Prod.ext (Prod.ext rfl rfl) (Prod.ext (hrung i).1.symm (zmod2_eq_add_one_of_ne (hrung i).2))
  let Fwd : ZMod n → Prop := fun i ↦
    a (i + 1) = a i + 1 ∧ b (i + 1) = b i + if a i = 0 then 1 else 0
  let Bwd : ZMod n → Prop := fun i ↦
    a i = a (i + 1) + 1 ∧ b i = b (i + 1) + if a (i + 1) = 0 then 1 else 0
  have hstep : ∀ i : ZMod n, Fwd i ∨ Bwd i := fun i ↦
    (moebius_auxEdgeCond_of_cond hn (hadj i)).elim (fun ⟨_, _, hs⟩ ↦ hs)
      (fun ⟨hne, _⟩ ↦ (hne (hrung i).1).elim)
  have hno_fb : ∀ i : ZMod n, ¬ (Fwd i ∧ Bwd (i + 1)) := by
    intro i ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
    have hai : a i = a (i + 1 + 1) := add_right_cancel (ha1.symm.trans ha2)
    have hbi : b i = b (i + 1 + 1) := by
      rw [zmod2_add_eq_iff.mp hb1.symm, zmod2_add_eq_iff.mp hb2.symm, ← hai]
    exact zmod_add_one_add_one_ne hn i
      (hγ'_inj (by rw [hγ'_eq (i + 1 + 1), hγ'_eq i, ← hai, ← hbi]))
  have hno_bf : ∀ i : ZMod n, ¬ (Bwd i ∧ Fwd (i + 1)) := by
    intro i ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
    have hai : a i = a (i + 1 + 1) := ha1.trans ha2.symm
    have hbi : b i = b (i + 1 + 1) := hb1.trans hb2.symm
    exact zmod_add_one_add_one_ne hn i
      (hγ'_inj (by rw [hγ'_eq (i + 1 + 1), hγ'_eq i, ← hai, ← hbi]))
  rcases hstep 0 with hfwd0 | hbwd0
  · have hfwd_nat : ∀ k : ℕ, Fwd (k : ZMod n) := fun k ↦ by
      induction k with
      | zero => simpa using hfwd0
      | succ k ih =>
        exact (hstep ((k : ZMod n) + 1)).elim (by simp [Nat.cast_add])
          (fun hb ↦ (hno_fb (k : ZMod n) ⟨ih, hb⟩).elim)
    exact not_forall_moebius_fwd_step a b
      (fun i ↦ by simpa [ZMod.natCast_zmod_val] using hfwd_nat i.val)
  · have hbwd_nat : ∀ k : ℕ, Bwd (k : ZMod n) := fun k ↦ by
      induction k with
      | zero => simpa using hbwd0
      | succ k ih =>
        exact (hstep ((k : ZMod n) + 1)).elim (fun hf ↦ (hno_bf (k : ZMod n) ⟨ih, hf⟩).elim)
          (by simp [Nat.cast_add])
    have hbwd : ∀ i : ZMod n, Bwd i := fun i ↦ by
      simpa [ZMod.natCast_zmod_val] using hbwd_nat i.val
    exact not_forall_moebius_fwd_step (fun i ↦ a (-i)) (fun i ↦ b (-i)) fun i ↦ by
      have hb_neg : a (-(i + 1)) = a (-(i + 1) + 1) + 1 ∧
          b (-(i + 1)) = b (-(i + 1) + 1) + if a (-(i + 1) + 1) = 0 then 1 else 0 :=
        hbwd (-(i + 1))
      have hidx : -(i + 1) + 1 = -i := by ring
      rwa [hidx] at hb_neg

/-! ### 2. Proper-Subset Isomorphy and `(2n - 1)`-Hypomorphy -/

private lemma cylPairFun_eval_adj {n : ℕ} (hn : 3 ≤ n) (p : ZMod n) (jx jy : ZMod 2) :
    cylPairFun n (p, jx) (p + 1, jy) =
      Sum.inl (p, if jx = jy then 0 else if jx = 0 then 1 else 2) := by
  dsimp [cylPairFun]
  simp only [zmod_ne_add_one hn p, false_and, ↓reduceIte]
  split_ifs <;> rfl

private lemma moebiusPairFun_eval_01_inl {n : ℕ} (jx jy : ZMod 2) :
    moebiusPairFun n (0, jx) (1, jy) =
      Sum.inl (0, if jx ≠ jy then 0 else if jx = 0 then 1 else 2) := by
  rw [moebiusPairFun_eval_01]
  split_ifs <;> rfl

private lemma moebiusPairFun_eval_adj_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {p : ZMod n} (hp : p ≠ 0)
    (jx jy : ZMod 2) :
    moebiusPairFun n (p, jx) (p + 1, jy) = cylPairFun n (p, jx) (p + 1, jy) := by
  apply moebiusPairFun_eval_ne_0 (fun ⟨h0, _⟩ ↦ hp h0)
  rintro ⟨hp1, rfl⟩
  exact zmod_add_one_add_one_ne hn 0 (by simpa using hp1)

private lemma induce_iso_of_adj_cases {n : ℕ} (hn : 3 ≤ n)
    {K : Set (ZMod n × ZMod 2)} (φ : (ZMod n × ZMod 2) ≃ (ZMod n × ZMod 2))
    (hφ1 : ∀ x, (φ x).1 = x.1) (hφK : ∀ x, φ x ∈ K ↔ x ∈ K)
    (σ : Equiv.Perm ((ZMod n × ZMod 3) ⊕ Bool))
    (hσ_inr : ∀ b, σ (Sum.inr b) = Sum.inr b)
    (hadj : ∀ ⦃p : ZMod n⦄ ⦃jx jy : ZMod 2⦄, (p, jx) ∈ K → (p + 1, jy) ∈ K →
      moebiusPairFun n (φ (p, jx)) (φ (p + 1, jy)) = σ (cylPairFun n (p, jx) (p + 1, jy))) :
    IsValuedIsoUpToGroup ⊤ ((cylinderValuedGraph n).induce K)
      ((moebiusValuedGraph n).induce K) := by
  let fK : ↥K ≃ ↥K := φ.subtypeEquiv fun x ↦ (hφK x).symm
  refine (isValuedIsoUpToGroup_iff ⊤ _ _).mpr ⟨fK, σ, Subgroup.mem_top σ, fun e ↦ ?_⟩
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp e.2)
  have hab_val : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
  have hφab : φ a.1 ≠ φ b.1 := φ.injective.ne hab_val
  have he1 : Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ K)) e =
      ⟨{a.1, b.1}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab_val)⟩ :=
    Subtype.ext (by simp [Set.powersetCard.val_map, he])
  have he2 : Set.powersetCard.map 2 (Function.Embedding.subtype (· ∈ K))
        (powersetCardEquiv fK 2 e) =
      ⟨{φ a.1, φ b.1}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hφab)⟩ :=
    Subtype.ext (by simp [Set.powersetCard.val_map, powersetCardEquiv_val, he, fK])
  simp only [ValuedHypergraph.induce_coloring, he1, he2,
    cylinderValuedGraph_coloring_pair hn hab_val, moebiusValuedGraph_coloring_pair hn hφab]
  rcases a with ⟨⟨xa, ja⟩, haK⟩
  rcases b with ⟨⟨xb, jb⟩, hbK⟩
  by_cases h1 : xa = xb
  · subst h1
    have hj : ja ≠ jb := fun h ↦ hab_val (Prod.ext rfl h)
    have hφj : (φ (xa, ja)).2 ≠ (φ (xa, jb)).2 := fun h ↦
      hφab (Prod.ext ((hφ1 (xa, ja)).trans (hφ1 (xa, jb)).symm) h)
    have h01_ne : (0 : ZMod n) ≠ 1 := by simpa using zmod_ne_add_one hn 0
    rw [moebiusPairFun_eval_ne_0
      (fun ⟨h0, h1⟩ ↦ h01_ne (((hφ1 (xa, ja)).symm.trans h0).symm.trans
        ((hφ1 (xa, jb)).symm.trans h1)))
      (fun ⟨h0, h1⟩ ↦ h01_ne (((hφ1 (xa, jb)).symm.trans h0).symm.trans
        ((hφ1 (xa, ja)).symm.trans h1)))]
    dsimp [cylPairFun]
    simp only [hφ1, hj, hφj, not_false_eq_true, and_self, ↓reduceIte, hσ_inr]
  · by_cases hba : xb = xa + 1
    · subst hba; exact hadj haK hbK
    · by_cases hab1 : xa = xb + 1
      · subst hab1
        rw [moebiusPairFun_symm hn, cylPairFun_symm hn]
        exact hadj hbK haK
      · have hno01 : ¬ ((φ (xa, ja)).1 = 0 ∧ (φ (xb, jb)).1 = 1) := by
          rw [hφ1, hφ1]; rintro ⟨rfl, rfl⟩; exact hba (by simp)
        have hno10 : ¬ ((φ (xb, jb)).1 = 0 ∧ (φ (xa, ja)).1 = 1) := by
          rw [hφ1, hφ1]; rintro ⟨rfl, rfl⟩; exact hab1 (by simp)
        rw [moebiusPairFun_eval_ne_0 hno01 hno10]
        dsimp [cylPairFun]
        simp only [hφ1, h1, hba, hab1, false_and, ↓reduceIte, hσ_inr]

private def paletteZeroPerm (n : ℕ) (π : Equiv.Perm (ZMod 3)) :
    Equiv.Perm ((ZMod n × ZMod 3) ⊕ Bool) where
  toFun
    | Sum.inl (p, r) => Sum.inl (p, if p = 0 then π r else r)
    | Sum.inr b => Sum.inr b
  invFun
    | Sum.inl (p, r) => Sum.inl (p, if p = 0 then π.symm r else r)
    | Sum.inr b => Sum.inr b
  left_inv := fun
    | Sum.inl (_, _) => by dsimp only; split_ifs <;> simp
    | Sum.inr _ => rfl
  right_inv := fun
    | Sum.inl (_, _) => by dsimp only; split_ifs <;> simp
    | Sum.inr _ => rfl

private lemma induce_iso_of_zero_perm {n : ℕ} (hn : 3 ≤ n) {K : Set (ZMod n × ZMod 2)}
    (π : Equiv.Perm (ZMod 3))
    (h0 : ∀ ⦃jx jy : ZMod 2⦄, (0, jx) ∈ K → (1, jy) ∈ K →
      (if jx ≠ jy then (0 : ZMod 3) else if jx = 0 then 1 else 2) =
        π (if jx = jy then 0 else if jx = 0 then 1 else 2)) :
    IsValuedIsoUpToGroup ⊤ ((cylinderValuedGraph n).induce K)
      ((moebiusValuedGraph n).induce K) := by
  refine induce_iso_of_adj_cases hn (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl)
    (paletteZeroPerm n π) (fun _ ↦ rfl) fun {p jx jy} hxK hyK ↦ ?_
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_add, Equiv.refl_apply] at hyK ⊢
    rw [moebiusPairFun_eval_01_inl, show (1 : ZMod n) = 0 + 1 by simp, cylPairFun_eval_adj hn 0]
    simpa [paletteZeroPerm] using h0 hxK hyK
  · rw [Equiv.refl_apply, Equiv.refl_apply, moebiusPairFun_eval_adj_of_ne_zero hn hp0,
      cylPairFun_eval_adj hn p]
    simp [paletteZeroPerm, hp0]

private lemma induce_iso_of_not_mem_01 {n : ℕ} (hn : 3 ≤ n) {K : Set (ZMod n × ZMod 2)}
    (hmiss : ¬ ((0, 0) ∈ K ∧ (0, 1) ∈ K ∧ (1, 0) ∈ K ∧ (1, 1) ∈ K)) :
    IsValuedIsoUpToGroup ⊤ ((cylinderValuedGraph n).induce K)
      ((moebiusValuedGraph n).induce K) := by
  by_cases h01 : ((0 : ZMod n), (1 : ZMod 2)) ∉ K
  · refine induce_iso_of_zero_perm hn (Equiv.swap 0 1) fun {jx jy} hxK _ ↦ ?_
    rcases zmod2_cases jx with rfl | rfl
    · rcases zmod2_cases jy with rfl | rfl <;> decide
    · exact (h01 hxK).elim
  · push Not at h01
    by_cases h00 : ((0 : ZMod n), (0 : ZMod 2)) ∉ K
    · refine induce_iso_of_zero_perm hn (Equiv.swap 0 2) fun {jx jy} hxK _ ↦ ?_
      rcases zmod2_cases jx with rfl | rfl
      · exact (h00 hxK).elim
      · rcases zmod2_cases jy with rfl | rfl <;> decide
    · push Not at h00
      by_cases h11 : ((1 : ZMod n), (1 : ZMod 2)) ∉ K
      · refine induce_iso_of_zero_perm hn (Equiv.swap 0 2 * Equiv.swap 0 1)
          fun {jx jy} _ hyK ↦ ?_
        rcases zmod2_cases jy with rfl | rfl
        · rcases zmod2_cases jx with rfl | rfl <;> decide
        · exact (h11 hyK).elim
      · push Not at h11
        have h10 : ((1 : ZMod n), (0 : ZMod 2)) ∉ K := fun h10 ↦ hmiss ⟨h00, h01, h10, h11⟩
        refine induce_iso_of_zero_perm hn (Equiv.swap 0 1 * Equiv.swap 0 2)
          fun {jx jy} _ hyK ↦ ?_
        rcases zmod2_cases jy with rfl | rfl
        · exact (h10 hyK).elim
        · rcases zmod2_cases jx with rfl | rfl <;> decide

private lemma exists_incomplete_col_of_ne_univ {n : ℕ} [NeZero n]
    {K : Set (ZMod n × ZMod 2)} (hK : K ≠ Set.univ) (h00K : (0, 0) ∈ K) (h01K : (0, 1) ∈ K) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ¬ (((m : ZMod n), 0) ∈ K ∧ ((m : ZMod n), 1) ∈ K) := by
  by_contra hall
  push Not at hall
  apply hK (Set.eq_univ_of_forall fun ⟨p, j⟩ ↦ ?_)
  rw [← (Prod.ext (ZMod.natCast_zmod_val p) rfl : ((p.val : ZMod n), j) = (p, j))]
  by_cases hp0 : p.val = 0
  · rw [hp0, Nat.cast_zero]
    exact (zmod2_cases j).elim (fun h ↦ h ▸ h00K) (fun h ↦ h ▸ h01K)
  · have hm := hall p.val (by omega) (ZMod.val_lt p)
    exact (zmod2_cases j).elim (fun h ↦ h ▸ hm.1) (fun h ↦ h ▸ hm.2)

/-- For `3 ≤ n` and every proper subset `K ≠ Set.univ` of `ZMod n × ZMod 2`, the induced
subgraphs `(cylinderValuedGraph n).induce K` and `(moebiusValuedGraph n).induce K` are isomorphic
up to the full symmetric group `⊤`. -/
theorem isValuedIsoUpToGroup_induce_cylinder_moebius {n : ℕ} (hn : 3 ≤ n)
    {K : Set (ZMod n × ZMod 2)} (hK : K ≠ Set.univ) :
    IsValuedIsoUpToGroup ⊤ ((cylinderValuedGraph n).induce K)
      ((moebiusValuedGraph n).induce K) := by
  classical
  have : NeZero n := ⟨by omega⟩
  by_cases hL : (0, 0) ∈ K ∧ (0, 1) ∈ K ∧ (1, 0) ∈ K ∧ (1, 1) ∈ K
  · rcases hL with ⟨h00K, h01K, h10K, h11K⟩
    have hex := exists_incomplete_col_of_ne_univ hK h00K h01K
    let m : ℕ := Nat.find hex
    obtain ⟨hm1, hmn, hm_not⟩ : 1 ≤ m ∧ m < n ∧
      ¬ (((m : ZMod n), 0) ∈ K ∧ ((m : ZMod n), 1) ∈ K) := Nat.find_spec hex
    have hm_ne1 : m ≠ 1 := fun hm1' ↦ hm_not (by rw [hm1']; exact ⟨by simpa using h10K,
      by simpa using h11K⟩)
    let i₁ : ℕ := m - 1
    have hi1_pos : 1 ≤ i₁ := by omega
    have hi1_succ : i₁ + 1 = m := by omega
    have hK_block : ∀ t : ℕ, 1 ≤ t → t ≤ i₁ → ∀ j : ZMod 2, ((t : ZMod n), j) ∈ K := by
      intro t ht1 hti j
      have hnot := Nat.find_min hex (by omega : t < m)
      have htK : ((t : ZMod n), 0) ∈ K ∧ ((t : ZMod n), 1) ∈ K := by
        by_contra hc; exact hnot ⟨ht1, by omega, hc⟩
      exact (zmod2_cases j).elim (fun h ↦ h ▸ htK.1) (fun h ↦ h ▸ htK.2)
    let φ : (ZMod n × ZMod 2) ≃ (ZMod n × ZMod 2) :=
      { toFun := fun x ↦ if 1 ≤ x.1.val ∧ x.1.val ≤ i₁ then (x.1, x.2 + 1) else x
        invFun := fun x ↦ if 1 ≤ x.1.val ∧ x.1.val ≤ i₁ then (x.1, x.2 + 1) else x
        left_inv := fun x ↦ by
          dsimp only; split_ifs; exacts [Prod.ext rfl (zmod2_add_one_add_one x.2), rfl]
        right_inv := fun x ↦ by
          dsimp only; split_ifs; exacts [Prod.ext rfl (zmod2_add_one_add_one x.2), rfl] }
    have hφ1 : ∀ x : ZMod n × ZMod 2, (φ x).1 = x.1 := fun x ↦ by dsimp [φ]; split_ifs <;> rfl
    have hφK : ∀ x : ZMod n × ZMod 2, φ x ∈ K ↔ x ∈ K := by
      rintro ⟨px, jx⟩; dsimp [φ]; split_ifs with hx
      · have hcast : ∀ j : ZMod 2, ((px.val : ZMod n), j) = (px, j) :=
          fun j ↦ Prod.ext (ZMod.natCast_zmod_val px) rfl
        exact ⟨fun _ ↦ hcast jx ▸ hK_block px.val hx.1 hx.2 jx,
          fun _ ↦ hcast (jx + 1) ▸ hK_block px.val hx.1 hx.2 (jx + 1)⟩
      · exact Iff.rfl
    let π_i1 : Equiv.Perm (ZMod 3) :=
      if ((m : ZMod n), 1) ∉ K then Equiv.swap 0 2 else Equiv.swap 0 1
    let σ : Equiv.Perm ((ZMod n × ZMod 3) ⊕ Bool) :=
      { toFun
          | Sum.inl (p, r) => Sum.inl (p,
              if 1 ≤ p.val ∧ p.val < i₁ then Equiv.swap 1 2 r
              else if p.val = i₁ then π_i1 r else r)
          | Sum.inr b => Sum.inr b
        invFun
          | Sum.inl (p, r) => Sum.inl (p,
              if 1 ≤ p.val ∧ p.val < i₁ then Equiv.swap 1 2 r
              else if p.val = i₁ then π_i1.symm r else r)
          | Sum.inr b => Sum.inr b
        left_inv := fun
          | Sum.inl (_, _) => by dsimp only; split_ifs <;> simp
          | Sum.inr _ => rfl
        right_inv := fun
          | Sum.inl (_, _) => by dsimp only; split_ifs <;> simp
          | Sum.inr _ => rfl }
    refine induce_iso_of_adj_cases hn φ hφ1 hφK σ (fun _ ↦ rfl) fun {p jx jy} hxK hyK ↦ ?_
    have hp_succ_val : p.val + 1 < n → (p + 1).val = p.val + 1 := fun hlt ↦ by
      have hp_eq : p + 1 = ((p.val + 1 : ℕ) : ZMod n) := by simp
      rw [hp_eq, ZMod.val_natCast_of_lt hlt]
    by_cases hp0 : p.val = 0
    · have hp_zero : p = 0 := by rw [← ZMod.natCast_zmod_val p, hp0, Nat.cast_zero]
      subst hp_zero
      have hval1 : (1 : ZMod n).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
      have hφ0 : φ (0, jx) = (0, jx) := by simp [φ, ZMod.val_zero]
      have hφ1' : φ (0 + 1, jy) = (1, jy + 1) := by simp [φ, hval1, hi1_pos]
      rw [hφ0, hφ1', moebiusPairFun_eval_01_inl, cylPairFun_eval_adj hn 0]
      have h0_lt : ¬ (1 ≤ (0 : ZMod n).val ∧ (0 : ZMod n).val < i₁) := by simp [ZMod.val_zero]
      have h0_i1 : (0 : ZMod n).val ≠ i₁ := by rw [ZMod.val_zero]; omega
      simp only [σ, Equiv.coe_fn_mk, h0_lt, h0_i1, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq,
        true_and]
      rcases zmod2_cases jx with rfl | rfl <;> rcases zmod2_cases jy with rfl | rfl <;> decide
    · have hp_ne0 : p ≠ 0 := fun h ↦ hp0 (by simp [h])
      by_cases hlt : p.val < i₁
      · have hp_in : 1 ≤ p.val ∧ p.val ≤ i₁ := ⟨by omega, by omega⟩
        have hp1_in : 1 ≤ (p + 1).val ∧ (p + 1).val ≤ i₁ := by
          rw [hp_succ_val (by omega)]; exact ⟨by omega, by omega⟩
        have hφx : φ (p, jx) = (p, jx + 1) := by simp [φ, hp_in]
        have hφy : φ (p + 1, jy) = (p + 1, jy + 1) := by simp [φ, hp1_in]
        rw [hφx, hφy, moebiusPairFun_eval_adj_of_ne_zero hn hp_ne0,
          cylPairFun_eval_adj hn p, cylPairFun_eval_adj hn p]
        have h_mid : 1 ≤ p.val ∧ p.val < i₁ := ⟨by omega, hlt⟩
        simp only [σ, Equiv.coe_fn_mk, h_mid, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, true_and]
        rcases zmod2_cases jx with rfl | rfl <;> rcases zmod2_cases jy with rfl | rfl <;> decide
      · by_cases heq_i1 : p.val = i₁
        · have hp_in : 1 ≤ p.val ∧ p.val ≤ i₁ := ⟨by omega, by omega⟩
          have hp1_eq_m : p + 1 = (m : ZMod n) := by
            rw [← ZMod.natCast_zmod_val p, heq_i1, ← Nat.cast_one, ← Nat.cast_add, hi1_succ]
          have hp1_nin : ¬ (1 ≤ (p + 1).val ∧ (p + 1).val ≤ i₁) := by
            rw [hp1_eq_m, ZMod.val_natCast_of_lt hmn]; omega
          have hφx : φ (p, jx) = (p, jx + 1) := by simp [φ, hp_in]
          have hφy : φ (p + 1, jy) = (p + 1, jy) := by simp [φ, hp1_nin]
          rw [hφx, hφy, moebiusPairFun_eval_adj_of_ne_zero hn hp_ne0,
            cylPairFun_eval_adj hn p, cylPairFun_eval_adj hn p]
          have h_irrefl : ¬ (1 ≤ i₁ ∧ i₁ < i₁) := by omega
          simp only [σ, Equiv.coe_fn_mk, heq_i1, h_irrefl, ↓reduceIte,
            Sum.inl.injEq, Prod.mk.injEq, true_and]
          have hm_mem : ((m : ZMod n), jy) ∈ K := hp1_eq_m ▸ hyK
          by_cases hm1_not : ((m : ZMod n), (1 : ZMod 2)) ∉ K
          · rw [show π_i1 = Equiv.swap 0 2 from ite_eq_left_iff.mpr (fun h ↦ (h hm1_not).elim)]
            rcases zmod2_cases jy with rfl | rfl
            · rcases zmod2_cases jx with rfl | rfl <;> decide
            · exact (hm1_not hm_mem).elim
          · push Not at hm1_not
            have hm0_not : ((m : ZMod n), (0 : ZMod 2)) ∉ K := fun h0 ↦ hm_not ⟨h0, hm1_not⟩
            rw [show π_i1 = Equiv.swap 0 1 from ite_eq_right_iff.mpr (fun h ↦ (h hm1_not).elim)]
            rcases zmod2_cases jy with rfl | rfl
            · exact (hm0_not hm_mem).elim
            · rcases zmod2_cases jx with rfl | rfl <;> decide
        · have hp_nin : ¬ (1 ≤ p.val ∧ p.val ≤ i₁) := by omega
          have hp1_nin : ¬ (1 ≤ (p + 1).val ∧ (p + 1).val ≤ i₁) := by
            have hlt_n := ZMod.val_lt p
            by_cases hsn : p.val + 1 < n
            · rw [hp_succ_val hsn]; omega
            · have hpen : p.val + 1 = n := by omega
              have hp1_zero : p + 1 = 0 := by
                calc p + 1 = ((p.val + 1 : ℕ) : ZMod n) := by simp
                  _ = (n : ZMod n) := by rw [hpen]
                  _ = 0 := ZMod.natCast_self n
              rw [hp1_zero, ZMod.val_zero]; omega
          have hφx : φ (p, jx) = (p, jx) := by simp [φ, hp_nin]
          have hφy : φ (p + 1, jy) = (p + 1, jy) := by simp [φ, hp1_nin]
          rw [hφx, hφy, moebiusPairFun_eval_adj_of_ne_zero hn hp_ne0, cylPairFun_eval_adj hn p]
          have h_nmid : ¬ (1 ≤ p.val ∧ p.val < i₁) := by omega
          simp [σ, h_nmid, heq_i1]
  · exact induce_iso_of_not_mem_01 hn hL

/-- For nonzero `n`, the palette `(ZMod n × ZMod 3) ⊕ Bool` has `Fintype.card` equal to
`3 * n + 2`. -/
theorem card_cylinderPalette {n : ℕ} [NeZero n] :
    Fintype.card ((ZMod n × ZMod 3) ⊕ Bool) = 3 * n + 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  omega

/-- For `1 ≤ n`, the palette `(ZMod n × ZMod 3) ⊕ Bool` has `Nat.card` equal to `3 * n + 2`. -/
theorem natCard_cylinderPalette {n : ℕ} (hn : 1 ≤ n) :
    Nat.card ((ZMod n × ZMod 3) ⊕ Bool) = 3 * n + 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, card_cylinderPalette]

/-- For `3 ≤ n`, `cylinderValuedGraph n` and `moebiusValuedGraph n` are `(2 * n - 1)`-hypomorphic
up to the full symmetric group `⊤`. -/
theorem isValuedKHypomorphicUpToGroup_cylinder_moebius {n : ℕ} (hn : 3 ≤ n) :
    IsValuedKHypomorphicUpToGroup ⊤ (2 * n - 1)
      (cylinderValuedGraph n) (moebiusValuedGraph n) := by
  have : NeZero n := ⟨by omega⟩; intro K
  apply isValuedIsoUpToGroup_induce_cylinder_moebius hn
  intro huniv
  have hK_fin : (K : Finset (ZMod n × ZMod 2)) = Finset.univ :=
    Finset.coe_inj.mp (by simpa using huniv)
  have hcard1 : (K : Finset (ZMod n × ZMod 2)).card = 2 * n - 1 :=
    Set.powersetCard.mem_iff.mp K.2
  have hcard2 : (Finset.univ : Finset (ZMod n × ZMod 2)).card = n * 2 := by
    simp [Fintype.card_prod, ZMod.card]
  have : 2 * n - 1 = n * 2 := hcard1.symm.trans (by rw [hK_fin, hcard2])
  omega

/-- For `3 ≤ n`, the hypomorphy parameter `2 * n - 1` is strictly less than `(2 / 3) * |W| - 2`
for the palette `W = (ZMod n × ZMod 3) ⊕ Bool` of cardinality `3 * n + 2`. -/
theorem two_mul_sub_one_lt_two_thirds_card_palette {n : ℕ} (hn : 3 ≤ n) :
    (2 * n - 1 : ℚ) < (2 / 3 : ℚ) * Nat.card ((ZMod n × ZMod 3) ⊕ Bool) - 2 := by
  rw [natCard_cylinderPalette (by omega)]
  push_cast
  have h_eq : (2 * (n : ℚ) - 1) + (1 / 3 : ℚ) = (2 / 3 : ℚ) * (3 * (n : ℚ) + 2) - 2 := by ring
  rw [← h_eq, lt_add_iff_pos_right]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < 3))

end CylinderMoebius

end Papers.arxiv_1501_05181
