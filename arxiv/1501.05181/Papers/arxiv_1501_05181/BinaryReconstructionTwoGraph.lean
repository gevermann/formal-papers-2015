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

public import Papers.arxiv_1501_05181.Defs

import Mathlib.Tactic.FinCases

/-!
# Explicit `Fin 8` Two-Graph Counterexample at `h = 3, k = 5, v = 8`

This module constructs an explicit pair of `3`-uniform hypergraphs on `Fin 8`, under standard Lean
axioms, that are `5`-hypomorphic up to complementation yet not equal up to complementation, showing
that for `h = 3` (`s(3) = 5`), the vertex threshold for `5`-hypomorphy reconstruction up to
complementation in `arXiv:1501.05181v1` is `v(3) = 9 > 8 = s(3) + 3`.

## Main declarations

- `Papers.«arxiv-1501.05181».twoGraphCounterexampleH`,
  `Papers.«arxiv-1501.05181».twoGraphCounterexampleH'`: explicit `25`-edge `3`-uniform hypergraphs
  on `Fin 8` built from the `10`-edge regular `3`-uniform two-graph on `{2, 3, 4, 5, 6, 7}` by
  adjoining all `15` triples `{1, x, y}` and `{0, x, y}`, respectively (`x ≠ y` in
  `{2, 3, 4, 5, 6, 7}`).
- `Papers.«arxiv-1501.05181».isUniform_twoGraphCounterexampleH`,
  `Papers.«arxiv-1501.05181».isUniform_twoGraphCounterexampleH'`: `3`-uniformity of both
  hypergraphs.
- `Papers.«arxiv-1501.05181».isKHypomorphicUpToCompl_twoGraphCounterexample`: `5`-hypomorphy up to
  `3`-uniform complementation of `twoGraphCounterexampleH` and `twoGraphCounterexampleH'`.
- `Papers.«arxiv-1501.05181».not_isEqUpToCompl_twoGraphCounterexample`: non-equality up to
  `3`-uniform complementation of `twoGraphCounterexampleH` and `twoGraphCounterexampleH'`.
- `Papers.«arxiv-1501.05181».exists_fin_eight_isKHypomorphicUpToCompl_not_isEqUpToCompl`: packaged
  existential witness on `Fin 8`.

## Source correspondence

Companion counterexample module for `main.tex`, Theorem 2(2)
(line 145), Theorem `\ref{thm h=3, k=4;5}` (lines 320–348), and line 528.

## Formalization notes

- `main.tex` (`arXiv:1501.05181v1`), Theorem 2(2) (line 145) and its
  proof (line 528): for `h = 2 ^ ℓ + 1` (`1 ≤ ℓ`, `s(h) = 2 ^ (ℓ + 1) + 1`), line 528 deduces
  `v(h) ≤ s(h) + h = 3 * 2 ^ ℓ + 2` directly from Theorem 7 (`\ref{thm h=3, k=4;5}`). At `ℓ = 1`
  (`h = 3`, `s(3) = 5`, `s(3) + 3 = 8`), `twoGraphCounterexampleH` and `twoGraphCounterexampleH'`
  satisfy `IsKHypomorphicUpToCompl 3 5` on `Fin 8` while failing `IsEqUpToCompl 3`, establishing
  that `v(3) = 9 = 2 ^ 3 + 1`.
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_1501_05181

section TwoGraphCounterexample

private def twoGraphTripleList : List (Fin 8 × Fin 8 × Fin 8) :=
  [(2, 3, 6), (2, 3, 7), (2, 4, 5), (2, 4, 7), (2, 5, 6),
   (3, 4, 5), (3, 4, 6), (3, 5, 7), (4, 6, 7), (5, 6, 7)]

private def twoGraphBaseEdges : Set (Set (Fin 8)) :=
  {e | ∃ t ∈ twoGraphTripleList, e = {t.1, t.2.1, t.2.2}}

private def twoGraphConeEdges (apex : Fin 8) : Set (Set (Fin 8)) :=
  {e | ∃ x y : Fin 8, 2 ≤ x.val ∧ 2 ≤ y.val ∧ x ≠ y ∧ e = {apex, x, y}}

private def wfTripleBool (t : Fin 8 × Fin 8 × Fin 8) : Bool :=
  decide (2 ≤ t.1.val) && decide (2 ≤ t.2.1.val) && decide (2 ≤ t.2.2.val) &&
    (t.1 != t.2.1) && (t.1 != t.2.2) && (t.2.1 != t.2.2)

private lemma twoGraphTripleList_all_wf :
    twoGraphTripleList.all wfTripleBool = true := by decide

private lemma twoGraphTripleList_wf {t : Fin 8 × Fin 8 × Fin 8} (ht : t ∈ twoGraphTripleList) :
    2 ≤ t.1.val ∧ 2 ≤ t.2.1.val ∧ 2 ≤ t.2.2.val ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have hb := List.all_eq_true.mp twoGraphTripleList_all_wf t ht
  simpa [wfTripleBool, Bool.and_eq_true, bne_iff_ne, and_assoc] using hb

private lemma ncard_triple_of_ne {x y z : Fin 8} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set (Fin 8)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]

/-- First `3`-uniform hypergraph on `Fin 8` in the `(h = 3, k = 5, v = 8)` counterexample: the
`10`-edge regular `3`-uniform two-graph on `{2, 3, 4, 5, 6, 7}` together with all `15` triples
`{1, x, y}` (`x ≠ y` in `{2, 3, 4, 5, 6, 7}`). -/
def twoGraphCounterexampleH : Hypergraph (Fin 8) where
  vertexSet := Set.univ
  edgeSet := twoGraphBaseEdges ∪ twoGraphConeEdges 1
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Second `3`-uniform hypergraph on `Fin 8` in the `(h = 3, k = 5, v = 8)` counterexample: the
`10`-edge regular `3`-uniform two-graph on `{2, 3, 4, 5, 6, 7}` together with all `15` triples
`{0, x, y}` (`x ≠ y` in `{2, 3, 4, 5, 6, 7}`). -/
def twoGraphCounterexampleH' : Hypergraph (Fin 8) where
  vertexSet := Set.univ
  edgeSet := twoGraphBaseEdges ∪ twoGraphConeEdges 0
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `twoGraphCounterexampleH` is `Set.univ`. -/
@[simp]
theorem twoGraphCounterexampleH_vertexSet : V(twoGraphCounterexampleH) = Set.univ := by rfl

/-- The vertex set of `twoGraphCounterexampleH'` is `Set.univ`. -/
@[simp]
theorem twoGraphCounterexampleH'_vertexSet : V(twoGraphCounterexampleH') = Set.univ := by rfl

private lemma isUniform_base_or_cone {apex : Fin 8} (hapex : apex.val < 2)
    {e : Set (Fin 8)} (he : e ∈ twoGraphBaseEdges ∪ twoGraphConeEdges apex) :
    e.Finite ∧ e.ncard = 3 := by
  refine ⟨Set.toFinite e, ?_⟩
  rcases he with ⟨t, ht, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl⟩
  · obtain ⟨_, _, _, h12, h13, h23⟩ := twoGraphTripleList_wf ht
    exact ncard_triple_of_ne h12 h13 h23
  · exact ncard_triple_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega) hxy

/-- `twoGraphCounterexampleH` is `3`-uniform. -/
theorem isUniform_twoGraphCounterexampleH : twoGraphCounterexampleH.IsUniform 3 :=
  fun _ he ↦ isUniform_base_or_cone (by decide) he

/-- `twoGraphCounterexampleH'` is `3`-uniform. -/
theorem isUniform_twoGraphCounterexampleH' : twoGraphCounterexampleH'.IsUniform 3 :=
  fun _ he ↦ isUniform_base_or_cone (by decide) he

private lemma two_le_of_mem_twoGraphBaseEdges {e : Set (Fin 8)} (he : e ∈ twoGraphBaseEdges)
    {z : Fin 8} (hz : z ∈ e) : 2 ≤ z.val := by
  obtain ⟨t, ht, rfl⟩ := he
  obtain ⟨h1, h2, h3, -⟩ := twoGraphTripleList_wf ht
  rcases hz with rfl | rfl | rfl <;> assumption

private lemma notMem_twoGraphConeEdges_of_other_lt_two {apex other : Fin 8}
    (ho : other.val < 2) (hne : other ≠ apex) {e : Set (Fin 8)} (ho_mem : other ∈ e) :
    e ∉ twoGraphConeEdges apex := by
  rintro ⟨x, y, hx, hy, -, rfl⟩
  rcases ho_mem with rfl | rfl | rfl <;> omega

/-- `twoGraphCounterexampleH` and `twoGraphCounterexampleH'` are not equal up to `3`-uniform
complementation on `Fin 8`. -/
theorem not_isEqUpToCompl_twoGraphCounterexample :
    ¬ IsEqUpToCompl 3 twoGraphCounterexampleH twoGraphCounterexampleH' := by
  rw [isEqUpToCompl_iff]; rintro ⟨_, hEq | hCompl⟩
  · have hmem : ({1, 2, 3} : Set (Fin 8)) ∈ E(twoGraphCounterexampleH) :=
      Or.inr ⟨2, 3, by decide, by decide, by decide, rfl⟩
    rw [hEq] at hmem
    rcases hmem with hB | hC
    · have := two_le_of_mem_twoGraphBaseEdges hB (Set.mem_insert 1 _); omega
    · exact notMem_twoGraphConeEdges_of_other_lt_two (other := 1) (by decide) (by decide)
        (Set.mem_insert 1 _) hC
  · have hnotH : ({0, 1, 2} : Set (Fin 8)) ∉ E(twoGraphCounterexampleH) := by
      rintro (hB | hC)
      · have := two_le_of_mem_twoGraphBaseEdges hB (Set.mem_insert 0 _); omega
      · exact notMem_twoGraphConeEdges_of_other_lt_two (other := 0) (by decide) (by decide)
          (Set.mem_insert 0 _) hC
    have hnotH' : ({0, 1, 2} : Set (Fin 8)) ∉ E(twoGraphCounterexampleH') := by
      rintro (hB | hC)
      · have := two_le_of_mem_twoGraphBaseEdges hB (Set.mem_insert 0 _); omega
      · exact notMem_twoGraphConeEdges_of_other_lt_two (other := 1) (by decide) (by decide)
          (Set.mem_insert_of_mem 0 (Set.mem_insert 1 _)) hC
    have hk3 : ({0, 1, 2} : Set (Fin 8)) ∈ kSubsetsOn V(twoGraphCounterexampleH') 3 :=
      ⟨Set.subset_univ _, Set.toFinite _, ncard_triple_of_ne (by decide) (by decide) (by decide)⟩
    exact hnotH (hCompl ▸ mem_ucompl_edgeSet_iff.mpr ⟨hk3, hnotH'⟩)

private def twoGraphGlobalSwapEquiv :
    V(twoGraphCounterexampleH) ≃ V(twoGraphCounterexampleH') where
  toFun x := ⟨Equiv.swap (0 : Fin 8) 1 x.1, Set.mem_univ _⟩
  invFun x := ⟨Equiv.swap (0 : Fin 8) 1 x.1, Set.mem_univ _⟩
  left_inv x := Subtype.ext (Equiv.swap_apply_self _ _ x.1)
  right_inv x := Subtype.ext (Equiv.swap_apply_self _ _ x.1)

private lemma mapSet_twoGraphGlobalSwapEquiv (s : Set (Fin 8)) :
    Hypergraph.mapSet twoGraphGlobalSwapEquiv s = Equiv.swap (0 : Fin 8) 1 '' s := by
  ext y
  simp only [twoGraphGlobalSwapEquiv, Hypergraph.mem_mapSet_iff, Equiv.coe_fn_mk, Subtype.exists,
    twoGraphCounterexampleH_vertexSet, Set.mem_univ, exists_true_left, Set.mem_image]

private lemma image_swap_zero_one_base_or_cone {a b : Fin 8}
    (hab : Equiv.swap (0 : Fin 8) 1 a = b) {e : Set (Fin 8)}
    (he : e ∈ twoGraphBaseEdges ∪ twoGraphConeEdges a) :
    Equiv.swap (0 : Fin 8) 1 '' e ∈ twoGraphBaseEdges ∪ twoGraphConeEdges b := by
  rcases he with ⟨t, ht, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl⟩
  · obtain ⟨h1, h2, h3, -⟩ := twoGraphTripleList_wf ht
    refine Or.inl ⟨t, ht, ?_⟩
    simp only [Set.image_insert_eq, Set.image_singleton]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · refine Or.inr ⟨x, y, hx, hy, hxy, ?_⟩
    simp only [Set.image_insert_eq, Set.image_singleton, hab]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

private def twoGraphGlobalSwapIso :
    twoGraphCounterexampleH.Iso twoGraphCounterexampleH' where
  toEquiv := twoGraphGlobalSwapEquiv
  map_edgeSet' := by
    ext s'; simp only [Set.mem_image, mapSet_twoGraphGlobalSwapEquiv]
    refine ⟨fun ⟨e, he, hEq⟩ ↦ hEq ▸ image_swap_zero_one_base_or_cone (by decide) he, fun hs' ↦ ?_⟩
    exact ⟨Equiv.swap (0 : Fin 8) 1 '' s',
      image_swap_zero_one_base_or_cone (by decide) hs', by rw [Set.image_image]; simp⟩

private def fourSubsetDecomp : Fin 8 → Fin 8 → Fin 8 × Fin 8 × Fin 8 × Fin 8
  | 2, 3 => (4, 5, 6, 7) | 2, 4 => (3, 6, 5, 7) | 2, 5 => (3, 7, 4, 6)
  | 2, 6 => (4, 7, 3, 5) | 2, 7 => (5, 6, 3, 4) | 3, 4 => (2, 7, 5, 6)
  | 3, 5 => (2, 6, 4, 7) | 3, 6 => (5, 7, 2, 4) | 3, 7 => (4, 6, 2, 5)
  | 4, 5 => (6, 7, 2, 3) | 4, 6 => (2, 5, 3, 7) | 4, 7 => (3, 5, 2, 6)
  | 5, 6 => (3, 4, 2, 7) | 5, 7 => (2, 4, 3, 6) | 6, 7 => (2, 3, 4, 5)
  | _, _ => (2, 3, 4, 5)

private def memQuad (x : Fin 8) (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Bool :=
  x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2

private def eqUnorderedTriple (t : Fin 8 × Fin 8 × Fin 8) (x y z : Fin 8) : Bool :=
  (t.1 == x || t.1 == y || t.1 == z) &&
    (t.2.1 == x || t.2.1 == y || t.2.1 == z) &&
    (t.2.2 == x || t.2.2 == y || t.2.2 == z)

private def checkFourSubsetDecomp (u v : Fin 8) : Bool :=
  !(decide (2 ≤ u.val) && decide (u < v)) ||
    let q := fourSubsetDecomp u v
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
    decide (2 ≤ a.val) && decide (2 ≤ b.val) && decide (2 ≤ c.val) && decide (2 ≤ d.val) &&
      (a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d) &&
      (List.finRange 8).all (fun x ↦
        (decide (2 ≤ x.val) && (x != u) && (x != v)) == memQuad x q) &&
      twoGraphTripleList.any (fun t ↦ eqUnorderedTriple t a c d) &&
      twoGraphTripleList.any (fun t ↦ eqUnorderedTriple t b c d) &&
      twoGraphTripleList.all (fun t ↦
        !(memQuad t.1 q && memQuad t.2.1 q && memQuad t.2.2 q) ||
          eqUnorderedTriple t a c d || eqUnorderedTriple t b c d)

private lemma all_checkFourSubsetDecomp :
    (List.finRange 8).all (fun u ↦ (List.finRange 8).all (checkFourSubsetDecomp u)) = true := by
  decide

private lemma set_eq_of_eqUnorderedTriple {t : Fin 8 × Fin 8 × Fin 8} (ht : t ∈ twoGraphTripleList)
    {x y z : Fin 8} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (heq : eqUnorderedTriple t x y z = true) : ({t.1, t.2.1, t.2.2} : Set (Fin 8)) = {x, y, z} := by
  obtain ⟨_, _, _, h12, h13, h23⟩ := twoGraphTripleList_wf ht
  simp only [eqUnorderedTriple, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heq
  refine Set.eq_of_subset_of_ncard_le ?_
    (by rw [ncard_triple_of_ne h12 h13 h23, ncard_triple_of_ne hxy hxz hyz])
  rintro w (rfl | rfl | rfl) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

private lemma exists_fourSubsetDecomp {Q : Set (Fin 8)} (hQW : ∀ x ∈ Q, 2 ≤ x.val)
    (hQcard : Q.ncard = 4) :
    ∃ a b c d : Fin 8, 2 ≤ a.val ∧ 2 ≤ b.val ∧ 2 ≤ c.val ∧ 2 ≤ d.val ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Q = {a, b, c, d} ∧
      ({a, c, d} : Set (Fin 8)) ∈ twoGraphBaseEdges ∧
      ({b, c, d} : Set (Fin 8)) ∈ twoGraphBaseEdges ∧
      (∀ e ∈ twoGraphBaseEdges, e ⊆ Q → e = {a, c, d} ∨ e = {b, c, d}) := by
  let Wset : Set (Fin 8) := {x : Fin 8 | 2 ≤ x.val}
  have hWcard : Wset.ncard = 6 := by
    have hEq : Wset = (({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
      ext x; fin_cases x <;> simp [Wset]
    rw [hEq, Set.ncard_coe_finset]; decide
  obtain ⟨u₀, v₀, huv₀, hsdiff_eq⟩ := Set.ncard_eq_two.mp (by
    rw [Set.ncard_sdiff (show Q ⊆ Wset from hQW) (Set.toFinite Q), hWcard, hQcard])
  have hu₀_mem : u₀ ∈ Wset \ Q := hsdiff_eq ▸ Set.mem_insert u₀ {v₀}
  have hv₀_mem : v₀ ∈ Wset \ Q := hsdiff_eq ▸ Set.mem_insert_of_mem u₀ (Set.mem_singleton v₀)
  obtain ⟨u, v, hu2, huv_lt, hpair_eq⟩ :
      ∃ u v : Fin 8, 2 ≤ u.val ∧ u < v ∧ ({u, v} : Set (Fin 8)) = {u₀, v₀} := by
    rcases lt_trichotomy u₀ v₀ with hlt | rfl | hgt
    · exact ⟨u₀, v₀, hu₀_mem.1, hlt, rfl⟩
    · exact False.elim (huv₀ rfl)
    · exact ⟨v₀, u₀, hv₀_mem.1, hgt, Set.pair_comm v₀ u₀⟩
  have hsdiff_uv : Wset \ Q = {u, v} := hsdiff_eq.trans hpair_eq.symm
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp all_checkFourSubsetDecomp u (List.mem_finRange u)) v (List.mem_finRange v)
  unfold checkFourSubsetDecomp at hchk
  rw [show (decide (2 ≤ u.val) && decide (u < v)) = true by simp [hu2, huv_lt]] at hchk
  generalize fourSubsetDecomp u v = q at hchk; rcases q with ⟨a, b, c, d⟩
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha2, hb2⟩, hc2⟩, hd2⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩,
    hQchar⟩, ⟨t₁, ht₁, heq₁⟩⟩, ⟨t₂, ht₂, heq₂⟩⟩, honly⟩ := hchk
  have hQ_four : Q = {a, b, c, d} := by
    ext x
    have hxQ_iff : x ∈ Q ↔ (decide (2 ≤ x.val) && (x != u) && (x != v)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
      refine ⟨fun hxQ ↦ ⟨⟨hQW x hxQ, fun hEq ↦ ?_⟩, fun hEq ↦ ?_⟩, fun ⟨⟨hx2, hxu⟩, hxv⟩ ↦ ?_⟩
      · exact (hsdiff_uv ▸ Set.mem_insert u {v} : u ∈ Wset \ Q).2 (hEq ▸ hxQ)
      · exact (hsdiff_uv ▸ Set.mem_insert_of_mem u (Set.mem_singleton v) : v ∈ Wset \ Q).2
          (hEq ▸ hxQ)
      · by_contra hxQ; have hxs : x ∈ Wset \ Q := ⟨hx2, hxQ⟩
        rw [hsdiff_uv, Set.mem_insert_iff, Set.mem_singleton_iff] at hxs
        rcases hxs with rfl | rfl <;> contradiction
    rw [hxQ_iff, hQchar x (List.mem_finRange x)]
    simp only [memQuad, Bool.or_eq_true, beq_iff_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨a, b, c, d, ha2, hb2, hc2, hd2, hab, hac, had, hbc, hbd, hcd, hQ_four,
    ⟨t₁, ht₁, (set_eq_of_eqUnorderedTriple ht₁ hac had hcd heq₁).symm⟩,
    ⟨t₂, ht₂, (set_eq_of_eqUnorderedTriple ht₂ hbc hbd hcd heq₂).symm⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ htQ
  have hmq : ∀ z ∈ ({t.1, t.2.1, t.2.2} : Set (Fin 8)), memQuad z (a, b, c, d) = true :=
    fun z hz ↦ by
      have hzQ := htQ hz; rw [hQ_four] at hzQ
      simp only [memQuad, Bool.or_eq_true, beq_iff_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzQ; tauto
  have h1 := hmq t.1 (by simp); have h2 := hmq t.2.1 (by simp); have h3 := hmq t.2.2 (by simp)
  rcases honly t ht with (hneg | hacd) | hbcd
  · simp [h1, h2, h3] at hneg
  · exact Or.inl (set_eq_of_eqUnorderedTriple ht hac had hcd hacd)
  · exact Or.inr (set_eq_of_eqUnorderedTriple ht hbc hbd hcd hbcd)

private lemma isIso_induce_insert_zero_ucompl {Q : Set (Fin 8)}
    (hQW : ∀ x ∈ Q, 2 ≤ x.val) (hQcard : Q.ncard = 4) :
    IsIso (twoGraphCounterexampleH.induce (insert (0 : Fin 8) Q))
      (ucompl 3 (twoGraphCounterexampleH'.induce (insert (0 : Fin 8) Q))) := by
  obtain ⟨a, b, c, d, ha2, hb2, hc2, hd2, hab, hac, had, hbc, hbd, hcd,
    hQ_four, hacd_base, hbcd_base, hmem_base_sub_Q⟩ := exists_fourSubsetDecomp hQW hQcard
  let K₀ : Set (Fin 8) := insert (0 : Fin 8) Q
  have hEH : E(twoGraphCounterexampleH.induce K₀) = {{a, c, d}, {b, c, d}} := by
    ext e; simp only [Hypergraph.mem_induce_edgeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hB | ⟨x, y, -, -, -, rfl⟩, heK₀⟩
      · exact hmem_base_sub_Q e hB fun z hz ↦ (Set.mem_insert_iff.mp (heK₀ hz)).resolve_left
          (by have := two_le_of_mem_twoGraphBaseEdges hB hz; omega)
      · rcases Set.mem_insert_iff.mp (heK₀ (Set.mem_insert 1 _)) with h10 | h1Q
        · exact absurd h10 (by decide)
        · have := hQW 1 h1Q; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl hacd_base, fun z hz ↦ Set.mem_insert_of_mem 0
          (by rw [hQ_four]; rcases hz with rfl | rfl | rfl <;> simp)⟩
      · exact ⟨Or.inl hbcd_base, fun z hz ↦ Set.mem_insert_of_mem 0
          (by rw [hQ_four]; rcases hz with rfl | rfl | rfl <;> simp)⟩
  have hEH'_compl : E(ucompl 3 (twoGraphCounterexampleH'.induce K₀)) = {{a, b, c}, {a, b, d}} := by
    have hVK₀ : V(twoGraphCounterexampleH'.induce K₀) = K₀ :=
      induce_vertexSet_of_subset (Set.subset_univ _)
    ext e; simp only [mem_ucompl_edgeSet_iff, hVK₀, Hypergraph.mem_induce_edgeSet_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨heK₀, hefin, he3⟩, hnot⟩
      have h0e : (0 : Fin 8) ∉ e := fun h0 ↦ hnot <| by
        obtain ⟨x, y, hxy, hxy_eq⟩ := Set.ncard_eq_two.mp (by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0) (Set.finite_singleton 0),
            he3, Set.ncard_singleton] : (e \ {0}).ncard = 2)
        have hx_mem : x ∈ e \ {0} := hxy_eq ▸ Set.mem_insert x {y}
        have hy_mem : y ∈ e \ {0} := hxy_eq ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
        have hxQ : x ∈ Q := (Set.mem_insert_iff.mp (heK₀ hx_mem.1)).resolve_left hx_mem.2
        have hyQ : y ∈ Q := (Set.mem_insert_iff.mp (heK₀ hy_mem.1)).resolve_left hy_mem.2
        exact ⟨Or.inr ⟨x, y, hQW x hxQ, hQW y hyQ, hxy, by
          rw [← Set.insert_eq_of_mem h0, ← Set.insert_sdiff_singleton, hxy_eq]⟩, heK₀⟩
      have heQ : e ⊆ Q := fun z hz ↦
        (Set.mem_insert_iff.mp (heK₀ hz)).resolve_left fun hEq ↦ h0e (hEq ▸ hz)
      obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp
        (by rw [Set.ncard_sdiff heQ hefin, hQcard, he3] : (Q \ e).ncard = 1)
      have hz_mem : z ∈ Q \ e := hz_eq ▸ Set.mem_singleton z
      have he_eq_sdiff : e = Q \ {z} := by
        ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun hw ↦ ⟨heQ hw, fun hEq ↦ hz_mem.2 (hEq ▸ hw)⟩, fun ⟨hwQ, hwz⟩ ↦ ?_⟩
        by_contra hwe; exact hwz (Set.mem_singleton_iff.mp (hz_eq ▸ ⟨hwQ, hwe⟩))
      have hzQ : z ∈ Q := hz_mem.1; rw [hQ_four] at hzQ
      rcases hzQ with rfl | rfl | rfl | rfl
      · exfalso; apply hnot
        have : e = {b, c, d} := by rw [he_eq_sdiff, hQ_four]; ext w; simp; grind
        exact ⟨Or.inl (this ▸ hbcd_base), heK₀⟩
      · exfalso; apply hnot
        have : e = {a, c, d} := by rw [he_eq_sdiff, hQ_four]; ext w; simp; grind
        exact ⟨Or.inl (this ▸ hacd_base), heK₀⟩
      · right; rw [he_eq_sdiff, hQ_four]; ext w; simp; grind
      · left; rw [he_eq_sdiff, hQ_four]; ext w; simp; grind
    · have hcompl_mem : ∀ e : Set (Fin 8), e ⊆ Q → e.ncard = 3 → e ≠ {a, c, d} → e ≠ {b, c, d} →
          e ∈ kSubsetsOn K₀ 3 ∧ ¬ (e ∈ E(twoGraphCounterexampleH') ∧ e ⊆ K₀) := by
        intro e heQ he3 hne1 hne2
        refine ⟨⟨heQ.trans (Set.subset_insert 0 Q), Set.toFinite e, he3⟩, fun ⟨heH', _⟩ ↦ ?_⟩
        rcases heH' with hB | ⟨x, y, -, -, -, rfl⟩
        · exact (hmem_base_sub_Q e hB heQ).elim hne1 hne2
        · have := hQW 0 (heQ (Set.mem_insert 0 _)); omega
      have hne_d : ∀ s : Set (Fin 8), d ∈ s → ({a, b, c} : Set (Fin 8)) ≠ s := fun s hds h ↦ by
        rcases (h ▸ hds : d ∈ ({a, b, c} : Set (Fin 8))) with rfl | rfl | rfl
        · exact had rfl
        · exact hbd rfl
        · exact hcd rfl
      have hne_c : ∀ s : Set (Fin 8), c ∈ s → ({a, b, d} : Set (Fin 8)) ≠ s := fun s hcs h ↦ by
        rcases (h ▸ hcs : c ∈ ({a, b, d} : Set (Fin 8))) with rfl | rfl | rfl
        · exact hac rfl
        · exact hbc rfl
        · exact hcd rfl
      rintro (rfl | rfl)
      · exact hcompl_mem {a, b, c} (by rw [hQ_four]; intro z hz; simp at hz ⊢; tauto)
          (ncard_triple_of_ne hab hac hbc) (hne_d _ (by simp)) (hne_d _ (by simp))
      · exact hcompl_mem {a, b, d} (by rw [hQ_four]; intro z hz; simp at hz ⊢; tauto)
          (ncard_triple_of_ne hab had hbd) (hne_c _ (by simp)) (hne_c _ (by simp))
  let π : Equiv.Perm (Fin 8) := (Equiv.swap a c).trans (Equiv.swap b d)
  have hπa : π a = c := by
    change Equiv.swap b d (Equiv.swap a c a) = c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd]
  have hπc : π c = a := by
    change Equiv.swap b d (Equiv.swap a c c) = a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab had]
  have hπb : π b = d := by
    change Equiv.swap b d (Equiv.swap a c b) = d
    rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_left]
  have hπd : π d = b := by
    change Equiv.swap b d (Equiv.swap a c d) = b
    rw [Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm, Equiv.swap_apply_right]
  have h0ne : ∀ z : Fin 8, 2 ≤ z.val → (0 : Fin 8) ≠ z := fun z hz hEq ↦ by
    rw [← hEq] at hz; contradiction
  have hπ0 : π 0 = 0 := by
    change Equiv.swap b d (Equiv.swap a c 0) = 0
    rw [Equiv.swap_apply_of_ne_of_ne (h0ne a ha2) (h0ne c hc2),
      Equiv.swap_apply_of_ne_of_ne (h0ne b hb2) (h0ne d hd2)]
  have hπ_invol : ∀ x : Fin 8, π (π x) = x := fun x ↦ by
    by_cases hxa : x = a; · rw [hxa, hπa, hπc]
    by_cases hxc : x = c; · rw [hxc, hπc, hπa]
    by_cases hxb : x = b; · rw [hxb, hπb, hπd]
    by_cases hxd : x = d; · rw [hxd, hπd, hπb]
    have hfix : π x = x := by
      change Equiv.swap b d (Equiv.swap a c x) = x
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxb hxd]
    rw [hfix, hfix]
  have hπ_mem_K₀ : ∀ x : Fin 8, x ∈ K₀ → π x ∈ K₀ := fun x hx ↦ by
    simp only [K₀, hQ_four, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hπ0, hπa, hπb, hπc, hπd]
  have hVH : V(twoGraphCounterexampleH.induce K₀) = K₀ :=
    induce_vertexSet_of_subset (Set.subset_univ _)
  have hVC : V(ucompl 3 (twoGraphCounterexampleH'.induce K₀)) = K₀ := by
    rw [ucompl_vertexSet, induce_vertexSet_of_subset (Set.subset_univ _)]
  let eV : V(twoGraphCounterexampleH.induce K₀) ≃
      V(ucompl 3 (twoGraphCounterexampleH'.induce K₀)) :=
    { toFun := fun x ↦
        ⟨π x.1, (Set.ext_iff.mp hVC _).mpr (hπ_mem_K₀ x.1 ((Set.ext_iff.mp hVH _).mp x.2))⟩
      invFun := fun x ↦
        ⟨π x.1, (Set.ext_iff.mp hVH _).mpr (hπ_mem_K₀ x.1 ((Set.ext_iff.mp hVC _).mp x.2))⟩
      left_inv := fun x ↦ Subtype.ext (hπ_invol x.1)
      right_inv := fun x ↦ Subtype.ext (hπ_invol x.1) }
  have hmap_eV : ∀ s : Set (Fin 8), s ⊆ K₀ → Hypergraph.mapSet eV s = π '' s := fun s hs ↦ by
    ext y; simp only [Hypergraph.mem_mapSet_iff, eV, Equiv.coe_fn_mk, Subtype.exists, hVH,
      Set.mem_image]
    exact ⟨fun ⟨x, _, hxs, hxy⟩ ↦ ⟨x, hxs, hxy⟩, fun ⟨x, hxs, hxy⟩ ↦ ⟨x, hs hxs, hxs, hxy⟩⟩
  refine ⟨{ toEquiv := eV, map_edgeSet' := ?_ }⟩
  rw [hEH, hEH'_compl, Set.image_pair,
    hmap_eV _ (by rintro z (rfl | rfl | rfl) <;> simp [K₀, hQ_four]),
    hmap_eV _ (by rintro z (rfl | rfl | rfl) <;> simp [K₀, hQ_four]),
    show π '' ({a, c, d} : Set (Fin 8)) = {a, b, c} by ext x; simp [hπa, hπc, hπd]; tauto,
    show π '' ({b, c, d} : Set (Fin 8)) = {a, b, d} by ext x; simp [hπb, hπc, hπd]; tauto]

private lemma isIso_induce_zero_mem_one_notMem {K : Set (Fin 8)} (hK5 : K.ncard = 5)
    (h0 : (0 : Fin 8) ∈ K) (h1 : (1 : Fin 8) ∉ K) :
    IsIso (twoGraphCounterexampleH.induce K) (ucompl 3 (twoGraphCounterexampleH'.induce K)) := by
  let Q : Set (Fin 8) := K \ {0}
  have hQW : ∀ x ∈ Q, 2 ≤ x.val := fun x ⟨hxK, hx0⟩ ↦ by
    have : x ≠ 1 := fun hEq ↦ h1 (hEq ▸ hxK); have : x ≠ 0 := hx0; omega
  have hQcard : Q.ncard = 4 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0) (Set.finite_singleton 0),
      hK5, Set.ncard_singleton]
  rw [← show insert (0 : Fin 8) Q = K by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]]
  exact isIso_induce_insert_zero_ucompl hQW hQcard

/-- `twoGraphCounterexampleH` and `twoGraphCounterexampleH'` are `5`-hypomorphic up to `3`-uniform
complementation on `Fin 8`. -/
theorem isKHypomorphicUpToCompl_twoGraphCounterexample :
    IsKHypomorphicUpToCompl 3 5 twoGraphCounterexampleH twoGraphCounterexampleH' := by
  refine ⟨rfl, fun K hK ↦ ?_⟩
  by_cases h0 : (0 : Fin 8) ∈ K <;> by_cases h1 : (1 : Fin 8) ∈ K
  · have hswapK : Equiv.swap (0 : Fin 8) 1 '' K = K := by
      ext y; simp only [Set.mem_image]
      have hmem : ∀ z ∈ K, Equiv.swap (0 : Fin 8) 1 z ∈ K := fun z hz ↦ by
        by_cases hz0 : z = 0; · rwa [hz0, Equiv.swap_apply_left]
        by_cases hz1 : z = 1; · rwa [hz1, Equiv.swap_apply_right]
        rwa [Equiv.swap_apply_of_ne_of_ne hz0 hz1]
      exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hmem x hx,
        fun hy ↦ ⟨Equiv.swap 0 1 y, hmem y hy, Equiv.swap_apply_self 0 1 y⟩⟩
    have hiso := (⟨isoInduce twoGraphGlobalSwapIso (Set.subset_univ K)⟩ :
      IsIso (twoGraphCounterexampleH.induce K) _)
    rw [show twoGraphGlobalSwapIso.toEquiv = twoGraphGlobalSwapEquiv from rfl,
      mapSet_twoGraphGlobalSwapEquiv, hswapK] at hiso
    exact Or.inl hiso
  · exact Or.inr (isIso_induce_zero_mem_one_notMem hK.2.2 h0 h1)
  · let K' : Set (Fin 8) := Equiv.swap (0 : Fin 8) 1 '' K
    have h0' : (0 : Fin 8) ∈ K' := ⟨1, h1, Equiv.swap_apply_right 0 1⟩
    have h1' : (1 : Fin 8) ∉ K' := fun ⟨x, hx, hEq⟩ ↦
      h0 ((by simpa using congrArg (Equiv.swap (0 : Fin 8) 1) hEq : x = 0) ▸ hx)
    have hK'_card : K'.ncard = 5 := by
      rw [Set.ncard_image_of_injective _ (Equiv.injective _), hK.2.2]
    have hiso_compl' := isIso_induce_zero_mem_one_notMem hK'_card h0' h1'
    have hiso1 : IsIso (twoGraphCounterexampleH.induce K) (twoGraphCounterexampleH'.induce K') := by
      have h := (⟨isoInduce twoGraphGlobalSwapIso (Set.subset_univ K)⟩ :
        IsIso (twoGraphCounterexampleH.induce K) _)
      rwa [show twoGraphGlobalSwapIso.toEquiv = twoGraphGlobalSwapEquiv from rfl,
        mapSet_twoGraphGlobalSwapEquiv] at h
    have hsymm_map : Hypergraph.mapSet twoGraphGlobalSwapIso.symm.toEquiv K = K' := by
      ext y; simp only [twoGraphGlobalSwapIso, Hypergraph.Iso.symm_toEquiv,
        twoGraphGlobalSwapEquiv, Hypergraph.mem_mapSet_iff, Equiv.symm_mk, Equiv.coe_fn_mk,
        Subtype.exists, twoGraphCounterexampleH'_vertexSet, Set.mem_univ, exists_true_left, K',
        Set.mem_image]
    have hiso2 : IsIso (twoGraphCounterexampleH'.induce K) (twoGraphCounterexampleH.induce K') := by
      have h := (⟨isoInduce twoGraphGlobalSwapIso.symm (Set.subset_univ K)⟩ :
        IsIso (twoGraphCounterexampleH'.induce K) _)
      rwa [hsymm_map] at h
    rcases IsIsoUpToCompl.symm (isUniform_induce isUniform_twoGraphCounterexampleH' K')
        (Or.inr hiso_compl') with ha | hb
    · exact Or.inl ((hiso1.trans ha).trans hiso2.symm)
    · exact Or.inr ((hiso1.trans hb).trans (hiso2.symm.ucompl 3))
  · have hKW : ∀ x ∈ K, 2 ≤ x.val := fun x hxK ↦ by
      have : x ≠ 0 := fun hEq ↦ h0 (hEq ▸ hxK); have : x ≠ 1 := fun hEq ↦ h1 (hEq ▸ hxK); omega
    have hEqInd : twoGraphCounterexampleH.induce K = twoGraphCounterexampleH'.induce K := by
      ext e; · simp
      simp only [Hypergraph.mem_induce_edgeSet_iff]; refine and_congr_left fun heK ↦ ⟨?_, ?_⟩
      · rintro (hB | ⟨x, y, -, -, -, rfl⟩)
        · exact Or.inl hB
        · have := hKW 1 (heK (Set.mem_insert 1 _)); omega
      · rintro (hB | ⟨x, y, -, -, -, rfl⟩)
        · exact Or.inl hB
        · have := hKW 0 (heK (Set.mem_insert 0 _)); omega
    rw [hEqInd]; exact IsIsoUpToCompl.refl 3 _

/-- Packaged counterexample on `Fin 8` showing that at `ℓ = 1` (`h = 3`, `k = 5`, `v = 8 = 5 + 3`),
two `3`-uniform hypergraphs on the same `8`-element vertex set can be `5`-hypomorphic up to
complementation without being equal up to complementation. -/
theorem exists_fin_eight_isKHypomorphicUpToCompl_not_isEqUpToCompl :
    ∃ H H' : Hypergraph (Fin 8),
      V(H) = Set.univ ∧ V(H') = Set.univ ∧ H.IsUniform 3 ∧ H'.IsUniform 3 ∧
        IsKHypomorphicUpToCompl 3 5 H H' ∧ ¬ IsEqUpToCompl 3 H H' :=
  ⟨twoGraphCounterexampleH, twoGraphCounterexampleH', rfl, rfl,
    isUniform_twoGraphCounterexampleH, isUniform_twoGraphCounterexampleH',
    isKHypomorphicUpToCompl_twoGraphCounterexample, not_isEqUpToCompl_twoGraphCounterexample⟩

end TwoGraphCounterexample

end Papers.arxiv_1501_05181
