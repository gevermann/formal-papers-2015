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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1501_05181.Defs

import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Tactic.FinCases
import Papers.arxiv_1501_05181.IncidenceMatrices

/-!
# Monomorphic Decompositions, Fraïssé's Theorem, and the Almost-Constant Threshold

This module formalizes Section 2.3 of Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to
complementation* (`arXiv:1501.05181v1`), under standard Lean axioms: `F`-constancy, constant
blocks, almost-constant hypergraphs, monomorphic decompositions, `monomorphicEquiv` (`≡_ℋ`) and its
components, Fraïssé's Ramsey reduction, and the threshold `psi h = h + 2 ^ ⌊log₂ h⌋`.

## Main declarations

- `IsSetConstant`, `IsConstantBlock`, `IsAlmostConstant`, `IsSetPartition`, `IsMonomorphicDecomp`.
- `isConstantBlock_two_iff`, `isConstantBlock_two_toHypergraph_iff`: constant blocks at `h = 2`.
- `isMonomorphicDecomp_of_forall_ncard_inter_eq`, `isMonomorphicDecomp_iff_forall_ncard_inter_eq`.
- `monomorphicEquiv`, `monomorphicComponent`, `monomorphicComponents`,
  `isConstantBlock_of_mem_monomorphicComponents`, `isMonomorphicDecomp_monomorphicComponents`,
  `IsConstantBlock.exists_mem_monomorphicComponents_superset`,
  `IsMonomorphicDecomp.refines_monomorphicComponents`, `monomorphicEquiv_ucompl_iff`,
  `monomorphicComponents_ucompl`, `Iso.monomorphicEquiv_iff`, `Iso.mapSet_monomorphicComponent`,
  `Iso.bijOn_mapSet_monomorphicComponents`.
- `exists_infinite_subset_isSetConstant_superset`, `exists_infinite_subset_isSetConstant`.
- `psi`, `isEqUpToCompl_of_isSetConstant_empty`, `isEqUpToCompl_of_isSetConstant`,
  `isEqUpToCompl_of_isSetConstant_of_le_encard`, `isEqUpToCompl_of_isSetConstant_of_infinite`.
- `seuilCounterexampleH`, `seuilCounterexampleH'`, `seuil_counterexample_card_sdiff_eq`.

## Source correspondence

`main.tex`, Section 2.3 (lines 361–502):
- Lines 361–378 (Example 1, Lemma 1 / `\label{lem:partition}`): `IsSetConstant`, `IsConstantBlock`,
  `IsAlmostConstant`, `IsMonomorphicDecomp`, `isConstantBlock_two_iff`,
  `isMonomorphicDecomp_iff_forall_ncard_inter_eq`.
- Lines 380–409 (`\label{eq:def2}`, Proposition 3 / `\label{maurice-thiery}`): `monomorphicEquiv`,
  `monomorphicComponents`, `isMonomorphicDecomp_monomorphicComponents`, `Iso.monomorphicEquiv_iff`.
- Lines 417–419, 521 (Theorem 8 / `\label{FRA}`): `exists_infinite_subset_isSetConstant_superset`.
- Lines 425–501 (Theorem 9 / `\label{seuil}`): `psi`, `isEqUpToCompl_of_isSetConstant`.

## Formalization notes

- In `arXiv:1501.05181v1` (`main.tex`, Theorem 9 / `\label{seuil}`,
  condition `2)` on line 429), `|V \ F| ≥ h` is written, whereas choosing `S ⊆ V \ (F ∪ A)` of size
  `s = 2 ^ ⌊log₂ h⌋ = psi h - h` for `|A ∩ F| = ℓ ≥ 1` (line 449, `|A \ F| ≤ h - 1`) requires
  `|V \ F| ≥ psi h - 1` when `F ≠ ∅`. On `V = Fin 4`, `F = {0, 1}` (`h = 2`, `psi 2 = 4`,
  `|V \ F| = 2`), `seuilCounterexampleH` and `seuilCounterexampleH'` satisfy all standing and local
  hypotheses yet `¬ IsEqUpToCompl 2 H H'` (`seuil_counterexample_card_sdiff_eq`).
  `isEqUpToCompl_of_isSetConstant` proves the conclusion for all `h : ℕ` under
  `F = ∅ ∨ (psi h - 1 : ℕ∞) ≤ (V \ F).encard` (automatic on infinite `V` with finite `F`, line
  521; `isEqUpToCompl_of_isSetConstant_of_infinite`).
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_1501_05181

private lemma edgeInd_eq_iff {α β : Type*} {G : Hypergraph α} {H : Hypergraph β}
    {E₁ : Set α} {E₂ : Set β} :
    edgeInd G E₁ = edgeInd H E₂ ↔ (E₁ ∈ E(G) ↔ E₂ ∈ E(H)) := by
  by_cases h1 : E₁ ∈ E(G) <;> by_cases h2 : E₂ ∈ E(H) <;>
    simp [edgeInd_of_mem, edgeInd_of_notMem, h1, h2]

/-! ### 1. `F`-constancy, constant blocks, almost-constancy, and monomorphic decompositions -/

section ConstantBlocksAndDecompositions

variable {α : Type*}

/-- A hypergraph `H` is *`F`-constant* (at arity `h`) if `F ⊆ V(H)` and `edgeInd H` on `h`-element
subsets of `V(H)` depends only on the intersection with `F`. -/
def IsSetConstant (h : ℕ) (H : Hypergraph α) (F : Set α) : Prop :=
  F ⊆ V(H) ∧ ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
    A ∩ F = A' ∩ F → edgeInd H A = edgeInd H A'

/-- Definitional unfolding of `IsSetConstant`. -/
lemma isSetConstant_def (h : ℕ) (H : Hypergraph α) (F : Set α) :
    IsSetConstant h H F ↔ F ⊆ V(H) ∧ ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
      A ∩ F = A' ∩ F → edgeInd H A = edgeInd H A' := by rfl

/-- Characterization of `IsSetConstant`. -/
@[simp, grind =] theorem isSetConstant_iff {h : ℕ} {H : Hypergraph α} {F : Set α} :
    IsSetConstant h H F ↔ F ⊆ V(H) ∧ ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
      A ∩ F = A' ∩ F → edgeInd H A = edgeInd H A' := by rfl

/-- Every hypergraph `H` is `V(H)`-constant at every arity `h`. -/
theorem isSetConstant_vertexSet (h : ℕ) (H : Hypergraph α) : IsSetConstant h H V(H) := by
  refine ⟨Set.Subset.rfl, fun A hA A' hA' hEq ↦ ?_⟩
  rw [Set.inter_eq_left.mpr hA.1, Set.inter_eq_left.mpr hA'.1] at hEq; exact hEq ▸ rfl

/-- Upward monotonicity of `IsSetConstant` in `F ⊆ F' ⊆ V(H)`. -/
theorem IsSetConstant.mono {h : ℕ} {H : Hypergraph α} {F F' : Set α}
    (hc : IsSetConstant h H F) (hFF' : F ⊆ F') (hF'V : F' ⊆ V(H)) : IsSetConstant h H F' := by
  refine ⟨hF'V, fun A hA A' hA' hEq ↦ hc.2 A hA A' hA' ?_⟩
  have hinter : F' ∩ F = F := Set.inter_eq_right.mpr hFF'
  rw [← hinter, ← Set.inter_assoc, hEq, Set.inter_assoc, hinter]

/-- `F`-constancy is preserved by `h`-uniform complementation. -/
theorem IsSetConstant.ucompl {h : ℕ} {H : Hypergraph α} {F : Set α} (hc : IsSetConstant h H F) :
    IsSetConstant h (Papers.arxiv_1501_05181.ucompl h H) F := by
  refine ⟨hc.1, fun A hA A' hA' hEq ↦ ?_⟩
  rw [ucompl_vertexSet] at hA hA'
  rw [edgeInd_ucompl hA, edgeInd_ucompl hA', hc.2 A hA A' hA' hEq]

/-- A hypergraph `H` is `F`-constant iff `ucompl h H` is `F`-constant. -/
theorem isSetConstant_ucompl_iff {h : ℕ} {H : Hypergraph α} {F : Set α} :
    IsSetConstant h (ucompl h H) F ↔ IsSetConstant h H F := by
  refine ⟨fun hc ↦ ⟨hc.1, fun A hA A' hA' hEq ↦ ?_⟩, IsSetConstant.ucompl⟩
  have h1 := hc.2 A hA A' hA' hEq
  rw [edgeInd_ucompl hA, edgeInd_ucompl hA'] at h1
  have := edgeInd_le_one H A; have := edgeInd_le_one H A'; omega

/-- Restricting an `F`-constant hypergraph `H` to `W` yields a `(W ∩ F)`-constant `H.induce W`. -/
theorem IsSetConstant.induce {h : ℕ} {H : Hypergraph α} {F : Set α}
    (hc : IsSetConstant h H F) (W : Set α) : IsSetConstant h (H.induce W) (W ∩ F) := by
  refine ⟨fun x hx ↦ ⟨hc.1 hx.2, hx.1⟩, fun A hA A' hA' hEq ↦ ?_⟩
  rw [Hypergraph.induce_vertexSet] at hA hA'
  have hAW : A ⊆ W := fun x hx ↦ (hA.1 hx).2
  have hA'W : A' ⊆ W := fun x hx ↦ (hA'.1 hx).2
  have hind : ∀ {E : Set α}, E ⊆ W → edgeInd (H.induce W) E = edgeInd H E :=
    fun hEW ↦ edgeInd_eq_iff.mpr ⟨fun hE ↦ hE.1, fun hE ↦ ⟨hE, hEW⟩⟩
  rw [hind hAW, hind hA'W]
  refine hc.2 A ⟨fun x hx ↦ (hA.1 hx).1, hA.2⟩ A' ⟨fun x hx ↦ (hA'.1 hx).1, hA'.2⟩ ?_
  rw [← Set.inter_eq_left.mpr hAW, Set.inter_assoc, hEq, ← Set.inter_assoc,
    Set.inter_eq_left.mpr hA'W]

/-- When `F ⊆ W`, restricting an `F`-constant hypergraph `H` to `W` yields an `F`-constant
`H.induce W`. -/
theorem IsSetConstant.induce_of_subset {h : ℕ} {H : Hypergraph α} {F W : Set α}
    (hc : IsSetConstant h H F) (hFW : F ⊆ W) : IsSetConstant h (H.induce W) F :=
  Set.inter_eq_right.mpr hFW ▸ hc.induce W

/-- A subset `B ⊆ V(H)` is a *constant block* of `H` if `H` is `(V(H) \ B)`-constant. -/
def IsConstantBlock (h : ℕ) (H : Hypergraph α) (B : Set α) : Prop :=
  B ⊆ V(H) ∧ IsSetConstant h H (V(H) \ B)

/-- Definitional unfolding of `IsConstantBlock`. -/
lemma isConstantBlock_def (h : ℕ) (H : Hypergraph α) (B : Set α) :
    IsConstantBlock h H B ↔ B ⊆ V(H) ∧ IsSetConstant h H (V(H) \ B) := by rfl

/-- Characterization of `IsConstantBlock`. -/
@[simp, grind =] theorem isConstantBlock_iff {h : ℕ} {H : Hypergraph α} {B : Set α} :
    IsConstantBlock h H B ↔ B ⊆ V(H) ∧ IsSetConstant h H (V(H) \ B) := by rfl

/-- Set-difference characterization of `IsConstantBlock`: `B ⊆ V(H)` is a constant block iff
`edgeInd H A = edgeInd H A'` for all `A, A' ∈ kSubsetsOn V(H) h` with `A \ B = A' \ B`. -/
theorem isConstantBlock_iff_sdiff {h : ℕ} {H : Hypergraph α} {B : Set α} :
    IsConstantBlock h H B ↔
      B ⊆ V(H) ∧ ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
        A \ B = A' \ B → edgeInd H A = edgeInd H A' := by
  rw [isConstantBlock_iff, isSetConstant_iff]
  have hsdiff : ∀ {A : Set α}, A ⊆ V(H) → A ∩ (V(H) \ B) = A \ B := fun hAV ↦
    Set.ext fun x ↦ ⟨fun ⟨hxA, _, hxB⟩ ↦ ⟨hxA, hxB⟩, fun ⟨hxA, hxB⟩ ↦ ⟨hxA, hAV hxA, hxB⟩⟩
  refine and_congr_right fun _ ↦ ⟨fun hc A hA A' hA' hEq ↦ hc.2 A hA A' hA' ?_,
    fun hEq ↦ ⟨Set.sdiff_subset, fun A hA A' hA' hinter ↦ hEq A hA A' hA' ?_⟩⟩
  · rw [hsdiff hA.1, hsdiff hA'.1, hEq]
  · rwa [hsdiff hA.1, hsdiff hA'.1] at hinter

/-- Every subset of a constant block is a constant block. -/
theorem IsConstantBlock.subset {h : ℕ} {H : Hypergraph α} {B B' : Set α}
    (hb : IsConstantBlock h H B) (hsub : B' ⊆ B) : IsConstantBlock h H B' :=
  ⟨hsub.trans hb.1, hb.2.mono (Set.sdiff_subset_sdiff_right hsub) Set.sdiff_subset⟩

/-- The empty set is always a constant block. -/
theorem isConstantBlock_empty (h : ℕ) (H : Hypergraph α) : IsConstantBlock h H ∅ := by
  rw [isConstantBlock_def, Set.sdiff_empty]; exact ⟨Set.empty_subset _, isSetConstant_vertexSet h H⟩

/-- Every singleton `{x}` with `x ∈ V(H)` is a constant block. -/
theorem isConstantBlock_singleton (h : ℕ) {H : Hypergraph α} {x : α} (hx : x ∈ V(H)) :
    IsConstantBlock h H {x} := by
  rw [isConstantBlock_iff_sdiff]
  refine ⟨Set.singleton_subset_iff.mpr hx, fun A hA A' hA' hEq ↦ ?_⟩
  suffices A = A' from this ▸ rfl
  by_cases hxA : x ∈ A
  · have hc1 : (A \ {x}).ncard + 1 = h := by
      rw [Set.ncard_sdiff_singleton_add_one hxA hA.2.1, hA.2.2]
    have hxA' : x ∈ A' := by
      by_contra hxA'; rw [hEq, Set.sdiff_singleton_eq_self hxA', hA'.2.2] at hc1; omega
    rw [← Set.insert_sdiff_self_of_mem hxA, hEq, Set.insert_sdiff_self_of_mem hxA']
  · rw [Set.sdiff_singleton_eq_self hxA] at hEq
    exact Set.eq_of_subset_of_ncard_le (hEq ▸ Set.sdiff_subset)
      (by rw [hA.2.2, hA'.2.2]) hA'.2.1

/-- Constant blocks are invariant under `h`-uniform complementation. -/
theorem isConstantBlock_ucompl_iff {h : ℕ} {H : Hypergraph α} {B : Set α} :
    IsConstantBlock h (ucompl h H) B ↔ IsConstantBlock h H B := by
  rw [isConstantBlock_iff, isConstantBlock_iff, ucompl_vertexSet, isSetConstant_ucompl_iff]

/-- On `h`-element subsets contained inside a constant block `B`, `edgeInd H` is constant. -/
theorem IsConstantBlock.edgeInd_eq_of_subset {h : ℕ} {H : Hypergraph α} {B A A' : Set α}
    (hb : IsConstantBlock h H B) (hA : A ∈ kSubsetsOn B h) (hA' : A' ∈ kSubsetsOn B h) :
    edgeInd H A = edgeInd H A' :=
  (isConstantBlock_iff_sdiff.mp hb).2 A (kSubsetsOn_mono hb.1 h hA)
    A' (kSubsetsOn_mono hb.1 h hA')
    (by rw [Set.sdiff_eq_empty.mpr hA.1, Set.sdiff_eq_empty.mpr hA'.1])

/-- A hypergraph `H` is *almost-constant* (at arity `h`) if it is `F`-constant for some finite
subset `F ⊆ V(H)`. -/
def IsAlmostConstant (h : ℕ) (H : Hypergraph α) : Prop :=
  ∃ F : Set α, F.Finite ∧ IsSetConstant h H F

/-- Definitional unfolding of `IsAlmostConstant`. -/
lemma isAlmostConstant_def (h : ℕ) (H : Hypergraph α) :
    IsAlmostConstant h H ↔ ∃ F : Set α, F.Finite ∧ IsSetConstant h H F := by rfl

/-- Characterization of `IsAlmostConstant`. -/
@[simp, grind =] theorem isAlmostConstant_iff {h : ℕ} {H : Hypergraph α} :
    IsAlmostConstant h H ↔ ∃ F : Set α, F.Finite ∧ IsSetConstant h H F := by rfl

/-- Almost-constancy is invariant under `h`-uniform complementation. -/
theorem isAlmostConstant_ucompl_iff {h : ℕ} {H : Hypergraph α} :
    IsAlmostConstant h (ucompl h H) ↔ IsAlmostConstant h H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isSetConstant_ucompl_iff

/-- Every induced subhypergraph of an almost-constant hypergraph is almost-constant. -/
theorem IsAlmostConstant.induce {h : ℕ} {H : Hypergraph α} (hac : IsAlmostConstant h H)
    (W : Set α) : IsAlmostConstant h (H.induce W) :=
  let ⟨F, hF, hc⟩ := hac; ⟨W ∩ F, hF.inter_of_right W, hc.induce W⟩

/-- Every hypergraph on a finite vertex set is almost-constant. -/
theorem isAlmostConstant_of_finite_vertexSet (h : ℕ) {H : Hypergraph α} (hV : V(H).Finite) :
    IsAlmostConstant h H := ⟨V(H), hV, isSetConstant_vertexSet h H⟩

/-- `P` is a *set partition* of `V : Set α` if `∅ ∉ P`, `⋃₀ P = V`, and distinct members of `P`
are disjoint. -/
def IsSetPartition (V : Set α) (P : Set (Set α)) : Prop :=
  ∅ ∉ P ∧ ⋃₀ P = V ∧ P.PairwiseDisjoint id

/-- Definitional unfolding of `IsSetPartition`. -/
lemma isSetPartition_def (V : Set α) (P : Set (Set α)) :
    IsSetPartition V P ↔ ∅ ∉ P ∧ ⋃₀ P = V ∧ P.PairwiseDisjoint id := by rfl

/-- Characterization of `IsSetPartition`. -/
@[simp, grind =] theorem isSetPartition_iff {V : Set α} {P : Set (Set α)} :
    IsSetPartition V P ↔ ∅ ∉ P ∧ ⋃₀ P = V ∧ P.PairwiseDisjoint id := by rfl

/-- A *monomorphic decomposition* of `H` (at arity `h`) is a partition of `V(H)` into constant
blocks of `H`. -/
def IsMonomorphicDecomp (h : ℕ) (H : Hypergraph α) (P : Set (Set α)) : Prop :=
  IsSetPartition V(H) P ∧ ∀ B ∈ P, IsConstantBlock h H B

/-- Definitional unfolding of `IsMonomorphicDecomp`. -/
lemma isMonomorphicDecomp_def (h : ℕ) (H : Hypergraph α) (P : Set (Set α)) :
    IsMonomorphicDecomp h H P ↔ IsSetPartition V(H) P ∧ ∀ B ∈ P, IsConstantBlock h H B := by rfl

/-- Characterization of `IsMonomorphicDecomp`. -/
@[simp, grind =] theorem isMonomorphicDecomp_iff {h : ℕ} {H : Hypergraph α} {P : Set (Set α)} :
    IsMonomorphicDecomp h H P ↔ IsSetPartition V(H) P ∧ ∀ B ∈ P, IsConstantBlock h H B := by rfl

/-- Monomorphic decompositions are invariant under `h`-uniform complementation. -/
theorem isMonomorphicDecomp_ucompl_iff {h : ℕ} {H : Hypergraph α} {P : Set (Set α)} :
    IsMonomorphicDecomp h (ucompl h H) P ↔ IsMonomorphicDecomp h H P := by
  rw [isMonomorphicDecomp_def, isMonomorphicDecomp_def, ucompl_vertexSet]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ isConstantBlock_ucompl_iff

/-! #### `2`-uniform hypergraphs and simple graphs -/

private lemma primalGraph_adj_iff_pair_mem_edgeSet {H : Hypergraph α} (hH : H.IsUniform 2)
    {u v : α} : H.primalGraph.Adj u v ↔ ({u, v} : Set α) ∈ E(H) := by
  rw [Hypergraph.primalGraph_adj]
  refine ⟨fun ⟨huv, e, he, hu, hv⟩ ↦ ?_, fun he ↦ ?_⟩
  · exact Set.eq_of_subset_of_ncard_le (Set.pair_subset hu hv)
      (by rw [(hH e he).2, Set.ncard_pair huv]) (hH e he).1 ▸ he
  · have huv : u ≠ v := by
      rintro rfl
      have hc := (hH {u, u} he).2
      rw [Set.pair_eq_singleton, Set.ncard_singleton] at hc; omega
    exact ⟨huv, {u, v}, he, Set.mem_insert u {v}, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩

/-- Characterization of constant blocks of a `2`-uniform hypergraph `H`: `B` is a constant block of
`H` if and only if `B ⊆ V(H)`, `B` is either a clique or an independent set in `H.primalGraph`,
and `B` is autonomous (`{y, x} ∈ E(H) ↔ {y, x'} ∈ E(H)` for all `y ∈ V(H) \ B` and `x, x' ∈ B`). -/
theorem isConstantBlock_two_iff {H : Hypergraph α} (hH : H.IsUniform 2) {B : Set α} :
    IsConstantBlock 2 H B ↔
      B ⊆ V(H) ∧ (H.primalGraph.IsClique B ∨ H.primalGraph.IsIndepSet B) ∧
        ∀ y ∈ V(H) \ B, ∀ x ∈ B, ∀ x' ∈ B,
          ({y, x} : Set α) ∈ E(H) ↔ ({y, x'} : Set α) ∈ E(H) := by
  rw [isConstantBlock_iff_sdiff]
  have hpair_mem : ∀ {u v : α}, u ∈ V(H) → v ∈ V(H) → u ≠ v →
      ({u, v} : Set α) ∈ kSubsetsOn V(H) 2 :=
    fun hu hv huv ↦ ⟨Set.pair_subset hu hv, (Set.finite_singleton _).insert _, Set.ncard_pair huv⟩
  refine and_congr_right fun hBV ↦ ⟨fun hEq ↦ ⟨?_, fun y hy x hx x' hx' ↦ ?_⟩,
    fun ⟨hCI, haut⟩ A hA A' hA' hdiff ↦ ?_⟩
  · by_cases hind : H.primalGraph.IsIndepSet B
    · exact Or.inr hind
    · refine Or.inl fun u hu v hv huv ↦ ?_
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hind
      push Not at hind
      obtain ⟨x₀, hx₀, y₀, hy₀, hx₀y₀, hadj₀⟩ := hind
      have he₀ := (primalGraph_adj_iff_pair_mem_edgeSet hH).mp hadj₀
      have h1 := hEq {u, v} (hpair_mem (hBV hu) (hBV hv) huv)
        {x₀, y₀} (hpair_mem (hBV hx₀) (hBV hy₀) hx₀y₀)
        (by rw [Set.sdiff_eq_empty.mpr (Set.pair_subset hu hv),
                Set.sdiff_eq_empty.mpr (Set.pair_subset hx₀ hy₀)])
      exact (primalGraph_adj_iff_pair_mem_edgeSet hH).mpr ((edgeInd_eq_iff.mp h1).mpr he₀)
  · have hyx : y ≠ x := fun h ↦ hy.2 (h ▸ hx)
    have hyx' : y ≠ x' := fun h ↦ hy.2 (h ▸ hx')
    have hsdiff_yx : ∀ {z : α}, z ∈ B → ({y, z} : Set α) \ B = {y} := fun hz ↦
      Set.ext fun w ↦ ⟨fun ⟨hw, hwB⟩ ↦ hw.resolve_right fun hwz ↦ hwB (hwz ▸ hz),
        fun hwy ↦ ⟨Or.inl hwy, hwy ▸ hy.2⟩⟩
    exact edgeInd_eq_iff.mp (hEq {y, x} (hpair_mem hy.1 (hBV hx) hyx)
      {y, x'} (hpair_mem hy.1 (hBV hx') hyx') (by rw [hsdiff_yx hx, hsdiff_yx hx']))
  · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hA.2.2
    obtain ⟨u', v', hu'v', rfl⟩ := Set.ncard_eq_two.mp hA'.2.2
    have huV : u ∈ V(H) := hA.1 (Set.mem_insert u {v})
    have hvV : v ∈ V(H) := hA.1 (Set.mem_insert_of_mem u (Set.mem_singleton v))
    have hmixed : ∀ {a b c d : α}, a ∈ V(H) \ B → b ∈ B → c ≠ d →
        ({a, b} : Set α) \ B = ({c, d} : Set α) \ B →
        edgeInd H {a, b} = edgeInd H {c, d} := by
      intro a b c d ha hb hcd hd
      have hsab : ({a, b} : Set α) \ B = {a} :=
        Set.ext fun w ↦ ⟨fun ⟨hw, hwB⟩ ↦ hw.resolve_right fun hwb ↦ hwB (hwb ▸ hb),
          fun hwa ↦ ⟨Or.inl hwa, hwa ▸ ha.2⟩⟩
      rw [hsab] at hd
      have ha_mem : a ∈ ({c, d} : Set α) \ B := hd ▸ Set.mem_singleton a
      rcases ha_mem.1 with rfl | rfl
      · have hdB : d ∈ B := by
          by_contra hdB
          exact hcd (Set.mem_singleton_iff.mp (hd ▸
            (⟨Set.mem_insert_of_mem a (Set.mem_singleton d), hdB⟩ : d ∈ ({a, d} : Set α) \ B))).symm
        exact edgeInd_eq_iff.mpr (haut a ha b hb d hdB)
      · have hcB : c ∈ B := by
          by_contra hcB
          exact hcd (Set.mem_singleton_iff.mp (hd ▸
            (⟨Set.mem_insert c {a}, hcB⟩ : c ∈ ({c, a} : Set α) \ B)))
        rw [Set.pair_comm c a]
        exact edgeInd_eq_iff.mpr (haut a ha b hb c hcB)
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
    · have hA'sub : ({u', v'} : Set α) ⊆ B :=
        Set.sdiff_eq_empty.mp (hdiff.symm.trans (Set.sdiff_eq_empty.mpr (Set.pair_subset huB hvB)))
      have hu'B : u' ∈ B := hA'sub (Set.mem_insert u' {v'})
      have hv'B : v' ∈ B := hA'sub (Set.mem_insert_of_mem u' (Set.mem_singleton v'))
      rcases hCI with hcl | hind
      · exact edgeInd_eq_iff.mpr
          ⟨fun _ ↦ (primalGraph_adj_iff_pair_mem_edgeSet hH).mp (hcl hu'B hv'B hu'v'),
           fun _ ↦ (primalGraph_adj_iff_pair_mem_edgeSet hH).mp (hcl huB hvB huv)⟩
      · exact edgeInd_eq_iff.mpr
          ⟨fun hmem ↦ False.elim (hind huB hvB huv
              ((primalGraph_adj_iff_pair_mem_edgeSet hH).mpr hmem)),
           fun hmem ↦ False.elim (hind hu'B hv'B hu'v'
              ((primalGraph_adj_iff_pair_mem_edgeSet hH).mpr hmem))⟩
    · rw [Set.pair_comm u v] at hdiff ⊢
      exact hmixed ⟨hvV, hvB⟩ huB hu'v' hdiff
    · exact hmixed ⟨huV, huB⟩ hvB hu'v' hdiff
    · have hs : ({u, v} : Set α) \ B = {u, v} :=
        Set.ext fun w ↦ ⟨fun h ↦ h.1,
          fun hw ↦ ⟨hw, hw.elim (fun h ↦ h ▸ huB) (fun h ↦ h ▸ hvB)⟩⟩
      rw [hs] at hdiff
      exact Set.eq_of_subset_of_ncard_le (hdiff ▸ Set.sdiff_subset)
        (by rw [hA.2.2, hA'.2.2]) hA'.2.1 ▸ rfl

/-- Specialization of `isConstantBlock_two_iff` to `G.toHypergraph` for `G : SimpleGraph α`. -/
theorem isConstantBlock_two_toHypergraph_iff (G : SimpleGraph α) (B : Set α) :
    IsConstantBlock 2 G.toHypergraph B ↔
      (G.IsClique B ∨ G.IsIndepSet B) ∧
        ∀ y ∉ B, ∀ x ∈ B, ∀ x' ∈ B, G.Adj y x ↔ G.Adj y x' := by
  have hprim : G.toHypergraph.primalGraph = G := by
    ext u v
    rw [primalGraph_adj_iff_pair_mem_edgeSet G.toHypergraph_isUniform,
      SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
  rw [isConstantBlock_two_iff G.toHypergraph_isUniform, hprim]
  simp [SimpleGraph.toHypergraph_vertexSet, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]

/-! #### Partition intersection-cardinality criterion -/

/-- Sufficient block-cardinality criterion for a monomorphic decomposition. -/
theorem isMonomorphicDecomp_of_forall_ncard_inter_eq {h : ℕ} {H : Hypergraph α}
    {P : Set (Set α)} (hp : IsSetPartition V(H) P)
    (hall : ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
      (∀ B ∈ P, (A ∩ B).ncard = (A' ∩ B).ncard) → edgeInd H A = edgeInd H A') :
    IsMonomorphicDecomp h H P := by
  refine ⟨hp, fun B₀ hB₀ ↦ isConstantBlock_iff_sdiff.mpr
    ⟨hp.2.1 ▸ Set.subset_sUnion_of_mem hB₀, fun A hA A' hA' hdiff ↦ hall A hA A' hA' fun B hB ↦ ?_⟩⟩
  by_cases hBB₀ : B = B₀
  · subst hBB₀
    have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA.2.1
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B hA'.2.1
    rw [hA.2.2] at h1; rw [hA'.2.2, ← hdiff] at h2; omega
  · have hdisj : Disjoint B B₀ := hp.2.2 hB hB₀ hBB₀
    have hinter : ∀ S : Set α, S ∩ B = (S \ B₀) ∩ B := fun S ↦
      Set.ext fun x ↦ ⟨fun ⟨hxS, hxB⟩ ↦ ⟨⟨hxS, hdisj.le_compl_right hxB⟩, hxB⟩,
        fun ⟨⟨hxS, _⟩, hxB⟩ ↦ ⟨hxS, hxB⟩⟩
    rw [hinter A, hinter A', hdiff]

private lemma edgeInd_eq_of_isMonomorphicDecomp_aux {h : ℕ} {H : Hypergraph α}
    {P : Set (Set α)} (hm : IsMonomorphicDecomp h H P) :
    ∀ (n : ℕ) {A A' : Set α}, A ∈ kSubsetsOn V(H) h → A' ∈ kSubsetsOn V(H) h →
      (∀ B ∈ P, (A ∩ B).ncard = (A' ∩ B).ncard) →
      {B ∈ P | A ∩ B ≠ A' ∩ B}.Finite →
      {B ∈ P | A ∩ B ≠ A' ∩ B}.ncard = n →
      edgeInd H A = edgeInd H A'
  | 0, A, A', hA, hA', _, hQfin, hQcard => by
    have hQemp : {B ∈ P | A ∩ B ≠ A' ∩ B} = ∅ := (Set.ncard_eq_zero hQfin).mp hQcard
    have hsub : ∀ {X Y : Set α}, X ⊆ V(H) → (∀ B ∈ P, X ∩ B = Y ∩ B) → X ⊆ Y := by
      intro X Y hXV hEq x hxX
      obtain ⟨B, hBP, hxB⟩ := Set.mem_sUnion.mp (hm.1.2.1.symm ▸ hXV hxX)
      have hxY : x ∈ Y ∩ B := hEq B hBP ▸ ⟨hxX, hxB⟩
      exact hxY.1
    have hallEq : ∀ B ∈ P, A ∩ B = A' ∩ B := fun B hBP ↦ by
      by_contra hne
      exact Set.notMem_empty B (hQemp ▸ ⟨hBP, hne⟩)
    exact Set.Subset.antisymm (hsub hA.1 hallEq)
      (hsub hA'.1 fun B hBP ↦ (hallEq B hBP).symm) ▸ rfl
  | n + 1, A, A', hA, hA', hcard, hQfin, hQcard => by
    obtain ⟨B₀, hB₀Q⟩ := (Set.ncard_pos hQfin).mp (by omega)
    have hB₀P : B₀ ∈ P := hB₀Q.1
    let A₁ : Set α := (A \ B₀) ∪ (A' ∩ B₀)
    have hdisj : Disjoint (A \ B₀) (A' ∩ B₀) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
    have hA₁f : A₁.Finite := hA.2.1.sdiff.union (hA'.2.1.inter_of_left B₀)
    have hA₁V : A₁ ⊆ V(H) :=
      Set.union_subset (Set.sdiff_subset.trans hA.1) (Set.inter_subset_left.trans hA'.1)
    have hA₁c : A₁.ncard = h := by
      rw [Set.ncard_union_eq hdisj hA.2.1.sdiff (hA'.2.1.inter_of_left B₀),
        ← hcard B₀ hB₀P, add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard A B₀ hA.2.1, hA.2.2]
    have hA₁k : A₁ ∈ kSubsetsOn V(H) h := ⟨hA₁V, hA₁f, hA₁c⟩
    have hA₁_sdiff : A₁ \ B₀ = A \ B₀ := Set.ext fun x ↦
      ⟨fun ⟨h1, hxB₀⟩ ↦ ⟨h1.elim (fun h ↦ h.1) (fun h ↦ False.elim (hxB₀ h.2)), hxB₀⟩,
        fun ⟨hxA, hxB₀⟩ ↦ ⟨Or.inl ⟨hxA, hxB₀⟩, hxB₀⟩⟩
    have hstep1 : edgeInd H A = edgeInd H A₁ :=
      (isConstantBlock_iff_sdiff.mp (hm.2 B₀ hB₀P)).2 A hA A₁ hA₁k hA₁_sdiff.symm
    have hA₁_inter_self : A₁ ∩ B₀ = A' ∩ B₀ := Set.ext fun x ↦
      ⟨fun ⟨h1, hxB₀⟩ ↦ ⟨h1.elim (fun h ↦ False.elim (h.2 hxB₀)) (fun h ↦ h.1), hxB₀⟩,
        fun ⟨hxA', hxB₀⟩ ↦ ⟨Or.inr ⟨hxA', hxB₀⟩, hxB₀⟩⟩
    have hA₁_inter_other : ∀ {B : Set α}, B ∈ P → B ≠ B₀ → A₁ ∩ B = A ∩ B := fun hBP hne ↦
      let hdB := hm.1.2.2 hBP hB₀P hne
      Set.ext fun x ↦
        ⟨fun ⟨h1, hxB⟩ ↦
            ⟨h1.elim (fun h ↦ h.1) (fun h ↦ False.elim (hdB.le_compl_right hxB h.2)), hxB⟩,
          fun ⟨hxA, hxB⟩ ↦ ⟨Or.inl ⟨hxA, hdB.le_compl_right hxB⟩, hxB⟩⟩
    have hcard₁ : ∀ B ∈ P, (A₁ ∩ B).ncard = (A' ∩ B).ncard := fun B hBP ↦ by
      by_cases hBB₀ : B = B₀
      · rw [hBB₀, hA₁_inter_self]
      · rw [hA₁_inter_other hBP hBB₀, hcard B hBP]
    have hQ₁_eq : {B ∈ P | A₁ ∩ B ≠ A' ∩ B} = {B ∈ P | A ∩ B ≠ A' ∩ B} \ {B₀} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hBB₀ : B = B₀
      · subst hBB₀; simp [hA₁_inter_self]
      · exact ⟨fun ⟨hBP, hne⟩ ↦ ⟨⟨hBP, by rwa [hA₁_inter_other hBP hBB₀] at hne⟩, hBB₀⟩,
          fun ⟨⟨hBP, hne⟩, _⟩ ↦ ⟨hBP, by rwa [hA₁_inter_other hBP hBB₀]⟩⟩
    have hQ₁fin : {B ∈ P | A₁ ∩ B ≠ A' ∩ B}.Finite := hQ₁_eq ▸ hQfin.sdiff
    have hQ₁card : {B ∈ P | A₁ ∩ B ≠ A' ∩ B}.ncard = n := by
      rw [hQ₁_eq]
      have := Set.ncard_sdiff_singleton_add_one hB₀Q hQfin; omega
    exact hstep1.trans
      (edgeInd_eq_of_isMonomorphicDecomp_aux hm n hA₁k hA' hcard₁ hQ₁fin hQ₁card)

/-- Two-way characterization of monomorphic decompositions via block-intersection cardinalities. -/
theorem isMonomorphicDecomp_iff_forall_ncard_inter_eq {h : ℕ} {H : Hypergraph α}
    {P : Set (Set α)} (hp : IsSetPartition V(H) P) :
    IsMonomorphicDecomp h H P ↔
      ∀ A ∈ kSubsetsOn V(H) h, ∀ A' ∈ kSubsetsOn V(H) h,
        (∀ B ∈ P, (A ∩ B).ncard = (A' ∩ B).ncard) → edgeInd H A = edgeInd H A' := by
  refine ⟨fun hm A hA A' hA' hcard ↦ ?_, isMonomorphicDecomp_of_forall_ncard_inter_eq hp⟩
  let Q : Set (Set α) := {B ∈ P | A ∩ B ≠ A' ∩ B}
  have hQne : ∀ B ∈ Q, ((A ∪ A') ∩ B).Nonempty := fun B ⟨_, hne⟩ ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.union_inter_distrib_right] at hemp
    exact hne ((Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_left)).trans
      (Set.subset_empty_iff.mp (hemp ▸ Set.subset_union_right)).symm)
  have hQfin : Q.Finite := by
    classical
    let pick : Q → ↥(A ∪ A') := fun B ↦ ⟨(hQne B.1 B.2).some, (hQne B.1 B.2).some_mem.1⟩
    have hinj : Function.Injective pick := fun B₁ B₂ hEq ↦ Subtype.ext <| by
      by_contra hne
      have hx₁ : (pick B₁ : α) ∈ B₁.1 := (hQne B₁.1 B₁.2).some_mem.2
      have hx₂ : (pick B₁ : α) ∈ B₂.1 :=
        congrArg Subtype.val hEq ▸ (hQne B₂.1 B₂.2).some_mem.2
      exact (hp.2.2 B₁.2.1 B₂.2.1 hne).le_compl_right hx₁ hx₂
    have : Finite ↥(A ∪ A') := (hA.2.1.union hA'.2.1).to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective pick hinj)
  exact edgeInd_eq_of_isMonomorphicDecomp_aux hm Q.ncard hA hA' hcard hQfin rfl

end ConstantBlocksAndDecompositions

/-! ### 2. The canonical equivalence relation `≡_ℋ` and its components -/

section MonomorphicEquivalence

variable {α β : Type*}

private lemma union_singleton_mem_kSubsetsOn {V : Set α} {h : ℕ} {K : Set α} {x : α}
    (hKV : K ⊆ V) (hxV : x ∈ V) (hxK : x ∉ K) (hKf : K.Finite) (hKc : K.ncard + 1 = h) :
    K ∪ {x} ∈ kSubsetsOn V h :=
  ⟨Set.union_subset hKV (Set.singleton_subset_iff.mpr hxV), hKf.union (Set.finite_singleton x),
    by rw [Set.union_singleton, Set.ncard_insert_of_notMem hxK hKf, hKc]⟩

/-- The canonical monomorphic equivalence relation `x ≡_ℋ y` on `V(H)` at arity `h`. -/
def monomorphicEquiv (h : ℕ) (H : Hypergraph α) (x y : α) : Prop :=
  x ∈ V(H) ∧ y ∈ V(H) ∧ ∀ K : Set α, K ⊆ V(H) \ {x, y} → K.Finite → K.ncard + 1 = h →
    edgeInd H (K ∪ {x}) = edgeInd H (K ∪ {y})

/-- Definitional unfolding of `monomorphicEquiv`. -/
lemma monomorphicEquiv_def (h : ℕ) (H : Hypergraph α) (x y : α) :
    monomorphicEquiv h H x y ↔ x ∈ V(H) ∧ y ∈ V(H) ∧ ∀ K : Set α, K ⊆ V(H) \ {x, y} →
      K.Finite → K.ncard + 1 = h → edgeInd H (K ∪ {x}) = edgeInd H (K ∪ {y}) := by rfl

/-- Characterization of `monomorphicEquiv`. -/
@[simp, grind =] theorem monomorphicEquiv_iff {h : ℕ} {H : Hypergraph α} {x y : α} :
    monomorphicEquiv h H x y ↔ x ∈ V(H) ∧ y ∈ V(H) ∧ ∀ K : Set α, K ⊆ V(H) \ {x, y} →
      K.Finite → K.ncard + 1 = h → edgeInd H (K ∪ {x}) = edgeInd H (K ∪ {y}) := by rfl

/-- When `1 ≤ h`, `monomorphicEquiv h H x y` quantifies over
`kSubsetsOn (V(H) \ {x, y}) (h - 1)`. -/
theorem monomorphicEquiv_iff_kSubsetsOn {h : ℕ} (hh : 1 ≤ h) {H : Hypergraph α} {x y : α} :
    monomorphicEquiv h H x y ↔ x ∈ V(H) ∧ y ∈ V(H) ∧
      ∀ K ∈ kSubsetsOn (V(H) \ {x, y}) (h - 1), edgeInd H (K ∪ {x}) = edgeInd H (K ∪ {y}) := by
  rw [monomorphicEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hK K ⟨hKsub, hKf, hKc⟩ ↦ hK K hKsub hKf (by omega),
     fun hK K hKsub hKf hKc ↦ hK K ⟨hKsub, hKf, by omega⟩⟩

/-- Reflexivity of `monomorphicEquiv` on `V(H)`. -/
theorem monomorphicEquiv_refl {h : ℕ} {H : Hypergraph α} {x : α} (hx : x ∈ V(H)) :
    monomorphicEquiv h H x x := ⟨hx, hx, fun _ _ _ _ ↦ rfl⟩

/-- Symmetry of `monomorphicEquiv`. -/
@[symm] theorem monomorphicEquiv.symm {h : ℕ} {H : Hypergraph α} {x y : α}
    (hxy : monomorphicEquiv h H x y) : monomorphicEquiv h H y x :=
  ⟨hxy.2.1, hxy.1, fun K hK hKf hKc ↦ (hxy.2.2 K (Set.pair_comm y x ▸ hK) hKf hKc).symm⟩

/-- Symmetry equivalence for `monomorphicEquiv`. -/
theorem monomorphicEquiv_comm {h : ℕ} {H : Hypergraph α} {x y : α} :
    monomorphicEquiv h H x y ↔ monomorphicEquiv h H y x :=
  ⟨monomorphicEquiv.symm, monomorphicEquiv.symm⟩

/-- Transitivity of `monomorphicEquiv`. -/
theorem monomorphicEquiv.trans {h : ℕ} {H : Hypergraph α} {x y z : α}
    (hxy : monomorphicEquiv h H x y) (hyz : monomorphicEquiv h H y z) :
    monomorphicEquiv h H x z := by
  by_cases hxz : x = z; · exact hxz ▸ monomorphicEquiv_refl hxy.1
  by_cases hxy_eq : x = y; · exact hxy_eq ▸ hyz
  by_cases hyz_eq : y = z; · exact hyz_eq ▸ hxy
  refine ⟨hxy.1, hyz.2.1, fun K hK hKf hKc ↦ ?_⟩
  have hxK : x ∉ K := fun hx ↦ (hK hx).2 (Set.mem_insert x {z})
  have hzK : z ∉ K := fun hz ↦ (hK hz).2 (Set.mem_insert_of_mem x (Set.mem_singleton z))
  by_cases hyK : y ∈ K
  · let K' : Set α := (K \ {y}) ∪ {z}
    let K'' : Set α := (K \ {y}) ∪ {x}
    have hK'sub : K' ⊆ V(H) \ {x, y} := by
      rintro w (⟨hwK, hwy⟩ | rfl)
      · exact ⟨(hK hwK).1, fun hw ↦ hw.elim (fun hwx ↦ hxK (hwx ▸ hwK)) hwy⟩
      · exact ⟨hyz.2.1, fun hw ↦ hw.elim (fun hzx ↦ hxz hzx.symm) (fun hzy ↦ hyz_eq hzy.symm)⟩
    have hK''sub : K'' ⊆ V(H) \ {y, z} := by
      rintro w (⟨hwK, hwy⟩ | rfl)
      · exact ⟨(hK hwK).1, fun hw ↦ hw.elim hwy (fun hwz ↦ hzK (hwz ▸ hwK))⟩
      · exact ⟨hxy.1, fun hw ↦ hw.elim hxy_eq hxz⟩
    have hK'c : K'.ncard + 1 = h := by
      rw [show K' = insert z (K \ {y}) from Set.union_singleton,
        Set.ncard_insert_of_notMem (fun (hm : z ∈ K \ {y}) ↦ hzK hm.1) hKf.sdiff,
        Set.ncard_sdiff_singleton_add_one hyK hKf, hKc]
    have hK''c : K''.ncard + 1 = h := by
      rw [show K'' = insert x (K \ {y}) from Set.union_singleton,
        Set.ncard_insert_of_notMem (fun (hm : x ∈ K \ {y}) ↦ hxK hm.1) hKf.sdiff,
        Set.ncard_sdiff_singleton_add_one hyK hKf, hKc]
    have hswap : ∀ u : α, ((K \ {y}) ∪ {u}) ∪ {y} = K ∪ {u} := fun u ↦ by
      ext w; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hwy : w = y
      · subst hwy; exact ⟨fun _ ↦ Or.inl hyK, fun _ ↦ Or.inr rfl⟩
      · simp [hwy]
    have hK'x_eq : K' ∪ {x} = K'' ∪ {z} := by
      simp only [K', K'', Set.union_assoc, Set.union_comm {z} {x}]
    have h1 := hxy.2.2 K' hK'sub (hKf.sdiff.union (Set.finite_singleton z)) hK'c
    have h2 := hyz.2.2 K'' hK''sub (hKf.sdiff.union (Set.finite_singleton x)) hK''c
    rw [hswap z] at h1; rw [hswap x, ← hK'x_eq] at h2; exact h2.trans h1
  · exact (hxy.2.2 K (fun w hw ↦ ⟨(hK hw).1, fun h ↦ h.elim (fun hwx ↦ hxK (hwx ▸ hw))
        (fun hwy ↦ hyK (hwy ▸ hw))⟩) hKf hKc).trans
      (hyz.2.2 K (fun w hw ↦ ⟨(hK hw).1, fun h ↦ h.elim (fun hwy ↦ hyK (hwy ▸ hw))
        (fun hwz ↦ hzK (hwz ▸ hw))⟩) hKf hKc)

/-- The equivalence class (component) of `x` under `monomorphicEquiv h H`. -/
def monomorphicComponent (h : ℕ) (H : Hypergraph α) (x : α) : Set α :=
  {y ∈ V(H) | monomorphicEquiv h H x y}

/-- Definitional unfolding of `monomorphicComponent`. -/
lemma monomorphicComponent_def (h : ℕ) (H : Hypergraph α) (x : α) :
    monomorphicComponent h H x = {y ∈ V(H) | monomorphicEquiv h H x y} := by rfl

/-- Membership characterization for `monomorphicComponent`. -/
@[simp, grind =] theorem mem_monomorphicComponent_iff {h : ℕ} {H : Hypergraph α} {x y : α} :
    y ∈ monomorphicComponent h H x ↔ monomorphicEquiv h H x y :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Every vertex `x ∈ V(H)` belongs to its own `monomorphicComponent`. -/
theorem self_mem_monomorphicComponent {h : ℕ} {H : Hypergraph α} {x : α} (hx : x ∈ V(H)) :
    x ∈ monomorphicComponent h H x := mem_monomorphicComponent_iff.mpr (monomorphicEquiv_refl hx)

/-- Every `monomorphicComponent` is contained in `V(H)`. -/
theorem monomorphicComponent_subset_vertexSet (h : ℕ) (H : Hypergraph α) (x : α) :
    monomorphicComponent h H x ⊆ V(H) := fun _ hy ↦ hy.1

/-- Two vertices `x, y` (`x ∈ V(H)`) have equal components iff `monomorphicEquiv h H x y`. -/
theorem monomorphicComponent_eq_iff {h : ℕ} {H : Hypergraph α} {x y : α} (hx : x ∈ V(H)) :
    monomorphicComponent h H x = monomorphicComponent h H y ↔ monomorphicEquiv h H x y := by
  refine ⟨fun hEq ↦ (mem_monomorphicComponent_iff.mp
    (hEq ▸ self_mem_monomorphicComponent hx)).symm, fun hxy ↦ Set.ext fun z ↦ ?_⟩
  simp only [mem_monomorphicComponent_iff]
  exact ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩

/-- The family of *components* (equivalence classes of `monomorphicEquiv h H` on `V(H)`). -/
def monomorphicComponents (h : ℕ) (H : Hypergraph α) : Set (Set α) :=
  {C | ∃ x ∈ V(H), C = monomorphicComponent h H x}

/-- Definitional unfolding of `monomorphicComponents`. -/
lemma monomorphicComponents_def (h : ℕ) (H : Hypergraph α) :
    monomorphicComponents h H = {C | ∃ x ∈ V(H), C = monomorphicComponent h H x} := by rfl

/-- Membership characterization for `monomorphicComponents`. -/
@[simp, grind =] theorem mem_monomorphicComponents_iff {h : ℕ} {H : Hypergraph α} {C : Set α} :
    C ∈ monomorphicComponents h H ↔ ∃ x ∈ V(H), C = monomorphicComponent h H x := by rfl

/-- For `x ∈ V(H)`, `monomorphicComponent h H x` belongs to `monomorphicComponents h H`. -/
theorem monomorphicComponent_mem_monomorphicComponents {h : ℕ} {H : Hypergraph α} {x : α}
    (hx : x ∈ V(H)) : monomorphicComponent h H x ∈ monomorphicComponents h H := ⟨x, hx, rfl⟩

/-- Every component `C ∈ monomorphicComponents h H` is contained in `V(H)`. -/
theorem subset_vertexSet_of_mem_monomorphicComponents {h : ℕ} {H : Hypergraph α} {C : Set α}
    (hC : C ∈ monomorphicComponents h H) : C ⊆ V(H) := by
  obtain ⟨x, -, rfl⟩ := hC; exact monomorphicComponent_subset_vertexSet h H x

private lemma edgeInd_eq_of_sdiff_monomorphicComponent_aux {h : ℕ} {H : Hypergraph α} {x₀ : α} :
    ∀ (d : ℕ) {A A' : Set α}, A ∈ kSubsetsOn V(H) h → A' ∈ kSubsetsOn V(H) h →
      A \ monomorphicComponent h H x₀ = A' \ monomorphicComponent h H x₀ →
      (A \ A').ncard = d → edgeInd H A = edgeInd H A'
  | 0, A, A', hA, hA', _, hd => by
    have hsub : A ⊆ A' := Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hA.2.1.sdiff).mp hd)
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hA.2.2, hA'.2.2]) hA'.2.1 ▸ rfl
  | d + 1, A, A', hA, hA', hdiffC, hd => by
    let C := monomorphicComponent h H x₀
    obtain ⟨u, hu⟩ := (Set.ncard_pos hA.2.1.sdiff).mp (by omega : 0 < (A \ A').ncard)
    have hcard_symm : (A \ A').ncard = (A' \ A).ncard :=
      (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hA.2.1 hA'.2.1).mp
        (hA.2.2.trans hA'.2.2.symm)
    obtain ⟨v, hv⟩ := (Set.ncard_pos hA'.2.1.sdiff).mp (by omega : 0 < (A' \ A).ncard)
    have huC : u ∈ C := by
      by_contra huC; have hm : u ∈ A \ monomorphicComponent h H x₀ := ⟨hu.1, huC⟩
      rw [hdiffC] at hm; exact hu.2 hm.1
    have hvC : v ∈ C := by
      by_contra hvC; have hm : v ∈ A' \ monomorphicComponent h H x₀ := ⟨hv.1, hvC⟩
      rw [← hdiffC] at hm; exact hv.2 hm.1
    have huv : monomorphicEquiv h H u v :=
      (mem_monomorphicComponent_iff.mp huC).symm.trans (mem_monomorphicComponent_iff.mp hvC)
    let K₀ : Set α := A \ {u}; let A₁ : Set α := K₀ ∪ {v}
    have hK₀sub : K₀ ⊆ V(H) \ {u, v} := fun w ⟨hwA, hwu⟩ ↦
      ⟨hA.1 hwA, fun h ↦ h.elim hwu (fun hwv ↦ hv.2 (hwv ▸ hwA))⟩
    have hK₀c : K₀.ncard + 1 = h := by
      rw [Set.ncard_sdiff_singleton_add_one hu.1 hA.2.1, hA.2.2]
    have hstep : edgeInd H A = edgeInd H A₁ := by
      rw [← Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hu.1)]
      exact huv.2.2 K₀ hK₀sub hA.2.1.sdiff hK₀c
    have hA₁k : A₁ ∈ kSubsetsOn V(H) h :=
      union_singleton_mem_kSubsetsOn (Set.sdiff_subset.trans hA.1) (hA'.1 hv.1)
        (fun h ↦ hv.2 h.1) hA.2.1.sdiff hK₀c
    have h1 : A₁ \ C = A \ C := Set.ext fun w ↦
      ⟨fun ⟨hw, hwC⟩ ↦ ⟨hw.elim (fun h ↦ h.1) (fun hwv ↦ False.elim (hwC (hwv ▸ hvC))), hwC⟩,
        fun ⟨hwA, hwC⟩ ↦ ⟨Or.inl ⟨hwA, fun hwu ↦ hwC (hwu ▸ huC)⟩, hwC⟩⟩
    have hA₁diffA' : A₁ \ A' = (A \ A') \ {u} := Set.ext fun w ↦
      ⟨fun ⟨hw, hwA'⟩ ↦ hw.elim (fun ⟨hwA, hwu⟩ ↦ ⟨⟨hwA, hwA'⟩, hwu⟩)
          (fun hwv ↦ False.elim (hwA' (hwv ▸ hv.1))),
        fun ⟨⟨hwA, hwA'⟩, hwu⟩ ↦ ⟨Or.inl ⟨hwA, hwu⟩, hwA'⟩⟩
    have hd' : (A₁ \ A').ncard = d := by
      rw [hA₁diffA']; have := Set.ncard_sdiff_singleton_add_one hu hA.2.1.sdiff; omega
    exact hstep.trans
      (edgeInd_eq_of_sdiff_monomorphicComponent_aux d hA₁k hA' (h1.trans hdiffC) hd')

/-- Every `monomorphicComponent h H x` is a constant block of `H`. -/
theorem isConstantBlock_monomorphicComponent (h : ℕ) (H : Hypergraph α) (x : α) :
    IsConstantBlock h H (monomorphicComponent h H x) :=
  isConstantBlock_iff_sdiff.mpr ⟨monomorphicComponent_subset_vertexSet h H x,
    fun _ hA _ hA' hdiff ↦ edgeInd_eq_of_sdiff_monomorphicComponent_aux _ hA hA' hdiff rfl⟩

/-- Every component `C ∈ monomorphicComponents h H` is a constant block of `H`. -/
theorem isConstantBlock_of_mem_monomorphicComponents {h : ℕ} {H : Hypergraph α} {C : Set α}
    (hC : C ∈ monomorphicComponents h H) : IsConstantBlock h H C := by
  obtain ⟨x, -, rfl⟩ := hC; exact isConstantBlock_monomorphicComponent h H x

/-- The components `monomorphicComponents h H` form a partition of `V(H)`. -/
theorem isSetPartition_monomorphicComponents (h : ℕ) (H : Hypergraph α) :
    IsSetPartition V(H) (monomorphicComponents h H) := by
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ Set.notMem_empty x (hEq ▸ self_mem_monomorphicComponent (h := h) hx),
    Set.ext fun y ↦ ?_, ?_⟩
  · simp only [Set.mem_sUnion, mem_monomorphicComponents_iff]
    exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hy⟩ ↦ hy.1,
      fun hy ↦ ⟨monomorphicComponent h H y, ⟨y, hy, rfl⟩, self_mem_monomorphicComponent hy⟩⟩
  · rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ((monomorphicComponent_eq_iff hx₁).mpr
      ((mem_monomorphicComponent_iff.mp hz₁).trans (mem_monomorphicComponent_iff.mp hz₂).symm))

/-- The components `monomorphicComponents h H` form a monomorphic decomposition of `H`. -/
theorem isMonomorphicDecomp_monomorphicComponents (h : ℕ) (H : Hypergraph α) :
    IsMonomorphicDecomp h H (monomorphicComponents h H) :=
  ⟨isSetPartition_monomorphicComponents h H,
    fun _ hC ↦ isConstantBlock_of_mem_monomorphicComponents hC⟩

/-- Any two vertices belonging to the same constant block `B` satisfy `monomorphicEquiv h H`. -/
theorem IsConstantBlock.monomorphicEquiv {h : ℕ} {H : Hypergraph α} {B : Set α}
    (hb : IsConstantBlock h H B) {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    monomorphicEquiv h H x y := by
  refine ⟨hb.1 hx, hb.1 hy, fun K hK hKf hKc ↦ ?_⟩
  have hxK : x ∉ K := fun m ↦ (hK m).2 (Set.mem_insert x {y})
  have hyK : y ∉ K := fun m ↦ (hK m).2 (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hKV : K ⊆ V(H) := hK.trans Set.sdiff_subset
  have hsdiff : ∀ {z : α}, z ∈ B → (K ∪ {z}) \ B = K \ B := fun hz ↦
    Set.ext fun w ↦ ⟨fun ⟨hw, hwB⟩ ↦ ⟨hw.resolve_right fun hwz ↦ hwB (hwz ▸ hz), hwB⟩,
      fun ⟨hwK, hwB⟩ ↦ ⟨Or.inl hwK, hwB⟩⟩
  exact (isConstantBlock_iff_sdiff.mp hb).2
    (K ∪ {x}) (union_singleton_mem_kSubsetsOn hKV (hb.1 hx) hxK hKf hKc)
    (K ∪ {y}) (union_singleton_mem_kSubsetsOn hKV (hb.1 hy) hyK hKf hKc)
    (by rw [hsdiff hx, hsdiff hy])

/-- Every constant block `B` containing `x` is contained in `monomorphicComponent h H x`. -/
theorem IsConstantBlock.subset_monomorphicComponent {h : ℕ} {H : Hypergraph α} {B : Set α}
    (hb : IsConstantBlock h H B) {x : α} (hx : x ∈ B) : B ⊆ monomorphicComponent h H x :=
  fun _ hy ↦ mem_monomorphicComponent_iff.mpr (hb.monomorphicEquiv hx hy)

/-- Every nonempty constant block `B` is contained in some component in `monomorphicComponents`. -/
theorem IsConstantBlock.exists_mem_monomorphicComponents_superset {h : ℕ} {H : Hypergraph α}
    {B : Set α} (hb : IsConstantBlock h H B) (hBne : B.Nonempty) :
    ∃ C ∈ monomorphicComponents h H, B ⊆ C :=
  let ⟨x, hx⟩ := hBne
  ⟨monomorphicComponent h H x, monomorphicComponent_mem_monomorphicComponents (hb.1 hx),
    hb.subset_monomorphicComponent hx⟩

/-- Every monomorphic decomposition `P` of `H` refines `monomorphicComponents h H`. -/
theorem IsMonomorphicDecomp.refines_monomorphicComponents {h : ℕ} {H : Hypergraph α}
    {P : Set (Set α)} (hm : IsMonomorphicDecomp h H P) :
    ∀ B ∈ P, ∃ C ∈ monomorphicComponents h H, B ⊆ C :=
  fun B hBP ↦ (hm.2 B hBP).exists_mem_monomorphicComponents_superset
    (Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hm.1.1 (h0 ▸ hBP))

/-! #### Complement and isomorphism invariance -/

/-- `monomorphicEquiv` coincides on `H` and its `h`-uniform complement `ucompl h H`. -/
theorem monomorphicEquiv_ucompl_iff {h : ℕ} {H : Hypergraph α} {x y : α} :
    monomorphicEquiv h (ucompl h H) x y ↔ monomorphicEquiv h H x y := by
  simp only [monomorphicEquiv_iff, ucompl_vertexSet]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ forall_congr' fun K ↦
    imp_congr_right fun hK ↦ imp_congr_right fun hKf ↦ imp_congr_right fun hKc ↦ ?_
  have hxK : x ∉ K := fun m ↦ (hK m).2 (Set.mem_insert x {y})
  have hyK : y ∉ K := fun m ↦ (hK m).2 (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hKV : K ⊆ V(H) := hK.trans Set.sdiff_subset
  rw [edgeInd_ucompl (union_singleton_mem_kSubsetsOn hKV hx hxK hKf hKc),
    edgeInd_ucompl (union_singleton_mem_kSubsetsOn hKV hy hyK hKf hKc)]
  have := edgeInd_le_one H (K ∪ {x}); have := edgeInd_le_one H (K ∪ {y}); omega

/-- Each `monomorphicComponent` is unchanged under `ucompl h`. -/
@[simp] theorem monomorphicComponent_ucompl (h : ℕ) (H : Hypergraph α) (x : α) :
    monomorphicComponent h (ucompl h H) x = monomorphicComponent h H x :=
  Set.ext fun _ ↦ by rw [mem_monomorphicComponent_iff, mem_monomorphicComponent_iff,
    monomorphicEquiv_ucompl_iff]

/-- The family `monomorphicComponents` is unchanged under `ucompl h`. -/
@[simp] theorem monomorphicComponents_ucompl (h : ℕ) (H : Hypergraph α) :
    monomorphicComponents h (ucompl h H) = monomorphicComponents h H := by
  ext C; simp [mem_monomorphicComponents_iff]

private lemma mapSet_mono {G : Hypergraph α} {H : Hypergraph β} (f : V(G) ≃ V(H))
    {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) : Hypergraph.mapSet f s₁ ⊆ Hypergraph.mapSet f s₂ := fun _ hb ↦
  let ⟨x, hx, hEq⟩ := (Hypergraph.mem_mapSet_iff f).mp hb
  (Hypergraph.mem_mapSet_iff f).mpr ⟨x, h hx, hEq⟩

private lemma mapSet_union_singleton {G : Hypergraph α} {H : Hypergraph β}
    (f : V(G) ≃ V(H)) (s : Set α) (x : V(G)) :
    Hypergraph.mapSet f (s ∪ {x.1}) = Hypergraph.mapSet f s ∪ {(f x).1} := by
  ext b; simp only [Hypergraph.mem_mapSet_iff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, h, hb⟩ ↦ h.elim (fun hs ↦ Or.inl ⟨y, hs, hb⟩)
      (fun hEq ↦ Or.inr (hb ▸ congrArg (fun z : V(G) ↦ (f z).1) (Subtype.ext hEq))),
    fun h ↦ h.elim (fun ⟨y, hs, hb⟩ ↦ ⟨y, Or.inl hs, hb⟩) (fun hb ↦ ⟨x, Or.inr rfl, hb.symm⟩)⟩

private lemma monomorphicEquiv_map {h : ℕ} {H : Hypergraph α} {H' : Hypergraph β}
    (φ : H.Iso H') {x y : V(H)} (hxy : monomorphicEquiv h H x.1 y.1) :
    monomorphicEquiv h H' (φ.toEquiv x).1 (φ.toEquiv y).1 := by
  refine ⟨(φ.toEquiv x).2, (φ.toEquiv y).2, fun K' hK' hK'f hK'c ↦ ?_⟩
  have hK'V : K' ⊆ V(H') := hK'.trans Set.sdiff_subset
  let K : Set α := Hypergraph.mapSet φ.toEquiv.symm K'
  have hKV : K ⊆ V(H) := Hypergraph.mapSet_subset_vertexSet φ.toEquiv.symm K'
  have hKsub : K ⊆ V(H) \ {x.1, y.1} := by
    refine fun w hw ↦ ⟨hKV hw, ?_⟩
    rintro (rfl | rfl)
    · have hm : (φ.toEquiv.symm (φ.toEquiv x)).1 ∈ K := by
        simpa [φ.toEquiv.symm_apply_apply] using hw
      exact (hK' ((Hypergraph.val_mem_mapSet_iff φ.toEquiv.symm (φ.toEquiv x)).mp hm)).2
        (Set.mem_insert _ _)
    · have hm : (φ.toEquiv.symm (φ.toEquiv y)).1 ∈ K := by
        simpa [φ.toEquiv.symm_apply_apply] using hw
      exact (hK' ((Hypergraph.val_mem_mapSet_iff φ.toEquiv.symm (φ.toEquiv y)).mp hm)).2
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hKf : K.Finite := (Hypergraph.finite_mapSet_iff φ.toEquiv.symm hK'V).mpr hK'f
  have hKc : K.ncard + 1 = h := by rw [Hypergraph.ncard_mapSet φ.toEquiv.symm hK'V, hK'c]
  have hind : ∀ z : V(H), edgeInd H' (K' ∪ {(φ.toEquiv z).1}) = edgeInd H (K ∪ {z.1}) := fun z ↦ by
    have hmap : Hypergraph.mapSet φ.toEquiv (K ∪ {z.1}) = K' ∪ {(φ.toEquiv z).1} := by
      rw [mapSet_union_singleton, Hypergraph.mapSet_mapSet_symm φ.toEquiv hK'V]
    rw [← hmap]
    exact edgeInd_eq_iff.mpr
      (φ.mapSet_mem_edgeSet_iff (Set.union_subset hKV (Set.singleton_subset_iff.mpr z.2)))
  rw [hind x, hind y, hxy.2.2 K hKsub hKf hKc]

/-- Every hypergraph isomorphism `φ : H.Iso H'` preserves `monomorphicEquiv h`. -/
theorem Iso.monomorphicEquiv_iff {h : ℕ} {H : Hypergraph α} {H' : Hypergraph β}
    (φ : H.Iso H') (x y : V(H)) :
    monomorphicEquiv h H' (φ.toEquiv x).1 (φ.toEquiv y).1 ↔ monomorphicEquiv h H x.1 y.1 :=
  ⟨fun h' ↦ by simpa only [Hypergraph.Iso.symm_toEquiv, Equiv.symm_apply_apply] using
      monomorphicEquiv_map φ.symm h', monomorphicEquiv_map φ⟩

/-- Every isomorphism `φ : H.Iso H'` maps `monomorphicComponent h H x.1` onto
`monomorphicComponent h H' (φ.toEquiv x).1`. -/
theorem Iso.mapSet_monomorphicComponent {h : ℕ} {H : Hypergraph α} {H' : Hypergraph β}
    (φ : H.Iso H') (x : V(H)) :
    Hypergraph.mapSet φ.toEquiv (monomorphicComponent h H x.1) =
      monomorphicComponent h H' (φ.toEquiv x).1 := by
  ext b; rw [Hypergraph.mem_mapSet_iff, mem_monomorphicComponent_iff]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ (Iso.monomorphicEquiv_iff φ x y).mpr
    (mem_monomorphicComponent_iff.mp hy), fun hb ↦ ?_⟩
  let y : V(H) := φ.toEquiv.symm ⟨b, hb.2.1⟩
  have hyb : (φ.toEquiv y).1 = b := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨b, hb.2.1⟩)
  exact ⟨y, mem_monomorphicComponent_iff.mpr ((Iso.monomorphicEquiv_iff φ x y).mp (hyb.symm ▸ hb)),
    hyb⟩

/-- Every isomorphism `φ : H.Iso H'` induces a bijection between `monomorphicComponents`. -/
theorem Iso.bijOn_mapSet_monomorphicComponents {H : Hypergraph α} {H' : Hypergraph β}
    (φ : H.Iso H') (h : ℕ) :
    Set.BijOn (Hypergraph.mapSet φ.toEquiv)
      (monomorphicComponents h H) (monomorphicComponents h H') := by
  refine ⟨fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (Iso.mapSet_monomorphicComponent φ ⟨x, hx⟩).symm ▸
      monomorphicComponent_mem_monomorphicComponents (φ.toEquiv ⟨x, hx⟩).2,
    fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_, fun _ ⟨y', hy', hEq⟩ ↦ ?_⟩
  · rw [← Hypergraph.mapSet_symm_mapSet φ.toEquiv
          (subset_vertexSet_of_mem_monomorphicComponents hC₁),
        ← Hypergraph.mapSet_symm_mapSet φ.toEquiv
          (subset_vertexSet_of_mem_monomorphicComponents hC₂), hEq]
  · let x : V(H) := φ.toEquiv.symm ⟨y', hy'⟩
    refine ⟨monomorphicComponent h H x.1, monomorphicComponent_mem_monomorphicComponents x.2, ?_⟩
    rw [hEq, Iso.mapSet_monomorphicComponent φ x]
    exact congrArg (monomorphicComponent h H')
      (congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y', hy'⟩))

end MonomorphicEquivalence

/-! ### 3. Fraïssé's theorem on infinite `F`-constant induced subhypergraphs -/

section FraisseTheorem

variable {α : Type*}

private lemma exists_infinite_mono_up_to {κ : Type*} [Finite κ] [Nonempty κ]
    (c : ∀ s : ℕ, {e : Finset α // e.card = s} → κ) {X₀ : Set α} (hX₀ : X₀.Infinite) :
    ∀ n : ℕ, ∃ X ⊆ X₀, X.Infinite ∧
      ∀ s < n, ∃ col : κ, ∀ S : Finset α, (S : Set α) ⊆ X →
        Finset.IsUniformMono s (c s) col S
  | 0 => ⟨X₀, Set.Subset.rfl, hX₀, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨X, hXX₀, hXinf, hm⟩ := exists_infinite_mono_up_to c hX₀ n
    obtain ⟨Y, col_n, hYX, hYinf, hm_n⟩ := Finset.exists_infinite_isUniformMono n hXinf (c n)
    refine ⟨Y, hYX.trans hXX₀, hYinf, fun s hs ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · obtain ⟨col_s, hm_s⟩ := hm s hlt
      exact ⟨col_s, fun S hSY ↦ hm_s S (hSY.trans hYX)⟩
    · exact ⟨col_n, hm_n⟩

/-- **Fraïssé's Theorem (`F ⊆ V'` form)**: for any `h : ℕ`, hypergraph `H` on an infinite vertex
set `V(H)`, and finite subset `F ⊆ V(H)`, there exists an infinite subset `V' ⊆ V(H)` containing
`F` such that `H.induce V'` is `F`-constant. -/
theorem exists_infinite_subset_isSetConstant_superset (h : ℕ) {H : Hypergraph α}
    (hV : V(H).Infinite) {F : Set α} (hFV : F ⊆ V(H)) (hF : F.Finite) :
    ∃ V' ⊆ V(H), V'.Infinite ∧ F ⊆ V' ∧ IsSetConstant h (H.induce V') F := by
  classical
  have hX₀ : (V(H) \ F).Infinite := hV.sdiff hF
  have : Finite ↥(𝒫 F) := hF.powerset.to_subtype
  let c : ∀ s : ℕ, {e : Finset α // e.card = s} → (↥(𝒫 F) → Bool) :=
    fun _ B F₀ ↦ decide (F₀.1 ∪ (B.1 : Set α) ∈ E(H))
  obtain ⟨X, hXsub, hXinf, hm⟩ := exists_infinite_mono_up_to c hX₀ (h + 1)
  let V' : Set α := F ∪ X
  have hV'sub : V' ⊆ V(H) := Set.union_subset hFV (hXsub.trans Set.sdiff_subset)
  refine ⟨V', hV'sub, hXinf.mono Set.subset_union_right, Set.subset_union_left, ?_⟩
  rw [isSetConstant_iff, induce_vertexSet_of_subset hV'sub]
  refine ⟨Set.subset_union_left, fun A hA A' hA' hinter ↦ ?_⟩
  have hAF_sub : A \ F ⊆ X := fun x ⟨hxA, hxF⟩ ↦ (hA.1 hxA).resolve_left hxF
  have hA'F_sub : A' \ F ⊆ X := fun x ⟨hxA', hxF⟩ ↦ (hA'.1 hxA').resolve_left hxF
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A F hA.2.1
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' F hA'.2.1
  have hs_le : (A \ F).ncard ≤ h := by rw [hA.2.2] at h1; omega
  have hs_eq' : (A' \ F).ncard = (A \ F).ncard := by
    rw [← hinter, hA'.2.2] at h2; rw [hA.2.2] at h1; omega
  have hAFfin : (A \ F).Finite := hA.2.1.sdiff
  have hA'Ffin : (A' \ F).Finite := hA'.2.1.sdiff
  let B : Finset α := hAFfin.toFinset
  let B' : Finset α := hA'Ffin.toFinset
  have hBcard : B.card = (A \ F).ncard := (Set.ncard_eq_toFinset_card _ hAFfin).symm
  have hB'card : B'.card = (A \ F).ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hA'Ffin, hs_eq']
  have hBX : (B : Set α) ⊆ X := by simpa [B] using hAF_sub
  have hB'X : (B' : Set α) ⊆ X := by simpa [B'] using hA'F_sub
  obtain ⟨col, hcol⟩ := hm (A \ F).ncard (Nat.lt_succ_of_le hs_le)
  have hmono := Finset.forall_subset_isUniformMono_iff.mp hcol
  have hcB := hmono B hBcard (Finset.mem_kSubsets.mpr ⟨hBX, hBcard⟩)
  have hcB' := hmono B' hB'card (Finset.mem_kSubsets.mpr ⟨hB'X, hB'card⟩)
  have heval : c (A \ F).ncard ⟨B, hBcard⟩ ⟨A ∩ F, Set.inter_subset_right⟩ =
      c (A \ F).ncard ⟨B', hB'card⟩ ⟨A ∩ F, Set.inter_subset_right⟩ := by rw [hcB, hcB']
  have hFB : (A ∩ F) ∪ (B : Set α) = A := by simp [B]
  have hFB' : (A ∩ F) ∪ (B' : Set α) = A' := by simp [B', hinter]
  have hiffE : A ∈ E(H) ↔ A' ∈ E(H) := by
    simpa only [c, hFB, hFB', decide_eq_decide] using heval
  exact edgeInd_eq_iff.mpr ⟨fun hAE ↦ ⟨hiffE.mp hAE.1, hA'.1⟩, fun hA'E ↦ ⟨hiffE.mpr hA'E.1, hA.1⟩⟩

/-- **Fraïssé's Theorem**: for any `h : ℕ`, hypergraph `H` on an infinite vertex set `V(H)`, and
finite set `F : Set α`, there exists an infinite subset `V' ⊆ V(H)` such that `H.induce V'` is
`(V' ∩ F)`-constant. -/
theorem exists_infinite_subset_isSetConstant (h : ℕ) {H : Hypergraph α}
    (hV : V(H).Infinite) {F : Set α} (hF : F.Finite) :
    ∃ V' ⊆ V(H), V'.Infinite ∧ IsSetConstant h (H.induce V') (V' ∩ F) := by
  obtain ⟨V', hV'sub, hV'inf, hFV', hc⟩ :=
    exists_infinite_subset_isSetConstant_superset h hV
      (Set.inter_subset_left : V(H) ∩ F ⊆ V(H)) (hF.inter_of_right V(H))
  have hinter : V' ∩ F = V(H) ∩ F := Set.ext fun x ↦
    ⟨fun ⟨hxV', hxF⟩ ↦ ⟨hV'sub hxV', hxF⟩, fun ⟨hxVH, hxF⟩ ↦ ⟨hFV' ⟨hxVH, hxF⟩, hxF⟩⟩
  exact ⟨V', hV'sub, hV'inf, hinter ▸ hc⟩

end FraisseTheorem

/-! ### 4. Reconstruction threshold `psi` and equality up to complementation -/

section ThresholdTheorem

variable {α : Type*}

/-- The reconstruction threshold `ψ(h) := h + 2 ^ ⌊log₂ h⌋` for `h`-uniform hypergraphs. -/
@[expose] def psi (h : ℕ) : ℕ := h + 2 ^ Nat.log 2 h

/-- Definitional unfolding of `psi`. -/
lemma psi_def (h : ℕ) : psi h = h + 2 ^ Nat.log 2 h := rfl

/-- Evaluation `psi 1 = 2`. -/
@[simp] theorem psi_one : psi 1 = 2 := by decide

/-- Evaluation `psi 2 = 4`. -/
@[simp] theorem psi_two : psi 2 = 4 := by decide

/-- Evaluation `psi 3 = 5`. -/
@[simp] theorem psi_three : psi 3 = 5 := by decide

/-- On a power of `2`, `psi (2 ^ ℓ) = 2 * 2 ^ ℓ`. -/
@[simp] theorem psi_two_pow (ℓ : ℕ) : psi (2 ^ ℓ) = 2 * 2 ^ ℓ := by
  rw [psi_def, Nat.log_pow (by decide : 1 < 2) ℓ, two_mul]

/-- On a power of `2`, `psi (2 ^ ℓ) + 2 ^ ℓ = 3 * 2 ^ ℓ`. -/
theorem psi_two_pow_add (ℓ : ℕ) : psi (2 ^ ℓ) + 2 ^ ℓ = 3 * 2 ^ ℓ := by rw [psi_two_pow]; ring

/-- Strictly positive step `h < psi h`. -/
theorem lt_psi (h : ℕ) : h < psi h := by
  rw [psi_def]
  have : 0 < 2 ^ Nat.log 2 h := by positivity
  omega

/-- Upper bound `psi h ≤ 2 * h` for `1 ≤ h`. -/
theorem psi_le_two_mul {h : ℕ} (hh : 1 ≤ h) : psi h ≤ 2 * h := by
  rw [psi_def]; have := Nat.pow_log_le_self 2 (by omega : h ≠ 0); omega

private lemma even_choose_psi {h : ℕ} (hh : 1 ≤ h) : Even ((psi h).choose h) := by
  rw [← Nat.not_odd_iff_even]; intro hodd
  have hle : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
  have hlt : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by decide) h
  have hdiv_h : h / 2 ^ Nat.log 2 h = 1 := by
    have h1 := Nat.div_pos hle (by positivity)
    have h2 : h / 2 ^ Nat.log 2 h < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hlt)
    omega
  have hbit_h : baseDigit 2 h (Nat.log 2 h) = 1 := by rw [baseDigit_def, hdiv_h]
  have hbit_k : baseDigit 2 (psi h) (Nat.log 2 h) = 0 := by
    rw [psi_def, baseDigit_def, Nat.add_div_right h (by positivity), hdiv_h]
  have himp := (odd_choose_iff_forall_bit_imp (lt_psi h).le).mp hodd (Nat.log 2 h) hbit_h
  omega

private lemma odd_choose_psi_sub {h L : ℕ} (hsL : 2 ^ Nat.log 2 h ≤ L) (hLh : L ≤ h) :
    Odd ((psi h - L).choose (h - L)) := by
  have hlt : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by decide) h
  have hm_lt : h - L < 2 ^ Nat.log 2 h := by rw [pow_succ] at hlt; omega
  have hpsi_sub : psi h - L = (h - L) + 2 ^ Nat.log 2 h := by rw [psi_def]; omega
  rw [hpsi_sub, odd_choose_iff_forall_bit_imp (Nat.le_add_right (h - L) _)]
  intro i hi
  have hi_lt : i < Nat.log 2 h := by
    by_contra! hti
    have := baseDigit_eq_zero_of_lt (hm_lt.trans_le (Nat.pow_le_pow_right (by omega) hti))
    omega
  have hpow : 2 ^ Nat.log 2 h = 2 ^ (Nat.log 2 h - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_lt.le]
  have hdiv : ((h - L) + 2 ^ Nat.log 2 h) / 2 ^ i =
      (h - L) / 2 ^ i + 2 ^ (Nat.log 2 h - i) := by
    rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
  obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (Nat.log 2 h - i) := dvd_pow_self 2 (by omega)
  rw [baseDigit_def, hdiv, hq, Nat.add_mul_mod_self_left, ← baseDigit_def, hi]

private lemma exists_mem_kSubsetsOn_of_le_encard {X : Set α} {m : ℕ}
    (hm : (m : ℕ∞) ≤ X.encard) : ∃ S, S ∈ kSubsetsOn X m := by
  by_cases hX : X.Infinite
  · obtain ⟨S, hSX, hSc⟩ := hX.exists_subset_card_eq m
    exact ⟨S, hSX, S.finite_toSet, by rw [Set.ncard_coe_finset, hSc]⟩
  · have hXf : X.Finite := Set.not_infinite.mp hX
    have hm' : m ≤ hXf.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card X hXf, Set.ncard]
      rw [hXf.encard_eq_coe] at hm
      exact ENat.natCast_le_natCast.mp hm
    obtain ⟨S, hSX, hSc⟩ := Finset.exists_subset_card_eq hm'
    exact ⟨S, (Finset.coe_subset.mpr hSX).trans (by simp), S.finite_toSet,
      by rw [Set.ncard_coe_finset, hSc]⟩

/-- **`F = ∅` Base Case**: any two `∅`-constant `h`-uniform hypergraphs on the same vertex set are
equal up to complementation, unconditionally on `V(H)` and `h`. -/
theorem isEqUpToCompl_of_isSetConstant_empty {h : ℕ} {H H' : Hypergraph α}
    (hV : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hF : IsSetConstant h H ∅) (hF' : IsSetConstant h H' ∅) :
    IsEqUpToCompl h H H' := by
  refine ⟨hV, ?_⟩
  by_cases hemp : (kSubsetsOn V(H) h).Nonempty
  · obtain ⟨A₀, hA₀⟩ := hemp
    have hcH : ∀ A ∈ kSubsetsOn V(H) h, edgeInd H A = edgeInd H A₀ := fun A hA ↦
      hF.2 A hA A₀ hA₀ (by simp)
    have hcH' : ∀ A ∈ kSubsetsOn V(H) h, edgeInd H' A = edgeInd H' A₀ := fun A hA ↦
      hF'.2 A (hV ▸ hA) A₀ (hV ▸ hA₀) (by simp)
    by_cases hEq₀ : edgeInd H A₀ = edgeInd H' A₀
    · exact Or.inl (ext_of_isUniform_edgeInd hV hH hH' fun A hA ↦ by
        rw [hcH A hA, hcH' A hA, hEq₀])
    · refine Or.inr (ext_of_isUniform_edgeInd hV hH (isUniform_ucompl h H') fun A hA ↦ ?_)
      rw [edgeInd_ucompl (hV ▸ hA), hcH A hA, hcH' A hA]
      have := edgeInd_le_one H A₀; have := edgeInd_le_one H' A₀; omega
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine Or.inl (ext_of_isUniform_edgeInd hV hH hH' fun A hA ↦ ?_)
    rw [hemp] at hA; exact absurd hA (Set.notMem_empty A)

private lemma eq_of_isSetConstant_disjoint {h : ℕ} (hh : 1 ≤ h) {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) {F : Set α}
    (hF : IsSetConstant h H F) (hF' : IsSetConstant h H' F)
    (hVF : (psi h - 1 : ℕ∞) ≤ (V(H) \ F).encard)
    (hhyp : IsKHypomorphicUpToCompl h (psi h) H H')
    (h0 : ∀ E ∈ kSubsetsOn (V(H) \ F) h, edgeInd H E = 0)
    (h0' : ∀ E ∈ kSubsetsOn (V(H) \ F) h, edgeInd H' E = 0) :
    H = H' := by
  have hV : V(H) = V(H') := hhyp.1
  suffices hind : ∀ ℓ : ℕ, ∀ A ∈ kSubsetsOn V(H) h, (A ∩ F).ncard ≤ ℓ →
      edgeInd H A = edgeInd H' A from
    ext_of_isUniform_edgeInd hV hH hH' fun A hA ↦
      hind h A hA ((Set.ncard_le_ncard (Set.inter_subset_left (t := F)) hA.2.1).trans_eq hA.2.2)
  intro ℓ
  induction ℓ with
  | zero =>
    intro A hA hcard0
    have hemp : A ∩ F = ∅ :=
      (Set.ncard_eq_zero (hA.2.1.inter_of_left F)).mp (Nat.le_zero.mp hcard0)
    have hAdiff : A ∈ kSubsetsOn (V(H) \ F) h :=
      ⟨fun x hx ↦ ⟨hA.1 hx, fun hxF ↦ Set.notMem_empty x (hemp ▸ ⟨hx, hxF⟩)⟩, hA.2⟩
    rw [h0 A hAdiff, h0' A hAdiff]
  | succ ℓ ih =>
    intro A hA hcardL
    rcases Nat.lt_or_eq_of_le hcardL with hlt | hEqL
    · exact ih A hA (Nat.lt_succ_iff.mp hlt)
    · by_contra hne_ind
      have hpsi_lt := lt_psi h
      have hs_pos : 1 ≤ 2 ^ Nat.log 2 h := Nat.one_le_pow _ 2 (by omega)
      have hLh : ℓ + 1 ≤ h := by
        have hle : (A ∩ F).ncard ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_left hA.2.1
        rw [hEqL, hA.2.2] at hle; exact hle
      have hAF_card : (A \ F).ncard = h - (ℓ + 1) := by
        have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A F hA.2.1
        rw [hEqL, hA.2.2] at h1; omega
      have hs_encard : ((2 ^ Nat.log 2 h : ℕ) : ℕ∞) ≤ (V(H) \ (F ∪ A)).encard := by
        have hunion : V(H) \ F = (V(H) \ (F ∪ A)) ∪ (A \ F) := Set.ext fun x ↦
          ⟨fun ⟨hxV, hxF⟩ ↦ (em (x ∈ A)).elim (fun hxA ↦ Or.inr ⟨hxA, hxF⟩)
              (fun hxA ↦ Or.inl ⟨hxV, fun h ↦ h.elim hxF hxA⟩),
            fun h ↦ h.elim (fun ⟨hxV, hFA⟩ ↦ ⟨hxV, fun hxF ↦ hFA (Or.inl hxF)⟩)
              (fun ⟨hxA, hxF⟩ ↦ ⟨hA.1 hxA, hxF⟩)⟩
        have hdisj : Disjoint (V(H) \ (F ∪ A)) (A \ F) :=
          Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Or.inr hx₂.1)
        have hAFfin : (A \ F).Finite := hA.2.1.sdiff
        have hAFenc : (A \ F).encard = ((h - (ℓ + 1) : ℕ) : ℕ∞) := by
          rw [hAFfin.encard_eq_coe, ← Set.ncard, hAF_card]
        have henc : (V(H) \ F).encard =
            (V(H) \ (F ∪ A)).encard + ((h - (ℓ + 1) : ℕ) : ℕ∞) := by
          rw [hunion, Set.encard_union_eq hdisj, hAFenc]
        have hpsi_coe : (psi h - 1 : ℕ∞) = (((h - 1) + 2 ^ Nat.log 2 h : ℕ) : ℕ∞) := by
          rw [← ENat.natCast_one, ← ENat.natCast_sub (psi h) 1]
          exact congrArg Nat.cast (by rw [psi_def]; omega)
        rw [henc, hpsi_coe] at hVF
        cases c : (V(H) \ (F ∪ A)).encard using ENat.recTopCoe with
        | top => exact le_top
        | coe n =>
          rw [c, ← ENat.natCast_add, ENat.natCast_le_natCast] at hVF
          exact ENat.natCast_le_natCast.mpr (by omega)
      obtain ⟨S, hS⟩ := exists_mem_kSubsetsOn_of_le_encard hs_encard
      let K : Set α := A ∪ S
      have hdisjAS : Disjoint A S :=
        Set.disjoint_left.mpr fun _ hxA hxS ↦ (hS.1 hxS).2 (Or.inr hxA)
      have hdisjSF : Disjoint S F :=
        Set.disjoint_left.mpr fun _ hxS hxF ↦ (hS.1 hxS).2 (Or.inl hxF)
      have hKV : K ⊆ V(H) := Set.union_subset hA.1 (hS.1.trans Set.sdiff_subset)
      have hKf : K.Finite := hA.2.1.union hS.2.1
      have hKc : K.ncard = psi h := by
        rw [Set.ncard_union_eq hdisjAS hA.2.1 hS.2.1, hA.2.2, hS.2.2, ← psi_def]
      have hKk : K ∈ kSubsetsOn V(H) (psi h) := ⟨hKV, hKf, hKc⟩
      let F₀ : Set α := A ∩ F
      have hF₀c : F₀.ncard = ℓ + 1 := hEqL
      have hF₀f : F₀.Finite := hA.2.1.inter_of_left F
      have hKF : K ∩ F = F₀ := by
        rw [Set.union_inter_distrib_right, hdisjSF.inter_eq, Set.union_empty]
      let C : Set α := K \ F₀
      have hCF : C ⊆ V(H) \ F := fun x ⟨hxK, hxF₀⟩ ↦
        ⟨hKV hxK, fun hxF ↦ hxF₀ (hKF ▸ ⟨hxK, hxF⟩)⟩
      have hCf : C.Finite := hKf.sdiff
      have hF₀subK : F₀ ⊆ K := Set.inter_subset_left.trans Set.subset_union_left
      have hCc : C.ncard = psi h - (ℓ + 1) := by
        have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard K F₀ hKf
        rw [Set.inter_eq_right.mpr hF₀subK, hF₀c, hKc] at h1
        exact Nat.eq_sub_of_add_eq' h1
      let H₀ : Hypergraph α := H.induce K; let H'₀ : Hypergraph α := H'.induce K
      have hVH₀ : V(H₀) = K := induce_vertexSet_of_subset hKV
      have hVH'₀ : V(H'₀) = K := induce_vertexSet_of_subset (hV ▸ hKV)
      let E_lt : Set (Set α) := {E ∈ E(H₀) | (E ∩ F).ncard < ℓ + 1}
      let M_eq : Set (Set α) := {E ∈ kSubsetsOn K h | E ∩ F = F₀}
      have hM_card : M_eq.ncard = (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) := by
        have hbij : M_eq = (fun I : Set α ↦ F₀ ∪ I) '' kSubsetsOn C (h - (ℓ + 1)) := by
          ext E; simp only [M_eq, Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨fun ⟨hEK, hEF₀⟩ ↦ ⟨E \ F₀,
            ⟨Set.sdiff_subset_sdiff_left hEK.1, hEK.2.1.sdiff, ?_⟩,
            Set.union_sdiff_cancel (hEF₀ ▸ Set.inter_subset_left)⟩, ?_⟩
          · have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard E F₀ hEK.2.1
            rw [Set.inter_eq_right.mpr (hEF₀ ▸ Set.inter_subset_left), hF₀c, hEK.2.2] at h1
            exact Nat.eq_sub_of_add_eq' h1
          · rintro ⟨I, ⟨hIC, hIf, hIc⟩, rfl⟩
            have hdFI : Disjoint F₀ I :=
              Set.disjoint_left.mpr fun _ hxF₀ hxI ↦ (hIC hxI).2 hxF₀
            have hdIF : Disjoint I F :=
              Set.disjoint_left.mpr fun _ hxI hxF ↦ (hCF (hIC hxI)).2 hxF
            refine ⟨⟨Set.union_subset hF₀subK (hIC.trans Set.sdiff_subset), hF₀f.union hIf,
              by rw [Set.ncard_union_eq hdFI hF₀f hIf, hF₀c, hIc]; omega⟩, ?_⟩
            rw [Set.union_inter_distrib_right, Set.inter_eq_left.mpr Set.inter_subset_right,
              hdIF.inter_eq, Set.union_empty]
        have hinj : Set.InjOn (fun I : Set α ↦ F₀ ∪ I) (kSubsetsOn C (h - (ℓ + 1))) := by
          intro I₁ hI₁ I₂ hI₂ hEqI; dsimp only at hEqI
          have hsdiff : ∀ {I : Set α}, I ⊆ C → (F₀ ∪ I) \ F₀ = I := fun hIC ↦
            Set.ext fun x ↦ ⟨fun ⟨hx, hxF₀⟩ ↦ hx.resolve_left hxF₀,
              fun hxI ↦ ⟨Or.inr hxI, (hIC hxI).2⟩⟩
          rw [← hsdiff hI₁.1, ← hsdiff hI₂.1, hEqI]
        rw [hbij, hinj.ncard_image, ncard_kSubsetsOn hCf (h - (ℓ + 1)), hCc]
      have hElt_eq : {E ∈ E(H'₀) | (E ∩ F).ncard < ℓ + 1} = E_lt := Set.ext fun E ↦
        ⟨fun ⟨⟨hEH', hEK⟩, hltE⟩ ↦ ⟨⟨(edgeInd_eq_iff.mp (ih E ⟨hEK.trans hKV, hH' E hEH'⟩
            (Nat.lt_succ_iff.mp hltE))).mpr hEH', hEK⟩, hltE⟩,
         fun ⟨⟨hEH, hEK⟩, hltE⟩ ↦ ⟨⟨(edgeInd_eq_iff.mp (ih E ⟨hEK.trans hKV, hH E hEH⟩
            (Nat.lt_succ_iff.mp hltE))).mp hEH, hEK⟩, hltE⟩⟩
      have hsplit_size : ∀ (G : Hypergraph α), G.IsUniform h → V(G) = V(H) →
          IsSetConstant h G F → {E ∈ E(G.induce K) | (E ∩ F).ncard < ℓ + 1} = E_lt →
          (G.induce K).size =
            E_lt.ncard + edgeInd G A * (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) := by
        intro G hGu hVG hGF hGlt
        let S_lt := {E ∈ E(G.induce K) | (E ∩ F).ncard < ℓ + 1}
        let S_eq := {E ∈ E(G.induce K) | E ∩ F = F₀}
        change S_lt = E_lt at hGlt
        have hGfin : E(G.induce K).Finite :=
          (finite_kSubsetsOn hKf h).subset fun E hE ↦ ⟨hE.2, hGu E hE.1⟩
        have hEq_part : E(G.induce K) = S_lt ∪ S_eq := by
          ext E; simp only [S_lt, S_eq, Set.mem_union, Set.mem_ofPred_eq]
          refine ⟨fun hE ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
          have hEF_sub : E ∩ F ⊆ F₀ := hKF ▸ Set.inter_subset_inter_left F hE.2
          have hle : (E ∩ F).ncard ≤ ℓ + 1 := (Set.ncard_le_ncard hEF_sub hF₀f).trans_eq hF₀c
          exact (Nat.lt_or_eq_of_le hle).elim (fun hltE ↦ Or.inl ⟨hE, hltE⟩) fun heqE ↦
            Or.inr ⟨hE, Set.eq_of_subset_of_ncard_le hEF_sub (by rw [hF₀c, heqE]) hF₀f⟩
        have hdisj_part : Disjoint S_lt S_eq := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          have hlt1 : (_ ∩ F).ncard < ℓ + 1 := h1.2
          have heq2 : _ ∩ F = F₀ := h2.2
          rw [heq2, hF₀c] at hlt1; exact lt_irrefl _ hlt1
        have hS_eq_fin : S_eq.Finite := hGfin.subset fun _ h2 ↦ h2.1
        rw [Hypergraph.size_def, hEq_part,
          Set.ncard_union_eq hdisj_part (hGfin.subset fun _ h1 ↦ h1.1) hS_eq_fin, hGlt]
        congr 1
        by_cases hGA : A ∈ E(G)
        · rw [edgeInd_of_mem hGA, one_mul, ← hM_card]; congr 1
          refine Set.ext fun E ↦ ⟨fun ⟨⟨hEG, hEK⟩, hEF₀⟩ ↦ ⟨⟨hEK, hGu E hEG⟩, hEF₀⟩,
            fun ⟨⟨hEK, hEfc⟩, hEF₀⟩ ↦ ⟨⟨?_, hEK⟩, hEF₀⟩⟩
          exact (edgeInd_eq_iff.mp (hGF.2 E ⟨hVG ▸ hEK.trans hKV, hEfc⟩ A (hVG ▸ hA) hEF₀)).mpr hGA
        · rw [edgeInd_of_notMem hGA, zero_mul]
          refine (Set.ncard_eq_zero hS_eq_fin).mpr
            (Set.eq_empty_iff_forall_notMem.mpr fun E ⟨⟨hEG, hEK⟩, hEF₀⟩ ↦ hGA ?_)
          exact (edgeInd_eq_iff.mp (hGF.2 E ⟨hVG ▸ hEK.trans hKV, hGu E hEG⟩ A
            (hVG ▸ hA) hEF₀)).mp hEG
      have hsizeH₀ : H₀.size =
          E_lt.ncard + edgeInd H A * (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) :=
        hsplit_size H hH rfl hF rfl
      have hsizeH'₀ : H'₀.size =
          E_lt.ncard + edgeInd H' A * (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) :=
        hsplit_size H' hH' hV.symm hF' hElt_eq
      have hpos_ch : 0 < (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) := Nat.choose_pos (by omega)
      have hleA := edgeInd_le_one H A; have hleA' := edgeInd_le_one H' A
      have hsum_ind : edgeInd H A + edgeInd H' A = 1 := by omega
      rcases hhyp.2 K hKk with hiso | hiso_compl
      · have heq_sz : H₀.size = H'₀.size := hiso.size_eq
        rw [hsizeH₀, hsizeH'₀] at heq_sz
        rcases Nat.eq_zero_or_pos (edgeInd H A) with h0A | h1A
        · have h1A' : edgeInd H' A = 1 := by omega
          rw [h0A, h1A', zero_mul, one_mul] at heq_sz; omega
        · have h1A_eq : edgeInd H A = 1 := by omega
          have h0A' : edgeInd H' A = 0 := by omega
          rw [h1A_eq, h0A', one_mul, zero_mul] at heq_sz; omega
      · by_cases hLs : ℓ + 1 < 2 ^ Nat.log 2 h
        · obtain ⟨φ⟩ := hiso_compl; let G'₀ := ucompl h H'₀
          have hKC_eq : K \ C = F₀ := Set.ext fun x ↦
            ⟨fun ⟨hxK, hxC⟩ ↦ Classical.not_not.mp fun hxF₀ ↦ hxC ⟨hxK, hxF₀⟩,
              fun hxF₀ ↦ ⟨hF₀subK hxF₀, fun hxC ↦ hxC.2 hxF₀⟩⟩
          have hCH₀ : IsConstantBlock h H₀ C := by
            rw [isConstantBlock_def, hVH₀, hKC_eq]; exact ⟨Set.sdiff_subset, hKF ▸ hF.induce K⟩
          have hCG'₀ : IsConstantBlock h G'₀ C := by
            rw [isConstantBlock_ucompl_iff, isConstantBlock_def, hVH'₀, hKC_eq]
            exact ⟨Set.sdiff_subset, hKF ▸ hF'.induce K⟩
          have hC_gt_F₀ : F₀.ncard < C.ncard := by rw [hF₀c, hCc, psi_def]; omega
          have hC_ge_h : h ≤ C.ncard := by rw [hCc, psi_def]; omega
          have hCne : C.Nonempty := (Set.ncard_pos hCf).mp (by omega)
          obtain ⟨D, hDmem, hCD⟩ := hCH₀.exists_mem_monomorphicComponents_superset hCne
          obtain ⟨D', hD'mem, hCD'⟩ := hCG'₀.exists_mem_monomorphicComponents_superset hCne
          have hDK : D ⊆ K := hVH₀ ▸ subset_vertexSet_of_mem_monomorphicComponents hDmem
          have hD_card : F₀.ncard < D.ncard :=
            hC_gt_F₀.trans_le (Set.ncard_le_ncard hCD (hKf.subset hDK))
          let D_img := Hypergraph.mapSet φ.toEquiv D
          have hD_img_mem : D_img ∈ monomorphicComponents h G'₀ :=
            (Iso.bijOn_mapSet_monomorphicComponents φ h).mapsTo hDmem
          have hD_img_card : D_img.ncard = D.ncard :=
            Hypergraph.ncard_mapSet φ.toEquiv (hVH₀.symm ▸ hDK)
          have hD_img_eq : D_img = D' := by
            by_contra hneD
            have hdisjD : Disjoint D_img D' :=
              (isSetPartition_monomorphicComponents h G'₀).2.2 hD_img_mem hD'mem hneD
            have hD_img_K : D_img ⊆ K := hVH'₀ ▸ (ucompl_vertexSet h H'₀ ▸
              subset_vertexSet_of_mem_monomorphicComponents hD_img_mem)
            have hD_img_F₀ : D_img ⊆ F₀ := fun x hx ↦ by
              by_contra hxF₀; exact hdisjD.le_compl_right hx (hCD' ⟨hD_img_K hx, hxF₀⟩)
            have := Set.ncard_le_ncard hD_img_F₀ hF₀f; omega
          obtain ⟨E_C, hE_C⟩ := exists_mem_kSubsetsOn_of_le_encard (X := C) (m := h)
            (by rw [hCf.encard_eq_coe, ← Set.ncard]; exact ENat.natCast_le_natCast.mpr hC_ge_h)
          have hE_C_VG'₀ : E_C ⊆ V(G'₀) := by
            rw [ucompl_vertexSet, hVH'₀]; exact hE_C.1.trans Set.sdiff_subset
          let E_pre := Hypergraph.mapSet φ.toEquiv.symm E_C
          have hE_pre_D : E_pre ⊆ D := by
            have h1 := mapSet_mono φ.toEquiv.symm (hD_img_eq ▸ hE_C.1.trans hCD')
            rwa [Hypergraph.mapSet_symm_mapSet φ.toEquiv (hVH₀.symm ▸ hDK)] at h1
          have hE_pre_k : E_pre ∈ kSubsetsOn D h :=
            ⟨hE_pre_D, ((mapSet_mem_kSubsetsOn_iff φ.toEquiv.symm hE_C_VG'₀).mpr
              ⟨hE_C_VG'₀, hE_C.2⟩).2⟩
          have hE_C_VF : E_C ∈ kSubsetsOn (V(H) \ F) h := ⟨hE_C.1.trans hCF, hE_C.2⟩
          have hE_C_notH₀ : E_C ∉ E(H₀) :=
            fun hm₀ ↦ edgeInd_eq_zero_iff.mp (h0 E_C hE_C_VF) hm₀.1
          have hE_pre_notH₀ : E_pre ∉ E(H₀) := fun hm_pre ↦ hE_C_notH₀ <|
            (edgeInd_eq_iff.mp ((isConstantBlock_of_mem_monomorphicComponents
              hDmem).edgeInd_eq_of_subset hE_pre_k ⟨hE_C.1.trans hCD, hE_C.2⟩)).mp hm_pre
          have hE_C_notG'₀ : E_C ∉ E(G'₀) := by
            rw [← Hypergraph.mapSet_mapSet_symm φ.toEquiv hE_C_VG'₀,
              φ.mapSet_mem_edgeSet_iff (Hypergraph.mapSet_subset_vertexSet φ.toEquiv.symm E_C)]
            exact hE_pre_notH₀
          exact hE_C_notG'₀ ⟨⟨hVH'₀ ▸ hE_C.1.trans Set.sdiff_subset, hE_C.2⟩,
            fun hm'₀ ↦ edgeInd_eq_zero_iff.mp (h0' E_C hE_C_VF) hm'₀.1⟩
        · have hsL : 2 ^ Nat.log 2 h ≤ ℓ + 1 := le_of_not_gt hLs
          have hVH'₀f : V(H'₀).Finite := hVH'₀ ▸ hKf
          have hsz_compl : H₀.size + H'₀.size = (psi h).choose h := by
            have h1 : H₀.size = (ucompl h H'₀).size := hiso_compl.size_eq
            have h2 := size_add_size_ucompl hVH'₀f (isUniform_induce hH' K)
            rw [hVH'₀, hKc] at h2; omega
          have hparity :
              2 * E_lt.ncard + (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) = (psi h).choose h := by
            rw [hsizeH₀, hsizeH'₀] at hsz_compl
            have hmul_sum : edgeInd H A * (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) +
                edgeInd H' A * (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) =
                (psi h - (ℓ + 1)).choose (h - (ℓ + 1)) := by rw [← add_mul, hsum_ind, one_mul]
            linarith
          obtain ⟨m₁, hm₁⟩ := even_choose_psi hh
          obtain ⟨m₂, hm₂⟩ := odd_choose_psi_sub hsL hLh
          omega

/-- **Almost-Constant Reconstruction Threshold (`psi h`)**: let `H, H'` be two `h`-uniform
hypergraphs that are `F`-constant for some `F ⊆ V(H)`, satisfy `F = ∅` or
`(psi h - 1 : ℕ∞) ≤ (V(H) \ F).encard`, and are `psi h`-hypomorphic up to complementation. Then
`H` and `H'` are equal up to complementation. -/
theorem isEqUpToCompl_of_isSetConstant {h : ℕ} {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) {F : Set α}
    (hF : IsSetConstant h H F) (hF' : IsSetConstant h H' F)
    (hVF : F = ∅ ∨ (psi h - 1 : ℕ∞) ≤ (V(H) \ F).encard)
    (hhyp : IsKHypomorphicUpToCompl h (psi h) H H') : IsEqUpToCompl h H H' := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact isEqUpToCompl_zero hhyp.1 hH hH'
  · rcases hVF with rfl | hVF_card
    · exact isEqUpToCompl_of_isSetConstant_empty hhyp.1 hH hH' hF hF'
    · have hV : V(H) = V(H') := hhyp.1
      have hh_le_psi : (h : ℕ∞) ≤ (psi h - 1 : ℕ∞) := by
        rw [← ENat.natCast_one, ← ENat.natCast_sub (psi h) 1, ENat.natCast_le_natCast, psi_def]
        have : 1 ≤ 2 ^ Nat.log 2 h := Nat.one_le_pow _ 2 (by omega)
        omega
      obtain ⟨E₀, hE₀⟩ := exists_mem_kSubsetsOn_of_le_encard (hh_le_psi.trans hVF_card)
      have hnorm : ∀ (G : Hypergraph α), G.IsUniform h → V(G) = V(H) → IsSetConstant h G F →
          ∃ G₁ : Hypergraph α, V(G₁) = V(H) ∧ G₁.IsUniform h ∧ IsSetConstant h G₁ F ∧
            IsEqUpToCompl h G G₁ ∧ ∀ E ∈ kSubsetsOn (V(H) \ F) h, edgeInd G₁ E = 0 := by
        intro G hGu hVG hGF
        have hconst : ∀ E ∈ kSubsetsOn (V(H) \ F) h, edgeInd G E = edgeInd G E₀ := fun E hE ↦ by
          have hinterE : ∀ {X : Set α}, X ⊆ V(H) \ F → X ∩ F = ∅ := fun hX ↦
            Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxX, hxF⟩ ↦ (hX hxX).2 hxF
          exact hGF.2 E (hVG ▸ ⟨hE.1.trans Set.sdiff_subset, hE.2⟩)
            E₀ (hVG ▸ ⟨hE₀.1.trans Set.sdiff_subset, hE₀.2⟩) (by rw [hinterE hE.1, hinterE hE₀.1])
        by_cases hG0 : edgeInd G E₀ = 0
        · exact ⟨G, hVG, hGu, hGF, IsEqUpToCompl.refl h G, fun E hE ↦ (hconst E hE).trans hG0⟩
        · have hG1 : edgeInd G E₀ = 1 := by have := edgeInd_le_one G E₀; omega
          refine ⟨ucompl h G, hVG, isUniform_ucompl h G, hGF.ucompl,
            ⟨rfl, Or.inr (ucompl_ucompl hGu).symm⟩, fun E hE ↦ ?_⟩
          rw [edgeInd_ucompl (hVG ▸ ⟨hE.1.trans Set.sdiff_subset, hE.2⟩), hconst E hE, hG1]
      obtain ⟨H₁, hVH₁, hH₁u, hH₁F, heqH, hH₁0⟩ := hnorm H hH rfl hF
      obtain ⟨H'₁, _, hH'₁u, hH'₁F, heqH', hH'₁0⟩ := hnorm H' hH' hV.symm hF'
      have hhyp₁ : IsKHypomorphicUpToCompl h (psi h) H₁ H'₁ :=
        ((IsKHypomorphicUpToCompl.of_isEqUpToCompl (psi h) (heqH.symm hH₁u)).trans hH'
          hhyp).trans hH'₁u (IsKHypomorphicUpToCompl.of_isEqUpToCompl (psi h) heqH')
      have hEq₁ : H₁ = H'₁ :=
        eq_of_isSetConstant_disjoint hh hH₁u hH'₁u hH₁F hH'₁F (hVH₁.symm ▸ hVF_card) hhyp₁
          (hVH₁.symm ▸ hH₁0) (hVH₁.symm ▸ hH'₁0)
      exact (heqH.trans hH'₁u (hEq₁ ▸ IsEqUpToCompl.refl h H₁)).trans hH' (heqH'.symm hH'₁u)

/-- Cardinality-bound specialization of `isEqUpToCompl_of_isSetConstant`. -/
theorem isEqUpToCompl_of_isSetConstant_of_le_encard {h : ℕ} {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) {F : Set α}
    (hF : IsSetConstant h H F) (hF' : IsSetConstant h H' F)
    (hVF : (psi h - 1 : ℕ∞) ≤ (V(H) \ F).encard)
    (hhyp : IsKHypomorphicUpToCompl h (psi h) H H') : IsEqUpToCompl h H H' :=
  isEqUpToCompl_of_isSetConstant hH hH' hF hF' (Or.inr hVF) hhyp

/-- Infinite-vertex specialization of `isEqUpToCompl_of_isSetConstant` for finite `F`. -/
theorem isEqUpToCompl_of_isSetConstant_of_infinite {h : ℕ} {H H' : Hypergraph α}
    (hV : V(H).Infinite) (hH : H.IsUniform h) (hH' : H'.IsUniform h) {F : Set α} (hFfin : F.Finite)
    (hF : IsSetConstant h H F) (hF' : IsSetConstant h H' F)
    (hhyp : IsKHypomorphicUpToCompl h (psi h) H H') : IsEqUpToCompl h H H' :=
  isEqUpToCompl_of_isSetConstant_of_le_encard hH hH' hF hF'
    (by rw [(hV.sdiff hFfin).encard_eq]; exact le_top) hhyp

/-! ### 5. Explicit `Fin 4` counterexample for `|V \ F| = h` -/

/-- First `2`-uniform hypergraph on `Fin 4` (`E = {{0, 2}, {0, 3}}`) for `F = {0, 1}`. -/
@[expose] def seuilCounterexampleH : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 2}, {0, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Second `2`-uniform hypergraph on `Fin 4` (`E = {{1, 2}, {1, 3}}`) for `F = {0, 1}`. -/
@[expose] def seuilCounterexampleH' : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{1, 2}, {1, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma seuilCounterexampleH_edgeSet : E(seuilCounterexampleH) = {{0, 2}, {0, 3}} := rfl
private lemma seuilCounterexampleH'_edgeSet : E(seuilCounterexampleH') = {{1, 2}, {1, 3}} := rfl

/-- `seuilCounterexampleH` is `2`-uniform. -/
theorem isUniform_seuilCounterexampleH : seuilCounterexampleH.IsUniform 2 := by
  rintro e (rfl | rfl) <;> exact ⟨(Set.finite_singleton _).insert _, Set.ncard_pair (by decide)⟩

/-- `seuilCounterexampleH'` is `2`-uniform. -/
theorem isUniform_seuilCounterexampleH' : seuilCounterexampleH'.IsUniform 2 := by
  rintro e (rfl | rfl) <;> exact ⟨(Set.finite_singleton _).insert _, Set.ncard_pair (by decide)⟩

/-- For `F = {0, 1} ⊆ V(seuilCounterexampleH)`, `|(V \ F)| = |{2, 3}| = 2`. -/
theorem ncard_sdiff_seuilCounterexample :
    (V(seuilCounterexampleH) \ ({0, 1} : Set (Fin 4))).ncard = 2 := by
  have hdiff : V(seuilCounterexampleH) \ ({0, 1} : Set (Fin 4)) = ({2, 3} : Set (Fin 4)) := by
    ext x; change x ∈ Set.univ ∧ ¬ (x = 0 ∨ x = 1) ↔ x = 2 ∨ x = 3; fin_cases x <;> decide
  rw [hdiff, Set.ncard_pair (by decide)]

private lemma pair_mem_star_iff {a b : Fin 4} (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    {A : Set (Fin 4)} (hA : A ∈ kSubsetsOn (Set.univ : Set (Fin 4)) 2) :
    (A = {a, 2} ∨ A = {a, 3}) ↔ A ∩ ({0, 1} : Set (Fin 4)) = {a} := by
  refine ⟨?_, fun hinter ↦ ?_⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (rfl | rfl) <;> {
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases x <;> decide }
  · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hA.2.2
    have ha : a ∈ ({u, v} : Set (Fin 4)) := ((congrArg (a ∈ ·) hinter).mpr rfl).1
    have hb_in : b ∈ ({0, 1} : Set (Fin 4)) := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hba : b ≠ a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hb : b ∉ ({u, v} : Set (Fin 4)) := fun hm ↦
      hba ((congrArg (b ∈ ·) hinter).mp ⟨hm, hb_in⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> fin_cases v <;>
      simp_all [Set.pair_comm]

/-- `seuilCounterexampleH` is `{0, 1}`-constant at arity `2`. -/
theorem isSetConstant_seuilCounterexampleH :
    IsSetConstant 2 seuilCounterexampleH ({0, 1} : Set (Fin 4)) := by
  refine ⟨Set.subset_univ _, fun A hA A' hA' hEq ↦ edgeInd_eq_iff.mpr ?_⟩
  rw [seuilCounterexampleH_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff,
    pair_mem_star_iff (Or.inl ⟨rfl, rfl⟩) hA, pair_mem_star_iff (Or.inl ⟨rfl, rfl⟩) hA', hEq]

/-- `seuilCounterexampleH'` is `{0, 1}`-constant at arity `2`. -/
theorem isSetConstant_seuilCounterexampleH' :
    IsSetConstant 2 seuilCounterexampleH' ({0, 1} : Set (Fin 4)) := by
  refine ⟨Set.subset_univ _, fun A hA A' hA' hEq ↦ edgeInd_eq_iff.mpr ?_⟩
  rw [seuilCounterexampleH'_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff,
    pair_mem_star_iff (Or.inr ⟨rfl, rfl⟩) hA, pair_mem_star_iff (Or.inr ⟨rfl, rfl⟩) hA', hEq]

/-- `seuilCounterexampleH` and `seuilCounterexampleH'` are `psi 2`-hypomorphic up to
complementation via `Equiv.swap 0 1`. -/
theorem isKHypomorphicUpToCompl_seuilCounterexample :
    IsKHypomorphicUpToCompl 2 (psi 2) seuilCounterexampleH seuilCounterexampleH' := by
  refine ⟨rfl, fun K hK ↦ ?_⟩
  have hKuniv : K = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ K)
    (by rw [psi_two] at hK; rw [hK.2.2, Set.ncard_univ, Nat.card_fin]) Set.finite_univ
  subst hKuniv
  have hind : ∀ G : Hypergraph (Fin 4), V(G) = Set.univ → G.induce Set.univ = G :=
    fun G hVG ↦ by ext x <;> simp [hVG]
  rw [hind seuilCounterexampleH rfl, hind seuilCounterexampleH' rfl]
  let sw : V(seuilCounterexampleH) ≃ V(seuilCounterexampleH') :=
    { toFun := fun x ↦ ⟨Equiv.swap 0 1 x.1, Set.mem_univ _⟩
      invFun := fun x ↦ ⟨Equiv.swap 0 1 x.1, Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self 0 1 x.1)
      right_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self 0 1 x.1) }
  have hmap_pair : ∀ a b : Fin 4,
      Hypergraph.mapSet sw ({a, b} : Set (Fin 4)) = {Equiv.swap 0 1 a, Equiv.swap 0 1 b} := by
    intro a b; ext w
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, sw,
      Equiv.coe_fn_mk]
    exact ⟨by rintro ⟨⟨x, _⟩, rfl | rfl, rfl⟩ <;> simp, fun h ↦
      h.elim (fun hw ↦ ⟨⟨a, trivial⟩, Or.inl rfl, hw.symm⟩)
        (fun hw ↦ ⟨⟨b, trivial⟩, Or.inr rfl, hw.symm⟩)⟩
  have h02 : Hypergraph.mapSet sw {0, 2} = {1, 2} :=
    (hmap_pair 0 2).trans (congrArg₂ insert (by decide) (congrArg singleton (by decide)))
  have h03 : Hypergraph.mapSet sw {0, 3} = {1, 3} :=
    (hmap_pair 0 3).trans (congrArg₂ insert (by decide) (congrArg singleton (by decide)))
  refine Or.inl ⟨{ toEquiv := sw, map_edgeSet' := ?_ }⟩
  rw [seuilCounterexampleH_edgeSet, seuilCounterexampleH'_edgeSet]
  ext e; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.elim (fun r ↦ Or.inl (h2.symm.trans (r ▸ h02)))
      (fun r ↦ Or.inr (h2.symm.trans (r ▸ h03))),
    fun h ↦ h.elim (fun r ↦ ⟨{0, 2}, Or.inl rfl, h02.trans r.symm⟩)
      (fun r ↦ ⟨{0, 3}, Or.inr rfl, h03.trans r.symm⟩)⟩

private lemma pair_ne_fin4 {a b c d : Fin 4} (hac : a ≠ c) (had : a ≠ d) :
    ({a, b} : Set (Fin 4)) ≠ {c, d} := fun hEq ↦
  (hEq ▸ Set.mem_insert a {b} : a ∈ ({c, d} : Set (Fin 4))).elim hac had

/-- `seuilCounterexampleH` and `seuilCounterexampleH'` are not equal up to complementation. -/
theorem not_isEqUpToCompl_seuilCounterexample :
    ¬ IsEqUpToCompl 2 seuilCounterexampleH seuilCounterexampleH' := by
  rintro ⟨_, hEq | hCompl⟩
  · have hmem : ({0, 2} : Set (Fin 4)) ∈ E(seuilCounterexampleH) := Set.mem_insert _ _
    rw [hEq, seuilCounterexampleH'_edgeSet] at hmem
    exact hmem.elim (pair_ne_fin4 (by decide) (by decide)) (pair_ne_fin4 (by decide) (by decide))
  · have hmem : ({2, 3} : Set (Fin 4)) ∈ E(ucompl 2 seuilCounterexampleH') := by
      rw [mem_ucompl_edgeSet_iff, seuilCounterexampleH'_edgeSet]
      refine ⟨⟨Set.subset_univ _, (Set.finite_singleton _).insert _,
        Set.ncard_pair (by decide)⟩, fun h ↦ ?_⟩
      exact h.elim (fun h1 ↦ pair_ne_fin4 (by decide) (by decide) h1.symm)
        (fun h2 ↦ pair_ne_fin4 (by decide) (by decide) h2.symm)
    rw [← hCompl, seuilCounterexampleH_edgeSet] at hmem
    exact hmem.elim (fun h1 ↦ pair_ne_fin4 (by decide) (by decide) h1.symm)
      (fun h2 ↦ pair_ne_fin4 (by decide) (by decide) h2.symm)

/-- Combined sharpness witness on `Fin 4` at `h = 2`: `seuilCounterexampleH` and
`seuilCounterexampleH'` are `2`-uniform on `Set.univ`, `{0, 1}`-constant with
`|(V \ {0, 1})| = 2 = h`, and `psi 2`-hypomorphic up to complementation, yet not equal up to
complementation. -/
theorem seuil_counterexample_card_sdiff_eq :
    seuilCounterexampleH.IsUniform 2 ∧ seuilCounterexampleH'.IsUniform 2 ∧
      (V(seuilCounterexampleH) \ ({0, 1} : Set (Fin 4))).ncard = 2 ∧
      IsSetConstant 2 seuilCounterexampleH ({0, 1} : Set (Fin 4)) ∧
      IsSetConstant 2 seuilCounterexampleH' ({0, 1} : Set (Fin 4)) ∧
      IsKHypomorphicUpToCompl 2 (psi 2) seuilCounterexampleH seuilCounterexampleH' ∧
      ¬ IsEqUpToCompl 2 seuilCounterexampleH seuilCounterexampleH' :=
  ⟨isUniform_seuilCounterexampleH, isUniform_seuilCounterexampleH',
    ncard_sdiff_seuilCounterexample, isSetConstant_seuilCounterexampleH,
    isSetConstant_seuilCounterexampleH', isKHypomorphicUpToCompl_seuilCounterexample,
    not_isEqUpToCompl_seuilCounterexample⟩

end ThresholdTheorem

end Papers.arxiv_1501_05181
