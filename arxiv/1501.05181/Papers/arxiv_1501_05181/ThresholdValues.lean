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

public import Papers.arxiv_1501_05181.CompactnessThreshold

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Papers.arxiv_1501_05181.IncidenceMatrices

/-!
# Exact Hypomorphy Thresholds, Section 4 Duality Construction, and Vertex-Threshold Bounds

This module formalizes Theorem 2, Problem 1, and Section 4 of Maurice Pouzet and Hamza Si Kaddour,
*Isomorphy up to complementation* (`arXiv:1501.05181v1`), under standard Lean axioms: `phi h :=
h + 2 ^ ⌊log₂ h⌋ - 1`, the Section 4 `F`-constant duality hypergraphs (`dualityHypergraphH`,
`dualityHypergraphH'`), the cyclic-shift orbit bipartition characterizing powers of `2`, the exact
formula `hypomorphyThreshold h = h + 2 ^ ⌊log₂ h⌋` (`1 ≤ h`), upper bounds on `vertexThreshold` at
`h = 2 ^ ℓ` and `h = 2 ^ ℓ + 1`, and exact values `v(1) = 2`, `v(2) = 6`, `v(3) = 9 > 8 = s(3) + 3`.

## Main declarations

- `Papers.«arxiv-1501.05181».phi`, `phi_add_one_eq_psi`, `phi_two_pow`: threshold predecessor
  `φ(h) = h + 2 ^ ⌊log₂ h⌋ - 1` and its relation to `ψ(h)`.
- `Papers.«arxiv-1501.05181».properNonemptySubsets`, `dualityHypergraphH`, `dualityHypergraphH'`,
  `isUniform_dualityHypergraphH`, `isUniform_dualityHypergraphH'`,
  `isSetConstant_dualityHypergraphH`, `isSetConstant_dualityHypergraphH'`,
  `not_isEqUpToCompl_dualityHypergraph`, `isKHypomorphicUpToCompl_dualityHypergraph`: Section 4
  `F`-constant duality hypergraphs, non-equality, and `k`-hypomorphy up to `h + |F| - 1`.
- `Papers.«arxiv-1501.05181».exists_partition_properNonemptySubsets_iff_exists_eq_two_pow`:
  permutation-swapped bipartition of `𝒫^*(F)` exists iff `|F|` is a power of `2`.
- `Papers.«arxiv-1501.05181».exists_infinite_not_isEqUpToCompl_isKHypomorphicUpToCompl_le_phi`,
  `not_exists_zero_not_isEqUpToCompl`: infinite `F`-constant witness up to `φ(h)` (`1 ≤ h`).
- `Papers.«arxiv-1501.05181».hypomorphyThreshold_eq_psi`, `hypomorphyThreshold_one`,
  `hypomorphyThreshold_two`, `hypomorphyThreshold_three`, `hypomorphyThreshold_two_pow`,
  `hypomorphyThreshold_two_pow_add_one`, `vertexThreshold_two_pow_le`, `vertexThreshold_one`,
  `vertexThreshold_one_ne_add`, `vertexThreshold_two`, `vertexThreshold_two_pow_add_one_le`,
  `vertexThreshold_three`, `not_vertexThreshold_three_le_add`: exact `s(h)` formula, `v(h)` bounds,
  exact evaluations `v(1) = 2`, `v(2) = 6`, `v(3) = 9`, and negative resolution of Problem 1.

## Source correspondence

Corresponds to `main.tex`, Sections 1 and 4 (lines 132–156, 523–607):
- `\label{thm-main2}` (Theorem 2, lines 141–147, 523–529) & lines 116, 132 (`s(2) = 4`, `v(2) = 6`):
  `hypomorphyThreshold_eq_psi`, `hypomorphyThreshold_two`, `vertexThreshold_two_pow_le`,
  `vertexThreshold_two`, `vertexThreshold_two_pow_add_one_le`.
- Problem 1 (lines 149–151): `vertexThreshold_one`, `vertexThreshold_one_ne_add`,
  `vertexThreshold_three`, `not_vertexThreshold_three_le_add`.
- Line 524 (`\varphi(h)`), `\label{thm2}` (Theorem 10, lines 531–532), `\label{claim:not equal}`
  (Claim 3, lines 545–551), `\label{claim:k-iso}` (Claim 4, lines 553–588), `\label{claim:power}`
  (Claim 5, lines 590–605): `phi`,
  `exists_infinite_not_isEqUpToCompl_isKHypomorphicUpToCompl_le_phi`,
  `not_isEqUpToCompl_dualityHypergraph`, `isKHypomorphicUpToCompl_dualityHypergraph`,
  `exists_partition_properNonemptySubsets_iff_exists_eq_two_pow`.

## Formalization notes

- `main.tex` (`arXiv:1501.05181v1`), Theorem 2(1) (line 143) and
  Theorem 10 (`\label{thm2}`, line 531): `s(h) = h + 2 ^ ⌊log₂ h⌋` and the existence of
  non-complementary infinite `h`-uniform hypergraphs `k`-hypomorphic up to complementation for all
  `k ≤ φ(h)` require `1 ≤ h`; at `h = 0`, `isEqUpToCompl_zero` yields
  `not_exists_zero_not_isEqUpToCompl`, `s(0) = 0`, and `v(0) = 0`. In Theorem 10 (line 535),
  `2 ≤ r ≤ h` covers `2 ≤ h`, while `h = 1` (`φ(1) = 1`) uses a singleton `F = {x₀}`.
- `main.tex` (`arXiv:1501.05181v1`), Theorem 2(2) (line 145),
  Problem 1 (line 150), and line 528: for `h = 2 ^ ℓ + 1` with `1 ≤ ℓ` (`s(h) = 2 ^ (ℓ + 1) + 1`),
  Proposition `\ref{thm:down-k-iso}` requires `|V| ≥ 2 ^ (ℓ + 2) + 1`, giving
  `v(2 ^ ℓ + 1) ≤ 2 ^ (ℓ + 2) + 1` (`vertexThreshold_two_pow_add_one_le`). At `ℓ = 1` (`h = 3`,
  `s(3) = 5`), `twoGraphCounterexampleH` and `twoGraphCounterexampleH'` witness `v(3) = 9 > 8 =
  s(3) + 3` (`vertexThreshold_three`, `not_vertexThreshold_three_le_add`), refuting `v(3) ≤ 8` in
  Theorem 2(2) and answering Problem 1 negatively (alongside `v(1) = 2 ≠ 3 = s(1) + 1`).
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### 1. Threshold Predecessor `phi` (`φ(h)`) -/

section Phi

/-- The lower-bound parameter `φ(h) := h + 2 ^ ⌊log₂ h⌋ - 1` (`ψ(h) - 1`). -/
def phi (h : ℕ) : ℕ := h + 2 ^ Nat.log 2 h - 1

/-- Definitional unfolding of `phi`. -/
lemma phi_def (h : ℕ) : phi h = h + 2 ^ Nat.log 2 h - 1 := by rfl

/-- Evaluation `phi 0 = 0`. -/
@[simp] theorem phi_zero : phi 0 = 0 := by decide

/-- Evaluation `phi 1 = 1`. -/
@[simp] theorem phi_one : phi 1 = 1 := by decide

/-- Evaluation `phi 2 = 3`. -/
@[simp] theorem phi_two : phi 2 = 3 := by decide

/-- Evaluation `phi 3 = 4`. -/
@[simp] theorem phi_three : phi 3 = 4 := by decide

/-- `phi h` equals `psi h - 1` for every `h : ℕ`. -/
theorem phi_eq_psi_sub_one (h : ℕ) : phi h = psi h - 1 := by rfl

/-- `phi h + 1 = psi h` for every `h : ℕ`. -/
theorem phi_add_one_eq_psi (h : ℕ) : phi h + 1 = psi h := by
  rw [phi_def, psi_def]; have := Nat.one_le_pow (Nat.log 2 h) 2 (by omega); omega

/-- On a power of `2`, `phi (2 ^ ℓ) = 2 * 2 ^ ℓ - 1`. -/
@[simp] theorem phi_two_pow (ℓ : ℕ) : phi (2 ^ ℓ) = 2 * 2 ^ ℓ - 1 := by
  rw [phi_eq_psi_sub_one, psi_two_pow]

end Phi

/-! ### 2. Section 4 Duality Hypergraphs and Claims on Non-Equality and `k`-Hypomorphy -/

section DualityConstruction

/-- The collection `𝒫^*(F) := 𝒫(F) \ {∅, F}` of nonempty proper subsets of `F : Set α`. -/
def properNonemptySubsets {α : Type*} (F : Set α) : Set (Set α) :=
  {X : Set α | X ⊆ F ∧ X ≠ ∅ ∧ X ≠ F}

/-- Definitional unfolding of `properNonemptySubsets`. -/
lemma properNonemptySubsets_def {α : Type*} (F : Set α) :
    properNonemptySubsets F = {X : Set α | X ⊆ F ∧ X ≠ ∅ ∧ X ≠ F} := by rfl

/-- Membership characterization for `properNonemptySubsets F`. -/
@[simp, grind =] theorem mem_properNonemptySubsets {α : Type*} {F X : Set α} :
    X ∈ properNonemptySubsets F ↔ X ⊆ F ∧ X ≠ ∅ ∧ X ≠ F := by rfl

/-- First `h`-uniform duality hypergraph `ℋ = (V, {A ∈ [V]^h | A ∩ F ∈ 𝒜})`. -/
def dualityHypergraphH {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) : Hypergraph α :=
  ⟨V, {A ∈ kSubsetsOn V h | A ∩ F ∈ 𝒜}, fun _ hA ↦ hA.1.1⟩

/-- Second `h`-uniform duality hypergraph `ℋ' = (V, {A ∈ [V]^h | A ∩ F ∈ 𝒜 ∨ F ⊆ A})`. -/
def dualityHypergraphH' {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) : Hypergraph α :=
  ⟨V, {A ∈ kSubsetsOn V h | A ∩ F ∈ 𝒜 ∨ F ⊆ A}, fun _ hA ↦ hA.1.1⟩

/-- Definitional unfolding of `dualityHypergraphH`. -/
lemma dualityHypergraphH_def {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    dualityHypergraphH h V F 𝒜 = ⟨V, {A ∈ kSubsetsOn V h | A ∩ F ∈ 𝒜}, fun _ hA ↦ hA.1.1⟩ := by rfl

/-- Definitional unfolding of `dualityHypergraphH'`. -/
lemma dualityHypergraphH'_def {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    dualityHypergraphH' h V F 𝒜 =
      ⟨V, {A ∈ kSubsetsOn V h | A ∩ F ∈ 𝒜 ∨ F ⊆ A}, fun _ hA ↦ hA.1.1⟩ := by rfl

/-- Vertex set of `dualityHypergraphH`. -/
@[simp] theorem dualityHypergraphH_vertexSet {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    V(dualityHypergraphH h V F 𝒜) = V := by rfl

/-- Vertex set of `dualityHypergraphH'`. -/
@[simp] theorem dualityHypergraphH'_vertexSet {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    V(dualityHypergraphH' h V F 𝒜) = V := by rfl

/-- Hyperedge membership in `dualityHypergraphH`. -/
@[simp, grind =] theorem mem_dualityHypergraphH_edgeSet_iff {α : Type*} {h : ℕ} {V F : Set α}
    {𝒜 : Set (Set α)} {A : Set α} :
    A ∈ E(dualityHypergraphH h V F 𝒜) ↔ A ∈ kSubsetsOn V h ∧ A ∩ F ∈ 𝒜 := by rfl

/-- Hyperedge membership in `dualityHypergraphH'`. -/
@[simp, grind =] theorem mem_dualityHypergraphH'_edgeSet_iff {α : Type*} {h : ℕ} {V F : Set α}
    {𝒜 : Set (Set α)} {A : Set α} :
    A ∈ E(dualityHypergraphH' h V F 𝒜) ↔ A ∈ kSubsetsOn V h ∧ (A ∩ F ∈ 𝒜 ∨ F ⊆ A) := by rfl

/-- `dualityHypergraphH h V F 𝒜` is `h`-uniform. -/
theorem isUniform_dualityHypergraphH {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    (dualityHypergraphH h V F 𝒜).IsUniform h := by exact fun _ hA ↦ hA.1.2

/-- `dualityHypergraphH' h V F 𝒜` is `h`-uniform. -/
theorem isUniform_dualityHypergraphH' {α : Type*} (h : ℕ) (V F : Set α) (𝒜 : Set (Set α)) :
    (dualityHypergraphH' h V F 𝒜).IsUniform h := by exact fun _ hA ↦ hA.1.2

/-- When `F ⊆ V`, `dualityHypergraphH h V F 𝒜` is `F`-constant. -/
theorem isSetConstant_dualityHypergraphH {α : Type*} (h : ℕ) {V F : Set α} (hFV : F ⊆ V)
    (𝒜 : Set (Set α)) : IsSetConstant h (dualityHypergraphH h V F 𝒜) F := by
  refine isSetConstant_iff.mpr ⟨hFV, fun A hA A' hA' hEq ↦ ?_⟩
  rw [dualityHypergraphH_vertexSet] at hA hA'
  have hiff : A ∈ E(dualityHypergraphH h V F 𝒜) ↔ A' ∈ E(dualityHypergraphH h V F 𝒜) := by
    simp [hA, hA', hEq]
  by_cases h1 : A ∈ E(dualityHypergraphH h V F 𝒜)
  · rw [edgeInd_of_mem h1, edgeInd_of_mem (hiff.mp h1)]
  · rw [edgeInd_of_notMem h1, edgeInd_of_notMem (mt hiff.mpr h1)]

/-- When `F ⊆ V`, `dualityHypergraphH' h V F 𝒜` is `F`-constant. -/
theorem isSetConstant_dualityHypergraphH' {α : Type*} (h : ℕ) {V F : Set α} (hFV : F ⊆ V)
    (𝒜 : Set (Set α)) : IsSetConstant h (dualityHypergraphH' h V F 𝒜) F := by
  refine isSetConstant_iff.mpr ⟨hFV, fun A hA A' hA' hEq ↦ ?_⟩
  rw [dualityHypergraphH'_vertexSet] at hA hA'
  have hsub : (F ⊆ A) ↔ (F ⊆ A') := by rw [← Set.inter_eq_right, ← Set.inter_eq_right, hEq]
  have hiff : A ∈ E(dualityHypergraphH' h V F 𝒜) ↔ A' ∈ E(dualityHypergraphH' h V F 𝒜) := by
    simp [hA, hA', hEq, hsub]
  by_cases h1 : A ∈ E(dualityHypergraphH' h V F 𝒜)
  · rw [edgeInd_of_mem h1, edgeInd_of_mem (hiff.mp h1)]
  · rw [edgeInd_of_notMem h1, edgeInd_of_notMem (mt hiff.mpr h1)]

private lemma exists_kSubset_of_le_encard {α : Type*} {U : Set α} {m : ℕ}
    (hm : (m : ℕ∞) ≤ U.encard) : ∃ S : Set α, S ∈ kSubsetsOn U m := by
  rcases U.finite_or_infinite with hfin | hinf
  · rw [← hfin.cast_ncard_eq, Nat.cast_le, Set.ncard_eq_toFinset_card _ hfin] at hm
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hm
    exact ⟨(s : Set α), fun x hx ↦ hfin.mem_toFinset.mp (hs hx), s.finite_toSet,
      by rw [Set.ncard_coe_finset, hcard]⟩
  · obtain ⟨S, hSU, hSfin, hSc⟩ := hinf.exists_subset_ncard_eq m; exact ⟨S, hSU, hSfin, hSc⟩

/-- **Non-Equality up to Complementation of Duality Hypergraphs**: when `F ⊆ V` is finite with
`1 ≤ F.ncard ≤ h`, `(h : ℕ∞) ≤ (V \ F).encard`, and `𝒜 ⊆ properNonemptySubsets F`, the hypergraphs
`dualityHypergraphH h V F 𝒜` and `dualityHypergraphH' h V F 𝒜` satisfy `ℋ ≠ ℋ'`,
`ℋ ≠ ucompl h ℋ'`, and `¬ IsEqUpToCompl h ℋ ℋ'`. -/
theorem not_isEqUpToCompl_dualityHypergraph {α : Type*} {h : ℕ} {V F : Set α} {𝒜 : Set (Set α)}
    (hFV : F ⊆ V) (hFfin : F.Finite) (hFpos : 1 ≤ F.ncard) (hFh : F.ncard ≤ h)
    (hVF : (h : ℕ∞) ≤ (V \ F).encard) (h𝒜 : 𝒜 ⊆ properNonemptySubsets F) :
    dualityHypergraphH h V F 𝒜 ≠ dualityHypergraphH' h V F 𝒜 ∧
      dualityHypergraphH h V F 𝒜 ≠ ucompl h (dualityHypergraphH' h V F 𝒜) ∧
        ¬ IsEqUpToCompl h (dualityHypergraphH h V F 𝒜) (dualityHypergraphH' h V F 𝒜) := by
  have hne1 : dualityHypergraphH h V F 𝒜 ≠ dualityHypergraphH' h V F 𝒜 := by
    obtain ⟨S, hS⟩ := exists_kSubset_of_le_encard (m := h - F.ncard)
      ((Nat.cast_le.mpr (Nat.sub_le h F.ncard)).trans hVF)
    have hdisj : Disjoint F S := Set.disjoint_left.mpr fun _ hxF hxS ↦ (hS.1 hxS).2 hxF
    have hA₁k : F ∪ S ∈ kSubsetsOn V h :=
      ⟨Set.union_subset hFV (hS.1.trans Set.sdiff_subset), hFfin.union hS.2.1,
        by rw [Set.ncard_union_eq hdisj hFfin hS.2.1, hS.2.2]; omega⟩
    have hA₁H' : F ∪ S ∈ E(dualityHypergraphH' h V F 𝒜) := ⟨hA₁k, Or.inr Set.subset_union_left⟩
    have hA₁H : F ∪ S ∉ E(dualityHypergraphH h V F 𝒜) := fun ⟨_, hmem⟩ ↦ by
      rw [Set.union_inter_distrib_right, Set.inter_self, hdisj.symm.inter_eq,
        Set.union_empty] at hmem; exact (h𝒜 hmem).2.2 rfl
    exact fun hEq ↦ hA₁H (hEq ▸ hA₁H')
  have hne2 : dualityHypergraphH h V F 𝒜 ≠ ucompl h (dualityHypergraphH' h V F 𝒜) := by
    obtain ⟨A₂, hA₂⟩ := exists_kSubset_of_le_encard hVF
    have hA₂k : A₂ ∈ kSubsetsOn V h := ⟨hA₂.1.trans Set.sdiff_subset, hA₂.2⟩
    have hinter : A₂ ∩ F = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxA₂, hxF⟩ ↦ (hA₂.1 hxA₂).2 hxF
    have hFne : F ≠ ∅ := (Set.ncard_pos hFfin).mp hFpos |>.ne_empty
    have hA₂H : A₂ ∉ E(dualityHypergraphH h V F 𝒜) := fun ⟨_, hmem⟩ ↦ (h𝒜 (hinter ▸ hmem)).2.1 rfl
    have hA₂H' : A₂ ∉ E(dualityHypergraphH' h V F 𝒜) := fun ⟨_, h⟩ ↦
      h.elim (fun hmem ↦ (h𝒜 (hinter ▸ hmem)).2.1 rfl)
        (fun hFA₂ ↦ hFne (Set.inter_eq_right.mpr hFA₂ ▸ hinter))
    exact fun hEq ↦ hA₂H (hEq ▸ mem_ucompl_edgeSet_iff.mpr ⟨hA₂k, hA₂H'⟩)
  exact ⟨hne1, hne2, fun ⟨_, hEq⟩ ↦ hEq.elim hne1 hne2⟩

/-- Infinite-vertex specialization of `not_isEqUpToCompl_dualityHypergraph`. -/
theorem not_isEqUpToCompl_dualityHypergraph_of_infinite {α : Type*} {h : ℕ} {V F : Set α}
    {𝒜 : Set (Set α)} (hV : V.Infinite) (hFV : F ⊆ V) (hFfin : F.Finite)
    (hFpos : 1 ≤ F.ncard) (hFh : F.ncard ≤ h) (h𝒜 : 𝒜 ⊆ properNonemptySubsets F) :
    dualityHypergraphH h V F 𝒜 ≠ dualityHypergraphH' h V F 𝒜 ∧
      dualityHypergraphH h V F 𝒜 ≠ ucompl h (dualityHypergraphH' h V F 𝒜) ∧
        ¬ IsEqUpToCompl h (dualityHypergraphH h V F 𝒜) (dualityHypergraphH' h V F 𝒜) :=
  not_isEqUpToCompl_dualityHypergraph hFV hFfin hFpos hFh
    (by rw [(hV.sdiff hFfin).encard_eq]; exact le_top) h𝒜

private def permuteSubset {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) (X : Set α) : Set α :=
  Subtype.val '' (φ '' (Subtype.val ⁻¹' X))

private lemma coe_mem_permuteSubset_iff {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) {X : Set α}
    (u : ↥F) : u.1 ∈ permuteSubset φ X ↔ (φ.symm u).1 ∈ X := by
  simp only [permuteSubset, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, ⟨a, haX, rfl⟩, hvu⟩ ↦ by rw [← Subtype.ext hvu, φ.symm_apply_apply]; exact haX,
    fun h ↦ ⟨u, ⟨φ.symm u, h, φ.apply_symm_apply u⟩, rfl⟩⟩

private lemma permuteSubset_symm_permuteSubset {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) {X : Set α}
    (hX : X ⊆ F) : permuteSubset φ.symm (permuteSubset φ X) = X := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦
    (coe_mem_permuteSubset_iff φ.symm ⟨x, hX hx⟩).mpr
      ((coe_mem_permuteSubset_iff φ _).mpr (by simpa using hx)))
  have h1 := (coe_mem_permuteSubset_iff φ.symm ⟨x, Subtype.coe_image_subset F _ hx⟩).mp hx
  rwa [Equiv.symm_symm, coe_mem_permuteSubset_iff, φ.symm_apply_apply] at h1

private lemma permuteSubset_ncard {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) {X : Set α}
    (hX : X ⊆ F) : (permuteSubset φ X).ncard = X.ncard := by
  rw [permuteSubset, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ φ.injective,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr hX]

private lemma permuteSubset_empty {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) :
    permuteSubset φ ∅ = ∅ := by simp [permuteSubset]

private lemma permuteSubset_self {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F) : permuteSubset φ F = F :=
  Set.Subset.antisymm (Subtype.coe_image_subset F _) fun x hx ↦
    (coe_mem_permuteSubset_iff φ ⟨x, hx⟩).mpr (φ.symm ⟨x, hx⟩).2

private lemma permuteSubset_mem_properNonemptySubsets {α : Type*} {F : Set α} (φ : ↥F ≃ ↥F)
    {X : Set α} (hX : X ∈ properNonemptySubsets F) :
    permuteSubset φ X ∈ properNonemptySubsets F :=
  ⟨Subtype.coe_image_subset F _,
    fun h0 ↦ hX.2.1 (by rw [← permuteSubset_symm_permuteSubset φ hX.1, h0, permuteSubset_empty]),
    fun hF ↦ hX.2.2 (by rw [← permuteSubset_symm_permuteSubset φ hX.1, hF, permuteSubset_self])⟩

private noncomputable def extendPermToSuperset {α : Type*} {F K : Set α} (hFK : F ⊆ K)
    (φ : ↥F ≃ ↥F) : ↥K ≃ ↥K := by
  classical exact
    { toFun := fun x ↦ if hx : x.1 ∈ F then ⟨(φ ⟨x.1, hx⟩).1, hFK (φ ⟨x.1, hx⟩).2⟩ else x
      invFun := fun x ↦ if hx : x.1 ∈ F then ⟨(φ.symm ⟨x.1, hx⟩).1, hFK (φ.symm ⟨x.1, hx⟩).2⟩ else x
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; by_cases hx : x.1 ∈ F
        · simp only [hx, (φ ⟨x.1, hx⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hx, ↓reduceDIte]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; by_cases hx : x.1 ∈ F
        · simp only [hx, (φ.symm ⟨x.1, hx⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [hx, ↓reduceDIte] }

/-- **`k`-Hypomorphy up to Complementation of Duality Hypergraphs**: if `V` is infinite, `F ⊆ V` is
finite with `2 ≤ F.ncard ≤ h`, `𝒜 ⊆ properNonemptySubsets F`, and `φ : ↥F ≃ ↥F` swaps `𝒜` with
`properNonemptySubsets F \ 𝒜` on `properNonemptySubsets F`, then `dualityHypergraphH h V F 𝒜` and
`dualityHypergraphH' h V F 𝒜` are `k`-hypomorphic up to complementation for every
`k ≤ h + F.ncard - 1`. -/
theorem isKHypomorphicUpToCompl_dualityHypergraph {α : Type*} {h k : ℕ} {V F : Set α}
    {𝒜 : Set (Set α)} {φ : ↥F ≃ ↥F} (hV : V.Infinite) (_hFV : F ⊆ V) (hFfin : F.Finite)
    (_hF2 : 2 ≤ F.ncard) (_hFh : F.ncard ≤ h) (h𝒜 : 𝒜 ⊆ properNonemptySubsets F)
    (hdual : ∀ X ∈ properNonemptySubsets F,
      X ∈ 𝒜 ↔ Subtype.val '' (φ '' (Subtype.val ⁻¹' X)) ∈ properNonemptySubsets F \ 𝒜)
    (hk : k ≤ h + F.ncard - 1) :
    IsKHypomorphicUpToCompl h k (dualityHypergraphH h V F 𝒜) (dualityHypergraphH' h V F 𝒜) := by
  let H := dualityHypergraphH h V F 𝒜; let H' := dualityHypergraphH' h V F 𝒜
  refine IsKHypomorphicUpToCompl.mono_of_infinite hV (isUniform_dualityHypergraphH h V F 𝒜)
    (isUniform_dualityHypergraphH' h V F 𝒜) hk ⟨rfl, fun K hK ↦ ?_⟩
  by_cases hFK : F ⊆ K
  · classical
    have hVK : V(H.induce K) = K := induce_vertexSet_of_subset hK.1
    have hVK' : V(ucompl h (H'.induce K)) = K :=
      (ucompl_vertexSet h (H'.induce K)).trans (induce_vertexSet_of_subset hK.1)
    let ψK : ↥K ≃ ↥K := extendPermToSuperset hFK φ
    let eV : V(H.induce K) ≃ V(ucompl h (H'.induce K)) :=
      (Set.equivOfEq hVK).trans (ψK.trans (Set.equivOfEq hVK'.symm))
    have hmap_mem : ∀ {A : Set α} {y : α},
        y ∈ Hypergraph.mapSet eV A ↔ ∃ x : ↥K, x.1 ∈ A ∧ (ψK x).1 = y := fun {A y} ↦
      (Hypergraph.mem_mapSet_iff eV).trans ⟨fun ⟨x, hxA, hy⟩ ↦ ⟨Set.equivOfEq hVK x, hxA, hy⟩,
        fun ⟨x, hxA, hy⟩ ↦ ⟨Set.equivOfEq hVK.symm x, hxA, hy⟩⟩
    have hψ_mem_F : ∀ x : ↥K, (ψK x).1 ∈ F ↔ x.1 ∈ F := fun x ↦ by
      dsimp only [ψK, extendPermToSuperset]; simp only [Equiv.coe_fn_mk]
      by_cases hx : x.1 ∈ F
      · simp only [hx, ↓reduceDIte]; exact iff_of_true (φ ⟨x.1, hx⟩).2 trivial
      · simp only [hx, ↓reduceDIte]
    have hmap_inter : ∀ {A : Set α}, A ⊆ K →
        Hypergraph.mapSet eV A ∩ F = permuteSubset φ (A ∩ F) := fun {A} _ ↦ Set.ext fun y ↦ by
      simp only [Set.mem_inter_iff, hmap_mem, permuteSubset, Set.mem_image, Set.mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hxA, rfl⟩, hyF⟩; have hxF : x.1 ∈ F := (hψ_mem_F x).mp hyF
        refine ⟨φ ⟨x.1, hxF⟩, ⟨⟨x.1, hxF⟩, ⟨hxA, hxF⟩, rfl⟩, ?_⟩
        dsimp only [ψK, extendPermToSuperset]; simp only [Equiv.coe_fn_mk, hxF, ↓reduceDIte]
      · rintro ⟨_, ⟨a, ⟨haA, -⟩, rfl⟩, rfl⟩; refine ⟨⟨⟨a.1, hFK a.2⟩, haA, ?_⟩, (φ a).2⟩
        dsimp only [ψK, extendPermToSuperset]
        simp only [Equiv.coe_fn_mk, a.2, ↓reduceDIte, Subtype.coe_eta]
    have hF_sub_iff : ∀ {A : Set α}, A ⊆ K → (F ⊆ Hypergraph.mapSet eV A ↔ F ⊆ A) :=
      fun {A} _ ↦ ⟨fun hsub z hzF ↦ by
          obtain ⟨x, hxA, hxz⟩ := hmap_mem.mp (hsub (φ ⟨z, hzF⟩).2)
          have hxF : x.1 ∈ F := (hψ_mem_F x).mp (hxz ▸ (φ ⟨z, hzF⟩).2)
          have hφeq : (φ ⟨x.1, hxF⟩).1 = (φ ⟨z, hzF⟩).1 := by
            dsimp only [ψK, extendPermToSuperset] at hxz
            simp only [Equiv.coe_fn_mk, hxF, ↓reduceDIte] at hxz; exact hxz
          have hxeq : x.1 = z := congrArg Subtype.val (φ.injective (Subtype.ext hφeq))
          exact hxeq ▸ hxA,
        fun hsub z hzF ↦ hmap_mem.mpr ⟨⟨(φ.symm ⟨z, hzF⟩).1, hFK (φ.symm ⟨z, hzF⟩).2⟩,
          hsub (φ.symm ⟨z, hzF⟩).2, by
            dsimp only [ψK, extendPermToSuperset]; simp only [Equiv.coe_fn_mk,
              (φ.symm ⟨z, hzF⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩⟩
    refine Or.inr ⟨{ toEquiv := eV, map_edgeSet' := Set.ext fun B ↦ ?_ }⟩
    simp only [Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨A, hAE, rfl⟩
      rw [Hypergraph.mem_induce_edgeSet_iff, mem_dualityHypergraphH_edgeSet_iff] at hAE
      have hAK : A ∈ kSubsetsOn K h := ⟨hAE.2, hAE.1.1.2⟩
      have hAF_prop : A ∩ F ∈ properNonemptySubsets F := h𝒜 hAE.1.2
      have hmap_k : Hypergraph.mapSet eV A ∈ kSubsetsOn V(H'.induce K) h := by
        have hm := (mapSet_mem_kSubsetsOn_iff eV (hVK.symm ▸ hAE.2)).mpr (hVK.symm ▸ hAK)
        rwa [ucompl_vertexSet] at hm
      rw [mem_ucompl_edgeSet_iff]; refine ⟨hmap_k, ?_⟩
      rw [Hypergraph.mem_induce_edgeSet_iff, mem_dualityHypergraphH'_edgeSet_iff]
      rintro ⟨⟨_, hmem | hFsub⟩, -⟩
      · rw [hmap_inter hAE.2] at hmem; exact ((hdual (A ∩ F) hAF_prop).mp hAE.1.2).2 hmem
      · exact hAF_prop.2.2 (Set.inter_eq_right.mpr ((hF_sub_iff hAE.2).mp hFsub))
    · intro hBC; rw [mem_ucompl_edgeSet_iff] at hBC
      have hBK : B ∈ kSubsetsOn K h := (induce_vertexSet_of_subset (H := H') hK.1) ▸ hBC.1
      let A : Set α := Hypergraph.mapSet eV.symm B
      have hAB : Hypergraph.mapSet eV A = B := Hypergraph.mapSet_mapSet_symm eV (hVK'.symm ▸ hBK.1)
      have hAK : A ∈ kSubsetsOn K h :=
        hVK ▸ (mapSet_mem_kSubsetsOn_iff eV.symm (hVK'.symm ▸ hBK.1)).mpr (hVK'.symm ▸ hBK)
      have hnot_B : ¬ (B ∩ F ∈ 𝒜 ∨ F ⊆ B) := fun hor ↦
        hBC.2 ⟨⟨⟨hBK.1.trans hK.1, hBK.2⟩, hor⟩, hBK.1⟩
      push Not at hnot_B
      have hnotFA : ¬ F ⊆ A := fun hFA ↦ hnot_B.2 (hAB ▸ (hF_sub_iff hAK.1).mpr hFA)
      have hAF_ne : A ∩ F ≠ ∅ := fun h0 ↦ by
        have hdisj : Disjoint A F := Set.disjoint_iff_inter_eq_empty.mpr h0
        have hle := Set.ncard_le_ncard (Set.union_subset hAK.1 hFK) hK.2.1
        rw [Set.ncard_union_eq hdisj hAK.2.1 hFfin, hAK.2.2, hK.2.2] at hle; omega
      have hAF_prop : A ∩ F ∈ properNonemptySubsets F :=
        ⟨Set.inter_subset_right, hAF_ne, fun hEq ↦ hnotFA (hEq ▸ Set.inter_subset_left)⟩
      have hBF_not : permuteSubset φ (A ∩ F) ∉ 𝒜 := by
        rw [← hmap_inter hAK.1, hAB]; exact hnot_B.1
      have hAF_in : A ∩ F ∈ 𝒜 :=
        (hdual (A ∩ F) hAF_prop).mpr ⟨permuteSubset_mem_properNonemptySubsets φ hAF_prop, hBF_not⟩
      exact ⟨A, ⟨⟨⟨hAK.1.trans hK.1, hAK.2⟩, hAF_in⟩, hAK.1⟩, hAB⟩
  · have hEqInd : H.induce K = H'.induce K := Hypergraph.ext rfl (Set.ext fun A ↦ by
      simp only [Hypergraph.mem_induce_edgeSet_iff, H, H', mem_dualityHypergraphH_edgeSet_iff,
        mem_dualityHypergraphH'_edgeSet_iff]
      exact ⟨fun ⟨⟨hAV, hAF⟩, hAK⟩ ↦ ⟨⟨hAV, Or.inl hAF⟩, hAK⟩,
        fun ⟨⟨hAV, hor⟩, hAK⟩ ↦ ⟨⟨hAV, hor.resolve_right fun hFA ↦ hFK (hFA.trans hAK)⟩, hAK⟩⟩)
    rw [hEqInd]; exact IsIsoUpToCompl.refl h _

end DualityConstruction

/-! ### 3. Cyclic-Shift Bipartition of `𝒫^*(F)` and Power-of-Two Characterization -/

section PowerOfTwoPartition

private abbrev ProperFinsetZMod (r : ℕ) [NeZero r] : Type :=
  {Y : Finset (ZMod r) // Y.Nonempty ∧ Y ≠ Finset.univ}

private def shiftProperFinset {r : ℕ} [NeZero r] (Y : ProperFinsetZMod r) :
    ProperFinsetZMod r :=
  ⟨Y.1.map (Equiv.addRight (1 : ZMod r)).toEmbedding, Finset.map_nonempty.mpr Y.2.1,
    fun huniv ↦ Y.2.2 <| Finset.eq_univ_of_card Y.1 <| by
      have hc := congrArg Finset.card huniv; rwa [Finset.card_map, Finset.card_univ] at hc⟩

private lemma shiftProperFinset_injective {r : ℕ} [NeZero r] :
    Function.Injective (shiftProperFinset (r := r)) := fun _ _ hEq ↦
  Subtype.ext <| Finset.ext fun x ↦ by
    simpa [shiftProperFinset, Equiv.addRight] using
      congrArg (fun Z : ProperFinsetZMod r ↦ x + 1 ∈ Z.1) hEq

private lemma mem_iterate_shiftProperFinset {r : ℕ} [NeZero r] (Y : ProperFinsetZMod r) :
    ∀ (m : ℕ) (x : ZMod r), x + (m : ZMod r) ∈ ((shiftProperFinset^[m]) Y).1 ↔ x ∈ Y.1
  | 0, x => by simp
  | m + 1, x => by
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, ← add_assoc]
    change x + (m : ZMod r) + 1 ∈
      Finset.map (Equiv.addRight (1 : ZMod r)).toEmbedding ((shiftProperFinset^[m]) Y).1 ↔ x ∈ Y.1
    rw [Finset.mem_map_equiv]
    simpa [Equiv.addRight] using mem_iterate_shiftProperFinset Y m x

private lemma isPeriodicPt_shiftProperFinset {r : ℕ} [NeZero r] (Y : ProperFinsetZMod r) :
    Function.IsPeriodicPt shiftProperFinset r Y :=
  Subtype.ext <| Finset.ext fun x ↦ by
    have h := mem_iterate_shiftProperFinset Y r x; rwa [ZMod.natCast_self, add_zero] at h

private lemma shiftProperFinset_ne_self {r : ℕ} [NeZero r] (Y : ProperFinsetZMod r) :
    shiftProperFinset Y ≠ Y := fun hfix ↦ by
  obtain ⟨x₀, hx₀⟩ := Y.2.1
  have hall_nat : ∀ n : ℕ, x₀ + (n : ZMod r) ∈ Y.1 := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      have hstep := mem_iterate_shiftProperFinset Y 1 (x₀ + (n : ZMod r))
      rw [Function.iterate_one, hfix] at hstep; simpa [Nat.cast_add, add_assoc] using hstep.mpr ih
  refine Y.2.2 (Finset.eq_univ_iff_forall.mpr fun z ↦ ?_)
  have h := hall_nat (z - x₀).val; rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

private lemma even_minimalPeriod_shiftProperFinset {r t : ℕ} [NeZero r] (_ht : 1 ≤ t)
    (hr : r = 2 ^ t) (Y : ProperFinsetZMod r) :
    Even (Function.minimalPeriod shiftProperFinset Y) := by
  have hdvd : Function.minimalPeriod shiftProperFinset Y ∣ 2 ^ t :=
    hr ▸ (isPeriodicPt_shiftProperFinset Y).minimalPeriod_dvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have h1 := Function.isPeriodicPt_minimalPeriod shiftProperFinset Y
    rw [hj, pow_zero] at h1; exact False.elim (shiftProperFinset_ne_self Y h1)
  · exact even_iff_two_dvd.mpr (hj ▸ dvd_pow_self 2 (by omega : j ≠ 0))

private def shiftOrbitSetoid (r : ℕ) [NeZero r] : Setoid (ProperFinsetZMod r) where
  r Y₁ Y₂ := ∃ m : ℕ, (shiftProperFinset^[m]) Y₁ = Y₂
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := fun {Y₁ _} ⟨m, hm⟩ ↦ by
        let d := Function.minimalPeriod shiftProperFinset Y₁
        have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mk_mem_periodicPts (NeZero.pos r) (isPeriodicPt_shiftProperFinset Y₁))
        refine ⟨d * (m + 1) - m, ?_⟩
        rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith : m ≤ d * (m + 1))]
        exact ((Function.isPeriodicPt_minimalPeriod shiftProperFinset Y₁).mul_const (m + 1)).eq
      trans := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨m₂ + m₁, by rw [Function.iterate_add_apply, hm₁, hm₂]⟩ }

private lemma exists_bipartition_properFinsetZMod {r t : ℕ} [NeZero r] (ht : 1 ≤ t)
    (hr : r = 2 ^ t) : ∃ B : Set (ProperFinsetZMod r),
      ∀ Y : ProperFinsetZMod r, Y ∈ B ↔ shiftProperFinset Y ∉ B := by
  classical
  let S := shiftOrbitSetoid r
  let rep : ProperFinsetZMod r → ProperFinsetZMod r := fun Y ↦ Quotient.out (Quotient.mk S Y)
  have hrep_shift : ∀ Y, rep (shiftProperFinset Y) = rep Y := fun Y ↦
    congrArg Quotient.out (@Quotient.sound _ S _ _ ⟨1, rfl⟩).symm
  have hex : ∀ Y, ∃ m : ℕ, (shiftProperFinset^[m]) (rep Y) = Y := fun Y ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk S Y))
  let idx : ProperFinsetZMod r → ℕ := fun Y ↦ Nat.find (hex Y)
  have hidx_spec : ∀ Y, (shiftProperFinset^[idx Y]) (rep Y) = Y := fun Y ↦ Nat.find_spec (hex Y)
  refine ⟨{Y | Even (idx Y)}, fun Y ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  let R := rep Y; let d := Function.minimalPeriod shiftProperFinset R
  have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mk_mem_periodicPts (NeZero.pos r) (isPeriodicPt_shiftProperFinset R))
  have hd_even : Even d := even_minimalPeriod_shiftProperFinset ht hr R
  have hper_d : Function.IsPeriodicPt shiftProperFinset d R :=
    Function.isPeriodicPt_minimalPeriod shiftProperFinset R
  have hi_lt : idx Y < d := by
    by_contra! hle; have h1 : (shiftProperFinset^[idx Y]) R = Y := hidx_spec Y
    rw [← Nat.mod_add_div (idx Y) d, Function.iterate_add_apply,
      (hper_d.mul_const (idx Y / d)).eq] at h1
    exact Nat.find_min (hex Y) ((Nat.mod_lt _ hd_pos).trans_le hle) h1
  have hstep_eq : (shiftProperFinset^[idx Y + 1]) (rep (shiftProperFinset Y)) =
      shiftProperFinset Y := by rw [hrep_shift Y, Function.iterate_succ_apply', hidx_spec Y]
  by_cases hlt : idx Y + 1 < d
  · have hidx_succ : idx (shiftProperFinset Y) = idx Y + 1 := by
      refine le_antisymm (Nat.find_min' (hex (shiftProperFinset Y)) hstep_eq) ?_
      by_contra! hjlt; let j := idx (shiftProperFinset Y)
      have hj_eq : (shiftProperFinset^[j]) R = (shiftProperFinset^[idx Y + 1]) R := by
        have hj1 := hidx_spec (shiftProperFinset Y); rw [hrep_shift Y] at hj1
        rw [hj1, Function.iterate_succ_apply', hidx_spec Y]
      rw [show idx Y + 1 = j + (idx Y + 1 - j) by omega, Function.iterate_add_apply] at hj_eq
      have hper : Function.IsPeriodicPt shiftProperFinset (idx Y + 1 - j) R :=
        (shiftProperFinset_injective.iterate j hj_eq).symm
      have := hper.minimalPeriod_le (by omega); omega
    rw [hidx_succ, Nat.even_add_one, not_not]
  · have hi_eq : idx Y + 1 = d := by omega
    have h0_eq : (shiftProperFinset^[0]) (rep (shiftProperFinset Y)) = shiftProperFinset Y := by
      rw [Function.iterate_zero_apply, hrep_shift Y]; change R = shiftProperFinset Y
      rw [← hper_d.eq, ← hi_eq, Function.iterate_succ_apply', hidx_spec Y]
    have hidx0 : idx (shiftProperFinset Y) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (hex (shiftProperFinset Y)) h0_eq)
    obtain ⟨m, hm⟩ := hd_even; rw [hidx0]
    exact iff_of_false (Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩) (not_not.mpr ⟨0, rfl⟩)

private noncomputable def toProperFinsetZMod {α : Type*} {F : Set α} {r : ℕ} [NeZero r]
    (hFfin : F.Finite) (e : ↥F ≃ ZMod r) (X : Set α) (hX : X ∈ properNonemptySubsets F) :
    ProperFinsetZMod r :=
  let hp : (Subtype.val ⁻¹' X : Set ↥F).Finite :=
    (hFfin.subset hX.1).preimage Subtype.val_injective.injOn
  ⟨hp.toFinset.map e.toEmbedding, by
    obtain ⟨x, hxX⟩ := Set.nonempty_iff_ne_empty.mpr hX.2.1
    exact ⟨e ⟨x, hX.1 hxX⟩, Finset.mem_map.mpr ⟨⟨x, hX.1 hxX⟩, hp.mem_toFinset.mpr hxX, rfl⟩⟩,
    fun huniv ↦ hX.2.2 <| Set.Subset.antisymm hX.1 fun y hyF ↦ by
      have hmem : e ⟨y, hyF⟩ ∈ hp.toFinset.map e.toEmbedding := huniv ▸ Finset.mem_univ _
      simpa [hp.mem_toFinset] using (Finset.mem_map_equiv.mp hmem)⟩

private lemma mem_toProperFinsetZMod {α : Type*} {F : Set α} {r : ℕ} [NeZero r] (hFfin : F.Finite)
    (e : ↥F ≃ ZMod r) {X : Set α} (hX : X ∈ properNonemptySubsets F) (z : ZMod r) :
    z ∈ (toProperFinsetZMod hFfin e X hX).1 ↔ (e.symm z).1 ∈ X := by
  simp [toProperFinsetZMod, Finset.mem_map_equiv]

/-- **Power-of-Two Characterization via Permutation-Swapped Bipartitions**: for a finite set
`F : Set α` with `2 ≤ F.ncard`, there exist a bipartition `𝒜 ∪ 𝒜' = properNonemptySubsets F`
(`Disjoint 𝒜 𝒜'`) and a permutation `φ : ↥F ≃ ↥F` satisfying
`X ∈ 𝒜 ↔ Subtype.val '' (φ '' (Subtype.val ⁻¹' X)) ∈ 𝒜'` for all `X ∈ properNonemptySubsets F` if
and only if `F.ncard` is a power of `2`. -/
theorem exists_partition_properNonemptySubsets_iff_exists_eq_two_pow {α : Type*} {F : Set α}
    (hFfin : F.Finite) (hF2 : 2 ≤ F.ncard) :
    (∃ (𝒜 𝒜' : Set (Set α)) (φ : ↥F ≃ ↥F),
      𝒜 ∪ 𝒜' = properNonemptySubsets F ∧ Disjoint 𝒜 𝒜' ∧
        ∀ X ∈ properNonemptySubsets F,
          (X ∈ 𝒜 ↔ Subtype.val '' (φ '' (Subtype.val ⁻¹' X)) ∈ 𝒜')) ↔
      ∃ t : ℕ, F.ncard = 2 ^ t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒜, 𝒜', φ, hunion, hdisj, hiff⟩
    refine (exists_eq_two_pow_iff_forall_even_choose hF2).mpr fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hsub_prop : kSubsetsOn F m ⊆ properNonemptySubsets F := fun X ⟨hXF, _, hXm⟩ ↦
      ⟨hXF, fun h0 ↦ by rw [h0, Set.ncard_empty] at hXm; omega, fun hF ↦ by rw [hF] at hXm; omega⟩
    let S₁ : Set (Set α) := kSubsetsOn F m ∩ 𝒜; let S₂ : Set (Set α) := kSubsetsOn F m ∩ 𝒜'
    have hS_union : S₁ ∪ S₂ = kSubsetsOn F m := by
      rw [← Set.inter_union_distrib_left, hunion, Set.inter_eq_left.mpr hsub_prop]
    have hS_disj : Disjoint S₁ S₂ := hdisj.mono Set.inter_subset_right Set.inter_subset_right
    have hbij : Set.BijOn (permuteSubset φ) S₁ S₂ := by
      refine ⟨fun X ⟨hXk, hX𝒜⟩ ↦ ⟨⟨Subtype.coe_image_subset F _,
          ((hXk.2.1.preimage Subtype.val_injective.injOn).image φ).image Subtype.val,
          (permuteSubset_ncard φ hXk.1).trans hXk.2.2⟩, (hiff X (hsub_prop hXk)).mp hX𝒜⟩,
        fun X₁ ⟨hX₁, _⟩ X₂ ⟨hX₂, _⟩ hEq ↦ by
          rw [← permuteSubset_symm_permuteSubset φ hX₁.1,
            ← permuteSubset_symm_permuteSubset φ hX₂.1, hEq], fun Y ⟨hYk, hY𝒜'⟩ ↦ ?_⟩
      let X := permuteSubset φ.symm Y
      have hXk : X ∈ kSubsetsOn F m :=
        ⟨Subtype.coe_image_subset F _,
          ((hYk.2.1.preimage Subtype.val_injective.injOn).image φ.symm).image Subtype.val,
          (permuteSubset_ncard φ.symm hYk.1).trans hYk.2.2⟩
      have hXY : permuteSubset φ X = Y := permuteSubset_symm_permuteSubset φ.symm hYk.1
      have hXY' : Subtype.val '' (φ '' (Subtype.val ⁻¹' X)) = Y := hXY
      exact ⟨X, ⟨hXk, (hiff X (hsub_prop hXk)).mpr (hXY'.symm ▸ hY𝒜')⟩, hXY⟩
    have hcard_eq : S₁.ncard = S₂.ncard := hbij.ncard_eq
    have hchoose : F.ncard.choose m = S₁.ncard + S₂.ncard := by
      rw [← ncard_kSubsetsOn hFfin m, ← hS_union, Set.ncard_union_eq hS_disj
        ((finite_kSubsetsOn hFfin m).subset Set.inter_subset_left)
        ((finite_kSubsetsOn hFfin m).subset Set.inter_subset_left)]
    exact ⟨S₁.ncard, by omega⟩
  · rintro ⟨t, ht_eq⟩
    have ht1 : 1 ≤ t := by cases t with | zero => rw [pow_zero] at ht_eq; omega | succ t => omega
    let r := 2 ^ t; have : NeZero r := ⟨by positivity⟩; have : Fintype ↥F := hFfin.fintype
    have hcardF : Fintype.card ↥F = Fintype.card (ZMod r) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ht_eq, ZMod.card]
    let e : ↥F ≃ ZMod r := Fintype.equivOfCardEq hcardF
    let φ : ↥F ≃ ↥F := e.trans ((Equiv.addRight (1 : ZMod r)).trans e.symm)
    obtain ⟨B, hB⟩ := exists_bipartition_properFinsetZMod ht1 (rfl : r = 2 ^ t)
    have htoProper_perm : ∀ (X : Set α) (hX : X ∈ properNonemptySubsets F),
        toProperFinsetZMod hFfin e (permuteSubset φ X)
            (permuteSubset_mem_properNonemptySubsets φ hX) =
          shiftProperFinset (toProperFinsetZMod hFfin e X hX) := fun X hX ↦
      Subtype.ext <| Finset.ext fun z ↦ by
        rw [mem_toProperFinsetZMod, coe_mem_permuteSubset_iff]
        change (φ.symm (e.symm z)).1 ∈ X ↔ z ∈ Finset.map (Equiv.addRight (1 : ZMod r)).toEmbedding
          (toProperFinsetZMod hFfin e X hX).1
        rw [Finset.mem_map_equiv, mem_toProperFinsetZMod,
          show φ.symm (e.symm z) = e.symm ((Equiv.addRight (1 : ZMod r)).symm z) by simp [φ]]
    let 𝒜 : Set (Set α) :=
      {X : Set α | ∃ hX : X ∈ properNonemptySubsets F, toProperFinsetZMod hFfin e X hX ∈ B}
    have h𝒜_sub : 𝒜 ⊆ properNonemptySubsets F := fun _ ⟨hX, _⟩ ↦ hX
    refine ⟨𝒜, properNonemptySubsets F \ 𝒜, φ, Set.union_sdiff_cancel h𝒜_sub,
      disjoint_sdiff_self_right, fun X hX ↦ ?_⟩
    have hφX : permuteSubset φ X ∈ properNonemptySubsets F :=
      permuteSubset_mem_properNonemptySubsets φ hX
    change (∃ hX' : X ∈ properNonemptySubsets F, toProperFinsetZMod hFfin e X hX' ∈ B) ↔
      permuteSubset φ X ∈ properNonemptySubsets F ∧
        ¬ ∃ hφX' : permuteSubset φ X ∈ properNonemptySubsets F,
          toProperFinsetZMod hFfin e (permuteSubset φ X) hφX' ∈ B
    simpa [hX, hφX, htoProper_perm X hX] using hB (toProperFinsetZMod hFfin e X hX)

end PowerOfTwoPartition

/-! ### 4. Sharp Lower-Bound Theorem up to `φ(h)` and Exact Threshold Evaluations -/

section MainThresholdResults

/-- At `h = 0`, no two `0`-uniform hypergraphs on the same vertex set can fail to be equal up to
complementation. -/
theorem not_exists_zero_not_isEqUpToCompl {α : Type*} :
    ¬ ∃ H H' : Hypergraph α,
      V(H) = V(H') ∧ H.IsUniform 0 ∧ H'.IsUniform 0 ∧ ¬ IsEqUpToCompl 0 H H' :=
  fun ⟨_, _, hV, hH, hH', hne⟩ ↦ hne (isEqUpToCompl_zero hV hH hH')

/-- **Infinite `F`-Constant Lower-Bound Theorem up to `φ(h)`**: for any infinite type `α` and
`1 ≤ h`, there exist two `h`-uniform hypergraphs `H, H' : Hypergraph α` on `Set.univ` and a finite
subset `F : Set α` with `F.ncard ≤ h` such that `H` and `H'` are `F`-constant, not equal up to
complementation, yet `k`-hypomorphic up to complementation for every `k ≤ phi h`. -/
theorem exists_infinite_not_isEqUpToCompl_isKHypomorphicUpToCompl_le_phi
    {α : Type*} [Infinite α] {h : ℕ} (hh : 1 ≤ h) :
    ∃ (H H' : Hypergraph α) (F : Set α),
      V(H) = Set.univ ∧ V(H') = Set.univ ∧ H.IsUniform h ∧ H'.IsUniform h ∧
        F.Finite ∧ F.ncard ≤ h ∧ IsSetConstant h H F ∧ IsSetConstant h H' F ∧
        ¬ IsEqUpToCompl h H H' ∧ ∀ k ≤ phi h, IsKHypomorphicUpToCompl h k H H' := by
  have huniv_inf : (Set.univ : Set α).Infinite := Set.infinite_univ
  rcases eq_or_lt_of_le hh with rfl | hh2
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
    let F : Set α := {x₀}; let H := dualityHypergraphH 1 (Set.univ : Set α) F ∅
    let H' := dualityHypergraphH' 1 (Set.univ : Set α) F ∅
    have hFfin : F.Finite := Set.finite_singleton x₀
    have hFc : F.ncard = 1 := Set.ncard_singleton x₀
    have hne := (not_isEqUpToCompl_dualityHypergraph_of_infinite huniv_inf (Set.subset_univ F)
      hFfin hFc.ge hFc.le (Set.empty_subset _)).2.2
    refine ⟨H, H', F, rfl, rfl, isUniform_dualityHypergraphH 1 _ _ _,
      isUniform_dualityHypergraphH' 1 _ _ _, hFfin, hFc.le,
      isSetConstant_dualityHypergraphH 1 (Set.subset_univ F) ∅,
      isSetConstant_dualityHypergraphH' 1 (Set.subset_univ F) ∅, hne, fun k hk ↦ ?_⟩
    rw [phi_one] at hk
    refine IsKHypomorphicUpToCompl.mono_of_infinite huniv_inf
      (isUniform_dualityHypergraphH 1 _ _ _) (isUniform_dualityHypergraphH' 1 _ _ _) hk
      ⟨rfl, fun K hK ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp hK.2.2
    by_cases hzx : z = x₀
    · subst hzx
      have hCompl : H.induce {z} = ucompl 1 (H'.induce {z}) := by
        refine ext_of_isUniform_edgeInd (by simp [H, H'])
          (isUniform_induce (isUniform_dualityHypergraphH 1 _ _ _) _)
          (isUniform_ucompl 1 _) fun E hE ↦ ?_
        have hVH : V(H.induce {z}) = {z} := induce_vertexSet_of_subset (Set.subset_univ {z})
        have hVH' : V(H'.induce {z}) = {z} := induce_vertexSet_of_subset (Set.subset_univ {z})
        rw [hVH] at hE
        have hEz : E = {z} := Set.eq_of_subset_of_ncard_le hE.1
          (by rw [Set.ncard_singleton, hE.2.2]) (Set.finite_singleton z)
        subst hEz
        rw [edgeInd_ucompl (by rwa [hVH']), edgeInd_of_notMem (by simp [H]),
          edgeInd_of_mem (by simp [H', F, Set.finite_singleton, Set.ncard_singleton])]
      exact Or.inr (hCompl ▸ IsIso.refl _)
    · have hEqInd : H.induce {z} = H'.induce {z} := Hypergraph.ext rfl (Set.ext fun E ↦ by
        simp only [Hypergraph.mem_induce_edgeSet_iff, H, H', mem_dualityHypergraphH_edgeSet_iff,
          mem_dualityHypergraphH'_edgeSet_iff, Set.mem_empty_iff_false, false_or, and_false,
          false_and, false_iff, not_and]
        exact fun ⟨_, hFE⟩ hEz ↦ hzx (Set.singleton_subset_iff.mp (hFE.trans hEz)).symm)
      rw [hEqInd]; exact IsIsoUpToCompl.refl 1 _
  · let ℓ := Nat.log 2 h; let r := 2 ^ ℓ
    have hℓ1 : 1 ≤ ℓ := Nat.le_log_of_pow_le (by omega) hh2
    have hr2 : 2 ≤ r := Nat.le_self_pow (by omega : ℓ ≠ 0) 2
    have hrh : r ≤ h := Nat.pow_log_le_self 2 (by omega)
    obtain ⟨F, hFV, hFfin, hFcard⟩ := huniv_inf.exists_subset_ncard_eq r
    obtain ⟨𝒜, 𝒜', φ, hunion, hdisj, hiff⟩ :=
      (exists_partition_properNonemptySubsets_iff_exists_eq_two_pow hFfin (by omega)).mpr
        ⟨ℓ, hFcard⟩
    have h𝒜_sub : 𝒜 ⊆ properNonemptySubsets F := hunion ▸ Set.subset_union_left
    have h𝒜'_eq : 𝒜' = properNonemptySubsets F \ 𝒜 := Set.ext fun X ↦
      ⟨fun hX ↦ ⟨hunion ▸ Or.inr hX, Set.disjoint_right.mp hdisj hX⟩,
        fun ⟨hXP, hnot𝒜⟩ ↦ ((hunion ▸ hXP : X ∈ 𝒜 ∪ 𝒜')).resolve_left hnot𝒜⟩
    have hdual : ∀ X ∈ properNonemptySubsets F,
        X ∈ 𝒜 ↔ Subtype.val '' (φ '' (Subtype.val ⁻¹' X)) ∈ properNonemptySubsets F \ 𝒜 := by
      rw [← h𝒜'_eq]; exact hiff
    refine ⟨dualityHypergraphH h Set.univ F 𝒜, dualityHypergraphH' h Set.univ F 𝒜, F, rfl, rfl,
      isUniform_dualityHypergraphH h _ _ _, isUniform_dualityHypergraphH' h _ _ _, hFfin,
      hFcard ▸ hrh, isSetConstant_dualityHypergraphH h hFV 𝒜,
      isSetConstant_dualityHypergraphH' h hFV 𝒜,
      (not_isEqUpToCompl_dualityHypergraph_of_infinite huniv_inf hFV hFfin (by omega)
        (hFcard ▸ hrh) h𝒜_sub).2.2,
      fun k hk ↦ isKHypomorphicUpToCompl_dualityHypergraph huniv_inf hFV hFfin (by omega)
        (hFcard ▸ hrh) h𝒜_sub hdual (by rwa [hFcard, ← phi_def])⟩

/-- **Exact Formula for the Hypomorphy Threshold `s(h)`**: for every `1 ≤ h`,
`hypomorphyThreshold h = h + 2 ^ Nat.log 2 h` (`= psi h`). -/
theorem hypomorphyThreshold_eq_psi {h : ℕ} (hh : 1 ≤ h) :
    hypomorphyThreshold h = h + 2 ^ Nat.log 2 h := by
  rw [← psi_def]; refine le_antisymm (hypomorphyThreshold_le_psi h) ?_; by_contra! hlt
  have hle_phi : hypomorphyThreshold h ≤ phi h := by have := phi_add_one_eq_psi h; omega
  obtain ⟨H, H', _, hVH, _, hHu, hH'u, _, _, _, _, hne, hhyp⟩ :=
    exists_infinite_not_isEqUpToCompl_isKHypomorphicUpToCompl_le_phi (α := ℕ) hh
  refine hne (isEqUpToCompl_of_hypomorphyThreshold hHu hH'u ?_ (hhyp _ hle_phi))
  rw [hVH, (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).encard_eq]; exact le_top

/-- Evaluation `s(1) = 2`. -/
@[simp] theorem hypomorphyThreshold_one : hypomorphyThreshold 1 = 2 := by
  rw [hypomorphyThreshold_eq_psi le_rfl]; decide

/-- Evaluation `s(2) = 4`. -/
@[simp] theorem hypomorphyThreshold_two : hypomorphyThreshold 2 = 4 := by
  rw [hypomorphyThreshold_eq_psi (by omega)]; decide

/-- Evaluation `s(3) = 5`. -/
@[simp] theorem hypomorphyThreshold_three : hypomorphyThreshold 3 = 5 := by
  rw [hypomorphyThreshold_eq_psi (by omega)]; decide

/-- On a power of `2`, `s(2 ^ ℓ) = 2 * 2 ^ ℓ`. -/
@[simp] theorem hypomorphyThreshold_two_pow (ℓ : ℕ) : hypomorphyThreshold (2 ^ ℓ) = 2 * 2 ^ ℓ := by
  rw [hypomorphyThreshold_eq_psi (Nat.one_le_pow ℓ 2 (by omega)), ← psi_def, psi_two_pow]

/-- On `2 ^ ℓ + 1` (`1 ≤ ℓ`), `s(2 ^ ℓ + 1) = 2 ^ (ℓ + 1) + 1`. -/
theorem hypomorphyThreshold_two_pow_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    hypomorphyThreshold (2 ^ ℓ + 1) = 2 ^ (ℓ + 1) + 1 := by
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega : ℓ ≠ 0) 2
  have hlog : Nat.log 2 (2 ^ ℓ + 1) = ℓ :=
    (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨by omega, by rw [pow_succ']; omega⟩
  rw [hypomorphyThreshold_eq_psi (by omega), hlog, pow_succ']; omega

/-- **Vertex-Threshold Upper Bound for `h = 2 ^ ℓ`**: for every `ℓ : ℕ`,
`vertexThreshold (2 ^ ℓ) ≤ hypomorphyThreshold (2 ^ ℓ) + 2 ^ ℓ` (`= 3 * 2 ^ ℓ`). -/
theorem vertexThreshold_two_pow_le (ℓ : ℕ) :
    vertexThreshold (2 ^ ℓ) ≤ hypomorphyThreshold (2 ^ ℓ) + 2 ^ ℓ := by
  refine vertexThreshold_le_of_isThresholdPair
    (isThresholdPair_iff.mpr ⟨Nat.le_add_right _ _, fun H H' hH hH' hv hhyp ↦ ?_⟩)
  exact isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl_encard ⟨ℓ, rfl⟩
    ⟨1, le_rfl, by rw [hypomorphyThreshold_two_pow]⟩ hH hH'
    (by push_cast at hv ⊢; exact hv) hhyp

private lemma size_induce_pair_of_isUniform_one {G : Hypergraph ℕ} (hG : G.IsUniform 1)
    {x y : ℕ} (hxy : x ≠ y) : (G.induce {x, y}).size = edgeInd G {x} + edgeInd G {y} := by
  classical
  have hEq : E(G.induce {x, y}) =
      (if {x} ∈ E(G) then {{x}} else ∅) ∪ (if {y} ∈ E(G) then {{y}} else ∅) := by
    ext e; simp only [Hypergraph.mem_induce_edgeSet_iff, Set.mem_union]
    refine ⟨fun ⟨heG, hesub⟩ ↦ ?_, fun hor ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp (hG e heG).2
      rcases Set.mem_insert_iff.mp (hesub (Set.mem_singleton z)) with rfl | hzy
      · exact Or.inl (by simp [heG])
      · obtain rfl := Set.mem_singleton_iff.mp hzy; exact Or.inr (by simp [heG])
    · rcases hor with hx | hy <;> split_ifs at * with hmem
      · obtain rfl := Set.mem_singleton_iff.mp hx; exact ⟨hmem, by simp⟩
      · exact False.elim hx
      · obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨hmem, by simp⟩
      · exact False.elim hy
  rw [Hypergraph.size_def, hEq]
  by_cases hxG : {x} ∈ E(G) <;> by_cases hyG : {y} ∈ E(G)
  · simp only [hxG, hyG, ↓reduceIte, edgeInd_of_mem]
    rw [show ({{x}} ∪ {{y}} : Set (Set ℕ)) = {{x}, {y}} by ext; simp [or_comm],
      Set.ncard_pair (fun hEq' ↦ hxy (Set.singleton_eq_singleton_iff.mp hEq'))]
  · simp [hxG, hyG, edgeInd_of_mem, edgeInd_of_notMem, Set.ncard_singleton]
  · simp [hxG, hyG, edgeInd_of_mem, edgeInd_of_notMem, Set.ncard_singleton]
  · simp [hxG, hyG, edgeInd_of_notMem]

/-- Exact evaluation `v(1) = 2`. -/
@[simp] theorem vertexThreshold_one : vertexThreshold 1 = 2 := by
  refine le_antisymm ?_ (hypomorphyThreshold_one ▸ hypomorphyThreshold_le_vertexThreshold 1)
  have ht : IsThresholdPair 1 2 2 := isThresholdPair_iff.mpr ⟨le_rfl, fun H H' hH hH' hv hhyp ↦ by
    have hV : V(H) = V(H') := hhyp.1
    obtain ⟨x₀, hx₀⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hv)
    have hpair : ∀ {x y : ℕ}, x ∈ V(H) → y ∈ V(H) → x ≠ y →
        (edgeInd H {x} = edgeInd H' {x} ↔ edgeInd H {y} = edgeInd H' {y}) :=
      fun {x y} hx hy hxy ↦ by
        have hK : ({x, y} : Set ℕ) ∈ kSubsetsOn V(H) 2 :=
          ⟨Set.insert_subset hx (Set.singleton_subset_iff.mpr hy),
            (Set.finite_singleton y).insert x, Set.ncard_pair hxy⟩
        have hVK' : V(H'.induce {x, y}) = {x, y} := induce_vertexSet_of_subset (hV ▸ hK.1)
        have hiso := (hhyp.2 {x, y} hK).size_eq_or_add_eq_choose
          (by rw [hVK']; exact hK.2.1) (isUniform_induce hH' _)
        rw [hVK', Set.ncard_pair hxy, size_induce_pair_of_isUniform_one hH hxy,
          size_induce_pair_of_isUniform_one hH' hxy] at hiso
        have := edgeInd_le_one H {x}; have := edgeInd_le_one H {y}
        have := edgeInd_le_one H' {x}; have := edgeInd_le_one H' {y}
        change _ ∨ _ + _ = 2 at hiso; omega
    by_cases h0 : edgeInd H {x₀} = edgeInd H' {x₀}
    · refine ⟨hV, Or.inl (ext_of_isUniform_edgeInd hV hH hH' fun A hA ↦ ?_)⟩
      obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp hA.2.2
      by_cases hyx : y = x₀
      · exact hyx ▸ h0
      · exact (hpair hx₀ (hA.1 (Set.mem_singleton y)) (Ne.symm hyx)).mp h0
    · refine ⟨hV, Or.inr (ext_of_isUniform_edgeInd (hV.trans (ucompl_vertexSet 1 H').symm) hH
        (isUniform_ucompl 1 H') fun A hA ↦ ?_)⟩
      rw [edgeInd_ucompl (hV ▸ hA)]; obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp hA.2.2
      have := edgeInd_le_one H {x₀}; have := edgeInd_le_one H' {x₀}
      have := edgeInd_le_one H {y}; have := edgeInd_le_one H' {y}
      by_cases hyx : y = x₀
      · subst hyx; omega
      · have := mt (hpair hx₀ (hA.1 (Set.mem_singleton y)) (Ne.symm hyx)).mpr h0; omega⟩
  exact vertexThreshold_le_of_isThresholdPair (hypomorphyThreshold_one.symm ▸ ht)

/-- At `h = 1`, `v(1) = 2 ≠ 3 = s(1) + 1`, giving a low-arity negative instance to Problem 1. -/
theorem vertexThreshold_one_ne_add : vertexThreshold 1 ≠ hypomorphyThreshold 1 + 1 := by
  rw [vertexThreshold_one, hypomorphyThreshold_one]; decide

private def fiveCycleH : Hypergraph (Fin 5) :=
  ⟨Set.univ, {e | ∃ i : Fin 5, e = {i, i + 1}}, fun _ _ ↦ Set.subset_univ _⟩

private lemma mem_fiveCycleH_edgeSet {e : Set (Fin 5)} :
    e ∈ E(fiveCycleH) ↔ ∃ i : Fin 5, e = {i, i + 1} := Iff.rfl

private lemma isUniform_fiveCycleH : fiveCycleH.IsUniform 2 := by
  rintro _ ⟨i, rfl⟩; exact ⟨Set.toFinite _, Set.ncard_pair (by fin_cases i <;> decide)⟩

private def fiveCycleRotIso (c : Fin 5) : fiveCycleH.Iso fiveCycleH :=
  let e₀ : V(fiveCycleH) ≃ V(fiveCycleH) :=
    { toFun := fun x ↦ ⟨x.1 + c, trivial⟩
      invFun := fun x ↦ ⟨x.1 - c, trivial⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 c)
      right_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 c) }
  { toEquiv := e₀
    map_edgeSet' := by
      have hrot : ∀ i : Fin 5, Hypergraph.mapSet e₀ {i, i + 1} = {i + c, i + c + 1} := fun i ↦ by
        ext z; simp only [Hypergraph.mem_mapSet_iff, e₀, Equiv.coe_fn_mk, Subtype.exists,
          fiveCycleH, Set.mem_univ, exists_true_left, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨x, hx, hzx⟩ ↦ hzx ▸ hx.elim (fun h ↦ Or.inl (by rw [h]))
            (fun h ↦ Or.inr (by rw [h]; abel)),
          fun hz ↦ hz.elim (fun h ↦ ⟨i, Or.inl rfl, h.symm⟩)
            (fun h ↦ ⟨i + 1, Or.inr rfl, by rw [h]; abel⟩)⟩
      ext e; simp only [Set.mem_image, mem_fiveCycleH_edgeSet]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i + c, hrot i⟩
      · rintro ⟨j, rfl⟩
        exact ⟨{j - c, j - c + 1}, ⟨j - c, rfl⟩, (hrot (j - c)).trans (by rw [sub_add_cancel])⟩ }

private def fiveCycleSwapEquiv : V(fiveCycleH) ≃ Fin 5 :=
  ⟨fun x ↦ Equiv.swap (3 : Fin 5) 4 x.1, fun y ↦ ⟨Equiv.swap (3 : Fin 5) 4 y, trivial⟩,
    fun x ↦ Subtype.ext (Equiv.swap_apply_self 3 4 x.1), fun y ↦ Equiv.swap_apply_self 3 4 y⟩

private def fiveCycleH2 : Hypergraph (Fin 5) := fiveCycleH.transportToUniv fiveCycleSwapEquiv
private def fiveCycleSwapIso : fiveCycleH.Iso fiveCycleH2 :=
  fiveCycleH.transportToUnivIso fiveCycleSwapEquiv

/-- Exact evaluation `v(2) = 6`. -/
@[simp] theorem vertexThreshold_two : vertexThreshold 2 = 6 := by
  refine le_antisymm (by simpa [hypomorphyThreshold_two] using vertexThreshold_two_pow_le 1) ?_
  by_contra! hlt
  have ht5 : IsThresholdPair 2 4 5 :=
    (hypomorphyThreshold_two ▸ isThresholdPair_hypomorphyThreshold_vertexThreshold 2).mono_right
      (by omega)
  have hC₂u : fiveCycleH2.IsUniform 2 := fiveCycleSwapIso.isUniform_iff.mp isUniform_fiveCycleH
  have hhyp : IsKHypomorphicUpToCompl 2 4 fiveCycleH fiveCycleH2 := ⟨rfl, fun K hK ↦ Or.inl <| by
    have hdiff_pos : 0 < ((Set.univ : Set (Fin 5)) \ K).ncard := by
      rw [Set.ncard_sdiff (Set.subset_univ K) hK.2.1, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin, hK.2.2]; omega
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
    have hK_eq : K = Set.univ \ {v} := Set.eq_of_subset_of_ncard_le
      (fun x hxK ↦ ⟨trivial, fun hxv ↦ hv.2 (hxv ▸ hxK)⟩)
      (by rw [Set.ncard_sdiff (Set.subset_univ _) (Set.finite_singleton v), Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton, hK.2.2]) (Set.toFinite _)
    let ψ := (fiveCycleRotIso (Equiv.swap 3 4 v - v)).trans fiveCycleSwapIso
    have hψv : (ψ.toEquiv ⟨v, trivial⟩).1 = v := by
      change Equiv.swap (3 : Fin 5) 4 (v + (Equiv.swap 3 4 v - v)) = v
      rw [add_sub_cancel, Equiv.swap_apply_self]
    have hmapK : Hypergraph.mapSet ψ.toEquiv K = K := by
      rw [hK_eq]; ext y; simp only [Hypergraph.mem_mapSet_iff, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      refine ⟨fun ⟨x, hxv, hxy⟩ hyv ↦ hxv (congrArg Subtype.val
        (ψ.toEquiv.injective (Subtype.ext (hxy.trans (hyv.trans hψv.symm))))), fun hyv ↦ ?_⟩
      refine ⟨ψ.toEquiv.symm ⟨y, trivial⟩, fun hEq ↦ hyv ?_,
        congrArg Subtype.val (ψ.toEquiv.apply_symm_apply ⟨y, trivial⟩)⟩
      simpa [hψv] using congrArg (fun z ↦ (ψ.toEquiv z).1)
        (Subtype.ext hEq : ψ.toEquiv.symm ⟨y, trivial⟩ = ⟨v, trivial⟩)
    let iso₀ := isoInduce ψ hK.1; rw [hmapK] at iso₀; exact ⟨iso₀⟩⟩
  have henc : (5 : ℕ∞) ≤ V(fiveCycleH).encard := by
    rw [show V(fiveCycleH) = Set.univ from rfl,
      ← (Set.toFinite (Set.univ : Set (Fin 5))).cast_ncard_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]; exact le_rfl
  have heq := ht5.isEqUpToCompl isUniform_fiveCycleH hC₂u henc hhyp
  have h01_C₁ : ({0, 1} : Set (Fin 5)) ∈ E(fiveCycleH) := ⟨0, rfl⟩
  have h01_C₂ : ({0, 1} : Set (Fin 5)) ∈ E(fiveCycleH2) := by
    rw [← fiveCycleSwapIso.map_edgeSet]; refine ⟨{0, 1}, h01_C₁, Set.ext fun z ↦ ?_⟩
    rw [Hypergraph.mem_mapSet_iff]; refine ⟨fun ⟨⟨a, _⟩, ha, haz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have haz' : Equiv.swap (3 : Fin 5) 4 a = z := haz; rw [← haz']
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl <;> decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl
      · exact ⟨⟨0, trivial⟩, Or.inl rfl, by decide⟩
      · exact ⟨⟨1, trivial⟩, Or.inr (Set.mem_singleton 1), by decide⟩
  have h23_not_C₂ : ({2, 3} : Set (Fin 5)) ∉ E(fiveCycleH2) := by
    rw [← fiveCycleSwapIso.map_edgeSet]; rintro ⟨e, ⟨i, rfl⟩, hEq⟩
    have h3 : (3 : Fin 5) ∈ Hypergraph.mapSet fiveCycleSwapIso.toEquiv {i, i + 1} := hEq ▸ by simp
    have h2 : (2 : Fin 5) ∈ Hypergraph.mapSet fiveCycleSwapIso.toEquiv {i, i + 1} := hEq ▸ by simp
    rw [Hypergraph.mem_mapSet_iff] at h2 h3
    obtain ⟨⟨x, _⟩, hx, hx3⟩ := h3; obtain ⟨⟨y, _⟩, hy, hy2⟩ := h2
    have hx3' : Equiv.swap (3 : Fin 5) 4 x = 3 := hx3
    have hy2' : Equiv.swap (3 : Fin 5) 4 y = 2 := hy2
    fin_cases i <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> revert hx3' hy2' <;> decide
  rcases heq.2 with hEq | hCompl
  · exact h23_not_C₂ (hEq ▸ (⟨2, rfl⟩ : ({2, 3} : Set (Fin 5)) ∈ E(fiveCycleH)))
  · exact (mem_ucompl_edgeSet_iff.mp (hCompl ▸ h01_C₁)).2 h01_C₂

/-- **Repaired Vertex-Threshold Upper Bound for `h = 2 ^ ℓ + 1`**: for `1 ≤ ℓ`,
`vertexThreshold (2 ^ ℓ + 1) ≤ 2 ^ (ℓ + 2) + 1`. -/
theorem vertexThreshold_two_pow_add_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    vertexThreshold (2 ^ ℓ + 1) ≤ 2 ^ (ℓ + 2) + 1 := by
  refine vertexThreshold_le_of_isThresholdPair ?_; rw [hypomorphyThreshold_two_pow_add_one hℓ]
  refine isThresholdPair_iff.mpr ⟨by rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, pow_succ']; omega,
    fun H H' hH hH' hv hhyp ↦ isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl hℓ hH hH'
      (by push_cast at hv ⊢; exact hv) hhyp⟩

/-- **Exact Evaluation `v(3) = 9`**: the vertex threshold at `h = 3` (`s(3) = 5`) equals `9`. -/
@[simp] theorem vertexThreshold_three : vertexThreshold 3 = 9 := by
  have hle : vertexThreshold 3 ≤ 9 := by
    simpa using vertexThreshold_two_pow_add_one_le (le_rfl : 1 ≤ 1)
  refine le_antisymm hle ?_; by_contra! hlt
  have ht8 : IsThresholdPair 3 5 8 :=
    (hypomorphyThreshold_three ▸ isThresholdPair_hypomorphyThreshold_vertexThreshold 3).mono_right
      (by omega)
  have henc : (8 : ℕ∞) ≤ V(twoGraphCounterexampleH).encard := by
    rw [twoGraphCounterexampleH_vertexSet,
      ← (Set.toFinite (Set.univ : Set (Fin 8))).cast_ncard_eq,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; exact le_rfl
  exact not_isEqUpToCompl_twoGraphCounterexample
    (ht8.isEqUpToCompl isUniform_twoGraphCounterexampleH isUniform_twoGraphCounterexampleH'
      henc isKHypomorphicUpToCompl_twoGraphCounterexample)

/-- **Refutation of `v(3) ≤ s(3) + 3` and Negative Resolution of Problem 1 at `h = 3`**. -/
theorem not_vertexThreshold_three_le_add :
    ¬ vertexThreshold 3 ≤ hypomorphyThreshold 3 + 3 := by
  rw [vertexThreshold_three, hypomorphyThreshold_three]; omega

end MainThresholdResults

end Papers.arxiv_1501_05181
