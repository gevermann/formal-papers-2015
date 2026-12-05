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

public import Papers.arxiv_1501_05181.BinaryReconstructionTwoGraph
public import Papers.arxiv_1501_05181.Defs
public import Papers.arxiv_1501_05181.IncidenceMatrices

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Hypergraph Reconstruction Applications of Subset Incidence Matrices

This module formalizes the hypergraph reconstruction results of Section 2.2 of Maurice Pouzet and
Hamza Si Kaddour, *Isomorphy up to complementation* (`arXiv:1501.05181v1`), under standard Lean
axioms, together with the repaired `(2 ^ ℓ + 1)`-uniform hypomorphy vertex threshold and an explicit
`Fin 8` two-graph counterexample at `h = 3, k = 5, v = 8`.

## Main declarations

- `Papers.«arxiv-1501.05181».edgeIndVec`, `vecMul_subsetIncidenceMatrix_edgeIndVec`,
  `eq_of_forall_induce_size_eq`, `eq_of_forall_induce_size_eq_encard`: hyperedge indicator row
  vector `w_H`, its product with `subsetIncidenceMatrix`, and reconstruction of `h`-uniform
  hypergraphs from `k`-subset hyperedge counts when `h ≤ k` and `k + h ≤ |V|`.
- `Papers.«arxiv-1501.05181».IsKHypomorphicUpToCompl.mono_of_le_min`, `.mono_of_encard`,
  `.mono_of_infinite`: downward monotonicity of `k`-hypomorphy up to complementation.
- `Papers.«arxiv-1501.05181».forall_induce_size_mod_two_iff_isEqUpToCompl`,
  `isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl`,
  `isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl_encard`: parity characterization and
  `k`-hypomorphy equality up to complementation for `h = 2 ^ ℓ`, `k = 2 * r * h` (`1 ≤ r`).
- `Papers.«arxiv-1501.05181».rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one_succ`,
  `rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one`,
  `isEqUpToCompl_of_two_pow_add_one_induce_size`,
  `isEqUpToCompl_of_two_pow_add_one_induce_size_encard`,
  `isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl`: mod-`2` rank formulas and
  `(2 ^ ℓ + 1)`-uniform reconstruction (`1 ≤ ℓ`).
- `Papers.«arxiv-1501.05181».twoGraphCounterexampleH`, `twoGraphCounterexampleH'`,
  `isKHypomorphicUpToCompl_twoGraphCounterexample`, `not_isEqUpToCompl_twoGraphCounterexample`:
  explicit `3`-uniform hypergraphs on `Fin 8` that are `5`-hypomorphic up to complementation yet
  not equal up to complementation.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 200–212 and 291–349):
- Lines 200–204: `edgeIndVec`, `vecMul_subsetIncidenceMatrix_edgeIndVec`,
  `eq_of_forall_induce_size_eq`, `eq_of_forall_induce_size_eq_encard` (with explicit `h ≤ k`).
- `\label{thm:down-k-iso}` (Proposition 1, lines 205–211):
  `IsKHypomorphicUpToCompl.mono_of_le_min`, `.mono_of_encard`, `.mono_of_infinite`.
- `\label{$k=2h$ et $v=3h$ parite}` (Proposition 2, lines 291–308) & `\label{$k=2h$ et $v=3h$}`
  (Corollary 3, lines 310–317): `forall_induce_size_mod_two_iff_isEqUpToCompl`,
  `isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl`,
  `isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl_encard`.
- `\label{thm h=3, k=4;5}` (Theorem 7, lines 320–348):
  `rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one_succ`,
  `rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one`,
  `isEqUpToCompl_of_two_pow_add_one_induce_size`,
  `isEqUpToCompl_of_two_pow_add_one_induce_size_encard`,
  `isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl`.

## Formalization notes

- `main.tex` (`arXiv:1501.05181v1`), Theorem 2(2) (line 145) and its
  proof (line 528): for `h = 2 ^ ℓ + 1` (`1 ≤ ℓ`, `s(h) = 2 ^ (ℓ + 1) + 1`), line 528 deduces
  `v(h) ≤ s(h) + h = 3 * 2 ^ ℓ + 2` directly from Theorem 7 (`\ref{thm h=3, k=4;5}`). However,
  Theorem 7 requires induced hyperedge counts up to complementation for both
  `k = 2 ^ (ℓ + 1)` and `k = 2 ^ (ℓ + 1) + 1`, and deducing `2 ^ (ℓ + 1)`-hypomorphy from
  `(2 ^ (ℓ + 1) + 1)`-hypomorphy via Proposition `\ref{thm:down-k-iso}` requires
  `2 ^ (ℓ + 1) ≤ |V| - (2 ^ (ℓ + 1) + 1)`, i.e. `|V| ≥ 2 ^ (ℓ + 2) + 1`
  (`isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl`). At `ℓ = 1` (`h = 3, s(3) = 5`),
  `twoGraphCounterexampleH` and `twoGraphCounterexampleH'` on `Fin 8` are `5`-hypomorphic up to
  complementation yet not equal up to complementation, showing `v(3) = 9`.
-/

public section

open Finset Function Matrix
open scoped Hypergraph

namespace Papers.arxiv_1501_05181

/-! ### 1. Row-Vector Bridge, Gottlieb–Kantor Reconstruction, and Downward Hypomorphy -/

section GottliebKantorApplications

private lemma fintypeCard_coe_eq_ncard {α : Type*} (V : Set α) [Fintype ↥V] :
    Fintype.card ↥V = V.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma ite_one_zero_mul {R : Type*} [MulZeroOneClass R] (P Q : Prop) [Decidable P]
    [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma exists_finite_superset_ncard_eq_of_infinite {α : Type*} {s t : Set α}
    (ht : t.Infinite) (hst : s ⊆ t) (hs : s.Finite) {n : ℕ} (hsn : s.ncard ≤ n) :
    ∃ u, s ⊆ u ∧ u ⊆ t ∧ u.Finite ∧ u.ncard = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨∅, by simp [(Set.ncard_eq_zero hs).mp (by omega)], Set.empty_subset t,
      Set.finite_empty, Set.ncard_empty α⟩
  · obtain ⟨u, huf, hsu, hut, huc⟩ := ht.exists_superset_ncard_eq hst hs hsn
    exact ⟨u, hsu, hut, huf, huc⟩

private lemma finset_subset_kSubsetsOnEquivPowersetCard_iff {α : Type*} {V : Set α} {t k : ℕ}
    (T : Set.powersetCard ↥V t) {K : Set α} (hK : K ∈ kSubsetsOn V k) :
    (T : Finset ↥V) ⊆ (kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩ : Finset ↥V) ↔
      ((kSubsetsOnEquivPowersetCard V t).symm T).1 ⊆ K := by
  rw [← Finset.coe_subset]
  change (T : Set ↥V) ⊆ (kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩ : Set ↥V) ↔
    (((kSubsetsOnEquivPowersetCard V t).symm T : kSubsetsOn V t) : Set α) ⊆ K
  rw [coe_kSubsetsOnEquivPowersetCard, coe_kSubsetsOnEquivPowersetCard_symm, Set.image_subset_iff]

/-- The hyperedge indicator row vector `w_H : Set.powersetCard ↥V h → R` of `H` indexed by
`h`-element subsets of `V : Set α`. -/
noncomputable def edgeIndVec (R : Type*) [Semiring R] {α : Type*} (V : Set α) (h : ℕ)
    (H : Hypergraph α) : Set.powersetCard ↥V h → R :=
  fun X ↦ (edgeInd H ((kSubsetsOnEquivPowersetCard V h).symm X).1 : R)

/-- Explicit unfolding of `edgeIndVec`. -/
theorem edgeIndVec_def (R : Type*) [Semiring R] {α : Type*} (V : Set α) (h : ℕ)
    (H : Hypergraph α) :
    edgeIndVec R V h H =
      fun X ↦ (edgeInd H ((kSubsetsOnEquivPowersetCard V h).symm X).1 : R) := by rfl

/-- Evaluation of `edgeIndVec` at `X : Set.powersetCard ↥V h`. -/
@[simp, grind =]
theorem edgeIndVec_apply (R : Type*) [Semiring R] {α : Type*} (V : Set α) (h : ℕ)
    (H : Hypergraph α) (X : Set.powersetCard ↥V h) :
    edgeIndVec R V h H X = (edgeInd H ((kSubsetsOnEquivPowersetCard V h).symm X).1 : R) := by rfl

/-- Multiplying `edgeIndVec R V h H` on the right by `subsetIncidenceMatrix R ↥V h k` and
evaluating at `K ∈ kSubsetsOn V k` yields `((H.induce K).size : R)` over any semiring `R`. -/
theorem vecMul_subsetIncidenceMatrix_edgeIndVec (R : Type*) [Semiring R] {α : Type*} (V : Set α)
    [Fintype ↥V] [DecidableEq ↥V] {h k : ℕ} {H : Hypergraph α} (hHV : V(H) = V)
    (hH : H.IsUniform h) {K : Set α} (hK : K ∈ kSubsetsOn V k) :
    (edgeIndVec R V h H ᵥ* subsetIncidenceMatrix R ↥V h k)
        (kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩) = ((H.induce K).size : R) := by
  classical
  set K' : Set.powersetCard ↥V k := kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩
  simp only [Matrix.vecMul, dotProduct, edgeIndVec_apply, subsetIncidenceMatrix_apply]
  have hterm : ∀ T : Set.powersetCard ↥V h,
      (edgeInd H ((kSubsetsOnEquivPowersetCard V h).symm T).1 : R) *
          (if (T : Finset ↥V) ⊆ (K' : Finset ↥V) then 1 else 0) =
        if ((kSubsetsOnEquivPowersetCard V h).symm T).1 ∈ E(H.induce K) then 1 else 0 := by
    intro T
    set A : Set α := ((kSubsetsOnEquivPowersetCard V h).symm T).1
    have hsub_iff := finset_subset_kSubsetsOnEquivPowersetCard_iff T hK
    by_cases hAE : A ∈ E(H) <;> by_cases hAK : A ⊆ K
    · have h1 : (T : Finset ↥V) ⊆ (K' : Finset ↥V) := hsub_iff.mpr hAK
      have h2 : A ∈ E(H.induce K) := Hypergraph.mem_induce_edgeSet_iff.mpr ⟨hAE, hAK⟩
      simp [edgeInd_of_mem hAE, h1, h2]
    · have h1 : ¬ (T : Finset ↥V) ⊆ (K' : Finset ↥V) := mt hsub_iff.mp hAK
      have h2 : A ∉ E(H.induce K) := fun hm ↦ hAK (Hypergraph.mem_induce_edgeSet_iff.mp hm).2
      simp [edgeInd_of_mem hAE, h1, h2]
    · have h2 : A ∉ E(H.induce K) := fun hm ↦ hAE (Hypergraph.mem_induce_edgeSet_iff.mp hm).1
      simp [edgeInd_of_notMem hAE, h2]
    · have h2 : A ∉ E(H.induce K) := fun hm ↦ hAE (Hypergraph.mem_induce_edgeSet_iff.mp hm).1
      simp [edgeInd_of_notMem hAE, h2]
  simp_rw [hterm, Finset.sum_boole]; congr 1
  have hHV_fin : V(H).Finite := hHV ▸ Set.toFinite V
  have hEfin : E(H.induce K).Finite :=
    (H.induce K).finite_edgeSet_of_finite_vertexSet (hHV_fin.subset Set.inter_subset_left)
  rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card _ hEfin]
  refine Finset.card_bij (fun T _ ↦ ((kSubsetsOnEquivPowersetCard V h).symm T).1)
    (fun T hT ↦ hEfin.mem_toFinset.mpr (by simpa using hT))
    (fun T₁ _ T₂ _ hEq ↦ (kSubsetsOnEquivPowersetCard V h).symm.injective (Subtype.ext hEq)) ?_
  intro e he
  have heI : e ∈ E(H.induce K) := hEfin.mem_toFinset.mp he
  have hek : e ∈ kSubsetsOn V h := hHV ▸ isUniform_iff_edgeSet_subset_kSubsetsOn.mp hH heI.1
  exact ⟨kSubsetsOnEquivPowersetCard V h ⟨e, hek⟩,
    by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; exact heI,
    by simp⟩

/-- Specialization of `vecMul_subsetIncidenceMatrix_edgeIndVec` to `V = V(H)` over `ℚ`. -/
theorem vecMul_subsetIncidenceMatrix_rat_edgeIndVec {α : Type*} {h k : ℕ} (H : Hypergraph α)
    [Fintype ↥V(H)] [DecidableEq ↥V(H)] (hH : H.IsUniform h) {K : Set α}
    (hK : K ∈ kSubsetsOn V(H) k) :
    (edgeIndVec ℚ V(H) h H ᵥ* subsetIncidenceMatrix ℚ ↥V(H) h k)
        (kSubsetsOnEquivPowersetCard V(H) k ⟨K, hK⟩) = ((H.induce K).size : ℚ) :=
  vecMul_subsetIncidenceMatrix_edgeIndVec ℚ V(H) rfl hH hK

/-- Specialization of `vecMul_subsetIncidenceMatrix_edgeIndVec` to `V = V(H)` over `ZMod 2`. -/
theorem vecMul_subsetIncidenceMatrix_zmod_two_edgeIndVec {α : Type*} {h k : ℕ} (H : Hypergraph α)
    [Fintype ↥V(H)] [DecidableEq ↥V(H)] (hH : H.IsUniform h) {K : Set α}
    (hK : K ∈ kSubsetsOn V(H) k) :
    (edgeIndVec (ZMod 2) V(H) h H ᵥ* subsetIncidenceMatrix (ZMod 2) ↥V(H) h k)
        (kSubsetsOnEquivPowersetCard V(H) k ⟨K, hK⟩) = ((H.induce K).size : ZMod 2) :=
  vecMul_subsetIncidenceMatrix_edgeIndVec (ZMod 2) V(H) rfl hH hK

/-- Two `h`-uniform hypergraphs on the same finite vertex set `V(H)` with `h ≤ k` and
`k + h ≤ V(H).ncard` that have equal hyperedge counts on all `k`-element vertex subsets are
equal. -/
theorem eq_of_forall_induce_size_eq {α : Type*} {h k : ℕ} {H H' : Hypergraph α}
    (hV : V(H).Finite) (hVV' : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hk : h ≤ k) (hv : k + h ≤ V(H).ncard)
    (hsize : ∀ K ∈ kSubsetsOn V(H) k, (H.induce K).size = (H'.induce K).size) : H = H' := by
  classical
  have : Fintype ↥V(H) := hV.fintype
  have hcard : Fintype.card ↥V(H) = V(H).ncard := fintypeCard_coe_eq_ncard V(H)
  have hvec_mul : edgeIndVec ℚ V(H) h H ᵥ* subsetIncidenceMatrix ℚ ↥V(H) h k =
      edgeIndVec ℚ V(H) h H' ᵥ* subsetIncidenceMatrix ℚ ↥V(H) h k := by
    ext K'; obtain ⟨⟨K, hK⟩, rfl⟩ := (kSubsetsOnEquivPowersetCard V(H) k).surjective K'
    rw [vecMul_subsetIncidenceMatrix_edgeIndVec ℚ V(H) rfl hH hK,
      vecMul_subsetIncidenceMatrix_edgeIndVec ℚ V(H) hVV'.symm hH' hK, hsize K hK]
  have hvec_eq :=
    vecMul_subsetIncidenceMatrix_rat_injective (by omega) (le_min hk (by omega)) hvec_mul
  refine ext_of_isUniform_edgeInd hVV' hH hH' fun A hA ↦ ?_
  have hX := congrFun hvec_eq (kSubsetsOnEquivPowersetCard V(H) h ⟨A, hA⟩)
  simp only [edgeIndVec_apply, Equiv.symm_apply_apply] at hX
  exact Nat.cast_inj.mp hX

/-- General `encard` version of `eq_of_forall_induce_size_eq` on possibly infinite vertex sets. -/
theorem eq_of_forall_induce_size_eq_encard {α : Type*} {h k : ℕ} {H H' : Hypergraph α}
    (hVV' : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hk : h ≤ k) (hv : (k + h : ℕ∞) ≤ V(H).encard)
    (hsize : ∀ K ∈ kSubsetsOn V(H) k, (H.induce K).size = (H'.induce K).size) : H = H' := by
  rcases V(H).finite_or_infinite with hfin | hinf
  · rw [← hfin.cast_ncard_eq, ← Nat.cast_add, Nat.cast_le] at hv
    exact eq_of_forall_induce_size_eq hfin hVV' hH hH' hk hv hsize
  · refine ext_of_isUniform_edgeInd hVV' hH hH' fun A hA ↦ ?_
    obtain ⟨W, hAW, hWV, hWfin, hWcard⟩ := exists_finite_superset_ncard_eq_of_infinite hinf hA.1
      hA.2.1 (by rw [hA.2.2]; omega : A.ncard ≤ k + h)
    have hEqW := eq_of_forall_induce_size_eq (by rwa [induce_vertexSet_of_subset hWV])
      (by rw [induce_vertexSet_of_subset hWV, induce_vertexSet_of_subset (hVV' ▸ hWV)])
      (isUniform_induce hH W) (isUniform_induce hH' W) hk
      (by rw [induce_vertexSet_of_subset hWV, hWcard]) fun K hK ↦ by
        rw [induce_vertexSet_of_subset hWV] at hK
        rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hK.1]
        exact hsize K (kSubsetsOn_mono hWV k hK)
    have hind : ∀ M : Hypergraph α, edgeInd (M.induce W) A = edgeInd M A := fun M ↦
      edgeInd_eq_edgeInd_iff.mpr ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hAW⟩⟩
    rw [← hind H, ← hind H', hEqW]

private lemma isIsoUpToCompl_congr_left {α β γ : Type*} {h : ℕ} {G₁ : Hypergraph α}
    {G₂ : Hypergraph β} {M : Hypergraph γ} (hiso : IsIso G₁ G₂) :
    IsIsoUpToCompl h G₁ M ↔ IsIsoUpToCompl h G₂ M := by
  simp only [isIsoUpToCompl_iff]
  exact or_congr ⟨hiso.symm.trans, hiso.trans⟩ ⟨hiso.symm.trans, hiso.trans⟩

private lemma card_filter_isIsoUpToCompl_eq_of_isIso_induce {α β : Type*} {h t k : ℕ}
    {M₁ M₂ : Hypergraph α} {G : Hypergraph β} {V : Set α} [Fintype ↥V] [DecidableEq ↥V]
    [DecidablePred fun X : Set.powersetCard ↥V t ↦
      IsIsoUpToCompl h (M₁.induce ((kSubsetsOnEquivPowersetCard V t).symm X).1) G]
    [DecidablePred fun X : Set.powersetCard ↥V t ↦
      IsIsoUpToCompl h (M₂.induce ((kSubsetsOnEquivPowersetCard V t).symm X).1) G]
    (hV₁ : V ⊆ V(M₁)) (hV₂ : V ⊆ V(M₂)) {K : Set α} (hK : K ∈ kSubsetsOn V k)
    (hiso : IsIso (M₁.induce K) (M₂.induce K)) :
    (Finset.univ.filter fun X : Set.powersetCard ↥V t ↦
        IsIsoUpToCompl h (M₁.induce ((kSubsetsOnEquivPowersetCard V t).symm X).1) G ∧
          (X : Finset ↥V) ⊆ (kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩ : Finset ↥V)).card =
      (Finset.univ.filter fun X : Set.powersetCard ↥V t ↦
        IsIsoUpToCompl h (M₂.induce ((kSubsetsOnEquivPowersetCard V t).symm X).1) G ∧
          (X : Finset ↥V) ⊆ (kSubsetsOnEquivPowersetCard V k ⟨K, hK⟩ : Finset ↥V)).card := by
  obtain ⟨φ⟩ := hiso
  have hVK₁ : V(M₁.induce K) = K := induce_vertexSet_of_subset (hK.1.trans hV₁)
  have hVK₂ : V(M₂.induce K) = K := induce_vertexSet_of_subset (hK.1.trans hV₂)
  have hset₂ : kSubsetsOn V(M₂.induce K) t = kSubsetsOn K t := congrArg (kSubsetsOn · t) hVK₂
  have hmem₁ : ∀ (X : Set.powersetCard ↥V t), ((kSubsetsOnEquivPowersetCard V t).symm X).1 ⊆ K →
      ((kSubsetsOnEquivPowersetCard V t).symm X).1 ∈ kSubsetsOn V(M₁.induce K) t :=
    fun X hsub ↦ by
      rw [hVK₁]
      exact (kSubsetsOn_inter_eq hsub hK.1).mpr ((kSubsetsOnEquivPowersetCard V t).symm X).2
  have hbij := bijOn_mapSet_kSubsetsOn φ.toEquiv t
  refine Finset.card_bij (fun X hX ↦ ?_) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finset_subset_kSubsetsOnEquivPowersetCard_iff _ hK] at hX
    exact kSubsetsOnEquivPowersetCard V t
      ⟨_, kSubsetsOn_mono hK.1 t (hset₂ ▸ hbij.mapsTo (hmem₁ X hX.2))⟩
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finset_subset_kSubsetsOnEquivPowersetCard_iff _ hK] at hX ⊢
    set L : Set α := ((kSubsetsOnEquivPowersetCard V t).symm X).1
    have hLK := hmem₁ X hX.2
    have hmapK : Hypergraph.mapSet φ.toEquiv L ∈ kSubsetsOn K t := hset₂ ▸ hbij.mapsTo hLK
    simp only [Equiv.symm_apply_apply]
    have hφL : IsIso ((M₁.induce K).induce L)
        ((M₂.induce K).induce (Hypergraph.mapSet φ.toEquiv L)) := ⟨isoInduce φ hLK.1⟩
    simp only [induce_induce, Set.inter_eq_right.mpr hX.2, Set.inter_eq_right.mpr hmapK.1] at hφL
    exact ⟨(isIsoUpToCompl_congr_left hφL).mp hX.1, hmapK.1⟩
  · intro X₁ hX₁ X₂ hX₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finset_subset_kSubsetsOnEquivPowersetCard_iff _ hK] at hX₁ hX₂
    have hEq' := congrArg Subtype.val ((kSubsetsOnEquivPowersetCard V t).injective hEq)
    exact (kSubsetsOnEquivPowersetCard V t).symm.injective
      (Subtype.ext (hbij.injOn (hmem₁ X₁ hX₁.2) (hmem₁ X₂ hX₂.2) hEq'))
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finset_subset_kSubsetsOnEquivPowersetCard_iff _ hK] at hY
    set L' : Set α := ((kSubsetsOnEquivPowersetCard V t).symm Y).1
    have hL'K : L' ∈ kSubsetsOn V(M₂.induce K) t := by
      rw [hVK₂]
      exact (kSubsetsOn_inter_eq hY.2 hK.1).mpr ((kSubsetsOnEquivPowersetCard V t).symm Y).2
    obtain ⟨L, hLK, hmapL⟩ := hbij.surjOn hL'K
    have hLK' : L ∈ kSubsetsOn K t := (congrArg (kSubsetsOn · t) hVK₁) ▸ hLK
    let X := kSubsetsOnEquivPowersetCard V t ⟨L, kSubsetsOn_mono hK.1 t hLK'⟩
    have hXL : ((kSubsetsOnEquivPowersetCard V t).symm X).1 = L := by simp [X]
    refine ⟨X, ?_, (kSubsetsOnEquivPowersetCard V t).symm.injective
      (Subtype.ext (by simp [hXL, hmapL, L']))⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finset_subset_kSubsetsOnEquivPowersetCard_iff _ hK, hXL]
    have hφL : IsIso ((M₁.induce K).induce L)
        ((M₂.induce K).induce (Hypergraph.mapSet φ.toEquiv L)) := ⟨isoInduce φ hLK.1⟩
    rw [hmapL] at hφL
    simp only [induce_induce, Set.inter_eq_right.mpr hLK'.1, Set.inter_eq_right.mpr hY.2] at hφL
    exact ⟨(isIsoUpToCompl_congr_left hφL).mpr hY.1, hLK'.1⟩

/-- **Downward Monotonicity of `k`-Hypomorphy up to Complementation (Finite Form)**: if `H` and
`H'` are `h`-uniform hypergraphs on the same finite vertex set `V(H)` with `k ≤ V(H).ncard`,
`t ≤ min k (V(H).ncard - k)`, and `IsKHypomorphicUpToCompl h k H H'`, then
`IsKHypomorphicUpToCompl h t H H'`. -/
theorem IsKHypomorphicUpToCompl.mono_of_le_min {α : Type*} {h k t : ℕ} {H H' : Hypergraph α}
    (hV : V(H).Finite) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hk : k ≤ V(H).ncard) (ht : t ≤ min k (V(H).ncard - k))
    (hhyp : IsKHypomorphicUpToCompl h k H H') : IsKHypomorphicUpToCompl h t H H' := by
  classical
  have hVV' : V(H) = V(H') := hhyp.1
  refine ⟨hVV', fun L₀ hL₀ ↦ ?_⟩
  have : Fintype ↥V(H) := hV.fintype
  have hcard : Fintype.card ↥V(H) = V(H).ncard := fintypeCard_coe_eq_ncard V(H)
  let G : Hypergraph α := H.induce L₀
  have hG : G.IsUniform h := isUniform_induce hH L₀
  let w : Hypergraph α → Set.powersetCard ↥V(H) t → ℚ := fun M X ↦
    if IsIsoUpToCompl h (M.induce ((kSubsetsOnEquivPowersetCard V(H) t).symm X).1) G then 1 else 0
  have hw_ucompl : w (ucompl h H') = w H' := by
    ext X; set L : Set α := ((kSubsetsOnEquivPowersetCard V(H) t).symm X).1
    dsimp only [w]
    rw [induce_ucompl h H' (hVV' ▸ ((kSubsetsOnEquivPowersetCard V(H) t).symm X).2.1),
      isIsoUpToCompl_ucompl_left_iff (isUniform_induce hH' L) hG]
  have hw_mul : ∀ (M : Hypergraph α) (K : Set α) (hK : K ∈ kSubsetsOn V(H) k),
      (w M ᵥ* subsetIncidenceMatrix ℚ ↥V(H) t k) (kSubsetsOnEquivPowersetCard V(H) k ⟨K, hK⟩) =
        ((Finset.univ.filter fun X : Set.powersetCard ↥V(H) t ↦
          IsIsoUpToCompl h (M.induce ((kSubsetsOnEquivPowersetCard V(H) t).symm X).1) G ∧
            (X : Finset ↥V(H)) ⊆
              (kSubsetsOnEquivPowersetCard V(H) k ⟨K, hK⟩ : Finset ↥V(H))).card : ℚ) :=
    fun M K hK ↦ by
      simp only [Matrix.vecMul, dotProduct, w, subsetIncidenceMatrix_apply, ite_one_zero_mul,
        Finset.sum_boole]
  have hvec_mul : w H ᵥ* subsetIncidenceMatrix ℚ ↥V(H) t k =
      w H' ᵥ* subsetIncidenceMatrix ℚ ↥V(H) t k := by
    ext K'; obtain ⟨⟨K, hK⟩, rfl⟩ := (kSubsetsOnEquivPowersetCard V(H) k).surjective K'
    rcases hhyp.2 K hK with hiso | hiso
    · rw [hw_mul H K hK, hw_mul H' K hK]
      exact congrArg Nat.cast
        (card_filter_isIsoUpToCompl_eq_of_isIso_induce Set.Subset.rfl hVV'.le hK hiso)
    · rw [← hw_ucompl, hw_mul H K hK, hw_mul (ucompl h H') K hK]
      exact congrArg Nat.cast (card_filter_isIsoUpToCompl_eq_of_isIso_induce Set.Subset.rfl
        (hVV'.trans (ucompl_vertexSet h H').symm).le hK
        (by rwa [induce_ucompl h H' (hVV' ▸ hK.1)]))
  have hw_eq := vecMul_subsetIncidenceMatrix_rat_injective (by omega) (by omega) hvec_mul
  have hX₀ := congrFun hw_eq (kSubsetsOnEquivPowersetCard V(H) t ⟨L₀, hL₀⟩)
  dsimp only [w] at hX₀; simp only [Equiv.symm_apply_apply] at hX₀
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (IsIsoUpToCompl.refl h G)))] at hX₀
  split_ifs at hX₀ with hiso'
  · exact hiso'.symm hG
  · norm_num at hX₀

/-- **Downward Monotonicity of `k`-Hypomorphy up to Complementation (General `encard` Form)**: if
`H` and `H'` are `h`-uniform hypergraphs with `(2 * k - 1 : ℕ∞) ≤ V(H).encard`, `k' ≤ k`, and
`IsKHypomorphicUpToCompl h k H H'`, then `IsKHypomorphicUpToCompl h k' H H'`. -/
theorem IsKHypomorphicUpToCompl.mono_of_encard {α : Type*} {h k k' : ℕ} {H H' : Hypergraph α}
    (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hv : (2 * k - 1 : ℕ∞) ≤ V(H).encard) (hk' : k' ≤ k)
    (hhyp : IsKHypomorphicUpToCompl h k H H') : IsKHypomorphicUpToCompl h k' H H' := by
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · exact hhyp
  · have hcast : ((2 * k - 1 : ℕ) : ℕ∞) = (2 * k - 1 : ℕ∞) := by
      rw [ENat.natCast_sub, Nat.cast_mul]; rfl
    rcases V(H).finite_or_infinite with hfin | hinf
    · rw [← hcast, ← hfin.cast_ncard_eq, Nat.cast_le] at hv
      exact hhyp.mono_of_le_min hfin hH hH' (by omega) (le_min hk' (by omega))
    · refine ⟨hhyp.1, fun L hL ↦ ?_⟩
      obtain ⟨W, hLW, hWV, hWfin, hWcard⟩ := exists_finite_superset_ncard_eq_of_infinite hinf
        hL.1 hL.2.1 (by rw [hL.2.2]; omega : L.ncard ≤ k' + k)
      have hhyp_W := (hhyp.induce hWV).mono_of_le_min (t := k')
        (by rwa [induce_vertexSet_of_subset hWV]) (isUniform_induce hH W) (isUniform_induce hH' W)
        (by rw [induce_vertexSet_of_subset hWV, hWcard]; omega)
        (by rw [induce_vertexSet_of_subset hWV, hWcard]; omega)
      have hLW' : L ∈ kSubsetsOn V(H.induce W) k' := by
        rw [induce_vertexSet_of_subset hWV]; exact (kSubsetsOn_inter_eq hLW hWV).mpr hL
      simpa only [induce_induce, Set.inter_eq_right.mpr hLW] using hhyp_W.2 L hLW'

/-- Specialization of `IsKHypomorphicUpToCompl.mono_of_encard` to infinite vertex sets. -/
theorem IsKHypomorphicUpToCompl.mono_of_infinite {α : Type*} {h k k' : ℕ} {H H' : Hypergraph α}
    (hV : V(H).Infinite) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hk' : k' ≤ k) (hhyp : IsKHypomorphicUpToCompl h k H H') : IsKHypomorphicUpToCompl h k' H H' :=
  hhyp.mono_of_encard hH hH' (by rw [hV.encard_eq]; exact le_top) hk'

end GottliebKantorApplications

/-! ### 2. Power-of-Two Uniformity (`h = 2 ^ ℓ`, `k = 2 * r * h`) -/

section PowerOfTwoUniformity

private lemma zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma even_choose_of_two_pow_mul {h k : ℕ} (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ)
    (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h) : Even (k.choose h) := by
  obtain ⟨ℓ, rfl⟩ := hh_pow; obtain ⟨r, hr, rfl⟩ := hk_mul
  rw [even_iff_two_dvd,
    dvd_choose_iff_exists_baseDigit_lt Nat.prime_two (Nat.le_mul_of_pos_left _ (by positivity))]
  refine ⟨ℓ, ?_⟩
  have hdiv : (2 * r * 2 ^ ℓ) / 2 ^ ℓ = 2 * r := Nat.mul_div_cancel _ (by positivity)
  have hpow_div : 2 ^ ℓ / 2 ^ ℓ = 1 := Nat.div_self (by positivity)
  simp [baseDigit_def, hdiv, hpow_div]

private lemma isEqUpToCompl_of_edgeIndVec_zmod_two_sub_eq {α : Type*} {h : ℕ}
    {H H' : Hypergraph α} (hVV' : V(H) = V(H')) (hH : H.IsUniform h) (hH' : H'.IsUniform h)
    (hsub : edgeIndVec (ZMod 2) V(H) h H - edgeIndVec (ZMod 2) V(H) h H' = 0 ∨
      edgeIndVec (ZMod 2) V(H) h H - edgeIndVec (ZMod 2) V(H) h H' = fun _ ↦ 1) :
    IsEqUpToCompl h H H' := by
  refine ⟨hVV', ?_⟩
  rcases hsub with h0 | h1
  · refine Or.inl (ext_of_isUniform_edgeInd hVV' hH hH' fun A hA ↦ ?_)
    have hX := congrFun (sub_eq_zero.mp h0) (kSubsetsOnEquivPowersetCard V(H) h ⟨A, hA⟩)
    simp only [edgeIndVec_apply, Equiv.symm_apply_apply] at hX
    have hmod : edgeInd H A % 2 = edgeInd H' A % 2 := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hX
    have := edgeInd_le_one H A; have := edgeInd_le_one H' A; omega
  · refine Or.inr (ext_of_isUniform_edgeInd (hVV'.trans (ucompl_vertexSet h H').symm) hH
      (isUniform_ucompl h H') fun A hA ↦ ?_)
    have hX := congrFun h1 (kSubsetsOnEquivPowersetCard V(H) h ⟨A, hA⟩)
    simp only [Pi.sub_apply, edgeIndVec_apply, Equiv.symm_apply_apply] at hX
    rw [edgeInd_ucompl (hVV' ▸ hA)]
    by_cases hAH : A ∈ E(H) <;> by_cases hAH' : A ∈ E(H')
    · simp [edgeInd_of_mem hAH, edgeInd_of_mem hAH'] at hX
    · simp [edgeInd_of_mem hAH, edgeInd_of_notMem hAH']
    · simp [edgeInd_of_notMem hAH, edgeInd_of_mem hAH']
    · simp [edgeInd_of_notMem hAH, edgeInd_of_notMem hAH'] at hX

/-- **Induced-Size Parity Criterion for Power-of-Two Uniformity**: when `h = 2 ^ ℓ` and
`k = 2 * r * h` (`1 ≤ r`), two `h`-uniform hypergraphs `H` and `H'` on the same finite vertex set
`V(H)` of size `k + h ≤ V(H).ncard` have induced subhypergraphs of the same size parity on every
`k`-element subset of `V(H)` if and only if they are equal up to complementation. -/
theorem forall_induce_size_mod_two_iff_isEqUpToCompl {α : Type*} {h k : ℕ}
    {H H' : Hypergraph α} (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ)
    (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h) (hV : V(H).Finite) (hVV' : V(H) = V(H'))
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) (hv : k + h ≤ V(H).ncard) :
    (∀ K ∈ kSubsetsOn V(H) k, (H.induce K).size % 2 = (H'.induce K).size % 2) ↔
      IsEqUpToCompl h H H' := by
  have heven : Even (k.choose h) := even_choose_of_two_pow_mul hh_pow hk_mul
  refine ⟨fun hmod ↦ ?_, fun heq K hK ↦ ?_⟩
  · classical
    have : Fintype ↥V(H) := hV.fintype
    have hh1 : 1 ≤ h := by obtain ⟨ℓ, rfl⟩ := hh_pow; exact Nat.one_le_pow ℓ 2 (by omega)
    have hv_card : k + h ≤ Fintype.card ↥V(H) := by rwa [fintypeCard_coe_eq_ncard]
    let W := subsetIncidenceMatrix (ZMod 2) ↥V(H) h k
    let u := edgeIndVec (ZMod 2) V(H) h H - edgeIndVec (ZMod 2) V(H) h H'
    have hu_ker : u ∈ LinearMap.ker W.vecMulLinear := by
      change u ᵥ* W = 0; ext K'
      obtain ⟨⟨K, hK⟩, rfl⟩ := (kSubsetsOnEquivPowersetCard V(H) k).surjective K'
      rw [Matrix.sub_vecMul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
        vecMul_subsetIncidenceMatrix_edgeIndVec (ZMod 2) V(H) rfl hH hK,
        vecMul_subsetIncidenceMatrix_edgeIndVec (ZMod 2) V(H) hVV'.symm hH' hK,
        ZMod.natCast_eq_natCast_iff']
      exact hmod K hK
    let ones : Set.powersetCard ↥V(H) h → ZMod 2 := fun _ ↦ 1
    have hones_ker : ones ∈ LinearMap.ker W.vecMulLinear :=
      vecMul_subsetIncidenceMatrix_zmod_two_ones hh_pow hk_mul
    have hfinrank := finrank_ker_vecMul_subsetIncidenceMatrix_zmod_two hh1 hh_pow hk_mul hv_card
    have hnonempty : Nonempty (Set.powersetCard ↥V(H) h) := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_eq_fintype_card]; exact Nat.choose_pos (by omega)
    obtain ⟨T₀⟩ := hnonempty
    let v₁ : LinearMap.ker W.vecMulLinear := ⟨ones, hones_ker⟩
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have hT₀ := congrFun (congrArg Subtype.val h0) T₀; simp [v₁, ones] at hT₀
    have hspan : Submodule.span (ZMod 2) ({v₁} : Set (LinearMap.ker W.vecMulLinear)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₁_ne).trans hfinrank.symm)
    have hu_mem : (⟨u, hu_ker⟩ : LinearMap.ker W.vecMulLinear) ∈
        Submodule.span (ZMod 2) ({v₁} : Set (LinearMap.ker W.vecMulLinear)) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hu_eq : u = c • ones := (congrArg Subtype.val hc).symm
    have hor : u = 0 ∨ u = ones := by
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · exact Or.inl (by simpa using hu_eq)
      · exact Or.inr (by simpa using hu_eq)
    exact isEqUpToCompl_of_edgeIndVec_zmod_two_sub_eq hVV' hH hH' hor
  · rcases heq.2 with rfl | rfl
    · rfl
    · rw [induce_ucompl h H' (hVV' ▸ hK.1)]
      have hVK' : V(H'.induce K) = K := induce_vertexSet_of_subset (hVV' ▸ hK.1)
      have hsum := size_add_size_ucompl (by rw [hVK']; exact hK.2.1) (isUniform_induce hH' K)
      rw [hVK', hK.2.2] at hsum; obtain ⟨m, hm⟩ := heven; omega

/-- **Equality up to Complementation for Power-of-Two Uniformity (Finite Form)**. -/
theorem isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl {α : Type*} {h k : ℕ}
    {H H' : Hypergraph α} (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ)
    (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h) (hV : V(H).Finite)
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) (hv : k + h ≤ V(H).ncard)
    (hhyp : IsKHypomorphicUpToCompl h k H H') : IsEqUpToCompl h H H' := by
  have heven : Even (k.choose h) := even_choose_of_two_pow_mul hh_pow hk_mul
  refine (forall_induce_size_mod_two_iff_isEqUpToCompl hh_pow hk_mul hV hhyp.1 hH hH' hv).mp
    fun K hK ↦ ?_
  have hVK' : V(H'.induce K) = K := induce_vertexSet_of_subset (hhyp.1 ▸ hK.1)
  rcases (hhyp.2 K hK).size_eq_or_add_eq_choose (by rw [hVK']; exact hK.2.1)
    (isUniform_induce hH' K) with hEq | hAdd
  · rw [hEq]
  · rw [hVK', hK.2.2] at hAdd; obtain ⟨m, hm⟩ := heven; omega

/-- **Equality up to Complementation for Power-of-Two Uniformity (General `encard` Form)**. -/
theorem isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl_encard {α : Type*} {h k : ℕ}
    {H H' : Hypergraph α} (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ)
    (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h)
    (hH : H.IsUniform h) (hH' : H'.IsUniform h) (hv : (k + h : ℕ∞) ≤ V(H).encard)
    (hhyp : IsKHypomorphicUpToCompl h k H H') : IsEqUpToCompl h H H' := by
  rcases V(H).finite_or_infinite with hfin | hinf
  · rw [← hfin.cast_ncard_eq, ← Nat.cast_add, Nat.cast_le] at hv
    exact isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl hh_pow hk_mul hfin hH hH' hv hhyp
  · by_contra hne
    obtain ⟨F, hFV, hFfin, hFcard, hneF⟩ :=
      exists_finite_subset_not_isEqUpToCompl_le_succ hhyp.1 hH hH' hne
    have hk2 : 2 ≤ k := by
      obtain ⟨ℓ, rfl⟩ := hh_pow; obtain ⟨r, hr, rfl⟩ := hk_mul
      have := Nat.one_le_pow ℓ 2 (by omega); nlinarith
    obtain ⟨W, hFW, hWV, hWfin, hWcard⟩ :=
      exists_finite_superset_ncard_eq_of_infinite hinf hFV hFfin (by omega : F.ncard ≤ k + h)
    have heqW := isEqUpToCompl_of_two_pow_isKHypomorphicUpToCompl hh_pow hk_mul
      (by rwa [induce_vertexSet_of_subset hWV]) (isUniform_induce hH W) (isUniform_induce hH' W)
      (by rw [induce_vertexSet_of_subset hWV, hWcard]) (hhyp.induce hWV)
    have heqF := heqW.induce (by rwa [induce_vertexSet_of_subset hWV] : F ⊆ V(H.induce W))
    rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFW] at heqF
    exact hneF heqF

end PowerOfTwoUniformity

/-! ### 3. `(2 ^ ℓ + 1)`-Uniformity: Mod-`2` Rank Formulas and Kernel Intersection -/

section TwoPowAddOneUniformity

private lemma le_choose_of_pos_lt {n a : ℕ} (ha : 1 ≤ a) (han : a + 1 ≤ n) : n ≤ n.choose a := by
  induction n generalizing a with
  | zero => omega
  | succ n' ihn =>
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp
    · by_cases htop : a = n'
      · subst htop; rw [Nat.choose_succ_self_right]
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ a)
        rw [show a' + 2 = (a' + 1) + 1 by ring, Nat.choose_succ_succ]
        have := ihn (a := a' + 2) (by omega) (by omega)
        have : 1 ≤ n'.choose (a' + 1) := Nat.choose_pos (by omega)
        change n' + 1 ≤ n'.choose (a' + 1) + n'.choose (a' + 2); omega

private lemma finrank_ker_vecMulLinear_zmod_two {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) = Fintype.card m - A.rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  have hdom : Module.finrank (ZMod 2) (m → ZMod 2) = Fintype.card m :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hrange : Module.finrank (ZMod 2) (LinearMap.range A.vecMulLinear) = A.rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  omega

private lemma exists_two_pow_mul_odd {s : ℕ} (hs : 1 ≤ s) :
    ∃ q c : ℕ, s = 2 ^ q * (2 * c + 1) := by
  induction s using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨q, c, hqc⟩ := ih m (by omega) (by omega)
      exact ⟨q + 1, c, by rw [pow_succ', mul_assoc, ← hqc]; ring⟩
    · exact ⟨0, c, by simp⟩

private lemma odd_choose_two_pow_sub_one {r b : ℕ} (hb : b ≤ 2 ^ r - 1) :
    Odd ((2 ^ r - 1).choose b) := by
  rw [odd_choose_iff_forall_bit_imp hb]; intro j hj
  have hjr : j < r := by
    by_contra! hrj
    have hlt : b < 2 ^ j := lt_of_le_of_lt hb (lt_of_lt_of_le
      (by have := Nat.one_le_pow r 2 (by omega); omega) (Nat.pow_le_pow_right (by omega) hrj))
    rw [baseDigit_eq_zero_of_lt hlt] at hj; omega
  have hsplit : 2 ^ r - 1 = (2 ^ j - 1) + (2 ^ (r - j) - 1) * 2 ^ j := by
    have hpow : 2 ^ r = 2 ^ (r - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjr.le]
    have h1 := Nat.one_le_pow j 2 (by omega); have h2 := Nat.one_le_pow (r - j) 2 (by omega)
    have : (2 ^ j - 1) + ((2 ^ (r - j) - 1) * 2 ^ j + 1) = 2 ^ (r - j) * 2 ^ j := by
      zify [h1, h2]; ring
    omega
  have hdiv : (2 ^ r - 1) / 2 ^ j = 2 ^ (r - j) - 1 := by
    rw [hsplit, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (by have := Nat.one_le_pow j 2 (by omega); omega), zero_add]
  have hev : 2 ^ (r - j) = 2 * 2 ^ (r - j - 1) := by
    conv_lhs => rw [show r - j = (r - j - 1) + 1 by omega, pow_succ']
  have := Nat.one_le_pow (r - j - 1) 2 (by omega); rw [baseDigit_def, hdiv, hev]; omega

private lemma even_choose_two_pow_succ_two_pow_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Even ((2 ^ (ℓ + 1)).choose (2 ^ ℓ + 1)) := by
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  exact (exists_eq_two_pow_iff_forall_even_choose (by rw [pow_succ']; omega)).mp ⟨ℓ + 1, rfl⟩
    (2 ^ ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by rw [pow_succ']; omega⟩)

private lemma even_choose_two_pow_succ_add_one_two_pow_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Even ((2 ^ (ℓ + 1) + 1).choose (2 ^ ℓ + 1)) := by
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  rw [even_iff_two_dvd,
    dvd_choose_iff_exists_baseDigit_lt Nat.prime_two (by rw [pow_succ']; omega)]
  refine ⟨ℓ, ?_⟩
  have hdiv1 : (2 ^ (ℓ + 1) + 1) / 2 ^ ℓ = 2 := by
    rw [pow_succ', add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hdiv2 : (2 ^ ℓ + 1) / 2 ^ ℓ = 1 := by
    rw [show 2 ^ ℓ + 1 = 1 + 1 * 2 ^ ℓ by ring, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (by omega), zero_add]
  simp [baseDigit_def, hdiv1, hdiv2]

private lemma even_choose_two_pow_succ_two_pow {ℓ : ℕ} :
    Even ((2 ^ (ℓ + 1)).choose (2 ^ ℓ)) := by
  have h1 := Nat.one_le_pow ℓ 2 (by omega)
  exact (exists_eq_two_pow_iff_forall_even_choose (by rw [pow_succ']; omega)).mp ⟨ℓ + 1, rfl⟩
    (2 ^ ℓ) (Finset.mem_Icc.mpr ⟨h1, by rw [pow_succ']; omega⟩)

private lemma odd_choose_two_pow_add_lt {ℓ s : ℕ} (hs : s < 2 ^ ℓ) :
    Odd ((2 ^ ℓ + s).choose s) := by
  rw [odd_choose_iff_forall_bit_imp (Nat.le_add_left _ _)]; intro j hj
  have hjℓ : j < ℓ := by
    by_contra! hℓj
    rw [baseDigit_eq_zero_of_lt (hs.trans_le (Nat.pow_le_pow_right (by omega) hℓj))] at hj; omega
  have hpow : 2 ^ ℓ = (2 * 2 ^ (ℓ - 1 - j)) * 2 ^ j := by
    calc 2 ^ ℓ = 2 ^ ((ℓ - 1 - j) + 1 + j) := by congr 1; omega
      _ = 2 ^ (ℓ - 1 - j) * 2 * 2 ^ j := by rw [pow_add, pow_succ]
      _ = (2 * 2 ^ (ℓ - 1 - j)) * 2 ^ j := by ring
  rw [baseDigit_def, show (2 ^ ℓ + s) / 2 ^ j = s / 2 ^ j + 2 * 2 ^ (ℓ - 1 - j) by
    rw [hpow, add_comm, Nat.add_mul_div_right _ _ (by positivity)], Nat.add_mul_mod_self_left]
  simpa [baseDigit_def] using hj

private lemma even_choose_two_pow_add_pred {ℓ s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < 2 ^ ℓ) :
    Even ((2 ^ ℓ + (s - 1)).choose s) := by
  rw [even_iff_two_dvd, dvd_choose_iff_exists_baseDigit_lt Nat.prime_two (by omega)]
  obtain ⟨q, c, hqc⟩ := exists_two_pow_mul_odd hs1
  have hqℓ : q < ℓ := by
    by_contra! hℓq
    have : 2 ^ ℓ ≤ s := (Nat.pow_le_pow_right (by omega) hℓq).trans
      (hqc.symm ▸ Nat.le_mul_of_pos_right _ (by omega))
    omega
  refine ⟨q, ?_⟩
  have hdiv_s : s / 2 ^ q = 2 * c + 1 := by
    rw [hqc, mul_comm (2 ^ q) _, Nat.mul_div_cancel _ (by positivity)]
  have hpow_q : 2 ^ ℓ = (2 * 2 ^ (ℓ - 1 - q)) * 2 ^ q := by
    calc 2 ^ ℓ = 2 ^ ((ℓ - 1 - q) + 1 + q) := by congr 1; omega
      _ = 2 ^ (ℓ - 1 - q) * 2 * 2 ^ q := by rw [pow_add, pow_succ]
      _ = (2 * 2 ^ (ℓ - 1 - q)) * 2 ^ q := by ring
  have hs_pred : s - 1 = (2 ^ q - 1) + (2 * c) * 2 ^ q := by
    have := Nat.one_le_pow q 2 (by omega)
    have : s = 2 ^ q + (2 * c) * 2 ^ q := by rw [hqc]; ring
    omega
  have hdiv_top : (2 ^ ℓ + (s - 1)) / 2 ^ q = 2 * (2 ^ (ℓ - 1 - q) + c) := by
    rw [show 2 ^ ℓ + (s - 1) = (2 ^ q - 1) + (2 * (2 ^ (ℓ - 1 - q) + c)) * 2 ^ q by
      rw [hpow_q, hs_pred]; ring, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (by have := Nat.one_le_pow q 2 (by omega); omega), zero_add]
  rw [baseDigit_def, baseDigit_def, hdiv_top, hdiv_s, Nat.mul_mod_right]; omega

/-- **Mod-`2` Rank of `W_{2 ^ ℓ + 1, 2 ^ (ℓ + 1) + 1}`** for `1 ≤ ℓ` and
`3 * 2 ^ ℓ + 2 ≤ Fintype.card V`. -/
theorem rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one_succ
    {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hv : 3 * 2 ^ ℓ + 2 ≤ Fintype.card V) :
    (subsetIncidenceMatrix (ZMod 2) V (2 ^ ℓ + 1) (2 ^ (ℓ + 1) + 1)).rank =
      (Fintype.card V).choose (2 ^ ℓ + 1) - Fintype.card V := by
  let v := Fintype.card V
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  rw [rank_subsetIncidenceMatrix_zmod 2 (by rw [pow_succ']; omega) (by rw [pow_succ']; omega)]
  change (∑ i ∈ (Finset.range (2 ^ ℓ + 2)).filter
      (fun i ↦ ¬ 2 ∣ (2 ^ (ℓ + 1) + 1 - i).choose (2 ^ ℓ + 1 - i)),
    ballotDiff v i) = v.choose (2 ^ ℓ + 1) - v
  have hfilt : (Finset.range (2 ^ ℓ + 2)).filter
      (fun i ↦ ¬ 2 ∣ (2 ^ (ℓ + 1) + 1 - i).choose (2 ^ ℓ + 1 - i)) =
      Finset.Icc 2 (2 ^ ℓ + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, ← even_iff_two_dvd,
      Nat.not_even_iff_odd]
    refine ⟨fun ⟨hi, hodd⟩ ↦ ⟨?_, by omega⟩, fun ⟨hi2, hi_le⟩ ↦ ⟨by omega, ?_⟩⟩
    · by_contra! hi2; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact (Nat.not_even_iff_odd.mpr hodd)
          (by simpa using even_choose_two_pow_succ_add_one_two_pow_add_one hℓ)
      · exact (Nat.not_even_iff_odd.mpr hodd)
          (by simpa using even_choose_two_pow_succ_two_pow (ℓ := ℓ))
    · rw [show 2 ^ (ℓ + 1) + 1 - i = 2 ^ ℓ + (2 ^ ℓ + 1 - i) by rw [pow_succ']; omega]
      exact odd_choose_two_pow_add_lt (by omega)
  have hsum_all := sum_ballotDiff (v := v) (t := 2 ^ ℓ + 1) (by omega)
  have hsplit_range : Finset.range (2 ^ ℓ + 2) = {0, 1} ∪ Finset.Icc 2 (2 ^ ℓ + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [hsplit_range, Finset.sum_union (by rw [Finset.disjoint_left]; simp)] at hsum_all
  have h01 : ∑ i ∈ ({0, 1} : Finset ℕ), ballotDiff v i = v := by
    rw [Finset.sum_pair (by omega), ballotDiff_zero, ballotDiff_succ, Nat.choose_one_right,
      Nat.choose_zero_right]; omega
  rw [hfilt]; omega

/-- **Mod-`2` Rank of `W_{2 ^ ℓ + 1, 2 ^ (ℓ + 1)}`** for `1 ≤ ℓ` and
`3 * 2 ^ ℓ + 1 ≤ Fintype.card V`. -/
theorem rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one
    {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hv : 3 * 2 ^ ℓ + 1 ≤ Fintype.card V) :
    (subsetIncidenceMatrix (ZMod 2) V (2 ^ ℓ + 1) (2 ^ (ℓ + 1))).rank =
      Fintype.card V - 1 + (Fintype.card V).choose (2 ^ ℓ + 1) -
        (Fintype.card V).choose (2 ^ ℓ) := by
  let v := Fintype.card V
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  rw [rank_subsetIncidenceMatrix_zmod 2 (by rw [pow_succ']; omega) (by rw [pow_succ']; omega)]
  change (∑ i ∈ (Finset.range (2 ^ ℓ + 2)).filter
      (fun i ↦ ¬ 2 ∣ (2 ^ (ℓ + 1) - i).choose (2 ^ ℓ + 1 - i)),
    ballotDiff v i) = v - 1 + v.choose (2 ^ ℓ + 1) - v.choose (2 ^ ℓ)
  have hfilt : (Finset.range (2 ^ ℓ + 2)).filter
      (fun i ↦ ¬ 2 ∣ (2 ^ (ℓ + 1) - i).choose (2 ^ ℓ + 1 - i)) = {1, 2 ^ ℓ + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      ← even_iff_two_dvd, Nat.not_even_iff_odd]
    refine ⟨fun ⟨hi, hodd⟩ ↦ ?_, ?_⟩
    · by_contra! hne; rcases (by omega : i = 0 ∨ (2 ≤ i ∧ i ≤ 2 ^ ℓ)) with rfl | ⟨hi2, hi_le⟩
      · exact (Nat.not_even_iff_odd.mpr hodd)
          (by simpa using even_choose_two_pow_succ_two_pow_add_one hℓ)
      · rw [show 2 ^ (ℓ + 1) - i = 2 ^ ℓ + (2 ^ ℓ + 1 - i - 1) by rw [pow_succ']; omega] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) (even_choose_two_pow_add_pred (by omega) (by omega))
    · rintro (rfl | rfl)
      · exact ⟨by omega, odd_choose_two_pow_sub_one (r := ℓ + 1) (by rw [pow_succ']; omega)⟩
      · simp
  have hle_ch : v.choose (2 ^ ℓ) ≤ v.choose (2 ^ ℓ + 1) := by
    have h1 : v.choose (2 ^ ℓ) * (2 ^ ℓ + 1) ≤ v.choose (2 ^ ℓ) * (v - 2 ^ ℓ) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.choose_succ_right_eq v (2 ^ ℓ)] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  rw [hfilt, Finset.sum_pair (by omega), ballotDiff_succ, ballotDiff_succ, Nat.choose_one_right,
    Nat.choose_zero_right]; omega

private def vertexStarVec {V : Type*} [DecidableEq V] (h : ℕ) (a : V) :
    Set.powersetCard V h → ZMod 2 := fun X ↦ if a ∈ (X : Finset V) then 1 else 0

private lemma card_powersetCard_containing_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {h k : ℕ} (hh : 1 ≤ h) {K : Finset V} (hK : K.card = k) {a : V} (ha : a ∈ K) :
    (Finset.univ.filter fun X : Set.powersetCard V h ↦
      a ∈ (X : Finset V) ∧ (X : Finset V) ⊆ K).card = (k - 1).choose (h - 1) := by
  have hbij : (Finset.univ.filter fun X : Set.powersetCard V h ↦
      a ∈ (X : Finset V) ∧ (X : Finset V) ⊆ K).card =
      ((K.erase a).powersetCard (h - 1)).card := by
    refine Finset.card_bij (fun X _ ↦ (X : Finset V).erase a) ?_ ?_ ?_
    · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hX.2,
        by rw [Finset.card_erase_of_mem hX.1, Set.powersetCard.card_eq X]⟩
    · intro X₁ hX₁ X₂ hX₂ hEq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX₁ hX₂
      exact Subtype.ext (by rw [← Finset.insert_erase hX₁.1, ← Finset.insert_erase hX₂.1, hEq])
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      have haS : a ∉ S := fun hm ↦ (Finset.notMem_erase a K) (hS.1 hm)
      have hcardS : (insert a S).card = h := by rw [Finset.card_insert_of_notMem haS, hS.2]; omega
      refine ⟨⟨insert a S, Set.powersetCard.mem_iff.mpr hcardS⟩, ?_, Finset.erase_insert haS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a S,
        Finset.insert_subset ha (hS.1.trans (Finset.erase_subset a K))⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha, hK]

private lemma vecMul_vertexStarVec_subsetIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {h k : ℕ} (hh : 1 ≤ h) (a : V) (K : Set.powersetCard V k) :
    (vertexStarVec h a ᵥ* subsetIncidenceMatrix (ZMod 2) V h k) K =
      if a ∈ (K : Finset V) then (((k - 1).choose (h - 1) : ℕ) : ZMod 2) else 0 := by
  simp only [Matrix.vecMul, dotProduct, vertexStarVec, subsetIncidenceMatrix_apply,
    ite_one_zero_mul, Finset.sum_boole]
  split_ifs with haK
  · rw [card_powersetCard_containing_vertex hh (Set.powersetCard.card_eq K) haK]
  · exact congrArg Nat.cast (Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨haX, hXK⟩ ↦ haK (hXK haX)))

private lemma eq_empty_or_univ_of_forall_even_inter {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm1 : 1 ≤ m) (hmv : m + 1 ≤ Fintype.card V) {A : Finset V}
    (heven : ∀ F : Set.powersetCard V m, Even (A ∩ (F : Finset V)).card) :
    A = ∅ ∨ A = Finset.univ := by
  by_contra! hne; obtain ⟨u, huA⟩ := hne.1
  obtain ⟨w, hwA⟩ : ∃ w, w ∉ A := by
    by_contra! hall; exact hne.2 (Finset.eq_univ_iff_forall.mpr hall)
  have huw : u ≠ w := fun h ↦ hwA (h ▸ huA)
  have hrem_card : m - 1 ≤ ((Finset.univ.erase u).erase w).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem_card
  have huS : u ∉ S := fun hm ↦ (Finset.mem_erase.mp (Finset.erase_subset w _ (hSsub hm))).1 rfl
  have hwS : w ∉ S := fun hm ↦ (Finset.notMem_erase w _) (hSsub hm)
  have hF₁_card : (insert u S).card = m := by rw [Finset.card_insert_of_notMem huS, hScard]; omega
  have hF₂_card : (insert w S).card = m := by rw [Finset.card_insert_of_notMem hwS, hScard]; omega
  have hev₁ := heven ⟨insert u S, Set.powersetCard.mem_iff.mpr hF₁_card⟩
  have hev₂ := heven ⟨insert w S, Set.powersetCard.mem_iff.mpr hF₂_card⟩
  have hinter₁ : A ∩ insert u S = insert u (A ∩ S) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]; grind
  have hinter₂ : A ∩ insert w S = A ∩ S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hxA, hxw⟩ ↦ ⟨hxA, hxw.resolve_left fun hEq ↦ hwA (hEq ▸ hxA)⟩,
      fun ⟨hxA, hxS⟩ ↦ ⟨hxA, Or.inr hxS⟩⟩
  rw [hinter₁, Finset.card_insert_of_notMem (fun hm ↦ huS (Finset.mem_inter.mp hm).2)] at hev₁
  rw [hinter₂] at hev₂; obtain ⟨q₁, hq₁⟩ := hev₁; obtain ⟨q₂, hq₂⟩ := hev₂; omega

private lemma sum_vertexStarVec_apply {V : Type*} [DecidableEq V] {h : ℕ}
    (A : Finset V) (X : Set.powersetCard V h) :
    (∑ a ∈ A, vertexStarVec h a) X = (((A ∩ (X : Finset V)).card : ℕ) : ZMod 2) := by
  simp only [Finset.sum_apply, vertexStarVec, Finset.sum_boole]; congr 2

private lemma ker_inter_two_pow_add_one_eq_zero_or_ones {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hv : 3 * 2 ^ ℓ + 2 ≤ Fintype.card V)
    {u : Set.powersetCard V (2 ^ ℓ + 1) → ZMod 2}
    (hk₀ : u ᵥ* subsetIncidenceMatrix (ZMod 2) V (2 ^ ℓ + 1) (2 ^ (ℓ + 1)) = 0)
    (hk₁ : u ᵥ* subsetIncidenceMatrix (ZMod 2) V (2 ^ ℓ + 1) (2 ^ (ℓ + 1) + 1) = 0) :
    u = 0 ∨ u = fun _ ↦ 1 := by
  let h := 2 ^ ℓ + 1; let k₀ := 2 ^ (ℓ + 1); let k₁ := 2 ^ (ℓ + 1) + 1
  let W₁ := subsetIncidenceMatrix (ZMod 2) V h k₁
  let W₀ := subsetIncidenceMatrix (ZMod 2) V h k₀
  have hpow2 : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
  have hh1 : 1 ≤ h := by omega
  have hv_ker : ∀ a : V, vertexStarVec h a ∈ LinearMap.ker W₁.vecMulLinear := by
    intro a; change vertexStarVec h a ᵥ* W₁ = 0; ext K
    rw [vecMul_vertexStarVec_subsetIncidenceMatrix hh1 a K, Pi.zero_apply]
    split_ifs with haK
    · have hev : Even ((k₁ - 1).choose (h - 1)) := by
        simpa [h, k₁] using even_choose_two_pow_succ_two_pow (ℓ := ℓ)
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hev)
    · rfl
  have hv_li : LinearIndependent (ZMod 2) (fun a : V ↦ vertexStarVec h a) := by
    rw [Fintype.linearIndependent_iff]; intro c hc a
    let A : Finset V := Finset.univ.filter fun x ↦ c x = 1
    have hsum_eq : ∑ x : V, c x • vertexStarVec h x = ∑ x ∈ A, vertexStarVec h x := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases zmod_two_eq_zero_or_one (c x) with hx | hx <;> simp [hx]
    rw [hsum_eq] at hc
    have heven_h : ∀ X : Set.powersetCard V h, Even (A ∩ (X : Finset V)).card := fun X ↦ by
      have hX := congrFun hc X
      rwa [sum_vertexStarVec_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
        at hX
    rcases eq_empty_or_univ_of_forall_even_inter hh1 (by omega : h + 1 ≤ Fintype.card V) heven_h
      with hA0 | hAuniv
    · rcases zmod_two_eq_zero_or_one (c a) with h0 | h1
      · exact h0
      · exact False.elim
          (Finset.notMem_empty a (hA0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩))
    · obtain ⟨X₀, _, hX₀_card⟩ := Finset.exists_subset_card_eq
        (s := Finset.univ (α := V)) (n := h) (by rw [Finset.card_univ]; omega)
      have hev₀ := heven_h ⟨X₀, Set.powersetCard.mem_iff.mpr hX₀_card⟩
      rw [hAuniv, Finset.univ_inter, hX₀_card] at hev₀
      have hodd_h : Odd h := ⟨2 ^ (ℓ - 1), by
        change 2 ^ ℓ + 1 = 2 * 2 ^ (ℓ - 1) + 1
        rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]⟩
      exact False.elim ((Nat.not_even_iff_odd.mpr hodd_h) hev₀)
  let vKer : V → LinearMap.ker W₁.vecMulLinear := fun a ↦ ⟨vertexStarVec h a, hv_ker a⟩
  have hvKer_li : LinearIndependent (ZMod 2) vKer := by
    have hcomp : Submodule.subtype (LinearMap.ker W₁.vecMulLinear) ∘ vKer =
        fun a : V ↦ vertexStarVec h a := rfl
    exact LinearIndependent.of_comp (Submodule.subtype _) (hcomp ▸ hv_li)
  have hfinrank_ker : Module.finrank (ZMod 2) (LinearMap.ker W₁.vecMulLinear) = Fintype.card V := by
    rw [finrank_ker_vecMulLinear_zmod_two W₁, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
      Nat.card_eq_fintype_card, rank_subsetIncidenceMatrix_zmod_two_two_pow_add_one_succ hℓ hv]
    have := le_choose_of_pos_lt (n := Fintype.card V) (a := 2 ^ ℓ + 1) (by omega) (by omega)
    dsimp only [h]; omega
  have hspan_top : Submodule.span (ZMod 2) (Set.range vKer) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hvKer_li).trans hfinrank_ker.symm)
  have hu_mem : (⟨u, hk₁⟩ : LinearMap.ker W₁.vecMulLinear) ∈
      Submodule.span (ZMod 2) (Set.range vKer) := by rw [hspan_top]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (R := ZMod 2).mp hu_mem
  let A : Finset V := Finset.univ.filter fun a ↦ c a = 1
  have hu_sum : u = ∑ a ∈ A, vertexStarVec h a := by
    have hcoe_sum : ∀ s : Finset V,
        ((∑ a ∈ s, c a • vKer a : LinearMap.ker W₁.vecMulLinear) : _ → ZMod 2) =
          ∑ a ∈ s, c a • vertexStarVec h a := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, ih]; rfl
    have hc_val : ∑ a : V, c a • vertexStarVec h a = u :=
      (hcoe_sum Finset.univ).symm.trans (congrArg Subtype.val hc)
    rw [← hc_val, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (c a) with ha | ha <;> simp [ha]
  have heven_k₀ : ∀ F : Set.powersetCard V k₀, Even (A ∩ (F : Finset V)).card := by
    intro F; have hF := congrFun hk₀ F; rw [hu_sum] at hF
    have hsum_vecMul : (∑ a ∈ A, vertexStarVec h a) ᵥ* W₀ =
        ∑ a ∈ A, (vertexStarVec h a ᵥ* W₀) := by
      induction A using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_vecMul, ih]
    rw [hsum_vecMul, Finset.sum_apply, Pi.zero_apply] at hF
    have hodd_c : (((k₀ - 1).choose (h - 1) : ℕ) : ZMod 2) = 1 := by
      obtain ⟨m, hm⟩ : Odd ((k₀ - 1).choose (h - 1)) := by
        simpa [h, k₀] using odd_choose_two_pow_sub_one (r := ℓ + 1) (b := 2 ^ ℓ)
          (by rw [pow_succ']; omega)
      rw [hm, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right 2 m), zero_add,
        Nat.cast_one]
    have hterm_F : ∀ a ∈ A, (vertexStarVec h a ᵥ* W₀) F =
        if a ∈ (F : Finset V) then (1 : ZMod 2) else 0 := fun a _ ↦ by
      rw [vecMul_vertexStarVec_subsetIncidenceMatrix hh1 a F, hodd_c]
    rw [Finset.sum_congr rfl hterm_F, Finset.sum_boole] at hF
    have hinter_eq : (A.filter fun a ↦ a ∈ (F : Finset V)) = A ∩ (F : Finset V) := by
      ext a; simp [Finset.mem_inter]
    rwa [hinter_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at hF
  rcases eq_empty_or_univ_of_forall_even_inter
    (by rw [show k₀ = 2 ^ (ℓ + 1) from rfl, pow_succ']; omega : 1 ≤ k₀)
    (by rw [show k₀ = 2 ^ (ℓ + 1) from rfl, pow_succ']; omega : k₀ + 1 ≤ Fintype.card V)
    heven_k₀ with hA0 | hAuniv
  · exact Or.inl (by rw [hu_sum, hA0, Finset.sum_empty])
  · right; ext X
    rw [hu_sum, hAuniv, sum_vertexStarVec_apply, Finset.univ_inter, Set.powersetCard.card_eq X,
      Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 2 (by omega)), zero_add,
      Nat.cast_one]

/-- **Equality up to Complementation for `(2 ^ ℓ + 1)`-Uniform Hypergraphs from Induced Edge Counts
(Finite Form)**. -/
theorem isEqUpToCompl_of_two_pow_add_one_induce_size {α : Type*} {ℓ : ℕ}
    {H H' : Hypergraph α} (hℓ : 1 ≤ ℓ) (hV : V(H).Finite) (hVV' : V(H) = V(H'))
    (hH : H.IsUniform (2 ^ ℓ + 1)) (hH' : H'.IsUniform (2 ^ ℓ + 1))
    (hv : 3 * 2 ^ ℓ + 2 ≤ V(H).ncard)
    (hsize : ∀ k ∈ ({2 ^ (ℓ + 1), 2 ^ (ℓ + 1) + 1} : Set ℕ),
      ∀ K ∈ kSubsetsOn V(H) k,
        (H.induce K).size = (H'.induce K).size ∨
          (H.induce K).size + (H'.induce K).size = k.choose (2 ^ ℓ + 1)) :
    IsEqUpToCompl (2 ^ ℓ + 1) H H' := by
  classical
  have : Fintype ↥V(H) := hV.fintype
  have hv_card : 3 * 2 ^ ℓ + 2 ≤ Fintype.card ↥V(H) := by rwa [fintypeCard_coe_eq_ncard]
  let u := edgeIndVec (ZMod 2) V(H) (2 ^ ℓ + 1) H - edgeIndVec (ZMod 2) V(H) (2 ^ ℓ + 1) H'
  have hu_ker : ∀ k ∈ ({2 ^ (ℓ + 1), 2 ^ (ℓ + 1) + 1} : Set ℕ), Even (k.choose (2 ^ ℓ + 1)) →
      u ᵥ* subsetIncidenceMatrix (ZMod 2) ↥V(H) (2 ^ ℓ + 1) k = 0 := by
    intro k hk_mem hev; ext K'
    obtain ⟨⟨K, hK⟩, rfl⟩ := (kSubsetsOnEquivPowersetCard V(H) k).surjective K'
    rw [Matrix.sub_vecMul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
      vecMul_subsetIncidenceMatrix_edgeIndVec (ZMod 2) V(H) rfl hH hK,
      vecMul_subsetIncidenceMatrix_edgeIndVec (ZMod 2) V(H) hVV'.symm hH' hK,
      ZMod.natCast_eq_natCast_iff']
    obtain ⟨m, hm⟩ := hev; rcases hsize k hk_mem K hK with hEq | hAdd <;> omega
  exact isEqUpToCompl_of_edgeIndVec_zmod_two_sub_eq hVV' hH hH'
    (ker_inter_two_pow_add_one_eq_zero_or_ones hℓ hv_card
      (hu_ker (2 ^ (ℓ + 1)) (by simp) (even_choose_two_pow_succ_two_pow_add_one hℓ))
      (hu_ker (2 ^ (ℓ + 1) + 1) (by simp) (even_choose_two_pow_succ_add_one_two_pow_add_one hℓ)))

/-- **Equality up to Complementation for `(2 ^ ℓ + 1)`-Uniform Hypergraphs from Induced Edge Counts
(General `encard` Form)**. -/
theorem isEqUpToCompl_of_two_pow_add_one_induce_size_encard {α : Type*} {ℓ : ℕ}
    {H H' : Hypergraph α} (hℓ : 1 ≤ ℓ) (hVV' : V(H) = V(H'))
    (hH : H.IsUniform (2 ^ ℓ + 1)) (hH' : H'.IsUniform (2 ^ ℓ + 1))
    (hv : (3 * 2 ^ ℓ + 2 : ℕ∞) ≤ V(H).encard)
    (hsize : ∀ k ∈ ({2 ^ (ℓ + 1), 2 ^ (ℓ + 1) + 1} : Set ℕ),
      ∀ K ∈ kSubsetsOn V(H) k,
        (H.induce K).size = (H'.induce K).size ∨
          (H.induce K).size + (H'.induce K).size = k.choose (2 ^ ℓ + 1)) :
    IsEqUpToCompl (2 ^ ℓ + 1) H H' := by
  rcases V(H).finite_or_infinite with hfin | hinf
  · have hcast : ((3 * 2 ^ ℓ + 2 : ℕ) : ℕ∞) = (3 * 2 ^ ℓ + 2 : ℕ∞) := by push_cast; rfl
    rw [← hcast, ← hfin.cast_ncard_eq, Nat.cast_le] at hv
    exact isEqUpToCompl_of_two_pow_add_one_induce_size hℓ hfin hVV' hH hH' hv hsize
  · by_contra hne
    obtain ⟨F, hFV, hFfin, hFcard, hneF⟩ :=
      exists_finite_subset_not_isEqUpToCompl_le_succ hVV' hH hH' hne
    have hpos := Nat.one_le_pow ℓ 2 (by omega)
    obtain ⟨W, hFW, hWV, hWfin, hWcard⟩ := exists_finite_superset_ncard_eq_of_infinite hinf hFV
      hFfin (by omega : F.ncard ≤ 3 * 2 ^ ℓ + 2)
    have heqW := isEqUpToCompl_of_two_pow_add_one_induce_size hℓ
      (by rwa [induce_vertexSet_of_subset hWV])
      (by rw [induce_vertexSet_of_subset hWV, induce_vertexSet_of_subset (hVV' ▸ hWV)])
      (isUniform_induce hH W) (isUniform_induce hH' W)
      (by rw [induce_vertexSet_of_subset hWV, hWcard]) fun k hk_mem K hK ↦ by
        rw [induce_vertexSet_of_subset hWV] at hK
        rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hK.1]
        exact hsize k hk_mem K (kSubsetsOn_mono hWV k hK)
    have heqF := heqW.induce (by rwa [induce_vertexSet_of_subset hWV] : F ⊆ V(H.induce W))
    rw [induce_induce, induce_induce, Set.inter_eq_right.mpr hFW] at heqF
    exact hneF heqF

/-- **Repaired `(2 ^ ℓ + 1)`-Uniform Hypomorphy Reconstruction Bound**: for `1 ≤ ℓ`, any two
`(2 ^ ℓ + 1)`-uniform hypergraphs `H` and `H'` with `(2 ^ (ℓ + 2) + 1 : ℕ∞) ≤ V(H).encard` that are
`(2 ^ (ℓ + 1) + 1)`-hypomorphic up to complementation are equal up to complementation. -/
theorem isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl {α : Type*} {ℓ : ℕ}
    {H H' : Hypergraph α} (hℓ : 1 ≤ ℓ)
    (hH : H.IsUniform (2 ^ ℓ + 1)) (hH' : H'.IsUniform (2 ^ ℓ + 1))
    (hv : (2 ^ (ℓ + 2) + 1 : ℕ∞) ≤ V(H).encard)
    (hhyp : IsKHypomorphicUpToCompl (2 ^ ℓ + 1) (2 ^ (ℓ + 1) + 1) H H') :
    IsEqUpToCompl (2 ^ ℓ + 1) H H' := by
  have hv_down : (2 * (2 ^ (ℓ + 1) + 1) - 1 : ℕ∞) ≤ V(H).encard := by
    have hnat : 2 * (2 ^ (ℓ + 1) + 1) - 1 = 2 ^ (ℓ + 2) + 1 := by
      rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, pow_succ']; omega
    calc (2 * (2 ^ (ℓ + 1) + 1) - 1 : ℕ∞)
        = (2 * ((2 ^ (ℓ + 1) + 1 : ℕ) : ℕ∞) - 1 : ℕ∞) := by push_cast; rfl
      _ = ((2 * (2 ^ (ℓ + 1) + 1) - 1 : ℕ) : ℕ∞) := by rw [ENat.natCast_sub, Nat.cast_mul]; rfl
      _ = (2 ^ (ℓ + 2) + 1 : ℕ∞) := by rw [hnat]; push_cast; rfl
      _ ≤ V(H).encard := hv
  have hhyp₀ : IsKHypomorphicUpToCompl (2 ^ ℓ + 1) (2 ^ (ℓ + 1)) H H' :=
    hhyp.mono_of_encard hH hH' hv_down (Nat.le_succ _)
  have hv_ind : (3 * 2 ^ ℓ + 2 : ℕ∞) ≤ V(H).encard := by
    have hle_nat : 3 * 2 ^ ℓ + 2 ≤ 2 ^ (ℓ + 2) + 1 := by
      have := Nat.one_le_pow ℓ 2 (by omega)
      rw [show ℓ + 2 = ℓ + 1 + 1 by rfl, pow_succ', pow_succ']; omega
    calc (3 * 2 ^ ℓ + 2 : ℕ∞) = ((3 * 2 ^ ℓ + 2 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((2 ^ (ℓ + 2) + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hle_nat
      _ = (2 ^ (ℓ + 2) + 1 : ℕ∞) := by push_cast; rfl
      _ ≤ V(H).encard := hv
  refine isEqUpToCompl_of_two_pow_add_one_induce_size_encard hℓ hhyp.1 hH hH' hv_ind ?_
  intro k hk_mem K hK
  have hVK' : V(H'.induce K) = K := induce_vertexSet_of_subset (hhyp.1 ▸ hK.1)
  have hfinK' : V(H'.induce K).Finite := by rw [hVK']; exact hK.2.1
  rcases hk_mem with rfl | rfl
  · have hiso := (hhyp₀.2 K hK).size_eq_or_add_eq_choose hfinK' (isUniform_induce hH' K)
    rwa [hVK', hK.2.2] at hiso
  · have hiso := (hhyp.2 K hK).size_eq_or_add_eq_choose hfinK' (isUniform_induce hH' K)
    rwa [hVK', hK.2.2] at hiso

/-- Finite-vertex specialization of `isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl`. -/
theorem isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl_of_finite {α : Type*} {ℓ : ℕ}
    {H H' : Hypergraph α} (hℓ : 1 ≤ ℓ) (hV : V(H).Finite)
    (hH : H.IsUniform (2 ^ ℓ + 1)) (hH' : H'.IsUniform (2 ^ ℓ + 1))
    (hv : 2 ^ (ℓ + 2) + 1 ≤ V(H).ncard)
    (hhyp : IsKHypomorphicUpToCompl (2 ^ ℓ + 1) (2 ^ (ℓ + 1) + 1) H H') :
    IsEqUpToCompl (2 ^ ℓ + 1) H H' := by
  refine isEqUpToCompl_of_two_pow_add_one_isKHypomorphicUpToCompl hℓ hH hH' ?_ hhyp
  calc (2 ^ (ℓ + 2) + 1 : ℕ∞) = ((2 ^ (ℓ + 2) + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (V(H).ncard : ℕ∞) := Nat.cast_le.mpr hv
    _ = V(H).encard := hV.cast_ncard_eq

end TwoPowAddOneUniformity

end Papers.arxiv_1501_05181
