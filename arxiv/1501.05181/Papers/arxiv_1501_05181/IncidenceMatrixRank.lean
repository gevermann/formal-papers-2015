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

public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Subset Incidence Matrices and Wilson's Rank Formula

This module defines the `t`-versus-`k` subset incidence matrix `W_{t, k}`
(`subsetIncidenceMatrix`) and proves R. M. Wilson's rank formula
(`rank_subsetIncidenceMatrix_field`, used by `Papers.«arxiv-1501.05181».IncidenceMatrices`) via
ballot `i`-sets and signed-cube vectors for Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to
complementation* (`arXiv:1501.05181v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1501.05181».subsetIncidenceMatrix`: the `0`-`1` matrix `W_{t, k}` indexed by
  `Set.powersetCard V t` and `Set.powersetCard V k`.
- `Papers.«arxiv-1501.05181».powersetCardEquiv`,
  `Papers.«arxiv-1501.05181».reindex_subsetIncidenceMatrix`,
  `Papers.«arxiv-1501.05181».subsetIncidenceMatrix_mul`.
- `Papers.«arxiv-1501.05181».ballotDiff`, `Papers.«arxiv-1501.05181».sum_ballotDiff`,
  `Papers.«arxiv-1501.05181».rank_subsetIncidenceMatrix_field`: Wilson's general field rank
  formula for `W_{t, k}`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 180–184 and
Theorem `\label{thm Wilson}`, line 216).
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_1501_05181

/-! ### 1. Subset Incidence Matrices `W_{t, k}` -/

section SubsetIncidenceMatrix

/-- The `t`-versus-`k` subset incidence matrix `W_{t, k}` over `R` on a vertex type `V`, with rows
indexed by `Set.powersetCard V t` and columns indexed by `Set.powersetCard V k`, having entry `1`
if `T ⊆ K` and `0` otherwise. -/
def subsetIncidenceMatrix (R : Type*) [Semiring R] (V : Type*) [DecidableEq V] (t k : ℕ) :
    Matrix (Set.powersetCard V t) (Set.powersetCard V k) R :=
  fun T K ↦ if (T : Finset V) ⊆ (K : Finset V) then 1 else 0

/-- Explicit unfolding of `subsetIncidenceMatrix`. -/
theorem subsetIncidenceMatrix_def (R : Type*) [Semiring R] (V : Type*) [DecidableEq V] (t k : ℕ) :
    subsetIncidenceMatrix R V t k =
      fun (T : Set.powersetCard V t) (K : Set.powersetCard V k) ↦
        if (T : Finset V) ⊆ (K : Finset V) then (1 : R) else 0 := by
  rfl

@[simp, grind =]
theorem subsetIncidenceMatrix_apply (R : Type*) [Semiring R] (V : Type*) [DecidableEq V] (t k : ℕ)
    (T : Set.powersetCard V t) (K : Set.powersetCard V k) :
    subsetIncidenceMatrix R V t k T K = if (T : Finset V) ⊆ (K : Finset V) then 1 else 0 := by
  rfl

/-- Applying a semiring homomorphism entrywise commutes with `subsetIncidenceMatrix`. -/
theorem map_subsetIncidenceMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (V : Type*) [DecidableEq V] (t k : ℕ) :
    (subsetIncidenceMatrix R V t k).map f = subsetIncidenceMatrix S V t k := by
  ext T K
  simp only [Matrix.map_apply, subsetIncidenceMatrix_apply]
  split_ifs <;> simp

/-- Equivalence induced on `Set.powersetCard` by a bijection of ground types. -/
def powersetCardEquiv {V W : Type*} (e : V ≃ W) (n : ℕ) :
    Set.powersetCard V n ≃ Set.powersetCard W n where
  toFun s := Set.powersetCard.map n e.toEmbedding s
  invFun s := Set.powersetCard.map n e.symm.toEmbedding s
  left_inv s := by
    ext x
    simp
  right_inv s := by
    ext y
    simp

/-- Underlying `Finset` of `powersetCardEquiv e n s`. -/
@[simp, grind =]
theorem powersetCardEquiv_val {V W : Type*} (e : V ≃ W) (n : ℕ) (s : Set.powersetCard V n) :
    (powersetCardEquiv e n s : Finset W) = (s : Finset V).map e.toEmbedding := by
  rfl

@[simp, grind =]
theorem powersetCardEquiv_symm_val {V W : Type*} (e : V ≃ W) (n : ℕ) (s : Set.powersetCard W n) :
    ((powersetCardEquiv e n).symm s : Finset V) = (s : Finset W).map e.symm.toEmbedding := by
  rfl

/-- Reindexing `subsetIncidenceMatrix` along a bijection `e : V ≃ W` yields the incidence matrix
on `W`. -/
theorem reindex_subsetIncidenceMatrix (R : Type*) [Semiring R] {V W : Type*} [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) (t k : ℕ) :
    (subsetIncidenceMatrix R V t k).reindex (powersetCardEquiv e t) (powersetCardEquiv e k) =
      subsetIncidenceMatrix R W t k := by
  ext T K
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subsetIncidenceMatrix_apply,
    powersetCardEquiv_symm_val, Finset.map_subset_map]

/-- When `t = k`, `subsetIncidenceMatrix` is the identity matrix. -/
@[simp]
theorem subsetIncidenceMatrix_self (R : Type*) [Semiring R] (V : Type*) [DecidableEq V] (t : ℕ) :
    subsetIncidenceMatrix R V t t = 1 := by
  ext T K
  rw [subsetIncidenceMatrix_apply, Matrix.one_apply]
  exact if_congr Set.powersetCard.eq_iff_subset.symm rfl rfl

/-- When `k < t`, no `t`-element subset is contained in a `k`-element subset, so `W_{t, k} = 0`. -/
theorem subsetIncidenceMatrix_eq_zero_of_lt (R : Type*) [Semiring R] (V : Type*) [DecidableEq V]
    {t k : ℕ} (h : k < t) : subsetIncidenceMatrix R V t k = 0 := by
  ext T K
  rw [subsetIncidenceMatrix_apply, Matrix.zero_apply]
  split_ifs with hsub
  · have hle := Finset.card_le_card hsub
    rw [Set.powersetCard.card_eq T, Set.powersetCard.card_eq K] at hle
    omega
  · rfl

private lemma card_inter_subsets {V : Type*} [DecidableEq V] {i t k : ℕ} (hit : i ≤ t)
    {I K : Finset V} (hI : I.card = i) (hK : K.card = k) (hIK : I ⊆ K) :
    ((K.powersetCard t).filter (fun T ↦ I ⊆ T)).card = (k - i).choose (t - i) := by
  have hbij : ((K.powersetCard t).filter (fun T ↦ I ⊆ T)).card =
      ((K \ I).powersetCard (t - i)).card := by
    refine Finset.card_bij (fun T _ ↦ T \ I) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.sdiff_subset_sdiff hT.1.1 Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hI]
    · intro T₁ hT₁ T₂ hT₂ hEq
      simp only [Finset.mem_filter] at hT₁ hT₂
      calc
        T₁ = T₁ \ I ∪ I := (Finset.sdiff_union_of_subset hT₁.2).symm
        _ = T₂ \ I ∪ I := by rw [hEq]
        _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
    · intro S hS
      simp only [Finset.mem_powersetCard] at hS
      have hdisj : Disjoint S I :=
        Finset.disjoint_of_subset_left hS.1 disjoint_sdiff_self_left
      refine ⟨S ∪ I, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hS.1.trans Finset.sdiff_subset) hIK, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hS.2, hI]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hIK, hK, hI]

/-- Composition identity for subset incidence matrices: for `i ≤ t` (in particular `i ≤ t ≤ k`),
`W_{i, t} * W_{t, k} = ((k - i).choose (t - i)) • W_{i, k}`. -/
theorem subsetIncidenceMatrix_mul (R : Type*) [Semiring R] (V : Type*) [Fintype V] [DecidableEq V]
    {i t k : ℕ} (hit : i ≤ t) :
    subsetIncidenceMatrix R V i t * subsetIncidenceMatrix R V t k =
      ((k - i).choose (t - i) : R) • subsetIncidenceMatrix R V i k := by
  ext I K
  simp only [Matrix.mul_apply, subsetIncidenceMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hmul : ∀ T : Set.powersetCard V t,
      (if (I : Finset V) ⊆ (T : Finset V) then (1 : R) else 0) *
        (if (T : Finset V) ⊆ (K : Finset V) then 1 else 0) =
      if (I : Finset V) ⊆ (T : Finset V) ∧ (T : Finset V) ⊆ (K : Finset V) then 1 else 0 := by
    intro T
    split_ifs <;> simp_all
  simp_rw [hmul, Finset.sum_boole]
  split_ifs with hIK
  · rw [mul_one]
    congr 1
    rw [← card_inter_subsets hit (Set.powersetCard.card_eq I) (Set.powersetCard.card_eq K) hIK]
    refine Finset.card_bij (fun T _ ↦ (T : Finset V)) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hT.2, Set.powersetCard.card_eq T⟩, hT.1⟩
    · intro T₁ _ T₂ _ hEq
      exact Subtype.ext hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      exact ⟨⟨T, hT.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2, hT.1.1⟩, rfl⟩
  · rw [mul_zero]
    have hempty : (Finset.univ.filter fun T : Set.powersetCard V t ↦
        (I : Finset V) ⊆ (T : Finset V) ∧ (T : Finset V) ⊆ (K : Finset V)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ ⟨hIT, hTK⟩
      exact hIK (hIT.trans hTK)
    simp [hempty]

end SubsetIncidenceMatrix

/-! ### 2. Ballot Sets, Signed Cubes, and R. M. Wilson's Rank Formula -/

section WilsonRank

private def isBallotSet {v : ℕ} (A : Finset (Fin v)) : Prop :=
  ∀ x ∈ A, 2 * (A.filter (· ≤ x)).card ≤ (x : ℕ) + 1

private instance instDecidablePredIsBallotSet {v : ℕ} : DecidablePred (@isBallotSet v) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ x ∈ _, _))

private def ballotFinset (v i : ℕ) : Finset (Finset (Fin v)) :=
  (Finset.univ.powersetCard i).filter isBallotSet

/-- Ballot difference `v.choose i - v.choose (i - 1)` (with `v.choose (-1) = 0`). -/
@[expose] def ballotDiff (v i : ℕ) : ℕ :=
  v.choose i - if i = 0 then 0 else v.choose (i - 1)

/-- Explicit unfolding of `ballotDiff`. -/
theorem ballotDiff_def (v i : ℕ) :
    ballotDiff v i = v.choose i - if i = 0 then 0 else v.choose (i - 1) :=
  rfl

@[simp, grind =]
theorem ballotDiff_zero (v : ℕ) : ballotDiff v 0 = 1 := by
  simp [ballotDiff]

@[simp, grind =]
theorem ballotDiff_succ (v i : ℕ) :
    ballotDiff v (i + 1) = v.choose (i + 1) - v.choose i := by
  simp [ballotDiff]

private lemma choose_pred_le_of_two_mul_le {v i : ℕ} (hi : 1 ≤ i) (hv : 2 * i ≤ v) :
    v.choose (i - 1) ≤ v.choose i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel]
  have hmul := Nat.choose_succ_right_eq v j
  have hle : j + 1 ≤ v - j := by omega
  have h1 : v.choose j * (j + 1) ≤ v.choose j * (v - j) := Nat.mul_le_mul_left _ hle
  rw [← hmul] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos j)

/-- Telescoping identity: `∑ i ∈ Finset.range (t + 1), ballotDiff v i = v.choose t` when
`2 * t ≤ v`. -/
theorem sum_ballotDiff {v t : ℕ} (ht : 2 * t ≤ v) :
    ∑ i ∈ Finset.range (t + 1), ballotDiff v i = v.choose t := by
  induction t with
  | zero =>
    simp [ballotDiff]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (by omega), ballotDiff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hle := choose_pred_le_of_two_mul_le (i := t + 1) (by omega) ht
    simp only [Nat.add_sub_cancel] at hle
    omega

private lemma card_ballotFinset_zero (v : ℕ) : (ballotFinset v 0).card = 1 := by
  have heq : ballotFinset v 0 = {∅} := by
    ext A
    simp only [ballotFinset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.card_eq_zero, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl x hx
    exact False.elim (Finset.notMem_empty x hx)
  rw [heq, Finset.card_singleton]

private lemma isBallotSet_castSucc_iff {v : ℕ} (B : Finset (Fin v)) :
    isBallotSet (B.map Fin.castSuccEmb) ↔ isBallotSet B := by
  have hfilt : ∀ x : Fin v, ((B.map Fin.castSuccEmb).filter (· ≤ Fin.castSuccEmb x)) =
      (B.filter (· ≤ x)).map Fin.castSuccEmb := by
    intro x; rw [Finset.filter_map]; rfl
  constructor
  · intro h x hx
    have hmem : Fin.castSuccEmb x ∈ B.map Fin.castSuccEmb := Finset.mem_map_of_mem _ hx
    have hx' := h (Fin.castSuccEmb x) hmem
    rwa [hfilt x, Finset.card_map, Fin.castSuccEmb_apply, Fin.val_castSucc] at hx'
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [hfilt x, Finset.card_map, Fin.castSuccEmb_apply, Fin.val_castSucc]
    exact h x hx

private lemma isBallotSet_insert_last_iff {v : ℕ} (B : Finset (Fin v))
    (hcard : 2 * (B.card + 1) ≤ v + 1) :
    isBallotSet (insert (Fin.last v) (B.map Fin.castSuccEmb)) ↔ isBallotSet B := by
  have hnotMem : Fin.last v ∉ B.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _ hEq
    exact (Fin.castSucc_lt_last x).ne hEq
  constructor
  · intro h
    rw [← isBallotSet_castSucc_iff]
    intro y hy
    have hmem : y ∈ insert (Fin.last v) (B.map Fin.castSuccEmb) := Finset.mem_insert_of_mem hy
    have hfilt : ((insert (Fin.last v) (B.map Fin.castSuccEmb)).filter (· ≤ y)) =
        (B.map Fin.castSuccEmb).filter (· ≤ y) := by
      rw [Finset.filter_insert]
      split_ifs with hly
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        exact False.elim (not_le.mpr (Fin.castSucc_lt_last x) hly)
      · rfl
    have hy' := h y hmem
    rwa [hfilt] at hy'
  · intro h
    have hB := (isBallotSet_castSucc_iff B).mpr h
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · have hfilt : ((insert (Fin.last v) (B.map Fin.castSuccEmb)).filter (· ≤ Fin.last v)) =
          insert (Fin.last v) (B.map Fin.castSuccEmb) := by
        rw [Finset.filter_eq_self]
        intro z _
        exact Fin.le_last z
      rw [hfilt, Finset.card_insert_of_notMem hnotMem, Finset.card_map, Fin.val_last]
      exact hcard
    · have hfilt : ((insert (Fin.last v) (B.map Fin.castSuccEmb)).filter (· ≤ y)) =
          (B.map Fin.castSuccEmb).filter (· ≤ y) := by
        rw [Finset.filter_insert]
        split_ifs with hly
        · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy'
          exact False.elim (not_le.mpr (Fin.castSucc_lt_last x) hly)
        · rfl
      rw [hfilt]
      exact hB y hy'

private lemma not_isBallotSet_of_lt {v : ℕ} {B : Finset (Fin v)} (h : v < 2 * B.card) :
    ¬ isBallotSet B := by
  intro hbal
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let m := B.max' hne
  have hm : m ∈ B := Finset.max'_mem B hne
  have hfilt : B.filter (· ≤ m) = B := by
    rw [Finset.filter_eq_self]
    intro x hx
    exact Finset.le_max' B x hx
  have h1 := hbal m hm
  rw [hfilt] at h1
  have hm_lt : (m : ℕ) < v := m.isLt
  omega

private lemma card_ballotFinset (v i : ℕ) (hv : 2 * i ≤ v) :
    (ballotFinset v i).card = ballotDiff v i := by
  induction v generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [card_ballotFinset_zero, ballotDiff]
  | succ v ih =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [card_ballotFinset_zero, ballotDiff]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi_pos
      have hpart : (ballotFinset (v + 1) (j + 1)).card =
          ((ballotFinset (v + 1) (j + 1)).filter (fun A ↦ Fin.last v ∈ A)).card +
          ((ballotFinset (v + 1) (j + 1)).filter (fun A ↦ Fin.last v ∉ A)).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have h_in : ((ballotFinset (v + 1) (j + 1)).filter (fun A ↦ Fin.last v ∈ A)).card =
          (ballotFinset v j).card := by
        symm
        refine Finset.card_bij (fun B _ ↦ insert (Fin.last v) (B.map Fin.castSuccEmb)) ?_ ?_ ?_
        · intro B hB
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hB ⊢
          have hnotMem : Fin.last v ∉ B.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            exact fun x _ hEq ↦ (Fin.castSucc_lt_last x).ne hEq
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
          · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hB.1]
          · exact (isBallotSet_insert_last_iff B (by rw [hB.1]; omega)).mpr hB.2
        · intro B₁ _ B₂ _ hEq
          ext x
          have h1 : Fin.castSucc x ∈ insert (Fin.last v) (B₁.map Fin.castSuccEmb) ↔
              Fin.castSucc x ∈ insert (Fin.last v) (B₂.map Fin.castSuccEmb) := by rw [hEq]
          simpa [(Fin.castSucc_lt_last x).ne] using h1
        · intro A hA
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hA
          let B : Finset (Fin v) := Finset.univ.filter (fun x ↦ Fin.castSucc x ∈ A)
          have hAB : insert (Fin.last v) (B.map Fin.castSuccEmb) = A := by
            ext y
            refine Fin.lastCases ?_ ?_ y
            · simp [hA.2]
            · intro x
              simp [B, (Fin.castSucc_lt_last x).ne]
          have hnotMem : Fin.last v ∉ B.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            exact fun x _ hEq ↦ (Fin.castSucc_lt_last x).ne hEq
          have hBcard : B.card = j := by
            have hc := congrArg Finset.card hAB
            rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hA.1.1] at hc
            omega
          have hBbal : isBallotSet B := by
            rw [← isBallotSet_insert_last_iff B (by rw [hBcard]; omega), hAB]
            exact hA.1.2
          exact ⟨B, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩, hBbal⟩, hAB⟩
      have h_out : ((ballotFinset (v + 1) (j + 1)).filter (fun A ↦ Fin.last v ∉ A)).card =
          (ballotFinset v (j + 1)).card := by
        symm
        refine Finset.card_bij (fun B _ ↦ B.map Fin.castSuccEmb) ?_ ?_ ?_
        · intro B hB
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hB ⊢
          refine ⟨⟨by rw [Finset.card_map, hB.1], (isBallotSet_castSucc_iff B).mpr hB.2⟩, ?_⟩
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          exact fun x _ hEq ↦ (Fin.castSucc_lt_last x).ne hEq
        · intro B₁ _ B₂ _ hEq
          exact Finset.map_injective Fin.castSuccEmb hEq
        · intro A hA
          simp only [ballotFinset, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hA
          let B : Finset (Fin v) := Finset.univ.filter (fun x ↦ Fin.castSucc x ∈ A)
          have hAB : B.map Fin.castSuccEmb = A := by
            ext y
            refine Fin.lastCases ?_ ?_ y
            · simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and, hA.2,
                iff_false]
              exact fun x _ hEq ↦ (Fin.castSucc_lt_last x).ne hEq
            · intro x
              simp [B]
          have hBcard : B.card = j + 1 := by
            have hc := congrArg Finset.card hAB
            rwa [Finset.card_map, hA.1.1] at hc
          have hBbal : isBallotSet B := by
            rw [← isBallotSet_castSucc_iff, hAB]
            exact hA.1.2
          exact ⟨B, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩, hBbal⟩, hAB⟩
      rw [hpart, h_in, h_out, ih j (by omega)]
      by_cases hv' : 2 * (j + 1) ≤ v
      · rw [ih (j + 1) hv']
        rcases j with _ | j
        · simp [ballotDiff, Nat.choose_succ_succ]
          omega
        · change (v.choose (j + 1) - v.choose j) + (v.choose (j + 2) - v.choose (j + 1)) =
            (v + 1).choose (j + 2) - (v + 1).choose (j + 1)
          have hle1 : v.choose j ≤ v.choose (j + 1) := by
            simpa using
              choose_pred_le_of_two_mul_le (i := j + 1) (by omega) (by omega : 2 * (j + 1) ≤ v)
          have hle2 : v.choose (j + 1) ≤ v.choose (j + 2) := by
            simpa using choose_pred_le_of_two_mul_le (i := j + 2) (by omega) hv'
          have hc1 : (v + 1).choose (j + 2) = v.choose (j + 1) + v.choose (j + 2) :=
            Nat.choose_succ_succ v (j + 1)
          have hc2 : (v + 1).choose (j + 1) = v.choose j + v.choose (j + 1) :=
            Nat.choose_succ_succ v j
          omega
      · have hzero : (ballotFinset v (j + 1)).card = 0 := by
          rw [Finset.card_eq_zero, ballotFinset, Finset.filter_eq_empty_iff]
          intro B hB
          have hcard := (Finset.mem_powersetCard.mp hB).2
          exact not_isBallotSet_of_lt (by omega)
        have hv_eq : v = 2 * j + 1 := by omega
        have heq_choose : v.choose (j + 1) = v.choose j := by
          rw [hv_eq]
          convert Nat.choose_symm (n := 2 * j + 1) (by omega : j ≤ 2 * j + 1) using 2
          omega
        rw [hzero, add_zero]
        rcases j with _ | j
        · subst hv_eq
          simp [ballotDiff]
        · change v.choose (j + 1) - v.choose j =
            (v + 1).choose (j + 2) - (v + 1).choose (j + 1)
          have hle1 : v.choose j ≤ v.choose (j + 1) := by
            simpa using
              choose_pred_le_of_two_mul_le (i := j + 1) (by omega) (by omega : 2 * (j + 1) ≤ v)
          have hc1 : (v + 1).choose (j + 2) = v.choose (j + 1) + v.choose (j + 2) :=
            Nat.choose_succ_succ v (j + 1)
          have hc2 : (v + 1).choose (j + 1) = v.choose j + v.choose (j + 1) :=
            Nat.choose_succ_succ v j
          have heq_choose' : v.choose (j + 2) = v.choose (j + 1) := heq_choose
          omega

/-- Order-preserving embedding of `Fin (v - 2)` into `Fin v` skipping two indices `p < q`. -/
private def skipTwo {v : ℕ} (p q : ℕ) (hpq : p < q) (hq : q < v) (x : Fin (v - 2)) : Fin v :=
  ⟨if (x : ℕ) < p then (x : ℕ) else if (x : ℕ) + 1 < q then (x : ℕ) + 1 else (x : ℕ) + 2,
    by
      have hx := x.isLt
      split_ifs <;> omega⟩

private lemma skipTwo_strictMono {v : ℕ} {p q : ℕ} (hpq : p < q) (hq : q < v) :
    StrictMono (skipTwo p q hpq hq) := by
  intro x y hxy
  rw [Fin.lt_def] at hxy ⊢
  simp only [skipTwo]
  split_ifs <;> omega

private lemma skipTwo_ne_left {v : ℕ} {p q : ℕ} (hpq : p < q) (hq : q < v) (x : Fin (v - 2)) :
    (skipTwo p q hpq hq x : ℕ) ≠ p := by
  simp only [skipTwo]
  split_ifs <;> omega

private lemma skipTwo_ne_right {v : ℕ} {p q : ℕ} (hpq : p < q) (hq : q < v) (x : Fin (v - 2)) :
    (skipTwo p q hpq hq x : ℕ) ≠ q := by
  simp only [skipTwo]
  split_ifs <;> omega

private lemma exists_skipTwo_of_ne {v : ℕ} {p q : ℕ} (hpq : p < q) (hq : q < v) (y : Fin v)
    (hyp : (y : ℕ) ≠ p) (hyq : (y : ℕ) ≠ q) :
    ∃ x : Fin (v - 2), skipTwo p q hpq hq x = y := by
  by_cases h1 : (y : ℕ) < p
  · refine ⟨⟨(y : ℕ), by have := y.isLt; omega⟩, ?_⟩
    ext
    simp [skipTwo, h1]
  · by_cases h2 : (y : ℕ) < q
    · refine ⟨⟨(y : ℕ) - 1, by have := y.isLt; omega⟩, ?_⟩
      ext
      simp only [skipTwo]
      split_ifs <;> omega
    · refine ⟨⟨(y : ℕ) - 2, by have := y.isLt; omega⟩, ?_⟩
      ext
      simp only [skipTwo]
      split_ifs <;> omega

/-- Structure packaging `i` pairwise disjoint pairs `(b j, a j)` in `Fin v` with `b j < a j`. -/
private structure PairSystem (v i : ℕ) where
  b : Fin i → Fin v
  a : Fin i → Fin v
  lt : ∀ j, b j < a j
  inj_b : Function.Injective b
  inj_a : Function.Injective a
  ne_ba : ∀ j₁ j₂, b j₁ ≠ a j₂

/-- Every ballot `i`-set `A` in `Fin v` admits a `PairSystem v i` with
`Finset.univ.image P.a = A`. -/
private lemma exists_pairSystem_of_isBallotSet :
    ∀ (i v : ℕ) (A : Finset (Fin v)), A.card = i → isBallotSet A →
      ∃ P : PairSystem v i, Finset.univ.image P.a = A
  | 0, _, A, hcard, _ => by
    obtain rfl := Finset.card_eq_zero.mp hcard
    exact ⟨⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0⟩, by simp⟩
  | i + 1, v, A, hcard, hbal => by
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a₀ : Fin v := A.min' hne
    have ha₀_mem : a₀ ∈ A := Finset.min'_mem A hne
    have ha₀_filt : A.filter (· ≤ a₀) = {a₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hle⟩ ↦ le_antisymm hle (Finset.min'_le A x hx),
        fun h ↦ by subst h; exact ⟨ha₀_mem, le_rfl⟩⟩
    have ha₀_pos : 1 ≤ (a₀ : ℕ) := by
      have h := hbal a₀ ha₀_mem
      rw [ha₀_filt, Finset.card_singleton] at h
      omega
    let b₀ : Fin v := ⟨(a₀ : ℕ) - 1, by have := a₀.isLt; omega⟩
    have hb₀_lt_a₀ : b₀ < a₀ := by
      rw [Fin.lt_def]
      dsimp [b₀]
      omega
    have hb₀_notMem : b₀ ∉ A := fun hb ↦ not_le.mpr hb₀_lt_a₀ (Finset.min'_le A b₀ hb)
    let emb : Fin (v - 2) ↪ Fin v :=
      ⟨skipTwo (b₀ : ℕ) (a₀ : ℕ) hb₀_lt_a₀ a₀.isLt,
        (skipTwo_strictMono hb₀_lt_a₀ a₀.isLt).injective⟩
    let A' : Finset (Fin (v - 2)) := Finset.univ.filter (fun x ↦ emb x ∈ A)
    have hmap_A' : A'.map emb = A.erase a₀ := by
      ext y
      simp only [A', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨fun hEq ↦ skipTwo_ne_right hb₀_lt_a₀ a₀.isLt x (congrArg Fin.val hEq), hxA⟩
      · rintro ⟨hne_a₀, hyA⟩
        have hne_b₀ : (y : ℕ) ≠ (b₀ : ℕ) := fun hEq ↦ hb₀_notMem (Fin.ext hEq ▸ hyA)
        have hne_a₀' : (y : ℕ) ≠ (a₀ : ℕ) := fun hEq ↦ hne_a₀ (Fin.ext hEq)
        obtain ⟨x, hx⟩ := exists_skipTwo_of_ne hb₀_lt_a₀ a₀.isLt y hne_b₀ hne_a₀'
        have hx_emb : emb x = y := hx
        exact ⟨x, by rwa [hx_emb], hx_emb⟩
    have hcard_A' : A'.card = i := by
      have hc := congrArg Finset.card hmap_A'
      rw [Finset.card_map, Finset.card_erase_of_mem ha₀_mem, hcard] at hc
      omega
    have hbal_A' : isBallotSet A' := by
      intro x hx
      have hxA : emb x ∈ A := (Finset.mem_filter.mp hx).2
      have ha₀_lt_emb : a₀ < emb x :=
        lt_of_le_of_ne (Finset.min'_le A (emb x) hxA) (fun hEq ↦
          skipTwo_ne_right hb₀_lt_a₀ a₀.isLt x (congrArg Fin.val hEq.symm))
      have hval_emb : (emb x : ℕ) = (x : ℕ) + 2 := by
        have hlt_val : (a₀ : ℕ) < (skipTwo (b₀ : ℕ) (a₀ : ℕ) hb₀_lt_a₀ a₀.isLt x : ℕ) :=
          ha₀_lt_emb
        change (skipTwo (b₀ : ℕ) (a₀ : ℕ) hb₀_lt_a₀ a₀.isLt x : ℕ) = (x : ℕ) + 2
        simp only [skipTwo] at hlt_val ⊢
        split_ifs at hlt_val ⊢ <;> omega
      have hfilt_eq : A.filter (· ≤ emb x) = insert a₀ ((A'.filter (· ≤ x)).map emb) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, A', Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hyA, hyle⟩
          by_cases hya : y = a₀
          · exact Or.inl hya
          · right
            have hne_b₀ : (y : ℕ) ≠ (b₀ : ℕ) := fun hEq ↦ hb₀_notMem (Fin.ext hEq ▸ hyA)
            have hne_a₀' : (y : ℕ) ≠ (a₀ : ℕ) := fun hEq ↦ hya (Fin.ext hEq)
            obtain ⟨z, hz⟩ := exists_skipTwo_of_ne hb₀_lt_a₀ a₀.isLt y hne_b₀ hne_a₀'
            have hz_emb : emb z = y := hz
            have hzx : z ≤ x :=
              (skipTwo_strictMono hb₀_lt_a₀ a₀.isLt).le_iff_le.mp (by simpa [emb, hz] using hyle)
            exact ⟨z, ⟨by rwa [hz_emb], hzx⟩, hz_emb⟩
        · rintro (rfl | ⟨z, ⟨hzA, hzx⟩, rfl⟩)
          · exact ⟨ha₀_mem, ha₀_lt_emb.le⟩
          · exact ⟨hzA, (skipTwo_strictMono hb₀_lt_a₀ a₀.isLt).monotone hzx⟩
      have ha₀_notMem_map : a₀ ∉ (A'.filter (· ≤ x)).map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        exact fun z _ hEq ↦ skipTwo_ne_right hb₀_lt_a₀ a₀.isLt z (congrArg Fin.val hEq)
      have h1 := hbal (emb x) hxA
      rw [hfilt_eq, Finset.card_insert_of_notMem ha₀_notMem_map, Finset.card_map, hval_emb] at h1
      omega
    obtain ⟨P', himg'⟩ := exists_pairSystem_of_isBallotSet i (v - 2) A' hcard_A' hbal_A'
    let b : Fin (i + 1) → Fin v := Fin.cons b₀ (fun j ↦ emb (P'.b j))
    let a : Fin (i + 1) → Fin v := Fin.cons a₀ (fun j ↦ emb (P'.a j))
    refine ⟨⟨b, a, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine Fin.cases hb₀_lt_a₀ (fun j ↦ ?_)
      exact skipTwo_strictMono hb₀_lt_a₀ a₀.isLt (P'.lt j)
    · intro j₁ j₂ hEq
      refine Fin.cases (motive := fun j₁ ↦ ∀ j₂, b j₁ = b j₂ → j₁ = j₂) ?_ ?_ j₁ j₂ hEq
      · refine Fin.cases (fun _ ↦ rfl) (fun j₂ hEq' ↦ ?_)
        exact False.elim (skipTwo_ne_left hb₀_lt_a₀ a₀.isLt (P'.b j₂) (congrArg Fin.val hEq'.symm))
      · intro j₁'
        refine Fin.cases (fun hEq' ↦ ?_) (fun j₂' hEq' ↦ ?_)
        · exact False.elim (skipTwo_ne_left hb₀_lt_a₀ a₀.isLt (P'.b j₁') (congrArg Fin.val hEq'))
        · exact congrArg Fin.succ (P'.inj_b (emb.injective hEq'))
    · intro j₁ j₂ hEq
      refine Fin.cases (motive := fun j₁ ↦ ∀ j₂, a j₁ = a j₂ → j₁ = j₂) ?_ ?_ j₁ j₂ hEq
      · refine Fin.cases (fun _ ↦ rfl) (fun j₂ hEq' ↦ ?_)
        exact False.elim (skipTwo_ne_right hb₀_lt_a₀ a₀.isLt (P'.a j₂) (congrArg Fin.val hEq'.symm))
      · intro j₁'
        refine Fin.cases (fun hEq' ↦ ?_) (fun j₂' hEq' ↦ ?_)
        · exact False.elim (skipTwo_ne_right hb₀_lt_a₀ a₀.isLt (P'.a j₁') (congrArg Fin.val hEq'))
        · exact congrArg Fin.succ (P'.inj_a (emb.injective hEq'))
    · intro j₁ j₂ hEq
      refine Fin.cases (motive := fun j₁ ↦ ∀ j₂, b j₁ = a j₂ → False) ?_ ?_ j₁ j₂ hEq
      · refine Fin.cases (fun hEq' ↦ hb₀_lt_a₀.ne hEq') (fun j₂ hEq' ↦ ?_)
        exact skipTwo_ne_left hb₀_lt_a₀ a₀.isLt (P'.a j₂) (congrArg Fin.val hEq'.symm)
      · intro j₁'
        refine Fin.cases (fun hEq' ↦ ?_) (fun j₂' hEq' ↦ ?_)
        · exact skipTwo_ne_right hb₀_lt_a₀ a₀.isLt (P'.b j₁') (congrArg Fin.val hEq')
        · exact P'.ne_ba j₁' j₂' (emb.injective hEq')
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.cases ha₀_mem (fun j' ↦ ?_) j
        have hmem_A' : P'.a j' ∈ A' := by
          rw [← himg']
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact (Finset.mem_erase.mp (hmap_A' ▸ Finset.mem_map_of_mem emb hmem_A')).2
      · intro hyA
        by_cases hya : y = a₀
        · exact ⟨0, hya.symm⟩
        · have hy_er : y ∈ A.erase a₀ := Finset.mem_erase.mpr ⟨hya, hyA⟩
          rw [← hmap_A'] at hy_er
          obtain ⟨z, hzA', rfl⟩ := Finset.mem_map.mp hy_er
          rw [← himg'] at hzA'
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hzA'
          exact ⟨j'.succ, rfl⟩

/-- Binary weight `∑ x ∈ T, 2 ^ (x : ℕ)` on `Finset (Fin v)`, injective via
`Finset.geomSum_injective`. -/
private def binWeight {v : ℕ} (T : Finset (Fin v)) : ℕ :=
  ∑ x ∈ T, 2 ^ (x : ℕ)

private lemma binWeight_injective {v : ℕ} : Function.Injective (@binWeight v) := by
  intro T₁ T₂ hEq
  have h1 : binWeight T₁ = ∑ k ∈ T₁.map Fin.valEmbedding, 2 ^ k := by simp [binWeight]
  have h2 : binWeight T₂ = ∑ k ∈ T₂.map Fin.valEmbedding, 2 ^ k := by simp [binWeight]
  rw [h1, h2] at hEq
  exact Finset.map_injective Fin.valEmbedding (Finset.geomSum_injective (by omega) hEq)

private def PairSystem.choiceElem {v i : ℕ} (P : PairSystem v i) (ε : Fin i → Bool) (j : Fin i) :
    Fin v :=
  if ε j then P.a j else P.b j

private lemma PairSystem.choiceElem_injective {v i : ℕ} (P : PairSystem v i) (ε : Fin i → Bool) :
    Function.Injective (P.choiceElem ε) := by
  intro j₁ j₂ hEq
  dsimp [PairSystem.choiceElem] at hEq
  cases h₁ : ε j₁ <;> cases h₂ : ε j₂ <;> simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hEq
  · exact P.inj_b hEq
  · exact False.elim (P.ne_ba j₁ j₂ hEq)
  · exact False.elim (P.ne_ba j₂ j₁ hEq.symm)
  · exact P.inj_a hEq

private def PairSystem.cubeSet {v i : ℕ} (P : PairSystem v i) (S : Finset (Fin v))
    (ε : Fin i → Bool) : Finset (Fin v) :=
  Finset.univ.image (P.choiceElem ε) ∪ S

private lemma PairSystem.card_cubeSet {v i m : ℕ} (P : PairSystem v i) {S : Finset (Fin v)}
    (hS_card : S.card = m - i) (him : i ≤ m)
    (hS_disj_b : ∀ j, P.b j ∉ S) (hS_disj_a : ∀ j, P.a j ∉ S) (ε : Fin i → Bool) :
    (P.cubeSet S ε).card = m := by
  have hdisj : Disjoint (Finset.univ.image (P.choiceElem ε)) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp [PairSystem.choiceElem] at hxS
    split_ifs at hxS with hε
    · exact hS_disj_a j hxS
    · exact hS_disj_b j hxS
  rw [PairSystem.cubeSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (P.choiceElem_injective ε), Finset.card_univ,
    Fintype.card_fin, hS_card]
  omega

private def PairSystem.cubeSign (𝔽 : Type*) [CommRing 𝔽] {v i : ℕ} (_P : PairSystem v i)
    (ε : Fin i → Bool) : 𝔽 :=
  ∏ j : Fin i, if ε j then (1 : 𝔽) else -1

/-- Signed cube vector on `Set.powersetCard (Fin v) m` associated to `P` and `S`. -/
private def PairSystem.signedCube (𝔽 : Type*) [CommRing 𝔽] {v i : ℕ} (P : PairSystem v i)
    (m : ℕ) (S : Finset (Fin v)) : Set.powersetCard (Fin v) m → 𝔽 :=
  fun K ↦ ∑ ε : Fin i → Bool,
    if (K : Finset (Fin v)) = P.cubeSet S ε then P.cubeSign 𝔽 ε else 0

/-- Base signed cube `c_A` on `Set.powersetCard (Fin v) i` (`m = i`, `S = ∅`). -/
private def PairSystem.baseCube (𝔽 : Type*) [CommRing 𝔽] {v i : ℕ} (P : PairSystem v i) :
    Set.powersetCard (Fin v) i → 𝔽 :=
  P.signedCube 𝔽 i ∅

private lemma PairSystem.mulVec_signedCube_eq {𝔽 : Type*} [CommRing 𝔽] {v i m r : ℕ}
    (P : PairSystem v i) {S : Finset (Fin v)} (hS_card : S.card = m - i) (him : i ≤ m)
    (hS_disj_b : ∀ j, P.b j ∉ S) (hS_disj_a : ∀ j, P.a j ∉ S)
    (R : Set.powersetCard (Fin v) r) :
    (subsetIncidenceMatrix 𝔽 (Fin v) r m *ᵥ P.signedCube 𝔽 m S) R =
      ∑ ε : Fin i → Bool,
        if (R : Finset (Fin v)) ⊆ P.cubeSet S ε then P.cubeSign 𝔽 ε else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, subsetIncidenceMatrix_apply, PairSystem.signedCube]
  have hpull : ∀ x : Set.powersetCard (Fin v) m,
      ((if (R : Finset (Fin v)) ⊆ (x : Finset (Fin v)) then (1 : 𝔽) else 0) *
        ∑ ε : Fin i → Bool,
          if (x : Finset (Fin v)) = P.cubeSet S ε then P.cubeSign 𝔽 ε else 0) =
      ∑ ε : Fin i → Bool,
        if (R : Finset (Fin v)) ⊆ (x : Finset (Fin v)) then
          if (x : Finset (Fin v)) = P.cubeSet S ε then P.cubeSign 𝔽 ε else 0
        else 0 := by
    intro x
    split_ifs <;> simp
  simp_rw [hpull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  let Kε : Set.powersetCard (Fin v) m :=
    ⟨P.cubeSet S ε, P.card_cubeSet hS_card him hS_disj_b hS_disj_a ε⟩
  have hsum : (∑ x : Set.powersetCard (Fin v) m,
      if (R : Finset (Fin v)) ⊆ (x : Finset (Fin v)) then
        if (x : Finset (Fin v)) = P.cubeSet S ε then P.cubeSign 𝔽 ε else 0
      else 0) =
      if (R : Finset (Fin v)) ⊆ (Kε : Finset (Fin v)) then
        if (Kε : Finset (Fin v)) = P.cubeSet S ε then P.cubeSign 𝔽 ε else 0
      else 0 := by
    refine Finset.sum_eq_single Kε (fun x _ hx ↦ ?_)
      (fun habs ↦ False.elim (habs (Finset.mem_univ _)))
    have hval_ne : (x : Finset (Fin v)) ≠ P.cubeSet S ε := fun hEq ↦ hx (Subtype.ext hEq)
    simp [hval_ne]
  rw [hsum]
  simp [Kε]

/-- Whenever `R` misses both `P.b j₀` and `P.a j₀` for some `j₀ : Fin i`, toggling `ε j₀` cancels
the sum `∑ ε, if R ⊆ P.cubeSet S ε then P.cubeSign 𝔽 ε else 0` to `0`. -/
private lemma PairSystem.sum_cubeSign_eq_zero_of_miss {𝔽 : Type*} [CommRing 𝔽] {v i : ℕ}
    (P : PairSystem v i) (S R : Finset (Fin v)) {j₀ : Fin i}
    (hb₀ : P.b j₀ ∉ R) (ha₀ : P.a j₀ ∉ R) :
    (∑ ε : Fin i → Bool, if R ⊆ P.cubeSet S ε then P.cubeSign 𝔽 ε else 0) = 0 := by
  classical
  let flip : (Fin i → Bool) ≃ (Fin i → Bool) :=
    { toFun := fun ε ↦ Function.update ε j₀ (!ε j₀)
      invFun := fun ε ↦ Function.update ε j₀ (!ε j₀)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj] }
  have hsub_iff : ∀ ε : Fin i → Bool, R ⊆ P.cubeSet S (flip ε) ↔ R ⊆ P.cubeSet S ε := by
    suffices ∀ ε : Fin i → Bool, R ⊆ P.cubeSet S ε → R ⊆ P.cubeSet S (flip ε) from
      fun ε ↦ ⟨fun h ↦ by simpa [flip] using this (flip ε) h, this ε⟩
    intro ε hsub x hxR
    rcases Finset.mem_union.mp (hsub hxR) with hx_img | hxS
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx_img
      have hj_ne : j ≠ j₀ := by
        rintro rfl
        dsimp [PairSystem.choiceElem] at hxR
        split_ifs at hxR with hε
        · exact ha₀ hxR
        · exact hb₀ hxR
      refine Finset.mem_union_left _ ?_
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      simp [PairSystem.choiceElem, flip, hj_ne]
    · exact Finset.mem_union_right _ hxS
  have hsign_flip : ∀ ε : Fin i → Bool, P.cubeSign 𝔽 (flip ε) = - P.cubeSign 𝔽 ε := by
    intro ε
    simp only [PairSystem.cubeSign]
    rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ if flip ε x then (1 : 𝔽) else -1)
          (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ (fun x ↦ if ε x then (1 : 𝔽) else -1)
          (Finset.mem_univ j₀)]
    have hprod_eq : (∏ x ∈ Finset.univ.erase j₀, if flip ε x then (1 : 𝔽) else -1) =
        ∏ x ∈ Finset.univ.erase j₀, if ε x then (1 : 𝔽) else -1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [flip, hj_ne]
    rw [hprod_eq]
    have hhead : (if flip ε j₀ then (1 : 𝔽) else -1) = - (if ε j₀ then (1 : 𝔽) else -1) := by
      simp only [flip, Equiv.coe_fn_mk, Function.update_self]
      cases ε j₀ <;> simp
    rw [hhead, neg_mul]
  let posSet : Finset (Fin i → Bool) := Finset.univ.filter (fun ε ↦ ε j₀ = true)
  let negSet : Finset (Fin i → Bool) := Finset.univ.filter (fun ε ↦ ε j₀ = false)
  have huniv : (Finset.univ : Finset (Fin i → Bool)) = posSet ∪ negSet := by
    ext ε
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ε j₀ <;> simp
  have hdisj_pn : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro ε h1 h2
    simp only [posSet, negSet, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2.symm
  rw [huniv, Finset.sum_union hdisj_pn]
  have hneg_eq : (∑ ε ∈ negSet, if R ⊆ P.cubeSet S ε then P.cubeSign 𝔽 ε else 0) =
      ∑ ε ∈ posSet, -(if R ⊆ P.cubeSet S ε then P.cubeSign 𝔽 ε else 0) := by
    symm
    refine Finset.sum_bij (fun ε _ ↦ flip ε) ?_ ?_ ?_ ?_
    · intro ε hε
      simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
      simp [flip, hε]
    · intro ε₁ _ ε₂ _ hEq
      exact flip.injective hEq
    · intro ε hε
      refine ⟨flip ε, ?_, flip.apply_symm_apply ε⟩
      simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
      simp [flip, hε]
    · intro ε _
      rw [if_congr (hsub_iff ε) (hsign_flip ε) rfl]
      split_ifs <;> simp
  rw [hneg_eq, Finset.sum_neg_distrib, add_neg_cancel]

private lemma PairSystem.image_subset_of_forall_hit {v i : ℕ} (P : PairSystem v i)
    {R : Finset (Fin v)} (hhit : ∀ j : Fin i, P.b j ∈ R ∨ P.a j ∈ R) :
    ∃ f : Fin i → Fin v, Function.Injective f ∧
      (∀ j, f j ∈ R ∧ (f j = P.b j ∨ f j = P.a j)) ∧ Finset.univ.image f ⊆ R := by
  choose f hf using fun j : Fin i ↦
    show ∃ x : Fin v, x ∈ R ∧ (x = P.b j ∨ x = P.a j) by
      rcases hhit j with hb | ha
      · exact ⟨P.b j, hb, Or.inl rfl⟩
      · exact ⟨P.a j, ha, Or.inr rfl⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hEq
    have h1 := (hf j₁).2
    have h2 := (hf j₂).2
    rw [hEq] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact P.inj_b (h1.symm.trans h2)
    · exact False.elim (P.ne_ba j₁ j₂ (h1.symm.trans h2))
    · exact False.elim (P.ne_ba j₂ j₁ (h2.symm.trans h1))
    · exact P.inj_a (h1.symm.trans h2)
  refine ⟨f, hinj, hf, ?_⟩
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact (hf j).1

/-- For `r < i`, every `r`-subset misses at least one pair `{b j₀, a j₀}`, so
`W_{r, m} *ᵥ signedCube = 0`. -/
private lemma PairSystem.mulVec_signedCube_of_lt {𝔽 : Type*} [CommRing 𝔽] {v i m r : ℕ}
    (P : PairSystem v i) {S : Finset (Fin v)} (hS_card : S.card = m - i) (him : i ≤ m)
    (hS_disj_b : ∀ j, P.b j ∉ S) (hS_disj_a : ∀ j, P.a j ∉ S) (hri : r < i) :
    subsetIncidenceMatrix 𝔽 (Fin v) r m *ᵥ P.signedCube 𝔽 m S = 0 := by
  classical
  ext R
  rw [Pi.zero_apply, P.mulVec_signedCube_eq hS_card him hS_disj_b hS_disj_a]
  by_cases hmiss : ∃ j₀ : Fin i, P.b j₀ ∉ (R : Finset (Fin v)) ∧ P.a j₀ ∉ (R : Finset (Fin v))
  · obtain ⟨j₀, hb₀, ha₀⟩ := hmiss
    exact P.sum_cubeSign_eq_zero_of_miss (𝔽 := 𝔽) S (R : Finset (Fin v)) hb₀ ha₀
  · push Not at hmiss
    have hhit : ∀ j : Fin i, P.b j ∈ (R : Finset (Fin v)) ∨ P.a j ∈ (R : Finset (Fin v)) := by
      intro j
      by_cases hb : P.b j ∈ (R : Finset (Fin v))
      · exact Or.inl hb
      · exact Or.inr (hmiss j hb)
    obtain ⟨f, hinj, _, hsub⟩ := P.image_subset_of_forall_hit hhit
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Set.powersetCard.card_eq R] at hcard
    omega

/-- For `r = i`, `W_{i, m} *ᵥ signedCube = baseCube` (independent of `m` and `S`). -/
private lemma PairSystem.mulVec_signedCube_self {𝔽 : Type*} [CommRing 𝔽] {v i m : ℕ}
    (P : PairSystem v i) {S : Finset (Fin v)} (hS_card : S.card = m - i) (him : i ≤ m)
    (hS_disj_b : ∀ j, P.b j ∉ S) (hS_disj_a : ∀ j, P.a j ∉ S) :
    subsetIncidenceMatrix 𝔽 (Fin v) i m *ᵥ P.signedCube 𝔽 m S = P.baseCube 𝔽 := by
  classical
  ext R
  rw [P.mulVec_signedCube_eq hS_card him hS_disj_b hS_disj_a,
    PairSystem.baseCube, PairSystem.signedCube]
  have hcube_empty : ∀ ε : Fin i → Bool, P.cubeSet ∅ ε = Finset.univ.image (P.choiceElem ε) := by
    intro ε
    simp [PairSystem.cubeSet]
  simp_rw [hcube_empty]
  by_cases hmiss : ∃ j₀ : Fin i, P.b j₀ ∉ (R : Finset (Fin v)) ∧ P.a j₀ ∉ (R : Finset (Fin v))
  · obtain ⟨j₀, hb₀, ha₀⟩ := hmiss
    rw [P.sum_cubeSign_eq_zero_of_miss (𝔽 := 𝔽) S (R : Finset (Fin v)) hb₀ ha₀]
    symm
    refine Finset.sum_eq_zero fun ε _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hEq
    have hmem : P.choiceElem ε j₀ ∈ (R : Finset (Fin v)) := by
      rw [hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
    dsimp [PairSystem.choiceElem] at hmem
    split_ifs at hmem
    · exact False.elim (ha₀ hmem)
    · exact False.elim (hb₀ hmem)
  · push Not at hmiss
    have hhit : ∀ j : Fin i, P.b j ∈ (R : Finset (Fin v)) ∨ P.a j ∈ (R : Finset (Fin v)) := by
      intro j
      by_cases hb : P.b j ∈ (R : Finset (Fin v))
      · exact Or.inl hb
      · exact Or.inr (hmiss j hb)
    obtain ⟨f, hinj, hf, hsub⟩ := P.image_subset_of_forall_hit hhit
    have hR_eq : Finset.univ.image f = (R : Finset (Fin v)) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          Set.powersetCard.card_eq R])
    have hR_disj_S : Disjoint (R : Finset (Fin v)) S := by
      rw [← hR_eq, Finset.disjoint_left]
      intro x hx hxS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rcases (hf j).2 with hfb | hfa
      · exact hS_disj_b j (hfb ▸ hxS)
      · exact hS_disj_a j (hfa ▸ hxS)
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    refine if_congr ?_ rfl rfl
    constructor
    · intro hsub_cube
      have hsub_img : (R : Finset (Fin v)) ⊆ Finset.univ.image (P.choiceElem ε) := by
        intro x hxR
        rcases Finset.mem_union.mp (hsub_cube hxR) with hx_img | hxS
        · exact hx_img
        · exact False.elim (Finset.disjoint_left.mp hR_disj_S hxR hxS)
      exact Finset.eq_of_subset_of_card_le hsub_img (by
        rw [Finset.card_image_of_injective _ (P.choiceElem_injective ε), Finset.card_univ,
          Fintype.card_fin, Set.powersetCard.card_eq R])
    · intro hEq
      rw [hEq, PairSystem.cubeSet]
      exact Finset.subset_union_left

/-- Triangularity of `baseCube` with respect to `binWeight`: at `A = image P.a`, the value is `1`,
and at every `T ≠ A` with `binWeight A ≤ binWeight T`, the value is `0`. -/
private lemma PairSystem.baseCube_apply_top {𝔽 : Type*} [CommRing 𝔽] {v i : ℕ}
    (P : PairSystem v i) (T : Set.powersetCard (Fin v) i)
    (hT : (T : Finset (Fin v)) = Finset.univ.image P.a) :
    P.baseCube 𝔽 T = 1 := by
  classical
  rw [PairSystem.baseCube, PairSystem.signedCube]
  have hsingle : (∑ ε : Fin i → Bool,
      if (T : Finset (Fin v)) = P.cubeSet ∅ ε then P.cubeSign 𝔽 ε else 0) =
      P.cubeSign 𝔽 (fun _ ↦ true) := by
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · have hchoice : P.choiceElem (fun _ ↦ true) = P.a := rfl
      have hEq : (T : Finset (Fin v)) = P.cubeSet ∅ (fun _ ↦ true) := by
        rw [hT, PairSystem.cubeSet, Finset.union_empty, hchoice]
      simp [hEq]
    · intro ε _ hne
      have hnotEq : (T : Finset (Fin v)) ≠ P.cubeSet ∅ ε := by
        intro hEq
        apply hne
        ext j
        by_contra hj
        have hεj : ε j = false := by cases h : ε j <;> simp_all
        have hmem : P.b j ∈ (T : Finset (Fin v)) := by
          rw [hEq, PairSystem.cubeSet, Finset.union_empty]
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
          simp [PairSystem.choiceElem, hεj]
        rw [hT] at hmem
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
        exact P.ne_ba j j' hj'.symm
      simp [hnotEq]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  rw [hsingle]
  simp [PairSystem.cubeSign]

private lemma PairSystem.baseCube_eq_zero_of_binWeight_le {𝔽 : Type*} [CommRing 𝔽] {v i : ℕ}
    (P : PairSystem v i) (T : Set.powersetCard (Fin v) i)
    (hne : (T : Finset (Fin v)) ≠ Finset.univ.image P.a)
    (hw : binWeight (Finset.univ.image P.a) ≤ binWeight (T : Finset (Fin v))) :
    P.baseCube 𝔽 T = 0 := by
  classical
  rw [PairSystem.baseCube, PairSystem.signedCube]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hEq
  rw [PairSystem.cubeSet, Finset.union_empty] at hEq
  by_cases hall : ∀ j, ε j = true
  · have hε : P.choiceElem ε = P.a := by
      ext j
      simp [PairSystem.choiceElem, hall j]
    exact False.elim (hne (hEq.trans (congrArg (Finset.univ.image ·) hε)))
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hε₀ : ε j₀ = false := by cases h : ε j₀ <;> simp_all
    have hw_lt : binWeight (Finset.univ.image (P.choiceElem ε)) <
        binWeight (Finset.univ.image P.a) := by
      rw [binWeight, binWeight,
        Finset.sum_image (fun _ _ _ _ h ↦ P.choiceElem_injective ε h),
        Finset.sum_image (fun _ _ _ _ h ↦ P.inj_a h)]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · dsimp [PairSystem.choiceElem]
        split_ifs
        · exact le_rfl
        · exact Nat.pow_le_pow_right (by omega) (P.lt j).le
      · simp only [PairSystem.choiceElem, hε₀, Bool.false_eq_true, ↓reduceIte]
        exact Nat.pow_lt_pow_right (by omega) (P.lt j₀)
    rw [← hEq] at hw_lt
    omega

/-- Existence of a `(m - i)`-subset `S` disjoint from the `2 * i` elements of a `PairSystem v i`
whenever `i ≤ m` and `i + m ≤ v`. -/
private lemma PairSystem.exists_complement_subset {v i m : ℕ} (P : PairSystem v i)
    (him : i ≤ m) (himv : i + m ≤ v) :
    ∃ S : Finset (Fin v), S.card = m - i ∧ (∀ j, P.b j ∉ S) ∧ (∀ j, P.a j ∉ S) := by
  let used : Finset (Fin v) := Finset.univ.image P.b ∪ Finset.univ.image P.a
  have hdisj_ba : Disjoint (Finset.univ.image P.b) (Finset.univ.image P.a) := by
    rw [Finset.disjoint_left]
    intro x hxb hxa
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxb
    obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hxa
    exact P.ne_ba j₁ j₂ hEq.symm
  have hcard_used : used.card = 2 * i := by
    rw [Finset.card_union_of_disjoint hdisj_ba,
      Finset.card_image_of_injective _ P.inj_b,
      Finset.card_image_of_injective _ P.inj_a, Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_compl : m - i ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
      Fintype.card_fin, hcard_used]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_compl
  refine ⟨S, hS_card, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hmem := Finset.mem_sdiff.mp (hS_sub hj)
    exact hmem.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · have hmem := Finset.mem_sdiff.mp (hS_sub hj)
    exact hmem.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- A family of vectors indexed by a finite type `ι` with a weight `w : α → ℕ` such that
`f x` is nonzero at `g x` and `0` whenever `w (g x) ≤ w y` (`y ≠ g x`) is linearly independent. -/
private lemma linearIndependent_of_triangular_weight {𝔽 α ι : Type*} [Field 𝔽] [Finite ι]
    (g : ι → α) (hg : Function.Injective g) (w : α → ℕ)
    (f : ι → α → 𝔽) (hdiag : ∀ x, f x (g x) ≠ 0)
    (htri : ∀ x y, y ≠ g x → w (g x) ≤ w y → f x y = 0) :
    LinearIndependent 𝔽 f := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨x₀, hx₀⟩ := hne
  let supp : Finset ι := Finset.univ.filter (fun x ↦ c x ≠ 0)
  have hsupp_ne : supp.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
    supp.exists_max_image (fun x ↦ w (g x)) hsupp_ne
  have hc_max : c x_max ≠ 0 := (Finset.mem_filter.mp hx_max_mem).2
  have heval : (∑ x : ι, c x • f x) (g x_max) = 0 := by rw [hc, Pi.zero_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
  have hsum_single : (∑ x : ι, c x * f x (g x_max)) = c x_max * f x_max (g x_max) := by
    refine Finset.sum_eq_single x_max (fun x _ hx_ne ↦ ?_)
      (fun habs ↦ False.elim (habs (Finset.mem_univ _)))
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hx_supp : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩
      have hle : w (g x) ≤ w (g x_max) := hx_max_ge x hx_supp
      have hne_g : g x_max ≠ g x := fun hEq ↦ hx_ne (hg hEq).symm
      rw [htri x (g x_max) hne_g hle, mul_zero]
  rw [hsum_single] at heval
  exact mul_ne_zero hc_max (hdiag x_max) heval

/-- Linear independence of `(P_A).baseCube 𝔽` over `A ∈ ballotFinset v i` using `binWeight`. -/
private lemma linearIndependent_baseCube_ballot (𝔽 : Type*) [Field 𝔽] (v i : ℕ) :
    let pairOf (A : {A : Finset (Fin v) // A ∈ ballotFinset v i}) : PairSystem v i :=
      (exists_pairSystem_of_isBallotSet i v A.1
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2
        (Finset.mem_filter.mp A.2).2).choose
    LinearIndependent 𝔽 (fun A ↦ (pairOf A).baseCube 𝔽) := by
  intro pairOf
  have hP_img : ∀ A : {A : Finset (Fin v) // A ∈ ballotFinset v i},
      Finset.univ.image (pairOf A).a = A.1 := fun A ↦
    (exists_pairSystem_of_isBallotSet i v A.1
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2
      (Finset.mem_filter.mp A.2).2).choose_spec
  let g (A : {A : Finset (Fin v) // A ∈ ballotFinset v i}) : Set.powersetCard (Fin v) i :=
    ⟨A.1, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2⟩
  have hg : Function.Injective g := by
    intro x y hEq
    exact Subtype.ext (congrArg (fun z : Set.powersetCard (Fin v) i ↦ (z : Finset (Fin v))) hEq)
  refine linearIndependent_of_triangular_weight g hg (fun T ↦ binWeight (T : Finset (Fin v)))
    (fun A ↦ (pairOf A).baseCube 𝔽) ?_ ?_
  · intro A
    rw [(pairOf A).baseCube_apply_top (g A) (hP_img A).symm]
    exact one_ne_zero
  · intro A T hne hw
    exact (pairOf A).baseCube_eq_zero_of_binWeight_le T
      (fun hEq ↦ hne (Subtype.ext (hEq.trans (hP_img A)))) (by simpa [g, hP_img A] using hw)

private lemma mulVecLin_subsetIncidenceMatrix_comp (𝔽 : Type*) [Field 𝔽] (v : ℕ)
    {r t k : ℕ} (hrt : r ≤ t) :
    (subsetIncidenceMatrix 𝔽 (Fin v) r t).mulVecLin.comp
      (subsetIncidenceMatrix 𝔽 (Fin v) t k).mulVecLin =
      ((k - r).choose (t - r) : 𝔽) • (subsetIncidenceMatrix 𝔽 (Fin v) r k).mulVecLin := by
  ext f
  rw [LinearMap.comp_apply, ← Matrix.mulVecLin_mul, subsetIncidenceMatrix_mul 𝔽 (Fin v) hrt]
  simp

private lemma rank_subsetIncidenceMatrix_fin (𝔽 : Type*) [Field 𝔽] [DecidableEq 𝔽] (v t k : ℕ)
    (hk : k ≤ v) (ht : t ≤ min k (v - k)) :
    (subsetIncidenceMatrix 𝔽 (Fin v) t k).rank =
      ∑ i ∈ (Finset.range (t + 1)).filter (fun i ↦ ((k - i).choose (t - i) : 𝔽) ≠ 0),
        ballotDiff v i := by
  classical
  have htk : t ≤ k := ht.trans (min_le_left _ _)
  have h2 : t ≤ v - k := ht.trans (min_le_right _ _)
  have htv : t + k ≤ v := by omega
  let D (r m : ℕ) : (Set.powersetCard (Fin v) m → 𝔽) →ₗ[𝔽]
      (Set.powersetCard (Fin v) r → 𝔽) :=
    (subsetIncidenceMatrix 𝔽 (Fin v) r m).mulVecLin
  let G (i : ℕ) : Submodule 𝔽 (Set.powersetCard (Fin v) t → 𝔽) :=
    ⨅ r ∈ Finset.range i, LinearMap.ker (D r t)
  have hG_zero : G 0 = ⊤ := by simp [G]
  have hG_succ : ∀ i, G (i + 1) = G i ⊓ LinearMap.ker (D i t) := by
    intro i
    dsimp [G]
    rw [Finset.range_add_one, Finset.iInf_insert, inf_comm]
  have hG_anti : ∀ i, G (i + 1) ≤ G i := fun i ↦ by
    rw [hG_succ]
    exact inf_le_left
  have hG_top_bot : G (t + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx_ker : x ∈ LinearMap.ker (D t t) := by
      have hle : G (t + 1) ≤ LinearMap.ker (D t t) := by
        dsimp [G]
        exact iInf₂_le t (Finset.mem_range.mpr (Nat.lt_succ_self t))
      exact hle hx
    simpa [D, subsetIncidenceMatrix_self] using hx_ker
  -- Every quotient step G i / G (i + 1) embeds into (powersetCard (Fin v) i → 𝔽).
  have hstep_embed : ∀ i, ∃ f : (G i ⧸ Submodule.comap (G i).subtype (G (i + 1))) →ₗ[𝔽]
      (Set.powersetCard (Fin v) i → 𝔽), Function.Injective f := by
    intro i
    let phi : G i →ₗ[𝔽] (Set.powersetCard (Fin v) i → 𝔽) := (D i t).comp (G i).subtype
    have hker : LinearMap.ker phi = Submodule.comap (G i).subtype (G (i + 1)) := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_comap, Submodule.coe_subtype, hG_succ i, Submodule.mem_inf]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    refine ⟨Submodule.liftQ _ phi hker.ge, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    exact hker.le
  -- Conversely, for each i ≤ t, the ballot cubes lie in G i and map onto linearly independent
  -- vectors of cardinality ballotDiff v i under D i t.
  have hstep_lower : ∀ i ≤ t,
      ballotDiff v i ≤ Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)) := by
    intro i hi
    have h2iv : i + t ≤ v := by omega
    have h2i : 2 * i ≤ v := by omega
    let B := {A : Finset (Fin v) // A ∈ ballotFinset v i}
    have hB_card : Fintype.card B = ballotDiff v i := by
      rw [Fintype.card_coe, card_ballotFinset v i h2i]
    let pairOf (A : B) : PairSystem v i :=
      (exists_pairSystem_of_isBallotSet i v A.1
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2
        (Finset.mem_filter.mp A.2).2).choose
    have hexS : ∀ A : B, ∃ S : Finset (Fin v),
        S.card = t - i ∧ (∀ j, (pairOf A).b j ∉ S) ∧ (∀ j, (pairOf A).a j ∉ S) :=
      fun A ↦ (pairOf A).exists_complement_subset hi h2iv
    let g_vec (A : B) : Set.powersetCard (Fin v) t → 𝔽 :=
      (pairOf A).signedCube 𝔽 t (hexS A).choose
    have hg_mem : ∀ A : B, g_vec A ∈ G i := by
      intro A
      simp only [G, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
      intro r hr
      exact (pairOf A).mulVec_signedCube_of_lt (hexS A).choose_spec.1 hi
        (hexS A).choose_spec.2.1 (hexS A).choose_spec.2.2 hr
    have hg_img : ∀ A : B, D i t (g_vec A) = (pairOf A).baseCube 𝔽 := by
      intro A
      exact (pairOf A).mulVec_signedCube_self (hexS A).choose_spec.1 hi
        (hexS A).choose_spec.2.1 (hexS A).choose_spec.2.2
    let Q := Submodule.comap (G i).subtype (G (i + 1))
    let q_vec (A : B) : G i ⧸ Q := Submodule.Quotient.mk ⟨g_vec A, hg_mem A⟩
    have hq_li : LinearIndependent 𝔽 q_vec := by
      let psi : G i ⧸ Q →ₗ[𝔽] (Set.powersetCard (Fin v) i → 𝔽) :=
        Submodule.liftQ Q ((D i t).comp (G i).subtype) (by
          intro ⟨x, hx⟩ hxQ
          simp only [Q, Submodule.mem_comap, Submodule.coe_subtype, hG_succ i,
            Submodule.mem_inf] at hxQ
          exact hxQ.2)
      have hli_base : LinearIndependent 𝔽 (fun A : B ↦ (pairOf A).baseCube 𝔽) :=
        linearIndependent_baseCube_ballot 𝔽 v i
      have hcomp : (fun A : B ↦ psi (q_vec A)) = fun A : B ↦ (pairOf A).baseCube 𝔽 := by
        ext A R
        simp only [psi, q_vec, Submodule.liftQ_apply]
        exact congrFun (hg_img A) R
      rw [← hcomp] at hli_base
      exact hli_base.of_comp psi
    have hq_le : ballotDiff v i ≤ Module.finrank 𝔽 (G i ⧸ Q) := by
      rw [← hB_card]
      exact hq_li.fintype_card_le_finrank
    have hfin_G : Module.finrank 𝔽 (G i ⧸ Q) =
        Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)) := by
      have hfin_eq : Module.finrank 𝔽 Q = Module.finrank 𝔽 (G (i + 1)) := by
        rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hG_anti i))]
      rw [Submodule.finrank_quotient, hfin_eq]
    omega
  -- Squeeze the exact filtration step dimensions G i / G (i + 1) to ballotDiff v i.
  have htel_general : ∀ (F : ℕ → ℕ), (∀ i, F (i + 1) ≤ F i) →
      (∑ i ∈ Finset.range (t + 1), (F i - F (i + 1))) = F 0 - F (t + 1) := by
    intro F hF
    let m := t
    change (∑ i ∈ Finset.range (m + 1), (F i - F (i + 1))) = F 0 - F (m + 1)
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : F (n + 1) ≤ F 0 := by
        clear ih
        induction n with
        | zero => exact hF 0
        | succ k ihk => exact (hF (k + 1)).trans ihk
      have h2 := hF (n + 1)
      omega
  have hsum_G : (∑ i ∈ Finset.range (t + 1),
      (Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)))) =
      Module.finrank 𝔽 (G 0) - Module.finrank 𝔽 (G (t + 1)) :=
    htel_general (fun i ↦ Module.finrank 𝔽 (G i))
      (fun i ↦ Submodule.finrank_mono (hG_anti i))
  have hG0_fin : Module.finrank 𝔽 (G 0) = v.choose t := by
    rw [hG_zero, finrank_top, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hGt_fin : Module.finrank 𝔽 (G (t + 1)) = 0 := by rw [hG_top_bot, finrank_bot]
  have hstep_eq : ∀ i ∈ Finset.range (t + 1),
      Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)) = ballotDiff v i := by
    have hsum_eq : ∑ i ∈ Finset.range (t + 1),
        (Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1))) =
        ∑ i ∈ Finset.range (t + 1), ballotDiff v i := by
      rw [hsum_G, hG0_fin, hGt_fin, Nat.sub_zero, sum_ballotDiff (by omega)]
    have hle_all : ∀ i ∈ Finset.range (t + 1),
        ballotDiff v i ≤ Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)) :=
      fun i hi ↦ hstep_lower i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    intro i hi
    by_contra! hne
    have hlt : ballotDiff v i < Module.finrank 𝔽 (G i) - Module.finrank 𝔽 (G (i + 1)) :=
      lt_of_le_of_ne (hle_all i hi) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum hle_all ⟨i, hi, hlt⟩
    omega
  -- Now intersect R = range (D t k) with the filtration G i.
  let R : Submodule 𝔽 (Set.powersetCard (Fin v) t → 𝔽) := LinearMap.range (D t k)
  let RG (i : ℕ) : Submodule 𝔽 (Set.powersetCard (Fin v) t → 𝔽) := R ⊓ G i
  have hR_anti : ∀ i, RG (i + 1) ≤ RG i := fun i ↦ inf_le_inf_left R (hG_anti i)
  have hsum_R : Module.finrank 𝔽 R = ∑ i ∈ Finset.range (t + 1),
      (Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 (RG (i + 1))) := by
    have htel := htel_general (fun i ↦ Module.finrank 𝔽 (RG i))
      (fun i ↦ Submodule.finrank_mono (hR_anti i))
    rw [htel]
    have h0 : RG 0 = R := by simp [RG, hG_zero]
    have ht1 : RG (t + 1) = ⊥ := by simp [RG, hG_top_bot]
    rw [h0, ht1, finrank_bot, Nat.sub_zero]
  have hstep_R_le : ∀ i ∈ Finset.range (t + 1),
      Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 (RG (i + 1)) ≤ ballotDiff v i := by
    intro i hi
    let p : Submodule 𝔽 (Set.powersetCard (Fin v) t → 𝔽) := RG i
    let q : Submodule 𝔽 (Set.powersetCard (Fin v) t → 𝔽) := G (i + 1)
    let Q_R : Submodule 𝔽 p := Submodule.comap p.subtype (p ⊓ q)
    let Q_G : Submodule 𝔽 (G i) := Submodule.comap (G i).subtype (G (i + 1))
    have hinj : ∃ f : (p ⧸ Q_R) →ₗ[𝔽] (G i ⧸ Q_G), Function.Injective f := by
      let Q_R' : Submodule 𝔽 p := Submodule.comap p.subtype p ⊓ Submodule.comap p.subtype q
      have hQ_eq : Q_R = Q_R' := Submodule.comap_inf p q p.subtype
      let iso0 : (p ⧸ Q_R) ≃ₗ[𝔽] (p ⧸ Q_R') := Submodule.quotEquivOfEq Q_R Q_R' hQ_eq
      let map1 : (p ⧸ Q_R') ≃ₗ[𝔽] (↥(p ⊔ q) ⧸ Submodule.comap (p ⊔ q).subtype q) :=
        LinearMap.quotientInfEquivSupQuotient p q
      let inc : ↥(p ⊔ q) →ₗ[𝔽] ↥(G i) :=
        Submodule.inclusion (sup_le inf_le_right (hG_anti i))
      let map2 : (↥(p ⊔ q) ⧸ Submodule.comap (p ⊔ q).subtype q) →ₗ[𝔽] (G i ⧸ Q_G) :=
        Submodule.mapQ _ _ inc (fun x hx ↦ by simpa [Q_G, inc] using hx)
      have hmap2_inj : Function.Injective map2 := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro qx hkx
        induction qx using Submodule.Quotient.induction_on with
        | H x =>
          change map2 (Submodule.Quotient.mk x) = 0 at hkx
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hkx
          change Submodule.Quotient.mk x = 0
          rw [Submodule.Quotient.mk_eq_zero]
          simpa [Q_G, inc] using hkx
      exact ⟨map2.comp (map1.toLinearMap.comp iso0.toLinearMap),
        hmap2_inj.comp (map1.injective.comp iso0.injective)⟩
    obtain ⟨f, hf⟩ := hinj
    have hle1 : Module.finrank 𝔽 (p ⧸ Q_R) ≤ Module.finrank 𝔽 (G i ⧸ Q_G) :=
      LinearMap.finrank_le_finrank_of_injective hf
    have hpq_eq : p ⊓ q = RG (i + 1) := by
      dsimp [p, q, RG]
      rw [inf_assoc, inf_eq_right.mpr (hG_anti i)]
    have hfin1 : Module.finrank 𝔽 (p ⧸ Q_R) =
        Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 (RG (i + 1)) := by
      have hle_pq : p ⊓ q ≤ p := inf_le_left
      have hcomap := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle_pq)
      have hsub_eq : Submodule.comap p.subtype (p ⊓ q) = Q_R := rfl
      have hfin_eq : Module.finrank 𝔽 Q_R = Module.finrank 𝔽 (RG (i + 1)) := by
        rw [← hsub_eq, hcomap]
        exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hpq_eq)
      rw [Submodule.finrank_quotient]
      change Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 Q_R = _
      rw [hfin_eq]
    have hfin2 : Module.finrank 𝔽 (G i ⧸ Q_G) = ballotDiff v i := by
      have hcomap := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hG_anti i))
      have hfin_eq : Module.finrank 𝔽 Q_G = Module.finrank 𝔽 (G (i + 1)) := hcomap
      rw [Submodule.finrank_quotient]
      change Module.finrank 𝔽 (G i) - Module.finrank 𝔽 Q_G = ballotDiff v i
      rw [hfin_eq, hstep_eq i hi]
    omega
  have hstep_R_eq : ∀ i ∈ Finset.range (t + 1),
      Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 (RG (i + 1)) =
        if ((k - i).choose (t - i) : 𝔽) = 0 then 0 else ballotDiff v i := by
    intro i hi
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hcoeff : ((k - i).choose (t - i) : 𝔽) = 0
    · have hR_le_ker : R ≤ LinearMap.ker (D i t) := by
        rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply]
        have hcomp := mulVecLin_subsetIncidenceMatrix_comp 𝔽 v (k := k) hit
        change ((D i t).comp (D t k)) g = 0
        rw [hcomp, hcoeff, zero_smul, LinearMap.zero_apply]
      have hinf_eq : RG (i + 1) = RG i := by
        dsimp [RG]
        rw [hG_succ i]
        exact le_antisymm (inf_le_inf_left R inf_le_left)
          (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hR_le_ker)))
      have hite : (if ((k - i).choose (t - i) : 𝔽) = 0 then 0 else ballotDiff v i) = 0 := by
        simp [hcoeff]
      rw [hinf_eq, Nat.sub_self, hite]
    · have hite : (if ((k - i).choose (t - i) : 𝔽) = 0 then 0 else ballotDiff v i) =
          ballotDiff v i := by simp [hcoeff]
      rw [hite]
      refine le_antisymm (hstep_R_le i hi) ?_
      have hik : i ≤ k := hit.trans htk
      have h2ik : i + k ≤ v := by omega
      have h2i : 2 * i ≤ v := by omega
      let B := {A : Finset (Fin v) // A ∈ ballotFinset v i}
      have hB_card : Fintype.card B = ballotDiff v i := by
        rw [Fintype.card_coe, card_ballotFinset v i h2i]
      let pairOf (A : B) : PairSystem v i :=
        (exists_pairSystem_of_isBallotSet i v A.1
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.2).1).2
          (Finset.mem_filter.mp A.2).2).choose
      have hexS : ∀ A : B, ∃ S : Finset (Fin v),
          S.card = k - i ∧ (∀ j, (pairOf A).b j ∉ S) ∧ (∀ j, (pairOf A).a j ∉ S) :=
        fun A ↦ (pairOf A).exists_complement_subset hik h2ik
      let g_vec (A : B) : Set.powersetCard (Fin v) k → 𝔽 :=
        (pairOf A).signedCube 𝔽 k (hexS A).choose
      let y_vec (A : B) : Set.powersetCard (Fin v) t → 𝔽 := D t k (g_vec A)
      have hy_mem : ∀ A : B, y_vec A ∈ RG i := by
        intro A
        refine ⟨⟨g_vec A, rfl⟩, ?_⟩
        change y_vec A ∈ G i
        simp only [G]
        rw [Submodule.mem_iInf]
        intro r
        rw [Submodule.mem_iInf]
        intro hr
        rw [Finset.mem_range] at hr
        have hrt : r ≤ t := Nat.le_of_lt (hr.trans_le hit)
        have hcomp := mulVecLin_subsetIncidenceMatrix_comp 𝔽 v (k := k) hrt
        change ((D r t).comp (D t k)) (g_vec A) = 0
        rw [hcomp, LinearMap.smul_apply]
        have hzero := (pairOf A).mulVec_signedCube_of_lt (𝔽 := 𝔽) (hexS A).choose_spec.1 hik
          (hexS A).choose_spec.2.1 (hexS A).choose_spec.2.2 hr
        change ((k - r).choose (t - r) : 𝔽) • D r k (g_vec A) = 0
        rw [show D r k (g_vec A) = 0 from hzero, smul_zero]
      have hy_img : ∀ A : B,
          D i t (y_vec A) = ((k - i).choose (t - i) : 𝔽) • (pairOf A).baseCube 𝔽 := by
        intro A
        have hcomp := mulVecLin_subsetIncidenceMatrix_comp 𝔽 v (k := k) hit
        change ((D i t).comp (D t k)) (g_vec A) = _
        rw [hcomp, LinearMap.smul_apply]
        congr 1
        exact (pairOf A).mulVec_signedCube_self (hexS A).choose_spec.1 hik
          (hexS A).choose_spec.2.1 (hexS A).choose_spec.2.2
      let Q_R : Submodule 𝔽 (RG i) := Submodule.comap (RG i).subtype (RG (i + 1))
      let q_vec (A : B) : (RG i) ⧸ Q_R := Submodule.Quotient.mk ⟨y_vec A, hy_mem A⟩
      have hq_li : LinearIndependent 𝔽 q_vec := by
        let psi : (RG i) ⧸ Q_R →ₗ[𝔽] (Set.powersetCard (Fin v) i → 𝔽) :=
          Submodule.liftQ Q_R ((D i t).comp (RG i).subtype) (by
            intro ⟨x, hx⟩ hxQ
            simp only [Q_R, Submodule.mem_comap, Submodule.coe_subtype, RG, Submodule.mem_inf,
              hG_succ i] at hxQ
            exact hxQ.2.2)
        have hli_base : LinearIndependent 𝔽
            (fun A : B ↦ ((k - i).choose (t - i) : 𝔽) • (pairOf A).baseCube 𝔽) :=
          (linearIndependent_baseCube_ballot 𝔽 v i).units_smul
            (fun _ ↦ Units.mk0 _ hcoeff)
        have hcomp : (fun A : B ↦ psi (q_vec A)) =
            fun A : B ↦ ((k - i).choose (t - i) : 𝔽) • (pairOf A).baseCube 𝔽 := by
          ext A R'
          simp only [psi, q_vec, Submodule.liftQ_apply]
          exact congrFun (hy_img A) R'
        rw [← hcomp] at hli_base
        exact hli_base.of_comp psi
      have hq_le : ballotDiff v i ≤ Module.finrank 𝔽 ((RG i) ⧸ Q_R) := by
        rw [← hB_card]
        exact hq_li.fintype_card_le_finrank
      have hfin_R : Module.finrank 𝔽 ((RG i) ⧸ Q_R) =
          Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 (RG (i + 1)) := by
        have hfin_eq : Module.finrank 𝔽 Q_R = Module.finrank 𝔽 (RG (i + 1)) :=
          LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hR_anti i))
        rw [Submodule.finrank_quotient]
        change Module.finrank 𝔽 (RG i) - Module.finrank 𝔽 Q_R = _
        rw [hfin_eq]
      omega
  rw [Matrix.rank]
  change Module.finrank 𝔽 R = _
  rw [hsum_R, Finset.sum_congr rfl hstep_R_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : ((k - i).choose (t - i) : 𝔽) = 0
  · simp [h0]
  · simp [h0]

/-- General field rank formula for `subsetIncidenceMatrix`: for any field `𝔽` and finite set `V`,
when `k ≤ Fintype.card V` and `t ≤ min k (Fintype.card V - k)`, the rank of `W_{t, k}` over `𝔽`
equals `∑ i, (|V|.choose i - |V|.choose (i - 1))` summed over `0 ≤ i ≤ t` for which
`(k - i).choose (t - i) ≠ 0` in `𝔽`. -/
theorem rank_subsetIncidenceMatrix_field {𝔽 V : Type*} [Field 𝔽] [DecidableEq 𝔽] [Fintype V]
    [DecidableEq V] {t k : ℕ} (hk : k ≤ Fintype.card V)
    (ht : t ≤ min k (Fintype.card V - k)) :
    (subsetIncidenceMatrix 𝔽 V t k).rank =
      ∑ i ∈ (Finset.range (t + 1)).filter (fun i ↦ ((k - i).choose (t - i) : 𝔽) ≠ 0),
        ((Fintype.card V).choose i - if i = 0 then 0 else (Fintype.card V).choose (i - 1)) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hreidx := reindex_subsetIncidenceMatrix 𝔽 e t k
  rw [← Matrix.rank_reindex (powersetCardEquiv e t) (powersetCardEquiv e k)
    (subsetIncidenceMatrix 𝔽 V t k), hreidx]
  simpa [ballotDiff] using rank_subsetIncidenceMatrix_fin 𝔽 (Fintype.card V) t k hk ht

end WilsonRank

end Papers.arxiv_1501_05181
