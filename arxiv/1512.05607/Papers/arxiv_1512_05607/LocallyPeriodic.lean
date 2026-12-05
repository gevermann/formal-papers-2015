module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Chlebík, "On the Erdős
   similarity problem", arXiv:1512.05607v1, https://arxiv.org/abs/1512.05607. Original paper
   copyright (c) 2015 Miroslav Chlebík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1512_05607.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Deterministic Locally Periodic Layering

This module formalizes Section 2 (Deterministic locally periodic layering) of Miroslav Chlebík,
*On the Erdős similarity problem* (`arXiv:1512.05607v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1512_05607.IsEpsFineTuple`, `Papers.arxiv_1512_05607.IsEpsFine`,
  `Papers.arxiv_1512_05607.IsDeltaSeparatedTuple`, `Papers.arxiv_1512_05607.IsDeltaSeparated`,
  `Papers.arxiv_1512_05607.IsRelativelyEpsFineTuple`,
  `Papers.arxiv_1512_05607.IsRelativelyEpsFine`,
  `Papers.arxiv_1512_05607.IsRelativelyDeltaSeparatedTuple`,
  `Papers.arxiv_1512_05607.IsRelativelyDeltaSeparated`: fine, separated, relatively fine, and
  relatively separated finite patterns, pairwise distance characterization, and affine invariance.
* `Papers.arxiv_1512_05607.IsArbitrarilyRelativelyFine`,
  `Papers.arxiv_1512_05607.maxComplComponentLen`,
  `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_iff_forall_relEpsFine_of_isBounded`,
  `Papers.arxiv_1512_05607.IsArbitrarilyRelativelyFine.infinite`,
  `Papers.arxiv_1512_05607.IsArbitrarilyRelativelyFine.diff_finite`,
  `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_iff_sInf_maxComplComponentLen_eq_zero`:
  arbitrarily relatively fine sets and complementary gap-length infimum characterization.
* `Papers.arxiv_1512_05607.bushOuterMeasure_unitSquare_le_of_strictAnti`,
  `Papers.arxiv_1512_05607.not_isUniversalFiniteCompl_of_isArbitrarilyRelativelyFine`,
  `Papers.arxiv_1512_05607.exists_isOpen_inter_infinite_of_isArbitrarilyRelativelyFine`:
  deterministic periodic covering bound, non-universality, and cofinite-copy avoidance.
* `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_range_of_isZeroSequence_ratio_tendsto_one`,
  `Papers.arxiv_1512_05607.clusterZeroSeq`,
  `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_range_of_tendsto_atTop_gap_lt`,
  `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_range_of_tendsto_atTop_sub_tendsto_zero`,
  `Papers.arxiv_1512_05607.isArbitrarilyRelativelyFine_rpow_nat_add_one`,
  `Papers.arxiv_1512_05607.IsRelativelyEpsFineTuple.exists_subtuple_relSeparated_relFine`,
  `Papers.arxiv_1512_05607.IsArbitrarilyRelativelyFine.exists_relSeparated_relFine`:
  bounded/unbounded examples, $\{k^\alpha\}_{k=1}^\infty$ ($\alpha \in (0, 1)$), and greedy
  subpattern extraction.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 2, lines 360–456, and Section 1,
line 135):
* Fine/separated patterns and gap criterion (lines 366–393): `IsEpsFine*`, `IsDeltaSeparated*`,
  `IsRelativelyEpsFine*`, `IsRelativelyDeltaSeparated*`, `IsArbitrarilyRelativelyFine`,
  `maxComplComponentLen`, `isArbitrarilyRelativelyFine_iff_sInf_maxComplComponentLen_eq_zero`.
* `\label{three}` (Lemma 3, line 396) and `\label{four}` (Theorem 4, lines 403–424):
  `bushOuterMeasure_unitSquare_le_of_strictAnti`,
  `not_isUniversalFiniteCompl_of_isArbitrarilyRelativelyFine`,
  `exists_isOpen_inter_infinite_of_isArbitrarilyRelativelyFine`.
* `\label{five}` (Example 5, lines 427–435), Example 6 (lines 439–449), line 135, and Remark
  (lines 451–455): `isArbitrarilyRelativelyFine_range_of_isZeroSequence_ratio_tendsto_one`,
  `clusterZeroSeq`, `isArbitrarilyRelativelyFine_range_of_tendsto_atTop_gap_lt`,
  `isArbitrarilyRelativelyFine_rpow_nat_add_one`,
  `IsArbitrarilyRelativelyFine.exists_relSeparated_relFine`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Finite strictly decreasing enumerations and telescoping differences -/

private lemma sum_fin_sub {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    (∑ i : Fin (k - 1), (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩)) =
      f ⟨0, by omega⟩ - f ⟨k - 1, by omega⟩ := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h1 := ih (by omega) (fun i : Fin (n + 1) ↦ f ⟨i.1, by omega⟩)
      change (∑ i : Fin (n + 1), (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩)) =
        f ⟨0, by omega⟩ - f ⟨n + 1, by omega⟩
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩)) +
          (f ⟨n, by omega⟩ - f ⟨n + 1, by omega⟩) = f ⟨0, by omega⟩ - f ⟨n + 1, by omega⟩
      change (∑ i : Fin n, (f ⟨i.1, by omega⟩ - f ⟨i.1 + 1, by omega⟩)) =
        f ⟨0, by omega⟩ - f ⟨n, by omega⟩ at h1
      linarith

private lemma strictAnti_rev_fin (k : ℕ) : StrictAnti (Fin.rev : Fin k → Fin k) :=
  fun _ _ hij ↦ Fin.rev_lt_rev.mpr hij

/-- A subset `Y ⊆ ℝ` is the range of a strictly decreasing tuple `y : Fin k → ℝ` with `2 ≤ k` iff
`Y` is finite and `2 ≤ Y.ncard`. -/
theorem exists_strictAnti_range_eq_iff {Y : Set ℝ} :
    (∃ (k : ℕ) (_ : 2 ≤ k) (y : Fin k → ℝ), StrictAnti y ∧ Set.range y = Y) ↔
      Y.Finite ∧ 2 ≤ Y.ncard := by
  refine ⟨fun ⟨k, hk, y, hy, hY⟩ ↦ ?_, fun ⟨hfin, hcard⟩ ↦ ?_⟩
  · subst hY; rw [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
    exact ⟨Set.finite_range y, hk⟩
  · let F : Finset ℝ := hfin.toFinset
    have hFcard : F.card = Y.ncard := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    let e := F.orderEmbOfFin rfl
    have hrange : Set.range (fun i : Fin F.card ↦ e i.rev) = Y :=
      (Function.Surjective.range_comp Fin.rev_surjective e).trans
        ((Finset.range_orderEmbOfFin F rfl).trans hfin.coe_toFinset)
    exact ⟨F.card, by omega, _, e.strictMono.comp_strictAnti (strictAnti_rev_fin F.card), hrange⟩

private lemma strictAnti_tuple_unique {k₁ k₂ : ℕ} {y₁ : Fin k₁ → ℝ} {y₂ : Fin k₂ → ℝ}
    (hy₁ : StrictAnti y₁) (hy₂ : StrictAnti y₂) (hr : Set.range y₁ = Set.range y₂) :
    ∃ h : k₁ = k₂, ∀ i : Fin k₁, y₁ i = y₂ (Fin.cast h i) := by
  have hk : k₁ = k₂ := by
    have c₁ := Set.ncard_range_of_injective hy₁.injective
    have c₂ := Set.ncard_range_of_injective hy₂.injective
    rw [Nat.card_fin] at c₁ c₂; rw [hr] at c₁; omega
  subst hk; exact ⟨rfl, fun i ↦ by rw [(hy₁.range_inj_of_wellFoundedGT hy₂).mp hr]; rfl⟩

/-! ### Fine and separated finite patterns -/

/-- A tuple `y : Fin k → ℝ` (`2 ≤ k`) is *`ε`-fine* if it is strictly decreasing and every
consecutive gap satisfies `y_i - y_{i+1} ≤ ε`. -/
def IsEpsFineTuple {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (ε : ℝ) : Prop :=
  StrictAnti y ∧ ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ ε
theorem isEpsFineTuple_def {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (ε : ℝ) : IsEpsFineTuple hk y ε =
    (StrictAnti y ∧ ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ ε) := by rfl
@[simp, grind =] theorem isEpsFineTuple_iff {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ} :
    IsEpsFineTuple hk y ε ↔
      StrictAnti y ∧ ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ ε := by rfl

/-- A finite subset `Y ⊆ ℝ` is *`ε`-fine* if `Y` is the range of an `ε`-fine tuple (`2 ≤ k`). -/
def IsEpsFine (Y : Set ℝ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsEpsFineTuple hk y ε
theorem isEpsFine_def (Y : Set ℝ) (ε : ℝ) : IsEpsFine Y ε =
    (∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsEpsFineTuple hk y ε) := by rfl
@[simp, grind =] theorem isEpsFine_iff {Y : Set ℝ} {ε : ℝ} : IsEpsFine Y ε ↔
    ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsEpsFineTuple hk y ε := by rfl

/-- Characterization of `IsEpsFine` on the range of any strictly decreasing tuple. -/
theorem isEpsFine_range_iff {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ} (hy : StrictAnti y) {ε : ℝ} :
    IsEpsFine (Set.range y) ε ↔ IsEpsFineTuple hk y ε := by
  refine ⟨fun ⟨_, _, y', hr, hfine⟩ ↦ ?_, fun h ↦ ⟨k, hk, y, rfl, h⟩⟩
  obtain ⟨rfl, heq⟩ := strictAnti_tuple_unique hy hfine.1 hr.symm
  exact (funext heq : y = y') ▸ hfine

theorem IsEpsFineTuple.pos {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ}
    (h : IsEpsFineTuple hk y ε) : 0 < ε := by
  have hlt : y ⟨1, by omega⟩ < y ⟨0, by omega⟩ := h.1 (Fin.mk_lt_mk.mpr zero_lt_one)
  have hle := h.2 ⟨0, by omega⟩; change y ⟨0, by omega⟩ - y ⟨1, by omega⟩ ≤ ε at hle; linarith
theorem IsEpsFineTuple.mono {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsEpsFineTuple hk y ε₁) (hε : ε₁ ≤ ε₂) : IsEpsFineTuple hk y ε₂ :=
  ⟨h.1, fun i ↦ (h.2 i).trans hε⟩
theorem IsEpsFine.finite {Y : Set ℝ} {ε : ℝ} (h : IsEpsFine Y ε) : Y.Finite := by
  obtain ⟨_, _, y, rfl, _⟩ := h; exact Set.finite_range y
theorem IsEpsFine.two_le_ncard {Y : Set ℝ} {ε : ℝ} (h : IsEpsFine Y ε) : 2 ≤ Y.ncard := by
  obtain ⟨k, hk, y, rfl, hy, _⟩ := h; rwa [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
theorem IsEpsFine.pos {Y : Set ℝ} {ε : ℝ} (h : IsEpsFine Y ε) : 0 < ε := by
  obtain ⟨_, _, _, _, hy⟩ := h; exact hy.pos
theorem IsEpsFine.mono {Y : Set ℝ} {ε₁ ε₂ : ℝ} (h : IsEpsFine Y ε₁) (hε : ε₁ ≤ ε₂) :
    IsEpsFine Y ε₂ := by obtain ⟨k, hk, y, rfl, hy⟩ := h; exact ⟨k, hk, y, rfl, hy.mono hε⟩

/-- A tuple `y : Fin k → ℝ` (`2 ≤ k`) is *`δ`-separated* if it is strictly decreasing and every
consecutive gap satisfies `δ ≤ y_i - y_{i+1}`. -/
def IsDeltaSeparatedTuple {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (δ : ℝ) : Prop :=
  StrictAnti y ∧ ∀ i : Fin (k - 1), δ ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩
theorem isDeltaSeparatedTuple_def {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (δ : ℝ) :
    IsDeltaSeparatedTuple hk y δ =
      (StrictAnti y ∧ ∀ i : Fin (k - 1), δ ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) := by rfl
@[simp, grind =] theorem isDeltaSeparatedTuple_iff {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ} :
    IsDeltaSeparatedTuple hk y δ ↔
      StrictAnti y ∧ ∀ i : Fin (k - 1), δ ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ := by rfl

/-- A finite subset `Y ⊆ ℝ` is *`δ`-separated* if `Y` is the range of a `δ`-separated tuple. -/
def IsDeltaSeparated (Y : Set ℝ) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsDeltaSeparatedTuple hk y δ
theorem isDeltaSeparated_def (Y : Set ℝ) (δ : ℝ) : IsDeltaSeparated Y δ =
    (∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsDeltaSeparatedTuple hk y δ) := by
  rfl
@[simp, grind =] theorem isDeltaSeparated_iff {Y : Set ℝ} {δ : ℝ} : IsDeltaSeparated Y δ ↔
    ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsDeltaSeparatedTuple hk y δ := by
  rfl

/-- Characterization of `IsDeltaSeparated` on the range of any strictly decreasing tuple. -/
theorem isDeltaSeparated_range_iff {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ} (hy : StrictAnti y)
    {δ : ℝ} : IsDeltaSeparated (Set.range y) δ ↔ IsDeltaSeparatedTuple hk y δ := by
  refine ⟨fun ⟨_, _, y', hr, hsep⟩ ↦ ?_, fun h ↦ ⟨k, hk, y, rfl, h⟩⟩
  obtain ⟨rfl, heq⟩ := strictAnti_tuple_unique hy hsep.1 hr.symm; exact (funext heq : y = y') ▸ hsep

theorem IsDeltaSeparatedTuple.mono {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ₁ δ₂ : ℝ}
    (h : IsDeltaSeparatedTuple hk y δ₂) (hδ : δ₁ ≤ δ₂) : IsDeltaSeparatedTuple hk y δ₁ :=
  ⟨h.1, fun i ↦ hδ.trans (h.2 i)⟩
theorem IsDeltaSeparatedTuple.span_ge {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ}
    (h : IsDeltaSeparatedTuple hk y δ) :
    ((k - 1 : ℕ) : ℝ) * δ ≤ y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ := by
  rw [← sum_fin_sub (by omega) y]
  exact (by simp : ((k - 1 : ℕ) : ℝ) * δ = ∑ _i : Fin (k - 1), δ).trans_le
    (Finset.sum_le_sum fun i _ ↦ h.2 i)
theorem IsDeltaSeparated.finite {Y : Set ℝ} {δ : ℝ} (h : IsDeltaSeparated Y δ) : Y.Finite := by
  obtain ⟨_, _, y, rfl, _⟩ := h; exact Set.finite_range y
theorem IsDeltaSeparated.two_le_ncard {Y : Set ℝ} {δ : ℝ} (h : IsDeltaSeparated Y δ) :
    2 ≤ Y.ncard := by
  obtain ⟨k, hk, y, rfl, hy, _⟩ := h; rwa [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
theorem IsDeltaSeparated.mono {Y : Set ℝ} {δ₁ δ₂ : ℝ} (h : IsDeltaSeparated Y δ₂) (hδ : δ₁ ≤ δ₂) :
    IsDeltaSeparated Y δ₁ := by obtain ⟨k, hk, y, rfl, hy⟩ := h; exact ⟨k, hk, y, rfl, hy.mono hδ⟩

/-- Pairwise distance characterization of `IsDeltaSeparated`: `Y` is finite with `2 ≤ Y.ncard` and
distinct elements of `Y` are at distance at least `δ`. -/
theorem isDeltaSeparated_iff_pairwise {Y : Set ℝ} {δ : ℝ} : IsDeltaSeparated Y δ ↔
    Y.Finite ∧ 2 ≤ Y.ncard ∧ ∀ x ∈ Y, ∀ z ∈ Y, x ≠ z → δ ≤ |x - z| := by
  refine ⟨fun h ↦ ⟨h.finite, h.two_le_ncard, ?_⟩, fun ⟨hfin, hcard, hpair⟩ ↦ ?_⟩
  · obtain ⟨k, hk, y, rfl, hy, hgap⟩ := h; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rcases lt_or_gt_of_ne (fun h' : i = j ↦ hij (congr_arg y h')) with hlt | hgt
    · have hle_j : y j ≤ y ⟨i.1 + 1, by omega⟩ := hy.antitone (Fin.mk_le_mk.mpr hlt)
      have hstep := hgap ⟨i.1, by omega⟩; rw [abs_of_pos (sub_pos.mpr (hy hlt))]
      change δ ≤ y ⟨i.1, by omega⟩ - y j; linarith
    · have hle_i : y i ≤ y ⟨j.1 + 1, by omega⟩ := hy.antitone (Fin.mk_le_mk.mpr hgt)
      have hstep := hgap ⟨j.1, by omega⟩; rw [abs_of_neg (sub_neg.mpr (hy hgt))]
      change δ ≤ -(y i - y ⟨j.1, by omega⟩); linarith
  · obtain ⟨k, hk, y, hy, rfl⟩ := exists_strictAnti_range_eq_iff.mpr ⟨hfin, hcard⟩
    refine ⟨k, hk, y, rfl, hy, fun i ↦ ?_⟩
    have hgt : y ⟨i.1 + 1, by omega⟩ < y ⟨i.1, by omega⟩ := hy (Fin.mk_lt_mk.mpr (by omega))
    simpa [abs_of_pos (sub_pos.mpr hgt)] using
      hpair _ ⟨⟨i.1, by omega⟩, rfl⟩ _ ⟨⟨i.1 + 1, by omega⟩, rfl⟩ hgt.ne'

/-- A tuple `y : Fin k → ℝ` (`2 ≤ k`) is *relatively `ε`-fine* if it is strictly decreasing and
`(y_i - y_{i+1}) / (y_1 - y_k) ≤ ε` for every `i`. -/
def IsRelativelyEpsFineTuple {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (ε : ℝ) : Prop :=
  StrictAnti y ∧ ∀ i : Fin (k - 1),
    (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) / (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) ≤ ε
theorem isRelativelyEpsFineTuple_def {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (ε : ℝ) :
    IsRelativelyEpsFineTuple hk y ε = (StrictAnti y ∧ ∀ i : Fin (k - 1),
      (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) /
        (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) ≤ ε) := by rfl
@[simp, grind =] theorem isRelativelyEpsFineTuple_iff {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ}
    {ε : ℝ} : IsRelativelyEpsFineTuple hk y ε ↔ StrictAnti y ∧ ∀ i : Fin (k - 1),
      (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) /
        (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) ≤ ε := by rfl

/-- Multiplicative gap characterization of `IsRelativelyEpsFineTuple`. -/
theorem isRelativelyEpsFineTuple_iff_mul {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ} :
    IsRelativelyEpsFineTuple hk y ε ↔ StrictAnti y ∧ ∀ i : Fin (k - 1),
      y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) :=
  and_congr_right fun hy ↦ forall_congr' fun _ ↦
    div_le_iff₀ (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega))))

/-- Equivalence between `IsRelativelyEpsFineTuple` and `IsEpsFineTuple` scaled by `y_1 - y_k`. -/
theorem isRelativelyEpsFineTuple_iff_isEpsFineTuple {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ} :
    IsRelativelyEpsFineTuple hk y ε ↔
      IsEpsFineTuple hk y (ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) :=
  isRelativelyEpsFineTuple_iff_mul

/-- A finite subset `Y ⊆ ℝ` is *relatively `ε`-fine* if it is the range of a relatively `ε`-fine
tuple of length at least `2`. -/
def IsRelativelyEpsFine (Y : Set ℝ) (ε : ℝ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsRelativelyEpsFineTuple hk y ε
theorem isRelativelyEpsFine_def (Y : Set ℝ) (ε : ℝ) : IsRelativelyEpsFine Y ε =
    (∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      Set.range y = Y ∧ IsRelativelyEpsFineTuple hk y ε) := by rfl
@[simp, grind =] theorem isRelativelyEpsFine_iff {Y : Set ℝ} {ε : ℝ} :
    IsRelativelyEpsFine Y ε ↔ ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      Set.range y = Y ∧ IsRelativelyEpsFineTuple hk y ε := by rfl

/-- Characterization of `IsRelativelyEpsFine` on the range of any strictly decreasing tuple. -/
theorem isRelativelyEpsFine_range_iff {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ} (hy : StrictAnti y)
    {ε : ℝ} : IsRelativelyEpsFine (Set.range y) ε ↔ IsRelativelyEpsFineTuple hk y ε := by
  refine ⟨fun ⟨_, _, y', hr, hfine⟩ ↦ ?_, fun h ↦ ⟨k, hk, y, rfl, h⟩⟩
  obtain ⟨rfl, heq⟩ := strictAnti_tuple_unique hy hfine.1 hr.symm
  exact (funext heq : y = y') ▸ hfine

theorem IsRelativelyEpsFineTuple.pos {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ}
    (h : IsRelativelyEpsFineTuple hk y ε) : 0 < ε :=
  (div_pos (sub_pos.mpr (h.1 (Fin.mk_lt_mk.mpr zero_lt_one)))
    (sub_pos.mpr (h.1 (Fin.mk_lt_mk.mpr (by omega))))).trans_le (h.2 ⟨0, by omega⟩)
theorem IsRelativelyEpsFineTuple.mono {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsRelativelyEpsFineTuple hk y ε₁) (hε : ε₁ ≤ ε₂) : IsRelativelyEpsFineTuple hk y ε₂ :=
  ⟨h.1, fun i ↦ (h.2 i).trans hε⟩
theorem IsRelativelyEpsFineTuple.card_ge {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {ε : ℝ}
    (h : IsRelativelyEpsFineTuple hk y ε) : 1 / ε + 1 ≤ (k : ℝ) := by
  have hε : 0 < ε := h.pos
  have hspan : 0 < y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ :=
    sub_pos.mpr (h.1 (Fin.mk_lt_mk.mpr (by omega)))
  rw [isRelativelyEpsFineTuple_iff_mul] at h
  have hsum : y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ ≤
      ((k - 1 : ℕ) : ℝ) * (ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) := by
    conv_lhs => rw [← sum_fin_sub (by omega) y]
    exact (Finset.sum_le_sum fun i _ ↦ h.2 i).trans_eq (by simp)
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith [(div_le_iff₀ hε).mpr (show 1 ≤ ((k : ℝ) - 1) * ε by rw [← hk1]; nlinarith)]

theorem IsRelativelyEpsFine.finite {Y : Set ℝ} {ε : ℝ} (h : IsRelativelyEpsFine Y ε) : Y.Finite :=
  by obtain ⟨_, _, y, rfl, _⟩ := h; exact Set.finite_range y
theorem IsRelativelyEpsFine.two_le_ncard {Y : Set ℝ} {ε : ℝ} (h : IsRelativelyEpsFine Y ε) :
    2 ≤ Y.ncard := by
  obtain ⟨k, hk, y, rfl, hy, _⟩ := h; rwa [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
theorem IsRelativelyEpsFine.pos {Y : Set ℝ} {ε : ℝ} (h : IsRelativelyEpsFine Y ε) : 0 < ε := by
  obtain ⟨_, _, _, _, hy⟩ := h; exact hy.pos
theorem IsRelativelyEpsFine.mono {Y : Set ℝ} {ε₁ ε₂ : ℝ} (h : IsRelativelyEpsFine Y ε₁)
    (hε : ε₁ ≤ ε₂) : IsRelativelyEpsFine Y ε₂ := by
  obtain ⟨k, hk, y, rfl, hy⟩ := h; exact ⟨k, hk, y, rfl, hy.mono hε⟩
theorem IsRelativelyEpsFine.ncard_ge {Y : Set ℝ} {ε : ℝ} (h : IsRelativelyEpsFine Y ε) :
    1 / ε + 1 ≤ (Y.ncard : ℝ) := by
  obtain ⟨k, hk, y, rfl, hy⟩ := h
  rw [Set.ncard_range_of_injective hy.1.injective, Nat.card_fin]; exact hy.card_ge

/-- A tuple `y : Fin k → ℝ` (`2 ≤ k`) is *relatively `δ`-separated* if it is strictly decreasing
and `δ ≤ (y_i - y_{i+1}) / (y_1 - y_k)` for every `i`. -/
def IsRelativelyDeltaSeparatedTuple {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (δ : ℝ) : Prop :=
  StrictAnti y ∧ ∀ i : Fin (k - 1),
    δ ≤ (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) / (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)
theorem isRelativelyDeltaSeparatedTuple_def {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ) (δ : ℝ) :
    IsRelativelyDeltaSeparatedTuple hk y δ = (StrictAnti y ∧ ∀ i : Fin (k - 1),
      δ ≤ (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) /
        (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) := by rfl
@[simp, grind =] theorem isRelativelyDeltaSeparatedTuple_iff {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ}
    {δ : ℝ} : IsRelativelyDeltaSeparatedTuple hk y δ ↔ StrictAnti y ∧ ∀ i : Fin (k - 1),
      δ ≤ (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) /
        (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) := by rfl

/-- Multiplicative gap characterization of `IsRelativelyDeltaSeparatedTuple`. -/
theorem isRelativelyDeltaSeparatedTuple_iff_mul {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ} :
    IsRelativelyDeltaSeparatedTuple hk y δ ↔ StrictAnti y ∧ ∀ i : Fin (k - 1),
      δ * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ :=
  and_congr_right fun hy ↦ forall_congr' fun _ ↦
    le_div_iff₀ (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega))))

/-- Equivalence between `IsRelativelyDeltaSeparatedTuple` and `IsDeltaSeparatedTuple` scaled by
`y_1 - y_k`. -/
theorem isRelativelyDeltaSeparatedTuple_iff_isDeltaSeparatedTuple {k : ℕ} {hk : 2 ≤ k}
    {y : Fin k → ℝ} {δ : ℝ} : IsRelativelyDeltaSeparatedTuple hk y δ ↔
      IsDeltaSeparatedTuple hk y (δ * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) :=
  isRelativelyDeltaSeparatedTuple_iff_mul

/-- A finite subset `Y ⊆ ℝ` is *relatively `δ`-separated* if it is the range of a relatively
`δ`-separated tuple of length at least `2`. -/
def IsRelativelyDeltaSeparated (Y : Set ℝ) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ), Set.range y = Y ∧ IsRelativelyDeltaSeparatedTuple hk y δ
theorem isRelativelyDeltaSeparated_def (Y : Set ℝ) (δ : ℝ) : IsRelativelyDeltaSeparated Y δ =
    (∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      Set.range y = Y ∧ IsRelativelyDeltaSeparatedTuple hk y δ) := by rfl
@[simp, grind =] theorem isRelativelyDeltaSeparated_iff {Y : Set ℝ} {δ : ℝ} :
    IsRelativelyDeltaSeparated Y δ ↔ ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      Set.range y = Y ∧ IsRelativelyDeltaSeparatedTuple hk y δ := by rfl

/-- Characterization of `IsRelativelyDeltaSeparated` on the range of any strictly decreasing
tuple. -/
theorem isRelativelyDeltaSeparated_range_iff {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ}
    (hy : StrictAnti y) {δ : ℝ} :
    IsRelativelyDeltaSeparated (Set.range y) δ ↔ IsRelativelyDeltaSeparatedTuple hk y δ := by
  refine ⟨fun ⟨_, _, y', hr, hsep⟩ ↦ ?_, fun h ↦ ⟨k, hk, y, rfl, h⟩⟩
  obtain ⟨rfl, heq⟩ := strictAnti_tuple_unique hy hsep.1 hr.symm; exact (funext heq : y = y') ▸ hsep

theorem IsRelativelyDeltaSeparatedTuple.mono {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ₁ δ₂ : ℝ}
    (h : IsRelativelyDeltaSeparatedTuple hk y δ₂) (hδ : δ₁ ≤ δ₂) :
    IsRelativelyDeltaSeparatedTuple hk y δ₁ := ⟨h.1, fun i ↦ hδ.trans (h.2 i)⟩
theorem IsRelativelyDeltaSeparatedTuple.mul_sub_one_le_one {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ}
    {δ : ℝ} (h : IsRelativelyDeltaSeparatedTuple hk y δ) : ((k - 1 : ℕ) : ℝ) * δ ≤ 1 := by
  have hspan : 0 < y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ :=
    sub_pos.mpr (h.1 (Fin.mk_lt_mk.mpr (by omega)))
  nlinarith [(isRelativelyDeltaSeparatedTuple_iff_isDeltaSeparatedTuple.mp h).span_ge]
theorem IsRelativelyDeltaSeparatedTuple.le_one {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparatedTuple hk y δ) : δ ≤ 1 := by
  have h1 := h.mul_sub_one_le_one
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  rcases le_or_gt δ 0 with hδ | hδ <;> nlinarith
theorem IsRelativelyDeltaSeparatedTuple.card_le {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparatedTuple hk y δ) (hδ : 0 < δ) : (k : ℝ) ≤ 1 / δ + 1 := by
  have h1 := h.mul_sub_one_le_one
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1; linarith [(le_div_iff₀ hδ).mpr h1]

/-- Translation invariance of `IsRelativelyDeltaSeparatedTuple`. -/
theorem IsRelativelyDeltaSeparatedTuple.sub_const {k : ℕ} {hk : 2 ≤ k} {y : Fin k → ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparatedTuple hk y δ) (c : ℝ) :
    IsRelativelyDeltaSeparatedTuple hk (fun i ↦ y i - c) δ :=
  ⟨fun _ _ hij ↦ sub_lt_sub_right (h.1 hij) c,
    fun i ↦ by simpa [sub_sub_sub_cancel_right] using h.2 i⟩

theorem IsRelativelyDeltaSeparated.finite {Y : Set ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparated Y δ) : Y.Finite := by
  obtain ⟨_, _, y, rfl, _⟩ := h; exact Set.finite_range y
theorem IsRelativelyDeltaSeparated.two_le_ncard {Y : Set ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparated Y δ) : 2 ≤ Y.ncard := by
  obtain ⟨k, hk, y, rfl, hy, _⟩ := h; rwa [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
theorem IsRelativelyDeltaSeparated.mono {Y : Set ℝ} {δ₁ δ₂ : ℝ}
    (h : IsRelativelyDeltaSeparated Y δ₂) (hδ : δ₁ ≤ δ₂) : IsRelativelyDeltaSeparated Y δ₁ := by
  obtain ⟨k, hk, y, rfl, hy⟩ := h; exact ⟨k, hk, y, rfl, hy.mono hδ⟩
theorem IsRelativelyDeltaSeparated.le_one {Y : Set ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparated Y δ) : δ ≤ 1 := by obtain ⟨_, _, _, _, hy⟩ := h; exact hy.le_one
theorem IsRelativelyDeltaSeparated.ncard_le {Y : Set ℝ} {δ : ℝ}
    (h : IsRelativelyDeltaSeparated Y δ) (hδ : 0 < δ) : (Y.ncard : ℝ) ≤ 1 / δ + 1 := by
  obtain ⟨k, hk, y, rfl, hy⟩ := h
  rw [Set.ncard_range_of_injective hy.1.injective, Nat.card_fin]; exact hy.card_le hδ

/-- Invariance of `IsRelativelyDeltaSeparated` under nonconstant similarities `x ↦ α + β * x`. -/
theorem isRelativelyDeltaSeparated_affine_image_iff {α β : ℝ} (hβ : β ≠ 0) (Y : Set ℝ) (δ : ℝ) :
    IsRelativelyDeltaSeparated ((fun x ↦ α + β * x) '' Y) δ ↔ IsRelativelyDeltaSeparated Y δ := by
  have himp : ∀ {a b : ℝ}, b ≠ 0 → ∀ {S : Set ℝ}, IsRelativelyDeltaSeparated S δ →
      IsRelativelyDeltaSeparated ((fun x ↦ a + b * x) '' S) δ := by
    rintro a b hb _ ⟨k, hk, y, rfl, hy, hsep⟩
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · let z : Fin k → ℝ := fun i ↦ a + b * y ⟨k - 1 - i.1, by omega⟩
      have hz_anti : StrictAnti z := fun i j hij ↦ by
        dsimp only [z]
        have hlt : y ⟨k - 1 - i.1, by omega⟩ < y ⟨k - 1 - j.1, by omega⟩ :=
          hy (Fin.mk_lt_mk.mpr (by omega))
        linarith [mul_lt_mul_of_neg_left hlt hb_neg]
      have hz_range : Set.range z = (fun x ↦ a + b * x) '' Set.range y := by
        ext w; simp only [z, Set.mem_range, Set.mem_image]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨y ⟨k - 1 - i.1, by omega⟩, ⟨_, rfl⟩, hi⟩, ?_⟩
        rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        have hj_eq : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = j := by ext; dsimp; omega
        exact ⟨⟨k - 1 - j.1, by omega⟩, by simp [hj_eq]⟩
      refine ⟨k, hk, z, hz_range, hz_anti, fun i ↦ ?_⟩
      let j : Fin (k - 1) := ⟨k - 2 - i.1, by omega⟩
      have hnum : z ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩ =
          (-b) * (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) := by
        dsimp [z, j]
        have heq1 : (⟨k - 1 - i.1, by omega⟩ : Fin k) = ⟨k - 2 - i.1 + 1, by omega⟩ := by
          ext; dsimp; omega
        have heq2 : (⟨k - 1 - (i.1 + 1), by omega⟩ : Fin k) = ⟨k - 2 - i.1, by omega⟩ := by
          ext; dsimp; omega
        rw [heq1, heq2]; ring
      have hden : z ⟨0, by omega⟩ - z ⟨k - 1, by omega⟩ =
          (-b) * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) := by
        dsimp [z]
        have hk0 : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := by ext; simp
        rw [hk0]; ring
      rw [hnum, hden, mul_div_mul_left _ _ (by linarith)]; exact hsep j
    · let z : Fin k → ℝ := fun i ↦ a + b * y i
      have hz_anti : StrictAnti z := fun _ _ hij ↦ by
        dsimp [z]; linarith [mul_lt_mul_of_pos_left (hy hij) hb_pos]
      refine ⟨k, hk, z, Set.range_comp (fun x ↦ a + b * x) y, hz_anti, fun i ↦ ?_⟩
      have hnum : z ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩ =
          b * (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) := by dsimp [z]; ring
      have hden : z ⟨0, by omega⟩ - z ⟨k - 1, by omega⟩ =
          b * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) := by dsimp [z]; ring
      rw [hnum, hden, mul_div_mul_left _ _ hb]; exact hsep i
  refine ⟨fun h ↦ ?_, himp hβ⟩
  have h' := himp (inv_ne_zero hβ) (a := -β⁻¹ * α) h
  have hcomp : ((fun x ↦ -β⁻¹ * α + β⁻¹ * x) ∘ (fun x ↦ α + β * x)) = id :=
    funext fun x ↦ by dsimp; field_simp [hβ]; ring
  rwa [← Set.image_comp, hcomp, Set.image_id] at h'

/-! ### Arbitrarily relatively fine sets and complementary gap characterization -/

/-- A subset `X ⊆ ℝ` is *arbitrarily relatively fine* if for every `ε > 0` there exists a strictly
decreasing tuple `y_1 > y_2 > … > y_k` (`k ≥ 2`) in `X` satisfying
`(1 + |y_1| + |y_k|) * (y_i - y_{i+1}) ≤ ε * (y_1 - y_k)` for all `1 ≤ i ≤ k - 1`. -/
def IsArbitrarilyRelativelyFine (X : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
    StrictAnti y ∧ (∀ i, y i ∈ X) ∧ ∀ i : Fin (k - 1),
      (1 + |y ⟨0, by omega⟩| + |y ⟨k - 1, by omega⟩|) *
        (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) ≤ ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)
theorem isArbitrarilyRelativelyFine_def (X : Set ℝ) :
    IsArbitrarilyRelativelyFine X = (∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      StrictAnti y ∧ (∀ i, y i ∈ X) ∧ ∀ i : Fin (k - 1),
        (1 + |y ⟨0, by omega⟩| + |y ⟨k - 1, by omega⟩|) *
          (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) ≤
            ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) := by rfl
@[simp, grind =] theorem isArbitrarilyRelativelyFine_iff {X : Set ℝ} :
    IsArbitrarilyRelativelyFine X ↔ ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ),
      StrictAnti y ∧ (∀ i, y i ∈ X) ∧ ∀ i : Fin (k - 1),
        (1 + |y ⟨0, by omega⟩| + |y ⟨k - 1, by omega⟩|) *
          (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) ≤
            ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) := by rfl

/-- Upward monotonicity of `IsArbitrarilyRelativelyFine` under set inclusion. -/
theorem IsArbitrarilyRelativelyFine.mono {X Y : Set ℝ} (hX : IsArbitrarilyRelativelyFine X)
    (hXY : X ⊆ Y) : IsArbitrarilyRelativelyFine Y := fun ε hε ↦ by
  obtain ⟨k, hk, y, hy, hmem, hgap⟩ := hX ε hε; exact ⟨k, hk, y, hy, fun i ↦ hXY (hmem i), hgap⟩

/-- Every arbitrarily relatively fine set contains relatively `ε`-fine subsets for `ε > 0`. -/
theorem IsArbitrarilyRelativelyFine.exists_isRelativelyEpsFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ⊆ X, IsRelativelyEpsFine Y ε := by
  obtain ⟨k, hk, y, hy, hmem, hgap⟩ := hX ε hε
  refine ⟨Set.range y, by rintro _ ⟨i, rfl⟩; exact hmem i, k, hk, y, rfl, ?_⟩
  rw [isRelativelyEpsFineTuple_iff_mul]
  refine ⟨hy, fun i ↦ (le_mul_of_one_le_left
    (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega)))).le ?_).trans (hgap i)⟩
  linarith [abs_nonneg (y ⟨0, by omega⟩), abs_nonneg (y ⟨k - 1, by omega⟩)]

/-- For a bounded set `X ⊆ ℝ`, `IsArbitrarilyRelativelyFine X` is equivalent to the existence of a
relatively `ε`-fine subset `Y ⊆ X` for every `ε > 0`. -/
theorem isArbitrarilyRelativelyFine_iff_forall_relEpsFine_of_isBounded {X : Set ℝ}
    (hbd : Bornology.IsBounded X) :
    IsArbitrarilyRelativelyFine X ↔ ∀ ε : ℝ, 0 < ε → ∃ Y ⊆ X, IsRelativelyEpsFine Y ε := by
  refine ⟨fun hX _ hε ↦ hX.exists_isRelativelyEpsFine hε, fun h ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbd
  let M : ℝ := max C 0
  have hxM : ∀ x ∈ X, |x| ≤ M := fun x hx ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC hx :
      |x| ≤ C).trans (le_max_left C 0)
  have hden_pos : 0 < 1 + 2 * M := by linarith [le_max_right C 0]
  obtain ⟨Y, hYX, k, hk, y, rfl, hfine⟩ := h (ε / (1 + 2 * M)) (div_pos hε hden_pos)
  rw [isRelativelyEpsFineTuple_iff_mul] at hfine
  refine ⟨k, hk, y, hfine.1, fun i ↦ hYX ⟨i, rfl⟩, fun i ↦ ?_⟩
  have hnonneg : 0 ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ :=
    (sub_pos.mpr (hfine.1 (Fin.mk_lt_mk.mpr (by omega)))).le
  have hw : 1 + |y ⟨0, by omega⟩| + |y ⟨k - 1, by omega⟩| ≤ 1 + 2 * M := by
    linarith [hxM _ (hYX ⟨⟨0, by omega⟩, rfl⟩), hxM _ (hYX ⟨⟨k - 1, by omega⟩, rfl⟩)]
  exact (mul_le_mul hw (hfine.2 i) hnonneg hden_pos.le).trans_eq (by field_simp [hden_pos.ne'])

/-- Every arbitrarily relatively fine set is infinite. -/
theorem IsArbitrarilyRelativelyFine.infinite {X : Set ℝ} (hX : IsArbitrarilyRelativelyFine X) :
    X.Infinite := by
  intro hfin; let n : ℕ := X.ncard
  obtain ⟨Y, hYX, k, _, y, rfl, hfine⟩ :=
    hX.exists_isRelativelyEpsFine (ε := 1 / ((n : ℝ) + 2)) (by positivity)
  have hc := hfine.card_ge; rw [one_div_one_div] at hc
  have hcard := Set.ncard_le_ncard hYX hfin
  rw [Set.ncard_range_of_injective hfine.1.injective, Nat.card_fin] at hcard
  linarith [Nat.cast_le (α := ℝ).mpr hcard]

private lemma abs_le_add_abs_of_mem_Icc {u v x : ℝ} (hx : x ∈ Set.Icc u v) :
    |x| ≤ |u| + |v| := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    exact hx.2.trans ((le_abs_self v).trans (le_add_of_nonneg_left (abs_nonneg u)))
  · rw [abs_of_neg h0]
    exact (neg_le_neg hx.1).trans ((neg_le_abs u).trans (le_add_of_nonneg_right (abs_nonneg v)))

/-- Length `X(u, v)` of the longest open interval in `(u, v) \ closure X` (`0` if empty). -/
noncomputable def maxComplComponentLen (X : Set ℝ) (u v : ℝ) : ℝ :=
  sSup (insert 0 {L : ℝ | ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo u v \ closure X ∧ L = b - a})
theorem maxComplComponentLen_def (X : Set ℝ) (u v : ℝ) :
    maxComplComponentLen X u v = sSup (insert 0
      {L : ℝ | ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo u v \ closure X ∧ L = b - a}) := by rfl

private lemma bddAbove_complGapSet (X : Set ℝ) (u v : ℝ) :
    BddAbove (insert (0 : ℝ)
      {L : ℝ | ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo u v \ closure X ∧ L = b - a}) := by
  refine ⟨max (v - u) 0, ?_⟩; rintro L (rfl | ⟨a, b, hab, hsub, rfl⟩)
  · exact le_max_right _ _
  · obtain ⟨hua, hbv⟩ := (Set.Ioo_subset_Ioo_iff hab).mp (hsub.trans Set.sdiff_subset)
    exact (by linarith : b - a ≤ v - u).trans (le_max_left _ _)

theorem maxComplComponentLen_nonneg (X : Set ℝ) (u v : ℝ) : 0 ≤ maxComplComponentLen X u v :=
  le_csSup (bddAbove_complGapSet X u v) (Set.mem_insert 0 _)
theorem sub_le_maxComplComponentLen {X : Set ℝ} {u v a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioo u v \ closure X) : b - a ≤ maxComplComponentLen X u v :=
  le_csSup (bddAbove_complGapSet X u v) (Set.mem_insert_of_mem 0 ⟨a, b, hab, hsub, rfl⟩)
theorem maxComplComponentLen_le_sub (X : Set ℝ) {u v : ℝ} (huv : u ≤ v) :
    maxComplComponentLen X u v ≤ v - u := by
  refine csSup_le (Set.insert_nonempty 0 _) ?_; rintro L (rfl | ⟨a, b, hab, hsub, rfl⟩)
  · linarith
  · obtain ⟨hua, hbv⟩ := (Set.Ioo_subset_Ioo_iff hab).mp (hsub.trans Set.sdiff_subset); linarith
@[simp] theorem maxComplComponentLen_closure (X : Set ℝ) (u v : ℝ) :
    maxComplComponentLen (closure X) u v = maxComplComponentLen X u v := by
  simp [maxComplComponentLen]

private lemma isArbitrarilyRelativelyFine_iff_forall_exists_lt (X : Set ℝ) :
    IsArbitrarilyRelativelyFine X ↔ ∀ ε : ℝ, 0 < ε → ∃ u v : ℝ, u < v ∧
      (maxComplComponentLen X u v / (v - u)) * (|u| + |v| + 1) < ε := by
  constructor
  · intro hX ε hε; obtain ⟨k, hk, y, hy, hmem, hgap⟩ := hX (ε / 2) (half_pos hε)
    let u : ℝ := y ⟨k - 1, by omega⟩; let v : ℝ := y ⟨0, by omega⟩
    have huv : u < v := hy (Fin.mk_lt_mk.mpr (by omega))
    let fgap : Fin (k - 1) → ℝ := fun i ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩
    let M : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fgap
    have hM_nonneg : 0 ≤ M := (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr zero_lt_one))).le.trans
      (Finset.le_sup' fgap (Finset.mem_univ ⟨0, by omega⟩))
    have hlen_le : maxComplComponentLen X u v ≤ M := by
      refine csSup_le (Set.insert_nonempty 0 _) ?_; rintro L (rfl | ⟨a, b, hab, hsub, rfl⟩)
      · exact hM_nonneg
      · obtain ⟨_, hbv⟩ := (Set.Ioo_subset_Ioo_iff hab).mp (hsub.trans Set.sdiff_subset)
        let F : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ b ≤ y i)
        have hFne : F.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩⟩
        let i₀ : Fin k := F.max' hFne
        have hbi₀ : b ≤ y i₀ := (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
        have hi₀_lt : i₀.1 < k - 1 := by
          by_contra hc; have heq : i₀ = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
          rw [heq] at hbi₀; change b ≤ u at hbi₀; linarith
        have hnext_lt : y ⟨i₀.1 + 1, by omega⟩ < b := by
          by_contra hge; push Not at hge
          have hle := Finset.le_max' F ⟨i₀.1 + 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          change i₀.1 + 1 ≤ i₀.1 at hle; omega
        have hnext_le_a : y ⟨i₀.1 + 1, by omega⟩ ≤ a := by
          by_contra hgt; push Not at hgt
          exact (hsub ⟨hgt, hnext_lt⟩).2 (subset_closure (hmem _))
        have hba : b - a ≤ fgap ⟨i₀.1, hi₀_lt⟩ := by
          dsimp [fgap]; change b - a ≤ y i₀ - y ⟨i₀.1 + 1, by omega⟩; linarith
        exact hba.trans (Finset.le_sup' fgap (Finset.mem_univ ⟨i₀.1, hi₀_lt⟩))
    obtain ⟨iM, _, hiM_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fgap
    have hMeq : M = fgap iM := hiM_eq
    have hM_bound : (|u| + |v| + 1) * M ≤ (ε / 2) * (v - u) := by
      have hg := hgap iM; change (1 + |v| + |u|) * fgap iM ≤ (ε / 2) * (v - u) at hg
      rw [hMeq]; linarith
    have hvu_pos : 0 < v - u := sub_pos.mpr huv; have hw_pos : 0 < |u| + |v| + 1 := by positivity
    have hval_le : (maxComplComponentLen X u v / (v - u)) * (|u| + |v| + 1) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hvu_pos]
      exact (mul_le_mul_of_nonneg_right hlen_le hw_pos.le).trans (by linarith)
    exact ⟨u, v, huv, by linarith⟩
  · intro h ε hε
    let η : ℝ := min (1 / 6) (ε / 8)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_six : η ≤ 1 / 6 := min_le_left _ _
    have h8η : 8 * η ≤ ε := by have := min_le_right (1 / 6) (ε / 8); linarith
    obtain ⟨u, v, huv, hr_lt⟩ := h η hη_pos
    have hvu_pos : 0 < v - u := sub_pos.mpr huv; have hw_pos : 0 < |u| + |v| + 1 := by positivity
    let δ : ℝ := η * (v - u) / (|u| + |v| + 1)
    have hδ_pos : 0 < δ := by positivity
    have hlen_lt_δ : maxComplComponentLen X u v < δ := by
      dsimp [δ]; rw [lt_div_iff₀ hw_pos]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hvu_pos] at hr_lt; linarith
    have hδ_le_six : δ ≤ (v - u) / 6 :=
      (div_le_div_of_nonneg_left (by positivity) zero_lt_one
        (by linarith [abs_nonneg u, abs_nonneg v])).trans (by nlinarith)
    let r : ℕ := Nat.floor ((v - u) / δ)
    have hr_ge : 6 ≤ r := Nat.le_floor (by push_cast; exact (le_div_iff₀ hδ_pos).mpr (by linarith))
    have hr_le : (r : ℝ) * δ ≤ v - u := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (by positivity))
    have hr_gt : (v - u) - δ < (r : ℝ) * δ := by
      have hmul := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((v - u) / δ))
      change v - u < ((r : ℝ) + 1) * δ at hmul; linarith
    have hex_pt : ∀ j : Fin r,
        ∃ x ∈ X, x ∈ Set.Ioo (u + (j.1 : ℝ) * δ) (u + ((j.1 : ℝ) + 1) * δ) := fun j ↦ by
      let a : ℝ := u + (j.1 : ℝ) * δ; let b : ℝ := u + ((j.1 : ℝ) + 1) * δ
      have hab : a < b := by dsimp [a, b]; linarith
      have hj1 : ((j.1 : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast j.2
      have hIoo_uv : Set.Ioo a b ⊆ Set.Ioo u v := fun x hx ↦
        ⟨(le_add_of_nonneg_right (by positivity)).trans_lt hx.1,
          hx.2.trans_le (by dsimp [b]; nlinarith)⟩
      have hnot_compl : ¬ (Set.Ioo a b ⊆ Set.Ioo u v \ closure X) := fun hsub ↦ by
        have hle := sub_le_maxComplComponentLen hab hsub
        linarith [show b - a = δ by dsimp [a, b]; ring]
      have hne_clos : (Set.Ioo a b ∩ closure X).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hnot_compl fun x hx ↦ ⟨hIoo_uv hx, fun hxc ↦ by
          have : x ∈ Set.Ioo a b ∩ closure X := ⟨hx, hxc⟩; rwa [hemp] at this⟩
      obtain ⟨z, hz_ab, hzc⟩ := hne_clos
      obtain ⟨x, hx_ab, hxX⟩ := mem_closure_iff.mp hzc (Set.Ioo a b) isOpen_Ioo hz_ab
      exact ⟨x, hxX, hx_ab⟩
    choose x hxX hxIoo using hex_pt
    let y : Fin r → ℝ := fun i ↦ x ⟨r - 1 - i.1, by omega⟩
    have hy_anti : StrictAnti y := fun i j hij ↦ by
      dsimp only [y]
      have hlt_real : ((r - 1 - j.1 : ℕ) : ℝ) + 1 ≤ ((r - 1 - i.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r - 1 - j.1 + 1 ≤ r - 1 - i.1)
      have hleft := (hxIoo ⟨r - 1 - j.1, by omega⟩).2
      have hright := (hxIoo ⟨r - 1 - i.1, by omega⟩).1
      dsimp at hleft hright; nlinarith
    refine ⟨r, by omega, y, hy_anti, fun i ↦ hxX ⟨r - 1 - i.1, by omega⟩, fun i ↦ ?_⟩
    have hx_uv : ∀ j : Fin r, x j ∈ Set.Ioo u v := fun j ↦ by
      have hj1 : ((j.1 : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast j.2
      exact ⟨(le_add_of_nonneg_right (by positivity)).trans_lt (hxIoo j).1,
        (hxIoo j).2.trans_le (by nlinarith)⟩
    have hw_bound : 1 + |y ⟨0, by omega⟩| + |y ⟨r - 1, by omega⟩| ≤ 2 * (|u| + |v| + 1) := by
      have h1 := abs_le_add_abs_of_mem_Icc
        ⟨(hx_uv ⟨r - 1 - 0, by omega⟩).1.le, (hx_uv ⟨r - 1 - 0, by omega⟩).2.le⟩
      have h2 := abs_le_add_abs_of_mem_Icc
        ⟨(hx_uv ⟨r - 1 - (r - 1), by omega⟩).1.le, (hx_uv ⟨r - 1 - (r - 1), by omega⟩).2.le⟩
      dsimp only [y]; linarith
    have hgap_i : y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ 2 * δ := by
      dsimp only [y]
      have hA := (hxIoo ⟨r - 1 - i.1, by omega⟩).2
      have hB := (hxIoo ⟨r - 1 - (i.1 + 1), by omega⟩).1
      dsimp at hA hB
      have hidx : ((r - 1 - i.1 : ℕ) : ℝ) = ((r - 1 - (i.1 + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : r - 1 - i.1 = r - 1 - (i.1 + 1) + 1)
      nlinarith
    have hspan_ge : (v - u) / 2 ≤ y ⟨0, by omega⟩ - y ⟨r - 1, by omega⟩ := by
      dsimp only [y]
      have htop := (hxIoo ⟨r - 1, by omega⟩).1; have hbot := (hxIoo ⟨0, by omega⟩).2
      dsimp only at htop hbot
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at htop
      rw [Nat.cast_zero, zero_add, one_mul] at hbot
      have heq0 : (⟨r - 1 - 0, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := by ext; simp
      have heqr : (⟨r - 1 - (r - 1), by omega⟩ : Fin r) = ⟨0, by omega⟩ := by ext; simp
      rw [heq0, heqr]; nlinarith
    have hstep_pos : 0 ≤ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ :=
      (sub_pos.mpr (hy_anti
        (show (⟨i.1, by omega⟩ : Fin r) < ⟨i.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))).le
    calc (1 + |y ⟨0, by omega⟩| + |y ⟨r - 1, by omega⟩|) *
          (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
        ≤ 2 * (|u| + |v| + 1) * (2 * δ) := mul_le_mul hw_bound hgap_i hstep_pos (by positivity)
      _ = 4 * η * (v - u) := by dsimp [δ]; field_simp [hw_pos.ne']; ring
      _ ≤ (8 * η) * (y ⟨0, by omega⟩ - y ⟨r - 1, by omega⟩) := by nlinarith
      _ ≤ ε * (y ⟨0, by omega⟩ - y ⟨r - 1, by omega⟩) :=
          mul_le_mul_of_nonneg_right h8η (by linarith)

/-- Equivalence of `IsArbitrarilyRelativelyFine X` with the vanishing of the complementary
gap-length infimum `inf { (X(u, v) / (v - u)) * (|u| + |v| + 1) : u < v } = 0`. -/
theorem isArbitrarilyRelativelyFine_iff_sInf_maxComplComponentLen_eq_zero (X : Set ℝ) :
    IsArbitrarilyRelativelyFine X ↔
      sInf {r : ℝ | ∃ u v : ℝ, u < v ∧
        r = (maxComplComponentLen X u v / (v - u)) * (|u| + |v| + 1)} = 0 := by
  rw [isArbitrarilyRelativelyFine_iff_forall_exists_lt]
  let S : Set ℝ := {r : ℝ | ∃ u v : ℝ, u < v ∧
    r = (maxComplComponentLen X u v / (v - u)) * (|u| + |v| + 1)}
  have hSne : S.Nonempty := ⟨_, 0, 1, zero_lt_one, rfl⟩
  have hS_nn : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨u, v, huv, rfl⟩
    have := maxComplComponentLen_nonneg X u v; have := sub_pos.mpr huv; positivity
  have hSbdd : BddBelow S := ⟨0, hS_nn⟩
  refine ⟨fun h ↦ le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hSne hS_nn),
    fun h0 ε hε ↦ ?_⟩
  · rw [zero_add]; obtain ⟨u, v, huv, hlt⟩ := h ε hε
    exact (csInf_le hSbdd ⟨u, v, huv, rfl⟩).trans_lt hlt
  · obtain ⟨_, ⟨u, v, huv, rfl⟩, hlt⟩ := (csInf_lt_iff hSbdd hSne).mp (h0.symm ▸ hε)
    exact ⟨u, v, huv, hlt⟩

/-- Closure invariance of `IsArbitrarilyRelativelyFine`. -/
theorem isArbitrarilyRelativelyFine_closure_iff (X : Set ℝ) :
    IsArbitrarilyRelativelyFine (closure X) ↔ IsArbitrarilyRelativelyFine X := by
  simp only [isArbitrarilyRelativelyFine_iff_sInf_maxComplComponentLen_eq_zero,
    maxComplComponentLen_closure]

private lemma maxComplComponentLen_diff_singleton_le (X : Set ℝ) (x₀ u v : ℝ) :
    maxComplComponentLen (X \ {x₀}) u v ≤ 2 * maxComplComponentLen X u v := by
  have hnn := maxComplComponentLen_nonneg X u v
  refine csSup_le (Set.insert_nonempty 0 _) ?_; rintro L (rfl | ⟨a, b, hab, hsub, rfl⟩)
  · linarith
  · have hpiece : ∀ {c d : ℝ}, c < d → Set.Ioo c d ⊆ Set.Ioo a b → x₀ ∉ Set.Ioo c d →
        d - c ≤ maxComplComponentLen X u v := fun {c d} hcd hcd_ab hx₀_not ↦ by
      refine sub_le_maxComplComponentLen hcd fun z hz ↦ ⟨(hsub (hcd_ab hz)).1, fun hzc ↦ ?_⟩
      obtain ⟨w, hw_cd, hwX⟩ := mem_closure_iff.mp hzc (Set.Ioo c d) isOpen_Ioo hz
      exact (hsub (hcd_ab hw_cd)).2 (subset_closure ⟨hwX, fun heq ↦ hx₀_not (heq ▸ hw_cd)⟩)
    by_cases hx₀ : x₀ ∈ Set.Ioo a b
    · linarith [hpiece hx₀.1 (Set.Ioo_subset_Ioo le_rfl hx₀.2.le) (by simp),
        hpiece hx₀.2 (Set.Ioo_subset_Ioo hx₀.1.le le_rfl) (by simp)]
    · linarith [hpiece hab Subset.rfl hx₀]

/-- Removing any finite subset `K` preserves `IsArbitrarilyRelativelyFine`. -/
theorem IsArbitrarilyRelativelyFine.diff_finite {X K : Set ℝ} (hX : IsArbitrarilyRelativelyFine X)
    (hK : K.Finite) : IsArbitrarilyRelativelyFine (X \ K) := by
  have hsingle : ∀ {S : Set ℝ} (x₀ : ℝ), IsArbitrarilyRelativelyFine S →
      IsArbitrarilyRelativelyFine (S \ {x₀}) := fun {S} x₀ hS ↦ by
    rw [isArbitrarilyRelativelyFine_iff_forall_exists_lt] at hS ⊢; intro ε hε
    obtain ⟨u, v, huv, hlt⟩ := hS (ε / 2) (half_pos hε)
    have hvu : 0 < v - u := sub_pos.mpr huv; have hw : 0 < |u| + |v| + 1 := by positivity
    have hle := maxComplComponentLen_diff_singleton_le S x₀ u v
    refine ⟨u, v, huv, ?_⟩
    calc (maxComplComponentLen (S \ {x₀}) u v / (v - u)) * (|u| + |v| + 1)
        ≤ (2 * maxComplComponentLen S u v / (v - u)) * (|u| + |v| + 1) := by gcongr
      _ = 2 * ((maxComplComponentLen S u v / (v - u)) * (|u| + |v| + 1)) := by ring
      _ < ε := by linarith
  induction K, hK using Set.Finite.induction_on with
  | empty => simpa using hX
  | insert _ _ ih =>
    rename_i x₀ S _ _
    have heq : X \ insert x₀ S = (X \ S) \ {x₀} := by
      ext; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact heq ▸ hsingle x₀ ih

/-! ### Deterministic periodic interval covering of $[0, 1] \times [1, 2]$ -/

private lemma slice_subset_lineBush_Icc {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ} (hy : StrictAnti y)
    {M : ℝ} (hM : ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ M)
    (u : ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 2) :
    Set.Icc (u - b * y ⟨0, by omega⟩) (u + 2 * M - b * y ⟨k - 1, by omega⟩) ×ˢ {b} ⊆
      lineBush (Set.range y) (Set.Icc u (u + 2 * M)) := by
  rintro ⟨a, b'⟩ ⟨ha, hb'⟩; dsimp only at ha hb'; rw [Set.mem_singleton_iff] at hb'; subst b'
  rw [mem_lineBush_iff]
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ u - b * y i ≤ a)
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩⟩
  let n : Fin k := S.max' hSne
  have hn_le : u - b * y n ≤ a := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have ha_le : a ≤ u - b * y n + 2 * M := by
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt n.2) with hnk | hnk
    · have hneq : n = ⟨k - 1, by omega⟩ := by ext; exact hnk
      rw [hneq]; linarith [ha.2]
    · have ha_lt : a < u - b * y ⟨n.1 + 1, by omega⟩ := by
        by_contra hge; push Not at hge
        have hle := Finset.le_max' S ⟨n.1 + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        change n.1 + 1 ≤ n.1 at hle; omega
      have hstep : y ⟨n.1, by omega⟩ - y ⟨n.1 + 1, by omega⟩ ≤ M := hM ⟨n.1, hnk⟩
      have hpos : 0 ≤ y ⟨n.1, by omega⟩ - y ⟨n.1 + 1, by omega⟩ :=
        (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega)))).le
      change y n - y ⟨n.1 + 1, by omega⟩ ≤ M at hstep
      change 0 ≤ y n - y ⟨n.1 + 1, by omega⟩ at hpos; nlinarith [hb.2]
  exact ⟨a + b * y n, ⟨y n, ⟨n, rfl⟩, rfl⟩, ⟨by linarith, by linarith⟩⟩

private lemma Icc_subset_biUnion_range_step (x₀ step : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    Set.Icc x₀ (x₀ + (r : ℝ) * step) ⊆
      ⋃ j ∈ Finset.range r, Set.Icc (x₀ + (j : ℝ) * step) (x₀ + ((j : ℝ) + 1) * step) := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · intro a ha; rw [Finset.range_one, Set.mem_iUnion₂]
      exact ⟨0, Finset.mem_singleton_self 0, by simpa using ha⟩
    · intro a ha; rw [Finset.range_add_one, Set.mem_iUnion₂]
      rcases le_total a (x₀ + (m : ℝ) * step) with hle | hge
      · obtain ⟨j, hj, hja⟩ := Set.mem_iUnion₂.mp (ih hm ⟨ha.1, hle⟩)
        exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩
      · exact ⟨m, Finset.mem_insert_self m _, hge, by simpa [Nat.cast_add, Nat.cast_one] using ha.2⟩

/-- Periodic interval-covering upper bound for the bush outer measure of a finite nonnegative
pattern on `[0, 1] × [1, 2]`: for `y_1 > y_2 > … > y_k ≥ 0` (`k ≥ 2`) with maximum consecutive gap
`M = max_i (y_i - y_{i+1})`, `μ_Y([0, 1] × [1, 2]) ≤ 4 * M * ((1 + y_1) / (y_1 - y_k))`. -/
theorem bushOuterMeasure_unitSquare_le_of_strictAnti {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ}
    (hy : StrictAnti y) (hy_nonneg : 0 ≤ y ⟨k - 1, by omega⟩) :
    let M := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin (k - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
    bushOuterMeasure (Set.range y) (Set.Icc 0 1 ×ˢ Set.Icc 1 2) ≤
      ENNReal.ofReal
        (4 * M * ((1 + y ⟨0, by omega⟩) / (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩))) := by
  intro M; let y₀ : ℝ := y ⟨0, by omega⟩; let yk : ℝ := y ⟨k - 1, by omega⟩
  have hspan_pos : 0 < y₀ - yk := sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega)))
  have hy₀_pos : 0 < y₀ := by linarith
  let fgap : Fin (k - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩
  have hM_ge : ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ M :=
    fun i ↦ Finset.le_sup' fgap (Finset.mem_univ i)
  have hM_pos : 0 < M :=
    (sub_pos.mpr (hy (Fin.mk_lt_mk.mpr zero_lt_one))).trans_le (hM_ge ⟨0, by omega⟩)
  let step : ℝ := 2 * M + y₀ - yk; have hstep_pos : 0 < step := by dsimp [step]; linarith
  let r : ℕ := Nat.ceil ((1 + y₀) / step)
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (div_pos (by linarith) hstep_pos)
  let u : ℕ → ℝ := fun j ↦ y₀ + (j : ℝ) * step
  let G : Set ℝ := ⋃ j ∈ Finset.range r, Set.Icc (u j) (u j + 2 * M)
  have hcov : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2 ⊆ lineBush (Set.range y) G := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hr_ceil : 1 + y₀ ≤ (r : ℝ) * step :=
      (div_le_iff₀ hstep_pos).mp (Nat.le_ceil ((1 + y₀) / step))
    have hb2 : b * y₀ ≤ 2 * y₀ := by nlinarith [hb.2]
    have ha_big : a ∈ Set.Icc (y₀ - b * y₀) ((y₀ - b * y₀) + (r : ℝ) * step) :=
      ⟨by nlinarith [ha.1, hb.1], by linarith [ha.2]⟩
    obtain ⟨j, hj, haj⟩ :=
      Set.mem_iUnion₂.mp (Icc_subset_biUnion_range_step (y₀ - b * y₀) step hr_pos ha_big)
    have haj' : a ∈ Set.Icc (u j - b * y₀) (u j + 2 * M - b * yk) := by
      refine ⟨by dsimp [u]; linarith [haj.1], ?_⟩
      have hdiff : (u j + 2 * M - b * yk) - ((y₀ - b * y₀) + ((j : ℝ) + 1) * step) =
          (b - 1) * (y₀ - yk) := by dsimp [u, step]; ring
      linarith [haj.2, mul_nonneg (by linarith [hb.1] : 0 ≤ b - 1) hspan_pos.le]
    exact lineBush_mono_right (Set.range y) (Set.subset_biUnion_of_mem hj)
      (slice_subset_lineBush_Icc hk hy hM_ge (u j) ⟨by linarith [hb.1], hb.2⟩ ⟨haj', rfl⟩)
  have hvol : volume G ≤ ENNReal.ofReal (2 * M * (r : ℝ)) := calc
    volume G ≤ ∑ j ∈ Finset.range r, volume (Set.Icc (u j) (u j + 2 * M)) :=
      measure_biUnion_finset_le (Finset.range r) _
    _ = ∑ _j ∈ Finset.range r, ENNReal.ofReal (2 * M) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.volume_Icc]; ring_nf
    _ = ENNReal.ofReal (2 * M * (r : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg r), mul_comm]
  have hr_bound : 2 * M * (r : ℝ) < 4 * M * ((1 + y₀) / (y₀ - yk)) := by
    have hr_lt1 := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ 1 + y₀) hstep_pos.le)
    have hdiv_lt : (1 + y₀) / step < (1 + y₀) / (y₀ - yk) :=
      div_lt_div_of_pos_left (by linarith) hspan_pos (by dsimp [step]; linarith)
    have hone_lt : 1 < (1 + y₀) / (y₀ - yk) := (lt_div_iff₀ hspan_pos).mpr (by linarith)
    nlinarith
  exact (bushOuterMeasure_le_of_subset_lineBush hcov).trans
    (hvol.trans (ENNReal.ofReal_le_ofReal hr_bound.le))

/-! ### Non-universality and cofinite avoidance for arbitrarily relatively fine sets -/

private lemma isArbitrarilyRelativelyFine_neg {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) : IsArbitrarilyRelativelyFine ((-1 : ℝ) • X) := by
  intro ε hε; obtain ⟨k, hk, y, hy, hmem, hgap⟩ := hX ε hε
  let z : Fin k → ℝ := fun i ↦ -y ⟨k - 1 - i.1, by omega⟩
  have hz_anti : StrictAnti z := fun _ _ hij ↦ neg_lt_neg (hy (Fin.mk_lt_mk.mpr (by omega)))
  refine ⟨k, hk, z, hz_anti, fun i ↦ ⟨y ⟨k - 1 - i.1, by omega⟩, hmem _, by simp [z]⟩, fun i ↦ ?_⟩
  let j : Fin (k - 1) := ⟨k - 2 - i.1, by omega⟩
  have hj := hgap j
  have hzi : z ⟨i.1, by omega⟩ - z ⟨i.1 + 1, by omega⟩ =
      y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩ := by
    dsimp only [z, j]
    have h1 : (⟨k - 1 - i.1, by omega⟩ : Fin k) = ⟨k - 2 - i.1 + 1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨k - 1 - (i.1 + 1), by omega⟩ : Fin k) = ⟨k - 2 - i.1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2]; ring
  have hz0 : z ⟨0, by omega⟩ = -y ⟨k - 1, by omega⟩ := by simp [z]
  have hzk : z ⟨k - 1, by omega⟩ = -y ⟨0, by omega⟩ := by simp [z]
  rw [hz0, hzk, abs_neg, abs_neg, hzi]
  change (1 + |y ⟨k - 1, by omega⟩| + |y ⟨0, by omega⟩|) *
      (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) ≤ ε * (-y ⟨k - 1, by omega⟩ - -y ⟨0, by omega⟩)
  linarith

private lemma bushOuterMeasure_simPlane_eq_zero_of_subset_Ioi {X : Set ℝ}
    (hpos : X ⊆ Set.Ioi 0) (hX : IsArbitrarilyRelativelyFine X) :
    bushOuterMeasure X simPlane = 0 := by
  rw [bushOuterMeasure_simPlane_eq_zero_iff_unitSquare]
  refine eq_bot_iff.mpr (le_of_forall_gt fun r hr ↦ ?_)
  let δ : ℝ := (min r 1).toReal
  have hmin_fin : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
  have hδ_pos : 0 < δ := ENNReal.toReal_pos (lt_min hr zero_lt_one).ne' hmin_fin
  obtain ⟨k, hk, y, hy, hmem, hgap⟩ := hX (δ / 8) (by linarith)
  have hyk_pos : 0 < y ⟨k - 1, by omega⟩ := hpos (hmem _)
  have hy0_pos : 0 < y ⟨0, by omega⟩ := hyk_pos.trans (hy (Fin.mk_lt_mk.mpr (by omega)))
  let fgap : Fin (k - 1) → ℝ := fun i ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩
  let M : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fgap
  obtain ⟨iM, _, hiM_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fgap
  have hMeq : M = fgap iM := hiM_eq
  have hM_pos : 0 < M :=
    (sub_pos.mpr (hy (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from
      Fin.mk_lt_mk.mpr zero_lt_one))).trans_le (Finset.le_sup' fgap (Finset.mem_univ ⟨0, by omega⟩))
  have hspan_pos : 0 < y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ :=
    sub_pos.mpr (hy (Fin.mk_lt_mk.mpr (by omega)))
  have hbound : 4 * M * ((1 + y ⟨0, by omega⟩) / (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) ≤
      δ / 2 := by
    have hg := hgap iM
    change (1 + |y ⟨0, by omega⟩| + |y ⟨k - 1, by omega⟩|) * fgap iM ≤
      (δ / 8) * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩) at hg
    rw [← hMeq, abs_of_pos hy0_pos, abs_of_pos hyk_pos] at hg
    rw [mul_div_assoc', div_le_iff₀ hspan_pos]; nlinarith
  calc bushOuterMeasure X (Set.Icc 0 1 ×ˢ Set.Icc 1 2)
      ≤ ENNReal.ofReal
          (4 * M * ((1 + y ⟨0, by omega⟩) / (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩))) :=
        (bushOuterMeasure_anti (by rintro _ ⟨i, rfl⟩; exact hmem i) _).trans
          (bushOuterMeasure_unitSquare_le_of_strictAnti hk hy hyk_pos.le)
    _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hbound
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos)
    _ = min r 1 := ENNReal.ofReal_toReal hmin_fin
    _ ≤ r := min_le_left r 1

private lemma bushOuterMeasure_simPlane_eq_zero_of_subset_Iio {X : Set ℝ}
    (hneg : X ⊆ Set.Iio 0) (hX : IsArbitrarilyRelativelyFine X) :
    bushOuterMeasure X simPlane = 0 := by
  have hpos_neg : (-1 : ℝ) • X ⊆ Set.Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩; simp only [smul_eq_mul, Set.mem_Ioi]; have : x < 0 := hneg hx; linarith
  have hzero := bushOuterMeasure_simPlane_eq_zero_of_subset_Ioi hpos_neg
    (isArbitrarilyRelativelyFine_neg hX)
  have hXeq : (-1 : ℝ)⁻¹ • ((-1 : ℝ) • X) = X := by rw [smul_smul]; norm_num
  have hinv := bushOuterMeasure_inv_smul (δ := -1) (by norm_num) ((-1 : ℝ) • X) simPlane
  rwa [hXeq, image_scaleFirst_simPlane (by norm_num), hzero, mul_zero] at hinv

private lemma maxComplComponentLen_mono_subset {S T : Set ℝ} {a b u v : ℝ}
    (hua : u ≤ a) (hbv : b ≤ v) (hST : S ∩ Set.Ioo a b ⊆ T) :
    maxComplComponentLen T a b ≤ maxComplComponentLen S u v :=
  csSup_le (Set.insert_nonempty 0 _) fun L hL ↦ by
    rcases hL with rfl | ⟨c, d, hcd, hsub, rfl⟩
    · exact maxComplComponentLen_nonneg _ _ _
    · refine sub_le_maxComplComponentLen hcd fun z hz ↦
        ⟨⟨hua.trans_lt (hsub hz).1.1, (hsub hz).1.2.trans_le hbv⟩, fun hzc ↦ ?_⟩
      obtain ⟨w, hw_cd, hwS⟩ := mem_closure_iff.mp hzc (Set.Ioo c d) isOpen_Ioo hz
      exact (hsub hw_cd).2 (subset_closure (hST ⟨hwS, (hsub hw_cd).1⟩))

/-- If `X` is arbitrarily relatively fine, then either `X ∩ (0, ∞)` or `X ∩ (-∞, 0)` is
arbitrarily relatively fine. -/
theorem isArbitrarilyRelativelyFine_inter_Ioi_or_Iio {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) :
    IsArbitrarilyRelativelyFine (X ∩ Set.Ioi 0) ∨ IsArbitrarilyRelativelyFine (X ∩ Set.Iio 0) := by
  by_contra hboth; push Not at hboth; obtain ⟨h1, h2⟩ := hboth
  rw [isArbitrarilyRelativelyFine_iff_forall_exists_lt] at h1 h2; push Not at h1 h2
  obtain ⟨ε₁, hε₁, hno₁⟩ := h1; obtain ⟨ε₂, hε₂, hno₂⟩ := h2
  obtain ⟨u, v, huv, hlt⟩ := (isArbitrarilyRelativelyFine_iff_forall_exists_lt (X \ {0})).mp
    (hX.diff_finite (Set.finite_singleton 0)) (min ε₁ ε₂ / 2) (by positivity)
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hlen_nn := maxComplComponentLen_nonneg (X \ {0}) u v
  have hpos_sub : ∀ {a b : ℝ}, 0 ≤ a → u ≤ a → b ≤ v →
      maxComplComponentLen (X ∩ Set.Ioi 0) a b ≤ maxComplComponentLen (X \ {0}) u v :=
    fun {a b} ha0 hua hbv ↦ maxComplComponentLen_mono_subset hua hbv
      fun _ ⟨hx, hxw⟩ ↦ ⟨hx.1, ha0.trans_lt hxw.1⟩
  have hneg_sub : ∀ {a b : ℝ}, b ≤ 0 → u ≤ a → b ≤ v →
      maxComplComponentLen (X ∩ Set.Iio 0) a b ≤ maxComplComponentLen (X \ {0}) u v :=
    fun {a b} hb0 hua hbv ↦ maxComplComponentLen_mono_subset hua hbv
      fun _ ⟨hx, hxw⟩ ↦ ⟨hx.1, hxw.2.trans_le hb0⟩
  have hscore_le : ∀ {S : Set ℝ} {a b : ℝ}, a < b → (v - u) / 2 ≤ b - a →
      |a| + |b| + 1 ≤ |u| + |v| + 1 →
      maxComplComponentLen S a b ≤ maxComplComponentLen (X \ {0}) u v →
      (maxComplComponentLen S a b / (b - a)) * (|a| + |b| + 1) ≤
        2 * ((maxComplComponentLen (X \ {0}) u v / (v - u)) * (|u| + |v| + 1)) :=
    fun {S a b} hab hba hw hle ↦ by
      have hdiv : maxComplComponentLen S a b / (b - a) ≤
          2 * (maxComplComponentLen (X \ {0}) u v / (v - u)) :=
        (div_le_div₀ hlen_nn hle (half_pos hvu_pos) hba).trans_eq (by field_simp [hvu_pos.ne'])
      have hnn : 0 ≤ maxComplComponentLen S a b / (b - a) :=
        div_nonneg (maxComplComponentLen_nonneg _ _ _) (sub_pos.mpr hab).le
      exact (mul_le_mul hdiv hw (by positivity) (by positivity)).trans_eq (by ring)
  rcases le_or_gt 0 u with hu0 | hu_neg
  · linarith [hno₁ u v huv, min_le_left ε₁ ε₂,
      hscore_le huv (by linarith) le_rfl (hpos_sub hu0 le_rfl le_rfl)]
  · rcases le_or_gt v 0 with hv0 | hv_pos
    · linarith [hno₂ u v huv, min_le_right ε₁ ε₂,
        hscore_le huv (by linarith) le_rfl (hneg_sub hv0 le_rfl le_rfl)]
    · rcases le_total ((v - u) / 2) v with hv_half | hu_half
      · linarith [hno₁ 0 v hv_pos, min_le_left ε₁ ε₂,
          hscore_le hv_pos (by linarith) (by simp [abs_nonneg]) (hpos_sub le_rfl hu_neg.le le_rfl)]
      · linarith [hno₂ u 0 hu_neg, min_le_right ε₁ ε₂,
          hscore_le hu_neg (by linarith) (by simp [abs_nonneg]) (hneg_sub le_rfl le_rfl hv_pos.le)]

/-- Every arbitrarily relatively fine set `X` contains a countable arbitrarily relatively fine
subset `X₁ ⊆ X` lying entirely in `(0, ∞)` or entirely in `(-∞, 0)`. -/
theorem exists_countable_subset_pos_or_neg_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) :
    ∃ X₁ ⊆ X, X₁.Countable ∧ IsArbitrarilyRelativelyFine X₁ ∧
      (X₁ ⊆ Set.Ioi 0 ∨ X₁ ⊆ Set.Iio 0) := by
  have hex_count : ∀ {S : Set ℝ}, IsArbitrarilyRelativelyFine S →
      ∃ T ⊆ S, T.Countable ∧ IsArbitrarilyRelativelyFine T := fun {S} hS ↦ by
    choose k hk y hy hmem hgap using fun n : ℕ ↦ hS (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨⋃ n : ℕ, Set.range (y n), by rintro _ ⟨_, ⟨n, rfl⟩, i, rfl⟩; exact hmem n i,
      Set.countable_iUnion fun n ↦ (Set.finite_range _).countable, fun ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; have hkn := hk n
    exact ⟨k n, hkn, y n, hy n, fun i ↦ Set.mem_iUnion.mpr ⟨n, i, rfl⟩, fun i ↦ (hgap n i).trans
      (mul_le_mul_of_nonneg_right hn.le (sub_pos.mpr ((hy n) (Fin.mk_lt_mk.mpr (by omega)))).le)⟩
  rcases isArbitrarilyRelativelyFine_inter_Ioi_or_Iio hX with hpos | hneg
  · obtain ⟨T, hTS, hTc, hTfine⟩ := hex_count hpos
    exact ⟨T, hTS.trans Set.inter_subset_left, hTc, hTfine,
      Or.inl (hTS.trans Set.inter_subset_right)⟩
  · obtain ⟨T, hTS, hTc, hTfine⟩ := hex_count hneg
    exact ⟨T, hTS.trans Set.inter_subset_left, hTc, hTfine,
      Or.inr (hTS.trans Set.inter_subset_right)⟩

/-- For every arbitrarily relatively fine set `X`, `bushOuterMeasure X simPlane = 0`. -/
theorem bushOuterMeasure_simPlane_eq_zero_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) : bushOuterMeasure X simPlane = 0 := by
  rcases isArbitrarilyRelativelyFine_inter_Ioi_or_Iio hX with hpos | hneg
  · exact le_antisymm ((bushOuterMeasure_anti Set.inter_subset_left simPlane).trans_eq
      (bushOuterMeasure_simPlane_eq_zero_of_subset_Ioi Set.inter_subset_right hpos)) zero_le
  · exact le_antisymm ((bushOuterMeasure_anti Set.inter_subset_left simPlane).trans_eq
      (bushOuterMeasure_simPlane_eq_zero_of_subset_Iio Set.inter_subset_right hneg)) zero_le

/-- For every arbitrarily relatively fine set `X`, `tildeBushOuterMeasure X simPlane = 0`. -/
theorem tildeBushOuterMeasure_simPlane_eq_zero_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) : tildeBushOuterMeasure X simPlane = 0 := by
  rw [tildeBushOuterMeasure_eq_iSup_finset, ENNReal.iSup_eq_zero]
  exact fun K ↦ bushOuterMeasure_simPlane_eq_zero_of_isArbitrarilyRelativelyFine
    (hX.diff_finite K.finite_toSet)

/-- Every arbitrarily relatively fine subset `X ⊆ ℝ` is non-universal modulo similarities with
respect to sets whose complement has finite Lebesgue measure. -/
theorem not_isUniversalFiniteCompl_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) : ¬ IsUniversalFiniteCompl X :=
  (not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero X).mpr
    (bushOuterMeasure_simPlane_eq_zero_of_isArbitrarilyRelativelyFine hX)

/-- Every arbitrarily relatively fine subset `X ⊆ ℝ` is non-universal modulo similarities with
respect to sets of positive Lebesgue measure. -/
theorem not_isUniversalPosMeasure_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) : ¬ IsUniversalPosMeasure X :=
  fun huniv ↦ not_isUniversalFiniteCompl_of_isArbitrarilyRelativelyFine hX
    huniv.isUniversalFiniteCompl

/-- For every arbitrarily relatively fine set `X ⊆ ℝ` and every `ε > 0`, there exists an open set
`G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` that intersects every nonconstant affine image of `X` in
an infinite set (equivalently, `Gᶜ` avoids all cofinite subsets `X \ K`). -/
theorem exists_isOpen_inter_infinite_of_isArbitrarilyRelativelyFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      (∀ a b : ℝ, b ≠ 0 → ((fun x ↦ a + b * x) '' X ∩ G).Infinite) ∧
      (∀ K : Set ℝ, K.Finite → ¬ ContainsSimilarCopy Gᶜ (X \ K)) := by
  have hzero := tildeBushOuterMeasure_simPlane_eq_zero_of_isArbitrarilyRelativelyFine hX
  obtain ⟨G, hGopen, hGvol, hGcov⟩ :=
    (tildeBushOuterMeasure_eq_zero_iff hX.infinite Subset.rfl).mp hzero ε hε
  have hinf : ∀ a b : ℝ, b ≠ 0 → ((fun x ↦ a + b * x) '' X ∩ G).Infinite :=
    fun a b hb ↦ hGcov (a, b) (mem_simPlane_iff.mpr hb)
  exact ⟨G, hGopen, hGvol, hinf,
    (forall_infinite_inter_similarCopy_iff_forall_finite_not_containsSimilarCopy X G).mp hinf⟩

/-! ### Bounded and unbounded examples of arbitrarily relatively fine sets -/

/-- Any zero-sequence `x : ℕ → ℝ` satisfying Falconer's slow-decay condition `x_{i+1} / x_i → 1`
has arbitrarily relatively fine range. -/
theorem isArbitrarilyRelativelyFine_range_of_isZeroSequence_ratio_tendsto_one {x : ℕ → ℝ}
    (hx : IsZeroSequence x)
    (hratio : Filter.Tendsto (fun i ↦ x (i + 1) / x i) Filter.atTop (nhds 1)) :
    IsArbitrarilyRelativelyFine (Set.range x) := by
  rw [isArbitrarilyRelativelyFine_iff_forall_relEpsFine_of_isBounded hx.isBounded_range]
  intro ε hε; obtain ⟨hpos, hanti, htend0⟩ := isZeroSequence_iff.mp hx
  have hsub0 : Tendsto (fun i ↦ 1 - x (i + 1) / x i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hsub0.eventually (Iio_mem_nhds (half_pos hε)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend0.eventually (Iio_mem_nhds (half_pos (hpos m))))
  let n : ℕ := max (m + 1) N
  have hmn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hxn_lt : x n < x m / 2 := hN n (le_max_right _ _)
  let k : ℕ := n - m + 1; let y : Fin k → ℝ := fun j ↦ x (m + j.1); have hk : 2 ≤ k := by omega
  refine ⟨Set.range y, by rintro _ ⟨j, rfl⟩; exact ⟨m + j.1, rfl⟩, k, hk, y, rfl, ?_⟩
  rw [isRelativelyEpsFineTuple_iff_mul]
  refine ⟨fun _ _ hij ↦ hanti (Nat.add_lt_add_left hij m), fun j ↦ ?_⟩
  have hmj : m ≤ m + j.1 := Nat.le_add_right m j.1
  have hrel : 1 - x (m + j.1 + 1) / x (m + j.1) < ε / 2 := hm (m + j.1) hmj
  have hx_pos : 0 < x (m + j.1) := hpos (m + j.1)
  have hgap : x (m + j.1) - x (m + j.1 + 1) < (ε / 2) * x (m + j.1) :=
    (div_lt_iff₀ hx_pos).mp (by rwa [sub_div, div_self hx_pos.ne'])
  have hle_xm : x (m + j.1) ≤ x m := hanti.antitone hmj
  have hy0 : y ⟨0, by omega⟩ = x m := by simp [y]
  have hyk : y ⟨k - 1, by omega⟩ = x n := by dsimp [y, k]; congr 1; omega
  rw [hy0, hyk]; change x (m + j.1) - x (m + (j.1 + 1)) ≤ ε * (x m - x n)
  rw [show m + (j.1 + 1) = m + j.1 + 1 by omega]; nlinarith

/-- The harmonic sequence `k ↦ 1 / (k + 1)` is a zero-sequence. -/
theorem isZeroSequence_one_div_nat_add_one : IsZeroSequence (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
  isZeroSequence_iff.mpr ⟨fun _ ↦ by positivity, strictAnti_nat_of_succ_lt fun _ ↦
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith),
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- The harmonic pattern `{1 / (k + 1) | k : ℕ}` is arbitrarily relatively fine and hence
non-universal with respect to sets of positive Lebesgue measure. -/
theorem isArbitrarilyRelativelyFine_one_div_nat_add_one :
    IsArbitrarilyRelativelyFine {x : ℝ | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)} ∧
      ¬ IsUniversalPosMeasure {x : ℝ | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)} := by
  have hrange : {x : ℝ | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)} =
      Set.range (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by ext; simp [eq_comm]
  rw [hrange]
  have hratio : Tendsto (fun i : ℕ ↦ (1 / (((i + 1 : ℕ) : ℝ) + 1)) / (1 / ((i : ℝ) + 1)))
      atTop (𝓝 1) := by
    have heq : (fun i : ℕ ↦ (1 / (((i + 1 : ℕ) : ℝ) + 1)) / (1 / ((i : ℝ) + 1))) =
        fun i : ℕ ↦ 1 - 1 / (((i + 1 : ℕ) : ℝ) + 1) := funext fun i ↦ by
      have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
      field_simp [h1.ne', h2.ne']; push_cast; ring
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  have hfine := isArbitrarilyRelativelyFine_range_of_isZeroSequence_ratio_tendsto_one
    isZeroSequence_one_div_nat_add_one hratio
  exact ⟨hfine, not_isUniversalPosMeasure_of_isArbitrarilyRelativelyFine hfine⟩

/-- Block-clustered zero-sequence built from an arbitrary base sequence `b : ℕ → ℝ` by placing `b k`
at `n = k^2` and interpolating `2 k` arithmetic steps of size `(b k - b (k + 1)) / (4 * (k + 1)^2)`
between `k^2` and `(k + 1)^2`. -/
noncomputable def clusterZeroSeq (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  let k := Nat.sqrt n
  b k - ((n - k ^ 2 : ℕ) : ℝ) * ((b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2))

private lemma nat_sqrt_add_eq (k : ℕ) {i : ℕ} (hi : i ≤ 2 * k) : Nat.sqrt (k ^ 2 + i) = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith))) (Nat.le_sqrt.mpr (by nlinarith))

/-- `clusterZeroSeq b` agrees with `b` along square indices: `clusterZeroSeq b (k^2) = b k`. -/
@[simp] theorem clusterZeroSeq_sq (b : ℕ → ℝ) (k : ℕ) : clusterZeroSeq b (k ^ 2) = b k := by
  have hsq : Nat.sqrt (k ^ 2) = k := by
    simpa only [add_zero] using nat_sqrt_add_eq k (Nat.zero_le _)
  simp [clusterZeroSeq, hsq]

/-- The range of `clusterZeroSeq b` contains `Set.range b`. -/
theorem range_subset_range_clusterZeroSeq (b : ℕ → ℝ) :
    Set.range b ⊆ Set.range (clusterZeroSeq b) := by
  rintro _ ⟨k, rfl⟩; exact ⟨k ^ 2, clusterZeroSeq_sq b k⟩

/-- Whenever `b` is a zero-sequence, `clusterZeroSeq b` is also a zero-sequence. -/
theorem isZeroSequence_clusterZeroSeq {b : ℕ → ℝ} (hb : IsZeroSequence b) :
    IsZeroSequence (clusterZeroSeq b) := by
  obtain ⟨hpos, hanti, htend⟩ := isZeroSequence_iff.mp hb
  have hbounds : ∀ n : ℕ, b (Nat.sqrt n + 1) < clusterZeroSeq b n ∧
      clusterZeroSeq b n ≤ b (Nat.sqrt n) := fun n ↦ by
    let k := Nat.sqrt n
    have hk_le : k ^ 2 ≤ n := by dsimp [k]; have := Nat.sqrt_le n; nlinarith
    have hn_lt : n < k ^ 2 + 2 * k + 1 := by dsimp [k]; have := Nat.lt_succ_sqrt n; nlinarith
    have hi_le : ((n - k ^ 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by omega : n - k ^ 2 ≤ 2 * k)
    have hdiff_pos : 0 < b k - b (k + 1) := sub_pos.mpr (hanti (Nat.lt_succ_self k))
    have hden_pos : (0 : ℝ) < 4 * ((k : ℝ) + 1) ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · change b (k + 1) <
        b k - ((n - k ^ 2 : ℕ) : ℝ) * ((b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2))
      have hfrac : ((n - k ^ 2 : ℕ) : ℝ) * ((b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2)) <
          b k - b (k + 1) := by
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        nlinarith [show ((n - k ^ 2 : ℕ) : ℝ) < 4 * ((k : ℝ) + 1) ^ 2 by nlinarith]
      linarith
    · change b k - ((n - k ^ 2 : ℕ) : ℝ) * ((b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2)) ≤ b k
      linarith [show 0 ≤ ((n - k ^ 2 : ℕ) : ℝ) * ((b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2))
        by positivity]
  have hstrict : StrictAnti (clusterZeroSeq b) := strictAnti_nat_of_succ_lt fun n ↦ by
    let k := Nat.sqrt n
    have hk_le : k ^ 2 ≤ n := by dsimp [k]; have := Nat.sqrt_le n; nlinarith
    have hn_lt : n < k ^ 2 + 2 * k + 1 := by dsimp [k]; have := Nat.lt_succ_sqrt n; nlinarith
    let i : ℕ := n - k ^ 2; have hn_eq : n = k ^ 2 + i := by omega
    rcases lt_or_eq_of_le (by omega : i ≤ 2 * k) with hi_lt | hi_eq
    · have hsq1 : Nat.sqrt (n + 1) = k := by
        rw [hn_eq, add_assoc]; exact nat_sqrt_add_eq k (by omega)
      have hdiff_pos : 0 < b k - b (k + 1) := sub_pos.mpr (hanti (Nat.lt_succ_self k))
      have hstep_pos : 0 < (b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2) := by positivity
      dsimp only [clusterZeroSeq]; rw [hsq1]
      change b k - ((n + 1 - k ^ 2 : ℕ) : ℝ) * _ < b k - ((n - k ^ 2 : ℕ) : ℝ) * _
      rw [show ((n + 1 - k ^ 2 : ℕ) : ℝ) = ((n - k ^ 2 : ℕ) : ℝ) + 1 by
        exact_mod_cast (by omega : n + 1 - k ^ 2 = (n - k ^ 2) + 1)]; nlinarith
    · rw [show n + 1 = (k + 1) ^ 2 by rw [hn_eq, hi_eq]; ring, clusterZeroSeq_sq]
      exact (hbounds n).1
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m * m, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  exact isZeroSequence_iff.mpr ⟨fun n ↦ (hpos _).trans (hbounds n).1, hstrict,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htend.comp hsqrt_atTop)
      (fun n ↦ ((hpos _).trans (hbounds n).1).le) (fun n ↦ (hbounds n).2)⟩

/-- For every zero-sequence `b` and every `k ≥ 1`, the `(2 k + 1)`-element block
`i ↦ clusterZeroSeq b (k^2 + i)` is relatively `1 / (2 k)`-fine. -/
theorem isRelativelyEpsFineTuple_clusterZeroSeq {b : ℕ → ℝ} (hb : IsZeroSequence b)
    {k : ℕ} (hk : 1 ≤ k) : IsRelativelyEpsFineTuple (by omega : 2 ≤ 2 * k + 1)
      (fun i : Fin (2 * k + 1) ↦ clusterZeroSeq b (k ^ 2 + i.1)) (1 / (2 * (k : ℝ))) := by
  let step : ℝ := (b k - b (k + 1)) / (4 * ((k : ℝ) + 1) ^ 2)
  have hstep_pos : 0 < step := by
    have := (isZeroSequence_iff.mp hb).2.1 (Nat.lt_succ_self k); dsimp [step]; positivity
  have hval : ∀ i : Fin (2 * k + 1),
      clusterZeroSeq b (k ^ 2 + i.1) = b k - (i.1 : ℝ) * step := fun i ↦ by
    dsimp [clusterZeroSeq, step]
    rw [nat_sqrt_add_eq k (by omega), show k ^ 2 + i.1 - k ^ 2 = i.1 by omega]
  rw [isRelativelyEpsFineTuple_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [hval i, hval j]; nlinarith [Nat.cast_lt (α := ℝ).mpr hij]
  · dsimp only; rw [hval ⟨i.1, by omega⟩, hval ⟨i.1 + 1, by omega⟩, hval ⟨0, by omega⟩,
      hval ⟨2 * k + 1 - 1, by omega⟩]
    have hgap : (b k - (i.1 : ℝ) * step) - (b k - (((i.1 + 1 : ℕ) : ℝ) * step)) = step := by
      push_cast; ring
    have hspan : (b k - ((0 : ℕ) : ℝ) * step) -
        (b k - (((2 * k + 1 - 1 : ℕ) : ℝ) * step)) = (2 * (k : ℝ)) * step := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; push_cast; ring
    change ((b k - ((i.1 : ℕ) : ℝ) * step) - (b k - (((i.1 + 1 : ℕ) : ℝ) * step))) /
      ((b k - ((0 : ℕ) : ℝ) * step) - (b k - (((2 * k + 1 - 1 : ℕ) : ℝ) * step))) ≤
        1 / (2 * (k : ℝ))
    rw [hgap, hspan]
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    field_simp [hstep_pos.ne', hk_pos.ne']; rfl

/-- For any zero-sequence `b : ℕ → ℝ` (no matter how rapidly `b k → 0`), `clusterZeroSeq b` is a
zero-sequence whose range contains `Set.range b` and is arbitrarily relatively fine. -/
theorem isArbitrarilyRelativelyFine_range_clusterZeroSeq {b : ℕ → ℝ} (hb : IsZeroSequence b) :
    IsArbitrarilyRelativelyFine (Set.range (clusterZeroSeq b)) := by
  have hcz := isZeroSequence_clusterZeroSeq hb
  rw [isArbitrarilyRelativelyFine_iff_forall_relEpsFine_of_isBounded hcz.isBounded_range]
  intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; let m : ℕ := k + 1
  let y : Fin (2 * m + 1) → ℝ := fun i ↦ clusterZeroSeq b (m ^ 2 + i.1)
  have hle_eps : 1 / (2 * (m : ℝ)) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity) (by dsimp [m]; push_cast; linarith)).trans hk.le
  exact ⟨Set.range y, by rintro _ ⟨i, rfl⟩; exact ⟨m ^ 2 + i.1, rfl⟩, 2 * m + 1, by omega, y, rfl,
    (isRelativelyEpsFineTuple_clusterZeroSeq hb (Nat.succ_pos k)).mono hle_eps⟩

/-- Sufficient gap condition for `IsArbitrarilyRelativelyFine (Set.range x)` on a positive strictly
increasing sequence `x : ℕ → ℝ`. -/
theorem isArbitrarilyRelativelyFine_range_of_strictMono_gap_lt {x : ℕ → ℝ}
    (hpos : ∀ k, 0 < x k) (hmono : StrictMono x)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, m < n ∧
      ∀ k, m ≤ k → k < n → x (k + 1) - x k < ε * (1 - x m / x n)) :
    IsArbitrarilyRelativelyFine (Set.range x) := by
  intro ε hε; let C : ℝ := 1 / x 0 + 2
  have hx0 : 0 < x 0 := hpos 0; have hC_pos : 0 < C := by dsimp [C]; positivity
  obtain ⟨m, n, hmn, hmn_gap⟩ := hgap (ε / C) (div_pos hε hC_pos)
  let r : ℕ := n - m + 1; let y : Fin r → ℝ := fun i ↦ x (n - i.1); have hr : 2 ≤ r := by omega
  refine ⟨r, hr, y, fun _ _ hij ↦ hmono (by omega), fun i ↦ ⟨n - i.1, rfl⟩, fun i ↦ ?_⟩
  have hy0 : y ⟨0, by omega⟩ = x n := by simp [y]
  have hyr : y ⟨r - 1, by omega⟩ = x m := by dsimp [y, r]; congr 1; omega
  have hxn_pos : 0 < x n := hpos n
  have hw_le : 1 + |y ⟨0, by omega⟩| + |y ⟨r - 1, by omega⟩| ≤ C * x n := by
    rw [hy0, hyr, abs_of_pos hxn_pos, abs_of_pos (hpos m)]
    have h1 : 1 ≤ (1 / x 0) * x n := by
      have := mul_le_mul_of_nonneg_left (hmono.monotone (Nat.zero_le n))
        (by positivity : 0 ≤ 1 / x 0)
      rwa [one_div_mul_cancel hx0.ne'] at this
    have := hmono hmn; dsimp [C]; linarith
  let k : ℕ := n - 1 - i.1
  have hstep_eq : y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ = x (k + 1) - x k := by
    dsimp [y, k]
    rw [show n - i.1 = n - 1 - i.1 + 1 by omega, show n - (i.1 + 1) = n - 1 - i.1 by omega]
  calc (1 + |y ⟨0, by omega⟩| + |y ⟨r - 1, by omega⟩|) *
        (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
      = (1 + |y ⟨0, by omega⟩| + |y ⟨r - 1, by omega⟩|) * (x (k + 1) - x k) := by rw [hstep_eq]
    _ ≤ (C * x n) * ((ε / C) * (1 - x m / x n)) :=
        mul_le_mul hw_le (hmn_gap k (by omega) (by omega)).le
          (sub_pos.mpr (hmono (Nat.lt_succ_self k))).le (by positivity)
    _ = ε * (x n - x m) := by field_simp [hC_pos.ne', hxn_pos.ne']
    _ = ε * (y ⟨0, by omega⟩ - y ⟨r - 1, by omega⟩) := by rw [hy0, hyr]

/-- Unbounded small-gap criterion: a positive strictly increasing sequence `x : ℕ → ℝ` tending to
`+∞` and satisfying `x (k + 1) - x k < ε * (1 - x m / x n)` on blocks `m ≤ k < n` has unbounded and
arbitrarily relatively fine range. -/
theorem isArbitrarilyRelativelyFine_range_of_tendsto_atTop_gap_lt {x : ℕ → ℝ}
    (hpos : ∀ k, 0 < x k) (hmono : StrictMono x)
    (htend : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, m < n ∧
      ∀ k, m ≤ k → k < n → x (k + 1) - x k < ε * (1 - x m / x n)) :
    ¬ Bornology.IsBounded (Set.range x) ∧ IsArbitrarilyRelativelyFine (Set.range x) := by
  refine ⟨fun hbd ↦ ?_, isArbitrarilyRelativelyFine_range_of_strictMono_gap_lt hpos hmono hgap⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbd
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp htend (max R 0 + 1)
  have hle : |x k| ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR ⟨k, rfl⟩
  linarith [hk k le_rfl, le_abs_self (x k), le_max_left R 0]

/-- Every strictly increasing sequence `x : ℕ → ℝ` with `x k → +∞` and `x (k + 1) - x k → 0` has
arbitrarily relatively fine range. -/
theorem isArbitrarilyRelativelyFine_range_of_tendsto_atTop_sub_tendsto_zero {x : ℕ → ℝ}
    (hmono : StrictMono x) (htend : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hsub : Filter.Tendsto (fun k ↦ x (k + 1) - x k) Filter.atTop (nhds 0)) :
    IsArbitrarilyRelativelyFine (Set.range x) := by
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp htend 1; let z : ℕ → ℝ := fun k ↦ x (k + M)
  have hz_pos : ∀ k, 0 < z k := fun k ↦ zero_lt_one.trans_le (hM (k + M) (Nat.le_add_left M k))
  have hz_mono : StrictMono z := fun _ _ hij ↦ hmono (Nat.add_lt_add_right hij M)
  have hz_tend : Tendsto z atTop atTop := htend.comp (tendsto_add_atTop_nat M)
  have hz_sub : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) := by
    have heq : (fun k ↦ z (k + 1) - z k) = (fun k ↦ x (k + 1) - x k) ∘ (fun k ↦ k + M) := by
      ext k; dsimp [z]; rw [Nat.add_right_comm]
    rw [heq]; exact hsub.comp (tendsto_add_atTop_nat M)
  have hz_fine : IsArbitrarilyRelativelyFine (Set.range z) := by
    refine isArbitrarilyRelativelyFine_range_of_strictMono_gap_lt hz_pos hz_mono fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hz_sub.eventually (Iio_mem_nhds (half_pos hε)))
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hz_tend (2 * z m + 1)
    let n : ℕ := max (m + 1) N
    have hmn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
    have hdiv : z m / z n < 1 / 2 :=
      (div_lt_iff₀ (hz_pos n)).mpr (by linarith [hN n (le_max_right _ _)])
    exact ⟨m, n, hmn, fun k hmk _ ↦ (hm k hmk).trans (by nlinarith)⟩
  exact hz_fine.mono (by rintro _ ⟨k, rfl⟩; exact ⟨k + M, rfl⟩)

/-- For every exponent `α ∈ (0, 1)`, `{ (k + 1)^α | k : ℕ }` is arbitrarily relatively fine. -/
theorem isArbitrarilyRelativelyFine_rpow_nat_add_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsArbitrarilyRelativelyFine {x : ℝ | ∃ k : ℕ, x = ((k : ℝ) + 1) ^ α} := by
  have hrange : {x : ℝ | ∃ k : ℕ, x = ((k : ℝ) + 1) ^ α} =
      Set.range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α) := by ext; simp [eq_comm]
  rw [hrange]; let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ α
  have hmono : StrictMono x := strictMono_nat_of_lt_succ fun _ ↦
    Real.rpow_lt_rpow (by positivity) (by push_cast; linarith) hα.1
  have htend : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop hα.1).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound : ∀ k : ℕ, 0 ≤ x (k + 1) - x k ∧
      x (k + 1) - x k ≤ α * ((k : ℝ) + 1) ^ (-(1 - α)) := fun k ↦ by
    refine ⟨(sub_pos.mpr (hmono (Nat.lt_succ_self k))).le, ?_⟩
    let a : ℝ := (k : ℝ) + 1; have ha_pos : 0 < a := by dsimp [a]; positivity
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc a (a + 1)) := fun t ht ↦
      (Real.continuousAt_rpow_const t α (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans ht.1).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ α)
      (fun t ↦ α * t ^ (α - 1)) (by linarith : a < a + 1) hcont hderiv
    rw [show (a + 1) - a = 1 by ring, div_one] at hc_eq
    have hxk : x (k + 1) - x k = (a + 1) ^ α - a ^ α := by dsimp [x, a]; push_cast; ring_nf
    rw [hxk, ← hc_eq, show α - 1 = -(1 - α) by ring,
      Real.rpow_neg (ha_pos.trans hc_mem.1).le, Real.rpow_neg ha_pos.le]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos ha_pos (1 - α))
      (Real.rpow_le_rpow ha_pos.le hc_mem.1.le (by linarith [hα.2]))) hα.1.le
  have hsub0 : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ α * ((k : ℝ) + 1) ^ (-(1 - α))) atTop (𝓝 0) := by
      have hrp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 - α))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith [hα.2] : 0 < 1 - α)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := α)).mul hrp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)
  exact isArbitrarilyRelativelyFine_range_of_tendsto_atTop_sub_tendsto_zero hmono htend hsub0

/-- For every exponent `α ∈ (0, 1)`, `{ (k + 1)^α | k : ℕ }` is non-universal modulo similarities
with respect to sets whose complement has finite Lebesgue measure. -/
theorem not_isUniversalFiniteCompl_rpow_nat_add_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsUniversalFiniteCompl {x : ℝ | ∃ k : ℕ, x = ((k : ℝ) + 1) ^ α} :=
  not_isUniversalFiniteCompl_of_isArbitrarilyRelativelyFine
    (isArbitrarilyRelativelyFine_rpow_nat_add_one hα)

/-! ### Greedy extraction of fine and separated subpatterns -/

private lemma exists_greedy_subtuple_aux {k : ℕ} (hk : 2 ≤ k) {y : Fin k → ℝ} {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hfine : ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩ ≤ Δ) :
    ∀ (fuel : ℕ) (cur : Fin k), k - 1 - cur.1 ≤ fuel → Δ ≤ y cur - y ⟨k - 1, by omega⟩ →
      ∃ (m : ℕ) (_ : 2 ≤ m) (ι : Fin m → Fin k),
        StrictMono ι ∧ ι ⟨0, by omega⟩ = cur ∧ ι ⟨m - 1, by omega⟩ = ⟨k - 1, by omega⟩ ∧
        ∀ j : Fin (m - 1),
          Δ ≤ y (ι ⟨j.1, by omega⟩) - y (ι ⟨j.1 + 1, by omega⟩) ∧
            y (ι ⟨j.1, by omega⟩) - y (ι ⟨j.1 + 1, by omega⟩) ≤ 3 * Δ := by
  intro fuel; induction fuel with
  | zero =>
    intro cur hfuel hrem
    have heq : cur = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
    rw [heq, sub_self] at hrem; linarith
  | succ fuel ih =>
    intro cur hfuel hrem
    have hcur_lt : cur < ⟨k - 1, by omega⟩ := by
      by_contra hge; push Not at hge
      have heq : cur = ⟨k - 1, by omega⟩ := le_antisymm (Fin.mk_le_mk.mpr (by omega)) hge
      rw [heq, sub_self] at hrem; linarith
    rcases le_or_gt (y cur - y ⟨k - 1, by omega⟩) (3 * Δ) with hstop | hcont
    · let ι : Fin 2 → Fin k := Fin.cons cur (fun _ : Fin 1 ↦ ⟨k - 1, by omega⟩)
      have hι_mono : StrictMono ι := fun a b hab ↦ by
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact (Fin.not_lt_zero a hab).elim
        · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · simpa [ι] using hcur_lt
          · exfalso; have hlt : a'.1 + 1 < b'.1 + 1 := hab
            have heq := Subsingleton.elim a' b'; subst heq; omega
      refine ⟨2, le_rfl, ι, hι_mono, rfl, rfl, fun j ↦ ?_⟩
      have hj0 : (⟨j.1, by omega⟩ : Fin 2) = 0 := by ext; dsimp; omega
      have hj1 : (⟨j.1 + 1, by omega⟩ : Fin 2) = (0 : Fin 1).succ := by ext; dsimp; omega
      rw [hj0, hj1]; dsimp only [ι]; rw [Fin.cons_zero, Fin.cons_succ]; exact ⟨hrem, hstop⟩
    · let F : Finset (Fin k) := Finset.univ.filter (fun p : Fin k ↦ cur < p ∧ Δ ≤ y cur - y p)
      have hFne : F.Nonempty := ⟨⟨k - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur_lt, hrem⟩⟩
      let nxt : Fin k := F.min' hFne
      obtain ⟨_, hcur_nxt, hΔ_nxt⟩ := Finset.mem_filter.mp (Finset.min'_mem F hFne)
      have hprev_lt : y cur - y ⟨nxt.1 - 1, by omega⟩ < Δ := by
        rcases eq_or_lt_of_le (show cur.1 + 1 ≤ nxt.1 from hcur_nxt) with heq | hgt
        · have hce : (⟨nxt.1 - 1, by omega⟩ : Fin k) = cur := by ext; dsimp; omega
          rw [hce, sub_self]; exact hΔ_pos
        · by_contra hge; push Not at hge
          have hle := Finset.min'_le F ⟨nxt.1 - 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), hge⟩)
          change nxt.1 ≤ nxt.1 - 1 at hle; omega
      have hstep_prev : y ⟨nxt.1 - 1, by omega⟩ - y nxt ≤ Δ := by
        have hg := hfine ⟨nxt.1 - 1, by omega⟩
        have heq_nxt : (⟨(⟨nxt.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = nxt := by
          ext; dsimp; omega
        rwa [heq_nxt] at hg
      obtain ⟨m', hm', ι', hι'_mono, hι'0, hι'last, hι'_gaps⟩ :=
        ih nxt (by have : cur.1 < nxt.1 := hcur_nxt; omega) (by linarith)
      let ι : Fin (m' + 1) → Fin k := Fin.cons cur ι'
      have hι_mono : StrictMono ι := fun a b hab ↦ by
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact (Fin.not_lt_zero a hab).elim
        · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · dsimp only [ι]; rw [Fin.cons_zero, Fin.cons_succ]
            exact hcur_nxt.trans_le ((hι'0.symm : nxt = ι' ⟨0, by omega⟩).trans_le
              (hι'_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
          · dsimp only [ι]; rw [Fin.cons_succ, Fin.cons_succ]
            exact hι'_mono (Fin.mk_lt_mk.mpr (by have : a'.1 + 1 < b'.1 + 1 := hab; omega))
      have hι_last : ι ⟨m' + 1 - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
        have heq : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) = (⟨m' - 1, by omega⟩ : Fin m').succ :=
          by ext; dsimp; omega
        dsimp only [ι]; rw [heq, Fin.cons_succ, hι'last]
      refine ⟨m' + 1, by omega, ι, hι_mono, rfl, hι_last, fun j ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hj_pos
      · have he0 : (⟨j.1, by omega⟩ : Fin (m' + 1)) = 0 := by ext; dsimp; omega
        have he1 : (⟨j.1 + 1, by omega⟩ : Fin (m' + 1)) = (⟨0, by omega⟩ : Fin m').succ := by
          ext; dsimp; omega
        dsimp only [ι]; rw [he0, he1, Fin.cons_zero, Fin.cons_succ, hι'0]
        exact ⟨hΔ_nxt, by linarith⟩
      · have he0 : (⟨j.1, by omega⟩ : Fin (m' + 1)) = (⟨j.1 - 1, by omega⟩ : Fin m').succ := by
          ext; dsimp; omega
        have he1 : (⟨j.1 + 1, by omega⟩ : Fin (m' + 1)) =
            (⟨(⟨j.1 - 1, by omega⟩ : Fin (m' - 1)).1 + 1, by omega⟩ : Fin m').succ := by
          ext; dsimp; omega
        dsimp only [ι]; rw [he0, he1, Fin.cons_succ, Fin.cons_succ]
        exact hι'_gaps ⟨j.1 - 1, by omega⟩

/-- Every relatively `ε`-fine tuple `y : Fin k → ℝ` (`2 ≤ k`, `ε ≤ 1`) contains an order-preserving
subtuple starting at `y_1` and ending at `y_k` that is simultaneously relatively `ε`-separated and
relatively `3 * ε`-fine, with length in `[1 / (3 * ε) + 1, 1 / ε + 1]`. -/
theorem IsRelativelyEpsFineTuple.exists_subtuple_relSeparated_relFine {k : ℕ} {hk : 2 ≤ k}
    {y : Fin k → ℝ} {ε : ℝ} (h : IsRelativelyEpsFineTuple hk y ε) (hε_le : ε ≤ 1) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (ι : Fin m → Fin k),
      StrictMono ι ∧ ι ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ι ⟨m - 1, by omega⟩ = ⟨k - 1, by omega⟩ ∧
      IsRelativelyDeltaSeparatedTuple hm (y ∘ ι) ε ∧
      IsRelativelyEpsFineTuple hm (y ∘ ι) (3 * ε) ∧
      1 / (3 * ε) + 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 / ε + 1 := by
  have hε_pos : 0 < ε := h.pos
  have hspan_pos : 0 < y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ :=
    sub_pos.mpr (h.1 (Fin.mk_lt_mk.mpr (by omega)))
  let Δ : ℝ := ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)
  have hrem0 : Δ ≤ y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ :=
    mul_le_of_le_one_left hspan_pos.le hε_le
  obtain ⟨m, hm, ι, hι_mono, hι0, hιlast, hgaps⟩ :=
    exists_greedy_subtuple_aux hk (mul_pos hε_pos hspan_pos)
      (isRelativelyEpsFineTuple_iff_mul.mp h).2 (k - 1) ⟨0, by omega⟩ le_rfl hrem0
  have hz_anti : StrictAnti (y ∘ ι) := h.1.comp_strictMono hι_mono
  have hspan_eq : (y ∘ ι) ⟨0, by omega⟩ - (y ∘ ι) ⟨m - 1, by omega⟩ =
      y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩ := by simp [Function.comp_apply, hι0, hιlast]
  have hsep : IsRelativelyDeltaSeparatedTuple hm (y ∘ ι) ε := by
    rw [isRelativelyDeltaSeparatedTuple_iff_mul]
    exact ⟨hz_anti, fun j ↦ by rw [hspan_eq]; exact (hgaps j).1⟩
  have hfine3 : IsRelativelyEpsFineTuple hm (y ∘ ι) (3 * ε) := by
    rw [isRelativelyEpsFineTuple_iff_mul]; refine ⟨hz_anti, fun j ↦ ?_⟩; rw [hspan_eq]
    have h3 : y (ι ⟨j.1, by omega⟩) - y (ι ⟨j.1 + 1, by omega⟩) ≤
        3 * (ε * (y ⟨0, by omega⟩ - y ⟨k - 1, by omega⟩)) := (hgaps j).2
    dsimp only [Function.comp_apply]; linarith
  exact ⟨m, hm, ι, hι_mono, hι0, hιlast, hsep, hfine3, hfine3.card_ge, hsep.card_le hε_pos⟩

/-- Every arbitrarily relatively fine set `X ⊆ ℝ` contains, for every `ε ∈ (0, 1]`, a finite subset
`Y ⊆ X` that is simultaneously relatively `ε`-separated and relatively `3 * ε`-fine, with
cardinality in `[1 / (3 * ε) + 1, 1 / ε + 1]`. -/
theorem IsArbitrarilyRelativelyFine.exists_relSeparated_relFine {X : Set ℝ}
    (hX : IsArbitrarilyRelativelyFine X) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y ε ∧ IsRelativelyEpsFine Y (3 * ε) ∧
      1 / (3 * ε) + 1 ≤ (Y.ncard : ℝ) ∧ (Y.ncard : ℝ) ≤ 1 / ε + 1 := by
  obtain ⟨Y₀, hY₀X, k, hk, y, rfl, hfine⟩ := hX.exists_isRelativelyEpsFine hε_pos
  obtain ⟨m, hm, ι, _, _, _, hsep, hfine3, hcard_ge, hcard_le⟩ :=
    hfine.exists_subtuple_relSeparated_relFine hε_le
  let Y : Set ℝ := Set.range (y ∘ ι)
  have hYX : Y ⊆ X := by rintro _ ⟨j, rfl⟩; exact hY₀X ⟨ι j, rfl⟩
  have hncard : (Y.ncard : ℝ) = (m : ℝ) := by
    dsimp [Y]; rw [Set.ncard_range_of_injective hsep.1.injective, Nat.card_fin]
  exact ⟨Y, hYX, ⟨m, hm, y ∘ ι, rfl, hsep⟩, ⟨m, hm, y ∘ ι, rfl, hfine3⟩,
    hncard ▸ hcard_ge, hncard ▸ hcard_le⟩

end Papers.arxiv_1512_05607

end
