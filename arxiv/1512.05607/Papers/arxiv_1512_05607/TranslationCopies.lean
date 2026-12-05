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

public import Papers.arxiv_1512_05607.AlmostAllCopiesPartA

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Papers.arxiv_1512_05607.LocallyPeriodic

/-!
# Translation Universality Dichotomy and Countable-Scale Avoidance

This module formalizes Section 4 (The case of translation copies) and the countable-scales remark
at the end of Section 3 of Miroslav Chlebík, *On the Erdős similarity problem*
(`arXiv:1512.05607v1`), under standard Lean axioms.

Without scaling, universality of a subset $X \subseteq \mathbb{R}$ modulo translations with respect
to measurable sets whose complement has sufficiently small Lebesgue measure is governed completely
by *uniform local finiteness*:
$$
\sup_{u \in \mathbb{R}} \mathrm{card}\bigl(X \cap [u, u + 1]\bigr) < \infty.
$$
Every uniformly locally finite set is linearly bounded locally finite, whereas dyadic cluster sets
show that the converse fails strictly. When $X$ is uniformly locally finite, open-component
counting bounds $\lambda((G - X) \cap [u, v])$ linearly on long intervals, guaranteeing infinite
measure of $\mathbb{R} \setminus (G - X)$ whenever $\lambda(G)$ is below an explicit positive
threshold. Conversely, when $X$ is not uniformly locally finite, probabilistic box-averaging solves
the approximate covering problem on $[0, 1]$, forcing $\mu_X$ and $\tilde\mu_X$ to vanish on
$\mathbb{R} \times \{1\}$ and hence on $\mathbb{R} \times C$ for any countable set of nonzero
scales $C \subseteq \mathbb{R} \setminus \{0\}$.

## Main declarations

* `Papers.arxiv_1512_05607.IsUniformlyLocallyFinite`,
  `Papers.arxiv_1512_05607.isUniformlyLocallyFinite_iff_iSup_encard_lt_top`,
  `Papers.arxiv_1512_05607.isUniformlyLocallyFinite_iff_forall_interval_ge_one`,
  `Papers.arxiv_1512_05607.isUniformlyLocallyFinite_diff_finite_iff`,
  `Papers.arxiv_1512_05607.IsUniformlyLocallyFinite.isLinearlyBoundedLocallyFinite`:
  uniformly locally finite sets, extended-cardinality and long-interval characterizations, finite
  perturbation invariance, and inclusion in linearly bounded locally finite sets.
* `Papers.arxiv_1512_05607.dyadicClusterSet`,
  `Papers.arxiv_1512_05607.dyadicClusterSet_linearlyBounded_and_not_uniformlyLocallyFinite`,
  `Papers.arxiv_1512_05607.isUniformlyLocallyFinite_natRange`:
  explicit benchmark separating `IsLinearlyBoundedLocallyFinite` from `IsUniformlyLocallyFinite`,
  and positive integer benchmark `Set.range (fun n : ℕ ↦ (n : ℝ))`.
* `Papers.arxiv_1512_05607.volume_Icc_add_four_translations_ge_one`,
  `Papers.arxiv_1512_05607.exists_pos_forall_measurableSet_volume_translations_eq_top`:
  quantitative positive-density translation bound on length-$4$ intervals and infinite-measure
  translation avoidance for uniformly locally finite sets.
* `Papers.arxiv_1512_05607.exists_isOpen_lt_and_volume_Icc_sdiff_sub_lt`,
  `Papers.arxiv_1512_05607.bushOuterMeasure_univ_prod_singleton_one_eq_zero`,
  `Papers.arxiv_1512_05607.tildeBushOuterMeasure_univ_prod_singleton_one_eq_zero`,
  `Papers.arxiv_1512_05607.exists_isOpen_forall_translate_inter_infinite`:
  solution of the approximate covering problem on $[0, 1]$, vanishing of $\mu_X$ and $\tilde\mu_X$
  on $\mathbb{R} \times \{1\}$, and open sets of arbitrarily small measure meeting every translate
  $a + X$ infinitely often.
* `Papers.arxiv_1512_05607.dichotomy_translationUniversality`,
  `Papers.arxiv_1512_05607.isUniformlyLocallyFinite_iff_exists_pos_forall_translations`:
  complete translation universality dichotomy and exact characterization.
* `Papers.arxiv_1512_05607.tildeBushOuterMeasure_univ_prod_eq_zero_of_countable`,
  `Papers.arxiv_1512_05607.exists_isOpen_forall_countable_scales_inter_infinite`:
  extension to countably many nonzero scales $B = \mathbb{R} \times C$.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 3 remark, lines 707–709, and Section 4,
lines 741–792):
* Uniformly locally finite sets and strict separation from linearly bounded sets (lines 752–755):
  `IsUniformlyLocallyFinite`, `isUniformlyLocallyFinite_iff_iSup_encard_lt_top`,
  `isUniformlyLocallyFinite_iff_forall_interval_ge_one`, `IsUniformlyLocallyFinite.union_finite`,
  `isUniformlyLocallyFinite_diff_finite_iff`,
  `IsUniformlyLocallyFinite.isLinearlyBoundedLocallyFinite`, `dyadicClusterSet`,
  `dyadicClusterSet_linearlyBounded_and_not_uniformlyLocallyFinite`.
* `\label{strnast}` (Theorem 14, Part (a), lines 761 & 768–773):
  `volume_sub_inter_Icc_le_of_forall_interval_ge_one`,
  `volume_Icc_add_four_translations_ge_one`,
  `exists_pos_forall_measurableSet_volume_translations_eq_top`.
* Approximate covering problem (lines 781–790):
  `exists_isOpen_lt_and_volume_Icc_sdiff_sub_lt`.
* `\label{strnast}` (Theorem 14, Part (b) & complete dichotomy, lines 759–765 & 776–791):
  `bushOuterMeasure_univ_prod_singleton_one_eq_zero`,
  `tildeBushOuterMeasure_univ_prod_singleton_one_eq_zero`,
  `forall_translate_inter_infinite_iff_forall_finite_not_exists_subset_compl`,
  `exists_isOpen_forall_translate_inter_infinite`,
  `dichotomy_translationUniversality`,
  `isUniformlyLocallyFinite_iff_exists_pos_forall_translations`,
  `isUniformlyLocallyFinite_natRange`.
* Section 3 countable-scales remark on `\label{trinast}` (lines 707–709):
  `tildeBushOuterMeasure_univ_prod_eq_zero_of_countable`,
  `exists_isOpen_forall_countable_scales_inter_infinite`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Uniformly locally finite sets and structural properties -/

/-- A subset `X ⊆ ℝ` is *uniformly locally finite* if there exists a uniform bound `N : ℕ` such
that for every `u : ℝ`, `X ∩ [u, u + 1]` is finite and has cardinality at most `N`. -/
def IsUniformlyLocallyFinite (X : Set ℝ) : Prop :=
  ∃ N : ℕ, ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).Finite ∧ (X ∩ Set.Icc u (u + 1)).ncard ≤ N

theorem isUniformlyLocallyFinite_def (X : Set ℝ) :
    IsUniformlyLocallyFinite X =
      (∃ N : ℕ, ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).Finite ∧ (X ∩ Set.Icc u (u + 1)).ncard ≤ N) := by
  rfl

@[simp, grind =]
theorem isUniformlyLocallyFinite_iff {X : Set ℝ} :
    IsUniformlyLocallyFinite X ↔
      ∃ N : ℕ, ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).Finite ∧ (X ∩ Set.Icc u (u + 1)).ncard ≤ N := by
  rfl

private lemma finite_and_ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι)
    (t : ι → Set α) (ht : ∀ i ∈ s, (t i).Finite) :
    (⋃ i ∈ s, t i).Finite ∧ (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hta : (t a).Finite := ht a (Finset.mem_insert_self a s)
    have hts : ∀ i ∈ s, (t i).Finite := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    obtain ⟨hfin_s, hcard_s⟩ := ih hts
    rw [Finset.set_biUnion_insert]
    refine ⟨hta.union hfin_s, ?_⟩
    calc (t a ∪ ⋃ i ∈ s, t i).ncard
        ≤ (t a).ncard + (⋃ i ∈ s, t i).ncard := Set.ncard_union_le _ _
      _ ≤ (t a).ncard + ∑ i ∈ s, (t i).ncard := Nat.add_le_add_left hcard_s _
      _ = ∑ i ∈ insert a s, (t i).ncard :=
          (Finset.sum_insert (f := fun i ↦ (t i).ncard) ha).symm

/-- Extended-cardinality supremum characterization of uniformly locally finite sets:
`sup_{u ∈ ℝ} encard(X ∩ [u, u + 1]) < ⊤`. -/
theorem isUniformlyLocallyFinite_iff_iSup_encard_lt_top {X : Set ℝ} :
    IsUniformlyLocallyFinite X ↔ (⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard) < ⊤ := by
  rw [isUniformlyLocallyFinite_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine (iSup_le fun u ↦ ?_).trans_lt (ENat.natCast_lt_top N)
    obtain ⟨hfin, hcard⟩ := hN u
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hcard
  · intro hlt
    let S : ℕ := (⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard).toNat
    have hS_eq : (S : ℕ∞) = ⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard :=
      ENat.natCast_toNat hlt.ne
    refine ⟨S, fun u ↦ ?_⟩
    have hle : (X ∩ Set.Icc u (u + 1)).encard ≤ (S : ℕ∞) := by
      rw [hS_eq]
      exact le_iSup (fun v : ℝ ↦ (X ∩ Set.Icc v (v + 1)).encard) u
    have hfin : (X ∩ Set.Icc u (u + 1)).Finite :=
      Set.encard_lt_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top S))
    refine ⟨hfin, ?_⟩
    rw [← hfin.cast_ncard_eq] at hle
    exact Nat.cast_le.mp hle

private lemma finite_and_ncard_Icc_le_of_unit_bound {X : Set ℝ} {N : ℕ}
    (hN : ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).Finite ∧ (X ∩ Set.Icc u (u + 1)).ncard ≤ N)
    {u v : ℝ} (huv : u ≤ v) :
    (X ∩ Set.Icc u v).Finite ∧ ((X ∩ Set.Icc u v).ncard : ℝ) ≤ (N : ℝ) * (v - u + 1) := by
  let k : ℕ := ⌊v - u⌋₊ + 1
  let t : ℕ → Set ℝ := fun j ↦ X ∩ Set.Icc (u + j) (u + j + 1)
  have hsub : X ∩ Set.Icc u v ⊆ ⋃ j ∈ Finset.range k, t j := by
    rintro x ⟨hxX, hux, hxv⟩
    let j : ℕ := ⌊x - u⌋₊
    have hj_le : j ≤ ⌊v - u⌋₊ := Nat.floor_mono (by linarith)
    have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
    have h1 : (j : ℝ) ≤ x - u := Nat.floor_le (by linarith)
    have h2 : x - u < (j : ℝ) + 1 := Nat.lt_floor_add_one (x - u)
    exact mem_biUnion hj_mem ⟨hxX, by linarith, by linarith⟩
  obtain ⟨hfin_u, hcard_u⟩ :=
    finite_and_ncard_biUnion_finset_le (Finset.range k) t (fun j _ ↦ (hN (u + j)).1)
  refine ⟨hfin_u.subset hsub, ?_⟩
  have hncard_le : (X ∩ Set.Icc u v).ncard ≤ k * N := by
    calc (X ∩ Set.Icc u v).ncard
        ≤ (⋃ j ∈ Finset.range k, t j).ncard := Set.ncard_le_ncard hsub hfin_u
      _ ≤ ∑ j ∈ Finset.range k, (t j).ncard := hcard_u
      _ ≤ ∑ _j ∈ Finset.range k, N := Finset.sum_le_sum fun j _ ↦ (hN (u + j)).2
      _ = k * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hk_real : (k : ℝ) ≤ v - u + 1 := by
    dsimp [k]; push_cast
    linarith [Nat.floor_le (sub_nonneg.mpr huv)]
  calc ((X ∩ Set.Icc u v).ncard : ℝ)
      ≤ (k : ℝ) * N := by exact_mod_cast hncard_le
    _ ≤ (v - u + 1) * N := mul_le_mul_of_nonneg_right hk_real (Nat.cast_nonneg N)
    _ = (N : ℝ) * (v - u + 1) := mul_comm _ _

/-- Long-interval linear cardinality characterization of uniformly locally finite sets: there
exists `M ≥ 0` such that `card(X ∩ [u, v]) ≤ M * (v - u)` whenever `1 ≤ v - u`. -/
theorem isUniformlyLocallyFinite_iff_forall_interval_ge_one {X : Set ℝ} :
    IsUniformlyLocallyFinite X ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : ℝ, 1 ≤ v - u →
        (X ∩ Set.Icc u v).Finite ∧ ((X ∩ Set.Icc u v).ncard : ℝ) ≤ M * (v - u) := by
  rw [isUniformlyLocallyFinite_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨2 * (N : ℝ), by positivity, fun u v huv ↦ ?_⟩
    obtain ⟨hfin, hcard⟩ := finite_and_ncard_Icc_le_of_unit_bound hN (by linarith : u ≤ v)
    refine ⟨hfin, hcard.trans ?_⟩
    have hle : v - u + 1 ≤ 2 * (v - u) := by linarith
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans_eq (by ring)
  · rintro ⟨M, _, hM⟩
    refine ⟨⌈M⌉₊, fun u ↦ ?_⟩
    obtain ⟨hfin, hcard⟩ := hM u (u + 1) (by linarith)
    refine ⟨hfin, ?_⟩
    have hle : ((X ∩ Set.Icc u (u + 1)).ncard : ℝ) ≤ (⌈M⌉₊ : ℝ) := by
      calc ((X ∩ Set.Icc u (u + 1)).ncard : ℝ)
          ≤ M * (u + 1 - u) := hcard
        _ = M := by ring
        _ ≤ ⌈M⌉₊ := Nat.le_ceil M
    exact Nat.cast_le.mp hle

/-- Subset monotonicity of `IsUniformlyLocallyFinite`. -/
theorem IsUniformlyLocallyFinite.mono {X Y : Set ℝ} (hX : IsUniformlyLocallyFinite X)
    (hYX : Y ⊆ X) : IsUniformlyLocallyFinite Y := by
  obtain ⟨N, hN⟩ := hX
  refine ⟨N, fun u ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hN u
  have hsub : Y ∩ Set.Icc u (u + 1) ⊆ X ∩ Set.Icc u (u + 1) := inter_subset_inter_left _ hYX
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- Every finite subset of `ℝ` is uniformly locally finite. -/
theorem IsUniformlyLocallyFinite.of_finite {X : Set ℝ} (hX : X.Finite) :
    IsUniformlyLocallyFinite X :=
  ⟨X.ncard, fun _ ↦ ⟨hX.inter_of_left _, Set.ncard_le_ncard inter_subset_left hX⟩⟩

/-- Union with any finite set preserves `IsUniformlyLocallyFinite`. -/
theorem IsUniformlyLocallyFinite.union_finite {X K : Set ℝ} (hX : IsUniformlyLocallyFinite X)
    (hK : K.Finite) : IsUniformlyLocallyFinite (X ∪ K) := by
  obtain ⟨N, hN⟩ := hX
  refine ⟨N + K.ncard, fun u ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hN u
  have heq : (X ∪ K) ∩ Set.Icc u (u + 1) =
      (X ∩ Set.Icc u (u + 1)) ∪ (K ∩ Set.Icc u (u + 1)) :=
    Set.union_inter_distrib_right X K _
  rw [heq]
  refine ⟨hfin.union (hK.inter_of_left _), ?_⟩
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add hcard (Set.ncard_le_ncard inter_subset_left hK))

/-- Removing a finite subset preserves `IsUniformlyLocallyFinite` in both directions. -/
theorem isUniformlyLocallyFinite_diff_finite_iff {X K : Set ℝ} (hK : K.Finite) :
    IsUniformlyLocallyFinite (X \ K) ↔ IsUniformlyLocallyFinite X :=
  ⟨fun h ↦ (h.union_finite hK).mono (Set.subset_sdiff_union (s := X) (t := K)),
   fun h ↦ h.mono Set.sdiff_subset⟩

/-- Nonzero scalar dilation preserves `IsUniformlyLocallyFinite`. -/
theorem IsUniformlyLocallyFinite.smul_set {b : ℝ} (hb : b ≠ 0) {X : Set ℝ}
    (hX : IsUniformlyLocallyFinite X) : IsUniformlyLocallyFinite (b • X) := by
  obtain ⟨N, hN⟩ := hX
  refine ⟨⌈(N : ℝ) * (|b⁻¹| + 1)⌉₊, fun u ↦ ?_⟩
  let a : ℝ := min (b⁻¹ * u) (b⁻¹ * (u + 1))
  let c : ℝ := max (b⁻¹ * u) (b⁻¹ * (u + 1))
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_Icc_le_of_unit_bound hN (min_le_max : a ≤ c)
  have hsub : (b • X) ∩ Set.Icc u (u + 1) ⊆ (b * ·) '' (X ∩ Set.Icc a c) := by
    rintro _ ⟨⟨x, hxX, rfl⟩, hu1, hu2⟩
    refine ⟨x, ⟨hxX, ?_⟩, rfl⟩
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hinv_neg : b⁻¹ < 0 := inv_lt_zero.mpr hb_neg
      have h1 : b⁻¹ * (u + 1) ≤ x := by
        have := mul_le_mul_of_nonpos_left hu2 hinv_neg.le
        simpa [inv_mul_cancel_left₀ hb] using this
      have h2 : x ≤ b⁻¹ * u := by
        have := mul_le_mul_of_nonpos_left hu1 hinv_neg.le
        simpa [inv_mul_cancel_left₀ hb] using this
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    · have hinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
      have h1 : b⁻¹ * u ≤ x := by
        have := mul_le_mul_of_nonneg_left hu1 hinv_pos.le
        simpa [inv_mul_cancel_left₀ hb] using this
      have h2 : x ≤ b⁻¹ * (u + 1) := by
        have := mul_le_mul_of_nonneg_left hu2 hinv_pos.le
        simpa [inv_mul_cancel_left₀ hb] using this
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have hca : c - a = |b⁻¹| := by
    dsimp [a, c]
    rcases le_or_gt (b⁻¹ * u) (b⁻¹ * (u + 1)) with hle | hgt
    · rw [min_eq_left hle, max_eq_right hle]
      have hnn : 0 ≤ b⁻¹ := by nlinarith
      rw [abs_of_nonneg hnn]; ring
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      have hnp : b⁻¹ < 0 := by nlinarith
      rw [abs_of_neg hnp]; ring
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  have hncard_le : ((b • X) ∩ Set.Icc u (u + 1)).ncard ≤ (X ∩ Set.Icc a c).ncard :=
    (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
  have hreal : (((b • X) ∩ Set.Icc u (u + 1)).ncard : ℝ) ≤ (⌈(N : ℝ) * (|b⁻¹| + 1)⌉₊ : ℝ) := by
    calc (((b • X) ∩ Set.Icc u (u + 1)).ncard : ℝ)
        ≤ ((X ∩ Set.Icc a c).ncard : ℝ) := Nat.cast_le.mpr hncard_le
      _ ≤ (N : ℝ) * (c - a + 1) := hcard
      _ = (N : ℝ) * (|b⁻¹| + 1) := by rw [hca]
      _ ≤ ⌈(N : ℝ) * (|b⁻¹| + 1)⌉₊ := Nat.le_ceil _
  exact Nat.cast_le.mp hreal

/-- Invariance of `IsUniformlyLocallyFinite` under nonzero scalar dilation. -/
theorem isUniformlyLocallyFinite_smul_set_iff {b : ℝ} (hb : b ≠ 0) {X : Set ℝ} :
    IsUniformlyLocallyFinite (b • X) ↔ IsUniformlyLocallyFinite X :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hb] using h.smul_set (inv_ne_zero hb),
   fun h ↦ h.smul_set hb⟩

/-- Every uniformly locally finite subset of `ℝ` is linearly bounded locally finite. -/
theorem IsUniformlyLocallyFinite.isLinearlyBoundedLocallyFinite {X : Set ℝ}
    (hX : IsUniformlyLocallyFinite X) : IsLinearlyBoundedLocallyFinite X := by
  obtain ⟨M, hM0, hM⟩ := isUniformlyLocallyFinite_iff_forall_interval_ge_one.mp hX
  rw [isLinearlyBoundedLocallyFinite_iff]
  refine ⟨2 * M, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨hfin, hcard⟩ := hM (-(n : ℝ)) n (by linarith)
  exact ⟨hfin, hcard.trans_eq (by ring)⟩

/-- Every uniformly locally finite subset of `ℝ` is countable. -/
theorem IsUniformlyLocallyFinite.countable {X : Set ℝ} (hX : IsUniformlyLocallyFinite X) :
    X.Countable :=
  hX.isLinearlyBoundedLocallyFinite.countable

/-- If `X ⊆ ℝ` is not uniformly locally finite, then for every `n : ℕ` there exist `u : ℝ` and a
finite subset `Y ⊆ X ∩ [u, u + 1]` of exact cardinality `n`. -/
theorem exists_finset_subset_Icc_unit_card_eq_of_not_isUniformlyLocallyFinite {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) (n : ℕ) :
    ∃ (u : ℝ) (Y : Finset ℝ), (Y : Set ℝ) ⊆ X ∩ Set.Icc u (u + 1) ∧ Y.card = n := by
  by_cases hfin_all : ∀ u : ℝ, (X ∩ Set.Icc u (u + 1)).Finite
  · have hex : ∃ u : ℝ, n < (X ∩ Set.Icc u (u + 1)).ncard := by
      by_contra hno
      push Not at hno
      exact hX ⟨n, fun u ↦ ⟨hfin_all u, hno u⟩⟩
    obtain ⟨u, hgt⟩ := hex
    have hfin := hfin_all u
    have hle : n ≤ hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hgt.le
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨u, Y, (Finset.coe_subset.mpr hYsub).trans (by simp), hYcard⟩
  · push Not at hfin_all
    obtain ⟨u, hinf⟩ := hfin_all
    obtain ⟨Y, hYsub, hYcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    exact ⟨u, Y, hYsub, hYcard⟩

/-- Every set that fails to be uniformly locally finite contains a countable subset that also fails
to be uniformly locally finite. -/
theorem exists_countable_not_isUniformlyLocallyFinite_subset {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) :
    ∃ X₁ : Set ℝ, X₁ ⊆ X ∧ X₁.Countable ∧ ¬ IsUniformlyLocallyFinite X₁ := by
  classical
  have hex : ∀ m : ℕ, ∃ (u : ℝ) (Y : Finset ℝ),
      (Y : Set ℝ) ⊆ X ∩ Set.Icc u (u + 1) ∧ Y.card = m :=
    fun m ↦ exists_finset_subset_Icc_unit_card_eq_of_not_isUniformlyLocallyFinite hX m
  let u : ℕ → ℝ := fun m ↦ (hex m).choose
  let Y : ℕ → Finset ℝ := fun m ↦ (hex m).choose_spec.choose
  have hY_sub : ∀ m, (Y m : Set ℝ) ⊆ X ∩ Set.Icc (u m) (u m + 1) :=
    fun m ↦ (hex m).choose_spec.choose_spec.1
  have hY_card : ∀ m, (Y m).card = m := fun m ↦ (hex m).choose_spec.choose_spec.2
  refine ⟨⋃ m : ℕ, (Y m : Set ℝ), iUnion_subset fun m ↦ (hY_sub m).trans inter_subset_left,
    countable_iUnion fun m ↦ (Y m).countable_toSet, fun ⟨N, hN⟩ ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hN (u (N + 1))
  have hsub : (Y (N + 1) : Set ℝ) ⊆
      (⋃ m : ℕ, (Y m : Set ℝ)) ∩ Set.Icc (u (N + 1)) (u (N + 1) + 1) :=
    fun x hx ↦ ⟨mem_iUnion.mpr ⟨N + 1, hx⟩, (hY_sub (N + 1) hx).2⟩
  have hle : N + 1 ≤ N := by
    calc N + 1 = (Y (N + 1)).card := (hY_card (N + 1)).symm
      _ = (Y (N + 1) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ((⋃ m : ℕ, (Y m : Set ℝ)) ∩ Set.Icc (u (N + 1)) (u (N + 1) + 1)).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ N := hcard
  omega

/-! ### Explicit separation benchmark: linearly bounded vs. uniformly locally finite -/

/-- Explicit dyadic cluster set placing `m` distinct points `2^m + j / (m + 1)` (`0 ≤ j < m`)
inside `[2^m, 2^m + 1]` for every `m ≥ 1`. -/
def dyadicClusterSet : Set ℝ :=
  {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ j : ℕ, j < m ∧ x = (2 : ℝ) ^ m + (j : ℝ) / ((m : ℝ) + 1)}

theorem dyadicClusterSet_def :
    dyadicClusterSet =
      {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ j : ℕ, j < m ∧ x = (2 : ℝ) ^ m + (j : ℝ) / ((m : ℝ) + 1)} := by
  rfl

@[simp, grind =]
theorem mem_dyadicClusterSet_iff {x : ℝ} :
    x ∈ dyadicClusterSet ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ j : ℕ, j < m ∧ x = (2 : ℝ) ^ m + (j : ℝ) / ((m : ℝ) + 1) := by
  rfl

private lemma sum_two_pow_range_le (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), 2 ^ m) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

/-- The benchmark `dyadicClusterSet` is linearly bounded locally finite, whereas it is not
uniformly locally finite, witnessing that the converse to
`IsUniformlyLocallyFinite.isLinearlyBoundedLocallyFinite` fails strictly. -/
theorem dyadicClusterSet_linearlyBounded_and_not_uniformlyLocallyFinite :
    IsLinearlyBoundedLocallyFinite dyadicClusterSet ∧
      ¬ IsUniformlyLocallyFinite dyadicClusterSet := by
  constructor
  · rw [isLinearlyBoundedLocallyFinite_iff]
    refine ⟨2, zero_le_two, fun n _ ↦ ?_⟩
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun m ↦ 2 ^ m ≤ n)
    let pt : ℕ → ℕ → ℝ := fun m j ↦ (2 : ℝ) ^ m + (j : ℝ) / ((m : ℝ) + 1)
    let F : Finset ℝ := S.biUnion (fun m ↦ (Finset.range m).image (pt m))
    have hsub : dyadicClusterSet ∩ Set.Icc (-(n : ℝ)) n ⊆ (F : Set ℝ) := by
      rintro x ⟨hxD, _, hxn⟩
      rw [mem_dyadicClusterSet_iff] at hxD
      obtain ⟨m, hm1, j, hjm, rfl⟩ := hxD
      have hfrac_nn : (0 : ℝ) ≤ (j : ℝ) / ((m : ℝ) + 1) := by positivity
      have hpow_real : (2 : ℝ) ^ m ≤ (n : ℝ) := by linarith
      have hpow_nat : 2 ^ m ≤ n := by exact_mod_cast hpow_real
      have hm_le_n : m ≤ n := Nat.lt_two_pow_self.le.trans hpow_nat
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le_n⟩, hpow_nat⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨m, hmS, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩⟩)
    refine ⟨F.finite_toSet.subset hsub, ?_⟩
    have hF_le : F.card ≤ 2 * n := by
      have hcard_bi : F.card ≤ ∑ m ∈ S, m := by
        calc F.card ≤ ∑ m ∈ S, ((Finset.range m).image (pt m)).card := Finset.card_biUnion_le
          _ ≤ ∑ m ∈ S, (Finset.range m).card := Finset.sum_le_sum fun m _ ↦ Finset.card_image_le
          _ = ∑ m ∈ S, m := by simp
      rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
      · rw [hS_emp, Finset.sum_empty] at hcard_bi
        omega
      · let k : ℕ := S.max' hS_ne
        have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
        have hk_pow : 2 ^ k ≤ n := (Finset.mem_filter.mp hk_mem).2
        have hS_sub : S ⊆ Finset.range (k + 1) := fun m hm ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S m hm))
        calc F.card ≤ ∑ m ∈ S, m := hcard_bi
          _ ≤ ∑ m ∈ Finset.range (k + 1), m :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ Nat.zero_le _)
          _ ≤ ∑ m ∈ Finset.range (k + 1), 2 ^ m :=
              Finset.sum_le_sum fun m _ ↦ Nat.lt_two_pow_self.le
          _ ≤ 2 * 2 ^ k := sum_two_pow_range_le k
          _ ≤ 2 * n := Nat.mul_le_mul_left 2 hk_pow
    have hncard_le : (dyadicClusterSet ∩ Set.Icc (-(n : ℝ)) n).ncard ≤ 2 * n :=
      (Set.ncard_le_ncard hsub F.finite_toSet).trans ((Set.ncard_coe_finset F).trans_le hF_le)
    exact_mod_cast hncard_le
  · rintro ⟨N, hN⟩
    let m : ℕ := N + 1
    let u : ℝ := (2 : ℝ) ^ m
    let f : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ m + (j : ℝ) / ((m : ℝ) + 1)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : (i : ℝ) / ((m : ℝ) + 1) = (j : ℝ) / ((m : ℝ) + 1) := by dsimp [f] at hij; linarith
      have h2 : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hpos.ne').mp h1
      exact Nat.cast_injective h2
    let F : Finset ℝ := (Finset.range m).image f
    have hF_sub : (F : Set ℝ) ⊆ dyadicClusterSet ∩ Set.Icc u (u + 1) := by
      intro x hx
      obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hj : j < m := Finset.mem_range.mp hj_mem
      have hj_lt : (j : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : j < m + 1)
      have hfrac_nn : (0 : ℝ) ≤ (j : ℝ) / ((m : ℝ) + 1) := by positivity
      have hfrac_le : (j : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr hj_lt.le
      refine ⟨mem_dyadicClusterSet_iff.mpr ⟨m, by omega, j, hj, rfl⟩, ?_, ?_⟩
      · dsimp [u, f]; linarith
      · dsimp [u, f]; linarith
    obtain ⟨hfin, hcard⟩ := hN u
    have hF_card : F.card = N + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    have hle : N + 1 ≤ N := by
      calc N + 1 = F.card := hF_card.symm
        _ = (F : Set ℝ).ncard := (Set.ncard_coe_finset F).symm
        _ ≤ (dyadicClusterSet ∩ Set.Icc u (u + 1)).ncard := Set.ncard_le_ncard hF_sub hfin
        _ ≤ N := hcard
    omega

/-! ### Part (a): Open-component counting and positive-density translation bounds -/

private lemma volume_Ioo_sub_inter_Icc_le {X : Set ℝ} {M : ℝ}
    (hX : ∀ u v : ℝ, 1 ≤ v - u →
      (X ∩ Set.Icc u v).Finite ∧ ((X ∩ Set.Icc u v).ncard : ℝ) ≤ M * (v - u))
    {d δ u v : ℝ} (hδ : 0 < δ) (huv : 1 ≤ v - u) :
    volume ((Set.Ioo d (d + δ) - X) ∩ Set.Icc u v) ≤
      ENNReal.ofReal (M * (v - u + δ)) * volume (Set.Ioo d (d + δ)) := by
  obtain ⟨hfin, hcard⟩ := hX (d - v) (d + δ - u) (by linarith)
  let F : Finset ℝ := hfin.toFinset
  have hsub : (Set.Ioo d (d + δ) - X) ∩ Set.Icc u v ⊆
      ⋃ x ∈ F, (fun z ↦ z - x) '' Set.Ioo d (d + δ) := by
    rintro a ⟨⟨z, hz, x, hxX, rfl⟩, hua, hav⟩
    have hx_mem : x ∈ X ∩ Set.Icc (d - v) (d + δ - u) :=
      ⟨hxX, by linarith [hz.1], by linarith [hz.2]⟩
    exact mem_biUnion (hfin.mem_toFinset.mpr hx_mem) ⟨z, hz, rfl⟩
  have hterm : ∀ x ∈ F,
      volume ((fun z ↦ z - x) '' Set.Ioo d (d + δ)) = volume (Set.Ioo d (d + δ)) := fun x _ ↦ by
    have heq : (fun z : ℝ ↦ z - x) '' Set.Ioo d (d + δ) = ((-x) + ·) '' Set.Ioo d (d + δ) := by
      ext w; simp [sub_eq_add_neg, add_comm]
    rw [heq, image_add_left, measure_preimage_add]
  calc volume ((Set.Ioo d (d + δ) - X) ∩ Set.Icc u v)
      ≤ volume (⋃ x ∈ F, (fun z ↦ z - x) '' Set.Ioo d (d + δ)) := measure_mono hsub
    _ ≤ ∑ x ∈ F, volume ((fun z ↦ z - x) '' Set.Ioo d (d + δ)) := measure_biUnion_finset_le F _
    _ = ∑ _x ∈ F, volume (Set.Ioo d (d + δ)) := Finset.sum_congr rfl hterm
    _ = (F.card : ℝ≥0∞) * volume (Set.Ioo d (d + δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (F.card : ℝ) * volume (Set.Ioo d (d + δ)) := by
        rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (M * (v - u + δ)) * volume (Set.Ioo d (d + δ)) := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hF_eq : (F.card : ℝ) = ((X ∩ Set.Icc (d - v) (d + δ - u)).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card _ hfin]
        rw [hF_eq]
        exact hcard.trans_eq (by ring)

private lemma isOpen_ordConnectedComponent_real {U : Set ℝ} (hU : IsOpen U) (x : ℝ) :
    IsOpen (Set.ordConnectedComponent U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y (ordConnectedComponent_subset hy)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y hδ) fun z hz ↦ ?_
  refine mem_ordConnectedComponent_trans hy ?_
  rw [mem_ordConnectedComponent]
  intro w hw
  apply hball
  rw [Metric.mem_ball, Real.dist_eq] at hz ⊢
  have hzab := abs_lt.mp hz
  rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma ordConnectedComponent_eq_Ioo_of_volume_lt_top {U : Set ℝ} (hU : IsOpen U)
    (hU_fin : volume U < ⊤) {x : ℝ} (hx : x ∈ U) :
    ∃ a b : ℝ, a < b ∧ Set.ordConnectedComponent U x = Set.Ioo a b := by
  let J := Set.ordConnectedComponent U x
  have hJU : J ⊆ U := ordConnectedComponent_subset
  have hJne : J.Nonempty := ⟨x, self_mem_ordConnectedComponent.mpr hx⟩
  have hJopen : IsOpen J := isOpen_ordConnectedComponent_real hU x
  have hJconn : OrdConnected J := inferInstance
  have hx_mem : x ∈ J := self_mem_ordConnectedComponent.mpr hx
  have hbdd_below : BddBelow J := by
    by_contra hnot
    have hIio : Set.Iio x ⊆ J := fun y hy ↦ by
      obtain ⟨w, hwJ, hwy⟩ := not_bddBelow_iff.mp hnot y
      exact hJconn.out hwJ hx_mem ⟨hwy.le, hy.le⟩
    have htop : volume J = ⊤ :=
      top_unique ((Real.volume_Iio (a := x)).symm.trans_le (measure_mono hIio))
    exact hU_fin.ne (top_unique (htop ▸ measure_mono hJU))
  have hbdd_above : BddAbove J := by
    by_contra hnot
    have hIoi : Set.Ioi x ⊆ J := fun y hy ↦ by
      obtain ⟨z, hzJ, hyz⟩ := not_bddAbove_iff.mp hnot y
      exact hJconn.out hx_mem hzJ ⟨hy.le, hyz.le⟩
    have htop : volume J = ⊤ :=
      top_unique ((Real.volume_Ioi (a := x)).symm.trans_le (measure_mono hIoi))
    exact hU_fin.ne (top_unique (htop ▸ measure_mono hJU))
  let a := sInf J
  let b := sSup J
  have ha_not : a ∉ J := fun haJ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJopen a haJ
    have hmem : a - δ / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring,
        abs_of_neg (by linarith)]
      linarith)
    exact not_lt_of_ge (csInf_le hbdd_below hmem) (by linarith)
  have hb_not : b ∉ J := fun hbJ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJopen b hbJ
    have hmem : b + δ / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show b + δ / 2 - b = δ / 2 by ring,
        abs_of_pos (by linarith)]
      linarith)
    exact not_lt_of_ge (le_csSup hbdd_above hmem) (by linarith)
  have hax : a < x := lt_of_le_of_ne (csInf_le hbdd_below hx_mem) (fun h ↦ ha_not (h ▸ hx_mem))
  have hxb : x < b := lt_of_le_of_ne (le_csSup hbdd_above hx_mem) (fun h ↦ hb_not (h ▸ hx_mem))
  refine ⟨a, b, hax.trans hxb, ?_⟩
  ext y
  constructor
  · intro hyJ
    exact ⟨lt_of_le_of_ne (csInf_le hbdd_below hyJ) (fun h ↦ ha_not (h ▸ hyJ)),
      lt_of_le_of_ne (le_csSup hbdd_above hyJ) (fun h ↦ hb_not (h ▸ hyJ))⟩
  · rintro ⟨hay, hyb⟩
    obtain ⟨w, hwJ, hwa⟩ := exists_lt_of_csInf_lt hJne hay
    obtain ⟨z, hzJ, hzb⟩ := exists_lt_of_lt_csSup hJne hyb
    exact hJconn.out hwJ hzJ ⟨hwa.le, hzb.le⟩

/-- Upper bound on `volume ((U - X) ∩ [u, v])` for an open set `U ⊆ ℝ` of measure `< r`:
summing over all connected open-interval components of `U` gives
`volume ((U - X) ∩ [u, v]) ≤ M * (v - u + r) * volume U`. -/
theorem volume_sub_inter_Icc_le_of_forall_interval_ge_one {X : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hX : ∀ u v : ℝ, 1 ≤ v - u →
      (X ∩ Set.Icc u v).Finite ∧ ((X ∩ Set.Icc u v).ncard : ℝ) ≤ M * (v - u))
    {U : Set ℝ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hU_vol : volume U < ENNReal.ofReal r)
    {u v : ℝ} (huv : 1 ≤ v - u) :
    volume ((U - X) ∩ Set.Icc u v) ≤ ENNReal.ofReal (M * (v - u + r)) * volume U := by
  have hU_fin : volume U < ⊤ := hU_vol.trans ENNReal.ofReal_lt_top
  let 𝒞 : Set (Set ℝ) := Set.ordConnectedComponent U '' U
  have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
    rintro J₁ ⟨x₁, _, rfl⟩ J₂ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro y ⟨hy₁, hy₂⟩
    apply hne
    change y ∈ Set.ordConnectedComponent U x₁ at hy₁
    change y ∈ Set.ordConnectedComponent U x₂ at hy₂
    have hy₁' : x₁ ∈ Set.ordConnectedComponent U y := mem_ordConnectedComponent_comm.mp hy₁
    have hy₂' : x₂ ∈ Set.ordConnectedComponent U y := mem_ordConnectedComponent_comm.mp hy₂
    exact (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hy₁')).symm.trans
      (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hy₂'))
  have h𝒞_count : 𝒞.Countable := by
    refine h𝒞_disj.countable_of_nonempty_interior fun J hJ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hJ
    change (interior (Set.ordConnectedComponent U x)).Nonempty
    rw [(isOpen_ordConnectedComponent_real hU x).interior_eq]
    exact ⟨x, self_mem_ordConnectedComponent.mpr hx⟩
  have : Countable ↑𝒞 := h𝒞_count.to_subtype
  have hU_eq : U = ⋃ J : ↑𝒞, (J : Set ℝ) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact mem_iUnion.mpr
        ⟨⟨Set.ordConnectedComponent U x, x, hx, rfl⟩, self_mem_ordConnectedComponent.mpr hx⟩
    · obtain ⟨⟨_, y, _, rfl⟩, hxy⟩ := mem_iUnion.mp hx
      exact ordConnectedComponent_subset hxy
  have hJ_open : ∀ J : ↑𝒞, IsOpen (J : Set ℝ) := by
    rintro ⟨J, hJ⟩
    obtain ⟨x, _, rfl⟩ := hJ
    exact isOpen_ordConnectedComponent_real hU x
  have hpair : Pairwise fun J₁ J₂ : ↑𝒞 ↦ Disjoint (J₁ : Set ℝ) (J₂ : Set ℝ) :=
    fun J₁ J₂ hne ↦ h𝒞_disj J₁.2 J₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hsum_vol : (∑' J : ↑𝒞, volume (J : Set ℝ)) = volume U := by
    conv_rhs => rw [hU_eq]
    exact (measure_iUnion hpair fun J ↦ (hJ_open J).measurableSet).symm
  have hcov : (U - X) ∩ Set.Icc u v ⊆ ⋃ J : ↑𝒞, ((J : Set ℝ) - X) ∩ Set.Icc u v := by
    rintro a ⟨⟨z, hzU, x, hxX, rfl⟩, haIcc⟩
    rw [hU_eq, mem_iUnion] at hzU
    obtain ⟨J, hzJ⟩ := hzU
    exact mem_iUnion.mpr ⟨J, ⟨z, hzJ, x, hxX, rfl⟩, haIcc⟩
  have hterm : ∀ J : ↑𝒞, volume (((J : Set ℝ) - X) ∩ Set.Icc u v) ≤
      ENNReal.ofReal (M * (v - u + r)) * volume (J : Set ℝ) := by
    rintro ⟨J, hJ⟩
    obtain ⟨x, hx, rfl⟩ := hJ
    obtain ⟨a, b, hab, hJ_eq⟩ := ordConnectedComponent_eq_Ioo_of_volume_lt_top hU hU_fin hx
    have hJU : Set.Ioo a b ⊆ U := hJ_eq ▸ ordConnectedComponent_subset
    have hba_lt : b - a < r := by
      have hlt : volume (Set.Ioo a b) < ENNReal.ofReal r := (measure_mono hJU).trans_lt hU_vol
      rw [Real.volume_Ioo] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt
    have heq : Set.Ioo a b = Set.Ioo a (a + (b - a)) := by ring_nf
    change volume ((Set.ordConnectedComponent U x - X) ∩ Set.Icc u v) ≤
      ENNReal.ofReal (M * (v - u + r)) * volume (Set.ordConnectedComponent U x)
    rw [hJ_eq, heq]
    refine (volume_Ioo_sub_inter_Icc_le hX (sub_pos.mpr hab) huv).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact mul_le_mul_of_nonneg_left (by linarith) hM0
  calc volume ((U - X) ∩ Set.Icc u v)
      ≤ volume (⋃ J : ↑𝒞, ((J : Set ℝ) - X) ∩ Set.Icc u v) := measure_mono hcov
    _ ≤ ∑' J : ↑𝒞, volume (((J : Set ℝ) - X) ∩ Set.Icc u v) := measure_iUnion_le _
    _ ≤ ∑' J : ↑𝒞, ENNReal.ofReal (M * (v - u + r)) * volume (J : Set ℝ) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (M * (v - u + r)) * ∑' J : ↑𝒞, volume (J : Set ℝ) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (M * (v - u + r)) * volume U := by rw [hsum_vol]

private lemma isOpen_sub_set {U : Set ℝ} (hU : IsOpen U) (S : Set ℝ) : IsOpen (U - S) := by
  have heq : U - S = ⋃ x ∈ S, (fun z ↦ z - x) '' U := by
    ext a; simp only [Set.mem_sub, mem_iUnion, mem_image, exists_prop]
    exact ⟨fun ⟨z, hz, x, hx, h⟩ ↦ ⟨x, hx, z, hz, h⟩,
      fun ⟨x, hx, z, hz, h⟩ ↦ ⟨z, hz, x, hx, h⟩⟩
  rw [heq]
  exact isOpen_biUnion fun x _ ↦ (Homeomorph.subRight x).isOpenMap U hU

private lemma setOf_translate_subset_compl_eq (X G : Set ℝ) :
    {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ} = (G - X)ᶜ := by
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_sub, not_exists, not_and]
  constructor
  · rintro h g hg x hx rfl
    exact h ⟨x, hx, by ring⟩ hg
  · rintro h _ ⟨x, hx, rfl⟩ hg
    exact h (a + x) hg x hx (by ring)

/-- Quantitative positive-density translation bound on every length-`4` interval `[u, u + 4]`: if
`card(X ∩ [u, v]) ≤ M * (v - u)` whenever `1 ≤ v - u`, then for every `G ⊆ ℝ` with
`volume G < ENNReal.ofReal (1 / (2 * (M + 1)))` and every `u : ℝ`, the set of `a ∈ [u, u + 4]`
with `a + X ⊆ Gᶜ` has outer measure at least `1`. -/
theorem volume_Icc_add_four_translations_ge_one {X : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hX : ∀ u v : ℝ, 1 ≤ v - u →
      (X ∩ Set.Icc u v).Finite ∧ ((X ∩ Set.Icc u v).ncard : ℝ) ≤ M * (v - u))
    {G : Set ℝ} (hG : volume G < ENNReal.ofReal (1 / (2 * (M + 1)))) (u : ℝ) :
    1 ≤ volume {a ∈ Set.Icc u (u + 4) | (fun x ↦ a + x) '' X ⊆ Gᶜ} := by
  let r : ℝ := 1 / (2 * (M + 1))
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]; rw [div_le_one (by positivity)]; linarith
  have hG_fin : volume G ≠ ⊤ := (hG.trans ENNReal.ofReal_lt_top).ne
  let η : ℝ≥0∞ := (ENNReal.ofReal r - volume G) / 2
  have hη_pos : 0 < η := ENNReal.div_pos (tsub_pos_of_lt hG).ne' (by norm_num)
  obtain ⟨U, hGU, hU_open, hU_lt⟩ := G.exists_isOpen_lt_add hG_fin hη_pos.ne'
  have hU_vol : volume U < ENNReal.ofReal r := by
    refine hU_lt.trans_le ?_
    have htwo : η + η = ENNReal.ofReal r - volume G := by
      dsimp [η]
      rw [← mul_two, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    have hle : volume G + η ≤ volume G + (η + η) := by gcongr; exact le_self_add
    exact hle.trans_eq (by rw [htwo, add_tsub_cancel_of_le hG.le])
  have hUX_open : IsOpen (U - X) := isOpen_sub_set hU_open X
  have hUX_le : volume ((U - X) ∩ Set.Icc u (u + 4)) ≤ ENNReal.ofReal (5 / 2) := by
    calc volume ((U - X) ∩ Set.Icc u (u + 4))
        ≤ ENNReal.ofReal (M * (u + 4 - u + r)) * volume U :=
          volume_sub_inter_Icc_le_of_forall_interval_ge_one hM0 hX hU_open hr_pos hU_vol
            (by linarith)
      _ ≤ ENNReal.ofReal (M * (4 + r)) * ENNReal.ofReal r := by
          have heq : u + 4 - u + r = 4 + r := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_left hU_vol.le zero_le
      _ = ENNReal.ofReal (M * (4 + r) * r) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (5 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : M * (4 + r) ≤ (M + 1) * 5 := by nlinarith
          calc M * (4 + r) * r ≤ (M + 1) * 5 * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
            _ = 5 / 2 := by dsimp [r]; field_simp [(by positivity : (M + 1) ≠ 0)]
  have hpart : volume (Set.Icc u (u + 4) ∩ (U - X)) + volume (Set.Icc u (u + 4) \ (U - X)) =
      ENNReal.ofReal 4 := by
    rw [measure_inter_add_sdiff _ hUX_open.measurableSet, Real.volume_Icc]
    ring_nf
  have hsdiff_ge : (1 : ℝ≥0∞) ≤ volume (Set.Icc u (u + 4) \ (U - X)) := by
    rw [inter_comm] at hpart
    have h4 : ENNReal.ofReal 4 ≤ ENNReal.ofReal (5 / 2) + volume (Set.Icc u (u + 4) \ (U - X)) := by
      rw [← hpart]; gcongr
    have hsplit : ENNReal.ofReal 4 = ENNReal.ofReal (5 / 2) + ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hsplit] at h4
    have hge := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h4
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact h1_le.trans hge
  have hsub_compl : Set.Icc u (u + 4) \ (U - X) ⊆
      {a ∈ Set.Icc u (u + 4) | (fun x ↦ a + x) '' X ⊆ Gᶜ} := by
    intro a ⟨haIcc, haUX⟩
    refine ⟨haIcc, ?_⟩
    have haGX : a ∈ (G - X)ᶜ := fun haG ↦ haUX (Set.sub_subset_sub hGU Subset.rfl haG)
    rwa [← setOf_translate_subset_compl_eq] at haGX
  exact hsdiff_ge.trans (measure_mono hsub_compl)

/-- If `X ⊆ ℝ` is uniformly locally finite, then there exists `ε > 0` such that whenever `G ⊆ ℝ` is
Lebesgue measurable with `volume G < ENNReal.ofReal ε`, the set of translation shifts `a ∈ ℝ` with
`a + X ⊆ Gᶜ` has infinite Lebesgue measure. -/
theorem exists_pos_forall_measurableSet_volume_translations_eq_top {X : Set ℝ}
    (hX : IsUniformlyLocallyFinite X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, MeasurableSet G → volume G < ENNReal.ofReal ε →
      volume {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ} = ⊤ := by
  obtain ⟨M, hM0, hM⟩ := isUniformlyLocallyFinite_iff_forall_interval_ge_one.mp hX
  let ε : ℝ := 1 / (2 * (M + 1))
  refine ⟨ε, by positivity, fun G hG_meas hG_vol ↦ ?_⟩
  have hGX_meas : MeasurableSet (G - X) := by
    have heq : G - X = ⋃ x ∈ X, (fun z : ℝ ↦ z + x) ⁻¹' G := by
      ext a; simp only [Set.mem_sub, mem_iUnion, mem_preimage, exists_prop]
      refine ⟨fun ⟨z, hz, x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨a + x, h, x, hx, by ring⟩⟩
      have hzx : a + x = z := by linarith
      exact hzx ▸ hz
    rw [heq]
    exact MeasurableSet.biUnion hX.countable fun x _ ↦ hG_meas.preimage (by fun_prop)
  let S : Set ℝ := {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ}
    rw [setOf_translate_subset_compl_eq]; exact hGX_meas.compl
  let Bk : ℕ → Set ℝ := fun k ↦ S ∩ Set.Ico (4 * (k : ℝ)) (4 * (k : ℝ) + 4)
  have hBk_meas : ∀ k : ℕ, MeasurableSet (Bk k) := fun k ↦ hS_meas.inter measurableSet_Ico
  have hBk_disj : Pairwise fun m n : ℕ ↦ Disjoint (Bk m) (Bk n) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    rintro a ⟨⟨_, hm1, hm2⟩, ⟨_, hn1, hn2⟩⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlt
      push_cast at hle; linarith
    · have hle : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hgt
      push_cast at hle; linarith
  have hBk_ge : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ volume (Bk k) := fun k ↦ by
    have hge1 := volume_Icc_add_four_translations_ge_one hM0 hM hG_vol (4 * (k : ℝ))
    have hsub : {a ∈ Set.Icc (4 * (k : ℝ)) (4 * (k : ℝ) + 4) | (fun x ↦ a + x) '' X ⊆ Gᶜ} ⊆
        Bk k ∪ {4 * (k : ℝ) + 4} := by
      rintro a ⟨⟨ha1, ha2⟩, haS⟩
      rcases lt_or_eq_of_le ha2 with hlt | rfl
      · exact Or.inl ⟨haS, ha1, hlt⟩
      · exact Or.inr rfl
    calc (1 : ℝ≥0∞)
        ≤ volume {a ∈ Set.Icc (4 * (k : ℝ)) (4 * (k : ℝ) + 4) |
            (fun x ↦ a + x) '' X ⊆ Gᶜ} := hge1
      _ ≤ volume (Bk k ∪ {4 * (k : ℝ) + 4}) := measure_mono hsub
      _ ≤ volume (Bk k) + volume ({4 * (k : ℝ) + 4} : Set ℝ) := measure_union_le _ _
      _ = volume (Bk k) := by simp
  have hsum_top : (∑' k : ℕ, volume (Bk k)) = ⊤ := by
    by_contra hlt
    have h0 : Tendsto (fun k : ℕ ↦ volume (Bk k)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hlt
    obtain ⟨k, hk⟩ := (h0.eventually (gt_mem_nhds zero_lt_one)).exists
    exact hk.not_ge (hBk_ge k)
  exact eq_top_iff.mpr (hsum_top.symm.trans_le
    ((measure_iUnion hBk_disj hBk_meas).symm.trans_le
      (measure_mono (iUnion_subset fun _ ↦ inter_subset_left))))

/-! ### Approximate covering problem on `[0, 1]` -/

private lemma exists_pos_lt_isDeltaSeparated_of_finset {YF : Finset ℝ} (hcard : 2 ≤ YF.card)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < c ∧ IsDeltaSeparated (YF : Set ℝ) δ := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < YF.card)
  have hne_off : YF.offDiag.Nonempty := ⟨(y₁, y₂), Finset.mem_offDiag.mpr ⟨hy₁, hy₂, hne⟩⟩
  let D : Finset ℝ := YF.offDiag.image (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
  have hD_ne : D.Nonempty := hne_off.image _
  let dmin : ℝ := D.min' hD_ne
  have hdmin_pos : 0 < dmin := by
    have hmem : dmin ∈ D := Finset.min'_mem D hD_ne
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hmem
    rw [← heq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hab).2.2)
  let δ : ℝ := min (dmin / 2) (c / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hdmin_pos) (half_pos hc)
  have hδ_lt : δ < c := (min_le_right _ _).trans_lt (half_lt_self hc)
  refine ⟨δ, hδ_pos, hδ_lt, isDeltaSeparated_iff_pairwise.mpr ?_⟩
  refine ⟨YF.finite_toSet, ?_, fun x hx z hz hxz ↦ ?_⟩
  · rwa [Set.ncard_coe_finset]
  · have hmem : |x - z| ∈ D :=
      Finset.mem_image.mpr ⟨(x, z), Finset.mem_offDiag.mpr
        ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hz, hxz⟩, rfl⟩
    have hle : dmin ≤ |x - z| := Finset.min'_le D _ hmem
    have hδ_le : δ ≤ dmin / 2 := min_le_left _ _
    linarith

/-- Solution of the approximate covering problem: if `X ⊆ ℝ` is not uniformly locally finite, then
for every `ε > 0` there exists an open set `G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` and
`volume ([0, 1] \ (G - X)) < ENNReal.ofReal ε`. -/
theorem exists_isOpen_lt_and_volume_Icc_sdiff_sub_lt {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      volume (Set.Icc (0 : ℝ) 1 \ (G - X)) < ENNReal.ofReal ε := by
  let ε₀ : ℝ := min (ε / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  have hε₀_lt_ε : ε₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hlog_neg : Real.log ε₀ < 0 := Real.log_neg hε₀_pos (by linarith)
  let n : ℕ := max 2 (⌊3 * (-Real.log ε₀) / ε₀⌋₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_gt : 3 * (-Real.log ε₀) / ε₀ < (n : ℝ) := by
    have h1 : 3 * (-Real.log ε₀) / ε₀ < ((⌊3 * (-Real.log ε₀) / ε₀⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact h1.trans_le (by exact_mod_cast le_max_right 2 _)
  have hexp_lt : Real.exp (-((n : ℝ) * ε₀ / 3)) < ε₀ := by
    have hmul : 3 * (-Real.log ε₀) < (n : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hn_gt
    have hlt_log : -((n : ℝ) * ε₀ / 3) < Real.log ε₀ := by linarith
    simpa [Real.exp_log hε₀_pos] using Real.exp_lt_exp.mpr hlt_log
  obtain ⟨u₀, YF, hYF_sub, hYF_card⟩ :=
    exists_finset_subset_Icc_unit_card_eq_of_not_isUniformlyLocallyFinite hX n
  let Y : Set ℝ := (YF : Set ℝ)
  obtain ⟨δ, hδ_pos, hδ_lt, hY_sep⟩ :=
    exists_pos_lt_isDeltaSeparated_of_finset (hYF_card ▸ hn2) (by positivity : 0 < ε₀ / 8)
  have hpair_sep : ∀ x ∈ Y, ∀ z ∈ Y, x ≠ z → δ ≤ |x - z| :=
    (isDeltaSeparated_iff_pairwise.mp hY_sep).2.2
  let k : ℕ := ⌈ε₀ / δ⌉₊ - 1
  have hceil_ge : 8 ≤ ⌈ε₀ / δ⌉₊ := by
    have h8 : ((8 : ℕ) : ℝ) < ε₀ / δ := by
      push_cast; exact (lt_div_iff₀ hδ_pos).mpr (by linarith)
    exact Nat.cast_le.mp (h8.le.trans (Nat.le_ceil _))
  have hk_cast : (k : ℝ) = (⌈ε₀ / δ⌉₊ : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkδ_lt : (k : ℝ) * δ < ε₀ := by
    have hlt : (⌈ε₀ / δ⌉₊ : ℝ) < ε₀ / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_lt : (k : ℝ) < ε₀ / δ := by linarith
    exact (lt_div_iff₀ hδ_pos).mp hk_lt
  have hkδ_ge : (7 / 8 : ℝ) * ε₀ ≤ (k : ℝ) * δ := by
    have hle : ε₀ / δ ≤ (⌈ε₀ / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : ε₀ ≤ ((k : ℝ) + 1) * δ := by
      have : ε₀ / δ ≤ (k : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hδ_pos).mp this
    linarith
  let I : Set ℝ := Set.Ioo (0 : ℝ) δ
  let E : Set (ℝ × ℝ) := lineBush Y I
  have hE_open : IsOpen E := IsOpen.lineBush isOpen_Ioo Y
  let A₀ : ℝ := u₀ - δ
  let B₀ : ℝ := u₀ + 2
  have hslice_vol : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      volume (horizSlice E 1 ∩ Set.Icc (a - B₀) (a - A₀)) = ENNReal.ofReal ((n : ℝ) * δ) := by
    intro a ⟨ha0, ha1⟩
    rw [horizSlice_lineBush_one]
    have hIY_eq : I - Y = ⋃ y ∈ YF, Set.Ioo (-y) (δ - y) := by
      ext z
      simp only [I, Y, Set.mem_sub, mem_Ioo, Finset.mem_coe, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨w, ⟨hw0, hwδ⟩, y, hy, rfl⟩
        exact ⟨y, hy, by linarith, by linarith⟩
      · rintro ⟨y, hy, hz1, hz2⟩
        exact ⟨z + y, ⟨by linarith, by linarith⟩, y, hy, by ring⟩
    have hsub_window : I - Y ⊆ Set.Icc (a - B₀) (a - A₀) := by
      rw [hIY_eq]
      intro z hz
      obtain ⟨y, hy, hz1, hz2⟩ := mem_iUnion₂.mp hz
      obtain ⟨_, hy1, hy2⟩ := hYF_sub (Finset.mem_coe.mpr hy)
      exact ⟨by dsimp [B₀]; linarith, by dsimp [A₀]; linarith⟩
    rw [inter_eq_self_of_subset_left hsub_window, hIY_eq]
    have hdisj : (YF : Set ℝ).PairwiseDisjoint (fun y : ℝ ↦ Set.Ioo (-y) (δ - y)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro z ⟨⟨hz1a, hz1b⟩, ⟨hz2a, hz2b⟩⟩
      have hsep := hpair_sep y₁ hy₁ y₂ hy₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hsep; linarith
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep; linarith
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    have hterm : ∀ y ∈ YF, volume (Set.Ioo (-y) (δ - y)) = ENNReal.ofReal δ := fun y _ ↦ by
      rw [Real.volume_Ioo]; ring_nf
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hYF_card, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  let f : ℝ → ℝ × ℝ := fun a ↦ (a, (1 : ℝ))
  have hf_meas : Measurable f := by fun_prop
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let ν : Measure (ℝ × ℝ) := Measure.map f μ₀
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ]; exact measure_lt_top μ₀ _⟩
  obtain ⟨u, _, hu_le⟩ := exists_mem_box_measure_compl_biUnion_le
    (fun _ : Fin k ↦ E) (fun _ ↦ hE_open.measurableSet) ν
    (fun _ : Fin k ↦ A₀) (fun _ : Fin k ↦ B₀) (fun _ ↦ by dsimp [A₀, B₀]; linarith)
  let G : Set ℝ := ⋃ i : Fin k, (u i + ·) '' I
  have hG_open : IsOpen G :=
    isOpen_iUnion fun i ↦ (Homeomorph.addLeft (u i)).isOpenMap I isOpen_Ioo
  have hG_vol : volume G < ENNReal.ofReal ε := by
    calc volume G
        ≤ ∑ i : Fin k, volume ((u i + ·) '' I) := measure_iUnion_fintype_le volume _
      _ = ∑ _i : Fin k, ENNReal.ofReal δ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [image_add_left, measure_preimage_add, Real.volume_Ioo, sub_zero]
      _ = (k : ℝ≥0∞) * ENNReal.ofReal δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((k : ℝ) * δ) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      _ < ENNReal.ofReal ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hkδ_lt
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hε₀_lt_ε
  let S : Set (ℝ × ℝ) := (⋃ i : Fin k, ((u i, (0 : ℝ)) + ·) '' E)ᶜ
  have hS_meas : MeasurableSet S :=
    (MeasurableSet.iUnion fun i ↦
      ((Homeomorph.addLeft (u i, (0 : ℝ))).isOpenMap E hE_open).measurableSet).compl
  have hνS : ν S = volume (Set.Icc (0 : ℝ) 1 \ (G - Y)) := by
    have hbush_eq : (⋃ i : Fin k, ((u i, (0 : ℝ)) + ·) '' E) = lineBush Y G := by
      dsimp only [E, G]
      rw [lineBush_iUnion_right]
      exact iUnion_congr fun i ↦ (lineBush_add_left (u i) Y I).symm
    have hpre_eq : f ⁻¹' S = (G - Y)ᶜ := by
      ext a
      simp only [f, S, hbush_eq, mem_preimage, mem_compl_iff]
      rw [← mem_horizSlice_iff, horizSlice_lineBush_one]
    rw [Measure.map_apply hf_meas hS_meas, hpre_eq,
      Measure.restrict_apply ((isOpen_sub_set hG_open Y).measurableSet.compl),
      inter_comm, ← Set.sdiff_eq]
  have hint_le : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (- ∑ _i : Fin k,
      (B₀ - A₀)⁻¹ *
        (volume (horizSlice E p.2 ∩ Set.Icc (p.1 - B₀) (p.1 - A₀))).toReal)) ∂ν) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) := by
    let Fint : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (- ∑ _i : Fin k,
      (B₀ - A₀)⁻¹ * (volume (horizSlice E p.2 ∩ Set.Icc (p.1 - B₀) (p.1 - A₀))).toReal))
    have hFint_meas : Measurable Fint := by
      refine ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (Measurable.neg ?_))
      refine Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul ?_
      let T : Set ((ℝ × ℝ) × ℝ) :=
        {q | (q.2, q.1.2) ∈ E ∧ q.2 ∈ Set.Icc (q.1.1 - B₀) (q.1.1 - A₀)}
      have hT_meas : MeasurableSet T :=
        (hE_open.measurableSet.preimage (Continuous.measurable (by fun_prop))).inter
          ((measurableSet_le (Continuous.measurable (by fun_prop))
              (Continuous.measurable (by fun_prop))).inter
            (measurableSet_le (Continuous.measurable (by fun_prop))
              (Continuous.measurable (by fun_prop))))
      have heq_m : (fun p : ℝ × ℝ ↦ volume (horizSlice E p.2 ∩ Set.Icc (p.1 - B₀) (p.1 - A₀))) =
          fun p : ℝ × ℝ ↦ volume {t : ℝ | (p, t) ∈ T} := by
        ext p; congr 1; ext t; simp [T, mem_horizSlice_iff]
      refine Measurable.ennreal_toReal ?_
      rw [heq_m]
      exact measurable_measure_prodMk_left hT_meas
    change (∫⁻ p, Fint p ∂ν) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3)))
    rw [lintegral_map hFint_meas hf_meas]
    have hpt : ∀ a ∈ Set.Icc (0 : ℝ) 1,
        Fint (f a) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) := by
      intro a ha
      dsimp only [Fint, f]
      rw [hslice_vol a ha, ENNReal.toReal_ofReal (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hBA : B₀ - A₀ = 2 + δ := by dsimp [A₀, B₀]; ring
      rw [hBA]
      have hδ_bound : δ < 1 / 8 := by linarith
      have hBA_pos : 0 < 2 + δ := by linarith
      have hfrac : ε₀ / 3 ≤ (k : ℝ) * ((2 + δ)⁻¹ * δ) := by
        have hrw : (k : ℝ) * ((2 + δ)⁻¹ * δ) = ((k : ℝ) * δ) / (2 + δ) := by ring
        rw [hrw, div_le_div_iff₀ (by norm_num) hBA_pos]
        nlinarith
      calc (n : ℝ) * ε₀ / 3 = (n : ℝ) * (ε₀ / 3) := by ring
        _ ≤ (n : ℝ) * ((k : ℝ) * ((2 + δ)⁻¹ * δ)) :=
            mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
        _ = (k : ℝ) * ((2 + δ)⁻¹ * ((n : ℝ) * δ)) := by ring
    calc ∫⁻ a, Fint (f a) ∂μ₀
        ≤ ∫⁻ _a, ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) ∂μ₀ :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hpt)
      _ = ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) * volume (Set.Icc (0 : ℝ) 1) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) := by
          rw [Real.volume_Icc]; norm_num
  have hYX : Y ⊆ X := hYF_sub.trans inter_subset_left
  refine ⟨G, hG_open, hG_vol, ?_⟩
  calc volume (Set.Icc (0 : ℝ) 1 \ (G - X))
      ≤ volume (Set.Icc (0 : ℝ) 1 \ (G - Y)) :=
        measure_mono (sdiff_subset_sdiff Subset.rfl (Set.sub_subset_sub Subset.rfl hYX))
    _ = ν S := hνS.symm
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * ε₀ / 3))) := hu_le.trans hint_le
    _ < ENNReal.ofReal ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hexp_lt
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hε₀_lt_ε

/-! ### Part (b): Vanishing of $\mu_X$ and $\tilde\mu_X$ on $\mathbb{R} \times \{1\}$ -/

private lemma bushOuterMeasure_Icc_zero_one_prod_singleton_one_eq_zero {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) :
    bushOuterMeasure X (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}) = 0 := by
  have hX_inf : X.Infinite := fun hfin ↦ hX (IsUniformlyLocallyFinite.of_finite hfin)
  obtain ⟨x₀, hx₀⟩ := hX_inf.nonempty
  refine eq_bot_iff.mpr (le_of_forall_gt fun r hr ↦ ?_)
  let ε : ℝ := (min r 1).toReal
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hmin_fin : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
  have hε_pos : 0 < ε := ENNReal.toReal_pos hmin_pos.ne' hmin_fin
  obtain ⟨G, _, hG_vol, hR_vol⟩ :=
    exists_isOpen_lt_and_volume_Icc_sdiff_sub_lt hX (half_pos hε_pos)
  let R : Set ℝ := Set.Icc (0 : ℝ) 1 \ (G - X)
  let H : Set ℝ := G ∪ (x₀ + ·) '' R
  have hcov : Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} ⊆ lineBush X H := by
    rintro ⟨a, b⟩ ⟨haIcc, hb⟩
    rw [mem_singleton_iff] at hb; subst hb
    rw [← mem_horizSlice_iff, horizSlice_lineBush_one]
    by_cases ha : a ∈ G - X
    · exact Set.sub_subset_sub subset_union_left Subset.rfl ha
    · exact ⟨x₀ + a, Or.inr ⟨a, ⟨haIcc, ha⟩, rfl⟩, x₀, hx₀, by ring⟩
  calc bushOuterMeasure X (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})
      ≤ volume H := bushOuterMeasure_le_of_subset_lineBush hcov
    _ ≤ volume G + volume ((x₀ + ·) '' R) := measure_union_le _ _
    _ = volume G + volume R := by rw [image_add_left, measure_preimage_add]
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add hG_vol hR_vol
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le, add_halves]
    _ = min r 1 := ENNReal.ofReal_toReal hmin_fin
    _ ≤ r := min_le_left r 1

/-- If `X ⊆ ℝ` is not uniformly locally finite, then `μ_X(ℝ × {1}) = 0`. -/
theorem bushOuterMeasure_univ_prod_singleton_one_eq_zero {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) :
    bushOuterMeasure X (Set.univ ×ˢ {(1 : ℝ)}) = 0 := by
  have hcov : Set.univ ×ˢ {(1 : ℝ)} ⊆
      ⋃ m : ℤ, (((m : ℝ), (0 : ℝ)) + ·) '' (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}) := by
    rintro ⟨a, b⟩ ⟨_, hb⟩
    rw [mem_singleton_iff] at hb; subst hb
    let m : ℤ := ⌊a⌋
    have hm1 : (m : ℝ) ≤ a := Int.floor_le a
    have hm2 : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
    exact mem_iUnion.mpr ⟨m, (a - m, 1), ⟨⟨by linarith, by linarith⟩, rfl⟩,
      Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
  refine le_antisymm ?_ zero_le
  calc bushOuterMeasure X (Set.univ ×ˢ {(1 : ℝ)})
      ≤ bushOuterMeasure X
          (⋃ m : ℤ, (((m : ℝ), (0 : ℝ)) + ·) '' (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})) :=
        (bushOuterMeasure X).mono hcov
    _ ≤ ∑' m : ℤ, bushOuterMeasure X
          ((((m : ℝ), (0 : ℝ)) + ·) '' (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})) :=
        measure_iUnion_le _
    _ = ∑' _m : ℤ, bushOuterMeasure X (Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}) := by
        congr 1; ext m; exact bushOuterMeasure_add_fst (m : ℝ) X _
    _ = 0 := by
        rw [bushOuterMeasure_Icc_zero_one_prod_singleton_one_eq_zero hX]
        exact tsum_eq_zero_iff.mpr fun _ ↦ rfl

/-- If `X ⊆ ℝ` is not uniformly locally finite, then `μ̃_X(ℝ × {1}) = 0`. -/
theorem tildeBushOuterMeasure_univ_prod_singleton_one_eq_zero {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) :
    tildeBushOuterMeasure X (Set.univ ×ˢ {(1 : ℝ)}) = 0 := by
  rw [tildeBushOuterMeasure_apply, ENNReal.iSup_eq_zero]
  intro K
  rw [ENNReal.iSup_eq_zero]
  rintro ⟨_, hK_fin⟩
  have hXK : ¬ IsUniformlyLocallyFinite (X \ K) :=
    fun h ↦ hX ((isUniformlyLocallyFinite_diff_finite_iff hK_fin).mp h)
  exact bushOuterMeasure_univ_prod_singleton_one_eq_zero hXK

/-- Equivalence between `(a + X) ∩ G` being infinite for every `a ∈ ℝ` and `Gᶜ` containing no
translate `a + (X \ K)` for any finite subset `K ⊆ ℝ`. -/
theorem forall_translate_inter_infinite_iff_forall_finite_not_exists_subset_compl (X G : Set ℝ) :
    (∀ a : ℝ, ((fun x ↦ a + x) '' X ∩ G).Infinite) ↔
      ∀ K : Set ℝ, K.Finite → ¬ ∃ a : ℝ, (fun x ↦ a + x) '' (X \ K) ⊆ Gᶜ := by
  constructor
  · rintro hinf K hK ⟨a, ha⟩
    have hsub : (fun x ↦ a + x) '' X ∩ G ⊆ (fun x ↦ a + x) '' K := by
      rintro _ ⟨⟨x, hxX, rfl⟩, hxG⟩
      by_cases hxK : x ∈ K
      · exact ⟨x, hxK, rfl⟩
      · exact False.elim (ha ⟨x, ⟨hxX, hxK⟩, rfl⟩ hxG)
    exact hinf a ((hK.image _).subset hsub)
  · intro hno a hfin
    let K : Set ℝ := {x ∈ X | a + x ∈ G}
    have hK_im : (fun x ↦ a + x) '' K ⊆ (fun x ↦ a + x) '' X ∩ G := by
      rintro _ ⟨x, ⟨hxX, hxG⟩, rfl⟩
      exact ⟨⟨x, hxX, rfl⟩, hxG⟩
    have hK_fin : K.Finite :=
      (hfin.subset hK_im).of_finite_image (fun _ _ _ _ h ↦ add_left_cancel h)
    refine hno K hK_fin ⟨a, ?_⟩
    rintro _ ⟨x, ⟨hxX, hxK⟩, rfl⟩ hxG
    exact hxK ⟨hxX, hxG⟩

/-- If `X ⊆ ℝ` is not uniformly locally finite, then for every `ε > 0` there exists an open set
`G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` such that `(a + X) ∩ G` is infinite for every `a ∈ ℝ`
(and equivalently `Gᶜ` contains no translate `a + (X \ K)` for any finite `K ⊆ ℝ`). -/
theorem exists_isOpen_forall_translate_inter_infinite {X : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      (∀ a : ℝ, ((fun x ↦ a + x) '' X ∩ G).Infinite) ∧
      (∀ K : Set ℝ, K.Finite → ¬ ∃ a : ℝ, (fun x ↦ a + x) '' (X \ K) ⊆ Gᶜ) := by
  have hX_inf : X.Infinite := fun hfin ↦ hX (IsUniformlyLocallyFinite.of_finite hfin)
  have hsub : Set.univ ×ˢ {(1 : ℝ)} ⊆ simPlane := by
    rintro ⟨_, _⟩ ⟨_, rfl⟩; simp
  have h0 := tildeBushOuterMeasure_univ_prod_singleton_one_eq_zero hX
  obtain ⟨G, hG_open, hG_vol, hG_inf⟩ :=
    (tildeBushOuterMeasure_eq_zero_iff hX_inf hsub).mp h0 ε hε
  have hall : ∀ a : ℝ, ((fun x ↦ a + x) '' X ∩ G).Infinite := fun a ↦ by
    simpa only [one_mul] using hG_inf (a, 1) ⟨trivial, rfl⟩
  exact ⟨G, hG_open, hG_vol, hall,
    (forall_translate_inter_infinite_iff_forall_finite_not_exists_subset_compl X G).mp hall⟩

/-! ### Complete translation universality dichotomy and concrete benchmarks -/

/-- Complete translation universality dichotomy with respect to complements of sufficiently small
measure: if `X` is uniformly locally finite, there exists `ε > 0` such that every measurable
`G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` admits infinitely-much measure of avoiding shifts
`a + X ⊆ Gᶜ`; if `X` is not uniformly locally finite, for every `ε > 0` there exists an open
`G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` meeting every translate `a + X` infinitely often. -/
theorem dichotomy_translationUniversality (X : Set ℝ) :
    (IsUniformlyLocallyFinite X →
      ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, MeasurableSet G → volume G < ENNReal.ofReal ε →
        volume {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ} = ⊤) ∧
    (¬ IsUniformlyLocallyFinite X →
      ∀ {ε : ℝ}, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        (∀ a : ℝ, ((fun x ↦ a + x) '' X ∩ G).Infinite) ∧
        (∀ K : Set ℝ, K.Finite → ¬ ∃ a : ℝ, (fun x ↦ a + x) '' (X \ K) ⊆ Gᶜ)) :=
  ⟨exists_pos_forall_measurableSet_volume_translations_eq_top,
   fun hX _ hε ↦ exists_isOpen_forall_translate_inter_infinite hX hε⟩

/-- Exact characterization of universality modulo translations with respect to sets whose
complement has sufficiently small Lebesgue measure: `IsUniformlyLocallyFinite X` holds if and only
if there exists `ε > 0` such that every measurable `G ⊆ ℝ` with `volume G < ENNReal.ofReal ε`
satisfies `a + X ⊆ Gᶜ` for some `a ∈ ℝ`. -/
theorem isUniformlyLocallyFinite_iff_exists_pos_forall_translations {X : Set ℝ} :
    IsUniformlyLocallyFinite X ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ G : Set ℝ, MeasurableSet G → volume G < ENNReal.ofReal ε →
        ∃ a : ℝ, (fun x ↦ a + x) '' X ⊆ Gᶜ := by
  constructor
  · intro hX
    obtain ⟨ε, hε, htop⟩ := exists_pos_forall_measurableSet_volume_translations_eq_top hX
    refine ⟨ε, hε, fun G hG_meas hG_vol ↦ ?_⟩
    have hne : volume {a : ℝ | (fun x ↦ a + x) '' X ⊆ Gᶜ} ≠ 0 := by
      rw [htop G hG_meas hG_vol]; exact ENNReal.top_ne_zero
    exact nonempty_of_measure_ne_zero hne
  · rintro ⟨ε, hε, hex⟩
    by_contra hnot
    obtain ⟨G, hG_open, hG_vol, _, hno⟩ := exists_isOpen_forall_translate_inter_infinite hnot hε
    obtain ⟨a, ha⟩ := hex G hG_open.measurableSet hG_vol
    exact hno ∅ Set.finite_empty ⟨a, by simpa using ha⟩

/-- The set of natural numbers `Set.range (fun n : ℕ ↦ (n : ℝ))` is uniformly locally finite (with
at most `2` points in any unit interval `[u, u + 1]`), and hence universal modulo translations with
respect to sets of sufficiently small complement. -/
theorem isUniformlyLocallyFinite_natRange :
    IsUniformlyLocallyFinite (Set.range (fun n : ℕ ↦ (n : ℝ))) := by
  rw [isUniformlyLocallyFinite_iff]
  refine ⟨2, fun u ↦ ?_⟩
  let k : ℕ := ⌈max u 0⌉₊
  let F : Finset ℝ := {(k : ℝ), ((k + 1 : ℕ) : ℝ)}
  have hsub : Set.range (fun n : ℕ ↦ (n : ℝ)) ∩ Set.Icc u (u + 1) ⊆ (F : Set ℝ) := by
    rintro _ ⟨⟨n, rfl⟩, hu_le, hle_u1⟩
    have hk_le : k ≤ n := Nat.ceil_le.mpr (max_le hu_le (Nat.cast_nonneg n))
    have hn_le : n ≤ k + 1 := by
      have hreal : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [le_max_left u 0, Nat.le_ceil (max u 0)]
      exact Nat.cast_le.mp hreal
    have hcases : n = k ∨ n = k + 1 := by omega
    rcases hcases with rfl | rfl
    · simp [F]
    · simp [F]
  refine ⟨F.finite_toSet.subset hsub, ?_⟩
  calc (Set.range (fun n : ℕ ↦ (n : ℝ)) ∩ Set.Icc u (u + 1)).ncard
      ≤ (F : Set ℝ).ncard := Set.ncard_le_ncard hsub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ 2 := Finset.card_le_two

/-! ### Countable-scales extension ($B = \mathbb{R} \times C$) -/

/-- If `X ⊆ ℝ` is not uniformly locally finite and `C ⊆ ℝ \ {0}` is countable, then
`μ̃_X(ℝ × C) = 0`. -/
theorem tildeBushOuterMeasure_univ_prod_eq_zero_of_countable {X C : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) (hC_sub : (0 : ℝ) ∉ C) (hC_count : C.Countable) :
    tildeBushOuterMeasure X (Set.univ ×ˢ C) = 0 := by
  have : Countable ↑C := hC_count.to_subtype
  have hcov : (Set.univ : Set ℝ) ×ˢ C ⊆ ⋃ b : ↑C, (Set.univ : Set ℝ) ×ˢ {(b : ℝ)} := by
    rintro ⟨a, b⟩ ⟨_, hbC⟩
    exact mem_iUnion.mpr ⟨⟨b, hbC⟩, trivial, rfl⟩
  have hsingle : ∀ b : ↑C, tildeBushOuterMeasure X ((Set.univ : Set ℝ) ×ˢ {(b : ℝ)}) = 0 := by
    rintro ⟨b, hbC⟩
    have hb0 : b ≠ 0 := fun h ↦ hC_sub (h ▸ hbC)
    have him : (fun p : ℝ × ℝ ↦ ((0 : ℝ), (0 : ℝ)) + b • p) '' (Set.univ ×ˢ {(1 : ℝ)}) =
        (Set.univ : Set ℝ) ×ˢ {b} := by
      ext ⟨a, y⟩
      simp only [mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.exists,
        Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, zero_add, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, _, rfl, rfl, rfl⟩; simp
      · intro hy
        exact ⟨b⁻¹ * a, 1, rfl, mul_inv_cancel_left₀ hb0 a, (mul_one b).trans hy.symm⟩
    rw [← him, tildeBushOuterMeasure_add_smul hb0,
      tildeBushOuterMeasure_univ_prod_singleton_one_eq_zero hX, mul_zero]
  refine le_antisymm ?_ zero_le
  calc tildeBushOuterMeasure X ((Set.univ : Set ℝ) ×ˢ C)
      ≤ tildeBushOuterMeasure X (⋃ b : ↑C, (Set.univ : Set ℝ) ×ˢ {(b : ℝ)}) :=
        (tildeBushOuterMeasure X).mono hcov
    _ ≤ ∑' b : ↑C, tildeBushOuterMeasure X ((Set.univ : Set ℝ) ×ˢ {(b : ℝ)}) :=
        measure_iUnion_le _
    _ = 0 := tsum_eq_zero_iff.mpr hsingle

/-- Countable-scales extension of translation non-universality: if `X ⊆ ℝ` is not uniformly locally
finite and `C ⊆ ℝ` is a countable set with `0 ∉ C`, then for every `ε > 0` there exists an open set
`G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` such that `(a + b * X) ∩ G` is infinite for every
`a ∈ ℝ` and every `b ∈ C`. -/
theorem exists_isOpen_forall_countable_scales_inter_infinite {X C : Set ℝ}
    (hX : ¬ IsUniformlyLocallyFinite X) (hC_sub : (0 : ℝ) ∉ C) (hC_count : C.Countable)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      ∀ a : ℝ, ∀ b ∈ C, ((fun x ↦ a + b * x) '' X ∩ G).Infinite := by
  have hX_inf : X.Infinite := fun hfin ↦ hX (IsUniformlyLocallyFinite.of_finite hfin)
  have hBC_sub : (Set.univ : Set ℝ) ×ˢ C ⊆ simPlane := fun p hp ↦
    mem_simPlane_iff.mpr fun h0 ↦ hC_sub (h0 ▸ hp.2)
  have h0 := tildeBushOuterMeasure_univ_prod_eq_zero_of_countable hX hC_sub hC_count
  obtain ⟨G, hG_open, hG_vol, hG_inf⟩ :=
    (tildeBushOuterMeasure_eq_zero_iff hX_inf hBC_sub).mp h0 ε hε
  exact ⟨G, hG_open, hG_vol, fun a b hb ↦ hG_inf (a, b) ⟨trivial, hb⟩⟩

end Papers.arxiv_1512_05607

end
