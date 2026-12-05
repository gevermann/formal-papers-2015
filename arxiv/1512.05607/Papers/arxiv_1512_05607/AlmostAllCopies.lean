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

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1512_05607.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Avoiding Almost All Similar Copies: Covering Lemmas (Section 3, Part I)

This module formalizes the definitions and covering-lemma infrastructure of Section 3 (Avoiding
almost all similar copies) of Miroslav Chlebík, *On the Erdős similarity problem*
(`arXiv:1512.05607v1`), under standard Lean axioms.

It introduces strong universality modulo similarities with respect to sets of finite Lebesgue
measure complement (`IsStronglyUniversalFiniteCompl`), linearly bounded locally finite subsets of
$\mathbb{R}$ (`IsLinearlyBoundedLocallyFinite`), probabilistic box-averaging bounds for horizontal
translates, infinite covering from divergent normalized slice-measure series, and the interval and
window construction for sets that fail to be linearly bounded locally finite. These feed into
`Papers.arxiv_1512_05607.AlmostAllCopiesDichotomy` and
`Papers.arxiv_1512_05607.AlmostAllCopiesPartA` for Proposition 11, Theorems 12–13, and the
Section 3 Dichotomy Theorem.

## Main declarations

* `Papers.arxiv_1512_05607.IsStronglyUniversalFiniteCompl`,
  `Papers.arxiv_1512_05607.IsStronglyUniversalFiniteCompl.isUniversalFiniteCompl`,
  `Papers.arxiv_1512_05607.not_isStronglyUniversalFiniteCompl_iff`: strong universality modulo
  similarities with respect to sets of finite-measure complement and its open-set null-avoidance
  negation criterion.
* `Papers.arxiv_1512_05607.IsLinearlyBoundedLocallyFinite`,
  `Papers.arxiv_1512_05607.isLinearlyBoundedLocallyFinite_iff_forall_ge_one`,
  `Papers.arxiv_1512_05607.isLinearlyBoundedLocallyFinite_iff_iSup_encard_lt_top`,
  `Papers.arxiv_1512_05607.IsLinearlyBoundedLocallyFinite.countable`,
  `Papers.arxiv_1512_05607.exists_finset_subset_Icc_card_eq_of_not_linearlyBounded`: linearly
  bounded locally finite sets, continuous-threshold and extended-cardinality supremum
  characterizations, countability, and dense finite-subset extraction.
* `Papers.arxiv_1512_05607.exists_mem_box_measure_compl_biUnion_le`: probabilistic box-averaging
  bound for horizontal translates of Borel planar sets with respect to a locally finite measure.
* `Papers.arxiv_1512_05607.exists_shifts_ae_infinite_mem_add_fst`,
  `Papers.arxiv_1512_05607.exists_shifts_forall_measure_compl_iUnion_ge_eq_zero`: infinite
  horizontal-translate covering from divergent normalized slice-measure series.
* `Papers.arxiv_1512_05607.exists_intervals_tsum_le_one_and_tsum_horizSlice_lineBush_eq_top`:
  interval and window construction for sets that are not linearly bounded locally finite.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 3, lines 461–477 and Lemmas 8–10,
lines 523–646):
* Definitions & characterizations (lines 464–477): `IsStronglyUniversalFiniteCompl`,
  `not_isStronglyUniversalFiniteCompl_iff`, `IsLinearlyBoundedLocallyFinite`,
  `isLinearlyBoundedLocallyFinite_iff_forall_ge_one`,
  `isLinearlyBoundedLocallyFinite_iff_iSup_encard_lt_top`.
* `\label{eight}` (Lemma 8, lines 523–552): `exists_mem_box_measure_compl_biUnion_le`.
* `\label{nine}` (Lemma 9, lines 555–597): `exists_shifts_ae_infinite_mem_add_fst`,
  `exists_shifts_forall_measure_compl_iUnion_ge_eq_zero`.
* `\label{ten}` (Lemma 10, lines 600–646):
  `exists_intervals_tsum_le_one_and_tsum_horizSlice_lineBush_eq_top`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1512_05607

/-! ### Strong universality and linearly bounded locally finite sets -/

/-- A subset `X ⊆ ℝ` is *strongly universal modulo similarities with respect to sets whose
complement has finite Lebesgue measure* if whenever `G ⊆ ℝ` has `volume G < ⊤`, the set of
similarity parameters `(a, b) ∈ simPlane` mapping `X` into `Gᶜ` has positive planar Lebesgue
measure. -/
def IsStronglyUniversalFiniteCompl (X : Set ℝ) : Prop :=
  ∀ G : Set ℝ, volume G < ⊤ →
    0 < volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ}

theorem isStronglyUniversalFiniteCompl_def (X : Set ℝ) :
    IsStronglyUniversalFiniteCompl X =
      (∀ G : Set ℝ, volume G < ⊤ →
        0 < volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ}) := by rfl

@[simp, grind =]
theorem isStronglyUniversalFiniteCompl_iff {X : Set ℝ} :
    IsStronglyUniversalFiniteCompl X ↔
      ∀ G : Set ℝ, volume G < ⊤ →
        0 < volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} := by rfl

private lemma setOf_subset_compl_eq_sdiff_lineBush (S : Set (ℝ × ℝ)) (X G : Set ℝ) :
    {p : ℝ × ℝ | p ∈ S ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} = S \ lineBush X G := by
  ext p
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_lineBush_iff, not_nonempty_iff_eq_empty,
    ← disjoint_iff_inter_eq_empty]
  rw [subset_compl_iff_disjoint_right, disjoint_comm]

/-- Subset monotonicity of `IsStronglyUniversalFiniteCompl`. -/
theorem IsStronglyUniversalFiniteCompl.mono {X Y : Set ℝ}
    (hX : IsStronglyUniversalFiniteCompl X) (hYX : Y ⊆ X) :
    IsStronglyUniversalFiniteCompl Y := by
  intro G hG
  refine (hX G hG).trans_le (measure_mono fun p hp ↦ ⟨hp.1, (image_mono hYX).trans hp.2⟩)

/-- Strong universality with respect to finite-complement sets implies universality with respect to
finite-complement sets. -/
theorem IsStronglyUniversalFiniteCompl.isUniversalFiniteCompl {X : Set ℝ}
    (hX : IsStronglyUniversalFiniteCompl X) : IsUniversalFiniteCompl X := by
  rw [isUniversalFiniteCompl_iff]
  intro C _ hCfin
  have hpos := hX Cᶜ hCfin
  obtain ⟨⟨a, b⟩, hp_sim, hp_sub⟩ := nonempty_of_measure_ne_zero hpos.ne'
  rw [compl_compl] at hp_sub
  exact containsSimilarCopy_iff_exists_add_mul.mpr ⟨a, b, mem_simPlane_iff.mp hp_sim, hp_sub⟩

private lemma volume_prod_smul_eq_zero {r : ℝ} (hr : r ≠ 0) {S : Set (ℝ × ℝ)}
    (hS : volume S = 0) : volume ((fun q : ℝ × ℝ ↦ (r * q.1, r * q.2)) '' S) = 0 := by
  let T : Set (ℝ × ℝ) := toMeasurable volume S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume S
  have hT_null : (volume.prod volume : Measure (ℝ × ℝ)) T = 0 := by
    rw [← Measure.volume_eq_prod ℝ ℝ, measure_toMeasurable]; exact hS
  have hST : S ⊆ T := subset_toMeasurable volume S
  have him_eq : (fun q : ℝ × ℝ ↦ (r * q.1, r * q.2)) '' T =
      (fun q : ℝ × ℝ ↦ (r⁻¹ * q.1, r⁻¹ * q.2)) ⁻¹' T := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_preimage, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      simpa [inv_mul_cancel_left₀ hr] using hxy
    · intro hxy
      exact ⟨r⁻¹ * a, r⁻¹ * b, hxy, mul_inv_cancel_left₀ hr a, mul_inv_cancel_left₀ hr b⟩
  have hT_im_meas : MeasurableSet ((fun q : ℝ × ℝ ↦ (r⁻¹ * q.1, r⁻¹ * q.2)) ⁻¹' T) :=
    hT_meas.preimage (Continuous.measurable (by fun_prop))
  have hT0 : ∀ᵐ a : ℝ ∂volume, volume (Prod.mk a ⁻¹' T) = 0 := by
    rw [Measure.prod_apply hT_meas, lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hT_meas)] at hT_null
    exact hT_null
  have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ r⁻¹ * a) volume volume := by
    simpa [smul_eq_mul] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr))
  have hT0' : ∀ᵐ a : ℝ ∂volume, volume (Prod.mk (r⁻¹ * a) ⁻¹' T) = 0 := hqmp.ae hT0
  have hslice0 : ∀ᵐ a : ℝ ∂volume,
      volume (Prod.mk a ⁻¹' ((fun q : ℝ × ℝ ↦ (r⁻¹ * q.1, r⁻¹ * q.2)) ⁻¹' T)) = 0 := by
    refine hT0'.mono fun a ha ↦ ?_
    have hpre_eq : Prod.mk a ⁻¹' ((fun q : ℝ × ℝ ↦ (r⁻¹ * q.1, r⁻¹ * q.2)) ⁻¹' T) =
        (fun b : ℝ ↦ r⁻¹ * b) ⁻¹' (Prod.mk (r⁻¹ * a) ⁻¹' T) := by
      ext b; rfl
    rw [hpre_eq]
    exact hqmp.preimage_null ha
  have hT_im_null : volume ((fun q : ℝ × ℝ ↦ (r * q.1, r * q.2)) '' T) = 0 := by
    rw [him_eq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hT_im_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_im_meas)]
    exact hslice0
  exact measure_mono_null (image_mono hST) hT_im_null

/-- Characterization of non-strong-universality via open sets of arbitrarily small measure whose
complements avoid almost all similar copies of `X`. -/
theorem not_isStronglyUniversalFiniteCompl_iff {X : Set ℝ} :
    ¬ IsStronglyUniversalFiniteCompl X ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Gᶜ} = 0 := by
  constructor
  · intro hnot ε hε
    rw [isStronglyUniversalFiniteCompl_iff] at hnot
    push Not at hnot
    obtain ⟨G₀, hG₀_fin, hG₀_zero⟩ := hnot
    replace hG₀_zero :
        volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ G₀ᶜ} = 0 :=
      nonpos_iff_eq_zero.mp hG₀_zero
    obtain ⟨U, hG₀U, hU_open, hU_lt⟩ := G₀.exists_isOpen_lt_add hG₀_fin.ne one_ne_zero
    have hU_fin : volume U < ⊤ := hU_lt.trans_le le_top
    have hU_zero :
        volume {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ Uᶜ} = 0 := by
      refine measure_mono_null ?_ hG₀_zero
      rintro p ⟨hp1, hp2⟩
      exact ⟨hp1, hp2.trans (compl_subset_compl.mpr hG₀U)⟩
    let M : ℝ := (volume U).toReal + 1
    have hM_pos : 0 < M := by have := @ENNReal.toReal_nonneg (volume U); linarith
    let δ : ℝ := ε / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ • U, (Homeomorph.mulLeft₀ δ hδ_pos.ne').isOpenMap U hU_open, ?_, ?_⟩
    · rw [Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos hδ_pos,
        ← ENNReal.ofReal_toReal hU_fin.ne, ← ENNReal.ofReal_mul hδ_pos.le]
      refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
      have hle : δ * (volume U).toReal ≤ δ * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ_pos.le
      have heq : δ * M = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
      linarith
    · have hsub : {p : ℝ × ℝ | p ∈ simPlane ∧ (fun x ↦ p.1 + p.2 * x) '' X ⊆ (δ • U)ᶜ} ⊆
          (fun q : ℝ × ℝ ↦ (δ * q.1, δ * q.2)) ''
            {q : ℝ × ℝ | q ∈ simPlane ∧ (fun x ↦ q.1 + q.2 * x) '' X ⊆ Uᶜ} := by
        rintro ⟨a, b⟩ ⟨hb, hsubU⟩
        rw [mem_simPlane_iff] at hb
        refine ⟨(δ⁻¹ * a, δ⁻¹ * b), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_simPlane_iff]; exact mul_ne_zero (inv_ne_zero hδ_pos.ne') hb
        · rintro _ ⟨x, hxX, rfl⟩ hxU
          have hmem : a + b * x ∈ δ • U := by
            refine ⟨δ⁻¹ * a + δ⁻¹ * b * x, hxU, ?_⟩
            dsimp; field_simp [hδ_pos.ne']
          exact hsubU ⟨x, hxX, rfl⟩ hmem
        · exact Prod.ext (mul_inv_cancel_left₀ hδ_pos.ne' a) (mul_inv_cancel_left₀ hδ_pos.ne' b)
      exact measure_mono_null hsub (volume_prod_smul_eq_zero hδ_pos.ne' hU_zero)
  · intro h hall
    obtain ⟨G, _, hG_vol, hG_zero⟩ := h 1 zero_lt_one
    exact (hall G (hG_vol.trans_le le_top)).ne' hG_zero

/-- A subset `X ⊆ ℝ` is *linearly bounded locally finite* if there exists `M ≥ 0` such that for
every integer `n ≥ 1`, `X ∩ [-n, n]` is finite and has cardinality at most `M * n`. -/
def IsLinearlyBoundedLocallyFinite (X : Set ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
    (X ∩ Set.Icc (-(n : ℝ)) n).Finite ∧ ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤ M * n

theorem isLinearlyBoundedLocallyFinite_def (X : Set ℝ) :
    IsLinearlyBoundedLocallyFinite X =
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
        (X ∩ Set.Icc (-(n : ℝ)) n).Finite ∧ ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤ M * n) := by
  rfl

@[simp, grind =]
theorem isLinearlyBoundedLocallyFinite_iff {X : Set ℝ} :
    IsLinearlyBoundedLocallyFinite X ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
        (X ∩ Set.Icc (-(n : ℝ)) n).Finite ∧ ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤ M * n := by
  rfl

/-- Subset monotonicity of `IsLinearlyBoundedLocallyFinite`. -/
theorem IsLinearlyBoundedLocallyFinite.mono {X Y : Set ℝ}
    (hX : IsLinearlyBoundedLocallyFinite X) (hYX : Y ⊆ X) :
    IsLinearlyBoundedLocallyFinite Y := by
  obtain ⟨M, hM0, hM⟩ := hX
  refine ⟨M, hM0, fun n hn ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hM n hn
  have hsub : Y ∩ Set.Icc (-(n : ℝ)) n ⊆ X ∩ Set.Icc (-(n : ℝ)) n := inter_subset_inter_left _ hYX
  refine ⟨hfin.subset hsub, ?_⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans hcard

/-- Every finite subset of `ℝ` is linearly bounded locally finite. -/
theorem IsLinearlyBoundedLocallyFinite.of_finite {X : Set ℝ} (hX : X.Finite) :
    IsLinearlyBoundedLocallyFinite X := by
  refine ⟨(X.ncard : ℝ), Nat.cast_nonneg _, fun n hn ↦ ⟨hX.inter_of_left _, ?_⟩⟩
  have hle : ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤ X.ncard :=
    Nat.cast_le.mpr (Set.ncard_le_ncard inter_subset_left hX)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact hle.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hn1)

/-- Adding a finite set preserves `IsLinearlyBoundedLocallyFinite`. -/
theorem IsLinearlyBoundedLocallyFinite.union_finite {X K : Set ℝ}
    (hX : IsLinearlyBoundedLocallyFinite X) (hK : K.Finite) :
    IsLinearlyBoundedLocallyFinite (X ∪ K) := by
  obtain ⟨M, hM0, hM⟩ := hX
  refine ⟨M + K.ncard, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hM n hn
  have heq : (X ∪ K) ∩ Set.Icc (-(n : ℝ)) n =
      (X ∩ Set.Icc (-(n : ℝ)) n) ∪ (K ∩ Set.Icc (-(n : ℝ)) n) := Set.union_inter_distrib_right X K _
  have hKfin : (K ∩ Set.Icc (-(n : ℝ)) n).Finite := hK.inter_of_left _
  rw [heq]
  refine ⟨hfin.union hKfin, ?_⟩
  have hncard : ((X ∩ Set.Icc (-(n : ℝ)) n) ∪ (K ∩ Set.Icc (-(n : ℝ)) n)).ncard ≤
      (X ∩ Set.Icc (-(n : ℝ)) n).ncard + K.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_le_ncard inter_subset_left hK) _)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  calc (((X ∩ Set.Icc (-(n : ℝ)) n) ∪ (K ∩ Set.Icc (-(n : ℝ)) n)).ncard : ℝ)
      ≤ (X ∩ Set.Icc (-(n : ℝ)) n).ncard + K.ncard := by exact_mod_cast hncard
    _ ≤ M * n + K.ncard * n :=
        add_le_add hcard (le_mul_of_one_le_right (Nat.cast_nonneg _) hn1)
    _ = (M + K.ncard) * n := by ring

/-- Removing a finite subset preserves failure of `IsLinearlyBoundedLocallyFinite`. -/
theorem not_isLinearlyBoundedLocallyFinite_sdiff_of_finite {X K : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) (hK : K.Finite) :
    ¬ IsLinearlyBoundedLocallyFinite (X \ K) :=
  fun h ↦ hX ((h.union_finite hK).mono (Set.subset_sdiff_union (s := X) (t := K)))

/-- Every linearly bounded locally finite set is countable. -/
theorem IsLinearlyBoundedLocallyFinite.countable {X : Set ℝ}
    (hX : IsLinearlyBoundedLocallyFinite X) : X.Countable := by
  obtain ⟨_, _, hM⟩ := hX
  have hunion : X = ⋃ n : ℕ, (X ∩ Set.Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have habs : |x| ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨n, hx, abs_le.mp habs⟩
  rw [hunion]
  exact countable_iUnion fun n ↦ (hM (n + 1) (Nat.succ_pos n)).1.countable

/-- Continuous-radius characterization of linearly bounded locally finite sets over all `u ≥ 1`. -/
theorem isLinearlyBoundedLocallyFinite_iff_forall_ge_one {X : Set ℝ} :
    IsLinearlyBoundedLocallyFinite X ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 1 ≤ u →
        (X ∩ Set.Icc (-u) u).Finite ∧ ((X ∩ Set.Icc (-u) u).ncard : ℝ) ≤ M * u := by
  constructor
  · rintro ⟨M, hM0, hM⟩
    refine ⟨2 * M, by positivity, fun u hu ↦ ?_⟩
    let n : ℕ := ⌈u⌉₊
    have hun : u ≤ n := Nat.le_ceil u
    have hn1 : 1 ≤ n := Nat.ceil_pos.mpr (zero_lt_one.trans_le hu)
    have hlt : (n : ℝ) ≤ 2 * u := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans hu)
      dsimp [n]; linarith
    obtain ⟨hfin, hcard⟩ := hM n hn1
    have hsub : X ∩ Set.Icc (-u) u ⊆ X ∩ Set.Icc (-(n : ℝ)) n :=
      inter_subset_inter_right X (Icc_subset_Icc (neg_le_neg hun) hun)
    refine ⟨hfin.subset hsub, ?_⟩
    calc ((X ∩ Set.Icc (-u) u).ncard : ℝ)
        ≤ (X ∩ Set.Icc (-(n : ℝ)) n).ncard := Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
      _ ≤ M * n := hcard
      _ ≤ M * (2 * u) := mul_le_mul_of_nonneg_left hlt hM0
      _ = 2 * M * u := by ring
  · rintro ⟨M, hM0, hM⟩
    exact ⟨M, hM0, fun n hn ↦ hM n (Nat.one_le_cast.mpr hn)⟩

/-- Extended-cardinality supremum characterization of linearly bounded locally finite sets:
`sup_{n ≥ 1} encard(X ∩ [-n, n]) / n < ⊤`. -/
theorem isLinearlyBoundedLocallyFinite_iff_iSup_encard_lt_top {X : Set ℝ} :
    IsLinearlyBoundedLocallyFinite X ↔
      (⨆ n : {n : ℕ // 1 ≤ n},
        ((X ∩ Set.Icc (-(n.1 : ℝ)) n.1).encard : ℝ≥0∞) / (n.1 : ℝ≥0∞)) < ⊤ := by
  constructor
  · rintro ⟨M, hM0, hM⟩
    refine (iSup_le fun ⟨n, hn⟩ ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    obtain ⟨hfin, hcard⟩ := hM n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.div_le_iff_le_mul (Or.inl hn0)
      (Or.inl hntop)]
    calc ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ≥0∞)
        = ENNReal.ofReal ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (M * n) := ENNReal.ofReal_le_ofReal hcard
      _ = ENNReal.ofReal M * n := by rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_natCast]
  · intro hlt
    set S : ℝ≥0∞ := ⨆ n : {n : ℕ // 1 ≤ n},
      ((X ∩ Set.Icc (-(n.1 : ℝ)) n.1).encard : ℝ≥0∞) / (n.1 : ℝ≥0∞)
    refine ⟨S.toReal, ENNReal.toReal_nonneg, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hle_S : ((X ∩ Set.Icc (-(n : ℝ)) n).encard : ℝ≥0∞) / (n : ℝ≥0∞) ≤ S :=
      le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦
        ((X ∩ Set.Icc (-(m.1 : ℝ)) m.1).encard : ℝ≥0∞) / (m.1 : ℝ≥0∞)) ⟨n, hn⟩
    have hmul : ((X ∩ Set.Icc (-(n : ℝ)) n).encard : ℝ≥0∞) ≤ S * n :=
      (ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hntop)).mp hle_S
    have hencard_lt : (X ∩ Set.Icc (-(n : ℝ)) n).encard < ⊤ := by
      rw [← ENat.toENNReal_lt_top]
      exact hmul.trans_lt (ENNReal.mul_lt_top hlt (ENNReal.natCast_lt_top n))
    have hfin : (X ∩ Set.Icc (-(n : ℝ)) n).Finite := Set.encard_lt_top_iff.mp hencard_lt
    refine ⟨hfin, ?_⟩
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_toReal hlt.ne,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmul
    have hmul' : ENNReal.ofReal ((X ∩ Set.Icc (-(n : ℝ)) n).ncard : ℝ) ≤
        ENNReal.ofReal (S.toReal * n) := by simpa only [ENNReal.ofReal_natCast] using hmul
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul'

/-- If `X` is not linearly bounded locally finite, then for every `C : ℕ` there exist `n ≥ 1` and a
finite subset `Z ⊆ X ∩ [-n, n]` of exact cardinality `C * n`. -/
theorem exists_finset_subset_Icc_card_eq_of_not_linearlyBounded {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) (C : ℕ) :
    ∃ (n : ℕ) (Z : Finset ℝ), 1 ≤ n ∧ (Z : Set ℝ) ⊆ X ∩ Set.Icc (-(n : ℝ)) n ∧
      Z.card = C * n := by
  by_cases hfin_all : ∀ n : ℕ, 1 ≤ n → (X ∩ Set.Icc (-(n : ℝ)) n).Finite
  · have hex : ∃ n : ℕ, 1 ≤ n ∧ C * n < (X ∩ Set.Icc (-(n : ℝ)) n).ncard := by
      by_contra hno
      push Not at hno
      exact hX ⟨C, Nat.cast_nonneg C, fun n hn ↦
        ⟨hfin_all n hn, by exact_mod_cast hno n hn⟩⟩
    obtain ⟨n, hn, hgt⟩ := hex
    have hfin := hfin_all n hn
    have hcard_le : C * n ≤ hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hgt.le
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hcard_le
    refine ⟨n, Z, hn, ?_, hZcard⟩
    exact (Finset.coe_subset.mpr hZsub).trans (by simp)
  · push Not at hfin_all
    obtain ⟨n, hn, hinf⟩ := hfin_all
    obtain ⟨Z, hZsub, hZcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C * n)
    exact ⟨n, Z, hn, hZsub, hZcard⟩

/-! ### Probabilistic box averaging for horizontal translates -/

private lemma exists_mem_strictBox_measure_compl_iUnion_le {ι : Type*} [Fintype ι]
    (E : ι → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i)) (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ν] (A B : ι → ℝ) (hAB : ∀ i, A i < B i) :
    ∃ u : ι → ℝ, (∀ i, u i ∈ Set.Icc (A i) (B i)) ∧
      ν ((⋃ i, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) ≤
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (- ∑ i : ι,
          (B i - A i)⁻¹ *
            (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal)) ∂ν := by
  let μ : ι → Measure ℝ := fun i ↦
    (ENNReal.ofReal (B i - A i))⁻¹ • volume.restrict (Set.Icc (A i) (B i))
  have hlen_pos : ∀ i, 0 < B i - A i := fun i ↦ sub_pos.mpr (hAB i)
  have hlen_ne0 : ∀ i, ENNReal.ofReal (B i - A i) ≠ 0 :=
    fun i ↦ (ENNReal.ofReal_pos.mpr (hlen_pos i)).ne'
  have hprob_i : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by
      simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (hlen_ne0 i) ENNReal.ofReal_ne_top⟩
  let P : Measure (ι → ℝ) := Measure.pi μ
  have hprob_P : IsProbabilityMeasure P := inferInstance
  let U : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Icc (A i) (B i)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hPU : P U = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [μ, smul_apply, Measure.restrict_apply measurableSet_Icc, inter_self,
      Real.volume_Icc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hlen_ne0 i) ENNReal.ofReal_ne_top
  let S : Set ((ι → ℝ) × (ℝ × ℝ)) := {up | ∀ i : ι, (up.2.1 - up.1 i, up.2.2) ∉ E i}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : ι, (fun up : (ι → ℝ) × (ℝ × ℝ) ↦ (up.2.1 - up.1 i, up.2.2)) ⁻¹' (E i)ᶜ :=
      by ext up; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (hE i).compl.preimage (Continuous.measurable (by fun_prop))
  have hbad_eq : ∀ u : ι → ℝ,
      ((⋃ i, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ : Set (ℝ × ℝ)) = {p | (u, p) ∈ S} := fun u ↦ by
    ext ⟨a, b⟩
    simp only [mem_compl_iff, mem_iUnion, mem_image, Prod.exists, Prod.mk_add_mk, zero_add,
      Prod.mk.injEq, not_exists, not_and, mem_ofPred_eq, S]
    constructor
    · intro h i hmem
      exact h i (a - u i) b hmem (by ring) rfl
    · rintro h i x y hxy rfl rfl
      have hx : u i + x - u i = x := by ring
      exact h i (hx.symm ▸ hxy)
  let f : (ι → ℝ) → ℝ≥0∞ := fun u ↦ ν {p | (u, p) ∈ S}
  have hf_meas : Measurable f := measurable_measure_prodMk_left hS_meas
  have hswap : ∫⁻ u, f u ∂P = ∫⁻ p, P {u | (u, p) ∈ S} ∂ν := by
    have hf_ind : ∀ u, f u = ∫⁻ p, S.indicator 1 (u, p) ∂ν := fun u ↦ by
      have hind : (fun p ↦ S.indicator (1 : ((ι → ℝ) × (ℝ × ℝ)) → ℝ≥0∞) (u, p)) =
          {p | (u, p) ∈ S}.indicator 1 := by
        ext p; by_cases hp : (u, p) ∈ S <;> simp [hp]
      have hmeas_u : MeasurableSet {p : ℝ × ℝ | (u, p) ∈ S} :=
        hS_meas.preimage (Continuous.measurable (by fun_prop))
      rw [hind, lintegral_indicator hmeas_u]; simp [f]
    have hg_ind : ∀ p, P {u | (u, p) ∈ S} = ∫⁻ u, S.indicator 1 (u, p) ∂P := fun p ↦ by
      have hind : (fun u ↦ S.indicator (1 : ((ι → ℝ) × (ℝ × ℝ)) → ℝ≥0∞) (u, p)) =
          {u | (u, p) ∈ S}.indicator 1 := by
        ext u; by_cases hu : (u, p) ∈ S <;> simp [hu]
      have hmeas_p : MeasurableSet {u : ι → ℝ | (u, p) ∈ S} :=
        hS_meas.preimage (Continuous.measurable (by fun_prop))
      rw [hind, lintegral_indicator hmeas_p]; simp
    simp_rw [hf_ind, hg_ind]
    exact lintegral_lintegral_swap (measurable_one.indicator hS_meas).aemeasurable
  have hslice_le : ∀ p : ℝ × ℝ, P {u | (u, p) ∈ S} ≤
      ENNReal.ofReal (Real.exp (- ∑ i : ι,
        (B i - A i)⁻¹ *
          (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal)) := by
    intro ⟨a, b⟩
    have hpi_eq : {u : ι → ℝ | (u, (a, b)) ∈ S} =
        Set.univ.pi (fun i ↦ {t : ℝ | (a - t, b) ∉ E i}) := by ext u; simp [S]
    rw [hpi_eq, Measure.pi_pi]
    let c : ι → ℝ := fun i ↦
      (B i - A i)⁻¹ * (volume (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i))).toReal
    have hfactor : ∀ i : ι, μ i {t : ℝ | (a - t, b) ∉ E i} ≤
        ENNReal.ofReal (Real.exp (- c i)) := fun i ↦ by
      let Ti : Set ℝ := {t : ℝ | (a - t, b) ∉ E i}
      have hTi_meas : MeasurableSet Ti :=
        (hE i).compl.preimage (Continuous.measurable (by fun_prop))
      let Ji : Set ℝ := Set.Icc (A i) (B i)
      have hpart : volume (Ji ∩ Ti) + volume (Ji \ Ti) = volume Ji := by
        exact measure_inter_add_sdiff Ji hTi_meas
      have hsdiff_eq : Ji \ Ti =
          (fun s : ℝ ↦ a - s) ⁻¹' (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i)) := by
        ext t
        simp only [Ji, Ti, Set.mem_sdiff, mem_Icc, mem_ofPred_eq, Classical.not_not, mem_preimage,
          mem_inter_iff, mem_horizSlice_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, by linarith, by linarith⟩,
          fun ⟨h3, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
      have hsdiff_vol : volume (Ji \ Ti) =
          volume (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i)) := by
        rw [hsdiff_eq]
        have hsub_pre : (fun s : ℝ ↦ a - s) ⁻¹'
            (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i)) =
            ((-1 : ℝ) • ·) ⁻¹' ((fun s : ℝ ↦ s + a) ⁻¹'
              (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i))) := by
          ext s; simp only [mem_preimage, smul_eq_mul]; ring_nf
        rw [hsub_pre, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0),
          Module.finrank_self, pow_one, inv_neg, abs_neg, inv_one, abs_one, ENNReal.ofReal_one,
          one_mul, measure_preimage_add_right]
      have hJi_vol : volume Ji = ENNReal.ofReal (B i - A i) := Real.volume_Icc
      have hJi_fin : volume Ji ≠ ⊤ := hJi_vol ▸ ENNReal.ofReal_ne_top
      have hinter_fin : volume (Ji ∩ Ti) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt hJi_fin.lt_top).ne
      have hsdiff_fin : volume (Ji \ Ti) ≠ ⊤ :=
        ((measure_mono sdiff_subset).trans_lt hJi_fin.lt_top).ne
      have htoReal : (volume (Ji ∩ Ti)).toReal =
          (B i - A i) - (volume (horizSlice (E i) b ∩ Set.Icc (a - B i) (a - A i))).toReal := by
        have h1 := congr_arg ENNReal.toReal hpart
        rw [ENNReal.toReal_add hinter_fin hsdiff_fin, hsdiff_vol, hJi_vol,
          ENNReal.toReal_ofReal (hlen_pos i).le] at h1
        linarith
      have hμ_eq : μ i Ti = ENNReal.ofReal (1 - c i) := by
        simp only [μ, smul_apply, Measure.restrict_apply hTi_meas, smul_eq_mul]
        rw [inter_comm, ← ENNReal.ofReal_toReal hinter_fin, htoReal,
          ← ENNReal.ofReal_inv_of_pos (hlen_pos i),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (hlen_pos i).le)]
        congr 1; dsimp [c]; field_simp [(hlen_pos i).ne']
      rw [hμ_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (- c i)])
    calc ∏ i : ι, μ i {t : ℝ | (a - t, b) ∉ E i}
        ≤ ∏ i : ι, ENNReal.ofReal (Real.exp (- c i)) :=
          Finset.prod_le_prod (fun _ _ ↦ hfactor _)
      _ = ENNReal.ofReal (∏ i : ι, Real.exp (- c i)) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (Real.exp (- ∑ i : ι, c i)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  set rhs : ℝ≥0∞ := ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (- ∑ i : ι,
    (B i - A i)⁻¹ *
      (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal)) ∂ν
  have hint_le : ∫⁻ u, f u ∂P ≤ rhs := hswap ▸ lintegral_mono hslice_le
  by_contra hno
  push Not at hno
  have hrhs_lt : rhs < ⊤ := (hno (fun i ↦ A i) fun i ↦ ⟨le_rfl, (hAB i).le⟩).trans_le le_top
  have hPUc : P Uᶜ = 0 := (prob_compl_eq_zero_iff hU_meas).mpr hPU
  have hae_U : ∀ᵐ u ∂P, u ∈ U := ae_iff.mpr hPUc
  have hae_eq : (fun u ↦ rhs + (f u - rhs)) =ᵐ[P] f :=
    hae_U.mono fun u hu ↦ add_tsub_cancel_of_le (by
      have hgt := hno u fun i ↦ hu i trivial
      have hbad : f u = ν ((⋃ i, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) := by
        simp only [f, hbad_eq u]
      rw [hbad]; exact hgt.le)
  have hadd_le : rhs + ∫⁻ u, (f u - rhs) ∂P ≤ rhs + 0 := by
    calc rhs + ∫⁻ u, (f u - rhs) ∂P
        = (∫⁻ _, rhs ∂P) + ∫⁻ u, (f u - rhs) ∂P := by simp
      _ = ∫⁻ u, (rhs + (f u - rhs)) ∂P := (lintegral_add_left measurable_const _).symm
      _ = ∫⁻ u, f u ∂P := lintegral_congr_ae hae_eq
      _ ≤ rhs := hint_le
      _ = rhs + 0 := (add_zero rhs).symm
  have hsub_int_zero : ∫⁻ u, (f u - rhs) ∂P = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hrhs_lt.ne).mp hadd_le)
  have hae_zero : ∀ᵐ u ∂P, f u - rhs = 0 :=
    (lintegral_eq_zero_iff (hf_meas.sub measurable_const)).mp hsub_int_zero
  obtain ⟨u, huU, hu0⟩ := (hae_U.and hae_zero).exists
  have hle : f u ≤ rhs := tsub_eq_zero_iff_le.mp hu0
  have hgt : rhs < f u := by
    simpa only [f, hbad_eq u] using hno u (fun i ↦ huU i trivial)
  exact hgt.not_ge hle

/-- Probabilistic box-averaging bound for horizontal translates of Borel planar sets: for Borel sets
`E : Fin k → Set (ℝ × ℝ)`, a Radon-type measure `ν` on `ℝ × ℝ`, and intervals `[A i, B i]`, there
exists `u` in `∏ i, [A i, B i]` whose uncovered complement has `ν`-measure bounded by the
exponential slice-density integral. -/
theorem exists_mem_box_measure_compl_biUnion_le {k : ℕ} (E : Fin k → Set (ℝ × ℝ))
    (hE : ∀ i, MeasurableSet (E i)) (ν : MeasureTheory.Measure (ℝ × ℝ))
    [MeasureTheory.IsFiniteMeasureOnCompacts ν] (A B : Fin k → ℝ) (hAB : ∀ i, A i ≤ B i) :
    ∃ u : Fin k → ℝ, (∀ i, u i ∈ Set.Icc (A i) (B i)) ∧
      ν ((⋃ i, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) ≤
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (- ∑ i : Fin k,
          (B i - A i)⁻¹ *
            (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal)) ∂ν := by
  classical
  let ι := {i : Fin k // A i < B i}
  obtain ⟨u', hu'_mem, hu'_le⟩ := exists_mem_strictBox_measure_compl_iUnion_le
    (fun j : ι ↦ E j.1) (fun j ↦ hE j.1) ν (fun j ↦ A j.1) (fun j ↦ B j.1) (fun j ↦ j.2)
  let u : Fin k → ℝ := fun i ↦ if h : A i < B i then u' ⟨i, h⟩ else A i
  refine ⟨u, fun i ↦ ?_, ?_⟩
  · dsimp only [u]; split_ifs with h
    · exact hu'_mem ⟨i, h⟩
    · exact ⟨le_rfl, hAB i⟩
  · have hsub : ((⋃ i : Fin k, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ : Set (ℝ × ℝ)) ⊆
        (⋃ j : ι, ((u' j, (0 : ℝ)) + ·) '' E j.1)ᶜ :=
      compl_subset_compl.mpr <| iUnion_subset fun j ↦ by
        have huj : u j.1 = u' j := dite_eq_left j.2
        exact huj ▸ subset_iUnion (fun i : Fin k ↦ ((u i, (0 : ℝ)) + ·) '' E i) j.1
    have hsum_eq : ∀ p : ℝ × ℝ,
        (∑ j : ι, (B j.1 - A j.1)⁻¹ *
          (volume (horizSlice (E j.1) p.2 ∩ Set.Icc (p.1 - B j.1) (p.1 - A j.1))).toReal) =
        ∑ i : Fin k, (B i - A i)⁻¹ *
          (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal := fun p ↦ by
      let g : Fin k → ℝ := fun i ↦ (B i - A i)⁻¹ *
        (volume (horizSlice (E i) p.2 ∩ Set.Icc (p.1 - B i) (p.1 - A i))).toReal
      change (∑ j : ι, g j.1) = ∑ i : Fin k, g i
      have hzero : ∀ i : Fin k, ¬ A i < B i → g i = 0 := fun i hi ↦ by
        have heq : A i = B i := le_antisymm (hAB i) (not_lt.mp hi)
        simp [g, heq]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin k ↦ A i < B i)
        (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))) g]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        hzero i (fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
    calc ν ((⋃ i, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ)
        ≤ ν ((⋃ j : ι, ((u' j, (0 : ℝ)) + ·) '' E j.1)ᶜ) := measure_mono hsub
      _ ≤ _ := hu'_le
      _ = _ := by simp_rw [hsum_eq]

/-! ### Infinite horizontal-translate covering from divergent slice-measure series -/

private lemma measurable_volume_horizSlice_inter_Icc {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (A B : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ volume (horizSlice E p.2 ∩ Set.Icc (p.1 - B) (p.1 - A))) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | (q.2, q.1.2) ∈ E ∧ q.2 ∈ Set.Icc (q.1.1 - B) (q.1.1 - A)}
  have hS_meas : MeasurableSet S :=
    (hE.preimage (Continuous.measurable (by fun_prop))).inter
      ((measurableSet_le (Continuous.measurable (by fun_prop))
          (Continuous.measurable (by fun_prop))).inter
        (measurableSet_le (Continuous.measurable (by fun_prop))
          (Continuous.measurable (by fun_prop))))
  have heq : (fun p : ℝ × ℝ ↦ volume (horizSlice E p.2 ∩ Set.Icc (p.1 - B) (p.1 - A))) =
      fun p : ℝ × ℝ ↦ volume {t : ℝ | (p, t) ∈ S} := by
    ext p; congr 1; ext t; simp [S, mem_horizSlice_iff]
  rw [heq]
  exact measurable_measure_prodMk_left hS_meas

private lemma exists_fin_block_measure_sdiff_lt (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts ν] (E : ℕ → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (C D : ℕ → ℝ) (hCD : ∀ i, C i ≤ D i)
    (hdiv : ∀ᵐ p ∂ν,
      ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
        volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) = ⊤)
    (R : ℝ) (hR : 1 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) (m : ℕ) :
    ∃ (L : ℕ) (v : ℕ → ℝ), 1 ≤ L ∧
      ν ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) \
        ⋃ r ∈ Finset.range L, ((v r, (0 : ℝ)) + ·) '' E (m + r)) < ε := by
  let I : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hI_meas : MeasurableSet I := measurableSet_Icc.prod measurableSet_Icc
  have hI_fin : ν I < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let A : ℕ → ℝ := fun n ↦ -R - D (m + n)
  let B : ℕ → ℝ := fun n ↦ R - C (m + n)
  have hAB : ∀ n, A n ≤ B n := fun n ↦ by dsimp [A, B]; linarith [hCD (m + n)]
  have hBA_pos : ∀ n, 0 < B n - A n := fun n ↦ by dsimp [A, B]; linarith [hCD (m + n)]
  let s : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (B n - A n)⁻¹ * (volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (p.1 - B n) (p.1 - A n))).toReal
  have hs_nonneg : ∀ n p, 0 ≤ s n p := fun n p ↦
    mul_nonneg (inv_nonneg.mpr (hBA_pos n).le) ENNReal.toReal_nonneg
  let F : ℕ → ℝ × ℝ → ℝ≥0∞ := fun L p ↦
    ENNReal.ofReal (Real.exp (- ∑ r ∈ Finset.range L, s r p))
  have hF_meas : ∀ L, Measurable (F L) := fun L ↦ by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (Measurable.neg ?_))
    refine Finset.measurable_sum (Finset.range L) fun r _ ↦ measurable_const.mul ?_
    exact (measurable_volume_horizSlice_inter_Icc (hE (m + r)) (A r) (B r)).ennreal_toReal
  have hF_le_one : ∀ L, F L ≤ᵐ[ν.restrict I] fun _ ↦ (1 : ℝ≥0∞) := fun L ↦
    Eventually.of_forall fun p ↦ by
      have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range L, s r p :=
        Finset.sum_nonneg fun r _ ↦ hs_nonneg r p
      calc F L p ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nonneg))
        _ = 1 := ENNReal.ofReal_one
  have hbound_fin : (∫⁻ _, (1 : ℝ≥0∞) ∂(ν.restrict I)) ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using hI_fin.ne
  have hae_tend : ∀ᵐ p ∂(ν.restrict I), Tendsto (fun L ↦ F L p) atTop (𝓝 0) := by
    have hae_I : ∀ᵐ p ∂(ν.restrict I), p ∈ I ∧
        ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
          volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) = ⊤ :=
      (ae_restrict_mem hI_meas).and (ae_restrict_of_ae hdiv)
    refine hae_I.mono fun p ⟨hpI, hp_div⟩ ↦ ?_
    let t : ℕ → ℝ≥0∞ := fun i ↦
      ENNReal.ofReal (1 + D i - C i)⁻¹ * volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i))
    have ht_lt_top : ∀ i, t i < ⊤ := fun i ↦ by
      have hsub_vol : volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) ≤
          ENNReal.ofReal (D i - C i) :=
        (measure_mono inter_subset_right).trans_eq Real.volume_Icc
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsub_vol.trans_lt ENNReal.ofReal_lt_top)
    have htail_top : ∑' n : ℕ, t (m + n) = ⊤ := by
      let tTail : ℕ → ℝ≥0∞ := fun i ↦ if i < m then 0 else t i
      have hsplit : ∑' i : ℕ, t i = (∑ i ∈ Finset.range m, t i) + ∑' n : ℕ, t (m + n) := by
        have hfin : ∑ i ∈ Finset.range m, t i =
            ∑' i : ℕ, if i ∈ Finset.range m then t i else 0 := by
          rw [tsum_eq_sum (s := Finset.range m)]
          · exact (Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi).symm
          · intro i hi; exact ite_eq_right hi
        have htail : ∑' n : ℕ, t (m + n) = ∑' i : ℕ, tTail i := by
          have hinj : Function.Injective (fun n : ℕ ↦ m + n) := fun a b hab ↦ by
            simpa using hab
          have hsupp : Function.support tTail ⊆ Set.range (fun n : ℕ ↦ m + n) := by
            intro i hi
            rw [Function.mem_support] at hi
            have him : m ≤ i := Nat.le_of_not_lt fun hlt ↦ hi (ite_eq_left hlt)
            exact ⟨i - m, Nat.add_sub_cancel' him⟩
          have heq_on : (fun n : ℕ ↦ tTail (m + n)) = fun n : ℕ ↦ t (m + n) :=
            funext fun n ↦ ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m n))
          have hts := hinj.tsum_eq hsupp
          rw [heq_on] at hts
          exact hts
        have hadd_fn : (fun i : ℕ ↦ (if i ∈ Finset.range m then t i else 0) + tTail i) = t := by
          ext i; dsimp only [tTail]; by_cases hi : i < m
          · rw [ite_eq_left (Finset.mem_range.mpr hi), ite_eq_left hi, add_zero]
          · rw [ite_eq_right (by simpa [Finset.mem_range] using hi), ite_eq_right hi, zero_add]
        rw [hfin, htail, ← tsum_add, hadd_fn]
      rw [hp_div] at hsplit
      have hpre_lt : (∑ i ∈ Finset.range m, t i) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun i _ ↦ ht_lt_top i
      rcases eq_top_or_lt_top (∑' n : ℕ, t (m + n)) with htop | hlt
      · exact htop
      · exact absurd hsplit.symm (ENNReal.add_lt_top.mpr ⟨hpre_lt, hlt⟩).ne
    have hs_lower : ∀ n : ℕ, ENNReal.ofReal (2 * R)⁻¹ * t (m + n) ≤ ENNReal.ofReal (s n p) := by
      intro n
      have hp1 : p.1 ∈ Set.Icc (-R) R := hpI.1
      have hIcc_sub : Set.Icc (C (m + n)) (D (m + n)) ⊆ Set.Icc (p.1 - B n) (p.1 - A n) := by
        intro z hz
        exact ⟨by dsimp [B]; linarith [hp1.2, hz.1], by dsimp [A]; linarith [hp1.1, hz.2]⟩
      have hvol_le : volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (C (m + n)) (D (m + n))) ≤
          volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (p.1 - B n) (p.1 - A n)) :=
        measure_mono (inter_subset_inter_right _ hIcc_sub)
      have hvol_fin : volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (p.1 - B n) (p.1 - A n)) ≠ ⊤ :=
        (((measure_mono inter_subset_right).trans_eq Real.volume_Icc).trans_lt
          ENNReal.ofReal_lt_top).ne
      have hinv_le : (2 * R)⁻¹ * (1 + D (m + n) - C (m + n))⁻¹ ≤ (B n - A n)⁻¹ := by
        rw [← mul_inv]
        have h1 : 0 < 1 + D (m + n) - C (m + n) := by linarith [hCD (m + n)]
        refine inv_anti₀ (hBA_pos n) ?_
        dsimp [A, B]; nlinarith [hCD (m + n)]
      calc ENNReal.ofReal (2 * R)⁻¹ * t (m + n)
          = ENNReal.ofReal ((2 * R)⁻¹ * (1 + D (m + n) - C (m + n))⁻¹) *
              volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (C (m + n)) (D (m + n))) := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (B n - A n)⁻¹ *
              volume (horizSlice (E (m + n)) p.2 ∩ Set.Icc (p.1 - B n) (p.1 - A n)) := by
            gcongr
        _ = ENNReal.ofReal (s n p) := by
            dsimp [s]
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hBA_pos n).le), ENNReal.ofReal_toReal hvol_fin]
    have htsum_s_top : (∑' n : ℕ, ENNReal.ofReal (s n p)) = ⊤ := by
      refine top_unique ?_
      have hc0 : ENNReal.ofReal (2 * R)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (2 * R)⁻¹ * ⊤ := (ENNReal.mul_top hc0).symm
        _ = ENNReal.ofReal (2 * R)⁻¹ * ∑' n : ℕ, t (m + n) := by rw [htail_top]
        _ = ∑' n : ℕ, ENNReal.ofReal (2 * R)⁻¹ * t (m + n) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (s n p) := tsum_le_tsum hs_lower
    have hsum_atTop : Tendsto (fun L : ℕ ↦ ∑ r ∈ Finset.range L, s r p) atTop atTop := by
      refine tendsto_atTop_atTop_of_monotone
        (fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
          fun r _ _ ↦ hs_nonneg r p) fun b ↦ ?_
      by_contra hno
      push Not at hno
      have hle_b : (∑' n : ℕ, ENNReal.ofReal (s n p)) ≤ ENNReal.ofReal (max b 0) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun L ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hs_nonneg r p]
        exact ENNReal.ofReal_le_ofReal ((hno L).le.trans (le_max_left b 0))
      exact ENNReal.ofReal_lt_top.ne (htsum_s_top ▸ hle_b |> top_unique)
    have hexp0 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact hexp0.comp hsum_atTop
  have htend_int : Tendsto (fun L ↦ ∫⁻ p, F L p ∂(ν.restrict I)) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hF_meas
      hF_le_one hbound_fin hae_tend
  obtain ⟨L, hL1, hL_lt⟩ :=
    ((eventually_ge_atTop 1).and (htend_int.eventually (Iio_mem_nhds hε))).exists
  have hcomp_res : IsFiniteMeasureOnCompacts (ν.restrict I) :=
    ⟨fun K hK ↦ (Measure.restrict_le_self K).trans_lt hK.measure_lt_top⟩
  obtain ⟨u, _, hu_le⟩ := exists_mem_box_measure_compl_biUnion_le
    (fun r : Fin L ↦ E (m + r)) (fun r ↦ hE (m + r)) (ν.restrict I)
    (fun r : Fin L ↦ A r) (fun r : Fin L ↦ B r) (fun r ↦ hAB r)
  let v : ℕ → ℝ := fun r ↦ if hr : r < L then u ⟨r, hr⟩ else 0
  refine ⟨L, v, hL1, ?_⟩
  have hunion_eq : (⋃ r ∈ Finset.range L, ((v r, (0 : ℝ)) + ·) '' E (m + r)) =
      ⋃ r : Fin L, ((u r, (0 : ℝ)) + ·) '' E (m + r) := by
    ext p; simp only [mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, hp⟩
      have hvr : v r = u ⟨r, hr⟩ := dite_eq_left hr
      exact ⟨⟨r, hr⟩, hvr ▸ hp⟩
    · rintro ⟨⟨r, hr⟩, hp⟩
      have hvr : v r = u ⟨r, hr⟩ := dite_eq_left hr
      exact ⟨r, hr, hvr.symm ▸ hp⟩
  have hcompl_meas : MeasurableSet ((⋃ r : Fin L, ((u r, (0 : ℝ)) + ·) '' E (m + r))ᶜ) :=
    (MeasurableSet.iUnion fun r ↦
      ((Homeomorph.addLeft (u r, (0 : ℝ))).isClosedEmbedding.measurableEmbedding
        ).measurableSet_image.mpr (hE (m + r))).compl
  have hres_eq : ν (I \ ⋃ r : Fin L, ((u r, (0 : ℝ)) + ·) '' E (m + r)) =
      (ν.restrict I) ((⋃ r : Fin L, ((u r, (0 : ℝ)) + ·) '' E (m + r))ᶜ) := by
    rw [Measure.restrict_apply hcompl_meas, inter_comm]; rfl
  have hsum_fin_eq : ∀ p : ℝ × ℝ,
      (∑ r : Fin L, (B r - A r)⁻¹ *
        (volume (horizSlice (E (m + r)) p.2 ∩ Set.Icc (p.1 - B r) (p.1 - A r))).toReal) =
      ∑ r ∈ Finset.range L, s r p :=
    fun p ↦ Fin.sum_univ_eq_sum_range (fun r ↦ s r p) L
  rw [hunion_eq, hres_eq]
  exact (hu_le.trans_eq (by simp_rw [F, ← hsum_fin_eq])).trans_lt hL_lt

/-- Tail-union form of the infinite horizontal-translate covering lemma: if a Radon-type measure `ν`
on `ℝ × ℝ`, Borel sets `E i`, and intervals `[C i, D i]` satisfy
`∑' i, (1 + D i - C i)⁻¹ * volume (horizSlice (E i) p.2 ∩ [C i, D i]) = ⊤` for `ν`-a.e. `p`, then
there exist shifts `u : ℕ → ℝ` such that `ν ((⋃ i ≥ k, (u i, 0) + E i)ᶜ) = 0` for every `k`. -/
theorem exists_shifts_forall_measure_compl_iUnion_ge_eq_zero (ν : MeasureTheory.Measure (ℝ × ℝ))
    [MeasureTheory.IsFiniteMeasureOnCompacts ν] (E : ℕ → Set (ℝ × ℝ))
    (hE : ∀ i, MeasurableSet (E i)) (C D : ℕ → ℝ) (hCD : ∀ i, C i ≤ D i)
    (hdiv : ∀ᵐ p ∂ν,
      ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
        volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) = ⊤) :
    ∃ u : ℕ → ℝ, ∀ k : ℕ, ν ((⋃ i ≥ k, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) = 0 := by
  classical
  have hex : ∀ (j m : ℕ), ∃ lv : {L : ℕ // 1 ≤ L} × (ℕ → ℝ),
      ν ((Set.Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1) ×ˢ Set.Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1)) \
        ⋃ r ∈ Finset.range lv.1.1, ((lv.2 r, (0 : ℝ)) + ·) '' E (m + r)) <
          (2 : ℝ≥0∞)⁻¹ ^ j := fun j m ↦ by
    have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hε : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ j :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr h2ne) j
    have hR1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨L, v, hL1, hlt⟩ := exists_fin_block_measure_sdiff_lt ν E hE C D hCD hdiv
      ((j : ℝ) + 1) hR1 hε m
    exact ⟨⟨⟨L, hL1⟩, v⟩, hlt⟩
  let step : ℕ → ℕ → {L : ℕ // 1 ≤ L} × (ℕ → ℝ) := fun j m ↦ (hex j m).choose
  let kseq : ℕ → ℕ := Nat.rec 0 fun j kj ↦ kj + (step j kj).1.1
  have hk0 : kseq 0 = 0 := rfl
  have hk_succ : ∀ j, kseq (j + 1) = kseq j + (step j (kseq j)).1.1 := fun _ ↦ rfl
  have hk_strict : StrictMono kseq := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hk_succ]; exact Nat.lt_add_of_pos_right (step j (kseq j)).1.2
  have hk_ge_id : ∀ m, m ≤ kseq m := hk_strict.id_le
  have hex_blk : ∀ i : ℕ, ∃ j : ℕ, kseq j ≤ i ∧ i < kseq (j + 1) := fun i ↦ by
    have hex_gt : ∃ m : ℕ, i < kseq m := ⟨i + 1, (Nat.lt_succ_self i).trans_le (hk_ge_id (i + 1))⟩
    let m := Nat.find hex_gt
    have hm_spec : i < kseq m := Nat.find_spec hex_gt
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, hk0] at hm_spec; exact Nat.not_lt_zero i hm_spec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    have hlt_j : j < m := by omega
    have hj_min : ¬ i < kseq j := Nat.find_min hex_gt hlt_j
    rw [hj] at hm_spec
    exact ⟨j, not_lt.mp hj_min, hm_spec⟩
  let blk : ℕ → ℕ := fun i ↦ (hex_blk i).choose
  have hblk_spec : ∀ i, kseq (blk i) ≤ i ∧ i < kseq (blk i + 1) := fun i ↦ (hex_blk i).choose_spec
  have hblk_eq : ∀ j r, r < (step j (kseq j)).1.1 → blk (kseq j + r) = j := by
    intro j r hr
    obtain ⟨h1, h2⟩ := hblk_spec (kseq j + r)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : kseq (blk (kseq j + r) + 1) ≤ kseq j := hk_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : kseq (j + 1) ≤ kseq (blk (kseq j + r)) := hk_strict.monotone (Nat.succ_le_of_lt hgt)
      rw [hk_succ] at this; omega
  let u : ℕ → ℝ := fun i ↦ (step (blk i) (kseq (blk i))).2 (i - kseq (blk i))
  refine ⟨u, fun N ↦ ?_⟩
  let I : ℕ → Set (ℝ × ℝ) := fun j ↦
    Set.Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1) ×ˢ Set.Icc (-((j : ℝ) + 1)) ((j : ℝ) + 1)
  have hI_null : ∀ j₀ : ℕ, ν (I j₀ \ ⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i) = 0 := fun j₀ ↦ by
    have hle_pow : ∀ j : ℕ, max N j₀ ≤ j →
        ν (I j₀ \ ⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i) ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
      intro j hj
      have hjN : N ≤ j := (le_max_left N j₀).trans hj
      have hjj₀ : j₀ ≤ j := (le_max_right N j₀).trans hj
      have hIj : I j₀ ⊆ I j := by
        have hle_r : ((j₀ : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjj₀ 1
        exact prod_mono (Icc_subset_Icc (neg_le_neg hle_r) hle_r)
          (Icc_subset_Icc (neg_le_neg hle_r) hle_r)
      have hcov_sub : (⋃ r ∈ Finset.range (step j (kseq j)).1.1,
          (((step j (kseq j)).2 r, (0 : ℝ)) + ·) '' E (kseq j + r)) ⊆
          ⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i := by
        rintro p hp; rw [mem_iUnion₂] at hp
        obtain ⟨r, hr_mem, hp_r⟩ := hp
        rw [Finset.mem_range] at hr_mem
        have hb : blk (kseq j + r) = j := hblk_eq j r hr_mem
        have hu_eq : u (kseq j + r) = (step j (kseq j)).2 r := by
          dsimp only [u]; rw [hb, Nat.add_sub_cancel_left]
        have hgeN : N ≤ kseq j + r := (hjN.trans (hk_ge_id j)).trans (Nat.le_add_right _ _)
        exact mem_iUnion.mpr ⟨kseq j + r, mem_iUnion.mpr ⟨hgeN, hu_eq ▸ hp_r⟩⟩
      calc ν (I j₀ \ ⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i)
          ≤ ν (I j \ ⋃ r ∈ Finset.range (step j (kseq j)).1.1,
              (((step j (kseq j)).2 r, (0 : ℝ)) + ·) '' E (kseq j + r)) :=
            measure_mono (sdiff_subset_sdiff hIj hcov_sub)
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ j := (hex j (kseq j)).choose_spec.le
    have htend0 : Tendsto (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + max N j₀)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
        (tendsto_add_atTop_nat (max N j₀))
    exact le_antisymm
      (ge_of_tendsto' htend0 fun j ↦ hle_pow (j + max N j₀) (Nat.le_add_left _ _)) zero_le
  have huniv_sdiff : ((⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ : Set (ℝ × ℝ)) =
      ⋃ j₀ : ℕ, (I j₀ \ ⋃ i ≥ N, ((u i, (0 : ℝ)) + ·) '' E i) := by
    ext ⟨a, b⟩
    simp only [mem_compl_iff, mem_iUnion, Set.mem_sdiff]
    refine ⟨fun hnot ↦ ?_, fun ⟨_, ⟨_, hnot⟩⟩ ↦ hnot⟩
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (max |a| |b|)
    have ha : |a| ≤ (j₀ : ℝ) + 1 :=
      (le_max_left |a| |b|).trans (hj₀.le.trans (by linarith))
    have hb : |b| ≤ (j₀ : ℝ) + 1 :=
      (le_max_right |a| |b|).trans (hj₀.le.trans (by linarith))
    exact ⟨j₀, ⟨abs_le.mp ha, abs_le.mp hb⟩, hnot⟩
  rw [huniv_sdiff]
  exact measure_iUnion_null hI_null

/-- Infinite horizontal-translate covering lemma: if a Radon-type measure `ν` on `ℝ × ℝ`, Borel
sets `E i`, and intervals `[C i, D i]` satisfy
`∑' i, (1 + D i - C i)⁻¹ * volume (horizSlice (E i) p.2 ∩ [C i, D i]) = ⊤` for `ν`-a.e. `p`, then
there exist shifts `u : ℕ → ℝ` such that `ν`-almost every point lies in infinitely many translates
`(u i, 0) + E i`. -/
theorem exists_shifts_ae_infinite_mem_add_fst (ν : MeasureTheory.Measure (ℝ × ℝ))
    [MeasureTheory.IsFiniteMeasureOnCompacts ν] (E : ℕ → Set (ℝ × ℝ))
    (hE : ∀ i, MeasurableSet (E i)) (C D : ℕ → ℝ) (hCD : ∀ i, C i ≤ D i)
    (hdiv : ∀ᵐ p ∂ν,
      ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
        volume (horizSlice (E i) p.2 ∩ Set.Icc (C i) (D i)) = ⊤) :
    ∃ u : ℕ → ℝ, ∀ᵐ x ∂ν, {i : ℕ | x ∈ ((u i, (0 : ℝ)) + ·) '' E i}.Infinite := by
  obtain ⟨u, hu⟩ := exists_shifts_forall_measure_compl_iUnion_ge_eq_zero ν E hE C D hCD hdiv
  refine ⟨u, ?_⟩
  rw [ae_iff]
  have hsub : {x : ℝ × ℝ | ¬ {i : ℕ | x ∈ ((u i, (0 : ℝ)) + ·) '' E i}.Infinite} ⊆
      ⋃ k : ℕ, ((⋃ i ≥ k, ((u i, (0 : ℝ)) + ·) '' E i)ᶜ) := by
    intro x hx
    change ¬ {i : ℕ | x ∈ ((u i, (0 : ℝ)) + ·) '' E i}.Infinite at hx
    rw [Set.not_infinite] at hx
    let k : ℕ := hx.toFinset.sup id + 1
    refine mem_iUnion.mpr ⟨k, fun hmem ↦ ?_⟩
    rw [mem_iUnion₂] at hmem
    obtain ⟨i, hik, hxi⟩ := hmem
    have hle : i ≤ hx.toFinset.sup id := Finset.le_sup (f := id) (hx.mem_toFinset.mpr hxi)
    omega
  exact measure_mono_null hsub (measure_iUnion_null hu)

/-! ### Interval and window construction for non-linearly-bounded sets -/

/-- If `X ⊆ ℝ` is not linearly bounded locally finite, there exist open intervals `(H_a i, H_b i)`
and closed windows `[C i, D i]` such that `∑' i, volume (Ioo (H_a i) (H_b i)) ≤ 1` and
`∑' i, (1 + D i - C i)⁻¹ * volume (horizSlice (lineBush X (Ioo (H_a i) (H_b i))) b ∩ [C i, D i])
= ⊤` uniformly for every `b ∈ [1, 2]`. -/
theorem exists_intervals_tsum_le_one_and_tsum_horizSlice_lineBush_eq_top {X : Set ℝ}
    (hX : ¬ IsLinearlyBoundedLocallyFinite X) :
    ∃ H_a H_b C D : ℕ → ℝ,
      (∀ i, H_a i < H_b i) ∧
      (∀ i, C i ≤ D i) ∧
      (∑' i : ℕ, volume (Set.Ioo (H_a i) (H_b i))) ≤ 1 ∧
      ∀ b ∈ Set.Icc (1 : ℝ) 2,
        ∑' i : ℕ, ENNReal.ofReal (1 + D i - C i)⁻¹ *
          volume (horizSlice (lineBush X (Set.Ioo (H_a i) (H_b i))) b ∩ Set.Icc (C i) (D i)) = ⊤ :=
  by
  classical
  have hex_m : ∀ l : ℕ, ∃ nZ : ℕ × Finset ℝ,
      1 ≤ nZ.1 ∧ (nZ.2 : Set ℝ) ⊆ X ∩ Set.Icc (-(nZ.1 : ℝ)) nZ.1 ∧
        nZ.2.card = 2 ^ (l + 1) * nZ.1 := fun l ↦ by
    obtain ⟨n, Z, hn, hZ, hcard⟩ :=
      exists_finset_subset_Icc_card_eq_of_not_linearlyBounded hX (2 ^ (l + 1))
    exact ⟨(n, Z), hn, hZ, hcard⟩
  let n : ℕ → ℕ := fun l ↦ (hex_m l).choose.1
  let Z : ℕ → Finset ℝ := fun l ↦ (hex_m l).choose.2
  have hn1 : ∀ l, 1 ≤ n l := fun l ↦ (hex_m l).choose_spec.1
  have hZ_sub : ∀ l, (Z l : Set ℝ) ⊆ X ∩ Set.Icc (-(n l : ℝ)) (n l) :=
    fun l ↦ (hex_m l).choose_spec.2.1
  have hZ_card : ∀ l, (Z l).card = 2 ^ (l + 1) * n l := fun l ↦ (hex_m l).choose_spec.2.2
  let gaps : ℕ → Finset ℝ := fun l ↦
    ((Z l ×ˢ Z l).filter fun q ↦ q.1 ≠ q.2).image fun q ↦ |q.1 - q.2|
  let δ : ℕ → ℝ := fun l ↦
    if h : (gaps l).Nonempty then min ((2 : ℝ)⁻¹ ^ (l + 2)) ((gaps l).min' h)
    else (2 : ℝ)⁻¹ ^ (l + 2)
  have hδ_pos : ∀ l, 0 < δ l := fun l ↦ by
    dsimp only [δ]; split_ifs with h
    · refine lt_min (by positivity) ?_
      obtain ⟨_, hmem, heq⟩ := Finset.mem_image.mp ((gaps l).min'_mem h)
      rw [Finset.mem_filter] at hmem
      rw [← heq]
      exact abs_pos.mpr (sub_ne_zero.mpr hmem.2)
    · positivity
  have hδ_le : ∀ l, δ l ≤ (2 : ℝ)⁻¹ ^ (l + 2) := fun l ↦ by
    dsimp only [δ]; split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_sep : ∀ l, ∀ x ∈ Z l, ∀ y ∈ Z l, x ≠ y → δ l ≤ |x - y| := by
    intro l x hx y hy hxy
    have hmem : |x - y| ∈ gaps l :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩,
        rfl⟩
    have hne : (gaps l).Nonempty := ⟨|x - y|, hmem⟩
    have hδ_eq : δ l = min ((2 : ℝ)⁻¹ ^ (l + 2)) ((gaps l).min' hne) :=
      dite_eq_left hne
    rw [hδ_eq]
    exact (min_le_right _ _).trans ((gaps l).min'_le _ hmem)
  let p : ℕ → ℕ := fun l ↦ ⌊(2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹⌋₊
  have hp_ratio_ge : ∀ l, 2 ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹ := fun l ↦ by
    rw [le_mul_inv_iff₀ (hδ_pos l)]
    calc 2 * δ l ≤ 2 * ((2 : ℝ)⁻¹ ^ (l + 2)) := mul_le_mul_of_nonneg_left (hδ_le l) zero_le_two
      _ = (2 : ℝ)⁻¹ ^ (l + 1) := by rw [pow_succ]; ring
  have hp1 : ∀ l, 1 ≤ p l := fun l ↦
    Nat.le_floor (by
      exact_mod_cast (by linarith [hp_ratio_ge l] : (1 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹))
  have hp_mul_le : ∀ l, (p l : ℝ) * δ l ≤ (2 : ℝ)⁻¹ ^ (l + 1) := fun l ↦ by
    have hnonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr (hδ_pos l).le)
    calc (p l : ℝ) * δ l ≤ ((2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹) * δ l :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) (hδ_pos l).le
      _ = (2 : ℝ)⁻¹ ^ (l + 1) := inv_mul_cancel_right₀ (hδ_pos l).ne' _
  have hp_mul_ge : ∀ l, (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (l + 1) ≤ (p l : ℝ) * δ l := fun l ↦ by
    have hlt := Nat.lt_floor_add_one ((2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹)
    have hle2 : ((p l : ℝ) + 1) ≤ 2 * (p l : ℝ) := by
      have : (1 : ℝ) ≤ p l := Nat.one_le_cast.mpr (hp1 l); linarith
    have hmul : (2 : ℝ)⁻¹ ^ (l + 1) ≤ 2 * (p l : ℝ) * δ l := calc
      (2 : ℝ)⁻¹ ^ (l + 1) = ((2 : ℝ)⁻¹ ^ (l + 1) * (δ l)⁻¹) * δ l :=
          (inv_mul_cancel_right₀ (hδ_pos l).ne' _).symm
      _ ≤ ((p l : ℝ) + 1) * δ l := mul_le_mul_of_nonneg_right hlt.le (hδ_pos l).le
      _ ≤ 2 * (p l : ℝ) * δ l := mul_le_mul_of_nonneg_right hle2 (hδ_pos l).le
    linarith
  let k : ℕ → ℕ := fun l ↦ ∑ j ∈ Finset.range l, p j
  have hk0 : k 0 = 0 := Finset.sum_range_zero _
  have hk_succ : ∀ l, k (l + 1) = k l + p l := fun l ↦ Finset.sum_range_succ _ l
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun l ↦ by
    rw [hk_succ]; exact Nat.lt_add_of_pos_right (hp1 l)
  have hk_ge_id : ∀ l, l ≤ k l := hk_strict.id_le
  have hex_blk : ∀ i : ℕ, ∃ l : ℕ, k l ≤ i ∧ i < k (l + 1) := fun i ↦ by
    have hex_gt : ∃ m : ℕ, i < k m := ⟨i + 1, (Nat.lt_succ_self i).trans_le (hk_ge_id (i + 1))⟩
    let m := Nat.find hex_gt
    have hm_spec : i < k m := Nat.find_spec hex_gt
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, hk0] at hm_spec; exact Nat.not_lt_zero i hm_spec
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    have hlt_l : l < m := by omega
    have hl_min : ¬ i < k l := Nat.find_min hex_gt hlt_l
    rw [hl] at hm_spec
    exact ⟨l, not_lt.mp hl_min, hm_spec⟩
  let blk : ℕ → ℕ := fun i ↦ (hex_blk i).choose
  have hblk_spec : ∀ i, k (blk i) ≤ i ∧ i < k (blk i + 1) := fun i ↦ (hex_blk i).choose_spec
  have hblk_eq : ∀ l r, r < p l → blk (k l + r) = l := by
    intro l r hr
    obtain ⟨h1, h2⟩ := hblk_spec (k l + r)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k (blk (k l + r) + 1) ≤ k l := hk_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : k (l + 1) ≤ k (blk (k l + r)) := hk_strict.monotone (Nat.succ_le_of_lt hgt)
      rw [hk_succ] at this; omega
  refine ⟨fun _ ↦ 0, fun i ↦ δ (blk i), fun i ↦ -2 * (n (blk i) : ℝ) - 1,
    fun i ↦ 2 * (n (blk i) : ℝ) + 1, fun i ↦ hδ_pos (blk i),
    fun i ↦ by linarith [Nat.cast_nonneg (α := ℝ) (n (blk i))], ?_, ?_⟩
  · have hblock_sum : ∀ N : ℕ,
        (∑ i ∈ Finset.range (k N), volume (Set.Ioo (0 : ℝ) (δ (blk i)))) ≤
          ∑ l ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ ^ (l + 1) := fun N ↦ by
      induction N with
      | zero => simp [hk0]
      | succ N ih =>
        rw [hk_succ, Finset.sum_range_add, Finset.sum_range_succ]
        refine add_le_add ih ?_
        have hconst : ∀ r ∈ Finset.range (p N),
            volume (Set.Ioo (0 : ℝ) (δ (blk (k N + r)))) = ENNReal.ofReal (δ N) := by
          intro r hr; rw [hblk_eq N r (Finset.mem_range.mp hr), Real.volume_Ioo, sub_zero]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        calc ENNReal.ofReal ((p N : ℝ) * δ N)
            ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (N + 1)) := ENNReal.ofReal_le_ofReal (hp_mul_le N)
          _ = (2 : ℝ≥0∞)⁻¹ ^ (N + 1) := by
              rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
                ENNReal.ofReal_ofNat]
    have hgeom_le : ∀ N : ℕ, (∑ l ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ ^ (l + 1)) ≤ 1 := fun N ↦ by
      calc (∑ l ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ ^ (l + 1))
          ≤ ∑' l : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (l + 1) := sum_le_tsum (Finset.range N)
        _ = (2 : ℝ≥0∞)⁻¹ * ∑' l : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ l := by
            simp_rw [pow_succ', ENNReal.tsum_mul_left]
        _ = 1 := by
            rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun M ↦ (Finset.sum_le_sum_of_subset (Finset.range_mono (hk_ge_id M))).trans
      ((hblock_sum M).trans (hgeom_le M))
  · intro b hb
    let term : ℕ → ℝ≥0∞ := fun i ↦
      ENNReal.ofReal (1 + (2 * (n (blk i) : ℝ) + 1) - (-2 * (n (blk i) : ℝ) - 1))⁻¹ *
        volume (horizSlice (lineBush X (Set.Ioo 0 (δ (blk i)))) b ∩
          Set.Icc (-2 * (n (blk i) : ℝ) - 1) (2 * (n (blk i) : ℝ) + 1))
    have hslice_ge : ∀ l : ℕ,
        ENNReal.ofReal (((2 ^ (l + 1) * n l : ℕ) : ℝ) * δ l) ≤
          volume (horizSlice (lineBush X (Set.Ioo 0 (δ l))) b ∩
            Set.Icc (-2 * (n l : ℝ) - 1) (2 * (n l : ℝ) + 1)) := fun l ↦ by
      let J : ℝ → Set ℝ := fun x ↦ Set.Ioo (-b * x) (δ l - b * x)
      have hJ_sub : (⋃ x ∈ Z l, J x) ⊆
          horizSlice (lineBush X (Set.Ioo 0 (δ l))) b ∩
            Set.Icc (-2 * (n l : ℝ) - 1) (2 * (n l : ℝ) + 1) := by
        rintro a ha; rw [mem_iUnion₂] at ha
        obtain ⟨x, hxZ, haJ⟩ := ha
        obtain ⟨hxX, hxIcc⟩ := hZ_sub l hxZ
        refine ⟨?_, ?_⟩
        · rw [horizSlice_lineBush_eq]
          exact mem_biUnion hxX ⟨a + b * x, ⟨by linarith [haJ.1], by linarith [haJ.2]⟩, by ring⟩
        · have hbx : |b * x| ≤ 2 * (n l : ℝ) := by
            rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hb.1)]
            exact mul_le_mul hb.2 (abs_le.mpr hxIcc) (abs_nonneg x) zero_le_two
          have hbx_bounds := abs_le.mp hbx
          have hδ_one : δ l ≤ 1 := (hδ_le l).trans (pow_le_one₀ (by norm_num) (by norm_num))
          exact ⟨by linarith [haJ.1, hbx_bounds.2], by linarith [haJ.2, hbx_bounds.1, hδ_one]⟩
      have hJ_disj : PairwiseDisjoint (Z l : Set ℝ) J := by
        intro x hxZ y hyZ hxy
        rw [Function.onFun, Set.disjoint_iff]
        rintro a ⟨hax, hay⟩
        have hgap : δ l ≤ |(-b * x) - (-b * y)| := by
          have h1 : (-b * x) - (-b * y) = -b * (x - y) := by ring
          rw [h1, abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans_le hb.1)]
          calc δ l = 1 * δ l := (one_mul _).symm
            _ ≤ b * |x - y| := mul_le_mul hb.1 (hδ_sep l x hxZ y hyZ hxy) (hδ_pos l).le
                (zero_le_one.trans hb.1)
        rcases le_total (-b * x) (-b * y) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hgap
          linarith [hax.2, hay.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
          linarith [hay.2, hax.1]
      calc ENNReal.ofReal (((2 ^ (l + 1) * n l : ℕ) : ℝ) * δ l)
          = ((Z l).card : ℝ≥0∞) * ENNReal.ofReal (δ l) := by
            rw [← hZ_card l, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ∑ x ∈ Z l, volume (J x) := by
            have hvolJ : ∀ x ∈ Z l, volume (J x) = ENNReal.ofReal (δ l) := fun x _ ↦ by
              dsimp [J]; rw [Real.volume_Ioo]; ring_nf
            rw [Finset.sum_congr rfl hvolJ, Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ x ∈ Z l, J x) :=
            (measure_biUnion_finset hJ_disj fun _ _ ↦ measurableSet_Ioo).symm
        _ ≤ _ := measure_mono hJ_sub
    have hblock_lb : ∀ N : ℕ,
        (N : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) ≤ ∑ i ∈ Finset.range (k N), term i := fun N ↦ by
      induction N with
      | zero => simp [hk0]
      | succ N ih =>
        rw [hk_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        refine add_le_add ih ?_
        have hterm_ge : ∀ r ∈ Finset.range (p N),
            ENNReal.ofReal ((4 * (n N : ℝ) + 3)⁻¹ *
              (((2 ^ (N + 1) * n N : ℕ) : ℝ) * δ N)) ≤ term (k N + r) := by
          intro r hr
          have hbN : blk (k N + r) = N := hblk_eq N r (Finset.mem_range.mp hr)
          dsimp only [term]; rw [hbN]
          have hden : 1 + (2 * (n N : ℝ) + 1) - (-2 * (n N : ℝ) - 1) = 4 * (n N : ℝ) + 3 := by ring
          rw [hden, ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact hslice_ge N
        calc ENNReal.ofReal (1 / 16 : ℝ)
            ≤ ENNReal.ofReal ((p N : ℝ) * ((4 * (n N : ℝ) + 3)⁻¹ *
                (((2 ^ (N + 1) * n N : ℕ) : ℝ) * δ N))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hn_ge1 : (1 : ℝ) ≤ n N := Nat.one_le_cast.mpr (hn1 N)
              have hden_pos : 0 < 4 * (n N : ℝ) + 3 := by positivity
              have hn_div : (1 / 8 : ℝ) ≤ (n N : ℝ) / (4 * (n N : ℝ) + 3) := by
                rw [le_div_iff₀ hden_pos]; linarith
              have hp_pow : (1 / 2 : ℝ) ≤ (p N : ℝ) * δ N * (2 : ℝ) ^ (N + 1) := by
                have h1 := mul_le_mul_of_nonneg_right (hp_mul_ge N)
                  (pow_nonneg zero_le_two (N + 1))
                rwa [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one] at h1
              calc (1 / 16 : ℝ) = (1 / 2) * (1 / 8) := by norm_num
                _ ≤ ((p N : ℝ) * δ N * (2 : ℝ) ^ (N + 1)) *
                      ((n N : ℝ) / (4 * (n N : ℝ) + 3)) :=
                    mul_le_mul hp_pow hn_div (by norm_num) (by positivity)
                _ = (p N : ℝ) * ((4 * (n N : ℝ) + 3)⁻¹ *
                      (((2 ^ (N + 1) * n N : ℕ) : ℝ) * δ N)) := by
                    push_cast; ring
          _ = ∑ _r ∈ Finset.range (p N),
                ENNReal.ofReal ((4 * (n N : ℝ) + 3)⁻¹ *
                  (((2 ^ (N + 1) * n N : ℕ) : ℝ) * δ N)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ∑ r ∈ Finset.range (p N), term (k N + r) := Finset.sum_le_sum hterm_ge
    by_contra hne_top
    have hlt_top : (∑' i : ℕ, term i) < ⊤ := lt_top_iff_ne_top.mpr hne_top
    have hc_pos : 0 < (ENNReal.ofReal (1 / 16 : ℝ)).toReal := by norm_num
    obtain ⟨N, hN⟩ :=
      exists_nat_gt ((∑' i : ℕ, term i).toReal / (ENNReal.ofReal (1 / 16 : ℝ)).toReal)
    have hle_tsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) ≤ ∑' i : ℕ, term i :=
      (hblock_lb N).trans (sum_le_tsum (Finset.range (k N)))
    have htoReal_le := ENNReal.toReal_mono hlt_top.ne hle_tsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal_le
    exact (div_lt_iff₀ hc_pos |>.mp hN).not_ge htoReal_le

end Papers.arxiv_1512_05607

end
