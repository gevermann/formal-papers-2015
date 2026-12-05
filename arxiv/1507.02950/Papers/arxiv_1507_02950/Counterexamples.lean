module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Random fixed point theorems
for lower semicontinuous condensing random operators", arXiv:1507.02950 (v1),
https://arxiv.org/abs/1507.02950. Original paper copyright (c) 2015 Monica Patriche, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_1507_02950.VitaliCounterexamples

/-!
# Section 3 Theorem 3.2 Counterexample

This module constructs an explicit Lean 4 counterexample over the complete finite Vitali measure
space and $[0, 1]^2 \subseteq \mathbb{R}^2$ demonstrating why the literal statement of Theorem 3.2
in Monica Patriche, *Random fixed point theorems for lower semicontinuous condensing random
operators* (`arXiv:1507.02950v1`), requires additional closed-graph or $\mathcal{C}$-almost
hemicompactness hypotheses. (Counterexamples to Theorems 3.1 and 3.4 are formalized in
`Papers.arxiv_1507_02950.VitaliCounterexamples`.)

## Main declarations

- `exists_closedValues_lsc_condensing_lowerSection_no_randomFixedPoint`
  (in `Papers.arxiv_1507_02950`): counterexample to Theorem 3.2 over the complete finite Vitali
  measure space showing that closed values of $T$ do not ensure existence of a random fixed point.

## Source correspondence

Source file: `main.tex` (`arXiv:1507.02950v1`)

- Theorem 3.2 (`lines 398–409`):
  `exists_closedValues_lsc_condensing_lowerSection_no_randomFixedPoint`.

## Formalization notes

- **Theorem 3.2 (`lines 398–409`)**: pointwise closed values of $T(\omega, \cdot)$ ensure only
  closed lower sections of $U(\omega, \cdot) = (T(\omega, \cdot))^{-1}$ rather than a closed
  graph or $\mathcal{C}$-almost hemicompactness of $U(\omega, \cdot)|_E$. See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1507_02950

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Theorem 3.2 counterexample -/

section Theorem32Counterexample

private noncomputable def clamp01 (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := by
  dsimp only [clamp01]
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp only [clamp01]
  rw [min_eq_right ht.2, max_eq_right ht.1]

private noncomputable def clampR2 (y : R2) : unitSquare :=
  ⟨(clamp01 y.1, clamp01 y.2), ⟨clamp01_mem_Icc y.1, clamp01_mem_Icc y.2⟩⟩

private lemma continuous_clampR2 : Continuous clampR2 :=
  (continuous_clamp01.comp continuous_fst).prodMk (continuous_clamp01.comp continuous_snd)
    |>.subtype_mk _

private lemma clampR2_eq_of_mem {y : R2} (hy : y ∈ unitSquare) :
    clampR2 y = ⟨y, hy⟩ := by
  ext <;> dsimp only [clampR2]
  · exact clamp01_eq_of_mem_Icc hy.1
  · exact clamp01_eq_of_mem_Icc hy.2

private noncomputable def extU (ω : VitaliSpace) (y : R2) : Set R2 :=
  if y.1 ≤ 1 then phiOp ω (clampR2 y)
  else Icc ((1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2))
    ((1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) + clamp01 (y.1 - 1)) ×ˢ Icc (0 : ℝ) 1

private noncomputable def invT (ω : VitaliSpace) (e : unitSquare) : Set R2 :=
  {y : R2 | (e : R2) ∈ extU ω y}

private lemma extU_subset (ω : VitaliSpace) (y : R2) : extU ω y ⊆ unitSquare := by
  dsimp only [extU]
  split_ifs
  · exact phiOp_subset ω _
  · rintro z ⟨hz₁, hz₂⟩
    have ht0 : 0 ≤ clamp01 (y.1 - 1) := (clamp01_mem_Icc _).1
    have ht1 : clamp01 (y.1 - 1) ≤ 1 := (clamp01_mem_Icc _).2
    rcases vitaliVal_mem_Icc ω with ⟨hω0, hω1⟩
    have hm0 : 0 ≤ (1 + vitaliVal ω) / 2 := by linarith
    have hm1 : (1 + vitaliVal ω) / 2 ≤ 1 := by linarith
    have hlo : 0 ≤ (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) :=
      mul_nonneg (by linarith) hm0
    have hhi : (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) + clamp01 (y.1 - 1) ≤ 1 := by
      nlinarith
    exact ⟨⟨hlo.trans hz₁.1, hz₁.2.trans hhi⟩, hz₂⟩

private lemma extU_eq_of_one_le (ω : VitaliSpace) {y : R2} (hy : 1 ≤ y.1) :
    extU ω y =
      Icc ((1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2))
        ((1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) + clamp01 (y.1 - 1)) ×ˢ
        Icc (0 : ℝ) 1 := by
  dsimp only [extU]
  split_ifs with hy1
  · have hy_eq : y.1 = 1 := le_antisymm hy1 hy
    have hcl1 : (clampR2 y).1.1 = 1 := by
      dsimp only [clampR2]
      rw [hy_eq]
      exact clamp01_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩
    have hcl_ne : (clampR2 y).1.1 ≠ vitaliVal ω := by
      rcases vitaliVal_mem ω with ⟨_, hω2⟩
      rw [hcl1]
      linarith
    rw [phiOp_eq_of_ne hcl_ne, hcl1]
    have ht0 : clamp01 (y.1 - 1) = 0 := by
      rw [hy_eq, sub_self]
      exact clamp01_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩
    rw [ht0, sub_zero, one_mul, add_zero, Icc_self]
  · rfl

private lemma extU_eq_image_inv (ω : VitaliSpace) (y : R2) :
    ((↑) : unitSquare → R2) '' SetValuedMap.inv (invT ω) y = extU ω y := by
  ext z
  simp only [mem_image, SetValuedMap.mem_inv_iff, Subtype.exists, exists_and_right,
    exists_eq_right, invT, mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨extU_subset ω y h, h⟩⟩

private lemma extU_nonempty (ω : VitaliSpace) (y : R2) : (extU ω y).Nonempty := by
  dsimp only [extU]
  split_ifs
  · exact (hasNonemptyValues_iff.mp (phiOp_nonempty ω)) _
  · have ht : 0 ≤ clamp01 (y.1 - 1) := (clamp01_mem_Icc _).1
    exact ⟨((1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2), 0),
      ⟨⟨le_rfl, le_add_of_nonneg_right ht⟩, le_rfl, zero_le_one⟩⟩

private lemma extU_closed (ω : VitaliSpace) (y : R2) : IsClosed (extU ω y) := by
  dsimp only [extU]
  split_ifs
  · exact (hasClosedValues_iff.mp (phiOp_closed ω)) _
  · exact isClosed_Icc.prod isClosed_Icc

private lemma extU_convex (ω : VitaliSpace) (y : R2) : Convex ℝ (extU ω y) := by
  dsimp only [extU]
  split_ifs
  · exact (hasConvexValues_iff.mp (phiOp_convex ω)) _
  · exact (convex_Icc _ _).prod (convex_Icc (0 : ℝ) 1)

private lemma invT_nonempty (ω : VitaliSpace) : HasNonemptyValues (invT ω) :=
  hasNonemptyValues_iff.mpr fun e ↦ by
    refine ⟨(2, 0), ?_⟩
    simp only [invT, mem_ofPred_eq]
    rw [extU_eq_of_one_le ω (by norm_num)]
    have ht1 : clamp01 ((2 : ℝ) - 1) = 1 := by
      norm_num; exact clamp01_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩
    simp only [ht1, sub_self, zero_mul, zero_add]
    exact e.2

private lemma invT_closed (ω : VitaliSpace) : HasClosedValues (invT ω) :=
  hasClosedValues_iff.mpr fun e ↦ by
    have heq : invT ω e =
        ({y : R2 | y.1 ≤ 1} ∩ clampR2 ⁻¹' SetValuedMap.inv (phiOp ω) (e : R2)) ∪
        ({y : R2 | 1 ≤ y.1} ∩
          {y : R2 | (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) ≤ (e : R2).1 ∧
            (e : R2).1 ≤ (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) +
              clamp01 (y.1 - 1)}) := by
      ext y
      simp only [invT, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage,
        SetValuedMap.mem_inv_iff]
      constructor
      · intro hy
        rcases le_total y.1 1 with hy1 | hy1
        · refine Or.inl ⟨hy1, ?_⟩
          simp only [extU, hy1, ↓reduceIte] at hy
          exact hy
        · refine Or.inr ⟨hy1, ?_⟩
          rw [extU_eq_of_one_le ω hy1] at hy
          exact hy.1
      · rintro (⟨hy1, hmem⟩ | ⟨hy1, hmem⟩)
        · simp only [extU, hy1, ↓reduceIte]
          exact hmem
        · rw [extU_eq_of_one_le ω hy1]
          exact ⟨hmem, e.2.2⟩
    rw [heq]
    have hcl₁ : IsClosed ({y : R2 | y.1 ≤ 1} ∩
        clampR2 ⁻¹' SetValuedMap.inv (phiOp ω) (e : R2)) :=
      (isClosed_le continuous_fst continuous_const).inter
        (((hasClosedValues_iff.mp (phiOp_closedLowerSections ω)) (e : R2)).preimage
          continuous_clampR2)
    have hcont_lo : Continuous fun y : R2 ↦ (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) :=
      ((continuous_const.sub (continuous_clamp01.comp (continuous_fst.sub continuous_const))).mul
        continuous_const)
    have hcont_hi : Continuous fun y : R2 ↦
        (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) + clamp01 (y.1 - 1) :=
      hcont_lo.add (continuous_clamp01.comp (continuous_fst.sub continuous_const))
    have hcl₂ : IsClosed ({y : R2 | 1 ≤ y.1} ∩
        {y : R2 | (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) ≤ (e : R2).1 ∧
          (e : R2).1 ≤ (1 - clamp01 (y.1 - 1)) * ((1 + vitaliVal ω) / 2) +
            clamp01 (y.1 - 1)}) :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le hcont_lo continuous_const).inter (isClosed_le continuous_const hcont_hi))
    exact hcl₁.union hcl₂

private lemma extU_lsc (ω : VitaliSpace) : LowerHemicontinuous (extU ω) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro V hV
  rw [Metric.isOpen_iff]
  rintro y ⟨z₀, hz₀U, hz₀V⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀V
  rcases lt_trichotomy y.1 1 with hy_lt | hy_eq | hy_gt
  · have hopen_lsc : IsOpen {x : R2 | (phiOp ω (clampR2 x) ∩ V).Nonempty} :=
      ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (phiOp_lsc ω)) V hV).preimage
        continuous_clampR2
    have hy_mem : y ∈ {x : R2 | x.1 < 1} ∩ {x : R2 | (phiOp ω (clampR2 x) ∩ V).Nonempty} := by
      refine ⟨hy_lt, z₀, ?_, hz₀V⟩
      simp only [extU, hy_lt.le, ↓reduceIte] at hz₀U
      exact hz₀U
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ((isOpen_lt continuous_fst continuous_const).inter
      hopen_lsc) y hy_mem
    refine ⟨r, hr, fun y' hy' ↦ ?_⟩
    obtain ⟨hy'1, z', hz'T, hz'V⟩ := hsub hy'
    refine ⟨z', ?_, hz'V⟩
    simp only [extU, (hy'1 : y'.1 < 1).le, ↓reduceIte]
    exact hz'T
  · rw [extU_eq_of_one_le ω hy_eq.ge] at hz₀U
    have ht0 : clamp01 (y.1 - 1) = 0 := by
      rw [hy_eq, sub_self]; exact clamp01_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩
    rw [ht0, sub_zero, one_mul, add_zero, Icc_self] at hz₀U
    rcases hz₀U with ⟨hz₀1, hz₀2⟩
    rw [mem_singleton_iff] at hz₀1
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun y' hy' ↦ ?_⟩
    have hy'1 : |y'.1 - 1| < min δ (1 / 4) := by
      have h1 : dist y'.1 y.1 ≤ dist y' y := le_max_left _ _
      rw [hy_eq, Real.dist_eq] at h1
      exact h1.trans_lt (Metric.mem_ball.mp hy')
    have hy'gt : 3 / 4 < y'.1 := by linarith [(abs_lt.mp hy'1).1, min_le_right δ (1 / 4)]
    rcases le_total y'.1 1 with hy'le | hy'ge
    · have hcl1 : (clampR2 y').1.1 = y'.1 := by
        dsimp only [clampR2]
        exact clamp01_eq_of_mem_Icc ⟨by linarith, hy'le⟩
      have hω_lt : vitaliVal ω < 3 / 4 := lt_of_le_of_lt (vitaliVal_mem ω).2 (by norm_num)
      have hcl_ne : (clampR2 y').1.1 ≠ vitaliVal ω := by linarith
      refine ⟨((y'.1 + vitaliVal ω) / 2, z₀.2), ?_, hball (Metric.mem_ball.mpr ?_)⟩
      · dsimp only [extU]
        simp only [hy'le, ↓reduceIte]
        rw [phiOp_eq_of_ne hcl_ne, hcl1]
        exact ⟨rfl, hz₀2⟩
      · rw [Prod.dist_eq, hz₀1, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have heq : (y'.1 + vitaliVal ω) / 2 - (1 + vitaliVal ω) / 2 = (y'.1 - 1) / 2 := by ring
        have hlt : |(y'.1 - 1) / 2| < δ := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hy'1.trans_le (min_le_left δ (1 / 4))]
        exact max_lt (heq ▸ hlt) hδ
    · let t' := clamp01 (y'.1 - 1)
      have ht'0 : 0 ≤ t' := (clamp01_mem_Icc _).1
      have ht'lt : t' < δ := by
        have hle : t' ≤ y'.1 - 1 := by
          dsimp only [t', clamp01]
          exact max_le (by linarith) (min_le_right _ _)
        linarith [(abs_lt.mp hy'1).2, min_le_left δ (1 / 4)]
      refine ⟨((1 - t') * ((1 + vitaliVal ω) / 2), z₀.2), ?_, hball (Metric.mem_ball.mpr ?_)⟩
      · rw [extU_eq_of_one_le ω hy'ge]
        exact ⟨⟨le_rfl, le_add_of_nonneg_right ht'0⟩, hz₀2⟩
      · rw [Prod.dist_eq, hz₀1, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have heq : (1 - t') * ((1 + vitaliVal ω) / 2) - (1 + vitaliVal ω) / 2 =
            -t' * ((1 + vitaliVal ω) / 2) := by ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg ht'0]
        rcases vitaliVal_mem_Icc ω with ⟨hω0, hω1⟩
        have hm1 : |(1 + vitaliVal ω) / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        have hmul : t' * |(1 + vitaliVal ω) / 2| ≤ t' * 1 :=
          mul_le_mul_of_nonneg_left hm1 ht'0
        exact max_lt (by linarith) hδ
  · rw [extU_eq_of_one_le ω hy_gt.le] at hz₀U
    rcases hz₀U with ⟨⟨hz_lo, hz_hi⟩, hz₀2⟩
    let t := clamp01 (y.1 - 1)
    let m : ℝ := (1 + vitaliVal ω) / 2
    have ht_pos : 0 < t := by
      dsimp only [t, clamp01]
      exact lt_max_of_lt_right (lt_min zero_lt_one (sub_pos.mpr hy_gt))
    let s : ℝ := (z₀.1 - (1 - t) * m) / t
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hz_lo) ht_pos.le
    have hz_hi' : z₀.1 - (1 - t) * m ≤ t := by
      dsimp only [m, t] at hz_hi ⊢
      linarith
    have hs1 : s ≤ 1 := (div_le_one ht_pos).mpr hz_hi'
    have hz₀_eq : (1 - t) * m + s * t = z₀.1 := by
      dsimp only [s]
      field_simp
      ring
    let p : R2 → R2 := fun u ↦
      ((1 - clamp01 (u.1 - 1)) * m + s * clamp01 (u.1 - 1), z₀.2)
    have hp_cont : Continuous p :=
      (((continuous_const.sub (continuous_clamp01.comp (continuous_fst.sub continuous_const))).mul
        continuous_const).add (continuous_const.mul
        (continuous_clamp01.comp (continuous_fst.sub continuous_const)))).prodMk continuous_const
    have hp_y : p y = z₀ := Prod.ext hz₀_eq rfl
    have hopen : IsOpen ({u : R2 | 1 < u.1} ∩ p ⁻¹' Metric.ball z₀ δ) :=
      (isOpen_lt continuous_const continuous_fst).inter
        (Metric.isOpen_ball.preimage hp_cont)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen y ⟨hy_gt, hp_y ▸ Metric.mem_ball_self hδ⟩
    refine ⟨r, hr, fun y' hy' ↦ ?_⟩
    obtain ⟨hy'1, hy'B⟩ := hsub hy'
    refine ⟨p y', ?_, hball hy'B⟩
    rw [extU_eq_of_one_le ω (hy'1 : 1 < y'.1).le]
    have ht'0 : 0 ≤ clamp01 (y'.1 - 1) := (clamp01_mem_Icc _).1
    change (((1 - clamp01 (y'.1 - 1)) * m + s * clamp01 (y'.1 - 1), z₀.2).1 ∈ Icc _ _ ∧ _)
    refine ⟨⟨?_, ?_⟩, hz₀2⟩
    · dsimp only [m]
      nlinarith
    · dsimp only [m]
      nlinarith

private lemma extU_isRandomOperator : IsRandomOperator extU := isRandomOperator_iff.mpr fun y ↦ by
  rcases le_or_gt y.1 1 with hy1 | hy1
  · have heq : (fun ω : VitaliSpace ↦ extU ω y) = fun ω ↦ phiOp ω (clampR2 y) := by
      ext ω z
      simp only [extU, hy1, ↓reduceIte]
    rw [heq]
    exact (isRandomOperator_iff.mp phiOp_isRandomOperator) (clampR2 y)
  · refine isEffrosMeasurable_of_vitaliI_isOpen fun W hW ↦ ?_
    rw [Metric.isOpen_iff]
    rintro ω ⟨z, hzU, hzW⟩
    have heq_ω : vitaliVal (vitaliFromI ω) = (ω : ℝ) := vitaliVal_fromI ω
    rw [extU_eq_of_one_le (vitaliFromI ω) hy1.le] at hzU
    rcases hzU with ⟨⟨hz_lo, hz_hi⟩, hz2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW z hzW
    let t := clamp01 (y.1 - 1)
    have ht_lt1 : 0 ≤ 1 - t := sub_nonneg.mpr (clamp01_mem_Icc _).2
    have ht_pos : 0 < t := by
      dsimp only [t, clamp01]
      exact lt_max_of_lt_right (lt_min zero_lt_one (sub_pos.mpr hy1))
    let s : ℝ := (z.1 - (1 - t) * ((1 + (ω : ℝ)) / 2)) / t
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (heq_ω ▸ hz_lo)) ht_pos.le
    have hz_hi' : z.1 - (1 - t) * ((1 + (ω : ℝ)) / 2) ≤ t := by
      rw [heq_ω] at hz_hi
      dsimp only [t] at hz_hi ⊢
      linarith
    have hs1 : s ≤ 1 := (div_le_one ht_pos).mpr hz_hi'
    have hz_eq : (1 - t) * ((1 + (ω : ℝ)) / 2) + s * t = z.1 := by
      dsimp only [s]; field_simp; ring
    refine ⟨δ, hδ, fun ω' hω' ↦
      ⟨((1 - t) * ((1 + (ω' : ℝ)) / 2) + s * t, z.2), ?_, hball (Metric.mem_ball.mpr ?_)⟩⟩
    · rw [extU_eq_of_one_le (vitaliFromI ω') hy1.le, vitaliVal_fromI ω']
      change (((1 - t) * ((1 + (ω' : ℝ)) / 2) + s * t, z.2).1 ∈ Icc _ _ ∧ _)
      refine ⟨⟨?_, ?_⟩, hz2⟩
      · dsimp only
        change (1 - t) * ((1 + (ω' : ℝ)) / 2) ≤ (1 - t) * ((1 + (ω' : ℝ)) / 2) + s * t
        nlinarith
      · dsimp only
        change (1 - t) * ((1 + (ω' : ℝ)) / 2) + s * t ≤
          (1 - t) * ((1 + (ω' : ℝ)) / 2) + t
        nlinarith
    · rw [Prod.dist_eq, ← hz_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hdiff : ((1 - t) * ((1 + (ω' : ℝ)) / 2) + s * t) -
          ((1 - t) * ((1 + (ω : ℝ)) / 2) + s * t) =
          (1 - t) * (((ω' : ℝ) - (ω : ℝ)) / 2) := by ring
      have hlt : |(ω' : ℝ) - (ω : ℝ)| < δ := Metric.mem_ball.mp hω'
      have hbound : |(1 - t) * (((ω' : ℝ) - (ω : ℝ)) / 2)| < δ := by
        rw [abs_mul, abs_of_nonneg ht_lt1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (1 - t) * (|(ω' : ℝ) - (ω : ℝ)| / 2) ≤ 1 * (|(ω' : ℝ) - (ω : ℝ)| / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      exact max_lt (hdiff ▸ hbound) hδ

/-- **Closed-values lower-section counterexample**: there exist a complete finite measure space
$(\Omega, \mu)$, the compact convex separable subset $E = [0, 1]^2 \subseteq \mathbb{R}^2$, and a
nonempty closed-valued correspondence $T : \Omega \times E \to 2^X$ whose lower section
correspondence $U(\omega, x) = (T(\omega, \cdot))^{-1}(x)$ is lower semicontinuous, condensing on
$X$, nonempty closed convex valued, and measurable in $\omega$, yet $T$ admits no random fixed
point. -/
theorem exists_closedValues_lsc_condensing_lowerSection_no_randomFixedPoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsFiniteMeasure μ) (_ : μ.IsComplete) (X : Type)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (E : Set X) (T : Ω → E → Set X),
      Nonempty Ω ∧ E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧ SeparableSpace E ∧
        (∀ ω, HasNonemptyValues (T ω)) ∧ (∀ ω, HasClosedValues (T ω)) ∧
        (∀ ω x, ((↑) : E → X) '' SetValuedMap.inv (T ω) x ⊆ E) ∧
        IsRandomOperator (fun ω (x : X) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x) ∧
        (∀ x : X, MeasureTheory.IsEffrosMeasurable (fun ω ↦ SetValuedMap.inv (T ω) x)) ∧
        IsLowerSemicontinuousRandomOperator
          (fun ω (x : X) ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x) ∧
        IsCondensingRandomOperator
          (fun ω (x : ↥(Set.univ : Set X)) ↦
            ((↑) : E → X) '' SetValuedMap.inv (T ω) (x : X)) ∧
        (∀ ω, HasNonemptyValues (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x)) ∧
        (∀ ω, HasClosedValues (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x)) ∧
        (∀ ω, HasConvexValues (fun x : X ↦ ((↑) : E → X) '' SetValuedMap.inv (T ω) x)) ∧
        ¬ ∃ ξ : Ω → E, IsRandomFixedPoint E T ξ := by
  refine ⟨VitaliSpace, inferInstance, vitaliMeasure, isFiniteMeasure_vitaliMeasure,
    isComplete_vitaliMeasure, R2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, unitSquare, invT, vitaliSpace_nonempty, unitSquare_nonempty,
    unitSquare_isClosed, unitSquare_convex, inferInstance, invT_nonempty, invT_closed, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω x
    rw [extU_eq_image_inv]
    exact extU_subset ω x
  · refine isRandomOperator_iff.mpr fun x ↦ ?_
    simp only [extU_eq_image_inv]
    exact (isRandomOperator_iff.mp extU_isRandomOperator) x
  · intro x
    refine MeasureTheory.isEffrosMeasurable_iff.mpr fun W hW ↦ ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    have heq : SetValuedMap.preimage (fun ω ↦ SetValuedMap.inv (invT ω) x)
        (((↑) : unitSquare → R2) ⁻¹' V) = SetValuedMap.preimage (fun ω ↦ extU ω x) V := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, mem_preimage,
        SetValuedMap.mem_inv_iff, invT, mem_ofPred_eq]
      exact ⟨fun ⟨e, heU, heV⟩ ↦ ⟨(e : R2), heU, heV⟩,
        fun ⟨y, hyU, hyV⟩ ↦ ⟨⟨y, extU_subset ω x hyU⟩, hyU, hyV⟩⟩
    rw [heq]
    exact MeasureTheory.isEffrosMeasurable_iff.mp
      ((isRandomOperator_iff.mp extU_isRandomOperator) x) V hV
  · refine isLowerSemicontinuousRandomOperator_iff.mpr fun ω ↦ ?_
    simpa only [extU_eq_image_inv] using extU_lsc ω
  · refine isCondensingRandomOperator_iff.mpr fun ω ↦
      isCondensingCorrespondence_iff.mpr fun C hC_pos ↦ ?_
    have himg : SetValuedMap.image
        (fun x : ↥(univ : Set R2) ↦ ((↑) : unitSquare → R2) '' SetValuedMap.inv (invT ω) (x : R2))
        C ⊆ unitSquare := by
      rintro y hy
      obtain ⟨x, _, hyx⟩ := SetValuedMap.mem_image_iff.mp hy
      rw [extU_eq_image_inv] at hyx
      exact extU_subset ω (x : R2) hyx
    have htb : TotallyBounded (SetValuedMap.image
        (fun x : ↥(univ : Set R2) ↦ ((↑) : unitSquare → R2) '' SetValuedMap.inv (invT ω) (x : R2))
        C) := unitSquare_isCompact.totallyBounded.subset himg
    rwa [Metric.eKuratowskiMeasure_eq_zero_iff.mpr htb]
  · intro ω
    refine hasNonemptyValues_iff.mpr fun x ↦ ?_
    rw [extU_eq_image_inv]
    exact extU_nonempty ω x
  · intro ω
    refine hasClosedValues_iff.mpr fun x ↦ ?_
    rw [extU_eq_image_inv]
    exact extU_closed ω x
  · intro ω
    refine hasConvexValues_iff.mpr fun x ↦ ?_
    rw [extU_eq_image_inv]
    exact extU_convex ω x
  · rintro ⟨ξ, hξ⟩
    obtain ⟨hξ_meas, hξ_fix⟩ := isRandomFixedPoint_iff.mp hξ
    have hphi_fix : IsRandomFixedPoint unitSquare phiOp ξ := by
      refine isRandomFixedPoint_iff.mpr ⟨hξ_meas, fun ω ↦ ?_⟩
      have hmem : (ξ ω : R2) ∈ invT ω (ξ ω) := hξ_fix ω
      have h1 : (ξ ω).1.1 ≤ 1 := (ξ ω).2.1.2
      simp only [invT, mem_ofPred_eq, extU, h1, ↓reduceIte, clampR2_eq_of_mem (ξ ω).2] at hmem
      exact hmem
    exact phiOp_no_randomFixedPoint ⟨ξ, hphi_fix⟩

end Theorem32Counterexample

end Papers.arxiv_1507_02950
