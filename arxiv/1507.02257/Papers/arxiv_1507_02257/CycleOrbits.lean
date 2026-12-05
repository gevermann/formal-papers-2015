module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Poincare Extension of
   Moebius Transformations", arXiv:1507.02257, https://arxiv.org/abs/1507.02257, DOI:
   https://doi.org/10.1080/17476933.2016.1250399. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02257.MoebiusClassification
public import Papers.arxiv_1507_02257.GeometricExtension

import Mathlib.Tactic.Group

/-!
# Homogeneous Cycle Space, Orbit Uniqueness, and Two-Interval EPH Dichotomy

This module formalizes Section 6 (the homogeneous space of non-degenerate oriented cycles and
Lemma 13 on orbit intersection uniqueness) and the Section 7 two-interval concluding dichotomy of
Vladimir V. Kisil, "Poincaré Extension of Möbius Transformations" (`arXiv:1507.02257`), in Lean
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».IsNormalizedCycle`, `Papers.«arxiv-1507.02257».OrientedCycle`,
  `Papers.«arxiv-1507.02257».pslConjMat`, `Papers.«arxiv-1507.02257».cycleSpaceEquiv`,
  `Papers.«arxiv-1507.02257».sl2CycleSpaceEquiv`: normalized non-degenerate cycles
  `M.trace = 0 ∧ M.det = -1`, transitive $\mathrm{SL}(2, \mathbb{R})$ conjugation, the
  $\mathrm{SL}(2, \mathbb{R})$ stabilizer discrepancy `-1 ∉ subgroupAPrime`, and the exact
  equivariant bijections `PSL(2, ℝ) ⧸ pslSubgroupH 1 ≃ OrientedCycle` and
  `SL(2, ℝ) ⧸ subgroupHFull 1 ≃ OrientedCycle`.
* `Papers.«arxiv-1507.02257».orbit_uniqueness_subgroupAPrime_counterexample`: counterexample to
  unrepaired Lemma 13 on `SL(2, ℝ) ⧸ subgroupAPrime` where `subgroupA` and `subgroupN` orbits
  share infinitely many points (including 3 distinct points) yet do not coincide.
* `Papers.«arxiv-1507.02257».eph_conic_inter_at_most_two`: sharp quadratic intersection bound
  (`≤ 2` common points) for two non-proportional cycles, vertical-axis parabolas, and
  non-degenerate equilateral hyperbolas.
* `Papers.«arxiv-1507.02257».orbit_eq_of_three_inter_quotient_conj_subgroupK`: sharp repaired
  orbit and subgroup uniqueness theorem on `SL(2, ℝ) ⧸ H` for any subgroup `H` conjugate to
  `subgroupK`.
* `Papers.«arxiv-1507.02257».orthogonal_cycles_parabolic_vertical_indeterminacy`,
  `Papers.«arxiv-1507.02257».non_orthogonal_pair_admits_all_eph_extensions`: Section 7 two-interval
  indeterminacy for real-line-orthogonal parabolic cycles and explicit non-orthogonal pair admitting
  solutions in all three EPH geometries.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 6, homogeneous cycle space (lines 1324–1328):
  `IsNormalizedCycle`, `OrientedCycle`, `isNormalizedCycle_pos_smul_cycleMat`,
  `sl2_transitive_on_isNormalizedCycle`, `sl2_stabilizer_cycleMat_neg_one_one`,
  `cycleMat_neg_one_one_stabilizer_counterexample`, `pslConjMat`,
  `psl_stabilizer_cycleMat_neg_one_one`, `cycleSpaceEquiv`, `sl2CycleSpaceEquiv`.
* Section 6, Lemma 13 (lines 1329–1346):
  `orbit_uniqueness_subgroupAPrime_counterexample`, `eph_conic_inter_at_most_two`,
  `orbit_eq_of_three_inter_quotient_conj_subgroupK`.
* Section 7, concluding two-interval dichotomy (lines 1616–1629):
  `orthogonal_cycles_parabolic_vertical_indeterminacy`,
  `non_orthogonal_pair_admits_all_eph_extensions`.

## Formalization notes

* Section 6 (lines 1324–1328 of `poincare-extension.tex` in `arXiv:1507.02257`): in
  $\mathrm{SL}(2, \mathbb{R})$, the stabilizer of `cycleMat (-1) 1` is `subgroupHFull 1 = {±1} × A'`
  rather than `subgroupAPrime` (`cycleMat_neg_one_one_stabilizer_counterexample`); passing to
  $\mathrm{PSL}(2, \mathbb{R})$ identifies the stabilizer with `pslSubgroupH 1` (`cycleSpaceEquiv`).
* Section 6, Lemma 13 (lines 1329–1346): for `H = subgroupAPrime`
  (and `subgroupN`, `subgroupNPrime`), orbits of distinct one-parameter subgroups in `SL(2, ℝ) ⧸ H`
  can share infinitely many points (e.g. a proper open ray) without coinciding
  (`orbit_uniqueness_subgroupAPrime_counterexample`). The elliptic case `H ~ subgroupK` holds
  unconditionally (`orbit_eq_of_three_inter_quotient_conj_subgroupK`). See
  `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Homogeneous Space of Non-Degenerate Oriented Cycles -/

/-- Normalization predicate `M.trace = 0 ∧ M.det = -1` selecting one normalized matrix
representative per non-degenerate oriented cycle `cycleMat x y` (`x ≠ y`). -/
def IsNormalizedCycle (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.trace = 0 ∧ M.det = -1

theorem isNormalizedCycle_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNormalizedCycle M = (M.trace = 0 ∧ M.det = -1) := by rfl

@[simp, grind =] theorem isNormalizedCycle_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNormalizedCycle M ↔ M.trace = 0 ∧ M.det = -1 := Iff.rfl

/-- Set of normalized non-degenerate oriented cycle matrices `{M | M.trace = 0 ∧ M.det = -1}`. -/
def OrientedCycle : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {M : Matrix (Fin 2) (Fin 2) ℝ | IsNormalizedCycle M}

theorem orientedCycle_def :
    OrientedCycle = {M : Matrix (Fin 2) (Fin 2) ℝ | IsNormalizedCycle M} := by rfl

@[simp, grind =] theorem mem_orientedCycle_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ∈ OrientedCycle ↔ IsNormalizedCycle M := Iff.rfl

/-- Explicit matrix form of the base cycle `cycleMat (-1) 1 = [[0, 1], [1, 0]]`. -/
theorem cycleMat_neg_one_one_eq :
    cycleMat (-1) 1 = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The base cycle `cycleMat (-1) 1` satisfies `IsNormalizedCycle`. -/
theorem isNormalizedCycle_cycleMat_neg_one_one : IsNormalizedCycle (cycleMat (-1) 1) := by
  rw [isNormalizedCycle_iff, trace_cycleMat, det_cycleMat]; norm_num

/-- Every non-degenerate cycle `cycleMat x y` (`x ≠ y`) normalizes via the positive scalar
`2 / |x - y|` to a matrix satisfying `IsNormalizedCycle`. -/
theorem isNormalizedCycle_pos_smul_cycleMat {x y : ℝ} (hxy : x ≠ y) :
    0 < 2 / |x - y| ∧ IsNormalizedCycle ((2 / |x - y|) • cycleMat x y) := by
  have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  refine ⟨div_pos two_pos habs, ?_⟩
  rw [isNormalizedCycle_iff, Matrix.trace_smul, trace_cycleMat, smul_zero, Matrix.det_smul,
    Fintype.card_fin, det_cycleMat]
  refine ⟨rfl, ?_⟩
  have hsq : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs (x - y)
  field_simp [habs.ne']; linarith

/-- Conjugation by `g : SL(2, ℝ)` preserves `IsNormalizedCycle`. -/
theorem isNormalizedCycle_sl2_conj (g : SL(2, ℝ)) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsNormalizedCycle M) :
    IsNormalizedCycle
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * M * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hinv : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [isNormalizedCycle_iff] at hM ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul, hM.1]
  · rw [Matrix.det_mul, Matrix.det_mul, g.2, (g⁻¹).2, mul_one, one_mul, hM.2]

private lemma exists_sl2_conj_cycleMat_neg_one_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsNormalizedCycle M) :
    ∃ g : SL(2, ℝ),
      (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = M := by
  obtain ⟨htr, hdet⟩ := (isNormalizedCycle_iff M).mp hM
  have h11 : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linarith
  have hprod : M 0 1 * M 1 0 = 1 - M 0 0 ^ 2 := by
    rw [Matrix.det_fin_two, h11] at hdet; linear_combination -hdet
  have mk_from (u w v z : ℝ) (huz : u * z = 1 + M 0 0) (hwv : w * v = 1 - M 0 0)
      (huw : u * w = M 0 1) (hvz : v * z = M 1 0) :
      ∃ g : SL(2, ℝ),
        (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = M := by
    let a := (u + w) / 2
    let b := (u - w) / 2
    let c := (v - z) / 2
    let d := (v + z) / 2
    have hdet_g : a * d - b * c = 1 := by
      dsimp only [a, b, c, d]
      linear_combination (huz + hwv) / 2
    let g : SL(2, ℝ) := ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact hdet_g⟩
    refine ⟨g, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, cycleMat_neg_one_one_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (huz - hwv) / 2
    · linear_combination huw
    · linear_combination hvz
    · linear_combination -(huz - hwv) / 2 - h11
  by_cases h00 : 1 + M 0 0 = 0
  · have hM00 : M 0 0 = -1 := by linarith
    have hM01M10 : M 0 1 * M 1 0 = 0 := by rw [hM00] at hprod; linarith
    rcases mul_eq_zero.mp hM01M10 with h01 | h10
    · exact mk_from 0 2 1 (M 1 0) (by linarith) (by linarith) (by simp [h01]) (by ring)
    · exact mk_from (M 0 1 / 2) 2 1 0 (by linarith) (by linarith) (by ring) (by simp [h10])
  · exact mk_from 1 (M 0 1) (M 1 0 / (1 + M 0 0)) (1 + M 0 0) (by ring)
      (by field_simp [h00]; linear_combination hprod) (by ring)
      (by field_simp [h00])

/-- `SL(2, ℝ)` acts transitively by conjugation on the space of normalized non-degenerate cycles. -/
theorem sl2_transitive_on_isNormalizedCycle {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : IsNormalizedCycle M₁) (h₂ : IsNormalizedCycle M₂) :
    ∃ g : SL(2, ℝ),
      (g : Matrix (Fin 2) (Fin 2) ℝ) * M₁ * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = M₂ := by
  obtain ⟨g₁, hg₁⟩ := exists_sl2_conj_cycleMat_neg_one_one h₁
  obtain ⟨g₂, hg₂⟩ := exists_sl2_conj_cycleMat_neg_one_one h₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  have h1 : ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M₁ * (g₁ : Matrix (Fin 2) (Fin 2) ℝ) =
      cycleMat (-1) 1 := by
    rw [← hg₁]
    have hl : ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        (g₁ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
      (g₁ : Matrix (Fin 2) (Fin 2) ℝ), hl, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, inv_inv,
    Matrix.SpecialLinearGroup.coe_mul]
  calc (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * ((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M₁ *
        ((g₁ : Matrix (Fin 2) (Fin 2) ℝ) * ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      = (g₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          (((g₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M₁ *
            (g₁ : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by simp only [Matrix.mul_assoc]
    _ = (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          ((g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by rw [h1]
    _ = M₂ := hg₂

/-- In `SL(2, ℝ)`, the conjugation stabilizer of `cycleMat (-1) 1` is `subgroupHFull 1`,
not `subgroupAPrime`. -/
theorem sl2_stabilizer_cycleMat_neg_one_one :
    {g : SL(2, ℝ) |
      (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = cycleMat (-1) 1} =
      (subgroupHFull 1 : Set SL(2, ℝ)) := by
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_subgroupHFull_iff, one_mul]
  have hinv : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  constructor
  · intro h
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 =
        cycleMat (-1) 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1
          = (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
              (((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                (g : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hinv, Matrix.mul_one]
        _ = cycleMat (-1) 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [← Matrix.mul_assoc, h]
    rw [cycleMat_neg_one_one_eq] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    have h01 := congrFun (congrFun hmul 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero, zero_mul, one_mul] at h00 h01
    exact ⟨h01, h00⟩
  · rintro ⟨h00, h01⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, cycleMat_neg_one_one_eq]
    have hdet : g 1 1 ^ 2 - g 1 0 ^ 2 = 1 := by
      have h := g.2; rw [Matrix.det_fin_two, h00, h01] at h; linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
    · ring
    · linear_combination hdet
    · linear_combination hdet
    · ring

/-- Discrepancy witness in `SL(2, ℝ)`: `-1` fixes `cycleMat (-1) 1` under conjugation yet does
not lie in `subgroupAPrime`. -/
theorem cycleMat_neg_one_one_stabilizer_counterexample :
    ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
        (((-1 : SL(2, ℝ))⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = cycleMat (-1) 1 ∧
      (-1 : SL(2, ℝ)) ∉ subgroupAPrime := by
  refine ⟨?_, ?_⟩
  · have hm : (-1 : SL(2, ℝ)) ∈ subgroupHFull 1 := by
      rw [mem_subgroupHFull_iff]; simp
    have hmem : (-1 : SL(2, ℝ)) ∈ (subgroupHFull 1 : Set SL(2, ℝ)) := hm
    rw [← sl2_stabilizer_cycleMat_neg_one_one] at hmem
    exact hmem
  · intro hmem
    rw [mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos] at hmem
    have hpos : (0 : ℝ) < ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := hmem.2
    norm_num at hpos

/-- Well-defined conjugation action `γ ↦ g * M * g⁻¹` of `γ : PSL(2, ℝ)` on `2 × 2` matrices. -/
noncomputable def pslConjMat (γ : PSL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Quotient.liftOn' γ
    (fun g : SL(2, ℝ) ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) * M * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
    fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ Subgroup.center SL(2, ℝ) := QuotientGroup.leftRel_apply.mp hab
      have hcenter : (a⁻¹ * b : SL(2, ℝ)) = 1 ∨ (a⁻¹ * b : SL(2, ℝ)) = -1 := by
        set k : SL(2, ℝ) := a⁻¹ * b
        have h := Subgroup.mem_center_iff.mp hmem ⟨Matrix.of ![![1, 1], ![0, 1]],
          by norm_num [Matrix.det_fin_two]⟩
        have h' := Subgroup.mem_center_iff.mp hmem ⟨Matrix.of ![![1, 0], ![1, 1]],
          by norm_num [Matrix.det_fin_two]⟩
        have hc : Matrix.of ![![(1 : ℝ), 1], ![0, 1]] * (k : Matrix (Fin 2) (Fin 2) ℝ) =
            (k : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![(1 : ℝ), 1], ![0, 1]] :=
          congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) h
        have hc' : Matrix.of ![![(1 : ℝ), 0], ![1, 1]] * (k : Matrix (Fin 2) (Fin 2) ℝ) =
            (k : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![(1 : ℝ), 0], ![1, 1]] :=
          congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) h'
        have h01 := congrFun (congrFun hc 0) 1
        have h10 := congrFun (congrFun hc' 0) 0
        have h00 := congrFun (congrFun hc 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00
        have hdet : k 0 0 ^ 2 = 1 := by
          have hd := k.2
          rw [Matrix.det_fin_two] at hd
          have h11 : k 1 1 = k 0 0 := by linarith
          have h01' : k 0 1 = 0 := by linarith
          have h10' : k 1 0 = 0 := by linarith
          rw [h11, h01', h10'] at hd; linarith
        rcases sq_eq_one_iff.mp hdet with h1 | hm1
        · left; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
        · right; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
      rcases hcenter with h1 | hm1
      · have heq : b = a := by
          have h : a * (a⁻¹ * b) = a * 1 := congrArg (a * ·) h1
          simpa [mul_assoc] using h
        rw [heq]
      · have heq : b = -a := by
          have h : a * (a⁻¹ * b) = a * (-1) := congrArg (a * ·) hm1
          simpa [mul_assoc] using h
        rw [heq]
        have hneg :
            ((-a : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = -(a : Matrix (Fin 2) (Fin 2) ℝ) :=
          rfl
        have hneginv : (((-a)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            -((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [inv_neg]; rfl
        rw [hneg, hneginv, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

@[simp, grind =] theorem pslConjMat_mk (g : SL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    pslConjMat (g : PSL(2, ℝ)) M =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * M * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

@[simp, grind =] theorem pslConjMat_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    pslConjMat (1 : PSL(2, ℝ)) M = M := by
  rw [← QuotientGroup.mk_one, pslConjMat_mk]; simp

@[simp, grind =] theorem pslConjMat_mul (γ₁ γ₂ : PSL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    pslConjMat (γ₁ * γ₂) M = pslConjMat γ₁ (pslConjMat γ₂ M) := by
  induction γ₁ using QuotientGroup.induction_on with | H g₁ =>
  induction γ₂ using QuotientGroup.induction_on with | H g₂ =>
  change pslConjMat ((g₁ * g₂ : SL(2, ℝ)) : PSL(2, ℝ)) M = _
  rw [pslConjMat_mk, pslConjMat_mk, pslConjMat_mk, Matrix.SpecialLinearGroup.coe_mul,
    _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_assoc]

/-- `pslConjMat γ` preserves `IsNormalizedCycle`. -/
theorem isNormalizedCycle_pslConjMat (γ : PSL(2, ℝ)) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsNormalizedCycle M) : IsNormalizedCycle (pslConjMat γ M) := by
  induction γ using QuotientGroup.induction_on with | H g =>
  rw [pslConjMat_mk]; exact isNormalizedCycle_sl2_conj g hM

/-- In `PSL(2, ℝ)`, the conjugation stabilizer of `cycleMat (-1) 1` is `pslSubgroupH 1`. -/
theorem psl_stabilizer_cycleMat_neg_one_one :
    {γ : PSL(2, ℝ) | pslConjMat γ (cycleMat (-1) 1) = cycleMat (-1) 1} =
      (pslSubgroupH 1 : Set PSL(2, ℝ)) := by
  ext γ
  induction γ using QuotientGroup.induction_on with | H g =>
  simp only [Set.mem_ofPred_eq, pslConjMat_mk, SetLike.mem_coe, pslSubgroupH_def,
    Subgroup.mem_map, QuotientGroup.mk'_apply, subgroupH_one]
  constructor
  · intro hg
    have hmem : g ∈ subgroupHFull 1 := by
      have h : g ∈ (subgroupHFull 1 : Set SL(2, ℝ)) := by
        rw [← sl2_stabilizer_cycleMat_neg_one_one]; exact hg
      exact h
    obtain ⟨h00, h01⟩ : g 0 0 = g 1 1 ∧ g 0 1 = 1 * g 1 0 := mem_subgroupHFull_iff.mp hmem
    rw [one_mul] at h01
    rcases lt_or_gt_of_ne (show g 0 0 ≠ 0 from fun h0 ↦ by
        have hd := g.2
        rw [Matrix.det_fin_two, h00, h01] at hd
        have h11 : g 1 1 = 0 := h00.symm.trans h0
        rw [h11] at hd
        nlinarith [sq_nonneg (g 1 0)]) with hneg | hpos
    · refine ⟨-g, mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mpr
        ⟨⟨by simp [h00], by simp [h01]⟩, by simpa using neg_pos.mpr hneg⟩, ?_⟩
      exact Matrix.ProjectiveSpecialLinearGroup.mk_neg g
    · exact ⟨g, mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mpr ⟨hmem, hpos⟩, rfl⟩
  · rintro ⟨a, ha, hmk⟩
    have ha' : a ∈ subgroupHFull 1 := (mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mp ha).1
    have hstab : pslConjMat (a : PSL(2, ℝ)) (cycleMat (-1) 1) = cycleMat (-1) 1 := by
      rw [pslConjMat_mk]
      have h : a ∈ (subgroupHFull 1 : Set SL(2, ℝ)) := ha'
      rw [← sl2_stabilizer_cycleMat_neg_one_one] at h
      exact h
    rw [← pslConjMat_mk, ← hmk, hstab]

/-- Explicit `PSL(2, ℝ)`-equivariant bijection between `PSL(2, ℝ) ⧸ pslSubgroupH 1` and the
homogeneous space of normalized non-degenerate cycles `{M // IsNormalizedCycle M}`. -/
noncomputable def cycleSpaceEquiv :
    (PSL(2, ℝ) ⧸ pslSubgroupH 1) ≃ {M : Matrix (Fin 2) (Fin 2) ℝ // IsNormalizedCycle M} :=
  Equiv.ofBijective
    (Quotient.lift (fun γ : PSL(2, ℝ) ↦
      ⟨pslConjMat γ (cycleMat (-1) 1),
        isNormalizedCycle_pslConjMat γ isNormalizedCycle_cycleMat_neg_one_one⟩) fun a b hab ↦ by
      apply Subtype.ext
      have hmem : a⁻¹ * b ∈ pslSubgroupH 1 := QuotientGroup.leftRel_apply.mp hab
      have hstab : pslConjMat (a⁻¹ * b) (cycleMat (-1) 1) = cycleMat (-1) 1 := by
        have h : a⁻¹ * b ∈ (pslSubgroupH 1 : Set PSL(2, ℝ)) := hmem
        rw [← psl_stabilizer_cycleMat_neg_one_one] at h
        exact h
      calc pslConjMat a (cycleMat (-1) 1)
          = pslConjMat a (pslConjMat (a⁻¹ * b) (cycleMat (-1) 1)) := by rw [hstab]
        _ = pslConjMat (a * (a⁻¹ * b)) (cycleMat (-1) 1) := by rw [← pslConjMat_mul]
        _ = pslConjMat b (cycleMat (-1) 1) := by rw [mul_inv_cancel_left])
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using QuotientGroup.induction_on with | H a =>
      induction q₂ using QuotientGroup.induction_on with | H b =>
      apply QuotientGroup.eq.mpr
      have hconj : pslConjMat (a⁻¹ * b) (cycleMat (-1) 1) = cycleMat (-1) 1 := by
        have hval : pslConjMat a (cycleMat (-1) 1) = pslConjMat b (cycleMat (-1) 1) :=
          congrArg Subtype.val hq
        rw [pslConjMat_mul, ← hval, ← pslConjMat_mul, inv_mul_cancel, pslConjMat_one]
      have h : a⁻¹ * b ∈ (pslSubgroupH 1 : Set PSL(2, ℝ)) := by
        rw [← psl_stabilizer_cycleMat_neg_one_one]; exact hconj
      exact h,
     fun ⟨M, hM⟩ ↦ by
      obtain ⟨g, hg⟩ :=
        sl2_transitive_on_isNormalizedCycle isNormalizedCycle_cycleMat_neg_one_one hM
      exact ⟨QuotientGroup.mk (g : PSL(2, ℝ)), Subtype.ext (by simpa [pslConjMat_mk] using hg)⟩⟩

@[simp, grind =] theorem cycleSpaceEquiv_mk (γ : PSL(2, ℝ)) :
    (cycleSpaceEquiv (QuotientGroup.mk γ)).1 = pslConjMat γ (cycleMat (-1) 1) := by rfl

theorem cycleSpaceEquiv_smul (γ : PSL(2, ℝ)) (q : PSL(2, ℝ) ⧸ pslSubgroupH 1) :
    (cycleSpaceEquiv (γ • q)).1 = pslConjMat γ (cycleSpaceEquiv q).1 := by
  induction q using QuotientGroup.induction_on with | H η =>
  change (cycleSpaceEquiv (QuotientGroup.mk (γ * η))).1 = _
  rw [cycleSpaceEquiv_mk, cycleSpaceEquiv_mk, pslConjMat_mul]

/-- Explicit `SL(2, ℝ)`-equivariant bijection between `SL(2, ℝ) ⧸ subgroupHFull 1` and the
homogeneous space of normalized non-degenerate cycles `{M // IsNormalizedCycle M}`. -/
noncomputable def sl2CycleSpaceEquiv :
    (SL(2, ℝ) ⧸ subgroupHFull 1) ≃ {M : Matrix (Fin 2) (Fin 2) ℝ // IsNormalizedCycle M} :=
  Equiv.ofBijective
    (Quotient.lift (fun g : SL(2, ℝ) ↦
      ⟨(g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ),
        isNormalizedCycle_sl2_conj g isNormalizedCycle_cycleMat_neg_one_one⟩) fun a b hab ↦ by
      apply Subtype.ext
      have hmem : a⁻¹ * b ∈ (subgroupHFull 1 : Set SL(2, ℝ)) := QuotientGroup.leftRel_apply.mp hab
      rw [← sl2_stabilizer_cycleMat_neg_one_one] at hmem
      change ((a⁻¹ * b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          (((a⁻¹ * b)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = cycleMat (-1) 1 at hmem
      have ha : (a : Matrix (Fin 2) (Fin 2) ℝ) *
          (((a⁻¹ * b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            (((a⁻¹ * b)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          (a : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hmem]
      rw [Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, inv_inv,
        Matrix.SpecialLinearGroup.coe_mul] at ha
      have hl : (a : Matrix (Fin 2) (Fin 2) ℝ) * ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have hcalc : (b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          ((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          (a : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc (b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
              ((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
            = ((a : Matrix (Fin 2) (Fin 2) ℝ) *
                ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
                (b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
                ((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                ((a : Matrix (Fin 2) (Fin 2) ℝ) *
                  ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
              rw [hl, Matrix.one_mul, Matrix.mul_one]
          _ = (a : Matrix (Fin 2) (Fin 2) ℝ) *
                (((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                  (b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
                  (((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                    (a : Matrix (Fin 2) (Fin 2) ℝ))) *
                ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
              simp only [Matrix.mul_assoc]
          _ = (a : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
                ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := ha
      exact hcalc.symm)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using QuotientGroup.induction_on with | H a =>
      induction q₂ using QuotientGroup.induction_on with | H b =>
      apply QuotientGroup.eq.mpr
      have hval :
          (a : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          (b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
            ((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) :=
        congrArg Subtype.val hq
      have hstab : ((a⁻¹ * b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
          (((a⁻¹ * b)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = cycleMat (-1) 1 := by
        have hl : ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (a : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, inv_inv,
          Matrix.SpecialLinearGroup.coe_mul]
        calc ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (b : Matrix (Fin 2) (Fin 2) ℝ) *
              cycleMat (-1) 1 * (((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                (a : Matrix (Fin 2) (Fin 2) ℝ))
            = ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                ((b : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
                  ((b⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
                (a : Matrix (Fin 2) (Fin 2) ℝ) := by simp only [Matrix.mul_assoc]
          _ = ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
                ((a : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
                  ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
                (a : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hval]
          _ = cycleMat (-1) 1 := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ), hl,
                Matrix.one_mul, Matrix.mul_one]
      have h : a⁻¹ * b ∈ (subgroupHFull 1 : Set SL(2, ℝ)) := by
        rw [← sl2_stabilizer_cycleMat_neg_one_one]; exact hstab
      exact h,
     fun ⟨M, hM⟩ ↦ by
      obtain ⟨g, hg⟩ :=
        sl2_transitive_on_isNormalizedCycle isNormalizedCycle_cycleMat_neg_one_one hM
      exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩

@[simp, grind =] theorem sl2CycleSpaceEquiv_mk (g : SL(2, ℝ)) :
    (sl2CycleSpaceEquiv (QuotientGroup.mk g)).1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat (-1) 1 *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

theorem sl2CycleSpaceEquiv_smul (g : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ subgroupHFull 1) :
    (sl2CycleSpaceEquiv (g • q)).1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * (sl2CycleSpaceEquiv q).1 *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction q using QuotientGroup.induction_on with | H h =>
  change (sl2CycleSpaceEquiv (QuotientGroup.mk (g * h))).1 = _
  rw [sl2CycleSpaceEquiv_mk, sl2CycleSpaceEquiv_mk, Matrix.SpecialLinearGroup.coe_mul,
    _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_assoc]

/-! ### 2. Orbit Uniqueness Counterexample on `SL(2, ℝ) ⧸ subgroupAPrime` -/

/-- Counterexample to orbit intersection uniqueness on `SL(2, ℝ) ⧸ subgroupAPrime`: for
`g₀ = [[3 / 2, 1 / 2], [1, 1]]` and `x₀ = ⟦g₀⟧`, the `subgroupA`-orbit of `x₀` is a proper subset
of the `subgroupN`-orbit of `x₀` sharing infinitely many points (including the three distinct
points `matN 0 • x₀`, `matN 1 • x₀`, `matN 2 • x₀`), while `matN (-2) • x₀` belongs to the
`subgroupN`-orbit and not the `subgroupA`-orbit. -/
theorem orbit_uniqueness_subgroupAPrime_counterexample :
    let g₀ : SL(2, ℝ) := ⟨Matrix.of ![![3 / 2, 1 / 2], ![1, 1]], by norm_num [Matrix.det_fin_two]⟩
    let x₀ : SL(2, ℝ) ⧸ subgroupAPrime := QuotientGroup.mk g₀
    (∀ t : ℝ, (matN (Real.exp (-2 * t) - 1) : SL(2, ℝ)) • x₀ = (matA t : SL(2, ℝ)) • x₀) ∧
      MulAction.orbit subgroupA x₀ ⊆ MulAction.orbit subgroupN x₀ ∧
      (matN 0 : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀ ∩ MulAction.orbit subgroupA x₀ ∧
      (matN 1 : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀ ∩ MulAction.orbit subgroupA x₀ ∧
      (matN 2 : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀ ∩ MulAction.orbit subgroupA x₀ ∧
      (matN 0 : SL(2, ℝ)) • x₀ ≠ (matN 1 : SL(2, ℝ)) • x₀ ∧
      (matN 1 : SL(2, ℝ)) • x₀ ≠ (matN 2 : SL(2, ℝ)) • x₀ ∧
      (matN 2 : SL(2, ℝ)) • x₀ ≠ (matN 0 : SL(2, ℝ)) • x₀ ∧
      (matN (-2) : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀ \ MulAction.orbit subgroupA x₀ ∧
      MulAction.orbit subgroupN x₀ ≠ MulAction.orbit subgroupA x₀ := by
  intro g₀ x₀
  have hmem_APrime (t : ℝ) :
      g₀⁻¹ * (matA t)⁻¹ * matN (Real.exp (-2 * t) - 1) * g₀ ∈ subgroupAPrime := by
    refine mem_subgroupAPrime_iff.mpr ⟨-t, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matA, coe_matN,
      coe_matAPrime, Real.cosh_neg, Real.sinh_neg, Real.cosh_eq, Real.sinh_eq]
    have hexp : Real.exp t * Real.exp (-(2 * t)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    fin_cases i <;> fin_cases j <;>
      simp [g₀, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hexp
    · linear_combination -hexp
    · linear_combination hexp
    · linear_combination hexp
  have hact_eq (t : ℝ) :
      (matN (Real.exp (-2 * t) - 1) : SL(2, ℝ)) • x₀ = (matA t : SL(2, ℝ)) • x₀ := by
    change QuotientGroup.mk (matN (Real.exp (-2 * t) - 1) * g₀) =
      QuotientGroup.mk (matA t * g₀)
    apply QuotientGroup.eq.mpr
    have hmul : (matN (Real.exp (-2 * t) - 1) * g₀)⁻¹ * (matA t * g₀) =
        (g₀⁻¹ * (matA t)⁻¹ * matN (Real.exp (-2 * t) - 1) * g₀)⁻¹ := by group
    rw [hmul]
    exact subgroupAPrime.inv_mem (hmem_APrime t)
  have hN_inj : Function.Injective (fun s : ℝ ↦ (matN s : SL(2, ℝ)) • x₀) := by
    intro s₁ s₂ hsq
    have hmem : (matN s₁ * g₀)⁻¹ * (matN s₂ * g₀) ∈ subgroupAPrime := QuotientGroup.eq.mp hsq
    have hdiag := (mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mp hmem).1.1
    have hprod : ((matN s₁ * g₀)⁻¹ * (matN s₂ * g₀) : SL(2, ℝ)) =
        g₀⁻¹ * matN (s₂ - s₁) * g₀ := by
      have hadd : (matN s₁)⁻¹ * matN s₂ = matN (s₂ - s₁) := by
        have h := matN_add (-s₁) s₂
        have hinv : (matN s₁)⁻¹ = matN (-s₁) := by
          apply inv_eq_of_mul_eq_one_left; rw [← matN_add, neg_add_cancel, matN_zero]
        rw [hinv, ← h, neg_add_eq_sub]
      calc (matN s₁ * g₀)⁻¹ * (matN s₂ * g₀)
          = g₀⁻¹ * ((matN s₁)⁻¹ * matN s₂) * g₀ := by group
        _ = g₀⁻¹ * matN (s₂ - s₁) * g₀ := by rw [hadd]
    rw [hprod] at hdiag
    have hconjN (s : ℝ) :
        ((g₀⁻¹ * matN s * g₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![1 + s, s], ![-s, 1 - s]] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have h00_eq : ((g₀⁻¹ * matN (s₂ - s₁) * g₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        ((g₀⁻¹ * matN (s₂ - s₁) * g₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := hdiag
    rw [hconjN (s₂ - s₁)] at h00_eq
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00_eq
    linarith
  have hmemN (s : ℝ) : (matN s : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀ :=
    ⟨⟨matN s, mem_subgroupN_iff.mpr ⟨s, rfl⟩⟩, rfl⟩
  have hmemA_of_gt {s : ℝ} (hs : -1 < s) :
      (matN s : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupA x₀ := by
    let t : ℝ := -Real.log (1 + s) / 2
    have h1s : 0 < 1 + s := by linarith
    have hexp : Real.exp (-2 * t) - 1 = s := by
      dsimp [t]; rw [show -2 * (-Real.log (1 + s) / 2) = Real.log (1 + s) by ring,
        Real.exp_log h1s, add_sub_cancel_left]
    refine ⟨⟨matA t, mem_subgroupA_iff.mpr ⟨t, rfl⟩⟩, ?_⟩
    change (matA t : SL(2, ℝ)) • x₀ = (matN s : SL(2, ℝ)) • x₀
    rw [← hact_eq t, hexp]
  have hsub : MulAction.orbit subgroupA x₀ ⊆ MulAction.orbit subgroupN x₀ := by
    rintro y ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨t, rfl⟩ := mem_subgroupA_iff.mp ha
    change (matA t : SL(2, ℝ)) • x₀ ∈ MulAction.orbit subgroupN x₀
    rw [← hact_eq t]
    exact hmemN _
  have hm2_notA : (matN (-2) : SL(2, ℝ)) • x₀ ∉ MulAction.orbit subgroupA x₀ := by
    rintro ⟨⟨a, ha⟩, hqa⟩
    obtain ⟨t, rfl⟩ := mem_subgroupA_iff.mp ha
    have hmk : (matA t : SL(2, ℝ)) • x₀ = (matN (-2) : SL(2, ℝ)) • x₀ := hqa
    rw [← hact_eq t] at hmk
    have heq := hN_inj hmk
    have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos (-2 * t)
    linarith
  have hne_orbit : MulAction.orbit subgroupN x₀ ≠ MulAction.orbit subgroupA x₀ := by
    intro heq
    apply hm2_notA
    rw [← heq]
    exact hmemN (-2)
  refine ⟨hact_eq, hsub, ⟨hmemN 0, hmemA_of_gt (by norm_num)⟩,
    ⟨hmemN 1, hmemA_of_gt (by norm_num)⟩, ⟨hmemN 2, hmemA_of_gt (by norm_num)⟩,
    hN_inj.ne (by norm_num), hN_inj.ne (by norm_num), hN_inj.ne (by norm_num),
    ⟨hmemN (-2), hm2_notA⟩, hne_orbit⟩

/-! ### 3. Sharp Quadratic Intersection Bound Across EPH Geometries -/

private lemma quadratic_roots_subset_pair (A B C : ℝ) (hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∃ a b : ℝ, {u : ℝ | A * u ^ 2 + B * u + C = 0} ⊆ {a, b} := by
  by_cases hA : A = 0
  · subst hA
    by_cases hB : B = 0
    · subst hB
      have hC : C ≠ 0 := by rcases hABC with h | h | h <;> simp_all
      refine ⟨0, 0, fun u hu ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, zero_mul, add_zero, zero_add] at hu
      exact absurd hu hC
    · refine ⟨-C / B, -C / B, fun u hu ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at hu
      have hu' : u = -C / B := eq_div_of_mul_eq hB (by linear_combination mul_comm u B + hu)
      simp [hu']
  · by_cases hdisc : B ^ 2 - 4 * A * C < 0
    · refine ⟨0, 0, fun u hu ↦ ?_⟩
      exfalso
      simp only [Set.mem_ofPred_eq] at hu
      have hsq : (2 * A * u + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * hu
      nlinarith [sq_nonneg (2 * A * u + B)]
    · push Not at hdisc
      set d := Real.sqrt (B ^ 2 - 4 * A * C)
      have hd : d ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc
      refine ⟨(-B + d) / (2 * A), (-B - d) / (2 * A), fun u hu ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      have hsq : (2 * A * u + B) ^ 2 = d ^ 2 := by
        rw [hd]; linear_combination 4 * A * hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hA) (by linear_combination h)
      · right; exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hA) (by linear_combination h)

private lemma set_inter_at_most_two_of_proj_subset_pair {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hf : Set.InjOn f S)
    (hsub : ∃ a b : ℝ, f '' S ⊆ {a, b}) :
    S.Finite ∧ S.ncard ≤ 2 := by
  obtain ⟨a, b, hab⟩ := hsub
  have hcard : ({a, b} : Set ℝ).ncard ≤ 2 :=
    (Set.ncard_insert_le a {b}).trans (by simp)
  have hpair : (f '' S).Finite ∧ (f '' S).ncard ≤ 2 :=
    ⟨(Set.toFinite {a, b}).subset hab,
      (Set.ncard_le_ncard hab (Set.toFinite {a, b})).trans hcard⟩
  have hfin : S.Finite := hpair.1.of_finite_image hf
  rw [← hf.ncard_image]
  exact ⟨hfin, hpair.2⟩

private lemma finite_ncard_le_two_of_subsingleton {S : Set (ℝ × ℝ)} (hS : S.Subsingleton) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact ⟨Set.finite_empty, by simp⟩
  · exact ⟨Set.finite_singleton p, by simp⟩

private lemma fin4_ext {u v : Fin 4 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext r; fin_cases r <;> assumption

private lemma fin4_eq_vec (v : Fin 4 → ℝ) : v = ![v 0, v 1, v 2, v 3] := by
  ext r; fin_cases r <;> rfl

private lemma eph_conic_eq_quad {τ : ℝ} (v : Fin 4 → ℝ) (p : ℝ × ℝ) :
    IsTauOrthogonal (-1) (extCycleEquiv v) (normIsoMat τ p) ↔
      v 2 * (p.1 ^ 2 - τ * p.2 ^ 2) - 2 * v 1 * p.1 - 2 * v 0 * p.2 + v 3 = 0 := by
  conv_lhs => rw [fin4_eq_vec v]
  have h := isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff τ (v 0) (v 1) (v 2) (v 3) p.1 p.2
  simpa [Prod.mk.eta] using h

private lemma par_conic_inter_at_most_two_of_fst_ne_zero {v₁ v₂ : Fin 4 → ℝ}
    (hn₁ : v₁ 0 ≠ 0) (hnp : ¬ ∃ c : ℝ, v₂ = c • v₁) :
    let S := {p : ℝ × ℝ |
      IsTauOrthogonal (-1) (extCycleEquiv v₁) (normIsoMat 0 p) ∧
      IsTauOrthogonal (-1) (extCycleEquiv v₂) (normIsoMat 0 p)}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  have hS_eq : ∀ p ∈ S,
      v₁ 2 * p.1 ^ 2 - 2 * v₁ 1 * p.1 - 2 * v₁ 0 * p.2 + v₁ 3 = 0 ∧
      v₂ 2 * p.1 ^ 2 - 2 * v₂ 1 * p.1 - 2 * v₂ 0 * p.2 + v₂ 3 = 0 := by
    intro p ⟨h1, h2⟩
    have h1' := (eph_conic_eq_quad v₁ p).mp h1
    have h2' := (eph_conic_eq_quad v₂ p).mp h2
    exact ⟨by linear_combination h1', by linear_combination h2'⟩
  have hinj : Set.InjOn Prod.fst S := by
    intro p hp q hq hpq
    have h1p := (hS_eq p hp).1
    have h1q := (hS_eq q hq).1
    have hsub : 2 * v₁ 0 * (p.2 - q.2) = 0 := by
      rw [hpq] at h1p; linear_combination h1q - h1p
    have h2eq : p.2 = q.2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hn₁))
    exact Prod.ext hpq h2eq
  let P₂ : ℝ := v₂ 0 * v₁ 2 - v₁ 0 * v₂ 2
  let P₁ : ℝ := -2 * (v₂ 0 * v₁ 1 - v₁ 0 * v₂ 1)
  let P₀ : ℝ := v₂ 0 * v₁ 3 - v₁ 0 * v₂ 3
  have hP : P₂ ≠ 0 ∨ P₁ ≠ 0 ∨ P₀ ≠ 0 := by
    by_contra hcon; push Not at hcon
    rcases hcon with ⟨h2, h1, h0⟩
    apply hnp
    refine ⟨v₂ 0 / v₁ 0, fin4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · exact (div_mul_cancel₀ (v₂ 0) hn₁).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hn₁]; dsimp only [P₁] at h1; linear_combination h1 / 2
    · rw [div_mul_eq_mul_div, eq_div_iff hn₁]; dsimp only [P₂] at h2; linear_combination -h2
    · rw [div_mul_eq_mul_div, eq_div_iff hn₁]; dsimp only [P₀] at h0; linear_combination -h0
  obtain ⟨a, b, hab⟩ := quadratic_roots_subset_pair P₂ P₁ P₀ hP
  refine set_inter_at_most_two_of_proj_subset_pair hinj ⟨a, b, ?_⟩
  rintro u ⟨p, hp, rfl⟩
  apply hab
  obtain ⟨h1, h2⟩ := hS_eq p hp
  change P₂ * p.1 ^ 2 + P₁ * p.1 + P₀ = 0
  dsimp only [P₂, P₁, P₀]
  linear_combination v₂ 0 * h1 - v₁ 0 * h2

private lemma ell_line_circle_inter_at_most_two {S : Set (ℝ × ℝ)} {A B C k l n m : ℝ}
    (hk : k ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hquad : ∀ p ∈ S, k * (p.1 ^ 2 + p.2 ^ 2) - 2 * l * p.1 - 2 * n * p.2 + m = 0)
    (hlin : ∀ p ∈ S, A * p.1 + B * p.2 + C = 0) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases hAB with hA | hB
  · have hinj : Set.InjOn Prod.snd S := by
      intro p hp q hq hpq
      have hsub : A * (p.1 - q.1) = 0 := by
        have hp' := hlin p hp; have hq' := hlin q hq
        rw [hpq] at hp'; linear_combination hp' - hq'
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hA)) hpq
    have hlead : k * (A ^ 2 + B ^ 2) ≠ 0 :=
      mul_ne_zero hk (by positivity)
    obtain ⟨a, b, hab⟩ := quadratic_roots_subset_pair (k * (A ^ 2 + B ^ 2))
      (2 * k * B * C - 2 * n * A ^ 2 + 2 * l * A * B)
      (k * C ^ 2 + 2 * l * A * C + m * A ^ 2) (Or.inl hlead)
    refine set_inter_at_most_two_of_proj_subset_pair hinj ⟨a, b, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    apply hab
    change k * (A ^ 2 + B ^ 2) * p.2 ^ 2 +
        (2 * k * B * C - 2 * n * A ^ 2 + 2 * l * A * B) * p.2 +
        (k * C ^ 2 + 2 * l * A * C + m * A ^ 2) = 0
    linear_combination A ^ 2 * hquad p hp +
      (k * (B * p.2 - A * p.1 + C) + 2 * l * A) * hlin p hp
  · have hinj : Set.InjOn Prod.fst S := by
      intro p hp q hq hpq
      have hsub : B * (p.2 - q.2) = 0 := by
        have hp' := hlin p hp; have hq' := hlin q hq
        rw [hpq] at hp'; linear_combination hp' - hq'
      exact Prod.ext hpq (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hB))
    have hlead : k * (A ^ 2 + B ^ 2) ≠ 0 :=
      mul_ne_zero hk (by positivity)
    obtain ⟨a, b, hab⟩ := quadratic_roots_subset_pair (k * (A ^ 2 + B ^ 2))
      (2 * k * A * C - 2 * l * B ^ 2 + 2 * n * A * B)
      (k * C ^ 2 + 2 * n * B * C + m * B ^ 2) (Or.inl hlead)
    refine set_inter_at_most_two_of_proj_subset_pair hinj ⟨a, b, ?_⟩
    rintro u ⟨p, hp, rfl⟩
    apply hab
    change k * (A ^ 2 + B ^ 2) * p.1 ^ 2 +
        (2 * k * A * C - 2 * l * B ^ 2 + 2 * n * A * B) * p.1 +
        (k * C ^ 2 + 2 * n * B * C + m * B ^ 2) = 0
    linear_combination B ^ 2 * hquad p hp +
      (k * (A * p.1 - B * p.2 + C) + 2 * n * B) * hlin p hp

private lemma hyp_line_conic_inter_at_most_two {S : Set (ℝ × ℝ)} {A B C k l n m : ℝ}
    (hk : k ≠ 0) (hdisc : l ^ 2 - n ^ 2 - k * m ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hquad : ∀ p ∈ S, k * (p.1 ^ 2 - p.2 ^ 2) - 2 * l * p.1 - 2 * n * p.2 + m = 0)
    (hlin : ∀ p ∈ S, A * p.1 + B * p.2 + C = 0) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases hAB with hA | hB
  · have hinj : Set.InjOn Prod.snd S := by
      intro p hp q hq hpq
      have hsub : A * (p.1 - q.1) = 0 := by
        have hp' := hlin p hp; have hq' := hlin q hq
        rw [hpq] at hp'; linear_combination hp' - hq'
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hA)) hpq
    let Q₂ : ℝ := k * (B ^ 2 - A ^ 2)
    let Q₁ : ℝ := 2 * k * B * C - 2 * n * A ^ 2 + 2 * l * A * B
    let Q₀ : ℝ := k * C ^ 2 + 2 * l * A * C + m * A ^ 2
    have hQ : Q₂ ≠ 0 ∨ Q₁ ≠ 0 ∨ Q₀ ≠ 0 := by
      by_contra hcon; push Not at hcon
      rcases hcon with ⟨h2, h1, h0⟩
      have hBA : B ^ 2 - A ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hk
      have hzero : 4 * (l ^ 2 - n ^ 2 - k * m) * A ^ 4 = 0 := by
        dsimp only [Q₁, Q₀] at h1 h0
        linear_combination (Q₁ + 4 * n * A ^ 2) * h1 - 4 * k * B ^ 2 * h0 -
          4 * (l ^ 2 - k * m) * A ^ 2 * hBA
      have hnz : 4 * (l ^ 2 - n ^ 2 - k * m) * A ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hdisc) (pow_ne_zero 4 hA)
      exact hnz hzero
    obtain ⟨a, b, hab⟩ := quadratic_roots_subset_pair Q₂ Q₁ Q₀ hQ
    refine set_inter_at_most_two_of_proj_subset_pair hinj ⟨a, b, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    apply hab
    change Q₂ * p.2 ^ 2 + Q₁ * p.2 + Q₀ = 0
    dsimp only [Q₂, Q₁, Q₀]
    linear_combination A ^ 2 * hquad p hp +
      (k * (B * p.2 - A * p.1 + C) + 2 * l * A) * hlin p hp
  · have hinj : Set.InjOn Prod.fst S := by
      intro p hp q hq hpq
      have hsub : B * (p.2 - q.2) = 0 := by
        have hp' := hlin p hp; have hq' := hlin q hq
        rw [hpq] at hp'; linear_combination hp' - hq'
      exact Prod.ext hpq (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hB))
    let P₂ : ℝ := k * (B ^ 2 - A ^ 2)
    let P₁ : ℝ := -2 * k * A * C - 2 * l * B ^ 2 + 2 * n * A * B
    let P₀ : ℝ := -k * C ^ 2 + 2 * n * B * C + m * B ^ 2
    have hP : P₂ ≠ 0 ∨ P₁ ≠ 0 ∨ P₀ ≠ 0 := by
      by_contra hcon; push Not at hcon
      rcases hcon with ⟨h2, h1, h0⟩
      have hBA : B ^ 2 - A ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hk
      have hzero : 4 * (l ^ 2 - n ^ 2 - k * m) * B ^ 4 = 0 := by
        dsimp only [P₁, P₀] at h1 h0
        linear_combination -(P₁ + 4 * l * B ^ 2) * h1 - 4 * k * A ^ 2 * h0 -
          4 * (n ^ 2 + k * m) * B ^ 2 * hBA
      have hnz : 4 * (l ^ 2 - n ^ 2 - k * m) * B ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hdisc) (pow_ne_zero 4 hB)
      exact hnz hzero
    obtain ⟨a, b, hab⟩ := quadratic_roots_subset_pair P₂ P₁ P₀ hP
    refine set_inter_at_most_two_of_proj_subset_pair hinj ⟨a, b, ?_⟩
    rintro u ⟨p, hp, rfl⟩
    apply hab
    change P₂ * p.1 ^ 2 + P₁ * p.1 + P₀ = 0
    dsimp only [P₂, P₁, P₀]
    linear_combination B ^ 2 * hquad p hp +
      (k * (B * p.2 - A * p.1 - C) + 2 * n * B) * hlin p hp

/-- Sharp EPH conic intersection bound: for `τ ∈ {-1, 0, 1}` and two non-proportional cycle vectors
`v₁, v₂ : Fin 4 → ℝ` (`v₁ ≠ 0`) satisfying the geometry's non-degeneracy condition (unconditional
for circles/lines at `τ = -1`; at least one vertical-axis parabola with `n ≠ 0` at `τ = 0`; a
non-degenerate equilateral hyperbola at `τ = 1`), the common `(-1)`-orthogonal locus in the
`τ`-isotropic point plane has at most `2` points. -/
theorem eph_conic_inter_at_most_two (τ : ℝ) (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (v₁ v₂ : Fin 4 → ℝ) (hv₁ : v₁ ≠ 0) (hnp : ¬ ∃ c : ℝ, v₂ = c • v₁)
    (hnondeg : τ = -1 ∨ (τ = 0 ∧ (v₁ 0 ≠ 0 ∨ v₂ 0 ≠ 0)) ∨
      (τ = 1 ∧ v₁ 2 ≠ 0 ∧ v₁ 1 ^ 2 - v₁ 0 ^ 2 - v₁ 2 * v₁ 3 ≠ 0)) :
    let S := {p : ℝ × ℝ |
      IsTauOrthogonal (-1) (extCycleEquiv v₁) (normIsoMat τ p) ∧
      IsTauOrthogonal (-1) (extCycleEquiv v₂) (normIsoMat τ p)}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  rcases hτ with rfl | rfl | rfl
  · -- Case τ = -1 (elliptic circles and affine lines)
    have hS_eq : ∀ p ∈ S,
        v₁ 2 * (p.1 ^ 2 + p.2 ^ 2) - 2 * v₁ 1 * p.1 - 2 * v₁ 0 * p.2 + v₁ 3 = 0 ∧
        v₂ 2 * (p.1 ^ 2 + p.2 ^ 2) - 2 * v₂ 1 * p.1 - 2 * v₂ 0 * p.2 + v₂ 3 = 0 := by
      intro p ⟨h1, h2⟩
      have h1' := (eph_conic_eq_quad v₁ p).mp h1
      have h2' := (eph_conic_eq_quad v₂ p).mp h2
      exact ⟨by linear_combination h1', by linear_combination h2'⟩
    let A : ℝ := 2 * (v₁ 2 * v₂ 1 - v₂ 2 * v₁ 1)
    let B : ℝ := 2 * (v₁ 2 * v₂ 0 - v₂ 2 * v₁ 0)
    let C : ℝ := v₂ 2 * v₁ 3 - v₁ 2 * v₂ 3
    have hlin : ∀ p ∈ S, A * p.1 + B * p.2 + C = 0 := by
      intro p hp; obtain ⟨h1, h2⟩ := hS_eq p hp
      dsimp only [A, B, C]; linear_combination v₂ 2 * h1 - v₁ 2 * h2
    by_cases hAB : A = 0 ∧ B = 0
    · obtain ⟨hA, hB⟩ := hAB
      by_cases hC : C = 0
      · have hk1 : v₁ 2 = 0 := by
          by_contra hk1
          apply hnp
          refine ⟨v₂ 2 / v₁ 2, fin4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
          · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [B] at hB; linear_combination hB / 2
          · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [A] at hA; linear_combination hA / 2
          · exact (div_mul_cancel₀ (v₂ 2) hk1).symm
          · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [C] at hC; linear_combination -hC
        have hk2 : v₂ 2 = 0 := by
          by_contra hk2
          apply hv₁; refine fin4_ext ?_ ?_ ?_ ?_ <;> simp only [Pi.zero_apply]
          · dsimp only [B] at hB
            exact (mul_eq_zero.mp (by rw [hk1] at hB; linarith)).resolve_left hk2
          · dsimp only [A] at hA
            exact (mul_eq_zero.mp (by rw [hk1] at hA; linarith)).resolve_left hk2
          · exact hk1
          · dsimp only [C] at hC
            exact (mul_eq_zero.mp (by rw [hk1] at hC; linarith)).resolve_left hk2
        let D : ℝ := v₁ 1 * v₂ 0 - v₂ 1 * v₁ 0
        by_cases hD : D = 0
        · have hS_empty : S = ∅ := by
            ext p; simp only [Set.mem_empty_iff_false, iff_false]
            intro hp; obtain ⟨h1, h2⟩ := hS_eq p hp
            rw [hk1, zero_mul, zero_sub] at h1
            rw [hk2, zero_mul, zero_sub] at h2
            by_cases hl1 : v₁ 1 = 0
            · by_cases hn1 : v₁ 0 = 0
              · have hm1 : v₁ 3 ≠ 0 := by
                  intro hm1; apply hv₁; exact fin4_ext hn1 hl1 hk1 hm1
                exact hm1 (by rw [hl1, hn1] at h1; linarith)
              · let c : ℝ := v₂ 0 / v₁ 0
                have hl2 : v₂ 1 = 0 := by
                  dsimp only [D] at hD; rw [hl1, zero_mul, zero_sub] at hD
                  exact (mul_eq_zero.mp (by linarith)).resolve_right hn1
                have hm : v₂ 3 ≠ c * v₁ 3 := by
                  intro hm; apply hnp
                  refine ⟨c, fin4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
                  · exact (div_mul_cancel₀ (v₂ 0) hn1).symm
                  · rw [hl1, hl2, mul_zero]
                  · rw [hk1, hk2, mul_zero]
                  · exact hm
                have hcn : c * v₁ 0 = v₂ 0 := div_mul_cancel₀ (v₂ 0) hn1
                exact hm (by rw [hl1] at h1; rw [hl2] at h2; linear_combination h2 - c * h1 -
                  2 * p.2 * hcn)
            · let c : ℝ := v₂ 1 / v₁ 1
              have hcl : c * v₁ 1 = v₂ 1 := div_mul_cancel₀ (v₂ 1) hl1
              have hcn : v₂ 0 = c * v₁ 0 := by
                dsimp only [c]; rw [div_mul_eq_mul_div, eq_div_iff hl1]
                dsimp only [D] at hD; linear_combination hD
              have hm : v₂ 3 ≠ c * v₁ 3 := by
                intro hm; apply hnp
                refine ⟨c, fin4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
                · exact hcn
                · exact hcl.symm
                · rw [hk1, hk2, mul_zero]
                · exact hm
              exact hm (by linear_combination h2 - c * h1 - 2 * p.1 * hcl + 2 * p.2 * hcn)
          rw [hS_empty]; exact ⟨Set.finite_empty, by simp⟩
        · refine finite_ncard_le_two_of_subsingleton fun p hp q hq ↦ ?_
          obtain ⟨h1p, h2p⟩ := hS_eq p hp
          obtain ⟨h1q, h2q⟩ := hS_eq q hq
          rw [hk1, zero_mul, zero_sub] at h1p h1q
          rw [hk2, zero_mul, zero_sub] at h2p h2q
          have hx : D * (p.1 - q.1) = 0 := by
            dsimp only [D]
            linear_combination (v₁ 0 * (h2p - h2q) - v₂ 0 * (h1p - h1q)) / 2
          have hy : D * (p.2 - q.2) = 0 := by
            dsimp only [D]
            linear_combination (v₂ 1 * (h1p - h1q) - v₁ 1 * (h2p - h2q)) / 2
          exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hD))
            (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hD))
      · have hS_empty : S = ∅ := by
          ext p; simp only [Set.mem_empty_iff_false, iff_false]
          intro hp; have h0 := hlin p hp; rw [hA, hB] at h0; exact hC (by linarith)
        rw [hS_empty]; exact ⟨Set.finite_empty, by simp⟩
    · have hAB' : A ≠ 0 ∨ B ≠ 0 := by tauto
      by_cases hk1 : v₁ 2 = 0
      · have hk2 : v₂ 2 ≠ 0 := by
          intro hk2; apply hAB; dsimp only [A, B]; rw [hk1, hk2]; simp
        exact ell_line_circle_inter_at_most_two hk2 hAB' (fun p hp ↦ (hS_eq p hp).2) hlin
      · exact ell_line_circle_inter_at_most_two hk1 hAB' (fun p hp ↦ (hS_eq p hp).1) hlin
  · -- Case τ = 0 (parabolic vertical-axis parabolas)
    have hpar : v₁ 0 ≠ 0 ∨ v₂ 0 ≠ 0 := by
      rcases hnondeg with h | ⟨_, h⟩ | ⟨h, _⟩
      · norm_num at h
      · exact h
      · norm_num at h
    rcases hpar with hn₁ | hn₂
    · exact par_conic_inter_at_most_two_of_fst_ne_zero hn₁ hnp
    · have hnp' : ¬ ∃ c : ℝ, v₁ = c • v₂ := by
        rintro ⟨c, hc⟩
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc; exact hv₁ hc
        · exact hnp ⟨c⁻¹, by rw [hc, inv_smul_smul₀ hc0]⟩
      have hcomm : S = {p : ℝ × ℝ |
          IsTauOrthogonal (-1) (extCycleEquiv v₂) (normIsoMat 0 p) ∧
          IsTauOrthogonal (-1) (extCycleEquiv v₁) (normIsoMat 0 p)} := by
        ext p; exact and_comm
      rw [hcomm]
      exact par_conic_inter_at_most_two_of_fst_ne_zero hn₂ hnp'
  · -- Case τ = 1 (hyperbolic equilateral hyperbolas)
    have hhyp : v₁ 2 ≠ 0 ∧ v₁ 1 ^ 2 - v₁ 0 ^ 2 - v₁ 2 * v₁ 3 ≠ 0 := by
      rcases hnondeg with h | ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · norm_num at h
      · exact h
    obtain ⟨hk1, hdisc⟩ := hhyp
    have hS_eq : ∀ p ∈ S,
        v₁ 2 * (p.1 ^ 2 - p.2 ^ 2) - 2 * v₁ 1 * p.1 - 2 * v₁ 0 * p.2 + v₁ 3 = 0 ∧
        v₂ 2 * (p.1 ^ 2 - p.2 ^ 2) - 2 * v₂ 1 * p.1 - 2 * v₂ 0 * p.2 + v₂ 3 = 0 := by
      intro p ⟨h1, h2⟩
      have h1' := (eph_conic_eq_quad v₁ p).mp h1
      have h2' := (eph_conic_eq_quad v₂ p).mp h2
      exact ⟨by linear_combination h1', by linear_combination h2'⟩
    let A : ℝ := 2 * (v₁ 2 * v₂ 1 - v₂ 2 * v₁ 1)
    let B : ℝ := 2 * (v₁ 2 * v₂ 0 - v₂ 2 * v₁ 0)
    let C : ℝ := v₂ 2 * v₁ 3 - v₁ 2 * v₂ 3
    have hlin : ∀ p ∈ S, A * p.1 + B * p.2 + C = 0 := by
      intro p hp; obtain ⟨h1, h2⟩ := hS_eq p hp
      dsimp only [A, B, C]; linear_combination v₂ 2 * h1 - v₁ 2 * h2
    by_cases hAB : A = 0 ∧ B = 0
    · obtain ⟨hA, hB⟩ := hAB
      have hC : C ≠ 0 := by
        intro hC; apply hnp
        refine ⟨v₂ 2 / v₁ 2, fin4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
        · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [B] at hB; linear_combination hB / 2
        · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [A] at hA; linear_combination hA / 2
        · exact (div_mul_cancel₀ (v₂ 2) hk1).symm
        · rw [div_mul_eq_mul_div, eq_div_iff hk1]; dsimp only [C] at hC; linear_combination -hC
      have hS_empty : S = ∅ := by
        ext p; simp only [Set.mem_empty_iff_false, iff_false]
        intro hp; have h0 := hlin p hp; rw [hA, hB] at h0; exact hC (by linarith)
      rw [hS_empty]; exact ⟨Set.finite_empty, by simp⟩
    · have hAB' : A ≠ 0 ∨ B ≠ 0 := by tauto
      exact hyp_line_conic_inter_at_most_two hk1 hdisc hAB' (fun p hp ↦ (hS_eq p hp).1) hlin

/-! ### 4. Orbit and Subgroup Uniqueness on `SL(2, ℝ) ⧸ H` for `H ~ subgroupK` -/

private lemma upperHalfMoebius_zero_one_eq_iff (g : SL(2, ℝ)) :
    upperHalfMoebius g (0, 1) = (0, 1) ↔ g ∈ subgroupK := by
  rw [subgroupK_eq_subgroupHFull_neg_one, mem_subgroupHFull_iff, upperHalfMoebius_def]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have hden_pos : 0 < (g 1 0 * 0 + g 1 1) ^ 2 + (g 1 0 * 1) ^ 2 :=
      upperHalfMoebius_denom_pos_of_snd_ne_zero g (p := (0, 1)) one_ne_zero
    have hden_one : g 1 1 ^ 2 + g 1 0 ^ 2 = 1 := by
      have hdiv : 1 = (g 1 0 * 0 + g 1 1) ^ 2 + (g 1 0 * 1) ^ 2 :=
        (div_eq_one_iff_eq hden_pos.ne').mp h2
      linear_combination -hdiv
    have hnum_zero : g 0 1 * g 1 1 + g 0 0 * g 1 0 = 0 := by
      have hnum := (div_eq_zero_iff.mp h1).resolve_right hden_pos.ne'
      linear_combination hnum
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have hd := g.2; rw [Matrix.det_fin_two] at hd; exact hd
    refine ⟨?_, ?_⟩
    · linear_combination -g 0 0 * hden_one + g 1 1 * hdet + g 1 0 * hnum_zero
    · linear_combination -g 0 1 * hden_one + g 1 1 * hnum_zero - g 1 0 * hdet
  · rintro ⟨h00, h01⟩
    have hdet : g 1 1 ^ 2 + g 1 0 ^ 2 = 1 := by
      have hd := g.2; rw [Matrix.det_fin_two, h00, h01] at hd; linear_combination hd
    have hden : (g 1 0 * 0 + g 1 1) ^ 2 + (g 1 0 * 1) ^ 2 = 1 := by linear_combination hdet
    apply Prod.ext
    · dsimp only; rw [hden, div_one, h00, h01]; ring
    · dsimp only; rw [hden, div_one]

private noncomputable def sl2QuotKToUHP (q : SL(2, ℝ) ⧸ subgroupK) : ℝ × ℝ :=
  Quotient.liftOn' q (fun a : SL(2, ℝ) ↦ upperHalfMoebius a (0, 1)) fun a b hab ↦ by
    have hk : a⁻¹ * b ∈ subgroupK := QuotientGroup.leftRel_apply.mp hab
    have hfix : upperHalfMoebius (a⁻¹ * b) (0, 1) = (0, 1) :=
      (upperHalfMoebius_zero_one_eq_iff (a⁻¹ * b)).mpr hk
    calc upperHalfMoebius a (0, 1)
        = upperHalfMoebius a (upperHalfMoebius (a⁻¹ * b) (0, 1)) := by rw [hfix]
      _ = upperHalfMoebius (a * (a⁻¹ * b)) (0, 1) :=
          (upperHalfMoebius_mul a (a⁻¹ * b) zero_lt_one).symm
      _ = upperHalfMoebius b (0, 1) := by rw [mul_inv_cancel_left]

private lemma sl2QuotKToUHP_mk (a : SL(2, ℝ)) :
    sl2QuotKToUHP (QuotientGroup.mk a) = upperHalfMoebius a (0, 1) := rfl

private lemma sl2QuotKToUHP_snd_pos (q : SL(2, ℝ) ⧸ subgroupK) :
    0 < (sl2QuotKToUHP q).2 := by
  induction q using QuotientGroup.induction_on with | H a =>
  exact upperHalfMoebius_snd_pos a zero_lt_one

private lemma sl2QuotKToUHP_smul (a : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ subgroupK) :
    sl2QuotKToUHP (a • q) = upperHalfMoebius a (sl2QuotKToUHP q) := by
  induction q using QuotientGroup.induction_on with | H b =>
  change sl2QuotKToUHP (QuotientGroup.mk (a * b)) = upperHalfMoebius a (upperHalfMoebius b (0, 1))
  rw [sl2QuotKToUHP_mk, upperHalfMoebius_mul a b zero_lt_one]

private lemma sl2QuotKToUHP_injective : Function.Injective sl2QuotKToUHP := by
  intro q₁ q₂ hq
  induction q₁ using QuotientGroup.induction_on with | H a =>
  induction q₂ using QuotientGroup.induction_on with | H b =>
  apply QuotientGroup.eq.mpr
  rw [← upperHalfMoebius_zero_one_eq_iff]
  have hba : upperHalfMoebius b (0, 1) = upperHalfMoebius a (0, 1) := hq.symm
  calc upperHalfMoebius (a⁻¹ * b) (0, 1)
      = upperHalfMoebius a⁻¹ (upperHalfMoebius b (0, 1)) :=
        upperHalfMoebius_mul a⁻¹ b zero_lt_one
    _ = upperHalfMoebius a⁻¹ (upperHalfMoebius a (0, 1)) := by rw [hba]
    _ = upperHalfMoebius (a⁻¹ * a) (0, 1) := (upperHalfMoebius_mul a⁻¹ a zero_lt_one).symm
    _ = (0, 1) := by rw [inv_mul_cancel, upperHalfMoebius_one]

private lemma sl2ExpHom_commute_generator (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0)
    (t : ℝ) :
    ((sl2ExpHom X hX (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * X =
      X * ((sl2ExpHom X hX (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [coe_sl2ExpHom]
  rcases lt_trichotomy X.det 0 with hlt | heq | hgt
  · rw [exp_smul_of_trace_eq_zero_of_det_neg hX hlt t]
    simp [Matrix.add_mul, Matrix.mul_add]
  · rw [exp_smul_of_trace_eq_zero_of_det_eq_zero hX heq t]
    simp [Matrix.add_mul, Matrix.mul_add]
  · rw [exp_smul_of_trace_eq_zero_of_det_pos hX hgt t]
    simp [Matrix.add_mul, Matrix.mul_add]

private lemma sl2ExpHom_conj_sub_smul_one (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0)
    (μ t : ℝ) :
    let g := sl2ExpHom X hX (Multiplicative.ofAdd t)
    (g : Matrix (Fin 2) (Fin 2) ℝ) * (X - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      X - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro g
  have hginv : (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hcomm : (g : Matrix (Fin 2) (Fin 2) ℝ) * X = X * (g : Matrix (Fin 2) (Fin 2) ℝ) :=
    sl2ExpHom_commute_generator X hX t
  rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, Matrix.mul_assoc, hginv, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hginv]

private lemma ephDualMat_zero_sub_smul_one {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0)
    (μ : ℝ) :
    ephDualMat 0 (X - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = X := by
  rw [ephDualMat_zero, Matrix.trace_sub, hX, zero_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin]
  have htr : -(μ * (2 : ℕ)) / 2 = -μ := by push_cast; ring
  rw [htr, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma ephDualMat_zero_smul (c : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat 0 (c • Q) = c • ephDualMat 0 Q := by
  rw [ephDualMat_zero, ephDualMat_zero, Matrix.trace_smul, smul_eq_mul, mul_div_assoc,
    ← smul_smul, ← smul_sub]

/-- Repaired orbit and subgroup uniqueness theorem on `SL(2, ℝ) ⧸ H` for any subgroup `H`
conjugate to `subgroupK`: if two orbits of continuous one-parameter subgroups share three pairwise
distinct points, then both the orbits and the one-parameter subgroups coincide. -/
theorem orbit_eq_of_three_inter_quotient_conj_subgroupK
    {g : SL(2, ℝ)} {H : Subgroup SL(2, ℝ)}
    (hH : H = Subgroup.map (MulAut.conj g).toMonoidHom subgroupK)
    {ψ₁ ψ₂ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {x₁ x₂ y₁ y₂ y₃ : SL(2, ℝ) ⧸ H}
    (hy₁₂ : y₁ ≠ y₂) (hy₂₃ : y₂ ≠ y₃) (hy₃₁ : y₃ ≠ y₁)
    (hy₁ : y₁ ∈ MulAction.orbit ψ₁.toMonoidHom.range x₁ ∩
      MulAction.orbit ψ₂.toMonoidHom.range x₂)
    (hy₂ : y₂ ∈ MulAction.orbit ψ₁.toMonoidHom.range x₁ ∩
      MulAction.orbit ψ₂.toMonoidHom.range x₂)
    (hy₃ : y₃ ∈ MulAction.orbit ψ₁.toMonoidHom.range x₁ ∩
      MulAction.orbit ψ₂.toMonoidHom.range x₂) :
    MulAction.orbit ψ₁.toMonoidHom.range x₁ =
      MulAction.orbit ψ₂.toMonoidHom.range x₂ ∧
    ψ₁.toMonoidHom.range = ψ₂.toMonoidHom.range := by
  let toK : SL(2, ℝ) ⧸ H → SL(2, ℝ) ⧸ subgroupK := fun q ↦
    Quotient.liftOn' q (fun a : SL(2, ℝ) ↦ (QuotientGroup.mk (a * g) : SL(2, ℝ) ⧸ subgroupK))
      fun a b hab ↦ by
      apply QuotientGroup.eq.mpr
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      rw [hH] at hmem
      rcases Subgroup.mem_map.mp hmem with ⟨k, hk, hgk⟩
      have heq : (a * g)⁻¹ * (b * g) = k := by
        have hgk' : g * k * g⁻¹ = a⁻¹ * b := hgk
        calc (a * g)⁻¹ * (b * g)
            = g⁻¹ * (a⁻¹ * b) * g := by group
          _ = g⁻¹ * (g * k * g⁻¹) * g := by rw [← hgk']
          _ = k := by group
      rw [heq]; exact hk
  have toK_inj : Function.Injective toK := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H a =>
    induction q₂ using QuotientGroup.induction_on with | H b =>
    apply QuotientGroup.eq.mpr
    have hk : (a * g)⁻¹ * (b * g) ∈ subgroupK := QuotientGroup.eq.mp hq
    rw [hH]
    refine Subgroup.mem_map.mpr ⟨(a * g)⁻¹ * (b * g), hk, ?_⟩
    change g * ((a * g)⁻¹ * (b * g)) * g⁻¹ = a⁻¹ * b
    group
  have toK_smul : ∀ (a : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ H), toK (a • q) = a • toK q := by
    intro a q
    induction q using QuotientGroup.induction_on with | H b =>
    change QuotientGroup.mk (a * b * g) = QuotientGroup.mk (a * (b * g))
    rw [mul_assoc]
  let toUHP : SL(2, ℝ) ⧸ H → ℝ × ℝ := fun q ↦ sl2QuotKToUHP (toK q)
  have toUHP_inj : Function.Injective toUHP := sl2QuotKToUHP_injective.comp toK_inj
  have toUHP_pos : ∀ q : SL(2, ℝ) ⧸ H, 0 < (toUHP q).2 := fun q ↦ sl2QuotKToUHP_snd_pos (toK q)
  have toUHP_smul : ∀ (a : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ H),
      toUHP (a • q) = upperHalfMoebius a (toUHP q) := fun a q ↦ by
    dsimp only [toUHP]; rw [toK_smul, sl2QuotKToUHP_smul]
  obtain ⟨X₁, ⟨hX₁, hψ₁⟩, _⟩ := existsUnique_trace_zero_sl2ExpHom ψ₁
  obtain ⟨X₂, ⟨hX₂, hψ₂⟩, _⟩ := existsUnique_trace_zero_sl2ExpHom ψ₂
  have horb₁_eq : MulAction.orbit ψ₁.toMonoidHom.range x₁ =
      MulAction.orbit ψ₁.toMonoidHom.range y₁ := (MulAction.orbit_eq_iff.mpr hy₁.1).symm
  have horb₂_eq : MulAction.orbit ψ₂.toMonoidHom.range x₂ =
      MulAction.orbit ψ₂.toMonoidHom.range y₁ := (MulAction.orbit_eq_iff.mpr hy₁.2).symm
  have hX₁_ne : X₁ ≠ 0 := by
    intro h0; subst h0
    have hy₂' : y₂ ∈ MulAction.orbit ψ₁.toMonoidHom.range y₁ := horb₁_eq ▸ hy₂.1
    rcases hy₂' with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    have h1 : ψ₁ t = 1 := by
      rw [hψ₁]; apply Subtype.ext
      change ((sl2ExpHom 0 hX₁ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1
      rw [← ofAdd_toAdd t, coe_sl2ExpHom, smul_zero, NormedSpace.exp_zero]
    exact hy₁₂ (by simpa [h1] using ht)
  have hX₂_ne : X₂ ≠ 0 := by
    intro h0; subst h0
    have hy₂' : y₂ ∈ MulAction.orbit ψ₂.toMonoidHom.range y₁ := horb₂_eq ▸ hy₂.2
    rcases hy₂' with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    have h1 : ψ₂ t = 1 := by
      rw [hψ₂]; apply Subtype.ext
      change ((sl2ExpHom 0 hX₂ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1
      rw [← ofAdd_toAdd t, coe_sl2ExpHom, smul_zero, NormedSpace.exp_zero]
    exact hy₁₂ (by simpa [h1] using ht)
  let p₀ : ℝ × ℝ := toUHP y₁
  have hp₀ : 0 < p₀.2 := toUHP_pos y₁
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := normIsoMat (-1) p₀
  have hM₀_tr : M₀.trace = 2 * p₀.2 := by
    dsimp only [M₀]; rw [normIsoMat_def, Matrix.trace_fin_two]; simp; ring
  let μ₁ : ℝ := (X₁ * M₀).trace / (2 * p₀.2)
  let μ₂ : ℝ := (X₂ * M₀).trace / (2 * p₀.2)
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := X₁ - μ₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := X₂ - μ₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let v₁ : Fin 4 → ℝ := extCycleEquiv.symm Q₁
  let v₂ : Fin 4 → ℝ := extCycleEquiv.symm Q₂
  have hQ₁_orth : IsTauOrthogonal (-1) Q₁ M₀ := by
    rw [isTauOrthogonal_iff, ephPairing_neg_one, cyclePairing_def]
    dsimp only [Q₁, μ₁]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.one_mul, hM₀_tr, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hp₀.ne'), sub_self,
      neg_zero]
  have hQ₂_orth : IsTauOrthogonal (-1) Q₂ M₀ := by
    rw [isTauOrthogonal_iff, ephPairing_neg_one, cyclePairing_def]
    dsimp only [Q₂, μ₂]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.one_mul, hM₀_tr, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hp₀.ne'), sub_self,
      neg_zero]
  have horb₁_orth : ∀ y ∈ MulAction.orbit ψ₁.toMonoidHom.range y₁,
      IsTauOrthogonal (-1) (extCycleEquiv v₁) (normIsoMat (-1) (toUHP y)) := by
    rintro y ⟨⟨_, ⟨t, rfl⟩⟩, rfl⟩
    rw [extCycleEquiv.apply_symm_apply]
    change IsTauOrthogonal (-1) Q₁ (normIsoMat (-1) (toUHP (ψ₁ t • y₁)))
    rw [toUHP_smul, hψ₁, ← ofAdd_toAdd t]
    set a := sl2ExpHom X₁ hX₁ (Multiplicative.ofAdd (Multiplicative.toAdd t))
    have hconj := isTauOrthogonal_sl2_conj a (-1) hQ₁_orth
    rw [sl2ExpHom_conj_sub_smul_one X₁ hX₁ μ₁ (Multiplicative.toAdd t)] at hconj
    change IsTauOrthogonal (-1) Q₁
      ((a : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p₀ *
        ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) at hconj
    rw [sl2_conj_normIsoMat_neg_one a hp₀,
      isTauOrthogonal_smul_right_iff
        (upperHalfMoebius_denom_pos_of_snd_ne_zero a hp₀.ne').ne'] at hconj
    exact hconj
  have horb₂_orth : ∀ y ∈ MulAction.orbit ψ₂.toMonoidHom.range y₁,
      IsTauOrthogonal (-1) (extCycleEquiv v₂) (normIsoMat (-1) (toUHP y)) := by
    rintro y ⟨⟨_, ⟨t, rfl⟩⟩, rfl⟩
    rw [extCycleEquiv.apply_symm_apply]
    change IsTauOrthogonal (-1) Q₂ (normIsoMat (-1) (toUHP (ψ₂ t • y₁)))
    rw [toUHP_smul, hψ₂, ← ofAdd_toAdd t]
    set a := sl2ExpHom X₂ hX₂ (Multiplicative.ofAdd (Multiplicative.toAdd t))
    have hconj := isTauOrthogonal_sl2_conj a (-1) hQ₂_orth
    rw [sl2ExpHom_conj_sub_smul_one X₂ hX₂ μ₂ (Multiplicative.toAdd t)] at hconj
    change IsTauOrthogonal (-1) Q₂
      ((a : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p₀ *
        ((a⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) at hconj
    rw [sl2_conj_normIsoMat_neg_one a hp₀,
      isTauOrthogonal_smul_right_iff
        (upperHalfMoebius_denom_pos_of_snd_ne_zero a hp₀.ne').ne'] at hconj
    exact hconj
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have hQ0 : Q₁ = 0 := by
      have h := congrArg extCycleEquiv h0
      simpa [v₁] using h
    apply hX₁_ne
    rw [← ephDualMat_zero_sub_smul_one hX₁ μ₁]
    change ephDualMat 0 Q₁ = 0
    rw [hQ0, ephDualMat_zero]; simp
  have hprop : ∃ c : ℝ, v₂ = c • v₁ := by
    by_contra hnp
    have hcard := eph_conic_inter_at_most_two (-1) (by simp) v₁ v₂ hv₁_ne hnp (Or.inl rfl)
    dsimp only at hcard
    set S := {p : ℝ × ℝ |
      IsTauOrthogonal (-1) (extCycleEquiv v₁) (normIsoMat (-1) p) ∧
      IsTauOrthogonal (-1) (extCycleEquiv v₂) (normIsoMat (-1) p)}
    have hsub : ({toUHP y₁, toUHP y₂, toUHP y₃} : Set (ℝ × ℝ)) ⊆ S := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨horb₁_orth y₁ (horb₁_eq ▸ hy₁.1), horb₂_orth y₁ (horb₂_eq ▸ hy₁.2)⟩
      · exact ⟨horb₁_orth y₂ (horb₁_eq ▸ hy₂.1), horb₂_orth y₂ (horb₂_eq ▸ hy₂.2)⟩
      · exact ⟨horb₁_orth y₃ (horb₁_eq ▸ hy₃.1), horb₂_orth y₃ (horb₂_eq ▸ hy₃.2)⟩
    have h12 : toUHP y₁ ≠ toUHP y₂ := toUHP_inj.ne hy₁₂
    have h23 : toUHP y₂ ≠ toUHP y₃ := toUHP_inj.ne hy₂₃
    have h31 : toUHP y₃ ≠ toUHP y₁ := toUHP_inj.ne hy₃₁
    have hthree : ({toUHP y₁, toUHP y₂, toUHP y₃} : Set (ℝ × ℝ)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h31.symm]),
        Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
    have hle : 3 ≤ S.ncard := hthree ▸ Set.ncard_le_ncard hsub hcard.1
    omega
  obtain ⟨c, hc⟩ := hprop
  have hQeq : Q₂ = c • Q₁ := by
    have h := congrArg extCycleEquiv hc
    simpa [v₁, v₂] using h
  have hXeq : X₂ = c • X₁ := by
    have h := congrArg (ephDualMat 0) hQeq
    rw [ephDualMat_zero_smul, ephDualMat_zero_sub_smul_one hX₂ μ₂,
      ephDualMat_zero_sub_smul_one hX₁ μ₁] at h
    exact h
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_smul] at hXeq; exact hX₂_ne hXeq
  have hrange : ψ₁.toMonoidHom.range = ψ₂.toMonoidHom.range := by
    ext a
    simp only [MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd t / c), ?_⟩
      rw [hψ₁, hψ₂]
      apply Subtype.ext
      change ((sl2ExpHom X₂ hX₂ (Multiplicative.ofAdd (Multiplicative.toAdd t / c)) : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) =
        ((sl2ExpHom X₁ hX₁ (Multiplicative.ofAdd (Multiplicative.toAdd t)) : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ)
      rw [coe_sl2ExpHom, coe_sl2ExpHom, hXeq, smul_smul, div_mul_cancel₀ _ hc_ne]
    · rintro ⟨t, rfl⟩
      refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd t * c), ?_⟩
      rw [hψ₁, hψ₂]
      apply Subtype.ext
      change ((sl2ExpHom X₁ hX₁ (Multiplicative.ofAdd (Multiplicative.toAdd t * c)) : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) =
        ((sl2ExpHom X₂ hX₂ (Multiplicative.ofAdd (Multiplicative.toAdd t)) : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ)
      rw [coe_sl2ExpHom, coe_sl2ExpHom, hXeq, smul_smul]
  refine ⟨?_, hrange⟩
  rw [horb₁_eq, horb₂_eq, hrange]

/-! ### 5. Concluding Two-Interval EPH Dichotomy -/

/-- Two-interval dichotomy for real-line-orthogonal cycles: any two cycles `(-1)`-orthogonal to
`realLineMat` that share a parabolic point `(u, v)` automatically share the entire vertical line
`{u} × ℝ` (in particular both `(u, 1)` and `(u, 2)` in the upper half-plane, so they cannot
uniquely determine a parabolic extension), in contrast with overlapping real-line-orthogonal
semicircles (unique elliptic upper-half-plane point) and disjoint real-line-orthogonal hyperbolas
(unique upper/lower symmetric hyperbolic pair). -/
theorem orthogonal_cycles_parabolic_vertical_indeterminacy :
    (∀ (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ),
      IsTauOrthogonal (-1) C₁ realLineMat → IsTauOrthogonal (-1) C₂ realLineMat →
      ∀ u v : ℝ,
        IsTauOrthogonal (-1) C₁ (normIsoMat 0 (u, v)) →
        IsTauOrthogonal (-1) C₂ (normIsoMat 0 (u, v)) →
        ∀ w : ℝ,
          IsTauOrthogonal (-1) C₁ (normIsoMat 0 (u, w)) ∧
          IsTauOrthogonal (-1) C₂ (normIsoMat 0 (u, w))) ∧
    (upperSemicircle (-1) 1 ∩ upperSemicircle 0 2 = {poincarePointEll (-1) 1 0 2} ∧
      0 < (poincarePointEll (-1) 1 0 2).2) ∧
    (orthHyperbola (-2) (-1) ∩ orthHyperbola 1 2 =
      {upperPoincarePointHyp (-2) (-1) 1 2, poincarePointHyp (-2) (-1) 1 2} ∧
      0 < (upperPoincarePointHyp (-2) (-1) 1 2).2 ∧
      (poincarePointHyp (-2) (-1) 1 2).2 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C₁ C₂ hC₁ hC₂ u v hp₁ hp₂ w
    have hstep (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsTauOrthogonal (-1) C realLineMat)
        (hp : IsTauOrthogonal (-1) C (normIsoMat 0 (u, v))) :
        IsTauOrthogonal (-1) C (normIsoMat 0 (u, w)) := by
      set r := extCycleEquiv.symm C
      have hCr : extCycleEquiv r = C := extCycleEquiv.apply_symm_apply C
      rw [← hCr] at hC hp ⊢
      have hr0 : r 0 = 0 := by
        rw [fin4_eq_vec r] at hC
        exact (isTauOrthogonal_neg_one_extCycleEquiv_realLineMat_iff _ _ _ _).mp hC
      rw [eph_conic_eq_quad r (u, v), hr0] at hp
      rw [eph_conic_eq_quad r (u, w), hr0]
      dsimp only at hp ⊢
      linear_combination hp
    exact ⟨hstep C₁ hC₁ hp₁, hstep C₂ hC₂ hp₂⟩
  · exact ⟨upperSemicircle_inter_eq_singleton (by norm_num) (by norm_num) (by norm_num),
      poincarePointEll_snd_pos (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨orthHyperbola_inter_eq_pair (by norm_num) (by norm_num) (by norm_num),
      poincarePointHyp_snd_signs (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-orthogonal cycle pair witness: the two cycles `C₁ = extCycleEquiv ![5, 0, 1, -1]` (real
roots `-1, 1`) and `C₂ = extCycleEquiv ![5, 10, 1, 99]` (real roots `9, 11`) are neither
`(-1)`-orthogonal to `realLineMat`, yet simultaneously admit upper-half-plane solutions in all
three EPH geometries: `(5, 4)` for `τ = -1`, `(5, 12 / 5)` for `τ = 0`, and `(5, 2)` for
`τ = 1`. -/
theorem non_orthogonal_pair_admits_all_eph_extensions :
    let C₁ : Matrix (Fin 2) (Fin 2) ℝ := extCycleEquiv ![5, 0, 1, -1]
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ := extCycleEquiv ![5, 10, 1, 99]
    ¬ IsTauOrthogonal (-1) C₁ realLineMat ∧
      ¬ IsTauOrthogonal (-1) C₂ realLineMat ∧
      (0 < (4 : ℝ) ∧
        IsTauOrthogonal (-1) C₁ (normIsoMat (-1) (5, 4)) ∧
        IsTauOrthogonal (-1) C₂ (normIsoMat (-1) (5, 4))) ∧
      (0 < (12 / 5 : ℝ) ∧
        IsTauOrthogonal (-1) C₁ (normIsoMat 0 (5, 12 / 5)) ∧
        IsTauOrthogonal (-1) C₂ (normIsoMat 0 (5, 12 / 5))) ∧
      (0 < (2 : ℝ) ∧
        IsTauOrthogonal (-1) C₁ (normIsoMat 1 (5, 2)) ∧
        IsTauOrthogonal (-1) C₂ (normIsoMat 1 (5, 2))) := by
  intro C₁ C₂
  refine ⟨?_, ?_, ⟨by norm_num, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩⟩
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_realLineMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_realLineMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num
  · rw [isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]; norm_num

end Papers.arxiv_1507_02257

