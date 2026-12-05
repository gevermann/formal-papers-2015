module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_1504_04589.TwoLevel.Defs

/-!
# Primal Variable Coarsening for Two-Stage MILPs (`arXiv:1504.04589v1`)

Formalization of the primal variable coarsening properties from Section 2.1 (and LP relaxation
lower bound noted in Section 5) of Fu Lin, Sven Leyffer, and Todd Munson, *A Two-Level Approach to
Large Mixed-Integer Programs with Application to Cogeneration in Energy-Efficient Buildings*
(`arXiv:1504.04589v1`, `{multilevelMIP,concl}.tex`).

We establish:
1. **Fine-scale feasibility of lifted semi-coarse solutions**: any feasible point of the
   semi-coarse MILP (or its LP relaxation) built from a valid `δ`-profile family lifts via
   `liftPoint` to a feasible point of the original two-stage MILP (or its LP relaxation),
   preserving binary integrality (respectively `[0, 1]` relaxation) of `x`, nonnegativity of `w`,
   switched linking bounds `L x ≤ v ≤ U x`, and coupling constraints.
2. **Primal tightening and objective upper bound**: the semi-coarse MILP (and its LP relaxation)
   tightens the original MILP (and its LP relaxation), yielding
   `P.obj ptStar ≤ semiCoarseObj P Φ ptSemi`,
   `sInf (P.obj '' P.feasibleSet) ≤ sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ)`, and
   `sInf (P.obj '' P.lpFeasibleSet) ≤ sInf (semiCoarseObj P Φ '' semiCoarseLPFeasibleSet P Φ)`.
3. **Profile extraction and exact equivalence**: extracting the `n` block profiles of any feasible
   point produces a valid profile family, and whenever a valid profile family `Φ` includes the
   block profiles of an optimal fine-scale solution `ptStar`, there exists an optimal semi-coarse
   solution lifting to `ptStar`, and conversely every optimal semi-coarse solution lifts to an
   optimal fine-scale solution with equal objective value.
4. **Strictness and incomparability witnesses**: when optimal fine-scale profiles are omitted from
   `Φ`, the primal coarsening upper bound can be strictly larger than the true MILP optimum, and
   the coarse MILP is incomparable with the original MILP (neither a tightening nor a relaxation).
5. **LP relaxation of the original two-stage MILP**: `TwoStageMILP.IsLPFeasible` and
   `TwoStageMILP.lpFeasibleSet` relax binary integrality of `y` and `x` to `[0, 1]`, yielding
   `TwoStageMILP.IsFeasible.isLP`, `TwoStageMILP.feasibleSet_subset_lpFeasibleSet`, and
   `TwoStageMILP.sInf_lp_le_sInf_milp`.
6. **Canonical `MixedBinaryProgram` bridges**: `twoStageMixedBinaryProgram`,
   `semiCoarseMixedBinaryProgram`, and `coarseMixedBinaryProgram` package the original,
   semi-coarse, and coarse MILPs as `MixedBinaryProgram` instances with
   exact MIP and LP relaxation feasibility equivalences (`isFeasible_iff_isMIPFeasible`,
   `isLPFeasible_iff_isLPRelaxFeasible`, `isSemiCoarseFeasible_iff_isMIPFeasible`,
   `isSemiCoarseLPFeasible_iff_isLPRelaxFeasible`, `isCoarseFeasible_iff_isMIPFeasible`,
   `isCoarseLPFeasible_iff_isLPRelaxFeasible`).

## Main declarations

- **Feasibility of lifted points**: `isBinaryVec_liftPoint_x`, `isUnitIntervalVec_liftPoint_x`,
  `liftPoint_w_nonneg`, `liftPoint_v_bounds`, `isFeasible_liftPoint_of_isSemiCoarseFeasible`,
  `isLPFeasible_liftPoint_of_isSemiCoarseLPFeasible`,
  `liftPoint_image_semiCoarseFeasibleSet_subset`,
  `liftPoint_image_semiCoarseLPFeasibleSet_subset`.
- **Primal tightening and upper bounds**: `semiCoarseObj_image_semiCoarseFeasibleSet_subset`,
  `semiCoarseObj_image_semiCoarseLPFeasibleSet_subset`, `min_obj_le_semiCoarseObj`,
  `sInf_milp_le_sInf_semiCoarse`, `sInf_milpLP_le_sInf_semiCoarseLP`.
- **Profile inclusion, extraction, and exactness**: `IncludesPointProfiles`,
  `extractProfileFamily`, `extractProfileFamily_isValid`,
  `includesPointProfiles_extractProfileFamily`,
  `exists_semiCoarseFeasible_lift_eq_of_includesPointProfiles`,
  `exists_optimal_semiCoarse_eq_of_includesPointProfiles`,
  `isMinOn_liftPoint_of_isMinOn_semiCoarse_of_includesPointProfiles`,
  `sInf_semiCoarse_eq_sInf_milp_of_includesPointProfiles`,
  `exists_optimal_semiCoarse_extractProfileFamily`.
- **Strict gap and incomparability witnesses**: `exists_strict_gap_primalCoarsening`,
  `exists_coarse_vs_milp_incomparable_witnesses`.
- **LP relaxation of the original MILP**: `TwoStageMILP.IsLPFeasible`,
  `TwoStageMILP.isLPFeasible_def`, `TwoStageMILP.isLPFeasible_iff`,
  `TwoStageMILP.IsFeasible.isLP`, `TwoStageMILP.lpFeasibleSet`,
  `TwoStageMILP.lpFeasibleSet_def`, `TwoStageMILP.mem_lpFeasibleSet_iff`,
  `TwoStageMILP.feasibleSet_subset_lpFeasibleSet`, `TwoStageMILP.sInf_lp_le_sInf_milp`.
- **Canonical `MixedBinaryProgram` bridges**: `twoStageMixedBinaryProgram`,
  `isFeasible_iff_isMIPFeasible`, `isLPFeasible_iff_isLPRelaxFeasible`,
  `semiCoarseMixedBinaryProgram`, `isSemiCoarseFeasible_iff_isMIPFeasible`,
  `isSemiCoarseLPFeasible_iff_isLPRelaxFeasible`, `coarseMixedBinaryProgram`,
  `isCoarseFeasible_iff_isMIPFeasible`, `isCoarseLPFeasible_iff_isLPRelaxFeasible`.

## Source correspondence

- `intro.tex`:
  - Section 1, `(1.1)` (`\label{S:Intro}`, `\label{E:MILP}`): `twoStageMixedBinaryProgram`,
    `isFeasible_iff_isMIPFeasible`, `isLPFeasible_iff_isLPRelaxFeasible`.
- `multilevelMIP.tex`:
  - Section 2.1, Proposition 2.1 (`\label{P:aggMILP-feas}`, `(2.14)` `\label{E:finevars}`,
    lines 137–180): `isBinaryVec_liftPoint_x`, `isUnitIntervalVec_liftPoint_x`,
    `liftPoint_w_nonneg`, `liftPoint_v_bounds`, `isFeasible_liftPoint_of_isSemiCoarseFeasible`,
    `isLPFeasible_liftPoint_of_isSemiCoarseLPFeasible`,
    `liftPoint_image_semiCoarseFeasibleSet_subset`,
    `liftPoint_image_semiCoarseLPFeasibleSet_subset`.
  - Section 2.1, Proposition 2.2 (`\label{P:aggMILP-upper}`, lines 184–202):
    `semiCoarseObj_image_semiCoarseFeasibleSet_subset`,
    `semiCoarseObj_image_semiCoarseLPFeasibleSet_subset`, `min_obj_le_semiCoarseObj`,
    `sInf_milp_le_sInf_semiCoarse`, `sInf_milpLP_le_sInf_semiCoarseLP`,
    `IncludesPointProfiles`, `extractProfileFamily`, `extractProfileFamily_isValid`,
    `includesPointProfiles_extractProfileFamily`,
    `exists_semiCoarseFeasible_lift_eq_of_includesPointProfiles`,
    `exists_optimal_semiCoarse_eq_of_includesPointProfiles`,
    `isMinOn_liftPoint_of_isMinOn_semiCoarse_of_includesPointProfiles`,
    `sInf_semiCoarse_eq_sInf_milp_of_includesPointProfiles`,
    `exists_optimal_semiCoarse_extractProfileFamily`, `exists_strict_gap_primalCoarsening`.
  - Section 2.1, `(2.13)` (`\label{E:aggMILP}`, lines 122–131) & Section 2.2, `(2.16)`
    (`\label{E:coarseMILP}`, lines 239–248): `semiCoarseMixedBinaryProgram`,
    `isSemiCoarseFeasible_iff_isMIPFeasible`, `isSemiCoarseLPFeasible_iff_isLPRelaxFeasible`,
    `coarseMixedBinaryProgram`, `isCoarseFeasible_iff_isMIPFeasible`,
    `isCoarseLPFeasible_iff_isLPRelaxFeasible`.
- `concl.tex`:
  - Section 5 (`\label{sec.concl}`, line 9): `TwoStageMILP.IsLPFeasible`,
    `TwoStageMILP.isLPFeasible_def`, `TwoStageMILP.isLPFeasible_iff`,
    `TwoStageMILP.IsFeasible.isLP`, `TwoStageMILP.lpFeasibleSet`,
    `TwoStageMILP.lpFeasibleSet_def`, `TwoStageMILP.mem_lpFeasibleSet_iff`,
    `TwoStageMILP.feasibleSet_subset_lpFeasibleSet`, `TwoStageMILP.sInf_lp_le_sInf_milp`,
    `sInf_milpLP_le_sInf_semiCoarseLP`, `exists_coarse_vs_milp_incomparable_witnesses`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

namespace TwoLevelMILP

/-! ### Fine-scale feasibility of lifted semi-coarse solutions -/

section LiftedFeasibility

variable {m n δ K J : ℕ} {I : Fin K → ℕ}

/-- If every on-off profile `Φ.Xbar k` is binary, `pt.xbar` is binary, and at most one profile is
selected per block (`∑ k, pt.xbar (i, k) ≤ 1`), then the lifted vector `(liftPoint Φ pt).x` is
binary. -/
theorem isBinaryVec_liftPoint_x {Φ : ProfileFamily δ K J I} {pt : SemiCoarsePoint m n K J I}
    (hX : ∀ k, IsBinaryVec (Φ.Xbar k)) (hxbar : IsBinaryVec pt.xbar)
    (hxSum : ∀ i, ∑ k, pt.xbar (i, k) ≤ 1) :
    IsBinaryVec (liftPoint Φ pt).x := by
  rw [isBinaryVec_iff]
  rintro ⟨i, h⟩
  rw [liftPoint_x]
  by_cases hEx : ∃ k₀ : Fin K, pt.xbar (i, k₀) ≠ 0
  · rcases hEx with ⟨k₀, hk₀⟩
    have hk₀One : pt.xbar (i, k₀) = 1 :=
      (isBinaryVec_iff.mp hxbar (i, k₀)).eq_one_of_ne_zero hk₀
    have hOtherZero : ∀ k : Fin K, k ≠ k₀ → pt.xbar (i, k) = 0 := by
      intro k hkNe
      by_contra hkNz
      have hkOne : pt.xbar (i, k) = 1 :=
        (isBinaryVec_iff.mp hxbar (i, k)).eq_one_of_ne_zero hkNz
      have hTwoLe : pt.xbar (i, k₀) + pt.xbar (i, k) ≤ ∑ k' : Fin K, pt.xbar (i, k') :=
        Finset.add_le_sum (fun k' _ ↦ (isBinaryVec_iff.mp hxbar (i, k')).nonneg)
          (Finset.mem_univ k₀) (Finset.mem_univ k) hkNe.symm
      linarith [hxSum i]
    rw [Finset.sum_eq_single k₀
      (fun k _ hkNe ↦ by rw [hOtherZero k hkNe, zero_mul])
      (fun hk₀Abs ↦ (hk₀Abs (Finset.mem_univ k₀)).elim)]
    rw [hk₀One, one_mul]
    exact isBinaryVec_iff.mp (hX k₀) h
  · push Not at hEx
    have hZero : ∑ k : Fin K, pt.xbar (i, k) * Φ.Xbar k h = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hEx k, zero_mul]
    rw [hZero]
    exact isBinary_zero

/-- If every operational profile `Φ.Wbar j` is componentwise nonnegative and `pt.wbar` has
nonnegative weights, then `(liftPoint Φ pt).w` is componentwise nonnegative. -/
theorem liftPoint_w_nonneg {Φ : ProfileFamily δ K J I} {pt : SemiCoarsePoint m n K J I}
    (hW : ∀ j h, 0 ≤ Φ.Wbar j h) (hwbar : ∀ ij, 0 ≤ pt.wbar ij) (t : Fin n × Fin δ) :
    0 ≤ (liftPoint Φ pt).w t := by
  rcases t with ⟨i, h⟩
  rw [liftPoint_w]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwbar (i, j)) (hW j h)

/-- If every switched profile `Φ.Vbar k j` satisfies
`L * Φ.Xbar k h ≤ Φ.Vbar k j h ≤ U * Φ.Xbar k h`, the weights `pt.vbar` lie in `[0, 1]`, and
`∑ j, pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)` for each block `i` and profile `k`, then the lifted
vector `(liftPoint Φ pt).v` satisfies the switching bounds
`L * (liftPoint Φ pt).x t ≤ (liftPoint Φ pt).v t ≤ U * (liftPoint Φ pt).x t`. -/
theorem liftPoint_v_bounds {L U : ℝ} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I}
    (hV : ∀ k j h, L * Φ.Xbar k h ≤ Φ.Vbar k j h ∧ Φ.Vbar k j h ≤ U * Φ.Xbar k h)
    (hvbar : IsUnitIntervalVec pt.vbar)
    (hvSum : ∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k))
    (t : Fin n × Fin δ) :
    L * (liftPoint Φ pt).x t ≤ (liftPoint Φ pt).v t ∧
      (liftPoint Φ pt).v t ≤ U * (liftPoint Φ pt).x t := by
  rcases t with ⟨i, h⟩
  have hvNonneg : ∀ kj : Σ k : Fin K, Fin (I k), 0 ≤ pt.vbar (i, kj) :=
    fun kj ↦ (isUnitIntervalVec_iff.mp hvbar (i, kj)).1
  have hScale (c : ℝ) :
      ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) * (c * Φ.Xbar kj.1 h) =
        c * (liftPoint Φ pt).x (i, h) := by
    rw [Fintype.sum_sigma, liftPoint_x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) * (c * Φ.Xbar k h)
        = (∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩)) * (c * Φ.Xbar k h) :=
          (Finset.sum_mul _ _ _).symm
      _ = pt.xbar (i, k) * (c * Φ.Xbar k h) := by rw [hvSum i k]
      _ = c * (pt.xbar (i, k) * Φ.Xbar k h) := by ring
  rw [liftPoint_v]
  refine ⟨?_, ?_⟩
  · rw [← hScale L]
    exact Finset.sum_le_sum fun kj _ ↦ mul_le_mul_of_nonneg_left (hV kj.1 kj.2 h).1 (hvNonneg kj)
  · rw [← hScale U]
    exact Finset.sum_le_sum fun kj _ ↦ mul_le_mul_of_nonneg_left (hV kj.1 kj.2 h).2 (hvNonneg kj)

/-- Every feasible point of the semi-coarse MILP associated with a valid `δ`-profile family `Φ`
lifts via `liftPoint Φ` to a feasible point of the original two-stage MILP `P`. -/
theorem isFeasible_liftPoint_of_isSemiCoarseFeasible {R : Type*}
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I} {pt : SemiCoarsePoint m n K J I}
    (hValid : Φ.IsValid P.L P.U) (hFeas : IsSemiCoarseFeasible P Φ pt) :
    P.IsFeasible (liftPoint Φ pt) := by
  rcases isSemiCoarseFeasible_iff.mp hFeas with ⟨hProf, hCon⟩
  rw [TwoStageMILP.isFeasible_iff]
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [← semiCoarseConstraintLHS_eq_liftPoint]
    exact hCon r
  · rw [liftPoint_y]
    exact hProf.y_binary
  · exact isBinaryVec_liftPoint_x hValid.xbar_binary hProf.xbar_binary hProf.sum_xbar_le_one
  · exact liftPoint_v_bounds hValid.vbar_bounds hProf.vbar_unit hProf.sum_vbar_eq
  · exact liftPoint_w_nonneg hValid.wbar_nonneg
      (fun ij ↦ (isUnitIntervalVec_iff.mp hProf.wbar_unit ij).1)

/-- For a valid profile family `Φ`, the image of `semiCoarseFeasibleSet P Φ` under `liftPoint Φ`
is contained in `P.feasibleSet`. -/
theorem liftPoint_image_semiCoarseFeasibleSet_subset {R : Type*}
    (P : TwoStageMILP m n δ R) {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) :
    liftPoint Φ '' semiCoarseFeasibleSet P Φ ⊆ P.feasibleSet := by
  rintro _ ⟨pt, hpt, rfl⟩
  exact (P.mem_feasibleSet_iff).mpr
    (isFeasible_liftPoint_of_isSemiCoarseFeasible hValid (mem_semiCoarseFeasibleSet_iff.mp hpt))

end LiftedFeasibility

/-! ### Primal tightening and objective upper bound -/

section TighteningUpperBound

variable {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}

/-- For a valid profile family `Φ`, the set of attainable semi-coarse objective values is a subset
of the set of attainable objective values of the original MILP `P`. -/
theorem semiCoarseObj_image_semiCoarseFeasibleSet_subset
    (P : TwoStageMILP m n δ R) {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) :
    semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ ⊆ P.obj '' P.feasibleSet := by
  rintro _ ⟨pt, hpt, rfl⟩
  exact ⟨liftPoint Φ pt, liftPoint_image_semiCoarseFeasibleSet_subset P hValid ⟨pt, hpt, rfl⟩,
    (semiCoarseObj_eq_liftPoint P Φ pt).symm⟩

/-- Primal coarsening upper-bound inequality: if `ptStar` minimizes `P.obj` over `P.feasibleSet`
and `Φ` is a valid profile family, then `P.obj ptStar ≤ semiCoarseObj P Φ ptSemi` for every
semi-coarse feasible point `ptSemi`. -/
theorem min_obj_le_semiCoarseObj {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {ptStar : Point m n δ} {ptSemi : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn P.obj P.feasibleSet ptStar) (hValid : Φ.IsValid P.L P.U)
    (hSemi : IsSemiCoarseFeasible P Φ ptSemi) :
    P.obj ptStar ≤ semiCoarseObj P Φ ptSemi := by
  rw [semiCoarseObj_eq_liftPoint]
  exact isMinOn_iff.mp hMin (liftPoint Φ ptSemi)
    ((P.mem_feasibleSet_iff).mpr
      (isFeasible_liftPoint_of_isSemiCoarseFeasible hValid hSemi))

/-- Infimal-value primal coarsening bound: when `Φ` is valid, the semi-coarse MILP is feasible,
and the original MILP objective is bounded below on `P.feasibleSet`, the infimal value of `P` is
at most the infimal value of the semi-coarse MILP. -/
theorem sInf_milp_le_sInf_semiCoarse {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) (hNonempty : (semiCoarseFeasibleSet P Φ).Nonempty)
    (hBdd : BddBelow (P.obj '' P.feasibleSet)) :
    sInf (P.obj '' P.feasibleSet) ≤
      sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) :=
  csInf_le_csInf hBdd (hNonempty.image (semiCoarseObj P Φ))
    (semiCoarseObj_image_semiCoarseFeasibleSet_subset P hValid)

end TighteningUpperBound

/-! ### Profile extraction and exact equivalence under optimal profile inclusion -/

section ProfileInclusionAndEquivalence

private lemma isLeast_image_of_isMinOn {α : Type*} {f : α → ℝ} {s : Set α} {a : α}
    (ha : a ∈ s) (hMin : IsMinOn f s a) :
    IsLeast (f '' s) (f a) :=
  ⟨⟨a, ha, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact isMinOn_iff.mp hMin b hb⟩

section InclusionAndExtraction

variable {m n δ K J : ℕ} {I : Fin K → ℕ}

/-- A profile family `Φ : ProfileFamily δ K J I` includes the block profiles of a fine-scale point
`pt : Point m n δ` if for every block `i : Fin n`, `Φ` contains a binary/switched profile pair
`(Xbar k, Vbar k j)` matching `(pt.x (i, ·), pt.v (i, ·))` and a nonnegative operational profile
`Wbar jw` matching `pt.w (i, ·)`. -/
def IncludesPointProfiles (Φ : ProfileFamily δ K J I) (pt : Point m n δ) : Prop :=
  (∀ i : Fin n, ∃ (k : Fin K) (j : Fin (I k)),
    (∀ h : Fin δ, Φ.Xbar k h = pt.x (i, h)) ∧
      (∀ h : Fin δ, Φ.Vbar k j h = pt.v (i, h))) ∧
    (∀ i : Fin n, ∃ jw : Fin J, ∀ h : Fin δ, Φ.Wbar jw h = pt.w (i, h))

lemma includesPointProfiles_def (Φ : ProfileFamily δ K J I) (pt : Point m n δ) :
    IncludesPointProfiles Φ pt =
      ((∀ i : Fin n, ∃ (k : Fin K) (j : Fin (I k)),
        (∀ h : Fin δ, Φ.Xbar k h = pt.x (i, h)) ∧
          (∀ h : Fin δ, Φ.Vbar k j h = pt.v (i, h))) ∧
        (∀ i : Fin n, ∃ jw : Fin J, ∀ h : Fin δ, Φ.Wbar jw h = pt.w (i, h))) := rfl

@[simp, grind =]
lemma includesPointProfiles_iff {Φ : ProfileFamily δ K J I} {pt : Point m n δ} :
    IncludesPointProfiles Φ pt ↔
      (∀ i : Fin n, ∃ (k : Fin K) (j : Fin (I k)),
        (∀ h : Fin δ, Φ.Xbar k h = pt.x (i, h)) ∧
          (∀ h : Fin δ, Φ.Vbar k j h = pt.v (i, h))) ∧
        (∀ i : Fin n, ∃ jw : Fin J, ∀ h : Fin δ, Φ.Wbar jw h = pt.w (i, h)) := Iff.rfl

/-- Profile family extracted directly from the `n` blocks of a fine-scale point
`pt : Point m n δ`, with one binary profile, one associated switched profile, and one operational
`w`-profile per block `i : Fin n`. -/
def extractProfileFamily (pt : Point m n δ) : ProfileFamily δ n n (fun _ ↦ 1) where
  Xbar i h := pt.x (i, h)
  Vbar i _ h := pt.v (i, h)
  Wbar i h := pt.w (i, h)

lemma extractProfileFamily_def (pt : Point m n δ) :
    extractProfileFamily pt =
      { Xbar := fun i h ↦ pt.x (i, h)
        Vbar := fun i _ h ↦ pt.v (i, h)
        Wbar := fun i h ↦ pt.w (i, h) } := rfl

@[simp, grind =]
lemma extractProfileFamily_xbar (pt : Point m n δ) (i : Fin n) (h : Fin δ) :
    (extractProfileFamily pt).Xbar i h = pt.x (i, h) := rfl

@[simp, grind =]
lemma extractProfileFamily_vbar (pt : Point m n δ) (i : Fin n) (j : Fin 1) (h : Fin δ) :
    (extractProfileFamily pt).Vbar i j h = pt.v (i, h) := rfl

@[simp, grind =]
lemma extractProfileFamily_wbar (pt : Point m n δ) (i : Fin n) (h : Fin δ) :
    (extractProfileFamily pt).Wbar i h = pt.w (i, h) := rfl

/-- Extracting the block profiles of any feasible point `pt` of `P` yields a valid profile family
with respect to `P.L` and `P.U`. -/
theorem extractProfileFamily_isValid {R : Type*} {P : TwoStageMILP m n δ R} {pt : Point m n δ}
    (hFeas : P.IsFeasible pt) :
    (extractProfileFamily pt).IsValid P.L P.U := by
  rw [ProfileFamily.isValid_iff]
  refine ⟨fun i ↦ ?_, fun i _ h ↦ hFeas.v_bounds (i, h), fun i h ↦ hFeas.w_nonneg (i, h)⟩
  rw [isBinaryVec_iff]
  intro h
  exact isBinaryVec_iff.mp hFeas.x_binary (i, h)

/-- The extracted profile family `extractProfileFamily pt` includes all block profiles of `pt`. -/
theorem includesPointProfiles_extractProfileFamily (pt : Point m n δ) :
    IncludesPointProfiles (extractProfileFamily pt) pt :=
  ⟨fun i ↦ ⟨i, 0, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun i ↦ ⟨i, fun _ ↦ rfl⟩⟩

end InclusionAndExtraction

section Equivalence

variable {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}

/-- If `pt` is feasible in `P` and `Φ` includes the block profiles of `pt`, then there exists a
semi-coarse feasible point `ptSemi` that lifts back to `pt` and achieves the exact objective value
`P.obj pt`. -/
theorem exists_semiCoarseFeasible_lift_eq_of_includesPointProfiles
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I} {pt : Point m n δ}
    (hFeas : P.IsFeasible pt) (hInc : IncludesPointProfiles Φ pt) :
    ∃ ptSemi : SemiCoarsePoint m n K J I,
      IsSemiCoarseFeasible P Φ ptSemi ∧
        liftPoint Φ ptSemi = pt ∧
        semiCoarseObj P Φ ptSemi = P.obj pt := by
  classical
  rcases includesPointProfiles_iff.mp hInc with ⟨hXV, hW⟩
  let kSel : Fin n → Fin K := fun i ↦ (hXV i).choose
  let jSel : (i : Fin n) → Fin (I (kSel i)) := fun i ↦ (hXV i).choose_spec.choose
  have hkSel : ∀ (i : Fin n) (h : Fin δ), Φ.Xbar (kSel i) h = pt.x (i, h) :=
    fun i ↦ (hXV i).choose_spec.choose_spec.1
  have hjSel : ∀ (i : Fin n) (h : Fin δ), Φ.Vbar (kSel i) (jSel i) h = pt.v (i, h) :=
    fun i ↦ (hXV i).choose_spec.choose_spec.2
  let jwSel : Fin n → Fin J := fun i ↦ (hW i).choose
  have hjwSel : ∀ (i : Fin n) (h : Fin δ), Φ.Wbar (jwSel i) h = pt.w (i, h) :=
    fun i ↦ (hW i).choose_spec
  let ptSemi : SemiCoarsePoint m n K J I :=
    { y := pt.y
      xbar := fun ik ↦ if ik.2 = kSel ik.1 then 1 else 0
      vbar := fun ikj ↦ if ikj.2 = ⟨kSel ikj.1, jSel ikj.1⟩ then 1 else 0
      wbar := fun ij ↦ if ij.2 = jwSel ij.1 then 1 else 0 }
  have hLift : liftPoint Φ ptSemi = pt := by
    ext t
    · rfl
    · rcases t with ⟨i, h⟩
      rw [liftPoint_x]
      simp only [ptSemi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hkSel]
    · rcases t with ⟨i, h⟩
      rw [liftPoint_v]
      simp only [ptSemi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hjSel]
    · rcases t with ⟨i, h⟩
      rw [liftPoint_w]
      simp only [ptSemi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hjwSel]
  have hProf : IsSemiCoarseProfileFeasible ptSemi := by
    refine isSemiCoarseProfileFeasible_of_sum_eq_xbar hFeas.y_binary ?_ ?_ ?_ ?_ ?_ ?_
    · rw [isBinaryVec_iff]
      intro ik
      exact isBinary_ite _
    · intro i
      simp only [ptSemi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
    · rw [isUnitIntervalVec_iff]
      intro ikj
      exact (isBinary_ite _).mem_Icc
    · intro i k
      by_cases hk : k = kSel i
      · subst hk
        have hEq : ∀ j : Fin (I (kSel i)),
            ptSemi.vbar (i, ⟨kSel i, j⟩) = if j = jSel i then 1 else 0 := by
          intro j
          simp [ptSemi]
        rw [Finset.sum_congr rfl fun j _ ↦ hEq j]
        simp only [ptSemi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have hZero : ∀ j : Fin (I k), ptSemi.vbar (i, ⟨k, j⟩) = 0 := by
          intro j
          simp only [ptSemi, Sigma.mk.inj_iff, hk, false_and, ↓reduceIte]
        rw [Finset.sum_eq_zero fun j _ ↦ hZero j]
        simp only [ptSemi, hk, ↓reduceIte]
    · rw [isUnitIntervalVec_iff]
      intro ij
      exact (isBinary_ite _).mem_Icc
    · intro i
      simp only [ptSemi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
  have hSemiFeas : IsSemiCoarseFeasible P Φ ptSemi := by
    rw [isSemiCoarseFeasible_iff]
    refine ⟨hProf, fun r ↦ ?_⟩
    rw [semiCoarseConstraintLHS_eq_liftPoint, hLift]
    exact hFeas.constraints r
  have hObj : semiCoarseObj P Φ ptSemi = P.obj pt := by
    rw [semiCoarseObj_eq_liftPoint, hLift]
  exact ⟨ptSemi, hSemiFeas, hLift, hObj⟩

/-- Exactness of primal coarsening under optimal profile inclusion: if `Φ` is valid and includes
the block profiles of a global minimizer `ptStar` of `P`, then there exists a global minimizer
`ptSemi` of the semi-coarse MILP that lifts to `ptStar` and has equal objective value
`semiCoarseObj P Φ ptSemi = P.obj ptStar`. -/
theorem exists_optimal_semiCoarse_eq_of_includesPointProfiles
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I} {ptStar : Point m n δ}
    (hValid : Φ.IsValid P.L P.U) (hStarFeas : ptStar ∈ P.feasibleSet)
    (hStarMin : IsMinOn P.obj P.feasibleSet ptStar) (hInc : IncludesPointProfiles Φ ptStar) :
    ∃ ptSemi ∈ semiCoarseFeasibleSet P Φ,
      liftPoint Φ ptSemi = ptStar ∧
        IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) ptSemi ∧
        semiCoarseObj P Φ ptSemi = P.obj ptStar := by
  rcases exists_semiCoarseFeasible_lift_eq_of_includesPointProfiles
      ((P.mem_feasibleSet_iff).mp hStarFeas) hInc with ⟨ptSemi, hSemi, hLift, hObj⟩
  refine ⟨ptSemi, mem_semiCoarseFeasibleSet_iff.mpr hSemi, hLift, ?_, hObj⟩
  rw [isMinOn_iff]
  intro q hq
  rw [hObj]
  exact min_obj_le_semiCoarseObj hStarMin hValid (mem_semiCoarseFeasibleSet_iff.mp hq)

/-- Converse optimal-solution lifting in Proposition 2.2: if `Φ` is valid and includes the block
profiles of a global minimizer `ptStar` of `P`, then any global minimizer `ptSemi` of the
semi-coarse MILP lifts via `liftPoint Φ` to a global minimizer of `P` with objective value equal to
`P.obj ptStar`. -/
theorem isMinOn_liftPoint_of_isMinOn_semiCoarse_of_includesPointProfiles
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {ptStar : Point m n δ} {ptSemi : SemiCoarsePoint m n K J I}
    (hValid : Φ.IsValid P.L P.U) (hStarFeas : ptStar ∈ P.feasibleSet)
    (hStarMin : IsMinOn P.obj P.feasibleSet ptStar) (hInc : IncludesPointProfiles Φ ptStar)
    (hSemiFeas : ptSemi ∈ semiCoarseFeasibleSet P Φ)
    (hSemiMin : IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) ptSemi) :
    liftPoint Φ ptSemi ∈ P.feasibleSet ∧
      IsMinOn P.obj P.feasibleSet (liftPoint Φ ptSemi) ∧
      P.obj (liftPoint Φ ptSemi) = P.obj ptStar := by
  have hLiftFeas : liftPoint Φ ptSemi ∈ P.feasibleSet :=
    liftPoint_image_semiCoarseFeasibleSet_subset P hValid ⟨ptSemi, hSemiFeas, rfl⟩
  have hLe1 : P.obj ptStar ≤ P.obj (liftPoint Φ ptSemi) :=
    isMinOn_iff.mp hStarMin (liftPoint Φ ptSemi) hLiftFeas
  rcases exists_semiCoarseFeasible_lift_eq_of_includesPointProfiles
      ((P.mem_feasibleSet_iff).mp hStarFeas) hInc with ⟨ptSemiStar, hSemiStar, _, hObjStar⟩
  have hLe2 : P.obj (liftPoint Φ ptSemi) ≤ P.obj ptStar := by
    rw [← semiCoarseObj_eq_liftPoint, ← hObjStar]
    exact isMinOn_iff.mp hSemiMin ptSemiStar (mem_semiCoarseFeasibleSet_iff.mpr hSemiStar)
  have hObjEq : P.obj (liftPoint Φ ptSemi) = P.obj ptStar := le_antisymm hLe2 hLe1
  refine ⟨hLiftFeas, ?_, hObjEq⟩
  rw [isMinOn_iff]
  intro q hq
  rw [hObjEq]
  exact isMinOn_iff.mp hStarMin q hq

/-- Optimal-value equivalence under optimal profile inclusion: if `Φ` is valid and includes the
block profiles of a global minimizer `ptStar` of `P`, then the infimal objective values of the
semi-coarse MILP and the original MILP coincide. -/
theorem sInf_semiCoarse_eq_sInf_milp_of_includesPointProfiles
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I} {ptStar : Point m n δ}
    (hValid : Φ.IsValid P.L P.U) (hStarFeas : ptStar ∈ P.feasibleSet)
    (hStarMin : IsMinOn P.obj P.feasibleSet ptStar) (hInc : IncludesPointProfiles Φ ptStar) :
    sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) =
      sInf (P.obj '' P.feasibleSet) := by
  rcases exists_optimal_semiCoarse_eq_of_includesPointProfiles hValid hStarFeas hStarMin hInc with
    ⟨ptSemi, hSemiMem, _, hSemiMin, hObjEq⟩
  rw [(isLeast_image_of_isMinOn hSemiMem hSemiMin).csInf_eq, hObjEq,
    (isLeast_image_of_isMinOn hStarFeas hStarMin).csInf_eq]

/-- Extracting profiles directly from a global minimizer `ptStar` of `P` yields an equivalent
semi-coarse MILP with a global minimizer lifting back to `ptStar` at the same optimal objective
value. -/
theorem exists_optimal_semiCoarse_extractProfileFamily
    {P : TwoStageMILP m n δ R} {ptStar : Point m n δ}
    (hStarFeas : ptStar ∈ P.feasibleSet) (hStarMin : IsMinOn P.obj P.feasibleSet ptStar) :
    ∃ ptSemi ∈ semiCoarseFeasibleSet P (extractProfileFamily ptStar),
      liftPoint (extractProfileFamily ptStar) ptSemi = ptStar ∧
        IsMinOn (semiCoarseObj P (extractProfileFamily ptStar))
          (semiCoarseFeasibleSet P (extractProfileFamily ptStar)) ptSemi ∧
        semiCoarseObj P (extractProfileFamily ptStar) ptSemi = P.obj ptStar :=
  exists_optimal_semiCoarse_eq_of_includesPointProfiles
    (extractProfileFamily_isValid ((P.mem_feasibleSet_iff).mp hStarFeas))
    hStarFeas hStarMin (includesPointProfiles_extractProfileFamily ptStar)

end Equivalence

end ProfileInclusionAndEquivalence

/-! ### Strictness witness when optimal profiles are omitted -/

section StrictGapWitness

/-- Concrete non-degenerate witness (`m = 1, n = 2, δ = 2, K = 2, J = 2, P.L = 1 < P.U = 2`)
showing that when the optimal fine-scale profiles are not included in a valid profile family `Φ`,
the semi-coarse optimal objective value can be strictly greater than the original MILP optimal
objective value (`-2 < 0`). -/
theorem exists_strict_gap_primalCoarsening :
    ∃ (P : TwoStageMILP 1 2 2 (Fin 2 × Fin 2))
      (Φ : ProfileFamily 2 2 2 (fun _ ↦ 1))
      (ptStar : Point 1 2 2)
      (ptSemiStar : SemiCoarsePoint 1 2 2 2 (fun _ ↦ 1)),
      P.L < P.U ∧
      Φ.IsValid P.L P.U ∧
      ¬ IncludesPointProfiles Φ ptStar ∧
      ptStar ∈ P.feasibleSet ∧
      IsMinOn P.obj P.feasibleSet ptStar ∧
      ptSemiStar ∈ semiCoarseFeasibleSet P Φ ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) ptSemiStar ∧
      P.obj ptStar < semiCoarseObj P Φ ptSemiStar ∧
      sInf (P.obj '' P.feasibleSet) <
        sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) := by
  let P : TwoStageMILP 1 2 2 (Fin 2 × Fin 2) :=
    { a := fun _ ↦ 1
      b := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then -4 else 2
      c := fun _ ↦ 1
      d := fun _ ↦ 1
      A := Matrix.of fun _ _ ↦ -1
      B := 1
      C := 0
      D := 0
      f := fun _ ↦ 0
      L := 1
      U := 2 }
  let Φ : ProfileFamily 2 2 2 (fun _ ↦ 1) :=
    { Xbar := fun k h ↦ if (k : ℕ) = 0 then 1 else (if (h : ℕ) = 0 then 0 else 1)
      Vbar := fun k _ h ↦ if (k : ℕ) = 0 then 1 else (if (h : ℕ) = 0 then 0 else 1)
      Wbar := fun j _ ↦ if (j : ℕ) = 0 then 0 else 1 }
  let ptStar : Point 1 2 2 :=
    { y := fun _ ↦ 1
      x := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      v := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      w := fun _ ↦ 0 }
  let ptSemiStar : SemiCoarsePoint 1 2 2 2 (fun _ ↦ 1) :=
    { y := fun _ ↦ 0
      xbar := fun _ ↦ 0
      vbar := fun _ ↦ 0
      wbar := fun _ ↦ 0 }
  have hValid : Φ.IsValid P.L P.U := by
    rw [ProfileFamily.isValid_iff]
    refine ⟨?_, fun k j h ↦ ?_, ?_⟩
    · simp only [Fin.forall_fin_two, isBinaryVec_iff, isBinary_iff, Φ]
      norm_num
    · fin_cases k <;> fin_cases j <;> fin_cases h <;> (simp only [P, Φ]; norm_num)
    · simp only [Fin.forall_fin_two, Φ]
      norm_num
  have hNotInc : ¬ IncludesPointProfiles Φ ptStar := by
    intro hInc
    rcases (includesPointProfiles_iff.mp hInc).1 0 with ⟨k, _, hk, _⟩
    fin_cases k
    · have hk1 := hk 1
      simp only [Φ, ptStar] at hk1
      norm_num at hk1
    · have hk0 := hk 0
      simp only [Φ, ptStar] at hk0
      norm_num at hk0
  have hStarFeas : ptStar ∈ P.feasibleSet := by
    rw [P.mem_feasibleSet_iff, TwoStageMILP.isFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.forall, Fin.forall_fin_two, TwoStageMILP.constraintLHS_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.one_apply, Prod.mk.injEq, Matrix.zero_apply, zero_mul, add_zero, P, ptStar]
      norm_num
    · simp only [isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptStar]
      norm_num
    · simp only [isBinaryVec_iff, Prod.forall, Fin.forall_fin_two, isBinary_iff, ptStar]
      norm_num
    · simp only [Prod.forall, Fin.forall_fin_two, P, ptStar]
      norm_num
    · simp only [ptStar, le_refl, implies_true]
  have hStarObj : P.obj ptStar = -2 := by
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P, ptStar]
    norm_num
  have hStarMin : IsMinOn P.obj P.feasibleSet ptStar := by
    rw [isMinOn_iff]
    intro pt hpt
    have hF := (P.mem_feasibleSet_iff).mp hpt
    have hCon00 := hF.constraints (0, 0)
    simp only [TwoStageMILP.constraintLHS_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.zero_apply, zero_mul, add_zero, P] at hCon00
    norm_num at hCon00
    have hx00Bin := isBinaryVec_iff.mp hF.x_binary (0, 0)
    have hy0 := (isBinaryVec_iff.mp hF.y_binary 0).nonneg
    have hx := fun t ↦ (isBinaryVec_iff.mp hF.x_binary t).nonneg
    have hv := fun t ↦ (hF.v_bounds t).1
    have hw := hF.w_nonneg
    simp only [P, one_mul] at hv
    rw [hStarObj]
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P]
    norm_num
    rcases (isBinary_iff _).mp hx00Bin with hx0 | hx1 <;>
      linarith [hy0, hx (0, 1), hx (1, 0), hx (1, 1),
        hv (0, 0), hv (0, 1), hv (1, 0), hv (1, 1),
        hw (0, 0), hw (0, 1), hw (1, 0), hw (1, 1)]
  have hSemiStarFeas : ptSemiStar ∈ semiCoarseFeasibleSet P Φ := by
    rw [mem_semiCoarseFeasibleSet_iff, isSemiCoarseFeasible_iff]
    refine ⟨isSemiCoarseProfileFeasible_of_sum_eq_xbar ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp only [isBinaryVec_iff, ptSemiStar, isBinary_zero, implies_true]
    · simp only [isBinaryVec_iff, ptSemiStar, isBinary_zero, implies_true]
    · simp only [ptSemiStar, Finset.sum_const_zero, zero_le_one, implies_true]
    · simp only [isUnitIntervalVec_iff, ptSemiStar, le_refl, zero_le_one, and_self, implies_true]
    · simp only [ptSemiStar, Finset.sum_const_zero, implies_true]
    · simp only [isUnitIntervalVec_iff, ptSemiStar, le_refl, zero_le_one, and_self, implies_true]
    · simp only [ptSemiStar, Finset.sum_const_zero, zero_le_one, implies_true]
    · simp only [semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, ptSemiStar, mul_zero,
        Finset.sum_const_zero, add_zero, P, le_refl, implies_true]
  have hSemiStarObj : semiCoarseObj P Φ ptSemiStar = 0 := by
    simp only [semiCoarseObj_apply, dotProduct, ptSemiStar, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hSemiStarMin : IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) ptSemiStar := by
    rw [isMinOn_iff]
    intro q hq
    have hqSemi := mem_semiCoarseFeasibleSet_iff.mp hq
    have hqProf := (isSemiCoarseFeasible_iff.mp hqSemi).1
    have hLiftFeas := isFeasible_liftPoint_of_isSemiCoarseFeasible hValid hqSemi
    set pt := liftPoint Φ q
    have hCon00 := hLiftFeas.constraints (0, 0)
    simp only [TwoStageMILP.constraintLHS_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.zero_apply, zero_mul, add_zero, P] at hCon00
    norm_num at hCon00
    have hx00Eq : pt.x (0, 0) = q.xbar (0, 0) := by
      simp only [pt, liftPoint_x, Fin.sum_univ_two, Φ]
      norm_num
    have hx01Eq : pt.x (0, 1) = q.xbar (0, 0) + q.xbar (0, 1) := by
      simp only [pt, liftPoint_x, Fin.sum_univ_two, Φ]
      norm_num
    have hxbar := fun ik ↦ (isBinaryVec_iff.mp hqProf.xbar_binary ik).nonneg
    have hx := fun t ↦ (isBinaryVec_iff.mp hLiftFeas.x_binary t).nonneg
    have hv := fun t ↦ (hLiftFeas.v_bounds t).1
    have hw := hLiftFeas.w_nonneg
    simp only [P, one_mul] at hv
    rw [hSemiStarObj, semiCoarseObj_eq_liftPoint]
    change 0 ≤ P.obj pt
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P]
    norm_num
    linarith [hxbar (0, 0), hxbar (0, 1), hx (1, 0), hx (1, 1),
      hv (0, 0), hv (0, 1), hv (1, 0), hv (1, 1),
      hw (0, 0), hw (0, 1), hw (1, 0), hw (1, 1)]
  have hStrictObj : P.obj ptStar < semiCoarseObj P Φ ptSemiStar := by
    linarith [hStarObj, hSemiStarObj]
  have hStrictInf :
      sInf (P.obj '' P.feasibleSet) <
        sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) := by
    rw [(isLeast_image_of_isMinOn hStarFeas hStarMin).csInf_eq,
      (isLeast_image_of_isMinOn hSemiStarFeas hSemiStarMin).csInf_eq]
    exact hStrictObj
  exact ⟨P, Φ, ptStar, ptSemiStar, by norm_num [P], hValid, hNotInc, hStarFeas, hStarMin,
    hSemiStarFeas, hSemiStarMin, hStrictObj, hStrictInf⟩

end StrictGapWitness

/-! ### LP relaxation of the original two-stage MILP -/

section OriginalLPRelaxation

/-- LP-relaxation feasibility of a decision vector `pt` in the two-stage MILP `P`, obtained by
relaxing the binary integrality constraints on `pt.y` and `pt.x` to unit-interval bounds `[0, 1]`.
-/
def TwoStageMILP.IsLPFeasible {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (pt : Point m n δ) : Prop :=
  (∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
    IsUnitIntervalVec pt.y ∧
    IsUnitIntervalVec pt.x ∧
    (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
    (∀ t, 0 ≤ pt.w t)

lemma TwoStageMILP.isLPFeasible_def {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (pt : Point m n δ) :
    P.IsLPFeasible pt =
      ((∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
        IsUnitIntervalVec pt.y ∧
        IsUnitIntervalVec pt.x ∧
        (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
        (∀ t, 0 ≤ pt.w t)) := rfl

@[simp, grind =]
lemma TwoStageMILP.isLPFeasible_iff {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (pt : Point m n δ) :
    P.IsLPFeasible pt ↔
      (∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
        IsUnitIntervalVec pt.y ∧
        IsUnitIntervalVec pt.x ∧
        (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
        (∀ t, 0 ≤ pt.w t) := Iff.rfl

lemma TwoStageMILP.IsLPFeasible.constraints {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsLPFeasible pt) (r : R) :
    P.constraintLHS pt r ≤ P.f r := h.1 r

lemma TwoStageMILP.IsLPFeasible.y_unit {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsLPFeasible pt) :
    IsUnitIntervalVec pt.y := h.2.1

lemma TwoStageMILP.IsLPFeasible.x_unit {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsLPFeasible pt) :
    IsUnitIntervalVec pt.x := h.2.2.1

lemma TwoStageMILP.IsLPFeasible.v_bounds {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsLPFeasible pt)
    (t : Fin n × Fin δ) :
    P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t := h.2.2.2.1 t

lemma TwoStageMILP.IsLPFeasible.w_nonneg {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsLPFeasible pt)
    (t : Fin n × Fin δ) :
    0 ≤ pt.w t := h.2.2.2.2 t

/-- Every MILP-feasible point of `P` is feasible in the LP relaxation of `P`. -/
theorem TwoStageMILP.IsFeasible.isLP {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} (h : P.IsFeasible pt) :
    P.IsLPFeasible pt :=
  ⟨h.constraints, h.y_binary.isUnitIntervalVec, h.x_binary.isUnitIntervalVec,
    h.v_bounds, h.w_nonneg⟩

/-- Feasible set of the LP relaxation of the two-stage MILP `P`. -/
def TwoStageMILP.lpFeasibleSet {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R) :
    Set (Point m n δ) :=
  {pt | P.IsLPFeasible pt}

lemma TwoStageMILP.lpFeasibleSet_def {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R) :
    P.lpFeasibleSet = {pt | P.IsLPFeasible pt} := rfl

@[simp, grind =]
lemma TwoStageMILP.mem_lpFeasibleSet_iff {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) {pt : Point m n δ} :
    pt ∈ P.lpFeasibleSet ↔ P.IsLPFeasible pt := Iff.rfl

/-- The MILP feasible set of `P` is contained in its LP relaxation feasible set. -/
theorem TwoStageMILP.feasibleSet_subset_lpFeasibleSet {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) :
    P.feasibleSet ⊆ P.lpFeasibleSet :=
  fun _ h ↦ h.isLP

/-- LP relaxation lower bound: when `P` is feasible and its objective is bounded below on
`P.lpFeasibleSet`, the infimal value of the LP relaxation is at most the infimal value of `P`. -/
theorem TwoStageMILP.sInf_lp_le_sInf_milp {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (hNe : P.feasibleSet.Nonempty)
    (hBdd : BddBelow (P.obj '' P.lpFeasibleSet)) :
    sInf (P.obj '' P.lpFeasibleSet) ≤ sInf (P.obj '' P.feasibleSet) :=
  csInf_le_csInf hBdd (hNe.image P.obj) (Set.image_mono P.feasibleSet_subset_lpFeasibleSet)

end OriginalLPRelaxation

/-! ### LP relaxation primal coarsening bound -/

section SemiCoarseLPRelaxationBound

variable {m n δ K J : ℕ} {I : Fin K → ℕ}

/-- If every on-off profile `Φ.Xbar k` is binary, `pt.xbar` lies in `[0, 1]`, and at most one
unit of profile weight is selected per block (`∑ k, pt.xbar (i, k) ≤ 1`), then the lifted vector
`(liftPoint Φ pt).x` lies in `[0, 1]`. -/
theorem isUnitIntervalVec_liftPoint_x {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} (hX : ∀ k, IsBinaryVec (Φ.Xbar k))
    (hxbar : IsUnitIntervalVec pt.xbar) (hxSum : ∀ i, ∑ k, pt.xbar (i, k) ≤ 1) :
    IsUnitIntervalVec (liftPoint Φ pt).x := by
  rw [isUnitIntervalVec_iff]
  rintro ⟨i, h⟩
  rw [liftPoint_x]
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (isUnitIntervalVec_iff.mp hxbar (i, k)).1
    (isBinaryVec_iff.mp (hX k) h).nonneg, ?_⟩
  calc
    ∑ k, pt.xbar (i, k) * Φ.Xbar k h
      ≤ ∑ k, pt.xbar (i, k) * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (isBinaryVec_iff.mp (hX k) h).le_one
          (isUnitIntervalVec_iff.mp hxbar (i, k)).1
    _ = ∑ k, pt.xbar (i, k) := by simp only [mul_one]
    _ ≤ 1 := hxSum i

/-- Every LP-relaxation feasible point of the semi-coarse MILP associated with a valid `δ`-profile
family `Φ` lifts via `liftPoint Φ` to an LP-relaxation feasible point of `P`. -/
theorem isLPFeasible_liftPoint_of_isSemiCoarseLPFeasible {R : Type*}
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I} {pt : SemiCoarsePoint m n K J I}
    (hValid : Φ.IsValid P.L P.U) (hFeas : IsSemiCoarseLPFeasible P Φ pt) :
    P.IsLPFeasible (liftPoint Φ pt) := by
  rcases isSemiCoarseLPFeasible_iff.mp hFeas with ⟨hProf, hCon⟩
  rcases isSemiCoarseLPProfileFeasible_iff.mp hProf with ⟨hy, hx, hxSum, hv, hvSum, _, hw, _⟩
  rw [TwoStageMILP.isLPFeasible_iff]
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [← semiCoarseConstraintLHS_eq_liftPoint]
    exact hCon r
  · rw [liftPoint_y]
    exact hy
  · exact isUnitIntervalVec_liftPoint_x hValid.xbar_binary hx hxSum
  · exact liftPoint_v_bounds hValid.vbar_bounds hv hvSum
  · exact liftPoint_w_nonneg hValid.wbar_nonneg
      (fun ij ↦ (isUnitIntervalVec_iff.mp hw ij).1)

/-- For a valid profile family `Φ`, the image of `semiCoarseLPFeasibleSet P Φ` under
`liftPoint Φ` is contained in `P.lpFeasibleSet`. -/
theorem liftPoint_image_semiCoarseLPFeasibleSet_subset {R : Type*}
    (P : TwoStageMILP m n δ R) {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) :
    liftPoint Φ '' semiCoarseLPFeasibleSet P Φ ⊆ P.lpFeasibleSet := by
  rintro _ ⟨pt, hpt, rfl⟩
  exact (P.mem_lpFeasibleSet_iff).mpr
    (isLPFeasible_liftPoint_of_isSemiCoarseLPFeasible hValid
      (mem_semiCoarseLPFeasibleSet_iff.mp hpt))

/-- For a valid profile family `Φ`, the set of attainable semi-coarse LP-relaxation objective
values is a subset of the set of attainable LP-relaxation objective values of `P`. -/
theorem semiCoarseObj_image_semiCoarseLPFeasibleSet_subset {R : Type*}
    (P : TwoStageMILP m n δ R) {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) :
    semiCoarseObj P Φ '' semiCoarseLPFeasibleSet P Φ ⊆ P.obj '' P.lpFeasibleSet := by
  rintro _ ⟨pt, hpt, rfl⟩
  exact ⟨liftPoint Φ pt, liftPoint_image_semiCoarseLPFeasibleSet_subset P hValid ⟨pt, hpt, rfl⟩,
    (semiCoarseObj_eq_liftPoint P Φ pt).symm⟩

/-- LP-relaxation primal coarsening bound: when `Φ` is valid, the semi-coarse LP relaxation is
feasible, and `P.obj` is bounded below on `P.lpFeasibleSet`, the infimal LP-relaxation value of
`P` is at most the infimal LP-relaxation value of the semi-coarse model. -/
theorem sInf_milpLP_le_sInf_semiCoarseLP {R : Type*}
    (P : TwoStageMILP m n δ R) {Φ : ProfileFamily δ K J I}
    (hValid : Φ.IsValid P.L P.U) (hNonempty : (semiCoarseLPFeasibleSet P Φ).Nonempty)
    (hBdd : BddBelow (P.obj '' P.lpFeasibleSet)) :
    sInf (P.obj '' P.lpFeasibleSet) ≤
      sInf (semiCoarseObj P Φ '' semiCoarseLPFeasibleSet P Φ) :=
  csInf_le_csInf hBdd (hNonempty.image (semiCoarseObj P Φ))
    (semiCoarseObj_image_semiCoarseLPFeasibleSet_subset P hValid)

end SemiCoarseLPRelaxationBound

/-! ### Canonical `MixedBinaryProgram` bridges -/

section MixedBinaryProgramBridges

private lemma isBinaryVec_sum_elim_iff {α β : Type*} (y : α → ℝ) (x : β → ℝ) :
    IsBinaryVec (Sum.elim y x) ↔ IsBinaryVec y ∧ IsBinaryVec x := by
  simp only [isBinaryVec_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

private lemma isUnitIntervalVec_sum_elim_iff {α β : Type*} (y : α → ℝ) (x : β → ℝ) :
    IsUnitIntervalVec (Sum.elim y x) ↔ IsUnitIntervalVec y ∧ IsUnitIntervalVec x := by
  simp only [isUnitIntervalVec_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

private lemma sum_elim_comp_inl {α β : Type*} (y : α → ℝ) (x : β → ℝ) :
    Sum.elim y x ∘ Sum.inl = y := rfl

private lemma sum_elim_comp_inr {α β : Type*} (y : α → ℝ) (x : β → ℝ) :
    Sum.elim y x ∘ Sum.inr = x := rfl

/-- Canonical `MixedBinaryProgram` representation of the original two-stage MILP `P`,
packing `(y, x)` into the binary variable block `Fin m ⊕ (Fin n × Fin δ)` and `(v, w)` into
`((Fin n × Fin δ) → ℝ) × ((Fin n × Fin δ) → ℝ)`. -/
def twoStageMixedBinaryProgram {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R) :
    MixedBinaryProgram (Fin m ⊕ (Fin n × Fin δ))
      (((Fin n × Fin δ) → ℝ) × ((Fin n × Fin δ) → ℝ)) where
  obj yx vw :=
    P.obj { y := yx ∘ Sum.inl, x := yx ∘ Sum.inr, v := vw.1, w := vw.2 }
  constraintSet :=
    {p | (∀ t, P.L * p.1 (Sum.inr t) ≤ p.2.1 t ∧ p.2.1 t ≤ P.U * p.1 (Sum.inr t)) ∧
      (∀ t, 0 ≤ p.2.2 t) ∧
      ∀ r : R,
        P.constraintLHS
          { y := p.1 ∘ Sum.inl, x := p.1 ∘ Sum.inr, v := p.2.1, w := p.2.2 } r ≤
          P.f r}

lemma twoStageMixedBinaryProgram_def {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R) :
    twoStageMixedBinaryProgram P =
      { obj := fun yx vw ↦
          P.obj { y := yx ∘ Sum.inl, x := yx ∘ Sum.inr, v := vw.1, w := vw.2 }
        constraintSet :=
          {p | (∀ t, P.L * p.1 (Sum.inr t) ≤ p.2.1 t ∧ p.2.1 t ≤ P.U * p.1 (Sum.inr t)) ∧
            (∀ t, 0 ≤ p.2.2 t) ∧
            ∀ r : R,
              P.constraintLHS
                { y := p.1 ∘ Sum.inl, x := p.1 ∘ Sum.inr, v := p.2.1, w := p.2.2 } r ≤
                P.f r} } := rfl

lemma twoStageMixedBinaryProgram_obj {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R)
    (yx : Fin m ⊕ (Fin n × Fin δ) → ℝ)
    (vw : ((Fin n × Fin δ) → ℝ) × ((Fin n × Fin δ) → ℝ)) :
    (twoStageMixedBinaryProgram P).obj yx vw =
      P.obj { y := yx ∘ Sum.inl, x := yx ∘ Sum.inr, v := vw.1, w := vw.2 } := rfl

lemma twoStageMixedBinaryProgram_constraintSet {m n δ : ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) :
    (twoStageMixedBinaryProgram P).constraintSet =
      {p | (∀ t, P.L * p.1 (Sum.inr t) ≤ p.2.1 t ∧ p.2.1 t ≤ P.U * p.1 (Sum.inr t)) ∧
        (∀ t, 0 ≤ p.2.2 t) ∧
        ∀ r : R,
          P.constraintLHS
            { y := p.1 ∘ Sum.inl, x := p.1 ∘ Sum.inr, v := p.2.1, w := p.2.2 } r ≤
            P.f r} := rfl

/-- A point `pt` is feasible in the original two-stage MILP `P` if and only if
`(Sum.elim pt.y pt.x, (pt.v, pt.w))` is MIP-feasible in `twoStageMixedBinaryProgram P`. -/
theorem isFeasible_iff_isMIPFeasible {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} :
    P.IsFeasible pt ↔
      (twoStageMixedBinaryProgram P).IsMIPFeasible (Sum.elim pt.y pt.x) (pt.v, pt.w) := by
  rw [TwoStageMILP.isFeasible_iff, MixedBinaryProgram.isMIPFeasible_iff,
    MixedBinaryProgram.constraints_iff, twoStageMixedBinaryProgram_constraintSet,
    Set.mem_ofPred_eq, isBinaryVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h2, h3⟩, h4, h5, h1⟩,
    fun ⟨⟨h2, h3⟩, h4, h5, h1⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A point `pt` is feasible in the LP relaxation of `P` if and only if
`(Sum.elim pt.y pt.x, (pt.v, pt.w))` is LP-relaxation feasible in
`twoStageMixedBinaryProgram P`. -/
theorem isLPFeasible_iff_isLPRelaxFeasible {m n δ : ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {pt : Point m n δ} :
    P.IsLPFeasible pt ↔
      (twoStageMixedBinaryProgram P).IsLPRelaxFeasible
        (Sum.elim pt.y pt.x) (pt.v, pt.w) := by
  rw [TwoStageMILP.isLPFeasible_iff, MixedBinaryProgram.isLPRelaxFeasible_iff,
    MixedBinaryProgram.constraints_iff, twoStageMixedBinaryProgram_constraintSet,
    Set.mem_ofPred_eq, isUnitIntervalVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h2, h3⟩, h4, h5, h1⟩,
    fun ⟨⟨h2, h3⟩, h4, h5, h1⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Canonical `MixedBinaryProgram` representation of the semi-coarse MILP `(P, Φ)`,
packing `(y, x̄)` into the binary variable block `Fin m ⊕ (Fin n × Fin K)` and `(v̄, w̄)` into
`((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)`. -/
def semiCoarseMixedBinaryProgram {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    MixedBinaryProgram (Fin m ⊕ (Fin n × Fin K))
      (((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)) where
  obj yx vw :=
    semiCoarseObj P Φ
      { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 }
  constraintSet :=
    {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
      IsUnitIntervalVec p.2.1 ∧
      (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
      (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
      IsUnitIntervalVec p.2.2 ∧
      (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
      ∀ r : R,
        semiCoarseConstraintLHS P Φ
          { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
          P.f r}

lemma semiCoarseMixedBinaryProgram_def {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    semiCoarseMixedBinaryProgram P Φ =
      { obj := fun yx vw ↦
          semiCoarseObj P Φ
            { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 }
        constraintSet :=
          {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
            IsUnitIntervalVec p.2.1 ∧
            (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
            (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
            IsUnitIntervalVec p.2.2 ∧
            (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
            ∀ r : R,
              semiCoarseConstraintLHS P Φ
                { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
                P.f r} } := rfl

lemma semiCoarseMixedBinaryProgram_obj {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (yx : Fin m ⊕ (Fin n × Fin K) → ℝ)
    (vw : ((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)) :
    (semiCoarseMixedBinaryProgram P Φ).obj yx vw =
      semiCoarseObj P Φ
        { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 } := rfl

lemma semiCoarseMixedBinaryProgram_constraintSet {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    (semiCoarseMixedBinaryProgram P Φ).constraintSet =
      {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
        IsUnitIntervalVec p.2.1 ∧
        (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
        IsUnitIntervalVec p.2.2 ∧
        (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
        ∀ r : R,
          semiCoarseConstraintLHS P Φ
            { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
            P.f r} := rfl

/-- A semi-coarse point `pt` is feasible in the semi-coarse MILP `(P, Φ)` if and only if
`(Sum.elim pt.y pt.xbar, (pt.vbar, pt.wbar))` is MIP-feasible in
`semiCoarseMixedBinaryProgram P Φ`. -/
theorem isSemiCoarseFeasible_iff_isMIPFeasible {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseFeasible P Φ pt ↔
      (semiCoarseMixedBinaryProgram P Φ).IsMIPFeasible
        (Sum.elim pt.y pt.xbar) (pt.vbar, pt.wbar) := by
  rw [isSemiCoarseFeasible_iff, isSemiCoarseProfileFeasible_iff,
    MixedBinaryProgram.isMIPFeasible_iff, MixedBinaryProgram.constraints_iff,
    semiCoarseMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq,
    isBinaryVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr, and_assoc]

/-- A semi-coarse point `pt` is feasible in the LP relaxation of `(P, Φ)` if and only if
`(Sum.elim pt.y pt.xbar, (pt.vbar, pt.wbar))` is LP-relaxation feasible in
`semiCoarseMixedBinaryProgram P Φ`. -/
theorem isSemiCoarseLPFeasible_iff_isLPRelaxFeasible {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}
    {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseLPFeasible P Φ pt ↔
      (semiCoarseMixedBinaryProgram P Φ).IsLPRelaxFeasible
        (Sum.elim pt.y pt.xbar) (pt.vbar, pt.wbar) := by
  rw [isSemiCoarseLPFeasible_iff, isSemiCoarseLPProfileFeasible_iff,
    MixedBinaryProgram.isLPRelaxFeasible_iff, MixedBinaryProgram.constraints_iff,
    semiCoarseMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq,
    isUnitIntervalVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr, and_assoc]

/-- Canonical `MixedBinaryProgram` representation of the coarse MILP `(P, Φ, S)`,
packing `(y, x̄)` into the binary variable block `Fin m ⊕ (Fin n × Fin K)` and `(v̄, w̄)` into
`((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)`. -/
def coarseMixedBinaryProgram {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    MixedBinaryProgram (Fin m ⊕ (Fin n × Fin K))
      (((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)) where
  obj yx vw :=
    semiCoarseObj P Φ
      { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 }
  constraintSet :=
    {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
      IsUnitIntervalVec p.2.1 ∧
      (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
      (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
      IsUnitIntervalVec p.2.2 ∧
      (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
      (∀ g : Fin M_c,
        coarseConstraintLHS P Φ
          { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } g ≤
          hatVec P.f g) ∧
      ∀ r ∈ S,
        semiCoarseConstraintLHS P Φ
          { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
          P.f r}

lemma coarseMixedBinaryProgram_def {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    coarseMixedBinaryProgram P Φ S =
      { obj := fun yx vw ↦
          semiCoarseObj P Φ
            { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 }
        constraintSet :=
          {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
            IsUnitIntervalVec p.2.1 ∧
            (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
            (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
            IsUnitIntervalVec p.2.2 ∧
            (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
            (∀ g : Fin M_c,
              coarseConstraintLHS P Φ
                { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } g ≤
                hatVec P.f g) ∧
            ∀ r ∈ S,
              semiCoarseConstraintLHS P Φ
                { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
                P.f r} } := rfl

lemma coarseMixedBinaryProgram_obj {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) (yx : Fin m ⊕ (Fin n × Fin K) → ℝ)
    (vw : ((Fin n × (Σ k : Fin K, Fin (I k))) → ℝ) × ((Fin n × Fin J) → ℝ)) :
    (coarseMixedBinaryProgram P Φ S).obj yx vw =
      semiCoarseObj P Φ
        { y := yx ∘ Sum.inl, xbar := yx ∘ Sum.inr, vbar := vw.1, wbar := vw.2 } := rfl

lemma coarseMixedBinaryProgram_constraintSet {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    (coarseMixedBinaryProgram P Φ S).constraintSet =
      {p | (∀ i, ∑ k, p.1 (Sum.inr (i, k)) ≤ 1) ∧
        IsUnitIntervalVec p.2.1 ∧
        (∀ i k, ∑ j : Fin (I k), p.2.1 (i, ⟨k, j⟩) = p.1 (Sum.inr (i, k))) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), p.2.1 (i, kj) ≤ 1) ∧
        IsUnitIntervalVec p.2.2 ∧
        (∀ i, ∑ j, p.2.2 (i, j) ≤ 1) ∧
        (∀ g : Fin M_c,
          coarseConstraintLHS P Φ
            { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } g ≤
            hatVec P.f g) ∧
        ∀ r ∈ S,
          semiCoarseConstraintLHS P Φ
            { y := p.1 ∘ Sum.inl, xbar := p.1 ∘ Sum.inr, vbar := p.2.1, wbar := p.2.2 } r ≤
            P.f r} := rfl

/-- A semi-coarse point `pt` is feasible in the coarse MILP `(P, Φ, S)` if and only if
`(Sum.elim pt.y pt.xbar, (pt.vbar, pt.wbar))` is MIP-feasible in
`coarseMixedBinaryProgram P Φ S`. -/
theorem isCoarseFeasible_iff_isMIPFeasible {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I} :
    IsCoarseFeasible P Φ S pt ↔
      (coarseMixedBinaryProgram P Φ S).IsMIPFeasible
        (Sum.elim pt.y pt.xbar) (pt.vbar, pt.wbar) := by
  rw [isCoarseFeasible_iff, isSemiCoarseProfileFeasible_iff,
    MixedBinaryProgram.isMIPFeasible_iff, MixedBinaryProgram.constraints_iff,
    coarseMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq,
    isBinaryVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr, and_assoc]

/-- A semi-coarse point `pt` is feasible in the LP relaxation of `(P, Φ, S)` if and only if
`(Sum.elim pt.y pt.xbar, (pt.vbar, pt.wbar))` is LP-relaxation feasible in
`coarseMixedBinaryProgram P Φ S`. -/
theorem isCoarseLPFeasible_iff_isLPRelaxFeasible {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I} :
    IsCoarseLPFeasible P Φ S pt ↔
      (coarseMixedBinaryProgram P Φ S).IsLPRelaxFeasible
        (Sum.elim pt.y pt.xbar) (pt.vbar, pt.wbar) := by
  rw [isCoarseLPFeasible_iff, isSemiCoarseLPProfileFeasible_iff,
    MixedBinaryProgram.isLPRelaxFeasible_iff, MixedBinaryProgram.constraints_iff,
    coarseMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq,
    isUnitIntervalVec_sum_elim_iff]
  dsimp only
  rw [sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [Sum.elim_inr, and_assoc]

end MixedBinaryProgramBridges

/-! ### Coarse versus original MILP incomparability witnesses -/

section CoarseIncomparabilityWitness

/-- Concrete non-degenerate witnesses `(P₁, Φ₁)` and `(P₂, Φ₂)` on
`m = 1, n = 2, δ = 2, K = 2, J = 2, M_c = 2, δ_c = 2` with `L = 1 < U = 2` establishing that the
coarse MILP `(E:coarseMILP)` is incomparable with the original two-stage MILP `(E:MILP)`:
1. In `(P₁, Φ₁)`, aggregating constraints strictly relaxes the MILP optimum (`0 < 2`), so the
   coarse MILP is not a tightening of the original MILP;
2. In `(P₂, Φ₂)`, omitting optimal fine-scale profiles strictly tightens the objective even after
   constraint aggregation (`-2 < 0`), so the coarse MILP is not a relaxation of the original MILP.
-/
theorem exists_coarse_vs_milp_incomparable_witnesses :
    ∃ (P₁ : TwoStageMILP 1 2 2 (Fin 2 × Fin 2))
      (Φ₁ : ProfileFamily 2 2 2 (fun _ ↦ 1))
      (P₂ : TwoStageMILP 1 2 2 (Fin 2 × Fin 2))
      (Φ₂ : ProfileFamily 2 2 2 (fun _ ↦ 1)),
      P₁.L < P₁.U ∧
      Φ₁.IsValid P₁.L P₁.U ∧
      sInf (semiCoarseObj P₁ Φ₁ '' coarseFeasibleSet P₁ Φ₁ ∅) <
        sInf (P₁.obj '' P₁.feasibleSet) ∧
      P₂.L < P₂.U ∧
      Φ₂.IsValid P₂.L P₂.U ∧
      sInf (P₂.obj '' P₂.feasibleSet) <
        sInf (semiCoarseObj P₂ Φ₂ '' coarseFeasibleSet P₂ Φ₂ ∅) := by
  let Φ : ProfileFamily 2 2 2 (fun _ ↦ 1) :=
    { Xbar := fun k h ↦ if (k : ℕ) = 0 then 1 else (if (h : ℕ) = 0 then 0 else 1)
      Vbar := fun k _ h ↦ if (k : ℕ) = 0 then 1 else (if (h : ℕ) = 0 then 0 else 1)
      Wbar := fun j _ ↦ if (j : ℕ) = 0 then 0 else 1 }
  have hΦValid : Φ.IsValid 1 2 := by
    rw [ProfileFamily.isValid_iff]
    refine ⟨?_, fun k j h ↦ ?_, ?_⟩
    · simp only [Fin.forall_fin_two, isBinaryVec_iff, isBinary_iff, Φ]
      norm_num
    · fin_cases k <;> fin_cases j <;> fin_cases h <;> (simp only [Φ]; norm_num)
    · simp only [Fin.forall_fin_two, Φ]
      norm_num
  let ptSemiZero : SemiCoarsePoint 1 2 2 2 (fun _ ↦ 1) :=
    { y := fun _ ↦ 0
      xbar := fun _ ↦ 0
      vbar := fun _ ↦ 0
      wbar := fun _ ↦ 0 }
  have hSemiZeroProf : IsSemiCoarseProfileFeasible ptSemiZero := by
    refine isSemiCoarseProfileFeasible_of_sum_eq_xbar ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [isBinaryVec_iff, ptSemiZero, isBinary_zero, implies_true]
    · simp only [isBinaryVec_iff, ptSemiZero, isBinary_zero, implies_true]
    · simp only [ptSemiZero, Finset.sum_const_zero, zero_le_one, implies_true]
    · simp only [isUnitIntervalVec_iff, ptSemiZero, le_refl, zero_le_one, and_self, implies_true]
    · simp only [ptSemiZero, Finset.sum_const_zero, implies_true]
    · simp only [isUnitIntervalVec_iff, ptSemiZero, le_refl, zero_le_one, and_self, implies_true]
    · simp only [ptSemiZero, Finset.sum_const_zero, zero_le_one, implies_true]
  let P₁ : TwoStageMILP 1 2 2 (Fin 2 × Fin 2) :=
    { a := fun _ ↦ 2
      b := fun _ ↦ 1
      c := fun _ ↦ 1
      d := fun _ ↦ 1
      A := Matrix.of fun r _ ↦ if (r.2 : ℕ) = 0 then -2 else 2
      B := 0
      C := 0
      D := 0
      f := fun r ↦ if (r.2 : ℕ) = 0 then -1 else 3
      L := 1
      U := 2 }
  have hCoarse₁Feas : ptSemiZero ∈ coarseFeasibleSet P₁ Φ ∅ := by
    refine mem_coarseFeasibleSet_iff.mpr
      ⟨hSemiZeroProf, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    simp only [Fin.forall_fin_two, coarseConstraintLHS_eq_hatVec, hatVec_apply,
      semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, ptSemiZero, mul_zero,
      Finset.sum_const_zero, add_zero, P₁]
    norm_num
  have hCoarse₁Obj : semiCoarseObj P₁ Φ ptSemiZero = 0 := by
    simp only [semiCoarseObj_apply, dotProduct, ptSemiZero, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hCoarse₁Min : IsMinOn (semiCoarseObj P₁ Φ) (coarseFeasibleSet P₁ Φ ∅) ptSemiZero := by
    rw [isMinOn_iff]
    intro q hq
    have hqProf := (isCoarseFeasible_iff.mp (mem_coarseFeasibleSet_iff.mp hq)).1
    set pt := liftPoint Φ q
    have hy0 : 0 ≤ P₁.a ⬝ᵥ pt.y := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by norm_num [P₁]) (isBinaryVec_iff.mp hqProf.y_binary i).nonneg
    have hxNonneg : ∀ t, 0 ≤ pt.x t := fun t ↦ (isBinaryVec_iff.mp
      (isBinaryVec_liftPoint_x hΦValid.xbar_binary hqProf.xbar_binary hqProf.sum_xbar_le_one)
      t).nonneg
    have hx0 : 0 ≤ P₁.b ⬝ᵥ pt.x :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁]) (hxNonneg t)
    have hv0 : 0 ≤ P₁.c ⬝ᵥ pt.v := Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁]) (by
      have hvt := (liftPoint_v_bounds hΦValid.vbar_bounds hqProf.vbar_unit hqProf.sum_vbar_eq t).1
      dsimp [P₁] at hvt
      rw [one_mul] at hvt
      exact le_trans (hxNonneg t) hvt)
    have hw0 : 0 ≤ P₁.d ⬝ᵥ pt.w := Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁])
      (liftPoint_w_nonneg hΦValid.wbar_nonneg
        (fun ij ↦ (isUnitIntervalVec_iff.mp hqProf.wbar_unit ij).1) t)
    rw [hCoarse₁Obj, semiCoarseObj_eq_liftPoint, TwoStageMILP.obj_apply]
    exact add_nonneg (add_nonneg (add_nonneg hy0 hx0) hv0) hw0
  let ptFine₁ : Point 1 2 2 :=
    { y := fun _ ↦ 1
      x := fun _ ↦ 0
      v := fun _ ↦ 0
      w := fun _ ↦ 0 }
  have hFine₁Feas : ptFine₁ ∈ P₁.feasibleSet := by
    rw [P₁.mem_feasibleSet_iff, TwoStageMILP.isFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.forall, Fin.forall_fin_two, TwoStageMILP.constraintLHS_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, P₁, ptFine₁]
      norm_num
    · simp only [isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptFine₁]
      norm_num
    · simp only [isBinaryVec_iff, ptFine₁, isBinary_zero, implies_true]
    · simp only [P₁, ptFine₁, mul_zero, le_refl, and_self, implies_true]
    · simp only [ptFine₁, le_refl, implies_true]
  have hFine₁Obj : P₁.obj ptFine₁ = 2 := by
    simp only [TwoStageMILP.obj_apply, dotProduct, Fin.sum_univ_one, P₁, ptFine₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    norm_num
  have hFine₁Min : IsMinOn P₁.obj P₁.feasibleSet ptFine₁ := by
    rw [isMinOn_iff]
    intro pt hpt
    have hF := (P₁.mem_feasibleSet_iff).mp hpt
    have hCon00 := hF.constraints (0, 0)
    simp only [TwoStageMILP.constraintLHS_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, P₁] at hCon00
    norm_num at hCon00
    have hy1 : pt.y 0 = 1 := by
      rcases (isBinary_iff _).mp (isBinaryVec_iff.mp hF.y_binary 0) with hy0 | hy1
      · linarith
      · exact hy1
    have hy0 : 2 ≤ P₁.a ⬝ᵥ pt.y := by
      simp only [dotProduct, Fin.sum_univ_one, P₁, hy1]
      norm_num
    have hxNonneg : ∀ t, 0 ≤ pt.x t := fun t ↦ (isBinaryVec_iff.mp hF.x_binary t).nonneg
    have hx0 : 0 ≤ P₁.b ⬝ᵥ pt.x :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁]) (hxNonneg t)
    have hv0 : 0 ≤ P₁.c ⬝ᵥ pt.v := Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁])
      (le_trans (by simpa [P₁] using hxNonneg t) (hF.v_bounds t).1)
    have hw0 : 0 ≤ P₁.d ⬝ᵥ pt.w :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (by norm_num [P₁]) (hF.w_nonneg t)
    rw [hFine₁Obj, TwoStageMILP.obj_apply]
    linarith
  have hStrict₁ :
      sInf (semiCoarseObj P₁ Φ '' coarseFeasibleSet P₁ Φ ∅) <
        sInf (P₁.obj '' P₁.feasibleSet) := by
    rw [(isLeast_image_of_isMinOn hCoarse₁Feas hCoarse₁Min).csInf_eq,
      (isLeast_image_of_isMinOn hFine₁Feas hFine₁Min).csInf_eq]
    linarith [hCoarse₁Obj, hFine₁Obj]
  let P₂ : TwoStageMILP 1 2 2 (Fin 2 × Fin 2) :=
    { a := fun _ ↦ 1
      b := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then -4 else 2
      c := fun _ ↦ 1
      d := fun _ ↦ 1
      A := Matrix.of fun _ _ ↦ -1
      B := 1
      C := 0
      D := 0
      f := fun _ ↦ 0
      L := 1
      U := 2 }
  let ptFine₂ : Point 1 2 2 :=
    { y := fun _ ↦ 1
      x := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      v := fun ih ↦ if (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      w := fun _ ↦ 0 }
  have hFine₂Feas : ptFine₂ ∈ P₂.feasibleSet := by
    rw [P₂.mem_feasibleSet_iff, TwoStageMILP.isFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.forall, Fin.forall_fin_two, TwoStageMILP.constraintLHS_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.one_apply, Prod.mk.injEq, Matrix.zero_apply, zero_mul, add_zero, P₂, ptFine₂]
      norm_num
    · simp only [isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptFine₂]
      norm_num
    · simp only [isBinaryVec_iff, Prod.forall, Fin.forall_fin_two, isBinary_iff, ptFine₂]
      norm_num
    · simp only [Prod.forall, Fin.forall_fin_two, P₂, ptFine₂]
      norm_num
    · simp only [ptFine₂, le_refl, implies_true]
  have hFine₂Obj : P₂.obj ptFine₂ = -2 := by
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P₂, ptFine₂]
    norm_num
  have hFine₂Min : IsMinOn P₂.obj P₂.feasibleSet ptFine₂ := by
    rw [isMinOn_iff]
    intro pt hpt
    have hF := (P₂.mem_feasibleSet_iff).mp hpt
    have hCon00 := hF.constraints (0, 0)
    simp only [TwoStageMILP.constraintLHS_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.zero_apply, zero_mul, add_zero, P₂] at hCon00
    norm_num at hCon00
    have hx00Bin := isBinaryVec_iff.mp hF.x_binary (0, 0)
    have hy0 := (isBinaryVec_iff.mp hF.y_binary 0).nonneg
    have hx := fun t ↦ (isBinaryVec_iff.mp hF.x_binary t).nonneg
    have hv := fun t ↦ (hF.v_bounds t).1
    have hw := hF.w_nonneg
    simp only [P₂, one_mul] at hv
    rw [hFine₂Obj]
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P₂]
    norm_num
    rcases (isBinary_iff _).mp hx00Bin with hx0 | hx1 <;>
      linarith [hy0, hx (0, 1), hx (1, 0), hx (1, 1),
        hv (0, 0), hv (0, 1), hv (1, 0), hv (1, 1),
        hw (0, 0), hw (0, 1), hw (1, 0), hw (1, 1)]
  have hCoarse₂Feas : ptSemiZero ∈ coarseFeasibleSet P₂ Φ ∅ := by
    refine mem_coarseFeasibleSet_iff.mpr
      ⟨hSemiZeroProf, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    simp only [Fin.forall_fin_two, coarseConstraintLHS_eq_hatVec, hatVec_apply,
      semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, ptSemiZero, mul_zero,
      Finset.sum_const_zero, add_zero, P₂, le_refl, and_self]
  have hCoarse₂Obj : semiCoarseObj P₂ Φ ptSemiZero = 0 := by
    simp only [semiCoarseObj_apply, dotProduct, ptSemiZero, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hCoarse₂Min : IsMinOn (semiCoarseObj P₂ Φ) (coarseFeasibleSet P₂ Φ ∅) ptSemiZero := by
    rw [isMinOn_iff]
    intro q hq
    have hqProf := (isCoarseFeasible_iff.mp (mem_coarseFeasibleSet_iff.mp hq)).1
    set pt := liftPoint Φ q
    have hx00Eq : pt.x (0, 0) = q.xbar (0, 0) := by
      simp only [pt, liftPoint_x, Fin.sum_univ_two, Φ]
      norm_num
    have hx01Eq : pt.x (0, 1) = q.xbar (0, 0) + q.xbar (0, 1) := by
      simp only [pt, liftPoint_x, Fin.sum_univ_two, Φ]
      norm_num
    have hy0 : 0 ≤ pt.y 0 := (isBinaryVec_iff.mp hqProf.y_binary 0).nonneg
    have hxbar := fun ik ↦ (isBinaryVec_iff.mp hqProf.xbar_binary ik).nonneg
    have hx : ∀ t, 0 ≤ pt.x t := fun t ↦ (isBinaryVec_iff.mp
      (isBinaryVec_liftPoint_x hΦValid.xbar_binary hqProf.xbar_binary hqProf.sum_xbar_le_one)
      t).nonneg
    have hv : ∀ t, pt.x t ≤ pt.v t := fun t ↦ by
      have hvt := (liftPoint_v_bounds hΦValid.vbar_bounds hqProf.vbar_unit hqProf.sum_vbar_eq t).1
      dsimp [P₂] at hvt
      rwa [one_mul] at hvt
    have hw : ∀ t, 0 ≤ pt.w t := liftPoint_w_nonneg hΦValid.wbar_nonneg
      (fun ij ↦ (isUnitIntervalVec_iff.mp hqProf.wbar_unit ij).1)
    rw [hCoarse₂Obj, semiCoarseObj_eq_liftPoint]
    change 0 ≤ P₂.obj pt
    simp only [TwoStageMILP.obj_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, P₂]
    norm_num
    linarith [hx00Eq, hx01Eq, hy0, hxbar (0, 0), hxbar (0, 1), hx (1, 0), hx (1, 1),
      hv (0, 0), hv (0, 1), hv (1, 0), hv (1, 1),
      hw (0, 0), hw (0, 1), hw (1, 0), hw (1, 1)]
  have hStrict₂ :
      sInf (P₂.obj '' P₂.feasibleSet) <
        sInf (semiCoarseObj P₂ Φ '' coarseFeasibleSet P₂ Φ ∅) := by
    rw [(isLeast_image_of_isMinOn hFine₂Feas hFine₂Min).csInf_eq,
      (isLeast_image_of_isMinOn hCoarse₂Feas hCoarse₂Min).csInf_eq]
    linarith [hFine₂Obj, hCoarse₂Obj]
  exact ⟨P₁, Φ, P₂, Φ, by norm_num [P₁], hΦValid, hStrict₁, by norm_num [P₂], hΦValid, hStrict₂⟩

end CoarseIncomparabilityWitness

end TwoLevelMILP

end Papers.arxiv_1504_04589
