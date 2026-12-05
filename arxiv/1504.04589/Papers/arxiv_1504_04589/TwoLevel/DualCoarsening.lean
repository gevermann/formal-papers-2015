module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_1504_04589.TwoLevel.Defs

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Dual Constraint Coarsening, Iterative Cut Generation, and Objective Gap (`arXiv:1504.04589v1`)

Formalization of the dual constraint-coarsening properties, the LP warm-start and MILP iterative
violated-constraint generation algorithm, its compactness/attainability, execution-trace existence,
finite-step termination, and exactness for the semi-coarse MILP, and the relative objective gap
between semi-coarse and coarse iterates from Sections 2.2 and 4.5 of Fu Lin, Sven Leyffer, and
Todd Munson, *A Two-Level Approach to Large Mixed-Integer Programs with Application to Cogeneration
in Energy-Efficient Buildings* (`arXiv:1504.04589v1`, `{multilevelMIP,results}.tex`).

All definitions and theorems live in `namespace Papers.arxiv_1504_04589.TwoLevelMILP`.

## Main declarations

- **Coarse relaxation, cut monotonicity, and full-cut equivalence**:
  `isCoarseFeasible_of_isSemiCoarseFeasible`, `isCoarseLPFeasible_of_isSemiCoarseLPFeasible`,
  `semiCoarseFeasibleSet_subset_coarseFeasibleSet`,
  `semiCoarseLPFeasibleSet_subset_coarseLPFeasibleSet`, `isCoarseFeasible_antitone_cuts`,
  `isCoarseLPFeasible_antitone_cuts`, `coarseFeasibleSet_antitone`,
  `coarseLPFeasibleSet_antitone`, `isCoarseFeasible_univ_iff`, `coarseFeasibleSet_univ_eq`,
  `isCoarseLPFeasible_univ_iff`, `coarseLPFeasibleSet_univ_eq`.
- **Boundedness below and coarse lower-bound properties**:
  `bddBelow_semiCoarseObj_coarseLPFeasibleSet`, `bddBelow_semiCoarseObj_coarseFeasibleSet`,
  `bddBelow_semiCoarseObj_semiCoarseLPFeasibleSet`,
  `bddBelow_semiCoarseObj_semiCoarseFeasibleSet`, `coarseObj_le_semiCoarseObj_of_isMinOn`,
  `coarseLPObj_le_semiCoarseLPObj_of_isMinOn`, `sInf_coarse_le_sInf_semiCoarse`,
  `sInf_coarseLP_le_sInf_semiCoarseLP`, `sInf_coarse_antitone_cuts`.
- **Violated semi-coarse constraints**: `violatedConstraints`, `mem_violatedConstraints_iff`,
  `violatedConstraints_eq_empty_iff`, `violatedConstraints_nonempty_iff`,
  `isSemiCoarseFeasible_iff_violatedConstraints_eq_empty`,
  `isSemiCoarseLPFeasible_iff_violatedConstraints_eq_empty`,
  `disjoint_violatedConstraints_of_isCoarseLPFeasible`,
  `disjoint_violatedConstraints_of_isCoarseFeasible`.
- **Two-phase iterative cut-generation traces, finite termination, and semi-coarse optimality**:
  `IsLPWarmStartTrace`, `IsMILPPhaseTrace`, `monotone_cuts_of_lpWarmStartTrace`,
  `monotone_cuts_of_milpPhaseTrace`, `monotone_obj_of_lpWarmStartTrace`,
  `monotone_obj_of_milpPhaseTrace`, `stationary_of_lpWarmStartTrace`,
  `stationary_of_milpPhaseTrace`, `coarseLP_optimal_of_semiCoarseLPFeasible`,
  `coarseMILP_optimal_of_semiCoarseFeasible`,
  `coarseMILP_optimal_of_violatedConstraints_eq_empty`,
  `sInf_semiCoarse_eq_of_coarseMILP_optimal`, `lpWarmStart_finite_termination`,
  `milpPhase_finite_termination`, `milpPhase_terminates_at_semiCoarse_optimal`,
  `lpWarmStart_then_milpPhase_terminates`.
- **Compactness, attainability, and general execution-trace existence**:
  `exists_isMinOn_coarseLPFeasibleSet`, `exists_isMinOn_coarseFeasibleSet`,
  `exists_isMinOn_semiCoarseLPFeasibleSet`, `exists_isMinOn_semiCoarseFeasibleSet`,
  `exists_lpWarmStartTrace`, `exists_milpPhaseTrace`, `exists_twoPhase_convergence`.
- **Relative objective gap**: `coarseRelativeGap`, `coarseRelativeGap_eq_relativeOptimalityGap`,
  `coarseRelativeGap_eq_relativeIntegralityGap`, `coarseRelativeGap_self`,
  `coarseRelativeGap_nonneg`, `coarseRelativeGap_le_one_of_nonneg`,
  `antitone_coarseRelativeGap_of_milpPhaseTrace`,
  `exists_coarseRelativeGap_eq_zero_of_milpPhaseTrace`.
- **Intended-domain non-vacuity witnesses**: `exists_nontrivial_dualCoarsening_traces`.

## Source correspondence

- `multilevelMIP.tex`:
  - Section 2.2, `(2.16)` (`\label{E:coarseMILP}`, lines 250–257): relaxation of the semi-coarse
    model `(2.13)` (`\label{E:aggMILP}`) by the coarse model `(2.16)` (`\label{E:coarseMILP}`),
    cut-set monotonicity, full-cut equivalence (`coarseFeasibleSet_univ_eq`,
    `coarseLPFeasibleSet_univ_eq`), and lower bounds (`coarseObj_le_semiCoarseObj_of_isMinOn`,
    `sInf_coarse_le_sInf_semiCoarse`).
  - Section 2.2, Algorithm 1 (`\label{alg.coarseMILP}`, lines 259–285): `violatedConstraints`,
    `IsLPWarmStartTrace`, `IsMILPPhaseTrace`, `exists_isMinOn_coarseLPFeasibleSet`,
    `exists_isMinOn_coarseFeasibleSet`, `exists_lpWarmStartTrace`, `exists_milpPhaseTrace`,
    `lpWarmStart_finite_termination`, `milpPhase_finite_termination`,
    `monotone_obj_of_lpWarmStartTrace`, and `monotone_obj_of_milpPhaseTrace`.
  - Section 2.2, Proposition 2.3 (`\label{P:coarseMILP}`, lines 287–293):
    `coarseMILP_optimal_of_semiCoarseFeasible`,
    `coarseMILP_optimal_of_violatedConstraints_eq_empty`,
    `milpPhase_terminates_at_semiCoarse_optimal`, `lpWarmStart_then_milpPhase_terminates`, and
    `exists_twoPhase_convergence`.
- `results.tex`:
  - Section 4.5, equation `(4.21)` (`\label{sec.coarsesol}`, `\label{eq.gap}`, lines 264–272):
    `coarseRelativeGap`, `coarseRelativeGap_nonneg`,
    `antitone_coarseRelativeGap_of_milpPhaseTrace`, and
    `exists_coarseRelativeGap_eq_zero_of_milpPhaseTrace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

namespace TwoLevelMILP

/-! ### 1. Coarse relaxation, cut-set monotonicity, full-cut equivalence, and lower bounds -/

section CoarseRelaxation

variable {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}

/-- Every feasible point of the semi-coarse MILP is feasible in the coarse MILP augmented with any
finite set `S` of individual constraints, since row aggregation preserves componentwise
inequalities and all individual constraints in `S` hold. -/
theorem isCoarseFeasible_of_isSemiCoarseFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseFeasible P Φ pt) :
    IsCoarseFeasible P Φ S pt := by
  rw [isSemiCoarseFeasible_iff] at h
  rw [isCoarseFeasible_iff]
  refine ⟨h.1, fun g ↦ ?_, fun r _ ↦ h.2 r⟩
  rw [coarseConstraintLHS_eq_hatVec]
  exact hatVec_mono h.2 g

/-- Every feasible point of the LP relaxation of the semi-coarse MILP is feasible in the LP
relaxation of the coarse MILP augmented with any finite set `S` of individual constraints. -/
theorem isCoarseLPFeasible_of_isSemiCoarseLPFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseLPFeasible P Φ pt) :
    IsCoarseLPFeasible P Φ S pt := by
  rw [isSemiCoarseLPFeasible_iff] at h
  rw [isCoarseLPFeasible_iff]
  refine ⟨h.1, fun g ↦ ?_, fun r _ ↦ h.2 r⟩
  rw [coarseConstraintLHS_eq_hatVec]
  exact hatVec_mono h.2 g

/-- The feasible set of the semi-coarse MILP is contained in the feasible set of the coarse MILP
for every finite cut set `S`. -/
theorem semiCoarseFeasibleSet_subset_coarseFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    semiCoarseFeasibleSet P Φ ⊆ coarseFeasibleSet P Φ S :=
  fun _ h ↦ isCoarseFeasible_of_isSemiCoarseFeasible (mem_semiCoarseFeasibleSet_iff.mp h)

/-- The feasible set of the semi-coarse LP relaxation is contained in the feasible set of the
coarse LP relaxation for every finite cut set `S`. -/
theorem semiCoarseLPFeasibleSet_subset_coarseLPFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    semiCoarseLPFeasibleSet P Φ ⊆ coarseLPFeasibleSet P Φ S :=
  fun _ h ↦ isCoarseLPFeasible_of_isSemiCoarseLPFeasible (mem_semiCoarseLPFeasibleSet_iff.mp h)

/-- Coarse MILP feasibility is antitone in the added-constraint set `S`. -/
theorem isCoarseFeasible_antitone_cuts
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₁ S₂ : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hSub : S₁ ⊆ S₂) (h : IsCoarseFeasible P Φ S₂ pt) :
    IsCoarseFeasible P Φ S₁ pt := by
  rw [isCoarseFeasible_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun r hr ↦ h.2.2 r (hSub hr)⟩

/-- Coarse LP-relaxation feasibility is antitone in the added-constraint set `S`. -/
theorem isCoarseLPFeasible_antitone_cuts
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₁ S₂ : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hSub : S₁ ⊆ S₂) (h : IsCoarseLPFeasible P Φ S₂ pt) :
    IsCoarseLPFeasible P Φ S₁ pt := by
  rw [isCoarseLPFeasible_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun r hr ↦ h.2.2 r (hSub hr)⟩

/-- Enlarging the added-constraint set `S` monotonically shrinks `coarseFeasibleSet P Φ S`. -/
theorem coarseFeasibleSet_antitone
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    Antitone (coarseFeasibleSet P Φ) :=
  fun _ _ hSub _ hpt ↦
    mem_coarseFeasibleSet_iff.mpr
      (isCoarseFeasible_antitone_cuts hSub (mem_coarseFeasibleSet_iff.mp hpt))

/-- Enlarging the added-constraint set `S` monotonically shrinks `coarseLPFeasibleSet P Φ S`. -/
theorem coarseLPFeasibleSet_antitone
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    Antitone (coarseLPFeasibleSet P Φ) :=
  fun _ _ hSub _ hpt ↦
    mem_coarseLPFeasibleSet_iff.mpr
      (isCoarseLPFeasible_antitone_cuts hSub (mem_coarseLPFeasibleSet_iff.mp hpt))

/-- Adding all semi-coarse constraints `Finset.univ` to the coarse MILP is equivalent to
semi-coarse MILP feasibility. -/
@[grind =]
theorem isCoarseFeasible_univ_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsCoarseFeasible P Φ Finset.univ pt ↔ IsSemiCoarseFeasible P Φ pt := by
  refine ⟨fun h ↦ ?_, isCoarseFeasible_of_isSemiCoarseFeasible⟩
  rw [isCoarseFeasible_iff] at h
  rw [isSemiCoarseFeasible_iff]
  exact ⟨h.1, fun r ↦ h.2.2 r (Finset.mem_univ r)⟩

/-- Adding all semi-coarse constraints `Finset.univ` to the coarse MILP recovers the exact
semi-coarse MILP feasible set. -/
@[simp, grind =]
theorem coarseFeasibleSet_univ_eq
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    coarseFeasibleSet P Φ Finset.univ = semiCoarseFeasibleSet P Φ := by
  ext pt
  rw [mem_coarseFeasibleSet_iff, mem_semiCoarseFeasibleSet_iff, isCoarseFeasible_univ_iff]

/-- Adding all semi-coarse constraints `Finset.univ` to the coarse LP relaxation is equivalent to
semi-coarse LP relaxation feasibility. -/
@[grind =]
theorem isCoarseLPFeasible_univ_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsCoarseLPFeasible P Φ Finset.univ pt ↔ IsSemiCoarseLPFeasible P Φ pt := by
  refine ⟨fun h ↦ ?_, isCoarseLPFeasible_of_isSemiCoarseLPFeasible⟩
  rw [isCoarseLPFeasible_iff] at h
  rw [isSemiCoarseLPFeasible_iff]
  exact ⟨h.1, fun r ↦ h.2.2 r (Finset.mem_univ r)⟩

/-- Adding all semi-coarse constraints `Finset.univ` to the coarse LP relaxation recovers the exact
semi-coarse LP relaxation feasible set. -/
@[simp, grind =]
theorem coarseLPFeasibleSet_univ_eq
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    coarseLPFeasibleSet P Φ Finset.univ = semiCoarseLPFeasibleSet P Φ := by
  ext pt
  rw [mem_coarseLPFeasibleSet_iff, mem_semiCoarseLPFeasibleSet_iff, isCoarseLPFeasible_univ_iff]

private lemma sum_min_zero_le_dotProduct {ι : Type*} [Fintype ι] (c u : ι → ℝ)
    (hu : IsUnitIntervalVec u) :
    ∑ i : ι, min (c i) 0 ≤ c ⬝ᵥ u := by
  rw [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hui := isUnitIntervalVec_iff.mp hu i
  rcases le_total 0 (c i) with hc | hc
  · rw [min_eq_right hc]
    exact mul_nonneg hc hui.1
  · rw [min_eq_left hc]
    nlinarith [hui.2]

/-- The objective image of `coarseLPFeasibleSet P Φ S` under `semiCoarseObj P Φ` is bounded below,
because all decision coordinates lie in `[0, 1]`. -/
theorem bddBelow_semiCoarseObj_coarseLPFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    BddBelow (semiCoarseObj P Φ '' coarseLPFeasibleSet P Φ S) := by
  refine ⟨(∑ i, min (P.a i) 0) + (∑ ik, min (aggb P Φ ik) 0) +
    (∑ ikj, min (aggc P Φ ikj) 0) + (∑ ij, min (aggd P Φ ij) 0), ?_⟩
  rintro _ ⟨pt, hpt, rfl⟩
  have hProf := (isCoarseLPFeasible_iff.mp (mem_coarseLPFeasibleSet_iff.mp hpt)).1
  rw [isSemiCoarseLPProfileFeasible_iff] at hProf
  rw [semiCoarseObj_apply]
  have hy := sum_min_zero_le_dotProduct P.a pt.y hProf.1
  have hx := sum_min_zero_le_dotProduct (aggb P Φ) pt.xbar hProf.2.1
  have hv := sum_min_zero_le_dotProduct (aggc P Φ) pt.vbar hProf.2.2.2.1
  have hw := sum_min_zero_le_dotProduct (aggd P Φ) pt.wbar hProf.2.2.2.2.2.2.1
  linarith

/-- The objective image of `coarseFeasibleSet P Φ S` under `semiCoarseObj P Φ` is bounded below. -/
theorem bddBelow_semiCoarseObj_coarseFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    BddBelow (semiCoarseObj P Φ '' coarseFeasibleSet P Φ S) :=
  (bddBelow_semiCoarseObj_coarseLPFeasibleSet P Φ S).mono
    (Set.image_mono (coarseFeasibleSet_subset_lp P Φ S))

/-- The objective image of `semiCoarseLPFeasibleSet P Φ` under `semiCoarseObj P Φ` is bounded
below. -/
theorem bddBelow_semiCoarseObj_semiCoarseLPFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    BddBelow (semiCoarseObj P Φ '' semiCoarseLPFeasibleSet P Φ) := by
  rw [← coarseLPFeasibleSet_univ_eq]
  exact bddBelow_semiCoarseObj_coarseLPFeasibleSet P Φ Finset.univ

/-- The objective image of `semiCoarseFeasibleSet P Φ` under `semiCoarseObj P Φ` is bounded
below. -/
theorem bddBelow_semiCoarseObj_semiCoarseFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    BddBelow (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) := by
  rw [← coarseFeasibleSet_univ_eq]
  exact bddBelow_semiCoarseObj_coarseFeasibleSet P Φ Finset.univ

/-- Any minimizer `ptCoarse` of `semiCoarseObj P Φ` over `coarseFeasibleSet P Φ S` provides a
lower bound on `semiCoarseObj P Φ ptSemi` for every `ptSemi ∈ semiCoarseFeasibleSet P Φ`. -/
theorem coarseObj_le_semiCoarseObj_of_isMinOn
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {ptCoarse ptSemi : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) ptCoarse)
    (hSemi : ptSemi ∈ semiCoarseFeasibleSet P Φ) :
    semiCoarseObj P Φ ptCoarse ≤ semiCoarseObj P Φ ptSemi :=
  isMinOn_iff.mp hMin ptSemi (semiCoarseFeasibleSet_subset_coarseFeasibleSet P Φ S hSemi)

/-- Any minimizer `ptCoarse` of `semiCoarseObj P Φ` over `coarseLPFeasibleSet P Φ S` provides a
lower bound on `semiCoarseObj P Φ ptSemi` for every `ptSemi ∈ semiCoarseLPFeasibleSet P Φ`. -/
theorem coarseLPObj_le_semiCoarseLPObj_of_isMinOn
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {ptCoarse ptSemi : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ S) ptCoarse)
    (hSemi : ptSemi ∈ semiCoarseLPFeasibleSet P Φ) :
    semiCoarseObj P Φ ptCoarse ≤ semiCoarseObj P Φ ptSemi :=
  isMinOn_iff.mp hMin ptSemi (semiCoarseLPFeasibleSet_subset_coarseLPFeasibleSet P Φ S hSemi)

/-- Whenever the semi-coarse MILP is feasible, the infimal objective value of the coarse MILP with
cut set `S` is at most the infimal objective value of the semi-coarse MILP. -/
theorem sInf_coarse_le_sInf_semiCoarse
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (S : Finset (Fin M_c × Fin δ_c))
    (hNe : (semiCoarseFeasibleSet P Φ).Nonempty) :
    sInf (semiCoarseObj P Φ '' coarseFeasibleSet P Φ S) ≤
      sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) :=
  csInf_le_csInf (bddBelow_semiCoarseObj_coarseFeasibleSet P Φ S)
    (hNe.image (semiCoarseObj P Φ))
    (Set.image_mono (semiCoarseFeasibleSet_subset_coarseFeasibleSet P Φ S))

/-- Whenever the semi-coarse LP relaxation is feasible, the infimal objective value of the coarse
LP relaxation with cut set `S` is at most that of the semi-coarse LP relaxation. -/
theorem sInf_coarseLP_le_sInf_semiCoarseLP
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (S : Finset (Fin M_c × Fin δ_c))
    (hNe : (semiCoarseLPFeasibleSet P Φ).Nonempty) :
    sInf (semiCoarseObj P Φ '' coarseLPFeasibleSet P Φ S) ≤
      sInf (semiCoarseObj P Φ '' semiCoarseLPFeasibleSet P Φ) :=
  csInf_le_csInf (bddBelow_semiCoarseObj_coarseLPFeasibleSet P Φ S)
    (hNe.image (semiCoarseObj P Φ))
    (Set.image_mono (semiCoarseLPFeasibleSet_subset_coarseLPFeasibleSet P Φ S))

/-- Enlarging the cut set from `S₁` to `S₂` monotonically tightens (increases) the infimal coarse
MILP objective value whenever `coarseFeasibleSet P Φ S₂` is nonempty. -/
theorem sInf_coarse_antitone_cuts
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₁ S₂ : Finset (Fin M_c × Fin δ_c)} (hSub : S₁ ⊆ S₂)
    (hNe : (coarseFeasibleSet P Φ S₂).Nonempty) :
    sInf (semiCoarseObj P Φ '' coarseFeasibleSet P Φ S₁) ≤
      sInf (semiCoarseObj P Φ '' coarseFeasibleSet P Φ S₂) :=
  csInf_le_csInf (bddBelow_semiCoarseObj_coarseFeasibleSet P Φ S₁)
    (hNe.image (semiCoarseObj P Φ))
    (Set.image_mono (coarseFeasibleSet_antitone P Φ hSub))

end CoarseRelaxation

/-! ### 2. Violated semi-coarse constraints and two-phase iterative cut generation -/

section ViolatedConstraintsAndTraces

variable {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}

/-- Classical finite set of semi-coarse coupling constraints `r : Fin M_c × Fin δ_c` violated at
`pt`, i.e., satisfying `P.f r < semiCoarseConstraintLHS P Φ pt r`. -/
noncomputable def violatedConstraints (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    Finset (Fin M_c × Fin δ_c) :=
  @Finset.filter (Fin M_c × Fin δ_c)
    (fun r ↦ P.f r < semiCoarseConstraintLHS P Φ pt r)
    (Classical.decPred _) Finset.univ

lemma violatedConstraints_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    violatedConstraints P Φ pt = @Finset.filter (Fin M_c × Fin δ_c)
      (fun r ↦ P.f r < semiCoarseConstraintLHS P Φ pt r) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_violatedConstraints_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} {r : Fin M_c × Fin δ_c} :
    r ∈ violatedConstraints P Φ pt ↔ P.f r < semiCoarseConstraintLHS P Φ pt r := by
  rw [violatedConstraints_def]
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩

@[simp, grind =] lemma violatedConstraints_eq_empty_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    violatedConstraints P Φ pt = ∅ ↔ ∀ r, semiCoarseConstraintLHS P Φ pt r ≤ P.f r := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_violatedConstraints_iff, not_lt]

/-- `violatedConstraints P Φ pt` is nonempty if and only if at least one semi-coarse coupling
constraint is strictly violated at `pt`. -/
theorem violatedConstraints_nonempty_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    (violatedConstraints P Φ pt).Nonempty ↔ ∃ r, P.f r < semiCoarseConstraintLHS P Φ pt r := by
  simp only [Finset.Nonempty, mem_violatedConstraints_iff]

/-- For a profile-feasible point `pt`, semi-coarse MILP feasibility is equivalent to having an
empty set of violated constraints. -/
theorem isSemiCoarseFeasible_iff_violatedConstraints_eq_empty
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} (hProf : IsSemiCoarseProfileFeasible pt) :
    IsSemiCoarseFeasible P Φ pt ↔ violatedConstraints P Φ pt = ∅ := by
  rw [isSemiCoarseFeasible_iff, violatedConstraints_eq_empty_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hProf, h⟩⟩

/-- For an LP-profile-feasible point `pt`, semi-coarse LP-relaxation feasibility is equivalent to
having an empty set of violated constraints. -/
theorem isSemiCoarseLPFeasible_iff_violatedConstraints_eq_empty
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} (hProf : IsSemiCoarseLPProfileFeasible pt) :
    IsSemiCoarseLPFeasible P Φ pt ↔ violatedConstraints P Φ pt = ∅ := by
  rw [isSemiCoarseLPFeasible_iff, violatedConstraints_eq_empty_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hProf, h⟩⟩

/-- If `pt` is feasible in the coarse LP relaxation with added constraints `S`, then `S` is
disjoint from `violatedConstraints P Φ pt`. -/
theorem disjoint_violatedConstraints_of_isCoarseLPFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (h : IsCoarseLPFeasible P Φ S pt) : Disjoint S (violatedConstraints P Φ pt) := by
  rw [isCoarseLPFeasible_iff] at h
  exact Finset.disjoint_left.mpr fun r hrS hrV ↦
    not_lt_of_ge (h.2.2 r hrS) (mem_violatedConstraints_iff.mp hrV)

/-- If `pt` is feasible in the coarse MILP with added constraints `S`, then `S` is disjoint from
`violatedConstraints P Φ pt`. -/
theorem disjoint_violatedConstraints_of_isCoarseFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (h : IsCoarseFeasible P Φ S pt) : Disjoint S (violatedConstraints P Φ pt) :=
  disjoint_violatedConstraints_of_isCoarseLPFeasible h.isLP

/-- Valid execution trace of the LP warm-start cutting-plane phase: starting from `S_LP 0 = ∅`,
each iterate `sol_LP l` minimizes `semiCoarseObj P Φ` over `coarseLPFeasibleSet P Φ (S_LP l)`,
appends a nonempty subset `A` of violated semi-coarse constraints whenever
`violatedConstraints P Φ (sol_LP l)` is nonempty, and remains stationary once
`violatedConstraints P Φ (sol_LP l) = ∅`. -/
def IsLPWarmStartTrace (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S_LP : ℕ → Finset (Fin M_c × Fin δ_c)) (sol_LP : ℕ → SemiCoarsePoint m n K J I) : Prop :=
  S_LP 0 = ∅ ∧
    (∀ l : ℕ, sol_LP l ∈ coarseLPFeasibleSet P Φ (S_LP l) ∧
      IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ (S_LP l)) (sol_LP l)) ∧
    (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) ≠ ∅ →
      ∃ A ⊆ violatedConstraints P Φ (sol_LP l), A.Nonempty ∧ S_LP (l + 1) = S_LP l ∪ A) ∧
    (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) = ∅ →
      S_LP (l + 1) = S_LP l ∧ sol_LP (l + 1) = sol_LP l)

lemma isLPWarmStartTrace_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S_LP : ℕ → Finset (Fin M_c × Fin δ_c))
    (sol_LP : ℕ → SemiCoarsePoint m n K J I) :
    IsLPWarmStartTrace P Φ S_LP sol_LP = (S_LP 0 = ∅ ∧
      (∀ l : ℕ, sol_LP l ∈ coarseLPFeasibleSet P Φ (S_LP l) ∧
        IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ (S_LP l)) (sol_LP l)) ∧
      (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) ≠ ∅ →
        ∃ A ⊆ violatedConstraints P Φ (sol_LP l), A.Nonempty ∧ S_LP (l + 1) = S_LP l ∪ A) ∧
      (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) = ∅ →
        S_LP (l + 1) = S_LP l ∧ sol_LP (l + 1) = sol_LP l)) := rfl

@[simp, grind =] lemma isLPWarmStartTrace_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP : ℕ → Finset (Fin M_c × Fin δ_c)} {sol_LP : ℕ → SemiCoarsePoint m n K J I} :
    IsLPWarmStartTrace P Φ S_LP sol_LP ↔ S_LP 0 = ∅ ∧
      (∀ l : ℕ, sol_LP l ∈ coarseLPFeasibleSet P Φ (S_LP l) ∧
        IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ (S_LP l)) (sol_LP l)) ∧
      (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) ≠ ∅ →
        ∃ A ⊆ violatedConstraints P Φ (sol_LP l), A.Nonempty ∧ S_LP (l + 1) = S_LP l ∪ A) ∧
      (∀ l : ℕ, violatedConstraints P Φ (sol_LP l) = ∅ →
        S_LP (l + 1) = S_LP l ∧ sol_LP (l + 1) = sol_LP l) := Iff.rfl

/-- Valid execution trace of the coarse-MILP cutting-plane phase initialized at cut set `S₀`:
starting from `S 0 = S₀`, each iterate `sol k` minimizes `semiCoarseObj P Φ` over
`coarseFeasibleSet P Φ (S k)`, appends a nonempty subset `A` of violated semi-coarse constraints
whenever `violatedConstraints P Φ (sol k)` is nonempty, and remains stationary once
`violatedConstraints P Φ (sol k) = ∅`. -/
def IsMILPPhaseTrace (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S₀ : Finset (Fin M_c × Fin δ_c)) (S : ℕ → Finset (Fin M_c × Fin δ_c))
    (sol : ℕ → SemiCoarsePoint m n K J I) : Prop :=
  S 0 = S₀ ∧
    (∀ k : ℕ, sol k ∈ coarseFeasibleSet P Φ (S k) ∧
      IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ (S k)) (sol k)) ∧
    (∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
      ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A) ∧
    (∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
      S (k + 1) = S k ∧ sol (k + 1) = sol k)

lemma isMILPPhaseTrace_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S₀ : Finset (Fin M_c × Fin δ_c))
    (S : ℕ → Finset (Fin M_c × Fin δ_c)) (sol : ℕ → SemiCoarsePoint m n K J I) :
    IsMILPPhaseTrace P Φ S₀ S sol = (S 0 = S₀ ∧
      (∀ k : ℕ, sol k ∈ coarseFeasibleSet P Φ (S k) ∧
        IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ (S k)) (sol k)) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
        ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
        S (k + 1) = S k ∧ sol (k + 1) = sol k)) := rfl

@[simp, grind =] lemma isMILPPhaseTrace_iff
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I} :
    IsMILPPhaseTrace P Φ S₀ S sol ↔ S 0 = S₀ ∧
      (∀ k : ℕ, sol k ∈ coarseFeasibleSet P Φ (S k) ∧
        IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ (S k)) (sol k)) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
        ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
        S (k + 1) = S k ∧ sol (k + 1) = sol k) := Iff.rfl

private lemma monotone_cuts_of_step_rules
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : ℕ → Finset (Fin M_c × Fin δ_c)} {sol : ℕ → SemiCoarsePoint m n K J I}
    (hAdd : ∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
      ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A)
    (hStay : ∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
      S (k + 1) = S k ∧ sol (k + 1) = sol k) :
    Monotone S := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hEmpty : violatedConstraints P Φ (sol k) = ∅
  · rw [(hStay k hEmpty).1]
  · rcases hAdd k hEmpty with ⟨A, _, _, hEq⟩
    rw [hEq]
    exact Finset.subset_union_left

private lemma stationary_of_step_rules
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : ℕ → Finset (Fin M_c × Fin δ_c)} {sol : ℕ → SemiCoarsePoint m n K J I}
    (hStay : ∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
      S (k + 1) = S k ∧ sol (k + 1) = sol k)
    {k₀ : ℕ} (hEmpty : violatedConstraints P Φ (sol k₀) = ∅) :
    ∀ k ≥ k₀, S k = S k₀ ∧ sol k = sol k₀ := by
  have aux : ∀ d : ℕ, S (k₀ + d) = S k₀ ∧ sol (k₀ + d) = sol k₀ := by
    intro d
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hEmpD : violatedConstraints P Φ (sol (k₀ + d)) = ∅ := by rw [ih.2]; exact hEmpty
      have hStep := hStay (k₀ + d) hEmpD
      exact ⟨hStep.1.trans ih.1, hStep.2.trans ih.2⟩
  intro k hk
  have hEq : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
  simpa only [hEq] using aux (k - k₀)

private lemma exists_empty_violatedConstraints_le_sub
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)}
    {S : ℕ → Finset (Fin M_c × Fin δ_c)} {sol : ℕ → SemiCoarsePoint m n K J I}
    (hInit : S 0 = S₀)
    (hDisj : ∀ k : ℕ, Disjoint (S k) (violatedConstraints P Φ (sol k)))
    (hAdd : ∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
      ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A) :
    ∃ k ≤ M_c * δ_c - S₀.card, violatedConstraints P Φ (sol k) = ∅ := by
  by_contra hNo
  push Not at hNo
  have hCardGrow : ∀ k : ℕ,
      (∀ j < k, violatedConstraints P Φ (sol j) ≠ ∅) → S₀.card + k ≤ (S k).card := by
    intro k
    induction k with
    | zero => intro _; rw [hInit, Nat.add_zero]
    | succ k ih =>
      intro hAll
      have hPrev := ih fun j hj ↦ hAll j (Nat.lt_succ_of_lt hj)
      rcases hAdd k (hAll k (Nat.lt_succ_self k)) with ⟨A, hASub, hANe, hSEq⟩
      have hACard : 1 ≤ A.card := Finset.one_le_card.mpr hANe
      rw [hSEq, Finset.card_union_of_disjoint ((hDisj k).mono_right hASub)]
      omega
  have hCardLe : ∀ T : Finset (Fin M_c × Fin δ_c), T.card ≤ M_c * δ_c := fun T ↦ by
    simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ T
  have hS₀Le := hCardLe S₀
  have hUpper := hCardLe (S (M_c * δ_c - S₀.card + 1))
  have hGrowN := hCardGrow (M_c * δ_c - S₀.card + 1)
    fun j hj ↦ (hNo j (Nat.lt_succ_iff.mp hj)).ne_empty
  omega

/-- Along any LP warm-start trace, the added-constraint sets `S_LP` form a monotone sequence. -/
theorem monotone_cuts_of_lpWarmStartTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP : ℕ → Finset (Fin M_c × Fin δ_c)} {sol_LP : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsLPWarmStartTrace P Φ S_LP sol_LP) :
    Monotone S_LP :=
  monotone_cuts_of_step_rules hTrace.2.2.1 hTrace.2.2.2

/-- Along any MILP phase trace, the added-constraint sets `S` form a monotone sequence. -/
theorem monotone_cuts_of_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol) :
    Monotone S :=
  monotone_cuts_of_step_rules hTrace.2.2.1 hTrace.2.2.2

/-- Along any LP warm-start trace, the coarse LP optimal objective values are nondecreasing. -/
theorem monotone_obj_of_lpWarmStartTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP : ℕ → Finset (Fin M_c × Fin δ_c)} {sol_LP : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsLPWarmStartTrace P Φ S_LP sol_LP) :
    Monotone (fun l ↦ semiCoarseObj P Φ (sol_LP l)) := by
  intro l₁ l₂ hl
  have hSub : S_LP l₁ ⊆ S_LP l₂ := monotone_cuts_of_lpWarmStartTrace hTrace hl
  exact isMinOn_iff.mp (hTrace.2.1 l₁).2 (sol_LP l₂)
    (coarseLPFeasibleSet_antitone P Φ hSub (hTrace.2.1 l₂).1)

/-- Along any MILP phase trace, the coarse MILP optimal objective values are nondecreasing. -/
theorem monotone_obj_of_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol) :
    Monotone (fun k ↦ semiCoarseObj P Φ (sol k)) := by
  intro k₁ k₂ hk
  have hSub : S k₁ ⊆ S k₂ := monotone_cuts_of_milpPhaseTrace hTrace hk
  exact isMinOn_iff.mp (hTrace.2.1 k₁).2 (sol k₂)
    (coarseFeasibleSet_antitone P Φ hSub (hTrace.2.1 k₂).1)

/-- Once `violatedConstraints P Φ (sol_LP L) = ∅` along an LP warm-start trace, both `S_LP` and
`sol_LP` remain constant for all `l ≥ L`. -/
theorem stationary_of_lpWarmStartTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP : ℕ → Finset (Fin M_c × Fin δ_c)} {sol_LP : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsLPWarmStartTrace P Φ S_LP sol_LP)
    {L : ℕ} (hEmpty : violatedConstraints P Φ (sol_LP L) = ∅) :
    ∀ l ≥ L, S_LP l = S_LP L ∧ sol_LP l = sol_LP L :=
  stationary_of_step_rules hTrace.2.2.2 hEmpty

/-- Once `violatedConstraints P Φ (sol K_stop) = ∅` along a MILP phase trace, both `S` and `sol`
remain constant for all `k ≥ K_stop`. -/
theorem stationary_of_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol)
    {K_stop : ℕ} (hEmpty : violatedConstraints P Φ (sol K_stop) = ∅) :
    ∀ k ≥ K_stop, S k = S K_stop ∧ sol k = sol K_stop :=
  stationary_of_step_rules hTrace.2.2.2 hEmpty

/-! ### 3. Semi-coarse optimality upon termination and finite-step convergence -/

/-- If `pt` minimizes `semiCoarseObj P Φ` over `coarseLPFeasibleSet P Φ S` and is feasible in the
semi-coarse LP relaxation, then `pt` is an optimal solution of the semi-coarse LP relaxation. -/
theorem coarseLP_optimal_of_semiCoarseLPFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ S) pt)
    (hSemi : IsSemiCoarseLPFeasible P Φ pt) :
    pt ∈ semiCoarseLPFeasibleSet P Φ ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseLPFeasibleSet P Φ) pt :=
  ⟨mem_semiCoarseLPFeasibleSet_iff.mpr hSemi,
    isMinOn_iff.mpr fun _ hq ↦ coarseLPObj_le_semiCoarseLPObj_of_isMinOn hMin hq⟩

/-- If `pt` minimizes `semiCoarseObj P Φ` over `coarseFeasibleSet P Φ S` and is feasible in the
semi-coarse MILP, then `pt` is an optimal solution of the semi-coarse MILP. -/
theorem coarseMILP_optimal_of_semiCoarseFeasible
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) pt)
    (hSemi : IsSemiCoarseFeasible P Φ pt) :
    pt ∈ semiCoarseFeasibleSet P Φ ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) pt :=
  ⟨mem_semiCoarseFeasibleSet_iff.mpr hSemi,
    isMinOn_iff.mpr fun _ hq ↦ coarseObj_le_semiCoarseObj_of_isMinOn hMin hq⟩

/-- If an optimal solution `pt` of the coarse MILP with added constraints `S` has no violated
semi-coarse constraints, then `pt` is an optimal solution of the semi-coarse MILP. -/
theorem coarseMILP_optimal_of_violatedConstraints_eq_empty
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hCoarse : pt ∈ coarseFeasibleSet P Φ S)
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) pt)
    (hEmpty : violatedConstraints P Φ pt = ∅) :
    pt ∈ semiCoarseFeasibleSet P Φ ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) pt := by
  have hProf := (isCoarseFeasible_iff.mp (mem_coarseFeasibleSet_iff.mp hCoarse)).1
  have hSemi := (isSemiCoarseFeasible_iff_violatedConstraints_eq_empty hProf).mpr hEmpty
  exact coarseMILP_optimal_of_semiCoarseFeasible hMin hSemi

/-- When a coarse MILP minimizer `pt` is feasible in the semi-coarse MILP, both the semi-coarse
and coarse infimal objective values coincide with `semiCoarseObj P Φ pt`. -/
theorem sInf_semiCoarse_eq_of_coarseMILP_optimal
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {pt : SemiCoarsePoint m n K J I}
    (hMin : IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) pt)
    (hSemi : IsSemiCoarseFeasible P Φ pt) :
    sInf (semiCoarseObj P Φ '' semiCoarseFeasibleSet P Φ) = semiCoarseObj P Φ pt ∧
      sInf (semiCoarseObj P Φ '' coarseFeasibleSet P Φ S) = semiCoarseObj P Φ pt := by
  have hOpt := coarseMILP_optimal_of_semiCoarseFeasible hMin hSemi
  have hCoarse : pt ∈ coarseFeasibleSet P Φ S :=
    semiCoarseFeasibleSet_subset_coarseFeasibleSet P Φ S hOpt.1
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact csInf_le (bddBelow_semiCoarseObj_semiCoarseFeasibleSet P Φ) ⟨pt, hOpt.1, rfl⟩
  · exact le_csInf ⟨_, pt, hOpt.1, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact isMinOn_iff.mp hOpt.2 q hq)
  · exact csInf_le (bddBelow_semiCoarseObj_coarseFeasibleSet P Φ S) ⟨pt, hCoarse, rfl⟩
  · exact le_csInf ⟨_, pt, hCoarse, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact isMinOn_iff.mp hMin q hq)

/-- Finite-step termination of the LP warm-start phase: every LP warm-start trace reaches an
optimal solution of the semi-coarse LP relaxation within at most `M_c * δ_c` cut-generation
iterations. -/
theorem lpWarmStart_finite_termination
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP : ℕ → Finset (Fin M_c × Fin δ_c)} {sol_LP : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsLPWarmStartTrace P Φ S_LP sol_LP) :
    ∃ L ≤ M_c * δ_c,
      IsSemiCoarseLPFeasible P Φ (sol_LP L) ∧
        IsMinOn (semiCoarseObj P Φ) (semiCoarseLPFeasibleSet P Φ) (sol_LP L) := by
  have hDisj : ∀ l : ℕ, Disjoint (S_LP l) (violatedConstraints P Φ (sol_LP l)) := fun l ↦
    disjoint_violatedConstraints_of_isCoarseLPFeasible
      (mem_coarseLPFeasibleSet_iff.mp (hTrace.2.1 l).1)
  rcases exists_empty_violatedConstraints_le_sub hTrace.1 hDisj hTrace.2.2.1 with
    ⟨L, hLLe, hEmpty⟩
  simp only [Finset.card_empty, Nat.sub_zero] at hLLe
  have hProf := (isCoarseLPFeasible_iff.mp (mem_coarseLPFeasibleSet_iff.mp (hTrace.2.1 L).1)).1
  have hSemi := (isSemiCoarseLPFeasible_iff_violatedConstraints_eq_empty hProf).mpr hEmpty
  exact ⟨L, hLLe, hSemi, (coarseLP_optimal_of_semiCoarseLPFeasible (hTrace.2.1 L).2 hSemi).2⟩

/-- Finite-step termination of the MILP phase: every coarse-MILP phase trace initialized at cut
set `S₀` reaches a semi-coarse MILP-feasible iterate within at most `M_c * δ_c - S₀.card`
iterations. -/
theorem milpPhase_finite_termination
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol) :
    ∃ K_stop ≤ M_c * δ_c - S₀.card, IsSemiCoarseFeasible P Φ (sol K_stop) := by
  have hDisj : ∀ k : ℕ, Disjoint (S k) (violatedConstraints P Φ (sol k)) := fun k ↦
    disjoint_violatedConstraints_of_isCoarseFeasible
      (mem_coarseFeasibleSet_iff.mp (hTrace.2.1 k).1)
  rcases exists_empty_violatedConstraints_le_sub hTrace.1 hDisj hTrace.2.2.1 with
    ⟨K_stop, hKLe, hEmpty⟩
  have hProf :=
    (isCoarseFeasible_iff.mp (mem_coarseFeasibleSet_iff.mp (hTrace.2.1 K_stop).1)).1
  exact ⟨K_stop, hKLe,
    (isSemiCoarseFeasible_iff_violatedConstraints_eq_empty hProf).mpr hEmpty⟩

/-- Every coarse-MILP phase trace initialized at cut set `S₀` terminates within at most
`M_c * δ_c - S₀.card` iterations at an optimal solution of the semi-coarse MILP. -/
theorem milpPhase_terminates_at_semiCoarse_optimal
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol) :
    ∃ k ≤ M_c * δ_c - S₀.card,
      sol k ∈ semiCoarseFeasibleSet P Φ ∧
        IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) (sol k) := by
  rcases milpPhase_finite_termination hTrace with ⟨k, hkLe, hSemi⟩
  exact ⟨k, hkLe, coarseMILP_optimal_of_semiCoarseFeasible (hTrace.2.1 k).2 hSemi⟩

/-- Combined two-phase convergence: an LP warm-start trace terminates by some `L ≤ M_c * δ_c` at a
semi-coarse LP optimal solution, and any MILP phase trace warm-started with `S_LP L` terminates
within `M_c * δ_c - (S_LP L).card` steps at a semi-coarse MILP optimal solution while bracketing
the objective value from below (`obj(sol_LP L) ≤ obj(sol 0) ≤ obj(sol K_stop)`). -/
theorem lpWarmStart_then_milpPhase_terminates
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S_LP S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol_LP sol : ℕ → SemiCoarsePoint m n K J I}
    (hLP : IsLPWarmStartTrace P Φ S_LP sol_LP) :
    ∃ L ≤ M_c * δ_c,
      IsSemiCoarseLPFeasible P Φ (sol_LP L) ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseLPFeasibleSet P Φ) (sol_LP L) ∧
      ∀ (_ : IsMILPPhaseTrace P Φ (S_LP L) S sol),
        ∃ K_stop ≤ M_c * δ_c - (S_LP L).card,
          sol K_stop ∈ semiCoarseFeasibleSet P Φ ∧
          IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) (sol K_stop) ∧
          semiCoarseObj P Φ (sol_LP L) ≤ semiCoarseObj P Φ (sol 0) ∧
          semiCoarseObj P Φ (sol 0) ≤ semiCoarseObj P Φ (sol K_stop) := by
  rcases lpWarmStart_finite_termination hLP with ⟨L, hLLe, hSemiLP, hMinLP⟩
  refine ⟨L, hLLe, hSemiLP, hMinLP, fun hMILP ↦ ?_⟩
  rcases milpPhase_terminates_at_semiCoarse_optimal hMILP with ⟨K_stop, hKLe, hMem, hMinMILP⟩
  have hSol0LP : sol 0 ∈ coarseLPFeasibleSet P Φ (S_LP L) := by
    have h0 := (hMILP.2.1 0).1
    rw [hMILP.1] at h0
    exact coarseFeasibleSet_subset_lp P Φ (S_LP L) h0
  have hLe0 : semiCoarseObj P Φ (sol_LP L) ≤ semiCoarseObj P Φ (sol 0) :=
    isMinOn_iff.mp (hLP.2.1 L).2 (sol 0) hSol0LP
  have hLeStop : semiCoarseObj P Φ (sol 0) ≤ semiCoarseObj P Φ (sol K_stop) :=
    monotone_obj_of_milpPhaseTrace hMILP (Nat.zero_le K_stop)
  exact ⟨K_stop, hKLe, hMem, hMinMILP, hLe0, hLeStop⟩

end ViolatedConstraintsAndTraces

/-! ### Compactness, attainability, and general execution-trace existence -/

section TraceExistence

variable {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}

private abbrev SemiCoarseSpace (m n K J : ℕ) (I : Fin K → ℕ) :=
  (Fin m → ℝ) × (Fin n × Fin K → ℝ) ×
    (Fin n × (Σ k : Fin K, Fin (I k)) → ℝ) × (Fin n × Fin J → ℝ)

private def semiCoarseEquiv : SemiCoarsePoint m n K J I ≃ SemiCoarseSpace m n K J I where
  toFun pt := (pt.y, pt.xbar, pt.vbar, pt.wbar)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma image_semiCoarseEquiv_eq (s : Set (SemiCoarsePoint m n K J I)) :
    semiCoarseEquiv '' s = {z : SemiCoarseSpace m n K J I | semiCoarseEquiv.symm z ∈ s} := by
  ext z
  exact ⟨fun ⟨_, hpt, h⟩ ↦ by simpa [← h] using hpt,
    fun hz ↦ ⟨semiCoarseEquiv.symm z, hz, semiCoarseEquiv.apply_symm_apply z⟩⟩

private lemma isCompact_unitIntervalPi (ι : Type*) :
    IsCompact {x : ι → ℝ | IsUnitIntervalVec x} := by
  have hEq : {x : ι → ℝ | IsUnitIntervalVec x} = Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, isUnitIntervalVec_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_semiCoarseUnitBox (m n K J : ℕ) (I : Fin K → ℕ) :
    IsCompact {z : SemiCoarseSpace m n K J I |
      IsUnitIntervalVec z.1 ∧ IsUnitIntervalVec z.2.1 ∧
      IsUnitIntervalVec z.2.2.1 ∧ IsUnitIntervalVec z.2.2.2} := by
  have hEq : {z : SemiCoarseSpace m n K J I |
      IsUnitIntervalVec z.1 ∧ IsUnitIntervalVec z.2.1 ∧
      IsUnitIntervalVec z.2.2.1 ∧ IsUnitIntervalVec z.2.2.2} =
      {x : Fin m → ℝ | IsUnitIntervalVec x} ×ˢ
        ({x : Fin n × Fin K → ℝ | IsUnitIntervalVec x} ×ˢ
          ({x : Fin n × (Σ k : Fin K, Fin (I k)) → ℝ | IsUnitIntervalVec x} ×ˢ
            {x : Fin n × Fin J → ℝ | IsUnitIntervalVec x})) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod]
  rw [hEq]
  exact (isCompact_unitIntervalPi _).prod ((isCompact_unitIntervalPi _).prod
    ((isCompact_unitIntervalPi _).prod (isCompact_unitIntervalPi _)))

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; rw [Finset.sum_insert hi]
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_dotProduct_const {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (c : ι → ℝ) {g : X → ι → ℝ} (hg : Continuous g) :
    Continuous (fun x ↦ c ⬝ᵥ g x) := by
  simp only [dotProduct]
  exact continuous_finset_sum_real Finset.univ (fun i x ↦ c i * g x i)
    fun i _ ↦ continuous_const.mul ((continuous_apply i).comp hg)

private lemma continuous_fourBlockSum_symm
    (c1 : Fin m → ℝ) (c2 : Fin n × Fin K → ℝ)
    (c3 : Fin n × (Σ k : Fin K, Fin (I k)) → ℝ) (c4 : Fin n × Fin J → ℝ) :
    Continuous (fun z : SemiCoarseSpace m n K J I ↦
      c1 ⬝ᵥ z.1 + c2 ⬝ᵥ z.2.1 + c3 ⬝ᵥ z.2.2.1 + c4 ⬝ᵥ z.2.2.2) :=
  (((continuous_dotProduct_const c1 continuous_fst).add
    (continuous_dotProduct_const c2 (continuous_fst.comp continuous_snd))).add
    (continuous_dotProduct_const c3
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
    (continuous_dotProduct_const c4
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma continuous_semiCoarseObj_symm
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I) :
    Continuous (fun z : SemiCoarseSpace m n K J I ↦
      semiCoarseObj P Φ (semiCoarseEquiv.symm z)) :=
  continuous_fourBlockSum_symm P.a (aggb P Φ) (aggc P Φ) (aggd P Φ)

private lemma continuous_semiCoarseConstraintLHS_symm
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (r : Fin M_c × Fin δ_c) :
    Continuous (fun z : SemiCoarseSpace m n K J I ↦
      semiCoarseConstraintLHS P Φ (semiCoarseEquiv.symm z) r) :=
  continuous_fourBlockSum_symm (P.A r) (aggB P Φ r) (aggC P Φ r) (aggD P Φ r)

private lemma continuous_coarseConstraintLHS_symm
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (g : Fin M_c) :
    Continuous (fun z : SemiCoarseSpace m n K J I ↦
      coarseConstraintLHS P Φ (semiCoarseEquiv.symm z) g) :=
  continuous_fourBlockSum_symm (hatMatrix P.A g) (hatMatrix (aggB P Φ) g)
    (hatMatrix (aggC P Φ) g) (hatMatrix (aggD P Φ) g)

private lemma isClosed_isBinaryVec {X ι : Type*} [TopologicalSpace X]
    {g : X → ι → ℝ} (hg : Continuous g) :
    IsClosed {x : X | IsBinaryVec (g x)} := by
  have hEq : {x : X | IsBinaryVec (g x)} =
      ⋂ i : ι, (fun x ↦ g x i) ⁻¹' ({(0 : ℝ)} ∪ {(1 : ℝ)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, isBinaryVec_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_union, Set.mem_singleton_iff, isBinary_iff]
  rw [hEq]
  exact isClosed_iInter fun i ↦
    (isClosed_singleton.union isClosed_singleton).preimage ((continuous_apply i).comp hg)

private lemma isClosed_isSemiCoarseLPProfileFeasible (m n K J : ℕ) (I : Fin K → ℕ) :
    IsClosed {z : SemiCoarseSpace m n K J I |
      IsSemiCoarseLPProfileFeasible (semiCoarseEquiv.symm z)} := by
  let py : SemiCoarseSpace m n K J I → Fin m → ℝ := fun z ↦ z.1
  let px : SemiCoarseSpace m n K J I → Fin n × Fin K → ℝ := fun z ↦ z.2.1
  let pv : SemiCoarseSpace m n K J I → Fin n × (Σ k : Fin K, Fin (I k)) → ℝ := fun z ↦ z.2.2.1
  let pw : SemiCoarseSpace m n K J I → Fin n × Fin J → ℝ := fun z ↦ z.2.2.2
  have hy : Continuous py := continuous_fst
  have hx : Continuous px := continuous_fst.comp continuous_snd
  have hv : Continuous pv := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw : Continuous pw := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hs1 : ∀ i, Continuous fun z : SemiCoarseSpace m n K J I ↦ ∑ k, z.2.1 (i, k) := fun i ↦
    continuous_finset_sum_real Finset.univ (fun k (z : SemiCoarseSpace m n K J I) ↦ z.2.1 (i, k))
      fun k _ ↦ (continuous_apply (i, k)).comp hx
  have hs2 : ∀ i k, Continuous fun z : SemiCoarseSpace m n K J I ↦
      ∑ j : Fin (I k), z.2.2.1 (i, ⟨k, j⟩) := fun i k ↦
    continuous_finset_sum_real Finset.univ
      (fun j (z : SemiCoarseSpace m n K J I) ↦ z.2.2.1 (i, ⟨k, j⟩))
      fun j _ ↦ (continuous_apply (i, (⟨k, j⟩ : Σ k : Fin K, Fin (I k)))).comp hv
  have hs3 : ∀ i, Continuous fun z : SemiCoarseSpace m n K J I ↦
      ∑ kj : Σ k : Fin K, Fin (I k), z.2.2.1 (i, kj) := fun i ↦
    continuous_finset_sum_real Finset.univ
      (fun kj (z : SemiCoarseSpace m n K J I) ↦ z.2.2.1 (i, kj))
      fun kj _ ↦ (continuous_apply (i, kj)).comp hv
  have hs4 : ∀ i, Continuous fun z : SemiCoarseSpace m n K J I ↦ ∑ j, z.2.2.2 (i, j) := fun i ↦
    continuous_finset_sum_real Finset.univ (fun j (z : SemiCoarseSpace m n K J I) ↦ z.2.2.2 (i, j))
      fun j _ ↦ (continuous_apply (i, j)).comp hw
  have hEq : {z : SemiCoarseSpace m n K J I |
      IsSemiCoarseLPProfileFeasible (semiCoarseEquiv.symm z)} =
      (py ⁻¹' {y | IsUnitIntervalVec y}) ∩ (px ⁻¹' {xbar | IsUnitIntervalVec xbar}) ∩
      (⋂ i, {z : SemiCoarseSpace m n K J I | ∑ k, z.2.1 (i, k) ≤ 1}) ∩
      (pv ⁻¹' {vbar | IsUnitIntervalVec vbar}) ∩
      (⋂ i, ⋂ k, {z : SemiCoarseSpace m n K J I |
        ∑ j : Fin (I k), z.2.2.1 (i, ⟨k, j⟩) = z.2.1 (i, k)}) ∩
      (⋂ i, {z : SemiCoarseSpace m n K J I |
        ∑ kj : Σ k : Fin K, Fin (I k), z.2.2.1 (i, kj) ≤ 1}) ∩
      (pw ⁻¹' {wbar | IsUnitIntervalVec wbar}) ∩
      (⋂ i, {z : SemiCoarseSpace m n K J I | ∑ j, z.2.2.2 (i, j) ≤ 1}) := by
    ext z
    simp only [py, px, pv, pw, isSemiCoarseLPProfileFeasible_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, and_assoc]
    exact Iff.rfl
  rw [hEq]
  exact ((((((((isCompact_unitIntervalPi _).isClosed.preimage hy).inter
    ((isCompact_unitIntervalPi _).isClosed.preimage hx)).inter
    (isClosed_iInter fun i ↦ isClosed_le (hs1 i) continuous_const)).inter
    ((isCompact_unitIntervalPi _).isClosed.preimage hv)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_eq (hs2 i k) ((continuous_apply (i, k)).comp hx))).inter
    (isClosed_iInter fun i ↦ isClosed_le (hs3 i) continuous_const)).inter
    ((isCompact_unitIntervalPi _).isClosed.preimage hw)).inter
    (isClosed_iInter fun i ↦ isClosed_le (hs4 i) continuous_const)

private lemma isClosed_image_coarseLPFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    IsClosed (semiCoarseEquiv '' coarseLPFeasibleSet P Φ S) := by
  have hEq : semiCoarseEquiv '' coarseLPFeasibleSet P Φ S =
      {z : SemiCoarseSpace m n K J I |
        IsSemiCoarseLPProfileFeasible (semiCoarseEquiv.symm z)} ∩
      (⋂ g : Fin M_c, {z : SemiCoarseSpace m n K J I |
        coarseConstraintLHS P Φ (semiCoarseEquiv.symm z) g ≤ hatVec P.f g}) ∩
      (⋂ r ∈ S, {z : SemiCoarseSpace m n K J I |
        semiCoarseConstraintLHS P Φ (semiCoarseEquiv.symm z) r ≤ P.f r}) := by
    rw [image_semiCoarseEquiv_eq]
    ext z
    simp only [mem_coarseLPFeasibleSet_iff, isCoarseLPFeasible_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [hEq]
  exact ((isClosed_isSemiCoarseLPProfileFeasible m n K J I).inter
    (isClosed_iInter fun g ↦
      isClosed_le (continuous_coarseConstraintLHS_symm P Φ g) continuous_const)).inter
    (isClosed_biInter fun r _ ↦
      isClosed_le (continuous_semiCoarseConstraintLHS_symm P Φ r) continuous_const)

private lemma isCompact_image_coarseLPFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    IsCompact (semiCoarseEquiv '' coarseLPFeasibleSet P Φ S) := by
  refine (isCompact_semiCoarseUnitBox m n K J I).of_isClosed_subset
    (isClosed_image_coarseLPFeasibleSet P Φ S) ?_
  rw [image_semiCoarseEquiv_eq]
  intro z hz
  have hProf := (isCoarseLPFeasible_iff.mp (mem_coarseLPFeasibleSet_iff.mp hz)).1
  rw [isSemiCoarseLPProfileFeasible_iff] at hProf
  exact ⟨hProf.1, hProf.2.1, hProf.2.2.2.1, hProf.2.2.2.2.2.2.1⟩

private lemma isClosed_image_coarseFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    IsClosed (semiCoarseEquiv '' coarseFeasibleSet P Φ S) := by
  have hEq : semiCoarseEquiv '' coarseFeasibleSet P Φ S =
      (semiCoarseEquiv '' coarseLPFeasibleSet P Φ S) ∩
        ({z : SemiCoarseSpace m n K J I | IsBinaryVec z.1} ∩
          {z : SemiCoarseSpace m n K J I | IsBinaryVec z.2.1}) := by
    simp only [image_semiCoarseEquiv_eq]
    ext z
    simp only [mem_coarseFeasibleSet_iff, isCoarseFeasible_iff, isSemiCoarseProfileFeasible_iff,
      mem_coarseLPFeasibleSet_iff, isCoarseLPFeasible_iff, isSemiCoarseLPProfileFeasible_iff,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨⟨⟨h.1.1.isUnitIntervalVec, h.1.2.1.isUnitIntervalVec, h.1.2.2⟩, h.2⟩,
      h.1.1, h.1.2.1⟩, fun h ↦ ⟨⟨h.2.1, h.2.2, h.1.1.2.2⟩, h.1.2⟩⟩
  rw [hEq]
  exact (isClosed_image_coarseLPFeasibleSet P Φ S).inter
    ((isClosed_isBinaryVec continuous_fst).inter
      (isClosed_isBinaryVec (continuous_fst.comp continuous_snd)))

private lemma isCompact_image_coarseFeasibleSet
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (S : Finset (Fin M_c × Fin δ_c)) :
    IsCompact (semiCoarseEquiv '' coarseFeasibleSet P Φ S) :=
  (isCompact_image_coarseLPFeasibleSet P Φ S).of_isClosed_subset
    (isClosed_image_coarseFeasibleSet P Φ S)
    (Set.image_mono (coarseFeasibleSet_subset_lp P Φ S))

private lemma exists_isMinOn_of_isCompact_image
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {s : Set (SemiCoarsePoint m n K J I)}
    (hComp : IsCompact (semiCoarseEquiv '' s)) (hNe : s.Nonempty) :
    ∃ pt ∈ s, IsMinOn (semiCoarseObj P Φ) s pt := by
  obtain ⟨zStar, hzStarMem, hzStarMin⟩ :=
    hComp.exists_isMinOn (hNe.image semiCoarseEquiv)
      (continuous_semiCoarseObj_symm P Φ).continuousOn
  refine ⟨semiCoarseEquiv.symm zStar, ?_, ?_⟩
  · rcases hzStarMem with ⟨pt, hpt, rfl⟩
    simpa using hpt
  · rw [isMinOn_iff] at hzStarMin ⊢
    intro q hq
    simpa using hzStarMin (semiCoarseEquiv q) (Set.mem_image_of_mem _ hq)

/-- Whenever `coarseLPFeasibleSet P Φ S` is nonempty, `semiCoarseObj P Φ` attains its minimum on
`coarseLPFeasibleSet P Φ S`. -/
theorem exists_isMinOn_coarseLPFeasibleSet
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (S : Finset (Fin M_c × Fin δ_c)) (hNe : (coarseLPFeasibleSet P Φ S).Nonempty) :
    ∃ pt ∈ coarseLPFeasibleSet P Φ S,
      IsMinOn (semiCoarseObj P Φ) (coarseLPFeasibleSet P Φ S) pt :=
  exists_isMinOn_of_isCompact_image (isCompact_image_coarseLPFeasibleSet P Φ S) hNe

/-- Whenever `coarseFeasibleSet P Φ S` is nonempty, `semiCoarseObj P Φ` attains its minimum on
`coarseFeasibleSet P Φ S`. -/
theorem exists_isMinOn_coarseFeasibleSet
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (S : Finset (Fin M_c × Fin δ_c)) (hNe : (coarseFeasibleSet P Φ S).Nonempty) :
    ∃ pt ∈ coarseFeasibleSet P Φ S,
      IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) pt :=
  exists_isMinOn_of_isCompact_image (isCompact_image_coarseFeasibleSet P Φ S) hNe

/-- Whenever `semiCoarseLPFeasibleSet P Φ` is nonempty, `semiCoarseObj P Φ` attains its minimum on
`semiCoarseLPFeasibleSet P Φ`. -/
theorem exists_isMinOn_semiCoarseLPFeasibleSet
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (hNe : (semiCoarseLPFeasibleSet P Φ).Nonempty) :
    ∃ pt ∈ semiCoarseLPFeasibleSet P Φ,
      IsMinOn (semiCoarseObj P Φ) (semiCoarseLPFeasibleSet P Φ) pt := by
  simpa only [coarseLPFeasibleSet_univ_eq] using
    exists_isMinOn_coarseLPFeasibleSet Finset.univ (by rwa [coarseLPFeasibleSet_univ_eq])

/-- Whenever `semiCoarseFeasibleSet P Φ` is nonempty, `semiCoarseObj P Φ` attains its minimum on
`semiCoarseFeasibleSet P Φ`. -/
theorem exists_isMinOn_semiCoarseFeasibleSet
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (hNe : (semiCoarseFeasibleSet P Φ).Nonempty) :
    ∃ pt ∈ semiCoarseFeasibleSet P Φ,
      IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) pt := by
  simpa only [coarseFeasibleSet_univ_eq] using
    exists_isMinOn_coarseFeasibleSet Finset.univ (by rwa [coarseFeasibleSet_univ_eq])

private lemma exists_cutGenTrace_of_exists_isMinOn
    (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)) (Φ : ProfileFamily δ K J I)
    (FeasSet : Finset (Fin M_c × Fin δ_c) → Set (SemiCoarsePoint m n K J I))
    (hMin : ∀ S, ∃ pt ∈ FeasSet S, IsMinOn (semiCoarseObj P Φ) (FeasSet S) pt)
    (S₀ : Finset (Fin M_c × Fin δ_c)) :
    ∃ (S : ℕ → Finset (Fin M_c × Fin δ_c)) (sol : ℕ → SemiCoarsePoint m n K J I),
      S 0 = S₀ ∧
      (∀ k : ℕ, sol k ∈ FeasSet (S k) ∧
        IsMinOn (semiCoarseObj P Φ) (FeasSet (S k)) (sol k)) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) ≠ ∅ →
        ∃ A ⊆ violatedConstraints P Φ (sol k), A.Nonempty ∧ S (k + 1) = S k ∪ A) ∧
      (∀ k : ℕ, violatedConstraints P Φ (sol k) = ∅ →
        S (k + 1) = S k ∧ sol (k + 1) = sol k) := by
  let chooseMin : Finset (Fin M_c × Fin δ_c) → SemiCoarsePoint m n K J I :=
    fun S ↦ Classical.choose (hMin S)
  let step : Finset (Fin M_c × Fin δ_c) × SemiCoarsePoint m n K J I →
      Finset (Fin M_c × Fin δ_c) × SemiCoarsePoint m n K J I := fun st ↦
    @ite _ (violatedConstraints P Φ st.2 = ∅) (Classical.propDecidable _) st
      (st.1 ∪ violatedConstraints P Φ st.2,
        chooseMin (st.1 ∪ violatedConstraints P Φ st.2))
  let seq : ℕ → Finset (Fin M_c × Fin δ_c) × SemiCoarsePoint m n K J I :=
    Nat.rec (S₀, chooseMin S₀) (fun _ st ↦ step st)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, fun k ↦ ?_, fun k hNe ↦ ?_, fun k hEmp ↦ ?_⟩
  · induction k with
    | zero => exact Classical.choose_spec (hMin S₀)
    | succ k ih =>
      dsimp only [seq, step] at ih ⊢
      split_ifs
      · exact ih
      · exact Classical.choose_spec (hMin _)
  · refine ⟨violatedConstraints P Φ (seq k).2, subset_rfl,
      Finset.nonempty_iff_ne_empty.mpr hNe, ?_⟩
    dsimp only [seq, step] at hNe ⊢
    split_ifs with h
    · exact (hNe h).elim
    · rfl
  · dsimp only [seq, step] at hEmp ⊢
    split_ifs
    exact ⟨rfl, rfl⟩

/-- Whenever the semi-coarse LP relaxation is feasible, there exists an LP warm-start cutting-plane
execution trace `(S_LP, sol_LP)`. -/
theorem exists_lpWarmStartTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (hNe : (semiCoarseLPFeasibleSet P Φ).Nonempty) :
    ∃ S_LP sol_LP, IsLPWarmStartTrace P Φ S_LP sol_LP := by
  simpa only [isLPWarmStartTrace_iff] using
    exists_cutGenTrace_of_exists_isMinOn P Φ (coarseLPFeasibleSet P Φ)
      (fun S ↦ exists_isMinOn_coarseLPFeasibleSet S
        (hNe.mono (semiCoarseLPFeasibleSet_subset_coarseLPFeasibleSet P Φ S))) ∅

/-- Whenever the semi-coarse MILP is feasible, there exists a coarse-MILP cutting-plane execution
trace `(S, sol)` starting from any initial cut set `S₀`. -/
theorem exists_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (hNe : (semiCoarseFeasibleSet P Φ).Nonempty) (S₀ : Finset (Fin M_c × Fin δ_c)) :
    ∃ S sol, IsMILPPhaseTrace P Φ S₀ S sol := by
  simpa only [isMILPPhaseTrace_iff] using
    exists_cutGenTrace_of_exists_isMinOn P Φ (coarseFeasibleSet P Φ)
      (fun S ↦ exists_isMinOn_coarseFeasibleSet S
        (hNe.mono (semiCoarseFeasibleSet_subset_coarseFeasibleSet P Φ S))) S₀

/-- Unconditional two-phase existence and convergence for Algorithm 1: whenever the semi-coarse
MILP is feasible, there exist an LP warm-start trace `(S_LP, sol_LP)` terminating by some
`L ≤ M_c * δ_c` at a semi-coarse LP optimal solution and a warm-started MILP phase trace
`(S, sol)` initialized at `S_LP L` terminating within `M_c * δ_c - (S_LP L).card` steps at a
semi-coarse MILP optimal solution, with `obj(sol_LP L) ≤ obj(sol 0) ≤ obj(sol K_stop)`. -/
theorem exists_twoPhase_convergence
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    (hNe : (semiCoarseFeasibleSet P Φ).Nonempty) :
    ∃ S_LP sol_LP L S sol K_stop,
      IsLPWarmStartTrace P Φ S_LP sol_LP ∧
      L ≤ M_c * δ_c ∧
      IsSemiCoarseLPFeasible P Φ (sol_LP L) ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseLPFeasibleSet P Φ) (sol_LP L) ∧
      IsMILPPhaseTrace P Φ (S_LP L) S sol ∧
      K_stop ≤ M_c * δ_c - (S_LP L).card ∧
      sol K_stop ∈ semiCoarseFeasibleSet P Φ ∧
      IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) (sol K_stop) ∧
      semiCoarseObj P Φ (sol_LP L) ≤ semiCoarseObj P Φ (sol 0) ∧
      semiCoarseObj P Φ (sol 0) ≤ semiCoarseObj P Φ (sol K_stop) := by
  obtain ⟨S_LP, sol_LP, hLP⟩ :=
    exists_lpWarmStartTrace (hNe.mono (semiCoarseFeasibleSet_subset_lp P Φ))
  obtain ⟨L, hLLe, hSemiLP, hMinLP⟩ := lpWarmStart_finite_termination hLP
  obtain ⟨S, sol, hMILP⟩ := exists_milpPhaseTrace hNe (S_LP L)
  obtain ⟨K_stop, hKLe, hMem, hMinMILP⟩ := milpPhase_terminates_at_semiCoarse_optimal hMILP
  have hLe0 : semiCoarseObj P Φ (sol_LP L) ≤ semiCoarseObj P Φ (sol 0) :=
    isMinOn_iff.mp (hLP.2.1 L).2 (sol 0)
      (coarseFeasibleSet_subset_lp P Φ (S_LP L) (hMILP.1 ▸ (hMILP.2.1 0).1))
  exact ⟨S_LP, sol_LP, L, S, sol, K_stop, hLP, hLLe, hSemiLP, hMinLP, hMILP, hKLe, hMem,
    hMinMILP, hLe0, monotone_obj_of_milpPhaseTrace hMILP (Nat.zero_le K_stop)⟩

end TraceExistence

/-! ### 4. Relative objective gap between semi-coarse and coarse models -/

section RelativeGap

variable {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ}

/-- Relative objective gap `(objSemi - objCoarse) / objSemi` between the semi-coarse objective
value `objSemi` and the coarse objective value `objCoarse`. -/
noncomputable def coarseRelativeGap (objSemi objCoarse : ℝ) : ℝ :=
  (objSemi - objCoarse) / objSemi

lemma coarseRelativeGap_def (objSemi objCoarse : ℝ) :
    coarseRelativeGap objSemi objCoarse = (objSemi - objCoarse) / objSemi := rfl

@[simp, grind =]
lemma coarseRelativeGap_apply (objSemi objCoarse : ℝ) :
    coarseRelativeGap objSemi objCoarse = (objSemi - objCoarse) / objSemi := rfl

/-- `coarseRelativeGap` coincides with `relativeOptimalityGap`. -/
theorem coarseRelativeGap_eq_relativeOptimalityGap (objSemi objCoarse : ℝ) :
    coarseRelativeGap objSemi objCoarse = relativeOptimalityGap objSemi objCoarse := by
  rw [coarseRelativeGap_apply, relativeOptimalityGap_apply]

/-- `coarseRelativeGap` coincides with `relativeIntegralityGap`. -/
theorem coarseRelativeGap_eq_relativeIntegralityGap (objSemi objCoarse : ℝ) :
    coarseRelativeGap objSemi objCoarse = relativeIntegralityGap objSemi objCoarse := by
  rw [coarseRelativeGap_apply, relativeIntegralityGap_apply]

/-- The relative objective gap between equal objective values is `0`. -/
@[grind =]
theorem coarseRelativeGap_self (objSemi : ℝ) :
    coarseRelativeGap objSemi objSemi = 0 := by
  rw [coarseRelativeGap_apply, sub_self, zero_div]

/-- When `ptCoarse` minimizes `semiCoarseObj P Φ` over `coarseFeasibleSet P Φ S` and
`ptSemi ∈ semiCoarseFeasibleSet P Φ` has positive objective value, the relative objective gap
`coarseRelativeGap (semiCoarseObj P Φ ptSemi) (semiCoarseObj P Φ ptCoarse)` is nonnegative. -/
theorem coarseRelativeGap_nonneg
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S : Finset (Fin M_c × Fin δ_c)} {ptSemi ptCoarse : SemiCoarsePoint m n K J I}
    (hSemi : ptSemi ∈ semiCoarseFeasibleSet P Φ)
    (hMinCoarse : IsMinOn (semiCoarseObj P Φ) (coarseFeasibleSet P Φ S) ptCoarse)
    (hPos : 0 < semiCoarseObj P Φ ptSemi) :
    0 ≤ coarseRelativeGap (semiCoarseObj P Φ ptSemi) (semiCoarseObj P Φ ptCoarse) := by
  rw [coarseRelativeGap_eq_relativeOptimalityGap]
  exact relativeOptimalityGap_nonneg hPos (coarseObj_le_semiCoarseObj_of_isMinOn hMinCoarse hSemi)

/-- Whenever `0 < objSemi` and `0 ≤ objCoarse`, the relative objective gap is at most `1`. -/
theorem coarseRelativeGap_le_one_of_nonneg {objSemi objCoarse : ℝ}
    (hPos : 0 < objSemi) (hNonneg : 0 ≤ objCoarse) :
    coarseRelativeGap objSemi objCoarse ≤ 1 := by
  rw [coarseRelativeGap_apply, div_le_one hPos]
  linarith

/-- Along any MILP phase trace, for any positive reference value `0 < objSemi`, the relative
objective gap `coarseRelativeGap objSemi (semiCoarseObj P Φ (sol k))` is antitone (nonincreasing)
in the iteration index `k`. -/
theorem antitone_coarseRelativeGap_of_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I} {objSemi : ℝ}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol) (hPos : 0 < objSemi) :
    Antitone (fun k ↦ coarseRelativeGap objSemi (semiCoarseObj P Φ (sol k))) := by
  intro k₁ k₂ hk
  dsimp only
  rw [coarseRelativeGap_eq_relativeIntegralityGap, coarseRelativeGap_eq_relativeIntegralityGap]
  exact relativeIntegralityGap_antitone_optLP hPos (monotone_obj_of_milpPhaseTrace hTrace hk)

/-- Along any MILP phase trace, relative to any optimal solution `ptSemi` of the semi-coarse MILP
with positive objective `0 < semiCoarseObj P Φ ptSemi`, the relative objective gap is nonnegative,
nonincreasing across iterates, and reaches `0` within at most `M_c * δ_c - S₀.card` iterations
(remaining `0` thereafter). -/
theorem exists_coarseRelativeGap_eq_zero_of_milpPhaseTrace
    {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)} {Φ : ProfileFamily δ K J I}
    {S₀ : Finset (Fin M_c × Fin δ_c)} {S : ℕ → Finset (Fin M_c × Fin δ_c)}
    {sol : ℕ → SemiCoarsePoint m n K J I} {ptSemi : SemiCoarsePoint m n K J I}
    (hTrace : IsMILPPhaseTrace P Φ S₀ S sol)
    (hSemi : ptSemi ∈ semiCoarseFeasibleSet P Φ)
    (hMinSemi : IsMinOn (semiCoarseObj P Φ) (semiCoarseFeasibleSet P Φ) ptSemi)
    (hPos : 0 < semiCoarseObj P Φ ptSemi) :
    (∀ k, 0 ≤ coarseRelativeGap (semiCoarseObj P Φ ptSemi) (semiCoarseObj P Φ (sol k))) ∧
      Antitone
        (fun k ↦ coarseRelativeGap (semiCoarseObj P Φ ptSemi) (semiCoarseObj P Φ (sol k))) ∧
      ∃ K_stop ≤ M_c * δ_c - S₀.card, ∀ k ≥ K_stop,
        semiCoarseObj P Φ (sol k) = semiCoarseObj P Φ ptSemi ∧
          coarseRelativeGap (semiCoarseObj P Φ ptSemi) (semiCoarseObj P Φ (sol k)) = 0 := by
  refine ⟨fun k ↦ coarseRelativeGap_nonneg hSemi (hTrace.2.1 k).2 hPos,
    antitone_coarseRelativeGap_of_milpPhaseTrace hTrace hPos, ?_⟩
  rcases milpPhase_finite_termination hTrace with ⟨K_stop, hKLe, hSemiStop⟩
  have hEmptyStop : violatedConstraints P Φ (sol K_stop) = ∅ :=
    (isSemiCoarseFeasible_iff_violatedConstraints_eq_empty hSemiStop.1).mp hSemiStop
  have hOptStop := coarseMILP_optimal_of_semiCoarseFeasible (hTrace.2.1 K_stop).2 hSemiStop
  have hObjEq : semiCoarseObj P Φ (sol K_stop) = semiCoarseObj P Φ ptSemi :=
    le_antisymm (isMinOn_iff.mp hOptStop.2 ptSemi hSemi) (isMinOn_iff.mp hMinSemi _ hOptStop.1)
  refine ⟨K_stop, hKLe, fun k hk ↦ ?_⟩
  have hStat := (stationary_of_milpPhaseTrace hTrace hEmptyStop k hk).2
  rw [hStat, hObjEq, coarseRelativeGap_self]
  exact ⟨rfl, rfl⟩

end RelativeGap

/-! ### 5. Intended-domain non-vacuity and multi-step cut-generation witnesses -/

section Witnesses

private lemma dotProduct_nonneg_of_nonneg {ι : Type*} [Fintype ι] {c u : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hu : IsUnitIntervalVec u) : 0 ≤ c ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (isUnitIntervalVec_iff.mp hu i).1

private def witnessMILP : TwoStageMILP 1 2 2 (Fin 1 × Fin 2) where
  a := fun _ ↦ 2
  b := fun _ ↦ 1
  c := fun _ ↦ 1
  d := fun _ ↦ 1
  A := Matrix.of fun r _ ↦ if (r.2 : ℕ) = 0 then -2 else 2
  B := 0
  C := 0
  D := 0
  f := fun r ↦ if (r.2 : ℕ) = 0 then -1 else 3
  L := 1
  U := 3

private def witnessProfiles : ProfileFamily 2 2 2 (fun _ : Fin 2 ↦ 1) where
  Xbar := fun k h ↦ if (k : ℕ) = 0 then (if (h : ℕ) = 0 then 1 else 0) else 1
  Vbar := fun k _ h ↦ if (k : ℕ) = 0 then (if (h : ℕ) = 0 then 2 else 0) else 2
  Wbar := fun j h ↦ if (j : ℕ) = 0 then (if (h : ℕ) = 0 then 1 else 0) else 2

private def witnessPt (y₀ : ℝ) : SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1) where
  y := fun _ ↦ y₀
  xbar := 0
  vbar := 0
  wbar := 0

private lemma witnessProfiles_isValid :
    ProfileFamily.IsValid witnessMILP.L witnessMILP.U witnessProfiles := by
  rw [ProfileFamily.isValid_iff]
  refine ⟨?_, fun k j h ↦ ?_, ?_⟩
  · simp only [Fin.forall_fin_two, isBinaryVec_iff, isBinary_iff, witnessProfiles]; norm_num
  · fin_cases k <;> fin_cases j <;> fin_cases h <;>
      (simp only [witnessMILP, witnessProfiles]; norm_num)
  · simp only [Fin.forall_fin_two, witnessProfiles]; norm_num

private lemma witness_lhs_eq (pt : SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1))
    (r : Fin 1 × Fin 2) :
    semiCoarseConstraintLHS witnessMILP witnessProfiles pt r =
      (if (r.2 : ℕ) = 0 then -2 else 2) * pt.y 0 := by
  simp only [semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    aggB_eq_kronecker, aggC_eq_kronecker, aggD_eq_kronecker, witnessMILP, Matrix.zero_mul,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]

private lemma witness_obj_lb {pt : SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1)}
    (hProf : IsSemiCoarseLPProfileFeasible pt) :
    2 * pt.y 0 ≤ semiCoarseObj witnessMILP witnessProfiles pt := by
  have hΦ := witnessProfiles_isValid
  rw [isSemiCoarseLPProfileFeasible_iff] at hProf
  rw [semiCoarseObj_apply]
  have hy : witnessMILP.a ⬝ᵥ pt.y = 2 * pt.y 0 := by
    simp only [dotProduct, Fin.sum_univ_one, witnessMILP]
  have hx : 0 ≤ aggb witnessMILP witnessProfiles ⬝ᵥ pt.xbar :=
    dotProduct_nonneg_of_nonneg (fun ⟨_, k⟩ ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (by norm_num [witnessMILP]) ((hΦ.xbar_binary k h).mem_Icc.1)) hProf.2.1
  have hv : 0 ≤ aggc witnessMILP witnessProfiles ⬝ᵥ pt.vbar :=
    dotProduct_nonneg_of_nonneg (fun ⟨_, ⟨k, j⟩⟩ ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (by norm_num [witnessMILP])
        (le_trans (mul_nonneg (by norm_num [witnessMILP]) ((hΦ.xbar_binary k h).mem_Icc.1))
          (hΦ.vbar_bounds k j h).1)) hProf.2.2.2.1
  have hw : 0 ≤ aggd witnessMILP witnessProfiles ⬝ᵥ pt.wbar :=
    dotProduct_nonneg_of_nonneg (fun ⟨_, j⟩ ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (by norm_num [witnessMILP]) (hΦ.wbar_nonneg j h)) hProf.2.2.2.2.2.2.1
  linarith

private lemma twoStep_cut_rules
    {ptA ptB : SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1)} {r0 : Fin 1 × Fin 2}
    (hViolA : violatedConstraints witnessMILP witnessProfiles ptA = {r0})
    (hViolB : violatedConstraints witnessMILP witnessProfiles ptB = ∅) :
    let S_seq : ℕ → Finset (Fin 1 × Fin 2) := fun k ↦ if k = 0 then ∅ else {r0}
    let sol_seq : ℕ → SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1) :=
      fun k ↦ if k = 0 then ptA else ptB
    (∀ k : ℕ, violatedConstraints witnessMILP witnessProfiles (sol_seq k) ≠ ∅ →
      ∃ A ⊆ violatedConstraints witnessMILP witnessProfiles (sol_seq k),
        A.Nonempty ∧ S_seq (k + 1) = S_seq k ∪ A) ∧
    (∀ k : ℕ, violatedConstraints witnessMILP witnessProfiles (sol_seq k) = ∅ →
      S_seq (k + 1) = S_seq k ∧ sol_seq (k + 1) = sol_seq k) := by
  intro S_seq sol_seq
  have hViolANe : violatedConstraints witnessMILP witnessProfiles ptA ≠ ∅ := by
    rw [hViolA]; exact Finset.singleton_ne_empty r0
  refine ⟨fun k hNe ↦ ?_, fun k hEmp ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨{r0}, by simp only [sol_seq, ↓reduceIte, hViolA, subset_rfl],
        Finset.singleton_nonempty r0,
        by simp only [S_seq, Nat.succ_ne_zero, ↓reduceIte, Finset.empty_union]⟩
    · simp only [sol_seq, hk, ↓reduceIte] at hNe; exact (hNe hViolB).elim
  · rcases eq_or_ne k 0 with rfl | hk
    · simp only [sol_seq, ↓reduceIte] at hEmp; exact (hViolANe hEmp).elim
    · simp only [S_seq, sol_seq, hk, Nat.add_eq_zero_iff, one_ne_zero, ↓reduceIte, and_self]

/-- Intended-domain non-vacuity witness on `m = 1, n = 2, δ = 2, K = 2, J = 2, M_c = 1, δ_c = 2`
exhibiting valid profiles `Φ` (`P.L < P.U`), a two-step LP warm-start trace `sol_LP` with strict
cut generation at `l = 0` (`violatedConstraints P Φ (sol_LP 0) ≠ ∅`) and semi-coarse LP optimality
at `l = 1`, a cold-started MILP trace `sol` (`S 0 = ∅`) with strictly positive initial relative
gap `0 < coarseRelativeGap (semiCoarseObj P Φ (sol 1)) (semiCoarseObj P Φ (sol 0))` that hits `0`
at `k = 1`, and a warm-started MILP trace `solWarm` (`S_LP 1`) terminating immediately at
`k = 0`. -/
theorem exists_nontrivial_dualCoarsening_traces :
    ∃ (P : TwoStageMILP 1 2 2 (Fin 1 × Fin 2))
      (Φ : ProfileFamily 2 2 2 (fun _ : Fin 2 ↦ 1))
      (S_LP S S_warm : ℕ → Finset (Fin 1 × Fin 2))
      (sol_LP sol solWarm : ℕ → SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1)),
      P.L < P.U ∧
      ProfileFamily.IsValid P.L P.U Φ ∧
      IsLPWarmStartTrace P Φ S_LP sol_LP ∧
      violatedConstraints P Φ (sol_LP 0) ≠ ∅ ∧
      violatedConstraints P Φ (sol_LP 1) = ∅ ∧
      IsMILPPhaseTrace P Φ ∅ S sol ∧
      violatedConstraints P Φ (sol 0) ≠ ∅ ∧
      violatedConstraints P Φ (sol 1) = ∅ ∧
      0 < semiCoarseObj P Φ (sol 1) ∧
      0 < coarseRelativeGap (semiCoarseObj P Φ (sol 1)) (semiCoarseObj P Φ (sol 0)) ∧
      coarseRelativeGap (semiCoarseObj P Φ (sol 1)) (semiCoarseObj P Φ (sol 1)) = 0 ∧
      IsMILPPhaseTrace P Φ (S_LP 1) S_warm solWarm ∧
      violatedConstraints P Φ (solWarm 0) = ∅ := by
  let pt0 := witnessPt 0
  let ptHalf := witnessPt (1 / 2)
  let pt1 := witnessPt 1
  let r0 : Fin 1 × Fin 2 := (0, 0)
  let S_seq : ℕ → Finset (Fin 1 × Fin 2) := fun k ↦ if k = 0 then ∅ else {r0}
  let sol_LP : ℕ → SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1) :=
    fun l ↦ if l = 0 then pt0 else ptHalf
  let sol : ℕ → SemiCoarsePoint 1 2 2 2 (fun _ : Fin 2 ↦ 1) :=
    fun k ↦ if k = 0 then pt0 else pt1
  have hCoarseLHS : ∀ pt, ∀ g : Fin 1,
      coarseConstraintLHS witnessMILP witnessProfiles pt g ≤ hatVec witnessMILP.f g := by
    intro pt g
    rw [coarseConstraintLHS_eq_hatVec, hatVec_apply, hatVec_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, witness_lhs_eq, witness_lhs_eq]
    simp only [witnessMILP, Fin.val_zero, Fin.val_one]; norm_num
  have hObjMk : ∀ y₀, semiCoarseObj witnessMILP witnessProfiles (witnessPt y₀) = 2 * y₀ := by
    intro y₀; simp only [semiCoarseObj_apply, dotProduct, Fin.sum_univ_one, witnessPt,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, witnessMILP]
  have hProfBin : ∀ y₀, IsBinary y₀ → IsSemiCoarseProfileFeasible (witnessPt y₀) := fun y₀ hy₀ ↦
    isSemiCoarseProfileFeasible_of_sum_eq_xbar (by rw [isBinaryVec_iff]; exact fun _ ↦ hy₀)
      isBinaryVec_zero (fun _ ↦ by simp [witnessPt]) isBinaryVec_zero.isUnitIntervalVec
      (fun _ _ ↦ by simp [witnessPt]) isBinaryVec_zero.isUnitIntervalVec
      (fun _ ↦ by simp [witnessPt])
  have hProfHalf : IsSemiCoarseLPProfileFeasible ptHalf :=
    isSemiCoarseLPProfileFeasible_of_sum_eq_xbar
      (by rw [isUnitIntervalVec_iff]; intro _; simp only [ptHalf, witnessPt]; norm_num)
      isBinaryVec_zero.isUnitIntervalVec (fun _ ↦ by simp [ptHalf, witnessPt])
      isBinaryVec_zero.isUnitIntervalVec (fun _ _ ↦ by simp [ptHalf, witnessPt])
      isBinaryVec_zero.isUnitIntervalVec (fun _ ↦ by simp [ptHalf, witnessPt])
  have hViol0 : violatedConstraints witnessMILP witnessProfiles pt0 = {r0} := by
    rw [Finset.ext_iff, Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two]
    simp only [mem_violatedConstraints_iff, witness_lhs_eq, Finset.mem_singleton]
    simp only [pt0, witnessPt, witnessMILP, r0, Prod.mk.injEq, Fin.val_zero, Fin.val_one]; norm_num
  have hViol0Ne : violatedConstraints witnessMILP witnessProfiles pt0 ≠ ∅ := by
    rw [hViol0]; exact Finset.singleton_ne_empty r0
  have hViolHalf : violatedConstraints witnessMILP witnessProfiles ptHalf = ∅ := by
    rw [violatedConstraints_eq_empty_iff, Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      witness_lhs_eq, witness_lhs_eq]
    simp only [ptHalf, witnessPt, witnessMILP, Fin.val_zero, Fin.val_one]; norm_num
  have hViol1 : violatedConstraints witnessMILP witnessProfiles pt1 = ∅ := by
    rw [violatedConstraints_eq_empty_iff, Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      witness_lhs_eq, witness_lhs_eq]
    simp only [pt1, witnessPt, witnessMILP, Fin.val_zero, Fin.val_one]; norm_num
  have hPt0Coarse : pt0 ∈ coarseFeasibleSet witnessMILP witnessProfiles ∅ :=
    mem_coarseFeasibleSet_iff.mpr
      ⟨hProfBin 0 isBinary_zero, hCoarseLHS pt0, fun _ hm ↦ (Finset.notMem_empty _ hm).elim⟩
  have hPtHalfSemiLP : IsSemiCoarseLPFeasible witnessMILP witnessProfiles ptHalf :=
    (isSemiCoarseLPFeasible_iff_violatedConstraints_eq_empty hProfHalf).mpr hViolHalf
  have hPt1Semi : IsSemiCoarseFeasible witnessMILP witnessProfiles pt1 :=
    (isSemiCoarseFeasible_iff_violatedConstraints_eq_empty (hProfBin 1 isBinary_one)).mpr hViol1
  have hMinLP0 : IsMinOn (semiCoarseObj witnessMILP witnessProfiles)
      (coarseLPFeasibleSet witnessMILP witnessProfiles ∅) pt0 := by
    rw [isMinOn_iff]; intro pt hpt
    have hProf := (isCoarseLPFeasible_iff.mp (mem_coarseLPFeasibleSet_iff.mp hpt)).1
    have hy0 := (isUnitIntervalVec_iff.mp (isSemiCoarseLPProfileFeasible_iff.mp hProf).1 0).1
    have hLB := witness_obj_lb hProf; rw [hObjMk 0]; linarith
  have hMinMILP0 : IsMinOn (semiCoarseObj witnessMILP witnessProfiles)
      (coarseFeasibleSet witnessMILP witnessProfiles ∅) pt0 :=
    fun _ hpt ↦ hMinLP0 (coarseFeasibleSet_subset_lp witnessMILP witnessProfiles ∅ hpt)
  have hMinLPHalf : IsMinOn (semiCoarseObj witnessMILP witnessProfiles)
      (coarseLPFeasibleSet witnessMILP witnessProfiles {r0}) ptHalf := by
    rw [isMinOn_iff]; intro pt hpt
    have hC := isCoarseLPFeasible_iff.mp (mem_coarseLPFeasibleSet_iff.mp hpt)
    have hr0 := hC.2.2 r0 (Finset.mem_singleton_self r0)
    rw [witness_lhs_eq] at hr0; simp only [r0, witnessMILP, Fin.val_zero, ↓reduceIte] at hr0
    have hLB := witness_obj_lb hC.1; rw [hObjMk (1 / 2)]; linarith
  have hMinMILP1 : IsMinOn (semiCoarseObj witnessMILP witnessProfiles)
      (coarseFeasibleSet witnessMILP witnessProfiles {r0}) pt1 := by
    rw [isMinOn_iff]; intro pt hpt
    have hC := isCoarseFeasible_iff.mp (mem_coarseFeasibleSet_iff.mp hpt)
    have hr0 := hC.2.2 r0 (Finset.mem_singleton_self r0)
    rw [witness_lhs_eq] at hr0; simp only [r0, witnessMILP, Fin.val_zero, ↓reduceIte] at hr0
    have hyBin := isBinaryVec_iff.mp hC.1.y_binary 0
    rw [isBinary_iff] at hyBin
    have hy1 : pt.y 0 = 1 := by rcases hyBin with h0 | h1 <;> linarith
    have hLB := witness_obj_lb hC.1.isLP; rw [hObjMk 1]; linarith
  have hLPCuts := twoStep_cut_rules hViol0 hViolHalf
  have hMILPCuts := twoStep_cut_rules hViol0 hViol1
  have hLPTrace : IsLPWarmStartTrace witnessMILP witnessProfiles S_seq sol_LP := by
    refine ⟨rfl, fun l ↦ ?_, hLPCuts.1, hLPCuts.2⟩
    rcases eq_or_ne l 0 with rfl | hl
    · exact ⟨coarseFeasibleSet_subset_lp witnessMILP witnessProfiles ∅ hPt0Coarse, hMinLP0⟩
    · simp only [S_seq, sol_LP, hl, ↓reduceIte]
      exact ⟨isCoarseLPFeasible_of_isSemiCoarseLPFeasible hPtHalfSemiLP, hMinLPHalf⟩
  have hMILPTrace : IsMILPPhaseTrace witnessMILP witnessProfiles ∅ S_seq sol := by
    refine ⟨rfl, fun k ↦ ?_, hMILPCuts.1, hMILPCuts.2⟩
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨hPt0Coarse, hMinMILP0⟩
    · simp only [S_seq, sol, hk, ↓reduceIte]
      exact ⟨isCoarseFeasible_of_isSemiCoarseFeasible hPt1Semi, hMinMILP1⟩
  have hWarmTrace :
      IsMILPPhaseTrace witnessMILP witnessProfiles (S_seq 1) (fun _ ↦ {r0}) (fun _ ↦ pt1) :=
    ⟨rfl, fun _ ↦ ⟨isCoarseFeasible_of_isSemiCoarseFeasible hPt1Semi, hMinMILP1⟩,
      fun _ hNe ↦ (hNe hViol1).elim, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨witnessMILP, witnessProfiles, S_seq, S_seq, fun _ ↦ {r0}, sol_LP, sol, fun _ ↦ pt1,
    by norm_num [witnessMILP], witnessProfiles_isValid, hLPTrace, hViol0Ne, hViolHalf, hMILPTrace,
    hViol0Ne, hViol1, ?_, ?_, coarseRelativeGap_self _, hWarmTrace, hViol1⟩
  · simp only [sol, one_ne_zero, ↓reduceIte, pt1, hObjMk]; norm_num
  · simp only [sol, one_ne_zero, ↓reduceIte, coarseRelativeGap_apply, pt0, pt1, hObjMk]; norm_num

end Witnesses

end TwoLevelMILP

end Papers.arxiv_1504_04589
