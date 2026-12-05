module

public import Papers.arxiv_1504_04589.Cogeneration.CoarsenedModels
public import Papers.arxiv_1504_04589.Cogeneration.MovingHorizon
public import Papers.arxiv_1504_04589.TwoLevel.DualCoarsening

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Level Integration for Building Cogeneration (`arXiv:1504.04589v1`, §§2–3)

Integrates the building cogeneration full, semi-coarse, and coarse MILP models
(`Cogeneration.FullModel`, `Cogeneration.Profiles`, `Cogeneration.CoarsenedModels`), rolling-window
moving-horizon profile generation and selection (`Cogeneration.MovingHorizon`), and the two-level
relative objective gap (`TwoLevel.DualCoarsening`).

## Main declarations

In `namespace Papers.arxiv_1504_04589.Cogeneration`:

1. **Exact midnight-switching objective decomposition**:
   - `midnightSwitchCost`, `midnightSwitchCost_def`, `midnightSwitchCost_apply`,
     `midnightSwitchCost_nonneg`: lifetime-scaled discounted inter-day switching cost across
     midnight transitions `h.val + 1 = δ` with `d.val + 1 < D`.
   - `obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch`: exact decomposition
     `P.obj (liftFullPoint Φ pt) = cogenCoarseObj P Φ pt +`
     `midnightSwitchCost P (liftFullPoint Φ pt)`.
2. **Moving-horizon lifting and coarse relaxation**:
   - `isFeasible_liftFullPoint_of_movingHorizonRun`: full-model feasibility of lifted solutions
     built from a moving-horizon profile pool `run.toCogenProfiles`.
   - `isCoarseCogenFeasible_of_movingHorizonRun`: coarse cogeneration feasibility from semi-coarse
     feasibility over `run.toCogenProfiles`.
3. **Full-horizon (`wWin = D`) exactness (`\label{P:aggMILP-upper}` counterpart)**:
   - `fullHorizonRun`, `fullHorizonCoarsePoint`: canonical single-window run (`wWin = D`) and
     associated semi-coarse selector point for a feasible full-horizon point `pt`.
   - `isSemiCoarseCogenFeasible_fullHorizonRun_of_dayHours` and
     `isSemiCoarseCogenFeasible_fullHorizonRun`: semi-coarse feasibility of `fullHorizonCoarsePoint`
     over `(fullHorizonRun P hD pt hFeas).toCogenProfiles` when monthly hour sets `P.monthHours m`
     consist of whole days.
   - `liftFullPoint_fullHorizonRun_eq_tightenSwitch` and `cogenCoarseObj_fullHorizonRun_le`:
     exact reconstruction of `P.tightenSwitch pt` and objective upper bound
     `cogenCoarseObj P _ (fullHorizonCoarsePoint P pt) ≤ P.obj pt`.
4. **Cogeneration feasible sets, coarse lower bound, and relative gap (`\label{eq.gap}`)**:
   - `semiCoarseCogenFeasibleSet`, `coarseCogenFeasibleSet`,
     `semiCoarseCogenFeasibleSet_subset_coarseCogenFeasibleSet`,
     `cogenCoarseObj_le_of_isCoarseCogenFeasible`, `cogenCoarseObj_le_of_isSemiCoarseCogenFeasible`,
     `cogenRelativeGap_nonneg`, and `exists_nondegenerate_cogenRelativeGap_witness`.
5. **Moving-horizon profile selection completeness (`cogen.tex`, lines 103–105)**:
   - `movingHorizonRun_prodPool_bounds`: unit generation envelope bounds on any candidate pool of
     daily production profiles extracted from `run.daySnapshot`, feeding directly into
     `exists_minMax_totalProd_envelope`.
   - `exists_mostFrequent_onOff_snapshot`, `exists_mostFrequent_onOff_unitSnapshot`: existence of a
     most frequent binary daily on/off snapshot in `run.daySnapshot` (per unit or across all units
     of technology `j`).
   - `exists_nearestCentroid_cluster`: existence of a nearest cluster centroid under
     `profileLeastSquaresDist` for `k`-means profile selection (`k > 0`).
6. **Non-degenerate optimal switching witness**:
   - `exists_nondegenerate_isMinOn_switch_witness`: concrete non-degenerate 2-hour cogeneration
     instance and optimal feasible point `pt` (`IsMinOn P.obj P.feasibleSet pt`) with strictly
     active unit switching (`w = 1`), witnessing the hypotheses of
     `FullParams.isBinary_w_of_isMinOn`.

## Source correspondence

- `FullModel.tex`, `SemiCoarseModel.tex`, `CoarseModel.tex`: objectives of `(A.22)`
  (`FullModel.tex:44-48`) vs `(C.23)`–`(D.24)` (`SemiCoarseModel.tex:5-11`, `CoarseModel.tex:5-11`)
  (`obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch`).
- `multilevelMIP.tex`: Proposition 2.2 (`\label{P:aggMILP-upper}`) cogeneration counterpart
  (`fullHorizonRun`, `fullHorizonCoarsePoint`, `isSemiCoarseCogenFeasible_fullHorizonRun`,
  `liftFullPoint_fullHorizonRun_eq_tightenSwitch`, `cogenCoarseObj_fullHorizonRun_le`).
- `cogen.tex`: Section 3.4 (`\label{sec.profgen}`, lines 103–105:
  `movingHorizonRun_prodPool_bounds`, `exists_mostFrequent_onOff_snapshot`,
  `exists_mostFrequent_onOff_unitSnapshot`, `exists_nearestCentroid_cluster`).
- `results.tex`: Section 4.5, equation `(4.21)` (`\label{sec.coarsesol}`, `\label{eq.gap}`,
  lines 264–272: `cogenRelativeGap_nonneg`, `exists_nondegenerate_cogenRelativeGap_witness`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

open scoped Matrix

namespace Cogeneration

/-! ### 1. Exact midnight-switching objective identity -/

section MidnightSwitchCost

/-- Lifetime-scaled discounted inter-day switching cost incurred at midnight transitions
`h.val + 1 = δ` with `d.val + 1 < D`, which appear in `FullParams.obj` (objective of `(A.22)`) and
are omitted from `cogenCoarseObj` (objectives of `(C.23)`–`(D.24)`). -/
noncomputable def midnightSwitchCost {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) : ℝ :=
  (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
    ∑ d : Fin D, ∑ h : Fin δ,
      if h.val + 1 = δ ∧ d.val + 1 < D then
        Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
          P.switchCost j * pt.w j i (hourOfDay d h)
      else 0

lemma midnightSwitchCost_def {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) :
    midnightSwitchCost P pt =
      (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
        ∑ d : Fin D, ∑ h : Fin δ,
          if h.val + 1 = δ ∧ d.val + 1 < D then
            Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
              P.switchCost j * pt.w j i (hourOfDay d h)
          else 0 := rfl

@[simp, grind =]
lemma midnightSwitchCost_apply {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) :
    midnightSwitchCost P pt =
      (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
        ∑ d : Fin D, ∑ h : Fin δ,
          if h.val + 1 = δ ∧ d.val + 1 < D then
            Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
              P.switchCost j * pt.w j i (hourOfDay d h)
          else 0 := rfl

/-- Under nonnegative lifetime, discount factor, switching costs, and switching variables,
`midnightSwitchCost P pt` is nonnegative. -/
theorem midnightSwitchCost_nonneg {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount}
    (hH : 0 ≤ P.lifetimeHours) (hY : 0 ≤ P.discountFactor)
    (hW : ∀ j, 0 ≤ P.switchCost j) (hw : ∀ j i t, 0 ≤ pt.w j i t) :
    0 ≤ midnightSwitchCost P pt := by
  rw [midnightSwitchCost_apply]
  refine mul_nonneg (div_nonneg hH (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun h _ ↦ ?_)
  split_ifs
  · refine mul_nonneg (pow_nonneg hY _) (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW j) (hw j i (hourOfDay d h)))
  · exact le_rfl

private lemma binary_sum_le_one_cases {K : ℕ} {v : Fin K → ℝ}
    (hBin : ∀ k, IsBinary (v k)) (hSum : ∑ k, v k ≤ 1) :
    (∀ k, v k = 0) ∨ ∃ k₀, v k₀ = 1 ∧ ∀ k ≠ k₀, v k = 0 := by
  by_cases hAllZero : ∀ k, v k = 0
  · exact Or.inl hAllZero
  · push Not at hAllZero
    rcases hAllZero with ⟨k₀, hk₀Ne⟩
    refine Or.inr ⟨k₀, (hBin k₀).resolve_left hk₀Ne,
      fun k hkNe ↦ (hBin k).resolve_right fun hk1 ↦ ?_⟩
    have hSub : ({k₀, k} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hTwo : (2 : ℝ) ≤ ∑ k', v k' := calc
      (2 : ℝ) = v k₀ + v k := by linarith [(hBin k₀).resolve_left hk₀Ne]
      _ = ∑ k' ∈ ({k₀, k} : Finset (Fin K)), v k' := (Finset.sum_pair hkNe.symm).symm
      _ ≤ ∑ k' : Fin K, v k' :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun k' _ _ ↦ (hBin k').nonneg
    linarith

private lemma lift_w_eq_sum_switchProfile_of_lt {D δ M Ko Kp Ku Kq Kb Ks : ℕ}
    {unitCount : Tech → ℕ}
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks)
    (j : GenTech) (i : Fin (unitCount j.toTech)) (d : Fin D) (h : Fin δ)
    (hh : h.val + 1 < δ)
    (hxBin : ∀ k, IsBinary (pt.xbar j i d k)) (hxSum : ∑ k, pt.xbar j i d k ≤ 1) :
    (liftFullPoint Φ pt).w j i (hourOfDay d h) =
      ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h := by
  have ht : (hourOfDay d h).val + 1 < D * δ := calc
    d.val * δ + h.val + 1 < d.val * δ + δ := by omega
    _ = (d.val + 1) * δ := by ring
    _ ≤ D * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt d.isLt)
  rw [liftFullPoint_w]
  split_ifs
  rw [hourOfDay_succ_intra d h hh ht]
  simp only [liftFullPoint_x, dayOfHour_hourOfDay, intraHour_hourOfDay, switchProfile_apply]
  have hSw : ∀ k, (if hh0 : h.val + 1 < δ then
      |Φ.Xbar j k ⟨h.val + 1, hh0⟩ - Φ.Xbar j k h| else 0) =
      |Φ.Xbar j k ⟨h.val + 1, hh⟩ - Φ.Xbar j k h| := fun _ ↦ by split_ifs; rfl
  simp_rw [hSw]
  rcases binary_sum_le_one_cases hxBin hxSum with hAllZero | ⟨k₀, hk₀One, hkOther⟩
  · simp [hAllZero]
  · have hSingle (f : Fin Ko → ℝ) : ∑ k, pt.xbar j i d k * f k = f k₀ := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hkOther k hk])
        (fun hMem ↦ absurd (Finset.mem_univ _) hMem), hk₀One, one_mul]
    rw [hSingle, hSingle, hSingle]

private lemma lift_w_lastHour_lastDay_eq_zero {D δ M Ko Kp Ku Kq Kb Ks : ℕ}
    {unitCount : Tech → ℕ}
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks)
    (j : GenTech) (i : Fin (unitCount j.toTech)) (d : Fin D) (h : Fin δ)
    (hhEq : h.val + 1 = δ) (hdEq : d.val + 1 = D) :
    (liftFullPoint Φ pt).w j i (hourOfDay d h) = 0 := by
  have hNotLt : ¬ (hourOfDay d h).val + 1 < D * δ := by
    rw [val_hourOfDay]
    have hEq : d.val * δ + h.val + 1 = D * δ := calc
      d.val * δ + h.val + 1 = d.val * δ + (h.val + 1) := by ring
      _ = d.val * δ + δ := by rw [hhEq]
      _ = (d.val + 1) * δ := by ring
      _ = D * δ := by rw [hdEq]
    omega
  rw [liftFullPoint_w]
  exact dite_eq_right_iff.mpr fun hlt ↦ absurd hlt hNotLt

/-- Exact midnight-switching identity relating the full objective `P.obj (liftFullPoint Φ pt)`
and the coarsened objective `cogenCoarseObj P Φ pt`: when `pt.xbar j i d` has binary entries summing
to at most `1`, `P.obj (liftFullPoint Φ pt)` equals `cogenCoarseObj P Φ pt` plus the inter-day
midnight switching cost `midnightSwitchCost P (liftFullPoint Φ pt)`. -/
theorem obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch
    {D δ M Ko Kp Ku Kq Kb Ks : ℕ}
    (P : FullParams (D * δ) M) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks)
    (hxBin : ∀ j i d k, IsBinary (pt.xbar j i d k))
    (hxSum : ∀ j i d, ∑ k, pt.xbar j i d k ≤ 1) :
    P.obj (liftFullPoint Φ pt) =
      cogenCoarseObj P Φ pt + midnightSwitchCost P (liftFullPoint Φ pt) := by
  have hSwitchHour : ∀ d : Fin D, ∀ h : Fin δ,
      Ybar P d h * (∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
        P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)) =
      Ybar P d h * (∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
        P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
      (if h.val + 1 = δ ∧ d.val + 1 < D then
        Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
          P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)
      else 0) := by
    intro d h
    by_cases hh : h.val + 1 < δ
    · have hNe : ¬ (h.val + 1 = δ ∧ d.val + 1 < D) := by omega
      rw [ite_eq_right_iff.mpr (fun hAnd ↦ absurd hAnd hNe), add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lift_w_eq_sum_switchProfile_of_lt Φ pt j i d h hh (hxBin j i d) (hxSum j i d)]
    · have hhEq : h.val + 1 = δ := by have := h.isLt; omega
      have hCoarseZero :
          Ybar P d h * (∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
            P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) = 0 := by
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
            (Finset.sum_eq_zero fun k _ ↦ ?_))
        rw [switchProfile_apply, dite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hh), mul_zero]
      rw [hCoarseZero, zero_add]
      by_cases hd : d.val + 1 < D
      · exact (ite_eq_left_iff.mpr fun hNot ↦ absurd ⟨hhEq, hd⟩ hNot).symm
      · have hdEq : d.val + 1 = D := by have := d.isLt; omega
        have hNot : ¬ (h.val + 1 = δ ∧ d.val + 1 < D) := by omega
        rw [ite_eq_right_iff.mpr (fun hAnd ↦ absurd hAnd hNot)]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun i _ ↦ ?_)
        rw [lift_w_lastHour_lastDay_eq_zero Φ pt j i d h hhEq hdEq, mul_zero]
  have hHourly : ∀ d : Fin D, ∀ h : Fin δ,
      Ybar P d h *
        (∑ j : GenTech, (P.omCost j * (liftFullPoint Φ pt).pTotal j (hourOfDay d h) +
          ∑ i, P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)) +
          P.gasPrice (hourOfDay d h) * (liftFullPoint Φ pt).q (hourOfDay d h) +
          P.elecPrice (hourOfDay d h) * (liftFullPoint Φ pt).u (hourOfDay d h)) =
      Ybar P d h *
        (∑ j : GenTech, (P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
          ∑ i, P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
          P.gasPrice (hourOfDay d h) * ∑ k, pt.qbar d k * Φ.Qbar k h +
          P.elecPrice (hourOfDay d h) * ∑ k, pt.ubar d k * Φ.Ubar k h) +
      (if h.val + 1 = δ ∧ d.val + 1 < D then
        Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
          P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)
      else 0) := by
    intro d h
    simp only [FullPoint.pTotal_apply, liftFullPoint_pUnit, liftFullPoint_q, liftFullPoint_u,
      dayOfHour_hourOfDay, intraHour_hourOfDay, Finset.sum_add_distrib, mul_add]
    have hSw := hSwitchHour d h
    simp only [Finset.mul_sum] at hSw ⊢
    linarith
  rw [FullParams.obj_apply, cogenCoarseObj_apply, midnightSwitchCost_apply,
    sum_hours_eq_sum_days_hours]
  simp only [liftFullPoint_y, liftFullPoint_uMax]
  have hDaySum :
      ∑ d : Fin D, ∑ h : Fin δ, P.discountFactor ^ ((hourOfDay d h).val + 1) *
        (∑ j : GenTech, (P.omCost j * (liftFullPoint Φ pt).pTotal j (hourOfDay d h) +
          ∑ i, P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)) +
          P.gasPrice (hourOfDay d h) * (liftFullPoint Φ pt).q (hourOfDay d h) +
          P.elecPrice (hourOfDay d h) * (liftFullPoint Φ pt).u (hourOfDay d h)) =
      (∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
        (∑ j : GenTech, (P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
          ∑ i, P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
          P.gasPrice (hourOfDay d h) * ∑ k, pt.qbar d k * Φ.Qbar k h +
          P.elecPrice (hourOfDay d h) * ∑ k, pt.ubar d k * Φ.Ubar k h)) +
      (∑ d : Fin D, ∑ h : Fin δ,
        if h.val + 1 = δ ∧ d.val + 1 < D then
          Ybar P d h * ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
            P.switchCost j * (liftFullPoint Φ pt).w j i (hourOfDay d h)
        else 0) := by
    simp_rw [← Ybar_apply, hHourly, Finset.sum_add_distrib]
  rw [hDaySum]
  ring

end MidnightSwitchCost

/-! ### 2. Moving-horizon lifting and coarse relaxation soundness -/

section MovingHorizonLifting

/-- Any semi-coarse cogeneration solution `pt` over the moving-horizon profile pool
`run.toCogenProfiles` (with `∀ j, 0 ≤ P.minPower j` and day-consistent monthly hour sets) lifts via
`liftFullPoint` to a feasible solution of the full cogeneration MILP `P`. -/
theorem isFeasible_liftFullPoint_of_movingHorizonRun {D δ M wWin : ℕ}
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {pt : CogenCoarsePoint D M P.unitCount (D * (P.unitCount .chp + P.unitCount .pow)) 1 D D D D}
    (run : MovingHorizonRun P wWin) (hMinNonneg : ∀ j, 0 ≤ P.minPower j)
    (hMonth : ∀ m d h, hourOfDay d h ∈ P.monthHours m → d ∈ monthDays m)
    (hFeas : IsSemiCoarseCogenFeasible P monthDays run.toCogenProfiles pt) :
    P.IsFeasible (liftFullPoint run.toCogenProfiles pt) :=
  isFeasible_liftFullPoint (run.toCogenProfiles_isValid hMinNonneg) hMonth hFeas

/-- Any semi-coarse cogeneration solution `pt` over `run.toCogenProfiles` is also feasible for the
coarse cogeneration MILP `IsCoarseCogenFeasible`. -/
theorem isCoarseCogenFeasible_of_movingHorizonRun {D δ M wWin : ℕ}
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {pt : CogenCoarsePoint D M P.unitCount (D * (P.unitCount .chp + P.unitCount .pow)) 1 D D D D}
    (run : MovingHorizonRun P wWin)
    (hFeas : IsSemiCoarseCogenFeasible P monthDays run.toCogenProfiles pt) :
    IsCoarseCogenFeasible P monthDays run.toCogenProfiles pt :=
  isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible hFeas

end MovingHorizonLifting

/-! ### 3. Full-horizon (`wWin = D`) exactness of `MovingHorizonRun.toCogenProfiles` -/

section FullHorizonExactness

private lemma isFeasible_of_params_eq {T M : ℕ} {P Q : FullParams T M}
    (hEq : Q = P) {ptQ : FullPoint T M Q.unitCount} {ptP : FullPoint T M P.unitCount}
    (hPt : HEq ptQ ptP) (hFeas : P.IsFeasible ptP) :
    Q.IsFeasible ptQ := by
  subst hEq
  cases hPt
  exact hFeas

private lemma movingHorizonWindow_full_eq {D δ M : ℕ} (P : FullParams (D * δ) M)
    (k : Fin (D - D + 1)) :
    P.movingHorizonWindow D le_rfl k = P := by
  have hk : k.val = 0 := by omega
  rcases P with ⟨unitCount, capCost, lifetimeHours, discountFactor, omCost, elecPrice, gasPrice,
    peakPrice, monthEndHour, monthHours, switchCost, thermalCap, battCap, powerDemand, heatDemand,
    minPower, maxPower, powerEff, thermalEff, battLoss, heatLoss⟩
  rw [FullParams.movingHorizonWindow_def, FullParams.windowParams_def]
  simp only [hk, zero_mul, zero_add, Fin.eta, Finset.filter_univ_mem]

/-- Every window solution `pt` in `fullHorizonRun` is feasible on the single full-horizon window. -/
theorem fullHorizonRun_sol_feasible {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (k : Fin (D - D + 1)) : (P.movingHorizonWindow D le_rfl k).IsFeasible pt :=
  isFeasible_of_params_eq (movingHorizonWindow_full_eq P k) HEq.rfl hFeas

/-- Canonical full-horizon moving-horizon run (`wWin = D`) built from a single feasible solution
`pt` of the full cogeneration MILP `P`. -/
def fullHorizonRun {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt) :
    MovingHorizonRun P D where
  one_le_wWin := hD
  wWin_le := le_rfl
  sol := fun _ ↦ pt
  sol_feasible := fullHorizonRun_sol_feasible P pt hFeas

lemma fullHorizonRun_def {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt) :
    fullHorizonRun P hD pt hFeas =
      { one_le_wWin := hD
        wWin_le := le_rfl
        sol := fun _ ↦ pt
        sol_feasible := fullHorizonRun_sol_feasible P pt hFeas } := rfl

@[simp, grind =]
lemma fullHorizonRun_sol {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (k : Fin (D - D + 1)) :
    (fullHorizonRun P hD pt hFeas).sol k = pt := rfl

private lemma fullHorizonRun_scheduleLocalDay {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt) (d : Fin D) :
    (fullHorizonRun P hD pt hFeas).scheduleLocalDay d = d := by
  rw [MovingHorizonRun.scheduleLocalDay_def]
  split_ifs with hlt
  · omega
  · ext; simp

private lemma windowHourIdx_eq_hourOfDay {D δ : ℕ} (d : Fin D) (h : Fin δ) :
    windowHourIdx d h = hourOfDay d h :=
  Fin.ext rfl

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_xBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (j : GenTech) (i : Fin (P.unitCount j.toTech)) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).xBar j i h = pt.x j i (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_xBar]
  dsimp only
  rw [extractXbar_apply, fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay,
    windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_pBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (j : GenTech) (i : Fin (P.unitCount j.toTech)) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).pBar j i h =
      pt.pUnit j i (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_pBar]
  dsimp only
  rw [extractPbar_apply, fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay,
    windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_qBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).qBar h = pt.q (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_qBar, extractQbar_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_uBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).uBar h = pt.u (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_uBar, extractUbar_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_bBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).bBar h = pt.b (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_bBar, extractBbar_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_bBarIO {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).bBarIO h = pt.bIO (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_bBarIO, extractBbarIO_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_sBar {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).sBar h = pt.s (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_sBar, extractSbar_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

@[simp, grind =]
lemma fullHorizonRun_daySnapshot_sBarOut {D δ M : ℕ} (P : FullParams (D * δ) M) (hD : 0 < D)
    (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (d : Fin D) (h : Fin δ) :
    ((fullHorizonRun P hD pt hFeas).daySnapshot d).sBarOut h = pt.sOut (hourOfDay d h) := by
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_sBarOut, extractSbarOut_apply,
    fullHorizonRun_sol, fullHorizonRun_scheduleLocalDay, windowHourIdx_eq_hourOfDay]

/-- Canonical semi-coarse decision point selecting on each day `d` the daily unit profiles
`unitProfileIdx P d j i` and daily aggregate profiles `d` generated from `pt`. -/
def fullHorizonCoarsePoint {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) :
    CogenCoarsePoint D M P.unitCount (D * (P.unitCount .chp + P.unitCount .pow)) 1 D D D D where
  y := pt.y
  uMax := pt.uMax
  xbar j i d k := if k = unitProfileIdx P d j i then 1 else 0
  pbar j i d k _ := if k = unitProfileIdx P d j i then 1 else 0
  ubar d k := if k = d then 1 else 0
  bbar d k := if k = d then 1 else 0
  sbar d k := if k = d then 1 else 0
  qbar d k := if k = d then 1 else 0

lemma fullHorizonCoarsePoint_def {D δ M : ℕ} (P : FullParams (D * δ) M)
    (pt : FullPoint (D * δ) M P.unitCount) :
    fullHorizonCoarsePoint P pt =
      { y := pt.y
        uMax := pt.uMax
        xbar := fun j i d k ↦ if k = unitProfileIdx P d j i then 1 else 0
        pbar := fun j i d k _ ↦ if k = unitProfileIdx P d j i then 1 else 0
        ubar := fun d k ↦ if k = d then 1 else 0
        bbar := fun d k ↦ if k = d then 1 else 0
        sbar := fun d k ↦ if k = d then 1 else 0
        qbar := fun d k ↦ if k = d then 1 else 0 } := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_y {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} :
    (fullHorizonCoarsePoint P pt).y = pt.y := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_uMax {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} :
    (fullHorizonCoarsePoint P pt).uMax = pt.uMax := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_xbar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (j : GenTech) (i : Fin (P.unitCount j.toTech))
    (d : Fin D) (k : Fin (D * (P.unitCount .chp + P.unitCount .pow))) :
    (fullHorizonCoarsePoint P pt).xbar j i d k = if k = unitProfileIdx P d j i then 1 else 0 :=
  rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_pbar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (j : GenTech) (i : Fin (P.unitCount j.toTech))
    (d : Fin D) (k : Fin (D * (P.unitCount .chp + P.unitCount .pow))) (l : Fin 1) :
    (fullHorizonCoarsePoint P pt).pbar j i d k l =
      if k = unitProfileIdx P d j i then 1 else 0 := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_ubar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (d k : Fin D) :
    (fullHorizonCoarsePoint P pt).ubar d k = if k = d then 1 else 0 := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_bbar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (d k : Fin D) :
    (fullHorizonCoarsePoint P pt).bbar d k = if k = d then 1 else 0 := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_sbar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (d k : Fin D) :
    (fullHorizonCoarsePoint P pt).sbar d k = if k = d then 1 else 0 := rfl

@[simp, grind =]
lemma fullHorizonCoarsePoint_qbar {D δ M : ℕ} {P : FullParams (D * δ) M}
    {pt : FullPoint (D * δ) M P.unitCount} (d k : Fin D) :
    (fullHorizonCoarsePoint P pt).qbar d k = if k = d then 1 else 0 := rfl

private lemma sum_ite_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k₀ : ι) (f : ι → ℝ) :
    ∑ k : ι, (if k = k₀ then (1 : ℝ) else 0) * f k = f k₀ := by
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk])
    (fun hMem ↦ absurd (Finset.mem_univ _) hMem)]
  simp

/-- Semi-coarse feasibility of `fullHorizonCoarsePoint P pt` over
`(fullHorizonRun P hD pt hFeas).toCogenProfiles` for any monthly day-set family `monthDays`
whose days have all intra-day hours contained in `P.monthHours m`. -/
theorem isSemiCoarseCogenFeasible_fullHorizonRun_of_dayHours {D δ M : ℕ}
    (P : FullParams (D * δ) M) (hD : 0 < D) (pt : FullPoint (D * δ) M P.unitCount)
    (hFeas : P.IsFeasible pt) (monthDays : Fin M → Finset (Fin D))
    (hDayHours : ∀ m d h, d ∈ monthDays m → hourOfDay d h ∈ P.monthHours m) :
    IsSemiCoarseCogenFeasible P monthDays
      (fullHorizonRun P hD pt hFeas).toCogenProfiles (fullHorizonCoarsePoint P pt) := by
  let run := fullHorizonRun P hD pt hFeas
  let Φ := run.toCogenProfiles
  let q := fullHorizonCoarsePoint P pt
  have hxSum : ∀ j i d h, ∑ k, q.xbar j i d k * Φ.Xbar j k h = pt.x j i (hourOfDay d h) := by
    intro j i d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul]
    exact (congrFun (run.toCogenProfiles_Xbar_unitProfileIdx d j i) h).trans
      (fullHorizonRun_daySnapshot_xBar P hD pt hFeas d j i h)
  have hpSum : ∀ j i d h,
      ∑ k, ∑ l, q.pbar j i d k l * Φ.Pbar j k l h = pt.pUnit j i (hourOfDay d h) := by
    intro j i d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    simp only [Fin.sum_univ_one, sum_ite_eq_mul]
    exact (congrFun (run.toCogenProfiles_Pbar_unitProfileIdx d j i 0) h).trans
      (fullHorizonRun_daySnapshot_pBar P hD pt hFeas d j i h)
  have huSum : ∀ d h, ∑ k, q.ubar d k * Φ.Ubar k h = pt.u (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Ubar, fullHorizonRun_daySnapshot_uBar]
  have hbSum : ∀ d h, ∑ k, q.bbar d k * Φ.Bbar k h = pt.b (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Bbar, fullHorizonRun_daySnapshot_bBar]
  have hbIOSum : ∀ d h, ∑ k, q.bbar d k * Φ.BbarIO k h = pt.bIO (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_BbarIO,
      fullHorizonRun_daySnapshot_bBarIO]
  have hsSum : ∀ d h, ∑ k, q.sbar d k * Φ.Sbar k h = pt.s (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Sbar, fullHorizonRun_daySnapshot_sBar]
  have hsOutSum : ∀ d h, ∑ k, q.sbar d k * Φ.SbarOut k h = pt.sOut (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_SbarOut,
      fullHorizonRun_daySnapshot_sBarOut]
  have hqSum : ∀ d h, ∑ k, q.qbar d k * Φ.Qbar k h = pt.q (hourOfDay d h) := by
    intro d h
    dsimp only [q, Φ, fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Qbar, fullHorizonRun_daySnapshot_qBar]
  rw [isSemiCoarseCogenFeasible_iff]
  refine ⟨hFeas.y_bounds, fun d h ↦ ?_, ⟨fun j i d k ↦ ?_, fun j i d ↦ ?_⟩,
    fun j d h ↦ ?_, fun j i hi d h ↦ ?_,
    ⟨fun j i d k l ↦ ?_, fun j i d k ↦ ?_, fun j i d ↦ ?_⟩,
    ⟨hFeas.uMax_nonneg, fun m d hd h ↦ ?_⟩, fun hδ d hd ↦ ?_, fun hD' hδ ↦ ?_,
    fun d h ↦ ?_, fun d h ↦ ?_, ⟨fun d hd h ↦ ?_, fun d h hh ↦ ?_⟩,
    fun hD' hδ ↦ ?_, fun d h ↦ ?_, fun d h ↦ ?_,
    ⟨fun d k ↦ ?_, fun d k ↦ ?_, fun d k ↦ ?_, fun d k ↦ ?_⟩,
    ⟨fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩⟩
  · change DbarP P d h ≤
      ∑ j : GenTech, ∑ i, ∑ k, ∑ l, q.pbar j i d k l * Φ.Pbar j k l h +
        ∑ k, q.ubar d k * Φ.Ubar k h - ∑ k, q.bbar d k * Φ.BbarIO k h
    simp only [DbarP_apply, hpSum, huSum, hbIOSum]
    exact hFeas.powerDemand_le (hourOfDay d h)
  · dsimp only [fullHorizonCoarsePoint]; split_ifs; exacts [isBinary_one, isBinary_zero]
  · simp
  · change ∑ i, ∑ k, q.xbar j i d k * Φ.Xbar j k h ≤ (q.y j.toTech : ℝ)
    simp only [hxSum]
    exact hFeas.sum_x_le j (hourOfDay d h)
  · change ∑ k, q.xbar j ⟨i.val + 1, hi⟩ d k * Φ.Xbar j k h ≤ ∑ k, q.xbar j i d k * Φ.Xbar j k h
    simp only [hxSum]
    exact hFeas.x_symbrk j i hi (hourOfDay d h)
  · dsimp only [fullHorizonCoarsePoint]; split_ifs <;> norm_num
  · simp
  · simp
  · change 0 ≤ ∑ k, q.ubar d k * Φ.Ubar k h ∧ ∑ k, q.ubar d k * Φ.Ubar k h ≤ q.uMax m
    rw [huSum]
    exact hFeas.u_le_uMax m (hDayHours m d h hd)
  · change ∑ k, q.bbar ⟨d.val + 1, hd⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, q.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
        Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩)
    have hRHS :
        ∑ k, q.bbar d k * ((1 - P.battLoss) * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ +
          Φ.BbarIO k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) =
        (1 - P.battLoss) * pt.b (hourOfDay d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) +
          pt.bIO (hourOfDay d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k, q.bbar d k * ((1 - P.battLoss) * Φ.Bbar k
          ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) =
          (1 - P.battLoss) * ∑ k, q.bbar d k * Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, hbSum, hbIOSum]
    rw [hbSum, hRHS]
    have ht : (hourOfDay d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩).val + 1 < D * δ := by
      rw [val_hourOfDay]
      have hEq : d.val * δ + (δ - 1) + 1 = (d.val + 1) * δ := by
        have h1 : δ - 1 + 1 = δ := Nat.sub_add_cancel hδ
        calc d.val * δ + (δ - 1) + 1 = d.val * δ + (δ - 1 + 1) := by ring
          _ = d.val * δ + δ := by rw [h1]
          _ = (d.val + 1) * δ := by ring
      rw [hEq]
      exact (Nat.mul_lt_mul_right hδ).mpr hd
    have hSucc : (⟨(hourOfDay d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩).val + 1, ht⟩ :
        Fin (D * δ)) = hourOfDay ⟨d.val + 1, hd⟩ ⟨0, hδ⟩ :=
      hourOfDay_succ_midnight d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
        (Nat.sub_add_cancel hδ) hd ht
    rw [← hSucc]
    exact hFeas.battery_step (hourOfDay d ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩) ht
  · have hT : 0 < D * δ := Nat.mul_pos hD' hδ
    change ∑ k, q.bbar ⟨0, hD'⟩ k * Φ.Bbar k ⟨0, hδ⟩ =
      ∑ k, q.bbar ⟨D - 1, Nat.sub_lt hD' Nat.one_pos⟩ k *
        Φ.Bbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
    rw [hbSum, hbSum, ← hourOfDay_zero_zero hD' hδ hT, ← hourOfDay_last_last hD' hδ hT]
    exact hFeas.battery_boundary hT
  · change ∑ k, q.bbar d k * Φ.Bbar k h ≤ P.battCap * (q.y .batt : ℝ)
    rw [hbSum]
    exact (hFeas.b_bounds (hourOfDay d h)).2
  · change DbarQ P d h ≤ ∑ k, q.sbar d k * Φ.SbarOut k h + ∑ k, q.qbar d k * Φ.Qbar k h
    rw [DbarQ_apply, hsOutSum, hqSum]
    exact hFeas.heatDemand_le (hourOfDay d h)
  · have hδ : 0 < δ := Nat.zero_lt_of_lt h.isLt
    change ∑ k, q.sbar d k *
        ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
      ∑ k, q.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
      ∑ k, q.sbar d k * Φ.SbarOut k h ≤
      (P.thermalEff .chp / P.powerEff .chp) * ∑ i, ∑ k, ∑ l, q.pbar .chp i d k l * Φ.Pbar .chp k l h
    have hLHS :
        ∑ k, q.sbar d k *
            ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
              Φ.Sbar k) h +
          ∑ k, q.sbar ⟨d.val + 1, hd⟩ k * (cornerLastFirst δ *ᵥ Φ.Sbar k) h +
          ∑ k, q.sbar d k * Φ.SbarOut k h =
        ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
            Φ.Sbar d) h +
          (cornerLastFirst δ *ᵥ Φ.Sbar ⟨d.val + 1, hd⟩) h +
          pt.sOut (hourOfDay d h) := by
      congr 1
      · congr 1
        · dsimp only [q, fullHorizonCoarsePoint]; rw [sum_ite_eq_mul]
        · dsimp only [q, fullHorizonCoarsePoint]; rw [sum_ite_eq_mul]
      · exact hsOutSum d h
    rw [hLHS]
    simp only [hpSum, ← FullPoint.pTotal_apply]
    by_cases hh : h.val + 1 < δ
    · rw [storageCoupling_intra P.heatLoss (Φ.Sbar d) (Φ.Sbar ⟨d.val + 1, hd⟩) h hh]
      have hS0 : Φ.Sbar d h = pt.s (hourOfDay d h) :=
        (MovingHorizonRun.toCogenProfiles_Sbar run d ▸
          fullHorizonRun_daySnapshot_sBar P hD pt hFeas d h)
      have hS1 : Φ.Sbar d ⟨h.val + 1, hh⟩ = pt.s (hourOfDay d ⟨h.val + 1, hh⟩) :=
        (MovingHorizonRun.toCogenProfiles_Sbar run d ▸
          fullHorizonRun_daySnapshot_sBar P hD pt hFeas d ⟨h.val + 1, hh⟩)
      have ht : (hourOfDay d h).val + 1 < D * δ := calc
        d.val * δ + h.val + 1 < d.val * δ + δ := by omega
        _ = (d.val + 1) * δ := by ring
        _ ≤ D * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt d.isLt)
      rw [hS0, hS1, ← hourOfDay_succ_intra d h hh ht]
      exact hFeas.storage_step (hourOfDay d h) ht
    · have hhEq : h.val + 1 = δ := by have := h.isLt; omega
      rw [storageCoupling_midnight P.heatLoss (Φ.Sbar d) (Φ.Sbar ⟨d.val + 1, hd⟩) h hhEq]
      have hS0 : Φ.Sbar d h = pt.s (hourOfDay d h) :=
        (MovingHorizonRun.toCogenProfiles_Sbar run d ▸
          fullHorizonRun_daySnapshot_sBar P hD pt hFeas d h)
      have hS1 : Φ.Sbar ⟨d.val + 1, hd⟩ ⟨0, Nat.zero_lt_of_lt h.isLt⟩ =
          pt.s (hourOfDay ⟨d.val + 1, hd⟩ ⟨0, Nat.zero_lt_of_lt h.isLt⟩) :=
        (MovingHorizonRun.toCogenProfiles_Sbar run ⟨d.val + 1, hd⟩ ▸
          fullHorizonRun_daySnapshot_sBar P hD pt hFeas ⟨d.val +
            1, hd⟩ ⟨0, Nat.zero_lt_of_lt h.isLt⟩)
      have ht : (hourOfDay d h).val + 1 < D * δ := by
        rw [val_hourOfDay]
        have hEq : d.val * δ + h.val + 1 = (d.val + 1) * δ := calc
          d.val * δ + h.val + 1 = d.val * δ + (h.val + 1) := by ring
          _ = d.val * δ + δ := by rw [hhEq]
          _ = (d.val + 1) * δ := by ring
        rw [hEq]
        exact (Nat.mul_lt_mul_right hδ).mpr hd
      rw [hS0, hS1, ← hourOfDay_succ_midnight d h hhEq hd ht]
      exact hFeas.storage_step (hourOfDay d h) ht
  · change ∑ k, q.sbar d k *
        ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ Φ.Sbar k) h +
      ∑ k, q.sbar d k * Φ.SbarOut k h ≤
      (P.thermalEff .chp / P.powerEff .chp) * ∑ i, ∑ k, ∑ l, q.pbar .chp i d k l * Φ.Pbar .chp k l h
    have hLHS :
        ∑ k, q.sbar d k *
            ((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
              Φ.Sbar k) h +
          ∑ k, q.sbar d k * Φ.SbarOut k h =
        (((shiftSuperDiag δ - (1 - P.heatLoss) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ
            Φ.Sbar d) h + (cornerLastFirst δ *ᵥ (0 : Fin δ → ℝ)) h) +
          pt.sOut (hourOfDay d h) := by
      have hZ : (cornerLastFirst δ *ᵥ (0 : Fin δ → ℝ)) h = 0 := by simp
      rw [hZ, add_zero]
      congr 1
      · dsimp only [q, fullHorizonCoarsePoint]; rw [sum_ite_eq_mul]
      · exact hsOutSum d h
    rw [hLHS, storageCoupling_intra P.heatLoss (Φ.Sbar d) 0 h hh]
    simp only [hpSum, ← FullPoint.pTotal_apply]
    have hS0 : Φ.Sbar d h = pt.s (hourOfDay d h) :=
      (MovingHorizonRun.toCogenProfiles_Sbar run d ▸
        fullHorizonRun_daySnapshot_sBar P hD pt hFeas d h)
    have hS1 : Φ.Sbar d ⟨h.val + 1, hh⟩ = pt.s (hourOfDay d ⟨h.val + 1, hh⟩) :=
      (MovingHorizonRun.toCogenProfiles_Sbar run d ▸
        fullHorizonRun_daySnapshot_sBar P hD pt hFeas d ⟨h.val + 1, hh⟩)
    have ht : (hourOfDay d h).val + 1 < D * δ := calc
      d.val * δ + h.val + 1 < d.val * δ + δ := by omega
      _ = (d.val + 1) * δ := by ring
      _ ≤ D * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt d.isLt)
    rw [hS0, hS1, ← hourOfDay_succ_intra d h hh ht]
    exact hFeas.storage_step (hourOfDay d h) ht
  · have hT : 0 < D * δ := Nat.mul_pos hD' hδ
    change ∑ k, q.sbar ⟨0, hD'⟩ k * Φ.Sbar k ⟨0, hδ⟩ =
      ∑ k, q.sbar ⟨D - 1, Nat.sub_lt hD' Nat.one_pos⟩ k *
        Φ.Sbar k ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
    rw [hsSum, hsSum, ← hourOfDay_zero_zero hD' hδ hT, ← hourOfDay_last_last hD' hδ hT]
    exact hFeas.heat_boundary hT
  · change ∑ k, q.sbar d k * Φ.Sbar k h ≤ P.thermalCap .stor * (q.y .stor : ℝ)
    rw [hsSum]
    exact (hFeas.s_bounds (hourOfDay d h)).2
  · change ∑ k, q.qbar d k * Φ.Qbar k h ≤ P.thermalCap .boil * (q.y .boil : ℝ)
    rw [hqSum]
    exact hFeas.q_le_cap (hourOfDay d h)
  · dsimp only [fullHorizonCoarsePoint]; split_ifs <;> norm_num
  · dsimp only [fullHorizonCoarsePoint]; split_ifs <;> norm_num
  · dsimp only [fullHorizonCoarsePoint]; split_ifs <;> norm_num
  · dsimp only [fullHorizonCoarsePoint]; split_ifs <;> norm_num
  · simp
  · simp
  · simp
  · simp

/-- Semi-coarse feasibility of `fullHorizonCoarsePoint P pt` over
`(fullHorizonRun P hD pt hFeas).toCogenProfiles` with monthly day sets
`fun m ↦ Finset.image dayOfHour (P.monthHours m)`, whenever each `P.monthHours m` consists of whole
days (`∀ m d h h', hourOfDay d h ∈ P.monthHours m → hourOfDay d h' ∈ P.monthHours m`). -/
theorem isSemiCoarseCogenFeasible_fullHorizonRun {D δ M : ℕ}
    (P : FullParams (D * δ) M) (hD : 0 < D) (pt : FullPoint (D * δ) M P.unitCount)
    (hFeas : P.IsFeasible pt)
    (hMonth : ∀ m d h h', hourOfDay d h ∈ P.monthHours m → hourOfDay d h' ∈ P.monthHours m) :
    IsSemiCoarseCogenFeasible P (fun m ↦ Finset.image dayOfHour (P.monthHours m))
      (fullHorizonRun P hD pt hFeas).toCogenProfiles (fullHorizonCoarsePoint P pt) := by
  refine isSemiCoarseCogenFeasible_fullHorizonRun_of_dayHours P hD pt hFeas _ fun m d h hd ↦ ?_
  rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
  exact hMonth m (dayOfHour t) (intraHour t) h
    (by simpa only [hourOfDay_dayOfHour_intraHour] using ht)

/-- Lifting `fullHorizonCoarsePoint P pt` through `(fullHorizonRun P hD pt hFeas).toCogenProfiles`
recovers `P.tightenSwitch pt` identically. -/
theorem liftFullPoint_fullHorizonRun_eq_tightenSwitch {D δ M : ℕ}
    (P : FullParams (D * δ) M) (hD : 0 < D) (pt : FullPoint (D * δ) M P.unitCount)
    (hFeas : P.IsFeasible pt) :
    liftFullPoint (fullHorizonRun P hD pt hFeas).toCogenProfiles (fullHorizonCoarsePoint P pt) =
      P.tightenSwitch pt := by
  let run := fullHorizonRun P hD pt hFeas
  have hxEq : ∀ j i t,
      (liftFullPoint run.toCogenProfiles (fullHorizonCoarsePoint P pt)).x j i t = pt.x j i t := by
    intro j i t
    rw [liftFullPoint_x]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul]
    have hSnap := congrFun
      (run.toCogenProfiles_Xbar_unitProfileIdx (dayOfHour t) j i) (intraHour t)
    rw [hSnap, fullHorizonRun_daySnapshot_xBar, hourOfDay_dayOfHour_intraHour]
  ext j i t
  · rfl
  · rw [liftFullPoint_b]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Bbar, fullHorizonRun_daySnapshot_bBar,
      hourOfDay_dayOfHour_intraHour, FullParams.tightenSwitch_b]
  · rw [liftFullPoint_bIO]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_BbarIO,
      fullHorizonRun_daySnapshot_bBarIO, hourOfDay_dayOfHour_intraHour,
      FullParams.tightenSwitch_bIO]
  · rw [liftFullPoint_s]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Sbar, fullHorizonRun_daySnapshot_sBar,
      hourOfDay_dayOfHour_intraHour, FullParams.tightenSwitch_s]
  · rw [liftFullPoint_sOut]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_SbarOut,
      fullHorizonRun_daySnapshot_sBarOut, hourOfDay_dayOfHour_intraHour,
      FullParams.tightenSwitch_sOut]
  · rw [liftFullPoint_pUnit]
    dsimp only [fullHorizonCoarsePoint]
    simp only [Fin.sum_univ_one, sum_ite_eq_mul]
    have hSnap := congrFun
      (run.toCogenProfiles_Pbar_unitProfileIdx (dayOfHour t) j i 0) (intraHour t)
    rw [hSnap, fullHorizonRun_daySnapshot_pBar, hourOfDay_dayOfHour_intraHour,
      FullParams.tightenSwitch_pUnit]
  · rw [liftFullPoint_q]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Qbar, fullHorizonRun_daySnapshot_qBar,
      hourOfDay_dayOfHour_intraHour, FullParams.tightenSwitch_q]
  · rw [liftFullPoint_u]
    dsimp only [fullHorizonCoarsePoint]
    rw [sum_ite_eq_mul, MovingHorizonRun.toCogenProfiles_Ubar, fullHorizonRun_daySnapshot_uBar,
      hourOfDay_dayOfHour_intraHour, FullParams.tightenSwitch_u]
  · rfl
  · exact hxEq j i t
  · rw [liftFullPoint_w, FullParams.tightenSwitch_w]
    split_ifs with ht
    · rw [hxEq j i ⟨t.val + 1, ht⟩, hxEq j i t]
    · rfl

/-- Full-horizon (`wWin = D`) coarsened objective upper bound: the semi-coarse/coarse objective at
`fullHorizonCoarsePoint P pt` over `(fullHorizonRun P hD pt hFeas).toCogenProfiles` is at most
`P.obj pt`. -/
theorem cogenCoarseObj_fullHorizonRun_le {D δ M : ℕ} (P : FullParams (D * δ) M)
    (hD : 0 < D) (pt : FullPoint (D * δ) M P.unitCount) (hFeas : P.IsFeasible pt)
    (hH : 0 ≤ P.lifetimeHours) (hY : 0 ≤ P.discountFactor) (hW : ∀ j, 0 ≤ P.switchCost j) :
    cogenCoarseObj P (fullHorizonRun P hD pt hFeas).toCogenProfiles
        (fullHorizonCoarsePoint P pt) ≤
      P.obj pt := by
  have hxBin : ∀ j i d k, IsBinary ((fullHorizonCoarsePoint P pt).xbar j i d k) := by
    intro j i d k
    rw [fullHorizonCoarsePoint_xbar]
    split_ifs; exacts [isBinary_one, isBinary_zero]
  have hxSum : ∀ j i d, ∑ k, (fullHorizonCoarsePoint P pt).xbar j i d k ≤ 1 := by
    intro j i d
    simp
  calc cogenCoarseObj P (fullHorizonRun P hD pt hFeas).toCogenProfiles
        (fullHorizonCoarsePoint P pt)
    _ ≤ P.obj (liftFullPoint (fullHorizonRun P hD pt hFeas).toCogenProfiles
          (fullHorizonCoarsePoint P pt)) :=
        cogenCoarseObj_le_obj_liftFullPoint P _ _ hH hY hW hxBin hxSum
    _ = P.obj (P.tightenSwitch pt) := by
        rw [liftFullPoint_fullHorizonRun_eq_tightenSwitch]
    _ ≤ P.obj pt := P.obj_tightenSwitch_le hFeas hH hY hW

end FullHorizonExactness

/-! ### 4. Cogeneration feasible sets, coarse lower bound, and relative gap -/

section FeasibleSetsAndGap

variable {D δ M Ko Kp Ku Kq Kb Ks : ℕ}

/-- Feasible set of the repaired semi-coarse cogeneration MILP. -/
def semiCoarseCogenFeasibleSet (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    Set (CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :=
  {pt | IsSemiCoarseCogenFeasible P monthDays Φ pt}

lemma semiCoarseCogenFeasibleSet_def (P : FullParams (D * δ) M)
    (monthDays : Fin M → Finset (Fin D)) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    semiCoarseCogenFeasibleSet P monthDays Φ =
      {pt | IsSemiCoarseCogenFeasible P monthDays Φ pt} := rfl

@[simp, grind =]
lemma mem_semiCoarseCogenFeasibleSet_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    pt ∈ semiCoarseCogenFeasibleSet P monthDays Φ ↔
      IsSemiCoarseCogenFeasible P monthDays Φ pt := Iff.rfl

/-- Feasible set of the repaired coarse cogeneration MILP. -/
def coarseCogenFeasibleSet (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    Set (CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :=
  {pt | IsCoarseCogenFeasible P monthDays Φ pt}

lemma coarseCogenFeasibleSet_def (P : FullParams (D * δ) M)
    (monthDays : Fin M → Finset (Fin D)) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    coarseCogenFeasibleSet P monthDays Φ =
      {pt | IsCoarseCogenFeasible P monthDays Φ pt} := rfl

@[simp, grind =]
lemma mem_coarseCogenFeasibleSet_iff {P : FullParams (D * δ) M}
    {monthDays : Fin M → Finset (Fin D)} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks} :
    pt ∈ coarseCogenFeasibleSet P monthDays Φ ↔
      IsCoarseCogenFeasible P monthDays Φ pt := Iff.rfl

/-- The feasible set of the semi-coarse cogeneration MILP is contained in the feasible set of the
coarse cogeneration MILP. -/
theorem semiCoarseCogenFeasibleSet_subset_coarseCogenFeasibleSet
    (P : FullParams (D * δ) M) (monthDays : Fin M → Finset (Fin D))
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    semiCoarseCogenFeasibleSet P monthDays Φ ⊆ coarseCogenFeasibleSet P monthDays Φ :=
  fun _ h ↦ mem_coarseCogenFeasibleSet_iff.mpr
    (isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible
      (mem_semiCoarseCogenFeasibleSet_iff.mp h))

/-- Any minimizer `ptCoarse` of `cogenCoarseObj P Φ` over `coarseCogenFeasibleSet P monthDays Φ`
provides a lower bound on `cogenCoarseObj P Φ pt` for every coarse-feasible point `pt`. -/
theorem cogenCoarseObj_le_of_isCoarseCogenFeasible
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {ptCoarse pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hMin : IsMinOn (cogenCoarseObj P Φ) (coarseCogenFeasibleSet P monthDays Φ) ptCoarse)
    (hCoarse : IsCoarseCogenFeasible P monthDays Φ pt) :
    cogenCoarseObj P Φ ptCoarse ≤ cogenCoarseObj P Φ pt :=
  isMinOn_iff.mp hMin pt (mem_coarseCogenFeasibleSet_iff.mpr hCoarse)

/-- Any minimizer `ptCoarse` of `cogenCoarseObj P Φ` over `coarseCogenFeasibleSet P monthDays Φ`
provides a lower bound on `cogenCoarseObj P Φ ptSemi` for every semi-coarse-feasible point
`ptSemi`. -/
theorem cogenCoarseObj_le_of_isSemiCoarseCogenFeasible
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {ptCoarse ptSemi : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hMin : IsMinOn (cogenCoarseObj P Φ) (coarseCogenFeasibleSet P monthDays Φ) ptCoarse)
    (hSemi : IsSemiCoarseCogenFeasible P monthDays Φ ptSemi) :
    cogenCoarseObj P Φ ptCoarse ≤ cogenCoarseObj P Φ ptSemi :=
  cogenCoarseObj_le_of_isCoarseCogenFeasible hMin
    (isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible hSemi)

/-- Relative objective gap `(4.21)` (`\label{eq.gap}`) between semi-coarse and coarse cogeneration
solutions: when `ptSemi ∈ semiCoarseCogenFeasibleSet P monthDays Φ`, `ptCoarse` minimizes
`cogenCoarseObj P Φ` over `coarseCogenFeasibleSet P monthDays Φ`, and
`0 < cogenCoarseObj P Φ ptSemi`, the relative objective gap is nonnegative. -/
theorem cogenRelativeGap_nonneg
    {P : FullParams (D * δ) M} {monthDays : Fin M → Finset (Fin D)}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {ptSemi ptCoarse : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks}
    (hSemi : ptSemi ∈ semiCoarseCogenFeasibleSet P monthDays Φ)
    (hMinCoarse : IsMinOn (cogenCoarseObj P Φ) (coarseCogenFeasibleSet P monthDays Φ) ptCoarse)
    (hPos : 0 < cogenCoarseObj P Φ ptSemi) :
    0 ≤ TwoLevelMILP.coarseRelativeGap
      (cogenCoarseObj P Φ ptSemi) (cogenCoarseObj P Φ ptCoarse) := by
  rw [TwoLevelMILP.coarseRelativeGap_eq_relativeOptimalityGap]
  exact relativeOptimalityGap_nonneg hPos
    (cogenCoarseObj_le_of_isSemiCoarseCogenFeasible hMinCoarse
      (mem_semiCoarseCogenFeasibleSet_iff.mp hSemi))

end FeasibleSetsAndGap

/-! ### 5. Moving-horizon profile selection completeness (`cogen.tex`, lines 103–105) -/

section ProfileSelectionCompleteness

/-- Every candidate production profile `p` in a pool `pool` extracted from snapshots of a
`MovingHorizonRun` matching a fixed on/off profile `xBar` satisfies the unit generation bounds
`P.minPower j * xBar h ≤ p h ≤ P.maxPower j * xBar h`, directly enabling
`exists_minMax_totalProd_envelope`. -/
theorem movingHorizonRun_prodPool_bounds {D δ M wWin : ℕ} {P : FullParams (D * δ) M}
    (run : MovingHorizonRun P wWin) (j : GenTech) (xBar : Fin δ → ℝ)
    (pool : Finset (Fin δ → ℝ))
    (hPool : ∀ p ∈ pool, ∃ (d : Fin D) (i : Fin (P.unitCount j.toTech)),
      (run.daySnapshot d).xBar j i = xBar ∧ (run.daySnapshot d).pBar j i = p) :
    ∀ p ∈ pool, ∀ h, P.minPower j * xBar h ≤ p h ∧ p h ≤ P.maxPower j * xBar h := by
  intro p hp h
  rcases hPool p hp with ⟨d, i, rfl, rfl⟩
  have hBnd := extractPbar_bounds (run.sol_feasible (scheduleWindow wWin d)) j i
    (run.scheduleLocalDay d) h
  rw [FullParams.movingHorizonWindow_minPower, FullParams.movingHorizonWindow_maxPower] at hBnd
  exact hBnd

/-- Existence of a most frequent binary daily on/off profile snapshot across all `D` days of a
`MovingHorizonRun`. -/
theorem exists_mostFrequent_onOff_snapshot {D δ M wWin : ℕ} {P : FullParams (D * δ) M}
    (run : MovingHorizonRun P wWin) (j : GenTech) (i : Fin (P.unitCount j.toTech)) :
    ∃ dStar : Fin D,
      IsBinaryVec ((run.daySnapshot dStar).xBar j i) ∧
      ∀ d' : Fin D,
        (@Finset.filter (Fin D) (fun d : Fin D ↦
          (run.daySnapshot d).xBar j i = (run.daySnapshot d').xBar j i)
          (Classical.decPred _) Finset.univ).card ≤
        (@Finset.filter (Fin D) (fun d : Fin D ↦
          (run.daySnapshot d).xBar j i = (run.daySnapshot dStar).xBar j i)
          (Classical.decPred _) Finset.univ).card := by
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_trans run.one_le_wWin run.wWin_le)
  have hUniv : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  obtain ⟨dStar, _, hdMax⟩ := Finset.exists_max_image Finset.univ
    (fun d' : Fin D ↦ (@Finset.filter (Fin D) (fun d : Fin D ↦
      (run.daySnapshot d).xBar j i = (run.daySnapshot d').xBar j i)
      (Classical.decPred _) Finset.univ).card) hUniv
  refine ⟨dStar, ?_, fun d' ↦ hdMax d' (Finset.mem_univ d')⟩
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_xBar]
  exact isBinaryVec_extractXbar (run.sol_feasible (scheduleWindow wWin dStar)) j i
    (run.scheduleLocalDay dStar)

/-- Existence of a most frequent binary daily on/off profile snapshot across all `(day, unit)` pairs
of generation technology `j` in a `MovingHorizonRun`. -/
theorem exists_mostFrequent_onOff_unitSnapshot {D δ M wWin : ℕ} {P : FullParams (D * δ) M}
    (run : MovingHorizonRun P wWin) (j : GenTech) (hUnit : 0 < P.unitCount j.toTech) :
    ∃ (dStar : Fin D) (iStar : Fin (P.unitCount j.toTech)),
      IsBinaryVec ((run.daySnapshot dStar).xBar j iStar) ∧
      ∀ (d' : Fin D) (i' : Fin (P.unitCount j.toTech)),
        (@Finset.filter (Fin D × Fin (P.unitCount j.toTech))
          (fun di ↦ (run.daySnapshot di.1).xBar j di.2 = (run.daySnapshot d').xBar j i')
          (Classical.decPred _) Finset.univ).card ≤
        (@Finset.filter (Fin D × Fin (P.unitCount j.toTech))
          (fun di ↦ (run.daySnapshot di.1).xBar j di.2 = (run.daySnapshot dStar).xBar j iStar)
          (Classical.decPred _) Finset.univ).card := by
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_trans run.one_le_wWin run.wWin_le)
  have hUniv : (Finset.univ : Finset (Fin D × Fin (P.unitCount j.toTech))).Nonempty :=
    ⟨(⟨0, hD⟩, ⟨0, hUnit⟩), Finset.mem_univ _⟩
  obtain ⟨⟨dStar, iStar⟩, _, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun di' : Fin D × Fin (P.unitCount j.toTech) ↦
      (@Finset.filter (Fin D × Fin (P.unitCount j.toTech))
        (fun di ↦ (run.daySnapshot di.1).xBar j di.2 = (run.daySnapshot di'.1).xBar j di'.2)
        (Classical.decPred _) Finset.univ).card) hUniv
  refine ⟨dStar, iStar, ?_, fun d' i' ↦ hMax (d', i') (Finset.mem_univ (d', i'))⟩
  rw [MovingHorizonRun.daySnapshot_def, extractSnapshot_xBar]
  exact isBinaryVec_extractXbar (run.sol_feasible (scheduleWindow wWin dStar)) j iStar
    (run.scheduleLocalDay dStar)

/-- Nearest-centroid cluster assignment for `k`-means profile clustering (`0 < k`): for any `k`
cluster centroids `c : Fin k → (Fin δ → ℝ)` and daily profile `p : Fin δ → ℝ`, there exists a
cluster index `mStar : Fin k` minimizing `profileLeastSquaresDist p (c m)`. -/
theorem exists_nearestCentroid_cluster {δ k : ℕ} (hk : 0 < k)
    (c : Fin k → (Fin δ → ℝ)) (p : Fin δ → ℝ) :
    ∃ mStar : Fin k, ∀ m : Fin k,
      profileLeastSquaresDist p (c mStar) ≤ profileLeastSquaresDist p (c m) := by
  have hUniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨mStar, _, hmMin⟩ := Finset.exists_min_image Finset.univ
    (fun m : Fin k ↦ profileLeastSquaresDist p (c m)) hUniv
  exact ⟨mStar, fun m ↦ hmMin m (Finset.mem_univ m)⟩

end ProfileSelectionCompleteness

/-! ### 6. Non-degenerate optimal switching witness for `FullParams.isBinary_w_of_isMinOn` -/

section OptimalSwitchWitness

private noncomputable def switchWitnessParams : FullParams 2 1 where
  unitCount _ := 1
  capCost j := match j with | .chp => 1 | .boil => 1 | _ => 10000
  lifetimeHours := 2; discountFactor := 1 / 2; omCost _ := 100
  elecPrice t := if t.val = 0 then 1000 else 1; gasPrice _ := 1; peakPrice _ := 1
  monthEndHour _ := 1; monthHours _ := Finset.univ; switchCost _ := 1
  thermalCap _ := 10; battCap := 10; powerDemand t := if t.val = 0 then 2 else 1
  heatDemand _ := 1; minPower _ := 2; maxPower _ := 4; powerEff _ := 1 / 2
  thermalEff _ := 1 / 2; battLoss := 1 / 2; heatLoss := 1 / 2

private noncomputable def switchWitnessPoint :
    FullPoint 2 1 switchWitnessParams.unitCount where
  y j := match j with | .chp => 1 | .boil => 1 | _ => 0
  b _ := 0; bIO t := if t.val = 0 then 0 else -1; s _ := 0; sOut _ := 0
  pUnit j _ t := if j = .chp ∧ t.val = 0 then 2 else 0
  q _ := 1; u _ := 0; uMax _ := 0
  x j _ t := if j = .chp ∧ t.val = 0 then 1 else 0
  w j _ t := if j = .chp ∧ t.val = 0 then 1 else 0

private lemma switchWitness_unit_zero (j : GenTech)
    (i : Fin (switchWitnessParams.unitCount j.toTech)) :
    i = ⟨0, by cases j <;> decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hi1 : i < 1 := by cases j <;> exact hi
  obtain rfl : i = 0 := by omega
  rfl

private lemma switchWitness_sum_units (j : GenTech)
    (f : Fin (switchWitnessParams.unitCount j.toTech) → ℝ) :
    ∑ i, f i = f ⟨0, by cases j <;> decide⟩ := by
  have hEq : switchWitnessParams.unitCount j.toTech = 1 := by cases j <;> rfl
  rw [← Equiv.sum_comp (finCongr hEq).symm f, Fin.sum_univ_one]
  rfl

private lemma switchWitnessPoint_feasible :
    switchWitnessParams.IsFeasible switchWitnessPoint := by
  rw [FullParams.isFeasible_iff]
  refine ⟨fun j ↦ by cases j <;> simp [switchWitnessParams, switchWitnessPoint],
    fun t ↦ ?_, fun j i t ↦ ?_, ⟨fun j i t ↦ ?_, fun j t ↦ ?_⟩,
    fun j i hi t ↦ ?_, ⟨fun j i t ht ↦ ?_, fun j i t ↦ ?_⟩,
    ⟨fun m ↦ by simp [switchWitnessPoint], fun m t _ ↦ by simp [switchWitnessPoint]⟩,
    fun t ht ↦ ?_, fun hT ↦ rfl,
    fun t ↦ by simp [switchWitnessParams, switchWitnessPoint],
    fun t ↦ by simp [switchWitnessParams, switchWitnessPoint],
    fun t ht ↦ ?_, fun hT ↦ rfl,
    fun t ↦ by simp [switchWitnessParams, switchWitnessPoint],
    fun t ↦ by simp [switchWitnessParams, switchWitnessPoint],
    fun t ↦ ?_⟩
  · rw [sum_genTech, FullPoint.pTotal_def, FullPoint.pTotal_def,
      switchWitness_sum_units, switchWitness_sum_units]
    fin_cases t <;> simp [switchWitnessParams, switchWitnessPoint]
  · have hi := switchWitness_unit_zero j i
    rw [hi]
    cases j <;> fin_cases t <;>
      · simp only [switchWitnessParams, switchWitnessPoint]
        norm_num
  · have hi := switchWitness_unit_zero j i
    rw [hi]
    cases j <;> fin_cases t <;> simp [switchWitnessPoint, isBinary_iff]
  · rw [switchWitness_sum_units]
    cases j <;> fin_cases t <;> simp [switchWitnessPoint]
  · rcases i with ⟨i, _⟩
    have hi1 : i + 1 < 1 := by cases j <;> simp [switchWitnessParams] at hi
    omega
  · have hi := switchWitness_unit_zero j i
    rw [hi]
    obtain rfl : t = 0 := Fin.ext (by omega)
    cases j <;> simp [switchWitnessPoint]
  · have hi := switchWitness_unit_zero j i
    rw [hi]
    cases j <;> fin_cases t <;> simp [switchWitnessPoint]
  · obtain rfl : t = 0 := Fin.ext (by omega)
    simp [switchWitnessParams, switchWitnessPoint]
  · obtain rfl : t = 0 := Fin.ext (by omega)
    rw [FullPoint.pTotal_def, switchWitness_sum_units]
    simp [switchWitnessParams, switchWitnessPoint]
  · refine ⟨by simp [switchWitnessPoint], fun j ↦ ?_,
      by simp [switchWitnessPoint], by simp [switchWitnessPoint],
      by simp [switchWitnessPoint], by simp [switchWitnessPoint]⟩
    rw [FullPoint.pTotal_def, switchWitness_sum_units]
    cases j <;> fin_cases t <;> simp [switchWitnessPoint]

private lemma switchWitnessPoint_obj :
    switchWitnessParams.obj switchWitnessPoint = 413 / 4 := by
  rw [FullParams.obj_apply, sum_tech, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [sum_genTech, FullPoint.pTotal_def, switchWitness_sum_units]
  simp [switchWitnessParams, switchWitnessPoint]
  norm_num

private lemma switchWitnessPoint_isMinOn :
    IsMinOn switchWitnessParams.obj switchWitnessParams.feasibleSet switchWitnessPoint := by
  rw [isMinOn_iff]
  intro q hq
  rw [FullParams.mem_feasibleSet_iff] at hq
  rw [switchWitnessPoint_obj]
  let iChp : Fin (switchWitnessParams.unitCount GenTech.chp.toTech) := ⟨0, by decide⟩
  let iPow : Fin (switchWitnessParams.unitCount GenTech.pow.toTech) := ⟨0, by decide⟩
  have hyInt : ∀ j : Tech, q.y j = 0 ∨ q.y j = 1 := by
    intro j
    have hyb := hq.y_bounds j
    have huc : (switchWitnessParams.unitCount j : ℤ) = 1 := by cases j <;> rfl
    omega
  have hpChp0 : q.pTotal .chp 0 = q.pUnit .chp iChp 0 := switchWitness_sum_units .chp _
  have hpChp1 : q.pTotal .chp 1 = q.pUnit .chp iChp 1 := switchWitness_sum_units .chp _
  have hpPow0 : q.pTotal .pow 0 = q.pUnit .pow iPow 0 := switchWitness_sum_units .pow _
  have hpPow1 : q.pTotal .pow 1 = q.pUnit .pow iPow 1 := switchWitness_sum_units .pow _
  have hwSumChp0 : (∑ i, switchWitnessParams.switchCost .chp * q.w .chp i 0) =
      q.w .chp iChp 0 := by
    rw [switchWitness_sum_units]; simp [switchWitnessParams, iChp]
  have hwSumChp1 : (∑ i, switchWitnessParams.switchCost .chp * q.w .chp i 1) =
      q.w .chp iChp 1 := by
    rw [switchWitness_sum_units]; simp [switchWitnessParams, iChp]
  have hwSumPow0 : (∑ i, switchWitnessParams.switchCost .pow * q.w .pow i 0) =
      q.w .pow iPow 0 := by
    rw [switchWitness_sum_units]; simp [switchWitnessParams, iPow]
  have hwSumPow1 : (∑ i, switchWitnessParams.switchCost .pow * q.w .pow i 1) =
      q.w .pow iPow 1 := by
    rw [switchWitness_sum_units]; simp [switchWitnessParams, iPow]
  have hObjExpand :
      switchWitnessParams.obj q =
        10000 * (q.y .batt : ℝ) + (q.y .boil : ℝ) + (q.y .chp : ℝ) +
          10000 * (q.y .pow : ℝ) + 10000 * (q.y .stor : ℝ) +
          (1 / 2) * q.uMax 0 +
          (1 / 2) * (100 * q.pUnit .chp iChp 0 + q.w .chp iChp 0 +
            100 * q.pUnit .pow iPow 0 + q.w .pow iPow 0 + q.q 0 + 1000 * q.u 0) +
          (1 / 4) * (100 * q.pUnit .chp iChp 1 + q.w .chp iChp 1 +
            100 * q.pUnit .pow iPow 1 + q.w .pow iPow 1 + q.q 1 + q.u 1) := by
    rw [FullParams.obj_apply, sum_tech, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [sum_genTech, hwSumChp0, hwSumChp1, hwSumPow0, hwSumPow1,
      hpChp0, hpChp1, hpPow0, hpPow1]
    simp [switchWitnessParams]
    ring
  have hyNonneg : ∀ j : Tech, (0 : ℝ) ≤ (q.y j : ℝ) := by
    intro j
    exact_mod_cast (hq.y_bounds j).1
  have huMaxNonneg : 0 ≤ q.uMax 0 := hq.uMax_nonneg 0
  have hpNonneg : ∀ j t, 0 ≤ q.pTotal j t := fun j t ↦ (hq.nonneg_vars t).2.1 j
  have hqNonneg : ∀ t, 0 ≤ q.q t := fun t ↦ (hq.nonneg_vars t).2.2.1
  have huNonneg : ∀ t, 0 ≤ q.u t := fun t ↦ (hq.nonneg_vars t).2.2.2.2.2
  have hwNonneg : ∀ j i t, 0 ≤ q.w j i t := fun j i t ↦ (hq.w_mem_Icc j i t).1
  have hpUnitChp0Nonneg : 0 ≤ q.pUnit .chp iChp 0 := hpChp0 ▸ hpNonneg .chp 0
  have hpUnitChp1Nonneg : 0 ≤ q.pUnit .chp iChp 1 := hpChp1 ▸ hpNonneg .chp 1
  have hpUnitPow0Nonneg : 0 ≤ q.pUnit .pow iPow 0 := hpPow0 ▸ hpNonneg .pow 0
  have hpUnitPow1Nonneg : 0 ≤ q.pUnit .pow iPow 1 := hpPow1 ▸ hpNonneg .pow 1
  rcases hyInt .batt with hyBatt | hyBatt
  · rcases hyInt .pow with hyPow | hyPow
    · rcases hyInt .stor with hyStor | hyStor
      · have hb0 : q.b 0 = 0 := by
          have hbB := hq.b_bounds 0
          simp [switchWitnessParams, hyBatt] at hbB
          linarith
        have hb1 : q.b 1 = 0 := by
          have hbB := hq.b_bounds 1
          simp [switchWitnessParams, hyBatt] at hbB
          linarith
        have hbIO0 : q.bIO 0 = 0 := by
          have hStep := hq.battery_step 0 (by decide)
          have h01 : (⟨(0 : Fin 2).val + 1, by decide⟩ : Fin 2) = 1 := rfl
          rw [h01, hb0, hb1] at hStep
          linarith
        have hsOut0 : q.sOut 0 = 0 := by
          have hsB := hq.s_bounds 0
          have hsNonneg := (hq.nonneg_vars 0).2.2.2.2.1
          simp [switchWitnessParams, hyStor] at hsB
          linarith
        have hsOut1 : q.sOut 1 = 0 := by
          have hsB := hq.s_bounds 1
          have hsNonneg := (hq.nonneg_vars 1).2.2.2.2.1
          simp [switchWitnessParams, hyStor] at hsB
          linarith
        have hq0Ge : 1 ≤ q.q 0 := by
          have hdQ := hq.heatDemand_le 0
          simp [switchWitnessParams] at hdQ
          linarith
        have hq1Ge : 1 ≤ q.q 1 := by
          have hdQ := hq.heatDemand_le 1
          simp [switchWitnessParams] at hdQ
          linarith
        have hyBoil : q.y .boil = 1 := by
          rcases hyInt .boil with hyB | hyB
          · have hCap := hq.q_le_cap 0
            simp [switchWitnessParams, hyB] at hCap
            linarith
          · exact hyB
        have hxPow0 : q.x .pow iPow 0 = 0 := by
          have hxSum := hq.sum_x_le .pow 0
          rw [switchWitness_sum_units, GenTech.toTech_pow, hyPow, Int.cast_zero] at hxSum
          exact le_antisymm hxSum (hq.x_isBinary .pow iPow 0).nonneg
        have hpUnitPow0Zero : q.pUnit .pow iPow 0 = 0 := by
          have hpB := hq.pUnit_bounds .pow iPow 0
          rw [hxPow0, mul_zero] at hpB
          linarith
        rcases hq.x_isBinary .chp iChp 0 with hxChp0 | hxChp0
        · have hpUnitChp0Zero : q.pUnit .chp iChp 0 = 0 := by
            have hpB := hq.pUnit_bounds .chp iChp 0
            rw [hxChp0, mul_zero] at hpB
            linarith
          have hu0Ge : 2 ≤ q.u 0 := by
            have hdP := hq.powerDemand_le 0
            rw [sum_genTech, hpChp0, hpPow0] at hdP
            simp only [switchWitnessParams, Fin.val_zero, ↓reduceIte] at hdP
            linarith
          rw [hObjExpand]
          linarith [hyNonneg .batt, hyNonneg .boil, hyNonneg .chp, hyNonneg .pow,
            hyNonneg .stor, hwNonneg .chp iChp 0, hwNonneg .chp iChp 1,
            hwNonneg .pow iPow 0, hwNonneg .pow iPow 1, hqNonneg 0, hqNonneg 1, huNonneg 1]
        · have hyChp : q.y .chp = 1 := by
            rcases hyInt .chp with hyC | hyC
            · have hxSum := hq.sum_x_le .chp 0
              rw [switchWitness_sum_units] at hxSum
              have h01 : (⟨0, by cases GenTech.chp <;> decide⟩ :
                  Fin (switchWitnessParams.unitCount GenTech.chp.toTech)) = iChp := rfl
              rw [h01, hxChp0, GenTech.toTech_chp, hyC, Int.cast_zero] at hxSum
              linarith
            · exact hyC
          have hpUnitChp0Ge : 2 ≤ q.pUnit .chp iChp 0 := by
            have hpB := (hq.pUnit_bounds .chp iChp 0).1
            rw [hxChp0, mul_one] at hpB
            exact hpB
          rcases hq.x_isBinary .chp iChp 1 with hxChp1 | hxChp1
          · have hwChp0Ge : 1 ≤ q.w .chp iChp 0 := by
              have hSw := (hq.switching_sub .chp iChp 0 (by decide)).2
              have h01 : (⟨(0 : Fin 2).val + 1, by decide⟩ : Fin 2) = 1 := rfl
              rw [h01, hxChp0, hxChp1, sub_zero] at hSw
              exact hSw
            rw [hObjExpand, hyBatt, hyBoil, hyChp, hyPow, hyStor]
            norm_num
            linarith [hwNonneg .chp iChp 1, hwNonneg .pow iPow 0, hwNonneg .pow iPow 1,
              huNonneg 0, huNonneg 1]
          · have hpUnitChp1Ge : 2 ≤ q.pUnit .chp iChp 1 := by
              have hpB := (hq.pUnit_bounds .chp iChp 1).1
              rw [hxChp1, mul_one] at hpB
              exact hpB
            rw [hObjExpand, hyBatt, hyBoil, hyChp, hyPow, hyStor]
            norm_num
            linarith [hwNonneg .chp iChp 0, hwNonneg .chp iChp 1, hwNonneg .pow iPow 0,
              hwNonneg .pow iPow 1, huNonneg 0, huNonneg 1]
      · rw [hObjExpand, hyStor]
        norm_num
        linarith [hyNonneg .batt, hyNonneg .boil, hyNonneg .chp, hyNonneg .pow,
          hwNonneg .chp iChp 0, hwNonneg .chp iChp 1, hwNonneg .pow iPow 0,
          hwNonneg .pow iPow 1, hqNonneg 0, hqNonneg 1, huNonneg 0, huNonneg 1]
    · rw [hObjExpand, hyPow]
      norm_num
      linarith [hyNonneg .batt, hyNonneg .boil, hyNonneg .chp, hyNonneg .stor,
        hwNonneg .chp iChp 0, hwNonneg .chp iChp 1, hwNonneg .pow iPow 0,
        hwNonneg .pow iPow 1, hqNonneg 0, hqNonneg 1, huNonneg 0, huNonneg 1]
  · rw [hObjExpand, hyBatt]
    norm_num
    linarith [hyNonneg .boil, hyNonneg .chp, hyNonneg .pow, hyNonneg .stor,
      hwNonneg .chp iChp 0, hwNonneg .chp iChp 1, hwNonneg .pow iPow 0,
      hwNonneg .pow iPow 1, hqNonneg 0, hqNonneg 1, huNonneg 0, huNonneg 1]

/-- Non-degenerate optimal switching witness for `FullParams.isBinary_w_of_isMinOn`: there exist
a non-degenerate `2`-hour cogeneration parameter instance `P` (with positive unit counts, costs,
capacities, efficiencies, demands, prices, and discount/loss rates in `(0, 1)`) and a feasible
minimizer `pt` (`IsMinOn P.obj P.feasibleSet pt`) having strictly active unit switching `w = 1`. -/
theorem exists_nondegenerate_isMinOn_switch_witness :
    ∃ (P : FullParams 2 1) (pt : FullPoint 2 1 P.unitCount),
      (∀ j, 1 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
      0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧
      0 < P.battCap ∧ 0 < P.battLoss ∧ P.battLoss < 1 ∧
      0 < P.heatLoss ∧ P.heatLoss < 1 ∧
      (∀ j, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
        P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
      (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧
        0 < P.heatDemand t) ∧
      (∀ m, 0 < P.peakPrice m) ∧
      P.IsFeasible pt ∧ IsMinOn P.obj P.feasibleSet pt ∧
      ∀ h0 : 0 < P.unitCount .chp, pt.w .chp ⟨0, h0⟩ 0 = 1 := by
  refine ⟨switchWitnessParams, switchWitnessPoint, ?_⟩
  refine ⟨fun j ↦ by cases j <;> norm_num [switchWitnessParams],
    by norm_num [switchWitnessParams], by norm_num [switchWitnessParams],
    by norm_num [switchWitnessParams], by norm_num [switchWitnessParams],
    by norm_num [switchWitnessParams], by norm_num [switchWitnessParams],
    by norm_num [switchWitnessParams], by norm_num [switchWitnessParams],
    fun j ↦ by cases j <;> norm_num [switchWitnessParams],
    fun t ↦ by fin_cases t <;> norm_num [switchWitnessParams],
    fun m ↦ by norm_num [switchWitnessParams],
    switchWitnessPoint_feasible, switchWitnessPoint_isMinOn, fun _ ↦ by
      simp [switchWitnessPoint]⟩

end OptimalSwitchWitness

/-! ### 7. Non-degenerate witness for `cogenRelativeGap_nonneg` -/

section RelativeGapWitness

private noncomputable def gapWitnessParams : FullParams (2 * 2) 1 where
  unitCount _ := 1; capCost _ := 1; lifetimeHours := 4; discountFactor := 1 / 2
  omCost _ := 1; elecPrice _ := 1; gasPrice _ := 1; peakPrice _ := 1; monthEndHour _ := 1
  monthHours _ := Finset.univ; switchCost _ := 1; thermalCap _ := 4; battCap := 4
  powerDemand t := if t.val % 2 = 0 then 3 else 1; heatDemand _ := 1; minPower _ := 1
  maxPower _ := 4; powerEff _ := 1 / 2; thermalEff _ := 1 / 2; battLoss := 1 / 2; heatLoss := 1 / 2

private noncomputable def gapWitnessProfiles : CogenProfiles 2 1 1 1 1 1 1 where
  Xbar _ _ _ := 0; Pbar _ _ _ _ := 0; Ubar _ _ := 4; Qbar _ _ := 2
  Bbar _ _ := 0; BbarIO _ _ := 0; Sbar _ _ := 0; SbarOut _ _ := 0

private noncomputable def gapWitnessPoint (uPeak uWeight : ℝ) :
    CogenCoarsePoint 2 1 gapWitnessParams.unitCount 1 1 1 1 1 1 where
  y j := match j with | .boil => 1 | _ => 0; uMax _ := uPeak
  xbar _ _ _ _ := 0; pbar _ _ _ _ _ := 0; ubar _ _ := uWeight
  bbar _ _ := 0; sbar _ _ := 0; qbar _ _ := 1 / 2

private lemma gapWitness_unit_absurd (j : GenTech)
    (i : Fin (gapWitnessParams.unitCount j.toTech))
    (hi : i.val + 1 < gapWitnessParams.unitCount j.toTech) : False := by
  have hlt : i.val + 1 < 1 := by cases j <;> simp [gapWitnessParams] at hi ⊢
  omega

private lemma gapWitnessSemiPoint_mem : gapWitnessPoint 3 (3 / 4) ∈
    semiCoarseCogenFeasibleSet gapWitnessParams (fun _ ↦ Finset.univ) gapWitnessProfiles := by
  rw [mem_semiCoarseCogenFeasibleSet_iff, isSemiCoarseCogenFeasible_iff]
  refine ⟨fun j ↦ by cases j <;> norm_num [gapWitnessParams, gapWitnessPoint], fun d h ↦ ?_,
    ⟨fun _ _ _ _ ↦ isBinary_zero, fun _ _ _ ↦ by simp [gapWitnessPoint]⟩,
    fun j _ _ ↦ by cases j <;> simp [gapWitnessPoint],
    fun j i hi _ _ ↦ (gapWitness_unit_absurd j i hi).elim,
    ⟨fun _ _ _ _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ _ _ ↦ by simp [gapWitnessPoint],
      fun _ _ _ ↦ by norm_num [gapWitnessPoint]⟩,
    ⟨fun _ ↦ by norm_num [gapWitnessPoint],
      fun _ _ _ _ ↦ by norm_num [gapWitnessProfiles, gapWitnessPoint]⟩,
    fun _ _ _ ↦ by simp [gapWitnessProfiles, gapWitnessPoint],
    fun _ _ ↦ rfl, fun _ _ ↦ by simp [gapWitnessPoint],
    fun _ _ ↦ by norm_num [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint],
    ⟨fun _ _ _ ↦ by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, gapWitnessPoint],
      fun _ _ _ ↦ by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, gapWitnessPoint]⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ by simp [gapWitnessPoint],
    fun _ _ ↦ by norm_num [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint],
    ⟨fun _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ ↦ by norm_num [gapWitnessPoint],
      fun _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ ↦ by norm_num [gapWitnessPoint]⟩,
    ⟨fun _ ↦ by norm_num [gapWitnessPoint], fun _ ↦ by norm_num [gapWitnessPoint],
      fun _ ↦ by norm_num [gapWitnessPoint], fun _ ↦ by norm_num [gapWitnessPoint]⟩⟩
  fin_cases d <;> fin_cases h <;> simp [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint]

private lemma gapWitnessPoint_obj (uPeak uWeight : ℝ) :
    cogenCoarseObj gapWitnessParams gapWitnessProfiles (gapWitnessPoint uPeak uWeight) =
      1 + (1 / 2) * uPeak + (15 / 16) * (1 + 4 * uWeight) := by
  rw [cogenCoarseObj_apply, sum_tech]
  simp [Fin.sum_univ_two, gapWitnessParams, gapWitnessProfiles, gapWitnessPoint]; norm_num; ring

private lemma gapWitnessCoarsePoint_isMinOn :
    IsMinOn (cogenCoarseObj gapWitnessParams gapWitnessProfiles)
      (coarseCogenFeasibleSet gapWitnessParams (fun _ ↦ Finset.univ) gapWitnessProfiles)
      (gapWitnessPoint 2 (1 / 2)) := by
  rw [isMinOn_iff]; intro q hq
  rw [mem_coarseCogenFeasibleSet_iff, isCoarseCogenFeasible_iff] at hq
  rcases hq with ⟨hy, hDemP, _, _, _, _, huMax, _, _, _, hDemQ, _, _, _, hqCap, _, _⟩
  have hqGe : ∀ d, 1 / 2 ≤ q.qbar d 0 := fun d ↦ by
    have h := hDemQ d; simp [gapWitnessParams, gapWitnessProfiles] at h; norm_num at h; linarith
  have hyBoil : (1 : ℝ) ≤ (q.y .boil : ℝ) := by
    have h := hqCap 0; simp [gapWitnessParams, gapWitnessProfiles] at h; norm_num at h
    have hyPos : (0 : ℝ) < (q.y .boil : ℝ) := by linarith [hqGe 0]
    have hyInt : (0 : ℤ) < q.y .boil := Int.cast_pos.mp hyPos
    exact_mod_cast (by omega : (1 : ℤ) ≤ q.y .boil)
  have huGe : ∀ d : Fin 2, 1 / 2 ≤ q.ubar d 0 := fun d ↦ by
    have h := hDemP d; simp [gapWitnessParams, gapWitnessProfiles] at h; norm_num at h
    fin_cases d <;> dsimp at h ⊢ <;> linarith
  have huMaxGe : 2 ≤ q.uMax 0 := by
    have h := huMax.2 0 0 (Finset.mem_univ 0)
    simp [gapWitnessProfiles] at h; norm_num at h; linarith [huGe 0]
  have hyN : ∀ j : Tech, (0 : ℝ) ≤ (q.y j : ℝ) := fun j ↦ by exact_mod_cast (hy j).1
  rw [gapWitnessPoint_obj, cogenCoarseObj_apply, sum_tech]
  simp [Fin.sum_univ_two, gapWitnessParams, gapWitnessProfiles]; norm_num
  linarith [hqGe 0, hqGe 1, huGe 0, huGe 1, hyN .batt, hyN .chp, hyN .pow, hyN .stor]

/-- Non-degenerate witness instantiating `cogenRelativeGap_nonneg` on a `D = 2`-day,
`δ = 2`-hour/day, `M = 1`-month instance with positive costs, capacities, efficiencies, demands,
and discount/loss rates in `(0, 1)`, yielding a strictly positive relative gap `23 / 100`. -/
theorem exists_nondegenerate_cogenRelativeGap_witness :
    ∃ (P : FullParams (2 * 2) 1) (monthDays : Fin 1 → Finset (Fin 2))
      (Φ : CogenProfiles 2 1 1 1 1 1 1)
      (ptSemi ptCoarse : CogenCoarsePoint 2 1 P.unitCount 1 1 1 1 1 1),
      (∀ j, 1 ≤ P.unitCount j ∧ 0 < P.capCost j ∧ 0 < P.thermalCap j) ∧
      0 < P.lifetimeHours ∧ 0 < P.discountFactor ∧ P.discountFactor < 1 ∧
      0 < P.battCap ∧ 0 < P.battLoss ∧ P.battLoss < 1 ∧ 0 < P.heatLoss ∧ P.heatLoss < 1 ∧
      (∀ j, 0 < P.omCost j ∧ 0 < P.switchCost j ∧ 0 < P.minPower j ∧
        P.minPower j < P.maxPower j ∧ 0 < P.powerEff j ∧ 0 < P.thermalEff j) ∧
      (∀ t, 0 < P.elecPrice t ∧ 0 < P.gasPrice t ∧ 0 < P.powerDemand t ∧
        0 < P.heatDemand t) ∧
      (∀ m, 0 < P.peakPrice m) ∧ (∀ m, (monthDays m).Nonempty) ∧
      (∀ m d h, hourOfDay d h ∈ P.monthHours m ↔ d ∈ monthDays m) ∧
      Φ.IsValid P.minPower P.maxPower P.battLoss ∧
      ptSemi ∈ semiCoarseCogenFeasibleSet P monthDays Φ ∧
      ptCoarse ∈ coarseCogenFeasibleSet P monthDays Φ ∧
      IsMinOn (cogenCoarseObj P Φ) (coarseCogenFeasibleSet P monthDays Φ) ptCoarse ∧
      0 < cogenCoarseObj P Φ ptSemi ∧
      0 ≤ TwoLevelMILP.coarseRelativeGap
        (cogenCoarseObj P Φ ptSemi) (cogenCoarseObj P Φ ptCoarse) ∧
      0 < TwoLevelMILP.coarseRelativeGap
        (cogenCoarseObj P Φ ptSemi) (cogenCoarseObj P Φ ptCoarse) := by
  have hSemi := gapWitnessSemiPoint_mem; have hMin := gapWitnessCoarsePoint_isMinOn
  have hPos : 0 < cogenCoarseObj gapWitnessParams gapWitnessProfiles
      (gapWitnessPoint 3 (3 / 4)) := by rw [gapWitnessPoint_obj]; norm_num
  refine ⟨gapWitnessParams, fun _ ↦ Finset.univ, gapWitnessProfiles, gapWitnessPoint 3 (3 / 4),
    gapWitnessPoint 2 (1 / 2), fun j ↦ by cases j <;> norm_num [gapWitnessParams],
    by norm_num [gapWitnessParams], by norm_num [gapWitnessParams], by norm_num [gapWitnessParams],
    by norm_num [gapWitnessParams], by norm_num [gapWitnessParams], by norm_num [gapWitnessParams],
    by norm_num [gapWitnessParams], by norm_num [gapWitnessParams],
    fun j ↦ by cases j <;> norm_num [gapWitnessParams],
    fun t ↦ by fin_cases t <;> norm_num [gapWitnessParams], fun m ↦ by norm_num [gapWitnessParams],
    fun _ ↦ ⟨0, Finset.mem_univ 0⟩, fun _ _ _ ↦ by simp [gapWitnessParams], ?_,
    hSemi, ?_, hMin, hPos, cogenRelativeGap_nonneg hSemi hMin hPos, ?_⟩
  · rw [CogenProfiles.isValid_iff]
    exact ⟨fun _ _ ↦ isBinaryVec_iff.mpr fun _ ↦ isBinary_zero,
      by norm_num [gapWitnessParams, gapWitnessProfiles]⟩
  · rw [mem_coarseCogenFeasibleSet_iff, isCoarseCogenFeasible_iff]
    refine ⟨fun j ↦ by cases j <;> norm_num [gapWitnessParams, gapWitnessPoint], fun d ↦ ?_,
      ⟨fun _ _ _ _ ↦ isBinary_zero, fun _ _ _ ↦ by simp [gapWitnessPoint]⟩,
      fun j _ ↦ by cases j <;> simp [gapWitnessPoint],
      fun j i hi _ ↦ (gapWitness_unit_absurd j i hi).elim,
      ⟨fun _ _ _ _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ _ _ ↦ by simp [gapWitnessPoint],
        fun _ _ _ ↦ by norm_num [gapWitnessPoint]⟩,
      ⟨fun _ ↦ by norm_num [gapWitnessPoint],
        fun _ _ _ ↦ by norm_num [gapWitnessProfiles, gapWitnessPoint]⟩,
      fun _ _ _ ↦ by simp [gapWitnessProfiles, gapWitnessPoint],
      fun _ _ ↦ rfl, fun _ ↦ by simp [gapWitnessPoint],
      fun _ ↦ by norm_num [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint],
      fun _ _ _ ↦ by norm_num [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint],
      fun _ _ ↦ rfl, fun _ ↦ by simp [gapWitnessPoint],
      fun _ ↦ by norm_num [gapWitnessParams, gapWitnessProfiles, gapWitnessPoint],
      ⟨fun _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ ↦ by norm_num [gapWitnessPoint],
        fun _ _ ↦ by norm_num [gapWitnessPoint], fun _ _ ↦ by norm_num [gapWitnessPoint]⟩,
      ⟨fun _ ↦ by norm_num [gapWitnessPoint], fun _ ↦ by norm_num [gapWitnessPoint],
        fun _ ↦ by norm_num [gapWitnessPoint], fun _ ↦ by norm_num [gapWitnessPoint]⟩⟩
    fin_cases d <;>
      simp [Fin.sum_univ_two, gapWitnessParams, gapWitnessProfiles, gapWitnessPoint] <;> norm_num
  · rw [TwoLevelMILP.coarseRelativeGap_apply, gapWitnessPoint_obj, gapWitnessPoint_obj]; norm_num

end RelativeGapWitness

end Cogeneration

end Papers.arxiv_1504_04589
