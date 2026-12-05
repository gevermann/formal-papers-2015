module

public import Papers.arxiv_1504_04589.Cogeneration.Profiles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving-Horizon Profile Generation and Selection (`arXiv:1504.04589v1`, Section 3.4)

Formalization of the moving-horizon profile generation method and profile selection criteria for
the building cogeneration problem from Section 3.4 of Fu Lin, Sven Leyffer, and Todd Munson,
*A Two-Level Approach to Large Mixed-Integer Programs with Application to Cogeneration in
Energy-Efficient Buildings* (`arXiv:1504.04589v1`, `cogen.tex`).

Starting from full-horizon cogeneration parameters `P : FullParams (D * δ) M` over `D` days of `δ`
hours each, this module formalizes:
1. Single-day `δ`-hour profile extraction (`extractXbar`, `extractWbar`, `extractPbar`,
   `extractQbar`, `extractUbar`, `extractBbar`, `extractBbarIO`, `extractSbar`, `extractSbarOut`,
   `extractWbar_eq_switchProfile`, and bundled `DaySnapshot` / `extractSnapshot`) from any feasible
   solution of a `wWin`-day short-horizon MILP window;
2. The complete rolling-window execution (`FullParams.movingHorizonWindow`,
   `movingHorizonScheduleEquiv`, `MovingHorizonRun`, `scheduleWindow`,
   `MovingHorizonRun.scheduleLocalDay`, `MovingHorizonRun.daySnapshot`) recording the first day on
   early windows `k + wWin < D` and all `wWin` days on the terminal window `k + wWin = D`, covering
   every day `d : Fin D` of the horizon;
3. Validity of all generated profiles (`movingHorizon_snapshot_valid` and
   `movingHorizonRun_profiles_valid`), together with assembly into a semi-coarse/coarse profile
   pool (`unitProfileIdx`, `MovingHorizonRun.toCogenProfiles`, and
   `MovingHorizonRun.toCogenProfiles_isValid`), establishing entrywise nonnegativity, binarity of
   on/off and switching profiles, unit generation bounds (`\label{eqn.OnOffProf}`), thermal storage
   discharge bounds (`\label{eqn.storageBND}`), and intra-day battery energy balance
   (`\label{eqn.batteryIO}`);
4. Extreme daily production and `ℓ₁` envelope selection (`exists_minMax_totalProd_envelope`,
   `convexComb_onOff_bounds`, `exists_minMax_absSum_envelope`) together with nearest-centroid
   least-squares (`k`-means) profile selection (`profileLeastSquaresDist`,
   `exists_minLeastSquares_profile`, `exists_minLeastSquares_nonneg_profile`,
   `MovingHorizonRun.exists_nearestCentroid_day`);
5. A concrete multi-day non-vacuity witness (`witnessHorizonParams`, `witnessMovingHorizonRun`)
   with `D = 3`, `δ = 2`, and `wWin = 2` exercising both recording branches, time-varying window
   dispatches, and `CogenProfiles.IsValid`.

## Main declarations

In `namespace Papers.arxiv_1504_04589.Cogeneration`:

- **Single-day snapshot extraction**: `windowHourIdx`, `extractXbar`, `extractWbar`,
  `extractWbar_eq_switchProfile`, `extractPbar`, `extractQbar`, `extractUbar`, `extractBbar`,
  `extractBbarIO`, `extractSbar`, `extractSbarOut`, `DaySnapshot`, `extractSnapshot`.
- **Single-snapshot validity and switching optimality**: `extractPbar_nonneg`,
  `extractQbar_nonneg`, `extractUbar_nonneg`, `extractBbar_nonneg`, `extractSbar_nonneg`,
  `extractSbarOut_nonneg`, `isBinaryVec_extractXbar`, `isBinaryVec_extractWbar`,
  `extractPbar_bounds`, `extractSbarOut_le_extractSbar`, `extractBbar_step`, `extractWbar_le_w`,
  `extractWbar_eq_w_of_isMinOn`, `movingHorizon_snapshot_valid`.
- **Complete moving-horizon run, schedule, and `CogenProfiles` pool**:
  `FullParams.movingHorizonWindow`, `movingHorizonScheduleEquiv`, `MovingHorizonRun`,
  `MovingHorizonRun.recorded_days_eq`, `scheduleWindow`, `MovingHorizonRun.scheduleLocalDay`,
  `MovingHorizonRun.daySnapshot`, `MovingHorizonRun.scheduleWindow_add_scheduleLocalDay`,
  `MovingHorizonRun.daySnapshot_of_lt`, `MovingHorizonRun.daySnapshot_final`,
  `movingHorizonRun_profiles_valid`, `unitProfileIdx`, `MovingHorizonRun.toCogenProfiles`,
  `MovingHorizonRun.toCogenProfiles_Xbar_unitProfileIdx`,
  `MovingHorizonRun.toCogenProfiles_Pbar_unitProfileIdx`,
  `MovingHorizonRun.toCogenProfiles_switchProfile_unitProfileIdx`,
  `MovingHorizonRun.toCogenProfiles_isValid`.
- **Profile selection (extreme envelopes and least-squares clustering)**:
  `convexComb_onOff_bounds`, `exists_minMax_totalProd_envelope`, `exists_minMax_absSum_envelope`,
  `profileLeastSquaresDist`, `exists_minLeastSquares_profile`,
  `exists_minLeastSquares_nonneg_profile`, `MovingHorizonRun.exists_nearestCentroid_day`.
- **Non-vacuity witness**: `witnessHorizonParams`, `witnessWindowPoint`,
  `witnessMovingHorizonRun`, `witnessMovingHorizonRun_nondegenerate`.

## Source correspondence

- `cogen.tex`:
  - Semi-coarse profile conditions `(3.17)`–`(3.20)` (`\label{eqn.OnOffProf}`,
    `\label{eqn.storageBND}`, `\label{eqn.switchprof}`, and `\label{eqn.batteryIO}`, lines 24–44):
    `extractWbar_eq_switchProfile`, `MovingHorizonRun.toCogenProfiles`,
    `MovingHorizonRun.toCogenProfiles_isValid`.
  - Section 3.4 (`\label{sec.profgen}`), Moving-horizon profile generation
    (`\label{alg.movinghorizon}`, lines 69–86; note that on the final window `k + w = D` at
    line 82, `\delta H` denotes the horizon endpoint `\delta D`):
    `extractXbar`–`extractSbarOut`, `DaySnapshot`, `extractSnapshot`,
    `FullParams.movingHorizonWindow`, `movingHorizonScheduleEquiv`, `MovingHorizonRun`,
    `MovingHorizonRun.daySnapshot`, `MovingHorizonRun.toCogenProfiles`.
  - Section 3.4, Validity of moving-horizon profiles (`\label{pro.movinghorizon}`, lines 95–101;
    unit-level `\bar{P}_{jkl} \ge 0` uses standing physical nonnegativity `0 ≤ R_j^{\mathrm{min}}`
    and `\bar{S}_k^{\mathrm{out}} \le \bar{S}_k` uses `(A.22n)` `\label{eqn.storbnd}`):
    `movingHorizon_snapshot_valid`, `movingHorizonRun_profiles_valid`,
    `MovingHorizonRun.toCogenProfiles_isValid`.
  - Section 3.4, Extreme-production envelope and `k`-means nearest-centroid selection
    (lines 103–106): `convexComb_onOff_bounds`, `exists_minMax_totalProd_envelope`,
    `exists_minMax_absSum_envelope`, `profileLeastSquaresDist`,
    `exists_minLeastSquares_profile`, `exists_minLeastSquares_nonneg_profile`,
    `MovingHorizonRun.exists_nearestCentroid_day`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

namespace Cogeneration

/-! ### Intra-window day-hour indexing and single-day profile extraction -/

section SnapshotExtraction

/-- Map a local day `dLoc : Fin wWin` and intra-day hour `h : Fin δ` to the flattened window
hour `dLoc.val * δ + h.val` in `Fin (wWin * δ)`. -/
def windowHourIdx {wWin δ : ℕ} (dLoc : Fin wWin) (h : Fin δ) : Fin (wWin * δ) :=
  ⟨dLoc.val * δ + h.val,
    lt_of_lt_of_le (Nat.add_lt_add_left h.isLt (dLoc.val * δ))
      (Nat.succ_mul dLoc.val δ ▸ Nat.mul_le_mul_right δ dLoc.isLt)⟩

lemma windowHourIdx_def {wWin δ : ℕ} (dLoc : Fin wWin) (h : Fin δ) :
    windowHourIdx dLoc h =
      ⟨dLoc.val * δ + h.val,
        lt_of_lt_of_le (Nat.add_lt_add_left h.isLt (dLoc.val * δ))
          (Nat.succ_mul dLoc.val δ ▸ Nat.mul_le_mul_right δ dLoc.isLt)⟩ := rfl

@[simp, grind =]
lemma windowHourIdx_val {wWin δ : ℕ} (dLoc : Fin wWin) (h : Fin δ) :
    (windowHourIdx dLoc h).val = dLoc.val * δ + h.val := rfl

private lemma windowHourIdx_succ_lt {wWin δ : ℕ} (dLoc : Fin wWin) {h : Fin δ}
    (hh : h.val + 1 < δ) :
    (windowHourIdx dLoc h).val + 1 < wWin * δ := by
  simpa only [windowHourIdx_val, Nat.add_assoc] using (windowHourIdx dLoc ⟨h.val + 1, hh⟩).isLt

private lemma windowHourIdx_succ_eq {wWin δ : ℕ} (dLoc : Fin wWin) {h : Fin δ}
    (hh : h.val + 1 < δ) :
    windowHourIdx dLoc ⟨h.val + 1, hh⟩ =
      ⟨(windowHourIdx dLoc h).val + 1, windowHourIdx_succ_lt dLoc hh⟩ :=
  Fin.ext (by simp only [windowHourIdx_val, Nat.add_assoc])

section ExtractFns
variable {wWin δ M : ℕ} {unitCount : Tech → ℕ}

/-- Extract the daily unit on/off profile $\bar{X}_{jk} \in \mathbb{R}^\delta$ at local day
`dLoc : Fin wWin` from a window solution `sol`. -/
def extractXbar (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.x j i (windowHourIdx dLoc h)

lemma extractXbar_def (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) :
    extractXbar sol j i dLoc = fun h ↦ sol.x j i (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractXbar_apply (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    extractXbar sol j i dLoc h = sol.x j i (windowHourIdx dLoc h) := rfl

/-- Construct the daily switching profile $\bar{W}_{jk} \in \mathbb{R}^\delta$ associated with
`extractXbar sol j i dLoc` via `|\bar{X}_{jk}(h + 1) - \bar{X}_{jk}(h)|` for `h + 1 < δ` and `0`
at the terminal hour of the day. -/
noncomputable def extractWbar (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦
    if hh : h.val + 1 < δ then
      |extractXbar sol j i dLoc ⟨h.val + 1, hh⟩ - extractXbar sol j i dLoc h|
    else 0

lemma extractWbar_def (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) :
    extractWbar sol j i dLoc = fun h ↦
      if hh : h.val + 1 < δ then
        |extractXbar sol j i dLoc ⟨h.val + 1, hh⟩ - extractXbar sol j i dLoc h|
      else 0 := rfl

@[simp, grind =]
lemma extractWbar_apply (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    extractWbar sol j i dLoc h =
      if hh : h.val + 1 < δ then
        |extractXbar sol j i dLoc ⟨h.val + 1, hh⟩ - extractXbar sol j i dLoc h|
      else 0 := rfl

/-- The extracted daily switching profile `extractWbar sol j i dLoc` coincides with
`switchProfile (extractXbar sol j i dLoc)`. -/
theorem extractWbar_eq_switchProfile (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) :
    extractWbar sol j i dLoc = switchProfile (extractXbar sol j i dLoc) := rfl

/-- Extract the daily unit power production profile $\bar{P}_{jkl} \in \mathbb{R}^\delta$ at local
day `dLoc : Fin wWin` from a window solution `sol`. -/
def extractPbar (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.pUnit j i (windowHourIdx dLoc h)

lemma extractPbar_def (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) :
    extractPbar sol j i dLoc = fun h ↦ sol.pUnit j i (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractPbar_apply (sol : FullPoint (wWin * δ) M unitCount) (j : GenTech)
    (i : Fin (unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    extractPbar sol j i dLoc h = sol.pUnit j i (windowHourIdx dLoc h) := rfl

/-- Extract the daily boiler heat output profile $\bar{Q}_k \in \mathbb{R}^\delta$ at local day
`dLoc : Fin wWin` from a window solution `sol`. -/
def extractQbar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.q (windowHourIdx dLoc h)

lemma extractQbar_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractQbar sol dLoc = fun h ↦ sol.q (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractQbar_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) (h : Fin δ) :
    extractQbar sol dLoc h = sol.q (windowHourIdx dLoc h) := rfl

/-- Extract the daily utility electricity purchase profile $\bar{U}_k \in \mathbb{R}^\delta$ at
local day `dLoc : Fin wWin` from a window solution `sol`. -/
def extractUbar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.u (windowHourIdx dLoc h)

lemma extractUbar_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractUbar sol dLoc = fun h ↦ sol.u (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractUbar_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) (h : Fin δ) :
    extractUbar sol dLoc h = sol.u (windowHourIdx dLoc h) := rfl

/-- Extract the daily battery energy storage profile $\bar{B}_k \in \mathbb{R}^\delta$ at local day
`dLoc : Fin wWin` from a window solution `sol`. -/
def extractBbar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.b (windowHourIdx dLoc h)

lemma extractBbar_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractBbar sol dLoc = fun h ↦ sol.b (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractBbar_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) (h : Fin δ) :
    extractBbar sol dLoc h = sol.b (windowHourIdx dLoc h) := rfl

/-- Extract the daily battery net power input/output profile
$\bar{B}_k^{\mathrm{IO}} \in \mathbb{R}^\delta$ at local day `dLoc : Fin wWin` from a window
solution `sol`. -/
def extractBbarIO (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.bIO (windowHourIdx dLoc h)

lemma extractBbarIO_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractBbarIO sol dLoc = fun h ↦ sol.bIO (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractBbarIO_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) (h : Fin δ) :
    extractBbarIO sol dLoc h = sol.bIO (windowHourIdx dLoc h) := rfl

/-- Extract the daily water-tank thermal storage profile $\bar{S}_k \in \mathbb{R}^\delta$ at local
day `dLoc : Fin wWin` from a window solution `sol`. -/
def extractSbar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.s (windowHourIdx dLoc h)

lemma extractSbar_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractSbar sol dLoc = fun h ↦ sol.s (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractSbar_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) (h : Fin δ) :
    extractSbar sol dLoc h = sol.s (windowHourIdx dLoc h) := rfl

/-- Extract the daily water-tank heat output profile
$\bar{S}_k^{\mathrm{out}} \in \mathbb{R}^\delta$ at local day `dLoc : Fin wWin` from a window
solution `sol`. -/
def extractSbarOut (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) : Fin δ → ℝ :=
  fun h ↦ sol.sOut (windowHourIdx dLoc h)

lemma extractSbarOut_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractSbarOut sol dLoc = fun h ↦ sol.sOut (windowHourIdx dLoc h) := rfl

@[simp, grind =]
lemma extractSbarOut_apply (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin)
    (h : Fin δ) :
    extractSbarOut sol dLoc h = sol.sOut (windowHourIdx dLoc h) := rfl

/-- Single-day snapshot bundling all `δ`-hour operational and switching profiles extracted from one
day of a short-horizon cogeneration MILP solution. -/
@[ext]
structure DaySnapshot (δ : ℕ) (unitCount : Tech → ℕ) where
  /-- Daily unit on/off profiles $\bar{X}_{jk} \in \mathbb{R}^\delta$. -/
  xBar : (j : GenTech) → Fin (unitCount j.toTech) → Fin δ → ℝ
  /-- Daily unit switching profiles $\bar{W}_{jk} \in \mathbb{R}^\delta$. -/
  wBar : (j : GenTech) → Fin (unitCount j.toTech) → Fin δ → ℝ
  /-- Daily unit power production profiles $\bar{P}_{jkl} \in \mathbb{R}^\delta$. -/
  pBar : (j : GenTech) → Fin (unitCount j.toTech) → Fin δ → ℝ
  /-- Daily boiler heat output profile $\bar{Q}_k \in \mathbb{R}^\delta$. -/
  qBar : Fin δ → ℝ
  /-- Daily utility electricity purchase profile $\bar{U}_k \in \mathbb{R}^\delta$. -/
  uBar : Fin δ → ℝ
  /-- Daily battery energy storage profile $\bar{B}_k \in \mathbb{R}^\delta$. -/
  bBar : Fin δ → ℝ
  /-- Daily battery power input/output profile $\bar{B}_k^{\mathrm{IO}} \in \mathbb{R}^\delta$. -/
  bBarIO : Fin δ → ℝ
  /-- Daily water-tank thermal storage profile $\bar{S}_k \in \mathbb{R}^\delta$. -/
  sBar : Fin δ → ℝ
  /-- Daily water-tank heat output profile $\bar{S}_k^{\mathrm{out}} \in \mathbb{R}^\delta$. -/
  sBarOut : Fin δ → ℝ

/-- Extract the complete `DaySnapshot` at local day `dLoc : Fin wWin` from a window solution `sol`,
constructing `wBar` from intra-day absolute transitions of `xBar`. -/
noncomputable def extractSnapshot (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    DaySnapshot δ unitCount where
  xBar := fun j i ↦ extractXbar sol j i dLoc
  wBar := fun j i ↦ extractWbar sol j i dLoc
  pBar := fun j i ↦ extractPbar sol j i dLoc
  qBar := extractQbar sol dLoc
  uBar := extractUbar sol dLoc
  bBar := extractBbar sol dLoc
  bBarIO := extractBbarIO sol dLoc
  sBar := extractSbar sol dLoc
  sBarOut := extractSbarOut sol dLoc

lemma extractSnapshot_def (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    extractSnapshot sol dLoc =
      { xBar := fun j i ↦ extractXbar sol j i dLoc
        wBar := fun j i ↦ extractWbar sol j i dLoc
        pBar := fun j i ↦ extractPbar sol j i dLoc
        qBar := extractQbar sol dLoc
        uBar := extractUbar sol dLoc
        bBar := extractBbar sol dLoc
        bBarIO := extractBbarIO sol dLoc
        sBar := extractSbar sol dLoc
        sBarOut := extractSbarOut sol dLoc } := rfl

@[simp, grind =]
lemma extractSnapshot_xBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).xBar = fun j i ↦ extractXbar sol j i dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_wBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).wBar = fun j i ↦ extractWbar sol j i dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_pBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).pBar = fun j i ↦ extractPbar sol j i dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_qBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).qBar = extractQbar sol dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_uBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).uBar = extractUbar sol dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_bBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).bBar = extractBbar sol dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_bBarIO (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).bBarIO = extractBbarIO sol dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_sBar (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).sBar = extractSbar sol dLoc := rfl

@[simp, grind =]
lemma extractSnapshot_sBarOut (sol : FullPoint (wWin * δ) M unitCount) (dLoc : Fin wWin) :
    (extractSnapshot sol dLoc).sBarOut = extractSbarOut sol dLoc := rfl

end ExtractFns

end SnapshotExtraction

/-! ### Single-snapshot validity and switching-variable properties (`\label{pro.movinghorizon}`) -/

section SnapshotValidity
variable {wWin δ M : ℕ} {P : FullParams (wWin * δ) M} {sol : FullPoint (wWin * δ) M P.unitCount}

/-- When `0 ≤ P.minPower j`, any feasible window solution `sol` yields a nonnegative daily unit
production profile `0 ≤ extractPbar sol j i dLoc h`. -/
theorem extractPbar_nonneg (hFeas : P.IsFeasible sol) {j : GenTech} (hMin : 0 ≤ P.minPower j)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractPbar sol j i dLoc h :=
  hFeas.pUnit_nonneg hMin i (windowHourIdx dLoc h)

/-- Any feasible window solution `sol` yields a nonnegative daily boiler heat profile
`0 ≤ extractQbar sol dLoc h`. -/
theorem extractQbar_nonneg (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractQbar sol dLoc h :=
  (hFeas.nonneg_vars (windowHourIdx dLoc h)).2.2.1

/-- Any feasible window solution `sol` yields a nonnegative daily utility power profile
`0 ≤ extractUbar sol dLoc h`. -/
theorem extractUbar_nonneg (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractUbar sol dLoc h :=
  (hFeas.nonneg_vars (windowHourIdx dLoc h)).2.2.2.2.2

/-- Any feasible window solution `sol` yields a nonnegative daily battery storage profile
`0 ≤ extractBbar sol dLoc h`. -/
theorem extractBbar_nonneg (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractBbar sol dLoc h :=
  (hFeas.nonneg_vars (windowHourIdx dLoc h)).1

/-- Any feasible window solution `sol` yields a nonnegative daily water-tank thermal storage
profile `0 ≤ extractSbar sol dLoc h`. -/
theorem extractSbar_nonneg (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractSbar sol dLoc h :=
  (hFeas.nonneg_vars (windowHourIdx dLoc h)).2.2.2.1

/-- Any feasible window solution `sol` yields a nonnegative daily water-tank heat output profile
`0 ≤ extractSbarOut sol dLoc h`. -/
theorem extractSbarOut_nonneg (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    0 ≤ extractSbarOut sol dLoc h :=
  (hFeas.nonneg_vars (windowHourIdx dLoc h)).2.2.2.2.1

/-- Any feasible window solution `sol` yields a binary daily unit on/off profile
`extractXbar sol j i dLoc ∈ {0, 1}^δ`. -/
theorem isBinaryVec_extractXbar (hFeas : P.IsFeasible sol) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) :
    IsBinaryVec (extractXbar sol j i dLoc) := by
  rw [isBinaryVec_iff]
  exact fun h ↦ hFeas.x_isBinary j i (windowHourIdx dLoc h)

/-- Any feasible window solution `sol` yields a binary daily unit switching profile
`extractWbar sol j i dLoc ∈ {0, 1}^δ`. -/
theorem isBinaryVec_extractWbar (hFeas : P.IsFeasible sol) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) :
    IsBinaryVec (extractWbar sol j i dLoc) := by
  rw [isBinaryVec_iff]
  intro h
  rw [extractWbar_apply]
  split_ifs with hh
  · exact isBinary_abs_sub_of_isBinary
      (hFeas.x_isBinary j i (windowHourIdx dLoc ⟨h.val + 1, hh⟩))
      (hFeas.x_isBinary j i (windowHourIdx dLoc h))
  · exact isBinary_zero

/-- Extracted on/off and unit production profiles satisfy the semi-coarse generation bounds
`P.minPower j * extractXbar ≤ extractPbar ≤ P.maxPower j * extractXbar`. -/
theorem extractPbar_bounds (hFeas : P.IsFeasible sol) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    P.minPower j * extractXbar sol j i dLoc h ≤ extractPbar sol j i dLoc h ∧
      extractPbar sol j i dLoc h ≤ P.maxPower j * extractXbar sol j i dLoc h :=
  hFeas.pUnit_bounds j i (windowHourIdx dLoc h)

/-- Extracted water-tank output and thermal storage profiles satisfy
`extractSbarOut sol dLoc h ≤ extractSbar sol dLoc h`. -/
theorem extractSbarOut_le_extractSbar (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ) :
    extractSbarOut sol dLoc h ≤ extractSbar sol dLoc h :=
  (hFeas.s_bounds (windowHourIdx dLoc h)).1

/-- Extracted battery storage and input/output profiles satisfy the intra-day battery energy
balance `extractBbar (h + 1) = (1 - P.battLoss) * extractBbar h + extractBbarIO h` for all
`h + 1 < δ`. -/
theorem extractBbar_step (hFeas : P.IsFeasible sol) (dLoc : Fin wWin) (h : Fin δ)
    (hh : h.val + 1 < δ) :
    extractBbar sol dLoc ⟨h.val + 1, hh⟩ =
      (1 - P.battLoss) * extractBbar sol dLoc h + extractBbarIO sol dLoc h := by
  simp only [extractBbar_apply, extractBbarIO_apply, windowHourIdx_succ_eq dLoc hh]
  exact hFeas.battery_step (windowHourIdx dLoc h) (windowHourIdx_succ_lt dLoc hh)

/-- The extracted switching profile `extractWbar sol j i dLoc` is pointwise bounded above by the
window MILP switching variable `sol.w j i`. -/
theorem extractWbar_le_w (hFeas : P.IsFeasible sol) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) :
    extractWbar sol j i dLoc h ≤ sol.w j i (windowHourIdx dLoc h) := by
  rw [extractWbar_apply]
  split_ifs with hh
  · simp only [extractXbar_apply, windowHourIdx_succ_eq dLoc hh]
    exact hFeas.abs_x_sub_le_w j i (windowHourIdx dLoc h) (windowHourIdx_succ_lt dLoc hh)
  · exact (hFeas.w_mem_Icc j i (windowHourIdx dLoc h)).1

/-- At any optimal solution `sol` of the window MILP under positive lifetime, discount factor, and
switching costs, the extracted switching profile `extractWbar` agrees with `sol.w` on every
intra-day transition `h + 1 < δ`. -/
theorem extractWbar_eq_w_of_isMinOn (hFeas : P.IsFeasible sol)
    (hMin : IsMinOn P.obj P.feasibleSet sol) (hH : 0 < P.lifetimeHours)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (dLoc : Fin wWin) (h : Fin δ) (hh : h.val + 1 < δ) :
    extractWbar sol j i dLoc h = sol.w j i (windowHourIdx dLoc h) := by
  have hWinPos : 0 < wWin * δ := lt_of_le_of_lt (Nat.zero_le _) (windowHourIdx dLoc h).isLt
  simp only [extractWbar_apply, hh, ↓reduceDIte, extractXbar_apply, windowHourIdx_succ_eq dLoc hh]
  exact (P.w_eq_abs_sub_of_isMinOn hFeas hMin hH hWinPos hY hW j i
    (windowHourIdx dLoc h) (windowHourIdx_succ_lt dLoc hh)).symm

/-- Single-snapshot profile validity: for any feasible solution `sol` of a restricted `wWin`-day
window MILP `P.windowParams offset (wWin * δ) hWin` with nonnegative minimum generation capacities
`∀ j, 0 ≤ P.minPower j` and any local day `dLoc : Fin wWin`, the extracted profiles `extractPbar`,
`extractQbar`, `extractUbar`, `extractBbar`, `extractSbar`, and `extractSbarOut` are entrywise
nonnegative, `extractXbar` and `extractWbar` are binary vectors, and `(extractXbar, extractPbar)`,
`(extractSbarOut, extractSbar)`, and `(extractBbar, extractBbarIO)` satisfy the unit generation
bounds, thermal storage discharge bounds, and intra-day battery energy balance. -/
theorem movingHorizon_snapshot_valid {T offset : ℕ} {P : FullParams T M}
    {hWin : offset + wWin * δ ≤ T} {sol : FullPoint (wWin * δ) M P.unitCount}
    (hFeas : (P.windowParams offset (wWin * δ) hWin).IsFeasible sol)
    (hMinNonneg : ∀ j, 0 ≤ P.minPower j) (dLoc : Fin wWin) :
    (∀ j i h, 0 ≤ extractPbar sol j i dLoc h) ∧
    (∀ h, 0 ≤ extractQbar sol dLoc h ∧ 0 ≤ extractUbar sol dLoc h ∧
      0 ≤ extractBbar sol dLoc h ∧ 0 ≤ extractSbar sol dLoc h ∧
      0 ≤ extractSbarOut sol dLoc h) ∧
    (∀ j i, IsBinaryVec (extractXbar sol j i dLoc) ∧
      IsBinaryVec (extractWbar sol j i dLoc)) ∧
    (∀ j i h, P.minPower j * extractXbar sol j i dLoc h ≤ extractPbar sol j i dLoc h ∧
      extractPbar sol j i dLoc h ≤ P.maxPower j * extractXbar sol j i dLoc h) ∧
    (∀ h, extractSbarOut sol dLoc h ≤ extractSbar sol dLoc h) ∧
    (∀ (h : Fin δ) (hh : h.val + 1 < δ),
      extractBbar sol dLoc ⟨h.val + 1, hh⟩ =
        (1 - P.battLoss) * extractBbar sol dLoc h + extractBbarIO sol dLoc h) := by
  refine ⟨fun j i h ↦ ?_, fun h ↦ ⟨extractQbar_nonneg hFeas dLoc h,
      extractUbar_nonneg hFeas dLoc h, extractBbar_nonneg hFeas dLoc h,
      extractSbar_nonneg hFeas dLoc h, extractSbarOut_nonneg hFeas dLoc h⟩,
    fun j i ↦ ⟨isBinaryVec_extractXbar hFeas j i dLoc, isBinaryVec_extractWbar hFeas j i dLoc⟩,
    fun j i h ↦ extractPbar_bounds hFeas j i dLoc h,
    fun h ↦ extractSbarOut_le_extractSbar hFeas dLoc h,
    fun h hh ↦ extractBbar_step hFeas dLoc h hh⟩
  refine extractPbar_nonneg hFeas ?_ i dLoc h
  rw [FullParams.windowParams_minPower]
  exact hMinNonneg j

end SnapshotValidity

/-! ### Complete rolling-window moving-horizon schedule and run -/

section MovingHorizonSchedule

/-- Step-`k` rolling-window MILP parameters over hours `{δ k, ..., δ (k + wWin) - 1}` for
`k : Fin (D - wWin + 1)` when `wWin ≤ D`. -/
def FullParams.movingHorizonWindow {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) : FullParams (wWin * δ) M :=
  P.windowParams (k.val * δ) (wWin * δ)
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right δ (by omega))

lemma FullParams.movingHorizonWindow_def {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) :
    P.movingHorizonWindow wWin hwD k =
      P.windowParams (k.val * δ) (wWin * δ)
        (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right δ (by omega)) := rfl

@[simp, grind =]
lemma FullParams.movingHorizonWindow_unitCount {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) :
    (P.movingHorizonWindow wWin hwD k).unitCount = P.unitCount := rfl

@[simp, grind =]
lemma FullParams.movingHorizonWindow_minPower {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) :
    (P.movingHorizonWindow wWin hwD k).minPower = P.minPower := rfl

@[simp, grind =]
lemma FullParams.movingHorizonWindow_maxPower {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) :
    (P.movingHorizonWindow wWin hwD k).maxPower = P.maxPower := rfl

@[simp, grind =]
lemma FullParams.movingHorizonWindow_battLoss {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ)
    (hwD : wWin ≤ D) (k : Fin (D - wWin + 1)) :
    (P.movingHorizonWindow wWin hwD k).battLoss = P.battLoss := rfl

/-- Bijection between the snapshots recorded across the moving-horizon schedule — `Fin (D - wWin)`
single-day snapshots from early windows `k + wWin < D` together with `Fin wWin` daily snapshots
from the terminal window `k + wWin = D` — and the global horizon days `Fin D`. -/
def movingHorizonScheduleEquiv {D wWin : ℕ} (hwD : wWin ≤ D) :
    Fin (D - wWin) ⊕ Fin wWin ≃ Fin D where
  toFun
    | .inl k => ⟨k.val, by omega⟩
    | .inr dLoc => ⟨(D - wWin) + dLoc.val, by omega⟩
  invFun d :=
    if hd : d.val < D - wWin then
      .inl ⟨d.val, hd⟩
    else
      .inr ⟨d.val - (D - wWin), by omega⟩
  left_inv := by
    rintro (k | dLoc)
    · simp only [k.isLt, ↓reduceDIte]
    · have hnot : ¬ (D - wWin + dLoc.val < D - wWin) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv d := by
    by_cases hd : d.val < D - wWin
    · simp only [hd, ↓reduceDIte]
    · simp only [hd, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

@[simp, grind =]
lemma movingHorizonScheduleEquiv_inl {D wWin : ℕ} (hwD : wWin ≤ D) (k : Fin (D - wWin)) :
    movingHorizonScheduleEquiv hwD (.inl k) = ⟨k.val, by omega⟩ := rfl

@[simp, grind =]
lemma movingHorizonScheduleEquiv_inr {D wWin : ℕ} (hwD : wWin ≤ D) (dLoc : Fin wWin) :
    movingHorizonScheduleEquiv hwD (.inr dLoc) = ⟨(D - wWin) + dLoc.val, by omega⟩ := rfl

@[simp, grind =]
lemma movingHorizonScheduleEquiv_symm_of_lt {D wWin : ℕ} (hwD : wWin ≤ D) {d : Fin D}
    (hd : d.val < D - wWin) :
    (movingHorizonScheduleEquiv hwD).symm d = .inl ⟨d.val, hd⟩ := by
  simp only [movingHorizonScheduleEquiv, Equiv.coe_fn_symm_mk, hd, ↓reduceDIte]

@[simp, grind =]
lemma movingHorizonScheduleEquiv_symm_of_le {D wWin : ℕ} (hwD : wWin ≤ D) {d : Fin D}
    (hd : D - wWin ≤ d.val) :
    (movingHorizonScheduleEquiv hwD).symm d = .inr ⟨d.val - (D - wWin), by omega⟩ := by
  have hnot : ¬ d.val < D - wWin := Nat.not_lt.mpr hd
  simp only [movingHorizonScheduleEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]

/-- Rolling-window step `k : Fin (D - wWin + 1)` from which global day `d : Fin D` is recorded:
step `k = d` when `d < D - wWin` (`k + wWin < D`), and the terminal step `k = D - wWin`
(`k + wWin = D`) when `D - wWin ≤ d`. -/
def scheduleWindow {D : ℕ} (wWin : ℕ) (d : Fin D) : Fin (D - wWin + 1) :=
  if hd : d.val < D - wWin then
    ⟨d.val, Nat.lt_succ_of_lt hd⟩
  else
    ⟨D - wWin, Nat.lt_succ_self _⟩

lemma scheduleWindow_def {D : ℕ} (wWin : ℕ) (d : Fin D) :
    scheduleWindow wWin d =
      if hd : d.val < D - wWin then
        ⟨d.val, Nat.lt_succ_of_lt hd⟩
      else
        ⟨D - wWin, Nat.lt_succ_self _⟩ := rfl

@[simp, grind =]
lemma scheduleWindow_of_lt {D : ℕ} (wWin : ℕ) {d : Fin D} (hd : d.val < D - wWin) :
    scheduleWindow wWin d = ⟨d.val, Nat.lt_succ_of_lt hd⟩ := by
  simp only [scheduleWindow_def, hd, ↓reduceDIte]

@[simp, grind =]
lemma scheduleWindow_of_le {D : ℕ} (wWin : ℕ) {d : Fin D} (hd : D - wWin ≤ d.val) :
    scheduleWindow wWin d = ⟨D - wWin, Nat.lt_succ_self _⟩ := by
  have hnot : ¬ d.val < D - wWin := Nat.not_lt.mpr hd
  simp only [scheduleWindow_def, hnot, ↓reduceDIte]

/-- Complete execution of the moving-horizon profile generation method over a `D`-day horizon
(`δ` hours per day) with window length `wWin` days (`1 ≤ wWin ≤ D`): a family of feasible solutions
`sol k` to each step-`k` rolling-window MILP `P.movingHorizonWindow wWin wWin_le k` for
`k : Fin (D - wWin + 1)`. -/
@[ext]
structure MovingHorizonRun {D δ M : ℕ} (P : FullParams (D * δ) M) (wWin : ℕ) where
  /-- Window length is at least one day (`1 ≤ wWin`). -/
  one_le_wWin : 1 ≤ wWin
  /-- Window length does not exceed the horizon (`wWin ≤ D`). -/
  wWin_le : wWin ≤ D
  /-- Window MILP solution at rolling step `k : Fin (D - wWin + 1)`. -/
  sol : Fin (D - wWin + 1) → FullPoint (wWin * δ) M P.unitCount
  /-- Every rolling-window solution `sol k` is feasible for the step-`k` window MILP. -/
  sol_feasible : ∀ k : Fin (D - wWin + 1),
    (P.movingHorizonWindow wWin wWin_le k).IsFeasible (sol k)

/-- Index into `Fin (D * (P.unitCount .chp + P.unitCount .pow))` locating the daily unit profile
recorded on global day `d` for generation technology `j` and unit `i`. -/
def unitProfileIdx {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    Fin (D * (P.unitCount .chp + P.unitCount .pow)) :=
  hourOfDay d (match j, i with
    | .chp, ic =>
      ⟨ic.val, Nat.lt_add_right (P.unitCount .pow)
        (by simpa only [GenTech.toTech_chp] using ic.isLt)⟩
    | .pow, ip =>
      ⟨P.unitCount .chp + ip.val, Nat.add_lt_add_left
        (by simpa only [GenTech.toTech_pow] using ip.isLt) (P.unitCount .chp)⟩)

lemma unitProfileIdx_def {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    unitProfileIdx P d j i =
      hourOfDay d (match j, i with
        | .chp, ic =>
          ⟨ic.val, Nat.lt_add_right (P.unitCount .pow)
            (by simpa only [GenTech.toTech_chp] using ic.isLt)⟩
        | .pow, ip =>
          ⟨P.unitCount .chp + ip.val, Nat.add_lt_add_left
            (by simpa only [GenTech.toTech_pow] using ip.isLt) (P.unitCount .chp)⟩) := rfl

section RunOps
variable {D δ M wWin : ℕ} {P : FullParams (D * δ) M} (run : MovingHorizonRun P wWin)

/-- For any `MovingHorizonRun P wWin`, the `D - wWin` single-day snapshots from early windows plus
the `wWin` daily snapshots from the terminal window sum to the full horizon `D`. -/
theorem MovingHorizonRun.recorded_days_eq (run : MovingHorizonRun P wWin) :
    (D - wWin) + wWin = D :=
  Nat.sub_add_cancel run.wWin_le

/-- Local day `dLoc : Fin wWin` inside window `scheduleWindow wWin d` from which global day
`d : Fin D` is recorded: local day `0` when `d < D - wWin`, and local day `d - (D - wWin)` on the
terminal window when `D - wWin ≤ d`. -/
def MovingHorizonRun.scheduleLocalDay (d : Fin D) : Fin wWin :=
  if _ : d.val < D - wWin then
    ⟨0, run.one_le_wWin⟩
  else
    ⟨d.val - (D - wWin), by have := run.wWin_le; omega⟩

lemma MovingHorizonRun.scheduleLocalDay_def (d : Fin D) :
    run.scheduleLocalDay d =
      if _ : d.val < D - wWin then
        ⟨0, run.one_le_wWin⟩
      else
        ⟨d.val - (D - wWin), by have := run.wWin_le; omega⟩ := rfl

/-- Daily profile snapshot recorded for global day `d : Fin D` by the moving-horizon run `run`. -/
noncomputable def MovingHorizonRun.daySnapshot (d : Fin D) : DaySnapshot δ P.unitCount :=
  extractSnapshot (run.sol (scheduleWindow wWin d)) (run.scheduleLocalDay d)

lemma MovingHorizonRun.daySnapshot_def (d : Fin D) :
    run.daySnapshot d =
      extractSnapshot (run.sol (scheduleWindow wWin d)) (run.scheduleLocalDay d) := rfl

/-- For every global day `d : Fin D`, the window offset `scheduleWindow wWin d` plus the local day
`run.scheduleLocalDay d` equals `d.val`, and the corresponding global hour equals
`windowHourIdx d h`. -/
theorem MovingHorizonRun.scheduleWindow_add_scheduleLocalDay (d : Fin D) :
    (scheduleWindow wWin d).val + (run.scheduleLocalDay d).val = d.val ∧
      ∀ h : Fin δ,
        (scheduleWindow wWin d).val * δ + (windowHourIdx (run.scheduleLocalDay d) h).val =
          (windowHourIdx d h).val := by
  have hDay : (scheduleWindow wWin d).val + (run.scheduleLocalDay d).val = d.val := by
    rw [scheduleWindow_def, MovingHorizonRun.scheduleLocalDay_def]
    split_ifs with hd
    · simp only [Nat.add_zero]
    · have := run.wWin_le; dsimp only; omega
  refine ⟨hDay, fun h ↦ ?_⟩
  simp only [windowHourIdx_val, ← Nat.add_assoc, ← Nat.add_mul, hDay]

/-- On early windows `d.val < D - wWin` (`d.val + wWin < D`), `run.daySnapshot d` extracts local
day `0` from window `d.val`. -/
theorem MovingHorizonRun.daySnapshot_of_lt {d : Fin D} (hd : d.val < D - wWin) :
    run.daySnapshot d =
      extractSnapshot (run.sol ⟨d.val, Nat.lt_succ_of_lt hd⟩) ⟨0, run.one_le_wWin⟩ := by
  rw [MovingHorizonRun.daySnapshot_def, scheduleWindow_of_lt wWin hd,
    MovingHorizonRun.scheduleLocalDay_def]
  simp only [hd, ↓reduceDIte]

/-- On the terminal window `k = D - wWin` (`k + wWin = D`), `run.daySnapshot` at global day
`(D - wWin) + dLoc.val` extracts local day `dLoc` from the final window solution. -/
theorem MovingHorizonRun.daySnapshot_final (dLoc : Fin wWin) :
    run.daySnapshot ⟨(D - wWin) + dLoc.val, by have := run.wWin_le; omega⟩ =
      extractSnapshot (run.sol ⟨D - wWin, Nat.lt_succ_self _⟩) dLoc := by
  have hle : D - wWin ≤ (D - wWin) + dLoc.val := Nat.le_add_right _ _
  have hnot : ¬ (D - wWin) + dLoc.val < D - wWin := Nat.not_lt.mpr hle
  rw [MovingHorizonRun.daySnapshot_def,
    scheduleWindow_of_le wWin (d := ⟨(D - wWin) + dLoc.val, by have := run.wWin_le; omega⟩) hle,
    MovingHorizonRun.scheduleLocalDay_def]
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Compatibility of `run.daySnapshot` with `movingHorizonScheduleEquiv`: early schedule entries
`.inl k` extract local day `0` of window `k`, and terminal entries `.inr dLoc` extract local day
`dLoc` of window `D - wWin`. -/
theorem MovingHorizonRun.daySnapshot_scheduleEquiv :
    (∀ k : Fin (D - wWin),
      run.daySnapshot (movingHorizonScheduleEquiv run.wWin_le (.inl k)) =
        extractSnapshot (run.sol ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨0, run.one_le_wWin⟩) ∧
    (∀ dLoc : Fin wWin,
      run.daySnapshot (movingHorizonScheduleEquiv run.wWin_le (.inr dLoc)) =
        extractSnapshot (run.sol ⟨D - wWin, Nat.lt_succ_self _⟩) dLoc) :=
  ⟨fun k ↦ run.daySnapshot_of_lt k.isLt, fun dLoc ↦ run.daySnapshot_final dLoc⟩

/-- Full-run validity of moving-horizon profiles: across an entire moving-horizon execution
`run : MovingHorizonRun P wWin` with nonnegative minimum generation capacities
`∀ j, 0 ≤ P.minPower j`, every recorded daily snapshot `run.daySnapshot d` (`d : Fin D`) has
nonnegative `pBar`, `qBar`, `uBar`, `bBar`, `sBar`, and `sBarOut`, binary `xBar` and `wBar` with
`wBar = switchProfile ∘ xBar`, and profile pairs satisfying the unit generation bounds, thermal
storage discharge bounds, and intra-day battery energy balance. -/
theorem movingHorizonRun_profiles_valid (hMinNonneg : ∀ j, 0 ≤ P.minPower j) (d : Fin D) :
    (∀ j i h, 0 ≤ (run.daySnapshot d).pBar j i h) ∧
    (∀ h, 0 ≤ (run.daySnapshot d).qBar h ∧ 0 ≤ (run.daySnapshot d).uBar h ∧
      0 ≤ (run.daySnapshot d).bBar h ∧ 0 ≤ (run.daySnapshot d).sBar h ∧
      0 ≤ (run.daySnapshot d).sBarOut h) ∧
    (∀ j i, IsBinaryVec ((run.daySnapshot d).xBar j i) ∧
      IsBinaryVec ((run.daySnapshot d).wBar j i)) ∧
    (∀ j i h, (run.daySnapshot d).wBar j i h =
      if hh : h.val + 1 < δ then
        |(run.daySnapshot d).xBar j i ⟨h.val + 1, hh⟩ - (run.daySnapshot d).xBar j i h|
      else 0) ∧
    (∀ j i h,
      P.minPower j * (run.daySnapshot d).xBar j i h ≤ (run.daySnapshot d).pBar j i h ∧
        (run.daySnapshot d).pBar j i h ≤ P.maxPower j * (run.daySnapshot d).xBar j i h) ∧
    (∀ h, (run.daySnapshot d).sBarOut h ≤ (run.daySnapshot d).sBar h) ∧
    (∀ (h : Fin δ) (hh : h.val + 1 < δ),
      (run.daySnapshot d).bBar ⟨h.val + 1, hh⟩ =
        (1 - P.battLoss) * (run.daySnapshot d).bBar h + (run.daySnapshot d).bBarIO h) := by
  have hValid := movingHorizon_snapshot_valid
    (run.sol_feasible (scheduleWindow wWin d)) hMinNonneg (run.scheduleLocalDay d)
  rw [MovingHorizonRun.daySnapshot_def]
  simp only [extractSnapshot_pBar, extractSnapshot_qBar, extractSnapshot_uBar,
    extractSnapshot_bBar, extractSnapshot_sBar, extractSnapshot_sBarOut, extractSnapshot_xBar,
    extractSnapshot_wBar, extractSnapshot_bBarIO]
  exact ⟨hValid.1, hValid.2.1, hValid.2.2.1, fun j i h ↦ rfl, hValid.2.2.2.1,
    hValid.2.2.2.2.1, hValid.2.2.2.2.2⟩

/-- Assemble all `D` daily snapshots recorded by a `MovingHorizonRun` into a `CogenProfiles` pool
for the semi-coarse and coarse cogeneration MILPs, indexing unit on/off and power profiles across
`Fin (D * (P.unitCount .chp + P.unitCount .pow))` (with zero profiles outside a technology's unit
block) and utility, boiler, battery, and thermal storage profiles directly across `Fin D`. -/
noncomputable def MovingHorizonRun.toCogenProfiles :
    CogenProfiles δ (D * (P.unitCount .chp + P.unitCount .pow)) 1 D D D D where
  Xbar j k :=
    match j with
    | .chp =>
      if hu : (intraHour k).val < P.unitCount .chp then
        (run.daySnapshot (dayOfHour k)).xBar .chp ⟨(intraHour k).val, hu⟩
      else 0
    | .pow =>
      if hu : P.unitCount .chp ≤ (intraHour k).val then
        (run.daySnapshot (dayOfHour k)).xBar .pow
          ⟨(intraHour k).val - P.unitCount .chp, Nat.sub_lt_left_of_lt_add hu (intraHour k).isLt⟩
      else 0
  Pbar j k _ :=
    match j with
    | .chp =>
      if hu : (intraHour k).val < P.unitCount .chp then
        (run.daySnapshot (dayOfHour k)).pBar .chp ⟨(intraHour k).val, hu⟩
      else 0
    | .pow =>
      if hu : P.unitCount .chp ≤ (intraHour k).val then
        (run.daySnapshot (dayOfHour k)).pBar .pow
          ⟨(intraHour k).val - P.unitCount .chp, Nat.sub_lt_left_of_lt_add hu (intraHour k).isLt⟩
      else 0
  Ubar d := (run.daySnapshot d).uBar
  Qbar d := (run.daySnapshot d).qBar
  Bbar d := (run.daySnapshot d).bBar
  BbarIO d := (run.daySnapshot d).bBarIO
  Sbar d := (run.daySnapshot d).sBar
  SbarOut d := (run.daySnapshot d).sBarOut

lemma MovingHorizonRun.toCogenProfiles_def :
    run.toCogenProfiles =
      { Xbar := fun j k ↦
          match j with
          | .chp =>
            if hu : (intraHour k).val < P.unitCount .chp then
              (run.daySnapshot (dayOfHour k)).xBar .chp ⟨(intraHour k).val, hu⟩
            else 0
          | .pow =>
            if hu : P.unitCount .chp ≤ (intraHour k).val then
              (run.daySnapshot (dayOfHour k)).xBar .pow
                ⟨(intraHour k).val - P.unitCount .chp,
                  Nat.sub_lt_left_of_lt_add hu (intraHour k).isLt⟩
            else 0
        Pbar := fun j k _ ↦
          match j with
          | .chp =>
            if hu : (intraHour k).val < P.unitCount .chp then
              (run.daySnapshot (dayOfHour k)).pBar .chp ⟨(intraHour k).val, hu⟩
            else 0
          | .pow =>
            if hu : P.unitCount .chp ≤ (intraHour k).val then
              (run.daySnapshot (dayOfHour k)).pBar .pow
                ⟨(intraHour k).val - P.unitCount .chp,
                  Nat.sub_lt_left_of_lt_add hu (intraHour k).isLt⟩
            else 0
        Ubar := fun d ↦ (run.daySnapshot d).uBar
        Qbar := fun d ↦ (run.daySnapshot d).qBar
        Bbar := fun d ↦ (run.daySnapshot d).bBar
        BbarIO := fun d ↦ (run.daySnapshot d).bBarIO
        Sbar := fun d ↦ (run.daySnapshot d).sBar
        SbarOut := fun d ↦ (run.daySnapshot d).sBarOut } := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_Ubar (d : Fin D) :
    run.toCogenProfiles.Ubar d = (run.daySnapshot d).uBar := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_Qbar (d : Fin D) :
    run.toCogenProfiles.Qbar d = (run.daySnapshot d).qBar := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_Bbar (d : Fin D) :
    run.toCogenProfiles.Bbar d = (run.daySnapshot d).bBar := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_BbarIO (d : Fin D) :
    run.toCogenProfiles.BbarIO d = (run.daySnapshot d).bBarIO := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_Sbar (d : Fin D) :
    run.toCogenProfiles.Sbar d = (run.daySnapshot d).sBar := rfl

@[simp, grind =]
lemma MovingHorizonRun.toCogenProfiles_SbarOut (d : Fin D) :
    run.toCogenProfiles.SbarOut d = (run.daySnapshot d).sBarOut := rfl

/-- Evaluating `run.toCogenProfiles.Xbar` at `unitProfileIdx P d j i` recovers the unit on/off
profile `(run.daySnapshot d).xBar j i`. -/
@[simp, grind =]
theorem MovingHorizonRun.toCogenProfiles_Xbar_unitProfileIdx (d : Fin D) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    run.toCogenProfiles.Xbar j (unitProfileIdx P d j i) = (run.daySnapshot d).xBar j i := by
  rw [MovingHorizonRun.toCogenProfiles_def, unitProfileIdx_def]
  cases j <;> dsimp only <;> split_ifs with h
  · rw [dayOfHour_hourOfDay]
    congr 1; apply Fin.ext; simp only [intraHour_hourOfDay]
  · rw [intraHour_hourOfDay] at h
    exact absurd (by simpa only [GenTech.toTech_chp] using i.isLt) h
  · rw [dayOfHour_hourOfDay]
    congr 1; apply Fin.ext; simp only [intraHour_hourOfDay, Nat.add_sub_cancel_left]
  · rw [intraHour_hourOfDay] at h
    exact absurd (Nat.le_add_right _ _) h

/-- Evaluating `run.toCogenProfiles.Pbar` at `unitProfileIdx P d j i` recovers the unit power
production profile `(run.daySnapshot d).pBar j i`. -/
@[simp, grind =]
theorem MovingHorizonRun.toCogenProfiles_Pbar_unitProfileIdx (d : Fin D) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (l : Fin 1) :
    run.toCogenProfiles.Pbar j (unitProfileIdx P d j i) l = (run.daySnapshot d).pBar j i := by
  rw [MovingHorizonRun.toCogenProfiles_def, unitProfileIdx_def]
  cases j <;> dsimp only <;> split_ifs with h
  · rw [dayOfHour_hourOfDay]
    congr 1; apply Fin.ext; simp only [intraHour_hourOfDay]
  · rw [intraHour_hourOfDay] at h
    exact absurd (by simpa only [GenTech.toTech_chp] using i.isLt) h
  · rw [dayOfHour_hourOfDay]
    congr 1; apply Fin.ext; simp only [intraHour_hourOfDay, Nat.add_sub_cancel_left]
  · rw [intraHour_hourOfDay] at h
    exact absurd (Nat.le_add_right _ _) h

/-- Applying `switchProfile` to `run.toCogenProfiles.Xbar j (unitProfileIdx P d j i)` recovers the
recorded daily switching profile `(run.daySnapshot d).wBar j i`. -/
theorem MovingHorizonRun.toCogenProfiles_switchProfile_unitProfileIdx (d : Fin D) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    switchProfile (run.toCogenProfiles.Xbar j (unitProfileIdx P d j i)) =
      (run.daySnapshot d).wBar j i := by
  rw [run.toCogenProfiles_Xbar_unitProfileIdx, MovingHorizonRun.daySnapshot_def,
    extractSnapshot_xBar, extractSnapshot_wBar]
  rfl

/-- Under nonnegative minimum unit power bounds `∀ j, 0 ≤ P.minPower j`, the profile pool
`run.toCogenProfiles` generated by a `MovingHorizonRun` satisfies
`CogenProfiles.IsValid P.minPower P.maxPower P.battLoss`, directly supplying a valid profile family
for the semi-coarse and coarse cogeneration MILPs. -/
theorem MovingHorizonRun.toCogenProfiles_isValid (hMinNonneg : ∀ j, 0 ≤ P.minPower j) :
    run.toCogenProfiles.IsValid P.minPower P.maxPower P.battLoss := by
  rw [CogenProfiles.isValid_iff]
  refine ⟨fun j k ↦ ?_,
    ⟨fun j k _ h ↦ ?_,
      fun d h ↦ ((movingHorizonRun_profiles_valid run hMinNonneg d).2.1 h).2.1,
      fun d h ↦ ((movingHorizonRun_profiles_valid run hMinNonneg d).2.1 h).1,
      fun d h ↦ ((movingHorizonRun_profiles_valid run hMinNonneg d).2.1 h).2.2.1,
      fun d h ↦ ((movingHorizonRun_profiles_valid run hMinNonneg d).2.1 h).2.2.2.1,
      fun d h ↦ ((movingHorizonRun_profiles_valid run hMinNonneg d).2.1 h).2.2.2.2⟩,
    fun j k _ h ↦ ?_,
    fun d h ↦ (movingHorizonRun_profiles_valid run hMinNonneg d).2.2.2.2.2.1 h,
    fun d h hh ↦ (movingHorizonRun_profiles_valid run hMinNonneg d).2.2.2.2.2.2 h hh⟩
  · rw [MovingHorizonRun.toCogenProfiles_def]
    cases j <;> dsimp only <;> split_ifs with hu
    · exact ((movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).2.2.1 .chp _).1
    · exact isBinaryVec_iff.mpr fun _ ↦ isBinary_zero
    · exact ((movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).2.2.1 .pow _).1
    · exact isBinaryVec_iff.mpr fun _ ↦ isBinary_zero
  · rw [MovingHorizonRun.toCogenProfiles_def]
    cases j <;> dsimp only <;> split_ifs with hu
    · exact (movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).1 .chp _ h
    · exact le_rfl
    · exact (movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).1 .pow _ h
    · exact le_rfl
  · rw [MovingHorizonRun.toCogenProfiles_def]
    cases j <;> dsimp only <;> split_ifs with hu
    · exact (movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).2.2.2.2.1 .chp _ h
    · simp
    · exact (movingHorizonRun_profiles_valid run hMinNonneg (dayOfHour k)).2.2.2.2.1 .pow _ h
    · simp

end RunOps

end MovingHorizonSchedule

/-! ### Profile selection: extreme-sum envelopes and least-squares clustering -/

section ProfileSelection

/-- Any convex combination `(1 - θ) • p₁ + θ • p₂` (`0 ≤ θ ≤ 1`) of two production profiles `p₁`
and `p₂` associated with the same on/off profile `xBar` preserves the semi-coarse generation bounds
`P.minPower j * xBar h ≤ p h ≤ P.maxPower j * xBar h`. -/
theorem convexComb_onOff_bounds {T M δ : ℕ} (P : FullParams T M) (j : GenTech)
    (xBar p₁ p₂ : Fin δ → ℝ)
    (hp₁ : ∀ h, P.minPower j * xBar h ≤ p₁ h ∧ p₁ h ≤ P.maxPower j * xBar h)
    (hp₂ : ∀ h, P.minPower j * xBar h ≤ p₂ h ∧ p₂ h ≤ P.maxPower j * xBar h)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : Fin δ) :
    P.minPower j * xBar h ≤ (1 - θ) * p₁ h + θ * p₂ h ∧
      (1 - θ) * p₁ h + θ * p₂ h ≤ P.maxPower j * xBar h := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  constructor
  · calc P.minPower j * xBar h
        = (1 - θ) * (P.minPower j * xBar h) + θ * (P.minPower j * xBar h) := by ring
      _ ≤ (1 - θ) * p₁ h + θ * p₂ h :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁ h).1 h1θ)
          (mul_le_mul_of_nonneg_left (hp₂ h).1 hθ0)
  · calc (1 - θ) * p₁ h + θ * p₂ h
        ≤ (1 - θ) * (P.maxPower j * xBar h) + θ * (P.maxPower j * xBar h) :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁ h).2 h1θ)
          (mul_le_mul_of_nonneg_left (hp₂ h).2 hθ0)
      _ = P.maxPower j * xBar h := by ring

private lemma exists_convex_weight_of_mem_Icc {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ θ : ℝ, (0 ≤ θ ∧ θ ≤ 1) ∧ (1 - θ) * a + θ * b = x := by
  rcases eq_or_lt_of_le (le_trans hax hxb) with rfl | hab
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    linarith
  · have hpos : 0 < b - a := sub_pos.mpr hab
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hax) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hxb a)⟩, ?_⟩
    field_simp [hpos.ne']
    ring

/-- Extreme daily production envelope: in any nonempty finite candidate pool
`pool : Finset (Fin δ → ℝ)` of production profiles associated with `xBar` (all satisfying the unit
generation bounds), there exist `pMin ∈ pool` and `pMax ∈ pool` minimizing and maximizing total
daily production `∑ h, p h`; every convex combination `(1 - θ) • pMin + θ • pMax` (`0 ≤ θ ≤ 1`)
preserves the unit generation bounds, and every candidate `p ∈ pool` has total daily production
realized by such a convex combination. -/
theorem exists_minMax_totalProd_envelope {T M δ : ℕ} (P : FullParams T M) (j : GenTech)
    (xBar : Fin δ → ℝ) (pool : Finset (Fin δ → ℝ)) (hPool : pool.Nonempty)
    (hBounds : ∀ p ∈ pool, ∀ h, P.minPower j * xBar h ≤ p h ∧ p h ≤ P.maxPower j * xBar h) :
    ∃ pMin ∈ pool, ∃ pMax ∈ pool,
      (∀ p ∈ pool, ∑ h, pMin h ≤ ∑ h, p h ∧ ∑ h, p h ≤ ∑ h, pMax h) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ h,
        P.minPower j * xBar h ≤ (1 - θ) * pMin h + θ * pMax h ∧
          (1 - θ) * pMin h + θ * pMax h ≤ P.maxPower j * xBar h) ∧
      (∀ p ∈ pool, ∃ θ : ℝ, (0 ≤ θ ∧ θ ≤ 1) ∧
        ∑ h, ((1 - θ) * pMin h + θ * pMax h) = ∑ h, p h) := by
  obtain ⟨pMin, hpMinMem, hpMinLe⟩ :=
    Finset.exists_min_image pool (fun p : Fin δ → ℝ ↦ ∑ h, p h) hPool
  obtain ⟨pMax, hpMaxMem, hpMaxGe⟩ :=
    Finset.exists_max_image pool (fun p : Fin δ → ℝ ↦ ∑ h, p h) hPool
  refine ⟨pMin, hpMinMem, pMax, hpMaxMem,
    fun p hp ↦ ⟨hpMinLe p hp, hpMaxGe p hp⟩,
    fun θ hθ0 hθ1 h ↦
      convexComb_onOff_bounds P j xBar pMin pMax (hBounds pMin hpMinMem)
        (hBounds pMax hpMaxMem) hθ0 hθ1 h,
    fun p hp ↦ ?_⟩
  obtain ⟨θ, hθ, hEq⟩ := exists_convex_weight_of_mem_Icc (hpMinLe p hp) (hpMaxGe p hp)
  refine ⟨θ, hθ, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hEq]

/-- Extreme `ℓ₁`-norm (sum of absolute values) profile selection: in any nonempty finite pool
`pool : Finset (Fin δ → ℝ)` of storage or input/output profiles, there exist `vMin ∈ pool` and
`vMax ∈ pool` minimizing and maximizing `∑ h, |v h|`, and every `v ∈ pool` has `∑ h, |v h|` equal
to a convex combination of `∑ h, |vMin h|` and `∑ h, |vMax h|`. -/
theorem exists_minMax_absSum_envelope {δ : ℕ} (pool : Finset (Fin δ → ℝ)) (hPool : pool.Nonempty) :
    ∃ vMin ∈ pool, ∃ vMax ∈ pool,
      (∀ v ∈ pool, ∑ h, |vMin h| ≤ ∑ h, |v h| ∧ ∑ h, |v h| ≤ ∑ h, |vMax h|) ∧
      (∀ v ∈ pool, ∃ θ : ℝ, (0 ≤ θ ∧ θ ≤ 1) ∧
        (1 - θ) * (∑ h, |vMin h|) + θ * (∑ h, |vMax h|) = ∑ h, |v h|) := by
  obtain ⟨vMin, hvMinMem, hvMinLe⟩ :=
    Finset.exists_min_image pool (fun v : Fin δ → ℝ ↦ ∑ h, |v h|) hPool
  obtain ⟨vMax, hvMaxMem, hvMaxGe⟩ :=
    Finset.exists_max_image pool (fun v : Fin δ → ℝ ↦ ∑ h, |v h|) hPool
  exact ⟨vMin, hvMinMem, vMax, hvMaxMem,
    fun v hv ↦ ⟨hvMinLe v hv, hvMaxGe v hv⟩,
    fun v hv ↦ exists_convex_weight_of_mem_Icc (hvMinLe v hv) (hvMaxGe v hv)⟩

/-- Squared least-squares (`ℓ₂²`) distance $\sum_{h=1}^\delta (p(h) - c(h))^2$ between a daily
`δ`-hour profile `p` and a cluster centroid `c`. -/
def profileLeastSquaresDist {δ : ℕ} (p c : Fin δ → ℝ) : ℝ :=
  ∑ h : Fin δ, (p h - c h) ^ 2

lemma profileLeastSquaresDist_def {δ : ℕ} (p c : Fin δ → ℝ) :
    profileLeastSquaresDist p c = ∑ h : Fin δ, (p h - c h) ^ 2 := rfl

@[simp, grind =]
lemma profileLeastSquaresDist_apply {δ : ℕ} (p c : Fin δ → ℝ) :
    profileLeastSquaresDist p c = ∑ h : Fin δ, (p h - c h) ^ 2 := rfl

/-- The squared least-squares distance between two profiles is nonnegative. -/
theorem profileLeastSquaresDist_nonneg {δ : ℕ} (p c : Fin δ → ℝ) :
    0 ≤ profileLeastSquaresDist p c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared least-squares distance from any profile to itself is `0`. -/
@[grind =]
theorem profileLeastSquaresDist_self {δ : ℕ} (p : Fin δ → ℝ) :
    profileLeastSquaresDist p p = 0 := by
  simp [profileLeastSquaresDist_apply]

/-- Symmetry of squared least-squares profile distance. -/
theorem profileLeastSquaresDist_comm {δ : ℕ} (p c : Fin δ → ℝ) :
    profileLeastSquaresDist p c = profileLeastSquaresDist c p :=
  Finset.sum_congr rfl fun h _ ↦ by ring

/-- The squared least-squares distance vanishes if and only if the two profiles are equal. -/
theorem profileLeastSquaresDist_eq_zero_iff {δ : ℕ} {p c : Fin δ → ℝ} :
    profileLeastSquaresDist p c = 0 ↔ p = c := by
  rw [profileLeastSquaresDist_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun h _ ↦ sq_nonneg (p h - c h))]
  refine ⟨fun hEq ↦ funext fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hEq h (Finset.mem_univ h))),
    fun hEq h _ ↦ by rw [hEq, sub_self, sq, mul_zero]⟩

/-- Nearest-centroid (`k`-means) profile selection: for any nonempty finite candidate pool
`pool : Finset (Fin δ → ℝ)` and cluster centroid `c : Fin δ → ℝ`, there exists a profile
`pStar ∈ pool` minimizing `profileLeastSquaresDist · c` over `pool`. -/
theorem exists_minLeastSquares_profile {δ : ℕ} (pool : Finset (Fin δ → ℝ)) (hPool : pool.Nonempty)
    (c : Fin δ → ℝ) :
    ∃ pStar ∈ pool, ∀ p ∈ pool,
      profileLeastSquaresDist pStar c ≤ profileLeastSquaresDist p c :=
  Finset.exists_min_image pool (fun p ↦ profileLeastSquaresDist p c) hPool

/-- Nearest-centroid profile selection from a nonempty finite pool of nonnegative profiles selects
a least-squares minimizer that remains entrywise nonnegative. -/
theorem exists_minLeastSquares_nonneg_profile {δ : ℕ} (pool : Finset (Fin δ → ℝ))
    (hPool : pool.Nonempty) (hNonneg : ∀ p ∈ pool, ∀ h, 0 ≤ p h) (c : Fin δ → ℝ) :
    ∃ pStar ∈ pool, (∀ h, 0 ≤ pStar h) ∧
      ∀ p ∈ pool, profileLeastSquaresDist pStar c ≤ profileLeastSquaresDist p c := by
  obtain ⟨pStar, hpMem, hpMin⟩ := exists_minLeastSquares_profile pool hPool c
  exact ⟨pStar, hpMem, hNonneg pStar hpMem, hpMin⟩

/-- Nearest-centroid day selection over a `MovingHorizonRun`: for any projection
`proj : DaySnapshot δ P.unitCount → (Fin δ → ℝ)` (such as `DaySnapshot.qBar`, `DaySnapshot.uBar`,
`DaySnapshot.sBarOut`, or `DaySnapshot.bBarIO`) and any cluster centroid `c : Fin δ → ℝ`, there
exists a horizon day `dStar : Fin D` minimizing the least-squares distance
`profileLeastSquaresDist (proj (run.daySnapshot dStar)) c` across all `d : Fin D`, while
`run.daySnapshot dStar` retains entrywise nonnegativity of `qBar`, `uBar`, `bBar`, `sBar`, and
`sBarOut`, thermal storage discharge bounds, and intra-day battery balance. -/
theorem MovingHorizonRun.exists_nearestCentroid_day {D δ M wWin : ℕ} {P : FullParams (D * δ) M}
    (run : MovingHorizonRun P wWin) (proj : DaySnapshot δ P.unitCount → (Fin δ → ℝ))
    (c : Fin δ → ℝ) :
    ∃ dStar : Fin D,
      (∀ d : Fin D,
        profileLeastSquaresDist (proj (run.daySnapshot dStar)) c ≤
          profileLeastSquaresDist (proj (run.daySnapshot d)) c) ∧
      (∀ h, 0 ≤ (run.daySnapshot dStar).qBar h ∧ 0 ≤ (run.daySnapshot dStar).uBar h ∧
        0 ≤ (run.daySnapshot dStar).bBar h ∧ 0 ≤ (run.daySnapshot dStar).sBar h ∧
        0 ≤ (run.daySnapshot dStar).sBarOut h) ∧
      (∀ h, (run.daySnapshot dStar).sBarOut h ≤ (run.daySnapshot dStar).sBar h) ∧
      (∀ (h : Fin δ) (hh : h.val + 1 < δ),
        (run.daySnapshot dStar).bBar ⟨h.val + 1, hh⟩ =
          (1 - P.battLoss) * (run.daySnapshot dStar).bBar h +
            (run.daySnapshot dStar).bBarIO h) := by
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_trans run.one_le_wWin run.wWin_le)
  have hUniv : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  obtain ⟨dStar, _, hdMin⟩ := Finset.exists_min_image Finset.univ
    (fun d : Fin D ↦ profileLeastSquaresDist (proj (run.daySnapshot d)) c) hUniv
  have hFeas := run.sol_feasible (scheduleWindow wWin dStar)
  let dLoc := run.scheduleLocalDay dStar
  refine ⟨dStar, fun d ↦ hdMin d (Finset.mem_univ d), ?_, ?_, ?_⟩
  · intro h
    rw [MovingHorizonRun.daySnapshot_def]
    exact ⟨extractQbar_nonneg hFeas dLoc h, extractUbar_nonneg hFeas dLoc h,
      extractBbar_nonneg hFeas dLoc h, extractSbar_nonneg hFeas dLoc h,
      extractSbarOut_nonneg hFeas dLoc h⟩
  · intro h
    rw [MovingHorizonRun.daySnapshot_def]
    exact extractSbarOut_le_extractSbar hFeas dLoc h
  · intro h hh
    rw [MovingHorizonRun.daySnapshot_def]
    exact extractBbar_step hFeas dLoc h hh

end ProfileSelection

/-! ### Multi-day non-vacuity witness (`D = 3`, `δ = 2`, `wWin = 2`) -/

section Witness

/-- Concrete non-degenerate cogeneration parameters over a `D = 3`-day, `δ = 2`-hour/day horizon
(`3 * 2 = 6` hours, `M = 1` month) with positive costs and demands, `unitCount = 2` per technology,
`0 < minPower < maxPower`, and `0 < battLoss, heatLoss < 1`. -/
noncomputable def witnessHorizonParams : FullParams (3 * 2) 1 where
  unitCount := fun _ ↦ 2
  capCost := fun _ ↦ 100
  lifetimeHours := 87600
  discountFactor := 9 / 10
  omCost := fun _ ↦ 2
  elecPrice := fun _ ↦ 3
  gasPrice := fun _ ↦ 1
  peakPrice := fun _ ↦ 5
  monthEndHour := fun _ ↦ 6
  monthHours := fun _ ↦ Finset.univ
  switchCost := fun _ ↦ 4
  thermalCap := fun _ ↦ 10
  battCap := 10
  powerDemand := fun _ ↦ 5
  heatDemand := fun _ ↦ 4
  minPower := fun _ ↦ 1
  maxPower := fun _ ↦ 4
  powerEff := fun _ ↦ 1 / 2
  thermalEff := fun _ ↦ 1 / 2
  battLoss := 1 / 10
  heatLoss := 1 / 10

/-- Parameterized `2`-day (`2 * 2 = 4`-hour) window dispatch for `witnessHorizonParams` with
primary CHP unit generation level `pChp` (`2 ≤ pChp ≤ 4`), featuring an active unit-switching
event on secondary CHP unit `1` between hours `0` and `1`. -/
noncomputable def witnessWindowPoint (pChp : ℝ) :
    FullPoint (2 * 2) 1 witnessHorizonParams.unitCount where
  y := fun _ ↦ 2
  b := fun _ ↦ 5
  bIO := fun _ ↦ 1 / 2
  s := fun _ ↦ 2
  sOut := fun _ ↦ 1
  pUnit := fun j i t ↦
    if j = .chp ∧ i.val = 0 then
      pChp
    else if (j = .chp ∧ i.val = 1 ∧ t.val = 0) ∨ (j = .pow ∧ i.val = 0) then
      2
    else 0
  q := fun _ ↦ 3
  u := fun _ ↦ 2
  uMax := fun _ ↦ 2
  x := fun j i t ↦
    if (j = .chp ∧ i.val = 0) ∨ (j = .chp ∧ i.val = 1 ∧ t.val = 0) ∨
        (j = .pow ∧ i.val = 0) then
      1
    else 0
  w := fun j i t ↦
    if j = .chp ∧ i.val = 1 ∧ t.val = 0 then 1 else 0

private lemma sum_witnessHorizon_units (j : GenTech)
    (f : Fin (witnessHorizonParams.unitCount j.toTech) → ℝ) :
    ∑ i, f i =
      f ⟨0, by cases j <;> simp [witnessHorizonParams]⟩ +
        f ⟨1, by cases j <;> simp [witnessHorizonParams]⟩ := by
  have hEq : witnessHorizonParams.unitCount j.toTech = 2 := by cases j <;> rfl
  rw [← Equiv.sum_comp (finCongr hEq).symm f, Fin.sum_univ_two]
  rfl

private lemma witness_unit_cases (j : GenTech) {i : ℕ}
    (hiIdx : i < witnessHorizonParams.unitCount j.toTech) :
    i = 0 ∨ i = 1 := by
  have hi2 : i < 2 := by cases j <;> simpa [witnessHorizonParams] using hiIdx
  omega

private lemma witness_hour_cases (t : Fin (2 * 2)) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  rcases t with ⟨t, ht⟩
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma witnessWindowPoint_feasible {pChp : ℝ} (hpLo : 2 ≤ pChp) (hpHi : pChp ≤ 4)
    (k : Fin (3 - 2 + 1)) :
    (witnessHorizonParams.movingHorizonWindow 2 (by decide) k).IsFeasible
      (witnessWindowPoint pChp) := by
  have hpTotalChp : ∀ t : Fin (2 * 2),
      (witnessWindowPoint pChp).pTotal .chp t = if t.val = 0 then pChp + 2 else pChp := by
    intro t
    rw [FullPoint.pTotal_def, sum_witnessHorizon_units]
    rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;> simp [witnessWindowPoint]
  have hpTotalPow : ∀ t : Fin (2 * 2), (witnessWindowPoint pChp).pTotal .pow t = 2 := by
    intro t
    rw [FullPoint.pTotal_def, sum_witnessHorizon_units]
    rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;> simp [witnessWindowPoint]
  refine FullParams.isFeasible_iff.mpr ?_
  simp only [FullParams.movingHorizonWindow_def,
    FullParams.windowParams_powerDemand, FullParams.windowParams_minPower,
    FullParams.windowParams_maxPower, FullParams.windowParams_battLoss,
    FullParams.windowParams_battCap, FullParams.windowParams_heatDemand,
    FullParams.windowParams_heatLoss, FullParams.windowParams_thermalEff,
    FullParams.windowParams_powerEff, FullParams.windowParams_thermalCap]
  refine ⟨fun j ↦ by cases j <;> simp [witnessHorizonParams, witnessWindowPoint],
    fun t ↦ ?_, fun j i t ↦ ?_, ⟨fun j i t ↦ ?_, fun j t ↦ ?_⟩,
    fun j i hi t ↦ ?_, ⟨fun j i t ht ↦ ?_, fun j i t ↦ ?_⟩,
    ⟨fun m ↦ by simp [witnessWindowPoint], fun m t _ ↦ by simp [witnessWindowPoint]⟩,
    fun t ht ↦ by simp [witnessHorizonParams, witnessWindowPoint]; norm_num,
    fun hT ↦ rfl,
    fun t ↦ by simp [witnessHorizonParams, witnessWindowPoint]; norm_num,
    fun t ↦ by simp [witnessHorizonParams, witnessWindowPoint]; norm_num,
    fun t ht ↦ ?_, fun hT ↦ rfl,
    fun t ↦ by simp [witnessHorizonParams, witnessWindowPoint],
    fun t ↦ by simp [witnessHorizonParams, witnessWindowPoint]; norm_num,
    fun t ↦ ?_⟩
  · rw [sum_genTech]
    change witnessHorizonParams.powerDemand _ ≤
      (witnessWindowPoint pChp).pTotal .chp t + (witnessWindowPoint pChp).pTotal .pow t +
        (witnessWindowPoint pChp).u t - (witnessWindowPoint pChp).bIO t
    rw [hpTotalChp, hpTotalPow]
    split_ifs <;> simp [witnessHorizonParams, witnessWindowPoint] <;> linarith
  · rcases i with ⟨i, hiIdx⟩
    rcases witness_unit_cases j hiIdx with rfl | rfl <;>
      cases j <;> rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;>
      constructor <;> simp [witnessHorizonParams, witnessWindowPoint] <;> linarith
  · rcases i with ⟨i, hiIdx⟩
    rcases witness_unit_cases j hiIdx with rfl | rfl <;>
      cases j <;> rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;>
      simp [witnessWindowPoint, isBinary_iff]
  · change ∑ i : Fin (witnessHorizonParams.unitCount j.toTech),
      (witnessWindowPoint pChp).x j i t ≤ ((witnessWindowPoint pChp).y j.toTech : ℝ)
    rw [sum_witnessHorizon_units]
    cases j <;> rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;>
      simp [witnessWindowPoint]
    norm_num
  · rcases i with ⟨i, hiIdx⟩
    have hi2 : i + 1 < 2 := by cases j <;> simpa [witnessHorizonParams] using hi
    obtain rfl : i = 0 := by omega
    cases j <;> rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;>
      simp [witnessWindowPoint]
  · rcases i with ⟨i, hiIdx⟩
    rcases t with ⟨t, htIdx⟩
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by change t + 1 < 2 * 2 at ht; omega
    rcases witness_unit_cases j hiIdx with rfl | rfl <;>
      cases j <;> rcases ht3 with rfl | rfl | rfl <;>
      simp [witnessWindowPoint]
  · rcases i with ⟨i, hiIdx⟩
    rcases witness_unit_cases j hiIdx with rfl | rfl <;>
      cases j <;> rcases witness_hour_cases t with rfl | rfl | rfl | rfl <;>
      simp [witnessWindowPoint]
  · change (witnessWindowPoint pChp).s ⟨t.val + 1, ht⟩ -
        (1 - witnessHorizonParams.heatLoss) * (witnessWindowPoint pChp).s t +
        (witnessWindowPoint pChp).sOut t ≤
      (witnessHorizonParams.thermalEff .chp / witnessHorizonParams.powerEff .chp) *
        (witnessWindowPoint pChp).pTotal .chp t
    rw [hpTotalChp]
    split_ifs <;> simp [witnessHorizonParams, witnessWindowPoint] <;> linarith
  · refine ⟨by simp [witnessWindowPoint], fun j ↦ ?_,
      by simp [witnessWindowPoint], by simp [witnessWindowPoint],
      by simp [witnessWindowPoint], by simp [witnessWindowPoint]⟩
    cases j
    · change 0 ≤ (witnessWindowPoint pChp).pTotal .chp t
      rw [hpTotalChp]; split_ifs <;> linarith
    · change 0 ≤ (witnessWindowPoint pChp).pTotal .pow t
      rw [hpTotalPow]; norm_num

/-- Concrete multi-day `MovingHorizonRun` on `D = 3` days (`δ = 2` hours/day) with window length
`wWin = 2` days (`1 < wWin < D`), using distinct feasible dispatches `witnessWindowPoint 2` on
early window `k = 0` and `witnessWindowPoint 3` on terminal window `k = 1`. -/
noncomputable def witnessMovingHorizonRun : MovingHorizonRun witnessHorizonParams 2 where
  one_le_wWin := by decide
  wWin_le := by decide
  sol := fun k ↦ if k.val = 0 then witnessWindowPoint 2 else witnessWindowPoint 3
  sol_feasible := fun k ↦ by
    split_ifs
    · exact witnessWindowPoint_feasible le_rfl (by norm_num) k
    · exact witnessWindowPoint_feasible (by norm_num) (by norm_num) k

/-- Intended-domain verification of `witnessMovingHorizonRun`: both branches of the moving-horizon
recording schedule execute (`d = 0` from local day `0` of window `0`, and `d = 1, 2` from local
days `0, 1` of final window `1`), the two window solutions have distinct daily CHP production
totals (`4 < 6`), extracted unit `1` exhibits an active intra-day switch (`wBar = 1`), all
extracted profiles are nonnegative, and `witnessMovingHorizonRun.toCogenProfiles` satisfies
`CogenProfiles.IsValid`. -/
theorem witnessMovingHorizonRun_nondegenerate :
    scheduleWindow 2 (0 : Fin 3) = 0 ∧
    witnessMovingHorizonRun.scheduleLocalDay 0 = 0 ∧
    scheduleWindow 2 (1 : Fin 3) = 1 ∧
    witnessMovingHorizonRun.scheduleLocalDay 1 = 0 ∧
    scheduleWindow 2 (2 : Fin 3) = 1 ∧
    witnessMovingHorizonRun.scheduleLocalDay 2 = 1 ∧
    (witnessMovingHorizonRun.daySnapshot 0).wBar .chp ⟨1, by decide⟩ 0 = 1 ∧
    ∑ h : Fin 2, (witnessMovingHorizonRun.daySnapshot 0).pBar .chp ⟨0, by decide⟩ h = 4 ∧
    ∑ h : Fin 2, (witnessMovingHorizonRun.daySnapshot 2).pBar .chp ⟨0, by decide⟩ h = 6 ∧
    (∀ d : Fin 3, ∀ j i h, 0 ≤ (witnessMovingHorizonRun.daySnapshot d).pBar j i h) ∧
    witnessMovingHorizonRun.toCogenProfiles.IsValid witnessHorizonParams.minPower
      witnessHorizonParams.maxPower witnessHorizonParams.battLoss := by
  have hMinNonneg : ∀ j, 0 ≤ witnessHorizonParams.minPower j := fun _ ↦ by
    simp [witnessHorizonParams]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    fun d ↦ (movingHorizonRun_profiles_valid witnessMovingHorizonRun hMinNonneg d).1,
    witnessMovingHorizonRun.toCogenProfiles_isValid hMinNonneg⟩
  · simp only [MovingHorizonRun.daySnapshot_def, extractSnapshot_wBar, extractWbar_apply,
      extractXbar_apply]
    simp [witnessMovingHorizonRun, MovingHorizonRun.scheduleLocalDay_def,
      windowHourIdx_def, witnessWindowPoint]
  · rw [Fin.sum_univ_two, MovingHorizonRun.daySnapshot_def, extractSnapshot_pBar]
    simp only [extractPbar_apply]
    simp [witnessMovingHorizonRun, MovingHorizonRun.scheduleLocalDay_def,
      windowHourIdx_def, witnessWindowPoint]
    norm_num
  · rw [Fin.sum_univ_two, MovingHorizonRun.daySnapshot_def, extractSnapshot_pBar]
    simp only [extractPbar_apply]
    simp [witnessMovingHorizonRun, MovingHorizonRun.scheduleLocalDay_def,
      windowHourIdx_def, witnessWindowPoint]
    norm_num

end Witness

end Cogeneration

end Papers.arxiv_1504_04589
