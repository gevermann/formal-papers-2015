module

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1504_04589.Cogeneration.FullModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cogeneration Daily Profiles, Coupling Matrices, and Lifting (`arXiv:1504.04589v1`, §§3.2–3.3)

Formalization of the daily-profile infrastructure for the semi-coarse and coarse building
cogeneration MILP models from F. Lin, S. Leyffer, and T. Munson (`arXiv:1504.04589v1`,
Sections 3.2–3.3 and Appendices C–D):

1. Horizon decomposition `T = D * δ` into `D` days of `δ` hours (`hourOfDay`, `dayOfHour`,
   `intraHour`, `dayHourEquiv`) and daily demand/discount parameter slices (`DbarP`, `DbarQ`,
   `Ybar`);
2. Cogeneration daily operational profile pools (`CogenProfiles`), intra-day switching profiles
   (`switchProfile`), daily profile sums (`hatProfile`), and profile validity
   (`CogenProfiles.IsValid`);
3. The first-superdiagonal shift Toeplitz matrix `shiftSuperDiag` ($S_\delta$), the midnight
   coupling matrix `cornerLastFirst` ($E_\delta$), and the column-sum telescoping identity
   $$\sum_{h=1}^\delta ((S_\delta - (1 - L^Q) I_\delta)\bar{S}_k)(h) =
     L^Q \hat{\bar{S}}_k - \bar{S}_k(1)$$
   underlying the coarse thermal storage balance `(D.24l)`;
4. Shared coarsened decision points (`CogenCoarsePoint`), full-horizon reconstruction
   (`liftFullPoint`) with lifted on/off binarity (`liftFullPoint_x_isBinary`), and the shared
   semi-coarse/coarse objective (`cogenCoarseObj`) together with its upper bound by the lifted
   full objective (`cogenCoarseObj_le_obj_liftFullPoint`).

## Main declarations

In `namespace Papers.arxiv_1504_04589.Cogeneration`:

- **Horizon indexing & daily parameter profiles**: `hourOfDay`, `dayOfHour`, `intraHour`,
  `dayHourEquiv`, `sum_hours_eq_sum_days_hours`, `hourOfDay_succ_intra`,
  `hourOfDay_succ_midnight`, `hourOfDay_zero_zero`, `hourOfDay_last_last`, `DbarP`, `DbarQ`,
  `Ybar`.
- **Cogeneration profiles & validity**: `CogenProfiles`, `switchProfile`,
  `isBinary_switchProfile`, `isBinaryVec_switchProfile`, `hatProfile`, `hatProfile_const`,
  `CogenProfiles.IsValid`.
- **Shift & midnight coupling matrices**: `shiftSuperDiag`, `cornerLastFirst`,
  `shiftSuperDiag_mulVec_apply`, `cornerLastFirst_mulVec_apply`, `storageCoupling_intra`,
  `storageCoupling_midnight`, `sum_shiftSuperDiag_mulVec`,
  `sum_shiftSuperDiag_sub_one_sub_smul`, `sum_cornerLastFirst_mulVec`.
- **Coarsened points, lifting & objective**: `CogenCoarsePoint`, `liftFullPoint`,
  `liftFullPoint_x_isBinary`, `cogenCoarseObj`, `cogenCoarseObj_le_obj_liftFullPoint`.

## Source correspondence

- `cogen.tex`:
  - Section 3.2, `(3.17)`–`(3.20)` (`\label{sec.semicoarse}`, `\label{eqn.OnOffProf}`,
    `\label{eqn.storageBND}`, `\label{eqn.switchprof}`, `\label{eqn.batteryIO}`, lines 17–56):
    `DbarP`, `DbarQ`, `Ybar`, `CogenProfiles`, `switchProfile`, `CogenProfiles.IsValid`,
    `shiftSuperDiag`, `cornerLastFirst`, `liftFullPoint`.
  - Section 3.3 (`\label{sec.coarse}`, lines 57–60): `hatProfile`.
  - Section 3.4 (`\label{pro.movinghorizon}`, lines 95–101): `isBinary_switchProfile`,
    `isBinaryVec_switchProfile`, `CogenProfiles.IsValid`.
- `SemiCoarseModel.tex`:
  - Appendix C, `(C.23)` (`\label{eqn.semicoarse}`, lines 1–17): `CogenCoarsePoint`,
    `cogenCoarseObj`, `liftFullPoint_x_isBinary`, `cogenCoarseObj_le_obj_liftFullPoint`.
- `CoarseModel.tex`:
  - Appendix D, `(D.24)` (`\label{eqn.coarse}`, lines 1–11 and `(D.24l)` at lines 35–38):
    `CogenCoarsePoint`, `cogenCoarseObj`, `sum_shiftSuperDiag_sub_one_sub_smul`,
    `sum_cornerLastFirst_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

open scoped Matrix

namespace Cogeneration

/-! ### Horizon partitioning (`T = D * δ`) and daily parameter slices -/

section HorizonPartition

/-- Map day `d : Fin D` and intra-day hour `h : Fin δ` to global hour `d * δ + h : Fin (D * δ)`. -/
def hourOfDay {D δ : ℕ} (d : Fin D) (h : Fin δ) : Fin (D * δ) :=
  ⟨d.val * δ + h.val, by
    calc d.val * δ + h.val < d.val * δ + δ := Nat.add_lt_add_left h.isLt _
      _ = (d.val + 1) * δ := by ring
      _ ≤ D * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt d.isLt)⟩

lemma hourOfDay_def {D δ : ℕ} (d : Fin D) (h : Fin δ) :
    (hourOfDay d h).val = d.val * δ + h.val := rfl

@[simp, grind =] lemma val_hourOfDay {D δ : ℕ} (d : Fin D) (h : Fin δ) :
    (hourOfDay d h).val = d.val * δ + h.val := rfl

/-- Extract the day index `t / δ : Fin D` from a global hour `t : Fin (D * δ)`. -/
def dayOfHour {D δ : ℕ} (t : Fin (D * δ)) : Fin D :=
  ⟨t.val / δ, by
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · exact absurd t.isLt (by simp)
    · exact (Nat.div_lt_iff_lt_mul hδ).mpr t.isLt⟩

lemma dayOfHour_def {D δ : ℕ} (t : Fin (D * δ)) : (dayOfHour t).val = t.val / δ := rfl

@[simp, grind =] lemma val_dayOfHour {D δ : ℕ} (t : Fin (D * δ)) :
    (dayOfHour t).val = t.val / δ := rfl

/-- Extract the intra-day hour `t % δ : Fin δ` from a global hour `t : Fin (D * δ)`. -/
def intraHour {D δ : ℕ} (t : Fin (D * δ)) : Fin δ :=
  ⟨t.val % δ, by
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · exact absurd t.isLt (by simp)
    · exact Nat.mod_lt _ hδ⟩

lemma intraHour_def {D δ : ℕ} (t : Fin (D * δ)) : (intraHour t).val = t.val % δ := rfl

@[simp, grind =] lemma val_intraHour {D δ : ℕ} (t : Fin (D * δ)) :
    (intraHour t).val = t.val % δ := rfl

@[simp, grind =] lemma hourOfDay_dayOfHour_intraHour {D δ : ℕ} (t : Fin (D * δ)) :
    hourOfDay (dayOfHour t) (intraHour t) = t := by
  ext; simp only [val_hourOfDay, val_dayOfHour, val_intraHour]
  linarith [Nat.div_add_mod t.val δ, mul_comm δ (t.val / δ)]

@[simp, grind =] lemma dayOfHour_hourOfDay {D δ : ℕ} (d : Fin D) (h : Fin δ) :
    dayOfHour (hourOfDay d h) = d := by
  ext; simp only [val_dayOfHour, val_hourOfDay]
  rw [mul_comm d.val δ, Nat.mul_add_div (Nat.zero_lt_of_lt h.isLt), Nat.div_eq_of_lt h.isLt,
    add_zero]

@[simp, grind =] lemma intraHour_hourOfDay {D δ : ℕ} (d : Fin D) (h : Fin δ) :
    intraHour (hourOfDay d h) = h := by
  ext; simp only [val_intraHour, val_hourOfDay]
  rw [mul_comm d.val δ, Nat.mul_add_mod, Nat.mod_eq_of_lt h.isLt]

/-- Canonical equivalence between `(d, h) : Fin D × Fin δ` and `t : Fin (D * δ)`. -/
def dayHourEquiv (D δ : ℕ) : Fin D × Fin δ ≃ Fin (D * δ) where
  toFun p := hourOfDay p.1 p.2
  invFun t := (dayOfHour t, intraHour t)
  left_inv p := Prod.ext (dayOfHour_hourOfDay p.1 p.2) (intraHour_hourOfDay p.1 p.2)
  right_inv t := hourOfDay_dayOfHour_intraHour t

@[simp, grind =] lemma dayHourEquiv_apply {D δ : ℕ} (p : Fin D × Fin δ) :
    dayHourEquiv D δ p = hourOfDay p.1 p.2 := rfl

@[simp, grind =] lemma dayHourEquiv_symm_apply {D δ : ℕ} (t : Fin (D * δ)) :
    (dayHourEquiv D δ).symm t = (dayOfHour t, intraHour t) := rfl

/-- Sum over `Fin (D * δ)` rewritten as a double sum over days `Fin D` and hours `Fin δ`. -/
theorem sum_hours_eq_sum_days_hours {D δ : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin (D * δ) → α) :
    ∑ t : Fin (D * δ), f t = ∑ d : Fin D, ∑ h : Fin δ, f (hourOfDay d h) := by
  rw [← Equiv.sum_comp (dayHourEquiv D δ), Fintype.sum_prod_type]; rfl

/-- Intra-day successor identity: when `h.val + 1 < δ`, the global hour after `hourOfDay d h` is
`hourOfDay d ⟨h.val + 1, hh⟩`. -/
theorem hourOfDay_succ_intra {D δ : ℕ} (d : Fin D) (h : Fin δ) (hh : h.val + 1 < δ)
    (ht : (hourOfDay d h).val + 1 < D * δ) :
    (⟨(hourOfDay d h).val + 1, ht⟩ : Fin (D * δ)) = hourOfDay d ⟨h.val + 1, hh⟩ := by
  ext; simp [add_assoc]

/-- Midnight successor identity: when `h.val + 1 = δ` and `d.val + 1 < D`, the global hour after
`hourOfDay d h` is `hourOfDay ⟨d.val + 1, hd⟩ ⟨0, _⟩`. -/
theorem hourOfDay_succ_midnight {D δ : ℕ} (d : Fin D) (h : Fin δ) (hh : h.val + 1 = δ)
    (hd : d.val + 1 < D) (ht : (hourOfDay d h).val + 1 < D * δ) :
    (⟨(hourOfDay d h).val + 1, ht⟩ : Fin (D * δ)) =
      hourOfDay ⟨d.val + 1, hd⟩ ⟨0, by omega⟩ := by
  ext; simp only [val_hourOfDay, add_zero]
  calc d.val * δ + h.val + 1 = d.val * δ + (h.val + 1) := by ring
    _ = d.val * δ + δ := by rw [hh]
    _ = (d.val + 1) * δ := by ring

/-- Initial global hour `0` equals `hourOfDay 0 0`. -/
theorem hourOfDay_zero_zero {D δ : ℕ} (hD : 0 < D) (hδ : 0 < δ) (hT : 0 < D * δ) :
    (⟨0, hT⟩ : Fin (D * δ)) = hourOfDay ⟨0, hD⟩ ⟨0, hδ⟩ := by ext; simp

/-- Final global hour `D * δ - 1` equals `hourOfDay (D - 1) (δ - 1)`. -/
theorem hourOfDay_last_last {D δ : ℕ} (hD : 0 < D) (hδ : 0 < δ) (hT : 0 < D * δ) :
    (⟨D * δ - 1, Nat.sub_lt hT Nat.one_pos⟩ : Fin (D * δ)) =
      hourOfDay ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ := by
  ext; simp only [val_hourOfDay]
  have h1 : (D - 1) * δ + δ = D * δ := by
    calc (D - 1) * δ + δ = (D - 1 + 1) * δ := by ring
      _ = D * δ := by rw [Nat.sub_add_cancel hD]
  omega

/-- Daily electricity demand profile `h ↦ P.powerDemand (hourOfDay d h)` on day `d`. -/
def DbarP {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) : ℝ :=
  P.powerDemand (hourOfDay d h)

lemma DbarP_def {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    DbarP P d h = P.powerDemand (hourOfDay d h) := rfl

@[simp, grind =] lemma DbarP_apply {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    DbarP P d h = P.powerDemand (hourOfDay d h) := rfl

/-- Daily heating demand profile `h ↦ P.heatDemand (hourOfDay d h)` on day `d`. -/
def DbarQ {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) : ℝ :=
  P.heatDemand (hourOfDay d h)

lemma DbarQ_def {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    DbarQ P d h = P.heatDemand (hourOfDay d h) := rfl

@[simp, grind =] lemma DbarQ_apply {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    DbarQ P d h = P.heatDemand (hourOfDay d h) := rfl

/-- Daily discount-factor profile `h ↦ P.discountFactor ^ ((hourOfDay d h).val + 1)` on day `d`. -/
def Ybar {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) : ℝ :=
  P.discountFactor ^ ((hourOfDay d h).val + 1)

lemma Ybar_def {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    Ybar P d h = P.discountFactor ^ ((hourOfDay d h).val + 1) := rfl

@[simp, grind =] lemma Ybar_apply {D δ M : ℕ} (P : FullParams (D * δ) M) (d : Fin D) (h : Fin δ) :
    Ybar P d h = P.discountFactor ^ ((hourOfDay d h).val + 1) := rfl

end HorizonPartition

/-! ### Cogeneration daily profiles, switching profiles, element sums, and validity -/

section Profiles

/-- Pool of daily `δ`-hour operational profiles for building cogeneration, indexed by profile
counts `Ko`, `Kp`, `Ku`, `Kq`, `Kb`, and `Ks` for unit on/off status, unit power output, utility
electricity purchases, boiler heat output, battery storage, and water tank thermal storage. -/
@[ext]
structure CogenProfiles (δ Ko Kp Ku Kq Kb Ks : ℕ) where
  /-- Daily unit on/off profiles in `Fin δ → ℝ` for each generation technology and on/off profile
  index. -/
  Xbar : GenTech → Fin Ko → Fin δ → ℝ
  /-- Daily unit power production profiles in `Fin δ → ℝ` associated with each generation
  technology, on/off profile index, and production profile index. -/
  Pbar : GenTech → Fin Ko → Fin Kp → Fin δ → ℝ
  /-- Daily utility electricity purchase profiles in `Fin δ → ℝ`. -/
  Ubar : Fin Ku → Fin δ → ℝ
  /-- Daily boiler heat generation profiles in `Fin δ → ℝ`. -/
  Qbar : Fin Kq → Fin δ → ℝ
  /-- Daily battery energy storage level profiles in `Fin δ → ℝ`. -/
  Bbar : Fin Kb → Fin δ → ℝ
  /-- Daily net battery power input/output profiles in `Fin δ → ℝ`. -/
  BbarIO : Fin Kb → Fin δ → ℝ
  /-- Daily water tank thermal storage level profiles in `Fin δ → ℝ`. -/
  Sbar : Fin Ks → Fin δ → ℝ
  /-- Daily water tank heat discharge profiles in `Fin δ → ℝ`. -/
  SbarOut : Fin Ks → Fin δ → ℝ

/-- Intra-day switching profile associated with a daily on/off profile `X : Fin δ → ℝ`, equal to
`|X ⟨h.val + 1, hh⟩ - X h|` for `h.val + 1 < δ` and `0` at the final hour of the day. -/
noncomputable def switchProfile {δ : ℕ} (X : Fin δ → ℝ) (h : Fin δ) : ℝ :=
  if hh : h.val + 1 < δ then |X ⟨h.val + 1, hh⟩ - X h| else 0

lemma switchProfile_def {δ : ℕ} (X : Fin δ → ℝ) (h : Fin δ) :
    switchProfile X h = if hh : h.val + 1 < δ then |X ⟨h.val + 1, hh⟩ - X h| else 0 := rfl

@[simp, grind =] lemma switchProfile_apply {δ : ℕ} (X : Fin δ → ℝ) (h : Fin δ) :
    switchProfile X h = if hh : h.val + 1 < δ then |X ⟨h.val + 1, hh⟩ - X h| else 0 := rfl

/-- For any binary daily profile `X : Fin δ → ℝ`, each coordinate `switchProfile X h` is binary. -/
theorem isBinary_switchProfile {δ : ℕ} {X : Fin δ → ℝ} (hX : IsBinaryVec X) (h : Fin δ) :
    IsBinary (switchProfile X h) := by
  rw [switchProfile_apply]; split_ifs with hh
  · exact isBinary_abs_sub_of_isBinary (hX ⟨h.val + 1, hh⟩) (hX h)
  · exact isBinary_zero

/-- Vector form of `isBinary_switchProfile`: `switchProfile X` is a binary vector whenever `X` is a
binary vector. -/
theorem isBinaryVec_switchProfile {δ : ℕ} {X : Fin δ → ℝ} (hX : IsBinaryVec X) :
    IsBinaryVec (switchProfile X) :=
  isBinaryVec_iff.mpr fun h ↦ isBinary_switchProfile hX h

/-- Daily profile sum `∑ h : Fin δ, V h` of an hourly profile `V : Fin δ → ℝ`. -/
def hatProfile {δ : ℕ} (V : Fin δ → ℝ) : ℝ := ∑ h : Fin δ, V h

lemma hatProfile_def {δ : ℕ} (V : Fin δ → ℝ) : hatProfile V = ∑ h : Fin δ, V h := rfl

@[simp, grind =] lemma hatProfile_apply {δ : ℕ} (V : Fin δ → ℝ) :
    hatProfile V = ∑ h : Fin δ, V h := rfl

/-- Daily profile sum of a constant vector `fun _ : Fin δ ↦ c` equals `(δ : ℝ) * c`. -/
theorem hatProfile_const {δ : ℕ} (c : ℝ) : hatProfile (fun _ : Fin δ ↦ c) = (δ : ℝ) * c := by
  simp [hatProfile_apply]

/-- Validity predicate on a cogeneration profile pool `Φ`: binary on/off profiles `Φ.Xbar j k`,
entrywise nonnegativity of `Φ.Pbar`, `Φ.Ubar`, `Φ.Qbar`, `Φ.Bbar`, `Φ.Sbar`, and `Φ.SbarOut`,
unit power bounds `minPower j * Φ.Xbar j k h ≤ Φ.Pbar j k l h ≤ maxPower j * Φ.Xbar j k h`,
thermal discharge bounds `Φ.SbarOut k h ≤ Φ.Sbar k h`, and intra-day battery dynamics
`Φ.Bbar k ⟨h.val + 1, hh⟩ = (1 - battLoss) * Φ.Bbar k h + Φ.BbarIO k h` for `h.val + 1 < δ`. -/
def CogenProfiles.IsValid {δ Ko Kp Ku Kq Kb Ks : ℕ}
    (minPower maxPower : GenTech → ℝ) (battLoss : ℝ)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) : Prop :=
  (∀ j k, IsBinaryVec (Φ.Xbar j k)) ∧
  ((∀ j k l h, 0 ≤ Φ.Pbar j k l h) ∧ (∀ k h, 0 ≤ Φ.Ubar k h) ∧ (∀ k h, 0 ≤ Φ.Qbar k h) ∧
    (∀ k h, 0 ≤ Φ.Bbar k h) ∧ (∀ k h, 0 ≤ Φ.Sbar k h) ∧ (∀ k h, 0 ≤ Φ.SbarOut k h)) ∧
  (∀ j k l h, minPower j * Φ.Xbar j k h ≤ Φ.Pbar j k l h ∧
    Φ.Pbar j k l h ≤ maxPower j * Φ.Xbar j k h) ∧
  (∀ k h, Φ.SbarOut k h ≤ Φ.Sbar k h) ∧
  (∀ k (h : Fin δ) (hh : h.val + 1 < δ),
    Φ.Bbar k ⟨h.val + 1, hh⟩ = (1 - battLoss) * Φ.Bbar k h + Φ.BbarIO k h)

lemma CogenProfiles.isValid_def {δ Ko Kp Ku Kq Kb Ks : ℕ}
    (minPower maxPower : GenTech → ℝ) (battLoss : ℝ) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks) :
    Φ.IsValid minPower maxPower battLoss =
      ((∀ j k, IsBinaryVec (Φ.Xbar j k)) ∧
      ((∀ j k l h, 0 ≤ Φ.Pbar j k l h) ∧ (∀ k h, 0 ≤ Φ.Ubar k h) ∧ (∀ k h, 0 ≤ Φ.Qbar k h) ∧
        (∀ k h, 0 ≤ Φ.Bbar k h) ∧ (∀ k h, 0 ≤ Φ.Sbar k h) ∧ (∀ k h, 0 ≤ Φ.SbarOut k h)) ∧
      (∀ j k l h, minPower j * Φ.Xbar j k h ≤ Φ.Pbar j k l h ∧
        Φ.Pbar j k l h ≤ maxPower j * Φ.Xbar j k h) ∧
      (∀ k h, Φ.SbarOut k h ≤ Φ.Sbar k h) ∧
      (∀ k (h : Fin δ) (hh : h.val + 1 < δ),
        Φ.Bbar k ⟨h.val + 1, hh⟩ = (1 - battLoss) * Φ.Bbar k h + Φ.BbarIO k h)) := rfl

@[simp, grind =] lemma CogenProfiles.isValid_iff {δ Ko Kp Ku Kq Kb Ks : ℕ}
    {minPower maxPower : GenTech → ℝ} {battLoss : ℝ} {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks} :
    Φ.IsValid minPower maxPower battLoss ↔
      (∀ j k, IsBinaryVec (Φ.Xbar j k)) ∧
      ((∀ j k l h, 0 ≤ Φ.Pbar j k l h) ∧ (∀ k h, 0 ≤ Φ.Ubar k h) ∧ (∀ k h, 0 ≤ Φ.Qbar k h) ∧
        (∀ k h, 0 ≤ Φ.Bbar k h) ∧ (∀ k h, 0 ≤ Φ.Sbar k h) ∧ (∀ k h, 0 ≤ Φ.SbarOut k h)) ∧
      (∀ j k l h, minPower j * Φ.Xbar j k h ≤ Φ.Pbar j k l h ∧
        Φ.Pbar j k l h ≤ maxPower j * Φ.Xbar j k h) ∧
      (∀ k h, Φ.SbarOut k h ≤ Φ.Sbar k h) ∧
      (∀ k (h : Fin δ) (hh : h.val + 1 < δ),
        Φ.Bbar k ⟨h.val + 1, hh⟩ = (1 - battLoss) * Φ.Bbar k h + Φ.BbarIO k h) := Iff.rfl

end Profiles

/-! ### Shift Toeplitz matrix $S_\delta$ and midnight coupling matrix $E_\delta$ -/

section CouplingMatrices

/-- The `δ × δ` first-superdiagonal shift matrix with `1` on entries `(r, c)` satisfying
`r.val + 1 = c.val` and `0` elsewhere. -/
def shiftSuperDiag (δ : ℕ) : Matrix (Fin δ) (Fin δ) ℝ :=
  Matrix.of fun r c ↦ if r.val + 1 = c.val then 1 else 0

lemma shiftSuperDiag_def (δ : ℕ) :
    shiftSuperDiag δ = Matrix.of fun r c ↦ if r.val + 1 = c.val then 1 else 0 := rfl

@[simp, grind =] lemma shiftSuperDiag_apply {δ : ℕ} (r c : Fin δ) :
    shiftSuperDiag δ r c = if r.val + 1 = c.val then 1 else 0 := rfl

/-- The `δ × δ` midnight coupling matrix with `1` at the bottom-left entry
`r.val + 1 = δ ∧ c.val = 0` and `0` elsewhere. -/
def cornerLastFirst (δ : ℕ) : Matrix (Fin δ) (Fin δ) ℝ :=
  Matrix.of fun r c ↦ if r.val + 1 = δ ∧ c.val = 0 then 1 else 0

lemma cornerLastFirst_def (δ : ℕ) :
    cornerLastFirst δ = Matrix.of fun r c ↦ if r.val + 1 = δ ∧ c.val = 0 then 1 else 0 := rfl

@[simp, grind =] lemma cornerLastFirst_apply {δ : ℕ} (r c : Fin δ) :
    cornerLastFirst δ r c = if r.val + 1 = δ ∧ c.val = 0 then 1 else 0 := rfl

/-- Entrywise action of `shiftSuperDiag δ` on a vector `S : Fin δ → ℝ`: shifts `S` left by one
hour for `h.val + 1 < δ` and vanishes at the last hour of the day. -/
@[simp] theorem shiftSuperDiag_mulVec_apply {δ : ℕ} (S : Fin δ → ℝ) (h : Fin δ) :
    (shiftSuperDiag δ *ᵥ S) h = if hh : h.val + 1 < δ then S ⟨h.val + 1, hh⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftSuperDiag_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hh
  · rw [Finset.sum_eq_single ⟨h.val + 1, hh⟩]
    · simp
    · exact fun c _ hc ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hc
    · exact fun hMem ↦ absurd (Finset.mem_univ _) hMem
  · exact Finset.sum_eq_zero fun c _ ↦
      have := c.isLt; ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hh

/-- Entrywise action of `cornerLastFirst δ` on a vector `S : Fin δ → ℝ`: picks out `S 0` at the
last hour `h.val + 1 = δ` and vanishes on all intra-day hours `h.val + 1 < δ`. -/
@[simp] theorem cornerLastFirst_mulVec_apply {δ : ℕ} (S : Fin δ → ℝ) (h : Fin δ) :
    (cornerLastFirst δ *ᵥ S) h =
      if h.val + 1 = δ then S ⟨0, Nat.zero_lt_of_lt h.isLt⟩ else 0 := by
  have hδ : 0 < δ := Nat.zero_lt_of_lt h.isLt
  simp only [Matrix.mulVec, dotProduct, cornerLastFirst_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hh
  · rw [Finset.sum_eq_single ⟨0, hδ⟩]
    · simp [hh]
    · exact fun c _ hc ↦ ite_eq_right_iff.mpr fun ⟨_, hc0⟩ ↦ absurd (Fin.ext hc0) hc
    · exact fun hMem ↦ absurd (Finset.mem_univ _) hMem
  · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun ⟨hh', _⟩ ↦ absurd hh' hh

/-- Intra-day action of the thermal storage coupling operator
`(shiftSuperDiag δ - (1 - L_Q) • 1) *ᵥ S_d + cornerLastFirst δ *ᵥ S_next` for `h.val + 1 < δ`,
yielding `S_d ⟨h.val + 1, hh⟩ - (1 - L_Q) * S_d h`. -/
theorem storageCoupling_intra {δ : ℕ} (L_Q : ℝ) (S_d S_next : Fin δ → ℝ)
    (h : Fin δ) (hh : h.val + 1 < δ) :
    (((shiftSuperDiag δ - (1 - L_Q) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ S_d) h +
      (cornerLastFirst δ *ᵥ S_next) h) = S_d ⟨h.val + 1, hh⟩ - (1 - L_Q) * S_d h := by
  have hne : h.val + 1 ≠ δ := by omega
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hh, hne]

/-- Midnight action of the thermal storage coupling operator
`(shiftSuperDiag δ - (1 - L_Q) • 1) *ᵥ S_d + cornerLastFirst δ *ᵥ S_next` at the final hour
`h.val + 1 = δ`, yielding `S_next 0 - (1 - L_Q) * S_d h`. -/
theorem storageCoupling_midnight {δ : ℕ} (L_Q : ℝ) (S_d S_next : Fin δ → ℝ)
    (h : Fin δ) (hh : h.val + 1 = δ) :
    (((shiftSuperDiag δ - (1 - L_Q) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ S_d) h +
      (cornerLastFirst δ *ᵥ S_next) h) =
      S_next ⟨0, Nat.zero_lt_of_lt h.isLt⟩ - (1 - L_Q) * S_d h := by
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hh]; ring

/-- Sum of `shiftSuperDiag δ *ᵥ S` over `Fin δ` equals `hatProfile S - S ⟨0, hδ⟩` for `0 < δ`. -/
theorem sum_shiftSuperDiag_mulVec {δ : ℕ} (hδ : 0 < δ) (S : Fin δ → ℝ) :
    ∑ h : Fin δ, (shiftSuperDiag δ *ᵥ S) h = hatProfile S - S ⟨0, hδ⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hδ.ne'
  rw [Fin.sum_univ_castSucc]
  have hInit : ∑ i : Fin m, (shiftSuperDiag (m + 1) *ᵥ S) i.castSucc = ∑ i : Fin m, S i.succ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftSuperDiag_mulVec_apply]; split_ifs with hh
    · rfl
    · exfalso; have := i.isLt; simp only [Fin.val_castSucc] at hh; omega
  have hLastVal : (shiftSuperDiag (m + 1) *ᵥ S) (Fin.last m) = 0 := by
    simp [shiftSuperDiag_mulVec_apply]
  have h0 : (⟨0, hδ⟩ : Fin (m + 1)) = 0 := rfl
  rw [hInit, hLastVal, add_zero, hatProfile_apply, Fin.sum_univ_succ, h0]; ring

/-- Telescoping column-sum identity: for `0 < δ`, summing
`(shiftSuperDiag δ - (1 - L_Q) • 1) *ᵥ S` over `Fin δ` yields `L_Q * hatProfile S - S ⟨0, hδ⟩`. -/
theorem sum_shiftSuperDiag_sub_one_sub_smul {δ : ℕ} (hδ : 0 < δ) (L_Q : ℝ) (S : Fin δ → ℝ) :
    ∑ h : Fin δ, ((shiftSuperDiag δ - (1 - L_Q) • (1 : Matrix (Fin δ) (Fin δ) ℝ)) *ᵥ S) h =
      L_Q * hatProfile S - S ⟨0, hδ⟩ := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_shiftSuperDiag_mulVec hδ S, ← hatProfile_apply]; ring

/-- Sum of `cornerLastFirst δ *ᵥ S` over `Fin δ` equals `S ⟨0, hδ⟩` for `0 < δ`. -/
theorem sum_cornerLastFirst_mulVec {δ : ℕ} (hδ : 0 < δ) (S : Fin δ → ℝ) :
    ∑ h : Fin δ, (cornerLastFirst δ *ᵥ S) h = S ⟨0, hδ⟩ := by
  rw [Finset.sum_eq_single ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩]
  · rw [cornerLastFirst_mulVec_apply]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by dsimp; omega) hnot
  · intro h _ hne; rw [cornerLastFirst_mulVec_apply]
    exact ite_eq_right_iff.mpr fun hh ↦ absurd (Fin.ext (by dsimp; omega)) hne
  · exact fun hMem ↦ absurd (Finset.mem_univ _) hMem

end CouplingMatrices

/-! ### Coarsened decision variables, full-horizon lifting, and coarsened objective -/

section LiftAndObj

/-- Decision-variable point for the daily-profile coarsened cogeneration MILPs over `D` days and
`M` months, with technology unit counts `unitCount` and profile pool sizes `Ko`, `Kp`, `Ku`, `Kq`,
`Kb`, and `Ks`. -/
@[ext]
structure CogenCoarsePoint (D M : ℕ) (unitCount : Tech → ℕ)
    (Ko Kp Ku Kq Kb Ks : ℕ) where
  /-- First-stage integer decision giving the number of installed units of technology `j`. -/
  y : Tech → ℤ
  /-- Monthly peak utility electricity purchase in month `m`. -/
  uMax : Fin M → ℝ
  /-- Binary profile-selection indicator for generation technology `j`, unit `i`, day `d`, and
  on/off profile `k`. -/
  xbar : (j : GenTech) → Fin (unitCount j.toTech) → Fin D → Fin Ko → ℝ
  /-- Continuous production-profile weight for generation technology `j`, unit `i`, day `d`,
  on/off profile `k`, and production profile `l`. -/
  pbar : (j : GenTech) → Fin (unitCount j.toTech) → Fin D → Fin Ko → Fin Kp → ℝ
  /-- Continuous utility electricity profile weight on day `d` for profile `k`. -/
  ubar : Fin D → Fin Ku → ℝ
  /-- Continuous battery storage profile weight on day `d` for profile `k`. -/
  bbar : Fin D → Fin Kb → ℝ
  /-- Continuous water tank thermal storage profile weight on day `d` for profile `k`. -/
  sbar : Fin D → Fin Ks → ℝ
  /-- Continuous boiler heat profile weight on day `d` for profile `k`. -/
  qbar : Fin D → Fin Kq → ℝ

variable {D δ M Ko Kp Ku Kq Kb Ks : ℕ}

/-- Reconstruct a full-horizon decision point `FullPoint (D * δ) M unitCount` from a coarsened
decision point `pt` and profile pool `Φ`, setting the auxiliary switching variables `w` to the
exact absolute unit transitions across `t.val + 1 < D * δ` and `0` at the final hour. -/
noncomputable def liftFullPoint {unitCount : Tech → ℕ}
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks) :
    FullPoint (D * δ) M unitCount :=
  let xLift : (j : GenTech) → Fin (unitCount j.toTech) → Fin (D * δ) → ℝ :=
    fun j i t ↦ ∑ k, pt.xbar j i (dayOfHour t) k * Φ.Xbar j k (intraHour t)
  { y := pt.y, uMax := pt.uMax, x := xLift
    b := fun t ↦ ∑ k, pt.bbar (dayOfHour t) k * Φ.Bbar k (intraHour t)
    bIO := fun t ↦ ∑ k, pt.bbar (dayOfHour t) k * Φ.BbarIO k (intraHour t)
    s := fun t ↦ ∑ k, pt.sbar (dayOfHour t) k * Φ.Sbar k (intraHour t)
    sOut := fun t ↦ ∑ k, pt.sbar (dayOfHour t) k * Φ.SbarOut k (intraHour t)
    pUnit := fun j i t ↦ ∑ k, ∑ l, pt.pbar j i (dayOfHour t) k l * Φ.Pbar j k l (intraHour t)
    q := fun t ↦ ∑ k, pt.qbar (dayOfHour t) k * Φ.Qbar k (intraHour t)
    u := fun t ↦ ∑ k, pt.ubar (dayOfHour t) k * Φ.Ubar k (intraHour t)
    w := fun j i t ↦
      if ht : t.val + 1 < D * δ then |xLift j i ⟨t.val + 1, ht⟩ - xLift j i t| else 0 }

section LiftSimp
variable {unitCount : Tech → ℕ} (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
  (pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks)

lemma liftFullPoint_def :
    liftFullPoint Φ pt =
      let xLift : (j : GenTech) → Fin (unitCount j.toTech) → Fin (D * δ) → ℝ :=
        fun j i t ↦ ∑ k, pt.xbar j i (dayOfHour t) k * Φ.Xbar j k (intraHour t)
      { y := pt.y, uMax := pt.uMax, x := xLift
        b := fun t ↦ ∑ k, pt.bbar (dayOfHour t) k * Φ.Bbar k (intraHour t)
        bIO := fun t ↦ ∑ k, pt.bbar (dayOfHour t) k * Φ.BbarIO k (intraHour t)
        s := fun t ↦ ∑ k, pt.sbar (dayOfHour t) k * Φ.Sbar k (intraHour t)
        sOut := fun t ↦ ∑ k, pt.sbar (dayOfHour t) k * Φ.SbarOut k (intraHour t)
        pUnit := fun j i t ↦
          ∑ k, ∑ l, pt.pbar j i (dayOfHour t) k l * Φ.Pbar j k l (intraHour t)
        q := fun t ↦ ∑ k, pt.qbar (dayOfHour t) k * Φ.Qbar k (intraHour t)
        u := fun t ↦ ∑ k, pt.ubar (dayOfHour t) k * Φ.Ubar k (intraHour t)
        w := fun j i t ↦
          if ht : t.val + 1 < D * δ then |xLift j i ⟨t.val + 1, ht⟩ - xLift j i t| else 0 } := rfl

@[simp, grind =] lemma liftFullPoint_y : (liftFullPoint Φ pt).y = pt.y := rfl

@[simp, grind =] lemma liftFullPoint_uMax : (liftFullPoint Φ pt).uMax = pt.uMax := rfl

@[simp, grind =] lemma liftFullPoint_b (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).b t = ∑ k, pt.bbar (dayOfHour t) k * Φ.Bbar k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_bIO (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).bIO t = ∑ k, pt.bbar (dayOfHour t) k * Φ.BbarIO k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_s (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).s t = ∑ k, pt.sbar (dayOfHour t) k * Φ.Sbar k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_sOut (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).sOut t = ∑ k, pt.sbar (dayOfHour t) k * Φ.SbarOut k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_pUnit (j : GenTech) (i : Fin (unitCount j.toTech))
    (t : Fin (D * δ)) : (liftFullPoint Φ pt).pUnit j i t =
      ∑ k, ∑ l, pt.pbar j i (dayOfHour t) k l * Φ.Pbar j k l (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_q (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).q t = ∑ k, pt.qbar (dayOfHour t) k * Φ.Qbar k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_u (t : Fin (D * δ)) :
    (liftFullPoint Φ pt).u t = ∑ k, pt.ubar (dayOfHour t) k * Φ.Ubar k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_x (j : GenTech) (i : Fin (unitCount j.toTech))
    (t : Fin (D * δ)) : (liftFullPoint Φ pt).x j i t =
      ∑ k, pt.xbar j i (dayOfHour t) k * Φ.Xbar j k (intraHour t) := rfl

@[simp, grind =] lemma liftFullPoint_w (j : GenTech) (i : Fin (unitCount j.toTech))
    (t : Fin (D * δ)) : (liftFullPoint Φ pt).w j i t =
      if ht : t.val + 1 < D * δ then
        |(liftFullPoint Φ pt).x j i ⟨t.val + 1, ht⟩ - (liftFullPoint Φ pt).x j i t|
      else 0 := rfl

end LiftSimp

/-- Discounted lifetime cost objective for a coarsened cogeneration decision point `pt` under
parameters `P` and profile pool `Φ`, evaluating first-stage capital cost, monthly peak demand
charges, and discounted daily profile generation, intra-day switching, gas, and electricity
costs. Note that the displayed objectives of `(C.23)` (`SemiCoarseModel.tex:5-11`) and `(D.24)`
(`CoarseModel.tex:5-11`) omit the hourly gas and electricity price weights $G_t, P_t$ from the
objective of `(A.22)` (`FullModel.tex:44-48`) and repeat $d$ across the inner switching, boiler
heat, and utility electricity sums; `cogenCoarseObj` uses the intended price-weighted objective
consistent with `(A.22)`. -/
noncomputable def cogenCoarseObj (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) : ℝ :=
  ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
    (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
      (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
        ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
          (∑ j : GenTech,
              (P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
                ∑ i, P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
            P.gasPrice (hourOfDay d h) * ∑ k, pt.qbar d k * Φ.Qbar k h +
            P.elecPrice (hourOfDay d h) * ∑ k, pt.ubar d k * Φ.Ubar k h))

lemma cogenCoarseObj_def (P : FullParams (D * δ) M) (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    cogenCoarseObj P Φ pt = ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
      (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
        (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
          ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
            (∑ j : GenTech, (P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
              ∑ i, P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
              P.gasPrice (hourOfDay d h) * ∑ k, pt.qbar d k * Φ.Qbar k h +
              P.elecPrice (hourOfDay d h) * ∑ k, pt.ubar d k * Φ.Ubar k h)) := rfl

@[simp, grind =] lemma cogenCoarseObj_apply (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks) :
    cogenCoarseObj P Φ pt = ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
      (P.lifetimeHours / ((D * δ : ℕ) : ℝ)) *
        (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
          ∑ d : Fin D, ∑ h : Fin δ, Ybar P d h *
            (∑ j : GenTech, (P.omCost j * ∑ i, ∑ k, ∑ l, pt.pbar j i d k l * Φ.Pbar j k l h +
              ∑ i, P.switchCost j * ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h) +
              P.gasPrice (hourOfDay d h) * ∑ k, pt.qbar d k * Φ.Qbar k h +
              P.elecPrice (hourOfDay d h) * ∑ k, pt.ubar d k * Φ.Ubar k h)) := rfl

private lemma binary_vec_sum_le_one_cases {K : ℕ} {v : Fin K → ℝ}
    (hBin : ∀ k, IsBinary (v k)) (hSum : ∑ k, v k ≤ 1) :
    (∀ k, v k = 0) ∨ ∃ k₀, v k₀ = 1 ∧ ∀ k ≠ k₀, v k = 0 := by
  by_cases hAllZero : ∀ k, v k = 0
  · exact Or.inl hAllZero
  · push Not at hAllZero; rcases hAllZero with ⟨k₀, hk₀Ne⟩
    refine Or.inr ⟨k₀, (hBin k₀).resolve_left hk₀Ne,
      fun k hkNe ↦ (hBin k).resolve_right fun hk1 ↦ ?_⟩
    have hSub : ({k₀, k} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hTwo : (2 : ℝ) ≤ ∑ k', v k' := calc
      (2 : ℝ) = v k₀ + v k := by linarith [(hBin k₀).resolve_left hk₀Ne]
      _ = ∑ k' ∈ ({k₀, k} : Finset (Fin K)), v k' := (Finset.sum_pair hkNe.symm).symm
      _ ≤ ∑ k' : Fin K, v k' :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun k' _ _ ↦ (hBin k').nonneg
    linarith

/-- If every on/off profile `Φ.Xbar j k` is a binary vector and for each `(j, i, d)` the selection
indicators `pt.xbar j i d k` are binary and sum to at most `1`, then every lifted unit on/off
indicator `(liftFullPoint Φ pt).x j i t` is binary. -/
theorem liftFullPoint_x_isBinary {unitCount : Tech → ℕ}
    {Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks}
    {pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks}
    (hXbar : ∀ j k, IsBinaryVec (Φ.Xbar j k))
    (hxBin : ∀ j i d k, IsBinary (pt.xbar j i d k))
    (hxSum : ∀ j i d, ∑ k, pt.xbar j i d k ≤ 1)
    (j : GenTech) (i : Fin (unitCount j.toTech)) (t : Fin (D * δ)) :
    IsBinary ((liftFullPoint Φ pt).x j i t) := by
  rw [liftFullPoint_x]
  rcases binary_vec_sum_le_one_cases (hxBin j i (dayOfHour t)) (hxSum j i (dayOfHour t)) with
    hZero | ⟨k₀, hk₀, hkOther⟩
  · simp only [hZero, zero_mul, Finset.sum_const_zero]; exact isBinary_zero
  · rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hkOther k hk])
      (fun hMem ↦ absurd (Finset.mem_univ _) hMem), hk₀, one_mul]
    exact isBinaryVec_iff.mp (hXbar j k₀) (intraHour t)

private lemma switchProfile_sum_le_lift_w {unitCount : Tech → ℕ}
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M unitCount Ko Kp Ku Kq Kb Ks)
    (j : GenTech) (i : Fin (unitCount j.toTech)) (d : Fin D) (h : Fin δ)
    (hxBin : ∀ k, IsBinary (pt.xbar j i d k)) (hxSum : ∑ k, pt.xbar j i d k ≤ 1) :
    ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h ≤
      (liftFullPoint Φ pt).w j i (hourOfDay d h) := by
  by_cases hh : h.val + 1 < δ
  · have ht : (hourOfDay d h).val + 1 < D * δ := calc
      d.val * δ + h.val + 1 < d.val * δ + δ := by omega
      _ = (d.val + 1) * δ := by ring
      _ ≤ D * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt d.isLt)
    rw [liftFullPoint_w]; split_ifs; rw [hourOfDay_succ_intra d h hh ht]
    simp only [liftFullPoint_x, dayOfHour_hourOfDay, intraHour_hourOfDay, switchProfile_apply]
    have hSw : ∀ k, (if hh0 : h.val + 1 < δ then
        |Φ.Xbar j k ⟨h.val + 1, hh0⟩ - Φ.Xbar j k h| else 0) =
        |Φ.Xbar j k ⟨h.val + 1, hh⟩ - Φ.Xbar j k h| := fun _ ↦ by split_ifs; rfl
    simp_rw [hSw]
    rcases binary_vec_sum_le_one_cases hxBin hxSum with hAllZero | ⟨k₀, hk₀One, hkOther⟩
    · simp [hAllZero]
    · have hSingle (f : Fin Ko → ℝ) : ∑ k, pt.xbar j i d k * f k = f k₀ := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hkOther k hk])
          (fun hMem ↦ absurd (Finset.mem_univ _) hMem), hk₀One, one_mul]
      rw [hSingle, hSingle, hSingle]
  · have hZero : ∑ k, pt.xbar j i d k * switchProfile (Φ.Xbar j k) h = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [switchProfile_apply]; split_ifs; simp
    rw [hZero, liftFullPoint_w]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl

/-- When `0 ≤ P.lifetimeHours`, `0 ≤ P.discountFactor`, `∀ j, 0 ≤ P.switchCost j`, and the
profile-selection indicators `pt.xbar j i d k` are binary with sum at most `1` on each day, the
coarsened objective `cogenCoarseObj P Φ pt` is bounded above by the full objective
`P.obj (liftFullPoint Φ pt)`. -/
theorem cogenCoarseObj_le_obj_liftFullPoint (P : FullParams (D * δ) M)
    (Φ : CogenProfiles δ Ko Kp Ku Kq Kb Ks)
    (pt : CogenCoarsePoint D M P.unitCount Ko Kp Ku Kq Kb Ks)
    (hH : 0 ≤ P.lifetimeHours) (hY : 0 ≤ P.discountFactor)
    (hW : ∀ j, 0 ≤ P.switchCost j)
    (hxBin : ∀ j i d k, IsBinary (pt.xbar j i d k))
    (hxSum : ∀ j i d, ∑ k, pt.xbar j i d k ≤ 1) :
    cogenCoarseObj P Φ pt ≤ P.obj (liftFullPoint Φ pt) := by
  rw [cogenCoarseObj_def, FullParams.obj_apply, sum_hours_eq_sum_days_hours]
  simp only [liftFullPoint_y, liftFullPoint_uMax, add_le_add_iff_left]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun d _ ↦
    Finset.sum_le_sum fun h _ ↦ ?_) _) (div_nonneg hH (Nat.cast_nonneg _))
  rw [Ybar_apply]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hY _)
  simp only [FullPoint.pTotal_apply, liftFullPoint_pUnit, liftFullPoint_q, liftFullPoint_u,
    dayOfHour_hourOfDay, intraHour_hourOfDay]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun j _ ↦ add_le_add le_rfl
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (switchProfile_sum_le_lift_w Φ pt j i d h (hxBin j i d) (hxSum j i d)) (hW j))) le_rfl) le_rfl

end LiftAndObj

end Cogeneration

end Papers.arxiv_1504_04589
