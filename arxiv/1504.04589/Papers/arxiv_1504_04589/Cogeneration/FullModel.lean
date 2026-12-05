module

public import Papers.arxiv_1504_04589.TwoLevel.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Full Cogeneration MILP Model (`arXiv:1504.04589v1`, Appendix A)

Formalization of the full two-stage mixed-integer linear programming (MILP) model for building
cogeneration from F. Lin, S. Leyffer, and T. Munson (`arXiv:1504.04589v1`, Section 3.1 and
Appendix A), including the five technology types, investment and operational decision variables,
the full objective function and constraints `(A.22a)`–`(A.22p)`, the proof that switching
variables $w_{ijt}$ automatically take binary values at any optimal solution under positive
discounting and switching costs, the moving-horizon parameter-window restriction, and an
intended-domain non-vacuity witness.

## Main declarations

In `namespace Papers.arxiv_1504_04589.Cogeneration`:

- **Technology index sets**: `Tech`, `GenTech`, `GenTech.toTech`, `GenTech.toTech_injective`,
  `card_tech`, `card_genTech`.
- **Parameters, points, objective, and feasibility**: `FullParams`, `FullPoint`,
  `FullPoint.pTotal`, `FullParams.obj`, `FullParams.IsFeasible`, `FullParams.feasibleSet`.
- **Switching-variable tightening and optimality**: `isBinary_abs_sub_of_isBinary`,
  `FullParams.IsFeasible.abs_x_sub_le_w`, `FullParams.IsFeasible.pUnit_nonneg`,
  `FullParams.tightenSwitch`, `FullParams.isFeasible_tightenSwitch`,
  `FullParams.isBinary_tightenSwitch_w`, `FullParams.obj_tightenSwitch_le`,
  `FullParams.w_eq_tightenSwitch_of_isMinOn`, `FullParams.w_eq_abs_sub_of_isMinOn`,
  `FullParams.w_eq_zero_of_isMinOn`, `FullParams.isBinary_w_of_isMinOn`.
- **Moving-horizon window restriction & non-vacuity witness**: `FullParams.windowParams`,
  `FullParams.witnessParams`, `FullParams.witnessPoint`, `FullParams.witness_isFeasible`,
  `FullParams.witness_feasibleSet_nonempty`.
- **Canonical `MixedBinaryProgram` bridge**: `FullAuxPoint`, `FullPoint.toBinaryVec`,
  `FullPoint.toAux`, `FullPoint.ofBinaryAux`, `FullParams.IsLinearAndIntFeasible`,
  `fullCogenMixedBinaryProgram`, `FullParams.isFeasible_iff_isMIPFeasible`.

## Source correspondence

- `FullModel.tex`:
  - Index sets $\mathcal{J}$ (`Tech`) and $\mathcal{J}_g$ (`GenTech`), lines 5–7.
  - Parameters and decision variables, lines 9–35.
  - Objective and constraints `(A.22a)`–`(A.22p)` (`\label{eqn.model}`), `\label{eqn.int}`,
    `\label{eqn.PowerDemand}`, `\label{eqn.powergen}`, `\label{eqn.OnOff}`, `\label{eqn.symbrk}`,
    `\label{eqn.switching}`, `\label{eqn.maxpower}`, `\label{eqn.battery}`,
    `\label{eqn.batteryboundary}`, `\label{eqn.batterybnd}`, `\label{eqn.HeatDemand}`,
    `\label{eqn.storage}`, `\label{eqn.heatbnd}`, `\label{eqn.storbnd}`, `\label{eqn.boilbnd}`,
    `\label{eqn.positive}`, lines 42–76.
  - Switching-variable binary property at optimality, line 18.
- `cogen.tex`:
  - Moving-horizon time-window restriction (`\label{alg.movinghorizon}`, lines 69–86).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

namespace Cogeneration

/-! ### Technology index types -/

section TechnologyIndices

/-- The five building cogeneration technology types: batteries (`batt`), boilers (`boil`),
combined heat and power solid-oxide fuel cells (`chp`), power-only solid-oxide fuel cells (`pow`),
and water tank thermal storage (`stor`). -/
inductive Tech : Type
  | batt
  | boil
  | chp
  | pow
  | stor
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `Tech` enumerating its five constructors. -/
instance : Fintype Tech where
  elems := ⟨Multiset.ofList [.batt, .boil, .chp, .pow, .stor], by decide⟩
  complete x := by cases x <;> simp

/-- The two generation technology types requiring unit-level on/off decisions: combined heat and
power solid-oxide fuel cells (`chp`) and power-only solid-oxide fuel cells (`pow`). -/
inductive GenTech : Type
  | chp
  | pow
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `GenTech` enumerating its two constructors. -/
instance : Fintype GenTech where
  elems := ⟨Multiset.ofList [.chp, .pow], by decide⟩
  complete x := by cases x <;> simp

/-- Canonical embedding of generation technologies `GenTech` into all technologies `Tech`. -/
def GenTech.toTech : GenTech → Tech
  | .chp => .chp
  | .pow => .pow

@[simp] lemma GenTech.toTech_chp : GenTech.toTech .chp = .chp := rfl
@[simp] lemma GenTech.toTech_pow : GenTech.toTech .pow = .pow := rfl

/-- The embedding `GenTech.toTech : GenTech → Tech` is injective. -/
theorem GenTech.toTech_injective : Function.Injective GenTech.toTech := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

@[simp] lemma GenTech.toTech_inj {a b : GenTech} : a.toTech = b.toTech ↔ a = b :=
  GenTech.toTech_injective.eq_iff

/-- There are five cogeneration technology types in `Tech`. -/
theorem card_tech : Fintype.card Tech = 5 := rfl

/-- There are two generation technology types in `GenTech`. -/
theorem card_genTech : Fintype.card GenTech = 2 := rfl

/-- Sum over `Tech` expanded into its five technology components. -/
theorem sum_tech {α : Type*} [AddCommMonoid α] (f : Tech → α) :
    ∑ j : Tech, f j = f .batt + f .boil + f .chp + f .pow + f .stor := by
  change (Multiset.map f (Multiset.ofList [.batt, .boil, .chp, .pow, .stor])).sum = _
  simp [add_assoc]

/-- Sum over `GenTech` expanded into its two generation technology components. -/
theorem sum_genTech {α : Type*} [AddCommMonoid α] (f : GenTech → α) :
    ∑ j : GenTech, f j = f .chp + f .pow := by
  change (Multiset.map f (Multiset.ofList [.chp, .pow])).sum = _
  simp

end TechnologyIndices

/-! ### Full MILP parameters, decision variables, objective, and feasibility -/

section ModelDefinition

/-- Parameters for the full building cogeneration MILP over a horizon of `T` hours and `M`
months. -/
@[ext]
structure FullParams (T M : ℕ) where
  /-- Maximum number of identical purchasable units of technology `j`. -/
  unitCount : Tech → ℕ
  /-- Capital and installation cost per unit of technology `j`. -/
  capCost : Tech → ℝ
  /-- Technology lifetime in hours. -/
  lifetimeHours : ℝ
  /-- Hourly discount factor. -/
  discountFactor : ℝ
  /-- Operation and maintenance cost per unit of power for generation technology `j`. -/
  omCost : GenTech → ℝ
  /-- Electricity purchase price in hour `t`. -/
  elecPrice : Fin T → ℝ
  /-- Natural gas price in hour `t`. -/
  gasPrice : Fin T → ℝ
  /-- Peak demand charge for utility power in month `m`. -/
  peakPrice : Fin M → ℝ
  /-- One-based month-end hour exponent in the monthly peak-charge discount factor. -/
  monthEndHour : Fin M → ℕ
  /-- Set of hours belonging to month `m`. -/
  monthHours : Fin M → Finset (Fin T)
  /-- Switching cost for turning a unit of generation technology `j` on or off. -/
  switchCost : GenTech → ℝ
  /-- Thermal capacity per unit of technology `j` (used for water tank storage `stor` and boilers
  `boil`). -/
  thermalCap : Tech → ℝ
  /-- Power storage capacity per battery unit. -/
  battCap : ℝ
  /-- Electricity demand in hour `t`. -/
  powerDemand : Fin T → ℝ
  /-- Heating demand in hour `t`. -/
  heatDemand : Fin T → ℝ
  /-- Minimum power output of an active unit of generation technology `j`. -/
  minPower : GenTech → ℝ
  /-- Maximum power output of an active unit of generation technology `j`. -/
  maxPower : GenTech → ℝ
  /-- Power efficiency of generation technology `j`. -/
  powerEff : GenTech → ℝ
  /-- Thermal efficiency of generation technology `j`. -/
  thermalEff : GenTech → ℝ
  /-- Average hourly power loss fraction in battery storage. -/
  battLoss : ℝ
  /-- Average hourly heat loss fraction in water tank thermal storage. -/
  heatLoss : ℝ

/-- Decision-variable point for the full cogeneration MILP with `T` hours, `M` months, and
unit counts `unitCount`. -/
@[ext]
structure FullPoint (T M : ℕ) (unitCount : Tech → ℕ) where
  /-- First-stage integer decision giving the number of installed units of technology `j`. -/
  y : Tech → ℤ
  /-- Battery energy storage level in hour `t`. -/
  b : Fin T → ℝ
  /-- Net battery power input/output in hour `t`. -/
  bIO : Fin T → ℝ
  /-- Water tank thermal storage level in hour `t`. -/
  s : Fin T → ℝ
  /-- Water tank heat discharge in hour `t`. -/
  sOut : Fin T → ℝ
  /-- Power output of unit `i` of generation technology `j` in hour `t`. -/
  pUnit : (j : GenTech) → Fin (unitCount j.toTech) → Fin T → ℝ
  /-- Boiler heat output in hour `t`. -/
  q : Fin T → ℝ
  /-- Utility electricity purchase in hour `t`. -/
  u : Fin T → ℝ
  /-- Monthly peak utility electricity purchase in month `m`. -/
  uMax : Fin M → ℝ
  /-- Unit on/off indicator for unit `i` of generation technology `j` in hour `t`. -/
  x : (j : GenTech) → Fin (unitCount j.toTech) → Fin T → ℝ
  /-- Unit switching variable for unit `i` of generation technology `j` between hours `t` and
  `t + 1`. -/
  w : (j : GenTech) → Fin (unitCount j.toTech) → Fin T → ℝ

section PointOps
variable {T M : ℕ} {unitCount : Tech → ℕ}

/-- Total power output `∑ i, pt.pUnit j i t` of generation technology `j` in hour `t`. -/
def FullPoint.pTotal (pt : FullPoint T M unitCount) (j : GenTech) (t : Fin T) : ℝ :=
  ∑ i, pt.pUnit j i t

lemma FullPoint.pTotal_def (pt : FullPoint T M unitCount) (j : GenTech) (t : Fin T) :
    pt.pTotal j t = ∑ i, pt.pUnit j i t := rfl

@[simp, grind =]
lemma FullPoint.pTotal_apply (pt : FullPoint T M unitCount) (j : GenTech) (t : Fin T) :
    pt.pTotal j t = ∑ i, pt.pUnit j i t := rfl

end PointOps

section ObjectiveAndFeasibility
variable {T M : ℕ}

/-- Total discounted lifetime cost objective of the full cogeneration MILP, combining first-stage
capital cost with lifetime-scaled discounted monthly peak demand charges and hourly generation,
switching, gas, and utility electricity costs. -/
noncomputable def FullParams.obj (P : FullParams T M) (pt : FullPoint T M P.unitCount) : ℝ :=
  ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
    (P.lifetimeHours / (T : ℝ)) *
      (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
        ∑ t : Fin T, P.discountFactor ^ (t.val + 1) *
          (∑ j : GenTech, (P.omCost j * pt.pTotal j t + ∑ i, P.switchCost j * pt.w j i t) +
            P.gasPrice t * pt.q t + P.elecPrice t * pt.u t))

lemma FullParams.obj_def (P : FullParams T M) (pt : FullPoint T M P.unitCount) :
    P.obj pt =
      ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
        (P.lifetimeHours / (T : ℝ)) *
          (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
            ∑ t : Fin T, P.discountFactor ^ (t.val + 1) *
              (∑ j : GenTech, (P.omCost j * pt.pTotal j t + ∑ i, P.switchCost j * pt.w j i t) +
                P.gasPrice t * pt.q t + P.elecPrice t * pt.u t)) := rfl

@[simp, grind =]
lemma FullParams.obj_apply (P : FullParams T M) (pt : FullPoint T M P.unitCount) :
    P.obj pt =
      ∑ j : Tech, P.capCost j * (pt.y j : ℝ) +
        (P.lifetimeHours / (T : ℝ)) *
          (∑ m : Fin M, P.discountFactor ^ P.monthEndHour m * P.peakPrice m * pt.uMax m +
            ∑ t : Fin T, P.discountFactor ^ (t.val + 1) *
              (∑ j : GenTech, (P.omCost j * pt.pTotal j t + ∑ i, P.switchCost j * pt.w j i t) +
                P.gasPrice t * pt.q t + P.elecPrice t * pt.u t)) := rfl

/-- Feasibility predicate for the full cogeneration MILP, combining first-stage integer capacity
bounds, hourly power and heat demand balances, unit generation and binary on/off constraints,
unit symmetry breaking, switching difference and unit-interval bounds, monthly peak utility demand
caps, battery and thermal storage dynamics with periodic boundary conditions and capacity limits,
boiler capacity limits, and variable nonnegativity. -/
def FullParams.IsFeasible (P : FullParams T M) (pt : FullPoint T M P.unitCount) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
  (∀ j i t, P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧
    pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
  ((∀ j i t, IsBinary (pt.x j i t)) ∧ (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ))) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
    pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
  ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
    pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
      pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
    (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ (∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m)) ∧
  (∀ (t : Fin T) (ht : t.val + 1 < T),
    pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
  (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
  (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
  (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
  (∀ (t : Fin T) (ht : t.val + 1 < T),
    pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
      (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
  (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
  (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
  (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
  (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
    0 ≤ pt.sOut t ∧ 0 ≤ pt.u t)

lemma FullParams.isFeasible_def (P : FullParams T M) (pt : FullPoint T M P.unitCount) :
    P.IsFeasible pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
      (∀ j i t, P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧
        pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
      ((∀ j i t, IsBinary (pt.x j i t)) ∧ (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ))) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
        pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
      ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
        pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
          pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
        (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ (∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m)) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
      (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
          (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
      (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
        0 ≤ pt.sOut t ∧ 0 ≤ pt.u t)) := rfl

@[simp, grind =]
lemma FullParams.isFeasible_iff {P : FullParams T M} {pt : FullPoint T M P.unitCount} :
    P.IsFeasible pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
      (∀ j i t, P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧
        pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
      ((∀ j i t, IsBinary (pt.x j i t)) ∧ (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ))) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
        pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
      ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
        pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
          pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
        (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ (∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m)) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
      (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
          (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
      (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
        0 ≤ pt.sOut t ∧ 0 ≤ pt.u t) := Iff.rfl

/-- The feasible set `{pt | P.IsFeasible pt}` of the full cogeneration MILP. -/
def FullParams.feasibleSet (P : FullParams T M) : Set (FullPoint T M P.unitCount) :=
  {pt | P.IsFeasible pt}

lemma FullParams.feasibleSet_def (P : FullParams T M) :
    P.feasibleSet = {pt | P.IsFeasible pt} := rfl

@[simp, grind =]
lemma FullParams.mem_feasibleSet_iff {P : FullParams T M} {pt : FullPoint T M P.unitCount} :
    pt ∈ P.feasibleSet ↔ P.IsFeasible pt := Iff.rfl

end ObjectiveAndFeasibility

end ModelDefinition

/-! ### Projection lemmas for `FullParams.IsFeasible` -/

section FeasibleProjections
variable {T M : ℕ} {P : FullParams T M} {pt : FullPoint T M P.unitCount}

/-- First-stage integer capacity bounds `0 ≤ pt.y j ≤ P.unitCount j` of a feasible point. -/
theorem FullParams.IsFeasible.y_bounds (h : P.IsFeasible pt) (j : Tech) :
    0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ) :=
  h.1 j

/-- Hourly electricity demand satisfaction of a feasible point. -/
theorem FullParams.IsFeasible.powerDemand_le (h : P.IsFeasible pt) (t : Fin T) :
    P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t :=
  h.2.1 t

/-- Unit-level minimum and maximum power output bounds of a feasible point. -/
theorem FullParams.IsFeasible.pUnit_bounds (h : P.IsFeasible pt)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧
      pt.pUnit j i t ≤ P.maxPower j * pt.x j i t :=
  h.2.2.1 j i t

/-- Unit on/off indicator binarity `IsBinary (pt.x j i t)` of a feasible point. -/
theorem FullParams.IsFeasible.x_isBinary (h : P.IsFeasible pt)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    IsBinary (pt.x j i t) :=
  h.2.2.2.1.1 j i t

/-- Vector form of unit on/off indicator binarity `IsBinaryVec (pt.x j i)` for a feasible point. -/
theorem FullParams.IsFeasible.x_isBinaryVec (h : P.IsFeasible pt)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) :
    IsBinaryVec (pt.x j i) :=
  fun t ↦ h.x_isBinary j i t

/-- Active unit count bound `∑ i, pt.x j i t ≤ pt.y j.toTech` of a feasible point. -/
theorem FullParams.IsFeasible.sum_x_le (h : P.IsFeasible pt) (j : GenTech) (t : Fin T) :
    ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ) :=
  h.2.2.2.1.2 j t

/-- Symmetry-breaking ordering across identical units of a feasible point. -/
theorem FullParams.IsFeasible.x_symbrk (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) (t : Fin T) :
    pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t :=
  h.2.2.2.2.1 j i hi t

/-- Signed switching difference inequalities bounding consecutive changes in `pt.x j i` by
`pt.w j i t` for a feasible point. -/
theorem FullParams.IsFeasible.switching_sub (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (t : Fin T) (ht : t.val + 1 < T) :
    pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
      pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t :=
  h.2.2.2.2.2.1.1 j i t ht

/-- Unit-interval bounds `0 ≤ pt.w j i t ≤ 1` on switching variables of a feasible point. -/
theorem FullParams.IsFeasible.w_mem_Icc (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1 :=
  h.2.2.2.2.2.1.2 j i t

/-- Vector unit-interval bound `IsUnitIntervalVec (pt.w j i)` on switching variables of a feasible
point. -/
theorem FullParams.IsFeasible.w_isUnitIntervalVec (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    IsUnitIntervalVec (pt.w j i) :=
  fun t ↦ h.w_mem_Icc j i t

/-- Nonnegativity `0 ≤ pt.uMax m` of the monthly peak utility electricity purchase for a feasible
point. -/
theorem FullParams.IsFeasible.uMax_nonneg (h : P.IsFeasible pt) (m : Fin M) :
    0 ≤ pt.uMax m :=
  h.2.2.2.2.2.2.1.1 m

/-- Nonnegativity and monthly peak upper bound `0 ≤ pt.u t ≤ pt.uMax m` for hours
`t ∈ P.monthHours m` of a feasible point. -/
theorem FullParams.IsFeasible.u_le_uMax (h : P.IsFeasible pt) (m : Fin M)
    {t : Fin T} (ht : t ∈ P.monthHours m) :
    0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m :=
  h.2.2.2.2.2.2.1.2 m t ht

/-- Hourly battery energy storage balance of a feasible point. -/
theorem FullParams.IsFeasible.battery_step (h : P.IsFeasible pt) (t : Fin T) (ht : t.val + 1 < T) :
    pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t :=
  h.2.2.2.2.2.2.2.1 t ht

/-- Periodic boundary equality equating initial and terminal battery storage levels of a feasible
point when `0 < T`. -/
theorem FullParams.IsFeasible.battery_boundary (h : P.IsFeasible pt) (hT : 0 < T) :
    pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ :=
  h.2.2.2.2.2.2.2.2.1 hT

/-- Nonnegativity and battery capacity upper bound `0 ≤ pt.b t ≤ P.battCap * pt.y .batt` of a
feasible point. -/
theorem FullParams.IsFeasible.b_bounds (h : P.IsFeasible pt) (t : Fin T) :
    0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ) :=
  h.2.2.2.2.2.2.2.2.2.1 t

/-- Hourly heating demand satisfaction `P.heatDemand t ≤ pt.sOut t + pt.q t` of a feasible
point. -/
theorem FullParams.IsFeasible.heatDemand_le (h : P.IsFeasible pt) (t : Fin T) :
    P.heatDemand t ≤ pt.sOut t + pt.q t :=
  h.2.2.2.2.2.2.2.2.2.2.1 t

/-- Hourly water tank thermal storage balance inequality of a feasible point. -/
theorem FullParams.IsFeasible.storage_step (h : P.IsFeasible pt) (t : Fin T) (ht : t.val + 1 < T) :
    pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
      (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Periodic boundary equality equating initial and terminal water tank thermal storage levels of a
feasible point when `0 < T`. -/
theorem FullParams.IsFeasible.heat_boundary (h : P.IsFeasible pt) (hT : 0 < T) :
    pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 hT

/-- Water tank heat discharge bound `pt.sOut t ≤ pt.s t` and storage capacity bound
`pt.s t ≤ P.thermalCap .stor * pt.y .stor` of a feasible point. -/
theorem FullParams.IsFeasible.s_bounds (h : P.IsFeasible pt) (t : Fin T) :
    pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t

/-- Boiler heat output capacity bound `pt.q t ≤ P.thermalCap .boil * pt.y .boil` of a feasible
point. -/
theorem FullParams.IsFeasible.q_le_cap (h : P.IsFeasible pt) (t : Fin T) :
    pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t

/-- Hourly nonnegativity of battery storage, total generation power, boiler heat, thermal storage,
thermal discharge, and utility electricity purchase for a feasible point. -/
theorem FullParams.IsFeasible.nonneg_vars (h : P.IsFeasible pt) (t : Fin T) :
    0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
      0 ≤ pt.sOut t ∧ 0 ≤ pt.u t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t

end FeasibleProjections

/-! ### Switching-variable properties and binary-at-optimum theorem -/

section SwitchingOptimality

/-- The absolute difference `|a - b|` of two binary scalars `a, b ∈ {0, 1}` is binary. -/
theorem isBinary_abs_sub_of_isBinary {a b : ℝ} (ha : IsBinary a) (hb : IsBinary b) :
    IsBinary |a - b| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

section WithParams
variable {T M : ℕ} {P : FullParams T M} {pt : FullPoint T M P.unitCount}

/-- Any feasible point satisfies `|pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| ≤ pt.w j i t` for all
`t.val + 1 < T`. -/
theorem FullParams.IsFeasible.abs_x_sub_le_w (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (t : Fin T) (ht : t.val + 1 < T) :
    |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| ≤ pt.w j i t :=
  abs_sub_le_iff.mpr (h.switching_sub j i t ht)

/-- When `0 ≤ P.minPower j`, any feasible point has nonnegative unit-level power generation
`0 ≤ pt.pUnit j i t`. -/
theorem FullParams.IsFeasible.pUnit_nonneg (h : P.IsFeasible pt) {j : GenTech}
    (hMin : 0 ≤ P.minPower j) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    0 ≤ pt.pUnit j i t :=
  le_trans (mul_nonneg hMin (h.x_isBinary j i t).nonneg) (h.pUnit_bounds j i t).1

end WithParams

section TightenSwitch
variable {T M : ℕ} (P : FullParams T M) (pt : FullPoint T M P.unitCount)

/-- Replace the switching variables `pt.w j i t` by their tightest feasible values
`|pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t|` for `t.val + 1 < T` and `0` at the final hour
`t.val + 1 = T`, leaving all other variables unchanged. -/
noncomputable def FullParams.tightenSwitch : FullPoint T M P.unitCount where
  y := pt.y
  b := pt.b
  bIO := pt.bIO
  s := pt.s
  sOut := pt.sOut
  pUnit := pt.pUnit
  q := pt.q
  u := pt.u
  uMax := pt.uMax
  x := pt.x
  w := fun j i t ↦ if ht : t.val + 1 < T then |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| else 0

lemma FullParams.tightenSwitch_def :
    P.tightenSwitch pt =
      { y := pt.y, b := pt.b, bIO := pt.bIO, s := pt.s, sOut := pt.sOut,
        pUnit := pt.pUnit, q := pt.q, u := pt.u, uMax := pt.uMax, x := pt.x,
        w := fun j i t ↦
          if ht : t.val + 1 < T then |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| else 0 } := rfl

@[simp, grind =] lemma FullParams.tightenSwitch_y : (P.tightenSwitch pt).y = pt.y := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_b : (P.tightenSwitch pt).b = pt.b := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_bIO : (P.tightenSwitch pt).bIO = pt.bIO := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_s : (P.tightenSwitch pt).s = pt.s := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_sOut : (P.tightenSwitch pt).sOut = pt.sOut := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_pUnit : (P.tightenSwitch pt).pUnit = pt.pUnit := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_q : (P.tightenSwitch pt).q = pt.q := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_u : (P.tightenSwitch pt).u = pt.u := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_uMax : (P.tightenSwitch pt).uMax = pt.uMax := rfl
@[simp, grind =] lemma FullParams.tightenSwitch_x : (P.tightenSwitch pt).x = pt.x := rfl

@[simp, grind =]
lemma FullParams.tightenSwitch_w (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    (P.tightenSwitch pt).w j i t =
      if ht : t.val + 1 < T then |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| else 0 := rfl

lemma FullParams.tightenSwitch_pTotal (j : GenTech) (t : Fin T) :
    (P.tightenSwitch pt).pTotal j t = pt.pTotal j t := rfl

private lemma obj_sub_obj_tightenSwitch :
    P.obj pt - P.obj (P.tightenSwitch pt) =
      (P.lifetimeHours / (T : ℝ)) * ∑ t : Fin T, P.discountFactor ^ (t.val + 1) *
        ∑ j : GenTech, ∑ i : Fin (P.unitCount j.toTech),
          P.switchCost j * (pt.w j i t - (P.tightenSwitch pt).w j i t) := by
  simp only [FullParams.obj_apply, FullParams.tightenSwitch_y, FullParams.tightenSwitch_uMax,
    FullParams.tightenSwitch_pTotal, FullParams.tightenSwitch_q, FullParams.tightenSwitch_u]
  rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

end TightenSwitch

section TightenSwitchTheorems
variable {T M : ℕ} {P : FullParams T M} {pt : FullPoint T M P.unitCount}

/-- Every switching variable of `P.tightenSwitch pt` is binary whenever `pt` is feasible. -/
theorem FullParams.isBinary_tightenSwitch_w (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    IsBinary ((P.tightenSwitch pt).w j i t) := by
  rw [FullParams.tightenSwitch_w]
  split_ifs with ht
  · exact isBinary_abs_sub_of_isBinary (h.x_isBinary j i ⟨t.val + 1, ht⟩) (h.x_isBinary j i t)
  · exact isBinary_zero

/-- Vector form of `FullParams.isBinary_tightenSwitch_w`. -/
theorem FullParams.isBinaryVec_tightenSwitch_w (h : P.IsFeasible pt) (j : GenTech)
    (i : Fin (P.unitCount j.toTech)) :
    IsBinaryVec ((P.tightenSwitch pt).w j i) :=
  fun t ↦ P.isBinary_tightenSwitch_w h j i t

/-- Tightening the switching variables preserves feasibility in the full cogeneration MILP. -/
theorem FullParams.isFeasible_tightenSwitch (h : P.IsFeasible pt) :
    P.IsFeasible (P.tightenSwitch pt) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ⟨fun j i t ht ↦ ?_, fun j i t ↦ ?_⟩,
    h.2.2.2.2.2.2⟩
  · simp only [FullParams.tightenSwitch_x, FullParams.tightenSwitch_w, ht, ↓reduceDIte]
    exact abs_sub_le_iff.mp le_rfl
  · exact (P.isBinary_tightenSwitch_w h j i t).mem_Icc

/-- Tightening the switching variables never increases the objective when `0 ≤ P.lifetimeHours`,
`0 ≤ P.discountFactor`, and `∀ j, 0 ≤ P.switchCost j`. -/
theorem FullParams.obj_tightenSwitch_le (h : P.IsFeasible pt) (hH : 0 ≤ P.lifetimeHours)
    (hY : 0 ≤ P.discountFactor) (hW : ∀ j, 0 ≤ P.switchCost j) :
    P.obj (P.tightenSwitch pt) ≤ P.obj pt := by
  rw [← sub_nonneg, obj_sub_obj_tightenSwitch]
  refine mul_nonneg (div_nonneg hH (Nat.cast_nonneg T)) ?_
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hY _) ?_
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  refine mul_nonneg (hW j) (sub_nonneg.mpr ?_)
  rw [FullParams.tightenSwitch_w]
  split_ifs with ht
  · exact h.abs_x_sub_le_w j i t ht
  · exact (h.w_mem_Icc j i t).1

/-- Under `0 < P.lifetimeHours`, `0 < T`, `0 < P.discountFactor`, and `∀ j, 0 < P.switchCost j`,
any feasible minimizer `pt` of `P.obj` on `P.feasibleSet` agrees with `P.tightenSwitch pt` on
every switching variable `w j i t`. -/
theorem FullParams.w_eq_tightenSwitch_of_isMinOn (hFeas : P.IsFeasible pt)
    (hMin : IsMinOn P.obj P.feasibleSet pt) (hH : 0 < P.lifetimeHours) (hT : 0 < T)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    pt.w j i t = (P.tightenSwitch pt).w j i t := by
  have hMinLe : P.obj pt ≤ P.obj (P.tightenSwitch pt) :=
    isMinOn_iff.mp hMin (P.tightenSwitch pt) (P.isFeasible_tightenSwitch hFeas)
  have hDiffNonpos : P.obj pt - P.obj (P.tightenSwitch pt) ≤ 0 := sub_nonpos.mpr hMinLe
  rw [obj_sub_obj_tightenSwitch] at hDiffNonpos
  have hFactorPos : 0 < P.lifetimeHours / (T : ℝ) := div_pos hH (Nat.cast_pos.mpr hT)
  have hWNonneg : ∀ j' i' t', (P.tightenSwitch pt).w j' i' t' ≤ pt.w j' i' t' := by
    intro j' i' t'
    rw [FullParams.tightenSwitch_w]
    split_ifs with ht'
    · exact hFeas.abs_x_sub_le_w j' i' t' ht'
    · exact (hFeas.w_mem_Icc j' i' t').1
  have hTermNonneg : ∀ t' : Fin T, 0 ≤ P.discountFactor ^ (t'.val + 1) *
      ∑ j' : GenTech, ∑ i' : Fin (P.unitCount j'.toTech),
        P.switchCost j' * (pt.w j' i' t' - (P.tightenSwitch pt).w j' i' t') := by
    intro t'
    refine mul_nonneg (pow_nonneg hY.le _) (Finset.sum_nonneg fun j' _ ↦
      Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hW j').le (sub_nonneg.mpr (hWNonneg j' i' t')))
  have hSumNonpos : ∑ t' : Fin T, P.discountFactor ^ (t'.val + 1) *
      ∑ j' : GenTech, ∑ i' : Fin (P.unitCount j'.toTech),
        P.switchCost j' * (pt.w j' i' t' - (P.tightenSwitch pt).w j' i' t') ≤ 0 :=
    nonpos_of_mul_nonpos_right hDiffNonpos hFactorPos
  have hSumZero : ∑ t' : Fin T, P.discountFactor ^ (t'.val + 1) *
      ∑ j' : GenTech, ∑ i' : Fin (P.unitCount j'.toTech),
        P.switchCost j' * (pt.w j' i' t' - (P.tightenSwitch pt).w j' i' t') = 0 :=
    le_antisymm hSumNonpos (Finset.sum_nonneg fun t' _ ↦ hTermNonneg t')
  have htZero : P.discountFactor ^ (t.val + 1) *
      ∑ j' : GenTech, ∑ i' : Fin (P.unitCount j'.toTech),
        P.switchCost j' * (pt.w j' i' t - (P.tightenSwitch pt).w j' i' t) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦ hTermNonneg t').mp hSumZero t
      (Finset.mem_univ t)
  have hjSumZero : ∑ j' : GenTech, ∑ i' : Fin (P.unitCount j'.toTech),
      P.switchCost j' * (pt.w j' i' t - (P.tightenSwitch pt).w j' i' t) = 0 :=
    (mul_eq_zero.mp htZero).resolve_left (pow_ne_zero _ hY.ne')
  have hjZero : ∑ i' : Fin (P.unitCount j.toTech),
      P.switchCost j * (pt.w j i' t - (P.tightenSwitch pt).w j i' t) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (hW j').le (sub_nonneg.mpr (hWNonneg j' i' t))).mp hjSumZero j
      (Finset.mem_univ j)
  have hiZero : P.switchCost j * (pt.w j i t - (P.tightenSwitch pt).w j i t) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      mul_nonneg (hW j).le (sub_nonneg.mpr (hWNonneg j i' t))).mp hjZero i
      (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hiZero).resolve_left (hW j).ne')

/-- At any feasible minimizer `pt` of `P.obj` on `P.feasibleSet` under `0 < P.lifetimeHours`,
`0 < T`, `0 < P.discountFactor`, and `∀ j, 0 < P.switchCost j`, each switching variable satisfies
`pt.w j i t = |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t|` for `t.val + 1 < T`. -/
theorem FullParams.w_eq_abs_sub_of_isMinOn (hFeas : P.IsFeasible pt)
    (hMin : IsMinOn P.obj P.feasibleSet pt) (hH : 0 < P.lifetimeHours) (hT : 0 < T)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) (ht : t.val + 1 < T) :
    pt.w j i t = |pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t| := by
  rw [P.w_eq_tightenSwitch_of_isMinOn hFeas hMin hH hT hY hW j i t,
    FullParams.tightenSwitch_w]
  split_ifs
  rfl

/-- At any feasible minimizer `pt` of `P.obj` on `P.feasibleSet` under `0 < P.lifetimeHours`,
`0 < T`, `0 < P.discountFactor`, and `∀ j, 0 < P.switchCost j`, the terminal switching variable
satisfies `pt.w j i t = 0` when `t.val + 1 = T`. -/
theorem FullParams.w_eq_zero_of_isMinOn (hFeas : P.IsFeasible pt)
    (hMin : IsMinOn P.obj P.feasibleSet pt) (hH : 0 < P.lifetimeHours) (hT : 0 < T)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) (ht : t.val + 1 = T) :
    pt.w j i t = 0 := by
  rw [P.w_eq_tightenSwitch_of_isMinOn hFeas hMin hH hT hY hW j i t,
    FullParams.tightenSwitch_w]
  split_ifs with hlt
  · omega
  · rfl

/-- Under `0 < P.lifetimeHours`, `0 < T`, `0 < P.discountFactor`, and `∀ j, 0 < P.switchCost j`,
every switching variable `pt.w j i t` at a feasible minimizer `pt` of `P.obj` on `P.feasibleSet`
takes a binary value in `{0, 1}`. -/
theorem FullParams.isBinary_w_of_isMinOn (hFeas : P.IsFeasible pt)
    (hMin : IsMinOn P.obj P.feasibleSet pt) (hH : 0 < P.lifetimeHours) (hT : 0 < T)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) (t : Fin T) :
    IsBinary (pt.w j i t) := by
  rw [P.w_eq_tightenSwitch_of_isMinOn hFeas hMin hH hT hY hW j i t]
  exact P.isBinary_tightenSwitch_w hFeas j i t

/-- Vector form of `FullParams.isBinary_w_of_isMinOn`. -/
theorem FullParams.isBinaryVec_w_of_isMinOn (hFeas : P.IsFeasible pt)
    (hMin : IsMinOn P.obj P.feasibleSet pt) (hH : 0 < P.lifetimeHours) (hT : 0 < T)
    (hY : 0 < P.discountFactor) (hW : ∀ j, 0 < P.switchCost j)
    (j : GenTech) (i : Fin (P.unitCount j.toTech)) :
    IsBinaryVec (pt.w j i) :=
  fun t ↦ P.isBinary_w_of_isMinOn hFeas hMin hH hT hY hW j i t

end TightenSwitchTheorems

end SwitchingOptimality

/-! ### Moving-horizon time-window parameter restriction -/

section WindowRestriction
variable {T M : ℕ} (P : FullParams T M) (offset L : ℕ) (hWin : offset + L ≤ T)

/-- Restrict full-horizon cogeneration parameters `P : FullParams T M` to a contiguous window
`[offset, offset + L)` of length `L` satisfying `offset + L ≤ T`. -/
def FullParams.windowParams : FullParams L M where
  unitCount := P.unitCount
  capCost := P.capCost
  lifetimeHours := P.lifetimeHours
  discountFactor := P.discountFactor
  omCost := P.omCost
  elecPrice := fun t ↦ P.elecPrice ⟨offset + t.val, by omega⟩
  gasPrice := fun t ↦ P.gasPrice ⟨offset + t.val, by omega⟩
  peakPrice := P.peakPrice
  monthEndHour := P.monthEndHour
  monthHours := fun m ↦
    Finset.univ.filter (fun t : Fin L ↦ (⟨offset + t.val, by omega⟩ : Fin T) ∈ P.monthHours m)
  switchCost := P.switchCost
  thermalCap := P.thermalCap
  battCap := P.battCap
  powerDemand := fun t ↦ P.powerDemand ⟨offset + t.val, by omega⟩
  heatDemand := fun t ↦ P.heatDemand ⟨offset + t.val, by omega⟩
  minPower := P.minPower
  maxPower := P.maxPower
  powerEff := P.powerEff
  thermalEff := P.thermalEff
  battLoss := P.battLoss
  heatLoss := P.heatLoss

lemma FullParams.windowParams_def :
    P.windowParams offset L hWin =
      { unitCount := P.unitCount
        capCost := P.capCost
        lifetimeHours := P.lifetimeHours
        discountFactor := P.discountFactor
        omCost := P.omCost
        elecPrice := fun t ↦ P.elecPrice ⟨offset + t.val, by omega⟩
        gasPrice := fun t ↦ P.gasPrice ⟨offset + t.val, by omega⟩
        peakPrice := P.peakPrice
        monthEndHour := P.monthEndHour
        monthHours := fun m ↦
          Finset.univ.filter
            (fun t : Fin L ↦ (⟨offset + t.val, by omega⟩ : Fin T) ∈ P.monthHours m)
        switchCost := P.switchCost
        thermalCap := P.thermalCap
        battCap := P.battCap
        powerDemand := fun t ↦ P.powerDemand ⟨offset + t.val, by omega⟩
        heatDemand := fun t ↦ P.heatDemand ⟨offset + t.val, by omega⟩
        minPower := P.minPower
        maxPower := P.maxPower
        powerEff := P.powerEff
        thermalEff := P.thermalEff
        battLoss := P.battLoss
        heatLoss := P.heatLoss } := rfl

@[simp, grind =]
lemma FullParams.windowParams_unitCount :
    (P.windowParams offset L hWin).unitCount = P.unitCount := rfl

@[simp, grind =]
lemma FullParams.windowParams_capCost :
    (P.windowParams offset L hWin).capCost = P.capCost := rfl

@[simp, grind =]
lemma FullParams.windowParams_lifetimeHours :
    (P.windowParams offset L hWin).lifetimeHours = P.lifetimeHours := rfl

@[simp, grind =]
lemma FullParams.windowParams_discountFactor :
    (P.windowParams offset L hWin).discountFactor = P.discountFactor := rfl

@[simp, grind =]
lemma FullParams.windowParams_omCost :
    (P.windowParams offset L hWin).omCost = P.omCost := rfl

@[simp, grind =]
lemma FullParams.windowParams_elecPrice (t : Fin L) :
    (P.windowParams offset L hWin).elecPrice t = P.elecPrice ⟨offset + t.val, by omega⟩ := rfl

@[simp, grind =]
lemma FullParams.windowParams_gasPrice (t : Fin L) :
    (P.windowParams offset L hWin).gasPrice t = P.gasPrice ⟨offset + t.val, by omega⟩ := rfl

@[simp, grind =]
lemma FullParams.windowParams_peakPrice :
    (P.windowParams offset L hWin).peakPrice = P.peakPrice := rfl

@[simp, grind =]
lemma FullParams.windowParams_monthEndHour :
    (P.windowParams offset L hWin).monthEndHour = P.monthEndHour := rfl

@[simp, grind =]
lemma FullParams.windowParams_monthHours (m : Fin M) :
    (P.windowParams offset L hWin).monthHours m =
      Finset.univ.filter
        (fun t : Fin L ↦ (⟨offset + t.val, by omega⟩ : Fin T) ∈ P.monthHours m) := rfl

/-- Membership in the restricted month-hour set `(P.windowParams offset L hWin).monthHours m`. -/
theorem FullParams.mem_windowParams_monthHours (m : Fin M) (t : Fin L) :
    t ∈ (P.windowParams offset L hWin).monthHours m ↔
      (⟨offset + t.val, by omega⟩ : Fin T) ∈ P.monthHours m := by
  simp [FullParams.windowParams_monthHours]

@[simp, grind =]
lemma FullParams.windowParams_switchCost :
    (P.windowParams offset L hWin).switchCost = P.switchCost := rfl

@[simp, grind =]
lemma FullParams.windowParams_thermalCap :
    (P.windowParams offset L hWin).thermalCap = P.thermalCap := rfl

@[simp, grind =]
lemma FullParams.windowParams_battCap :
    (P.windowParams offset L hWin).battCap = P.battCap := rfl

@[simp, grind =]
lemma FullParams.windowParams_powerDemand (t : Fin L) :
    (P.windowParams offset L hWin).powerDemand t = P.powerDemand ⟨offset + t.val, by omega⟩ := rfl

@[simp, grind =]
lemma FullParams.windowParams_heatDemand (t : Fin L) :
    (P.windowParams offset L hWin).heatDemand t = P.heatDemand ⟨offset + t.val, by omega⟩ := rfl

@[simp, grind =]
lemma FullParams.windowParams_minPower :
    (P.windowParams offset L hWin).minPower = P.minPower := rfl

@[simp, grind =]
lemma FullParams.windowParams_maxPower :
    (P.windowParams offset L hWin).maxPower = P.maxPower := rfl

@[simp, grind =]
lemma FullParams.windowParams_powerEff :
    (P.windowParams offset L hWin).powerEff = P.powerEff := rfl

@[simp, grind =]
lemma FullParams.windowParams_thermalEff :
    (P.windowParams offset L hWin).thermalEff = P.thermalEff := rfl

@[simp, grind =]
lemma FullParams.windowParams_battLoss :
    (P.windowParams offset L hWin).battLoss = P.battLoss := rfl

@[simp, grind =]
lemma FullParams.windowParams_heatLoss :
    (P.windowParams offset L hWin).heatLoss = P.heatLoss := rfl

end WindowRestriction

/-! ### Intended-domain non-vacuity witness -/

section Witness

/-- Concrete non-degenerate cogeneration MILP parameters on `T = 2` hours and `M = 1` month,
with positive demands and costs, `unitCount ≥ 2`, `0 < minPower < maxPower`, and
`0 < battLoss, heatLoss < 1`. -/
noncomputable def FullParams.witnessParams : FullParams 2 1 where
  unitCount := fun _ ↦ 2
  capCost := fun _ ↦ 100
  lifetimeHours := 87600
  discountFactor := 9 / 10
  omCost := fun _ ↦ 2
  elecPrice := fun _ ↦ 3
  gasPrice := fun _ ↦ 1
  peakPrice := fun _ ↦ 5
  monthEndHour := fun _ ↦ 2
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

/-- Concrete feasible second-stage dispatch for `FullParams.witnessParams` featuring active unit
operation (`x = 1`), a switching event (`w .chp 1 0 = 1`), and strictly positive power, heat,
battery storage, water-tank storage, boiler, and utility variables. -/
noncomputable def FullParams.witnessPoint : FullPoint 2 1 FullParams.witnessParams.unitCount where
  y := fun _ ↦ 2
  b := fun _ ↦ 5
  bIO := fun _ ↦ 1 / 2
  s := fun _ ↦ 2
  sOut := fun _ ↦ 1
  pUnit := fun j i t ↦
    if (j = .chp ∧ i.val = 0) ∨ (j = .chp ∧ i.val = 1 ∧ t.val = 0) ∨
        (j = .pow ∧ i.val = 0) then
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

private lemma sum_witness_units (j : GenTech)
    (f : Fin (FullParams.witnessParams.unitCount j.toTech) → ℝ) :
    ∑ i, f i =
      f ⟨0, by cases j <;> simp [FullParams.witnessParams]⟩ +
        f ⟨1, by cases j <;> simp [FullParams.witnessParams]⟩ := by
  have hEq : FullParams.witnessParams.unitCount j.toTech = 2 := by cases j <;> rfl
  rw [← Equiv.sum_comp (finCongr hEq).symm f, Fin.sum_univ_two]
  rfl

/-- The witness parameters satisfy all non-degeneracy conditions of the cogeneration domain. -/
theorem FullParams.witnessParams_nondegenerate :
    (∀ j : Tech, 2 ≤ FullParams.witnessParams.unitCount j ∧
      0 < FullParams.witnessParams.capCost j ∧
      0 < FullParams.witnessParams.thermalCap j) ∧
    0 < FullParams.witnessParams.lifetimeHours ∧
    0 < FullParams.witnessParams.discountFactor ∧
    FullParams.witnessParams.discountFactor < 1 ∧
    0 < FullParams.witnessParams.battCap ∧
    0 < FullParams.witnessParams.battLoss ∧ FullParams.witnessParams.battLoss < 1 ∧
    0 < FullParams.witnessParams.heatLoss ∧ FullParams.witnessParams.heatLoss < 1 ∧
    (∀ j : GenTech, 0 < FullParams.witnessParams.omCost j ∧
      0 < FullParams.witnessParams.switchCost j ∧
      0 < FullParams.witnessParams.minPower j ∧
      FullParams.witnessParams.minPower j < FullParams.witnessParams.maxPower j ∧
      0 < FullParams.witnessParams.powerEff j ∧
      0 < FullParams.witnessParams.thermalEff j) ∧
    (∀ t : Fin 2, 0 < FullParams.witnessParams.elecPrice t ∧
      0 < FullParams.witnessParams.gasPrice t ∧
      0 < FullParams.witnessParams.powerDemand t ∧
      0 < FullParams.witnessParams.heatDemand t) ∧
    (∀ m : Fin 1, 0 < FullParams.witnessParams.peakPrice m) := by
  refine ⟨fun j ↦ by cases j <;> norm_num [FullParams.witnessParams], ?_⟩
  norm_num [FullParams.witnessParams]

/-- The concrete witness point `FullParams.witnessPoint` is feasible for
`FullParams.witnessParams` and exhibits strictly positive operation across all components. -/
theorem FullParams.witness_isFeasible :
    FullParams.witnessParams.IsFeasible FullParams.witnessPoint ∧
    FullParams.witnessPoint.x .chp ⟨0, by decide⟩ 0 = 1 ∧
    FullParams.witnessPoint.w .chp ⟨1, by decide⟩ 0 = 1 ∧
    (∀ j t, 0 < FullParams.witnessPoint.pTotal j t) ∧
    (∀ t, 0 < FullParams.witnessPoint.b t ∧ 0 < FullParams.witnessPoint.s t ∧
      0 < FullParams.witnessPoint.sOut t ∧ 0 < FullParams.witnessPoint.q t ∧
      0 < FullParams.witnessPoint.u t) := by
  have hpTotalChp : ∀ t : Fin 2, FullParams.witnessPoint.pTotal .chp t =
      if t.val = 0 then 4 else 2 := by
    intro ⟨t, ht⟩
    rw [FullPoint.pTotal_def, sum_witness_units]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp [FullParams.witnessPoint]; norm_num
    · simp [FullParams.witnessPoint]
  have hpTotalPow : ∀ t : Fin 2, FullParams.witnessPoint.pTotal .pow t = 2 := by
    intro ⟨t, ht⟩
    rw [FullPoint.pTotal_def, sum_witness_units]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [FullParams.witnessPoint]
  refine ⟨?_, by simp [FullParams.witnessPoint], by simp [FullParams.witnessPoint],
    fun j t ↦ ?_, fun t ↦ ?_⟩
  · rw [FullParams.isFeasible_iff]
    refine ⟨fun j ↦ by cases j <;> simp [FullParams.witnessParams, FullParams.witnessPoint],
      fun t ↦ ?_, fun j i t ↦ ?_, ⟨fun j i t ↦ ?_, fun j t ↦ ?_⟩,
      fun j i hi t ↦ ?_, ⟨fun j i t ht ↦ ?_, fun j i t ↦ ?_⟩,
      ⟨fun m ↦ by simp [FullParams.witnessPoint], fun m t _ ↦ by
        simp [FullParams.witnessPoint]⟩,
      fun t ht ↦ ?_, fun hT ↦ rfl,
      fun t ↦ by simp [FullParams.witnessParams, FullParams.witnessPoint]; norm_num,
      fun t ↦ by simp [FullParams.witnessParams, FullParams.witnessPoint]; norm_num,
      fun t ht ↦ ?_, fun hT ↦ rfl,
      fun t ↦ by simp [FullParams.witnessParams, FullParams.witnessPoint],
      fun t ↦ by simp [FullParams.witnessParams, FullParams.witnessPoint]; norm_num,
      fun t ↦ ?_⟩
    · rcases t with ⟨t, ht⟩
      rw [sum_genTech, hpTotalChp, hpTotalPow]
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessParams, FullParams.witnessPoint] <;> norm_num
    · rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by cases j <;> simpa [FullParams.witnessParams] using hi
      rcases t with ⟨t, ht⟩
      cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessParams, FullParams.witnessPoint] <;> norm_num
    · rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by cases j <;> simpa [FullParams.witnessParams] using hi
      rcases t with ⟨t, ht⟩
      cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessPoint, isBinary_iff]
    · rw [sum_witness_units]
      rcases t with ⟨t, ht⟩
      cases j <;> rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessPoint]
      norm_num
    · rcases i with ⟨i, hi⟩
      have hi2 : i + 1 < 2 := by cases j <;> simpa [FullParams.witnessParams] using hi
      obtain rfl : i = 0 := by omega
      rcases t with ⟨t, ht⟩
      cases j <;> rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessPoint]
    · rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by cases j <;> simpa [FullParams.witnessParams] using hi
      obtain rfl : t = 0 := Fin.ext (by omega)
      cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp [FullParams.witnessPoint]
    · rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by cases j <;> simpa [FullParams.witnessParams] using hi
      rcases t with ⟨t, ht⟩
      cases j <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
        simp [FullParams.witnessPoint]
    · obtain rfl : t = 0 := Fin.ext (by omega)
      simp [FullParams.witnessParams, FullParams.witnessPoint]; norm_num
    · obtain rfl : t = 0 := Fin.ext (by omega)
      rw [hpTotalChp]
      simp [FullParams.witnessParams, FullParams.witnessPoint]; norm_num
    · refine ⟨by simp [FullParams.witnessPoint], fun j ↦ ?_,
        by simp [FullParams.witnessPoint], by simp [FullParams.witnessPoint],
        by simp [FullParams.witnessPoint], by simp [FullParams.witnessPoint]⟩
      cases j
      · rw [hpTotalChp]; split_ifs <;> norm_num
      · rw [hpTotalPow]; norm_num
  · cases j
    · rw [hpTotalChp]; split_ifs <;> norm_num
    · rw [hpTotalPow]; norm_num
  · simp [FullParams.witnessPoint]

/-- The feasible set `FullParams.witnessParams.feasibleSet` is nonempty. -/
theorem FullParams.witness_feasibleSet_nonempty :
    FullParams.witnessParams.feasibleSet.Nonempty :=
  ⟨FullParams.witnessPoint, FullParams.witness_isFeasible.1⟩

end Witness

/-! ### Canonical `MixedBinaryProgram` bridge -/

section MixedBinaryProgramBridge

/-- Auxiliary (first-stage integer and second-stage continuous) decision variables for the full
cogeneration MILP with `T` hours, `M` months, and unit counts `unitCount`. -/
@[ext]
structure FullAuxPoint (T M : ℕ) (unitCount : Tech → ℕ) where
  /-- First-stage integer decision giving the number of installed units of technology `j`. -/
  y : Tech → ℤ
  /-- Battery energy storage level in hour `t`. -/
  b : Fin T → ℝ
  /-- Net battery power input/output in hour `t`. -/
  bIO : Fin T → ℝ
  /-- Water tank thermal storage level in hour `t`. -/
  s : Fin T → ℝ
  /-- Water tank heat discharge in hour `t`. -/
  sOut : Fin T → ℝ
  /-- Power output of unit `i` of generation technology `j` in hour `t`. -/
  pUnit : (j : GenTech) → Fin (unitCount j.toTech) → Fin T → ℝ
  /-- Boiler heat output in hour `t`. -/
  q : Fin T → ℝ
  /-- Utility electricity purchase in hour `t`. -/
  u : Fin T → ℝ
  /-- Monthly peak utility electricity purchase in month `m`. -/
  uMax : Fin M → ℝ
  /-- Unit switching variable for unit `i` of generation technology `j` between hours `t` and
  `t + 1`. -/
  w : (j : GenTech) → Fin (unitCount j.toTech) → Fin T → ℝ

section PointConversions
variable {T M : ℕ} {unitCount : Tech → ℕ}

/-- Extract the binary unit on/off decision vector
`((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ` from a `FullPoint`. -/
def FullPoint.toBinaryVec (pt : FullPoint T M unitCount) :
    ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ :=
  fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2

lemma FullPoint.toBinaryVec_def (pt : FullPoint T M unitCount) :
    pt.toBinaryVec = fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2 := rfl

@[simp, grind =]
lemma FullPoint.toBinaryVec_apply (pt : FullPoint T M unitCount)
    (jit : (Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) :
    pt.toBinaryVec jit = pt.x jit.1.1 jit.1.2 jit.2 := rfl

/-- Extract the auxiliary (integer and continuous) decision variables `FullAuxPoint` from a
`FullPoint`. -/
def FullPoint.toAux (pt : FullPoint T M unitCount) : FullAuxPoint T M unitCount where
  y := pt.y
  b := pt.b
  bIO := pt.bIO
  s := pt.s
  sOut := pt.sOut
  pUnit := pt.pUnit
  q := pt.q
  u := pt.u
  uMax := pt.uMax
  w := pt.w

lemma FullPoint.toAux_def (pt : FullPoint T M unitCount) :
    pt.toAux =
      { y := pt.y, b := pt.b, bIO := pt.bIO, s := pt.s, sOut := pt.sOut,
        pUnit := pt.pUnit, q := pt.q, u := pt.u, uMax := pt.uMax, w := pt.w } := rfl

section ToAuxSimp
variable (pt : FullPoint T M unitCount)

@[simp, grind =] lemma FullPoint.toAux_y : pt.toAux.y = pt.y := rfl
@[simp, grind =] lemma FullPoint.toAux_b : pt.toAux.b = pt.b := rfl
@[simp, grind =] lemma FullPoint.toAux_bIO : pt.toAux.bIO = pt.bIO := rfl
@[simp, grind =] lemma FullPoint.toAux_s : pt.toAux.s = pt.s := rfl
@[simp, grind =] lemma FullPoint.toAux_sOut : pt.toAux.sOut = pt.sOut := rfl
@[simp, grind =] lemma FullPoint.toAux_pUnit : pt.toAux.pUnit = pt.pUnit := rfl
@[simp, grind =] lemma FullPoint.toAux_q : pt.toAux.q = pt.q := rfl
@[simp, grind =] lemma FullPoint.toAux_u : pt.toAux.u = pt.u := rfl
@[simp, grind =] lemma FullPoint.toAux_uMax : pt.toAux.uMax = pt.uMax := rfl
@[simp, grind =] lemma FullPoint.toAux_w : pt.toAux.w = pt.w := rfl

end ToAuxSimp

/-- Reconstruct a `FullPoint` from a binary unit on/off decision vector `xVec` and an
auxiliary point `aux : FullAuxPoint T M unitCount`. -/
def FullPoint.ofBinaryAux
    (xVec : ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ)
    (aux : FullAuxPoint T M unitCount) : FullPoint T M unitCount where
  y := aux.y
  b := aux.b
  bIO := aux.bIO
  s := aux.s
  sOut := aux.sOut
  pUnit := aux.pUnit
  q := aux.q
  u := aux.u
  uMax := aux.uMax
  x := fun j i t ↦ xVec (⟨j, i⟩, t)
  w := aux.w

lemma FullPoint.ofBinaryAux_def
    (xVec : ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ)
    (aux : FullAuxPoint T M unitCount) :
    FullPoint.ofBinaryAux xVec aux =
      { y := aux.y, b := aux.b, bIO := aux.bIO, s := aux.s, sOut := aux.sOut,
        pUnit := aux.pUnit, q := aux.q, u := aux.u, uMax := aux.uMax,
        x := fun j i t ↦ xVec (⟨j, i⟩, t), w := aux.w } := rfl

section OfBinaryAuxSimp
variable (xVec : ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ)
  (aux : FullAuxPoint T M unitCount)

@[simp, grind =] lemma FullPoint.ofBinaryAux_y :
    (FullPoint.ofBinaryAux xVec aux).y = aux.y := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_b :
    (FullPoint.ofBinaryAux xVec aux).b = aux.b := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_bIO :
    (FullPoint.ofBinaryAux xVec aux).bIO = aux.bIO := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_s :
    (FullPoint.ofBinaryAux xVec aux).s = aux.s := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_sOut :
    (FullPoint.ofBinaryAux xVec aux).sOut = aux.sOut := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_pUnit :
    (FullPoint.ofBinaryAux xVec aux).pUnit = aux.pUnit := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_q :
    (FullPoint.ofBinaryAux xVec aux).q = aux.q := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_u :
    (FullPoint.ofBinaryAux xVec aux).u = aux.u := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_uMax :
    (FullPoint.ofBinaryAux xVec aux).uMax = aux.uMax := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_x (j : GenTech)
    (i : Fin (unitCount j.toTech)) (t : Fin T) :
    (FullPoint.ofBinaryAux xVec aux).x j i t = xVec (⟨j, i⟩, t) := rfl
@[simp, grind =] lemma FullPoint.ofBinaryAux_w :
    (FullPoint.ofBinaryAux xVec aux).w = aux.w := rfl
lemma FullPoint.ofBinaryAux_pTotal (j : GenTech) (t : Fin T) :
    (FullPoint.ofBinaryAux xVec aux).pTotal j t = ∑ i, aux.pUnit j i t := rfl

end OfBinaryAuxSimp

@[simp, grind =]
lemma FullPoint.ofBinaryAux_toAux (pt : FullPoint T M unitCount) :
    FullPoint.ofBinaryAux (fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2) pt.toAux = pt := rfl

@[simp, grind =]
lemma FullPoint.ofBinaryAux_toBinaryVec_toAux (pt : FullPoint T M unitCount) :
    FullPoint.ofBinaryAux pt.toBinaryVec pt.toAux = pt := rfl

@[simp, grind =]
lemma FullPoint.toAux_ofBinaryAux
    (xVec : ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ)
    (aux : FullAuxPoint T M unitCount) :
    (FullPoint.ofBinaryAux xVec aux).toAux = aux := rfl

@[simp, grind =]
lemma FullPoint.toBinaryVec_ofBinaryAux
    (xVec : ((Σ j : GenTech, Fin (unitCount j.toTech)) × Fin T) → ℝ)
    (aux : FullAuxPoint T M unitCount) :
    (FullPoint.ofBinaryAux xVec aux).toBinaryVec = xVec := rfl

end PointConversions

section ProgramBridge
variable {T M : ℕ}

/-- Linear and first-stage integer feasibility predicate for the full cogeneration MILP,
retaining all constraints of `FullParams.IsFeasible` except binary integrality
`∀ j i t, IsBinary (pt.x j i t)` of the unit on/off variables. -/
def FullParams.IsLinearAndIntFeasible (P : FullParams T M)
    (pt : FullPoint T M P.unitCount) : Prop :=
  (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
  (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
  (∀ j i t,
    P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧ pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
  (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ)) ∧
  (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
    pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
  ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
    pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
      pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
    (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
  ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m) ∧
  (∀ (t : Fin T) (ht : t.val + 1 < T),
    pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
  (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
  (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
  (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
  (∀ (t : Fin T) (ht : t.val + 1 < T),
    pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
      (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
  (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
  (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
  (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
  (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
    0 ≤ pt.sOut t ∧ 0 ≤ pt.u t)

lemma FullParams.isLinearAndIntFeasible_def (P : FullParams T M)
    (pt : FullPoint T M P.unitCount) :
    P.IsLinearAndIntFeasible pt =
      ((∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
      (∀ j i t,
        P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧ pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
      (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
        pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
      ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
        pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
          pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
        (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
      (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
          (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
      (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
        0 ≤ pt.sOut t ∧ 0 ≤ pt.u t)) := rfl

@[simp, grind =]
lemma FullParams.isLinearAndIntFeasible_iff
    {P : FullParams T M} {pt : FullPoint T M P.unitCount} :
    P.IsLinearAndIntFeasible pt ↔
      (∀ j : Tech, 0 ≤ pt.y j ∧ pt.y j ≤ (P.unitCount j : ℤ)) ∧
      (∀ t : Fin T, P.powerDemand t ≤ ∑ j : GenTech, pt.pTotal j t + pt.u t - pt.bIO t) ∧
      (∀ j i t,
        P.minPower j * pt.x j i t ≤ pt.pUnit j i t ∧ pt.pUnit j i t ≤ P.maxPower j * pt.x j i t) ∧
      (∀ j t, ∑ i, pt.x j i t ≤ (pt.y j.toTech : ℝ)) ∧
      (∀ j (i : Fin (P.unitCount j.toTech)) (hi : i.val + 1 < P.unitCount j.toTech) t,
        pt.x j ⟨i.val + 1, hi⟩ t ≤ pt.x j i t) ∧
      ((∀ j i (t : Fin T) (ht : t.val + 1 < T),
        pt.x j i ⟨t.val + 1, ht⟩ - pt.x j i t ≤ pt.w j i t ∧
          pt.x j i t - pt.x j i ⟨t.val + 1, ht⟩ ≤ pt.w j i t) ∧
        (∀ j i t, 0 ≤ pt.w j i t ∧ pt.w j i t ≤ 1)) ∧
      ((∀ m, 0 ≤ pt.uMax m) ∧ ∀ m, ∀ t ∈ P.monthHours m, 0 ≤ pt.u t ∧ pt.u t ≤ pt.uMax m) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.b ⟨t.val + 1, ht⟩ = (1 - P.battLoss) * pt.b t + pt.bIO t) ∧
      (∀ (hT : 0 < T), pt.b ⟨0, hT⟩ = pt.b ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, 0 ≤ pt.b t ∧ pt.b t ≤ P.battCap * (pt.y .batt : ℝ)) ∧
      (∀ t, P.heatDemand t ≤ pt.sOut t + pt.q t) ∧
      (∀ (t : Fin T) (ht : t.val + 1 < T),
        pt.s ⟨t.val + 1, ht⟩ - (1 - P.heatLoss) * pt.s t + pt.sOut t ≤
          (P.thermalEff .chp / P.powerEff .chp) * pt.pTotal .chp t) ∧
      (∀ (hT : 0 < T), pt.s ⟨0, hT⟩ = pt.s ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
      (∀ t, pt.sOut t ≤ pt.s t ∧ pt.s t ≤ P.thermalCap .stor * (pt.y .stor : ℝ)) ∧
      (∀ t, pt.q t ≤ P.thermalCap .boil * (pt.y .boil : ℝ)) ∧
      (∀ t, 0 ≤ pt.b t ∧ (∀ j, 0 ≤ pt.pTotal j t) ∧ 0 ≤ pt.q t ∧ 0 ≤ pt.s t ∧
        0 ≤ pt.sOut t ∧ 0 ≤ pt.u t) := Iff.rfl

/-- Full cogeneration MILP feasibility decomposes into binary integrality of `pt.x` together with
`P.IsLinearAndIntFeasible pt`. -/
theorem FullParams.isFeasible_iff_isBinary_and_isLinearAndIntFeasible
    {P : FullParams T M} {pt : FullPoint T M P.unitCount} :
    P.IsFeasible pt ↔
      (∀ j i t, IsBinary (pt.x j i t)) ∧ P.IsLinearAndIntFeasible pt := by
  rw [FullParams.isFeasible_iff, FullParams.isLinearAndIntFeasible_iff]
  exact ⟨fun h ↦ ⟨h.2.2.2.1.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1.2, h.2.2.2.2⟩,
    fun ⟨hx, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1, ⟨hx, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

/-- Canonical `MixedBinaryProgram` representation of the full cogeneration MILP
`(A.22)`, separating binary unit on/off decisions
`((Σ j : GenTech, Fin (P.unitCount j.toTech)) × Fin T) → ℝ` from the first-stage integer and
second-stage continuous decisions `FullAuxPoint T M P.unitCount`. -/
noncomputable def fullCogenMixedBinaryProgram (P : FullParams T M) :
    MixedBinaryProgram ((Σ j : GenTech, Fin (P.unitCount j.toTech)) × Fin T)
      (FullAuxPoint T M P.unitCount) where
  obj xVec aux := P.obj (FullPoint.ofBinaryAux xVec aux)
  constraintSet := {p | P.IsLinearAndIntFeasible (FullPoint.ofBinaryAux p.1 p.2)}

lemma fullCogenMixedBinaryProgram_def (P : FullParams T M) :
    fullCogenMixedBinaryProgram P =
      { obj := fun xVec aux ↦ P.obj (FullPoint.ofBinaryAux xVec aux)
        constraintSet :=
          {p | P.IsLinearAndIntFeasible (FullPoint.ofBinaryAux p.1 p.2)} } := rfl

@[simp, grind =]
lemma fullCogenMixedBinaryProgram_obj (P : FullParams T M)
    (xVec : ((Σ j : GenTech, Fin (P.unitCount j.toTech)) × Fin T) → ℝ)
    (aux : FullAuxPoint T M P.unitCount) :
    (fullCogenMixedBinaryProgram P).obj xVec aux =
      P.obj (FullPoint.ofBinaryAux xVec aux) := rfl

@[simp, grind =]
lemma fullCogenMixedBinaryProgram_constraintSet (P : FullParams T M) :
    (fullCogenMixedBinaryProgram P).constraintSet =
      {p | P.IsLinearAndIntFeasible (FullPoint.ofBinaryAux p.1 p.2)} := rfl

/-- A full-horizon decision point `pt` is feasible in `P` if and only if
`((fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2), pt.toAux)` is MIP-feasible in
`fullCogenMixedBinaryProgram P`. -/
theorem FullParams.isFeasible_iff_isMIPFeasible
    {P : FullParams T M} {pt : FullPoint T M P.unitCount} :
    P.IsFeasible pt ↔
      (fullCogenMixedBinaryProgram P).IsMIPFeasible
        (fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2) pt.toAux := by
  rw [FullParams.isFeasible_iff_isBinary_and_isLinearAndIntFeasible,
    MixedBinaryProgram.isMIPFeasible_iff, MixedBinaryProgram.constraints_iff,
    fullCogenMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq,
    FullPoint.ofBinaryAux_toAux, isBinaryVec_iff]
  exact and_congr_left'
    ⟨fun h jit ↦ h jit.1.1 jit.1.2 jit.2, fun h j i t ↦ h (⟨j, i⟩, t)⟩

/-- A decomposed pair `(xVec, aux)` is MIP-feasible in `fullCogenMixedBinaryProgram P` if and
only if `FullPoint.ofBinaryAux xVec aux` is feasible in `P`. -/
theorem FullParams.isFeasible_ofBinaryAux_iff_isMIPFeasible
    {P : FullParams T M}
    {xVec : ((Σ j : GenTech, Fin (P.unitCount j.toTech)) × Fin T) → ℝ}
    {aux : FullAuxPoint T M P.unitCount} :
    P.IsFeasible (FullPoint.ofBinaryAux xVec aux) ↔
      (fullCogenMixedBinaryProgram P).IsMIPFeasible xVec aux := by
  rw [FullParams.isFeasible_iff_isBinary_and_isLinearAndIntFeasible,
    MixedBinaryProgram.isMIPFeasible_iff, MixedBinaryProgram.constraints_iff,
    fullCogenMixedBinaryProgram_constraintSet, Set.mem_ofPred_eq, isBinaryVec_iff]
  exact and_congr_left'
    ⟨fun h jit ↦ h jit.1.1 jit.1.2 jit.2, fun h j i t ↦ h (⟨j, i⟩, t)⟩

/-- Dot-notation projection from `P.IsFeasible pt` to MIP feasibility in
`fullCogenMixedBinaryProgram P`. -/
theorem FullParams.IsFeasible.isMIPFeasible
    {P : FullParams T M} {pt : FullPoint T M P.unitCount} (h : P.IsFeasible pt) :
    (fullCogenMixedBinaryProgram P).IsMIPFeasible
      (fun jit ↦ pt.x jit.1.1 jit.1.2 jit.2) pt.toAux :=
  FullParams.isFeasible_iff_isMIPFeasible.mp h

/-- The concrete witness `(FullParams.witnessPoint.toBinaryVec, FullParams.witnessPoint.toAux)`
is MIP-feasible in `fullCogenMixedBinaryProgram FullParams.witnessParams`. -/
theorem FullParams.witness_isMIPFeasible :
    (fullCogenMixedBinaryProgram FullParams.witnessParams).IsMIPFeasible
      FullParams.witnessPoint.toBinaryVec FullParams.witnessPoint.toAux :=
  FullParams.witness_isFeasible.1.isMIPFeasible

end ProgramBridge

end MixedBinaryProgramBridge

end Cogeneration

end Papers.arxiv_1504_04589
