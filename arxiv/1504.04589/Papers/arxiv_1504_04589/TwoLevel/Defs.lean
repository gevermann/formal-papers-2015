module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Filter.Extr

/-!
# Two-Level MILP Formulations: Primal and Dual Coarsening (`arXiv:1504.04589v1`)

Formalization of the generic two-stage mixed-integer linear program (MILP), primal variable
coarsening via `δ`-profiles, the resulting semi-coarse MILP and LP relaxation, dual constraint
coarsening via row aggregation, the coarse MILP with added cut constraints, and the Kronecker
product matrix representations from Sections 1–2 of Fu Lin, Sven Leyffer, and Todd Munson,
*A Two-Level Approach to Large Mixed-Integer Programs with Application to Cogeneration in
Energy-Efficient Buildings* (`arXiv:1504.04589v1`, `{intro,multilevelMIP}.tex`).

Shared elementary binary/unit-interval/mixed-binary/relative-gap definitions live in
`namespace Papers.arxiv_1504_04589`, and all two-level MILP declarations live in
`namespace Papers.arxiv_1504_04589.TwoLevelMILP`.

## Main declarations

- **Binary scalars, vectors, mixed-binary programs, and relative gaps**
  (`Papers.arxiv_1504_04589`): `IsBinary`, `IsBinaryVec`, `IsUnitIntervalVec`,
  `MixedBinaryProgram`, `MixedBinaryProgram.Constraints`, `MixedBinaryProgram.IsMIPFeasible`,
  `MixedBinaryProgram.IsLPRelaxFeasible`, `relativeIntegralityGap`, `relativeOptimalityGap`.
- **Generic two-stage MILP**: `TwoStageMILP`, `Point`, `TwoStageMILP.obj`,
  `TwoStageMILP.constraintLHS`, `TwoStageMILP.IsFeasible`, `TwoStageMILP.feasibleSet`.
- **Primal `δ`-profiles**: `ProfileFamily`, `ProfileFamily.IsValid`, `ProfileFamily.XMat`,
  `ProfileFamily.VMat`, `ProfileFamily.WMat`.
- **Aggregated data, lifting, and semi-coarse MILP**: `aggB`, `aggC`, `aggD`, `aggb`, `aggc`,
  `aggd`, `aggB_eq_kronecker`, `aggC_eq_kronecker`, `aggD_eq_kronecker`, `aggb_eq_kronecker`,
  `aggc_eq_kronecker`, `aggd_eq_kronecker`, `SemiCoarsePoint`, `liftPoint`,
  `semiCoarseConstraintLHS`, `semiCoarseObj`, `aggB_mulVec_eq`, `aggC_mulVec_eq`,
  `aggD_mulVec_eq`, `aggb_dotProduct_eq`, `aggc_dotProduct_eq`, `aggd_dotProduct_eq`,
  `semiCoarseConstraintLHS_eq_liftPoint`, `semiCoarseObj_eq_liftPoint`,
  `IsSemiCoarseProfileFeasible`, `sum_vbar_le_one_of_sum_eq_xbar`,
  `IsSemiCoarseLPProfileFeasible`, `IsSemiCoarseProfileFeasible.isLP`,
  `IsSemiCoarseFeasible`, `IsSemiCoarseLPFeasible`, `semiCoarseFeasibleSet`,
  `semiCoarseLPFeasibleSet`.
- **Dual constraint coarsening and coarse MILP**: `onesRow`, `rowAggOp`, `hatMatrix`, `hatVec`,
  `coarseConstraintLHS`, `hatMatrix_eq_rowAggOp_mul`, `hatVec_eq_rowAggOp_mulVec`,
  `hatMatrix_aggB_eq_kronecker`, `hatMatrix_aggC_eq_kronecker`, `hatMatrix_aggD_eq_kronecker`,
  `coarseConstraintLHS_eq_hatVec`, `IsCoarseFeasible`, `IsCoarseLPFeasible`,
  `coarseFeasibleSet`, `coarseLPFeasibleSet`.
- **Non-vacuity witnesses**: `exists_nondegenerate_twoLevel_witnesses`.

## Source correspondence

- `intro.tex`:
  - Section 1, `(1.1)` (`\label{S:Intro}`, `\label{E:MILP}`): `TwoStageMILP`, `Point`,
    `TwoStageMILP.obj`, `TwoStageMILP.constraintLHS`, `TwoStageMILP.IsFeasible`,
    `TwoStageMILP.feasibleSet`.
- `multilevelMIP.tex`:
  - Section 2.1, `(2.5)`, `(2.10)` (`\label{sec.multilevel}`, `\label{eqn.V}`, `\label{E:profs}`):
    `ProfileFamily`, `ProfileFamily.IsValid`, `ProfileFamily.XMat`, `ProfileFamily.VMat`,
    `ProfileFamily.WMat`.
  - Section 2.1, `(2.7)`–`(2.9)`, `(2.11)`–`(2.14)` (`\label{E:Xk}`, `\label{E:Vk}`, `\label{E:Wk}`,
    `\label{E:aggMatrix}`, `\label{E:aggVector}`, `\label{E:aggMILP}`, `\label{E:finevars}`):
    `aggB`, `aggC`, `aggD`, `aggb`, `aggc`, `aggd`, `SemiCoarsePoint`, `liftPoint`,
    `semiCoarseConstraintLHS`, `semiCoarseObj`, `IsSemiCoarseProfileFeasible`,
    `IsSemiCoarseLPProfileFeasible`, `IsSemiCoarseFeasible`, `IsSemiCoarseLPFeasible`,
    `semiCoarseFeasibleSet`, `semiCoarseLPFeasibleSet`, and lifting identities.
  - Section 2.2, `(2.16)` (`\label{E:coarseMILP}`, Kronecker identities at lines 308–316):
    `onesRow`, `rowAggOp`, `hatMatrix`, `hatVec`, `coarseConstraintLHS`,
    `hatMatrix_eq_rowAggOp_mul`, `hatVec_eq_rowAggOp_mulVec`, `aggB_eq_kronecker`,
    `aggC_eq_kronecker`, `aggD_eq_kronecker`, `hatMatrix_aggB_eq_kronecker`,
    `hatMatrix_aggC_eq_kronecker`, `hatMatrix_aggD_eq_kronecker`, `coarseConstraintLHS_eq_hatVec`,
    `IsCoarseFeasible`, `IsCoarseLPFeasible`, `coarseFeasibleSet`, `coarseLPFeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1504_04589

/-! ### Elementary binary indicators, mixed-binary programs, and relative gaps -/

section SharedBinaryAndMILP

/-- A real scalar `x` is binary if `x ∈ {0, 1}`. -/
def IsBinary (x : ℝ) : Prop := x = 0 ∨ x = 1

lemma isBinary_def (x : ℝ) : IsBinary x = (x = 0 ∨ x = 1) := rfl

@[simp, grind =]
lemma isBinary_iff (x : ℝ) : IsBinary x ↔ x = 0 ∨ x = 1 := Iff.rfl

lemma isBinary_zero : IsBinary 0 := Or.inl rfl

lemma isBinary_one : IsBinary 1 := Or.inr rfl

lemma isBinary_ite (P : Prop) [Decidable P] : IsBinary (if P then (1 : ℝ) else 0) := by
  split_ifs <;> [exact isBinary_one; exact isBinary_zero]

/-- Every binary scalar is nonnegative. -/
theorem IsBinary.nonneg {x : ℝ} (hx : IsBinary x) : 0 ≤ x := by
  rcases hx with rfl | rfl
  · exact le_rfl
  · exact zero_le_one

/-- Every binary scalar is at most `1`. -/
theorem IsBinary.le_one {x : ℝ} (hx : IsBinary x) : x ≤ 1 := by
  rcases hx with rfl | rfl
  · exact zero_le_one
  · exact le_rfl

/-- Every binary scalar lies in `[0, 1]`. -/
theorem IsBinary.mem_Icc {x : ℝ} (hx : IsBinary x) : x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.nonneg, hx.le_one⟩

lemma IsBinary.eq_one_of_ne_zero {x : ℝ} (hx : IsBinary x) (h : x ≠ 0) : x = 1 :=
  hx.resolve_left h

/-- The product of two binary scalars is binary. -/
theorem IsBinary.mul {x y : ℝ} (hx : IsBinary x) (hy : IsBinary y) : IsBinary (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- A real vector `x : ι → ℝ` is binary if every coordinate belongs to `{0, 1}`. -/
def IsBinaryVec {ι : Type*} (x : ι → ℝ) : Prop := ∀ i : ι, IsBinary (x i)

lemma isBinaryVec_def {ι : Type*} (x : ι → ℝ) : IsBinaryVec x = (∀ i : ι, IsBinary (x i)) := rfl

@[simp, grind =]
lemma isBinaryVec_iff {ι : Type*} {x : ι → ℝ} : IsBinaryVec x ↔ ∀ i : ι, IsBinary (x i) := Iff.rfl

/-- The zero vector is binary. -/
theorem isBinaryVec_zero {ι : Type*} : IsBinaryVec (0 : ι → ℝ) := fun _ ↦ isBinary_zero

/-- A real vector `x : ι → ℝ` lies in the unit hypercube `[0, 1]^ι`. -/
def IsUnitIntervalVec {ι : Type*} (x : ι → ℝ) : Prop := ∀ i : ι, 0 ≤ x i ∧ x i ≤ 1

lemma isUnitIntervalVec_def {ι : Type*} (x : ι → ℝ) :
    IsUnitIntervalVec x = (∀ i : ι, 0 ≤ x i ∧ x i ≤ 1) := rfl

@[simp, grind =]
lemma isUnitIntervalVec_iff {ι : Type*} {x : ι → ℝ} :
    IsUnitIntervalVec x ↔ ∀ i : ι, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- Every binary vector lies in `[0, 1]^ι`. -/
theorem IsBinaryVec.isUnitIntervalVec {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsUnitIntervalVec x := fun i ↦ (hx i).mem_Icc

/-- A mixed-binary optimization program with binary variables `x : ι → ℝ`, auxiliary variables
`y : γ`, objective `obj`, and underlying constraint set `constraintSet`. -/
@[ext]
structure MixedBinaryProgram (ι γ : Type*) where
  /-- Objective functional to minimize. -/
  obj : (ι → ℝ) → γ → ℝ
  /-- Underlying constraint set on `(x, y)` before imposing integrality or unit-box bounds. -/
  constraintSet : Set ((ι → ℝ) × γ)

namespace MixedBinaryProgram
variable {ι γ : Type*} (P : MixedBinaryProgram ι γ)

/-- Predicate asserting that `(x, y)` lies in `P.constraintSet`. -/
def Constraints (x : ι → ℝ) (y : γ) : Prop := (x, y) ∈ P.constraintSet

@[simp, grind =]
lemma constraints_iff {x : ι → ℝ} {y : γ} : P.Constraints x y ↔ (x, y) ∈ P.constraintSet := Iff.rfl

/-- MIP feasibility: `x` is binary and satisfies `P.Constraints x y`. -/
def IsMIPFeasible (x : ι → ℝ) (y : γ) : Prop := IsBinaryVec x ∧ P.Constraints x y

@[simp, grind =]
lemma isMIPFeasible_iff {x : ι → ℝ} {y : γ} :
    P.IsMIPFeasible x y ↔ IsBinaryVec x ∧ P.Constraints x y := Iff.rfl

/-- LP relaxation feasibility: `x ∈ [0, 1]^ι` and satisfies `P.Constraints x y`. -/
def IsLPRelaxFeasible (x : ι → ℝ) (y : γ) : Prop := IsUnitIntervalVec x ∧ P.Constraints x y

@[simp, grind =]
lemma isLPRelaxFeasible_iff {x : ι → ℝ} {y : γ} :
    P.IsLPRelaxFeasible x y ↔ IsUnitIntervalVec x ∧ P.Constraints x y := Iff.rfl

end MixedBinaryProgram

/-- Relative integrality gap `(optIP - optLP) / optIP`. -/
noncomputable def relativeIntegralityGap (optIP optLP : ℝ) : ℝ := (optIP - optLP) / optIP

lemma relativeIntegralityGap_def (optIP optLP : ℝ) :
    relativeIntegralityGap optIP optLP = (optIP - optLP) / optIP := rfl

@[simp, grind =]
lemma relativeIntegralityGap_apply (optIP optLP : ℝ) :
    relativeIntegralityGap optIP optLP = (optIP - optLP) / optIP := rfl

/-- For `0 < optIP`, increasing `optLP` monotonically reduces `relativeIntegralityGap`. -/
theorem relativeIntegralityGap_antitone_optLP {optIP optLP₁ optLP₂ : ℝ} (hPos : 0 < optIP)
    (hLe : optLP₁ ≤ optLP₂) :
    relativeIntegralityGap optIP optLP₂ ≤ relativeIntegralityGap optIP optLP₁ :=
  div_le_div_of_nonneg_right (sub_le_sub_left hLe optIP) hPos.le

/-- Relative optimality gap `(inc - lb) / inc`. -/
noncomputable def relativeOptimalityGap (inc lb : ℝ) : ℝ := (inc - lb) / inc

lemma relativeOptimalityGap_def (inc lb : ℝ) :
    relativeOptimalityGap inc lb = (inc - lb) / inc := rfl

@[simp, grind =]
lemma relativeOptimalityGap_apply (inc lb : ℝ) :
    relativeOptimalityGap inc lb = (inc - lb) / inc := rfl

/-- For `0 < inc` and `lb ≤ inc`, the relative optimality gap is nonnegative. -/
theorem relativeOptimalityGap_nonneg {inc lb : ℝ} (hPos : 0 < inc) (hLe : lb ≤ inc) :
    0 ≤ relativeOptimalityGap inc lb :=
  div_nonneg (sub_nonneg.mpr hLe) hPos.le

end SharedBinaryAndMILP

open scoped Kronecker Matrix

namespace TwoLevelMILP

/-! ### Generic two-stage MILP -/

section GenericMILP

/-- Generic two-stage mixed-integer linear program (MILP) with `m` first-stage binary
variables, `n` blocks of `δ` second-stage variables per class `(x, v, w)`, and coupling
constraints indexed by `R`: minimize `aᵀ y + bᵀ x + cᵀ v + dᵀ w` subject to
`A y + B x + C v + D w ≤ f`, `y ∈ {0, 1}^m`, `x ∈ {0, 1}^(n × δ)`, `L x ≤ v ≤ U x`,
and `0 ≤ w`. -/
@[ext]
structure TwoStageMILP (m n δ : ℕ) (R : Type*) where
  /-- First-stage objective cost vector `a : Fin m → ℝ`. -/
  a : Fin m → ℝ
  /-- Second-stage binary variable objective cost vector `b : Fin n × Fin δ → ℝ`. -/
  b : Fin n × Fin δ → ℝ
  /-- Second-stage switched continuous variable objective cost vector `c : Fin n × Fin δ → ℝ`. -/
  c : Fin n × Fin δ → ℝ
  /-- Second-stage nonnegative continuous variable objective cost vector
  `d : Fin n × Fin δ → ℝ`. -/
  d : Fin n × Fin δ → ℝ
  /-- Coupling constraint matrix `A : Matrix R (Fin m) ℝ` for first-stage variables `y`. -/
  A : Matrix R (Fin m) ℝ
  /-- Coupling constraint matrix `B : Matrix R (Fin n × Fin δ) ℝ` for binary variables `x`. -/
  B : Matrix R (Fin n × Fin δ) ℝ
  /-- Coupling constraint matrix `C : Matrix R (Fin n × Fin δ) ℝ` for switched variables `v`. -/
  C : Matrix R (Fin n × Fin δ) ℝ
  /-- Coupling constraint matrix `D : Matrix R (Fin n × Fin δ) ℝ` for nonnegative
  variables `w`. -/
  D : Matrix R (Fin n × Fin δ) ℝ
  /-- Coupling constraint right-hand side vector `f : R → ℝ`. -/
  f : R → ℝ
  /-- Lower linking bound `L` in `L * x ≤ v`. -/
  L : ℝ
  /-- Upper linking bound `U` in `v ≤ U * x`. -/
  U : ℝ

/-- Decision vector `(y, x, v, w)` for a two-stage MILP with `m` first-stage variables and `n`
blocks of `δ` second-stage variables per class. -/
@[ext]
structure Point (m n δ : ℕ) where
  /-- First-stage variables `y : Fin m → ℝ`. -/
  y : Fin m → ℝ
  /-- Second-stage binary variables `x : Fin n × Fin δ → ℝ`. -/
  x : Fin n × Fin δ → ℝ
  /-- Second-stage switched continuous variables `v : Fin n × Fin δ → ℝ`. -/
  v : Fin n × Fin δ → ℝ
  /-- Second-stage nonnegative continuous variables `w : Fin n × Fin δ → ℝ`. -/
  w : Fin n × Fin δ → ℝ

namespace TwoStageMILP

variable {m n δ : ℕ} {R : Type*} (P : TwoStageMILP m n δ R) (pt : Point m n δ)

/-- Objective value `aᵀ y + bᵀ x + cᵀ v + dᵀ w` of a two-stage MILP `P` at point `pt`. -/
def obj : ℝ := P.a ⬝ᵥ pt.y + P.b ⬝ᵥ pt.x + P.c ⬝ᵥ pt.v + P.d ⬝ᵥ pt.w

lemma obj_def : P.obj pt = P.a ⬝ᵥ pt.y + P.b ⬝ᵥ pt.x + P.c ⬝ᵥ pt.v + P.d ⬝ᵥ pt.w := rfl

@[simp, grind =]
lemma obj_apply : P.obj pt = P.a ⬝ᵥ pt.y + P.b ⬝ᵥ pt.x + P.c ⬝ᵥ pt.v + P.d ⬝ᵥ pt.w := rfl

/-- Left-hand side `A y + B x + C v + D w` of the coupling constraints of `P` at point `pt`. -/
def constraintLHS : R → ℝ := P.A *ᵥ pt.y + P.B *ᵥ pt.x + P.C *ᵥ pt.v + P.D *ᵥ pt.w

lemma constraintLHS_def :
    P.constraintLHS pt = P.A *ᵥ pt.y + P.B *ᵥ pt.x + P.C *ᵥ pt.v + P.D *ᵥ pt.w := rfl

@[simp, grind =]
lemma constraintLHS_apply (r : R) :
    P.constraintLHS pt r =
      (P.A *ᵥ pt.y) r + (P.B *ᵥ pt.x) r + (P.C *ᵥ pt.v) r + (P.D *ᵥ pt.w) r := rfl

/-- Feasibility of a decision vector `pt` in the two-stage MILP `P`: coupling inequalities
`constraintLHS P pt r ≤ P.f r`, binary integrality of `pt.y` and `pt.x`, switching bounds
`P.L * pt.x t ≤ pt.v t ≤ P.U * pt.x t`, and nonnegativity `0 ≤ pt.w t`. -/
def IsFeasible : Prop :=
  (∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
    IsBinaryVec pt.y ∧
    IsBinaryVec pt.x ∧
    (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
    (∀ t, 0 ≤ pt.w t)

lemma isFeasible_def :
    P.IsFeasible pt =
      ((∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
        IsBinaryVec pt.y ∧
        IsBinaryVec pt.x ∧
        (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
        (∀ t, 0 ≤ pt.w t)) := rfl

@[simp, grind =]
lemma isFeasible_iff :
    P.IsFeasible pt ↔
      (∀ r : R, P.constraintLHS pt r ≤ P.f r) ∧
        IsBinaryVec pt.y ∧
        IsBinaryVec pt.x ∧
        (∀ t, P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t) ∧
        (∀ t, 0 ≤ pt.w t) := Iff.rfl

variable {P pt}

lemma IsFeasible.constraints (h : P.IsFeasible pt) (r : R) : P.constraintLHS pt r ≤ P.f r := h.1 r
lemma IsFeasible.y_binary (h : P.IsFeasible pt) : IsBinaryVec pt.y := h.2.1
lemma IsFeasible.x_binary (h : P.IsFeasible pt) : IsBinaryVec pt.x := h.2.2.1
lemma IsFeasible.v_bounds (h : P.IsFeasible pt) (t : Fin n × Fin δ) :
    P.L * pt.x t ≤ pt.v t ∧ pt.v t ≤ P.U * pt.x t := h.2.2.2.1 t
lemma IsFeasible.w_nonneg (h : P.IsFeasible pt) (t : Fin n × Fin δ) : 0 ≤ pt.w t := h.2.2.2.2 t

variable (P)

/-- Feasible set of the two-stage MILP `P`. -/
def feasibleSet : Set (Point m n δ) := {pt | P.IsFeasible pt}

lemma feasibleSet_def : P.feasibleSet = {pt | P.IsFeasible pt} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {pt : Point m n δ} : pt ∈ P.feasibleSet ↔ P.IsFeasible pt := Iff.rfl

end TwoStageMILP

end GenericMILP

/-! ### Primal variable coarsening: δ-profiles and profile matrices -/

section Profiles

/-- Family of second-stage `δ`-profiles: `K` binary on/off profiles `Xbar k ∈ {0, 1}^δ`,
`I k` switched operational profiles `Vbar k j ∈ ℝ^δ` associated with each `k`, and `J`
nonnegative operational profiles `Wbar j ∈ ℝ^δ`. -/
@[ext]
structure ProfileFamily (δ K J : ℕ) (I : Fin K → ℕ) where
  /-- Binary on/off `δ`-profiles `Xbar k` for `k : Fin K`. -/
  Xbar : Fin K → Fin δ → ℝ
  /-- Switched operational `δ`-profiles `Vbar k j` for `k : Fin K` and `j : Fin (I k)`. -/
  Vbar : (k : Fin K) → Fin (I k) → Fin δ → ℝ
  /-- Nonnegative operational `δ`-profiles `Wbar j` for `j : Fin J`. -/
  Wbar : Fin J → Fin δ → ℝ

namespace ProfileFamily

variable {δ K J : ℕ} {I : Fin K → ℕ}

/-- Validity of a `δ`-profile family `Φ` with respect to bounds `L` and `U`: each `Φ.Xbar k` is
binary, each `Φ.Vbar k j` satisfies `L * Φ.Xbar k h ≤ Φ.Vbar k j h ≤ U * Φ.Xbar k h`, and each
`Φ.Wbar j` is componentwise nonnegative. -/
def IsValid (L U : ℝ) (Φ : ProfileFamily δ K J I) : Prop :=
  (∀ k, IsBinaryVec (Φ.Xbar k)) ∧
    (∀ k j h, L * Φ.Xbar k h ≤ Φ.Vbar k j h ∧ Φ.Vbar k j h ≤ U * Φ.Xbar k h) ∧
    (∀ j h, 0 ≤ Φ.Wbar j h)

lemma isValid_def (L U : ℝ) (Φ : ProfileFamily δ K J I) :
    IsValid L U Φ =
      ((∀ k, IsBinaryVec (Φ.Xbar k)) ∧
        (∀ k j h, L * Φ.Xbar k h ≤ Φ.Vbar k j h ∧ Φ.Vbar k j h ≤ U * Φ.Xbar k h) ∧
        (∀ j h, 0 ≤ Φ.Wbar j h)) := rfl

@[simp, grind =]
lemma isValid_iff {L U : ℝ} {Φ : ProfileFamily δ K J I} :
    IsValid L U Φ ↔
      (∀ k, IsBinaryVec (Φ.Xbar k)) ∧
        (∀ k j h, L * Φ.Xbar k h ≤ Φ.Vbar k j h ∧ Φ.Vbar k j h ≤ U * Φ.Xbar k h) ∧
        (∀ j h, 0 ≤ Φ.Wbar j h) := Iff.rfl

lemma IsValid.xbar_binary {L U : ℝ} {Φ : ProfileFamily δ K J I} (h : IsValid L U Φ)
    (k : Fin K) : IsBinaryVec (Φ.Xbar k) := h.1 k

lemma IsValid.vbar_bounds {L U : ℝ} {Φ : ProfileFamily δ K J I} (h : IsValid L U Φ)
    (k : Fin K) (j : Fin (I k)) (t : Fin δ) :
    L * Φ.Xbar k t ≤ Φ.Vbar k j t ∧ Φ.Vbar k j t ≤ U * Φ.Xbar k t := h.2.1 k j t

lemma IsValid.wbar_nonneg {L U : ℝ} {Φ : ProfileFamily δ K J I} (h : IsValid L U Φ)
    (j : Fin J) (t : Fin δ) : 0 ≤ Φ.Wbar j t := h.2.2 j t

variable (Φ : ProfileFamily δ K J I)

/-- Profile matrix `[X̄₁ : ⋯ : X̄_K] : Matrix (Fin δ) (Fin K) ℝ` whose columns are the
on/off `δ`-profiles. -/
def XMat : Matrix (Fin δ) (Fin K) ℝ := Matrix.of fun h k ↦ Φ.Xbar k h

lemma XMat_def : Φ.XMat = Matrix.of fun h k ↦ Φ.Xbar k h := rfl

@[simp, grind =]
lemma XMat_apply (h : Fin δ) (k : Fin K) : Φ.XMat h k = Φ.Xbar k h := rfl

/-- Profile matrix `[V̄₁₁ : ⋯ : V̄_{K I_K}] : Matrix (Fin δ) (Σ k, Fin (I k)) ℝ` whose columns
are all switched operational `δ`-profiles. -/
def VMat : Matrix (Fin δ) (Σ k : Fin K, Fin (I k)) ℝ := Matrix.of fun h kj ↦ Φ.Vbar kj.1 kj.2 h

lemma VMat_def : Φ.VMat = Matrix.of fun h kj ↦ Φ.Vbar kj.1 kj.2 h := rfl

@[simp, grind =]
lemma VMat_apply (h : Fin δ) (kj : Σ k : Fin K, Fin (I k)) :
    Φ.VMat h kj = Φ.Vbar kj.1 kj.2 h := rfl

/-- Profile matrix `[W̄₁ : ⋯ : W̄_J] : Matrix (Fin δ) (Fin J) ℝ` whose columns are the
nonnegative operational `δ`-profiles. -/
def WMat : Matrix (Fin δ) (Fin J) ℝ := Matrix.of fun h j ↦ Φ.Wbar j h

lemma WMat_def : Φ.WMat = Matrix.of fun h j ↦ Φ.Wbar j h := rfl

@[simp, grind =]
lemma WMat_apply (h : Fin δ) (j : Fin J) : Φ.WMat h j = Φ.Wbar j h := rfl

end ProfileFamily

end Profiles

/-! ### Aggregated matrices, cost vectors, lifting, and semi-coarse MILP -/

section KroneckerBlockHelpers

private lemma mul_id_kronecker_apply {n δ : ℕ} {R α : Type*}
    (E : Matrix R (Fin n × Fin δ) ℝ) (M : Matrix (Fin δ) α ℝ)
    (r : R) (i : Fin n) (a : α) :
    (E * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M)) r (i, a) = ∑ h : Fin δ, E r (i, h) * M h a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma id_kronecker_transpose_mulVec_apply {n δ : ℕ} {α : Type*}
    (M : Matrix (Fin δ) α ℝ) (u : Fin n × Fin δ → ℝ) (i : Fin n) (a : α) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M)ᵀ *ᵥ u) (i, a) = ∑ h : Fin δ, u (i, h) * M h a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun h _ ↦ mul_comm _ _

private lemma id_kronecker_mulVec_apply {n δ : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin δ) α ℝ) (z : Fin n × α → ℝ) (i : Fin n) (h : Fin δ) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) *ᵥ z) (i, h) = ∑ a : α, z (i, a) * M h a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

end KroneckerBlockHelpers

section AggregatedDataAndSemiCoarse

variable {m n δ K J : ℕ} {I : Fin K → ℕ} {R : Type*}

/-- Aggregated second-stage binary constraint matrix `[B₁ X̄ : ⋯ : B_n X̄]`. -/
def aggB (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Matrix R (Fin n × Fin K) ℝ :=
  Matrix.of fun r ik ↦ ∑ h : Fin δ, P.B r (ik.1, h) * Φ.Xbar ik.2 h

lemma aggB_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggB P Φ = Matrix.of fun r ik ↦ ∑ h : Fin δ, P.B r (ik.1, h) * Φ.Xbar ik.2 h := rfl

@[simp, grind =]
lemma aggB_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (r : R) (ik : Fin n × Fin K) :
    aggB P Φ r ik = ∑ h : Fin δ, P.B r (ik.1, h) * Φ.Xbar ik.2 h := rfl

/-- Kronecker representation of `aggB`: `aggB P Φ = P.B * (I ⊗ₖ Φ.XMat)`. -/
theorem aggB_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggB P Φ = P.B * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.XMat) := by
  ext r ⟨i, k⟩
  exact (mul_id_kronecker_apply P.B Φ.XMat r i k).symm

/-- Aggregated second-stage switched-continuous constraint matrix `[C₁ V̄ : ⋯ : C_n V̄]`. -/
def aggC (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Matrix R (Fin n × (Σ k : Fin K, Fin (I k))) ℝ :=
  Matrix.of fun r ikj ↦ ∑ h : Fin δ, P.C r (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h

lemma aggC_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggC P Φ =
      Matrix.of fun r ikj ↦ ∑ h : Fin δ, P.C r (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h := rfl

@[simp, grind =]
lemma aggC_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (r : R) (ikj : Fin n × (Σ k : Fin K, Fin (I k))) :
    aggC P Φ r ikj = ∑ h : Fin δ, P.C r (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h := rfl

/-- Kronecker representation of `aggC`: `aggC P Φ = P.C * (I ⊗ₖ Φ.VMat)`. -/
theorem aggC_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggC P Φ = P.C * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.VMat) := by
  ext r ⟨i, kj⟩
  exact (mul_id_kronecker_apply P.C Φ.VMat r i kj).symm

/-- Aggregated second-stage nonnegative-continuous constraint matrix `[D₁ W̄ : ⋯ : D_n W̄]`. -/
def aggD (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Matrix R (Fin n × Fin J) ℝ :=
  Matrix.of fun r ij ↦ ∑ h : Fin δ, P.D r (ij.1, h) * Φ.Wbar ij.2 h

lemma aggD_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggD P Φ = Matrix.of fun r ij ↦ ∑ h : Fin δ, P.D r (ij.1, h) * Φ.Wbar ij.2 h := rfl

@[simp, grind =]
lemma aggD_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (r : R) (ij : Fin n × Fin J) :
    aggD P Φ r ij = ∑ h : Fin δ, P.D r (ij.1, h) * Φ.Wbar ij.2 h := rfl

/-- Kronecker representation of `aggD`: `aggD P Φ = P.D * (I ⊗ₖ Φ.WMat)`. -/
theorem aggD_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggD P Φ = P.D * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.WMat) := by
  ext r ⟨i, j⟩
  exact (mul_id_kronecker_apply P.D Φ.WMat r i j).symm

/-- Aggregated objective cost vector for profile indicators `xbar`. -/
def aggb (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) : Fin n × Fin K → ℝ :=
  fun ik ↦ ∑ h : Fin δ, P.b (ik.1, h) * Φ.Xbar ik.2 h

lemma aggb_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggb P Φ = fun ik ↦ ∑ h : Fin δ, P.b (ik.1, h) * Φ.Xbar ik.2 h := rfl

@[simp, grind =]
lemma aggb_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) (ik : Fin n × Fin K) :
    aggb P Φ ik = ∑ h : Fin δ, P.b (ik.1, h) * Φ.Xbar ik.2 h := rfl

/-- Kronecker transpose representation of `aggb`: `aggb P Φ = (I ⊗ₖ Φ.XMat)ᵀ *ᵥ P.b`. -/
theorem aggb_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggb P Φ = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.XMat)ᵀ *ᵥ P.b := by
  ext ⟨i, k⟩
  exact (id_kronecker_transpose_mulVec_apply Φ.XMat P.b i k).symm

/-- Aggregated objective cost vector for switched profile weights `vbar`. -/
def aggc (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Fin n × (Σ k : Fin K, Fin (I k)) → ℝ :=
  fun ikj ↦ ∑ h : Fin δ, P.c (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h

lemma aggc_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggc P Φ = fun ikj ↦ ∑ h : Fin δ, P.c (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h := rfl

@[simp, grind =]
lemma aggc_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (ikj : Fin n × (Σ k : Fin K, Fin (I k))) :
    aggc P Φ ikj = ∑ h : Fin δ, P.c (ikj.1, h) * Φ.Vbar ikj.2.1 ikj.2.2 h := rfl

/-- Kronecker transpose representation of `aggc`: `aggc P Φ = (I ⊗ₖ Φ.VMat)ᵀ *ᵥ P.c`. -/
theorem aggc_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggc P Φ = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.VMat)ᵀ *ᵥ P.c := by
  ext ⟨i, kj⟩
  exact (id_kronecker_transpose_mulVec_apply Φ.VMat P.c i kj).symm

/-- Aggregated objective cost vector for nonnegative profile weights `wbar`. -/
def aggd (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) : Fin n × Fin J → ℝ :=
  fun ij ↦ ∑ h : Fin δ, P.d (ij.1, h) * Φ.Wbar ij.2 h

lemma aggd_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggd P Φ = fun ij ↦ ∑ h : Fin δ, P.d (ij.1, h) * Φ.Wbar ij.2 h := rfl

@[simp, grind =]
lemma aggd_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) (ij : Fin n × Fin J) :
    aggd P Φ ij = ∑ h : Fin δ, P.d (ij.1, h) * Φ.Wbar ij.2 h := rfl

/-- Kronecker transpose representation of `aggd`: `aggd P Φ = (I ⊗ₖ Φ.WMat)ᵀ *ᵥ P.d`. -/
theorem aggd_eq_kronecker (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    aggd P Φ = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.WMat)ᵀ *ᵥ P.d := by
  ext ⟨i, j⟩
  exact (id_kronecker_transpose_mulVec_apply Φ.WMat P.d i j).symm

/-- Decision vector `(y, x̄, v̄, w̄)` in the semi-coarse and coarse MILP formulations, where
the second-stage variables represent weights on the `δ`-profiles across `n` blocks. -/
@[ext]
structure SemiCoarsePoint (m n K J : ℕ) (I : Fin K → ℕ) where
  /-- First-stage decision vector `y : Fin m → ℝ`. -/
  y : Fin m → ℝ
  /-- Profile selection variables `x̄_{ik}` for block `i : Fin n` and profile `k : Fin K`. -/
  xbar : Fin n × Fin K → ℝ
  /-- Convex-combination weights `v̄_{ijk}` for block `i : Fin n` and profile
  `⟨k, j⟩ : Σ k, Fin (I k)`. -/
  vbar : Fin n × (Σ k : Fin K, Fin (I k)) → ℝ
  /-- Convex-combination weights `w̄_{ij}` for block `i : Fin n` and profile `j : Fin J`. -/
  wbar : Fin n × Fin J → ℝ

/-- Lifting map reconstructing fine-scale variables `(y, x, v, w)` from a semi-coarse point `pt`
and profile family `Φ`: `x_i = ∑_k x̄_{ik} X̄_k`, `v_i = ∑_{k,j} v̄_{ijk} V̄_{jk}`, and
`w_i = ∑_j w̄_{ij} W̄_j`. -/
def liftPoint (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) : Point m n δ where
  y := pt.y
  x := fun ih ↦ ∑ k, pt.xbar (ih.1, k) * Φ.Xbar k ih.2
  v := fun ih ↦ ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (ih.1, kj) * Φ.Vbar kj.1 kj.2 ih.2
  w := fun ih ↦ ∑ j, pt.wbar (ih.1, j) * Φ.Wbar j ih.2

lemma liftPoint_def (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    liftPoint Φ pt =
      { y := pt.y
        x := fun ih ↦ ∑ k, pt.xbar (ih.1, k) * Φ.Xbar k ih.2
        v := fun ih ↦ ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (ih.1, kj) * Φ.Vbar kj.1 kj.2 ih.2
        w := fun ih ↦ ∑ j, pt.wbar (ih.1, j) * Φ.Wbar j ih.2 } := rfl

@[simp, grind =]
lemma liftPoint_y (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    (liftPoint Φ pt).y = pt.y := rfl

@[simp, grind =]
lemma liftPoint_x (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I)
    (ih : Fin n × Fin δ) :
    (liftPoint Φ pt).x ih = ∑ k, pt.xbar (ih.1, k) * Φ.Xbar k ih.2 := rfl

@[simp, grind =]
lemma liftPoint_v (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I)
    (ih : Fin n × Fin δ) :
    (liftPoint Φ pt).v ih =
      ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (ih.1, kj) * Φ.Vbar kj.1 kj.2 ih.2 := rfl

@[simp, grind =]
lemma liftPoint_w (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I)
    (ih : Fin n × Fin δ) :
    (liftPoint Φ pt).w ih = ∑ j, pt.wbar (ih.1, j) * Φ.Wbar j ih.2 := rfl

/-- Kronecker expression for the lifted `x` component:
`(liftPoint Φ pt).x = (I ⊗ₖ Φ.XMat) *ᵥ pt.xbar`. -/
theorem liftPoint_x_eq_kronecker (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    (liftPoint Φ pt).x = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.XMat) *ᵥ pt.xbar := by
  ext ⟨i, h⟩
  exact (id_kronecker_mulVec_apply Φ.XMat pt.xbar i h).symm

/-- Kronecker expression for the lifted `v` component:
`(liftPoint Φ pt).v = (I ⊗ₖ Φ.VMat) *ᵥ pt.vbar`. -/
theorem liftPoint_v_eq_kronecker (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    (liftPoint Φ pt).v = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.VMat) *ᵥ pt.vbar := by
  ext ⟨i, h⟩
  exact (id_kronecker_mulVec_apply Φ.VMat pt.vbar i h).symm

/-- Kronecker expression for the lifted `w` component:
`(liftPoint Φ pt).w = (I ⊗ₖ Φ.WMat) *ᵥ pt.wbar`. -/
theorem liftPoint_w_eq_kronecker (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    (liftPoint Φ pt).w = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.WMat) *ᵥ pt.wbar := by
  ext ⟨i, h⟩
  exact (id_kronecker_mulVec_apply Φ.WMat pt.wbar i h).symm

/-- Matrix-vector lifting identity for `aggB`: `aggB P Φ *ᵥ pt.xbar = P.B *ᵥ (liftPoint Φ pt).x`. -/
theorem aggB_mulVec_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggB P Φ *ᵥ pt.xbar = P.B *ᵥ (liftPoint Φ pt).x := by
  rw [aggB_eq_kronecker, liftPoint_x_eq_kronecker, Matrix.mulVec_mulVec]

/-- Matrix-vector lifting identity for `aggC`: `aggC P Φ *ᵥ pt.vbar = P.C *ᵥ (liftPoint Φ pt).v`. -/
theorem aggC_mulVec_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggC P Φ *ᵥ pt.vbar = P.C *ᵥ (liftPoint Φ pt).v := by
  rw [aggC_eq_kronecker, liftPoint_v_eq_kronecker, Matrix.mulVec_mulVec]

/-- Matrix-vector lifting identity for `aggD`: `aggD P Φ *ᵥ pt.wbar = P.D *ᵥ (liftPoint Φ pt).w`. -/
theorem aggD_mulVec_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggD P Φ *ᵥ pt.wbar = P.D *ᵥ (liftPoint Φ pt).w := by
  rw [aggD_eq_kronecker, liftPoint_w_eq_kronecker, Matrix.mulVec_mulVec]

/-- Objective lifting identity for `aggb`: `aggb P Φ ⬝ᵥ pt.xbar = P.b ⬝ᵥ (liftPoint Φ pt).x`. -/
theorem aggb_dotProduct_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggb P Φ ⬝ᵥ pt.xbar = P.b ⬝ᵥ (liftPoint Φ pt).x := by
  rw [aggb_eq_kronecker, liftPoint_x_eq_kronecker, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- Objective lifting identity for `aggc`: `aggc P Φ ⬝ᵥ pt.vbar = P.c ⬝ᵥ (liftPoint Φ pt).v`. -/
theorem aggc_dotProduct_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggc P Φ ⬝ᵥ pt.vbar = P.c ⬝ᵥ (liftPoint Φ pt).v := by
  rw [aggc_eq_kronecker, liftPoint_v_eq_kronecker, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- Objective lifting identity for `aggd`: `aggd P Φ ⬝ᵥ pt.wbar = P.d ⬝ᵥ (liftPoint Φ pt).w`. -/
theorem aggd_dotProduct_eq (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    aggd P Φ ⬝ᵥ pt.wbar = P.d ⬝ᵥ (liftPoint Φ pt).w := by
  rw [aggd_eq_kronecker, liftPoint_w_eq_kronecker, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- Coupling constraint left-hand side `A y + B̄ x̄ + C̄ v̄ + D̄ w̄` of the semi-coarse model. -/
def semiCoarseConstraintLHS (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) : R → ℝ :=
  P.A *ᵥ pt.y + aggB P Φ *ᵥ pt.xbar + aggC P Φ *ᵥ pt.vbar + aggD P Φ *ᵥ pt.wbar

lemma semiCoarseConstraintLHS_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    semiCoarseConstraintLHS P Φ pt =
      P.A *ᵥ pt.y + aggB P Φ *ᵥ pt.xbar + aggC P Φ *ᵥ pt.vbar + aggD P Φ *ᵥ pt.wbar := rfl

@[simp, grind =]
lemma semiCoarseConstraintLHS_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) (r : R) :
    semiCoarseConstraintLHS P Φ pt r =
      (P.A *ᵥ pt.y) r + (aggB P Φ *ᵥ pt.xbar) r + (aggC P Φ *ᵥ pt.vbar) r +
        (aggD P Φ *ᵥ pt.wbar) r := rfl

/-- Exact equality between the semi-coarse and fine-scale coupling constraint left-hand sides:
`semiCoarseConstraintLHS P Φ pt = P.constraintLHS (liftPoint Φ pt)`. -/
theorem semiCoarseConstraintLHS_eq_liftPoint (P : TwoStageMILP m n δ R)
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    semiCoarseConstraintLHS P Φ pt = P.constraintLHS (liftPoint Φ pt) := by
  rw [semiCoarseConstraintLHS_def, TwoStageMILP.constraintLHS_def, liftPoint_y,
    aggB_mulVec_eq, aggC_mulVec_eq, aggD_mulVec_eq]

/-- Objective function `aᵀ y + b̄ᵀ x̄ + c̄ᵀ v̄ + d̄ᵀ w̄` of the semi-coarse and coarse models. -/
def semiCoarseObj (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) : ℝ :=
  P.a ⬝ᵥ pt.y + aggb P Φ ⬝ᵥ pt.xbar + aggc P Φ ⬝ᵥ pt.vbar + aggd P Φ ⬝ᵥ pt.wbar

lemma semiCoarseObj_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    semiCoarseObj P Φ pt =
      P.a ⬝ᵥ pt.y + aggb P Φ ⬝ᵥ pt.xbar + aggc P Φ ⬝ᵥ pt.vbar + aggd P Φ ⬝ᵥ pt.wbar := rfl

@[simp, grind =]
lemma semiCoarseObj_apply (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    semiCoarseObj P Φ pt =
      P.a ⬝ᵥ pt.y + aggb P Φ ⬝ᵥ pt.xbar + aggc P Φ ⬝ᵥ pt.vbar + aggd P Φ ⬝ᵥ pt.wbar := rfl

/-- Exact equality between the semi-coarse and fine-scale objective values:
`semiCoarseObj P Φ pt = P.obj (liftPoint Φ pt)`. -/
theorem semiCoarseObj_eq_liftPoint (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    semiCoarseObj P Φ pt = P.obj (liftPoint Φ pt) := by
  rw [semiCoarseObj_def, TwoStageMILP.obj_def, liftPoint_y, aggb_dotProduct_eq,
    aggc_dotProduct_eq, aggd_dotProduct_eq]

/-- Profile-level MILP feasibility constraints on a `SemiCoarsePoint`: binary `y` and `xbar`
with at most one active profile per block `i`, unit-interval `vbar` summing over `Fin (I k)` to
`xbar (i, k)` and summing over all `(k, j)` to at most `1`, and unit-interval `wbar` summing to
at most `1` per block. -/
def IsSemiCoarseProfileFeasible (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsBinaryVec pt.y ∧
    IsBinaryVec pt.xbar ∧
    (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
    IsUnitIntervalVec pt.vbar ∧
    (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
    (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
    IsUnitIntervalVec pt.wbar ∧
    (∀ i, ∑ j, pt.wbar (i, j) ≤ 1)

lemma isSemiCoarseProfileFeasible_def (pt : SemiCoarsePoint m n K J I) :
    IsSemiCoarseProfileFeasible pt =
      (IsBinaryVec pt.y ∧
        IsBinaryVec pt.xbar ∧
        (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
        IsUnitIntervalVec pt.vbar ∧
        (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
        IsUnitIntervalVec pt.wbar ∧
        (∀ i, ∑ j, pt.wbar (i, j) ≤ 1)) := rfl

@[simp, grind =]
lemma isSemiCoarseProfileFeasible_iff {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseProfileFeasible pt ↔
      IsBinaryVec pt.y ∧
        IsBinaryVec pt.xbar ∧
        (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
        IsUnitIntervalVec pt.vbar ∧
        (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
        IsUnitIntervalVec pt.wbar ∧
        (∀ i, ∑ j, pt.wbar (i, j) ≤ 1) := Iff.rfl

/-- The total weight `∑ kj, pt.vbar (i, kj) ≤ 1` follows automatically from
`∑ j, pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)` and `∑ k, pt.xbar (i, k) ≤ 1`. -/
theorem sum_vbar_le_one_of_sum_eq_xbar (pt : SemiCoarsePoint m n K J I)
    (hxSum : ∀ i, ∑ k, pt.xbar (i, k) ≤ 1)
    (hvSum : ∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k))
    (i : Fin n) :
    ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1 := by
  rw [Fintype.sum_sigma]
  calc
    ∑ k : Fin K, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = ∑ k : Fin K, pt.xbar (i, k) :=
      Finset.sum_congr rfl fun k _ ↦ hvSum i k
    _ ≤ 1 := hxSum i

/-- Constructor for `IsSemiCoarseProfileFeasible` deriving the redundant total-sum bound on
`pt.vbar` from `∑ j, pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)` and `∑ k, pt.xbar (i, k) ≤ 1`. -/
theorem isSemiCoarseProfileFeasible_of_sum_eq_xbar {pt : SemiCoarsePoint m n K J I}
    (hy : IsBinaryVec pt.y) (hx : IsBinaryVec pt.xbar)
    (hxSum : ∀ i, ∑ k, pt.xbar (i, k) ≤ 1)
    (hv : IsUnitIntervalVec pt.vbar)
    (hvSum : ∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k))
    (hw : IsUnitIntervalVec pt.wbar)
    (hwSum : ∀ i, ∑ j, pt.wbar (i, j) ≤ 1) :
    IsSemiCoarseProfileFeasible pt :=
  ⟨hy, hx, hxSum, hv, hvSum, sum_vbar_le_one_of_sum_eq_xbar pt hxSum hvSum, hw, hwSum⟩

lemma IsSemiCoarseProfileFeasible.y_binary {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) : IsBinaryVec pt.y := h.1
lemma IsSemiCoarseProfileFeasible.xbar_binary {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) : IsBinaryVec pt.xbar := h.2.1
lemma IsSemiCoarseProfileFeasible.sum_xbar_le_one {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) (i : Fin n) : ∑ k, pt.xbar (i, k) ≤ 1 := h.2.2.1 i
lemma IsSemiCoarseProfileFeasible.vbar_unit {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) : IsUnitIntervalVec pt.vbar := h.2.2.2.1
lemma IsSemiCoarseProfileFeasible.sum_vbar_eq {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) (i : Fin n) (k : Fin K) :
    ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k) := h.2.2.2.2.1 i k
lemma IsSemiCoarseProfileFeasible.sum_vbar_le_one {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) (i : Fin n) :
    ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1 := h.2.2.2.2.2.1 i
lemma IsSemiCoarseProfileFeasible.wbar_unit {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) : IsUnitIntervalVec pt.wbar := h.2.2.2.2.2.2.1
lemma IsSemiCoarseProfileFeasible.sum_wbar_le_one {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) (i : Fin n) : ∑ j, pt.wbar (i, j) ≤ 1 :=
  h.2.2.2.2.2.2.2 i

/-- LP-relaxed profile-level constraints on a `SemiCoarsePoint`: binary constraints on `pt.y`
and `pt.xbar` are relaxed to unit-interval bounds `[0, 1]`. -/
def IsSemiCoarseLPProfileFeasible (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsUnitIntervalVec pt.y ∧
    IsUnitIntervalVec pt.xbar ∧
    (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
    IsUnitIntervalVec pt.vbar ∧
    (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
    (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
    IsUnitIntervalVec pt.wbar ∧
    (∀ i, ∑ j, pt.wbar (i, j) ≤ 1)

lemma isSemiCoarseLPProfileFeasible_def (pt : SemiCoarsePoint m n K J I) :
    IsSemiCoarseLPProfileFeasible pt =
      (IsUnitIntervalVec pt.y ∧
        IsUnitIntervalVec pt.xbar ∧
        (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
        IsUnitIntervalVec pt.vbar ∧
        (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
        IsUnitIntervalVec pt.wbar ∧
        (∀ i, ∑ j, pt.wbar (i, j) ≤ 1)) := rfl

@[simp, grind =]
lemma isSemiCoarseLPProfileFeasible_iff {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseLPProfileFeasible pt ↔
      IsUnitIntervalVec pt.y ∧
        IsUnitIntervalVec pt.xbar ∧
        (∀ i, ∑ k, pt.xbar (i, k) ≤ 1) ∧
        IsUnitIntervalVec pt.vbar ∧
        (∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)) ∧
        (∀ i, ∑ kj : Σ k : Fin K, Fin (I k), pt.vbar (i, kj) ≤ 1) ∧
        IsUnitIntervalVec pt.wbar ∧
        (∀ i, ∑ j, pt.wbar (i, j) ≤ 1) := Iff.rfl

/-- Constructor for `IsSemiCoarseLPProfileFeasible` deriving the total-sum bound on `pt.vbar`
from `∑ j, pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k)` and `∑ k, pt.xbar (i, k) ≤ 1`. -/
theorem isSemiCoarseLPProfileFeasible_of_sum_eq_xbar {pt : SemiCoarsePoint m n K J I}
    (hy : IsUnitIntervalVec pt.y) (hx : IsUnitIntervalVec pt.xbar)
    (hxSum : ∀ i, ∑ k, pt.xbar (i, k) ≤ 1)
    (hv : IsUnitIntervalVec pt.vbar)
    (hvSum : ∀ i k, ∑ j : Fin (I k), pt.vbar (i, ⟨k, j⟩) = pt.xbar (i, k))
    (hw : IsUnitIntervalVec pt.wbar)
    (hwSum : ∀ i, ∑ j, pt.wbar (i, j) ≤ 1) :
    IsSemiCoarseLPProfileFeasible pt :=
  ⟨hy, hx, hxSum, hv, hvSum, sum_vbar_le_one_of_sum_eq_xbar pt hxSum hvSum, hw, hwSum⟩

/-- Every MILP-profile-feasible semi-coarse point is LP-profile-feasible. -/
theorem IsSemiCoarseProfileFeasible.isLP {pt : SemiCoarsePoint m n K J I}
    (h : IsSemiCoarseProfileFeasible pt) : IsSemiCoarseLPProfileFeasible pt :=
  ⟨h.y_binary.isUnitIntervalVec, h.xbar_binary.isUnitIntervalVec, h.2.2⟩

/-- Feasibility of `pt` in the semi-coarse MILP induced by `P` and profile family `Φ`. -/
def IsSemiCoarseFeasible (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsSemiCoarseProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r

lemma isSemiCoarseFeasible_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    IsSemiCoarseFeasible P Φ pt =
      (IsSemiCoarseProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r) := rfl

@[simp, grind =]
lemma isSemiCoarseFeasible_iff {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseFeasible P Φ pt ↔
      IsSemiCoarseProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r := Iff.rfl

/-- Feasibility of `pt` in the LP relaxation of the semi-coarse MILP. -/
def IsSemiCoarseLPFeasible (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsSemiCoarseLPProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r

lemma isSemiCoarseLPFeasible_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I)
    (pt : SemiCoarsePoint m n K J I) :
    IsSemiCoarseLPFeasible P Φ pt =
      (IsSemiCoarseLPProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r) :=
  rfl

@[simp, grind =]
lemma isSemiCoarseLPFeasible_iff {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    IsSemiCoarseLPFeasible P Φ pt ↔
      IsSemiCoarseLPProfileFeasible pt ∧ ∀ r : R, semiCoarseConstraintLHS P Φ pt r ≤ P.f r :=
  Iff.rfl

/-- Every semi-coarse MILP-feasible point is feasible in the semi-coarse LP relaxation. -/
theorem IsSemiCoarseFeasible.isLP {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} (h : IsSemiCoarseFeasible P Φ pt) :
    IsSemiCoarseLPFeasible P Φ pt :=
  ⟨h.1.isLP, h.2⟩

/-- Feasible set of the semi-coarse MILP for `(P, Φ)`. -/
def semiCoarseFeasibleSet (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Set (SemiCoarsePoint m n K J I) :=
  {pt | IsSemiCoarseFeasible P Φ pt}

lemma semiCoarseFeasibleSet_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    semiCoarseFeasibleSet P Φ = {pt | IsSemiCoarseFeasible P Φ pt} := rfl

@[simp, grind =]
lemma mem_semiCoarseFeasibleSet_iff {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    pt ∈ semiCoarseFeasibleSet P Φ ↔ IsSemiCoarseFeasible P Φ pt := Iff.rfl

/-- Feasible set of the LP relaxation of the semi-coarse MILP for `(P, Φ)`. -/
def semiCoarseLPFeasibleSet (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    Set (SemiCoarsePoint m n K J I) :=
  {pt | IsSemiCoarseLPFeasible P Φ pt}

lemma semiCoarseLPFeasibleSet_def (P : TwoStageMILP m n δ R) (Φ : ProfileFamily δ K J I) :
    semiCoarseLPFeasibleSet P Φ = {pt | IsSemiCoarseLPFeasible P Φ pt} := rfl

@[simp, grind =]
lemma mem_semiCoarseLPFeasibleSet_iff {P : TwoStageMILP m n δ R} {Φ : ProfileFamily δ K J I}
    {pt : SemiCoarsePoint m n K J I} :
    pt ∈ semiCoarseLPFeasibleSet P Φ ↔ IsSemiCoarseLPFeasible P Φ pt := Iff.rfl

/-- The semi-coarse MILP feasible set is a subset of its LP relaxation feasible set. -/
theorem semiCoarseFeasibleSet_subset_lp (P : TwoStageMILP m n δ R)
    (Φ : ProfileFamily δ K J I) :
    semiCoarseFeasibleSet P Φ ⊆ semiCoarseLPFeasibleSet P Φ :=
  fun _ h ↦ h.isLP

end AggregatedDataAndSemiCoarse

/-! ### Dual constraint coarsening, Kronecker identities, and coarse MILP -/

section DualCoarseningAndCoarseMILP

variable {m n δ K J M_c δ_c : ℕ} {I : Fin K → ℕ} {ι : Type*}

/-- Row vector `(1, …, 1) : Matrix (Fin 1) (Fin δ_c) ℝ` of all ones of length `δ_c`. -/
def onesRow (δ_c : ℕ) : Matrix (Fin 1) (Fin δ_c) ℝ := Matrix.of fun _ _ ↦ 1

lemma onesRow_def (δ_c : ℕ) : onesRow δ_c = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
lemma onesRow_apply (δ_c : ℕ) (i : Fin 1) (h : Fin δ_c) : onesRow δ_c i h = 1 := rfl

/-- Kronecker row-aggregation operator `I_{M_c} ⊗ₖ 1_{δ_c}ᵀ` reindexed to
`Matrix (Fin M_c) (Fin M_c × Fin δ_c) ℝ`, summing each block of `δ_c` consecutive constraints. -/
def rowAggOp (M_c δ_c : ℕ) : Matrix (Fin M_c) (Fin M_c × Fin δ_c) ℝ :=
  Matrix.reindex (Equiv.prodUnique (Fin M_c) (Fin 1)) (Equiv.refl _)
    ((1 : Matrix (Fin M_c) (Fin M_c) ℝ) ⊗ₖ onesRow δ_c)

lemma rowAggOp_def (M_c δ_c : ℕ) :
    rowAggOp M_c δ_c =
      Matrix.reindex (Equiv.prodUnique (Fin M_c) (Fin 1)) (Equiv.refl _)
        ((1 : Matrix (Fin M_c) (Fin M_c) ℝ) ⊗ₖ onesRow δ_c) := rfl

@[simp, grind =]
lemma rowAggOp_apply (M_c δ_c : ℕ) (g : Fin M_c) (gh : Fin M_c × Fin δ_c) :
    rowAggOp M_c δ_c g gh = if g = gh.1 then 1 else 0 := by
  simp only [rowAggOp_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodUnique_symm_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, onesRow_apply, mul_one]

/-- Row-aggregated matrix `Ê` obtained by summing blocks of `δ_c` rows of `E` across each
group `g : Fin M_c`. -/
def hatMatrix (E : Matrix (Fin M_c × Fin δ_c) ι ℝ) : Matrix (Fin M_c) ι ℝ :=
  Matrix.of fun g j ↦ ∑ h : Fin δ_c, E (g, h) j

lemma hatMatrix_def (E : Matrix (Fin M_c × Fin δ_c) ι ℝ) :
    hatMatrix E = Matrix.of fun g j ↦ ∑ h : Fin δ_c, E (g, h) j := rfl

@[simp, grind =]
lemma hatMatrix_apply (E : Matrix (Fin M_c × Fin δ_c) ι ℝ) (g : Fin M_c) (j : ι) :
    hatMatrix E g j = ∑ h : Fin δ_c, E (g, h) j := rfl

/-- Row-aggregated vector `f̂` obtained by summing blocks of `δ_c` coordinates of `f` across
each group `g : Fin M_c`. -/
def hatVec (f : Fin M_c × Fin δ_c → ℝ) : Fin M_c → ℝ :=
  fun g ↦ ∑ h : Fin δ_c, f (g, h)

lemma hatVec_def (f : Fin M_c × Fin δ_c → ℝ) :
    hatVec f = fun g ↦ ∑ h : Fin δ_c, f (g, h) := rfl

@[simp, grind =]
lemma hatVec_apply (f : Fin M_c × Fin δ_c → ℝ) (g : Fin M_c) :
    hatVec f g = ∑ h : Fin δ_c, f (g, h) := rfl

/-- `hatVec` is additive. -/
theorem hatVec_add (f₁ f₂ : Fin M_c × Fin δ_c → ℝ) :
    hatVec (f₁ + f₂) = hatVec f₁ + hatVec f₂ := by
  ext g
  simp [hatVec_apply, Finset.sum_add_distrib]

/-- `hatVec` preserves pointwise inequalities. -/
theorem hatVec_mono {f₁ f₂ : Fin M_c × Fin δ_c → ℝ} (h : ∀ r, f₁ r ≤ f₂ r) (g : Fin M_c) :
    hatVec f₁ g ≤ hatVec f₂ g :=
  Finset.sum_le_sum fun k _ ↦ h (g, k)

/-- Kronecker matrix representation of constraint aggregation:
`hatMatrix E = rowAggOp M_c δ_c * E`. -/
theorem hatMatrix_eq_rowAggOp_mul (E : Matrix (Fin M_c × Fin δ_c) ι ℝ) :
    hatMatrix E = rowAggOp M_c δ_c * E := by
  ext g j
  rw [hatMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [rowAggOp_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Kronecker vector representation of constraint aggregation:
`hatVec f = rowAggOp M_c δ_c *ᵥ f`. -/
theorem hatVec_eq_rowAggOp_mulVec (f : Fin M_c × Fin δ_c → ℝ) :
    hatVec f = rowAggOp M_c δ_c *ᵥ f := by
  ext g
  rw [hatVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [rowAggOp_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Compatibility of `hatMatrix` with matrix-vector multiplication:
`hatMatrix E *ᵥ v = hatVec (E *ᵥ v)`. -/
theorem hatMatrix_mulVec [Fintype ι] (E : Matrix (Fin M_c × Fin δ_c) ι ℝ) (v : ι → ℝ) :
    hatMatrix E *ᵥ v = hatVec (E *ᵥ v) := by
  rw [hatMatrix_eq_rowAggOp_mul, hatVec_eq_rowAggOp_mulVec, Matrix.mulVec_mulVec]

/-- Kronecker representation of `hatMatrix (aggB P Φ)`:
`hatMatrix (aggB P Φ) = rowAggOp M_c δ_c * P.B * (I ⊗ₖ Φ.XMat)`. -/
theorem hatMatrix_aggB_eq_kronecker (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) :
    hatMatrix (aggB P Φ) =
      rowAggOp M_c δ_c * P.B * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.XMat) := by
  rw [hatMatrix_eq_rowAggOp_mul, aggB_eq_kronecker, Matrix.mul_assoc]

/-- Kronecker representation of `hatMatrix (aggC P Φ)`:
`hatMatrix (aggC P Φ) = rowAggOp M_c δ_c * P.C * (I ⊗ₖ Φ.VMat)`. -/
theorem hatMatrix_aggC_eq_kronecker (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) :
    hatMatrix (aggC P Φ) =
      rowAggOp M_c δ_c * P.C * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.VMat) := by
  rw [hatMatrix_eq_rowAggOp_mul, aggC_eq_kronecker, Matrix.mul_assoc]

/-- Kronecker representation of `hatMatrix (aggD P Φ)`:
`hatMatrix (aggD P Φ) = rowAggOp M_c δ_c * P.D * (I ⊗ₖ Φ.WMat)`. -/
theorem hatMatrix_aggD_eq_kronecker (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) :
    hatMatrix (aggD P Φ) =
      rowAggOp M_c δ_c * P.D * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Φ.WMat) := by
  rw [hatMatrix_eq_rowAggOp_mul, aggD_eq_kronecker, Matrix.mul_assoc]

/-- Aggregated coupling constraint left-hand side `Â y + B̂̄ x̄ + Ĉ̄ v̄ + D̂̄ w̄` of the
coarse model. -/
def coarseConstraintLHS (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) : Fin M_c → ℝ :=
  hatMatrix P.A *ᵥ pt.y + hatMatrix (aggB P Φ) *ᵥ pt.xbar +
    hatMatrix (aggC P Φ) *ᵥ pt.vbar + hatMatrix (aggD P Φ) *ᵥ pt.wbar

lemma coarseConstraintLHS_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    coarseConstraintLHS P Φ pt =
      hatMatrix P.A *ᵥ pt.y + hatMatrix (aggB P Φ) *ᵥ pt.xbar +
        hatMatrix (aggC P Φ) *ᵥ pt.vbar + hatMatrix (aggD P Φ) *ᵥ pt.wbar := rfl

@[simp, grind =]
lemma coarseConstraintLHS_apply (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) (g : Fin M_c) :
    coarseConstraintLHS P Φ pt g =
      (hatMatrix P.A *ᵥ pt.y) g + (hatMatrix (aggB P Φ) *ᵥ pt.xbar) g +
        (hatMatrix (aggC P Φ) *ᵥ pt.vbar) g + (hatMatrix (aggD P Φ) *ᵥ pt.wbar) g := rfl

/-- Exact equality between the coarse constraint left-hand side and row aggregation of the
semi-coarse constraint left-hand side:
`coarseConstraintLHS P Φ pt = hatVec (semiCoarseConstraintLHS P Φ pt)`. -/
theorem coarseConstraintLHS_eq_hatVec (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (pt : SemiCoarsePoint m n K J I) :
    coarseConstraintLHS P Φ pt = hatVec (semiCoarseConstraintLHS P Φ pt) := by
  rw [coarseConstraintLHS_def, semiCoarseConstraintLHS_def, hatMatrix_mulVec, hatMatrix_mulVec,
    hatMatrix_mulVec, hatMatrix_mulVec, ← hatVec_add, ← hatVec_add, ← hatVec_add]

/-- Feasibility of `pt` in the coarse MILP for `(P, Φ)` augmented with violated fine-level
semi-coarse constraints indexed by `S : Finset (Fin M_c × Fin δ_c)`. -/
def IsCoarseFeasible (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c))
    (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsSemiCoarseProfileFeasible pt ∧
    (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
    (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r)

lemma isCoarseFeasible_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c))
    (pt : SemiCoarsePoint m n K J I) :
    IsCoarseFeasible P Φ S pt =
      (IsSemiCoarseProfileFeasible pt ∧
        (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
        (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r)) := rfl

@[simp, grind =]
lemma isCoarseFeasible_iff {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)}
    {Φ : ProfileFamily δ K J I} {S : Finset (Fin M_c × Fin δ_c)}
    {pt : SemiCoarsePoint m n K J I} :
    IsCoarseFeasible P Φ S pt ↔
      IsSemiCoarseProfileFeasible pt ∧
        (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
        (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r) := Iff.rfl

/-- Feasibility of `pt` in the LP relaxation of the coarse MILP augmented with constraints `S`. -/
def IsCoarseLPFeasible (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c))
    (pt : SemiCoarsePoint m n K J I) : Prop :=
  IsSemiCoarseLPProfileFeasible pt ∧
    (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
    (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r)

lemma isCoarseLPFeasible_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c))
    (pt : SemiCoarsePoint m n K J I) :
    IsCoarseLPFeasible P Φ S pt =
      (IsSemiCoarseLPProfileFeasible pt ∧
        (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
        (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r)) := rfl

@[simp, grind =]
lemma isCoarseLPFeasible_iff {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)}
    {Φ : ProfileFamily δ K J I} {S : Finset (Fin M_c × Fin δ_c)}
    {pt : SemiCoarsePoint m n K J I} :
    IsCoarseLPFeasible P Φ S pt ↔
      IsSemiCoarseLPProfileFeasible pt ∧
        (∀ g : Fin M_c, coarseConstraintLHS P Φ pt g ≤ hatVec P.f g) ∧
        (∀ r ∈ S, semiCoarseConstraintLHS P Φ pt r ≤ P.f r) := Iff.rfl

/-- Every coarse MILP-feasible point is feasible in the coarse LP relaxation. -/
theorem IsCoarseFeasible.isLP {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)}
    {Φ : ProfileFamily δ K J I} {S : Finset (Fin M_c × Fin δ_c)}
    {pt : SemiCoarsePoint m n K J I} (h : IsCoarseFeasible P Φ S pt) :
    IsCoarseLPFeasible P Φ S pt :=
  ⟨h.1.isLP, h.2⟩

/-- Feasible set of the coarse MILP for `(P, Φ, S)`. -/
def coarseFeasibleSet (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c)) :
    Set (SemiCoarsePoint m n K J I) :=
  {pt | IsCoarseFeasible P Φ S pt}

lemma coarseFeasibleSet_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c)) :
    coarseFeasibleSet P Φ S = {pt | IsCoarseFeasible P Φ S pt} := rfl

@[simp, grind =]
lemma mem_coarseFeasibleSet_iff {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)}
    {Φ : ProfileFamily δ K J I} {S : Finset (Fin M_c × Fin δ_c)}
    {pt : SemiCoarsePoint m n K J I} :
    pt ∈ coarseFeasibleSet P Φ S ↔ IsCoarseFeasible P Φ S pt := Iff.rfl

/-- Feasible set of the LP relaxation of the coarse MILP for `(P, Φ, S)`. -/
def coarseLPFeasibleSet (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c)) :
    Set (SemiCoarsePoint m n K J I) :=
  {pt | IsCoarseLPFeasible P Φ S pt}

lemma coarseLPFeasibleSet_def (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c)) :
    coarseLPFeasibleSet P Φ S = {pt | IsCoarseLPFeasible P Φ S pt} := rfl

@[simp, grind =]
lemma mem_coarseLPFeasibleSet_iff {P : TwoStageMILP m n δ (Fin M_c × Fin δ_c)}
    {Φ : ProfileFamily δ K J I} {S : Finset (Fin M_c × Fin δ_c)}
    {pt : SemiCoarsePoint m n K J I} :
    pt ∈ coarseLPFeasibleSet P Φ S ↔ IsCoarseLPFeasible P Φ S pt := Iff.rfl

/-- The coarse MILP feasible set is a subset of its LP relaxation feasible set. -/
theorem coarseFeasibleSet_subset_lp (P : TwoStageMILP m n δ (Fin M_c × Fin δ_c))
    (Φ : ProfileFamily δ K J I) (S : Finset (Fin M_c × Fin δ_c)) :
    coarseFeasibleSet P Φ S ⊆ coarseLPFeasibleSet P Φ S :=
  fun _ h ↦ h.isLP

end DualCoarseningAndCoarseMILP

/-! ### Non-vacuity and strict separation witnesses -/

section Witnesses

private lemma sum_fin_succ_zero (f : Fin ((0 : Fin 2).1 + 1) → ℝ) : ∑ j, f j = f 0 :=
  Fin.sum_univ_one _

private lemma sum_fin_succ_one (f : Fin ((1 : Fin 2).1 + 1) → ℝ) : ∑ j, f j = f 0 + f 1 :=
  Fin.sum_univ_two _

private lemma sum_sigma_one_two (f : (Σ k : Fin 2, Fin (k.1 + 1)) → ℝ) :
    ∑ x : Σ k : Fin 2, Fin (k.1 + 1), f x = f ⟨0, 0⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, sum_fin_succ_zero, sum_fin_succ_one, add_assoc]

/-- Intended-domain non-vacuity and strict separation witness for `TwoStageMILP`,
`ProfileFamily.IsValid`, `IsSemiCoarseFeasible`, `IsSemiCoarseLPFeasible`, and
`IsCoarseFeasible` on `m = 1, n = 2, δ = 2, K = 2, J = 2, M_c = 1, δ_c = 2` with
`I = fun k ↦ k.1 + 1` and `L = 1 < U = 3`. -/
theorem exists_nondegenerate_twoLevel_witnesses :
    ∃ (P : TwoStageMILP 1 2 2 (Fin 1 × Fin 2))
      (Φ : ProfileFamily 2 2 2 (fun k : Fin 2 ↦ k.1 + 1))
      (ptFeas ptRelax ptLP : SemiCoarsePoint 1 2 2 2 (fun k : Fin 2 ↦ k.1 + 1)),
      P.L < P.U ∧
      ProfileFamily.IsValid P.L P.U Φ ∧
      IsSemiCoarseFeasible P Φ ptFeas ∧
      IsCoarseFeasible P Φ ∅ ptFeas ∧
      P.IsFeasible (liftPoint Φ ptFeas) ∧
      IsCoarseFeasible P Φ ∅ ptRelax ∧
      ¬ IsSemiCoarseFeasible P Φ ptRelax ∧
      IsSemiCoarseLPFeasible P Φ ptLP ∧
      ¬ IsSemiCoarseFeasible P Φ ptLP := by
  let P : TwoStageMILP 1 2 2 (Fin 1 × Fin 2) :=
    { a := fun _ ↦ 2
      b := fun _ ↦ 1
      c := fun _ ↦ 1 / 2
      d := fun _ ↦ 1
      A := Matrix.of fun r _ ↦ if (r.2 : ℕ) = 0 then 2 else -2
      B := Matrix.of fun r ih ↦
        if (r.2 : ℕ) = 0 ∧ (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      C := Matrix.of fun r ih ↦
        if (r.2 : ℕ) = 0 ∧ (ih.1 : ℕ) = 0 ∧ (ih.2 : ℕ) = 1 then 1 else 0
      D := Matrix.of fun r ih ↦
        if (r.2 : ℕ) = 1 ∧ (ih.1 : ℕ) = 1 ∧ (ih.2 : ℕ) = 0 then 1 else 0
      f := fun r ↦ if (r.2 : ℕ) = 0 then 2 else 1
      L := 1
      U := 3 }
  let Φ : ProfileFamily 2 2 2 (fun k : Fin 2 ↦ k.1 + 1) :=
    { Xbar := fun k h ↦ if (k : ℕ) = 0 then (if (h : ℕ) = 0 then 1 else 0) else 1
      Vbar := fun k j h ↦
        if (k : ℕ) = 0 then (if (h : ℕ) = 0 then 2 else 0) else (if (j : ℕ) = 0 then 1 else 3)
      Wbar := fun j h ↦ if (j : ℕ) = 0 then (if (h : ℕ) = 0 then 1 else 0) else 2 }
  let ptFeas : SemiCoarsePoint 1 2 2 2 (fun k : Fin 2 ↦ k.1 + 1) :=
    { y := fun _ ↦ 0
      xbar := fun ik ↦ if (ik.1 : ℕ) = 0 ∧ (ik.2 : ℕ) = 1 then 1 else 0
      vbar := fun ikj ↦
        if (ikj.1 : ℕ) = 0 ∧ (ikj.2.1 : ℕ) = 1 ∧ (ikj.2.2 : ℕ) = 0 then 1 else 0
      wbar := fun ij ↦ if (ij.1 : ℕ) = 1 ∧ (ij.2 : ℕ) = 0 then 1 else 0 }
  let ptRelax : SemiCoarsePoint 1 2 2 2 (fun k : Fin 2 ↦ k.1 + 1) :=
    { y := fun _ ↦ 1
      xbar := fun ik ↦ if (ik.1 : ℕ) = 0 ∧ (ik.2 : ℕ) = 0 then 1 else 0
      vbar := fun ikj ↦
        if (ikj.1 : ℕ) = 0 ∧ (ikj.2.1 : ℕ) = 0 ∧ (ikj.2.2 : ℕ) = 0 then 1 else 0
      wbar := fun _ ↦ 0 }
  let ptLP : SemiCoarsePoint 1 2 2 2 (fun k : Fin 2 ↦ k.1 + 1) :=
    { y := fun _ ↦ 1 / 2
      xbar := fun _ ↦ 0
      vbar := fun _ ↦ 0
      wbar := fun _ ↦ 0 }
  have hΦ : ProfileFamily.IsValid P.L P.U Φ := by
    refine ⟨?_, fun k j h ↦ ?_, ?_⟩
    · simp only [Fin.forall_fin_two, isBinaryVec_iff, isBinary_iff]; norm_num [Φ]
    · fin_cases k <;> fin_cases j <;> fin_cases h <;> (simp only [P, Φ]; norm_num)
    · simp only [Fin.forall_fin_two, Φ]; norm_num
  have hProfFeas : IsSemiCoarseProfileFeasible ptFeas := by
    refine isSemiCoarseProfileFeasible_of_sum_eq_xbar ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptFeas]; norm_num
    · simp only [isBinaryVec_iff, Prod.forall, Fin.forall_fin_two, isBinary_iff, ptFeas]; norm_num
    · simp only [Fin.forall_fin_two, Fin.sum_univ_two, ptFeas]; norm_num
    · intro ⟨i, ⟨k, j⟩⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [ptFeas]
    · simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [sum_fin_succ_zero]; simp [ptFeas]
      · rw [sum_fin_succ_one]; simp [ptFeas]
      · rw [sum_fin_succ_zero]; simp [ptFeas]
      · rw [sum_fin_succ_one]; simp [ptFeas]
    · simp only [isUnitIntervalVec_iff, Prod.forall, Fin.forall_fin_two, ptFeas]; norm_num
    · simp only [Fin.forall_fin_two, Fin.sum_univ_two, ptFeas]; norm_num
  have hConFeas : ∀ r : Fin 1 × Fin 2, semiCoarseConstraintLHS P Φ ptFeas r ≤ P.f r := by
    simp only [Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two, semiCoarseConstraintLHS_apply,
      Matrix.mulVec, dotProduct, aggB_apply, aggC_apply, aggD_apply, Fintype.sum_prod_type,
      sum_sigma_one_two, Fin.sum_univ_two, Fin.sum_univ_one, P, Φ, ptFeas]
    norm_num
  have hFineFeas : P.IsFeasible (liftPoint Φ ptFeas) := by
    refine ⟨fun r ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [← semiCoarseConstraintLHS_eq_liftPoint]; exact hConFeas r
    · simp only [liftPoint_y, isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptFeas]; norm_num
    · simp only [isBinaryVec_iff, Prod.forall, Fin.forall_fin_two, liftPoint_x, Fin.sum_univ_two,
        isBinary_iff, Φ, ptFeas]
      norm_num
    · simp only [Prod.forall, Fin.forall_fin_two, liftPoint_x, liftPoint_v, sum_sigma_one_two,
        Fin.sum_univ_two, P, Φ, ptFeas]
      norm_num
    · simp only [Prod.forall, Fin.forall_fin_two, liftPoint_w, Fin.sum_univ_two, Φ, ptFeas]
      norm_num
  have hProfRelax : IsSemiCoarseProfileFeasible ptRelax := by
    refine isSemiCoarseProfileFeasible_of_sum_eq_xbar ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [isBinaryVec_iff, Fin.forall_fin_one, isBinary_iff, ptRelax]; norm_num
    · simp only [isBinaryVec_iff, Prod.forall, Fin.forall_fin_two, isBinary_iff, ptRelax]
      norm_num
    · simp only [Fin.forall_fin_two, Fin.sum_univ_two, ptRelax]; norm_num
    · intro ⟨i, ⟨k, j⟩⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [ptRelax]
    · simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [sum_fin_succ_zero]; simp [ptRelax]
      · rw [sum_fin_succ_one]; simp [ptRelax]
      · rw [sum_fin_succ_zero]; simp [ptRelax]
      · rw [sum_fin_succ_one]; simp [ptRelax]
    · simp only [isUnitIntervalVec_iff, ptRelax]; norm_num
    · simp only [Fin.sum_univ_two, ptRelax]; norm_num
  have hCoarseRelax : IsCoarseFeasible P Φ ∅ ptRelax := by
    refine ⟨hProfRelax, ?_, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
    simp only [Fin.forall_fin_one, coarseConstraintLHS_eq_hatVec, hatVec_apply,
      semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, aggB_apply, aggC_apply, aggD_apply,
      Fintype.sum_prod_type, sum_sigma_one_two, Fin.sum_univ_two, Fin.sum_univ_one, P, Φ, ptRelax]
    norm_num
  have hNotSemiRelax : ¬ IsSemiCoarseFeasible P Φ ptRelax := by
    intro h
    have h0 := h.2 (0, 0)
    simp only [semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, aggB_apply, aggC_apply,
      aggD_apply, Fintype.sum_prod_type, sum_sigma_one_two, Fin.sum_univ_two, Fin.sum_univ_one,
      P, Φ, ptRelax] at h0
    norm_num at h0
  have hSemiLPLP : IsSemiCoarseLPFeasible P Φ ptLP := by
    refine ⟨isSemiCoarseLPProfileFeasible_of_sum_eq_xbar ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · simp only [isUnitIntervalVec_iff, ptLP]; norm_num
    · simp only [isUnitIntervalVec_iff, ptLP]; norm_num
    · simp only [ptLP, Finset.sum_const_zero, zero_le_one, implies_true]
    · simp only [isUnitIntervalVec_iff, ptLP]; norm_num
    · simp only [ptLP, Finset.sum_const_zero, implies_true]
    · simp only [isUnitIntervalVec_iff, ptLP]; norm_num
    · simp only [ptLP, Finset.sum_const_zero, zero_le_one, implies_true]
    · simp only [Prod.forall, Fin.forall_fin_one, Fin.forall_fin_two,
        semiCoarseConstraintLHS_apply, Matrix.mulVec, dotProduct, P, ptLP, mul_zero,
        Finset.sum_const_zero, add_zero]
      norm_num
  have hNotSemiLP : ¬ IsSemiCoarseFeasible P Φ ptLP := by
    intro h
    have hy0 := h.1.y_binary 0
    simp only [ptLP, isBinary_iff] at hy0
    norm_num at hy0
  exact ⟨P, Φ, ptFeas, ptRelax, ptLP, by norm_num [P], hΦ, ⟨hProfFeas, hConFeas⟩,
    ⟨hProfFeas, fun g ↦ by
      rw [coarseConstraintLHS_eq_hatVec]
      exact hatVec_mono hConFeas g,
      fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩,
    hFineFeas, hCoarseRelax, hNotSemiRelax, hSemiLPLP, hNotSemiLP⟩

end Witnesses

end TwoLevelMILP

end Papers.arxiv_1504_04589
