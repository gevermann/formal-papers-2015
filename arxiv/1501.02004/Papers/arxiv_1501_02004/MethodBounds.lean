module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanya Kostova, Geoffrey Oxberry, Kyle
   Chand, William Arrighi, "Error bounds and analysis of proper orthogonal decomposition model
   reduction methods using snapshots from the solution and the time derivatives",
   arXiv:1501.02004, https://arxiv.org/abs/1501.02004. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_1501_02004.GronwallError
public import Papers.arxiv_1501_02004.InterpolationBounds
public import Papers.arxiv_1501_02004.Projections
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# POD Error Bounds for Solution and Derivative Snapshot Methods

This module formalizes Sections 3.2, 3.3, and 4 of Kostova, Oxberry, Chand, and Arrighi
(`arXiv:1501.02004v1`):

1. **Snapshot grids and snapshot matrices**: Time grids `tGrid : Fin (m + 1) → ℝ` with step
   sizes `stepSize tGrid i = tGrid i.succ - tGrid i.castSucc`, solution snapshot matrices
   `solutionSnapshotMatrix`, and derivative snapshot matrices `derivSnapshotMatrix`.
2. **Method 1 (solution snapshots only, Section 3.2.1)**: Subinterval projection bound
   `method1_projOrth_bound` (Eq. (3.18)) and global/local exponential POD ROM error bounds
   (`proposition2_method1_global_bound`, `proposition2_method1_error_bound`, Proposition 3.2,
   Eq. (3.19)).
3. **Method 2 (solution and time-derivative snapshots, Section 3.2.2)**: Sharp subinterval
   projection bound `method2_projOrth_bound_sharp` (sharpening Eq. (3.24)) with coefficient
   `1 + Δ_i / 4`, small-step comparison `method2_projOrth_bound_paper_small_step` for
   `Δ_i ≤ 10 / 11` (Eq. (3.25)), and global/local exponential POD ROM error bounds
   (`proposition3_method2_global_bound`, `proposition3_method2_error_bound`, Proposition 3.3,
   Eq. (3.25)).
4. **Remarks on linear systems (Section 3.3)**: Repaired variation-of-constants error identity
   (`linear_autonomous_error_variation_of_constants`, `linear_autonomous_error_integral`,
   Eq. (3.26)), operator norm identification `‖L‖ = σ_0(L)` (`opNorm_eq_singularValues_zero`),
   affine Jacobian Lipschitz bound (`linear_system_lipschitz_le_singularValue`, Eq. (3.27)), and
   explicit homogeneous linear singular-value error bounds (`linear_method1_bound`,
   `linear_method2_bound`, repaired Eqs. (3.28)–(3.30)).
5. **Semidiscretized FitzHugh–Nagumo system with diffusion (Section 4, Eq. (4.6))**: Method-of-lines
   finite-difference right-hand side `fhndSemidiscreteRHS`, its homogeneous linearization
   `fhndLinearMatrix`, and vanishing of the `w_0` and `w_L` boundary rows.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1501_02004

open MeasureTheory Set Filter
open scoped InnerProductSpace

local notation "PodBasis" n => OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
local notation "PodOp" n => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### Snapshot Grid and Snapshot Matrix Assembly -/

section SnapshotGrid

/-- Time step `Δ_i = t_{i+1} - t_i` on the `i`-th snapshot subinterval. -/
@[expose] def stepSize {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  tGrid i.succ - tGrid i.castSucc

/-- Unapplied definitional equation for `stepSize`. -/
theorem stepSize_def {m : ℕ} (tGrid : Fin (m + 1) → ℝ) :
    stepSize tGrid = fun i ↦ tGrid i.succ - tGrid i.castSucc := rfl

/-- Pointwise evaluation formula for `stepSize`. -/
@[simp] theorem stepSize_apply {m : ℕ} (tGrid : Fin (m + 1) → ℝ) (i : Fin m) :
    stepSize tGrid i = tGrid i.succ - tGrid i.castSucc := rfl

/-- Positivity of `stepSize tGrid i` for a strictly increasing snapshot grid. -/
theorem stepSize_pos {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ) (i : Fin m) :
    0 < stepSize tGrid i := sub_pos.mpr (hGrid i)

/-- Nonnegativity of `stepSize tGrid i` for a strictly increasing snapshot grid. -/
theorem stepSize_nonneg {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ) (i : Fin m) :
    0 ≤ stepSize tGrid i := (stepSize_pos hGrid i).le

private theorem tGrid_monotone {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ) : Monotone tGrid :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ (hGrid i).le

private theorem subinterval_subset_Icc {m : ℕ} {T : ℝ} {tGrid : Fin (m + 1) → ℝ}
    (h0 : tGrid 0 = 0) (hT : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ) (i : Fin m) :
    Set.Icc (tGrid i.castSucc) (tGrid i.succ) ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (h0 ▸ tGrid_monotone hGrid (Fin.zero_le _))
    (hT ▸ tGrid_monotone hGrid (Fin.le_last _))

private theorem exists_subinterval_le {m : ℕ} {tGrid : Fin (m + 1) → ℝ}
    (h0 : tGrid 0 = 0) (i : Fin m) {s : ℝ} (hs : s ∈ Set.Icc 0 (tGrid i.succ)) :
    ∃ j : Fin m, j ≤ i ∧ s ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    refine ⟨⟨0, hk⟩, le_rfl, ?_⟩
    have hcast : (⟨0, hk⟩ : Fin m).castSucc = 0 := Fin.ext rfl
    rwa [hcast, h0]
  | succ k ih =>
    let i' : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hsucc_eq : i'.succ = (⟨k + 1, hk⟩ : Fin m).castSucc := Fin.ext rfl
    by_cases hle : s ≤ tGrid (⟨k + 1, hk⟩ : Fin m).castSucc
    · obtain ⟨j, hji', hjs⟩ := ih (Nat.lt_of_succ_lt hk) ⟨hs.1, hsucc_eq ▸ hle⟩
      exact ⟨j, Fin.le_def.mpr (Nat.le_trans (Fin.le_def.mp hji') (Nat.le_succ k)), hjs⟩
    · push Not at hle; exact ⟨⟨k + 1, hk⟩, le_rfl, hle.le, hs.2⟩

/-- Every point `s ∈ [0, T]` lies in `[t_j, t_{j+1}]` for at least one subinterval index `j`. -/
theorem exists_subinterval_mem {m : ℕ} {T : ℝ} {tGrid : Fin (m + 1) → ℝ}
    (hm : 0 < m) (h0 : tGrid 0 = 0) (hT : tGrid (Fin.last m) = T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ∃ j : Fin m, s ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ) := by
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hsucc : tGrid iLast.succ = T := by
    have heq : iLast.succ = Fin.last m := by ext; simp [iLast]; omega
    rw [heq, hT]
  obtain ⟨j, _, hjs⟩ := exists_subinterval_le h0 iLast (hsucc.symm ▸ hs); exact ⟨j, hjs⟩

/-- Solution snapshot matrix `Y : Matrix (Fin n) (Fin (m + 1)) ℝ` with `j`-th column `y (t_j)`. -/
@[expose] def solutionSnapshotMatrix {n m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin (m + 1) → ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun r j ↦ (y (tGrid j)).ofLp r

/-- Unapplied definitional equation for `solutionSnapshotMatrix`. -/
theorem solutionSnapshotMatrix_def {n m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin (m + 1) → ℝ) :
    solutionSnapshotMatrix y tGrid = Matrix.of fun r j ↦ (y (tGrid j)).ofLp r := rfl

/-- Entrywise evaluation formula for `solutionSnapshotMatrix`. -/
@[simp] theorem solutionSnapshotMatrix_apply {n m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin (m + 1) → ℝ) (r : Fin n) (j : Fin (m + 1)) :
    solutionSnapshotMatrix y tGrid r j = (y (tGrid j)).ofLp r := rfl

/-- The `j`-th column of `solutionSnapshotMatrix y tGrid` equals `y (tGrid j)`. -/
@[simp] theorem matrixCol_solutionSnapshotMatrix {n m : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    matrixCol (solutionSnapshotMatrix y tGrid) j = y (tGrid j) := by ext r; simp

/-- Derivative snapshot matrix `F : Matrix (Fin n) (Fin (m + 1)) ℝ` with `j`-th column
`f (y (t_j)) (t_j)`. -/
@[expose] def derivSnapshotMatrix {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (tGrid : Fin (m + 1) → ℝ) :
    Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun r j ↦ (f (y (tGrid j)) (tGrid j)).ofLp r

/-- Unapplied definitional equation for `derivSnapshotMatrix`. -/
theorem derivSnapshotMatrix_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (tGrid : Fin (m + 1) → ℝ) :
    derivSnapshotMatrix f y tGrid = Matrix.of fun r j ↦ (f (y (tGrid j)) (tGrid j)).ofLp r :=
  rfl

/-- Entrywise evaluation formula for `derivSnapshotMatrix`. -/
@[simp] theorem derivSnapshotMatrix_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (tGrid : Fin (m + 1) → ℝ)
    (r : Fin n) (j : Fin (m + 1)) :
    derivSnapshotMatrix f y tGrid r j = (f (y (tGrid j)) (tGrid j)).ofLp r := rfl

/-- The `j`-th column of `derivSnapshotMatrix f y tGrid` equals `f (y (tGrid j)) (tGrid j)`. -/
@[simp] theorem matrixCol_derivSnapshotMatrix {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (tGrid : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    matrixCol (derivSnapshotMatrix f y tGrid) j = f (y (tGrid j)) (tGrid j) := by ext r; simp

private theorem podOrthProject_projTilde {n : ℕ} (u : PodBasis n) (l : ℕ) :
    podOrthProject (projTilde u l) = projOrth u l := rfl

end SnapshotGrid

/-! ### Method 1: Using Only Solution Snapshots (Section 3.2.1) -/

section Method1

variable {n m : ℕ}

/-- Subinterval orthogonal-projection bound for Method 1 (Section 3.2.1, Eq. (3.18)):
for `t ∈ [t_i, t_{i+1}]`, `‖(P̃^Y)⊥ y(t)‖ ≤ 2 σ^Y_{l+1} + Ψ_i (Δ_i^2 / 8)`. -/
theorem method1_projOrth_bound
    {tGrid : Fin (m + 1) → ℝ} (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {y y' y'' : ℝ → EuclideanSpace ℝ (Fin n)} {uY : PodBasis n}
    (huY : IsPodBasisOf (solutionSnapshotMatrix y tGrid) uY) (l : ℕ) (i : Fin m)
    {Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (hy : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), ‖y'' t‖ ≤ Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖projOrth uY l (y t)‖ ≤
      2 * singularValue (solutionSnapshotMatrix y tGrid) l + Ψ * (stepSize tGrid i ^ 2 / 8) := by
  set a := tGrid i.castSucc; set b := tGrid i.succ; have hab : a < b := hGrid i
  set p := lagrangeLinearInterp a b (y a) (y b)
  set wL := (t - b) / (a - b); set wR := (t - a) / (b - a)
  have hdecomp : y t = p t + (y t - p t) := by abel
  have hproj_p : projOrth uY l (p t) = wL • projOrth uY l (y a) + wR • projOrth uY l (y b) := by
    simp [p, lagrangeLinearInterp_apply, map_add, map_smul, wL, wR]
  have hy_a : ‖projOrth uY l (y a)‖ ≤ singularValue (solutionSnapshotMatrix y tGrid) l := by
    rw [← matrixCol_solutionSnapshotMatrix y tGrid i.castSucc]
    exact norm_projOrth_matrixCol_le huY l i.castSucc
  have hy_b : ‖projOrth uY l (y b)‖ ≤ singularValue (solutionSnapshotMatrix y tGrid) l := by
    rw [← matrixCol_solutionSnapshotMatrix y tGrid i.succ]
    exact norm_projOrth_matrixCol_le huY l i.succ
  have hinterp := norm_sub_lagrangeLinearInterp_le
    (E := EuclideanSpace ℝ (Fin n)) (y' := y') (y'' := y'') hab hΨ hy hy' hy'' ht
  have hrem : ‖projOrth uY l (y t - p t)‖ ≤ Ψ * (stepSize tGrid i ^ 2 / 8) :=
    ((projOrth uY l).le_opNorm _).trans <|
      (mul_le_mul (norm_projOrth_le_one uY l) hinterp (norm_nonneg _) zero_le_one).trans_eq
        (by simp [stepSize_apply, a, b])
  have htermL :
      ‖wL • projOrth uY l (y a)‖ ≤ singularValue (solutionSnapshotMatrix y tGrid) l := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lagrangeWeightLeft_nonneg hab ht)]
    simpa using mul_le_mul (lagrangeWeightLeft_le_one hab ht) hy_a (norm_nonneg _) zero_le_one
  have htermR :
      ‖wR • projOrth uY l (y b)‖ ≤ singularValue (solutionSnapshotMatrix y tGrid) l := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lagrangeWeightRight_nonneg hab ht)]
    simpa using mul_le_mul (lagrangeWeightRight_le_one hab ht) hy_b (norm_nonneg _) zero_le_one
  calc ‖projOrth uY l (y t)‖ = ‖projOrth uY l (p t) + projOrth uY l (y t - p t)‖ := by
        conv_lhs => rw [hdecomp, map_add]
    _ ≤ ‖projOrth uY l (p t)‖ + ‖projOrth uY l (y t - p t)‖ := norm_add_le _ _
    _ ≤ (‖wL • projOrth uY l (y a)‖ + ‖wR • projOrth uY l (y b)‖) +
          ‖projOrth uY l (y t - p t)‖ := by
        rw [hproj_p]; linarith [norm_add_le (wL • projOrth uY l (y a)) (wR • projOrth uY l (y b))]
    _ ≤ 2 * singularValue (solutionSnapshotMatrix y tGrid) l +
          Ψ * (stepSize tGrid i ^ 2 / 8) := by linarith

/-- Global Method 1 POD ROM error bound on `[0, T]` (Proposition 3.2, global uniform form):
if `Ψ_j (Δ_j^2 / 8) ≤ M₁` for every subinterval `j`, then
`‖y(t) - y_{P̃^Y}(t)‖ ≤ (2 σ^Y_{l+1} + M₁) exp(Λ t)` for all `t ∈ [0, T]`. -/
theorem proposition2_method1_global_bound
    {T Λ M₁ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {tGrid : Fin (m + 1) → ℝ} (hm : 0 < m) (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y' y'' yP : ℝ → EuclideanSpace ℝ (Fin n)} {uY : PodBasis n}
    (huY : IsPodBasisOf (solutionSnapshotMatrix y tGrid) uY) (l : ℕ)
    (hy_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) t) t) (hyP0 : yP 0 = projTilde uY l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt yP (projTilde uY l (f (yP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (y s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ projTilde uY l (f (y s) s - f (yP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖projTilde uY l (f (y s) s - f (yP s) s)‖ ≤ Λ * ‖podError y yP s‖)
    {Ψ : Fin m → ℝ} (hΨ : ∀ j : Fin m, 0 ≤ Ψ j)
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Set.Icc 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ j : Fin m, ∀ t ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ), ‖y'' t‖ ≤ Ψ j)
    (hM₁ : ∀ j : Fin m, Ψ j * (stepSize tGrid j ^ 2 / 8) ≤ M₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖podError y yP t‖ ≤
      (2 * singularValue (solutionSnapshotMatrix y tGrid) l + M₁) * Real.exp (Λ * t) := by
  have hg_le : ∀ s ∈ Set.Icc 0 t,
      ‖podOrthProject (projTilde uY l) (y s)‖ ≤
        2 * singularValue (solutionSnapshotMatrix y tGrid) l + M₁ := by
    intro s hs
    obtain ⟨j, hjs⟩ := exists_subinterval_mem hm h0 hTend ⟨hs.1, hs.2.trans ht.2⟩
    have hsub := subinterval_subset_Icc h0 hTend hGrid j
    rw [podOrthProject_projTilde]
    have h1 := method1_projOrth_bound hGrid huY l j (hΨ j)
      (fun r hr ↦ hy r (hsub hr)) (fun r hr ↦ hy' r (hsub hr)) (hy'' j) hjs
    have h2 := hM₁ j; linarith
  simpa only [mul_comm (Real.exp (Λ * t))] using
    norm_pod_error_le_exp_bound hT hΛ hy_ode hyP0 hyP_ode hf_cont hPf_cont hLip ht hg_le

/-- Local subinterval Method 1 POD ROM error bound (Proposition 3.2, Eq. (3.19)):
for `t ∈ [t_i, t_{i+1}]`, when subinterval `i` dominates all preceding intervals `j ≤ i`,
`‖y(t) - y_{P̃^Y}(t)‖ ≤ (2 σ^Y_{l+1} + Ψ_i (Δ_i^2 / 8)) exp(Λ t)`. -/
theorem proposition2_method1_error_bound
    {T Λ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {tGrid : Fin (m + 1) → ℝ} (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y' y'' yP : ℝ → EuclideanSpace ℝ (Fin n)} {uY : PodBasis n}
    (huY : IsPodBasisOf (solutionSnapshotMatrix y tGrid) uY) (l : ℕ)
    (hy_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) t) t) (hyP0 : yP 0 = projTilde uY l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt yP (projTilde uY l (f (yP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (y s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ projTilde uY l (f (y s) s - f (yP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖projTilde uY l (f (y s) s - f (yP s) s)‖ ≤ Λ * ‖podError y yP s‖)
    {Ψ : Fin m → ℝ} (hΨ : ∀ j : Fin m, 0 ≤ Ψ j)
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Set.Icc 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ j : Fin m, ∀ t ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ), ‖y'' t‖ ≤ Ψ j)
    (i : Fin m)
    (hdom : ∀ j : Fin m, j ≤ i →
      Ψ j * (stepSize tGrid j ^ 2 / 8) ≤ Ψ i * (stepSize tGrid i ^ 2 / 8))
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖podError y yP t‖ ≤
      (2 * singularValue (solutionSnapshotMatrix y tGrid) l +
        Ψ i * (stepSize tGrid i ^ 2 / 8)) * Real.exp (Λ * t) := by
  have htT : t ∈ Set.Icc 0 T := subinterval_subset_Icc h0 hTend hGrid i ht
  have hg_le : ∀ s ∈ Set.Icc 0 t,
      ‖podOrthProject (projTilde uY l) (y s)‖ ≤
        2 * singularValue (solutionSnapshotMatrix y tGrid) l +
          Ψ i * (stepSize tGrid i ^ 2 / 8) := by
    intro s hs
    obtain ⟨j, hji, hjs⟩ := exists_subinterval_le h0 i ⟨hs.1, hs.2.trans ht.2⟩
    have hsub := subinterval_subset_Icc h0 hTend hGrid j
    rw [podOrthProject_projTilde]
    have h1 := method1_projOrth_bound hGrid huY l j (hΨ j)
      (fun r hr ↦ hy r (hsub hr)) (fun r hr ↦ hy' r (hsub hr)) (hy'' j) hjs
    have h2 := hdom j hji; linarith
  simpa only [mul_comm (Real.exp (Λ * t))] using
    norm_pod_error_le_exp_bound hT hΛ hy_ode hyP0 hyP_ode hf_cont hPf_cont hLip htT hg_le

end Method1

/-! ### Method 2: Using Solution and Time-Derivative Snapshots (Section 3.2.2) -/

section Method2

variable {n m : ℕ}

/-- Sharp subinterval orthogonal-projection bound for Method 2 (Section 3.2.2, sharpening
Eq. (3.24)): using `H₀₀(t) + H₁₀(t) = 1` and `|H₀₁(t)| + |H₁₁(t)| ≤ Δ_i / 4`, for
`t ∈ [t_i, t_{i+1}]`, `‖(P̃^Z)⊥ y(t)‖ ≤ σ^Z_{l+1} (1 + Δ_i / 4) + Φ_i (Δ_i^4 / 384)`. -/
theorem method2_projOrth_bound_sharp
    {tGrid : Fin (m + 1) → ℝ} (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y₂ y₃ y₄ : ℝ → EuclideanSpace ℝ (Fin n)} {uZ : PodBasis n}
    (huZ : IsPodBasisOf
      (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) uZ)
    (l : ℕ) (i : Fin m) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hy : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y (f (y t) t) t)
    (hy₂ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ),
      HasDerivAt (fun s ↦ f (y s) s) (y₂ t) t)
    (hy₃ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y₂ (y₃ t) t)
    (hy₄ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y₃ (y₄ t) t)
    (hy₄_bound : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), ‖y₄ t‖ ≤ Φ)
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖projOrth uZ l (y t)‖ ≤
      singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (1 + stepSize tGrid i / 4) + Φ * (stepSize tGrid i ^ 4 / 384) := by
  set Z := combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)
  set a := tGrid i.castSucc; set b := tGrid i.succ; have hab : a < b := hGrid i
  set y₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f (y s) s
  set p := hermiteCubicInterp a b (y a) (y b) (y₁ a) (y₁ b)
  have hdecomp : y t = p t + (y t - p t) := by abel
  have hproj_p : projOrth uZ l (p t) =
      hermiteH00 a b t • projOrth uZ l (y a) + hermiteH10 a b t • projOrth uZ l (y b) +
      hermiteH01 a b t • projOrth uZ l (y₁ a) + hermiteH11 a b t • projOrth uZ l (y₁ b) := by
    simp [p, hermiteCubicInterp_apply, map_add, map_smul]
  have hy_a : ‖projOrth uZ l (y a)‖ ≤ singularValue Z l := by
    rw [← matrixCol_solutionSnapshotMatrix y tGrid i.castSucc]
    exact norm_projOrth_combinedSnapshots_left_le huZ l i.castSucc
  have hy_b : ‖projOrth uZ l (y b)‖ ≤ singularValue Z l := by
    rw [← matrixCol_solutionSnapshotMatrix y tGrid i.succ]
    exact norm_projOrth_combinedSnapshots_left_le huZ l i.succ
  have hy₁_a : ‖projOrth uZ l (y₁ a)‖ ≤ singularValue Z l := by
    change ‖projOrth uZ l (f (y (tGrid i.castSucc)) (tGrid i.castSucc))‖ ≤ singularValue Z l
    rw [← matrixCol_derivSnapshotMatrix f y tGrid i.castSucc]
    exact norm_projOrth_combinedSnapshots_right_le huZ l i.castSucc
  have hy₁_b : ‖projOrth uZ l (y₁ b)‖ ≤ singularValue Z l := by
    change ‖projOrth uZ l (f (y (tGrid i.succ)) (tGrid i.succ))‖ ≤ singularValue Z l
    rw [← matrixCol_derivSnapshotMatrix f y tGrid i.succ]
    exact norm_projOrth_combinedSnapshots_right_le huZ l i.succ
  have hp_norm : ‖projOrth uZ l (p t)‖ ≤ singularValue Z l * (1 + stepSize tGrid i / 4) := by
    have htri : ‖projOrth uZ l (p t)‖ ≤
        |hermiteH00 a b t| * ‖projOrth uZ l (y a)‖ + |hermiteH10 a b t| * ‖projOrth uZ l (y b)‖ +
        |hermiteH01 a b t| * ‖projOrth uZ l (y₁ a)‖ +
          |hermiteH11 a b t| * ‖projOrth uZ l (y₁ b)‖ := by
      rw [hproj_p]
      have h1 := norm_add_le
        (hermiteH00 a b t • projOrth uZ l (y a) + hermiteH10 a b t • projOrth uZ l (y b) +
          hermiteH01 a b t • projOrth uZ l (y₁ a)) (hermiteH11 a b t • projOrth uZ l (y₁ b))
      have h2 := norm_add_le
        (hermiteH00 a b t • projOrth uZ l (y a) + hermiteH10 a b t • projOrth uZ l (y b))
        (hermiteH01 a b t • projOrth uZ l (y₁ a))
      have h3 := norm_add_le
        (hermiteH00 a b t • projOrth uZ l (y a)) (hermiteH10 a b t • projOrth uZ l (y b))
      simp only [norm_smul, Real.norm_eq_abs] at h1 h2 h3; linarith
    have hsum_coeff :
        (|hermiteH00 a b t| + |hermiteH10 a b t|) + (|hermiteH01 a b t| + |hermiteH11 a b t|) ≤
          1 + stepSize tGrid i / 4 := by
      rw [abs_of_nonneg (hermiteH00_nonneg hab ht), abs_of_nonneg (hermiteH10_nonneg hab ht),
        hermiteH00_add_hermiteH10 hab.ne t]
      have h01_11 := abs_hermiteH01_add_abs_hermiteH11_le hab ht
      simp only [stepSize_apply, a, b]; linarith
    have m1 := mul_le_mul_of_nonneg_left hy_a (abs_nonneg (hermiteH00 a b t))
    have m2 := mul_le_mul_of_nonneg_left hy_b (abs_nonneg (hermiteH10 a b t))
    have m3 := mul_le_mul_of_nonneg_left hy₁_a (abs_nonneg (hermiteH01 a b t))
    have m4 := mul_le_mul_of_nonneg_left hy₁_b (abs_nonneg (hermiteH11 a b t))
    calc ‖projOrth uZ l (p t)‖ ≤ singularValue Z l *
          ((|hermiteH00 a b t| + |hermiteH10 a b t|) +
            (|hermiteH01 a b t| + |hermiteH11 a b t|)) := by linarith
      _ ≤ singularValue Z l * (1 + stepSize tGrid i / 4) :=
          mul_le_mul_of_nonneg_left hsum_coeff (singularValue_nonneg Z l)
  have hinterp := norm_sub_hermiteCubicInterp_le
    (E := EuclideanSpace ℝ (Fin n)) (y₂ := y₂) (y₃ := y₃) (y₄ := y₄)
    hab hΦ hy hy₂ hy₃ hy₄ hy₄_bound ht
  have hrem : ‖projOrth uZ l (y t - p t)‖ ≤ Φ * (stepSize tGrid i ^ 4 / 384) :=
    ((projOrth uZ l).le_opNorm _).trans <|
      (mul_le_mul (norm_projOrth_le_one uZ l) hinterp (norm_nonneg _) zero_le_one).trans_eq
        (by simp [stepSize_apply, a, b])
  calc ‖projOrth uZ l (y t)‖ = ‖projOrth uZ l (p t) + projOrth uZ l (y t - p t)‖ := by
        conv_lhs => rw [hdecomp, map_add]
    _ ≤ ‖projOrth uZ l (p t)‖ + ‖projOrth uZ l (y t - p t)‖ := norm_add_le _ _
    _ ≤ singularValue Z l * (1 + stepSize tGrid i / 4) + Φ * (stepSize tGrid i ^ 4 / 384) := by
        linarith

/-- Comparison with the paper's coefficient `59 / 54 + (4 / 27) * Δ_i` in Eq. (3.25)
(Proposition 3.3) when `Δ_i ≤ 10 / 11`. -/
theorem method2_projOrth_bound_paper_small_step
    {tGrid : Fin (m + 1) → ℝ} (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y₂ y₃ y₄ : ℝ → EuclideanSpace ℝ (Fin n)} {uZ : PodBasis n}
    (huZ : IsPodBasisOf
      (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) uZ)
    (l : ℕ) (i : Fin m) (hstep : stepSize tGrid i ≤ 10 / 11) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hy : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y (f (y t) t) t)
    (hy₂ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ),
      HasDerivAt (fun s ↦ f (y s) s) (y₂ t) t)
    (hy₃ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y₂ (y₃ t) t)
    (hy₄ : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), HasDerivAt y₃ (y₄ t) t)
    (hy₄_bound : ∀ t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ), ‖y₄ t‖ ≤ Φ)
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖projOrth uZ l (y t)‖ ≤
      singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (59 / 54 + (4 / 27 : ℝ) * stepSize tGrid i) + Φ * (stepSize tGrid i ^ 4 / 384) := by
  have hsharp := method2_projOrth_bound_sharp hGrid huZ l i hΦ hy hy₂ hy₃ hy₄ hy₄_bound ht
  have hcoeff : 1 + stepSize tGrid i / 4 ≤ 59 / 54 + (4 / 27 : ℝ) * stepSize tGrid i := by
    linarith
  have hσ := singularValue_nonneg
    (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l
  linarith [mul_le_mul_of_nonneg_left hcoeff hσ]

/-- Global Method 2 POD ROM error bound on `[0, T]` (Proposition 3.3, global uniform form):
if `σ^Z_{l+1} (1 + Δ_j / 4) + Φ_j (Δ_j^4 / 384) ≤ M₂` for every subinterval `j`, then
`‖y(t) - y_{P̃^Z}(t)‖ ≤ M₂ exp(Λ t)` for all `t ∈ [0, T]`. -/
theorem proposition3_method2_global_bound
    {T Λ M₂ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {tGrid : Fin (m + 1) → ℝ} (hm : 0 < m) (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y₂ y₃ y₄ yP : ℝ → EuclideanSpace ℝ (Fin n)} {uZ : PodBasis n}
    (huZ : IsPodBasisOf
      (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) uZ)
    (l : ℕ)
    (hy_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) t) t) (hyP0 : yP 0 = projTilde uZ l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt yP (projTilde uZ l (f (yP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (y s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ projTilde uZ l (f (y s) s - f (yP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖projTilde uZ l (f (y s) s - f (yP s) s)‖ ≤ Λ * ‖podError y yP s‖)
    {Φ : Fin m → ℝ} (hΦ : ∀ j : Fin m, 0 ≤ Φ j)
    (hy₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ f (y s) s) (y₂ t) t)
    (hy₃ : ∀ t ∈ Set.Icc 0 T, HasDerivAt y₂ (y₃ t) t)
    (hy₄ : ∀ t ∈ Set.Icc 0 T, HasDerivAt y₃ (y₄ t) t)
    (hy₄_bound : ∀ j : Fin m, ∀ t ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ), ‖y₄ t‖ ≤ Φ j)
    (hM₂ : ∀ j : Fin m,
      singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (1 + stepSize tGrid j / 4) + Φ j * (stepSize tGrid j ^ 4 / 384) ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖podError y yP t‖ ≤ M₂ * Real.exp (Λ * t) := by
  have hg_le : ∀ s ∈ Set.Icc 0 t, ‖podOrthProject (projTilde uZ l) (y s)‖ ≤ M₂ := by
    intro s hs
    obtain ⟨j, hjs⟩ := exists_subinterval_mem hm h0 hTend ⟨hs.1, hs.2.trans ht.2⟩
    have hsub := subinterval_subset_Icc h0 hTend hGrid j
    rw [podOrthProject_projTilde]
    exact (method2_projOrth_bound_sharp hGrid huZ l j (hΦ j)
      (fun r hr ↦ hy_ode r (hsub hr)) (fun r hr ↦ hy₂ r (hsub hr))
      (fun r hr ↦ hy₃ r (hsub hr)) (fun r hr ↦ hy₄ r (hsub hr)) (hy₄_bound j) hjs).trans
      (hM₂ j)
  simpa only [mul_comm (Real.exp (Λ * t))] using
    norm_pod_error_le_exp_bound hT hΛ hy_ode hyP0 hyP_ode hf_cont hPf_cont hLip ht hg_le

/-- Local subinterval Method 2 POD ROM error bound (Proposition 3.3, Eq. (3.25)):
for `t ∈ [t_i, t_{i+1}]`, when subinterval `i` dominates all preceding intervals `j ≤ i`,
`‖y(t) - y_{P̃^Z}(t)‖ ≤ (σ^Z_{l+1} (1 + Δ_i / 4) + Φ_i (Δ_i^4 / 384)) exp(Λ t)`. -/
theorem proposition3_method2_error_bound
    {T Λ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {tGrid : Fin (m + 1) → ℝ} (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {y y₂ y₃ y₄ yP : ℝ → EuclideanSpace ℝ (Fin n)} {uZ : PodBasis n}
    (huZ : IsPodBasisOf
      (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) uZ)
    (l : ℕ)
    (hy_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) t) t) (hyP0 : yP 0 = projTilde uZ l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt yP (projTilde uZ l (f (yP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (y s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ projTilde uZ l (f (y s) s - f (yP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖projTilde uZ l (f (y s) s - f (yP s) s)‖ ≤ Λ * ‖podError y yP s‖)
    {Φ : Fin m → ℝ} (hΦ : ∀ j : Fin m, 0 ≤ Φ j)
    (hy₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ f (y s) s) (y₂ t) t)
    (hy₃ : ∀ t ∈ Set.Icc 0 T, HasDerivAt y₂ (y₃ t) t)
    (hy₄ : ∀ t ∈ Set.Icc 0 T, HasDerivAt y₃ (y₄ t) t)
    (hy₄_bound : ∀ j : Fin m, ∀ t ∈ Set.Icc (tGrid j.castSucc) (tGrid j.succ), ‖y₄ t‖ ≤ Φ j)
    (i : Fin m)
    (hdom : ∀ j : Fin m, j ≤ i →
      singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (1 + stepSize tGrid j / 4) + Φ j * (stepSize tGrid j ^ 4 / 384) ≤
      singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (1 + stepSize tGrid i / 4) + Φ i * (stepSize tGrid i ^ 4 / 384))
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖podError y yP t‖ ≤
      (singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid)) l *
        (1 + stepSize tGrid i / 4) + Φ i * (stepSize tGrid i ^ 4 / 384)) * Real.exp (Λ * t) := by
  have htT : t ∈ Set.Icc 0 T := subinterval_subset_Icc h0 hTend hGrid i ht
  have hg_le : ∀ s ∈ Set.Icc 0 t,
      ‖podOrthProject (projTilde uZ l) (y s)‖ ≤
        singularValue
            (combinedSnapshots (solutionSnapshotMatrix y tGrid) (derivSnapshotMatrix f y tGrid))
            l * (1 + stepSize tGrid i / 4) + Φ i * (stepSize tGrid i ^ 4 / 384) := by
    intro s hs
    obtain ⟨j, hji, hjs⟩ := exists_subinterval_le h0 i ⟨hs.1, hs.2.trans ht.2⟩
    have hsub := subinterval_subset_Icc h0 hTend hGrid j
    rw [podOrthProject_projTilde]
    exact (method2_projOrth_bound_sharp hGrid huZ l j (hΦ j)
      (fun r hr ↦ hy_ode r (hsub hr)) (fun r hr ↦ hy₂ r (hsub hr))
      (fun r hr ↦ hy₃ r (hsub hr)) (fun r hr ↦ hy₄ r (hsub hr)) (hy₄_bound j) hjs).trans
      (hdom j hji)
  simpa only [mul_comm (Real.exp (Λ * t))] using
    norm_pod_error_le_exp_bound hT hΛ hy_ode hyP0 hyP_ode hf_cont hPf_cont hLip htT hg_le

end Method2

/-! ### Remarks on Linear Systems (Section 3.3) -/

section LinearSystems

variable {n : ℕ}

/-- Integrating-factor derivative identity for a linear autonomous system `x'(t) = A x(t)` and
its POD ROM `x_P'(t) = P̃ A x_P(t)` (Section 3.3, Remark (b)):
`d/ds (exp(-s P̃ A) e(s)) = exp(-s P̃ A) P̃⊥ (A y(s))`. -/
theorem linear_autonomous_error_variation_of_constants
    (A : PodOp n) (u : PodBasis n) (l : ℕ) {y yP : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : HasDerivAt y (A (y t)) t) (hyP : HasDerivAt yP (projTilde u l (A (yP t))) t) :
    HasDerivAt
      (fun s ↦ NormedSpace.exp (-s • ((projTilde u l).comp A)) (podError y yP s))
      (NormedSpace.exp (-t • ((projTilde u l).comp A)) (projOrth u l (A (y t)))) t := by
  set PA : PodOp n := (projTilde u l).comp A
  have he_deriv : HasDerivAt (podError y yP)
      (PA (podError y yP t) + projOrth u l (A (y t))) t := by
    convert pod_error_hasDerivAt (f := fun x _ ↦ A x) hy hyP using 1
    simp [PA, podOrthProject_projTilde, map_sub]
  have hexp_neg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • PA))
      (-(NormedSpace.exp (-t • PA) * PA)) t := by
    convert (hasDerivAt_exp_smul_const PA (-t)).scomp t (hasDerivAt_id t).neg using 1
    · ext s; simp [neg_smul]
    · simp
  refine (hexp_neg.clm_apply he_deriv).congr_deriv ?_
  simp only [neg_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, map_add, PA]; abel

/-- Repaired variation-of-constants integral representation for the POD error of a linear autonomous
system `x'(t) = A x(t)` with `y_P(0) = P̃ y(0)` (Section 3.3, Remark (b), repairing Eq. (3.26)):
`e(t) = exp(t P̃ A) (P̃⊥ y(0) + ∫_0^t exp(-s P̃ A) P̃⊥ (A y(s)) ds)`. -/
theorem linear_autonomous_error_integral
    (A : PodOp n) (u : PodBasis n) (l : ℕ) {y yP : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : ∀ s : ℝ, HasDerivAt y (A (y s)) s) (hyP0 : yP 0 = projTilde u l (y 0))
    (hyP : ∀ s : ℝ, HasDerivAt yP (projTilde u l (A (yP s))) s) (t : ℝ) :
    podError y yP t =
      NormedSpace.exp (t • ((projTilde u l).comp A))
        (projOrth u l (y 0) +
          ∫ s in (0 : ℝ)..t,
            NormedSpace.exp (-s • ((projTilde u l).comp A)) (projOrth u l (A (y s)))) := by
  set PA : PodOp n := (projTilde u l).comp A
  have hy_diff : Differentiable ℝ y := fun s ↦ (hy s).differentiableAt
  have hint_cont : Continuous
      (fun s : ℝ ↦ NormedSpace.exp (-s • PA) (projOrth u l (A (y s)))) :=
    ((differentiable_exp_smul_const ℝ PA).continuous.comp continuous_neg).clm_apply
      ((projOrth u l).continuous.comp (A.continuous.comp hy_diff.continuous))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ linear_autonomous_error_variation_of_constants A u l (hy s) (hyP s))
    (hint_cont.intervalIntegrable 0 t)
  have h0 : NormedSpace.exp (-(0 : ℝ) • PA) (podError y yP 0) = projOrth u l (y 0) := by
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, pod_error_initial hyP0,
      podOrthProject_projTilde]
  rw [h0] at hftc
  have hsum : projOrth u l (y 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • PA) (projOrth u l (A (y s))) =
      NormedSpace.exp (-t • PA) (podError y yP t) := by rw [hftc]; abel
  rw [hsum, ← mul_apply_eq_comp]
  have hrad : ∀ x : PodOp n,
      x ∈ Metric.eball (0 : PodOp n) (NormedSpace.expSeries ℝ (PodOp n)).radius := by
    intro x; rw [NormedSpace.expSeries_radius_eq_top ℝ]; exact edist_lt_top _ _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (((Commute.refl PA).smul_left t).smul_right (-t)) (hrad _) (hrad _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- The operator norm of any continuous linear endomorphism `L` on `EuclideanSpace ℝ (Fin n)`
equals its largest singular value `σ_0(L)`. -/
theorem opNorm_eq_singularValues_zero (L : PodOp n) :
    ‖L‖ =
      (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).singularValues 0 := by
  let Llin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := L
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  have hle : ‖L‖ ≤ Llin.singularValues 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Llin.singularValues_nonneg 0) fun x ↦ ?_
    let v := Llin.rightSingularBasis; let w := Llin.leftSingularVector
    have hexp : L x = ∑ i : Fin d, (Llin.singularValues i * ⟪v i, x⟫_ℝ) • w i := by
      simpa [Llin, v, w, smul_smul] using Llin.apply_eq_sum_singularValues_smul x
    have hnorm_sq :
        ‖L x‖ ^ 2 = ∑ i : Fin d, ‖(Llin.singularValues i * ⟪v i, x⟫_ℝ) • w i‖ ^ 2 := by
      rw [hexp, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq]
      · intro j _ hji
        have horth : ⟪w i, w j⟫_ℝ = 0 := by
          rw [Llin.inner_leftSingularVector, ite_eq_right_iff.mpr (by tauto)]
        rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
      · intro hiS; exact absurd (Finset.mem_univ i) hiS
    have hsq_le : ‖L x‖ ^ 2 ≤ (Llin.singularValues 0 * ‖x‖) ^ 2 := by
      calc ‖L x‖ ^ 2 = ∑ i : Fin d, ‖(Llin.singularValues i * ⟪v i, x⟫_ℝ) • w i‖ ^ 2 := hnorm_sq
        _ ≤ ∑ i : Fin d, (Llin.singularValues i * ⟪v i, x⟫_ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have hw1 : ‖w i‖ ^ 2 ≤ 1 := by
                nlinarith [Llin.norm_leftSingularVector_le_one i, norm_nonneg (w i)]
              nlinarith [sq_nonneg (Llin.singularValues i * ⟪v i, x⟫_ℝ)]
        _ ≤ ∑ i : Fin d, Llin.singularValues 0 ^ 2 * ⟪v i, x⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [mul_pow]
              have hσ : Llin.singularValues i ^ 2 ≤ Llin.singularValues 0 ^ 2 := by
                nlinarith [Llin.singularValues_antitone (Nat.zero_le i.1),
                  Llin.singularValues_nonneg i]
              nlinarith [sq_nonneg ⟪v i, x⟫_ℝ]
        _ = Llin.singularValues 0 ^ 2 * ∑ i : Fin d, ‖⟪v i, x⟫_ℝ‖ ^ 2 := by
            rw [← Finset.mul_sum]; exact congrArg (Llin.singularValues 0 ^ 2 * ·)
              (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs])
        _ ≤ Llin.singularValues 0 ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (v.orthonormal.sum_inner_products_le x) (sq_nonneg _)
        _ = (Llin.singularValues 0 * ‖x‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg (L x))
      (mul_nonneg (Llin.singularValues_nonneg 0) (norm_nonneg x)) two_ne_zero).mp hsq_le
  refine le_antisymm hle ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Llin.singularValues_of_finrank_le (by simp)).le.trans (norm_nonneg L)
  · have hfin : 0 < d := by simpa [d, finrank_euclideanSpace_fin] using hn
    let i0 : Fin d := ⟨0, hfin⟩
    have hv := Llin.norm_apply_rightSingularBasis i0
    have h1 := L.le_opNorm (Llin.rightSingularBasis i0)
    rw [Llin.rightSingularBasis.norm_eq_one i0, mul_one] at h1
    change ‖Llin (Llin.rightSingularBasis i0)‖ = Llin.singularValues 0 at hv; exact hv ▸ h1

/-- The operator norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat` equals `singularValue A_mat 0`. -/
theorem opNorm_toEuclideanCLM_eq_singularValue (A_mat : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat‖ = singularValue A_mat 0 := by
  rw [opNorm_eq_singularValues_zero]
  simp [singularValue_def, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- Projected Jacobian bound for an affine/linear system `f(x, t) = A x + b` (Section 3.3,
Remark (c), Eq. (3.27)): `‖P̃ (∂f/∂x)(z)‖ = ‖P̃ A‖ ≤ ‖A‖ = σ_1(A)`. -/
theorem linear_system_lipschitz_le_singularValue
    (A_mat : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (u : PodBasis n) (l : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖(projTilde u l).comp
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat y + b) z)‖ ≤ singularValue A_mat 0 := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
  rw [(A.hasFDerivAt.add_const b).fderiv]
  calc ‖(projTilde u l).comp A‖ ≤ ‖projTilde u l‖ * ‖A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * singularValue A_mat 0 :=
        mul_le_mul (norm_projTilde_le_one u l)
          (opNorm_toEuclideanCLM_eq_singularValue A_mat).le (norm_nonneg A) zero_le_one
    _ = singularValue A_mat 0 := one_mul _

private theorem linear_proj_sub_le (A_mat : Matrix (Fin n) (Fin n) ℝ)
    (u : PodBasis n) (l : ℕ) (x xP : EuclideanSpace ℝ (Fin n)) :
    ‖projTilde u l (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat x -
      Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat xP)‖ ≤ singularValue A_mat 0 * ‖x - xP‖ := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
  have h1 := linear_system_lipschitz_le_singularValue A_mat 0 u l xP
  rw [(A.hasFDerivAt.add_const 0).fderiv] at h1
  calc ‖projTilde u l (A x - A xP)‖ = ‖((projTilde u l).comp A) (x - xP)‖ := by simp [map_sub]
    _ ≤ ‖(projTilde u l).comp A‖ * ‖x - xP‖ := ((projTilde u l).comp A).le_opNorm _
    _ ≤ singularValue A_mat 0 * ‖x - xP‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Second-derivative norm bound `‖y''(t)‖ = ‖A^2 y(t)‖ ≤ σ_1(A)^2 ‖y(t)‖` for a homogeneous
linear ODE `y'(t) = A y(t)`. -/
theorem linear_second_deriv_norm_le
    (A_mat : Matrix (Fin n) (Fin n) ℝ) {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t)) t) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t))) t ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t))‖ ≤ singularValue A_mat 0 ^ 2 * ‖y t‖ := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
  refine ⟨A.hasFDerivAt.comp_hasDerivAt t hy, ?_⟩
  have hA : ‖A‖ = singularValue A_mat 0 := opNorm_toEuclideanCLM_eq_singularValue A_mat
  calc ‖A (A (y t))‖ ≤ ‖A‖ * ‖A (y t)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (‖A‖ * ‖y t‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = singularValue A_mat 0 ^ 2 * ‖y t‖ := by rw [hA]; ring

/-- Fourth-derivative norm bound `‖y''''(t)‖ = ‖A^4 y(t)‖ ≤ σ_1(A)^4 ‖y(t)‖` for a homogeneous
linear ODE `y'(t) = A y(t)`. -/
theorem linear_fourth_deriv_norm_le
    (A_mat : Matrix (Fin n) (Fin n) ℝ) {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hy : ∀ s : ℝ, HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y s)) s) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y s))))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t))))) t ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t))))‖ ≤
      singularValue A_mat 0 ^ 4 * ‖y t‖ := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
  have hy2 : ∀ s : ℝ, HasDerivAt (fun r ↦ A (y r)) (A (A (y s))) s :=
    fun s ↦ A.hasFDerivAt.comp_hasDerivAt s (hy s)
  have hy3 : ∀ s : ℝ, HasDerivAt (fun r ↦ A (A (y r))) (A (A (A (y s)))) s :=
    fun s ↦ A.hasFDerivAt.comp_hasDerivAt s (hy2 s)
  refine ⟨A.hasFDerivAt.comp_hasDerivAt t (hy3 t), ?_⟩
  have hA : ‖A‖ = singularValue A_mat 0 := opNorm_toEuclideanCLM_eq_singularValue A_mat
  have h1 : ‖A (A (y t))‖ ≤ ‖A‖ ^ 2 * ‖y t‖ := by
    nlinarith [A.le_opNorm (A (y t)), A.le_opNorm (y t), norm_nonneg A, norm_nonneg (y t)]
  have h2 : ‖A (A (A (y t)))‖ ≤ ‖A‖ ^ 3 * ‖y t‖ := by
    nlinarith [A.le_opNorm (A (A (y t))), norm_nonneg A, pow_nonneg (norm_nonneg A) 2]
  have h3 : ‖A (A (A (A (y t))))‖ ≤ ‖A‖ ^ 4 * ‖y t‖ := by
    nlinarith [A.le_opNorm (A (A (A (y t)))), norm_nonneg A, pow_nonneg (norm_nonneg A) 3]
  rwa [hA] at h3

/-- Explicit Method 1 error bound for a homogeneous linear system `y'(t) = A y(t)`
(Section 3.3, Remark (c), repairing Eq. (3.29) with `σ_1(A)^2` and prefix-step dominance). -/
theorem linear_method1_bound
    {m : ℕ} {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {tGrid : Fin (m + 1) → ℝ} (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {y yP : ℝ → EuclideanSpace ℝ (Fin n)} {uY : PodBasis n}
    (huY : IsPodBasisOf (solutionSnapshotMatrix y tGrid) uY) (l : ℕ)
    (hy_ode : ∀ t : ℝ, HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t)) t)
    (hy_norm : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ θ) (hyP0 : yP 0 = projTilde uY l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt yP (projTilde uY l (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (yP t))) t)
    (i : Fin m) (hstep : ∀ j : Fin m, j ≤ i → stepSize tGrid j ≤ stepSize tGrid i)
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖podError y yP t‖ ≤
      (2 * singularValue (solutionSnapshotMatrix y tGrid) l +
        (singularValue A_mat 0 ^ 2 * θ) * (stepSize tGrid i ^ 2 / 8)) *
        Real.exp (singularValue A_mat 0 * t) := by
  have hσ₁ : 0 ≤ singularValue A_mat 0 := singularValue_nonneg A_mat 0
  have hy_cont : Continuous y :=
    (show Differentiable ℝ y from fun s ↦ (hy_ode s).differentiableAt).continuous
  have hyP_cont : ContinuousOn yP (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hyP_ode s hs
  refine proposition2_method1_error_bound
    (f := fun x _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat x)
    (Ψ := fun _ ↦ singularValue A_mat 0 ^ 2 * θ) hT hσ₁ h0 hTend hGrid huY l
    (fun s _ ↦ hy_ode s) hyP0 hyP_ode
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp hy_cont).continuousOn
    ((projTilde uY l).continuous.comp_continuousOn
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp hy_cont).continuousOn.sub
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp_continuousOn hyP_cont)))
    (fun s _ ↦ linear_proj_sub_le A_mat uY l (y s) (yP s))
    (fun _ ↦ mul_nonneg (sq_nonneg _) hθ) (fun s _ ↦ hy_ode s)
    (fun s _ ↦ (linear_second_deriv_norm_le A_mat (hy_ode s)).1)
    (fun j s hs ↦ (linear_second_deriv_norm_le A_mat (hy_ode s)).2.trans
      (mul_le_mul_of_nonneg_left
        (hy_norm s (subinterval_subset_Icc h0 hTend hGrid j hs)) (sq_nonneg _)))
    i (fun j hji ↦ ?_) ht
  have hsq : stepSize tGrid j ^ 2 ≤ stepSize tGrid i ^ 2 :=
    pow_le_pow_left₀ (stepSize_nonneg hGrid j) (hstep j hji) 2
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hθ)

/-- Explicit Method 2 error bound for a homogeneous linear system `y'(t) = A y(t)`
(Section 3.3, Remark (c), repairing Eq. (3.30) with `σ_1(A)^4`, sharp Hermite coefficient, and
prefix-step dominance). -/
theorem linear_method2_bound
    {m : ℕ} {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {tGrid : Fin (m + 1) → ℝ} (h0 : tGrid 0 = 0) (hTend : tGrid (Fin.last m) = T)
    (hGrid : ∀ i : Fin m, tGrid i.castSucc < tGrid i.succ)
    {y yP : ℝ → EuclideanSpace ℝ (Fin n)} {uZ : PodBasis n}
    (huZ : IsPodBasisOf
      (combinedSnapshots (solutionSnapshotMatrix y tGrid)
        (derivSnapshotMatrix (fun x _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat x) y tGrid)) uZ)
    (l : ℕ)
    (hy_ode : ∀ t : ℝ, HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y t)) t)
    (hy_norm : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ θ) (hyP0 : yP 0 = projTilde uZ l (y 0))
    (hyP_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt yP (projTilde uZ l (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (yP t))) t)
    (i : Fin m) (hstep : ∀ j : Fin m, j ≤ i → stepSize tGrid j ≤ stepSize tGrid i)
    {t : ℝ} (ht : t ∈ Set.Icc (tGrid i.castSucc) (tGrid i.succ)) :
    ‖podError y yP t‖ ≤
      (singularValue
          (combinedSnapshots (solutionSnapshotMatrix y tGrid)
            (derivSnapshotMatrix
              (fun x _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat x) y tGrid)) l *
        (1 + stepSize tGrid i / 4) +
      (singularValue A_mat 0 ^ 4 * θ) * (stepSize tGrid i ^ 4 / 384)) *
        Real.exp (singularValue A_mat 0 * t) := by
  have hσ₁ : 0 ≤ singularValue A_mat 0 := singularValue_nonneg A_mat 0
  have hy_cont : Continuous y :=
    (show Differentiable ℝ y from fun s ↦ (hy_ode s).differentiableAt).continuous
  have hyP_cont : ContinuousOn yP (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hyP_ode s hs
  have hy₂ : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y r))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat (y s))) s :=
    fun s _ ↦ (linear_second_deriv_norm_le A_mat (hy_ode s)).1
  refine proposition3_method2_error_bound
    (f := fun x _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat x)
    (Φ := fun _ ↦ singularValue A_mat 0 ^ 4 * θ) hT hσ₁ h0 hTend hGrid huZ l
    (fun s _ ↦ hy_ode s) hyP0 hyP_ode
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp hy_cont).continuousOn
    ((projTilde uZ l).continuous.comp_continuousOn
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp hy_cont).continuousOn.sub
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).continuous.comp_continuousOn hyP_cont)))
    (fun s _ ↦ linear_proj_sub_le A_mat uZ l (y s) (yP s))
    (fun _ ↦ mul_nonneg (pow_nonneg hσ₁ 4) hθ) hy₂
    (fun s hs ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat).hasFDerivAt.comp_hasDerivAt s (hy₂ s hs))
    (fun s _ ↦ (linear_fourth_deriv_norm_le A_mat hy_ode).1)
    (fun j s hs ↦ (linear_fourth_deriv_norm_le A_mat hy_ode).2.trans
      (mul_le_mul_of_nonneg_left
        (hy_norm s (subinterval_subset_Icc h0 hTend hGrid j hs)) (pow_nonneg hσ₁ 4)))
    i (fun j hji ↦ ?_) ht
  have h1 := hstep j hji
  have h4 : stepSize tGrid j ^ 4 ≤ stepSize tGrid i ^ 4 :=
    pow_le_pow_left₀ (stepSize_nonneg hGrid j) h1 4
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) (singularValue_nonneg _ l))
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (pow_nonneg hσ₁ 4) hθ))

end LinearSystems

/-! ### Semidiscretized FitzHugh–Nagumo System with Diffusion (Section 4) -/

section FitzHughNagumo

/-- Method-of-lines finite-difference right-hand side for the 1D FitzHugh–Nagumo system with
diffusion (Section 4, Eq. (4.6)) on `EuclideanSpace ℝ (Fin (2 * (L + 1)))`, where
coordinates `0..L` store `v_0..v_L` and coordinates `(L + 1)..(2 L + 1)` store `w_0..w_L` with
Dirichlet boundary conditions `w_0(t), w_L(t)` (`dw_0/dt = 0`, `dw_L/dt = 0`). -/
@[expose] noncomputable def fhndSemidiscreteRHS (L : ℕ) (D₁ D₂ dx lam a c b : ℝ)
    (w₀ wL I₀ I₁ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (L + 1)))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (2 * (L + 1))) :=
  WithLp.toLp 2 fun k : Fin (2 * (L + 1)) ↦
    let v : ℕ → ℝ := fun i ↦ if h : i < L + 1 then z.ofLp ⟨i, by omega⟩ else 0
    let w : ℕ → ℝ := fun i ↦
      if i = 0 then w₀ t else if i = L then wL t
      else if h : (L + 1) + i < 2 * (L + 1) then z.ofLp ⟨(L + 1) + i, h⟩ else 0
    let f₁ : ℝ → ℝ → ℝ := fun vv ww ↦ lam * (vv * (1 - vv) * (vv - a) - ww)
    let f₂ : ℝ → ℝ → ℝ := fun vv ww ↦ c * vv - b * ww
    if k.1 < L + 1 then
      let j := k.1
      if j = 0 then D₁ / dx ^ 2 * (v 2 - v 1 + dx * I₀ t) + f₁ (v 0) (w 0)
      else if j = L then D₁ / dx ^ 2 * (v (L - 2) - v (L - 1) - dx * I₁ t) + f₁ (v L) (w L)
      else D₁ / dx ^ 2 * (v (j + 1) - 2 * v j + v (j - 1)) + f₁ (v j) (w j)
    else
      let j := k.1 - (L + 1)
      if j = 0 ∨ j = L then 0
      else D₂ / dx ^ 2 * (w (j + 1) - 2 * w j + w (j - 1)) + f₂ (v j) (w j)

/-- Unapplied definitional equation for `fhndSemidiscreteRHS`. -/
theorem fhndSemidiscreteRHS_def (L : ℕ) (D₁ D₂ dx lam a c b : ℝ) (w₀ wL I₀ I₁ : ℝ → ℝ) :
    fhndSemidiscreteRHS L D₁ D₂ dx lam a c b w₀ wL I₀ I₁ =
      fun z t ↦ WithLp.toLp 2 fun k : Fin (2 * (L + 1)) ↦
        let v : ℕ → ℝ := fun i ↦ if h : i < L + 1 then z.ofLp ⟨i, by omega⟩ else 0
        let w : ℕ → ℝ := fun i ↦
          if i = 0 then w₀ t else if i = L then wL t
          else if h : (L + 1) + i < 2 * (L + 1) then z.ofLp ⟨(L + 1) + i, h⟩ else 0
        let f₁ : ℝ → ℝ → ℝ := fun vv ww ↦ lam * (vv * (1 - vv) * (vv - a) - ww)
        let f₂ : ℝ → ℝ → ℝ := fun vv ww ↦ c * vv - b * ww
        if k.1 < L + 1 then
          let j := k.1
          if j = 0 then D₁ / dx ^ 2 * (v 2 - v 1 + dx * I₀ t) + f₁ (v 0) (w 0)
          else if j = L then D₁ / dx ^ 2 * (v (L - 2) - v (L - 1) - dx * I₁ t) + f₁ (v L) (w L)
          else D₁ / dx ^ 2 * (v (j + 1) - 2 * v j + v (j - 1)) + f₁ (v j) (w j)
        else
          let j := k.1 - (L + 1)
          if j = 0 ∨ j = L then 0
          else D₂ / dx ^ 2 * (w (j + 1) - 2 * w j + w (j - 1)) + f₂ (v j) (w j) := rfl

/-- Coordinate evaluation formula for `fhndSemidiscreteRHS`. -/
@[simp] theorem fhndSemidiscreteRHS_apply (L : ℕ) (D₁ D₂ dx lam a c b : ℝ)
    (w₀ wL I₀ I₁ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin (2 * (L + 1))))
    (t : ℝ) (k : Fin (2 * (L + 1))) :
    (fhndSemidiscreteRHS L D₁ D₂ dx lam a c b w₀ wL I₀ I₁ z t).ofLp k =
      let v : ℕ → ℝ := fun i ↦ if h : i < L + 1 then z.ofLp ⟨i, by omega⟩ else 0
      let w : ℕ → ℝ := fun i ↦
        if i = 0 then w₀ t else if i = L then wL t
        else if h : (L + 1) + i < 2 * (L + 1) then z.ofLp ⟨(L + 1) + i, h⟩ else 0
      let f₁ : ℝ → ℝ → ℝ := fun vv ww ↦ lam * (vv * (1 - vv) * (vv - a) - ww)
      let f₂ : ℝ → ℝ → ℝ := fun vv ww ↦ c * vv - b * ww
      if k.1 < L + 1 then
        let j := k.1
        if j = 0 then D₁ / dx ^ 2 * (v 2 - v 1 + dx * I₀ t) + f₁ (v 0) (w 0)
        else if j = L then D₁ / dx ^ 2 * (v (L - 2) - v (L - 1) - dx * I₁ t) + f₁ (v L) (w L)
        else D₁ / dx ^ 2 * (v (j + 1) - 2 * v j + v (j - 1)) + f₁ (v j) (w j)
      else
        let j := k.1 - (L + 1)
        if j = 0 ∨ j = L then 0
        else D₂ / dx ^ 2 * (w (j + 1) - 2 * w j + w (j - 1)) + f₂ (v j) (w j) := rfl

/-- System matrix of the homogeneous linear semidiscretized FitzHugh–Nagumo system obtained when
`λ = 0`, `I_0 = 0`, `I_1 = 0`, `w_0 = 0`, and `w_L = 0` (Section 4, Experiment A). -/
@[expose] noncomputable def fhndLinearMatrix (L : ℕ) (D₁ D₂ dx c b : ℝ) :
    Matrix (Fin (2 * (L + 1))) (Fin (2 * (L + 1))) ℝ :=
  Matrix.of fun r s ↦
    (fhndSemidiscreteRHS L D₁ D₂ dx 0 0 c b (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (EuclideanSpace.single s (1 : ℝ)) 0).ofLp r

/-- Unapplied definitional equation for `fhndLinearMatrix`. -/
theorem fhndLinearMatrix_def (L : ℕ) (D₁ D₂ dx c b : ℝ) :
    fhndLinearMatrix L D₁ D₂ dx c b =
      Matrix.of fun r s ↦
        (fhndSemidiscreteRHS L D₁ D₂ dx 0 0 c b (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (EuclideanSpace.single s (1 : ℝ)) 0).ofLp r := rfl

/-- Entrywise evaluation formula for `fhndLinearMatrix`. -/
@[simp] theorem fhndLinearMatrix_apply (L : ℕ) (D₁ D₂ dx c b : ℝ)
    (r s : Fin (2 * (L + 1))) :
    fhndLinearMatrix L D₁ D₂ dx c b r s =
      (fhndSemidiscreteRHS L D₁ D₂ dx 0 0 c b (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (EuclideanSpace.single s (1 : ℝ)) 0).ofLp r := rfl

/-- Continuous linear operator induced by `fhndLinearMatrix L D₁ D₂ dx c b`. -/
@[expose] noncomputable def fhndLinearOp (L : ℕ) (D₁ D₂ dx c b : ℝ) : PodOp (2 * (L + 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (fhndLinearMatrix L D₁ D₂ dx c b)

/-- Unapplied definitional equation for `fhndLinearOp`. -/
theorem fhndLinearOp_def (L : ℕ) (D₁ D₂ dx c b : ℝ) :
    fhndLinearOp L D₁ D₂ dx c b =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (fhndLinearMatrix L D₁ D₂ dx c b) := rfl

/-- Pointwise evaluation formula for `fhndLinearOp`. -/
@[simp] theorem fhndLinearOp_apply (L : ℕ) (D₁ D₂ dx c b : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (L + 1)))) :
    fhndLinearOp L D₁ D₂ dx c b z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (fhndLinearMatrix L D₁ D₂ dx c b) z := rfl

private theorem homogeneous_coord_linear (L : ℕ) (D₁ D₂ dx a c b : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (L + 1)))) (t : ℝ) (r : Fin (2 * (L + 1))) :
    (fhndSemidiscreteRHS L D₁ D₂ dx 0 a c b
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z t).ofLp r =
    ∑ s : Fin (2 * (L + 1)),
      (fhndSemidiscreteRHS L D₁ D₂ dx 0 0 c b
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (EuclideanSpace.single s (1 : ℝ)) 0).ofLp r * z.ofLp s := by
  have hsingle (q s : Fin (2 * (L + 1))) :
      (EuclideanSpace.single s (1 : ℝ)).ofLp q = if q = s then 1 else 0 := by
    simp [EuclideanSpace.single]
  have hsum_coord (q : Fin (2 * (L + 1))) :
      ∑ s : Fin (2 * (L + 1)), (if q = s then (1 : ℝ) else 0) * z.ofLp s = z.ofLp q := by
    rw [Finset.sum_eq_single q]; · simp
    · intro s _ hsq; simp [Ne.symm hsq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hv_sum (i : ℕ) :
      (if h : i < L + 1 then z.ofLp ⟨i, by omega⟩ else (0 : ℝ)) =
      ∑ s : Fin (2 * (L + 1)),
        (if h : i < L + 1 then (EuclideanSpace.single s (1 : ℝ)).ofLp ⟨i, by omega⟩ else 0) *
          z.ofLp s := by
    by_cases hi : i < L + 1
    · simp only [hi, ↓reduceDIte, hsingle]; exact (hsum_coord ⟨i, by omega⟩).symm
    · simp [hi]
  have hv_sum_lt {i : ℕ} (hi : i < L + 1) :
      z.ofLp ⟨i, by omega⟩ = ∑ s : Fin (2 * (L + 1)),
        (EuclideanSpace.single s (1 : ℝ)).ofLp ⟨i, by omega⟩ * z.ofLp s := by
    have h := hv_sum i; simp only [hi, ↓reduceDIte] at h; exact h
  have hw_sum (i : ℕ) :
      (if i = 0 then (0 : ℝ) else if i = L then 0
        else if h : (L + 1) + i < 2 * (L + 1) then z.ofLp ⟨(L + 1) + i, h⟩ else 0) =
      ∑ s : Fin (2 * (L + 1)),
        (if i = 0 then (0 : ℝ) else if i = L then 0
          else if h : (L + 1) + i < 2 * (L + 1) then
            (EuclideanSpace.single s (1 : ℝ)).ofLp ⟨(L + 1) + i, h⟩
          else 0) * z.ofLp s := by
    by_cases hi0 : i = 0; · simp [hi0]
    by_cases hiL : i = L; · simp [hiL]
    by_cases hi : (L + 1) + i < 2 * (L + 1)
    · simp only [hi0, hiL, hi, ↓reduceIte, ↓reduceDIte, hsingle]
      exact (hsum_coord ⟨(L + 1) + i, hi⟩).symm
    · simp [hiL, hi]
  simp only [fhndSemidiscreteRHS_apply, zero_mul, add_zero, mul_zero]
  by_cases hr : r.1 < L + 1
  · simp only [hr, ↓reduceIte, ↓reduceDIte]
    by_cases h0 : r.1 = 0
    · simp only [h0, ↓reduceIte]
      rw [hv_sum 2, hv_sum 1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    · by_cases hL : r.1 = L
      · simp only [ite_eq_right (c := r.1 = 0) h0, ite_eq_left (c := r.1 = L) hL, sub_zero]
        rw [hv_sum (L - 2), hv_sum (L - 1), ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      · simp only [ite_eq_right (c := r.1 = 0) h0, ite_eq_right (c := r.1 = L) hL]
        rw [hv_sum (r.1 + 1), hv_sum_lt hr, hv_sum (r.1 - 1)]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
  · simp only [hr, ↓reduceIte]
    by_cases hj : r.1 - (L + 1) = 0 ∨ r.1 - (L + 1) = L
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      rw [hw_sum (r.1 - (L + 1) + 1), hw_sum (r.1 - (L + 1)), hw_sum (r.1 - (L + 1) - 1),
        hv_sum (r.1 - (L + 1))]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- When `λ = 0`, `I_0 = 0`, `I_1 = 0`, `w_0 = 0`, and `w_L = 0`, the semidiscretized
FitzHugh–Nagumo system (Section 4, Experiment A) reduces to the autonomous linear system
`dz/dt = fhndLinearOp L D₁ D₂ dx c b z`. -/
theorem fhndSemidiscreteRHS_homogeneous_linear (L : ℕ) (D₁ D₂ dx a c b : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (L + 1)))) (t : ℝ) :
    fhndSemidiscreteRHS L D₁ D₂ dx 0 a c b
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z t =
      fhndLinearOp L D₁ D₂ dx c b z := by
  ext r
  rw [homogeneous_coord_linear, fhndLinearOp_apply, Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [fhndLinearMatrix_apply]

/-- In the homogeneous linear FitzHugh–Nagumo system (Section 4, Experiment A), the two rows
corresponding to the boundary recovery variables `w_0` (at index `L + 1`) and `w_L` (at index
`(L + 1) + L`) vanish identically, accounting for the two zero eigenvalues of the system
matrix. -/
theorem fhndSemidiscreteRHS_homogeneous_zero_rows (L : ℕ) (D₁ D₂ dx a c b : ℝ)
    (z : EuclideanSpace ℝ (Fin (2 * (L + 1)))) (t : ℝ) :
    (fhndSemidiscreteRHS L D₁ D₂ dx 0 a c b
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z t).ofLp ⟨L + 1, by omega⟩ = 0 ∧
    (fhndSemidiscreteRHS L D₁ D₂ dx 0 a c b
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z t).ofLp
      ⟨(L + 1) + L, by omega⟩ = 0 := by
  constructor <;> simp

end FitzHughNagumo

end Papers.arxiv_1501_02004
