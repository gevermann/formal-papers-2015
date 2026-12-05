/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1504_04677.ForwardModel
public import Papers.arxiv_1504_04677.RegularizersAndProx
public import Papers.arxiv_1504_04677.RobustMisfits

/-!
# Acoustic 2D Helmholtz Witnesses, Regularization Bias, PQN Subproblems, and Outlier Resistance

Concrete non-degenerate witnesses and joint satisfiability results for the full-waveform inversion
(FWI) framework of Stephen Becker, Lior Horesh, Aleksandr Aravkin, and Sergiy Zhuk,
*General Optimization Framework for Robust and Regularized 3D Full Waveform Inversion*
(`arXiv:1504.04677v1`). All public declarations live in `namespace Papers.arxiv_1504_04677`.

1. **2D `2 × 2` five-point Dirichlet Laplacian**: `dirichlet1D2` and its Kronecker-sum 2D
   Laplacian `laplacian2D2x2 := Matrix.kroneckerSum dirichlet1D2 dirichlet1D2`, with symmetry,
   spectral coercivity `2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (laplacian2D2x2 *ᵥ v)` via Kronecker-sum quadratic
   decomposition, and positive definiteness.
2. **Multi-frequency 2D acoustic Helmholtz system & resonance vs damping**: non-constant positive
   squared slowness `witnessSlowness`, perturbed background slowness `witnessInitSlowness`,
   two frequencies `witnessFreq`, two receivers `witnessReceiver`, two distinct sources
   `witnessSources`, forward data `witnessData`, joint invertibility and unique wavefield recovery,
   undamped resonance failure at `ω = √2` vs unconditional damped invertibility, exact
   adjoint-state Fréchet derivatives, and simultaneous Assumption 1 differentiability of
   `lsMisfit`, `huberMisfit 1`, `hybridMisfit 1`, and `studentMisfit 1` contrasted with
   `not_differentiableAt_l1Misfit`.
3. **Regularization bias & PQN–Helmholtz subproblem witnesses**: concrete Lasso (`λ = 100`) and
   $\ell_1$-ball (`τ = 1`) bias witnesses showing the unregularized zero-misfit model need not
   minimize the regularized objective, plus joint existence, uniqueness, and TFAE optimality
   equivalences (SPG/`projL1Ball` and Lasso soft-thresholding) for the PQN quadratic subproblem
   driven by the exact Helmholtz adjoint-state gradient at `witnessInitSlowness`.
4. **4-observation outlier resistance witness**: explicit contrast on `Fin 4 → ℝ` with three clean
   observations at `0` and one large outlier `c = 100`, comparing least-squares (`m* = 25`,
   gradient `-200`), Huber (`δ = 1`, outlier influence `-1`), and Student's $t$ (`ν = 1`, total
   derivative `-200 / 10001` at `0` and stationary point `m* ∈ Set.Ioo (-1 / 4) (1 / 4)`).

## Main declarations

* **2D `2 × 2` Laplacian**: `dirichlet1D2`, `isSymm_dirichlet1D2`,
  `one_mul_dotProduct_le_dirichlet1D2`, `posDef_dirichlet1D2`, `laplacian2D2x2`,
  `isSymm_laplacian2D2x2`, `two_mul_dotProduct_le_laplacian2D2x2`, `posDef_laplacian2D2x2`.
* **Helmholtz forward, resonance & sensitivity witnesses**: `witnessSlowness`,
  `witnessInitSlowness`, `witnessFreq`, `witnessReceiver`, `witnessSources`, `witnessData`,
  `isUnit_helmholtz_witnessSlowness`, `isUnit_helmholtz_witnessInitSlowness`,
  `existsUnique_wavefield_witnessSlowness`, `classicLSObj_witnessSlowness_eq_zero`,
  `forward_jointly_satisfiable_witness`, `helmholtz_resonance_mulVec_ones`,
  `not_isUnit_helmholtz_resonance`, `det_helmholtz_resonance_eq_zero`,
  `isUnit_dampedHelmholtz_resonance`, `det_dampedHelmholtz_resonance_ne_zero`,
  `hasFDerivAt_classicLSObj_witnessSlowness`, `hasFDerivAt_classicLSObj_witnessInitSlowness`,
  `adjointStateGrad_witnessSlowness_eq_zero`, `hasFDerivAt_classicLSObj_witnessSlowness_zero`,
  `assumption1_misfits_witness`.
* **Regularization bias & PQN subproblem witnesses**: `classicLSObj_zero_le`,
  `lasso_regularization_bias_witness`, `l1Ball_regularization_bias_witness`, `witnessInitGrad`,
  `witnessPqnHessian`, `pqn_helmholtz_l1Ball_witness`, `pqn_helmholtz_lasso_witness`,
  `pqn_helmholtz_joint_witness`.
* **4-observation outlier resistance witness**: `outlierObs`, `ls_outlier_isMinOn_iff`,
  `ls_outlier_existsUnique_min_100`, `ls_outlier_deriv_zero`, `huber_outlier_influence_at_zero`,
  `huber_outlier_deriv_zero`, `student_outlier_deriv_zero`,
  `student_outlier_exists_stationary_near_zero`, `outlier_resistance_witness`.

## Source correspondence

* `OptimizationFormulations_ext.tex` (`arXiv:1504.04677v1`):
  * *Method and Theory* (Eq. (1)–(4), Assumptions 1–2, PQN subproblem): concrete 2D `2 × 2`
    acoustic Helmholtz, sensitivity, and PQN witnesses.
  * Figure 1 and *Formulation Examples — Robust Penalties* (lines 263–273): 4-observation outlier
    witness.
* `results_ext.tex` (`arXiv:1504.04677v1`, *Results*):
  * Lines 4–5: Lasso and $\ell_1$-ball regularization bias witnesses (`generalizedObj` vs zero
    least-squares test-model misfit).
-/

public section

noncomputable section

open Filter Set Matrix
open scoped NNReal InnerProductSpace Topology

namespace Papers.arxiv_1504_04677

/-! ### 1. 2D `2 × 2` Five-Point Dirichlet Laplacian via Kronecker Sum -/

section Laplacian2D

/-- 1D `2 × 2` Dirichlet tridiagonal stiffness matrix `[[2, -1], [-1, 2]]`. -/
@[expose]
def dirichlet1D2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Definitional unfolding of `dirichlet1D2`. -/
theorem dirichlet1D2_def :
    dirichlet1D2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := rfl

/-- Entrywise evaluation of `dirichlet1D2`. -/
@[simp, grind =]
theorem dirichlet1D2_apply (i j : Fin 2) :
    dirichlet1D2 i j = if i = j then 2 else -1 := rfl

/-- Symmetry of `dirichlet1D2`. -/
theorem isSymm_dirichlet1D2 : dirichlet1D2.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, dirichlet1D2_apply, eq_comm]

/-- Spectral coercivity `v ⬝ᵥ v ≤ v ⬝ᵥ (dirichlet1D2 *ᵥ v)` on `Fin 2 → ℝ`. -/
theorem one_mul_dotProduct_le_dirichlet1D2 :
    ∀ v : Fin 2 → ℝ, v ⬝ᵥ v ≤ v ⬝ᵥ (dirichlet1D2 *ᵥ v) := by
  intro v
  have hid : v ⬝ᵥ (dirichlet1D2 *ᵥ v) - v ⬝ᵥ v = (v 0 - v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, dirichlet1D2_apply]
    norm_num
    ring
  linarith [sq_nonneg (v 0 - v 1)]

/-- Positive definiteness of `dirichlet1D2`. -/
theorem posDef_dirichlet1D2 : dirichlet1D2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_dirichlet1D2) fun v hv ↦ ?_
  simp only [star_trivial]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, v i₀ ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have hvv : 0 < v ⬝ᵥ v := by
    rw [dotProduct]
    have hle := Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
    have hpos : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
    exact lt_of_lt_of_le hpos hle
  exact hvv.trans_le (one_mul_dotProduct_le_dirichlet1D2 v)

/-- 2D `2 × 2` five-point Dirichlet Laplacian `Matrix.kroneckerSum dirichlet1D2 dirichlet1D2` on
`Fin 2 × Fin 2` (4 interior grid nodes). -/
@[expose]
def laplacian2D2x2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.kroneckerSum dirichlet1D2 dirichlet1D2

/-- Definitional unfolding of `laplacian2D2x2`. -/
theorem laplacian2D2x2_def :
    laplacian2D2x2 = Matrix.kroneckerSum dirichlet1D2 dirichlet1D2 := rfl

/-- Entrywise evaluation of `laplacian2D2x2`. -/
@[simp, grind =]
theorem laplacian2D2x2_apply (i j : Fin 2 × Fin 2) :
    laplacian2D2x2 i j =
      (if i.2 = j.2 then dirichlet1D2 i.1 j.1 else 0) +
        (if i.1 = j.1 then dirichlet1D2 i.2 j.2 else 0) :=
  Matrix.kroneckerSum_apply dirichlet1D2 dirichlet1D2 i j

/-- Symmetry of `laplacian2D2x2`. -/
theorem isSymm_laplacian2D2x2 : laplacian2D2x2.IsSymm := by
  rw [laplacian2D2x2_def]
  exact isSymm_dirichlet1D2.kroneckerSum isSymm_dirichlet1D2

private lemma dotProduct_kroneckerSum_mulVec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) (v : m × n → ℝ) :
    v ⬝ᵥ (Matrix.kroneckerSum A B *ᵥ v) =
      (∑ j : n, (fun i ↦ v (i, j)) ⬝ᵥ (A *ᵥ fun i ↦ v (i, j))) +
        (∑ i : m, (fun j ↦ v (i, j)) ⬝ᵥ (B *ᵥ fun j ↦ v (i, j))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerSum_apply, Fintype.sum_prod_type]
  have hrow (i : m) (j : n) :
      (∑ k : m, ∑ l : n, ((if j = l then A i k else 0) + (if i = k then B j l else 0)) * v (k, l)) =
        (∑ k : m, A i k * v (k, j)) + ∑ l : n, B j l * v (i, l) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- Spectral coercivity `2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (laplacian2D2x2 *ᵥ v)` proven via Kronecker-sum
quadratic decomposition. -/
theorem two_mul_dotProduct_le_laplacian2D2x2 :
    ∀ v : Fin 2 × Fin 2 → ℝ, 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (laplacian2D2x2 *ᵥ v) := by
  intro v
  rw [laplacian2D2x2_def, dotProduct_kroneckerSum_mulVec]
  have hA : (∑ j : Fin 2, (fun i ↦ v (i, j)) ⬝ᵥ (fun i ↦ v (i, j))) ≤
      ∑ j : Fin 2, (fun i ↦ v (i, j)) ⬝ᵥ (dirichlet1D2 *ᵥ fun i ↦ v (i, j)) :=
    Finset.sum_le_sum fun j _ ↦ one_mul_dotProduct_le_dirichlet1D2 (fun i ↦ v (i, j))
  have hB : (∑ i : Fin 2, (fun j ↦ v (i, j)) ⬝ᵥ (fun j ↦ v (i, j))) ≤
      ∑ i : Fin 2, (fun j ↦ v (i, j)) ⬝ᵥ (dirichlet1D2 *ᵥ fun j ↦ v (i, j)) :=
    Finset.sum_le_sum fun i _ ↦ one_mul_dotProduct_le_dirichlet1D2 (fun j ↦ v (i, j))
  have hvA : (∑ j : Fin 2, (fun i ↦ v (i, j)) ⬝ᵥ (fun i ↦ v (i, j))) = v ⬝ᵥ v := by
    simp only [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hvB : (∑ i : Fin 2, (fun j ↦ v (i, j)) ⬝ᵥ (fun j ↦ v (i, j))) = v ⬝ᵥ v := by
    simp only [dotProduct, Fintype.sum_prod_type]
  linarith

/-- Positive definiteness of `laplacian2D2x2`. -/
theorem posDef_laplacian2D2x2 : laplacian2D2x2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_laplacian2D2x2) fun v hv ↦ ?_
  simp only [star_trivial]
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin 2 × Fin 2, v p₀ ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have hvv : 0 < v ⬝ᵥ v := by
    rw [dotProduct]
    have hle := Finset.single_le_sum (fun p _ ↦ mul_self_nonneg (v p)) (Finset.mem_univ p₀)
    have hpos : 0 < v p₀ * v p₀ := mul_self_pos.mpr hp₀
    exact lt_of_lt_of_le hpos hle
  linarith [two_mul_dotProduct_le_laplacian2D2x2 v]

end Laplacian2D

/-! ### 2. Multi-Frequency, Multi-Source/Receiver 2D Acoustic Helmholtz System -/

section HelmholtzWitness

/-- Heterogeneous positive squared slowness on the `2 × 2` grid (`0 < m p < 2`):
`(0,0) ↦ 1`, `(0,1) ↦ 3 / 2`, `(1,0) ↦ 7 / 4`, `(1,1) ↦ 1 / 2`. -/
@[expose]
def witnessSlowness (p : Fin 2 × Fin 2) : ℝ :=
  if p.1 = 0 then (if p.2 = 0 then 1 else 3 / 2) else (if p.2 = 0 then 7 / 4 else 1 / 2)

/-- Definitional unfolding of `witnessSlowness`. -/
theorem witnessSlowness_def :
    witnessSlowness = fun p : Fin 2 × Fin 2 ↦
      if p.1 = 0 then (if p.2 = 0 then (1 : ℝ) else 3 / 2)
      else (if p.2 = 0 then 7 / 4 else 1 / 2) := rfl

/-- Pointwise evaluation of `witnessSlowness`. -/
@[simp, grind =]
theorem witnessSlowness_apply (p : Fin 2 × Fin 2) :
    witnessSlowness p =
      if p.1 = 0 then (if p.2 = 0 then (1 : ℝ) else 3 / 2)
      else (if p.2 = 0 then 7 / 4 else 1 / 2) := rfl

/-- Positivity of `witnessSlowness`. -/
theorem witnessSlowness_pos (p : Fin 2 × Fin 2) : 0 < witnessSlowness p := by
  fin_cases p <;> simp

/-- Upper bound `witnessSlowness p < 2` ensuring low-frequency Helmholtz coercivity. -/
theorem witnessSlowness_lt_two (p : Fin 2 × Fin 2) : witnessSlowness p < 2 := by
  fin_cases p <;> simp <;> norm_num

/-- Distinctness of all four grid values of `witnessSlowness`. -/
theorem witnessSlowness_injective : Function.Injective witnessSlowness := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> norm_num at hpq

/-- Exact $\ell_1$ norm `∑ p, |witnessSlowness p| = 19 / 4`. -/
theorem sum_abs_witnessSlowness : ∑ p : Fin 2 × Fin 2, |witnessSlowness p| = 19 / 4 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, witnessSlowness_apply]
  norm_num

/-- Homogeneous positive initial background slowness `fun _ ↦ 1` distinct from
`witnessSlowness`. -/
@[expose]
def witnessInitSlowness : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `witnessInitSlowness`. -/
theorem witnessInitSlowness_def : witnessInitSlowness = fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ) := rfl

/-- Pointwise evaluation of `witnessInitSlowness`. -/
@[simp, grind =]
theorem witnessInitSlowness_apply (p : Fin 2 × Fin 2) : witnessInitSlowness p = 1 := rfl

/-- `witnessInitSlowness` differs from `witnessSlowness`. -/
theorem witnessInitSlowness_ne_witnessSlowness : witnessInitSlowness ≠ witnessSlowness := by
  intro h
  have hval := congr_fun h (0, 1)
  simp [witnessInitSlowness_apply, witnessSlowness_apply] at hval
  norm_num at hval

/-- Two inversion frequencies `ω₀ = 1 / 2` and `ω₁ = 1`. -/
@[expose]
def witnessFreq (k : Fin 2) : ℝ := if k = 0 then 1 / 2 else 1

/-- Definitional unfolding of `witnessFreq`. -/
theorem witnessFreq_def : witnessFreq = fun k : Fin 2 ↦ if k = 0 then (1 / 2 : ℝ) else 1 := rfl

/-- Pointwise evaluation of `witnessFreq`. -/
@[simp, grind =]
theorem witnessFreq_apply (k : Fin 2) : witnessFreq k = if k = 0 then 1 / 2 else 1 := rfl

/-- Receiver sampling matrix `S` observing nodes `(0, 0)` and `(1, 1)`. -/
@[expose]
def witnessReceiver : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i p ↦ if p = (if i = 0 then (0, 0) else (1, 1)) then 1 else 0

/-- Definitional unfolding of `witnessReceiver`. -/
theorem witnessReceiver_def :
    witnessReceiver =
      Matrix.of fun i : Fin 2 ↦ fun p : Fin 2 × Fin 2 ↦
        if p = (if i = 0 then (0, 0) else (1, 1)) then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `witnessReceiver`. -/
@[simp, grind =]
theorem witnessReceiver_apply (i : Fin 2) (p : Fin 2 × Fin 2) :
    witnessReceiver i p = if p = (if i = 0 then (0, 0) else (1, 1)) then 1 else 0 := rfl

/-- Multi-source matrix `Q` placing unit point sources at distinct nodes `(0, 1)` and `(1, 0)`. -/
@[expose]
def witnessSources : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p k ↦ if p = (if k = 0 then (0, 1) else (1, 0)) then 1 else 0

/-- Definitional unfolding of `witnessSources`. -/
theorem witnessSources_def :
    witnessSources =
      Matrix.of fun p : Fin 2 × Fin 2 ↦ fun k : Fin 2 ↦
        if p = (if k = 0 then (0, 1) else (1, 0)) then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `witnessSources`. -/
@[simp, grind =]
theorem witnessSources_apply (p : Fin 2 × Fin 2) (k : Fin 2) :
    witnessSources p k = if p = (if k = 0 then (0, 1) else (1, 0)) then 1 else 0 := rfl

/-- Synthetic noise-free frequency-domain data generated at `witnessSlowness`. -/
@[expose]
def witnessData (ω : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
    witnessReceiver witnessSources witnessSlowness

/-- Definitional unfolding of `witnessData`. -/
theorem witnessData_def (ω : Fin 2) :
    witnessData ω = forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      witnessReceiver witnessSources witnessSlowness := rfl

/-- Entrywise evaluation of `witnessData`. -/
@[simp, grind =]
theorem witnessData_apply (ω i k : Fin 2) :
    witnessData ω i k =
      forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources witnessSlowness i k := rfl

/-- Invertibility of `helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness` for all
frequencies `ω : Fin 2`. -/
theorem isUnit_helmholtz_witnessSlowness :
    ∀ ω : Fin 2, IsUnit (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness) := by
  intro ω
  refine isUnit_helmholtzMatrix_of_coercive isSymm_laplacian2D2x2
    two_mul_dotProduct_le_laplacian2D2x2 fun p ↦ ?_
  fin_cases ω <;> fin_cases p <;> simp <;> norm_num

/-- Invertibility of `helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessInitSlowness` for
all frequencies `ω : Fin 2`. -/
theorem isUnit_helmholtz_witnessInitSlowness :
    ∀ ω : Fin 2, IsUnit (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessInitSlowness) := by
  intro ω
  refine isUnit_helmholtzMatrix_of_coercive isSymm_laplacian2D2x2
    two_mul_dotProduct_le_laplacian2D2x2 fun p ↦ ?_
  fin_cases ω
  · simp
    norm_num
  · simp

/-- Invertibility of `helmholtzMatrix laplacian2D2x2 (witnessFreq ω) 0` for all `ω : Fin 2`. -/
theorem isUnit_helmholtz_zero :
    ∀ ω : Fin 2, IsUnit (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) 0) := by
  intro ω
  refine isUnit_helmholtzMatrix_of_coercive isSymm_laplacian2D2x2
    two_mul_dotProduct_le_laplacian2D2x2 fun p ↦ ?_
  simp

/-- Unique wavefield recovery for every frequency `ω` and source index `k` at `witnessSlowness`.
-/
theorem existsUnique_wavefield_witnessSlowness (ω k : Fin 2) :
    ∃! u : Fin 2 × Fin 2 → ℝ,
      IsWaveSolution (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness) u
        (witnessSources.col k) :=
  existsUnique_isWaveSolution (isUnit_helmholtz_witnessSlowness ω) (witnessSources.col k)

/-- Exact vanishing of the multi-frequency classic least-squares objective at `witnessSlowness`. -/
theorem classicLSObj_witnessSlowness_eq_zero :
    classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessSlowness = 0 := by
  rw [classicLSObj_eq_zero_iff]
  intro ω _
  rw [witnessData_def]

/-- **Joint forward-problem satisfiability witness**: at `witnessSlowness` with `witnessFreq`,
`witnessReceiver`, `witnessSources`, and `witnessData`, every Helmholtz operator is invertible,
every source has a unique `IsWaveSolution` whose sampled `dataSampleModel` equals
`(witnessData ω).col k`, and `classicLSObj` vanishes. -/
theorem forward_jointly_satisfiable_witness :
    (∀ ω : Fin 2, IsUnit (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness)) ∧
      (∀ ω k : Fin 2, ∃! u : Fin 2 × Fin 2 → ℝ,
        IsWaveSolution (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness) u
          (witnessSources.col k) ∧
        (witnessData ω).col k = dataSampleModel witnessReceiver u 0) ∧
      classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessSlowness = 0 := by
  refine ⟨isUnit_helmholtz_witnessSlowness, fun ω k ↦ ?_, classicLSObj_witnessSlowness_eq_zero⟩
  have hunit := isUnit_helmholtz_witnessSlowness ω
  let u₀ := ((helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness)⁻¹ *
    witnessSources).col k
  have hsol : IsWaveSolution (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness) u₀
      (witnessSources.col k) :=
    isWaveSolution_inv_mul_col _ witnessSources witnessSlowness hunit k
  have hdata : (witnessData ω).col k = dataSampleModel witnessReceiver u₀ 0 := by
    rw [witnessData_def]
    exact forwardDataMap_col_eq_dataSampleModel_of_isWaveSolution _ witnessReceiver witnessSources
      witnessSlowness hunit hsol
  refine ⟨u₀, ⟨hsol, hdata⟩, fun u ⟨hu, _⟩ ↦ ?_⟩
  exact eq_inv_mul_col_of_isWaveSolution _ witnessSources witnessSlowness hunit hu

/-! #### Resonance failure without damping vs unconditional damped invertibility -/

/-- At resonance frequency `ω = √2` and uniform slowness `1`, the all-ones vector lies in the
kernel of the undamped Helmholtz matrix `helmholtzMatrix laplacian2D2x2 (√2) (fun _ ↦ 1)`. -/
theorem helmholtz_resonance_mulVec_ones :
    helmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (fun _ ↦ 1) *ᵥ (fun _ ↦ 1) = 0 := by
  ext p
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases p <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      helmholtzMatrix_apply, laplacian2D2x2_apply, dirichlet1D2_apply, Pi.zero_apply, hsq] <;>
    norm_num

/-- Undamped resonance failure: `helmholtzMatrix laplacian2D2x2 (√2) (fun _ ↦ 1)` is not
invertible. -/
theorem not_isUnit_helmholtz_resonance :
    ¬ IsUnit (helmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (fun _ ↦ 1)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro hinj
  have heq : helmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (fun _ ↦ 1) *ᵥ (fun _ ↦ 1) =
      helmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (fun _ ↦ 1) *ᵥ 0 := by
    rw [helmholtz_resonance_mulVec_ones, Matrix.mulVec_zero]
  have h10 := congr_fun (hinj heq) (0, 0)
  simp at h10

/-- Determinant vanishing at resonance: `(helmholtzMatrix laplacian2D2x2 (√2) (fun _ ↦ 1)).det = 0`.
-/
theorem det_helmholtz_resonance_eq_zero :
    (helmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (fun _ ↦ 1)).det = 0 := by
  by_contra hdet
  exact not_isUnit_helmholtz_resonance
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))

/-- Damped unconditional invertibility at the exact same resonant frequency `ω = √2` and slowness
`1` (`γ = 1 / 2`). -/
theorem isUnit_dampedHelmholtz_resonance :
    IsUnit (dampedHelmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (1 / 2) (fun _ ↦ 1)) :=
  isUnit_dampedHelmholtzMatrix isSymm_laplacian2D2x2
    (Real.sqrt_ne_zero'.2 (by norm_num)) (by norm_num) _

/-- Nonvanishing complex determinant at resonance with damping `γ = 1 / 2`. -/
theorem det_dampedHelmholtz_resonance_ne_zero :
    (dampedHelmholtzMatrix laplacian2D2x2 (Real.sqrt 2) (1 / 2) (fun _ ↦ 1)).det ≠ 0 :=
  det_dampedHelmholtzMatrix_ne_zero isSymm_laplacian2D2x2
    (Real.sqrt_ne_zero'.2 (by norm_num)) (by norm_num) _

/-! #### Adjoint-state Fréchet sensitivity and Assumption 1 differentiability -/

/-- Exact multi-frequency adjoint-state Fréchet derivative of `classicLSObj` at `witnessSlowness`.
-/
theorem hasFDerivAt_classicLSObj_witnessSlowness :
    HasFDerivAt
      (classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData)
      (dotProductCLM
        (∑ ω : Fin 2,
          adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
            (witnessData ω) witnessSlowness))
      witnessSlowness :=
  hasFDerivAt_classicLSObj_helmholtz Finset.univ laplacian2D2x2 witnessFreq
    (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessSlowness
    fun ω _ ↦ isUnit_helmholtz_witnessSlowness ω

/-- Exact multi-frequency adjoint-state Fréchet derivative of `classicLSObj` at
`witnessInitSlowness`. -/
theorem hasFDerivAt_classicLSObj_witnessInitSlowness :
    HasFDerivAt
      (classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData)
      (dotProductCLM
        (∑ ω : Fin 2,
          adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
            (witnessData ω) witnessInitSlowness))
      witnessInitSlowness :=
  hasFDerivAt_classicLSObj_helmholtz Finset.univ laplacian2D2x2 witnessFreq
    (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessInitSlowness
    fun ω _ ↦ isUnit_helmholtz_witnessInitSlowness ω

/-- At the noise-free true model `witnessSlowness`, `adjointStateGrad` vanishes at every
frequency `ω : Fin 2`. -/
theorem adjointStateGrad_witnessSlowness_eq_zero (ω : Fin 2) :
    adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
      (witnessData ω) witnessSlowness = 0 := by
  ext p
  rw [adjointStateGrad_def, witnessData_def, forwardDataMap_def]
  simp only [Matrix.mul_assoc, sub_self, Matrix.mul_zero, Matrix.transpose_zero,
    Matrix.zero_apply, mul_zero, Pi.zero_apply]

/-- Consequently, the Fréchet derivative of `classicLSObj` at `witnessSlowness` is `0`. -/
theorem hasFDerivAt_classicLSObj_witnessSlowness_zero :
    HasFDerivAt
      (classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData)
      (0 : (Fin 2 × Fin 2 → ℝ) →L[ℝ] ℝ) witnessSlowness := by
  have h := hasFDerivAt_classicLSObj_witnessSlowness
  have h0 : (∑ ω : Fin 2,
      adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
        (witnessData ω) witnessSlowness) = 0 := by
    simp only [adjointStateGrad_witnessSlowness_eq_zero, Finset.sum_const_zero]
  rw [h0] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun dm ↦ ?_)
  simp [dotProductCLM_apply]

open scoped Matrix.Norms.Frobenius in
private lemma differentiableAt_misfit_comp_witnessSlowness
    {φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    (hφ : ∀ ω : Fin 2, ∃ f' : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ,
      HasFDerivAt φ f'
        (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
          witnessReceiver witnessSources witnessSlowness))
    (ω : Fin 2) :
    DifferentiableAt ℝ
      (fun m ↦ φ (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources m))
      witnessSlowness := by
  obtain ⟨f', hf'⟩ := hφ ω
  have hfwd := hasFDerivAt_forwardDataMap
    (hasFDerivAt_helmholtzMatrix laplacian2D2x2 (witnessFreq ω) witnessSlowness)
    (isUnit_helmholtz_witnessSlowness ω) witnessReceiver witnessSources
  exact (hf'.comp witnessSlowness hfwd).differentiableAt

/-- **Assumption 1 differentiability vs $\ell_1$ non-smoothness witness**: at `witnessSlowness`,
the multi-frequency compositions with `lsMisfit`, `huberMisfit 1`, `hybridMisfit 1`, and
`studentMisfit 1` are simultaneously Fréchet differentiable, whereas `l1Misfit` fails
differentiability on `Matrix (Fin 2) (Fin 2) ℝ` at `witnessData ω`. -/
theorem assumption1_misfits_witness :
    DifferentiableAt ℝ
        (fun m ↦ ∑ ω : Fin 2,
          lsMisfit
            (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
              witnessReceiver witnessSources m)
            (witnessData ω))
        witnessSlowness ∧
      DifferentiableAt ℝ
        (fun m ↦ ∑ ω : Fin 2,
          huberMisfit 1
            (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
              witnessReceiver witnessSources m)
            (witnessData ω))
        witnessSlowness ∧
      DifferentiableAt ℝ
        (fun m ↦ ∑ ω : Fin 2,
          hybridMisfit 1
            (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
              witnessReceiver witnessSources m)
            (witnessData ω))
        witnessSlowness ∧
      DifferentiableAt ℝ
        (fun m ↦ ∑ ω : Fin 2,
          studentMisfit 1
            (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
              witnessReceiver witnessSources m)
            (witnessData ω))
        witnessSlowness ∧
      ∀ ω : Fin 2,
        ¬ DifferentiableAt ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ l1Misfit M (witnessData ω))
          (witnessData ω) := by
  refine ⟨?_, ?_, ?_, ?_, fun ω ↦ not_differentiableAt_l1Misfit (witnessData ω)⟩
  · refine DifferentiableAt.fun_sum fun ω _ ↦ ?_
    exact differentiableAt_misfit_comp_witnessSlowness
      (fun _ ↦ ⟨_, hasFDerivAt_lsMisfit _ (witnessData ω)⟩) ω
  · refine DifferentiableAt.fun_sum fun ω _ ↦ ?_
    exact differentiableAt_misfit_comp_witnessSlowness
      (fun _ ↦ ⟨_, hasFDerivAt_huberMisfit zero_lt_one _ (witnessData ω)⟩) ω
  · refine DifferentiableAt.fun_sum fun ω _ ↦ ?_
    exact differentiableAt_misfit_comp_witnessSlowness
      (fun _ ↦ ⟨_, hasFDerivAt_hybridMisfit zero_lt_one _ (witnessData ω)⟩) ω
  · refine DifferentiableAt.fun_sum fun ω _ ↦ ?_
    exact differentiableAt_misfit_comp_witnessSlowness
      (fun _ ↦ ⟨_, hasFDerivAt_studentMisfit zero_lt_one _ (witnessData ω)⟩) ω

end HelmholtzWitness

/-! ### 3. Regularization Bias and PQN–Helmholtz Subproblem Witnesses -/

section RegularizationAndPqnWitness

private lemma inv_mulVec_dotProduct_le_of_helmholtz {ω : ℝ} {m : Fin 2 × Fin 2 → ℝ}
    (hm : ∀ p, ω ^ 2 * m p ≤ 7 / 4) (hu : IsUnit (helmholtzMatrix laplacian2D2x2 ω m))
    (q : Fin 2 × Fin 2 → ℝ) :
    ((helmholtzMatrix laplacian2D2x2 ω m)⁻¹ *ᵥ q) ⬝ᵥ
        ((helmholtzMatrix laplacian2D2x2 ω m)⁻¹ *ᵥ q) ≤
      16 * (q ⬝ᵥ q) := by
  set u := (helmholtzMatrix laplacian2D2x2 ω m)⁻¹ *ᵥ q
  have hsol : helmholtzMatrix laplacian2D2x2 ω m *ᵥ u = q :=
    (isWaveSolution_iff _ _ _).1 (isWaveSolution_inv_mulVec hu q)
  have hcoer_L := two_mul_dotProduct_le_laplacian2D2x2 u
  have hdiag : u ⬝ᵥ (((ω ^ 2) • Matrix.diagonal m) *ᵥ u) ≤ (7 / 4) * (u ⬝ᵥ u) := by
    simp only [dotProduct, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have hp := mul_le_mul_of_nonneg_right (hm p) (mul_self_nonneg (u p))
    linarith
  have hhelm : u ⬝ᵥ (helmholtzMatrix laplacian2D2x2 ω m *ᵥ u) =
      u ⬝ᵥ (((ω ^ 2) • Matrix.diagonal m) *ᵥ u) - u ⬝ᵥ (laplacian2D2x2 *ᵥ u) := by
    rw [helmholtzMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
  have hlower : (1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ -(u ⬝ᵥ q) := by
    rw [← hsol, hhelm]
    linarith
  have hcs_alg : -8 * (u ⬝ᵥ q) ≤ (u ⬝ᵥ u) + 16 * (q ⬝ᵥ q) := by
    have hnn : 0 ≤ ∑ p : Fin 2 × Fin 2, (u p + 4 * q p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ p : Fin 2 × Fin 2, (u p + 4 * q p) ^ 2 =
        (u ⬝ᵥ u) + 8 * (u ⬝ᵥ q) + 16 * (q ⬝ᵥ q) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  linarith

private lemma frobeniusNormSq_forwardDataMap_le {ω : Fin 2} {m : Fin 2 × Fin 2 → ℝ}
    (hm : ∀ p, witnessFreq ω ^ 2 * m p ≤ 7 / 4)
    (hu : IsUnit (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) m)) :
    frobeniusNormSq
      (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources m) ≤ 32 := by
  rw [frobeniusNormSq_real]
  set A := forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
    witnessReceiver witnessSources m
  have hcol (k : Fin 2) : A 0 k ^ 2 + A 1 k ^ 2 ≤ 16 := by
    have hcol_eq : A.col k = witnessReceiver *ᵥ
        (((helmholtzMatrix laplacian2D2x2 (witnessFreq ω) m)⁻¹ * witnessSources).col k) :=
      forwardDataMap_col _ witnessReceiver witnessSources m k
    set u := (helmholtzMatrix laplacian2D2x2 (witnessFreq ω) m)⁻¹ *ᵥ (witnessSources.col k)
    have hcol_u :
        ((helmholtzMatrix laplacian2D2x2 (witnessFreq ω) m)⁻¹ * witnessSources).col k = u := by
      rw [Matrix.col_mul_eq_mulVec_col]
    rw [hcol_u] at hcol_eq
    have hA0 : A 0 k = u (0, 0) := by
      have hc := congr_fun hcol_eq 0
      simpa [A, Matrix.col_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, witnessReceiver_apply] using hc
    have hA1 : A 1 k = u (1, 1) := by
      have hc := congr_fun hcol_eq 1
      simpa [A, Matrix.col_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, witnessReceiver_apply] using hc
    have hsub : u (0, 0) ^ 2 + u (1, 1) ^ 2 ≤ u ⬝ᵥ u := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      linarith [sq_nonneg (u (0, 1)), sq_nonneg (u (1, 0))]
    have hq : witnessSources.col k ⬝ᵥ witnessSources.col k = 1 := by
      fin_cases k <;> simp [dotProduct, Matrix.col_apply, witnessSources_apply]
    have hbound := inv_mulVec_dotProduct_le_of_helmholtz hm hu (witnessSources.col k)
    rw [hq, mul_one] at hbound
    rw [hA0, hA1]
    exact hsub.trans hbound
  calc ∑ i : Fin 2, ∑ k : Fin 2, A i k ^ 2
      = ∑ k : Fin 2, (A 0 k ^ 2 + A 1 k ^ 2) := by
        simp only [Fin.sum_univ_two]
        ring
    _ ≤ ∑ _k : Fin 2, (16 : ℝ) := Finset.sum_le_sum fun k _ ↦ hcol k
    _ = 32 := by norm_num

/-- Explicit coercivity-based upper bound `classicLSObj ... 0 ≤ 256` on the 2D `2 × 2` acoustic
Helmholtz forward problem. -/
theorem classicLSObj_zero_le :
    classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData 0 ≤ 256 := by
  rw [classicLSObj_def]
  have hslice (ω : Fin 2) :
      frobeniusNormSq
          (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
            witnessReceiver witnessSources 0 - witnessData ω) ≤ 128 := by
    set A := forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      witnessReceiver witnessSources 0
    have hA : frobeniusNormSq A ≤ 32 :=
      frobeniusNormSq_forwardDataMap_le (fun _ ↦ by simp; norm_num) (isUnit_helmholtz_zero ω)
    have hD : frobeniusNormSq (witnessData ω) ≤ 32 := by
      rw [witnessData_def]
      refine frobeniusNormSq_forwardDataMap_le (fun p ↦ ?_) (isUnit_helmholtz_witnessSlowness ω)
      fin_cases ω <;> fin_cases p <;> simp <;> norm_num
    rw [frobeniusNormSq_real] at hA hD ⊢
    have hpt : ∑ i : Fin 2, ∑ k : Fin 2, ((A - witnessData ω) i k) ^ 2 ≤
        2 * ∑ i : Fin 2, ∑ k : Fin 2, A i k ^ 2 +
          2 * ∑ i : Fin 2, ∑ k : Fin 2, witnessData ω i k ^ 2 := by
      simp only [Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      linarith [sq_nonneg (A i k + witnessData ω i k)]
    linarith
  calc ∑ ω ∈ (Finset.univ : Finset (Fin 2)),
        frobeniusNormSq
          (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
            witnessReceiver witnessSources 0 - witnessData ω)
      ≤ ∑ _ω ∈ (Finset.univ : Finset (Fin 2)), (128 : ℝ) :=
        Finset.sum_le_sum fun ω _ ↦ hslice ω
    _ = 256 := by norm_num

/-- **Lasso regularization bias witness (`results_ext.tex:4–5`)**: although `witnessSlowness`
achieves zero unregularized least-squares misfit (`classicLSObj = 0`), adding `lassoRegularizer 100`
makes `0` strictly beat `WithLp.toLp 2 witnessSlowness`, so the true test model does not minimize
`generalizedObj`. -/
theorem lasso_regularization_bias_witness :
    let C : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 2 → ℝ)).toLinearMap
    let obj := generalizedObj (Finset.univ : Finset (Fin 2))
      (fun ω A ↦ lsMisfit A (witnessData ω))
      (fun ω m ↦ forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources m)
      C (lassoRegularizer 100)
    let yTrue : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 witnessSlowness
    classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessSlowness = 0 ∧
      obj 0 < obj yTrue ∧ ¬ IsMinOn obj Set.univ yTrue := by
  intro C obj yTrue
  have hls0 : ∀ m : Fin 2 × Fin 2 → ℝ,
      (∑ ω : Fin 2,
        lsMisfit (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
          witnessReceiver witnessSources m) (witnessData ω)) =
      classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData m := fun m ↦ by
    rw [classicLSObj_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [lsMisfit_def, frobeniusNormSq_real]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [lsScalarPenalty_def, Matrix.sub_apply]
  have hobj0 : obj 0 ≤ ((256 : ℝ) : EReal) := by
    change ((∑ ω : Fin 2,
      lsMisfit (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources (C 0)) (witnessData ω) : ℝ) : EReal) +
      lassoRegularizer 100 0 ≤ ((256 : ℝ) : EReal)
    rw [map_zero, hls0 0, lassoRegularizer_apply]
    have hsum0 : ∑ i : Fin 2 × Fin 2, |(0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) i| = 0 := by simp
    rw [hsum0, mul_zero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
    exact classicLSObj_zero_le
  have hobjTrue : obj yTrue = ((475 : ℝ) : EReal) := by
    change ((∑ ω : Fin 2,
      lsMisfit (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources (C yTrue)) (witnessData ω) : ℝ) : EReal) +
      lassoRegularizer 100 yTrue = ((475 : ℝ) : EReal)
    have hCy : C yTrue = witnessSlowness := rfl
    rw [hCy, hls0 witnessSlowness, classicLSObj_witnessSlowness_eq_zero, EReal.coe_zero, zero_add,
      lassoRegularizer_apply]
    have hsum_y : ∑ p : Fin 2 × Fin 2, |yTrue p| = 19 / 4 := sum_abs_witnessSlowness
    rw [hsum_y]
    congr 1
    norm_num
  have hlt : obj 0 < obj yTrue :=
    lt_of_le_of_lt hobj0 (by rw [hobjTrue]; exact EReal.coe_lt_coe_iff.2 (by norm_num))
  refine ⟨classicLSObj_witnessSlowness_eq_zero, hlt, fun hmin ↦ ?_⟩
  have hle := isMinOn_univ_iff.1 hmin 0
  exact absurd hlt (not_lt_of_ge hle)

/-- **$\ell_1$-ball constraint bias witness (`results_ext.tex:4–5`)**: `WithLp.toLp 2
witnessSlowness` has $\ell_1$ norm `19 / 4 > 1`, so it is infeasible (`⊤`) under
`charIndicator (l1BallSet 1)` while `0` is feasible (`< ⊤`). -/
theorem l1Ball_regularization_bias_witness :
    let C : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 2 → ℝ)).toLinearMap
    let obj := generalizedObj (Finset.univ : Finset (Fin 2))
      (fun ω A ↦ lsMisfit A (witnessData ω))
      (fun ω m ↦ forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
        witnessReceiver witnessSources m)
      C (VariationalAnalysis.charIndicator (l1BallSet 1))
    let yTrue : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 witnessSlowness
    yTrue ∉ l1BallSet 1 ∧ (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈ l1BallSet 1 ∧
      obj yTrue = ⊤ ∧ obj 0 < ⊤ ∧ ¬ IsMinOn obj Set.univ yTrue := by
  intro C obj yTrue
  have hnot : yTrue ∉ l1BallSet 1 := by
    rw [mem_l1BallSet_iff]
    change ∑ p : Fin 2 × Fin 2, |witnessSlowness p| ≤ 1 → False
    rw [sum_abs_witnessSlowness]
    norm_num
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈ l1BallSet 1 := by
    rw [mem_l1BallSet_iff]
    simp
  let f : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ := fun y ↦
    ∑ ω : Fin 2, lsMisfit (forwardDataMap (helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      witnessReceiver witnessSources (C y)) (witnessData ω)
  have htop : obj yTrue = ⊤ := by
    change (f yTrue : EReal) + VariationalAnalysis.charIndicator (l1BallSet 1) yTrue = ⊤
    exact coe_add_charIndicator_of_notMem f hnot
  have hlt : obj 0 < ⊤ := by
    change (f 0 : EReal) + VariationalAnalysis.charIndicator (l1BallSet 1) 0 < ⊤
    rw [coe_add_charIndicator_of_mem f h0_mem]
    exact EReal.coe_lt_top _
  refine ⟨hnot, h0_mem, htop, hlt, fun hmin ↦ ?_⟩
  have hle := isMinOn_univ_iff.1 hmin 0
  rw [htop, top_le_iff] at hle
  exact hlt.ne hle

/-- Actual multi-frequency Helmholtz adjoint-state gradient at `witnessInitSlowness` embedded in
`EuclideanSpace ℝ (Fin 2 × Fin 2)`. -/
@[expose]
def witnessInitGrad : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2
    (∑ ω : Fin 2,
      adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
        (witnessData ω) witnessInitSlowness)

/-- Definitional unfolding of `witnessInitGrad`. -/
theorem witnessInitGrad_def :
    witnessInitGrad =
      WithLp.toLp 2
        (∑ ω : Fin 2,
          adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
            (witnessData ω) witnessInitSlowness) := rfl

/-- Coordinate evaluation of `witnessInitGrad`. -/
@[simp, grind =]
theorem witnessInitGrad_apply (p : Fin 2 × Fin 2) :
    witnessInitGrad p =
      ∑ ω : Fin 2,
        adjointStateGrad laplacian2D2x2 (witnessFreq ω) witnessReceiver witnessSources
          (witnessData ω) witnessInitSlowness p := by
  simp [witnessInitGrad_def]

/-- Strongly coercive quadratic Hessian approximation `B = 2 • id` on
`EuclideanSpace ℝ (Fin 2 × Fin 2)`. -/
@[expose]
def witnessPqnHessian :
    EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2))

/-- Definitional unfolding of `witnessPqnHessian`. -/
theorem witnessPqnHessian_def :
    witnessPqnHessian =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2)) := rfl

/-- Application formula for `witnessPqnHessian`. -/
@[simp, grind =]
theorem witnessPqnHessian_apply (v : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    witnessPqnHessian v = (2 : ℝ) • v := rfl

private lemma witnessPqnHessian_symm_psd_coer :
    (∀ u v : EuclideanSpace ℝ (Fin 2 × Fin 2),
      ⟪u, witnessPqnHessian v⟫_ℝ = ⟪witnessPqnHessian u, v⟫_ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2), 0 ≤ ⟪v, witnessPqnHessian v⟫_ℝ) ∧
    (∃ μ : ℝ, 0 < μ ∧ ∀ v : EuclideanSpace ℝ (Fin 2 × Fin 2),
      μ * ‖v‖ ^ 2 ≤ ⟪v, witnessPqnHessian v⟫_ℝ) := by
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_, 2, by norm_num, fun v ↦ ?_⟩
  · simp [witnessPqnHessian_apply, real_inner_smul_left, real_inner_smul_right]
  · simp only [witnessPqnHessian_apply, real_inner_smul_right]
    exact mul_nonneg (by norm_num) real_inner_self_nonneg
  · simp [witnessPqnHessian_apply, real_inner_smul_right]

/-- **PQN–Helmholtz $\ell_1$-ball / SPG witness**: using the exact `witnessInitGrad` from the 2D
`2 × 2` Helmholtz system and `witnessPqnHessian`, the $\ell_1$-ball PQN subproblem (`τ = 2`)
admits a unique global minimizer, and global minimization, constrained minimization, projected
gradient fixed point (`Optimization.projL1Ball 2`), and variational inequality optimality are all
equivalent. -/
theorem pqn_helmholtz_l1Ball_witness :
    let q₀ := classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessInitSlowness
    let Q := convexQuadModel q₀ witnessInitGrad witnessPqnHessian
    let K := l1BallSet (ι := Fin 2 × Fin 2) 2
    (∃! yStar : EuclideanSpace ℝ (Fin 2 × Fin 2),
      IsMinOn (TauCeti.erealCompositeObj Q (VariationalAnalysis.charIndicator K)) Set.univ yStar) ∧
    ∀ (yStar : EuclideanSpace ℝ (Fin 2 × Fin 2)) {γ : ℝ≥0}, 0 < γ →
      List.TFAE [
        IsMinOn (TauCeti.erealCompositeObj Q (VariationalAnalysis.charIndicator K)) Set.univ yStar,
        yStar ∈ K ∧ IsMinOn Q K yStar,
        Optimization.projL1Ball 2 (yStar - (γ : ℝ) • (witnessInitGrad + witnessPqnHessian yStar)) =
          yStar,
        GameTheory.IsVariationalInequalitySol K
          (fun y ↦ witnessInitGrad + witnessPqnHessian y) yStar] := by
  intro q₀ Q K
  have ⟨hB_symm, hB_psd, hB_coer⟩ := witnessPqnHessian_symm_psd_coer
  have hne : K.Nonempty := (l1BallSet_nonempty_iff 2).2 (by norm_num)
  have hcl : IsClosed K := isClosed_l1BallSet 2
  have hconv : Convex ℝ K := convex_l1BallSet 2
  have hR_proper : TauCeti.IsProper (VariationalAnalysis.charIndicator K) :=
    isProper_charIndicator_iff.2 hne
  have hR_lsc : LowerSemicontinuous (VariationalAnalysis.charIndicator K) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hcl
  have hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2 × Fin 2) × ℝ |
      VariationalAnalysis.charIndicator K p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv
  refine ⟨existsUnique_pqnSubproblem_minimizer hB_symm hB_coer hR_proper hR_lsc hR_conv, ?_⟩
  intro yStar γ hγ
  have htfae := pqnSubproblem_charIndicator_optimality_tfae (q₀ := q₀) (g := witnessInitGrad)
    hB_symm hB_psd hne hcl hconv hγ yStar
  have hproj : ∀ z : EuclideanSpace ℝ (Fin 2 × Fin 2),
      GameTheory.hilbertProjection K hne hcl.isComplete hconv z = Optimization.projL1Ball 2 z := by
    intro z
    symm
    rw [GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv]
    exact (Optimization.eq_projL1Ball_iff (by norm_num : (0 : ℝ) ≤ 2)).1 rfl
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := by
    rw [← hproj]
    exact htfae.out 1 3
  tfae_have 1 ↔ 4 := htfae.out 1 4
  tfae_finish

/-- **PQN–Helmholtz Lasso / soft-thresholding witness**: using the exact `witnessInitGrad` from
the 2D `2 × 2` Helmholtz system and `witnessPqnHessian`, the Lasso PQN subproblem (`λ = 1 / 2`)
admits a unique global minimizer, and global minimization, coordinatewise soft-thresholding fixed
point, and subdifferential optimality are all equivalent. -/
theorem pqn_helmholtz_lasso_witness :
    let q₀ := classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessInitSlowness
    let Q := convexQuadModel q₀ witnessInitGrad witnessPqnHessian
    let R := lassoRegularizer (ι := Fin 2 × Fin 2) (1 / 2)
    (∃! yStar : EuclideanSpace ℝ (Fin 2 × Fin 2),
      IsMinOn (TauCeti.erealCompositeObj Q R) Set.univ yStar) ∧
    ∀ (yStar : EuclideanSpace ℝ (Fin 2 × Fin 2)) {γ : ℝ≥0}, 0 < γ →
      List.TFAE [
        IsMinOn (TauCeti.erealCompositeObj Q R) Set.univ yStar,
        yStar = EuclideanSpace.softThreshold ((γ : ℝ) * (1 / 2))
          (yStar - (γ : ℝ) • (witnessInitGrad + witnessPqnHessian yStar)),
        -(witnessInitGrad + witnessPqnHessian yStar) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2))) R yStar] := by
  intro q₀ Q R
  have ⟨hB_symm, hB_psd, hB_coer⟩ := witnessPqnHessian_symm_psd_coer
  refine ⟨existsUnique_pqnSubproblem_minimizer hB_symm hB_coer
      (isProper_lassoRegularizer (1 / 2)) (lowerSemicontinuous_lassoRegularizer (1 / 2))
      (convex_epigraph_lassoRegularizer (by norm_num)), ?_⟩
  intro yStar γ hγ
  exact pqnSubproblem_lasso_optimality_tfae hB_symm hB_psd (by norm_num : (0 : ℝ) ≤ 1 / 2) hγ yStar

/-- **Joint PQN–Helmholtz witness** combining existence, uniqueness, and TFAE optimality
equivalences for both `l1BallSet 2` (SPG/projection) and `lassoRegularizer (1 / 2)`
(soft-thresholding) with the exact 2D `2 × 2` Helmholtz adjoint-state gradient at
`witnessInitSlowness`. -/
theorem pqn_helmholtz_joint_witness :
    let q₀ := classicLSObj Finset.univ (fun ω ↦ helmholtzMatrix laplacian2D2x2 (witnessFreq ω))
      (fun _ ↦ witnessReceiver) (fun _ ↦ witnessSources) witnessData witnessInitSlowness
    let Q := convexQuadModel q₀ witnessInitGrad witnessPqnHessian
    let K := l1BallSet (ι := Fin 2 × Fin 2) 2
    let R := lassoRegularizer (ι := Fin 2 × Fin 2) (1 / 2)
    (∃! yStar : EuclideanSpace ℝ (Fin 2 × Fin 2),
      IsMinOn (TauCeti.erealCompositeObj Q (VariationalAnalysis.charIndicator K)) Set.univ yStar) ∧
    (∃! yStar : EuclideanSpace ℝ (Fin 2 × Fin 2),
      IsMinOn (TauCeti.erealCompositeObj Q R) Set.univ yStar) ∧
    (∀ (yStar : EuclideanSpace ℝ (Fin 2 × Fin 2)) {γ : ℝ≥0}, 0 < γ →
      List.TFAE [
        IsMinOn (TauCeti.erealCompositeObj Q (VariationalAnalysis.charIndicator K)) Set.univ yStar,
        yStar ∈ K ∧ IsMinOn Q K yStar,
        Optimization.projL1Ball 2 (yStar - (γ : ℝ) • (witnessInitGrad + witnessPqnHessian yStar)) =
          yStar,
        GameTheory.IsVariationalInequalitySol K
          (fun y ↦ witnessInitGrad + witnessPqnHessian y) yStar]) ∧
    (∀ (yStar : EuclideanSpace ℝ (Fin 2 × Fin 2)) {γ : ℝ≥0}, 0 < γ →
      List.TFAE [
        IsMinOn (TauCeti.erealCompositeObj Q R) Set.univ yStar,
        yStar = EuclideanSpace.softThreshold ((γ : ℝ) * (1 / 2))
          (yStar - (γ : ℝ) • (witnessInitGrad + witnessPqnHessian yStar)),
        -(witnessInitGrad + witnessPqnHessian yStar) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2))) R yStar]) :=
  ⟨pqn_helmholtz_l1Ball_witness.1, pqn_helmholtz_lasso_witness.1,
    pqn_helmholtz_l1Ball_witness.2, pqn_helmholtz_lasso_witness.2⟩

end RegularizationAndPqnWitness

/-! ### 4. 4-Observation Outlier Resistance Witness (*Robust Penalties* and Figure 1) -/

section OutlierResistance

/-- Four-observation data vector `(0, 0, 0, c)` with three clean observations at `0` and one
outlier `c`. -/
@[expose]
def outlierObs (c : ℝ) (i : Fin 4) : ℝ := if i = 3 then c else 0

/-- Definitional unfolding of `outlierObs`. -/
theorem outlierObs_def (c : ℝ) : outlierObs c = fun i : Fin 4 ↦ if i = 3 then c else 0 := rfl

/-- Pointwise evaluation of `outlierObs`. -/
@[simp, grind =]
theorem outlierObs_apply (c : ℝ) (i : Fin 4) : outlierObs c i = if i = 3 then c else 0 := rfl

/-- Exact global minimizer characterization of least squares on `outlierObs c`: `m = c / 4`. -/
theorem ls_outlier_isMinOn_iff (c m : ℝ) :
    IsMinOn (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs c i)) Set.univ m ↔
      m = c / 4 := by
  have hid (x : ℝ) :
      (∑ i : Fin 4, lsScalarPenalty (x - outlierObs c i)) =
        4 * (x - c / 4) ^ 2 + (3 / 4 : ℝ) * c ^ 2 := by
    simp only [Fin.sum_univ_four, outlierObs_apply, lsScalarPenalty_def]
    norm_num
    ring
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (c / 4)
    rw [hid m, hid (c / 4), sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hle
    have hsq : (m - c / 4) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · rintro rfl x
    rw [hid (c / 4), hid x, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
    linarith [sq_nonneg (x - c / 4)]

/-- At `c = 100`, least squares has a unique global minimizer at `m = 25`. -/
theorem ls_outlier_existsUnique_min_100 :
    ∃! m : ℝ,
      IsMinOn (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs 100 i)) Set.univ m ∧
        m = 25 := by
  refine ⟨25, ⟨(ls_outlier_isMinOn_iff 100 25).2 (by norm_num), rfl⟩, fun m ⟨_, hm⟩ ↦ hm⟩

/-- At `m = 0`, the least-squares derivative on `outlierObs c` is `-2 * c`. -/
theorem ls_outlier_deriv_zero (c : ℝ) :
    deriv (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs c i)) 0 = -2 * c := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs c i))
      (∑ i : Fin 4, 2 * (0 - outlierObs c i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsub : HasDerivAt (fun x : ℝ ↦ x - outlierObs c i) 1 0 := (hasDerivAt_id 0).sub_const _
    exact ((hasDerivAt_lsScalarPenalty (0 - outlierObs c i)).comp (0 : ℝ) hsub).congr_deriv
      (mul_one _)
  rw [hderiv.deriv, Fin.sum_univ_four]
  simp only [outlierObs_apply]
  norm_num

/-- Under Huber (`δ = 1`) and `1 ≤ c`, the outlier influence at `m = 0` is `-1` (bounded magnitude
`1`). -/
theorem huber_outlier_influence_at_zero {c : ℝ} (hc : 1 ≤ c) :
    huberInfluence 1 (0 - outlierObs c 3) = -1 ∧ |huberInfluence 1 (0 - outlierObs c 3)| = 1 := by
  have hval : huberInfluence 1 (0 - outlierObs c 3) = -1 := by
    simp only [outlierObs_apply, ↓reduceIte, zero_sub]
    exact huberInfluence_of_le_neg zero_lt_one (by linarith)
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Under Huber (`δ = 1`) and `1 ≤ c`, the total objective derivative at `m = 0` is `-1`. -/
theorem huber_outlier_deriv_zero {c : ℝ} (hc : 1 ≤ c) :
    deriv (fun x : ℝ ↦ ∑ i : Fin 4, VariationalAnalysis.huberLoss 1 (x - outlierObs c i)) 0 =
      -1 := by
  have hderiv : HasDerivAt
      (fun x : ℝ ↦ ∑ i : Fin 4, VariationalAnalysis.huberLoss 1 (x - outlierObs c i))
      (∑ i : Fin 4, huberInfluence 1 (0 - outlierObs c i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsub : HasDerivAt (fun x : ℝ ↦ x - outlierObs c i) 1 0 := (hasDerivAt_id 0).sub_const _
    have hcomp := ((hasDerivAt_huberLoss zero_lt_one (0 - outlierObs c i)).comp (0 : ℝ)
      hsub).congr_deriv (mul_one _)
    rwa [← huberInfluence_def] at hcomp
  rw [hderiv.deriv, Fin.sum_univ_four]
  simp only [outlierObs_apply, Fin.isValue]
  norm_num
  exact huberInfluence_of_le zero_lt_one hc

private lemma student_outlier_hasDerivAt (m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i))
      (∑ i : Fin 4, studentInfluence 1 (m - outlierObs 100 i)) m := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hsub : HasDerivAt (fun x : ℝ ↦ x - outlierObs 100 i) 1 m := (hasDerivAt_id m).sub_const _
  exact ((hasDerivAt_studentPenalty zero_lt_one (m - outlierObs 100 i)).comp m hsub).congr_deriv
    (mul_one _)

/-- Under Student's $t$ (`ν = 1`, `c = 100`), the total derivative at `m = 0` is `-200 / 10001`
with magnitude `< 1 / 50`. -/
theorem student_outlier_deriv_zero :
    deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) 0 =
      -200 / 10001 ∧
    |deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) 0| < 1 / 50 := by
  have hval : deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) 0 =
      -200 / 10001 := by
    rw [(student_outlier_hasDerivAt 0).deriv, Fin.sum_univ_four]
    simp only [outlierObs_apply, studentInfluence_def]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- Under Student's $t$ (`ν = 1`, `c = 100`), redescending influence guarantees a stationary point
`mStar ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)` near the clean cluster `0`. -/
theorem student_outlier_exists_stationary_near_zero :
    ∃ mStar ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) mStar = 0 := by
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin 4, studentInfluence 1 (x - outlierObs 100 i)
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    simp only [studentInfluence_def]
    refine (continuous_const.mul (continuous_id.sub continuous_const)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun x ↦ ?_
    positivity
  have hg0 : g 0 < 0 := by
    have h0 : g 0 = -200 / 10001 := by
      simp only [g, Fin.sum_univ_four, outlierObs_apply, studentInfluence_def]
      norm_num
    linarith
  have hg_quarter : 0 < g (1 / 4) := by
    have hclean : studentInfluence 1 (1 / 4) = 8 / 17 := by
      rw [studentInfluence_def]
      norm_num
    have hout : -1 ≤ studentInfluence 1 (1 / 4 - 100) := by
      have habs := abs_studentInfluence_le zero_lt_one (1 / 4 - 100)
      rw [Real.sqrt_one, div_one] at habs
      exact (abs_le.1 habs).1
    have hsum : g (1 / 4) = 3 * studentInfluence 1 (1 / 4) + studentInfluence 1 (1 / 4 - 100) := by
      simp only [g, Fin.sum_univ_four, outlierObs_apply]
      norm_num
      ring
    linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g (1 / 4)) := ⟨hg0.le, hg_quarter.le⟩
  obtain ⟨mStar, hm_mem, hm_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hg_cont.continuousOn hmem0
  have hm_ne0 : mStar ≠ 0 := fun h ↦ by
    rw [h] at hm_eq
    linarith
  have hm_ne_q : mStar ≠ 1 / 4 := fun h ↦ by
    rw [h] at hm_eq
    linarith
  have hm_pos : 0 < mStar := lt_of_le_of_ne hm_mem.1 hm_ne0.symm
  have hm_lt : mStar < 1 / 4 := lt_of_le_of_ne hm_mem.2 hm_ne_q
  refine ⟨mStar, ⟨by linarith, hm_lt⟩, ?_⟩
  rw [(student_outlier_hasDerivAt mStar).deriv]
  exact hm_eq

/-- **4-observation outlier resistance summary witness (`c = 100`)**: compares least squares
(minimizer `25`, derivative `-200` at `0`), Huber (`δ = 1`, derivative `-1` at `0`), and
Student's $t$ (`ν = 1`, derivative `-200 / 10001` at `0` and stationary point inside
`(-1 / 4, 1 / 4)`). -/
theorem outlier_resistance_witness :
    (∃! m : ℝ,
      IsMinOn (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs 100 i)) Set.univ m ∧
        m = 25) ∧
    (deriv (fun x : ℝ ↦ ∑ i : Fin 4, lsScalarPenalty (x - outlierObs 100 i)) 0 = -200) ∧
    (deriv (fun x : ℝ ↦ ∑ i : Fin 4, VariationalAnalysis.huberLoss 1 (x - outlierObs 100 i)) 0 =
      -1) ∧
    (deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) 0 = -200 / 10001) ∧
    (∃ mStar ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      deriv (fun x : ℝ ↦ ∑ i : Fin 4, studentPenalty 1 (x - outlierObs 100 i)) mStar = 0) :=
  ⟨ls_outlier_existsUnique_min_100, by rw [ls_outlier_deriv_zero]; norm_num,
    huber_outlier_deriv_zero (by norm_num), student_outlier_deriv_zero.1,
    student_outlier_exists_stationary_near_zero⟩

end OutlierResistance

end Papers.arxiv_1504_04677
