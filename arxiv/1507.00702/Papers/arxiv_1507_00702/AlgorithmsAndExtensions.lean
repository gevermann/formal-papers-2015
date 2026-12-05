module

public import Papers.arxiv_1507_00702.NetworkCalculus
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.SingularKrylov
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Constrained Network Newton Algorithms, Stepsize Selection, and Factored Extensions

Formalization of Sections 4 and 5 of Dimitri P. Bertsekas, *Centralized and Distributed Newton
Methods for Network Optimization and Extensions* (`arXiv:1507.00702v1`):

1. **Penalty & augmented Lagrangian reduction** (Section 4(a) & Section 5(c)):
   `quadraticPenaltyLinearCost`, `augmentedLagrangianLinearCost`, reduction to `linearGainCost`,
   exact gradient and Hessian `∇²R + Eᵀ ∇²D E + Bᵀ (ρ I) B`, and positive definiteness.
2. **Nonnegativity constraints & two-metric projected Newton** (Section 4(b)):
   `activeBoundarySet`, `twoMetricIncidence`, `twoMetricHessian`, `partialDiagHessian`,
   `projNonneg`, `IsNonnegStationary`, `twoMetricNewtonDir`, fixed-point characterization, and
   strict descent at non-stationary points.
3. **Simplex / supply–demand variable elimination** (Section 4(c)):
   `simplexElimEmbed`, demand conservation, `Set.BijOn` simplex bijection, and reduction of
   `networkFlowCost` to `linearGainCost`.
4. **Armijo stepsize reduction & open-domain subset objectives** (Section 4 & Section 5(a)):
   `exists_armijo_step_of_gradient_dot_neg`, `exists_armijo_halving_of_gradient_dot_neg`, and
   `exists_armijo_step_mem_open_of_contDiffOn`.
5. **Multi-term factored Hessians, symmetric tridiagonal blocks & singular PSD dichotomy**
   (Section 5(d) & Section 5): `multiTermFactoredHessian`, `generalizedFactoredHessian`,
   `IsTridiagonal`, `tridiagonalMulVec`, preconditioned CG termination, and singular dichotomy.
6. **Concrete non-vacuity witnesses**: two-metric projected Newton strict descent and
   multi-term factored Hessian PCG termination.

## Source correspondence

Anchored to `Newton_for_Networks.tex` (`arXiv:1507.00702v1`):
- **Section 4(a) & Section 5(c)** (lines 204, 232): `quadraticPenaltyLinearCost`,
  `augmentedLagrangianLinearCost`, `augmentedLagrangianLinearCost_eq_linearGainCost`,
  `gradient_augmentedLagrangianLinearCost_ofLp`, `hessianMatrix_augmentedLagrangianLinearCost`,
  `posDef_hessianMatrix_augmentedLagrangianLinearCost`.
- **Section 4(b)** (line 206): `activeBoundarySet`, `twoMetricIncidence`, `twoMetricHessian`,
  `twoMetricHessian_free_eq`, `twoMetricHessian_diag_mem`, `twoMetricHessian_offDiag_zero`,
  `posDef_twoMetricHessian`, `partialDiagHessian`, `posDef_partialDiagHessian`, `projNonneg`,
  `IsNonnegStationary`, `twoMetricNewtonDir`, `isNonnegStationary_iff_forall_projNonneg_eq`,
  `twoMetricNewtonDir_strict_descent_of_not_stationary`,
  `exists_projNonneg_strict_descent_of_not_stationary`.
- **Section 4(c)** (line 208): `simplexElimEmbed`, `sum_simplexElimEmbed_eq_demand`,
  `simplexElimEmbed_bijOn`, `networkFlowCost_simplexElimEmbed_eq_linearGainCost`.
- **Section 4 & Section 5(a)** (lines 212, 225): `exists_armijo_step_of_gradient_dot_neg`,
  `exists_armijo_halving_of_gradient_dot_neg`, `exists_armijo_step_mem_open_of_contDiffOn`.
- **Section 5(d) & Section 5** (lines 234–243): `multiTermFactoredHessian`,
  `multiTermFactoredHessian_mulVec`, `posDef_multiTermFactoredHessian`,
  `pcgRun_multiTermFactoredHessian_eq`, `pcgRun_multiTermFactoredHessian_diagInit_eq`,
  `IsTridiagonal`, `tridiagonalMulVec`, `tridiagonalMulVec_opCount_le`,
  `IsTridiagonal.mulVec_apply`, `generalizedFactoredHessian`,
  `generalizedFactoredHessian_tridiagonal_mulVec`, `blockDiag_tridiagonal_mulVec_apply`,
  `networkFlowCost_singular_cg_dichotomy`.
-/

public section

namespace Papers.arxiv_1507_00702

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Penalty and Augmented Lagrangian Reduction (Sections 4(a) and 5(c)) -/

section PenaltyAndAugmentedLagrangianDefs
variable {P A M : Type*}

/-- Augmented incidence matrix stacking `arcPathIncidence arcSet` and `B` over `A ⊕ M`. -/
@[expose] noncomputable def augmentedIncidence (arcSet : P → Finset A) (B : Matrix M P ℝ) :
    Matrix (A ⊕ M) P ℝ := Sum.elim (arcPathIncidence arcSet) B
theorem augmentedIncidence_def (arcSet : P → Finset A) (B : Matrix M P ℝ) :
    augmentedIncidence arcSet B = Sum.elim (arcPathIncidence arcSet) B := rfl
@[simp, grind =] theorem augmentedIncidence_inl (arcSet : P → Finset A) (B : Matrix M P ℝ)
    (a : A) (p : P) : augmentedIncidence arcSet B (Sum.inl a) p = arcPathIncidence arcSet a p := rfl
@[simp, grind =] theorem augmentedIncidence_inr (arcSet : P → Finset A) (B : Matrix M P ℝ)
    (i : M) (p : P) : augmentedIncidence arcSet B (Sum.inr i) p = B i p := rfl

/-- Augmented separable arc-and-constraint cost over `A ⊕ M`. -/
@[expose] noncomputable def augmentedArcCost (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ) :
    (A ⊕ M) → ℝ → ℝ :=
  Sum.elim D (fun i z ↦ lam i * (z - b i) + (ρ / 2) * (z - b i) ^ 2)
theorem augmentedArcCost_def (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ) :
    augmentedArcCost D b lam ρ =
      Sum.elim D (fun i z ↦ lam i * (z - b i) + (ρ / 2) * (z - b i) ^ 2) := rfl
@[simp, grind =] theorem augmentedArcCost_inl (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ)
    (a : A) (z : ℝ) : augmentedArcCost D b lam ρ (Sum.inl a) z = D a z := rfl
@[simp] theorem augmentedArcCost_inl_fun (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ) (a : A) :
    augmentedArcCost D b lam ρ (Sum.inl a) = D a := rfl
@[simp, grind =] theorem augmentedArcCost_inr (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ)
    (i : M) (z : ℝ) :
    augmentedArcCost D b lam ρ (Sum.inr i) z = lam i * (z - b i) + (ρ / 2) * (z - b i) ^ 2 := rfl
@[simp] theorem augmentedArcCost_inr_fun (D : A → ℝ → ℝ) (b lam : M → ℝ) (ρ : ℝ) (i : M) :
    augmentedArcCost D b lam ρ (Sum.inr i) =
      fun z ↦ lam i * (z - b i) + (ρ / 2) * (z - b i) ^ 2 := rfl

private lemma augmentedIncidence_mulVec_inl [Fintype P] (arcSet : P → Finset A) (B : Matrix M P ℝ)
    (v : P → ℝ) (a : A) : (augmentedIncidence arcSet B *ᵥ v) (Sum.inl a) = arcFlow arcSet v a := by
  rw [← arcPathIncidence_mulVec]; rfl
private lemma augmentedIncidence_mulVec_inr [Fintype P] (arcSet : P → Finset A) (B : Matrix M P ℝ)
    (v : P → ℝ) (i : M) : (augmentedIncidence arcSet B *ᵥ v) (Sum.inr i) = (B *ᵥ v) i := rfl

end PenaltyAndAugmentedLagrangianDefs

section PenaltyAndAugmentedLagrangian
variable {P A M : Type*} [Fintype P] [Fintype A] [Fintype M]

/-- Quadratic penalty objective for linear side constraints $B x = b$ with penalty $\rho$. -/
@[expose] noncomputable def quadraticPenaltyLinearCost (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b : M → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ P) : ℝ :=
  networkFlowCost arcSet R D x + (ρ / 2) * ∑ i : M, ((B *ᵥ x.ofLp) i - b i) ^ 2
theorem quadraticPenaltyLinearCost_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b : M → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ P) :
    quadraticPenaltyLinearCost arcSet R D B b ρ x =
      networkFlowCost arcSet R D x + (ρ / 2) * ∑ i : M, ((B *ᵥ x.ofLp) i - b i) ^ 2 := rfl

/-- Augmented Lagrangian objective for linear side constraints $B x = b$. -/
@[expose] noncomputable def augmentedLagrangianLinearCost (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b lam : M → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ P) : ℝ :=
  networkFlowCost arcSet R D x + (∑ i : M, lam i * ((B *ᵥ x.ofLp) i - b i)) +
    (ρ / 2) * ∑ i : M, ((B *ᵥ x.ofLp) i - b i) ^ 2
theorem augmentedLagrangianLinearCost_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b lam : M → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ P) :
    augmentedLagrangianLinearCost arcSet R D B b lam ρ x =
      networkFlowCost arcSet R D x + (∑ i : M, lam i * ((B *ᵥ x.ofLp) i - b i)) +
        (ρ / 2) * ∑ i : M, ((B *ᵥ x.ofLp) i - b i) ^ 2 := rfl

/-- `quadraticPenaltyLinearCost` is `augmentedLagrangianLinearCost` at zero multipliers `0`. -/
theorem quadraticPenaltyLinearCost_eq_augmentedLagrangianLinearCost_zero (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b : M → ℝ) (ρ : ℝ) :
    quadraticPenaltyLinearCost arcSet R D B b ρ =
      augmentedLagrangianLinearCost arcSet R D B b 0 ρ := by
  ext x; simp [quadraticPenaltyLinearCost_def, augmentedLagrangianLinearCost_def]

private lemma deriv_augTerm (c₁ c₂ b : ℝ) :
    deriv (fun t : ℝ ↦ c₁ * (t - b) + (c₂ / 2) * (t - b) ^ 2) = fun z : ℝ ↦ c₁ + c₂ * (z - b) :=
  funext fun z ↦
    ((((hasDerivAt_id' z).sub_const b).const_mul c₁ |>.congr_deriv (by ring)).add
      (((((hasDerivAt_id' z).sub_const b).pow 2).const_mul (c₂ / 2)).congr_deriv
        (by push_cast; ring))).deriv
private lemma deriv2_augTerm (c₁ c₂ b z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ c₁ * (t - b) + (c₂ / 2) * (t - b) ^ 2)) z = c₂ := by
  rw [deriv_augTerm]
  exact ((((hasDerivAt_id' z).sub_const b).const_mul c₂).const_add c₁ |>.congr_deriv
    (by ring)).deriv
private lemma contDiff_two_augTerm (c₁ c₂ b : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ c₁ * (t - b) + (c₂ / 2) * (t - b) ^ 2) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))

/-- Exact reduction of `augmentedLagrangianLinearCost` to `linearGainCost` (Section 5(c)). -/
theorem augmentedLagrangianLinearCost_eq_linearGainCost (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (B : Matrix M P ℝ) (b lam : M → ℝ) (ρ : ℝ) :
    augmentedLagrangianLinearCost arcSet R D B b lam ρ =
      linearGainCost (augmentedIncidence arcSet B) R (augmentedArcCost D b lam ρ) := by
  ext x
  simp only [augmentedLagrangianLinearCost_def, networkFlowCost_def, linearGainCost_def,
    Fintype.sum_sum_type, augmentedArcCost_inl, augmentedArcCost_inr,
    augmentedIncidence_mulVec_inl, augmentedIncidence_mulVec_inr, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring

/-- Pointwise gradient formula for `augmentedLagrangianLinearCost`. -/
theorem hasGradientAt_augmentedLagrangianLinearCost {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {B : Matrix M P ℝ} {b lam : M → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) :
    HasGradientAt (augmentedLagrangianLinearCost arcSet R D B b lam ρ)
      (WithLp.toLp 2 ((fun p ↦ deriv (R p) (x.ofLp p)) +
        (arcPathIncidence arcSet)ᵀ *ᵥ (fun a ↦ deriv (D a) (arcFlow arcSet x.ofLp a)) +
        Bᵀ *ᵥ (fun i ↦ lam i + ρ * ((B *ᵥ x.ofLp) i - b i)))) x := by
  rw [augmentedLagrangianLinearCost_eq_linearGainCost]
  have hD_aug : ∀ u : A ⊕ M,
      DifferentiableAt ℝ (augmentedArcCost D b lam ρ u)
        ((augmentedIncidence arcSet B *ᵥ x.ofLp) u) := by
    rintro (a | i)
    · rw [augmentedIncidence_mulVec_inl]; exact hD a
    · exact (contDiff_two_augTerm (lam i) ρ (b i)).differentiable (by norm_num) _
  convert hasGradientAt_linearGainCost (E := augmentedIncidence arcSet B) hR hD_aug using 1
  apply WithLp.ofLp_injective 2; ext p
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, augmentedIncidence_inl, augmentedIncidence_inr,
    augmentedArcCost_inl_fun, augmentedArcCost_inr_fun, deriv_augTerm]
  have harc : ∀ a, ∑ q, arcPathIncidence arcSet a q * x.ofLp q = arcFlow arcSet x.ofLp a :=
    fun a ↦ congr_fun (arcPathIncidence_mulVec arcSet x.ofLp) a
  simp_rw [harc]; ring

/-- Coordinate gradient formula for `augmentedLagrangianLinearCost`. -/
theorem gradient_augmentedLagrangianLinearCost_ofLp {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {B : Matrix M P ℝ} {b lam : M → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) :
    (∇ (augmentedLagrangianLinearCost arcSet R D B b lam ρ) x).ofLp =
      (fun p ↦ deriv (R p) (x.ofLp p)) +
        (arcPathIncidence arcSet)ᵀ *ᵥ (fun a ↦ deriv (D a) (arcFlow arcSet x.ofLp a)) +
        Bᵀ *ᵥ (fun i ↦ lam i + ρ * ((B *ᵥ x.ofLp) i - b i)) := by
  rw [(hasGradientAt_augmentedLagrangianLinearCost hR hD).gradient]

/-- Hessian factorization `∇²R + Eᵀ ∇²D E + Bᵀ (ρ I) B` for `augmentedLagrangianLinearCost`. -/
theorem hessianMatrix_augmentedLagrangianLinearCost [DecidableEq P] [DecidableEq A]
    [DecidableEq M] {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {B : Matrix M P ℝ} {b lam : M → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) :
    hessianMatrix (augmentedLagrangianLinearCost arcSet R D B b lam ρ) x =
      Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
        (arcPathIncidence arcSet)ᵀ *
          Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
          arcPathIncidence arcSet +
        Bᵀ * Matrix.diagonal (fun _ : M ↦ ρ) * B := by
  rw [augmentedLagrangianLinearCost_eq_linearGainCost]
  have hD_aug : ∀ u : A ⊕ M,
      ContDiffAt ℝ 2 (augmentedArcCost D b lam ρ u)
        ((augmentedIncidence arcSet B *ᵥ x.ofLp) u) := by
    rintro (a | i)
    · rw [augmentedIncidence_mulVec_inl]; exact hD a
    · exact (contDiff_two_augTerm (lam i) ρ (b i)).contDiffAt
  rw [hessianMatrix_linearGainCost hR hD_aug, add_assoc]; congr 1; ext j k
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, augmentedIncidence_inl, augmentedIncidence_inr,
    augmentedArcCost_inl_fun, augmentedArcCost_inr_fun, augmentedIncidence_mulVec_inl,
    deriv2_augTerm]

/-- Positive definiteness of `hessianMatrix (augmentedLagrangianLinearCost ...)` for `ρ ≥ 0`. -/
theorem posDef_hessianMatrix_augmentedLagrangianLinearCost [DecidableEq P] {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {B : Matrix M P ℝ} {b lam : M → ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH_pos : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hρ : 0 ≤ ρ) :
    (hessianMatrix (augmentedLagrangianLinearCost arcSet R D B b lam ρ) x).PosDef := by
  classical
  rw [hessianMatrix_augmentedLagrangianLinearCost hR hD, ← hessianMatrix_networkFlowCost hR hD]
  exact hH_pos.add_posSemidef
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hρ).conjTranspose_mul_mul_same B)

end PenaltyAndAugmentedLagrangian

/-! ### 2. Nonnegativity Constraints and Two-Metric Projected Newton Method (Section 4(b)) -/

section TwoMetricProjectedNewton
variable {P A : Type*}

/-- Active boundary index set $I^+(x) = \{p \in P \mid 0 \le x_p \le \varepsilon,\ g_p > 0\}$. -/
@[expose] noncomputable def activeBoundarySet [Fintype P] (x g : P → ℝ) (eps : ℝ) : Finset P := by
  classical exact Finset.univ.filter fun p ↦ 0 ≤ x p ∧ x p ≤ eps ∧ 0 < g p
theorem activeBoundarySet_def [Fintype P] (x g : P → ℝ) (eps : ℝ) :
    activeBoundarySet x g eps =
      (by classical exact Finset.univ.filter fun p ↦ 0 ≤ x p ∧ x p ≤ eps ∧ 0 < g p) := rfl
@[simp, grind =] theorem mem_activeBoundarySet_iff [Fintype P] (x g : P → ℝ) (eps : ℝ) (p : P) :
    p ∈ activeBoundarySet x g eps ↔ 0 ≤ x p ∧ x p ≤ eps ∧ 0 < g p := by
  classical simp [activeBoundarySet_def]

/-- Partially diagonalized incidence matrix zeroing columns in `Iplus`. -/
@[expose] noncomputable def twoMetricIncidence (arcSet : P → Finset A) (Iplus : Finset P) :
    Matrix A P ℝ := by
  classical exact Matrix.of fun a p ↦ if p ∈ Iplus then 0 else if a ∈ arcSet p then 1 else 0
theorem twoMetricIncidence_def (arcSet : P → Finset A) (Iplus : Finset P) :
    twoMetricIncidence arcSet Iplus =
      (by classical exact Matrix.of fun a p ↦
        if p ∈ Iplus then 0 else if a ∈ arcSet p then 1 else 0) :=
  rfl
@[simp, grind =] theorem twoMetricIncidence_apply [DecidableEq P] [DecidableEq A]
    (arcSet : P → Finset A) (Iplus : Finset P) (a : A) (p : P) :
    twoMetricIncidence arcSet Iplus a p =
      if p ∈ Iplus then 0 else if a ∈ arcSet p then 1 else 0 := by
  classical rw [twoMetricIncidence_def, Matrix.of_apply]; split_ifs <;> rfl

/-- Two-metric partially diagonalized Hessian $\nabla^2 R(x) + E_{I^+}^\top \nabla^2 D(f) E_{I^+}$.
-/
@[expose] noncomputable def twoMetricHessian [Fintype P] [Fintype A] [DecidableEq P]
    [DecidableEq A] (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (Iplus : Finset P) : Matrix P P ℝ :=
  Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
    (twoMetricIncidence arcSet Iplus)ᵀ *
      Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
      twoMetricIncidence arcSet Iplus
theorem twoMetricHessian_def [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (Iplus : Finset P) :
    twoMetricHessian arcSet R D x Iplus =
      Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
        (twoMetricIncidence arcSet Iplus)ᵀ *
          Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
          twoMetricIncidence arcSet Iplus := rfl

/-- Agreement of `twoMetricHessian` with `hessianMatrix (networkFlowCost ...)` on `p, q ∉ Iplus`.
-/
theorem twoMetricHessian_free_eq [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    {Iplus : Finset P} {p q : P} (hp : p ∉ Iplus) (hq : q ∉ Iplus) :
    twoMetricHessian arcSet R D x Iplus p q = hessianMatrix (networkFlowCost arcSet R D) x p q := by
  rw [twoMetricHessian_def, hessianMatrix_networkFlowCost hR hD]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    twoMetricIncidence_apply, arcPathIncidence_apply, hp, hq, ↓reduceIte]

/-- Diagonal entry of `twoMetricHessian` on `p ∈ Iplus` equals `R_p''(x_p)`. -/
theorem twoMetricHessian_diag_mem [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) {Iplus : Finset P} {p : P} (hp : p ∈ Iplus) :
    twoMetricHessian arcSet R D x Iplus p p = deriv (deriv (R p)) (x.ofLp p) := by
  simp [twoMetricHessian_def, Matrix.mul_apply, twoMetricIncidence_apply, hp]

/-- Off-diagonal entries of `twoMetricHessian` vanish whenever `p ∈ Iplus` or `q ∈ Iplus`. -/
theorem twoMetricHessian_offDiag_zero [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) {Iplus : Finset P} {p q : P} (hpq : p ≠ q)
    (hmem : p ∈ Iplus ∨ q ∈ Iplus) : twoMetricHessian arcSet R D x Iplus p q = 0 := by
  rw [twoMetricHessian_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, hpq, ↓reduceIte, zero_add, Matrix.mul_apply,
    Matrix.transpose_apply, twoMetricIncidence_apply]
  rcases hmem with hp | hq <;> simp [*]

/-- `twoMetricHessian` is positive definite whenever `R_p''(x_p) > 0` and `D_a''(f_a) ≥ 0`. -/
theorem posDef_twoMetricHessian [Fintype P] [Fintype A] [DecidableEq P] [DecidableEq A]
    (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (Iplus : Finset P)
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) :
    (twoMetricHessian arcSet R D x Iplus).PosDef := by
  rw [twoMetricHessian_def]
  have hdiag : (Matrix.diagonal fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr hD_nn
  exact (Matrix.PosDef.diagonal hR_pos).add_posSemidef
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same (twoMetricIncidence arcSet Iplus))

/-- Partially diagonalized matrix preserving `H p p` on `Iplus` and the free block on `Iplusᶜ`. -/
@[expose] noncomputable def partialDiagHessian [DecidableEq P] (H : Matrix P P ℝ)
    (Iplus : Finset P) : Matrix P P ℝ :=
  Matrix.of fun p q ↦ if p = q then H p p else if p ∈ Iplus ∨ q ∈ Iplus then 0 else H p q
theorem partialDiagHessian_def [DecidableEq P] (H : Matrix P P ℝ) (Iplus : Finset P) :
    partialDiagHessian H Iplus =
      Matrix.of fun p q ↦ if p = q then H p p else if p ∈ Iplus ∨ q ∈ Iplus then 0 else H p q :=
  rfl
@[simp, grind =] theorem partialDiagHessian_apply [DecidableEq P] (H : Matrix P P ℝ)
    (Iplus : Finset P) (p q : P) :
    partialDiagHessian H Iplus p q =
      if p = q then H p p else if p ∈ Iplus ∨ q ∈ Iplus then 0 else H p q := rfl

/-- Partial diagonalization preserves positive definiteness of `H`. -/
theorem posDef_partialDiagHessian [Finite P] [DecidableEq P] {H : Matrix P P ℝ}
    (hH : H.PosDef) (Iplus : Finset P) : (partialDiagHessian H Iplus).PosDef := by
  cases nonempty_fintype P
  have hsymm : (partialDiagHessian H Iplus).IsSymm := by
    ext p q
    have hHq : H p q = H q p :=
      (by simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.isHermitian.eq p) q :
        H q p = H p q).symm
    simp only [Matrix.transpose_apply, partialDiagHessian_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, Ne.symm hpq, ↓reduceIte, or_comm, hHq]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v hv ↦ ?_⟩
  let vFree : P → ℝ := fun p ↦ if p ∈ Iplus then 0 else v p
  have hsplit : star v ⬝ᵥ (partialDiagHessian H Iplus *ᵥ v) =
      (∑ p ∈ Iplus, H p p * v p ^ 2) + star vFree ⬝ᵥ (H *ᵥ vFree) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, partialDiagHessian_apply]
    have hrow : ∀ p : P,
        v p * ∑ q : P, (if p = q then H p p else if p ∈ Iplus ∨ q ∈ Iplus then 0 else H p q) * v q =
          (if p ∈ Iplus then H p p * v p ^ 2 else 0) + vFree p * ∑ q : P, H p q * vFree q := by
      intro p; by_cases hp : p ∈ Iplus
      · simp only [hp, ↓reduceIte, vFree, zero_mul, add_zero]
        rw [Finset.sum_eq_single p]
        · simp; ring
        · intro q _ hqp; simp [Ne.symm hqp]
        · intro hp'; exact False.elim (hp' (Finset.mem_univ p))
      · simp only [hp, ↓reduceIte, zero_add, vFree]; congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hpq : p = q
        · subst hpq; simp [hp]
        · by_cases hq : q ∈ Iplus <;> simp [hpq, hq]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hsplit]
  have hdiag_pos : ∀ p ∈ Iplus, 0 < H p p := fun p _ ↦ by
    have hne : (Pi.single p (1 : ℝ) : P → ℝ) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h p)
    have hpos := hH.dotProduct_mulVec_pos hne
    simpa [star_trivial, Matrix.mulVec, dotProduct, Pi.single_apply] using hpos
  have hsum_nn : 0 ≤ ∑ p ∈ Iplus, H p p * v p ^ 2 :=
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (hdiag_pos p hp).le (sq_nonneg _)
  by_cases hvFree : vFree = 0
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀, v p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hp₀_mem : p₀ ∈ Iplus := by
      by_contra hnot; have h0 := congr_fun hvFree p₀
      simp only [vFree, hnot, ↓reduceIte] at h0; exact hp₀ h0
    have hterm := mul_pos (hdiag_pos p₀ hp₀_mem) (sq_pos_of_ne_zero hp₀)
    have hfree0 : star vFree ⬝ᵥ (H *ᵥ vFree) = 0 := by simp [hvFree]
    have hle_sum := Finset.single_le_sum (f := fun p ↦ H p p * v p ^ 2)
      (fun p hp ↦ mul_nonneg (hdiag_pos p hp).le (sq_nonneg _)) hp₀_mem
    linarith
  · have hfree_pos := hH.dotProduct_mulVec_pos hvFree; linarith

/-- Componentwise Euclidean projection onto $\{x \in \mathbb{R}^P \mid x \ge 0\}$. -/
@[expose] def projNonneg (x : P → ℝ) (p : P) : ℝ := max 0 (x p)
theorem projNonneg_def (x : P → ℝ) (p : P) : projNonneg x p = max 0 (x p) := rfl
@[simp, grind =] theorem projNonneg_apply (x : P → ℝ) (p : P) : projNonneg x p = max 0 (x p) := rfl

/-- First-order KKT stationarity predicate for minimization over $\{x \ge 0\}$. -/
@[expose] def IsNonnegStationary (g x : P → ℝ) : Prop :=
  ∀ p : P, 0 ≤ x p ∧ 0 ≤ g p ∧ x p * g p = 0
theorem isNonnegStationary_def (g x : P → ℝ) :
    IsNonnegStationary g x = (∀ p : P, 0 ≤ x p ∧ 0 ≤ g p ∧ x p * g p = 0) := rfl
@[simp, grind =] theorem isNonnegStationary_iff (g x : P → ℝ) :
    IsNonnegStationary g x ↔ ∀ p : P, 0 ≤ x p ∧ 0 ≤ g p ∧ x p * g p = 0 := Iff.rfl

/-- Two-metric projected Newton direction: $d_p = g_p / D_p$ on $I^+$,
$H_{\mathrm{free}} d_{\mathrm{free}} = g_{\mathrm{free}}$ on $(I^+)^c$. -/
@[expose] noncomputable def twoMetricNewtonDir [Fintype P] [DecidableEq P] (Iplus : Finset P)
    (D_diag : P → ℝ) (H_free : Matrix {p : P // p ∉ Iplus} {p : P // p ∉ Iplus} ℝ)
    (g : P → ℝ) (p : P) : ℝ :=
  if hp : p ∈ Iplus then g p / D_diag p
  else (H_free⁻¹ *ᵥ fun q : {q : P // q ∉ Iplus} ↦ g q.1) ⟨p, hp⟩
theorem twoMetricNewtonDir_def [Fintype P] [DecidableEq P] (Iplus : Finset P)
    (D_diag : P → ℝ) (H_free : Matrix {p : P // p ∉ Iplus} {p : P // p ∉ Iplus} ℝ)
    (g : P → ℝ) (p : P) :
    twoMetricNewtonDir Iplus D_diag H_free g p =
      if hp : p ∈ Iplus then g p / D_diag p
      else (H_free⁻¹ *ᵥ fun q : {q : P // q ∉ Iplus} ↦ g q.1) ⟨p, hp⟩ := rfl
@[simp, grind =] theorem twoMetricNewtonDir_of_mem [Fintype P] [DecidableEq P]
    {Iplus : Finset P} (D_diag : P → ℝ)
    (H_free : Matrix {p : P // p ∉ Iplus} {p : P // p ∉ Iplus} ℝ) (g : P → ℝ) {p : P}
    (hp : p ∈ Iplus) : twoMetricNewtonDir Iplus D_diag H_free g p = g p / D_diag p := by
  simp [twoMetricNewtonDir_def, hp]
@[simp, grind =] theorem twoMetricNewtonDir_of_not_mem [Fintype P] [DecidableEq P]
    {Iplus : Finset P} (D_diag : P → ℝ)
    (H_free : Matrix {p : P // p ∉ Iplus} {p : P // p ∉ Iplus} ℝ) (g : P → ℝ) {p : P}
    (hp : p ∉ Iplus) :
    twoMetricNewtonDir Iplus D_diag H_free g p =
      (H_free⁻¹ *ᵥ fun q : {q : P // q ∉ Iplus} ↦ g q.1) ⟨p, hp⟩ := by
  simp [twoMetricNewtonDir_def, hp]

private lemma mulVec_twoMetricNewtonDir_free [Fintype P] [DecidableEq P] {Iplus : Finset P}
    {D_diag : P → ℝ} {H_free : Matrix {p : P // p ∉ Iplus} {p : P // p ∉ Iplus} ℝ}
    (hH : H_free.PosDef) (g : P → ℝ) :
    H_free *ᵥ (fun q : {q : P // q ∉ Iplus} ↦ twoMetricNewtonDir Iplus D_diag H_free g q.1) =
      fun q : {q : P // q ∉ Iplus} ↦ g q.1 := by
  have heq : (fun q : {q : P // q ∉ Iplus} ↦ twoMetricNewtonDir Iplus D_diag H_free g q.1) =
      H_free⁻¹ *ᵥ fun q : {q : P // q ∉ Iplus} ↦ g q.1 :=
    funext fun q ↦ twoMetricNewtonDir_of_not_mem D_diag H_free g q.2
  rw [heq, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit), Matrix.one_mulVec]

private lemma sub_projNonneg_sub_eq_min (a b : ℝ) : a - max 0 (a - b) = min a b := by
  by_cases hle : a ≤ b
  · rw [max_eq_left (by linarith), min_eq_left hle, sub_zero]
  · have hgt : b < a := not_le.mp hle
    rw [max_eq_right (by linarith), min_eq_right hgt.le]; ring

/-- **Fixed-point characterization of two-metric projected Newton** (Bertsekas [Ber82b, BeG83]).
-/
theorem isNonnegStationary_iff_forall_projNonneg_eq [Fintype P] [DecidableEq P]
    {g x D_diag : P → ℝ} {eps : ℝ} (hx : ∀ p, 0 ≤ x p) (heps : 0 < eps)
    (hD : ∀ p ∈ activeBoundarySet x g eps, 0 < D_diag p)
    {H_free : Matrix {p : P // p ∉ activeBoundarySet x g eps}
      {p : P // p ∉ activeBoundarySet x g eps} ℝ}
    (hH : H_free.PosDef) :
    IsNonnegStationary g x ↔
      ∀ α : ℝ, 0 < α →
        projNonneg (x - α • twoMetricNewtonDir (activeBoundarySet x g eps) D_diag H_free g) =
          x := by
  let d := twoMetricNewtonDir (activeBoundarySet x g eps) D_diag H_free g
  constructor
  · intro hstat α hα
    have hg_free : (fun q : {q : P // q ∉ activeBoundarySet x g eps} ↦ g q.1) = 0 := by
      ext q; rcases hstat q.1 with ⟨hxq, hgq, hcomp⟩
      by_cases hgp : 0 < g q.1
      · have hgt : eps < x q.1 := by
          by_contra hle
          exact q.2 ((mem_activeBoundarySet_iff x g eps q.1).mpr ⟨hxq, not_lt.mp hle, hgp⟩)
        exact (mul_eq_zero.mp hcomp).resolve_left (lt_trans heps hgt).ne'
      · exact le_antisymm (not_lt.mp hgp) hgq
    ext p; simp only [projNonneg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ activeBoundarySet x g eps
    · have hgp : 0 < g p := ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2
      have hxp0 : x p = 0 := (mul_eq_zero.mp (hstat p).2.2).resolve_right hgp.ne'
      have hdp : 0 < d p := by
        simpa only [d, twoMetricNewtonDir_of_mem D_diag H_free g hp] using div_pos hgp (hD p hp)
      have hneg : x p - α * d p ≤ 0 := by dsimp [d] at hdp; nlinarith
      rw [max_eq_left hneg, hxp0]
    · have hdp0 : d p = 0 := by
        simp [d, twoMetricNewtonDir_of_not_mem D_diag H_free g hp, hg_free]
      dsimp [d] at hdp0; rw [hdp0, mul_zero, sub_zero, max_eq_right (hx p)]
  · intro hfix
    have hd_nonneg : ∀ p : P, 0 ≤ d p := fun p ↦ by
      have h1 := congr_fun (hfix 1 zero_lt_one) p
      simp only [projNonneg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h1
      linarith [h1 ▸ le_max_right 0 (x p - d p)]
    have hd_zero_of_pos : ∀ p : P, 0 < x p → d p = 0 := fun p hxp ↦ by
      let α := x p / (d p + 1)
      have hα : 0 < α := div_pos hxp (by linarith [hd_nonneg p])
      have hαd : α * d p < x p := by
        have hlt : x p * d p < x p * (d p + 1) := mul_lt_mul_of_pos_left (by linarith) hxp
        calc α * d p = (x p * d p) / (d p + 1) := by dsimp [α]; ring
          _ < x p := (div_lt_iff₀ (by linarith [hd_nonneg p])).mpr hlt
      have hα_eq := congr_fun (hfix α hα) p
      simp only [projNonneg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hα_eq
      rw [max_eq_right (by dsimp [d] at hαd; linarith)] at hα_eq
      have hmul0 : α * d p = 0 := by dsimp [d] at hα_eq ⊢; linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hα.ne'
    let dFree : {q : P // q ∉ activeBoundarySet x g eps} → ℝ := fun q ↦ d q.1
    have hquad_le : dFree ⬝ᵥ (H_free *ᵥ dFree) ≤ 0 := by
      rw [mulVec_twoMetricNewtonDir_free hH g]
      refine Finset.sum_nonpos fun q _ ↦ ?_
      by_cases hdq : dFree q = 0
      · simp [hdq]
      · have hdq_pos : 0 < dFree q := lt_of_le_of_ne (hd_nonneg q.1) (Ne.symm hdq)
        have hxq0 : x q.1 = 0 := by
          by_contra hxne
          exact hdq (hd_zero_of_pos q.1 (lt_of_le_of_ne (hx q.1) (Ne.symm hxne)))
        have hgq_le : g q.1 ≤ 0 := by
          by_contra hgt; apply q.2
          exact (mem_activeBoundarySet_iff x g eps q.1).mpr ⟨hx q.1, by linarith, not_le.mp hgt⟩
        exact mul_nonpos_of_nonneg_of_nonpos hdq_pos.le hgq_le
    have hdFree0 : dFree = 0 := by
      by_contra hne
      have hpos : 0 < dFree ⬝ᵥ (H_free *ᵥ dFree) := by
        simpa only [star_trivial] using hH.dotProduct_mulVec_pos hne
      linarith
    have hgFree0 : (fun q : {q : P // q ∉ activeBoundarySet x g eps} ↦ g q.1) = 0 := by
      rw [← mulVec_twoMetricNewtonDir_free hH g]
      change H_free *ᵥ dFree = 0; rw [hdFree0, mulVec_zero]
    intro p; refine ⟨hx p, ?_, ?_⟩
    · by_cases hp : p ∈ activeBoundarySet x g eps
      · exact ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2.le
      · have hgp0 : g p = 0 := congr_fun hgFree0 ⟨p, hp⟩; linarith
    · by_cases hp : p ∈ activeBoundarySet x g eps
      · have hgp : 0 < g p := ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2
        have hdp : 0 < d p := by
          simpa only [d, twoMetricNewtonDir_of_mem D_diag H_free g hp] using div_pos hgp (hD p hp)
        have hxp0 : x p = 0 := by
          by_contra hxne
          exact hdp.ne' (hd_zero_of_pos p (lt_of_le_of_ne (hx p) (Ne.symm hxne)))
        simp [hxp0]
      · simp [congr_fun hgFree0 ⟨p, hp⟩]

/-- **Uniform linear strict descent of the two-metric projected Newton step** at any
non-stationary feasible point $x \ge 0$. -/
theorem twoMetricNewtonDir_strict_descent_of_not_stationary [Fintype P] [DecidableEq P]
    {g x D_diag : P → ℝ} {eps : ℝ} (hx : ∀ p, 0 ≤ x p) (heps : 0 < eps)
    (hD : ∀ p ∈ activeBoundarySet x g eps, 0 < D_diag p)
    {H_free : Matrix {p : P // p ∉ activeBoundarySet x g eps}
      {p : P // p ∉ activeBoundarySet x g eps} ℝ}
    (hH : H_free.PosDef) (hnstat : ¬ IsNonnegStationary g x) :
    let d := twoMetricNewtonDir (activeBoundarySet x g eps) D_diag H_free g
    ∃ α₀ > 0, ∃ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      c * α ≤ ∑ p : P, g p * (x p - projNonneg (x - α • d) p) := by
  intro d
  have hd_mem_pos : ∀ p ∈ activeBoundarySet x g eps, 0 < d p := fun p hp ↦ by
    have hgp := ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2
    simpa only [d, twoMetricNewtonDir_of_mem D_diag H_free g hp] using div_pos hgp (hD p hp)
  let dFree : {q : P // q ∉ activeBoundarySet x g eps} → ℝ := fun q ↦ d q.1
  let c : ℝ :=
    (∑ p ∈ activeBoundarySet x g eps, g p * min (x p) (d p)) + dFree ⬝ᵥ (H_free *ᵥ dFree)
  have hc_pos : 0 < c := by
    have hsum_nn : 0 ≤ ∑ p ∈ activeBoundarySet x g eps, g p * min (x p) (d p) :=
      Finset.sum_nonneg fun p hp ↦ mul_nonneg ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2.le
        (le_min (hx p) (hd_mem_pos p hp).le)
    by_cases hdFree0 : dFree = 0
    · have hgFree0 : (fun q : {q : P // q ∉ activeBoundarySet x g eps} ↦ g q.1) = 0 := by
        rw [← mulVec_twoMetricNewtonDir_free hH g]
        change H_free *ᵥ dFree = 0; rw [hdFree0, mulVec_zero]
      obtain ⟨p₀, hp₀_nstat⟩ : ∃ p₀, ¬ (0 ≤ x p₀ ∧ 0 ≤ g p₀ ∧ x p₀ * g p₀ = 0) := by
        simpa [isNonnegStationary_iff] using hnstat
      have hp₀_mem : p₀ ∈ activeBoundarySet x g eps := by
        by_contra hnot; have hgp0 := congr_fun hgFree0 ⟨p₀, hnot⟩
        simp only [Pi.zero_apply] at hgp0
        exact hp₀_nstat ⟨hx p₀, by linarith, by simp [hgp0]⟩
      have hgp₀ := ((mem_activeBoundarySet_iff x g eps p₀).mp hp₀_mem).2.2
      have hxp₀_pos : 0 < x p₀ := by
        by_contra hle
        exact hp₀_nstat ⟨hx p₀, hgp₀.le, by simp [le_antisymm (not_lt.mp hle) (hx p₀)]⟩
      have hterm_pos := mul_pos hgp₀ (lt_min hxp₀_pos (hd_mem_pos p₀ hp₀_mem))
      have hle_sum := Finset.single_le_sum (fun p hp ↦
        mul_nonneg ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2.le
          (le_min (hx p) (hd_mem_pos p hp).le)) hp₀_mem
      have hquad_nn : 0 ≤ dFree ⬝ᵥ (H_free *ᵥ dFree) := by
        simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg dFree
      dsimp [c]; linarith
    · have hquad_pos : 0 < dFree ⬝ᵥ (H_free *ᵥ dFree) := by
        simpa only [star_trivial] using hH.dotProduct_mulVec_pos hdFree0
      dsimp [c]; linarith
  let α₀ : ℝ := min 1 (eps / (1 + ∑ p : P, |d p|))
  have hden_pos : 0 < 1 + ∑ p : P, |d p| := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset P)) fun p _ ↦ abs_nonneg (d p)]
  refine ⟨α₀, lt_min zero_lt_one (div_pos heps hden_pos), c, hc_pos, fun α ⟨hα_pos, hα_le⟩ ↦ ?_⟩
  have hα_le_one : α ≤ 1 := hα_le.trans (min_le_left _ _)
  have hα_bound : ∀ p : P, α * d p ≤ eps := fun p ↦ by
    have habs_le : |d p| ≤ 1 + ∑ q : P, |d q| := by
      linarith [Finset.single_le_sum (fun q _ ↦ abs_nonneg (d q)) (Finset.mem_univ p)]
    calc α * d p ≤ α * |d p| := mul_le_mul_of_nonneg_left (le_abs_self _) hα_pos.le
      _ ≤ (eps / (1 + ∑ q : P, |d q|)) * (1 + ∑ q : P, |d q|) :=
        mul_le_mul (hα_le.trans (min_le_right _ _)) habs_le
          (abs_nonneg _) (div_pos heps hden_pos).le
      _ = eps := div_mul_cancel₀ eps hden_pos.ne'
  have hterm_eq : ∀ p : P, x p - projNonneg (x - α • d) p = min (x p) (α * d p) := fun p ↦
    sub_projNonneg_sub_eq_min (x p) (α * d p)
  have hIplus_bound : α * ∑ p ∈ activeBoundarySet x g eps, g p * min (x p) (d p) ≤
      ∑ p ∈ activeBoundarySet x g eps, g p * (x p - projNonneg (x - α • d) p) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_; rw [hterm_eq p]
    have hgp := ((mem_activeBoundarySet_iff x g eps p).mp hp).2.2
    have hmin_ge : α * min (x p) (d p) ≤ min (x p) (α * d p) :=
      le_min ((mul_le_mul hα_le_one (min_le_left _ _)
        (le_min (hx p) (hd_mem_pos p hp).le) zero_le_one).trans_eq (one_mul _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hα_pos.le)
    calc α * (g p * min (x p) (d p)) = g p * (α * min (x p) (d p)) := by ring
      _ ≤ g p * min (x p) (α * d p) := mul_le_mul_of_nonneg_left hmin_ge hgp.le
  have hfree_bound : α * (dFree ⬝ᵥ (H_free *ᵥ dFree)) ≤
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ activeBoundarySet x g eps),
        g p * (x p - projNonneg (x - α • d) p) := by
    have hquad_eq : dFree ⬝ᵥ (H_free *ᵥ dFree) =
        ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ activeBoundarySet x g eps), g p * d p := by
      rw [mulVec_twoMetricNewtonDir_free hH g, dotProduct]
      calc ∑ q : {q : P // q ∉ activeBoundarySet x g eps}, d q.1 * g q.1
          = ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ activeBoundarySet x g eps), d p * g p :=
            (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans
              ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) (fun p ↦ d p * g p)).symm
        _ = ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ activeBoundarySet x g eps), g p * d p :=
            Finset.sum_congr rfl fun p _ ↦ mul_comm (d p) (g p)
    rw [hquad_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_not := (Finset.mem_filter.mp hp).2; rw [hterm_eq p]
    by_cases hgp : g p ≤ 0
    · calc α * (g p * d p) = g p * (α * d p) := by ring
        _ ≤ g p * min (x p) (α * d p) := mul_le_mul_of_nonpos_left (min_le_right _ _) hgp
    · have hgp_pos := not_le.mp hgp
      have hxp_gt : eps < x p := by
        by_contra hle
        exact hp_not ((mem_activeBoundarySet_iff x g eps p).mpr ⟨hx p, not_lt.mp hle, hgp_pos⟩)
      rw [min_eq_right ((hα_bound p).trans hxp_gt.le)]; ring_nf; exact le_rfl
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : P ↦ p ∈ activeBoundarySet x g eps)
    (fun p : P ↦ g p * (x p - projNonneg (x - α • d) p))).symm
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hpart
  have hsum_ge : α * (∑ p ∈ activeBoundarySet x g eps, g p * min (x p) (d p)) +
      α * (dFree ⬝ᵥ (H_free *ᵥ dFree)) ≤
      ∑ p : P, g p * (x p - projNonneg (x - α • d) p) := by
    linarith [hpart, hIplus_bound, hfree_bound]
  simp only [projNonneg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsum_ge
  dsimp [c]; linarith

/-- **Strict objective decrease of the two-metric projected Newton method** for any `C¹` /
gradient-equipped objective `F` at a non-stationary feasible point `x ≥ 0`. -/
theorem exists_projNonneg_strict_descent_of_not_stationary [Fintype P] [DecidableEq P]
    {F : EuclideanSpace ℝ P → ℝ} {x : EuclideanSpace ℝ P} {g D_diag : P → ℝ} {eps : ℝ}
    (hF : HasGradientAt F (WithLp.toLp 2 g) x) (hx : ∀ p, 0 ≤ x.ofLp p) (heps : 0 < eps)
    (hD : ∀ p ∈ activeBoundarySet x.ofLp g eps, 0 < D_diag p)
    {H_free : Matrix {p : P // p ∉ activeBoundarySet x.ofLp g eps}
      {p : P // p ∉ activeBoundarySet x.ofLp g eps} ℝ}
    (hH : H_free.PosDef) (hnstat : ¬ IsNonnegStationary g x.ofLp) :
    let d := twoMetricNewtonDir (activeBoundarySet x.ofLp g eps) D_diag H_free g
    ∃ α_bar > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α_bar,
      F (WithLp.toLp 2 (projNonneg (x.ofLp - α • d))) < F x := by
  intro d
  obtain ⟨α₀, hα₀, c, hc, hlin⟩ :=
    twoMetricNewtonDir_strict_descent_of_not_stationary hx heps hD hH hnstat
  let L : ℝ := 1 + ∑ p : P, |d p|
  have hL_pos : 0 < L := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset P)) fun p _ ↦ abs_nonneg (d p)]
  let ε : ℝ := c / (2 * L)
  have hε_pos : 0 < ε := div_pos hc (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasGradientAt_iff_hasFDerivAt.mp hF).isLittleO hε_pos)
  refine ⟨min α₀ (δ / (2 * L)), lt_min hα₀ (div_pos hδ_pos (by positivity)),
    fun α ⟨hα_pos, hα_le⟩ ↦ ?_⟩
  let y : EuclideanSpace ℝ P := WithLp.toLp 2 (projNonneg (x.ofLp - α • d))
  have hcoord_bound : ∀ p : P, |y.ofLp p - x.ofLp p| ≤ α * |d p| := fun p ↦ by
    have hdiff : y.ofLp p - x.ofLp p = -min (x.ofLp p) (α * d p) := by
      have hsp := sub_projNonneg_sub_eq_min (x.ofLp p) (α * d p)
      change max 0 (x.ofLp p - α * d p) - x.ofLp p = -min (x.ofLp p) (α * d p); linarith
    rw [hdiff, abs_neg]
    by_cases hdp : 0 ≤ d p
    · rw [abs_of_nonneg hdp, abs_of_nonneg (le_min (hx p) (mul_nonneg hα_pos.le hdp))]
      exact min_le_right _ _
    · have hαd_neg := mul_neg_of_pos_of_neg hα_pos (not_le.mp hdp)
      rw [min_eq_right (hαd_neg.le.trans (hx p)), abs_of_neg hαd_neg, abs_of_neg (not_le.mp hdp)]
      ring_nf; exact le_rfl
  have hnorm_bound : ‖y - x‖ ≤ L * α := by
    rw [EuclideanSpace.norm_eq]
    have hsq_sum : ∑ p : P, ‖(y - x).ofLp p‖ ^ 2 ≤ (L * α) ^ 2 := by
      have hterm : ∀ p : P, ‖(y - x).ofLp p‖ ^ 2 ≤ (α * |d p|) ^ 2 := fun p ↦ by
        rw [Real.norm_eq_abs]
        have h0 : 0 ≤ |(y - x).ofLp p| := abs_nonneg _
        have h1 : 0 ≤ α * |d p| := mul_nonneg hα_pos.le (abs_nonneg (d p))
        have h2 : |(y - x).ofLp p| ≤ α * |d p| := hcoord_bound p
        exact sq_le_sq' (by linarith) h2
      have hsum_nn : 0 ≤ ∑ p : P, |d p| := Finset.sum_nonneg fun p _ ↦ abs_nonneg (d p)
      have hsum_abs : ∑ p : P, |d p| ≤ L := by dsimp [L]; linarith
      calc ∑ p : P, ‖(y - x).ofLp p‖ ^ 2
          ≤ ∑ p : P, (α * |d p|) ^ 2 := Finset.sum_le_sum fun p _ ↦ hterm p
        _ = α ^ 2 * ∑ p : P, |d p| ^ 2 := by simp_rw [mul_pow]; rw [← Finset.mul_sum]
        _ ≤ α ^ 2 * (∑ p : P, |d p|) ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ abs_nonneg (d p)) (sq_nonneg α)
        _ ≤ α ^ 2 * L ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hsum_abs) (sq_nonneg α)
        _ = (L * α) ^ 2 := by ring
    calc Real.sqrt (∑ p : P, ‖(y - x).ofLp p‖ ^ 2)
        ≤ Real.sqrt ((L * α) ^ 2) := Real.sqrt_le_sqrt hsq_sum
      _ = L * α := Real.sqrt_sq (mul_nonneg hL_pos.le hα_pos.le)
  have hdist : dist y x < δ := by
    rw [dist_eq_norm]
    calc ‖y - x‖ ≤ L * α := hnorm_bound
      _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left (hα_le.trans (min_le_right _ _)) hL_pos.le
      _ = δ / 2 := by field_simp [hL_pos.ne']
      _ < δ := half_lt_self hδ_pos
  have hrem := hδ hdist
  rw [Real.norm_eq_abs, abs_le] at hrem
  have hinner : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P) (WithLp.toLp 2 g) (y - x) =
      -(∑ p : P, g p * (x.ofLp p - y.ofLp p)) := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hy_ofLp : ∀ p, y.ofLp p = projNonneg (x.ofLp - α • d) p := fun _ ↦ rfl
  simp_rw [hy_ofLp] at hinner
  have hlin_α := hlin α ⟨hα_pos, hα_le.trans (min_le_left _ _)⟩
  have heps_bound : ε * ‖y - x‖ ≤ (c / 2) * α := by
    calc ε * ‖y - x‖ ≤ (c / (2 * L)) * (L * α) := mul_le_mul_of_nonneg_left hnorm_bound hε_pos.le
      _ = (c / 2) * α := by field_simp [hL_pos.ne']
  have hca : 0 < c * α := mul_pos hc hα_pos
  change F y < F x; linarith [hrem.2, hinner, hlin_α, heps_bound, hca]

end TwoMetricProjectedNewton

/-! ### 3. Simplex / Supply–Demand Variable Elimination (Section 4(c)) -/

section SimplexElimination
variable {W A : Type*} {P_w : W → Type*}

private lemma sum_eq_add_sum_subtype_ne {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (f : α → ℝ) :
    ∑ a : α, f a = f a₀ + ∑ a : {a : α // a ≠ a₀}, f a.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase a₀) (p := fun a ↦ a ≠ a₀)
    (fun _ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) f

/-- Affine variable-elimination embedding recovering basic path flows from non-basic flows. -/
@[expose] def simplexElimEmbed [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)]
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (idx : Σ w : W, P_w w) : ℝ :=
  if hq : idx.2 = p₀ idx.1 then
    r idx.1 - ∑ q : {q : P_w idx.1 // q ≠ p₀ idx.1}, xtilde ⟨idx.1, q⟩
  else xtilde ⟨idx.1, ⟨idx.2, hq⟩⟩
theorem simplexElimEmbed_def [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)]
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (idx : Σ w : W, P_w w) :
    simplexElimEmbed r p₀ xtilde idx =
      if hq : idx.2 = p₀ idx.1 then
        r idx.1 - ∑ q : {q : P_w idx.1 // q ≠ p₀ idx.1}, xtilde ⟨idx.1, q⟩
      else xtilde ⟨idx.1, ⟨idx.2, hq⟩⟩ := rfl
@[simp, grind =] theorem simplexElimEmbed_basic [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)]
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (w : W) :
    simplexElimEmbed r p₀ xtilde ⟨w, p₀ w⟩ =
      r w - ∑ q : {q : P_w w // q ≠ p₀ w}, xtilde ⟨w, q⟩ := by
  simp [simplexElimEmbed_def]
@[simp, grind =] theorem simplexElimEmbed_nonbasic [∀ w, Fintype (P_w w)]
    [∀ w, DecidableEq (P_w w)] (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (w : W) (q : {q : P_w w // q ≠ p₀ w}) :
    simplexElimEmbed r p₀ xtilde ⟨w, q.1⟩ = xtilde ⟨w, q⟩ := by
  simp [simplexElimEmbed_def, q.2]

/-- `simplexElimEmbed r p₀ xtilde` automatically satisfies all demand equations. -/
theorem sum_simplexElimEmbed_eq_demand [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)]
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (w : W) :
    ∑ q : P_w w, simplexElimEmbed r p₀ xtilde ⟨w, q⟩ = r w := by
  rw [sum_eq_add_sum_subtype_ne (p₀ w), simplexElimEmbed_basic]
  simp only [simplexElimEmbed_nonbasic, sub_add_cancel]

/-- Bijection (`Set.BijOn`) between the reduced nonnegativity-slack simplex and full simplex. -/
theorem simplexElimEmbed_bijOn [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)]
    (r : W → ℝ) (p₀ : ∀ w, P_w w) :
    Set.BijOn (simplexElimEmbed r p₀)
      {xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ |
        (∀ idx, 0 ≤ xtilde idx) ∧ ∀ w, ∑ q : {q : P_w w // q ≠ p₀ w}, xtilde ⟨w, q⟩ ≤ r w}
      {x : (Σ w : W, P_w w) → ℝ |
        (∀ idx, 0 ≤ x idx) ∧ ∀ w, ∑ q : P_w w, x ⟨w, q⟩ = r w} := by
  refine ⟨fun xtilde ⟨hnn, hle⟩ ↦ ⟨fun ⟨w, q⟩ ↦ ?_, sum_simplexElimEmbed_eq_demand r p₀ xtilde⟩,
    fun x₁ _ x₂ _ heq ↦ funext fun ⟨w, q⟩ ↦ ?_, fun x ⟨hnn, hdem⟩ ↦ ?_⟩
  · by_cases hq : q = p₀ w
    · subst hq; rw [simplexElimEmbed_basic]; linarith [hle w]
    · simp only [simplexElimEmbed_def, hq, ↓reduceDIte]; exact hnn ⟨w, ⟨q, hq⟩⟩
  · simpa only [simplexElimEmbed_nonbasic] using congr_fun heq ⟨w, q.1⟩
  · refine ⟨fun ⟨w, q⟩ ↦ x ⟨w, q.1⟩,
      ⟨fun ⟨w, q⟩ ↦ hnn ⟨w, q.1⟩, fun w ↦ ?_⟩, funext fun ⟨w, q⟩ ↦ ?_⟩
    · have hsp := hdem w; rw [sum_eq_add_sum_subtype_ne (p₀ w)] at hsp; linarith [hnn ⟨w, p₀ w⟩]
    · by_cases hq : q = p₀ w
      · subst hq; rw [simplexElimEmbed_basic]
        have hsp := hdem w; rw [sum_eq_add_sum_subtype_ne (p₀ w)] at hsp; linarith
      · simp only [simplexElimEmbed_def, hq, ↓reduceDIte]

/-- Reduced arc–path incidence difference matrix after basic-path elimination. -/
@[expose] noncomputable def simplexReducedIncidence
    (arcSet : (Σ w : W, P_w w) → Finset A) (p₀ : ∀ w, P_w w) :
    Matrix A (Σ w : W, {q : P_w w // q ≠ p₀ w}) ℝ := by
  classical exact Matrix.of fun a idx ↦
    (if a ∈ arcSet ⟨idx.1, idx.2.1⟩ then 1 else 0) -
      (if a ∈ arcSet ⟨idx.1, p₀ idx.1⟩ then 1 else 0)
theorem simplexReducedIncidence_def
    (arcSet : (Σ w : W, P_w w) → Finset A) (p₀ : ∀ w, P_w w) :
    simplexReducedIncidence arcSet p₀ = (by classical exact Matrix.of fun a idx ↦
      (if a ∈ arcSet ⟨idx.1, idx.2.1⟩ then 1 else 0) -
        (if a ∈ arcSet ⟨idx.1, p₀ idx.1⟩ then 1 else 0)) := rfl
@[simp, grind =] theorem simplexReducedIncidence_apply [DecidableEq A]
    (arcSet : (Σ w : W, P_w w) → Finset A) (p₀ : ∀ w, P_w w)
    (a : A) (idx : Σ w : W, {q : P_w w // q ≠ p₀ w}) :
    simplexReducedIncidence arcSet p₀ a idx =
      (if a ∈ arcSet ⟨idx.1, idx.2.1⟩ then 1 else 0) -
        (if a ∈ arcSet ⟨idx.1, p₀ idx.1⟩ then 1 else 0) := by
  classical rw [simplexReducedIncidence_def, Matrix.of_apply]; split_ifs <;> rfl

/-- Baseline arc flow induced when all demand $r_w$ is routed on basic paths $p_0(w)$. -/
@[expose] noncomputable def simplexBaseArcFlow [Fintype W] (arcSet : (Σ w : W, P_w w) → Finset A)
    (r : W → ℝ) (p₀ : ∀ w, P_w w) (a : A) : ℝ := by
  classical exact ∑ w : W, if a ∈ arcSet ⟨w, p₀ w⟩ then r w else 0
theorem simplexBaseArcFlow_def [Fintype W] (arcSet : (Σ w : W, P_w w) → Finset A)
    (r : W → ℝ) (p₀ : ∀ w, P_w w) (a : A) :
    simplexBaseArcFlow arcSet r p₀ a =
      (by classical exact ∑ w : W, if a ∈ arcSet ⟨w, p₀ w⟩ then r w else 0) := rfl

/-- Exact arc-flow decomposition under `simplexElimEmbed`. -/
theorem arcFlow_simplexElimEmbed [Fintype W] [∀ w, Fintype (P_w w)]
    [∀ w, DecidableEq (P_w w)] (arcSet : (Σ w : W, P_w w) → Finset A)
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : (Σ w : W, {q : P_w w // q ≠ p₀ w}) → ℝ) (a : A) :
    arcFlow arcSet (simplexElimEmbed r p₀ xtilde) a =
      simplexBaseArcFlow arcSet r p₀ a + (simplexReducedIncidence arcSet p₀ *ᵥ xtilde) a := by
  classical
  rw [arcFlow_eq_sum_ite, Fintype.sum_sigma, simplexBaseArcFlow_def]
  simp only [Matrix.mulVec, dotProduct, simplexReducedIncidence_apply, Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_eq_add_sum_subtype_ne (p₀ w), simplexElimEmbed_basic]
  simp only [simplexElimEmbed_nonbasic]
  have h1 :
      (if a ∈ arcSet ⟨w, p₀ w⟩ then r w - ∑ q : {q : P_w w // q ≠ p₀ w}, xtilde ⟨w, q⟩ else 0) =
      (if a ∈ arcSet ⟨w, p₀ w⟩ then r w else 0) -
        ∑ q : {q : P_w w // q ≠ p₀ w},
          (if a ∈ arcSet ⟨w, p₀ w⟩ then (1 : ℝ) else 0) * xtilde ⟨w, q⟩ := by split_ifs <;> simp
  have h2 : ∀ q : {q : P_w w // q ≠ p₀ w},
      (if a ∈ arcSet ⟨w, q.1⟩ then xtilde ⟨w, q⟩ else 0) =
        (if a ∈ arcSet ⟨w, q.1⟩ then (1 : ℝ) else 0) * xtilde ⟨w, q⟩ := fun _ ↦ by
    split_ifs <;> simp
  simp_rw [h2, sub_mul]; rw [h1, Finset.sum_sub_distrib]; ring

/-- Combined linear coupling matrix over `A ⊕ W` after basic-path elimination. -/
@[expose] noncomputable def simplexReducedCoupling [DecidableEq W]
    (arcSet : (Σ w : W, P_w w) → Finset A) (p₀ : ∀ w, P_w w) :
    Matrix (A ⊕ W) (Σ w : W, {q : P_w w // q ≠ p₀ w}) ℝ :=
  Sum.elim (simplexReducedIncidence arcSet p₀)
    (Matrix.of fun w idx ↦ if w = idx.1 then 1 else 0)

/-- Transformation of `networkFlowCost` under `simplexElimEmbed` into `linearGainCost`. -/
theorem networkFlowCost_simplexElimEmbed_eq_linearGainCost [Fintype W] [Fintype A]
    [∀ w, Fintype (P_w w)] [∀ w, DecidableEq (P_w w)] [DecidableEq W]
    (arcSet : (Σ w : W, P_w w) → Finset A) (R : (Σ w : W, P_w w) → ℝ → ℝ) (D : A → ℝ → ℝ)
    (r : W → ℝ) (p₀ : ∀ w, P_w w)
    (xtilde : EuclideanSpace ℝ (Σ w : W, {q : P_w w // q ≠ p₀ w})) :
    networkFlowCost arcSet R D (WithLp.toLp 2 (simplexElimEmbed r p₀ xtilde.ofLp)) =
      linearGainCost (simplexReducedCoupling arcSet p₀)
        (fun idx ↦ R ⟨idx.1, idx.2.1⟩)
        (Sum.elim (fun a z ↦ D a (simplexBaseArcFlow arcSet r p₀ a + z))
          (fun w z ↦ R ⟨w, p₀ w⟩ (r w - z))) xtilde := by
  simp only [networkFlowCost_def, linearGainCost_def, Fintype.sum_sigma, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hpath : ∑ w : W, ∑ q : P_w w, R ⟨w, q⟩ (simplexElimEmbed r p₀ xtilde.ofLp ⟨w, q⟩) =
      (∑ w : W, ∑ q : {q : P_w w // q ≠ p₀ w}, R ⟨w, q.1⟩ (xtilde.ofLp ⟨w, q⟩)) +
        ∑ w : W, R ⟨w, p₀ w⟩
          (r w - (simplexReducedCoupling arcSet p₀ *ᵥ xtilde.ofLp) (Sum.inr w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sum_eq_add_sum_subtype_ne (p₀ w), simplexElimEmbed_basic, add_comm]
    simp only [simplexElimEmbed_nonbasic]; congr 2
    have hcoupl : ∀ (w' : W) (q : {q : P_w w' // q ≠ p₀ w'}),
        simplexReducedCoupling arcSet p₀ (Sum.inr w) ⟨w', q⟩ =
          if w = w' then 1 else 0 := fun _ _ ↦ rfl
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, hcoupl]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'w; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hw'w]
    · intro hw; exact False.elim (hw (Finset.mem_univ w))
  have harc : ∑ a : A, D a (arcFlow arcSet (simplexElimEmbed r p₀ xtilde.ofLp) a) =
      ∑ a : A, D a (simplexBaseArcFlow arcSet r p₀ a +
        (simplexReducedCoupling arcSet p₀ *ᵥ xtilde.ofLp) (Sum.inl a)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [arcFlow_simplexElimEmbed]; rfl
  rw [hpath, harc, add_comm (∑ a : A, _), ← add_assoc]

end SimplexElimination

/-! ### 4. Stepsize Selection and Open-Domain Subset Objectives (Sections 4 and 5(a)) -/

section StepsizeAndOpenDomain
variable {P : Type*} [Fintype P]

/-- **Armijo sufficient-decrease stepsize existence** (Section 4). -/
theorem exists_armijo_step_of_gradient_dot_neg {F : EuclideanSpace ℝ P → ℝ}
    {x : EuclideanSpace ℝ P} (hF : DifferentiableAt ℝ F x) {d : P → ℝ}
    (hd : (∇ F x).ofLp ⬝ᵥ d < 0) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ α_bar > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α_bar,
      F (WithLp.toLp 2 (x.ofLp + α • d)) ≤ F x + σ * α * ((∇ F x).ofLp ⬝ᵥ d) ∧
      F (WithLp.toLp 2 (x.ofLp + α • d)) < F x := by
  let dv : EuclideanSpace ℝ P := WithLp.toLp 2 d
  let slope : ℝ := (∇ F x).ofLp ⬝ᵥ d
  have hline : HasDerivAt (fun α : ℝ ↦ x + α • dv) dv 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const dv).const_add x
  have hF_fderiv0 :
      HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P) (∇ F x))
        (x + (0 : ℝ) • dv) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt
  have hcomp : HasDerivAt (fun α : ℝ ↦ F (x + α • dv)) slope 0 := by
    have h1 := hF_fderiv0.comp_hasDerivAt (0 : ℝ) hline
    have hval : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P) (∇ F x) dv = slope := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dv, slope, dotProduct]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    simpa only [Function.comp_def, hval] using h1
  let ε : ℝ := (1 - σ) * (-slope)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hcomp.isLittleO (mul_pos (sub_pos.mpr hσ₁) (neg_pos.mpr hd)))
  refine ⟨δ / 2, half_pos hδ_pos, fun α ⟨hα_pos, hα_le⟩ ↦ ?_⟩
  have hrem := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact hα_le.trans_lt (half_lt_self hδ_pos))
  simp only [sub_zero, zero_smul, add_zero, Real.norm_eq_abs, abs_of_pos hα_pos, abs_le] at hrem
  have hpt : WithLp.toLp 2 (x.ofLp + α • d) = x + α • dv := by apply WithLp.ofLp_injective 2; rfl
  rw [hpt]
  have harm : F (x + α • dv) ≤ F x + σ * α * slope := by
    have hup := hrem.2; dsimp [ε] at hup; linarith
  exact ⟨harm, harm.trans_lt (by linarith [mul_neg_of_pos_of_neg (mul_pos hσ₀ hα_pos) hd])⟩

/-- **Successive stepsize halving termination** (Armijo rule $\alpha_m = (1/2)^m s$). -/
theorem exists_armijo_halving_of_gradient_dot_neg {F : EuclideanSpace ℝ P → ℝ}
    {x : EuclideanSpace ℝ P} (hF : DifferentiableAt ℝ F x) {d : P → ℝ}
    (hd : (∇ F x).ofLp ⬝ᵥ d < 0) {σ s : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hs : 0 < s) :
    ∃ m : ℕ,
      let α := (1 / 2 : ℝ) ^ m * s
      F (WithLp.toLp 2 (x.ofLp + α • d)) ≤ F x + σ * α * ((∇ F x).ofLp ⬝ᵥ d) ∧
      F (WithLp.toLp 2 (x.ofLp + α • d)) < F x := by
  obtain ⟨α_bar, hα_bar_pos, harm⟩ := exists_armijo_step_of_gradient_dot_neg hF hd hσ₀ hσ₁
  have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * s) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const s
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually (Iic_mem_nhds hα_bar_pos))
  exact ⟨m, harm ((1 / 2 : ℝ) ^ m * s) ⟨mul_pos (pow_pos (by norm_num) m) hs, hm m le_rfl⟩⟩

/-- **Open-domain subset objective descent** (Section 5(a)). -/
theorem exists_armijo_step_mem_open_of_contDiffOn {F : EuclideanSpace ℝ P → ℝ}
    {U : Set (EuclideanSpace ℝ P)} (hU : IsOpen U) {x : EuclideanSpace ℝ P} (hx : x ∈ U)
    (hF2 : ContDiffOn ℝ 2 F U) {d : P → ℝ} (hd : (∇ F x).ofLp ⬝ᵥ d < 0)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ α_bar > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α_bar,
      WithLp.toLp 2 (x.ofLp + α • d) ∈ U ∧
      F (WithLp.toLp 2 (x.ofLp + α • d)) ≤ F x + σ * α * ((∇ F x).ofLp ⬝ᵥ d) ∧
      F (WithLp.toLp 2 (x.ofLp + α • d)) < F x := by
  obtain ⟨α₁, hα₁, harm⟩ := exists_armijo_step_of_gradient_dot_neg
    ((hF2.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) hd hσ₀ hσ₁
  let dv : EuclideanSpace ℝ P := WithLp.toLp 2 d
  have hcont : Continuous fun α : ℝ ↦ x + α • dv :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • dv ∈ U := by simpa only [zero_smul, add_zero] using hx
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0))
  refine ⟨min α₁ (δ / 2), lt_min hα₁ (half_pos hδ_pos), fun α ⟨hα_pos, hα_le⟩ ↦ ?_⟩
  have hpt : WithLp.toLp 2 (x.ofLp + α • d) = x + α • dv := by apply WithLp.ofLp_injective 2; rfl
  have hmem : WithLp.toLp 2 (x.ofLp + α • d) ∈ U := by
    rw [hpt]; exact hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact (hα_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos))
  obtain ⟨h1, h2⟩ := harm α ⟨hα_pos, hα_le.trans (min_le_left _ _)⟩
  exact ⟨hmem, h1, h2⟩

end StepsizeAndOpenDomain

/-! ### 5. Multi-Term Factored Hessians, Tridiagonal Blocks & Singular Dichotomy -/

section MultiTermFactoredHessianDefs
variable {P : Type*} [DecidableEq P]

/-- Multi-term factored Hessian
$H = \mathrm{diag}(R) + \sum_{i=1}^m E_i^\top \mathrm{diag}(D_i) E_i$. -/
@[expose] def multiTermFactoredHessian (R : P → ℝ) {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) (D : ∀ i, A_idx i → ℝ) : Matrix P P ℝ :=
  Matrix.diagonal R + ∑ i : Fin m, (E i)ᵀ * Matrix.diagonal (D i) * E i
theorem multiTermFactoredHessian_def (R : P → ℝ) {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) (D : ∀ i, A_idx i → ℝ) :
    multiTermFactoredHessian R A_idx E D =
      Matrix.diagonal R + ∑ i : Fin m, (E i)ᵀ * Matrix.diagonal (D i) * E i := rfl

/-- Positive semidefiniteness of `multiTermFactoredHessian` when `R p ≥ 0` and `D i a ≥ 0`. -/
theorem posSemidef_multiTermFactoredHessian [Finite P] {R : P → ℝ} {m : ℕ} {A_idx : Fin m → Type*}
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) {D : ∀ i, A_idx i → ℝ}
    (hR : ∀ p, 0 ≤ R p) (hD : ∀ i a, 0 ≤ D i a) :
    (multiTermFactoredHessian R A_idx E D).PosSemidef := by
  cases nonempty_fintype P
  rw [multiTermFactoredHessian_def]
  have hsum : (∑ i : Fin m, (E i)ᵀ * Matrix.diagonal (D i) * E i).PosSemidef := by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hterm : ((E i)ᵀ * Matrix.diagonal (D i) * E i).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_diagonal_iff.mpr (hD i)).conjTranspose_mul_mul_same (E i)
      exact hterm.add ih
  exact (Matrix.posSemidef_diagonal_iff.mpr hR).add hsum

/-- Positive definiteness of `multiTermFactoredHessian` when `R p > 0` and `D i a ≥ 0`. -/
theorem posDef_multiTermFactoredHessian [Finite P] {R : P → ℝ} {m : ℕ} {A_idx : Fin m → Type*}
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) {D : ∀ i, A_idx i → ℝ}
    (hR : ∀ p, 0 < R p) (hD : ∀ i a, 0 ≤ D i a) :
    (multiTermFactoredHessian R A_idx E D).PosDef := by
  cases nonempty_fintype P
  rw [multiTermFactoredHessian_def]
  have hsum : (∑ i : Fin m, (E i)ᵀ * Matrix.diagonal (D i) * E i).PosSemidef := by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hterm : ((E i)ᵀ * Matrix.diagonal (D i) * E i).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_diagonal_iff.mpr (hD i)).conjTranspose_mul_mul_same (E i)
      exact hterm.add ih
  exact (Matrix.PosDef.diagonal hR).add_posSemidef hsum

end MultiTermFactoredHessianDefs

section MultiTermFactoredHessian
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Matrix-free matrix–vector product formula for `multiTermFactoredHessian`. -/
theorem multiTermFactoredHessian_mulVec (R : P → ℝ) {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) (D : ∀ i, A_idx i → ℝ) (v : P → ℝ) :
    multiTermFactoredHessian R A_idx E D *ᵥ v =
      (fun p ↦ R p * v p) + ∑ i : Fin m, (E i)ᵀ *ᵥ (fun a ↦ D i a * (E i *ᵥ v) a) := by
  rw [multiTermFactoredHessian_def, Matrix.add_mulVec, Matrix.sum_mulVec]
  congr 1
  · ext p; exact Matrix.mulVec_diagonal R v p
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1; ext a; exact Matrix.mulVec_diagonal (D i) (E i *ᵥ v) a

omit [DecidableEq P] in
private lemma rank_add_le_self (A B : Matrix P P ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  change Module.finrank ℝ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + Module.finrank ℝ (LinearMap.range B.mulVecLin)
  omega

omit [DecidableEq P] in
private lemma rank_multiTerm_update_le {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) (D : ∀ i, A_idx i → ℝ) :
    (∑ i : Fin m, (E i)ᵀ * Matrix.diagonal (D i) * E i).rank ≤
      ∑ i : Fin m, Fintype.card (A_idx i) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hterm := ((Matrix.rank_mul_le_left ((E i)ᵀ * Matrix.diagonal (D i)) (E i)).trans
      (Matrix.rank_mul_le_right (E i)ᵀ (Matrix.diagonal (D i)))).trans
      (Matrix.rank_le_card_height (Matrix.diagonal (D i)))
    exact (rank_add_le_self _ _).trans (Nat.add_le_add hterm ih)

private lemma inv_diagonal_pos {R : P → ℝ} (hR : ∀ p, 0 < R p) :
    (Matrix.diagonal R)⁻¹ = Matrix.diagonal (fun p ↦ (R p)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [(hR p).ne']
    · simp [hpq]

/-- **Preconditioned CG termination for `multiTermFactoredHessian`** from $y_0 = 0$. -/
theorem pcgRun_multiTermFactoredHessian_eq {R : P → ℝ} {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) {D : ∀ i, A_idx i → ℝ}
    (hR : ∀ p, 0 < R p) (hD : ∀ i a, 0 ≤ D i a) (g : P → ℝ) {k : ℕ}
    (hk : (∑ i : Fin m, Fintype.card (A_idx i)) + 1 ≤ k) :
    let H : Matrix P P ℝ := multiTermFactoredHessian R A_idx E D
    let S : Matrix P P ℝ := Matrix.diagonal (fun p ↦ (R p)⁻¹)
    (H.pcgRun S g 0 k).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g 0 k).r = 0 := by
  intro H S
  have hS_eq : S = (Matrix.diagonal R)⁻¹ := (inv_diagonal_pos hR).symm
  rw [hS_eq]
  exact Matrix.pcgRun_add_eq_of_rank_add_one_le (Matrix.PosDef.diagonal hR)
    (posDef_multiTermFactoredHessian E hR hD) g 0
    ((Nat.add_le_add_right (rank_multiTerm_update_le A_idx E D) 1).trans hk)

/-- **One-step-faster preconditioned CG termination for `multiTermFactoredHessian`** from
$y_0 = -S g$. -/
theorem pcgRun_multiTermFactoredHessian_diagInit_eq {R : P → ℝ} {m : ℕ} (A_idx : Fin m → Type*)
    [∀ i, Fintype (A_idx i)] [∀ i, DecidableEq (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) P ℝ) {D : ∀ i, A_idx i → ℝ}
    (hR : ∀ p, 0 < R p) (hD : ∀ i a, 0 ≤ D i a) (g : P → ℝ) {k : ℕ}
    (hk : (∑ i : Fin m, Fintype.card (A_idx i)) ≤ k) :
    let H : Matrix P P ℝ := multiTermFactoredHessian R A_idx E D
    let S : Matrix P P ℝ := Matrix.diagonal (fun p ↦ (R p)⁻¹)
    (H.pcgRun S g (-(S *ᵥ g)) k).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g (-(S *ᵥ g)) k).r = 0 := by
  intro H S
  have hS_eq : S = (Matrix.diagonal R)⁻¹ := (inv_diagonal_pos hR).symm
  simp only [hS_eq]
  exact Matrix.pcgRun_add_diagInit_eq_of_rank_le (Matrix.PosDef.diagonal hR)
    (posDef_multiTermFactoredHessian E hR hD) g ((rank_multiTerm_update_le A_idx E D).trans hk)

/-- Tridiagonal matrix predicate $M_{ij} = 0$ for $|i - j| > 1$ (Section 5(d)). -/
@[expose] def IsTridiagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → M i j = 0
theorem isTridiagonal_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsTridiagonal M = (∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → M i j = 0) := rfl
@[simp, grind =] theorem isTridiagonal_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsTridiagonal M ↔ ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → M i j = 0 := Iff.rfl

/-- Sparse three-point tridiagonal matrix–vector product ($O(n)$ total operations). -/
@[expose] def tridiagonalMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (if h : 0 < (i : ℕ) then M i ⟨(i : ℕ) - 1, by omega⟩ * v ⟨(i : ℕ) - 1, by omega⟩ else 0) +
    M i i * v i +
    (if h : (i : ℕ) + 1 < n then M i ⟨(i : ℕ) + 1, h⟩ * v ⟨(i : ℕ) + 1, h⟩ else 0)
theorem tridiagonalMulVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    tridiagonalMulVec M v i =
      (if h : 0 < (i : ℕ) then M i ⟨(i : ℕ) - 1, by omega⟩ * v ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        M i i * v i +
        (if h : (i : ℕ) + 1 < n then M i ⟨(i : ℕ) + 1, h⟩ * v ⟨(i : ℕ) + 1, h⟩ else 0) := rfl

/-- Total scalar multiplication count of `tridiagonalMulVec` on `Fin n` is at most $3 n$. -/
theorem tridiagonalMulVec_opCount_le (n : ℕ) :
    (∑ i : Fin n, ((if 0 < (i : ℕ) then 1 else 0) + 1 + (if (i : ℕ) + 1 < n then 1 else 0))) ≤
      3 * n := by
  calc ∑ i : Fin n, ((if 0 < (i : ℕ) then 1 else 0) + 1 + (if (i : ℕ) + 1 < n then 1 else 0))
      ≤ ∑ _ : Fin n, 3 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = 3 * n := by simp [mul_comm]

/-- Exact equality `(M *ᵥ v) i = tridiagonalMulVec M v i` for any `IsTridiagonal M`. -/
theorem IsTridiagonal.mulVec_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsTridiagonal M)
    (v : Fin n → ℝ) (i : Fin n) : (M *ᵥ v) i = tridiagonalMulVec M v i := by
  rw [Matrix.mulVec, dotProduct, tridiagonalMulVec_def]
  have hzero : ∀ j : Fin n, j ≠ i → (∀ h : 0 < (i : ℕ), j ≠ ⟨(i : ℕ) - 1, by omega⟩) →
      (∀ h : (i : ℕ) + 1 < n, j ≠ ⟨(i : ℕ) + 1, h⟩) → M i j * v j = 0 := by
    intro j hne1 hne0 hne2
    have hgt : 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      have hi := i.isLt; have hj := j.isLt
      have hv1 : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hne1
      have hv0 : 0 < (i : ℕ) → (j : ℕ) ≠ (i : ℕ) - 1 := fun h heq ↦ hne0 h (Fin.ext heq)
      have hv2 : (i : ℕ) + 1 < n → (j : ℕ) ≠ (i : ℕ) + 1 := fun h heq ↦ hne2 h (Fin.ext heq)
      omega
    rw [hM i j hgt, zero_mul]
  let S : Finset (Fin n) :=
    (if h : 0 < (i : ℕ) then {⟨(i : ℕ) - 1, by omega⟩} else ∅) ∪
      {i} ∪ (if h : (i : ℕ) + 1 < n then {⟨(i : ℕ) + 1, h⟩} else ∅)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · dsimp only [S]
    by_cases h0 : 0 < (i : ℕ) <;> by_cases h2 : (i : ℕ) + 1 < n
    · simp only [h0, h2, ↓reduceDIte]
      have hd1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ∉ ({i} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      have hd2 : (⟨(i : ℕ) + 1, h2⟩ : Fin n) ∉
          ({⟨(i : ℕ) - 1, by omega⟩} ∪ {i} : Finset (Fin n)) := by
        simp only [Finset.mem_union, Finset.mem_singleton]
        rintro (h | h) <;> (have hv := congr_arg Fin.val h; dsimp at hv; omega)
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hd2),
        Finset.sum_union (Finset.disjoint_singleton_left.mpr hd1),
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    · simp only [h0, h2, ↓reduceDIte, Finset.union_empty]
      have hd1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ∉ ({i} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      rw [Finset.sum_union (Finset.disjoint_singleton_left.mpr hd1),
        Finset.sum_singleton, Finset.sum_singleton, add_zero]
    · simp only [h0, h2, ↓reduceDIte, Finset.empty_union, zero_add]
      have hd3 : (⟨(i : ℕ) + 1, h2⟩ : Fin n) ∉ ({i} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hd3),
        Finset.sum_singleton, Finset.sum_singleton]
    · simp [h0, h2]
  · intro j _ hjS
    apply hzero j
    · intro heq; apply hjS; simp [S, heq]
    · intro h0 heq; apply hjS; simp [S, h0, heq]
    · intro h2 heq; apply hjS; simp [S, h2, heq]

/-- Generalized multi-term factored Hessian $R + \sum_{i=1}^m E_i^\top D_i E_i$ (Section 5(d)). -/
@[expose] def generalizedFactoredHessian {Q : Type*} (R : Matrix Q Q ℝ) {m : ℕ}
    (A_idx : Fin m → Type*) [∀ i, Fintype (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) Q ℝ) (D : ∀ i, Matrix (A_idx i) (A_idx i) ℝ) : Matrix Q Q ℝ :=
  R + ∑ i : Fin m, (E i)ᵀ * D i * E i
theorem generalizedFactoredHessian_def {Q : Type*} (R : Matrix Q Q ℝ) {m : ℕ}
    (A_idx : Fin m → Type*) [∀ i, Fintype (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) Q ℝ) (D : ∀ i, Matrix (A_idx i) (A_idx i) ℝ) :
    generalizedFactoredHessian R A_idx E D = R + ∑ i : Fin m, (E i)ᵀ * D i * E i := rfl

/-- Symmetry preservation for `generalizedFactoredHessian` when `R` and all `D i` are symmetric.
-/
theorem generalizedFactoredHessian_isSymm {Q : Type*} {R : Matrix Q Q ℝ} {m : ℕ}
    (A_idx : Fin m → Type*) [∀ i, Fintype (A_idx i)]
    (E : ∀ i, Matrix (A_idx i) Q ℝ) {D : ∀ i, Matrix (A_idx i) (A_idx i) ℝ}
    (hR : R.IsSymm) (hD : ∀ i, (D i).IsSymm) :
    (generalizedFactoredHessian R A_idx E D).IsSymm := by
  rw [generalizedFactoredHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sum,
    hR.eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (hD i).eq, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Sparse tridiagonal matrix-free evaluation of `generalizedFactoredHessian`. -/
theorem generalizedFactoredHessian_tridiagonal_mulVec {n₀ : ℕ} {R : Matrix (Fin n₀) (Fin n₀) ℝ}
    {m : ℕ} {n : Fin m → ℕ} (E : ∀ i, Matrix (Fin (n i)) (Fin n₀) ℝ)
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hR : IsTridiagonal R) (hD : ∀ i, IsTridiagonal (D i)) (v : Fin n₀ → ℝ) (p : Fin n₀) :
    (generalizedFactoredHessian R (fun i ↦ Fin (n i)) E D *ᵥ v) p =
      tridiagonalMulVec R v p +
        ∑ i : Fin m, ((E i)ᵀ *ᵥ tridiagonalMulVec (D i) (E i *ᵥ v)) p := by
  rw [generalizedFactoredHessian_def, Matrix.add_mulVec, Matrix.sum_mulVec, Pi.add_apply,
    Finset.sum_apply, hR.mulVec_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hDi : D i *ᵥ (E i *ᵥ v) = tridiagonalMulVec (D i) (E i *ᵥ v) :=
    funext fun a ↦ (hD i).mulVec_apply (E i *ᵥ v) a
  rw [hDi]

/-- Block-diagonal tridiagonal matrix–vector product via `Matrix.blockDiag` in $O(n)$ per block.
-/
theorem blockDiag_tridiagonal_mulVec_apply {n : ℕ} {o : Type*} [Fintype o]
    {M : Matrix (Fin n × o) (Fin n × o) ℝ}
    (hoff : ∀ k l : o, k ≠ l → ∀ a b : Fin n, M (a, k) (b, l) = 0)
    (htri : ∀ k : o, IsTridiagonal (Matrix.blockDiag M k))
    (v : Fin n × o → ℝ) (a : Fin n) (k : o) :
    (M *ᵥ v) (a, k) = tridiagonalMulVec (Matrix.blockDiag M k) (fun b ↦ v (b, k)) a := by
  rw [← (htri k).mulVec_apply (fun b ↦ v (b, k)) a, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.blockDiag_apply]
  · intro l _ hlk; exact Finset.sum_eq_zero fun b _ ↦ by rw [hoff k l hlk.symm a b, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- **Singular PSD Hessian quadratic subproblem dichotomy** for `networkFlowCost` (Section 5). -/
theorem networkFlowCost_singular_cg_dichotomy {A : Type*} [Fintype A]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a))
    (hdet : (hessianMatrix (networkFlowCost arcSet R D) x).det = 0)
    (g : P → ℝ) :
    let H : Matrix P P ℝ := hessianMatrix (networkFlowCost arcSet R D) x
    (g ∈ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card P - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (H.cgRun g 0 k).r = 0 ∧
        IsMinOn (Optimization.qpObj H g) Set.univ (H.cgRun g 0 k).y ∧
        ∀ y : P → ℝ, IsMinOn (Optimization.qpObj H g) Set.univ y →
          y ≠ (H.cgRun g 0 k).y → (H.cgRun g 0 k).y ⬝ᵥ (H.cgRun g 0 k).y < y ⬝ᵥ y) ∨
    (g ∉ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card P - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (H.cgRun g 0 k).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).p) = 0 ∧
        H *ᵥ (H.cgRun g 0 k).p = 0 ∧
        (H.cgRun g 0 k).p ≠ 0 ∧
        ∀ α : ℝ, 0 < α →
          Optimization.qpObj H g ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) <
            Optimization.qpObj H g (H.cgRun g 0 k).y ∧
          g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) < 0) :=
  (posSemidef_hessianMatrix_networkFlowCost hR hD hR_nn hD_nn).singular_cg_dichotomy hdet g

end MultiTermFactoredHessian

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma hasDerivAt_shifted_half_sq (c z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - c) ^ 2) (z - c) z :=
  ((((hasDerivAt_id' z).sub_const c).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by push_cast; ring)
private lemma deriv_shifted_half_sq (c : ℝ) :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - c) ^ 2) = fun z : ℝ ↦ z - c :=
  funext fun z ↦ (hasDerivAt_shifted_half_sq c z).deriv
private lemma deriv2_shifted_half_sq (c z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - c) ^ 2)) z = 1 := by
  rw [deriv_shifted_half_sq]; simpa only [sub_zero] using ((hasDerivAt_id' z).sub_const c).deriv

/-- **Concrete two-metric projected Newton strict descent witness** on a 2-path, 2-arc network.
-/
theorem exists_twoMetricProjectedNewton_descent_witness :
    ∃ (arcSet : Fin 2 → Finset (Fin 2)) (R : Fin 2 → ℝ → ℝ) (D : Fin 2 → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ p, 0 ≤ x.ofLp p) ∧
      let F := networkFlowCost arcSet R D
      let g := (∇ F x).ofLp
      let Iplus := activeBoundarySet x.ofLp g (1 / 2)
      Iplus = {0} ∧
      ¬ IsNonnegStationary g x.ofLp ∧
      (twoMetricHessian arcSet R D x Iplus).PosDef ∧
      ∃ α_bar > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α_bar,
        let d := twoMetricNewtonDir Iplus
          (fun p ↦ twoMetricHessian arcSet R D x Iplus p p)
          ((twoMetricHessian arcSet R D x Iplus).submatrix Subtype.val Subtype.val) g
        F (WithLp.toLp 2 (projNonneg (x.ofLp - α • d))) < F x := by
  let arcSet : Fin 2 → Finset (Fin 2) := fun p ↦ if p = 0 then {0, 1} else {1}
  let R : Fin 2 → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z - 1) ^ 2
  let D : Fin 2 → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * (f - 0) ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1]
  have hR_cd : ∀ p, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a, ContDiff ℝ 2 (D a) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hR_at : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p) := fun p ↦ (hR_cd p).contDiffAt
  have hD_at : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a) := fun a ↦ (hD_cd a).contDiffAt
  have hR_diff : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p) :=
    fun p ↦ (hR_at p).differentiableAt (by norm_num)
  have hD_diff : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a) :=
    fun a ↦ (hD_at a).differentiableAt (by norm_num)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := networkFlowCost arcSet R D
  let g : Fin 2 → ℝ := (gradient F x).ofLp
  have hF_grad : HasGradientAt F (WithLp.toLp 2 g) x := by
    have h1 : WithLp.toLp 2 g = gradient F x := WithLp.toLp_ofLp (p := 2) (gradient F x)
    rw [h1]; exact (hasGradientAt_networkFlowCost hR_diff hD_diff).differentiableAt.hasGradientAt
  have hg_val : g = ![3 / 4, 5 / 4] := by
    ext p; fin_cases p
    · have h0 := gradient_networkFlowCost_apply hR_diff hD_diff (0 : Fin 2)
      simp only [F, g, R, D, x, arcSet, deriv_shifted_half_sq, arcFlow_eq_sum_ite,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        Finset.mem_insert, Finset.mem_singleton, one_ne_zero] at h0 ⊢
      norm_num at h0 ⊢; exact h0
    · have h1 := gradient_networkFlowCost_apply hR_diff hD_diff (1 : Fin 2)
      simp only [F, g, R, D, x, arcSet, deriv_shifted_half_sq, arcFlow_eq_sum_ite,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
        ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      norm_num at h1 ⊢; exact h1
  let Iplus : Finset (Fin 2) := activeBoundarySet x.ofLp g (1 / 2)
  have hIplus : Iplus = {0} := by
    ext p; fin_cases p
    · simp only [Iplus, mem_activeBoundarySet_iff, x, hg_val, Finset.mem_singleton]; norm_num
    · simp only [Iplus, mem_activeBoundarySet_iff, x, hg_val, Finset.mem_singleton]; norm_num
  have hnstat : ¬ IsNonnegStationary g x.ofLp := by
    intro hstat; have h0 := (hstat 0).2.2; simp only [x, hg_val] at h0; norm_num at h0
  have htm_pd : (twoMetricHessian arcSet R D x Iplus).PosDef :=
    posDef_twoMetricHessian arcSet R D x Iplus
      (fun _ ↦ by dsimp [R]; rw [deriv2_shifted_half_sq]; exact zero_lt_one)
      (fun _ ↦ by dsimp [D]; rw [deriv2_shifted_half_sq]; exact zero_le_one)
  have hH_free :
      ((twoMetricHessian arcSet R D x Iplus).submatrix
        (Subtype.val : {p : Fin 2 // p ∉ Iplus} → Fin 2) Subtype.val).PosDef :=
    htm_pd.submatrix Subtype.val_injective
  have hx_nn : ∀ p : Fin 2, 0 ≤ x.ofLp p := fun p ↦ by fin_cases p <;> simp [x]
  have hD_diag : ∀ p ∈ Iplus, 0 < twoMetricHessian arcSet R D x Iplus p p := fun p _ ↦ by
    have hne : (Pi.single p (1 : ℝ) : Fin 2 → ℝ) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h p)
    have hpos := htm_pd.dotProduct_mulVec_pos hne
    fin_cases p <;>
      simpa [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using hpos
  obtain ⟨α_bar, hα_bar, hdesc⟩ := exists_projNonneg_strict_descent_of_not_stationary
    hF_grad hx_nn (by norm_num : (0 : ℝ) < 1 / 2) hD_diag hH_free hnstat
  exact ⟨arcSet, R, D, x, hx_nn, hIplus, hnstat, htm_pd, α_bar, hα_bar, hdesc⟩

/-- **Concrete multi-term factored Hessian PCG termination witness** (`m = 2`). -/
theorem exists_multiTermFactoredHessian_pcg_witness :
    let R : Fin 2 → ℝ := ![1, 2]
    let A_idx : Fin 2 → Type := fun _ ↦ Fin 1
    let E : ∀ i : Fin 2, Matrix (A_idx i) (Fin 2) ℝ :=
      fun i ↦ if i = 0 then Matrix.of ![![1, 1]] else Matrix.of ![![1, 0]]
    let D : ∀ i : Fin 2, A_idx i → ℝ := fun _ _ ↦ 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := multiTermFactoredHessian R A_idx E D
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun p ↦ (R p)⁻¹)
    let g : Fin 2 → ℝ := ![2, 2]
    H.PosDef ∧
    (H.pcgRun S g 0 3).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g 0 3).r = 0 ∧
    (H.pcgRun S g (-(S *ᵥ g)) 2).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g (-(S *ᵥ g)) 2).r = 0 := by
  intro R A_idx E D H S g
  have hR : ∀ p : Fin 2, 0 < R p := fun p ↦ by fin_cases p <;> simp [R]
  have hD : ∀ (i : Fin 2) (a : A_idx i), 0 ≤ D i a := fun _ _ ↦ zero_le_one
  have hpd : H.PosDef := posDef_multiTermFactoredHessian E hR hD
  have hcard : (∑ i : Fin 2, Fintype.card (A_idx i)) = 2 := by simp [A_idx]
  have h0 := pcgRun_multiTermFactoredHessian_eq A_idx E hR hD g (k := 3) (by omega)
  have h1 := pcgRun_multiTermFactoredHessian_diagInit_eq A_idx E hR hD g (k := 2) (by omega)
  exact ⟨hpd, h0.1, h0.2, h1.1, h1.2⟩

end ConcreteWitnesses

end Papers.arxiv_1507_00702
