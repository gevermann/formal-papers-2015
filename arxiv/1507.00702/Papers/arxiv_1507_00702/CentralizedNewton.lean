module

public import Papers.arxiv_1507_00702.NetworkCalculus
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.SingularKrylov

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centralized Conjugate Gradient and Preconditioned CG Newton Step

Formalization of Sections 1 and 2 (and the singular-Hessian discussion of Section 2 footnote †
and Section 5) of Dimitri P. Bertsekas, *Centralized and Distributed Newton Methods for Network
Optimization and Extensions* (`arXiv:1507.00702v1`), verified under standard Lean axioms:

1. **Operation-count complexity bounds**: exact graph-accumulation operation counts
   (`arcAccumOps`, `pathAccumOps`, `hessianVecOps`, `cgStepOps`) and linear upper bounds in the
   total path–arc traversal count $T = \sum_{p \in \mathcal{P}} |A_p|$ realizing $O(T)$, $O(mT)$,
   and $O(PT)$ when every path traverses at least one arc.
2. **Centralized unpreconditioned CG**: quadratic Newton subproblem
   `networkNewtonQuadSubproblem`, Hestenes–Stiefel CG trajectory `centralizedCgRun`, exact 1D
   line-search optimality, finite termination at `IsPureNewtonDirection` in at most $|\mathcal{P}|$
   steps under $H \succ 0$, strict quadratic decrease $C(y_k) < 0$, and sharp directional descent
   $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k < -\tfrac{1}{2} y_k^{\mathsf{T}} H y_k < 0$ for
   all $k \ge 1$ when $g \ne 0$.
3. **Diagonal Hessian preconditioning & arc-count termination**: positive definiteness of both
   `diagHessianPrecond` ($S_{pp} = H_{pp}$) and `invDiagHessianPrecond` ($S_{pp} = H_{pp}^{-1}$),
   bi-orthogonality, strict descent, and finite termination of `centralizedDiagPcgRun`; and for
   `invPathCurvaturePrecond` ($S = (\nabla^2 R(x))^{-1}$) when $R_p'' > 0$ and $D_a'' \ge 0$, exact
   termination in at most $\mathrm{rank}(E^{\mathsf{T}} \nabla^2 D(f) E) + 1 \le |\mathcal{A}| + 1$
   steps from $y_0 = 0$ and $\le |\mathcal{A}|$ steps from $y_0 = -(\nabla^2 R(x))^{-1} g$.
4. **Singular positive semidefinite network Hessian dichotomy**: automatic singularity
   $\det H = 0$ when $R_p'' = 0$ and $|\mathcal{A}| < |\mathcal{P}|$, and specialization of
   `Matrix.PosSemidef.singular_cg_dichotomy` to `centralizedCgRun`.
5. **Compiled-source discrepancy counterexamples & multi-commodity witness**: concrete `Fin 2`
   counterexamples to Eq. (2.7) and to uninverted $S = \nabla^2 R(x)$ at $k = |\mathcal{A}|$,
   together with a 3-vertex `TauCeti.SimplePath` witness for CG and diagonal PCG.

## Main declarations

- **Operation counts**: `arcAccumOps`, `pathAccumOps`, `hessianVecOps`, `cgStepOps`,
  `card_le_totalPathArcTraversal_of_nonempty`, `pathAccumOps_le_two_mul`,
  `hessianVecOps_le_four_mul`, `cgStepOps_le_nine_mul`, `mul_cgStepOps_le`,
  `card_mul_cgStepOps_le`, `card_mul_cgStepOps_le_card_mul_sq`.
- **Centralized CG**: `networkNewtonQuadSubproblem`, `centralizedCgRun`,
  `networkNewtonQuadSubproblem_centralizedCgRun_succ_lt_lineSearch`,
  `existsUnique_isMinOn_networkNewtonQuadSubproblem_lineSearch`,
  `centralizedCgRun_cgAlpha_eq_neg_dotProduct_div`,
  `isPureNewtonDirection_centralizedCgRun_of_r_eq_zero`,
  `centralizedCgRun_eq_pureNewton_of_card_le`,
  `networkNewtonQuadSubproblem_centralizedCgRun_lt_zero`,
  `centralizedCgRun_dotProduct_grad_eq_neg_quad`, `centralizedCgRun_sharp_descent`.
- **Diagonal preconditioning & arc-count bound**: `diagHessianPrecond`, `invDiagHessianPrecond`,
  `centralizedDiagPcgRun`, `posDef_diagHessianPrecond`, `posDef_invDiagHessianPrecond`,
  `centralizedDiagPcgRun_orthog`, `existsUnique_isMinOn_networkNewtonQuadSubproblem_pcg_lineSearch`,
  `networkNewtonQuadSubproblem_centralizedDiagPcgRun_lt_zero`,
  `centralizedDiagPcgRun_sharp_descent`, `centralizedDiagPcgRun_eq_pureNewton_of_card_le`,
  `centralizedDiagPcgRun_diagHessianPrecond_eq_pureNewton_of_card_le`,
  `centralizedDiagPcgRun_invDiagHessianPrecond_eq_pureNewton_of_card_le`,
  `invPathCurvaturePrecond`, `rank_transpose_incidence_mul_diagonal_mul_le`,
  `centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_rank_add_one_le`,
  `centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_card_add_one_le`,
  `pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_rank_le`,
  `pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_card_le`.
- **Singular Hessian dichotomy**: `det_hessianMatrix_networkFlowCost_eq_zero_of_path_zero`,
  `singular_networkFlowCost_cg_dichotomy`,
  `singular_networkFlowCost_cg_dichotomy_of_path_zero`.
- **Errata counterexamples & witness**: `exists_eq_two_seven_erratum_counterexample`,
  `exists_arc_precond_inverse_erratum_counterexample`,
  `exists_fin3_multicommodity_centralized_cg_and_pcg_witness`.

## Source correspondence

Anchored to `Newton_for_Networks.tex` (`arXiv:1507.00702v1`):
- **Section 1, complexity estimates** (lines 115–116) & **Section 2(a)–(b)** (lines 138–152,
  180): `arcAccumOps` through `card_mul_cgStepOps_le_card_mul_sq`.
- **Section 2, Eqs. (2.6)–(2.7)** (lines 155–171): `networkNewtonQuadSubproblem`,
  `centralizedCgRun`, line-search optimality, finite termination, and
  `centralizedCgRun_sharp_descent`.
- **Section 2, unnumbered PCG recurrence & arc-count bound** (lines 172–179): `diagHessianPrecond`,
  `invDiagHessianPrecond`, `centralizedDiagPcgRun`, and `invPathCurvaturePrecond`.
- **Section 2, footnote † (line 157) & Section 5 (line 242)**:
  `det_hessianMatrix_networkFlowCost_eq_zero_of_path_zero` and
  `singular_networkFlowCost_cg_dichotomy`.

## Formalization notes

1. **Eq. (2.7) (line 169)**: the compiled text deduces $g' y_k < -y_k' H y_k < 0$ for all $k > 0$
   from $C(y_k) = g' y_k + \frac{1}{2} y_k' H y_k < 0$, omitting the factor $\frac{1}{2}$. In fact
   $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k < -\frac{1}{2} y_k^{\mathsf{T}} H y_k < 0$ for all
   $k \ge 1$ (`centralizedCgRun_sharp_descent`, refuted by
   `exists_eq_two_seven_erratum_counterexample`).
2. **Diagonal and arc-count preconditioning matrices (lines 172 and 178)**: in the unnumbered PCG
   recurrence (lines 172–175), $S$ multiplies the residual $r_k$ and therefore acts as an
   approximate inverse Hessian ($S \approx H^{-1}$), whereas line 172 writes uninverted
   $S = \mathrm{diag}(H_{pp})$ (repaired alongside it via `invDiagHessianPrecond`) and line 178
   writes uninverted $S = \nabla^2 R(x)$ with an $A$-step bound (which holds for
   $S_{\mathrm{inv}} = (\nabla^2 R(x))^{-1}$ from $y_0 = -(\nabla^2 R(x))^{-1} g$, whereas from
   $y_0 = 0$ the sharp bound is $|\mathcal{A}| + 1$; proved in
   `exists_arc_precond_inverse_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1507_00702

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Graph-Accumulation Operation-Count Complexity Bounds -/

section ComplexityBounds
variable {P A : Type*} [Fintype P]

/-- Exact arithmetic operations to accumulate path quantities onto arcs: $T = \sum_p |A_p|$. -/
def arcAccumOps (arcSet : P → Finset A) : ℕ := totalPathArcTraversal arcSet
theorem arcAccumOps_def (arcSet : P → Finset A) :
    arcAccumOps arcSet = totalPathArcTraversal arcSet := rfl

/-- Exact arithmetic operations to accumulate arc values along all paths: $|\mathcal{P}| + T$. -/
def pathAccumOps (arcSet : P → Finset A) : ℕ := Fintype.card P + totalPathArcTraversal arcSet
theorem pathAccumOps_def (arcSet : P → Finset A) :
    pathAccumOps arcSet = Fintype.card P + totalPathArcTraversal arcSet := rfl

/-- Exact arithmetic operations for a graph-based Hessian–vector product $w = H v$:
$2|\mathcal{P}| + 2T$ (`arcAccumOps` + `pathAccumOps` + $|\mathcal{P}|$ path scalings). -/
def hessianVecOps (arcSet : P → Finset A) : ℕ :=
  2 * Fintype.card P + 2 * totalPathArcTraversal arcSet
theorem hessianVecOps_def (arcSet : P → Finset A) :
    hessianVecOps arcSet = 2 * Fintype.card P + 2 * totalPathArcTraversal arcSet := rfl

/-- Exact arithmetic operations per centralized CG iteration: `hessianVecOps` plus $5|\mathcal{P}|$
vector inner-product and axpy operations. -/
def cgStepOps (arcSet : P → Finset A) : ℕ := hessianVecOps arcSet + 5 * Fintype.card P
theorem cgStepOps_def (arcSet : P → Finset A) :
    cgStepOps arcSet = hessianVecOps arcSet + 5 * Fintype.card P := rfl

/-- When every path traverses at least one arc, $|\mathcal{P}| \le T$. -/
theorem card_le_totalPathArcTraversal_of_nonempty {arcSet : P → Finset A}
    (hne : ∀ p : P, (arcSet p).Nonempty) :
    Fintype.card P ≤ totalPathArcTraversal arcSet := by
  rw [totalPathArcTraversal_def, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p _ ↦ Finset.card_pos.mpr (hne p)

/-- Linear $O(T)$ bound `pathAccumOps arcSet ≤ 2 * T` when every path is nonempty. -/
theorem pathAccumOps_le_two_mul {arcSet : P → Finset A} (hne : ∀ p : P, (arcSet p).Nonempty) :
    pathAccumOps arcSet ≤ 2 * totalPathArcTraversal arcSet := by
  have hP := card_le_totalPathArcTraversal_of_nonempty hne
  rw [pathAccumOps_def]; omega

/-- Linear $O(T)$ bound `hessianVecOps arcSet ≤ 4 * T` when every path is nonempty. -/
theorem hessianVecOps_le_four_mul {arcSet : P → Finset A} (hne : ∀ p : P, (arcSet p).Nonempty) :
    hessianVecOps arcSet ≤ 4 * totalPathArcTraversal arcSet := by
  have hP := card_le_totalPathArcTraversal_of_nonempty hne
  rw [hessianVecOps_def]; omega

/-- Linear $O(T)$ per-iteration CG bound `cgStepOps arcSet ≤ 9 * T`. -/
theorem cgStepOps_le_nine_mul {arcSet : P → Finset A} (hne : ∀ p : P, (arcSet p).Nonempty) :
    cgStepOps arcSet ≤ 9 * totalPathArcTraversal arcSet := by
  have hP := card_le_totalPathArcTraversal_of_nonempty hne
  rw [cgStepOps_def, hessianVecOps_def]; omega

/-- $O(mT)$ complexity bound for $m$ centralized CG iterations. -/
theorem mul_cgStepOps_le (m : ℕ) {arcSet : P → Finset A} (hne : ∀ p : P, (arcSet p).Nonempty) :
    m * cgStepOps arcSet ≤ 9 * m * totalPathArcTraversal arcSet := by
  calc m * cgStepOps arcSet ≤ m * (9 * totalPathArcTraversal arcSet) :=
        Nat.mul_le_mul_left m (cgStepOps_le_nine_mul hne)
    _ = 9 * m * totalPathArcTraversal arcSet := by ring

/-- $O(PT)$ worst-case complexity bound for $|\mathcal{P}|$ centralized CG iterations. -/
theorem card_mul_cgStepOps_le {arcSet : P → Finset A} (hne : ∀ p : P, (arcSet p).Nonempty) :
    Fintype.card P * cgStepOps arcSet ≤ 9 * Fintype.card P * totalPathArcTraversal arcSet :=
  mul_cgStepOps_le (Fintype.card P) hne

/-- Dense worst-case bound $O(P^2 A)$ via $T \le |\mathcal{A}| |\mathcal{P}|$. -/
theorem card_mul_cgStepOps_le_card_mul_sq [Fintype A] {arcSet : P → Finset A}
    (hne : ∀ p : P, (arcSet p).Nonempty) :
    Fintype.card P * cgStepOps arcSet ≤
      9 * Fintype.card P * (Fintype.card A * Fintype.card P) :=
  (card_mul_cgStepOps_le hne).trans
    (Nat.mul_le_mul_left _ (totalPathArcTraversal_le_card_mul arcSet))

end ComplexityBounds

/-! ### 2. Centralized Unpreconditioned Conjugate Gradient for `networkFlowCost` -/

section CentralizedCG
variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P]

/-- Quadratic Newton subproblem $C(y) = g^{\mathsf{T}} y + \tfrac{1}{2} y^{\mathsf{T}} H y$
(Eq. (2.6)) for `networkFlowCost arcSet R D` at `x`. -/
noncomputable def networkNewtonQuadSubproblem (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (y : P → ℝ) : ℝ :=
  Optimization.qpObj (hessianMatrix (networkFlowCost arcSet R D) x)
    (∇ (networkFlowCost arcSet R D) x).ofLp y
theorem networkNewtonQuadSubproblem_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    networkNewtonQuadSubproblem arcSet R D x =
      Optimization.qpObj (hessianMatrix (networkFlowCost arcSet R D) x)
        (∇ (networkFlowCost arcSet R D) x).ofLp := rfl
@[simp, grind =] theorem networkNewtonQuadSubproblem_apply (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (y : P → ℝ) :
    networkNewtonQuadSubproblem arcSet R D x y =
      Optimization.qpObj (hessianMatrix (networkFlowCost arcSet R D) x)
        (∇ (networkFlowCost arcSet R D) x).ofLp y := rfl
theorem networkNewtonQuadSubproblem_zero (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    networkNewtonQuadSubproblem arcSet R D x 0 = 0 := by simp

/-- Centralized unpreconditioned Hestenes–Stiefel CG state sequence `(y_k, r_k, p_k)` initialized
at `y₀ = 0`, `r₀ = g`, `p₀ = -g` (Section 2, unnumbered CG recurrence, lines 160–162). -/
noncomputable def centralizedCgRun (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (k : ℕ) : Matrix.PCGState P :=
  (hessianMatrix (networkFlowCost arcSet R D) x).cgRun
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 k
theorem centralizedCgRun_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    centralizedCgRun arcSet R D x =
      (hessianMatrix (networkFlowCost arcSet R D) x).cgRun
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 := rfl
@[simp, grind =] theorem centralizedCgRun_apply (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (k : ℕ) :
    centralizedCgRun arcSet R D x k =
      (hessianMatrix (networkFlowCost arcSet R D) x).cgRun
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 k := rfl
theorem centralizedCgRun_zero (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    centralizedCgRun arcSet R D x 0 =
      ⟨0, (∇ (networkFlowCost arcSet R D) x).ofLp, -(∇ (networkFlowCost arcSet R D) x).ofLp⟩ := by
  simp [centralizedCgRun_apply, Matrix.cgInit_zero_right]

/-- Strict 1D line-search optimality of $\alpha_k$ along $y_k + \alpha p_k$ for
`centralizedCgRun` whenever $H \succ 0$ and $r_k \ne 0$. -/
theorem networkNewtonQuadSubproblem_centralizedCgRun_succ_lt_lineSearch {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) {k : ℕ}
    (hr : (centralizedCgRun arcSet R D x k).r ≠ 0) {α : ℝ}
    (hα : α ≠ (centralizedCgRun arcSet R D x k).cgAlpha
      (hessianMatrix (networkFlowCost arcSet R D) x)) :
    networkNewtonQuadSubproblem arcSet R D x (centralizedCgRun arcSet R D x (k + 1)).y <
      networkNewtonQuadSubproblem arcSet R D x
        ((centralizedCgRun arcSet R D x k).y + α • (centralizedCgRun arcSet R D x k).p) := by
  simp only [networkNewtonQuadSubproblem_apply, centralizedCgRun_apply] at hr hα ⊢
  rw [← Matrix.PCGState.alpha_one] at hα
  simp only [← Matrix.pcgRun_one] at hr hα ⊢
  exact Matrix.qpObj_pcgRun_succ_lt_lineSearch hH Matrix.PosDef.one hr hα

/-- Unique global 1D line-search minimization of $\alpha \mapsto C(y_k + \alpha p_k)$ at
$\alpha_k$ for `centralizedCgRun`. -/
theorem existsUnique_isMinOn_networkNewtonQuadSubproblem_lineSearch {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) {k : ℕ}
    (hr : (centralizedCgRun arcSet R D x k).r ≠ 0) :
    ∃! α : ℝ, IsMinOn (fun t : ℝ ↦ networkNewtonQuadSubproblem arcSet R D x
      ((centralizedCgRun arcSet R D x k).y + t • (centralizedCgRun arcSet R D x k).p))
      Set.univ α := by
  simp only [networkNewtonQuadSubproblem_apply, centralizedCgRun_apply] at hr ⊢
  rw [← Matrix.pcgRun_one] at hr ⊢
  rcases Matrix.existsUnique_isMinOn_qpObj_pcgRun_lineSearch hH Matrix.PosDef.one hr with
    ⟨hmin, huniq⟩
  exact ⟨_, hmin, huniq⟩

/-- Equivalent CG step-size formula $\alpha_k = -(p_k^{\mathsf{T}} r_k) / (p_k^{\mathsf{T}} H p_k)$.
-/
theorem centralizedCgRun_cgAlpha_eq_neg_dotProduct_div {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (k : ℕ) :
    (centralizedCgRun arcSet R D x k).cgAlpha (hessianMatrix (networkFlowCost arcSet R D) x) =
      -((centralizedCgRun arcSet R D x k).p ⬝ᵥ (centralizedCgRun arcSet R D x k).r) /
        ((centralizedCgRun arcSet R D x k).p ⬝ᵥ
          (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ
            (centralizedCgRun arcSet R D x k).p)) := by
  simp only [centralizedCgRun_apply]
  rw [← Matrix.pcgRun_one, ← Matrix.PCGState.alpha_one]
  exact Matrix.pcgRun_alpha_eq_neg_dotProduct_div hH Matrix.PosDef.one _ 0 k

/-- Any step of `centralizedCgRun` with zero residual $r_k = 0$ solves the pure Newton system
$H y_k = -g$. -/
theorem isPureNewtonDirection_centralizedCgRun_of_r_eq_zero {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} {k : ℕ}
    (hr : (centralizedCgRun arcSet R D x k).r = 0) :
    IsPureNewtonDirection (networkFlowCost arcSet R D) x (centralizedCgRun arcSet R D x k).y := by
  rw [isPureNewtonDirection_iff]
  have hr_eq := Matrix.cgRun_r_eq (hessianMatrix (networkFlowCost arcSet R D) x)
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 k
  rw [← centralizedCgRun_apply, hr] at hr_eq
  exact eq_neg_of_add_eq_zero_right hr_eq.symm

/-- **Finite termination of centralized unpreconditioned CG**: when $H \succ 0$, for every
$k \ge |\mathcal{P}|$, $r_k = 0$ and $y_k$ is the exact pure Newton direction. -/
theorem centralizedCgRun_eq_pureNewton_of_card_le {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) {k : ℕ}
    (hk : Fintype.card P ≤ k) :
    (centralizedCgRun arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x (centralizedCgRun arcSet R D x k).y := by
  rcases Matrix.cgRun_eq_neg_inv_mulVec_of_card_le hH
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 hk with ⟨hy, hr⟩
  refine ⟨hr, ?_⟩
  rw [centralizedCgRun_apply, hy]
  exact isPureNewtonDirection_neg_inv_mulVec_of_posDef hH

/-- Strict negative quadratic subproblem objective $C(y_k) < 0$ for all $k \ge 1$ when
$H \succ 0$ and $g \ne 0$. -/
theorem networkNewtonQuadSubproblem_centralizedCgRun_lt_zero {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0) {k : ℕ} (hk : 0 < k) :
    networkNewtonQuadSubproblem arcSet R D x (centralizedCgRun arcSet R D x k).y < 0 := by
  simp only [networkNewtonQuadSubproblem_apply, centralizedCgRun_apply]
  rw [← Matrix.pcgRun_one]
  exact Matrix.qpObj_pcgRun_zero_init_lt_zero hH Matrix.PosDef.one hg hk

/-- Exact quadratic-form identity $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k$ for all $k \ge 0$
under $H \succ 0$. -/
theorem centralizedCgRun_dotProduct_grad_eq_neg_quad {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (k : ℕ) :
    (∇ (networkFlowCost arcSet R D) x).ofLp ⬝ᵥ (centralizedCgRun arcSet R D x k).y =
      -((centralizedCgRun arcSet R D x k).y ⬝ᵥ
        (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ (centralizedCgRun arcSet R D x k).y)) :=
  Matrix.cgRun_dotProduct_grad_eq_neg_quad hH _ k

/-- **Sharp directional descent of centralized CG** (corrected Eq. (2.7)): when $H \succ 0$ and
$g \ne 0$, for every $k \ge 1$,
$$g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k < -\tfrac{1}{2} y_k^{\mathsf{T}} H y_k < 0.$$ -/
theorem centralizedCgRun_sharp_descent {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0) {k : ℕ} (hk : 0 < k) :
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let yk := (centralizedCgRun arcSet R D x k).y
    g ⬝ᵥ yk = -(yk ⬝ᵥ (H *ᵥ yk)) ∧
      g ⬝ᵥ yk < -(1 / 2 : ℝ) * (yk ⬝ᵥ (H *ᵥ yk)) ∧
      -(1 / 2 : ℝ) * (yk ⬝ᵥ (H *ᵥ yk)) < 0 ∧
      g ⬝ᵥ yk < 0 := by
  dsimp only
  have heq := centralizedCgRun_dotProduct_grad_eq_neg_quad hH k
  have hlt1 : (∇ (networkFlowCost arcSet R D) x).ofLp ⬝ᵥ (centralizedCgRun arcSet R D x k).y <
      -(1 / 2 : ℝ) * ((centralizedCgRun arcSet R D x k).y ⬝ᵥ
        (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ (centralizedCgRun arcSet R D x k).y)) := by
    simp only [centralizedCgRun_apply]; rw [← Matrix.pcgRun_one]
    exact Matrix.pcgRun_dotProduct_grad_lt_neg_half_quad hH Matrix.PosDef.one hg hk
  have hlt2 : -(1 / 2 : ℝ) * ((centralizedCgRun arcSet R D x k).y ⬝ᵥ
      (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ
        (centralizedCgRun arcSet R D x k).y)) < 0 := by
    simp only [centralizedCgRun_apply]; rw [← Matrix.pcgRun_one]
    exact Matrix.pcgRun_neg_half_quad_lt_zero hH Matrix.PosDef.one hg hk
  exact ⟨heq, hlt1, hlt2, hlt1.trans hlt2⟩

end CentralizedCG

/-! ### 3. Diagonal Hessian Preconditioning and Arc-Count Termination Bound -/

section RankBound
variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]

/-- Rank bound $\mathrm{rank}(E^{\mathsf{T}} \mathrm{diag}(d) E) \le |\mathcal{A}|$. -/
theorem rank_transpose_incidence_mul_diagonal_mul_le (arcSet : P → Finset A) (d : A → ℝ) :
    ((arcPathIncidence arcSet)ᵀ * Matrix.diagonal d * arcPathIncidence arcSet).rank ≤
      Fintype.card A := by
  have h1 : ((arcPathIncidence arcSet)ᵀ * Matrix.diagonal d * arcPathIncidence arcSet).rank ≤
      (arcPathIncidence arcSet).rank :=
    Matrix.rank_mul_le_right _ _
  have h2 : (arcPathIncidence arcSet).rank ≤ Fintype.card A := by
    change Module.finrank ℝ (LinearMap.range (arcPathIncidence arcSet).mulVecLin) ≤ Fintype.card A
    simpa [Module.finrank_pi] using
      Submodule.finrank_le (LinearMap.range (arcPathIncidence arcSet).mulVecLin)
  exact h1.trans h2

end RankBound

section DiagonalPreconditioning
variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P]

/-- Diagonal Hessian approximation $\mathrm{diag}(H_{pp})$ (Section 2, unnumbered PCG recurrence,
lines 172–175). -/
noncomputable def diagHessianPrecond (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) : Matrix P P ℝ :=
  Matrix.diagonal fun p ↦ hessianMatrix (networkFlowCost arcSet R D) x p p
theorem diagHessianPrecond_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    diagHessianPrecond arcSet R D x =
      Matrix.diagonal fun p ↦ hessianMatrix (networkFlowCost arcSet R D) x p p := rfl
@[simp, grind =] theorem diagHessianPrecond_apply (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (p q : P) :
    diagHessianPrecond arcSet R D x p q =
      if p = q then hessianMatrix (networkFlowCost arcSet R D) x p p else 0 :=
  Matrix.diagonal_apply _ p q

/-- Inverse diagonal Hessian preconditioner $\mathrm{diag}(H_{pp}^{-1})$. -/
noncomputable def invDiagHessianPrecond (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) : Matrix P P ℝ :=
  Matrix.diagonal fun p ↦ (hessianMatrix (networkFlowCost arcSet R D) x p p)⁻¹
theorem invDiagHessianPrecond_def (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    invDiagHessianPrecond arcSet R D x =
      Matrix.diagonal fun p ↦ (hessianMatrix (networkFlowCost arcSet R D) x p p)⁻¹ := rfl
@[simp, grind =] theorem invDiagHessianPrecond_apply (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (p q : P) :
    invDiagHessianPrecond arcSet R D x p q =
      if p = q then (hessianMatrix (networkFlowCost arcSet R D) x p p)⁻¹ else 0 :=
  Matrix.diagonal_apply _ p q

/-- Centralized Hestenes–Stiefel preconditioned CG state sequence with preconditioner `S`
initialized at `y₀ = 0` (Section 2, unnumbered PCG recurrence, lines 172–175). -/
noncomputable def centralizedDiagPcgRun (S : Matrix P P ℝ) (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (k : ℕ) : Matrix.PCGState P :=
  (hessianMatrix (networkFlowCost arcSet R D) x).pcgRun S
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 k
theorem centralizedDiagPcgRun_def (S : Matrix P P ℝ) (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    centralizedDiagPcgRun S arcSet R D x =
      (hessianMatrix (networkFlowCost arcSet R D) x).pcgRun S
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 := rfl
@[simp, grind =] theorem centralizedDiagPcgRun_apply (S : Matrix P P ℝ) (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (k : ℕ) :
    centralizedDiagPcgRun S arcSet R D x k =
      (hessianMatrix (networkFlowCost arcSet R D) x).pcgRun S
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 k := rfl

/-- Whenever $H \succ 0$, `diagHessianPrecond` is symmetric positive definite. -/
theorem posDef_diagHessianPrecond {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) :
    (diagHessianPrecond arcSet R D x).PosDef := by
  refine Matrix.posDef_diagonal_iff.mpr fun p ↦ ?_
  have hep : (Pi.single p (1 : ℝ) : P → ℝ) ≠ 0 := fun h ↦ by
    have hp := congr_fun h p
    simp at hp
  have hpos := hH.dotProduct_mulVec_pos hep
  have hquad : star (Pi.single p (1 : ℝ) : P → ℝ) ⬝ᵥ
      (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ Pi.single p (1 : ℝ)) =
      hessianMatrix (networkFlowCost arcSet R D) x p p := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hquad] at hpos

/-- Whenever $H \succ 0$, `invDiagHessianPrecond` is symmetric positive definite. -/
theorem posDef_invDiagHessianPrecond {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) :
    (invDiagHessianPrecond arcSet R D x).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun p ↦
    inv_pos.mpr (Matrix.posDef_diagonal_iff.mp (posDef_diagHessianPrecond hH) p)

/-- Bi-orthogonality, $H$-conjugacy, and residual–direction alignment for
`centralizedDiagPcgRun S` whenever $H \succ 0$ and $S \succ 0$. -/
theorem centralizedDiagPcgRun_orthog {S : Matrix P P ℝ} {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hS : S.PosDef) (k : ℕ) :
    (∀ i j, i < j → j ≤ k →
      (centralizedDiagPcgRun S arcSet R D x i).r ⬝ᵥ
        (S *ᵥ (centralizedDiagPcgRun S arcSet R D x j).r) = 0) ∧
    (∀ i j, i < j → j ≤ k →
      (centralizedDiagPcgRun S arcSet R D x i).p ⬝ᵥ
        (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ
          (centralizedDiagPcgRun S arcSet R D x j).p) = 0) ∧
    (∀ j < k,
      (centralizedDiagPcgRun S arcSet R D x k).r ⬝ᵥ
        (centralizedDiagPcgRun S arcSet R D x j).p = 0) ∧
    (centralizedDiagPcgRun S arcSet R D x k).r ⬝ᵥ
        (centralizedDiagPcgRun S arcSet R D x k).p =
      -((centralizedDiagPcgRun S arcSet R D x k).r ⬝ᵥ
        (S *ᵥ (centralizedDiagPcgRun S arcSet R D x k).r)) :=
  Matrix.pcgRun_orthog hH hS _ 0 k

/-- Unique 1D line-search minimization for `centralizedDiagPcgRun S` whenever $H \succ 0$,
$S \succ 0$, and $r_k \ne 0$. -/
theorem existsUnique_isMinOn_networkNewtonQuadSubproblem_pcg_lineSearch {S : Matrix P P ℝ}
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hS : S.PosDef) {k : ℕ}
    (hr : (centralizedDiagPcgRun S arcSet R D x k).r ≠ 0) :
    ∃! α : ℝ, IsMinOn (fun t : ℝ ↦ networkNewtonQuadSubproblem arcSet R D x
      ((centralizedDiagPcgRun S arcSet R D x k).y +
        t • (centralizedDiagPcgRun S arcSet R D x k).p)) Set.univ α := by
  rcases Matrix.existsUnique_isMinOn_qpObj_pcgRun_lineSearch hH hS hr with ⟨hmin, huniq⟩
  exact ⟨_, hmin, huniq⟩

/-- Strict negative quadratic subproblem objective $C(y_k) < 0$ for `centralizedDiagPcgRun S`
for all $k \ge 1$ when $H \succ 0$, $S \succ 0$, and $g \ne 0$. -/
theorem networkNewtonQuadSubproblem_centralizedDiagPcgRun_lt_zero {S : Matrix P P ℝ}
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hS : S.PosDef)
    (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0) {k : ℕ} (hk : 0 < k) :
    networkNewtonQuadSubproblem arcSet R D x (centralizedDiagPcgRun S arcSet R D x k).y < 0 :=
  Matrix.qpObj_pcgRun_zero_init_lt_zero hH hS hg hk

/-- Sharp directional descent $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k <
-\tfrac{1}{2} y_k^{\mathsf{T}} H y_k < 0$ for `centralizedDiagPcgRun S` ($k \ge 1$, $g \ne 0$). -/
theorem centralizedDiagPcgRun_sharp_descent {S : Matrix P P ℝ} {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hS : S.PosDef)
    (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0) {k : ℕ} (hk : 0 < k) :
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let yk := (centralizedDiagPcgRun S arcSet R D x k).y
    g ⬝ᵥ yk = -(yk ⬝ᵥ (H *ᵥ yk)) ∧
      g ⬝ᵥ yk < -(1 / 2 : ℝ) * (yk ⬝ᵥ (H *ᵥ yk)) ∧
      -(1 / 2 : ℝ) * (yk ⬝ᵥ (H *ᵥ yk)) < 0 ∧
      g ⬝ᵥ yk < 0 := by
  dsimp only
  have heq := Matrix.pcgRun_dotProduct_grad_eq_neg_quad hH hS
    (∇ (networkFlowCost arcSet R D) x).ofLp k
  have hlt1 := Matrix.pcgRun_dotProduct_grad_lt_neg_half_quad hH hS hg hk
  have hlt2 := Matrix.pcgRun_neg_half_quad_lt_zero hH hS hg hk
  exact ⟨heq, hlt1, hlt2, hlt1.trans hlt2⟩

/-- **Finite termination of `centralizedDiagPcgRun S`** in at most $|\mathcal{P}|$ steps whenever
$H \succ 0$ and $S \succ 0$. -/
theorem centralizedDiagPcgRun_eq_pureNewton_of_card_le {S : Matrix P P ℝ} {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) (hS : S.PosDef) {k : ℕ}
    (hk : Fintype.card P ≤ k) :
    (centralizedDiagPcgRun S arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (centralizedDiagPcgRun S arcSet R D x k).y := by
  rcases Matrix.pcgRun_eq_neg_inv_mulVec_of_card_le hH hS
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 hk with ⟨hy, hr⟩
  refine ⟨hr, ?_⟩
  rw [centralizedDiagPcgRun_apply, hy]
  exact isPureNewtonDirection_neg_inv_mulVec_of_posDef hH

/-- Finite termination of diagonal-Hessian PCG (`diagHessianPrecond`) in $\le |\mathcal{P}|$ steps.
-/
theorem centralizedDiagPcgRun_diagHessianPrecond_eq_pureNewton_of_card_le {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) {k : ℕ}
    (hk : Fintype.card P ≤ k) :
    (centralizedDiagPcgRun (diagHessianPrecond arcSet R D x) arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (centralizedDiagPcgRun (diagHessianPrecond arcSet R D x) arcSet R D x k).y :=
  centralizedDiagPcgRun_eq_pureNewton_of_card_le hH (posDef_diagHessianPrecond hH) hk

/-- Finite termination of inverse-diagonal-Hessian PCG (`invDiagHessianPrecond`) in
$\le |\mathcal{P}|$ steps. -/
theorem centralizedDiagPcgRun_invDiagHessianPrecond_eq_pureNewton_of_card_le {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef) {k : ℕ}
    (hk : Fintype.card P ≤ k) :
    (centralizedDiagPcgRun (invDiagHessianPrecond arcSet R D x) arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (centralizedDiagPcgRun (invDiagHessianPrecond arcSet R D x) arcSet R D x k).y :=
  centralizedDiagPcgRun_eq_pureNewton_of_card_le hH (posDef_invDiagHessianPrecond hH) hk

/-- Inverse path-curvature preconditioner $(\nabla^2 R(x))^{-1} = \mathrm{diag}((R_p''(x_p))^{-1})$
for the low-arc-count preconditioning bound (Section 2, line 178). -/
noncomputable def invPathCurvaturePrecond (R : P → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  Matrix.diagonal fun p ↦ (deriv (deriv (R p)) (x.ofLp p))⁻¹
omit [Fintype P] in
theorem invPathCurvaturePrecond_def (R : P → ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    invPathCurvaturePrecond R x =
      Matrix.diagonal fun p ↦ (deriv (deriv (R p)) (x.ofLp p))⁻¹ := rfl
omit [Fintype P] in
@[simp, grind =] theorem invPathCurvaturePrecond_apply (R : P → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (p q : P) :
    invPathCurvaturePrecond R x p q =
      if p = q then (deriv (deriv (R p)) (x.ofLp p))⁻¹ else 0 :=
  Matrix.diagonal_apply _ p q

private lemma inv_diagonal_pathCurvature_eq {R : P → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR_pos : ∀ p : P, 0 < deriv (deriv (R p)) (x.ofLp p)) :
    (Matrix.diagonal fun p : P ↦ deriv (deriv (R p)) (x.ofLp p))⁻¹ =
      invPathCurvaturePrecond R x := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  rw [invPathCurvaturePrecond_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hpq
  · exact mul_inv_cancel₀ (hR_pos p).ne'
  · rfl

/-- **Arc-count preconditioned CG termination from $y_0 = 0$**: when $R_p''(x_p) > 0$ for all $p$
and $D_a''(f_a) \ge 0$ for all $a$, PCG with `invPathCurvaturePrecond R x` terminates at the exact
pure Newton direction in at most $\mathrm{rank}(U) + 1 \le |\mathcal{A}| + 1$ steps. -/
theorem centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_rank_add_one_le
    [DecidableEq A] {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) {k : ℕ}
    (hk : ((arcPathIncidence arcSet)ᵀ *
      Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
      arcPathIncidence arcSet).rank + 1 ≤ k) :
    (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x k).y := by
  let Rmat : Matrix P P ℝ := Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p)
  let U : Matrix P P ℝ := (arcPathIncidence arcSet)ᵀ *
    Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
    arcPathIncidence arcSet
  have hH_eq : hessianMatrix (networkFlowCost arcSet R D) x = Rmat + U :=
    hessianMatrix_networkFlowCost hR hD
  have hRmat : Rmat.PosDef := Matrix.PosDef.diagonal hR_pos
  have hRU : (Rmat + U).PosDef := hH_eq ▸
    posDef_hessianMatrix_networkFlowCost_of_path_pos hR hD hR_pos hD_nn
  rcases Matrix.pcgRun_add_eq_of_rank_add_one_le hRmat hRU
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 hk with ⟨hy, hr⟩
  rw [← hH_eq, inv_diagonal_pathCurvature_eq hR_pos] at hy hr
  refine ⟨hr, ?_⟩
  rw [centralizedDiagPcgRun_apply, hy]
  exact isPureNewtonDirection_neg_inv_mulVec_of_posDef (hH_eq ▸ hRU)

/-- Explicit $|\mathcal{A}| + 1$ step termination bound from $y_0 = 0$ for
`invPathCurvaturePrecond R x`. -/
theorem centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_card_add_one_le
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) {k : ℕ}
    (hk : Fintype.card A + 1 ≤ k) :
    (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x k).y := by
  classical
  exact centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_rank_add_one_le
    hR hD hR_pos hD_nn
    ((Nat.add_le_add_right (rank_transpose_incidence_mul_diagonal_mul_le arcSet _) 1).trans hk)

/-- **One-step-faster arc-count PCG termination from $y_0 = -(\nabla^2 R(x))^{-1} g$**: PCG with
`invPathCurvaturePrecond R x` terminates at the exact pure Newton direction in at most
$\mathrm{rank}(U) \le |\mathcal{A}|$ iterations. -/
theorem pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_rank_le [DecidableEq A]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) {k : ℕ}
    (hk : ((arcPathIncidence arcSet)ᵀ *
      Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
      arcPathIncidence arcSet).rank ≤ k) :
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let S := invPathCurvaturePrecond R x
    (H.pcgRun S g (-(S *ᵥ g)) k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x (H.pcgRun S g (-(S *ᵥ g)) k).y := by
  dsimp only
  let Rmat : Matrix P P ℝ := Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p)
  let U : Matrix P P ℝ := (arcPathIncidence arcSet)ᵀ *
    Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
    arcPathIncidence arcSet
  have hH_eq : hessianMatrix (networkFlowCost arcSet R D) x = Rmat + U :=
    hessianMatrix_networkFlowCost hR hD
  have hRmat : Rmat.PosDef := Matrix.PosDef.diagonal hR_pos
  have hRU : (Rmat + U).PosDef := hH_eq ▸
    posDef_hessianMatrix_networkFlowCost_of_path_pos hR hD hR_pos hD_nn
  rcases Matrix.pcgRun_add_diagInit_eq_of_rank_le hRmat hRU
    (∇ (networkFlowCost arcSet R D) x).ofLp hk with ⟨hy, hr⟩
  rw [← hH_eq, inv_diagonal_pathCurvature_eq hR_pos] at hy hr
  exact ⟨hr, hy ▸ isPureNewtonDirection_neg_inv_mulVec_of_posDef (hH_eq ▸ hRU)⟩

/-- Explicit $|\mathcal{A}|$-step termination bound from $y_0 = -(\nabla^2 R(x))^{-1} g$ for
`invPathCurvaturePrecond R x`. -/
theorem pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_card_le
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) {k : ℕ}
    (hk : Fintype.card A ≤ k) :
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let S := invPathCurvaturePrecond R x
    (H.pcgRun S g (-(S *ᵥ g)) k).r = 0 ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x (H.pcgRun S g (-(S *ᵥ g)) k).y := by
  classical
  exact pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_rank_le hR hD hR_pos hD_nn
    ((rank_transpose_incidence_mul_diagonal_mul_le arcSet _).trans hk)

end DiagonalPreconditioning

/-! ### 4. Singular Positive Semidefinite Network Hessian Dichotomy -/

section SingularNetworkHessian
variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P]

/-- When $R_p''(x_p) = 0$ for all $p$ and $|\mathcal{A}| < |\mathcal{P}|$
(Section 5, line 242), the network Hessian $H = E^{\mathsf{T}} \nabla^2 D(f) E$ has rank
$\le |\mathcal{A}| < |\mathcal{P}|$ and is necessarily singular ($\det H = 0$). -/
theorem det_hessianMatrix_networkFlowCost_eq_zero_of_path_zero {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_zero : ∀ p, deriv (deriv (R p)) (x.ofLp p) = 0)
    (hlt : Fintype.card A < Fintype.card P) :
    (hessianMatrix (networkFlowCost arcSet R D) x).det = 0 := by
  classical
  let H := hessianMatrix (networkFlowCost arcSet R D) x
  have hH_eq : H = (arcPathIncidence arcSet)ᵀ *
      Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
      arcPathIncidence arcSet := by
    dsimp only [H]
    rw [hessianMatrix_networkFlowCost hR hD]
    have hdiag0 : (Matrix.diagonal fun p : P ↦ deriv (deriv (R p)) (x.ofLp p)) = 0 := by
      ext p q; simp [Matrix.diagonal_apply, hR_zero]
    rw [hdiag0, zero_add]
  have hrank_le : H.rank ≤ Fintype.card A :=
    hH_eq ▸ rank_transpose_incidence_mul_diagonal_mul_le arcSet _
  by_contra hdet
  have hdet_unit : IsUnit H.det := Ne.isUnit hdet
  have hsurj : Function.Surjective H.mulVecLin := fun v ↦
    ⟨H⁻¹ *ᵥ v, by
      change H *ᵥ (H⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet_unit, Matrix.one_mulVec]⟩
  have hrange : LinearMap.range H.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank_eq : H.rank = Fintype.card P := by
    change Module.finrank ℝ (LinearMap.range H.mulVecLin) = Fintype.card P
    rw [hrange, finrank_top, Module.finrank_pi]
  omega

/-- **Singular positive semidefinite network Hessian CG dichotomy** (Section 2, footnote †):
when $R_p'' \ge 0$, $D_a'' \ge 0$, and $\det H = 0$, centralized CG from $y_0 = 0$ either:
- (consistent case $g \in \mathrm{range}(H)$) converges in $k \le |\mathcal{P}| - \dim\ker(H)$
  steps to the unique minimum-Euclidean-norm pure Newton direction; or
- (inconsistent case $g \notin \mathrm{range}(H)$) reaches a zero-curvature breakdown step
  $k \le |\mathcal{P}| - \dim\ker(H)$ with $p_k \in \ker(H) \setminus \{0\}$ such that
  $y_k + \alpha p_k$ strictly decreases both $C$ and $g^{\mathsf{T}} y$ for every $\alpha > 0$. -/
theorem singular_networkFlowCost_cg_dichotomy {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a))
    (hdet : (hessianMatrix (networkFlowCost arcSet R D) x).det = 0) :
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    (g ∈ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card P - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (centralizedCgRun arcSet R D x k).r = 0 ∧
        IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (centralizedCgRun arcSet R D x k).y ∧
        IsMinOn (networkNewtonQuadSubproblem arcSet R D x) Set.univ
          (centralizedCgRun arcSet R D x k).y ∧
        ∀ y : P → ℝ, IsMinOn (networkNewtonQuadSubproblem arcSet R D x) Set.univ y →
          y ≠ (centralizedCgRun arcSet R D x k).y →
          (centralizedCgRun arcSet R D x k).y ⬝ᵥ (centralizedCgRun arcSet R D x k).y < y ⬝ᵥ y) ∨
    (g ∉ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card P - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (centralizedCgRun arcSet R D x k).p ⬝ᵥ
          (H *ᵥ (centralizedCgRun arcSet R D x k).p) = 0 ∧
        H *ᵥ (centralizedCgRun arcSet R D x k).p = 0 ∧
        (centralizedCgRun arcSet R D x k).p ≠ 0 ∧
        ∀ α : ℝ, 0 < α →
          networkNewtonQuadSubproblem arcSet R D x
              ((centralizedCgRun arcSet R D x k).y + α • (centralizedCgRun arcSet R D x k).p) <
            networkNewtonQuadSubproblem arcSet R D x (centralizedCgRun arcSet R D x k).y ∧
          g ⬝ᵥ ((centralizedCgRun arcSet R D x k).y +
            α • (centralizedCgRun arcSet R D x k).p) < 0) := by
  dsimp only
  have hH : (hessianMatrix (networkFlowCost arcSet R D) x).PosSemidef :=
    posSemidef_hessianMatrix_networkFlowCost hR hD hR_nn hD_nn
  rcases hH.singular_cg_dichotomy hdet (∇ (networkFlowCost arcSet R D) x).ofLp with
    ⟨hg, k, hk, hr, hmin, hminNorm⟩ | ⟨hg, k, hk, hcurv, hHp0, hp_ne, hray⟩
  · exact Or.inl ⟨hg, k, hk, hr, isPureNewtonDirection_centralizedCgRun_of_r_eq_zero hr,
      hmin, hminNorm⟩
  · exact Or.inr ⟨hg, k, hk, hcurv, hHp0, hp_ne, hray⟩

/-- Specialization of `singular_networkFlowCost_cg_dichotomy` to zero path curvature $R_p'' = 0$
and $|\mathcal{A}| < |\mathcal{P}|$, bounding the termination/breakdown step by
$k \le |\mathcal{A}|$. -/
theorem singular_networkFlowCost_cg_dichotomy_of_path_zero {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_zero : ∀ p, deriv (deriv (R p)) (x.ofLp p) = 0)
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a))
    (hlt : Fintype.card A < Fintype.card P) :
    let H := hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    (g ∈ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card A,
        (centralizedCgRun arcSet R D x k).r = 0 ∧
        IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (centralizedCgRun arcSet R D x k).y) ∨
    (g ∉ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card A,
        H *ᵥ (centralizedCgRun arcSet R D x k).p = 0 ∧
        (centralizedCgRun arcSet R D x k).p ≠ 0 ∧
        ∀ α : ℝ, 0 < α →
          networkNewtonQuadSubproblem arcSet R D x
              ((centralizedCgRun arcSet R D x k).y + α • (centralizedCgRun arcSet R D x k).p) <
            networkNewtonQuadSubproblem arcSet R D x (centralizedCgRun arcSet R D x k).y ∧
          g ⬝ᵥ ((centralizedCgRun arcSet R D x k).y +
            α • (centralizedCgRun arcSet R D x k).p) < 0) := by
  classical
  dsimp only
  let H := hessianMatrix (networkFlowCost arcSet R D) x
  have hdet := det_hessianMatrix_networkFlowCost_eq_zero_of_path_zero hR hD hR_zero hlt
  have hrank_le : H.rank ≤ Fintype.card A := by
    have hH_eq : H = (arcPathIncidence arcSet)ᵀ *
        Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
        arcPathIncidence arcSet := by
      dsimp only [H]; rw [hessianMatrix_networkFlowCost hR hD]
      have hdiag0 : (Matrix.diagonal fun p : P ↦ deriv (deriv (R p)) (x.ofLp p)) = 0 := by
        ext p q; simp [Matrix.diagonal_apply, hR_zero]
      rw [hdiag0, zero_add]
    exact hH_eq ▸ rank_transpose_incidence_mul_diagonal_mul_le arcSet _
  have hnull := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hcard : Module.finrank ℝ (P → ℝ) = Fintype.card P := Module.finrank_pi ℝ
  have hsub_le :
      Fintype.card P - Module.finrank ℝ (LinearMap.ker H.mulVecLin) ≤ Fintype.card A := by
    change Module.finrank ℝ (LinearMap.range H.mulVecLin) ≤ Fintype.card A at hrank_le
    omega
  rcases singular_networkFlowCost_cg_dichotomy hR hD (fun p ↦ by rw [hR_zero p]) hD_nn hdet with
    ⟨hg, k, hk, hr, hnewton, _, _⟩ | ⟨hg, k, hk, _, hHp0, hp_ne, hray⟩
  · exact Or.inl ⟨hg, k, hk.trans hsub_le, hr, hnewton⟩
  · exact Or.inr ⟨hg, k, hk.trans hsub_le, hHp0, hp_ne, hray⟩

end SingularNetworkHessian

/-! ### 5. Compiled-Source Discrepancy Counterexamples and Multi-Commodity Witness -/

section ErrataAndWitnesses

private lemma hasDerivAt_shifted_quad (c z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (t - 1) ^ 2) (2 * c * (z - 1)) z :=
  ((((hasDerivAt_id' z).sub_const (1 : ℝ)).fun_pow 2).const_mul c).congr_deriv
    (by push_cast; ring)

private lemma deriv_shifted_quad (c : ℝ) :
    deriv (fun t : ℝ ↦ c * (t - 1) ^ 2) = fun z : ℝ ↦ 2 * c * (z - 1) :=
  funext fun z ↦ (hasDerivAt_shifted_quad c z).deriv

private lemma deriv2_shifted_quad (c z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ c * (t - 1) ^ 2)) z = 2 * c := by
  rw [deriv_shifted_quad]
  exact ((((hasDerivAt_id' z).sub_const (1 : ℝ)).const_mul (2 * c)).congr_deriv (by ring)).deriv

private lemma hasDerivAt_half_sq (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) z z :=
  (((hasDerivAt_id' z).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by push_cast; ring)

private lemma deriv_half_sq :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun z : ℝ ↦ z :=
  funext fun z ↦ (hasDerivAt_half_sq z).deriv

private lemma deriv2_half_sq (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)) z = 1 := by
  rw [deriv_half_sq]; simp

/-- **Erratum 1 counterexample (`Newton_for_Networks.tex`, Eq. (2.7), line 169)**:
on a 2-path, 1-arc network with strictly positive definite Hessian $H = \bigl(\begin{smallmatrix}
2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ and $g = (-1, -1)^{\mathsf{T}} \ne 0$, the step-$1$
iterate $y_1 = (\tfrac{1}{3}, \tfrac{1}{3})^{\mathsf{T}}$ satisfies
$g^{\mathsf{T}} y_1 = -\tfrac{2}{3} = -y_1^{\mathsf{T}} H y_1$, directly refuting Eq. (2.7)'s
strict inequality $g^{\mathsf{T}} y_k < -y_k^{\mathsf{T}} H y_k$ for $k = 1 > 0$. -/
theorem exists_eq_two_seven_erratum_counterexample :
    ∃ (arcSet : Fin 2 → Finset (Fin 1)) (R : Fin 2 → ℝ → ℝ) (D : Fin 1 → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ p, ContDiff ℝ 2 (R p)) ∧ (∀ a, ContDiff ℝ 2 (D a)) ∧
      (hessianMatrix (networkFlowCost arcSet R D) x).PosDef ∧
      (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0 ∧
      let g := (∇ (networkFlowCost arcSet R D) x).ofLp
      let H := hessianMatrix (networkFlowCost arcSet R D) x
      let y₁ := (centralizedCgRun arcSet R D x 1).y
      g ⬝ᵥ y₁ = -(y₁ ⬝ᵥ (H *ᵥ y₁)) ∧
      ¬ (g ⬝ᵥ y₁ < -(y₁ ⬝ᵥ (H *ᵥ y₁))) := by
  let arcSet : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let R : Fin 2 → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z - 1) ^ 2
  let D : Fin 1 → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * f ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hR_cd : ∀ p : Fin 2, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a : Fin 1, ContDiff ℝ 2 (D a) := fun _ ↦
    contDiff_const.mul (contDiff_id.pow 2)
  have hR_at : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p) := fun p ↦ (hR_cd p).contDiffAt
  have hD_at : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a) := fun a ↦ (hD_cd a).contDiffAt
  have hpd : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef :=
    posDef_hessianMatrix_networkFlowCost_of_path_pos hR_at hD_at
      (fun _ ↦ by dsimp [R]; rw [deriv2_shifted_quad]; norm_num)
      (fun _ ↦ by dsimp [D]; rw [deriv2_half_sq]; norm_num)
  have hg_eq : (∇ (networkFlowCost arcSet R D) x).ofLp = ![-1, -1] := by
    ext p
    rw [gradient_networkFlowCost_apply (fun q ↦ (hR_at q).differentiableAt (by norm_num))
      (fun a ↦ (hD_at a).differentiableAt (by norm_num)) p]
    fin_cases p <;>
      (simp only [arcSet, x, R, D, Finset.sum_singleton];
       rw [deriv_shifted_quad, deriv_half_sq]; norm_num)
  have hg_ne : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0; rw [hg_eq] at h00; norm_num at h00
  have heq := centralizedCgRun_dotProduct_grad_eq_neg_quad hpd 1
  exact ⟨arcSet, R, D, x, hR_cd, hD_cd, hpd, hg_ne, heq, by linarith⟩

/-- **Erratum 2 counterexample (`Newton_for_Networks.tex`, line 178)**:
on a 2-path, 1-arc network ($|\mathcal{P}| = 2$, $|\mathcal{A}| = 1$) with distinct path
curvatures $R_0''(0) = 1$, $R_1''(0) = 2$ and arc curvature $D_0''(0) = 1$:
- literal $S_{\mathrm{lit}} = \nabla^2 R(x) = \mathrm{diag}(1, 2)$ (without inverse) does **not**
  produce the pure Newton direction in $|\mathcal{A}| = 1$ step from $y_0 = 0$;
- the inverse preconditioner
  $S_{\mathrm{inv}} = (\nabla^2 R(x))^{-1} = \mathrm{diag}(1, \tfrac{1}{2})$ terminates at the
  exact pure Newton direction in $|\mathcal{A}| + 1 = 2$ steps from $y_0 = 0$ (not yet at
  $k = 1$) and in $|\mathcal{A}| = 1$ step from $y_0 = -S_{\mathrm{inv}} g$. -/
theorem exists_arc_precond_inverse_erratum_counterexample :
    ∃ (arcSet : Fin 2 → Finset (Fin 1)) (R : Fin 2 → ℝ → ℝ) (D : Fin 1 → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ p, ContDiff ℝ 2 (R p)) ∧ (∀ a, ContDiff ℝ 2 (D a)) ∧
      (∀ p, 0 < deriv (deriv (R p)) (x.ofLp p)) ∧
      (∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) ∧
      (hessianMatrix (networkFlowCost arcSet R D) x).PosDef ∧
      let S_lit : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p)
      let S_inv := invPathCurvaturePrecond R x
      let H := hessianMatrix (networkFlowCost arcSet R D) x
      let g := (∇ (networkFlowCost arcSet R D) x).ofLp
      ¬ IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (centralizedDiagPcgRun S_lit arcSet R D x (Fintype.card (Fin 1))).y ∧
      ¬ IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (centralizedDiagPcgRun S_inv arcSet R D x (Fintype.card (Fin 1))).y ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (centralizedDiagPcgRun S_inv arcSet R D x (Fintype.card (Fin 1) + 1)).y ∧
      IsPureNewtonDirection (networkFlowCost arcSet R D) x
          (H.pcgRun S_inv g (-(S_inv *ᵥ g)) (Fintype.card (Fin 1))).y := by
  let arcSet : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let R : Fin 2 → ℝ → ℝ := fun p z ↦ (if p = 0 then (1 / 2 : ℝ) else 1) * (z - 1) ^ 2
  let D : Fin 1 → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * f ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hR_cd : ∀ p : Fin 2, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a : Fin 1, ContDiff ℝ 2 (D a) := fun _ ↦
    contDiff_const.mul (contDiff_id.pow 2)
  have hR_at : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p) := fun p ↦ (hR_cd p).contDiffAt
  have hD_at : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a) := fun a ↦ (hD_cd a).contDiffAt
  have hR0 : deriv (deriv (R 0)) (x.ofLp 0) = 1 := by
    dsimp [R, x]; rw [deriv2_shifted_quad]; simp
  have hR1 : deriv (deriv (R 1)) (x.ofLp 1) = 2 := by
    dsimp [R, x]; rw [deriv2_shifted_quad]; simp
  have hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p) := fun p ↦ by
    fin_cases p
    · change 0 < deriv (deriv (R 0)) (x.ofLp 0); linarith [hR0]
    · change 0 < deriv (deriv (R 1)) (x.ofLp 1); linarith [hR1]
  have hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) := fun _ ↦ by
    dsimp [D]; rw [deriv2_half_sq]; norm_num
  have hpd : (hessianMatrix (networkFlowCost arcSet R D) x).PosDef :=
    posDef_hessianMatrix_networkFlowCost_of_path_pos hR_at hD_at hR_pos hD_nn
  have hg_eq : (∇ (networkFlowCost arcSet R D) x).ofLp = ![-1, -2] := by
    ext p
    rw [gradient_networkFlowCost_apply (fun q ↦ (hR_at q).differentiableAt (by norm_num))
      (fun a ↦ (hD_at a).differentiableAt (by norm_num)) p]
    fin_cases p
    · dsimp [arcSet, x, R, D]
      simp only [Pi.zero_apply, arcFlow_zero, Finset.sum_singleton,
        deriv_shifted_quad, deriv_half_sq]; norm_num
    · dsimp [arcSet, x, R, D]
      simp only [Pi.zero_apply, arcFlow_zero, Finset.sum_singleton,
        deriv_shifted_quad, deriv_half_sq]; norm_num
  have hH_eq : hessianMatrix (networkFlowCost arcSet R D) x = Matrix.of ![![2, 1], ![1, 3]] := by
    ext j k
    rw [hessianMatrix_networkFlowCost_apply hR_at hD_at j k]
    fin_cases j <;> fin_cases k
    · change (if (0 : Fin 2) = 0 then deriv (deriv (R 0)) (x.ofLp 0) else 0) +
        (∑ a ∈ ({0} : Finset (Fin 1)),
          if a ∈ ({0} : Finset (Fin 1)) then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0) =
        Matrix.of ![![2, 1], ![1, 3]] 0 0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hR0, Finset.sum_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self _) h)]
      dsimp [D]; rw [deriv2_half_sq]; norm_num
    · change (if (0 : Fin 2) = 1 then deriv (deriv (R 0)) (x.ofLp 0) else 0) +
        (∑ a ∈ ({0} : Finset (Fin 1)),
          if a ∈ ({0} : Finset (Fin 1)) then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0) =
        Matrix.of ![![2, 1], ![1, 3]] 0 1
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), Finset.sum_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self _) h)]
      dsimp [D]; rw [deriv2_half_sq]; norm_num
    · change (if (1 : Fin 2) = 0 then deriv (deriv (R 1)) (x.ofLp 1) else 0) +
        (∑ a ∈ ({0} : Finset (Fin 1)),
          if a ∈ ({0} : Finset (Fin 1)) then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0) =
        Matrix.of ![![2, 1], ![1, 3]] 1 0
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), Finset.sum_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self _) h)]
      dsimp [D]; rw [deriv2_half_sq]; norm_num
    · change (if (1 : Fin 2) = 1 then deriv (deriv (R 1)) (x.ofLp 1) else 0) +
        (∑ a ∈ ({0} : Finset (Fin 1)),
          if a ∈ ({0} : Finset (Fin 1)) then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0) =
        Matrix.of ![![2, 1], ![1, 3]] 1 1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hR1, Finset.sum_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self _) h)]
      dsimp [D]; rw [deriv2_half_sq]; norm_num
  have hnot_lit : ¬ IsPureNewtonDirection (networkFlowCost arcSet R D) x
      (centralizedDiagPcgRun (Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p))
        arcSet R D x (Fintype.card (Fin 1))).y := by
    intro hnewt
    rw [isPureNewtonDirection_iff, centralizedDiagPcgRun_apply, Fintype.card_fin] at hnewt
    have hy1_rel : (centralizedDiagPcgRun
        (Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p)) arcSet R D x 1).y 1 =
        4 * (centralizedDiagPcgRun
          (Matrix.diagonal fun p ↦ deriv (deriv (R p)) (x.ofLp p)) arcSet R D x 1).y 0 := by
      simp only [centralizedDiagPcgRun_apply, Matrix.pcgRun_succ, Matrix.pcgRun_zero,
        Matrix.pcgStep_def, Matrix.pcgInit_zero_right, hg_eq, Matrix.mulVec_diagonal,
        zero_add, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hR0, hR1]
      ring
    simp only [centralizedDiagPcgRun_apply, hH_eq, hg_eq] at hy1_rel
    have hrow0 := congr_fun hnewt 0
    have hrow1 := congr_fun hnewt 1
    rw [hH_eq, hg_eq] at hrow0 hrow1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, neg_neg] at hrow0 hrow1
    linarith
  have hnot_inv1 : ¬ IsPureNewtonDirection (networkFlowCost arcSet R D) x
      (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x
        (Fintype.card (Fin 1))).y := by
    intro hnewt
    rw [isPureNewtonDirection_iff, centralizedDiagPcgRun_apply, Fintype.card_fin] at hnewt
    have hy1_eq : (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x 1).y 1 =
        (centralizedDiagPcgRun (invPathCurvaturePrecond R x) arcSet R D x 1).y 0 := by
      simp only [centralizedDiagPcgRun_apply, Matrix.pcgRun_succ, Matrix.pcgRun_zero,
        Matrix.pcgStep_def, Matrix.pcgInit_zero_right, invPathCurvaturePrecond_def, hg_eq,
        Matrix.mulVec_diagonal, zero_add, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hR0, hR1]
      ring
    simp only [centralizedDiagPcgRun_apply, hH_eq, hg_eq] at hy1_eq
    have hrow0 := congr_fun hnewt 0
    have hrow1 := congr_fun hnewt 1
    rw [hH_eq, hg_eq] at hrow0 hrow1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, neg_neg] at hrow0 hrow1
    linarith
  have hterm2 :=
    (centralizedDiagPcgRun_invPathCurvaturePrecond_eq_pureNewton_of_card_add_one_le
      hR_at hD_at hR_pos hD_nn (le_refl (Fintype.card (Fin 1) + 1))).2
  have hterm1 :=
    (pcgRun_invPathCurvaturePrecond_diagInit_eq_pureNewton_of_card_le
      hR_at hD_at hR_pos hD_nn (le_refl (Fintype.card (Fin 1)))).2
  exact ⟨arcSet, R, D, x, hR_cd, hD_cd, hR_pos, hD_nn, hpd, hnot_lit, hnot_inv1, hterm2, hterm1⟩

private def fin3DagHom' (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))
private instance instFintypeFin3DagHom' (u v : Fin 3) : Fintype (fin3DagHom' u v) := by
  unfold fin3DagHom'; infer_instance
private instance instSubsingletonFin3DagHom' (u v : Fin 3) : Subsingleton (fin3DagHom' u v) := by
  unfold fin3DagHom'; infer_instance

private def walk01 : TauCeti.ArrowWalk fin3DagHom' 0 1 :=
  (TauCeti.ArrowWalk.nil (0 : Fin 3)).cons ⟨Or.inl ⟨rfl, rfl⟩⟩

private def walk12 : TauCeti.ArrowWalk fin3DagHom' 1 2 :=
  (TauCeti.ArrowWalk.nil (1 : Fin 3)).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private def walk02_direct : TauCeti.ArrowWalk fin3DagHom' 0 2 :=
  (TauCeti.ArrowWalk.nil (0 : Fin 3)).cons ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private def walk02_via1 : TauCeti.ArrowWalk fin3DagHom' 0 2 :=
  walk01.cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma fin3Dag_walk_to_one {u : Fin 3} (w : TauCeti.ArrowWalk fin3DagHom' u 1) :
    u = 1 ∨ ∃ (hu : u = 0), hu ▸ w = walk01 := by
  cases w with
  | nil => exact Or.inl rfl
  | cons q e =>
    rcases e with ⟨⟨hu, _⟩ | ⟨_, hv⟩ | ⟨_, hv⟩⟩
    · subst hu
      cases q with
      | nil => exact Or.inr ⟨rfl, rfl⟩
      | cons _ e' =>
        rcases e' with ⟨⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩⟩ <;> cases h0
    · cases hv
    · cases hv

private lemma fin3Dag_walk_to_two {u : Fin 3} (w : TauCeti.ArrowWalk fin3DagHom' u 2) :
    u = 2 ∨
    (∃ (hu : u = 0), hu ▸ w = walk02_direct ∨ hu ▸ w = walk02_via1) ∨
    (∃ (hu : u = 1), hu ▸ w = walk12) := by
  cases w with
  | nil => exact Or.inl rfl
  | cons q e =>
    rcases e with ⟨⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩⟩
    · cases hv
    · subst hu
      cases q with
      | nil => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | cons q' e' =>
        rcases e' with ⟨⟨hu', _⟩ | ⟨_, hv'⟩ | ⟨_, hv'⟩⟩
        · subst hu'
          cases q' with
          | nil => exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          | cons _ e'' =>
            rcases e'' with ⟨⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩⟩ <;> cases h0
        · cases hv'
        · cases hv'
    · subst hu
      cases q with
      | nil => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      | cons _ e' =>
        rcases e' with ⟨⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩⟩ <;> cases h0

private lemma hasDerivAt_quartic (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) (z + z ^ 3) z :=
  ((((hasDerivAt_id' z).fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
    (((hasDerivAt_id' z).fun_pow 4).const_mul (1 / 4 : ℝ))).congr_deriv (by push_cast; ring)

private lemma deriv_quartic :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) = fun z : ℝ ↦ z + z ^ 3 :=
  funext fun z ↦ (hasDerivAt_quartic z).deriv

private lemma deriv2_quartic (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4)) z = 1 + 3 * z ^ 2 := by
  rw [deriv_quartic]
  exact (((hasDerivAt_id' z).fun_add ((hasDerivAt_id' z).fun_pow 3)).congr_deriv
    (by push_cast; ring)).deriv

/-- **Concrete multi-commodity directed-graph witness (`TauCeti.SimplePath`)**:
on a 3-vertex DAG with 2 commodities (`0 → 2` and `0 → 1`, total `|P| = 3` simple paths),
strictly convex penalties $R_p(z) = \frac{1}{2}(z - 1)^2$ and quartic arc congestion costs
$D_a(f) = \frac{1}{2} f^2 + \frac{1}{4} f^4$ yield $H \succ 0$ and $g \ne 0$ at $x = 0$, and
centralized CG, diagonal-Hessian PCG, and inverse-diagonal-Hessian PCG all terminate in $\le 3$
steps at the exact nonzero pure Newton descent direction. -/
theorem exists_fin3_multicommodity_centralized_cg_and_pcg_witness :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (s t : Fin 2 → Fin 3)
      (_ : Fintype (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)))
      (_ : DecidableEq (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)))
      (R : (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)) → ℝ → ℝ)
      (D : (Σ u v : Fin 3, Q u v) → ℝ → ℝ),
      (∀ p, ContDiff ℝ 2 (R p)) ∧ (∀ a, ContDiff ℝ 2 (D a)) ∧
      (let arcSet := simplePathArcSet s t
       let F := networkFlowCost arcSet R D
       let yCG := (centralizedCgRun arcSet R D 0 3).y
       let yPCG := (centralizedDiagPcgRun
         (invDiagHessianPrecond arcSet R D 0) arcSet R D 0 3).y
       (hessianMatrix F 0).PosDef ∧
       (centralizedCgRun arcSet R D 0 3).r = 0 ∧
       (centralizedDiagPcgRun (invDiagHessianPrecond arcSet R D 0) arcSet R D 0 3).r = 0 ∧
       IsPureNewtonDirection F 0 yCG ∧
       yPCG = yCG ∧ yCG ≠ 0 ∧ (∇ F 0).ofLp ⬝ᵥ yCG < 0) := by
  classical
  let s : Fin 2 → Fin 3 := fun _ ↦ 0
  let t : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 2 else 1
  let P := Σ k : Fin 2, TauCeti.SimplePath fin3DagHom' (s k) (t k)
  let A := Σ u v : Fin 3, fin3DagHom' u v
  let _ : Fintype P := Fintype.ofFinite P
  have hcardP : Fintype.card P ≤ 3 := by
    let encode : P → Fin 3 := fun kp ↦
      if kp.1 = 0 then (if kp.2.1.length = 1 then 0 else 1) else 2
    have hinj : Function.Injective encode := by
      intro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ heq
      fin_cases k₁ <;> fin_cases k₂
      · rcases fin3Dag_walk_to_two (p₁.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) with
          h02 | ⟨_, h1⟩ | ⟨h01, _⟩
        · simp [s] at h02
        · rcases fin3Dag_walk_to_two (p₂.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) with
            h02 | ⟨_, h2⟩ | ⟨h01, _⟩
          · simp [s] at h02
          · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · congr 1; exact Subtype.ext (h1.trans h2.symm)
            · have hp1 : (p₁.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) = walk02_direct := h1
              have hp2 : (p₂.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) = walk02_via1 := h2
              dsimp only [encode] at heq; rw [hp1, hp2] at heq
              dsimp only [walk02_direct, walk02_via1, walk01, TauCeti.ArrowWalk.length] at heq
              norm_num at heq; cases heq
            · have hp1 : (p₁.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) = walk02_via1 := h1
              have hp2 : (p₂.1 : TauCeti.ArrowWalk fin3DagHom' 0 2) = walk02_direct := h2
              dsimp only [encode] at heq; rw [hp1, hp2] at heq
              dsimp only [walk02_direct, walk02_via1, walk01, TauCeti.ArrowWalk.length] at heq
              norm_num at heq; cases heq
            · congr 1; exact Subtype.ext (h1.trans h2.symm)
          · simp [s] at h01
        · simp [s] at h01
      · simp [encode] at heq; split_ifs at heq <;> simp at heq
      · simp [encode] at heq; split_ifs at heq <;> simp at heq
      · rcases fin3Dag_walk_to_one (p₁.1 : TauCeti.ArrowWalk fin3DagHom' 0 1) with
          h10 | ⟨_, hw1⟩
        · simp [s] at h10
        · rcases fin3Dag_walk_to_one (p₂.1 : TauCeti.ArrowWalk fin3DagHom' 0 1) with
            h20 | ⟨_, hw2⟩
          · simp [s] at h20
          · congr 1; exact Subtype.ext (hw1.trans hw2.symm)
    simpa using Fintype.card_le_of_injective encode hinj
  let R : P → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z - 1) ^ 2
  let D : A → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * f ^ 2 + (1 / 4 : ℝ) * f ^ 4
  have hR_cd : ∀ p : P, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a : A, ContDiff ℝ 2 (D a) := fun _ ↦
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  let arcSet := simplePathArcSet (Q := fin3DagHom') s t
  let F := networkFlowCost arcSet R D
  have hR_at : ∀ p : P, ContDiffAt ℝ 2 (R p) ((0 : EuclideanSpace ℝ P).ofLp p) :=
    fun p ↦ (hR_cd p).contDiffAt
  have hD_at : ∀ a : A, ContDiffAt ℝ 2 (D a)
      (arcFlow arcSet (0 : EuclideanSpace ℝ P).ofLp a) :=
    fun a ↦ (hD_cd a).contDiffAt
  have hpd : (hessianMatrix F 0).PosDef := posDef_hessianMatrix_networkFlowCost_of_path_pos
    hR_at hD_at (fun _ ↦ by dsimp [R]; rw [deriv2_shifted_quad]; norm_num)
    (fun _ ↦ by dsimp [D]; rw [deriv2_quartic]; positivity)
  have e01 : fin3DagHom' 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let kp₂ : P := ⟨1, by
    simp only [s, t, one_ne_zero, ↓reduceIte]
    exact TauCeti.SimplePath.single e01 (by decide)⟩
  have hgrad_ne : (∇ F 0).ofLp ≠ 0 := fun hg0 ↦ by
    have hkp2 : (∇ F 0).ofLp kp₂ = 0 := congr_fun hg0 kp₂
    have hgrad_kp2 : (∇ F 0).ofLp kp₂ = -1 := by
      rw [gradient_networkFlowCost_apply (fun p ↦ (hR_at p).differentiableAt (by norm_num))
        (fun a ↦ (hD_at a).differentiableAt (by norm_num)) kp₂]
      change deriv (R kp₂) ((0 : P → ℝ) kp₂) +
        ∑ a ∈ arcSet kp₂, deriv (D a) (arcFlow arcSet 0 a) = -1
      simp only [Pi.zero_apply, arcFlow_zero]; dsimp [R, D, arcSet]
      rw [deriv_shifted_quad, deriv_quartic]; simp
    linarith [hkp2, hgrad_kp2]
  rcases centralizedCgRun_eq_pureNewton_of_card_le hpd hcardP with ⟨hrCG, hnewtCG⟩
  rcases centralizedDiagPcgRun_invDiagHessianPrecond_eq_pureNewton_of_card_le hpd hcardP with
    ⟨hrPCG, hnewtPCG⟩
  have hy_eq : (centralizedDiagPcgRun (invDiagHessianPrecond arcSet R D 0) arcSet R D 0 3).y =
      (centralizedCgRun arcSet R D 0 3).y :=
    (hnewtPCG.eq_neg_inv_mulVec_of_posDef hpd).trans
      (hnewtCG.eq_neg_inv_mulVec_of_posDef hpd).symm
  have hy_ne : (centralizedCgRun arcSet R D 0 3).y ≠ 0 := fun hy0 ↦ hgrad_ne <| by
    have hsys := hnewtCG
    rwa [isPureNewtonDirection_iff, hy0, Matrix.mulVec_zero, eq_comm, neg_eq_zero] at hsys
  have hdesc : (∇ F 0).ofLp ⬝ᵥ (centralizedCgRun arcSet R D 0 3).y < 0 :=
    (centralizedCgRun_sharp_descent hpd hgrad_ne (by decide)).2.2.2
  exact ⟨fin3DagHom', instFintypeFin3DagHom', s, t, inferInstance, inferInstance,
    R, D, hR_cd, hD_cd, hpd, hrCG, hrPCG, hnewtCG, hy_eq, hy_ne, hdesc⟩

end ErrataAndWitnesses

end Papers.arxiv_1507_00702
