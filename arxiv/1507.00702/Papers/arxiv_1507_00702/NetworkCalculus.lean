module

public import PaperLib.Combinatorics.Network.MultiCommodity
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Network Flow Cost, Incidence Factorization, and Second-Order Graph Calculus

Formalization of the network objective, path–arc flow accumulation, incidence matrix, sparsity
parameter $T$, multi-commodity directed-graph (`TauCeti.SimplePath`) realization, pure Newton
system, and first- and second-order graph calculus for Dimitri P. Bertsekas, *Centralized and
Distributed Newton Methods for Network Optimization and Extensions* (`arXiv:1507.00702v1`).

## Main declarations

- **Flow accumulation, incidence matrix & sparsity $T$**: `arcFlow` (`arcFlow_def`,
  `arcFlow_eq_sum_ite`, `arcFlow_zero`, `arcFlow_add`, `arcFlow_neg`, `arcFlow_sub`, `arcFlow_smul`,
  `arcFlow_sum`, `arcFlow_single`, `arcFlow_nonneg`), `arcPathIncidence` (`arcPathIncidence_def`,
  `arcPathIncidence_apply`, `arcPathIncidence_mulVec`, `transpose_arcPathIncidence_mulVec`),
  `totalPathArcTraversal` (`totalPathArcTraversal_def`, `totalPathArcTraversal_eq_sum_card_filter`,
  `totalPathArcTraversal_eq_card_filter_ne_zero`, `totalPathArcTraversal_le_card_mul`).
- **Directed-graph (`TauCeti.SimplePath`) realization**: `instFintypeSimplePath`,
  `simplePathArcSet` (`simplePathArcSet_def`, `mem_simplePathArcSet_iff`, `card_simplePathArcSet`,
  `totalPathArcTraversal_simplePathArcSet`, `arcFlow_simplePathArcSet`).
- **Objectives & calculus**: `linearGainCost` (`linearGainCost_def`), `networkFlowCost`
  (`networkFlowCost_def`, `networkFlowCost_eq_linearGainCost`,
  `networkFlowCost_eq_linearGainCost_fun`), `hasGradientAt_linearGainCost`,
  `differentiableAt_linearGainCost`, `fderiv_linearGainCost_apply`, `gradient_linearGainCost_ofLp`,
  `gradient_linearGainCost_apply`, `hasGradientAt_networkFlowCost`,
  `differentiableAt_networkFlowCost`, `fderiv_networkFlowCost_apply`,
  `gradient_networkFlowCost_ofLp`, `gradient_networkFlowCost_apply`,
  `contDiffAt_two_linearGainCost`, `contDiffOn_two_linearGainCost`, `contDiff_two_linearGainCost`,
  `contDiffAt_two_networkFlowCost`, `contDiffOn_two_networkFlowCost`,
  `contDiff_two_networkFlowCost`, `hessianMatrix_linearGainCost_apply`,
  `hessianMatrix_linearGainCost`, `hessianMatrix_linearGainCost_diag`,
  `hessianMatrix_networkFlowCost_apply`, `hessianMatrix_networkFlowCost`,
  `hessianMatrix_networkFlowCost_of_contDiff`, `hessianMatrix_networkFlowCost_diag`,
  `half_quadForm_hessianMatrix_linearGainCost`, `half_quadForm_hessianMatrix_networkFlowCost`,
  `hasGradientAt_half_quadForm_of_isSymm`, `gradient_half_quadForm_of_isSymm`,
  `gradient_half_quadForm_hessianMatrix_linearGainCost`,
  `gradient_half_quadForm_hessianMatrix_networkFlowCost`,
  `hessianMatrix_linearGainCost_mulVec_apply`, `hessianMatrix_linearGainCost_mulVec`,
  `hessianMatrix_networkFlowCost_mulVec_apply`, `hessianMatrix_networkFlowCost_mulVec`.
- **Pure Newton direction, positive-(semi)definiteness & witness**: `IsPureNewtonDirection`
  (`isPureNewtonDirection_def`, `isPureNewtonDirection_iff`,
  `isPureNewtonDirection_neg_inv_mulVec_of_posDef`,
  `IsPureNewtonDirection.eq_neg_inv_mulVec_of_posDef`,
  `existsUnique_isPureNewtonDirection_of_posDef`), `posSemidef_hessianMatrix_linearGainCost`,
  `posDef_hessianMatrix_linearGainCost_of_path_pos`,
  `posDef_hessianMatrix_linearGainCost_of_arc_pos`, `posSemidef_hessianMatrix_networkFlowCost`,
  `posDef_hessianMatrix_networkFlowCost_of_path_pos`,
  `posDef_hessianMatrix_networkFlowCost_of_arc_pos`,
  `exists_fin3_multicommodity_networkFlowCost_newton_witness`.

## Source correspondence

Anchored to `Newton_for_Networks.tex` (`arXiv:1507.00702v1`):
- **Section 1, Eqs. (1.1)–(1.2) & sparsity $T$** (lines 101–116): `arcFlow`, `networkFlowCost`,
  `contDiff_two_networkFlowCost`, `simplePathArcSet`, `arcFlow_simplePathArcSet`,
  `IsPureNewtonDirection`, `existsUnique_isPureNewtonDirection_of_posDef`, `totalPathArcTraversal`,
  `totalPathArcTraversal_eq_sum_card_filter`, `totalPathArcTraversal_eq_card_filter_ne_zero`,
  `totalPathArcTraversal_le_card_mul`, `card_simplePathArcSet`,
  `totalPathArcTraversal_simplePathArcSet`.
- **Section 2(a)–(b), Eqs. (2.1)–(2.5)** (lines 128–153): `arcPathIncidence`,
  `arcPathIncidence_mulVec`, `transpose_arcPathIncidence_mulVec`, `gradient_networkFlowCost_apply`,
  `hessianMatrix_networkFlowCost`, `hessianMatrix_networkFlowCost_of_contDiff`,
  `hessianMatrix_networkFlowCost_diag`, `half_quadForm_hessianMatrix_networkFlowCost`,
  `gradient_half_quadForm_of_isSymm`, `gradient_half_quadForm_hessianMatrix_networkFlowCost`,
  `hessianMatrix_networkFlowCost_mulVec_apply`, `hessianMatrix_networkFlowCost_mulVec`.
- **Section 5(a)–(b), open domains & linear gains** (lines 225–230): pointwise `DifferentiableAt` /
  `ContDiffAt ℝ 2` formulations, `contDiffOn_two_linearGainCost`, `contDiffOn_two_networkFlowCost`,
  `linearGainCost`, `networkFlowCost_eq_linearGainCost`, `gradient_linearGainCost_ofLp`,
  `hessianMatrix_linearGainCost`, `hessianMatrix_linearGainCost_diag`,
  `half_quadForm_hessianMatrix_linearGainCost`, `hessianMatrix_linearGainCost_mulVec_apply`,
  `posSemidef_hessianMatrix_linearGainCost`, `posDef_hessianMatrix_linearGainCost_of_path_pos`,
  `posDef_hessianMatrix_linearGainCost_of_arc_pos`.
-/

@[expose] public section

namespace Papers.arxiv_1507_00702

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Path–Arc Flow Accumulation, Incidence Matrix, and Sparsity Count $T$ -/

section ArcFlow
variable {P A : Type*} [Fintype P]

/-- Accumulated flow on arc `a` induced by `x : P → ℝ` over paths with `a ∈ arcSet p`. -/
noncomputable def arcFlow (arcSet : P → Finset A) (x : P → ℝ) (a : A) : ℝ := by
  classical exact ∑ p ∈ Finset.univ.filter (fun p ↦ a ∈ arcSet p), x p
theorem arcFlow_def (arcSet : P → Finset A) (x : P → ℝ) (a : A) :
    arcFlow arcSet x a =
      (by classical exact ∑ p ∈ Finset.univ.filter (fun p ↦ a ∈ arcSet p), x p) := rfl

/-- Indicator-sum formula for `arcFlow` over all paths `p : P`. -/
theorem arcFlow_eq_sum_ite [DecidableEq A] (arcSet : P → Finset A) (x : P → ℝ) (a : A) :
    arcFlow arcSet x a = ∑ p : P, if a ∈ arcSet p then x p else 0 := by
  classical rw [arcFlow_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl

@[simp, grind =] theorem arcFlow_zero (arcSet : P → Finset A) : arcFlow arcSet 0 = 0 := by
  funext a; classical simp [arcFlow_def]
@[simp, grind =] theorem arcFlow_add (arcSet : P → Finset A) (x y : P → ℝ) :
    arcFlow arcSet (x + y) = arcFlow arcSet x + arcFlow arcSet y := by
  funext a; classical simp [arcFlow_def, Finset.sum_add_distrib]
@[simp, grind =] theorem arcFlow_neg (arcSet : P → Finset A) (x : P → ℝ) :
    arcFlow arcSet (-x) = -arcFlow arcSet x := by funext a; classical simp [arcFlow_def]
@[simp, grind =] theorem arcFlow_sub (arcSet : P → Finset A) (x y : P → ℝ) :
    arcFlow arcSet (x - y) = arcFlow arcSet x - arcFlow arcSet y := by
  funext a; classical simp [arcFlow_def, Finset.sum_sub_distrib]
@[simp, grind =] theorem arcFlow_smul (arcSet : P → Finset A) (c : ℝ) (x : P → ℝ) :
    arcFlow arcSet (c • x) = c • arcFlow arcSet x := by
  funext a; classical simp [arcFlow_def, Finset.mul_sum]

/-- Finite-sum linearity of `arcFlow`. -/
theorem arcFlow_sum {ι : Type*} (arcSet : P → Finset A) (s : Finset ι) (f : ι → P → ℝ) :
    arcFlow arcSet (∑ i ∈ s, f i) = ∑ i ∈ s, arcFlow arcSet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, arcFlow_add, ih]

/-- Arc flow induced by a single coordinate impulse `Pi.single p c`. -/
@[simp, grind =] theorem arcFlow_single [DecidableEq P] [DecidableEq A] (arcSet : P → Finset A)
    (p : P) (c : ℝ) (a : A) :
    arcFlow arcSet (Pi.single p c) a = if a ∈ arcSet p then c else 0 := by
  rw [arcFlow_eq_sum_ite, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Nonnegative path flows induce nonnegative accumulated arc flows on every arc. -/
theorem arcFlow_nonneg {arcSet : P → Finset A} {x : P → ℝ} (hx : ∀ p, 0 ≤ x p) (a : A) :
    0 ≤ arcFlow arcSet x a := by classical rw [arcFlow_def]; exact Finset.sum_nonneg fun p _ ↦ hx p

end ArcFlow

section IncidenceAndSparsity
variable {P A : Type*}

/-- Arc–path incidence matrix $E \in \mathbb{R}^{A \times P}$ with $1$ on $a \in A_p$ else $0$. -/
noncomputable def arcPathIncidence (arcSet : P → Finset A) : Matrix A P ℝ := by
  classical exact Matrix.of fun a p ↦ if a ∈ arcSet p then 1 else 0
theorem arcPathIncidence_def (arcSet : P → Finset A) : arcPathIncidence arcSet =
    (by classical exact Matrix.of fun a p ↦ if a ∈ arcSet p then 1 else 0) := rfl
@[simp, grind =] theorem arcPathIncidence_apply [DecidableEq A] (arcSet : P → Finset A)
    (a : A) (p : P) : arcPathIncidence arcSet a p = if a ∈ arcSet p then 1 else 0 := by
  classical rw [arcPathIncidence_def, Matrix.of_apply]; split_ifs <;> rfl

/-- Multiplying the arc–path incidence matrix by a path vector accumulates arc flows. -/
@[simp, grind =] theorem arcPathIncidence_mulVec [Fintype P] (arcSet : P → Finset A) (x : P → ℝ) :
    arcPathIncidence arcSet *ᵥ x = arcFlow arcSet x := by
  classical ext a; simp [Matrix.mulVec, dotProduct, arcPathIncidence_apply, arcFlow_eq_sum_ite]

/-- Multiplying `(arcPathIncidence arcSet)ᵀ` by an arc vector sums arc values along each path. -/
@[simp, grind =] theorem transpose_arcPathIncidence_mulVec [Fintype A] (arcSet : P → Finset A)
    (u : A → ℝ) : (arcPathIncidence arcSet)ᵀ *ᵥ u = fun p ↦ ∑ a ∈ arcSet p, u a := by
  classical ext p; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, arcPathIncidence_apply]

/-- Sparsity parameter $T = \sum_{p \in P} |A_p|$: total number of path–arc traversals. -/
def totalPathArcTraversal [Fintype P] (arcSet : P → Finset A) : ℕ := ∑ p : P, (arcSet p).card
theorem totalPathArcTraversal_def [Fintype P] (arcSet : P → Finset A) :
    totalPathArcTraversal arcSet = ∑ p : P, (arcSet p).card := rfl

/-- Double-counting identity expressing `totalPathArcTraversal` by summing path counts over arcs. -/
theorem totalPathArcTraversal_eq_sum_card_filter [Fintype P] [Fintype A] [DecidableEq A]
    (arcSet : P → Finset A) :
    totalPathArcTraversal arcSet = ∑ a : A, (Finset.univ.filter (fun p : P ↦ a ∈ arcSet p)).card :=
  by
  rw [totalPathArcTraversal_def]
  have hcard_p : ∀ p : P, (arcSet p).card = ∑ a : A, if a ∈ arcSet p then 1 else 0 := fun p ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_eq_sum_ones]
  simp_rw [hcard_p]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

/-- Sparsity identity equating `totalPathArcTraversal` with the nnz of `arcPathIncidence arcSet`. -/
theorem totalPathArcTraversal_eq_card_filter_ne_zero [Fintype P] [Fintype A]
    (arcSet : P → Finset A)
    [DecidablePred fun ap : A × P ↦ arcPathIncidence arcSet ap.1 ap.2 ≠ 0] :
    totalPathArcTraversal arcSet =
      (Finset.univ.filter (fun ap : A × P ↦ arcPathIncidence arcSet ap.1 ap.2 ≠ 0)).card := by
  classical
  rw [totalPathArcTraversal_eq_sum_card_filter]
  have hiff : ∀ ap : A × P, arcPathIncidence arcSet ap.1 ap.2 ≠ 0 ↔ ap.1 ∈ arcSet ap.2 := fun ap ↦
    by rw [arcPathIncidence_apply]; split_ifs with h <;> simp [h]
  have hfilter :
      (Finset.univ.filter (fun ap : A × P ↦ arcPathIncidence arcSet ap.1 ap.2 ≠ 0)).card =
        (Finset.univ.filter (fun ap : A × P ↦ ap.1 ∈ arcSet ap.2)).card := by
    congr 1; ext ap; simp only [Finset.mem_filter, hiff]
  rw [hfilter, Finset.card_eq_sum_ones, ← Finset.univ_product_univ, Finset.sum_filter,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

/-- Upper bound `totalPathArcTraversal arcSet ≤ |A| * |P|`. -/
theorem totalPathArcTraversal_le_card_mul [Fintype P] [Fintype A] (arcSet : P → Finset A) :
    totalPathArcTraversal arcSet ≤ Fintype.card A * Fintype.card P := by
  rw [totalPathArcTraversal_def, mul_comm]
  exact (Finset.sum_le_sum fun p _ ↦ Finset.card_le_univ (arcSet p)).trans (by simp)

end IncidenceAndSparsity

/-! ### 2. Concrete Multi-Commodity Directed-Graph (`TauCeti.SimplePath`) Realization -/

section SimplePathBridge
variable {V : Type*} {Q : V → V → Type*} {ι : Type*}

/-- Noncomputable `Fintype` instance on simple directed paths in a finite arrow family. -/
noncomputable scoped instance instFintypeSimplePath [Finite V] [∀ u v, Finite (Q u v)] (s t : V) :
    Fintype (TauCeti.SimplePath Q s t) := Fintype.ofFinite (TauCeti.SimplePath Q s t)

/-- Set of directed arcs `(u, v, e)` traversed by a commodity-indexed simple directed path. -/
noncomputable def simplePathArcSet (s t : ι → V)
    (kp : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) : Finset (Σ u v : V, Q u v) := by
  classical exact kp.2.1.arrows.toFinset
theorem simplePathArcSet_def (s t : ι → V) (kp : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) :
    simplePathArcSet s t kp = (by classical exact kp.2.1.arrows.toFinset) := rfl
@[simp, grind =] theorem mem_simplePathArcSet_iff (s t : ι → V)
    (kp : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) (a : Σ u v : V, Q u v) :
    a ∈ simplePathArcSet s t kp ↔ a ∈ kp.2.1.arrows := by classical simp [simplePathArcSet_def]

/-- Because a simple path repeats no arc, `(simplePathArcSet s t kp).card = kp.2.1.length`. -/
@[simp, grind =] theorem card_simplePathArcSet (s t : ι → V)
    (kp : Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) :
    (simplePathArcSet s t kp).card = kp.2.1.length := by
  classical rw [simplePathArcSet_def, List.toFinset_card_of_nodup kp.2.2.nodup_arrows,
    TauCeti.ArrowWalk.length_arrows]

/-- For multi-commodity simple paths, `totalPathArcTraversal` equals the sum of path lengths. -/
theorem totalPathArcTraversal_simplePathArcSet [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    (s t : ι → V) : totalPathArcTraversal (simplePathArcSet (Q := Q) s t) =
      ∑ kp : (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)), kp.2.1.length := by
  simp [totalPathArcTraversal_def]

/-- Exact bridge identifying `arcFlow (simplePathArcSet s t)` with
`TauCeti.totalArcFlow (TauCeti.pathFlowToArc x)`. -/
theorem arcFlow_simplePathArcSet [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι]
    (s t : ι → V) (x : ∀ k : ι, TauCeti.SimplePath Q (s k) (t k) → ℝ) {u v : V} (e : Q u v) :
    arcFlow (simplePathArcSet s t) (fun kp ↦ x kp.1 kp.2) ⟨u, v, e⟩ =
      TauCeti.totalArcFlow (TauCeti.pathFlowToArc x) e := by
  classical
  rw [arcFlow_eq_sum_ite, TauCeti.totalArcFlow_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.pathFlowToArc_apply_eq_sum_filter]
  have huniv : TauCeti.simplePathFinset Q (s k) (t k) = Finset.univ := by ext p; simp
  rw [huniv, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [mem_simplePathArcSet_iff]

end SimplePathBridge

/-! ### 3. Network Flow Cost and General Linear-Gain Objective -/

section CostDefs
variable {P A : Type*} [Fintype P] [Fintype A]

/-- General linear-gain objective $F(x) = \sum_p R_p(x_p) + \sum_a D_a((E x)_a)$ on
`EuclideanSpace ℝ P`. -/
def linearGainCost (E : Matrix A P ℝ) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) : ℝ := (∑ p : P, R p (x.ofLp p)) + ∑ a : A, D a ((E *ᵥ x.ofLp) a)
theorem linearGainCost_def (E : Matrix A P ℝ) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) :
    linearGainCost E R D x = (∑ p : P, R p (x.ofLp p)) + ∑ a : A, D a ((E *ᵥ x.ofLp) a) := rfl

/-- Separable path-plus-arc network flow cost $F(x) = \sum_p R_p(x_p) + \sum_a D_a(f_a)$. -/
noncomputable def networkFlowCost (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) : ℝ :=
  (∑ p : P, R p (x.ofLp p)) + ∑ a : A, D a (arcFlow arcSet x.ofLp a)
theorem networkFlowCost_def (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) : networkFlowCost arcSet R D x =
      (∑ p : P, R p (x.ofLp p)) + ∑ a : A, D a (arcFlow arcSet x.ofLp a) := rfl

/-- `networkFlowCost` is `linearGainCost` specialized to `arcPathIncidence arcSet`. -/
theorem networkFlowCost_eq_linearGainCost (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) :
    networkFlowCost arcSet R D x = linearGainCost (arcPathIncidence arcSet) R D x := by
  simp [networkFlowCost_def, linearGainCost_def, arcPathIncidence_mulVec]

/-- Function-level identity `networkFlowCost arcSet R D = linearGainCost (arcPathIncidence ...)`. -/
theorem networkFlowCost_eq_linearGainCost_fun (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) : networkFlowCost arcSet R D = linearGainCost (arcPathIncidence arcSet) R D :=
  funext (networkFlowCost_eq_linearGainCost arcSet R D)
end CostDefs

/-! ### 4. First- and Second-Order Calculus, Hessian Factorization, and Graph Products -/

section CalculusHelpers
private noncomputable def coordCLM {P : Type*} (p : P) : EuclideanSpace ℝ P →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) p).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : P ↦ ℝ)).toContinuousLinearMap
private lemma coordCLM_apply {P : Type*} (p : P) (x : EuclideanSpace ℝ P) :
    coordCLM p x = x.ofLp p := rfl
private noncomputable def rowCLM {P A : Type*} [Fintype P] (E : Matrix A P ℝ) (a : A) :
    EuclideanSpace ℝ P →L[ℝ] ℝ := ∑ p : P, E a p • coordCLM p
private lemma rowCLM_apply {P A : Type*} [Fintype P] (E : Matrix A P ℝ) (a : A)
    (x : EuclideanSpace ℝ P) : rowCLM E a x = (E *ᵥ x.ofLp) a := by
  simp [rowCLM, coordCLM_apply, Matrix.mulVec, dotProduct]
private lemma inner_eq_dotProduct {P : Type*} [Fintype P] (u v : EuclideanSpace ℝ P) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm (v.ofLp p) (u.ofLp p)
private lemma differentiableAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {z : ℝ}
    (hg : ContDiffAt ℝ 2 g z) : DifferentiableAt ℝ (deriv g) z :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp z
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
end CalculusHelpers

section FirstOrderCalculus
variable {P A : Type*} [Fintype P] [Fintype A] {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}

/-- Pointwise gradient formula for `linearGainCost E R D` at `x` under local differentiability. -/
theorem hasGradientAt_linearGainCost {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) ((E *ᵥ x.ofLp) a)) :
    HasGradientAt (linearGainCost E R D)
      (WithLp.toLp 2
        ((fun p ↦ deriv (R p) (x.ofLp p)) + Eᵀ *ᵥ (fun a ↦ deriv (D a) ((E *ᵥ x.ofLp) a)))) x := by
  have hp : ∀ p : P, HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ R p (y.ofLp p))
      (deriv (R p) (x.ofLp p) • coordCLM p) x := fun p ↦
    (hR p).hasDerivAt.comp_hasFDerivAt x (coordCLM p).hasFDerivAt
  have ha : ∀ a : A, HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ D a ((E *ᵥ y.ofLp) a))
      (deriv (D a) ((E *ᵥ x.ofLp) a) • rowCLM E a) x := fun a ↦ by
    have hrow : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ (E *ᵥ y.ofLp) a) (rowCLM E a) x := by
      simpa only [← rowCLM_apply] using (rowCLM E a).hasFDerivAt
    exact (hD a).hasDerivAt.comp_hasFDerivAt x hrow
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.fun_sum fun p _ ↦ hp p).fun_add
    (HasFDerivAt.fun_sum fun a _ ↦ ha a)).congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, coordCLM_apply, rowCLM_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, inner_eq_dotProduct, add_dotProduct]
  congr 1; rw [WithLp.ofLp_toLp, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; rfl

/-- Pointwise differentiability of `linearGainCost E R D` at `x`. -/
theorem differentiableAt_linearGainCost {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) ((E *ᵥ x.ofLp) a)) :
    DifferentiableAt ℝ (linearGainCost E R D) x :=
  (hasGradientAt_linearGainCost hR hD).differentiableAt

/-- Directional Fréchet derivative formula for `linearGainCost E R D` at `x`. -/
theorem fderiv_linearGainCost_apply {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) ((E *ᵥ x.ofLp) a)) (v : EuclideanSpace ℝ P) :
    fderiv ℝ (linearGainCost E R D) x v = (∑ p : P, deriv (R p) (x.ofLp p) * v.ofLp p) +
      ∑ a : A, deriv (D a) ((E *ᵥ x.ofLp) a) * (E *ᵥ v.ofLp) a := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_linearGainCost hR hD)).fderiv,
    InnerProductSpace.toDual_apply_apply, inner_eq_dotProduct, WithLp.ofLp_toLp, add_dotProduct]
  congr 1; rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; rfl

/-- Coordinate vector of the Euclidean gradient `∇ (linearGainCost E R D) x`. -/
theorem gradient_linearGainCost_ofLp {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) ((E *ᵥ x.ofLp) a)) :
    (∇ (linearGainCost E R D) x).ofLp =
      (fun p ↦ deriv (R p) (x.ofLp p)) + Eᵀ *ᵥ (fun a ↦ deriv (D a) ((E *ᵥ x.ofLp) a)) := by
  rw [(hasGradientAt_linearGainCost hR hD).gradient]

/-- Componentwise gradient formula for `linearGainCost E R D` at path `p`. -/
theorem gradient_linearGainCost_apply {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) ((E *ᵥ x.ofLp) a)) (p : P) :
    (∇ (linearGainCost E R D) x).ofLp p =
      deriv (R p) (x.ofLp p) + ∑ a : A, E a p * deriv (D a) ((E *ᵥ x.ofLp) a) := by
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
    congr_fun (gradient_linearGainCost_ofLp hR hD) p

/-- Pointwise gradient formula for `networkFlowCost arcSet R D` at `x`. -/
theorem hasGradientAt_networkFlowCost {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) :
    HasGradientAt (networkFlowCost arcSet R D) (WithLp.toLp 2 ((fun p ↦ deriv (R p) (x.ofLp p)) +
      fun p ↦ ∑ a ∈ arcSet p, deriv (D a) (arcFlow arcSet x.ofLp a))) x := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  simpa only [arcPathIncidence_mulVec, transpose_arcPathIncidence_mulVec] using
    hasGradientAt_linearGainCost (E := arcPathIncidence arcSet) hR
      fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a

/-- Pointwise differentiability of `networkFlowCost arcSet R D` at `x`. -/
theorem differentiableAt_networkFlowCost {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) :
    DifferentiableAt ℝ (networkFlowCost arcSet R D) x :=
  (hasGradientAt_networkFlowCost hR hD).differentiableAt

/-- Directional Fréchet derivative formula for `networkFlowCost arcSet R D` at `x`. -/
theorem fderiv_networkFlowCost_apply {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) (v : EuclideanSpace ℝ P) :
    fderiv ℝ (networkFlowCost arcSet R D) x v = (∑ p : P, deriv (R p) (x.ofLp p) * v.ofLp p) +
      ∑ a : A, deriv (D a) (arcFlow arcSet x.ofLp a) * arcFlow arcSet v.ofLp a := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  simpa only [arcPathIncidence_mulVec] using fderiv_linearGainCost_apply
    (E := arcPathIncidence arcSet) hR (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) v

/-- Coordinate vector of the Euclidean gradient `∇ (networkFlowCost arcSet R D) x`. -/
theorem gradient_networkFlowCost_ofLp {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) :
    (∇ (networkFlowCost arcSet R D) x).ofLp = (fun p ↦ deriv (R p) (x.ofLp p)) +
      fun p ↦ ∑ a ∈ arcSet p, deriv (D a) (arcFlow arcSet x.ofLp a) := by
  rw [(hasGradientAt_networkFlowCost hR hD).gradient]

/-- Path-wise gradient accumulation $g_p = R_p'(x_p) + \sum_{a \in A_p} D_a'(f_a)$ for
`networkFlowCost`. -/
theorem gradient_networkFlowCost_apply {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) (p : P) :
    (∇ (networkFlowCost arcSet R D) x).ofLp p =
      deriv (R p) (x.ofLp p) + ∑ a ∈ arcSet p, deriv (D a) (arcFlow arcSet x.ofLp a) :=
  congr_fun (gradient_networkFlowCost_ofLp hR hD) p

end FirstOrderCalculus

section SecondOrderSmoothness
variable {P A : Type*} [Fintype P] [Fintype A] {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}

/-- Pointwise $C^2$ regularity of `linearGainCost E R D` at `x`. -/
theorem contDiffAt_two_linearGainCost {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) :
    ContDiffAt ℝ 2 (linearGainCost E R D) x := by
  have hp : ∀ p ∈ (Finset.univ : Finset P),
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ P ↦ R p (y.ofLp p)) x := fun p _ ↦
    (hR p).comp x (coordCLM p).contDiff.contDiffAt
  have ha : ∀ a ∈ (Finset.univ : Finset A),
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ P ↦ D a ((E *ᵥ y.ofLp) a)) x := fun a _ ↦ by
    have hrow : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ P ↦ (E *ᵥ y.ofLp) a) x := by
      simpa only [← rowCLM_apply] using (rowCLM E a).contDiff.contDiffAt
    exact (hD a).comp x hrow
  exact (ContDiffAt.sum hp).add (ContDiffAt.sum ha)

/-- Subset / open-domain $C^2$ regularity of `linearGainCost E R D` on `U`. -/
theorem contDiffOn_two_linearGainCost {E : Matrix A P ℝ} {U : Set (EuclideanSpace ℝ P)}
    (hR : ∀ x ∈ U, ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ x ∈ U, ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) :
    ContDiffOn ℝ 2 (linearGainCost E R D) U := fun x hx ↦
  (contDiffAt_two_linearGainCost (hR x hx) (hD x hx)).contDiffWithinAt

/-- Global $C^2$ regularity of `linearGainCost E R D`. -/
theorem contDiff_two_linearGainCost {E : Matrix A P ℝ}
    (hR : ∀ p, ContDiff ℝ 2 (R p)) (hD : ∀ a, ContDiff ℝ 2 (D a)) :
    ContDiff ℝ 2 (linearGainCost E R D) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_two_linearGainCost (fun p ↦ (hR p).contDiffAt) (fun a ↦ (hD a).contDiffAt)

/-- Pointwise $C^2$ regularity of `networkFlowCost arcSet R D` at `x`. -/
theorem contDiffAt_two_networkFlowCost {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) :
    ContDiffAt ℝ 2 (networkFlowCost arcSet R D) x := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  exact contDiffAt_two_linearGainCost (E := arcPathIncidence arcSet) hR
    fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a

/-- Subset / open-domain $C^2$ regularity of `networkFlowCost arcSet R D` on `U`. -/
theorem contDiffOn_two_networkFlowCost {arcSet : P → Finset A} {U : Set (EuclideanSpace ℝ P)}
    (hR : ∀ x ∈ U, ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ x ∈ U, ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) :
    ContDiffOn ℝ 2 (networkFlowCost arcSet R D) U := fun x hx ↦
  (contDiffAt_two_networkFlowCost (hR x hx) (hD x hx)).contDiffWithinAt

/-- Global $C^2$ regularity of `networkFlowCost arcSet R D`. -/
theorem contDiff_two_networkFlowCost {arcSet : P → Finset A}
    (hR : ∀ p, ContDiff ℝ 2 (R p)) (hD : ∀ a, ContDiff ℝ 2 (D a)) :
    ContDiff ℝ 2 (networkFlowCost arcSet R D) := by
  rw [networkFlowCost_eq_linearGainCost_fun]; exact contDiff_two_linearGainCost hR hD

end SecondOrderSmoothness

section SymmetricQuadForm
variable {P : Type*} [Fintype P]

/-- For any symmetric matrix `H`, `v ↦ (1 / 2) * (v ⬝ᵥ (H *ᵥ v))` on `EuclideanSpace ℝ P` has
gradient `H *ᵥ v` at `v`. -/
theorem hasGradientAt_half_quadForm_of_isSymm {H : Matrix P P ℝ} (hH : H.IsSymm)
    (v : EuclideanSpace ℝ P) :
    HasGradientAt (fun u : EuclideanSpace ℝ P ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)))
      (WithLp.toLp 2 (H *ᵥ v.ofLp)) v := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : P ↦ ℝ)).toLinearEquiv
  let T : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P :=
    (e.symm.toLinearMap.comp ((Matrix.mulVecLin H).comp e.toLinearMap)).toContinuousLinearMap
  have hT : ∀ u : EuclideanSpace ℝ P, (T u).ofLp = H *ᵥ u.ofLp := fun _ ↦ rfl
  have hquad : (fun u : EuclideanSpace ℝ P ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp))) =
      fun u : EuclideanSpace ℝ P ↦ (1 / 2 : ℝ) * ⟪u, T u⟫_ℝ := by
    ext u; congr 1; rw [inner_eq_dotProduct, hT]
  rw [hquad, hasGradientAt_iff_hasFDerivAt]
  have hbil := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ P)).hasFDerivAt (v, T v)
  have hinner := (hbil.comp v ((hasFDerivAt_id v).prodMk T.hasFDerivAt)).const_mul (1 / 2 : ℝ)
  refine hinner.congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  change (1 / 2 : ℝ) * (⟪v, T h⟫_ℝ + ⟪h, T v⟫_ℝ) = ⟪WithLp.toLp 2 (H *ᵥ v.ofLp), h⟫_ℝ
  have hsymm : ⟪v, T h⟫_ℝ = ⟪WithLp.toLp 2 (H *ᵥ v.ofLp), h⟫_ℝ := by
    rw [inner_eq_dotProduct, hT, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq,
      inner_eq_dotProduct, WithLp.ofLp_toLp]
  have hcomm : ⟪h, T v⟫_ℝ = ⟪WithLp.toLp 2 (H *ᵥ v.ofLp), h⟫_ℝ := by rw [real_inner_comm]; rfl
  rw [hsymm, hcomm]; ring

/-- Gradient identity `(∇ (v ↦ (1 / 2) * vᵀ H v) v).ofLp = H *ᵥ v.ofLp` for symmetric `H`. -/
theorem gradient_half_quadForm_of_isSymm {H : Matrix P P ℝ} (hH : H.IsSymm)
    (v : EuclideanSpace ℝ P) :
    (∇ (fun u : EuclideanSpace ℝ P ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp))) v).ofLp =
      H *ᵥ v.ofLp := by
  rw [(hasGradientAt_half_quadForm_of_isSymm hH v).gradient]

end SymmetricQuadForm

section HessianAndQuadForm
variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P] {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}

/-- Entrywise Hessian formula for `linearGainCost E R D` at `(j, k)` under local $C^2$ regularity.
-/
theorem hessianMatrix_linearGainCost_apply {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (j k : P) :
    hessianMatrix (linearGainCost E R D) x j k =
      (if j = k then deriv (deriv (R j)) (x.ofLp j) else 0) +
        ∑ a : A, E a j * deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) * E a k := by
  have hF2 : ContDiffAt ℝ 2 (linearGainCost E R D) x := contDiffAt_two_linearGainCost hR hD
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ (linearGainCost E R D)) x :=
    ((hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [hessianMatrix_eq_fderiv_gradient hdiff_fderiv j k]
  have hdiff_grad : DifferentiableAt ℝ (∇ (linearGainCost E R D)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P)).symm.toContinuousLinearMap.differentiableAt
      |>.comp x hdiff_fderiv
  have hcomp : (fderiv ℝ (∇ (linearGainCost E R D)) x (EuclideanSpace.single j (1 : ℝ))).ofLp k =
      fderiv ℝ (fun y : EuclideanSpace ℝ P ↦ (∇ (linearGainCost E R D) y).ofLp k) x
        (EuclideanSpace.single j (1 : ℝ)) :=
    (DFunLike.congr_fun ((coordCLM k).hasFDerivAt.comp x hdiff_grad.hasFDerivAt).fderiv
      (EuclideanSpace.single j (1 : ℝ))).symm
  rw [hcomp]
  have hevR : ∀ᶠ y in 𝓝 x, ∀ p : P, DifferentiableAt ℝ (R p) (y.ofLp p) :=
    Filter.eventually_all.2 fun p ↦ ((coordCLM p).continuous.tendsto x).eventually
      (((hR p).eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hevD : ∀ᶠ y in 𝓝 x, ∀ a : A, DifferentiableAt ℝ (D a) ((E *ᵥ y.ofLp) a) :=
    Filter.eventually_all.2 fun a ↦ by
      have hcont : Continuous (fun y : EuclideanSpace ℝ P ↦ (E *ᵥ y.ofLp) a) := by
        simpa only [← rowCLM_apply] using (rowCLM E a).continuous
      exact (hcont.tendsto x).eventually
        (((hD a).eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have heq : (fun y : EuclideanSpace ℝ P ↦ (∇ (linearGainCost E R D) y).ofLp k) =ᶠ[𝓝 x]
      fun y ↦ deriv (R k) (y.ofLp k) + ∑ a : A, E a k * deriv (D a) ((E *ᵥ y.ofLp) a) := by
    filter_upwards [hevR, hevD] with y hyR hyD using gradient_linearGainCost_apply hyR hyD k
  rw [heq.fderiv_eq]
  have hdRk : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ deriv (R k) (y.ofLp k))
      (deriv (deriv (R k)) (x.ofLp k) • coordCLM k) x := by
    simpa only [Function.comp_def, coordCLM_apply] using
      (differentiableAt_deriv_of_contDiffAt_two (hR k)).hasDerivAt.comp_hasFDerivAt x
        (coordCLM k).hasFDerivAt
  have hdDa : ∀ a : A, HasFDerivAt
      (fun y : EuclideanSpace ℝ P ↦ E a k * deriv (D a) ((E *ᵥ y.ofLp) a))
      (E a k • (deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) • rowCLM E a)) x := fun a ↦ by
    have hrow : HasFDerivAt (fun y : EuclideanSpace ℝ P ↦ (E *ᵥ y.ofLp) a) (rowCLM E a) x := by
      simpa only [← rowCLM_apply] using (rowCLM E a).hasFDerivAt
    exact ((differentiableAt_deriv_of_contDiffAt_two (hD a)).hasDerivAt.comp_hasFDerivAt x
      hrow).const_mul (E a k)
  rw [(hdRk.fun_add (HasFDerivAt.fun_sum fun a _ ↦ hdDa a)).fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, coordCLM_apply, rowCLM_apply,
    smul_eq_mul]; congr 1
  · by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hej : (E *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) a = E a j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro p _ hpj; simp [hpj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hej]; ring

/-- Matrix factorization $\nabla^2 F(x) = \nabla^2 R(x) + E^\top \nabla^2 D(E x) E$ for
`linearGainCost E R D`. -/
theorem hessianMatrix_linearGainCost [DecidableEq A] {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) :
    hessianMatrix (linearGainCost E R D) x =
      Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
        Eᵀ * Matrix.diagonal (fun a ↦ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a)) * E := by
  ext j k; rw [hessianMatrix_linearGainCost_apply hR hD j k, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.mul_apply]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Diagonal Hessian entry $H_{pp} = R_p''(x_p) + \sum_{a \in A} E_{ap}^2 D_a''((E x)_a)$ for
`linearGainCost`. -/
theorem hessianMatrix_linearGainCost_diag {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (p : P) :
    hessianMatrix (linearGainCost E R D) x p p =
      deriv (deriv (R p)) (x.ofLp p) +
        ∑ a : A, (E a p) ^ 2 * deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) := by
  rw [hessianMatrix_linearGainCost_apply hR hD p p]; simp only [↓reduceIte]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Entrywise Hessian formula for `networkFlowCost arcSet R D` at `(j, k)`. -/
theorem hessianMatrix_networkFlowCost_apply [DecidableEq A] {arcSet : P → Finset A}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (j k : P) :
    hessianMatrix (networkFlowCost arcSet R D) x j k =
      (if j = k then deriv (deriv (R j)) (x.ofLp j) else 0) +
        ∑ a ∈ arcSet j,
          if a ∈ arcSet k then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0 := by
  rw [networkFlowCost_eq_linearGainCost_fun,
    hessianMatrix_linearGainCost_apply (E := arcPathIncidence arcSet) hR
      (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) j k]; congr 1
  simp only [arcPathIncidence_apply, arcPathIncidence_mulVec]
  have hterm : ∀ a : A,
      (if a ∈ arcSet j then (1 : ℝ) else 0) * deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) *
          (if a ∈ arcSet k then 1 else 0) =
        if a ∈ arcSet j then
          (if a ∈ arcSet k then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0) else 0 :=
    fun a ↦ by split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Network Hessian factorization $\nabla^2 F(x) = \nabla^2 R(x) + E^\top \nabla^2 D(f) E$. -/
theorem hessianMatrix_networkFlowCost [DecidableEq A] {arcSet : P → Finset A}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) :
    hessianMatrix (networkFlowCost arcSet R D) x =
      Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
        (arcPathIncidence arcSet)ᵀ *
          Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
          arcPathIncidence arcSet := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  simpa only [arcPathIncidence_mulVec] using hessianMatrix_linearGainCost
    (E := arcPathIncidence arcSet) hR fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a

/-- Global $C^2$ specialization of `hessianMatrix_networkFlowCost`. -/
theorem hessianMatrix_networkFlowCost_of_contDiff [DecidableEq A] {arcSet : P → Finset A}
    (hR : ∀ p, ContDiff ℝ 2 (R p)) (hD : ∀ a, ContDiff ℝ 2 (D a)) (x : EuclideanSpace ℝ P) :
    hessianMatrix (networkFlowCost arcSet R D) x =
      Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p)) +
        (arcPathIncidence arcSet)ᵀ *
          Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
          arcPathIncidence arcSet :=
  hessianMatrix_networkFlowCost (fun p ↦ (hR p).contDiffAt) (fun a ↦ (hD a).contDiffAt)

/-- Diagonal Hessian accumulation $H_{pp} = R_p''(x_p) + \sum_{a \in A_p} D_a''(f_a)$ for
`networkFlowCost`, without `DecidableEq A`. -/
theorem hessianMatrix_networkFlowCost_diag {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (p : P) :
    hessianMatrix (networkFlowCost arcSet R D) x p p =
      deriv (deriv (R p)) (x.ofLp p) +
        ∑ a ∈ arcSet p, deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) := by
  classical
  rw [networkFlowCost_eq_linearGainCost_fun,
    hessianMatrix_linearGainCost_diag (E := arcPathIncidence arcSet) hR
      (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) p]; congr 1
  simp only [arcPathIncidence_apply, arcPathIncidence_mulVec]
  have hsq : ∀ a : A, (if a ∈ arcSet p then (1 : ℝ) else 0) ^ 2 *
      deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) =
        if a ∈ arcSet p then deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) else 0 :=
    fun _ ↦ by split_ifs <;> ring
  simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Half-Hessian quadratic form identity for `linearGainCost E R D`. -/
theorem half_quadForm_hessianMatrix_linearGainCost {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (v : P → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (hessianMatrix (linearGainCost E R D) x *ᵥ v)) =
      (1 / 2 : ℝ) * (∑ p : P, deriv (deriv (R p)) (x.ofLp p) * (v p) ^ 2) +
        (1 / 2 : ℝ) * (∑ a : A, deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) * ((E *ᵥ v) a) ^ 2) := by
  classical
  rw [hessianMatrix_linearGainCost hR hD, Matrix.add_mulVec, dotProduct_add, mul_add]; congr 2
  · simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Graph-based half-Hessian quadratic form identity for `networkFlowCost`. -/
theorem half_quadForm_hessianMatrix_networkFlowCost {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (v : P → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v)) =
      (1 / 2 : ℝ) * (∑ p : P, deriv (deriv (R p)) (x.ofLp p) * (v p) ^ 2) +
        (1 / 2 : ℝ) *
          (∑ a : A, deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) * (arcFlow arcSet v a) ^ 2) := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  simpa only [arcPathIncidence_mulVec] using half_quadForm_hessianMatrix_linearGainCost
    (E := arcPathIncidence arcSet) hR
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) v

/-- `H *ᵥ v` for `linearGainCost` equals the Euclidean gradient of `v ↦ (1 / 2) * vᵀ H v`. -/
theorem gradient_half_quadForm_hessianMatrix_linearGainCost {E : Matrix A P ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (v : EuclideanSpace ℝ P) :
    (∇ (fun u : EuclideanSpace ℝ P ↦
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (hessianMatrix (linearGainCost E R D) x *ᵥ u.ofLp))) v).ofLp =
      hessianMatrix (linearGainCost E R D) x *ᵥ v.ofLp :=
  gradient_half_quadForm_of_isSymm (hessianMatrix_isSymm (contDiffAt_two_linearGainCost hR hD)) v

/-- `H *ᵥ v` for `networkFlowCost` equals the Euclidean gradient of `v ↦ (1 / 2) * vᵀ H v`. -/
theorem gradient_half_quadForm_hessianMatrix_networkFlowCost {arcSet : P → Finset A}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (v : EuclideanSpace ℝ P) :
    (∇ (fun u : EuclideanSpace ℝ P ↦
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ u.ofLp))) v).ofLp =
      hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v.ofLp :=
  gradient_half_quadForm_of_isSymm (hessianMatrix_isSymm (contDiffAt_two_networkFlowCost hR hD)) v

/-- Componentwise Hessian matrix-vector product for `linearGainCost`, without `DecidableEq A`. -/
theorem hessianMatrix_linearGainCost_mulVec_apply {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (v : P → ℝ) (p : P) :
    (hessianMatrix (linearGainCost E R D) x *ᵥ v) p =
      deriv (deriv (R p)) (x.ofLp p) * v p +
        ∑ a : A, E a p * (deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) * (E *ᵥ v) a) := by
  classical
  rw [hessianMatrix_linearGainCost hR hD, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; congr 1
  have hd : Matrix.diagonal (fun a ↦ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a)) *ᵥ (E *ᵥ v) =
      fun a ↦ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) * (E *ᵥ v) a :=
    funext fun a ↦ Matrix.mulVec_diagonal _ _ a
  rw [hd]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Vector-level Hessian matrix-vector product formula for `linearGainCost E R D`. -/
theorem hessianMatrix_linearGainCost_mulVec {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a)) (v : P → ℝ) :
    hessianMatrix (linearGainCost E R D) x *ᵥ v =
      (fun p ↦ deriv (deriv (R p)) (x.ofLp p) * v p) +
        Eᵀ *ᵥ (fun a ↦ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a) * (E *ᵥ v) a) :=
  funext (hessianMatrix_linearGainCost_mulVec_apply hR hD v)

/-- Graph-based Hessian matrix-vector product $w_p = R_p'' v_p + \sum_{a \in A_p} D_a'' f_{a,v}$
for `networkFlowCost`, without `DecidableEq A`. -/
theorem hessianMatrix_networkFlowCost_mulVec_apply {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (v : P → ℝ) (p : P) :
    (hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v) p =
      deriv (deriv (R p)) (x.ofLp p) * v p +
        ∑ a ∈ arcSet p, deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) * arcFlow arcSet v a := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  have hp := congr_fun (hessianMatrix_linearGainCost_mulVec (E := arcPathIncidence arcSet) hR
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) v) p
  simpa only [arcPathIncidence_mulVec, transpose_arcPathIncidence_mulVec, Pi.add_apply] using hp

/-- Vector-level Hessian matrix-vector product formula for `networkFlowCost arcSet R D`. -/
theorem hessianMatrix_networkFlowCost_mulVec {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (v : P → ℝ) :
    hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v =
      (fun p ↦ deriv (deriv (R p)) (x.ofLp p) * v p) + fun p ↦
        ∑ a ∈ arcSet p, deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) * arcFlow arcSet v a :=
  funext (hessianMatrix_networkFlowCost_mulVec_apply hR hD v)
end HessianAndQuadForm

/-! ### 5. Pure Newton Direction and Hessian Positive-(Semi)definiteness Criteria -/

section PureNewtonDirection
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `yN : P → ℝ` is a **pure Newton direction** of `F` at `x` (`hessianMatrix F x *ᵥ yN = -∇ F`). -/
def IsPureNewtonDirection (F : EuclideanSpace ℝ P → ℝ) (x : EuclideanSpace ℝ P)
    (yN : P → ℝ) : Prop := hessianMatrix F x *ᵥ yN = -(∇ F x).ofLp
theorem isPureNewtonDirection_def (F : EuclideanSpace ℝ P → ℝ) (x : EuclideanSpace ℝ P)
    (yN : P → ℝ) : IsPureNewtonDirection F x yN = (hessianMatrix F x *ᵥ yN = -(∇ F x).ofLp) := rfl
@[simp, grind =] theorem isPureNewtonDirection_iff (F : EuclideanSpace ℝ P → ℝ)
    (x : EuclideanSpace ℝ P) (yN : P → ℝ) :
    IsPureNewtonDirection F x yN ↔ hessianMatrix F x *ᵥ yN = -(∇ F x).ofLp := Iff.rfl

/-- Under `(hessianMatrix F x).PosDef`, `-H⁻¹ *ᵥ (∇ F x).ofLp` solves the pure Newton system. -/
theorem isPureNewtonDirection_neg_inv_mulVec_of_posDef {F : EuclideanSpace ℝ P → ℝ}
    {x : EuclideanSpace ℝ P} (hH : (hessianMatrix F x).PosDef) :
    IsPureNewtonDirection F x (-((hessianMatrix F x)⁻¹ *ᵥ (∇ F x).ofLp)) := by
  rw [isPureNewtonDirection_iff, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit), Matrix.one_mulVec]

/-- Under `(hessianMatrix F x).PosDef`, any pure Newton direction equals `-H⁻¹ *ᵥ (∇ F x).ofLp`. -/
theorem IsPureNewtonDirection.eq_neg_inv_mulVec_of_posDef {F : EuclideanSpace ℝ P → ℝ}
    {x : EuclideanSpace ℝ P} {yN : P → ℝ} (hy : IsPureNewtonDirection F x yN)
    (hH : (hessianMatrix F x).PosDef) : yN = -((hessianMatrix F x)⁻¹ *ᵥ (∇ F x).ofLp) :=
  hH.mulVec_injective (hy.trans (isPureNewtonDirection_neg_inv_mulVec_of_posDef hH).symm)

/-- Positive definiteness of `hessianMatrix F x` guarantees a unique pure Newton direction. -/
theorem existsUnique_isPureNewtonDirection_of_posDef {F : EuclideanSpace ℝ P → ℝ}
    {x : EuclideanSpace ℝ P} (hH : (hessianMatrix F x).PosDef) :
    ∃! yN : P → ℝ, IsPureNewtonDirection F x yN :=
  ⟨-((hessianMatrix F x)⁻¹ *ᵥ (∇ F x).ofLp), isPureNewtonDirection_neg_inv_mulVec_of_posDef hH,
    fun _ hy ↦ hy.eq_neg_inv_mulVec_of_posDef hH⟩
end PureNewtonDirection

section ConvexityAndPosDef
variable {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}

/-- Nonnegative `R_p'' ≥ 0` and `D_a'' ≥ 0` ensure `(hessianMatrix (linearGainCost E R D) x)` is
positive semidefinite. -/
theorem posSemidef_hessianMatrix_linearGainCost {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p)) (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a)) :
    (hessianMatrix (linearGainCost E R D) x).PosSemidef := by
  classical
  rw [hessianMatrix_linearGainCost hR hD]
  exact (Matrix.posSemidef_diagonal_iff.mpr hR_nn).add
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_diagonal_iff.mpr hD_nn).conjTranspose_mul_mul_same E)

/-- Strictly positive `R_p'' > 0` and nonnegative `D_a'' ≥ 0` ensure `hessianMatrix` of
`linearGainCost E R D` is positive definite. -/
theorem posDef_hessianMatrix_linearGainCost_of_path_pos {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p)) (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) ((E *ᵥ x.ofLp) a)) :
    (hessianMatrix (linearGainCost E R D) x).PosDef := by
  classical
  rw [hessianMatrix_linearGainCost hR hD]
  exact (Matrix.PosDef.diagonal hR_pos).add_posSemidef
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_diagonal_iff.mpr hD_nn).conjTranspose_mul_mul_same E)

/-- Nonnegative `R_p'' ≥ 0`, strictly positive `D_a'' > 0`, and injective `E.mulVec` ensure
`hessianMatrix (linearGainCost E R D) x` is positive definite. -/
theorem posDef_hessianMatrix_linearGainCost_of_arc_pos {E : Matrix A P ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p)) (hD : ∀ a, ContDiffAt ℝ 2 (D a) ((E *ᵥ x.ofLp) a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_pos : ∀ a, 0 < deriv (deriv (D a)) ((E *ᵥ x.ofLp) a))
    (hE_inj : Function.Injective E.mulVec) :
    (hessianMatrix (linearGainCost E R D) x).PosDef := by
  classical
  rw [hessianMatrix_linearGainCost hR hD]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_diagonal_iff.mpr hR_nn)
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.diagonal hD_pos).conjTranspose_mul_mul_same hE_inj)

/-- Positive semidefiniteness of `hessianMatrix (networkFlowCost arcSet R D) x`. -/
theorem posSemidef_hessianMatrix_networkFlowCost {arcSet : P → Finset A} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) :
    (hessianMatrix (networkFlowCost arcSet R D) x).PosSemidef := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  exact posSemidef_hessianMatrix_linearGainCost (E := arcPathIncidence arcSet) hR
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) hR_nn
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD_nn a)

/-- Positive definiteness of `hessianMatrix (networkFlowCost arcSet R D) x` when `0 < R_p''(x_p)`
and `0 ≤ D_a''(f_a)`. -/
theorem posDef_hessianMatrix_networkFlowCost_of_path_pos {arcSet : P → Finset A}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) :
    (hessianMatrix (networkFlowCost arcSet R D) x).PosDef := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  exact posDef_hessianMatrix_linearGainCost_of_path_pos (E := arcPathIncidence arcSet) hR
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) hR_pos
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD_nn a)

/-- Positive definiteness of `hessianMatrix (networkFlowCost arcSet R D) x` when `0 ≤ R_p''(x_p)`,
`0 < D_a''(f_a)`, and `arcFlow arcSet` is injective. -/
theorem posDef_hessianMatrix_networkFlowCost_of_arc_pos {arcSet : P → Finset A}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_nn : ∀ p, 0 ≤ deriv (deriv (R p)) (x.ofLp p))
    (hD_pos : ∀ a, 0 < deriv (deriv (D a)) (arcFlow arcSet x.ofLp a))
    (h_inj : Function.Injective (arcFlow arcSet)) :
    (hessianMatrix (networkFlowCost arcSet R D) x).PosDef := by
  rw [networkFlowCost_eq_linearGainCost_fun]
  exact posDef_hessianMatrix_linearGainCost_of_arc_pos (E := arcPathIncidence arcSet) hR
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD a) hR_nn
    (fun a ↦ by simpa only [arcPathIncidence_mulVec] using hD_pos a)
    fun u v huv ↦ h_inj (by simpa only [← arcPathIncidence_mulVec] using huv)

end ConvexityAndPosDef

/-! ### 6. Concrete Non-Vacuity Witness on a 3-Vertex Directed Graph (`TauCeti.SimplePath`) -/

section Fin3Witness

private def fin3DagHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))
private instance instFintypeFin3DagHom (u v : Fin 3) : Fintype (fin3DagHom u v) := by
  unfold fin3DagHom; infer_instance

private lemma hasDerivAt_quad_penalty (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) (z - 1) z :=
  ((((hasDerivAt_id' z).sub_const (1 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by push_cast; ring)
private lemma deriv_quad_penalty :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) = fun z : ℝ ↦ z - 1 :=
  funext fun z ↦ (hasDerivAt_quad_penalty z).deriv
private lemma deriv2_quad_penalty (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2)) z = 1 := by
  rw [deriv_quad_penalty]; simp [((hasDerivAt_id' z).sub_const (1 : ℝ)).deriv]

private lemma hasDerivAt_quartic_congestion (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) (z + z ^ 3) z :=
  ((((hasDerivAt_id' z).fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
    (((hasDerivAt_id' z).fun_pow 4).const_mul (1 / 4 : ℝ))).congr_deriv (by push_cast; ring)
private lemma deriv_quartic_congestion :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) = fun z : ℝ ↦ z + z ^ 3 :=
  funext fun z ↦ (hasDerivAt_quartic_congestion z).deriv
private lemma deriv2_quartic_congestion (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4)) z = 1 + 3 * z ^ 2 := by
  rw [deriv_quartic_congestion]
  exact (((hasDerivAt_id' z).fun_add ((hasDerivAt_id' z).fun_pow 3)).congr_deriv
    (by push_cast; ring)).deriv

/-- **Non-vacuity witness on a 3-vertex multi-commodity directed graph (`TauCeti.SimplePath`).**
Exhibits a 2-commodity graph on `Fin 3` (`0 → 1`, `1 → 2`, `0 → 2`, commodities `0 → 2` and `0 → 1`)
with smooth strictly convex penalties $R_p(z) = \frac{1}{2}(z - 1)^2$ and quartic congestion costs
$D_a(f) = \frac{1}{2} f^2 + \frac{1}{4} f^4$ whose Hessian at `0` is strictly positive definite and
non-diagonal (`H kp₁ kp₂ > 0` for `kp₁ ≠ kp₂`), yielding a unique nonzero pure Newton descent step.
-/
theorem exists_fin3_multicommodity_networkFlowCost_newton_witness :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (s t : Fin 2 → Fin 3)
      (_ : DecidableEq (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)))
      (R : (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)) → ℝ → ℝ)
      (D : (Σ u v : Fin 3, Q u v) → ℝ → ℝ),
      (∀ p, ContDiff ℝ 2 (R p)) ∧ (∀ a, ContDiff ℝ 2 (D a)) ∧
      (let F := networkFlowCost (simplePathArcSet s t) R D
       (hessianMatrix F 0).PosDef ∧
       (∃ kp₁ kp₂, kp₁ ≠ kp₂ ∧ 0 < hessianMatrix F 0 kp₁ kp₂) ∧
       (∃! yN, IsPureNewtonDirection F 0 yN) ∧
       (∀ yN, IsPureNewtonDirection F 0 yN → yN ≠ 0 ∧ (∇ F 0).ofLp ⬝ᵥ yN < 0)) := by
  classical
  let s : Fin 2 → Fin 3 := fun _ ↦ 0; let t : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 2 else 1
  let P := Σ k : Fin 2, TauCeti.SimplePath fin3DagHom (s k) (t k)
  let A := Σ u v : Fin 3, fin3DagHom u v
  let R : P → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z - 1) ^ 2
  let D : A → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * f ^ 2 + (1 / 4 : ℝ) * f ^ 4
  have hR_cd : ∀ p : P, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a : A, ContDiff ℝ 2 (D a) := fun _ ↦
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  let F := networkFlowCost (simplePathArcSet s t) R D
  have hR_at : ∀ p : P, ContDiffAt ℝ 2 (R p) ((0 : EuclideanSpace ℝ P).ofLp p) :=
    fun p ↦ (hR_cd p).contDiffAt
  have hD_at : ∀ a : A, ContDiffAt ℝ 2 (D a)
      (arcFlow (simplePathArcSet s t) (0 : EuclideanSpace ℝ P).ofLp a) :=
    fun a ↦ (hD_cd a).contDiffAt
  have hpd : (hessianMatrix F 0).PosDef := posDef_hessianMatrix_networkFlowCost_of_path_pos
    hR_at hD_at (fun _ ↦ by dsimp [R]; rw [deriv2_quad_penalty]; norm_num)
    (fun _ ↦ by dsimp [D]; rw [deriv2_quartic_congestion]; positivity)
  have e01 : fin3DagHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin3DagHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hp_twohop : (((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide
  let kp₁ : P := ⟨0, ⟨((TauCeti.ArrowWalk.nil 0).cons e01).cons e12, hp_twohop⟩⟩
  let kp₂ : P := ⟨1, TauCeti.SimplePath.single e01 (by decide)⟩
  have hkp_ne : kp₁ ≠ kp₂ := fun h ↦ by have hk := congr_arg Sigma.fst h; norm_num [kp₁, kp₂] at hk
  have ha01_1 : (⟨0, 1, e01⟩ : A) ∈ simplePathArcSet s t kp₁ := by simp [kp₁]
  have ha01_2 : (⟨0, 1, e01⟩ : A) ∈ simplePathArcSet s t kp₂ := by simp [kp₂, s, t]
  have hoff_pos : 0 < hessianMatrix F 0 kp₁ kp₂ := by
    rw [hessianMatrix_networkFlowCost_apply hR_at hD_at kp₁ kp₂]
    simp only [hkp_ne, ↓reduceIte, zero_add]
    have hnonneg : ∀ a ∈ simplePathArcSet s t kp₁, (0 : ℝ) ≤ if a ∈ simplePathArcSet s t kp₂ then
        deriv (deriv (D a)) (arcFlow (simplePathArcSet s t) (0 : EuclideanSpace ℝ P).ofLp a)
      else 0 := fun a _ ↦ by
      split_ifs <;> [ (dsimp [D]; rw [deriv2_quartic_congestion]; positivity); exact le_rfl ]
    have hpos_a01 : (0 : ℝ) < (if (⟨0, 1, e01⟩ : A) ∈ simplePathArcSet s t kp₂ then
        deriv (deriv (D ⟨0, 1, e01⟩))
          (arcFlow (simplePathArcSet s t) (0 : EuclideanSpace ℝ P).ofLp ⟨0, 1, e01⟩) else 0) := by
      simp only [ha01_2, ↓reduceIte]; dsimp [D]; rw [deriv2_quartic_congestion]; positivity
    exact lt_of_lt_of_le hpos_a01 (Finset.single_le_sum hnonneg ha01_1)
  have hgrad_ne : (∇ F 0).ofLp ≠ 0 := fun hg0 ↦ by
    have hkp2 : (∇ F 0).ofLp kp₂ = 0 := congr_fun hg0 kp₂
    have hgrad_kp2 : (∇ F 0).ofLp kp₂ = -1 := by
      rw [gradient_networkFlowCost_apply (fun p ↦ (hR_at p).differentiableAt (by norm_num))
        (fun a ↦ (hD_at a).differentiableAt (by norm_num)) kp₂]
      change deriv (R kp₂) ((0 : P → ℝ) kp₂) +
        ∑ a ∈ simplePathArcSet s t kp₂, deriv (D a) (arcFlow (simplePathArcSet s t) 0 a) = -1
      simp only [Pi.zero_apply, arcFlow_zero]; dsimp [R, D]
      rw [deriv_quad_penalty, deriv_quartic_congestion]; simp
    linarith [hkp2, hgrad_kp2]
  refine ⟨fin3DagHom, instFintypeFin3DagHom, s, t, inferInstance, R, D, hR_cd, hD_cd,
    hpd, ⟨kp₁, kp₂, hkp_ne, hoff_pos⟩, existsUnique_isPureNewtonDirection_of_posDef hpd, ?_⟩
  intro yN hyN
  have hy_ne : yN ≠ 0 := fun hy0 ↦ hgrad_ne <| by
    have hsys := hyN
    rwa [isPureNewtonDirection_iff, hy0, Matrix.mulVec_zero, eq_comm, neg_eq_zero] at hsys
  have hdesc : (∇ F 0).ofLp ⬝ᵥ yN < 0 := by
    have hpos : 0 < star yN ⬝ᵥ (hessianMatrix F 0 *ᵥ yN) := hpd.dotProduct_mulVec_pos hy_ne
    rw [star_trivial, hyN, dotProduct_neg, dotProduct_comm] at hpos; linarith
  exact ⟨hy_ne, hdesc⟩

end Fin3Witness

end Papers.arxiv_1507_00702
