module

public import Papers.arxiv_1507_00702.NetworkCalculus
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Distributed Computation of the Newton Step on Path–Arc Processor Networks

Formalization of the synchronous distributed path–arc architecture, local message-passing rounds,
spanning-tree leader reductions, exact distributed-to-centralized PCG equivalence, distributed
directional-derivative and stepsize evaluation, message complexity bounds, and concrete
multi-commodity execution witness for Dimitri P. Bertsekas, *Centralized and Distributed Newton
Methods for Network Optimization and Extensions* (`arXiv:1507.00702v1`).

## Main declarations

- **Processor states & message-passing rounds**: `PathProcessorState`, `DistNetworkState`,
  `distArcAccumulate` (`distArcAccumulate_def`, `distArcAccumulate_eq_arcFlow`),
  `distPathGrad` (`distPathGrad_def`, `distPathGrad_eq_gradient_apply`),
  `distPathDiagHessian` (`distPathDiagHessian_def`, `distPathDiagHessian_eq_hessianMatrix_diag`),
  `distPathHessianProd` (`distPathHessianProd_def`,
  `distPathHessianProd_eq_hessianMatrix_mulVec`), `distTreeSum` (`distTreeSum_def`),
  `distLeaderBroadcast` (`distLeaderBroadcast_def`, `distLeaderBroadcast_apply`).
- **Distributed PCG protocol**: `distPcgInit`, `distPcgStep`, `distPcgRun`,
  `distPcgRun_pathState_eq_pcgRun`, `distPcgRun_pathState_y_eq_pcgRun`,
  `distPcgRun_pathState_r_eq_pcgRun`, `distPcgRun_pathState_pDir_eq_pcgRun`,
  `distPcgRun_unprecond_pathState_eq_cgRun`, `distPcgRun_diagInv_pathState_eq_pcgRun`,
  `distPcgRun_diagHess_pathState_eq_pcgRun`,
  `isPureNewtonDirection_distPcgRun_of_card_le`,
  `isPureNewtonDirection_distPcgRun_diagInv_of_card_le`,
  `isPureNewtonDirection_distPcgRun_diagHess_of_card_le`,
  `distPcgRun_dotProduct_grad_lt_zero`, `distPcgRun_lowRank_pathState_eq_neg_inv_mulVec`.
- **Distributed descent verification, stepsize evaluation & communication bounds**:
  `distDirectionalDeriv` (`distDirectionalDeriv_def`, `distDirectionalDeriv_eq_dotProduct`,
  `distDirectionalDeriv_distPcgRun_lt_zero`), `distEvalStepCost` (`distEvalStepCost_def`,
  `distEvalStepCost_eq_networkFlowCost`, `exists_stepsize_distEvalStepCost_lt`),
  `distArcRoundMessages`, `distTreeRoundMessages`, `distPcgIterMessages`,
  `distPcgIterMessages_le_two_traversal_add_four_card`,
  `distPcgIterMessages_le_six_traversal`, `distPcgIterMessages_simplePathArcSet_le`.
- **Concrete multi-commodity witness**: `exists_fin3_multicommodity_distPcg_newton_witness`.

## Source correspondence

Anchored to `Newton_for_Networks.tex` (`arXiv:1507.00702v1`):
- **Section 3, Distributed Computation of the Newton Step** (lines 187–195): path and arc
  processor assignment (`PathProcessorState`, `DistNetworkState`), local flow accumulation and
  Hessian-product exchange (`distArcAccumulate`, `distPathGrad`, `distPathDiagHessian`,
  `distPathHessianProd`), spanning-tree synchronizer/leader reductions and broadcasts
  (`distTreeSum`, `distLeaderBroadcast`), distributed preconditioned and unpreconditioned CG
  iterations (`distPcgInit`, `distPcgStep`, `distPcgRun`), exact equivalence with centralized
  PCG (`distPcgRun_pathState_eq_pcgRun`), finite termination at the pure Newton direction
  (`isPureNewtonDirection_distPcgRun_of_card_le`), distributed descent verification and stepsize
  evaluation (`distDirectionalDeriv`, `distEvalStepCost`, `exists_stepsize_distEvalStepCost_lt`),
  and per-iteration communication complexity (`distPcgIterMessages`).
-/

@[expose] public section

namespace Papers.arxiv_1507_00702

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

/-! ### 1. Path-Processor & Arc-Processor States and Message-Passing Primitives -/

section ProcessorStates

/-- Local state maintained at a path processor `p` during distributed Newton computation:
primal flow `x`, local gradient `g`, diagonal preconditioner weight `s`, and local CG iterate
triple `(y, r, pDir)`. -/
@[ext] structure PathProcessorState where
  /-- Local primal path flow $x_p$. -/ x : ℝ
  /-- Local path gradient component $g_p$. -/ g : ℝ
  /-- Local diagonal preconditioner entry $s_p$. -/ s : ℝ
  /-- Local CG iterate component $y_p$. -/ y : ℝ
  /-- Local CG residual component $r_p$. -/ r : ℝ
  /-- Local CG conjugate search direction component $p_p$. -/ pDir : ℝ

/-- Ordered CG triple `(y, r, pDir) : ℝ × ℝ × ℝ` stored at a path processor. -/
def PathProcessorState.cgTriple (st : PathProcessorState) : ℝ × ℝ × ℝ := (st.y, st.r, st.pDir)
theorem PathProcessorState.cgTriple_def (st : PathProcessorState) :
    st.cgTriple = (st.y, st.r, st.pDir) := rfl

/-- Global synchronous state of the distributed path–arc processor network, pairing per-path
processor states `pathState : P → PathProcessorState` with per-arc buffers `arcBuffer : A → ℝ`. -/
@[ext] structure DistNetworkState (P A : Type*) where
  /-- Local state at each path processor `p : P`. -/ pathState : P → PathProcessorState
  /-- Local accumulated flow buffer at each arc processor `a : A`. -/ arcBuffer : A → ℝ

end ProcessorStates

section MessagePassingPrimitives
variable {P A : Type*}

/-- **Arc accumulation round**: each arc processor `a : A` receives `v p` from every incident
path processor `p` (`a ∈ arcSet p`) and sums the incoming values. -/
noncomputable def distArcAccumulate [Fintype P] (arcSet : P → Finset A) (v : P → ℝ) (a : A) : ℝ :=
  by classical exact ∑ p ∈ Finset.univ.filter (fun p ↦ a ∈ arcSet p), v p
theorem distArcAccumulate_def [Fintype P] (arcSet : P → Finset A) (v : P → ℝ) (a : A) :
    distArcAccumulate arcSet v a =
      (by classical exact ∑ p ∈ Finset.univ.filter (fun p ↦ a ∈ arcSet p), v p) := rfl

/-- The distributed arc accumulation round computes `arcFlow arcSet v a` on every arc `a`. -/
@[simp, grind =] theorem distArcAccumulate_eq_arcFlow [Fintype P] (arcSet : P → Finset A)
    (v : P → ℝ) (a : A) : distArcAccumulate arcSet v a = arcFlow arcSet v a := by
  classical rw [distArcAccumulate_def, arcFlow_def]

/-- Vector-level identity equating `distArcAccumulate arcSet v` with `arcFlow arcSet v`. -/
theorem distArcAccumulate_fun_eq_arcFlow [Fintype P] (arcSet : P → Finset A) (v : P → ℝ) :
    distArcAccumulate arcSet v = arcFlow arcSet v := funext (distArcAccumulate_eq_arcFlow arcSet v)

/-- **Path gradient accumulation round**: path processor `p` receives `D' a` from incident arc
processors `a ∈ arcSet p` and forms $g_p = R_p'(x_p) + \sum_{a \in A_p} D_a'(f_a)$. -/
def distPathGrad (arcSet : P → Finset A) (R' : P → ℝ) (D' : A → ℝ) (p : P) : ℝ :=
  R' p + ∑ a ∈ arcSet p, D' a
theorem distPathGrad_def (arcSet : P → Finset A) (R' : P → ℝ) (D' : A → ℝ) (p : P) :
    distPathGrad arcSet R' D' p = R' p + ∑ a ∈ arcSet p, D' a := rfl

/-- Distributed path gradient accumulation equals `(∇ (networkFlowCost arcSet R D) x).ofLp p`. -/
theorem distPathGrad_eq_gradient_apply [Fintype P] [Fintype A] {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) (p : P) :
    distPathGrad arcSet (fun q ↦ deriv (R q) (x.ofLp q))
        (fun a ↦ deriv (D a) (distArcAccumulate arcSet x.ofLp a)) p =
      (∇ (networkFlowCost arcSet R D) x).ofLp p := by
  simp only [distPathGrad_def, distArcAccumulate_eq_arcFlow]
  exact (gradient_networkFlowCost_apply hR hD p).symm

/-- **Path diagonal-Hessian accumulation round**: path processor `p` receives `D'' a` from
incident arc processors `a ∈ arcSet p` and forms
$H_{pp} = R_p''(x_p) + \sum_{a \in A_p} D_a''(f_a)$. -/
def distPathDiagHessian (arcSet : P → Finset A) (R'' : P → ℝ) (D'' : A → ℝ) (p : P) : ℝ :=
  R'' p + ∑ a ∈ arcSet p, D'' a
theorem distPathDiagHessian_def (arcSet : P → Finset A) (R'' : P → ℝ) (D'' : A → ℝ) (p : P) :
    distPathDiagHessian arcSet R'' D'' p = R'' p + ∑ a ∈ arcSet p, D'' a := rfl

/-- Distributed diagonal-Hessian accumulation equals
`Optimization.hessianMatrix (networkFlowCost arcSet R D) x p p`. -/
theorem distPathDiagHessian_eq_hessianMatrix_diag [Fintype P] [Fintype A] [DecidableEq P]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (p : P) :
    distPathDiagHessian arcSet (fun q ↦ deriv (deriv (R q)) (x.ofLp q))
        (fun a ↦ deriv (deriv (D a)) (distArcAccumulate arcSet x.ofLp a)) p =
      Optimization.hessianMatrix (networkFlowCost arcSet R D) x p p := by
  simp only [distPathDiagHessian_def, distArcAccumulate_eq_arcFlow]
  exact (hessianMatrix_networkFlowCost_diag hR hD p).symm

/-- **Path Hessian-product round**: path processor `p` receives `D'' a * fArc a` from incident arc
processors `a ∈ arcSet p` and computes $w_p = R_p'' v_p + \sum_{a \in A_p} D_a'' f_{a,v}$. -/
def distPathHessianProd (arcSet : P → Finset A) (R'' : P → ℝ) (D'' : A → ℝ) (v : P → ℝ)
    (fArc : A → ℝ) (p : P) : ℝ := R'' p * v p + ∑ a ∈ arcSet p, D'' a * fArc a
theorem distPathHessianProd_def (arcSet : P → Finset A) (R'' : P → ℝ) (D'' : A → ℝ) (v : P → ℝ)
    (fArc : A → ℝ) (p : P) :
    distPathHessianProd arcSet R'' D'' v fArc p =
      R'' p * v p + ∑ a ∈ arcSet p, D'' a * fArc a := rfl

/-- Composition of `distArcAccumulate` and `distPathHessianProd` computes the exact matrix-vector
product `Optimization.hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v`. -/
theorem distPathHessianProd_eq_hessianMatrix_mulVec [Fintype P] [Fintype A] [DecidableEq P]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (v : P → ℝ) :
    distPathHessianProd arcSet
        (fun p ↦ deriv (deriv (R p)) (x.ofLp p))
        (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a))
        v (distArcAccumulate arcSet v) =
      Optimization.hessianMatrix (networkFlowCost arcSet R D) x *ᵥ v := by
  ext p; simp only [distPathHessianProd_def, distArcAccumulate_eq_arcFlow]
  exact (hessianMatrix_networkFlowCost_mulVec_apply hR hD v p).symm

/-- **Spanning-tree convergecast sum** at the designated leader/synchronizer node over path
processors `P`. -/
def distTreeSum [Fintype P] (f : P → ℝ) : ℝ := ∑ p : P, f p
theorem distTreeSum_def [Fintype P] (f : P → ℝ) : distTreeSum f = ∑ p : P, f p := rfl

/-- **Spanning-tree leader broadcast** distributing a scalar `c : ℝ` from the synchronizer node
to every path processor `p : P`. -/
def distLeaderBroadcast (P : Type*) (c : ℝ) : P → ℝ := fun _ ↦ c
theorem distLeaderBroadcast_def (P : Type*) (c : ℝ) : distLeaderBroadcast P c = fun _ ↦ c := rfl
@[simp, grind =] theorem distLeaderBroadcast_apply (P : Type*) (c : ℝ) (p : P) :
    distLeaderBroadcast P c p = c := rfl

end MessagePassingPrimitives

/-! ### 2. Distributed Preconditioned Conjugate Gradient Protocol & Exact Equivalence -/

private lemma posDef_diag_pos {P : Type*} [Finite P] {H : Matrix P P ℝ} (hH : H.PosDef) (p : P) :
    0 < H p p := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hp_ne : (Pi.single p (1 : ℝ) : P → ℝ) ≠ 0 := fun h ↦ by
    have := congr_fun h p; simp at this
  simpa [Matrix.mulVec_single] using hH.dotProduct_mulVec_pos hp_ne

section DistributedPCG
variable {P A : Type*} [Fintype P]

/-- **Distributed PCG initialization round** at primal flow `x : EuclideanSpace ℝ P` with
preconditioner weights `s : P → ℝ`: arc processors accumulate `f_a(x)`, path processors compute
$g_p = R_p'(x_p) + \sum_{a \in A_p} D_a'(f_a(x))$ and set $(y_p, r_p, p_p) = (0, g_p, -s_p g_p)$. -/
noncomputable def distPcgInit (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (s : P → ℝ) : DistNetworkState P A :=
  let fArc : A → ℝ := distArcAccumulate arcSet x.ofLp
  let g : P → ℝ := distPathGrad arcSet (fun p ↦ deriv (R p) (x.ofLp p))
    (fun a ↦ deriv (D a) (fArc a))
  { pathState := fun p ↦
      { x := x.ofLp p, g := g p, s := s p, y := 0, r := g p, pDir := -(s p * g p) }
    arcBuffer := fArc }
theorem distPcgInit_def (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (s : P → ℝ) :
    distPcgInit arcSet R D x s =
      (let fArc : A → ℝ := distArcAccumulate arcSet x.ofLp
       let g : P → ℝ := distPathGrad arcSet (fun p ↦ deriv (R p) (x.ofLp p))
         (fun a ↦ deriv (D a) (fArc a))
       { pathState := fun p ↦
           { x := x.ofLp p, g := g p, s := s p, y := 0, r := g p, pDir := -(s p * g p) }
         arcBuffer := fArc }) := rfl
@[simp, grind =] theorem distPcgInit_arcBuffer (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (s : P → ℝ) (a : A) :
    (distPcgInit arcSet R D x s).arcBuffer a = arcFlow arcSet x.ofLp a := by simp [distPcgInit_def]
@[simp, grind =] theorem distPcgInit_pathState (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (s : P → ℝ) (p : P) :
    (distPcgInit arcSet R D x s).pathState p =
      (let g_p := distPathGrad arcSet (fun q ↦ deriv (R q) (x.ofLp q))
         (fun a ↦ deriv (D a) (arcFlow arcSet x.ofLp a)) p
       { x := x.ofLp p, g := g_p, s := s p, y := 0, r := g_p, pDir := -(s p * g_p) }) := by
  simp [distPcgInit_def, distArcAccumulate_fun_eq_arcFlow]

/-- **One synchronous distributed PCG iteration** via path–arc Hessian products and
spanning-tree leader reductions/broadcasts. -/
noncomputable def distPcgStep (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (st : DistNetworkState P A) : DistNetworkState P A :=
  let R'' : P → ℝ := fun p ↦ deriv (deriv (R p)) ((st.pathState p).x)
  let D'' : A → ℝ := fun a ↦ deriv (deriv (D a)) (distArcAccumulate arcSet
    (fun p ↦ (st.pathState p).x) a)
  let pDir : P → ℝ := fun p ↦ (st.pathState p).pDir
  let w : P → ℝ := distPathHessianProd arcSet R'' D'' pDir (distArcAccumulate arcSet pDir)
  let rho : ℝ := distTreeSum (fun p ↦
    (st.pathState p).r * ((st.pathState p).s * (st.pathState p).r))
  let sigma : ℝ := distTreeSum (fun p ↦ pDir p * w p)
  let alpha : P → ℝ := distLeaderBroadcast P (rho / sigma)
  let yNext : P → ℝ := fun p ↦ (st.pathState p).y + alpha p * pDir p
  let fNext : A → ℝ := distArcAccumulate arcSet yNext
  let rNext : P → ℝ := fun p ↦
    (st.pathState p).g + distPathHessianProd arcSet R'' D'' yNext fNext p
  let rhoNext : ℝ := distTreeSum (fun p ↦ rNext p * ((st.pathState p).s * rNext p))
  let beta : P → ℝ := distLeaderBroadcast P (rhoNext / rho)
  { pathState := fun p ↦
      { x := (st.pathState p).x, g := (st.pathState p).g, s := (st.pathState p).s
        y := yNext p, r := rNext p, pDir := -((st.pathState p).s * rNext p) + beta p * pDir p }
    arcBuffer := fNext }
theorem distPcgStep_def (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (st : DistNetworkState P A) :
    distPcgStep arcSet R D st =
      (let R'' : P → ℝ := fun p ↦ deriv (deriv (R p)) ((st.pathState p).x)
       let D'' : A → ℝ := fun a ↦ deriv (deriv (D a)) (distArcAccumulate arcSet
         (fun p ↦ (st.pathState p).x) a)
       let pDir : P → ℝ := fun p ↦ (st.pathState p).pDir
       let w : P → ℝ := distPathHessianProd arcSet R'' D'' pDir (distArcAccumulate arcSet pDir)
       let rho : ℝ := distTreeSum (fun p ↦
         (st.pathState p).r * ((st.pathState p).s * (st.pathState p).r))
       let sigma : ℝ := distTreeSum (fun p ↦ pDir p * w p)
       let alpha : P → ℝ := distLeaderBroadcast P (rho / sigma)
       let yNext : P → ℝ := fun p ↦ (st.pathState p).y + alpha p * pDir p
       let fNext : A → ℝ := distArcAccumulate arcSet yNext
       let rNext : P → ℝ := fun p ↦
         (st.pathState p).g + distPathHessianProd arcSet R'' D'' yNext fNext p
       let rhoNext : ℝ := distTreeSum (fun p ↦ rNext p * ((st.pathState p).s * rNext p))
       let beta : P → ℝ := distLeaderBroadcast P (rhoNext / rho)
       { pathState := fun p ↦
           { x := (st.pathState p).x, g := (st.pathState p).g, s := (st.pathState p).s
             y := yNext p, r := rNext p, pDir := -((st.pathState p).s * rNext p) + beta p * pDir p }
         arcBuffer := fNext }) := rfl

/-- `k`-round synchronous execution of the distributed preconditioned conjugate gradient method. -/
noncomputable def distPcgRun (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (s : P → ℝ) : ℕ → DistNetworkState P A
  | 0 => distPcgInit arcSet R D x s
  | k + 1 => distPcgStep arcSet R D (distPcgRun arcSet R D x s k)
@[simp, grind =] theorem distPcgRun_zero (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (s : P → ℝ) :
    distPcgRun arcSet R D x s 0 = distPcgInit arcSet R D x s := rfl
@[simp, grind =] theorem distPcgRun_succ (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (s : P → ℝ) (k : ℕ) :
    distPcgRun arcSet R D x s (k + 1) = distPcgStep arcSet R D (distPcgRun arcSet R D x s k) := rfl

/-- Invariance of local primal flow `x`, gradient `g`, and preconditioner weight `s` across all
distributed PCG iterations. -/
@[simp] theorem distPcgRun_pathState_x_g_s (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (s : P → ℝ) (k : ℕ) (p : P) :
    ((distPcgRun arcSet R D x s k).pathState p).x = x.ofLp p ∧
      ((distPcgRun arcSet R D x s k).pathState p).g =
        distPathGrad arcSet (fun q ↦ deriv (R q) (x.ofLp q))
          (fun a ↦ deriv (D a) (arcFlow arcSet x.ofLp a)) p ∧
      ((distPcgRun arcSet R D x s k).pathState p).s = s p := by
  induction k with
  | zero => simp [distPcgInit_pathState]
  | succ k ih => rcases ih with ⟨hx, hg, hs⟩; simp [distPcgStep_def, hx, hg, hs]

section EquivalenceWithCentralizedPCG
variable [Fintype A] [DecidableEq P]

/-- **Exact Distributed-to-Centralized Equivalence Theorem**: for every step `k : ℕ` and every
path processor `p : P`, `(distPcgRun arcSet R D x s k).pathState p` has `(y, r, pDir)` identically
equal to `((H.pcgRun (Matrix.diagonal s) g 0 k).y p, (H.pcgRun (Matrix.diagonal s) g 0 k).r p,
(H.pcgRun (Matrix.diagonal s) g 0 k).p p)`. -/
theorem distPcgRun_pathState_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (s : P → ℝ) (k : ℕ) (p : P) :
    let H := Optimization.hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let cgSt := H.pcgRun (Matrix.diagonal s) g 0 k
    ((distPcgRun arcSet R D x s k).pathState p).y = cgSt.y p ∧
      ((distPcgRun arcSet R D x s k).pathState p).r = cgSt.r p ∧
      ((distPcgRun arcSet R D x s k).pathState p).pDir = cgSt.p p := by
  have hR_diff : ∀ q, DifferentiableAt ℝ (R q) (x.ofLp q) := fun q ↦
    (hR q).differentiableAt (by norm_num)
  have hD_diff : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a) := fun a ↦
    (hD a).differentiableAt (by norm_num)
  induction k generalizing p with
  | zero =>
    dsimp only
    rw [distPcgRun_zero, distPcgInit_pathState, Matrix.pcgRun_zero, Matrix.pcgInit_zero_right]
    have hg_p : distPathGrad arcSet (fun q ↦ deriv (R q) (x.ofLp q))
        (fun a ↦ deriv (D a) (arcFlow arcSet x.ofLp a)) p =
        (∇ (networkFlowCost arcSet R D) x).ofLp p := by
      simpa only [distArcAccumulate_eq_arcFlow] using
        distPathGrad_eq_gradient_apply hR_diff hD_diff p
    simp [hg_p, Matrix.mulVec_diagonal]
  | succ k ih =>
    dsimp only
    let H := Optimization.hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let cgSt := H.pcgRun (Matrix.diagonal s) g 0 k
    let distSt := distPcgRun arcSet R D x s k
    let R'' : P → ℝ := fun q ↦ deriv (deriv (R q)) ((distSt.pathState q).x)
    let D'' : A → ℝ := fun a ↦ deriv (deriv (D a)) (distArcAccumulate arcSet
      (fun q ↦ (distSt.pathState q).x) a)
    let pDir : P → ℝ := fun q ↦ (distSt.pathState q).pDir
    have hy_eq : (fun q ↦ (distSt.pathState q).y) = cgSt.y := funext fun q ↦ (ih q).1
    have hr_eq : (fun q ↦ (distSt.pathState q).r) = cgSt.r := funext fun q ↦ (ih q).2.1
    have hp_eq : pDir = cgSt.p := funext fun q ↦ (ih q).2.2
    have hx_eq : (fun q ↦ (distSt.pathState q).x) = x.ofLp := funext fun q ↦
      (distPcgRun_pathState_x_g_s arcSet R D x s k q).1
    have hg_eq : (fun q ↦ (distSt.pathState q).g) = g := funext fun q ↦ by
      rw [(distPcgRun_pathState_x_g_s arcSet R D x s k q).2.1]
      simpa only [distArcAccumulate_eq_arcFlow] using
        distPathGrad_eq_gradient_apply hR_diff hD_diff q
    have hs_eq : (fun q ↦ (distSt.pathState q).s) = s := funext fun q ↦
      (distPcgRun_pathState_x_g_s arcSet R D x s k q).2.2
    have hR''_eq : R'' = fun q ↦ deriv (deriv (R q)) (x.ofLp q) := by
      ext q; simp [R'', congr_fun hx_eq q]
    have hD''_eq : D'' = fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a) := by
      ext a; simp [D'', hx_eq]
    have hw_eq : distPathHessianProd arcSet R'' D'' pDir (distArcAccumulate arcSet pDir) =
        H *ᵥ cgSt.p := by
      rw [hR''_eq, hD''_eq, hp_eq, distArcAccumulate_fun_eq_arcFlow]
      exact distPathHessianProd_eq_hessianMatrix_mulVec hR hD cgSt.p
    have hrho_eq : distTreeSum (fun q ↦
        (distSt.pathState q).r * ((distSt.pathState q).s * (distSt.pathState q).r)) =
        cgSt.r ⬝ᵥ (Matrix.diagonal s *ᵥ cgSt.r) := by
      simp only [distTreeSum_def, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [congr_fun hr_eq q, congr_fun hs_eq q]
    have hsigma_eq : distTreeSum (fun q ↦
        pDir q * distPathHessianProd arcSet R'' D'' pDir (distArcAccumulate arcSet pDir) q) =
        cgSt.p ⬝ᵥ (H *ᵥ cgSt.p) := by
      rw [hw_eq]; simp only [distTreeSum_def, dotProduct]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [congr_fun hp_eq q]
    let yNext : P → ℝ := fun q ↦ (distSt.pathState q).y +
      distLeaderBroadcast P (distTreeSum (fun q ↦
        (distSt.pathState q).r * ((distSt.pathState q).s * (distSt.pathState q).r)) /
        distTreeSum (fun q ↦
          pDir q * distPathHessianProd arcSet R'' D'' pDir (distArcAccumulate arcSet pDir) q)) q *
        pDir q
    have hyNext_eq :
        yNext = cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p := by
      ext q
      simp only [yNext, distLeaderBroadcast_apply, hrho_eq, hsigma_eq, Matrix.PCGState.alpha_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [congr_fun hy_eq q, congr_fun hp_eq q]
    have hhyNext_eq : distPathHessianProd arcSet R'' D'' yNext (distArcAccumulate arcSet yNext) =
        H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p) := by
      rw [hR''_eq, hD''_eq, hyNext_eq, distArcAccumulate_fun_eq_arcFlow]
      exact distPathHessianProd_eq_hessianMatrix_mulVec hR hD _
    let rNext : P → ℝ := fun q ↦ (distSt.pathState q).g +
      distPathHessianProd arcSet R'' D'' yNext (distArcAccumulate arcSet yNext) q
    have hrNext_eq : rNext =
        g + H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p) := by
      ext q; simp [rNext, hhyNext_eq, congr_fun hg_eq q]
    have hrhoNext_eq : distTreeSum (fun q ↦
        (g + H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p)) q *
          ((distSt.pathState q).s *
            (g + H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p)) q)) =
        (g + H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p)) ⬝ᵥ
          (Matrix.diagonal s *ᵥ
            (g + H *ᵥ (cgSt.y + Matrix.PCGState.alpha H (Matrix.diagonal s) cgSt • cgSt.p))) := by
      simp only [distTreeSum_def, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [congr_fun hs_eq q]
    rw [distPcgRun_succ, distPcgStep_def, Matrix.pcgRun_succ, Matrix.pcgStep_def]
    change yNext p = _ ∧ rNext p = _ ∧
      -((distSt.pathState p).s * rNext p) +
        distLeaderBroadcast P (distTreeSum (fun q ↦ rNext q * ((distSt.pathState q).s * rNext q)) /
          distTreeSum (fun q ↦
            (distSt.pathState q).r * ((distSt.pathState q).s * (distSt.pathState q).r))) p *
          pDir p = _
    rw [hyNext_eq, hrNext_eq, hrhoNext_eq, hrho_eq]
    dsimp only [H, g, cgSt]
    refine ⟨rfl, rfl, ?_⟩
    rw [congr_fun hs_eq p, congr_fun hp_eq p, Matrix.pcgBeta_def, distLeaderBroadcast_apply]
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [H, g, cgSt]

/-- Componentwise primal iterate equality between `distPcgRun` and `Matrix.pcgRun`. -/
theorem distPcgRun_pathState_y_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (s : P → ℝ) (k : ℕ) :
    (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) =
      ((Optimization.hessianMatrix (networkFlowCost arcSet R D) x).pcgRun (Matrix.diagonal s)
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 k).y :=
  funext fun p ↦ (distPcgRun_pathState_eq_pcgRun hR hD s k p).1

/-- Componentwise residual equality between `distPcgRun` and `Matrix.pcgRun`. -/
theorem distPcgRun_pathState_r_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (s : P → ℝ) (k : ℕ) :
    (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).r) =
      ((Optimization.hessianMatrix (networkFlowCost arcSet R D) x).pcgRun (Matrix.diagonal s)
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 k).r :=
  funext fun p ↦ (distPcgRun_pathState_eq_pcgRun hR hD s k p).2.1

/-- Componentwise search-direction equality between `distPcgRun` and `Matrix.pcgRun`. -/
theorem distPcgRun_pathState_pDir_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ}
    {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (s : P → ℝ) (k : ℕ) :
    (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).pDir) =
      ((Optimization.hessianMatrix (networkFlowCost arcSet R D) x).pcgRun (Matrix.diagonal s)
        (∇ (networkFlowCost arcSet R D) x).ofLp 0 k).p :=
  funext fun p ↦ (distPcgRun_pathState_eq_pcgRun hR hD s k p).2.2

/-- **Unpreconditioned distributed CG specialization** (`s = fun _ ↦ 1`): every path processor
matches centralized `Matrix.cgRun` at every iteration `k`. -/
theorem distPcgRun_unprecond_pathState_eq_cgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (k : ℕ) (p : P) :
    let H := Optimization.hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let cgSt := H.cgRun g 0 k
    ((distPcgRun arcSet R D x (fun _ ↦ 1) k).pathState p).y = cgSt.y p ∧
      ((distPcgRun arcSet R D x (fun _ ↦ 1) k).pathState p).r = cgSt.r p ∧
      ((distPcgRun arcSet R D x (fun _ ↦ 1) k).pathState p).pDir = cgSt.p p := by
  have hdiag1 : Matrix.diagonal (fun _ : P ↦ (1 : ℝ)) = (1 : Matrix P P ℝ) := Matrix.diagonal_one
  simpa only [hdiag1, Matrix.pcgRun_one] using
    distPcgRun_pathState_eq_pcgRun hR hD (fun _ ↦ 1) k p

/-- **Diagonal Hessian inverse preconditioning specialization** (`s p = (H p p)⁻¹`): every path
processor matches centralized `Matrix.pcgRun` with `S = diag(H p p)⁻¹`. -/
theorem distPcgRun_diagInv_pathState_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (k : ℕ) (p : P) :
    let H := Optimization.hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let s : P → ℝ := fun q ↦ (H q q)⁻¹
    let cgSt := H.pcgRun (Matrix.diagonal s) g 0 k
    ((distPcgRun arcSet R D x s k).pathState p).y = cgSt.y p ∧
      ((distPcgRun arcSet R D x s k).pathState p).r = cgSt.r p ∧
      ((distPcgRun arcSet R D x s k).pathState p).pDir = cgSt.p p :=
  distPcgRun_pathState_eq_pcgRun hR hD _ k p

/-- **Diagonal Hessian scaling specialization** (`s p = H p p`): every path processor matches
centralized `Matrix.pcgRun` with `S = diag(H p p)`. -/
theorem distPcgRun_diagHess_pathState_eq_pcgRun {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a)) (k : ℕ) (p : P) :
    let H := Optimization.hessianMatrix (networkFlowCost arcSet R D) x
    let g := (∇ (networkFlowCost arcSet R D) x).ofLp
    let s : P → ℝ := fun q ↦ H q q
    let cgSt := H.pcgRun (Matrix.diagonal s) g 0 k
    ((distPcgRun arcSet R D x s k).pathState p).y = cgSt.y p ∧
      ((distPcgRun arcSet R D x s k).pathState p).r = cgSt.r p ∧
      ((distPcgRun arcSet R D x s k).pathState p).pDir = cgSt.p p :=
  distPcgRun_pathState_eq_pcgRun hR hD _ k p

/-- **Finite-round distributed exact pure Newton theorem**: when $H = \nabla^2 F(x) \succ 0$ and
$s_p > 0$ for all $p$, after $k \ge |P|$ synchronous distributed rounds every path processor `p`
holds its exact component $(y_N)_p$ of the unique pure Newton direction and zero residual. -/
theorem isPureNewtonDirection_distPcgRun_of_card_le {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH : (Optimization.hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    {s : P → ℝ} (hs : ∀ p, 0 < s p) {k : ℕ} (hk : Fintype.card P ≤ k) :
    IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) ∧
      ∀ p : P, ((distPcgRun arcSet R D x s k).pathState p).r = 0 := by
  have hS : (Matrix.diagonal s).PosDef := Matrix.PosDef.diagonal hs
  have hterm := Matrix.pcgRun_eq_neg_inv_mulVec_of_card_le hH hS
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 hk
  rw [distPcgRun_pathState_y_eq_pcgRun hR hD s k, hterm.1]
  refine ⟨isPureNewtonDirection_neg_inv_mulVec_of_posDef hH, fun p ↦ ?_⟩
  rw [(distPcgRun_pathState_eq_pcgRun hR hD s k p).2.1, hterm.2, Pi.zero_apply]

/-- **Finite-round distributed exact pure Newton theorem under `s p = (H p p)⁻¹`**. -/
theorem isPureNewtonDirection_distPcgRun_diagInv_of_card_le {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH : (Optimization.hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    {k : ℕ} (hk : Fintype.card P ≤ k) :
    let s : P → ℝ := fun q ↦ (Optimization.hessianMatrix (networkFlowCost arcSet R D) x q q)⁻¹
    IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) ∧
      ∀ p : P, ((distPcgRun arcSet R D x s k).pathState p).r = 0 :=
  isPureNewtonDirection_distPcgRun_of_card_le hR hD hH
    (fun p ↦ inv_pos.mpr (posDef_diag_pos hH p)) hk

/-- **Finite-round distributed exact pure Newton theorem under `s p = H p p`**. -/
theorem isPureNewtonDirection_distPcgRun_diagHess_of_card_le {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH : (Optimization.hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    {k : ℕ} (hk : Fintype.card P ≤ k) :
    let s : P → ℝ := fun q ↦ Optimization.hessianMatrix (networkFlowCost arcSet R D) x q q
    IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) ∧
      ∀ p : P, ((distPcgRun arcSet R D x s k).pathState p).r = 0 :=
  isPureNewtonDirection_distPcgRun_of_card_le hR hD hH (posDef_diag_pos hH) hk

/-- **Any-time strict descent property**: for every $k \ge 1$ (whenever $g \ne 0$, $H \succ 0$,
and $s_p > 0$), `(fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y)` is a strict descent
direction of `networkFlowCost arcSet R D` at `x`. -/
theorem distPcgRun_dotProduct_grad_lt_zero {arcSet : P → Finset A} {R : P → ℝ → ℝ}
    {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P} (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH : (Optimization.hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    {s : P → ℝ} (hs : ∀ p, 0 < s p) (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (∇ (networkFlowCost arcSet R D) x).ofLp ⬝ᵥ
      (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) < 0 := by
  rw [distPcgRun_pathState_y_eq_pcgRun hR hD s k]
  exact Matrix.pcgRun_dotProduct_grad_lt_zero hH (Matrix.PosDef.diagonal hs) hg hk

/-- **Arc-count low-rank acceleration bound**: with path-Hessian diagonal preconditioning
$s_p = (R_p''(x_p))^{-1}$ ($R_p''(x_p) > 0$), distributed PCG reaches the exact pure Newton
direction in at most $\mathrm{rank}(E^\top \nabla^2 D(f) E) + 1 \le |A| + 1$ synchronous rounds. -/
theorem distPcgRun_lowRank_pathState_eq_neg_inv_mulVec [DecidableEq A] {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hR_pos : ∀ p, 0 < deriv (deriv (R p)) (x.ofLp p))
    (hD_nn : ∀ a, 0 ≤ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) {k : ℕ}
    (hk : ((arcPathIncidence arcSet)ᵀ *
      Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
      arcPathIncidence arcSet).rank + 1 ≤ k) :
    let s : P → ℝ := fun p ↦ (deriv (deriv (R p)) (x.ofLp p))⁻¹
    IsPureNewtonDirection (networkFlowCost arcSet R D) x
        (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).y) ∧
      ∀ p : P, ((distPcgRun arcSet R D x s k).pathState p).r = 0 := by
  let Rmat : Matrix P P ℝ := Matrix.diagonal (fun p ↦ deriv (deriv (R p)) (x.ofLp p))
  let Umat : Matrix P P ℝ := (arcPathIncidence arcSet)ᵀ *
    Matrix.diagonal (fun a ↦ deriv (deriv (D a)) (arcFlow arcSet x.ofLp a)) *
    arcPathIncidence arcSet
  have hRmat : Rmat.PosDef := Matrix.PosDef.diagonal hR_pos
  have hH_eq : Optimization.hessianMatrix (networkFlowCost arcSet R D) x = Rmat + Umat :=
    hessianMatrix_networkFlowCost hR hD
  have hRU : (Rmat + Umat).PosDef :=
    hH_eq ▸ posDef_hessianMatrix_networkFlowCost_of_path_pos hR hD hR_pos hD_nn
  have hRinv : Rmat⁻¹ = Matrix.diagonal (fun p ↦ (deriv (deriv (R p)) (x.ofLp p))⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      dsimp only [Rmat]
      rw [Matrix.diagonal_mul_diagonal]
      simp_rw [mul_inv_cancel₀ (hR_pos _).ne']
      exact Matrix.diagonal_one
  have hterm := Matrix.pcgRun_add_eq_of_rank_add_one_le hRmat hRU
    (∇ (networkFlowCost arcSet R D) x).ofLp 0 hk
  rw [← hH_eq, hRinv] at hterm
  dsimp only
  rw [distPcgRun_pathState_y_eq_pcgRun hR hD _, hterm.1]
  refine ⟨isPureNewtonDirection_neg_inv_mulVec_of_posDef (hH_eq ▸ hRU), fun p ↦ ?_⟩
  rw [(distPcgRun_pathState_eq_pcgRun hR hD _ k p).2.1, hterm.2, Pi.zero_apply]

end EquivalenceWithCentralizedPCG

end DistributedPCG

/-! ### 3. Distributed Descent Verification, Stepsize Evaluation & Communication Complexity -/

section DescentStepsizeAndComplexity
variable {P A : Type*} [Fintype P]

/-- **Distributed directional derivative** $\sum_{p \in P} g_p y_p$, computed by local scalar
products at path processors followed by a spanning-tree reduction (`distTreeSum`). -/
def distDirectionalDeriv (g y : P → ℝ) : ℝ := distTreeSum (fun p ↦ g p * y p)
theorem distDirectionalDeriv_def (g y : P → ℝ) :
    distDirectionalDeriv g y = distTreeSum (fun p ↦ g p * y p) := rfl
@[simp, grind =] theorem distDirectionalDeriv_eq_dotProduct (g y : P → ℝ) :
    distDirectionalDeriv g y = g ⬝ᵥ y := rfl

/-- Distributed directional-derivative verification of strict descent after $k \ge 1$ rounds of
`distPcgRun`. -/
theorem distDirectionalDeriv_distPcgRun_lt_zero [Fintype A] [DecidableEq P]
    {arcSet : P → Finset A} {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, ContDiffAt ℝ 2 (R p) (x.ofLp p))
    (hD : ∀ a, ContDiffAt ℝ 2 (D a) (arcFlow arcSet x.ofLp a))
    (hH : (Optimization.hessianMatrix (networkFlowCost arcSet R D) x).PosDef)
    {s : P → ℝ} (hs : ∀ p, 0 < s p) (hg : (∇ (networkFlowCost arcSet R D) x).ofLp ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let st := distPcgRun arcSet R D x s k
    distDirectionalDeriv (fun p ↦ (st.pathState p).g) (fun p ↦ (st.pathState p).y) < 0 := by
  have hR_diff : ∀ q, DifferentiableAt ℝ (R q) (x.ofLp q) := fun q ↦
    (hR q).differentiableAt (by norm_num)
  have hD_diff : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a) := fun a ↦
    (hD a).differentiableAt (by norm_num)
  dsimp only
  have hg_eq : (fun p ↦ ((distPcgRun arcSet R D x s k).pathState p).g) =
      (∇ (networkFlowCost arcSet R D) x).ofLp := funext fun p ↦ by
    rw [(distPcgRun_pathState_x_g_s arcSet R D x s k p).2.1]
    simpa only [distArcAccumulate_eq_arcFlow] using
      distPathGrad_eq_gradient_apply hR_diff hD_diff p
  rw [distDirectionalDeriv_eq_dotProduct, hg_eq]
  exact distPcgRun_dotProduct_grad_lt_zero hR hD hH hs hg hk

/-- **Distributed candidate-stepsize objective evaluation round**: for candidate stepsize `γ : ℝ`,
path processors send `x_p + γ * y_p` to incident arc processors to compute `f_a(x + γ y)` and
tree-reduce `F(x + γ y) = ∑ p, R_p(x_p + γ y_p) + ∑ a, D_a(f_a(x + γ y))`. -/
noncomputable def distEvalStepCost [Fintype A] (arcSet : P → Finset A) (R : P → ℝ → ℝ)
    (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (y : P → ℝ) (γ : ℝ) : ℝ :=
  let xTrial : P → ℝ := fun p ↦ x.ofLp p + γ * y p
  let fTrial : A → ℝ := distArcAccumulate arcSet xTrial
  distTreeSum (fun p ↦ R p (xTrial p)) + distTreeSum (fun a ↦ D a (fTrial a))
theorem distEvalStepCost_def [Fintype A] (arcSet : P → Finset A) (R : P → ℝ → ℝ) (D : A → ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (y : P → ℝ) (γ : ℝ) :
    distEvalStepCost arcSet R D x y γ =
      (let xTrial : P → ℝ := fun p ↦ x.ofLp p + γ * y p
       let fTrial : A → ℝ := distArcAccumulate arcSet xTrial
       distTreeSum (fun p ↦ R p (xTrial p)) + distTreeSum (fun a ↦ D a (fTrial a))) := rfl

/-- Single-round distributed stepsize evaluation equals `networkFlowCost` at `x + γ y`. -/
@[simp, grind =] theorem distEvalStepCost_eq_networkFlowCost [Fintype A] (arcSet : P → Finset A)
    (R : P → ℝ → ℝ) (D : A → ℝ → ℝ) (x : EuclideanSpace ℝ P) (y : P → ℝ) (γ : ℝ) :
    distEvalStepCost arcSet R D x y γ =
      networkFlowCost arcSet R D (WithLp.toLp 2 (x.ofLp + γ • y)) := by
  simp only [distEvalStepCost_def, distTreeSum_def, networkFlowCost_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, distArcAccumulate_eq_arcFlow]
  rfl

/-- **Distributed Armijo stepsize descent guarantee**: whenever `distDirectionalDeriv g y < 0`,
there exists a positive stepsize threshold `γ₀ > 0` such that every `γ ∈ Ioo 0 γ₀` achieves
strict cost reduction `distEvalStepCost arcSet R D x y γ < networkFlowCost arcSet R D x`. -/
theorem exists_stepsize_distEvalStepCost_lt [Fintype A] {arcSet : P → Finset A}
    {R : P → ℝ → ℝ} {D : A → ℝ → ℝ} {x : EuclideanSpace ℝ P}
    (hR : ∀ p, DifferentiableAt ℝ (R p) (x.ofLp p))
    (hD : ∀ a, DifferentiableAt ℝ (D a) (arcFlow arcSet x.ofLp a)) {y : P → ℝ}
    (hdesc : distDirectionalDeriv (∇ (networkFlowCost arcSet R D) x).ofLp y < 0) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀,
      distEvalStepCost arcSet R D x y γ < networkFlowCost arcSet R D x := by
  let yLp : EuclideanSpace ℝ P := WithLp.toLp 2 y
  have hline : HasFDerivAt (fun γ : ℝ ↦ x + γ • yLp)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight yLp) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const yLp).const_add x
  have hgrad_eq := (hasGradientAt_networkFlowCost hR hD).gradient
  have hfd : HasFDerivAt (networkFlowCost arcSet R D)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P) (∇ (networkFlowCost arcSet R D) x))
      (x + (0 : ℝ) • yLp) := by
    rw [hgrad_eq]; simpa only [zero_smul, add_zero] using
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_networkFlowCost hR hD)
  have hcomp : HasFDerivAt (fun γ : ℝ ↦ networkFlowCost arcSet R D (x + γ • yLp))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ P) (∇ (networkFlowCost arcSet R D) x)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight yLp)) 0 := by
    exact hfd.comp (0 : ℝ) hline
  have hderiv0 : HasDerivAt (fun γ : ℝ ↦ networkFlowCost arcSet R D (x + γ • yLp))
      ((∇ (networkFlowCost arcSet R D) x).ofLp ⬝ᵥ y) 0 := by
    refine hcomp.hasDerivAt.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, yLp]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm (y p) _
  have htend := hderiv0.tendsto_slope_zero_right
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      γ⁻¹ • (networkFlowCost arcSet R D (x + γ • yLp) -
        networkFlowCost arcSet R D (x + (0 : ℝ) • yLp)) < 0 := by
    simpa only [zero_add] using
      htend.eventually (Iio_mem_nhds (by simpa [distDirectionalDeriv_eq_dotProduct] using hdesc))
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev with ⟨γ₀, hγ₀_pos, hγ₀⟩
  refine ⟨γ₀, hγ₀_pos, fun γ hγ ↦ ?_⟩
  have hslope := hγ₀ hγ
  simp only [zero_smul, add_zero, smul_eq_mul] at hslope
  have hsub_neg : networkFlowCost arcSet R D (x + γ • yLp) - networkFlowCost arcSet R D x < 0 :=
    ((mul_neg_iff.mp hslope).resolve_right
      (not_and.mpr fun h1 _ ↦ not_lt.mpr (inv_pos.mpr hγ.1).le h1)).2
  have hx_eq : x + γ • yLp = WithLp.toLp 2 (x.ofLp + γ • y) := by
    apply WithLp.ofLp_injective 2; rfl
  rw [distEvalStepCost_eq_networkFlowCost, ← hx_eq]; linarith

/-- Exact message count in a bidirectional path–arc exchange round (`2 * T`). -/
def distArcRoundMessages (arcSet : P → Finset A) : ℕ := 2 * totalPathArcTraversal arcSet
theorem distArcRoundMessages_def (arcSet : P → Finset A) :
    distArcRoundMessages arcSet = 2 * totalPathArcTraversal arcSet := rfl

end DescentStepsizeAndComplexity

section TreeMessages
/-- Exact message count in a spanning-tree convergecast-and-broadcast round (`2 * (|P| - 1)`). -/
def distTreeRoundMessages (P : Type*) [Fintype P] : ℕ := 2 * (Fintype.card P - 1)
theorem distTreeRoundMessages_def (P : Type*) [Fintype P] :
    distTreeRoundMessages P = 2 * (Fintype.card P - 1) := rfl
end TreeMessages

section IterMessages
variable {P A : Type*} [Fintype P]

/-- Exact number of messages per distributed PCG iteration: `2 * T + 2 * (2 * (|P| - 1))`. -/
def distPcgIterMessages (arcSet : P → Finset A) : ℕ :=
  distArcRoundMessages arcSet + 2 * distTreeRoundMessages P
theorem distPcgIterMessages_def (arcSet : P → Finset A) :
    distPcgIterMessages arcSet = distArcRoundMessages arcSet + 2 * distTreeRoundMessages P := rfl

/-- Upper bound `distPcgIterMessages arcSet ≤ 2 * T + 4 * |P|`. -/
theorem distPcgIterMessages_le_two_traversal_add_four_card (arcSet : P → Finset A) :
    distPcgIterMessages arcSet ≤ 2 * totalPathArcTraversal arcSet + 4 * Fintype.card P := by
  simp only [distPcgIterMessages_def, distArcRoundMessages_def, distTreeRoundMessages_def]; omega

/-- Linear-in-`T` message bound `distPcgIterMessages arcSet ≤ 6 * T` when every path traverses
at least one arc (`1 ≤ (arcSet p).card`). -/
theorem distPcgIterMessages_le_six_traversal {arcSet : P → Finset A}
    (hne : ∀ p : P, 1 ≤ (arcSet p).card) :
    distPcgIterMessages arcSet ≤ 6 * totalPathArcTraversal arcSet := by
  have hcard_le : Fintype.card P ≤ totalPathArcTraversal arcSet := by
    rw [totalPathArcTraversal_def, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p _ ↦ hne p
  have h1 := distPcgIterMessages_le_two_traversal_add_four_card arcSet
  omega

/-- Per-iteration distributed PCG message bound on multi-commodity directed-graph simple paths
(`TauCeti.SimplePath`). -/
theorem distPcgIterMessages_simplePathArcSet_le {V : Type*} {Q : V → V → Type*} {ι : Type*}
    [Finite V] [∀ u v, Finite (Q u v)] [Fintype ι] (s t : ι → V) :
    distPcgIterMessages (simplePathArcSet (Q := Q) s t) ≤
      2 * (∑ kp : (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)), kp.2.1.length) +
        4 * Fintype.card (Σ k : ι, TauCeti.SimplePath Q (s k) (t k)) := by
  rw [← totalPathArcTraversal_simplePathArcSet]
  exact distPcgIterMessages_le_two_traversal_add_four_card (simplePathArcSet s t)

end IterMessages

/-! ### 4. Concrete Multi-Commodity Distributed Execution Witness -/

section Fin3DistributedWitness

private def fin3DistDagHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))
private instance instFintypeFin3DistDagHom (u v : Fin 3) : Fintype (fin3DistDagHom u v) := by
  unfold fin3DistDagHom; infer_instance
private lemma deriv_dist_quad_penalty :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2) = fun z : ℝ ↦ z - 1 :=
  funext fun z ↦
    (((((hasDerivAt_id' z).sub_const (1 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by push_cast; ring)).deriv
private lemma deriv2_dist_quad_penalty (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2)) z = 1 := by
  rw [deriv_dist_quad_penalty]; simp [((hasDerivAt_id' z).sub_const (1 : ℝ)).deriv]
private lemma deriv_dist_quartic_congestion :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4) = fun z : ℝ ↦ z + z ^ 3 :=
  funext fun z ↦
    (((((hasDerivAt_id' z).fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
      (((hasDerivAt_id' z).fun_pow 4).const_mul (1 / 4 : ℝ))).congr_deriv
      (by push_cast; ring)).deriv
private lemma deriv2_dist_quartic_congestion (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 4)) z = 1 + 3 * z ^ 2 := by
  rw [deriv_dist_quartic_congestion]
  exact (((hasDerivAt_id' z).fun_add ((hasDerivAt_id' z).fun_pow 3)).congr_deriv
    (by push_cast; ring)).deriv

/-- **Concrete multi-commodity distributed execution witness on `Fin 3` (`TauCeti.SimplePath`)**:
on the 3-vertex 2-commodity directed graph (`0 → 1`, `1 → 2`, `0 → 2`), both unpreconditioned
(`s p = 1`) and diagonal-Hessian preconditioned (`s p = (H p p)⁻¹`) synchronous distributed PCG
produce a strict descent direction after `1` round, terminate in `k = Fintype.card P` rounds with
each path processor `p` holding its exact component `(y_N)_p` of the unique nonzero pure Newton
direction and residual `0`, and use `≤ 6 * T` messages per iteration. -/
theorem exists_fin3_multicommodity_distPcg_newton_witness :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (s t : Fin 2 → Fin 3)
      (_ : DecidableEq (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)))
      (R : (Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)) → ℝ → ℝ)
      (D : (Σ u v : Fin 3, Q u v) → ℝ → ℝ),
      let arcSet := simplePathArcSet (Q := Q) s t
      let F := networkFlowCost arcSet R D
      let P := Σ k : Fin 2, TauCeti.SimplePath Q (s k) (t k)
      let H := Optimization.hessianMatrix F 0
      let g := (∇ F 0).ofLp
      let sDiag : P → ℝ := fun p ↦ (H p p)⁻¹
      let yDist := fun p ↦ ((distPcgRun arcSet R D 0 sDiag (Fintype.card P)).pathState p).y
      H.PosDef ∧ IsPureNewtonDirection F 0 yDist ∧ yDist ≠ 0 ∧ distDirectionalDeriv g yDist < 0 ∧
      (∀ p : P, ((distPcgRun arcSet R D 0 sDiag (Fintype.card P)).pathState p).r = 0) ∧
      distDirectionalDeriv g (fun p ↦ ((distPcgRun arcSet R D 0 (fun _ ↦ 1) 1).pathState p).y) < 0 ∧
      distPcgIterMessages arcSet ≤ 6 * totalPathArcTraversal arcSet := by
  classical
  let s : Fin 2 → Fin 3 := fun _ ↦ 0
  let t : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 2 else 1
  let P := Σ k : Fin 2, TauCeti.SimplePath fin3DistDagHom (s k) (t k)
  let A := Σ u v : Fin 3, fin3DistDagHom u v
  let R : P → ℝ → ℝ := fun _ z ↦ (1 / 2 : ℝ) * (z - 1) ^ 2
  let D : A → ℝ → ℝ := fun _ f ↦ (1 / 2 : ℝ) * f ^ 2 + (1 / 4 : ℝ) * f ^ 4
  let arcSet := simplePathArcSet (Q := fin3DistDagHom) s t
  let F := networkFlowCost arcSet R D
  have hR_cd : ∀ p : P, ContDiff ℝ 2 (R p) := fun _ ↦
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hD_cd : ∀ a : A, ContDiff ℝ 2 (D a) := fun _ ↦
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  have hR_at : ∀ p : P, ContDiffAt ℝ 2 (R p) ((0 : EuclideanSpace ℝ P).ofLp p) := fun p ↦
    (hR_cd p).contDiffAt
  have hD_at : ∀ a : A, ContDiffAt ℝ 2 (D a)
      (arcFlow arcSet (0 : EuclideanSpace ℝ P).ofLp a) := fun a ↦ (hD_cd a).contDiffAt
  have hpd : (Optimization.hessianMatrix F 0).PosDef :=
    posDef_hessianMatrix_networkFlowCost_of_path_pos hR_at hD_at
      (fun _ ↦ by dsimp [R]; rw [deriv2_dist_quad_penalty]; norm_num)
      (fun _ ↦ by dsimp [D]; rw [deriv2_dist_quartic_congestion]; positivity)
  have e01 : fin3DistDagHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let kp₂ : P := ⟨1, TauCeti.SimplePath.single e01 (by decide)⟩
  have hgrad_ne : (∇ F 0).ofLp ≠ 0 := fun hg0 ↦ by
    have hkp2 : (∇ F 0).ofLp kp₂ = 0 := congr_fun hg0 kp₂
    have hgrad_kp2 : (∇ F 0).ofLp kp₂ = -1 := by
      rw [gradient_networkFlowCost_apply (fun p ↦ (hR_at p).differentiableAt (by norm_num))
        (fun a ↦ (hD_at a).differentiableAt (by norm_num)) kp₂]
      change deriv (R kp₂) ((0 : P → ℝ) kp₂) +
        ∑ a ∈ simplePathArcSet s t kp₂, deriv (D a) (arcFlow (simplePathArcSet s t) 0 a) = -1
      simp only [Pi.zero_apply, arcFlow_zero]; dsimp [R, D]
      rw [deriv_dist_quad_penalty, deriv_dist_quartic_congestion]; simp
    linarith [hkp2, hgrad_kp2]
  have hnewton := isPureNewtonDirection_distPcgRun_diagInv_of_card_le hR_at hD_at hpd le_rfl
  let sDiag : P → ℝ := fun p ↦ (Optimization.hessianMatrix F 0 p p)⁻¹
  let yDist : P → ℝ := fun p ↦ ((distPcgRun arcSet R D 0 sDiag (Fintype.card P)).pathState p).y
  have hy_ne : yDist ≠ 0 := fun hy0 ↦ hgrad_ne <| by
    have hsys := hnewton.1
    change Optimization.hessianMatrix F 0 *ᵥ yDist = -(∇ F 0).ofLp at hsys
    rwa [hy0, Matrix.mulVec_zero, eq_comm, neg_eq_zero] at hsys
  have hdesc_newton : distDirectionalDeriv (∇ F 0).ofLp yDist < 0 := by
    rw [distDirectionalDeriv_eq_dotProduct]
    have hpos : 0 < star yDist ⬝ᵥ (Optimization.hessianMatrix F 0 *ᵥ yDist) :=
      hpd.dotProduct_mulVec_pos hy_ne
    have hsys : Optimization.hessianMatrix F 0 *ᵥ yDist = -(∇ F 0).ofLp := hnewton.1
    rw [star_trivial, hsys, dotProduct_neg, dotProduct_comm] at hpos; linarith
  have hdesc_one :
      distDirectionalDeriv (∇ F 0).ofLp
        (fun p ↦ ((distPcgRun arcSet R D 0 (fun _ ↦ 1) 1).pathState p).y) < 0 := by
    rw [distDirectionalDeriv_eq_dotProduct]
    exact distPcgRun_dotProduct_grad_lt_zero hR_at hD_at hpd (fun _ ↦ zero_lt_one) hgrad_ne le_rfl
  have hnonempty_arc : ∀ p : P, 1 ≤ (arcSet p).card := by
    rintro ⟨k, w, hp⟩
    fin_cases k <;> cases w <;> simp [s, t, arcSet, card_simplePathArcSet] at *
  exact ⟨fin3DistDagHom, instFintypeFin3DistDagHom, s, t, inferInstance, R, D,
    hpd, hnewton.1, hy_ne, hdesc_newton, hnewton.2, hdesc_one,
    distPcgIterMessages_le_six_traversal hnonempty_arc⟩

end Fin3DistributedWitness

end Papers.arxiv_1507_00702
