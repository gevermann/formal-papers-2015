module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial Differential Algebraic Equations, Lyapunov Stability, and SOS Certification

This module formalizes Section II (Basic Concepts and Background) of `ecc_v8.tex`
(`arXiv:1503.07541v1`), developing polynomial DAE vector fields, Lyapunov stability on
semi-algebraic constraint sets, region-of-attraction (ROA) estimates, sum-of-squares cones,
finite quadratic modules, Putinar's Positivstellensatz, and SOS Lyapunov certification under
standard Lean axioms.

## Main declarations

1. **Polynomial vector evaluation, gradients, Lie derivatives, and regularity**:
   `evalVec`, `polyGrad`, `polyLieDeriv`, `hasFDerivAt_eval_poly`, `contDiff_eval_poly`,
   `continuous_evalVec`, `locallyLipschitzOn_evalVec`, `eval_polyLieDeriv`.
2. **Polynomial DAE manifold, semi-algebraic domain, and Lyapunov asymptotic stability**:
   `daeManifold`, `isClosed_daeManifold`, `semiAlgebraicDomain`, `isClosed_semiAlgebraicDomain`,
   `asympStableOn_of_polyDAE_lyapunov`.
3. **Region-of-attraction (ROA) invariance, convergence, and scaling**:
   `roaSet`, `roaSet_isForwardInvariantOn`, `roaSet_tendsto_zero_of_isCompact`, `roaSet_unit_scale`.
4. **SOS cones, finite quadratic modules, Putinar's theorem, and SOS Lyapunov certification**:
   `sosCone`, `isSumSq_iff_exists_fin_sq`, `finQuadraticModule`,
   `finQuadraticModule_eq_quadraticModuleClosure`, `putinar_compact_witness`,
   `putinar_compact_witness_euclidean`, `sum_mul_eq_mem_finQuadraticModule_posNeg`,
   `sos_lyap_mem_finQuadraticModule`, `sos_lyap_sound`, and the concrete planar circle-DAE witness
   `circleDamping_sos_witness`.

## Source correspondence

Corresponds to Section II of `ecc_v8.tex` (`arXiv:1503.07541v1`):
- Eq. (1), Eq. (2), Eq. (3), Theorem 1:
  `evalVec`, `daeManifold`, `semiAlgebraicDomain`, `asympStableOn_of_polyDAE_lyapunov`.
- Eq. (4), Eq. (5):
  `roaSet`, `roaSet_isForwardInvariantOn`, `roaSet_tendsto_zero_of_isCompact`, `roaSet_unit_scale`.
- Section II.B, Definition 1, Definition 2, Theorem 2, Eq. (8):
  `sosCone`, `isSumSq_iff_exists_fin_sq`, `finQuadraticModule`,
  `finQuadraticModule_eq_quadraticModuleClosure`, `putinar_compact_witness`,
  `putinar_compact_witness_euclidean`, `sum_mul_eq_mem_finQuadraticModule_posNeg`,
  `sos_lyap_mem_finQuadraticModule`, `sos_lyap_sound`.

## Formalization notes

In Theorem 1 (`ecc_v8.tex`), the domain $D$ defined in Eq. (2) is closed in $\mathbb{R}^m$ (and
in general has empty interior in $\mathbb{R}^m$ when equality constraints $G(z) = 0$ are present),
rather than open in $\mathbb{R}^m$. The formalization replaces the openness hypothesis on $D$ by
`MvPolynomial.eval 0 p < β` and `evalVec G 0 = 0`, together with differentiability of `V` at every
point of `D` and continuity of `fderiv ℝ V` on `D`.
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1503_07541

/-! ## 1. Polynomial Vector Fields, Gradients, Lie Derivatives, and Smoothness -/

section PolyCalculus

/-- Evaluate a `k`-tuple of `m`-variable real polynomials at `z : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def evalVec {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ MvPolynomial.eval z.ofLp (F j))

/-- Explicit definitional formula for `evalVec`. -/
theorem evalVec_def {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    evalVec F z =
      (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ MvPolynomial.eval z.ofLp (F j)) :=
  rfl

/-- Coordinate evaluation of `evalVec`. -/
@[simp, grind =]
theorem evalVec_apply {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (j : Fin k) :
    evalVec F z j = MvPolynomial.eval z.ofLp (F j) :=
  rfl

/-- Characterization of `evalVec F z = 0` in coordinates. -/
theorem evalVec_eq_zero_iff {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    evalVec F z = 0 ↔ ∀ j : Fin k, MvPolynomial.eval z.ofLp (F j) = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · simpa only [evalVec_apply, PiLp.zero_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) h
  · ext j
    simp [h j]

/-- Euclidean gradient vector of `p : MvPolynomial (Fin m) ℝ` at `z`, formed from formal partial
derivatives `MvPolynomial.pderiv`. -/
noncomputable def polyGrad {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ MvPolynomial.eval z.ofLp (MvPolynomial.pderiv j p))

/-- Explicit definitional formula for `polyGrad`. -/
theorem polyGrad_def {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    polyGrad p z =
      (EuclideanSpace.equiv (Fin m) ℝ).symm
        (fun j ↦ MvPolynomial.eval z.ofLp (MvPolynomial.pderiv j p)) :=
  rfl

/-- Coordinate evaluation of `polyGrad`. -/
@[simp, grind =]
theorem polyGrad_apply {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    polyGrad p z j = MvPolynomial.eval z.ofLp (MvPolynomial.pderiv j p) :=
  rfl

/-- Express `polyGrad p z` as `evalVec` applied to the partial-derivative tuple. -/
theorem polyGrad_eq_evalVec {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    polyGrad p z = evalVec (fun j ↦ MvPolynomial.pderiv j p) z :=
  rfl

/-- Polynomial Lie derivative $\nabla p \cdot F = \sum_k (\partial_{z_k} p) F_k$. -/
noncomputable def polyLieDeriv {m : ℕ} (F : Fin m → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ k : Fin m, MvPolynomial.pderiv k p * F k

/-- Explicit definitional formula for `polyLieDeriv`. -/
theorem polyLieDeriv_def {m : ℕ} (F : Fin m → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) :
    polyLieDeriv F p = ∑ k : Fin m, MvPolynomial.pderiv k p * F k :=
  rfl

/-- Pointwise coordinate sum formula for evaluating `polyLieDeriv F p`. -/
theorem eval_polyLieDeriv_eq_sum {m : ℕ} (F : Fin m → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval z.ofLp (polyLieDeriv F p) =
      ∑ k : Fin m, MvPolynomial.eval z.ofLp (MvPolynomial.pderiv k p) *
        MvPolynomial.eval z.ofLp (F k) := by
  simp [polyLieDeriv]

/-- Inner-product representation of `MvPolynomial.eval z.ofLp (polyLieDeriv F p)`. -/
theorem eval_polyLieDeriv_eq_inner {m : ℕ} (F : Fin m → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval z.ofLp (polyLieDeriv F p) = ⟪polyGrad p z, evalVec F z⟫_ℝ := by
  rw [eval_polyLieDeriv_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, evalVec_apply, polyGrad_apply, mul_comm]

private lemma hasFDerivAt_eval_pi {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (fun y : Fin m → ℝ ↦ MvPolynomial.eval y p)
      (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const r x
  | add p q ihp ihq =>
    refine ((ihp.add ihq).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ MvPolynomial.eval_add)
    ext v
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, map_add,
      smul_eq_mul, add_mul, Finset.sum_add_distrib]
  | mul_X p i ihp =>
    have hX : HasFDerivAt (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (MvPolynomial.X i))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        i).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ MvPolynomial.eval_X i)
    refine ((ihp.mul hX).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ MvPolynomial.eval_mul)
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      apply_ite (MvPolynomial.eval x), map_add, map_mul, map_zero, eval_X, mul_ite,
      ite_mul, mul_one, mul_zero, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Fréchet derivative of polynomial evaluation `z ↦ MvPolynomial.eval z.ofLp p` on
`EuclideanSpace ℝ (Fin m)` via `polyGrad`. -/
theorem hasFDerivAt_eval_poly {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval w.ofLp p)
      (innerSL ℝ (polyGrad p z)) z := by
  have hcomp := (hasFDerivAt_eval_pi p z.ofLp).comp z (EuclideanSpace.equiv (Fin m) ℝ).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply, smul_eq_mul,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Explicit formula for `fderiv ℝ` of polynomial evaluation on `EuclideanSpace ℝ (Fin m)`. -/
theorem fderiv_eval_poly {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval w.ofLp p) z =
      innerSL ℝ (polyGrad p z) :=
  (hasFDerivAt_eval_poly p z).fderiv

/-- Evaluating the polynomial Lie derivative `polyLieDeriv F p` at `z` equals the directional
derivative of `w ↦ MvPolynomial.eval w.ofLp p` along `evalVec F z`. -/
@[simp, grind =]
theorem eval_polyLieDeriv {m : ℕ} (F : Fin m → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval z.ofLp (polyLieDeriv F p) =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval w.ofLp p) z (evalVec F z) := by
  rw [eval_polyLieDeriv_eq_inner, fderiv_eval_poly, innerSL_apply_apply]

/-- Evaluation of any multivariate polynomial on `EuclideanSpace ℝ (Fin m)` is `C^∞`. -/
theorem contDiff_eval_poly {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q ihp ihq => simpa only [MvPolynomial.eval_add] using ihp.add ihq
  | mul_X p i ihp =>
    have hX : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp (X i)) := by
      simp_rw [MvPolynomial.eval_X]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa only [MvPolynomial.eval_mul] using ihp.mul hX

/-- Evaluation of a multivariate polynomial on `EuclideanSpace ℝ (Fin m)` is continuous. -/
theorem continuous_eval_poly {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp p) :=
  (contDiff_eval_poly p).continuous

/-- Every polynomial vector field `evalVec F` is `C^∞` on `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_evalVec {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ ⊤ (evalVec F) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦ contDiff_eval_poly (F j))

/-- Every polynomial vector field `evalVec F` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_evalVec {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ) :
    Continuous (evalVec F) :=
  (contDiff_evalVec F).continuous

/-- Every polynomial vector field `evalVec F` is globally locally Lipschitz on
`EuclideanSpace ℝ (Fin m)`. -/
theorem locallyLipschitz_evalVec {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ) :
    LocallyLipschitz (evalVec F) :=
  ((contDiff_evalVec F).of_le (by simp)).locallyLipschitz

/-- Every polynomial vector field `evalVec F` is locally Lipschitz on any subset `s`. -/
theorem locallyLipschitzOn_evalVec {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    LocallyLipschitzOn s (evalVec F) :=
  (locallyLipschitz_evalVec F).locallyLipschitzOn (s := s)

end PolyCalculus

/-! ## 2. Polynomial DAE Manifold, Semi-Algebraic Domain, and Lyapunov Stability -/

section PolyDAELyapunov

/-- Algebraic constraint manifold `{z | evalVec G z = 0}` of a polynomial DAE. -/
def daeManifold {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {z | evalVec G z = 0}

/-- Explicit definitional formula for `daeManifold`. -/
theorem daeManifold_def {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ) :
    daeManifold G = {z | evalVec G z = 0} :=
  rfl

/-- Membership characterization of `daeManifold`. -/
@[simp, grind =]
theorem mem_daeManifold_iff {m q : ℕ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ daeManifold G ↔ evalVec G z = 0 :=
  Iff.rfl

/-- Componentwise membership characterization of `daeManifold`. -/
theorem mem_daeManifold_iff_eval {m q : ℕ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ daeManifold G ↔ ∀ k : Fin q, MvPolynomial.eval z.ofLp (G k) = 0 :=
  evalVec_eq_zero_iff G z

/-- `daeManifold G` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_daeManifold {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ) :
    IsClosed (daeManifold G) :=
  isClosed_singleton.preimage (continuous_evalVec G)

/-- Semi-algebraic DAE domain `{z | 0 ≤ β - MvPolynomial.eval z.ofLp p ∧ z ∈ daeManifold G}`. -/
def semiAlgebraicDomain {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | 0 ≤ β - MvPolynomial.eval z.ofLp p ∧ z ∈ daeManifold G}

/-- Explicit definitional formula for `semiAlgebraicDomain`. -/
theorem semiAlgebraicDomain_def {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (β : ℝ) :
    semiAlgebraicDomain G p β =
      {z | 0 ≤ β - MvPolynomial.eval z.ofLp p ∧ z ∈ daeManifold G} :=
  rfl

/-- Membership characterization of `semiAlgebraicDomain`. -/
@[simp, grind =]
theorem mem_semiAlgebraicDomain_iff {m q : ℕ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β : ℝ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ semiAlgebraicDomain G p β ↔ 0 ≤ β - MvPolynomial.eval z.ofLp p ∧ z ∈ daeManifold G :=
  Iff.rfl

/-- Every point of `semiAlgebraicDomain G p β` lies on `daeManifold G`. -/
theorem semiAlgebraicDomain_subset_daeManifold {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (β : ℝ) :
    semiAlgebraicDomain G p β ⊆ daeManifold G :=
  fun _ hz ↦ hz.2

/-- `semiAlgebraicDomain G p β` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_semiAlgebraicDomain {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (β : ℝ) :
    IsClosed (semiAlgebraicDomain G p β) :=
  (isClosed_Ici.preimage (continuous_const.sub (continuous_eval_poly p))).inter
    (isClosed_daeManifold G)

private lemma exists_ball_subset_sublevel {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {β : ℝ}
    (hp_lt : MvPolynomial.eval 0 p < β) :
    ∃ r₀ > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r₀,
      0 ≤ β - MvPolynomial.eval z.ofLp p := by
  have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp p) 0 :=
    (continuous_eval_poly p).continuousAt
  have hmem : {z : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval z.ofLp p < β} ∈ 𝓝 (0 : _) :=
    hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa using hp_lt))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ρ / 2, half_pos hρ, fun z hz ↦ ?_⟩
  have hlt : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ) hz
  exact sub_nonneg.mpr (hball hlt).le

private lemma exists_first_norm_exit {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {T ε : ℝ} (hT : 0 ≤ T) (hx : ContinuousOn x (Set.Icc 0 T))
    (h0 : ‖x 0‖ < ε) (hT_ge : ε ≤ ‖x T‖) :
    ∃ tstar ∈ Set.Ioc 0 T, ‖x tstar‖ = ε ∧ ∀ s ∈ Set.Ico 0 tstar, ‖x s‖ < ε := by
  let A : Set ℝ := {s ∈ Set.Icc 0 T | ε ≤ ‖x s‖}
  let tstar := sInf A
  have hA_closed : IsClosed A :=
    (hx.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hmem : tstar ∈ A := hA_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hT_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hlt : ∀ s ∈ Set.Ico 0 tstar, ‖x s‖ < ε := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : ‖x tstar‖ ≤ ε := by
    have hne : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hpos]
      infer_instance
    exact le_of_tendsto
      ((hx.norm tstar hmem.1).mono
        fun s (hs : s ∈ Set.Ico 0 tstar) ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  exact ⟨tstar, ⟨hpos, hmem.1.2⟩, le_antisymm hle hmem.2, hlt⟩

private lemma polyDAE_lyapunov_traj_nonneg_and_antitone {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF0 : evalVec F 0 = 0)
    (hV0 : V 0 = 0)
    (hV_pos : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < V z)
    (hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ V z (evalVec F z)) :
    (∀ z ∈ semiAlgebraicDomain G p β, 0 ≤ V z) ∧
      (∀ z ∈ semiAlgebraicDomain G p β, fderiv ℝ V z (evalVec F z) ≤ 0) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases eq_or_ne z 0 with rfl | hne
    · exact hV0.symm.le
    · exact (hV_pos z hz hne).le
  · rcases eq_or_ne z 0 with rfl | hne
    · rw [hF0, map_zero]
    · linarith [hV_dot z hz hne]

/-- **Lyapunov asymptotic stability for polynomial DAEs**: on a semi-algebraic domain `D` around
`0` (characterized without false openness in `ℝ^m` via `MvPolynomial.eval 0 p < β` and
`evalVec G 0 = 0`), a continuously differentiable positive-definite Lyapunov function `V` with
strictly negative Lie derivative on `D \ {0}` certifies `ODE.IsAsympStableOn` at `0` on
`daeManifold G`. -/
theorem asympStableOn_of_polyDAE_lyapunov {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF0 : evalVec F 0 = 0) (hG0 : evalVec G 0 = 0)
    (hp_lt : MvPolynomial.eval 0 p < β)
    (hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ V z)
    (hV_cont : ContinuousOn (fderiv ℝ V) (semiAlgebraicDomain G p β))
    (hV0 : V 0 = 0)
    (hV_pos : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < V z)
    (hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ V z (evalVec F z)) :
    ODE.IsAsympStableOn (evalVec F) (daeManifold G) 0 := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := exists_ball_subset_sublevel hp_lt
  let D := semiAlgebraicDomain G p β
  let K₀ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 r₀ ∩ daeManifold G
  have hK₀_sub : K₀ ⊆ D := fun z hz ↦ ⟨hr₀_sub z hz.1, hz.2⟩
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) r₀).inter_right (isClosed_daeManifold G)
  have h0D : (0 : EuclideanSpace ℝ (Fin m)) ∈ D := by
    refine ⟨sub_nonneg.mpr ?_, hG0⟩
    simpa using hp_lt.le
  have hV_contD : ContinuousOn V D := fun z hz ↦ (hV_diff z hz).continuousAt.continuousWithinAt
  obtain ⟨hV_nonneg, hV_deriv_nonpos⟩ :=
    polyDAE_lyapunov_traj_nonneg_and_antitone hF0 hV0 hV_pos hV_dot
  have hlyap : ODE.IsLyapunovStableOn (evalVec F) (daeManifold G) 0 := fun ε hε ↦ by
    let ε' : ℝ := min ε r₀
    have hε'_pos : 0 < ε' := lt_min hε hr₀
    have hε'_le : ε' ≤ r₀ := min_le_right _ _
    let S : Set (EuclideanSpace ℝ (Fin m)) := {z ∈ daeManifold G | ‖z‖ = ε'}
    have hS_sub : S ⊆ K₀ := fun z hz ↦ ⟨by simp [hz.2, hε'_le], hz.1⟩
    have hS_compact : IsCompact S := hK₀_compact.of_isClosed_subset
      ((isClosed_daeManifold G).inter (isClosed_singleton.preimage continuous_norm)) hS_sub
    obtain ⟨mval, hmval_pos, hmval_le⟩ :
        ∃ mval : ℝ, 0 < mval ∧ ∀ z ∈ S, mval ≤ V z := by
      rcases S.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun z hz ↦ False.elim (hemp.subset hz)⟩
      · obtain ⟨zstar, hzstar, hmin⟩ :=
          hS_compact.exists_isMinOn hne (hV_contD.mono (hS_sub.trans hK₀_sub))
        have hzne : zstar ≠ 0 := by
          intro h0
          have hn : ‖zstar‖ = ε' := hzstar.2
          rw [h0, norm_zero] at hn
          linarith
        exact ⟨V zstar, hV_pos zstar (hK₀_sub (hS_sub hzstar)) hzne, fun z hz ↦ hmin hz⟩
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.mp (hV_diff 0 h0D).continuousAt mval
      hmval_pos
    refine ⟨min δ₁ ε', lt_min hδ₁ hε'_pos, fun x₀ _ hdist x hx T hT ↦ ?_⟩
    suffices hlt : dist (x T) 0 < ε' from hlt.trans_le (min_le_left _ _)
    by_contra hnot
    rw [dist_zero_right] at hnot
    have h0_lt : ‖x 0‖ < ε' := by
      rw [hx.apply_zero, ← dist_zero_right]
      exact hdist.trans_le (min_le_right _ _)
    obtain ⟨tstar, htstar, htstar_eq, hbefore⟩ := exists_first_norm_exit hT
      (hx.continuousOn.mono Set.Icc_subset_Ici_self) h0_lt (not_lt.mp hnot)
    have hstay : ∀ s ∈ Set.Icc 0 tstar, x s ∈ K₀ := fun s hs ↦ by
      have hnorm_le : ‖x s‖ ≤ ε' := by
        rcases hs.2.eq_or_lt with rfl | hlt
        · exact htstar_eq.le
        · exact (hbefore s ⟨hs.1, hlt⟩).le
      exact ⟨by simp [hnorm_le.trans hε'_le], hx.mem_domain hs.1⟩
    have hanti : AntitoneOn (V ∘ x) (Set.Icc 0 tstar) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar)
        (hV_contD.comp (hx.continuousOn.mono Set.Icc_subset_Ici_self)
          fun s hs ↦ hK₀_sub (hstay s hs))
        (f' := fun s ↦ fderiv ℝ V (x s) (evalVec F (x s))) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hsD : x s ∈ D := hK₀_sub (hstay s (Set.Ioo_subset_Icc_self hs))
        exact ((hV_diff (x s) hsD).hasFDerivAt.comp_hasDerivAt s
          (hx.hasDerivAt hs.1)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        exact hV_deriv_nonpos (x s) (hK₀_sub (hstay s (Set.Ioo_subset_Icc_self hs)))
    have hV_le : V (x tstar) ≤ V x₀ := by
      simpa only [Function.comp_def, hx.apply_zero] using
        hanti ⟨le_rfl, htstar.1.le⟩ ⟨htstar.1.le, le_rfl⟩ htstar.1.le
    have hx₀_lt : V x₀ < mval := by
      have h := hδ₁_lt (hdist.trans_le (min_le_left _ _))
      rw [hV0, Real.dist_eq, sub_zero] at h
      exact (abs_lt.mp h).2
    have hm_le : mval ≤ V (x tstar) := hmval_le (x tstar) ⟨hx.mem_domain htstar.1.le, htstar_eq⟩
    linarith
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap r₀ hr₀
  refine ⟨hlyap, δ₀, hδ₀, fun x₀ _ hdist x hx ↦ ?_⟩
  have hstay : ∀ t, 0 ≤ t → x t ∈ K₀ := fun t ht ↦
    ⟨by simpa [dist_zero_right] using (htrap x₀ (hx.apply_zero ▸ hx.mem_domain le_rfl)
      hdist x hx t ht).le, hx.mem_domain ht⟩
  have hVx_cont : ContinuousOn (V ∘ x) (Set.Ici 0) :=
    hV_contD.comp hx.continuousOn fun t ht ↦ hK₀_sub (hstay t ht)
  have hVx_anti : AntitoneOn (V ∘ x) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hVx_cont
      (f' := fun t ↦ fderiv ℝ V (x t) (evalVec F (x t))) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hV_diff (x t) (hK₀_sub (hstay t ht.le))).hasFDerivAt.comp_hasDerivAt t
        (hx.hasDerivAt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hV_deriv_nonpos (x t) (hK₀_sub (hstay t ht.le))
  have hVx_zero : Tendsto (V ∘ x) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun η hη ↦ by
    have hV_small : ∃ T ≥ (0 : ℝ), V (x T) < η := by
      by_contra hnot
      push Not at hnot
      let Kη : Set (EuclideanSpace ℝ (Fin m)) := {z ∈ K₀ | η ≤ V z}
      have hKη_compact : IsCompact Kη := hK₀_compact.of_isClosed_subset
        ((hV_contD.mono hK₀_sub).preimage_isClosed_of_isClosed hK₀_compact.isClosed isClosed_Ici)
        (fun _ hz ↦ hz.1)
      have hKη_ne : Kη.Nonempty := ⟨x 0, hstay 0 le_rfl, hnot 0 le_rfl⟩
      have hdot_cont : ContinuousOn (fun z ↦ -fderiv ℝ V z (evalVec F z)) Kη :=
        ((hV_cont.mono (fun _ (hz : _ ∈ Kη) ↦ hK₀_sub hz.1)).clm_apply
          (continuous_evalVec F).continuousOn).neg
      obtain ⟨zstar, hzstar, hzstar_min⟩ := hKη_compact.exists_isMinOn hKη_ne hdot_cont
      have hzne : zstar ≠ 0 := by
        intro h0
        have hle : η ≤ V zstar := hzstar.2
        rw [h0, hV0] at hle
        linarith
      let c : ℝ := -fderiv ℝ V zstar (evalVec F zstar)
      have hc_pos : 0 < c := hV_dot zstar (hK₀_sub hzstar.1) hzne
      have hshift_anti : AntitoneOn (fun t ↦ V (x t) + c * t) (Set.Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (hVx_cont.add (continuousOn_const.mul continuousOn_id))
          (f' := fun t ↦ fderiv ℝ V (x t) (evalVec F (x t)) + c) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici] at ht
          have hdx := ((hV_diff (x t) (hK₀_sub (hstay t ht.le))).hasFDerivAt.comp_hasDerivAt t
            (hx.hasDerivAt ht))
          have hdc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
            simpa using (hasDerivAt_id t).const_mul c
          exact (hdx.add hdc).hasDerivWithinAt
        · rw [interior_Ici] at ht
          have hmem : x t ∈ Kη := ⟨hstay t ht.le, hnot t ht.le⟩
          have hc_le : c ≤ -fderiv ℝ V (x t) (evalVec F (x t)) := hzstar_min hmem
          linarith
      let T₁ : ℝ := max 0 ((V (x 0) + 1) / c)
      have hT₁ : 0 ≤ T₁ := le_max_left _ _
      have hshift := hshift_anti le_rfl hT₁ hT₁
      simp only [mul_zero, add_zero] at hshift
      have h1 : V (x 0) + 1 ≤ c * T₁ := (mul_div_cancel₀ (V (x 0) + 1) hc_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le)
      linarith [hV_nonneg (x T₁) (hK₀_sub (hstay T₁ hT₁))]
    obtain ⟨T, hT0, hVT⟩ := hV_small
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [Real.dist_eq, sub_zero, Function.comp_def,
      abs_of_nonneg (hV_nonneg (x t) (hK₀_sub (hstay t ht0)))]
    exact (hVx_anti hT0 ht0 ht).trans_lt hVT
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let Lε : Set (EuclideanSpace ℝ (Fin m)) := {z ∈ K₀ | ε ≤ ‖z‖}
  have hLε_compact : IsCompact Lε := hK₀_compact.of_isClosed_subset
    (hK₀_compact.isClosed.inter (isClosed_Ici.preimage continuous_norm)) (fun _ hz ↦ hz.1)
  obtain ⟨mval, hmval_pos, hmval_le⟩ :
      ∃ mval : ℝ, 0 < mval ∧ ∀ z ∈ Lε, mval ≤ V z := by
    rcases Lε.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun z hz ↦ False.elim (hemp.subset hz)⟩
    · obtain ⟨zstar, hzstar, hmin⟩ :=
        hLε_compact.exists_isMinOn hne (hV_contD.mono (fun _ hz ↦ hK₀_sub hz.1))
      have hzne : zstar ≠ 0 := by
        intro h0
        have hn : ε ≤ ‖zstar‖ := hzstar.2
        rw [h0, norm_zero] at hn
        linarith
      exact ⟨V zstar, hV_pos zstar (hK₀_sub hzstar.1) hzne, fun z hz ↦ hmin hz⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hVx_zero mval hmval_pos
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hVt : V (x t) < mval := by
    have h1 := hT t ((le_max_left T 0).trans ht)
    rwa [Function.comp_def, Real.dist_eq, sub_zero,
      abs_of_nonneg (hV_nonneg (x t) (hK₀_sub (hstay t ht0)))] at h1
  rw [dist_zero_right]
  by_contra hnot
  linarith [hmval_le (x t) ⟨hstay t ht0, not_lt.mp hnot⟩]

end PolyDAELyapunov

/-! ## 3. Region of Attraction (ROA) Estimates -/

section ROAEstimates

/-- Sublevel-set estimate of the region of attraction (ROA) on `daeManifold G`:
`{z | z ∈ daeManifold G ∧ V z ≤ γ}`. -/
def roaSet {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | z ∈ daeManifold G ∧ V z ≤ γ}

/-- Explicit definitional formula for `roaSet`. -/
theorem roaSet_def {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (γ : ℝ) :
    roaSet G V γ = {z | z ∈ daeManifold G ∧ V z ≤ γ} :=
  rfl

/-- Membership characterization of `roaSet`. -/
@[simp, grind =]
theorem mem_roaSet_iff {m q : ℕ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {V : EuclideanSpace ℝ (Fin m) → ℝ} {γ : ℝ} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ roaSet G V γ ↔ z ∈ daeManifold G ∧ V z ≤ γ :=
  Iff.rfl

/-- Every point of `roaSet G V γ` lies on `daeManifold G`. -/
theorem roaSet_subset_daeManifold {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (γ : ℝ) :
    roaSet G V γ ⊆ daeManifold G :=
  fun _ hz ↦ hz.1

/-- Rescaling a Lyapunov function by `γ > 0` turns `roaSet G V γ` into the unit sublevel set
`roaSet G (fun z ↦ V z / γ) 1`. -/
theorem roaSet_unit_scale {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    roaSet G (fun z ↦ V z / γ) 1 = roaSet G V γ := by
  ext z
  simp [roaSet, div_le_one hγ]

/-- Closedness of `roaSet G V γ` when `roaSet G V γ ⊆ D` and `V` is differentiable on `D`. -/
theorem isClosed_roaSet_of_subset {m q : ℕ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β γ : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hsub : roaSet G V γ ⊆ semiAlgebraicDomain G p β)
    (hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ V z) :
    IsClosed (roaSet G V γ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  have huD : ∀ n, u n ∈ semiAlgebraicDomain G p β := fun n ↦ hsub (hu n)
  have hzD : z ∈ semiAlgebraicDomain G p β :=
    (isClosed_semiAlgebraicDomain G p β).isSeqClosed huD hlim
  have hVz : Tendsto (fun n ↦ V (u n)) atTop (𝓝 (V z)) :=
    (hV_diff z hzD).continuousAt.tendsto.comp hlim
  exact ⟨hzD.2, le_of_tendsto hVz (Eventually.of_forall fun n ↦ (hu n).2)⟩

/-- Forward invariance of `roaSet G V γ` on `daeManifold G` for `0 < γ` when `roaSet G V γ ⊆ D`,
proved by first-exit barrier contradiction at `V (x tstar) = γ`. -/
theorem roaSet_isForwardInvariantOn_of_pos {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β γ : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hγ : 0 < γ) (hsub : roaSet G V γ ⊆ semiAlgebraicDomain G p β)
    (hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ V z)
    (hV0 : V 0 = 0)
    (hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ V z (evalVec F z)) :
    ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (roaSet G V γ) := by
  intro x₀ hx₀ x hx T hT
  by_contra hnot
  have hclosed : IsClosed (roaSet G V γ) := isClosed_roaSet_of_subset hsub hV_diff
  let A : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, x s ∈ roaSet G V γ}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rwa [hx.apply_zero]⟩
  have hAbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup A
  have htstar_ge : 0 ≤ tstar := le_csSup hAbdd h0A
  have htstar_le : tstar ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hpre : ∀ s ∈ Set.Ico 0 tstar, x s ∈ roaSet G V γ := fun s hs ↦ by
    obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hs.2
    exact htA.2 s ⟨hs.1, hst.le⟩
  have hxtstar : x tstar ∈ roaSet G V γ := by
    rcases htstar_ge.eq_or_lt with h0 | hpos
    · rw [← h0, hx.apply_zero]; exact hx₀
    · have hne : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      have hcont : ContinuousWithinAt x (Set.Ico 0 tstar) tstar :=
        (hx.continuousOn tstar htstar_ge).mono fun _ hs ↦ hs.1
      exact hclosed.mem_of_tendsto hcont (eventually_nhdsWithin_of_forall fun _ hs ↦ hpre _ hs)
  have htstarA : tstar ∈ A := ⟨⟨htstar_ge, htstar_le⟩, fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact hxtstar
    · exact hpre s ⟨hs.1, hlt⟩⟩
  have htstar_lt : tstar < T := lt_of_le_of_ne htstar_le fun hEq ↦ by
    rw [hEq] at hxtstar; exact hnot hxtstar
  have hxtstar_D : x tstar ∈ semiAlgebraicDomain G p β := hsub hxtstar
  have hV_eq : V (x tstar) = γ := by
    refine le_antisymm hxtstar.2 (by_contra fun hlt ↦ ?_)
    push Not at hlt
    have hcont : ContinuousWithinAt (V ∘ x) (Set.Ici tstar) tstar :=
      ((hV_diff (x tstar) hxtstar_D).continuousAt.comp_continuousWithinAt
        ((hx.continuousOn tstar htstar_ge).mono (Set.Ici_subset_Ici.mpr htstar_ge)))
    obtain ⟨δ, hδ, hV_lt⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (Iio_mem_nhds hlt))
    let t₁ : ℝ := min T (tstar + δ / 2)
    have htstar_lt1 : tstar < t₁ := lt_min htstar_lt (by linarith)
    have ht₁A : t₁ ∈ A := ⟨⟨htstar_ge.trans htstar_lt1.le, min_le_left _ _⟩, fun s hs ↦ by
      rcases le_or_gt s tstar with hle | hgt
      · exact htstarA.2 s ⟨hs.1, hle⟩
      · refine ⟨hx.mem_domain hs.1, le_of_lt (hV_lt ⟨?_, hgt.le⟩)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        have hle1 : s ≤ tstar + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith⟩
    exact not_lt_of_ge (le_csSup hAbdd ht₁A) htstar_lt1
  have hne0 : x tstar ≠ 0 := by
    intro h0
    rw [h0, hV0] at hV_eq
    linarith
  have hd_neg : fderiv ℝ V (x tstar) (evalVec F (x tstar)) < 0 := by
    have h := hV_dot (x tstar) hxtstar_D hne0
    linarith
  have hderiv : HasDerivWithinAt (V ∘ x) (fderiv ℝ V (x tstar) (evalVec F (x tstar)))
      (Set.Ici tstar) tstar :=
    (hV_diff (x tstar) hxtstar_D).hasFDerivAt.comp_hasDerivWithinAt tstar
      (hx.hasDerivWithinAt_Ici htstar_ge)
  have hslope : Tendsto (slope (V ∘ x) tstar) (𝓝[>] tstar)
      (𝓝 (fderiv ℝ V (x tstar) (evalVec F (x tstar)))) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
  obtain ⟨δ, hδ, hneg_slope⟩ := Metric.mem_nhdsWithin_iff.mp (hslope (Iio_mem_nhds hd_neg))
  let t₁ : ℝ := min T (tstar + δ / 2)
  have htstar_lt1 : tstar < t₁ := lt_min htstar_lt (by linarith)
  have ht₁A : t₁ ∈ A := ⟨⟨htstar_ge.trans htstar_lt1.le, min_le_left _ _⟩, fun s hs ↦ by
    rcases le_or_gt s tstar with hle | hgt
    · exact htstarA.2 s ⟨hs.1, hle⟩
    · refine ⟨hx.mem_domain hs.1, ?_⟩
      have hs_mem : s ∈ Metric.ball tstar δ ∩ Set.Ioi tstar := by
        refine ⟨?_, hgt⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        have hle1 : s ≤ tstar + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
      have hsl : slope (V ∘ x) tstar s < 0 := hneg_slope hs_mem
      rw [slope_def_field] at hsl
      have hdiff_neg : (V ∘ x) s - (V ∘ x) tstar < 0 :=
        (div_neg_iff.mp hsl).elim (fun h ↦ by linarith [h.2, hgt]) (fun h ↦ h.1)
      change V (x s) - V (x tstar) < 0 at hdiff_neg
      linarith [hV_eq]⟩
  exact not_lt_of_ge (le_csSup hAbdd ht₁A) htstar_lt1

/-- Unconditional forward invariance of `roaSet G V γ` on `daeManifold G` for `0 ≤ γ` when
`roaSet G V γ ⊆ D` (including `γ = 0` via `ODE.eqOn_Ici_of_locallyLipschitzOn`). -/
theorem roaSet_isForwardInvariantOn {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β γ : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hγ : 0 ≤ γ) (hsub : roaSet G V γ ⊆ semiAlgebraicDomain G p β)
    (hF0 : evalVec F 0 = 0)
    (hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ V z)
    (hV0 : V 0 = 0)
    (hV_pos : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < V z)
    (hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ V z (evalVec F z)) :
    ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (roaSet G V γ) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · intro x₀ hx₀ x hx t ht
    have hx₀0 : x₀ = 0 := by
      by_contra hne
      have hpos := hV_pos x₀ (hsub hx₀) hne
      linarith [hx₀.2]
    subst hx₀0
    have hconst : ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) 0 (fun _ ↦ 0) :=
      ⟨rfl, fun _ _ ↦ hx₀.1, fun s _ ↦ by
        rw [hF0]
        exact hasDerivWithinAt_const s (Set.Ici 0) 0⟩
    have heq : EqOn x (fun _ ↦ 0) (Set.Ici 0) :=
      ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_evalVec F (daeManifold G)) hx hconst
    rw [heq ht]
    exact hx₀
  · exact roaSet_isForwardInvariantOn_of_pos hγ_pos hsub hV_diff hV0 hV_dot

/-- When `roaSet G V γ` is compact and contained in `D`, every global DAE solution starting in
`roaSet G V γ` converges to `0` as `t → +∞`. -/
theorem roaSet_tendsto_zero_of_isCompact {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} {β γ : ℝ} {V : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsCompact (roaSet G V γ)) (hsub : roaSet G V γ ⊆ semiAlgebraicDomain G p β)
    (hF0 : evalVec F 0 = 0)
    (hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ V z)
    (hV_cont : ContinuousOn (fderiv ℝ V) (semiAlgebraicDomain G p β))
    (hV0 : V 0 = 0)
    (hV_pos : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < V z)
    (hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ V z (evalVec F z))
    {x₀ : EuclideanSpace ℝ (Fin m)} {x : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx₀ : x₀ ∈ roaSet G V γ)
    (hx : ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) x₀ x) :
    Tendsto x atTop (𝓝 0) := by
  let D := semiAlgebraicDomain G p β
  let R := roaSet G V γ
  obtain ⟨hV_nonneg, hV_deriv_nonpos⟩ :=
    polyDAE_lyapunov_traj_nonneg_and_antitone hF0 hV0 hV_pos hV_dot
  have hγ : 0 ≤ γ := (hV_nonneg x₀ (hsub hx₀)).trans hx₀.2
  have hstay : ∀ t, 0 ≤ t → x t ∈ R :=
    roaSet_isForwardInvariantOn hγ hsub hF0 hV_diff hV0 hV_pos hV_dot x₀ hx₀ x hx
  have hV_contD : ContinuousOn V D := fun z hz ↦ (hV_diff z hz).continuousAt.continuousWithinAt
  have hVx_cont : ContinuousOn (V ∘ x) (Set.Ici 0) :=
    hV_contD.comp hx.continuousOn fun t ht ↦ hsub (hstay t ht)
  have hVx_anti : AntitoneOn (V ∘ x) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hVx_cont
      (f' := fun t ↦ fderiv ℝ V (x t) (evalVec F (x t))) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hV_diff (x t) (hsub (hstay t ht.le))).hasFDerivAt.comp_hasDerivAt t
        (hx.hasDerivAt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hV_deriv_nonpos (x t) (hsub (hstay t ht.le))
  have hVx_zero : Tendsto (V ∘ x) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun η hη ↦ by
    have hV_small : ∃ T ≥ (0 : ℝ), V (x T) < η := by
      by_contra hnot
      push Not at hnot
      let Kη : Set (EuclideanSpace ℝ (Fin m)) := {z ∈ R | η ≤ V z}
      have hKη_compact : IsCompact Kη := hK.of_isClosed_subset
        ((hV_contD.mono hsub).preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
        (fun _ hz ↦ hz.1)
      have hKη_ne : Kη.Nonempty := ⟨x 0, hstay 0 le_rfl, hnot 0 le_rfl⟩
      have hdot_cont : ContinuousOn (fun z ↦ -fderiv ℝ V z (evalVec F z)) Kη :=
        ((hV_cont.mono (fun _ (hz : _ ∈ Kη) ↦ hsub hz.1)).clm_apply
          (continuous_evalVec F).continuousOn).neg
      obtain ⟨zstar, hzstar, hzstar_min⟩ := hKη_compact.exists_isMinOn hKη_ne hdot_cont
      have hzne : zstar ≠ 0 := by
        intro h0
        have hle : η ≤ V zstar := hzstar.2
        rw [h0, hV0] at hle
        linarith
      let c : ℝ := -fderiv ℝ V zstar (evalVec F zstar)
      have hc_pos : 0 < c := hV_dot zstar (hsub hzstar.1) hzne
      have hshift_anti : AntitoneOn (fun t ↦ V (x t) + c * t) (Set.Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (hVx_cont.add (continuousOn_const.mul continuousOn_id))
          (f' := fun t ↦ fderiv ℝ V (x t) (evalVec F (x t)) + c) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici] at ht
          have hdx := ((hV_diff (x t) (hsub (hstay t ht.le))).hasFDerivAt.comp_hasDerivAt t
            (hx.hasDerivAt ht))
          have hdc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
            simpa using (hasDerivAt_id t).const_mul c
          exact (hdx.add hdc).hasDerivWithinAt
        · rw [interior_Ici] at ht
          have hmem : x t ∈ Kη := ⟨hstay t ht.le, hnot t ht.le⟩
          have hc_le : c ≤ -fderiv ℝ V (x t) (evalVec F (x t)) := hzstar_min hmem
          linarith
      let T₁ : ℝ := max 0 ((V (x 0) + 1) / c)
      have hT₁ : 0 ≤ T₁ := le_max_left _ _
      have hshift := hshift_anti le_rfl hT₁ hT₁
      simp only [mul_zero, add_zero] at hshift
      have h1 : V (x 0) + 1 ≤ c * T₁ := (mul_div_cancel₀ (V (x 0) + 1) hc_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le)
      linarith [hV_nonneg (x T₁) (hsub (hstay T₁ hT₁))]
    obtain ⟨T, hT0, hVT⟩ := hV_small
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [Real.dist_eq, sub_zero, Function.comp_def,
      abs_of_nonneg (hV_nonneg (x t) (hsub (hstay t ht0)))]
    exact (hVx_anti hT0 ht0 ht).trans_lt hVT
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let Lε : Set (EuclideanSpace ℝ (Fin m)) := {z ∈ R | ε ≤ ‖z‖}
  have hLε_compact : IsCompact Lε := hK.of_isClosed_subset
    (hK.isClosed.inter (isClosed_Ici.preimage continuous_norm)) (fun _ hz ↦ hz.1)
  obtain ⟨mval, hmval_pos, hmval_le⟩ :
      ∃ mval : ℝ, 0 < mval ∧ ∀ z ∈ Lε, mval ≤ V z := by
    rcases Lε.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun z hz ↦ False.elim (hemp.subset hz)⟩
    · obtain ⟨zstar, hzstar, hmin⟩ :=
        hLε_compact.exists_isMinOn hne (hV_contD.mono (fun _ hz ↦ hsub hz.1))
      have hzne : zstar ≠ 0 := by
        intro h0
        have hn : ε ≤ ‖zstar‖ := hzstar.2
        rw [h0, norm_zero] at hn
        linarith
      exact ⟨V zstar, hV_pos zstar (hsub hzstar.1) hzne, fun z hz ↦ hmin hz⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hVx_zero mval hmval_pos
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hVt : V (x t) < mval := by
    have h1 := hT t ((le_max_left T 0).trans ht)
    rwa [Function.comp_def, Real.dist_eq, sub_zero,
      abs_of_nonneg (hV_nonneg (x t) (hsub (hstay t ht0)))] at h1
  rw [dist_zero_right]
  by_contra hnot
  linarith [hmval_le (x t) ⟨hstay t ht0, not_lt.mp hnot⟩]

end ROAEstimates

/-! ## 4. SOS Cones, Finite Quadratic Modules, Putinar, and SOS Lyapunov -/

section SOSAndPutinar

/-- Cone of sum-of-squares (SOS) real polynomials in `m` indeterminates. -/
def sosCone (m : ℕ) : Set (MvPolynomial (Fin m) ℝ) :=
  {p | IsSumSq p}

/-- Explicit definitional formula for `sosCone`. -/
theorem sosCone_def (m : ℕ) : sosCone m = {p : MvPolynomial (Fin m) ℝ | IsSumSq p} :=
  rfl

/-- Membership characterization of `sosCone`. -/
@[simp, grind =]
theorem mem_sosCone_iff {m : ℕ} {p : MvPolynomial (Fin m) ℝ} :
    p ∈ sosCone m ↔ IsSumSq p :=
  Iff.rfl

/-- Finite sum-of-squares characterization: `IsSumSq p` holds if and only if `p` is a finite sum
of squares `∑ i : Fin r, H i ^ 2`. -/
theorem isSumSq_iff_exists_fin_sq {m : ℕ} {p : MvPolynomial (Fin m) ℝ} :
    IsSumSq p ↔ ∃ (r : ℕ) (H : Fin r → MvPolynomial (Fin m) ℝ), p = ∑ i : Fin r, H i ^ 2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨r, H, h⟩ ↦ h ▸ IsSumSq.sum_sq Finset.univ H⟩
  induction hp with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a s _ ih =>
    obtain ⟨r, H, rfl⟩ := ih
    refine ⟨r + 1, Fin.cons a H, ?_⟩
    simp [Fin.sum_univ_succ, sq]

/-- Finite quadratic module generated by `g : Fin r → MvPolynomial (Fin m) ℝ`. -/
def finQuadraticModule {m r : ℕ} (g : Fin r → MvPolynomial (Fin m) ℝ) :
    Set (MvPolynomial (Fin m) ℝ) :=
  {p | ∃ (σ₀ : MvPolynomial (Fin m) ℝ) (σ : Fin r → MvPolynomial (Fin m) ℝ),
    IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ p = σ₀ + ∑ j, σ j * g j}

/-- Explicit definitional formula for `finQuadraticModule`. -/
theorem finQuadraticModule_def {m r : ℕ} (g : Fin r → MvPolynomial (Fin m) ℝ) :
    finQuadraticModule g =
      {p | ∃ (σ₀ : MvPolynomial (Fin m) ℝ) (σ : Fin r → MvPolynomial (Fin m) ℝ),
        IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ p = σ₀ + ∑ j, σ j * g j} :=
  rfl

/-- Membership characterization of `finQuadraticModule`. -/
@[simp, grind =]
theorem mem_finQuadraticModule_iff {m r : ℕ} {g : Fin r → MvPolynomial (Fin m) ℝ}
    {p : MvPolynomial (Fin m) ℝ} :
    p ∈ finQuadraticModule g ↔
      ∃ (σ₀ : MvPolynomial (Fin m) ℝ) (σ : Fin r → MvPolynomial (Fin m) ℝ),
        IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ p = σ₀ + ∑ j, σ j * g j :=
  Iff.rfl

/-- Coincidence between the explicit finite quadratic module `finQuadraticModule g` and the
generated closure `AddSubmonoid.quadraticModuleClosure (Set.range g)`. -/
theorem finQuadraticModule_eq_quadraticModuleClosure {m r : ℕ}
    (g : Fin r → MvPolynomial (Fin m) ℝ) :
    finQuadraticModule g = (AddSubmonoid.quadraticModuleClosure (Set.range g) : Set _) := by
  classical
  let M := AddSubmonoid.quadraticModuleClosure (Set.range g)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨σ₀, σ, hσ₀, hσ, rfl⟩
    refine M.add_mem (hM.mem_of_isSumSq hσ₀) ?_
    refine sum_mem fun j _ ↦ hM.isSumSq_mul_mem (hσ j) ?_
    exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨j, rfl⟩
  · let N : AddSubmonoid (MvPolynomial (Fin m) ℝ) :=
      { carrier := finQuadraticModule g
        zero_mem' := ⟨0, fun _ ↦ 0, .zero, fun _ ↦ .zero, by simp⟩
        add_mem' := by
          rintro p q ⟨σ₀, σ, hσ₀, hσ, rfl⟩ ⟨τ₀, τ, hτ₀, hτ, rfl⟩
          refine ⟨σ₀ + τ₀, fun j ↦ σ j + τ j, hσ₀.add hτ₀, fun j ↦ (hσ j).add (hτ j), ?_⟩
          simp only [add_mul, Finset.sum_add_distrib]
          ring }
    have hN : N.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, fun _ ↦ 0, .one, fun _ ↦ .zero, by simp⟩, fun a p ⟨σ₀, σ, hσ₀, hσ, hp⟩ ↦ by
        refine ⟨a ^ 2 * σ₀, fun j ↦ a ^ 2 * σ j, (IsSquare.sq a).isSumSq.mul hσ₀,
          fun j ↦ (IsSquare.sq a).isSumSq.mul (hσ j), ?_⟩
        rw [hp, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring⟩
    have hrange : Set.range g ⊆ (N : Set (MvPolynomial (Fin m) ℝ)) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨0, fun j ↦ if j = k then 1 else 0, .zero, fun j ↦ ?_, by simp⟩
      dsimp only
      split_ifs
      · exact IsSumSq.one
      · exact IsSumSq.zero
    exact (AddSubmonoid.quadraticModuleClosure_le_iff hN).mpr hrange

/-- **Putinar's Positivstellensatz** for finite quadratic modules on `Fin m → ℝ`: if a witness
`u ∈ finQuadraticModule g` has compact superlevel set `{z | 0 ≤ MvPolynomial.eval z u}`, then
every polynomial `p` strictly positive on `MvPolynomial.basicClosedSet (Set.range g)` belongs to
`finQuadraticModule g`. -/
theorem putinar_compact_witness {m r : ℕ} (g : Fin r → MvPolynomial (Fin m) ℝ)
    {u p : MvPolynomial (Fin m) ℝ} (hu_mem : u ∈ finQuadraticModule g)
    (hu_comp : IsCompact {z : Fin m → ℝ | 0 ≤ MvPolynomial.eval z u})
    (hp_pos : ∀ z ∈ MvPolynomial.basicClosedSet (Set.range g), 0 < MvPolynomial.eval z p) :
    p ∈ finQuadraticModule g := by
  let M := AddSubmonoid.quadraticModuleClosure (Set.range g)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  have hu_M : u ∈ M := by
    change u ∈ (AddSubmonoid.quadraticModuleClosure (Set.range g) : Set _)
    rwa [← finQuadraticModule_eq_quadraticModuleClosure]
  let S₁ : Subsemiring (MvPolynomial (Fin m) ℝ) :=
    { carrier := {q | ∃ s₀ s₁ : MvPolynomial (Fin m) ℝ,
        IsSumSq s₀ ∧ IsSumSq s₁ ∧ q = s₀ + s₁ * u}
      zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
      one_mem' := ⟨1, 0, .one, .zero, by simp⟩
      add_mem' := fun ⟨a₀, a₁, ha₀, ha₁, ha⟩ ⟨b₀, b₁, hb₀, hb₁, hb⟩ ↦
        ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by rw [ha, hb]; ring⟩
      mul_mem' := fun ⟨a₀, a₁, ha₀, ha₁, ha⟩ ⟨b₀, b₁, hb₀, hb₁, hb⟩ ↦
        ⟨a₀ * b₀ + a₁ * b₁ * u ^ 2, a₀ * b₁ + a₁ * b₀,
          (ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq u).isSumSq),
          (ha₀.mul hb₁).add (ha₁.mul hb₀), by rw [ha, hb]; ring⟩ }
  have hpre_le : Subsemiring.preorderingClosure {u} ≤ S₁ :=
    Subsemiring.preorderingClosure_le_iff.mpr
      ⟨fun s hs ↦ ⟨s, 0, Subsemiring.mem_sumSq.mp hs, .zero, by simp⟩,
        fun q hq ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hq]; ring⟩⟩
  have hS₁_sub : (S₁ : Set (MvPolynomial (Fin m) ℝ)) ⊆ M := by
    rintro _ ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    exact M.add_mem (hM.mem_of_isSumSq hs₀) (hM.isSumSq_mul_mem hs₁ hu_M)
  have hbu_comp : IsCompact (MvPolynomial.basicClosedSet {u}) := by
    simpa [MvPolynomial.basicClosedSet_def] using hu_comp
  have hpre_arch :
      (Subsemiring.preorderingClosure {u}).toAddSubmonoid.IsArchimedeanQuadraticModule :=
    (MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
      (Set.finite_singleton u)).mp hbu_comp
  have hM_arch : M.IsArchimedeanQuadraticModule :=
    ⟨hM, fun f ↦ let ⟨k, hk⟩ := hpre_arch.2 f; ⟨k, hS₁_sub (hpre_le hk)⟩⟩
  have hp_M : p ∈ M := by
    refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM_arch fun z hz ↦ ?_
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hz
    exact hp_pos z hz
  rwa [finQuadraticModule_eq_quadraticModuleClosure]

/-- **Putinar's Positivstellensatz** on `EuclideanSpace ℝ (Fin m)`. -/
theorem putinar_compact_witness_euclidean {m r : ℕ} (g : Fin r → MvPolynomial (Fin m) ℝ)
    {u p : MvPolynomial (Fin m) ℝ} (hu_mem : u ∈ finQuadraticModule g)
    (hu_comp : IsCompact {z : EuclideanSpace ℝ (Fin m) | 0 ≤ MvPolynomial.eval z.ofLp u})
    (hp_pos : ∀ z : EuclideanSpace ℝ (Fin m),
      (∀ j : Fin r, 0 ≤ MvPolynomial.eval z.ofLp (g j)) → 0 < MvPolynomial.eval z.ofLp p) :
    p ∈ finQuadraticModule g := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have himg : e '' {z : EuclideanSpace ℝ (Fin m) | 0 ≤ MvPolynomial.eval z.ofLp u} =
      {x : Fin m → ℝ | 0 ≤ MvPolynomial.eval x u} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact hz
  have hu_comp' : IsCompact {x : Fin m → ℝ | 0 ≤ MvPolynomial.eval x u} :=
    himg ▸ hu_comp.image e.continuous
  refine putinar_compact_witness g hu_mem hu_comp' fun x hx ↦ ?_
  let z : EuclideanSpace ℝ (Fin m) := e.symm x
  have hzg : ∀ j : Fin r, 0 ≤ MvPolynomial.eval z.ofLp (g j) := fun j ↦ by
    change 0 ≤ MvPolynomial.eval x (g j)
    exact hx (g j) ⟨j, rfl⟩
  simpa [z, e] using hp_pos z hzg

/-- Equality-multiplier combinations `∑ k, lam k * G k` belong to the finite quadratic module
generated by the paired inequality generators `G k` and `-G k`. -/
theorem sum_mul_eq_mem_finQuadraticModule_posNeg {m q : ℕ}
    (G lam : Fin q → MvPolynomial (Fin m) ℝ) :
    (∑ k : Fin q, lam k * G k) ∈
      finQuadraticModule (Sum.elim G (-G) ∘ finSumFinEquiv.symm) := by
  let σ_pos : Fin q → MvPolynomial (Fin m) ℝ := fun k ↦ ((lam k + 1) * MvPolynomial.C (1 / 2)) ^ 2
  let σ_neg : Fin q → MvPolynomial (Fin m) ℝ := fun k ↦ ((lam k - 1) * MvPolynomial.C (1 / 2)) ^ 2
  let σ : Fin (q + q) → MvPolynomial (Fin m) ℝ := Sum.elim σ_pos σ_neg ∘ finSumFinEquiv.symm
  refine ⟨0, σ, .zero, fun j ↦ ?_, ?_⟩
  · rcases hjk : finSumFinEquiv.symm j with k | k
    · simp only [σ, Function.comp_apply, hjk, Sum.elim_inl]
      exact (IsSquare.sq ((lam k + 1) * MvPolynomial.C (1 / 2))).isSumSq
    · simp only [σ, Function.comp_apply, hjk, Sum.elim_inr]
      exact (IsSquare.sq ((lam k - 1) * MvPolynomial.C (1 / 2))).isSumSq
  · rw [zero_add]
    have hsum := Fintype.sum_equiv finSumFinEquiv.symm
      (fun j ↦ σ j * (Sum.elim G (-G) ∘ finSumFinEquiv.symm) j)
      (fun s ↦ Sum.elim σ_pos σ_neg s * Sum.elim G (-G) s)
      (fun _ ↦ rfl)
    rw [hsum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, σ_pos, σ_neg]
    have h4 : (MvPolynomial.C (1 / 2 : ℝ)) ^ 2 * 4 = (1 : MvPolynomial (Fin m) ℝ) := by
      rw [← map_pow, ← map_ofNat MvPolynomial.C 4, ← map_mul]
      norm_num
    calc lam k * G k = lam k * 1 * G k := by rw [mul_one]
      _ = lam k * ((MvPolynomial.C (1 / 2 : ℝ)) ^ 2 * 4) * G k := by rw [h4]
      _ = ((lam k + 1) ^ 2 - (lam k - 1) ^ 2) * (MvPolynomial.C (1 / 2 : ℝ)) ^ 2 * G k := by
          ring
      _ = ((lam k + 1) * MvPolynomial.C (1 / 2)) ^ 2 * G k +
            ((lam k - 1) * MvPolynomial.C (1 / 2)) ^ 2 * (-G k) := by
          ring

/-- Any polynomial `V` satisfying `V - ∑ k, lam k * G k - s * (C β - p) - φ ∈ Σ_m` with
`s ∈ Σ_m` yields `V - φ` inside the finite quadratic module generated by `C β - p` together with
the paired inequality generators `G` and `-G`. -/
theorem sos_lyap_mem_finQuadraticModule {m q : ℕ}
    (G lam : Fin q → MvPolynomial (Fin m) ℝ)
    {p V s φ : MvPolynomial (Fin m) ℝ} {β : ℝ} (hs : IsSumSq s)
    (hsos : IsSumSq (V - ∑ k, lam k * G k - s * (MvPolynomial.C β - p) - φ)) :
    V - φ ∈ finQuadraticModule
      (Fin.cons (MvPolynomial.C β - p) (Sum.elim G (-G) ∘ finSumFinEquiv.symm)) := by
  obtain ⟨σ₀, σ_G, hσ₀, hσ_G, hsum_G⟩ := sum_mul_eq_mem_finQuadraticModule_posNeg G lam
  refine ⟨(V - ∑ k, lam k * G k - s * (MvPolynomial.C β - p) - φ) + σ₀, Fin.cons s σ_G,
    hsos.add hσ₀, Fin.cases hs hσ_G, ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hsum : ∑ i : Fin (q + q), σ_G i * (Sum.elim G (-G) ∘ finSumFinEquiv.symm) i =
      (∑ k, lam k * G k) - σ₀ := by
    linear_combination -hsum_G
  rw [hsum]
  ring

private lemma norm_sq_eq_sum_eval_X_sq {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ‖z‖ ^ 2 = ∑ k : Fin m, MvPolynomial.eval z.ofLp (MvPolynomial.X k ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Soundness of SOS Lyapunov certification**: feasible polynomials `(V, s₁, s₂, lam₁, lam₂)` for
the SOS Lyapunov conditions on `semiAlgebraicDomain G p β` certify asymptotic stability of `0` on
`daeManifold G`, together with compactness, forward invariance, and attraction for every ROA
sublevel set `roaSet G (fun z ↦ MvPolynomial.eval z.ofLp V) γ` contained in
`semiAlgebraicDomain G p β`. -/
theorem sos_lyap_sound {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {p V s₁ s₂ : MvPolynomial (Fin m) ℝ} {lam₁ lam₂ : Fin q → MvPolynomial (Fin m) ℝ}
    {β ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hp0 : MvPolynomial.eval 0 p = 0) (hβ : 0 < β)
    (hV0 : MvPolynomial.eval 0 V = 0)
    (hG0 : evalVec G 0 = 0) (hF0 : evalVec F 0 = 0)
    (hs₁ : IsSumSq s₁) (hs₂ : IsSumSq s₂)
    (hsos₁ : IsSumSq (V - ∑ k, lam₁ k * G k - s₁ * (MvPolynomial.C β - p) -
      MvPolynomial.C ε₁ * ∑ k, MvPolynomial.X k ^ 2))
    (hsos₂ : IsSumSq (-polyLieDeriv F V - ∑ k, lam₂ k * G k - s₂ * (MvPolynomial.C β - p) -
      MvPolynomial.C ε₂ * ∑ k, MvPolynomial.X k ^ 2)) :
    ODE.IsAsympStableOn (evalVec F) (daeManifold G) 0 ∧
      ∀ γ : ℝ, roaSet G (fun z ↦ MvPolynomial.eval z.ofLp V) γ ⊆ semiAlgebraicDomain G p β →
        IsCompact (roaSet G (fun z ↦ MvPolynomial.eval z.ofLp V) γ) ∧
          ODE.IsForwardInvariantOn (evalVec F) (daeManifold G)
            (roaSet G (fun z ↦ MvPolynomial.eval z.ofLp V) γ) ∧
          ∀ x₀ ∈ roaSet G (fun z ↦ MvPolynomial.eval z.ofLp V) γ,
            ∀ x : ℝ → EuclideanSpace ℝ (Fin m),
              ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) x₀ x →
                Tendsto x atTop (𝓝 0) := by
  let Vfn : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ MvPolynomial.eval z.ofLp V
  have hp_lt : MvPolynomial.eval 0 p < β := hp0.symm ▸ hβ
  have hV_diff : ∀ z ∈ semiAlgebraicDomain G p β, DifferentiableAt ℝ Vfn z := fun z _ ↦
    (hasFDerivAt_eval_poly V z).differentiableAt
  have hV_cont : ContinuousOn (fderiv ℝ Vfn) (semiAlgebraicDomain G p β) :=
    ((contDiff_eval_poly V).continuous_fderiv (by simp)).continuousOn
  have hVfn0 : Vfn 0 = 0 := by simpa [Vfn] using hV0
  have hV_lb : ∀ z ∈ semiAlgebraicDomain G p β, ε₁ * ‖z‖ ^ 2 ≤ Vfn z := fun z hz ↦ by
    have hnonneg := MvPolynomial.isSumSq_eval_nonneg hsos₁ z.ofLp
    have hs1_nn : 0 ≤ MvPolynomial.eval z.ofLp s₁ := MvPolynomial.isSumSq_eval_nonneg hs₁ z.ofLp
    have hG_z : ∀ k, MvPolynomial.eval z.ofLp (G k) = 0 := (mem_daeManifold_iff_eval.mp hz.2)
    have hsum_G :
        (∑ k, MvPolynomial.eval z.ofLp (lam₁ k) * MvPolynomial.eval z.ofLp (G k)) = 0 := by
      simp [hG_z]
    have hp_nn : 0 ≤ β - MvPolynomial.eval z.ofLp p := hz.1
    have hmul_nn : 0 ≤ MvPolynomial.eval z.ofLp (s₁ * (MvPolynomial.C β - p)) := by
      rw [map_mul, map_sub, eval_C]
      exact mul_nonneg hs1_nn hp_nn
    simp only [map_sub, map_mul, map_sum, eval_C] at hnonneg
    rw [hsum_G, sub_zero, ← norm_sq_eq_sum_eval_X_sq] at hnonneg
    have hnonneg' : 0 ≤ Vfn z - MvPolynomial.eval z.ofLp (s₁ * (MvPolynomial.C β - p)) -
        ε₁ * ‖z‖ ^ 2 := by
      simpa only [Vfn, map_mul, map_sub, eval_C] using hnonneg
    linarith
  have hV_pos : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < Vfn z := fun z hz hne ↦ by
    have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact lt_of_lt_of_le (mul_pos hε₁ hnorm) (hV_lb z hz)
  have hV_dot : ∀ z ∈ semiAlgebraicDomain G p β, z ≠ 0 → 0 < -fderiv ℝ Vfn z (evalVec F z) :=
      fun z hz hne ↦ by
    have hnonneg := MvPolynomial.isSumSq_eval_nonneg hsos₂ z.ofLp
    have hs2_nn : 0 ≤ MvPolynomial.eval z.ofLp s₂ := MvPolynomial.isSumSq_eval_nonneg hs₂ z.ofLp
    have hG_z : ∀ k, MvPolynomial.eval z.ofLp (G k) = 0 := (mem_daeManifold_iff_eval.mp hz.2)
    have hsum_G :
        (∑ k, MvPolynomial.eval z.ofLp (lam₂ k) * MvPolynomial.eval z.ofLp (G k)) = 0 := by
      simp [hG_z]
    have hmul_nn : 0 ≤ MvPolynomial.eval z.ofLp s₂ * (β - MvPolynomial.eval z.ofLp p) :=
      mul_nonneg hs2_nn hz.1
    simp only [map_sub, map_neg, map_mul, map_sum, eval_C] at hnonneg
    rw [hsum_G, sub_zero, ← norm_sq_eq_sum_eval_X_sq, eval_polyLieDeriv] at hnonneg
    have hnonneg' : 0 ≤ -fderiv ℝ Vfn z (evalVec F z) -
        MvPolynomial.eval z.ofLp s₂ * (β - MvPolynomial.eval z.ofLp p) - ε₂ * ‖z‖ ^ 2 :=
      hnonneg
    have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpos : 0 < ε₂ * ‖z‖ ^ 2 := mul_pos hε₂ hnorm
    linarith
  refine ⟨asympStableOn_of_polyDAE_lyapunov hF0 hG0 hp_lt hV_diff hV_cont hVfn0 hV_pos hV_dot,
    fun γ hsub ↦ ?_⟩
  have hcomp : IsCompact (roaSet G Vfn γ) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (max (γ / ε₁) 0)))
      (isClosed_roaSet_of_subset hsub hV_diff) fun z hz ↦ ?_
    have hle : ε₁ * ‖z‖ ^ 2 ≤ γ := (hV_lb z (hsub hz)).trans hz.2
    have hsq : ‖z‖ ^ 2 ≤ max (γ / ε₁) 0 :=
      le_max_of_le_left ((le_div_iff₀ hε₁).mpr (by linarith))
    have hnorm_le : ‖z‖ ≤ Real.sqrt (max (γ / ε₁) 0) :=
      le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (le_max_right _ _)).symm) (Real.sqrt_nonneg _)
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
  have hinv : ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (roaSet G Vfn γ) := by
    by_cases hγ : 0 ≤ γ
    · exact roaSet_isForwardInvariantOn hγ hsub hF0 hV_diff hVfn0 hV_pos hV_dot
    · intro x₀ hx₀
      have hle : 0 ≤ Vfn x₀ := (mul_nonneg hε₁.le (sq_nonneg _)).trans (hV_lb x₀ (hsub hx₀))
      linarith [hx₀.2, not_le.mp hγ]
  exact ⟨hcomp, hinv, fun x₀ hx₀ x hx ↦
    roaSet_tendsto_zero_of_isCompact hcomp hsub hF0 hV_diff hV_cont hVfn0 hV_pos hV_dot hx₀ hx⟩

/-! ### Concrete Nonlinear Planar DAE Witness on `X 0 ^ 2 + X 1 ^ 2 - 2 * X 1 = 0` -/

/-- Planar nonlinear circle-damping vector field `(-z₀ + z₀ z₁, -z₀²)` tangent to
`z₀² + z₁² - 2 z₁ = 0`. -/
noncomputable def circleDampingF : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1, -(MvPolynomial.X 0 ^ 2)]

/-- Algebraic unit-circle constraint `z₀² + z₁² - 2 z₁ = 0` shifted to pass through `(0, 0)`. -/
noncomputable def circleConstraintG : Fin 1 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1]

/-- Quadratic Lyapunov polynomial `z₀² + z₁²` for the planar circle DAE witness. -/
noncomputable def circleLyapV : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- Concrete nontrivial 2D nonlinear DAE witness on the unit circle
`G(z) = z₀² + z₁² - 2 z₁ = 0` with `F(z) = (-z₀ + z₀ z₁, -z₀²)`, certifying `sos_lyap_sound`,
non-degeneracy of the `γ = 2` ROA at `(1, 1) ≠ 0`, and asymptotic stability at `0`. -/
theorem circleDamping_sos_witness :
    ODE.IsAsympStableOn (evalVec circleDampingF) (daeManifold circleConstraintG) 0 ∧
      IsCompact (roaSet circleConstraintG (fun z ↦ MvPolynomial.eval z.ofLp circleLyapV) 2) ∧
      ODE.IsForwardInvariantOn (evalVec circleDampingF) (daeManifold circleConstraintG)
        (roaSet circleConstraintG (fun z ↦ MvPolynomial.eval z.ofLp circleLyapV) 2) ∧
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] ∈
        roaSet circleConstraintG (fun z ↦ MvPolynomial.eval z.ofLp circleLyapV) 2) ∧
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] ≠ 0) := by
  let p := circleLyapV
  let V := circleLyapV
  let s₁ : MvPolynomial (Fin 2) ℝ := 0
  let s₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)
  let lam₁ : Fin 1 → MvPolynomial (Fin 2) ℝ := ![0]
  let lam₂ : Fin 1 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2 + 2 * X 1)]
  have hp0 : MvPolynomial.eval 0 p = 0 := by simp [p, circleLyapV]
  have hV0 : MvPolynomial.eval 0 V = 0 := hp0
  have hG0 : evalVec circleConstraintG 0 = 0 := by
    rw [evalVec_eq_zero_iff]
    intro k
    fin_cases k
    simp [circleConstraintG]
  have hF0 : evalVec circleDampingF 0 = 0 := by
    rw [evalVec_eq_zero_iff]
    intro k
    fin_cases k <;> simp [circleDampingF]
  have hs₂ : IsSumSq s₂ := by
    have hc : IsSumSq (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) := by
      rw [show (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.C (Real.sqrt (1 / 2)) by
        rw [← map_mul, Real.mul_self_sqrt (by positivity)]]
      exact IsSumSq.mul_self _
    exact hc.mul ((IsSquare.sq (X 0)).isSumSq.add (IsSquare.sq (X 1)).isSumSq)
  have hsos₁ : IsSumSq (V - ∑ k, lam₁ k * circleConstraintG k - s₁ * (MvPolynomial.C 2 - p) -
      MvPolynomial.C 1 * ∑ k, MvPolynomial.X k ^ 2) := by
    have hzero : V - ∑ k, lam₁ k * circleConstraintG k - s₁ * (MvPolynomial.C 2 - p) -
        MvPolynomial.C 1 * ∑ k, MvPolynomial.X k ^ 2 = 0 := by
      simp [V, p, circleLyapV, lam₁, s₁, Fin.sum_univ_two]
    rw [hzero]
    exact IsSumSq.zero
  have hsos₂ : IsSumSq (-polyLieDeriv circleDampingF V - ∑ k, lam₂ k * circleConstraintG k -
      s₂ * (MvPolynomial.C 2 - p) - MvPolynomial.C 1 * ∑ k, MvPolynomial.X k ^ 2) := by
    have hlie : polyLieDeriv circleDampingF V =
        MvPolynomial.pderiv 0 V * circleDampingF 0 +
          MvPolynomial.pderiv 1 V * circleDampingF 1 := by
      simp [polyLieDeriv, Fin.sum_univ_two]
    have hpd0 : MvPolynomial.pderiv 0 V = 2 * X 0 := by
      simp only [V, circleLyapV, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    have hpd1 : MvPolynomial.pderiv 1 V = 2 * X 1 := by
      simp only [V, circleLyapV, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have hzero : -polyLieDeriv circleDampingF V - ∑ k, lam₂ k * circleConstraintG k -
        s₂ * (MvPolynomial.C 2 - p) - MvPolynomial.C 1 * ∑ k, MvPolynomial.X k ^ 2 = 0 := by
      rw [hlie, hpd0, hpd1]
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, circleDampingF, circleConstraintG, lam₂, s₂, p, circleLyapV,
        map_ofNat, map_one, one_mul]
      have hhalf : (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C (1 / 2 : ℝ) = 1 := by
        rw [← map_ofNat MvPolynomial.C 2, ← map_mul]
        norm_num
      linear_combination (2 * X 1 ^ 2 - (X 0 ^ 2 + X 1 ^ 2)) * hhalf
    rw [hzero]
    exact IsSumSq.zero
  obtain ⟨hastab, hroa⟩ := sos_lyap_sound (ε₁ := 1) (ε₂ := 1) zero_lt_one zero_lt_one
    hp0 zero_lt_two hV0 hG0 hF0 .zero hs₂ hsos₁ hsos₂
  have hsub2 : roaSet circleConstraintG (fun z ↦ MvPolynomial.eval z.ofLp V) 2 ⊆
      semiAlgebraicDomain circleConstraintG p 2 := fun z hz ↦
    ⟨sub_nonneg.mpr hz.2, hz.1⟩
  obtain ⟨hcomp, hinv, -⟩ := hroa 2 hsub2
  let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hz₁_mem : z₁ ∈ roaSet circleConstraintG (fun z ↦ MvPolynomial.eval z.ofLp V) 2 := by
    refine ⟨?_, ?_⟩
    · rw [mem_daeManifold_iff_eval]
      intro k
      rw [Fin.eq_zero k]
      simp only [circleConstraintG, Matrix.cons_val_zero, map_sub, map_add, map_pow,
        map_mul, map_ofNat, eval_X]
      rw [show z₁.ofLp 0 = 1 from rfl, show z₁.ofLp 1 = 1 from rfl]
      norm_num
    · simp only [V, circleLyapV, map_add, map_pow, eval_X]
      rw [show z₁.ofLp 0 = 1 from rfl, show z₁.ofLp 1 = 1 from rfl]
      norm_num
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [z₁] at hcoord
  exact ⟨hastab, hcomp, hinv, hz₁_mem, hz₁_ne⟩

end SOSAndPutinar

end Papers.arxiv_1503_07541
