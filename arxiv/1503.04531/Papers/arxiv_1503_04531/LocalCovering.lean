module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_1503_04531.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Papers.arxiv_1503_04531.MixingSubspace
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Local Covering Theorem and Transversality for Iterated Jump Maps

This module proves real-analyticity and smoothness of the Hamiltonian flow `hamFlow` and the
iterated jump map `jumpEval`, computes the partial derivatives of `jumpEval`, proves the hyperplane
transversality lemma (Lemma 5) and the local linear-independence lemma (Lemma 6) via an analytic
Wronskian argument, and deduces the local covering theorem (Theorem 4) for `arXiv:1503.04531`.

## Main declarations

- `Papers.arxiv_1503_04531.analyticOnNhd_hamFlow`,
  `Papers.arxiv_1503_04531.analyticOnNhd_jumpEval`,
  `Papers.arxiv_1503_04531.contDiff_hamFlow`,
  `Papers.arxiv_1503_04531.contDiff_jumpEval`,
  `Papers.arxiv_1503_04531.hamMatrixCLM_injective`,
  `Papers.arxiv_1503_04531.hamMatrixCLE`,
  `Papers.arxiv_1503_04531.fderiv_jumpEval_apply_single`
- `Papers.arxiv_1503_04531.isOpen_and_dense_Ioi_inner_hamFlow_gUnit_ne_zero` (Lemma 5)
- `Papers.arxiv_1503_04531.independendLoc_open_dense` (Lemma 6)
- `Papers.arxiv_1503_04531.exists_posOrthant_linearIndependent_cons_fderiv`,
  `Papers.arxiv_1503_04531.exists_posOrthant_injective_fderiv_jumpEval`,
  `Papers.arxiv_1503_04531.jumpEvalSphere`,
  `Papers.arxiv_1503_04531.local_covering_smoothEmbedding`,
  `Papers.arxiv_1503_04531.exists_posOrthant_isLocalDiffeomorphAt_jumpEvalSphere` (Theorem 4)

## Source correspondence

Corresponds to `main.tex`:

- Section 3 (`main.tex:337-351`): Theorem 4 (Local covering theorem)
- Section 3.3 (`main.tex:808-1009`): proof of Theorem 4, Lemma 5, and Lemma 6 (proved cleanly via
  energy-sphere coordinates and an analytic Wronskian argument, bypassing the quadric coordinate
  step at `main.tex:937`).
-/

public section

open Filter Function Manifold Metric Module Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_1503_04531

noncomputable section

section AnalyticityAndDifferential

variable {N : ℕ}

private def finInitCLM (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc

private lemma finInitCLM_apply (m : ℕ) (τ : Fin (m + 1) → ℝ) :
    finInitCLM m τ = Fin.init τ := rfl

private lemma analyticOnNhd_hamFlow_clm (V : Matrix (Fin N) (Fin N) ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ hamFlow V t) Set.univ := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  rw [show (fun t : ℝ ↦ hamFlow V t) =
      NormedSpace.exp ∘ fun t : ℝ ↦ t • Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) from
    funext (hamFlow_def V)]
  intro t _
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
    (analyticOnNhd_id.smul analyticOnNhd_const t (mem_univ t))

/-- Real-analyticity of the Hamiltonian flow `t ↦ hamFlow V t ψ` on `ℝ`. -/
theorem analyticOnNhd_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ hamFlow V t ψ) Set.univ :=
  ((ContinuousLinearMap.apply ℝ (PhaseSpace N) ψ).analyticOnNhd Set.univ).comp
    (analyticOnNhd_hamFlow_clm V) (mapsTo_univ _ _)

/-- Real-analyticity of the one-step jump map `(t, ψ) ↦ jumpMap V t ψ` on `ℝ × PhaseSpace N`. -/
theorem analyticOnNhd_jumpMap [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    AnalyticOnNhd ℝ (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) Set.univ := by
  rw [show (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) =
      fun p ↦ (velFlip (N := N)) (hamFlow V p.1 p.2) from funext fun p ↦ jumpMap_apply V p.1 p.2]
  let evalBilin :=
    (ContinuousLinearMap.id ℝ (PhaseSpace N →L[ℝ] PhaseSpace N)).analyticOnNhd_bilinear Set.univ
  have hflow : AnalyticOnNhd ℝ (fun p : ℝ × PhaseSpace N ↦ hamFlow V p.1 p.2) Set.univ :=
    evalBilin.comp₂ ((analyticOnNhd_hamFlow_clm V).comp analyticOnNhd_fst (mapsTo_univ _ _))
      analyticOnNhd_snd (fun _ _ ↦ mem_univ _)
  exact ((velFlip (N := N)).analyticOnNhd Set.univ).comp hflow (mapsTo_univ _ _)

/-- Real-analyticity of the iterated jump map `jumpEval V ψ k` on `Fin k → ℝ`. -/
theorem analyticOnNhd_jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (k : ℕ) : AnalyticOnNhd ℝ (jumpEval V ψ k) Set.univ := by
  induction k with
  | zero =>
    rw [show jumpEval V ψ 0 = fun _ ↦ ψ from funext (jumpEval_zero V ψ)]
    exact analyticOnNhd_const
  | succ m ih =>
    rw [show jumpEval V ψ (m + 1) = (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) ∘
        fun τ : Fin (m + 1) → ℝ ↦
          (ContinuousLinearMap.proj (R := ℝ) (Fin.last m) τ, jumpEval V ψ m (finInitCLM m τ))
      from funext (jumpEval_succ V ψ m)]
    refine (analyticOnNhd_jumpMap V).comp ?_ (mapsTo_univ _ _)
    exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.last m)).analyticOnNhd Set.univ).prod
      (ih.comp ((finInitCLM m).analyticOnNhd Set.univ) (mapsTo_univ _ _))

/-- Smoothness (`C^∞`) of `t ↦ hamFlow V t ψ`. -/
theorem contDiff_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ hamFlow V t ψ) :=
  (analyticOnNhd_hamFlow V ψ).contDiff

/-- Smoothness (`C^∞`) of `jumpEval V ψ k`. -/
theorem contDiff_jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (k : ℕ) : ContDiff ℝ ∞ (jumpEval V ψ k) :=
  (analyticOnNhd_jumpEval V ψ k).contDiff

/-- For positive-definite `V`, the Hamiltonian generator `Matrix.toEuclideanCLM ℝ (hamMatrix V)`
is injective. -/
theorem hamMatrixCLM_injective {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) :
    Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)) := by
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  rw [hamMatrix_toEuclideanCLM_apply] at hψ
  have hp : pPart ψ = 0 := by simpa using congrArg qPart hψ
  have hVq : Matrix.toEuclideanLin V (qPart ψ) = 0 := by simpa using congrArg pPart hψ
  have hq : qPart ψ = 0 := by
    by_contra hq0
    have hpos : 0 < ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hV.dotProduct_mulVec_pos (fun h ↦ hq0 (WithLp.ofLp_injective 2 h))
    rw [hVq, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  rw [← mkPhase_qPart_pPart ψ, hq, hp, mkPhase_zero]

/-- For positive-definite `V`, the Hamiltonian generator as a continuous linear equivalence
`PhaseSpace N ≃L[ℝ] PhaseSpace N`. -/
def hamMatrixCLE {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) :
    PhaseSpace N ≃L[ℝ] PhaseSpace N :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).toLinearMap
    (hamMatrixCLM_injective hV) rfl).toContinuousLinearEquiv

@[simp] lemma hamMatrixCLE_apply {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (ψ : PhaseSpace N) :
    hamMatrixCLE hV ψ = Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ := by rfl

private lemma hamMatrixCLM_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (ψ : PhaseSpace N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (hamFlow V t ψ) =
      hamFlow V t (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ) := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    Commute.exp_left (by ext u; simp [ContinuousLinearMap.mul_def])
  rw [hamFlow_def]; exact (ContinuousLinearMap.ext_iff.mp hcomm.symm.eq) ψ

private lemma hasDerivAt_hamFlow_clm (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hamFlow V s)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).comp (hamFlow V t)) t := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  rw [show (fun s : ℝ ↦ hamFlow V s) = fun s ↦ NormedSpace.exp (s • A) from
    funext (hamFlow_def V)]
  refine hexp.congr_deriv ?_
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    Commute.exp_left (by ext u; simp [ContinuousLinearMap.mul_def])
  rw [hcomm.eq, ← hamFlow_def V t]; rfl

private lemma hasFDerivAt_jumpEval_succ [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ : PhaseSpace N) (m : ℕ) (τ : Fin (m + 1) → ℝ) :
    HasFDerivAt (jumpEval V ψ (m + 1))
      ((velFlip (N := N)).comp
        (((ContinuousLinearMap.proj (R := ℝ) (Fin.last m)).smulRight
          (hamFlow V (τ (Fin.last m))
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (jumpEval V ψ m (Fin.init τ))))) +
          (hamFlow V (τ (Fin.last m))).comp
            ((fderiv ℝ (jumpEval V ψ m) (Fin.init τ)).comp (finInitCLM m)))) τ := by
  have hc := (hasDerivAt_hamFlow_clm V (τ (Fin.last m))).hasFDerivAt.comp τ
    (ContinuousLinearMap.proj (R := ℝ) (Fin.last m)).hasFDerivAt
  have hu : HasFDerivAt (fun x : Fin (m + 1) → ℝ ↦ jumpEval V ψ m (finInitCLM m x))
      ((fderiv ℝ (jumpEval V ψ m) (Fin.init τ)).comp (finInitCLM m)) τ :=
    (((contDiff_jumpEval V ψ m).differentiable (by simp)).differentiableAt).hasFDerivAt.comp τ
      (finInitCLM m).hasFDerivAt
  have hvel : HasFDerivAt (jumpEval V ψ (m + 1)) _ τ :=
    ((velFlip (N := N)).hasFDerivAt.comp τ (hc.clm_apply hu)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [finInitCLM_apply])
  refine hvel.congr_fderiv ?_
  ext1 h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Function.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, finInitCLM_apply,
    map_add, map_smul, hamMatrixCLM_hamFlow, add_comm]

/-- Partial derivative of `jumpEval V ψ (m + 1)` with respect to the last time `τ_m`. -/
theorem fderiv_jumpEval_apply_last [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ : PhaseSpace N) (m : ℕ) (τ : Fin (m + 1) → ℝ) :
    fderiv ℝ (jumpEval V ψ (m + 1)) τ (Pi.single (Fin.last m) 1) =
      jumpMap V (τ (Fin.last m))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (jumpEval V ψ m (Fin.init τ))) := by
  rw [(hasFDerivAt_jumpEval_succ V ψ m τ).fderiv]
  have hinit0 : finInitCLM m (Pi.single (Fin.last m) (1 : ℝ)) = 0 := by
    ext i; simp [finInitCLM, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
  simp [hinit0]

/-- Partial derivative of `jumpEval V ψ (m + 1)` with respect to an earlier time `τ_i`. -/
theorem fderiv_jumpEval_apply_castSucc [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ : PhaseSpace N) (m : ℕ) (τ : Fin (m + 1) → ℝ) (i : Fin m) :
    fderiv ℝ (jumpEval V ψ (m + 1)) τ (Pi.single i.castSucc 1) =
      jumpMap V (τ (Fin.last m)) (fderiv ℝ (jumpEval V ψ m) (Fin.init τ) (Pi.single i 1)) := by
  rw [(hasFDerivAt_jumpEval_succ V ψ m τ).fderiv]
  have hinit : finInitCLM m (Pi.single i.castSucc (1 : ℝ)) = Pi.single i 1 := by
    ext j; simp [finInitCLM, Pi.single_apply, Fin.castSucc_inj]
  simp [hinit, Fin.ne_of_lt (Fin.castSucc_lt_last i)]

/-- Partial derivatives of `jumpEval V ψ (m + 1)` along the standard coordinate directions. -/
theorem fderiv_jumpEval_apply_single [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ : PhaseSpace N) (m : ℕ) (τ : Fin (m + 1) → ℝ) :
    (fderiv ℝ (jumpEval V ψ (m + 1)) τ (Pi.single (Fin.last m) 1) =
      jumpMap V (τ (Fin.last m))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (jumpEval V ψ m (Fin.init τ)))) ∧
      (∀ i : Fin m, fderiv ℝ (jumpEval V ψ (m + 1)) τ (Pi.single i.castSucc 1) =
        jumpMap V (τ (Fin.last m))
          (fderiv ℝ (jumpEval V ψ m) (Fin.init τ) (Pi.single i 1))) :=
  ⟨fderiv_jumpEval_apply_last V ψ m τ, fderiv_jumpEval_apply_castSucc V ψ m τ⟩

end AnalyticityAndDifferential

section HyperplaneAndWronskian

variable {N : ℕ}

private lemma analyticOnNhd_inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ) (u : E) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ⟪f t, u⟫_ℝ) Set.univ := by
  rw [show (fun t : ℝ ↦ ⟪f t, u⟫_ℝ) = (fun x : E ↦ ⟪u, x⟫_ℝ) ∘ f from
    funext fun _ ↦ real_inner_comm _ _]
  exact ((innerSL ℝ u).analyticOnNhd Set.univ).comp hf (mapsTo_univ _ _)

private lemma Ioi_subset_closure_ne_zero_of_analyticOnNhd {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {t₀ : ℝ} (ht₀ : f t₀ ≠ 0) :
    Set.Ioi (0 : ℝ) ⊆ closure {t : ℝ | 0 < t ∧ f t ≠ 0} := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a : ℝ := max (t / 2) (t - ε / 2)
  let b : ℝ := t + ε / 2
  have htpos : 0 < t := mem_Ioi.mp ht
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos htpos)
  have hab : a < b := max_lt (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
  have hfin : {z ∈ Set.Icc a b | f z = 0}.Finite :=
    hf.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ t₀) ht₀
      isCompact_Icc (subset_univ _)
  rcases ((Set.Icc_infinite hab).sdiff hfin).nonempty with ⟨s, hs_icc, hs_ne⟩
  refine ⟨s, ⟨lt_of_lt_of_le ha_pos hs_icc.1, fun h0 ↦ hs_ne ⟨hs_icc, h0⟩⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  dsimp only [a, b] at hs_icc
  constructor <;> linarith [hs_icc.1, hs_icc.2, le_max_right (t / 2) (t - ε / 2)]

/-- Lemma 5 (`main.tex:878-900`): for `V ∈ Vplus N` and `ψ ≠ 0`, the set
`{t > 0 | ⟪hamFlow V.1 t ψ, gUnit⟫_ℝ ≠ 0}` is open and dense in `(0, ∞)`. -/
theorem isOpen_and_dense_Ioi_inner_hamFlow_gUnit_ne_zero [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {ψ : PhaseSpace N} (hψ : ψ ≠ 0) :
    let S : Set ℝ := {t : ℝ | 0 < t ∧ ⟪hamFlow V.1 t ψ, gUnit⟫_ℝ ≠ 0}
    IsOpen S ∧ Set.Ioi (0 : ℝ) ⊆ closure S := by
  dsimp only
  let f : ℝ → ℝ := fun t ↦ ⟪hamFlow V.1 t ψ, gUnit⟫_ℝ
  have hf_ana : AnalyticOnNhd ℝ f Set.univ :=
    analyticOnNhd_inner_right (analyticOnNhd_hamFlow V.1 ψ) gUnit
  have hnot0 : ∃ t₀ : ℝ, f t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hVpos : V.1.PosDef := (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1
    have hmem : ψ ∈ invariantNullSubspace V.1 :=
      (mem_invariantNullSubspace_iff_forall_pPart_zero hVpos ψ).mpr fun t ↦ by
        rw [← inner_gUnit_right]; exact hall t
    rw [invariantNullSubspace_def, ((mem_Vplus_iff V).mp hV).2,
      Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact hψ hmem
  rcases hnot0 with ⟨t₀, ht₀⟩
  exact ⟨isOpen_Ioi.inter (isOpen_compl_singleton.preimage
    (continuousOn_univ.mp hf_ana.continuousOn)),
    Ioi_subset_closure_ne_zero_of_analyticOnNhd hf_ana ht₀⟩

private lemma linearIndependent_snoc_of_not_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {w : Fin k → E} (hw : LinearIndependent ℝ w) {v : E}
    (hv : v ∉ Submodule.span ℝ (Set.range w)) :
    LinearIndependent ℝ (Fin.snoc w v) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  have hclast : c (Fin.last k) = 0 := by
    by_contra h0
    have hc' : c (Fin.last k) • v = -∑ i : Fin k, c i.castSucc • w i :=
      eq_neg_of_add_eq_zero_right (by simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc)
    have hv_eq : v = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • w i := by
      calc v = (c (Fin.last k))⁻¹ • (c (Fin.last k) • v) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = (c (Fin.last k))⁻¹ • (-∑ i : Fin k, c i.castSucc • w i) := by rw [hc']
        _ = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • w i := by
            simp only [smul_neg, Finset.smul_sum, smul_smul, neg_mul, neg_smul,
              ← Finset.sum_neg_distrib]
    exact hv (hv_eq ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact Fin.lastCases hclast ((Fintype.linearIndependent_iff.mp hw) _
    (by simpa [Fin.snoc_castSucc, Fin.snoc_last, hclast] using hc))

private lemma exists_extend_linearIndependent_phaseSpace [NeZero N] :
    ∀ {k m : ℕ} (hkm : k ≤ m), m ≤ 2 * N →
      ∀ (w : Fin k → PhaseSpace N), LinearIndependent ℝ w →
        ∃ w' : Fin m → PhaseSpace N, LinearIndependent ℝ w' ∧
          ∀ i : Fin k, w' (Fin.castLE hkm i) = w i
  | k, 0, hkm, _, w, hw => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | k, m + 1, hkm, hm, w, hw => by
    by_cases hlt : k ≤ m
    · rcases exists_extend_linearIndependent_phaseSpace hlt (by omega) w hw with
        ⟨w₁, hw₁_li, hw₁_eq⟩
      have hne_top : Submodule.span ℝ (Set.range w₁) ≠ ⊤ := by
        intro htop
        have hfin := congrArg (fun S : Submodule ℝ (PhaseSpace N) ↦ Module.finrank ℝ S) htop
        rw [finrank_span_eq_card hw₁_li, Fintype.card_fin, finrank_top,
          finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at hfin
        omega
      have hv_ex : ∃ v : PhaseSpace N, v ∉ Submodule.span ℝ (Set.range w₁) := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
      rcases hv_ex with ⟨v, hv⟩
      refine ⟨Fin.snoc w₁ v, linearIndependent_snoc_of_not_mem_span hw₁_li hv, fun i ↦ ?_⟩
      rw [show Fin.castLE hkm i = (Fin.castLE hlt i).castSucc from rfl, Fin.snoc_castSucc, hw₁_eq i]
    · obtain rfl : k = m + 1 := by omega
      exact ⟨w, hw, fun i ↦ by simp⟩

private lemma isOpen_linearIndependent_continuous {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {v : X → Fin m → E}
    (hv : ∀ i : Fin m, Continuous fun x ↦ v x i) :
    IsOpen {x : X | LinearIndependent ℝ (v x)} := by
  let M : X → (Fin m → ℝ) →L[ℝ] E := fun x ↦
    ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (v x i)
  have hM_apply : ∀ x c, M x c = ∑ i : Fin m, c i • v x i := fun x c ↦ by simp [M]
  have hM_cont : Continuous M :=
    continuous_finsetSum _ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) E
        (ContinuousLinearMap.proj (R := ℝ) i)).continuous.comp (hv i)
  have hiff : ∀ x, LinearIndependent ℝ (v x) ↔ Function.Injective (M x) := fun x ↦ by
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    simp_rw [hM_apply, funext_iff, Pi.zero_apply]
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hleft : (M x₀).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain
      ((hiff x₀).mp hx₀)
  rcases hM_cont.continuousAt.exists_continuousAt_leftInverse hleft with ⟨_, _, hev⟩
  exact hev.mono fun x hx ↦ (hiff x).mpr hx.injective

private lemma eq_zero_of_forall_inner_energyToSphere_hamFlow_eq_zero [NeZero N]
    {V : SymMatrix N} (hV : V ∈ Vplus N) (T_V : PhaseSpace N ≃L[ℝ] PhaseSpace N)
    {z : PhaseSpace N} (hz : ∀ t : ℝ, ⟪T_V (hamFlow V.1 (-t) gUnit), z⟫_ℝ = 0) :
    z = 0 := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1)
  have hflow_all : ∀ (k : ℕ) (s : ℝ), ⟪T_V (hamFlow V.1 s ((A ^ k) gUnit)), z⟫_ℝ = 0 := by
    intro k
    induction k with
    | zero => intro s; simpa using hz (-s)
    | succ k ih =>
      intro s
      have hderiv : HasDerivAt (fun r ↦ ⟪T_V (hamFlow V.1 r ((A ^ k) gUnit)), z⟫_ℝ)
          ⟪T_V (A (hamFlow V.1 s ((A ^ k) gUnit))), z⟫_ℝ s := by
        have hd := T_V.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_hamFlow V.1 ((A ^ k) gUnit) s)
        have h1 := ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
          (by rw [innerSL_apply_apply, real_inner_comm])
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      have h0 : ⟪T_V (A (hamFlow V.1 s ((A ^ k) gUnit))), z⟫_ℝ = 0 :=
        hderiv.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall ih))
      rw [pow_succ', mul_apply_eq_comp, ← hamMatrixCLM_hamFlow]
      exact h0
  have hinner_pow : ∀ k : ℕ, ⟪T_V ((A ^ k) gUnit), z⟫_ℝ = 0 := fun k ↦ by
    simpa using hflow_all k 0
  have hpow_eq : ∀ k : ℕ, (A ^ k) gUnit = (Matrix.toEuclideanLin (hamMatrix V.1) ^ k) gUnit := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
  have hT_top : Submodule.span ℝ (Set.range fun k : ℕ ↦ T_V ((A ^ k) gUnit)) = ⊤ := by
    have hspan := mixingSubspace_eq_span_hamMatrix_pow_gUnit V.1
    rw [((mem_Vplus_iff V).mp hV).2] at hspan
    have hmap : Submodule.map T_V.toLinearMap ⊤ = ⊤ :=
      (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr T_V.surjective)
    rw [← hmap, hspan, Submodule.map_span]
    congr 1; ext x; simp [hpow_eq]
  have hz_ortho : z ∈ (Submodule.span ℝ (Set.range fun k : ℕ ↦ T_V ((A ^ k) gUnit)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, z⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hu
    rintro _ ⟨k, rfl⟩; exact hinner_pow k
  rw [hT_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hz_ortho; exact hz_ortho

/-- Lemma 6 (`main.tex:901-1009`): for `V ∈ Vplus N`, `k < 2 * N - 1`,
and linearly independent `w : Fin k → PhaseSpace N`, the set of `t > 0` where
`e^{-tA} gUnit`, `A e^{-tA} gUnit`, and `w` are linearly independent is open and dense in
`(0, ∞)`. -/
theorem independendLoc_open_dense [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {k : ℕ} (hk : k < 2 * N - 1) {w : Fin k → PhaseSpace N} (hw : LinearIndependent ℝ w) :
    let T : Set ℝ :=
      {t : ℝ | 0 < t ∧
        LinearIndependent ℝ
          (Fin.cons (hamFlow V.1 (-t) gUnit)
            (Fin.cons (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1)
              (hamFlow V.1 (-t) gUnit)) w))}
    IsOpen T ∧ Set.Ioi (0 : ℝ) ⊆ closure T := by
  dsimp only
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1)
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hopen : IsOpen {t : ℝ | 0 < t ∧
      LinearIndependent ℝ (Fin.cons (hamFlow V.1 (-t) gUnit)
        (Fin.cons (A (hamFlow V.1 (-t) gUnit)) w))} := by
    refine isOpen_Ioi.inter (isOpen_linearIndependent_continuous fun i ↦ ?_)
    have hcont : Continuous fun t : ℝ ↦ hamFlow V.1 (-t) gUnit :=
      (continuousOn_univ.mp (analyticOnNhd_hamFlow V.1 gUnit).continuousOn).comp continuous_neg
    refine Fin.cases hcont (fun j ↦ Fin.cases (A.continuous.comp hcont)
      (fun _ ↦ continuous_const) j) i
  refine ⟨hopen, ?_⟩
  have hk_le : k ≤ 2 * N - 2 := by omega
  rcases exists_extend_linearIndependent_phaseSpace hk_le (by omega) w hw with
    ⟨w', hw'_li, hw'_eq⟩
  have hVpos : V.1.PosDef := (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1
  let T_V : PhaseSpace N ≃L[ℝ] PhaseSpace N :=
    energyToSphereCLE hVpos (by norm_num : (0 : ℝ) < 1 / 2)
  let L₁ : Submodule ℝ (PhaseSpace N) := Submodule.span ℝ (Set.range (T_V ∘ w'))
  have hTw'_li : LinearIndependent ℝ (T_V ∘ w') := hw'_li.map' T_V.toLinearMap T_V.ker
  have hL₁_orth_rank : Module.finrank ℝ L₁ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L₁
    rw [finrank_span_eq_card hTw'_li, Fintype.card_fin, finrank_euclideanSpace,
      Fintype.card_sum, Fintype.card_fin] at hsum
    omega
  let b := stdOrthonormalBasis ℝ L₁ᗮ
  let σ := finCongr hL₁_orth_rank.symm
  let e : Fin 2 → PhaseSpace N := fun i ↦ (b (σ i) : PhaseSpace N)
  have he_mem : ∀ i : Fin 2, e i ∈ L₁ᗮ := fun i ↦ (b (σ i)).2
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    have hij := orthonormal_iff_ite.mp b.orthonormal (σ i) (σ j)
    simp only [σ.injective.eq_iff] at hij
    exact (Submodule.coe_inner L₁ᗮ (b (σ i)) (b (σ j))).symm.trans hij
  let x : ℝ → PhaseSpace N := fun t ↦ T_V (hamFlow V.1 (-t) gUnit)
  let dx : ℝ → PhaseSpace N := fun t ↦ -T_V (A (hamFlow V.1 (-t) gUnit))
  let c₀ : ℝ → ℝ := fun t ↦ ⟪x t, e 0⟫_ℝ
  let c₁ : ℝ → ℝ := fun t ↦ ⟪x t, e 1⟫_ℝ
  let d₀ : ℝ → ℝ := fun t ↦ ⟪dx t, e 0⟫_ℝ
  let d₁ : ℝ → ℝ := fun t ↦ ⟪dx t, e 1⟫_ℝ
  let W : ℝ → ℝ := fun t ↦ c₁ t * d₀ t - c₀ t * d₁ t
  have hflow_neg : AnalyticOnNhd ℝ (fun t : ℝ ↦ hamFlow V.1 (-t) gUnit) Set.univ :=
    (analyticOnNhd_hamFlow V.1 gUnit).comp analyticOnNhd_id.neg (mapsTo_univ _ _)
  have hx_ana : AnalyticOnNhd ℝ x Set.univ :=
    (T_V.toContinuousLinearMap.analyticOnNhd Set.univ).comp hflow_neg (mapsTo_univ _ _)
  have hdx_ana : AnalyticOnNhd ℝ dx Set.univ :=
    ((-T_V.toContinuousLinearMap.comp A).analyticOnNhd Set.univ).comp hflow_neg (mapsTo_univ _ _)
  have hc₀_ana := analyticOnNhd_inner_right hx_ana (e 0)
  have hc₁_ana := analyticOnNhd_inner_right hx_ana (e 1)
  have hW_ana : AnalyticOnNhd ℝ W Set.univ :=
    (hc₁_ana.mul (analyticOnNhd_inner_right hdx_ana (e 0))).sub
      (hc₀_ana.mul (analyticOnNhd_inner_right hdx_ana (e 1)))
  have hdx_deriv : ∀ t : ℝ, HasDerivAt x (dx t) t := fun t ↦
    (T_V.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_hamFlow V.1 gUnit (-t)).scomp t (hasDerivAt_neg t))).congr_deriv
      (by rw [map_smul, neg_one_smul]; rfl)
  have hc_deriv : ∀ (i : Fin 2) (t : ℝ),
      HasDerivAt (fun s ↦ ⟪x s, e i⟫_ℝ) ⟪dx t, e i⟫_ℝ t := fun i t ↦
    (((innerSL ℝ (e i)).hasFDerivAt.comp_hasDerivAt t (hdx_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).congr_deriv
      (by rw [innerSL_apply_apply, real_inner_comm])
  have hW_ne0 : ∃ t₀ : ℝ, W t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hc₀_ne0 : ∃ t₀ : ℝ, c₀ t₀ ≠ 0 := by
      by_contra hc0; push Not at hc0
      have he0 : e 0 = 0 := eq_zero_of_forall_inner_energyToSphere_hamFlow_eq_zero hV T_V hc0
      have hnorm := he_ortho.norm_eq_one 0; simp [he0] at hnorm
    rcases hc₀_ne0 with ⟨t₀, ht₀⟩
    have hc₀_open : IsOpen {t : ℝ | c₀ t ≠ 0} :=
      isOpen_compl_singleton.preimage (continuousOn_univ.mp hc₀_ana.continuousOn)
    rcases Metric.isOpen_iff.mp hc₀_open t₀ ht₀ with ⟨r, hr, hball⟩
    let α : ℝ := c₁ t₀ / c₀ t₀
    have hq_const : ∀ t ∈ Metric.ball t₀ r, c₁ t / c₀ t = α := fun t ht ↦ by
      have hdiff : DifferentiableOn ℝ (fun s ↦ c₁ s / c₀ s) (Metric.ball t₀ r) := fun s hs ↦
        ((hc_deriv 1 s).div (hc_deriv 0 s) (hball hs)).differentiableAt.differentiableWithinAt
      refine (convex_ball t₀ r).is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ ?_)
        ht (Metric.mem_ball_self hr)
      have hdq : HasDerivAt (fun u ↦ c₁ u / c₀ u)
          ((d₁ s * c₀ s - c₁ s * d₀ s) / c₀ s ^ 2) s :=
        (hc_deriv 1 s).div (hc_deriv 0 s) (hball hs)
      have hW0 : d₁ s * c₀ s - c₁ s * d₀ s = 0 := by
        have := hall s; dsimp only [W] at this; linarith
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hs) hdq.differentiableAt]
      ext; simp [hdq.deriv, hW0]
    have hev_zero : ∀ᶠ t in 𝓝 t₀, c₁ t - α * c₀ t = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with t ht
      rw [← hq_const t ht, div_mul_cancel₀ _ (hball ht), sub_self]
    have hvec_zero : e 1 - α • e 0 = 0 := by
      refine eq_zero_of_forall_inner_energyToSphere_hamFlow_eq_zero hV T_V fun t ↦ ?_
      rw [inner_sub_right, inner_smul_right]
      have hana : AnalyticOnNhd ℝ (fun s ↦ c₁ s - α * c₀ s) Set.univ :=
        hc₁_ana.sub (analyticOnNhd_const.mul hc₀_ana)
      exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ t₀) hev_zero (mem_univ t)
    have h10 : ⟪e 1, e 0⟫_ℝ = 0 := he_ortho.inner_eq_zero (by decide)
    have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by simp [he_ortho.norm_eq_one 0]
    have hα : α = 0 := by
      have := congrArg (fun u ↦ ⟪u, e 0⟫_ℝ) hvec_zero
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h10, h00,
        inner_zero_left, zero_sub, mul_one, neg_eq_zero] at this
      exact this
    rw [hα, zero_smul, sub_zero] at hvec_zero
    have hnorm := he_ortho.norm_eq_one 1; simp [hvec_zero] at hnorm
  rcases hW_ne0 with ⟨t₀, ht₀⟩
  have hsub : {t : ℝ | 0 < t ∧ W t ≠ 0} ⊆
      {t : ℝ | 0 < t ∧ LinearIndependent ℝ (Fin.cons (hamFlow V.1 (-t) gUnit)
        (Fin.cons (A (hamFlow V.1 (-t) gUnit)) w))} := by
    rintro t ⟨ht_pos, htW⟩
    refine ⟨ht_pos, ?_⟩
    have hli_w' : LinearIndependent ℝ
        (Fin.cons (hamFlow V.1 (-t) gUnit) (Fin.cons (A (hamFlow V.1 (-t) gUnit)) w')) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc
      have hTc : c 0 • x t + c 1 • (-dx t) +
          ∑ i : Fin (2 * N - 2), c i.succ.succ • T_V (w' i) = 0 := by
        simpa [x, dx, map_add, map_smul, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
          using congrArg T_V hc
      have hsum_L₁ : ∑ i : Fin (2 * N - 2), c i.succ.succ • T_V (w' i) ∈ L₁ :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have heq_j : ∀ j : Fin 2, c 0 * ⟪x t, e j⟫_ℝ - c 1 * ⟪dx t, e j⟫_ℝ = 0 := fun j ↦ by
        have hj := congrArg (fun u ↦ ⟪u, e j⟫_ℝ) hTc
        have hLj : ⟪∑ i : Fin (2 * N - 2), c i.succ.succ • T_V (w' i), e j⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal hsum_L₁ (he_mem j)
        simpa [inner_add_left, inner_smul_left, inner_neg_left, hLj, sub_eq_add_neg] using hj
      have heq0 : c 0 * c₀ t - c 1 * d₀ t = 0 := heq_j 0
      have heq1 : c 0 * c₁ t - c 1 * d₁ t = 0 := heq_j 1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
        change c 0 * W t = 0; dsimp only [W]
        linear_combination d₀ t * heq1 - d₁ t * heq0)).resolve_right htW
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
        change c 1 * W t = 0; dsimp only [W]
        linear_combination c₀ t * heq1 - c₁ t * heq0)).resolve_right htW
      have hc_tail : ∀ i : Fin (2 * N - 2), c i.succ.succ = 0 :=
        (Fintype.linearIndependent_iff.mp hw'_li) _ (by
          simpa [hc0, hc1, Fin.cons_zero, Fin.cons_succ] using hc)
      exact Fin.cases hc0 (Fin.cases hc1 hc_tail)
    let ι : Fin (k + 2) → Fin (2 * N - 2 + 2) :=
      Fin.cons 0 (Fin.cons 1 (fun i ↦ (Fin.castLE hk_le i).succ.succ))
    have hι_val : ∀ j : Fin (k + 2), (ι j).1 = j.1 :=
      Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl)
    have hι_inj : Function.Injective ι := fun a b hab ↦
      Fin.ext (by rw [← hι_val a, ← hι_val b, hab])
    have hcomp : Fin.cons (hamFlow V.1 (-t) gUnit) (Fin.cons (A (hamFlow V.1 (-t) gUnit)) w) =
        (Fin.cons (hamFlow V.1 (-t) gUnit) (Fin.cons (A (hamFlow V.1 (-t) gUnit)) w')) ∘ ι := by
      ext j; refine Fin.cases rfl (Fin.cases rfl fun j₂ ↦ ?_) j; simp [ι, hw'_eq]
    rw [hcomp]
    exact hli_w'.comp ι hι_inj
  exact (Ioi_subset_closure_ne_zero_of_analyticOnNhd hW_ana ht₀).trans (closure_mono hsub)

end HyperplaneAndWronskian

section LocalCoveringTheorem

variable {N : ℕ}

private lemma ne_zero_of_mem_energySurface {V : Matrix (Fin N) (Fin N) ℝ} {h : ℝ} (hh : 0 < h)
    {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V h) : ψ ≠ 0 := by
  intro h0
  rw [mem_energySurface_iff, h0, hamiltonian_def, pPart_zero, qPart_zero, map_zero,
    inner_zero_right] at hψ
  norm_num at hψ; linarith

private lemma hamFlow_injective (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Function.Injective (hamFlow V t) := by
  intro u w h
  have hl : hamFlow V (-t) (hamFlow V t u) = u := congrArg (· u) (hamFlow_neg_comp V t)
  have hr : hamFlow V (-t) (hamFlow V t w) = w := congrArg (· w) (hamFlow_neg_comp V t)
  rw [← hl, ← hr, h]

private lemma jumpMap_injective [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Function.Injective (jumpMap V t) := by
  intro u w h; rw [jumpMap_apply, jumpMap_apply] at h
  have h1 := congrArg velFlip h; rw [velFlip_velFlip, velFlip_velFlip] at h1
  exact hamFlow_injective V t h1

/-- Inductive rank theorem (`main.tex:810-876`): for `k ≤ 2 * N - 2`, there exists `τ ∈ Ω_k`
such that `A (jumpEval V.1 ψ k τ)` and the `k` partial derivatives `∂_i (jumpEval V.1 ψ k)(τ)`
are linearly independent. -/
theorem exists_posOrthant_linearIndependent_cons_fderiv [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {h : ℝ} (hh : 0 < h) {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V.1 h) :
    ∀ {k : ℕ}, k ≤ 2 * N - 2 →
      ∃ τ ∈ posOrthant k,
        LinearIndependent ℝ
          (Fin.cons (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1) (jumpEval V.1 ψ k τ))
            (fun i : Fin k ↦ fderiv ℝ (jumpEval V.1 ψ k) τ (Pi.single i 1)))
  | 0, _ => by
    have hVpos : V.1.PosDef := (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1
    have hAψ : Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1) ψ ≠ 0 := fun h0 ↦
      ne_zero_of_mem_energySurface hh hψ (hamMatrixCLM_injective hVpos (h0.trans (map_zero _).symm))
    refine ⟨Fin.elim0, (mem_posOrthant_iff 0 Fin.elim0).mpr fun i ↦ Fin.elim0 i, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_one] at hc; simp only [Fin.cons_zero, jumpEval_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hAψ
    intro i; fin_cases i; exact hc0
  | k + 1, hk => by
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1)
    rcases exists_posOrthant_linearIndependent_cons_fderiv hV hh hψ (k := k) (by omega) with
      ⟨τc, hτc_pos, hτc_li⟩
    let φ : PhaseSpace N := jumpEval V.1 ψ k τc
    have hVpos : V.1.PosDef := (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1
    have hφ_mem : φ ∈ energySurface V.1 h := by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V.1 hVpos.isHermitian]
      exact (mem_energySurface_iff V.1 h ψ).mp hψ
    have hφ_ne0 : φ ≠ 0 := ne_zero_of_mem_energySurface hh hφ_mem
    let w : Fin (k + 1) → PhaseSpace N :=
      Fin.cons (A φ) (fun i : Fin k ↦ fderiv ℝ (jumpEval V.1 ψ k) τc (Pi.single i 1))
    have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    obtain ⟨hS₁_open, hS₁_dense⟩ := isOpen_and_dense_Ioi_inner_hamFlow_gUnit_ne_zero hV hφ_ne0
    obtain ⟨_, hS₂_dense⟩ := independendLoc_open_dense hV (by omega : k + 1 < 2 * N - 1) hτc_li
    rcases Metric.mem_closure_iff.mp (hS₁_dense (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)) 1 one_pos
      with ⟨t₁, ht₁, _⟩
    rcases mem_closure_iff.mp (hS₂_dense ht₁.1) _ hS₁_open ht₁ with
      ⟨τk, ⟨hτk_pos, hτk_hyp⟩, _, hτk_li⟩
    let τ : Fin (k + 1) → ℝ := Fin.snoc τc τk
    rw [mem_posOrthant_iff] at hτc_pos
    have hτ_pos : τ ∈ posOrthant (k + 1) := (mem_posOrthant_iff (k + 1) τ).mpr fun j ↦
      Fin.lastCases (by simpa [τ, Fin.snoc_last] using hτk_pos)
        (fun i ↦ by simpa [τ, Fin.snoc_castSucc] using hτc_pos i) j
    refine ⟨τ, hτ_pos, ?_⟩
    have hτ_last : τ (Fin.last k) = τk := by simp [τ]
    have hτ_init : Fin.init τ = τc := by ext i; simp [τ, Fin.init]
    let Eτ := hamFlow V.1 τk
    let Einv := hamFlow V.1 (-τk)
    have hEE : ∀ u, Eτ (Einv u) = u := fun u ↦ congrArg (· u) (hamFlow_comp_neg V.1 τk)
    have hAE : ∀ u, A (Eτ u) = Eτ (A u) := fun u ↦ hamMatrixCLM_hamFlow V.1 τk u
    let a₀ : ℝ := -(2 * ⟪Eτ φ, gUnit⟫_ℝ)
    have ha₀_ne : a₀ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hτk_hyp)
    let b : ℝ := -(2 * ⟪Eτ (A φ), gUnit⟫_ℝ)
    let a : Fin k → ℝ := fun i ↦ -(2 * ⟪Eτ (w i.succ), gUnit⟫_ℝ)
    have hu₀ : A (jumpEval V.1 ψ (k + 1) τ) = Eτ (A φ + a₀ • A (Einv gUnit)) := by
      rw [jumpEval_succ, hτ_last, hτ_init, jumpMap_apply, velFlip_apply, sub_eq_add_neg,
        ← neg_smul, map_add, map_smul, hAE]
      conv_lhs => rhs; rhs; rw [← hEE gUnit]
      rw [hAE, ← map_smul, ← map_add]
    have hud : ∀ i : Fin k, fderiv ℝ (jumpEval V.1 ψ (k + 1)) τ (Pi.single i.castSucc 1) =
        Eτ (w i.succ + a i • Einv gUnit) := fun i ↦ by
      rw [fderiv_jumpEval_apply_castSucc, hτ_last, hτ_init, jumpMap_apply, velFlip_apply,
        sub_eq_add_neg, ← neg_smul]
      have hwsucc : w i.succ = fderiv ℝ (jumpEval V.1 ψ k) τc (Pi.single i 1) := by simp [w]
      rw [← hwsucc, map_add, map_smul, hEE]
    have hulast : fderiv ℝ (jumpEval V.1 ψ (k + 1)) τ (Pi.single (Fin.last k) 1) =
        Eτ (A φ + b • Einv gUnit) := by
      rw [fderiv_jumpEval_apply_last, hτ_last, hτ_init, jumpMap_apply, velFlip_apply,
        sub_eq_add_neg, ← neg_smul, map_add, map_smul, hEE]
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hc_E : Eτ (c 0 • (A φ + a₀ • A (Einv gUnit)) +
        (∑ i : Fin k, c i.castSucc.succ • (w i.succ + a i • Einv gUnit)) +
        c (Fin.last k).succ • (A φ + b • Einv gUnit)) = 0 := by
      rw [map_add, map_add, map_smul, map_smul, _root_.map_sum]
      simp_rw [map_smul, ← hud]; rw [← hu₀, ← hulast, add_assoc]; exact hc
    have hc_pre := hamFlow_injective V.1 τk (hc_E.trans (map_zero _).symm)
    have hc_rearr : (∑ i : Fin k, c i.castSucc.succ * a i + c (Fin.last k).succ * b) •
          Einv gUnit + (c 0 * a₀) • A (Einv gUnit) + (c 0 + c (Fin.last k).succ) • w 0 +
        (∑ i : Fin k, c i.castSucc.succ • w i.succ) = 0 := by
      have hw0 : w 0 = A φ := rfl
      rw [hw0, ← hc_pre]
      simp only [smul_add, smul_smul, Finset.sum_add_distrib, add_smul]
      rw [Finset.sum_smul]; abel
    let d : Fin (k + 1 + 2) → ℝ :=
      Fin.cons (∑ i : Fin k, c i.castSucc.succ * a i + c (Fin.last k).succ * b)
        (Fin.cons (c 0 * a₀)
          (Fin.cons (c 0 + c (Fin.last k).succ) (fun i : Fin k ↦ c i.castSucc.succ)))
    let v_all : Fin (k + 1 + 2) → PhaseSpace N :=
      Fin.cons (Einv gUnit) (Fin.cons (A (Einv gUnit)) w)
    have hd_sum : ∑ j : Fin (k + 1 + 2), d j • v_all j = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [d, v_all, Fin.cons_zero, Fin.cons_succ]
      rw [← add_assoc, ← add_assoc]
      exact hc_rearr
    have hd0 := Fintype.linearIndependent_iff.mp hτk_li d hd_sum
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (by simpa [d] using hd0 (0 : Fin (k + 1 + 1)).succ)).resolve_right ha₀_ne
    have hclast : c (Fin.last k).succ = 0 := by
      have h := hd0 (0 : Fin (k + 1)).succ.succ
      simp only [d, Fin.cons_zero, Fin.cons_succ] at h; linarith
    have hcmid : ∀ i : Fin k, c i.castSucc.succ = 0 := fun i ↦ by
      simpa [d] using hd0 i.succ.succ.succ
    exact Fin.cases hc0 (Fin.lastCases hclast hcmid)

/-- For every `1 ≤ k ≤ 2 * N - 1`, there exists `τ ∈ posOrthant k` where the Fréchet
derivative `fderiv ℝ (jumpEval V.1 ψ k) τ` is injective. Works uniformly for all `N ≥ 1`. -/
theorem exists_posOrthant_injective_fderiv_jumpEval [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {h : ℝ} (hh : 0 < h) {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V.1 h)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N - 1) :
    ∃ τ ∈ posOrthant k, Function.Injective (fderiv ℝ (jumpEval V.1 ψ k) τ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases exists_posOrthant_linearIndependent_cons_fderiv hV hh hψ (k := m) (by omega) with
    ⟨τc, hτc_pos, hτc_li⟩
  let τ : Fin (m + 1) → ℝ := Fin.snoc τc 1
  rw [mem_posOrthant_iff] at hτc_pos
  have hτ_pos : τ ∈ posOrthant (m + 1) := (mem_posOrthant_iff (m + 1) τ).mpr fun j ↦
    Fin.lastCases (by simp [τ]) (fun i ↦ by simpa [τ, Fin.snoc_castSucc] using hτc_pos i) j
  refine ⟨τ, hτ_pos, ?_⟩
  have hτ_last : τ (Fin.last m) = 1 := by simp [τ]
  have hτ_init : Fin.init τ = τc := by ext i; simp [τ, Fin.init]
  let σ : Fin (m + 1) ≃ Fin (m + 1) :=
    ⟨Fin.lastCases 0 Fin.succ, Fin.cases (Fin.last m) Fin.castSucc,
      Fin.lastCases (by simp) (fun i ↦ by simp), Fin.cases (by simp) (fun i ↦ by simp)⟩
  let w : Fin (m + 1) → PhaseSpace N :=
    Fin.cons (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V.1) (jumpEval V.1 ψ m τc))
      (fun i : Fin m ↦ fderiv ℝ (jumpEval V.1 ψ m) τc (Pi.single i 1))
  have hcols : (fun j : Fin (m + 1) ↦ fderiv ℝ (jumpEval V.1 ψ (m + 1)) τ (Pi.single j 1)) =
      fun j ↦ jumpMap V.1 1 (w (σ j)) := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [fderiv_jumpEval_apply_last, hτ_last, hτ_init]; simp [σ, w]
    · rw [fderiv_jumpEval_apply_castSucc, hτ_last, hτ_init]; simp [σ, w]
  have hli_cols : LinearIndependent ℝ
      (fun j : Fin (m + 1) ↦ fderiv ℝ (jumpEval V.1 ψ (m + 1)) τ (Pi.single j 1)) := by
    rw [hcols]
    exact (hτc_li.comp σ σ.injective).map' (jumpMap V.1 1).toLinearMap
      (LinearMap.ker_eq_bot.mpr (jumpMap_injective V.1 1))
  rw [injective_iff_map_eq_zero]; intro v hv
  have hv_sum : v = ∑ j : Fin (m + 1), v j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
  rw [hv_sum, map_sum] at hv
  simp_rw [map_smul] at hv
  exact funext (Fintype.linearIndependent_iff.mp hli_cols v hv)

/-- Positive-definiteness of `V.1` for `V ∈ Vplus N`. -/
lemma posDef_of_mem_Vplus [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N) : V.1.PosDef :=
  (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1

/-- Iterated jump map conjugated onto the unit sphere $S^{2N-1}(1)$ via `sphereEquivEnergy`. -/
def jumpEvalSphere [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (ψ : energySurface V h) (m : ℕ) (τ : Fin m → ℝ) :
    Metric.sphere (0 : PhaseSpace N) 1 :=
  (sphereEquivEnergy hV hh).symm
    ⟨jumpEval V ψ.1 m τ, by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
      exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩

lemma jumpEvalSphere_def [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (ψ : energySurface V h) (m : ℕ) (τ : Fin m → ℝ) :
    jumpEvalSphere V hV hh ψ m τ = (sphereEquivEnergy hV hh).symm ⟨jumpEval V ψ.1 m τ, by
      rw [mem_energySurface_iff, hamiltonian_jumpEval V hV.isHermitian]
      exact (mem_energySurface_iff V h ψ.1).mp ψ.2⟩ := by rfl

@[simp] lemma coe_jumpEvalSphere [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) (m : ℕ) (τ : Fin m → ℝ) :
    ((jumpEvalSphere V hV hh ψ m τ : Metric.sphere (0 : PhaseSpace N) 1) : PhaseSpace N) =
      energyToSphereCLE hV hh (jumpEval V ψ.1 m τ) := by
  rw [jumpEvalSphere_def, coe_sphereEquivEnergy_symm_apply]

/-- Dimension fact `finrank ℝ (PhaseSpace N) = (2 * N - 1) + 1` for `[NeZero N]`. -/
theorem finrank_phaseSpace_fact [NeZero N] :
    Fact (Module.finrank ℝ (PhaseSpace N) = (2 * N - 1) + 1) :=
  ⟨by have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]; omega⟩

attribute [local instance] finrank_phaseSpace_fact

private lemma contMDiff_jumpEvalSphere [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) (k : ℕ) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞ (jumpEvalSphere V hV hh ψ k) := by
  have hcoe : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
      (fun τ : Fin k → ℝ ↦ energyToSphereCLE hV hh (jumpEval V ψ.1 k τ)) :=
    ((energyToSphereCLE hV hh).contDiff.comp (contDiff_jumpEval V ψ.1 k)).contMDiff
  have hmem : ∀ τ, energyToSphereCLE hV hh (jumpEval V ψ.1 k τ) ∈
      Metric.sphere (0 : PhaseSpace N) 1 := fun τ ↦
    (coe_jumpEvalSphere V hV hh ψ k τ) ▸ (jumpEvalSphere V hV hh ψ k τ).2
  rw [show jumpEvalSphere V hV hh ψ k = Set.codRestrict
      (fun τ ↦ energyToSphereCLE hV hh (jumpEval V ψ.1 k τ))
      (Metric.sphere (0 : PhaseSpace N) 1) hmem from
    funext fun τ ↦ Subtype.ext (coe_jumpEvalSphere V hV hh ψ k τ)]
  exact hcoe.codRestrict_sphere hmem

private lemma injective_mfderiv_jumpEvalSphere [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) {k : ℕ} {τ : Fin k → ℝ}
    (hinj : Function.Injective (fderiv ℝ (jumpEval V ψ.1 k) τ)) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1))
      (jumpEvalSphere V hV hh ψ k) τ) := by
  have hcomp_eq : ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘
      jumpEvalSphere V hV hh ψ k = fun x ↦ energyToSphereCLE hV hh (jumpEval V ψ.1 k x) :=
    funext (coe_jumpEvalSphere V hV hh ψ k)
  have hd : DifferentiableAt ℝ (jumpEval V ψ.1 k) τ :=
    ((contDiff_jumpEval V ψ.1 k).differentiable (by simp)).differentiableAt
  have hf_deriv : HasFDerivAt
      (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘ jumpEvalSphere V hV hh ψ k)
      ((energyToSphereCLE hV hh).toContinuousLinearMap ∘L fderiv ℝ (jumpEval V ψ.1 k) τ) τ := by
    rw [hcomp_eq]
    exact (energyToSphereCLE hV hh).toContinuousLinearMap.hasFDerivAt.comp τ hd.hasFDerivAt
  have hchain := mfderiv_comp τ
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_jumpEvalSphere V hV hh ψ k).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hf_deriv.fderiv] at hchain
  let e₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) τ).toContinuousLinearMap
  let e₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (jumpEvalSphere V hV hh ψ k τ).1).symm.toContinuousLinearMap
  have hinj_lhs : Function.Injective
      (e₁ ∘L ((energyToSphereCLE hV hh).toContinuousLinearMap ∘L
        fderiv ℝ (jumpEval V ψ.1 k) τ) ∘L e₀) := by
    simp only [e₀, e₁, ContinuousLinearMap.coe_comp]
    exact (ContinuousLinearEquiv.injective _).comp
      (((energyToSphereCLE hV hh).injective.comp hinj).comp (ContinuousLinearEquiv.injective _))
  dsimp only [e₀, e₁] at hinj_lhs
  dsimp only [Function.comp_apply] at hchain
  rw [hchain] at hinj_lhs
  exact Function.Injective.of_comp hinj_lhs

/-- Local Covering Theorem (Theorem 4, `main.tex:347-351, 808-876`): for `V ∈ Vplus N`,
`h > 0`, `ψ ∈ energySurface V.1 h`, and `1 ≤ k ≤ 2 * N - 1`, there exists a nonempty open set
`U ⊆ posOrthant k` on which both `jumpEvalSphere` and `jumpEval` are `C^∞` smooth embeddings. -/
theorem local_covering_smoothEmbedding [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N)
    {h : ℝ} (hh : 0 < h) {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V.1 h)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N - 1) :
    ∃ U : TopologicalSpace.Opens (Fin k → ℝ),
      (U : Set (Fin k → ℝ)).Nonempty ∧ (U : Set (Fin k → ℝ)) ⊆ posOrthant k ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞
          (fun τ : U ↦ jumpEvalSphere V.1 (posDef_of_mem_Vplus hV) hh ⟨ψ, hψ⟩ k τ.1) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
          (fun τ : U ↦ jumpEval V.1 ψ k τ.1) := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV
  let ψs : energySurface V.1 h := ⟨ψ, hψ⟩
  let f_sph : (Fin k → ℝ) → Metric.sphere (0 : PhaseSpace N) 1 :=
    jumpEvalSphere V.1 hVpos hh ψs k
  obtain ⟨τ₀, hτ₀_pos, hτ₀_inj⟩ := exists_posOrthant_injective_fderiv_jumpEval hV hh hψ hk1 hk2
  have hf_sph_smooth : ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞ f_sph :=
    contMDiff_jumpEvalSphere V.1 hVpos hh ψs k
  have hf_sph_inj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) f_sph τ₀) :=
    injective_mfderiv_jumpEvalSphere V.1 hVpos hh ψs hτ₀_inj
  let v₀ : Metric.sphere (0 : PhaseSpace N) 1 := f_sph τ₀
  let χ := stereographic' (2 * N - 1) (-v₀)
  let W₀ : Set (Fin k → ℝ) := posOrthant k ∩ f_sph ⁻¹' χ.source
  have hW₀_open : IsOpen W₀ :=
    (isOpen_posOrthant k).inter (χ.open_source.preimage hf_sph_smooth.continuous)
  have hτ₀_W₀ : τ₀ ∈ W₀ := ⟨hτ₀_pos, by simpa [χ, v₀] using ne_neg_of_mem_unit_sphere ℝ v₀⟩
  let g : (Fin k → ℝ) → EuclideanSpace ℝ (Fin (2 * N - 1)) := χ ∘ f_sph
  have hg_cont : ContDiffOn ℝ ∞ g W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas
        (TauCeti.stereographic'_mem_maximalAtlas (n := 2 * N - 1) (k := ∞) (-v₀))).comp
        hf_sph_smooth.contMDiffOn fun _ hτ ↦ hτ.2)
  have hg_inj : Function.Injective (fderiv ℝ g τ₀) := by
    have hχ_loc : IsLocalDiffeomorphAt (𝓡 (2 * N - 1)) (𝓡 (2 * N - 1)) ∞ χ v₀ :=
      χ.isLocalDiffeomorphAt_of_mem_maximalAtlas (TauCeti.stereographic'_mem_maximalAtlas (-v₀))
        hτ₀_W₀.2
    have hchain := mfderiv_comp τ₀ (hχ_loc.mdifferentiableAt (by simp))
      (hf_sph_smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    let e₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) τ₀).toContinuousLinearMap
    let e₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g τ₀)).symm.toContinuousLinearMap
    have hinj_lhs : Function.Injective (e₁ ∘L fderiv ℝ g τ₀ ∘L e₀) := by
      dsimp only [e₀, e₁, g]; rw [hchain]
      exact ((hχ_loc.isInvertible_mfderiv (by simp)).injective).comp hf_sph_inj
    have hinj1 : Function.Injective (fderiv ℝ g τ₀ ∘L e₀) :=
      Function.Injective.of_comp (f := e₁) hinj_lhs
    intro u v huv
    obtain ⟨u', rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) τ₀).surjective u
    obtain ⟨v', rfl⟩ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) τ₀).surjective v
    exact congrArg e₀ (hinj1 huv)
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hg_inj
  let fP : (Fin k → ℝ) → (Fin k → ℝ) := P ∘ g
  have hfP_cont : ContDiffOn ℝ ∞ fP W₀ := P.contDiff.comp_contDiffOn hg_cont
  have hfP_deriv : (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ) :
      (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) = fderiv ℝ fP τ₀ := by
    have hg_diff : DifferentiableAt ℝ g τ₀ :=
      (hg_cont.contDiffAt (hW₀_open.mem_nhds hτ₀_W₀)).differentiableAt (by simp)
    rw [(P.hasFDerivAt.comp τ₀ hg_diff.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v ↦ (hP v).symm
  obtain ⟨Θ, hΘ_eq, hτ₀_Θ, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hfP_cont hW₀_open hτ₀_W₀ (by simp) hfP_deriv
  let U : TopologicalSpace.Opens (Fin k → ℝ) := ⟨Θ.source, Θ.open_source⟩
  let V_E : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * N - 1))) :=
    ⟨P ⁻¹' Θ.target, Θ.open_target.preimage P.continuous⟩
  have hg_mem : ∀ τ : U, g τ.1 ∈ V_E := fun τ ↦ by
    have hmem : P (g τ.1) = Θ τ.1 := by rw [hΘ_eq]; rfl
    exact show P (g τ.1) ∈ Θ.target from hmem ▸ Θ.map_source τ.2
  let g_UV : U → V_E := fun τ ↦ ⟨g τ.1, hg_mem τ⟩
  let L_E : V_E → U := fun y ↦ ⟨Θ.symm (P y.1), Θ.map_target y.2⟩
  have hg_UV_smooth : ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞ g_UV := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact (hg_cont.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun τ ↦ hΘ_sub τ.2 :
      ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞ (g ∘ (Subtype.val : U → Fin k → ℝ)))
  have hL_E_smooth : ContMDiff (𝓡 (2 * N - 1)) 𝓘(ℝ, Fin k → ℝ) 1 L_E := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact ((hΘ_symm.of_le (by simp)).contMDiffOn.comp_contMDiff
        (P.contDiff.contMDiff.comp contMDiff_subtype_val) fun y ↦ y.2 :
      ContMDiff (𝓡 (2 * N - 1)) 𝓘(ℝ, Fin k → ℝ) 1 (Θ.symm ∘ fun y : V_E ↦ P y.1))
  have hleft_inv : LeftInverse L_E g_UV := fun τ ↦ Subtype.ext <| by
    have hmem : P (g τ.1) = Θ τ.1 := by rw [hΘ_eq]; rfl
    exact show Θ.symm (P (g τ.1)) = τ.1 from hmem ▸ Θ.left_inv τ.2
  have hg_U_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞
      (fun τ : U ↦ g τ.1) :=
    (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff (U := V_E) (g := g_UV)).mpr
      (hg_UV_smooth.isSmoothEmbedding_of_leftInverse (by simp) hL_E_smooth hleft_inv)
  have hsphere_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * N - 1)) ∞
      (fun τ : U ↦ f_sph τ.1) := by
    rw [← show (χ.symm ∘ fun τ : U ↦ g τ.1) = fun τ : U ↦ f_sph τ.1 from
      funext fun τ ↦ χ.left_inv (hΘ_sub τ.2).2]
    refine TauCeti.isSmoothEmbedding_isLocalDiffeomorphAt_comp (s := Set.univ) (fun τ ↦
      χ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (TauCeti.stereographic'_mem_maximalAtlas (-v₀)) (by simp [χ]))
      (subset_univ _)
      ((TauCeti.isSmoothEmbedding_stereographic'_symm (k := ∞) (-v₀)).isEmbedding.comp
        IsEmbedding.subtypeVal)
      hg_U_emb
  have hamb_eq : (fun τ : U ↦ jumpEval V.1 ψ k τ.1) = (energyToSphereCLE hVpos hh).symm ∘
      ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘
      (fun τ : U ↦ f_sph τ.1) := by
    funext τ; dsimp only [f_sph, Function.comp_apply]
    rw [coe_jumpEvalSphere, ContinuousLinearEquiv.symm_apply_apply]
  have hamb_emb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
      (fun τ : U ↦ jumpEval V.1 ψ k τ.1) := by
    rw [hamb_eq]
    let Tinv := (energyToSphereCLE hVpos hh).symm
    have hcoe_sph : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
        (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘ fun τ : U ↦ f_sph τ.1) :=
      (contMDiff_coe_sphere (m := ∞)).comp hsphere_emb.contMDiff
    have hcomp_md : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N) ∞
        (Tinv ∘ ((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘
          fun τ : U ↦ f_sph τ.1) := Tinv.contDiff.contMDiff.comp hcoe_sph
    refine ⟨hcomp_md.isImmersion_of_injective_mfderiv (by simp) fun τ ↦ ?_,
      Tinv.toHomeomorph.isEmbedding.comp (IsEmbedding.subtypeVal.comp hsphere_emb.isEmbedding)⟩
    have h1 := mfderiv_comp τ ((Tinv.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      (hcoe_sph.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp τ ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
      (hsphere_emb.contMDiff.mdifferentiableAt (by simp))
    have hTinv_inj : Function.Injective (mfderiv 𝓘(ℝ, PhaseSpace N) 𝓘(ℝ, PhaseSpace N)
        Tinv (f_sph τ.1 : PhaseSpace N)) := by
      rw [mfderiv_eq_fderiv, Tinv.hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.coe_comp]
      exact (ContinuousLinearEquiv.injective _).comp
        (Tinv.injective.comp (ContinuousLinearEquiv.injective _))
    have hinj_coe : Function.Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, PhaseSpace N)
        (((↑) : Metric.sphere (0 : PhaseSpace N) 1 → PhaseSpace N) ∘
          fun τ : U ↦ f_sph τ.1) τ) := by
      rw [h2]; exact (injective_mvfderiv_subtypeVal_sphere (f_sph τ.1)).comp
        (hsphere_emb.isImmersion.mfderiv_injective (by simp) τ)
    rw [h1]; exact hTinv_inj.comp hinj_coe
  exact ⟨U, ⟨τ₀, hτ₀_Θ⟩, hΘ_sub.trans inter_subset_left, hsphere_emb, hamb_emb⟩

/-- Full-dimension (`k = 2 * N - 1`) local diffeomorphism theorem: there exists `τ₀ ∈ posOrthant`
at which `jumpEvalSphere` is a `C^∞` local diffeomorphism onto $S^{2N-1}(1)$. -/
theorem exists_posOrthant_isLocalDiffeomorphAt_jumpEvalSphere [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) {h : ℝ} (hh : 0 < h) {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V.1 h) :
    ∃ τ₀ ∈ posOrthant (2 * N - 1),
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin (2 * N - 1) → ℝ) (𝓡 (2 * N - 1)) ∞
        (jumpEvalSphere V.1 (posDef_of_mem_Vplus hV) hh ⟨ψ, hψ⟩ (2 * N - 1)) τ₀ := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV
  let ψs : energySurface V.1 h := ⟨ψ, hψ⟩
  obtain ⟨τ₀, hτ₀_pos, hτ₀_inj⟩ :=
    exists_posOrthant_injective_fderiv_jumpEval hV hh hψ (k := 2 * N - 1) (by omega) le_rfl
  refine ⟨τ₀, hτ₀_pos, ?_⟩
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_jumpEvalSphere V.1 hVpos hh ψs (2 * N - 1)).contMDiffOn
    isOpen_univ (mem_univ τ₀) (BoundarylessManifold.isInteriorPoint) (by simp)
    (injective_mfderiv_jumpEvalSphere V.1 hVpos hh ψs hτ₀_inj) ?_
  simp

end LocalCoveringTheorem

end

end Papers.arxiv_1503_04531
