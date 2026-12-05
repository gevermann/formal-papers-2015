module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth `(0, k)`-Tensor Bundles and Induced Levi-Civita Connections

Smooth vector bundle `CovTensor0 I M k` of `(0, k)`-covariant tensors on a smooth manifold `M`,
multilinear evaluation `evalCovTensor0`, multilinear constructor `mkCovTensor0`, section-testing
smoothness criterion `isSmoothTensorField0_iff_eval`, induced covariant derivatives
`covTensor0OfConnection`, `covTensor0`, and `covDerivField`, the Leibniz evaluation identity
`evalCovTensor0_covTensor0_apply`, and curvature-action identity
`evalCovTensor0_curvatureTensor_apply` under standard Lean axioms, supporting
Absos Ali Shaikh, Indranil Roy, and Haradhan Kundu, *On super generalized recurrent manifolds*,
`arXiv:1504.02535v1`.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

/-- Bundled normed model fiber for `(0, k)`-tensors. -/
structure CovTensor0ModelPkg (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying normed model type. -/
  model : Type uE
  /-- Normed additive group structure on `model`. -/
  instNAG : NormedAddCommGroup model
  /-- Real normed space structure on `model`. -/
  instNS : NormedSpace ℝ model
  /-- Finite-dimensionality when `E` is finite-dimensional. -/
  instFD : [FiniteDimensional ℝ E] → FiniteDimensional ℝ model

/-- Recursive normed model fibers `E →L[ℝ] ⋯ →L[ℝ] ℝ` for positive tensor order `m + 1`. -/
@[expose] def covTensor0ModelPosPkg (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → CovTensor0ModelPkg E
  | 0 =>
    { model := E →L[ℝ] ℝ
      instNAG := inferInstance
      instNS := inferInstance
      instFD := inferInstance }
  | m + 1 =>
    let P := covTensor0ModelPosPkg E m
    let _ := P.instNAG
    let _ := P.instNS
    { model := E →L[ℝ] P.model
      instNAG := inferInstance
      instNS := inferInstance
      instFD := fun [FiniteDimensional ℝ E] ↦
        let _ : FiniteDimensional ℝ P.model := P.instFD
        inferInstance }

/-- Normed model fiber package for `(0, k)`-tensors of arbitrary order `k : ℕ`. -/
@[expose] def covTensor0ModelPkg (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → CovTensor0ModelPkg E
  | 0 =>
    { model := WithLp 2 ((Fin 0 → E) × ℝ)
      instNAG := inferInstance
      instNS := inferInstance
      instFD := inferInstance }
  | m + 1 => covTensor0ModelPosPkg E m

/-- Model normed fiber of the smooth `(0, k)`-tensor bundle over a manifold modeled on `E`. -/
@[expose] def CovTensor0Model
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Type uE :=
  (covTensor0ModelPkg E k).model

/-- Normed additive group instance on `CovTensor0Model E k`. -/
instance instNormedAddCommGroupCovTensor0Model
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    NormedAddCommGroup (CovTensor0Model E k) :=
  (covTensor0ModelPkg E k).instNAG

/-- Real normed space instance on `CovTensor0Model E k`. -/
instance instNormedSpaceCovTensor0Model
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    NormedSpace ℝ (CovTensor0Model E k) :=
  (covTensor0ModelPkg E k).instNS

/-- Finite-dimensionality of `CovTensor0Model E k` when `E` is finite-dimensional. -/
instance instFiniteDimensionalCovTensor0Model
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (CovTensor0Model E k) :=
  (covTensor0ModelPkg E k).instFD

/-- Bundled smooth vector bundle and connection structure for `(0, k)`-tensors on `M`. -/
structure CovTensor0BundlePkg {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ) where
  /-- Fiber family over `M`. -/
  bundle : M → Type uE
  /-- Total-space topology. -/
  instTopTotal : TopologicalSpace (TotalSpace (CovTensor0Model E k) bundle)
  /-- Fiberwise additive commutative group structure. -/
  instACG : ∀ x, AddCommGroup (bundle x)
  /-- Fiberwise real module structure. -/
  instMod : ∀ x, Module ℝ (bundle x)
  /-- Fiberwise topology. -/
  instTop : ∀ x, TopologicalSpace (bundle x)
  /-- Fiberwise topological additive group structure. -/
  instTopAG : ∀ x, IsTopologicalAddGroup (bundle x)
  /-- Fiberwise continuous scalar multiplication. -/
  instContSMul : ∀ x, ContinuousSMul ℝ (bundle x)
  /-- Fiber bundle structure. -/
  instFB : FiberBundle (CovTensor0Model E k) bundle
  /-- Real vector bundle structure. -/
  instVB : VectorBundle ℝ (CovTensor0Model E k) bundle
  /-- Smooth vector bundle structure. -/
  instCMDVB : ContMDiffVectorBundle ∞ (CovTensor0Model E k) bundle I
  /-- Induced covariant derivative from any connection `cov` on `TM`. -/
  covOfConn : [FiniteDimensional ℝ E] →
    CovariantDerivative I E (TangentSpace I : M → Type _) →
    CovariantDerivative I (CovTensor0Model E k) bundle
  /-- Smoothness of `covOfConn cov` when `cov` is smooth on a Hausdorff manifold. -/
  instCMDCov : ∀ [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞],
    ContMDiffCovariantDerivative (covOfConn cov) ∞

/-- Recursive smooth vector bundle packages for `(0, m + 1)`-tensors on `M`. -/
@[expose] def covTensor0BundlePosPkg {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    (m : ℕ) → CovTensor0BundlePkg I M (m + 1) :=
  Nat.rec
    (let _ : NormedAddCommGroup (CovTensor0Model E 1) :=
      inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
     let _ : NormedSpace ℝ (CovTensor0Model E 1) :=
      inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
     { bundle := fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x
       instTopTotal := inferInstanceAs
         (TopologicalSpace (TotalSpace (E →L[ℝ] ℝ)
           (fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)))
       instACG := inferInstance
       instMod := inferInstance
       instTop := inferInstance
       instTopAG := inferInstance
       instContSMul := inferInstance
       instFB := inferInstanceAs
         (FiberBundle (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))
       instVB := inferInstanceAs
         (VectorBundle ℝ (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))
       instCMDVB := inferInstanceAs
         (ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
           (fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) I)
       covOfConn := fun [FiniteDimensional ℝ E] cov ↦
         (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ) :
           CovariantDerivative I (E →L[ℝ] ℝ)
             (fun x ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))
       instCMDCov := fun [FiniteDimensional ℝ E] [T2Space M] cov _ ↦
         inferInstanceAs
           (ContMDiffCovariantDerivative
             (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ)) ∞) })
    (fun m P ↦
      let _ : NormedAddCommGroup (CovTensor0Model E (m + 1)) :=
        instNormedAddCommGroupCovTensor0Model E (m + 1)
      let _ : NormedSpace ℝ (CovTensor0Model E (m + 1)) :=
        instNormedSpaceCovTensor0Model E (m + 1)
      let _ := P.instTopTotal
      let _ := P.instACG
      let _ := P.instMod
      let _ := P.instTop
      let _ := P.instTopAG
      let _ := P.instContSMul
      let _ := P.instFB
      let _ := P.instVB
      let _ := P.instCMDVB
      { bundle := fun x ↦ TangentSpace I x →L[ℝ] P.bundle x
        instTopTotal := inferInstanceAs
          (TopologicalSpace (TotalSpace (E →L[ℝ] CovTensor0Model E (m + 1))
            (fun x ↦ TangentSpace I x →L[ℝ] P.bundle x)))
        instACG := inferInstance
        instMod := inferInstance
        instTop := inferInstance
        instTopAG := inferInstance
        instContSMul := inferInstance
        instFB := inferInstanceAs
          (FiberBundle (E →L[ℝ] CovTensor0Model E (m + 1))
            (fun x ↦ TangentSpace I x →L[ℝ] P.bundle x))
        instVB := inferInstanceAs
          (VectorBundle ℝ (E →L[ℝ] CovTensor0Model E (m + 1))
            (fun x ↦ TangentSpace I x →L[ℝ] P.bundle x))
        instCMDVB := inferInstanceAs
          (ContMDiffVectorBundle ∞ (E →L[ℝ] CovTensor0Model E (m + 1))
            (fun x ↦ TangentSpace I x →L[ℝ] P.bundle x) I)
        covOfConn := fun [FiniteDimensional ℝ E] cov ↦
          (cov.hom (P.covOfConn cov) :
            CovariantDerivative I (E →L[ℝ] CovTensor0Model E (m + 1))
              (fun x ↦ TangentSpace I x →L[ℝ] P.bundle x))
        instCMDCov := fun [FiniteDimensional ℝ E] [T2Space M] cov _ ↦
          let _ : FiniteDimensional ℝ (CovTensor0Model E (m + 1)) :=
            instFiniteDimensionalCovTensor0Model E (m + 1)
          let _ : ContMDiffCovariantDerivative (P.covOfConn cov) ∞ := P.instCMDCov cov
          inferInstanceAs (ContMDiffCovariantDerivative (cov.hom (P.covOfConn cov)) ∞) })

/-- Smooth vector bundle package for `(0, k)`-tensors on `M` of arbitrary order `k : ℕ`. -/
@[expose] def covTensor0BundlePkg {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    (k : ℕ) → CovTensor0BundlePkg I M k
  | 0 =>
    let F0 := WithLp 2 ((Fin 0 → E) × ℝ)
    let _ : NormedAddCommGroup (CovTensor0Model E 0) :=
      inferInstanceAs (NormedAddCommGroup F0)
    let _ : NormedSpace ℝ (CovTensor0Model E 0) :=
      inferInstanceAs (NormedSpace ℝ F0)
    { bundle := Bundle.Trivial M F0
      instTopTotal := inferInstanceAs (TopologicalSpace (TotalSpace F0 (Bundle.Trivial M F0)))
      instACG := inferInstance
      instMod := inferInstance
      instTop := inferInstance
      instTopAG := inferInstance
      instContSMul := inferInstance
      instFB := inferInstanceAs (FiberBundle F0 (Bundle.Trivial M F0))
      instVB := inferInstanceAs (VectorBundle ℝ F0 (Bundle.Trivial M F0))
      instCMDVB := inferInstanceAs (ContMDiffVectorBundle ∞ F0 (Bundle.Trivial M F0) I)
      covOfConn := fun [FiniteDimensional ℝ E] _ ↦
        CovariantDerivative.trivial (I := I) (M := M) F0
      instCMDCov := fun [FiniteDimensional ℝ E] [T2Space M] _ _ ↦
        inferInstanceAs
          (ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := I) (M := M) F0) ∞) }
  | m + 1 => covTensor0BundlePosPkg I M m

section BundleDefs

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth vector bundle of continuous `(0, k)`-tensors over `M`. -/
@[expose] def CovTensor0 (k : ℕ) : M → Type uE :=
  (covTensor0BundlePkg I M k).bundle

/-- Total-space topology on the `(0, k)`-tensor bundle. -/
instance instTopologicalSpaceTotalSpaceCovTensor0 (k : ℕ) :
    TopologicalSpace (TotalSpace (CovTensor0Model E k) (CovTensor0 I M k)) :=
  (covTensor0BundlePkg I M k).instTopTotal

/-- Fiberwise additive group structure on `CovTensor0 I M k x`. -/
instance instAddCommGroupCovTensor0 (k : ℕ) (x : M) :
    AddCommGroup (CovTensor0 I M k x) :=
  (covTensor0BundlePkg I M k).instACG x

/-- Fiberwise real module structure on `CovTensor0 I M k x`. -/
instance instModuleCovTensor0 (k : ℕ) (x : M) :
    Module ℝ (CovTensor0 I M k x) :=
  (covTensor0BundlePkg I M k).instMod x

/-- Fiberwise topology on `CovTensor0 I M k x`. -/
instance instTopologicalSpaceCovTensor0 (k : ℕ) (x : M) :
    TopologicalSpace (CovTensor0 I M k x) :=
  (covTensor0BundlePkg I M k).instTop x

/-- Fiberwise topological additive group instance on `CovTensor0 I M k x`. -/
instance instIsTopologicalAddGroupCovTensor0 (k : ℕ) (x : M) :
    IsTopologicalAddGroup (CovTensor0 I M k x) :=
  (covTensor0BundlePkg I M k).instTopAG x

/-- Fiberwise continuous scalar multiplication on `CovTensor0 I M k x`. -/
instance instContinuousSMulCovTensor0 (k : ℕ) (x : M) :
    ContinuousSMul ℝ (CovTensor0 I M k x) :=
  (covTensor0BundlePkg I M k).instContSMul x

/-- Fiber bundle instance on `CovTensor0 I M k`. -/
instance instFiberBundleCovTensor0 (k : ℕ) :
    FiberBundle (CovTensor0Model E k) (CovTensor0 I M k) :=
  (covTensor0BundlePkg I M k).instFB

/-- Real vector bundle instance on `CovTensor0 I M k`. -/
instance instVectorBundleCovTensor0 (k : ℕ) :
    VectorBundle ℝ (CovTensor0Model E k) (CovTensor0 I M k) :=
  (covTensor0BundlePkg I M k).instVB

/-- Smooth vector bundle instance on `CovTensor0 I M k`. -/
instance instContMDiffVectorBundleCovTensor0 (k : ℕ) :
    ContMDiffVectorBundle ∞ (CovTensor0Model E k) (CovTensor0 I M k) I :=
  (covTensor0BundlePkg I M k).instCMDVB

/-- Type of `(0, k)`-tensor fields (sections of `CovTensor0 I M k`) on `M`. -/
abbrev TensorField0 (k : ℕ) : Type _ :=
  Π x : M, CovTensor0 I M k x

end BundleDefs

section EvalAndCov

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness predicate for a `(0, k)`-tensor field `T` on `M`. -/
def IsSmoothTensorField0 {k : ℕ} (T : TensorField0 I M k) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, CovTensor0Model E k)) ∞
    (fun x ↦ TotalSpace.mk' (CovTensor0Model E k) x (T x))

theorem isSmoothTensorField0_def {k : ℕ} (T : TensorField0 I M k) :
    IsSmoothTensorField0 T ↔
      ContMDiff I (I.prod 𝓘(ℝ, CovTensor0Model E k)) ∞
        (fun x ↦ TotalSpace.mk' (CovTensor0Model E k) x (T x)) := by
  rfl

/-- Real value of a `(0, 0)`-tensor at `x : M`. -/
@[expose] def covTensor0ZeroVal {x : M} (s : CovTensor0 I M 0 x) : ℝ :=
  (WithLp.ofLp s).2

/-- Construct a `(0, 0)`-tensor at `x : M` from a real scalar. -/
@[expose] def ofCovTensor0ZeroVal {x : M} (r : ℝ) : CovTensor0 I M 0 x :=
  WithLp.toLp 2 (0, r)

/-- Unfold a `(0, 1)`-tensor at `x : M` as a continuous linear functional `T_x M →L[ℝ] ℝ`. -/
@[expose] def covTensor0OneCLM {x : M} (α : CovTensor0 I M 1 x) :
    TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x :=
  α

/-- Construct a `(0, 1)`-tensor at `x : M` from `T_x M →L[ℝ] ℝ`. -/
@[expose] def ofCovTensor0OneCLM {x : M}
    (α : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) : CovTensor0 I M 1 x :=
  α

/-- Unfold a `(0, m + 2)`-tensor at `x : M` as `T_x M →L[ℝ] CovTensor0 I M (m + 1) x`. -/
@[expose] def covTensor0SuccSuccCLM {m : ℕ} {x : M} (S : CovTensor0 I M (m + 2) x) :
    TangentSpace I x →L[ℝ] CovTensor0 I M (m + 1) x :=
  S

/-- Construct a `(0, m + 2)`-tensor at `x : M` from `T_x M →L[ℝ] CovTensor0 I M (m + 1) x`. -/
@[expose] def ofCovTensor0SuccSuccCLM {m : ℕ} {x : M}
    (S : TangentSpace I x →L[ℝ] CovTensor0 I M (m + 1) x) : CovTensor0 I M (m + 2) x :=
  S

/-- Evaluation of a `(0, k)`-tensor `S` at `x : M` on `k` tangent vectors `v : Fin k → T_x M`,
ordered so that for `k ≥ 1` the outer linear argument receives `v (Fin.last _)`, matching the
covariant-derivative convention `(∇T)(X₁, ..., X_k, X) = (∇_X T)(X₁, ..., X_k)`. -/
def evalCovTensor0 : ∀ {k : ℕ} {x : M}, CovTensor0 I M k x → (Fin k → TangentSpace I x) → ℝ
  | 0, _, s, _ => covTensor0ZeroVal s
  | 1, _, α, v => covTensor0OneCLM α (v 0)
  | m + 2, _, S, v =>
      evalCovTensor0 (k := m + 1) (covTensor0SuccSuccCLM S (v (Fin.last (m + 1)))) (Fin.init v)

theorem evalCovTensor0_zero_order {x : M} (s : CovTensor0 I M 0 x)
    (v : Fin 0 → TangentSpace I x) :
    evalCovTensor0 s v = covTensor0ZeroVal s := by
  rfl

theorem evalCovTensor0_one {x : M} (α : CovTensor0 I M 1 x) (v : Fin 1 → TangentSpace I x) :
    evalCovTensor0 α v = covTensor0OneCLM α (v 0) := by
  rfl

theorem evalCovTensor0_succ_succ {m : ℕ} {x : M} (S : CovTensor0 I M (m + 2) x)
    (v : Fin (m + 2) → TangentSpace I x) :
    evalCovTensor0 S v =
      evalCovTensor0 (k := m + 1)
        (covTensor0SuccSuccCLM S (v (Fin.last (m + 1)))) (Fin.init v) := by
  rfl

@[simp]
theorem evalCovTensor0_zero (k : ℕ) (x : M) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (0 : CovTensor0 I M k x) v = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ]
      exact ih (Fin.init v)

@[simp]
theorem evalCovTensor0_add {k : ℕ} {x : M} (S T : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (S + T) v = evalCovTensor0 S v + evalCovTensor0 T v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
      exact ih (covTensor0SuccSuccCLM S (v (Fin.last (n + 1))))
        (covTensor0SuccSuccCLM T (v (Fin.last (n + 1)))) (Fin.init v)

@[simp]
theorem evalCovTensor0_sub {k : ℕ} {x : M} (S T : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (S - T) v = evalCovTensor0 S v - evalCovTensor0 T v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
      exact ih (covTensor0SuccSuccCLM S (v (Fin.last (n + 1))))
        (covTensor0SuccSuccCLM T (v (Fin.last (n + 1)))) (Fin.init v)

@[simp]
theorem evalCovTensor0_neg {k : ℕ} {x : M} (S : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (-S) v = -evalCovTensor0 S v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
      exact ih (covTensor0SuccSuccCLM S (v (Fin.last (n + 1)))) (Fin.init v)

@[simp]
theorem evalCovTensor0_smul {k : ℕ} {x : M} (c : ℝ) (S : CovTensor0 I M k x)
    (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (c • S) v = c * evalCovTensor0 S v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ, evalCovTensor0_succ_succ]
      exact ih (covTensor0SuccSuccCLM S (v (Fin.last (n + 1)))) (Fin.init v)

@[simp]
theorem evalCovTensor0_sum {ι : Type*} {k : ℕ} {x : M} (s : Finset ι)
    (f : ι → CovTensor0 I M k x) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (∑ i ∈ s, f i) v = ∑ i ∈ s, evalCovTensor0 (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise extensionality of `(0, k)`-tensors via evaluation on `k`-tuples of tangent vectors. -/
theorem covTensor0_ext {k : ℕ} {x : M} {S T : CovTensor0 I M k x}
    (h : ∀ v : Fin k → TangentSpace I x, evalCovTensor0 S v = evalCovTensor0 T v) : S = T := by
  induction k with
  | zero =>
    apply WithLp.ofLp_injective 2
    exact Prod.ext (funext fun i ↦ Fin.elim0 i) (h Fin.elim0)
  | succ m ih =>
    cases m with
    | zero =>
      change covTensor0OneCLM S = covTensor0OneCLM T
      exact ContinuousLinearMap.ext fun w ↦ by simpa [evalCovTensor0_one] using h ![w]
    | succ n =>
      change covTensor0SuccSuccCLM S = covTensor0SuccSuccCLM T
      refine ContinuousLinearMap.ext fun w ↦ ih fun u ↦ ?_
      simpa [evalCovTensor0_succ_succ] using h (Fin.snoc u w)

/-- Global extensionality of `(0, k)`-tensor fields via pointwise evaluation on `k`-tuples. -/
theorem tensorField0_ext {k : ℕ} {S T : TensorField0 I M k}
    (h : ∀ (x : M) (v : Fin k → TangentSpace I x),
      evalCovTensor0 (S x) v = evalCovTensor0 (T x) v) :
    S = T :=
  funext fun x ↦ covTensor0_ext (h x)

private def snocMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 1) ↦ V) ℝ) :
    V →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ V) ℝ where
  toFun w :=
    { toFun := fun u ↦ f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w)
      map_update_add' := fun u i a b ↦ by
        have hupd : ∀ z, Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) (Function.update u i z) w =
            Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w) i.castSucc z := by
          intro z
          ext j
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
          · by_cases hr : r = i
            · subst hr; simp
            · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.castSucc_inj.not.mpr hr)]
        rw [hupd, hupd, hupd, f.map_update_add]
      map_update_smul' := fun u i c a ↦ by
        have hupd : ∀ z, Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) (Function.update u i z) w =
            Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w) i.castSucc z := by
          intro z
          ext j
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
          · by_cases hr : r = i
            · subst hr; simp
            · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.castSucc_inj.not.mpr hr)]
        rw [hupd, hupd, f.map_update_smul] }
  map_add' w₁ w₂ := by
    ext u
    have hsnoc : ∀ z, Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u z =
        Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u 0) (Fin.last m) z := by
      intro z
      ext j
      refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
    change f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u (w₁ + w₂)) =
      f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w₁) +
        f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w₂)
    rw [hsnoc (w₁ + w₂), hsnoc w₁, hsnoc w₂, f.map_update_add]
  map_smul' c w := by
    ext u
    have hsnoc : ∀ z, Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u z =
        Function.update (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u 0) (Fin.last m) z := by
      intro z
      ext j
      refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
    change f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u (c • w)) =
      c • f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ V) u w)
    rw [hsnoc (c • w), hsnoc w, f.map_update_smul, RingHom.id_apply]

/-- Construct a `(0, k)`-tensor at `x : M` from a multilinear map `(T_x M)^k → ℝ` on a
finite-dimensional manifold. -/
def mkCovTensor0 [FiniteDimensional ℝ E] : ∀ {k : ℕ} {x : M},
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ →ₗ[ℝ] CovTensor0 I M k x
  | 0, _ =>
    { toFun := fun f ↦ ofCovTensor0ZeroVal (f 0)
      map_add' := fun f₁ f₂ ↦ by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp [ofCovTensor0ZeroVal]; rfl)
      map_smul' := fun c f ↦ by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp [ofCovTensor0ZeroVal]; rfl) }
  | 1, x =>
    { toFun := fun f ↦
        ofCovTensor0OneCLM <| LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ (f ![w] : Bundle.Trivial M ℝ x)
            map_add' := fun a b ↦ by
              have h : ∀ z : TangentSpace I x, (![z] : Fin 1 → TangentSpace I x) =
                  Function.update (0 : Fin 1 → TangentSpace I x) 0 z :=
                fun z ↦ by ext i; fin_cases i; rfl
              change f ![a + b] = f ![a] + f ![b]
              rw [h (a + b), h a, h b, f.map_update_add]
            map_smul' := fun c a ↦ by
              have h : ∀ z : TangentSpace I x, (![z] : Fin 1 → TangentSpace I x) =
                  Function.update (0 : Fin 1 → TangentSpace I x) 0 z :=
                fun z ↦ by ext i; fin_cases i; rfl
              change f ![c • a] = c * f ![a]
              rw [h (c • a), h a, f.map_update_smul]
              rfl }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
  | m + 2, x =>
    { toFun := fun f ↦
        ofCovTensor0SuccSuccCLM <| LinearMap.toContinuousLinearMap
          ((mkCovTensor0 (k := m + 1) (x := x)).comp (snocMultilinear f))
      map_add' := fun f₁ f₂ ↦ by
        let L := fun f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 2) ↦ TangentSpace I x) ℝ ↦
          LinearMap.toContinuousLinearMap
            ((mkCovTensor0 (k := m + 1) (x := x)).comp (snocMultilinear f))
        suffices L (f₁ + f₂) = L f₁ + L f₂ from congrArg ofCovTensor0SuccSuccCLM this
        ext w
        change mkCovTensor0 (snocMultilinear (f₁ + f₂) w) =
          mkCovTensor0 (snocMultilinear f₁ w) + mkCovTensor0 (snocMultilinear f₂ w)
        rw [← map_add]; rfl
      map_smul' := fun c f ↦ by
        let L := fun f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 2) ↦ TangentSpace I x) ℝ ↦
          LinearMap.toContinuousLinearMap
            ((mkCovTensor0 (k := m + 1) (x := x)).comp (snocMultilinear f))
        suffices L (c • f) = c • L f from congrArg ofCovTensor0SuccSuccCLM this
        ext w
        change mkCovTensor0 (snocMultilinear (c • f) w) = c • mkCovTensor0 (snocMultilinear f w)
        rw [← map_smul]; rfl }

@[simp]
theorem evalCovTensor0_mkCovTensor0 [FiniteDimensional ℝ E] {k : ℕ} {x : M}
    (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (v : Fin k → TangentSpace I x) :
    evalCovTensor0 (mkCovTensor0 (I := I) (M := M) f) v = f v := by
  induction k with
  | zero =>
    rw [evalCovTensor0_zero_order]
    change f 0 = f v
    congr 1
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      rw [evalCovTensor0_one]
      change f ![v 0] = f v
      congr 1
      ext i
      fin_cases i
      rfl
    | succ n =>
      rw [evalCovTensor0_succ_succ]
      change evalCovTensor0 (mkCovTensor0 (snocMultilinear f (v (Fin.last (n + 1)))))
        (Fin.init v) = f v
      rw [ih]
      change f (Fin.snoc (Fin.init v) (v (Fin.last (n + 1)))) = f v
      rw [Fin.snoc_init_self]

/-- Smoothness of a `(0, 0)`-tensor field is smoothness into the model fiber. -/
theorem isSmoothTensorField0_zero_iff (T : TensorField0 I M 0) :
    IsSmoothTensorField0 T ↔ ContMDiff I 𝓘(ℝ, WithLp 2 ((Fin 0 → E) × ℝ)) ∞ T := by
  let F0 := WithLp 2 ((Fin 0 → E) × ℝ)
  let s : Π x : M, Bundle.Trivial M F0 x := T
  change ContMDiff I (I.prod 𝓘(ℝ, F0)) ∞ (fun x ↦ TotalSpace.mk' F0 x (s x)) ↔
    ContMDiff I 𝓘(ℝ, F0) ∞ s
  constructor
  · intro h x
    simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using h x
  · intro h x
    simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using h x

/-- Section-testing criterion for smoothness of a `(0, k)`-tensor field: `T` is smooth if and only
if evaluating `T` on every `k`-tuple of smooth vector fields produces a smooth scalar function. -/
theorem isSmoothTensorField0_iff_eval [FiniteDimensional ℝ E] [T2Space M] {k : ℕ}
    (T : TensorField0 I M k) :
    IsSmoothTensorField0 T ↔
      ∀ V : Fin k → Π x : M, TangentSpace I x, (∀ i, CMDiff ∞ (T% (V i))) →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ evalCovTensor0 (T x) (fun i ↦ V i x)) := by
  induction k with
  | zero =>
    rw [isSmoothTensorField0_zero_iff]
    let F0 := WithLp 2 ((Fin 0 → E) × ℝ)
    let proj : F0 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 0 → E) ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Fin 0 → E) ℝ).toContinuousLinearMap
    let lift : ℝ →L[ℝ] F0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Fin 0 → E) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Fin 0 → E) ℝ)
    constructor
    · intro hT V _
      have hp : (fun x ↦ evalCovTensor0 (T x) fun i ↦ V i x) = proj ∘ T := by
        ext x; rfl
      rw [hp]
      exact proj.contMDiff.comp hT
    · intro hV
      let V0 : Fin 0 → Π x : M, TangentSpace I x := fun i ↦ Fin.elim0 i
      have hscalar := hV V0 (fun i ↦ Fin.elim0 i)
      have heq : T = lift ∘ (fun x ↦ evalCovTensor0 (T x) fun i ↦ V0 i x) := by
        ext x
        apply WithLp.ofLp_injective 2
        exact Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
      rw [heq]
      exact lift.contMDiff.comp hscalar
  | succ m ih =>
    cases m with
    | zero =>
      rw [isSmoothTensorField0_def]
      change ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) x (covTensor0OneCLM (T x))) ↔ _
      rw [TauCeti.Manifold.contMDiff_hom_iff]
      constructor
      · intro hT V hV
        have hs := hT (V 0) (hV 0)
        intro x
        simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply, evalCovTensor0_one] using hs x
      · intro hT s hs
        have h := hT (fun _ ↦ s) (fun _ ↦ hs)
        intro x
        simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply, evalCovTensor0_one] using h x
    | succ n =>
      rw [isSmoothTensorField0_def]
      change ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] CovTensor0Model E (n + 1))) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] CovTensor0Model E (n + 1))
          (E := fun y ↦ TangentSpace I y →L[ℝ] CovTensor0 I M (n + 1) y)
          x (covTensor0SuccSuccCLM (T x))) ↔ _
      rw [TauCeti.Manifold.contMDiff_hom_iff]
      constructor
      · intro hT V hV
        have hstep : IsSmoothTensorField0
            (fun x ↦ covTensor0SuccSuccCLM (T x) (V (Fin.last (n + 1)) x)) :=
          hT (V (Fin.last (n + 1))) (hV (Fin.last (n + 1)))
        have heval := (ih _).mp hstep (fun i ↦ V i.castSucc) (fun i ↦ hV i.castSucc)
        have hfn : (fun x ↦ evalCovTensor0 (T x) (fun i ↦ V i x)) =
            (fun x ↦ evalCovTensor0 (covTensor0SuccSuccCLM (T x) (V (Fin.last (n + 1)) x))
              (fun i ↦ V i.castSucc x)) := by
          ext x
          rw [evalCovTensor0_succ_succ]
          rfl
        rw [hfn]
        exact heval
      · intro hT s hs
        rw [← isSmoothTensorField0_def, ih]
        intro U hU
        let V : Fin (n + 2) → Π x : M, TangentSpace I x :=
          Fin.snoc (α := fun _ : Fin (n + 2) ↦ Π x : M, TangentSpace I x) U s
        have hVsmooth : ∀ i, CMDiff ∞ (T% (V i)) := by
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [V] using hs
          · simpa [V] using hU j
        have h := hT V hVsmooth
        have hfn : (fun x ↦ evalCovTensor0 (covTensor0SuccSuccCLM (T x) (s x))
            (fun i ↦ U i x)) = (fun x ↦ evalCovTensor0 (T x) (fun i ↦ V i x)) := by
          ext x
          have hlast : V (Fin.last (n + 1)) x = s x := by simp [V]
          have hinit : Fin.init (fun i ↦ V i x) = fun i ↦ U i x := by
            ext i; simp [V, Fin.init]
          rw [evalCovTensor0_succ_succ, hlast, hinit]
        rw [hfn]
        exact h

theorem isSmoothTensorField0_zero {k : ℕ} :
    IsSmoothTensorField0 (0 : TensorField0 I M k) :=
  contMDiff_zeroSection ℝ (CovTensor0 I M k)

theorem IsSmoothTensorField0.add {k : ℕ} {S T : TensorField0 I M k}
    (hS : IsSmoothTensorField0 S) (hT : IsSmoothTensorField0 T) :
    IsSmoothTensorField0 (S + T) :=
  hS.add_section hT

theorem IsSmoothTensorField0.sub {k : ℕ} {S T : TensorField0 I M k}
    (hS : IsSmoothTensorField0 S) (hT : IsSmoothTensorField0 T) :
    IsSmoothTensorField0 (S - T) :=
  hS.sub_section hT

theorem IsSmoothTensorField0.neg {k : ℕ} {S : TensorField0 I M k}
    (hS : IsSmoothTensorField0 S) :
    IsSmoothTensorField0 (-S) :=
  hS.neg_section

theorem IsSmoothTensorField0.smul {k : ℕ} {f : M → ℝ} {S : TensorField0 I M k}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hS : IsSmoothTensorField0 S) :
    IsSmoothTensorField0 (f • S) :=
  hf.smul_section hS

theorem IsSmoothTensorField0.const_smul {k : ℕ} (c : ℝ) {S : TensorField0 I M k}
    (hS : IsSmoothTensorField0 S) :
    IsSmoothTensorField0 (c • S) :=
  (contMDiff_const (c := c)).smul_section hS

/-- Induced covariant derivative on `(0, k)`-tensor fields from a connection `cov` on `TM`. -/
def covTensor0OfConnection [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℕ) :
    CovariantDerivative I (CovTensor0Model E k) (CovTensor0 I M k) :=
  (covTensor0BundlePkg I M k).covOfConn cov

/-- Smoothness of the induced covariant derivative `covTensor0OfConnection`. -/
instance instContMDiffCovariantDerivativeCovTensor0 [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (k : ℕ) :
    ContMDiffCovariantDerivative (covTensor0OfConnection cov k) ∞ :=
  (covTensor0BundlePkg I M k).instCMDCov cov

/-- Induced Levi-Civita covariant derivative `∇` on `(0, k)`-tensor fields of a semi-Riemannian
manifold `(M, g)`. -/
def covTensor0 [FiniteDimensional ℝ E] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (k : ℕ) : CovariantDerivative I (CovTensor0Model E k) (CovTensor0 I M k) :=
  covTensor0OfConnection g.leviCivitaConnection k

theorem covTensor0_def [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (k : ℕ) :
    covTensor0 g k = covTensor0OfConnection g.leviCivitaConnection k := by
  rfl

/-- Smoothness of the Levi-Civita connection `g.leviCivitaConnection` on `TM`. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Smoothness of the induced Levi-Civita covariant derivative `covTensor0 g k`. -/
instance instContMDiffCovariantDerivativeMetricCovTensor0 [FiniteDimensional ℝ E] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (k : ℕ) :
    ContMDiffCovariantDerivative (covTensor0 g k) ∞ := by
  rw [covTensor0_def]
  infer_instance

/-- Total `(0, k + 1)`-covariant derivative field `∇T` associated to a connection `cov` on `TM`,
satisfying `(∇T)(X₁, ..., X_k, X) = (∇_X T)(X₁, ..., X_k)`. -/
def covDerivFieldOfConnection [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    ∀ {k : ℕ}, TensorField0 I M k → TensorField0 I M (k + 1)
  | 0, T, x =>
      ofCovTensor0OneCLM <|
        ((ContinuousLinearMap.snd ℝ (Fin 0 → E) ℝ).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (Fin 0 → E) ℝ).toContinuousLinearMap).comp
          (covTensor0OfConnection cov 0 T x)
  | m + 1, T, x => ofCovTensor0SuccSuccCLM (covTensor0OfConnection cov (m + 1) T x)

/-- Total `(0, k + 1)`-covariant derivative field `∇T` for the Levi-Civita connection of `g`. -/
def covDerivField [FiniteDimensional ℝ E] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {k : ℕ} (T : TensorField0 I M k) : TensorField0 I M (k + 1) :=
  covDerivFieldOfConnection g.leviCivitaConnection T

@[simp]
theorem evalCovTensor0_covDerivFieldOfConnection [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {k : ℕ}
    (T : TensorField0 I M k) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    evalCovTensor0 (covDerivFieldOfConnection cov T x) v =
      evalCovTensor0 (covTensor0OfConnection cov k T x (v (Fin.last k))) (Fin.init v) := by
  cases k with
  | zero => rfl
  | succ m => rfl

@[simp]
theorem evalCovTensor0_covDerivField [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : TensorField0 I M k) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    evalCovTensor0 (covDerivField g T x) v =
      evalCovTensor0 (covTensor0 g k T x (v (Fin.last k))) (Fin.init v) := by
  exact evalCovTensor0_covDerivFieldOfConnection g.leviCivitaConnection T x v

/-- Leibniz evaluation formula for `covTensor0OfConnection`:
`(∇_X T)(V_0, ..., V_{k-1}) = X(T(V_0, ..., V_{k-1})) - ∑_i T(V_0, ..., ∇_X V_i, ..., V_{k-1})`. -/
theorem evalCovTensor0_covTensor0OfConnection_apply [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T)
    {V : Fin k → Π y : M, TangentSpace I y} (hV : ∀ i, CMDiff ∞ (T% (V i)))
    (x : M) (X : TangentSpace I x) :
    evalCovTensor0 (covTensor0OfConnection cov k T x X) (fun i ↦ V i x) =
      mvfderiv I (fun y ↦ evalCovTensor0 (T y) (fun i ↦ V i y)) x X -
        ∑ i : Fin k, evalCovTensor0 (T x)
          (Function.update (fun j ↦ V j x) i (cov (V i) x X)) := by
  induction k with
  | zero =>
    let F0 := WithLp 2 ((Fin 0 → E) × ℝ)
    let σ : M → F0 := T
    let proj : F0 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 0 → E) ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Fin 0 → E) ℝ).toContinuousLinearMap
    have hT' : ContMDiff I 𝓘(ℝ, F0) ∞ σ := (isSmoothTensorField0_zero_iff T).mp hT
    have hchain := proj.mvfderiv_comp_apply (hT'.mdifferentiableAt (by simp)) X
    have hp : proj ∘ σ = fun y ↦ evalCovTensor0 (T y) (fun i ↦ V i y) := by
      ext y; rfl
    rw [← hp, hchain]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change (CovariantDerivative.trivial (I := I) F0 σ x X).ofLp.2 = proj (mvfderiv I σ x X)
    rw [CovariantDerivative.trivial_apply]
    rfl
  | succ m ih =>
    cases m with
    | zero =>
      have hT1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z)
            y (covTensor0OneCLM (T y))) := hT
      have hTdiff : MDiffAt
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z)
            y (covTensor0OneCLM (T y))) x :=
        (hT1 x).mdifferentiableAt (by simp)
      have hhom := CovariantDerivative.hom_apply cov
        (CovariantDerivative.trivial (I := I) (M := M) ℝ) hTdiff
        ((hV 0 x).mdifferentiableAt (by simp)) X
      rw [evalCovTensor0_one, Fin.sum_univ_one]
      simp only [evalCovTensor0_one]
      have hupd : Function.update (fun j : Fin 1 ↦ V j x) 0 (cov (V 0) x X) 0 = cov (V 0) x X := by
        simp
      rw [hupd]
      change ((cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ)
          (fun y ↦ covTensor0OneCLM (T y)) x X (V 0 x)) : ℝ) = _
      rw [hhom, CovariantDerivative.trivial_apply]
    | succ n =>
      have hTn : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] CovTensor0Model E (n + 1))) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] CovTensor0Model E (n + 1))
            (E := fun z ↦ TangentSpace I z →L[ℝ] CovTensor0 I M (n + 1) z)
            y (covTensor0SuccSuccCLM (T y))) := hT
      have hTdiff : MDiffAt
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] CovTensor0Model E (n + 1))
            (E := fun z ↦ TangentSpace I z →L[ℝ] CovTensor0 I M (n + 1) z)
            y (covTensor0SuccSuccCLM (T y))) x :=
        (hTn x).mdifferentiableAt (by simp)
      let Wlast := V (Fin.last (n + 1))
      have hWlast : CMDiff ∞ (T% Wlast) := hV (Fin.last (n + 1))
      have hhom := CovariantDerivative.hom_apply cov (covTensor0OfConnection cov (n + 1))
        hTdiff ((hWlast x).mdifferentiableAt (by simp)) X
      have hS : IsSmoothTensorField0 (fun y ↦ covTensor0SuccSuccCLM (T y) (Wlast y)) :=
        hTn.clm_bundle_apply hWlast
      rw [evalCovTensor0_succ_succ]
      change evalCovTensor0 (cov.hom (covTensor0OfConnection cov (n + 1))
          (fun y ↦ covTensor0SuccSuccCLM (T y)) x X (Wlast x))
          (Fin.init (fun i ↦ V i x)) = _
      rw [hhom, evalCovTensor0_sub]
      have hinit : Fin.init (fun i ↦ V i x) = fun j : Fin (n + 1) ↦ V j.castSucc x := by
        ext j; rfl
      rw [hinit, ih hS (fun j ↦ hV j.castSucc)]
      have hfun : (fun y ↦ evalCovTensor0 (covTensor0SuccSuccCLM (T y) (Wlast y))
          (fun j : Fin (n + 1) ↦ V j.castSucc y)) =
          (fun y ↦ evalCovTensor0 (T y) (fun i ↦ V i y)) := by
        ext y
        rw [evalCovTensor0_succ_succ]
        rfl
      rw [hfun]
      have hcast : ∀ i : Fin (n + 1),
          evalCovTensor0 (covTensor0SuccSuccCLM (T x) (Wlast x))
            (Function.update (fun j : Fin (n + 1) ↦ V j.castSucc x) i (cov (V i.castSucc) x X)) =
          evalCovTensor0 (T x)
            (Function.update (fun j : Fin (n + 2) ↦ V j x)
              i.castSucc (cov (V i.castSucc) x X)) := by
        intro i
        rw [evalCovTensor0_succ_succ]
        have hl : Function.update (fun j : Fin (n + 2) ↦ V j x) i.castSucc
            (cov (V i.castSucc) x X) (Fin.last (n + 1)) = Wlast x := by
          simp [Wlast, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
        have hi : Fin.init (Function.update (fun j : Fin (n + 2) ↦ V j x) i.castSucc
            (cov (V i.castSucc) x X)) =
            Function.update (fun j : Fin (n + 1) ↦ V j.castSucc x) i (cov (V i.castSucc) x X) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [Fin.init]
          · simp [Fin.init, Function.update_of_ne hj,
              Function.update_of_ne (Fin.castSucc_inj.not.mpr hj)]
        rw [hl, hi]
      have hlast : evalCovTensor0 (covTensor0SuccSuccCLM (T x) (cov Wlast x X))
          (fun j : Fin (n + 1) ↦ V j.castSucc x) =
          evalCovTensor0 (T x)
            (Function.update (fun j : Fin (n + 2) ↦ V j x) (Fin.last (n + 1))
              (cov (V (Fin.last (n + 1))) x X)) := by
        rw [evalCovTensor0_succ_succ]
        have hl : Function.update (fun j : Fin (n + 2) ↦ V j x) (Fin.last (n + 1))
            (cov (V (Fin.last (n + 1))) x X) (Fin.last (n + 1)) = cov Wlast x X := by
          simp [Wlast]
        have hi : Fin.init (Function.update (fun j : Fin (n + 2) ↦ V j x) (Fin.last (n + 1))
            (cov (V (Fin.last (n + 1))) x X)) = fun j : Fin (n + 1) ↦ V j.castSucc x := by
          ext j
          simp [Fin.init]
        rw [hl, hi]
      simp_rw [hcast]
      rw [hlast]
      symm
      rw [Fin.sum_univ_castSucc]
      ring

/-- Leibniz evaluation formula for the Levi-Civita covariant derivative `covTensor0 g k`. -/
theorem evalCovTensor0_covTensor0_apply [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T)
    {V : Fin k → Π y : M, TangentSpace I y} (hV : ∀ i, CMDiff ∞ (T% (V i)))
    (x : M) (X : TangentSpace I x) :
    evalCovTensor0 (covTensor0 g k T x X) (fun i ↦ V i x) =
      mvfderiv I (fun y ↦ evalCovTensor0 (T y) (fun i ↦ V i y)) x X -
        ∑ i : Fin k, evalCovTensor0 (T x)
          (Function.update (fun j ↦ V j x) i (g.leviCivitaConnection (V i) x X)) :=
  evalCovTensor0_covTensor0OfConnection_apply g.leviCivitaConnection hT hV x X

/-- Smoothness of `covDerivFieldOfConnection cov T` when `T` and `cov` are smooth. -/
theorem IsSmoothTensorField0.covDerivFieldOfConnection [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {k : ℕ} {T : TensorField0 I M k}
    (hT : IsSmoothTensorField0 T) :
    IsSmoothTensorField0
      (Papers.arxiv_1504_02535.covDerivFieldOfConnection cov T) := by
  rw [isSmoothTensorField0_def] at hT
  rw [isSmoothTensorField0_iff_eval]
  intro V hV
  have happ : IsSmoothTensorField0
      (fun x ↦ covTensor0OfConnection cov k T x (V (Fin.last k) x)) :=
    CovariantDerivative.contMDiff_apply (covTensor0OfConnection cov k)
      (hV (Fin.last k)) hT
  have heval := (isSmoothTensorField0_iff_eval _).mp happ
    (fun i ↦ V i.castSucc) (fun i ↦ hV i.castSucc)
  have hfn :
      (fun x ↦ evalCovTensor0
        (Papers.arxiv_1504_02535.covDerivFieldOfConnection cov T x) (fun i ↦ V i x)) =
      (fun x ↦ evalCovTensor0 (covTensor0OfConnection cov k T x (V (Fin.last k) x))
        (fun i ↦ V i.castSucc x)) := by
    ext x
    rw [evalCovTensor0_covDerivFieldOfConnection]
    rfl
  rw [hfn]
  exact heval

/-- Smoothness of `covDerivField g T` when `T` is smooth. -/
theorem IsSmoothTensorField0.covDerivField [FiniteDimensional ℝ E] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    {T : TensorField0 I M k} (hT : IsSmoothTensorField0 T) :
    IsSmoothTensorField0 (Papers.arxiv_1504_02535.covDerivField g T) :=
  hT.covDerivFieldOfConnection g.leviCivitaConnection

private theorem curvatureTensor_trivial_apply_zero [FiniteDimensional ℝ E] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (x : M) (u v : TangentSpace I x) (w : Bundle.Trivial M F x) :
    (CovariantDerivative.trivial (I := I) (M := M) F).curvatureTensor x u v w = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let σ : Π y : M, Bundle.Trivial M F y := fun _ ↦ w
  have hσ : CMDiff ∞ (T% σ) := fun y ↦ by
    simpa only [Bundle.contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using contMDiffAt_const (c := (w : F))
  have hconst (c : F) (y : M) :
      CovariantDerivative.trivial (I := I) (M := M) F (fun _ : M ↦ (c : Bundle.Trivial M F _)) y =
        0 := by
    change CovariantDerivative.trivial (I := I) F (fun _ : M ↦ c) y = 0
    rw [CovariantDerivative.trivial_apply, mvfderiv_const]
  change (CovariantDerivative.trivial (I := I) (M := M) F).curvatureTensor x (X x) (Y x) (σ x) = 0
  rw [curvatureTensor_apply _ x hX hY hσ, curvatureOperator_apply]
  simp only [σ, hconst, zero_apply, sub_zero]
  change (CovariantDerivative.trivial (I := I) F (fun _ : M ↦ (0 : F)) x) (X x) -
    (CovariantDerivative.trivial (I := I) F (fun _ : M ↦ (0 : F)) x) (Y x) = 0
  rw [hconst 0 x, zero_apply, zero_apply, sub_self]

/-- Curvature tensor of the induced `(0, k)`-tensor connection acts as the derivation
`((R(X, Y)) · T)(v_0, ..., v_{k-1}) = - ∑_i T(v_0, ..., R(X, Y) v_i, ..., v_{k-1})`. -/
theorem evalCovTensor0_curvatureTensor_apply [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {k : ℕ} (x : M)
    (X Y : TangentSpace I x) (T : CovTensor0 I M k x) (v : Fin k → TangentSpace I x) :
    evalCovTensor0 ((covTensor0OfConnection cov k).curvatureTensor x X Y T) v =
      - ∑ i : Fin k, evalCovTensor0 T
          (Function.update v i (cov.curvatureTensor x X Y (v i))) := by
  induction k with
  | zero =>
    let F0 := WithLp 2 ((Fin 0 → E) × ℝ)
    have hzero := curvatureTensor_trivial_apply_zero (I := I) (M := M) (F := F0) x X Y T
    change evalCovTensor0 (k := 0)
      ((CovariantDerivative.trivial (I := I) (M := M) F0).curvatureTensor x X Y T) v = _
    rw [hzero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
    rfl
  | succ m ih =>
    cases m with
    | zero =>
      let covR := CovariantDerivative.trivial (I := I) (M := M) ℝ
      have hhom := CovariantDerivative.curvatureTensor_hom_apply
        (covV := cov) (covW := covR) x X Y (covTensor0OneCLM T) (v 0)
      have htriv := curvatureTensor_trivial_apply_zero (I := I) (M := M) (F := ℝ)
        x X Y (covTensor0OneCLM T (v 0))
      rw [evalCovTensor0_one]
      change (cov.hom covR).curvatureTensor x X Y (covTensor0OneCLM T) (v 0) = _
      rw [hhom, htriv, zero_sub, Fin.sum_univ_one]
      have hupd : Function.update v 0 (cov.curvatureTensor x X Y (v 0)) =
          ![cov.curvatureTensor x X Y (v 0)] := by
        ext i; fin_cases i; simp
      rw [hupd, evalCovTensor0_one]
      rfl
    | succ n =>
      have hhom := CovariantDerivative.curvatureTensor_hom_apply
        (covV := cov) (covW := covTensor0OfConnection cov (n + 1))
        x X Y (covTensor0SuccSuccCLM T) (v (Fin.last (n + 1)))
      rw [evalCovTensor0_succ_succ]
      change evalCovTensor0
        ((cov.hom (covTensor0OfConnection cov (n + 1))).curvatureTensor x X Y
          (covTensor0SuccSuccCLM T) (v (Fin.last (n + 1)))) (Fin.init v) = _
      rw [hhom, evalCovTensor0_sub, ih]
      have hcast : ∀ i : Fin (n + 1),
          evalCovTensor0 (covTensor0SuccSuccCLM T (v (Fin.last (n + 1))))
            (Function.update (Fin.init v) i (cov.curvatureTensor x X Y (Fin.init v i))) =
          evalCovTensor0 T
            (Function.update v i.castSucc (cov.curvatureTensor x X Y (v i.castSucc))) := by
        intro i
        rw [evalCovTensor0_succ_succ]
        have hl : Function.update v i.castSucc (cov.curvatureTensor x X Y (v i.castSucc))
            (Fin.last (n + 1)) = v (Fin.last (n + 1)) := by
          simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
        have hi : Fin.init (Function.update v i.castSucc
            (cov.curvatureTensor x X Y (v i.castSucc))) =
            Function.update (Fin.init v) i (cov.curvatureTensor x X Y (Fin.init v i)) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [Fin.init]
          · simp [Fin.init, Function.update_of_ne hj,
              Function.update_of_ne (Fin.castSucc_inj.not.mpr hj)]
        rw [hl, hi]
      have hlast : evalCovTensor0
          (covTensor0SuccSuccCLM T (cov.curvatureTensor x X Y (v (Fin.last (n + 1)))))
          (Fin.init v) =
          evalCovTensor0 T (Function.update v (Fin.last (n + 1))
            (cov.curvatureTensor x X Y (v (Fin.last (n + 1))))) := by
        rw [evalCovTensor0_succ_succ]
        have hl : Function.update v (Fin.last (n + 1))
            (cov.curvatureTensor x X Y (v (Fin.last (n + 1)))) (Fin.last (n + 1)) =
            cov.curvatureTensor x X Y (v (Fin.last (n + 1))) := by
          simp
        have hi : Fin.init (Function.update v (Fin.last (n + 1))
            (cov.curvatureTensor x X Y (v (Fin.last (n + 1))))) = Fin.init v := by
          ext j
          simp [Fin.init]
        rw [hl, hi]
      simp_rw [hcast]
      rw [hlast]
      symm
      rw [Fin.sum_univ_castSucc]
      ring

end EvalAndCov

end

end Papers.arxiv_1504_02535
