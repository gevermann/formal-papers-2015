module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Q. An, D. V. Cuong, N. T. M. Duyen,
   D. T. Hieu, T. L. Nam, "On entire $f$-maximal graphs in the Lorentzian product $\Bbb
   G^n\times\Bbb R_1$", arXiv:1512.05129, https://arxiv.org/abs/1512.05129. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Papers.arxiv_1512_05129.LorentzMinkowski
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spacelike Graphs, $f$-Maximal Hypersurfaces, and the Non-Planar Graph $\Sigma_0$

Formalizes differential geometry of spacelike graphs in Lorentz–Minkowski space, weighted
$f$-volume and $f$-mean curvature in manifolds with density, the Lorentzian product
$\mathbb{G}^n \times \mathbb{R}_1$, and the non-planar entire $f$-maximal graph $\Sigma_0$.

## Main declarations

- Spacelike graphs, shape operator, and mean curvature: `IsInducedMetricRiemannianOn`,
  `IsSpacelikeGraphOn`, `IsSpacelikeGraph`, `isInducedMetricRiemannianOn_iff_isSpacelikeGraphOn`,
  `lorentzGraphMetricMatrix`, `det_lorentzGraphMetricMatrix`, `invLorentzGraphMetricMatrix`,
  `lorentzGraphFactor`, `lorentzGraphFlux`, `graphTimelikeNormal`, `graphHyperbolicAngle`,
  `euclideanDiv`, `lorentzGraphMeanCurvature`, `IsMaximalGraphOn`, `IsMaximalGraph`,
  `lorentzGraphShapeOp`, `lorentzInner_fderiv_shapeOp_eq_neg_hessian`,
  `fderiv_graphTimelikeNormal_eq_neg_shapeOp`, `trace_lorentzGraphShapeOp`,
  `paraboloid_trace_shapeOp_sign_witness`.
- Weighted $f$-maximal graphs and $\mathbb{G}^n \times \mathbb{R}_1$: `lorentzGrad`,
  `fVolumeGraphOn`, `fVolumeGraph`, `fMeanCurvature`, `IsFMaximalGraphOn`, `IsFMaximalGraph`,
  `gaussLogConst`, `gaussSpacePotential`, `gaussProductPotential`,
  `euclideanDiv_weightedLorentzGraphFlux_eq_zero`.
- Non-planar entire $f$-maximal graph $\Sigma_0$: `sigmaZeroFun`, `contDiff_sigmaZeroFun`,
  `isSpacelikeGraph_sigmaZeroFun`, `isFMaximalGraph_sigmaZeroFun`,
  `not_isAffineGraphFun_sigmaZeroFun`, `tendsto_norm_grad_sigmaZeroFun_firstAxis`.

## Source correspondence

- `BP_in_Lorentzian__product_revise2.tex`:
  - Section 1, p. 2 (line 75): $|\nabla u| \to 1$ along axis
    (`tendsto_norm_grad_sigmaZeroFun_firstAxis`).
  - Section 2, pp. 3–5 (lines 96–155) and Section 3 (lines 200, 250): spacelike graphs,
    Gauss–Weingarten and mean-curvature equations, $f$-maximal graphs in
    $\mathbb{G}^n \times \mathbb{R}_1$, and the non-planar entire $f$-maximal graph $\Sigma_0$.

## Formalization notes

- Section 2, p. 3 (line 106) writes $H = -\frac{1}{n}\mathrm{trace}(A)$ alongside
  $A(X) = -\overline{D}_X N$ (line 103) and $nH = -\mathrm{div}\,N$ (lines 108, 113). Under
  $A(X) = -\overline{D}_X N$, $H = -\frac{1}{n}\mathrm{div}_{\mathbb{R}^n}(\nabla u /
  \sqrt{1 - |\nabla u|^2})$ equals $+\frac{1}{n}\mathrm{trace}(A)$
  (`lorentzGraphMeanCurvature_eq_inv_mul_trace_shapeOp`, `paraboloid_trace_shapeOp_sign_witness`).
- Section 3, Remark 3 (line 200) writes $\langle N, \mathbf{e}_{n+1}\rangle =
  (1 - |\nabla u|^2)^{-1/2}$; since $\langle \mathbf{e}_{n+1}, \mathbf{e}_{n+1}\rangle = -1$,
  $\langle N, \mathbf{e}_{n+1}\rangle = -(1 - |\nabla u|^2)^{-1/2}$ while $\cosh\theta =
  (1 - |\nabla u|^2)^{-1/2}$ (`lorentzInner_graphTimelikeNormal_timelikeUnit`,
  `lorentzInner_graphTimelikeNormal_timelikeUnit_ne_inv`, `cosh_graphHyperbolicAngle`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ContDiff Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_1512_05129

/-! ### Spacelike graphs, timelike normal, shape operator, and mean curvature -/

section SpacelikeGraphs
variable {n : ℕ}

section GraphImmersionBridge
variable (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
/-- `mkSpacetime x (u x)` coincides with `TauCeti.graphImmersion u x`. -/
theorem mkSpacetime_eq_graphImmersion : mkSpacetime x (u x) = TauCeti.graphImmersion u x := by
  rw [mkSpacetime_def, TauCeti.graphImmersion_def]
/-- Spatial projection of `TauCeti.graphImmersion u x` recovers `x`. -/
@[simp, grind =] theorem spatialProj_graphImmersion :
    spatialProj (TauCeti.graphImmersion u x) = x := by
  rw [← mkSpacetime_eq_graphImmersion, spatialProj_mkSpacetime]
/-- Time coordinate of `TauCeti.graphImmersion u x` recovers `u x`. -/
theorem timeCoord_graphImmersion :
    timeCoord (TauCeti.graphImmersion u x) = u x := by
  rw [← mkSpacetime_eq_graphImmersion, timeCoord_mkSpacetime]
end GraphImmersionBridge

/-- The induced metric of the graph of $u$ over $U \subseteq \mathbb{R}^n$ is Riemannian when every
nonzero tangent pushforward $DX_u(x) v$ is spacelike in $\mathbb{R}^{n+1}_1$. -/
def IsInducedMetricRiemannianOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
    IsSpacelikeVec (fderiv ℝ (TauCeti.graphImmersion u) x v)
/-- Unfolding identity for `IsInducedMetricRiemannianOn`. -/
theorem isInducedMetricRiemannianOn_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : IsInducedMetricRiemannianOn U u =
      (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        IsSpacelikeVec (fderiv ℝ (TauCeti.graphImmersion u) x v)) := by rfl
/-- Equivalence unfolding `IsInducedMetricRiemannianOn`. -/
@[simp, grind =] theorem isInducedMetricRiemannianOn_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : IsInducedMetricRiemannianOn U u ↔
      ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        IsSpacelikeVec (fderiv ℝ (TauCeti.graphImmersion u) x v) := by rfl

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ defines a spacelike graph over $U$ if
$\|\nabla u(x)\| < 1$ for all $x \in U$. -/
def IsSpacelikeGraphOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop := ∀ x ∈ U, ‖∇ u x‖ < 1
/-- Unfolding identity for `IsSpacelikeGraphOn`. -/
theorem isSpacelikeGraphOn_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : IsSpacelikeGraphOn U u = (∀ x ∈ U, ‖∇ u x‖ < 1) := by rfl
/-- Equivalence unfolding `IsSpacelikeGraphOn`. -/
@[simp, grind =] theorem isSpacelikeGraphOn_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : IsSpacelikeGraphOn U u ↔ ∀ x ∈ U, ‖∇ u x‖ < 1 := by rfl

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ defines an entire spacelike graph if
$\|\nabla u(x)\| < 1$ for every $x \in \mathbb{R}^n$. -/
def IsSpacelikeGraph (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop := ∀ x, ‖∇ u x‖ < 1
/-- Unfolding identity for `IsSpacelikeGraph`. -/
theorem isSpacelikeGraph_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSpacelikeGraph u = (∀ x, ‖∇ u x‖ < 1) := by rfl
/-- Equivalence unfolding `IsSpacelikeGraph`. -/
@[simp, grind =] theorem isSpacelikeGraph_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSpacelikeGraph u ↔ ∀ x, ‖∇ u x‖ < 1 := by rfl
/-- `IsSpacelikeGraph u` is equivalent to `IsSpacelikeGraphOn Set.univ u`. -/
theorem isSpacelikeGraph_iff_on_univ {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSpacelikeGraph u ↔ IsSpacelikeGraphOn univ u := by simp

/-- Fréchet derivative of `TauCeti.graphImmersion u` expressed via `mkSpacetime`. -/
theorem fderiv_graphImmersion_eq_mkSpacetime {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (TauCeti.graphImmersion u) x v = mkSpacetime v (fderiv ℝ u x v) := by
  rw [mkSpacetime_def]; exact TauCeti.fderiv_graphImmersion hu v
/-- Induced Lorentzian metric identity on tangent pushforwards of `TauCeti.graphImmersion u`. -/
theorem lorentzInner_fderiv_graphImmersion {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x)
    (v w : EuclideanSpace ℝ (Fin n)) :
    lorentzInner (fderiv ℝ (TauCeti.graphImmersion u) x v)
        (fderiv ℝ (TauCeti.graphImmersion u) x w) =
      ⟪v, w⟫_ℝ - fderiv ℝ u x v * fderiv ℝ u x w := by
  rw [fderiv_graphImmersion_eq_mkSpacetime hu v, fderiv_graphImmersion_eq_mkSpacetime hu w,
    lorentzInner_mkSpacetime]

/-- **Equivalence of Riemannian induced metric and $\|\nabla u\| < 1$** across all dimensions
$n \in \mathbb{N}$ when $u$ is differentiable on $U$. -/
theorem isInducedMetricRiemannianOn_iff_isSpacelikeGraphOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ x ∈ U, DifferentiableAt ℝ u x) :
    IsInducedMetricRiemannianOn U u ↔ IsSpacelikeGraphOn U u := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx v hv ↦ ?_⟩
  · by_cases hg : ∇ u x = 0
    · simp [hg]
    · have hsp := h x hx (∇ u x) hg
      rw [isSpacelikeVec_iff, lorentzInner_fderiv_graphImmersion (hu x hx),
        ← inner_gradient_left, real_inner_self_eq_norm_sq] at hsp
      have hgn : 0 < ‖∇ u x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
      have hlt : ‖∇ u x‖ ^ 2 < 1 := by nlinarith
      nlinarith [norm_nonneg (∇ u x)]
  · rw [isSpacelikeVec_iff, lorentzInner_fderiv_graphImmersion (hu x hx),
      ← inner_gradient_left, real_inner_self_eq_norm_sq]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hcs : |⟪∇ u x, v⟫_ℝ| < ‖v‖ := lt_of_le_of_lt (abs_real_inner_le_norm _ _)
      (by simpa using mul_lt_mul_of_pos_right (h x hx) hvpos)
    have hsq : ⟪∇ u x, v⟫_ℝ ^ 2 < ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hcs (abs_nonneg _) two_ne_zero
    linarith

section MetricMatrix
variable (p : EuclideanSpace ℝ (Fin n))

/-- Induced Lorentzian graphical metric matrix $g_{ij}(p) = \delta_{ij} - p_i p_j$. -/
def lorentzGraphMetricMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - p i * p j
/-- Unfolding identity for `lorentzGraphMetricMatrix`. -/
theorem lorentzGraphMetricMatrix_def :
    lorentzGraphMetricMatrix p = Matrix.of fun i j ↦ (if i = j then 1 else 0) - p i * p j := by rfl
/-- Entrywise evaluation of `lorentzGraphMetricMatrix`. -/
@[simp, grind =] theorem lorentzGraphMetricMatrix_apply (i j : Fin n) :
    lorentzGraphMetricMatrix p i j = (if i = j then 1 else 0) - p i * p j := by rfl
/-- Symmetry of `lorentzGraphMetricMatrix`. -/
theorem lorentzGraphMetricMatrix_isSymm : (lorentzGraphMetricMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, lorentzGraphMetricMatrix_apply, eq_comm]; ring
/-- **Determinant of the induced Lorentzian graphical metric**:
$\det(I_n - p p^T) = 1 - \|p\|^2$. -/
theorem det_lorentzGraphMetricMatrix : (lorentzGraphMetricMatrix p).det = 1 - ‖p‖ ^ 2 := by
  have hmat : lorentzGraphMetricMatrix p =
      1 + Matrix.replicateCol Unit (fun i ↦ -p i) * Matrix.replicateRow Unit (fun i ↦ p i) := by
    ext i j; simp [Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, sub_eq_add_neg]
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct,
    EuclideanSpace.real_norm_sq_eq]
  simp [sq, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Sherman–Morrison inverse $g^{ij}(p) = \delta_{ij} + (1 - \|p\|^2)^{-1} p_i p_j$. -/
noncomputable def invLorentzGraphMetricMatrix : Matrix (Fin n) (Fin n) ℝ :=
  1 + (1 - ‖p‖ ^ 2)⁻¹ • Matrix.of (fun i j ↦ p i * p j)
/-- Unfolding identity for `invLorentzGraphMetricMatrix`. -/
theorem invLorentzGraphMetricMatrix_def : invLorentzGraphMetricMatrix p =
    1 + (1 - ‖p‖ ^ 2)⁻¹ • Matrix.of (fun i j ↦ p i * p j) := by rfl
/-- Entrywise evaluation of `invLorentzGraphMetricMatrix`. -/
@[simp, grind =] theorem invLorentzGraphMetricMatrix_apply (i j : Fin n) :
    invLorentzGraphMetricMatrix p i j =
      (if i = j then 1 else 0) + (1 - ‖p‖ ^ 2)⁻¹ * (p i * p j) := by
  simp [invLorentzGraphMetricMatrix, Matrix.one_apply]
/-- Symmetry of `invLorentzGraphMetricMatrix`. -/
theorem invLorentzGraphMetricMatrix_isSymm : (invLorentzGraphMetricMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, invLorentzGraphMetricMatrix_apply, eq_comm]; ring
end MetricMatrix

/-- Right inverse identity `lorentzGraphMetricMatrix p * invLorentzGraphMetricMatrix p = 1` for
$\|p\| < 1$. -/
theorem lorentzGraphMetricMatrix_mul_invLorentzGraphMetricMatrix {p : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ < 1) : lorentzGraphMetricMatrix p * invLorentzGraphMetricMatrix p = 1 := by
  have hsq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  have hne : 1 - ‖p‖ ^ 2 ≠ 0 := by linarith
  ext i k
  simp only [Matrix.mul_apply, Matrix.one_apply, lorentzGraphMetricMatrix_apply,
    invLorentzGraphMetricMatrix_apply]
  have hcalc : (∑ j : Fin n, ((if i = j then 1 else 0) - p i * p j) *
        ((if j = k then 1 else 0) + (1 - ‖p‖ ^ 2)⁻¹ * (p j * p k))) =
      (∑ j : Fin n,
        if i = j then (if j = k then 1 else 0) + (1 - ‖p‖ ^ 2)⁻¹ * (p j * p k) else 0) -
        ((∑ j : Fin n, if j = k then p i * p j else 0) +
          (1 - ‖p‖ ^ 2)⁻¹ * (p i * p k) * ∑ j : Fin n, p j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hcalc, ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hne]; ring

/-- Left inverse identity `invLorentzGraphMetricMatrix p * lorentzGraphMetricMatrix p = 1` for
$\|p\| < 1$. -/
theorem invLorentzGraphMetricMatrix_mul_lorentzGraphMetricMatrix {p : EuclideanSpace ℝ (Fin n)}
    (hp : ‖p‖ < 1) : invLorentzGraphMetricMatrix p * lorentzGraphMetricMatrix p = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one,
    (lorentzGraphMetricMatrix_isSymm p).eq, (invLorentzGraphMetricMatrix_isSymm p).eq,
    lorentzGraphMetricMatrix_mul_invLorentzGraphMetricMatrix hp]

/-! ### Future-directed unit timelike normal and hyperbolic angle function -/

section NormalDefs
variable (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Lorentzian graphical volume density factor $\sqrt{1 - \|\nabla u(x)\|^2}$. -/
noncomputable def lorentzGraphFactor : ℝ := √(1 - ‖∇ u x‖ ^ 2)
/-- Unfolding identity for `lorentzGraphFactor` as a function on $\mathbb{R}^n$. -/
theorem lorentzGraphFactor_def : lorentzGraphFactor u = fun x ↦ √(1 - ‖∇ u x‖ ^ 2) := by rfl
/-- Pointwise evaluation formula for `lorentzGraphFactor`. -/
@[simp, grind =] theorem lorentzGraphFactor_apply :
    lorentzGraphFactor u x = √(1 - ‖∇ u x‖ ^ 2) := by rfl
/-- Nonnegativity of `lorentzGraphFactor u x`. -/
theorem lorentzGraphFactor_nonneg : 0 ≤ lorentzGraphFactor u x := Real.sqrt_nonneg _
/-- Upper bound `lorentzGraphFactor u x ≤ 1`. -/
theorem lorentzGraphFactor_le_one : lorentzGraphFactor u x ≤ 1 := by
  rw [lorentzGraphFactor_apply]; exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))

/-- Lorentzian graphical flux vector field $\frac{\nabla u(x)}{\sqrt{1 - \|\nabla u(x)\|^2}}$. -/
noncomputable def lorentzGraphFlux : EuclideanSpace ℝ (Fin n) := (lorentzGraphFactor u x)⁻¹ • ∇ u x
/-- Unfolding identity for `lorentzGraphFlux` at `x`. -/
theorem lorentzGraphFlux_def : lorentzGraphFlux u x = (lorentzGraphFactor u x)⁻¹ • ∇ u x := by rfl
/-- Coordinate evaluation of `lorentzGraphFlux`. -/
@[simp, grind =] theorem lorentzGraphFlux_apply (i : Fin n) :
    lorentzGraphFlux u x i = (lorentzGraphFactor u x)⁻¹ * (∇ u x) i := by simp [lorentzGraphFlux]

/-- Future-directed unit timelike normal vector field
$N(x) = \frac{1}{\sqrt{1 - \|\nabla u(x)\|^2}}(\nabla u(x) + \mathbf{e}_{n+1})$. -/
noncomputable def graphTimelikeNormal : EuclideanSpace ℝ (Fin (n + 1)) :=
  (lorentzGraphFactor u x)⁻¹ • mkSpacetime (∇ u x) 1
/-- Unfolding identity for `graphTimelikeNormal`. -/
theorem graphTimelikeNormal_def :
    graphTimelikeNormal u x = (lorentzGraphFactor u x)⁻¹ • mkSpacetime (∇ u x) 1 := by rfl
/-- Spatial coordinate `i.castSucc` of `graphTimelikeNormal u x`. -/
@[simp, grind =] theorem graphTimelikeNormal_castSucc (i : Fin n) :
    graphTimelikeNormal u x i.castSucc = (lorentzGraphFactor u x)⁻¹ * (∇ u x) i := by
  simp [graphTimelikeNormal]
/-- Time coordinate `Fin.last n` of `graphTimelikeNormal u x`. -/
@[simp, grind =] theorem graphTimelikeNormal_last :
    graphTimelikeNormal u x (Fin.last n) = (lorentzGraphFactor u x)⁻¹ := by
  simp [graphTimelikeNormal]
/-- Spatial projection of `graphTimelikeNormal u x` equals `lorentzGraphFlux u x`. -/
@[simp, grind =] theorem spatialProj_graphTimelikeNormal :
    spatialProj (graphTimelikeNormal u x) = lorentzGraphFlux u x := by ext i; simp
/-- Time coordinate of `graphTimelikeNormal u x` equals `(lorentzGraphFactor u x)⁻¹`. -/
theorem timeCoord_graphTimelikeNormal :
    timeCoord (graphTimelikeNormal u x) = (lorentzGraphFactor u x)⁻¹ := by simp
/-- Representation of `graphTimelikeNormal u x` via `mkSpacetime`. -/
theorem graphTimelikeNormal_eq_mkSpacetime :
    graphTimelikeNormal u x = mkSpacetime (lorentzGraphFlux u x) (lorentzGraphFactor u x)⁻¹ := by
  rw [← mkSpacetime_spatialProj_timeCoord (graphTimelikeNormal u x),
    spatialProj_graphTimelikeNormal, timeCoord_graphTimelikeNormal]
/-- Pairing of `graphTimelikeNormal u x` with $\mathbf{e}_{n+1}$ equals
$-(1 - \|\nabla u(x)\|^2)^{-1/2}$. -/
theorem lorentzInner_graphTimelikeNormal_timelikeUnit :
    lorentzInner (graphTimelikeNormal u x) timelikeUnit = -(lorentzGraphFactor u x)⁻¹ := by simp

/-- Hyperbolic angle function $\theta(x)$ between $N(x)$ and $\mathbf{e}_{n+1}$. -/
noncomputable def graphHyperbolicAngle : ℝ := hyperbolicAngle (graphTimelikeNormal u x) timelikeUnit
/-- Unfolding identity for `graphHyperbolicAngle` as a function on $\mathbb{R}^n$. -/
theorem graphHyperbolicAngle_def :
    graphHyperbolicAngle u = fun x ↦ hyperbolicAngle (graphTimelikeNormal u x) timelikeUnit := by
  rfl
/-- Pointwise evaluation of `graphHyperbolicAngle`. -/
@[simp, grind =] theorem graphHyperbolicAngle_apply :
    graphHyperbolicAngle u x = hyperbolicAngle (graphTimelikeNormal u x) timelikeUnit := by rfl
end NormalDefs

section NormalProps
variable {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Strict positivity of `lorentzGraphFactor u x` when $\|\nabla u(x)\| < 1$. -/
theorem lorentzGraphFactor_pos (hx : ‖∇ u x‖ < 1) : 0 < lorentzGraphFactor u x := by
  rw [lorentzGraphFactor_apply]; refine Real.sqrt_pos.mpr ?_
  have : ‖∇ u x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ u x)]
  linarith
/-- Nonvanishing of `lorentzGraphFactor u x` when $\|\nabla u(x)\| < 1$. -/
theorem lorentzGraphFactor_ne_zero (hx : ‖∇ u x‖ < 1) : lorentzGraphFactor u x ≠ 0 :=
  (lorentzGraphFactor_pos hx).ne'
/-- Squaring `lorentzGraphFactor u x` gives $1 - \|\nabla u(x)\|^2$ when $\|\nabla u(x)\| < 1$. -/
theorem sq_lorentzGraphFactor (hx : ‖∇ u x‖ < 1) :
    lorentzGraphFactor u x ^ 2 = 1 - ‖∇ u x‖ ^ 2 := by
  rw [lorentzGraphFactor_apply, Real.sq_sqrt]
  have : ‖∇ u x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ u x)]
  linarith

private theorem contDiffAt_gradient_of_contDiffAt_two (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (∇ u) x := by
  have heq : ∇ u = fun y ↦ ∑ i : Fin n,
      (fderiv ℝ u y (EuclideanSpace.single i 1)) • EuclideanSpace.single i (1 : ℝ) := by
    ext y i; simp [TauCeti.gradient_euclidean_apply, Pi.single_apply]
  rw [heq]; have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  refine ContDiffAt.sum fun i _ ↦ ?_
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  exact (ev.contDiff.contDiffAt.comp x hfd).smul contDiffAt_const

private theorem contDiffAt_lorentzGraphFactor (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1) :
    ContDiffAt ℝ 1 (lorentzGraphFactor u) x := by
  have hgrad := contDiffAt_gradient_of_contDiffAt_two hu
  have hns : (fun y ↦ 1 - ‖∇ u y‖ ^ 2) = fun y ↦ 1 - ∑ i : Fin n, ((∇ u y) i) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]
  have hsub : ContDiffAt ℝ 1 (fun y ↦ 1 - ‖∇ u y‖ ^ 2) x := by
    rw [hns]; refine contDiffAt_const.sub (ContDiffAt.sum fun i _ ↦ ?_)
    let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (pr.contDiff.contDiffAt.comp x hgrad).pow 2
  have hpos : 1 - ‖∇ u x‖ ^ 2 ≠ 0 := by
    have : ‖∇ u x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ u x)]
    linarith
  rw [lorentzGraphFactor_def]; exact hsub.sqrt hpos

/-- Pointwise $C^1$ regularity of `lorentzGraphFlux u` when $u$ is $C^2$ at $x$ and
$\|\nabla u(x)\| < 1$. -/
theorem contDiffAt_lorentzGraphFlux (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1) :
    ContDiffAt ℝ 1 (lorentzGraphFlux u) x :=
  ((contDiffAt_lorentzGraphFactor hu hx).inv (lorentzGraphFactor_ne_zero hx)).smul
    (contDiffAt_gradient_of_contDiffAt_two hu)
/-- Global $C^1$ regularity of `lorentzGraphFlux u` for a $C^2$ entire spacelike graph. -/
theorem contDiff_lorentzGraphFlux (hu : ContDiff ℝ 2 u) (hsp : IsSpacelikeGraph u) :
    ContDiff ℝ 1 (lorentzGraphFlux u) :=
  contDiff_iff_contDiffAt.mpr fun y ↦ contDiffAt_lorentzGraphFlux hu.contDiffAt (hsp y)
/-- Pointwise $C^1$ regularity of `graphTimelikeNormal u` when $u$ is $C^2$ at $x$ and
$\|\nabla u(x)\| < 1$. -/
theorem contDiffAt_graphTimelikeNormal (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1) :
    ContDiffAt ℝ 1 (graphTimelikeNormal u) x := by
  rw [funext (graphTimelikeNormal_eq_mkSpacetime u)]
  exact contDiffAt_mkSpacetime (contDiffAt_lorentzGraphFlux hu hx)
    ((contDiffAt_lorentzGraphFactor hu hx).inv (lorentzGraphFactor_ne_zero hx))

/-- Self-pairing $\langle N(x), N(x)\rangle = -1$ when $\|\nabla u(x)\| < 1$. -/
theorem lorentzInner_graphTimelikeNormal_self (hx : ‖∇ u x‖ < 1) :
    lorentzInner (graphTimelikeNormal u x) (graphTimelikeNormal u x) = -1 := by
  have hne : lorentzGraphFactor u x ≠ 0 := lorentzGraphFactor_ne_zero hx
  have hsq : 1 - ‖∇ u x‖ ^ 2 = lorentzGraphFactor u x ^ 2 := (sq_lorentzGraphFactor hx).symm
  rw [graphTimelikeNormal_def, lorentzInner_smul_left, lorentzInner_smul_right,
    lorentzInner_mkSpacetime, real_inner_self_eq_norm_sq, mul_one]
  have hsub : ‖∇ u x‖ ^ 2 - 1 = -(lorentzGraphFactor u x ^ 2) := by linarith
  rw [hsub]; field_simp [hne]
/-- `graphTimelikeNormal u x` is future-directed timelike whenever $\|\nabla u(x)\| < 1$. -/
theorem isFutureDirectedTimelike_graphTimelikeNormal (hx : ‖∇ u x‖ < 1) :
    IsFutureDirectedTimelike (graphTimelikeNormal u x) := by
  rw [isFutureDirectedTimelike_iff, isTimelikeVec_iff, lorentzInner_graphTimelikeNormal_self hx,
    timeCoord_graphTimelikeNormal]
  exact ⟨by norm_num, inv_pos.mpr (lorentzGraphFactor_pos hx)⟩
/-- `graphTimelikeNormal u x` has unit Lorentzian norm whenever $\|\nabla u(x)\| < 1$. -/
theorem lorentzNorm_graphTimelikeNormal (hx : ‖∇ u x‖ < 1) :
    lorentzNorm (graphTimelikeNormal u x) = 1 := by
  rw [lorentzNorm_def, lorentzInner_graphTimelikeNormal_self hx]; simp
/-- Lorentzian orthogonality $\langle N(x), DX_u(x) v\rangle = 0$ for every tangent vector $v$. -/
theorem lorentzInner_graphTimelikeNormal_fderiv_graphImmersion (hu : DifferentiableAt ℝ u x)
    (v : EuclideanSpace ℝ (Fin n)) :
    lorentzInner (graphTimelikeNormal u x) (fderiv ℝ (TauCeti.graphImmersion u) x v) = 0 := by
  rw [graphTimelikeNormal_eq_mkSpacetime, fderiv_graphImmersion_eq_mkSpacetime hu,
    lorentzInner_mkSpacetime, lorentzGraphFlux_def, real_inner_smul_left, inner_gradient_left]
  ring
/-- Nonnegativity of `graphHyperbolicAngle u x` when $\|\nabla u(x)\| < 1$. -/
theorem graphHyperbolicAngle_nonneg (hx : ‖∇ u x‖ < 1) : 0 ≤ graphHyperbolicAngle u x :=
  hyperbolicAngle_nonneg
    ((isFutureDirectedTimelike_def _).mp (isFutureDirectedTimelike_graphTimelikeNormal hx))
/-- Identity $\cosh(\theta(x)) = (1 - \|\nabla u(x)\|^2)^{-1/2}$ when $\|\nabla u(x)\| < 1$. -/
theorem cosh_graphHyperbolicAngle (hx : ‖∇ u x‖ < 1) :
    Real.cosh (graphHyperbolicAngle u x) = (lorentzGraphFactor u x)⁻¹ := by
  rw [graphHyperbolicAngle_apply,
    cosh_hyperbolicAngle
      ((isFutureDirectedTimelike_def _).mp (isFutureDirectedTimelike_graphTimelikeNormal hx)),
    lorentzInner_graphTimelikeNormal_timelikeUnit, lorentzNorm_graphTimelikeNormal hx,
    lorentzNorm_timelikeUnit]; ring
/-- Because $\langle N(x), \mathbf{e}_{n+1}\rangle = -(1 - \|\nabla u(x)\|^2)^{-1/2} < 0$, it
never equals $+(1 - \|\nabla u(x)\|^2)^{-1/2}$ at any spacelike point $\|\nabla u(x)\| < 1$. -/
theorem lorentzInner_graphTimelikeNormal_timelikeUnit_ne_inv (hx : ‖∇ u x‖ < 1) :
    lorentzInner (graphTimelikeNormal u x) timelikeUnit ≠ (lorentzGraphFactor u x)⁻¹ := by
  rw [lorentzInner_graphTimelikeNormal_timelikeUnit]
  have hpos : 0 < (lorentzGraphFactor u x)⁻¹ := inv_pos.mpr (lorentzGraphFactor_pos hx)
  linarith
end NormalProps

/-! ### Euclidean divergence, graphical shape operator, mean curvature, and sign witness -/

/-- Euclidean divergence $\mathrm{div}_{\mathbb{R}^n} F(x) = \sum_{i=1}^n \partial_i F_i(x)$. -/
noncomputable def euclideanDiv (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)
/-- Unfolding identity for `euclideanDiv`. -/
theorem euclideanDiv_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv F x = ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  rfl

/-- `euclideanDiv F x` equals the trace of `fderiv ℝ F x` when $F$ is differentiable at $x$. -/
theorem euclideanDiv_eq_trace_fderiv {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ), euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun y ↦ F y i) (pr.comp (fderiv ℝ F x)) x :=
    pr.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hcomp.fderiv, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp [pr]

/-- Product rule $\mathrm{div}_{\mathbb{R}^n}(\varphi F) = \langle \nabla\varphi, F\rangle +
\varphi\,\mathrm{div}_{\mathbb{R}^n} F$ at a point of differentiability. -/
theorem euclideanDiv_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ φ y • F y) x = ⟪∇ φ x, F x⟫_ℝ + φ x * euclideanDiv F x := by
  have hsum : euclideanDiv (fun y ↦ φ y • F y) x =
      ∑ i : Fin n, ((∇ φ x) i * F x i +
        φ x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) := by
    rw [euclideanDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hFi : HasFDerivAt (fun y ↦ F y i) (pr.comp (fderiv ℝ F x)) x :=
      pr.hasFDerivAt.comp x hF.hasFDerivAt
    have hmul : (fun y ↦ (φ y • F y) i) = fun y ↦ φ y * F y i := by ext y; simp
    rw [hmul, (hφ.hasFDerivAt.fun_mul hFi).fderiv, hFi.fderiv, TauCeti.gradient_euclidean_apply]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← euclideanDiv_def, PiLp.inner_apply]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm])

/-- Mean curvature $H(x) = -\frac{1}{n}\,\mathrm{div}_{\mathbb{R}^n}\!\left(\frac{\nabla u}
{\sqrt{1 - \|\nabla u\|^2}}\right)(x)$ of a spacelike graph in $\mathbb{R}^{n+1}_1$. -/
noncomputable def lorentzGraphMeanCurvature (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := -(n : ℝ)⁻¹ * euclideanDiv (lorentzGraphFlux u) x
/-- Unfolding identity for `lorentzGraphMeanCurvature`. -/
theorem lorentzGraphMeanCurvature_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lorentzGraphMeanCurvature u x = -(n : ℝ)⁻¹ * euclideanDiv (lorentzGraphFlux u) x := by rfl

/-- A spacelike graph over $U$ is maximal if
$\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - \|\nabla u\|^2}) = 0$ on $U$. -/
def IsMaximalGraphOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSpacelikeGraphOn U u ∧ ∀ x ∈ U, euclideanDiv (lorentzGraphFlux u) x = 0
/-- Unfolding identity for `IsMaximalGraphOn`. -/
theorem isMaximalGraphOn_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : IsMaximalGraphOn U u =
      (IsSpacelikeGraphOn U u ∧ ∀ x ∈ U, euclideanDiv (lorentzGraphFlux u) x = 0) := by rfl
/-- Equivalence unfolding `IsMaximalGraphOn`. -/
@[simp, grind =] theorem isMaximalGraphOn_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : IsMaximalGraphOn U u ↔
      IsSpacelikeGraphOn U u ∧ ∀ x ∈ U, euclideanDiv (lorentzGraphFlux u) x = 0 := by rfl

/-- An entire spacelike graph over $\mathbb{R}^n$ is maximal if
$\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - \|\nabla u\|^2}) = 0$ everywhere. -/
def IsMaximalGraph (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSpacelikeGraph u ∧ ∀ x, euclideanDiv (lorentzGraphFlux u) x = 0
/-- Unfolding identity for `IsMaximalGraph`. -/
theorem isMaximalGraph_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMaximalGraph u = (IsSpacelikeGraph u ∧ ∀ x, euclideanDiv (lorentzGraphFlux u) x = 0) := by
  rfl
/-- Equivalence unfolding `IsMaximalGraph`. -/
@[simp, grind =] theorem isMaximalGraph_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMaximalGraph u ↔ IsSpacelikeGraph u ∧ ∀ x, euclideanDiv (lorentzGraphFlux u) x = 0 := by rfl

/-- For $n > 0$, `IsMaximalGraphOn U u` holds iff $u$ is spacelike on $U$ and
`lorentzGraphMeanCurvature u x = 0` on $U$. -/
theorem isMaximalGraphOn_iff_meanCurvature_eq_zero (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMaximalGraphOn U u ↔
      IsSpacelikeGraphOn U u ∧ ∀ x ∈ U, lorentzGraphMeanCurvature u x = 0 := by
  simp [lorentzGraphMeanCurvature_def, hn.ne']
/-- For $n > 0$, `IsMaximalGraph u` holds iff $u$ is spacelike and
`lorentzGraphMeanCurvature u x = 0` everywhere. -/
theorem isMaximalGraph_iff_meanCurvature_eq_zero (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMaximalGraph u ↔ IsSpacelikeGraph u ∧ ∀ x, lorentzGraphMeanCurvature u x = 0 := by
  simp [lorentzGraphMeanCurvature_def, hn.ne']

/-- Graphical shape operator $A_u(x) : \mathbb{R}^n \to \mathbb{R}^n$ in graph coordinates
associated to the Weingarten convention $A(X) = -\overline{D}_X N$. -/
noncomputable def lorentzGraphShapeOp (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Module.End ℝ (EuclideanSpace ℝ (Fin n)) where
  toFun v := -(lorentzGraphFactor u x)⁻¹ • WithLp.toLp 2 (fun i ↦
    ∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
      fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1))
  map_add' v w := by
    ext i; simp only [map_add, FunLike.coe_add, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i; simp only [ContinuousLinearMap.map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, PiLp.smul_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Unfolding identity for `lorentzGraphShapeOp u x v`. -/
theorem lorentzGraphShapeOp_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    lorentzGraphShapeOp u x v = -(lorentzGraphFactor u x)⁻¹ • WithLp.toLp 2 (fun i ↦
      ∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) := by rfl
/-- Coordinate evaluation of `lorentzGraphShapeOp u x v`. -/
@[simp, grind =] theorem lorentzGraphShapeOp_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lorentzGraphShapeOp u x v i = -(lorentzGraphFactor u x)⁻¹ *
      ∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by simp [lorentzGraphShapeOp]

section ShapeOpCalculus
variable {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

private theorem hasFDerivAt_inv_lorentzGraphFactor (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1) :
    HasFDerivAt (fun y ↦ (lorentzGraphFactor u y)⁻¹)
      ((lorentzGraphFactor u x ^ 3)⁻¹ •
        ∑ j : Fin n, (∇ u x) j • (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)) x := by
  let L (j : Fin n) := (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)
  have hgrad (j : Fin n) : HasFDerivAt (fun y ↦ (∇ u y) j) (L j) x := by
    rw [funext fun y ↦ TauCeti.gradient_euclidean_apply u y j]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin n, ((∇ u y) j) ^ 2)
      (∑ j : Fin n, (2 * (∇ u x) j) • L j) x :=
    HasFDerivAt.fun_sum fun j _ ↦ by simpa [sq, two_mul, add_smul] using (hgrad j).fun_mul (hgrad j)
  have hnorm : HasFDerivAt (fun y ↦ 1 - ‖∇ u y‖ ^ 2)
      (-(∑ j : Fin n, (2 * (∇ u x) j) • L j)) x := by
    have hns : (fun y ↦ 1 - ‖∇ u y‖ ^ 2) = fun y ↦ 1 - ∑ j : Fin n, ((∇ u y) j) ^ 2 := by
      ext y; rw [EuclideanSpace.real_norm_sq_eq]
    rw [hns]; exact ((hasFDerivAt_const (1 : ℝ) x).fun_sub hsum).congr_fderiv (zero_sub _)
  have hpos : 1 - ‖∇ u x‖ ^ 2 ≠ 0 := by
    have : ‖∇ u x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ u x)]
    linarith
  have hw_ne : lorentzGraphFactor u x ≠ 0 := lorentzGraphFactor_ne_zero hx
  have hsqrt : HasFDerivAt (lorentzGraphFactor u)
      ((1 / (2 * lorentzGraphFactor u x)) • -(∑ j : Fin n, (2 * (∇ u x) j) • L j)) x := by
    rw [lorentzGraphFactor_def]; exact (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hnorm
  refine ((hasDerivAt_inv hw_ne).comp_hasFDerivAt x hsqrt).congr_fderiv ?_; ext v
  simp only [smul_apply, neg_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [L]; field_simp [hw_ne]

/-- Fréchet derivative of `lorentzGraphFlux u` equals `-lorentzGraphShapeOp u x`. -/
theorem fderiv_lorentzGraphFlux_eq_neg_shapeOp (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (lorentzGraphFlux u) x v = -lorentzGraphShapeOp u x v := by
  have hflux_diff : DifferentiableAt ℝ (lorentzGraphFlux u) x :=
    (contDiffAt_lorentzGraphFlux hu hx).differentiableAt (by simp)
  have hinv := hasFDerivAt_inv_lorentzGraphFactor hu hx
  have hw_ne : lorentzGraphFactor u x ≠ 0 := lorentzGraphFactor_ne_zero hx
  ext i
  have hproj : fderiv ℝ (lorentzGraphFlux u) x v i =
      fderiv ℝ (fun y ↦ lorentzGraphFlux u y i) x v := by
    let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : HasFDerivAt (fun y ↦ lorentzGraphFlux u y i)
        (pr.comp (fderiv ℝ (lorentzGraphFlux u) x)) x :=
      pr.hasFDerivAt.comp x hflux_diff.hasFDerivAt
    simpa [pr] using DFunLike.congr_fun hc.fderiv.symm v
  have hgrad_i : HasFDerivAt (fun y ↦ (∇ u y) i)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single i 1)) x := by
    rw [funext fun y ↦ TauCeti.gradient_euclidean_apply u y i]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  rw [hproj, show (fun y ↦ lorentzGraphFlux u y i) =
      fun y ↦ (lorentzGraphFactor u y)⁻¹ * (∇ u y) i from funext fun _ ↦ by simp,
    (hinv.fun_mul hgrad_i).fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    PiLp.neg_apply, lorentzGraphShapeOp_apply]
  have hsplit : (∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) =
      fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single i 1) +
        (1 - ‖∇ u x‖ ^ 2)⁻¹ * (∇ u x) i *
          ∑ j : Fin n, (∇ u x) j * fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by
    have h1 : (∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) =
        (∑ j : Fin n, if i = j then fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) else 0) +
          ∑ j : Fin n, ((1 - ‖∇ u x‖ ^ 2)⁻¹ * (∇ u x) i) *
            ((∇ u x) j * fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [invLorentzGraphMetricMatrix_apply]; split_ifs <;> ring
    rw [h1, ← Finset.mul_sum]; simp [Finset.sum_ite_eq]
  rw [hsplit, ← sq_lorentzGraphFactor hx]
  set S := ∑ j : Fin n, (∇ u x) j * fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)
  field_simp [hw_ne]

/-- **Weingarten equation** $DN(x) v = -DX_u(x)(A_u(x) v)$, i.e., $A(X) = -\overline{D}_X N$ along
a $C^2$ spacelike graph. -/
theorem fderiv_graphTimelikeNormal_eq_neg_shapeOp (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (graphTimelikeNormal u) x v =
      -fderiv ℝ (TauCeti.graphImmersion u) x (lorentzGraphShapeOp u x v) := by
  have hdiff_u : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdiff_N : DifferentiableAt ℝ (graphTimelikeNormal u) x :=
    (contDiffAt_graphTimelikeNormal hu hx).differentiableAt (by simp)
  refine spacetime_ext ?_ ?_
  · have hsp : spatialProj (fderiv ℝ (graphTimelikeNormal u) x v) =
        fderiv ℝ (lorentzGraphFlux u) x v := by
      have hc := spatialProj.hasFDerivAt.comp x hdiff_N.hasFDerivAt
      have heq : spatialProj ∘ graphTimelikeNormal u = lorentzGraphFlux u := by ext y i; simp
      rw [heq] at hc; exact (DFunLike.congr_fun hc.fderiv v).symm
    rw [hsp, fderiv_lorentzGraphFlux_eq_neg_shapeOp hu hx v,
      fderiv_graphImmersion_eq_mkSpacetime hdiff_u, map_neg, spatialProj_mkSpacetime]
  · have htc : timeCoord (fderiv ℝ (graphTimelikeNormal u) x v) =
        fderiv ℝ (fun y ↦ (lorentzGraphFactor u y)⁻¹) x v := by
      have hc := timeCoord.hasFDerivAt.comp x hdiff_N.hasFDerivAt
      have heq : timeCoord ∘ graphTimelikeNormal u = fun y ↦ (lorentzGraphFactor u y)⁻¹ := by
        ext y; simp
      rw [heq] at hc; exact (DFunLike.congr_fun hc.fderiv v).symm
    rw [htc, (hasFDerivAt_inv_lorentzGraphFactor hu hx).fderiv,
      fderiv_graphImmersion_eq_mkSpacetime hdiff_u, map_neg, timeCoord_mkSpacetime,
      ← inner_gradient_left, PiLp.inner_apply]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      lorentzGraphShapeOp_apply, RCLike.inner_apply, conj_trivial]
    have hw_ne : lorentzGraphFactor u x ≠ 0 := lorentzGraphFactor_ne_zero hx
    have hrhs : -(∑ i : Fin n,
          (-(lorentzGraphFactor u x)⁻¹ * ∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
            fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) * (∇ u x) i) =
        (lorentzGraphFactor u x)⁻¹ *
          ∑ j : Fin n, (∑ i : Fin n, (∇ u x) i * invLorentzGraphMetricMatrix (∇ u x) i j) *
            fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by
      have h1 : (∑ i : Fin n,
            (-(lorentzGraphFactor u x)⁻¹ * ∑ j : Fin n, invLorentzGraphMetricMatrix (∇ u x) i j *
              fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1)) * (∇ u x) i) =
          ∑ i : Fin n, ∑ j : Fin n, -(lorentzGraphFactor u x)⁻¹ *
            ((∇ u x) i * invLorentzGraphMetricMatrix (∇ u x) i j) *
            fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcol (j : Fin n) : (∑ i : Fin n, (∇ u x) i * invLorentzGraphMetricMatrix (∇ u x) i j) =
        (lorentzGraphFactor u x ^ 2)⁻¹ * (∇ u x) j := by
      have h1 : (∑ i : Fin n, (∇ u x) i * invLorentzGraphMetricMatrix (∇ u x) i j) =
          (∑ i : Fin n, if i = j then (∇ u x) i else 0) +
            (1 - ‖∇ u x‖ ^ 2)⁻¹ * (∇ u x) j * ∑ i : Fin n, ((∇ u x) i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [invLorentzGraphMetricMatrix_apply]; split_ifs <;> ring
      rw [h1, ← EuclideanSpace.real_norm_sq_eq, ← sq_lorentzGraphFactor hx]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsq_eq : ‖∇ u x‖ ^ 2 = 1 - lorentzGraphFactor u x ^ 2 := by
        linarith [sq_lorentzGraphFactor hx]
      rw [hsq_eq]; field_simp [hw_ne]; ring
    rw [hrhs]; simp_rw [hcol]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hw_ne]

/-- Trace identity $\mathrm{trace}(A_u(x)) = -\mathrm{div}_{\mathbb{R}^n}
(\nabla u / \sqrt{1 - \|\nabla u\|^2})(x)$ for a $C^2$ spacelike graph. -/
theorem trace_lorentzGraphShapeOp (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u x) =
      -euclideanDiv (lorentzGraphFlux u) x := by
  have hflux : DifferentiableAt ℝ (lorentzGraphFlux u) x :=
    (contDiffAt_lorentzGraphFlux hu hx).differentiableAt (by simp)
  have heq : lorentzGraphShapeOp u x = -(fderiv ℝ (lorentzGraphFlux u) x).toLinearMap := by
    ext v i; simpa using (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ -w i)
      (fderiv_lorentzGraphFlux_eq_neg_shapeOp hu hx v)).symm
  rw [heq, map_neg, ← euclideanDiv_eq_trace_fderiv hflux]

/-- Induced Lorentzian metric pairing of `lorentzGraphShapeOp u x` (Gauss normal-component
identity): $\langle DX_u(x)(A_u(x) v), DX_u(x) w\rangle = -(1 - \|\nabla u(x)\|^2)^{-1/2}
D^2 u(x)(v, w) = \langle (0, D^2 u(x)(v, w)), N(x)\rangle$. -/
theorem lorentzInner_fderiv_shapeOp_eq_neg_hessian (hu : ContDiffAt ℝ 2 u x) (hx : ‖∇ u x‖ < 1)
    (v w : EuclideanSpace ℝ (Fin n)) :
    lorentzInner (fderiv ℝ (TauCeti.graphImmersion u) x (lorentzGraphShapeOp u x v))
        (fderiv ℝ (TauCeti.graphImmersion u) x w) =
      -(lorentzGraphFactor u x)⁻¹ * fderiv ℝ (fderiv ℝ u) x v w := by
  have hdiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  rw [lorentzInner_fderiv_graphImmersion hdiff]
  have hmetric (a b : EuclideanSpace ℝ (Fin n)) : ⟪a, b⟫_ℝ - fderiv ℝ u x a * fderiv ℝ u x b =
      ∑ k : Fin n, ∑ i : Fin n, lorentzGraphMetricMatrix (∇ u x) k i * a i * b k := by
    rw [← inner_gradient_left (f := u) (x := x) (y := a),
      ← inner_gradient_left (f := u) (x := x) (y := b), PiLp.inner_apply, PiLp.inner_apply,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hmul : (∑ i : Fin n, a i * (∇ u x) i) * (∑ k : Fin n, b k * (∇ u x) k) =
        ∑ k : Fin n, ∑ i : Fin n, (∇ u x) k * (∇ u x) i * a i * b k := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : b k * a k = ∑ i : Fin n, (if k = i then 1 else 0) * a i * b k := by
      simp [ite_mul, zero_mul, Finset.sum_ite_eq, mul_comm]
    rw [hk, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lorentzGraphMetricMatrix_apply]; ring
  have hcollapse : (∑ k : Fin n, ∑ i : Fin n,
        lorentzGraphMetricMatrix (∇ u x) k i * lorentzGraphShapeOp u x v i * w k) =
      -(lorentzGraphFactor u x)⁻¹ *
        ∑ k : Fin n, w k * fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single k 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (∑ i : Fin n,
          lorentzGraphMetricMatrix (∇ u x) k i * lorentzGraphShapeOp u x v i * w k) =
        -(lorentzGraphFactor u x)⁻¹ * w k *
          ∑ j : Fin n,
            (lorentzGraphMetricMatrix (∇ u x) * invLorentzGraphMetricMatrix (∇ u x)) k j *
              fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single j 1) := by
      simp only [lorentzGraphShapeOp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hk, lorentzGraphMetricMatrix_mul_invLorentzGraphMetricMatrix hx]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  have hw_decomp : w = ∑ k : Fin n, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hmetric (lorentzGraphShapeOp u x v) w, hcollapse]
  conv_rhs => rw [hw_decomp, map_sum]
  simp [smul_eq_mul]

/-- Under $A(X) = -\overline{D}_X N$, the graphical mean curvature
$H = -\frac{1}{n}\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - \|\nabla u\|^2})$ equals
$+\frac{1}{n}\mathrm{trace}(A_u(x))$. -/
theorem lorentzGraphMeanCurvature_eq_inv_mul_trace_shapeOp (hu : ContDiffAt ℝ 2 u x)
    (hx : ‖∇ u x‖ < 1) : lorentzGraphMeanCurvature u x =
      (n : ℝ)⁻¹ * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u x) := by
  rw [lorentzGraphMeanCurvature_def, trace_lorentzGraphShapeOp hu hx]; ring
end ShapeOpCalculus

/-- Concrete sign witness for $n > 0$ on $u(x) = \frac{1}{4}\|x\|^2$ over $B^n_2(0)$ at $x = 0$:
$u$ is $C^\infty$ smooth and spacelike on $B^n_2(0)$, $\mathrm{trace}(A_u(0)) = -n / 2$,
`lorentzGraphMeanCurvature u 0 = -1 / 2`, whereas
$-(n : \mathbb{R})^{-1} \mathrm{trace}(A_u(0)) = 1 / 2 \neq -1 / 2$. -/
theorem paraboloid_trace_shapeOp_sign_witness (hn : 0 < n) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2 / 4
    ContDiff ℝ (⊤ : ℕ∞) u ∧
      IsSpacelikeGraphOn (Metric.ball 0 2) u ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u 0) = -(n : ℝ) / 2 ∧
      lorentzGraphMeanCurvature u 0 = -1 / 2 ∧
      -(n : ℝ)⁻¹ * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u 0) =
        1 / 2 ∧
      -(n : ℝ)⁻¹ * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u 0) ≠
        lorentzGraphMeanCurvature u 0 := by
  intro u
  have hu_eq : u = fun x ↦ (1 / 4 : ℝ) * ⟪x, x⟫_ℝ := by
    ext x; dsimp only [u]; rw [real_inner_self_eq_norm_sq]; ring
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [hu_eq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (1 / 2 : ℝ) • (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hfd (y : EuclideanSpace ℝ (Fin n)) : fderiv ℝ u y = L y := by
    rw [hu_eq]
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ⟪x, x⟫_ℝ) (L y) y := by
      refine (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
      ext v; simp [L, real_inner_comm]; ring
    exact hd.fderiv
  have hgrad (y : EuclideanSpace ℝ (Fin n)) : ∇ u y = (1 / 2 : ℝ) • y := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd y]; simp [L, real_inner_smul_left]
  have hsp : IsSpacelikeGraphOn (Metric.ball 0 2) u := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [hgrad y, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hg0 : ∇ u 0 = 0 := by simp [hgrad]
  have hx0 : ‖∇ u 0‖ < 1 := by simp [hg0]
  have hf2 (i j : Fin n) :
      fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        if i = j then (1 / 2 : ℝ) else 0 := by
    rw [funext hfd, L.hasFDerivAt.fderiv]
    simp [L, EuclideanSpace.inner_single_left]
  have htr_val : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u 0) =
      -(n : ℝ) / 2 := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    have hterm : ∀ i : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ i,
        lorentzGraphShapeOp u 0 (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ = -(1 / 2 : ℝ) := by
      intro i
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp [lorentzGraphShapeOp_apply, hg0, hf2]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmc : lorentzGraphMeanCurvature u 0 = -1 / 2 := by
    rw [lorentzGraphMeanCurvature_eq_inv_mul_trace_shapeOp
      (hu_smooth.contDiffAt.of_le (by simp)) hx0, htr_val]
    field_simp [hn_ne]
  have htr : -(n : ℝ)⁻¹ *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (lorentzGraphShapeOp u 0) = 1 / 2 := by
    rw [htr_val]; field_simp [hn_ne]
  exact ⟨hu_smooth, hsp, htr_val, hmc, htr, by rw [htr, hmc]; norm_num⟩

end SpacelikeGraphs

/-! ### Weighted $f$-volume, $f$-mean curvature, and $\mathbb{G}^n \times \mathbb{R}_1$ -/

section WeightedLorentzianGraphs
variable {n : ℕ}

/-- Lorentzian gradient $\nabla^L f(p) = (\nabla_{\mathbb{R}^n} f(\cdot, p_{n+1}),
-\partial_t f(p_S, \cdot))$ of $f : \mathbb{R}^{n+1}_1 \to \mathbb{R}$. -/
noncomputable def lorentzGrad (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  mkSpacetime (∇ (fun y ↦ f (mkSpacetime y (timeCoord p))) (spatialProj p))
    (-deriv (fun s ↦ f (mkSpacetime (spatialProj p) s)) (timeCoord p))
/-- Unfolding identity for `lorentzGrad`. -/
theorem lorentzGrad_def (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : lorentzGrad f p =
      mkSpacetime (∇ (fun y ↦ f (mkSpacetime y (timeCoord p))) (spatialProj p))
        (-deriv (fun s ↦ f (mkSpacetime (spatialProj p) s)) (timeCoord p)) := by rfl
/-- Spatial projection of `lorentzGrad f p`. -/
@[simp, grind =] theorem spatialProj_lorentzGrad (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : spatialProj (lorentzGrad f p) =
      ∇ (fun y ↦ f (mkSpacetime y (timeCoord p))) (spatialProj p) := by simp [lorentzGrad]
/-- Time coordinate of `lorentzGrad f p`. -/
theorem timeCoord_lorentzGrad (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : timeCoord (lorentzGrad f p) =
      -deriv (fun s ↦ f (mkSpacetime (spatialProj p) s)) (timeCoord p) := by simp [lorentzGrad]

/-- Defining Lorentzian metric duality $\langle \nabla^L f(p), v\rangle = Df(p) v$ when $f$ is
differentiable at $p$. -/
theorem lorentzInner_lorentzGrad {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hf : DifferentiableAt ℝ f p)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner (lorentzGrad f p) v = fderiv ℝ f p v := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (mkSpacetime (spatialProj p) (timeCoord p)) := by
    rw [mkSpacetime_spatialProj_timeCoord]; exact hf.hasFDerivAt
  have hsp : HasFDerivAt (fun y ↦ f (mkSpacetime y (timeCoord p)))
      ((fderiv ℝ f p).comp spatialIncl) (spatialProj p) := by
    have hin : HasFDerivAt (fun y ↦ mkSpacetime y (timeCoord p)) spatialIncl (spatialProj p) := by
      refine (hasFDerivAt_mkSpacetime (hasFDerivAt_id (spatialProj p))
        (hasFDerivAt_const (timeCoord p) (spatialProj p))).congr_fderiv ?_; ext w; simp
    exact hf'.comp (spatialProj p) hin
  have htm : HasDerivAt (fun s ↦ f (mkSpacetime (spatialProj p) s))
      (fderiv ℝ f p timelikeUnit) (timeCoord p) := by
    have hin : HasDerivAt (fun s : ℝ ↦ mkSpacetime (spatialProj p) s)
        timelikeUnit (timeCoord p) := by
      rw [funext fun s ↦ mkSpacetime_eq_spatialIncl_add_smul (spatialProj p) s]
      refine ((hasDerivAt_const (timeCoord p) (spatialIncl (spatialProj p))).add
        ((hasDerivAt_id (timeCoord p)).smul_const timelikeUnit)).congr_deriv (by simp)
    exact hf'.comp_hasDerivAt (timeCoord p) hin
  rw [lorentzGrad_def, ← mkSpacetime_spatialProj_timeCoord v, lorentzInner_mkSpacetime,
    inner_gradient_left, hsp.fderiv, htm.deriv, ContinuousLinearMap.comp_apply, spatialIncl_apply,
    mkSpacetime_spatialProj_timeCoord v]
  have hv : v = mkSpacetime (spatialProj v) 0 + timeCoord v • timelikeUnit := by
    rw [← spatialIncl_apply, ← mkSpacetime_eq_spatialIncl_add_smul,
      mkSpacetime_spatialProj_timeCoord]
  conv_rhs => rw [hv, map_add, map_smul]
  simp [smul_eq_mul]; ring

section WeightedDefs
variable (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
  (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Weighted $f$-volume $\mathrm{Vol}_f(\Sigma|_U) = \int_U e^{-f(x, u(x))}\sqrt{1 - \|\nabla u\|^2}
\,dx$ of a graph over $U \subseteq \mathbb{R}^n$. -/
noncomputable def fVolumeGraphOn : ℝ :=
  ∫ y in U, Real.exp (-f (TauCeti.graphImmersion u y)) * lorentzGraphFactor u y
/-- Unfolding identity for `fVolumeGraphOn`. -/
theorem fVolumeGraphOn_def : fVolumeGraphOn f U u =
    ∫ y in U, Real.exp (-f (TauCeti.graphImmersion u y)) * lorentzGraphFactor u y := by rfl
/-- Weighted $f$-volume $\mathrm{Vol}_f(\Sigma) = \int_{\mathbb{R}^n} e^{-f(x, u(x))}
\sqrt{1 - \|\nabla u\|^2}\,dx$ of an entire graph over $\mathbb{R}^n$. -/
noncomputable def fVolumeGraph : ℝ :=
  ∫ y, Real.exp (-f (TauCeti.graphImmersion u y)) * lorentzGraphFactor u y
/-- Unfolding identity for `fVolumeGraph`. -/
theorem fVolumeGraph_def : fVolumeGraph f u =
    ∫ y, Real.exp (-f (TauCeti.graphImmersion u y)) * lorentzGraphFactor u y := by rfl
/-- `fVolumeGraph f u` equals `fVolumeGraphOn f Set.univ u`. -/
theorem fVolumeGraph_eq_on_univ : fVolumeGraph f u = fVolumeGraphOn f univ u :=
  MeasureTheory.setIntegral_univ.symm

/-- Weighted $f$-mean curvature $H_f(x) = H(x) + \frac{1}{n}\langle \nabla^L f(X_u(x)),
N(x)\rangle$. -/
noncomputable def fMeanCurvature : ℝ := lorentzGraphMeanCurvature u x +
  (n : ℝ)⁻¹ * lorentzInner (lorentzGrad f (TauCeti.graphImmersion u x)) (graphTimelikeNormal u x)
/-- Unfolding identity for `fMeanCurvature`. -/
theorem fMeanCurvature_def : fMeanCurvature f u x = lorentzGraphMeanCurvature u x +
    (n : ℝ)⁻¹ * lorentzInner (lorentzGrad f (TauCeti.graphImmersion u x))
      (graphTimelikeNormal u x) := by rfl
/-- Factored PDE expression for `fMeanCurvature`. -/
theorem fMeanCurvature_eq_neg_inv_mul : fMeanCurvature f u x = -(n : ℝ)⁻¹ *
    (euclideanDiv (lorentzGraphFlux u) x -
      lorentzInner (lorentzGrad f (TauCeti.graphImmersion u x)) (graphTimelikeNormal u x)) := by
  rw [fMeanCurvature_def, lorentzGraphMeanCurvature_def]; ring

/-- A spacelike graph over $U \subseteq \mathbb{R}^n$ is $f$-maximal if it satisfies
$\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - \|\nabla u\|^2}) - \langle \nabla^L f, N\rangle
= 0$ on $U$. -/
def IsFMaximalGraphOn : Prop := IsSpacelikeGraphOn U u ∧ ∀ y ∈ U,
  euclideanDiv (lorentzGraphFlux u) y -
    lorentzInner (lorentzGrad f (TauCeti.graphImmersion u y)) (graphTimelikeNormal u y) = 0
/-- Unfolding identity for `IsFMaximalGraphOn`. -/
theorem isFMaximalGraphOn_def : IsFMaximalGraphOn f U u = (IsSpacelikeGraphOn U u ∧ ∀ y ∈ U,
    euclideanDiv (lorentzGraphFlux u) y -
      lorentzInner (lorentzGrad f (TauCeti.graphImmersion u y)) (graphTimelikeNormal u y) = 0) :=
  by rfl
/-- An entire spacelike graph over $\mathbb{R}^n$ is $f$-maximal if it satisfies the $f$-maximal
equation everywhere on $\mathbb{R}^n$. -/
def IsFMaximalGraph : Prop := IsSpacelikeGraph u ∧ ∀ y,
  euclideanDiv (lorentzGraphFlux u) y -
    lorentzInner (lorentzGrad f (TauCeti.graphImmersion u y)) (graphTimelikeNormal u y) = 0
/-- Unfolding identity for `IsFMaximalGraph`. -/
theorem isFMaximalGraph_def : IsFMaximalGraph f u = (IsSpacelikeGraph u ∧ ∀ y,
    euclideanDiv (lorentzGraphFlux u) y -
      lorentzInner (lorentzGrad f (TauCeti.graphImmersion u y)) (graphTimelikeNormal u y) = 0) :=
  by rfl
end WeightedDefs

/-- Equivalence unfolding `IsFMaximalGraphOn`. -/
@[simp, grind =] theorem isFMaximalGraphOn_iff {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFMaximalGraphOn f U u ↔ IsSpacelikeGraphOn U u ∧ ∀ x ∈ U,
      euclideanDiv (lorentzGraphFlux u) x -
        lorentzInner (lorentzGrad f (TauCeti.graphImmersion u x)) (graphTimelikeNormal u x) = 0 :=
  by rfl
/-- Equivalence unfolding `IsFMaximalGraph`. -/
@[simp, grind =] theorem isFMaximalGraph_iff {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFMaximalGraph f u ↔ IsSpacelikeGraph u ∧ ∀ x,
      euclideanDiv (lorentzGraphFlux u) x -
        lorentzInner (lorentzGrad f (TauCeti.graphImmersion u x)) (graphTimelikeNormal u x) = 0 :=
  by rfl
/-- For $n > 0$, `IsFMaximalGraph f u` is equivalent to `IsSpacelikeGraph u` and
`fMeanCurvature f u x = 0` everywhere. -/
theorem isFMaximalGraph_iff_fMeanCurvature_eq_zero (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFMaximalGraph f u ↔ IsSpacelikeGraph u ∧ ∀ x, fMeanCurvature f u x = 0 := by
  simp [fMeanCurvature_eq_neg_inv_mul, hn.ne']

/-! ### Gauss space $\mathbb{G}^n$ and Lorentzian product $\mathbb{G}^n \times \mathbb{R}_1$ -/

/-- Logarithmic normalization constant $c = \log[(2\pi)^{-n/2}]$ of Gauss space $\mathbb{G}^n$. -/
noncomputable def gaussLogConst (m : ℕ) : ℝ := Real.log ((2 * Real.pi) ^ (-(m : ℝ) / 2))
/-- Unfolding identity for `gaussLogConst`. -/
theorem gaussLogConst_def (m : ℕ) :
    gaussLogConst m = Real.log ((2 * Real.pi) ^ (-(m : ℝ) / 2)) := by rfl
/-- Exponential of `gaussLogConst m` equals $(2\pi)^{-m/2}$. -/
theorem exp_gaussLogConst (m : ℕ) :
    Real.exp (gaussLogConst m) = (2 * Real.pi) ^ (-(m : ℝ) / 2) :=
  Real.exp_log (Real.rpow_pos_of_pos Real.two_pi_pos _)

/-- Density potential $f(x) = -c + \|x\|^2 / 2$ of Gauss space $\mathbb{G}^n$. -/
noncomputable def gaussSpacePotential (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -gaussLogConst n + ‖x‖ ^ 2 / 2
/-- Unfolding identity for `gaussSpacePotential`. -/
theorem gaussSpacePotential_def (x : EuclideanSpace ℝ (Fin n)) :
    gaussSpacePotential x = -gaussLogConst n + ‖x‖ ^ 2 / 2 := by rfl
/-- Gaussian probability density identity $e^{-f(x)} = e^{c - \|x\|^2 / 2}$. -/
theorem exp_neg_gaussSpacePotential (x : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-gaussSpacePotential x) = Real.exp (gaussLogConst n - ‖x‖ ^ 2 / 2) := by
  rw [gaussSpacePotential_def]; ring_nf
/-- Factored Gaussian probability density $e^{-f(x)} = (2\pi)^{-n/2} e^{-\|x\|^2 / 2}$. -/
theorem exp_neg_gaussSpacePotential_eq_rpow_mul (x : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-gaussSpacePotential x) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [exp_neg_gaussSpacePotential, sub_eq_add_neg, Real.exp_add, exp_gaussLogConst]; congr 2; ring
/-- Strict positivity of the Gaussian density $e^{-f(x)}$. -/
theorem exp_neg_gaussSpacePotential_pos (x : EuclideanSpace ℝ (Fin n)) :
    0 < Real.exp (-gaussSpacePotential x) := Real.exp_pos _

/-- Smoothness of `gaussSpacePotential` to arbitrary order. -/
theorem contDiff_gaussSpacePotential {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussSpacePotential (n := n)) := by
  have heq : (gaussSpacePotential (n := n)) =
      fun x ↦ -gaussLogConst n + (∑ i : Fin n, (x i) ^ 2) / 2 := by
    ext x; rw [gaussSpacePotential_def, EuclideanSpace.real_norm_sq_eq]
  rw [heq]; refine contDiff_const.add ((ContDiff.sum fun i _ ↦ ?_).div_const 2)
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow 2

/-- Fréchet derivative `HasFDerivAt gaussSpacePotential (innerSL ℝ x) x` on $\mathbb{R}^n$. -/
theorem hasFDerivAt_gaussSpacePotential (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt gaussSpacePotential (innerSL ℝ x) x := by
  have heq : (gaussSpacePotential (n := n)) =
      fun y ↦ -gaussLogConst n + (1 / 2 : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by
    ext y; rw [gaussSpacePotential_def, EuclideanSpace.real_norm_sq_eq]; ring
  rw [heq]
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (y i) ^ 2)
      (∑ i : Fin n, (2 * x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      simpa [pr, sq, two_mul, add_smul] using (pr.hasFDerivAt (x := x)).fun_mul pr.hasFDerivAt
  refine ((hasFDerivAt_const (-gaussLogConst n) x).fun_add
    (hsum.const_mul (1 / 2 : ℝ))).congr_fderiv ?_; ext v
  simp only [smul_apply, sum_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by change _ * (_ * v i) = v i * x i; ring

/-- Euclidean gradient $\nabla f(x) = x$ of `gaussSpacePotential`. -/
@[simp, grind =] theorem gradient_gaussSpacePotential (x : EuclideanSpace ℝ (Fin n)) :
    ∇ gaussSpacePotential x = x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_gaussSpacePotential x).fderiv, innerSL_apply_apply]

/-- Gaussian-Euclidean product density potential $f(x, t) = -c + \|x\|^2 / 2$ on
$\mathbb{G}^n \times \mathbb{R}_1$. -/
noncomputable def gaussProductPotential (p : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  gaussSpacePotential (spatialProj p)
/-- Unfolding identity for `gaussProductPotential`. -/
theorem gaussProductPotential_def (p : EuclideanSpace ℝ (Fin (n + 1))) :
    gaussProductPotential p = gaussSpacePotential (spatialProj p) := by rfl
/-- Pointwise evaluation of `gaussProductPotential`. -/
@[simp, grind =] theorem gaussProductPotential_apply (p : EuclideanSpace ℝ (Fin (n + 1))) :
    gaussProductPotential p = gaussSpacePotential (spatialProj p) := by rfl
/-- Smoothness of `gaussProductPotential` to arbitrary order. -/
theorem contDiff_gaussProductPotential {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussProductPotential (n := n)) :=
  contDiff_gaussSpacePotential.comp spatialProj.contDiff

/-- Lorentzian gradient $\nabla^L f(p) = (p_S, 0)$ of `gaussProductPotential`. -/
@[simp, grind =] theorem lorentzGrad_gaussProductPotential (p : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzGrad gaussProductPotential p = mkSpacetime (spatialProj p) 0 := by
  rw [lorentzGrad_def]
  have hs : (fun y : EuclideanSpace ℝ (Fin n) ↦
      gaussProductPotential (mkSpacetime y (timeCoord p))) = gaussSpacePotential := by ext y; simp
  have ht : (fun s : ℝ ↦ gaussProductPotential (mkSpacetime (spatialProj p) s)) =
      fun _ ↦ gaussSpacePotential (spatialProj p) := by ext s; simp
  rw [hs, ht, gradient_gaussSpacePotential, deriv_const, neg_zero]

/-- Pairing $\langle \nabla^L f(X_u(x)), N(x)\rangle = \langle x, \frac{\nabla u(x)}
{\sqrt{1 - \|\nabla u(x)\|^2}}\rangle$ in $\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem lorentzInner_lorentzGrad_gaussProductPotential_graphTimelikeNormal
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzInner (lorentzGrad gaussProductPotential (TauCeti.graphImmersion u x))
        (graphTimelikeNormal u x) = ⟪x, lorentzGraphFlux u x⟫_ℝ := by
  rw [lorentzGrad_gaussProductPotential, spatialProj_graphImmersion,
    graphTimelikeNormal_eq_mkSpacetime, lorentzInner_mkSpacetime, zero_mul, sub_zero]

/-- PDE characterization of entire $f$-maximal graphs in $\mathbb{G}^n \times \mathbb{R}_1$:
$\|\nabla u\| < 1$ and $\mathrm{div}_{\mathbb{R}^n}(\nabla u / \sqrt{1 - \|\nabla u\|^2})(x) =
\langle x, \nabla u(x) / \sqrt{1 - \|\nabla u(x)\|^2}\rangle$. -/
theorem isFMaximalGraph_gaussProduct_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFMaximalGraph gaussProductPotential u ↔
      IsSpacelikeGraph u ∧
        ∀ x, euclideanDiv (lorentzGraphFlux u) x = ⟪x, lorentzGraphFlux u x⟫_ℝ := by
  simp only [isFMaximalGraph_iff,
    lorentzInner_lorentzGrad_gaussProductPotential_graphTimelikeNormal, sub_eq_zero]

/-- Divergence-free weighted flux identity: for a $C^2$ entire $f$-maximal graph in
$\mathbb{G}^n \times \mathbb{R}_1$,
$\mathrm{div}_{\mathbb{R}^n}\!\left(e^{-f(x)} \frac{\nabla u(x)}
{\sqrt{1 - \|\nabla u(x)\|^2}}\right) = 0$ everywhere on $\mathbb{R}^n$. -/
theorem euclideanDiv_weightedLorentzGraphFlux_eq_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv (fun y ↦ Real.exp (-gaussSpacePotential y) • lorentzGraphFlux u y) x = 0 := by
  rcases isFMaximalGraph_gaussProduct_iff.mp hmax with ⟨hsp, hpde⟩
  have hexp_fd : HasFDerivAt (fun y ↦ Real.exp (-gaussSpacePotential y))
      ((-Real.exp (-gaussSpacePotential x)) • innerSL ℝ x) x := by
    refine ((Real.hasDerivAt_exp (-gaussSpacePotential x)).comp_hasFDerivAt x
      (hasFDerivAt_gaussSpacePotential x).fun_neg).congr_fderiv ?_; ext v; simp [smul_eq_mul]
  have hgrad_exp : ∇ (fun y ↦ Real.exp (-gaussSpacePotential y)) x =
      (-Real.exp (-gaussSpacePotential x)) • x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hexp_fd.fderiv, smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
  have hflux_diff : DifferentiableAt ℝ (lorentzGraphFlux u) x :=
    (contDiffAt_lorentzGraphFlux hu.contDiffAt (hsp x)).differentiableAt (by simp)
  rw [euclideanDiv_smul hexp_fd.differentiableAt hflux_diff, hgrad_exp, real_inner_smul_left,
    hpde x]; ring

private theorem gradient_add_const_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    ∇ (fun y ↦ u y + c) = ∇ u := by
  ext y i
  change ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (fun z ↦ u z + c) y)) i =
    ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u y)) i
  rw [fderiv_add_const]

/-- Vertical translation invariance of `fVolumeGraphOn` in $\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem fVolumeGraphOn_gaussProduct_add_const (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    fVolumeGraphOn gaussProductPotential U (fun x ↦ u x + c) =
      fVolumeGraphOn gaussProductPotential U u := by
  simp only [fVolumeGraphOn_def, gaussProductPotential_apply, spatialProj_graphImmersion,
    lorentzGraphFactor_apply, gradient_add_const_eq]
/-- Vertical translation invariance of `fVolumeGraph` in $\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem fVolumeGraph_gaussProduct_add_const (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    fVolumeGraph gaussProductPotential (fun x ↦ u x + c) =
      fVolumeGraph gaussProductPotential u := by
  rw [fVolumeGraph_eq_on_univ, fVolumeGraph_eq_on_univ, fVolumeGraphOn_gaussProduct_add_const]
/-- Vertical translation invariance of `IsFMaximalGraph` in $\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem isFMaximalGraph_gaussProduct_add_const_iff (u : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    IsFMaximalGraph gaussProductPotential (fun x ↦ u x + c) ↔
      IsFMaximalGraph gaussProductPotential u := by
  have hflux : lorentzGraphFlux (fun x ↦ u x + c) = lorentzGraphFlux u := by
    ext x i; simp [lorentzGraphFactor_apply]
  rw [isFMaximalGraph_gaussProduct_iff, isFMaximalGraph_gaussProduct_iff, isSpacelikeGraph_iff,
    isSpacelikeGraph_iff]; simp only [gradient_add_const_eq, hflux]
/-- Every constant height function defines an entire $f$-maximal graph in
$\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem isFMaximalGraph_gaussProduct_const (c : ℝ) :
    IsFMaximalGraph gaussProductPotential (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  rw [isFMaximalGraph_gaussProduct_iff]
  have hflux : lorentzGraphFlux (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
    ext x i; simp [gradient_fun_const]
  refine ⟨fun x ↦ by simp [gradient_fun_const], fun x ↦ ?_⟩; rw [hflux]; simp [euclideanDiv_def]

end WeightedLorentzianGraphs

/-! ### Non-planar entire $f$-maximal graph $\Sigma_0$ -/

section SigmaZeroExample
variable {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))

private noncomputable def sigmaZeroIntegrand (τ : ℝ) : ℝ :=
  √(Real.exp (τ ^ 2) / (1 + Real.exp (τ ^ 2)))

private theorem contDiff_sigmaZeroIntegrand : ContDiff ℝ (⊤ : ℕ∞) sigmaZeroIntegrand := by
  refine contDiff_iff_contDiffAt.mpr fun τ ↦ ?_
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.exp (s ^ 2)) τ :=
    (Real.contDiff_exp.comp (contDiff_id.pow 2)).contDiffAt
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ 1 + Real.exp (s ^ 2)) τ :=
    contDiffAt_const.add hexp
  have hqpos : 0 < Real.exp (τ ^ 2) / (1 + Real.exp (τ ^ 2)) := by positivity
  exact (hexp.div hden (by positivity)).sqrt hqpos.ne'

private theorem hasDerivAt_integral_sigmaZeroIntegrand (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, sigmaZeroIntegrand τ)
      (sigmaZeroIntegrand s) s := by
  have hcont : Continuous sigmaZeroIntegrand := contDiff_sigmaZeroIntegrand.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Height function $u(x) = \int_0^{x_1} \sqrt{\frac{e^{\tau^2}}{1 + e^{\tau^2}}}\,d\tau$ defining
the non-planar entire $f$-maximal graph $\Sigma_0$ over $\mathbb{G}^n$ ($n > 0$). -/
noncomputable def sigmaZeroFun : ℝ :=
  ∫ τ in (0 : ℝ)..(x ⟨0, hn⟩), √(Real.exp (τ ^ 2) / (1 + Real.exp (τ ^ 2)))
/-- Unfolding identity for `sigmaZeroFun` as a function on $\mathbb{R}^n$. -/
theorem sigmaZeroFun_def : sigmaZeroFun hn =
    fun x ↦ ∫ τ in (0 : ℝ)..(x ⟨0, hn⟩), √(Real.exp (τ ^ 2) / (1 + Real.exp (τ ^ 2))) := by rfl
/-- Pointwise evaluation of `sigmaZeroFun`. -/
@[simp, grind =] theorem sigmaZeroFun_apply : sigmaZeroFun hn x =
    ∫ τ in (0 : ℝ)..(x ⟨0, hn⟩), √(Real.exp (τ ^ 2) / (1 + Real.exp (τ ^ 2))) := by rfl

/-- `sigmaZeroFun hn` is $C^\infty$ smooth on $\mathbb{R}^n$. -/
theorem contDiff_sigmaZeroFun : ContDiff ℝ (⊤ : ℕ∞) (sigmaZeroFun hn) := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, sigmaZeroIntegrand τ
  let pr₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hderiv : deriv Φ = sigmaZeroIntegrand :=
    funext fun s ↦ (hasDerivAt_integral_sigmaZeroIntegrand s).deriv
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun s ↦ (hasDerivAt_integral_sigmaZeroIntegrand s).differentiableAt,
      contDiff_sigmaZeroIntegrand⟩
  exact hΦ.comp pr₀.contDiff
/-- `sigmaZeroFun hn` is $C^2$ smooth on $\mathbb{R}^n$. -/
theorem contDiff_two_sigmaZeroFun : ContDiff ℝ 2 (sigmaZeroFun hn) :=
  (contDiff_sigmaZeroFun hn).of_le (by simp)

/-- Explicit gradient formula $\nabla u(x) = \sqrt{\frac{e^{x_1^2}}{1 + e^{x_1^2}}}\,\mathbf{e}_1$
for `sigmaZeroFun hn`. -/
theorem gradient_sigmaZeroFun : ∇ (sigmaZeroFun hn) x =
    √(Real.exp ((x ⟨0, hn⟩) ^ 2) / (1 + Real.exp ((x ⟨0, hn⟩) ^ 2))) •
      EuclideanSpace.single ⟨0, hn⟩ 1 := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, sigmaZeroIntegrand τ
  let pr₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hfd : HasFDerivAt (Φ ∘ pr₀) (sigmaZeroIntegrand (x ⟨0, hn⟩) • pr₀) x :=
    (hasDerivAt_integral_sigmaZeroIntegrand (x ⟨0, hn⟩)).comp_hasFDerivAt x pr₀.hasFDerivAt
  have heq : sigmaZeroFun hn = Φ ∘ pr₀ := by rfl
  rw [heq]; refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [sigmaZeroIntegrand, pr₀]

/-- Identity $1 - \|\nabla u(x)\|^2 = \frac{1}{1 + e^{x_1^2}}$ for `sigmaZeroFun hn`. -/
theorem one_sub_norm_grad_sq_sigmaZeroFun :
    1 - ‖∇ (sigmaZeroFun hn) x‖ ^ 2 = 1 / (1 + Real.exp ((x ⟨0, hn⟩) ^ 2)) := by
  set t := x ⟨0, hn⟩
  have hpos : 0 < 1 + Real.exp (t ^ 2) := by positivity
  have hqnonneg : 0 ≤ Real.exp (t ^ 2) / (1 + Real.exp ((x ⟨0, hn⟩) ^ 2)) := by positivity
  rw [gradient_sigmaZeroFun, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hqnonneg, PiLp.norm_single, norm_one, one_pow, mul_one]
  field_simp [hpos.ne']; ring

/-- The entire graph $\Sigma_0$ of `sigmaZeroFun hn` is spacelike. -/
theorem isSpacelikeGraph_sigmaZeroFun : IsSpacelikeGraph (sigmaZeroFun hn) := by
  intro y
  have hpos : 0 < 1 - ‖∇ (sigmaZeroFun hn) y‖ ^ 2 := by
    rw [one_sub_norm_grad_sq_sigmaZeroFun]; positivity
  have : ‖∇ (sigmaZeroFun hn) y‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (∇ (sigmaZeroFun hn) y)]

/-- Explicit flux formula $\frac{\nabla u(x)}{\sqrt{1 - \|\nabla u(x)\|^2}} =
e^{x_1^2 / 2}\,\mathbf{e}_1$ for `sigmaZeroFun hn`. -/
theorem lorentzGraphFlux_sigmaZeroFun : lorentzGraphFlux (sigmaZeroFun hn) x =
    Real.exp ((x ⟨0, hn⟩) ^ 2 / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 := by
  set t := x ⟨0, hn⟩
  have hden : 0 < 1 + Real.exp (t ^ 2) := by positivity
  have hsd : √(1 + Real.exp (t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have hexp_sqrt : √(Real.exp (t ^ 2)) = Real.exp (t ^ 2 / 2) := by
    have hsq : Real.exp (t ^ 2) = Real.exp (t ^ 2 / 2) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [lorentzGraphFlux_def, lorentzGraphFactor_apply, one_sub_norm_grad_sq_sigmaZeroFun,
    gradient_sigmaZeroFun, smul_smul, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_div (Real.exp_pos _).le, hexp_sqrt]
  congr 1; field_simp [hsd]

/-- Explicit future-directed unit timelike normal of $\Sigma_0$:
$N(x) = (e^{x_1^2 / 2}\mathbf{e}_1, \sqrt{1 + e^{x_1^2}})$. -/
theorem graphTimelikeNormal_sigmaZeroFun : graphTimelikeNormal (sigmaZeroFun hn) x =
    mkSpacetime (Real.exp ((x ⟨0, hn⟩) ^ 2 / 2) • EuclideanSpace.single ⟨0, hn⟩ 1)
      √(1 + Real.exp ((x ⟨0, hn⟩) ^ 2)) := by
  rw [graphTimelikeNormal_eq_mkSpacetime, lorentzGraphFlux_sigmaZeroFun, lorentzGraphFactor_apply,
    one_sub_norm_grad_sq_sigmaZeroFun, one_div, Real.sqrt_inv (1 + Real.exp ((x ⟨0, hn⟩) ^ 2)),
    inv_inv]

/-- Explicit mean curvature $H(x) = -\frac{x_1 e^{x_1^2 / 2}}{n}$ of $\Sigma_0$. -/
theorem lorentzGraphMeanCurvature_sigmaZeroFun : lorentzGraphMeanCurvature (sigmaZeroFun hn) x =
    -(x ⟨0, hn⟩ * Real.exp ((x ⟨0, hn⟩) ^ 2 / 2)) / (n : ℝ) := by
  have hdiv : euclideanDiv (lorentzGraphFlux (sigmaZeroFun hn)) x =
      x ⟨0, hn⟩ * Real.exp ((x ⟨0, hn⟩) ^ 2 / 2) := by
    rw [euclideanDiv_def, Finset.sum_eq_single ⟨0, hn⟩]
    · have h0 : (fun y ↦ lorentzGraphFlux (sigmaZeroFun hn) y ⟨0, hn⟩) =
          Real.exp ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ (y ⟨0, hn⟩) ^ 2 / 2 := by
        ext y; simp [lorentzGraphFlux_sigmaZeroFun]
      rw [h0]
      let pr₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, hn⟩) pr₀ x := pr₀.hasFDerivAt
      have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y ⟨0, hn⟩) ^ 2 / 2)
          (x ⟨0, hn⟩ • pr₀) x :=
        ((hp.fun_mul hp).const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv
          (by
            ext v
            change _ * (x ⟨0, hn⟩ * v ⟨0, hn⟩ + x ⟨0, hn⟩ * v ⟨0, hn⟩) = x ⟨0, hn⟩ * v ⟨0, hn⟩
            ring)
      have hexp := (Real.hasDerivAt_exp ((x ⟨0, hn⟩) ^ 2 / 2)).comp_hasFDerivAt x harg
      rw [hexp.fderiv]; simp [pr₀]; ring
    · intro i _ hi
      have hzero : (fun y ↦ lorentzGraphFlux (sigmaZeroFun hn) y i) = fun _ ↦ 0 := by
        ext y; simp [lorentzGraphFlux_sigmaZeroFun, hi]
      rw [hzero, fderiv_const_apply (0 : ℝ)]; simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [lorentzGraphMeanCurvature_def, hdiv]; ring

/-- Pairing $\langle \nabla^L f(X_u(x)), N(x)\rangle = x_1 e^{x_1^2 / 2}$ along $\Sigma_0$ in
$\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem lorentzInner_grad_gaussProduct_sigmaZeroFun :
    lorentzInner (lorentzGrad gaussProductPotential
        (TauCeti.graphImmersion (sigmaZeroFun hn) x))
      (graphTimelikeNormal (sigmaZeroFun hn) x) =
      x ⟨0, hn⟩ * Real.exp ((x ⟨0, hn⟩) ^ 2 / 2) := by
  rw [lorentzInner_lorentzGrad_gaussProductPotential_graphTimelikeNormal,
    lorentzGraphFlux_sigmaZeroFun, real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

/-- Vanishing of the weighted $f$-mean curvature $H_f = 0$ of $\Sigma_0$ in
$\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem fMeanCurvature_sigmaZeroFun_eq_zero :
    fMeanCurvature gaussProductPotential (sigmaZeroFun hn) x = 0 := by
  rw [fMeanCurvature_def, lorentzGraphMeanCurvature_sigmaZeroFun,
    lorentzInner_grad_gaussProduct_sigmaZeroFun]; ring

/-- **First Main Result**: the entire graph $\Sigma_0$ of `sigmaZeroFun hn` is $f$-maximal in
$\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem isFMaximalGraph_sigmaZeroFun : IsFMaximalGraph gaussProductPotential (sigmaZeroFun hn) := by
  rw [isFMaximalGraph_iff_fMeanCurvature_eq_zero hn]
  exact ⟨isSpacelikeGraph_sigmaZeroFun hn, fMeanCurvature_sigmaZeroFun_eq_zero hn⟩

/-- **Non-planarity of $\Sigma_0$**: `sigmaZeroFun hn` is not an affine height function. -/
theorem not_isAffineGraphFun_sigmaZeroFun : ¬ TauCeti.IsAffineGraphFun (sigmaZeroFun hn) := by
  intro haff
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hgrad := haff.gradient_eq_origin e₀
  have h0 := one_sub_norm_grad_sq_sigmaZeroFun hn 0
  have h1 := one_sub_norm_grad_sq_sigmaZeroFun hn e₀
  rw [hgrad] at h1
  have he₀ : e₀ ⟨0, hn⟩ = 1 := by simp [e₀]
  simp only [PiLp.zero_apply, zero_pow two_ne_zero, Real.exp_zero, he₀, one_pow] at h0 h1
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have heq : (1 : ℝ) / (1 + 1) = 1 / (1 + Real.exp 1) := h0.symm.trans h1
  have hpos : (0 : ℝ) < 1 + Real.exp 1 := by positivity
  have : 1 + Real.exp 1 = 2 := by field_simp [hpos.ne'] at heq; linarith
  linarith

/-- Along the first coordinate axis $s \mapsto s \mathbf{e}_1$, the gradient norm
$\|\nabla u(s \mathbf{e}_1)\|$ of `sigmaZeroFun hn` converges to $1$ as $s \to +\infty$. -/
theorem tendsto_norm_grad_sigmaZeroFun_firstAxis :
    Tendsto (fun s : ℝ ↦ ‖∇ (sigmaZeroFun hn) (s • EuclideanSpace.single ⟨0, hn⟩ 1)‖)
      atTop (nhds 1) := by
  have hfun : (fun s : ℝ ↦ ‖∇ (sigmaZeroFun hn) (s • EuclideanSpace.single ⟨0, hn⟩ 1)‖) =
      fun s : ℝ ↦ √(1 - (1 + Real.exp (s ^ 2))⁻¹) := by
    ext s
    have h1 := one_sub_norm_grad_sq_sigmaZeroFun hn (s • EuclideanSpace.single ⟨0, hn⟩ 1)
    have hs : (s • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⟨0, hn⟩ = s := by simp
    rw [hs, one_div] at h1
    have hsq : ‖∇ (sigmaZeroFun hn) (s • EuclideanSpace.single ⟨0, hn⟩ 1)‖ ^ 2 =
        1 - (1 + Real.exp (s ^ 2))⁻¹ := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  have hexp : Tendsto (fun s : ℝ ↦ 1 + Real.exp (s ^ 2)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop two_ne_zero))
  have hinv : Tendsto (fun s : ℝ ↦ (1 + Real.exp (s ^ 2))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hexp
  have hsub : Tendsto (fun s : ℝ ↦ 1 - (1 + Real.exp (s ^ 2))⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hsqrt : Tendsto (fun s : ℝ ↦ √(1 - (1 + Real.exp (s ^ 2))⁻¹)) atTop (nhds √1) :=
    (Real.continuous_sqrt.tendsto 1).comp hsub
  simpa using hsqrt

end SigmaZeroExample

end Papers.arxiv_1512_05129
