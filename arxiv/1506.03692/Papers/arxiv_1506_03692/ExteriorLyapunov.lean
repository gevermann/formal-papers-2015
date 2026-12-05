module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Compound
public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_1506_03692.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Data.Sym.Basic

/-!
# Exterior-Power Cocycles, Singular-Value Norms, and Spectral Radius Formulas

Supporting exterior-algebraic and spectral machinery for Section 6 (lines 381–470) of
`arXiv:1506.03692v1` (*Some monoids of Pisot matrices* by Artur Avila and Vincent Delecroix):
1. **Euclidean Transpose and Exterior-Power Cocycles**: `glIntTransposeEuclideanEquiv`,
   `continuousLinearEquivExteriorPower`, and `exteriorPowerCocycle`, bridging `matCocycle A n x`
   to `operatorCocycle (shift α) (exteriorPowerCocycle A k) n x`, together with Hilbert adjoint
   invariance `‖⋀^k T†‖ = ‖⋀^k T‖`.
2. **SVD Norm Identity**: `norm_exteriorPower_map_eq_prod_singularValues`, proving
   `‖⋀^k T‖₂ = ∏ j : Fin k, T.singularValues j` for `k ≤ d` via
   `LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp`.
3. **Norm Equivalence & Lemma 6 Wedge-2 Bound**: explicit `√d` equivalence between `L^∞` and
   `EuclideanSpace` `L^2` operator norms, and `norm_exteriorPower_two_le_mul_dualHyperplaneNorm`
   giving `‖⋀^2 B‖₂ ≤ √(d.choose 2) * √d * ‖B‖₂ * dualHyperplaneNorm B v`.
4. **Complex Triangularization & Exterior Gelfand Radius**: `exists_basis_isUpperTriangular`,
   `mem_spectrum_compound_of_isUpperTriangular`, `sortedEigenvalues`, and
   `gelfandRadius_exteriorPower_map` relating `gelfandRadius (⋀^k M)` to the top `k` complex
   eigenvalue moduli of `M`.

## Main declarations

* `glIntTransposeEuclideanEquiv`, `operatorCocycle_glIntTransposeEuclideanEquiv`,
  `continuousLinearEquivExteriorPower`, `exteriorPowerCocycle`,
  `operatorCocycle_exteriorPowerCocycle`, `norm_exteriorPower_map_adjoint`,
  `norm_exteriorPower_map_transpose`, `logOperatorCocycle_exteriorPowerCocycle`.
* `norm_exteriorPower_map_eq_prod_singularValues`, `norm_exteriorPower_map_one_eq`,
  `norm_exteriorPower_map_le_opNorm_pow`, `norm_exteriorPower_map_succ_mul_pred_le_sq`.
* `norm_toEuclideanCLM_le_sqrt_mul_linfty`, `linfty_opNorm_le_sqrt_mul_toEuclideanCLM`,
  `norm_exteriorPower_two_le_mul_dualHyperplaneNorm`.
* `exists_basis_isUpperTriangular`, `mem_spectrum_compound_of_isUpperTriangular`,
  `sortedEigenvalues`, `gelfandRadius_exteriorPower_map`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 6 (Lemma 6, lines 386–470).
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.Operator RealInnerProductSpace

/-! ### 1. Euclidean transpose and exterior-power cocycles -/

section ExteriorCocycle

private lemma map_intCast_one_mat (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul_mat {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma toEuclideanLin_one (d : ℕ) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) = LinearMap.id := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]; rfl

private lemma toEuclideanLin_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanLin (M * N) = Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- The continuous linear automorphism of `EuclideanSpace ℝ (Fin d)` induced by
`(g : Matrix _ _ ℝ)ᵀ` for `g : GL (Fin d) ℤ`. Because transposition reverses multiplication order,
this aligns with the left-to-right `linearEquivCocycle` convention along `matCocycle`. -/
noncomputable def glIntTransposeEuclideanEquiv {d : ℕ} (g : GL (Fin d) ℤ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { Matrix.toEuclideanLin
      ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ with
    invFun := Matrix.toEuclideanLin
      (((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
    left_inv := fun x ↦ by
      have hmul :
          (((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ *
            ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul,
          mul_inv_cancel, GeneralLinearGroup.coe_one, map_intCast_one_mat, Matrix.transpose_one]
      change (Matrix.toEuclideanLin _ ∘ₗ Matrix.toEuclideanLin _) x = x
      rw [← toEuclideanLin_mul, hmul, toEuclideanLin_one, LinearMap.id_apply]
    right_inv := fun x ↦ by
      have hmul :
          ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ *
            (((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul,
          inv_mul_cancel, GeneralLinearGroup.coe_one, map_intCast_one_mat, Matrix.transpose_one]
      change (Matrix.toEuclideanLin _ ∘ₗ Matrix.toEuclideanLin _) x = x
      rw [← toEuclideanLin_mul, hmul, toEuclideanLin_one, LinearMap.id_apply]
    continuous_toFun := LinearMap.continuous_of_finiteDimensional _
    continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }

theorem glIntTransposeEuclideanEquiv_def {d : ℕ} (g : GL (Fin d) ℤ) :
    (glIntTransposeEuclideanEquiv g :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
        ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
  ext x i; rfl

@[simp] theorem coe_glIntTransposeEuclideanEquiv {d : ℕ} (g : GL (Fin d) ℤ) :
    (glIntTransposeEuclideanEquiv g :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
        ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ :=
  glIntTransposeEuclideanEquiv_def g

@[simp] theorem glIntTransposeEuclideanEquiv_apply {d : ℕ} (g : GL (Fin d) ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    glIntTransposeEuclideanEquiv g x =
      Matrix.toEuclideanLin ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ x := by
  rfl

@[simp] theorem glIntTransposeEuclideanEquiv_symm {d : ℕ} (g : GL (Fin d) ℤ) :
    (glIntTransposeEuclideanEquiv g).symm = glIntTransposeEuclideanEquiv g⁻¹ := by
  ext x i; rfl

@[simp] theorem glIntTransposeEuclideanEquiv_toLinearMap {d : ℕ} (g : GL (Fin d) ℤ) :
    ((glIntTransposeEuclideanEquiv g :
        EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearEquiv :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanLin ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
  rfl

@[simp] theorem glIntTransposeEuclideanEquiv_one (d : ℕ) :
    glIntTransposeEuclideanEquiv (1 : GL (Fin d) ℤ) = ContinuousLinearEquiv.refl ℝ _ := by
  refine ContinuousLinearEquiv.coe_injective ?_
  rw [coe_glIntTransposeEuclideanEquiv, GeneralLinearGroup.coe_one, map_intCast_one_mat,
    Matrix.transpose_one, map_one]
  rfl

theorem glIntTransposeEuclideanEquiv_mul {d : ℕ} (g₁ g₂ : GL (Fin d) ℤ) :
    glIntTransposeEuclideanEquiv (g₁ * g₂) =
      (glIntTransposeEuclideanEquiv g₁).trans (glIntTransposeEuclideanEquiv g₂) := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  rw [ContinuousLinearEquiv.trans_apply, glIntTransposeEuclideanEquiv_apply,
    glIntTransposeEuclideanEquiv_apply, glIntTransposeEuclideanEquiv_apply,
    GeneralLinearGroup.coe_mul, map_intCast_mul_mat, Matrix.transpose_mul, toEuclideanLin_mul,
    LinearMap.comp_apply]

/-- The operator cocycle generated by `glIntTransposeEuclideanEquiv (A (x 0))` under
`TauCeti.Probability.shift α` equals the `toEuclideanCLM` representation of `(matCocycle A n x)ᵀ`.
-/
theorem operatorCocycle_glIntTransposeEuclideanEquiv {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) (n : ℕ) (x : ℕ → α) :
    operatorCocycle (TauCeti.Probability.shift α)
        (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
        ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
  induction n with
  | zero =>
    rw [operatorCocycle_zero, matCocycle_zero, GeneralLinearGroup.coe_one, map_intCast_one_mat,
      Matrix.transpose_one, map_one]; rfl
  | succ n ih =>
    rw [operatorCocycle_succ, ih, matCocycle_succ_right, GeneralLinearGroup.coe_mul,
      map_intCast_mul_mat, Matrix.transpose_mul, map_mul, coe_glIntTransposeEuclideanEquiv,
      TauCeti.Probability.shift_iterate_apply, zero_add]; rfl

/-- Continuous linear equivalence on `⋀[ℝ]^k E` induced by `e : E ≃L[ℝ] E` on a
finite-dimensional real inner product space `E`. -/
noncomputable def continuousLinearEquivExteriorPower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e : E ≃L[ℝ] E) :
    ⋀[ℝ]^k E ≃L[ℝ] ⋀[ℝ]^k E :=
  (e.toLinearEquiv.exteriorPower k).toContinuousLinearEquiv

theorem continuousLinearEquivExteriorPower_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e : E ≃L[ℝ] E) :
    continuousLinearEquivExteriorPower k e =
      (e.toLinearEquiv.exteriorPower k).toContinuousLinearEquiv := by rfl

@[simp] theorem continuousLinearEquivExteriorPower_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e : E ≃L[ℝ] E) (u : ⋀[ℝ]^k E) :
    continuousLinearEquivExteriorPower k e u = exteriorPower.map k (e : E →ₗ[ℝ] E) u := by rfl

@[simp] theorem coe_continuousLinearEquivExteriorPower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e : E ≃L[ℝ] E) :
    (continuousLinearEquivExteriorPower k e : ⋀[ℝ]^k E →L[ℝ] ⋀[ℝ]^k E) =
      (exteriorPower.map k (e : E →ₗ[ℝ] E)).toContinuousLinearMap := by rfl

@[simp] theorem continuousLinearEquivExteriorPower_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e : E ≃L[ℝ] E) :
    (continuousLinearEquivExteriorPower k e).symm =
      continuousLinearEquivExteriorPower k e.symm := by rfl

@[simp] theorem continuousLinearEquivExteriorPower_refl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    continuousLinearEquivExteriorPower k (ContinuousLinearEquiv.refl ℝ E) =
      ContinuousLinearEquiv.refl ℝ (⋀[ℝ]^k E) := by
  refine ContinuousLinearEquiv.ext (funext fun u ↦ ?_)
  rw [continuousLinearEquivExteriorPower_apply]
  change exteriorPower.map k LinearMap.id u = u
  rw [exteriorPower.map_id, LinearMap.id_apply]

@[simp] theorem continuousLinearEquivExteriorPower_trans {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (e₁ e₂ : E ≃L[ℝ] E) :
    continuousLinearEquivExteriorPower k (e₁.trans e₂) =
      (continuousLinearEquivExteriorPower k e₁).trans
        (continuousLinearEquivExteriorPower k e₂) := by
  refine ContinuousLinearEquiv.ext (funext fun u ↦ ?_)
  simp only [ContinuousLinearEquiv.trans_apply, continuousLinearEquivExteriorPower_apply]
  change exteriorPower.map k ((e₂ : E →ₗ[ℝ] E) ∘ₗ (e₁ : E →ₗ[ℝ] E)) u = _
  rw [exteriorPower.map_comp, LinearMap.comp_apply]

/-- The `k`-th exterior-power cocycle on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))` generated by
`(A (x 0))ᵀ`. -/
noncomputable def exteriorPowerCocycle {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ) (k : ℕ) :
    (ℕ → α) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) :=
  fun x ↦ continuousLinearEquivExteriorPower k (glIntTransposeEuclideanEquiv (A (x 0)))

theorem exteriorPowerCocycle_def {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ) (k : ℕ) :
    exteriorPowerCocycle A k =
      fun x ↦ continuousLinearEquivExteriorPower k (glIntTransposeEuclideanEquiv (A (x 0))) := by
  rfl

@[simp] theorem exteriorPowerCocycle_apply {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ) (k : ℕ)
    (x : ℕ → α) :
    exteriorPowerCocycle A k x =
      continuousLinearEquivExteriorPower k (glIntTransposeEuclideanEquiv (A (x 0))) := by
  rfl

theorem linearEquivCocycle_exteriorPowerCocycle {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    (k n : ℕ) (x : ℕ → α) :
    linearEquivCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x =
      continuousLinearEquivExteriorPower k
        (linearEquivCocycle (TauCeti.Probability.shift α)
          (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearEquivCocycle_succ, linearEquivCocycle_succ, ih, exteriorPowerCocycle_apply,
      ← continuousLinearEquivExteriorPower_trans]

theorem operatorCocycle_exteriorPowerCocycle {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    (k n : ℕ) (x : ℕ → α) :
    operatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x =
      (exteriorPower.map k
        (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))ᵀ)).toContinuousLinearMap := by
  rw [operatorCocycle_def, linearEquivCocycle_exteriorPowerCocycle,
    coe_continuousLinearEquivExteriorPower]
  have hL :
      ((linearEquivCocycle (TauCeti.Probability.shift α)
          (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x :
          EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
    have h := congrArg ContinuousLinearMap.toLinearMap
      (operatorCocycle_glIntTransposeEuclideanEquiv A n x)
    rw [operatorCocycle_def, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h
    exact h
  rw [hL]

theorem symm_linearEquivCocycle_exteriorPowerCocycle {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) (k n : ℕ) (x : ℕ → α) :
    ((linearEquivCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x).symm :
        ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) =
      (exteriorPower.map k
        (Matrix.toEuclideanLin
          ((((matCocycle A n x)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))ᵀ)).toContinuousLinearMap := by
  rw [linearEquivCocycle_exteriorPowerCocycle, continuousLinearEquivExteriorPower_symm,
    coe_continuousLinearEquivExteriorPower]
  have hL :
      ((linearEquivCocycle (TauCeti.Probability.shift α)
          (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x).symm :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
          ((((matCocycle A n x)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))ᵀ := by
    have hmul :
        ((((matCocycle A n x)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))ᵀ *
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul,
        mul_inv_cancel, GeneralLinearGroup.coe_one, map_intCast_one_mat, Matrix.transpose_one]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
        ((((matCocycle A n x)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
          (Int.cast : ℤ → ℝ))ᵀ) (f ((linearEquivCocycle (TauCeti.Probability.shift α)
            (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x).symm v)))
      (operatorCocycle_glIntTransposeEuclideanEquiv A n x)
    rw [operatorCocycle_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ← _root_.mul_apply_eq_comp, ← map_mul, hmul,
      map_one, one_apply_eq_self] at h1
    exact h1.symm
  have h2 := congrArg ContinuousLinearMap.toLinearMap hL
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h2
  rw [show (((linearEquivCocycle (TauCeti.Probability.shift α)
        (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x).symm :
        EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ContinuousLinearMap.toLinearMap
        ((linearEquivCocycle (TauCeti.Probability.shift α)
          (fun y ↦ glIntTransposeEuclideanEquiv (A (y 0))) n x).symm :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) from rfl, h2]

/-- Hilbert adjoint of `exteriorPower.map k T`: `(⋀^k T)† = ⋀^k (T†)` on any finite-dimensional
real inner product space. -/
theorem adjoint_exteriorPower_map_toContinuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (T : E →ₗ[ℝ] E) :
    have _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.completeSpace ℝ _
    (exteriorPower.map k T).toContinuousLinearMap.adjoint =
      (exteriorPower.map k (LinearMap.adjoint T)).toContinuousLinearMap := by
  have _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.completeSpace ℝ _
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr ?_).symm
  intro u v
  have hu : u ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  revert v
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro x ⟨a, rfl⟩ w
    have hw : w ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
      rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro y ⟨b, rfl⟩
      simp only [LinearMap.coe_toContinuousLinearMap', exteriorPower.map_apply_ιMulti,
        exteriorPower.inner_ιMulti_ιMulti]
      congr 1
      ext i j
      exact LinearMap.adjoint_inner_left T (b i) (a j)
    · simp
    · intro _ _ _ _ ih₁ ih₂; simp only [map_add, inner_add_right, ih₁, ih₂]
    · intro c _ _ ih; simp only [map_smul, inner_smul_right, ih]
  · simp
  · intro _ _ _ _ ih₁ ih₂ w; simp only [map_add, inner_add_left, ih₁, ih₂]
  · intro c _ _ ih w; simp only [map_smul, inner_smul_left, ih]

/-- Operator norm invariance under Hilbert adjoint on `⋀[ℝ]^k E`. -/
@[simp] theorem norm_exteriorPower_map_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (T : E →ₗ[ℝ] E) :
    ‖(exteriorPower.map k (LinearMap.adjoint T)).toContinuousLinearMap‖ =
      ‖(exteriorPower.map k T).toContinuousLinearMap‖ := by
  have _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.completeSpace ℝ _
  rw [← adjoint_exteriorPower_map_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Operator norm invariance under matrix transposition on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))`. -/
@[simp] theorem norm_exteriorPower_map_transpose {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖(exteriorPower.map k (Matrix.toEuclideanLin Mᵀ)).toContinuousLinearMap‖ =
      ‖(exteriorPower.map k (Matrix.toEuclideanLin M)).toContinuousLinearMap‖ := by
  have hM : Mᵀ = Mᴴ := by ext i j; simp
  rw [hM, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, norm_exteriorPower_map_adjoint]

/-- The log-norm cocycle of `exteriorPowerCocycle A k` equals
`Real.log ‖(exteriorPower.map k (Matrix.toEuclideanLin (matCocycle A n x))).toContinuousLinearMap‖`.
-/
theorem logOperatorCocycle_exteriorPowerCocycle {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    (k n : ℕ) (x : ℕ → α) :
    logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x =
      Real.log ‖(exteriorPower.map k
        (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ)))).toContinuousLinearMap‖ := by
  rw [logOperatorCocycle_def, operatorCocycle_exteriorPowerCocycle,
    norm_exteriorPower_map_transpose]

end ExteriorCocycle

/-! ### 2. Exterior-power isometries and the singular-value norm identity -/

section SingularValueNorm

/-- Any linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E` induces an inner-product-preserving linear
map `exteriorPower.map k U` on `⋀[ℝ]^k E`. -/
theorem inner_exteriorPower_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (U : E ≃ₗᵢ[ℝ] E)
    (u v : ⋀[ℝ]^k E) :
    ⟪exteriorPower.map k (U : E →ₗ[ℝ] E) u, exteriorPower.map k (U : E →ₗ[ℝ] E) v⟫ = ⟪u, v⟫ := by
  have hu : u ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  revert v
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro x ⟨a, rfl⟩ w
    have hw : w ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
      rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro y ⟨b, rfl⟩
      simp only [exteriorPower.map_apply_ιMulti, exteriorPower.inner_ιMulti_ιMulti]
      congr 1
      ext i j
      exact U.inner_map_map (a j) (b i)
    · simp
    · intro _ _ _ _ ih₁ ih₂; simp only [map_add, inner_add_right, ih₁, ih₂]
    · intro c _ _ ih; simp only [map_smul, inner_smul_right, ih]
  · simp
  · intro _ _ _ _ ih₁ ih₂ w; simp only [map_add, inner_add_left, ih₁, ih₂]
  · intro c _ _ ih w; simp only [map_smul, inner_smul_left, ih]

/-- `exteriorPower.map k U` preserves norms on `⋀[ℝ]^k E` for any `U : E ≃ₗᵢ[ℝ] E`. -/
theorem norm_exteriorPower_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (U : E ≃ₗᵢ[ℝ] E) (u : ⋀[ℝ]^k E) :
    ‖exteriorPower.map k (U : E →ₗ[ℝ] E) u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact inner_exteriorPower_map_linearIsometryEquiv k U u u

/-- Pre- and post-composing `T : E →ₗ[ℝ] E` by linear isometry equivalences leaves the operator
norm of `exteriorPower.map k T` unchanged. -/
theorem norm_exteriorPower_map_comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (U V : E ≃ₗᵢ[ℝ] E)
    (T : E →ₗ[ℝ] E) :
    ‖(exteriorPower.map k ((U : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (V : E →ₗ[ℝ] E))).toContinuousLinearMap‖ =
      ‖(exteriorPower.map k T).toContinuousLinearMap‖ := by
  have hmap :
      exteriorPower.map k ((U : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (V : E →ₗ[ℝ] E)) =
        exteriorPower.map k (U : E →ₗ[ℝ] E) ∘ₗ exteriorPower.map k T ∘ₗ
          exteriorPower.map k (V : E →ₗ[ℝ] E) := by
    rw [exteriorPower.map_comp, exteriorPower.map_comp]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (exteriorPower.map k T).toContinuousLinearMap) fun x ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', hmap, LinearMap.comp_apply, LinearMap.comp_apply,
      norm_exteriorPower_map_linearIsometryEquiv k U,
      ← norm_exteriorPower_map_linearIsometryEquiv k V x]
    exact (exteriorPower.map k T).toContinuousLinearMap.le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg
        (exteriorPower.map k ((U : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (V : E →ₗ[ℝ] E))).toContinuousLinearMap)
      fun x ↦ ?_
    let y : ⋀[ℝ]^k E := exteriorPower.map k (V.symm : E →ₗ[ℝ] E) x
    have hy_norm : ‖y‖ = ‖x‖ := norm_exteriorPower_map_linearIsometryEquiv k V.symm x
    have hVy : exteriorPower.map k (V : E →ₗ[ℝ] E) y = x := by
      dsimp only [y]
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
      have hVV : (V : E →ₗ[ℝ] E) ∘ₗ (V.symm : E →ₗ[ℝ] E) = LinearMap.id := by
        ext z; simp
      rw [hVV, exteriorPower.map_id, LinearMap.id_apply]
    have hle :=
      (exteriorPower.map k
        ((U : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (V : E →ₗ[ℝ] E))).toContinuousLinearMap.le_opNorm y
    rw [LinearMap.coe_toContinuousLinearMap', hy_norm] at hle
    conv_lhs at hle =>
      rw [hmap, LinearMap.comp_apply, LinearMap.comp_apply,
        norm_exteriorPower_map_linearIsometryEquiv k U, hVy]
    exact hle

private lemma exteriorPower_map_diagonal_apply_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d k : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (σ : Fin d → ℝ) (s : Set.powersetCard (Fin d) k) :
    exteriorPower.map k (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal σ))
        ((b.exteriorPower k) s) =
      (∏ j : Fin k, σ (Set.powersetCard.ofFinEmbEquiv.symm s j)) • ((b.exteriorPower k) s) := by
  let α : Fin k ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
  have hbasis : (b.exteriorPower k) s = exteriorPower.ιMulti ℝ k (fun j ↦ b (α j)) := by
    rw [← (b.exteriorPower k).coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply]
    simp only [OrthonormalBasis.coe_toBasis]; rfl
  rw [hbasis, exteriorPower.map_apply_ιMulti]
  have hfun : (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal σ) ∘ fun j ↦ b (α j)) =
      fun j ↦ σ (α j) • b (α j) := funext fun j ↦ Matrix.toLin_diagonal_apply_self b σ (α j)
  rw [hfun, AlternatingMap.map_smul_univ]

private lemma fin_le_orderEmb {d k : ℕ} (α : Fin k ↪o Fin d) (j : Fin k) :
    (j : ℕ) ≤ (α j : ℕ) := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (α ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (α ⟨m + 1, hm⟩ : ℕ) :=
      Fin.lt_def.mp (α.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m)))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) hlt)

/-- For a diagonal operator with nonnegative antitone entries `σ : Fin d → ℝ` in an orthonormal
basis `b` (`k ≤ d`), the `k`-th exterior power has operator norm `∏ j : Fin k, σ j`. -/
theorem norm_exteriorPower_map_toLin_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d k : ℕ} (hk : k ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ E) {σ : Fin d → ℝ} (hσ_nonneg : ∀ i, 0 ≤ σ i)
    (hσ_anti : Antitone σ) :
    ‖(exteriorPower.map k
        (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal σ))).toContinuousLinearMap‖ =
      ∏ j : Fin k, σ (Fin.castLE hk j) := by
  let D := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal σ)
  let bExt := b.exteriorPower k
  let c : Set.powersetCard (Fin d) k → ℝ :=
    fun s ↦ ∏ j : Fin k, σ (Set.powersetCard.ofFinEmbEquiv.symm s j)
  have hc_nonneg : ∀ s, 0 ≤ c s := fun s ↦ Finset.prod_nonneg fun j _ ↦ hσ_nonneg _
  have hc_le : ∀ s, c s ≤ ∏ j : Fin k, σ (Fin.castLE hk j) := fun s ↦
    Finset.prod_le_prod₀ (fun j _ ↦ hσ_nonneg _) fun j _ ↦
      hσ_anti (Fin.le_def.mpr (fin_le_orderEmb _ j))
  let s₀_fin : Finset (Fin d) := Finset.univ.image (Fin.castLE hk)
  have hs₀_card : s₀_fin.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  let s₀ : Set.powersetCard (Fin d) k := ⟨s₀_fin, hs₀_card⟩
  have hs₀_emb : ∀ j : Fin k, Set.powersetCard.ofFinEmbEquiv.symm s₀ j = Fin.castLE hk j := by
    have huniq := Finset.orderEmbOfFin_unique hs₀_card (f := Fin.castLE hk)
      (fun j ↦ Finset.mem_image_of_mem (Fin.castLE hk) (Finset.mem_univ j)) (fun _ _ h ↦ h)
    intro j
    simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply, s₀] using congrFun huniq.symm j
  have hc_s₀ : c s₀ = ∏ j : Fin k, σ (Fin.castLE hk j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hs₀_emb]
  have hprod_nonneg : 0 ≤ ∏ j : Fin k, σ (Fin.castLE hk j) :=
    Finset.prod_nonneg fun j _ ↦ hσ_nonneg _
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hprod_nonneg fun x ↦ ?_
    have hDx_expand : exteriorPower.map k D x = ∑ s, (c s * (bExt.repr x).ofLp s) • bExt s := by
      conv_lhs => rw [← bExt.sum_repr x, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, exteriorPower_map_diagonal_apply_basis, smul_smul, mul_comm]
    have hnorm_x : ‖x‖ ^ 2 = ∑ s, (bExt.repr x).ofLp s ^ 2 := by
      rw [← bExt.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
    have hnorm_Dx : ‖exteriorPower.map k D x‖ ^ 2 = ∑ s, (c s * (bExt.repr x).ofLp s) ^ 2 := by
      rw [← bExt.repr.norm_map (exteriorPower.map k D x), EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcoord : (bExt.repr (exteriorPower.map k D x)).ofLp s =
          c s * (bExt.repr x).ofLp s := by
        rw [hDx_expand, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
        · rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, bExt.repr_self, EuclideanSpace.single,
            PiLp.single_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, mul_one]
        · intro t _ hts
          rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, bExt.repr_self, EuclideanSpace.single,
            PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hts h.symm).elim,
            smul_eq_mul, mul_zero]
        · simp
      rw [hcoord]
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hprod_nonneg (norm_nonneg x)),
      LinearMap.coe_toContinuousLinearMap', hnorm_Dx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc_nonneg s) (hc_le s) 2) (sq_nonneg _)
  · have hunit : ‖bExt s₀‖ = 1 := bExt.orthonormal.1 s₀
    have hle := (exteriorPower.map k D).toContinuousLinearMap.le_opNorm (bExt s₀)
    rw [LinearMap.coe_toContinuousLinearMap', exteriorPower_map_diagonal_apply_basis,
      norm_smul, hunit, mul_one, mul_one, Real.norm_of_nonneg (hc_nonneg s₀), hc_s₀] at hle
    exact hle

/-- **SVD norm formula for exterior powers**: for any `T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
EuclideanSpace ℝ (Fin d)` and `k ≤ d`, the operator norm of `⋀^k T` equals the product of the
top `k` singular values of `T`. -/
theorem norm_exteriorPower_map_eq_prod_singularValues {d k : ℕ} (hk : k ≤ d)
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(exteriorPower.map k T).toContinuousLinearMap‖ = ∏ j : Fin k, T.singularValues j := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨U, V, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp b
  conv_lhs => rw [hT, norm_exteriorPower_map_comp_linearIsometryEquiv]
  have h1 := norm_exteriorPower_map_toLin_diagonal hk b
    (σ := fun i : Fin d ↦ (T.singularValues i : ℝ))
    (fun i ↦ by simpa [RCLike.ofReal_real_eq_id] using T.singularValues_nonneg i)
    (fun i j hij ↦ by simpa [RCLike.ofReal_real_eq_id] using T.singularValues_antitone hij)
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Fin.val_castLE] using h1

/-- Degree-`0` exterior power norm equals `1` for any `T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem norm_exteriorPower_map_zero_eq {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(exteriorPower.map 0 T).toContinuousLinearMap‖ = 1 := by
  rw [norm_exteriorPower_map_eq_prod_singularValues (Nat.zero_le d)]; simp

/-- Degree-`1` exterior power norm agrees with the Euclidean operator norm for `1 ≤ d`. -/
theorem norm_exteriorPower_map_one_eq {d : ℕ} (hd : 1 ≤ d)
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(exteriorPower.map 1 T).toContinuousLinearMap‖ = ‖T.toContinuousLinearMap‖ := by
  rw [norm_exteriorPower_map_eq_prod_singularValues hd]
  simp only [Fin.prod_univ_one, Fin.val_zero]
  refine le_antisymm ?_ ?_
  · have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    have h := T.toContinuousLinearMap.le_opNorm (T.rightSingularBasis ⟨0, hfin⟩)
    rw [LinearMap.coe_toContinuousLinearMap', T.norm_apply_rightSingularBasis,
      OrthonormalBasis.norm_eq_one, mul_one] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg 0) fun x ↦ ?_
    let b := T.rightSingularBasis
    have hsq_sum : ‖T x‖ ^ 2 ≤ (T.singularValues 0 * ‖x‖) ^ 2 := by
      have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
          (b.repr x).ofLp i ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
      have hTx_eq : T x = ∑ i, (b.repr x).ofLp i • T (b i) := by
        conv_lhs => rw [← b.sum_repr x, map_sum]
        simp [map_smul]
      have hTx_inner : ∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
          i ≠ j → ⟪T (b i), T (b j)⟫ = 0 := fun i j hij ↦ by
        rw [T.inner_apply_rightSingularBasis, orthonormal_iff_ite.mp b.orthonormal i j]
        simp only [hij, ↓reduceIte, mul_zero]
      have hTx_sq : ‖T x‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
            (T.singularValues i * (b.repr x).ofLp i) ^ 2 := by
        rw [hTx_eq, ← real_inner_self_eq_norm_sq, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_inner, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            T.norm_apply_rightSingularBasis]
          ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, hTx_inner j i hji, mul_zero, mul_zero]
        · simp
      rw [hTx_sq, mul_pow, hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (Nat.zero_le _)) 2)
        (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg 0) (norm_nonneg x))).mp
      hsq_sum

/-- Submultiplicative degree bound `‖⋀^k T‖₂ ≤ ‖T‖₂ ^ k` for `k ≤ d`. -/
theorem norm_exteriorPower_map_le_opNorm_pow {d k : ℕ} (hk : k ≤ d)
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(exteriorPower.map k T).toContinuousLinearMap‖ ≤ ‖T.toContinuousLinearMap‖ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hd : 1 ≤ d := (Nat.one_le_iff_ne_zero.mpr hk0).trans hk
    rw [norm_exteriorPower_map_eq_prod_singularValues hk]
    have htop : T.singularValues 0 = ‖T.toContinuousLinearMap‖ := by
      have h1 := norm_exteriorPower_map_one_eq hd T
      rw [norm_exteriorPower_map_eq_prod_singularValues hd] at h1
      simpa using h1
    calc ∏ j : Fin k, T.singularValues j
        ≤ ∏ _j : Fin k, T.singularValues 0 :=
          Finset.prod_le_prod₀ (fun j _ ↦ T.singularValues_nonneg j) fun j _ ↦
            T.singularValues_antitone (Nat.zero_le _)
      _ = ‖T.toContinuousLinearMap‖ ^ k := by simp [htop]

/-- Key log-concavity inequality from singular value monotonicity:
`‖⋀^{k+1} T‖₂ * ‖⋀^{k-1} T‖₂ ≤ ‖⋀^k T‖₂ ^ 2` for `1 ≤ k` and `k + 1 ≤ d`. -/
theorem norm_exteriorPower_map_succ_mul_pred_le_sq {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 1 ≤ d)
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(exteriorPower.map (k + 1) T).toContinuousLinearMap‖ *
        ‖(exteriorPower.map (k - 1) T).toContinuousLinearMap‖ ≤
      ‖(exteriorPower.map k T).toContinuousLinearMap‖ ^ 2 := by
  rw [norm_exteriorPower_map_eq_prod_singularValues hkd,
    norm_exteriorPower_map_eq_prod_singularValues (by omega),
    norm_exteriorPower_map_eq_prod_singularValues (by omega)]
  have hk_eq : k = (k - 1) + 1 := by omega
  have hprod_k : ∏ j : Fin k, T.singularValues j =
      (∏ j : Fin (k - 1), T.singularValues j) * T.singularValues (k - 1) := by
    conv_lhs => rw [hk_eq, Fin.prod_univ_castSucc]
    simp
  have hprod_succ : ∏ j : Fin (k + 1), T.singularValues j =
      (∏ j : Fin k, T.singularValues j) * T.singularValues k := by
    rw [Fin.prod_univ_castSucc]
    simp
  rw [hprod_succ, hprod_k]
  have hanti : T.singularValues k ≤ T.singularValues (k - 1) :=
    T.singularValues_antitone (by omega)
  have hnn1 : 0 ≤ ∏ j : Fin (k - 1), T.singularValues j :=
    Finset.prod_nonneg fun j _ ↦ T.singularValues_nonneg j
  have hnn2 : 0 ≤ T.singularValues (k - 1) := T.singularValues_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hanti (mul_nonneg (mul_nonneg hnn1 hnn2) hnn1)]

end SingularValueNorm

/-! ### 3. Norm equivalence and Lemma 6 exterior-power bound -/

section NormEquivalenceAndWedgeTwo

/-- For any `u : Fin d → ℝ`, the `L^∞` norm is bounded by the `L^2` norm. -/
theorem pi_norm_le_euclideanSpace_norm {d : ℕ} (u : Fin d → ℝ) :
    ‖u‖ ≤ ‖WithLp.toLp 2 u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 u) i

/-- For any `u : Fin d → ℝ`, the `L^2` norm is bounded by `√d * ‖u‖_∞`. -/
theorem euclideanSpace_norm_le_sqrt_mul_pi_norm {d : ℕ} (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 u‖ ≤ √(d : ℝ) * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ((WithLp.toLp 2 u) i) ^ 2
      = ∑ i : Fin d, ‖u i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin d, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = (d : ℝ) * ‖u‖ ^ 2 := by simp

/-- The Euclidean operator norm `‖Matrix.toEuclideanCLM M‖` is at most `√d * ‖M‖_∞`. -/
theorem norm_toEuclideanCLM_le_sqrt_mul_linfty {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ ≤ √(d : ℝ) * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M x‖
      = ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ :=
          congrArg norm (Matrix.toEuclideanCLM_toLp M x.ofLp)
    _ ≤ √(d : ℝ) * ‖M *ᵥ x.ofLp‖ := euclideanSpace_norm_le_sqrt_mul_pi_norm _
    _ ≤ √(d : ℝ) * (‖M‖ * ‖x.ofLp‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec M x.ofLp) (Real.sqrt_nonneg _)
    _ ≤ √(d : ℝ) * (‖M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pi_norm_le_euclideanSpace_norm x.ofLp) (norm_nonneg M))
          (Real.sqrt_nonneg _)
    _ = (√(d : ℝ) * ‖M‖) * ‖x‖ := by ring

/-- The `L^∞` operator norm `‖M‖` is at most `√d * ‖Matrix.toEuclideanCLM M‖`. -/
theorem linfty_opNorm_le_sqrt_mul_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ≤ √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ := by
  rw [linfty_opNorm_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hrow : ∀ i : Fin d, ∑ j : Fin d, |M i j| ≤
        √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ := fun i ↦ by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |M i j|)
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, one_mul, sq_abs] at hcs
      have hrow_sq : ∑ j : Fin d, M i j ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) Mᵀ
            (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) Mᵀ
            (EuclideanSpace.basisFun (Fin d) ℝ i) j = M i j := by
          have h1 := congrFun
            (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) Mᵀ (EuclideanSpace.basisFun (Fin d) ℝ i)) j
          exact h1.trans (by
            simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply, EuclideanSpace.single])
        rw [hcol]
      have hrow_le : √(∑ j : Fin d, M i j ^ 2) ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ := by
        rw [hrow_sq, Real.sqrt_sq (norm_nonneg _)]
        have hMT : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) Mᵀ‖ =
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ := by
          have _ : CompleteSpace (EuclideanSpace ℝ (Fin d)) := FiniteDimensional.completeSpace ℝ _
          have hM : Mᵀ = Mᴴ := by ext a b; simp
          have hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) Mᵀ =
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M).adjoint := by
            rw [hM]; exact map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) M
          rw [hstar, ContinuousLinearMap.adjoint.norm_map]
        have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) Mᵀ).le_opNorm
          (EuclideanSpace.basisFun (Fin d) ℝ i)
        rw [OrthonormalBasis.norm_eq_one, mul_one, hMT] at h1
        exact h1
      exact hcs.trans (mul_le_mul_of_nonneg_left hrow_le (Real.sqrt_nonneg _))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
      Finset.univ_nonempty (fun i ↦ ∑ j : Fin d, ‖M i j‖₊)
    rw [hi₀, NNReal.coe_sum]
    simpa only [coe_nnNorm, Real.norm_eq_abs] using hrow i₀

private lemma norm_ιMulti_two_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a b : E) :
    ‖exteriorPower.ιMulti ℝ 2 ![a, b]‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg b)),
    ← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self]
  simp only [Matrix.det_fin_two, Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
  have hsq : (0 : ℝ) ≤ ⟪a, b⟫ * ⟪b, a⟫ := by rw [real_inner_comm b a]; exact mul_self_nonneg _
  linarith

/-- **Key Lemma 6 wedge-2 bound**: for `1 ≤ d`, `B : Matrix (Fin d) (Fin d) ℝ`, and any nonzero
`v : Fin d → ℝ`, extending `v / ‖v‖₂` to an orthonormal basis whose remaining vectors lie in
`dualHyperplane v` yields
`‖⋀^2 B‖₂ ≤ √(d.choose 2) * √d * ‖B‖₂ * dualHyperplaneNorm B v`. -/
theorem norm_exteriorPower_two_le_mul_dualHyperplaneNorm {d : ℕ} (hd : 1 ≤ d)
    (B : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    ‖(exteriorPower.map 2 B.toEuclideanLin).toContinuousLinearMap‖ ≤
      √(d.choose 2 : ℝ) * √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
        dualHyperplaneNorm B v := by
  let vE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (by simpa [vE] using congrArg WithLp.ofLp h0)
  have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖vE‖⁻¹ • vE
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvE_pos), inv_mul_cancel₀ hvE_pos.ne']
  let i₀ : Fin d := ⟨0, hd⟩
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = i₀ then u₀ else 0
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have hon_s : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict w) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [w, hu₀_norm]
  obtain ⟨e, he₀⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hon_s
  have he₀_eq : e i₀ = u₀ := by simpa [w] using he₀ i₀ (Set.mem_singleton i₀)
  have he_mem : ∀ j : Fin d, j ≠ i₀ → (e j).ofLp ∈ dualHyperplane v := by
    intro j hj; rw [mem_dualHyperplane_iff]
    have horth : ⟪u₀, e j⟫ = 0 := by
      rw [← he₀_eq, orthonormal_iff_ite.mp e.orthonormal i₀ j]; simp only [hj.symm, ↓reduceIte]
    have hinner : ⟪vE, e j⟫ = 0 := by
      rw [show vE = ‖vE‖ • u₀ by simp [u₀, smul_smul, hvE_pos.ne'], inner_smul_left, horth,
        mul_zero]
    rw [← hinner, PiLp.inner_apply]
    simp only [vE, dotProduct, RCLike.inner_apply, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hL_ej : ∀ j : Fin d, j ≠ i₀ →
      ‖B.toEuclideanLin (e j)‖ ≤ √(d : ℝ) * dualHyperplaneNorm B v := by
    intro j hj
    have hpi : ‖(e j).ofLp‖ ≤ 1 :=
      (pi_norm_le_euclideanSpace_norm (e j).ofLp).trans (by
        change ‖e j‖ ≤ 1; rw [e.orthonormal.1 j])
    calc ‖B.toEuclideanLin (e j)‖
        = ‖WithLp.toLp 2 (B *ᵥ (e j).ofLp)‖ := rfl
      _ ≤ √(d : ℝ) * ‖B *ᵥ (e j).ofLp‖ := euclideanSpace_norm_le_sqrt_mul_pi_norm _
      _ ≤ √(d : ℝ) * (dualHyperplaneNorm B v * ‖(e j).ofLp‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_dualHyperplaneNorm (he_mem j hj))
            (Real.sqrt_nonneg _)
      _ ≤ √(d : ℝ) * (dualHyperplaneNorm B v * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpi (dualHyperplaneNorm_nonneg B v)) (Real.sqrt_nonneg _)
      _ = √(d : ℝ) * dualHyperplaneNorm B v := by rw [mul_one]
  let b₂ := e.exteriorPower 2
  have hbasis_bound : ∀ s : Set.powersetCard (Fin d) 2,
      ‖exteriorPower.map 2 B.toEuclideanLin (b₂ s)‖ ≤
        √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
          dualHyperplaneNorm B v := by
    intro s
    let α : Fin 2 ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
    have hlt : α 0 < α 1 := α.strictMono (by decide)
    have hne : α 1 ≠ i₀ := fun h ↦ by
      have h0 : (α 0 : ℕ) < (α 1 : ℕ) := Fin.lt_def.mp hlt
      have h1 : (α 1 : ℕ) = 0 := congrArg Fin.val h
      omega
    have hb_eq : b₂ s = exteriorPower.ιMulti ℝ 2 ![e (α 0), e (α 1)] := by
      dsimp only [b₂]
      rw [← (e.exteriorPower 2).coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.basis_apply]
      change exteriorPower.ιMulti ℝ 2 (fun j : Fin 2 ↦ e.toBasis (α j)) = _
      congr 1; ext j; fin_cases j <;> simp [OrthonormalBasis.coe_toBasis, α]
    have hmap_eq : exteriorPower.map 2 B.toEuclideanLin (b₂ s) =
        exteriorPower.ιMulti ℝ 2 ![B.toEuclideanLin (e (α 0)), B.toEuclideanLin (e (α 1))] := by
      rw [hb_eq, exteriorPower.map_apply_ιMulti]
      have hfun : (B.toEuclideanLin ∘ ![e (α 0), e (α 1)]) =
          ![B.toEuclideanLin (e (α 0)), B.toEuclideanLin (e (α 1))] := funext fun j ↦ by
        fin_cases j <;> rfl
      rw [hfun]
    rw [hmap_eq]
    have h0 : ‖B.toEuclideanLin (e (α 0))‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ := by
      have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B).le_opNorm (e (α 0))
      rw [e.orthonormal.1 (α 0), mul_one] at h1; exact h1
    have h2 : ‖exteriorPower.ιMulti ℝ 2
          ![B.toEuclideanLin (e (α 0)), B.toEuclideanLin (e (α 1))]‖ ≤
        ‖B.toEuclideanLin (e (α 0))‖ * ‖B.toEuclideanLin (e (α 1))‖ :=
      norm_ιMulti_two_le (E := EuclideanSpace ℝ (Fin d))
        (B.toEuclideanLin (e (α 0))) (B.toEuclideanLin (e (α 1)))
    calc ‖exteriorPower.ιMulti ℝ 2 ![B.toEuclideanLin (e (α 0)), B.toEuclideanLin (e (α 1))]‖
        ≤ ‖B.toEuclideanLin (e (α 0))‖ * ‖B.toEuclideanLin (e (α 1))‖ := h2
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
            (√(d : ℝ) * dualHyperplaneNorm B v) :=
          mul_le_mul h0 (hL_ej (α 1) hne) (norm_nonneg _) (norm_nonneg _)
      _ = √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
            dualHyperplaneNorm B v := by ring
  have hc_nonneg : 0 ≤ √(d.choose 2 : ℝ) * √(d : ℝ) *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ * dualHyperplaneNorm B v :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))
      (dualHyperplaneNorm_nonneg _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hc_nonneg fun x ↦ ?_
  have hsum_le : ‖exteriorPower.map 2 B.toEuclideanLin x‖ ≤
      ∑ s, ‖(b₂.repr x).ofLp s‖ *
        (√(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
          dualHyperplaneNorm B v) := by
    conv_lhs => rw [← b₂.sum_repr x, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hbasis_bound s) (norm_nonneg _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset (Set.powersetCard (Fin d) 2))
    (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖(b₂.repr x).ofLp s‖)
  have hcard₂ : (Finset.univ : Finset (Set.powersetCard (Fin d) 2)).card = d.choose 2 := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card, Set.powersetCard.card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnorm_sq : ∑ s : Set.powersetCard (Fin d) 2, ‖(b₂.repr x).ofLp s‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← b₂.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp only [one_pow, Finset.sum_const, hcard₂, nsmul_eq_mul, mul_one, hnorm_sq,
    Real.sqrt_sq (norm_nonneg x), one_mul] at hcs
  calc ‖(exteriorPower.map 2 B.toEuclideanLin).toContinuousLinearMap x‖
      = ‖exteriorPower.map 2 B.toEuclideanLin x‖ := rfl
    _ ≤ (∑ s, ‖(b₂.repr x).ofLp s‖) *
          (√(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
            dualHyperplaneNorm B v) := by rw [← Finset.sum_mul] at hsum_le; exact hsum_le
    _ ≤ (√(d.choose 2 : ℝ) * ‖x‖) *
          (√(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
            dualHyperplaneNorm B v) :=
        mul_le_mul_of_nonneg_right hcs
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
            (dualHyperplaneNorm_nonneg _ _))
    _ = √(d.choose 2 : ℝ) * √(d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ *
          dualHyperplaneNorm B v * ‖x‖ := by ring

end NormEquivalenceAndWedgeTwo

/-! ### 4. Complex triangularization, compound spectrum, and Gelfand radius -/

section ExteriorGelfandRadius

/-- Every complex endomorphism on a finite-dimensional `ℂ`-vector space is upper-triangularizable
in some `Fin n`-indexed basis (`n = Module.finrank ℂ V`). -/
theorem exists_basis_isUpperTriangular :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ f : Module.End ℂ V,
      ∃ b : Module.Basis (Fin n) ℂ V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hn f
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hn
    have hli : LinearIndependent ℂ (Fin.elim0 : Fin 0 → V) := linearIndependent_empty_type
    refine ⟨Module.Basis.mk hli (by simp [Subsingleton.elim (⊤ : Submodule ℂ V) ⊥]), ?_⟩
    intro i j _; exact Fin.elim0 i
  | succ n ih =>
    intro V _ _ _ hn f
    have hpos : 0 < Module.finrank ℂ V := by omega
    have _ : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp hpos
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule ℂ V := Submodule.span ℂ {v}
    have hfL : ∀ x ∈ L, f x ∈ L := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hfv, smul_smul]
      exact Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton v))
    let fQ : Module.End ℂ (V ⧸ L) := L.mapQ L f fun x hx ↦ hfL x hx
    have hfinQ : Module.finrank ℂ (V ⧸ L) = n := by
      have hsum := Submodule.finrank_quotient_add_finrank L
      have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      omega
    obtain ⟨bQ, hbQ_tri⟩ := ih hfinQ fQ
    choose w hw using fun i : Fin n ↦ L.mkQ_surjective (bQ i)
    let bVec : Fin (n + 1) → V := Fin.cons v w
    have hb_li : LinearIndependent ℂ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hQ0 : ∑ i : Fin n, c i.succ • bQ i = 0 := by
        have h1 := congrArg L.mkQ hc
        have hv0 : L.mkQ v = 0 :=
          LinearMap.mem_ker.mp (L.ker_mkQ.symm ▸ Submodule.subset_span (Set.mem_singleton v))
        simp only [bVec, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_smul, map_zero, hv0,
          smul_zero, zero_add] at h1
        simp_rw [hw] at h1
        exact h1
      have hc_succ : ∀ i : Fin n, c i.succ = 0 :=
        (Fintype.linearIndependent_iff.mp bQ.linearIndependent) _ hQ0
      have hc0 : c 0 = 0 := by
        simp only [hc_succ, zero_smul, Finset.sum_const_zero, add_zero, bVec,
          Fin.cons_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right hv_ne
      intro j
      refine Fin.cases hc0 hc_succ j
    let b : Module.Basis (Fin (n + 1)) ℂ V :=
      basisOfLinearIndependentOfCardEqFinrank hb_li (by simp [hn])
    have hb_apply : ∀ j : Fin (n + 1), b j = bVec j := fun j ↦ by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨b, fun i j hij ↦ ?_⟩
    cases j using Fin.cases with
    | zero =>
      have hi_ne : i ≠ 0 := hij.ne'
      rw [LinearMap.toMatrix_apply, hb_apply 0, show bVec 0 = v from rfl, hfv, map_smul,
        Finsupp.smul_apply, show v = b 0 from (hb_apply 0).symm, b.repr_self,
        Finsupp.single_eq_of_ne hi_ne, smul_zero]
    | succ j' =>
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ i' =>
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        have hdiff_mem :
            f (w j') - ∑ r : Fin n, (LinearMap.toMatrix bQ bQ fQ) r j' • w r ∈ L := by
          have hker : ∀ y : V, L.mkQ y = 0 → y ∈ L :=
            fun y hy ↦ L.ker_mkQ ▸ LinearMap.mem_ker.mpr hy
          refine hker _ ?_
          rw [map_sub, map_sum]
          have h1 : L.mkQ (f (w j')) = fQ (bQ j') := by rw [← hw j']; rfl
          have h2 : fQ (bQ j') = ∑ r : Fin n, (LinearMap.toMatrix bQ bQ fQ) r j' • bQ r := by
            conv_lhs => rw [← bQ.sum_repr (fQ (bQ j'))]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [LinearMap.toMatrix_apply]
          have h3 : ∑ r : Fin n, L.mkQ ((LinearMap.toMatrix bQ bQ fQ) r j' • w r) =
              ∑ r : Fin n, (LinearMap.toMatrix bQ bQ fQ) r j' • bQ r :=
            Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hw r]
          rw [h1, h2, h3, sub_self]
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hdiff_mem
        have hfw : f (b j'.succ) =
            a • b 0 + ∑ r : Fin n, (LinearMap.toMatrix bQ bQ fQ) r j' • b r.succ := by
          rw [hb_apply j'.succ, show bVec j'.succ = w j' from rfl, ← sub_add_cancel (f (w j'))
            (∑ r : Fin n, (LinearMap.toMatrix bQ bQ fQ) r j' • w r), ← ha, hb_apply 0]
          congr 1
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hb_apply r.succ]; rfl
        rw [LinearMap.toMatrix_apply, hfw, map_add, map_smul, map_sum, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.finsetSum_apply, b.repr_self,
          Finsupp.single_eq_of_ne (Fin.succ_ne_zero i'), smul_zero, zero_add]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, b.repr_self]
        by_cases hri : r = i'
        · have h0 : (LinearMap.toMatrix bQ bQ fQ) r j' = 0 := hri ▸ hbQ_tri hij'
          rw [h0, zero_smul]
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hri (Fin.succ_injective n h).symm), smul_zero]

private lemma compound_entry_eq_zero_of_isUpperTriangular {d k : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular)
    {r c : Fin (d.choose k)}
    (hrc :
      let e := Set.powersetCard.finChooseEquiv d k
      let bSum : Fin (d.choose k) → ℕ := fun u ↦
        ∑ i ∈ ((e.symm u : Set.powersetCard (Fin d) k) : Finset (Fin d)), (i : ℕ)
      bSum c < bSum r ∨ (bSum r = bSum c ∧ r ≠ c)) :
    (Matrix.compound k T) r c = 0 := by
  classical
  let e := Set.powersetCard.finChooseEquiv d k
  let s := e.symm r
  let t := e.symm c
  let α : Fin k ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
  let β : Fin k ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm t
  rw [Matrix.compound_apply]
  change (T.submatrix α β).det = 0
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 : ∏ p : Fin k, T (α (σ p)) (β p) = 0 by simp [h0]
  by_contra hprod
  have hle : ∀ p : Fin k, (α (σ p) : ℕ) ≤ (β p : ℕ) := fun p ↦ by
    have hp : T (α (σ p)) (β p) ≠ 0 :=
      fun hzero ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ p) hzero)
    by_contra hlt; push Not at hlt
    exact hp (hT (Fin.lt_def.mpr hlt))
  have hs : ∑ p : Fin k, (α (σ p) : ℕ) = ∑ i ∈ (s : Finset (Fin d)), (i : ℕ) := by
    rw [Equiv.sum_comp σ (fun p ↦ (α p : ℕ))]
    exact Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s (fun i : Fin d ↦ (i : ℕ))
  have ht : ∑ p : Fin k, (β p : ℕ) = ∑ i ∈ (t : Finset (Fin d)), (i : ℕ) :=
    Set.powersetCard.sum_comp_ofFinEmbEquiv_symm t (fun i : Fin d ↦ (i : ℕ))
  have hsum_le : ∑ p : Fin k, (α (σ p) : ℕ) ≤ ∑ p : Fin k, (β p : ℕ) :=
    Finset.sum_le_sum fun p _ ↦ hle p
  rcases hrc with hlt_sum | ⟨heq_sum, hne⟩
  · change (∑ i ∈ (t : Finset (Fin d)), (i : ℕ)) < ∑ i ∈ (s : Finset (Fin d)), (i : ℕ) at hlt_sum
    omega
  · change (∑ i ∈ (s : Finset (Fin d)), (i : ℕ)) = ∑ i ∈ (t : Finset (Fin d)), (i : ℕ) at heq_sum
    have hsum_eq : ∑ p : Fin k, (α (σ p) : ℕ) = ∑ p : Fin k, (β p : ℕ) := by omega
    have hall_eq : ∀ p : Fin k, α (σ p) = β p := fun p ↦
      Fin.ext <| (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun q _ ↦ hle q)).mp hsum_eq p (Finset.mem_univ p)
    apply e.symm.injective.ne hne
    apply SetLike.ext
    intro x
    rw [← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    change x ∈ Set.range α ↔ x ∈ Set.range β
    simp only [Set.mem_range]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨σ.symm q, by rw [← hall_eq, σ.apply_symm_apply, hq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨σ p, by rw [hall_eq, hp]⟩⟩

/-- Spectrum of `Matrix.compound k T` for an upper-triangular complex matrix `T`: it consists
precisely of all `k`-fold products `∏ i ∈ s, T i i` of diagonal entries. -/
theorem mem_spectrum_compound_of_isUpperTriangular {d k : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (z : ℂ) :
    z ∈ spectrum ℂ (Matrix.compound k T) ↔
      ∃ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k, z = ∏ i ∈ s, T i i := by
  let e := Set.powersetCard.finChooseEquiv d k
  let bSum : Fin (d.choose k) → ℕ := fun r ↦
    ∑ i ∈ ((e.symm r : Set.powersetCard (Fin d) k) : Finset (Fin d)), (i : ℕ)
  let M : Matrix (Fin (d.choose k)) (Fin (d.choose k)) ℂ :=
    z • (1 : Matrix (Fin (d.choose k)) (Fin (d.choose k)) ℂ) - Matrix.compound k T
  have hM_block : M.BlockTriangular bSum := by
    intro r c hrc
    have hne : r ≠ c := fun h ↦ hrc.ne (congrArg bSum h.symm)
    have hsub := compound_entry_eq_zero_of_isUpperTriangular hT (Or.inl hrc)
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, hsub,
      sub_self]
  have hblocks : ∀ a ∈ Finset.univ.image bSum,
      (M.toSquareBlock bSum a).det =
        ∏ r ∈ Finset.univ.filter (fun r : Fin (d.choose k) ↦ bSum r = a), M r r := by
    intro a _
    have hdiag : M.toSquareBlock bSum a =
        Matrix.diagonal (fun u ↦ M u.1 u.1) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp [Matrix.toSquareBlock_def]
      · rw [Matrix.diagonal_apply_ne _ huv]
        change M u.1 v.1 = 0
        have huv1 : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
        have hsub := compound_entry_eq_zero_of_isUpperTriangular hT
          (Or.inr ⟨u.2.trans v.2.symm, huv1⟩)
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv1, smul_zero,
          hsub, sub_self]
    rw [hdiag, Matrix.det_diagonal, ← Finset.prod_subtype
      (Finset.univ.filter fun r ↦ bSum r = a) (fun _ ↦ Finset.mem_filter_univ _)
      (fun r ↦ M r r)]
  have hdet_eq : M.det = ∏ r : Fin (d.choose k), M r r := by
    rw [hM_block.det, Finset.prod_congr rfl hblocks,
      Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_image_of_mem bSum (Finset.mem_univ _))]
  have hdiag_val : ∀ r : Fin (d.choose k),
      (Matrix.compound k T) r r = ∏ i ∈ ((e.symm r : Set.powersetCard (Fin d) k) :
        Finset (Fin d)), T i i := fun r ↦ by
    rw [Matrix.compound_apply]
    let α : Fin k ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm (e.symm r)
    have hup : (T.submatrix α α).IsUpperTriangular := fun i j hij ↦ hT (α.strictMono hij)
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Set.powersetCard.prod_comp_ofFinEmbEquiv_symm (e.symm r) (fun i ↦ T i i)
  have hspec_iff : z ∈ spectrum ℂ (Matrix.compound k T) ↔ M.det = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  rw [hspec_iff, hdet_eq, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    have hz_eq : z = (Matrix.compound k T) r r := sub_eq_zero.mp (by simpa [M] using hr)
    exact ⟨((e.symm r : Set.powersetCard (Fin d) k) : Finset (Fin d)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (e.symm r).2⟩,
      hz_eq.trans (hdiag_val r)⟩
  · rintro ⟨s, hs, rfl⟩
    let s' : Set.powersetCard (Fin d) k := ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
    refine ⟨e s', Finset.mem_univ _, ?_⟩
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hdiag_val (e s'), e.symm_apply_apply s', sub_self]

/-- Canonical `Fin d`-indexed listing of the complex eigenvalues of `M : Matrix (Fin d) (Fin d) ℝ`
(charpoly roots of `M.map Complex.ofReal`), sorted in nonincreasing order of modulus `‖·‖`. -/
noncomputable def sortedEigenvalues {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℂ :=
  fun j ↦
    ((M.map Complex.ofReal).charpoly.roots.toList.mergeSort
      (fun a b ↦ decide (‖b‖ ≤ ‖a‖)))[j.1]'(by
        rw [List.length_mergeSort, Multiset.length_toList,
          ← (IsAlgClosed.splits (M.map Complex.ofReal).charpoly).natDegree_eq_card_roots,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact j.isLt)

theorem sortedEigenvalues_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d)
    (hj : j.1 < ((M.map Complex.ofReal).charpoly.roots.toList.mergeSort
      (fun a b ↦ decide (‖b‖ ≤ ‖a‖))).length) :
    sortedEigenvalues M j =
      ((M.map Complex.ofReal).charpoly.roots.toList.mergeSort
        (fun a b ↦ decide (‖b‖ ≤ ‖a‖)))[j.1]'hj := by
  rfl

theorem coe_ofFn_sortedEigenvalues {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (List.ofFn (sortedEigenvalues M) : Multiset ℂ) = (M.map Complex.ofReal).charpoly.roots := by
  let MC : Matrix (Fin d) (Fin d) ℂ := M.map Complex.ofReal
  let r := fun a b : ℂ ↦ decide (‖b‖ ≤ ‖a‖)
  let L : List ℂ := MC.charpoly.roots.toList.mergeSort r
  have hlen : L.length = d := by
    dsimp only [L]
    rw [List.length_mergeSort, Multiset.length_toList,
      ← (IsAlgClosed.splits MC.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_fin d
  have hofFn : List.ofFn (sortedEigenvalues M) = L :=
    List.ext_getElem (by simp [hlen]) fun i h₁ h₂ ↦ by
      rw [List.getElem_ofFn]
      exact sortedEigenvalues_apply M ⟨i, hlen ▸ h₂⟩ h₂
  rw [hofFn]
  exact (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)

theorem sortedEigenvalues_antitone {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Antitone fun j : Fin d ↦ ‖sortedEigenvalues M j‖ := by
  let MC : Matrix (Fin d) (Fin d) ℂ := M.map Complex.ofReal
  let r : ℂ → ℂ → Bool := fun a b ↦ decide (‖b‖ ≤ ‖a‖)
  have htrans : ∀ a b c : ℂ, r a b = true → r b c = true → r a c = true := by
    intro a b c hab hbc
    simp only [r, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ a b : ℂ, (r a b || r b a) = true := by
    intro a b
    simp only [r, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total ‖b‖ ‖a‖
  have hpair : (MC.charpoly.roots.toList.mergeSort r).Pairwise (fun a b ↦ r a b = true) :=
    List.pairwise_mergeSort htrans htotal _
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hi : i.1 < (MC.charpoly.roots.toList.mergeSort r).length := by
      rw [List.length_mergeSort, Multiset.length_toList,
        ← (IsAlgClosed.splits MC.charpoly).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact i.isLt
    have hj : j.1 < (MC.charpoly.roots.toList.mergeSort r).length := by
      rw [List.length_mergeSort, Multiset.length_toList,
        ← (IsAlgClosed.splits MC.charpoly).natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact j.isLt
    have hstep := decide_eq_true_iff.mp (List.pairwise_iff_getElem.mp hpair i.1 j.1 hi hj hlt)
    dsimp only
    rw [sortedEigenvalues_apply M i hi, sortedEigenvalues_apply M j hj]
    exact hstep

theorem sortedEigenvalues_mem_spectrum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    sortedEigenvalues M j ∈ spectrum ℂ (M.map Complex.ofReal) := by
  have hmem : sortedEigenvalues M j ∈ (List.ofFn (sortedEigenvalues M) : Multiset ℂ) := by
    simp
  rw [coe_ofFn_sortedEigenvalues] at hmem
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots (M.map Complex.ofReal).charpoly_monic.ne_zero).mp hmem)

theorem sortedEigenvalues_ne_zero_of_isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) (j : Fin d) : sortedEigenvalues M j ≠ 0 := by
  intro h0
  have hspec := sortedEigenvalues_mem_spectrum M j
  rw [h0, spectrum.zero_mem_iff] at hspec
  have hMC : IsUnit (M.map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    have hmap : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
    have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by
      rw [hmap]
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom M).symm
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hM))
  exact hspec hMC

private lemma prod_subset_le_prod_sorted {d k : ℕ} (hk : k ≤ d) {a : Fin d → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_anti : Antitone a) (s : Finset (Fin d)) (hs : s.card = k) :
    ∏ i ∈ s, a i ≤ ∏ j : Fin k, a (Fin.castLE hk j) := by
  let α : Fin k ↪o Fin d := s.orderEmbOfFin hs
  have hprod : ∏ i ∈ s, a i = ∏ j : Fin k, a (α j) := by
    conv_lhs => rw [← s.image_orderEmbOfFin_univ hs]
    exact Finset.prod_image fun _ _ _ _ h ↦ α.injective h
  rw [hprod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ ha_nonneg _) fun j _ ↦
    ha_anti (Fin.le_def.mpr (fin_le_orderEmb α j))

private lemma toMatrix_exteriorPower_map_toEuclideanLin {d k : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix
        (((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
          (Set.powersetCard.finChooseEquiv d k)).toBasis
        (((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
          (Set.powersetCard.finChooseEquiv d k)).toBasis
        (exteriorPower.map k M.toEuclideanLin) =
      Matrix.compound k M := by
  ext r c
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  let bExt := ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
    (Set.powersetCard.finChooseEquiv d k)
  let e := Set.powersetCard.finChooseEquiv d k
  have h1 :
      LinearMap.toMatrix bExt.toBasis bExt.toBasis
          (exteriorPower.map k M.toEuclideanLin) r c =
        LinearMap.toMatrix ((bE.toBasis).exteriorPower k) ((bE.toBasis).exteriorPower k)
          (exteriorPower.map k M.toEuclideanLin) (e.symm r) (e.symm c) := by
    simp only [bExt, OrthonormalBasis.reindex_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
      Finsupp.equivMapDomain_apply]
    rfl
  rw [h1, Module.Basis.toMatrix_exteriorPower_map, Matrix.compound_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  have hmat : LinearMap.toMatrix bE.toBasis bE.toBasis M.toEuclideanLin = M := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin bE.toBasis bE.toBasis M
  simp [Matrix.transpose_apply, Matrix.submatrix_apply, hmat]; rfl

private lemma exteriorPower_map_toEuclideanLin_pow {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) :
    (exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap ^ m =
      (exteriorPower.map k (M ^ m).toEuclideanLin).toContinuousLinearMap := by
  induction m with
  | zero =>
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [pow_zero, pow_zero, one_apply_eq_self, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_one, exteriorPower.map_id, LinearMap.id_apply]
  | succ m ih =>
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hp := pow_succ (exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap m
    have hstep := DFunLike.congr_fun ih (exteriorPower.map k M.toEuclideanLin y)
    rw [hp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change ((exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap ^ m)
        (exteriorPower.map k M.toEuclideanLin y) = _
    rw [hstep]
    change (exteriorPower.map k (M ^ m).toEuclideanLin)
        ((exteriorPower.map k M.toEuclideanLin) y) =
      exteriorPower.map k (M ^ (m + 1)).toEuclideanLin y
    rw [pow_succ, toEuclideanLin_mul, exteriorPower.map_comp, LinearMap.comp_apply]

private lemma compound_pow {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    Matrix.compound k (M ^ m) = Matrix.compound k M ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Matrix.compound_one]
  | succ m ih => rw [pow_succ, pow_succ, Matrix.compound_mul, ih]

private lemma norm_exteriorPower_map_pow_eq_compound {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) :
    ‖(exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap ^ m‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (d.choose k)) ((Matrix.compound k M) ^ m)‖ := by
  let bExt : OrthonormalBasis (Fin (d.choose k)) ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
      (Set.powersetCard.finChooseEquiv d k)
  let Ψ : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d.choose k)) :=
    bExt.repr
  have hpow_clm := exteriorPower_map_toEuclideanLin_pow (k := k) M m
  have hm_mat : LinearMap.toMatrix bExt.toBasis bExt.toBasis
      (exteriorPower.map k (M ^ m).toEuclideanLin) = (Matrix.compound k M) ^ m := by
    rw [show bExt = ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
        (Set.powersetCard.finChooseEquiv d k) from rfl,
      toMatrix_exteriorPower_map_toEuclideanLin (M ^ m), compound_pow]
  have hact : ∀ y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)),
      Ψ (exteriorPower.map k (M ^ m).toEuclideanLin y) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (d.choose k))
          ((Matrix.compound k M) ^ m) (Ψ y) := fun y ↦ by
    have h1 := LinearMap.toMatrix_mulVec_repr bExt.toBasis bExt.toBasis
      (exteriorPower.map k (M ^ m).toEuclideanLin) y
    rw [hm_mat] at h1
    ext i
    have h2 := congrFun h1 i
    have hrepr : ∀ z, (bExt.toBasis.repr z : Fin (d.choose k) → ℝ) = (Ψ z).ofLp := fun z ↦ by
      ext j; exact bExt.coe_toBasis_repr_apply z j
    rw [hrepr, hrepr] at h2
    exact h2.symm
  rw [hpow_clm]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (d.choose k))
        ((Matrix.compound k M) ^ m)))
      fun y ↦ by
        rw [LinearMap.coe_toContinuousLinearMap', ← Ψ.norm_map (exteriorPower.map k _ y), hact y,
          ← Ψ.norm_map y]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (d.choose k))
          ((Matrix.compound k M) ^ m)).le_opNorm (Ψ y))
    (ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (exteriorPower.map k (M ^ m).toEuclideanLin).toContinuousLinearMap)
      fun z ↦ by
        have hz := hact (Ψ.symm z)
        rw [Ψ.apply_symm_apply] at hz
        rw [← hz, Ψ.norm_map, ← Ψ.symm.norm_map z]
        exact (exteriorPower.map k (M ^ m).toEuclideanLin).toContinuousLinearMap.le_opNorm _)

private lemma exists_perm_CompoundSpectrum {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ f : Fin d → ℂ,
      (∃ π : Equiv.Perm (Fin d), ∀ i, f (π i) = sortedEigenvalues M i) ∧
      ∀ z : ℂ, z ∈ spectrum ℂ (Matrix.compound k (M.map Complex.ofReal)) ↔
        ∃ s ∈ (Finset.univ : Finset (Fin d)).powersetCard k, z = ∏ i ∈ s, f i := by
  let N := d.choose k
  let MC : Matrix (Fin d) (Fin d) ℂ := M.map Complex.ofReal
  let Cℂ : Matrix (Fin N) (Fin N) ℂ := Matrix.compound k MC
  obtain ⟨b_tri, hb_tri⟩ :=
    exists_basis_isUpperTriangular d (Module.finrank_fin_fun ℂ) (Matrix.toLin' MC)
  let T : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b_tri b_tri (Matrix.toLin' MC)
  let P : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b_tri (Pi.basisFun ℂ (Fin d)) LinearMap.id
  let Q : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) b_tri LinearMap.id
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hMC_eq : MC = P * T * Q := by
    have h1 := LinearMap.toMatrix_comp b_tri b_tri (Pi.basisFun ℂ (Fin d))
      LinearMap.id (Matrix.toLin' MC)
    have h2 := LinearMap.toMatrix_comp (Pi.basisFun ℂ (Fin d)) b_tri (Pi.basisFun ℂ (Fin d))
      (Matrix.toLin' MC) LinearMap.id
    simp only [LinearMap.id_comp, LinearMap.comp_id] at h1 h2
    have hstd : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
        (Matrix.toLin' MC) = MC := by
      rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rw [← hstd, h2, h1]
  have hT_char : T.charpoly = MC.charpoly := by
    rw [← Matrix.charpoly_toLin' MC]
    exact LinearMap.charpoly_toMatrix (Matrix.toLin' MC) b_tri
  have hT_roots : (List.ofFn (fun i ↦ T i i) : Multiset ℂ) = MC.charpoly.roots := by
    rw [← hT_char, Matrix.charpoly_of_isUpperTriangular T hb_tri]
    have hprod_ne : (∏ i : Fin d, (Polynomial.X - Polynomial.C (T i i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (T i i)
    rw [Polynomial.roots_prod _ _ hprod_ne]
    have hbind : (Finset.univ.val.bind fun i : Fin d ↦
        (Polynomial.X - Polynomial.C (T i i)).roots) =
        Finset.univ.val.map (fun i : Fin d ↦ T i i) := by
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [hbind, List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  have hpi : ∃ π : Equiv.Perm (Fin d), ∀ i : Fin d, T (π i) (π i) = sortedEigenvalues M i := by
    have hsym : Sym.ofFn (fun i ↦ T i i) = Sym.ofFn (sortedEigenvalues M) :=
      Sym.coe_injective (by
        simp only [Sym.coe_ofFn]
        exact hT_roots.trans (coe_ofFn_sortedEigenvalues M).symm)
    obtain ⟨π, hπ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
    exact ⟨π, fun i ↦ congrFun hπ i⟩
  have hC_spec : spectrum ℂ Cℂ = spectrum ℂ (Matrix.compound k T) := by
    have hC_conj : Cℂ = Matrix.compound k P * Matrix.compound k T * Matrix.compound k Q := by
      dsimp only [Cℂ]; rw [hMC_eq, Matrix.compound_mul, Matrix.compound_mul]
    have hCPQ : Matrix.compound k P * Matrix.compound k Q = 1 := by
      rw [← Matrix.compound_mul, hPQ, Matrix.compound_one]
    ext z
    have hdet : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - Cℂ).det =
        (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - Matrix.compound k T).det := by
      rw [hC_conj, show algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z -
          Matrix.compound k P * Matrix.compound k T * Matrix.compound k Q =
          Matrix.compound k P * (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z -
            Matrix.compound k T) * Matrix.compound k Q by
          rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hCPQ],
        Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hCPQ, Matrix.det_one,
        one_mul]
    rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_iff_isUnit_det, hdet]
  refine ⟨fun i ↦ T i i, hpi, fun z ↦ ?_⟩
  rw [show Matrix.compound k (M.map Complex.ofReal) = Cℂ from rfl, hC_spec]
  exact mem_spectrum_compound_of_isUpperTriangular hb_tri z

/-- **Periodic-orbit exterior-power Gelfand radius formula**: for `M : Matrix (Fin d) (Fin d) ℝ`
and `k ≤ d`, the Gelfand radius of `⋀^k M` equals the product of the `k` largest complex
eigenvalue moduli of `M`. -/
theorem gelfandRadius_exteriorPower_map {d k : ℕ} (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    gelfandRadius ((exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap) =
      ∏ j : Fin k, ‖sortedEigenvalues M (Fin.castLE hk j)‖ := by
  let N := d.choose k
  have hN_pos : 0 < N := Nat.choose_pos hk
  have _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let Cℝ : Matrix (Fin N) (Fin N) ℝ := Matrix.compound k M
  let Cℂ : Matrix (Fin N) (Fin N) ℂ := Matrix.compound k (M.map Complex.ofReal)
  have hCℂ_eq : Cℂ = Cℝ.map Complex.ofReal := by
    have hmap : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
    have hc : Cℝ.map Complex.ofReal = Cℝ.map Complex.ofRealHom := rfl
    rw [hc]
    simpa [Cℂ, Cℝ, hmap] using (Matrix.map_compound Complex.ofRealHom k M).symm
  have hnormC : ∀ m : ℕ, ‖Cℂ ^ m‖ = ‖Cℝ ^ m‖ := fun m ↦ by
    have hpowC : Cℂ ^ m = (Cℝ ^ m).map Complex.ofReal := by
      rw [hCℂ_eq]
      induction m with
      | zero => ext i j; by_cases h : i = j <;> simp [h]
      | succ m ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
    rw [hpowC, linfty_opNorm_def, linfty_opNorm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hgelf_eq : gelfandRadius ((exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap) =
      gelfandRadius Cℂ := by
    refine le_antisymm
      (gelfandRadius_le_of_norm_pow_le (√(N : ℝ)) fun m ↦ by
        rw [norm_exteriorPower_map_pow_eq_compound M m, hnormC m]
        exact norm_toEuclideanCLM_le_sqrt_mul_linfty _)
      (gelfandRadius_le_of_norm_pow_le (√(N : ℝ)) fun m ↦ by
        rw [norm_exteriorPower_map_pow_eq_compound M m, hnormC m]
        exact linfty_opNorm_le_sqrt_mul_toEuclideanCLM _)
  rw [hgelf_eq]
  have _ : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℂ _
  have hspec_rad : ENNReal.ofReal (gelfandRadius Cℂ) = spectralRadius ℂ Cℂ :=
    (spectrum.spectralRadius_eq_gelfandRadius Cℂ).symm
  obtain ⟨f, ⟨π, hπ⟩, hspec_eq⟩ := exists_perm_CompoundSpectrum (k := k) M
  let prod_top := ∏ j : Fin k, ‖sortedEigenvalues M (Fin.castLE hk j)‖
  have h_le : gelfandRadius Cℂ ≤ prod_top := by
    obtain ⟨z₀, hz₀_spec, hz₀_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius Cℂ
    rw [← hspec_rad] at hz₀_rad
    have hnorm_z₀ : gelfandRadius Cℂ = ‖z₀‖ := by
      have h1 := congrArg ENNReal.toReal hz₀_rad
      simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg Cℂ)] using h1.symm
    rw [hnorm_z₀]
    obtain ⟨s, hs, rfl⟩ := (hspec_eq z₀).mp hz₀_spec
    rw [norm_prod]
    let s' : Finset (Fin d) := s.image π.symm
    have hs' : s'.card = k := by
      rw [Finset.card_image_of_injective _ π.symm.injective, (Finset.mem_powersetCard.mp hs).2]
    have hprod_s : ∏ i ∈ s, ‖f i‖ = ∏ j ∈ s', ‖sortedEigenvalues M j‖ := by
      have himg : s = s'.image π := by
        ext x; simp [s']
      rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ π.injective h)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hπ j]
    rw [hprod_s]
    exact prod_subset_le_prod_sorted hk (fun _ ↦ norm_nonneg _)
      (sortedEigenvalues_antitone M) s' hs'
  have h_ge : prod_top ≤ gelfandRadius Cℂ := by
    let g : Fin k → Fin d := fun j ↦ π (Fin.castLE hk j)
    have hg_inj : Function.Injective g := π.injective.comp (Fin.castLE_injective hk)
    let s₀ : Finset (Fin d) := Finset.univ.image g
    have hs₀ : s₀.card = k := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    let z₀ : ℂ := ∏ i ∈ s₀, f i
    have hz₀_spec : z₀ ∈ spectrum ℂ Cℂ :=
      (hspec_eq z₀).mpr ⟨s₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₀⟩, rfl⟩
    have hz₀_norm : ‖z₀‖ = prod_top := by
      dsimp only [z₀, s₀]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ hg_inj h), norm_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [g, hπ]
    rw [← hz₀_norm]
    have hle_rad : (‖z₀‖₊ : ENNReal) ≤ spectralRadius ℂ Cℂ := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ Cℂ) ↦ (‖z‖₊ : ENNReal)) z₀ hz₀_spec
    rw [← hspec_rad] at hle_rad
    exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg Cℂ)).mp
      (by rwa [← coe_nnNorm, ENNReal.ofReal_coe_nnreal])
  exact le_antisymm h_le h_ge

end ExteriorGelfandRadius

end Papers.arxiv_1506_03692
