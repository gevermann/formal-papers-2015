/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Forward Wavefield Modeling, Helmholtz Operators, and Least-Squares FWI Formulations

Formalization of *Method and Theory — Classic Waveform Inversion* (Eq. (1)–(2)) and the
generalized optimization formulation (*Generalized Formulations*, Eq. (3)) from Stephen Becker,
Lior Horesh, Aleksandr Aravkin, and Sergiy Zhuk,
*General Optimization Framework for Robust and Regularized 3D Full Waveform Inversion*
(`arXiv:1504.04677v1`), together with invertibility and Fréchet sensitivity / adjoint-state
gradient formulas for the discretized acoustic Helmholtz forward operator.
All public declarations live in `namespace Papers.arxiv_1504_04677`.

## Main declarations

* **Linear wave equation & data model**: `IsWaveSolution`, `dataSampleModel`, `forwardDataMap`,
  `isWaveSolution_inv_mul_col`, `existsUnique_isWaveSolution`,
  `forwardDataMap_col_eq_dataSampleModel`.
* **Discretized Helmholtz operators**: `helmholtzMatrix`, `isSymm_helmholtzMatrix`,
  `isUnit_helmholtzMatrix_of_posDef`, `isUnit_helmholtzMatrix_of_coercive`,
  `dampedHelmholtzMatrix`, `isUnit_dampedHelmholtzMatrix`.
* **Frobenius norm & classic LS objective (Eq. (2))**: `frobeniusNormSq`,
  `frobeniusNormSq_eq_norm_sq`, `sqrt_sum_sq_eq_frobeniusNorm`, `classicLSObj`,
  `classicLSObj_eq_zero_iff`.
* **Generalized formulation (Eq. (3))**: `generalizedObj`, `generalizedObj_classicLS_eq`,
  `isMinOn_generalizedObj_classicLS_iff`.
* **Fréchet sensitivity & adjoint-state gradient**: `mulSandwichCLM`, `helmholtzDerivCLM`,
  `frobeniusPairingCLM`, `dotProductCLM`, `adjointStateGrad`, `hasFDerivAt_matrixInv`,
  `fderiv_matrixInv_apply`, `hasFDerivAt_forwardDataMap`, `fderiv_forwardDataMap`,
  `hasFDerivAt_frobeniusNormSq_sub`, `hasFDerivAt_helmholtzMatrix`,
  `hasFDerivAt_classicLSSlice_helmholtz`, `fderiv_classicLSSlice_helmholtz_eq_dotProduct`,
  `hasFDerivAt_classicLSObj_helmholtz`.

## Source correspondence

* `OptimizationFormulations_ext.tex` (`arXiv:1504.04677v1`):
  * *Classic Waveform Inversion*, Eq. (1)–(2) (lines 55–83): `IsWaveSolution`, `dataSampleModel`,
    `forwardDataMap`, `helmholtzMatrix`, `dampedHelmholtzMatrix`, `frobeniusNormSq`,
    `classicLSObj`, invertibility, and Fréchet adjoint-state sensitivity.
  * *Generalized Formulations*, Eq. (3) (lines 90–96): `generalizedObj`,
    `generalizedObj_classicLS_eq`, `isMinOn_generalizedObj_classicLS_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_1504_04677

open Matrix

/-! ### 1. Linear Wave Equation and Forward Data Model -/

section LinearAndData
variable {nu 𝕜 : Type*} [Fintype nu] [NonUnitalNonAssocSemiring 𝕜]

/-- `u` solves the linear wave equation `H *ᵥ u = q` for wave operator `H` and source `q`. -/
@[expose]
def IsWaveSolution (H : Matrix nu nu 𝕜) (u q : nu → 𝕜) : Prop := H *ᵥ u = q

theorem isWaveSolution_def (H : Matrix nu nu 𝕜) (u q : nu → 𝕜) :
    IsWaveSolution H u q = (H *ᵥ u = q) := rfl

@[simp, grind =]
theorem isWaveSolution_iff (H : Matrix nu nu 𝕜) (u q : nu → 𝕜) :
    IsWaveSolution H u q ↔ H *ᵥ u = q := Iff.rfl

/-- Sampled receiver data `d = S *ᵥ u + ε` for sampling `S`, wavefield `u`, and noise `ε`. -/
@[expose]
def dataSampleModel {nr : Type*} (S : Matrix nr nu 𝕜) (u : nu → 𝕜) (ε : nr → 𝕜) : nr → 𝕜 :=
  S *ᵥ u + ε

theorem dataSampleModel_def {nr : Type*} (S : Matrix nr nu 𝕜) (u : nu → 𝕜) (ε : nr → 𝕜) :
    dataSampleModel S u ε = S *ᵥ u + ε := rfl

@[simp, grind =]
theorem dataSampleModel_apply {nr : Type*} (S : Matrix nr nu 𝕜) (u : nu → 𝕜) (ε : nr → 𝕜)
    (i : nr) : dataSampleModel S u ε i = (S *ᵥ u) i + ε i := rfl

end LinearAndData

section WaveSolutions
variable {nu 𝕜 : Type*} [Fintype nu] [DecidableEq nu] [CommRing 𝕜]

/-- Multi-source forward data operator `h(m) = S * (H m)⁻¹ * Q`. -/
@[expose]
def forwardDataMap {M nr ns : Type*} (H : M → Matrix nu nu 𝕜) (S : Matrix nr nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) : Matrix nr ns 𝕜 := S * (H m)⁻¹ * Q

theorem forwardDataMap_def {M nr ns : Type*} (H : M → Matrix nu nu 𝕜) (S : Matrix nr nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) : forwardDataMap H S Q m = S * (H m)⁻¹ * Q := rfl

@[simp, grind =]
theorem forwardDataMap_apply {M nr ns : Type*} (H : M → Matrix nu nu 𝕜) (S : Matrix nr nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) (i : nr) (k : ns) :
    forwardDataMap H S Q m i k = (S * (H m)⁻¹ * Q) i k := rfl

/-- Each column `k` of `forwardDataMap H S Q m` equals `S *ᵥ ((H m)⁻¹ * Q).col k`. -/
theorem forwardDataMap_col {M nr ns : Type*} (H : M → Matrix nu nu 𝕜) (S : Matrix nr nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) (k : ns) :
    (forwardDataMap H S Q m).col k = S *ᵥ ((H m)⁻¹ * Q).col k := by
  rw [forwardDataMap_def, Matrix.mul_assoc, Matrix.col_mul_eq_mulVec_col]

/-- When `A` is invertible (`IsUnit A`), `A⁻¹ *ᵥ q` solves `A *ᵥ u = q`. -/
theorem isWaveSolution_inv_mulVec {A : Matrix nu nu 𝕜} (hA : IsUnit A) (q : nu → 𝕜) :
    IsWaveSolution A (A⁻¹ *ᵥ q) q := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [isWaveSolution_iff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- When `A` is invertible (`IsUnit A`), `u` solves `A *ᵥ u = q` iff `u = A⁻¹ *ᵥ q`. -/
theorem isWaveSolution_iff_eq_inv_mulVec {A : Matrix nu nu 𝕜} (hA : IsUnit A) (u q : nu → 𝕜) :
    IsWaveSolution A u q ↔ u = A⁻¹ *ᵥ q := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ isWaveSolution_inv_mulVec hA q⟩
  rw [isWaveSolution_iff] at hu
  calc u = (1 : Matrix nu nu 𝕜) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.nonsing_inv_mul A hdet]
    _ = A⁻¹ *ᵥ (A *ᵥ u) := (Matrix.mulVec_mulVec u A⁻¹ A).symm
    _ = A⁻¹ *ᵥ q := by rw [hu]

/-- When `A` is invertible (`IsUnit A`), every source `q` has a unique wavefield solution. -/
theorem existsUnique_isWaveSolution {A : Matrix nu nu 𝕜} (hA : IsUnit A) (q : nu → 𝕜) :
    ∃! u, IsWaveSolution A u q :=
  ⟨A⁻¹ *ᵥ q, isWaveSolution_inv_mulVec hA q,
    fun _ hu ↦ (isWaveSolution_iff_eq_inv_mulVec hA _ q).mp hu⟩

/-- Column `k` of `(H m)⁻¹ * Q` solves `H m *ᵥ u = Q.col k` whenever `IsUnit (H m)`. -/
theorem isWaveSolution_inv_mul_col {M ns : Type*} (H : M → Matrix nu nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) (hm : IsUnit (H m)) (k : ns) :
    IsWaveSolution (H m) (((H m)⁻¹ * Q).col k) (Q.col k) := by
  rw [Matrix.col_mul_eq_mulVec_col]; exact isWaveSolution_inv_mulVec hm (Q.col k)

/-- Determinant criterion for columnwise wavefield recovery. -/
theorem isWaveSolution_inv_mul_col_of_isUnit_det {M ns : Type*} (H : M → Matrix nu nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) (hdet : IsUnit (H m).det) (k : ns) :
    IsWaveSolution (H m) (((H m)⁻¹ * Q).col k) (Q.col k) :=
  isWaveSolution_inv_mul_col H Q m ((Matrix.isUnit_iff_isUnit_det (H m)).mpr hdet) k

/-- Uniqueness of columnwise wavefield recovery for `IsUnit (H m)`. -/
theorem eq_inv_mul_col_of_isWaveSolution {M ns : Type*} (H : M → Matrix nu nu 𝕜)
    (Q : Matrix nu ns 𝕜) (m : M) (hm : IsUnit (H m)) {k : ns} {u : nu → 𝕜}
    (hu : IsWaveSolution (H m) u (Q.col k)) : u = ((H m)⁻¹ * Q).col k := by
  rw [Matrix.col_mul_eq_mulVec_col]; exact (isWaveSolution_iff_eq_inv_mulVec hm u (Q.col k)).mp hu

/-- Column `k` of `forwardDataMap H S Q m` equals `dataSampleModel S (((H m)⁻¹ * Q).col k) 0`. -/
theorem forwardDataMap_col_eq_dataSampleModel {M nr ns : Type*} (H : M → Matrix nu nu 𝕜)
    (S : Matrix nr nu 𝕜) (Q : Matrix nu ns 𝕜) (m : M) (k : ns) :
    (forwardDataMap H S Q m).col k = dataSampleModel S (((H m)⁻¹ * Q).col k) 0 := by
  rw [forwardDataMap_col, dataSampleModel_def, add_zero]

/-- If `IsUnit (H m)` and `IsWaveSolution (H m) u (Q.col k)`, then column `k` of
`forwardDataMap H S Q m` equals `dataSampleModel S u 0`. -/
theorem forwardDataMap_col_eq_dataSampleModel_of_isWaveSolution {M nr ns : Type*}
    (H : M → Matrix nu nu 𝕜) (S : Matrix nr nu 𝕜) (Q : Matrix nu ns 𝕜) (m : M)
    (hm : IsUnit (H m)) {k : ns} {u : nu → 𝕜} (hu : IsWaveSolution (H m) u (Q.col k)) :
    (forwardDataMap H S Q m).col k = dataSampleModel S u 0 := by
  rw [forwardDataMap_col_eq_dataSampleModel, eq_inv_mul_col_of_isWaveSolution H Q m hm hu]

end WaveSolutions

/-! ### 2. Discretized Acoustic Helmholtz Operators -/

section HelmholtzBasic
variable {nu : Type*} [DecidableEq nu]

/-- Real discretized acoustic Helmholtz matrix `H(m) = ω² diag(m) - L` (`L ≈ -∇²`). -/
@[expose]
def helmholtzMatrix (L : Matrix nu nu ℝ) (ω : ℝ) (m : nu → ℝ) : Matrix nu nu ℝ :=
  (ω ^ 2) • Matrix.diagonal m - L

theorem helmholtzMatrix_def (L : Matrix nu nu ℝ) (ω : ℝ) (m : nu → ℝ) :
    helmholtzMatrix L ω m = (ω ^ 2) • Matrix.diagonal m - L := rfl

@[simp, grind =]
theorem helmholtzMatrix_apply (L : Matrix nu nu ℝ) (ω : ℝ) (m : nu → ℝ) (i j : nu) :
    helmholtzMatrix L ω m i j = (if i = j then ω ^ 2 * m i else 0) - L i j := by
  simp [helmholtzMatrix_def, Matrix.diagonal_apply, mul_ite, mul_zero]

/-- `helmholtzMatrix L ω m` is symmetric whenever `L` is symmetric. -/
theorem isSymm_helmholtzMatrix {L : Matrix nu nu ℝ} (hL : L.IsSymm) (ω : ℝ) (m : nu → ℝ) :
    (helmholtzMatrix L ω m).IsSymm := by
  rw [helmholtzMatrix_def]; exact ((Matrix.isSymm_diagonal m).smul (ω ^ 2)).sub hL

/-- Complex damped frequency-domain Helmholtz matrix `H(m) = ω² diag(m) + i γ ω I - L`. -/
@[expose]
def dampedHelmholtzMatrix (L : Matrix nu nu ℝ) (ω γ : ℝ) (m : nu → ℝ) : Matrix nu nu ℂ :=
  (ω ^ 2 : ℂ) • Matrix.diagonal (fun i ↦ (m i : ℂ)) +
    (Complex.I * (γ * ω : ℂ)) • (1 : Matrix nu nu ℂ) - L.map Complex.ofReal

theorem dampedHelmholtzMatrix_def (L : Matrix nu nu ℝ) (ω γ : ℝ) (m : nu → ℝ) :
    dampedHelmholtzMatrix L ω γ m = (ω ^ 2 : ℂ) • Matrix.diagonal (fun i ↦ (m i : ℂ)) +
      (Complex.I * (γ * ω : ℂ)) • (1 : Matrix nu nu ℂ) - L.map Complex.ofReal := rfl

@[simp, grind =]
theorem dampedHelmholtzMatrix_apply (L : Matrix nu nu ℝ) (ω γ : ℝ) (m : nu → ℝ) (i j : nu) :
    dampedHelmholtzMatrix L ω γ m i j =
      (if i = j then (ω : ℂ) ^ 2 * (m i : ℂ) + Complex.I * ((γ : ℂ) * (ω : ℂ)) else 0) -
        (L i j : ℂ) := by
  rw [dampedHelmholtzMatrix_def]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply_ne]

end HelmholtzBasic

section HelmholtzInvertibility
variable {nu : Type*} [Fintype nu] [DecidableEq nu]

/-- Invertibility of `helmholtzMatrix L ω m` when `L - ω² diag(m)` is positive definite. -/
theorem isUnit_helmholtzMatrix_of_posDef {L : Matrix nu nu ℝ} {ω : ℝ} {m : nu → ℝ}
    (hpos : (L - (ω ^ 2) • Matrix.diagonal m).PosDef) : IsUnit (helmholtzMatrix L ω m) := by
  have hneg : helmholtzMatrix L ω m = -(L - (ω ^ 2) • Matrix.diagonal m) := by
    rw [helmholtzMatrix_def, neg_sub]
  rw [hneg]; exact hpos.isUnit.neg

/-- At `ω = 0`, `helmholtzMatrix L 0 m` is invertible whenever `L.PosDef`. -/
theorem isUnit_helmholtzMatrix_zero {L : Matrix nu nu ℝ} (hL : L.PosDef) (m : nu → ℝ) :
    IsUnit (helmholtzMatrix L 0 m) := isUnit_helmholtzMatrix_of_posDef (by simpa using hL)

/-- In the low-frequency coercive regime (`c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v)` and `ω ^ 2 * m i < c`),
`L - ω² diag(m)` is positive definite. -/
theorem posDef_sub_helmholtzMatrix_of_coercive {L : Matrix nu nu ℝ} (hL : L.IsSymm)
    {ω c : ℝ} {m : nu → ℝ} (hcoer : ∀ v : nu → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v))
    (hfreq : ∀ i, ω ^ 2 * m i < c) : (L - (ω ^ 2) • Matrix.diagonal m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hL.sub ((Matrix.isSymm_diagonal m).smul (ω ^ 2))))
    fun v hv ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  have hdiag : v ⬝ᵥ (((ω ^ 2) • Matrix.diagonal m) *ᵥ v) =
      ∑ i : nu, (ω ^ 2 * m i) * (v i) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_diagonal]; ring
  have hcv : c * (v ⬝ᵥ v) = ∑ i : nu, c * (v i) ^ 2 := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : nu, v i₀ ≠ 0 := by by_contra! hzero; exact hv (funext hzero)
  have hlt : ∑ i : nu, (ω ^ 2 * m i) * (v i) ^ 2 < ∑ i : nu, c * (v i) ^ 2 :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hfreq i).le (sq_nonneg (v i)))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hfreq i₀) (sq_pos_of_ne_zero hi₀)⟩
  linarith [hcoer v]

/-- Invertibility of `helmholtzMatrix L ω m` in the low-frequency coercive regime. -/
theorem isUnit_helmholtzMatrix_of_coercive {L : Matrix nu nu ℝ} (hL : L.IsSymm)
    {ω c : ℝ} {m : nu → ℝ} (hcoer : ∀ v : nu → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (L *ᵥ v))
    (hfreq : ∀ i, ω ^ 2 * m i < c) : IsUnit (helmholtzMatrix L ω m) :=
  isUnit_helmholtzMatrix_of_posDef (posDef_sub_helmholtzMatrix_of_coercive hL hcoer hfreq)

/-- **Unconditional invertibility** of the damped Helmholtz matrix whenever `L.IsSymm`, `ω ≠ 0`,
and `γ ≠ 0`. -/
theorem isUnit_dampedHelmholtzMatrix {L : Matrix nu nu ℝ} (hL : L.IsSymm) {ω γ : ℝ}
    (hω : ω ≠ 0) (hγ : γ ≠ 0) (m : nu → ℝ) : IsUnit (dampedHelmholtzMatrix L ω γ m) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
  let z : nu → ℂ := x - y
  have hquad : star z ⬝ᵥ (dampedHelmholtzMatrix L ω γ m *ᵥ z) = 0 := by
    have hz : dampedHelmholtzMatrix L ω γ m *ᵥ z = 0 := by
      dsimp [z]; rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [hz, dotProduct_zero]
  have hL_real : (star z ⬝ᵥ (L.map Complex.ofReal *ᵥ z)).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    change star (star z ⬝ᵥ (L.map Complex.ofReal *ᵥ z)) = star z ⬝ᵥ (L.map Complex.ofReal *ᵥ z)
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, star_sum, star_mul', Pi.star_apply,
      Complex.star_def, Complex.conj_conj, Complex.conj_ofReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hL.apply j i]; ring
  have hdiag_real :
      (star z ⬝ᵥ (((ω ^ 2 : ℂ) • Matrix.diagonal (fun i ↦ (m i : ℂ))) *ᵥ z)).im = 0 := by
    have hsum : star z ⬝ᵥ (((ω ^ 2 : ℂ) • Matrix.diagonal (fun i ↦ (m i : ℂ))) *ᵥ z) =
        ∑ i : nu, ((ω ^ 2 * m i * Complex.normSq (z i) : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
      have hconj : (starRingEnd ℂ) (z i) * z i = (Complex.normSq (z i) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      calc (ω : ℂ) ^ 2 * ((starRingEnd ℂ) (z i) * ((m i : ℂ) * z i))
          = (ω : ℂ) ^ 2 * (m i : ℂ) * ((starRingEnd ℂ) (z i) * z i) := by ring
        _ = ((ω ^ 2 * m i * Complex.normSq (z i) : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
    rw [hsum, Complex.im_sum]; simp only [Complex.ofReal_im, Finset.sum_const_zero]
  have him : (star z ⬝ᵥ (dampedHelmholtzMatrix L ω γ m *ᵥ z)).im =
      (γ * ω) * ∑ i : nu, Complex.normSq (z i) := by
    rw [dampedHelmholtzMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
      dotProduct_add, Complex.sub_im, Complex.add_im, hL_real, hdiag_real, sub_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnorm : star z ⬝ᵥ z = ∑ i : nu, (Complex.normSq (z i) : ℂ) := Finset.sum_congr rfl
      fun i _ ↦ by rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hnorm, Complex.mul_im, Complex.im_sum, Complex.re_sum]; simp
  have hsum_zero : ∑ i : nu, Complex.normSq (z i) = 0 :=
    (mul_eq_zero.mp (by rw [← him, hquad, Complex.zero_im])).resolve_left (mul_ne_zero hγ hω)
  exact sub_eq_zero.mp (funext fun i ↦ Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp
      hsum_zero i (Finset.mem_univ i)))

/-- Determinant nonvanishing of `dampedHelmholtzMatrix` when `L.IsSymm`, `ω ≠ 0`, `γ ≠ 0`. -/
theorem det_dampedHelmholtzMatrix_ne_zero {L : Matrix nu nu ℝ} (hL : L.IsSymm) {ω γ : ℝ}
    (hω : ω ≠ 0) (hγ : γ ≠ 0) (m : nu → ℝ) : (dampedHelmholtzMatrix L ω γ m).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dampedHelmholtzMatrix hL hω hγ m)).ne_zero

end HelmholtzInvertibility

/-! ### 3. Frobenius Norm Squared and Classic Least-Squares Objective -/

section FrobeniusNormSq
variable {nr ns 𝕜 : Type*} [Fintype nr] [Fintype ns] [SeminormedAddCommGroup 𝕜]

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a matrix `A : Matrix nr ns 𝕜`. -/
@[expose]
def frobeniusNormSq (A : Matrix nr ns 𝕜) : ℝ := ∑ i : nr, ∑ j : ns, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def (A : Matrix nr ns 𝕜) :
    frobeniusNormSq A = ∑ i : nr, ∑ j : ns, ‖A i j‖ ^ 2 := rfl

/-- `frobeniusNormSq A` is nonnegative. -/
theorem frobeniusNormSq_nonneg (A : Matrix nr ns 𝕜) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem frobeniusNormSq_zero : frobeniusNormSq (0 : Matrix nr ns 𝕜) = 0 := by
  simp [frobeniusNormSq_def]

@[simp, grind =]
theorem frobeniusNormSq_neg (A : Matrix nr ns 𝕜) : frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp [frobeniusNormSq_def]

@[simp, grind =]
theorem frobeniusNormSq_transpose (A : Matrix nr ns 𝕜) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]; simp [Matrix.transpose_apply]

end FrobeniusNormSq

/-- Over a normed additive commutative group, `frobeniusNormSq A = 0` iff `A = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {nr ns 𝕜 : Type*} [Fintype nr] [Fintype ns]
    [NormedAddCommGroup 𝕜] (A : Matrix nr ns 𝕜) : frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const]
  refine ⟨fun h ↦ ?_, by rintro rfl i; simp⟩; ext i j
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp (h i)) j
      (Finset.mem_univ j)))

section FrobeniusNormBridge
open scoped Matrix.Norms.Frobenius

/-- Bridge to `Matrix.frobeniusSeminormedAddCommGroup`: `frobeniusNormSq A = ‖A‖ ^ 2`. -/
theorem frobeniusNormSq_eq_norm_sq {nr ns 𝕜 : Type*} [Fintype nr] [Fintype ns]
    [SeminormedAddCommGroup 𝕜] (A : Matrix nr ns 𝕜) : frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [frobeniusNormSq_def]

/-- Over `ℝ`, `frobeniusNormSq A` equals `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobeniusNormSq_real {nr ns : Type*} [Fintype nr] [Fintype ns] (A : Matrix nr ns ℝ) :
    frobeniusNormSq A = ∑ i : nr, ∑ j : ns, (A i j) ^ 2 := by
  simp [frobeniusNormSq_def, Real.norm_eq_abs, sq_abs]

/-- Over `ℝ`, `√(∑ i, ∑ j, (A i j) ^ 2) = ‖A‖` under the Frobenius norm. -/
theorem sqrt_sum_sq_eq_frobeniusNorm {nr ns : Type*} [Fintype nr] [Fintype ns]
    (A : Matrix nr ns ℝ) : √(∑ i : nr, ∑ j : ns, (A i j) ^ 2) = ‖A‖ := by
  rw [← frobeniusNormSq_real, frobeniusNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg A)]

/-- Over `[RCLike 𝕜]`, `frobeniusNormSq A = RCLike.re (Aᴴ * A).trace`. -/
theorem frobeniusNormSq_eq_trace_conjTranspose_mul {nr ns 𝕜 : Type*} [Fintype nr] [Fintype ns]
    [RCLike 𝕜] (A : Matrix nr ns 𝕜) : frobeniusNormSq A = RCLike.re (Aᴴ * A).trace := by
  rw [frobeniusNormSq_eq_norm_sq, norm_sq_eq_re_inner (𝕜 := 𝕜),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Over `ℝ`, `frobeniusNormSq A = (Aᵀ * A).trace`. -/
theorem frobeniusNormSq_real_eq_trace_transpose_mul {nr ns : Type*} [Fintype nr] [Fintype ns]
    (A : Matrix nr ns ℝ) : frobeniusNormSq A = (Aᵀ * A).trace := by
  simpa using frobeniusNormSq_eq_trace_conjTranspose_mul A

end FrobeniusNormBridge

section ClassicLS
variable {ι M nu nr ns 𝕜 : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
  [NormedCommRing 𝕜]

/-- Classic multi-frequency least-squares FWI objective (Eq. (2)):
`ϕ(m) = ∑ ω ∈ freqs, ‖S(ω) * H(ω, m)⁻¹ * Q(ω) - D(ω)‖_F²`. -/
@[expose]
def classicLSObj (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜) (S : ι → Matrix nr nu 𝕜)
    (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) : ℝ :=
  ∑ ω ∈ freqs, frobeniusNormSq (forwardDataMap (H ω) (S ω) (Q ω) m - D ω)

theorem classicLSObj_def (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜) (S : ι → Matrix nr nu 𝕜)
    (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) :
    classicLSObj freqs H S Q D m =
      ∑ ω ∈ freqs, frobeniusNormSq (forwardDataMap (H ω) (S ω) (Q ω) m - D ω) := rfl

@[simp, grind =]
theorem classicLSObj_empty (H : ι → M → Matrix nu nu 𝕜) (S : ι → Matrix nr nu 𝕜)
    (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) :
    classicLSObj (∅ : Finset ι) H S Q D m = 0 := by simp [classicLSObj_def]

@[simp, grind =]
theorem classicLSObj_singleton (ω : ι) (H : ι → M → Matrix nu nu 𝕜) (S : ι → Matrix nr nu 𝕜)
    (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) :
    classicLSObj ({ω} : Finset ι) H S Q D m =
      frobeniusNormSq (forwardDataMap (H ω) (S ω) (Q ω) m - D ω) := by simp [classicLSObj_def]

/-- `classicLSObj` is nonnegative. -/
theorem classicLSObj_nonneg (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜)
    (S : ι → Matrix nr nu 𝕜) (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) :
    0 ≤ classicLSObj freqs H S Q D m := Finset.sum_nonneg fun _ _ ↦ frobeniusNormSq_nonneg _

/-- `classicLSObj` vanishes iff `forwardDataMap (H ω) (S ω) (Q ω) m = D ω` for all `ω ∈ freqs`. -/
theorem classicLSObj_eq_zero_iff (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜)
    (S : ι → Matrix nr nu 𝕜) (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M) :
    classicLSObj freqs H S Q D m = 0 ↔
      ∀ ω ∈ freqs, forwardDataMap (H ω) (S ω) (Q ω) m = D ω := by
  rw [classicLSObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ frobeniusNormSq_nonneg _)]
  exact ⟨fun h ω hω ↦ sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff _).mp (h ω hω)),
    fun h ω hω ↦ by simp [h ω hω]⟩

/-- Noiseless wavefield-data consistency: `classicLSObj` vanishes when `D ω` equals exact
sampled data from columnwise wave solutions `U ω`. -/
theorem classicLSObj_eq_zero_of_isWaveSolution (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜)
    (S : ι → Matrix nr nu 𝕜) (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (m : M)
    (U : ι → Matrix nu ns 𝕜) (hunit : ∀ ω ∈ freqs, IsUnit (H ω m))
    (hsol : ∀ ω ∈ freqs, ∀ k : ns, IsWaveSolution (H ω m) ((U ω).col k) ((Q ω).col k))
    (hdata : ∀ ω ∈ freqs, ∀ k : ns, (D ω).col k = dataSampleModel (S ω) ((U ω).col k) 0) :
    classicLSObj freqs H S Q D m = 0 := by
  rw [classicLSObj_eq_zero_iff]; intro ω hω; ext i k
  have hcol := forwardDataMap_col_eq_dataSampleModel_of_isWaveSolution (H ω) (S ω) (Q ω) m
    (hunit ω hω) (hsol ω hω k)
  exact congrFun (hcol.trans (hdata ω hω k).symm) i

end ClassicLS

/-! ### 4. Generalized Optimization Formulation and Exact Specialization -/

section Generalized

/-- Generalized FWI objective (Eq. (3)):
`ϕ(y) = ∑ ω ∈ freqs, ρ ω (h ω (C y)) + R y` taking values in `EReal`. -/
@[expose]
def generalizedObj {ι M Y nr ns 𝕜 : Type*}
    (freqs : Finset ι) (ρ : ι → Matrix nr ns 𝕜 → ℝ) (h : ι → M → Matrix nr ns 𝕜)
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid M] [Module ℝ M]
    (C : Y →ₗ[ℝ] M) (R : Y → EReal) (y : Y) : EReal :=
  ((∑ ω ∈ freqs, ρ ω (h ω (C y)) : ℝ) : EReal) + R y

theorem generalizedObj_def {ι M Y nr ns 𝕜 : Type*}
    (freqs : Finset ι) (ρ : ι → Matrix nr ns 𝕜 → ℝ) (h : ι → M → Matrix nr ns 𝕜)
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid M] [Module ℝ M]
    (C : Y →ₗ[ℝ] M) (R : Y → EReal) (y : Y) :
    generalizedObj freqs ρ h C R y = ((∑ ω ∈ freqs, ρ ω (h ω (C y)) : ℝ) : EReal) + R y := rfl

@[simp, grind =]
theorem generalizedObj_empty {ι M Y nr ns 𝕜 : Type*}
    (ρ : ι → Matrix nr ns 𝕜 → ℝ) (h : ι → M → Matrix nr ns 𝕜)
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid M] [Module ℝ M]
    (C : Y →ₗ[ℝ] M) (R : Y → EReal) (y : Y) :
    generalizedObj (∅ : Finset ι) ρ h C R y = R y := by simp [generalizedObj_def]

variable {ι M nu nr ns 𝕜 : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
  [NormedCommRing 𝕜] [AddCommMonoid M] [Module ℝ M]

/-- Exact specialization of Eq. (3) to Eq. (2) with `R = 0`,
`ρ ω A = frobeniusNormSq (A - D ω)`, and `C = LinearMap.id`. -/
theorem generalizedObj_classicLS_eq (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜)
    (S : ι → Matrix nr nu 𝕜) (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜) (y : M) :
    generalizedObj freqs (fun ω A ↦ frobeniusNormSq (A - D ω))
        (fun ω m ↦ forwardDataMap (H ω) (S ω) (Q ω) m) LinearMap.id 0 y =
      (classicLSObj freqs H S Q D y : EReal) := by
  simp only [generalizedObj_def, classicLSObj_def, LinearMap.id_apply, Pi.zero_apply, add_zero]

/-- Global minimizer equivalence between specialized Eq. (3) and Eq. (2). -/
theorem isMinOn_generalizedObj_classicLS_iff (freqs : Finset ι) (H : ι → M → Matrix nu nu 𝕜)
    (S : ι → Matrix nr nu 𝕜) (Q : ι → Matrix nu ns 𝕜) (D : ι → Matrix nr ns 𝕜)
    (s : Set M) (m₀ : M) :
    IsMinOn (generalizedObj freqs (fun ω A ↦ frobeniusNormSq (A - D ω))
        (fun ω m ↦ forwardDataMap (H ω) (S ω) (Q ω) m) LinearMap.id 0) s m₀ ↔
      IsMinOn (classicLSObj freqs H S Q D) s m₀ := by
  simp only [isMinOn_iff, generalizedObj_classicLS_eq, EReal.coe_le_coe_iff]

end Generalized

/-! ### 5. Differentiability and Fréchet Sensitivity / Adjoint-State Gradient -/

section Sensitivity
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

section Helpers

/-- Continuous linear sandwich operator `X ↦ A * X * B` on matrices with Frobenius norm. -/
@[expose]
def mulSandwichCLM {l m p n : Type*} [Fintype l] [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix p n ℝ) : Matrix m p ℝ →L[ℝ] Matrix l n ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    (‖A‖ * ‖B‖) fun X ↦ by
      calc ‖A * X * B‖ ≤ ‖A * X‖ * ‖B‖ := Matrix.frobenius_norm_mul (A * X) B
        _ ≤ (‖A‖ * ‖X‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A X) (norm_nonneg B)
        _ = (‖A‖ * ‖B‖) * ‖X‖ := by ring

theorem mulSandwichCLM_def {l m p n : Type*} [Fintype l] [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix p n ℝ) :
    (mulSandwichCLM A B : Matrix m p ℝ → Matrix l n ℝ) = fun X ↦ A * X * B := rfl

@[simp, grind =]
theorem mulSandwichCLM_apply {l m p n : Type*} [Fintype l] [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix p n ℝ) (X : Matrix m p ℝ) :
    mulSandwichCLM A B X = A * X * B := rfl

/-- Continuous linear map `dm ↦ ω² • Matrix.diagonal dm` for the Helmholtz derivative. -/
@[expose]
def helmholtzDerivCLM {nu : Type*} [Fintype nu] [DecidableEq nu] (ω : ℝ) :
    (nu → ℝ) →L[ℝ] Matrix nu nu ℝ :=
  LinearMap.mkContinuous
    { toFun := fun dm ↦ (ω ^ 2) • Matrix.diagonal dm
      map_add' := fun x y ↦ by
        change (ω ^ 2) • Matrix.diagonal (fun i ↦ x i + y i) =
          (ω ^ 2) • Matrix.diagonal x + (ω ^ 2) • Matrix.diagonal y
        rw [← Matrix.diagonal_add, smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]; rw [Matrix.diagonal_smul, smul_comm] }
    (ω ^ 2 * √(Fintype.card nu)) fun dm ↦ by
      have hdiag : ‖Matrix.diagonal dm‖ = √(∑ i : nu, (dm i) ^ 2) := by
        rw [Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : nu, (dm i) ^ 2 ≤ (Fintype.card nu : ℝ) * ‖dm‖ ^ 2 :=
        calc ∑ i : nu, (dm i) ^ 2 ≤ ∑ _ : nu, ‖dm‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs (dm i)]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm dm i) 2
          _ = (Fintype.card nu : ℝ) * ‖dm‖ ^ 2 := by simp
      have hsqrt : √(∑ i : nu, (dm i) ^ 2) ≤ √(Fintype.card nu) * ‖dm‖ :=
        (Real.sqrt_le_sqrt hsum).trans_eq <| by
          rw [Real.sqrt_mul (Nat.cast_nonneg _) _, Real.sqrt_sq (norm_nonneg dm)]
      calc ‖(ω ^ 2) • Matrix.diagonal dm‖ = ω ^ 2 * ‖Matrix.diagonal dm‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
        _ ≤ (ω ^ 2 * √(Fintype.card nu)) * ‖dm‖ := by
            nlinarith [hdiag ▸ hsqrt, sq_nonneg ω]

theorem helmholtzDerivCLM_def {nu : Type*} [Fintype nu] [DecidableEq nu] (ω : ℝ) :
    (helmholtzDerivCLM (nu := nu) ω : (nu → ℝ) → Matrix nu nu ℝ) =
      fun dm ↦ (ω ^ 2) • Matrix.diagonal dm := rfl

@[simp, grind =]
theorem helmholtzDerivCLM_apply {nu : Type*} [Fintype nu] [DecidableEq nu]
    (ω : ℝ) (dm : nu → ℝ) : helmholtzDerivCLM ω dm = (ω ^ 2) • Matrix.diagonal dm := rfl

/-- Continuous linear functional `X ↦ (Bᵀ * X).trace` pairing `B` in the Frobenius norm. -/
@[expose]
def frobeniusPairingCLM {nr ns : Type*} [Fintype nr] [Fintype ns] (B : Matrix nr ns ℝ) :
    Matrix nr ns ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (Bᵀ * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }
    ‖B‖ fun X ↦ by
      have hinner : (Bᵀ * X).trace = ⟪B, X⟫_ℝ := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      change ‖(Bᵀ * X).trace‖ ≤ ‖B‖ * ‖X‖; rw [hinner]; exact abs_real_inner_le_norm B X

theorem frobeniusPairingCLM_def {nr ns : Type*} [Fintype nr] [Fintype ns] (B : Matrix nr ns ℝ) :
    (frobeniusPairingCLM B : Matrix nr ns ℝ → ℝ) = fun X ↦ (Bᵀ * X).trace := rfl

@[simp, grind =]
theorem frobeniusPairingCLM_apply {nr ns : Type*} [Fintype nr] [Fintype ns]
    (B X : Matrix nr ns ℝ) : frobeniusPairingCLM B X = (Bᵀ * X).trace := rfl

/-- `frobeniusPairingCLM B X` equals the Frobenius inner product
`⟪B, X⟫_ℝ`. -/
theorem frobeniusPairingCLM_eq_inner {nr ns : Type*} [Fintype nr] [Fintype ns]
    (B X : Matrix nr ns ℝ) : frobeniusPairingCLM B X = ⟪B, X⟫_ℝ := by
  rw [frobeniusPairingCLM_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Continuous linear functional `dm ↦ g ⬝ᵥ dm` representing a gradient pairing on `nu → ℝ`. -/
@[expose]
def dotProductCLM {nu : Type*} [Fintype nu] (g : nu → ℝ) : (nu → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun dm ↦ g ⬝ᵥ dm
      map_add' := fun x y ↦ dotProduct_add g x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
    (∑ i : nu, |g i|) fun dm ↦ by
      calc ‖g ⬝ᵥ dm‖ = |∑ i : nu, g i * dm i| := Real.norm_eq_abs _
        _ ≤ ∑ i : nu, |g i * dm i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : nu, |g i| * |dm i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : nu, |g i| * ‖dm‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm dm i) (abs_nonneg (g i))
        _ = (∑ i : nu, |g i|) * ‖dm‖ := by rw [← Finset.sum_mul]

theorem dotProductCLM_def {nu : Type*} [Fintype nu] (g : nu → ℝ) :
    (dotProductCLM g : (nu → ℝ) → ℝ) = fun dm ↦ g ⬝ᵥ dm := rfl

@[simp, grind =]
theorem dotProductCLM_apply {nu : Type*} [Fintype nu] (g dm : nu → ℝ) :
    dotProductCLM g dm = g ⬝ᵥ dm := rfl

end Helpers

section MatrixInvAndForward

/-- Fréchet derivative of matrix inversion `X ↦ X⁻¹` at an invertible `A` is
`dX ↦ -A⁻¹ * dX * A⁻¹`. -/
theorem hasFDerivAt_matrixInv {nu : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu ℝ} (hA : IsUnit A) :
    HasFDerivAt (fun X : Matrix nu nu ℝ ↦ X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix nu nu ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, rfl⟩ := hA
  have hfun : (fun X : Matrix nu nu ℝ ↦ X⁻¹) = Ring.inverse :=
    funext fun X ↦ Matrix.nonsing_inv_eq_ringInverse X
  rw [hfun]; simpa [Matrix.coe_units_inv] using hasFDerivAt_ringInverse (𝕜 := ℝ) u

/-- Explicit `fderiv` evaluation for matrix inversion at an invertible matrix `A`. -/
theorem fderiv_matrixInv_apply {nu : Type*} [Fintype nu] [DecidableEq nu]
    {A : Matrix nu nu ℝ} (hA : IsUnit A) (dX : Matrix nu nu ℝ) :
    fderiv ℝ (fun X : Matrix nu nu ℝ ↦ X⁻¹) A dX = -A⁻¹ * dX * A⁻¹ := by
  refine (DFunLike.congr_fun (hasFDerivAt_matrixInv hA).fderiv dX).trans ?_
  simp [ContinuousLinearMap.mulLeftRight_apply]

/-- Fréchet sensitivity of `forwardDataMap H S Q` at `m`:
`dm ↦ -(S * (H m)⁻¹ * dH dm * (H m)⁻¹ * Q)`. -/
theorem hasFDerivAt_forwardDataMap {M nu nr ns : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    {H : M → Matrix nu nu ℝ} {dH : M →L[ℝ] Matrix nu nu ℝ} {m : M}
    (hH : HasFDerivAt H dH m) (hu : IsUnit (H m)) (S : Matrix nr nu ℝ) (Q : Matrix nu ns ℝ) :
    HasFDerivAt (forwardDataMap H S Q)
      ((mulSandwichCLM (-(S * (H m)⁻¹)) ((H m)⁻¹ * Q)).comp dH) m := by
  have hinv := (hasFDerivAt_matrixInv hu).comp m hH
  have hcomp : HasFDerivAt (fun x ↦ mulSandwichCLM S Q (H x)⁻¹)
      ((mulSandwichCLM S Q).comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix nu nu ℝ) (H m)⁻¹ (H m)⁻¹).comp dH)) m :=
    (mulSandwichCLM S Q).hasFDerivAt.comp m hinv
  have hfun : (fun x ↦ mulSandwichCLM S Q (H x)⁻¹) = forwardDataMap H S Q := by ext x i j; rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dm ↦ ?_)
  change S * (-((H m)⁻¹ * dH dm * (H m)⁻¹)) * Q = -(S * (H m)⁻¹) * dH dm * ((H m)⁻¹ * Q)
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Explicit `fderiv` identity for `forwardDataMap` as a continuous linear map. -/
theorem fderiv_forwardDataMap {M nu nr ns : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]
    {H : M → Matrix nu nu ℝ} {dH : M →L[ℝ] Matrix nu nu ℝ} {m : M}
    (hH : HasFDerivAt H dH m) (hu : IsUnit (H m)) (S : Matrix nr nu ℝ) (Q : Matrix nu ns ℝ) :
    fderiv ℝ (forwardDataMap H S Q) m =
      (mulSandwichCLM (-(S * (H m)⁻¹)) ((H m)⁻¹ * Q)).comp dH :=
  (hasFDerivAt_forwardDataMap hH hu S Q).fderiv

/-- Fréchet derivative of `X ↦ frobeniusNormSq (X - D)` at `A` is
`2 • frobeniusPairingCLM (A - D)`. -/
theorem hasFDerivAt_frobeniusNormSq_sub {nr ns : Type*} [Fintype nr] [Fintype ns]
    (D A : Matrix nr ns ℝ) :
    HasFDerivAt (fun X : Matrix nr ns ℝ ↦ frobeniusNormSq (X - D))
      (2 • frobeniusPairingCLM (A - D)) A := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hzero : (fun dX : Matrix nr ns ℝ ↦ ‖dX‖ ^ 2) =o[𝓝 (0 : Matrix nr ns ℝ)] id := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix nr ns ℝ) hc] with dX hdX
    rw [Metric.mem_ball, dist_zero_right] at hdX
    simpa [Real.norm_eq_abs, sq] using mul_le_mul_of_nonneg_right hdX.le (norm_nonneg dX)
  refine hzero.congr_left fun dX ↦ ?_
  have htr : ((A - D)ᵀ * dX).trace = ∑ i : nr, ∑ j : ns, (A i j - D i j) * dX i j := by
    rw [Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
  symm; change (frobeniusNormSq ((A + dX) - D) - frobeniusNormSq (A - D) -
      2 • ((A - D)ᵀ * dX).trace) = ‖dX‖ ^ 2
  simp only [nsmul_eq_mul, Nat.cast_ofNat, htr, ← frobeniusNormSq_eq_norm_sq, frobeniusNormSq_real,
    Matrix.sub_apply, Matrix.add_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet derivative of `m ↦ helmholtzMatrix L ω m` is `dm ↦ ω² • Matrix.diagonal dm`. -/
theorem hasFDerivAt_helmholtzMatrix {nu : Type*} [Fintype nu] [DecidableEq nu]
    (L : Matrix nu nu ℝ) (ω : ℝ) (m : nu → ℝ) :
    HasFDerivAt (helmholtzMatrix L ω) (helmholtzDerivCLM ω) m := by
  have hfun : helmholtzMatrix L ω = fun x ↦ helmholtzDerivCLM ω x - L := by ext x i j; rfl
  rw [hfun]; exact (helmholtzDerivCLM ω).hasFDerivAt.sub_const L

end MatrixInvAndForward

section AdjointState
variable {nu nr ns : Type*} [Fintype nu] [DecidableEq nu] [Fintype nr] [Fintype ns]

/-- Adjoint-state gradient of
`m ↦ frobeniusNormSq (forwardDataMap (helmholtzMatrix L ω) S Q m - D)`:
`g(m)_i = -2 ω² (U * Vᵀ)_{ii}` with `U = H(m)⁻¹ * Q` and `V = H(m)⁻¹ᵀ * Sᵀ * (S * U - D)`. -/
@[expose]
def adjointStateGrad (L : Matrix nu nu ℝ) (ω : ℝ) (S : Matrix nr nu ℝ) (Q : Matrix nu ns ℝ)
    (D : Matrix nr ns ℝ) (m : nu → ℝ) : nu → ℝ :=
  let H := helmholtzMatrix L ω m
  let U := H⁻¹ * Q
  let V := H⁻¹ᵀ * Sᵀ * (S * U - D)
  fun i ↦ -2 * ω ^ 2 * (U * Vᵀ) i i

theorem adjointStateGrad_def (L : Matrix nu nu ℝ) (ω : ℝ) (S : Matrix nr nu ℝ)
    (Q : Matrix nu ns ℝ) (D : Matrix nr ns ℝ) (m : nu → ℝ) :
    adjointStateGrad L ω S Q D m =
      let H := helmholtzMatrix L ω m; let U := H⁻¹ * Q; let V := H⁻¹ᵀ * Sᵀ * (S * U - D)
      fun i ↦ -2 * ω ^ 2 * (U * Vᵀ) i i := rfl

/-- When `L` is symmetric, `H(m)⁻¹ᵀ` in `adjointStateGrad` simplifies to `H(m)⁻¹`. -/
theorem adjointStateGrad_of_isSymm {L : Matrix nu nu ℝ} (hL : L.IsSymm) (ω : ℝ)
    (S : Matrix nr nu ℝ) (Q : Matrix nu ns ℝ) (D : Matrix nr ns ℝ) (m : nu → ℝ) :
    adjointStateGrad L ω S Q D m =
      let H := helmholtzMatrix L ω m; let U := H⁻¹ * Q; let V := H⁻¹ * Sᵀ * (S * U - D)
      fun i ↦ -2 * ω ^ 2 * (U * Vᵀ) i i := by
  have hsymm : (helmholtzMatrix L ω m)⁻¹ᵀ = (helmholtzMatrix L ω m)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_helmholtzMatrix hL ω m).eq]
  simp only [adjointStateGrad_def, hsymm]

/-- **FWI Fréchet sensitivity / adjoint-state derivative** of a single-frequency classic
least-squares slice with respect to `m : nu → ℝ`. -/
theorem hasFDerivAt_classicLSSlice_helmholtz (L : Matrix nu nu ℝ) (ω : ℝ) (S : Matrix nr nu ℝ)
    (Q : Matrix nu ns ℝ) (D : Matrix nr ns ℝ) (m : nu → ℝ) (hu : IsUnit (helmholtzMatrix L ω m)) :
    HasFDerivAt (fun x ↦ frobeniusNormSq (forwardDataMap (helmholtzMatrix L ω) S Q x - D))
      (dotProductCLM (adjointStateGrad L ω S Q D m)) m := by
  have hfwd := hasFDerivAt_forwardDataMap (hasFDerivAt_helmholtzMatrix L ω m) hu S Q
  have hobj := (hasFDerivAt_frobeniusNormSq_sub D (forwardDataMap (helmholtzMatrix L ω) S Q m)).comp
    m hfwd
  refine hobj.congr_fderiv (ContinuousLinearMap.ext fun dm ↦ ?_)
  set H := helmholtzMatrix L ω m; set U := H⁻¹ * Q; set R := S * U - D; set V := H⁻¹ᵀ * Sᵀ * R
  have hR : forwardDataMap (helmholtzMatrix L ω) S Q m - D = R := by
    dsimp [R, U, H]; rw [forwardDataMap_def, Matrix.mul_assoc]
  have hVt : Vᵀ = Rᵀ * S * H⁻¹ := by
    dsimp [V]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have htr : (Rᵀ * -(S * H⁻¹ * ((ω ^ 2) • Matrix.diagonal dm) * U)).trace =
      -(ω ^ 2 * ((U * Vᵀ) * Matrix.diagonal dm).trace) := by
    have hmul : Rᵀ * -(S * H⁻¹ * ((ω ^ 2) • Matrix.diagonal dm) * U) =
        -(ω ^ 2) • (Vᵀ * (Matrix.diagonal dm * U)) := by
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, neg_smul]
      congr 2; rw [hVt]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Vᵀ (Matrix.diagonal dm * U),
      Matrix.mul_assoc (Matrix.diagonal dm) U Vᵀ,
      Matrix.trace_mul_comm (Matrix.diagonal dm) (U * Vᵀ)]; ring
  have hdiag_tr : ((U * Vᵀ) * Matrix.diagonal dm).trace = ∑ i : nu, (U * Vᵀ) i i * dm i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  change 2 • ((forwardDataMap (helmholtzMatrix L ω) S Q m - D)ᵀ *
      (-(S * H⁻¹) * ((ω ^ 2) • Matrix.diagonal dm) * (H⁻¹ * Q))).trace =
    adjointStateGrad L ω S Q D m ⬝ᵥ dm
  have harg : -(S * H⁻¹) * ((ω ^ 2) • Matrix.diagonal dm) * (H⁻¹ * Q) =
      -(S * H⁻¹ * ((ω ^ 2) • Matrix.diagonal dm) * U) := by
    dsimp [U]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [hR, harg, htr, hdiag_tr]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum,
    adjointStateGrad_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [U, V, R, H]; ring

/-- Exact `fderiv` evaluation of the single-frequency classic least-squares slice as the dot
product with `adjointStateGrad`. -/
theorem fderiv_classicLSSlice_helmholtz_eq_dotProduct (L : Matrix nu nu ℝ) (ω : ℝ)
    (S : Matrix nr nu ℝ) (Q : Matrix nu ns ℝ) (D : Matrix nr ns ℝ) (m dm : nu → ℝ)
    (hu : IsUnit (helmholtzMatrix L ω m)) :
    fderiv ℝ (fun x ↦ frobeniusNormSq (forwardDataMap (helmholtzMatrix L ω) S Q x - D)) m dm =
      adjointStateGrad L ω S Q D m ⬝ᵥ dm := by
  rw [(hasFDerivAt_classicLSSlice_helmholtz L ω S Q D m hu).fderiv, dotProductCLM_apply]

/-- Multi-frequency **FWI Fréchet sensitivity / adjoint-state derivative** of `classicLSObj`
for a family of acoustic Helmholtz operators `ω ↦ helmholtzMatrix L (ωs ω)`. -/
theorem hasFDerivAt_classicLSObj_helmholtz {ι : Type*} (freqs : Finset ι)
    (L : Matrix nu nu ℝ) (ωs : ι → ℝ) (S : ι → Matrix nr nu ℝ) (Q : ι → Matrix nu ns ℝ)
    (D : ι → Matrix nr ns ℝ) (m : nu → ℝ)
    (hu : ∀ ω ∈ freqs, IsUnit (helmholtzMatrix L (ωs ω) m)) :
    HasFDerivAt (classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D)
      (dotProductCLM (∑ ω ∈ freqs, adjointStateGrad L (ωs ω) (S ω) (Q ω) (D ω) m)) m := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ ω ∈ freqs,
        frobeniusNormSq (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) x - D ω))
      (∑ ω ∈ freqs, dotProductCLM (adjointStateGrad L (ωs ω) (S ω) (Q ω) (D ω) m)) m :=
    HasFDerivAt.fun_sum fun ω hω ↦
      hasFDerivAt_classicLSSlice_helmholtz L (ωs ω) (S ω) (Q ω) (D ω) m (hu ω hω)
  have hfun : (fun x ↦ ∑ ω ∈ freqs,
      frobeniusNormSq (forwardDataMap (helmholtzMatrix L (ωs ω)) (S ω) (Q ω) x - D ω)) =
      classicLSObj freqs (fun ω ↦ helmholtzMatrix L (ωs ω)) S Q D := rfl
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun dm ↦ ?_)
  simp only [sum_apply, dotProductCLM_apply, dotProduct]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_apply, ← Finset.sum_mul]

end AdjointState

end Sensitivity

end Papers.arxiv_1504_04677
