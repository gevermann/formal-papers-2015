module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Shifted Residuals and Complementary Projectors for Jacobi–Davidson Methods

Canonical residual and projector toolkit for the Jacobi–Davidson correction equations studied by
Wu and Pang (`arXiv:1510.01073v2`, Section 1):

1. **Residuals and column-space orthogonality**: shifted residual `jdResidual`, resolvent
   recovery, dual nonsingularity, and equivalence of `Wᴴ *ᵥ v = 0` with orthogonality to
   `LinearMap.range W.mulVecLin`.
2. **Orthogonal and oblique complementary projectors**: `orthComplProj`, `rankOneOrthComplProj`,
   `obliqueComplProj`, idempotence (`isUnitaryCols_mul_conjTranspose_mul_self`,
   `isBiorthogonalPair_mul_conjTranspose_mul_self`), Hermitianness, kernel and fixed-point
   characterizations, column-space invariance, and biorthogonal oblique projector properties.

## Main declarations

- `Papers.arxiv_1510_01073.jdResidual`, `Papers.arxiv_1510_01073.inv_mulVec_jdResidual`,
  `Papers.arxiv_1510_01073.conjTranspose_mulVec_eq_zero_iff`,
  `Papers.arxiv_1510_01073.conjTranspose_mulVec_eq_zero_iff_forall_range`.
- `Papers.arxiv_1510_01073.orthComplProj`, `Papers.arxiv_1510_01073.rankOneOrthComplProj`,
  `Papers.arxiv_1510_01073.obliqueComplProj`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 1 (lines 88–171):
  - Shifted residual ${\bf r}_k = (A - \widetilde{\lambda}_k I){\bf u}_k$ (`line 111`):
    `jdResidual`.
  - Orthogonal complement projectors $I - {\bf u}_k{\bf u}_k^{\rm H}$ (Eq. (1.1)) and
    $I - WW^{\rm H}$ (Eq. (1.2)): `rankOneOrthComplProj`, `orthComplProj`.
  - Oblique complement projectors $I - \frac{{\bf q}{\bf p}^{\rm H}}{{\bf p}^{\rm H}{\bf q}}$
    (Eqs. (1.4)–(1.9)): `obliqueComplProj`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Residuals and column-space orthogonality -/

section ResidualRing
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]

/-- The shifted residual `(A - μ • 1) *ᵥ u` of an approximate eigenpair `(μ, u)` of `A`. -/
def jdResidual (A : Matrix n n 𝕜) (μ : 𝕜) (u : n → 𝕜) : n → 𝕜 :=
  (A - μ • 1) *ᵥ u

/-- Definitional expansion of `jdResidual`. -/
theorem jdResidual_def (A : Matrix n n 𝕜) (μ : 𝕜) (u : n → 𝕜) :
    jdResidual A μ u = (A - μ • 1) *ᵥ u := rfl

@[simp, grind =] theorem jdResidual_zero (A : Matrix n n 𝕜) (μ : 𝕜) :
    jdResidual A μ 0 = 0 := by simp [jdResidual_def]

@[simp, grind =] theorem jdResidual_zero_shift (A : Matrix n n 𝕜) (u : n → 𝕜) :
    jdResidual A 0 u = A *ᵥ u := by simp [jdResidual_def]

@[simp, grind =] theorem jdResidual_add (A : Matrix n n 𝕜) (μ : 𝕜) (u v : n → 𝕜) :
    jdResidual A μ (u + v) = jdResidual A μ u + jdResidual A μ v := by
  simp [jdResidual_def, mulVec_add]

@[simp, grind =] theorem jdResidual_neg (A : Matrix n n 𝕜) (μ : 𝕜) (u : n → 𝕜) :
    jdResidual A μ (-u) = -jdResidual A μ u := by
  simp [jdResidual_def, mulVec_neg]

@[simp, grind =] theorem jdResidual_sub (A : Matrix n n 𝕜) (μ : 𝕜) (u v : n → 𝕜) :
    jdResidual A μ (u - v) = jdResidual A μ u - jdResidual A μ v := by
  simp [jdResidual_def, mulVec_sub]

/-- Explicit expansion `jdResidual A μ u = A *ᵥ u - μ • u`. -/
theorem jdResidual_eq_mulVec_sub_smul (A : Matrix n n 𝕜) (μ : 𝕜) (u : n → 𝕜) :
    jdResidual A μ u = A *ᵥ u - μ • u := by
  rw [jdResidual_def, sub_mulVec, smul_mulVec, one_mulVec]

end ResidualRing

section ResidualCommRing
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

@[simp, grind =] theorem jdResidual_smul (A : Matrix n n 𝕜) (μ c : 𝕜) (u : n → 𝕜) :
    jdResidual A μ (c • u) = c • jdResidual A μ u := by
  simp [jdResidual_def, mulVec_smul]

/-- Recovering `u` from `jdResidual A μ u` via the resolvent `(A - μ • 1)⁻¹`. -/
theorem inv_mulVec_jdResidual {A : Matrix n n 𝕜} {μ : 𝕜}
    (hdet : IsUnit (A - μ • 1).det) (u : n → 𝕜) :
    (A - μ • 1)⁻¹ *ᵥ jdResidual A μ u = u := by
  rw [jdResidual_def, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Dual nonsingularity: `IsUnit (A - μ • 1).det` implies `IsUnit (Aᴴ - star μ • 1).det`. -/
theorem isUnit_det_conjTranspose_sub_star_smul [StarRing 𝕜] {A : Matrix n n 𝕜} {μ : 𝕜}
    (hdet : IsUnit (A - μ • 1).det) : IsUnit (Aᴴ - star μ • 1).det := by
  have hEq : Aᴴ - star μ • (1 : Matrix n n 𝕜) = (A - μ • 1)ᴴ := by
    simp [conjTranspose_sub, conjTranspose_smul]
  rw [hEq, det_conjTranspose]
  exact hdet.map (starRingEnd 𝕜)

/-- Recovering `p` from the dual shifted residual `jdResidual Aᴴ (star μ) p`. -/
theorem inv_conjTranspose_sub_star_smul_mulVec_jdResidual [StarRing 𝕜] {A : Matrix n n 𝕜}
    {μ : 𝕜} (hdet : IsUnit (A - μ • 1).det) (p : n → 𝕜) :
    (Aᴴ - star μ • 1)⁻¹ *ᵥ jdResidual Aᴴ (star μ) p = p :=
  inv_mulVec_jdResidual (isUnit_det_conjTranspose_sub_star_smul hdet) p

end ResidualCommRing

section ColumnSpaceAndOrthogonality

/-- Orthogonality `Wᴴ *ᵥ v = 0` holds iff every column of `W` is orthogonal to `v`. -/
theorem conjTranspose_mulVec_eq_zero_iff {n k 𝕜 : Type*} [Fintype n]
    [NonUnitalSemiring 𝕜] [StarRing 𝕜] (W : Matrix n k 𝕜) (v : n → 𝕜) :
    Wᴴ *ᵥ v = 0 ↔ ∀ j : k, star (W.col j) ⬝ᵥ v = 0 := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp [mulVec, dotProduct, conjTranspose_apply, col_apply]

/-- Over a commutative star semiring, `Wᴴ *ᵥ v = 0` holds iff `v` is orthogonal to every
vector in the column space `LinearMap.range W.mulVecLin`. -/
theorem conjTranspose_mulVec_eq_zero_iff_forall_range {n k 𝕜 : Type*} [Fintype n] [Fintype k]
    [CommSemiring 𝕜] [StarRing 𝕜] (W : Matrix n k 𝕜) (v : n → 𝕜) :
    Wᴴ *ᵥ v = 0 ↔ ∀ w ∈ LinearMap.range W.mulVecLin, star w ⬝ᵥ v = 0 := by
  constructor
  · rintro hW _ ⟨y, rfl⟩
    rw [mulVecLin_apply, star_mulVec, ← dotProduct_mulVec, hW, dotProduct_zero]
  · intro h
    rw [conjTranspose_mulVec_eq_zero_iff]
    intro j
    classical
    refine h (W.col j) ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]⟩

/-- The column space of `replicateCol (Fin 1) u` equals the line `𝕜 ∙ u`. -/
@[simp, grind =] theorem range_mulVecLin_replicateCol_fin_one {n 𝕜 : Type*} [CommSemiring 𝕜]
    (u : n → 𝕜) :
    LinearMap.range (replicateCol (Fin 1) u).mulVecLin = 𝕜 ∙ u := by
  rw [Matrix.range_mulVecLin]
  congr 1
  ext x
  have hcol : ∀ j : Fin 1, (replicateCol (Fin 1) u).col j = u := fun _ ↦ by ext i; simp
  simp [hcol, eq_comm]

end ColumnSpaceAndOrthogonality

/-! ### 2. Orthogonal and oblique complementary projectors -/

section UnitaryColsProj
variable {n k 𝕜 : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- For `W.IsUnitaryCols`, `W * Wᴴ` is idempotent. -/
theorem isUnitaryCols_mul_conjTranspose_mul_self [Ring 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} (hW : W.IsUnitaryCols) :
    (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W Wᴴ, isUnitaryCols_iff.mp hW, Matrix.one_mul]

/-- For `W.IsUnitaryCols`, `(W * Wᴴ) *ᵥ v = v ↔ v ∈ LinearMap.range W.mulVecLin`. -/
theorem isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff [CommRing 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} (hW : W.IsUnitaryCols) (v : n → 𝕜) :
    (W * Wᴴ) *ᵥ v = v ↔ v ∈ LinearMap.range W.mulVecLin := by
  refine ⟨fun h ↦ ⟨Wᴴ *ᵥ v, by simpa [mulVecLin_apply, mulVec_mulVec] using h⟩, ?_⟩
  rintro ⟨y, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, isUnitaryCols_iff.mp hW, Matrix.mul_one]

end UnitaryColsProj

section OrthComplProj
variable {n k 𝕜 : Type*} [Fintype k] [DecidableEq n] [Ring 𝕜] [StarRing 𝕜]

/-- Orthogonal complement projector `1 - W * Wᴴ` onto `(span{W})ᗮ`. -/
def orthComplProj (W : Matrix n k 𝕜) : Matrix n n 𝕜 := 1 - W * Wᴴ

/-- Definitional expansion of `orthComplProj`. -/
theorem orthComplProj_def (W : Matrix n k 𝕜) : orthComplProj W = 1 - W * Wᴴ := rfl

@[simp, grind =] theorem orthComplProj_zero : orthComplProj (0 : Matrix n k 𝕜) = 1 := by
  simp [orthComplProj_def]

@[simp, grind =] theorem orthComplProj_one [Fintype n] :
    orthComplProj (1 : Matrix n n 𝕜) = 0 := by
  simp [orthComplProj_def]

/-- `orthComplProj W` is Hermitian. -/
theorem isHermitian_orthComplProj (W : Matrix n k 𝕜) : (orthComplProj W).IsHermitian := by
  rw [IsHermitian, orthComplProj_def, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose]

@[simp, grind =] theorem conjTranspose_orthComplProj (W : Matrix n k 𝕜) :
    (orthComplProj W)ᴴ = orthComplProj W :=
  (isHermitian_orthComplProj W).eq

/-- Action of `orthComplProj W` on a vector: `(1 - W * Wᴴ) *ᵥ v = v - W *ᵥ (Wᴴ *ᵥ v)`. -/
theorem orthComplProj_mulVec [Fintype n] (W : Matrix n k 𝕜) (v : n → 𝕜) :
    orthComplProj W *ᵥ v = v - W *ᵥ (Wᴴ *ᵥ v) := by
  rw [orthComplProj_def, sub_mulVec, one_mulVec, mulVec_mulVec]

section UnitaryCols
variable [Fintype n] [DecidableEq k]

/-- For `W.IsUnitaryCols`, `orthComplProj W` is idempotent. -/
theorem isUnitaryCols_orthComplProj_mul_self {W : Matrix n k 𝕜} (hW : W.IsUnitaryCols) :
    orthComplProj W * orthComplProj W = orthComplProj W := by
  simp only [orthComplProj_def, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    isUnitaryCols_mul_conjTranspose_mul_self hW, sub_self, sub_zero]

/-- For `W.IsUnitaryCols`, `Wᴴ * orthComplProj W = 0`. -/
theorem isUnitaryCols_conjTranspose_mul_orthComplProj {W : Matrix n k 𝕜} (hW : W.IsUnitaryCols) :
    Wᴴ * orthComplProj W = 0 := by
  rw [orthComplProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    isUnitaryCols_iff.mp hW, Matrix.one_mul, sub_self]

/-- For `W.IsUnitaryCols`, `orthComplProj W * W = 0`. -/
theorem isUnitaryCols_orthComplProj_mul {W : Matrix n k 𝕜} (hW : W.IsUnitaryCols) :
    orthComplProj W * W = 0 := by
  rw [orthComplProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    isUnitaryCols_iff.mp hW, Matrix.mul_one, sub_self]

/-- For `W.IsUnitaryCols`, `orthComplProj W *ᵥ v = v ↔ Wᴴ *ᵥ v = 0`. -/
theorem isUnitaryCols_orthComplProj_mulVec_eq_self_iff {W : Matrix n k 𝕜}
    (hW : W.IsUnitaryCols) (v : n → 𝕜) :
    orthComplProj W *ᵥ v = v ↔ Wᴴ *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, mulVec_mulVec, isUnitaryCols_conjTranspose_mul_orthComplProj hW, zero_mulVec]
  · rw [orthComplProj_mulVec, h, mulVec_zero, sub_zero]

end UnitaryCols

end OrthComplProj

private lemma mul_conjTranspose_mul_eq_of_range_le {n k m 𝕜 : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜]
    {W₁ : Matrix n k 𝕜} {W₂ : Matrix n m 𝕜} (h₂ : W₂.IsUnitaryCols)
    (hle : LinearMap.range W₁.mulVecLin ≤ LinearMap.range W₂.mulVecLin) :
    W₂ * (W₂ᴴ * W₁) = W₁ := by
  rw [← Matrix.mul_assoc]
  ext i j
  have hmem : W₁.col j ∈ LinearMap.range W₂.mulVecLin := by
    apply hle
    classical
    exact ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]⟩
  have hfix := (isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff h₂ (W₁.col j)).mpr hmem
  simpa [mulVec, dotProduct, Matrix.mul_apply, col_apply] using congrFun hfix i

section OrthComplProjComm
variable {n k 𝕜 : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
  [CommRing 𝕜] [StarRing 𝕜]

/-- For `W.IsUnitaryCols`, `orthComplProj W *ᵥ v = 0 ↔ v ∈ LinearMap.range W.mulVecLin`. -/
theorem isUnitaryCols_orthComplProj_mulVec_eq_zero_iff {W : Matrix n k 𝕜}
    (hW : W.IsUnitaryCols) (v : n → 𝕜) :
    orthComplProj W *ᵥ v = 0 ↔ v ∈ LinearMap.range W.mulVecLin := by
  rw [orthComplProj_def, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm,
    isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hW]

/-- Any two unitary-column matrices with the same column space induce the same orthogonal
complement projector `1 - W * Wᴴ`. -/
theorem orthComplProj_eq_of_range_eq {m : Type*} [Fintype m] [DecidableEq m]
    {W₁ : Matrix n k 𝕜} {W₂ : Matrix n m 𝕜}
    (h₁ : W₁.IsUnitaryCols) (h₂ : W₂.IsUnitaryCols)
    (hr : LinearMap.range W₁.mulVecLin = LinearMap.range W₂.mulVecLin) :
    orthComplProj W₁ = orthComplProj W₂ := by
  have h12 : W₂ * (W₂ᴴ * W₁) = W₁ := mul_conjTranspose_mul_eq_of_range_le h₂ hr.le
  have h21 : W₁ * (W₁ᴴ * W₂) = W₂ := mul_conjTranspose_mul_eq_of_range_le h₁ hr.symm.le
  have hproj : W₁ * W₁ᴴ = W₂ * W₂ᴴ := by
    calc W₁ * W₁ᴴ = W₁ * (W₂ * (W₂ᴴ * W₁))ᴴ := by rw [h12]
      _ = W₁ * ((W₁ᴴ * W₂) * W₂ᴴ) := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (W₁ * (W₁ᴴ * W₂)) * W₂ᴴ := by simp only [Matrix.mul_assoc]
      _ = W₂ * W₂ᴴ := by rw [h21]
  rw [orthComplProj_def, orthComplProj_def, hproj]

end OrthComplProjComm

/-- `replicateCol (Fin 1) u` has unitary columns iff `star u ⬝ᵥ u = 1`. -/
theorem isUnitaryCols_replicateCol_fin_one_iff {n 𝕜 : Type*}
    [Fintype n] [Ring 𝕜] [StarRing 𝕜] (u : n → 𝕜) :
    (replicateCol (Fin 1) u).IsUnitaryCols ↔ star u ⬝ᵥ u = 1 := by
  rw [isUnitaryCols_iff, conjTranspose_replicateCol, replicateRow_mul_replicateCol]
  constructor
  · intro h
    simpa using congrFun (congrFun h 0) 0
  · intro h
    ext i j
    fin_cases i
    fin_cases j
    simp [h]

section RankOneOrthComplProj
variable {n 𝕜 : Type*} [DecidableEq n] [Ring 𝕜] [StarRing 𝕜]

/-- Rank-one orthogonal complement projector `1 - u * uᴴ` (`1 - vecMulVec u (star u)`). -/
def rankOneOrthComplProj (u : n → 𝕜) : Matrix n n 𝕜 := 1 - vecMulVec u (star u)

/-- Definitional expansion of `rankOneOrthComplProj`. -/
theorem rankOneOrthComplProj_def (u : n → 𝕜) :
    rankOneOrthComplProj u = 1 - vecMulVec u (star u) := rfl

@[simp, grind =] theorem rankOneOrthComplProj_zero :
    rankOneOrthComplProj (0 : n → 𝕜) = 1 := by
  simp [rankOneOrthComplProj_def]

/-- `rankOneOrthComplProj u` is Hermitian. -/
theorem isHermitian_rankOneOrthComplProj (u : n → 𝕜) :
    (rankOneOrthComplProj u).IsHermitian := by
  rw [IsHermitian, rankOneOrthComplProj_def, conjTranspose_sub, conjTranspose_one,
    conjTranspose_vecMulVec, star_star]

@[simp, grind =] theorem conjTranspose_rankOneOrthComplProj (u : n → 𝕜) :
    (rankOneOrthComplProj u)ᴴ = rankOneOrthComplProj u :=
  (isHermitian_rankOneOrthComplProj u).eq

/-- Bridge between the multi-column projector on `replicateCol (Fin 1) u` and
`rankOneOrthComplProj u`. -/
@[simp, grind =] theorem orthComplProj_replicateCol_fin_one (u : n → 𝕜) :
    orthComplProj (replicateCol (Fin 1) u) = rankOneOrthComplProj u := by
  rw [orthComplProj_def, rankOneOrthComplProj_def, conjTranspose_replicateCol]
  congr 1
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply]

end RankOneOrthComplProj

section RankOneOrthComplProjComm
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- Action of `rankOneOrthComplProj u` on `x`: `x - (star u ⬝ᵥ x) • u`. -/
theorem rankOneOrthComplProj_mulVec (u x : n → 𝕜) :
    rankOneOrthComplProj u *ᵥ x = x - (star u ⬝ᵥ x) • u := by
  rw [rankOneOrthComplProj_def, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- When `star u ⬝ᵥ u = 1`, `rankOneOrthComplProj u` is idempotent. -/
theorem rankOneOrthComplProj_mul_self {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) :
    rankOneOrthComplProj u * rankOneOrthComplProj u = rankOneOrthComplProj u := by
  rw [← orthComplProj_replicateCol_fin_one]
  exact isUnitaryCols_orthComplProj_mul_self ((isUnitaryCols_replicateCol_fin_one_iff u).mpr hu)

/-- When `star u ⬝ᵥ u = 1`, `rankOneOrthComplProj u *ᵥ v = v ↔ star u ⬝ᵥ v = 0`. -/
theorem rankOneOrthComplProj_mulVec_eq_self_iff {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1)
    (v : n → 𝕜) :
    rankOneOrthComplProj u *ᵥ v = v ↔ star u ⬝ᵥ v = 0 := by
  rw [← orthComplProj_replicateCol_fin_one]
  have h := isUnitaryCols_orthComplProj_mulVec_eq_self_iff
    ((isUnitaryCols_replicateCol_fin_one_iff u).mpr hu) v
  rw [conjTranspose_mulVec_eq_zero_iff] at h
  have hcol : (replicateCol (Fin 1) u).col 0 = u := by ext i; simp
  simpa [hcol] using h

/-- When `star u ⬝ᵥ u = 1`, `rankOneOrthComplProj u *ᵥ w = 0 ↔ w ∈ 𝕜 ∙ u`. -/
theorem rankOneOrthComplProj_mulVec_eq_zero_iff {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1)
    (w : n → 𝕜) :
    rankOneOrthComplProj u *ᵥ w = 0 ↔ w ∈ 𝕜 ∙ u := by
  rw [← orthComplProj_replicateCol_fin_one,
    isUnitaryCols_orthComplProj_mulVec_eq_zero_iff
      ((isUnitaryCols_replicateCol_fin_one_iff u).mpr hu),
    range_mulVecLin_replicateCol_fin_one]

/-- When `star u ⬝ᵥ u = 1`, `rankOneOrthComplProj u *ᵥ u = 0`. -/
theorem rankOneOrthComplProj_mulVec_self {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) :
    rankOneOrthComplProj u *ᵥ u = 0 :=
  (rankOneOrthComplProj_mulVec_eq_zero_iff hu u).mpr (Submodule.mem_span_singleton_self u)

end RankOneOrthComplProjComm

section ObliqueComplProj
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜] [StarRing 𝕜]

/-- Rank-one oblique complement projector `1 - (star p ⬝ᵥ q)⁻¹ • vecMulVec q (star p)`
along `q` orthogonal to `p`. -/
def obliqueComplProj (q p : n → 𝕜) : Matrix n n 𝕜 :=
  1 - (star p ⬝ᵥ q)⁻¹ • vecMulVec q (star p)

/-- Definitional expansion of `obliqueComplProj`. -/
theorem obliqueComplProj_def (q p : n → 𝕜) :
    obliqueComplProj q p = 1 - (star p ⬝ᵥ q)⁻¹ • vecMulVec q (star p) := rfl

/-- Action of `obliqueComplProj q p` on `x`: `x - ((star p ⬝ᵥ x) / (star p ⬝ᵥ q)) • q`. -/
theorem obliqueComplProj_mulVec (q p x : n → 𝕜) :
    obliqueComplProj q p *ᵥ x = x - ((star p ⬝ᵥ x) / (star p ⬝ᵥ q)) • q := by
  rw [obliqueComplProj_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul, div_eq_inv_mul]

/-- Simplification of `obliqueComplProj q p` when `star p ⬝ᵥ q = 1`. -/
@[simp, grind =] theorem obliqueComplProj_of_dotProduct_eq_one {q p : n → 𝕜}
    (hpq : star p ⬝ᵥ q = 1) :
    obliqueComplProj q p = 1 - vecMulVec q (star p) := by
  rw [obliqueComplProj_def, hpq, inv_one, one_smul]

/-- Simplification of `obliqueComplProj q p` when `star q ⬝ᵥ p = 1`. -/
theorem obliqueComplProj_of_dotProduct_symm_eq_one {q p : n → 𝕜}
    (hqp : star q ⬝ᵥ p = 1) :
    obliqueComplProj q p = 1 - vecMulVec q (star p) := by
  have hpq : star p ⬝ᵥ q = 1 := by
    rw [star_dotProduct, hqp, star_one]
  exact obliqueComplProj_of_dotProduct_eq_one hpq

/-- Conjugate transpose duality: `(obliqueComplProj q p)ᴴ = obliqueComplProj p q`. -/
@[simp, grind =] theorem conjTranspose_obliqueComplProj (q p : n → 𝕜) :
    (obliqueComplProj q p)ᴴ = obliqueComplProj p q := by
  have hstar : star (star p ⬝ᵥ q) = star q ⬝ᵥ p := by
    rw [star_dotProduct, star_star]
  rw [obliqueComplProj_def, obliqueComplProj_def, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, star_inv₀, hstar, conjTranspose_vecMulVec, star_star]

/-- When `star p ⬝ᵥ q ≠ 0`, `obliqueComplProj q p` is idempotent. -/
theorem obliqueComplProj_mul_self {q p : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0) :
    obliqueComplProj q p * obliqueComplProj q p = obliqueComplProj q p := by
  simp only [obliqueComplProj_def, sub_mul, mul_sub, Matrix.one_mul,
    smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hpq, mul_one, sub_self, sub_zero]

/-- When `star p ⬝ᵥ q ≠ 0`, `obliqueComplProj q p *ᵥ s = s ↔ star p ⬝ᵥ s = 0`. -/
theorem obliqueComplProj_mulVec_eq_self_iff {q p : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0) (s : n → 𝕜) :
    obliqueComplProj q p *ᵥ s = s ↔ star p ⬝ᵥ s = 0 := by
  rw [obliqueComplProj_mulVec, sub_eq_self, smul_eq_zero, div_eq_zero_iff]
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hpq
  simp [hq0, hpq]

/-- When `star p ⬝ᵥ q ≠ 0`, `obliqueComplProj q p *ᵥ w = 0 ↔ w ∈ 𝕜 ∙ q`. -/
theorem obliqueComplProj_mulVec_eq_zero_iff {q p : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0) (w : n → 𝕜) :
    obliqueComplProj q p *ᵥ w = 0 ↔ w ∈ 𝕜 ∙ q := by
  rw [obliqueComplProj_mulVec, sub_eq_zero, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨(star p ⬝ᵥ w) / (star p ⬝ᵥ q), h.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hpq]

/-- When `star p ⬝ᵥ q ≠ 0`, `obliqueComplProj q p *ᵥ q = 0`. -/
theorem obliqueComplProj_mulVec_self {q p : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0) :
    obliqueComplProj q p *ᵥ q = 0 :=
  (obliqueComplProj_mulVec_eq_zero_iff hpq q).mpr (Submodule.mem_span_singleton_self q)

/-- Every vector in the image of `obliqueComplProj q p` is orthogonal to `p` when
`star p ⬝ᵥ q ≠ 0`. -/
theorem dotProduct_star_obliqueComplProj_mulVec {q p : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0)
    (x : n → 𝕜) :
    star p ⬝ᵥ (obliqueComplProj q p *ᵥ x) = 0 := by
  rw [obliqueComplProj_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hpq, sub_self]

end ObliqueComplProj

section BiorthogonalProjector
variable {n k 𝕜 : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Ring 𝕜] [StarRing 𝕜]

/-- For a biorthogonal pair `(Q, P)` (`Pᴴ * Q = 1`), the oblique projector `Q * Pᴴ` is
idempotent. -/
theorem isBiorthogonalPair_mul_conjTranspose_mul_self {Q P : Matrix n k 𝕜}
    (hQP : IsBiorthogonalPair Q P) :
    (Q * Pᴴ) * (Q * Pᴴ) = Q * Pᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ Q Pᴴ, isBiorthogonalPair_iff.mp hQP, Matrix.one_mul]

end BiorthogonalProjector

section BiorthogonalProjectorComm
variable {n k 𝕜 : Type*} [Fintype n] [Fintype k] [DecidableEq k] [CommRing 𝕜] [StarRing 𝕜]

/-- For a biorthogonal pair `(Q, P)` (`Pᴴ * Q = 1`), a vector `x` lies in
`LinearMap.range Q.mulVecLin` iff `(Q * Pᴴ) *ᵥ x = x`. -/
theorem isBiorthogonalPair_mul_conjTranspose_mulVec_eq_self_iff {Q P : Matrix n k 𝕜}
    (hQP : IsBiorthogonalPair Q P) (x : n → 𝕜) :
    x ∈ LinearMap.range Q.mulVecLin ↔ (Q * Pᴴ) *ᵥ x = x := by
  refine ⟨?_, fun h ↦ ⟨Pᴴ *ᵥ x, by simpa [mulVecLin_apply, mulVec_mulVec] using h⟩⟩
  rintro ⟨c, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, isBiorthogonalPair_iff.mp hQP,
    Matrix.mul_one]

end BiorthogonalProjectorComm

end Papers.arxiv_1510_01073
