module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Eigenspace.Defective
public import Papers.arxiv_1510_01073.Existence

/-!
# Computable Stagnation Criterion, Defective Ritz Necessity, and Examples 2–3

Formalization of Example 2 (`lines 556–599`), Theorem 3.2 (Eq. (3.5)), Theorem 3.3
(Eqs. (3.6)–(3.8)), and Example 3 (`lines 709–748`) in Section 3 ("On stagnation of the
Jacobi-Davidson methods") of Wu and Pang (`arXiv:1510.01073v2`, lines 556–748):

1. **Example 2 (`lines 556–599`)**: concrete `4 × 4` complex matrix where `1` is a defective Ritz
   value (`upperJordanBlockTwo 1`), the correction equation has a unique solution
   `v = ![0, -3, 0, 0] ∈ span{V₂}`, and `(V₃ * B₂₂ * V₃ᴴ) *ᵥ r = 0`.
2. **Computable expansion criterion (Theorem 3.2, Eq. (3.5))**:
   `v ∉ span{V} ↔ u ∉ span{(A - μ I) V}`, together with the line-614 multiplier counterexample.
3. **Defective Ritz value necessity (Theorem 3.3, Eqs. (3.6)–(3.8))**: stagnation implies
   `(Vᴴ * A * V).IsDefectiveEigenvalue μ`, with non-stagnation corollaries for Hermitian matrices,
   Hermitian projections, and simple eigenvalues.
4. **Example 3 (`lines 709–748`)**: concrete `4 × 4` complex witness where `1` is a defective
   eigenvalue of `V₂ᴴ * A * V₂`, yet the correction equation has a unique non-stagnating solution
   `v = ![0, -4 / 7, -3 / 7, 1 / 7] ∉ span{V₂}`.

## Main declarations

- `Papers.arxiv_1510_01073.example2A`, `Papers.arxiv_1510_01073.example2V`,
  `Papers.arxiv_1510_01073.example2U`, `Papers.arxiv_1510_01073.example2V₂`,
  `Papers.arxiv_1510_01073.example2V₃`, `Papers.arxiv_1510_01073.example2_isRitzPair`,
  `Papers.arxiv_1510_01073.example2_isDefectiveEigenvalue`,
  `Papers.arxiv_1510_01073.example2_unique_sol`, `Papers.arxiv_1510_01073.example2_stagnates`,
  `Papers.arxiv_1510_01073.example2_block_op_eq`,
  `Papers.arxiv_1510_01073.example2_block_annihilates`.
- `Papers.arxiv_1510_01073.jd_notMem_range_iff_notMem_range_mul`,
  `Papers.arxiv_1510_01073.example2_line614_counterexample`,
  `Papers.arxiv_1510_01073.isDefectiveEigenvalue_of_jd_mem_range`,
  `Papers.arxiv_1510_01073.jd_notMem_range_of_not_isDefectiveEigenvalue`,
  `Papers.arxiv_1510_01073.jd_notMem_range_of_isHermitian_proj`,
  `Papers.arxiv_1510_01073.jd_notMem_range_of_isHermitian`,
  `Papers.arxiv_1510_01073.jd_notMem_range_of_isSimpleEigenvalue`.
- `Papers.arxiv_1510_01073.example3A`, `Papers.arxiv_1510_01073.example3V`,
  `Papers.arxiv_1510_01073.example3U`, `Papers.arxiv_1510_01073.example3_isRitzPair`,
  `Papers.arxiv_1510_01073.example3_isDefectiveEigenvalue`,
  `Papers.arxiv_1510_01073.example3_unique_sol`,
  `Papers.arxiv_1510_01073.example3_not_stagnates`,
  `Papers.arxiv_1510_01073.example3_defective_not_sufficient`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 3 (lines 556–748):
  - Example 2 (`lines 556–599`): `example2_isRitzPair`, `example2_isDefectiveEigenvalue`,
    `example2_unique_sol`, `example2_stagnates`, `example2_block_op_eq`,
    `example2_block_annihilates`.
  - Theorem 3.2 (Eq. (3.5), lines 603–628): `jd_notMem_range_iff_notMem_range_mul`.
  - Theorem 3.3 (Eqs. (3.6)–(3.8), lines 634–706): `isDefectiveEigenvalue_of_jd_mem_range`.
  - Example 3 (`lines 709–748`): `example3_isRitzPair`, `example3_isDefectiveEigenvalue`,
    `example3_unique_sol`, `example3_not_stagnates`, `example3_defective_not_sufficient`.

## Formalization notes

- Section 3, line 614 of `main.tex` (proof of Theorem 3.2) prints
  $\alpha = \frac{{\bf u}_k^{\rm H}(A - \widetilde{\lambda}_k I)^{-1}{\bf u}_k}
  {{\bf u}_k^{\rm H}(A - \widetilde{\lambda}_k I)^{-1}{\bf u}_k} = 1$;
  the actual multiplier is
  $\alpha = \frac{1}{{\bf u}_k^{\rm H}(A - \widetilde{\lambda}_k I)^{-1}{\bf u}_k}$
  (`example2_line614_counterexample`).
- Section 1, line 177 and Section 3, line 633 informally describe defectiveness of
  $\widetilde{\lambda}_k$ as a "sufficient condition" for stagnation before stating Theorem 3.3
  (`stagnates → defective`) and disproving sufficiency in Example 3
  (`example3_defective_not_sufficient`).
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Concrete stagnation witness (Example 2, lines 556–599) -/

section ExampleTwo

/-- The `4 × 4` matrix from Example 2 (`lines 559–561`). -/
noncomputable def example2A : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1     | 0, 2 => 2     | 0, 3 => 3
    | 1, 0 => 0 | 1, 1 => 1     | 1, 2 => 2     | 1, 3 => -1
    | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => -2    | 2, 3 => 2
    | 3, 0 => 1 | 3, 1 => 1 / 3 | 3, 2 => 4 / 3 | _, _ => 0

/-- Definitional expansion of `example2A`. -/
theorem example2A_def : example2A = Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1     | 0, 2 => 2     | 0, 3 => 3
    | 1, 0 => 0 | 1, 1 => 1     | 1, 2 => 2     | 1, 3 => -1
    | 2, 0 => 0 | 2, 1 => 0     | 2, 2 => -2    | 2, 3 => 2
    | 3, 0 => 1 | 3, 1 => 1 / 3 | 3, 2 => 4 / 3 | _, _ => 0 := rfl

/-- The `4 × 2` orthonormal basis `V₂` from Example 2 (`lines 565–567`). -/
def example2V : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional expansion of `example2V`. -/
theorem example2V_def :
    example2V = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := rfl

/-- The unit Ritz vector `u₂ = ![1, 0, 0, 0]` from Example 2 (`line 569`). -/
def example2U : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- Definitional expansion of `example2U`. -/
theorem example2U_def : example2U = ![1, 0, 0, 0] := rfl

/-- The complementary subspace column `V₂_hat = [0, 1, 0, 0]ᵀ` in `V = [u₂, V₂_hat]`. -/
def example2V₂ : Matrix (Fin 4) (Fin 1) ℂ := replicateCol (Fin 1) ![0, 1, 0, 0]

/-- Definitional expansion of `example2V₂`. -/
theorem example2V₂_def : example2V₂ = replicateCol (Fin 1) ![0, 1, 0, 0] := rfl

/-- The orthogonal complement block `V₃_hat = [e₃, e₄]` from Example 2 (`lines 572–577`). -/
def example2V₃ : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0

/-- Definitional expansion of `example2V₃`. -/
theorem example2V₃_def :
    example2V₃ = Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0 := rfl

/-- `(1, example2U)` is a Ritz pair of `example2A` relative to `example2V`. -/
theorem example2_isRitzPair : IsRitzPair example2A example2V 1 example2U := by
  rw [isRitzPair_iff]
  refine ⟨?_, ⟨![1, 0], ?_⟩, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2V_def, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [example2V_def, example2U_def, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [example2U_def, dotProduct, Fin.sum_univ_four]
  · ext j; fin_cases j <;>
      norm_num [example2A_def, example2V_def, example2U_def, jdResidual_def, mulVec, dotProduct,
        Fin.sum_univ_four]

/-- `1` is a defective eigenvalue of the projected matrix `example2Vᴴ * example2A * example2V`
(`upperJordanBlockTwo 1`). -/
theorem example2_isDefectiveEigenvalue :
    (example2Vᴴ * example2A * example2V).IsDefectiveEigenvalue 1 := by
  have hJ : example2Vᴴ * example2A * example2V = upperJordanBlockTwo 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2A_def, example2V_def, upperJordanBlockTwo_apply, Matrix.mul_apply,
        Fin.sum_univ_four]
  rw [hJ]
  exact isDefectiveEigenvalue_upperJordanBlockTwo 1

private noncomputable def example2A_inv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1 / 3 | 0, 1 => 14 / 3 | 0, 2 => 10 / 3 | 0, 3 => 1
    | 1, 0 => 1      | 1, 1 => -13    | 1, 2 => -8     | 1, 3 => 0
    | 2, 0 => 0      | 2, 1 => 2      | 2, 2 => 1      | 2, 3 => 0
    | 3, 0 => 0      | 3, 1 => 3      | 3, 2 => 2      | _, _ => 0

private lemma example2_mul_inv :
    (example2A - (1 : ℂ) • 1) * example2A_inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example2A_def, example2A_inv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `1` is not an eigenvalue of `example2A`: `IsUnit (example2A - 1 • 1).det`. -/
theorem example2_isUnit_det : IsUnit (example2A - (1 : ℂ) • 1).det := by
  have hdetmul := congrArg Matrix.det example2_mul_inv
  rw [det_mul, det_one] at hdetmul
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)

/-- In Example 2, `jdResidual example2A 1 example2U = ![0, 0, 0, 1]`. -/
theorem example2_jdResidual : jdResidual example2A 1 example2U = ![0, 0, 0, 1] := by
  ext i
  fin_cases i <;>
    norm_num [example2A_def, example2U_def, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- In Example 2, `[example2U, fromCols example2V₂ example2V₃]` forms a unitary complement. -/
theorem example2_isUnitaryCompl :
    IsUnitaryCompl (replicateCol (Fin 1) example2U) (fromCols example2V₂ example2V₃) := by
  rw [isUnitaryCompl_iff, isUnitaryCols_iff, isUnitaryCols_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [example2U_def, Matrix.mul_apply, Fin.sum_univ_four]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [example2V₂_def, example2V₃_def, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [example2U_def, example2V₂_def, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j; fin_cases i; fin_cases j <;>
        simp [example2U_def, example2V₃_def, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2U_def, example2V₂_def, example2V₃_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]

/-- In Example 2, `v = ![0, -3, 0, 0]` is the unique solution of the Jacobi–Davidson correction
equation. -/
theorem example2_unique_sol :
    IsJDCorrectionSol example2A 1 example2U ![0, -3, 0, 0] ∧
      ∃! v : Fin 4 → ℂ, IsJDCorrectionSol example2A 1 example2U v := by
  have hinv_u : (example2A - (1 : ℂ) • 1)⁻¹ *ᵥ example2U = ![-1 / 3, 1, 0, 0] := by
    rw [inv_eq_right_inv example2_mul_inv]
    ext i; fin_cases i <;>
      norm_num [example2A_inv, example2U_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hquad : star example2U ⬝ᵥ ((example2A - (1 : ℂ) • 1)⁻¹ *ᵥ example2U) = -1 / 3 := by
    rw [hinv_u]
    norm_num [example2U_def, dotProduct, Fin.sum_univ_four]
  have hne : star example2U ⬝ᵥ ((example2A - (1 : ℂ) • 1)⁻¹ *ᵥ example2U) ≠ 0 := by
    rw [hquad]; norm_num
  obtain ⟨v, hv, hv_uniq⟩ :=
    (jd_existsUnique_sol_iff example2_isRitzPair example2_isUnit_det).mpr hne
  have hv_eq : v = ![0, -3, 0, 0] := by
    rw [jd_unique_sol_eq example2_isRitzPair example2_isUnit_det hv, hquad, hinv_u]
    ext i; fin_cases i <;> norm_num [example2U_def]
  rw [hv_eq] at hv hv_uniq
  exact ⟨hv, ![0, -3, 0, 0], hv, hv_uniq⟩

/-- In Example 2, the unique solution `v = ![0, -3, 0, 0]` lies in
`LinearMap.range example2V.mulVecLin` (Jacobi–Davidson stagnates). -/
theorem example2_stagnates :
    (![0, -3, 0, 0] : Fin 4 → ℂ) ∈ LinearMap.range example2V.mulVecLin := by
  refine ⟨![0, -3], ?_⟩
  ext i; fin_cases i <;> simp [example2V_def, mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def example2B_inv : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ :=
  fromBlocks
    (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ j ↦ if j = 0 then 2 else 3)
    (Matrix.of fun i _ ↦ if i = 0 then 2 else 3)
    (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 2 else 0)

private lemma example2_bot_mul_inv :
    ((fromCols example2V₂ example2V₃)ᴴ * (example2A - (1 : ℂ) • 1) *
      fromCols example2V₂ example2V₃) * example2B_inv = 1 := by
  let M_bot : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ :=
    fromBlocks
      (Matrix.of fun _ _ ↦ 0)
      (Matrix.of fun _ j ↦ if j = 0 then 2 else -1)
      (Matrix.of fun i _ ↦ if i = 0 then 0 else 1 / 3)
      (Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -3 else if i = 0 ∧ j = 1 then 2 else
        if i = 1 ∧ j = 0 then 4 / 3 else -1)
  have hM : ((fromCols example2V₂ example2V₃)ᴴ * (example2A - (1 : ℂ) • 1) *
      fromCols example2V₂ example2V₃) = M_bot := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [example2A_def, example2V₂_def, example2V₃_def, M_bot, Matrix.mul_apply,
        Fin.sum_univ_four]
  rw [hM]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [M_bot, example2B_inv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Explicit matrix formula (`line 595`) for `V₃ * B₂₂ * V₃ᴴ` in Example 2. -/
theorem example2_block_op_eq :
    let B₂₂ := ((fromCols example2V₂ example2V₃)ᴴ * (example2A - (1 : ℂ) • 1) *
      fromCols example2V₂ example2V₃)⁻¹.toBlocks₂₂
    example2V₃ * B₂₂ * example2V₃ᴴ =
      Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else if i = 3 ∧ j = 2 then 2 else 0 := by
  dsimp only
  have hinv := inv_eq_right_inv example2_bot_mul_inv
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example2V₃_def, example2B_inv, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- In Example 2, `V₃ * B₂₂ * V₃ᴴ` annihilates `jdResidual example2A 1 example2U`. -/
theorem example2_block_annihilates :
    let B₂₂ := ((fromCols example2V₂ example2V₃)ᴴ * (example2A - (1 : ℂ) • 1) *
      fromCols example2V₂ example2V₃)⁻¹.toBlocks₂₂
    (example2V₃ * B₂₂ * example2V₃ᴴ) *ᵥ jdResidual example2A 1 example2U = 0 := by
  dsimp only
  rw [example2_block_op_eq, example2_jdResidual]
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]

end ExampleTwo

/-! ### 2. Computable non-stagnation criterion (Theorem 3.2) and defective Ritz value necessity
(Theorem 3.3) -/

section ComputableStagnationAndDefective
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Field 𝕜] [StarRing 𝕜]

/-- **Theorem 3.2 (Eq. (3.5))**: for a Ritz pair `(μ, u)` on `V` with `A - μ • 1`
nonsingular and solution `v` of `IsJDCorrectionSol A μ u v`, expansion succeeds iff `u` lies
outside `LinearMap.range ((A - μ • 1) * V).mulVecLin`. -/
theorem jd_notMem_range_iff_notMem_range_mul {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v) :
    v ∉ LinearMap.range V.mulVecLin ↔ u ∉ LinearMap.range ((A - μ • 1) * V).mulVecLin := by
  have hne : star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0 := by
    intro h0
    exact (jd_no_sol_iff hRitz hdet).mpr h0 v hv
  set α : 𝕜 := (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹
  have hα : α ≠ 0 := inv_ne_zero hne
  have hv_eq := jd_unique_sol_eq hRitz hdet hv
  have huV : u ∈ LinearMap.range V.mulVecLin := (isRitzPair_iff.mp hRitz).2.1
  refine not_congr ?_
  rw [hv_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ huV, Submodule.smul_mem_iff _ hα]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [mulVecLin_apply] at hy ⊢
    calc ((A - μ • 1) * V) *ᵥ y = (A - μ • 1) *ᵥ (V *ᵥ y) := by rw [mulVec_mulVec]
      _ = (A - μ • 1) *ᵥ ((A - μ • 1)⁻¹ *ᵥ u) := by rw [hy]
      _ = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [mulVecLin_apply] at hy ⊢
    calc V *ᵥ y = (A - μ • 1)⁻¹ *ᵥ ((A - μ • 1) *ᵥ (V *ᵥ y)) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = (A - μ • 1)⁻¹ *ᵥ u := by rw [mulVec_mulVec y (A - μ • 1) V, hy]

/-- Formalization note witness for Section 3, line 614 (`main.tex`): in
Example 2, replacing `(star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ = -3` with line 614's formula `1`
fails to solve the correction equation and disagrees with `![0, -3, 0, 0]`. -/
theorem example2_line614_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (V : Matrix (Fin 4) (Fin 2) ℂ)
      (μ : ℂ) (u v : Fin 4 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧ IsJDCorrectionSol A μ u v ∧
        -u + (1 : ℂ) • ((A - μ • 1)⁻¹ *ᵥ u) ≠ v ∧
        star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 1 := by
  have hinv_u : (example2A - (1 : ℂ) • 1)⁻¹ *ᵥ example2U = ![-1 / 3, 1, 0, 0] := by
    rw [inv_eq_right_inv example2_mul_inv]
    ext i; fin_cases i <;>
      norm_num [example2A_inv, example2U_def, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨example2A, example2V, 1, example2U, ![0, -3, 0, 0], example2_isRitzPair,
    example2_isUnit_det, example2_unique_sol.1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [hinv_u] at h0
    norm_num [example2U_def] at h0
  · rw [hinv_u]
    norm_num [example2U_def, dotProduct, Fin.sum_univ_four]

/-- **Theorem 3.3**: if the Jacobi–Davidson method stagnates
(`v ∈ LinearMap.range V.mulVecLin`), then `μ` is a defective eigenvalue of the projected matrix
`Vᴴ * A * V`. -/
theorem isDefectiveEigenvalue_of_jd_mem_range {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v) (hstagnate : v ∈ LinearMap.range V.mulVecLin) :
    (Vᴴ * A * V).IsDefectiveEigenvalue μ := by
  have hu_mem : u ∈ LinearMap.range ((A - μ • 1) * V).mulVecLin :=
    not_not.mp ((jd_notMem_range_iff_notMem_range_mul hRitz hdet hv).not.mp (not_not.mpr hstagnate))
  obtain ⟨h, hh⟩ := hu_mem
  obtain ⟨_, hy1, hy_eig⟩ := hRitz.conjTranspose_mulVec_spec
  set y : k → 𝕜 := Vᴴ *ᵥ u
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hy1
    exact zero_ne_one hy1
  have hV_cols : Vᴴ * V = 1 := isUnitaryCols_iff.mp (isRitzPair_iff.mp hRitz).1
  have hproj_sub : Vᴴ * ((A - μ • 1) * V) = Vᴴ * A * V - μ • 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV_cols]
  have hTh : (Vᴴ * A * V - μ • 1) *ᵥ h = y := by
    rw [← hproj_sub, ← mulVec_mulVec h Vᴴ ((A - μ • 1) * V)]
    rw [mulVecLin_apply] at hh
    rw [hh]
  have hTy : (Vᴴ * A * V - μ • 1) *ᵥ y = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hy_eig, sub_self]
  rw [isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero]
  refine ⟨h, by rw [hTh]; exact hy_ne, ?_⟩
  rw [sq, ← mulVec_mulVec h (Vᴴ * A * V - μ • 1) (Vᴴ * A * V - μ • 1), hTh, hTy]

/-- Contrapositive of Theorem 3.3: if `μ` is not a defective eigenvalue of `Vᴴ * A * V`, then the
Jacobi–Davidson correction equation cannot stagnate. -/
theorem jd_notMem_range_of_not_isDefectiveEigenvalue {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v)
    (hnondef : ¬ (Vᴴ * A * V).IsDefectiveEigenvalue μ) :
    v ∉ LinearMap.range V.mulVecLin :=
  fun hmem ↦ hnondef (isDefectiveEigenvalue_of_jd_mem_range hRitz hdet hv hmem)

/-- If `μ` is a simple eigenvalue of `Vᴴ * A * V`, then Jacobi–Davidson cannot stagnate. -/
theorem jd_notMem_range_of_isSimpleEigenvalue {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v)
    (hsimple : (Vᴴ * A * V).HasSimpleEigenvalue μ) :
    v ∉ LinearMap.range V.mulVecLin :=
  jd_notMem_range_of_not_isDefectiveEigenvalue hRitz hdet hv
    (Module.End.IsSimpleEigenvalue.not_isDefectiveEigenvalue
      ((hasSimpleEigenvalue_def _ _).mp hsimple))

end ComputableStagnationAndDefective

section HermitianNonStagnation
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [RCLike 𝕜]

/-- Over `[RCLike 𝕜]`, if the projected matrix `Vᴴ * A * V` is Hermitian, Jacobi–Davidson cannot
stagnate. -/
theorem jd_notMem_range_of_isHermitian_proj {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v) (hHerm : (Vᴴ * A * V).IsHermitian) :
    v ∉ LinearMap.range V.mulVecLin :=
  jd_notMem_range_of_not_isDefectiveEigenvalue hRitz hdet hv (hHerm.not_isDefectiveEigenvalue μ)

/-- Over `[RCLike 𝕜]`, if `A` is Hermitian, Jacobi–Davidson cannot stagnate. -/
theorem jd_notMem_range_of_isHermitian {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v) (hHerm : A.IsHermitian) :
    v ∉ LinearMap.range V.mulVecLin := by
  refine jd_notMem_range_of_isHermitian_proj hRitz hdet hv ?_
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hHerm.eq,
    Matrix.mul_assoc]

end HermitianNonStagnation

/-! ### 3. Concrete non-stagnation witness with defective Ritz value (Example 3, lines 709–748) -/

section ExampleThree

/-- The `4 × 4` matrix from Example 3 (`lines 712–714`). -/
noncomputable def example3A : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 5
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 6
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 7
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 4 | _, _ => 8

/-- Definitional expansion of `example3A`. -/
theorem example3A_def : example3A = Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 5
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 6
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 7
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 4 | _, _ => 8 := rfl

/-- The `4 × 2` orthonormal basis `V₂` from Example 3 (`lines 718–720`). -/
def example3V : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional expansion of `example3V`. -/
theorem example3V_def :
    example3V = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := rfl

/-- The unit Ritz vector `u₂ = ![1, 0, 0, 0]` from Example 3 (`line 722`). -/
def example3U : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- Definitional expansion of `example3U`. -/
theorem example3U_def : example3U = ![1, 0, 0, 0] := rfl

/-- `(1, example3U)` is a Ritz pair of `example3A` relative to `example3V`. -/
theorem example3_isRitzPair : IsRitzPair example3A example3V 1 example3U := by
  rw [isRitzPair_iff]
  refine ⟨?_, ⟨![1, 0], ?_⟩, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example3V_def, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [example3V_def, example3U_def, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [example3U_def, dotProduct, Fin.sum_univ_four]
  · ext j; fin_cases j <;>
      norm_num [example3A_def, example3V_def, example3U_def, jdResidual_def, mulVec, dotProduct,
        Fin.sum_univ_four]

/-- `1` is a defective eigenvalue of `example3Vᴴ * example3A * example3V`
(`upperJordanBlockTwo 1`). -/
theorem example3_isDefectiveEigenvalue :
    (example3Vᴴ * example3A * example3V).IsDefectiveEigenvalue 1 := by
  have hJ : example3Vᴴ * example3A * example3V = upperJordanBlockTwo 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example3A_def, example3V_def, upperJordanBlockTwo_apply, Matrix.mul_apply,
        Fin.sum_univ_four]
  rw [hJ]
  exact isDefectiveEigenvalue_upperJordanBlockTwo 1

private noncomputable def example3A_inv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -7 / 2 | 0, 1 => 0      | 0, 2 => 13 / 4 | 0, 3 => -3 / 4
    | 1, 0 => 2      | 1, 1 => -1 / 2 | 1, 2 => -3 / 2 | 1, 3 => 1 / 2
    | 2, 0 => 3 / 2  | 2, 1 => 1 / 2  | 2, 2 => -9 / 4 | 2, 3 => 3 / 4
    | 3, 0 => -1 / 2 | 3, 1 => 0      | 3, 2 => 3 / 4  | _, _ => -1 / 4

private lemma example3_mul_inv :
    (example3A - (1 : ℂ) • 1) * example3A_inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example3A_def, example3A_inv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `1` is not an eigenvalue of `example3A`: `IsUnit (example3A - 1 • 1).det`. -/
theorem example3_isUnit_det : IsUnit (example3A - (1 : ℂ) • 1).det := by
  have hdetmul := congrArg Matrix.det example3_mul_inv
  rw [det_mul, det_one] at hdetmul
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)

/-- In Example 3, `v = ![0, -4 / 7, -3 / 7, 1 / 7]` is the unique solution of the
Jacobi–Davidson correction equation. -/
theorem example3_unique_sol :
    IsJDCorrectionSol example3A 1 example3U ![0, -4 / 7, -3 / 7, 1 / 7] ∧
      ∃! v : Fin 4 → ℂ, IsJDCorrectionSol example3A 1 example3U v := by
  have hinv_u : (example3A - (1 : ℂ) • 1)⁻¹ *ᵥ example3U = ![-7 / 2, 2, 3 / 2, -1 / 2] := by
    rw [inv_eq_right_inv example3_mul_inv]
    ext i; fin_cases i <;>
      norm_num [example3A_inv, example3U_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hquad : star example3U ⬝ᵥ ((example3A - (1 : ℂ) • 1)⁻¹ *ᵥ example3U) = -7 / 2 := by
    rw [hinv_u]
    norm_num [example3U_def, dotProduct, Fin.sum_univ_four]
  have hne : star example3U ⬝ᵥ ((example3A - (1 : ℂ) • 1)⁻¹ *ᵥ example3U) ≠ 0 := by
    rw [hquad]; norm_num
  obtain ⟨v, hv, hv_uniq⟩ :=
    (jd_existsUnique_sol_iff example3_isRitzPair example3_isUnit_det).mpr hne
  have hv_eq : v = ![0, -4 / 7, -3 / 7, 1 / 7] := by
    rw [jd_unique_sol_eq example3_isRitzPair example3_isUnit_det hv, hquad, hinv_u]
    ext i; fin_cases i <;> norm_num [example3U_def]
  rw [hv_eq] at hv hv_uniq
  exact ⟨hv, ![0, -4 / 7, -3 / 7, 1 / 7], hv, hv_uniq⟩

/-- In Example 3, the unique solution `![0, -4 / 7, -3 / 7, 1 / 7]` lies outside
`LinearMap.range example3V.mulVecLin` (expansion succeeds despite defectiveness). -/
theorem example3_not_stagnates :
    (![0, -4 / 7, -3 / 7, 1 / 7] : Fin 4 → ℂ) ∉ LinearMap.range example3V.mulVecLin := by
  rintro ⟨y, hy⟩
  have h2 := congrFun hy 2
  norm_num [example3V_def, mulVec, dotProduct, Fin.sum_univ_two] at h2

/-- Example 3 demonstrates that defectiveness of `μ` for `Vᴴ * A * V` is not sufficient for
stagnation (and refutes the prose swap at lines 177 and 633 of `main.tex`). -/
theorem example3_defective_not_sufficient :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (V : Matrix (Fin 4) (Fin 2) ℂ)
      (μ : ℂ) (u v : Fin 4 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧
        (Vᴴ * A * V).IsDefectiveEigenvalue μ ∧
        IsJDCorrectionSol A μ u v ∧ (∃! w, IsJDCorrectionSol A μ u w) ∧
        v ∉ LinearMap.range V.mulVecLin :=
  ⟨example3A, example3V, 1, example3U, ![0, -4 / 7, -3 / 7, 1 / 7],
    example3_isRitzPair, example3_isUnit_det, example3_isDefectiveEigenvalue,
    example3_unique_sol.1, example3_unique_sol.2, example3_not_stagnates⟩

end ExampleThree

end Papers.arxiv_1510_01073
