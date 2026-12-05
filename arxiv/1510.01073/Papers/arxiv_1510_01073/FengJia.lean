module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_01073.SchurReduction

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Linear-System Trichotomy, Example 1, and the Feng–Jia Characterization

Formalization of the opening of Section 2 ("Existence and uniqueness of the solutions") of Wu and
Pang (`arXiv:1510.01073v2`, lines 180–247):

1. **Finite-dimensional linear-system trichotomy**: characterizations of unique solvability,
   inconsistency, and infinite solution sets for `S *ᵥ g = b` over a field.
2. **Inconsistency counterexample (Example 1, `lines 188–227`)**: concrete `3 × 3` complex matrix
   where the Ritz value `1` is not an eigenvalue of `A`, yet
   `star u ⬝ᵥ ((A - 1 • 1)⁻¹ *ᵥ u) = 0` and the standard Jacobi–Davidson correction equation has
   no solution.
3. **Feng–Jia characterization (Theorem 2.1, Eq. (2.1), `lines 231–242`)**: constructive
   equivalence `fengJiaSolEquivReduced` between solutions of `IsJDCorrectionSol` and the reduced
   projected system on the unitary complement `U_bot`, together with range-membership and
   eigenvalue criteria.

## Main declarations

- `Papers.arxiv_1510_01073.existsUnique_mulVec_eq_iff_isUnit_det`,
  `Papers.arxiv_1510_01073.forall_mulVec_ne_iff_not_isUnit_det_and_notMem_range`,
  `Papers.arxiv_1510_01073.infinite_setOf_mulVec_eq_iff_not_isUnit_det_and_mem_range`.
- `Papers.arxiv_1510_01073.example1A`, `Papers.arxiv_1510_01073.example1U`,
  `Papers.arxiv_1510_01073.example1V`, `Papers.arxiv_1510_01073.example1_isRitzPair`,
  `Papers.arxiv_1510_01073.example1_isUnit_det`, `Papers.arxiv_1510_01073.example1_jdResidual`,
  `Papers.arxiv_1510_01073.example1_resolvent_quad`,
  `Papers.arxiv_1510_01073.example1_not_exists_isJDCorrectionSol`.
- `Papers.arxiv_1510_01073.fengJia_inner_jdResidual_eq_zero`,
  `Papers.arxiv_1510_01073.fengJia_existsUnique_residual_coord`,
  `Papers.arxiv_1510_01073.fengJiaSolEquivReduced`,
  `Papers.arxiv_1510_01073.fengJia_no_sol_of_not_mem_range`,
  `Papers.arxiv_1510_01073.fengJia_exists_sol_of_mem_range`,
  `Papers.arxiv_1510_01073.fengJia_existsUnique_sol_iff_not_hasEigenvalue`,
  `Papers.arxiv_1510_01073.fengJia_existsUnique_sol_iff_isUnit_det`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 2 (lines 180–247):
  - Example 1 (lines 188–227): `example1A`, `example1U`, `example1V`, `example1_isRitzPair`,
    `example1_isUnit_det`, `example1_jdResidual`, `example1_resolvent_quad`,
    `example1_not_exists_isJDCorrectionSol`.
  - Theorem 2.1 (Feng–Jia, Eq. (2.1), lines 231–242):
    `fengJia_inner_jdResidual_eq_zero`, `fengJia_existsUnique_residual_coord`,
    `fengJiaSolEquivReduced`, `fengJia_no_sol_of_not_mem_range`,
    `fengJia_exists_sol_of_mem_range`, `fengJia_existsUnique_sol_iff_not_hasEigenvalue`,
    `fengJia_existsUnique_sol_iff_isUnit_det`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Finite-dimensional linear-system trichotomy -/

section LinearSystemTrichotomy
variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [Field 𝕜]

/-- A square linear system `S *ᵥ g = b` over a field has a unique solution iff `S.det` is a
unit. -/
theorem existsUnique_mulVec_eq_iff_isUnit_det (S : Matrix m m 𝕜) (b : m → 𝕜) :
    (∃! g : m → 𝕜, S *ᵥ g = b) ↔ IsUnit S.det := by
  constructor
  · rintro ⟨g₀, hg₀, huniq⟩
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv0, hSv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
    have hg1 : S *ᵥ (g₀ + v) = b := by rw [mulVec_add, hg₀, hSv, add_zero]
    have hEq : g₀ + v = g₀ := huniq (g₀ + v) hg1
    exact hv0 (add_left_cancel (hEq.trans (add_zero g₀).symm))
  · intro hdet
    refine ⟨S⁻¹ *ᵥ b, ?_, fun g hg ↦ ?_⟩
    · dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    · rw [← hg, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- A square linear system `S *ᵥ g = b` over a field has no solution iff `S.det` is not a unit
and `b ∉ LinearMap.range S.mulVecLin`. -/
theorem forall_mulVec_ne_iff_not_isUnit_det_and_notMem_range (S : Matrix m m 𝕜) (b : m → 𝕜) :
    (∀ g : m → 𝕜, S *ᵥ g ≠ b) ↔ ¬ IsUnit S.det ∧ b ∉ LinearMap.range S.mulVecLin := by
  constructor
  · intro h
    have hnotMem : b ∉ LinearMap.range S.mulVecLin := by
      rintro ⟨g, hg⟩
      exact h g hg
    refine ⟨fun hdet ↦ ?_, hnotMem⟩
    exact h (S⁻¹ *ᵥ b) (by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec])
  · rintro ⟨_, hnotMem⟩ g hg
    exact hnotMem ⟨g, hg⟩

/-- Over an infinite field, the solution set `{g | S *ᵥ g = b}` of a square linear system is
infinite iff `S.det` is not a unit and `b ∈ LinearMap.range S.mulVecLin`. -/
theorem infinite_setOf_mulVec_eq_iff_not_isUnit_det_and_mem_range [Infinite 𝕜]
    (S : Matrix m m 𝕜) (b : m → 𝕜) :
    {g : m → 𝕜 | S *ᵥ g = b}.Infinite ↔ ¬ IsUnit S.det ∧ b ∈ LinearMap.range S.mulVecLin := by
  constructor
  · intro hinf
    obtain ⟨g₀, hg₀⟩ := hinf.nonempty
    refine ⟨fun hdet ↦ ?_, ⟨g₀, hg₀⟩⟩
    have hsub : {g : m → 𝕜 | S *ᵥ g = b}.Subsingleton := by
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨g, _, huniq⟩ := (existsUnique_mulVec_eq_iff_isUnit_det S b).mpr hdet
      exact (huniq g₁ hg₁).trans (huniq g₂ hg₂).symm
    exact hinf hsub.finite
  · rintro ⟨hnotdet, ⟨g₀, hg₀⟩⟩
    have hdet0 : S.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hnotdet
    obtain ⟨v, hv0, hSv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
    let f : 𝕜 → (m → 𝕜) := fun c ↦ g₀ + c • v
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ hEq
      have hsub : (c₁ - c₂) • v = 0 := by
        have h1 : c₁ • v = c₂ • v := add_left_cancel hEq
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hv
      · exact sub_eq_zero.mp hc
      · exact absurd hv hv0
    have hsub : Set.range f ⊆ {g : m → 𝕜 | S *ᵥ g = b} := by
      rintro _ ⟨c, rfl⟩
      change S *ᵥ (g₀ + c • v) = b
      rw [mulVec_add, mulVec_smul, hSv, smul_zero, add_zero]
      exact hg₀
    exact (Set.infinite_range_of_injective hf_inj).mono hsub

private lemma not_hasEigenvalue_toLin'_iff_isUnit_det (B : Matrix m m 𝕜) (ρ : 𝕜) :
    ¬ Module.End.HasEigenvalue B.toLin' ρ ↔ IsUnit (B - ρ • 1).det := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLin',
    mem_spectrum_iff_exists_mulVec_eq_smul, isUnit_iff_ne_zero, ← not_iff_not, not_not, not_not]
  rw [← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr Iff.rfl ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

end LinearSystemTrichotomy

/-! ### 2. Concrete inconsistency counterexample (Example 1) -/

section ExampleOne

/-- The `3 × 3` complex matrix `[[1, 1, 1], [1, 1, 1], [0, 0, 2]]` from Example 1. -/
def example1A : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 2 then (if j = 2 then 2 else 0) else 1

/-- Definitional expansion of `example1A`. -/
theorem example1A_def :
    example1A = Matrix.of fun i j ↦
      if i = 2 then (if j = 2 then 2 else 0) else 1 := rfl

/-- The unit Ritz vector `![1, 0, 0]` from Example 1. -/
def example1U : Fin 3 → ℂ := ![1, 0, 0]

/-- Definitional expansion of `example1U`. -/
theorem example1U_def : example1U = ![1, 0, 0] := rfl

/-- The one-column orthonormal search basis `V₁ = [u₁]` from Example 1. -/
def example1V : Matrix (Fin 3) (Fin 1) ℂ := replicateCol (Fin 1) example1U

/-- Definitional expansion of `example1V`. -/
theorem example1V_def : example1V = replicateCol (Fin 1) example1U := rfl

/-- `(1, example1U)` is a Ritz pair of `example1A` relative to `example1V`. -/
theorem example1_isRitzPair : IsRitzPair example1A example1V 1 example1U := by
  rw [isRitzPair_iff]
  refine ⟨?_, ⟨fun _ ↦ 1, ?_⟩, ?_, ?_⟩
  · rw [example1V_def, isUnitaryCols_replicateCol_fin_one_iff]
    simp [example1U_def, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [example1V_def, example1U_def, mulVec, dotProduct]
  · simp [example1U_def, dotProduct, Fin.sum_univ_three]
  · ext j; fin_cases j
    simp [example1A_def, example1V_def, example1U_def, jdResidual_def, mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `1` is not an eigenvalue of `example1A`: `(example1A - 1 • 1).det = -1` is a unit. -/
theorem example1_isUnit_det : IsUnit (example1A - (1 : ℂ) • 1).det := by
  have hdet : (example1A - (1 : ℂ) • 1).det = -1 := by
    rw [det_fin_three]
    norm_num [example1A_def]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The shifted residual of `(1, example1U)` for `example1A` equals `![0, 1, 0]`. -/
theorem example1_jdResidual : jdResidual example1A 1 example1U = ![0, 1, 0] := by
  ext i
  fin_cases i <;>
    simp [example1A_def, example1U_def, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- The resolvent quadratic form `star u₁ ⬝ᵥ ((A - 1 • 1)⁻¹ *ᵥ u₁)` vanishes in Example 1. -/
theorem example1_resolvent_quad :
    star example1U ⬝ᵥ ((example1A - (1 : ℂ) • 1)⁻¹ *ᵥ example1U) = 0 := by
  have hsol : (example1A - (1 : ℂ) • 1) *ᵥ (![0, 1, 0] : Fin 3 → ℂ) = example1U := by
    ext i
    fin_cases i <;>
      simp [example1A_def, example1U_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hinv : (example1A - (1 : ℂ) • 1)⁻¹ *ᵥ example1U = ![0, 1, 0] := by
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ example1_isUnit_det, one_mulVec]
  rw [hinv]
  simp [example1U_def, dotProduct, Fin.sum_univ_three]

/-- In Example 1, the standard Jacobi–Davidson correction equation has no solution. -/
theorem example1_not_exists_isJDCorrectionSol :
    ∀ v : Fin 3 → ℂ, ¬ IsJDCorrectionSol example1A 1 example1U v := by
  intro v hv
  rw [isJDCorrectionSol_iff, example1_jdResidual] at hv
  have h1 := congrFun hv.2 1
  have h2 := congrFun hv.2 2
  simp only [example1A_def, example1U_def, rankOneOrthComplProj_def, Matrix.mul_apply, mulVec,
    dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Matrix.of_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h1 h2
  norm_num at h1 h2
  have : (-1 : ℂ) = 0 := h1.symm.trans h2
  norm_num at this

end ExampleOne

/-! ### 3. Feng–Jia characterization on a unitary complement -/

section FengJia
variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field 𝕜] [StarRing 𝕜]

private lemma unitaryCompl_replicateCol_unit_norm {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) :
    star u ⬝ᵥ u = 1 :=
  (isUnitaryCols_replicateCol_fin_one_iff u).mp (isUnitaryCompl_iff.mp hU).1

private lemma unitaryCompl_replicateCol_star_dot_mulVec {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) (w : m → 𝕜) :
    star u ⬝ᵥ (U_bot *ᵥ w) = 0 := by
  have h0 := (isUnitaryCompl_iff.mp hU).2.2.1
  have hmul : (replicateCol (Fin 1) u)ᴴ *ᵥ (U_bot *ᵥ w) = 0 := by
    rw [mulVec_mulVec, h0, zero_mulVec]
  simpa [mulVec, dotProduct, conjTranspose_apply, replicateCol_apply] using congrFun hmul 0

private lemma unitaryCompl_replicateCol_rankOneProj {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) :
    rankOneOrthComplProj u = U_bot * U_botᴴ := by
  rw [← orthComplProj_replicateCol_fin_one, hU.orthComplProj_eq]

private lemma unitaryCompl_replicateCol_proj_sub_smul {A : Matrix n n 𝕜} {u : n → 𝕜}
    {U_bot : Matrix n m 𝕜} (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) (ρ : 𝕜) :
    U_botᴴ * (A - ρ • 1) * U_bot = U_botᴴ * A * U_bot - ρ • 1 := by
  have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUcols]

/-- For a unit vector `u` (via `IsUnitaryCompl (replicateCol (Fin 1) u) U_bot`) and Rayleigh
quotient `ρ = star u ⬝ᵥ (A *ᵥ u)`, the residual `jdResidual A ρ u` is orthogonal to `u`. -/
theorem fengJia_inner_jdResidual_eq_zero {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) :
    star u ⬝ᵥ jdResidual A ρ u = 0 := by
  rw [jdResidual_eq_mulVec_sub_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    unitaryCompl_replicateCol_unit_norm hU, mul_one, hρ, sub_self]

/-- For `IsUnitaryCompl (replicateCol (Fin 1) u) U_bot` and `ρ = star u ⬝ᵥ (A *ᵥ u)`, there
exists a unique coordinate vector `b : m → 𝕜` with `jdResidual A ρ u = U_bot *ᵥ b` (namely
`b = U_botᴴ *ᵥ jdResidual A ρ u`). -/
theorem fengJia_existsUnique_residual_coord {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) :
    ∃! b : m → 𝕜, jdResidual A ρ u = U_bot *ᵥ b := by
  have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  have hr_orth : star u ⬝ᵥ jdResidual A ρ u = 0 := fengJia_inner_jdResidual_eq_zero hU hρ
  have hproj : (U_bot * U_botᴴ) *ᵥ jdResidual A ρ u = jdResidual A ρ u := by
    rw [← unitaryCompl_replicateCol_rankOneProj hU]
    exact (rankOneOrthComplProj_mulVec_eq_self_iff
      (unitaryCompl_replicateCol_unit_norm hU) _).mpr hr_orth
  refine ⟨U_botᴴ *ᵥ jdResidual A ρ u, ?_, fun b hb ↦ ?_⟩
  · simpa [mulVec_mulVec] using hproj.symm
  · rw [hb, mulVec_mulVec, hUcols, one_mulVec]

/-- Constructive equivalence (Feng–Jia reduction) between solutions `t` of
`IsJDCorrectionSol A ρ u t` and solutions `w` of the reduced projected system
`(U_botᴴ * A * U_bot - ρ • 1) *ᵥ w = -(U_botᴴ *ᵥ jdResidual A ρ u)`. -/
def fengJiaSolEquivReduced {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) :
    {t : n → 𝕜 // IsJDCorrectionSol A ρ u t} ≃
      {w : m → 𝕜 // (U_botᴴ * A * U_bot - ρ • 1) *ᵥ w = -(U_botᴴ *ᵥ jdResidual A ρ u)} where
  toFun t := ⟨U_botᴴ *ᵥ t.1, by
    have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
    have ht := (isJDCorrectionSol_iff.mp t.2).2
    rw [unitaryCompl_replicateCol_rankOneProj hU] at ht
    have hmul := congrArg (U_botᴴ *ᵥ ·) ht
    simp only [mulVec_mulVec, mulVec_neg] at hmul
    rw [← unitaryCompl_replicateCol_proj_sub_smul hU ρ, mulVec_mulVec]
    have hlhs : U_botᴴ * (U_bot * U_botᴴ * (A - ρ • 1) * (U_bot * U_botᴴ)) =
        U_botᴴ * (A - ρ • 1) * U_bot * U_botᴴ := by
      simp only [← Matrix.mul_assoc]
      rw [hUcols, Matrix.one_mul]
    rw [hlhs] at hmul
    exact hmul⟩
  invFun w := ⟨U_bot *ᵥ w.1, by
    have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
    rw [isJDCorrectionSol_iff]
    refine ⟨unitaryCompl_replicateCol_star_dot_mulVec hU w.1, ?_⟩
    rw [unitaryCompl_replicateCol_rankOneProj hU]
    have hproj_r : U_bot *ᵥ (U_botᴴ *ᵥ jdResidual A ρ u) = jdResidual A ρ u := by
      rw [mulVec_mulVec, ← unitaryCompl_replicateCol_rankOneProj hU]
      exact (rankOneOrthComplProj_mulVec_eq_self_iff
        (unitaryCompl_replicateCol_unit_norm hU) _).mpr (fengJia_inner_jdResidual_eq_zero hU hρ)
    have hred : (U_botᴴ * (A - ρ • 1) * U_bot) *ᵥ w.1 = -(U_botᴴ *ᵥ jdResidual A ρ u) := by
      rw [unitaryCompl_replicateCol_proj_sub_smul hU ρ]
      exact w.2
    have hstep : (U_bot * U_botᴴ * (A - ρ • 1) * (U_bot * U_botᴴ)) *ᵥ (U_bot *ᵥ w.1) =
        U_bot *ᵥ ((U_botᴴ * (A - ρ • 1) * U_bot) *ᵥ w.1) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc, hUcols, Matrix.mul_one]
    rw [hstep, hred, mulVec_neg, hproj_r]⟩
  left_inv t := by
    ext1
    dsimp only
    rw [mulVec_mulVec, ← unitaryCompl_replicateCol_rankOneProj hU]
    exact (rankOneOrthComplProj_mulVec_eq_self_iff
      (unitaryCompl_replicateCol_unit_norm hU) t.1).mpr (isJDCorrectionSol_iff.mp t.2).1
  right_inv w := by
    ext1
    dsimp only
    have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
    rw [mulVec_mulVec, hUcols, one_mulVec]

@[simp, grind =] theorem fengJiaSolEquivReduced_apply
    {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) (t : {t : n → 𝕜 // IsJDCorrectionSol A ρ u t}) :
    (fengJiaSolEquivReduced hU hρ t).1 = U_botᴴ *ᵥ t.1 := rfl

@[simp, grind =] theorem fengJiaSolEquivReduced_symm_apply
    {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u))
    (w : {w : m → 𝕜 // (U_botᴴ * A * U_bot - ρ • 1) *ᵥ w = -(U_botᴴ *ᵥ jdResidual A ρ u)}) :
    ((fengJiaSolEquivReduced hU hρ).symm w).1 = U_bot *ᵥ w.1 := rfl

/-- Feng–Jia part (i): if the residual coordinate `b` (`jdResidual A ρ u = U_bot *ᵥ b`) is not
in the range of `U_botᴴ * A * U_bot - ρ • 1`, then the Jacobi–Davidson correction equation has
no solution. -/
theorem fengJia_no_sol_of_not_mem_range {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) {b : m → 𝕜} (hb : jdResidual A ρ u = U_bot *ᵥ b)
    (hnot : b ∉ LinearMap.range (U_botᴴ * A * U_bot - ρ • 1).mulVecLin) :
    ∀ t : n → 𝕜, ¬ IsJDCorrectionSol A ρ u t := by
  have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  have hb_eq : U_botᴴ *ᵥ jdResidual A ρ u = b := by
    rw [hb, mulVec_mulVec, hUcols, one_mulVec]
  intro t ht
  have hw : (U_botᴴ * A * U_bot - ρ • 1) *ᵥ (U_botᴴ *ᵥ t) = -b := by
    have h1 := (fengJiaSolEquivReduced hU hρ ⟨t, ht⟩).2
    simpa only [fengJiaSolEquivReduced_apply, hb_eq] using h1
  refine hnot ⟨-(U_botᴴ *ᵥ t), ?_⟩
  rw [mulVecLin_apply, mulVec_neg, hw, neg_neg]

/-- Feng–Jia part (ii): if the residual coordinate `b` (`jdResidual A ρ u = U_bot *ᵥ b`) lies in
the range of `U_botᴴ * A * U_bot - ρ • 1`, then the Jacobi–Davidson correction equation has at
least one solution. -/
theorem fengJia_exists_sol_of_mem_range {A : Matrix n n 𝕜} {u : n → 𝕜} {U_bot : Matrix n m 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) {b : m → 𝕜} (hb : jdResidual A ρ u = U_bot *ᵥ b)
    (hmem : b ∈ LinearMap.range (U_botᴴ * A * U_bot - ρ • 1).mulVecLin) :
    ∃ t : n → 𝕜, IsJDCorrectionSol A ρ u t := by
  have hUcols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  have hb_eq : U_botᴴ *ᵥ jdResidual A ρ u = b := by
    rw [hb, mulVec_mulVec, hUcols, one_mulVec]
  obtain ⟨w, hw⟩ := hmem
  have hw' : (U_botᴴ * A * U_bot - ρ • 1) *ᵥ (-w) = -(U_botᴴ *ᵥ jdResidual A ρ u) := by
    rw [mulVec_neg, hb_eq, ← mulVecLin_apply, hw]
  exact ⟨((fengJiaSolEquivReduced hU hρ).symm ⟨-w, hw'⟩).1,
    ((fengJiaSolEquivReduced hU hρ).symm ⟨-w, hw'⟩).2⟩

/-- Feng–Jia part (iii) (determinant form): the Jacobi–Davidson correction equation has a unique
solution iff `(U_botᴴ * (A - ρ • 1) * U_bot).det` is a unit. -/
theorem fengJia_existsUnique_sol_iff_isUnit_det {A : Matrix n n 𝕜} {u : n → 𝕜}
    {U_bot : Matrix n m 𝕜} (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) :
    (∃! t : n → 𝕜, IsJDCorrectionSol A ρ u t) ↔ IsUnit (U_botᴴ * (A - ρ • 1) * U_bot).det := by
  rw [unitaryCompl_replicateCol_proj_sub_smul hU ρ,
    ← existsUnique_mulVec_eq_iff_isUnit_det _ (-(U_botᴴ *ᵥ jdResidual A ρ u))]
  have e := fengJiaSolEquivReduced hU hρ
  constructor
  · rintro ⟨t₀, ht₀, huniq⟩
    refine ⟨(e ⟨t₀, ht₀⟩).1, (e ⟨t₀, ht₀⟩).2, fun w hw ↦ ?_⟩
    have hEq : e.symm ⟨w, hw⟩ = ⟨t₀, ht₀⟩ := Subtype.ext (huniq _ (e.symm ⟨w, hw⟩).2)
    have h1 := congrArg (fun x ↦ (e x).1) hEq
    simpa using h1
  · rintro ⟨w₀, hw₀, huniq⟩
    refine ⟨(e.symm ⟨w₀, hw₀⟩).1, (e.symm ⟨w₀, hw₀⟩).2, fun t ht ↦ ?_⟩
    have hEq : e ⟨t, ht⟩ = ⟨w₀, hw₀⟩ := Subtype.ext (huniq _ (e ⟨t, ht⟩).2)
    have h1 := congrArg (fun x ↦ (e.symm x).1) hEq
    simpa using h1

/-- Feng–Jia part (iii) (eigenvalue form): the Jacobi–Davidson correction equation has a unique
solution iff `ρ` is not an eigenvalue of `U_botᴴ * A * U_bot`. -/
theorem fengJia_existsUnique_sol_iff_not_hasEigenvalue {A : Matrix n n 𝕜} {u : n → 𝕜}
    {U_bot : Matrix n m 𝕜} (hU : IsUnitaryCompl (replicateCol (Fin 1) u) U_bot) {ρ : 𝕜}
    (hρ : ρ = star u ⬝ᵥ (A *ᵥ u)) :
    (∃! t : n → 𝕜, IsJDCorrectionSol A ρ u t) ↔
      ¬ Module.End.HasEigenvalue (U_botᴴ * A * U_bot).toLin' ρ := by
  rw [fengJia_existsUnique_sol_iff_isUnit_det hU hρ,
    unitaryCompl_replicateCol_proj_sub_smul hU ρ, not_hasEigenvalue_toLin'_iff_isUnit_det]

end FengJia

end Papers.arxiv_1510_01073
