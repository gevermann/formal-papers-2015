module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_01073.FengJia

/-!
# Existence and Uniqueness for Alternative and Standard Correction Equations

Formalization of Theorem 2.2, Remark 2.1, Corollary 2.1, and Remark 2.2 in Section 2 of Wu and
Pang (`arXiv:1510.01073v2`, lines 249–436):

1. **Alternative correction equation (Theorem 2.2 and Remark 2.1)**: complete unique /
   no-solution / infinitely-many-solution trichotomy in terms of the Schur matrix
   `Wᴴ * (A - μ • 1)⁻¹ * W`, explicit unique-solution formula `altJD_unique_sol_eq`, and concrete
   `3 × 3` / `4 × 4` complex witnesses for the full-subspace case (`W = V`, Eq. (1.3)).
2. **Standard correction equation dichotomy (Corollary 2.1 and Remark 2.2)**: unique solvability
   iff `star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0`, inconsistency iff it vanishes, explicit solution
   formula `jd_unique_sol_eq`, and residual non-membership in the search subspace.

## Main declarations

- `Papers.arxiv_1510_01073.altJD_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.altJD_unique_sol_eq`,
  `Papers.arxiv_1510_01073.altJD_no_sol_iff`,
  `Papers.arxiv_1510_01073.altJD_infinite_sol_iff`,
  `Papers.arxiv_1510_01073.exists_altJD_full_no_sol`,
  `Papers.arxiv_1510_01073.exists_altJD_full_infinite_sol`.
- `Papers.arxiv_1510_01073.jd_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.jd_no_sol_iff`,
  `Papers.arxiv_1510_01073.jd_existsUnique_or_no_sol`,
  `Papers.arxiv_1510_01073.jd_subsingleton_sol`,
  `Papers.arxiv_1510_01073.jd_unique_sol_eq`,
  `Papers.arxiv_1510_01073.jdResidual_notMem_range_of_isRitzPair`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 2 (lines 249–436):
  - Theorem 2.2 (lines 250–328) and Remark 2.1 (lines 329–331):
    `altJD_existsUnique_sol_iff`, `altJD_unique_sol_eq`, `altJD_no_sol_iff`,
    `altJD_infinite_sol_iff`, `exists_altJD_full_no_sol`, `exists_altJD_full_infinite_sol`.
  - Corollary 2.1 (lines 354–360) and Remark 2.2 (lines 431–436):
    `jd_existsUnique_sol_iff`, `jd_no_sol_iff`, `jd_existsUnique_or_no_sol`,
    `jd_subsingleton_sol`, `jd_unique_sol_eq`, `jdResidual_notMem_range_of_isRitzPair`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Alternative correction equation trichotomy and full-subspace witnesses -/

section AlternativeJD
variable {n k m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] [DecidableEq m] [Field 𝕜] [StarRing 𝕜]

/-- Alternative correction equation part (i): for a Ritz pair `(μ, u)` on `V`, unitary-column
basis `W` with `range W ≤ range V`, and nonsingular `A - μ • 1`, the alternative correction
equation has a unique solution iff `Wᴴ * (A - μ • 1)⁻¹ * W` is nonsingular. -/
theorem altJD_existsUnique_sol_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {W : Matrix n m 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hW : W.IsUnitaryCols)
    (hWV : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hdet : IsUnit (A - μ • 1).det) :
    (∃! v : n → 𝕜, IsAltJDCorrectionSol A W μ u v) ↔
      IsUnit (Wᴴ * (A - μ • 1)⁻¹ * W).det := by
  have hres : Wᴴ *ᵥ jdResidual A μ u = 0 :=
    hRitz.conjTranspose_mulVec_jdResidual_of_range_le hWV
  have e := altJDCorrectionSolEquivSchur hW hres hdet
  rw [← existsUnique_mulVec_eq_iff_isUnit_det (Wᴴ * (A - μ • 1)⁻¹ * W) (Wᴴ *ᵥ u)]
  constructor
  · rintro ⟨v₀, hv₀, huniq⟩
    refine ⟨(e ⟨v₀, hv₀⟩).1, (e ⟨v₀, hv₀⟩).2, fun g hg ↦ ?_⟩
    have hEq : e.symm ⟨g, hg⟩ = ⟨v₀, hv₀⟩ := Subtype.ext (huniq _ (e.symm ⟨g, hg⟩).2)
    have h1 := congrArg (fun x ↦ (e x).1) hEq
    simpa using h1
  · rintro ⟨g₀, hg₀, huniq⟩
    refine ⟨(e.symm ⟨g₀, hg₀⟩).1, (e.symm ⟨g₀, hg₀⟩).2, fun v hv ↦ ?_⟩
    have hEq : e ⟨v, hv⟩ = ⟨g₀, hg₀⟩ := Subtype.ext (huniq _ (e ⟨v, hv⟩).2)
    have h1 := congrArg (fun x ↦ (e.symm x).1) hEq
    simpa using h1

/-- Explicit unique-solution formula for the alternative Jacobi–Davidson correction equation when
`Wᴴ * (A - μ • 1)⁻¹ * W` is nonsingular. -/
theorem altJD_unique_sol_eq {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {W : Matrix n m 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hW : W.IsUnitaryCols)
    (hWV : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hdet : IsUnit (A - μ • 1).det) (hS : IsUnit (Wᴴ * (A - μ • 1)⁻¹ * W).det)
    (hv : IsAltJDCorrectionSol A W μ u v) :
    v = -u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ ((Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u))) := by
  have hres : Wᴴ *ᵥ jdResidual A μ u = 0 :=
    hRitz.conjTranspose_mulVec_jdResidual_of_range_le hWV
  obtain ⟨g, hg, rfl⟩ := (isAltJDCorrectionSol_iff_exists_schur_param hW hres hdet).mp hv
  have hg_eq : g = (Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u) := by
    rw [← hg, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]
  rw [hg_eq]

/-- Alternative correction equation part (ii): inconsistency holds iff `Wᴴ * (A - μ • 1)⁻¹ * W`
is singular and `Wᴴ *ᵥ u ∉ LinearMap.range (Wᴴ * (A - μ • 1)⁻¹ * W).mulVecLin`. -/
theorem altJD_no_sol_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {W : Matrix n m 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hW : W.IsUnitaryCols)
    (hWV : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hdet : IsUnit (A - μ • 1).det) :
    (∀ v : n → 𝕜, ¬ IsAltJDCorrectionSol A W μ u v) ↔
      ¬ IsUnit (Wᴴ * (A - μ • 1)⁻¹ * W).det ∧
        Wᴴ *ᵥ u ∉ LinearMap.range (Wᴴ * (A - μ • 1)⁻¹ * W).mulVecLin := by
  have hres : Wᴴ *ᵥ jdResidual A μ u = 0 :=
    hRitz.conjTranspose_mulVec_jdResidual_of_range_le hWV
  have e := altJDCorrectionSolEquivSchur hW hres hdet
  rw [← forall_mulVec_ne_iff_not_isUnit_det_and_notMem_range]
  constructor
  · intro h g hg
    exact h (e.symm ⟨g, hg⟩).1 (e.symm ⟨g, hg⟩).2
  · intro h v hv
    exact h (e ⟨v, hv⟩).1 (e ⟨v, hv⟩).2

/-- Alternative correction equation part (iii): over an infinite field, the solution set is
infinite iff `Wᴴ * (A - μ • 1)⁻¹ * W` is singular and
`Wᴴ *ᵥ u ∈ LinearMap.range (Wᴴ * (A - μ • 1)⁻¹ * W).mulVecLin`. -/
theorem altJD_infinite_sol_iff [Infinite 𝕜] {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {W : Matrix n m 𝕜} {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hW : W.IsUnitaryCols)
    (hWV : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hdet : IsUnit (A - μ • 1).det) :
    {v : n → 𝕜 | IsAltJDCorrectionSol A W μ u v}.Infinite ↔
      ¬ IsUnit (Wᴴ * (A - μ • 1)⁻¹ * W).det ∧
        Wᴴ *ᵥ u ∈ LinearMap.range (Wᴴ * (A - μ • 1)⁻¹ * W).mulVecLin := by
  have hres : Wᴴ *ᵥ jdResidual A μ u = 0 :=
    hRitz.conjTranspose_mulVec_jdResidual_of_range_le hWV
  have e := altJDCorrectionSolEquivSchur hW hres hdet
  rw [← infinite_setOf_mulVec_eq_iff_not_isUnit_det_and_mem_range]
  rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
  exact e.infinite_iff

end AlternativeJD

section RemarkTwoOneWitnesses

/-- Concrete `3 × 3` complex witness for the full-subspace alternative correction equation
(`W = V`): `IsRitzPair A V 0 u` and `IsUnit (A - 0 • 1).det`, yet no solution exists. -/
theorem exists_altJD_full_no_sol :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 3) (Fin 2) ℂ) (μ : ℂ) (u : Fin 3 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧
        ∀ v : Fin 3 → ℂ, ¬ IsAltJDCorrectionSol A V μ u v := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 0 then 1 else 0
  let V : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let u : Fin 3 → ℂ := ![1, 0, 0]
  have hRitz : IsRitzPair A V 0 u := by
    rw [isRitzPair_iff]
    refine ⟨?_, ⟨![1, 0], ?_⟩, ?_, ?_⟩
    · rw [isUnitaryCols_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i
      fin_cases i <;> simp [V, u, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [u, dotProduct, Fin.sum_univ_three]
    · ext j
      fin_cases j <;>
        simp [A, V, u, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : IsUnit (A - (0 : ℂ) • 1).det := by
    have hd : (A - (0 : ℂ) • 1).det = -1 := by
      rw [det_fin_three]
      norm_num [A]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨A, V, 0, u, hRitz, hdet, fun v hv ↦ ?_⟩
  rw [isAltJDCorrectionSol_iff] at hv
  have h2 := congrFun hv.2 2
  simp only [A, V, u, orthComplProj_def, jdResidual_def, Matrix.mul_apply, mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, Pi.neg_apply, conjTranspose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h2
  norm_num at h2

/-- Concrete `4 × 4` complex witness for the full-subspace alternative correction equation
(`W = V`): `IsRitzPair A V 0 u` and `IsUnit (A - 0 • 1).det`, with infinitely many solutions. -/
theorem exists_altJD_full_infinite_sol :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (V : Matrix (Fin 4) (Fin 2) ℂ) (μ : ℂ) (u : Fin 4 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧
        {v : Fin 4 → ℂ | IsAltJDCorrectionSol A V μ u v}.Infinite := by
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then 1 else
      if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 1 else
      if i = 3 ∧ j = 1 then 1 else 0
  let V : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let u : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_four]
  have hB_inv_mul : B * (Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 0 then (-1 : ℂ) else if i = 0 ∧ j = 2 then 1 else
      if i = 1 ∧ j = 3 then 1 else if i = 2 ∧ j = 0 then 1 else
      if i = 3 ∧ j = 1 then 1 else 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_four]
  have hBdet : IsUnit (B - (0 : ℂ) • 1).det := by
    rw [zero_smul, sub_zero]
    have hdetmul := congrArg Matrix.det hB_inv_mul
    rw [det_mul, det_one] at hdetmul
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)
  have hBRitz : IsRitzPair B V 0 u := by
    rw [isRitzPair_iff]
    refine ⟨hV, ⟨![1, 0], ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [V, u, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [u, dotProduct, Fin.sum_univ_four]
    · ext j; fin_cases j <;>
        simp [B, V, u, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨B, V, 0, u, hBRitz, hBdet, ?_⟩
  let f : ℂ → (Fin 4 → ℂ) := fun c ↦ ![0, 0, -1, c]
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hEq
    simpa [f] using congrFun hEq 3
  have hf_mem : Set.range f ⊆ {v : Fin 4 → ℂ | IsAltJDCorrectionSol B V 0 u v} := by
    rintro _ ⟨c, rfl⟩
    change IsAltJDCorrectionSol B V 0 u (f c)
    rw [isAltJDCorrectionSol_iff]
    have hVf : Vᴴ *ᵥ f c = 0 := by
      ext j; fin_cases j <;> simp [V, f, mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨hVf, ?_⟩
    have hproj : orthComplProj V *ᵥ f c = f c :=
      (isUnitaryCols_orthComplProj_mulVec_eq_self_iff hV (f c)).mpr hVf
    have hBf : (B - (0 : ℂ) • 1) *ᵥ f c = ![-1, c, -1, 0] := by
      ext i; fin_cases i <;>
        simp [B, f, mulVec, dotProduct, Fin.sum_univ_four]
    have hr : jdResidual B 0 u = ![0, 0, 1, 0] := by
      ext i; fin_cases i <;>
        simp [B, u, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_four]
    rw [← mulVec_mulVec, hproj, ← mulVec_mulVec, hBf, hr, orthComplProj_mulVec]
    ext i; fin_cases i <;>
      simp [V, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

end RemarkTwoOneWitnesses

/-! ### 2. Standard Jacobi–Davidson correction equation dichotomy -/

section StandardJDHelper
variable {n 𝕜 : Type*} [Fintype n] [Field 𝕜] [StarRing 𝕜]

private lemma replicateCol_schur_entry (M : Matrix n n 𝕜) (u : n → 𝕜) :
    ((replicateCol (Fin 1) u)ᴴ * M * replicateCol (Fin 1) u) 0 0 =
      star u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, mulVec, dotProduct, replicateCol_apply]

private lemma replicateCol_schur_det (M : Matrix n n 𝕜) (u : n → 𝕜) :
    ((replicateCol (Fin 1) u)ᴴ * M * replicateCol (Fin 1) u).det =
      star u ⬝ᵥ (M *ᵥ u) := by
  rw [det_unique]
  exact replicateCol_schur_entry M u

end StandardJDHelper

section StandardJD
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Field 𝕜] [StarRing 𝕜]

private lemma replicateCol_range_le_of_isRitzPair {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u) :
    LinearMap.range (replicateCol (Fin 1) u).mulVecLin ≤ LinearMap.range V.mulVecLin := by
  rw [range_mulVecLin_replicateCol_fin_one, Submodule.span_singleton_le_iff_mem]
  exact (isRitzPair_iff.mp hRitz).2.1

/-- Standard correction equation part (i): for a Ritz pair `(μ, u)` with `A - μ • 1`
nonsingular, the Jacobi–Davidson correction equation has a unique solution iff
`star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0`. -/
theorem jd_existsUnique_sol_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det) :
    (∃! v : n → 𝕜, IsJDCorrectionSol A μ u v) ↔
      star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0 := by
  have hW : (replicateCol (Fin 1) u).IsUnitaryCols :=
    (isUnitaryCols_replicateCol_fin_one_iff u).mpr (isRitzPair_iff.mp hRitz).2.2.1
  have heq : (∃! v : n → 𝕜, IsJDCorrectionSol A μ u v) ↔
      (∃! v : n → 𝕜, IsAltJDCorrectionSol A (replicateCol (Fin 1) u) μ u v) := by
    refine existsUnique_congr fun v ↦ (isAltJDCorrectionSol_replicateCol_iff A μ u v).symm
  rw [heq, altJD_existsUnique_sol_iff hRitz hW (replicateCol_range_le_of_isRitzPair hRitz) hdet,
    replicateCol_schur_det, isUnit_iff_ne_zero]

/-- Standard correction equation part (ii): for a Ritz pair `(μ, u)` with `A - μ • 1`
nonsingular, the Jacobi–Davidson correction equation has no solution iff
`star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) = 0`. -/
theorem jd_no_sol_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det) :
    (∀ v : n → 𝕜, ¬ IsJDCorrectionSol A μ u v) ↔
      star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) = 0 := by
  have hW : (replicateCol (Fin 1) u).IsUnitaryCols :=
    (isUnitaryCols_replicateCol_fin_one_iff u).mpr (isRitzPair_iff.mp hRitz).2.2.1
  have hu : star u ⬝ᵥ u = 1 := (isRitzPair_iff.mp hRitz).2.2.1
  have heq : (∀ v : n → 𝕜, ¬ IsJDCorrectionSol A μ u v) ↔
      (∀ v : n → 𝕜, ¬ IsAltJDCorrectionSol A (replicateCol (Fin 1) u) μ u v) :=
    forall_congr' fun v ↦ not_congr (isAltJDCorrectionSol_replicateCol_iff A μ u v).symm
  rw [heq, altJD_no_sol_iff hRitz hW (replicateCol_range_le_of_isRitzPair hRitz) hdet,
    replicateCol_schur_det, isUnit_iff_ne_zero, not_not]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, ?_⟩⟩
  rintro ⟨g, hg⟩
  have h00 := congrFun hg 0
  have hS0 : ((replicateCol (Fin 1) u)ᴴ * (A - μ • 1)⁻¹ * replicateCol (Fin 1) u) 0 0 = 0 := by
    rw [replicateCol_schur_entry, h0]
  have hwu : ((replicateCol (Fin 1) u)ᴴ *ᵥ u) 0 = 1 := by
    simpa [mulVec, dotProduct, conjTranspose_apply, replicateCol_apply] using hu
  rw [mulVecLin_apply] at h00
  rw [hwu] at h00
  simp only [mulVec, dotProduct, Fin.sum_univ_one, hS0, zero_mul] at h00
  exact zero_ne_one h00

/-- Dichotomy for the standard Jacobi–Davidson correction equation: it either has a unique
solution or has no solution. -/
theorem jd_existsUnique_or_no_sol {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det) :
    (∃! v : n → 𝕜, IsJDCorrectionSol A μ u v) ∨
      (∀ v : n → 𝕜, ¬ IsJDCorrectionSol A μ u v) := by
  by_cases h : star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) = 0
  · exact Or.inr ((jd_no_sol_iff hRitz hdet).mpr h)
  · exact Or.inl ((jd_existsUnique_sol_iff hRitz hdet).mpr h)

/-- The solution set of the standard Jacobi–Davidson correction equation has at most one
element whenever `A - μ • 1` is nonsingular. -/
theorem jd_subsingleton_sol {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det) :
    {v : n → 𝕜 | IsJDCorrectionSol A μ u v}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  rcases jd_existsUnique_or_no_sol hRitz hdet with ⟨v₀, _, huniq⟩ | hno
  · exact (huniq v₁ hv₁).trans (huniq v₂ hv₂).symm
  · exact absurd hv₁ (hno v₁)

/-- Explicit formula for the unique solution of the standard Jacobi–Davidson correction
equation. -/
theorem jd_unique_sol_eq {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u v : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsJDCorrectionSol A μ u v) :
    v = -u + (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ • ((A - μ • 1)⁻¹ *ᵥ u) := by
  have hW : (replicateCol (Fin 1) u).IsUnitaryCols :=
    (isUnitaryCols_replicateCol_fin_one_iff u).mpr (isRitzPair_iff.mp hRitz).2.2.1
  have hne : star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0 := by
    intro h0
    exact (jd_no_sol_iff hRitz hdet).mpr h0 v hv
  have hS : IsUnit ((replicateCol (Fin 1) u)ᴴ * (A - μ • 1)⁻¹ * replicateCol (Fin 1) u).det := by
    rw [replicateCol_schur_det]
    exact isUnit_iff_ne_zero.mpr hne
  have hv_alt := (isAltJDCorrectionSol_replicateCol_iff A μ u v).mpr hv
  have hform := altJD_unique_sol_eq hRitz hW (replicateCol_range_le_of_isRitzPair hRitz)
    hdet hS hv_alt
  rw [hform]
  congr 1
  set S : Matrix (Fin 1) (Fin 1) 𝕜 :=
    (replicateCol (Fin 1) u)ᴴ * (A - μ • 1)⁻¹ * replicateCol (Fin 1) u
  have hwu : ((replicateCol (Fin 1) u)ᴴ *ᵥ u) 0 = 1 := by
    simpa [mulVec, dotProduct, conjTranspose_apply, replicateCol_apply] using
      (isRitzPair_iff.mp hRitz).2.2.1
  have hS00 : S 0 0 = star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) :=
    replicateCol_schur_entry (A - μ • 1)⁻¹ u
  have hSinv00 : S⁻¹ 0 0 = (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ := by
    have hmul := congrFun (congrFun (mul_nonsing_inv S hS) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hS00] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hSinv_u : (S⁻¹ *ᵥ ((replicateCol (Fin 1) u)ᴴ *ᵥ u)) 0 =
      (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ := by
    rw [mulVec, dotProduct, Fin.sum_univ_one, hSinv00, hwu, mul_one]
  have hWg : replicateCol (Fin 1) u *ᵥ (S⁻¹ *ᵥ ((replicateCol (Fin 1) u)ᴴ *ᵥ u)) =
      (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ • u := by
    ext i
    rw [mulVec, dotProduct, Fin.sum_univ_one, replicateCol_apply, hSinv_u, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [hWg, mulVec_smul]

/-- Residual expansion property (Remark 2.2): for a Ritz pair `(μ, u)` on `V` with `A - μ • 1`
nonsingular, the residual `jdResidual A μ u` is nonzero, orthogonal to `u`, and lies outside
`LinearMap.range V.mulVecLin`. -/
theorem jdResidual_notMem_range_of_isRitzPair {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det) :
    jdResidual A μ u ≠ 0 ∧ star u ⬝ᵥ jdResidual A μ u = 0 ∧
      jdResidual A μ u ∉ LinearMap.range V.mulVecLin := by
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := (isRitzPair_iff.mp hRitz).2.2.1
    simp [h0] at h1
  have hr0 : jdResidual A μ u ≠ 0 := by
    intro h0
    have hrec := inv_mulVec_jdResidual hdet u
    rw [h0, mulVec_zero] at hrec
    exact hu0 hrec.symm
  refine ⟨hr0, hRitz.inner_jdResidual_self, ?_⟩
  intro hmem
  have hfix : (V * Vᴴ) *ᵥ jdResidual A μ u = jdResidual A μ u :=
    (isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff
      (isRitzPair_iff.mp hRitz).1 _).mpr hmem
  rw [← mulVec_mulVec, (isRitzPair_iff.mp hRitz).2.2.2, mulVec_zero] at hfix
  exact hr0 hfix.symm

end StandardJD

end Papers.arxiv_1510_01073
