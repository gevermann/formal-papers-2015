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
public import Papers.arxiv_1510_01073.SchurReduction

/-!
# Preconditioned Jacobi–Davidson Correction Equation

Formalization of the preconditioned Jacobi–Davidson equation (Eq. (3.16)) at the end of
Section 3 of Wu and Pang (`arXiv:1510.01073v2`, lines 815–822):

1. **Complete KKT solvability trichotomy**: `precondJD_iff_exists_param`,
   `precondJD_existsUnique_sol_iff`, `precondJD_unique_sol_eq`, `precondJD_no_sol_iff`, and
   `precondJD_infinite_sol_iff` over infinite fields.
2. **Stagnation criteria**: `precondJD_notMem_range_iff` (range criterion when `K` is nonsingular)
   and `precondJD_notMem_range_iff_block` / `precondJD_notMem_range_iff_block_of_orth`
   (block-complement criterion when `U_botᴴ * K * U_bot` is nonsingular).
3. **Sharp `3 × 3` counterexamples to line 822**: `precondJD_line822_infinite_sol_counterexample`
   (infinitely many solutions despite nonsingular `A - μ I` and `K`) and
   `precondJD_line822_stagnation_without_defective_counterexample` (unique nonzero stagnating
   solution despite Hermitian `Vᴴ * A * V` with no defective eigenvalues).

## Main declarations

- `Papers.arxiv_1510_01073.precondJD_iff_exists_param`,
  `Papers.arxiv_1510_01073.precondJD_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.precondJD_unique_sol_eq`,
  `Papers.arxiv_1510_01073.precondJD_no_sol_iff`,
  `Papers.arxiv_1510_01073.precondJD_infinite_sol_iff`.
- `Papers.arxiv_1510_01073.precondJD_notMem_range_iff`,
  `Papers.arxiv_1510_01073.precondJD_notMem_range_iff_block`,
  `Papers.arxiv_1510_01073.precondJD_notMem_range_iff_block_of_orth`.
- `Papers.arxiv_1510_01073.precondJD_line822_infinite_sol_counterexample`,
  `Papers.arxiv_1510_01073.precondJD_line822_stagnation_without_defective_counterexample`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 3 (Eq. (3.16), lines 815–822):
  - Solvability and stagnation analysis of `(I - u uᴴ) K (I - u uᴴ) z = (I - u uᴴ) y`:
    `precondJD_existsUnique_sol_iff`, `precondJD_no_sol_iff`, `precondJD_infinite_sol_iff`,
    `precondJD_notMem_range_iff`, `precondJD_notMem_range_iff_block`,
    `precondJD_notMem_range_iff_block_of_orth`.

## Formalization notes

- Section 3, line 822 of `main.tex` states without qualification that Corollary 2.1 and
  Theorems 3.1–3.3 apply to the preconditioned equation Eq. (3.16). For general nonsingular
  preconditioners $K$ and Krylov right-hand sides ${\bf y} = (A - \widetilde{\lambda}_k I){\bf w}$,
  Eq. (3.16) may admit infinitely many solutions (`precondJD_line822_infinite_sol_counterexample`)
  and may suffer stagnation even when $V_k^{\rm H} A V_k$ has no defective eigenvalues
  (`precondJD_line822_stagnation_without_defective_counterexample`).
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. KKT / Schur trichotomy and range stagnation criterion (Eq. (3.16)) -/

section PreconditionedJD
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜] [StarRing 𝕜]

/-- KKT / Schur parameterization of `IsPrecondJDSol` (Eq. (3.16)): when
`star u ⬝ᵥ u = 1` and `IsUnit K.det`, solutions `z` correspond to scalars `α` satisfying
`α * (star u ⬝ᵥ (K⁻¹ *ᵥ u)) = -(star u ⬝ᵥ (K⁻¹ *ᵥ y))` via `z = K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u)`. -/
theorem precondJD_iff_exists_param {K : Matrix n n 𝕜} {u y z : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) :
    IsPrecondJDSol K u y z ↔
      ∃ α : 𝕜, α * (star u ⬝ᵥ (K⁻¹ *ᵥ u)) = -(star u ⬝ᵥ (K⁻¹ *ᵥ y)) ∧
        z = K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u) := by
  rw [isPrecondJDSol_iff]
  constructor
  · rintro ⟨hz_orth, hz_eq⟩
    have hproj_z : rankOneOrthComplProj u *ᵥ z = z :=
      (rankOneOrthComplProj_mulVec_eq_self_iff hu z).mpr hz_orth
    rw [← mulVec_mulVec, hproj_z, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub,
      rankOneOrthComplProj_mulVec_eq_zero_iff hu, Submodule.mem_span_singleton] at hz_eq
    obtain ⟨α, hα⟩ := hz_eq
    have hKz : K *ᵥ z = y + α • u := sub_eq_iff_eq_add'.mp hα.symm
    have hz_sol : z = K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u) := by
      calc z = K⁻¹ *ᵥ (K *ᵥ z) := by rw [mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]
        _ = K⁻¹ *ᵥ (y + α • u) := by rw [hKz]
        _ = K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u) := by rw [mulVec_add, mulVec_smul]
    refine ⟨α, ?_, hz_sol⟩
    have hdot := congrArg (star u ⬝ᵥ ·) hz_sol
    rw [hz_orth, dotProduct_add, dotProduct_smul, smul_eq_mul, add_comm] at hdot
    exact eq_neg_iff_add_eq_zero.mpr hdot.symm
  · rintro ⟨α, hα, rfl⟩
    have hz_orth : star u ⬝ᵥ (K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u)) = 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hα, add_neg_cancel]
    refine ⟨hz_orth, ?_⟩
    have hproj_z : rankOneOrthComplProj u *ᵥ (K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u)) =
        K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u) :=
      (rankOneOrthComplProj_mulVec_eq_self_iff hu _).mpr hz_orth
    have hKz : K *ᵥ (K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u)) = y + α • u := by
      simp only [mulVec_add, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
    rw [← mulVec_mulVec, hproj_z, ← mulVec_mulVec, hKz, mulVec_add, mulVec_smul,
      rankOneOrthComplProj_mulVec_self hu, smul_zero, add_zero]

/-- Preconditioned Jacobi–Davidson equation (Eq. (3.16)): unique solvability holds iff
`star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0`. -/
theorem precondJD_existsUnique_sol_iff {K : Matrix n n 𝕜} {u y : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) :
    (∃! z : n → 𝕜, IsPrecondJDSol K u y z) ↔ star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0 := by
  constructor
  · rintro ⟨z₀, hz₀, huniq⟩ h0
    obtain ⟨α, hα, hz_sol⟩ := (precondJD_iff_exists_param hu hK).mp hz₀
    have hKinv_u : K⁻¹ *ᵥ u ≠ 0 := by
      intro h0'
      have hu0 : u = 0 := by
        calc u = K *ᵥ (K⁻¹ *ᵥ u) := by rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
          _ = 0 := by rw [h0', mulVec_zero]
      simp [hu0] at hu
    have h0' : star u ⬝ᵥ (K⁻¹ *ᵥ y) = 0 := by
      rw [h0, mul_zero] at hα
      exact neg_eq_zero.mp hα.symm
    have hz₁ : IsPrecondJDSol K u y (K⁻¹ *ᵥ y + (α + 1) • (K⁻¹ *ᵥ u)) :=
      (precondJD_iff_exists_param hu hK).mpr ⟨α + 1, by rw [h0, h0', mul_zero, neg_zero], rfl⟩
    have hEq := huniq _ hz₁
    rw [hz_sol, add_smul, ← add_assoc, one_smul] at hEq
    exact hKinv_u (add_left_cancel (hEq.trans (add_zero _).symm))
  · intro hne
    let α := -(star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))
    refine ⟨K⁻¹ *ᵥ y + α • (K⁻¹ *ᵥ u),
      (precondJD_iff_exists_param hu hK).mpr ⟨α, div_mul_cancel₀ _ hne, rfl⟩, fun z hz ↦ ?_⟩
    obtain ⟨β, hβ, rfl⟩ := (precondJD_iff_exists_param hu hK).mp hz
    rw [show β = α from eq_div_of_mul_eq hne hβ]

/-- Explicit formula for the unique solution of the preconditioned Jacobi–Davidson equation
(Eq. (3.16)) when `star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0`. -/
theorem precondJD_unique_sol_eq {K : Matrix n n 𝕜} {u y z : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) (hz : IsPrecondJDSol K u y z)
    (hne : star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0) :
    z = K⁻¹ *ᵥ y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • (K⁻¹ *ᵥ u) := by
  obtain ⟨α, hα, rfl⟩ := (precondJD_iff_exists_param hu hK).mp hz
  have hα_eq : α = -(star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u)) := eq_div_of_mul_eq hne hα
  rw [hα_eq, neg_div, neg_smul, sub_eq_add_neg]

/-- Inconsistency characterization for the preconditioned Jacobi–Davidson equation
(Eq. (3.16)): no solution exists iff `star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0` and
`star u ⬝ᵥ (K⁻¹ *ᵥ y) ≠ 0`. -/
theorem precondJD_no_sol_iff {K : Matrix n n 𝕜} {u y : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) :
    (∀ z : n → 𝕜, ¬ IsPrecondJDSol K u y z) ↔
      star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0 ∧ star u ⬝ᵥ (K⁻¹ *ᵥ y) ≠ 0 := by
  constructor
  · intro hno
    have h0 : star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0 := by
      by_contra hne
      obtain ⟨z, hz, _⟩ := (precondJD_existsUnique_sol_iff hu hK).mpr hne
      exact hno z hz
    refine ⟨h0, fun hy0 ↦ ?_⟩
    exact hno (K⁻¹ *ᵥ y + (0 : 𝕜) • (K⁻¹ *ᵥ u))
      ((precondJD_iff_exists_param hu hK).mpr ⟨0, by rw [hy0, neg_zero, zero_mul], rfl⟩)
  · rintro ⟨h0, hyne⟩ z hz
    obtain ⟨α, hα, _⟩ := (precondJD_iff_exists_param hu hK).mp hz
    rw [h0, mul_zero] at hα
    exact hyne (neg_eq_zero.mp hα.symm)

/-- Infinite-solution characterization for the preconditioned Jacobi–Davidson equation
(Eq. (3.16)) over an infinite field: infinitely many solutions exist iff
`star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0` and `star u ⬝ᵥ (K⁻¹ *ᵥ y) = 0`. -/
theorem precondJD_infinite_sol_iff [Infinite 𝕜] {K : Matrix n n 𝕜} {u y : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) :
    {z : n → 𝕜 | IsPrecondJDSol K u y z}.Infinite ↔
      star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0 ∧ star u ⬝ᵥ (K⁻¹ *ᵥ y) = 0 := by
  constructor
  · intro hinf
    have h0 : star u ⬝ᵥ (K⁻¹ *ᵥ u) = 0 := by
      by_contra hne
      obtain ⟨z₀, _, huniq⟩ := (precondJD_existsUnique_sol_iff hu hK).mpr hne
      have hsub : {z : n → 𝕜 | IsPrecondJDSol K u y z}.Subsingleton :=
        fun z₁ hz₁ z₂ hz₂ ↦ (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm
      exact hinf hsub.finite
    obtain ⟨z₀, hz₀⟩ := hinf.nonempty
    obtain ⟨α, hα, _⟩ := (precondJD_iff_exists_param hu hK).mp hz₀
    rw [h0, mul_zero] at hα
    exact ⟨h0, neg_eq_zero.mp hα.symm⟩
  · rintro ⟨h0, hy0⟩
    have hKinv_u : K⁻¹ *ᵥ u ≠ 0 := by
      intro h0'
      have hu0 : u = 0 := by
        calc u = K *ᵥ (K⁻¹ *ᵥ u) := by rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
          _ = 0 := by rw [h0', mulVec_zero]
      simp [hu0] at hu
    let f : 𝕜 → (n → 𝕜) := fun c ↦ K⁻¹ *ᵥ y + c • (K⁻¹ *ᵥ u)
    have hf_inj : Function.Injective f := fun c₁ c₂ hEq ↦ by
      have hsub : (c₁ - c₂) • (K⁻¹ *ᵥ u) = 0 := by
        rw [sub_smul, add_left_cancel hEq, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hu'
      · exact sub_eq_zero.mp hc
      · exact absurd hu' hKinv_u
    have hf_mem : Set.range f ⊆ {z : n → 𝕜 | IsPrecondJDSol K u y z} := by
      rintro _ ⟨c, rfl⟩
      exact (precondJD_iff_exists_param hu hK).mpr ⟨c, by rw [h0, hy0, mul_zero, neg_zero], rfl⟩
    exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Range-membership stagnation criterion for the preconditioned equation (Eq. (3.16)):
when `star u ⬝ᵥ u = 1`, `IsUnit K.det`, and `star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0`,
`z ∉ LinearMap.range V.mulVecLin` iff
`y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • u ∉ LinearMap.range (K * V).mulVecLin`. -/
theorem precondJD_notMem_range_iff {k : Type*} [Fintype k]
    {K : Matrix n n 𝕜} {V : Matrix n k 𝕜} {u y z : n → 𝕜}
    (hu : star u ⬝ᵥ u = 1) (hK : IsUnit K.det) (hz : IsPrecondJDSol K u y z)
    (hne : star u ⬝ᵥ (K⁻¹ *ᵥ u) ≠ 0) :
    z ∉ LinearMap.range V.mulVecLin ↔
      (y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • u) ∉
        LinearMap.range (K * V).mulVecLin := by
  have hz_eq := precondJD_unique_sol_eq hu hK hz hne
  refine not_congr ?_
  rw [hz_eq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply] at hx ⊢
    calc (K * V) *ᵥ x = K *ᵥ (V *ᵥ x) := by rw [mulVec_mulVec]
      _ = K *ᵥ (K⁻¹ *ᵥ y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • (K⁻¹ *ᵥ u)) := by
          rw [hx]
      _ = y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • u := by
          simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply] at hx ⊢
    calc V *ᵥ x = K⁻¹ *ᵥ (K *ᵥ (V *ᵥ x)) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]
      _ = K⁻¹ *ᵥ (y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • u) := by
          rw [mulVec_mulVec x K V, hx]
      _ = K⁻¹ *ᵥ y - ((star u ⬝ᵥ (K⁻¹ *ᵥ y)) / (star u ⬝ᵥ (K⁻¹ *ᵥ u))) • (K⁻¹ *ᵥ u) := by
          rw [mulVec_sub, mulVec_smul]

end PreconditionedJD

/-! ### 2. Block-complement stagnation criterion (Eq. (3.16)) -/

section PreconditionedJDBlock
variable {n m₂ m₃ 𝕜 : Type*} [Fintype n] [DecidableEq n]
  [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
  [Field 𝕜] [StarRing 𝕜]

private lemma unitaryCompl_blocks_id {u : n → 𝕜} {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃)) :
    (replicateCol (Fin 1) u)ᴴ * V₂ = 0 ∧ (replicateCol (Fin 1) u)ᴴ * V₃ = 0 ∧
      V₂ᴴ * V₂ = 1 ∧ V₂ᴴ * V₃ = 0 ∧ V₃ᴴ * V₃ = 1 := by
  have hU_cols : (fromCols V₂ V₃)ᴴ * fromCols V₂ V₃ = 1 :=
    isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← fromBlocks_one, fromBlocks_inj] at hU_cols
  have huU : (replicateCol (Fin 1) u)ᴴ * fromCols V₂ V₃ = 0 := (isUnitaryCompl_iff.mp hU).2.2.1
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at huU
  exact ⟨huU.1, huU.2, hU_cols.1, hU_cols.2.1, hU_cols.2.2.2⟩

private lemma precondJD_block_sol_eq {K : Matrix n n 𝕜} {u y z : n → 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (hsub : IsUnit ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃).det)
    (hz : IsPrecondJDSol K u y z) :
    let U_bot := fromCols V₂ V₃
    let D := (U_botᴴ * K * U_bot)⁻¹
    z = V₂ *ᵥ (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) +
      V₃ *ᵥ (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
  let U_bot := fromCols V₂ V₃
  let D := (U_botᴴ * K * U_bot)⁻¹
  have hu1 : star u ⬝ᵥ u = 1 :=
    (isUnitaryCols_replicateCol_fin_one_iff u).mp (isUnitaryCompl_iff.mp hU).1
  have hU_cols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  obtain ⟨hz_orth, hz_eq⟩ := isPrecondJDSol_iff.mp hz
  have hproj_z : (U_bot * U_botᴴ) *ᵥ z = z := by
    rw [← hU.orthComplProj_eq, orthComplProj_replicateCol_fin_one]
    exact (rankOneOrthComplProj_mulVec_eq_self_iff hu1 z).mpr hz_orth
  have hred : (U_botᴴ * K * U_bot) *ᵥ (U_botᴴ *ᵥ z) = U_botᴴ *ᵥ y := by
    have hmul := congrArg (U_botᴴ *ᵥ ·) hz_eq
    rw [← orthComplProj_replicateCol_fin_one, hU.orthComplProj_eq] at hmul
    simp only [mulVec_mulVec] at hmul
    have hlhs : U_botᴴ * (U_bot * U_botᴴ * K * (U_bot * U_botᴴ)) =
        U_botᴴ * K * U_bot * U_botᴴ := by
      simp only [← Matrix.mul_assoc]
      rw [hU_cols, Matrix.one_mul]
    have hrhs : U_botᴴ * (U_bot * U_botᴴ) = U_botᴴ := by
      rw [← Matrix.mul_assoc, hU_cols, Matrix.one_mul]
    rw [hlhs, hrhs] at hmul
    simpa only [Matrix.mul_assoc, mulVec_mulVec] using hmul
  have hU_z : U_botᴴ *ᵥ z = D *ᵥ (U_botᴴ *ᵥ y) := by
    calc U_botᴴ *ᵥ z = D *ᵥ ((U_botᴴ * K * U_bot) *ᵥ (U_botᴴ *ᵥ z)) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hsub, one_mulVec]
      _ = D *ᵥ (U_botᴴ *ᵥ y) := by rw [hred]
  have hDy : D *ᵥ (U_botᴴ *ᵥ y) = Sum.elim
      (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y))
      (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec]
    ext (i | i) <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec, dotProduct] <;>
      rw [Fintype.sum_sum_type] <;> rfl
  calc z = U_bot *ᵥ (U_botᴴ *ᵥ z) := by rw [mulVec_mulVec, hproj_z]
    _ = U_bot *ᵥ (D *ᵥ (U_botᴴ *ᵥ y)) := by rw [hU_z]
    _ = V₂ *ᵥ (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) +
        V₃ *ᵥ (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
        rw [hDy, fromCols_mulVec_sumElim]

/-- Block-complement stagnation criterion for the preconditioned Jacobi–Davidson equation
(Eq. (3.16)): when `U_bot = [V₂, V₃]` satisfies `IsUnitaryCompl (replicateCol 1 u) U_bot`,
`V = [u, V₂]`, and `IsUnit (U_botᴴ * K * U_bot).det`, a solution `z` leaves `span{V}` iff
`D₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D₂₂ *ᵥ (V₃ᴴ *ᵥ y) ≠ 0`, where `D = (U_botᴴ * K * U_bot)⁻¹`. -/
theorem precondJD_notMem_range_iff_block {K : Matrix n n 𝕜} {u y z : n → 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (hsub : IsUnit ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃).det)
    (hz : IsPrecondJDSol K u y z) :
    let V := fromCols (replicateCol (Fin 1) u) V₂
    let D := ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃)⁻¹
    z ∉ LinearMap.range V.mulVecLin ↔
      D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y) ≠ 0 := by
  dsimp only
  let V := fromCols (replicateCol (Fin 1) u) V₂
  let D := ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃)⁻¹
  obtain ⟨huV₂, huV₃, hV₂₂, hV₂₃, hV₃₃⟩ := unitaryCompl_blocks_id hU
  have hu_unit : (replicateCol (Fin 1) u).IsUnitaryCols := (isUnitaryCompl_iff.mp hU).1
  have hV_unit : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      isUnitaryCols_iff.mp hu_unit, huV₂, hV₂₂, ← fromBlocks_one]
    have hV₂u : V₂ᴴ * replicateCol (Fin 1) u = 0 := by
      simpa [conjTranspose_mul] using congrArg conjTranspose huV₂
    rw [hV₂u]
  have hVV_V₂ : (V * Vᴴ) * V₂ = V₂ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.add_mul,
      Matrix.mul_assoc, huV₂, Matrix.mul_zero, zero_add, Matrix.mul_assoc, hV₂₂, Matrix.mul_one]
  have hVV_V₃ : (V * Vᴴ) * V₃ = 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.add_mul,
      Matrix.mul_assoc, huV₃, Matrix.mul_zero, zero_add, Matrix.mul_assoc, hV₂₃, Matrix.mul_zero]
  have hz_eq := precondJD_block_sol_eq hU hsub hz
  dsimp only at hz_eq
  have hproj : (V * Vᴴ) *ᵥ z =
      V₂ *ᵥ (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
    rw [hz_eq, mulVec_add,
      mulVec_mulVec (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) (V * Vᴴ) V₂,
      hVV_V₂,
      mulVec_mulVec (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) (V * Vᴴ) V₃,
      hVV_V₃, zero_mulVec, add_zero]
  have hsub_proj : z - (V * Vᴴ) *ᵥ z =
      V₃ *ᵥ (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
    calc z - (V * Vᴴ) *ᵥ z =
        (V₂ *ᵥ (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) +
          V₃ *ᵥ (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y))) -
        V₂ *ᵥ (D.toBlocks₁₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
          rw [← hz_eq, ← hproj]
      _ = V₃ *ᵥ (D.toBlocks₂₁ *ᵥ (V₂ᴴ *ᵥ y) + D.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ y)) :=
          add_sub_cancel_left _ _
  have hV₃_inj : Function.Injective V₃.mulVec :=
    IsUnitaryCols.mulVec_injective (isUnitaryCols_iff.mpr hV₃₃)
  change z ∉ LinearMap.range V.mulVecLin ↔ _
  rw [← isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hV_unit z, eq_comm, ← sub_eq_zero,
    hsub_proj]
  exact not_congr ⟨fun h0 ↦ hV₃_inj (h0.trans (mulVec_zero V₃).symm),
    fun h0 ↦ by rw [h0, mulVec_zero]⟩

/-- Specialization of the block criterion for Eq. (3.16) when `V₂ᴴ *ᵥ y = 0` (e.g.
`y = ±jdResidual A μ u` for a Ritz pair): `z ∉ span{V}` iff `(V₃ * D₂₂ * V₃ᴴ) *ᵥ y ≠ 0`. -/
theorem precondJD_notMem_range_iff_block_of_orth {K : Matrix n n 𝕜} {u y z : n → 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (hsub : IsUnit ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃).det)
    (hyV₂ : V₂ᴴ *ᵥ y = 0) (hz : IsPrecondJDSol K u y z) :
    let V := fromCols (replicateCol (Fin 1) u) V₂
    let D₂₂ := ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃)⁻¹.toBlocks₂₂
    z ∉ LinearMap.range V.mulVecLin ↔ (V₃ * D₂₂ * V₃ᴴ) *ᵥ y ≠ 0 := by
  have hblk := precondJD_notMem_range_iff_block hU hsub hz
  dsimp only at hblk ⊢
  let D₂₂ := ((fromCols V₂ V₃)ᴴ * K * fromCols V₂ V₃)⁻¹.toBlocks₂₂
  rw [hyV₂, mulVec_zero, zero_add] at hblk
  have hV₃_inj : Function.Injective V₃.mulVec :=
    IsUnitaryCols.mulVec_injective (isUnitaryCols_iff.mpr (unitaryCompl_blocks_id hU).2.2.2.2)
  change z ∉ LinearMap.range (fromCols (replicateCol (Fin 1) u) V₂).mulVecLin ↔
    (V₃ * D₂₂ * V₃ᴴ) *ᵥ y ≠ 0
  have hV₃_mul : (V₃ * D₂₂ * V₃ᴴ) *ᵥ y = V₃ *ᵥ (D₂₂ *ᵥ (V₃ᴴ *ᵥ y)) := by
    rw [Matrix.mul_assoc V₃ D₂₂ V₃ᴴ, ← mulVec_mulVec y V₃ (D₂₂ * V₃ᴴ), ← mulVec_mulVec y D₂₂ V₃ᴴ]
  rw [hblk, hV₃_mul]
  exact not_congr ⟨fun h0 ↦ by rw [h0, mulVec_zero],
    fun h0 ↦ hV₃_inj (h0.trans (mulVec_zero V₃).symm)⟩

end PreconditionedJDBlock

/-! ### 3. Sharp `3 × 3` counterexamples to line 822 -/

section PreconditionedJDCounterexamples

private noncomputable def precondExA : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 2, 5]

private noncomputable def precondExU : Fin 3 → ℂ := ![3 / 5, 0, 4 / 5]

private def precondExE₁ : Fin 3 → ℂ := ![0, 1, 0]

private noncomputable def precondExQ₂ : Fin 3 → ℂ := ![-4 / 5, 0, 3 / 5]

private noncomputable def precondExV : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then precondExU i else precondExE₁ i

private noncomputable def precondExQ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match j.val with
    | 0 => precondExU i
    | 1 => precondExE₁ i
    | _ => precondExQ₂ i

private lemma precondExQ_unitary :
    precondExQᴴ * precondExQ = 1 ∧ precondExQ * precondExQᴴ = 1 := by
  have h1 : precondExQᴴ * precondExQ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [precondExQ, precondExU, precondExE₁, precondExQ₂, Matrix.mul_apply,
        Fin.sum_univ_three, map_ofNat]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private lemma precondExQ_basis_actions :
    (precondExQ *ᵥ ![1, 0, 0] = precondExU ∧
      precondExQ *ᵥ ![0, 1, 0] = precondExE₁ ∧
      precondExQ *ᵥ ![0, 0, 1] = precondExQ₂) ∧
    (precondExQᴴ *ᵥ precondExU = ![1, 0, 0] ∧
      precondExQᴴ *ᵥ precondExE₁ = ![0, 1, 0] ∧
      precondExQᴴ *ᵥ precondExQ₂ = ![0, 0, 1]) := by
  have hc : precondExQ *ᵥ ![1, 0, 0] = precondExU ∧
      precondExQ *ᵥ ![0, 1, 0] = precondExE₁ ∧
      precondExQ *ᵥ ![0, 0, 1] = precondExQ₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      norm_num [precondExQ, precondExU, precondExE₁, precondExQ₂, mulVec, dotProduct,
        Fin.sum_univ_three]
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [← hc.1, mulVec_mulVec, precondExQ_unitary.1, one_mulVec]
  · rw [← hc.2.1, mulVec_mulVec, precondExQ_unitary.1, one_mulVec]
  · rw [← hc.2.2, mulVec_mulVec, precondExQ_unitary.1, one_mulVec]

private lemma precondEx_isRitzPair :
    IsRitzPair precondExA precondExV (89 / 25 : ℂ) precondExU := by
  rw [isRitzPair_iff]
  refine ⟨?_, ⟨![1, 0], ?_⟩, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [precondExV, precondExU, precondExE₁, Matrix.mul_apply, Fin.sum_univ_three,
        map_ofNat]
  · ext i; fin_cases i <;>
      norm_num [precondExV, precondExU, precondExE₁, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [precondExU, dotProduct, Fin.sum_univ_three, map_ofNat]
  · ext j; fin_cases j <;>
      norm_num [precondExA, precondExV, precondExU, precondExE₁, jdResidual_def, mulVec,
        dotProduct, Fin.sum_univ_three, map_ofNat]

private lemma precondEx_isUnit_det :
    IsUnit (precondExA - (89 / 25 : ℂ) • 1).det := by
  have hdiag : precondExA - (89 / 25 : ℂ) • 1 =
      diagonal ![-64 / 25, -39 / 25, 36 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [precondExA]
  rw [hdiag, det_diagonal, Fin.prod_univ_three]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma precondExV_proj_not_defective :
    ¬ (precondExVᴴ * precondExA * precondExV).IsDefectiveEigenvalue (89 / 25 : ℂ) := by
  have hHerm : (precondExVᴴ * precondExA * precondExV).IsHermitian := by
    have hA : precondExA.IsHermitian := by
      dsimp only [precondExA]
      rw [isHermitian_diagonal_iff]
      intro i; fin_cases i <;> simp
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  exact hHerm.not_isDefectiveEigenvalue (89 / 25 : ℂ)

/-- Counterexample to Section 3, line 822 (`main.tex`):
unlike Corollary 2.1, the preconditioned equation Eq. (3.16) with
`IsRitzPair A V μ u`, `IsUnit (A - μ • 1).det`, `IsUnit K.det`, and `y = (A - μ • 1) *ᵥ w` (`w ≠ 0`)
can admit infinitely many solutions. -/
theorem precondJD_line822_infinite_sol_counterexample :
    ∃ (A K : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 3) (Fin 2) ℂ)
      (μ : ℂ) (u w : Fin 3 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧ IsUnit K.det ∧ w ≠ 0 ∧
        {z : Fin 3 → ℂ | IsPrecondJDSol K u ((A - μ • 1) *ᵥ w) z}.Infinite := by
  let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let K := precondExQ * S * precondExQᴴ
  have hS_sq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hK_sq : K * K = 1 := by
    calc K * K = precondExQ * S * (precondExQᴴ * precondExQ) * S * precondExQᴴ := by
          simp only [K, Matrix.mul_assoc]
      _ = precondExQ * (S * S) * precondExQᴴ := by
          rw [precondExQ_unitary.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_sq, Matrix.mul_one, precondExQ_unitary.2]
  have hK_det : IsUnit K.det := by
    have hdetmul := congrArg Matrix.det hK_sq
    rw [det_mul, det_one] at hdetmul
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)
  have hK_inv : K⁻¹ = K := inv_eq_right_inv hK_sq
  have ⟨hQ_cols, hQ_adj⟩ := precondExQ_basis_actions
  have hKinv_u : K⁻¹ *ᵥ precondExU = precondExQ₂ := by
    rw [hK_inv]
    dsimp only [K]
    rw [← mulVec_mulVec precondExU (precondExQ * S) precondExQᴴ, hQ_adj.1,
      ← mulVec_mulVec (![1, 0, 0]) precondExQ S]
    have hSe0 : S *ᵥ ![1, 0, 0] = ![0, 0, 1] := by
      ext i; fin_cases i <;> norm_num [S, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hSe0, hQ_cols.2.2]
  have hy : (precondExA - (89 / 25 : ℂ) • 1) *ᵥ precondExE₁ = (-39 / 25 : ℂ) • precondExE₁ := by
    ext i; fin_cases i <;>
      norm_num [precondExA, precondExE₁, mulVec, dotProduct, Fin.sum_univ_three]
  have hKinv_y : K⁻¹ *ᵥ ((precondExA - (89 / 25 : ℂ) • 1) *ᵥ precondExE₁) =
      (-39 / 25 : ℂ) • precondExE₁ := by
    rw [hy, hK_inv, mulVec_smul]
    congr 1
    dsimp only [K]
    rw [← mulVec_mulVec precondExE₁ (precondExQ * S) precondExQᴴ, hQ_adj.2.1,
      ← mulVec_mulVec (![0, 1, 0]) precondExQ S]
    have hSe1 : S *ᵥ ![0, 1, 0] = ![0, 1, 0] := by
      ext i; fin_cases i <;> norm_num [S, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hSe1, hQ_cols.2.1]
  have hu1 : star precondExU ⬝ᵥ precondExU = 1 :=
    (isRitzPair_iff.mp precondEx_isRitzPair).2.2.1
  have huK_u : star precondExU ⬝ᵥ (K⁻¹ *ᵥ precondExU) = 0 := by
    rw [hKinv_u]
    norm_num [precondExU, precondExQ₂, dotProduct, Fin.sum_univ_three, map_ofNat]
  have huK_y :
      star precondExU ⬝ᵥ (K⁻¹ *ᵥ ((precondExA - (89 / 25 : ℂ) • 1) *ᵥ precondExE₁)) = 0 := by
    rw [hKinv_y, dotProduct_smul, smul_eq_mul]
    norm_num [precondExU, precondExE₁, dotProduct, Fin.sum_univ_three]
  have hw0 : precondExE₁ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; norm_num [precondExE₁] at h1
  exact ⟨precondExA, K, precondExV, 89 / 25, precondExU, precondExE₁, precondEx_isRitzPair,
    precondEx_isUnit_det, hK_det, hw0,
    (precondJD_infinite_sol_iff hu1 hK_det).mpr ⟨huK_u, huK_y⟩⟩

/-- Counterexample to Section 3, line 822 (`main.tex`):
unlike Theorem 3.3, even with `y = jdResidual A μ u` (`w = u`),
`IsRitzPair A V μ u`, `IsUnit (A - μ • 1).det`, and `IsUnit K.det`, the preconditioned equation
Eq. (3.16) can have a unique nonzero solution `z ∈ LinearMap.range V.mulVecLin` (stagnation)
while `(Vᴴ * A * V)` has no defective eigenvalues. -/
theorem precondJD_line822_stagnation_without_defective_counterexample :
    ∃ (A K : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 3) (Fin 2) ℂ)
      (μ : ℂ) (u z : Fin 3 → ℂ),
      IsRitzPair A V μ u ∧ IsUnit (A - μ • 1).det ∧ IsUnit K.det ∧
        IsPrecondJDSol K u (jdResidual A μ u) z ∧
        (∃! w, IsPrecondJDSol K u (jdResidual A μ u) w) ∧
        z ≠ 0 ∧ z ∈ LinearMap.range V.mulVecLin ∧ ¬ (Vᴴ * A * V).IsDefectiveEigenvalue μ := by
  let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 2 => 1
    | 2, 1 => 48 / 25
    | _, _ => 0
  let Sinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 2 => 25 / 48
    | 2, 1 => 1
    | _, _ => 0
  let K := precondExQ * S * precondExQᴴ
  let Kinv := precondExQ * Sinv * precondExQᴴ
  have hS_inv : S * Sinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Sinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hK_mul : K * Kinv = 1 := by
    calc K * Kinv = precondExQ * S * (precondExQᴴ * precondExQ) * Sinv * precondExQᴴ := by
          simp only [K, Kinv, Matrix.mul_assoc]
      _ = precondExQ * (S * Sinv) * precondExQᴴ := by
          rw [precondExQ_unitary.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv, Matrix.mul_one, precondExQ_unitary.2]
  have hK_det : IsUnit K.det := by
    have hdetmul := congrArg Matrix.det hK_mul
    rw [det_mul, det_one] at hdetmul
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)
  have hK_inv : K⁻¹ = Kinv := inv_eq_right_inv hK_mul
  have ⟨hQ_cols, hQ_adj⟩ := precondExQ_basis_actions
  have hKinv_u : K⁻¹ *ᵥ precondExU = precondExU := by
    rw [hK_inv]
    dsimp only [Kinv]
    rw [← mulVec_mulVec precondExU (precondExQ * Sinv) precondExQᴴ, hQ_adj.1,
      ← mulVec_mulVec (![1, 0, 0]) precondExQ Sinv]
    have hSe0 : Sinv *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      ext i; fin_cases i <;> norm_num [Sinv, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hSe0, hQ_cols.1]
  have hres : jdResidual precondExA (89 / 25 : ℂ) precondExU = (48 / 25 : ℂ) • precondExQ₂ := by
    ext i; fin_cases i <;>
      norm_num [precondExA, precondExU, precondExQ₂, jdResidual_def, mulVec, dotProduct,
        Fin.sum_univ_three]
  have hKinv_res : K⁻¹ *ᵥ jdResidual precondExA (89 / 25 : ℂ) precondExU = precondExE₁ := by
    rw [hres, hK_inv, mulVec_smul]
    dsimp only [Kinv]
    rw [← mulVec_mulVec precondExQ₂ (precondExQ * Sinv) precondExQᴴ, hQ_adj.2.2,
      ← mulVec_mulVec (![0, 0, 1]) precondExQ Sinv]
    have hSe2' : (48 / 25 : ℂ) • (Sinv *ᵥ ![0, 0, 1]) = ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Sinv, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> norm_num
    rw [← mulVec_smul, hSe2', hQ_cols.2.1]
  have hu1 : star precondExU ⬝ᵥ precondExU = 1 :=
    (isRitzPair_iff.mp precondEx_isRitzPair).2.2.1
  have huK_u : star precondExU ⬝ᵥ (K⁻¹ *ᵥ precondExU) = 1 := by rw [hKinv_u, hu1]
  have hne : star precondExU ⬝ᵥ (K⁻¹ *ᵥ precondExU) ≠ 0 := by rw [huK_u]; exact one_ne_zero
  obtain ⟨z, hz, hz_uniq⟩ :=
    (precondJD_existsUnique_sol_iff (y := jdResidual precondExA (89 / 25 : ℂ) precondExU)
      hu1 hK_det).mpr hne
  have hz_eq : z = precondExE₁ := by
    rw [precondJD_unique_sol_eq hu1 hK_det hz hne, hKinv_res, huK_u, div_one]
    have hu_e1 : star precondExU ⬝ᵥ precondExE₁ = 0 := by
      norm_num [precondExU, precondExE₁, dotProduct, Fin.sum_univ_three]
    rw [hu_e1, zero_smul, sub_zero]
  rw [hz_eq] at hz hz_uniq
  have he1_ne : precondExE₁ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; norm_num [precondExE₁] at h1
  have he1_mem : precondExE₁ ∈ LinearMap.range precondExV.mulVecLin := by
    refine ⟨![0, 1], ?_⟩
    ext i; fin_cases i <;>
      norm_num [precondExV, precondExE₁, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨precondExA, K, precondExV, 89 / 25, precondExU, precondExE₁, precondEx_isRitzPair,
    precondEx_isUnit_det, hK_det, hz, ⟨precondExE₁, hz, hz_uniq⟩, he1_ne, he1_mem,
    precondExV_proj_not_defective⟩

end PreconditionedJDCounterexamples

end Papers.arxiv_1510_01073
