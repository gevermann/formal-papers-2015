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

/-!
# Existence and Uniqueness for Two-Sided Jacobi–Davidson Correction Equations

Formalization of Theorem 2.3 in Section 2 of Wu and Pang (`arXiv:1510.01073v2`, lines 438–444),
establishing scalar Schur parameterizations, conjugate-transpose resolvent duality,
unique-vs.-no-solution dichotomies, explicit unique-solution formulas, and non-Hermitian complex
witnesses for the biorthonormal (Eqs. (1.6), (1.7)) and orthogonal (Eqs. (1.8), (1.9)) two-sided
Jacobi–Davidson correction equations.

## Main declarations

- `Papers.arxiv_1510_01073.star_dotProduct_inv_conjTranspose_sub_star_smul`,
  `Papers.arxiv_1510_01073.isTwoSidedBiorthRightSol_iff_exists_param`,
  `Papers.arxiv_1510_01073.isTwoSidedOrthRightSol_iff_exists_param`.
- `Papers.arxiv_1510_01073.twoSidedBiorthRight_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedBiorthRight_no_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedBiorthLeft_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedBiorthLeft_no_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedBiorthRight_unique_sol_eq`,
  `Papers.arxiv_1510_01073.twoSidedBiorthLeft_unique_sol_eq`.
- `Papers.arxiv_1510_01073.twoSidedOrthRight_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_no_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_unique_sol_eq`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_existsUnique_sol_iff_rclike`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_no_sol_iff_rclike`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_existsUnique_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_no_sol_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_unique_sol_eq`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_existsUnique_sol_iff_rclike`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_no_sol_iff_rclike`,
  `Papers.arxiv_1510_01073.exists_twoSided_unique_sol_witness`,
  `Papers.arxiv_1510_01073.exists_twoSided_no_sol_witness`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 2 (lines 438–444):
  - Theorem 2.3(i) (Eqs. (1.6), (1.7), line 441):
    `twoSidedBiorthRight_existsUnique_sol_iff`, `twoSidedBiorthRight_no_sol_iff`,
    `twoSidedBiorthLeft_existsUnique_sol_iff`, `twoSidedBiorthLeft_no_sol_iff`.
  - Theorem 2.3(ii) (Eq. (1.8), line 442):
    `twoSidedOrthRight_existsUnique_sol_iff`, `twoSidedOrthRight_no_sol_iff`,
    `twoSidedOrthRight_existsUnique_sol_iff_rclike`, `twoSidedOrthRight_no_sol_iff_rclike`.
  - Theorem 2.3(iii) (Eq. (1.9), line 443):
    `twoSidedOrthLeft_existsUnique_sol_iff`, `twoSidedOrthLeft_no_sol_iff`,
    `twoSidedOrthLeft_existsUnique_sol_iff_rclike`, `twoSidedOrthLeft_no_sol_iff_rclike`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for a note on conjugate-transpose resolvent duality and
non-isotropy in Theorem 2.3(ii)–(iii) (Eqs. (1.8)–(1.9)) over general commutative star fields.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Resolvent duality and Schur parameterizations -/

section TwoSidedJD
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [Field 𝕜] [StarRing 𝕜]

/-- Conjugate-transpose resolvent duality:
`star x ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ y) = star (star y ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ x))`. -/
theorem star_dotProduct_inv_conjTranspose_sub_star_smul {A : Matrix n n 𝕜} {θ : 𝕜}
    (hdet : IsUnit (A - θ • 1).det) (x y : n → 𝕜) :
    star x ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ y) = star (star y ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ x)) := by
  have hEq : Aᴴ - star θ • (1 : Matrix n n 𝕜) = (A - θ • 1)ᴴ := by
    simp [conjTranspose_sub, conjTranspose_smul]
  have hinv : (Aᴴ - star θ • 1)⁻¹ = ((A - θ • 1)⁻¹)ᴴ := by
    rw [hEq]
    have hmul : (A - θ • 1)ᴴ * ((A - θ • 1)⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ hdet, conjTranspose_one]
    have hdet' : IsUnit (A - θ • 1)ᴴ.det := by
      rw [det_conjTranspose]
      exact hdet.map (starRingEnd 𝕜)
    calc (A - θ • 1)ᴴ⁻¹ = (A - θ • 1)ᴴ⁻¹ * ((A - θ • 1)ᴴ * ((A - θ • 1)⁻¹)ᴴ) := by
          rw [hmul, Matrix.mul_one]
      _ = ((A - θ • 1)ᴴ⁻¹ * (A - θ • 1)ᴴ) * ((A - θ • 1)⁻¹)ᴴ := by rw [Matrix.mul_assoc]
      _ = ((A - θ • 1)⁻¹)ᴴ := by rw [nonsing_inv_mul _ hdet', Matrix.one_mul]
  rw [hinv, star_dotProduct, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose]

/-- Schur parameterization of `IsTwoSidedBiorthRightSol` (Eq. (1.6)): under
`star q ⬝ᵥ p = 1`, `star p ⬝ᵥ jdResidual A θ q = 0`, and `IsUnit (A - θ • 1).det`, solutions
`s` correspond to scalars `α` with `α * (star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)) = 1` via
`s = -q + α • ((A - θ • 1)⁻¹ *ᵥ q)`. -/
theorem isTwoSidedBiorthRightSol_iff_exists_param {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p s : n → 𝕜} (hqp : star q ⬝ᵥ p = 1) (hres : star p ⬝ᵥ jdResidual A θ q = 0)
    (hdet : IsUnit (A - θ • 1).det) :
    IsTwoSidedBiorthRightSol A θ q p s ↔
      ∃ α : 𝕜, α * (star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)) = 1 ∧
        s = -q + α • ((A - θ • 1)⁻¹ *ᵥ q) := by
  have hpq : star p ⬝ᵥ q = 1 := by rw [star_dotProduct, hqp, star_one]
  have hpq0 : star p ⬝ᵥ q ≠ 0 := by rw [hpq]; exact one_ne_zero
  rw [← isTwoSidedObliqueRightSol_iff_isTwoSidedBiorthRightSol A θ hqp s,
    isTwoSidedObliqueRightSol_iff]
  set M : Matrix n n 𝕜 := A - θ • 1
  constructor
  · rintro ⟨hs_orth, hs_eq⟩
    have hproj_s : obliqueComplProj q p *ᵥ s = s :=
      (obliqueComplProj_mulVec_eq_self_iff hpq0 s).mpr hs_orth
    rw [← mulVec_mulVec, hproj_s, ← mulVec_mulVec, obliqueComplProj_mulVec, hpq, div_one,
      sub_eq_iff_eq_add] at hs_eq
    set α : 𝕜 := star p ⬝ᵥ (M *ᵥ s)
    have hs_sol : s = -q + α • (M⁻¹ *ᵥ q) := by
      calc s = M⁻¹ *ᵥ (M *ᵥ s) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
        _ = M⁻¹ *ᵥ (-jdResidual A θ q + α • q) := by nth_rw 1 [hs_eq]
        _ = -(M⁻¹ *ᵥ jdResidual A θ q) + α • (M⁻¹ *ᵥ q) := by
            rw [mulVec_add, mulVec_neg, mulVec_smul]
        _ = -q + α • (M⁻¹ *ᵥ q) := by rw [inv_mulVec_jdResidual hdet q]
    refine ⟨α, ?_, hs_sol⟩
    have hdot := congrArg (star p ⬝ᵥ ·) hs_sol
    rw [hs_orth, dotProduct_add, dotProduct_neg, hpq, dotProduct_smul, smul_eq_mul] at hdot
    exact (neg_add_eq_zero.mp hdot.symm).symm
  · rintro ⟨α, hα, rfl⟩
    have hs_orth : star p ⬝ᵥ (-q + α • (M⁻¹ *ᵥ q)) = 0 := by
      rw [dotProduct_add, dotProduct_neg, hpq, dotProduct_smul, smul_eq_mul, hα, neg_add_cancel]
    refine ⟨hs_orth, ?_⟩
    have hproj_s : obliqueComplProj q p *ᵥ (-q + α • (M⁻¹ *ᵥ q)) = -q + α • (M⁻¹ *ᵥ q) :=
      (obliqueComplProj_mulVec_eq_self_iff hpq0 _).mpr hs_orth
    have hMs : M *ᵥ (-q + α • (M⁻¹ *ᵥ q)) = -jdResidual A θ q + α • q := by
      rw [mulVec_add, mulVec_neg, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
        jdResidual_def]
    rw [← mulVec_mulVec, hproj_s, ← mulVec_mulVec, hMs, mulVec_add, mulVec_smul,
      obliqueComplProj_mulVec_self hpq0, smul_zero, add_zero, obliqueComplProj_mulVec,
      dotProduct_neg, hres, neg_zero, zero_div, zero_smul, sub_zero]

/-- Schur parameterization of `IsTwoSidedOrthRightSol` (Eq. (1.8)): under
`star p ⬝ᵥ q ≠ 0`, `star p ⬝ᵥ jdResidual A θ q = 0`, and `IsUnit (A - θ • 1).det`, solutions
`s` correspond to scalars `α` with `α * (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)) = star q ⬝ᵥ q` via
`s = -q + α • ((A - θ • 1)⁻¹ *ᵥ q)`. -/
theorem isTwoSidedOrthRightSol_iff_exists_param {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p s : n → 𝕜} (hpq : star p ⬝ᵥ q ≠ 0) (hres : star p ⬝ᵥ jdResidual A θ q = 0)
    (hdet : IsUnit (A - θ • 1).det) :
    IsTwoSidedOrthRightSol A θ q p s ↔
      ∃ α : 𝕜, α * (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)) = star q ⬝ᵥ q ∧
        s = -q + α • ((A - θ • 1)⁻¹ *ᵥ q) := by
  rw [isTwoSidedOrthRightSol_iff]
  set M : Matrix n n 𝕜 := A - θ • 1
  constructor
  · rintro ⟨hs_orth, hs_eq⟩
    have hproj_s : rankOneOrthComplProj q *ᵥ s = s := by
      rw [rankOneOrthComplProj_mulVec, hs_orth, zero_smul, sub_zero]
    rw [← mulVec_mulVec, hproj_s, ← mulVec_mulVec, obliqueComplProj_mulVec,
      sub_eq_iff_eq_add] at hs_eq
    set α : 𝕜 := (star p ⬝ᵥ (M *ᵥ s)) / (star p ⬝ᵥ q)
    have hs_sol : s = -q + α • (M⁻¹ *ᵥ q) := by
      calc s = M⁻¹ *ᵥ (M *ᵥ s) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
        _ = M⁻¹ *ᵥ (-jdResidual A θ q + α • q) := by nth_rw 1 [hs_eq]
        _ = -(M⁻¹ *ᵥ jdResidual A θ q) + α • (M⁻¹ *ᵥ q) := by
            rw [mulVec_add, mulVec_neg, mulVec_smul]
        _ = -q + α • (M⁻¹ *ᵥ q) := by rw [inv_mulVec_jdResidual hdet q]
    refine ⟨α, ?_, hs_sol⟩
    have hdot := congrArg (star q ⬝ᵥ ·) hs_sol
    rw [hs_orth, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hdot
    exact (neg_add_eq_zero.mp hdot.symm).symm
  · rintro ⟨α, hα, rfl⟩
    have hs_orth : star q ⬝ᵥ (-q + α • (M⁻¹ *ᵥ q)) = 0 := by
      rw [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, hα, neg_add_cancel]
    refine ⟨hs_orth, ?_⟩
    have hproj_s : rankOneOrthComplProj q *ᵥ (-q + α • (M⁻¹ *ᵥ q)) = -q + α • (M⁻¹ *ᵥ q) := by
      rw [rankOneOrthComplProj_mulVec, hs_orth, zero_smul, sub_zero]
    have hMs : M *ᵥ (-q + α • (M⁻¹ *ᵥ q)) = -jdResidual A θ q + α • q := by
      rw [mulVec_add, mulVec_neg, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
        jdResidual_def]
    rw [← mulVec_mulVec, hproj_s, ← mulVec_mulVec, hMs, mulVec_add, mulVec_smul,
      obliqueComplProj_mulVec_self hpq, smul_zero, add_zero, obliqueComplProj_mulVec,
      dotProduct_neg, hres, neg_zero, zero_div, zero_smul, sub_zero]

/-! ### 2. Biorthonormal and orthogonal two-sided dichotomies (Theorem 2.3) -/

/-- Two-sided biorthonormal right correction equation (Eq. (1.6)): unique solvability holds
iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0`. -/
theorem twoSidedBiorthRight_existsUnique_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! s : n → 𝕜, IsTwoSidedBiorthRightSol A θ q p s) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
  have hres := hPG.dotProduct_jdResidual_right
  constructor
  · rintro ⟨s, hs, _⟩ h0
    obtain ⟨α, hα, _⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hqp hres hdet).mp hs
    rw [h0, mul_zero] at hα
    exact zero_ne_one hα
  · intro hne
    refine ⟨-q + (star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q))⁻¹ • ((A - θ • 1)⁻¹ *ᵥ q), ?_, fun s hs ↦ ?_⟩
    · exact (isTwoSidedBiorthRightSol_iff_exists_param hqp hres hdet).mpr
        ⟨(star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q))⁻¹, inv_mul_cancel₀ hne, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hqp hres hdet).mp hs
      rw [eq_inv_of_mul_eq_one_left hα]

/-- Two-sided biorthonormal right correction equation (Eq. (1.6)): inconsistency holds iff
`star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0`. -/
theorem twoSidedBiorthRight_no_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ s : n → 𝕜, ¬ IsTwoSidedBiorthRightSol A θ q p s) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0 := by
  have hres := hPG.dotProduct_jdResidual_right
  constructor
  · intro hno
    by_contra hne
    obtain ⟨s, hs, _⟩ := (twoSidedBiorthRight_existsUnique_sol_iff hPG hqp hdet).mpr hne
    exact hno s hs
  · intro h0 s hs
    obtain ⟨α, hα, _⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hqp hres hdet).mp hs
    rw [h0, mul_zero] at hα
    exact zero_ne_one hα

/-- Explicit formula for any solution of the two-sided biorthonormal right correction equation
(Eq. (1.6)). -/
theorem twoSidedBiorthRight_unique_sol_eq {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p s : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) (hs : IsTwoSidedBiorthRightSol A θ q p s) :
    s = -q + (star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q))⁻¹ • ((A - θ • 1)⁻¹ *ᵥ q) := by
  obtain ⟨α, hα, rfl⟩ :=
    (isTwoSidedBiorthRightSol_iff_exists_param hqp hPG.dotProduct_jdResidual_right hdet).mp hs
  rw [eq_inv_of_mul_eq_one_left hα]

/-- Two-sided biorthonormal left correction equation (Eq. (1.7)): unique solvability holds
iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0`. -/
theorem twoSidedBiorthLeft_existsUnique_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! t : n → 𝕜, IsTwoSidedBiorthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
  have hpq : star p ⬝ᵥ q = 1 := by rw [star_dotProduct, hqp, star_one]
  have hdet' := isUnit_det_conjTranspose_sub_star_smul hdet
  have hres := hPG.dotProduct_jdResidual_left
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet q p
  constructor
  · rintro ⟨t, ht, _⟩ h0
    rw [isTwoSidedBiorthLeftSol_iff_right] at ht
    obtain ⟨α, hα, _⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hpq hres hdet').mp ht
    rw [hdual, h0, star_zero, mul_zero] at hα
    exact zero_ne_one hα
  · intro hne
    have hne' : star q ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
      rw [hdual]
      exact fun h0 ↦ hne (star_eq_zero.mp h0)
    refine ⟨-p + (star q ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p))⁻¹ • ((Aᴴ - star θ • 1)⁻¹ *ᵥ p),
      ?_, fun t ht ↦ ?_⟩
    · dsimp only
      rw [isTwoSidedBiorthLeftSol_iff_right]
      exact (isTwoSidedBiorthRightSol_iff_exists_param hpq hres hdet').mpr
        ⟨(star q ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p))⁻¹, inv_mul_cancel₀ hne', rfl⟩
    · dsimp only at ht
      rw [isTwoSidedBiorthLeftSol_iff_right] at ht
      obtain ⟨α, hα, rfl⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hpq hres hdet').mp ht
      rw [eq_inv_of_mul_eq_one_left hα]

/-- Two-sided biorthonormal left correction equation (Eq. (1.7)): inconsistency holds iff
`star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0`. -/
theorem twoSidedBiorthLeft_no_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ t : n → 𝕜, ¬ IsTwoSidedBiorthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0 := by
  have hpq : star p ⬝ᵥ q = 1 := by rw [star_dotProduct, hqp, star_one]
  have hdet' := isUnit_det_conjTranspose_sub_star_smul hdet
  have hres := hPG.dotProduct_jdResidual_left
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet q p
  constructor
  · intro hno
    by_contra hne
    obtain ⟨t, ht, _⟩ := (twoSidedBiorthLeft_existsUnique_sol_iff hPG hqp hdet).mpr hne
    exact hno t ht
  · intro h0 t ht
    rw [isTwoSidedBiorthLeftSol_iff_right] at ht
    obtain ⟨α, hα, _⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hpq hres hdet').mp ht
    rw [hdual, h0, star_zero, mul_zero] at hα
    exact zero_ne_one hα

/-- Explicit formula for any solution of the two-sided biorthonormal left correction equation
(Eq. (1.7)). -/
theorem twoSidedBiorthLeft_unique_sol_eq {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p t : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) (ht : IsTwoSidedBiorthLeftSol A θ q p t) :
    t = -p + (star q ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p))⁻¹ • ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  have hpq : star p ⬝ᵥ q = 1 := by rw [star_dotProduct, hqp, star_one]
  rw [isTwoSidedBiorthLeftSol_iff_right] at ht
  obtain ⟨α, hα, rfl⟩ := (isTwoSidedBiorthRightSol_iff_exists_param hpq
    hPG.dotProduct_jdResidual_left (isUnit_det_conjTranspose_sub_star_smul hdet)).mp ht
  rw [eq_inv_of_mul_eq_one_left hα]

/-- Two-sided orthogonal-basis right correction equation (Eq. (1.8)): over a star field
with `star q ⬝ᵥ q ≠ 0`, unique solvability holds iff `star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0`. -/
theorem twoSidedOrthRight_existsUnique_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqq : star q ⬝ᵥ q ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! s : n → 𝕜, IsTwoSidedOrthRightSol A θ q p s) ↔
      star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
  have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
  have hres := hPG.dotProduct_jdResidual_right
  constructor
  · rintro ⟨s, hs, _⟩ h0
    obtain ⟨α, hα, _⟩ := (isTwoSidedOrthRightSol_iff_exists_param hpq hres hdet).mp hs
    rw [h0, mul_zero] at hα
    exact hqq hα.symm
  · intro hne
    refine ⟨-q + ((star q ⬝ᵥ q) / (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q))) • ((A - θ • 1)⁻¹ *ᵥ q),
      ?_, fun s hs ↦ ?_⟩
    · exact (isTwoSidedOrthRightSol_iff_exists_param hpq hres hdet).mpr
        ⟨(star q ⬝ᵥ q) / (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)), div_mul_cancel₀ _ hne, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := (isTwoSidedOrthRightSol_iff_exists_param hpq hres hdet).mp hs
      rw [eq_div_of_mul_eq hne hα]

/-- Two-sided orthogonal-basis right correction equation (Eq. (1.8)): over a star field
with `star q ⬝ᵥ q ≠ 0`, inconsistency holds iff `star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0`. -/
theorem twoSidedOrthRight_no_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqq : star q ⬝ᵥ q ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ s : n → 𝕜, ¬ IsTwoSidedOrthRightSol A θ q p s) ↔
      star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0 := by
  have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
  have hres := hPG.dotProduct_jdResidual_right
  constructor
  · intro hno
    by_contra hne
    obtain ⟨s, hs, _⟩ := (twoSidedOrthRight_existsUnique_sol_iff hPG hqq hdet).mpr hne
    exact hno s hs
  · intro h0 s hs
    obtain ⟨α, hα, _⟩ := (isTwoSidedOrthRightSol_iff_exists_param hpq hres hdet).mp hs
    rw [h0, mul_zero] at hα
    exact hqq hα.symm

/-- Explicit formula for any solution of the two-sided orthogonal-basis right correction
equation (Eq. (1.8)). -/
theorem twoSidedOrthRight_unique_sol_eq {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p s : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqq : star q ⬝ᵥ q ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) (hs : IsTwoSidedOrthRightSol A θ q p s) :
    s = -q + ((star q ⬝ᵥ q) / (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q))) • ((A - θ • 1)⁻¹ *ᵥ q) := by
  have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
  obtain ⟨α, hα, rfl⟩ :=
    (isTwoSidedOrthRightSol_iff_exists_param hpq hPG.dotProduct_jdResidual_right hdet).mp hs
  have hne : star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hα
    exact hqq hα.symm
  rw [eq_div_of_mul_eq hne hα]

/-- Two-sided orthogonal-basis left correction equation (Eq. (1.9)): over a star field
with `star p ⬝ᵥ p ≠ 0`, unique solvability holds iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) ≠ 0`. -/
theorem twoSidedOrthLeft_existsUnique_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hpp : star p ⬝ᵥ p ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! t : n → 𝕜, IsTwoSidedOrthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
  have hqp : star q ⬝ᵥ p ≠ 0 := by
    intro h0
    apply (isPetrovGalerkinPair_iff.mp hPG).2.2.1
    rw [star_dotProduct, h0, star_zero]
  have hdet' := isUnit_det_conjTranspose_sub_star_smul hdet
  have hres := hPG.dotProduct_jdResidual_left
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet p p
  constructor
  · rintro ⟨t, ht, _⟩ h0
    rw [isTwoSidedOrthLeftSol_iff_right] at ht
    obtain ⟨α, hα, _⟩ := (isTwoSidedOrthRightSol_iff_exists_param hqp hres hdet').mp ht
    rw [hdual, h0, star_zero, mul_zero] at hα
    exact hpp hα.symm
  · intro hne
    have hne' : star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
      rw [hdual]
      exact fun h0 ↦ hne (star_eq_zero.mp h0)
    refine ⟨-p + ((star p ⬝ᵥ p) / (star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p))) •
        ((Aᴴ - star θ • 1)⁻¹ *ᵥ p), ?_, fun t ht ↦ ?_⟩
    · dsimp only
      rw [isTwoSidedOrthLeftSol_iff_right]
      exact (isTwoSidedOrthRightSol_iff_exists_param hqp hres hdet').mpr
        ⟨(star p ⬝ᵥ p) / (star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p)), div_mul_cancel₀ _ hne', rfl⟩
    · dsimp only at ht
      rw [isTwoSidedOrthLeftSol_iff_right] at ht
      obtain ⟨α, hα, rfl⟩ := (isTwoSidedOrthRightSol_iff_exists_param hqp hres hdet').mp ht
      rw [eq_div_of_mul_eq hne' hα]

/-- Two-sided orthogonal-basis left correction equation (Eq. (1.9)): over a star field
with `star p ⬝ᵥ p ≠ 0`, inconsistency holds iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) = 0`. -/
theorem twoSidedOrthLeft_no_sol_iff {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hpp : star p ⬝ᵥ p ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ t : n → 𝕜, ¬ IsTwoSidedOrthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) = 0 := by
  have hqp : star q ⬝ᵥ p ≠ 0 := by
    intro h0
    apply (isPetrovGalerkinPair_iff.mp hPG).2.2.1
    rw [star_dotProduct, h0, star_zero]
  have hdet' := isUnit_det_conjTranspose_sub_star_smul hdet
  have hres := hPG.dotProduct_jdResidual_left
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet p p
  constructor
  · intro hno
    by_contra hne
    obtain ⟨t, ht, _⟩ := (twoSidedOrthLeft_existsUnique_sol_iff hPG hpp hdet).mpr hne
    exact hno t ht
  · intro h0 t ht
    rw [isTwoSidedOrthLeftSol_iff_right] at ht
    obtain ⟨α, hα, _⟩ := (isTwoSidedOrthRightSol_iff_exists_param hqp hres hdet').mp ht
    rw [hdual, h0, star_zero, mul_zero] at hα
    exact hpp hα.symm

/-- Explicit formula for any solution of the two-sided orthogonal-basis left correction
equation (Eq. (1.9)). -/
theorem twoSidedOrthLeft_unique_sol_eq {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p t : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) (hpp : star p ⬝ᵥ p ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) (ht : IsTwoSidedOrthLeftSol A θ q p t) :
    t = -p + ((star p ⬝ᵥ p) / (star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p))) •
      ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  have hqp : star q ⬝ᵥ p ≠ 0 := by
    intro h0
    apply (isPetrovGalerkinPair_iff.mp hPG).2.2.1
    rw [star_dotProduct, h0, star_zero]
  rw [isTwoSidedOrthLeftSol_iff_right] at ht
  obtain ⟨α, hα, rfl⟩ := (isTwoSidedOrthRightSol_iff_exists_param hqp
    hPG.dotProduct_jdResidual_left (isUnit_det_conjTranspose_sub_star_smul hdet)).mp ht
  have hne' : star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hα
    exact hpp hα.symm
  rw [eq_div_of_mul_eq hne' hα]

end TwoSidedJD

/-! ### 3. `[RCLike 𝕜]` specialization and non-Hermitian witnesses -/

section TwoSidedJDRCLikeHelper
variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

private lemma star_dotProduct_self_ne_zero_of_ne_zero {v : n → 𝕜} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  intro h0
  have hre : (∑ i : n, RCLike.re (star (v i) * v i)) = 0 := by
    have h1 := congrArg RCLike.re h0
    simpa [dotProduct, map_sum] using h1
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ RCLike.re (star (v i) * v i) := by
    intro i _
    rw [RCLike.star_def, RCLike.conj_mul]
    simp
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
  apply hv
  ext i
  have hi := hall i (Finset.mem_univ i)
  rw [RCLike.star_def, RCLike.conj_mul] at hi
  have hnorm : ‖v i‖ ^ 2 = 0 := by simpa using hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end TwoSidedJDRCLikeHelper

section TwoSidedJDRCLike
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [RCLike 𝕜]

private lemma star_dotProduct_q_self_ne_zero {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) :
    star q ⬝ᵥ q ≠ 0 := by
  apply star_dotProduct_self_ne_zero_of_ne_zero
  intro h0
  have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
  simp [h0] at hpq

private lemma star_dotProduct_p_self_ne_zero {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p) :
    star p ⬝ᵥ p ≠ 0 := by
  apply star_dotProduct_self_ne_zero_of_ne_zero
  intro h0
  have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
  simp [h0] at hpq

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), the two-sided orthogonal-basis right correction equation
(Eq. (1.8)) has a unique solution iff `star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0`. -/
theorem twoSidedOrthRight_existsUnique_sol_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! s : n → 𝕜, IsTwoSidedOrthRightSol A θ q p s) ↔
      star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 :=
  twoSidedOrthRight_existsUnique_sol_iff hPG (star_dotProduct_q_self_ne_zero hPG) hdet

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), the two-sided orthogonal-basis right correction equation
(Eq. (1.8)) has no solution iff `star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0`. -/
theorem twoSidedOrthRight_no_sol_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ s : n → 𝕜, ¬ IsTwoSidedOrthRightSol A θ q p s) ↔
      star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) = 0 :=
  twoSidedOrthRight_no_sol_iff hPG (star_dotProduct_q_self_ne_zero hPG) hdet

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), the two-sided orthogonal-basis left correction equation
(Eq. (1.9)) has a unique solution iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) ≠ 0`. -/
theorem twoSidedOrthLeft_existsUnique_sol_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (∃! t : n → 𝕜, IsTwoSidedOrthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) ≠ 0 :=
  twoSidedOrthLeft_existsUnique_sol_iff hPG (star_dotProduct_p_self_ne_zero hPG) hdet

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), the two-sided orthogonal-basis left correction equation
(Eq. (1.9)) has no solution iff `star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) = 0`. -/
theorem twoSidedOrthLeft_no_sol_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (∀ t : n → 𝕜, ¬ IsTwoSidedOrthLeftSol A θ q p t) ↔
      star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) = 0 :=
  twoSidedOrthLeft_no_sol_iff hPG (star_dotProduct_p_self_ne_zero hPG) hdet

end TwoSidedJDRCLike

section TwoSidedWitnesses

/-- Concrete non-Hermitian complex witness (`q ≠ p`) where all four two-sided correction
equations (Eqs. (1.6)–(1.9)) admit unique solutions. -/
theorem exists_twoSided_unique_sol_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (Q P : Matrix (Fin 2) (Fin 1) ℂ)
      (θ : ℂ) (q p : Fin 2 → ℂ),
      Aᴴ ≠ A ∧ q ≠ p ∧ IsPetrovGalerkinPair A Q P θ q p ∧ star q ⬝ᵥ p = 1 ∧
        IsUnit (A - θ • 1).det ∧
        (∃! s, IsTwoSidedBiorthRightSol A θ q p s) ∧
        (∃! t, IsTwoSidedBiorthLeftSol A θ q p t) ∧
        (∃! s, IsTwoSidedOrthRightSol A θ q p s) ∧
        (∃! t, IsTwoSidedOrthLeftSol A θ q p t) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 2 else
      if i = 1 ∧ j = 0 then 1 else 2
  let q : Fin 2 → ℂ := ![1, 0]
  let p : Fin 2 → ℂ := ![1, 1]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) q
  let P : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) p
  have hA_nonHerm : Aᴴ ≠ A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, conjTranspose_apply] at h01
  have hqp_ne : q ≠ p := by
    intro h
    have h1 := congrFun h 1
    norm_num [q, p] at h1
  have hqp : star q ⬝ᵥ p = 1 := by simp [q, p, dotProduct, Fin.sum_univ_two]
  have hPG : IsPetrovGalerkinPair A Q P 0 q p := by
    rw [isPetrovGalerkinPair_iff]
    refine ⟨⟨fun _ ↦ 1, ?_⟩, ⟨fun _ ↦ 1, ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Q, q, mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [P, p, mulVec, dotProduct]
    · simp [p, q, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j
      norm_num [A, P, q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j
      norm_num [A, Q, q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : IsUnit (A - (0 : ℂ) • 1).det := by
    have hd : (A - (0 : ℂ) • 1).det = -4 := by
      rw [det_fin_two]
      norm_num [A]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAinv_q : (A - (0 : ℂ) • 1)⁻¹ *ᵥ q = ![-1 / 2, 1 / 4] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![-1 / 2, 1 / 4] : Fin 2 → ℂ) = q := by
      ext i; fin_cases i <;> norm_num [A, q, mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hAinv_p : (A - (0 : ℂ) • 1)⁻¹ *ᵥ p = ![0, 1 / 2] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![0, 1 / 2] : Fin 2 → ℂ) = p := by
      ext i; fin_cases i <;> norm_num [A, p, mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hpAq : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) ≠ 0 := by
    rw [hAinv_q]
    norm_num [p, dotProduct, Fin.sum_univ_two]
  have hqAq : star q ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) ≠ 0 := by
    rw [hAinv_q]
    norm_num [q, dotProduct, Fin.sum_univ_two]
  have hpAp : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ p) ≠ 0 := by
    rw [hAinv_p]
    norm_num [p, dotProduct, Fin.sum_univ_two]
  refine ⟨A, Q, P, 0, q, p, hA_nonHerm, hqp_ne, hPG, hqp, hdet,
    (twoSidedBiorthRight_existsUnique_sol_iff hPG hqp hdet).mpr hpAq,
    (twoSidedBiorthLeft_existsUnique_sol_iff hPG hqp hdet).mpr hpAq,
    (twoSidedOrthRight_existsUnique_sol_iff_rclike hPG hdet).mpr hqAq,
    (twoSidedOrthLeft_existsUnique_sol_iff_rclike hPG hdet).mpr hpAp⟩

/-- Concrete non-Hermitian complex witness (`q ≠ p`) where all four two-sided correction
equations (Eqs. (1.6)–(1.9)) are simultaneously inconsistent. -/
theorem exists_twoSided_no_sol_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (Q P : Matrix (Fin 3) (Fin 1) ℂ)
      (θ : ℂ) (q p : Fin 3 → ℂ),
      Aᴴ ≠ A ∧ q ≠ p ∧ IsPetrovGalerkinPair A Q P θ q p ∧ star q ⬝ᵥ p = 1 ∧
        IsUnit (A - θ • 1).det ∧
        (∀ s, ¬ IsTwoSidedBiorthRightSol A θ q p s) ∧
        (∀ t, ¬ IsTwoSidedBiorthLeftSol A θ q p t) ∧
        (∀ s, ¬ IsTwoSidedOrthRightSol A θ q p s) ∧
        (∀ t, ¬ IsTwoSidedOrthLeftSol A θ q p t) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 0 ∧ j = 2 then 1 else
      if i = 1 ∧ j = 1 then -1 else if i = 2 ∧ j = 0 then 1 else
      if i = 2 ∧ j = 1 then 1 else 0
  let q : Fin 3 → ℂ := ![1, 0, 0]
  let p : Fin 3 → ℂ := ![1, 1, 0]
  let Q : Matrix (Fin 3) (Fin 1) ℂ := replicateCol (Fin 1) q
  let P : Matrix (Fin 3) (Fin 1) ℂ := replicateCol (Fin 1) p
  have hA_nonHerm : Aᴴ ≠ A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, conjTranspose_apply] at h01
  have hqp_ne : q ≠ p := by
    intro h
    have h1 := congrFun h 1
    norm_num [q, p] at h1
  have hqp : star q ⬝ᵥ p = 1 := by simp [q, p, dotProduct, Fin.sum_univ_three]
  have hPG : IsPetrovGalerkinPair A Q P 0 q p := by
    rw [isPetrovGalerkinPair_iff]
    refine ⟨⟨fun _ ↦ 1, ?_⟩, ⟨fun _ ↦ 1, ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Q, q, mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [P, p, mulVec, dotProduct]
    · simp [p, q, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j
      norm_num [A, P, q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j
      norm_num [A, Q, q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : IsUnit (A - (0 : ℂ) • 1).det := by
    have hd : (A - (0 : ℂ) • 1).det = 1 := by
      rw [det_fin_three]
      norm_num [A]
    rw [hd]
    exact isUnit_one
  have hAinv_q : (A - (0 : ℂ) • 1)⁻¹ *ᵥ q = ![0, 0, 1] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = q := by
      ext i; fin_cases i <;> norm_num [A, q, mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hAinv_p : (A - (0 : ℂ) • 1)⁻¹ *ᵥ p = ![1, -1, 0] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![1, -1, 0] : Fin 3 → ℂ) = p := by
      ext i; fin_cases i <;> norm_num [A, p, mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hpAq : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) = 0 := by
    rw [hAinv_q]
    norm_num [p, dotProduct, Fin.sum_univ_three]
  have hqAq : star q ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) = 0 := by
    rw [hAinv_q]
    norm_num [q, dotProduct, Fin.sum_univ_three]
  have hpAp : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ p) = 0 := by
    rw [hAinv_p]
    norm_num [p, dotProduct, Fin.sum_univ_three]
  refine ⟨A, Q, P, 0, q, p, hA_nonHerm, hqp_ne, hPG, hqp, hdet,
    (twoSidedBiorthRight_no_sol_iff hPG hqp hdet).mpr hpAq,
    (twoSidedBiorthLeft_no_sol_iff hPG hqp hdet).mpr hpAq,
    (twoSidedOrthRight_no_sol_iff_rclike hPG hdet).mpr hqAq,
    (twoSidedOrthLeft_no_sol_iff_rclike hPG hdet).mpr hpAp⟩

end TwoSidedWitnesses

end Papers.arxiv_1510_01073
