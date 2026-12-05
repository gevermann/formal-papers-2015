module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_01073.Defs

/-!
# Unitary Complements, KKT / Schur Parameterization, and `Fin 2` Witnesses

Unitary complement predicates, KKT / Schur reduction of the alternative Jacobi–Davidson correction
equation (Eq. (2.3)), and concrete `Fin 2` non-vacuity and Section 1 witnesses for Wu and Pang
(`arXiv:1510.01073v2`):

1. **Unitary complements**: `IsUnitaryCompl` (`W.IsUnitaryCols`, `U.IsUnitaryCols`,
   `Wᴴ * U = 0`, `W * Wᴴ + U * Uᴴ = 1`), symmetry, complementary projector identity
   `orthComplProj W = U * Uᴴ`, and block unitarity equivalence via `fromCols`.
2. **KKT / Schur parameterization**: `isAltJDCorrectionSol_iff_exists_schur_param`,
   `isAltJDCorrectionSol_schur_param_unique`, and the constructive bijection
   `altJDCorrectionSolEquivSchur` reducing `IsAltJDCorrectionSol A W μ u v` to
   `(Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u`.
3. **Concrete `Fin 2` witnesses**: non-vacuity for `IsRitzPair`, `IsUnitaryCompl`,
   `IsJDCorrectionSol`, `IsAltJDCorrectionSol`, and `IsPrecondJDSol`, plus the Section 1 line-145
   Petrov–Galerkin Rayleigh quotient counterexample.

## Main declarations

- `Papers.arxiv_1510_01073.IsUnitaryCompl`,
  `Papers.arxiv_1510_01073.isUnitaryCompl_iff_fromCols`,
  `Papers.arxiv_1510_01073.isUnitaryCompl_of_fromCols_conjTranspose_mul`.
- `Papers.arxiv_1510_01073.isAltJDCorrectionSol_iff_exists_schur_param`,
  `Papers.arxiv_1510_01073.isAltJDCorrectionSol_schur_param_unique`,
  `Papers.arxiv_1510_01073.altJDCorrectionSolEquivSchur`.
- `Papers.arxiv_1510_01073.exists_isRitzPair_isUnitaryCompl_isJDCorrectionSol_fin_two`,
  `Papers.arxiv_1510_01073.exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 1 (lines 142–170) and Section 2 (Eq. (2.3),
  lines 257–314):
  - Unitary complement `[W, U_bot]` (`line 232`, `line 257`): `IsUnitaryCompl`.
  - Schur reduction Eq. (2.3) (`lines 295–313`): `altJDCorrectionSolEquivSchur`.
  - Two-sided Petrov–Galerkin Rayleigh quotient (`lines 142–145`):
    `exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two`.

## Formalization notes

- Section 1, line 145 of `main.tex` states
  $\theta = \frac{{\bf q}^{\rm H} A {\bf p}}{{\bf q}^{\rm H} {\bf p}}$ after imposing
  ${\bf r}_q \perp \mathcal{P}$ and ${\bf r}_p \perp \mathcal{Q}$. For non-Hermitian $A$,
  $\frac{{\bf q}^{\rm H} A {\bf p}}{{\bf q}^{\rm H} {\bf p}}$ can differ from $\theta$
  (`exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two`).
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Unitary complements -/

section UnitaryCompl
variable {n k m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] [DecidableEq m]

/-- Orthogonal unitary complement predicate for `[W, U]`: both `W` and `U` have unitary columns,
`Wᴴ * U = 0`, and `W * Wᴴ + U * Uᴴ = 1`. -/
def IsUnitaryCompl [Semiring 𝕜] [StarRing 𝕜]
    (W : Matrix n k 𝕜) (U : Matrix n m 𝕜) : Prop :=
  W.IsUnitaryCols ∧ U.IsUnitaryCols ∧ Wᴴ * U = 0 ∧ W * Wᴴ + U * Uᴴ = 1

/-- Definitional expansion of `IsUnitaryCompl`. -/
theorem isUnitaryCompl_def [Semiring 𝕜] [StarRing 𝕜]
    (W : Matrix n k 𝕜) (U : Matrix n m 𝕜) :
    IsUnitaryCompl W U ↔
      W.IsUnitaryCols ∧ U.IsUnitaryCols ∧ Wᴴ * U = 0 ∧ W * Wᴴ + U * Uᴴ = 1 := by rfl

@[simp, grind =] theorem isUnitaryCompl_iff [Semiring 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} {U : Matrix n m 𝕜} :
    IsUnitaryCompl W U ↔
      W.IsUnitaryCols ∧ U.IsUnitaryCols ∧ Wᴴ * U = 0 ∧ W * Wᴴ + U * Uᴴ = 1 := by rfl

/-- From `IsUnitaryCompl W U`, the right complement satisfies `Uᴴ * W = 0`. -/
theorem IsUnitaryCompl.conjTranspose_right_mul_left [Semiring 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} {U : Matrix n m 𝕜} (h : IsUnitaryCompl W U) :
    Uᴴ * W = 0 := by
  simpa [conjTranspose_mul] using congrArg conjTranspose h.2.2.1

/-- Symmetry of `IsUnitaryCompl`. -/
theorem isUnitaryCompl_comm [Semiring 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} {U : Matrix n m 𝕜} :
    IsUnitaryCompl W U ↔ IsUnitaryCompl U W := by
  refine ⟨fun h ↦ ⟨h.2.1, h.1, h.conjTranspose_right_mul_left, ?_⟩,
    fun h ↦ ⟨h.2.1, h.1, h.conjTranspose_right_mul_left, ?_⟩⟩ <;>
  · rw [add_comm]; exact h.2.2.2

/-- When `IsUnitaryCompl W U`, the complementary orthogonal projector equals `U * Uᴴ`. -/
theorem IsUnitaryCompl.orthComplProj_eq [Ring 𝕜] [StarRing 𝕜]
    {W : Matrix n k 𝕜} {U : Matrix n m 𝕜} (h : IsUnitaryCompl W U) :
    orthComplProj W = U * Uᴴ := by
  rw [orthComplProj_def, ← h.2.2.2, add_sub_cancel_left]

/-- Equivalence between `IsUnitaryCompl W U` and two-sided unitarity of the block matrix
`fromCols W U`. -/
theorem isUnitaryCompl_iff_fromCols [Semiring 𝕜] [StarRing 𝕜]
    (W : Matrix n k 𝕜) (U : Matrix n m 𝕜) :
    IsUnitaryCompl W U ↔
      (fromCols W U)ᴴ * fromCols W U = 1 ∧ fromCols W U * (fromCols W U)ᴴ = 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    fromCols_mul_fromRows, ← fromBlocks_one, fromBlocks_inj, isUnitaryCompl_iff,
    isUnitaryCols_iff, isUnitaryCols_iff]
  refine ⟨fun ⟨hW, hU, hWU, hsum⟩ ↦ ⟨⟨hW, hWU, ?_, hU⟩, hsum⟩,
    fun ⟨⟨hW, hWU, _, hU⟩, hsum⟩ ↦ ⟨hW, hU, hWU, hsum⟩⟩
  simpa [conjTranspose_mul] using congrArg conjTranspose hWU

/-- Over a commutative star ring, if `e : n ≃ k ⊕ m`, one-sided unitarity
`(fromCols W U)ᴴ * fromCols W U = 1` already implies `IsUnitaryCompl W U`. -/
theorem isUnitaryCompl_of_fromCols_conjTranspose_mul [CommRing 𝕜] [StarRing 𝕜]
    (e : n ≃ k ⊕ m) {W : Matrix n k 𝕜} {U : Matrix n m 𝕜}
    (h : (fromCols W U)ᴴ * fromCols W U = 1) :
    IsUnitaryCompl W U := by
  refine (isUnitaryCompl_iff_fromCols W U).mpr ⟨h, ?_⟩
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose] at h ⊢
  exact (fromCols_mul_fromRows_eq_one_comm e W U Wᴴ Uᴴ).mpr h

end UnitaryCompl

/-! ### 2. KKT / Schur parameterization -/

section SchurParameterization
variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [CommRing 𝕜] [StarRing 𝕜]

/-- **KKT / Schur parameterization of `IsAltJDCorrectionSol`**: when `W.IsUnitaryCols`,
`Wᴴ *ᵥ jdResidual A μ u = 0`, and `IsUnit (A - μ • 1).det`, solutions `v` correspond exactly to
Schur parameters `g : m → 𝕜` satisfying `(Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u` via
`v = -u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ g)`. -/
theorem isAltJDCorrectionSol_iff_exists_schur_param
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u v : n → 𝕜}
    (hW : W.IsUnitaryCols) (hres : Wᴴ *ᵥ jdResidual A μ u = 0)
    (hdet : IsUnit (A - μ • 1).det) :
    IsAltJDCorrectionSol A W μ u v ↔
      ∃ g : m → 𝕜, (Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u ∧
        v = -u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ g) := by
  set M : Matrix n n 𝕜 := A - μ • 1
  constructor
  · rintro ⟨hv_orth, hv_eq⟩
    have hproj_v : orthComplProj W *ᵥ v = v :=
      (isUnitaryCols_orthComplProj_mulVec_eq_self_iff hW v).mpr hv_orth
    change (orthComplProj W * M * orthComplProj W) *ᵥ v = -(M *ᵥ u) at hv_eq
    rw [← mulVec_mulVec, hproj_v, ← mulVec_mulVec, orthComplProj_mulVec,
      sub_eq_iff_eq_add] at hv_eq
    have hv_sol : v = -u + M⁻¹ *ᵥ (W *ᵥ (Wᴴ *ᵥ (M *ᵥ v))) := by
      calc v = M⁻¹ *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
        _ = M⁻¹ *ᵥ (-(M *ᵥ u) + W *ᵥ (Wᴴ *ᵥ (M *ᵥ v))) := by nth_rw 1 [hv_eq]
        _ = -(M⁻¹ *ᵥ (M *ᵥ u)) + M⁻¹ *ᵥ (W *ᵥ (Wᴴ *ᵥ (M *ᵥ v))) := by
            rw [mulVec_add, mulVec_neg]
        _ = -u + M⁻¹ *ᵥ (W *ᵥ (Wᴴ *ᵥ (M *ᵥ v))) := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    refine ⟨Wᴴ *ᵥ (M *ᵥ v), ?_, hv_sol⟩
    have hW_v : Wᴴ *ᵥ v = -(Wᴴ *ᵥ u) + (Wᴴ * M⁻¹ * W) *ᵥ (Wᴴ *ᵥ (M *ᵥ v)) := by
      nth_rw 1 [hv_sol]
      rw [mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    rw [hv_orth] at hW_v
    exact (neg_add_eq_zero.mp hW_v.symm).symm
  · rintro ⟨g, hg, rfl⟩
    have hv_orth : Wᴴ *ᵥ (-u + M⁻¹ *ᵥ (W *ᵥ g)) = 0 := by
      rw [mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, hg, neg_add_cancel]
    refine ⟨hv_orth, ?_⟩
    have hproj_v : orthComplProj W *ᵥ (-u + M⁻¹ *ᵥ (W *ᵥ g)) = -u + M⁻¹ *ᵥ (W *ᵥ g) :=
      (isUnitaryCols_orthComplProj_mulVec_eq_self_iff hW _).mpr hv_orth
    have hMv : M *ᵥ (-u + M⁻¹ *ᵥ (W *ᵥ g)) = -jdResidual A μ u + W *ᵥ g := by
      rw [mulVec_add, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, jdResidual_def]
    change (orthComplProj W * M * orthComplProj W) *ᵥ (-u + M⁻¹ *ᵥ (W *ᵥ g)) = -jdResidual A μ u
    rw [← mulVec_mulVec, hproj_v, ← mulVec_mulVec, hMv, mulVec_add, orthComplProj_mulVec,
      mulVec_neg, hres, neg_zero, mulVec_zero, sub_zero, mulVec_mulVec,
      isUnitaryCols_orthComplProj_mul hW, zero_mulVec, add_zero]

/-- Uniqueness of the Schur parameter `g` representing a solution `v` to
`IsAltJDCorrectionSol`: necessarily `g = Wᴴ *ᵥ ((A - μ • 1) *ᵥ v)`. -/
theorem isAltJDCorrectionSol_schur_param_unique
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u v : n → 𝕜} {g : m → 𝕜}
    (hW : W.IsUnitaryCols) (hres : Wᴴ *ᵥ jdResidual A μ u = 0)
    (hdet : IsUnit (A - μ • 1).det) (hv : v = -u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ g)) :
    g = Wᴴ *ᵥ ((A - μ • 1) *ᵥ v) := by
  have hMv : (A - μ • 1) *ᵥ v = -jdResidual A μ u + W *ᵥ g := by
    rw [hv, mulVec_add, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
      jdResidual_def]
  rw [hMv, mulVec_add, mulVec_neg, hres, neg_zero, zero_add, mulVec_mulVec,
    isUnitaryCols_iff.mp hW, one_mulVec]

/-- Constructive equivalence between solutions `v` of `IsAltJDCorrectionSol A W μ u v` and
solutions `g` of the reduced Schur system `(Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u`. -/
noncomputable def altJDCorrectionSolEquivSchur
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hW : W.IsUnitaryCols) (hres : Wᴴ *ᵥ jdResidual A μ u = 0)
    (hdet : IsUnit (A - μ • 1).det) :
    {v : n → 𝕜 // IsAltJDCorrectionSol A W μ u v} ≃
      {g : m → 𝕜 // (Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u} where
  toFun v := ⟨Wᴴ *ᵥ ((A - μ • 1) *ᵥ v.1), by
    obtain ⟨g, hg, hvg⟩ := (isAltJDCorrectionSol_iff_exists_schur_param hW hres hdet).mp v.2
    rwa [← isAltJDCorrectionSol_schur_param_unique hW hres hdet hvg]⟩
  invFun g := ⟨-u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ g.1),
    (isAltJDCorrectionSol_iff_exists_schur_param hW hres hdet).mpr ⟨g.1, g.2, rfl⟩⟩
  left_inv v := by
    ext1
    dsimp only
    obtain ⟨g, _, hvg⟩ := (isAltJDCorrectionSol_iff_exists_schur_param hW hres hdet).mp v.2
    rw [← isAltJDCorrectionSol_schur_param_unique hW hres hdet hvg]
    exact hvg.symm
  right_inv g := by
    ext1
    dsimp only
    exact (isAltJDCorrectionSol_schur_param_unique hW hres hdet rfl).symm

@[simp, grind =] theorem altJDCorrectionSolEquivSchur_apply
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hW : W.IsUnitaryCols) (hres : Wᴴ *ᵥ jdResidual A μ u = 0)
    (hdet : IsUnit (A - μ • 1).det)
    (v : {v : n → 𝕜 // IsAltJDCorrectionSol A W μ u v}) :
    (altJDCorrectionSolEquivSchur hW hres hdet v).1 = Wᴴ *ᵥ ((A - μ • 1) *ᵥ v.1) := rfl

@[simp, grind =] theorem altJDCorrectionSolEquivSchur_symm_apply
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hW : W.IsUnitaryCols) (hres : Wᴴ *ᵥ jdResidual A μ u = 0)
    (hdet : IsUnit (A - μ • 1).det)
    (g : {g : m → 𝕜 // (Wᴴ * (A - μ • 1)⁻¹ * W) *ᵥ g = Wᴴ *ᵥ u}) :
    ((altJDCorrectionSolEquivSchur hW hres hdet).symm g).1 =
      -u + (A - μ • 1)⁻¹ *ᵥ (W *ᵥ g.1) := rfl

end SchurParameterization

/-! ### 3. Concrete `Fin 2` non-vacuity and formalization-note witnesses -/

section FinTwoWitnesses

/-- Concrete `Fin 2` non-vacuity witness for `IsRitzPair`, `IsUnitaryCompl`, `IsJDCorrectionSol`,
`IsAltJDCorrectionSol`, and `IsPrecondJDSol`. -/
theorem exists_isRitzPair_isUnitaryCompl_isJDCorrectionSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (V U : Matrix (Fin 2) (Fin 1) ℚ) (u v : Fin 2 → ℚ),
      IsRitzPair A V 0 u ∧ IsUnitaryCompl V U ∧ IsJDCorrectionSol A 0 u v ∧
        IsAltJDCorrectionSol A V 0 u v ∧ IsPrecondJDSol A u (-(A *ᵥ u)) v ∧ v ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let V : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) ![1, 0]
  let U : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) ![0, 1]
  let u : Fin 2 → ℚ := ![1, 0]
  let v : Fin 2 → ℚ := ![0, -1]
  have hJD : IsJDCorrectionSol A 0 u v := by
    rw [isJDCorrectionSol_iff]
    refine ⟨by simp [u, v, dotProduct, Fin.sum_univ_two], ?_⟩
    ext i; fin_cases i <;>
      simp [A, u, v, rankOneOrthComplProj_def, jdResidual_def, Matrix.mul_apply, mulVec,
        dotProduct, vecHead]
  refine ⟨A, V, U, u, v, ?_, ?_, hJD, ?_, ?_, ?_⟩
  · rw [isRitzPair_iff]
    refine ⟨?_, ⟨fun _ ↦ 1, ?_⟩, ?_, ?_⟩
    · rw [isUnitaryCols_replicateCol_fin_one_iff]
      simp [dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [V, u, mulVec, dotProduct]
    · simp [u, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j; simp [A, V, u, jdResidual_def, mulVec, dotProduct]
  · rw [isUnitaryCompl_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isUnitaryCols_replicateCol_fin_one_iff]; simp [dotProduct, Fin.sum_univ_two]
    · rw [isUnitaryCols_replicateCol_fin_one_iff]; simp [dotProduct, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j; simp [V, U, Matrix.mul_apply, Function.swap]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [V, U, Matrix.mul_apply, Function.swap]
  · exact (isAltJDCorrectionSol_replicateCol_iff A 0 u v).mpr hJD
  · rw [isPrecondJDSol_iff]
    refine ⟨by simp [u, v, dotProduct, Fin.sum_univ_two], ?_⟩
    ext i; fin_cases i <;>
      simp [A, u, v, rankOneOrthComplProj_def, Matrix.mul_apply, mulVec, dotProduct, vecHead]
  · intro h
    have h1 := congrFun h 1
    simp [v] at h1

/-- Concrete `Fin 2` non-vacuity and Section 1 line-145 formalization-note witness for
`IsPetrovGalerkinPair` and the two-sided correction equations: for a non-Hermitian matrix `A`,
`IsPetrovGalerkinPair A Q P 0 q p` holds (`p ≠ q`), `IsTwoSidedObliqueRightSol`,
`IsTwoSidedBiorthRightSol`, and `IsTwoSidedOrthRightSol` admit nonzero solutions, and the swapped
quotient `(star q ⬝ᵥ (A *ᵥ p)) / (star q ⬝ᵥ p) = 1 ≠ 0`. -/
theorem exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (Q P : Matrix (Fin 2) (Fin 1) ℚ)
      (θ : ℚ) (q p s s' : Fin 2 → ℚ),
      IsPetrovGalerkinPair A Q P θ q p ∧
        IsTwoSidedObliqueRightSol A θ q p s ∧ IsTwoSidedBiorthRightSol A θ q p s ∧
        IsTwoSidedOrthRightSol A θ q p s' ∧ s ≠ 0 ∧ s' ≠ 0 ∧
        (star q ⬝ᵥ (A *ᵥ p)) / (star q ⬝ᵥ p) ≠ θ := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 2 else
      if i = 1 ∧ j = 0 then 1 else 2
  let q : Fin 2 → ℚ := ![1, 0]
  let p : Fin 2 → ℚ := ![1, 1]
  let Q : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) q
  let P : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) p
  let s : Fin 2 → ℚ := ![1, -1]
  let s' : Fin 2 → ℚ := ![0, -1 / 2]
  have hqp : star q ⬝ᵥ p = 1 := by simp [q, p, dotProduct, Fin.sum_univ_two]
  have hBiorth : IsTwoSidedBiorthRightSol A 0 q p s := by
    rw [isTwoSidedBiorthRightSol_iff]
    refine ⟨by simp [p, s, dotProduct, Fin.sum_univ_two], ?_⟩
    ext i; fin_cases i <;>
      norm_num [A, q, p, s, jdResidual_def, Matrix.mul_apply, mulVec, dotProduct, vecHead, vecTail]
  refine ⟨A, Q, P, 0, q, p, s, s', ?_,
    (isTwoSidedObliqueRightSol_iff_isTwoSidedBiorthRightSol A 0 hqp s).mpr hBiorth,
    hBiorth, ?_, ?_, ?_, ?_⟩
  · rw [isPetrovGalerkinPair_iff]
    refine ⟨⟨fun _ ↦ 1, ?_⟩, ⟨fun _ ↦ 1, ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Q, q, mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [P, p, mulVec, dotProduct]
    · simp [p, q, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j
      norm_num [A, P, q, p, jdResidual_def, mulVec, dotProduct, vecHead, vecTail]
    · ext j; fin_cases j
      norm_num [A, Q, q, p, jdResidual_def, mulVec, dotProduct, vecHead, vecTail]
  · rw [isTwoSidedOrthRightSol_iff]
    refine ⟨by simp [q, s', dotProduct, Fin.sum_univ_two], ?_⟩
    ext i; fin_cases i <;>
      norm_num [A, q, p, s', obliqueComplProj_of_dotProduct_symm_eq_one hqp,
        rankOneOrthComplProj_def, jdResidual_def, Matrix.mul_apply, mulVec, dotProduct,
        vecHead, vecTail]
  · intro h
    have h0 := congrFun h 0
    simp [s] at h0
  · intro h
    have h1 := congrFun h 1
    simp [s'] at h1
  · norm_num [A, q, p, mulVec, dotProduct, vecHead, vecTail]

end FinTwoWitnesses

end Papers.arxiv_1510_01073
