module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_01073.Stagnation
public import Papers.arxiv_1510_01073.TwoSidedExistence

/-!
# Stagnation of Alternative and Two-Sided Jacobi–Davidson Methods

Formalization of Theorem 3.4 (Eqs. (3.9)–(3.11)), Remark 3.1, and Theorem 3.5 (Eqs. (3.12)–(3.15))
in Section 3 ("On stagnation of the Jacobi-Davidson methods") of Wu and Pang (`arXiv:1510.01073v2`,
lines 750–813):

1. **Alternative correction equation stagnation (Theorem 3.4 and Remark 3.1)**:
   stagnation criterion `altJD_notMem_range_iff`, specialization to `W = replicateCol (Fin 1) u`,
   unconditional stagnation avoidance `v ≠ 0 ∧ (V * Vᴴ) *ᵥ v = 0 ∧ v ∉ span{V}` for `W = V`
   (Eq. (1.3)), and strict intermediate subspace stagnation witness
   `exists_altJD_strict_subspace_stagnates`.
2. **Two-sided Jacobi–Davidson stagnation (Theorem 3.5, `lines 793–813`)**: stagnation
   characterizations for the biorthonormal (Eqs. (1.6), (1.7)) and orthogonal (Eqs. (1.8), (1.9))
   two-sided correction equations, exact Petrov–Galerkin non-stagnation
   (`petrovGalerkin_inv_mulVec_notMem_range_right`,
   `petrovGalerkin_inv_mulVec_notMem_range_left`), and rank-2 non-Hermitian witnesses on `Fin 3`.

## Main declarations

- `Papers.arxiv_1510_01073.altJD_notMem_range_iff`,
  `Papers.arxiv_1510_01073.altJD_notMem_range_iff_replicateCol`,
  `Papers.arxiv_1510_01073.altJD_full_notMem_range`,
  `Papers.arxiv_1510_01073.altJD_full_proj_eq_zero`,
  `Papers.arxiv_1510_01073.exists_altJD_strict_subspace_stagnates`.
- `Papers.arxiv_1510_01073.twoSidedBiorthRight_notMem_range_iff`,
  `Papers.arxiv_1510_01073.twoSidedBiorthLeft_notMem_range_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_notMem_range_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_notMem_range_iff`,
  `Papers.arxiv_1510_01073.twoSidedOrthRight_notMem_range_iff_rclike`,
  `Papers.arxiv_1510_01073.twoSidedOrthLeft_notMem_range_iff_rclike`,
  `Papers.arxiv_1510_01073.petrovGalerkin_inv_mulVec_notMem_range_right`,
  `Papers.arxiv_1510_01073.petrovGalerkin_inv_mulVec_notMem_range_left`,
  `Papers.arxiv_1510_01073.exists_twoSidedBiorth_unique_nonstagnating_fin_three`,
  `Papers.arxiv_1510_01073.exists_twoSidedOrth_unique_nonstagnating_fin_three`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 3 (lines 750–813):
  - Theorem 3.4 (Eqs. (3.9)–(3.11), lines 751–784) and Remark 3.1 (`lines 786–790`):
    `altJD_notMem_range_iff`, `altJD_notMem_range_iff_replicateCol`,
    `altJD_full_notMem_range`, `altJD_full_proj_eq_zero`,
    `exists_altJD_strict_subspace_stagnates`.
  - Theorem 3.5 (Eqs. (3.12)–(3.15), `lines 793–813`): `twoSidedBiorthRight_notMem_range_iff`,
    `twoSidedBiorthLeft_notMem_range_iff`, `twoSidedOrthRight_notMem_range_iff`,
    `twoSidedOrthLeft_notMem_range_iff`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Alternative correction equation stagnation (Theorem 3.4 and Remark 3.1) -/

section AlternativeStagnation
variable {n k m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] [DecidableEq m] [Field 𝕜] [StarRing 𝕜]

/-- **Theorem 3.4 (Eq. (3.9))**: if `IsAltJDCorrectionSol A W μ u v` has a unique solution,
then `v ∉ LinearMap.range V.mulVecLin` iff
`W *ᵥ ((Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u)) ∉ LinearMap.range ((A - μ • 1) * V).mulVecLin`. -/
theorem altJD_notMem_range_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {W : Matrix n m 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hW : W.IsUnitaryCols)
    (hWV : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hdet : IsUnit (A - μ • 1).det)
    (huniq : ∃! w : n → 𝕜, IsAltJDCorrectionSol A W μ u w)
    (hv : IsAltJDCorrectionSol A W μ u v) :
    v ∉ LinearMap.range V.mulVecLin ↔
      (W *ᵥ ((Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u))) ∉
        LinearMap.range ((A - μ • 1) * V).mulVecLin := by
  have hS : IsUnit (Wᴴ * (A - μ • 1)⁻¹ * W).det :=
    (altJD_existsUnique_sol_iff hRitz hW hWV hdet).mp huniq
  have hv_eq := altJD_unique_sol_eq hRitz hW hWV hdet hS hv
  set z : n → 𝕜 := W *ᵥ ((Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u))
  have huV : u ∈ LinearMap.range V.mulVecLin := (isRitzPair_iff.mp hRitz).2.1
  refine not_congr ?_
  rw [hv_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ huV]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [mulVecLin_apply] at hy ⊢
    calc ((A - μ • 1) * V) *ᵥ y = (A - μ • 1) *ᵥ (V *ᵥ y) := by rw [mulVec_mulVec]
      _ = (A - μ • 1) *ᵥ ((A - μ • 1)⁻¹ *ᵥ z) := by rw [hy]
      _ = z := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [mulVecLin_apply] at hy ⊢
    calc V *ᵥ y = (A - μ • 1)⁻¹ *ᵥ ((A - μ • 1) *ᵥ (V *ᵥ y)) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = (A - μ • 1)⁻¹ *ᵥ z := by rw [mulVec_mulVec y (A - μ • 1) V, hy]

omit [DecidableEq k] in
/-- **Remark 3.1 (part 1)**: specializing `W = replicateCol (Fin 1) u` in Theorem 3.4 recovers
Theorem 3.2's criterion `u ∉ LinearMap.range ((A - μ • 1) * V).mulVecLin`. -/
theorem altJD_notMem_range_iff_replicateCol {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) (hne : star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) ≠ 0) :
    let W := replicateCol (Fin 1) u
    (W *ᵥ ((Wᴴ * (A - μ • 1)⁻¹ * W)⁻¹ *ᵥ (Wᴴ *ᵥ u))) ∉
        LinearMap.range ((A - μ • 1) * V).mulVecLin ↔
      u ∉ LinearMap.range ((A - μ • 1) * V).mulVecLin := by
  dsimp only
  let W := replicateCol (Fin 1) u
  let S : Matrix (Fin 1) (Fin 1) 𝕜 := Wᴴ * (A - μ • 1)⁻¹ * W
  have hS00 : S 0 0 = star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u) := by
    dsimp only [S, W]
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, mulVec, dotProduct, replicateCol_apply]
  have hS_unit : IsUnit S.det := by
    rw [det_unique, show (default : Fin 1) = 0 from rfl, hS00]
    exact isUnit_iff_ne_zero.mpr hne
  have hSinv00 : S⁻¹ 0 0 = (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ := by
    have hmul := congrFun (congrFun (mul_nonsing_inv S hS_unit) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hS00] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hWu : (Wᴴ *ᵥ u) 0 = 1 := by
    simpa [W, mulVec, dotProduct, conjTranspose_apply, replicateCol_apply] using hu
  have hWg : W *ᵥ (S⁻¹ *ᵥ (Wᴴ *ᵥ u)) = (star u ⬝ᵥ ((A - μ • 1)⁻¹ *ᵥ u))⁻¹ • u := by
    ext i
    dsimp only [W]
    rw [mulVec, dotProduct, Fin.sum_univ_one, mulVec, dotProduct, Fin.sum_univ_one,
      hSinv00, hWu, mul_one, replicateCol_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  change (W *ᵥ (S⁻¹ *ᵥ (Wᴴ *ᵥ u))) ∉ LinearMap.range ((A - μ • 1) * V).mulVecLin ↔ _
  rw [hWg]
  exact not_congr (Submodule.smul_mem_iff _ (inv_ne_zero hne))

/-- **Remark 3.1 (part 2)**: for the full-subspace alternative correction equation `W = V`
(Eq. (1.3)), every solution `v` (assuming `IsRitzPair A V μ u` and `IsUnit (A - μ • 1).det`)
satisfies `v ≠ 0`, `(V * Vᴴ) *ᵥ v = 0`, and `v ∉ LinearMap.range V.mulVecLin`, circumventing
stagnation unconditionally whenever consistent. -/
theorem altJD_full_notMem_range {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u v : n → 𝕜} (hRitz : IsRitzPair A V μ u) (hdet : IsUnit (A - μ • 1).det)
    (hv : IsAltJDCorrectionSol A V μ u v) :
    v ≠ 0 ∧ (V * Vᴴ) *ᵥ v = 0 ∧ v ∉ LinearMap.range V.mulVecLin := by
  have hV_orth : Vᴴ *ᵥ v = 0 := (isAltJDCorrectionSol_iff.mp hv).1
  have hproj : (V * Vᴴ) *ᵥ v = 0 := by
    rw [← mulVec_mulVec v V Vᴴ, hV_orth, mulVec_zero]
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have heq := (isAltJDCorrectionSol_iff.mp hv).2
    rw [mulVec_zero, eq_comm, neg_eq_zero] at heq
    exact (jdResidual_notMem_range_of_isRitzPair hRitz hdet).1 heq
  have hv_notMem : v ∉ LinearMap.range V.mulVecLin := by
    intro hmem
    have hfix := (isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff
      (isRitzPair_iff.mp hRitz).1 v).mpr hmem
    rw [hproj] at hfix
    exact hv_ne hfix.symm
  exact ⟨hv_ne, hproj, hv_notMem⟩

/-- Explicit Remark 3.1 cancellation `-u + (V * Vᴴ) *ᵥ f = 0` when `W = V` has a unique
solution. -/
theorem altJD_full_proj_eq_zero {A : Matrix n n 𝕜} {V : Matrix n k 𝕜}
    {μ : 𝕜} {u : n → 𝕜} (hRitz : IsRitzPair A V μ u)
    (hS : IsUnit (Vᴴ * (A - μ • 1)⁻¹ * V).det) :
    let f := (A - μ • 1)⁻¹ *ᵥ (V *ᵥ ((Vᴴ * (A - μ • 1)⁻¹ * V)⁻¹ *ᵥ (Vᴴ *ᵥ u)));
    -u + (V * Vᴴ) *ᵥ f = 0 := by
  dsimp only
  set S := Vᴴ * (A - μ • 1)⁻¹ * V
  set f := (A - μ • 1)⁻¹ *ᵥ (V *ᵥ (S⁻¹ *ᵥ (Vᴴ *ᵥ u)))
  have hVf : Vᴴ *ᵥ f = Vᴴ *ᵥ u := by
    dsimp only [f]
    rw [mulVec_mulVec, mulVec_mulVec,
      show Vᴴ * (A - μ • 1)⁻¹ * V = S from rfl, mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  rw [← mulVec_mulVec f V Vᴴ, hVf, hRitz.mulVec_conjTranspose_mulVec, neg_add_cancel]

/-- Concrete witness for Remark 3.1 showing that for a strict intermediate subspace `W`
(`LinearMap.range W.mulVecLin < LinearMap.range V.mulVecLin`, `u ∈ LinearMap.range W.mulVecLin`),
`IsAltJDCorrectionSol A W μ u v` can admit a unique solution `v` that stagnates
(`v ∈ LinearMap.range V.mulVecLin`). -/
theorem exists_altJD_strict_subspace_stagnates :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (V : Matrix (Fin 4) (Fin 2) ℂ)
      (W : Matrix (Fin 4) (Fin 1) ℂ) (μ : ℂ) (u v : Fin 4 → ℂ),
      IsRitzPair A V μ u ∧ W.IsUnitaryCols ∧ u ∈ LinearMap.range W.mulVecLin ∧
        LinearMap.range W.mulVecLin < LinearMap.range V.mulVecLin ∧
        IsUnit (A - μ • 1).det ∧ IsAltJDCorrectionSol A W μ u v ∧
        (∃! w, IsAltJDCorrectionSol A W μ u w) ∧ v ∈ LinearMap.range V.mulVecLin := by
  let W := replicateCol (Fin 1) example2U
  have hW : W.IsUnitaryCols :=
    (isUnitaryCols_replicateCol_fin_one_iff example2U).mpr
      (isRitzPair_iff.mp example2_isRitzPair).2.2.1
  have huW : example2U ∈ LinearMap.range W.mulVecLin := by
    rw [range_mulVecLin_replicateCol_fin_one]
    exact Submodule.mem_span_singleton_self example2U
  have hWV : LinearMap.range W.mulVecLin < LinearMap.range example2V.mulVecLin := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [range_mulVecLin_replicateCol_fin_one, Submodule.span_singleton_le_iff_mem]
      exact (isRitzPair_iff.mp example2_isRitzPair).2.1
    · intro heq
      have he1 : (![0, 1, 0, 0] : Fin 4 → ℂ) ∈ LinearMap.range example2V.mulVecLin := by
        refine ⟨![0, 1], ?_⟩
        ext i; fin_cases i <;> simp [example2V_def, mulVec, dotProduct, Fin.sum_univ_two]
      rw [← heq, range_mulVecLin_replicateCol_fin_one, Submodule.mem_span_singleton] at he1
      obtain ⟨c, hc⟩ := he1
      have h1 := congrFun hc 1
      simp [example2U_def] at h1
  refine ⟨example2A, example2V, W, 1, example2U, ![0, -3, 0, 0], example2_isRitzPair, hW, huW,
    hWV, example2_isUnit_det, (isAltJDCorrectionSol_replicateCol_iff _ _ _ _).mpr
      example2_unique_sol.1, ?_, example2_stagnates⟩
  obtain ⟨v₀, hv₀, huniq⟩ := example2_unique_sol.2
  exact ⟨v₀, (isAltJDCorrectionSol_replicateCol_iff _ _ _ _).mpr hv₀, fun w hw ↦
    huniq w ((isAltJDCorrectionSol_replicateCol_iff _ _ _ _).mp hw)⟩

end AlternativeStagnation

/-! ### 2. Two-sided Jacobi–Davidson stagnation (Theorem 3.5, lines 793–813) -/

section TwoSidedStagnation
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Field 𝕜] [StarRing 𝕜]

/-- **Theorem 3.5(i) (right equation Eq. (1.6))**: for a biorthogonal pair `(Q, P)`,
Petrov–Galerkin pair `(θ, q, p)` with `star q ⬝ᵥ p = 1`, `IsUnit (A - θ • 1).det`, and solution
`s` of `IsTwoSidedBiorthRightSol A θ q p s`, expansion succeeds iff
`(A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Pᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q)`. -/
theorem twoSidedBiorthRight_notMem_range_iff [DecidableEq k] {A : Matrix n n 𝕜}
    {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p s : n → 𝕜} (hQP : IsBiorthogonalPair Q P)
    (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) (hs : IsTwoSidedBiorthRightSol A θ q p s) :
    s ∉ LinearMap.range Q.mulVecLin ↔
      (A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Pᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q) := by
  have hne : star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
    intro h0
    exact (twoSidedBiorthRight_no_sol_iff hPG hqp hdet).mpr h0 s hs
  have hs_eq := twoSidedBiorthRight_unique_sol_eq hPG hqp hdet hs
  have hqQ : q ∈ LinearMap.range Q.mulVecLin := (isPetrovGalerkinPair_iff.mp hPG).1
  refine not_congr ?_
  rw [hs_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ hqQ,
    Submodule.smul_mem_iff _ (inv_ne_zero hne),
    isBiorthogonalPair_mul_conjTranspose_mulVec_eq_self_iff hQP, eq_comm]

/-- **Theorem 3.5(i) (left equation Eq. (1.7))**: for a biorthogonal pair `(Q, P)`,
Petrov–Galerkin pair `(θ, q, p)` with `star q ⬝ᵥ p = 1`, `IsUnit (A - θ • 1).det`, and solution
`t` of `IsTwoSidedBiorthLeftSol A θ q p t`, expansion succeeds iff
`(Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Qᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p)`. -/
theorem twoSidedBiorthLeft_notMem_range_iff [DecidableEq k] {A : Matrix n n 𝕜}
    {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p t : n → 𝕜} (hQP : IsBiorthogonalPair Q P)
    (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqp : star q ⬝ᵥ p = 1)
    (hdet : IsUnit (A - θ • 1).det) (ht : IsTwoSidedBiorthLeftSol A θ q p t) :
    t ∉ LinearMap.range P.mulVecLin ↔
      (Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Qᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  have hne : star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
    intro h0
    exact (twoSidedBiorthLeft_no_sol_iff hPG hqp hdet).mpr h0 t ht
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet q p
  have hne' : star q ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
    rw [hdual]
    exact fun h0 ↦ hne (star_eq_zero.mp h0)
  have ht_eq := twoSidedBiorthLeft_unique_sol_eq hPG hqp hdet ht
  have hpP : p ∈ LinearMap.range P.mulVecLin := (isPetrovGalerkinPair_iff.mp hPG).2.1
  have hPQ : IsBiorthogonalPair P Q := isBiorthogonalPair_comm.mp hQP
  refine not_congr ?_
  rw [ht_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ hpP,
    Submodule.smul_mem_iff _ (inv_ne_zero hne'),
    isBiorthogonalPair_mul_conjTranspose_mulVec_eq_self_iff hPQ, eq_comm]

/-- **Theorem 3.5(ii) (right equation Eq. (1.8))**: for `Q.IsUnitaryCols`, Petrov–Galerkin
pair `(θ, q, p)`, `star q ⬝ᵥ q ≠ 0`, `IsUnit (A - θ • 1).det`, and solution `s` of
`IsTwoSidedOrthRightSol A θ q p s`, expansion succeeds iff
`(A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Qᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q)`. -/
theorem twoSidedOrthRight_notMem_range_iff [DecidableEq k] {A : Matrix n n 𝕜}
    {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p s : n → 𝕜} (hQ : Q.IsUnitaryCols)
    (hPG : IsPetrovGalerkinPair A Q P θ q p) (hqq : star q ⬝ᵥ q ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) (hs : IsTwoSidedOrthRightSol A θ q p s) :
    s ∉ LinearMap.range Q.mulVecLin ↔
      (A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Qᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q) := by
  have hne : star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ≠ 0 := by
    intro h0
    exact (twoSidedOrthRight_no_sol_iff hPG hqq hdet).mpr h0 s hs
  have hα : (star q ⬝ᵥ q) / (star q ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ q)) ≠ 0 := div_ne_zero hqq hne
  have hs_eq := twoSidedOrthRight_unique_sol_eq hPG hqq hdet hs
  have hqQ : q ∈ LinearMap.range Q.mulVecLin := (isPetrovGalerkinPair_iff.mp hPG).1
  refine not_congr ?_
  rw [hs_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ hqQ,
    Submodule.smul_mem_iff _ hα, ← isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hQ, eq_comm]

/-- **Theorem 3.5(ii) (left equation Eq. (1.9))**: for `P.IsUnitaryCols`, Petrov–Galerkin
pair `(θ, q, p)`, `star p ⬝ᵥ p ≠ 0`, `IsUnit (A - θ • 1).det`, and solution `t` of
`IsTwoSidedOrthLeftSol A θ q p t`, expansion succeeds iff
`(Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Pᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p)`. -/
theorem twoSidedOrthLeft_notMem_range_iff [DecidableEq k] {A : Matrix n n 𝕜}
    {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p t : n → 𝕜} (hP : P.IsUnitaryCols)
    (hPG : IsPetrovGalerkinPair A Q P θ q p) (hpp : star p ⬝ᵥ p ≠ 0)
    (hdet : IsUnit (A - θ • 1).det) (ht : IsTwoSidedOrthLeftSol A θ q p t) :
    t ∉ LinearMap.range P.mulVecLin ↔
      (Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Pᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  have hne : star p ⬝ᵥ ((A - θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
    intro h0
    exact (twoSidedOrthLeft_no_sol_iff hPG hpp hdet).mpr h0 t ht
  have hdual := star_dotProduct_inv_conjTranspose_sub_star_smul hdet p p
  have hne' : star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) ≠ 0 := by
    rw [hdual]
    exact fun h0 ↦ hne (star_eq_zero.mp h0)
  have hα : (star p ⬝ᵥ p) / (star p ⬝ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p)) ≠ 0 := div_ne_zero hpp hne'
  have ht_eq := twoSidedOrthLeft_unique_sol_eq hPG hpp hdet ht
  have hpP : p ∈ LinearMap.range P.mulVecLin := (isPetrovGalerkinPair_iff.mp hPG).2.1
  refine not_congr ?_
  rw [ht_eq, neg_add_eq_sub, Submodule.sub_mem_iff_left _ hpP,
    Submodule.smul_mem_iff _ hα, ← isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hP, eq_comm]

private lemma star_dotProduct_mulVec_eq_star_conjTranspose {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p 𝕜) (y : m → 𝕜) (x : p → 𝕜) :
    star y ⬝ᵥ (M *ᵥ x) = star (Mᴴ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Petrov–Galerkin non-stagnation (right): under the Petrov–Galerkin conditions of Section 1
and nonsingular `A - θ • 1`, `(A - θ • 1)⁻¹ *ᵥ q` never lies in `LinearMap.range Q.mulVecLin`
(so exact right two-sided solutions cannot stagnate). -/
theorem petrovGalerkin_inv_mulVec_notMem_range_right {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (A - θ • 1)⁻¹ *ᵥ q ∉ LinearMap.range Q.mulVecLin := by
  rintro ⟨x, hx⟩
  rw [mulVecLin_apply] at hx
  have hq : q = (A - θ • 1) *ᵥ (Q *ᵥ x) := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hleft : Qᴴ *ᵥ jdResidual Aᴴ (star θ) p = 0 := (isPetrovGalerkinPair_iff.mp hPG).2.2.2.2
  have hEq : (A - θ • 1)ᴴ = Aᴴ - star θ • 1 := by
    simp [conjTranspose_sub, conjTranspose_smul]
  have hzero : star p ⬝ᵥ q = 0 := by
    rw [hq, star_dotProduct_mulVec_eq_star_conjTranspose,
      star_dotProduct_mulVec_eq_star_conjTranspose, hEq, ← jdResidual_def, hleft, star_zero,
      zero_dotProduct]
  exact (isPetrovGalerkinPair_iff.mp hPG).2.2.1 hzero

/-- Exact Petrov–Galerkin non-stagnation (left): under the Petrov–Galerkin conditions of Section 1
and nonsingular `A - θ • 1`, `(Aᴴ - star θ • 1)⁻¹ *ᵥ p` never lies in
`LinearMap.range P.mulVecLin`. -/
theorem petrovGalerkin_inv_mulVec_notMem_range_left {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p : n → 𝕜} (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) :
    (Aᴴ - star θ • 1)⁻¹ *ᵥ p ∉ LinearMap.range P.mulVecLin := by
  have hPG' : IsPetrovGalerkinPair Aᴴ P Q (star θ) p q := by
    rw [isPetrovGalerkinPair_iff] at hPG ⊢
    refine ⟨hPG.2.1, hPG.1, fun h0 ↦ hPG.2.2.1 (by rw [star_dotProduct, h0, star_zero]),
      hPG.2.2.2.2, ?_⟩
    simpa [conjTranspose_conjTranspose, star_star] using hPG.2.2.2.1
  exact petrovGalerkin_inv_mulVec_notMem_range_right hPG'
    (isUnit_det_conjTranspose_sub_star_smul hdet)

end TwoSidedStagnation

section TwoSidedStagnationRCLike
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [RCLike 𝕜]

omit [DecidableEq n] in
private lemma star_dotProduct_self_ne_zero_of_ne {v : n → 𝕜} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  intro h0
  have hre : (∑ i : n, RCLike.re (star (v i) * v i)) = 0 := by
    simpa [dotProduct, map_sum] using congrArg RCLike.re h0
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ RCLike.re (star (v i) * v i) := by
    intro i _
    rw [RCLike.star_def, RCLike.conj_mul]
    simp
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
  apply hv
  ext i
  have hi := hall i (Finset.mem_univ i)
  rw [RCLike.star_def, RCLike.conj_mul] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hi))

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), Theorem 3.5(ii) (right equation Eq. (1.8)) holds without
separate `star q ⬝ᵥ q ≠ 0` hypothesis. -/
theorem twoSidedOrthRight_notMem_range_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p s : n → 𝕜} (hQ : Q.IsUnitaryCols) (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) (hs : IsTwoSidedOrthRightSol A θ q p s) :
    s ∉ LinearMap.range Q.mulVecLin ↔
      (A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Qᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q) :=
  twoSidedOrthRight_notMem_range_iff hQ hPG (star_dotProduct_self_ne_zero_of_ne fun h0 ↦ by
    have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
    simp [h0] at hpq) hdet hs

/-- Over `[RCLike 𝕜]` (e.g. `ℂ`), Theorem 3.5(ii) (left equation Eq. (1.9)) holds without
separate `star p ⬝ᵥ p ≠ 0` hypothesis. -/
theorem twoSidedOrthLeft_notMem_range_iff_rclike {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜}
    {θ : 𝕜} {q p t : n → 𝕜} (hP : P.IsUnitaryCols) (hPG : IsPetrovGalerkinPair A Q P θ q p)
    (hdet : IsUnit (A - θ • 1).det) (ht : IsTwoSidedOrthLeftSol A θ q p t) :
    t ∉ LinearMap.range P.mulVecLin ↔
      (Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Pᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) :=
  twoSidedOrthLeft_notMem_range_iff hP hPG (star_dotProduct_self_ne_zero_of_ne fun h0 ↦ by
    have hpq := (isPetrovGalerkinPair_iff.mp hPG).2.2.1
    simp [h0] at hpq) hdet ht

end TwoSidedStagnationRCLike

section TwoSidedStagnationWitnesses

/-- Rank-2 non-Hermitian complex witness (`Q ≠ P`, `q ≠ p`, `IsBiorthogonalPair Q P`) where both
biorthonormal two-sided equations (Eqs. (1.6), (1.7)) admit unique non-stagnating
solutions matching Theorem 3.5(i). -/
theorem exists_twoSidedBiorth_unique_nonstagnating_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (Q P : Matrix (Fin 3) (Fin 2) ℂ)
      (θ : ℂ) (q p s t : Fin 3 → ℂ),
      Aᴴ ≠ A ∧ Q ≠ P ∧ q ≠ p ∧ IsBiorthogonalPair Q P ∧
        IsPetrovGalerkinPair A Q P θ q p ∧ star q ⬝ᵥ p = 1 ∧ IsUnit (A - θ • 1).det ∧
        IsTwoSidedBiorthRightSol A θ q p s ∧ IsTwoSidedBiorthLeftSol A θ q p t ∧
        s ∉ LinearMap.range Q.mulVecLin ∧ t ∉ LinearMap.range P.mulVecLin ∧
        (A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Pᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ∧
        (Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Qᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => -1
    | 1, 0 => 0  | 1, 1 => 1  | 1, 2 => 0
    | 2, 0 => -1 | 2, 1 => -1 | _, _ => 0
  let Q : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let P : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i.val = j.val ∨ (i = 2 ∧ j = 0) then 1 else 0
  let q : Fin 3 → ℂ := ![1, 0, 0]
  let p : Fin 3 → ℂ := ![1, 0, 1]
  have hA_nonHerm : Aᴴ ≠ A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, conjTranspose_apply] at h01
  have hQP_ne : Q ≠ P := fun h ↦ by
    have h20 := congrFun (congrFun h 2) 0
    norm_num [Q, P] at h20
  have hqp_ne : q ≠ p := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [q, p] at h2
  have hQP : IsBiorthogonalPair Q P := by
    rw [isBiorthogonalPair_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, P, Matrix.mul_apply, Fin.sum_univ_three]
  have hqp : star q ⬝ᵥ p = 1 := by simp [q, p, dotProduct, Fin.sum_univ_three]
  have hPG : IsPetrovGalerkinPair A Q P 0 q p := by
    rw [isPetrovGalerkinPair_iff]
    refine ⟨⟨![1, 0], ?_⟩, ⟨![1, 0], ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Q, q, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [P, p, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [p, q, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j <;>
        norm_num [A, P, q, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j <;>
        norm_num [A, Q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : IsUnit (A - (0 : ℂ) • 1).det := by
    have hd : (A - (0 : ℂ) • 1).det = -1 := by rw [det_fin_three]; norm_num [A]
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAinv_q : (A - (0 : ℂ) • 1)⁻¹ *ᵥ q = ![0, 0, -1] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![0, 0, -1] : Fin 3 → ℂ) = q := by
      ext i; fin_cases i <;> norm_num [A, q, mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hpAq : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) ≠ 0 := by
    rw [hAinv_q]; norm_num [p, dotProduct, Fin.sum_univ_three]
  obtain ⟨s, hs, _⟩ := (twoSidedBiorthRight_existsUnique_sol_iff hPG hqp hdet).mpr hpAq
  obtain ⟨t, ht, _⟩ := (twoSidedBiorthLeft_existsUnique_sol_iff hPG hqp hdet).mpr hpAq
  have hs_out : s ∉ LinearMap.range Q.mulVecLin := by
    intro hmem
    have hmem' := (twoSidedBiorthRight_notMem_range_iff hQP hPG hqp hdet hs).not.mp
      (not_not.mpr hmem)
    rw [not_not, eq_comm, ← isBiorthogonalPair_mul_conjTranspose_mulVec_eq_self_iff hQP]
      at hmem'
    exact petrovGalerkin_inv_mulVec_notMem_range_right hPG hdet hmem'
  have ht_out : t ∉ LinearMap.range P.mulVecLin := by
    intro hmem
    have hmem' := (twoSidedBiorthLeft_notMem_range_iff hQP hPG hqp hdet ht).not.mp
      (not_not.mpr hmem)
    have hPQ := isBiorthogonalPair_comm.mp hQP
    rw [not_not, eq_comm, ← isBiorthogonalPair_mul_conjTranspose_mulVec_eq_self_iff hPQ]
      at hmem'
    exact petrovGalerkin_inv_mulVec_notMem_range_left hPG hdet hmem'
  exact ⟨A, Q, P, 0, q, p, s, t, hA_nonHerm, hQP_ne, hqp_ne, hQP, hPG, hqp, hdet, hs, ht,
    hs_out, ht_out, (twoSidedBiorthRight_notMem_range_iff hQP hPG hqp hdet hs).mp hs_out,
    (twoSidedBiorthLeft_notMem_range_iff hQP hPG hqp hdet ht).mp ht_out⟩

/-- Rank-2 non-Hermitian complex witness (`Q ≠ P`, `q ≠ p`, `Q.IsUnitaryCols`, `P.IsUnitaryCols`)
where both orthogonal-basis two-sided equations (Eqs. (1.8), (1.9)) admit unique
non-stagnating solutions matching Theorem 3.5(ii). -/
theorem exists_twoSidedOrth_unique_nonstagnating_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (Q P : Matrix (Fin 3) (Fin 2) ℂ)
      (θ : ℂ) (q p s t : Fin 3 → ℂ),
      Aᴴ ≠ A ∧ Q ≠ P ∧ q ≠ p ∧ Q.IsUnitaryCols ∧ P.IsUnitaryCols ∧
        IsPetrovGalerkinPair A Q P θ q p ∧ IsUnit (A - θ • 1).det ∧
        IsTwoSidedOrthRightSol A θ q p s ∧ IsTwoSidedOrthLeftSol A θ q p t ∧
        s ∉ LinearMap.range Q.mulVecLin ∧ t ∉ LinearMap.range P.mulVecLin ∧
        (A - θ • 1)⁻¹ *ᵥ q ≠ (Q * Qᴴ) *ᵥ ((A - θ • 1)⁻¹ *ᵥ q) ∧
        (Aᴴ - star θ • 1)⁻¹ *ᵥ p ≠ (P * Pᴴ) *ᵥ ((Aᴴ - star θ • 1)⁻¹ *ᵥ p) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 4  | 0, 1 => 0 | 0, 2 => -3
    | 1, 0 => 0  | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => -3 | 2, 1 => 0 | _, _ => 1
  let Q : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let p : Fin 3 → ℂ := ![3 / 5, 0, 4 / 5]
  let P : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then p i else ![0, 1, 0] i
  let q : Fin 3 → ℂ := ![1, 0, 0]
  have hA_nonHerm : Aᴴ ≠ A := fun h ↦ by
    have h12 := congrFun (congrFun h 1) 2
    norm_num [A, conjTranspose_apply] at h12
  have hQP_ne : Q ≠ P := fun h ↦ by
    have h20 := congrFun (congrFun h 2) 0
    norm_num [Q, P, p] at h20
  have hqp_ne : q ≠ p := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [q, p] at h2
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hP : P.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, p, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
  have hPG : IsPetrovGalerkinPair A Q P 0 q p := by
    rw [isPetrovGalerkinPair_iff]
    refine ⟨⟨![1, 0], ?_⟩, ⟨![1, 0], ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [Q, q, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [P, p, mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [p, q, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j <;>
        norm_num [A, P, p, q, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three, map_ofNat]
    · ext j; fin_cases j <;>
        norm_num [A, Q, p, jdResidual_def, mulVec, dotProduct, Fin.sum_univ_three, map_ofNat]
  have hdet : IsUnit (A - (0 : ℂ) • 1).det := by
    have hd : (A - (0 : ℂ) • 1).det = -5 := by rw [det_fin_three]; norm_num [A]
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAinv_q : (A - (0 : ℂ) • 1)⁻¹ *ᵥ q = ![-1 / 5, 3 / 5, -3 / 5] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![-1 / 5, 3 / 5, -3 / 5] : Fin 3 → ℂ) = q := by
      ext i; fin_cases i <;> norm_num [A, q, mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hAinv_p : (A - (0 : ℂ) • 1)⁻¹ *ᵥ p = ![-3 / 5, 1, -1] := by
    have hsol : (A - (0 : ℂ) • 1) *ᵥ (![-3 / 5, 1, -1] : Fin 3 → ℂ) = p := by
      ext i; fin_cases i <;> norm_num [A, p, mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hqAq : star q ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ q) ≠ 0 := by
    rw [hAinv_q]; norm_num [q, dotProduct, Fin.sum_univ_three]
  have hpAp : star p ⬝ᵥ ((A - (0 : ℂ) • 1)⁻¹ *ᵥ p) ≠ 0 := by
    have hp_star : star p = p := by
      ext i; fin_cases i <;> simp [p]
    rw [hAinv_p, hp_star]
    norm_num [p, dotProduct, Fin.sum_univ_three]
  obtain ⟨s, hs, _⟩ := (twoSidedOrthRight_existsUnique_sol_iff_rclike hPG hdet).mpr hqAq
  obtain ⟨t, ht, _⟩ := (twoSidedOrthLeft_existsUnique_sol_iff_rclike hPG hdet).mpr hpAp
  have hs_out : s ∉ LinearMap.range Q.mulVecLin := by
    intro hmem
    have hmem' := (twoSidedOrthRight_notMem_range_iff_rclike hQ hPG hdet hs).not.mp
      (not_not.mpr hmem)
    rw [not_not, eq_comm, isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hQ] at hmem'
    exact petrovGalerkin_inv_mulVec_notMem_range_right hPG hdet hmem'
  have ht_out : t ∉ LinearMap.range P.mulVecLin := by
    intro hmem
    have hmem' := (twoSidedOrthLeft_notMem_range_iff_rclike hP hPG hdet ht).not.mp
      (not_not.mpr hmem)
    rw [not_not, eq_comm, isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hP] at hmem'
    exact petrovGalerkin_inv_mulVec_notMem_range_left hPG hdet hmem'
  exact ⟨A, Q, P, 0, q, p, s, t, hA_nonHerm, hQP_ne, hqp_ne, hQ, hP, hPG, hdet, hs, ht,
    hs_out, ht_out, (twoSidedOrthRight_notMem_range_iff_rclike hQ hPG hdet hs).mp hs_out,
    (twoSidedOrthLeft_notMem_range_iff_rclike hP hPG hdet ht).mp ht_out⟩

end TwoSidedStagnationWitnesses

end Papers.arxiv_1510_01073
