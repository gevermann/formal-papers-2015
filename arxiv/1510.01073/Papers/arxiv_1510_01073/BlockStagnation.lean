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
public import Papers.arxiv_1510_01073.FengJia

/-!
# Basis Alignment, Block Decomposition, and Theorem 3.1

Formalization of the unitary basis alignment (`lines 504–505`), block solution formulas
(Eqs. (3.2), (3.3)), and Theorem 3.1 (Eq. (3.4)) in Section 3 ("On stagnation of the
Jacobi-Davidson methods") of Wu and Pang (`arXiv:1510.01073v2`, lines 503–554):

1. **Unitary basis alignment and orthogonal complement extension (`lines 504–505`)**: phased
   Householder alignment of a Ritz vector onto the first basis column preserving column span and
   defective eigenvalues (`exists_unitaryBlockDecomp_of_isRitzPair`), plus orthonormal complement
   extension (`exists_isUnitaryCompl_of_isUnitaryCols`).
2. **Block-complement criterion (Theorem 3.1, Eq. (3.4))**: block formulas (Eqs. (3.2), (3.3)) for
   `v` and `(V * Vᴴ) *ᵥ v` on `V = [u, V₂]` and `U_bot = [V₂, V₃]`, and
   `v ∉ span{V} ↔ r ∉ ker (V₃ * B₂₂ * V₃ᴴ)`.

## Main declarations

- `Papers.arxiv_1510_01073.exists_unitary_conjTranspose_mulVec_single_zero`,
  `Papers.arxiv_1510_01073.exists_isUnitaryCompl_of_isUnitaryCols`,
  `Papers.arxiv_1510_01073.isUnitaryCompl_fromCols_assoc`,
  `Papers.arxiv_1510_01073.exists_unitaryBlockDecomp_of_isRitzPair`.
- `Papers.arxiv_1510_01073.jd_sol_block_eq`,
  `Papers.arxiv_1510_01073.jd_proj_sol_block_eq`,
  `Papers.arxiv_1510_01073.jd_notMem_range_iff_notMem_ker_block`,
  `Papers.arxiv_1510_01073.jd_notMem_range_iff_block_mulVec_ne_zero`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 3 (lines 503–554):
  - Basis alignment and unitary complement (`lines 504–505`):
    `exists_unitary_conjTranspose_mulVec_single_zero`,
    `exists_isUnitaryCompl_of_isUnitaryCols`,
    `exists_unitaryBlockDecomp_of_isRitzPair`.
  - Block decomposition (Eqs. (3.2), (3.3)) and Theorem 3.1 (Eq. (3.4)):
    `jd_sol_block_eq`, `jd_proj_sol_block_eq`, `jd_notMem_range_iff_notMem_ker_block`,
    `jd_notMem_range_iff_block_mulVec_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. WLOG unitary basis alignment and orthogonal complement extension -/

section BasisAlignment

private lemma mulVec_of_unitary_conjTranspose_eq {k : Type*} [Fintype k] [DecidableEq k]
    {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {H : Matrix k k 𝕜} (hH : H ∈ unitaryGroup k 𝕜) {x y : k → 𝕜} (hxy : Hᴴ *ᵥ x = y) :
    H *ᵥ y = x := by
  have hmul : H * Hᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hH
  rw [← hxy, mulVec_mulVec, hmul, one_mulVec]

private lemma isDefectiveEigenvalue_submatrix_equiv {k l 𝕜 : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Field 𝕜]
    (e : l ≃ k) (M : Matrix k k 𝕜) (μ : 𝕜) :
    (M.submatrix e e).IsDefectiveEigenvalue μ ↔ M.IsDefectiveEigenvalue μ := by
  rw [isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero,
    isDefectiveEigenvalue_iff_exists_mulVec_sq_eq_zero]
  have hsub : M.submatrix e e - μ • (1 : Matrix l l 𝕜) =
      (M - μ • (1 : Matrix k k 𝕜)).submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  have hsq : (M.submatrix e e - μ • (1 : Matrix l l 𝕜)) ^ 2 =
      ((M - μ • (1 : Matrix k k 𝕜)) ^ 2).submatrix e e := by
    rw [hsub, sq, sq, submatrix_mul_equiv]
  have hact : ∀ (N : Matrix k k 𝕜) (h : l → 𝕜),
      N.submatrix e e *ᵥ h = fun i ↦ (N *ᵥ (h ∘ e.symm)) (e i) := by
    intro N h
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    have hsum : (∑ j : l, N (e i) (e j) * h j) =
        ∑ j : l, N (e i) (e j) * h (e.symm (e j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [e.symm_apply_apply]
    exact hsum.trans (e.sum_comp fun j ↦ N (e i) j * h (e.symm j))
  constructor
  · rintro ⟨h, hne, h0⟩
    refine ⟨h ∘ e.symm, fun heq ↦ hne ?_, ?_⟩
    · rw [hsub, hact]
      ext i
      simp [heq]
    · ext j
      have h0j := congrFun h0 (e.symm j)
      rw [hsq, hact] at h0j
      simpa using h0j
  · rintro ⟨h, hne, h0⟩
    refine ⟨h ∘ e, fun heq ↦ hne ?_, ?_⟩
    · rw [hsub, hact] at heq
      ext j
      have hj := congrFun heq (e.symm j)
      simpa [Function.comp_def] using hj
    · rw [hsq, hact]
      ext i
      have hi := congrFun h0 (e i)
      simpa [Function.comp_def] using hi

/-- Over `[RCLike 𝕜]`, any unit vector `y : Fin (k + 1) → 𝕜` (`star y ⬝ᵥ y = 1`) can be mapped to
`Pi.single 0 1` by the conjugate transpose of a phased Householder unitary matrix
`H ∈ unitaryGroup (Fin (k + 1)) 𝕜`. -/
theorem exists_unitary_conjTranspose_mulVec_single_zero {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {y : Fin (k + 1) → 𝕜} (hy : star y ⬝ᵥ y = 1) :
    ∃ H ∈ unitaryGroup (Fin (k + 1)) 𝕜, Hᴴ *ᵥ y = Pi.single 0 1 ∧ H *ᵥ Pi.single 0 1 = y := by
  let yL : EuclideanSpace 𝕜 (Fin (k + 1)) := WithLp.toLp 2 y
  have hy_norm_sq : ‖yL‖ ^ 2 = 1 := by
    have hre : RCLike.re (star y ⬝ᵥ y) = 1 := by rw [hy, RCLike.one_re]
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [yL, dotProduct, map_sum, RCLike.star_def, RCLike.conj_mul, RCLike.norm_sq_eq_def]
      using hre
  have hy_norm : ‖yL‖ = 1 :=
    (sq_eq_one_iff.mp hy_norm_sq).resolve_right (by linarith [norm_nonneg yL])
  let H₀ := householder (householderElimVec 0 yL)
  let ω := -householderPhase (y 0)
  have hω_norm : ‖ω‖ = 1 := by simp [ω]
  have hω_unit : (starRingEnd 𝕜) ω * ω = 1 := by
    rw [RCLike.conj_mul]
    exact_mod_cast (show ‖ω‖ ^ 2 = 1 by rw [hω_norm, one_pow])
  let D : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := diagonal (Fin.cases ω (fun _ ↦ 1))
  have hD_mem : D ∈ unitaryGroup (Fin (k + 1)) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (k + 1)) (α := 𝕜) with i
    cases i using Fin.cases <;> simp [hω_unit]
  let H := H₀ * D
  have hH_mem : H ∈ unitaryGroup (Fin (k + 1)) 𝕜 :=
    Submonoid.mul_mem _ (householder_mem_unitaryGroup _) hD_mem
  have hHy : Hᴴ *ᵥ y = Pi.single 0 1 := by
    rw [conjTranspose_mul, conjTranspose_householder, ← mulVec_mulVec]
    have hHx : H₀ *ᵥ y = ω • Pi.single 0 1 := by
      have hlin := congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin 0 yL)
      simpa [H₀, yL, ω, toLpLin_apply, householderTarget_def, hy_norm] using hlin
    rw [hHx]
    ext i
    cases i using Fin.cases
    · simp [D, diagonal_conjTranspose, mulVec_diagonal, hω_unit]
    · simp [D, diagonal_conjTranspose, mulVec_diagonal]
  exact ⟨H, hH_mem, hHy, mulVec_of_unitary_conjTranspose_eq hH_mem hHy⟩

/-- Over `[RCLike 𝕜]`, any matrix `V : Matrix n k 𝕜` with unitary columns admits a unitary
complement `U : Matrix n (Fin (Fintype.card n - Fintype.card k)) 𝕜` satisfying
`IsUnitaryCompl V U`. -/
theorem exists_isUnitaryCompl_of_isUnitaryCols {n k 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [RCLike 𝕜]
    {V : Matrix n k 𝕜} (hV : V.IsUnitaryCols) :
    ∃ U : Matrix n (Fin (Fintype.card n - Fintype.card k)) 𝕜, IsUnitaryCompl V U := by
  classical
  have hle : Fintype.card k ≤ Fintype.card n := hV.card_le
  let m := Fintype.card n - Fintype.card k
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card (k ⊕ Fin m) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  let s : Set (k ⊕ Fin m) := Set.range Sum.inl
  let v : k ⊕ Fin m → EuclideanSpace 𝕜 n :=
    Sum.elim (fun j ↦ WithLp.toLp 2 (V.col j)) (fun _ ↦ 0)
  have hortho : Orthonormal 𝕜 (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ⟨ja, rfl⟩
    rcases hb with ⟨jb, rfl⟩
    have hVV := congrFun (congrFun (isUnitaryCols_iff.mp hV) ja) jb
    have hin : @inner 𝕜 _ _ (WithLp.toLp 2 (V.col ja)) (WithLp.toLp 2 (V.col jb)) =
        (Vᴴ * V) ja jb := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, RCLike.star_def, conjTranspose_apply, col_apply, mul_comm]
    simp [v, hin, hVV, Matrix.one_apply, Subtype.ext_iff]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix n (Fin m) 𝕜 := Matrix.of fun i j ↦ (b (Sum.inr j)).ofLp i
  have hcols : (fromCols V U)ᴴ * fromCols V U = 1 := by
    ext p q
    have hcol_eq : ∀ x : k ⊕ Fin m, (fromCols V U).col x = (b x).ofLp := by
      intro x
      ext i
      cases x with
      | inl j =>
        have hbj := congrArg WithLp.ofLp (hb (Sum.inl j) ⟨j, rfl⟩)
        have hvj := congrFun hbj i
        simpa [col_apply, fromCols_apply_inl, v] using hvj.symm
      | inr j => simp [U, col_apply, fromCols_apply_inr]
    have hbin := (orthonormal_iff_ite.mp b.orthonormal) p q
    have hdot : ((fromCols V U)ᴴ * fromCols V U) p q = @inner 𝕜 _ _ (b p) (b q) := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp := congrFun (hcol_eq p) i
      have hq := congrFun (hcol_eq q) i
      simp only [col_apply] at hp hq
      simp [RCLike.inner_apply, RCLike.star_def, conjTranspose_apply, hp, hq, mul_comm]
    rw [hdot, hbin, Matrix.one_apply]
  let e : n ≃ k ⊕ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  exact ⟨U, isUnitaryCompl_of_fromCols_conjTranspose_mul e hcols⟩

private lemma isUnitaryCompl_submatrix_right {n k m₁ m₂ 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [CommRing 𝕜] [StarRing 𝕜] (e : m₂ ≃ m₁)
    {W₁ : Matrix n k 𝕜} {W₂ : Matrix n m₁ 𝕜}
    (h : IsUnitaryCompl W₁ W₂) :
    IsUnitaryCompl W₁ (W₂.submatrix id e) := by
  let f : k ⊕ m₂ ≃ k ⊕ m₁ := Equiv.sumCongr (Equiv.refl k) e
  have hcol : fromCols W₁ (W₂.submatrix id e) = (fromCols W₁ W₂).submatrix id f := by
    ext i (j | j) <;> rfl
  rw [isUnitaryCompl_iff_fromCols] at h ⊢
  rw [hcol, conjTranspose_submatrix]
  refine ⟨?_, ?_⟩
  · have hmul : ((fromCols W₁ W₂)ᴴ.submatrix f id) * ((fromCols W₁ W₂).submatrix id f) =
        ((fromCols W₁ W₂)ᴴ * fromCols W₁ W₂).submatrix f f := by
      ext p q
      simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hmul, h.1, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, h.2, submatrix_id_id]

/-- Associativity of unitary complement partitioning: `[W₁, W₂]` complemented by `W₃` is
equivalent to `W₁` complemented by `[W₂, W₃]`. -/
theorem isUnitaryCompl_fromCols_assoc {n m₁ m₂ m₃ 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    [CommRing 𝕜] [StarRing 𝕜]
    (W₁ : Matrix n m₁ 𝕜) (W₂ : Matrix n m₂ 𝕜) (W₃ : Matrix n m₃ 𝕜) :
    IsUnitaryCompl (fromCols W₁ W₂) W₃ ↔ IsUnitaryCompl W₁ (fromCols W₂ W₃) := by
  let e := Equiv.sumAssoc m₁ m₂ m₃
  have hre : (fromCols (fromCols W₁ W₂) W₃).submatrix id e.symm =
      fromCols W₁ (fromCols W₂ W₃) := by
    ext i x
    rcases x with j₁ | (j₂ | j₃) <;> rfl
  have h1 : (fromCols (fromCols W₁ W₂) W₃)ᴴ * fromCols (fromCols W₁ W₂) W₃ = 1 ↔
      (fromCols W₁ (fromCols W₂ W₃))ᴴ * fromCols W₁ (fromCols W₂ W₃) = 1 := by
    rw [← hre, conjTranspose_submatrix]
    have hmul : ((fromCols (fromCols W₁ W₂) W₃)ᴴ.submatrix e.symm id) *
          ((fromCols (fromCols W₁ W₂) W₃).submatrix id e.symm) =
        ((fromCols (fromCols W₁ W₂) W₃)ᴴ * fromCols (fromCols W₁ W₂) W₃).submatrix
          e.symm e.symm := by
      ext p q
      simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hmul, ← submatrix_one_equiv (α := 𝕜) e.symm]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have h2 := congrArg (fun M : Matrix _ _ 𝕜 ↦ M.submatrix e e) h
      simpa [submatrix_one_equiv] using h2⟩
  have h2 : fromCols (fromCols W₁ W₂) W₃ * (fromCols (fromCols W₁ W₂) W₃)ᴴ = 1 ↔
      fromCols W₁ (fromCols W₂ W₃) * (fromCols W₁ (fromCols W₂ W₃))ᴴ = 1 := by
    rw [← hre, conjTranspose_submatrix, submatrix_mul_equiv]
    simp only [submatrix_id_id]
  rw [isUnitaryCompl_iff_fromCols, isUnitaryCompl_iff_fromCols, h1, h2]

/-- Without-loss-of-generality block decomposition (`lines 504–505`): given any Ritz pair `(μ, u)`
on `V : Matrix n (Fin (k + 1)) 𝕜` over `[RCLike 𝕜]`, a unitary rotation `H` aligns `u` to column
`0` of `V * H`, yielding `V₂ : Matrix n (Fin k) 𝕜` and `V₃` with the same column space,
equivalent projected defective eigenvalues, and
`IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃)`. -/
theorem exists_unitaryBlockDecomp_of_isRitzPair {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} {V : Matrix n (Fin (k + 1)) 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (hRitz : IsRitzPair A V μ u) :
    ∃ (H : unitaryGroup (Fin (k + 1)) 𝕜) (V₂ : Matrix n (Fin k) 𝕜)
      (V₃ : Matrix n (Fin (Fintype.card n - (k + 1))) 𝕜),
      let V' := fromCols (replicateCol (Fin 1) u) V₂
      (∀ (i : n) (j : Fin k), V₂ i j = (V * (H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)) i j.succ) ∧
        (V * (H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)) *ᵥ Pi.single 0 1 = u ∧
        IsRitzPair A V' μ u ∧
        LinearMap.range V'.mulVecLin = LinearMap.range V.mulVecLin ∧
        ((V'ᴴ * A * V').IsDefectiveEigenvalue μ ↔ (Vᴴ * A * V).IsDefectiveEigenvalue μ) ∧
        IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃) := by
  classical
  obtain ⟨huy, hy1, _⟩ := hRitz.conjTranspose_mulVec_spec
  obtain ⟨H, hH, _, hHe0⟩ := exists_unitary_conjTranspose_mulVec_single_zero hy1
  let VH := V * (H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
  have hVH_col0 : VH *ᵥ Pi.single 0 1 = u := by
    dsimp only [VH]
    rw [← mulVec_mulVec, hHe0, ← huy]
  let V₂ : Matrix n (Fin k) 𝕜 := Matrix.of fun i j ↦ VH i j.succ
  let eFin : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    finSumFinEquiv.trans (finCongr (add_comm 1 k))
  have he0 : eFin (Sum.inl 0) = 0 := by ext; simp [eFin]
  have he_succ : ∀ j : Fin k, eFin (Sum.inr j) = j.succ := fun j ↦ by
    ext; simp [eFin]
  let V' := fromCols (replicateCol (Fin 1) u) V₂
  have hV'_sub : V' = VH.submatrix id eFin := by
    ext i x
    rcases x with j | j
    · dsimp only [V']
      rw [Fin.eq_zero j, fromCols_apply_inl, replicateCol_apply, submatrix_apply, id_eq, he0]
      have h0 : VH.col 0 = u := by
        simpa [Matrix.mulVec_single_one] using hVH_col0
      exact (congrFun h0 i).symm
    · simp [V', V₂, fromCols_apply_inr, he_succ j]
  have hVH_unitCols : VH.IsUnitaryCols :=
    (isRitzPair_iff.mp hRitz).1.mul (IsUnitaryCols.of_mem_unitaryGroup hH)
  have hV'_unitCols : V'.IsUnitaryCols := by
    rw [isUnitaryCols_iff, hV'_sub, conjTranspose_submatrix]
    have hmul : (VHᴴ.submatrix eFin id) * (VH.submatrix id eFin) =
        (VHᴴ * VH).submatrix eFin eFin := by
      ext p q
      simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hmul, isUnitaryCols_iff.mp hVH_unitCols, submatrix_one_equiv]
  have hrange_VH : LinearMap.range VH.mulVecLin = LinearMap.range V.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨(H : Matrix _ _ 𝕜) *ᵥ z, by simp [VH, mulVec_mulVec]⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(H : Matrix _ _ 𝕜)ᴴ *ᵥ z, by
        have hmul : (H : Matrix _ _ 𝕜) * Hᴴ = 1 := by
          rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hH
        simp [VH, mulVec_mulVec, hmul]⟩
  have hrange_V' : LinearMap.range V'.mulVecLin = LinearMap.range V.mulVecLin := by
    rw [← hrange_VH, hV'_sub]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨fun a ↦ z (eFin.symm a), ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct, submatrix_apply, id_eq]
      exact (eFin.sum_comp (fun a ↦ VH i a * z (eFin.symm a))).symm.trans (by simp)
    · rintro _ ⟨z, rfl⟩
      refine ⟨fun a ↦ z (eFin a), ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct, submatrix_apply, id_eq]
      exact eFin.sum_comp (fun a ↦ VH i a * z a)
  have hV'_res : V'ᴴ *ᵥ jdResidual A μ u = 0 := by
    rw [conjTranspose_mulVec_eq_zero_iff_forall_range, hrange_V']
    exact (conjTranspose_mulVec_eq_zero_iff_forall_range V _).mp (isRitzPair_iff.mp hRitz).2.2.2
  have hV'_ritz : IsRitzPair A V' μ u :=
    (isRitzPair_iff).mpr ⟨hV'_unitCols, by rw [hrange_V']; exact (isRitzPair_iff.mp hRitz).2.1,
      (isRitzPair_iff.mp hRitz).2.2.1, hV'_res⟩
  have hVH_conj : VHᴴ * A * VH = (H : Matrix _ _ 𝕜)ᴴ * (Vᴴ * A * V) * H := by
    simp [VH, conjTranspose_mul, Matrix.mul_assoc]
  have hVH_def : (VHᴴ * A * VH).IsDefectiveEigenvalue μ ↔ (Vᴴ * A * V).IsDefectiveEigenvalue μ := by
    let HU : (Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ˣ := (Unitary.toUnits ⟨H, hH⟩)⁻¹
    have hHU_eq : (HU : Matrix _ _ 𝕜) = Hᴴ := by
      rw [← star_eq_conjTranspose]; rfl
    have hHU_inv : ((HU : Matrix _ _ 𝕜)⁻¹) = H := by
      rw [← coe_units_inv, inv_inv]; rfl
    rw [hVH_conj, ← hHU_eq, ← hHU_inv, isDefectiveEigenvalue_conj_units HU]
  have hsub : V'ᴴ * A * V' = (VHᴴ * A * VH).submatrix eFin eFin := by
    rw [hV'_sub, conjTranspose_submatrix]
    ext p q
    simp [Matrix.mul_apply, Finset.sum_mul]
  have hdef_eq : (V'ᴴ * A * V').IsDefectiveEigenvalue μ ↔ (Vᴴ * A * V).IsDefectiveEigenvalue μ := by
    rw [hsub, isDefectiveEigenvalue_submatrix_equiv eFin, hVH_def]
  obtain ⟨U₀, hU₀⟩ := exists_isUnitaryCompl_of_isUnitaryCols hV'_unitCols
  let eCard : Fin (Fintype.card n - (k + 1)) ≃
      Fin (Fintype.card n - Fintype.card (Fin 1 ⊕ Fin k)) :=
    finCongr (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm])
  let V₃ : Matrix n (Fin (Fintype.card n - (k + 1))) 𝕜 := U₀.submatrix id eCard
  have hU : IsUnitaryCompl V' V₃ := isUnitaryCompl_submatrix_right eCard hU₀
  exact ⟨⟨H, hH⟩, V₂, V₃, fun _ _ ↦ rfl, hVH_col0, hV'_ritz, hrange_V', hdef_eq,
    (isUnitaryCompl_fromCols_assoc _ V₂ V₃).mp hU⟩

end BasisAlignment

/-! ### 2. Block-complement criterion (Theorem 3.1 and Eqs. (3.2), (3.3)) -/

section BlockCriterion

private lemma sum_elim_zero_mulVec_toBlocks {m₂ m₃ 𝕜 : Type*} [Fintype m₂] [Fintype m₃]
    [CommRing 𝕜] (B : Matrix (m₂ ⊕ m₃) (m₂ ⊕ m₃) 𝕜) (y : m₃ → 𝕜) :
    B *ᵥ Sum.elim (0 : m₂ → 𝕜) y = Sum.elim (B.toBlocks₁₂ *ᵥ y) (B.toBlocks₂₂ *ᵥ y) := by
  ext (i | i) <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₂, toBlocks₂₂]

variable {n m₂ m₃ 𝕜 : Type*} [Fintype n] [DecidableEq n]
  [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
  [Field 𝕜] [StarRing 𝕜]

private lemma unitaryCompl_blocks_identities {u : n → 𝕜} {V₂ : Matrix n m₂ 𝕜}
    {V₃ : Matrix n m₃ 𝕜} (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃)) :
    (replicateCol (Fin 1) u)ᴴ * V₂ = 0 ∧ (replicateCol (Fin 1) u)ᴴ * V₃ = 0 ∧
      V₂ᴴ * V₂ = 1 ∧ V₂ᴴ * V₃ = 0 ∧ V₃ᴴ * V₂ = 0 ∧ V₃ᴴ * V₃ = 1 := by
  have hU_cols : (fromCols V₂ V₃)ᴴ * fromCols V₂ V₃ = 1 :=
    isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← fromBlocks_one, fromBlocks_inj] at hU_cols
  have huU : (replicateCol (Fin 1) u)ᴴ * fromCols V₂ V₃ = 0 := (isUnitaryCompl_iff.mp hU).2.2.1
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at huU
  exact ⟨huU.1, huU.2, hU_cols.1, hU_cols.2.1, hU_cols.2.2.1, hU_cols.2.2.2⟩

private lemma jd_block_sol_setup {A : Matrix n n 𝕜} {u v : n → 𝕜} {μ : 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hRitz : IsRitzPair A (fromCols (replicateCol (Fin 1) u) V₂) μ u)
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (huniq : ∃! w : n → 𝕜, IsJDCorrectionSol A μ u w)
    (hv : IsJDCorrectionSol A μ u v) :
    let Binv := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹
    v = -(V₂ * Binv.toBlocks₁₂ * V₃ᴴ) *ᵥ jdResidual A μ u -
      (V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u := by
  let U_bot := fromCols V₂ V₃
  let Binv := (U_botᴴ * (A - μ • 1) * U_bot)⁻¹
  have hdet_sub : IsUnit (U_botᴴ * (A - μ • 1) * U_bot).det :=
    (fengJia_existsUnique_sol_iff_isUnit_det hU hRitz.rayleigh_eq.symm).mp huniq
  have hU_cols : U_botᴴ * U_bot = 1 := isUnitaryCols_iff.mp (isUnitaryCompl_iff.mp hU).2.1
  have hM_sub : U_botᴴ * (A - μ • 1) * U_bot = U_botᴴ * A * U_bot - μ • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_cols]
  have hred := (fengJiaSolEquivReduced hU hRitz.rayleigh_eq.symm ⟨v, hv⟩).2
  dsimp only [fengJiaSolEquivReduced_apply] at hred
  rw [← hM_sub] at hred
  have hU_v : U_botᴴ *ᵥ v = -Binv *ᵥ (U_botᴴ *ᵥ jdResidual A μ u) := by
    calc U_botᴴ *ᵥ v = Binv *ᵥ ((U_botᴴ * (A - μ • 1) * U_bot) *ᵥ (U_botᴴ *ᵥ v)) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hdet_sub, one_mulVec]
      _ = -Binv *ᵥ (U_botᴴ *ᵥ jdResidual A μ u) := by
          rw [hred, mulVec_neg, neg_mulVec]
  have hu1 : star u ⬝ᵥ u = 1 := (isRitzPair_iff.mp hRitz).2.2.1
  have hproj_v : (U_bot * U_botᴴ) *ᵥ v = v := by
    rw [← hU.orthComplProj_eq, orthComplProj_replicateCol_fin_one]
    exact (rankOneOrthComplProj_mulVec_eq_self_iff hu1 v).mpr (isJDCorrectionSol_iff.mp hv).1
  have hV_res := (isRitzPair_iff.mp hRitz).2.2.2
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec] at hV_res
  have hV₂_res : V₂ᴴ *ᵥ jdResidual A μ u = 0 := by
    ext j
    simpa using congrFun hV_res (Sum.inr j)
  have hU_res : U_botᴴ *ᵥ jdResidual A μ u = Sum.elim (0 : m₂ → 𝕜) (V₃ᴴ *ᵥ jdResidual A μ u) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec, hV₂_res]
  calc v = U_bot *ᵥ (U_botᴴ *ᵥ v) := by rw [mulVec_mulVec, hproj_v]
    _ = U_bot *ᵥ (-(Binv *ᵥ Sum.elim (0 : m₂ → 𝕜) (V₃ᴴ *ᵥ jdResidual A μ u))) := by
        rw [hU_v, hU_res, neg_mulVec]
    _ = -U_bot *ᵥ Sum.elim (Binv.toBlocks₁₂ *ᵥ (V₃ᴴ *ᵥ jdResidual A μ u))
          (Binv.toBlocks₂₂ *ᵥ (V₃ᴴ *ᵥ jdResidual A μ u)) := by
        rw [sum_elim_zero_mulVec_toBlocks, mulVec_neg, neg_mulVec]
    _ = -((V₂ * Binv.toBlocks₁₂ * V₃ᴴ) *ᵥ jdResidual A μ u +
          (V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u) := by
        rw [neg_mulVec, fromCols_mulVec_sumElim]
        simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = (-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)) *ᵥ jdResidual A μ u -
          (V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u := by
        rw [neg_add, sub_eq_add_neg, neg_mulVec]

/-- Explicit block decomposition (Eq. (3.2)) for the unique solution `v` of the
Jacobi–Davidson correction equation relative to `V = [u, V₂]` and `U_bot = [V₂, V₃]`. -/
theorem jd_sol_block_eq {A : Matrix n n 𝕜} {u v : n → 𝕜} {μ : 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hRitz : IsRitzPair A (fromCols (replicateCol (Fin 1) u) V₂) μ u)
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (huniq : ∃! w : n → 𝕜, IsJDCorrectionSol A μ u w)
    (hv : IsJDCorrectionSol A μ u v) :
    let Binv := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹
    v = (-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)) *ᵥ jdResidual A μ u -
      (V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u :=
  jd_block_sol_setup hRitz hU huniq hv

/-- Explicit projection formula (Eq. (3.3)) for `(V * Vᴴ) *ᵥ v` relative to
`V = [u, V₂]` and `U_bot = [V₂, V₃]`. -/
theorem jd_proj_sol_block_eq {A : Matrix n n 𝕜} {u v : n → 𝕜} {μ : 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hRitz : IsRitzPair A (fromCols (replicateCol (Fin 1) u) V₂) μ u)
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (huniq : ∃! w : n → 𝕜, IsJDCorrectionSol A μ u w)
    (hv : IsJDCorrectionSol A μ u v) :
    let V := fromCols (replicateCol (Fin 1) u) V₂
    let Binv := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹
    (V * Vᴴ) *ᵥ v = (-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)) *ᵥ jdResidual A μ u := by
  dsimp only
  let V := fromCols (replicateCol (Fin 1) u) V₂
  let Binv := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹
  have hv_eq := jd_block_sol_setup hRitz hU huniq hv
  dsimp only at hv_eq
  obtain ⟨huV₂, huV₃, hV₂₂, hV₂₃, _, _⟩ := unitaryCompl_blocks_identities hU
  have hVV_eq : V * Vᴴ = replicateCol (Fin 1) u * (replicateCol (Fin 1) u)ᴴ + V₂ * V₂ᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  have hVV_V₂ : (V * Vᴴ) * V₂ = V₂ := by
    rw [hVV_eq, Matrix.add_mul, Matrix.mul_assoc, huV₂, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc, hV₂₂, Matrix.mul_one]
  have hVV_V₃ : (V * Vᴴ) * V₃ = 0 := by
    rw [hVV_eq, Matrix.add_mul, Matrix.mul_assoc, huV₃, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc, hV₂₃, Matrix.mul_zero]
  have hlhs : (V * Vᴴ) * (-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)) = -(V₂ * Binv.toBlocks₁₂ * V₃ᴴ) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV_V₂]
  have hrhs : (V * Vᴴ) * (V₃ * Binv.toBlocks₂₂ * V₃ᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV_V₃, Matrix.zero_mul, Matrix.zero_mul]
  rw [hv_eq, mulVec_sub]
  change (V * Vᴴ) *ᵥ ((-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)) *ᵥ jdResidual A μ u) -
      (V * Vᴴ) *ᵥ ((V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u) = _
  rw [mulVec_mulVec (jdResidual A μ u) (V * Vᴴ) (-(V₂ * Binv.toBlocks₁₂ * V₃ᴴ)),
    mulVec_mulVec (jdResidual A μ u) (V * Vᴴ) (V₃ * Binv.toBlocks₂₂ * V₃ᴴ),
    hlhs, hrhs, zero_mulVec, sub_zero]

/-- **Theorem 3.1 (Eq. (3.4))**: under the unitary block decomposition `V = [u, V₂]` and
`U_bot = [V₂, V₃]`, if the Jacobi–Davidson correction equation has a unique solution `v`, then
`v ∉ LinearMap.range V.mulVecLin` iff
`jdResidual A μ u ∉ LinearMap.ker (V₃ * B₂₂ * V₃ᴴ).mulVecLin`. -/
theorem jd_notMem_range_iff_notMem_ker_block {A : Matrix n n 𝕜} {u v : n → 𝕜} {μ : 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hRitz : IsRitzPair A (fromCols (replicateCol (Fin 1) u) V₂) μ u)
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (huniq : ∃! w : n → 𝕜, IsJDCorrectionSol A μ u w)
    (hv : IsJDCorrectionSol A μ u v) :
    let V := fromCols (replicateCol (Fin 1) u) V₂
    let B₂₂ := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹.toBlocks₂₂
    v ∉ LinearMap.range V.mulVecLin ↔
      jdResidual A μ u ∉ LinearMap.ker (V₃ * B₂₂ * V₃ᴴ).mulVecLin := by
  dsimp only
  let V := fromCols (replicateCol (Fin 1) u) V₂
  let Binv := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹
  have hv_eq := jd_block_sol_setup hRitz hU huniq hv
  have hproj := jd_proj_sol_block_eq hRitz hU huniq hv
  dsimp only at hv_eq hproj
  have hsub : v - (V * Vᴴ) *ᵥ v = -((V₃ * Binv.toBlocks₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u) := by
    dsimp only [V, Binv]
    rw [hproj, hv_eq, sub_sub_cancel_left]
  have hV_cols : V.IsUnitaryCols := (isRitzPair_iff.mp hRitz).1
  rw [← isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff hV_cols v, eq_comm, ← sub_eq_zero,
    hsub, LinearMap.mem_ker, mulVecLin_apply, neg_eq_zero]

/-- Vector form of Theorem 3.1 (Eq. (3.4)): `v ∉ LinearMap.range V.mulVecLin` iff
`(V₃ * B₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u ≠ 0`. -/
theorem jd_notMem_range_iff_block_mulVec_ne_zero {A : Matrix n n 𝕜} {u v : n → 𝕜} {μ : 𝕜}
    {V₂ : Matrix n m₂ 𝕜} {V₃ : Matrix n m₃ 𝕜}
    (hRitz : IsRitzPair A (fromCols (replicateCol (Fin 1) u) V₂) μ u)
    (hU : IsUnitaryCompl (replicateCol (Fin 1) u) (fromCols V₂ V₃))
    (huniq : ∃! w : n → 𝕜, IsJDCorrectionSol A μ u w)
    (hv : IsJDCorrectionSol A μ u v) :
    let V := fromCols (replicateCol (Fin 1) u) V₂
    let B₂₂ := ((fromCols V₂ V₃)ᴴ * (A - μ • 1) * fromCols V₂ V₃)⁻¹.toBlocks₂₂
    v ∉ LinearMap.range V.mulVecLin ↔ (V₃ * B₂₂ * V₃ᴴ) *ᵥ jdResidual A μ u ≠ 0 := by
  dsimp only
  simpa only [LinearMap.mem_ker, mulVecLin_apply] using
    jd_notMem_range_iff_notMem_ker_block hRitz hU huniq hv

end BlockCriterion

end Papers.arxiv_1510_01073
