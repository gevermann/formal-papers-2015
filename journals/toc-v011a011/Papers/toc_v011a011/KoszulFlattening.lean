module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Landsberg and Giorgio Ottaviani,
   "New Lower Bounds for the Border Rank of Matrix Multiplication", toc-v011a011, DOI:
   https://doi.org/10.4086/toc.2015.v011a011. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.toc_v011a011.Defs
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Monoid

/-!
# Koszul flattenings, Theorem 2.1, Proposition 2.3, and Lemma 3.1

This module establishes the border rank lower-bound framework of Section 2 and Lemma 3.1 of
J. M. Landsberg and G. Ottaviani, *New Lower Bounds for the Border Rank of Matrix
Multiplication* (Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a011`).

## Main results

* `Papers.toc_v011a011.finrank_range_le_of_weakTendsto`: rank of a linear family of linear
  maps is lower semicontinuous under weak sequential convergence over `ℂ`.
* `Papers.toc_v011a011.finrank_range_flatteningB_le_borderRank` (and `flatteningA`,
  `flatteningC`): the naive flattening bounds $\underline{\mathbf{R}}(T) \ge \mathrm{rank}(T_B)$.
* `Papers.toc_v011a011.finrank_range_koszulFlattening_pureTensor_eq`: for a rank-one tensor
  $a \otimes b \otimes c$, $\mathrm{rank}((a \otimes b \otimes c)_A^{\wedge p}) = \binom{a-1}{p}$.
* `Papers.toc_v011a011.theorem_2_1_mul` and `Papers.toc_v011a011.theorem_2_1`:
  **Theorem 2.1**, $\underline{\mathbf{R}}(T) \ge \mathrm{rank}(T_A^{\wedge p}) / \binom{a-1}{p}$,
  together with Strassen's $p = 1$ equations (`strassen_borderRank_bound`).
* `Papers.toc_v011a011.proposition_2_3_minors` and
  `Papers.toc_v011a011.proposition_2_3_asymptotics`: **Proposition 2.3**, showing that the
  $(r\binom{a-1}{p}+1)$-minors of $T_A^{\wedge p}$ are homogeneous polynomials of degree
  $r\binom{a-1}{p}+1$ vanishing on border rank $\le r$, and deriving the Stirling asymptotic
  $\sqrt{2/\pi}\, 2^a b / \sqrt{a-1}$ when $r = 2b$ and $p = \lceil a/2 \rceil - 1$.
* `Papers.toc_v011a011.lemma_3_1_rank` and `Papers.toc_v011a011.lemma_3_1_borderRank`:
  **Lemma 3.1**, monotonicity of tensor rank and border rank under linear projections
  $\pi : A \to A'$ along a direct-sum decomposition $A = A' \oplus A''$.
-/

public section

open scoped TensorProduct Topology Matrix
open Filter Asymptotics

namespace Papers.toc_v011a011

section LinearRankClosedness

variable {V M N : Type*}
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- Subadditivity of `Module.finrank` of the range of a sum of linear maps. -/
theorem finrank_range_add_le [FiniteDimensional ℂ N] (f g : M →ₗ[ℂ] N) :
    Module.finrank ℂ (LinearMap.range (f + g)) ≤
      Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.range g) := by
  have hle : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc Module.finrank ℂ (LinearMap.range (f + g))
      ≤ Module.finrank ℂ (LinearMap.range f ⊔ LinearMap.range g : Submodule ℂ N) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.range g) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
        omega

/-- Helper: `finrank` of the range of the zero linear map is `0`. -/
private theorem finrank_range_zero :
    Module.finrank ℂ (LinearMap.range (0 : M →ₗ[ℂ] N)) = 0 := by
  have hbot : LinearMap.range (0 : M →ₗ[ℂ] N) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr (by rintro _ ⟨_, rfl⟩; rfl)
  rw [hbot, finrank_bot]

/-- Helper: `finrank` of the span of a single vector is at most `1`. -/
private theorem finrank_span_singleton_le_one (v : N) :
    Module.finrank ℂ (Submodule.span ℂ ({v} : Set N)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

/-- Helper: tensor product of two finite-dimensional complex spaces is finite-dimensional. -/
private theorem finiteDimensional_tprod [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] :
    FiniteDimensional ℂ (M ⊗[ℂ] N) :=
  Module.Finite.of_basis ((Module.finBasis ℂ M).tensorProduct (Module.finBasis ℂ N))

/-- Subadditivity of `Module.finrank` of the range of a finite sum of linear maps. -/
theorem finrank_range_sum_le [FiniteDimensional ℂ N] {ι : Type*} (s : Finset ι)
    (f : ι → M →ₗ[ℂ] N) :
    Module.finrank ℂ (LinearMap.range (∑ i ∈ s, f i)) ≤
      ∑ i ∈ s, Module.finrank ℂ (LinearMap.range (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, finrank_range_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (finrank_range_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- The matrix rank of `LinearMap.toMatrix bM bN f` equals
`Module.finrank ℂ (LinearMap.range f)`. -/
theorem rank_toMatrix_eq_finrank_range {ιM ιN : Type*} [Fintype ιM] [DecidableEq ιM]
    [Finite ιN]
    (bM : Module.Basis ιM ℂ M) (bN : Module.Basis ιN ℂ N) (f : M →ₗ[ℂ] N) :
    (LinearMap.toMatrix bM bN f).rank = Module.finrank ℂ (LinearMap.range f) := by
  classical
  have := Fintype.ofFinite ιN
  rw [Matrix.rank]
  have hcomp : (LinearMap.toMatrix bM bN f).mulVecLin =
      bN.equivFun.toLinearMap.comp (f.comp bM.equivFun.symm.toLinearMap) := by
    ext j i
    simp [LinearMap.toMatrix_apply]
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range (bM.equivFun.symm), Submodule.map_top, LinearMap.range_eq_map,
    LinearEquiv.finrank_map_eq]

/-- A matrix over a field has rank at most `s` if and only if every `(s + 1) × (s + 1)` minor
vanishes. -/
theorem matrix_rank_le_iff_forall_det_submatrix_eq_zero {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℂ) (s : ℕ) :
    A.rank ≤ s ↔
      ∀ (r : Fin (s + 1) ↪ m) (c : Fin (s + 1) ↪ n), (A.submatrix r c).det = 0 := by
  classical
  have := Fintype.ofFinite m
  constructor
  · intro hA r c
    by_contra hdet
    have hunit : IsUnit (A.submatrix r c) :=
      (Matrix.isUnit_iff_isUnit_det (A.submatrix r c)).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hcard : (A.submatrix r c).rank = s + 1 := by
      have hsurj : Function.Surjective (A.submatrix r c).mulVecLin := by
        intro y
        obtain ⟨B, hB⟩ := hunit
        refine ⟨(B⁻¹ : (Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ)ˣ).val *ᵥ y, ?_⟩
        change (A.submatrix r c) *ᵥ ((B⁻¹ : _).val *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← hB, Units.mul_inv, Matrix.one_mulVec]
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hfac : (A.submatrix r c).mulVecLin =
        (LinearMap.funLeft ℂ ℂ r).comp
          (A.mulVecLin.comp
            ({ toFun := fun v j ↦ ∑ k : Fin (s + 1), if c k = j then v k else 0
               map_add' := fun v₁ v₂ ↦ by
                 funext j; simp [Finset.sum_add_distrib, ite_add_zero]
               map_smul' := fun z v ↦ by
                 funext j
                 simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
                   mul_ite, mul_zero] } : (Fin (s + 1) → ℂ) →ₗ[ℂ] (n → ℂ))) := by
      apply LinearMap.ext; intro v; funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        LinearMap.comp_apply, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (c k)]
      simp
    have hle : (A.submatrix r c).rank ≤ A.rank := by
      rw [Matrix.rank, Matrix.rank, hfac, LinearMap.range_comp, LinearMap.range_comp]
      refine (Submodule.finrank_map_le _ _).trans ?_
      rw [LinearMap.range_eq_map A.mulVecLin]
      exact Submodule.finrank_mono (Submodule.map_mono le_top)
    omega
  · intro hminors
    by_contra hlt
    push Not at hlt
    -- Pick `s + 1` linearly independent columns of `A`.
    have hspan_col :
        Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j : n ↦ fun i : m ↦ A i j))) =
        A.rank := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
      rfl
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
      exists_linearIndependent ℂ (Set.range (fun j : n ↦ fun i : m ↦ A i j))
    have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
    have hI_card : s + 1 ≤ hI_fin.toFinset.card := by
      have hfr : Module.finrank ℂ (Submodule.span ℂ I) = hI_fin.toFinset.card := by
        have : Fintype I := hI_fin.fintype
        conv_lhs => rw [← Subtype.range_coe (s := I)]
        rw [finrank_span_eq_card hI_li, Set.Finite.card_toFinset]
      rw [← hfr, hI_span, hspan_col]
      exact hlt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hI_card
    let eS : Fin (s + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    have hchoose : ∀ k : Fin (s + 1), ∃ j : n, (fun i : m ↦ A i j) = (eS k).1 := fun k ↦
      hI_sub (hI_fin.mem_toFinset.mp (hS_sub (eS k).2))
    choose cfun hcfun using hchoose
    have hc_inj : Function.Injective cfun := by
      intro k₁ k₂ h
      have h1 : (eS k₁).1 = (eS k₂).1 := by rw [← hcfun k₁, ← hcfun k₂, h]
      exact eS.injective (Subtype.ext h1)
    let c : Fin (s + 1) ↪ n := ⟨cfun, hc_inj⟩
    have hc_li : LinearIndependent ℂ (fun k : Fin (s + 1) ↦ fun i : m ↦ A i (c k)) := by
      have h1 : (fun k : Fin (s + 1) ↦ fun i : m ↦ A i (c k)) =
          (fun x : I ↦ (x : m → ℂ)) ∘
            (fun k ↦ ⟨(eS k).1, hI_fin.mem_toFinset.mp (hS_sub (eS k).2)⟩) := by
        funext k; exact hcfun k
      rw [h1]
      exact hI_li.comp _
        (fun k₁ k₂ h ↦ eS.injective (Subtype.ext (congrArg (Subtype.val : I → m → ℂ) h)))
    -- The submatrix `B = A.submatrix id c` has rank `s + 1`, hence so does `Bᵀ`.
    let B : Matrix m (Fin (s + 1)) ℂ := A.submatrix id c
    have hB_rank : B.rank = s + 1 := by
      have hcol : B.col = fun k i ↦ A i (c k) := by funext k i; rfl
      rw [Matrix.rank, Matrix.range_mulVecLin, hcol, finrank_span_eq_card hc_li, Fintype.card_fin]
    have hBT_rank : Bᵀ.rank = s + 1 := by
      rw [Matrix.rank_transpose, hB_rank]
    -- Pick `s + 1` linearly independent rows of `B` (= columns of `Bᵀ`).
    obtain ⟨J, hJ_sub, hJ_span, hJ_li⟩ :=
      exists_linearIndependent ℂ (Set.range (fun i : m ↦ fun k : Fin (s + 1) ↦ B i k))
    have hJ_fin : J.Finite := (Set.finite_range _).subset hJ_sub
    have hJ_card : s + 1 ≤ hJ_fin.toFinset.card := by
      have hfr : Module.finrank ℂ (Submodule.span ℂ J) = hJ_fin.toFinset.card := by
        have : Fintype J := hJ_fin.fintype
        conv_lhs => rw [← Subtype.range_coe (s := J)]
        rw [finrank_span_eq_card hJ_li, Set.Finite.card_toFinset]
      have hspan_row : Module.finrank ℂ
          (Submodule.span ℂ (Set.range (fun i : m ↦ fun k : Fin (s + 1) ↦ B i k))) = Bᵀ.rank := by
        rw [Matrix.rank, Matrix.range_mulVecLin]; rfl
      rw [← hfr, hJ_span, hspan_row, hBT_rank]
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hJ_card
    let eT : Fin (s + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    have hchooseR : ∀ k : Fin (s + 1), ∃ i : m, (fun j : Fin (s + 1) ↦ B i j) = (eT k).1 :=
      fun k ↦ hJ_sub (hJ_fin.mem_toFinset.mp (hT_sub (eT k).2))
    choose rfun hrfun using hchooseR
    have hr_inj : Function.Injective rfun := by
      intro k₁ k₂ h
      have h1 : (eT k₁).1 = (eT k₂).1 := by rw [← hrfun k₁, ← hrfun k₂, h]
      exact eT.injective (Subtype.ext h1)
    let r : Fin (s + 1) ↪ m := ⟨rfun, hr_inj⟩
    have hr_li : LinearIndependent ℂ (fun k : Fin (s + 1) ↦ (A.submatrix r c) k) := by
      have h1 : (fun k : Fin (s + 1) ↦ (A.submatrix r c) k) =
          (fun x : J ↦ (x : Fin (s + 1) → ℂ)) ∘
            (fun k ↦ ⟨(eT k).1, hJ_fin.mem_toFinset.mp (hT_sub (eT k).2)⟩) := by
        funext k; exact hrfun k
      rw [h1]
      exact hJ_li.comp _
        (fun k₁ k₂ h ↦ eT.injective (Subtype.ext (congrArg (Subtype.val : J → _) h)))
    -- Square matrix with linearly independent rows has nonzero determinant.
    have hinj : Function.Injective (A.submatrix r c)ᵀ.mulVecLin := by
      intro v w hvw
      have hsub : (A.submatrix r c)ᵀ *ᵥ (v - w) = 0 := by
        rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
      have hlin : ∑ k, (v - w) k • (A.submatrix r c) k = 0 := by
        ext j
        simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using congrFun hsub j
      have hv0 := Fintype.linearIndependent_iff.mp hr_li (v - w) hlin
      ext k; exact sub_eq_zero.mp (hv0 k)
    have hbij : Function.Bijective (A.submatrix r c)ᵀ.mulVecLin :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hunitT : IsUnit (A.submatrix r c)ᵀ := by
      let e := LinearEquiv.ofBijective (A.submatrix r c)ᵀ.mulVecLin hbij
      have hinv : (A.submatrix r c)ᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        apply LinearMap.ext; intro v
        exact e.apply_symm_apply v
      have hinv' : LinearMap.toMatrix' e.symm.toLinearMap * (A.submatrix r c)ᵀ = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        apply LinearMap.ext; intro v
        exact e.symm_apply_apply v
      exact ⟨⟨(A.submatrix r c)ᵀ, LinearMap.toMatrix' e.symm.toLinearMap, hinv, hinv'⟩, rfl⟩
    have hdet_ne : (A.submatrix r c).det ≠ 0 := by
      rw [← Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunitT)
    exact hdet_ne (hminors r c)

/-- Lower semicontinuity of linear-map rank under weak sequential convergence over `ℂ`. -/
theorem finrank_range_le_of_weakTendsto [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (L : V →ₗ[ℂ] (M →ₗ[ℂ] N)) {f : ℕ → V} {v : V} {s : ℕ}
    (hlim : WeakTendsto f v)
    (hrank : ∀ k, Module.finrank ℂ (LinearMap.range (L (f k))) ≤ s) :
    Module.finrank ℂ (LinearMap.range (L v)) ≤ s := by
  let bM := Module.finBasis ℂ M
  let bN := Module.finBasis ℂ N
  rw [← rank_toMatrix_eq_finrank_range bM bN, matrix_rank_le_iff_forall_det_submatrix_eq_zero]
  intro r c
  have hentry : ∀ i j : Fin (s + 1),
      Tendsto (fun k ↦ (LinearMap.toMatrix bM bN (L (f k))).submatrix r c i j) atTop
        (𝓝 ((LinearMap.toMatrix bM bN (L v)).submatrix r c i j)) := by
    intro i j
    let φ : Module.Dual ℂ V :=
      { toFun := fun x ↦ LinearMap.toMatrix bM bN (L x) (r i) (c j)
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun z x ↦ by simp [map_smul] }
    exact hlim φ
  have hdet_lim : Tendsto (fun k ↦ ((LinearMap.toMatrix bM bN (L (f k))).submatrix r c).det)
      atTop (𝓝 (((LinearMap.toMatrix bM bN (L v)).submatrix r c).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    exact (tendsto_finsetProd _ fun i _ ↦ hentry (σ i) i).const_smul _
  have hzero : ∀ k, ((LinearMap.toMatrix bM bN (L (f k))).submatrix r c).det = 0 := fun k ↦
    (matrix_rank_le_iff_forall_det_submatrix_eq_zero _ s).mp
      ((rank_toMatrix_eq_finrank_range bM bN (L (f k))).symm ▸ hrank k) r c
  have hconst : Tendsto (fun k ↦ ((LinearMap.toMatrix bM bN (L (f k))).submatrix r c).det)
      atTop (𝓝 (0 : ℂ)) := by
    simp only [hzero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hdet_lim hconst

end LinearRankClosedness

section NaiveFlattenings

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- Naive flattening bound for $T_B : B^* \to A \otimes C$:
$\mathrm{rank}(T_B) \le \underline{\mathbf{R}}(T)$. -/
theorem finrank_range_flatteningB_le_borderRank (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    Module.finrank ℂ (LinearMap.range (flatteningB T)) ≤ borderRank T := by
  have := finiteDimensional_tprod (M := A) (N := C)
  obtain ⟨f, hf, hlim⟩ := borderRank_le_iff.mp (le_refl (borderRank T))
  refine finrank_range_le_of_weakTendsto flatteningB hlim fun k ↦ ?_
  obtain ⟨a, b, c, hfk⟩ := hf k
  rw [hfk, map_sum]
  calc Module.finrank ℂ (LinearMap.range (∑ i, flatteningB (pureTensor (a i) (b i) (c i))))
      ≤ ∑ i : Fin (borderRank T),
          Module.finrank ℂ (LinearMap.range (flatteningB (pureTensor (a i) (b i) (c i)))) :=
        finrank_range_sum_le _ _
    _ ≤ ∑ _i : Fin (borderRank T), 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : LinearMap.range (flatteningB (pureTensor (a i) (b i) (c i))) ≤
            Submodule.span ℂ {a i ⊗ₜ[ℂ] c i} := by
          rintro _ ⟨β, rfl⟩
          rw [flatteningB_pureTensor]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one _)
    _ = borderRank T := by simp

/-- Naive flattening bound for $T_A : A^* \to B \otimes C$:
$\mathrm{rank}(T_A) \le \underline{\mathbf{R}}(T)$. -/
theorem finrank_range_flatteningA_le_borderRank (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    Module.finrank ℂ (LinearMap.range (flatteningA T)) ≤ borderRank T := by
  have := finiteDimensional_tprod (M := B) (N := C)
  obtain ⟨f, hf, hlim⟩ := borderRank_le_iff.mp (le_refl (borderRank T))
  refine finrank_range_le_of_weakTendsto flatteningA hlim fun k ↦ ?_
  obtain ⟨a, b, c, hfk⟩ := hf k
  rw [hfk, map_sum]
  calc Module.finrank ℂ (LinearMap.range (∑ i, flatteningA (pureTensor (a i) (b i) (c i))))
      ≤ ∑ i : Fin (borderRank T),
          Module.finrank ℂ (LinearMap.range (flatteningA (pureTensor (a i) (b i) (c i)))) :=
        finrank_range_sum_le _ _
    _ ≤ ∑ _i : Fin (borderRank T), 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : LinearMap.range (flatteningA (pureTensor (a i) (b i) (c i))) ≤
            Submodule.span ℂ {b i ⊗ₜ[ℂ] c i} := by
          rintro _ ⟨α, rfl⟩
          rw [flatteningA_pureTensor]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one _)
    _ = borderRank T := by simp

/-- Naive flattening bound for $T_C : C^* \to A \otimes B$:
$\mathrm{rank}(T_C) \le \underline{\mathbf{R}}(T)$. -/
theorem finrank_range_flatteningC_le_borderRank (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    Module.finrank ℂ (LinearMap.range (flatteningC T)) ≤ borderRank T := by
  have := finiteDimensional_tprod (M := A) (N := B)
  obtain ⟨f, hf, hlim⟩ := borderRank_le_iff.mp (le_refl (borderRank T))
  refine finrank_range_le_of_weakTendsto flatteningC hlim fun k ↦ ?_
  obtain ⟨a, b, c, hfk⟩ := hf k
  rw [hfk, map_sum]
  calc Module.finrank ℂ (LinearMap.range (∑ i, flatteningC (pureTensor (a i) (b i) (c i))))
      ≤ ∑ i : Fin (borderRank T),
          Module.finrank ℂ (LinearMap.range (flatteningC (pureTensor (a i) (b i) (c i)))) :=
        finrank_range_sum_le _ _
    _ ≤ ∑ _i : Fin (borderRank T), 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : LinearMap.range (flatteningC (pureTensor (a i) (b i) (c i))) ≤
            Submodule.span ℂ {a i ⊗ₜ[ℂ] b i} := by
          rintro _ ⟨γ, rfl⟩
          rw [flatteningC_pureTensor]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one _)
    _ = borderRank T := by simp

end NaiveFlattenings

section KoszulRankOne

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- For a nonzero vector `a : A`, wedging on the right with `a` maps `⋀^p A` onto a subspace of
`⋀^(p + 1) A` of dimension `((finrank ℂ A) - 1).choose p`. -/
theorem finrank_range_wedgeRight_eq (p : ℕ) {a : A} (ha : a ≠ 0) :
    Module.finrank ℂ (LinearMap.range ((wedgeRight (A := A) p).flip a)) =
      (Module.finrank ℂ A - 1).choose p := by
  classical
  -- Extend `a` to a basis `bA : Basis (Fin (d + 1)) ℂ A` with `bA 0 = a`.
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({a} : Set A))
  have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({a} : Set A)) = 1 :=
    finrank_span_singleton ha
  have hdim_sum : Module.finrank ℂ (Submodule.span ℂ ({a} : Set A)) + Module.finrank ℂ H =
      Module.finrank ℂ A := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ ({a} : Set A)) H
    rw [hH.sup_eq_top, hH.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  set d := Module.finrank ℂ H with hd_def
  have hfinA : Module.finrank ℂ A = d + 1 := by omega
  let bH := Module.finBasis ℂ H
  let v : Fin (d + 1) → A := Fin.cases a (fun i ↦ (bH (finCongr rfl i) : A))
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    have ha_mem : g 0 • a ∈ Submodule.span ℂ ({a} : Set A) :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hH_mem : (∑ i : Fin d, g i.succ • (bH i : A)) ∈ H :=
      Submodule.sum_mem H fun i _ ↦ Submodule.smul_mem H _ (bH i).2
    have hneg : g 0 • a ∈ H := by
      have : g 0 • a = -(∑ i : Fin d, g i.succ • (bH i : A)) := eq_neg_of_add_eq_zero_left hg
      rw [this]
      exact H.neg_mem hH_mem
    have h0 : g 0 • a = 0 := by
      have hmem : g 0 • a ∈ Submodule.span ℂ ({a} : Set A) ⊓ H := ⟨ha_mem, hneg⟩
      rwa [hH.inf_eq_bot, Submodule.mem_bot] at hmem
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right ha
    have hsum0 : ∑ i : Fin d, g i.succ • bH i = 0 := by
      apply Subtype.ext
      simpa [hg0, v] using hg
    have hgs : ∀ i : Fin d, g i.succ = 0 :=
      Fintype.linearIndependent_iff.mp bH.linearIndependent (fun i ↦ g i.succ) hsum0
    intro j
    refine Fin.cases hg0 hgs j
  let bA : Module.Basis (Fin (d + 1)) ℂ A :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hfinA])
  have hbA0 : bA 0 = a := by simp [bA, v]
  -- Compute the action of `wedgeRight p · a` on the exterior-power basis `bA.exteriorPower p`.
  let S : Set (Set.powersetCard (Fin (d + 1)) (p + 1)) := {t | (0 : Fin (d + 1)) ∈ t.1}
  let σ : Equiv.Perm (Fin (p + 1)) :=
    { toFun := Fin.lastCases 0 Fin.succ
      invFun := Fin.cases (Fin.last p) Fin.castSucc
      left_inv := Fin.lastCases (by simp) (fun j ↦ by simp)
      right_inv := Fin.cases (by simp) (fun j ↦ by simp) }
  have hcons : ∀ (s : Set.powersetCard (Fin (d + 1)) p) (h0 : (0 : Fin (d + 1)) ∉ s.1)
      (t : Set.powersetCard (Fin (d + 1)) (p + 1)) (ht : t.1 = insert 0 s.1),
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm t) =
        Fin.cons (0 : Fin (d + 1)) ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) := by
    intro s h0 t ht
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    let f : Fin (p + 1) ↪o Fin (d + 1) :=
      OrderEmbedding.ofStrictMono (Fin.cons (0 : Fin (d + 1)) (⇑e)) (by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hne : e j' ≠ 0 := fun h ↦
              h0 ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s 0).mp ⟨j', h⟩)
            exact Fin.pos_of_ne_zero hne
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j' =>
            simp only [Fin.cons_succ]
            exact e.strictMono (Fin.succ_lt_succ_iff.mp hij))
    have hfeq : f = Set.powersetCard.ofFinEmbEquiv.symm t := by
      apply Set.powersetCard.ofFinEmbEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      ext x
      change x ∈ Set.powersetCard.ofFinEmbEquiv f ↔ x ∈ t.1
      rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, ht, Finset.mem_insert]
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i' =>
          exact Or.inr ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i', rfl⟩)
      · rintro (rfl | hx)
        · exact ⟨0, rfl⟩
        · obtain ⟨i', rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
          exact ⟨i'.succ, rfl⟩
    exact congrArg DFunLike.coe hfeq.symm
  have hwedge_notMem : ∀ (s : Set.powersetCard (Fin (d + 1)) p) (h0 : (0 : Fin (d + 1)) ∉ s.1)
      (t : Set.powersetCard (Fin (d + 1)) (p + 1)) (ht : t.1 = insert 0 s.1),
      ((wedgeRight (A := A) p).flip a) (bA.exteriorPower p s) =
        (Equiv.Perm.sign σ : ℤ) • bA.exteriorPower (p + 1) t := by
    intro s h0 t ht
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    let et := Set.powersetCard.ofFinEmbEquiv.symm t
    have het : ⇑et = Fin.cons (0 : Fin (d + 1)) (⇑e) := hcons s h0 t ht
    have hcomp : Fin.snoc (bA ∘ ⇑e) (bA 0) = (bA ∘ ⇑et) ∘ σ := by
      funext i
      simp only [Function.comp_apply, het]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [σ]
    change wedgeRight p (bA.exteriorPower p s) a = _
    rw [← hbA0, exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeRight_ιMulti,
      hcomp, (exteriorPower.ιMulti ℂ (p + 1)).map_perm, Units.smul_def,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hrange : LinearMap.range ((wedgeRight (A := A) p).flip a) =
      Submodule.span ℂ (bA.exteriorPower (p + 1) '' S) := by
    rw [← Submodule.map_top, ← (bA.exteriorPower p).span_eq, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      by_cases h0 : (0 : Fin (d + 1)) ∈ s.1
      · -- `0` already appears in `s`, so the appended tuple repeats `bA 0` and vanishes.
        change wedgeRight p (bA.exteriorPower p s) a ∈
          Submodule.span ℂ (bA.exteriorPower (p + 1) '' S)
        rw [← hbA0, exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeRight_ιMulti]
        let e := Set.powersetCard.ofFinEmbEquiv.symm s
        have hp_pos : 0 < p := by
          have : 0 < s.1.card := Finset.card_pos.mpr ⟨0, h0⟩
          have hs_card : s.1.card = p := s.2
          omega
        have he0 : e ⟨0, hp_pos⟩ = 0 := by
          obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s 0).mpr h0
          have hle : e ⟨0, hp_pos⟩ ≤ e j := e.monotone (Nat.zero_le j.val)
          rw [hj] at hle
          exact le_antisymm hle (Fin.zero_le _)
        have hzero : exteriorPower.ιMulti ℂ (p + 1)
            (Fin.snoc (bA ∘ ⇑e) (bA 0)) = 0 := by
          apply AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti ℂ (p + 1))
            (i := ⟨0, Nat.lt_succ_of_lt hp_pos⟩) (j := Fin.last p)
          · simp only [Fin.snoc, hp_pos, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
              Function.comp_apply, cast_eq]
            exact congrArg bA he0
          · intro h; have := congrArg Fin.val h; simp at this; omega
        rw [hzero]
        exact Submodule.zero_mem _
      · -- `0 ∉ s`, so inserting `0` gives a `(p + 1)`-subset `t ∈ S`, up to a sign.
        have ht_mem : insert (0 : Fin (d + 1)) s.1 ∈ Set.powersetCard (Fin (d + 1)) (p + 1) := by
          change (insert (0 : Fin (d + 1)) s.1).card = p + 1
          rw [Finset.card_insert_of_notMem h0, s.2]
        let t : Set.powersetCard (Fin (d + 1)) (p + 1) := ⟨insert 0 s.1, ht_mem⟩
        rw [hwedge_notMem s h0 t rfl]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨t, Finset.mem_insert_self 0 s.1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, ht0, rfl⟩
      -- Remove `0` from `t` to obtain `s` of size `p` with `0 ∉ s`.
      have hs_mem : t.1.erase 0 ∈ Set.powersetCard (Fin (d + 1)) p := by
        change (t.1.erase 0).card = p
        rw [Finset.card_erase_of_mem ht0, t.2]
        omega
      let s : Set.powersetCard (Fin (d + 1)) p := ⟨t.1.erase 0, hs_mem⟩
      have h0s : (0 : Fin (d + 1)) ∉ s.1 := Finset.notMem_erase 0 t.1
      have hts : t.1 = insert (0 : Fin (d + 1)) s.1 := (Finset.insert_erase ht0).symm
      have himg := hwedge_notMem s h0s t hts
      have hsq : ((Equiv.Perm.sign σ : ℤ) • ((Equiv.Perm.sign σ : ℤ) •
          bA.exteriorPower (p + 1) t)) = bA.exteriorPower (p + 1) t := by
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      rw [← hsq, ← himg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨bA.exteriorPower p s, ⟨s, rfl⟩, rfl⟩)
  -- Compute the dimension of the span of `{bA.exteriorPower (p + 1) t | t ∈ S}`.
  rw [hrange, hfinA, Nat.add_sub_cancel]
  have hliS : LinearIndependent ℂ (fun t : S ↦ bA.exteriorPower (p + 1) t.1) :=
    (bA.exteriorPower (p + 1)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange_eq : bA.exteriorPower (p + 1) '' S =
      Set.range (fun t : S ↦ bA.exteriorPower (p + 1) t.1) := by
    ext x; simp
  rw [hrange_eq, finrank_span_eq_card hliS]
  -- Count `S ≃ Finset.powersetCard p (Finset.univ.erase 0)`.
  let eqv : S ≃ {u : Finset (Fin (d + 1)) // u ∈ Finset.powersetCard p (Finset.univ.erase 0)} :=
    { toFun := fun t ↦
        ⟨t.1.1.erase 0, by
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
            ?_⟩
          rw [Finset.card_erase_of_mem t.2, t.1.2]
          omega⟩
      invFun := fun u ↦
        ⟨⟨insert 0 u.1, by
          change (insert 0 u.1).card = p + 1
          have hu := Finset.mem_powersetCard.mp u.2
          have h0u : (0 : Fin (d + 1)) ∉ u.1 := fun h ↦
            (Finset.mem_erase.mp (hu.1 h)).1 rfl
          rw [Finset.card_insert_of_notMem h0u, hu.2]⟩,
          Finset.mem_insert_self 0 u.1⟩
      left_inv := fun t ↦ Subtype.ext (Subtype.ext (Finset.insert_erase t.2))
      right_inv := fun u ↦ by
        apply Subtype.ext
        have hu := Finset.mem_powersetCard.mp u.2
        have h0u : (0 : Fin (d + 1)) ∉ u.1 := fun h ↦ (Finset.mem_erase.mp (hu.1 h)).1 rfl
        exact Finset.erase_insert h0u }
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.add_sub_cancel]

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
/-- For a rank-one tensor $a \otimes b \otimes c$ ($a \ne 0, b \ne 0, c \ne 0$), the Koszul
flattening $(a \otimes b \otimes c)_A^{\wedge p}$ has exact rank $\binom{\dim A - 1}{p}$. -/
theorem finrank_range_koszulFlattening_pureTensor_eq (p : ℕ) {a : A} {b : B} {c : C}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Module.finrank ℂ (LinearMap.range (koszulFlattening p (pureTensor a b c))) =
      (Module.finrank ℂ A - 1).choose p := by
  have hβ_ex : ∃ β : Module.Dual ℂ B, β b ≠ 0 := by
    by_contra! H; exact hb ((Module.forall_dual_apply_eq_zero_iff ℂ b).mp H)
  have hγ_ex : ∃ γ : Module.Dual ℂ C, γ c ≠ 0 := by
    by_contra! H; exact hc ((Module.forall_dual_apply_eq_zero_iff ℂ c).mp H)
  obtain ⟨β₁, hβ₁⟩ := hβ_ex
  obtain ⟨γ₁, hγ₁⟩ := hγ_ex
  let β₀ : Module.Dual ℂ B := (β₁ b)⁻¹ • β₁
  let γ₀ : Module.Dual ℂ C := (γ₁ c)⁻¹ • γ₁
  have hβ₀ : β₀ b = 1 := by simp [β₀, inv_mul_cancel₀ hβ₁]
  have hγ₀ : γ₀ c = 1 := by simp [γ₀, inv_mul_cancel₀ hγ₁]
  -- The map `x ↦ x ⊗ₜ c` is injective because `γ₀ c = 1`.
  let ιc : ⋀[ℂ]^(p + 1) A →ₗ[ℂ] (⋀[ℂ]^(p + 1) A ⊗[ℂ] C) :=
    (TensorProduct.mk ℂ (⋀[ℂ]^(p + 1) A) C).flip c
  have hιc_inj : Function.Injective ιc := by
    intro x y hxy
    have h := congrArg
      ((TensorProduct.rid ℂ (⋀[ℂ]^(p + 1) A)).toLinearMap ∘ₗ γ₀.lTensor (⋀[ℂ]^(p + 1) A)) hxy
    simpa [ιc, hγ₀] using h
  have hrange : LinearMap.range (koszulFlattening p (pureTensor a b c)) =
      (LinearMap.range ((wedgeRight (A := A) p).flip a)).map ιc := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      refine TensorProduct.inductionOn u (fun β ω ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [koszulFlattening_pureTensor]
        exact ⟨β b • wedgeRight p ω a, ⟨β b • ω, by simp⟩, by simp [ιc, TensorProduct.smul_tmul']⟩
      · rw [map_add]; exact Submodule.add_mem _ hx hy
    · rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
      refine ⟨β₀ ⊗ₜ[ℂ] ω, ?_⟩
      simp [ιc, hβ₀]
  rw [hrange, (Submodule.equivMapOfInjective ιc hιc_inj _).finrank_eq.symm,
    finrank_range_wedgeRight_eq p ha]

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] in
/-- For every pure tensor $a \otimes b \otimes c$ (possibly zero), the rank of its Koszul
flattening is at most $\binom{\dim A - 1}{p}$. -/
theorem finrank_range_koszulFlattening_pureTensor_le (p : ℕ) (a : A) (b : B) (c : C) :
    Module.finrank ℂ (LinearMap.range (koszulFlattening p (pureTensor a b c))) ≤
      (Module.finrank ℂ A - 1).choose p := by
  by_cases ha : a = 0
  · subst ha; rw [pureTensor_zero_left, map_zero, finrank_range_zero]; exact Nat.zero_le _
  by_cases hb : b = 0
  · subst hb; rw [pureTensor_zero_mid, map_zero, finrank_range_zero]; exact Nat.zero_le _
  by_cases hc : c = 0
  · subst hc; rw [pureTensor_zero_right, map_zero, finrank_range_zero]; exact Nat.zero_le _
  exact (finrank_range_koszulFlattening_pureTensor_eq p ha hb hc).le

end KoszulRankOne

section Theorem21AndLemma31

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

omit [FiniteDimensional ℂ B] in
/-- Tensor-rank version of Theorem 2.1: if `T` has tensor rank at most `r`, then
$\mathrm{rank}(T_A^{\wedge p}) \le r \binom{\dim A - 1}{p}$. -/
theorem finrank_range_koszulFlattening_le_of_hasTensorRankLe (p : ℕ) {r : ℕ}
    {T : A ⊗[ℂ] B ⊗[ℂ] C} (hT : HasTensorRankLe r T) :
    Module.finrank ℂ (LinearMap.range (koszulFlattening p T)) ≤
      r * (Module.finrank ℂ A - 1).choose p := by
  have := finiteDimensional_tprod (M := ⋀[ℂ]^(p + 1) A) (N := C)
  obtain ⟨a, b, c, rfl⟩ := hT
  rw [map_sum]
  calc Module.finrank ℂ (LinearMap.range (∑ i, koszulFlattening p (pureTensor (a i) (b i) (c i))))
      ≤ ∑ i : Fin r,
          Module.finrank ℂ (LinearMap.range (koszulFlattening p (pureTensor (a i) (b i) (c i)))) :=
        finrank_range_sum_le _ _
    _ ≤ ∑ _i : Fin r, (Module.finrank ℂ A - 1).choose p :=
        Finset.sum_le_sum fun i _ ↦ finrank_range_koszulFlattening_pureTensor_le p (a i) (b i) (c i)
    _ = r * (Module.finrank ℂ A - 1).choose p := by simp

/-- Border-rank version of Theorem 2.1: if `T` has border rank at most `r`, then
$\mathrm{rank}(T_A^{\wedge p}) \le r \binom{\dim A - 1}{p}$. -/
theorem finrank_range_koszulFlattening_le_of_hasBorderRankLe (p : ℕ) {r : ℕ}
    {T : A ⊗[ℂ] B ⊗[ℂ] C} (hT : HasBorderRankLe r T) :
    Module.finrank ℂ (LinearMap.range (koszulFlattening p T)) ≤
      r * (Module.finrank ℂ A - 1).choose p := by
  have := finiteDimensional_tprod (M := Module.Dual ℂ B) (N := ⋀[ℂ]^p A)
  have := finiteDimensional_tprod (M := ⋀[ℂ]^(p + 1) A) (N := C)
  obtain ⟨f, hf, hlim⟩ := hT
  exact finrank_range_le_of_weakTendsto (koszulFlattening p) hlim fun k ↦
    finrank_range_koszulFlattening_le_of_hasTensorRankLe p (hf k)

/-- **Theorem 2.1 (multiplicative form)**: for every $T \in A \otimes B \otimes C$ and every
$p \in \mathbb{N}$,
$\mathrm{rank}(T_A^{\wedge p}) \le \underline{\mathbf{R}}(T) \binom{\dim A - 1}{p}$. -/
theorem theorem_2_1_mul (p : ℕ) (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    Module.finrank ℂ (LinearMap.range (koszulFlattening p T)) ≤
      borderRank T * (Module.finrank ℂ A - 1).choose p :=
  finrank_range_koszulFlattening_le_of_hasBorderRankLe p (borderRank_le_iff.mp le_rfl)

/-- **Theorem 2.1** (Landsberg–Ottaviani, `toc-v011a011`, §2.1): for every
$T \in A \otimes B \otimes C$ and $p < \dim A$,
$$
  \underline{\mathbf{R}}(T) \ge \frac{\mathrm{rank}(T_A^{\wedge p})}{\binom{\dim A - 1}{p}}.
$$ -/
theorem theorem_2_1 {p : ℕ} (hp : p < Module.finrank ℂ A) (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    (Module.finrank ℂ (LinearMap.range (koszulFlattening p T)) : ℝ) /
        ((Module.finrank ℂ A - 1).choose p : ℝ) ≤
      (borderRank T : ℝ) := by
  have hpos : (0 : ℝ) < ((Module.finrank ℂ A - 1).choose p : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : p ≤ Module.finrank ℂ A - 1)
  rw [div_le_iff₀ hpos]
  exact_mod_cast theorem_2_1_mul p T

/-- **Strassen's equations** ($p = 1$ specialization of Theorem 2.1, §2.1): for $\dim A \ge 2$,
$\underline{\mathbf{R}}(T) \ge \mathrm{rank}(T_A^{\wedge 1}) / (\dim A - 1)$. -/
theorem strassen_borderRank_bound (hA : 2 ≤ Module.finrank ℂ A) (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    (Module.finrank ℂ (LinearMap.range (koszulFlattening 1 T)) : ℝ) /
        ((Module.finrank ℂ A - 1 : ℕ) : ℝ) ≤
      (borderRank T : ℝ) := by
  simpa using theorem_2_1 (p := 1) (by omega) T

end Theorem21AndLemma31

section Lemma31

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- **Lemma 3.1 (tensor rank)** (Landsberg–Ottaviani, `toc-v011a011`, §3): if $A = A' \oplus A''$
and $\pi : A \to A'$ is the linear projection, then
$\mathbf{R}(T) \ge \mathbf{R}(\tilde{\pi}(T))$. -/
theorem lemma_3_1_rank {A' A'' : Submodule ℂ A} (hcompl : IsCompl A' A'')
    (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    tensorRank (mapA (A'.projectionOnto A'' hcompl) T) ≤ tensorRank T :=
  tensorRank_mapA_le _ T

/-- **Lemma 3.1 (border rank)** (Landsberg–Ottaviani, `toc-v011a011`, §3): if $A = A' \oplus A''$
and $\pi : A \to A'$ is the linear projection, then
$\underline{\mathbf{R}}(T) \ge \underline{\mathbf{R}}(\tilde{\pi}(T))$. -/
theorem lemma_3_1_borderRank {A' A'' : Submodule ℂ A} (hcompl : IsCompl A' A'')
    (T : A ⊗[ℂ] B ⊗[ℂ] C) :
    borderRank (mapA (A'.projectionOnto A'' hcompl) T) ≤ borderRank T :=
  borderRank_mapA_le _ T

end Lemma31

section Proposition23

variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- The polynomial giving a `k × k` minor of the matrix of `koszulFlattening p` in bases `bA`,
`bB`, `bC`, expressed in the coordinates of `A ⊗ B ⊗ C`. -/
noncomputable def koszulMinorPoly {ιA ιB ιC κ₁ κ₂ : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    (p k : ℕ)
    (bA : Module.Basis ιA ℂ A) (bB : Module.Basis ιB ℂ B) (bC : Module.Basis ιC ℂ C)
    (bDom : Module.Basis κ₁ ℂ (Module.Dual ℂ B ⊗[ℂ] ⋀[ℂ]^p A))
    (bCod : Module.Basis κ₂ ℂ (⋀[ℂ]^(p + 1) A ⊗[ℂ] C))
    (rowIdx : Fin k ↪ κ₂) (colIdx : Fin k ↪ κ₁) :
    MvPolynomial ((ιA × ιB) × ιC) ℂ :=
  (Matrix.of fun i j : Fin k ↦
    ∑ idx : (ιA × ιB) × ιC,
      MvPolynomial.C
        (LinearMap.toMatrix bDom bCod
          (koszulFlattening p (pureTensor (bA idx.1.1) (bB idx.1.2) (bC idx.2)))
          (rowIdx i) (colIdx j)) *
        MvPolynomial.X idx).det

/-- **Proposition 2.3 (minor equations and degree)** (Landsberg–Ottaviani, `toc-v011a011`, §2.1):
every `(r * (dim A - 1).choose p + 1)`-sized minor of $T_A^{\wedge p}$ is a homogeneous
polynomial of degree $r \binom{\dim A - 1}{p} + 1$ in the tensor coordinates that vanishes on
every tensor $T$ with $\underline{\mathbf{R}}(T) \le r$. -/
theorem proposition_2_3_minors {ιA ιB ιC κ₁ κ₂ : Type*}
    [Fintype ιA] [Fintype ιB] [Fintype ιC]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    (p r : ℕ)
    (bA : Module.Basis ιA ℂ A) (bB : Module.Basis ιB ℂ B) (bC : Module.Basis ιC ℂ C)
    (bDom : Module.Basis κ₁ ℂ (Module.Dual ℂ B ⊗[ℂ] ⋀[ℂ]^p A))
    (bCod : Module.Basis κ₂ ℂ (⋀[ℂ]^(p + 1) A ⊗[ℂ] C))
    (rowIdx : Fin (r * (Module.finrank ℂ A - 1).choose p + 1) ↪ κ₂)
    (colIdx : Fin (r * (Module.finrank ℂ A - 1).choose p + 1) ↪ κ₁) :
    let P := koszulMinorPoly p (r * (Module.finrank ℂ A - 1).choose p + 1)
      bA bB bC bDom bCod rowIdx colIdx
    let bT := (bA.tensorProduct bB).tensorProduct bC
    P.IsHomogeneous (r * (Module.finrank ℂ A - 1).choose p + 1) ∧
      ∀ T : A ⊗[ℂ] B ⊗[ℂ] C, borderRank T ≤ r → MvPolynomial.eval (bT.equivFun T) P = 0 := by
  classical
  dsimp only
  set bT := (bA.tensorProduct bB).tensorProduct bC
  constructor
  · -- Each matrix entry is homogeneous of degree 1, so the `k × k` determinant is homogeneous
    -- of degree `k`.
    rw [koszulMinorPoly, Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.of_apply]
    have hprod : (∏ i : Fin (r * (Module.finrank ℂ A - 1).choose p + 1),
        ∑ idx : (ιA × ιB) × ιC,
          MvPolynomial.C
            (LinearMap.toMatrix bDom bCod
              (koszulFlattening p (pureTensor (bA idx.1.1) (bB idx.1.2) (bC idx.2)))
              (rowIdx (σ i)) (colIdx i)) *
            MvPolynomial.X idx).IsHomogeneous
        (∑ _i : Fin (r * (Module.finrank ℂ A - 1).choose p + 1), 1) := by
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ idx)
    have hsum1 :
        (∑ _i : Fin (r * (Module.finrank ℂ A - 1).choose p + 1), (1 : ℕ)) =
          r * (Module.finrank ℂ A - 1).choose p + 1 := by simp
    rw [hsum1] at hprod
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial ((ιA × ιB) × ιC) ℂ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
      (map_intCast (MvPolynomial.C (R := ℂ) (σ := (ιA × ιB) × ιC)) _).symm
    rw [hC]
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul hprod
  · intro T hTr
    have hrank : Module.finrank ℂ (LinearMap.range (koszulFlattening p T)) ≤
        r * (Module.finrank ℂ A - 1).choose p :=
      finrank_range_koszulFlattening_le_of_hasBorderRankLe p (borderRank_le_iff.mp hTr)
    have hmat_rank : (LinearMap.toMatrix bDom bCod (koszulFlattening p T)).rank ≤
        r * (Module.finrank ℂ A - 1).choose p := by
      rwa [rank_toMatrix_eq_finrank_range]
    have hdet0 : ((LinearMap.toMatrix bDom bCod (koszulFlattening p T)).submatrix
        rowIdx colIdx).det = 0 :=
      (matrix_rank_le_iff_forall_det_submatrix_eq_zero _ _).mp hmat_rank rowIdx colIdx
    rw [← hdet0, koszulMinorPoly, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hT_exp : T = ∑ idx : (ιA × ιB) × ιC,
        bT.equivFun T idx • pureTensor (bA idx.1.1) (bB idx.1.2) (bC idx.2) := by
      conv_lhs => rw [← bT.sum_equivFun T]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rcases idx with ⟨⟨i, j⟩, k⟩
      simp only [bT, Module.Basis.tensorProduct_apply]
    conv_rhs => rw [hT_exp]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

/-- For `1 ≤ a`, the integer index `⌈a / 2⌉ - 1` equals `(a - 1) / 2`. -/
theorem ceil_div_two_sub_one_eq {a : ℕ} (ha : 1 ≤ a) :
    Nat.ceil ((a : ℝ) / 2) - 1 = (a - 1) / 2 := by
  have hceil : Nat.ceil ((a : ℝ) / 2) = (a + 1) / 2 := by
    apply Nat.ceil_eq_iff (by omega : (a + 1) / 2 ≠ 0) |>.mpr
    constructor
    · have : ((a + 1) / 2 - 1 : ℕ) * 2 < a := by omega
      have hcast : (((a + 1) / 2 - 1 : ℕ) : ℝ) * 2 < (a : ℝ) := by exact_mod_cast this
      linarith
    · have : a ≤ ((a + 1) / 2) * 2 := by omega
      have hcast : (a : ℝ) ≤ (((a + 1) / 2 : ℕ) : ℝ) * 2 := by exact_mod_cast this
      linarith
  rw [hceil]
  omega

/-- Stirling asymptotic for central binomial coefficients:
$\binom{2k}{k} \sim \frac{4^k}{\sqrt{\pi k}}$ as $k \to \infty$. -/
theorem centralBinom_isEquivalent :
    (fun k : ℕ ↦ ((2 * k).choose k : ℝ)) ~[atTop]
      fun k : ℕ ↦ (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) := by
  have hS := Stirling.factorial_isEquivalent_stirling
  have h2 : (fun k : ℕ ↦ ((2 * k).factorial : ℝ)) ~[atTop]
      fun k : ℕ ↦ Real.sqrt (2 * (2 * k : ℕ) * Real.pi) *
        (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) :=
    hS.comp_tendsto (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun b ↦ ⟨b, by omega⟩)
  have hden : (fun k : ℕ ↦ ((k.factorial : ℝ) * (k.factorial : ℝ))) ~[atTop]
      fun k : ℕ ↦ (Real.sqrt (2 * k * Real.pi) * (k / Real.exp 1) ^ k) *
        (Real.sqrt (2 * k * Real.pi) * (k / Real.exp 1) ^ k) :=
    hS.mul hS
  have hq := h2.div hden
  refine (hq.congr_left ?_).trans (Filter.EventuallyEq.isEquivalent ?_)
  · filter_upwards [eventually_ge_atTop 1] with k _
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h2k : 2 * k - k = k := by omega
    rw [h2k] at hch
    have hchR : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
        ((2 * k).factorial : ℝ) := by exact_mod_cast hch
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Pi.div_apply]
    field_simp [hkf]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hsqrt_sq : Real.sqrt (2 * k * Real.pi) * Real.sqrt (2 * k * Real.pi) =
        2 * k * Real.pi := Real.mul_self_sqrt (by positivity)
    have hsqrt_num : Real.sqrt (2 * ((2 * k : ℕ) : ℝ) * Real.pi) =
        2 * Real.sqrt (Real.pi * k) := by
      push_cast
      rw [show (2 : ℝ) * (2 * (k : ℝ)) * Real.pi = 2 ^ 2 * (Real.pi * k) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hpow : (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) =
        (4 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
      push_cast
      rw [show (2 * (k : ℝ)) / Real.exp 1 = 2 * ((k : ℝ) / Real.exp 1) by ring,
        mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, two_mul, pow_add]
      ring
    have hkp_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    have hsqrt_ne : Real.sqrt (Real.pi * k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc (Real.sqrt (2 * ((2 * k : ℕ) : ℝ) * Real.pi) *
            (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k)) /
          ((Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k) *
            (Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k))
        = (2 * Real.sqrt (Real.pi * k) *
            ((4 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k)) /
          ((2 * k * Real.pi) *
            (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k)) := by
          rw [hsqrt_num, hpow]
          have : (Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k) *
              (Real.sqrt (2 * k * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k) =
              (Real.sqrt (2 * k * Real.pi) * Real.sqrt (2 * k * Real.pi)) *
              (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k) := by ring
          rw [this, hsqrt_sq]
      _ = (4 : ℝ) ^ k / Real.sqrt (Real.pi * k) := by
          have hmul : Real.sqrt (Real.pi * k) * Real.sqrt (Real.pi * k) = Real.pi * k :=
            Real.mul_self_sqrt (by positivity)
          field_simp [hkp_ne, hsqrt_ne]
          nlinarith [hmul]

/-- **Proposition 2.3 (asymptotic degree)** (Landsberg–Ottaviani, `toc-v011a011`, §2.1):
for $r = 2b$ ($b > 0$) and $p = \lceil a / 2 \rceil - 1 = \lfloor (a - 1) / 2 \rfloor$,
the minor degree $r \binom{a-1}{p} + 1$ is asymptotically
$\sqrt{\frac{2}{\pi}}\, \frac{2^a b}{\sqrt{a - 1}}$ as $a \to \infty$. -/
theorem proposition_2_3_asymptotics {b : ℝ} (hb : 0 < b) :
    (fun a : ℕ ↦ 2 * b * ((a - 1).choose ((a - 1) / 2) : ℝ) + 1) ~[atTop]
      fun a : ℕ ↦ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b / Real.sqrt ((a : ℝ) - 1) := by
  -- Express the middle binomial coefficient via central binomial coefficients for even/odd `a - 1`.
  have hmid : (fun a : ℕ ↦ ((a - 1).choose ((a - 1) / 2) : ℝ)) ~[atTop]
      fun a : ℕ ↦ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (a - 1) / Real.sqrt ((a : ℝ) - 1) := by
    rw [isEquivalent_iff_tendsto_one]
    · -- Split into even and odd indices `a - 1 = 2k` vs `a - 1 = 2k + 1`.
      have heven : Tendsto (fun k : ℕ ↦ ((2 * k).choose k : ℝ) /
          ((4 : ℝ) ^ k / Real.sqrt (Real.pi * k))) atTop (𝓝 1) :=
        (isEquivalent_iff_tendsto_one (by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk
          positivity)).mp centralBinom_isEquivalent
      have hratio_shift : Tendsto (fun k : ℕ ↦ Real.sqrt ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)))
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) atTop (𝓝 1) := by
          have hsub : ∀ k : ℕ, (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) =
              1 - 1 / (2 * (k : ℝ) + 2) := fun k ↦ by
            have : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
            field_simp [this.ne']; ring
          simp_rw [hsub]
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
                tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Metric.tendsto_atTop] at heven hratio_shift ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := heven (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := hratio_shift (min (ε / 4) (1 / 2)) (by positivity)
      refine ⟨2 * max (max N₁ N₂) 2 + 2, fun a ha ↦ ?_⟩
      have ha2 : 2 ≤ a := by omega
      have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
        linarith
      rcases Nat.even_or_odd (a - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- Even case: `a - 1 = 2 * k`.
        have hk2 : a - 1 = 2 * k := by omega
        have hkN : N₁ ≤ k := by omega
        have hkpos : 1 ≤ k := by omega
        have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
        have haR : (a : ℝ) - 1 = 2 * (k : ℝ) := by
          have : (a - 1 : ℕ) = 2 * k := hk2
          have hcast : ((a - 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega)] at hcast
          push_cast at hcast
          linarith
        have hdiv_eq : ((a - 1).choose ((a - 1) / 2) : ℝ) /
            (Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (a - 1) / Real.sqrt ((a : ℝ) - 1)) =
            ((2 * k).choose k : ℝ) / ((4 : ℝ) ^ k / Real.sqrt (Real.pi * k)) := by
          rw [hk2, show 2 * k / 2 = k by omega, haR, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
          have hsqrt : Real.sqrt (2 / Real.pi) / Real.sqrt (2 * (k : ℝ)) =
              (Real.sqrt (Real.pi * k))⁻¹ := by
            rw [Real.sqrt_div (by positivity), div_div, ← Real.sqrt_mul Real.pi_pos.le,
              show Real.pi * (2 * (k : ℝ)) = 2 * (Real.pi * k) by ring,
              Real.sqrt_mul (by positivity),
              div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr (by positivity)).ne', one_div]
          have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
          have hsqne : Real.sqrt (Real.pi * k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          calc ((2 * k).choose k : ℝ) / (Real.sqrt (2 / Real.pi) * (4 : ℝ) ^ k / Real.sqrt (2 * k))
              = ((2 * k).choose k : ℝ) /
                  ((4 : ℝ) ^ k * (Real.sqrt (2 / Real.pi) / Real.sqrt (2 * k))) := by
                ring
            _ = ((2 * k).choose k : ℝ) / ((4 : ℝ) ^ k * (Real.sqrt (Real.pi * k))⁻¹) := by
                rw [hsqrt]
            _ = ((2 * k).choose k : ℝ) / ((4 : ℝ) ^ k / Real.sqrt (Real.pi * k)) := by
                field_simp [h4ne, hsqne]
        simp only [Pi.div_apply]
        rw [hdiv_eq]
        exact (hN₁ k hkN).trans_le (by linarith)
      · -- Odd case: `a - 1 = 2 * k + 1`, use `2 * (2k+1).choose k = (2k+2).choose (k+1)`.
        have hkN₁ : N₁ ≤ k + 1 := by omega
        have hkN₂ : N₂ ≤ k := by omega
        have hkpos : 1 ≤ k + 1 := by omega
        have hch_odd : 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
          have h1 := Nat.choose_succ_succ (2 * k + 1) k
          simp only [Nat.succ_eq_add_one] at h1
          have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
            congr 1; omega
          rw [hsym] at h1
          have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [this] at h1
          omega
        have haR : (a : ℝ) - 1 = 2 * (k : ℝ) + 1 := by
          have hcast : ((a - 1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
          rw [Nat.cast_sub (by omega)] at hcast
          push_cast at hcast
          linarith
        have hratio_eq : ((a - 1).choose ((a - 1) / 2) : ℝ) /
            (Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (a - 1) / Real.sqrt ((a : ℝ) - 1)) =
            (((2 * (k + 1)).choose (k + 1) : ℝ) /
              ((4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * (k + 1 : ℕ)))) *
            Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
          rw [hk, show (2 * k + 1) / 2 = k by omega, haR]
          have hchR : ((2 * k + 1).choose k : ℝ) =
              ((2 * (k + 1)).choose (k + 1) : ℝ) / 2 := by
            have : (2 : ℝ) * ((2 * k + 1).choose k : ℝ) = ((2 * (k + 1)).choose (k + 1) : ℝ) := by
              exact_mod_cast hch_odd
            linarith
          rw [hchR]
          have hpow : (2 : ℝ) ^ (2 * k + 1) = (4 : ℝ) ^ (k + 1) / 2 := by
            rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ]
            ring
          rw [hpow]
          have hsqrt : Real.sqrt (2 / Real.pi) / Real.sqrt (2 * (k : ℝ) + 1) =
              (Real.sqrt (Real.pi * (k + 1 : ℕ)))⁻¹ /
                Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
            have h2k1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
            have h2k2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
            have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
            push_cast
            rw [Real.sqrt_div (by positivity), Real.sqrt_div h2k1.le,
              show Real.pi * ((k : ℝ) + 1) = Real.pi * (2 * (k : ℝ) + 2) / 2 by ring,
              Real.sqrt_div (by positivity), Real.sqrt_mul hpi.le]
            have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
            have hsq1 : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2k1).ne'
            have hsq22 : Real.sqrt (2 * (k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr h2k2).ne'
            field_simp [hsq2, hsqpi, hsq1, hsq22]
          have h4ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          have hsqne : Real.sqrt (Real.pi * (k + 1 : ℕ)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hrne : Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          calc ((2 * (k + 1)).choose (k + 1) : ℝ) / 2 /
                (Real.sqrt (2 / Real.pi) * ((4 : ℝ) ^ (k + 1) / 2) / Real.sqrt (2 * k + 1))
              = ((2 * (k + 1)).choose (k + 1) : ℝ) /
                  ((4 : ℝ) ^ (k + 1) * (Real.sqrt (2 / Real.pi) / Real.sqrt (2 * k + 1))) := by
                ring
            _ = ((2 * (k + 1)).choose (k + 1) : ℝ) /
                  ((4 : ℝ) ^ (k + 1) *
                    ((Real.sqrt (Real.pi * (k + 1 : ℕ)))⁻¹ /
                      Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)))) := by
                rw [hsqrt]
            _ = (((2 * (k + 1)).choose (k + 1) : ℝ) /
                  ((4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * (k + 1 : ℕ)))) *
                  Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
                field_simp [h4ne, hsqne, hrne]
        simp only [Pi.div_apply]
        rw [hratio_eq]
        set x := ((2 * (k + 1)).choose (k + 1) : ℝ) /
            ((4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * (k + 1 : ℕ)))
        set y := Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))
        have hx : |x - 1| < ε / 2 := by
          rw [← Real.dist_eq]
          exact hN₁ (k + 1) hkN₁
        have hy : |y - 1| < min (ε / 4) (1 / 2) := by
          rw [← Real.dist_eq]
          exact hN₂ k hkN₂
        have hy32 : |y| ≤ 3 / 2 := by
          have hlt1 : |y - 1| < 1 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
          have habs : |y| - 1 ≤ |y - 1| := by simpa [abs_one] using abs_sub_abs_le_abs_sub y 1
          linarith
        have hxy : |x * y - 1| ≤ |x - 1| * |y| + |y - 1| := by
          calc |x * y - 1| = |(x - 1) * y + (y - 1)| := by ring_nf
            _ ≤ |(x - 1) * y| + |y - 1| := abs_add_le _ _
            _ = |x - 1| * |y| + |y - 1| := by rw [abs_mul]
        rw [Real.dist_eq]
        have hy1 : |y - 1| < ε / 4 := lt_of_lt_of_le hy (min_le_left _ _)
        have hle1 : |x - 1| * |y| ≤ (ε / 2) * (3 / 2) :=
          mul_le_mul hx.le hy32 (abs_nonneg _) (by linarith)
        linarith
    · filter_upwards [eventually_ge_atTop 2] with a ha
      have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      positivity
  -- Multiply by `2 * b` and absorb the additive `+ 1`.
  have hscaled : (fun a : ℕ ↦ 2 * b * ((a - 1).choose ((a - 1) / 2) : ℝ)) ~[atTop]
      fun a : ℕ ↦ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b / Real.sqrt ((a : ℝ) - 1) := by
    have h1 := (IsEquivalent.refl (u := fun _ : ℕ ↦ 2 * b) (l := atTop)).mul hmid
    refine h1.trans (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_ge_atTop 2] with a ha
    simp only [Pi.mul_apply]
    have hpow : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    ring
  have hone_o : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop]
      fun a : ℕ ↦ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b / Real.sqrt ((a : ℝ) - 1) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 2] with a ha h0
      have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      exact absurd h0 (by positivity))]
    have hgrow : Tendsto
        (fun a : ℕ ↦ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b / Real.sqrt ((a : ℝ) - 1))
        atTop atTop := by
      have hconst : (0 : ℝ) < Real.sqrt (2 / Real.pi) * b := by positivity
      have hge : ∀ᶠ a : ℕ in atTop,
          (Real.sqrt (2 / Real.pi) * b) * (a : ℝ) ≤
            Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b / Real.sqrt ((a : ℝ) - 1) := by
        filter_upwards [eventually_ge_atTop 4] with a ha
        have hpow_ge : (a : ℝ) ^ 2 ≤ (2 : ℝ) ^ a := by
          have hnat : a ^ 2 ≤ 2 ^ a := by
            induction a, ha using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              rw [pow_succ 2 k]
              have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
              nlinarith
          exact_mod_cast hnat
        have ha1 : (1 : ℝ) ≤ (a : ℝ) - 1 := by
          have : (4 : ℝ) ≤ a := by exact_mod_cast ha
          linarith
        have hsqrt_le : Real.sqrt ((a : ℝ) - 1) ≤ (a : ℝ) := by
          have h1 : Real.sqrt ((a : ℝ) - 1) ≤ (a : ℝ) - 1 := by
            rw [Real.sqrt_le_iff]
            exact ⟨by linarith, by nlinarith⟩
          linarith
        have hsq_pos : (0 : ℝ) < Real.sqrt ((a : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
        rw [le_div_iff₀ hsq_pos]
        calc (Real.sqrt (2 / Real.pi) * b) * (a : ℝ) * Real.sqrt ((a : ℝ) - 1)
            ≤ (Real.sqrt (2 / Real.pi) * b) * (a : ℝ) * (a : ℝ) := by gcongr
          _ = (Real.sqrt (2 / Real.pi) * b) * (a : ℝ) ^ 2 := by ring
          _ ≤ (Real.sqrt (2 / Real.pi) * b) * (2 : ℝ) ^ a := by gcongr
          _ = Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ a * b := by ring
      exact tendsto_atTop_mono' atTop hge
        (tendsto_natCast_atTop_atTop.const_mul_atTop hconst)
    simpa [Function.comp_def, one_div, inv_div] using tendsto_inv_atTop_zero.comp hgrow
  exact hscaled.add_isLittleO hone_o

end Proposition23

end Papers.toc_v011a011
