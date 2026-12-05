module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Son Hoang Dau, Chau Yuen,
   "Erasure codes with symbol locality and group decodability for distributed storage",
   arXiv:1502.00842, https://arxiv.org/abs/1502.00842. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_1502_00842.Defs

import PaperLib.RingTheory.MvPolynomial.ProductVanishing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Generator-Matrix Characterizations, Edmonds Polynomial Matrices, and Existence of GDCs

This module formalizes the generator-matrix characterizations of group decodable codes, the
column-rank criterion for the minimum distance of a linear code, the Edmonds polynomial matrix
nonvanishing construction over finite fields of size $q > \binom{n - 1}{k - 1}$, the equivalence of
the support generator matrix distance conditions, and the existence theorem for group decodable
codes from Wentu Song, Son Hoang Dau, and Chau Yuen, *"Erasure codes with symbol locality and group
decodability for distributed storage"* (`arXiv:1502.00842`, 2015-07-28 revision):

1. **Generator-matrix characterization of group decodable codes**: a linear code $C$ is an
   $(\mathcal{N}, \mathcal{S})$-group decodable code if and only if $C$ admits a generator matrix
   $G$ supported by the indicator matrix $M$ of $(\mathcal{N}, \mathcal{S})$ such that every
   $\alpha$-column submatrix $G_J$ inside each bucket coordinate block $J_i$ has rank $\alpha$
   (`isGroupDecodableCodeFor_iff_exists_generatorMatrix`), implying in particular that $M$ is a
   support generator matrix of $C$
   (`isSupportGeneratorMatrix_indicatorMatrix_of_isGroupDecodableCodeFor`).
2. **Column-rank characterization of minimum Hamming distance**: for an $[n, k]$ linear code $C$
   with generator matrix $G$ and $0 \le \delta \le n - k$, the minimum Hamming distance satisfies
   $d_{\min}(C) \ge n - k + 1 - \delta$ if and only if every $(k + \delta)$-column submatrix $G_J$
   has rank $k$ (`le_hammingMinDist_iff_forall_rank_submatrixCols`).
3. **Edmonds polynomial matrix and universal nonvanishing generator matrix**: for a $k \times n$
   binary matrix $M$, the symbolic matrix `edmondsMatrix` has nonvanishing $k \times k$ submatrix
   determinant on every column subset $J_0$ admitting a matching (`HasMatchingIn`), with variable
   degree at most $1$ in each variable occurring in $J_0$ and $0$ outside $J_0$. Over any finite
   field $F$ with $|F| > \binom{n - 1}{k - 1}$, multivariate polynomial product nonvanishing yields
   a matrix $G$ supported by $M$ having full rank $k$ on every $k$-column subset $J_0$ with a
   matching (`exists_supported_matrix_rank_eq_of_card_gt_choose`).
4. **Support generator matrix distance theorem**: equivalence of the existence of an $[n, k]$ code
   with support generator matrix $M$ and minimum distance at least $n - k + 1 - \delta$, the
   column-support union bound `HasColSupportBound M δ`, and the row-support union bound
   `HasRowSupportBound M δ` (`hasColSupportBound_of_isSupportGeneratorMatrix`,
   `hasColSupportBound_iff_hasRowSupportBound`,
   `exists_hasMatchingIn_subset_of_hasRowSupportBound`, `exists_code_of_hasColSupportBound`,
   `supportGeneratorMatrix_dist_exists_field_tfae`, `supportGeneratorMatrix_dist_tfae`).
5. **Existence of group decodable codes from column-support bounds and the $7 \times 40$
   benchmark**: every $\alpha$-element subset $J \subseteq J_{i_0}$ extends to a $k$-element subset
   $J_0 \subseteq \mathrm{Fin}(t\beta)$ admitting a matching in `indicatorMatrix β S`
   (`exists_hasMatchingIn_superset_of_subset_bucketCoords`), yielding an
   $(\mathcal{N}, \mathcal{S})$-group decodable code with $d_{\min}(C) \ge t\beta - k + 1 - \delta$
   whenever `HasColSupportBound (indicatorMatrix β S) δ` and $|F| > \binom{t\beta - 1}{k - 1}$
   (`exists_groupDecodableCodeFor_of_hasColSupportBound`), together with the concrete $7 \times 40$
   matching example (`appendixBJ`, `appendixBJ0`, `appendixB_example_properties`).

## Main declarations

* `Papers.arxiv_1502_00842.isGroupDecodableCodeFor_iff_exists_generatorMatrix`
* `Papers.arxiv_1502_00842.isSupportGeneratorMatrix_indicatorMatrix_of_isGroupDecodableCodeFor`
* `Papers.arxiv_1502_00842.le_hammingMinDist_iff_forall_rank_submatrixCols`
* `Papers.arxiv_1502_00842.edmondsMatrix`, `Papers.arxiv_1502_00842.HasMatchingIn`
* `Papers.arxiv_1502_00842.det_submatrix_edmondsMatrix_ne_zero`
* `Papers.arxiv_1502_00842.degreeOf_det_submatrix_edmondsMatrix_le`
* `Papers.arxiv_1502_00842.exists_supported_matrix_rank_eq_of_card_gt_choose`
* `Papers.arxiv_1502_00842.hasColSupportBound_of_isSupportGeneratorMatrix`
* `Papers.arxiv_1502_00842.hasColSupportBound_iff_hasRowSupportBound`
* `Papers.arxiv_1502_00842.exists_hasMatchingIn_subset_of_hasRowSupportBound`
* `Papers.arxiv_1502_00842.exists_code_of_hasColSupportBound`
* `Papers.arxiv_1502_00842.supportGeneratorMatrix_dist_exists_field_tfae`
* `Papers.arxiv_1502_00842.supportGeneratorMatrix_dist_tfae`
* `Papers.arxiv_1502_00842.exists_hasMatchingIn_superset_of_subset_bucketCoords`
* `Papers.arxiv_1502_00842.exists_groupDecodableCodeFor_of_hasColSupportBound`
* `Papers.arxiv_1502_00842.appendixBJ`, `Papers.arxiv_1502_00842.appendixBJ0`,
  `Papers.arxiv_1502_00842.appendixB_example_properties`

## Source correspondence

* `group_decodable_code.tex`:
  * Section III, Lemma 10, Lemma 11, Lemma 12, Lemma 13.
  * Appendix A, proof of Lemma 12 (`\label{spbm-dst}`, lines 821–907).
  * Appendix B, proof of Lemma 13 (`\label{gdc-lem}`, lines 909–952) and $7 \times 40$ matching
    example (lines 954–978).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1502_00842

/-! ### 1. Matrix Rank and Column Submatrix Lemmas -/

section RankHelpers

variable {F : Type*} [Field F]

/-- Evaluation of `u ᵥ* submatrixCols G J` at a column `j : ↥J`. -/
@[simp]
private lemma vecMul_submatrixCols {ρ ι : Type*} [Fintype ρ]
    (G : Matrix ρ ι F) (J : Finset ι) (u : ρ → F) (j : ↥J) :
    (u ᵥ* submatrixCols G J) j = (u ᵥ* G) j.1 := by
  simp [submatrixCols_def, Matrix.vecMul_apply, dotProduct]

/-- A matrix `A : Matrix ρ σ F` over a field has rank equal to `Fintype.card σ` if and only if
`A.vecMulLinear` is surjective. -/
private lemma rank_eq_card_col_iff_surjective_vecMulLinear
    {ρ σ : Type*} [Fintype ρ] [Fintype σ] (A : Matrix ρ σ F) :
    A.rank = Fintype.card σ ↔ Function.Surjective A.vecMulLinear := by
  rw [← LinearMap.range_eq_top, ← Matrix.generatedBy_def, ← Matrix.finrank_generatedBy]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fintype_fun_eq_card]
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- A matrix `A : Matrix ρ σ F` over a field has rank equal to `Fintype.card ρ` if and only if
`A.vecMulLinear` is injective. -/
private lemma rank_eq_card_row_iff_injective_vecMulLinear
    {ρ σ : Type*} [Fintype ρ] [Fintype σ] (A : Matrix ρ σ F) :
    A.rank = Fintype.card ρ ↔ Function.Injective A.vecMulLinear := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := F),
    ← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
  have h := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

/-- The rows of `A : Matrix ρ (Fin n) F` are linearly independent if and only if `A.vecMulLinear`
is injective. -/
private lemma linearIndependent_row_iff_injective_vecMulLinear
    {ρ : Type*} [Fintype ρ] {n : ℕ} (A : Matrix ρ (Fin n) F) :
    LinearIndependent F A.row ↔ Function.Injective A.vecMulLinear := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_row, eq_comm]
  exact rank_eq_card_row_iff_injective_vecMulLinear A

/-- The column submatrix `submatrixCols G J` has rank `J.card` if and only if
`(submatrixCols G J).vecMulLinear` is surjective. -/
private lemma rank_submatrixCols_eq_card_iff_surjective {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (J : Finset (Fin n)) :
    (submatrixCols G J).rank = J.card ↔ Function.Surjective (submatrixCols G J).vecMulLinear := by
  rw [← Fintype.card_coe J]
  exact rank_eq_card_col_iff_surjective_vecMulLinear (submatrixCols G J)

/-- The column submatrix `submatrixCols G J` of a $k \times n$ matrix `G` has rank `k` if and only
if `(submatrixCols G J).vecMulLinear` is injective. -/
private lemma rank_submatrixCols_eq_iff_injective {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (J : Finset (Fin n)) :
    (submatrixCols G J).rank = k ↔ Function.Injective (submatrixCols G J).vecMulLinear := by
  rw [← rank_eq_card_row_iff_injective_vecMulLinear (submatrixCols G J), Fintype.card_fin]

/-- The column submatrix `submatrixCols G J` of a $k \times n$ matrix `G` has rank `k` if and only
if no nonzero message `u : Fin k → F` vanishes on all columns in `J`. -/
private lemma rank_submatrixCols_eq_iff_forall_vecMul {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (J : Finset (Fin n)) :
    (submatrixCols G J).rank = k ↔
      ∀ u : Fin k → F, (∀ j ∈ J, (u ᵥ* G) j = 0) → u = 0 := by
  rw [rank_submatrixCols_eq_iff_injective, injective_iff_map_eq_zero]
  refine forall_congr' fun u ↦ ?_
  have hzero : (submatrixCols G J).vecMulLinear u = 0 ↔ ∀ j ∈ J, (u ᵥ* G) j = 0 := by
    rw [funext_iff]
    exact ⟨fun h j hj ↦ by simpa using h ⟨j, hj⟩, fun h ⟨j, hj⟩ ↦ by simpa using h j hj⟩
  rw [hzero]

/-- If a column subset `J₀ ⊆ J` already has full row rank `(submatrixCols G J₀).rank = k`, then
`(submatrixCols G J).rank = k`. -/
private lemma rank_submatrixCols_eq_of_subset {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {J₀ J : Finset (Fin n)}
    (hsub : J₀ ⊆ J) (hrank : (submatrixCols G J₀).rank = k) :
    (submatrixCols G J).rank = k := by
  rw [rank_submatrixCols_eq_iff_forall_vecMul] at hrank ⊢
  exact fun u hu ↦ hrank u fun j hj ↦ hu j (hsub hj)

/-- If a column superset `J₀ ⊇ J` has full column rank `(submatrixCols G J₀).rank = J₀.card`, then
`(submatrixCols G J).rank = J.card`. -/
private lemma rank_submatrixCols_eq_card_of_subset {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {J J₀ : Finset (Fin n)}
    (hsub : J ⊆ J₀) (hrank : (submatrixCols G J₀).rank = J₀.card) :
    (submatrixCols G J).rank = J.card := by
  rw [rank_submatrixCols_eq_card_iff_surjective] at hrank ⊢
  intro w
  let w₀ : ↥J₀ → F := fun j ↦ if h : j.1 ∈ J then w ⟨j.1, h⟩ else 0
  obtain ⟨u, hu⟩ := hrank w₀
  refine ⟨u, ?_⟩
  ext ⟨j, hj⟩
  have hj₀ := congrFun hu ⟨j, hsub hj⟩
  simpa [w₀, hj] using hj₀

/-- If `e : Fin k → Fin n` maps into `J₀` and the $k \times k$ submatrix `G.submatrix id e` has
nonzero determinant, then `(submatrixCols G J₀).rank = k`. -/
private lemma rank_submatrixCols_eq_of_det_ne_zero {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {J₀ : Finset (Fin n)}
    (e : Fin k → Fin n) (he : ∀ r : Fin k, e r ∈ J₀)
    (hdet : (G.submatrix id e).det ≠ 0) :
    (submatrixCols G J₀).rank = k := by
  rw [rank_submatrixCols_eq_iff_forall_vecMul]
  intro u hu
  let A : Matrix (Fin k) (Fin k) F := G.submatrix id e
  have huA : u ᵥ* A = 0 := by
    ext r
    change (u ᵥ* G) (e r) = 0
    exact hu (e r) (he r)
  have hadj : (u ᵥ* A) ᵥ* A.adjugate = A.det • u := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [huA, Matrix.zero_vecMul] at hadj
  exact (smul_eq_zero.mp hadj.symm).resolve_left hdet

end RankHelpers

/-! ### 2. Generator-Matrix Characterization of Group Decodable Codes -/

section GeneratorCharacterization

variable {F : Type*} [Field F] [DecidableEq F]

/-- From a uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code `C`, there exists a
full-row-rank generator matrix `G` supported by `indicatorMatrix β S` whose every $\alpha$-column
submatrix inside each bucket coordinate block `bucketCoords t β i` has rank $\alpha$. -/
theorem exists_isGeneratorMatrix_of_isGroupDecodableCodeFor {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hS : ∀ i : Fin t, (S i).card = α) (hα : 0 < α) (hαβ : α < β)
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hC : IsGroupDecodableCodeFor S C) :
    ∃ G : Matrix (Fin k) (Fin (t * β)) F,
      C.IsGeneratorMatrix G ∧
      LinearIndependent F G.row ∧
      IsSupportedBy G (indicatorMatrix β S) ∧
      ∀ (i : Fin t) (J : Finset (Fin (t * β))),
        J ⊆ bucketCoords t β i → J.card = α → (submatrixCols G J).rank = α := by
  have hGDC : IsGroupDecodableCodeFor S C := hC
  rw [isGroupDecodableCodeFor_def] at hC
  rcases hC with ⟨hcov, hlt, f, hf, enc, hC_eq, henc⟩
  let G : Matrix (Fin k) (Fin (t * β)) F :=
    Matrix.of fun r j ↦ enc (Pi.single r 1) j
  have hvecMul : G.vecMulLinear = enc := by
    ext r j
    simp [G, Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Pi.single_apply]
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def, hvecMul, hC_eq]
  have hinj : Function.Injective G.vecMulLinear := by
    rw [hvecMul]
    exact injective_enc_of_uniform_buckets hcov (fun i ↦ (hf i).1) henc
  have hli : LinearIndependent F G.row :=
    (linearIndependent_row_iff_injective_vecMulLinear G).mpr hinj
  have hsupp : IsSupportedBy G (indicatorMatrix β S) := by
    rw [isSupportedBy_def]
    intro r j hM
    obtain ⟨i, hi, -⟩ := existsUnique_mem_bucketCoords (by omega : 0 < β) j
    rw [indicatorMatrix_apply_of_mem_bucketCoords S r hi, incidenceMatrix_apply,
      decide_eq_false_iff_not] at hM
    change enc (Pi.single r 1) j = 0
    rw [henc (Pi.single r 1) i ⟨j, hi⟩]
    have hproj : coordProj F (S i) (Pi.single r 1) = 0 := by
      ext ⟨s, hs⟩
      have hsr : s ≠ r := fun h ↦ hM (h ▸ hs)
      simp [Pi.single_eq_of_ne hsr]
    rw [hproj, map_zero, Pi.zero_apply]
  have hrank : ∀ (i : Fin t) (J : Finset (Fin (t * β))),
      J ⊆ bucketCoords t β i → J.card = α → (submatrixCols G J).rank = α := by
    intro i J hJ hJcard
    rw [← hJcard, rank_submatrixCols_eq_card_iff_surjective]
    intro w
    obtain ⟨c, hcC, hcw⟩ :=
      hGDC.exists_codeword_eq_on_subset_bucketCoords i hJ (hJcard.trans (hS i).symm) w
    rw [← hC_eq, ← hvecMul, LinearMap.mem_range] at hcC
    rcases hcC with ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    ext j
    change (u ᵥ* submatrixCols G J) j = w j
    rw [vecMul_submatrixCols]
    exact hcw j
  exact ⟨G, hG, hli, hsupp, hrank⟩

/-- **Generator-matrix characterization of group decodable codes**: under the standing bucket
assumptions $\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$, $|S_i| = \alpha$, and
$0 < \alpha < \beta$, a linear code $C \le (\mathrm{Fin}(t\beta) \to F)$ is an
$(\mathcal{N}, \mathcal{S})$-group decodable code if and only if $C$ admits a generator matrix $G$
supported by `indicatorMatrix β S` such that every $\alpha$-column submatrix $G_J$ inside each
bucket coordinate block `bucketCoords t β i` has rank $\alpha$. -/
theorem isGroupDecodableCodeFor_iff_exists_generatorMatrix {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α) (hα : 0 < α) (hαβ : α < β)
    (C : TauCeti.LinearCode F (Fin (t * β))) :
    IsGroupDecodableCodeFor S C ↔
      ∃ G : Matrix (Fin k) (Fin (t * β)) F,
        C.IsGeneratorMatrix G ∧
        IsSupportedBy G (indicatorMatrix β S) ∧
        ∀ (i : Fin t) (J : Finset (Fin (t * β))),
          J ⊆ bucketCoords t β i → J.card = α → (submatrixCols G J).rank = α := by
  constructor
  · intro hC
    obtain ⟨G, hG, -, hsupp, hrank⟩ :=
      exists_isGeneratorMatrix_of_isGroupDecodableCodeFor hS hα hαβ hC
    exact ⟨G, hG, hsupp, hrank⟩
  · rintro ⟨G, hG, hsupp, hrank⟩
    let G_b : ∀ i : Fin t, Matrix ↥(S i) ↥(bucketCoords t β i) F :=
      fun i ↦ G.submatrix Subtype.val Subtype.val
    let f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F) :=
      fun i ↦ (G_b i).vecMulLinear
    let enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F) := G.vecMulLinear
    have henc : ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
        enc x j.1 = f i (coordProj F (S i) x) j := by
      intro x i j
      simp only [enc, f, G_b, Matrix.vecMulLinear_apply, Matrix.vecMul_apply, dotProduct,
        Matrix.col_apply, Matrix.submatrix_apply, coordProj_apply]
      refine ((Finset.sum_subset (Finset.subset_univ (S i)) fun r _ hr ↦ ?_).symm.trans
        (Finset.sum_coe_sort (S i) (fun r : Fin k ↦ x r * G r j.1)).symm)
      have hM : indicatorMatrix β S r j.1 = false := by
        rw [indicatorMatrix_apply_of_mem_bucketCoords S r j.2, incidenceMatrix_apply,
          decide_eq_false_iff_not]
        exact hr
      rw [isSupportedBy_def] at hsupp
      rw [hsupp r j.1 hM, mul_zero]
    -- For every `i : Fin t` and every `J' ⊆ bucketCoords t β i` of size `α`,
    -- restricting `f i` to `J'` is bijective.
    have hbij_restrict : ∀ (i : Fin t) (J' : Finset ↥(bucketCoords t β i)),
        J'.card = α →
          Function.Bijective
            (LinearMap.funLeft F F (Subtype.val : ↥J' → ↥(bucketCoords t β i)) ∘ₗ f i) := by
      intro i J' hJ'
      let res := LinearMap.funLeft F F (Subtype.val : ↥J' → ↥(bucketCoords t β i)) ∘ₗ f i
      have hsurj : Function.Surjective res := by
        intro w
        let J : Finset (Fin (t * β)) := J'.image Subtype.val
        have hJ_sub : J ⊆ bucketCoords t β i := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨j', -, rfl⟩
          exact j'.2
        have hJ_card : J.card = α := by
          rw [Finset.card_image_of_injective J' Subtype.val_injective, hJ']
        have hG_surj : Function.Surjective (submatrixCols G J).vecMulLinear := by
          rw [← rank_submatrixCols_eq_card_iff_surjective, hJ_card]
          exact hrank i J hJ_sub hJ_card
        let eJ : ↥J' ≃ ↥J :=
          { toFun := fun j ↦ ⟨j.1.1, Finset.mem_image_of_mem Subtype.val j.2⟩
            invFun := fun j ↦
              ⟨⟨j.1, hJ_sub j.2⟩, by
                rcases Finset.mem_image.mp j.2 with ⟨j', hj', heq⟩
                have : j' = ⟨j.1, hJ_sub j.2⟩ := Subtype.ext heq
                rwa [← this]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        obtain ⟨x, hx⟩ := hG_surj (w ∘ eJ.symm)
        refine ⟨coordProj F (S i) x, ?_⟩
        ext j
        change f i (coordProj F (S i) x) j.1 = w j
        rw [← henc x i j.1]
        have hxj := congrFun hx (eJ j)
        simpa [enc, eJ] using hxj
      have hfin : Module.finrank F (↥(S i) → F) = Module.finrank F (↥J' → F) := by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe, Fintype.card_coe, hS i, hJ']
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
    rw [isGroupDecodableCodeFor_def]
    refine ⟨hcov, fun i ↦ by rw [hS i]; exact hαβ, f, fun i ↦ ?_, enc, ?_, henc⟩
    · have hle : α ≤ (Finset.univ : Finset ↥(bucketCoords t β i)).card := by
        rw [Finset.card_univ, Fintype.card_coe, card_bucketCoords]
        exact le_of_lt hαβ
      obtain ⟨J'₀, -, hJ'₀⟩ := Finset.exists_subset_card_eq hle
      have hfinj : Function.Injective (f i) := by
        intro y₁ y₂ hy
        apply (hbij_restrict i J'₀ hJ'₀).1
        simp [hy]
      have hdim : Module.finrank F (LinearMap.range (f i)) = α := by
        rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe, hS i]
      have hne_bot : LinearMap.range (f i) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega
      refine ⟨hfinj, (TauCeti.isMDS_iff_forall_isInformationSet hne_bot).mpr fun s hs ↦ ?_⟩
      rw [hdim] at hs
      classical
      let J' : Finset ↥(bucketCoords t β i) := s.toFinset
      have hJ'_card : J'.card = α := by
        rw [← Set.ncard_eq_toFinset_card', hs]
      have hbij := hbij_restrict i J' hJ'_card
      rw [TauCeti.isInformationSet_def]
      constructor
      · intro x₁ x₂ h
        rcases x₁ with ⟨_, ⟨y₁, rfl⟩⟩
        rcases x₂ with ⟨_, ⟨y₂, rfl⟩⟩
        have hy : y₁ = y₂ := by
          apply hbij.1
          ext j
          exact congrFun h ⟨j.1, Set.mem_toFinset.mp j.2⟩
        subst hy
        rfl
      · intro w
        obtain ⟨y, hy⟩ := hbij.2 (fun j : ↥J' ↦ w ⟨j.1, Set.mem_toFinset.mp j.2⟩)
        refine ⟨⟨f i y, LinearMap.mem_range_self (f i) y⟩, ?_⟩
        ext j
        exact congrFun hy ⟨j.1, Set.mem_toFinset.mpr j.2⟩
    · rw [← Matrix.generatedBy_def G, ← TauCeti.LinearCode.isGeneratorMatrix_def]
      exact hG

/-- Every uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code `C` (with
$\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$, $|S_i| = \alpha$, and $0 < \alpha < \beta$) has the
indicator matrix `indicatorMatrix β S` as a support generator matrix. -/
theorem isSupportGeneratorMatrix_indicatorMatrix_of_isGroupDecodableCodeFor {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α) (hα : 0 < α) (hαβ : α < β)
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (hC : IsGroupDecodableCodeFor S C) :
    IsSupportGeneratorMatrix (indicatorMatrix β S) C := by
  obtain ⟨G, hG, hsupp, -⟩ :=
    (isGroupDecodableCodeFor_iff_exists_generatorMatrix hcov hS hα hαβ C).mp hC
  rw [isSupportGeneratorMatrix_def]
  exact ⟨G, hG, hsupp⟩

end GeneratorCharacterization

/-! ### 3. Column-Rank Characterization of Minimum Hamming Distance -/

section MinDistColumnRank

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Column-rank characterization of minimum Hamming distance**: for an $[n, k]$ linear code
$C \le (\mathrm{Fin}\, n \to F)$ with $1 \le k$, $\dim_F(C) = k$, generator matrix
$G : \mathrm{Matrix}\, (\mathrm{Fin}\, k)\, (\mathrm{Fin}\, n)\, F$, and $0 \le \delta \le n - k$,
the minimum Hamming distance satisfies $d_{\min}(C) \ge n - k + 1 - \delta$ if and only if every
$(k + \delta)$-column submatrix $G_J$ has rank $k$. -/
theorem le_hammingMinDist_iff_forall_rank_submatrixCols {k n δ : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hk : 1 ≤ k) (hdim : Module.finrank F C = k)
    (hG : C.IsGeneratorMatrix G) (hδ : δ ≤ n - k) :
    n - k + 1 - δ ≤ (C : Set (Fin n → F)).hammingMinDist ↔
      ∀ J : Finset (Fin n), J.card = k + δ → (submatrixCols G J).rank = k := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  have hkn : k ≤ n := by
    have hle := Submodule.finrank_le C
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    exact hle
  have hC_ne : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hbot' : C = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hbot', finrank_bot] at hdim
    omega
  have hGrank : G.rank = Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← Matrix.finrank_generatedBy, hG, hdim]
  have hinj : Function.Injective G.vecMulLinear :=
    (rank_eq_card_row_iff_injective_vecMulLinear G).mp hGrank
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne]
  -- Rewrite `c ∈ C` using `G.generatedBy = C`
  have hcodeword :
      (∀ c ∈ C.toAddSubgroup, c ≠ 0 → n - k + 1 - δ ≤ hammingNorm c) ↔
        ∀ u : Fin k → F, u ≠ 0 → n - k + 1 - δ ≤ hammingNorm (u ᵥ* G) := by
    constructor
    · intro h u hu
      apply h (u ᵥ* G)
      · rw [Submodule.mem_toAddSubgroup, ← hG, Matrix.mem_generatedBy_iff]
        exact ⟨u, rfl⟩
      · intro h0
        exact hu (hinj (by simpa using h0))
    · intro h c hc hc0
      rw [Submodule.mem_toAddSubgroup, ← hG, Matrix.mem_generatedBy_iff] at hc
      rcases hc with ⟨u, rfl⟩
      apply h u
      intro hu0
      subst hu0
      exact hc0 (Matrix.zero_vecMul G)
  rw [hcodeword]
  -- For any `u : Fin k → F`, `n - k + 1 - δ ≤ hammingNorm (u ᵥ* G)` iff no `(k + δ)`-subset `J`
  -- lies in the zero locus of `u ᵥ* G`.
  have hzero_card : ∀ u : Fin k → F,
      n - k + 1 - δ ≤ hammingNorm (u ᵥ* G) ↔
        ∀ J : Finset (Fin n), J.card = k + δ → ¬ (∀ j ∈ J, (u ᵥ* G) j = 0) := by
    intro u
    let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (u ᵥ* G) j = 0
    have hsum : hammingNorm (u ᵥ* G) + Z.card = n := by
      rw [add_comm]
      change (Finset.univ.filter fun j : Fin n ↦ (u ᵥ* G) j = 0).card +
        (Finset.univ.filter fun j : Fin n ↦ ¬ (u ᵥ* G) j = 0).card = n
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsub_iff : ∀ J : Finset (Fin n), (∀ j ∈ J, (u ᵥ* G) j = 0) ↔ J ⊆ Z := by
      intro J
      simp [Z, Finset.subset_iff]
    constructor
    · intro hle J hJ hJzero
      have hJZ : J ⊆ Z := (hsub_iff J).mp hJzero
      have hcard_le : k + δ ≤ Z.card := by
        rw [← hJ]
        exact Finset.card_le_card hJZ
      omega
    · intro hno
      by_contra hlt
      have hZ_ge : k + δ ≤ Z.card := by omega
      obtain ⟨J, hJZ, hJcard⟩ := Finset.exists_subset_card_eq hZ_ge
      exact hno J hJcard ((hsub_iff J).mpr hJZ)
  simp_rw [hzero_card, rank_submatrixCols_eq_iff_forall_vecMul]
  constructor
  · intro h J hJ u hu
    by_contra hu0
    exact h u hu0 J hJ hu
  · intro h u hu0 J hJ hu
    exact hu0 (h J hJ u hu)

end MinDistColumnRank

/-! ### 4. Edmonds Polynomial Matrix and Universal Nonvanishing Generator Matrix -/

section EdmondsMatrix

/-- The $k \times n$ symbolic **Edmonds matrix** $X = (x_{i, j})$ associated with a $k \times n$
binary matrix $M$, with entry $X_{i, j}$ at positions where $M_{i, j} = \text{true}$ and $0$ where
$M_{i, j} = \text{false}$. -/
noncomputable def edmondsMatrix (F : Type*) [CommRing F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) :
    Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) F) :=
  Matrix.of fun i j ↦ if M i j then MvPolynomial.X (i, j) else 0

/-- Defining equation for `edmondsMatrix`. -/
theorem edmondsMatrix_def (F : Type*) [CommRing F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) :
    edmondsMatrix F M = Matrix.of fun i j ↦ if M i j then MvPolynomial.X (i, j) else 0 := by
  rfl

/-- Entry evaluation of `edmondsMatrix F M`. -/
@[simp, grind =]
theorem edmondsMatrix_apply (F : Type*) [CommRing F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) (i : Fin k) (j : Fin n) :
    edmondsMatrix F M i j = if M i j then MvPolynomial.X (i, j) else 0 := by
  rfl

/-- A $k$-element column subset $J_0 \subseteq \mathrm{Fin}\, n$ admits a **perfect matching** in a
$k \times n$ binary matrix $M$ if $|J_0| = k$ and there exists an injective map
$f : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$ with $f(i) \in J_0$ and $M_{i, f(i)} = \text{true}$ for
all $i \in \mathrm{Fin}\, k$. -/
def HasMatchingIn {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (J₀ : Finset (Fin n)) : Prop :=
  J₀.card = k ∧
  ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i : Fin k, f i ∈ J₀ ∧ M i (f i) = true

/-- Defining equivalence for `HasMatchingIn`. -/
theorem hasMatchingIn_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (J₀ : Finset (Fin n)) :
    HasMatchingIn M J₀ ↔
      J₀.card = k ∧
      ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i : Fin k, f i ∈ J₀ ∧ M i (f i) = true := by
  rfl

/-- The monomial exponent $\sum_{r \in \mathrm{Fin}\, k} e_{(\sigma(r), g(r))}$ associated with a
row permutation $\sigma \in S_k$ and a column map $g : \mathrm{Fin}\, k \to \mathrm{Fin}\, n$. -/
private noncomputable def edmondsMonomial {k n : ℕ}
    (g : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) : (Fin k × Fin n) →₀ ℕ :=
  ∑ r : Fin k, Finsupp.single (σ r, g r) 1

/-- Coordinate evaluation of `edmondsMonomial g σ` at `(σ r₀, j)`. -/
private lemma edmondsMonomial_apply_perm {k n : ℕ}
    (g : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (r₀ : Fin k) (j : Fin n) :
    edmondsMonomial g σ (σ r₀, j) = if g r₀ = j then 1 else 0 := by
  classical
  simp only [edmondsMonomial, Finset.sum_apply']
  rw [Finset.sum_eq_single r₀]
  · simp [Finsupp.single_apply, eq_comm]
  · intro r _ hr
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (hr (σ.injective (Prod.mk.inj h).1)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ r₀)).elim

/-- Coordinate evaluation of `edmondsMonomial g σ` at any `(i₀, j₀) : Fin k × Fin n`. -/
private lemma edmondsMonomial_apply {k n : ℕ}
    (g : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (i₀ : Fin k) (j₀ : Fin n) :
    edmondsMonomial g σ (i₀, j₀) = if g (σ.symm i₀) = j₀ then 1 else 0 := by
  have h := edmondsMonomial_apply_perm g σ (σ.symm i₀) j₀
  rwa [Equiv.apply_symm_apply] at h

/-- When `g : Fin k → Fin n` is injective, distinct permutations $\sigma_1 \ne \sigma_2$ produce
distinct monomial exponents `edmondsMonomial g σ₁ ≠ edmondsMonomial g σ₂`. -/
private lemma edmondsMonomial_injective {k n : ℕ}
    {g : Fin k → Fin n} (hg : Function.Injective g) :
    Function.Injective (edmondsMonomial g) := by
  intro σ₁ σ₂ h
  ext i
  have hi := Finsupp.ext_iff.mp h (σ₁ i, g i)
  rw [edmondsMonomial_apply_perm, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim),
    edmondsMonomial_apply] at hi
  split_ifs at hi with heq
  have hsymm : σ₂.symm (σ₁ i) = i := hg heq
  have h12 : σ₁ i = σ₂ i := by
    have happ := congrArg σ₂ hsymm
    rwa [Equiv.apply_symm_apply] at happ
  exact congrArg Fin.val h12

/-- Product of `MvPolynomial.X (σ r, g r)` over `r ∈ s` equals the single monomial with exponent
`∑ r ∈ s, Finsupp.single (σ r, g r) 1`. -/
private lemma prod_X_eq_monomial {F : Type*} [CommRing F] {k n : ℕ}
    (g : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (s : Finset (Fin k)) :
    (∏ r ∈ s, (MvPolynomial.X (σ r, g r) : MvPolynomial (Fin k × Fin n) F)) =
      MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (σ r, g r) 1) (1 : F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Each permutation summand in the determinant expansion of `(edmondsMatrix F M).submatrix id g`
equals `MvPolynomial.monomial (edmondsMonomial g σ) 1` when `∀ r, M (σ r) (g r) = true`, and `0`
otherwise. -/
private lemma prod_edmondsMatrix_submatrix {F : Type*} [CommRing F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) (g : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    (∏ r : Fin k, (edmondsMatrix F M).submatrix id g (σ r) r) =
      if ∀ r : Fin k, M (σ r) (g r) = true then
        MvPolynomial.monomial (edmondsMonomial g σ) (1 : F)
      else 0 := by
  classical
  split_ifs with hall
  · have hcongr :
        (∏ r : Fin k, (edmondsMatrix F M).submatrix id g (σ r) r) =
          ∏ r : Fin k, (MvPolynomial.X (σ r, g r) : MvPolynomial (Fin k × Fin n) F) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [hall r]
    rw [hcongr]
    exact prod_X_eq_monomial g σ Finset.univ
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    simp [hr₀]

/-- **Edmonds matrix determinant nonvanishing**: over a nontrivial commutative ring $F$, if a
$k$-element column subset $J_0 \subseteq \mathrm{Fin}\, n$ satisfies `HasMatchingIn M J₀`, then for
any equivalence $e : \mathrm{Fin}\, k \simeq ↥J_0$, the $k \times k$ submatrix of
`edmondsMatrix F M` on the columns of $J_0$ has nonzero determinant. -/
theorem det_submatrix_edmondsMatrix_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool} {J₀ : Finset (Fin n)}
    (hM : HasMatchingIn M J₀) (e : Fin k ≃ ↥J₀) :
    ((edmondsMatrix F M).submatrix id (Subtype.val ∘ e)).det ≠ 0 := by
  rcases hM with ⟨_, f, hfinj, hf⟩
  let g : Fin k → Fin n := Subtype.val ∘ e
  have hginj : Function.Injective g := Subtype.val_injective.comp e.injective
  let f' : Fin k → ↥J₀ := fun i ↦ ⟨f i, (hf i).1⟩
  have hf'inj : Function.Injective f' := fun i₁ i₂ h ↦ hfinj (congrArg Subtype.val h)
  have hbij : Function.Bijective (e.symm ∘ f') :=
    Finite.injective_iff_bijective.mp (e.symm.injective.comp hf'inj)
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective (e.symm ∘ f') hbij
  let σ₀ : Equiv.Perm (Fin k) := τ.symm
  have hgr : ∀ r : Fin k, g r = f (σ₀ r) := by
    intro r
    have hτ : τ (σ₀ r) = e.symm (f' (σ₀ r)) := rfl
    have h1 : e (τ (σ₀ r)) = f' (σ₀ r) := by rw [hτ, Equiv.apply_symm_apply]
    have h2 : g r = (e (τ (σ₀ r))).1 := by simp [g, σ₀]
    rw [h2]
    exact congrArg Subtype.val h1
  -- Evaluate the coefficient of `edmondsMonomial g σ₀` in the determinant
  intro hdet0
  have hcoeff :
      (((edmondsMatrix F M).submatrix id (Subtype.val ∘ e)).det).coeff
        (edmondsMonomial g σ₀) = 0 := by
    rw [hdet0]
    rfl
  rw [Matrix.det_apply, MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single σ₀] at hcoeff
  · have hall₀ : ∀ r : Fin k, M (σ₀ r) (g r) = true := by
      intro r
      rw [hgr r]
      exact (hf (σ₀ r)).2
    rw [prod_edmondsMatrix_submatrix, ite_eq_left_iff.mpr (fun hne ↦ (hne hall₀).elim)] at hcoeff
    have hunit : (Equiv.Perm.sign σ₀ • (1 : F)) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hsign | hsign <;>
        simp [hsign]
    rw [Units.smul_def, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim), ← Units.smul_def] at hcoeff
    exact hunit hcoeff
  · intro σ _ hσ
    rw [prod_edmondsMatrix_submatrix]
    split_ifs with hall
    · have hne : edmondsMonomial g σ ≠ edmondsMonomial g σ₀ :=
        fun h ↦ hσ (edmondsMonomial_injective hginj h)
      rw [Units.smul_def, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), smul_zero]
    · simp
  · intro hnot
    exact (hnot (Finset.mem_univ σ₀)).elim

/-- **Coordinate degree bound for $k \times k$ submatrix determinants of `edmondsMatrix`**: for any
column subset $J_0 \subseteq \mathrm{Fin}\, n$ and any map $e : \mathrm{Fin}\, k \to ↥J_0$, the
degree of `((edmondsMatrix F M).submatrix id (Subtype.val ∘ e)).det` in the variable
$(i_0, j_0) \in \mathrm{Fin}\, k \times \mathrm{Fin}\, n$ is at most $1$ if $j_0 \in J_0$, and $0$
if $j_0 \notin J_0$. -/
theorem degreeOf_det_submatrix_edmondsMatrix_le {F : Type*} [CommRing F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) {J₀ : Finset (Fin n)} (e : Fin k → ↥J₀)
    (i₀ : Fin k) (j₀ : Fin n) :
    (((edmondsMatrix F M).submatrix id (Subtype.val ∘ e)).det).degreeOf (i₀, j₀) ≤
      if j₀ ∈ J₀ then 1 else 0 := by
  classical
  let g : Fin k → Fin n := Subtype.val ∘ e
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, Matrix.det_apply, MvPolynomial.coeff_sum] at hd
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [prod_edmondsMatrix_submatrix] at hσ
  split_ifs at hσ with hall
  · rw [Units.smul_def, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hσ
    split_ifs at hσ with hdeq
    · subst hdeq
      rw [edmondsMonomial_apply]
      split_ifs with hgj hj₀
      · exact le_rfl
      · exfalso
        apply hj₀
        rw [← hgj]
        exact (e (σ.symm i₀)).2
      · exact Nat.zero_le _
      · exact le_rfl
    · simp at hσ
  · simp at hσ

/-- The number of $k$-element subsets of $\mathrm{Fin}\, n$ containing a fixed element
$j_0 \in \mathrm{Fin}\, n$ (when $1 \le k$) equals $\binom{n - 1}{k - 1}$. -/
private lemma card_powersetCard_filter_mem {k n : ℕ} (hk : 1 ≤ k) (j₀ : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun J₀ ↦ j₀ ∈ J₀)).card =
      Nat.choose (n - 1) (k - 1) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).erase j₀).powersetCard (k - 1)).card =
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun J₀ ↦ j₀ ∈ J₀)).card := by
    refine Finset.card_bij (fun J' _ ↦ insert j₀ J') ?_ ?_ ?_
    · intro J' hJ'
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hJ'
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j₀ J'⟩
      rw [Finset.card_insert_of_notMem hJ'.1.2, hJ'.2, Nat.sub_add_cancel hk]
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hJ₁ hJ₂
      have h := congrArg (fun S : Finset (Fin n) ↦ S.erase j₀) heq
      simpa [Finset.erase_insert hJ₁.1.2, Finset.erase_insert hJ₂.1.2] using h
    · intro J₀ hJ₀
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ₀
      refine ⟨J₀.erase j₀, ?_, Finset.insert_erase hJ₀.2⟩
      rw [Finset.mem_powersetCard, Finset.subset_erase]
      refine ⟨⟨Finset.subset_univ _, Finset.notMem_erase j₀ J₀⟩, ?_⟩
      rw [Finset.card_erase_of_mem hJ₀.2, hJ₀.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j₀),
    Finset.card_univ, Fintype.card_fin]

/-- **Universal Nonvanishing Generator Matrix Theorem**: for any $1 \le k$, any $k \times n$
binary matrix $M$, and any finite field $F$ of cardinality $|F| > \binom{n - 1}{k - 1}$, there
exists a $k \times n$ matrix $G$ over $F$ supported by $M$ such that `(submatrixCols G J₀).rank = k`
for every $k$-element column subset $J_0 \subseteq \mathrm{Fin}\, n$ admitting a matching in $M$. -/
theorem exists_supported_matrix_rank_eq_of_card_gt_choose
    {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    (hk : 1 ≤ k) (M : Matrix (Fin k) (Fin n) Bool)
    (hq : Nat.choose (n - 1) (k - 1) < Fintype.card F) :
    ∃ G : Matrix (Fin k) (Fin n) F,
      IsSupportedBy G M ∧
      ∀ J₀ : Finset (Fin n), HasMatchingIn M J₀ → (submatrixCols G J₀).rank = k := by
  classical
  let 𝓜 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun J₀ ↦ HasMatchingIn M J₀
  let detPoly : Finset (Fin n) → MvPolynomial (Fin k × Fin n) F := fun J₀ ↦
    if h : J₀.card = k then
      ((edmondsMatrix F M).submatrix id (Subtype.val ∘ (J₀.orderIsoOfFin h).toEquiv)).det
    else 1
  have hdetPoly_eq : ∀ J₀ : Finset (Fin n), (h : J₀.card = k) →
      detPoly J₀ =
        ((edmondsMatrix F M).submatrix id (Subtype.val ∘ (J₀.orderIsoOfFin h).toEquiv)).det := by
    intro J₀ h
    dsimp [detPoly]
    split_ifs
    rfl
  let P : MvPolynomial (Fin k × Fin n) F := ∏ J₀ ∈ 𝓜, detPoly J₀
  have hP_ne_zero : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro J₀ hJ₀
    have hM : HasMatchingIn M J₀ := (Finset.mem_filter.mp hJ₀).2
    rw [hdetPoly_eq J₀ hM.1]
    exact det_submatrix_edmondsMatrix_ne_zero hM (J₀.orderIsoOfFin hM.1).toEquiv
  have hP_deg : ∀ v : Fin k × Fin n, P.degreeOf v < (Finset.univ : Finset F).card := by
    rintro ⟨i₀, j₀⟩
    rw [Finset.card_univ]
    refine lt_of_le_of_lt ?_ hq
    calc P.degreeOf (i₀, j₀)
        ≤ ∑ J₀ ∈ 𝓜, (detPoly J₀).degreeOf (i₀, j₀) :=
          MvPolynomial.degreeOf_prod_le (i₀, j₀) 𝓜 detPoly
      _ ≤ ∑ J₀ ∈ 𝓜, (if j₀ ∈ J₀ then 1 else 0) := by
          refine Finset.sum_le_sum fun J₀ hJ₀ ↦ ?_
          have hM : HasMatchingIn M J₀ := (Finset.mem_filter.mp hJ₀).2
          rw [hdetPoly_eq J₀ hM.1]
          exact degreeOf_det_submatrix_edmondsMatrix_le M (J₀.orderIsoOfFin hM.1).toEquiv i₀ j₀
      _ ≤ ∑ J₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (if j₀ ∈ J₀ then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun J₀ ↦ j₀ ∈ J₀)).card := by
          rw [Finset.card_filter]
      _ = Nat.choose (n - 1) (k - 1) := card_powersetCard_filter_mem hk j₀
  have hex_eval : ∃ a : (Fin k × Fin n) → F, MvPolynomial.eval a P ≠ 0 := by
    by_contra! hall_zero
    exact hP_ne_zero
      (MvPolynomial.eq_zero_of_degreeOf_lt_card_of_eval_eq_zero hP_deg
        (fun a _ ↦ hall_zero a))
  obtain ⟨a, ha⟩ := hex_eval
  let G : Matrix (Fin k) (Fin n) F := (edmondsMatrix F M).map (MvPolynomial.eval a)
  refine ⟨G, ?_, ?_⟩
  · rw [isSupportedBy_def]
    intro i j hMij
    change MvPolynomial.eval a (edmondsMatrix F M i j) = 0
    simp [hMij]
  · intro J₀ hM
    have hJ₀_mem : J₀ ∈ 𝓜 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hM.1⟩, hM⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at ha
    let e := (J₀.orderIsoOfFin hM.1).toEquiv
    have ha_J₀ := ha J₀ hJ₀_mem
    rw [hdetPoly_eq J₀ hM.1] at ha_J₀
    have hdet_eq :
        (G.submatrix id (Subtype.val ∘ e)).det =
          MvPolynomial.eval a (((edmondsMatrix F M).submatrix id (Subtype.val ∘ e)).det) :=
      (RingHom.map_det (MvPolynomial.eval a)
        ((edmondsMatrix F M).submatrix id (Subtype.val ∘ e))).symm
    apply rank_submatrixCols_eq_of_det_ne_zero (Subtype.val ∘ e) (fun r ↦ (e r).2)
    rw [hdet_eq]
    exact ha_J₀

end EdmondsMatrix

/-! ### 5. Support Generator Matrix Distance Conditions -/

section SupportMatrixDistance

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Condition (1) $\Rightarrow$ Condition (2)**: if $C \le (\mathrm{Fin}\, n \to F)$ is an
$[n, k]$ linear code ($1 \le k$, $\dim_F(C) = k$) with support generator matrix $M$ and minimum
Hamming distance $d_{\min}(C) \ge n - k + 1 - \delta$ (where $\delta \le n - k$), then $M$ satisfies
`HasColSupportBound M δ`. -/
theorem hasColSupportBound_of_isSupportGeneratorMatrix {k n δ : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool} {C : TauCeti.LinearCode F (Fin n)}
    (hk : 1 ≤ k) (hdim : Module.finrank F C = k) (hδ : δ ≤ n - k)
    (hM : IsSupportGeneratorMatrix M C)
    (hdist : n - k + 1 - δ ≤ (C : Set (Fin n → F)).hammingMinDist) :
    HasColSupportBound M δ := by
  rw [isSupportGeneratorMatrix_def] at hM
  rcases hM with ⟨G, hG, hsupp⟩
  have hkn : k ≤ n := by
    have hle := Submodule.finrank_le C
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    exact hle
  have hrank_all :=
    (le_hammingMinDist_iff_forall_rank_submatrixCols hk hdim hG hδ).mp hdist
  rw [hasColSupportBound_def]
  intro ℓ hℓ1 hℓk J hJcard
  let U : Finset (Fin k) := J.biUnion (colSupport M)
  have hJ_le : J.card ≤ k + δ := by omega
  have hkd_le : k + δ ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨J', hJJ', hJ'card⟩ := Finset.exists_superset_card_eq hJ_le hkd_le
  let Φ : (Fin k → F) →ₗ[F] (↥U → F) × (↥(J' \ J) → F) :=
    (coordProj F U).prod (submatrixCols G (J' \ J)).vecMulLinear
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have huU : coordProj F U u = 0 := congrArg Prod.fst hu
    have huDiff : (submatrixCols G (J' \ J)).vecMulLinear u = 0 := congrArg Prod.snd hu
    have hu_zero : ∀ j ∈ J', (u ᵥ* G) j = 0 := by
      intro j hj'
      by_cases hjJ : j ∈ J
      · change ∑ i : Fin k, u i * G i j = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ U
        · have hui : u i = 0 := by
            have h := congrFun huU ⟨i, hi⟩
            simpa using h
          rw [hui, zero_mul]
        · have hnot_col : i ∉ colSupport M j :=
            fun hcol ↦ hi (Finset.mem_biUnion.mpr ⟨j, hjJ, hcol⟩)
          rw [hsupp.eq_zero_of_notMem_colSupport hnot_col, mul_zero]
      · have hj_sdiff : j ∈ J' \ J := Finset.mem_sdiff.mpr ⟨hj', hjJ⟩
        have h := congrFun huDiff ⟨j, hj_sdiff⟩
        simpa using h
    exact (rank_submatrixCols_eq_iff_forall_vecMul G J').mp (hrank_all J' hJ'card) u hu_zero
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset hJJ', hJ'card, hJcard] at hfin_le
  change ℓ ≤ U.card
  omega

/-- Duality between column-support union and row-support union: for any
$I \subseteq \mathrm{Fin}\, k$ and $J \subseteq \mathrm{Fin}\, n$,
$\bigcup_{j \in J} C_M(j) \subseteq I^c$ if and only if
$J \subseteq (\bigcup_{i \in I} R_M(i))^c$. -/
private lemma biUnion_colSupport_subset_compl_iff {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    J.biUnion (colSupport M) ⊆ Iᶜ ↔ J ⊆ (I.biUnion (rowSupport M))ᶜ := by
  simp only [Finset.subset_iff, Finset.mem_compl, Finset.mem_biUnion,
    mem_colSupport_iff, mem_rowSupport_iff]
  constructor
  · intro h j hj ⟨i, hi, hM⟩
    exact h ⟨j, hj, hM⟩ hi
  · intro h i ⟨j, hj, hM⟩ hi
    exact h hj ⟨i, hi, hM⟩

/-- **Condition (2) $\Leftrightarrow$ Condition (3)**: for any $k \times n$ binary matrix $M$ with
$1 \le k \le n$ and $\delta \le n - k$, the column-support union bound `HasColSupportBound M δ`
holds if and only if the row-support union bound `HasRowSupportBound M δ` holds. -/
theorem hasColSupportBound_iff_hasRowSupportBound {k n δ : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : δ ≤ n - k) :
    HasColSupportBound M δ ↔ HasRowSupportBound M δ := by
  rw [hasColSupportBound_def, hasRowSupportBound_def]
  constructor
  · intro hcol I hI
    have hI1 : 1 ≤ I.card := Finset.Nonempty.card_pos hI
    have hIk : I.card ≤ k := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    by_contra hlt
    have hR_sum : (I.biUnion (rowSupport M)).card + (I.biUnion (rowSupport M))ᶜ.card = n := by
      have h := Finset.card_add_card_compl (I.biUnion (rowSupport M))
      rwa [Fintype.card_fin] at h
    have hℓ1 : 1 ≤ k - I.card + 1 := Nat.le_add_left 1 (k - I.card)
    have hℓk : k - I.card + 1 ≤ k :=
      (Nat.add_le_add_right (Nat.sub_le_sub_left hI1 k) 1).trans (Nat.sub_add_cancel hk).le
    have hℓ_le_compl : (k - I.card + 1) + δ ≤ (I.biUnion (rowSupport M))ᶜ.card := by omega
    obtain ⟨J, hJR, hJcard⟩ := Finset.exists_subset_card_eq hℓ_le_compl
    have hJ_col : J.biUnion (colSupport M) ⊆ Iᶜ :=
      (biUnion_colSupport_subset_compl_iff M I J).mpr hJR
    have hcol_le : (J.biUnion (colSupport M)).card ≤ Iᶜ.card := Finset.card_le_card hJ_col
    have hI_sum : I.card + Iᶜ.card = k := by
      have h := Finset.card_add_card_compl I
      rwa [Fintype.card_fin] at h
    have hcol_ge := hcol (k - I.card + 1) hℓ1 hℓk J hJcard
    omega
  · intro hrow ℓ hℓ1 hℓk J hJcard
    by_contra hlt
    have hC_sum : (J.biUnion (colSupport M)).card + (J.biUnion (colSupport M))ᶜ.card = k := by
      have h := Finset.card_add_card_compl (J.biUnion (colSupport M))
      rwa [Fintype.card_fin] at h
    have hI_card : k - ℓ + 1 ≤ (J.biUnion (colSupport M))ᶜ.card := by omega
    have hI_ne : (J.biUnion (colSupport M))ᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hJ_sub : J ⊆ ((J.biUnion (colSupport M))ᶜ.biUnion (rowSupport M))ᶜ := by
      rw [← biUnion_colSupport_subset_compl_iff, compl_compl]
    have hJ_le : J.card ≤ ((J.biUnion (colSupport M))ᶜ.biUnion (rowSupport M))ᶜ.card :=
      Finset.card_le_card hJ_sub
    have hR_sum :
        ((J.biUnion (colSupport M))ᶜ.biUnion (rowSupport M)).card +
          ((J.biUnion (colSupport M))ᶜ.biUnion (rowSupport M))ᶜ.card = n := by
      have h := Finset.card_add_card_compl ((J.biUnion (colSupport M))ᶜ.biUnion (rowSupport M))
      rwa [Fintype.card_fin] at h
    have hrow_ge := hrow (J.biUnion (colSupport M))ᶜ hI_ne
    omega

/-- **Hall matching lemma for `HasRowSupportBound`**: if a $k \times n$ binary matrix $M$ satisfies
`HasRowSupportBound M δ` (with $\delta \le n - k$), then every column subset
$J \subseteq \mathrm{Fin}\, n$ of cardinality $|J| = k + \delta$ contains a $k$-element subset
$J_0 \subseteq J$ admitting a perfect matching in $M$ (`HasMatchingIn M J₀`). -/
theorem exists_hasMatchingIn_subset_of_hasRowSupportBound {k n δ : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool}
    (hδ : δ ≤ n - k) (hrow : HasRowSupportBound M δ)
    {J : Finset (Fin n)} (hJ : J.card = k + δ) :
    ∃ J₀ ⊆ J, HasMatchingIn M J₀ := by
  rw [hasRowSupportBound_def] at hrow
  have hJn : J.card ≤ n := by
    have h := Finset.card_le_univ J
    rwa [Fintype.card_fin] at h
  let N : Fin k → Finset (Fin n) := fun i ↦ rowSupport M i ∩ J
  have hHall : ∀ I : Finset (Fin k), I.card ≤ (I.biUnion N).card := by
    intro I
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp
    · have hbi : I.biUnion N = I.biUnion (rowSupport M) ∩ J := by
        ext j
        simp only [N, Finset.mem_biUnion, Finset.mem_inter]
        exact ⟨fun ⟨i, hi, hjR, hjJ⟩ ↦ ⟨⟨i, hi, hjR⟩, hjJ⟩,
          fun ⟨⟨i, hi, hjR⟩, hjJ⟩ ↦ ⟨i, hi, hjR, hjJ⟩⟩
      rw [hbi]
      let A := I.biUnion (rowSupport M)
      change I.card ≤ (A ∩ J).card
      have hIk : I.card ≤ k := by
        have h := Finset.card_le_univ I
        rwa [Fintype.card_fin] at h
      have hA_ge : n - k + I.card - δ ≤ A.card := hrow I hIne
      have hunion_le : (A ∪ J).card ≤ n := by
        have h := Finset.card_le_univ (A ∪ J)
        rwa [Fintype.card_fin] at h
      have hinter_union := Finset.card_inter_add_card_union A J
      omega
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  refine ⟨Finset.univ.image f, ?_, ?_, f, hfinj, fun i ↦ ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, -, rfl⟩
    exact (Finset.mem_inter.mp (hf i)).2
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · refine ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), ?_⟩
    exact mem_rowSupport_iff.mp (Finset.mem_inter.mp (hf i)).1

/-- **Condition (2) $\Rightarrow$ Condition (1) over $|F| > \binom{n - 1}{k - 1}$**: if a
$k \times n$ binary matrix $M$ ($1 \le k \le n$, $\delta \le n - k$) satisfies
`HasColSupportBound M δ` and $|F| > \binom{n - 1}{k - 1}$, then there exists an $[n, k]$ linear code
$C \le (\mathrm{Fin}\, n \to F)$ with $\dim_F(C) = k$, `IsSupportGeneratorMatrix M C`, and
$d_{\min}(C) \ge n - k + 1 - \delta$. -/
theorem exists_code_of_hasColSupportBound [Fintype F] {k n δ : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : δ ≤ n - k)
    (hcol : HasColSupportBound M δ)
    (hq : Nat.choose (n - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      Module.finrank F C = k ∧
      IsSupportGeneratorMatrix M C ∧
      n - k + 1 - δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  have hrow : HasRowSupportBound M δ :=
    (hasColSupportBound_iff_hasRowSupportBound hk hkn hδ).mp hcol
  obtain ⟨G, hsupp, hGrank⟩ := exists_supported_matrix_rank_eq_of_card_gt_choose hk M hq
  have hrank_kd : ∀ J : Finset (Fin n), J.card = k + δ → (submatrixCols G J).rank = k := by
    intro J hJ
    obtain ⟨J₀, hJ₀J, hM⟩ := exists_hasMatchingIn_subset_of_hasRowSupportBound hδ hrow hJ
    exact rank_submatrixCols_eq_of_subset hJ₀J (hGrank J₀ hM)
  have hkd_le : k + δ ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨J_top, -, hJ_top⟩ := Finset.exists_subset_card_eq hkd_le
  have hG_full : G.rank = Fintype.card (Fin k) := by
    rw [rank_eq_card_row_iff_injective_vecMulLinear]
    have hinj_sub : Function.Injective (submatrixCols G J_top).vecMulLinear :=
      (rank_submatrixCols_eq_iff_injective G J_top).mp (hrank_kd J_top hJ_top)
    intro u₁ u₂ hu
    apply hinj_sub
    ext j
    change (u₁ ᵥ* submatrixCols G J_top) j = (u₂ ᵥ* submatrixCols G J_top) j
    rw [vecMul_submatrixCols, vecMul_submatrixCols]
    exact congrFun hu j.1
  rw [Fintype.card_fin] at hG_full
  let C : TauCeti.LinearCode F (Fin n) := G.generatedBy
  have hC_gen : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hC_dim : Module.finrank F C = k := by
    rw [Matrix.finrank_generatedBy, hG_full]
  refine ⟨C, hC_dim, (isSupportGeneratorMatrix_def M C).mpr ⟨G, hC_gen, hsupp⟩, ?_⟩
  exact (le_hammingMinDist_iff_forall_rank_submatrixCols hk hC_dim hC_gen hδ).mpr hrank_kd

/-- **Equivalence of the three support generator matrix distance conditions over an existential
field (`List.TFAE`)**: for any $k \times n$ binary matrix $M$ ($1 \le k \le n$, $\delta \le n - k$),
the existence of a field $F$ and an $[n, k]$ linear code $C$ over $F$ with support generator matrix
$M$ and minimum distance at least $n - k + 1 - \delta$ is equivalent to the column-support union
bound `HasColSupportBound M δ` and to the row-support union bound `HasRowSupportBound M δ`. -/
theorem supportGeneratorMatrix_dist_exists_field_tfae {k n δ : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : δ ≤ n - k) :
    [ ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (C : TauCeti.LinearCode F (Fin n)),
        Module.finrank F C = k ∧
        IsSupportGeneratorMatrix M C ∧
        n - k + 1 - δ ≤ (C : Set (Fin n → F)).hammingMinDist,
      HasColSupportBound M δ,
      HasRowSupportBound M δ ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨F, _, _, C, hdim, hM, hdist⟩
    exact hasColSupportBound_of_isSupportGeneratorMatrix hk hdim hδ hM hdist
  tfae_have 2 → 1 := by
    intro hcol
    obtain ⟨p, hp_ge, hp_prime⟩ :=
      Nat.exists_infinite_primes (Nat.choose (n - 1) (k - 1) + 1)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hq : Nat.choose (n - 1) (k - 1) < Fintype.card (ZMod p) := by
      rw [ZMod.card]
      omega
    obtain ⟨C, hdim, hM, hdist⟩ :=
      exists_code_of_hasColSupportBound (F := ZMod p) hk hkn hδ hcol hq
    exact ⟨ZMod p, inferInstance, inferInstance, C, hdim, hM, hdist⟩
  tfae_have 2 ↔ 3 := hasColSupportBound_iff_hasRowSupportBound hk hkn hδ
  tfae_finish

/-- **Equivalence of the three support generator matrix distance conditions over a fixed large
finite field (`List.TFAE`)**: for any $k \times n$ binary matrix $M$ ($1 \le k \le n$,
$\delta \le n - k$) and any finite field $F$ of size $|F| > \binom{n - 1}{k - 1}$, the existence
of an $[n, k]$ linear code over $F$ with support generator matrix $M$ and minimum distance at least
$n - k + 1 - \delta$ is equivalent to the column-support union bound `HasColSupportBound M δ` and
to the row-support union bound `HasRowSupportBound M δ`. -/
theorem supportGeneratorMatrix_dist_tfae [Fintype F] {k n δ : ℕ}
    (M : Matrix (Fin k) (Fin n) Bool)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : δ ≤ n - k)
    (hq : Nat.choose (n - 1) (k - 1) < Fintype.card F) :
    [ ∃ C : TauCeti.LinearCode F (Fin n),
        Module.finrank F C = k ∧
        IsSupportGeneratorMatrix M C ∧
        n - k + 1 - δ ≤ (C : Set (Fin n → F)).hammingMinDist,
      HasColSupportBound M δ,
      HasRowSupportBound M δ ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨C, hdim, hM, hdist⟩
    exact hasColSupportBound_of_isSupportGeneratorMatrix hk hdim hδ hM hdist
  tfae_have 2 → 1 := fun hcol ↦ exists_code_of_hasColSupportBound hk hkn hδ hcol hq
  tfae_have 2 ↔ 3 := hasColSupportBound_iff_hasRowSupportBound hk hkn hδ
  tfae_finish

end SupportMatrixDistance

/-! ### 6. Existence of Group Decodable Codes from Column-Support Bounds -/

section GroupDecodableExistence

/-- **Bucket matching extension lemma**: under the standing bucket assumptions
$\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$, $|S_i| = \alpha$, and $0 < \alpha \le \beta$, every
$\alpha$-element subset $J \subseteq \text{bucketCoords}(t, \beta, i_0)$ inside bucket $i_0$
extends to a $k$-element subset $J_0 \subseteq \mathrm{Fin}(t\beta)$ such that $J \subseteq J_0$ and
`HasMatchingIn (indicatorMatrix β S) J₀`. -/
theorem exists_hasMatchingIn_superset_of_subset_bucketCoords {k t α β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α) (hα : 0 < α) (hαβ : α ≤ β)
    (i₀ : Fin t) {J : Finset (Fin (t * β))}
    (hJ : J ⊆ bucketCoords t β i₀) (hJcard : J.card = α) :
    ∃ J₀ : Finset (Fin (t * β)), J ⊆ J₀ ∧ HasMatchingIn (indicatorMatrix β S) J₀ := by
  classical
  have hn_pos : 0 < t * β := Nat.mul_pos (Nat.zero_lt_of_lt i₀.2) (lt_of_lt_of_le hα hαβ)
  let j_def : Fin (t * β) := ⟨0, hn_pos⟩
  have hexi : ∀ x : Fin k, ∃ r : Fin t, x ∈ S r := by
    intro x
    have hx : x ∈ Finset.univ.biUnion S := by
      rw [hcov]
      exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨r, -, hxr⟩
    exact ⟨r, hxr⟩
  let bucketOf : Fin k → Fin t := fun x ↦
    if x ∈ S i₀ then i₀ else Classical.choose (hexi x)
  have hmem_bucketOf : ∀ x : Fin k, x ∈ S (bucketOf x) := by
    intro x
    dsimp [bucketOf]
    split_ifs with hx
    · exact hx
    · exact Classical.choose_spec (hexi x)
  let I : Fin t → Finset (Fin k) := fun r ↦
    Finset.univ.filter fun x : Fin k ↦ bucketOf x = r
  have hI_sub : ∀ r : Fin t, I r ⊆ S r := by
    intro r x hx
    rw [Finset.mem_filter] at hx
    rw [← hx.2]
    exact hmem_bucketOf x
  have hI_i₀ : I i₀ = S i₀ := by
    ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← h]
      exact hmem_bucketOf x
    · intro hx
      simp [bucketOf, hx]
  have hI_le_β : ∀ r : Fin t, (I r).card ≤ (bucketCoords t β r).card := by
    intro r
    rw [card_bucketCoords]
    exact (Finset.card_le_card (hI_sub r)).trans ((hS r).trans_le hαβ)
  have hex_J' : ∀ r : Fin t,
      ∃ J' : Finset (Fin (t * β)), J' ⊆ bucketCoords t β r ∧ J'.card = (I r).card := by
    intro r
    by_cases hr : r = i₀
    · subst hr
      exact ⟨J, hJ, by rw [hI_i₀, hS r, hJcard]⟩
    · obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq (hI_le_β r)
      exact ⟨J', hJ'sub, hJ'card⟩
  let J' : Fin t → Finset (Fin (t * β)) := fun r ↦
    if r = i₀ then J else Classical.choose (hex_J' r)
  have hJ'_sub : ∀ r : Fin t, J' r ⊆ bucketCoords t β r := by
    intro r
    dsimp [J']
    split_ifs with hr
    · subst hr
      exact hJ
    · exact (Classical.choose_spec (hex_J' r)).1
  have hJ'_card : ∀ r : Fin t, (J' r).card = (I r).card := by
    intro r
    dsimp [J']
    split_ifs with hr
    · subst hr
      rw [hI_i₀, hS r, hJcard]
    · exact (Classical.choose_spec (hex_J' r)).2
  let e : ∀ r : Fin t, ↥(I r) ≃ ↥(J' r) := fun r ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hJ'_card r])
  let f_on : Fin t → Fin k → Fin (t * β) := fun r x ↦
    if hx : x ∈ I r then (e r ⟨x, hx⟩).1 else j_def
  let f : Fin k → Fin (t * β) := fun x ↦ f_on (bucketOf x) x
  have hmem_I_bucketOf : ∀ x : Fin k, x ∈ I (bucketOf x) :=
    fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  have hf_eq : ∀ x : Fin k,
      f x = (e (bucketOf x) ⟨x, hmem_I_bucketOf x⟩).1 := by
    intro x
    change f_on (bucketOf x) x = _
    dsimp [f_on]
    split_ifs with hx
    · rfl
    · exact (hx (hmem_I_bucketOf x)).elim
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfx
    have h₁ : f x₁ ∈ bucketCoords t β (bucketOf x₁) := by
      rw [hf_eq x₁]
      exact hJ'_sub (bucketOf x₁) (e (bucketOf x₁) _).2
    have h₂ : f x₂ ∈ bucketCoords t β (bucketOf x₂) := by
      rw [hf_eq x₂]
      exact hJ'_sub (bucketOf x₂) (e (bucketOf x₂) _).2
    rw [hfx] at h₁
    have hbucket_eq : bucketOf x₁ = bucketOf x₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_bucketCoords hne) h₁ h₂
    let r := bucketOf x₁
    have hx₁ : x₁ ∈ I r := hmem_I_bucketOf x₁
    have hx₂ : x₂ ∈ I r := Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hbucket_eq.symm⟩
    have hfx₁ : f x₁ = (e r ⟨x₁, hx₁⟩).1 := hf_eq x₁
    have hfx₂ : f x₂ = (e r ⟨x₂, hx₂⟩).1 := by
      change f_on (bucketOf x₂) x₂ = _
      rw [← hbucket_eq]
      dsimp [f_on]
      split_ifs with hx
      · rfl
      · exact (hx hx₂).elim
    rw [hfx₁, hfx₂] at hfx
    exact congrArg Subtype.val ((e r).injective (Subtype.ext hfx))
  let J₀ : Finset (Fin (t * β)) := Finset.univ.biUnion J'
  have hf_mem : ∀ x : Fin k, f x ∈ J₀ ∧ indicatorMatrix β S x (f x) = true := by
    intro x
    have hfx_J' : f x ∈ J' (bucketOf x) := by
      rw [hf_eq x]
      exact (e (bucketOf x) _).2
    have hfx_bucket : f x ∈ bucketCoords t β (bucketOf x) := hJ'_sub (bucketOf x) hfx_J'
    refine ⟨Finset.mem_biUnion.mpr ⟨bucketOf x, Finset.mem_univ _, hfx_J'⟩, ?_⟩
    rw [indicatorMatrix_apply, decide_eq_true_eq]
    exact ⟨bucketOf x, hfx_bucket, hmem_bucketOf x⟩
  have hJ₀_eq_image : J₀ = Finset.univ.image f := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_biUnion.mp hj with ⟨r, -, hjr⟩
      let x := ((e r).symm ⟨j, hjr⟩).1
      have hxI : x ∈ I r := ((e r).symm ⟨j, hjr⟩).2
      have hbx : bucketOf x = r := (Finset.mem_filter.mp hxI).2
      rw [Finset.mem_image]
      refine ⟨x, Finset.mem_univ x, ?_⟩
      change f_on (bucketOf x) x = j
      rw [hbx]
      dsimp [f_on]
      split_ifs
      exact congrArg Subtype.val ((e r).apply_symm_apply ⟨j, hjr⟩)
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨x, -, rfl⟩
      exact (hf_mem x).1
  refine ⟨J₀, ?_, ?_, f, hfinj, hf_mem⟩
  · intro j hj
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
    simpa [J'] using hj
  · rw [hJ₀_eq_image, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- **Existence of $(\mathcal{N}, \mathcal{S})$-group decodable codes from column-support bounds**:
under the standing bucket assumptions $1 \le k$, $\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$,
$|S_i| = \alpha$, $0 < \alpha < \beta$, and $\delta \le t\beta - k$, if `indicatorMatrix β S`
satisfies `HasColSupportBound (indicatorMatrix β S) δ` and the finite field $F$ has cardinality
$|F| > \binom{t\beta - 1}{k - 1}$, then there exists an $(\mathcal{N}, \mathcal{S})$-group decodable
code $C \le (\mathrm{Fin}(t\beta) \to F)$ with minimum Hamming distance
$d_{\min}(C) \ge t\beta - k + 1 - \delta$. -/
theorem exists_groupDecodableCodeFor_of_hasColSupportBound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t α β δ : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hk : 1 ≤ k) (hcov : Finset.univ.biUnion S = Finset.univ)
    (hS : ∀ i : Fin t, (S i).card = α) (hα : 0 < α) (hαβ : α < β)
    (hδ : δ ≤ t * β - k)
    (hcol : HasColSupportBound (indicatorMatrix β S) δ)
    (hq : Nat.choose (t * β - 1) (k - 1) < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (t * β)),
      IsGroupDecodableCodeFor S C ∧
      t * β - k + 1 - δ ≤ (C : Set (Fin (t * β) → F)).hammingMinDist := by
  have hkn : k ≤ t * β := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.biUnion S).card := by rw [hcov]
      _ ≤ ∑ i : Fin t, (S i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin t, α := Finset.sum_congr rfl fun i _ ↦ hS i
      _ = t * α := by simp
      _ ≤ t * β := Nat.mul_le_mul_left t (le_of_lt hαβ)
  have hrow : HasRowSupportBound (indicatorMatrix β S) δ :=
    (hasColSupportBound_iff_hasRowSupportBound hk hkn hδ).mp hcol
  obtain ⟨G, hsupp, hGrank⟩ :=
    exists_supported_matrix_rank_eq_of_card_gt_choose hk (indicatorMatrix β S) hq
  have hrank_kd : ∀ J : Finset (Fin (t * β)),
      J.card = k + δ → (submatrixCols G J).rank = k := by
    intro J hJ
    obtain ⟨J₀, hJ₀J, hM⟩ := exists_hasMatchingIn_subset_of_hasRowSupportBound hδ hrow hJ
    exact rank_submatrixCols_eq_of_subset hJ₀J (hGrank J₀ hM)
  have hrank_bucket : ∀ (i : Fin t) (J : Finset (Fin (t * β))),
      J ⊆ bucketCoords t β i → J.card = α → (submatrixCols G J).rank = α := by
    intro i J hJ hJcard
    obtain ⟨J₀, hJJ₀, hM⟩ :=
      exists_hasMatchingIn_superset_of_subset_bucketCoords hcov hS hα (le_of_lt hαβ) i hJ hJcard
    have hrank_J₀ : (submatrixCols G J₀).rank = J₀.card := by
      rw [hM.1]
      exact hGrank J₀ hM
    rw [← hJcard]
    exact rank_submatrixCols_eq_card_of_subset hJJ₀ hrank_J₀
  let C : TauCeti.LinearCode F (Fin (t * β)) := G.generatedBy
  have hC_gen : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hGDC : IsGroupDecodableCodeFor S C :=
    (isGroupDecodableCodeFor_iff_exists_generatorMatrix hcov hS hα hαβ C).mpr
      ⟨G, hC_gen, hsupp, hrank_bucket⟩
  have hC_dim : Module.finrank F C = k := hGDC.finrank_eq
  refine ⟨C, hGDC, ?_⟩
  exact (le_hammingMinDist_iff_forall_rank_submatrixCols hk hC_dim hC_gen hδ).mpr hrank_kd

/-! #### Benchmark $7 \times 40$ matching extension example from Appendix B -/

/-- The $3$-element subset $J = \{0, 2, 4\} \subseteq J_0 = \text{bucketCoords}(8, 5, 0)$ (in
0-indexed coordinates, corresponding to $\{1, 3, 5\} \subseteq \{1, \dots, 5\}$) in the
$7 \times 40$ indicator matrix example. -/
def appendixBJ : Finset (Fin 40) :=
  {0, 2, 4}

/-- The $7$-element extended column subset $J_0 = \{0, 2, 4, 5, 6, 7, 10\} \subseteq
\mathrm{Fin}\, 40$ (in 0-indexed coordinates, corresponding to
$\{1, 3, 5\} \cup \{6, 7, 8\} \cup \{11\}$) in the $7 \times 40$ indicator matrix example. -/
def appendixBJ0 : Finset (Fin 40) :=
  {0, 2, 4, 5, 6, 7, 10}

/-- Verification of the $7 \times 40$ matching extension example for
`S := colSupport exampleMatrixA` ($\alpha = 3, k = 7, t = 8, \beta = 5$):
$J = \{0, 2, 4\} \subseteq \text{bucketCoords}(8, 5, 0)$, $J \subseteq J_0$,
$I_0 = S_0 = \{0, 3, 5\}$, $I_1 = S_1 \setminus S_0 = \{1, 4, 6\}$,
$I_2 = S_2 \setminus (S_0 \cup S_1) = \{2\}$, and `appendixBJ0` admits a perfect matching in
`indicatorMatrix 5 (colSupport exampleMatrixA)`. -/
theorem appendixB_example_properties :
    appendixBJ ⊆ bucketCoords 8 5 0 ∧
    appendixBJ.card = 3 ∧
    appendixBJ ⊆ appendixBJ0 ∧
    appendixBJ0.card = 7 ∧
    colSupport exampleMatrixA 0 = {0, 3, 5} ∧
    colSupport exampleMatrixA 1 \ colSupport exampleMatrixA 0 = {1, 4, 6} ∧
    colSupport exampleMatrixA 2 \
      (colSupport exampleMatrixA 0 ∪ colSupport exampleMatrixA 1) = {2} ∧
    HasMatchingIn (indicatorMatrix 5 (colSupport exampleMatrixA)) appendixBJ0 := by
  simp only [bucketCoords_def, colSupport_def, indicatorMatrix_def, exampleMatrixA_def,
    HasMatchingIn]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨by decide, ![0, 5, 10, 2, 6, 4, 7], by decide, by decide⟩

end GroupDecodableExistence

end Papers.arxiv_1502_00842
