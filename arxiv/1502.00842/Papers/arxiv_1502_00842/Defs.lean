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

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Definitions and Basic Properties of Group Decodable Codes and Support Generator Matrices

This module formalizes the foundational definitions, structural properties, and benchmark examples
from Wentu Song, Son Hoang Dau, and Chau Yuen, *"Erasure codes with symbol locality and group
decodability for distributed storage"* (`arXiv:1502.00842`, 2015-07-28 revision):

1. **Coordinate projection $\psi_S$**: linear restriction `coordProj` from $F^k$ to $F^S$ and its
   surjectivity.
2. **Bucket coordinate blocks $J_i$ and column submatrices $A_J$**: the interval partition
   `bucketCoords t β i` of `Fin (t * β)` into $t$ blocks of size $\beta$, the canonical equivalence
   `bucketCoordsEquiv`, and column restriction `submatrixCols`.
3. **Group Decodable Codes (GDCs)**:
   * heterogeneous $(\mathcal{N}, \mathcal{S})$-group decodable codes (`IsHeteroGroupDecodableCode`)
     on $\Sigma_{i : \mathrm{Fin}\, t} \mathrm{Fin}(N_i)$, injectivity of the global encoding map,
     dimension identity $\dim_F(C) = k$, and the exact minimum-distance formula
     $d_{\min}(C) = \min_{i \in [t]}(n_i - |S_i| + 1)$ in the pairwise-disjoint direct-sum case;
   * uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable codes (`IsGroupDecodableCodeFor`)
     on `Fin (t * β)`, dimension identity $\dim_F(C) = k$, MDS property of each punctured bucket
     code, and group decodability (Property P2) from any $|S_i|$ coordinates of bucket $i$;
   * parameter-based $(\alpha, \beta, k, t)$-group decodable codes (`IsParamGroupDecodableCode`),
     parameter inequality $\lfloor t\alpha / k \rfloor \ge 1$, all-symbol locality
     $(\alpha, \beta - \alpha + 1)$ (Property P1), and the resulting locally repairable code
     minimum-distance bound.
4. **Binary matrix combinatorics and support generator matrices**:
   * row and column supports (`rowSupport`, `colSupport`), minimum row weight (`minRowWeight`),
     minimal rows (`minimalRows`), row repetition numbers (`rowRepetition`), and maximum minimal-row
     repetition (`maxMinRowRepetition`), verified on the $7 \times 8$ benchmark matrix
     `exampleMatrixA`;
   * matrix support compatibility (`IsSupportedBy`) and support generator matrices
     (`IsSupportGeneratorMatrix`);
   * incidence matrix $M_0$ (`incidenceMatrix`) and indicator matrix $M$ (`indicatorMatrix`) of a
     bucket family $\mathcal{S}$, together with their row and column support identities;
   * column-support and row-support distance conditions (`HasColSupportBound`,
     `HasRowSupportBound`);
   * the $(4, 6, 6, 3)$ group decodable code bucket configuration `fig2Buckets`.

## Main declarations

* `Papers.arxiv_1502_00842.coordProj`, `Papers.arxiv_1502_00842.coordProj_surjective`
* `Papers.arxiv_1502_00842.bucketCoords`, `Papers.arxiv_1502_00842.bucketCoordsEquiv`,
  `Papers.arxiv_1502_00842.bucketConcatEquiv`, `Papers.arxiv_1502_00842.submatrixCols`
* `Papers.arxiv_1502_00842.IsHeteroGroupDecodableCode`,
  `Papers.arxiv_1502_00842.IsHeteroGroupDecodableCode.hammingMinDist_eq_of_pairwiseDisjoint`
* `Papers.arxiv_1502_00842.IsGroupDecodableCodeFor`,
  `Papers.arxiv_1502_00842.isGroupDecodableCodeFor_iff_isHeteroGroupDecodableCode_reindex`,
  `Papers.arxiv_1502_00842.IsGroupDecodableCodeFor.puncture_bucketCoords_isMDS`,
  `Papers.arxiv_1502_00842.IsGroupDecodableCodeFor.isInformationSet_puncture_of_subset`,
  `Papers.arxiv_1502_00842.IsGroupDecodableCodeFor.coordProj_eq_of_eq_on_subset_bucketCoords`,
  `Papers.arxiv_1502_00842.IsGroupDecodableCodeFor.exists_bucket_decoder`
* `Papers.arxiv_1502_00842.IsParamGroupDecodableCode`,
  `Papers.arxiv_1502_00842.IsParamGroupDecodableCode.le_mul_and_one_le_div`,
  `Papers.arxiv_1502_00842.IsParamGroupDecodableCode.hasAllSymbolLocality`,
  `Papers.arxiv_1502_00842.IsParamGroupDecodableCode.hammingMinDist_le_localityBound`
* `Papers.arxiv_1502_00842.rowSupport`, `Papers.arxiv_1502_00842.colSupport`,
  `Papers.arxiv_1502_00842.minRowWeight`, `Papers.arxiv_1502_00842.minimalRows`,
  `Papers.arxiv_1502_00842.rowRepetition`, `Papers.arxiv_1502_00842.maxMinRowRepetition`
* `Papers.arxiv_1502_00842.exampleMatrixA`, `Papers.arxiv_1502_00842.exampleMatrixA_properties`
* `Papers.arxiv_1502_00842.IsSupportedBy`, `Papers.arxiv_1502_00842.IsSupportGeneratorMatrix`,
  `Papers.arxiv_1502_00842.incidenceMatrix`, `Papers.arxiv_1502_00842.indicatorMatrix`,
  `Papers.arxiv_1502_00842.HasColSupportBound`, `Papers.arxiv_1502_00842.HasRowSupportBound`
* `Papers.arxiv_1502_00842.fig2Buckets`, `Papers.arxiv_1502_00842.fig2Buckets_properties`

## Source correspondence

* `group_decodable_code.tex`:
  * Section I, Properties (P1)–(P2), Eq. (1), Fig. 2
    (`\label{fg-ex-code2}`, `itrust-fig.4`).
  * Section II, Eq. (2), Definition 1 (`\label{gdc}`, Eq. (3)
    `\label{gdc-ec-fun}`), pairwise-disjoint direct-sum distance formula (lines 308–311),
    Definition 2, Remark 3.
  * Section III, Eq. (5), Eqs. (6)–(7), Example 6, Definition 7,
    Definition 8, Remark 9, Lemma 12 conditions
    (2)–(3).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1502_00842

/-! ### 1. Coordinate projection $\psi_S$ -/

section CoordProj

/-- Linear coordinate projection $\psi_S : F^k \to F^S$ restricting a message vector
$x : \mathrm{Fin}\, k \to F$ to a subset of coordinates $S \subseteq \mathrm{Fin}\, k$. -/
def coordProj (F : Type*) [Semiring F] {k : ℕ} (S : Finset (Fin k)) :
    (Fin k → F) →ₗ[F] (↥S → F) :=
  LinearMap.funLeft F F (Subtype.val : ↥S → Fin k)

/-- Defining equation for `coordProj`. -/
theorem coordProj_def (F : Type*) [Semiring F] {k : ℕ} (S : Finset (Fin k)) :
    coordProj F S = LinearMap.funLeft F F (Subtype.val : ↥S → Fin k) := by
  rfl

/-- Coordinate evaluation of `coordProj F S x` at `i : ↥S`. -/
@[simp, grind =]
theorem coordProj_apply (F : Type*) [Semiring F] {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → F) (i : ↥S) :
    coordProj F S x i = x i.1 := by
  rfl

/-- The coordinate projection $\psi_S : F^k \to F^S$ is surjective for every coordinate subset
$S \subseteq \mathrm{Fin}\, k$. -/
theorem coordProj_surjective (F : Type*) [Semiring F] {k : ℕ} (S : Finset (Fin k)) :
    Function.Surjective (coordProj F S) := by
  intro y
  refine ⟨fun j ↦ if h : j ∈ S then y ⟨j, h⟩ else 0, ?_⟩
  ext i
  simp [i.2]

end CoordProj

/-! ### 2. Bucket coordinate blocks $J_i$ and column submatrices $A_J$ -/

section BucketCoords

/-- The $i$-th bucket coordinate block
$J_i = \{j \in \mathrm{Fin}(t\beta) \mid i\beta \le j < (i + 1)\beta\}$ (in 0-indexed coordinates).
-/
def bucketCoords (t β : ℕ) (i : Fin t) : Finset (Fin (t * β)) :=
  Finset.univ.filter fun j : Fin (t * β) ↦ i.1 * β ≤ j.1 ∧ j.1 < (i.1 + 1) * β

/-- Defining equation for `bucketCoords`. -/
theorem bucketCoords_def (t β : ℕ) (i : Fin t) :
    bucketCoords t β i =
      Finset.univ.filter fun j : Fin (t * β) ↦ i.1 * β ≤ j.1 ∧ j.1 < (i.1 + 1) * β := by
  rfl

/-- Membership in the $i$-th bucket coordinate block `bucketCoords t β i`. -/
@[simp, grind =]
theorem mem_bucketCoords_iff {t β : ℕ} {i : Fin t} {j : Fin (t * β)} :
    j ∈ bucketCoords t β i ↔ i.1 * β ≤ j.1 ∧ j.1 < (i.1 + 1) * β := by
  simp [bucketCoords_def]

/-- When $\beta > 0$, a coordinate $j \in \mathrm{Fin}(t\beta)$ lies in `bucketCoords t β i` if and
only if $\lfloor j / \beta \rfloor = i$. -/
theorem mem_bucketCoords_iff_div_eq {t β : ℕ} (hβ : 0 < β) {i : Fin t} {j : Fin (t * β)} :
    j ∈ bucketCoords t β i ↔ j.1 / β = i.1 := by
  rw [mem_bucketCoords_iff]
  have hdiv : (j.1 / β) * β + j.1 % β = j.1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j.1 β
  have hmod : j.1 % β < β := Nat.mod_lt j.1 hβ
  have hstep : (i.1 + 1) * β = i.1 * β + β := by ring
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (j.1 / β + 1) * β ≤ i.1 * β := Nat.mul_le_mul_right β hlt
      have hexp : (j.1 / β + 1) * β = (j.1 / β) * β + β := by ring
      omega
    · have hmul : (i.1 + 1) * β ≤ (j.1 / β) * β := Nat.mul_le_mul_right β hgt
      omega
  · intro heq
    rw [heq] at hdiv
    omega

/-- Canonical equivalence $\mathrm{Fin}\, \beta \simeq \text{bucketCoords}(t, \beta, i)$ sending
$r \in \mathrm{Fin}\, \beta$ to $i\beta + r$. -/
def bucketCoordsEquiv (t β : ℕ) (i : Fin t) : Fin β ≃ ↥(bucketCoords t β i) where
  toFun r :=
    ⟨⟨i.1 * β + r.1, by
        have hmul : (i.1 + 1) * β ≤ t * β := Nat.mul_le_mul_right β i.2
        have hexp : (i.1 + 1) * β = i.1 * β + β := by ring
        have hr : r.1 < β := r.2
        omega⟩,
      by
        rw [mem_bucketCoords_iff]
        have hexp : (i.1 + 1) * β = i.1 * β + β := by ring
        have hr : r.1 < β := r.2
        dsimp
        omega⟩
  invFun j :=
    ⟨j.1.1 - i.1 * β, by
      have hj := mem_bucketCoords_iff.mp j.2
      have hexp : (i.1 + 1) * β = i.1 * β + β := by ring
      omega⟩
  left_inv r := by
    ext
    change i.1 * β + r.1 - i.1 * β = r.1
    omega
  right_inv j := by
    ext
    change i.1 * β + (j.1.1 - i.1 * β) = j.1.1
    have hj := (mem_bucketCoords_iff.mp j.2).1
    omega

/-- Canonical concatenation equivalence `(Σ _ : Fin t, Fin β) ≃ Fin (t * β)` sending
`⟨i, r⟩` to the $r$-th coordinate of bucket `i`, namely `(bucketCoordsEquiv t β i r).1`. -/
def bucketConcatEquiv (t β : ℕ) : (Σ _ : Fin t, Fin β) ≃ Fin (t * β) :=
  (Equiv.sigmaEquivProd (Fin t) (Fin β)).trans finProdFinEquiv

/-- Defining equation for `bucketConcatEquiv`. -/
theorem bucketConcatEquiv_def (t β : ℕ) :
    bucketConcatEquiv t β = (Equiv.sigmaEquivProd (Fin t) (Fin β)).trans finProdFinEquiv := by
  rfl

/-- Applying `bucketConcatEquiv t β` to `⟨i, r⟩` agrees with `(bucketCoordsEquiv t β i r).1`. -/
@[simp, grind =]
theorem bucketConcatEquiv_apply (t β : ℕ) (i : Fin t) (r : Fin β) :
    bucketConcatEquiv t β ⟨i, r⟩ = (bucketCoordsEquiv t β i r).1 := by
  ext
  change (finProdFinEquiv (i, r)).1 = i.1 * β + r.1
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Each bucket coordinate block `bucketCoords t β i` has cardinality $\beta$. -/
@[simp, grind =]
theorem card_bucketCoords (t β : ℕ) (i : Fin t) :
    (bucketCoords t β i).card = β := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (bucketCoordsEquiv t β i), Fintype.card_fin]

/-- Distinct bucket indices $i_1 \ne i_2$ yield disjoint coordinate blocks `bucketCoords t β i₁`
and `bucketCoords t β i₂`. -/
theorem disjoint_bucketCoords {t β : ℕ} {i₁ i₂ : Fin t} (hne : i₁ ≠ i₂) :
    Disjoint (bucketCoords t β i₁) (bucketCoords t β i₂) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_bucketCoords_iff] at hj1 hj2
  apply hne
  ext
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hmul : (i₁.1 + 1) * β ≤ i₂.1 * β := Nat.mul_le_mul_right β hlt
    omega
  · exact heq
  · have hmul : (i₂.1 + 1) * β ≤ i₁.1 * β := Nat.mul_le_mul_right β hgt
    omega

/-- The bucket coordinate blocks `bucketCoords t β i` cover `Fin (t * β)`. -/
theorem biUnion_bucketCoords (t β : ℕ) :
    Finset.univ.biUnion (bucketCoords t β) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · have hj := j.2
    omega
  · have hlt : j.1 / β < t := by
      by_contra hge
      have hle : t ≤ j.1 / β := le_of_not_gt hge
      have hmul : t * β ≤ (j.1 / β) * β := Nat.mul_le_mul_right β hle
      have hdiv_le : (j.1 / β) * β ≤ j.1 := Nat.div_mul_le_self j.1 β
      have hj := j.2
      omega
    refine ⟨⟨j.1 / β, hlt⟩, ?_⟩
    rw [mem_bucketCoords_iff_div_eq hβ]

/-- Every coordinate $j \in \mathrm{Fin}(t\beta)$ (with $\beta > 0$) belongs to a unique bucket
`bucketCoords t β i`. -/
theorem existsUnique_mem_bucketCoords {t β : ℕ} (hβ : 0 < β) (j : Fin (t * β)) :
    ∃! i : Fin t, j ∈ bucketCoords t β i := by
  have hj_mem : j ∈ Finset.univ.biUnion (bucketCoords t β) := by
    rw [biUnion_bucketCoords]
    exact Finset.mem_univ j
  rcases Finset.mem_biUnion.mp hj_mem with ⟨i, -, hi⟩
  refine ⟨i, hi, fun i' hi' ↦ ?_⟩
  rw [mem_bucketCoords_iff_div_eq hβ] at hi hi'
  exact Fin.ext (hi'.symm.trans hi)

/-- The column submatrix $A_J$ of a matrix $A$ formed by the columns indexed by $J$. -/
def submatrixCols {ρ ι R : Type*} (A : Matrix ρ ι R) (J : Finset ι) : Matrix ρ ↥J R :=
  A.submatrix id Subtype.val

/-- Defining equation for `submatrixCols`. -/
theorem submatrixCols_def {ρ ι R : Type*} (A : Matrix ρ ι R) (J : Finset ι) :
    submatrixCols A J = A.submatrix id Subtype.val := by
  rfl

/-- Entry evaluation of `submatrixCols A J`. -/
@[simp, grind =]
theorem submatrixCols_apply {ρ ι R : Type*} (A : Matrix ρ ι R) (J : Finset ι)
    (r : ρ) (j : ↥J) :
    submatrixCols A J r j = A r j.1 := by
  rfl

end BucketCoords

/-! ### 3. Group Decodable Codes (Definitions 1 & 2, Remark 3, Properties P1 & P2) -/

section GroupDecodableCodes

variable {F : Type*} [Field F]

/-- General heterogeneous $(\mathcal{N}, \mathcal{S})$-group decodable code on the disjoint union
$\Sigma_{i : \mathrm{Fin}\, t} \mathrm{Fin}(N_i)$ of $t$ buckets of lengths $N_0, \dots, N_{t-1}$:
$\bigcup_{i=0}^{t-1} S_i = \mathrm{Fin}\, k$, $|S_i| < N_i$ for each $i$, and $C$ is the range of
an encoding map $x \mapsto (f_i(\psi_{S_i}(x)))_{i \in \mathrm{Fin}\, t}$ where each $f_i$ is an
injective linear encoding map of an $[N_i, |S_i|]$ MDS code. -/
def IsHeteroGroupDecodableCode [DecidableEq F] {k t : ℕ}
    (N : Fin t → ℕ) (S : Fin t → Finset (Fin k))
    (C : TauCeti.LinearCode F (Σ i : Fin t, Fin (N i))) : Prop :=
  Finset.univ.biUnion S = Finset.univ ∧
  (∀ i : Fin t, (S i).card < N i) ∧
  ∃ f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (Fin (N i) → F),
    (∀ i : Fin t, Function.Injective (f i) ∧ TauCeti.IsMDS (LinearMap.range (f i))) ∧
    ∃ enc : (Fin k → F) →ₗ[F] ((Σ i : Fin t, Fin (N i)) → F),
      LinearMap.range enc = C ∧
      ∀ (x : Fin k → F) (i : Fin t) (j : Fin (N i)),
        enc x ⟨i, j⟩ = f i (coordProj F (S i) x) j

/-- Defining equivalence for `IsHeteroGroupDecodableCode`. -/
theorem isHeteroGroupDecodableCode_def [DecidableEq F] {k t : ℕ}
    (N : Fin t → ℕ) (S : Fin t → Finset (Fin k))
    (C : TauCeti.LinearCode F (Σ i : Fin t, Fin (N i))) :
    IsHeteroGroupDecodableCode N S C ↔
      Finset.univ.biUnion S = Finset.univ ∧
      (∀ i : Fin t, (S i).card < N i) ∧
      ∃ f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (Fin (N i) → F),
        (∀ i : Fin t, Function.Injective (f i) ∧ TauCeti.IsMDS (LinearMap.range (f i))) ∧
        ∃ enc : (Fin k → F) →ₗ[F] ((Σ i : Fin t, Fin (N i)) → F),
          LinearMap.range enc = C ∧
          ∀ (x : Fin k → F) (i : Fin t) (j : Fin (N i)),
            enc x ⟨i, j⟩ = f i (coordProj F (S i) x) j := by
  rfl

/-- Any global encoding map `enc` assembled from injective bucket encoders `f i` over a family `S`
covering `Fin k` is injective. -/
theorem injective_enc_of_hetero_buckets {k t : ℕ}
    {N : Fin t → ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    {f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (Fin (N i) → F)}
    (hfinj : ∀ i : Fin t, Function.Injective (f i))
    {enc : (Fin k → F) →ₗ[F] ((Σ i : Fin t, Fin (N i)) → F)}
    (henc : ∀ (x : Fin k → F) (i : Fin t) (j : Fin (N i)),
      enc x ⟨i, j⟩ = f i (coordProj F (S i) x) j) :
    Function.Injective enc := by
  intro x y hxy
  ext r
  have hr_mem : r ∈ Finset.univ.biUnion S := by
    rw [hcov]
    exact Finset.mem_univ r
  rcases Finset.mem_biUnion.mp hr_mem with ⟨i, -, hri⟩
  have hfi : f i (coordProj F (S i) x) = f i (coordProj F (S i) y) := by
    ext j
    rw [← henc x i j, ← henc y i j, hxy]
  have hproj := hfinj i hfi
  exact congrFun hproj ⟨r, hri⟩

/-- Every $(\mathcal{N}, \mathcal{S})$-group decodable code `C` has dimension
$\dim_F(C) = k$. -/
theorem IsHeteroGroupDecodableCode.finrank_eq [DecidableEq F] {k t : ℕ}
    {N : Fin t → ℕ} {S : Fin t → Finset (Fin k)}
    {C : TauCeti.LinearCode F (Σ i : Fin t, Fin (N i))}
    (h : IsHeteroGroupDecodableCode N S C) :
    Module.finrank F C = k := by
  rcases h with ⟨hcov, -, f, hf, enc, rfl, henc⟩
  have hinj : Function.Injective enc :=
    injective_enc_of_hetero_buckets hcov (fun i ↦ (hf i).1) henc
  have hequiv := LinearEquiv.ofInjective enc hinj
  exact hequiv.symm.finrank_eq.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

/-- Hamming weight decomposition across the sigma coordinate type
$\Sigma_{i : \mathrm{Fin}\, t} \mathrm{Fin}(N_i)$. -/
private lemma hammingNorm_sigma [DecidableEq F] {t : ℕ} {N : Fin t → ℕ}
    (c : (Σ i : Fin t, Fin (N i)) → F) :
    hammingNorm c = ∑ i : Fin t, hammingNorm (fun j : Fin (N i) ↦ c ⟨i, j⟩) := by
  simp only [hammingNorm, Finset.card_filter]
  exact Fintype.sum_sigma (f := fun x : Σ i : Fin t, Fin (N i) ↦ if c x ≠ 0 then (1 : ℕ) else 0)

/-- When the message subsets $S_0, \dots, S_{t-1}$ are pairwise disjoint ($t > 0$), an
$(\mathcal{N}, \mathcal{S})$-group decodable code is the direct sum of its $t$ MDS bucket codes and
has minimum Hamming distance $\min_{i \in \mathrm{Fin}\, t}(N_i - |S_i| + 1)$. -/
theorem IsHeteroGroupDecodableCode.hammingMinDist_eq_of_pairwiseDisjoint [DecidableEq F]
    {k t : ℕ} {N : Fin t → ℕ} {S : Fin t → Finset (Fin k)}
    {C : TauCeti.LinearCode F (Σ i : Fin t, Fin (N i))}
    (h : IsHeteroGroupDecodableCode N S C) (ht : 0 < t)
    (hdisj : (Set.univ : Set (Fin t)).PairwiseDisjoint S) :
    (C : Set ((Σ i : Fin t, Fin (N i)) → F)).hammingMinDist =
      Finset.univ.inf' (@Finset.univ_nonempty (Fin t) _ ⟨⟨0, ht⟩⟩)
        (fun i : Fin t ↦ N i - (S i).card + 1) := by
  let hne_univ : (Finset.univ : Finset (Fin t)).Nonempty :=
    @Finset.univ_nonempty (Fin t) _ ⟨⟨0, ht⟩⟩
  rcases h with ⟨hcov, hlt, f, hf, enc, rfl, henc⟩
  have hbucket_dist : ∀ i : Fin t,
      (LinearMap.range (f i) : Set (Fin (N i) → F)).hammingMinDist = N i - (S i).card + 1 := by
    intro i
    have hmds := (hf i).2
    have heq := LinearEquiv.ofInjective (f i) (hf i).1
    have hdim : Module.finrank F (LinearMap.range (f i)) = (S i).card :=
      heq.symm.finrank_eq.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]
  -- Construct a single-bucket codeword for each bucket `i₀`
  have hsingle_bucket : ∀ (i₀ : Fin t) (y₀ : ↥(S i₀) → F),
      ∃ x : Fin k → F,
        coordProj F (S i₀) x = y₀ ∧
        ∀ i : Fin t, i ≠ i₀ → coordProj F (S i) x = 0 := by
    intro i₀ y₀
    refine ⟨fun r ↦ if hr : r ∈ S i₀ then y₀ ⟨r, hr⟩ else 0, ?_, ?_⟩
    · ext ⟨r, hr⟩
      simp [hr]
    · intro i hi
      have hdis : Disjoint (S i) (S i₀) :=
        hdisj (Set.mem_univ i) (Set.mem_univ i₀) hi
      ext ⟨r, hr⟩
      have hr_not : r ∉ S i₀ := Finset.disjoint_left.mp hdis hr
      simp [hr_not]
  -- First show `LinearMap.range enc ≠ ⊥`
  have hC_ne_bot : (LinearMap.range enc).toAddSubgroup ≠ ⊥ := by
    let i₀ : Fin t := ⟨0, ht⟩
    have hne₀ : (LinearMap.range (f i₀)).toAddSubgroup ≠ ⊥ :=
      fun h0 ↦ (hf i₀).2.ne_bot (Submodule.toAddSubgroup_injective h0)
    obtain ⟨w₀, hw₀_mem, hw₀_ne, -⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := (LinearMap.range (f i₀)).toAddSubgroup) hne₀
    rcases LinearMap.mem_range.mp hw₀_mem with ⟨y₀, rfl⟩
    obtain ⟨x, hx₀, -⟩ := hsingle_bucket i₀ y₀
    intro hbot
    have hmem : enc x ∈ (LinearMap.range enc).toAddSubgroup := LinearMap.mem_range_self enc x
    rw [hbot, AddSubgroup.mem_bot] at hmem
    apply hw₀_ne
    ext j
    have hj := congrFun hmem ⟨i₀, j⟩
    rw [henc, hx₀] at hj
    exact hj
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i₀ _
    have hne₀ : (LinearMap.range (f i₀)).toAddSubgroup ≠ ⊥ :=
      fun h0 ↦ (hf i₀).2.ne_bot (Submodule.toAddSubgroup_injective h0)
    obtain ⟨w₀, hw₀_mem, hw₀_ne, hw₀_wt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := (LinearMap.range (f i₀)).toAddSubgroup) hne₀
    rcases LinearMap.mem_range.mp hw₀_mem with ⟨y₀, rfl⟩
    obtain ⟨x, hx₀, hxi⟩ := hsingle_bucket i₀ y₀
    have henc_ne : enc x ≠ 0 := by
      intro h0
      apply hw₀_ne
      ext j
      have hj := congrFun h0 ⟨i₀, j⟩
      rw [henc, hx₀] at hj
      exact hj
    have hwt : hammingNorm (enc x) = N i₀ - (S i₀).card + 1 := by
      rw [hammingNorm_sigma]
      rw [Finset.sum_eq_single i₀]
      · have hslice : (fun j : Fin (N i₀) ↦ enc x ⟨i₀, j⟩) = f i₀ y₀ := by
          ext j
          rw [henc, hx₀]
        rw [hslice, hw₀_wt]
        exact hbucket_dist i₀
      · intro i _ hi
        have hslice : (fun j : Fin (N i) ↦ enc x ⟨i, j⟩) = 0 := by
          ext j
          rw [henc, hxi i hi, map_zero, Pi.zero_apply]
        rw [hslice, hammingNorm_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ i₀)).elim
    rw [← hwt]
    exact Set.hammingMinDist_le_hammingNorm (LinearMap.range enc).zero_mem
      (LinearMap.mem_range_self enc x) henc_ne
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
    intro c hc hc0
    rcases LinearMap.mem_range.mp hc with ⟨x, rfl⟩
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Function.ne_iff.mp hc0
    have hslice_ne : (fun j : Fin (N i₀) ↦ enc x ⟨i₀, j⟩) ≠ 0 := by
      intro h0
      exact hij₀ (congrFun h0 j₀)
    have hslice_mem : (fun j : Fin (N i₀) ↦ enc x ⟨i₀, j⟩) ∈ LinearMap.range (f i₀) := by
      refine ⟨coordProj F (S i₀) x, ?_⟩
      ext j
      exact (henc x i₀ j).symm
    have hle_slice : N i₀ - (S i₀).card + 1 ≤
        hammingNorm (fun j : Fin (N i₀) ↦ enc x ⟨i₀, j⟩) := by
      rw [← hbucket_dist i₀]
      exact Set.hammingMinDist_le_hammingNorm (LinearMap.range (f i₀)).zero_mem
        hslice_mem hslice_ne
    have hinf_le :
        Finset.univ.inf' hne_univ (fun i : Fin t ↦ N i - (S i).card + 1) ≤
          N i₀ - (S i₀).card + 1 :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    have hslice_le_total :
        hammingNorm (fun j : Fin (N i₀) ↦ enc x ⟨i₀, j⟩) ≤ hammingNorm (enc x) := by
      rw [hammingNorm_sigma]
      exact Finset.single_le_sum
        (f := fun i : Fin t ↦ hammingNorm (fun j : Fin (N i) ↦ enc x ⟨i, j⟩))
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    exact (hinf_le.trans hle_slice).trans hslice_le_total

/-- Uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code on `Fin (t * β)` with $t$
buckets of uniform length $\beta$ indexed by `bucketCoords t β i`. -/
def IsGroupDecodableCodeFor [DecidableEq F] {k t β : ℕ}
    (S : Fin t → Finset (Fin k)) (C : TauCeti.LinearCode F (Fin (t * β))) : Prop :=
  Finset.univ.biUnion S = Finset.univ ∧
  (∀ i : Fin t, (S i).card < β) ∧
  ∃ f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F),
    (∀ i : Fin t, Function.Injective (f i) ∧ TauCeti.IsMDS (LinearMap.range (f i))) ∧
    ∃ enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F),
      LinearMap.range enc = C ∧
      ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
        enc x j.1 = f i (coordProj F (S i) x) j

/-- Defining equivalence for `IsGroupDecodableCodeFor`. -/
theorem isGroupDecodableCodeFor_def [DecidableEq F] {k t β : ℕ}
    (S : Fin t → Finset (Fin k)) (C : TauCeti.LinearCode F (Fin (t * β))) :
    IsGroupDecodableCodeFor S C ↔
      Finset.univ.biUnion S = Finset.univ ∧
      (∀ i : Fin t, (S i).card < β) ∧
      ∃ f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F),
        (∀ i : Fin t, Function.Injective (f i) ∧ TauCeti.IsMDS (LinearMap.range (f i))) ∧
        ∃ enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F),
          LinearMap.range enc = C ∧
          ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
            enc x j.1 = f i (coordProj F (S i) x) j := by
  rfl

/-- Uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodability on `Fin (t * β)` is equivalent
to heterogeneous $(\mathcal{N}, \mathcal{S})$-group decodability with constant bucket lengths
$N_i = \beta$ after canonical coordinate reindexing by `bucketConcatEquiv t β`. -/
theorem isGroupDecodableCodeFor_iff_isHeteroGroupDecodableCode_reindex [DecidableEq F]
    {k t β : ℕ} (S : Fin t → Finset (Fin k)) (C : TauCeti.LinearCode F (Fin (t * β))) :
    IsGroupDecodableCodeFor S C ↔
      IsHeteroGroupDecodableCode (fun _ : Fin t ↦ β) S
        (TauCeti.reindex C (bucketConcatEquiv t β)) := by
  rw [isGroupDecodableCodeFor_def, isHeteroGroupDecodableCode_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf, enc, hC, henc⟩
    let eB : ∀ i : Fin t, Fin β ≃ ↥(bucketCoords t β i) := bucketCoordsEquiv t β
    let f' : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (Fin β → F) :=
      fun i ↦ (LinearEquiv.funCongrLeft F F (eB i)).toLinearMap ∘ₗ f i
    let enc' : (Fin k → F) →ₗ[F] ((Σ _ : Fin t, Fin β) → F) :=
      (LinearEquiv.funCongrLeft F F (bucketConcatEquiv t β)).toLinearMap ∘ₗ enc
    refine ⟨f', fun i ↦ ?_, enc', ?_, fun x i r ↦ ?_⟩
    · refine ⟨(LinearEquiv.funCongrLeft F F (eB i)).injective.comp (hf i).1, ?_⟩
      have hrange : LinearMap.range (f' i) = TauCeti.reindex (LinearMap.range (f i)) (eB i) := by
        rw [TauCeti.reindex_def, LinearMap.range_comp]
      rw [hrange, TauCeti.isMDS_reindex_iff]
      exact (hf i).2
    · rw [TauCeti.reindex_def, ← hC, LinearMap.range_comp]
    · change enc x (bucketConcatEquiv t β ⟨i, r⟩) = f i (coordProj F (S i) x) (eB i r)
      rw [bucketConcatEquiv_apply]
      exact henc x i (eB i r)
  · rintro ⟨f', hf', enc', hC', henc'⟩
    let eB : ∀ i : Fin t, Fin β ≃ ↥(bucketCoords t β i) := bucketCoordsEquiv t β
    let f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F) :=
      fun i ↦ (LinearEquiv.funCongrLeft F F (eB i).symm).toLinearMap ∘ₗ f' i
    let enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F) :=
      (LinearEquiv.funCongrLeft F F (bucketConcatEquiv t β).symm).toLinearMap ∘ₗ enc'
    refine ⟨f, fun i ↦ ?_, enc, ?_, fun x i j ↦ ?_⟩
    · refine ⟨(LinearEquiv.funCongrLeft F F (eB i).symm).injective.comp (hf' i).1, ?_⟩
      have hrange : LinearMap.range (f i) =
          TauCeti.reindex (LinearMap.range (f' i)) (eB i).symm := by
        rw [TauCeti.reindex_def, LinearMap.range_comp]
      rw [hrange, TauCeti.isMDS_reindex_iff]
      exact (hf' i).2
    · have hmap : LinearMap.range enc =
          TauCeti.reindex (LinearMap.range enc') (bucketConcatEquiv t β).symm := by
        rw [TauCeti.reindex_def, LinearMap.range_comp]
      rw [hmap, hC', TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl]
    · have hsymm : (bucketConcatEquiv t β).symm j.1 = ⟨i, (eB i).symm j⟩ := by
        apply (bucketConcatEquiv t β).injective
        rw [Equiv.apply_symm_apply, bucketConcatEquiv_apply, Equiv.apply_symm_apply]
      change enc' x ((bucketConcatEquiv t β).symm j.1) = f' i (coordProj F (S i) x) ((eB i).symm j)
      rw [hsymm]
      exact henc' x i ((eB i).symm j)

/-- Any global encoding map `enc` on `Fin (t * β)` assembled from injective bucket encoders `f i`
over a family `S` covering `Fin k` is injective. -/
theorem injective_enc_of_uniform_buckets {k t β : ℕ}
    {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ)
    {f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F)}
    (hfinj : ∀ i : Fin t, Function.Injective (f i))
    {enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F)}
    (henc : ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
      enc x j.1 = f i (coordProj F (S i) x) j) :
    Function.Injective enc := by
  intro x y hxy
  ext r
  have hr_mem : r ∈ Finset.univ.biUnion S := by
    rw [hcov]
    exact Finset.mem_univ r
  rcases Finset.mem_biUnion.mp hr_mem with ⟨i, -, hri⟩
  have hfi : f i (coordProj F (S i) x) = f i (coordProj F (S i) y) := by
    ext j
    rw [← henc x i j, ← henc y i j, hxy]
  have hproj := hfinj i hfi
  exact congrFun hproj ⟨r, hri⟩

/-- Every uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code `C` has dimension
$\dim_F(C) = k$. -/
theorem IsGroupDecodableCodeFor.finrank_eq [DecidableEq F] {k t β : ℕ}
    {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) :
    Module.finrank F C = k := by
  rcases h with ⟨hcov, -, f, hf, enc, rfl, henc⟩
  have hinj : Function.Injective enc :=
    injective_enc_of_uniform_buckets hcov (fun i ↦ (hf i).1) henc
  have hequiv := LinearEquiv.ofInjective enc hinj
  exact hequiv.symm.finrank_eq.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

/-- When $k > 0$, any uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code `C` is
nonzero ($C \ne \bot$). -/
theorem IsGroupDecodableCodeFor.ne_bot [DecidableEq F] {k t β : ℕ}
    {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) (hk : 0 < k) :
    C ≠ ⊥ := by
  intro hbot
  have hdim := h.finrank_eq
  rw [hbot, finrank_bot] at hdim
  omega

/-- Puncturing a code $C = \mathrm{range}(\mathrm{enc})$ to the $i$-th bucket coordinate block
`bucketCoords t β i` yields the range of the $i$-th bucket encoder $f_i$. -/
theorem puncture_bucketCoords_eq_range {k t β : ℕ}
    {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    {f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F)}
    {enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F)}
    (hC : LinearMap.range enc = C)
    (henc : ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
      enc x j.1 = f i (coordProj F (S i) x) j)
    (i : Fin t) :
    TauCeti.puncture C (bucketCoords t β i : Set (Fin (t * β))) = LinearMap.range (f i) := by
  subst hC
  ext y
  rw [TauCeti.mem_puncture, LinearMap.mem_range]
  constructor
  · rintro ⟨c, ⟨x, rfl⟩, hcy⟩
    refine ⟨coordProj F (S i) x, ?_⟩
    ext j
    exact (henc x i j).symm.trans (hcy j)
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := coordProj_surjective F (S i) z
    exact ⟨enc x, LinearMap.mem_range_self enc x, fun j ↦ henc x i j⟩

/-- For any uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code `C`, puncturing `C` to
the $i$-th bucket coordinate block `bucketCoords t β i` yields a $[\beta, |S_i|]$ MDS code of
dimension $|S_i|$. -/
theorem IsGroupDecodableCodeFor.puncture_bucketCoords_isMDS [DecidableEq F] {k t β : ℕ}
    {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) (i : Fin t) :
    TauCeti.IsMDS (TauCeti.puncture C (bucketCoords t β i : Set (Fin (t * β)))) ∧
      Module.finrank F (TauCeti.puncture C (bucketCoords t β i : Set (Fin (t * β)))) =
        (S i).card := by
  rcases h with ⟨-, -, f, hf, enc, hC, henc⟩
  have hpunc := puncture_bucketCoords_eq_range hC henc i
  rw [hpunc]
  refine ⟨(hf i).2, ?_⟩
  have hequiv := LinearEquiv.ofInjective (f i) (hf i).1
  exact hequiv.symm.finrank_eq.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])

/-- **Property (P2) — Information-set form of group decodability**: in any uniform-bucket
$(\mathcal{N}, \mathcal{S})$-group decodable code `C`, every subset $J \subseteq J_i$ of cardinality
$|J| = |S_i|$ in the $i$-th bucket forms an information set for the punctured bucket code
$C|_{J_i}$. -/
theorem IsGroupDecodableCodeFor.isInformationSet_puncture_of_subset [DecidableEq F]
    {k t β : ℕ} {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) (i : Fin t)
    {J : Finset (Fin (t * β))} (hJ : J ⊆ bucketCoords t β i) (hJcard : J.card = (S i).card) :
    TauCeti.IsInformationSet
      (TauCeti.puncture C (bucketCoords t β i : Set (Fin (t * β))))
      {j : ↥(bucketCoords t β i : Set (Fin (t * β))) | j.1 ∈ J} := by
  obtain ⟨hmds, hdim⟩ := h.puncture_bucketCoords_isMDS i
  rw [TauCeti.isMDS_iff_forall_isInformationSet hmds.ne_bot] at hmds
  apply hmds
  rw [hdim, ← hJcard]
  classical
  let J' : Set ↥(bucketCoords t β i : Set (Fin (t * β))) := {j | j.1 ∈ J}
  let _ := Fintype.ofFinite ↥J'
  let e : ↥J' ≃ ↥J :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun r ↦ ⟨⟨r.1, Finset.mem_coe.mpr (hJ r.2)⟩, r.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change J'.ncard = J.card
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e, Fintype.card_coe]

/-- **Property (P2) — Surjectivity of restriction to any $|S_i|$ bucket coordinates**: for any
$J \subseteq J_i$ with $|J| = |S_i|$ and any target values $w : ↥J \to F$, there exists a codeword
$c \in C$ taking the values $w$ on $J$. -/
theorem IsGroupDecodableCodeFor.exists_codeword_eq_on_subset_bucketCoords [DecidableEq F]
    {k t β : ℕ} {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) (i : Fin t)
    {J : Finset (Fin (t * β))} (hJ : J ⊆ bucketCoords t β i) (hJcard : J.card = (S i).card)
    (w : ↥J → F) :
    ∃ c ∈ C, ∀ j : ↥J, c j.1 = w j := by
  have hinfo := h.isInformationSet_puncture_of_subset i hJ hJcard
  let w' : {j : ↥(bucketCoords t β i : Set (Fin (t * β))) | j.1 ∈ J} → F :=
    fun j ↦ w ⟨j.1.1, j.2⟩
  obtain ⟨⟨u, hu⟩, huw⟩ := hinfo.surjective w'
  rcases TauCeti.mem_puncture.mp hu with ⟨c, hcC, hcu⟩
  refine ⟨c, hcC, fun j ↦ ?_⟩
  have hj_bucket : j.1 ∈ (bucketCoords t β i : Set (Fin (t * β))) := Finset.mem_coe.mpr (hJ j.2)
  have h1 := hcu ⟨j.1, hj_bucket⟩
  have h2 := congrFun huw ⟨⟨j.1, hj_bucket⟩, j.2⟩
  exact h1.trans h2

/-- **Property (P2) — Unique decoding of the bucket message $\psi_{S_i}(x)$ from any $|S_i|$
symbols of bucket $i$**: if two messages $x, y \in F^k$ produce codewords agreeing on a subset
$J \subseteq J_i$ of size $|J| = |S_i|$, then $\psi_{S_i}(x) = \psi_{S_i}(y)$. -/
theorem IsGroupDecodableCodeFor.coordProj_eq_of_eq_on_subset_bucketCoords [DecidableEq F]
    {k t β : ℕ} {S : Fin t → Finset (Fin k)}
    {f : ∀ i : Fin t, (↥(S i) → F) →ₗ[F] (↥(bucketCoords t β i) → F)}
    (hf : ∀ i : Fin t, Function.Injective (f i) ∧ TauCeti.IsMDS (LinearMap.range (f i)))
    {enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F)}
    (henc : ∀ (x : Fin k → F) (i : Fin t) (j : ↥(bucketCoords t β i)),
      enc x j.1 = f i (coordProj F (S i) x) j)
    (i : Fin t) {J : Finset (Fin (t * β))}
    (hJ : J ⊆ bucketCoords t β i) (hJcard : J.card = (S i).card)
    {x y : Fin k → F} (hxy : ∀ j ∈ J, enc x j = enc y j) :
    coordProj F (S i) x = coordProj F (S i) y := by
  have hmds := (hf i).2
  have hequiv := LinearEquiv.ofInjective (f i) (hf i).1
  have hdim : Module.finrank F (LinearMap.range (f i)) = (S i).card :=
    hequiv.symm.finrank_eq.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
  classical
  let J' : Set ↥(bucketCoords t β i) := {j | j.1 ∈ J}
  let _ := Fintype.ofFinite ↥J'
  have hJ'_card : J'.ncard = Module.finrank F (LinearMap.range (f i)) := by
    rw [hdim, ← hJcard]
    let e : ↥J' ≃ ↥J :=
      { toFun := fun j ↦ ⟨j.1.1, j.2⟩
        invFun := fun r ↦ ⟨⟨r.1, hJ r.2⟩, r.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e, Fintype.card_coe]
  have hinfo : TauCeti.IsInformationSet (LinearMap.range (f i)) J' :=
    (TauCeti.isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds J' hJ'_card
  let ux : LinearMap.range (f i) := ⟨f i (coordProj F (S i) x), LinearMap.mem_range_self _ _⟩
  let uy : LinearMap.range (f i) := ⟨f i (coordProj F (S i) y), LinearMap.mem_range_self _ _⟩
  have huxy : ux = uy := hinfo.ext fun j ↦ by
    change f i (coordProj F (S i) x) j.1 = f i (coordProj F (S i) y) j.1
    rw [← henc x i j.1, ← henc y i j.1]
    exact hxy j.1.1 j.2
  exact (hf i).1 (congrArg Subtype.val huxy)

/-- **Property (P2) — Explicit linear bucket decoder**: every uniform-bucket
$(\mathcal{N}, \mathcal{S})$-group decodable code $C$ admits an injective linear encoder `enc` with
range $C$ such that for every bucket $i \in \mathrm{Fin}\, t$ and every subset $J \subseteq J_i$
of cardinality $|J| = |S_i|$, there exists a linear decoder
`dec : (↥J → F) →ₗ[F] (↥(S i) → F)` recovering $\psi_{S_i}(x)$ from the $|S_i|$ code symbols of
`enc x` on $J$. -/
theorem IsGroupDecodableCodeFor.exists_bucket_decoder [DecidableEq F]
    {k t β : ℕ} {S : Fin t → Finset (Fin k)} {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsGroupDecodableCodeFor S C) :
    ∃ enc : (Fin k → F) →ₗ[F] (Fin (t * β) → F),
      Function.Injective enc ∧ LinearMap.range enc = C ∧
      ∀ (i : Fin t) (J : Finset (Fin (t * β))),
        J ⊆ bucketCoords t β i → J.card = (S i).card →
          ∃ dec : (↥J → F) →ₗ[F] (↥(S i) → F),
            ∀ x : Fin k → F, dec (fun j ↦ enc x j.1) = coordProj F (S i) x := by
  rcases h with ⟨hcov, -, f, hf, enc, hC, henc⟩
  refine ⟨enc, injective_enc_of_uniform_buckets hcov (fun i ↦ (hf i).1) henc, hC, ?_⟩
  intro i J hJ hJcard
  let φ : (↥(S i) → F) →ₗ[F] (↥J → F) :=
    LinearMap.funLeft F F (fun j : ↥J ↦ (⟨j.1, hJ j.2⟩ : ↥(bucketCoords t β i))) ∘ₗ f i
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ hφ
    obtain ⟨x₁, rfl⟩ := coordProj_surjective F (S i) y₁
    obtain ⟨x₂, rfl⟩ := coordProj_surjective F (S i) y₂
    apply IsGroupDecodableCodeFor.coordProj_eq_of_eq_on_subset_bucketCoords hf henc i hJ hJcard
    intro j hj
    rw [henc x₁ i ⟨j, hJ hj⟩, henc x₂ i ⟨j, hJ hj⟩]
    exact congrFun hφ ⟨j, hj⟩
  have hfin : Module.finrank F (↥(S i) → F) = Module.finrank F (↥J → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, hJcard]
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφ_inj⟩
  let e : (↥(S i) → F) ≃ₗ[F] (↥J → F) := LinearEquiv.ofBijective φ hφ_bij
  refine ⟨e.symm.toLinearMap, fun x ↦ ?_⟩
  have hval : (fun j : ↥J ↦ enc x j.1) = e (coordProj F (S i) x) := by
    ext j
    exact henc x i ⟨j.1, hJ j.2⟩
  rw [hval]
  exact e.symm_apply_apply (coordProj F (S i) x)

/-- Parameter-based $(\alpha, \beta, k, t)$-group decodable code: $0 < \alpha < \min(k, \beta)$,
$0 < t$, and $C$ is a uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable code on
`Fin (t * β)` for some family $S_0, \dots, S_{t-1} \subseteq \mathrm{Fin}\, k$ with $|S_i| = \alpha$
for all $i$. -/
def IsParamGroupDecodableCode [DecidableEq F] (α β k t : ℕ)
    (C : TauCeti.LinearCode F (Fin (t * β))) : Prop :=
  0 < α ∧ α < k ∧ α < β ∧ 0 < t ∧
  ∃ S : Fin t → Finset (Fin k),
    (∀ i : Fin t, (S i).card = α) ∧ IsGroupDecodableCodeFor S C

/-- Defining equivalence for `IsParamGroupDecodableCode`. -/
theorem isParamGroupDecodableCode_def [DecidableEq F] (α β k t : ℕ)
    (C : TauCeti.LinearCode F (Fin (t * β))) :
    IsParamGroupDecodableCode α β k t C ↔
      0 < α ∧ α < k ∧ α < β ∧ 0 < t ∧
      ∃ S : Fin t → Finset (Fin k),
        (∀ i : Fin t, (S i).card = α) ∧ IsGroupDecodableCodeFor S C := by
  rfl

/-- Every $(\alpha, \beta, k, t)$-group decodable code `C` has dimension $\dim_F(C) = k$. -/
theorem IsParamGroupDecodableCode.finrank_eq [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsParamGroupDecodableCode α β k t C) :
    Module.finrank F C = k := by
  rcases h with ⟨-, -, -, -, S, -, hC⟩
  exact hC.finrank_eq

/-- Every $(\alpha, \beta, k, t)$-group decodable code `C` is nonzero ($C \ne \bot$). -/
theorem IsParamGroupDecodableCode.ne_bot [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsParamGroupDecodableCode α β k t C) :
    C ≠ ⊥ := by
  rcases h with ⟨hα, hαk, -, -, S, -, hC⟩
  exact hC.ne_bot (by omega)

/-- For any $(\alpha, \beta, k, t)$-group decodable code, the total bucket message count $t\alpha$
is at least $k$, and $\lfloor t\alpha / k \rfloor \ge 1$. -/
theorem IsParamGroupDecodableCode.le_mul_and_one_le_div [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsParamGroupDecodableCode α β k t C) :
    k ≤ t * α ∧ 1 ≤ (t * α) / k := by
  rcases h with ⟨hα, hαk, -, -, S, hScard, hcov, -⟩
  have hkle : k ≤ t * α := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.biUnion S).card := by rw [hcov]
      _ ≤ ∑ i : Fin t, (S i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin t, α := Finset.sum_congr rfl fun i _ ↦ hScard i
      _ = t * α := by simp
  refine ⟨hkle, Nat.div_pos hkle (by omega)⟩

/-- **Property (P1) — All-symbol locality of an $(\alpha, \beta, k, t)$-group decodable code**:
every code symbol of an $(\alpha, \beta, k, t)$-group decodable code `C` has locality
$(\alpha, \beta - \alpha + 1)$, so `C` is an $(\alpha, \beta - \alpha + 1)_a$ locally repairable
code. -/
theorem IsParamGroupDecodableCode.hasAllSymbolLocality [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsParamGroupDecodableCode α β k t C) :
    TauCeti.HasAllSymbolLocality C α (β - α + 1) := by
  rcases h with ⟨hα, -, hαβ, -, S, hScard, hC⟩
  rw [TauCeti.hasAllSymbolLocality_def]
  intro j
  rw [TauCeti.hasCoordLocality_def]
  obtain ⟨i, hi, -⟩ := existsUnique_mem_bucketCoords (by omega : 0 < β) j
  refine ⟨bucketCoords t β i, hi, ?_, ?_⟩
  · rw [card_bucketCoords]
    omega
  · obtain ⟨hmds, hdim⟩ := hC.puncture_bucketCoords_isMDS i
    rw [hmds.hammingMinDist_eq, hdim, hScard i, Set.fintypeCard_eq_ncard, Set.ncard_coe_finset,
      card_bucketCoords]

/-- Every $(\alpha, \beta, k, t)$-group decodable code `C` satisfies the all-symbol locality
minimum-distance bound
$$d_{\min}(C) \le t\beta - k + 1 - \left(\left\lceil \frac{k}{\alpha} \right\rceil - 1\right)
  (\beta - \alpha).$$ -/
theorem IsParamGroupDecodableCode.hammingMinDist_le_localityBound [DecidableEq F] {α β k t : ℕ}
    {C : TauCeti.LinearCode F (Fin (t * β))}
    (h : IsParamGroupDecodableCode α β k t C) :
    (C : Set (Fin (t * β) → F)).hammingMinDist ≤
      TauCeti.localityBound (t * β) k α (β - α + 1) := by
  have h1 : 1 ≤ α := h.1
  have h2 : 1 ≤ β - α + 1 := by omega
  have hbound := TauCeti.hammingMinDist_le_localityBound_of_hasAllSymbolLocality
    h.ne_bot h1 h2 h.hasAllSymbolLocality
  rwa [Fintype.card_fin, h.finrank_eq] at hbound

end GroupDecodableCodes

/-! ### 4. Section III Binary Matrix Combinatorics & Support Generator Matrices -/

section BinaryMatrixCombinatorics

/-- Support $R_A(i)$ of the $i$-th row of a $k \times \ell$ binary matrix $A$. -/
def rowSupport {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j ↦ A i j

/-- Defining equation for `rowSupport`. -/
theorem rowSupport_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) :
    rowSupport A i = Finset.univ.filter fun j ↦ A i j := by
  rfl

/-- Support $C_A(j)$ of the $j$-th column of a $k \times \ell$ binary matrix $A$. -/
def colSupport {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (j : Fin ℓ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ A i j

/-- Defining equation for `colSupport`. -/
theorem colSupport_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (j : Fin ℓ) :
    colSupport A j = Finset.univ.filter fun i ↦ A i j := by
  rfl

/-- Minimum row weight $w_{\min}(A) = \min_{i \in \mathrm{Fin}\, k} |R_A(i)|$ of a $k \times \ell$
binary matrix $A$ (with value $0$ when $k = 0$). -/
def minRowWeight {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) : ℕ :=
  if h : 0 < k then
    (Finset.univ.image fun i : Fin k ↦ (rowSupport A i).card).min'
      (by
        have : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
        exact Finset.univ_nonempty.image _)
  else 0

/-- Defining equation for `minRowWeight`. -/
theorem minRowWeight_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) :
    minRowWeight A =
      if h : 0 < k then
        (Finset.univ.image fun i : Fin k ↦ (rowSupport A i).card).min'
          (by
            have : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
            exact Finset.univ_nonempty.image _)
      else 0 := by
  rfl

/-- The set $\Phi_A$ of indices of minimal-weight rows of $A$, i.e., rows $i$ with
$|R_A(i)| = w_{\min}(A)$. -/
def minimalRows {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ (rowSupport A i).card = minRowWeight A

/-- Defining equation for `minimalRows`. -/
theorem minimalRows_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) :
    minimalRows A = Finset.univ.filter fun i ↦ (rowSupport A i).card = minRowWeight A := by
  rfl

/-- Repetition number $\Gamma_A(i)$ of the $i$-th row of $A$, equal to the number of rows
$i' \in \mathrm{Fin}\, k$ having the same row support $R_A(i') = R_A(i)$. -/
def rowRepetition {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun i' ↦ rowSupport A i' = rowSupport A i).card

/-- Defining equation for `rowRepetition`. -/
theorem rowRepetition_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) :
    rowRepetition A i = (Finset.univ.filter fun i' ↦ rowSupport A i' = rowSupport A i).card := by
  rfl

/-- Maximum repetition number $\Gamma(A) = \max_{i \in \Phi_A} \Gamma_A(i)$ among all minimal-weight
rows of $A$. -/
def maxMinRowRepetition {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) : ℕ :=
  (minimalRows A).sup (rowRepetition A)

/-- Defining equation for `maxMinRowRepetition`. -/
theorem maxMinRowRepetition_def {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) :
    maxMinRowRepetition A = (minimalRows A).sup (rowRepetition A) := by
  rfl

/-- Membership in `rowSupport A i`. -/
@[simp, grind =]
theorem mem_rowSupport_iff {k ℓ : ℕ} {A : Matrix (Fin k) (Fin ℓ) Bool} {i : Fin k} {j : Fin ℓ} :
    j ∈ rowSupport A i ↔ A i j = true := by
  simp [rowSupport_def]

/-- Membership in `colSupport A j`. -/
@[simp, grind =]
theorem mem_colSupport_iff {k ℓ : ℕ} {A : Matrix (Fin k) (Fin ℓ) Bool} {j : Fin ℓ} {i : Fin k} :
    i ∈ colSupport A j ↔ A i j = true := by
  simp [colSupport_def]

/-- Duality between row support and column support: $j \in R_A(i) \iff i \in C_A(j)$. -/
theorem mem_rowSupport_iff_mem_colSupport {k ℓ : ℕ} {A : Matrix (Fin k) (Fin ℓ) Bool}
    {i : Fin k} {j : Fin ℓ} :
    j ∈ rowSupport A i ↔ i ∈ colSupport A j := by
  rw [mem_rowSupport_iff, mem_colSupport_iff]

/-- Every row $i \in \mathrm{Fin}\, k$ has row weight at least $w_{\min}(A)$. -/
theorem minRowWeight_le_card_rowSupport {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) :
    minRowWeight A ≤ (rowSupport A i).card := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.2
  rw [minRowWeight_def, dite_eq_left_of_eq_true (eq_true hk)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Membership in `minimalRows A`. -/
@[simp, grind =]
theorem mem_minimalRows_iff {k ℓ : ℕ} {A : Matrix (Fin k) (Fin ℓ) Bool} {i : Fin k} :
    i ∈ minimalRows A ↔ (rowSupport A i).card = minRowWeight A := by
  simp [minimalRows_def]

/-- When $k > 0$, the set $\Phi_A$ of minimal-weight rows of $A$ is nonempty. -/
theorem exists_mem_minimalRows {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (hk : 0 < k) :
    (minimalRows A).Nonempty := by
  have hne : (Finset.univ.image fun i : Fin k ↦ (rowSupport A i).card).Nonempty := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Finset.univ_nonempty.image _
  have hmem : minRowWeight A ∈ Finset.univ.image fun i : Fin k ↦ (rowSupport A i).card := by
    rw [minRowWeight_def, dite_eq_left_of_eq_true (eq_true hk)]
    exact Finset.min'_mem _ hne
  rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
  exact ⟨i, mem_minimalRows_iff.mpr hi⟩

/-- Every row $i \in \mathrm{Fin}\, k$ has repetition number $\Gamma_A(i) \ge 1$. -/
theorem one_le_rowRepetition {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (i : Fin k) :
    1 ≤ rowRepetition A i := by
  rw [rowRepetition_def, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- For any minimal row $i \in \Phi_A$, $\Gamma_A(i) \le \Gamma(A)$. -/
theorem rowRepetition_le_maxMinRowRepetition {k ℓ : ℕ} {A : Matrix (Fin k) (Fin ℓ) Bool}
    {i : Fin k} (hi : i ∈ minimalRows A) :
    rowRepetition A i ≤ maxMinRowRepetition A :=
  Finset.le_sup hi

/-- When $k > 0$, there exists a minimal row $i \in \Phi_A$ attaining $\Gamma_A(i) = \Gamma(A)$. -/
theorem exists_mem_minimalRows_rowRepetition_eq {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool)
    (hk : 0 < k) :
    ∃ i ∈ minimalRows A, rowRepetition A i = maxMinRowRepetition A := by
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_sup (minimalRows A) (exists_mem_minimalRows A hk) (rowRepetition A)
  exact ⟨i, hi, heq.symm⟩

/-- When $k > 0$, the maximum minimal-row repetition number satisfies $\Gamma(A) \ge 1$. -/
theorem one_le_maxMinRowRepetition {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) (hk : 0 < k) :
    1 ≤ maxMinRowRepetition A := by
  obtain ⟨i, -, heq⟩ := exists_mem_minimalRows_rowRepetition_eq A hk
  rw [← heq]
  exact one_le_rowRepetition A i

/-- Double-counting identity for the total number of ones in a binary matrix $A$:
$\sum_{i=1}^k |R_A(i)| = \sum_{j=1}^{\ell} |C_A(j)|$. -/
theorem sum_card_rowSupport_eq_sum_card_colSupport {k ℓ : ℕ} (A : Matrix (Fin k) (Fin ℓ) Bool) :
    (∑ i : Fin k, (rowSupport A i).card) = ∑ j : Fin ℓ, (colSupport A j).card := by
  simp only [rowSupport_def, colSupport_def, Finset.card_filter]
  exact Finset.sum_comm

/-! #### Benchmark $7 \times 8$ binary matrix from Section III -/

/-- The $7 \times 8$ binary matrix $A$ illustrating row supports, minimum row weight
$w_{\min}(A) = 3$, minimal rows $\Phi_A = \{0, 1, 4, 5\}$ (in 0-indexed coordinates), and
$\Gamma(A) = 2$. -/
def exampleMatrixA : Matrix (Fin 7) (Fin 8) Bool :=
  !![true,  false, true,  false, false, false, true,  false;
     false, true,  false, true,  false, true,  false, false;
     false, false, true,  false, true,  false, true,  true;
     true,  false, false, false, true,  true,  false, true;
     false, true,  false, true,  false, true,  false, false;
     true,  false, true,  false, false, false, true,  false;
     false, true,  false, true,  true,  false, false, true]

/-- Defining equation for `exampleMatrixA`. -/
theorem exampleMatrixA_def :
    exampleMatrixA =
      !![true,  false, true,  false, false, false, true,  false;
         false, true,  false, true,  false, true,  false, false;
         false, false, true,  false, true,  false, true,  true;
         true,  false, false, false, true,  true,  false, true;
         false, true,  false, true,  false, true,  false, false;
         true,  false, true,  false, false, false, true,  false;
         false, true,  false, true,  true,  false, false, true] := by
  rfl

/-- Verification of all combinatorial invariants of `exampleMatrixA`:
$R_A(0) = R_A(5)$, $\Gamma_A(0) = \Gamma_A(5) = \Gamma_A(1) = \Gamma_A(4) = 2$,
$\Gamma_A(2) = \Gamma_A(3) = \Gamma_A(6) = 1$, $w_{\min}(A) = 3$,
$\Phi_A = \{0, 1, 4, 5\}$, and $\Gamma(A) = 2$. -/
theorem exampleMatrixA_properties :
    rowSupport exampleMatrixA 0 = rowSupport exampleMatrixA 5 ∧
    rowSupport exampleMatrixA 1 = rowSupport exampleMatrixA 4 ∧
    rowRepetition exampleMatrixA 0 = 2 ∧
    rowRepetition exampleMatrixA 5 = 2 ∧
    rowRepetition exampleMatrixA 1 = 2 ∧
    rowRepetition exampleMatrixA 4 = 2 ∧
    rowRepetition exampleMatrixA 2 = 1 ∧
    rowRepetition exampleMatrixA 3 = 1 ∧
    rowRepetition exampleMatrixA 6 = 1 ∧
    minRowWeight exampleMatrixA = 3 ∧
    minimalRows exampleMatrixA = {0, 1, 4, 5} ∧
    maxMinRowRepetition exampleMatrixA = 2 := by
  decide

/-! #### Support generator matrices, incidence matrices, and indicator matrices -/

/-- A $k \times n$ matrix $G$ is supported by a $k \times n$ binary matrix $M$ if $M_{i, j} = 0$
implies $G_{i, j} = 0$ for all $i \in \mathrm{Fin}\, k$ and $j \in \mathrm{Fin}\, n$. -/
def IsSupportedBy {k n : ℕ} {R : Type*} [Zero R]
    (G : Matrix (Fin k) (Fin n) R) (M : Matrix (Fin k) (Fin n) Bool) : Prop :=
  ∀ (i : Fin k) (j : Fin n), M i j = false → G i j = 0

/-- Defining equivalence for `IsSupportedBy`. -/
theorem isSupportedBy_def {k n : ℕ} {R : Type*} [Zero R]
    (G : Matrix (Fin k) (Fin n) R) (M : Matrix (Fin k) (Fin n) Bool) :
    IsSupportedBy G M ↔ ∀ (i : Fin k) (j : Fin n), M i j = false → G i j = 0 := by
  rfl

/-- If $G$ is supported by $M$ and $j \notin R_M(i)$, then $G_{i, j} = 0$. -/
theorem IsSupportedBy.eq_zero_of_notMem_rowSupport {k n : ℕ} {R : Type*} [Zero R]
    {G : Matrix (Fin k) (Fin n) R} {M : Matrix (Fin k) (Fin n) Bool}
    (h : IsSupportedBy G M) {i : Fin k} {j : Fin n} (hj : j ∉ rowSupport M i) :
    G i j = 0 := by
  rw [mem_rowSupport_iff, Bool.not_eq_true] at hj
  exact h i j hj

/-- If $G$ is supported by $M$ and $i \notin C_M(j)$, then $G_{i, j} = 0$. -/
theorem IsSupportedBy.eq_zero_of_notMem_colSupport {k n : ℕ} {R : Type*} [Zero R]
    {G : Matrix (Fin k) (Fin n) R} {M : Matrix (Fin k) (Fin n) Bool}
    (h : IsSupportedBy G M) {i : Fin k} {j : Fin n} (hi : i ∉ colSupport M j) :
    G i j = 0 := by
  rw [mem_colSupport_iff, Bool.not_eq_true] at hi
  exact h i j hi

/-- A $k \times n$ binary matrix $M$ is a **support generator matrix** of a linear code
$C \le (\mathrm{Fin}\, n \to F)$ if $C$ admits a $k \times n$ generator matrix $G$ supported by $M$.
-/
def IsSupportGeneratorMatrix {k n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin n) Bool) (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∃ G : Matrix (Fin k) (Fin n) F, C.IsGeneratorMatrix G ∧ IsSupportedBy G M

/-- Defining equivalence for `IsSupportGeneratorMatrix`. -/
theorem isSupportGeneratorMatrix_def {k n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin n) Bool) (C : TauCeti.LinearCode F (Fin n)) :
    IsSupportGeneratorMatrix M C ↔
      ∃ G : Matrix (Fin k) (Fin n) F, C.IsGeneratorMatrix G ∧ IsSupportedBy G M := by
  rfl

/-- The $k \times t$ **incidence matrix** $M_0$ of a family $S : \mathrm{Fin}\, t \to
\mathrm{Finset}(\mathrm{Fin}\, k)$, whose $j$-th column has support $C_{M_0}(j) = S_j$. -/
def incidenceMatrix {k t : ℕ} (S : Fin t → Finset (Fin k)) : Matrix (Fin k) (Fin t) Bool :=
  Matrix.of fun i j ↦ decide (i ∈ S j)

/-- Defining equation for `incidenceMatrix`. -/
theorem incidenceMatrix_def {k t : ℕ} (S : Fin t → Finset (Fin k)) :
    incidenceMatrix S = Matrix.of fun i j ↦ decide (i ∈ S j) := by
  rfl

/-- Entry evaluation of `incidenceMatrix S`. -/
@[simp, grind =]
theorem incidenceMatrix_apply {k t : ℕ} (S : Fin t → Finset (Fin k)) (i : Fin k) (j : Fin t) :
    incidenceMatrix S i j = decide (i ∈ S j) := by
  rfl

/-- The $k \times (t\beta)$ **indicator matrix** $M$ of $(\mathcal{N}, \mathcal{S})$ with uniform
bucket length $\beta$, whose $j$-th column has support $C_M(j) = S_r$ whenever $j \in J_r$. -/
def indicatorMatrix {k t : ℕ} (β : ℕ) (S : Fin t → Finset (Fin k)) :
    Matrix (Fin k) (Fin (t * β)) Bool :=
  Matrix.of fun i j ↦ decide (∃ r : Fin t, j ∈ bucketCoords t β r ∧ i ∈ S r)

/-- Defining equation for `indicatorMatrix`. -/
theorem indicatorMatrix_def {k t : ℕ} (β : ℕ) (S : Fin t → Finset (Fin k)) :
    indicatorMatrix β S =
      Matrix.of fun i j ↦ decide (∃ r : Fin t, j ∈ bucketCoords t β r ∧ i ∈ S r) := by
  rfl

/-- Entry evaluation of `indicatorMatrix β S`. -/
@[simp, grind =]
theorem indicatorMatrix_apply {k t : ℕ} (β : ℕ) (S : Fin t → Finset (Fin k))
    (i : Fin k) (j : Fin (t * β)) :
    indicatorMatrix β S i j = decide (∃ r : Fin t, j ∈ bucketCoords t β r ∧ i ∈ S r) := by
  rfl

/-- If $j \in J_r$, the $(i, j)$ entry of `indicatorMatrix β S` equals the $(i, r)$ entry of
`incidenceMatrix S`. -/
theorem indicatorMatrix_apply_of_mem_bucketCoords {k t β : ℕ}
    (S : Fin t → Finset (Fin k)) (i : Fin k) {r : Fin t} {j : Fin (t * β)}
    (hj : j ∈ bucketCoords t β r) :
    indicatorMatrix β S i j = incidenceMatrix S i r := by
  simp only [indicatorMatrix_apply, incidenceMatrix_apply, decide_eq_decide]
  constructor
  · rintro ⟨r', hj', hi⟩
    by_cases hrr' : r' = r
    · rwa [← hrr']
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_bucketCoords hrr') hj' hj
  · intro hi
    exact ⟨r, hj, hi⟩

/-- The $j$-th column support of `incidenceMatrix S` is $S_j$. -/
@[simp, grind =]
theorem colSupport_incidenceMatrix {k t : ℕ} (S : Fin t → Finset (Fin k)) (j : Fin t) :
    colSupport (incidenceMatrix S) j = S j := by
  ext i
  simp

/-- The $i$-th row support of `incidenceMatrix S` is $\{j \in \mathrm{Fin}\, t \mid i \in S_j\}$. -/
theorem mem_rowSupport_incidenceMatrix_iff {k t : ℕ} {S : Fin t → Finset (Fin k)}
    {i : Fin k} {j : Fin t} :
    j ∈ rowSupport (incidenceMatrix S) i ↔ i ∈ S j := by
  simp

/-- For any $j \in J_i$, the $j$-th column support of `indicatorMatrix β S` is $S_i$. -/
theorem colSupport_indicatorMatrix {k t β : ℕ} (S : Fin t → Finset (Fin k))
    {i : Fin t} {j : Fin (t * β)} (hj : j ∈ bucketCoords t β i) :
    colSupport (indicatorMatrix β S) j = S i := by
  ext r
  rw [mem_colSupport_iff, indicatorMatrix_apply_of_mem_bucketCoords S r hj,
    incidenceMatrix_apply, decide_eq_true_eq]

/-- The $i$-th row support of `indicatorMatrix β S` is the disjoint union of the bucket coordinate
blocks `bucketCoords t β r` over all $r \in R_{M_0}(i)$. -/
theorem rowSupport_indicatorMatrix_eq_biUnion {k t : ℕ} (β : ℕ) (S : Fin t → Finset (Fin k))
    (i : Fin k) :
    rowSupport (indicatorMatrix β S) i =
      (rowSupport (incidenceMatrix S) i).biUnion (bucketCoords t β) := by
  ext j
  simp only [mem_rowSupport_iff, indicatorMatrix_apply, incidenceMatrix_apply, decide_eq_true_eq,
    Finset.mem_biUnion, and_comm]

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$, every row of the incidence matrix $M_0$ has
weight at least $1$. -/
theorem one_le_card_rowSupport_incidenceMatrix {k t : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (i : Fin k) :
    1 ≤ (rowSupport (incidenceMatrix S) i).card := by
  rw [Finset.one_le_card]
  have hi : i ∈ Finset.univ.biUnion S := by
    rw [hcov]
    exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨j, -, hij⟩
  exact ⟨j, mem_rowSupport_incidenceMatrix_iff.mpr hij⟩

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$ and $k > 0$, the minimum row weight of the
incidence matrix $M_0$ satisfies $w_{\min}(M_0) \ge 1$. -/
theorem one_le_minRowWeight_incidenceMatrix {k t : ℕ} {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (hk : 0 < k) :
    1 ≤ minRowWeight (incidenceMatrix S) := by
  obtain ⟨i, hi⟩ := exists_mem_minimalRows (incidenceMatrix S) hk
  rw [mem_minimalRows_iff] at hi
  rw [← hi]
  exact one_le_card_rowSupport_incidenceMatrix hcov i

/-- When $|S_j| = \alpha$ for all $j \in \mathrm{Fin}\, t$, every column of `incidenceMatrix S` has
weight $\alpha$. -/
theorem card_colSupport_incidenceMatrix {k t α : ℕ} {S : Fin t → Finset (Fin k)}
    (hS : ∀ j : Fin t, (S j).card = α) (j : Fin t) :
    (colSupport (incidenceMatrix S) j).card = α := by
  rw [colSupport_incidenceMatrix, hS j]

/-- The weight of the $i$-th row of the indicator matrix $M$ is $\beta$ times the weight of the
$i$-th row of the incidence matrix $M_0$: $|R_M(i)| = |R_{M_0}(i)| \cdot \beta$. -/
theorem card_rowSupport_indicatorMatrix {k t : ℕ} (β : ℕ) (S : Fin t → Finset (Fin k))
    (i : Fin k) :
    (rowSupport (indicatorMatrix β S) i).card =
      (rowSupport (incidenceMatrix S) i).card * β := by
  rw [rowSupport_indicatorMatrix_eq_biUnion]
  rw [Finset.card_biUnion]
  · simp [card_bucketCoords]
  · intro r₁ _ r₂ _ hne
    exact disjoint_bucketCoords hne

/-- When $\bigcup_{j=0}^{t-1} S_j = \mathrm{Fin}\, k$, every row of the indicator matrix $M$ has
weight at least $\beta$. -/
theorem le_card_rowSupport_indicatorMatrix {k t : ℕ} (β : ℕ) {S : Fin t → Finset (Fin k)}
    (hcov : Finset.univ.biUnion S = Finset.univ) (i : Fin k) :
    β ≤ (rowSupport (indicatorMatrix β S) i).card := by
  rw [card_rowSupport_indicatorMatrix]
  exact Nat.le_mul_of_pos_left β (one_le_card_rowSupport_incidenceMatrix hcov i)

/-- When $\beta > 0$ and $|S_r| = \alpha$ for all $r \in \mathrm{Fin}\, t$, every column of the
indicator matrix `indicatorMatrix β S` has weight $\alpha$. -/
theorem card_colSupport_indicatorMatrix {k t α β : ℕ} (hβ : 0 < β)
    {S : Fin t → Finset (Fin k)} (hS : ∀ r : Fin t, (S r).card = α) (j : Fin (t * β)) :
    (colSupport (indicatorMatrix β S) j).card = α := by
  obtain ⟨i, hi, -⟩ := existsUnique_mem_bucketCoords hβ j
  rw [colSupport_indicatorMatrix S hi, hS i]

/-! #### Conditions (2) and (3) of Lemma 12 -/

/-- Condition (2) for a $k \times n$ binary matrix $M$ and parameter $\delta$: for every
$\ell \in \{1, \dots, k\}$ and every column subset $J \subseteq \mathrm{Fin}\, n$ of size
$|J| = \ell + \delta$, the union of the column supports satisfies
$|\bigcup_{j \in J} C_M(j)| \ge \ell$. -/
def HasColSupportBound {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (δ : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
    ∀ J : Finset (Fin n), J.card = ℓ + δ → ℓ ≤ (J.biUnion (colSupport M)).card

/-- Defining equivalence for `HasColSupportBound`. -/
theorem hasColSupportBound_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (δ : ℕ) :
    HasColSupportBound M δ ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
        ∀ J : Finset (Fin n), J.card = ℓ + δ → ℓ ≤ (J.biUnion (colSupport M)).card := by
  rfl

/-- Condition (3) for a $k \times n$ binary matrix $M$ and parameter $\delta$: for every nonempty
row subset $I \subseteq \mathrm{Fin}\, k$, the union of the row supports satisfies
$|\bigcup_{i \in I} R_M(i)| \ge n - k + |I| - \delta$. -/
def HasRowSupportBound {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (δ : ℕ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → n - k + I.card - δ ≤ (I.biUnion (rowSupport M)).card

/-- Defining equivalence for `HasRowSupportBound`. -/
theorem hasRowSupportBound_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (δ : ℕ) :
    HasRowSupportBound M δ ↔
      ∀ I : Finset (Fin k), I.Nonempty → n - k + I.card - δ ≤ (I.biUnion (rowSupport M)).card := by
  rfl

/-! #### Bucket configuration of the $(4, 6, 6, 3)$ group decodable code in Figure 2 -/

/-- The bucket family $S_0 = \{0, 1, 2, 3\}$, $S_1 = \{0, 1, 4, 5\}$, $S_2 = \{2, 3, 4, 5\}$
(in 0-indexed coordinates) of the $(4, 6, 6, 3)$-group decodable code illustrated in Figure 2
(`itrust-fig.4`), where bucket 1 encodes $\{x_1, x_2, x_3, x_4\}$, bucket 2 encodes
$\{x_1, x_2, x_5, x_6\}$, and bucket 3 encodes $\{x_3, x_4, x_5, x_6\}$. -/
def fig2Buckets : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4, 5}
  | 2 => {2, 3, 4, 5}

/-- Verification of the combinatorial parameters of `fig2Buckets`: the three buckets cover all $6$
information symbols, each bucket has size $\alpha = 4$, each information symbol appears in
$w_{\min}(M_0) = 2$ buckets, and the maximum minimal-row repetition of $M_0$ is $\Gamma(M_0) = 2$.
-/
theorem fig2Buckets_properties :
    Finset.univ.biUnion fig2Buckets = Finset.univ ∧
    (∀ i : Fin 3, (fig2Buckets i).card = 4) ∧
    minRowWeight (incidenceMatrix fig2Buckets) = 2 ∧
    maxMinRowRepetition (incidenceMatrix fig2Buckets) = 2 := by
  decide

end BinaryMatrixCombinatorics

end Papers.arxiv_1502_00842
