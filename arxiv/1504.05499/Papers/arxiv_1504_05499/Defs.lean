module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim,
   "Some identities of symmetry for q-Bernoulli polynomials under symmetric group of degree n",
   arXiv:1504.05499 (v1), https://arxiv.org/abs/1504.05499. Original paper copyright (c) 2015
   Dae San Kim, Taekyun Kim, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fin.VecNotation

/-!
# Symmetric-Group Weight Combinatorics and Multivariate $q$-Power-Sum Polynomials

This module develops the symmetric-group index embeddings, permuted weight products and
omitted-index co-products, multi-index Cartesian tuple boxes, Euclidean block-sum and $S_n$
reindexing identities, and the multivariate $q$-power-sum polynomial
$T_{m, q}(w_1, \dots, w_{n - 1} \mid l)$ underlying the $S_n$-symmetric identities for Carlitz
$q$-Bernoulli polynomials in `arXiv:1504.05499v1`.

## Main declarations

- `Papers.arxiv_1504_05499.permInitIdx`, `Papers.arxiv_1504_05499.permLastIdx`,
  `Papers.arxiv_1504_05499.eq_permLastIdx_or_exists_permInitIdx`: embeddings of the initial
  $n - 1$ indices and the final index into `Fin n`, together with index exhaustion.
- `Papers.arxiv_1504_05499.prefixWeightProd`, `Papers.arxiv_1504_05499.fullWeightProd`,
  `Papers.arxiv_1504_05499.prefixHatProd`, `Papers.arxiv_1504_05499.fullHatProd`,
  `Papers.arxiv_1504_05499.prefixWeightSum`, `Papers.arxiv_1504_05499.fullWeightSum`: permuted
  weight products $\prod_{j = 1}^{n - 1} w_{\sigma(j)}$, full weight products
  $\prod_{j = 1}^n w_j$, omitted-index co-products $\prod_{i \neq j} w_{\sigma(i)}$, and weighted
  index linear forms.
- `Papers.arxiv_1504_05499.prefixWeightProd_mul_div_sum`,
  `Papers.arxiv_1504_05499.prefixWeightProd_mul_shift_div_sum`: rational-fraction clearing
  identities in characteristic-zero division rings.
- `Papers.arxiv_1504_05499.prefixTupleBox`, `Papers.arxiv_1504_05499.fullTupleBox`,
  `Papers.arxiv_1504_05499.sum_range_add_mul_eq_sum_range_mul`,
  `Papers.arxiv_1504_05499.sum_prefixTupleBox_range_eq_sum_fullTupleBox`,
  `Papers.arxiv_1504_05499.sum_prefixTupleBox_range_symm`: Cartesian multi-index boxes, Euclidean
  division block-summation, and the master $S_n$-invariant tuple splitting and reindexing identity.
- `Papers.arxiv_1504_05499.symmetricQPowerSum`, `Papers.arxiv_1504_05499.permSymmetricQPowerSum`,
  `Papers.arxiv_1504_05499.permSymmetricQPowerSum_eq_sum_prefixTupleBox`: the multivariate
  $q$-power-sum polynomial $T_{m, q}(w_1, \dots, w_{n - 1} \mid l)$ and its permuted
  specialization.

## Source correspondence

- `arXiv:1504.05499v1`, Section 2 (`main.tex`, lines 152–320):
  - Equations (2.1)–(2.2) (lines 154–190, Euclidean range splitting and $S_n$ tuple-box invariance):
    `Papers.arxiv_1504_05499.permInitIdx`, `Papers.arxiv_1504_05499.permLastIdx`,
    `Papers.arxiv_1504_05499.prefixWeightProd`, `Papers.arxiv_1504_05499.fullWeightProd`,
    `Papers.arxiv_1504_05499.prefixHatProd`, `Papers.arxiv_1504_05499.fullHatProd`,
    `Papers.arxiv_1504_05499.prefixWeightSum`, `Papers.arxiv_1504_05499.fullWeightSum`,
    `Papers.arxiv_1504_05499.prefixTupleBox`, `Papers.arxiv_1504_05499.fullTupleBox`,
    `Papers.arxiv_1504_05499.sum_range_add_mul_eq_sum_range_mul`,
    `Papers.arxiv_1504_05499.sum_prefixTupleBox_range_eq_sum_fullTupleBox`,
    `Papers.arxiv_1504_05499.sum_prefixTupleBox_range_symm`.
  - Equations (2.3)–(2.6) (lines 211–268, clearing denominators in shifted arguments):
    `Papers.arxiv_1504_05499.prefixWeightProd_mul_div_sum`,
    `Papers.arxiv_1504_05499.prefixWeightProd_mul_shift_div_sum`.
  - Display equations at lines 311–320 (definition of $T_{m, q}(w_1, \dots, w_{n - 1} \mid l)$):
    `Papers.arxiv_1504_05499.symmetricQPowerSum`,
    `Papers.arxiv_1504_05499.permSymmetricQPowerSum`,
    `Papers.arxiv_1504_05499.permSymmetricQPowerSum_eq_sum_prefixTupleBox`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05499

section IndexEmbeddings

/-- Embed an initial index `j : Fin (n - 1)` (representing $1, \dots, n - 1$) into `Fin n`. -/
def permInitIdx {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩

/-- Explicit unfolding of `permInitIdx`. -/
lemma permInitIdx_def {n : ℕ} (j : Fin (n - 1)) :
    permInitIdx j = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ := rfl

@[simp, grind =]
lemma val_permInitIdx {n : ℕ} (j : Fin (n - 1)) : (permInitIdx j : ℕ) = j := rfl

/-- The initial-index embedding `permInitIdx` is injective. -/
lemma permInitIdx_injective {n : ℕ} : Function.Injective (@permInitIdx n) := by
  intro i j hij
  ext
  simpa using congrArg Fin.val hij

@[simp]
lemma permInitIdx_inj {n : ℕ} {i j : Fin (n - 1)} :
    permInitIdx i = permInitIdx j ↔ i = j :=
  permInitIdx_injective.eq_iff

/-- The distinguished final index `n - 1` inside `Fin n` (representing $n$ in $1$-indexed
notation) when $1 \le n$. -/
def permLastIdx {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Explicit unfolding of `permLastIdx`. -/
lemma permLastIdx_def {n : ℕ} (hn : 1 ≤ n) :
    permLastIdx hn = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := rfl

@[simp, grind =]
lemma val_permLastIdx {n : ℕ} (hn : 1 ≤ n) : (permLastIdx hn : ℕ) = n - 1 := rfl

/-- No initial index `permInitIdx j` coincides with the final index `permLastIdx hn`. -/
lemma permInitIdx_ne_permLastIdx {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) :
    permInitIdx j ≠ permLastIdx hn := by
  intro h
  have hv : (j : ℕ) = n - 1 := by simpa using congrArg Fin.val h
  exact Nat.ne_of_lt j.2 hv

/-- Symmetry of `permInitIdx_ne_permLastIdx`. -/
lemma permLastIdx_ne_permInitIdx {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) :
    permLastIdx hn ≠ permInitIdx j :=
  (permInitIdx_ne_permLastIdx hn j).symm

/-- Every index `r : Fin n` (for $1 \le n$) is either `permLastIdx hn` or `permInitIdx j` for some
`j : Fin (n - 1)`. -/
lemma eq_permLastIdx_or_exists_permInitIdx {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    r = permLastIdx hn ∨ ∃ j : Fin (n - 1), r = permInitIdx j := by
  by_cases hr : (r : ℕ) = n - 1
  · left
    ext
    simpa using hr
  · right
    have hlt : (r : ℕ) < n - 1 := by
      have hrn := r.2
      omega
    refine ⟨⟨r.1, hlt⟩, ?_⟩
    ext
    simp

private def permInitEmb (n : ℕ) : Fin (n - 1) ↪ Fin n :=
  ⟨permInitIdx, permInitIdx_injective⟩

private lemma permLastIdx_notMem_map_permInitEmb {n : ℕ} (hn : 1 ≤ n) :
    permLastIdx hn ∉ (Finset.univ : Finset (Fin (n - 1))).map (permInitEmb n) := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, permInitEmb, Function.Embedding.coeFn_mk]
  rintro ⟨j, hj⟩
  exact permInitIdx_ne_permLastIdx hn j hj

private lemma univ_eq_insert_permLastIdx {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ : Finset (Fin n)) =
      insert (permLastIdx hn) ((Finset.univ : Finset (Fin (n - 1))).map (permInitEmb n)) := by
  ext r
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, permInitEmb,
    Function.Embedding.coeFn_mk, true_iff]
  rcases eq_permLastIdx_or_exists_permInitIdx hn r with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl⟩

end IndexEmbeddings

section WeightProducts

/-- Product $\prod_{j = 1}^{n - 1} w_{\sigma(j)}$ of the first $n - 1$ weights permuted by
$\sigma \in S_n$. -/
def prefixWeightProd {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ j : Fin (n - 1), w (σ (permInitIdx j))

/-- Explicit unfolding of `prefixWeightProd`. -/
lemma prefixWeightProd_def {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd w σ = ∏ j : Fin (n - 1), w (σ (permInitIdx j)) := rfl

@[simp, grind =]
lemma prefixWeightProd_one_deg (w : Fin 1 → ℕ) (σ : Equiv.Perm (Fin 1)) :
    prefixWeightProd w σ = 1 := by
  simp [prefixWeightProd_def]

/-- If every weight satisfies $1 \le w_i$, then $1 \le \mathrm{prefixWeightProd}\, w\, \sigma$. -/
lemma prefixWeightProd_pos {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ : Equiv.Perm (Fin n)) : 1 ≤ prefixWeightProd w σ := by
  rw [prefixWeightProd_def]
  exact Finset.one_le_prod fun j _ ↦ hw (σ (permInitIdx j))

/-- If every weight satisfies $1 \le w_i$, then $\mathrm{prefixWeightProd}\, w\, \sigma \neq 0$. -/
lemma prefixWeightProd_ne_zero {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ : Equiv.Perm (Fin n)) : prefixWeightProd w σ ≠ 0 :=
  Nat.ne_of_gt (prefixWeightProd_pos hw σ)

/-- Full weight product $\prod_{j = 1}^n w_j$. -/
def fullWeightProd {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∏ j : Fin n, w j

/-- Explicit unfolding of `fullWeightProd`. -/
lemma fullWeightProd_def {n : ℕ} (w : Fin n → ℕ) :
    fullWeightProd w = ∏ j : Fin n, w j := rfl

/-- If every weight satisfies $1 \le w_i$, then $1 \le \mathrm{fullWeightProd}\, w$. -/
lemma fullWeightProd_pos {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) :
    1 ≤ fullWeightProd w := by
  rw [fullWeightProd_def]
  exact Finset.one_le_prod fun j _ ↦ hw j

/-- If every weight satisfies $1 \le w_i$, then $\mathrm{fullWeightProd}\, w \neq 0$. -/
lemma fullWeightProd_ne_zero {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) :
    fullWeightProd w ≠ 0 :=
  Nat.ne_of_gt (fullWeightProd_pos hw)

/-- Permutation invariance $\prod_{j = 1}^n w_{\sigma(j)} = \prod_{j = 1}^n w_j$ of the full weight
product. -/
lemma prod_perm_eq_fullWeightProd {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ j : Fin n, w (σ j)) = fullWeightProd w := by
  rw [fullWeightProd_def]
  exact Fintype.prod_equiv σ (fun j ↦ w (σ j)) w (fun _ ↦ rfl)

/-- Splitting identity $\left(\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right) w_{\sigma(n)} =
\prod_{j = 1}^n w_j$ for $1 \le n$. -/
lemma prefixWeightProd_mul_last {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd w σ * w (σ (permLastIdx hn)) = fullWeightProd w := by
  rw [← prod_perm_eq_fullWeightProd w σ, univ_eq_insert_permLastIdx hn,
    Finset.prod_insert (permLastIdx_notMem_map_permInitEmb hn), Finset.prod_map, mul_comm]
  rfl

/-- Omitted-index prefix co-product $\prod_{1 \le i \le n - 1,\, i \neq j} w_{\sigma(i)}$. -/
def prefixHatProd {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) : ℕ :=
  ∏ i ∈ Finset.univ.erase j, w (σ (permInitIdx i))

/-- Explicit unfolding of `prefixHatProd`. -/
lemma prefixHatProd_def {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    prefixHatProd w σ j = ∏ i ∈ Finset.univ.erase j, w (σ (permInitIdx i)) := rfl

/-- Multiplying `prefixHatProd w σ j` by the omitted factor $w_{\sigma(j)}$ recovers
`prefixWeightProd w σ`. -/
lemma prefixHatProd_mul_self {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    prefixHatProd w σ j * w (σ (permInitIdx j)) = prefixWeightProd w σ :=
  Finset.prod_erase_mul Finset.univ (fun i ↦ w (σ (permInitIdx i))) (Finset.mem_univ j)

/-- Omitted-index full co-product $\prod_{1 \le i \le n,\, i \neq r} w_i$. -/
def fullHatProd {n : ℕ} (w : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∏ i ∈ Finset.univ.erase r, w i

/-- Explicit unfolding of `fullHatProd`. -/
lemma fullHatProd_def {n : ℕ} (w : Fin n → ℕ) (r : Fin n) :
    fullHatProd w r = ∏ i ∈ Finset.univ.erase r, w i := rfl

/-- Multiplying `fullHatProd w r` by $w_r$ recovers `fullWeightProd w`. -/
lemma fullHatProd_mul_self {n : ℕ} (w : Fin n → ℕ) (r : Fin n) :
    fullHatProd w r * w r = fullWeightProd w :=
  Finset.prod_erase_mul Finset.univ w (Finset.mem_univ r)

private lemma fullHatProd_perm_apply {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (s : Fin n) :
    fullHatProd w (σ s) = ∏ i ∈ Finset.univ.erase s, w (σ i) := by
  rw [fullHatProd_def]
  refine Finset.prod_nbij' σ.symm σ ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    intro h
    apply hi
    simpa using congrArg σ h
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    exact σ.injective.ne hi
  · intro i _
    simp

/-- The prefix weight product $\prod_{j = 1}^{n - 1} w_{\sigma(j)}$ equals the full co-product
omitting $\sigma(n)$. -/
lemma prefixWeightProd_eq_fullHatProd_last {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd w σ = fullHatProd w (σ (permLastIdx hn)) := by
  rw [fullHatProd_perm_apply, univ_eq_insert_permLastIdx hn,
    Finset.erase_insert (permLastIdx_notMem_map_permInitEmb hn), Finset.prod_map]
  rfl

/-- Multiplying $w_{\sigma(n)}$ by the prefix co-product omitting $j$ yields the full co-product
omitting $\sigma(j)$. -/
lemma last_mul_prefixHatProd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    w (σ (permLastIdx hn)) * prefixHatProd w σ j = fullHatProd w (σ (permInitIdx j)) := by
  rw [fullHatProd_perm_apply, univ_eq_insert_permLastIdx hn,
    Finset.erase_insert_of_ne (permLastIdx_ne_permInitIdx hn j)]
  have hmap :
      ((Finset.univ : Finset (Fin (n - 1))).map (permInitEmb n)).erase (permInitIdx j) =
        ((Finset.univ : Finset (Fin (n - 1))).erase j).map (permInitEmb n) := by
    rw [Finset.map_erase]
    rfl
  have hnotMem :
      permLastIdx hn ∉ ((Finset.univ : Finset (Fin (n - 1))).erase j).map (permInitEmb n) :=
    fun h ↦
      permLastIdx_notMem_map_permInitEmb hn
        (Finset.map_subset_map.mpr (Finset.erase_subset _ _) h)
  rw [hmap, Finset.prod_insert hnotMem, Finset.prod_map]
  rfl

/-- Weighted prefix linear combination $\sum_{j = 1}^{n - 1} \left(\prod_{i \neq j}
w_{\sigma(i)}\right) k_j$. -/
def prefixWeightSum {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) : ℕ :=
  ∑ j : Fin (n - 1), prefixHatProd w σ j * k j

/-- Explicit unfolding of `prefixWeightSum`. -/
lemma prefixWeightSum_def {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) :
    prefixWeightSum w σ k = ∑ j : Fin (n - 1), prefixHatProd w σ j * k j := rfl

@[simp, grind =]
lemma prefixWeightSum_zero {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixWeightSum w σ 0 = 0 := by
  simp [prefixWeightSum_def]

@[simp, grind =]
lemma prefixWeightSum_one_deg (w : Fin 1 → ℕ) (σ : Equiv.Perm (Fin 1))
    (k : Fin (1 - 1) → ℕ) :
    prefixWeightSum w σ k = 0 := by
  simp [prefixWeightSum_def]

/-- Weighted full linear combination $\sum_{r = 1}^n \left(\prod_{i \neq r} w_i\right) K_r$. -/
def fullWeightSum {n : ℕ} (w : Fin n → ℕ) (K_tup : Fin n → ℕ) : ℕ :=
  ∑ r : Fin n, fullHatProd w r * K_tup r

/-- Explicit unfolding of `fullWeightSum`. -/
lemma fullWeightSum_def {n : ℕ} (w : Fin n → ℕ) (K_tup : Fin n → ℕ) :
    fullWeightSum w K_tup = ∑ r : Fin n, fullHatProd w r * K_tup r := rfl

@[simp, grind =]
lemma fullWeightSum_zero {n : ℕ} (w : Fin n → ℕ) : fullWeightSum w 0 = 0 := by
  simp [fullWeightSum_def]

end WeightProducts

section FractionClearing

variable {F : Type*} [DivisionRing F] [CharZero F]

/-- Clearing denominators in $\left(\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right) \left(w_{\sigma(n)}
\sum_{j = 1}^{n - 1} \frac{k_j}{w_{\sigma(j)}}\right)$ inside a characteristic-zero division ring
yields $w_{\sigma(n)} \sum_{j = 1}^{n - 1} \left(\prod_{i \neq j} w_{\sigma(i)}\right) k_j$. -/
theorem prefixWeightProd_mul_div_sum {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    (prefixWeightProd w σ : F) *
        ((w (σ (permLastIdx hn)) : F) *
          ∑ j : Fin (n - 1), (k j : F) / (w (σ (permInitIdx j)) : F)) =
      ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : F) := by
  have hcomm :
      (prefixWeightProd w σ : F) * (w (σ (permLastIdx hn)) : F) =
        (w (σ (permLastIdx hn)) : F) * (prefixWeightProd w σ : F) :=
    (Nat.cast_commute (prefixWeightProd w σ) (w (σ (permLastIdx hn)) : F)).eq
  rw [← mul_assoc, hcomm, mul_assoc, Finset.mul_sum, Nat.cast_mul, prefixWeightSum_def,
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw_ne : (w (σ (permInitIdx j)) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw (σ (permInitIdx j))))
  have hprod : (prefixWeightProd w σ : F) =
      (prefixHatProd w σ j : F) * (w (σ (permInitIdx j)) : F) := by
    rw [← prefixHatProd_mul_self w σ j, Nat.cast_mul]
  have hkcomm : (k j : F) * (w (σ (permInitIdx j)) : F)⁻¹ =
      (w (σ (permInitIdx j)) : F)⁻¹ * (k j : F) :=
    ((Nat.cast_commute (w (σ (permInitIdx j))) (k j : F)).inv_left₀.eq).symm
  rw [hprod, div_eq_mul_inv, hkcomm, mul_assoc, ← mul_assoc (w (σ (permInitIdx j)) : F),
    mul_inv_cancel₀ hw_ne, one_mul, Nat.cast_mul]

/-- Clearing denominators in $\left(\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right)
\left(y + w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j = 1}^{n - 1} \frac{k_j}{w_{\sigma(j)}}\right)$
inside a characteristic-zero division ring. -/
theorem prefixWeightProd_mul_shift_div_sum {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x y : F) :
    (prefixWeightProd w σ : F) *
        (y + (w (σ (permLastIdx hn)) : F) * x +
          (w (σ (permLastIdx hn)) : F) *
            ∑ j : Fin (n - 1), (k j : F) / (w (σ (permInitIdx j)) : F)) =
      (prefixWeightProd w σ : F) * y + (fullWeightProd w : F) * x +
        ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : F) := by
  rw [mul_add, mul_add, ← mul_assoc (prefixWeightProd w σ : F) (w (σ (permLastIdx hn)) : F) x,
    ← Nat.cast_mul, prefixWeightProd_mul_last hn w σ, prefixWeightProd_mul_div_sum hn hw σ k]

end FractionClearing

section TupleBoxesAndReindexing

/-- Cartesian box $\prod_{l = 1}^{n - 1} \{0, \dots, w_{\sigma(l)} - 1\}$ of prefix multi-indices
`k : Fin (n - 1) → ℕ`. -/
def prefixTupleBox {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1) → ℕ) :=
  Fintype.piFinset fun l : Fin (n - 1) ↦ Finset.range (w (σ (permInitIdx l)))

/-- Explicit unfolding of `prefixTupleBox`. -/
lemma prefixTupleBox_def {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixTupleBox w σ =
      Fintype.piFinset fun l : Fin (n - 1) ↦ Finset.range (w (σ (permInitIdx l))) := rfl

@[simp, grind =]
lemma mem_prefixTupleBox {n : ℕ} {w : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    {k : Fin (n - 1) → ℕ} :
    k ∈ prefixTupleBox w σ ↔ ∀ l : Fin (n - 1), k l < w (σ (permInitIdx l)) := by
  simp [prefixTupleBox_def]

@[simp, grind =]
lemma card_prefixTupleBox {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (prefixTupleBox w σ).card = prefixWeightProd w σ := by
  simp [prefixTupleBox_def, prefixWeightProd_def]

/-- Full Cartesian box $\prod_{r = 1}^n \{0, \dots, w_r - 1\}$ of multi-indices
`K_tup : Fin n → ℕ`. -/
def fullTupleBox {n : ℕ} (w : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun r : Fin n ↦ Finset.range (w r)

/-- Explicit unfolding of `fullTupleBox`. -/
lemma fullTupleBox_def {n : ℕ} (w : Fin n → ℕ) :
    fullTupleBox w = Fintype.piFinset fun r : Fin n ↦ Finset.range (w r) := rfl

@[simp, grind =]
lemma mem_fullTupleBox {n : ℕ} {w : Fin n → ℕ} {K_tup : Fin n → ℕ} :
    K_tup ∈ fullTupleBox w ↔ ∀ r : Fin n, K_tup r < w r := by
  simp [fullTupleBox_def]

@[simp, grind =]
lemma card_fullTupleBox {n : ℕ} (w : Fin n → ℕ) :
    (fullTupleBox w).card = fullWeightProd w := by
  simp [fullTupleBox_def, fullWeightProd_def]

/-- Euclidean division block-sum identity: summing $g(m + d y)$ over $0 \le m < d$ and
$0 \le y < P$ equals summing $g(z)$ over $0 \le z < d P$. -/
theorem sum_range_add_mul_eq_sum_range_mul {M : Type*} [AddCommMonoid M] (d P : ℕ)
    (g : ℕ → M) :
    ∑ m ∈ Finset.range d, ∑ y ∈ Finset.range P, g (m + d * y) =
      ∑ z ∈ Finset.range (d * P), g z := by
  induction P with
  | zero => simp
  | succ P ih =>
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm]

private def combinePermTuple {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin (n - 1) → ℕ) × ℕ) (r : Fin n) : ℕ :=
  if hr : (σ.symm r : ℕ) < n - 1 then p.1 ⟨(σ.symm r).1, hr⟩ else p.2

private def splitPermTuple {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (K_tup : Fin n → ℕ) : (Fin (n - 1) → ℕ) × ℕ :=
  (fun j ↦ K_tup (σ (permInitIdx j)), K_tup (σ (permLastIdx hn)))

private lemma combinePermTuple_permInitIdx {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin (n - 1) → ℕ) × ℕ) (j : Fin (n - 1)) :
    combinePermTuple σ p (σ (permInitIdx j)) = p.1 j := by
  simp [combinePermTuple, j.2]

private lemma combinePermTuple_permLastIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : (Fin (n - 1) → ℕ) × ℕ) :
    combinePermTuple σ p (σ (permLastIdx hn)) = p.2 := by
  simp [combinePermTuple]

private lemma splitPermTuple_combinePermTuple {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : (Fin (n - 1) → ℕ) × ℕ) :
    splitPermTuple hn σ (combinePermTuple σ p) = p := by
  ext j
  · exact combinePermTuple_permInitIdx σ p j
  · exact combinePermTuple_permLastIdx hn σ p

private lemma combinePermTuple_splitPermTuple {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (K_tup : Fin n → ℕ) :
    combinePermTuple σ (splitPermTuple hn σ K_tup) = K_tup := by
  funext r
  obtain ⟨s, rfl⟩ := σ.surjective r
  rcases eq_permLastIdx_or_exists_permInitIdx hn s with rfl | ⟨j, rfl⟩
  · exact combinePermTuple_permLastIdx hn σ (splitPermTuple hn σ K_tup)
  · exact combinePermTuple_permInitIdx σ (splitPermTuple hn σ K_tup) j

private lemma fullWeightSum_combinePermTuple {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (p : (Fin (n - 1) → ℕ) × ℕ) :
    fullWeightSum w (combinePermTuple σ p) =
      prefixWeightProd w σ * p.2 + w (σ (permLastIdx hn)) * prefixWeightSum w σ p.1 := by
  rw [fullWeightSum_def,
    ← Fintype.sum_equiv σ (fun s ↦ fullHatProd w (σ s) * combinePermTuple σ p (σ s))
        (fun r ↦ fullHatProd w r * combinePermTuple σ p r) (fun _ ↦ rfl),
    univ_eq_insert_permLastIdx hn,
    Finset.sum_insert (permLastIdx_notMem_map_permInitEmb hn), Finset.sum_map]
  simp only [permInitEmb, Function.Embedding.coeFn_mk,
    combinePermTuple_permLastIdx hn σ p, combinePermTuple_permInitIdx σ p,
    ← prefixWeightProd_eq_fullHatProd_last hn w σ, ← last_mul_prefixHatProd hn w σ]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← prefixWeightSum_def]

/-- Master $S_n$ tuple-box splitting and reindexing theorem: summing over
`k ∈ prefixTupleBox w σ` and `m ∈ Finset.range (w (σ (permLastIdx hn)))` reindexes bijectively onto
`fullTupleBox w`. -/
theorem sum_prefixTupleBox_range_eq_sum_fullTupleBox {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (G : ℕ → M) :
    ∑ k ∈ prefixTupleBox w σ,
        ∑ m ∈ Finset.range (w (σ (permLastIdx hn))),
          G (prefixWeightProd w σ * m + w (σ (permLastIdx hn)) * prefixWeightSum w σ k) =
      ∑ K_tup ∈ fullTupleBox w, G (fullWeightSum w K_tup) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (combinePermTuple σ) (splitPermTuple hn σ) ?_ ?_
    (fun p _ ↦ splitPermTuple_combinePermTuple hn σ p)
    (fun K_tup _ ↦ combinePermTuple_splitPermTuple hn σ K_tup) ?_
  · intro p hp
    simp only [Finset.mem_product, mem_prefixTupleBox, Finset.mem_range] at hp
    rw [mem_fullTupleBox]
    intro r
    obtain ⟨s, rfl⟩ := σ.surjective r
    rcases eq_permLastIdx_or_exists_permInitIdx hn s with rfl | ⟨j, rfl⟩
    · simpa [combinePermTuple_permLastIdx hn σ p] using hp.2
    · simpa [combinePermTuple_permInitIdx σ p j] using hp.1 j
  · intro K_tup hK
    rw [mem_fullTupleBox] at hK
    simp only [Finset.mem_product, mem_prefixTupleBox, Finset.mem_range, splitPermTuple]
    exact ⟨fun l ↦ hK (σ (permInitIdx l)), hK (σ (permLastIdx hn))⟩
  · intro p _
    rw [fullWeightSum_combinePermTuple hn w σ p]

/-- Symmetry of the double sum over `prefixTupleBox w σ` and
`Finset.range (w (σ (permLastIdx hn)))` between any two permutations `σ τ : Equiv.Perm (Fin n)`. -/
theorem sum_prefixTupleBox_range_symm {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) (G : ℕ → M) :
    ∑ k ∈ prefixTupleBox w σ,
        ∑ m ∈ Finset.range (w (σ (permLastIdx hn))),
          G (prefixWeightProd w σ * m + w (σ (permLastIdx hn)) * prefixWeightSum w σ k) =
      ∑ k ∈ prefixTupleBox w τ,
        ∑ m ∈ Finset.range (w (τ (permLastIdx hn))),
          G (prefixWeightProd w τ * m + w (τ (permLastIdx hn)) * prefixWeightSum w τ k) := by
  rw [sum_prefixTupleBox_range_eq_sum_fullTupleBox hn w σ G,
    sum_prefixTupleBox_range_eq_sum_fullTupleBox hn w τ G]

end TupleBoxesAndReindexing

section SymmetricQPowerSum

/-- Multivariate $q$-power-sum polynomial $T_{m, q}(u_1, \dots, u_r \mid l)$ over a commutative
semiring `A`:
$$T_{m, q}(u_1, \dots, u_r \mid l) =
  \sum_{k \in \prod_{s = 1}^r \{0, \dots, u_s - 1\}}
    q^{(l + 1) \sum_{j = 1}^r (\prod_{i \neq j} u_i) k_j}
    \left[\sum_{j = 1}^r \left(\prod_{i \neq j} u_i\right) k_j\right]_q^{m - l}.$$
The exponent $m - l$ uses natural-number subtraction (`0 ≤ l ≤ m` in standard applications). -/
def symmetricQPowerSum {A : Type*} [CommSemiring A] (q : A) {r : ℕ} (u : Fin r → ℕ)
    (m l : ℕ) : A :=
  ∑ k ∈ Fintype.piFinset (fun s : Fin r ↦ Finset.range (u s)),
    q ^ ((l + 1) * ∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u i) * k j) *
      QAnalogue.qInt q (∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u i) * k j) ^ (m - l)

/-- Explicit unfolding of `symmetricQPowerSum`. -/
lemma symmetricQPowerSum_def {A : Type*} [CommSemiring A] (q : A) {r : ℕ} (u : Fin r → ℕ)
    (m l : ℕ) :
    symmetricQPowerSum q u m l =
      ∑ k ∈ Fintype.piFinset (fun s : Fin r ↦ Finset.range (u s)),
        q ^ ((l + 1) * ∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u i) * k j) *
          QAnalogue.qInt q (∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u i) * k j) ^ (m - l) := rfl

@[simp, grind =]
lemma symmetricQPowerSum_zero_vars {A : Type*} [CommSemiring A] (q : A) (u : Fin 0 → ℕ)
    (m l : ℕ) :
    symmetricQPowerSum q u m l = if m ≤ l then 1 else 0 := by
  have hbox : Fintype.piFinset (fun s : Fin 0 ↦ Finset.range (u s)) = {0} := by
    ext k
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim k 0, fun _ s ↦ s.elim0⟩
  rw [symmetricQPowerSum_def, hbox, Finset.sum_singleton]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_mul,
    QAnalogue.qInt_zero]
  by_cases hml : m ≤ l
  · simp [hml, Nat.sub_eq_zero_of_le hml]
  · simp [hml, zero_pow (Nat.sub_ne_zero_of_lt (Nat.lt_of_not_ge hml))]

/-- Every ring homomorphism between commutative semirings preserves
`symmetricQPowerSum`. -/
lemma map_symmetricQPowerSum {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (q : A) {r : ℕ} (u : Fin r → ℕ) (m l : ℕ) :
    f (symmetricQPowerSum q u m l) = symmetricQPowerSum (f q) u m l := by
  simp [symmetricQPowerSum_def, QAnalogue.map_qInt]

/-- The polynomial $T_{m, q}(u_1, \dots, u_r \mid l)$ is symmetric in the weight tuple $u$. -/
theorem symmetricQPowerSum_comp_perm {A : Type*} [CommSemiring A] (q : A) {r : ℕ}
    (u : Fin r → ℕ) (π : Equiv.Perm (Fin r)) (m l : ℕ) :
    symmetricQPowerSum q (u ∘ π) m l = symmetricQPowerSum q u m l := by
  simp only [symmetricQPowerSum_def, Function.comp_apply]
  refine Finset.sum_nbij' (fun k s ↦ k (π.symm s)) (fun k s ↦ k (π s)) ?_ ?_
    (fun k _ ↦ by funext s; simp) (fun k _ ↦ by funext s; simp) ?_
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
    intro s
    simpa using hk (π.symm s)
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
    intro s
    exact hk (π s)
  · intro k _
    have hsum :
        (∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u (π i)) * k j) =
          ∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, u i) * k (π.symm j) := by
      refine Fintype.sum_equiv π _ _ fun j ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact (fullHatProd_perm_apply u π j).symm
    rw [hsum]

/-- Permuted specialization $T_{m, q}(w_{\sigma(1)}, \dots, w_{\sigma(n - 1)} \mid l)$ of
`symmetricQPowerSum` along a permutation $\sigma \in S_n$. -/
def permSymmetricQPowerSum {A : Type*} [CommSemiring A] (q : A) {n : ℕ} (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (m l : ℕ) : A :=
  symmetricQPowerSum q (fun s : Fin (n - 1) ↦ w (σ (permInitIdx s))) m l

/-- Explicit unfolding of `permSymmetricQPowerSum`. -/
lemma permSymmetricQPowerSum_def {A : Type*} [CommSemiring A] (q : A) {n : ℕ}
    (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m l : ℕ) :
    permSymmetricQPowerSum q w σ m l =
      symmetricQPowerSum q (fun s : Fin (n - 1) ↦ w (σ (permInitIdx s))) m l := rfl

/-- Explicit expansion of `permSymmetricQPowerSum` as a sum over
`prefixTupleBox` indexed by `prefixWeightSum`. -/
theorem permSymmetricQPowerSum_eq_sum_prefixTupleBox {A : Type*} [CommSemiring A] (q : A)
    {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m l : ℕ) :
    permSymmetricQPowerSum q w σ m l =
      ∑ k ∈ prefixTupleBox w σ,
        q ^ ((l + 1) * prefixWeightSum w σ k) *
          QAnalogue.qInt q (prefixWeightSum w σ k) ^ (m - l) := rfl

@[simp, grind =]
lemma permSymmetricQPowerSum_one_deg {A : Type*} [CommSemiring A] (q : A) (w : Fin 1 → ℕ)
    (σ : Equiv.Perm (Fin 1)) (m l : ℕ) :
    permSymmetricQPowerSum q w σ m l = if m ≤ l then 1 else 0 :=
  symmetricQPowerSum_zero_vars q _ m l

/-- Every ring homomorphism between commutative semirings preserves
`permSymmetricQPowerSum`. -/
lemma map_permSymmetricQPowerSum {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (q : A) {n : ℕ} (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m l : ℕ) :
    f (permSymmetricQPowerSum q w σ m l) = permSymmetricQPowerSum (f q) w σ m l :=
  map_symmetricQPowerSum f q _ m l

/-- Positive evaluation benchmark: for $n = 3$, $w = (2, 1, 1)$, $\sigma = 1$, $m = 1$, and
$l = 0$, the polynomial $T_{1, q}(2, 1 \mid 0)$ equals $q$ in any commutative semiring. -/
theorem permSymmetricQPowerSum_two_one_one {A : Type*} [CommSemiring A] (q : A) :
    permSymmetricQPowerSum q ![2, 1, 1] 1 1 0 = q := by
  rw [permSymmetricQPowerSum_eq_sum_prefixTupleBox]
  have hsingle :
      ∑ k ∈ prefixTupleBox (![2, 1, 1] : Fin 3 → ℕ) 1,
          q ^ ((0 + 1) * prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 k) *
            QAnalogue.qInt q (prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 k) ^ (1 - 0) =
        q ^ ((0 + 1) * prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 ![1, 0]) *
          QAnalogue.qInt q (prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 ![1, 0]) ^ (1 - 0) := by
    refine Finset.sum_eq_single ![1, 0] ?_ ?_
    · intro k hk hne
      rw [mem_prefixTupleBox] at hk
      have hk0 : k 0 < 2 := hk 0
      have hk1 : k 1 < 1 := hk 1
      have hk0_eq : k 0 = 0 := by
        by_contra h0
        apply hne
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          omega
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          omega
      have hsum0 : prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 k = 0 := by
        rw [prefixWeightSum_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hk1_eq : k 1 = 0 := by omega
        fin_cases j <;> simp [hk0_eq, hk1_eq]
      simp [hsum0]
    · intro hnotMem
      exfalso
      apply hnotMem
      rw [mem_prefixTupleBox]
      intro l
      fin_cases l <;> decide
  rw [hsingle]
  have hwsum : prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 ![1, 0] = 1 := by decide
  simp [hwsum]

/-- Non-vanishing rational specialization witness: at $q = 2 \in \mathbb{Q}$,
$T_{1, 2}(2, 1 \mid 0) = 2 \neq 0$. -/
theorem permSymmetricQPowerSum_two_one_one_rat_ne_zero :
    permSymmetricQPowerSum (2 : ℚ) ![2, 1, 1] 1 1 0 = 2 ∧
      permSymmetricQPowerSum (2 : ℚ) ![2, 1, 1] 1 1 0 ≠ 0 := by
  rw [permSymmetricQPowerSum_two_one_one]
  exact ⟨rfl, by norm_num⟩

/-- Contrast witness showing that replacing the inner sum $\sum_{j = 1}^{n - 1}$ inside the
$q$-integer bracket by $\prod_{j = 1}^{n - 1}$ collapses identically to $0$ on
$w = (2, 1, 1)$, $\sigma = 1$, $m = 1$, $l = 0$ (whereas
`permSymmetricQPowerSum_two_one_one` evaluates to $q$). -/
theorem prod_bracket_variant_two_one_one_eq_zero {A : Type*} [CommSemiring A] (q : A) :
    (∑ k ∈ prefixTupleBox (![2, 1, 1] : Fin 3 → ℕ) 1,
        q ^ ((0 + 1) * prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 k) *
          QAnalogue.qInt q
            (∏ j : Fin (3 - 1), prefixHatProd (![2, 1, 1] : Fin 3 → ℕ) 1 j * k j) ^ (1 - 0)) =
      0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mem_prefixTupleBox] at hk
  have hk1 : k 1 = 0 := by
    have hlt : k 1 < 1 := hk 1
    omega
  have hprod : (∏ j : Fin 2, prefixHatProd (![2, 1, 1] : Fin 3 → ℕ) 1 j * k j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (by simp [hk1])
  change _ * QAnalogue.qInt q
      (∏ j : Fin 2, prefixHatProd (![2, 1, 1] : Fin 3 → ℕ) 1 j * k j) ^ 1 = 0
  rw [hprod, QAnalogue.qInt_zero, pow_one, mul_zero]

end SymmetricQPowerSum

end Papers.arxiv_1504_05499
