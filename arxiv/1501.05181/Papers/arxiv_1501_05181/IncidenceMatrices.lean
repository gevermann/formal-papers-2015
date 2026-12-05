module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Pouzet, Hamza Si Kaddour,
   "Isomorphy up to complementation", arXiv:1501.05181v1, https://arxiv.org/abs/1501.05181.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1501_05181.IncidenceMatrixRank

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wilson's Rank Formula, Gottlieb–Kantor, Kneser Non-Singularity, and Lucas's Theorem

This module formalizes Section 2.2 (up to and including the mod-`2` rank characterization) of
Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to complementation* (`arXiv:1501.05181v1`),
under standard Lean axioms, building on `Papers.«arxiv-1501.05181».IncidenceMatrixRank`.

## Main declarations

- `Papers.«arxiv-1501.05181».rank_subsetIncidenceMatrix_zmod`: R. M. Wilson's mod-`p` rank formula
  for `W_{t, k}` over `ZMod p` for prime `p`.
- `Papers.«arxiv-1501.05181».rank_subsetIncidenceMatrix_rat`,
  `Papers.«arxiv-1501.05181».vecMul_subsetIncidenceMatrix_rat_eq_zero_iff`,
  `Papers.«arxiv-1501.05181».vecMul_subsetIncidenceMatrix_rat_injective`: the Gottlieb–Kantor
  full-row-rank theorem over `ℚ`.
- `Papers.«arxiv-1501.05181».rank_adjMatrix_kneserGraph_rat`,
  `Papers.«arxiv-1501.05181».det_adjMatrix_kneserGraph_rat_ne_zero`,
  `Papers.«arxiv-1501.05181».isUnit_det_adjMatrix_kneserGraph_rat`: non-singularity of the Kneser
  graph adjacency matrix `A_{t, v}` over `ℚ` when `1 ≤ t` and `2 * t ≤ Fintype.card V`.
- `Papers.«arxiv-1501.05181».baseDigit`, `Papers.«arxiv-1501.05181».lucas_choose_modEq`,
  `Papers.«arxiv-1501.05181».dvd_choose_iff_exists_baseDigit_lt`,
  `Papers.«arxiv-1501.05181».odd_choose_iff_forall_bit_imp`,
  `Papers.«arxiv-1501.05181».exists_eq_two_pow_iff_forall_even_choose`: Lucas's theorem and its
  digit-divisibility, parity, and prime-power consequences.
- `Papers.«arxiv-1501.05181».rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff`,
  `Papers.«arxiv-1501.05181».vecMul_subsetIncidenceMatrix_zmod_two_ones`,
  `Papers.«arxiv-1501.05181».finrank_ker_vecMul_subsetIncidenceMatrix_zmod_two`: exact
  characterization of when `W_{h, k}` has mod-`2` rank `(|V|.choose h) - 1`, together with left
  kernel helpers over `ZMod 2`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 178–289):
- Lines 180–184: `subsetIncidenceMatrix` (`W_{t, k}`, in `IncidenceMatrixRank`).
- `\label{gottlieb-kantor}` (Theorem 3, line 187): `rank_subsetIncidenceMatrix_rat`,
  `vecMul_subsetIncidenceMatrix_rat_eq_zero_iff`, `vecMul_subsetIncidenceMatrix_rat_injective`.
- `\label{Ka}` (Theorem 4, lines 191–197): `det_subsetIncidenceMatrix_compl_rat_ne_zero`,
  `rank_adjMatrix_kneserGraph_rat`, `det_adjMatrix_kneserGraph_rat_ne_zero`,
  `isUnit_det_adjMatrix_kneserGraph_rat`.
- `\label{thm Wilson}` (Theorem 5, line 216): `rank_subsetIncidenceMatrix_zmod`, generalized to
  arbitrary fields in `rank_subsetIncidenceMatrix_field`.
- `\label{lucas}` (Theorem 6, line 238): `lucas_choose_modEq`, `lucas_choose_modEq_log`.
- `\label{cor-lucas}` (Corollary 1, line 248): `dvd_choose_iff_exists_baseDigit_lt`,
  `dvd_choose_iff_exists_baseDigit_lt_le_log`, `odd_choose_iff_forall_bit_imp`,
  `odd_choose_iff_forall_bit_imp_le_log`, `exists_eq_two_pow_iff_forall_even_choose`.
- `\label{rank}` (Corollary 2, line 261):
  `rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff`.

## Formalization notes

- In `main.tex` (`arXiv:1501.05181v1`), lines 191–197 identify
  `W_{t, v - t}` with the adjacency matrix `A_{t, v}` of the Kneser graph `KG(t, v)` and state
  Theorem 4 (`\label{Ka}`) for `t ≤ v / 2` (with standing `t ≥ 0`). For `t = 0`, `W_{0, v}` is the
  `1 × 1` matrix `1` (`det_subsetIncidenceMatrix_compl_rat_ne_zero`, nonsingular for all
  `2 * t ≤ Fintype.card V`), whereas the simple graph `SimpleGraph.kneserGraph V 0` is irreflexive
  (`adjMatrix = 0`), so `det ((SimpleGraph.kneserGraph V 0).adjMatrix ℚ) = 0`
  (`det_adjMatrix_kneserGraph_zero_eq_zero`). Simple-graph non-singularity therefore carries
  `1 ≤ t` (`det_adjMatrix_kneserGraph_rat_ne_zero`).
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_1501_05181

/-! ### 1. Wilson's Mod-`p` Rank Formula -/

section WilsonZMod

/-- **R. M. Wilson's Theorem**: for any prime `p`, `k ≤ |V|`, and `t ≤ min k (|V| - k)`, the
mod-`p` rank of `W_{t, k}` equals `∑ (|V|.choose i - |V|.choose (i - 1))` over `0 ≤ i ≤ t` such
that `p` does not divide `(k - i).choose (t - i)`. -/
theorem rank_subsetIncidenceMatrix_zmod {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ)
    [Fact p.Prime] {t k : ℕ} (hk : k ≤ Fintype.card V)
    (ht : t ≤ min k (Fintype.card V - k)) :
    (subsetIncidenceMatrix (ZMod p) V t k).rank =
      ∑ i ∈ (Finset.range (t + 1)).filter (fun i ↦ ¬ p ∣ (k - i).choose (t - i)),
        ((Fintype.card V).choose i - if i = 0 then 0 else (Fintype.card V).choose (i - 1)) := by
  classical
  rw [rank_subsetIncidenceMatrix_field (𝔽 := ZMod p) hk ht]
  congr 1
  ext i
  simp [ZMod.natCast_eq_zero_iff]

end WilsonZMod

/-! ### 2. Gottlieb–Kantor Theorem and Kneser Graph Non-Singularity -/

section GottliebKantor

/-- **Gottlieb–Kantor Theorem**: for `k ≤ |V|` and `t ≤ min k (|V| - k)`, `W_{t, k}` has full
row rank `(|V|.choose t)` over `ℚ`. -/
theorem rank_subsetIncidenceMatrix_rat {V : Type*} [Fintype V] [DecidableEq V] {t k : ℕ}
    (hk : k ≤ Fintype.card V) (ht : t ≤ min k (Fintype.card V - k)) :
    (subsetIncidenceMatrix ℚ V t k).rank = (Fintype.card V).choose t := by
  have htk : t ≤ k := ht.trans (min_le_left _ _)
  have h2tv : 2 * t ≤ Fintype.card V := by
    have := ht.trans (min_le_right _ _)
    omega
  rw [rank_subsetIncidenceMatrix_field (𝔽 := ℚ) hk ht]
  have hfilt : (Finset.range (t + 1)).filter (fun i ↦ ((k - i).choose (t - i) : ℚ) ≠ 0) =
      Finset.range (t + 1) := by
    rw [Finset.filter_eq_self]
    intro i hi
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : 0 < (k - i).choose (t - i) := Nat.choose_pos (by omega)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [hfilt]
  simpa only [ballotDiff_def] using sum_ballotDiff h2tv

/-- Generic linear algebra helper: for any matrix `A : Matrix m n 𝔽` over a field `𝔽`,
`finrank 𝔽 (LinearMap.ker A.vecMulLinear) = Fintype.card m - A.rank`. -/
private lemma finrank_ker_vecMulLinear {𝔽 m n : Type*} [Field 𝔽] [Fintype m] [Fintype n]
    (A : Matrix m n 𝔽) :
    Module.finrank 𝔽 (LinearMap.ker A.vecMulLinear) = Fintype.card m - A.rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  have hdom : Module.finrank 𝔽 (m → 𝔽) = Fintype.card m := Module.finrank_fintype_fun_eq_card 𝔽
  have hrange : Module.finrank 𝔽 (LinearMap.range A.vecMulLinear) = A.rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  omega

/-- Left multiplication by `W_{t, k}` over `ℚ` has trivial kernel when
`k ≤ Fintype.card V` and `t ≤ min k (Fintype.card V - k)`. -/
theorem vecMul_subsetIncidenceMatrix_rat_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {t k : ℕ} (hk : k ≤ Fintype.card V) (ht : t ≤ min k (Fintype.card V - k))
    (w : Set.powersetCard V t → ℚ) :
    w ᵥ* subsetIncidenceMatrix ℚ V t k = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, Matrix.zero_vecMul]⟩
  have hker : Module.finrank ℚ (LinearMap.ker (subsetIncidenceMatrix ℚ V t k).vecMulLinear) = 0 :=
    by
      rw [finrank_ker_vecMulLinear, rank_subsetIncidenceMatrix_rat hk ht,
        ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
        Nat.sub_self]
  have hbot : LinearMap.ker (subsetIncidenceMatrix ℚ V t k).vecMulLinear = ⊥ :=
    (Submodule.finrank_eq_zero).mp hker
  have hw_mem : w ∈ LinearMap.ker (subsetIncidenceMatrix ℚ V t k).vecMulLinear := hw
  rwa [hbot, Submodule.mem_bot] at hw_mem

/-- Left multiplication by `W_{t, k}` over `ℚ` is injective when
`k ≤ Fintype.card V` and `t ≤ min k (Fintype.card V - k)`. -/
theorem vecMul_subsetIncidenceMatrix_rat_injective {V : Type*} [Fintype V] [DecidableEq V]
    {t k : ℕ} (hk : k ≤ Fintype.card V) (ht : t ≤ min k (Fintype.card V - k)) :
    Function.Injective
      (fun w : Set.powersetCard V t → ℚ ↦ w ᵥ* subsetIncidenceMatrix ℚ V t k) := by
  intro w₁ w₂ hEq
  dsimp only at hEq
  have hsub : (w₁ - w₂) ᵥ* subsetIncidenceMatrix ℚ V t k = 0 := by
    rw [Matrix.sub_vecMul, hEq, sub_self]
  exact sub_eq_zero.mp ((vecMul_subsetIncidenceMatrix_rat_eq_zero_iff hk ht (w₁ - w₂)).mp hsub)

/-- Canonical vertex equivalence between `Set.powersetCard V t` and the vertex type
`{s : Finset V // s.card = t}` of `SimpleGraph.kneserGraph V t`. -/
@[expose] def kneserVertexEquiv (V : Type*) (t : ℕ) :
    Set.powersetCard V t ≃ {s : Finset V // s.card = t} where
  toFun s := ⟨s.1, Set.powersetCard.card_eq s⟩
  invFun s := ⟨s.1, Set.powersetCard.mem_iff.mpr s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem kneserVertexEquiv_apply_val (V : Type*) (t : ℕ) (s : Set.powersetCard V t) :
    ((kneserVertexEquiv V t s) : Finset V) = (s : Finset V) :=
  rfl

@[simp, grind =]
theorem kneserVertexEquiv_symm_apply_val (V : Type*) (t : ℕ) (s : {s : Finset V // s.card = t}) :
    ((kneserVertexEquiv V t).symm s : Finset V) = s.1 :=
  rfl

/-- For `1 ≤ t` and `t ≤ Fintype.card V`, reindexing the Kneser graph adjacency matrix over any
semiring `R` recovers `subsetIncidenceMatrix R V t (Fintype.card V - t)` via column
complementation. -/
theorem reindex_adjMatrix_kneserGraph (R : Type*) [Semiring R] (V : Type*) [Fintype V]
    [DecidableEq V] {t : ℕ} (ht1 : 1 ≤ t) (htv : t ≤ Fintype.card V) :
    ((SimpleGraph.kneserGraph V t).adjMatrix R).reindex
        (kneserVertexEquiv V t).symm
        ((kneserVertexEquiv V t).symm.trans
          (Set.powersetCard.compl (m := Fintype.card V - t) (n := t) (by omega))) =
      subsetIncidenceMatrix R V t (Fintype.card V - t) := by
  ext T K
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, subsetIncidenceMatrix_apply,
    SimpleGraph.kneserGraph_adj_iff_disjoint ht1]
  have hiff : Disjoint ((kneserVertexEquiv V t T).1)
      ((kneserVertexEquiv V t
        ((Set.powersetCard.compl (m := Fintype.card V - t) (n := t) (by omega)).symm K)).1) ↔
      (T : Finset V) ⊆ (K : Finset V) := by
    change Disjoint (T : Finset V) (K : Finset V)ᶜ ↔ (T : Finset V) ⊆ (K : Finset V)
    rw [Finset.disjoint_left]
    simp only [Finset.mem_compl]
    exact ⟨fun h x hx ↦ by_contra fun hnx ↦ h hx hnx, fun h x hx hmem ↦ hmem (h hx)⟩
  exact if_congr hiff rfl rfl

/-- **Kneser Adjacency Matrix Rank**: for `1 ≤ t` and `2 * t ≤ Fintype.card V`, the adjacency
matrix of `SimpleGraph.kneserGraph V t` over `ℚ` has full rank `(|V|.choose t)`. -/
theorem rank_adjMatrix_kneserGraph_rat {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (ht1 : 1 ≤ t) (htv : 2 * t ≤ Fintype.card V) :
    ((SimpleGraph.kneserGraph V t).adjMatrix ℚ).rank = (Fintype.card V).choose t := by
  have hle : t ≤ Fintype.card V := by omega
  have hreidx := reindex_adjMatrix_kneserGraph ℚ V ht1 hle
  rw [← Matrix.rank_reindex (kneserVertexEquiv V t).symm
    ((kneserVertexEquiv V t).symm.trans
      (Set.powersetCard.compl (m := Fintype.card V - t) (n := t) (by omega)))
    ((SimpleGraph.kneserGraph V t).adjMatrix ℚ), hreidx]
  exact rank_subsetIncidenceMatrix_rat (t := t) (k := Fintype.card V - t) (by omega) (by omega)

/-- **Kneser Non-Singularity**: for `1 ≤ t` and `2 * t ≤ Fintype.card V`, the determinant of the
adjacency matrix of `SimpleGraph.kneserGraph V t` over `ℚ` is nonzero. -/
theorem det_adjMatrix_kneserGraph_rat_ne_zero {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (ht1 : 1 ≤ t) (htv : 2 * t ≤ Fintype.card V) :
    ((SimpleGraph.kneserGraph V t).adjMatrix ℚ).det ≠ 0 := by
  let A := (SimpleGraph.kneserGraph V t).adjMatrix ℚ
  have hrank : A.rank = Fintype.card {s : Finset V // s.card = t} := by
    rw [rank_adjMatrix_kneserGraph_rat ht1 htv, SimpleGraph.card_finset_card_eq]
  have hsurj : A.mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hunit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  exact (Matrix.isUnit_iff_isUnit_det A).mp hunit |>.ne_zero

/-- Equivalent unit-determinant formulation of `det_adjMatrix_kneserGraph_rat_ne_zero`. -/
theorem isUnit_det_adjMatrix_kneserGraph_rat {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (ht1 : 1 ≤ t) (htv : 2 * t ≤ Fintype.card V) :
    IsUnit (((SimpleGraph.kneserGraph V t).adjMatrix ℚ).det) :=
  (det_adjMatrix_kneserGraph_rat_ne_zero ht1 htv).isUnit

/-- **Complementary Incidence Matrix Non-Singularity**: for every `t : ℕ` (including `t = 0`)
with `2 * t ≤ Fintype.card V`, the square `t`-versus-`(|V| - t)` subset incidence matrix
`W_{t, |V| - t}` over `ℚ` (which equals `A_{t, v}` after reindexing when `1 ≤ t`) has full rank
and nonzero determinant. -/
theorem det_subsetIncidenceMatrix_compl_rat_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (htv : 2 * t ≤ Fintype.card V) :
    ((subsetIncidenceMatrix ℚ V t (Fintype.card V - t)).reindex (Equiv.refl _)
      (Set.powersetCard.compl (m := Fintype.card V - t) (n := t) (by omega)).symm).det ≠ 0 := by
  let M := (subsetIncidenceMatrix ℚ V t (Fintype.card V - t)).reindex (Equiv.refl _)
    (Set.powersetCard.compl (m := Fintype.card V - t) (n := t) (by omega)).symm
  have hrank : M.rank = Fintype.card (Set.powersetCard V t) := by
    rw [Matrix.rank_reindex, rank_subsetIncidenceMatrix_rat (by omega) (by omega),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Set.powersetCard.card]
  have hsurj : M.mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hunit : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  exact (Matrix.isUnit_iff_isUnit_det M).mp hunit |>.ne_zero

/-- At `t = 0`, `SimpleGraph.kneserGraph V 0` is irreflexive on `{∅}`, so its adjacency matrix is
`0` and has determinant `0` (whereas `W_{0, |V|}` is the `1 × 1` matrix `1`). -/
theorem det_adjMatrix_kneserGraph_zero_eq_zero (V : Type*) [Fintype V] [DecidableEq V] :
    ((SimpleGraph.kneserGraph V 0).adjMatrix ℚ).det = 0 := by
  have hadj : (SimpleGraph.kneserGraph V 0).adjMatrix ℚ = 0 := by
    ext a b
    have hab : a = b :=
      Subtype.ext ((Finset.card_eq_zero.mp a.2).trans (Finset.card_eq_zero.mp b.2).symm)
    simp [SimpleGraph.adjMatrix_apply, hab]
  have hnonempty : Nonempty {s : Finset V // s.card = 0} := ⟨⟨∅, Finset.card_empty⟩⟩
  rw [hadj, Matrix.det_zero]

end GottliebKantor

/-! ### 3. Lucas's Theorem and Mod-`2` Rank Characterization -/

section LucasAndModTwoRank

/-- Base-`p` digit of `n` at index `i`: `n / p ^ i % p`. -/
@[expose] def baseDigit (p n i : ℕ) : ℕ :=
  n / p ^ i % p

/-- Explicit unfolding of `baseDigit`. -/
theorem baseDigit_def (p n i : ℕ) : baseDigit p n i = n / p ^ i % p := rfl

@[simp, grind =]
theorem baseDigit_zero_idx (p n : ℕ) : baseDigit p n 0 = n % p := by
  simp [baseDigit]

@[simp, grind =]
theorem baseDigit_zero_num (p i : ℕ) : baseDigit p 0 i = 0 := by
  simp [baseDigit]

@[simp]
theorem baseDigit_lt {p : ℕ} (hp : 0 < p) (n i : ℕ) : baseDigit p n i < p :=
  Nat.mod_lt _ hp

theorem baseDigit_eq_zero_of_lt {p n i : ℕ} (h : n < p ^ i) : baseDigit p n i = 0 := by
  simp [baseDigit, Nat.div_eq_of_lt h]

theorem baseDigit_eq_zero_of_log_lt {p n i : ℕ} (hp : 1 < p) (_hn : 1 ≤ n)
    (hi : Nat.log p n < i) : baseDigit p n i = 0 :=
  baseDigit_eq_zero_of_lt (Nat.lt_pow_of_log_lt hp hi)

@[simp]
theorem baseDigit_two_eq_zero_or_one (n i : ℕ) :
    baseDigit 2 n i = 0 ∨ baseDigit 2 n i = 1 := by
  have hlt : baseDigit 2 n i < 2 := baseDigit_lt (by omega) n i
  omega

/-- **Lucas's Theorem**: for a prime `p` and `k < p ^ m` (and `t ≤ k`),
`k.choose t ≡ ∏ i ∈ Finset.range m, (baseDigit p k i).choose (baseDigit p t i) [MOD p]`. -/
theorem lucas_choose_modEq {p t k m : ℕ} (hp : p.Prime) (htk : t ≤ k) (hkm : k < p ^ m) :
    k.choose t ≡ ∏ i ∈ Finset.range m, (baseDigit p k i).choose (baseDigit p t i) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [baseDigit] using
    Choose.lucas_theorem_nat (n := k) (k := t) (p := p) hkm (htk.trans_lt hkm)

/-- Bounded-length version of Lucas's theorem using `m = Nat.log p k + 1` when `1 ≤ k`. -/
theorem lucas_choose_modEq_log {p t k : ℕ} (hp : p.Prime) (_hk : 1 ≤ k) (htk : t ≤ k) :
    k.choose t ≡
      ∏ i ∈ Finset.range (Nat.log p k + 1), (baseDigit p k i).choose (baseDigit p t i) [MOD p] :=
  lucas_choose_modEq hp htk (Nat.lt_pow_succ_log_self hp.one_lt k)

private lemma dvd_choose_digits_iff {p k t : ℕ} (hp : p.Prime) (hk : k < p) (_ht : t < p) :
    p ∣ k.choose t ↔ k < t := by
  constructor
  · intro hdvd
    by_contra! htk
    have hnot : ¬ p ∣ k.choose t := by
      have hk_fac_ndvd : ¬ p ∣ k.factorial := by
        have hfac : ∀ n : ℕ, n < p → ¬ p ∣ n.factorial := by
          intro n hn
          induction n with
          | zero => simpa using hp.not_dvd_one
          | succ m ihm =>
            rw [Nat.factorial_succ, hp.dvd_mul]
            rintro (hm | hmf)
            · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) hm) (by omega)
            · exact ihm (by omega) hmf
        exact hfac k hk
      intro hd
      have hmul : k.choose t * (t.factorial * (k - t).factorial) = k.factorial := by
        simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial htk
      have h1 : p ∣ k.choose t * (t.factorial * (k - t).factorial) :=
        dvd_mul_of_dvd_left hd _
      rw [hmul] at h1
      exact hk_fac_ndvd h1
    exact hnot hdvd
  · intro hkt
    rw [Nat.choose_eq_zero_of_lt hkt]
    exact dvd_zero p

/-- **Lucas Divisibility Criterion**: for prime `p` and `t ≤ k`, `p ∣ k.choose t` if and only if
some base-`p` digit of `k` is strictly smaller than the corresponding digit of `t`. -/
theorem dvd_choose_iff_exists_baseDigit_lt {p t k : ℕ} (hp : p.Prime) (_htk : t ≤ k) :
    p ∣ k.choose t ↔ ∃ i : ℕ, baseDigit p k i < baseDigit p t i := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max k t < p ^ m :=
    ⟨Nat.log p (max k t) + 1, Nat.lt_pow_succ_log_self hp.one_lt (max k t)⟩
  have hkm : k < p ^ m := lt_of_le_of_lt (le_max_left _ _) hm
  have htm : t < p ^ m := lt_of_le_of_lt (le_max_right _ _) hm
  have hluc : k.choose t ≡
      ∏ i ∈ Finset.range m, (baseDigit p k i).choose (baseDigit p t i) [MOD p] := by
    simpa only [baseDigit] using Choose.lucas_theorem_nat (n := k) (k := t) (p := p) hkm htm
  rw [← Nat.modEq_zero_iff_dvd]
  have hcongr : (k.choose t ≡ 0 [MOD p]) ↔
      ((∏ i ∈ Finset.range m, (baseDigit p k i).choose (baseDigit p t i)) ≡ 0 [MOD p]) :=
    ⟨fun h ↦ hluc.symm.trans h, fun h ↦ hluc.trans h⟩
  rw [hcongr, Nat.modEq_zero_iff_dvd]
  have hprod_dvd : (p ∣ ∏ i ∈ Finset.range m, (baseDigit p k i).choose (baseDigit p t i)) ↔
      ∃ i ∈ Finset.range m, p ∣ (baseDigit p k i).choose (baseDigit p t i) := by
    induction Finset.range m using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
      exact hp.not_dvd_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      simp only [Finset.mem_insert]
      constructor
      · rintro (h | ⟨i, hi, hid⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨i, Or.inr hi, hid⟩
      · rintro ⟨i, rfl | hi, hid⟩
        · exact Or.inl hid
        · exact Or.inr ⟨i, hi, hid⟩
  rw [hprod_dvd]
  constructor
  · rintro ⟨i, _, hi_dvd⟩
    exact ⟨i, (dvd_choose_digits_iff hp (baseDigit_lt hp.pos k i)
      (baseDigit_lt hp.pos t i)).mp hi_dvd⟩
  · rintro ⟨i, hi_lt⟩
    have him : i < m := by
      by_contra! hmi
      have hpt : baseDigit p t i = 0 :=
        baseDigit_eq_zero_of_lt (htm.trans_le (Nat.pow_le_pow_right hp.pos hmi))
      omega
    exact ⟨i, Finset.mem_range.mpr him,
      (dvd_choose_digits_iff hp (baseDigit_lt hp.pos k i)
        (baseDigit_lt hp.pos t i)).mpr hi_lt⟩

/-- Bounded-digit version of `dvd_choose_iff_exists_baseDigit_lt` for `1 ≤ t ≤ k`. -/
theorem dvd_choose_iff_exists_baseDigit_lt_le_log {p t k : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (htk : t ≤ k) :
    p ∣ k.choose t ↔ ∃ i ≤ Nat.log p t, baseDigit p k i < baseDigit p t i := by
  rw [dvd_choose_iff_exists_baseDigit_lt hp htk]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hle : i ≤ Nat.log p t
    · exact ⟨i, hle, hi⟩
    · have hzero : baseDigit p t i = 0 :=
        baseDigit_eq_zero_of_log_lt hp.one_lt ht (lt_of_not_ge hle)
      omega
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- **Binary Carry Criterion**: for `t ≤ k`, `Odd (k.choose t)` if and only if every `1`-bit of `t`
is also a `1`-bit of `k`. -/
theorem odd_choose_iff_forall_bit_imp {t k : ℕ} (htk : t ≤ k) :
    Odd (k.choose t) ↔ ∀ i : ℕ, baseDigit 2 t i = 1 → baseDigit 2 k i = 1 := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd,
    dvd_choose_iff_exists_baseDigit_lt Nat.prime_two htk]
  push Not
  constructor
  · intro h i hi
    have hle := h i
    have hk2 := baseDigit_two_eq_zero_or_one k i
    omega
  · intro h i
    rcases baseDigit_two_eq_zero_or_one t i with ht0 | ht1
    · omega
    · rw [ht1, h i ht1]

/-- Bounded-bit version of `odd_choose_iff_forall_bit_imp` for `1 ≤ t ≤ k`. -/
theorem odd_choose_iff_forall_bit_imp_le_log {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    Odd (k.choose t) ↔ ∀ i ≤ Nat.log 2 t, baseDigit 2 t i = 1 → baseDigit 2 k i = 1 := by
  rw [odd_choose_iff_forall_bit_imp htk]
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hle : i ≤ Nat.log 2 t
    · exact h i hle hi
    · have hzero : baseDigit 2 t i = 0 :=
        baseDigit_eq_zero_of_log_lt (by omega) ht (lt_of_not_ge hle)
      omega

/-- **Power-of-`2` Binomial Characterization**: for `2 ≤ v`, `v` is a power of `2` if and only if
`v.choose k` is even for every `1 ≤ k ≤ v - 1`. -/
theorem exists_eq_two_pow_iff_forall_even_choose {v : ℕ} (hv : 2 ≤ v) :
    (∃ ℓ : ℕ, v = 2 ^ ℓ) ↔ ∀ k ∈ Finset.Icc 1 (v - 1), Even (v.choose k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨ℓ, rfl⟩ k hk
    rw [Finset.mem_Icc] at hk
    rw [even_iff_two_dvd]
    exact Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)
  · intro h
    have hev : ∀ k ∈ Finset.Icc 1 (v - 1), v.choose k ≡ 0 [MOD 2] := fun k hk ↦
      Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (h k hk))
    exact ⟨multiplicity 2 v, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (by omega) hev⟩

private lemma two_pow_dvd_of_forall_baseDigit_zero {n K : ℕ}
    (h : ∀ j < K, baseDigit 2 n j = 0) : 2 ^ K ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction K with
  | zero => rw [pow_zero, Nat.mod_one]
  | succ m ih =>
    have hm0 : 2 ^ m ∣ n :=
      Nat.dvd_of_mod_eq_zero (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)))
    obtain ⟨q, hq⟩ := hm0
    have hdm := h m (Nat.lt_succ_self m)
    rw [hq, baseDigit, Nat.mul_div_right _ (by positivity)] at hdm
    obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero hdm
    rw [hq, pow_succ]
    have hmul_eq : 2 ^ m * (2 * q') = (2 ^ m * 2) * q' := by ring
    rw [hmul_eq, Nat.mul_mod_right]

private lemma choose_mul_eq_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b.choose a = b * (b - 1).choose (a - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel]
  simpa [Nat.add_comm, mul_comm] using (Nat.add_one_mul_choose_eq b' a').symm

/-- Direct direction helper for the mod-`2` rank characterization: if `h = 2 ^ ℓ` and
`k = 2 * r * h` with `1 ≤ r`, then `Even (k.choose h)` and `Odd ((k - i).choose (h - i))` for all
`1 ≤ i ≤ h`. -/
private lemma even_choose_and_odd_sub_of_eq_two_pow_mul {h k : ℕ}
    (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ) (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h) :
    Even (k.choose h) ∧ ∀ i ∈ Finset.Icc 1 h, Odd ((k - i).choose (h - i)) := by
  obtain ⟨ℓ, rfl⟩ := hh_pow
  obtain ⟨r, hr, rfl⟩ := hk_mul
  have h1 : Even ((2 * r * 2 ^ ℓ).choose (2 ^ ℓ)) := by
    rw [even_iff_two_dvd, dvd_choose_iff_exists_baseDigit_lt Nat.prime_two
      (Nat.le_mul_of_pos_left _ (by positivity))]
    refine ⟨ℓ, ?_⟩
    have hdiv : (2 * r * 2 ^ ℓ) / 2 ^ ℓ = 2 * r := Nat.mul_div_cancel _ (by positivity)
    have hpow_div : 2 ^ ℓ / 2 ^ ℓ = 1 := Nat.div_self (by positivity)
    simp [baseDigit, hdiv, hpow_div]
  refine ⟨h1, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  have hk_ge : 2 ^ ℓ ≤ 2 * r * 2 ^ ℓ := Nat.le_mul_of_pos_left _ (by omega)
  have hsub_le : 2 ^ ℓ - i ≤ 2 * r * 2 ^ ℓ - i := by omega
  rw [odd_choose_iff_forall_bit_imp hsub_le]
  intro j hj
  have h_lt_ell : j < ℓ := by
    by_contra! hle
    have hlt_pow : 2 ^ ℓ - i < 2 ^ j :=
      lt_of_lt_of_le (by have := Nat.one_le_pow ℓ 2 (by omega); omega)
        (Nat.pow_le_pow_right (by omega) hle)
    rw [baseDigit_eq_zero_of_lt hlt_pow] at hj
    omega
  have hmul_div : 2 * r * 2 ^ ℓ - i = (2 * r - 1) * 2 ^ ℓ + (2 ^ ℓ - i) := by
    have hr1 : 1 ≤ 2 * r := by omega
    have h2r : 2 * r * 2 ^ ℓ = (2 * r - 1) * 2 ^ ℓ + 2 ^ ℓ := by
      have hsub1 : 2 * r = (2 * r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
      calc
        2 * r * 2 ^ ℓ = ((2 * r - 1) + 1) * 2 ^ ℓ := by rw [← hsub1]
        _ = (2 * r - 1) * 2 ^ ℓ + 2 ^ ℓ := by ring
    omega
  have hdiv_step : (2 * r * 2 ^ ℓ - i) / 2 ^ j =
      (2 * r - 1) * 2 ^ (ℓ - j) + (2 ^ ℓ - i) / 2 ^ j := by
    have hpow_split' : 2 ^ ℓ = 2 ^ j * 2 ^ (ℓ - j) := by
      rw [← pow_add, Nat.add_sub_cancel' h_lt_ell.le]
    rw [hmul_div, hpow_split', ← mul_assoc, mul_comm ((2 * r - 1)) (2 ^ j), mul_assoc,
      add_comm, Nat.add_mul_div_left _ _ (by positivity), add_comm]
  have hpow_even : 2 ∣ 2 ^ (ℓ - j) := dvd_pow_self 2 (by omega)
  rw [baseDigit, hdiv_step]
  obtain ⟨m, hm⟩ := hpow_even
  rw [hm, mul_comm 2 m, ← mul_assoc, mul_comm ((2 * r - 1) * m) 2, Nat.mul_add_mod]
  simpa [baseDigit] using hj

/-- Helper: if `1 ≤ h`, `Even (k.choose h)`, and `Odd ((k - i).choose (h - i))` for all
`1 ≤ i ≤ h`, then `h` is a power of `2` and `k = 2 * r * h` with `1 ≤ r`. -/
private lemma eq_two_pow_and_eq_two_mul_of_even_choose_odd_sub {h k : ℕ}
    (hh : 1 ≤ h) (_hk : 1 ≤ k) (hkh : h ≤ k) (heven : Even (k.choose h))
    (hodd : ∀ i ∈ Finset.Icc 1 h, Odd ((k - i).choose (h - i))) :
    (∃ ℓ : ℕ, h = 2 ^ ℓ) ∧ ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h := by
  by_cases hh1 : h = 1
  · subst hh1
    refine ⟨⟨0, rfl⟩, ⟨k / 2, ?_, ?_⟩⟩
    · have hev : Even k := by simpa using heven
      obtain ⟨r, hr⟩ := hev
      omega
    · have hev : Even k := by simpa using heven
      obtain ⟨r, hr⟩ := hev
      omega
  · have hh2 : 2 ≤ h := by omega
    have hodd1 : Odd ((k - 1).choose (h - 1)) := hodd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hh⟩)
    have hodd2 : Odd ((k - 2).choose (h - 2)) := hodd 2 (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
    have hmul1 : h * k.choose h = k * (k - 1).choose (h - 1) :=
      choose_mul_eq_succ hh (hh.trans hkh)
    have hk_even : Even k := by
      have hdvd : 2 ∣ k * (k - 1).choose (h - 1) := by
        rw [← hmul1]
        exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp heven) h
      rcases Nat.prime_two.dvd_mul.mp hdvd with hk2 | hodd_dvd
      · exact even_iff_two_dvd.mpr hk2
      · exact False.elim ((Nat.not_even_iff_odd.mpr hodd1) (even_iff_two_dvd.mpr hodd_dvd))
    have hmul2 : (h - 1) * (k - 1).choose (h - 1) = (k - 1) * (k - 2).choose (h - 2) :=
      choose_mul_eq_succ (by omega) (by omega)
    have hh_even : Even h := by
      have hk1_odd : Odd (k - 1) := by
        obtain ⟨m, hm⟩ := hk_even
        refine ⟨m - 1, ?_⟩
        omega
      have hrhs_odd : Odd ((k - 1) * (k - 2).choose (h - 2)) := hk1_odd.mul hodd2
      rw [← hmul2] at hrhs_odd
      have hh1_odd : Odd (h - 1) := (Nat.odd_mul.mp hrhs_odd).1
      obtain ⟨m, hm⟩ := hh1_odd
      exact ⟨m + 1, by omega⟩
    let L := Nat.log 2 h
    have h_top_h : baseDigit 2 h L = 1 := by
      have hpow1 : 2 ^ L ≤ h := Nat.pow_log_le_self 2 (by omega)
      have hpow2 : h < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) h
      rw [baseDigit, pow_succ] at *
      have hdiv_ge : 1 ≤ h / 2 ^ L := Nat.div_pos hpow1 (by positivity)
      have hdiv_lt : h / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    have hbit_sub_pow : ∀ (n j : ℕ), 2 ^ j ≤ n →
        baseDigit 2 (n - 2 ^ j) j = 1 - baseDigit 2 n j := by
      intro n j hle
      have hdiv : (n - 2 ^ j) / 2 ^ j = n / 2 ^ j - 1 := by
        have h1 : n = (n - 2 ^ j) + 1 * 2 ^ j := by omega
        have h2 : n / 2 ^ j = (n - 2 ^ j) / 2 ^ j + 1 := by
          conv_lhs => rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
        exact Nat.eq_sub_of_add_eq h2.symm
      rw [baseDigit, baseDigit, hdiv]
      have hmod : n / 2 ^ j % 2 = 0 ∨ n / 2 ^ j % 2 = 1 := by omega
      have hpos : 1 ≤ n / 2 ^ j := Nat.div_pos hle (by positivity)
      omega
    -- Step A: For all j < L, baseDigit 2 h j = baseDigit 2 k j.
    have h_low_eq : ∀ j < L, baseDigit 2 h j = baseDigit 2 k j := by
      intro j hjL
      by_contra hne
      have h2j_le_h : 2 ^ j ≤ h := (Nat.pow_le_pow_right (by omega) hjL.le).trans
        (Nat.pow_log_le_self 2 (by omega))
      have h2j_le_k : 2 ^ j ≤ k := h2j_le_h.trans hkh
      have hodd_j : Odd ((k - 2 ^ j).choose (h - 2 ^ j)) :=
        hodd (2 ^ j) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), h2j_le_h⟩)
      have hbit_imp :=
        (odd_choose_iff_forall_bit_imp (by omega : h - 2 ^ j ≤ k - 2 ^ j)).mp hodd_j
      rcases baseDigit_two_eq_zero_or_one h j with hhj0 | hhj1
      · have hkj1 : baseDigit 2 k j = 1 := by
          rcases baseDigit_two_eq_zero_or_one k j with h0 | h1 <;> omega
        have hh_sub : baseDigit 2 (h - 2 ^ j) j = 1 := by rw [hbit_sub_pow h j h2j_le_h, hhj0]
        have hk_sub : baseDigit 2 (k - 2 ^ j) j = 0 := by rw [hbit_sub_pow k j h2j_le_k, hkj1]
        have := hbit_imp j hh_sub
        omega
      · have hkj0 : baseDigit 2 k j = 0 := by
          rcases baseDigit_two_eq_zero_or_one k j with h0 | h1 <;> omega
        have h2L_le_h : 2 ^ L ≤ h := Nat.pow_log_le_self 2 (by omega)
        have hodd_L : Odd ((k - 2 ^ L).choose (h - 2 ^ L)) :=
          hodd (2 ^ L) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), h2L_le_h⟩)
        have hbit_L := (odd_choose_iff_forall_bit_imp
          (by omega : h - 2 ^ L ≤ k - 2 ^ L)).mp hodd_L
        have hj_unchanged : ∀ (n : ℕ), 2 ^ L ≤ n → baseDigit 2 (n - 2 ^ L) j = baseDigit 2 n j := by
          intro n hLn
          have hpow : 2 ^ L = 2 ^ (j + 1) * 2 ^ (L - (j + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' hjL]
          obtain ⟨c, hc⟩ := show 2 ^ (j + 1) ∣ 2 ^ L from ⟨2 ^ (L - (j + 1)), hpow⟩
          have hlt : (n - 2 ^ L) % 2 ^ (j + 1) = n % 2 ^ (j + 1) := by
            have h1 : n = (n - 2 ^ L) + c * 2 ^ (j + 1) := by
              rw [mul_comm c (2 ^ (j + 1)), ← hc]
              exact (Nat.sub_add_cancel hLn).symm
            conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
          have hdiv : ∀ m : ℕ, baseDigit 2 m j = (m % 2 ^ (j + 1)) / 2 ^ j := by
            intro m
            rw [baseDigit, pow_succ, Nat.mod_mul_right_div_self]
          rw [hdiv, hdiv, hlt]
        have hbit_L_j := hbit_L j (by rw [hj_unchanged h h2L_le_h]; exact hhj1)
        rw [hj_unchanged k (h2L_le_h.trans hkh)] at hbit_L_j
        omega
    -- Step B: Deduce baseDigit 2 k L = 0 from Even (k.choose h).
    have h_top_k : baseDigit 2 k L = 0 := by
      have hex :=
        (dvd_choose_iff_exists_baseDigit_lt Nat.prime_two hkh).mp (even_iff_two_dvd.mp heven)
      obtain ⟨i, hi⟩ := hex
      by_cases hiL : i < L
      · rw [h_low_eq i hiL] at hi
        omega
      · by_cases hi_eq : i = L
        · subst hi_eq
          rcases baseDigit_two_eq_zero_or_one k L with h0 | h1 <;> omega
        · have hgt : L < i := by omega
          have hhz : baseDigit 2 h i = 0 :=
            baseDigit_eq_zero_of_log_lt (by omega) hh hgt
          omega
    -- Step C: Show baseDigit 2 h j = 0 for all j < L (so h = 2 ^ L).
    have h_low_zero : ∀ j < L, baseDigit 2 h j = 0 := by
      intro j hjL
      by_contra hne
      have hhj1 : baseDigit 2 h j = 1 := by
        rcases baseDigit_two_eq_zero_or_one h j with h0 | h1 <;> omega
      have hkj1 : baseDigit 2 k j = 1 := by rw [← h_low_eq j hjL, hhj1]
      have h2j_le_h : 2 ^ j ≤ h := (Nat.pow_le_pow_right (by omega) hjL.le).trans
        (Nat.pow_log_le_self 2 (by omega))
      have hodd_j : Odd ((k - 2 ^ j).choose (h - 2 ^ j)) :=
        hodd (2 ^ j) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), h2j_le_h⟩)
      have hbit_imp :=
        (odd_choose_iff_forall_bit_imp (by omega : h - 2 ^ j ≤ k - 2 ^ j)).mp hodd_j
      have hno_borrow : ∀ (n : ℕ), baseDigit 2 n j = 1 → 2 ^ L ≤ n →
          baseDigit 2 (n - 2 ^ j) L = baseDigit 2 n L := by
        intro n hnj1 hLn
        have hrem_ge : 2 ^ j ≤ n % 2 ^ L := by
          have hpow : 2 ^ L = 2 ^ (j + 1) * 2 ^ (L - (j + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' hjL]
          have hmod_mod : (n % 2 ^ L) % 2 ^ (j + 1) = n % 2 ^ (j + 1) := by
            rw [hpow, Nat.mod_mul_right_mod]
          have hdiv_mod : (n % 2 ^ (j + 1)) / 2 ^ j = 1 := by
            rw [baseDigit] at hnj1
            rw [pow_succ, Nat.mod_mul_right_div_self]
            exact hnj1
          have hrem1 : 2 ^ j ≤ n % 2 ^ (j + 1) := by
            by_contra! hlt
            rw [Nat.div_eq_of_lt hlt] at hdiv_mod
            omega
          calc
            2 ^ j ≤ n % 2 ^ (j + 1) := hrem1
            _ = (n % 2 ^ L) % 2 ^ (j + 1) := hmod_mod.symm
            _ ≤ n % 2 ^ L := Nat.mod_le _ _
        have hdiv_eq : (n - 2 ^ j) / 2 ^ L = n / 2 ^ L := by
          have hsplit : n = 2 ^ L * (n / 2 ^ L) + n % 2 ^ L := (Nat.div_add_mod n (2 ^ L)).symm
          have hsub_split : n - 2 ^ j = (n % 2 ^ L - 2 ^ j) + (n / 2 ^ L) * 2 ^ L := by
            rw [mul_comm (n / 2 ^ L)]
            omega
          have hmod_lt : n % 2 ^ L - 2 ^ j < 2 ^ L :=
            lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt n (by positivity))
          rw [hsub_split, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hmod_lt,
            zero_add]
        rw [baseDigit, baseDigit, hdiv_eq]
      have h_sub_hL : baseDigit 2 (h - 2 ^ j) L = 1 := by
        rw [hno_borrow h hhj1 (Nat.pow_log_le_self 2 (by omega)), h_top_h]
      have h_sub_kL : baseDigit 2 (k - 2 ^ j) L = 0 := by
        rw [hno_borrow k hkj1 ((Nat.pow_log_le_self 2 (by omega)).trans hkh), h_top_k]
      have := hbit_imp L h_sub_hL
      omega
    -- Step D: Conclude h = 2 ^ L and 2 ^ (L + 1) ∣ k!
    have hh_eq : h = 2 ^ L := by
      obtain ⟨q, hq⟩ := two_pow_dvd_of_forall_baseDigit_zero h_low_zero
      have hq1 : q = 1 := by
        have h1 : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq; omega
          · omega
        have h2 : q < 2 := by
          have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) h
          change h < 2 ^ (L + 1) at hlt
          rw [hq, pow_succ] at hlt
          nlinarith
        omega
      rw [hq, hq1, mul_one]
    have hk_dvd : 2 ^ (L + 1) ∣ k := by
      refine two_pow_dvd_of_forall_baseDigit_zero fun j hj ↦ ?_
      by_cases hjL : j < L
      · rw [← h_low_eq j hjL, h_low_zero j hjL]
      · obtain rfl : j = L := by omega
        exact h_top_k
    obtain ⟨r, hr⟩ := hk_dvd
    refine ⟨⟨L, hh_eq⟩, ⟨r, ?_, ?_⟩⟩
    · rcases r with _ | r
      · simp at hr; omega
      · omega
    · rw [hh_eq, hr, pow_succ']
      ring

private lemma le_choose_of_pos_lt {n a : ℕ} (ha : 1 ≤ a) (han : a + 1 ≤ n) : n ≤ n.choose a := by
  induction n generalizing a with
  | zero => omega
  | succ n' ihn =>
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp
    · by_cases ha_top : a + 1 = n' + 1
      · obtain rfl : a = n' := by omega
        rw [Nat.choose_succ_self_right]
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ a)
        rw [show a' + 2 = (a' + 1) + 1 by ring, Nat.choose_succ_succ]
        have hih := ihn (by omega) (by omega)
        have hpos : 1 ≤ n'.choose (a' + 1) := Nat.choose_pos (by omega)
        have hsucc : n'.choose (a' + 1).succ = n'.choose (a' + 2) := rfl
        rw [← hsucc]
        have h2 : n' ≤ n'.choose (a' + 2) := ihn (by omega) (by omega)
        omega

private lemma two_le_ballotDiff_of_ge {v i : ℕ} (hi : 1 ≤ i) (hv : 2 * i + 1 ≤ v) :
    2 ≤ ballotDiff v i := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have : 3 ≤ v := by omega
    rw [ballotDiff_succ, Nat.choose_one_right, Nat.choose_zero_right]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
    have hmul : (v.choose (j + 2)) * (j + 2) = v.choose (j + 1) * (v - (j + 1)) := by
      have h := Nat.choose_succ_right_eq v (j + 1)
      simpa [Nat.add_assoc, mul_comm] using h
    have h1 : v ≤ v.choose (j + 1) := le_choose_of_pos_lt (by omega) (by omega)
    have hle : j + 4 ≤ v - (j + 1) := by omega
    have h2 : v.choose (j + 1) * (j + 4) ≤ v.choose (j + 1) * (v - (j + 1)) :=
      Nat.mul_le_mul_left _ hle
    rw [← hmul] at h2
    have h_mul_add : v.choose (j + 1) * (j + 4) =
        v.choose (j + 1) * (j + 2) + 2 * v.choose (j + 1) := by ring
    have h_ge : 2 * (j + 2) ≤ 2 * v.choose (j + 1) := by omega
    have h_sum_le : v.choose (j + 1) * (j + 2) + 2 * (j + 2) ≤ v.choose (j + 2) * (j + 2) := by
      omega
    have hle_ch : v.choose (j + 1) ≤ v.choose (j + 2) := by nlinarith
    have h5 : 2 * (j + 2) ≤ v.choose (j + 2) * (j + 2) - v.choose (j + 1) * (j + 2) := by omega
    have hmul_sub : (v.choose (j + 2) - v.choose (j + 1)) * (j + 2) =
        v.choose (j + 2) * (j + 2) - v.choose (j + 1) * (j + 2) := Nat.sub_mul _ _ _
    rw [← hmul_sub] at h5
    exact Nat.le_of_mul_le_mul_right h5 (by omega)

/-- **Binary Rank Characterization**: for `1 ≤ h`, `1 ≤ k`, and `k + h ≤ |V|`, the mod-`2` rank
of `W_{h, k}` equals `(|V|.choose h) - 1` if and only if `h` is a power of `2` and `k = 2 * r * h`
for some `r ≥ 1`. -/
theorem rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff
    {V : Type*} [Fintype V] [DecidableEq V] {h k : ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hv : k + h ≤ Fintype.card V) :
    (subsetIncidenceMatrix (ZMod 2) V h k).rank = (Fintype.card V).choose h - 1 ↔
      (∃ ℓ : ℕ, h = 2 ^ ℓ) ∧ ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h := by
  let v := Fintype.card V
  have h2_le_choose : ∀ {a n : ℕ}, 1 ≤ a → a + 1 ≤ n → 2 ≤ n.choose a := by
    intro a n ha han
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    have h1 : n - m ≥ 2 := by omega
    have hc : 1 ≤ (n - 1).choose m := Nat.choose_pos (by omega)
    have hrec : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      cases n with
      | zero => omega
      | succ n' => exact Nat.choose_succ_succ n' m
    have hc2 : 1 ≤ (n - 1).choose (m + 1) := Nat.choose_pos (by omega)
    omega
  by_cases hkh : k < h
  · rw [subsetIncidenceMatrix_eq_zero_of_lt (ZMod 2) V hkh, Matrix.rank_zero]
    have hch_ge : 2 ≤ v.choose h := h2_le_choose hh (by omega)
    constructor
    · intro hEq
      change 0 = v.choose h - 1 at hEq
      omega
    · rintro ⟨_, ⟨r, hr, rfl⟩⟩
      nlinarith
  · push Not at hkh
    have ht : h ≤ min k (v - k) := le_min hkh (by omega)
    rw [rank_subsetIncidenceMatrix_zmod 2 (by omega : k ≤ v) ht]
    have h2hv : 2 * h ≤ v := by omega
    change (∑ i ∈ (Finset.range (h + 1)).filter (fun i ↦ ¬ 2 ∣ (k - i).choose (h - i)),
      ballotDiff v i) = v.choose h - 1 ↔ _
    have hsum_all : ∑ i ∈ Finset.range (h + 1), ballotDiff v i = v.choose h := sum_ballotDiff h2hv
    by_cases hv2 : v = 2
    · obtain rfl : h = 1 := by omega
      obtain rfl : k = 1 := by omega
      have hsum_eq : (∑ i ∈ (Finset.range 2).filter (fun i ↦ ¬ 2 ∣ (1 - i).choose (1 - i)),
          ballotDiff v i) = 2 := by
        rw [hv2]
        decide
      have hchoose_eq : v.choose 1 - 1 = 1 := by rw [hv2]; decide
      rw [hsum_eq, hchoose_eq]
      constructor
      · intro h12; omega
      · rintro ⟨_, ⟨r, hr, hEq⟩⟩; omega
    · have hv3 : 3 ≤ v := by omega
      have h2h1 : ∀ i ∈ Finset.Icc 1 h, 2 ≤ ballotDiff v i := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        by_cases hvi : 2 * i + 1 ≤ v
        · exact two_le_ballotDiff_of_ge hi.1 hvi
        · have h2i_eq : 2 * i = v := by omega
          have hi2 : 2 ≤ i := by omega
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi2
          rw [← h2i_eq]
          have hmul : ((2 * (j + 2)).choose (j + 2)) * (j + 2) =
              (2 * (j + 2)).choose (j + 1) * (j + 3) := by
            have h := Nat.choose_succ_right_eq (2 * (j + 2)) (j + 1)
            have hsub : 2 * (j + 2) - (j + 1) = j + 3 := by omega
            rw [hsub] at h
            simpa [Nat.add_assoc, mul_comm] using h
          have h1 : 2 * (j + 2) ≤ (2 * (j + 2)).choose (j + 1) :=
            le_choose_of_pos_lt (by omega) (by omega)
          have h5 : 2 * (j + 2) ≤ (2 * (j + 2)).choose (j + 2) * (j + 2) -
              (2 * (j + 2)).choose (j + 1) * (j + 2) := by
            have h_add : (2 * (j + 2)).choose (j + 1) * (j + 3) =
                (2 * (j + 2)).choose (j + 1) * (j + 2) + (2 * (j + 2)).choose (j + 1) := by ring
            omega
          have hle_ch : (2 * (j + 2)).choose (j + 1) ≤ (2 * (j + 2)).choose (j + 2) := by
            nlinarith
          have hmul_sub : ((2 * (j + 2)).choose (j + 2) - (2 * (j + 2)).choose (j + 1)) * (j + 2) =
              (2 * (j + 2)).choose (j + 2) * (j + 2) -
                (2 * (j + 2)).choose (j + 1) * (j + 2) := Nat.sub_mul _ _ _
          change 2 ≤ (2 * (j + 2)).choose (j + 2) - (2 * (j + 2)).choose (j + 1)
          rw [← hmul_sub] at h5
          exact Nat.le_of_mul_le_mul_right h5 (by omega)
      have hiff_sum : (∑ i ∈ (Finset.range (h + 1)).filter
            (fun i ↦ ¬ 2 ∣ (k - i).choose (h - i)), ballotDiff v i) = v.choose h - 1 ↔
          Even (k.choose h) ∧ ∀ i ∈ Finset.Icc 1 h, Odd ((k - i).choose (h - i)) := by
        let S := (Finset.range (h + 1)).filter (fun i ↦ ¬ 2 ∣ (k - i).choose (h - i))
        let T := (Finset.range (h + 1)).filter (fun i ↦ 2 ∣ (k - i).choose (h - i))
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro i hiS hiT
          exact (Finset.mem_filter.mp hiS).2 (Finset.mem_filter.mp hiT).2
        have hunion : S ∪ T = Finset.range (h + 1) := by
          ext i
          simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          tauto
        have hpart : (∑ i ∈ S, ballotDiff v i) + (∑ i ∈ T, ballotDiff v i) = v.choose h := by
          rw [← Finset.sum_union hdisj, hunion, hsum_all]
        have hpos_ch : 1 ≤ v.choose h := Nat.choose_pos (by omega)
        have hT_eq : (∑ i ∈ S, ballotDiff v i) = v.choose h - 1 ↔
            ∑ i ∈ T, ballotDiff v i = 1 := by omega
        rw [hT_eq]
        constructor
        · intro hT1
          have h0_mem : 0 ∈ T := by
            by_contra h0_notMem
            have hT_ge2 : ∀ i ∈ T, 2 ≤ ballotDiff v i := by
              intro i hiT
              have hi_rg : i ∈ Finset.range (h + 1) := (Finset.mem_filter.mp hiT).1
              have hi_ne0 : i ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hiT)
              exact h2h1 i (Finset.mem_Icc.mpr
                ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rg)⟩)
            by_cases hTe : T = ∅
            · rw [hTe, Finset.sum_empty] at hT1; omega
            · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
              have hle : ballotDiff v i₀ ≤ ∑ i ∈ T, ballotDiff v i :=
                Finset.single_le_sum (f := ballotDiff v) (fun _ _ ↦ Nat.zero_le _) hi₀
              have h2 := hT_ge2 i₀ hi₀
              omega
          have hT_sing : T = {0} := by
            ext i
            rw [Finset.mem_singleton]
            refine ⟨fun hiT ↦ ?_, fun hi0 ↦ hi0 ▸ h0_mem⟩
            by_contra hi_ne0
            have hi_rg : i ∈ Finset.range (h + 1) := (Finset.mem_filter.mp hiT).1
            have hge2 := h2h1 i (Finset.mem_Icc.mpr
              ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rg)⟩)
            have hsum_ge3 : ballotDiff v 0 + ballotDiff v i ≤ ∑ x ∈ T, ballotDiff v x := by
              rw [← Finset.add_sum_erase _ _ h0_mem]
              have hi_er : i ∈ T.erase 0 := Finset.mem_erase.mpr ⟨hi_ne0, hiT⟩
              have hle : ballotDiff v i ≤ ∑ x ∈ T.erase 0, ballotDiff v x :=
                Finset.single_le_sum (f := ballotDiff v) (fun _ _ ↦ Nat.zero_le _) hi_er
              omega
            have hd0 : ballotDiff v 0 = 1 := ballotDiff_zero v
            omega
          refine ⟨?_, fun i hi ↦ ?_⟩
          · have h2d : 2 ∣ (k - 0).choose (h - 0) := (Finset.mem_filter.mp h0_mem).2
            simpa [even_iff_two_dvd] using h2d
          · rw [Finset.mem_Icc] at hi
            have hi_notMem : i ∉ T := by rw [hT_sing, Finset.mem_singleton]; omega
            have hndvd : ¬ 2 ∣ (k - i).choose (h - i) := by
              intro hdvd
              exact hi_notMem (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2), hdvd⟩)
            rwa [← even_iff_two_dvd, Nat.not_even_iff_odd] at hndvd
        · rintro ⟨heven, hodd⟩
          have hT_sing : T = {0} := by
            ext i
            rw [Finset.mem_singleton]
            constructor
            · intro hiT
              by_contra hi_ne0
              have hi_rg := (Finset.mem_filter.mp hiT).1
              have hodd_i := hodd i (Finset.mem_Icc.mpr
                ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rg)⟩)
              exact (Nat.not_even_iff_odd.mpr hodd_i)
                (even_iff_two_dvd.mpr (Finset.mem_filter.mp hiT).2)
            · intro hi0
              subst hi0
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.succ_pos h), even_iff_two_dvd.mp (by simpa using heven)⟩
          rw [hT_sing, Finset.sum_singleton, ballotDiff_zero]
      rw [hiff_sum]
      exact ⟨fun ⟨heven, hodd⟩ ↦
          eq_two_pow_and_eq_two_mul_of_even_choose_odd_sub hh hk hkh heven hodd,
        fun ⟨hh_pow, hk_mul⟩ ↦ even_choose_and_odd_sub_of_eq_two_pow_mul hh_pow hk_mul⟩

/-- For `h` a power of `2` and `k = 2 * r * h` (`1 ≤ r`), the all-ones vector lies in the left
kernel of `W_{h, k}` over `ZMod 2`. -/
theorem vecMul_subsetIncidenceMatrix_zmod_two_ones
    {V : Type*} [Fintype V] [DecidableEq V] {h k : ℕ}
    (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ) (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h) :
    (fun _ : Set.powersetCard V h ↦ (1 : ZMod 2)) ᵥ* subsetIncidenceMatrix (ZMod 2) V h k = 0 := by
  ext K
  simp only [Matrix.vecMul, dotProduct, subsetIncidenceMatrix_apply, one_mul, Pi.zero_apply]
  have hsum : (∑ T : Set.powersetCard V h,
      if (T : Finset V) ⊆ (K : Finset V) then (1 : ZMod 2) else 0) =
      (((K : Finset V).powersetCard h).card : ZMod 2) := by
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun T _ ↦ (T : Finset V)) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact Finset.mem_powersetCard.mpr ⟨hT, Set.powersetCard.card_eq T⟩
    · intro T₁ _ T₂ _ hEq
      exact Subtype.ext hEq
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      exact ⟨⟨T, hT.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.1⟩, rfl⟩
  rw [hsum, Finset.card_powersetCard, Set.powersetCard.card_eq K, ZMod.natCast_eq_zero_iff,
    ← even_iff_two_dvd]
  exact (even_choose_and_odd_sub_of_eq_two_pow_mul hh_pow hk_mul).1

/-- For `1 ≤ h`, `h = 2 ^ ℓ`, `k = 2 * r * h` (`1 ≤ r`), and `k + h ≤ |V|`, the left kernel of
`W_{h, k}` over `ZMod 2` has dimension `1`. -/
theorem finrank_ker_vecMul_subsetIncidenceMatrix_zmod_two
    {V : Type*} [Fintype V] [DecidableEq V] {h k : ℕ}
    (hh : 1 ≤ h) (hh_pow : ∃ ℓ : ℕ, h = 2 ^ ℓ) (hk_mul : ∃ r : ℕ, 1 ≤ r ∧ k = 2 * r * h)
    (hv : k + h ≤ Fintype.card V) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (subsetIncidenceMatrix (ZMod 2) V h k).vecMulLinear) = 1 := by
  have hk1 : 1 ≤ k := by
    obtain ⟨r, hr, rfl⟩ := hk_mul
    nlinarith
  have hrank :=
    (rank_subsetIncidenceMatrix_zmod_two_eq_choose_sub_one_iff hh hk1 hv).mpr ⟨hh_pow, hk_mul⟩
  have hpos : 1 ≤ (Fintype.card V).choose h := Nat.choose_pos (by omega)
  rw [finrank_ker_vecMulLinear (subsetIncidenceMatrix (ZMod 2) V h k),
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, hrank]
  omega

end LucasAndModTwoRank

end Papers.arxiv_1501_05181
