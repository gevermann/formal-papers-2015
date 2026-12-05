module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Li, Xiang-Gen Xia, Wenjie Wang,
   Wei Wang, "A Robust Generalized Chinese Remainder Theorem for Two Integers", arXiv:1510.03277
   (v1), https://arxiv.org/abs/1510.03277v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Generalized Chinese Remainder Theorem for Two Integers: Core Definitions

Core definitions for the robust generalized Chinese remainder theorem for two integers
from `arXiv:1510.03277v1` (Li, Xia, Wang, Wang, 2015).

## Main declarations

- `Papers.arxiv_1510_03277.residueSet`: unordered residue set $R_k(\mathcal{A})$ modulo $n_k$.
- `Papers.arxiv_1510_03277.dynamicRange`: largest dynamic range $D_L(\mathcal{N})$.
- `Papers.arxiv_1510_03277.coprimeDynamicRange`: closed-form formula $d$ for pairwise
  coprime moduli.
- `Papers.arxiv_1510_03277.realMod`: remainder $\langle x \rangle_C \in [0, C)$ modulo $C > 0$.
- `Papers.arxiv_1510_03277.circDist`: circular distance $d_C(x, y)$ using Mathlib's `round`.
- `Papers.arxiv_1510_03277.sortedCommonRem`, `Papers.arxiv_1510_03277.gapD`,
  `Papers.arxiv_1510_03277.cluster1`, `Papers.arxiv_1510_03277.cluster2`,
  `Papers.arxiv_1510_03277.omegaBar`, `Papers.arxiv_1510_03277.estQuotient`,
  `Papers.arxiv_1510_03277.reconstructCoprimePair`,
  `Papers.arxiv_1510_03277.robustEstimate`: the 7-step robust generalized CRT algorithm.

## Source correspondence

- `GCRT_one_cloumn.tex`, Sections 2–4, Definitions 1 and 2 (Equation `(27)`),
  Equations `(4)`–`(43)`.

## Formalization notes

- Step 5–7 (`eqs. (33)–(36), (39)–(43)`): `estQuotient` requires reduction modulo $m_k$ when
  matching reconstructed quotients $\hat Q_l$ in $\mathcal{K}$; the literal unreduced comparison
  is separately disproved in `RobustErrata.lean`.
-/

namespace Papers.arxiv_1510_03277

@[expose] public section

/-- Residue set $R(n, \mathcal{A}) = \{a \bmod n \mid a \in \mathcal{A}\}$ modulo $n$. -/
def residueSet (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (· % n)

lemma residueSet_def (n : ℕ) (A : Finset ℕ) :
    residueSet n A = A.image (· % n) := rfl

@[simp]
lemma mem_residueSet {n : ℕ} {A : Finset ℕ} {r : ℕ} :
    r ∈ residueSet n A ↔ ∃ a ∈ A, a % n = r := by
  simp [residueSet_def]

/-- Residue set of a pair of integers $R(n, \{a, b\}) = \{a \bmod n, b \bmod n\}$. -/
def residuePair (n a b : ℕ) : Finset ℕ :=
  residueSet n {a, b}

lemma residuePair_def (n a b : ℕ) :
    residuePair n a b = residueSet n {a, b} := rfl

@[simp]
lemma mem_residuePair {n a b r : ℕ} :
    r ∈ residuePair n a b ↔ r = a % n ∨ r = b % n := by
  simp [residuePair_def, eq_comm]

/-- Predicate expressing that $D$ is an ambiguity bound for $L$-element subsets of
`Finset.range (D + 1)` with respect to the modulus tuple `n : Fin K → ℕ`. -/
def HasCollisionBelow (K L : ℕ) (n : Fin K → ℕ) (D : ℕ) : Prop :=
  0 < D ∧ ∃ A B : Finset ℕ, A ≠ B ∧ A.card = L ∧ B.card = L ∧
    A ⊆ Finset.range (D + 1) ∧ B ⊆ Finset.range (D + 1) ∧
    ∀ k : Fin K, residueSet (n k) A = residueSet (n k) B

lemma hasCollisionBelow_def (K L : ℕ) (n : Fin K → ℕ) (D : ℕ) :
    HasCollisionBelow K L n D ↔
      0 < D ∧ ∃ A B : Finset ℕ, A ≠ B ∧ A.card = L ∧ B.card = L ∧
        A ⊆ Finset.range (D + 1) ∧ B ⊆ Finset.range (D + 1) ∧
        ∀ k : Fin K, residueSet (n k) A = residueSet (n k) B := Iff.rfl

/-- The dynamic range $D_L(\mathcal{N})$: minimal positive integer $D$ for which there exist
two distinct $L$-sets $\mathcal{A}, \mathcal{B} \subseteq \{0, \ldots, D\}$ sharing all residue
sets modulo $n_1, \ldots, n_K$. Returns `0` if no such $D$ exists. -/
noncomputable def dynamicRange (K L : ℕ) (n : Fin K → ℕ) : ℕ :=
  let := Classical.propDecidable
  if h : ∃ D, HasCollisionBelow K L n D then Nat.find h else 0

lemma dynamicRange_def (K L : ℕ) (n : Fin K → ℕ) :
    dynamicRange K L n =
      let := Classical.propDecidable
      if h : ∃ D, HasCollisionBelow K L n D then Nat.find h else 0 := rfl

lemma dynamicRange_spec {K L : ℕ} {n : Fin K → ℕ} (h : ∃ D, HasCollisionBelow K L n D) :
    HasCollisionBelow K L n (dynamicRange K L n) := by
  classical
  rw [dynamicRange_def]
  dsimp only
  split_ifs
  exact Nat.find_spec h

lemma dynamicRange_le {K L D : ℕ} {n : Fin K → ℕ} (hD : HasCollisionBelow K L n D) :
    dynamicRange K L n ≤ D := by
  classical
  have hex : ∃ D', HasCollisionBelow K L n D' := ⟨D, hD⟩
  rw [dynamicRange_def]
  dsimp only
  split_ifs
  exact Nat.find_le hD

/-- Minimal sum $\prod_{i \in I} m_i + \prod_{i \notin I} m_i$ over all subsets
$I \subseteq \{0, \ldots, K - 1\}$. -/
def coprimeDynamicRange (K : ℕ) (m : Fin K → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin K)).powerset.inf' (Finset.powerset_nonempty _)
    fun I ↦ (∏ i ∈ I, m i) + (∏ i ∈ Iᶜ, m i)

lemma coprimeDynamicRange_def (K : ℕ) (m : Fin K → ℕ) :
    coprimeDynamicRange K m =
      (Finset.univ : Finset (Fin K)).powerset.inf' (Finset.powerset_nonempty _)
        fun I ↦ (∏ i ∈ I, m i) + (∏ i ∈ Iᶜ, m i) := rfl

lemma coprimeDynamicRange_le (K : ℕ) (m : Fin K → ℕ) (I : Finset (Fin K)) :
    coprimeDynamicRange K m ≤ (∏ i ∈ I, m i) + (∏ i ∈ Iᶜ, m i) := by
  rw [coprimeDynamicRange_def]
  exact Finset.inf'_le _ (Finset.mem_powerset.mpr (Finset.subset_univ I))

lemma exists_eq_coprimeDynamicRange (K : ℕ) (m : Fin K → ℕ) :
    ∃ I : Finset (Fin K), coprimeDynamicRange K m = (∏ i ∈ I, m i) + (∏ i ∈ Iᶜ, m i) := by
  rw [coprimeDynamicRange_def]
  let U := (Finset.univ : Finset (Fin K))
  obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty U)
    fun I : Finset (Fin K) ↦ (∏ i ∈ I, m i) + (∏ i ∈ Iᶜ, m i)
  exact ⟨I, hI⟩

/-- Standing modulus structure: $K$ pairwise coprime moduli $0 < m_0 < \cdots < m_{K-1}$
scaled by a positive common factor $M > 0$, with $M_k = M m_k$. -/
structure ScaledModuli (K : ℕ) where
  /-- Positive greatest common factor $M$ of the scaled moduli. -/
  M : ℕ
  /-- Positivity $0 < M$. -/
  M_pos : 0 < M
  /-- Reduced pairwise coprime moduli $m_1, \ldots, m_K$. -/
  m : Fin K → ℕ
  /-- Strictly increasing condition $1 < m_0 < \cdots < m_{K-1}$. -/
  m_strictMono : StrictMono m
  /-- Lower bound $1 < m_k$ for all $k$. -/
  m_gt_one : ∀ k, 1 < m k
  /-- Pairwise coprimality of $m_0, \ldots, m_{K-1}$. -/
  m_pairwise_coprime : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j))

/-- Scaled modulus $M_k = M m_k$. -/
def ScaledModuli.scaledMod {K : ℕ} (S : ScaledModuli K) (k : Fin K) : ℕ :=
  S.M * S.m k

lemma ScaledModuli.scaledMod_def {K : ℕ} (S : ScaledModuli K) (k : Fin K) :
    S.scaledMod k = S.M * S.m k := rfl

/-- Product $\Gamma = \prod_{k=0}^{K-1} m_k$. -/
def ScaledModuli.gamma {K : ℕ} (S : ScaledModuli K) : ℕ :=
  ∏ k : Fin K, S.m k

lemma ScaledModuli.gamma_def {K : ℕ} (S : ScaledModuli K) :
    S.gamma = ∏ k : Fin K, S.m k := rfl

lemma ScaledModuli.m_pos {K : ℕ} (S : ScaledModuli K) (k : Fin K) : 0 < S.m k :=
  lt_trans Nat.zero_lt_one (S.m_gt_one k)

lemma ScaledModuli.scaledMod_pos {K : ℕ} (S : ScaledModuli K) (k : Fin K) : 0 < S.scaledMod k :=
  Nat.mul_pos S.M_pos (S.m_pos k)

lemma ScaledModuli.gamma_pos {K : ℕ} (S : ScaledModuli K) : 0 < S.gamma :=
  Finset.prod_pos fun k _ ↦ S.m_pos k

/-- Real remainder $\langle x \rangle_C = x - \lfloor x / C \rfloor C \in [0, C)$ for $C > 0$. -/
noncomputable def realMod (x C : ℝ) : ℝ :=
  x - (⌊x / C⌋ : ℝ) * C

lemma realMod_def (x C : ℝ) : realMod x C = x - (⌊x / C⌋ : ℝ) * C := rfl

lemma realMod_nonneg {x C : ℝ} (hC : 0 < C) : 0 ≤ realMod x C := by
  rw [realMod_def]
  have h : (⌊x / C⌋ : ℝ) ≤ x / C := Int.floor_le (x / C)
  have hmul : (⌊x / C⌋ : ℝ) * C ≤ x := by
    calc (⌊x / C⌋ : ℝ) * C ≤ (x / C) * C := mul_le_mul_of_nonneg_right h hC.le
      _ = x := div_mul_cancel₀ x hC.ne'
  linarith

lemma realMod_lt {x C : ℝ} (hC : 0 < C) : realMod x C < C := by
  rw [realMod_def]
  have h : x / C < (⌊x / C⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / C)
  have hmul : x < ((⌊x / C⌋ : ℝ) + 1) * C := by
    calc x = (x / C) * C := (div_mul_cancel₀ x hC.ne').symm
      _ < ((⌊x / C⌋ : ℝ) + 1) * C := mul_lt_mul_of_pos_right h hC
  linarith

lemma realMod_natCast {n M : ℕ} (hM : 0 < M) :
    realMod (n : ℝ) (M : ℝ) = ((n % M : ℕ) : ℝ) := by
  rw [realMod_def]
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq : ⌊(n : ℝ) / (M : ℝ)⌋ = ((n / M : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · have hle : (n / M : ℕ) * M ≤ n := Nat.div_mul_le_self n M
      have hleR : (((n / M : ℕ) : ℤ) : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      exact (le_div_iff₀ hMR).mpr hleR
    · have hlt : n < (n / M + 1) * M := by
        have := Nat.div_add_mod n M
        have := Nat.mod_lt n hM
        nlinarith
      have hltR : (n : ℝ) < ((((n / M : ℕ) : ℤ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
      exact (div_lt_iff₀ hMR).mpr hltR
  rw [hq]
  have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
  have hdivR : (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hdiv
  rw [Int.cast_natCast]
  linarith

lemma realMod_add_intCast_mul {x C : ℝ} (hC : 0 < C) (z : ℤ) :
    realMod (x + (z : ℝ) * C) C = realMod x C := by
  rw [realMod_def, realMod_def]
  have hdiv : (x + (z : ℝ) * C) / C = x / C + (z : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ hC.ne']
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

lemma realMod_sub_intCast_mul {x C : ℝ} (hC : 0 < C) (z : ℤ) :
    realMod (x - (z : ℝ) * C) C = realMod x C := by
  simpa [sub_eq_add_neg, neg_mul] using realMod_add_intCast_mul hC (-z)

/-- Circular distance $d_C(x, y) = x - y - [(x - y) / C] C$, using Mathlib's `round` which
satisfies $-1/2 \le u - \mathrm{round}(u) < 1/2$. -/
noncomputable def circDist (C x y : ℝ) : ℝ :=
  x - y - (round ((x - y) / C) : ℝ) * C

lemma circDist_def (C x y : ℝ) :
    circDist C x y = x - y - (round ((x - y) / C) : ℝ) * C := rfl

lemma neg_half_le_circDist {C x y : ℝ} (hC : 0 < C) : -(C / 2) ≤ circDist C x y := by
  rw [circDist_def]
  have h1 : -(1 / 2 : ℝ) ≤ (x - y) / C - (round ((x - y) / C) : ℝ) := by
    have := round_le_add_half ((x - y) / C)
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hC.le
  rw [sub_mul, div_mul_cancel₀ _ hC.ne'] at h2
  linarith

lemma circDist_lt_half {C x y : ℝ} (hC : 0 < C) : circDist C x y < C / 2 := by
  rw [circDist_def]
  have h1 : (x - y) / C - (round ((x - y) / C) : ℝ) < 1 / 2 := by
    have := sub_half_lt_round ((x - y) / C)
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 hC
  rw [sub_mul, div_mul_cancel₀ _ hC.ne'] at h2
  linarith

lemma abs_circDist_le_half {C x y : ℝ} (hC : 0 < C) : |circDist C x y| ≤ C / 2 := by
  rw [abs_le]
  exact ⟨neg_half_le_circDist hC, (circDist_lt_half hC).le⟩

lemma circDist_eq_zero_iff {C x y : ℝ} (hC : 0 < C) :
    circDist C x y = 0 ↔ ∃ z : ℤ, x - y = (z : ℝ) * C := by
  rw [circDist_def]
  constructor
  · intro h
    refine ⟨round ((x - y) / C), ?_⟩
    linarith
  · rintro ⟨z, hz⟩
    have hdiv : (x - y) / C = (z : ℝ) := by rw [hz, mul_div_cancel_right₀ _ hC.ne']
    rw [hdiv, round_intCast]
    linarith

lemma circDist_realMod_eq_zero_iff {C x y : ℝ} (hC : 0 < C) :
    circDist C (realMod x C) y = 0 ↔ circDist C x y = 0 := by
  rw [circDist_eq_zero_iff hC, circDist_eq_zero_iff hC]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z + ⌊x / C⌋, ?_⟩
    rw [realMod_def] at hz
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨z - ⌊x / C⌋, ?_⟩
    rw [realMod_def]
    push_cast
    linarith

/-! ### Clustering and Reconstruction Definitions (Section 4) -/

/-- The flattened $2K$-tuple of erroneous remainders modulo $M$:
first $k \mapsto \tilde r^c_{1,k}$, then $k \mapsto \tilde r^c_{2,k}$. -/
noncomputable def flatCommonRem {K : ℕ} (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin (2 * K) → ℝ :=
  fun i ↦
    if h : i.val < K then realMod (rTilde 0 ⟨i.val, h⟩) M
    else realMod (rTilde 1 ⟨i.val - K, by omega⟩) M

lemma flatCommonRem_def {K : ℕ} (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) (i : Fin (2 * K)) :
    flatCommonRem M rTilde i =
      if h : i.val < K then realMod (rTilde 0 ⟨i.val, h⟩) M
      else realMod (rTilde 1 ⟨i.val - K, by omega⟩) M := rfl

/-- Sorted $2K$-tuple $\tilde r^c_{\varsigma(1)} \le \cdots \le \tilde r^c_{\varsigma(2K)}$. -/
noncomputable def sortedCommonRem {K : ℕ} (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin (2 * K) → ℝ :=
  let v := flatCommonRem M rTilde
  v ∘ Tuple.sort v

lemma sortedCommonRem_def {K : ℕ} (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    sortedCommonRem M rTilde =
      flatCommonRem M rTilde ∘ Tuple.sort (flatCommonRem M rTilde) := rfl

lemma sortedCommonRem_monotone {K : ℕ} (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Monotone (sortedCommonRem M rTilde) := by
  rw [sortedCommonRem_def]
  exact Tuple.monotone_sort _

/-- Circular gap $D_k$ (0-indexed: for $k < 2K - 1$, $s_{k+1} - s_k$;
for $k = 2K - 1$, $s_0 - s_{2K-1} + M$). -/
noncomputable def gapD {K : ℕ} (M : ℝ) (s : Fin (2 * K) → ℝ) (k : Fin (2 * K)) : ℝ :=
  if h : k.val + 1 < 2 * K then s ⟨k.val + 1, h⟩ - s k
  else s ⟨0, by omega⟩ - s k + M

lemma gapD_def {K : ℕ} (M : ℝ) (s : Fin (2 * K) → ℝ) (k : Fin (2 * K)) :
    gapD M s k =
      if h : k.val + 1 < 2 * K then s ⟨k.val + 1, h⟩ - s k
      else s ⟨0, by omega⟩ - s k + M := rfl

/-- Sum of paired gaps $D_k + D_{k + K}$ for $k \in \{0, \ldots, K - 1\}$. -/
noncomputable def pairedGap {K : ℕ} (M : ℝ) (s : Fin (2 * K) → ℝ) (k : Fin K) : ℝ :=
  gapD M s ⟨k.val, by omega⟩ + gapD M s ⟨k.val + K, by omega⟩

lemma pairedGap_def {K : ℕ} (M : ℝ) (s : Fin (2 * K) → ℝ) (k : Fin K) :
    pairedGap M s k = gapD M s ⟨k.val, by omega⟩ + gapD M s ⟨k.val + K, by omega⟩ := rfl

/-- Splitting index $k_0 \in \{0, \ldots, K - 1\}$ maximizing $D_{k_0} + D_{k_0 + K}$
(here `k₀` corresponds to $k_0 - 1$ in 1-based indexing when $k_0 < K$, or $K - 1$ when $k_0 = K$,
so $k_0^{\mathrm{1-based}} = k_0.\mathrm{val} + 1$). -/
noncomputable def splitIndex {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin K :=
  let := Classical.propDecidable
  let s := sortedCommonRem M rTilde
  if h : ∃ k : Fin K, M / 2 < pairedGap M s k then Classical.choose h
  else ⟨0, hK⟩

lemma splitIndex_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    splitIndex hK M rTilde =
      let := Classical.propDecidable
      let s := sortedCommonRem M rTilde
      if h : ∃ k : Fin K, M / 2 < pairedGap M s k then Classical.choose h
      else ⟨0, hK⟩ := rfl

/-- First cluster $\Omega_1$: elements at 0-based sorted positions
$k_0 + 1, \ldots, k_0 + K$ (where $k_0 = \mathrm{splitIndex}.val + 1 \in \{1, \ldots, K\}$).
Hence for 1-based $k_0 = K$ these are indices $K, \ldots, 2K - 1$; for $1 \le k_0 < K$ these
are indices $k_0, \ldots, k_0 + K - 1$. -/
noncomputable def cluster1 {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin K → ℝ :=
  let s := sortedCommonRem M rTilde
  let k0 := (splitIndex hK M rTilde).val + 1
  fun j ↦ s ⟨k0 + j.val, by omega⟩

lemma cluster1_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) (j : Fin K) :
    cluster1 hK M rTilde j =
      sortedCommonRem M rTilde ⟨(splitIndex hK M rTilde).val + 1 + j.val, by omega⟩ := rfl

/-- Second cluster $\Omega_2$: if 1-based $k_0 = K$, indices $0, \ldots, K - 1$;
if $k_0 < K$, indices $k_0 + K, \ldots, 2K - 1$ shifted by $-M$, followed by indices
$0, \ldots, k_0 - 1$. -/
noncomputable def cluster2 {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin K → ℝ :=
  let s := sortedCommonRem M rTilde
  let k0 := (splitIndex hK M rTilde).val + 1
  if hk : k0 = K then fun j ↦ s ⟨j.val, by omega⟩
  else fun j ↦
    if hj : j.val < K - k0 then s ⟨k0 + K + j.val, by omega⟩ - M
    else s ⟨j.val - (K - k0), by omega⟩

lemma cluster2_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    cluster2 hK M rTilde =
      let s := sortedCommonRem M rTilde
      let k0 := (splitIndex hK M rTilde).val + 1
      if hk : k0 = K then fun j ↦ s ⟨j.val, by omega⟩
      else fun j ↦
        if hj : j.val < K - k0 then s ⟨k0 + K + j.val, by omega⟩ - M
        else s ⟨j.val - (K - k0), by omega⟩ := rfl

/-- Shifted first cluster $\omega'_j$: equal to $\omega_j$ if $\omega_{K-1} - \upsilon_0 \le M/2$,
and $\omega_j - M$ otherwise. -/
noncomputable def shiftedCluster1 {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin K → ℝ :=
  let o1 := cluster1 hK M rTilde
  let o2 := cluster2 hK M rTilde
  let lastIdx : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
  let firstIdx : Fin K := ⟨0, hK⟩
  if o1 lastIdx - o2 firstIdx ≤ M / 2 then o1 else fun j ↦ o1 j - M

lemma shiftedCluster1_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    shiftedCluster1 hK M rTilde =
      let o1 := cluster1 hK M rTilde
      let o2 := cluster2 hK M rTilde
      if o1 ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ - o2 ⟨0, hK⟩ ≤ M / 2 then o1
      else fun j ↦ o1 j - M := rfl

/-- Cluster averages $\overline\omega_1$ and $\overline\omega_2$
(indexed by $t \in \mathrm{Fin}\,2$). -/
noncomputable def omegaBar {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin 2 → ℝ
  | 0 => (∑ j : Fin K, shiftedCluster1 hK M rTilde j) / K
  | 1 => (∑ j : Fin K, cluster2 hK M rTilde j) / K

lemma omegaBar_zero {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    omegaBar hK M rTilde 0 = (∑ j : Fin K, shiftedCluster1 hK M rTilde j) / K := rfl

lemma omegaBar_one {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    omegaBar hK M rTilde 1 = (∑ j : Fin K, cluster2 hK M rTilde j) / K := rfl

/-- Combined shifted cluster $\Omega' = \{\omega'_0, \ldots, \omega'_{K-1},
\upsilon_0, \ldots, \upsilon_{K-1}\}$. -/
noncomputable def combinedCluster {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ) :
    Fin (2 * K) → ℝ :=
  fun i ↦
    if h : i.val < K then shiftedCluster1 hK M rTilde ⟨i.val, h⟩
    else cluster2 hK M rTilde ⟨i.val - K, by omega⟩

lemma combinedCluster_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ)
    (i : Fin (2 * K)) :
    combinedCluster hK M rTilde i =
      if h : i.val < K then shiftedCluster1 hK M rTilde ⟨i.val, h⟩
      else cluster2 hK M rTilde ⟨i.val - K, by omega⟩ := rfl

/-- Cluster selector $t_{l,k}$: returns `0` ($\Omega_1$) if $\tilde r^c_{l,k}$ has zero
circular distance to some $\omega_{k_1} \in \Omega_1$, and `1` ($\Omega_2$) otherwise. -/
noncomputable def clusterChoice {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ)
    (l : Fin 2) (k : Fin K) : Fin 2 :=
  let := Classical.propDecidable
  if ∃ j : Fin K, circDist M (realMod (rTilde l k) M) (cluster1 hK M rTilde j) = 0 then 0 else 1

lemma clusterChoice_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ)
    (l : Fin 2) (k : Fin K) :
    clusterChoice hK M rTilde l k =
      let := Classical.propDecidable
      if ∃ j : Fin K, circDist M (realMod (rTilde l k) M) (cluster1 hK M rTilde j) = 0 then 0
      else 1 := rfl

/-- Estimated quotient integer $\hat q_{l,k} = [(\tilde r_{l,k} - \overline\omega_t) / M]$. -/
noncomputable def estQuotient {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ)
    (l : Fin 2) (k : Fin K) : ℤ :=
  round ((rTilde l k - omegaBar hK M rTilde (clusterChoice hK M rTilde l k)) / M)

lemma estQuotient_def {K : ℕ} (hK : 0 < K) (M : ℝ) (rTilde : Fin 2 → Fin K → ℝ)
    (l : Fin 2) (k : Fin K) :
    estQuotient hK M rTilde l k =
      round ((rTilde l k - omegaBar hK M rTilde (clusterChoice hK M rTilde l k)) / M) := rfl

/-- Residue sets $R_k(\hat Q_1, \hat Q_2)$ modulo $m_k$ formed from $\hat q_{l,k} \bmod m_k$. -/
noncomputable def estQuotientResidueSets {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) (k : Fin K) : Finset ℕ :=
  {(estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat,
    (estQuotient hK (S.M : ℝ) rTilde 1 k % (S.m k : ℤ)).toNat}

lemma estQuotientResidueSets_def {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) (k : Fin K) :
    estQuotientResidueSets hK S rTilde k =
      {(estQuotient hK (S.M : ℝ) rTilde 0 k % (S.m k : ℤ)).toNat,
        (estQuotient hK (S.M : ℝ) rTilde 1 k % (S.m k : ℤ)).toNat} := rfl

/-- Literal (unreduced) Step 5 quotient set $\{\hat q_{1,k}, \hat q_{2,k}\}$ without reduction
modulo $m_k$, used to formalize the Step 5–7 erratum note. -/
noncomputable def literalEstQuotientSet {K : ℕ} (hK : 0 < K) (M : ℝ)
    (rTilde : Fin 2 → Fin K → ℝ) (k : Fin K) : Finset ℤ :=
  {estQuotient hK M rTilde 0 k, estQuotient hK M rTilde 1 k}

lemma literalEstQuotientSet_def {K : ℕ} (hK : 0 < K) (M : ℝ)
    (rTilde : Fin 2 → Fin K → ℝ) (k : Fin K) :
    literalEstQuotientSet hK M rTilde k =
      {estQuotient hK M rTilde 0 k, estQuotient hK M rTilde 1 k} := rfl

@[simp]
lemma mem_literalEstQuotientSet {K : ℕ} {hK : 0 < K} {M : ℝ}
    {rTilde : Fin 2 → Fin K → ℝ} {k : Fin K} {q : ℤ} :
    q ∈ literalEstQuotientSet hK M rTilde k ↔
      q = estQuotient hK M rTilde 0 k ∨ q = estQuotient hK M rTilde 1 k := by
  simp [literalEstQuotientSet_def]

/-- Step 6 generalized CRT reconstruction on $\{0, \ldots, d - 1\}$:
returns a sorted pair $(a, b)$ with $a \le b < d$ whose residue sets modulo $m_k$ equal
$R_k$, if one exists (and $(0, 0)$ otherwise). -/
noncomputable def reconstructCoprimePair {K : ℕ} (m : Fin K → ℕ) (R : Fin K → Finset ℕ) :
    ℕ × ℕ :=
  let := Classical.propDecidable
  let d := coprimeDynamicRange K m
  if h : ∃ p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 < d ∧ ∀ k, residuePair (m k) p.1 p.2 = R k
  then Classical.choose h
  else (0, 0)

lemma reconstructCoprimePair_def {K : ℕ} (m : Fin K → ℕ) (R : Fin K → Finset ℕ) :
    reconstructCoprimePair m R =
      let := Classical.propDecidable
      let d := coprimeDynamicRange K m
      if h : ∃ p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 < d ∧ ∀ k, residuePair (m k) p.1 p.2 = R k
      then Classical.choose h
      else (0, 0) := rfl

/-- Step 7 modified common remainder $\hat r^c_l$ corresponding to $\hat Q_l$ when
$\hat Q_1 \ne \hat Q_2$: averages the elements of $\Omega'$ whose circular distance to the
matched $\tilde r_{l, k_i}$ modulo $M$ vanishes, over all $k_i \in \mathcal{K}$ where
$\langle \hat Q_1 \rangle_{m_{k_i}} \ne \langle \hat Q_2 \rangle_{m_{k_i}}$. -/
noncomputable def modifiedCommonRem {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) (Q1 Q2 : ℕ) (l : Fin 2) : ℝ :=
  let := Classical.propDecidable
  let M : ℝ := (S.M : ℝ)
  let Kdiff : Finset (Fin K) := Finset.univ.filter fun k ↦ Q1 % S.m k ≠ Q2 % S.m k
  let Qtarget := if l = 0 then Q1 else Q2
  let omegaP := combinedCluster hK M rTilde
  let pick (k : Fin K) : ℝ :=
    let matchIdx : Fin 2 :=
      if (estQuotient hK M rTilde 0 k % (S.m k : ℤ)).toNat = Qtarget % S.m k then 0 else 1
    if h : ∃ i : Fin (2 * K), circDist M (rTilde matchIdx k) (omegaP i) = 0 then
      omegaP (Classical.choose h)
    else 0
  (∑ k ∈ Kdiff, pick k) / (Kdiff.card : ℝ)

lemma modifiedCommonRem_def {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) (Q1 Q2 : ℕ) (l : Fin 2) :
    modifiedCommonRem hK S rTilde Q1 Q2 l =
      let := Classical.propDecidable
      let M : ℝ := (S.M : ℝ)
      let Kdiff : Finset (Fin K) := Finset.univ.filter fun k ↦ Q1 % S.m k ≠ Q2 % S.m k
      let Qtarget := if l = 0 then Q1 else Q2
      let omegaP := combinedCluster hK M rTilde
      let pick (k : Fin K) : ℝ :=
        let matchIdx : Fin 2 :=
          if (estQuotient hK M rTilde 0 k % (S.m k : ℤ)).toNat = Qtarget % S.m k then 0 else 1
        if h : ∃ i : Fin (2 * K), circDist M (rTilde matchIdx k) (omegaP i) = 0 then
          omegaP (Classical.choose h)
        else 0
      (∑ k ∈ Kdiff, pick k) / (Kdiff.card : ℝ) := rfl

/-- Robust estimates $\{\hat N_1, \hat N_2\}$ produced by Steps 1–7 of Section 4.1 (`(36)`
and `(43)`): returns a pair `(N̂₁, N̂₂) : ℝ × ℝ` given erroneous remainders
`rTilde : Fin 2 → Fin K → ℝ`. -/
noncomputable def robustEstimate {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) : ℝ × ℝ :=
  let M : ℝ := (S.M : ℝ)
  let R := estQuotientResidueSets hK S rTilde
  let Qpair := reconstructCoprimePair S.m R
  let Q1 := Qpair.1
  let Q2 := Qpair.2
  if Q1 = Q2 then
    (M * (Q1 : ℝ) + omegaBar hK M rTilde 0, M * (Q1 : ℝ) + omegaBar hK M rTilde 1)
  else
    (M * (Q1 : ℝ) + modifiedCommonRem hK S rTilde Q1 Q2 0,
      M * (Q2 : ℝ) + modifiedCommonRem hK S rTilde Q1 Q2 1)

lemma robustEstimate_def {K : ℕ} (hK : 0 < K) (S : ScaledModuli K)
    (rTilde : Fin 2 → Fin K → ℝ) :
    robustEstimate hK S rTilde =
      let M : ℝ := (S.M : ℝ)
      let R := estQuotientResidueSets hK S rTilde
      let Qpair := reconstructCoprimePair S.m R
      let Q1 := Qpair.1
      let Q2 := Qpair.2
      if Q1 = Q2 then
        (M * (Q1 : ℝ) + omegaBar hK M rTilde 0, M * (Q1 : ℝ) + omegaBar hK M rTilde 1)
      else
        (M * (Q1 : ℝ) + modifiedCommonRem hK S rTilde Q1 Q2 0,
          M * (Q2 : ℝ) + modifiedCommonRem hK S rTilde Q1 Q2 1) := rfl

end

end Papers.arxiv_1510_03277
