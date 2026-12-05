module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Bae Jun, J. Kavikumar, Muhmmad Akram,
   "Characterizations of Fuzzy Fated Filters of $R_0$-algebras Based on Fuzzy Points",
   arXiv:1507.01448 (v1), https://arxiv.org/abs/1507.01448. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_01448.Basic

/-!
# Characterizations of $(\in, \in \vee q_k)$-Fuzzy Fated Filters

This module formalizes Theorems 3.5–3.25 and Proposition 3.16 of Section 3 of Jun, Kavikumar, and
Akram (`arXiv:1507.01448v1`) under standard Lean axioms:

1. Inclusion of $(\in, \in)$-fuzzy fated filters and strong $(\in, \in \vee q_k)$-fuzzy fated
   filters inside $(\in, \in \vee q_k)$-fuzzy fated filters (Theorem 3.5, Corollary 3.6,
   Corollary 3.11), and monotonicity in the parameter $k \in [0, 1)$ (Theorem 3.14).
2. Inequality characterizations of $(\in, \in \vee q_k)$-fuzzy fated filters (Theorem 3.8,
   Corollary 3.9, Corollary 3.10, Proposition 3.16, Corollary 3.17).
3. Level-subset characterizations via $U(\mu; t)$ for $t \in (0, (1 - k)/2]$ (Theorem 3.12,
   Corollary 3.13) and the two-valued $(\in, \in \vee q_k)$-fuzzy fated filter induced by a
   crisp fated filter (Theorem 3.18, Corollary 3.19).
4. Generalized quasi-coincidence level sets $Q_k(\mu; t)$ for $t \in ((1 - k)/2, 1]$
   (Theorem 3.20, Corollary 3.21, Corollary 3.22) and combined level sets $[\mu]_t^k$ for
   $t \in (0, 1]$ (Theorem 3.24, Corollary 3.25).

## Main declarations

- `Papers.arxiv_1507_01448.IsFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter`,
  `Papers.arxiv_1507_01448.IsFuzzyFatedFilter.isInOrQuasiFuzzyFatedFilter`:
  Theorem 3.5 and Corollary 3.6.
- `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_iff_min`,
  `Papers.arxiv_1507_01448.IsInOrQuasiKFuzzyFatedFilter.isFuzzyFatedFilter_of_top_lt`,
  `Papers.arxiv_1507_01448.isInOrQuasiFuzzyFatedFilter_iff_min_half`,
  `Papers.arxiv_1507_01448.IsStrongInOrQuasiKFuzzyFatedFilter.min_le`:
  Theorem 3.8 and Corollaries 3.9–3.11.
- `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_iff_levelSet`,
  `Papers.arxiv_1507_01448.isInOrQuasiFuzzyFatedFilter_iff_levelSet`,
  `Papers.arxiv_1507_01448.IsInOrQuasiKFuzzyFatedFilter.mono_param`:
  Theorem 3.12, Corollary 3.13, and Theorem 3.14.
- `Papers.arxiv_1507_01448.IsInOrQuasiKFuzzyFatedFilter.himp_trans_and_peirce`,
  `Papers.arxiv_1507_01448.IsInOrQuasiFuzzyFatedFilter.himp_trans_and_peirce`:
  Proposition 3.16 and Corollary 3.17.
- `Papers.arxiv_1507_01448.twoValuedFuzzySubset`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_twoValuedFuzzySubset`,
  `Papers.arxiv_1507_01448.isInOrQuasiFuzzyFatedFilter_twoValuedFuzzySubset`:
  Theorem 3.18 and Corollary 3.19.
- `Papers.arxiv_1507_01448.quasiLevelSet`, `Papers.arxiv_1507_01448.inOrQuasiLevelSet`,
  `Papers.arxiv_1507_01448.quasiKLevelSet`, `Papers.arxiv_1507_01448.inOrQuasiKLevelSet`,
  `Papers.arxiv_1507_01448.IsInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_iff_inOrQuasiKLevelSet`:
  Theorems 3.20 and 3.24 with Corollaries 3.21, 3.22, and 3.25.

## Source correspondence

Compiled source `mysample.tex` (`arXiv:1507.01448v1`, lines 388–862):
- Theorem 3.5: `IsFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter`.
- Corollary 3.6: `IsFuzzyFatedFilter.isInOrQuasiFuzzyFatedFilter`.
- Theorem 3.8: `isInOrQuasiKFuzzyFatedFilter_iff_min`.
- Corollary 3.9 (lines 469–472): `IsInOrQuasiKFuzzyFatedFilter.isFuzzyFatedFilter_of_top_lt`.
- Corollary 3.10: `isInOrQuasiFuzzyFatedFilter_iff_min_half`.
- Corollary 3.11:
  `IsStrongInOrQuasiKFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter`,
  `IsStrongInOrQuasiKFuzzyFatedFilter.min_le`.
- Theorem 3.12: `isInOrQuasiKFuzzyFatedFilter_iff_levelSet`.
- Corollary 3.13: `isInOrQuasiFuzzyFatedFilter_iff_levelSet`.
- Theorem 3.14: `IsInOrQuasiKFuzzyFatedFilter.mono_param`.
- Proposition 3.16:
  `IsInOrQuasiKFuzzyFatedFilter.himp_trans_min`,
  `IsInOrQuasiKFuzzyFatedFilter.peirce_min`,
  `IsInOrQuasiKFuzzyFatedFilter.himp_trans_and_peirce`.
- Corollary 3.17:
  `IsInOrQuasiFuzzyFatedFilter.himp_trans_min`,
  `IsInOrQuasiFuzzyFatedFilter.peirce_min`,
  `IsInOrQuasiFuzzyFatedFilter.himp_trans_and_peirce`.
- Theorem 3.18: `twoValuedFuzzySubset`, `isInOrQuasiKFuzzyFatedFilter_twoValuedFuzzySubset`.
- Corollary 3.19: `isInOrQuasiFuzzyFatedFilter_twoValuedFuzzySubset`.
- Lines 667–680: `quasiLevelSet`, `inOrQuasiLevelSet`, `quasiKLevelSet`, `inOrQuasiKLevelSet`,
  `inOrQuasiKLevelSet_eq_union`.
- Theorem 3.20: `IsInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter`.
- Corollary 3.21: `IsInOrQuasiFuzzyFatedFilter.quasiLevelSet_eq_empty_or_isFatedFilter`.
- Corollary 3.22: `IsStrongInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter`.
- Theorem 3.24: `isInOrQuasiKFuzzyFatedFilter_iff_inOrQuasiKLevelSet`.
- Corollary 3.25: `isInOrQuasiFuzzyFatedFilter_iff_inOrQuasiLevelSet`.
-/

public section

namespace Papers.arxiv_1507_01448

open FuzzySet

section InequalityCharacterizations

variable {L : Type*} [R0Algebra L]

/-- **Theorem 3.5**: Every $(\in, \in)$-fuzzy fated filter of $L$ is an
$(\in, \in \vee q_k)$-fuzzy fated filter of $L$. -/
theorem IsFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter
    {μ : LFuzzySet unitInterval L} (hμ : IsFuzzyFatedFilter μ) (k : ℝ) :
    IsInOrQuasiKFuzzyFatedFilter k μ := by
  rw [isFuzzyFatedFilter_iff] at hμ
  rw [isInOrQuasiKFuzzyFatedFilter_iff]
  exact ⟨fun x t ht0 ht1 hx ↦ Or.inl (hμ.1 x t ht0 ht1 hx),
   fun x a y t s ht0 ht1 hs0 hs1 himp ha ↦ Or.inl (hμ.2 x a y t s ht0 ht1 hs0 hs1 himp ha)⟩

/-- **Corollary 3.6**: Every $(\in, \in)$-fuzzy fated filter of $L$ is an
$(\in, \in \vee q)$-fuzzy fated filter of $L$. -/
theorem IsFuzzyFatedFilter.isInOrQuasiFuzzyFatedFilter
    {μ : LFuzzySet unitInterval L} (hμ : IsFuzzyFatedFilter μ) :
    IsInOrQuasiFuzzyFatedFilter μ := by
  rw [isInOrQuasiFuzzyFatedFilter_iff]
  exact hμ.isInOrQuasiKFuzzyFatedFilter 0

/-- **Theorem 3.8**: For $k \in [0, 1)$, a fuzzy subset $\mu$ of $L$ is an
$(\in, \in \vee q_k)$-fuzzy fated filter of $L$ if and only if:
1. $\mu(\top) \ge \min\{\mu(x), \frac{1 - k}{2}\}$ for all $x \in L$, and
2. $\mu(x) \ge \min\{\mu(a \to ((x \to y) \to x)), \mu(a), \frac{1 - k}{2}\}$ for all
   $x, a, y \in L$. -/
theorem isInOrQuasiKFuzzyFatedFilter_iff_min {k : ℝ} {μ : LFuzzySet unitInterval L}
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    IsInOrQuasiKFuzzyFatedFilter k μ ↔
      (∀ x : L, min (μ x : ℝ) ((1 - k) / 2) ≤ (μ ⊤ : ℝ)) ∧
      (∀ x a y : L,
        min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) ((1 - k) / 2) ≤ (μ x : ℝ)) := by
  rw [isInOrQuasiKFuzzyFatedFilter_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, fun x a y ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra! hlt
    have hk_half : 0 < (1 - k) / 2 := by linarith
    set t : ℝ := min (μ x : ℝ) ((1 - k) / 2)
    have ht0 : 0 < t :=
      lt_min (lt_of_le_of_lt (μ ⊤).2.1 (hlt.trans_le (min_le_left _ _))) hk_half
    have ht1 : t ≤ 1 := by
      have : t ≤ (1 - k) / 2 := min_le_right _ _
      linarith
    rcases h1 x t ht0 ht1 (min_le_left _ _) with hmem | hquasi
    · exact not_lt_of_ge hmem hlt
    · simp only [FuzzyPoint.quasiCoincidentK_iff] at hquasi
      have : t ≤ (1 - k) / 2 := min_le_right _ _
      linarith
  · by_contra! hlt
    set s : ℝ := min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) ((1 - k) / 2)
    have hs0 : 0 < s := lt_of_le_of_lt (μ x).2.1 hlt
    have hs1 : s ≤ 1 := by
      have : s ≤ (1 - k) / 2 := min_le_right _ _
      linarith
    have himp : (FuzzyPoint.mk (a ⇨ ((x ⇨ y) ⇨ x)) s hs0 hs1).BelongTo μ :=
      (min_le_left _ _).trans (min_le_left _ _)
    have ha : (FuzzyPoint.mk a s hs0 hs1).BelongTo μ :=
      (min_le_left _ _).trans (min_le_right _ _)
    rcases h2 x a y s s hs0 hs1 hs0 hs1 himp ha with hmem | hquasi
    · simp only [FuzzyPoint.belongTo_iff, min_self] at hmem
      exact not_lt_of_ge hmem hlt
    · simp only [FuzzyPoint.quasiCoincidentK_iff, min_self] at hquasi
      have : s ≤ (1 - k) / 2 := min_le_right _ _
      linarith
  · intro x t ht0 ht1 hx
    have hmin : min t ((1 - k) / 2) ≤ (μ ⊤ : ℝ) :=
      (min_le_min_right _ hx).trans (h1 x)
    by_cases ht : t ≤ (1 - k) / 2
    · left
      rw [min_eq_left ht] at hmin
      exact hmin
    · right
      push Not at ht
      rw [min_eq_right ht.le] at hmin
      simp only [FuzzyPoint.quasiCoincidentK_iff]
      linarith
  · intro x a y t s ht0 ht1 hs0 hs1 himp ha
    have hmin : min (min t s) ((1 - k) / 2) ≤ (μ x : ℝ) :=
      (min_le_min_right _ (min_le_min himp ha)).trans (h2 x a y)
    by_cases hts : min t s ≤ (1 - k) / 2
    · left
      rw [min_eq_left hts] at hmin
      exact hmin
    · right
      push Not at hts
      rw [min_eq_right hts.le] at hmin
      simp only [FuzzyPoint.quasiCoincidentK_iff]
      linarith

/-- **Corollary 3.9** (lines 469–472): If $\mu$ is an $(\in, \in \vee q_k)$-fuzzy fated filter of
$L$ ($k \in [0, 1)$) with $\mu(\top) < \frac{1 - k}{2}$, then $\mu$ is an $(\in, \in)$-fuzzy
fated filter of $L$. -/
theorem IsInOrQuasiKFuzzyFatedFilter.isFuzzyFatedFilter_of_top_lt
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (htop : (μ ⊤ : ℝ) < (1 - k) / 2) :
    IsFuzzyFatedFilter μ := by
  obtain ⟨h1, h2⟩ := (isInOrQuasiKFuzzyFatedFilter_iff_min hk0 hk1).mp hμ
  have hle_top : ∀ x : L, (μ x : ℝ) ≤ (μ ⊤ : ℝ) := by
    intro x
    have h := (h1 x).trans_lt htop
    rcases min_lt_iff.mp h with hlt | hlt
    · exact (min_eq_left hlt.le).symm ▸ h1 x
    · exact False.elim (lt_irrefl _ hlt)
  rw [isFuzzyFatedFilter_iff]
  refine ⟨fun x t _ _ hx ↦ hx.trans (hle_top x), fun x a y t s _ _ _ _ himp ha ↦ ?_⟩
  have hmin_lt : min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ) < (1 - k) / 2 :=
    (min_le_left _ _).trans_lt ((hle_top _).trans_lt htop)
  have h2' : min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ) ≤ (μ x : ℝ) := by
    simpa [min_eq_left hmin_lt.le] using h2 x a y
  exact (min_le_min himp ha).trans h2'

/-- **Corollary 3.10**: A fuzzy subset $\mu$ of $L$ is an
$(\in, \in \vee q)$-fuzzy fated filter of $L$ if and only if:
1. $\mu(\top) \ge \min\{\mu(x), 0.5\}$ for all $x \in L$, and
2. $\mu(x) \ge \min\{\mu(a \to ((x \to y) \to x)), \mu(a), 0.5\}$ for all $x, a, y \in L$. -/
theorem isInOrQuasiFuzzyFatedFilter_iff_min_half {μ : LFuzzySet unitInterval L} :
    IsInOrQuasiFuzzyFatedFilter μ ↔
      (∀ x : L, min (μ x : ℝ) (1 / 2) ≤ (μ ⊤ : ℝ)) ∧
      (∀ x a y : L,
        min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) (1 / 2) ≤ (μ x : ℝ)) := by
  rw [isInOrQuasiFuzzyFatedFilter_iff,
    isInOrQuasiKFuzzyFatedFilter_iff_min (by norm_num) (by norm_num)]
  norm_num

/-- Every strong $(\in, \in \vee q_k)$-fuzzy fated filter of $L$ is an
$(\in, \in \vee q_k)$-fuzzy fated filter of $L$ (lines 411–413). -/
theorem IsStrongInOrQuasiKFuzzyFatedFilter.isInOrQuasiKFuzzyFatedFilter
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsStrongInOrQuasiKFuzzyFatedFilter k μ) :
    IsInOrQuasiKFuzzyFatedFilter k μ := by
  rw [isStrongInOrQuasiKFuzzyFatedFilter_iff] at hμ
  rw [isInOrQuasiKFuzzyFatedFilter_iff]
  exact ⟨fun x t _ _ hx ↦ Or.inl (hx.trans (Subtype.coe_le_coe.mpr (hμ.1 x))), hμ.2⟩

/-- **Corollary 3.11**: Every strong $(\in, \in \vee q_k)$-fuzzy fated
filter $\mu$ of $L$ ($k \in [0, 1)$) satisfies inequalities (1) and (2) of Theorem 3.8. -/
theorem IsStrongInOrQuasiKFuzzyFatedFilter.min_le
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsStrongInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    (∀ x : L, min (μ x : ℝ) ((1 - k) / 2) ≤ (μ ⊤ : ℝ)) ∧
    (∀ x a y : L,
      min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) ((1 - k) / 2) ≤ (μ x : ℝ)) :=
  (isInOrQuasiKFuzzyFatedFilter_iff_min hk0 hk1).mp hμ.isInOrQuasiKFuzzyFatedFilter

end InequalityCharacterizations

section LevelSubsetCharacterizations

variable {L : Type*} [R0Algebra L]

/-- **Theorem 3.12**: For $k \in [0, 1)$, a fuzzy subset $\mu$ of $L$ is
an $(\in, \in \vee q_k)$-fuzzy fated filter of $L$ if and only if for every
$t \in (0, \frac{1 - k}{2}]$, the level subset $U(\mu; t)$ is either empty or a fated filter of
$L$. -/
theorem isInOrQuasiKFuzzyFatedFilter_iff_levelSet {k : ℝ} {μ : LFuzzySet unitInterval L}
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    IsInOrQuasiKFuzzyFatedFilter k μ ↔
      ∀ t : ℝ, 0 < t → t ≤ (1 - k) / 2 → levelSet μ t = ∅ ∨ IsFatedFilter (levelSet μ t) := by
  rw [isInOrQuasiKFuzzyFatedFilter_iff_min hk0 hk1]
  refine ⟨fun ⟨h1, h2⟩ t _ ht ↦ ?_, fun hlev ↦ ⟨fun x ↦ ?_, fun x a y ↦ ?_⟩⟩
  · rcases Set.eq_empty_or_nonempty (levelSet μ t) with hemp | ⟨x₀, hx₀⟩
    · exact Or.inl hemp
    · right
      rw [isFatedFilter_iff]
      refine ⟨?_, fun x y a ha himp ↦ ?_⟩
      · rw [mem_levelSet_iff] at hx₀ ⊢
        calc
          t = min t ((1 - k) / 2) := (min_eq_left ht).symm
          _ ≤ min (μ x₀ : ℝ) ((1 - k) / 2) := min_le_min_right _ hx₀
          _ ≤ (μ ⊤ : ℝ) := h1 x₀
      · rw [mem_levelSet_iff] at ha himp ⊢
        calc
          t = min (min t t) ((1 - k) / 2) := by rw [min_self, min_eq_left ht]
          _ ≤ min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) ((1 - k) / 2) :=
            min_le_min_right _ (min_le_min himp ha)
          _ ≤ (μ x : ℝ) := h2 x a y
  · by_contra! hlt
    set t : ℝ := min (μ x : ℝ) ((1 - k) / 2)
    have ht0 : 0 < t := lt_of_le_of_lt (μ ⊤).2.1 hlt
    have ht1 : t ≤ (1 - k) / 2 := min_le_right _ _
    have hx : x ∈ levelSet μ t := mem_levelSet_iff.mpr (min_le_left _ _)
    rcases hlev t ht0 ht1 with hemp | hFF
    · simp [hemp] at hx
    · exact not_lt_of_ge hFF.top_mem hlt
  · by_contra! hlt
    set t : ℝ := min (min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)) ((1 - k) / 2)
    have ht0 : 0 < t := lt_of_le_of_lt (μ x).2.1 hlt
    have ht1 : t ≤ (1 - k) / 2 := min_le_right _ _
    have ha : a ∈ levelSet μ t :=
      mem_levelSet_iff.mpr ((min_le_left _ _).trans (min_le_right _ _))
    have himp : a ⇨ ((x ⇨ y) ⇨ x) ∈ levelSet μ t :=
      mem_levelSet_iff.mpr ((min_le_left _ _).trans (min_le_left _ _))
    rcases hlev t ht0 ht1 with hemp | hFF
    · simp [hemp] at ha
    · exact not_lt_of_ge (hFF.fated_mp ha himp) hlt

/-- **Corollary 3.13**: A fuzzy subset $\mu$ of $L$ is an
$(\in, \in \vee q)$-fuzzy fated filter of $L$ if and only if for every $t \in (0, 0.5]$,
$U(\mu; t)$ is either empty or a fated filter of $L$. -/
theorem isInOrQuasiFuzzyFatedFilter_iff_levelSet {μ : LFuzzySet unitInterval L} :
    IsInOrQuasiFuzzyFatedFilter μ ↔
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → levelSet μ t = ∅ ∨ IsFatedFilter (levelSet μ t) := by
  rw [isInOrQuasiFuzzyFatedFilter_iff,
    isInOrQuasiKFuzzyFatedFilter_iff_levelSet (by norm_num) (by norm_num)]
  norm_num

/-- **Theorem 3.14**: If $0 \le k < r < 1$, then every
$(\in, \in \vee q_k)$-fuzzy fated filter of $L$ is an $(\in, \in \vee q_r)$-fuzzy fated filter of
$L$. -/
theorem IsInOrQuasiKFuzzyFatedFilter.mono_param
    {k r : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hkr : k < r) (hr1 : r < 1) :
    IsInOrQuasiKFuzzyFatedFilter r μ := by
  obtain ⟨h1, h2⟩ := (isInOrQuasiKFuzzyFatedFilter_iff_min hk0 (hkr.trans hr1)).mp hμ
  rw [isInOrQuasiKFuzzyFatedFilter_iff_min (hk0.trans hkr.le) hr1]
  have hrk : (1 - r) / 2 ≤ (1 - k) / 2 := by linarith
  exact ⟨fun x ↦ (min_le_min_left _ hrk).trans (h1 x),
    fun x a y ↦ (min_le_min_left _ hrk).trans (h2 x a y)⟩

/-- **Proposition 3.16(1)**: Every $(\in, \in \vee q_k)$-fuzzy fated filter
$\mu$ of $L$ ($k \in [0, 1)$) satisfies
$\mu(x \to z) \ge \min\{\mu(x \to (y \to z)), \mu(x \to y), \frac{1 - k}{2}\}$ for all
$x, y, z \in L$. -/
theorem IsInOrQuasiKFuzzyFatedFilter.himp_trans_min
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (x y z : L) :
    min (min (μ (x ⇨ (y ⇨ z)) : ℝ) (μ (x ⇨ y) : ℝ)) ((1 - k) / 2) ≤ (μ (x ⇨ z) : ℝ) := by
  by_contra! hlt
  set t : ℝ := min (min (μ (x ⇨ (y ⇨ z)) : ℝ) (μ (x ⇨ y) : ℝ)) ((1 - k) / 2)
  have ht0 : 0 < t := lt_of_le_of_lt (μ (x ⇨ z)).2.1 hlt
  have ht1 : t ≤ (1 - k) / 2 := min_le_right _ _
  have hxyz : x ⇨ (y ⇨ z) ∈ levelSet μ t :=
    mem_levelSet_iff.mpr ((min_le_left _ _).trans (min_le_left _ _))
  have hxy : x ⇨ y ∈ levelSet μ t :=
    mem_levelSet_iff.mpr ((min_le_left _ _).trans (min_le_right _ _))
  rcases (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht1 with hemp | hFF
  · simp [hemp] at hxy
  · have hxz := (isFatedFilter_iff_himp_trans hFF.isFilter).mp hFF x y z hxyz hxy
    exact not_lt_of_ge hxz hlt

/-- **Proposition 3.16(2)**: Every $(\in, \in \vee q_k)$-fuzzy fated filter
$\mu$ of $L$ ($k \in [0, 1)$) satisfies
$\mu(x) \ge \min\{\mu((x \to y) \to x), \frac{1 - k}{2}\}$ for all $x, y \in L$. -/
theorem IsInOrQuasiKFuzzyFatedFilter.peirce_min
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (x y : L) :
    min (μ ((x ⇨ y) ⇨ x) : ℝ) ((1 - k) / 2) ≤ (μ x : ℝ) := by
  by_contra! hlt
  set t : ℝ := min (μ ((x ⇨ y) ⇨ x) : ℝ) ((1 - k) / 2)
  have ht0 : 0 < t := lt_of_le_of_lt (μ x).2.1 hlt
  have ht1 : t ≤ (1 - k) / 2 := min_le_right _ _
  have hxyx : (x ⇨ y) ⇨ x ∈ levelSet μ t := mem_levelSet_iff.mpr (min_le_left _ _)
  rcases (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht1 with hemp | hFF
  · simp [hemp] at hxyx
  · have hx := (isFatedFilter_iff_peirce hFF.isFilter).mp hFF x y hxyx
    exact not_lt_of_ge hx hlt

/-- **Proposition 3.16**: Combined inequalities (1) and (2) for an
$(\in, \in \vee q_k)$-fuzzy fated filter $\mu$ of $L$ ($k \in [0, 1)$). -/
theorem IsInOrQuasiKFuzzyFatedFilter.himp_trans_and_peirce
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    (∀ x y z : L,
      min (min (μ (x ⇨ (y ⇨ z)) : ℝ) (μ (x ⇨ y) : ℝ)) ((1 - k) / 2) ≤ (μ (x ⇨ z) : ℝ)) ∧
    (∀ x y : L, min (μ ((x ⇨ y) ⇨ x) : ℝ) ((1 - k) / 2) ≤ (μ x : ℝ)) :=
  ⟨fun x y z ↦ hμ.himp_trans_min hk0 hk1 x y z, fun x y ↦ hμ.peirce_min hk0 hk1 x y⟩

/-- **Corollary 3.17(1)**: Every $(\in, \in \vee q)$-fuzzy fated filter $\mu$
of $L$ satisfies $\mu(x \to z) \ge \min\{\mu(x \to (y \to z)), \mu(x \to y), 0.5\}$. -/
theorem IsInOrQuasiFuzzyFatedFilter.himp_trans_min
    {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiFuzzyFatedFilter μ) (x y z : L) :
    min (min (μ (x ⇨ (y ⇨ z)) : ℝ) (μ (x ⇨ y) : ℝ)) (1 / 2) ≤ (μ (x ⇨ z) : ℝ) := by
  have hμ' : IsInOrQuasiKFuzzyFatedFilter 0 μ := isInOrQuasiFuzzyFatedFilter_iff.mp hμ
  simpa using hμ'.himp_trans_min (by norm_num) (by norm_num) x y z

/-- **Corollary 3.17(2)**: Every $(\in, \in \vee q)$-fuzzy fated filter $\mu$
of $L$ satisfies $\mu(x) \ge \min\{\mu((x \to y) \to x), 0.5\}$. -/
theorem IsInOrQuasiFuzzyFatedFilter.peirce_min
    {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiFuzzyFatedFilter μ) (x y : L) :
    min (μ ((x ⇨ y) ⇨ x) : ℝ) (1 / 2) ≤ (μ x : ℝ) := by
  have hμ' : IsInOrQuasiKFuzzyFatedFilter 0 μ := isInOrQuasiFuzzyFatedFilter_iff.mp hμ
  simpa using hμ'.peirce_min (by norm_num) (by norm_num) x y

/-- **Corollary 3.17**: Combined inequalities (1) and (2) for an
$(\in, \in \vee q)$-fuzzy fated filter $\mu$ of $L$. -/
theorem IsInOrQuasiFuzzyFatedFilter.himp_trans_and_peirce
    {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiFuzzyFatedFilter μ) :
    (∀ x y z : L,
      min (min (μ (x ⇨ (y ⇨ z)) : ℝ) (μ (x ⇨ y) : ℝ)) (1 / 2) ≤ (μ (x ⇨ z) : ℝ)) ∧
    (∀ x y : L, min (μ ((x ⇨ y) ⇨ x) : ℝ) (1 / 2) ≤ (μ x : ℝ)) :=
  ⟨fun x y z ↦ hμ.himp_trans_min x y z, fun x y ↦ hμ.peirce_min x y⟩

end LevelSubsetCharacterizations

section TwoValuedFuzzySubsets

variable {L : Type*}

/-- Two-valued fuzzy subset $\mu : L \to [0, 1]$ taking value $t_1$ on $F \subseteq L$ and
value $t_2$ outside $F$ (Theorem 3.18). -/
noncomputable def twoValuedFuzzySubset (F : Set L) (t₁ t₂ : ℝ)
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    LFuzzySet unitInterval L where
  memGrade x := by
    classical
    exact if x ∈ F then ⟨t₁, ht₁0, ht₁1⟩ else ⟨t₂, ht₂0, ht₂1⟩

@[simp]
lemma twoValuedFuzzySubset_apply_of_mem {F : Set L} {t₁ t₂ : ℝ}
    {ht₁0 : 0 ≤ t₁} {ht₁1 : t₁ ≤ 1} {ht₂0 : 0 ≤ t₂} {ht₂1 : t₂ ≤ 1} {x : L} (hx : x ∈ F) :
    (twoValuedFuzzySubset F t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 x : ℝ) = t₁ := by
  classical
  simp [twoValuedFuzzySubset, hx]

@[simp]
lemma twoValuedFuzzySubset_apply_of_not_mem {F : Set L} {t₁ t₂ : ℝ}
    {ht₁0 : 0 ≤ t₁} {ht₁1 : t₁ ≤ 1} {ht₂0 : 0 ≤ t₂} {ht₂1 : t₂ ≤ 1} {x : L} (hx : x ∉ F) :
    (twoValuedFuzzySubset F t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 x : ℝ) = t₂ := by
  classical
  simp [twoValuedFuzzySubset, hx]

/-- **Theorem 3.18**: If $F$ is a fated filter of $L$, $k \in [0, 1)$,
$t_1 \in [\frac{1 - k}{2}, 1]$, and $t_2 \in (0, \frac{1 - k}{2})$, then the two-valued fuzzy
subset taking $t_1$ on $F$ and $t_2$ outside $F$ is an $(\in, \in \vee q_k)$-fuzzy fated filter
of $L$. -/
theorem isInOrQuasiKFuzzyFatedFilter_twoValuedFuzzySubset [R0Algebra L]
    {F : Set L} (hF : IsFatedFilter F) {k t₁ t₂ : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ht₁_lo : (1 - k) / 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1)
    (ht₂_pos : 0 < t₂) (ht₂_hi : t₂ < (1 - k) / 2) :
    IsInOrQuasiKFuzzyFatedFilter k
      (twoValuedFuzzySubset F t₁ t₂ (by linarith) ht₁_hi ht₂_pos.le (by linarith)) := by
  rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
  intro s _ hs
  set μ := twoValuedFuzzySubset F t₁ t₂ (by linarith) ht₁_hi ht₂_pos.le (by linarith)
  by_cases hst₂ : s ≤ t₂
  · have huniv : levelSet μ s = Set.univ := by
      ext x
      simp only [mem_levelSet_iff, Set.mem_univ, iff_true, μ]
      by_cases hx : x ∈ F
      · rw [twoValuedFuzzySubset_apply_of_mem hx]
        linarith
      · rw [twoValuedFuzzySubset_apply_of_not_mem hx]
        exact hst₂
    rw [huniv]
    exact Or.inr isFatedFilter_univ
  · push Not at hst₂
    have heqF : levelSet μ s = F := by
      ext x
      simp only [mem_levelSet_iff, μ]
      by_cases hx : x ∈ F
      · rw [twoValuedFuzzySubset_apply_of_mem hx]
        exact ⟨fun _ ↦ hx, fun _ ↦ hs.trans ht₁_lo⟩
      · rw [twoValuedFuzzySubset_apply_of_not_mem hx]
        exact ⟨fun h ↦ False.elim (not_lt_of_ge h hst₂), fun h ↦ False.elim (hx h)⟩
    rw [heqF]
    exact Or.inr hF

/-- **Corollary 3.19**: If $F$ is a fated filter of $L$, $t_1 \in [0.5, 1]$,
and $t_2 \in (0, 0.5)$, then the two-valued fuzzy subset taking $t_1$ on $F$ and $t_2$ outside
$F$ is an $(\in, \in \vee q)$-fuzzy fated filter of $L$. -/
theorem isInOrQuasiFuzzyFatedFilter_twoValuedFuzzySubset [R0Algebra L]
    {F : Set L} (hF : IsFatedFilter F) {t₁ t₂ : ℝ}
    (ht₁_lo : 1 / 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1)
    (ht₂_pos : 0 < t₂) (ht₂_hi : t₂ < 1 / 2) :
    IsInOrQuasiFuzzyFatedFilter
      (twoValuedFuzzySubset F t₁ t₂ (by linarith) ht₁_hi ht₂_pos.le (by linarith)) := by
  rw [isInOrQuasiFuzzyFatedFilter_iff]
  exact isInOrQuasiKFuzzyFatedFilter_twoValuedFuzzySubset hF (by norm_num) (by norm_num)
    (by linarith) ht₁_hi ht₂_pos (by linarith)

end TwoValuedFuzzySubsets

section QuasiCoincidenceLevelSets

variable {L : Type*}

/-- Quasi-coincidence level subset $Q(\mu; t) = \{x \in L \mid x_t \, q \, \mu\} =
\{x \in L \mid \mu(x) + t > 1\}$ (lines 669–672). -/
@[expose]
def quasiLevelSet (μ : LFuzzySet unitInterval L) (t : ℝ) : Set L :=
  {x : L | 1 < (μ x : ℝ) + t}

/-- Membership characterization for `quasiLevelSet`. -/
@[simp, grind =]
lemma mem_quasiLevelSet_iff {μ : LFuzzySet unitInterval L} {t : ℝ} {x : L} :
    x ∈ quasiLevelSet μ t ↔ 1 < (μ x : ℝ) + t :=
  Iff.rfl

/-- Combined level subset $[\mu]_t = \{x \in L \mid x_t \, (\in \vee q) \, \mu\} =
\{x \in L \mid \mu(x) \ge t \text{ or } \mu(x) + t > 1\}$ (lines 669–672). -/
@[expose]
def inOrQuasiLevelSet (μ : LFuzzySet unitInterval L) (t : ℝ) : Set L :=
  {x : L | t ≤ (μ x : ℝ) ∨ 1 < (μ x : ℝ) + t}

/-- Membership characterization for `inOrQuasiLevelSet`. -/
@[simp, grind =]
lemma mem_inOrQuasiLevelSet_iff {μ : LFuzzySet unitInterval L} {t : ℝ} {x : L} :
    x ∈ inOrQuasiLevelSet μ t ↔ t ≤ (μ x : ℝ) ∨ 1 < (μ x : ℝ) + t :=
  Iff.rfl

/-- Decomposition $[\mu]_t = U(\mu; t) \cup Q(\mu; t)$ (line 673). -/
lemma inOrQuasiLevelSet_eq_union (μ : LFuzzySet unitInterval L) (t : ℝ) :
    inOrQuasiLevelSet μ t = levelSet μ t ∪ quasiLevelSet μ t :=
  rfl

/-- Generalized quasi-coincidence level subset $Q_k(\mu; t) = \{x \in L \mid x_t \, q_k \, \mu\} =
\{x \in L \mid \mu(x) + t + k > 1\}$ (lines 675–677). -/
@[expose]
def quasiKLevelSet (k : ℝ) (μ : LFuzzySet unitInterval L) (t : ℝ) : Set L :=
  {x : L | 1 < (μ x : ℝ) + t + k}

/-- Membership characterization for `quasiKLevelSet`. -/
@[simp, grind =]
lemma mem_quasiKLevelSet_iff {k : ℝ} {μ : LFuzzySet unitInterval L} {t : ℝ} {x : L} :
    x ∈ quasiKLevelSet k μ t ↔ 1 < (μ x : ℝ) + t + k :=
  Iff.rfl

/-- Combined generalized level subset $[\mu]_t^k = \{x \in L \mid x_t \, (\in \vee q_k) \, \mu\} =
\{x \in L \mid \mu(x) \ge t \text{ or } \mu(x) + t + k > 1\}$ (lines 675–677). -/
@[expose]
def inOrQuasiKLevelSet (k : ℝ) (μ : LFuzzySet unitInterval L) (t : ℝ) : Set L :=
  {x : L | t ≤ (μ x : ℝ) ∨ 1 < (μ x : ℝ) + t + k}

/-- Membership characterization for `inOrQuasiKLevelSet`. -/
@[simp, grind =]
lemma mem_inOrQuasiKLevelSet_iff {k : ℝ} {μ : LFuzzySet unitInterval L} {t : ℝ} {x : L} :
    x ∈ inOrQuasiKLevelSet k μ t ↔ t ≤ (μ x : ℝ) ∨ 1 < (μ x : ℝ) + t + k :=
  Iff.rfl

/-- Decomposition $[\mu]_t^k = U(\mu; t) \cup Q_k(\mu; t)$ (line 678). -/
lemma inOrQuasiKLevelSet_eq_union (k : ℝ) (μ : LFuzzySet unitInterval L) (t : ℝ) :
    inOrQuasiKLevelSet k μ t = levelSet μ t ∪ quasiKLevelSet k μ t :=
  rfl

/-- At $k = 0$, $Q_0(\mu; t) = Q(\mu; t)$ (line 679). -/
@[simp]
lemma quasiKLevelSet_zero (μ : LFuzzySet unitInterval L) (t : ℝ) :
    quasiKLevelSet 0 μ t = quasiLevelSet μ t := by
  ext x
  simp

/-- At $k = 0$, $[\mu]_t^0 = [\mu]_t$ (line 679). -/
@[simp]
lemma inOrQuasiKLevelSet_zero (μ : LFuzzySet unitInterval L) (t : ℝ) :
    inOrQuasiKLevelSet 0 μ t = inOrQuasiLevelSet μ t := by
  ext x
  simp

/-- For $t \le \frac{1 - k}{2}$, $[\mu]_t^k = U(\mu; t)$. -/
lemma inOrQuasiKLevelSet_eq_levelSet_of_le {k : ℝ} (μ : LFuzzySet unitInterval L) {t : ℝ}
    (ht : t ≤ (1 - k) / 2) :
    inOrQuasiKLevelSet k μ t = levelSet μ t := by
  ext x
  simp only [mem_inOrQuasiKLevelSet_iff, mem_levelSet_iff, or_iff_left_iff_imp]
  intro hq
  linarith

/-- For $t > \frac{1 - k}{2}$, $[\mu]_t^k = Q_k(\mu; t)$. -/
lemma inOrQuasiKLevelSet_eq_quasiKLevelSet_of_lt {k : ℝ} (μ : LFuzzySet unitInterval L) {t : ℝ}
    (ht : (1 - k) / 2 < t) :
    inOrQuasiKLevelSet k μ t = quasiKLevelSet k μ t := by
  ext x
  simp only [mem_inOrQuasiKLevelSet_iff, mem_quasiKLevelSet_iff, or_iff_right_iff_imp]
  intro hm
  linarith

/-- **Theorem 3.20**: If $\mu$ is an $(\in, \in \vee q_k)$-fuzzy fated
filter of $L$ ($k \in [0, 1)$), then for every $t \in (\frac{1 - k}{2}, 1]$, $Q_k(\mu; t)$ is
either empty or a fated filter of $L$. -/
theorem IsInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) {t : ℝ} (ht0 : (1 - k) / 2 < t) (_ht1 : t ≤ 1) :
    quasiKLevelSet k μ t = ∅ ∨ IsFatedFilter (quasiKLevelSet k μ t) := by
  obtain ⟨h1, h2⟩ := (isInOrQuasiKFuzzyFatedFilter_iff_min hk0 hk1).mp hμ
  rcases Set.eq_empty_or_nonempty (quasiKLevelSet k μ t) with hemp | ⟨x₀, hx₀⟩
  · exact Or.inl hemp
  · right
    rw [isFatedFilter_iff]
    refine ⟨?_, fun x y a ha himp ↦ ?_⟩
    · rw [mem_quasiKLevelSet_iff] at hx₀ ⊢
      rcases le_total (μ x₀ : ℝ) ((1 - k) / 2) with hle | hge
      · have h' := h1 x₀
        rw [min_eq_left hle] at h'
        linarith
      · have h' := h1 x₀
        rw [min_eq_right hge] at h'
        linarith
    · rw [mem_quasiKLevelSet_iff] at ha himp ⊢
      set m : ℝ := min (μ (a ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (μ a : ℝ)
      have hm_gt : 1 - t - k < m := lt_min (by linarith) (by linarith)
      rcases le_total m ((1 - k) / 2) with hle | hge
      · have h' := h2 x a y
        change min m ((1 - k) / 2) ≤ (μ x : ℝ) at h'
        rw [min_eq_left hle] at h'
        linarith
      · have h' := h2 x a y
        change min m ((1 - k) / 2) ≤ (μ x : ℝ) at h'
        rw [min_eq_right hge] at h'
        linarith

/-- **Corollary 3.21**: If $\mu$ is an $(\in, \in \vee q)$-fuzzy fated
filter of $L$, then for every $t \in (0.5, 1]$, $Q(\mu; t)$ is either empty or a fated filter
of $L$. -/
theorem IsInOrQuasiFuzzyFatedFilter.quasiLevelSet_eq_empty_or_isFatedFilter [R0Algebra L]
    {μ : LFuzzySet unitInterval L} (hμ : IsInOrQuasiFuzzyFatedFilter μ)
    {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 1) :
    quasiLevelSet μ t = ∅ ∨ IsFatedFilter (quasiLevelSet μ t) := by
  have hμ' : IsInOrQuasiKFuzzyFatedFilter 0 μ := isInOrQuasiFuzzyFatedFilter_iff.mp hμ
  rw [← quasiKLevelSet_zero]
  exact hμ'.quasiKLevelSet_eq_empty_or_isFatedFilter (by norm_num) (by norm_num) (by linarith) ht1

/-- **Corollary 3.22**: If $\mu$ is a strong $(\in, \in \vee q_k)$-fuzzy
fated filter of $L$ ($k \in [0, 1)$), then for every $t \in (\frac{1 - k}{2}, 1]$,
$Q_k(\mu; t)$ is either empty or a fated filter of $L$. -/
theorem IsStrongInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hμ : IsStrongInOrQuasiKFuzzyFatedFilter k μ)
    (hk0 : 0 ≤ k) (hk1 : k < 1) {t : ℝ} (ht0 : (1 - k) / 2 < t) (ht1 : t ≤ 1) :
    quasiKLevelSet k μ t = ∅ ∨ IsFatedFilter (quasiKLevelSet k μ t) :=
  hμ.isInOrQuasiKFuzzyFatedFilter.quasiKLevelSet_eq_empty_or_isFatedFilter hk0 hk1 ht0 ht1

/-- **Theorem 3.24**: For $k \in [0, 1)$, a fuzzy subset $\mu$ of $L$ is
an $(\in, \in \vee q_k)$-fuzzy fated filter of $L$ if and only if for every $t \in (0, 1]$, the
$(\in \vee q_k)$-level subset $[\mu]_t^k$ is either empty or a fated filter of $L$. -/
theorem isInOrQuasiKFuzzyFatedFilter_iff_inOrQuasiKLevelSet [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    IsInOrQuasiKFuzzyFatedFilter k μ ↔
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        inOrQuasiKLevelSet k μ t = ∅ ∨ IsFatedFilter (inOrQuasiKLevelSet k μ t) := by
  refine ⟨fun hμ t ht0 ht1 ↦ ?_, fun hlev ↦ ?_⟩
  · rcases le_or_gt t ((1 - k) / 2) with hle | hgt
    · rw [inOrQuasiKLevelSet_eq_levelSet_of_le μ hle]
      exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 hle
    · rw [inOrQuasiKLevelSet_eq_quasiKLevelSet_of_lt μ hgt]
      exact hμ.quasiKLevelSet_eq_empty_or_isFatedFilter hk0 hk1 hgt ht1
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro t ht0 htle
    have ht1 : t ≤ 1 := by linarith
    rw [← inOrQuasiKLevelSet_eq_levelSet_of_le μ htle]
    exact hlev t ht0 ht1

/-- **Corollary 3.25**: A fuzzy subset $\mu$ of $L$ is an
$(\in, \in \vee q)$-fuzzy fated filter of $L$ if and only if for every $t \in (0, 1]$,
$[\mu]_t$ is either empty or a fated filter of $L$. -/
theorem isInOrQuasiFuzzyFatedFilter_iff_inOrQuasiLevelSet [R0Algebra L]
    {μ : LFuzzySet unitInterval L} :
    IsInOrQuasiFuzzyFatedFilter μ ↔
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        inOrQuasiLevelSet μ t = ∅ ∨ IsFatedFilter (inOrQuasiLevelSet μ t) := by
  rw [isInOrQuasiFuzzyFatedFilter_iff,
    isInOrQuasiKFuzzyFatedFilter_iff_inOrQuasiKLevelSet (by norm_num) (by norm_num)]
  simp

end QuasiCoincidenceLevelSets

end Papers.arxiv_1507_01448
