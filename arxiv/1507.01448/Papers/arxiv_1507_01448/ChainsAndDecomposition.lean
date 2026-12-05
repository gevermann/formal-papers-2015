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

public import Papers.arxiv_1507_01448.Characterizations

/-!
# Chains and Decomposition of $(\in, \in \vee q_k)$-Fuzzy Fated Filters

This module formalizes Theorems 3.26, 3.28, and 3.30 together with Corollaries 3.27 and 3.29 of
Section 3 of Jun, Kavikumar, and Akram (`arXiv:1507.01448v1`) under standard Lean axioms:

1. Construction of an $(\in, \in \vee q_k)$-fuzzy fated filter whose nonempty level subsets
   realize a given finite strictly increasing chain of fated filters
   $F_0 \subset F_1 \subset \cdots \subset F_n = L$ with $U(\mu; \frac{1 - k}{2}) = F_0$
   (Theorem 3.26, `exists_isInOrQuasiKFuzzyFatedFilter_of_chain`) and the specialization $k = 0$
   (Corollary 3.27, `exists_isInOrQuasiFuzzyFatedFilter_of_chain`).
2. Supremum construction `sSupChainFuzzySubset` from a decreasing family of fated filters indexed
   by $\Lambda \subseteq (0, \frac{1 - k}{2}]$ covering $L$ (Theorem 3.28,
   `isInOrQuasiKFuzzyFatedFilter_sSup_chain`) and the specialization $k = 0$ (Corollary 3.29,
   `isInOrQuasiFuzzyFatedFilter_sSup_chain`).
3. Proper fuzzy subsets (`IsProperFuzzySubset`), equivalence of fuzzy subsets by level families
   (`AreEquivalentFuzzySubsets`), and decomposition of an $(\in, \in \vee q_k)$-fuzzy fated
   filter with at least two positive sub-threshold values into the union of two proper
   non-equivalent $(\in, \in \vee q_k)$-fuzzy fated filters (Theorem 3.30,
   `exists_proper_nonEquivalent_union_eq`), together with a sharp two-element counterexample
   (`not_exists_proper_nonEquivalent_union_eq_bool`) showing why assuming two distinct positive
   grades is necessary in general over all $R_0$-algebras.

## Main declarations

- `Papers.arxiv_1507_01448.exists_isInOrQuasiKFuzzyFatedFilter_of_chain`,
  `Papers.arxiv_1507_01448.exists_isInOrQuasiFuzzyFatedFilter_of_chain`:
  Theorem 3.26 and Corollary 3.27.
- `Papers.arxiv_1507_01448.sSupChainFuzzySubset`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_sSup_chain`,
  `Papers.arxiv_1507_01448.isInOrQuasiFuzzyFatedFilter_sSup_chain`:
  Theorem 3.28 and Corollary 3.29.
- `Papers.arxiv_1507_01448.IsProperFuzzySubset`,
  `Papers.arxiv_1507_01448.AreEquivalentFuzzySubsets`,
  `Papers.arxiv_1507_01448.exists_proper_nonEquivalent_union_eq`,
  `Papers.arxiv_1507_01448.not_exists_proper_nonEquivalent_union_eq_bool`:
  Definitions on lines 959–962, Theorem 3.30, and sharpness on `Bool`.

## Source correspondence

Compiled source `mysample.tex` (`arXiv:1507.01448v1`, lines 863–1007):
- Theorem 3.26: `exists_isInOrQuasiKFuzzyFatedFilter_of_chain`.
- Corollary 3.27: `exists_isInOrQuasiFuzzyFatedFilter_of_chain`.
- Theorem 3.28: `sSupChainFuzzySubset`, `isInOrQuasiKFuzzyFatedFilter_sSup_chain`.
- Corollary 3.29: `isInOrQuasiFuzzyFatedFilter_sSup_chain`.
- Lines 959–962: `IsProperFuzzySubset`, `AreEquivalentFuzzySubsets`.
- Theorem 3.30: `exists_proper_nonEquivalent_union_eq`,
  `not_exists_proper_nonEquivalent_union_eq_bool`.
-/

public section

namespace Papers.arxiv_1507_01448

open FuzzySet

section FiniteChainConstruction

variable {L : Type*}

private noncomputable def chainGrade (k : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  ((1 - k) / 2) * ((n + 1 - (i : ℝ)) / (n + 1 : ℝ))

private lemma chainGrade_pos {k : ℝ} (hk1 : k < 1) (n : ℕ) (i : Fin (n + 1)) :
    0 < chainGrade k n i := by
  unfold chainGrade
  have hk : 0 < (1 - k) / 2 := by linarith
  have hi : (i : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
  have hnum : 0 < (n : ℝ) + 1 - (i : ℝ) := by linarith
  have hden : 0 < (n : ℝ) + 1 := by positivity
  exact mul_pos hk (div_pos hnum hden)

private lemma chainGrade_le_half {k : ℝ} (hk1 : k < 1) (n : ℕ) (i : Fin (n + 1)) :
    chainGrade k n i ≤ (1 - k) / 2 := by
  unfold chainGrade
  have hk : 0 < (1 - k) / 2 := by linarith
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hdiv : ((n : ℝ) + 1 - (i : ℝ)) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  calc
    ((1 - k) / 2) * (((n : ℝ) + 1 - (i : ℝ)) / ((n : ℝ) + 1)) ≤ ((1 - k) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hdiv hk.le
    _ = (1 - k) / 2 := mul_one _

private lemma chainGrade_le_one {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (n : ℕ) (i : Fin (n + 1)) :
    chainGrade k n i ≤ 1 := by
  have h1 := chainGrade_le_half hk1 n i
  linarith

private lemma chainGrade_zero (k : ℝ) (n : ℕ) :
    chainGrade k n 0 = (1 - k) / 2 := by
  unfold chainGrade
  have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [div_self hden]

private lemma chainGrade_strictAnti {k : ℝ} (hk1 : k < 1) (n : ℕ) :
    StrictAnti (chainGrade k n) := by
  intro i j hij
  unfold chainGrade
  have hk : 0 < (1 - k) / 2 := by linarith
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  apply mul_lt_mul_of_pos_left _ hk
  exact div_lt_div_of_pos_right (by linarith) hden

private noncomputable def chainFuzzySubset {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ}
    (F : Fin (n + 1) → Set L) (htop : F (Fin.last n) = Set.univ) :
    LFuzzySet unitInterval L where
  memGrade x := by
    classical
    let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ x ∈ F i)
    have hS : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, htop.symm ▸ Set.mem_univ x⟩⟩
    exact ⟨chainGrade k n (S.min' hS),
      (chainGrade_pos hk1 n _).le, chainGrade_le_one hk0 hk1 n _⟩

private lemma mem_levelSet_chainFuzzySubset_iff {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ}
    {F : Fin (n + 1) → Set L} (htop : F (Fin.last n) = Set.univ)
    (s : ℝ) (x : L) :
    x ∈ levelSet (chainFuzzySubset hk0 hk1 F htop) s ↔
      ∃ i : Fin (n + 1), s ≤ chainGrade k n i ∧ x ∈ F i := by
  classical
  set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ x ∈ F i)
  have hS : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, htop.symm ▸ Set.mem_univ x⟩⟩
  have hval : (chainFuzzySubset hk0 hk1 F htop x : ℝ) = chainGrade k n (S.min' hS) := by
    simp [chainFuzzySubset, S]
  rw [mem_levelSet_iff, hval]
  refine ⟨fun hs ↦ ⟨S.min' hS, hs, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩, ?_⟩
  rintro ⟨i, hsi, hxi⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
  have hmin : S.min' hS ≤ i := Finset.min'_le S i hiS
  exact hsi.trans ((chainGrade_strictAnti hk1 n).antitone hmin)

private lemma levelSet_chainFuzzySubset_of_gt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ}
    {F : Fin (n + 1) → Set L} (htop : F (Fin.last n) = Set.univ)
    {s : ℝ} (hs : (1 - k) / 2 < s) :
    levelSet (chainFuzzySubset hk0 hk1 F htop) s = ∅ := by
  ext x
  simp only [mem_levelSet_chainFuzzySubset_iff hk0 hk1 htop, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro i hsi _
  exact not_lt_of_ge (hsi.trans (chainGrade_le_half hk1 n i)) hs

private lemma levelSet_chainFuzzySubset_of_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ}
    {F : Fin (n + 1) → Set L} (hmono : StrictMono F) (htop : F (Fin.last n) = Set.univ)
    {s : ℝ} (hs : s ≤ (1 - k) / 2) :
    ∃ i₀ : Fin (n + 1), levelSet (chainFuzzySubset hk0 hk1 F htop) s = F i₀ := by
  classical
  let T : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ s ≤ chainGrade k n i)
  have hT : T.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [chainGrade_zero]; exact hs⟩⟩
  refine ⟨T.max' hT, ?_⟩
  ext x
  rw [mem_levelSet_chainFuzzySubset_iff hk0 hk1 htop]
  refine ⟨?_, fun hx ↦ ⟨T.max' hT, (Finset.mem_filter.mp (Finset.max'_mem T hT)).2, hx⟩⟩
  rintro ⟨i, hsi, hxi⟩
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩
  exact hmono.monotone (Finset.le_max' T i hiT) hxi

private lemma levelSet_chainFuzzySubset_at {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ}
    {F : Fin (n + 1) → Set L} (hmono : StrictMono F) (htop : F (Fin.last n) = Set.univ)
    (i : Fin (n + 1)) :
    levelSet (chainFuzzySubset hk0 hk1 F htop) (chainGrade k n i) = F i := by
  ext x
  rw [mem_levelSet_chainFuzzySubset_iff hk0 hk1 htop]
  refine ⟨?_, fun hx ↦ ⟨i, le_rfl, hx⟩⟩
  rintro ⟨j, hji, hxj⟩
  have hjle : j ≤ i := not_lt.mp fun hij ↦
    not_lt_of_ge hji ((chainGrade_strictAnti hk1 n) hij)
  exact hmono.monotone hjle hxj

/-- **Theorem 3.26**: Given $k \in [0, 1)$ and a strictly increasing chain
of fated filters $F_0 \subset F_1 \subset \cdots \subset F_n = L$, there exists an
$(\in, \in \vee q_k)$-fuzzy fated filter $\mu$ of $L$ with $U(\mu; \frac{1 - k}{2}) = F_0$ whose
nonempty level subsets $U(\mu; t)$ ($t \in (0, 1]$) are precisely the members of the chain. -/
theorem exists_isInOrQuasiKFuzzyFatedFilter_of_chain [R0Algebra L]
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {n : ℕ} {F : Fin (n + 1) → Set L}
    (hFF : ∀ i : Fin (n + 1), IsFatedFilter (F i))
    (hmono : StrictMono F) (htop : F (Fin.last n) = Set.univ) :
    ∃ μ : LFuzzySet unitInterval L,
      IsInOrQuasiKFuzzyFatedFilter k μ ∧
      levelSet μ ((1 - k) / 2) = F 0 ∧
      {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (levelSet μ t).Nonempty ∧ levelSet μ t = S} =
        Set.range F := by
  refine ⟨chainFuzzySubset hk0 hk1 F htop, ?_, ?_, ?_⟩
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro s _ hs
    obtain ⟨i₀, hi₀⟩ := levelSet_chainFuzzySubset_of_le hk0 hk1 hmono htop hs
    rw [hi₀]
    exact Or.inr (hFF i₀)
  · rw [← chainGrade_zero k n]
    exact levelSet_chainFuzzySubset_at hk0 hk1 hmono htop 0
  · ext S
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, _, _, hne, rfl⟩
      rcases le_or_gt s ((1 - k) / 2) with hs | hs
      · obtain ⟨i₀, hi₀⟩ := levelSet_chainFuzzySubset_of_le hk0 hk1 hmono htop hs
        exact ⟨i₀, hi₀.symm⟩
      · rw [levelSet_chainFuzzySubset_of_gt hk0 hk1 htop hs] at hne
        exact False.elim (Set.not_nonempty_empty hne)
    · rintro ⟨i, rfl⟩
      refine ⟨chainGrade k n i, chainGrade_pos hk1 n i, chainGrade_le_one hk0 hk1 n i, ?_,
        levelSet_chainFuzzySubset_at hk0 hk1 hmono htop i⟩
      rw [levelSet_chainFuzzySubset_at hk0 hk1 hmono htop i]
      exact ⟨⊤, (hFF i).top_mem⟩

/-- **Corollary 3.27**: Given a strictly increasing chain of fated filters
$F_0 \subset F_1 \subset \cdots \subset F_n = L$, there exists an $(\in, \in \vee q)$-fuzzy fated
filter $\mu$ of $L$ with $U(\mu; 0.5) = F_0$ whose nonempty level subsets $U(\mu; t)$
($t \in (0, 1]$) are precisely the members of the chain. -/
theorem exists_isInOrQuasiFuzzyFatedFilter_of_chain [R0Algebra L]
    {n : ℕ} {F : Fin (n + 1) → Set L}
    (hFF : ∀ i : Fin (n + 1), IsFatedFilter (F i))
    (hmono : StrictMono F) (htop : F (Fin.last n) = Set.univ) :
    ∃ μ : LFuzzySet unitInterval L,
      IsInOrQuasiFuzzyFatedFilter μ ∧
      levelSet μ (1 / 2) = F 0 ∧
      {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (levelSet μ t).Nonempty ∧ levelSet μ t = S} =
        Set.range F := by
  obtain ⟨μ, hμ, h0, hrange⟩ :=
    exists_isInOrQuasiKFuzzyFatedFilter_of_chain (k := 0) le_rfl zero_lt_one hFF hmono htop
  refine ⟨μ, isInOrQuasiFuzzyFatedFilter_iff.mpr hμ, ?_, hrange⟩
  simpa using h0

end FiniteChainConstruction

section SupremumChainConstruction

variable {L : Type*}

/-- Fuzzy subset $\mu(x) = \sup \{t \in \Lambda \mid x \in F_t\}$ induced by an indexed family
of subsets $\{F_t \mid t \in \Lambda\}$ with $\Lambda \subseteq [0, 1]$ (Theorem 3.28). -/
@[expose]
noncomputable def sSupChainFuzzySubset (Λ : Set ℝ) (hΛ : Λ ⊆ Set.Icc 0 1) (F : Λ → Set L) :
    LFuzzySet unitInterval L where
  memGrade x :=
    ⟨sSup {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩},
      Real.sSup_nonneg fun _ ⟨h, _⟩ ↦ (hΛ h).1,
      by
        by_cases hne : {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩}.Nonempty
        · exact csSup_le hne fun _ ⟨h, _⟩ ↦ (hΛ h).2
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
          exact zero_le_one⟩

/-- Evaluation of `sSupChainFuzzySubset` at an element $x \in L$. -/
@[simp, grind =]
lemma sSupChainFuzzySubset_apply (Λ : Set ℝ) (hΛ : Λ ⊆ Set.Icc 0 1) (F : Λ → Set L) (x : L) :
    (sSupChainFuzzySubset Λ hΛ F x : ℝ) = sSup {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩} :=
  rfl

/-- **Theorem 3.28**: Let $\{F_t \mid t \in \Lambda\}$ with
$\Lambda \subseteq (0, \frac{1 - k}{2}]$ ($k \in [0, 1)$) be a family of fated filters of $L$
such that $\bigcup_{t \in \Lambda} F_t = L$ and $s < t \iff F_t \subset F_s$ for all
$s, t \in \Lambda$. Then $\mu(x) = \sup\{t \in \Lambda \mid x \in F_t\}$ is an
$(\in, \in \vee q_k)$-fuzzy fated filter of $L$. -/
theorem isInOrQuasiKFuzzyFatedFilter_sSup_chain [R0Algebra L]
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {Λ : Set ℝ} (hΛ : Λ ⊆ Set.Ioc 0 ((1 - k) / 2))
    {F : Λ → Set L} (hFF : ∀ t : Λ, IsFatedFilter (F t))
    (hunion : (⋃ t : Λ, F t) = Set.univ)
    (hanti : ∀ s t : Λ, (s : ℝ) < (t : ℝ) ↔ F t ⊂ F s) :
    IsInOrQuasiKFuzzyFatedFilter k
      (sSupChainFuzzySubset Λ (fun _ ht ↦ ⟨(hΛ ht).1.le, by have := (hΛ ht).2; linarith⟩) F) := by
  have hΛ' : Λ ⊆ Set.Icc 0 1 := fun _ ht ↦ ⟨(hΛ ht).1.le, by have := (hΛ ht).2; linarith⟩
  have hsub : ∀ s t : Λ, (s : ℝ) ≤ (t : ℝ) → F t ⊆ F s := by
    intro s t hst
    rcases eq_or_lt_of_le hst with heq | hlt
    · obtain rfl := Subtype.ext heq
      exact Set.Subset.refl _
    · exact ((hanti s t).mp hlt).subset
  have hSx_ne : ∀ x : L, {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩}.Nonempty := by
    intro x
    have hx : x ∈ ⋃ t : Λ, F t := hunion.symm ▸ Set.mem_univ x
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    exact ⟨t.1, t.2, hxt⟩
  have hSx_bdd : ∀ x : L, BddAbove {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩} :=
    fun _ ↦ ⟨1, fun _ ⟨h, _⟩ ↦ (hΛ' h).2⟩
  rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
  intro t ht0 _
  set A : Set ℝ := {s : ℝ | ∃ h : s ∈ Λ, s < t}
  have hA_bdd : BddAbove A := ⟨t, fun _ ⟨_, hst⟩ ↦ hst.le⟩
  by_cases ht_eq : t = sSup A
  · have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [Set.not_nonempty_iff_eq_empty.mp hA_empty, Real.sSup_empty] at ht_eq
      linarith
    have hlev :
        levelSet (sSupChainFuzzySubset Λ hΛ' F) t = ⋂ (s : Λ) (_ : (s : ℝ) < t), F s := by
      ext x
      simp only [mem_levelSet_iff, sSupChainFuzzySubset_apply, Set.mem_iInter]
      refine ⟨fun hx s hst ↦ ?_, fun hx ↦ ?_⟩
      · by_contra hxs
        have hle : sSup {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩} ≤ (s : ℝ) := by
          refine csSup_le (hSx_ne x) ?_
          rintro r ⟨hr, hxr⟩
          by_contra hsr
          push Not at hsr
          exact hxs (hsub s ⟨r, hr⟩ hsr.le hxr)
        linarith
      · rw [ht_eq]
        refine csSup_le_csSup (hSx_bdd x) hA_ne ?_
        rintro s ⟨hs, hst⟩
        exact ⟨hs, hx ⟨s, hs⟩ hst⟩
    rw [hlev]
    exact Or.inr (isFatedFilter_iInter fun s ↦ isFatedFilter_iInter fun _ ↦ hFF s)
  · have hsup_le : sSup A ≤ t := by
      by_cases hA_ne : A.Nonempty
      · exact csSup_le hA_ne fun _ ⟨_, hst⟩ ↦ hst.le
      · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne, Real.sSup_empty]
        exact ht0.le
    have hsup_lt : sSup A < t := lt_of_le_of_ne hsup_le (Ne.symm ht_eq)
    have hlev :
        levelSet (sSupChainFuzzySubset Λ hΛ' F) t = ⋃ (s : Λ) (_ : t ≤ (s : ℝ)), F s := by
      ext x
      simp only [mem_levelSet_iff, sSupChainFuzzySubset_apply, Set.mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_contra hall
        push Not at hall
        set m : ℝ := max (sSup A) 0
        have hm_lt : m < t := max_lt hsup_lt ht0
        have hle : sSup {r : ℝ | ∃ h : r ∈ Λ, x ∈ F ⟨r, h⟩} ≤ m := by
          refine csSup_le (hSx_ne x) ?_
          rintro r ⟨hr, hxr⟩
          have hrt : r < t := lt_of_not_ge fun htr ↦ hall ⟨r, hr⟩ htr hxr
          exact (le_csSup hA_bdd ⟨hr, hrt⟩).trans (le_max_left _ _)
        linarith
      · rintro ⟨s, hts, hxs⟩
        exact hts.trans (le_csSup (hSx_bdd x) ⟨s.2, hxs⟩)
    rw [hlev]
    let I := {s : Λ // t ≤ (s : ℝ)}
    have hunion_eq : (⋃ (s : Λ) (_ : t ≤ (s : ℝ)), F s) = ⋃ i : I, F i.1 := by
      ext x
      simp [I]
    rw [hunion_eq]
    by_cases hI : Nonempty I
    · refine Or.inr (isFatedFilter_iUnion_of_directed (fun i ↦ hFF i.1) fun i j ↦ ?_)
      by_cases hij : (i.1 : ℝ) ≤ (j.1 : ℝ)
      · exact ⟨i, Set.Subset.refl _, hsub i.1 j.1 hij⟩
      · push Not at hij
        exact ⟨j, hsub j.1 i.1 hij.le, Set.Subset.refl _⟩
    · have hemp : (⋃ i : I, F i.1) = ∅ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i
        exact False.elim (hI ⟨i⟩)
      exact Or.inl hemp

/-- **Corollary 3.29**: Let $\{F_t \mid t \in \Lambda\}$ with
$\Lambda \subseteq (0, 0.5]$ be a family of fated filters of $L$ such that
$\bigcup_{t \in \Lambda} F_t = L$ and $s < t \iff F_t \subset F_s$ for all $s, t \in \Lambda$.
Then $\mu(x) = \sup\{t \in \Lambda \mid x \in F_t\}$ is an $(\in, \in \vee q)$-fuzzy fated filter
of $L$. -/
theorem isInOrQuasiFuzzyFatedFilter_sSup_chain [R0Algebra L]
    {Λ : Set ℝ} (hΛ : Λ ⊆ Set.Ioc 0 (1 / 2))
    {F : Λ → Set L} (hFF : ∀ t : Λ, IsFatedFilter (F t))
    (hunion : (⋃ t : Λ, F t) = Set.univ)
    (hanti : ∀ s t : Λ, (s : ℝ) < (t : ℝ) ↔ F t ⊂ F s) :
    IsInOrQuasiFuzzyFatedFilter
      (sSupChainFuzzySubset Λ (fun _ ht ↦ ⟨(hΛ ht).1.le, by have := (hΛ ht).2; linarith⟩) F) := by
  rw [isInOrQuasiFuzzyFatedFilter_iff]
  exact isInOrQuasiKFuzzyFatedFilter_sSup_chain (k := 0) le_rfl zero_lt_one
    (fun r hr ↦ ⟨(hΛ hr).1, by have := (hΛ hr).2; linarith⟩) hFF hunion hanti

end SupremumChainConstruction

section Decomposition

variable {L : Type*}

/-- A fuzzy subset $\mu$ of $L$ is **proper** if $\mathrm{Im}(\mu)$ has at least two
elements (lines 959–960). -/
def IsProperFuzzySubset (μ : LFuzzySet unitInterval L) : Prop :=
  (Set.range (fun x : L ↦ (μ x : ℝ))).Nontrivial

/-- Definitional unfolding of `IsProperFuzzySubset`. -/
@[simp, grind =]
lemma isProperFuzzySubset_iff {μ : LFuzzySet unitInterval L} :
    IsProperFuzzySubset μ ↔ (Set.range (fun x : L ↦ (μ x : ℝ))).Nontrivial :=
  Iff.rfl

/-- Two fuzzy subsets $\mu$ and $\nu$ of $L$ are **equivalent** if they have the same family of
level subsets $U(\mu; t)$ for $t \in (0, 1]$ (lines 960–962). -/
def AreEquivalentFuzzySubsets (μ ν : LFuzzySet unitInterval L) : Prop :=
  {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet μ t = S} =
    {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet ν t = S}

/-- Definitional unfolding of `AreEquivalentFuzzySubsets`. -/
@[simp, grind =]
lemma areEquivalentFuzzySubsets_iff {μ ν : LFuzzySet unitInterval L} :
    AreEquivalentFuzzySubsets μ ν ↔
      {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet μ t = S} =
        {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet ν t = S} :=
  Iff.rfl

private lemma isFatedFilter_strictUpper [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : IsInOrQuasiKFuzzyFatedFilter k μ) {r : ℝ} (hr : r < (1 - k) / 2)
    (hne : ∃ x₀ : L, r < (μ x₀ : ℝ)) :
    IsFatedFilter {x : L | r < (μ x : ℝ)} := by
  obtain ⟨h1, h2⟩ := (isInOrQuasiKFuzzyFatedFilter_iff_min hk0 hk1).mp hμ
  obtain ⟨x₀, hx₀⟩ := hne
  rw [isFatedFilter_iff]
  refine ⟨?_, fun x y a ha himp ↦ ?_⟩
  · exact (lt_min hx₀ hr).trans_le (h1 x₀)
  · exact (lt_min (lt_min himp ha) hr).trans_le (h2 x a y)

private lemma exists_decomposition_of_exists_gt [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    {x₁ x₂ x₀ : L} (hab : (μ x₂ : ℝ) < (μ x₁ : ℝ))
    (ha_lt : (μ x₁ : ℝ) < (1 - k) / 2) (hx₀ : (μ x₁ : ℝ) < (μ x₀ : ℝ)) :
    ∃ ν γ : LFuzzySet unitInterval L,
      IsInOrQuasiKFuzzyFatedFilter k ν ∧
      IsInOrQuasiKFuzzyFatedFilter k γ ∧
      IsProperFuzzySubset ν ∧
      IsProperFuzzySubset γ ∧
      ¬ AreEquivalentFuzzySubsets ν γ ∧
      ν ⊔ γ = μ := by
  classical
  set a : ℝ := (μ x₁ : ℝ)
  set b : ℝ := (μ x₂ : ℝ)
  have hb0 : 0 ≤ b := (μ x₂).2.1
  have ha0 : 0 < a := hb0.trans_lt hab
  let ν : LFuzzySet unitInterval L :=
    ⟨fun x ↦ ⟨min (μ x : ℝ) a, le_min (μ x).2.1 ha0.le, (min_le_left _ _).trans (μ x).2.2⟩⟩
  let γ : LFuzzySet unitInterval L :=
    ⟨fun x ↦ if a < (μ x : ℝ) then μ x else
      ⟨min (μ x : ℝ) b, le_min (μ x).2.1 hb0, (min_le_left _ _).trans (μ x).2.2⟩⟩
  refine ⟨ν, γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro t ht0 ht
    rcases le_or_gt t a with hta | hat
    · have hlev : levelSet ν t = levelSet μ t := by
        ext x
        simp only [mem_levelSet_iff, ν, le_min_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hta⟩⟩
      rw [hlev]
      exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht
    · have hemp : levelSet ν t = ∅ := by
        ext x
        simp only [mem_levelSet_iff, ν, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt ((min_le_right _ _).trans_lt hat)
      exact Or.inl hemp
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro t ht0 ht
    rcases lt_or_ge a t with hat | hta
    · have hlev : levelSet γ t = levelSet μ t := by
        ext x
        simp only [mem_levelSet_iff, γ]
        by_cases hx : a < (μ x : ℝ)
        · simp [hx]
        · simp only [hx, ↓reduceIte, le_min_iff]
          have hxt : ¬ (t ≤ (μ x : ℝ)) := not_le_of_gt (lt_of_le_of_lt (not_lt.mp hx) hat)
          exact ⟨fun h ↦ False.elim (hxt h.1), fun h ↦ False.elim (hxt h)⟩
      rw [hlev]
      exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht
    · rcases le_or_gt t b with htb | hbt
      · have hlev : levelSet γ t = levelSet μ t := by
          ext x
          simp only [mem_levelSet_iff, γ]
          by_cases hx : a < (μ x : ℝ)
          · simp only [hx, ↓reduceIte]
          · simp only [hx, ↓reduceIte, le_min_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htb⟩⟩
        rw [hlev]
        exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht
      · have hlev : levelSet γ t = {x : L | a < (μ x : ℝ)} := by
          ext x
          simp only [mem_levelSet_iff, γ, Set.mem_ofPred_eq]
          by_cases hx : a < (μ x : ℝ)
          · simp only [hx, ↓reduceIte, iff_true]
            exact hta.trans hx.le
          · simp only [hx, ↓reduceIte, le_min_iff, iff_false]
            exact fun h ↦ not_lt_of_ge h.2 hbt
        rw [hlev]
        exact Or.inr (isFatedFilter_strictUpper hk0 hk1 hμ ha_lt ⟨x₀, hx₀⟩)
  · refine ⟨a, ⟨x₁, by simp [ν, a]⟩, b, ⟨x₂, by simp [ν, a, b, hab.le]⟩, hab.ne'⟩
  · refine ⟨(μ x₀ : ℝ), ⟨x₀, by simp [γ, hx₀]⟩, b, ?_, ?_⟩
    · refine ⟨x₂, ?_⟩
      have hna : ¬ (a < b) := not_lt_of_ge hab.le
      simp [γ, a, b, hna]
    · exact ne_of_gt (hab.trans hx₀)
  · intro heq
    rw [areEquivalentFuzzySubsets_iff] at heq
    set t₀ : ℝ := (μ x₀ : ℝ)
    have ht₀0 : 0 < t₀ := ha0.trans hx₀
    have ht₀1 : t₀ ≤ 1 := (μ x₀).2.2
    have hmem : levelSet γ t₀ ∈ {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet ν t = S} := by
      rw [heq]
      exact ⟨t₀, ht₀0, ht₀1, rfl⟩
    obtain ⟨t, _, _, ht_eq⟩ := hmem
    have hx₀_in : x₀ ∈ levelSet γ t₀ := by
      simp [mem_levelSet_iff, γ, hx₀, t₀]
    rw [← ht_eq] at hx₀_in
    have hta : t ≤ a := by
      simp only [mem_levelSet_iff, ν, le_min_iff] at hx₀_in
      exact hx₀_in.2
    have hx₁_in : x₁ ∈ levelSet ν t := by
      simp [mem_levelSet_iff, ν, a, hta]
    rw [ht_eq] at hx₁_in
    have hna : ¬ (a < a) := lt_irrefl a
    simp only [mem_levelSet_iff, γ, a, hna, ↓reduceIte, le_min_iff] at hx₁_in
    exact not_lt_of_ge hx₁_in.2 (hab.trans hx₀)
  · ext x
    change max (ν x : ℝ) (γ x : ℝ) = (μ x : ℝ)
    by_cases hx : a < (μ x : ℝ)
    · simp only [ν, γ, hx, ↓reduceIte]
      exact max_eq_right (min_le_left _ _)
    · simp only [ν, γ, hx, ↓reduceIte]
      rw [min_eq_left (not_lt.mp hx)]
      exact max_eq_left (min_le_left _ _)

private lemma exists_decomposition_of_pos_lt [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    {x₁ x₂ : L} (hb0 : 0 < (μ x₂ : ℝ)) (hab : (μ x₂ : ℝ) < (μ x₁ : ℝ))
    (ha_lt : (μ x₁ : ℝ) < (1 - k) / 2) :
    ∃ ν γ : LFuzzySet unitInterval L,
      IsInOrQuasiKFuzzyFatedFilter k ν ∧
      IsInOrQuasiKFuzzyFatedFilter k γ ∧
      IsProperFuzzySubset ν ∧
      IsProperFuzzySubset γ ∧
      ¬ AreEquivalentFuzzySubsets ν γ ∧
      ν ⊔ γ = μ := by
  classical
  set a : ℝ := (μ x₁ : ℝ)
  set b : ℝ := (μ x₂ : ℝ)
  set c : ℝ := (a + b) / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  have hc0 : 0 < c := hb0.trans hbc
  let ν : LFuzzySet unitInterval L :=
    ⟨fun x ↦ if b < (μ x : ℝ) then μ x else 0⟩
  let γ : LFuzzySet unitInterval L :=
    ⟨fun x ↦ ⟨min (μ x : ℝ) c, le_min (μ x).2.1 hc0.le, (min_le_left _ _).trans (μ x).2.2⟩⟩
  refine ⟨ν, γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro t ht0 ht
    rcases lt_or_ge b t with hbt | htb
    · have hlev : levelSet ν t = levelSet μ t := by
        ext x
        simp only [mem_levelSet_iff, ν]
        by_cases hx : b < (μ x : ℝ)
        · simp [hx]
        · simp only [hx, ↓reduceIte, Set.Icc.coe_zero]
          have hxt : ¬ (t ≤ (μ x : ℝ)) := not_le_of_gt (lt_of_le_of_lt (not_lt.mp hx) hbt)
          exact ⟨fun h ↦ False.elim (not_lt_of_ge h ht0), fun h ↦ False.elim (hxt h)⟩
      rw [hlev]
      exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht
    · have hlev : levelSet ν t = {x : L | b < (μ x : ℝ)} := by
        ext x
        simp only [mem_levelSet_iff, ν, Set.mem_ofPred_eq]
        by_cases hx : b < (μ x : ℝ)
        · simp only [hx, ↓reduceIte, iff_true]
          exact htb.trans hx.le
        · simp only [hx, ↓reduceIte, Set.Icc.coe_zero, iff_false]
          exact not_le_of_gt ht0
      rw [hlev]
      exact Or.inr (isFatedFilter_strictUpper hk0 hk1 hμ (hab.trans ha_lt) ⟨x₁, hab⟩)
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1]
    intro t ht0 ht
    rcases le_or_gt t c with htc | hct
    · have hlev : levelSet γ t = levelSet μ t := by
        ext x
        simp only [mem_levelSet_iff, γ, le_min_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htc⟩⟩
      rw [hlev]
      exact (isInOrQuasiKFuzzyFatedFilter_iff_levelSet hk0 hk1).mp hμ t ht0 ht
    · have hemp : levelSet γ t = ∅ := by
        ext x
        simp only [mem_levelSet_iff, γ, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt ((min_le_right _ _).trans_lt hct)
      exact Or.inl hemp
  · refine ⟨a, ⟨x₁, by simp [ν, a, b, hab]⟩, 0, ?_, (hb0.trans hab).ne'⟩
    refine ⟨x₂, ?_⟩
    simp [ν, b]
  · refine ⟨c, ⟨x₁, by simp [γ, a, hca.le]⟩, b, ⟨x₂, by simp [γ, b, hbc.le]⟩, hbc.ne'⟩
  · intro heq
    rw [areEquivalentFuzzySubsets_iff] at heq
    have hb1 : b ≤ 1 := (μ x₂).2.2
    have hmem : levelSet γ b ∈ {S : Set L | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet ν t = S} := by
      rw [heq]
      exact ⟨b, hb0, hb1, rfl⟩
    obtain ⟨t, ht0, _, ht_eq⟩ := hmem
    have hx₂_in : x₂ ∈ levelSet γ b := by
      simp [mem_levelSet_iff, γ, b, hbc.le]
    rw [← ht_eq] at hx₂_in
    have hnb : ¬ (b < b) := lt_irrefl b
    simp only [mem_levelSet_iff, ν, b, hnb, ↓reduceIte, Set.Icc.coe_zero] at hx₂_in
    exact not_lt_of_ge hx₂_in ht0
  · ext x
    change max (ν x : ℝ) (γ x : ℝ) = (μ x : ℝ)
    by_cases hx : b < (μ x : ℝ)
    · simp only [ν, γ, hx, ↓reduceIte]
      exact max_eq_left (min_le_left _ _)
    · simp only [ν, γ, hx, ↓reduceIte, Set.Icc.coe_zero]
      have hxc : (μ x : ℝ) ≤ c := (not_lt.mp hx).trans hbc.le
      rw [min_eq_left hxc]
      exact max_eq_right (μ x).2.1

/-- **Theorem 3.30**: Let $\mu$ be an $(\in, \in \vee q_k)$-fuzzy fated
filter of $L$ ($k \in [0, 1)$) taking at least two distinct values below $\frac{1 - k}{2}$ and
at least two distinct positive values. Then there exist two proper non-equivalent
$(\in, \in \vee q_k)$-fuzzy fated filters $\nu$ and $\gamma$ of $L$ such that
$\mu = \nu \sqcup \gamma$. -/
theorem exists_proper_nonEquivalent_union_eq [R0Algebra L]
    {k : ℝ} {μ : LFuzzySet unitInterval L} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : IsInOrQuasiKFuzzyFatedFilter k μ)
    (hcard : ({r : ℝ | ∃ x : L, (μ x : ℝ) = r ∧ r < (1 - k) / 2}).Nontrivial)
    (hpos : ({r : ℝ | ∃ x : L, (μ x : ℝ) = r ∧ 0 < r}).Nontrivial) :
    ∃ ν γ : LFuzzySet unitInterval L,
      IsInOrQuasiKFuzzyFatedFilter k ν ∧
      IsInOrQuasiKFuzzyFatedFilter k γ ∧
      IsProperFuzzySubset ν ∧
      IsProperFuzzySubset γ ∧
      ¬ AreEquivalentFuzzySubsets ν γ ∧
      ν ⊔ γ = μ := by
  rcases hcard with ⟨r₁, ⟨y₁, hy₁_eq, hy₁_lt⟩, r₂, ⟨y₂, hy₂_eq, hy₂_lt⟩, hr_ne⟩
  have ⟨x₁, x₂, hab, ha_lt⟩ :
      ∃ x₁ x₂ : L, (μ x₂ : ℝ) < (μ x₁ : ℝ) ∧ (μ x₁ : ℝ) < (1 - k) / 2 := by
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact ⟨y₂, y₁, by linarith, by linarith⟩
    · exact ⟨y₁, y₂, by linarith, by linarith⟩
  by_cases hb_pos : 0 < (μ x₂ : ℝ)
  · exact exists_decomposition_of_pos_lt hk0 hk1 hμ hb_pos hab ha_lt
  · obtain ⟨d, ⟨x₃, hx₃_eq, hd_pos⟩, hd_ne⟩ := hpos.exists_ne (μ x₁ : ℝ)
    rcases lt_or_gt_of_ne hd_ne with hda | had
    · exact exists_decomposition_of_pos_lt hk0 hk1 hμ (hx₃_eq ▸ hd_pos) (hx₃_eq ▸ hda) ha_lt
    · exact exists_decomposition_of_exists_gt hk0 hk1 hμ hab ha_lt (hx₃_eq ▸ had)

/-- Sharpness of Theorem 3.30: on the two-element $R_0$-algebra `Bool`,
the $(\in, \in \vee q_0)$-fuzzy fated filter taking $0$ at `false` and $1/4$ at `true` takes two
values below $1/2$ (`0` and `1/4`) but only one positive value, and admits no decomposition
$\mu = \nu \sqcup \gamma$ into proper non-equivalent fuzzy subsets. -/
theorem not_exists_proper_nonEquivalent_union_eq_bool :
    ∃ μ : LFuzzySet unitInterval Bool,
      IsInOrQuasiKFuzzyFatedFilter 0 μ ∧
      ({r : ℝ | ∃ x : Bool, (μ x : ℝ) = r ∧ r < (1 - 0) / 2}).Nontrivial ∧
      ¬ ∃ ν γ : LFuzzySet unitInterval Bool,
          IsInOrQuasiKFuzzyFatedFilter 0 ν ∧
          IsInOrQuasiKFuzzyFatedFilter 0 γ ∧
          IsProperFuzzySubset ν ∧
          IsProperFuzzySubset γ ∧
          ¬ AreEquivalentFuzzySubsets ν γ ∧
          ν ⊔ γ = μ := by
  let μ : LFuzzySet unitInterval Bool :=
    ⟨fun b ↦ if b then ⟨1 / 4, by norm_num, by norm_num⟩ else 0⟩
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet (by norm_num) (by norm_num)]
    intro t ht0 ht
    rcases le_or_gt t (1 / 4) with hle | hgt
    · right
      have hlev : levelSet μ t = {true} := by
        ext x
        cases x
        · simp [mem_levelSet_iff, μ, not_le_of_gt ht0]
        · simp only [mem_levelSet_iff, Set.mem_singleton_iff, iff_true, μ, ↓reduceIte]
          exact hle
      rw [hlev, isFatedFilter_iff]
      refine ⟨rfl, fun x y a ha himp ↦ ?_⟩
      simp only [Set.mem_singleton_iff] at ha himp ⊢
      subst ha
      cases x
      · change ((⊤ : Bool) ⇨ ((false ⇨ y) ⇨ false)) = true at himp
        rw [R0Algebra.top_himp] at himp
        cases y <;> revert himp <;> decide
      · rfl
    · left
      ext x
      cases x
      · simp [mem_levelSet_iff, μ, not_le_of_gt ht0]
      · simp only [mem_levelSet_iff, Set.mem_empty_iff_false, iff_false, μ, ↓reduceIte]
        exact not_le_of_gt hgt
  · refine ⟨1 / 4, ⟨true, by simp [μ]; norm_num⟩, 0, ⟨false, by simp [μ]⟩, by norm_num⟩
  · rintro ⟨ν, γ, _, _, hν_prop, hγ_prop, hneq, hunion⟩
    have hfalse_sup : max (ν false : ℝ) (γ false : ℝ) = 0 := by
      have h := congrArg (fun f : LFuzzySet unitInterval Bool ↦ (f false : ℝ)) hunion
      simpa [μ, LFuzzySet.sup_apply] using h
    have htrue_sup : max (ν true : ℝ) (γ true : ℝ) = 1 / 4 := by
      have h := congrArg (fun f : LFuzzySet unitInterval Bool ↦ (f true : ℝ)) hunion
      simpa [μ, LFuzzySet.sup_apply] using h
    have hν_false : (ν false : ℝ) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hfalse_sup) (ν false).2.1
    have hγ_false : (γ false : ℝ) = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hfalse_sup) (γ false).2.1
    have hν_true_lt : (ν true : ℝ) < 1 :=
      lt_of_le_of_lt ((le_max_left _ _).trans_eq htrue_sup) (by norm_num)
    have hγ_true_lt : (γ true : ℝ) < 1 :=
      lt_of_le_of_lt ((le_max_right _ _).trans_eq htrue_sup) (by norm_num)
    have hν_true_pos : 0 < (ν true : ℝ) := by
      obtain ⟨r, ⟨x, rfl⟩, hr_ne⟩ := hν_prop.exists_ne 0
      cases x
      · exact False.elim (hr_ne hν_false)
      · exact lt_of_le_of_ne (ν true).2.1 (Ne.symm hr_ne)
    have hγ_true_pos : 0 < (γ true : ℝ) := by
      obtain ⟨r, ⟨x, rfl⟩, hr_ne⟩ := hγ_prop.exists_ne 0
      cases x
      · exact False.elim (hr_ne hγ_false)
      · exact lt_of_le_of_ne (γ true).2.1 (Ne.symm hr_ne)
    have hlev_fam : ∀ η : LFuzzySet unitInterval Bool,
        (η false : ℝ) = 0 → 0 < (η true : ℝ) → (η true : ℝ) < 1 →
        {S : Set Bool | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ levelSet η t = S} = {{true}, ∅} := by
      intro η h0 h1 h1_lt
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht0, _, rfl⟩
        rcases le_or_gt t (η true : ℝ) with ht | ht
        · left
          ext x
          cases x <;> simp [mem_levelSet_iff, h0, ht, not_le_of_gt ht0]
        · right
          ext x
          cases x <;> simp [mem_levelSet_iff, h0, not_le_of_gt ht0, not_le_of_gt ht]
      · rintro (rfl | rfl)
        · refine ⟨(η true : ℝ), h1, (η true).2.2, ?_⟩
          ext x
          cases x <;> simp [mem_levelSet_iff, h0, not_le_of_gt h1]
        · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
          ext x
          cases x <;> simp [mem_levelSet_iff, h0, not_le_of_gt h1_lt]
    apply hneq
    rw [areEquivalentFuzzySubsets_iff, hlev_fam ν hν_false hν_true_pos hν_true_lt,
      hlev_fam γ hγ_false hγ_true_pos hγ_true_lt]

end Decomposition

end Papers.arxiv_1507_01448
