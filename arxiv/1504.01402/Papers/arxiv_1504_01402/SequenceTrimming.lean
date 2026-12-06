module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.FiniteDivision
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_1504_01402.ShortDivision

/-!
# Sequence Trimming for Short Division

This module formalizes Section 7.5 (sequence trimming and limiting suits) of Doyle and Qiu,
*Division by four* (`arXiv:1504.01402v1`), proved under standard Lean axioms:

1. **Trimmed Indices and Limiting Suits**:
   Given a sequence `s : ℕ → Fin (n + 1) × C` of cards `(suit, rank)`, an index `t : ℕ` is a
   trimmed index (`IsTrimmedIndex s t`) when every later index `t' ≥ t` has suit at least
   `(s t).1` (equivalently, `(s t').1 < (s t).1 → t' < t`). By the pigeonhole principle on
   `Fin (n + 1)`, at least one suit occurs infinitely often in `s`; `limitingSuit s` is the
   smallest such suit.

2. **Monotonicity and Eventual Stabilization of the Trimmed Subsequence**:
   - `isTrimmedIndex_suit_monotone`: the suit of `s` is monotone across trimmed indices.
   - `isTrimmedIndex_eventually_limitingSuit`: after the finitely many occurrences of suits
     strictly smaller than `limitingSuit s`, every index hitting `limitingSuit s` is trimmed.
   - `trimmedTime s` and `trimmedSeq s`: the strictly monotone enumeration of trimmed indices and
     the resulting trimmed subsequence `s ∘ trimmedTime s`, which preserves injectivity, has
     monotone suits, and eventually stabilizes at `limitingSuit s`.

3. **Short Division via Sequence Trimming**:
   - `shortBadRanks_swallows_of_trimming` and `shortDivideTrimmed`: trimming each lost bad spade
     chain from `shortBadChain f` to its tail in `limitingSuit` partitions `ShortBadRanks f` by
     limiting suit into `m + 1` swallowed pieces, yielding `Nonempty (A ↪ B)` for any `n ≥ 1`.

## Main declarations

- `IsTrimmedIndex`, `isTrimmedIndex_iff`, `limitingSuit`, `limitingSuit_infinite`,
  `limitingSuit_min`, `limitingSuit_le_of_infinite`
- `isTrimmedIndex_suit_monotone`, `isTrimmedIndex_suit_le_limitingSuit`,
  `isTrimmedIndex_eventually_limitingSuit`, `isTrimmedIndex_setOf_infinite`,
  `isTrimmedIndex_infinite`
- `trimmedTime`, `trimmedSeq`, `trimmedSeq_apply`, `trimmedTime_isTrimmedIndex`,
  `trimmedTime_strictMono`, `trimmedSeq_injective`, `trimmedSeq_suit_monotone`,
  `trimmedSeq_suit_eventually_const`
- `shortBadRanks_swallows_of_trimming`, `shortDivideTrimmed`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 7.5 (lines 1206–1226): trimming sequences of spots visited by lost bad spades to
    increasing suit subsequences, determining the limiting suit, and swallowing lost bad spades
    grouped by limiting suit.
-/

public section

open Function Set

namespace Papers.arxiv_1504_01402

universe u v

/-! ### 1. Trimmed Indices and Limiting Suits -/

section Trimming

/-- An index `t : ℕ` is a trimmed index of `s : ℕ → Fin (n + 1) × C` when no card of strictly
smaller suit appears after time `t`. -/
@[expose] def IsTrimmedIndex {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) (t : ℕ) : Prop :=
  ∀ t' : ℕ, (s t').1 < (s t).1 → t' < t

@[simp, grind =]
theorem isTrimmedIndex_iff {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) (t : ℕ) :
    IsTrimmedIndex s t ↔ ∀ t' : ℕ, (s t').1 < (s t).1 → t' < t :=
  Iff.rfl

private lemma exists_infinite_suit_aux {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    ∃ k : ℕ, ∃ hk : k < n + 1, { t : ℕ | (s t).1 = ⟨k, hk⟩ }.Infinite := by
  by_contra h
  push Not at h
  have hfin : (⋃ i : Fin (n + 1), { t : ℕ | (s t).1 = i }).Finite :=
    Set.finite_iUnion fun ⟨k, hk⟩ ↦ h k hk
  have huniv : (⋃ i : Fin (n + 1), { t : ℕ | (s t).1 = i }) = Set.univ := by
    ext t
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- At least one suit `k < n + 1` appears infinitely often along `s : ℕ → Fin (n + 1) × C`. -/
theorem exists_infinite_suit {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    ∃ k : ℕ, ∃ hk : k < n + 1, { t : ℕ | (s t).1 = ⟨k, hk⟩ }.Infinite :=
  exists_infinite_suit_aux s

/-- The smallest suit `i : Fin (n + 1)` that occurs infinitely often in `s`. -/
@[expose] noncomputable def limitingSuit {n : ℕ} {C : Type*}
    (s : ℕ → Fin (n + 1) × C) : Fin (n + 1) :=
  ⟨@Nat.find _ (Classical.decPred _) (exists_infinite_suit s),
    (@Nat.find_spec _ (Classical.decPred _) (exists_infinite_suit s)).1⟩

/-- The limiting suit occurs infinitely often in `s`. -/
theorem limitingSuit_infinite {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    { t : ℕ | (s t).1 = limitingSuit s }.Infinite :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_infinite_suit s)).2

/-- Every suit strictly smaller than `limitingSuit s` occurs only finitely often in `s`. -/
theorem limitingSuit_min {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C)
    {i : Fin (n + 1)} (hi : i < limitingSuit s) :
    { t : ℕ | (s t).1 = i }.Finite := by
  by_contra hinf
  exact @Nat.find_min _ (Classical.decPred _) (exists_infinite_suit s) i.val hi ⟨i.isLt, hinf⟩

/-- Any suit occurring infinitely often in `s` is at least `limitingSuit s`. -/
theorem limitingSuit_le_of_infinite {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C)
    {i : Fin (n + 1)} (hi : { t : ℕ | (s t).1 = i }.Infinite) :
    limitingSuit s ≤ i := by
  by_contra hlt
  exact hi (limitingSuit_min s (not_le.mp hlt))

/-- From any trimmed index `t₁` onward, every later index `t₂ ≥ t₁` has suit at least `(s t₁).1`. -/
theorem isTrimmedIndex_suit_monotone {n : ℕ} {C : Type*} {s : ℕ → Fin (n + 1) × C}
    {t₁ t₂ : ℕ} (ht₁ : IsTrimmedIndex s t₁) (hle : t₁ ≤ t₂) :
    (s t₁).1 ≤ (s t₂).1 := by
  by_contra hlt
  exact absurd (ht₁ t₂ (not_le.mp hlt)) (not_lt.mpr hle)

/-- Every trimmed index of `s` has suit at most `limitingSuit s`. -/
theorem isTrimmedIndex_suit_le_limitingSuit {n : ℕ} {C : Type*} {s : ℕ → Fin (n + 1) × C}
    {t : ℕ} (ht : IsTrimmedIndex s t) :
    (s t).1 ≤ limitingSuit s := by
  by_contra hlt
  have hsub : { t' : ℕ | (s t').1 = limitingSuit s } ⊆ Set.Iio t := fun t' ht' ↦
    ht t' (ht'.symm ▸ not_le.mp hlt)
  exact limitingSuit_infinite s ((Set.finite_Iio t).subset hsub)

/-- Eventually every index hitting `limitingSuit s` is a trimmed index. -/
theorem isTrimmedIndex_eventually_limitingSuit {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, (s t).1 = limitingSuit s → IsTrimmedIndex s t := by
  have hfin : { t' : ℕ | (s t').1 < limitingSuit s }.Finite := by
    have heq : { t' : ℕ | (s t').1 < limitingSuit s } =
        ⋃ i : { i : Fin (n + 1) // i < limitingSuit s }, { t' : ℕ | (s t').1 = i.1 } := by
      ext t'
      simp
    rw [heq]
    exact Set.finite_iUnion fun ⟨i, hi⟩ ↦ limitingSuit_min s hi
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun t ht hsuit t' ht' ↦ ?_⟩
  rw [hsuit] at ht'
  exact Nat.lt_of_le_of_lt (hM ht') (Nat.lt_of_succ_le ht)

/-- The set of trimmed indices of `s` is infinite as a set of naturals. -/
theorem isTrimmedIndex_setOf_infinite {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    { t : ℕ | IsTrimmedIndex s t }.Infinite := by
  obtain ⟨T₀, hT₀⟩ := isTrimmedIndex_eventually_limitingSuit s
  have hsub : ({ t : ℕ | (s t).1 = limitingSuit s } \ Set.Iio T₀) ⊆
      { t : ℕ | IsTrimmedIndex s t } :=
    fun t ⟨ht₁, ht₂⟩ ↦ hT₀ t (not_lt.mp ht₂) ht₁
  exact ((limitingSuit_infinite s).sdiff (Set.finite_Iio T₀)).mono hsub

/-- The subtype of trimmed indices of `s` is infinite. -/
theorem isTrimmedIndex_infinite {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    Infinite { t : ℕ // IsTrimmedIndex s t } :=
  (isTrimmedIndex_setOf_infinite s).to_subtype

/-! ### 2. The Trimmed Subsequence -/

/-- Strictly monotone enumeration of the trimmed indices of `s`. -/
@[expose] noncomputable def trimmedTime {n : ℕ} {C : Type*}
    (s : ℕ → Fin (n + 1) × C) : ℕ → ℕ :=
  Nat.nth (IsTrimmedIndex s)

/-- The trimmed subsequence `s ∘ trimmedTime s`. -/
@[expose] noncomputable def trimmedSeq {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    ℕ → Fin (n + 1) × C :=
  s ∘ trimmedTime s

@[simp, grind =]
theorem trimmedSeq_apply {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) (k : ℕ) :
    trimmedSeq s k = s (trimmedTime s k) :=
  rfl

/-- Every value of `trimmedTime s` is a trimmed index of `s`. -/
theorem trimmedTime_isTrimmedIndex {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) (k : ℕ) :
    IsTrimmedIndex s (trimmedTime s k) :=
  Nat.nth_mem_of_infinite (isTrimmedIndex_setOf_infinite s) k

/-- `trimmedTime s` is strictly monotone. -/
theorem trimmedTime_strictMono {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    StrictMono (trimmedTime s) :=
  Nat.nth_strictMono (isTrimmedIndex_setOf_infinite s)

/-- If `s` is injective, then `trimmedSeq s` is injective. -/
theorem trimmedSeq_injective {n : ℕ} {C : Type*} {s : ℕ → Fin (n + 1) × C}
    (hs : Injective s) :
    Injective (trimmedSeq s) :=
  hs.comp (trimmedTime_strictMono s).injective

/-- The suits of `trimmedSeq s` are monotone nondecreasing. -/
theorem trimmedSeq_suit_monotone {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    Monotone (fun k ↦ (trimmedSeq s k).1) := by
  intro k₁ k₂ hk
  dsimp only [trimmedSeq_apply]
  exact isTrimmedIndex_suit_monotone
    (trimmedTime_isTrimmedIndex s k₁) ((trimmedTime_strictMono s).monotone hk)

/-- The suits of `trimmedSeq s` eventually stabilize to `limitingSuit s`. -/
theorem trimmedSeq_suit_eventually_const {n : ℕ} {C : Type*} (s : ℕ → Fin (n + 1) × C) :
    ∃ K : ℕ, ∀ k ≥ K, (trimmedSeq s k).1 = limitingSuit s := by
  obtain ⟨T₀, hT₀⟩ := isTrimmedIndex_eventually_limitingSuit s
  have hinf : ({ t : ℕ | (s t).1 = limitingSuit s } \ Set.Iio T₀).Infinite :=
    (limitingSuit_infinite s).sdiff (Set.finite_Iio T₀)
  obtain ⟨t₀, ht₀_suit, ht₀_ge⟩ := hinf.nonempty
  have ht₀_trim : IsTrimmedIndex s t₀ := hT₀ t₀ (not_lt.mp ht₀_ge) ht₀_suit
  have hrange : Set.range (trimmedTime s) = Set.ofPred (IsTrimmedIndex s) :=
    Nat.range_nth_of_infinite (isTrimmedIndex_setOf_infinite s)
  have ht₀_mem : t₀ ∈ Set.range (trimmedTime s) := by
    rw [hrange]
    exact ht₀_trim
  obtain ⟨K, hK⟩ := ht₀_mem
  refine ⟨K, fun k hk ↦ le_antisymm
    (isTrimmedIndex_suit_le_limitingSuit (trimmedTime_isTrimmedIndex s k)) ?_⟩
  have hK_suit : (trimmedSeq s K).1 = limitingSuit s := by
    rw [trimmedSeq_apply, hK]
    exact ht₀_suit
  exact hK_suit ▸ trimmedSeq_suit_monotone s hk

end Trimming

/-! ### 3. Short Division via Sequence Trimming -/

section ShortDivisionTrimmed

/-- Swallowing of `ShortBadRanks f` by `ShortGoodRacks f` proved via sequence trimming on
`shortBadChain f` and grouping lost bad spades by their limiting suit. -/
theorem shortBadRanks_swallows_of_trimming {m : ℕ} {A : Type u} {B : Type v}
    (f : Fin (m + 2) × A ↪ Fin (m + 2) × B) :
    Set.Swallows ↥(ShortBadRanks f) ↥(ShortGoodRacks f) := by
  classical
  let chain : ↥(ShortBadRanks f) → ℕ → Fin (m + 1) × ↥(ShortGoodRacks f) :=
    fun a t ↦ shortBadChain f (a, t)
  let suitOf : ↥(ShortBadRanks f) → Fin (m + 1) := fun a ↦ limitingSuit (chain a)
  let BadOfSuit : Fin (m + 1) → Type u := fun i ↦ { a : ↥(ShortBadRanks f) // suitOf a = i }
  have hsw_piece : ∀ i : Fin (m + 1),
      Set.Swallows (BadOfSuit i) ↥(ShortGoodRacks f) := by
    intro i
    have hK : ∀ a : BadOfSuit i, ∃ K : ℕ, ∀ k ≥ K, (trimmedSeq (chain a.1) k).1 = i := by
      rintro ⟨a, ha⟩
      simpa only [suitOf, ha] using trimmedSeq_suit_eventually_const (chain a)
    let tailRank : BadOfSuit i × ℕ → ↥(ShortGoodRacks f) := fun (a, k) ↦
      (trimmedSeq (chain a.1) (Classical.choose (hK a) + k)).2
    refine Set.swallows_iff_prod_nat.mpr ⟨⟨tailRank, ?_⟩⟩
    rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ hr
    have hs₁ : (trimmedSeq (chain a₁.1) (Classical.choose (hK a₁) + k₁)).1 = i :=
      Classical.choose_spec (hK a₁) _ (Nat.le_add_right _ _)
    have hs₂ : (trimmedSeq (chain a₂.1) (Classical.choose (hK a₂) + k₂)).1 = i :=
      Classical.choose_spec (hK a₂) _ (Nat.le_add_right _ _)
    have hseq : trimmedSeq (chain a₁.1) (Classical.choose (hK a₁) + k₁) =
        trimmedSeq (chain a₂.1) (Classical.choose (hK a₂) + k₂) :=
      Prod.ext (hs₁.trans hs₂.symm) hr
    have hpair : ((a₁.1, trimmedTime (chain a₁.1) (Classical.choose (hK a₁) + k₁)) :
        ↥(ShortBadRanks f) × ℕ) =
        (a₂.1, trimmedTime (chain a₂.1) (Classical.choose (hK a₂) + k₂)) :=
      (shortBadChain f).injective hseq
    have ha_eq : a₁ = a₂ := Subtype.ext (Prod.ext_iff.mp hpair).1
    subst ha_eq
    have hk_eq : Classical.choose (hK a₁) + k₁ = Classical.choose (hK a₁) + k₂ :=
      (trimmedTime_strictMono (chain a₁.1)).injective (Prod.ext_iff.mp hpair).2
    exact Prod.ext rfl (Nat.add_left_cancel hk_eq)
  have eBad : ↥(ShortBadRanks f) ≃ (i : Fin (m + 1)) × BadOfSuit i :=
    { toFun := fun a ↦ ⟨suitOf a, ⟨a, rfl⟩⟩
      invFun := fun ⟨_, a⟩ ↦ a.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨i, ⟨a, rfl⟩⟩; rfl }
  exact (Set.Swallows.congr eBad (Equiv.refl ↥(ShortGoodRacks f))).mpr
    (Set.Swallows.sigma_fin hsw_piece)

/-- **Short Division via Sequence Trimming**: for any (possibly infinite) types `A, B`, any
`n ≥ 1`, and any injection `f : Fin n × A ↪ Fin n × B`, trimming the bad spade chains yields an
injection `A ↪ B`. -/
theorem shortDivideTrimmed {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (f : Fin n × A ↪ Fin n × B) :
    Nonempty (A ↪ B) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases k with _ | m
  · have eA : A ≃ Fin 1 × A :=
      ⟨fun a ↦ (0, a), fun p ↦ p.2, fun _ ↦ rfl,
        fun ⟨i, a⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl⟩
    have eB : Fin 1 × B ≃ B :=
      ⟨fun p ↦ p.2, fun b ↦ (0, b),
        fun ⟨i, b⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl, fun _ ↦ rfl⟩
    exact ⟨(eA.toEmbedding.trans f).trans eB.toEmbedding⟩
  · obtain ⟨f_sw⟩ := shortBadRanks_swallows_of_trimming f
    let eA : A ≃ ↥(ShortBadRanks f) ⊕ ↥(ShortGoodRanks f) :=
      (Equiv.Set.sumCompl (ShortGoodRanks f)).symm.trans
        (Equiv.sumComm ↥(ShortGoodRanks f) ↥(ShortBadRanks f))
    let step1 : A ↪ ↥(ShortBadRanks f) ⊕ ↥(ShortGoodRacks f) :=
      eA.toEmbedding.trans
        (Embedding.sumMap (Embedding.refl ↥(ShortBadRanks f)) (shortGoodEquiv f).toEmbedding)
    exact ⟨step1.trans (f_sw.trans (Embedding.subtype (· ∈ ShortGoodRacks f)))⟩

end ShortDivisionTrimmed

end Papers.arxiv_1504_01402
