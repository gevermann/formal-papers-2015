module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06139.Defs

/-!
# Combinatorial Bounding Series, Functional Equations, and Coefficient Inequalities

This module constructs the combinatorial bounding classes and generating series used in Sections 3
and 4 of Gittenberger and Gołębiewski (`arXiv:1509.06139v1`), proves their functional equations,
and establishes all coefficientwise (`⪯`) comparisons and shift bounds.

## Main declarations

- `Papers.arxiv_1509_06139.IsKBounded`, `Papers.arxiv_1509_06139.kBoundedSeries`:
  the class `\cK_m^{(h)} ⊆ \cK_m` and its generating series `K_m^{(h)}(z)` satisfying Equation (10).
- `Papers.arxiv_1509_06139.IsLUpperLower`, `Papers.arxiv_1509_06139.lUpperLowerSeries`:
  the class `\cL_m^{(h,H)}` and series `L_m^{(h,H)}(z)` satisfying Equation (13).
- `Papers.arxiv_1509_06139.kUpperLowerSeries`:
  the upper-bounding series `K_m^{(h,H)}(z)` satisfying the recurrence at `arxiv_ver.tex:642`.
- Coefficientwise ordering, strict-drop, and abstraction-shift lemmas linking `lInfSeries`,
  `lSeries`, `kSeries`, `lBoundedSeries`, `kBoundedSeries`, `lUpperLowerSeries`, and
  `kUpperLowerSeries`.

## Source correspondence

- Strict inclusion `L_m^{(h)} ≺ L_m` and initial equality (`arxiv_ver.tex:466-469`).
- Specification `\cK_m^{(h)}` and Equation (10) (`arxiv_ver.tex:474-482`).
- Definition (Equation (13)) of `L_m^{(h,H)}`, specification `\cK_m^{(h,H)}`, and the recurrence
  for `K_m^{(h,H)}` (`arxiv_ver.tex:628-644`).
-/

public section

open PowerSeries

namespace Papers.arxiv_1509_06139

/-! ### Positivity, Inclusion, and Shift Inequalities -/

private lemma countingSeq_le_of_imp {w : SizeWeights} [IsAdmissible w]
    {P Q : DeBruijnTerm → Prop} (hPQ : ∀ t, P t → Q t) (n : ℕ) :
    Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n ≤
      Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) n := by
  let f : {t : DeBruijnTerm // P t} → {t : DeBruijnTerm // Q t} := fun t ↦ ⟨t.1, hPQ t.1 t.2⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hfin := Combinatorics.IsLocallyFiniteSize.finite
    (w := fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) n
  have himg : f '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n ⊆
      Combinatorics.sizeFiber
        (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) n := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Combinatorics.mem_sizeFiber_iff] at ht ⊢
    exact ht
  calc
    Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n
        = (Combinatorics.sizeFiber
            (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n).ncard :=
          Combinatorics.countingSeq_def _ _
    _ = (f '' Combinatorics.sizeFiber
          (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n).ncard :=
        (Set.ncard_image_of_injective _ hf).symm
    _ ≤ (Combinatorics.sizeFiber
          (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) n).ncard :=
        Set.ncard_le_ncard himg hfin
    _ = Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) n :=
        (Combinatorics.countingSeq_def _ _).symm

private lemma countingSeq_subtype_le_total {w : SizeWeights} [IsAdmissible w]
    (P : DeBruijnTerm → Prop) (n : ℕ) :
    Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n ≤
      Combinatorics.countingSeq (weightedSize w) n := by
  have hf : Function.Injective (Subtype.val : {t : DeBruijnTerm // P t} → DeBruijnTerm) :=
    Subtype.val_injective
  have hfin := Combinatorics.IsLocallyFiniteSize.finite (w := weightedSize w) n
  have himg : Subtype.val '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n ⊆
      Combinatorics.sizeFiber (weightedSize w) n := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Combinatorics.mem_sizeFiber_iff] at ht ⊢
    exact ht
  calc
    Combinatorics.countingSeq (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n
        = (Subtype.val '' Combinatorics.sizeFiber
            (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) n).ncard := by
          rw [Combinatorics.countingSeq_def, Set.ncard_image_of_injective _ hf]
    _ ≤ (Combinatorics.sizeFiber (weightedSize w) n).ncard := Set.ncard_le_ncard himg hfin
    _ = Combinatorics.countingSeq (weightedSize w) n := (Combinatorics.countingSeq_def _ _).symm

private lemma countingSeq_subtype_lt_total_of_witness {w : SizeWeights} [IsAdmissible w]
    (P : DeBruijnTerm → Prop) (t₀ : DeBruijnTerm) (ht₀ : ¬ P t₀) :
    Combinatorics.countingSeq
        (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) (weightedSize w t₀) <
      Combinatorics.countingSeq (weightedSize w) (weightedSize w t₀) := by
  have hf : Function.Injective (Subtype.val : {t : DeBruijnTerm // P t} → DeBruijnTerm) :=
    Subtype.val_injective
  have hfin := Combinatorics.IsLocallyFiniteSize.finite
    (w := weightedSize w) (weightedSize w t₀)
  have hss : Subtype.val '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) (weightedSize w t₀) ⊂
      Combinatorics.sizeFiber (weightedSize w) (weightedSize w t₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [Combinatorics.mem_sizeFiber_iff] at ht ⊢
      exact ht
    · intro hsub
      have ht0_mem : t₀ ∈ Combinatorics.sizeFiber (weightedSize w) (weightedSize w t₀) :=
        Combinatorics.mem_sizeFiber_iff.mpr rfl
      rcases hsub ht0_mem with ⟨⟨t, ht⟩, _, hteq⟩
      exact ht₀ (hteq ▸ ht)
  rw [Combinatorics.countingSeq_def, Combinatorics.countingSeq_def,
    ← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_lt_ncard hss hfin

private lemma countingSeq_lt_of_imp_witness {w : SizeWeights} [IsAdmissible w]
    {P Q : DeBruijnTerm → Prop} (hPQ : ∀ t, P t → Q t) (t₀ : DeBruijnTerm)
    (hQt₀ : Q t₀) (hPt₀ : ¬ P t₀) :
    Combinatorics.countingSeq
        (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) (weightedSize w t₀) <
      Combinatorics.countingSeq
        (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) (weightedSize w t₀) := by
  let f : {t : DeBruijnTerm // P t} → {t : DeBruijnTerm // Q t} := fun t ↦ ⟨t.1, hPQ t.1 t.2⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hfin := Combinatorics.IsLocallyFiniteSize.finite
    (w := fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) (weightedSize w t₀)
  have hss : f '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // P t} ↦ weightedSize w t.1) (weightedSize w t₀) ⊂
      Combinatorics.sizeFiber
        (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) (weightedSize w t₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [Combinatorics.mem_sizeFiber_iff] at ht ⊢
      exact ht
    · intro hsub
      have ht0_mem : (⟨t₀, hQt₀⟩ : {t : DeBruijnTerm // Q t}) ∈ Combinatorics.sizeFiber
          (fun t : {t : DeBruijnTerm // Q t} ↦ weightedSize w t.1) (weightedSize w t₀) :=
        Combinatorics.mem_sizeFiber_iff.mpr rfl
      rcases hsub ht0_mem with ⟨⟨t, ht⟩, _, hteq⟩
      have hval : t = t₀ := congrArg Subtype.val hteq
      exact hPt₀ (hval ▸ ht)
  rw [Combinatorics.countingSeq_def, Combinatorics.countingSeq_def,
    ← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_lt_ncard hss hfin

/-- When `0 < w.a` and `w` is admissible, `[z^0] L_∞(z) = 0`. -/
theorem coeff_zero_lInfSeries_of_a_pos {w : SizeWeights} [IsAdmissible w] (ha : 0 < w.a) :
    coeff 0 (lInfSeries w) = 0 := by
  rw [coeff_lInfSeries, lInfCount_def, Combinatorics.countingSeq_zero_eq_zero_of_pos]
  · simp
  · exact weightedSize_pos_of_a_pos ha

/-- Every variable `S^k 0` contributes positively to `L_∞` at size `w.a + w.b * k`. -/
theorem coeff_lInfSeries_pos_at_var (w : SizeWeights) [IsAdmissible w] (k : ℕ) :
    0 < coeff (w.a + w.b * k) (lInfSeries w) := by
  rw [coeff_lInfSeries, lInfCount_def, Nat.cast_pos, Combinatorics.countingSeq_pos_iff]
  exact ⟨.var k, weightedSize_var w k⟩

/-- The closed abstraction `λ 0` shows `[z^{a+c}] L_m(z) > 0` for every `m`. -/
theorem coeff_lSeries_pos_at_abs_var (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    0 < coeff (w.a + w.c) (lSeries w m) := by
  rw [coeff_lSeries, lCount_def, Nat.cast_pos, Combinatorics.countingSeq_pos_iff]
  refine ⟨⟨.abs (.var 0), by simp⟩, by simp⟩

/-- Every variable `S^k 0` with `m ≤ k` contributes positively to `K_m` at `w.a + w.b * k`. -/
theorem coeff_kSeries_pos_at_var (w : SizeWeights) [IsAdmissible w] {m k : ℕ} (hk : m ≤ k) :
    0 < coeff (w.a + w.b * k) (kSeries w m) := by
  rw [coeff_kSeries, kCount_def, Nat.cast_pos, Combinatorics.countingSeq_pos_iff]
  refine ⟨⟨.var k, ?_⟩, by simp⟩
  simp [not_lt.mpr hk]

/-- `[z^n] L_m₁(z) ≤ [z^n] L_m₂(z)` for `m₁ ≤ m₂`. -/
theorem coeff_lSeries_mono (w : SizeWeights) [IsAdmissible w] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (n : ℕ) : coeff n (lSeries w m₁) ≤ coeff n (lSeries w m₂) := by
  rw [coeff_lSeries, coeff_lSeries, lCount_def, lCount_def, Nat.cast_le]
  exact countingSeq_le_of_imp (fun _ ht ↦ ht.mono hm) n

/-- `[z^n] L_m(z) ≤ [z^n] L_{m+1}(z)`. -/
theorem coeff_lSeries_le_succ (w : SizeWeights) [IsAdmissible w] (m n : ℕ) :
    coeff n (lSeries w m) ≤ coeff n (lSeries w (m + 1)) :=
  coeff_lSeries_mono w (Nat.le_succ m) n

/-- `[z^n] L_m(z) ≤ [z^n] L_∞(z)`. -/
theorem coeff_lSeries_le_lInf (w : SizeWeights) [IsAdmissible w] (m n : ℕ) :
    coeff n (lSeries w m) ≤ coeff n (lInfSeries w) := by
  rw [coeff_lSeries, coeff_lInfSeries, lCount_def, lInfCount_def, Nat.cast_le]
  exact countingSeq_subtype_le_total (IsMOpen m) n

/-- `[z^n] K_m₂(z) ≤ [z^n] K_m₁(z)` for `m₁ ≤ m₂`. -/
theorem coeff_kSeries_antitone (w : SizeWeights) [IsAdmissible w] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (n : ℕ) : coeff n (kSeries w m₂) ≤ coeff n (kSeries w m₁) := by
  rw [coeff_kSeries, coeff_kSeries, kCount_def, kCount_def, Nat.cast_le]
  exact countingSeq_le_of_imp (P := fun t ↦ ¬ IsMOpen m₂ t) (Q := fun t ↦ ¬ IsMOpen m₁ t)
    (fun _ hnot h1 ↦ hnot (h1.mono hm)) n

/-- `[z^n] K_m(z) ≤ [z^n] L_∞(z)`. -/
theorem coeff_kSeries_le_lInf (w : SizeWeights) [IsAdmissible w] (m n : ℕ) :
    coeff n (kSeries w m) ≤ coeff n (lInfSeries w) := by
  rw [coeff_kSeries, coeff_lInfSeries, kCount_def, lInfCount_def, Nat.cast_le]
  exact countingSeq_subtype_le_total (fun t ↦ ¬ IsMOpen m t) n

/-- `[z^n] L_m^{(h₁)}(z) ≤ [z^n] L_m^{(h₂)}(z)` for `h₁ ≤ h₂`. -/
theorem coeff_lBoundedSeries_mono_h (w : SizeWeights) [IsAdmissible w] {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (m n : ℕ) : coeff n (lBoundedSeries w h₁ m) ≤ coeff n (lBoundedSeries w h₂ m) := by
  rw [coeff_lBoundedSeries, coeff_lBoundedSeries, lBoundedCount_def, lBoundedCount_def,
    Nat.cast_le]
  exact countingSeq_le_of_imp
    (fun _ (h : IsMOpen m _ ∧ SuccBounded h₁ _) ↦ ⟨h.1, h.2.mono hh⟩) n

/-- `[z^n] L_m₁^{(h)}(z) ≤ [z^n] L_m₂^{(h)}(z)` for `m₁ ≤ m₂`. -/
theorem coeff_lBoundedSeries_mono_m (w : SizeWeights) [IsAdmissible w] (h : ℕ) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (n : ℕ) :
    coeff n (lBoundedSeries w h m₁) ≤ coeff n (lBoundedSeries w h m₂) := by
  rw [coeff_lBoundedSeries, coeff_lBoundedSeries, lBoundedCount_def, lBoundedCount_def,
    Nat.cast_le]
  exact countingSeq_le_of_imp
    (fun _ (ht : IsMOpen m₁ _ ∧ SuccBounded h _) ↦ ⟨ht.1.mono hm, ht.2⟩) n

/-- `[z^n] L_m^{(h)}(z) ≤ [z^n] L_m(z)`. -/
theorem coeff_lBoundedSeries_le_lSeries (w : SizeWeights) [IsAdmissible w] (h m n : ℕ) :
    coeff n (lBoundedSeries w h m) ≤ coeff n (lSeries w m) := by
  rw [coeff_lBoundedSeries, coeff_lSeries, lBoundedCount_def, lCount_def, Nat.cast_le]
  exact countingSeq_le_of_imp (fun _ (ht : IsMOpen m _ ∧ SuccBounded h _) ↦ ht.1) n

/-- `[z^n] L_m^{(h)}(z) ≤ [z^n] L_∞(z)`. -/
theorem coeff_lBoundedSeries_le_lInf (w : SizeWeights) [IsAdmissible w] (h m n : ℕ) :
    coeff n (lBoundedSeries w h m) ≤ coeff n (lInfSeries w) :=
  (coeff_lBoundedSeries_le_lSeries w h m n).trans (coeff_lSeries_le_lInf w m n)

/-- Strictly fewer terms of size `a + b h` belong to `\cL_m^{(h)}` than to `\cL_∞`, because `S^h 0`
is missing from `\cL_m^{(h)}`. -/
theorem coeff_lBoundedSeries_lt_lInf_at (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    coeff (w.a + w.b * h) (lBoundedSeries w h m) < coeff (w.a + w.b * h) (lInfSeries w) := by
  rw [coeff_lBoundedSeries, coeff_lInfSeries, lBoundedCount_def, lInfCount_def, Nat.cast_lt]
  have hlt := countingSeq_subtype_lt_total_of_witness (w := w)
    (fun t ↦ IsMOpen m t ∧ SuccBounded h t) (.var h) (by simp)
  simpa only [weightedSize_var] using hlt

private lemma succBounded_abs_iterate (h k : ℕ) (t : DeBruijnTerm) :
    SuccBounded h (DeBruijnTerm.abs^[k] t) ↔ SuccBounded h t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', succBounded_abs, ih]

private lemma isMOpen_abs_iterate (m k : ℕ) (t : DeBruijnTerm) :
    IsMOpen m (DeBruijnTerm.abs^[k] t) ↔ IsMOpen (m + k) t := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', isMOpen_abs, ih, Nat.add_assoc, Nat.add_comm 1 k]

/-- Strict inequality `L_m^{(h)}(z) ≺ L_m(z)` holds at `n = |(λ^{h+1-m} S^h 0)|`
(`arxiv_ver.tex:466-469`). -/
theorem exists_coeff_lBoundedSeries_lt_lSeries (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    ∃ n : ℕ, coeff n (lBoundedSeries w h m) < coeff n (lSeries w m) := by
  let t₀ := DeBruijnTerm.abs^[h + 1 - m] (.var h)
  refine ⟨weightedSize w t₀, ?_⟩
  rw [coeff_lBoundedSeries, coeff_lSeries, lBoundedCount_def, lCount_def, Nat.cast_lt]
  refine countingSeq_lt_of_imp_witness
    (fun _ (ht : IsMOpen m _ ∧ SuccBounded h _) ↦ ht.1) t₀ ?_ ?_
  · rw [isMOpen_abs_iterate, isMOpen_var]; omega
  · intro ⟨_, hsb⟩
    rw [succBounded_abs_iterate, succBounded_var] at hsb
    exact lt_irrefl h hsb

private lemma succBounded_of_weightedSize_lt (w : SizeWeights)
    {h : ℕ} {t : DeBruijnTerm} (ht : weightedSize w t < w.a + w.b * h) : SuccBounded h t := by
  induction t with
  | var k =>
    rw [weightedSize_var] at ht
    rw [succBounded_var]
    have hbk : w.b * k < w.b * h := by omega
    exact Nat.lt_of_mul_lt_mul_left hbk
  | abs M ih =>
    rw [weightedSize_abs] at ht
    rw [succBounded_abs]
    exact ih (by omega)
  | app M N ihM ihN =>
    rw [weightedSize_app] at ht
    rw [succBounded_app]
    exact ⟨ihM (by omega), ihN (by omega)⟩

/-- For all `n < a + b h`, `[z^n] L_m^{(h)}(z) = [z^n] L_m(z)` (`arxiv_ver.tex:468`). -/
theorem coeff_lBoundedSeries_eq_lSeries_of_lt (w : SizeWeights) (h m : ℕ)
    {n : ℕ} (hn : n < w.a + w.b * h) :
    coeff n (lBoundedSeries w h m) = coeff n (lSeries w m) := by
  rw [coeff_lBoundedSeries, coeff_lSeries, lBoundedCount_def, lCount_def,
    Combinatorics.countingSeq_def, Combinatorics.countingSeq_def]
  congr 1
  let f : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} →
      {t : DeBruijnTerm // IsMOpen m t} := fun t ↦ ⟨t.1, t.2.1⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have heq : f '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t} ↦ weightedSize w t.1) n =
      Combinatorics.sizeFiber
        (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦ weightedSize w t.1) n := by
    ext ⟨t, ht1⟩
    simp only [Set.mem_image, Combinatorics.mem_sizeFiber_iff]
    constructor
    · rintro ⟨⟨t', ht'⟩, hwt, hfeq⟩
      have hval : t' = t := Subtype.mk.inj hfeq
      simpa [hval] using hwt
    · intro hwt
      have hsb : SuccBounded h t := succBounded_of_weightedSize_lt w (hwt.symm ▸ hn)
      exact ⟨⟨t, ht1, hsb⟩, hwt, rfl⟩
  rw [← heq, Set.ncard_image_of_injective _ hf]

/-- Injection `M ↦ λ M` yields `[z^n] L_{m+1}(z) ≤ [z^{n+w.c}] L_m(z)`. -/
theorem coeff_lSeries_succ_le_shift (w : SizeWeights) [IsAdmissible w] (m n : ℕ) :
    coeff n (lSeries w (m + 1)) ≤ coeff (n + w.c) (lSeries w m) := by
  rw [coeff_lSeries, coeff_lSeries, lCount_def, lCount_def, Nat.cast_le,
    Combinatorics.countingSeq_def, Combinatorics.countingSeq_def]
  let f : {t : DeBruijnTerm // IsMOpen (m + 1) t} → {t : DeBruijnTerm // IsMOpen m t} :=
    fun t ↦ ⟨.abs t.1, (isMOpen_abs m t.1).mpr t.2⟩
  have hf : Function.Injective f := by
    rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
    exact Subtype.ext (DeBruijnTerm.abs.inj (Subtype.mk.inj h))
  have hfin := Combinatorics.IsLocallyFiniteSize.finite
    (w := fun t : {t : DeBruijnTerm // IsMOpen m t} ↦ weightedSize w t.1) (n + w.c)
  have himg : f '' Combinatorics.sizeFiber
      (fun t : {t : DeBruijnTerm // IsMOpen (m + 1) t} ↦ weightedSize w t.1) n ⊆
      Combinatorics.sizeFiber
        (fun t : {t : DeBruijnTerm // IsMOpen m t} ↦ weightedSize w t.1) (n + w.c) := by
    rintro _ ⟨⟨t, ht⟩, hwt, rfl⟩
    rw [Combinatorics.mem_sizeFiber_iff] at hwt ⊢
    change weightedSize w (.abs t) = n + w.c
    rw [weightedSize_abs]
    change weightedSize w t = n at hwt
    omega
  rw [← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard himg hfin

/-- Iterating `M ↦ λ M` yields `[z^n] L_{m+k}(z) ≤ [z^{n + w.c * k}] L_m(z)`. -/
theorem coeff_lSeries_add_le_shift (w : SizeWeights) [IsAdmissible w] (m k n : ℕ) :
    coeff n (lSeries w (m + k)) ≤ coeff (n + w.c * k) (lSeries w m) := by
  induction k generalizing m n with
  | zero => simp
  | succ k ih =>
    have h1 := coeff_lSeries_succ_le_shift w (m + k) n
    have h2 := ih m (n + w.c)
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm w.c (w.c * k)] using h1.trans h2

/-! ### Upper-Bound Auxiliary Class `\cK_m^{(h)}` and `K_m^{(h)}(z)` (Equation (10)) -/

/-- Combinatorial predicate for `\cK_m^{(h)}`: terms in `\cK_m` whose `m`-open left application
subterms are successor-bounded by `h` (`arxiv_ver.tex:476`). -/
def IsKBounded (h : ℕ) : ℕ → DeBruijnTerm → Prop
  | m, .var k => m ≤ k
  | m, .abs M => IsKBounded h (m + 1) M
  | m, .app M N =>
      IsKBounded h m M ∨ (IsMOpen m M ∧ SuccBounded h M ∧ IsKBounded h m N)

@[simp] theorem isKBounded_var (h m k : ℕ) : IsKBounded h m (.var k) ↔ m ≤ k := by rfl

@[simp] theorem isKBounded_abs (h m : ℕ) (M : DeBruijnTerm) :
    IsKBounded h m (.abs M) ↔ IsKBounded h (m + 1) M := by rfl

@[simp] theorem isKBounded_app (h m : ℕ) (M N : DeBruijnTerm) :
    IsKBounded h m (.app M N) ↔
      IsKBounded h m M ∨ (IsMOpen m M ∧ SuccBounded h M ∧ IsKBounded h m N) := by rfl

instance instDecidablePredIsKBounded (h m : ℕ) (t : DeBruijnTerm) :
    Decidable (IsKBounded h m t) :=
  match t with
  | .var k => decidable_of_iff (m ≤ k) (isKBounded_var h m k).symm
  | .abs M =>
      @decidable_of_iff _ (IsKBounded h (m + 1) M) (isKBounded_abs h m M).symm
        (instDecidablePredIsKBounded h (m + 1) M)
  | .app M N =>
      @decidable_of_iff _
        (IsKBounded h m M ∨ (IsMOpen m M ∧ SuccBounded h M ∧ IsKBounded h m N))
        (isKBounded_app h m M N).symm
        (@instDecidableOr _ _ (instDecidablePredIsKBounded h m M)
          (@instDecidableAnd _ _ (instDecidablePredIsMOpen m M)
            (@instDecidableAnd _ _ (instDecidablePredSuccBounded h M)
              (instDecidablePredIsKBounded h m N))))

/-- Every term in `\cK_m^{(h)}` lies in `\cK_m = \cL_∞ \ \cL_m`. -/
theorem isKBounded_not_isMOpen {h m : ℕ} {t : DeBruijnTerm} (ht : IsKBounded h m t) :
    ¬ IsMOpen m t := by
  induction t generalizing m with
  | var k => simp only [isKBounded_var, isMOpen_var] at *; omega
  | abs M ih => rw [isMOpen_abs]; exact ih ht
  | app M N ihM ihN =>
    simp only [isKBounded_app, isMOpen_app, not_and] at ht ⊢
    rcases ht with hM | ⟨_, _, hN⟩
    · intro h1; exact False.elim (ihM hM h1)
    · intro _ h2; exact ihN hN h2

/-- `IsKBounded` is monotone in the successor bound `h`. -/
theorem IsKBounded.mono_h {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) {m : ℕ} {t : DeBruijnTerm}
    (ht : IsKBounded h₁ m t) : IsKBounded h₂ m t := by
  induction t generalizing m with
  | var k => exact ht
  | abs M ih => exact ih ht
  | app M N ihM ihN =>
    rcases ht with hM | ⟨h1, h2, h3⟩
    · exact Or.inl (ihM hM)
    · exact Or.inr ⟨h1, h2.mono hh, ihN h3⟩

/-- Number `K_{m,n}^{(h)}` of terms in `\cK_m^{(h)}` of size `n`. -/
noncomputable def kBoundedCount (w : SizeWeights) (h m n : ℕ) : ℕ :=
  Combinatorics.countingSeq
    (fun t : {t : DeBruijnTerm // IsKBounded h m t} ↦ weightedSize w t.1) n

/-- Generating series `K_m^{(h)}(z)` of `\cK_m^{(h)}`. -/
noncomputable def kBoundedSeries (w : SizeWeights) (h m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ (fun t : {t : DeBruijnTerm // IsKBounded h m t} ↦ weightedSize w t.1)

theorem kBoundedSeries_def (w : SizeWeights) (h m : ℕ) :
    kBoundedSeries w h m =
      Combinatorics.ogf ℝ
        (fun t : {t : DeBruijnTerm // IsKBounded h m t} ↦ weightedSize w t.1) := by rfl

@[simp] theorem coeff_kBoundedSeries (w : SizeWeights) (h m n : ℕ) :
    coeff n (kBoundedSeries w h m) = (kBoundedCount w h m n : ℝ) := by
  simp [kBoundedSeries_def, kBoundedCount]

instance instHasNonnegCoeffsKBounded (w : SizeWeights) (h m : ℕ) :
    HasNonnegCoeffs (kBoundedSeries w h m) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_kBoundedSeries]; exact Nat.cast_nonneg _

/-- `[z^n] K_m^{(h)}(z) ≤ [z^n] K_m(z)` (`arxiv_ver.tex:477`). -/
theorem coeff_kBoundedSeries_le_kSeries (w : SizeWeights) [IsAdmissible w] (h m n : ℕ) :
    coeff n (kBoundedSeries w h m) ≤ coeff n (kSeries w m) := by
  rw [coeff_kBoundedSeries, coeff_kSeries, kBoundedCount, kCount_def, Nat.cast_le]
  exact countingSeq_le_of_imp (fun _ ht ↦ isKBounded_not_isMOpen ht) n

/-- `[z^n] K_m^{(h)}(z) ≤ [z^n] L_∞(z)`. -/
theorem coeff_kBoundedSeries_le_lInf (w : SizeWeights) [IsAdmissible w] (h m n : ℕ) :
    coeff n (kBoundedSeries w h m) ≤ coeff n (lInfSeries w) :=
  (coeff_kBoundedSeries_le_kSeries w h m n).trans (coeff_kSeries_le_lInf w m n)

/-- Every variable `S^k 0` with `m ≤ k` contributes positively to `K_m^{(h)}` at `w.a + w.b * k`. -/
theorem coeff_kBoundedSeries_pos_at_var (w : SizeWeights) [IsAdmissible w] (h : ℕ)
    {m k : ℕ} (hk : m ≤ k) : 0 < coeff (w.a + w.b * k) (kBoundedSeries w h m) := by
  rw [coeff_kBoundedSeries, kBoundedCount, Nat.cast_pos, Combinatorics.countingSeq_pos_iff]
  exact ⟨⟨.var k, hk⟩, weightedSize_var w k⟩

private lemma ogf_shift_const {α : Type*} (c : ℕ) (w₀ : α → ℕ)
    [Combinatorics.IsLocallyFiniteSize w₀] :
    Combinatorics.ogf ℝ (fun x : α ↦ w₀ x + c) =
      (X : PowerSeries ℝ) ^ c * Combinatorics.ogf ℝ w₀ := by
  let e : α ≃ Unit × α := ⟨fun x ↦ ((), x), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have he : ∀ x : α, Combinatorics.prodSize (fun _ : Unit ↦ c) w₀ (e x) = w₀ x + c :=
    fun x ↦ by simp [e, Nat.add_comm]
  have : Combinatorics.IsLocallyFiniteSize (fun _ : Unit ↦ c) := inferInstance
  rw [Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_prodSize]
  congr 1
  ext n
  rw [Combinatorics.coeff_ogf, coeff_X_pow]
  split_ifs with hn
  · subst hn
    have hset : Combinatorics.sizeFiber (fun _ : Unit ↦ n) n = Set.univ := by ext; simp
    rw [Combinatorics.countingSeq_def, hset, Set.ncard_univ, Nat.card_unique]; norm_num
  · rw [Combinatorics.countingSeq_eq_zero_of_forall_ne fun _ h ↦ hn h.symm]; norm_num

private lemma isLocallyFiniteSize_shift {α : Type*} (w₀ : α → ℕ) (c : ℕ)
    [Combinatorics.IsLocallyFiniteSize w₀] :
    Combinatorics.IsLocallyFiniteSize (fun x : α ↦ w₀ x + c) :=
  ⟨fun n ↦ by
    rcases lt_or_ge n c with h | h
    · have hem : Combinatorics.sizeFiber (fun x : α ↦ w₀ x + c) n = ∅ :=
        Combinatorics.sizeFiber_eq_empty_iff.mpr fun _ hx ↦ by
          change w₀ _ + c = n at hx; omega
      rw [hem]; exact Set.finite_empty
    · have hsub : Combinatorics.sizeFiber (fun x : α ↦ w₀ x + c) n =
          Combinatorics.sizeFiber w₀ (n - c) := by
        ext p; simp only [Combinatorics.mem_sizeFiber_iff]; omega
      rw [hsub]; exact Combinatorics.IsLocallyFiniteSize.finite (n - c)⟩

/-- Equation (10) (`arxiv_ver.tex:481`):
`K_m^{(h)}(z) = varTailSeries w m + z^c K_{m+1}^{(h)}(z) +`
`z^d K_m^{(h)}(z) (L_∞(z) + L_m^{(h)}(z))`. -/
theorem kBoundedSeries_eq (w : SizeWeights) [hw : IsAdmissible w] (h m : ℕ) :
    kBoundedSeries w h m =
      varTailSeries w m +
        (X : PowerSeries ℝ) ^ w.c * kBoundedSeries w h (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * kBoundedSeries w h m * lInfSeries w +
        (X : PowerSeries ℝ) ^ w.d * kBoundedSeries w h m * lBoundedSeries w h m := by
  let K := {t : DeBruijnTerm // IsKBounded h m t}
  let K₁ := {t : DeBruijnTerm // IsKBounded h (m + 1) t}
  let L := {t : DeBruijnTerm // IsMOpen m t ∧ SuccBounded h t}
  let e : K ≃ {k : ℕ // m ≤ k} ⊕ (K₁ ⊕ ((K × DeBruijnTerm) ⊕ (K × L))) :=
    ⟨fun ⟨t, ht⟩ ↦ match t, ht with
      | .var k, hk => Sum.inl ⟨k, hk⟩
      | .abs M, hM => Sum.inr (Sum.inl ⟨M, hM⟩)
      | .app M N, hMN =>
          if hM : IsKBounded h m M then Sum.inr (Sum.inr (Sum.inl (⟨M, hM⟩, N)))
          else Sum.inr (Sum.inr (Sum.inr
            (⟨N, (hMN.resolve_left hM).2.2⟩,
              ⟨M, (hMN.resolve_left hM).1, (hMN.resolve_left hM).2.1⟩))),
     Sum.elim (fun k ↦ ⟨.var k.1, k.2⟩)
       (Sum.elim (fun M ↦ ⟨.abs M.1, M.2⟩)
         (Sum.elim (fun p ↦ ⟨.app p.1.1 p.2, Or.inl p.1.2⟩)
           (fun p ↦ ⟨.app p.2.1 p.1.1, Or.inr ⟨p.2.2.1, p.2.2.2, p.1.2⟩⟩))),
     fun ⟨t, ht⟩ ↦ by
       cases t with
       | var k => rfl
       | abs M => rfl
       | app M N =>
         by_cases hM : IsKBounded h m M <;> simp [hM],
     fun x ↦ by
       rcases x with k | M | ⟨M, N⟩ | ⟨N, M⟩
       · rfl
       · rfl
       · simp [M.2]
       · have hnot : ¬ IsKBounded h m M.1 := fun hM ↦ isKBounded_not_isMOpen hM M.2.1
         simp [hnot]⟩
  let w₁ : {k : ℕ // m ≤ k} → ℕ := fun k ↦ w.a + w.b * k.1
  let w₂ : K₁ → ℕ := fun M ↦ weightedSize w M.1 + w.c
  let w₃ : K × DeBruijnTerm → ℕ :=
    fun p ↦ Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1) (weightedSize w) p + w.d
  let w₄ : K × L → ℕ :=
    fun p ↦ Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1)
      (fun M : L ↦ weightedSize w M.1) p + w.d
  have : Combinatorics.IsLocallyFiniteSize w₁ :=
    .of_injective fun _ _ h ↦
      Subtype.ext (mul_left_cancel₀ (Nat.ne_of_gt hw.succ_pos) (Nat.add_left_cancel h))
  have := isLocallyFiniteSize_shift (fun M : K₁ ↦ weightedSize w M.1) w.c
  have := isLocallyFiniteSize_shift
    (Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1) (weightedSize w)) w.d
  have := isLocallyFiniteSize_shift
    (Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1) (fun M : L ↦ weightedSize w M.1)) w.d
  have he : ∀ x : K, Sum.elim w₁ (Sum.elim w₂ (Sum.elim w₃ w₄)) (e x) = weightedSize w x.1 := by
    rintro ⟨t, ht⟩
    cases t with
    | var k => simp [e, w₁]
    | abs M => simp [e, w₂]
    | app M N =>
      by_cases hM : IsKBounded h m M <;>
        simp [e, hM, w₃, w₄, Combinatorics.prodSize_apply, add_assoc, add_left_comm]
  have h1 : Combinatorics.ogf ℝ w₁ = varTailSeries w m := (varTailSeries_def w m).symm
  have h2 : Combinatorics.ogf ℝ w₂ = (X : PowerSeries ℝ) ^ w.c * kBoundedSeries w h (m + 1) :=
    ogf_shift_const w.c _
  have h3 : Combinatorics.ogf ℝ w₃ =
      (X : PowerSeries ℝ) ^ w.d * kBoundedSeries w h m * lInfSeries w := by
    rw [show Combinatorics.ogf ℝ w₃ = (X : PowerSeries ℝ) ^ w.d *
        Combinatorics.ogf ℝ
          (Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1) (weightedSize w)) from
      ogf_shift_const w.d _, Combinatorics.ogf_prodSize, ← mul_assoc, ← kBoundedSeries_def,
      ← lInfSeries_def]
  have h4 : Combinatorics.ogf ℝ w₄ =
      (X : PowerSeries ℝ) ^ w.d * kBoundedSeries w h m * lBoundedSeries w h m := by
    rw [show Combinatorics.ogf ℝ w₄ = (X : PowerSeries ℝ) ^ w.d *
        Combinatorics.ogf ℝ
          (Combinatorics.prodSize (fun M : K ↦ weightedSize w M.1)
            (fun M : L ↦ weightedSize w M.1)) from
      ogf_shift_const w.d _, Combinatorics.ogf_prodSize, ← mul_assoc, ← kBoundedSeries_def,
      ← lBoundedSeries_def]
  conv_lhs =>
    rw [kBoundedSeries_def, Combinatorics.ogf_congr_equiv e he, Combinatorics.ogf_sumElim,
      Combinatorics.ogf_sumElim, Combinatorics.ogf_sumElim, h1, h2, h3, h4]
  ring

/-! ### Lower-Bound Auxiliary Series `L_m^{(h,H)}` (Equation (13)) and `K_m^{(h,H)}` -/

/-- Combinatorial predicate for `\cL_m^{(h,H)}` (Equation (13)): `\cL_∞ \ \cK_m^{(h)}` for
`m < H` and all of `\cL_∞` for `m ≥ H`. -/
def IsLUpperLower (h H m : ℕ) (t : DeBruijnTerm) : Prop :=
  m < H → ¬ IsKBounded h m t

/-- Number `L_{m,n}^{(h,H)}` of terms in `\cL_m^{(h,H)}` of size `n`. -/
noncomputable def lUpperLowerCount (w : SizeWeights) (h H m n : ℕ) : ℕ :=
  Combinatorics.countingSeq
    (fun t : {t : DeBruijnTerm // IsLUpperLower h H m t} ↦ weightedSize w t.1) n

/-- Generating series `L_m^{(h,H)}(z)` satisfying Equation (13). -/
noncomputable def lUpperLowerSeries (w : SizeWeights) (h H m : ℕ) : PowerSeries ℝ :=
  Combinatorics.ogf ℝ
    (fun t : {t : DeBruijnTerm // IsLUpperLower h H m t} ↦ weightedSize w t.1)

theorem lUpperLowerSeries_def (w : SizeWeights) (h H m : ℕ) :
    lUpperLowerSeries w h H m =
      Combinatorics.ogf ℝ
        (fun t : {t : DeBruijnTerm // IsLUpperLower h H m t} ↦ weightedSize w t.1) := by rfl

@[simp] theorem coeff_lUpperLowerSeries (w : SizeWeights) (h H m n : ℕ) :
    coeff n (lUpperLowerSeries w h H m) = (lUpperLowerCount w h H m n : ℝ) := by
  simp [lUpperLowerSeries_def, lUpperLowerCount]

instance instHasNonnegCoeffsLUpperLower (w : SizeWeights) (h H m : ℕ) :
    HasNonnegCoeffs (lUpperLowerSeries w h H m) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_lUpperLowerSeries]; exact Nat.cast_nonneg _

/-- Equation (13) when `m < H`: `L_m^{(h,H)}(z) = L_∞(z) - K_m^{(h)}(z)`. -/
theorem lUpperLowerSeries_eq_of_lt (w : SizeWeights) [IsAdmissible w] {h H m : ℕ} (hm : m < H) :
    lUpperLowerSeries w h H m = lInfSeries w - kBoundedSeries w h m := by
  refine eq_sub_of_add_eq ?_
  let e : DeBruijnTerm ≃
      {t : DeBruijnTerm // IsLUpperLower h H m t} ⊕ {t : DeBruijnTerm // IsKBounded h m t} :=
    ⟨fun t ↦ if ht : IsKBounded h m t then Sum.inr ⟨t, ht⟩
        else Sum.inl ⟨t, fun _ ↦ ht⟩,
     Sum.elim Subtype.val Subtype.val,
     fun t ↦ by by_cases ht : IsKBounded h m t <;> simp [ht],
     fun x ↦ by
       rcases x with ⟨t, ht⟩ | ⟨t, ht⟩
       · have hnot : ¬ IsKBounded h m t := ht hm
         simp [hnot]
       · simp [ht]⟩
  have he : ∀ t : DeBruijnTerm,
      Sum.elim (fun x : {t // IsLUpperLower h H m t} ↦ weightedSize w x.1)
        (fun x : {t // IsKBounded h m t} ↦ weightedSize w x.1) (e t) = weightedSize w t := by
    intro t
    by_cases ht : IsKBounded h m t <;> simp [e, ht]
  rw [lUpperLowerSeries_def, kBoundedSeries_def, ← Combinatorics.ogf_sumElim,
    ← Combinatorics.ogf_congr_equiv e he, ← lInfSeries_def]

/-- Equation (13) when `H ≤ m`: `L_m^{(h,H)}(z) = L_∞(z)`. -/
theorem lUpperLowerSeries_eq_of_le (w : SizeWeights) {h H m : ℕ} (hm : H ≤ m) :
    lUpperLowerSeries w h H m = lInfSeries w := by
  let e : {t : DeBruijnTerm // IsLUpperLower h H m t} ≃ DeBruijnTerm :=
    ⟨Subtype.val, fun t ↦ ⟨t, fun hlt ↦ False.elim (Nat.not_le_of_lt hlt hm)⟩,
     fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [lUpperLowerSeries_def, lInfSeries_def]
  exact Combinatorics.ogf_congr_equiv e fun _ ↦ rfl

/-- `[z^n] L_m(z) ≤ [z^n] L_m^{(h,H)}(z)` (`arxiv_ver.tex:635`). -/
theorem coeff_lSeries_le_lUpperLowerSeries (w : SizeWeights) [IsAdmissible w] (h H m n : ℕ) :
    coeff n (lSeries w m) ≤ coeff n (lUpperLowerSeries w h H m) := by
  rw [coeff_lSeries, coeff_lUpperLowerSeries, lCount_def, lUpperLowerCount, Nat.cast_le]
  exact countingSeq_le_of_imp (fun _ ht _ hk ↦ isKBounded_not_isMOpen hk ht) n

/-- `[z^n] L_m^{(h,H)}(z) ≤ [z^n] L_∞(z)`. -/
theorem coeff_lUpperLowerSeries_le_lInf (w : SizeWeights) [IsAdmissible w] (h H m n : ℕ) :
    coeff n (lUpperLowerSeries w h H m) ≤ coeff n (lInfSeries w) := by
  rw [coeff_lUpperLowerSeries, coeff_lInfSeries, lUpperLowerCount, lInfCount_def, Nat.cast_le]
  exact countingSeq_subtype_le_total (IsLUpperLower h H m) n

private def varTailCount (w : SizeWeights) (m n : ℕ) : ℕ :=
  if w.a + w.b * m ≤ n ∧ w.b ∣ (n - w.a) then 1 else 0

private noncomputable def gUpperLowerCount (w : SizeWeights) (h H m k : ℕ) : ℕ :=
  if w.d ≤ k then lInfCount w (k - w.d) + lUpperLowerCount w h H m (k - w.d) else 0

private lemma coeff_gUpperLowerSeries (w : SizeWeights) (h H m k : ℕ) :
    coeff k ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lUpperLowerSeries w h H m)) =
      (gUpperLowerCount w h H m k : ℝ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hdk
  · simp [gUpperLowerCount, hdk]
  · simp [gUpperLowerCount, hdk]

private lemma gUpperLowerCount_zero (w : SizeWeights) [hw : IsAdmissible w] (h H m : ℕ) :
    gUpperLowerCount w h H m 0 = 0 := by
  rw [gUpperLowerCount]
  rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
  · have ha_pos : 0 < w.a := by have := hw.add_pos; omega
    have hLinf : lInfCount w 0 = 0 := by
      have h0 := coeff_zero_lInfSeries_of_a_pos ha_pos
      simpa using h0
    have hLul : lUpperLowerCount w h H m 0 ≤ lInfCount w 0 := by
      have hle := coeff_lUpperLowerSeries_le_lInf w h H m 0
      simpa using hle
    simp [hd0, hLinf, Nat.eq_zero_of_le_zero (hLul.trans_eq hLinf)]
  · have hnot : ¬ w.d ≤ 0 := by omega
    simp [hnot]

/-- Recursive integer coefficients `K_{m,n}^{(h,H)}` (`arxiv_ver.tex:642`). -/
noncomputable def kUpperLowerCount (w : SizeWeights) [hw : IsAdmissible w]
    (h H m n : ℕ) : ℕ :=
  varTailCount w m n +
    (if w.c ≤ n then kUpperLowerCount w h H (m + 1) (n - w.c) else 0) +
    ((Finset.range n).attach.sum fun j ↦
      kUpperLowerCount w h H m j.1 * gUpperLowerCount w h H m (n - j.1))
termination_by n
decreasing_by
  · have := hw.abs_pos; omega
  · exact Finset.mem_range.mp j.2

private lemma kUpperLowerCount_eq (w : SizeWeights) [hw : IsAdmissible w] (h H m n : ℕ) :
    kUpperLowerCount w h H m n =
      varTailCount w m n +
        (if w.c ≤ n then kUpperLowerCount w h H (m + 1) (n - w.c) else 0) +
        ∑ j ∈ Finset.range n,
          kUpperLowerCount w h H m j * gUpperLowerCount w h H m (n - j) := by
  conv_lhs => rw [kUpperLowerCount]
  congr 1
  exact Finset.sum_attach (Finset.range n)
    (fun j ↦ kUpperLowerCount w h H m j * gUpperLowerCount w h H m (n - j))

/-- Generating series `K_m^{(h,H)}(z)` satisfying the recurrence at `arxiv_ver.tex:642`. -/
noncomputable def kUpperLowerSeries (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (kUpperLowerCount w h H m n : ℝ)

theorem kUpperLowerSeries_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    kUpperLowerSeries w h H m = PowerSeries.mk fun n ↦ (kUpperLowerCount w h H m n : ℝ) := by rfl

@[simp] theorem coeff_kUpperLowerSeries (w : SizeWeights) [IsAdmissible w] (h H m n : ℕ) :
    coeff n (kUpperLowerSeries w h H m) = (kUpperLowerCount w h H m n : ℝ) := by
  rw [kUpperLowerSeries_def, coeff_mk]

instance instHasNonnegCoeffsKUpperLower (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    HasNonnegCoeffs (kUpperLowerSeries w h H m) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_kUpperLowerSeries]; exact Nat.cast_nonneg _

/-- Functional equation for `K_m^{(h,H)}(z)` (`arxiv_ver.tex:642`):
`K_m^{(h,H)}(z) = varTailSeries w m + z^c K_{m+1}^{(h,H)}(z) +`
`z^d K_m^{(h,H)}(z) (L_∞(z) + L_m^{(h,H)}(z))`. -/
theorem kUpperLowerSeries_eq (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    kUpperLowerSeries w h H m =
      varTailSeries w m +
        (X : PowerSeries ℝ) ^ w.c * kUpperLowerSeries w h H (m + 1) +
        (X : PowerSeries ℝ) ^ w.d * kUpperLowerSeries w h H m * lInfSeries w +
        (X : PowerSeries ℝ) ^ w.d * kUpperLowerSeries w h H m * lUpperLowerSeries w h H m := by
  ext n
  have hg : coeff n ((X : PowerSeries ℝ) ^ w.d * kUpperLowerSeries w h H m * lInfSeries w +
      (X : PowerSeries ℝ) ^ w.d * kUpperLowerSeries w h H m * lUpperLowerSeries w h H m) =
      coeff n (kUpperLowerSeries w h H m *
        ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lUpperLowerSeries w h H m))) := by
    congr 1; ring
  rw [add_assoc (varTailSeries w m + (X : PowerSeries ℝ) ^ w.c * kUpperLowerSeries w h H (m + 1)),
    map_add, map_add, hg, coeff_kUpperLowerSeries, kUpperLowerCount_eq, coeff_varTailSeries,
    coeff_X_pow_mul', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ coeff j (kUpperLowerSeries w h H m) *
        coeff k ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lUpperLowerSeries w h H m))),
    Finset.sum_range_succ, Nat.sub_self, coeff_gUpperLowerSeries, gUpperLowerCount_zero,
    Nat.cast_zero, mul_zero, add_zero]
  push_cast [varTailCount]
  congr 1
  · congr 1
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_kUpperLowerSeries, coeff_gUpperLowerSeries]

private lemma kCount_le_kUpperLowerCount (w : SizeWeights) [hw : IsAdmissible w] (h H : ℕ) :
    ∀ n m : ℕ, kCount w m n ≤ kUpperLowerCount w h H m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    have heq := congrArg (coeff n) (kSeries_eq w m)
    have hmul : coeff n ((X : PowerSeries ℝ) ^ w.d * kSeries w m * lInfSeries w +
        (X : PowerSeries ℝ) ^ w.d * kSeries w m * lSeries w m) =
        coeff n (kSeries w m * ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m))) := by
      congr 1; ring
    have h0 : coeff 0 ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m)) = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with hd
      · have ha_pos : 0 < w.a := by have := hw.add_pos; omega
        have h1 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha_pos
        have h2 : coeff 0 (lSeries w m) = 0 := by
          have := coeff_lSeries_le_lInf w m 0
          have hnn : 0 ≤ coeff 0 (lSeries w m) := by simp
          linarith
        rw [coeff_zero_eq_constantCoeff] at h1 h2
        simp [h1, h2]
      · rfl
    have heq' : (kCount w m n : ℝ) =
        coeff n (varTailSeries w m) +
          (if w.c ≤ n then (kCount w (m + 1) (n - w.c) : ℝ) else 0) +
          ∑ j ∈ Finset.range n, (kCount w m j : ℝ) *
            coeff (n - j) ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m)) := by
      rw [add_assoc (varTailSeries w m + (X : PowerSeries ℝ) ^ w.c * kSeries w (m + 1))] at heq
      rw [← coeff_kSeries, heq, map_add, map_add, hmul, coeff_X_pow_mul', coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun j k ↦ coeff j (kSeries w m) *
            coeff k ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m))),
        Finset.sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero]
      simp only [coeff_kSeries]
    have hterm2 : (if w.c ≤ n then (kCount w (m + 1) (n - w.c) : ℝ) else 0) ≤
        (if w.c ≤ n then (kUpperLowerCount w h H (m + 1) (n - w.c) : ℝ) else 0) := by
      split_ifs with hcn
      · exact Nat.cast_le.mpr (ih (n - w.c) (by have := hw.abs_pos; omega) (m + 1))
      · exact le_rfl
    have hterm3 : (∑ j ∈ Finset.range n, (kCount w m j : ℝ) *
          coeff (n - j) ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m))) ≤
        ∑ j ∈ Finset.range n, (kUpperLowerCount w h H m j : ℝ) *
          coeff (n - j) ((X : PowerSeries ℝ) ^ w.d *
            (lInfSeries w + lUpperLowerSeries w h H m)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hk_le : (kCount w m j : ℝ) ≤ kUpperLowerCount w h H m j :=
        Nat.cast_le.mpr (ih j hj_lt m)
      have hg_nonneg : 0 ≤ coeff (n - j)
          ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m)) := by
        rw [coeff_X_pow_mul']
        split_ifs
        · exact add_nonneg (coeff_nonneg _ _) (coeff_nonneg _ _)
        · exact le_rfl
      have hg_le : coeff (n - j) ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lSeries w m)) ≤
          coeff (n - j) ((X : PowerSeries ℝ) ^ w.d *
            (lInfSeries w + lUpperLowerSeries w h H m)) := by
        rw [coeff_X_pow_mul', coeff_X_pow_mul']
        split_ifs
        · simp only [map_add]
          linarith [coeff_lSeries_le_lUpperLowerSeries w h H m (n - j - w.d)]
        · exact le_rfl
      exact mul_le_mul hk_le hg_le hg_nonneg (Nat.cast_nonneg _)
    have hRHS : (kCount w m n : ℝ) ≤ kUpperLowerCount w h H m n := by
      rw [heq', kUpperLowerCount_eq]
      push_cast [varTailCount]
      have hvt : coeff n (varTailSeries w m) =
          if w.a + w.b * m ≤ n ∧ w.b ∣ (n - w.a) then 1 else 0 := coeff_varTailSeries w m n
      rw [hvt]
      have hsum : (∑ j ∈ Finset.range n, (kUpperLowerCount w h H m j : ℝ) *
          coeff (n - j) ((X : PowerSeries ℝ) ^ w.d *
            (lInfSeries w + lUpperLowerSeries w h H m))) =
          ∑ j ∈ Finset.range n, (kUpperLowerCount w h H m j : ℝ) *
            (gUpperLowerCount w h H m (n - j) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_gUpperLowerSeries]
      linarith
    exact Nat.cast_le.mp hRHS

/-- `[z^n] K_m(z) ≤ [z^n] K_m^{(h,H)}(z)` (`arxiv_ver.tex:638`). -/
theorem coeff_kSeries_le_kUpperLowerSeries (w : SizeWeights) [IsAdmissible w] (h H m n : ℕ) :
    coeff n (kSeries w m) ≤ coeff n (kUpperLowerSeries w h H m) := by
  rw [coeff_kSeries, coeff_kUpperLowerSeries, Nat.cast_le]
  exact kCount_le_kUpperLowerCount w h H n m

/-- Every variable `S^k 0` with `m ≤ k` gives `[z^{a+bk}] K_m^{(h,H)}(z) > 0`. -/
theorem coeff_kUpperLowerSeries_pos_at_var (w : SizeWeights) [IsAdmissible w] (h H : ℕ)
    {m k : ℕ} (hk : m ≤ k) : 0 < coeff (w.a + w.b * k) (kUpperLowerSeries w h H m) :=
  lt_of_lt_of_le (coeff_kSeries_pos_at_var w hk)
    (coeff_kSeries_le_kUpperLowerSeries w h H m (w.a + w.b * k))

end Papers.arxiv_1509_06139
