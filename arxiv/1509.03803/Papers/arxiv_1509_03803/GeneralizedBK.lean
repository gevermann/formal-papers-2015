module

public import Papers.arxiv_1509_03803.Normalization

/-!
# Generalized Bender-Knuth involutions on skew reverse plane partitions

This module reduces the generalized Bender-Knuth involution on arbitrary skew reverse plane
partitions to the 12-rpp involution `BoundedSkewRPP.twelveBK`, following Sections 3.2 and 3.3 of
Pavel Galashin, Darij Grinberg, and Gaku Liu, *Refined dual stable Grothendieck polynomials and
generalized Bender-Knuth involutions* (`arXiv:1509.03803v2`, `groth1.tex`).

As in `Papers.arxiv_1509_03803.ReversePlanePartition`, `Papers.arxiv_1509_03803.TwelveTable`, and
`Papers.arxiv_1509_03803.Normalization`, rows, columns, and entries are 0-indexed `ℕ`: the
involution `T.genBK i` acts on the strip of cells with entries in `{i, i + 1}` (corresponding to
`{i, i + 1} ⊆ ℕ₊` in the source), shifting those entries down by `i` into `{0, 1}`, applying
`BoundedSkewRPP.twelveBK`, shifting back by `+ i`, and leaving all other entries unchanged.

## Main declarations

* `SkewReversePlanePartition.stripInner`, `SkewReversePlanePartition.stripOuter`,
  `SkewReversePlanePartition.mem_strip_sdiff_iff`: the Young diagrams carving out the skew strip
  of cells with entries in `{i, i + 1}`.
* `SkewReversePlanePartition.extractStrip`: extraction of the `{i, i + 1}` strip as a 12-rpp
  `BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i)`.
* `SkewReversePlanePartition.genBK`: the generalized Bender-Knuth involution on skew reverse plane
  partitions, together with `genBK_genBK`, `genBK_involutive`, `genBKEquiv`, `ceq_genBK`,
  `ircont_genBK_apply`, `ircont_genBK`, `genBK_zero_of_boundedTwo`, `genBK_mem_bounded`,
  `genBK_isColStrict`, and `genBK_castCells`.
* `exists_genBK_involution`: existence of an involution on `SkewReversePlanePartition inner outer`
  preserving `ceq` and acting on `ircont` by swapping `i` and `i + 1`.

## Source correspondence (`groth1.tex`)

* Section 3.2 (Theorem 3.4, lines 666–670): `exists_genBK_involution`.
* Section 3.3 (reduction of Theorem 3.4 to Lemma 3.5, lines 720–732):
  `SkewReversePlanePartition.stripInner`, `SkewReversePlanePartition.stripOuter`,
  `SkewReversePlanePartition.extractStrip`, `SkewReversePlanePartition.genBK`, and its
  involution and statistic-preservation theorems.
-/

public section

namespace Papers.arxiv_1509_03803

namespace SkewReversePlanePartition

variable {inner outer : YoungDiagram}

/-! ### Strip subdiagrams -/

/-- The inner Young diagram of the `{i, i + 1}` strip of `T`: cells of `outer` lying either in
`inner` or having entry strictly less than `i`. -/
def stripInner (T : SkewReversePlanePartition inner outer) (i : ℕ) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ c ∈ inner ∨ T c.1 c.2 < i
  isLowerSet := by
    intro c₂ c₁ hle hc₂
    rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₂ ⊢
    have hle' : c₁.1 ≤ c₂.1 ∧ c₁.2 ≤ c₂.2 := Prod.le_def.mp hle
    exact ⟨outer.up_left_mem hle'.1 hle'.2 hc₂.1,
      hc₂.2.imp (inner.up_left_mem hle'.1 hle'.2)
        (fun hlt ↦ (T.entry_le_of_le hle'.1 hle'.2 hc₂.1).trans_lt hlt)⟩

/-- The outer Young diagram of the `{i, i + 1}` strip of `T`: cells of `outer` lying either in
`inner` or having entry at most `i + 1`. -/
def stripOuter (T : SkewReversePlanePartition inner outer) (i : ℕ) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ c ∈ inner ∨ T c.1 c.2 ≤ i + 1
  isLowerSet := by
    intro c₂ c₁ hle hc₂
    rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₂ ⊢
    have hle' : c₁.1 ≤ c₂.1 ∧ c₁.2 ≤ c₂.2 := Prod.le_def.mp hle
    exact ⟨outer.up_left_mem hle'.1 hle'.2 hc₂.1,
      hc₂.2.imp (inner.up_left_mem hle'.1 hle'.2)
        (fun hleT ↦ (T.entry_le_of_le hle'.1 hle'.2 hc₂.1).trans hleT)⟩

/-- Unfolds the cell set of `SkewReversePlanePartition.stripInner`. -/
theorem stripInner_def (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.stripInner i).cells = outer.cells.filter fun c ↦ c ∈ inner ∨ T c.1 c.2 < i := (rfl)

/-- Unfolds the cell set of `SkewReversePlanePartition.stripOuter`. -/
theorem stripOuter_def (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.stripOuter i).cells = outer.cells.filter fun c ↦ c ∈ inner ∨ T c.1 c.2 ≤ i + 1 := (rfl)

/-- Membership characterization for `SkewReversePlanePartition.stripInner`. -/
@[simp, grind =]
theorem mem_stripInner {T : SkewReversePlanePartition inner outer} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ T.stripInner i ↔ c ∈ outer ∧ (c ∈ inner ∨ T c.1 c.2 < i) := by
  rw [← YoungDiagram.mem_cells, stripInner_def, Finset.mem_filter, YoungDiagram.mem_cells]

/-- Membership characterization for `SkewReversePlanePartition.stripOuter`. -/
@[simp, grind =]
theorem mem_stripOuter {T : SkewReversePlanePartition inner outer} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ T.stripOuter i ↔ c ∈ outer ∧ (c ∈ inner ∨ T c.1 c.2 ≤ i + 1) := by
  rw [← YoungDiagram.mem_cells, stripOuter_def, Finset.mem_filter, YoungDiagram.mem_cells]

/-- The original inner diagram is contained in `T.stripInner i`. -/
theorem inner_le_stripInner (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    inner ≤ T.stripInner i :=
  fun _ hc ↦ mem_stripInner.mpr ⟨T.le hc, Or.inl hc⟩

/-- The inner strip diagram is contained in the outer strip diagram. -/
theorem stripInner_le_stripOuter (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    T.stripInner i ≤ T.stripOuter i := fun _ hc ↦ by
  rw [mem_stripInner] at hc
  exact mem_stripOuter.mpr ⟨hc.1, hc.2.imp id fun h ↦ by omega⟩

/-- The outer strip diagram is contained in the original outer diagram. -/
theorem stripOuter_le_outer (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    T.stripOuter i ≤ outer :=
  fun _ hc ↦ (mem_stripOuter.mp hc).1

/-- A cell belongs to the skew strip `(T.stripOuter i).cells \ (T.stripInner i).cells` if and only
if it is a skew cell of `outer / inner` whose entry in `T` is `i` or `i + 1`. -/
theorem mem_strip_sdiff_iff {T : SkewReversePlanePartition inner outer} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells ↔
      c ∈ outer.cells \ inner.cells ∧ (T c.1 c.2 = i ∨ T c.1 c.2 = i + 1) := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_stripOuter,
    mem_stripInner, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨ho, hi | hle⟩, hnot⟩
    · exact absurd ⟨ho, Or.inl hi⟩ hnot
    · have hge : ¬ T c.1 c.2 < i := fun hlt ↦ hnot ⟨ho, Or.inr hlt⟩
      exact ⟨⟨ho, fun hi ↦ hnot ⟨ho, Or.inl hi⟩⟩, by omega⟩
  · rintro ⟨⟨ho, hi⟩, hval⟩
    refine ⟨⟨ho, Or.inr (by omega)⟩, ?_⟩
    rintro ⟨_, hi' | hlt⟩ <;> [exact hi hi'; omega]

/-- Every cell of the `{i, i + 1}` strip is a skew cell of `outer / inner`. -/
theorem strip_sdiff_subset (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.stripOuter i).cells \ (T.stripInner i).cells ⊆ outer.cells \ inner.cells :=
  fun _ hc ↦ (mem_strip_sdiff_iff.mp hc).1

/-- At `i = 0`, the inner strip diagram coincides with `inner`. -/
@[simp]
theorem stripInner_zero (T : SkewReversePlanePartition inner outer) : T.stripInner 0 = inner := by
  refine SetLike.ext fun c ↦ ?_
  rw [mem_stripInner]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hlt ↦ absurd hlt (Nat.not_lt_zero _)),
    fun hc ↦ ⟨T.le hc, Or.inl hc⟩⟩

/-- For a 12-rpp `T`, the inner diagram of its `{0, 1}` strip is `inner`. -/
theorem stripInner_zero_eq_of_boundedTwo (T : BoundedSkewRPP 2 inner outer) :
    T.1.stripInner 0 = inner := T.1.stripInner_zero

/-- For a 12-rpp `T`, the outer diagram of its `{0, 1}` strip is `outer`. -/
theorem stripOuter_zero_eq_of_boundedTwo (T : BoundedSkewRPP 2 inner outer) :
    T.1.stripOuter 0 = outer := by
  refine SetLike.ext fun c ↦ ?_
  rw [mem_stripOuter]
  refine ⟨fun h ↦ h.1, fun ho ↦ ⟨ho, ?_⟩⟩
  by_cases hi : c ∈ inner
  · exact Or.inl hi
  · have hlt := T.entry_lt (Finset.mem_sdiff.mpr ⟨ho, hi⟩); exact Or.inr (by omega)

/-! ### Strip extraction -/

private def extractStripEntry (T : SkewReversePlanePartition inner outer) (i r c : ℕ) : ℕ :=
  if (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells then T r c - i else 0

/-- Extracting the `{i, i + 1}` strip of a skew reverse plane partition `T` as a 12-rpp of skew
shape `(T.stripOuter i) / (T.stripInner i)`, with entries shifted down by `i`. -/
def extractStrip (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    BoundedSkewRPP 2 (T.stripInner i) (T.stripOuter i) :=
  ⟨{ entry := extractStripEntry T i
     le := T.stripInner_le_stripOuter i
     row_weak' := fun {r j₁ j₂} hj h₁ h₂ ↦ by
       have hc₁ : (r, j₁) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         Finset.mem_sdiff.mpr ⟨(T.stripOuter i).up_left_mem le_rfl hj.le h₂, h₁⟩
       have hc₂ : (r, j₂) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ ((T.stripInner i).up_left_mem le_rfl hj.le hin)⟩
       simp only [extractStripEntry, hc₁, hc₂, ↓reduceIte]
       exact Nat.sub_le_sub_right (T.row_weak hj (T.stripOuter_le_outer i h₂)) i
     col_weak' := fun {i₁ i₂ c} hi h₁ h₂ ↦ by
       have hc₁ : (i₁, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         Finset.mem_sdiff.mpr ⟨(T.stripOuter i).up_left_mem hi.le le_rfl h₂, h₁⟩
       have hc₂ : (i₂, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ ((T.stripInner i).up_left_mem hi.le le_rfl hin)⟩
       simp only [extractStripEntry, hc₁, hc₂, ↓reduceIte]
       exact Nat.sub_le_sub_right (T.col_weak hi (T.stripOuter_le_outer i h₂)) i
     zeros_inner' := fun {r c} h ↦ by
       have hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         fun hs ↦ (Finset.mem_sdiff.mp hs).2 h
       simp only [extractStripEntry, hc, ↓reduceIte]
     zeros' := fun {r c} h ↦ by
       have hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
         fun hs ↦ h (Finset.mem_sdiff.mp hs).1
       simp only [extractStripEntry, hc, ↓reduceIte] },
   fun r c hc ↦ by
     change extractStripEntry T i r c < 2
     simp only [extractStripEntry, hc, ↓reduceIte]
     have hval : T r c = i ∨ T r c = i + 1 := (mem_strip_sdiff_iff.mp hc).2
     omega⟩

/-- Entrywise formula for `SkewReversePlanePartition.extractStrip`. -/
theorem extractStrip_apply (T : SkewReversePlanePartition inner outer) (i r c : ℕ) :
    (T.extractStrip i).1 r c =
      if (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells then T r c - i else 0 := (rfl)

/-- On a cell in the `{i, i + 1}` strip, `T.extractStrip i` shifts the entry down by `i`. -/
theorem extractStrip_apply_of_mem_strip (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (hc : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells) :
    (T.extractStrip i).1 r c = T r c - i := by
  simp only [extractStrip_apply, hc, ↓reduceIte]

/-- Outside the `{i, i + 1}` strip, `T.extractStrip i` vanishes. -/
theorem extractStrip_apply_of_notMem_strip (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells) :
    (T.extractStrip i).1 r c = 0 := by
  simp only [extractStrip_apply, hc, ↓reduceIte]

/-- The redundant cells of the extracted `{i, i + 1}` strip are precisely the redundant cells of
`T` lying inside that strip. -/
theorem redundantCells_extractStrip (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.extractStrip i).1.redundantCells =
      T.redundantCells.filter fun c ↦ c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells := by
  ext c
  rw [mem_redundantCells, Finset.mem_filter, mem_redundantCells]
  constructor
  · rintro ⟨hc₁, hc₂, heq⟩
    rw [T.extractStrip_apply_of_mem_strip hc₁, T.extractStrip_apply_of_mem_strip hc₂] at heq
    obtain ⟨hskew₁, hval₁⟩ := mem_strip_sdiff_iff.mp hc₁
    obtain ⟨hskew₂, hval₂⟩ := mem_strip_sdiff_iff.mp hc₂
    dsimp only at hval₂
    exact ⟨⟨hskew₁, hskew₂, by omega⟩, hc₁⟩
  · rintro ⟨⟨hskew₁, hskew₂, heq⟩, hc₁⟩
    have hc₂ : (c.1 + 1, c.2) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      mem_strip_sdiff_iff.mpr ⟨hskew₂, heq ▸ (mem_strip_sdiff_iff.mp hc₁).2⟩
    refine ⟨hc₁, hc₂, ?_⟩
    rw [T.extractStrip_apply_of_mem_strip hc₁, T.extractStrip_apply_of_mem_strip hc₂, heq]

private lemma mem_colLetterPairs_extractStrip_of_lt_two
    (T : SkewReversePlanePartition inner outer) (i j : ℕ) {b : ℕ} (hb : b < 2) :
    (j, b) ∈ (T.extractStrip i).1.colLetterPairs ↔ (j, i + b) ∈ T.colLetterPairs := by
  rw [mem_colLetterPairs, mem_colLetterPairs]; dsimp only
  constructor
  · rintro ⟨r, hr, hval⟩
    rw [T.extractStrip_apply_of_mem_strip hr] at hval
    obtain ⟨hskew, hTr⟩ := mem_strip_sdiff_iff.mp hr
    dsimp only at hTr
    exact ⟨r, hskew, by omega⟩
  · rintro ⟨r, hr, hval⟩
    have hstrip : (r, j) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      mem_strip_sdiff_iff.mpr ⟨hr, by dsimp only; omega⟩
    exact ⟨r, hstrip, by rw [T.extractStrip_apply_of_mem_strip hstrip]; omega⟩

private lemma ircont_extractStrip_of_lt_two (T : SkewReversePlanePartition inner outer)
    (i : ℕ) {b : ℕ} (hb : b < 2) :
    (T.extractStrip i).1.ircont b = T.ircont (i + b) := by
  rw [ircont_apply, ircont_apply]
  refine Finset.card_nbij' (fun p ↦ (p.1, i + b)) (fun p ↦ (p.1, b))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨(T.mem_colLetterPairs_extractStrip_of_lt_two i p.1 hb).mp (hp.2 ▸ hp.1), rfl⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨(T.mem_colLetterPairs_extractStrip_of_lt_two i p.1 hb).mpr (hp.2 ▸ hp.1), rfl⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hp; exact Prod.ext rfl hp.2.symm
  · rw [Finset.mem_coe, Finset.mem_filter] at hp; exact Prod.ext rfl hp.2.symm

/-- The letter `0` irredundant content of `T.extractStrip i` equals `T.ircont i`. -/
theorem ircont_extractStrip_zero (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.extractStrip i).1.ircont 0 = T.ircont i := by
  simpa only [Nat.add_zero] using T.ircont_extractStrip_of_lt_two i zero_lt_two

/-- The letter `1` irredundant content of `T.extractStrip i` equals `T.ircont (i + 1)`. -/
theorem ircont_extractStrip_one (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.extractStrip i).1.ircont 1 = T.ircont (i + 1) :=
  T.ircont_extractStrip_of_lt_two i one_lt_two

/-! ### Generalized Bender-Knuth involution `genBK` -/

private noncomputable def genBKEntry (T : SkewReversePlanePartition inner outer)
    (i r c : ℕ) : ℕ :=
  if (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells then
    (T.extractStrip i).twelveBK.1 r c + i
  else T r c

private lemma genBKEntry_le_of_le (T : SkewReversePlanePartition inner outer) (i : ℕ)
    {r₁ r₂ c₁ c₂ : ℕ} (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂)
    (h₁ : (r₁, c₁) ∉ inner) (h₂ : (r₂, c₂) ∈ outer) :
    genBKEntry T i r₁ c₁ ≤ genBKEntry T i r₂ c₂ := by
  by_cases hs₁ : (r₁, c₁) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · by_cases hs₂ : (r₂, c₂) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
    · simp only [genBKEntry, hs₁, hs₂, ↓reduceIte]
      exact Nat.add_le_add_right
        ((T.extractStrip i).twelveBK.1.entry_le_of_le hr hc (Finset.mem_sdiff.mp hs₂).1) i
    · simp only [genBKEntry, hs₁, hs₂, ↓reduceIte]
      have hnot_in₂ : (r₂, c₂) ∉ T.stripInner i :=
        fun hin ↦ (Finset.mem_sdiff.mp hs₁).2 ((T.stripInner i).up_left_mem hr hc hin)
      have hnot_out₂ : (r₂, c₂) ∉ T.stripOuter i :=
        fun hout ↦ hs₂ (Finset.mem_sdiff.mpr ⟨hout, hnot_in₂⟩)
      have hgt : ¬ T r₂ c₂ ≤ i + 1 := fun hle ↦ hnot_out₂ (mem_stripOuter.mpr ⟨h₂, Or.inr hle⟩)
      have hlt := (T.extractStrip i).twelveBK.entry_lt hs₁
      omega
  · by_cases hs₂ : (r₂, c₂) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
    · simp only [genBKEntry, hs₁, hs₂, ↓reduceIte]
      have hout₁ := (T.stripOuter i).up_left_mem hr hc (Finset.mem_sdiff.mp hs₂).1
      have hin₁ : (r₁, c₁) ∈ T.stripInner i := by
        by_contra hnot; exact hs₁ (Finset.mem_sdiff.mpr ⟨hout₁, hnot⟩)
      have hlt : T r₁ c₁ < i := (mem_stripInner.mp hin₁).2.resolve_left h₁
      omega
    · simp only [genBKEntry, hs₁, hs₂, ↓reduceIte]; exact T.entry_le_of_le hr hc h₂

/-- The **generalized Bender-Knuth involution** on skew reverse plane partitions at index `i`:
extracts the `{i, i + 1}` strip as a 12-rpp, applies `BoundedSkewRPP.twelveBK`, shifts entries
back by `+ i`, and leaves all entries outside the strip unchanged. -/
noncomputable def genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    SkewReversePlanePartition inner outer where
  entry := genBKEntry T i
  le := T.le
  row_weak' hj h₁ h₂ := genBKEntry_le_of_le T i le_rfl hj.le h₁ h₂
  col_weak' hi h₁ h₂ := genBKEntry_le_of_le T i hi.le le_rfl h₁ h₂
  zeros_inner' {r c} h := by
    have hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      fun hs ↦ (Finset.mem_sdiff.mp hs).2 (T.inner_le_stripInner i h)
    simp only [genBKEntry, hc, ↓reduceIte]; exact T.zeros_of_mem_inner h
  zeros' {r c} h := by
    have hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells :=
      fun hs ↦ h (T.stripOuter_le_outer i (Finset.mem_sdiff.mp hs).1)
    simp only [genBKEntry, hc, ↓reduceIte]; exact T.zeros h

/-- Entrywise defining formula for `SkewReversePlanePartition.genBK`. -/
theorem genBK_def (T : SkewReversePlanePartition inner outer) (i r c : ℕ) :
    T.genBK i r c =
      if (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells then
        (T.extractStrip i).twelveBK.1 r c + i
      else T r c := (rfl)

/-- Value of `T.genBK i` on a cell in the `{i, i + 1}` strip. -/
theorem genBK_apply_of_mem_strip (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (hc : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells) :
    T.genBK i r c = (T.extractStrip i).twelveBK.1 r c + i := by
  simp only [genBK_def, hc, ↓reduceIte]

/-- `T.genBK i` leaves entries outside the `{i, i + 1}` strip unchanged. -/
theorem genBK_apply_of_notMem_strip (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (hc : (r, c) ∉ (T.stripOuter i).cells \ (T.stripInner i).cells) :
    T.genBK i r c = T r c := by
  simp only [genBK_def, hc, ↓reduceIte]

/-- `T.genBK i` fixes every cell whose entry is strictly smaller than `i`. -/
theorem genBK_apply_of_lt (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (h : T r c < i) : T.genBK i r c = T r c :=
  T.genBK_apply_of_notMem_strip fun hc ↦ by
    have hval : T r c = i ∨ T r c = i + 1 := (mem_strip_sdiff_iff.mp hc).2; omega

/-- `T.genBK i` fixes every cell whose entry is strictly greater than `i + 1`. -/
theorem genBK_apply_of_gt (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (h : i + 1 < T r c) : T.genBK i r c = T r c :=
  T.genBK_apply_of_notMem_strip fun hc ↦ by
    have hval : T r c = i ∨ T r c = i + 1 := (mem_strip_sdiff_iff.mp hc).2; omega

/-- On a cell in the `{i, i + 1}` strip, `T.genBK i` takes value `i` or `i + 1`. -/
theorem genBK_mem_strip_eq (T : SkewReversePlanePartition inner outer) {i r c : ℕ}
    (hc : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells) :
    T.genBK i r c = i ∨ T.genBK i r c = i + 1 := by
  rw [T.genBK_apply_of_mem_strip hc]; have hlt := (T.extractStrip i).twelveBK.entry_lt hc; omega

/-- `T.genBK i` preserves the inner diagram of the `{i, i + 1}` strip. -/
@[simp]
theorem stripInner_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).stripInner i = T.stripInner i := by
  refine SetLike.ext fun c ↦ ?_
  rw [mem_stripInner, mem_stripInner]
  by_cases hs : c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hT := (mem_strip_sdiff_iff.mp hs).2
    have hB := T.genBK_mem_strip_eq hs
    have hni : c ∉ inner := (Finset.mem_sdiff.mp (mem_strip_sdiff_iff.mp hs).1).2
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (absurd · hni) (by omega),
      fun ⟨_, h⟩ ↦ h.elim (absurd · hni) (by omega)⟩
  · rw [T.genBK_apply_of_notMem_strip hs]

/-- `T.genBK i` preserves the outer diagram of the `{i, i + 1}` strip. -/
@[simp]
theorem stripOuter_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).stripOuter i = T.stripOuter i := by
  refine SetLike.ext fun c ↦ ?_
  rw [mem_stripOuter, mem_stripOuter]
  by_cases hs : c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hT := (mem_strip_sdiff_iff.mp hs).2
    have hB := T.genBK_mem_strip_eq hs
    have ho : c ∈ outer := (Finset.mem_sdiff.mp (mem_strip_sdiff_iff.mp hs).1).1
    exact ⟨fun _ ↦ ⟨ho, Or.inr (by omega)⟩, fun _ ↦ ⟨ho, Or.inr (by omega)⟩⟩
  · rw [T.genBK_apply_of_notMem_strip hs]

/-- Extracting the `{i, i + 1}` strip after `T.genBK i` yields the `twelveBK` image of
`T.extractStrip i`, transferred along `BoundedSkewRPP.castCells`. -/
theorem extractStrip_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).extractStrip i =
      BoundedSkewRPP.castCells
        (by rw [stripOuter_genBK, stripInner_genBK])
        (T.stripInner_le_stripOuter i)
        ((T.genBK i).stripInner_le_stripOuter i)
        (T.extractStrip i).twelveBK := by
  refine BoundedSkewRPP.ext fun r c hc ↦ ?_
  have hc' : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells := by
    simpa only [stripOuter_genBK, stripInner_genBK] using hc
  rw [(T.genBK i).extractStrip_apply_of_mem_strip hc, T.genBK_apply_of_mem_strip hc',
    BoundedSkewRPP.castCells_apply, Nat.add_sub_cancel]

/-- Pointwise form of `extractStrip_genBK`. -/
theorem extractStrip_genBK_apply (T : SkewReversePlanePartition inner outer) (i r c : ℕ) :
    ((T.genBK i).extractStrip i).1 r c = (T.extractStrip i).twelveBK.1 r c := by
  rw [extractStrip_genBK, BoundedSkewRPP.castCells_apply]

/-- Applying `genBK i` twice returns the original skew reverse plane partition. -/
@[simp, grind =]
theorem genBK_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).genBK i = T := by
  have hcells : (T.stripOuter i).cells \ (T.stripInner i).cells =
      ((T.genBK i).stripOuter i).cells \ ((T.genBK i).stripInner i).cells := by
    rw [stripOuter_genBK, stripInner_genBK]
  have htwelve : ((T.genBK i).extractStrip i).twelveBK =
      BoundedSkewRPP.castCells hcells (T.stripInner_le_stripOuter i)
        ((T.genBK i).stripInner_le_stripOuter i) (T.extractStrip i) := by
    rw [extractStrip_genBK, BoundedSkewRPP.twelveBK_castCells, BoundedSkewRPP.twelveBK_twelveBK]
  refine ext fun r c ↦ ?_
  by_cases hc : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hc' : (r, c) ∈ ((T.genBK i).stripOuter i).cells \ ((T.genBK i).stripInner i).cells :=
      hcells ▸ hc
    rw [(T.genBK i).genBK_apply_of_mem_strip hc', htwelve, BoundedSkewRPP.castCells_apply,
      T.extractStrip_apply_of_mem_strip hc]
    have hval : T r c = i ∨ T r c = i + 1 := (mem_strip_sdiff_iff.mp hc).2; omega
  · have hc' : (r, c) ∉ ((T.genBK i).stripOuter i).cells \ ((T.genBK i).stripInner i).cells :=
      hcells ▸ hc
    rw [(T.genBK i).genBK_apply_of_notMem_strip hc', T.genBK_apply_of_notMem_strip hc]

/-- `genBK` is an involution on skew reverse plane partitions of any skew shape
`outer / inner`. -/
theorem genBK_involutive (inner outer : YoungDiagram) (i : ℕ) :
    Function.Involutive (fun T : SkewReversePlanePartition inner outer ↦ T.genBK i) :=
  fun T ↦ T.genBK_genBK i

/-- The generalized Bender-Knuth involution packaged as a permutation of
`SkewReversePlanePartition inner outer`. -/
noncomputable def genBKEquiv (inner outer : YoungDiagram) (i : ℕ) :
    Equiv.Perm (SkewReversePlanePartition inner outer) :=
  (genBK_involutive inner outer i).toPerm

/-- Evaluating `genBKEquiv` applies `genBK`. -/
@[simp, grind =]
theorem genBKEquiv_apply (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    genBKEquiv inner outer i T = T.genBK i := (rfl)

/-- `genBKEquiv` is self-inverse. -/
@[simp, grind =]
theorem genBKEquiv_symm (inner outer : YoungDiagram) (i : ℕ) :
    (genBKEquiv inner outer i).symm = genBKEquiv inner outer i := (rfl)

private lemma val_castCells_eq {n : ℕ} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)
    (U : BoundedSkewRPP n inner₁ outer₁) :
    (BoundedSkewRPP.castCells h hle₁ hle₂ U).1 = castCells h hle₁ hle₂ U.1 :=
  ext fun _ _ ↦ by rw [BoundedSkewRPP.castCells_apply, castCells_apply]

private lemma ceq_split_strip (T : SkewReversePlanePartition inner outer) (i r : ℕ) :
    T.ceq r = (T.extractStrip i).1.ceq r +
      ((T.redundantCells.filter fun c ↦ c.1 = r).filter
        fun c ↦ c ∉ (T.stripOuter i).cells \ (T.stripInner i).cells).card := by
  rw [ceq_apply, ceq_apply, ← Finset.card_filter_add_card_filter_not
    (fun c ↦ c ∈ (T.stripOuter i).cells \ (T.stripInner i).cells)
    (s := T.redundantCells.filter fun c ↦ c.1 = r)]
  congr 1
  rw [redundantCells_extractStrip, Finset.filter_filter, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_comm)

/-- `genBK` preserves the column equalities vector `ceq`. -/
@[simp, grind =]
theorem ceq_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).ceq = T.ceq := by
  ext r
  rw [(T.genBK i).ceq_split_strip i r, T.ceq_split_strip i r]
  have h1 : ((T.genBK i).extractStrip i).1.ceq r = (T.extractStrip i).1.ceq r := by
    rw [extractStrip_genBK, val_castCells_eq, ceq_castCells, BoundedSkewRPP.ceq_twelveBK]
  have h2 : (((T.genBK i).redundantCells.filter fun c ↦ c.1 = r).filter
        fun c ↦ c ∉ ((T.genBK i).stripOuter i).cells \ ((T.genBK i).stripInner i).cells) =
      ((T.redundantCells.filter fun c ↦ c.1 = r).filter
        fun c ↦ c ∉ (T.stripOuter i).cells \ (T.stripInner i).cells) := by
    simp only [stripOuter_genBK, stripInner_genBK]
    ext c
    simp only [Finset.mem_filter, mem_redundantCells]
    have himp : ∀ U : SkewReversePlanePartition inner outer,
        ((c ∈ outer.cells \ inner.cells ∧ (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧
          U c.1 c.2 = U (c.1 + 1) c.2) ∧ c.1 = r) ∧
          c ∉ (U.stripOuter i).cells \ (U.stripInner i).cells →
        ((c ∈ outer.cells \ inner.cells ∧ (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧
          U.genBK i c.1 c.2 = U.genBK i (c.1 + 1) c.2) ∧ c.1 = r) ∧
          c ∉ (U.stripOuter i).cells \ (U.stripInner i).cells := by
      rintro U ⟨⟨⟨hc₁, hc₂, heq⟩, hcr⟩, hns₁⟩
      have hns₂ : (c.1 + 1, c.2) ∉ (U.stripOuter i).cells \ (U.stripInner i).cells := fun hs₂ ↦
        hns₁ (mem_strip_sdiff_iff.mpr ⟨hc₁, heq.symm ▸ (mem_strip_sdiff_iff.mp hs₂).2⟩)
      exact ⟨⟨⟨hc₁, hc₂, by
        rw [U.genBK_apply_of_notMem_strip hns₁, U.genBK_apply_of_notMem_strip hns₂, heq]⟩,
        hcr⟩, hns₁⟩
    refine ⟨fun h ↦ ?_, himp T⟩
    have h' := himp (T.genBK i) (by simpa only [stripOuter_genBK, stripInner_genBK] using h)
    simpa only [genBK_genBK, stripOuter_genBK, stripInner_genBK] using h'
  rw [h1, h2]

/-- `genBK i` acts on the irredundant content `ircont` by transposing letters `i` and `i + 1`. -/
theorem ircont_genBK_apply (T : SkewReversePlanePartition inner outer) (i k : ℕ) :
    (T.genBK i).ircont k = T.ircont (Equiv.swap i (i + 1) k) := by
  by_cases hki : k = i
  · rw [hki, Equiv.swap_apply_left, ← (T.genBK i).ircont_extractStrip_zero i, extractStrip_genBK,
      val_castCells_eq, ircont_castCells, BoundedSkewRPP.ircont_twelveBK_zero,
      T.ircont_extractStrip_one i]
  · by_cases hki1 : k = i + 1
    · rw [hki1, Equiv.swap_apply_right, ← (T.genBK i).ircont_extractStrip_one i,
        extractStrip_genBK, val_castCells_eq, ircont_castCells,
        BoundedSkewRPP.ircont_twelveBK_one, T.ircont_extractStrip_zero i]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hki1, ircont_apply, ircont_apply]
      refine congrArg Finset.card ?_
      ext p; simp only [Finset.mem_filter, mem_colLetterPairs]
      constructor
      · rintro ⟨⟨r, hr, hval⟩, hpk⟩
        refine ⟨⟨r, hr, ?_⟩, hpk⟩
        by_cases hs : (r, p.1) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
        · have hB := T.genBK_mem_strip_eq hs; omega
        · rwa [T.genBK_apply_of_notMem_strip hs] at hval
      · rintro ⟨⟨r, hr, hval⟩, hpk⟩
        refine ⟨⟨r, hr, ?_⟩, hpk⟩
        by_cases hs : (r, p.1) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
        · have hT : T r p.1 = i ∨ T r p.1 = i + 1 := (mem_strip_sdiff_iff.mp hs).2; omega
        · rwa [T.genBK_apply_of_notMem_strip hs]

/-- Functional form of `ircont_genBK_apply`: `genBK i` pushes `ircont` forward along the
transposition `Equiv.swap i (i + 1)`. -/
@[simp, grind =]
theorem ircont_genBK (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    (T.genBK i).ircont = T.ircont.equivMapDomain (Equiv.swap i (i + 1)) := by
  ext k; rw [ircont_genBK_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap]

/-- On a 12-rpp `T`, `T.1.genBK 0` coincides with `T.twelveBK.1`. -/
theorem genBK_zero_of_boundedTwo (T : BoundedSkewRPP 2 inner outer) :
    T.1.genBK 0 = T.twelveBK.1 := by
  have hcells : outer.cells \ inner.cells =
      (T.1.stripOuter 0).cells \ (T.1.stripInner 0).cells := by
    rw [stripOuter_zero_eq_of_boundedTwo, stripInner_zero_eq_of_boundedTwo]
  have hextract : T.1.extractStrip 0 =
      BoundedSkewRPP.castCells hcells T.1.le (T.1.stripInner_le_stripOuter 0) T :=
    BoundedSkewRPP.ext fun r c hc ↦ by
      rw [T.1.extractStrip_apply_of_mem_strip hc, BoundedSkewRPP.castCells_apply, Nat.sub_zero]
  have htwelve : (T.1.extractStrip 0).twelveBK =
      BoundedSkewRPP.castCells hcells T.1.le (T.1.stripInner_le_stripOuter 0) T.twelveBK := by
    rw [hextract, BoundedSkewRPP.twelveBK_castCells]
  refine ext fun r c ↦ ?_
  by_cases hc : (r, c) ∈ outer.cells \ inner.cells
  · have hc' : (r, c) ∈ (T.1.stripOuter 0).cells \ (T.1.stripInner 0).cells := hcells ▸ hc
    rw [T.1.genBK_apply_of_mem_strip hc', htwelve, BoundedSkewRPP.castCells_apply, Nat.add_zero]
  · rw [(T.1.genBK 0).zeros_of_notMem_sdiff hc, T.twelveBK.1.zeros_of_notMem_sdiff hc]

/-- If `i + 1 < n`, then `genBK i` preserves the entry bound `< n` on skew cells. -/
theorem genBK_mem_bounded {n : ℕ} {T : SkewReversePlanePartition inner outer} {i : ℕ}
    (hi : i + 1 < n) (hT : ∀ r c, (r, c) ∈ outer.cells \ inner.cells → T r c < n) :
    ∀ r c, (r, c) ∈ outer.cells \ inner.cells → T.genBK i r c < n := fun r c hc ↦ by
  by_cases hs : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · rw [T.genBK_apply_of_mem_strip hs]; have hlt := (T.extractStrip i).twelveBK.entry_lt hs; omega
  · rw [T.genBK_apply_of_notMem_strip hs]; exact hT r c hc

/-- `genBK i` preserves column strictness (`ceq = 0`). -/
theorem genBK_isColStrict {T : SkewReversePlanePartition inner outer} (i : ℕ)
    (h : T.ceq = 0) : (T.genBK i).ceq = 0 := by
  rw [ceq_genBK, h]

/-- `genBK i` depends only on the skew cell set `outer.cells \ inner.cells`, commuting with
`SkewReversePlanePartition.castCells`. -/
theorem genBK_castCells {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h : outer₁.cells \ inner₁.cells = outer₂.cells \ inner₂.cells)
    (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂)
    (T : SkewReversePlanePartition inner₁ outer₁) (i : ℕ) :
    (castCells h hle₁ hle₂ T).genBK i = castCells h hle₁ hle₂ (T.genBK i) := by
  have hstrip : (T.stripOuter i).cells \ (T.stripInner i).cells =
      ((castCells h hle₁ hle₂ T).stripOuter i).cells \
        ((castCells h hle₁ hle₂ T).stripInner i).cells := by
    ext c; simp only [mem_strip_sdiff_iff, h, castCells_apply]
  have hextract : (castCells h hle₁ hle₂ T).extractStrip i =
      BoundedSkewRPP.castCells hstrip (T.stripInner_le_stripOuter i)
        ((castCells h hle₁ hle₂ T).stripInner_le_stripOuter i) (T.extractStrip i) :=
    BoundedSkewRPP.ext fun r c hc ↦ by
      have hc' : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells := hstrip.symm ▸ hc
      rw [(castCells h hle₁ hle₂ T).extractStrip_apply_of_mem_strip hc,
        BoundedSkewRPP.castCells_apply, T.extractStrip_apply_of_mem_strip hc', castCells_apply]
  have htwelve : ((castCells h hle₁ hle₂ T).extractStrip i).twelveBK =
      BoundedSkewRPP.castCells hstrip (T.stripInner_le_stripOuter i)
        ((castCells h hle₁ hle₂ T).stripInner_le_stripOuter i) (T.extractStrip i).twelveBK := by
    rw [hextract, BoundedSkewRPP.twelveBK_castCells]
  refine ext fun r c ↦ ?_
  rw [castCells_apply]
  by_cases hc : (r, c) ∈ (T.stripOuter i).cells \ (T.stripInner i).cells
  · have hc' : (r, c) ∈ ((castCells h hle₁ hle₂ T).stripOuter i).cells \
        ((castCells h hle₁ hle₂ T).stripInner i).cells := hstrip ▸ hc
    rw [(castCells h hle₁ hle₂ T).genBK_apply_of_mem_strip hc', htwelve,
      BoundedSkewRPP.castCells_apply, T.genBK_apply_of_mem_strip hc]
  · have hc' : (r, c) ∉ ((castCells h hle₁ hle₂ T).stripOuter i).cells \
        ((castCells h hle₁ hle₂ T).stripInner i).cells := hstrip ▸ hc
    rw [(castCells h hle₁ hle₂ T).genBK_apply_of_notMem_strip hc', castCells_apply,
      T.genBK_apply_of_notMem_strip hc]

end SkewReversePlanePartition

/-! ### Existence of the generalized Bender-Knuth involution -/

/-- For every skew shape `outer / inner` and index `i : ℕ`, there exists an involution on
`SkewReversePlanePartition inner outer` preserving `ceq` and acting on `ircont` by transposing
the entries at `i` and `i + 1`. -/
theorem exists_genBK_involution (inner outer : YoungDiagram) (i : ℕ) :
    ∃ B : SkewReversePlanePartition inner outer → SkewReversePlanePartition inner outer,
      Function.Involutive B ∧
      (∀ T, (B T).ceq = T.ceq) ∧
      (∀ T k, (B T).ircont k = T.ircont (Equiv.swap i (i + 1) k)) :=
  ⟨fun T ↦ T.genBK i, SkewReversePlanePartition.genBK_involutive inner outer i,
    fun T ↦ T.ceq_genBK i, fun T k ↦ T.ircont_genBK_apply i k⟩

end Papers.arxiv_1509_03803
