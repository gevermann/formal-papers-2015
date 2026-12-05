module

public import Papers.arxiv_1509_03803.StructureComponents
public import Papers.arxiv_1509_03803.Normalization
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# 12-RPP Fibers, Column Restrictions, Tight Blocks, and `symHomogTwo`

Formalization of the 12-rpp fiber infrastructure, column restriction, representability, tight-block
uniqueness, all-mixed filling existence, and the two-variable complete homogeneous symmetric
polynomial `P_n(x_1, x_2)` from Sections 7.1–7.3 of Pavel Galashin, Darij Grinberg, and Gaku Liu,
*Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

Rows, columns, and entries are 0-indexed (`0` and `1` for `{1, 2}`). In a mixed column `k`,
`T.toTwelveTable.sep k ≥ 1` is the smallest skew row with entry `1`, while
`rowSupport inner outer i` collects columns containing both `(i, j)` and `(i + 1, j)`. Hence the
0-indexed separator list is `T.nrList = T.toTwelveTable.seplist.map (· - 1)`, satisfying
`T.toTwelveTable.seplist = T.nrList.map (· + 1)`.

## Main declarations

- `BoundedSkewRPP.nrCells`, `BoundedSkewRPP.nrList`, `BoundedSkewRPP.pureZeroCols`,
  `BoundedSkewRPP.pureOneCols`, `BoundedSkewRPP.mixedCols`, `RPP12Fiber`.
- `BoundedSkewRPP.restrictCols`, `BoundedSkewRPP.colType_restrictCols`,
  `BoundedSkewRPP.sep_restrictCols`, `BoundedSkewRPP.nrList_restrictCols`,
  `BoundedSkewRPP.nrList_eq_append_restrictCols`, `BoundedSkewRPP.card_pureZeroCols_restrictCols`,
  `BoundedSkewRPP.card_pureOneCols_restrictCols`,
  `BoundedSkewRPP.card_pureZeroCols_eq_add_restrictCols`.
- `isRepresentable_nrList`, `isEmpty_rpp12Fiber_of_not_isRepresentable`,
  `TwelveTable.colType_and_sep_of_tight`, `colType_and_sep_of_tight`, `entry_eq_of_tight`,
  `constZeroRPP`, `existsUnique_rpp12_of_allMixed`.
- `symHomogTwo`, `symHomogTwo_mul_sub`, `rename_swap_symHomogTwo`, `symHomogTwo_isSymmetric`.

## Source correspondence (`groth1.tex`, Section 7)

- Section 7.1 (lines 2738–2782, 2856–2866): `BoundedSkewRPP.nrCells`, `BoundedSkewRPP.nrList`,
  `RPP12Fiber`, `isRepresentable_nrList`, `isEmpty_rpp12Fiber_of_not_isRepresentable`,
  `colType_and_sep_of_tight`, `entry_eq_of_tight`.
- Section 7.1 & 7.3 (lines 2729, 3064–3065): `symHomogTwo`, `symHomogTwo_mul_sub`,
  `symHomogTwo_isSymmetric`, `existsUnique_rpp12_of_allMixed`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Non-Redundant `0`-Cells, `nrList`, Column Counts, and 12-RPP Fibers -/

section NrAndFiber

variable {inner outer : YoungDiagram}

namespace BoundedSkewRPP

/-- The set `NR(T)` of non-redundant `0`-cells of a 12-rpp `T` that are not lowest in their
columns: skew cells `(i, j)` with `(i + 1, j)` skew, `T i j = 0`, and `T (i + 1) j = 1`. -/
def nrCells (T : BoundedSkewRPP 2 inner outer) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).filter fun c ↦
    (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T.1 c.1 c.2 = 0 ∧ T.1 (c.1 + 1) c.2 = 1

theorem nrCells_def (T : BoundedSkewRPP 2 inner outer) :
    T.nrCells = (outer.cells \ inner.cells).filter fun c ↦
      (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T.1 c.1 c.2 = 0 ∧ T.1 (c.1 + 1) c.2 = 1 :=
  (rfl)

@[simp, grind =]
theorem mem_nrCells {T : BoundedSkewRPP 2 inner outer} {c : ℕ × ℕ} :
    c ∈ T.nrCells ↔ c ∈ outer.cells \ inner.cells ∧
      (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T.1 c.1 c.2 = 0 ∧ T.1 (c.1 + 1) c.2 = 1 := by
  rw [nrCells_def, Finset.mem_filter]

/-- A cell `(i, j)` belongs to `T.nrCells` iff column `j` is mixed and
`i = T.toTwelveTable.sep j - 1`. -/
theorem mem_nrCells_iff_mixed_sep {T : BoundedSkewRPP 2 inner outer} {i j : ℕ} :
    (i, j) ∈ T.nrCells ↔
      T.toTwelveTable.colType j = .mixed ∧ i = T.toTwelveTable.sep j - 1 := by
  rw [mem_nrCells]; constructor
  · rintro ⟨h0, h1, hv0, hv1⟩; rw [← toTwelveTable_apply] at hv0 hv1
    have hmix : T.toTwelveTable.colType j = .mixed :=
      (T.toTwelveTable.colType_eq_mixed_iff j).mpr ⟨⟨i, h0, hv0⟩, ⟨i + 1, h1, hv1⟩⟩
    have := (T.toTwelveTable.apply_eq_zero_iff_lt_sep hmix h0).mp hv0
    have := (T.toTwelveTable.apply_eq_one_iff_sep_le hmix h1).mp hv1; exact ⟨hmix, by omega⟩
  · rintro ⟨hmix, rfl⟩
    have hpos := T.toTwelveTable.zero_lt_sep hmix
    have hsep := T.toTwelveTable.sep_mem_sdiff hmix
    have hsub : T.toTwelveTable.sep j - 1 + 1 = T.toTwelveTable.sep j := Nat.sub_add_cancel hpos
    refine ⟨T.toTwelveTable.pred_sep_mem_sdiff hmix, hsub ▸ hsep, ?_, ?_⟩
    · simpa only [toTwelveTable_apply] using
        T.toTwelveTable.apply_eq_zero_of_lt_sep hmix (Nat.sub_lt hpos Nat.one_pos)
    · rw [hsub]; simpa only [toTwelveTable_apply] using
        T.toTwelveTable.apply_eq_one_of_sep_le hmix le_rfl hsep

/-- The 0-indexed seplist-partition of a 12-rpp `T`, obtained by shifting each separator
`T.toTwelveTable.sep k ≥ 1` down by `1` to the row of the `0` cell above it. -/
def nrList (T : BoundedSkewRPP 2 inner outer) : List ℕ :=
  T.toTwelveTable.seplist.map (· - 1)

theorem nrList_def (T : BoundedSkewRPP 2 inner outer) :
    T.nrList = T.toTwelveTable.seplist.map (· - 1) := (rfl)

/-- Direct filter-map formula for `T.nrList` over mixed columns in `List.range (outer.rowLen 0)`. -/
theorem nrList_eq_map_filter (T : BoundedSkewRPP 2 inner outer) :
    T.nrList = ((List.range (outer.rowLen 0)).filter
      fun k ↦ decide (T.toTwelveTable.colType k = .mixed)).map
        fun k ↦ T.toTwelveTable.sep k - 1 := by
  rw [nrList_def, TwelveTable.seplist_def, List.map_map]; rfl

/-- Shifting `T.nrList` up by `1` recovers `T.toTwelveTable.seplist`. -/
theorem seplist_eq_nrList_map_succ (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.seplist = T.nrList.map (· + 1) := by
  rw [nrList_def, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun s hs ↦ ?_).symm
  rw [TwelveTable.seplist_def, List.mem_map] at hs; obtain ⟨k, hk, rfl⟩ := hs
  exact Nat.sub_add_cancel (T.toTwelveTable.zero_lt_sep
    (decide_eq_true_eq.mp (List.mem_filter.mp hk).2))

/-- `T.nrList` is weakly decreasing. -/
theorem nrList_pairwise (T : BoundedSkewRPP 2 inner outer) : T.nrList.Pairwise (· ≥ ·) := by
  rw [nrList_def, List.pairwise_map]
  exact (TwelveTable.seplist_toTwelveTable T).imp fun h ↦ Nat.sub_le_sub_right h 1

/-- Every 12-rpp has an admissible 0-indexed seplist-partition. -/
theorem isAdmissibleSep_nrList (T : BoundedSkewRPP 2 inner outer) :
    IsAdmissibleSep inner outer T.nrList := by
  rw [isAdmissibleSep_def]; refine ⟨T.nrList_pairwise, fun i hi ↦ ?_⟩
  rw [nrList_eq_map_filter, List.mem_map] at hi; obtain ⟨k, hk, rfl⟩ := hi
  have hmix : T.toTwelveTable.colType k = .mixed :=
    decide_eq_true_eq.mp (List.mem_filter.mp hk).2
  obtain ⟨h0, h1, _, _⟩ := mem_nrCells.mp ((mem_nrCells_iff_mixed_sep (T := T)).mpr ⟨hmix, rfl⟩)
  exact ⟨k, mem_rowSupport.mpr ⟨h0, h1⟩⟩

/-- The generalized Bender-Knuth involution `twelveBK` preserves `nrList`. -/
@[simp, grind =]
theorem nrList_twelveBK (T : BoundedSkewRPP 2 inner outer) : T.twelveBK.nrList = T.nrList := by
  rw [nrList_def, nrList_def, seplist_twelveBK]

/-- Set of `0`-pure columns of `T` within `[0, outer.rowLen 0)`. -/
def pureZeroCols (T : BoundedSkewRPP 2 inner outer) : Finset ℕ :=
  (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .zeroPure

theorem pureZeroCols_def (T : BoundedSkewRPP 2 inner outer) :
    T.pureZeroCols =
      (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .zeroPure := (rfl)

@[simp, grind =]
theorem mem_pureZeroCols {T : BoundedSkewRPP 2 inner outer} {k : ℕ} :
    k ∈ T.pureZeroCols ↔ k < outer.rowLen 0 ∧ T.toTwelveTable.colType k = .zeroPure := by
  rw [pureZeroCols_def, Finset.mem_filter, Finset.mem_range]

/-- Set of `1`-pure columns of `T` within `[0, outer.rowLen 0)`. -/
def pureOneCols (T : BoundedSkewRPP 2 inner outer) : Finset ℕ :=
  (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .onePure

theorem pureOneCols_def (T : BoundedSkewRPP 2 inner outer) :
    T.pureOneCols =
      (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .onePure := (rfl)

@[simp, grind =]
theorem mem_pureOneCols {T : BoundedSkewRPP 2 inner outer} {k : ℕ} :
    k ∈ T.pureOneCols ↔ k < outer.rowLen 0 ∧ T.toTwelveTable.colType k = .onePure := by
  rw [pureOneCols_def, Finset.mem_filter, Finset.mem_range]

/-- Set of mixed columns of `T` within `[0, outer.rowLen 0)`. -/
def mixedCols (T : BoundedSkewRPP 2 inner outer) : Finset ℕ :=
  (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .mixed

theorem mixedCols_def (T : BoundedSkewRPP 2 inner outer) :
    T.mixedCols =
      (Finset.range (outer.rowLen 0)).filter fun k ↦ T.toTwelveTable.colType k = .mixed := (rfl)

@[simp, grind =]
theorem mem_mixedCols {T : BoundedSkewRPP 2 inner outer} {k : ℕ} :
    k ∈ T.mixedCols ↔ k < outer.rowLen 0 ∧ T.toTwelveTable.colType k = .mixed := by
  rw [mixedCols_def, Finset.mem_filter, Finset.mem_range]

/-- The length of `T.nrList` equals the number of mixed columns of `T`. -/
theorem length_nrList_eq_card_mixedCols (T : BoundedSkewRPP 2 inner outer) :
    T.nrList.length = T.mixedCols.card := by
  rw [nrList_def, List.length_map, TwelveTable.length_seplist, mixedCols_def]

/-- `T.1.ircont 0` counts the `0`-pure columns plus the mixed columns. -/
theorem ircont_zero_eq_card_pureZeroCols_add (T : BoundedSkewRPP 2 inner outer) :
    T.1.ircont 0 = T.pureZeroCols.card + T.nrList.length := by
  rw [length_nrList_eq_card_mixedCols, ← TwelveTable.ircont_toTwelveTable,
    TwelveTable.ircont_apply_eq_card_filter_col, ← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun k h0 hm ↦ by simp_all)]
  refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, mem_pureZeroCols, mem_mixedCols,
    TwelveTable.mem_colLetterPairs]; constructor
  · rintro ⟨hk, i, hi, hi0⟩
    cases hc : T.toTwelveTable.colType k with
    | empty => exact absurd hi ((T.toTwelveTable.colType_eq_empty_iff k).mp hc i)
    | zeroPure => exact Or.inl ⟨hk, rfl⟩
    | onePure => have := ((T.toTwelveTable.colType_eq_onePure_iff k).mp hc).2 i hi; omega
    | mixed => exact Or.inr ⟨hk, rfl⟩
  · rintro (⟨hk, h0⟩ | ⟨hk, hm⟩)
    · obtain ⟨⟨r, hr⟩, hall⟩ := (T.toTwelveTable.colType_eq_zeroPure_iff k).mp h0
      exact ⟨hk, r, hr, hall r hr⟩
    · exact ⟨hk, ((T.toTwelveTable.colType_eq_mixed_iff k).mp hm).1⟩

/-- `T.1.ircont 1` counts the `1`-pure columns plus the mixed columns. -/
theorem ircont_one_eq_card_pureOneCols_add (T : BoundedSkewRPP 2 inner outer) :
    T.1.ircont 1 = T.pureOneCols.card + T.nrList.length := by
  rw [length_nrList_eq_card_mixedCols, ← TwelveTable.ircont_toTwelveTable,
    TwelveTable.ircont_apply_eq_card_filter_col, ← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun k h1 hm ↦ by simp_all)]
  refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, mem_pureOneCols, mem_mixedCols,
    TwelveTable.mem_colLetterPairs]; constructor
  · rintro ⟨hk, i, hi, hi1⟩
    cases hc : T.toTwelveTable.colType k with
    | empty => exact absurd hi ((T.toTwelveTable.colType_eq_empty_iff k).mp hc i)
    | zeroPure => have := ((T.toTwelveTable.colType_eq_zeroPure_iff k).mp hc).2 i hi; omega
    | onePure => exact Or.inl ⟨hk, rfl⟩
    | mixed => exact Or.inr ⟨hk, rfl⟩
  · rintro (⟨hk, h1⟩ | ⟨hk, hm⟩)
    · obtain ⟨⟨r, hr⟩, hall⟩ := (T.toTwelveTable.colType_eq_onePure_iff k).mp h1
      exact ⟨hk, r, hr, hall r hr⟩
    · exact ⟨hk, ((T.toTwelveTable.colType_eq_mixed_iff k).mp hm).2⟩

/-- When `outer / inner` has no empty columns, every column in `[0, outer.rowLen 0)` is
`0`-pure, mixed, or `1`-pure. -/
theorem colType_ne_empty_of_hasNoEmptyCols (T : BoundedSkewRPP 2 inner outer)
    (hnec : HasNoEmptyCols inner outer) {k : ℕ} (hk : k < outer.rowLen 0) :
    T.toTwelveTable.colType k ≠ .empty := fun h ↦
  let ⟨i, hi⟩ := (hasNoEmptyCols_def inner outer).mp hnec k hk
  (T.toTwelveTable.colType_eq_empty_iff k).mp h i hi

/-- When `outer / inner` has no empty columns, the numbers of `0`-pure, mixed, and `1`-pure
columns sum to `outer.rowLen 0`. -/
theorem card_pureZeroCols_add_mixedCols_add_pureOneCols (T : BoundedSkewRPP 2 inner outer)
    (hnec : HasNoEmptyCols inner outer) :
    T.pureZeroCols.card + T.mixedCols.card + T.pureOneCols.card = outer.rowLen 0 := by
  have hd1 : Disjoint T.pureZeroCols T.mixedCols := Finset.disjoint_left.mpr fun _ _ _ ↦ by simp_all
  have hd2 : Disjoint (T.pureZeroCols ∪ T.mixedCols) T.pureOneCols :=
    Finset.disjoint_left.mpr fun k h0m h1 ↦ by
      rcases Finset.mem_union.mp h0m with _ | _ <;> simp_all
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
    ← Finset.card_range (outer.rowLen 0)]
  refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
  simp only [Finset.mem_union, mem_pureZeroCols, mem_mixedCols, mem_pureOneCols, Finset.mem_range]
  refine ⟨by rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk, fun hk ↦ ?_⟩
  have hne := T.colType_ne_empty_of_hasNoEmptyCols hnec hk
  cases hc : T.toTwelveTable.colType k with
  | empty => exact absurd hc hne
  | zeroPure => exact Or.inl (Or.inl ⟨hk, rfl⟩)
  | mixed => exact Or.inl (Or.inr ⟨hk, rfl⟩)
  | onePure => exact Or.inr ⟨hk, rfl⟩

/-- When `outer / inner` has no empty columns, the total number of pure columns is
`outer.rowLen 0 - T.nrList.length`. -/
theorem card_pureZeroCols_add_pureOneCols (T : BoundedSkewRPP 2 inner outer)
    (hnec : HasNoEmptyCols inner outer) :
    T.pureZeroCols.card + T.pureOneCols.card = outer.rowLen 0 - T.nrList.length := by
  have := T.card_pureZeroCols_add_mixedCols_add_pureOneCols hnec
  rw [length_nrList_eq_card_mixedCols]; omega

end BoundedSkewRPP

/-- The fiber of 12-rpps of shape `outer / inner` having 0-indexed seplist-partition `ν`. -/
abbrev RPP12Fiber (inner outer : YoungDiagram) (ν : List ℕ) : Type :=
  {T : BoundedSkewRPP 2 inner outer // T.nrList = ν}

namespace RPP12Fiber

/-- Two elements of a 12-rpp fiber are equal iff their underlying 12-rpps agree on skew cells. -/
@[ext]
theorem ext {ν : List ℕ} {T U : RPP12Fiber inner outer ν}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.1.1 i j = U.1.1 i j) : T = U :=
  Subtype.ext (BoundedSkewRPP.ext h)

/-- Every 12-rpp separator fiber `RPP12Fiber inner outer ν` is finite. -/
instance instFinite (inner outer : YoungDiagram) (ν : List ℕ) :
    Finite (RPP12Fiber inner outer ν) := Subtype.finite

/-- Classical `Fintype` instance on `RPP12Fiber inner outer ν`. -/
noncomputable instance instFintype (inner outer : YoungDiagram) (ν : List ℕ) :
    Fintype (RPP12Fiber inner outer ν) := .ofFinite _

end RPP12Fiber

end NrAndFiber

/-! ### Column Restriction, Representability, Tight Blocks, and All-Mixed Fillings -/

section RestrictAndTight

variable {inner outer : YoungDiagram}

namespace BoundedSkewRPP

/-- Restrict a 12-rpp `T` of shape `outer / inner` to columns `[a, b)`, shifted left by `a`. -/
def restrictCols (T : BoundedSkewRPP 2 inner outer) (a b : ℕ) :
    BoundedSkewRPP 2 (Papers.arxiv_1509_03803.restrictCols inner outer a b).1
      (Papers.arxiv_1509_03803.restrictCols inner outer a b).2 :=
  ⟨{ entry := fun i j' ↦ if a + j' < b then T.1 i (a + j') else 0
     le := restrictColsInner_le_restrictColsOuter T.1.le
     row_weak' := fun {i j₁' j₂'} hj h₁ h₂ ↦ by
       simp only [restrictCols_fst, restrictCols_snd, mem_restrictColsInner,
         mem_restrictColsOuter] at h₁ h₂
       simp only [show a + j₁' < b by omega, show a + j₂' < b by omega, ↓reduceIte]
       exact T.1.row_weak' (by omega)
         (fun hm ↦ h₁ (by have := YoungDiagram.mem_iff_lt_rowLen.mp hm; omega))
         (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
     col_weak' := fun {i₁ i₂ j'} hi h₁ h₂ ↦ by
       simp only [restrictCols_fst, restrictCols_snd, mem_restrictColsInner,
         mem_restrictColsOuter] at h₁ h₂
       simp only [show a + j' < b by omega, ↓reduceIte]
       exact T.1.col_weak' hi
         (fun hm ↦ h₁ (by have := YoungDiagram.mem_iff_lt_rowLen.mp hm; omega))
         (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
     zeros_inner' := fun {i j'} h ↦ by
       simp only [restrictCols_fst, mem_restrictColsInner] at h
       simp only [T.1.zeros_of_mem_inner (i := i) (j := a + j')
         (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)), ite_self]
     zeros' := fun {i j'} h ↦ by
       simp only [restrictCols_snd, mem_restrictColsOuter] at h; split_ifs with hjb
       · exact T.1.zeros fun ho ↦ h (by have := YoungDiagram.mem_iff_lt_rowLen.mp ho; omega)
       · rfl },
   fun _ _ hc ↦ by
     obtain ⟨hjb, hc'⟩ := mem_restrictCols_sdiff_iff.mp hc
     change (if _ then _ else 0) < 2; simp only [hjb, ↓reduceIte]; exact T.entry_lt hc'⟩

@[simp, grind =]
theorem restrictCols_apply (T : BoundedSkewRPP 2 inner outer) (a b i j' : ℕ) :
    (T.restrictCols a b).1 i j' = if a + j' < b then T.1 i (a + j') else 0 := (rfl)

/-- For `a + j' < b`, column `j'` of `T.restrictCols a b` has the same column type as column
`a + j'` of `T`. -/
theorem colType_restrictCols (T : BoundedSkewRPP 2 inner outer) {a b j' : ℕ} (hj : a + j' < b) :
    (T.restrictCols a b).toTwelveTable.colType j' = T.toTwelveTable.colType (a + j') := by
  have heq : ∀ r, (T.restrictCols a b).toTwelveTable r j' = T.toTwelveTable r (a + j') := fun r ↦ by
    simp only [toTwelveTable_apply, restrictCols_apply, hj, ↓reduceIte]
  cases hc : T.toTwelveTable.colType (a + j') with
  | empty =>
    rw [TwelveTable.colType_eq_empty_iff] at hc ⊢
    exact fun r hr ↦ hc r (mem_restrictCols_sdiff_iff.mp hr).2
  | zeroPure =>
    rw [TwelveTable.colType_eq_zeroPure_iff] at hc ⊢
    exact ⟨let ⟨r, hr⟩ := hc.1; ⟨r, mem_restrictCols_sdiff_iff.mpr ⟨hj, hr⟩⟩,
      fun r hr ↦ (heq r).trans (hc.2 r (mem_restrictCols_sdiff_iff.mp hr).2)⟩
  | onePure =>
    rw [TwelveTable.colType_eq_onePure_iff] at hc ⊢
    exact ⟨let ⟨r, hr⟩ := hc.1; ⟨r, mem_restrictCols_sdiff_iff.mpr ⟨hj, hr⟩⟩,
      fun r hr ↦ (heq r).trans (hc.2 r (mem_restrictCols_sdiff_iff.mp hr).2)⟩
  | mixed =>
    rw [TwelveTable.colType_eq_mixed_iff] at hc ⊢
    obtain ⟨⟨r0, hr0, hv0⟩, ⟨r1, hr1, hv1⟩⟩ := hc
    exact ⟨⟨r0, mem_restrictCols_sdiff_iff.mpr ⟨hj, hr0⟩, (heq r0).trans hv0⟩,
      ⟨r1, mem_restrictCols_sdiff_iff.mpr ⟨hj, hr1⟩, (heq r1).trans hv1⟩⟩

/-- For `a + j' < b`, column `j'` of `T.restrictCols a b` has the same separator as column
`a + j'` of `T`. -/
theorem sep_restrictCols (T : BoundedSkewRPP 2 inner outer) {a b j' : ℕ} (hj : a + j' < b) :
    (T.restrictCols a b).toTwelveTable.sep j' = T.toTwelveTable.sep (a + j') := by
  have hct := T.colType_restrictCols hj
  by_cases hm : T.toTwelveTable.colType (a + j') = .mixed
  · have hm' : (T.restrictCols a b).toTwelveTable.colType j' = .mixed := hct.trans hm
    have h0 : (T.restrictCols a b).toTwelveTable (T.toTwelveTable.sep (a + j') - 1) j' = 0 := by
      simpa only [toTwelveTable_apply, restrictCols_apply, hj, ↓reduceIte] using
        T.toTwelveTable.apply_eq_zero_of_lt_sep hm
          (Nat.sub_lt (T.toTwelveTable.zero_lt_sep hm) Nat.one_pos)
    have h1 : (T.restrictCols a b).toTwelveTable (T.toTwelveTable.sep (a + j')) j' = 1 := by
      simpa only [toTwelveTable_apply, restrictCols_apply, hj, ↓reduceIte] using
        T.toTwelveTable.apply_eq_one_of_sep_le hm le_rfl (T.toTwelveTable.sep_mem_sdiff hm)
    have := ((T.restrictCols a b).toTwelveTable.apply_eq_zero_iff_lt_sep hm'
      (mem_restrictCols_sdiff_iff.mpr ⟨hj, T.toTwelveTable.pred_sep_mem_sdiff hm⟩)).mp h0
    have := ((T.restrictCols a b).toTwelveTable.apply_eq_one_iff_sep_le hm'
      (mem_restrictCols_sdiff_iff.mpr ⟨hj, T.toTwelveTable.sep_mem_sdiff hm⟩)).mp h1; omega
  · have hm' : (T.restrictCols a b).toTwelveTable.colType j' ≠ .mixed := by rw [hct]; exact hm
    simp only [TwelveTable.sep_def, hm, hm', ↓reduceDIte]

/-- For `a ≤ b ≤ outer.rowLen 0`, `nrList` of `T.restrictCols a b` is obtained from the mixed
columns of `T` in `[a, b)`. -/
theorem nrList_restrictCols (T : BoundedSkewRPP 2 inner outer) {a b : ℕ}
    (hb : b ≤ outer.rowLen 0) :
    (T.restrictCols a b).nrList = ((List.range' a (b - a)).filter
      fun k ↦ decide (T.toTwelveTable.colType k = .mixed)).map
        fun k ↦ T.toTwelveTable.sep k - 1 := by
  rw [nrList_eq_map_filter, rowLen_restrictColsOuter_zero hb, List.range'_eq_map_range,
    List.filter_map, List.map_map]
  have hfc : (List.range (b - a)).filter
      (fun j' ↦ decide ((T.restrictCols a b).toTwelveTable.colType j' = .mixed)) =
      (List.range (b - a)).filter
        ((fun k ↦ decide (T.toTwelveTable.colType k = .mixed)) ∘ (a + ·)) :=
    List.filter_congr fun j' hj' ↦ by
      have hlt : a + j' < b := by have := List.mem_range.mp hj'; omega
      simp only [Function.comp_apply, T.colType_restrictCols hlt]
  rw [hfc]; refine List.map_congr_left fun j' hj' ↦ ?_
  have hlt : a + j' < b := by have := List.mem_range.mp (List.mem_filter.mp hj').1; omega
  simp only [Function.comp_apply, T.sep_restrictCols hlt]

/-- Splitting `T.nrList` at any column cut `c ≤ outer.rowLen 0` concatenates the left and right
restricted `nrList`s. -/
theorem nrList_eq_append_restrictCols (T : BoundedSkewRPP 2 inner outer) {c : ℕ}
    (hc : c ≤ outer.rowLen 0) :
    T.nrList = (T.restrictCols 0 c).nrList ++ (T.restrictCols c (outer.rowLen 0)).nrList := by
  rw [nrList_eq_map_filter, T.nrList_restrictCols hc, T.nrList_restrictCols le_rfl,
    Nat.sub_zero, ← List.map_append, ← List.filter_append, List.range_eq_range',
    show List.range' 0 (outer.rowLen 0) = List.range' 0 c ++ List.range' c (outer.rowLen 0 - c) by
      simpa [Nat.add_sub_cancel' hc] using
        (List.range'_append (s := 0) (m := c) (n := outer.rowLen 0 - c) (step := 1)).symm]

/-- The `0`-pure columns of `T.restrictCols a b` correspond bijectively to `T.pureZeroCols` in
`[a, b)`. -/
theorem card_pureZeroCols_restrictCols (T : BoundedSkewRPP 2 inner outer) {a b : ℕ}
    (hb : b ≤ outer.rowLen 0) :
    (T.restrictCols a b).pureZeroCols.card =
      (T.pureZeroCols.filter fun k ↦ a ≤ k ∧ k < b).card := by
  refine Finset.card_nbij' (a + ·) (· - a) (fun j' hj' ↦ ?_) (fun k hk ↦ ?_)
    (fun j' _ ↦ Nat.add_sub_cancel_left a j')
    (fun k hk ↦ Nat.add_sub_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2.1)
  · rw [Finset.mem_coe, mem_pureZeroCols, rowLen_restrictColsOuter_zero hb] at hj'
    rw [Finset.mem_coe, Finset.mem_filter, mem_pureZeroCols]
    have hlt : a + j' < b := by omega
    rw [T.colType_restrictCols hlt] at hj'
    exact ⟨⟨lt_of_lt_of_le hlt hb, hj'.2⟩, Nat.le_add_right _ _, hlt⟩
  · rw [Finset.mem_coe, Finset.mem_filter, mem_pureZeroCols] at hk
    rw [Finset.mem_coe, mem_pureZeroCols, rowLen_restrictColsOuter_zero hb]; dsimp only
    have hlt : a + (k - a) < b := by omega
    rw [T.colType_restrictCols hlt, Nat.add_sub_cancel' hk.2.1]; exact ⟨by omega, hk.1.2⟩

/-- The `1`-pure columns of `T.restrictCols a b` correspond bijectively to `T.pureOneCols` in
`[a, b)`. -/
theorem card_pureOneCols_restrictCols (T : BoundedSkewRPP 2 inner outer) {a b : ℕ}
    (hb : b ≤ outer.rowLen 0) :
    (T.restrictCols a b).pureOneCols.card =
      (T.pureOneCols.filter fun k ↦ a ≤ k ∧ k < b).card := by
  refine Finset.card_nbij' (a + ·) (· - a) (fun j' hj' ↦ ?_) (fun k hk ↦ ?_)
    (fun j' _ ↦ Nat.add_sub_cancel_left a j')
    (fun k hk ↦ Nat.add_sub_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2.1)
  · rw [Finset.mem_coe, mem_pureOneCols, rowLen_restrictColsOuter_zero hb] at hj'
    rw [Finset.mem_coe, Finset.mem_filter, mem_pureOneCols]
    have hlt : a + j' < b := by omega
    rw [T.colType_restrictCols hlt] at hj'
    exact ⟨⟨lt_of_lt_of_le hlt hb, hj'.2⟩, Nat.le_add_right _ _, hlt⟩
  · rw [Finset.mem_coe, Finset.mem_filter, mem_pureOneCols] at hk
    rw [Finset.mem_coe, mem_pureOneCols, rowLen_restrictColsOuter_zero hb]; dsimp only
    have hlt : a + (k - a) < b := by omega
    rw [T.colType_restrictCols hlt, Nat.add_sub_cancel' hk.2.1]; exact ⟨by omega, hk.1.2⟩

/-- Splitting `T.pureZeroCols.card` at a column cut `c ≤ outer.rowLen 0`. -/
theorem card_pureZeroCols_eq_add_restrictCols (T : BoundedSkewRPP 2 inner outer) {c : ℕ}
    (hc : c ≤ outer.rowLen 0) :
    T.pureZeroCols.card =
      (T.restrictCols 0 c).pureZeroCols.card +
        (T.restrictCols c (outer.rowLen 0)).pureZeroCols.card := by
  rw [T.card_pureZeroCols_restrictCols hc, T.card_pureZeroCols_restrictCols le_rfl,
    show T.pureZeroCols.filter (fun k ↦ 0 ≤ k ∧ k < c) = T.pureZeroCols.filter (· < c) by
      ext; simp,
    show T.pureZeroCols.filter (fun k ↦ c ≤ k ∧ k < outer.rowLen 0) =
        T.pureZeroCols.filter (¬ · < c) by
      ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h, h1, _⟩ ↦ ⟨h, by omega⟩,
        fun ⟨h, h1⟩ ↦ ⟨h, by omega, (mem_pureZeroCols.mp h).1⟩⟩,
    Finset.card_filter_add_card_filter_not]

end BoundedSkewRPP

/-- Filter-map characterization of `subInterval inner outer (P.seplist.map (· - 1)) a b` for any
12-table `P`. -/
theorem filter_subInterval_seplist_eq (P : TwelveTable inner outer) {a b : ℕ} (hab : a < b) :
    subInterval inner outer (P.seplist.map (· - 1)) a b =
      (((List.range (outer.rowLen 0)).filter fun k ↦
          decide (P.colType k = .mixed)).filter fun k ↦
            decide (a ≤ inner.rowLen (P.sep k - 1) ∧
              outer.rowLen (P.sep k) ≤ b)).map
        fun k ↦ P.sep k - 1 := by
  rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h,
    TwelveTable.seplist_def, List.map_map, List.filter_map]
  congr 1; refine List.filter_congr fun k hk ↦ ?_
  have hpos := P.zero_lt_sep (decide_eq_true_eq.mp (List.mem_filter.mp hk).2)
  simp only [Function.comp_apply, Nat.sub_add_cancel hpos]

/-- Filter-map characterization of `subInterval inner outer T.nrList a b` for a 12-rpp `T`. -/
theorem filter_subInterval_nrList_eq (T : BoundedSkewRPP 2 inner outer) {a b : ℕ} (hab : a < b) :
    subInterval inner outer T.nrList a b =
      (((List.range (outer.rowLen 0)).filter fun k ↦
          decide (T.toTwelveTable.colType k = .mixed)).filter fun k ↦
            decide (a ≤ inner.rowLen (T.toTwelveTable.sep k - 1) ∧
              outer.rowLen (T.toTwelveTable.sep k) ≤ b)).map
        fun k ↦ T.toTwelveTable.sep k - 1 :=
  filter_subInterval_seplist_eq T.toTwelveTable hab

private lemma mem_Ico_of_mixed_sep_subInterval (P : TwelveTable inner outer) {a b k : ℕ}
    (hmix : P.colType k = .mixed)
    (ha : a ≤ inner.rowLen (P.sep k - 1))
    (hb : outer.rowLen (P.sep k) ≤ b) : k ∈ Finset.Ico a b := by
  have := mem_sdiff_iff_rowLen.mp (P.pred_sep_mem_sdiff hmix)
  have := mem_sdiff_iff_rowLen.mp (P.sep_mem_sdiff hmix)
  rw [Finset.mem_Ico]; omega

/-- Every 12-rpp has a representable 0-indexed seplist-partition. -/
theorem isRepresentable_nrList (T : BoundedSkewRPP 2 inner outer) :
    IsRepresentable inner outer T.nrList := by
  rw [isRepresentable_def]; refine ⟨T.isAdmissibleSep_nrList, fun a b hab ↦ ?_⟩
  rw [filter_subInterval_nrList_eq T hab, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _), ← Nat.card_Ico a b]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [List.mem_toFinset, List.mem_filter, List.mem_filter] at hk
  exact mem_Ico_of_mixed_sep_subInterval T.toTwelveTable (decide_eq_true_eq.mp hk.1.2)
    (decide_eq_true_eq.mp hk.2).1 (decide_eq_true_eq.mp hk.2).2

/-- A non-representable partition has empty 12-rpp fiber. -/
theorem isEmpty_rpp12Fiber_of_not_isRepresentable {ν : List ℕ}
    (h : ¬ IsRepresentable inner outer ν) : IsEmpty (RPP12Fiber inner outer ν) :=
  ⟨fun T ↦ h (T.2 ▸ isRepresentable_nrList T.1)⟩

private lemma list_eq_range'_of_nodup_pairwise_lt_subset_Ico {L : List ℕ} {a b : ℕ}
    (hpw : L.Pairwise (· < ·)) (hsub : ∀ x ∈ L, a ≤ x ∧ x < b) (hlen : L.length = b - a) :
    ∀ t (ht : t < L.length), L[t] = a + t := by
  have hstep : ∀ s d (hd : s + d < L.length), L[s]'(by omega) + d ≤ L[s + d] := fun s d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; have := ih (by omega)
      have := List.pairwise_iff_getElem.mp hpw (s + d) (s + (d + 1)) (by omega) hd (by omega)
      omega
  intro t ht
  have h1 := hstep 0 t (by omega); simp only [Nat.zero_add] at h1
  have := (hsub _ (List.getElem_mem (by omega : 0 < L.length))).1
  have hlast : t + (L.length - 1 - t) < L.length := by omega
  have := hstep t (L.length - 1 - t) hlast; have := (hsub _ (List.getElem_mem hlast)).2; omega

/-- Inside any tight interval `[a, b)` for `ν`, every column `j ∈ [a, b)` of any 12-table `P`
whose shifted separator list equals `ν` is mixed with separator
`(subInterval inner outer ν a b)[j - a] + 1`. -/
theorem TwelveTable.colType_and_sep_of_tight {ν : List ℕ} (P : TwelveTable inner outer)
    (hsep : P.seplist.map (· - 1) = ν) {a b : ℕ} (hab : a < b)
    (htight : (subInterval inner outer ν a b).length = b - a) {j : ℕ}
    (hja : a ≤ j) (hjb : j < b) :
    P.colType j = .mixed ∧
      P.sep j - 1 = (subInterval inner outer ν a b)[j - a]'(by omega) := by
  have hsub_eq := filter_subInterval_seplist_eq P hab; rw [hsep] at hsub_eq
  set L := ((List.range (outer.rowLen 0)).filter fun k ↦
      decide (P.colType k = .mixed)).filter fun k ↦
        decide (a ≤ inner.rowLen (P.sep k - 1) ∧ outer.rowLen (P.sep k) ≤ b)
  have hL_len : L.length = b - a := by
    have := congrArg List.length hsub_eq; rw [List.length_map] at this; omega
  have hj_lt : j - a < L.length := by rw [hL_len]; omega
  have hj_eq : L[j - a]'hj_lt = j := by
    rw [list_eq_range'_of_nodup_pairwise_lt_subset_Ico
      ((List.pairwise_lt_range.filter _).filter _) (fun k hk ↦ by
        rw [List.mem_filter, List.mem_filter] at hk
        exact Finset.mem_Ico.mp (mem_Ico_of_mixed_sep_subInterval P (decide_eq_true_eq.mp hk.1.2)
          (decide_eq_true_eq.mp hk.2).1 (decide_eq_true_eq.mp hk.2).2))
      hL_len (j - a) hj_lt]; omega
  have hj_mem : j ∈ L := hj_eq ▸ List.getElem_mem hj_lt
  simp only [L, List.mem_filter] at hj_mem
  refine ⟨decide_eq_true_eq.mp hj_mem.1.2, ?_⟩
  rw [show (subInterval inner outer ν a b)[j - a]'(by omega) =
    (L.map fun k ↦ P.sep k - 1)[j - a]'(by rw [List.length_map]; exact hj_lt) by
      congr 1, List.getElem_map, hj_eq]

/-- Inside any tight interval `[a, b)` for `ν`, every column `j ∈ [a, b)` of any
`T ∈ RPP12Fiber inner outer ν` is mixed with separator `(subInterval inner outer ν a b)[j - a] + 1`
(Eq. (11)). -/
theorem colType_and_sep_of_tight {ν : List ℕ} (T : RPP12Fiber inner outer ν) {a b : ℕ}
    (hab : a < b) (htight : (subInterval inner outer ν a b).length = b - a) {j : ℕ}
    (hja : a ≤ j) (hjb : j < b) :
    T.1.toTwelveTable.colType j = .mixed ∧
      T.1.toTwelveTable.sep j - 1 = (subInterval inner outer ν a b)[j - a]'(by omega) :=
  T.1.toTwelveTable.colType_and_sep_of_tight T.2 hab htight hja hjb

/-- Inside a tight interval `[a, b)`, every skew entry of `T ∈ RPP12Fiber inner outer ν` is uniquely
determined by `subInterval inner outer ν a b`. -/
theorem entry_eq_of_tight {ν : List ℕ} (T : RPP12Fiber inner outer ν) {a b : ℕ}
    (hab : a < b) (htight : (subInterval inner outer ν a b).length = b - a) {i j : ℕ}
    (hc : (i, j) ∈ outer.cells \ inner.cells) (hja : a ≤ j) (hjb : j < b) :
    T.1.1 i j =
      if (subInterval inner outer ν a b)[j - a]'(by omega) + 1 ≤ i then 1 else 0 := by
  obtain ⟨hmix, hsep⟩ := colType_and_sep_of_tight T hab htight hja hjb
  have := T.1.toTwelveTable.zero_lt_sep hmix
  split_ifs with hle
  · simpa only [BoundedSkewRPP.toTwelveTable_apply] using
      T.1.toTwelveTable.apply_eq_one_of_sep_le hmix (by omega) hc
  · simpa only [BoundedSkewRPP.toTwelveTable_apply] using
      T.1.toTwelveTable.apply_eq_zero_of_lt_sep hmix (by omega)

/-- The constant-`0` 12-rpp of skew shape `outer / inner`. -/
def constZeroRPP (hle : inner ≤ outer) : BoundedSkewRPP 2 inner outer :=
  ⟨{ entry := fun _ _ ↦ 0, le := hle, row_weak' := fun _ _ _ ↦ le_rfl,
     col_weak' := fun _ _ _ ↦ le_rfl, zeros_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl },
   fun _ _ _ ↦ Nat.zero_lt_two⟩

@[simp, grind =]
theorem constZeroRPP_apply (hle : inner ≤ outer) (i j : ℕ) : (constZeroRPP hle).1 i j = 0 := (rfl)

/-- **All-mixed existence and uniqueness**: when `ν` is representable and
`ν.length = outer.rowLen 0`, there is a unique 12-rpp of shape `outer / inner` with `nrList = ν`
(every column is mixed). -/
theorem existsUnique_rpp12_of_allMixed {ν : List ℕ} (hle : inner ≤ outer)
    (hrep : IsRepresentable inner outer ν) (hlen : ν.length = outer.rowLen 0) :
    ∃! T : BoundedSkewRPP 2 inner outer, T.nrList = ν := by
  rcases Nat.eq_zero_or_pos (outer.rowLen 0) with hM0 | hMpos
  · have hν_nil : ν = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hempty : outer.cells \ inner.cells = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun ⟨i, _⟩ hc ↦ by
        have := (mem_sdiff_iff_rowLen.mp hc).2; have := outer.rowLen_anti 0 i (Nat.zero_le _); omega
    refine ⟨constZeroRPP hle,
      by dsimp only; rw [hν_nil, BoundedSkewRPP.nrList_eq_map_filter, hM0]; simp,
      fun _ _ ↦ BoundedSkewRPP.ext fun _ _ hc ↦ absurd (hempty ▸ hc) (Finset.notMem_empty _)⟩
  · have hsub_eq : subInterval inner outer ν 0 (outer.rowLen 0) = ν := by
      rw [subInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hMpos h]
      exact List.filter_eq_self.mpr fun i _ ↦ by simp [outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)]
    have htight : (subInterval inner outer ν 0 (outer.rowLen 0)).length = outer.rowLen 0 - 0 := by
      rw [hsub_eq, Nat.sub_zero]; exact hlen
    have hpw := ((isAdmissibleSep_def _ _ _).mp ((isRepresentable_def _ _ _).mp hrep).1).1
    let f : ℕ → ℕ → ℕ := fun i j ↦
      if (i, j) ∈ outer.cells \ inner.cells then
        if h : j < ν.length then (if ν[j] + 1 ≤ i then 1 else 0) else 0
      else 0
    have hlt_len : ∀ {i j}, (i, j) ∈ outer.cells \ inner.cells → j < ν.length := fun {i _} hc ↦ by
      have := (mem_sdiff_iff_rowLen.mp hc).2; have := outer.rowLen_anti 0 i (Nat.zero_le _); omega
    let T₀ : BoundedSkewRPP 2 inner outer :=
      ⟨{ entry := f, le := hle
         row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
           have hc₁ : (i, j₁) ∈ outer.cells \ inner.cells :=
             Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩
           have hc₂ : (i, j₂) ∈ outer.cells \ inner.cells :=
             Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem le_rfl hj.le hin)⟩
           have := List.pairwise_iff_getElem.mp hpw j₁ j₂ (hlt_len hc₁) (hlt_len hc₂) hj
           simp only [f, hc₁, hc₂, hlt_len hc₁, hlt_len hc₂, ↓reduceIte, ↓reduceDIte]
           split_ifs <;> omega
         col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
           have hc₁ : (i₁, j) ∈ outer.cells \ inner.cells :=
             Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
           have hc₂ : (i₂, j) ∈ outer.cells \ inner.cells :=
             Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
           simp only [f, hc₁, hc₂, hlt_len hc₁, ↓reduceIte, ↓reduceDIte]; split_ifs <;> omega
         zeros_inner' := fun hin ↦
           ite_eq_right_iff.mpr fun hc ↦ absurd hin (Finset.mem_sdiff.mp hc).2
         zeros' := fun ho ↦ ite_eq_right_iff.mpr fun hc ↦ absurd (Finset.mem_sdiff.mp hc).1 ho },
        fun _ _ hc ↦ by
          change f _ _ < 2; simp only [f, hc, hlt_len hc, ↓reduceIte, ↓reduceDIte]
          split_ifs <;> omega⟩
    have hcol : ∀ j (hj : j < outer.rowLen 0),
        T₀.toTwelveTable.colType j = .mixed ∧ T₀.toTwelveTable.sep j = ν[j]'(by omega) + 1 :=
      fun j hj ↦ by
      have hsup := mem_rowSupport_of_tight hrep htight (t := j) (by rw [hsub_eq]; omega)
      simp only [Nat.zero_add, hsub_eq] at hsup
      obtain ⟨h0, h1⟩ := mem_rowSupport.mp hsup; have hj' : j < ν.length := by omega
      have hv0 : T₀.toTwelveTable (ν[j]'hj') j = 0 := by
        rw [BoundedSkewRPP.toTwelveTable_apply]; change f _ _ = 0
        simp only [f, h0, hj', ↓reduceIte, ↓reduceDIte]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
      have hv1 : T₀.toTwelveTable (ν[j]'hj' + 1) j = 1 := by
        rw [BoundedSkewRPP.toTwelveTable_apply]; change f _ _ = 1
        simp only [f, h1, hj', ↓reduceIte, ↓reduceDIte, le_rfl]
      have hmix : T₀.toTwelveTable.colType j = .mixed :=
        (T₀.toTwelveTable.colType_eq_mixed_iff j).mpr ⟨⟨_, h0, hv0⟩, ⟨_, h1, hv1⟩⟩
      have := (T₀.toTwelveTable.apply_eq_zero_iff_lt_sep hmix h0).mp hv0
      have := (T₀.toTwelveTable.apply_eq_one_iff_sep_le hmix h1).mp hv1; exact ⟨hmix, by omega⟩
    have hnr0 : T₀.nrList = ν := by
      rw [BoundedSkewRPP.nrList_eq_map_filter, List.filter_eq_self.mpr fun k hk ↦
        decide_eq_true (hcol k (List.mem_range.mp hk)).1]
      refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen]) fun j _ hj2 ↦ ?_
      rw [List.getElem_map, List.getElem_range]
      have := (hcol j (by rw [← hlen]; exact hj2)).2; omega
    refine ⟨T₀, hnr0, fun U hU ↦ BoundedSkewRPP.ext fun i j hc ↦ ?_⟩
    have hjM := (mem_sdiff_iff_rowLen.mp hc).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
    rw [entry_eq_of_tight ⟨U, hU⟩ hMpos htight hc (Nat.zero_le _) hjM,
      entry_eq_of_tight ⟨T₀, hnr0⟩ hMpos htight hc (Nat.zero_le _) hjM]

end RestrictAndTight

/-! ### Two-Variable Homogeneous Symmetric Polynomial `symHomogTwo` -/

section SymHomogTwo

/-- The two-variable complete homogeneous symmetric polynomial
`P_n(x_1, x_2) = ∑_{k=0}^n x_1^{n - k} x_2^k` in `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def symHomogTwo (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (n - k) *
      MvPolynomial.X (1 : Fin 2) ^ k

theorem symHomogTwo_def (n : ℕ) :
    symHomogTwo n = ∑ k ∈ Finset.range (n + 1),
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (n - k) *
        MvPolynomial.X (1 : Fin 2) ^ k := (rfl)

@[simp]
theorem symHomogTwo_zero : symHomogTwo 0 = 1 := by simp [symHomogTwo_def]

/-- Telescoping identity `(x_1 - x_2) P_n(x_1, x_2) = x_1^{n+1} - x_2^{n+1}`. -/
theorem symHomogTwo_mul_sub (n : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) - MvPolynomial.X (1 : Fin 2)) *
        symHomogTwo n =
      MvPolynomial.X (0 : Fin 2) ^ (n + 1) - MvPolynomial.X (1 : Fin 2) ^ (n + 1) := by
  induction n with
  | zero => simp [symHomogTwo_zero]
  | succ n ih =>
    have hrec : symHomogTwo (n + 1) =
        MvPolynomial.X (0 : Fin 2) * symHomogTwo n + MvPolynomial.X (1 : Fin 2) ^ (n + 1) := by
      rw [symHomogTwo_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, symHomogTwo_def,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring
    rw [hrec, mul_add, ← mul_assoc, mul_comm (_ - _) (MvPolynomial.X 0), mul_assoc, ih]; ring

/-- Swapping the two variables leaves `symHomogTwo n` invariant. -/
theorem rename_swap_symHomogTwo (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (symHomogTwo n) = symHomogTwo n := by
  rw [symHomogTwo_def, map_sum, ← Finset.sum_range_reflect (fun k ↦
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (n - k) *
      MvPolynomial.X (1 : Fin 2) ^ k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]

/-- `symHomogTwo n` is a symmetric polynomial in `MvPolynomial (Fin 2) ℤ`. -/
theorem symHomogTwo_isSymmetric (n : ℕ) : (symHomogTwo n).IsSymmetric := fun e ↦ by
  have hne : e 1 ≠ e 0 := e.injective.ne (by decide)
  rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with he0 | he0
  · rw [show e = 1 from Equiv.ext fun i ↦ by fin_cases i <;> [exact he0; (change e 1 = 1; omega)]]
    simp
  · rw [show e = Equiv.swap 0 1 from Equiv.ext fun i ↦ by
      fin_cases i <;> [simpa using he0; simpa using (show e 1 = 0 by omega)]]
    exact rename_swap_symHomogTwo n

end SymHomogTwo

end Papers.arxiv_1509_03803
