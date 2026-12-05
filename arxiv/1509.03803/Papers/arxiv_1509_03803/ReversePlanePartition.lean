module

public import TauCeti.Combinatorics.Young.SkewTableau

/-!
# Skew reverse plane partitions, redundant cells, and irredundant content

For Young diagrams `inner ≤ outer`, a **reverse plane partition (rpp) of skew shape
`outer / inner`** fills the skew cells `outer.cells \ inner.cells` with natural numbers, weakly
increasing along each row from left to right and weakly increasing down each column from top to
bottom. Following Mathlib's `SemistandardYoungTableau` and TauCeti's
`TauCeti.SkewSemistandardYoungTableau`, a skew rpp is represented as a total function
`ℕ → ℕ → ℕ` vanishing off `outer.cells \ inner.cells`, carrying the containment `inner ≤ outer`.

This module formalizes the foundational objects and statistics from Sections 2.1, 2.2, and 3.1
of Pavel Galashin, Darij Grinberg, and Gaku Liu, *Refined dual stable Grothendieck polynomials
and generalized Bender-Knuth involutions* (`arXiv:1509.03803v2`, `groth1.tex`):

* A **redundant cell** of `T` is a skew cell `(i, j)` whose lower neighbor `(i + 1, j)` is also
  a skew cell with equal entry `T i j = T (i + 1) j`
  (`SkewReversePlanePartition.redundantCells`).
* The **column equalities vector** (`ceq` statistic) records at 0-indexed row `i` the number of
  redundant cells in row `i` (`SkewReversePlanePartition.ceq`). A skew rpp lies in the
  canonical image of `TauCeti.SkewSemistandardYoungTableau` via
  `SkewReversePlanePartition.ofSkewSSYT` if and only if `T.ceq = 0`
  (`SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero`).
* The **irredundant content** (`ircont` statistic) records at letter `k` the number of columns of
  `outer / inner` containing at least one entry equal to `k`, counted via column-letter pairs
  (`SkewReversePlanePartition.colLetterPairs`, `SkewReversePlanePartition.ircont`). For
  semistandard skew tableaux, `ircont` agrees with `content`
  (`SkewReversePlanePartition.ircont_ofSkewSSYT`).
* For every skew rpp `T`, the total `ceq` and `ircont` weights sum to the skew shape size:
  `(T.ceq.sum fun _ m ↦ m) + (T.ircont.sum fun _ m ↦ m) = outer.card - inner.card`
  (`SkewReversePlanePartition.sum_ceq_add_sum_ircont`).
* Bounding entries below `n` gives the finite subtype `BoundedSkewRPP`, and every `ircont` fiber
  of `SkewReversePlanePartition inner outer` is finite via
  `SkewReversePlanePartition.ircontFiberEquivBounded` and
  `SkewReversePlanePartition.finite_ircont_eq`.

## Main declarations

* Skew-cell interval and membership helpers: `mem_sdiff_iff_rowLen`, `mem_sdiff_iff_colLen`,
  `col_interval_mem_sdiff`, `row_interval_mem_sdiff`.
* `SkewReversePlanePartition`: skew reverse plane partitions with `FunLike`, extensionality,
  monotonicity, and vanishing API.
* `SkewReversePlanePartition.ofSkewSSYT`: canonical injection of skew semistandard tableaux into
  skew reverse plane partitions.
* `SkewReversePlanePartition.redundantCells`, `SkewReversePlanePartition.ceq`,
  `SkewReversePlanePartition.isColStrict_iff_ceq_eq_zero`,
  `SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero`.
* `SkewReversePlanePartition.colLetterPairs`, `SkewReversePlanePartition.ircont`,
  `SkewReversePlanePartition.ircont_ofSkewSSYT`,
  `SkewReversePlanePartition.sum_ceq_add_sum_ircont`.
* `BoundedSkewRPP`, `isEmpty_boundedSkewRPP_zero_of_lt`,
  `SkewReversePlanePartition.ircontFiberEquivBounded`,
  `SkewReversePlanePartition.finite_ircont_eq`.

## Source correspondence (`groth1.tex`)

* Section 2.1 (lines 291–368): `SkewReversePlanePartition`,
  `SkewReversePlanePartition.ofSkewSSYT`.
* Section 2.2 (lines 452–484): `SkewReversePlanePartition.colLetterPairs`,
  `SkewReversePlanePartition.ircont`, `SkewReversePlanePartition.ircont_ofSkewSSYT`.
* Section 3.1 (Eq. (1), lines 511–532):
  `SkewReversePlanePartition.redundantCells`, `SkewReversePlanePartition.ceq`,
  `SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero`,
  `SkewReversePlanePartition.sum_ceq_add_sum_ircont`.
-/

public section

namespace Papers.arxiv_1509_03803

open TauCeti

section SkewCells

/-- Membership in the skew cells `outer.cells \ inner.cells` expressed via row lengths. -/
theorem mem_sdiff_iff_rowLen {inner outer : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ outer.cells \ inner.cells ↔ inner.rowLen i ≤ j ∧ j < outer.rowLen i := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt, and_comm]

/-- Membership in the skew cells `outer.cells \ inner.cells` expressed via column lengths. -/
theorem mem_sdiff_iff_colLen {inner outer : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ outer.cells \ inner.cells ↔ inner.colLen j ≤ i ∧ i < outer.colLen j := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, not_lt, and_comm]

/-- Skew cells in a fixed column form a vertical interval: any cell between two skew cells in
column `j` is also a skew cell. -/
theorem col_interval_mem_sdiff {inner outer : YoungDiagram} {i₁ i i₂ j : ℕ}
    (h₁ : (i₁, j) ∈ outer.cells \ inner.cells) (h₂ : (i₂, j) ∈ outer.cells \ inner.cells)
    (hi₁ : i₁ ≤ i) (hi₂ : i ≤ i₂) : (i, j) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at h₁ h₂ ⊢
  exact ⟨outer.up_left_mem hi₂ le_rfl h₂.1, fun hi ↦ h₁.2 (inner.up_left_mem hi₁ le_rfl hi)⟩

/-- Skew cells in a fixed row form a horizontal interval: any cell between two skew cells in
row `i` is also a skew cell. -/
theorem row_interval_mem_sdiff {inner outer : YoungDiagram} {i j₁ j j₂ : ℕ}
    (h₁ : (i, j₁) ∈ outer.cells \ inner.cells) (h₂ : (i, j₂) ∈ outer.cells \ inner.cells)
    (hj₁ : j₁ ≤ j) (hj₂ : j ≤ j₂) : (i, j) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at h₁ h₂ ⊢
  exact ⟨outer.up_left_mem le_rfl hj₂ h₂.1, fun hj ↦ h₁.2 (inner.up_left_mem le_rfl hj₁ hj)⟩

end SkewCells

/-- A **reverse plane partition of skew shape `outer / inner`**: a filling of the cells of
`outer` outside `inner` by natural numbers, weakly increasing along each row and weakly increasing
down each column. It is stored as a function `ℕ → ℕ → ℕ` vanishing off those cells, and it carries
the containment `inner ≤ outer`, so there are no reverse plane partitions of shape
`outer / inner` otherwise. -/
structure SkewReversePlanePartition (inner outer : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- The inner diagram is contained in the outer one. -/
  le : inner ≤ outer
  /-- The entries in each row of the skew shape are weakly increasing, from left to right. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
    entry i j₁ ≤ entry i j₂
  /-- The entries in each column of the skew shape are weakly increasing, from top to bottom. -/
  col_weak' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₁ j ≤ entry i₂ j
  /-- `entry` vanishes on the cells of the inner diagram. -/
  zeros_inner' : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = 0
  /-- `entry` vanishes off the outer diagram. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = 0

namespace SkewReversePlanePartition

variable {inner outer : YoungDiagram}

/-- Coercion of a skew reverse plane partition to its underlying entry function. -/
instance instFunLike : FunLike (SkewReversePlanePartition inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

/-- The `entry` field of a skew reverse plane partition is its coercion to a function. -/
@[simp]
theorem entry_eq_coe (T : SkewReversePlanePartition inner outer) : T.entry = ⇑T :=
  rfl

/-- Two skew reverse plane partitions of the same shape with the same entries are equal. -/
@[ext]
theorem ext {T T' : SkewReversePlanePartition inner outer} (h : ∀ i j, T i j = T' i j) :
    T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)

/-- The entries of a skew reverse plane partition are weakly increasing along each row, up to the
outer diagram. -/
theorem row_weak (T : SkewReversePlanePartition inner outer) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (h₂ : (i, j₂) ∈ outer) : T i j₁ ≤ T i j₂ := by
  by_cases h₁ : (i, j₁) ∈ inner
  · exact (T.zeros_inner' h₁).le.trans (Nat.zero_le _)
  · exact T.row_weak' hj h₁ h₂

/-- The entries of a skew reverse plane partition are weakly increasing along each row, stated for
weakly ordered columns. -/
theorem row_weak_of_le (T : SkewReversePlanePartition inner outer) {i j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (h₂ : (i, j₂) ∈ outer) : T i j₁ ≤ T i j₂ := by
  rcases hj.eq_or_lt with rfl | hj
  · exact le_rfl
  · exact T.row_weak hj h₂

/-- The entries of a skew reverse plane partition are weakly increasing down each column, up to the
outer diagram. -/
theorem col_weak (T : SkewReversePlanePartition inner outer) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j := by
  by_cases h₁ : (i₁, j) ∈ inner
  · exact (T.zeros_inner' h₁).le.trans (Nat.zero_le _)
  · exact T.col_weak' hi h₁ h₂

/-- The entries of a skew reverse plane partition are weakly increasing down each column, stated for
weakly ordered rows. -/
theorem col_weak_of_le (T : SkewReversePlanePartition inner outer) {i₁ i₂ j : ℕ}
    (hi : i₁ ≤ i₂) (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j := by
  rcases hi.eq_or_lt with rfl | hi
  · exact le_rfl
  · exact T.col_weak hi h₂

/-- A skew reverse plane partition vanishes on the cells of the inner diagram. -/
theorem zeros_of_mem_inner (T : SkewReversePlanePartition inner outer) {i j : ℕ}
    (h : (i, j) ∈ inner) : T i j = 0 :=
  T.zeros_inner' h

/-- A skew reverse plane partition vanishes off the outer diagram. -/
theorem zeros (T : SkewReversePlanePartition inner outer) {i j : ℕ} (h : (i, j) ∉ outer) :
    T i j = 0 :=
  T.zeros' h

/-- A skew reverse plane partition vanishes off its skew cells. -/
theorem zeros_of_notMem_sdiff (T : SkewReversePlanePartition inner outer) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = 0 := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, not_and_not_right] at h
  by_cases ho : (i, j) ∈ outer
  · exact T.zeros_of_mem_inner (h ho)
  · exact T.zeros ho

/-- The entries of a skew reverse plane partition increase weakly to the right and downwards, up
to the outer diagram. -/
theorem entry_le_of_le (T : SkewReversePlanePartition inner outer) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hc : (i₂, j₂) ∈ outer) : T i₁ j₁ ≤ T i₂ j₂ :=
  (T.row_weak_of_le hj (outer.up_left_mem hi le_rfl hc)).trans (T.col_weak_of_le hi hc)

/-- Canonical embedding of a semistandard Young tableau of skew shape `outer / inner` into skew
reverse plane partitions of shape `outer / inner`. -/
def ofSkewSSYT (T : SkewSemistandardYoungTableau inner outer) :
    SkewReversePlanePartition inner outer where
  entry := T
  le := T.le
  row_weak' hj _ h₂ := T.row_weak hj h₂
  col_weak' hi h₁ h₂ := (T.col_strict hi h₁ h₂).le
  zeros_inner' h := T.zeros_of_mem_inner h
  zeros' h := T.zeros h

/-- Evaluating the embedded reverse plane partition recovers the entries of the semistandard
tableau. -/
@[simp, grind =]
theorem ofSkewSSYT_apply (T : SkewSemistandardYoungTableau inner outer) (i j : ℕ) :
    ofSkewSSYT T i j = T i j :=
  (rfl)

/-- The canonical embedding from skew semistandard tableaux into skew reverse plane partitions is
injective. -/
theorem ofSkewSSYT_injective :
    Function.Injective (ofSkewSSYT (inner := inner) (outer := outer)) := by
  intro T U h
  ext i j
  simpa only [ofSkewSSYT_apply] using congrFun (DFunLike.congr_fun h i) j

/-! ### Redundant cells and the `ceq` statistic -/

/-- The **redundant cells** of a skew reverse plane partition `T`: those skew cells `(i, j)` whose
lower neighbor `(i + 1, j)` is also a skew cell with `T i j = T (i + 1) j`. -/
def redundantCells (T : SkewReversePlanePartition inner outer) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).filter fun c ↦
    (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T c.1 c.2 = T (c.1 + 1) c.2

/-- Unfolds `SkewReversePlanePartition.redundantCells`. -/
theorem redundantCells_def (T : SkewReversePlanePartition inner outer) :
    T.redundantCells = (outer.cells \ inner.cells).filter fun c ↦
      (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T c.1 c.2 = T (c.1 + 1) c.2 :=
  (rfl)

/-- Characterization of membership in `SkewReversePlanePartition.redundantCells`. -/
@[simp, grind =]
theorem mem_redundantCells {T : SkewReversePlanePartition inner outer} {c : ℕ × ℕ} :
    c ∈ T.redundantCells ↔
      c ∈ outer.cells \ inner.cells ∧ (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧
        T c.1 c.2 = T (c.1 + 1) c.2 := by
  rw [redundantCells_def, Finset.mem_filter]

/-- The **column equalities vector** (`ceq` statistic) of a skew reverse plane partition `T`:
`T.ceq i` is the number of redundant cells of `T` in 0-indexed row `i`. -/
noncomputable def ceq (T : SkewReversePlanePartition inner outer) : ℕ →₀ ℕ :=
  (T.redundantCells.val.map Prod.fst).toFinsupp

/-- Unfolds `SkewReversePlanePartition.ceq`. -/
theorem ceq_def (T : SkewReversePlanePartition inner outer) :
    T.ceq = (T.redundantCells.val.map Prod.fst).toFinsupp :=
  (rfl)

/-- `T.ceq i` counts the redundant cells of `T` lying in row `i`. -/
@[simp, grind =]
theorem ceq_apply (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    T.ceq i = (T.redundantCells.filter fun c ↦ c.1 = i).card := by
  rw [ceq_def, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- Column-filter form of `T.ceq i`: the number of columns `j` for which `(i, j)` is a redundant
cell of `T`. -/
theorem ceq_apply_eq_card_filter_col (T : SkewReversePlanePartition inner outer) (i : ℕ) :
    T.ceq i = ((Finset.range (outer.rowLen 0)).filter fun j ↦ (i, j) ∈ T.redundantCells).card := by
  rw [ceq_apply]
  refine Finset.card_nbij' Prod.snd (Prod.mk i) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, mem_redundantCells] at hc
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · have ho := (mem_sdiff_iff_rowLen.mp hc.1.1).2
      exact ho.trans_le (outer.rowLen_anti 0 c.1 (Nat.zero_le _))
    · rw [← hc.2]
      exact mem_redundantCells.mpr hc.1
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hj.2, rfl⟩)
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    exact Prod.ext hc.2.symm rfl
  · intro j _
    rfl

/-- The sum of `T.ceq` over all rows equals the number of redundant cells of `T`. -/
theorem sum_ceq_eq_card_redundantCells (T : SkewReversePlanePartition inner outer) :
    (T.ceq.sum fun _ m ↦ m) = T.redundantCells.card := by
  refine (Finsupp.card_toMultiset T.ceq).symm.trans ?_
  rw [ceq_def, Multiset.toFinsupp_toMultiset, Multiset.card_map, Finset.card_def]

/-- `T.ceq` vanishes on row `i` whenever `outer` has no cells in row `i + 1`. -/
theorem ceq_eq_zero_of_colLen_le (T : SkewReversePlanePartition inner outer) {i : ℕ}
    (hi : outer.colLen 0 ≤ i + 1) : T.ceq i = 0 := by
  rw [ceq_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hci
  rw [mem_redundantCells] at hc
  have ho : c.1 + 1 < outer.colLen 0 :=
    YoungDiagram.lt_colLen_zero_of_mem (Finset.mem_sdiff.mp hc.2.1).1
  omega

/-- The support of `T.ceq` lies inside `Finset.range (outer.colLen 0 - 1)`. -/
theorem support_ceq_subset (T : SkewReversePlanePartition inner outer) :
    T.ceq.support ⊆ Finset.range (outer.colLen 0 - 1) := by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  refine Finset.mem_range.mpr ?_
  by_contra hle
  exact hi (T.ceq_eq_zero_of_colLen_le (by omega))

/-- `T.ceq` vanishes identically if and only if `T` has no redundant cells. -/
theorem ceq_eq_zero_iff (T : SkewReversePlanePartition inner outer) :
    T.ceq = 0 ↔ T.redundantCells = ∅ := by
  constructor
  · intro h
    have hsum := T.sum_ceq_eq_card_redundantCells
    rw [h, Finsupp.sum_zero_index] at hsum
    exact Finset.card_eq_zero.mp hsum.symm
  · intro h
    ext i
    rw [ceq_apply, h, Finset.filter_empty, Finset.card_empty, Finsupp.coe_zero, Pi.zero_apply]

/-- A skew reverse plane partition is strictly increasing down every column of the skew shape if
and only if `T.ceq = 0`. -/
theorem isColStrict_iff_ceq_eq_zero (T : SkewReversePlanePartition inner outer) :
    (∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer → T i₁ j < T i₂ j) ↔
      T.ceq = 0 := by
  constructor
  · intro hstrict
    rw [ceq_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_redundantCells] at hc
    have hlt := hstrict (Nat.lt_add_one c.1) (Finset.mem_sdiff.mp hc.1).2
      (Finset.mem_sdiff.mp hc.2.1).1
    omega
  · intro hceq i₁ i₂ j hi h₁ h₂
    rw [ceq_eq_zero_iff, Finset.eq_empty_iff_forall_notMem] at hceq
    have hc₁ : (i₁, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hc₂ : (i₁ + 1, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi le_rfl h₂,
        fun h ↦ h₁ (inner.up_left_mem (Nat.le_succ i₁) le_rfl h)⟩
    have hle₁ : T i₁ j ≤ T (i₁ + 1) j :=
      T.col_weak (Nat.lt_add_one i₁) (Finset.mem_sdiff.mp hc₂).1
    have hle₂ : T (i₁ + 1) j ≤ T i₂ j := T.col_weak_of_le hi h₂
    have hne : T i₁ j ≠ T (i₁ + 1) j := by
      intro heq
      exact hceq (i₁, j) (mem_redundantCells.mpr ⟨hc₁, hc₂, heq⟩)
    omega

/-- A skew reverse plane partition arises from a `TauCeti.SkewSemistandardYoungTableau` via
`SkewReversePlanePartition.ofSkewSSYT` if and only if `T.ceq = 0`. -/
theorem exists_ofSkewSSYT_iff_ceq_eq_zero (T : SkewReversePlanePartition inner outer) :
    (∃ S : SkewSemistandardYoungTableau inner outer, ofSkewSSYT S = T) ↔ T.ceq = 0 := by
  constructor
  · rintro ⟨S, rfl⟩
    rw [← isColStrict_iff_ceq_eq_zero]
    intro i₁ i₂ j hi h₁ h₂
    simpa only [ofSkewSSYT_apply] using S.col_strict hi h₁ h₂
  · intro hceq
    refine ⟨{
      entry := T
      le := T.le
      row_weak' := fun hj h₁ h₂ ↦ T.row_weak' hj h₁ h₂
      col_strict' := fun hi h₁ h₂ ↦ ((isColStrict_iff_ceq_eq_zero T).mpr hceq) hi h₁ h₂
      zeros_inner' := fun h ↦ T.zeros_of_mem_inner h
      zeros' := fun h ↦ T.zeros h }, ?_⟩
    ext i j
    rfl

/-! ### Column-letter pairs and the `ircont` statistic -/

/-- The **column-letter pairs** of a skew reverse plane partition `T`: the distinct pairs `(j, k)`
such that column `j` contains a skew cell with entry `k`. -/
def colLetterPairs (T : SkewReversePlanePartition inner outer) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).image fun c ↦ (c.2, T c.1 c.2)

/-- Unfolds `SkewReversePlanePartition.colLetterPairs`. -/
theorem colLetterPairs_def (T : SkewReversePlanePartition inner outer) :
    T.colLetterPairs = (outer.cells \ inner.cells).image fun c ↦ (c.2, T c.1 c.2) :=
  (rfl)

/-- Characterization of membership in `SkewReversePlanePartition.colLetterPairs`. -/
@[simp, grind =]
theorem mem_colLetterPairs {T : SkewReversePlanePartition inner outer} {p : ℕ × ℕ} :
    p ∈ T.colLetterPairs ↔ ∃ i, (i, p.1) ∈ outer.cells \ inner.cells ∧ T i p.1 = p.2 := by
  rw [colLetterPairs_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    exact ⟨i, hij, rfl⟩
  · rintro ⟨i, hij, hp⟩
    exact ⟨(i, p.1), hij, Prod.ext rfl hp⟩

/-- The **irredundant content** (`ircont` statistic) of a skew reverse plane partition `T`:
`T.ircont k` is the number of columns containing at least one skew cell with entry `k`. -/
noncomputable def ircont (T : SkewReversePlanePartition inner outer) : ℕ →₀ ℕ :=
  (T.colLetterPairs.val.map Prod.snd).toFinsupp

/-- Unfolds `SkewReversePlanePartition.ircont`. -/
theorem ircont_def (T : SkewReversePlanePartition inner outer) :
    T.ircont = (T.colLetterPairs.val.map Prod.snd).toFinsupp :=
  (rfl)

/-- `T.ircont k` counts the column-letter pairs of `T` whose letter is `k`. -/
@[simp, grind =]
theorem ircont_apply (T : SkewReversePlanePartition inner outer) (k : ℕ) :
    T.ircont k = (T.colLetterPairs.filter fun p ↦ p.2 = k).card := by
  rw [ircont_def, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- Column-filter form of `T.ircont k`: the number of columns `j` of `outer` containing an
entry `k` at a skew cell. -/
theorem ircont_apply_eq_card_filter_col (T : SkewReversePlanePartition inner outer) (k : ℕ) :
    T.ircont k =
      ((Finset.range (outer.rowLen 0)).filter fun j ↦ (j, k) ∈ T.colLetterPairs).card := by
  rw [ircont_apply]
  refine Finset.card_nbij' Prod.fst (fun j ↦ (j, k)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_colLetterPairs] at hp
    obtain ⟨i, hi, hp₂⟩ := hp.1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · exact (mem_sdiff_iff_rowLen.mp hi).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))
    · rw [← hp.2]
      exact mem_colLetterPairs.mpr ⟨i, hi, hp₂⟩
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hj.2, rfl⟩)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact Prod.ext rfl hp.2.symm
  · intro j _
    rfl

/-- The sum of `T.ircont` over all letters equals the number of column-letter pairs of `T`. -/
theorem sum_ircont_eq_card_colLetterPairs (T : SkewReversePlanePartition inner outer) :
    (T.ircont.sum fun _ m ↦ m) = T.colLetterPairs.card := by
  refine (Finsupp.card_toMultiset T.ircont).symm.trans ?_
  rw [ircont_def, Multiset.toFinsupp_toMultiset, Multiset.card_map, Finset.card_def]

/-- For a semistandard skew tableau `T`, the irredundant content of `ofSkewSSYT T` coincides with
`T.content`. -/
theorem ircont_ofSkewSSYT (T : SkewSemistandardYoungTableau inner outer) :
    (ofSkewSSYT T).ircont = T.content := by
  ext k
  rw [ircont_apply, T.content_apply]
  refine (Finset.card_bij (fun c _ ↦ (c.2, T c.1 c.2)) ?_ ?_ ?_).symm
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact Finset.mem_filter.mpr ⟨mem_colLetterPairs.mpr ⟨c.1, hc.1, rfl⟩, hc.2⟩
  · intro c₁ hc₁ c₂ hc₂ h
    rw [Finset.mem_filter] at hc₁ hc₂
    obtain ⟨hj, hT⟩ := Prod.mk.inj h
    have hneq : ∀ a b : ℕ × ℕ, a ∈ outer.cells \ inner.cells → b ∈ outer.cells \ inner.cells →
        a.2 = b.2 → T a.1 a.2 = T b.1 b.2 → ¬ a.1 < b.1 := by
      intro a b ha hb hab hTab hlt
      have := T.col_strict hlt (Finset.mem_sdiff.mp ha).2
        (hab ▸ (Finset.mem_sdiff.mp hb).1)
      rw [← hab] at hTab
      omega
    have hi : c₁.1 = c₂.1 := by
      rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
      · exact False.elim (hneq c₁ c₂ hc₁.1 hc₂.1 hj hT hlt)
      · exact heq
      · exact False.elim (hneq c₂ c₁ hc₂.1 hc₁.1 hj.symm hT.symm hgt)
    exact Prod.ext hi hj
  · intro p hp
    rw [Finset.mem_filter, mem_colLetterPairs] at hp
    obtain ⟨⟨i, hi, hp₂⟩, hpk⟩ := hp
    refine ⟨(i, p.1), Finset.mem_filter.mpr ⟨hi, ?_⟩, Prod.ext rfl ?_⟩
    · simpa only [ofSkewSSYT_apply] using hp₂.trans hpk
    · simpa only [ofSkewSSYT_apply] using hp₂

/-- **Total-weight identity**: for every skew reverse plane partition `T` of shape `outer / inner`,
the total number of redundant cells plus the total irredundant content equals the number of skew
cells `outer.card - inner.card`. -/
theorem sum_ceq_add_sum_ircont (T : SkewReversePlanePartition inner outer) :
    (T.ceq.sum fun _ m ↦ m) + (T.ircont.sum fun _ m ↦ m) = outer.card - inner.card := by
  rw [sum_ceq_eq_card_redundantCells, sum_ircont_eq_card_colLetterPairs]
  have hsub : T.redundantCells ⊆ outer.cells \ inner.cells := Finset.filter_subset _ _
  have hsdiff : ((outer.cells \ inner.cells) \ T.redundantCells).card + T.redundantCells.card =
      outer.card - inner.card := by
    rw [Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr T.le)]
  have himg : T.colLetterPairs =
      ((outer.cells \ inner.cells) \ T.redundantCells).image fun c ↦ (c.2, T c.1 c.2) := by
    ext p
    rw [Finset.mem_image, mem_colLetterPairs]
    constructor
    · rintro ⟨i₀, hi₀, hp⟩
      classical
      let P : ℕ → Prop := fun r ↦ (r, p.1) ∈ outer.cells \ inner.cells ∧ T r p.1 = p.2
      let i := Nat.findGreatest P (outer.colLen 0)
      have hi₀_le : i₀ ≤ outer.colLen 0 :=
        ((mem_sdiff_iff_colLen.mp hi₀).2.trans_le (outer.colLen_anti 0 p.1 (Nat.zero_le _))).le
      have hspec : P i := Nat.findGreatest_spec hi₀_le ⟨hi₀, hp⟩
      have hnot_red : (i, p.1) ∉ T.redundantCells := by
        intro hred
        rw [mem_redundantCells] at hred
        have hsucc_le : i + 1 ≤ outer.colLen 0 :=
          ((mem_sdiff_iff_colLen.mp hred.2.1).2.trans_le
            (outer.colLen_anti 0 p.1 (Nat.zero_le _))).le
        exact Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hsucc_le
          ⟨hred.2.1, hred.2.2.symm.trans hspec.2⟩
      exact ⟨(i, p.1), Finset.mem_sdiff.mpr ⟨hspec.1, hnot_red⟩, Prod.ext rfl hspec.2⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.1, (Finset.mem_sdiff.mp hc).1, rfl⟩
  have hinj : Set.InjOn (fun c : ℕ × ℕ ↦ (c.2, T c.1 c.2))
      ↑((outer.cells \ inner.cells) \ T.redundantCells) := by
    intro c₁ hc₁ c₂ hc₂ h
    rw [Finset.mem_coe] at hc₁ hc₂
    obtain ⟨hj, hT⟩ := Prod.mk.inj h
    have hneq : ∀ a b : ℕ × ℕ, a ∈ (outer.cells \ inner.cells) \ T.redundantCells →
        b ∈ (outer.cells \ inner.cells) \ T.redundantCells →
        a.2 = b.2 → T a.1 a.2 = T b.1 b.2 → ¬ a.1 < b.1 := by
      intro a b ha hb hab hTab hlt
      rw [Finset.mem_sdiff] at ha hb
      have hmid : (a.1 + 1, a.2) ∈ outer.cells \ inner.cells :=
        col_interval_mem_sdiff ha.1 (hab ▸ hb.1) (Nat.le_succ a.1) hlt
      have hle₁ : T a.1 a.2 ≤ T (a.1 + 1) a.2 :=
        T.col_weak (Nat.lt_add_one a.1) (Finset.mem_sdiff.mp hmid).1
      have hle₂ : T (a.1 + 1) a.2 ≤ T b.1 a.2 :=
        T.col_weak_of_le hlt (hab ▸ (Finset.mem_sdiff.mp hb.1).1)
      have heq : T a.1 a.2 = T (a.1 + 1) a.2 := by rw [← hab] at hTab; omega
      exact ha.2 (mem_redundantCells.mpr ⟨ha.1, hmid, heq⟩)
    have hi : c₁.1 = c₂.1 := by
      rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
      · exact False.elim (hneq c₁ c₂ hc₁ hc₂ hj hT hlt)
      · exact heq
      · exact False.elim (hneq c₂ c₁ hc₂ hc₁ hj.symm hT.symm hgt)
    exact Prod.ext hi hj
  rw [himg, Finset.card_image_of_injOn hinj]
  omega

/-- The total irredundant content of a skew reverse plane partition is at most the number of skew
cells. -/
theorem sum_ircont_le (T : SkewReversePlanePartition inner outer) :
    (T.ircont.sum fun _ m ↦ m) ≤ outer.card - inner.card := by
  have h := T.sum_ceq_add_sum_ircont
  omega

/-- The total number of redundant cells of a skew reverse plane partition is at most the number of
skew cells. -/
theorem sum_ceq_le (T : SkewReversePlanePartition inner outer) :
    (T.ceq.sum fun _ m ↦ m) ≤ outer.card - inner.card := by
  have h := T.sum_ceq_add_sum_ircont
  omega

/-- The total irredundant content equals the number of skew cells if and only if `T.ceq = 0`. -/
theorem sum_ircont_eq_card_iff_ceq_eq_zero (T : SkewReversePlanePartition inner outer) :
    (T.ircont.sum fun _ m ↦ m) = outer.card - inner.card ↔ T.ceq = 0 := by
  have h := T.sum_ceq_add_sum_ircont
  rw [sum_ceq_eq_card_redundantCells] at h
  rw [ceq_eq_zero_iff, ← Finset.card_eq_zero]
  omega

end SkewReversePlanePartition

/-- Reverse plane partitions of skew shape `outer / inner` with entries in `Fin n`.
Only entries on the skew cells are bounded; entries elsewhere are zero by definition. -/
abbrev BoundedSkewRPP (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {T : SkewReversePlanePartition inner outer //
    ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T i j < n}

namespace BoundedSkewRPP

variable {n m : ℕ} {inner outer : YoungDiagram}

/-- Every entry on a skew cell belongs to the bounded alphabet. -/
theorem entry_lt (T : BoundedSkewRPP n inner outer) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : T.1 i j < n :=
  T.2 i j h

/-- A bounded skew reverse plane partition is determined by its entries on the skew cells. -/
@[ext]
theorem ext {T U : BoundedSkewRPP n inner outer}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.1 i j = U.1 i j) : T = U := by
  refine Subtype.ext (SkewReversePlanePartition.ext fun i j ↦ ?_)
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h i j hc
  · rw [T.1.zeros_of_notMem_sdiff hc, U.1.zeros_of_notMem_sdiff hc]

/-- There are no bounded skew reverse plane partitions unless the inner diagram is contained in the
outer one. -/
theorem isEmpty_of_not_le (h : ¬ inner ≤ outer) : IsEmpty (BoundedSkewRPP n inner outer) :=
  ⟨fun T ↦ h T.1.le⟩

/-- There are finitely many skew reverse plane partitions in a finite alphabet. -/
instance finite (n : ℕ) (inner outer : YoungDiagram) :
    Finite (BoundedSkewRPP n inner outer) := by
  refine Finite.of_injective (β := ↥(outer.cells \ inner.cells) → Fin n)
    (fun T c ↦ ⟨T.1 c.1.1 c.1.2, T.entry_lt c.2⟩) ?_
  intro T U h
  exact ext fun i j hc ↦ congrArg Fin.val (congrFun h ⟨(i, j), hc⟩)

/-- Classical `Fintype` instance on `BoundedSkewRPP n inner outer`. -/
noncomputable instance instFintype (n : ℕ) (inner outer : YoungDiagram) :
    Fintype (BoundedSkewRPP n inner outer) :=
  .ofFinite _

/-- Enlarge the alphabet without changing any entry. -/
def castLE (h : n ≤ m) (T : BoundedSkewRPP n inner outer) :
    BoundedSkewRPP m inner outer :=
  ⟨T.1, fun _ _ hc ↦ (T.entry_lt hc).trans_le h⟩

/-- Enlarging the alphabet leaves the underlying skew reverse plane partition unchanged. -/
@[simp, grind =]
theorem coe_castLE (h : n ≤ m) (T : BoundedSkewRPP n inner outer) :
    (castLE h T).1 = T.1 :=
  (rfl)

/-- Enlargement of the alphabet is injective. -/
theorem castLE_injective (h : n ≤ m) :
    Function.Injective (castLE (inner := inner) (outer := outer) h) := by
  intro T U hTU
  exact Subtype.ext (by simpa only [coe_castLE] using congrArg Subtype.val hTU)

/-- A bounded skew reverse plane partition comes from alphabet enlargement exactly when all its
skew entries lie in the smaller alphabet. -/
theorem exists_castLE_iff (h : n ≤ m) (T : BoundedSkewRPP m inner outer) :
    (∃ U, castLE h U = T) ↔ ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.1 i j < n := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.2
  · intro hT
    exact ⟨⟨T.1, hT⟩, rfl⟩

/-- A letter outside the bounded alphabet has irredundant content zero. -/
theorem ircont_eq_zero_of_le (T : BoundedSkewRPP n inner outer) {k : ℕ} (hk : n ≤ k) :
    T.1.ircont k = 0 := by
  rw [SkewReversePlanePartition.ircont_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp he
  rw [SkewReversePlanePartition.mem_colLetterPairs] at hp
  obtain ⟨i, hi, hT⟩ := hp
  have := T.entry_lt hi
  omega

/-- The support of the irredundant content of a bounded skew reverse plane partition lies in
`Finset.range n`. -/
theorem support_ircont_subset_range (T : BoundedSkewRPP n inner outer) :
    T.1.ircont.support ⊆ Finset.range n := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  exact Finset.mem_range.mpr (not_le.mp fun hnk ↦ hk (T.ircont_eq_zero_of_le hnk))

/-- The empty skew shape has exactly one bounded reverse plane partition, even in the empty
alphabet. -/
instance instUnique (n : ℕ) (μ : YoungDiagram) : Unique (BoundedSkewRPP n μ μ) where
  default := ⟨{
    entry := fun _ _ ↦ 0
    le := le_rfl
    row_weak' := fun _ _ _ ↦ le_rfl
    col_weak' := fun _ _ _ ↦ le_rfl
    zeros_inner' := fun _ ↦ rfl
    zeros' := fun _ ↦ rfl }, by simp⟩
  uniq T := ext fun _ _ hc ↦ by simp at hc

end BoundedSkewRPP

/-- There are no skew reverse plane partitions in the empty alphabet on a nonempty skew shape
`outer / inner`. -/
theorem isEmpty_boundedSkewRPP_zero_of_lt {inner outer : YoungDiagram} (h : inner < outer) :
    IsEmpty (BoundedSkewRPP 0 inner outer) := by
  refine ⟨fun T ↦ ?_⟩
  obtain ⟨⟨i, j⟩, ho, hi⟩ := Finset.exists_of_ssubset (YoungDiagram.cells_ssubset_iff.mpr h)
  exact absurd (T.entry_lt (Finset.mem_sdiff.mpr ⟨ho, hi⟩)) (Nat.not_lt_zero _)

namespace SkewReversePlanePartition

variable {inner outer : YoungDiagram}

/-- Restricting the `ircont` fiber `{T : SkewReversePlanePartition inner outer // T.ircont = α}` to
bounded reverse plane partitions in `Fin n` whenever `α.support ⊆ Finset.range n`. -/
def ircontFiberEquivBounded {n : ℕ} {α : ℕ →₀ ℕ} (hα : ∀ k ∈ α.support, k < n) :
    {T : SkewReversePlanePartition inner outer // T.ircont = α} ≃
      {T : BoundedSkewRPP n inner outer // T.1.ircont = α} where
  toFun := fun ⟨T, hT⟩ ↦ by
    refine ⟨⟨T, fun i j hij ↦ hα (T i j) ?_⟩, hT⟩
    have hsupp : T i j ∈ T.ircont.support := by
      rw [Finsupp.mem_support_iff, ircont_apply]
      have hpos : 0 < (T.colLetterPairs.filter fun p ↦ p.2 = T i j).card :=
        Finset.card_pos.mpr ⟨(j, T i j),
          Finset.mem_filter.mpr ⟨mem_colLetterPairs.mpr ⟨i, hij, rfl⟩, rfl⟩⟩
      exact hpos.ne'
    rwa [← hT]
  invFun T := ⟨T.1.1, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restriction equivalence preserves the underlying skew reverse plane partition. -/
@[simp]
theorem ircontFiberEquivBounded_apply {n : ℕ} {α : ℕ →₀ ℕ} (hα : ∀ k ∈ α.support, k < n)
    (T : {T : SkewReversePlanePartition inner outer // T.ircont = α}) :
    (ircontFiberEquivBounded hα T).1.1 = T.1 :=
  (rfl)

/-- The inverse restriction equivalence preserves the underlying skew reverse plane partition. -/
@[simp]
theorem ircontFiberEquivBounded_symm_apply {n : ℕ} {α : ℕ →₀ ℕ} (hα : ∀ k ∈ α.support, k < n)
    (T : {T : BoundedSkewRPP n inner outer // T.1.ircont = α}) :
    ((ircontFiberEquivBounded hα).symm T).1 = T.1.1 :=
  (rfl)

/-- There are finitely many skew reverse plane partitions of a fixed shape and irredundant
content. -/
instance finite_ircont_eq (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SkewReversePlanePartition inner outer // T.ircont = α} := by
  let n := (∑ k ∈ α.support, k) + 1
  have hα : ∀ k ∈ α.support, k < n := fun k hk ↦
    Nat.lt_succ_of_le (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hk)
  exact Finite.of_equiv _ (ircontFiberEquivBounded (inner := inner) (outer := outer) hα).symm

end SkewReversePlanePartition

end Papers.arxiv_1509_03803
