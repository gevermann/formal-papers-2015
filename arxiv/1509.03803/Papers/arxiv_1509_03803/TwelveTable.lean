module

public import Papers.arxiv_1509_03803.ReversePlanePartition

/-!
# 12-tables, column classification, separators, `flip`, benign tables, and descent resolution

This module formalizes 12-tables, column classification, column separators (`sep`, `seplist`), the
column-flip involution `flip`, descents, benign 12-tables, the signature weight `ell`, and descent
resolution `res` from Sections 4 and 5.1–5.3 of Pavel Galashin, Darij Grinberg, and Gaku Liu,
*Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

Following the 0-indexed conventions of `Papers.arxiv_1509_03803.ReversePlanePartition`, rows and
columns are indexed by `ℕ`, and entries `< 2` correspond to the source alphabet `{1, 2}` (`0` for
`1`, `1` for `2`).

## Main declarations

* `TwelveTable`: fillings of `outer / inner` by `{0, 1}` weakly increasing down columns,
  with `BoundedSkewRPP.toTwelveTable`, `ceq`, and `ircont`.
* `ColType`, `TwelveTable.colType`, `TwelveTable.sep`, `TwelveTable.seplist`: column
  classification into empty, `0`-pure, `1`-pure, and mixed columns, with column separators.
* `TwelveTable.flip`: the column-wise involution swapping `0`-pure and `1`-pure columns.
* `TwelveTable.IsDescent`, `TwelveTable.IsBenign`, `BenignTable`,
  `BoundedSkewRPP.toBenignTable`, `BenignTable.flipBenign`,
  `TwelveTable.not_both_mixed_of_isDescent`, `TwelveTable.descentCase`.
* `TwelveTable.sig`, `TwelveTable.ell`: the signature weight decreasing under descent resolution.
* `BenignTable.res`: single-step descent resolution and the six invariance/descent/weight
  properties.

## Source correspondence (`groth1.tex`)

* Section 4 (Definition 4.1, lines 735–878): `TwelveTable`, `ColType`, `TwelveTable.flip`.
* Section 5.1 (Definition 5.1, Eqs. (2)–(4), Remark 5.2, lines 880–1182):
  `TwelveTable.sig`, `TwelveTable.ell`, `TwelveTable.IsDescent`, `TwelveTable.sep`,
  `TwelveTable.seplist`, `TwelveTable.IsBenign`, `BenignTable`, `TwelveTable.ceq_flip`,
  `TwelveTable.ircont_flip`.
* Section 5.3 (Example 5.3, Proposition 5.4, lines 1208–1616):
  `BenignTable.res` and its properties (`res_eq_of_ne`, `res_col_congr`, `ceq_res`,
  `ircont_res`, `isDescent_flip_res`, `res_flip_res`, `ell_res_lt`).
-/

public section

namespace Papers.arxiv_1509_03803

/-- A **12-table** of skew shape `outer / inner`: a filling of `outer.cells \ inner.cells` by
entries `< 2` (`0` and `1`), weakly increasing down each column and vanishing off skew cells. -/
structure TwelveTable (inner outer : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- The inner diagram is contained in the outer one. -/
  le : inner ≤ outer
  /-- Entries are weakly increasing down each column of the skew shape. -/
  col_weak' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₁ j ≤ entry i₂ j
  /-- `entry` vanishes on the cells of the inner diagram. -/
  zeros_inner' : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = 0
  /-- `entry` vanishes off the outer diagram. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = 0
  /-- Every skew entry is either `0` or `1`. -/
  entry_lt' : ∀ {i j : ℕ}, (i, j) ∈ outer.cells \ inner.cells → entry i j < 2

namespace TwelveTable

variable {inner outer : YoungDiagram}

/-- Coercion of a 12-table to its underlying entry function. -/
instance instFunLike : FunLike (TwelveTable inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by cases T; cases T'; congr

@[simp]
theorem entry_eq_coe (T : TwelveTable inner outer) : T.entry = ⇑T := rfl

@[ext]
theorem ext {T T' : TwelveTable inner outer} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)

/-- The entries of a 12-table are weakly increasing down each column, up to the outer diagram. -/
theorem col_weak (T : TwelveTable inner outer) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j := by
  by_cases h₁ : (i₁, j) ∈ inner
  · exact (T.zeros_inner' h₁).le.trans (Nat.zero_le _)
  · exact T.col_weak' hi h₁ h₂

/-- The entries of a 12-table are weakly increasing down each column, for weakly ordered rows. -/
theorem col_weak_of_le (T : TwelveTable inner outer) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j := by
  rcases hi.eq_or_lt with rfl | hi
  · exact le_rfl
  · exact T.col_weak hi h₂

/-- A 12-table vanishes on the cells of the inner diagram. -/
theorem zeros_of_mem_inner (T : TwelveTable inner outer) {i j : ℕ} (h : (i, j) ∈ inner) :
    T i j = 0 := T.zeros_inner' h

/-- A 12-table vanishes off the outer diagram. -/
theorem zeros (T : TwelveTable inner outer) {i j : ℕ} (h : (i, j) ∉ outer) : T i j = 0 :=
  T.zeros' h

/-- A 12-table vanishes off its skew cells. -/
theorem zeros_of_notMem_sdiff (T : TwelveTable inner outer) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = 0 := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, not_and_not_right] at h
  by_cases ho : (i, j) ∈ outer
  · exact T.zeros_of_mem_inner (h ho)
  · exact T.zeros ho

/-- Every skew entry of a 12-table is strictly less than `2`. -/
theorem entry_lt (T : TwelveTable inner outer) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : T i j < 2 := T.entry_lt' h

/-- Every entry of a 12-table is `0` or `1`. -/
theorem entry_eq_zero_or_one (T : TwelveTable inner outer) (i j : ℕ) :
    T i j = 0 ∨ T i j = 1 := by
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · have := T.entry_lt hc; omega
  · exact Or.inl (T.zeros_of_notMem_sdiff hc)

private theorem eq_of_mem_sdiff {T T' : TwelveTable inner outer}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T i j = T' i j) : T = T' := by
  refine ext fun i j ↦ ?_
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h i j hc
  · rw [T.zeros_of_notMem_sdiff hc, T'.zeros_of_notMem_sdiff hc]

/-- The set of 12-tables of a fixed skew shape is finite. -/
instance instFinite (inner outer : YoungDiagram) : Finite (TwelveTable inner outer) := by
  refine Finite.of_injective (β := ↥(outer.cells \ inner.cells) → Fin 2)
    (fun T c ↦ ⟨T c.1.1 c.1.2, T.entry_lt c.2⟩) ?_
  intro T U h; exact eq_of_mem_sdiff fun i j hc ↦ congrArg Fin.val (congrFun h ⟨(i, j), hc⟩)

/-- Classical `Fintype` instance on `TwelveTable inner outer`. -/
noncomputable instance instFintype (inner outer : YoungDiagram) :
    Fintype (TwelveTable inner outer) := .ofFinite _

end TwelveTable

namespace BoundedSkewRPP

variable {inner outer : YoungDiagram}

/-- Canonical embedding of a 12-rpp into 12-tables of the same skew shape. -/
def toTwelveTable (T : BoundedSkewRPP 2 inner outer) : TwelveTable inner outer where
  entry := T.1
  le := T.1.le
  col_weak' hi _ h₂ := T.1.col_weak hi h₂
  zeros_inner' h := T.1.zeros_of_mem_inner h
  zeros' h := T.1.zeros h
  entry_lt' h := T.entry_lt h

@[simp, grind =]
theorem toTwelveTable_apply (T : BoundedSkewRPP 2 inner outer) (i j : ℕ) :
    T.toTwelveTable i j = T.1 i j := (rfl)

/-- The canonical embedding of 12-rpps into 12-tables is injective. -/
theorem toTwelveTable_injective :
    Function.Injective (toTwelveTable (inner := inner) (outer := outer)) := by
  intro T U h; refine BoundedSkewRPP.ext fun i j _ ↦ ?_
  simpa only [toTwelveTable_apply] using congrFun (DFunLike.congr_fun h i) j

end BoundedSkewRPP

namespace TwelveTable

variable {inner outer : YoungDiagram}

/-! ### Redundant cells, `ceq`, column-letter pairs, and `ircont` -/

/-- The **redundant cells** of a 12-table `T`. -/
def redundantCells (T : TwelveTable inner outer) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).filter fun c ↦
    (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T c.1 c.2 = T (c.1 + 1) c.2

/-- Unfolds `TwelveTable.redundantCells`. -/
theorem redundantCells_def (T : TwelveTable inner outer) :
    T.redundantCells = (outer.cells \ inner.cells).filter fun c ↦
      (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T c.1 c.2 = T (c.1 + 1) c.2 := (rfl)

@[simp, grind =]
theorem mem_redundantCells {T : TwelveTable inner outer} {c : ℕ × ℕ} :
    c ∈ T.redundantCells ↔ c ∈ outer.cells \ inner.cells ∧
      (c.1 + 1, c.2) ∈ outer.cells \ inner.cells ∧ T c.1 c.2 = T (c.1 + 1) c.2 := by
  rw [redundantCells_def, Finset.mem_filter]

/-- The **column equalities vector** (`ceq` statistic) of a 12-table `T`. -/
noncomputable def ceq (T : TwelveTable inner outer) : ℕ →₀ ℕ :=
  (T.redundantCells.val.map Prod.fst).toFinsupp

/-- Unfolds `TwelveTable.ceq`. -/
theorem ceq_def (T : TwelveTable inner outer) :
    T.ceq = (T.redundantCells.val.map Prod.fst).toFinsupp := (rfl)

@[simp, grind =]
theorem ceq_apply (T : TwelveTable inner outer) (i : ℕ) :
    T.ceq i = (T.redundantCells.filter fun c ↦ c.1 = i).card := by
  rw [ceq_def, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- Column-filter form of `T.ceq i`. -/
theorem ceq_apply_eq_card_filter_col (T : TwelveTable inner outer) (i : ℕ) :
    T.ceq i = ((Finset.range (outer.rowLen 0)).filter fun j ↦ (i, j) ∈ T.redundantCells).card := by
  rw [ceq_apply]
  refine Finset.card_nbij' Prod.snd (Prod.mk i) (fun c hc ↦ ?_) (fun j hj ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_coe, Finset.mem_filter, mem_redundantCells] at hc
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((mem_sdiff_iff_rowLen.mp hc.1.1).2.trans_le (outer.rowLen_anti 0 c.1 (Nat.zero_le _))),
      hc.2 ▸ mem_redundantCells.mpr hc.1⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hj
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hj.2, rfl⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hc; exact Prod.ext hc.2.symm rfl

private theorem redundantCells_toTwelveTable (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.redundantCells = T.1.redundantCells := by
  ext c; simp [mem_redundantCells, SkewReversePlanePartition.mem_redundantCells]

/-- `ceq` agrees with `SkewReversePlanePartition.ceq` on embedded 12-rpps. -/
@[simp, grind =]
theorem ceq_toTwelveTable (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.ceq = T.1.ceq := by
  ext i; rw [ceq_apply, SkewReversePlanePartition.ceq_apply, redundantCells_toTwelveTable]

/-- The **column-letter pairs** of a 12-table `T`. -/
def colLetterPairs (T : TwelveTable inner outer) : Finset (ℕ × ℕ) :=
  (outer.cells \ inner.cells).image fun c ↦ (c.2, T c.1 c.2)

/-- Unfolds `TwelveTable.colLetterPairs`. -/
theorem colLetterPairs_def (T : TwelveTable inner outer) :
    T.colLetterPairs = (outer.cells \ inner.cells).image fun c ↦ (c.2, T c.1 c.2) := (rfl)

@[simp, grind =]
theorem mem_colLetterPairs {T : TwelveTable inner outer} {p : ℕ × ℕ} :
    p ∈ T.colLetterPairs ↔ ∃ i, (i, p.1) ∈ outer.cells \ inner.cells ∧ T i p.1 = p.2 := by
  rw [colLetterPairs_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, _⟩, hij, rfl⟩; exact ⟨i, hij, rfl⟩
  · rintro ⟨i, hij, hp⟩; exact ⟨(i, p.1), hij, Prod.ext rfl hp⟩

/-- The **irredundant content** (`ircont` statistic) of a 12-table `T`. -/
noncomputable def ircont (T : TwelveTable inner outer) : ℕ →₀ ℕ :=
  (T.colLetterPairs.val.map Prod.snd).toFinsupp

/-- Unfolds `TwelveTable.ircont`. -/
theorem ircont_def (T : TwelveTable inner outer) :
    T.ircont = (T.colLetterPairs.val.map Prod.snd).toFinsupp := (rfl)

@[simp, grind =]
theorem ircont_apply (T : TwelveTable inner outer) (k : ℕ) :
    T.ircont k = (T.colLetterPairs.filter fun p ↦ p.2 = k).card := by
  rw [ircont_def, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- Column-filter form of `T.ircont k`. -/
theorem ircont_apply_eq_card_filter_col (T : TwelveTable inner outer) (k : ℕ) :
    T.ircont k =
      ((Finset.range (outer.rowLen 0)).filter fun j ↦ (j, k) ∈ T.colLetterPairs).card := by
  rw [ircont_apply]
  refine Finset.card_nbij' Prod.fst (fun j ↦ (j, k)) (fun p hp ↦ ?_) (fun j hj ↦ ?_)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_coe, Finset.mem_filter, mem_colLetterPairs] at hp
    obtain ⟨i, hi, hp₂⟩ := hp.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((mem_sdiff_iff_rowLen.mp hi).2.trans_le (outer.rowLen_anti 0 i (Nat.zero_le _))),
      hp.2 ▸ mem_colLetterPairs.mpr ⟨i, hi, hp₂⟩⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hj
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hj.2, rfl⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hp; exact Prod.ext rfl hp.2.symm

private theorem colLetterPairs_toTwelveTable (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.colLetterPairs = T.1.colLetterPairs := by
  ext p; simp [mem_colLetterPairs, SkewReversePlanePartition.mem_colLetterPairs]

/-- `ircont` agrees with `SkewReversePlanePartition.ircont` on embedded 12-rpps. -/
@[simp, grind =]
theorem ircont_toTwelveTable (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.ircont = T.1.ircont := by
  ext k; rw [ircont_apply, SkewReversePlanePartition.ircont_apply, colLetterPairs_toTwelveTable]

/-- Every letter `≥ 2` has irredundant content `0` in a 12-table. -/
theorem ircont_eq_zero_of_two_le (T : TwelveTable inner outer) {k : ℕ} (hk : 2 ≤ k) :
    T.ircont k = 0 := by
  rw [ircont_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp _; obtain ⟨i, hi, _⟩ := mem_colLetterPairs.mp hp; have := T.entry_lt hi; omega

/-- The support of `T.ircont` is contained in `{0, 1}`. -/
theorem support_ircont_subset_two (T : TwelveTable inner outer) :
    T.ircont.support ⊆ Finset.range 2 := fun _ hk ↦ Finset.mem_range.mpr
  (not_le.mp fun h2k ↦ (Finsupp.mem_support_iff.mp hk) (T.ircont_eq_zero_of_two_le h2k))

end TwelveTable

/-! ### Column classification, separators, and `seplist` -/

/-- Classification of a column of a 12-table: empty, `0`-pure (paper's 1-pure), `1`-pure
(paper's 2-pure), or mixed (containing both `0` and `1`). -/
inductive ColType | empty | zeroPure | onePure | mixed
  deriving DecidableEq, Repr

namespace TwelveTable

variable {inner outer : YoungDiagram}

/-- Classification of column `k` of a 12-table `T`. -/
def colType (T : TwelveTable inner outer) (k : ℕ) : ColType :=
  if outer.colLen k ≤ inner.colLen k then .empty
  else if T (inner.colLen k) k = 0 then
    if T (outer.colLen k - 1) k = 1 then .mixed else .zeroPure
  else .onePure

/-- Unfolds `TwelveTable.colType`. -/
theorem colType_def (T : TwelveTable inner outer) (k : ℕ) :
    T.colType k = if outer.colLen k ≤ inner.colLen k then .empty
      else if T (inner.colLen k) k = 0 then
        if T (outer.colLen k - 1) k = 1 then .mixed else .zeroPure
      else .onePure := (rfl)

private theorem top_sdiff {k : ℕ} (h : inner.colLen k < outer.colLen k) :
    (inner.colLen k, k) ∈ outer.cells \ inner.cells := mem_sdiff_iff_colLen.mpr ⟨le_rfl, h⟩

private theorem bot_sdiff {k : ℕ} (h : inner.colLen k < outer.colLen k) :
    (outer.colLen k - 1, k) ∈ outer.cells \ inner.cells :=
  mem_sdiff_iff_colLen.mpr ⟨by omega, by omega⟩

theorem colType_eq_empty_iff (T : TwelveTable inner outer) (k : ℕ) :
    T.colType k = .empty ↔ ∀ r, (r, k) ∉ outer.cells \ inner.cells := by
  rw [colType_def]; split_ifs with hle
  · exact iff_of_true rfl fun r hr ↦ by have := mem_sdiff_iff_colLen.mp hr; omega
  all_goals exact iff_of_false (by decide) fun h ↦ h _ (top_sdiff (not_le.mp hle))

/-- A column beyond `outer.rowLen 0` is empty. -/
theorem colType_eq_empty_of_rowLen_le (T : TwelveTable inner outer) {k : ℕ}
    (hk : outer.rowLen 0 ≤ k) : T.colType k = .empty := by
  rw [colType_eq_empty_iff]; intro r hr
  have := (mem_sdiff_iff_rowLen.mp hr).2; have := outer.rowLen_anti 0 r (Nat.zero_le _); omega

theorem colType_eq_zeroPure_iff (T : TwelveTable inner outer) (k : ℕ) :
    T.colType k = .zeroPure ↔ (∃ r, (r, k) ∈ outer.cells \ inner.cells) ∧
      ∀ r, (r, k) ∈ outer.cells \ inner.cells → T r k = 0 := by
  rw [colType_def]; split_ifs with hle h0 h1
  · exact iff_of_false (by decide) fun ⟨⟨_, hr⟩, _⟩ ↦ by
      have := mem_sdiff_iff_colLen.mp hr; omega
  · exact iff_of_false (by decide) fun h ↦ by have := h.2 _ (bot_sdiff (not_le.mp hle)); omega
  · have hlt := not_le.mp hle; have := T.entry_lt (bot_sdiff hlt)
    refine iff_of_true rfl ⟨⟨_, top_sdiff hlt⟩, fun r hr ↦ ?_⟩
    have := mem_sdiff_iff_colLen.mp hr
    have := T.col_weak_of_le (show r ≤ outer.colLen k - 1 by omega)
      (Finset.mem_sdiff.mp (bot_sdiff hlt)).1; omega
  · exact iff_of_false (by decide) fun h ↦ h0 (h.2 _ (top_sdiff (not_le.mp hle)))

theorem colType_eq_onePure_iff (T : TwelveTable inner outer) (k : ℕ) :
    T.colType k = .onePure ↔ (∃ r, (r, k) ∈ outer.cells \ inner.cells) ∧
      ∀ r, (r, k) ∈ outer.cells \ inner.cells → T r k = 1 := by
  rw [colType_def]; split_ifs with hle h0 h1
  · exact iff_of_false (by decide) fun ⟨⟨_, hr⟩, _⟩ ↦ by
      have := mem_sdiff_iff_colLen.mp hr; omega
  · exact iff_of_false (by decide) fun h ↦ by have := h.2 _ (top_sdiff (not_le.mp hle)); omega
  · exact iff_of_false (by decide) fun h ↦ by have := h.2 _ (top_sdiff (not_le.mp hle)); omega
  · have hlt := not_le.mp hle; have := T.entry_lt (top_sdiff hlt)
    refine iff_of_true rfl ⟨⟨_, top_sdiff hlt⟩, fun r hr ↦ ?_⟩
    have := T.col_weak_of_le (mem_sdiff_iff_colLen.mp hr).1 (Finset.mem_sdiff.mp hr).1
    have := T.entry_lt hr; omega

theorem colType_eq_mixed_iff (T : TwelveTable inner outer) (k : ℕ) :
    T.colType k = .mixed ↔ (∃ r, (r, k) ∈ outer.cells \ inner.cells ∧ T r k = 0) ∧
      (∃ r, (r, k) ∈ outer.cells \ inner.cells ∧ T r k = 1) := by
  rw [colType_def]; split_ifs with hle h0 h1
  · exact iff_of_false (by decide) fun ⟨⟨_, hr, _⟩, _⟩ ↦ by
      have := mem_sdiff_iff_colLen.mp hr; omega
  · have hlt := not_le.mp hle
    exact iff_of_true rfl ⟨⟨_, top_sdiff hlt, h0⟩, ⟨_, bot_sdiff hlt, h1⟩⟩
  · exact iff_of_false (by decide) fun ⟨_, ⟨r, hr, _⟩⟩ ↦ by
      have := mem_sdiff_iff_colLen.mp hr
      have := T.col_weak_of_le (show r ≤ outer.colLen k - 1 by omega)
        (Finset.mem_sdiff.mp (bot_sdiff (not_le.mp hle))).1
      have := T.entry_lt (bot_sdiff (not_le.mp hle)); omega
  · exact iff_of_false (by decide) fun ⟨⟨_, hr, _⟩, _⟩ ↦ by
      have := T.col_weak_of_le (mem_sdiff_iff_colLen.mp hr).1 (Finset.mem_sdiff.mp hr).1
      have := T.entry_lt (top_sdiff (not_le.mp hle)); omega

private theorem colType_congr_col {T₁ T₂ : TwelveTable inner outer} {k : ℕ}
    (h : ∀ i, T₁ i k = T₂ i k) : T₁.colType k = T₂.colType k := by simp only [colType_def, h]

/-- The **separator** of column `k` in `T`: smallest skew row with entry `1`, or `0`. -/
def sep (T : TwelveTable inner outer) (k : ℕ) : ℕ :=
  if h : T.colType k = .mixed then Nat.find ((T.colType_eq_mixed_iff k).mp h).2 else 0

/-- Unfolds `TwelveTable.sep`. -/
theorem sep_def (T : TwelveTable inner outer) (k : ℕ) :
    T.sep k =
      if h : T.colType k = .mixed then Nat.find ((T.colType_eq_mixed_iff k).mp h).2 else 0 := (rfl)

private theorem sep_eq_zero_of_ne_mixed (T : TwelveTable inner outer) {k : ℕ}
    (hk : T.colType k ≠ .mixed) : T.sep k = 0 := by simp [sep_def, hk]

private theorem apply_sep (T : TwelveTable inner outer) {k : ℕ} (hk : T.colType k = .mixed) :
    T (T.sep k) k = 1 := by
  simp only [sep_def, hk, ↓reduceDIte]; exact (Nat.find_spec ((T.colType_eq_mixed_iff k).mp hk).2).2

/-- In a mixed column `k`, `(T.sep k, k)` is a skew cell. -/
theorem sep_mem_sdiff (T : TwelveTable inner outer) {k : ℕ} (hk : T.colType k = .mixed) :
    (T.sep k, k) ∈ outer.cells \ inner.cells := by
  simp only [sep_def, hk, ↓reduceDIte]; exact (Nat.find_spec ((T.colType_eq_mixed_iff k).mp hk).2).1

/-- In a mixed column `k`, every row `< T.sep k` has entry `0`. -/
theorem apply_eq_zero_of_lt_sep (T : TwelveTable inner outer) {k : ℕ}
    (hk : T.colType k = .mixed) {r : ℕ} (hr : r < T.sep k) : T r k = 0 := by
  by_cases hc : (r, k) ∈ outer.cells \ inner.cells
  · simp only [sep_def, hk, ↓reduceDIte] at hr
    have hne : T r k ≠ 1 := fun h1 ↦ Nat.find_min ((T.colType_eq_mixed_iff k).mp hk).2 hr ⟨hc, h1⟩
    rcases T.entry_eq_zero_or_one r k with h0 | h1 <;> [exact h0; exact absurd h1 hne]
  · exact T.zeros_of_notMem_sdiff hc

/-- In a mixed column `k`, `0 < T.sep k`. -/
theorem zero_lt_sep (T : TwelveTable inner outer) {k : ℕ} (hk : T.colType k = .mixed) :
    0 < T.sep k := by
  obtain ⟨r₀, hr₀, _⟩ := ((T.colType_eq_mixed_iff k).mp hk).1; by_contra hle
  have := T.col_weak_of_le (show T.sep k ≤ r₀ by omega) (Finset.mem_sdiff.mp hr₀).1
  have := T.apply_sep hk; omega

/-- In a mixed column `k`, `(T.sep k - 1, k)` is a skew cell. -/
theorem pred_sep_mem_sdiff (T : TwelveTable inner outer) {k : ℕ} (hk : T.colType k = .mixed) :
    (T.sep k - 1, k) ∈ outer.cells \ inner.cells := by
  obtain ⟨r₀, hr₀, _⟩ := ((T.colType_eq_mixed_iff k).mp hk).1
  have hr₀_lt : r₀ < T.sep k := by
    by_contra hle; have := T.col_weak_of_le (not_lt.mp hle) (Finset.mem_sdiff.mp hr₀).1
    have := T.apply_sep hk; omega
  exact col_interval_mem_sdiff hr₀ (T.sep_mem_sdiff hk) (by omega) (Nat.sub_le _ _)

/-- In a mixed column `k`, every skew cell at or below row `T.sep k` has entry `1`. -/
theorem apply_eq_one_of_sep_le (T : TwelveTable inner outer) {k : ℕ}
    (hk : T.colType k = .mixed) {r : ℕ} (hs : T.sep k ≤ r)
    (hr : (r, k) ∈ outer.cells \ inner.cells) : T r k = 1 := by
  have := T.col_weak_of_le hs (Finset.mem_sdiff.mp hr).1
  have := T.apply_sep hk; have := T.entry_lt hr; omega

/-- **Eq. (3), first branch**: in a mixed column `k`, a skew cell `(r, k)` has
entry `0` iff `r < T.sep k`. -/
theorem apply_eq_zero_iff_lt_sep (T : TwelveTable inner outer) {k : ℕ}
    (hk : T.colType k = .mixed) {r : ℕ} (hr : (r, k) ∈ outer.cells \ inner.cells) :
    T r k = 0 ↔ r < T.sep k :=
  ⟨fun _ ↦ by by_contra hge; have := T.apply_eq_one_of_sep_le hk (not_lt.mp hge) hr; omega,
    T.apply_eq_zero_of_lt_sep hk⟩

/-- **Eq. (3), second branch**: in a mixed column `k`, a skew cell `(r, k)` has
entry `1` iff `T.sep k ≤ r`. -/
theorem apply_eq_one_iff_sep_le (T : TwelveTable inner outer) {k : ℕ}
    (hk : T.colType k = .mixed) {r : ℕ} (hr : (r, k) ∈ outer.cells \ inner.cells) :
    T r k = 1 ↔ T.sep k ≤ r :=
  ⟨fun _ ↦ by by_contra hlt; have := T.apply_eq_zero_of_lt_sep hk (not_le.mp hlt); omega,
    fun hs ↦ T.apply_eq_one_of_sep_le hk hs hr⟩

private theorem sep_eq_of_mem_sdiff {T : TwelveTable inner outer} {k s : ℕ} (hs : 0 < s)
    (hpred : (s - 1, k) ∈ outer.cells \ inner.cells)
    (hmem : (s, k) ∈ outer.cells \ inner.cells) (h0 : T (s - 1) k = 0) (h1 : T s k = 1) :
    T.colType k = .mixed ∧ T.sep k = s := by
  have hmix := (T.colType_eq_mixed_iff k).mpr ⟨⟨_, hpred, h0⟩, ⟨_, hmem, h1⟩⟩
  have := (T.apply_eq_one_iff_sep_le hmix hmem).mp h1
  have := (T.apply_eq_zero_iff_lt_sep hmix hpred).mp h0; exact ⟨hmix, by omega⟩

private theorem sep_congr_col {T₁ T₂ : TwelveTable inner outer} {k : ℕ}
    (h : ∀ i, T₁ i k = T₂ i k) : T₁.sep k = T₂.sep k := by
  have hcol := colType_congr_col h
  by_cases hm : T₁.colType k = .mixed
  · have h0 : T₂ (T₁.sep k - 1) k = 0 := by
      rw [← h]; exact T₁.apply_eq_zero_of_lt_sep hm (Nat.sub_lt (T₁.zero_lt_sep hm) Nat.one_pos)
    have h1 : T₂ (T₁.sep k) k = 1 := by rw [← h]; exact T₁.apply_sep hm
    exact (sep_eq_of_mem_sdiff (T₁.zero_lt_sep hm) (T₁.pred_sep_mem_sdiff hm)
      (T₁.sep_mem_sdiff hm) h0 h1).2.symm
  · rw [T₁.sep_eq_zero_of_ne_mixed hm, T₂.sep_eq_zero_of_ne_mixed (hcol ▸ hm)]

/-- The **separator list** `seplist T` of a 12-table `T`. -/
def seplist (T : TwelveTable inner outer) : List ℕ :=
  ((List.range (outer.rowLen 0)).filter fun k ↦ decide (T.colType k = .mixed)).map T.sep

/-- Unfolds `TwelveTable.seplist`. -/
theorem seplist_def (T : TwelveTable inner outer) :
    T.seplist =
      ((List.range (outer.rowLen 0)).filter fun k ↦ decide (T.colType k = .mixed)).map T.sep :=
  (rfl)

/-- The length of `T.seplist` is the number of mixed columns of `T`. -/
theorem length_seplist (T : TwelveTable inner outer) :
    T.seplist.length =
      ((Finset.range (outer.rowLen 0)).filter fun k ↦ T.colType k = .mixed).card := by
  rw [seplist_def, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext k; simp [Finset.mem_filter, Finset.mem_range, List.mem_range, decide_eq_true_eq]

/-- For every 12-rpp `T`, the separator list of `T.toTwelveTable` is weakly decreasing. -/
theorem seplist_toTwelveTable (T : BoundedSkewRPP 2 inner outer) :
    T.toTwelveTable.seplist.Pairwise (· ≥ ·) := by
  rw [seplist_def, List.pairwise_map]
  let L := (List.range (outer.rowLen 0)).filter fun k ↦ decide (T.toTwelveTable.colType k = .mixed)
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  change T.toTwelveTable.sep L[i] ≥ T.toTwelveTable.sep L[j]
  have hlt : L[i] < L[j] :=
    List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _) i j hi hj hij
  have h₁ : T.toTwelveTable.colType L[i] = .mixed := by
    have hm : L[i] ∈ L := List.getElem_mem hi
    simpa [L, decide_eq_true_eq] using (List.mem_filter.mp hm).2
  have h₂ : T.toTwelveTable.colType L[j] = .mixed := by
    have hm : L[j] ∈ L := List.getElem_mem hj
    simpa [L, decide_eq_true_eq] using (List.mem_filter.mp hm).2
  have hp₂ := T.toTwelveTable.pred_sep_mem_sdiff h₂; by_contra hnot
  have hle : T.toTwelveTable.sep L[i] ≤ T.toTwelveTable.sep L[j] - 1 := by
    have := T.toTwelveTable.zero_lt_sep h₂; omega
  have hweak := T.1.row_weak hlt (outer.up_left_mem hle le_rfl (Finset.mem_sdiff.mp hp₂).1)
  have hv₁ := T.toTwelveTable.apply_sep h₁
  have hv₂ := T.toTwelveTable.apply_eq_zero_of_lt_sep h₂
    (Nat.lt_of_le_pred (T.toTwelveTable.zero_lt_sep h₂) hle)
  simp only [BoundedSkewRPP.toTwelveTable_apply] at hv₁ hv₂; omega

/-! ### The column-flip involution `flip` -/

private def flipEntry (T : TwelveTable inner outer) (i j : ℕ) : ℕ :=
  if (i, j) ∈ outer.cells \ inner.cells then
    match T.colType j with | .zeroPure => 1 | .onePure => 0 | _ => T i j
  else 0

/-- The **column-flip involution** on 12-tables: swaps `0`-pure and `1`-pure columns. -/
def flip (T : TwelveTable inner outer) : TwelveTable inner outer where
  entry := flipEntry T
  le := T.le
  col_weak' {i₁ i₂ j} hi h₁ h₂ := by
    have hm₁ : (i₁, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hm₂ : (i₂, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
    simp only [flipEntry, hm₁, hm₂, ↓reduceIte]
    cases T.colType j <;> first | exact le_rfl | exact T.col_weak hi h₂
  zeros_inner' {i j} h := by
    have hm : (i, j) ∉ outer.cells \ inner.cells := fun hs ↦ (Finset.mem_sdiff.mp hs).2 h
    simp [flipEntry, hm]
  zeros' {i j} h := by
    have hm : (i, j) ∉ outer.cells \ inner.cells := fun hs ↦ h (Finset.mem_sdiff.mp hs).1
    simp [flipEntry, hm]
  entry_lt' {i j} h := by
    simp only [flipEntry, h, ↓reduceIte]
    cases T.colType j <;> first | exact zero_lt_two | exact one_lt_two | exact T.entry_lt h

theorem flip_def (T : TwelveTable inner outer) (i j : ℕ) :
    T.flip i j = if (i, j) ∈ outer.cells \ inner.cells then
      match T.colType j with | .zeroPure => 1 | .onePure => 0 | _ => T i j else 0 := (rfl)

theorem flip_apply_zeroPure (T : TwelveTable inner outer) {i j : ℕ}
    (hc : (i, j) ∈ outer.cells \ inner.cells) (hj : T.colType j = .zeroPure) :
    T.flip i j = 1 := by simp [flip_def, hc, hj]

theorem flip_apply_onePure (T : TwelveTable inner outer) {i j : ℕ}
    (hc : (i, j) ∈ outer.cells \ inner.cells) (hj : T.colType j = .onePure) :
    T.flip i j = 0 := by simp [flip_def, hc, hj]

theorem flip_apply_mixed (T : TwelveTable inner outer) {i j : ℕ}
    (hj : T.colType j = .mixed) : T.flip i j = T i j := by
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · simp [flip_def, hc, hj]
  · rw [T.flip.zeros_of_notMem_sdiff hc, T.zeros_of_notMem_sdiff hc]

/-- `flip` swaps `zeroPure` and `onePure` and fixes `mixed` and `empty`. -/
theorem colType_flip (T : TwelveTable inner outer) (k : ℕ) :
    T.flip.colType k = match T.colType k with
      | .empty => .empty | .zeroPure => .onePure | .onePure => .zeroPure | .mixed => .mixed := by
  cases hc : T.colType k with
  | empty => rw [colType_eq_empty_iff] at hc ⊢; exact hc
  | zeroPure =>
    obtain ⟨⟨r₀, hr₀⟩, _⟩ := (T.colType_eq_zeroPure_iff k).mp hc
    exact (colType_eq_onePure_iff _ _).mpr ⟨⟨r₀, hr₀⟩, fun r hr ↦ T.flip_apply_zeroPure hr hc⟩
  | onePure =>
    obtain ⟨⟨r₀, hr₀⟩, _⟩ := (T.colType_eq_onePure_iff k).mp hc
    exact (colType_eq_zeroPure_iff _ _).mpr ⟨⟨r₀, hr₀⟩, fun r hr ↦ T.flip_apply_onePure hr hc⟩
  | mixed => exact (colType_congr_col fun i ↦ T.flip_apply_mixed hc).trans hc

@[simp]
theorem flip_flip (T : TwelveTable inner outer) : T.flip.flip = T := by
  refine eq_of_mem_sdiff fun i j hc ↦ ?_
  cases hj : T.colType j with
  | empty => exact absurd hc ((T.colType_eq_empty_iff j).mp hj i)
  | zeroPure =>
    rw [T.flip.flip_apply_onePure hc (by rw [colType_flip, hj]),
      ((T.colType_eq_zeroPure_iff j).mp hj).2 i hc]
  | onePure =>
    rw [T.flip.flip_apply_zeroPure hc (by rw [colType_flip, hj]),
      ((T.colType_eq_onePure_iff j).mp hj).2 i hc]
  | mixed => rw [T.flip.flip_apply_mixed (by rw [colType_flip, hj]), T.flip_apply_mixed hj]

/-- `flip` is involutive. -/
theorem flip_involutive (inner outer : YoungDiagram) :
    Function.Involutive (flip (inner := inner) (outer := outer)) := flip_flip

/-- `flip` preserves the separator of every column. -/
theorem sep_flip (T : TwelveTable inner outer) (k : ℕ) : T.flip.sep k = T.sep k := by
  by_cases hm : T.colType k = .mixed
  · exact sep_congr_col fun i ↦ T.flip_apply_mixed hm
  · have hm' : T.flip.colType k ≠ .mixed := by
      rw [colType_flip]; cases hc : T.colType k <;> simp_all
    rw [T.flip.sep_eq_zero_of_ne_mixed hm', T.sep_eq_zero_of_ne_mixed hm]

@[simp]
theorem seplist_flip (T : TwelveTable inner outer) : T.flip.seplist = T.seplist := by
  simp only [seplist_def]
  have hfilt : ((List.range (outer.rowLen 0)).filter fun k ↦ decide (T.flip.colType k = .mixed)) =
      (List.range (outer.rowLen 0)).filter fun k ↦ decide (T.colType k = .mixed) :=
    List.filter_congr fun k _ ↦ by rw [colType_flip]; cases T.colType k <;> rfl
  rw [hfilt]; exact List.map_congr_left fun k _ ↦ T.sep_flip k

private theorem card_filter_seplist_aux (L : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (L.map f).count x = (L.filter fun k ↦ decide (f k = x)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, beq_iff_eq, decide_eq_true_eq, ih]
    split_ifs <;> simp

private theorem ceq_add_count_seplist (T : TwelveTable inner outer) (i : ℕ) :
    T.ceq i + T.seplist.count (i + 1) = ((Finset.range (outer.rowLen 0)).filter fun j ↦
      (i, j) ∈ outer.cells \ inner.cells ∧ (i + 1, j) ∈ outer.cells \ inner.cells).card := by
  let good := (Finset.range (outer.rowLen 0)).filter fun j ↦
    (i, j) ∈ outer.cells \ inner.cells ∧ (i + 1, j) ∈ outer.cells \ inner.cells
  have hpart := Finset.card_filter_add_card_filter_not (fun j ↦ T i j = T (i + 1) j) (s := good)
  have h1 : (good.filter fun j ↦ T i j = T (i + 1) j).card = T.ceq i := by
    rw [ceq_apply_eq_card_filter_col]; refine congrArg Finset.card ?_; ext j
    simp [good, mem_redundantCells, and_assoc]
  have h2 : (good.filter fun j ↦ ¬ T i j = T (i + 1) j).card = T.seplist.count (i + 1) := by
    have hcount : T.seplist.count (i + 1) = ((Finset.range (outer.rowLen 0)).filter fun j ↦
        T.colType j = .mixed ∧ T.sep j = i + 1).card := by
      rw [seplist_def, card_filter_seplist_aux, List.filter_filter,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine congrArg Finset.card ?_; ext j
      simp [Finset.mem_filter, Finset.mem_range, List.mem_range,
        decide_eq_true_eq, Bool.and_eq_true, and_comm]
    rw [hcount]; refine congrArg Finset.card ?_; ext j
    simp only [good, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨⟨hj, hi0, hi1⟩, hne⟩ ↦ ?_, fun ⟨hj, hmix, hsep⟩ ↦ ?_⟩
    · have := T.col_weak (Nat.lt_add_one i) (Finset.mem_sdiff.mp hi1).1
      have := T.entry_lt hi0; have := T.entry_lt hi1
      have hmix := (T.colType_eq_mixed_iff j).mpr ⟨⟨_, hi0, by omega⟩, ⟨_, hi1, by omega⟩⟩
      have := (T.apply_eq_zero_iff_lt_sep hmix hi0).mp (by omega)
      have := (T.apply_eq_one_iff_sep_le hmix hi1).mp (by omega); exact ⟨hj, hmix, by omega⟩
    · have hi1 : (i + 1, j) ∈ outer.cells \ inner.cells := hsep ▸ T.sep_mem_sdiff hmix
      have hi0 : (i, j) ∈ outer.cells \ inner.cells := by
        simpa [hsep] using T.pred_sep_mem_sdiff hmix
      have := T.apply_eq_zero_of_lt_sep hmix (show i < T.sep j by omega)
      have := T.apply_eq_one_of_sep_le hmix (show T.sep j ≤ i + 1 by omega) hi1
      exact ⟨⟨hj, hi0, hi1⟩, by omega⟩
  rw [h1, h2] at hpart; exact hpart

private theorem ceq_eq_of_seplist_eq {T₁ T₂ : TwelveTable inner outer}
    (h : T₁.seplist = T₂.seplist) : T₁.ceq = T₂.ceq := by
  ext i; have h₁ := T₁.ceq_add_count_seplist i; have h₂ := T₂.ceq_add_count_seplist i
  rw [h] at h₁; omega

/-- `flip` preserves the `ceq` statistic. -/
theorem ceq_flip (T : TwelveTable inner outer) : T.flip.ceq = T.ceq :=
  ceq_eq_of_seplist_eq T.seplist_flip

private theorem mem_colLetterPairs_zero_iff (T : TwelveTable inner outer) (j : ℕ) :
    (j, 0) ∈ T.colLetterPairs ↔ T.colType j = .zeroPure ∨ T.colType j = .mixed := by
  rw [mem_colLetterPairs]; refine ⟨fun ⟨i, hi, hi0⟩ ↦ ?_, ?_⟩
  · dsimp only at hi hi0; cases hc : T.colType j with
    | empty => exact absurd hi ((T.colType_eq_empty_iff j).mp hc i)
    | zeroPure => exact Or.inl rfl
    | onePure => have := ((T.colType_eq_onePure_iff j).mp hc).2 i hi; omega
    | mixed => exact Or.inr rfl
  · rintro (hc | hc)
    · obtain ⟨⟨r, hr⟩, hall⟩ := (T.colType_eq_zeroPure_iff j).mp hc; exact ⟨r, hr, hall r hr⟩
    · exact ((T.colType_eq_mixed_iff j).mp hc).1

private theorem mem_colLetterPairs_one_iff (T : TwelveTable inner outer) (j : ℕ) :
    (j, 1) ∈ T.colLetterPairs ↔ T.colType j = .onePure ∨ T.colType j = .mixed := by
  rw [mem_colLetterPairs]; refine ⟨fun ⟨i, hi, hi1⟩ ↦ ?_, ?_⟩
  · dsimp only at hi hi1; cases hc : T.colType j with
    | empty => exact absurd hi ((T.colType_eq_empty_iff j).mp hc i)
    | zeroPure => have := ((T.colType_eq_zeroPure_iff j).mp hc).2 i hi; omega
    | onePure => exact Or.inl rfl
    | mixed => exact Or.inr rfl
  · rintro (hc | hc)
    · obtain ⟨⟨r, hr⟩, hall⟩ := (T.colType_eq_onePure_iff j).mp hc; exact ⟨r, hr, hall r hr⟩
    · exact ((T.colType_eq_mixed_iff j).mp hc).2

/-- `flip` sends `ircont 0` to `ircont 1`. -/
theorem ircont_flip_zero (T : TwelveTable inner outer) : T.flip.ircont 0 = T.ircont 1 := by
  rw [ircont_apply_eq_card_filter_col, ircont_apply_eq_card_filter_col]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [mem_colLetterPairs_zero_iff, mem_colLetterPairs_one_iff, colType_flip]
  cases T.colType j <;> simp

/-- `flip` sends `ircont 1` to `ircont 0`. -/
theorem ircont_flip_one (T : TwelveTable inner outer) : T.flip.ircont 1 = T.ircont 0 := by
  rw [ircont_apply_eq_card_filter_col, ircont_apply_eq_card_filter_col]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [mem_colLetterPairs_one_iff, mem_colLetterPairs_zero_iff, colType_flip]
  cases T.colType j <;> simp

/-- **Remark 5.2**: `flip` swaps the first two entries of `ircont`. -/
theorem ircont_flip (T : TwelveTable inner outer) :
    T.flip.ircont = T.ircont.equivMapDomain (Equiv.swap 0 1) := by
  ext k; rw [Finsupp.equivMapDomain_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [Equiv.swap_apply_left] using T.ircont_flip_zero
  · rcases eq_or_ne k 1 with rfl | hk1
    · simpa [Equiv.swap_apply_right] using T.ircont_flip_one
    · have hk2 : 2 ≤ k := by omega
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
        T.flip.ircont_eq_zero_of_two_le hk2, T.ircont_eq_zero_of_two_le hk2]

/-! ### Descents and benign 12-tables -/

/-- A column `k` is a **descent** of `T` if some row `r` has `1` at `(r, k)` and `0` at
`(r, k + 1)` with both cells in `outer.cells \ inner.cells`. -/
def IsDescent (T : TwelveTable inner outer) (k : ℕ) : Prop :=
  ∃ r, (r, k) ∈ outer.cells \ inner.cells ∧ (r, k + 1) ∈ outer.cells \ inner.cells ∧
    T r k = 1 ∧ T r (k + 1) = 0

theorem isDescent_def (T : TwelveTable inner outer) (k : ℕ) :
    T.IsDescent k ↔ ∃ r, (r, k) ∈ outer.cells \ inner.cells ∧
      (r, k + 1) ∈ outer.cells \ inner.cells ∧ T r k = 1 ∧ T r (k + 1) = 0 := Iff.rfl

/-- Decidability of the descent predicate `TwelveTable.IsDescent`. -/
instance instDecidableIsDescent (T : TwelveTable inner outer) (k : ℕ) :
    Decidable (T.IsDescent k) :=
  decidable_of_iff
    (∃ r ∈ Finset.range (outer.colLen 0), (r, k) ∈ outer.cells \ inner.cells ∧
      (r, k + 1) ∈ outer.cells \ inner.cells ∧ T r k = 1 ∧ T r (k + 1) = 0)
    (by
      rw [isDescent_def]
      exact ⟨fun ⟨r, _, hr₁, hr₂, h₁, h₂⟩ ↦ ⟨r, hr₁, hr₂, h₁, h₂⟩, fun ⟨r, hr₁, hr₂, h₁, h₂⟩ ↦
        ⟨r, Finset.mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem (Finset.mem_sdiff.mp hr₁).1),
          hr₁, hr₂, h₁, h₂⟩⟩)

/-- A 12-table lies in the image of `BoundedSkewRPP.toTwelveTable` iff it has no descents. -/
theorem exists_toTwelveTable_iff_not_isDescent (T : TwelveTable inner outer) :
    (∃ S : BoundedSkewRPP 2 inner outer, S.toTwelveTable = T) ↔ ∀ k, ¬ T.IsDescent k := by
  constructor
  · rintro ⟨S, rfl⟩ k ⟨r, _, hr₂, h₁, h₂⟩
    have := S.1.row_weak (Nat.lt_add_one k) (Finset.mem_sdiff.mp hr₂).1
    simp only [BoundedSkewRPP.toTwelveTable_apply] at h₁ h₂; omega
  · intro hnd
    have hadj : ∀ i j, (i, j) ∉ inner → (i, j + 1) ∈ outer → T i j ≤ T i (j + 1) := by
      intro i j h₁ h₂
      have hc₁ := Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (Nat.le_succ j) h₂, h₁⟩
      have hc₂ := Finset.mem_sdiff.mpr ⟨h₂, fun h ↦ h₁ (inner.up_left_mem le_rfl (Nat.le_succ j) h)⟩
      rcases T.entry_eq_zero_or_one i j with h0 | h1
      · simp [h0]
      · rcases T.entry_eq_zero_or_one i (j + 1) with h0' | h1'
        · exact absurd ⟨i, hc₁, hc₂, h1, h0'⟩ (hnd j)
        · omega
    have hrow : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
        T i j₁ ≤ T i j₂ := by
      intro i j₁ j₂ hj h₁ h₂
      induction j₂, hj using Nat.le_induction with
      | base => exact hadj i j₁ h₁ h₂
      | succ j _ ih =>
        exact (ih (outer.up_left_mem le_rfl (Nat.le_succ j) h₂)).trans
          (hadj i j (fun hin ↦ h₁ (inner.up_left_mem le_rfl (by omega) hin)) h₂)
    exact ⟨⟨⟨T, T.le, hrow, T.col_weak', T.zeros_inner', T.zeros'⟩, fun _ _ hc ↦ T.entry_lt hc⟩,
      ext fun _ _ ↦ rfl⟩

/-- A 12-table `T` is **benign** if its separator list `T.seplist` is weakly decreasing. -/
def IsBenign (T : TwelveTable inner outer) : Prop := T.seplist.Pairwise (· ≥ ·)
theorem isBenign_def (T : TwelveTable inner outer) :
    T.IsBenign ↔ T.seplist.Pairwise (· ≥ ·) := Iff.rfl

/-- Every 12-rpp defines a benign 12-table. -/
theorem isBenign_toTwelveTable (T : BoundedSkewRPP 2 inner outer) : T.toTwelveTable.IsBenign :=
  seplist_toTwelveTable T

/-- `flip` preserves benignity of 12-tables. -/
theorem isBenign_flip (T : TwelveTable inner outer) (h : T.IsBenign) : T.flip.IsBenign := by
  simpa only [IsBenign, seplist_flip] using h

private theorem range_split_pair {N k : ℕ} (hk1 : k + 1 < N) :
    List.range N = List.range k ++ [k, k + 1] ++ List.range' (k + 2) (N - (k + 2)) := by
  have h1 : N = (k + 2) + (N - (k + 2)) := by omega
  conv_lhs => rw [h1, List.range_eq_range', ← List.range'_append (s := 0)]
  rw [← List.range_eq_range', show k + 2 = (k + 1) + 1 by omega, List.range_succ, List.range_succ]
  simp [List.append_assoc]

private theorem seplist_split_of_lt {T : TwelveTable inner outer} {k : ℕ}
    (hk1 : k + 1 < outer.rowLen 0) (hm₁ : T.colType k = .mixed)
    (hm₂ : T.colType (k + 1) = .mixed) :
    ∃ a b, T.seplist = a ++ [T.sep k, T.sep (k + 1)] ++ b := by
  rw [seplist_def, range_split_pair hk1, List.filter_append, List.filter_append,
    List.map_append, List.map_append]
  have hmid : ([k, k + 1].filter fun j ↦ decide (T.colType j = .mixed)).map T.sep =
      [T.sep k, T.sep (k + 1)] := by simp [hm₁, hm₂]
  exact ⟨_, _, by rw [hmid]⟩

/-- **Eq. (4)**: if `T` is benign and `k` is a descent of `T`,
columns `k` and `k + 1` cannot both be mixed. -/
theorem not_both_mixed_of_isDescent (T : TwelveTable inner outer) {k : ℕ}
    (hb : T.IsBenign) (hd : T.IsDescent k) :
    ¬ (T.colType k = .mixed ∧ T.colType (k + 1) = .mixed) := by
  rintro ⟨hm₁, hm₂⟩; obtain ⟨r, hr₁, hr₂, hv₁, hv₂⟩ := hd
  have := (T.apply_eq_one_iff_sep_le hm₁ hr₁).mp hv₁
  have := (T.apply_eq_zero_iff_lt_sep hm₂ hr₂).mp hv₂
  have hk1 : k + 1 < outer.rowLen 0 :=
    (mem_sdiff_iff_rowLen.mp hr₂).2.trans_le (outer.rowLen_anti 0 r (Nat.zero_le _))
  obtain ⟨a, b, hsplit⟩ := seplist_split_of_lt hk1 hm₁ hm₂
  rw [isBenign_def, hsplit, List.pairwise_append, List.pairwise_append] at hb
  have := (List.pairwise_cons.mp hb.1.2.1).1 (T.sep (k + 1)) (by simp); omega

/-- Exact three-way classification `(M1)`, `(2M)`, `(21)` of a descent `k` in a benign
12-table. -/
theorem descentCase (T : TwelveTable inner outer) {k : ℕ} (hb : T.IsBenign)
    (hd : T.IsDescent k) :
    (T.colType k = .mixed ∧ T.colType (k + 1) = .zeroPure) ∨
      (T.colType k = .onePure ∧ T.colType (k + 1) = .mixed) ∨
      (T.colType k = .onePure ∧ T.colType (k + 1) = .zeroPure) := by
  have hnot := T.not_both_mixed_of_isDescent hb hd; obtain ⟨r, hr₁, hr₂, hv₁, hv₂⟩ := hd
  have hk : T.colType k = .mixed ∨ T.colType k = .onePure := by
    cases hc : T.colType k with
    | empty => exact absurd hr₁ ((T.colType_eq_empty_iff k).mp hc r)
    | zeroPure => have := ((T.colType_eq_zeroPure_iff k).mp hc).2 r hr₁; omega
    | onePure => exact Or.inr rfl
    | mixed => exact Or.inl rfl
  have hk1 : T.colType (k + 1) = .zeroPure ∨ T.colType (k + 1) = .mixed := by
    cases hc : T.colType (k + 1) with
    | empty => exact absurd hr₂ ((T.colType_eq_empty_iff (k + 1)).mp hc r)
    | zeroPure => exact Or.inl rfl
    | onePure => have := ((T.colType_eq_onePure_iff (k + 1)).mp hc).2 r hr₂; omega
    | mixed => exact Or.inr rfl
  rcases hk with hkm | hko <;> rcases hk1 with hk1z | hk1m
  · exact Or.inl ⟨hkm, hk1z⟩
  · exact absurd ⟨hkm, hk1m⟩ hnot
  · exact Or.inr (Or.inr ⟨hko, hk1z⟩)
  · exact Or.inr (Or.inl ⟨hko, hk1m⟩)

/-! ### Signature and `ell` -/

/-- The **signature** of column `h` of a 12-table: `0` if `1`-pure/empty, `1` if mixed,
`2` if `0`-pure. -/
def sig (T : TwelveTable inner outer) (h : ℕ) : ℕ :=
  match T.colType h with | .empty => 0 | .onePure => 0 | .mixed => 1 | .zeroPure => 2

theorem sig_def (T : TwelveTable inner outer) (h : ℕ) :
    T.sig h = match T.colType h with
      | .empty => 0 | .onePure => 0 | .mixed => 1 | .zeroPure => 2 := (rfl)

@[simp] theorem sig_empty (T : TwelveTable inner outer) {h : ℕ} (hh : T.colType h = .empty) :
    T.sig h = 0 := by simp [sig_def, hh]
@[simp] theorem sig_onePure (T : TwelveTable inner outer) {h : ℕ} (hh : T.colType h = .onePure) :
    T.sig h = 0 := by simp [sig_def, hh]
@[simp] theorem sig_mixed (T : TwelveTable inner outer) {h : ℕ} (hh : T.colType h = .mixed) :
    T.sig h = 1 := by simp [sig_def, hh]
@[simp] theorem sig_zeroPure (T : TwelveTable inner outer) {h : ℕ} (hh : T.colType h = .zeroPure) :
    T.sig h = 2 := by simp [sig_def, hh]

/-- The **signature weight** `ell` of a 12-table `T` (0-indexed `(h + 1) * T.sig h`). -/
def ell (T : TwelveTable inner outer) : ℕ :=
  ∑ h ∈ Finset.range (outer.rowLen 0), (h + 1) * T.sig h

theorem ell_def (T : TwelveTable inner outer) :
    T.ell = ∑ h ∈ Finset.range (outer.rowLen 0), (h + 1) * T.sig h := (rfl)

end TwelveTable

/-- Benign 12-tables of skew shape `outer / inner`. -/
abbrev BenignTable (inner outer : YoungDiagram) : Type :=
  {T : TwelveTable inner outer // T.IsBenign}

namespace BoundedSkewRPP

variable {inner outer : YoungDiagram}

/-- Canonical embedding of a 12-rpp into benign 12-tables. -/
def toBenignTable (T : BoundedSkewRPP 2 inner outer) : BenignTable inner outer :=
  ⟨T.toTwelveTable, TwelveTable.isBenign_toTwelveTable T⟩

/-- The underlying 12-table of `T.toBenignTable` is `T.toTwelveTable`. -/
@[simp, grind =] theorem coe_toBenignTable (T : BoundedSkewRPP 2 inner outer) :
    T.toBenignTable.1 = T.toTwelveTable := (rfl)

end BoundedSkewRPP

namespace BenignTable

variable {inner outer : YoungDiagram}

@[ext] theorem ext {P Q : BenignTable inner outer} (h : ∀ i j, P.1 i j = Q.1 i j) : P = Q :=
  Subtype.ext (TwelveTable.ext h)
/-- The set of benign 12-tables of a fixed skew shape is finite. -/
instance instFinite (inner outer : YoungDiagram) : Finite (BenignTable inner outer) :=
  Subtype.finite
/-- Classical `Fintype` instance on `BenignTable inner outer`. -/
noncomputable instance instFintype (inner outer : YoungDiagram) :
    Fintype (BenignTable inner outer) := .ofFinite _

/-- The column-flip involution restricted to benign 12-tables. -/
def flipBenign (P : BenignTable inner outer) : BenignTable inner outer :=
  ⟨P.1.flip, TwelveTable.isBenign_flip P.1 P.2⟩

@[simp] theorem coe_flipBenign (P : BenignTable inner outer) : (flipBenign P).1 = P.1.flip := (rfl)
@[simp] theorem flipBenign_flipBenign (P : BenignTable inner outer) :
    flipBenign (flipBenign P) = P := Subtype.ext P.1.flip_flip

/-! ### Descent resolution `res` and its invariance properties -/

private def resColEntry (c₁ c₂ : ColType) (s₁ s₂ orig : ℕ) (isFirst : Bool) (i : ℕ) : ℕ :=
  if isFirst then
    match c₁, c₂ with
    | .mixed, .zeroPure => 0 | .onePure, .mixed => if i < s₂ then 0 else 1
    | .onePure, .zeroPure => 0 | _, _ => orig
  else
    match c₁, c₂ with
    | .mixed, .zeroPure => if i < s₁ then 0 else 1
    | .onePure, .mixed => 1 | .onePure, .zeroPure => 1 | _, _ => orig

private theorem resColEntry_mono {c₁ c₂ : ColType} {s₁ s₂ o₁ o₂ : ℕ} {b : Bool} {i₁ i₂ : ℕ}
    (hi : i₁ < i₂) (ho : o₁ ≤ o₂) :
    resColEntry c₁ c₂ s₁ s₂ o₁ b i₁ ≤ resColEntry c₁ c₂ s₁ s₂ o₂ b i₂ := by
  cases b <;> cases c₁ <;> cases c₂ <;> dsimp only [resColEntry]
  all_goals first | exact ho | exact le_rfl | (split_ifs <;> omega)

private theorem resColEntry_lt_two {c₁ c₂ : ColType} {s₁ s₂ orig : ℕ} {b : Bool} {i : ℕ}
    (ho : orig < 2) : resColEntry c₁ c₂ s₁ s₂ orig b i < 2 := by
  cases b <;> cases c₁ <;> cases c₂ <;> dsimp only [resColEntry]
  all_goals first | exact ho | exact zero_lt_two | exact one_lt_two | (split_ifs <;> omega)

private def resEntry (T : TwelveTable inner outer) (k i j : ℕ) : ℕ :=
  if (i, j) ∈ outer.cells \ inner.cells then
    if j = k then
      resColEntry (T.colType k) (T.colType (k + 1)) (T.sep k) (T.sep (k + 1)) (T i j) true i
    else if j = k + 1 then
      resColEntry (T.colType k) (T.colType (k + 1)) (T.sep k) (T.sep (k + 1)) (T i j) false i
    else T i j
  else 0

private def resTable (T : TwelveTable inner outer) (k : ℕ) : TwelveTable inner outer where
  entry := resEntry T k
  le := T.le
  col_weak' {i₁ i₂ j} hi h₁ h₂ := by
    have hm₁ : (i₁, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hm₂ : (i₂, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
    simp only [resEntry, hm₁, hm₂, ↓reduceIte]
    split_ifs
    · exact resColEntry_mono hi (T.col_weak hi h₂)
    · exact resColEntry_mono hi (T.col_weak hi h₂)
    · exact T.col_weak hi h₂
  zeros_inner' {i j} h := by
    have hm : (i, j) ∉ outer.cells \ inner.cells := fun hs ↦ (Finset.mem_sdiff.mp hs).2 h
    simp [resEntry, hm]
  zeros' {i j} h := by
    have hm : (i, j) ∉ outer.cells \ inner.cells := fun hs ↦ h (Finset.mem_sdiff.mp hs).1
    simp [resEntry, hm]
  entry_lt' {i j} h := by
    simp only [resEntry, h, ↓reduceIte]; split_ifs
    · exact resColEntry_lt_two (T.entry_lt h)
    · exact resColEntry_lt_two (T.entry_lt h)
    · exact T.entry_lt h

private theorem resTable_apply (T : TwelveTable inner outer) (k i j : ℕ) :
    resTable T k i j = resEntry T k i j := (rfl)

private theorem m1_succ_mem_sdiff {T : TwelveTable inner outer} {k : ℕ}
    (hd : T.IsDescent k) (hm : T.colType k = .mixed) :
    (T.sep k - 1, k + 1) ∈ outer.cells \ inner.cells ∧
      (T.sep k, k + 1) ∈ outer.cells \ inner.cells := by
  have ⟨r, hr₁, hr₂, hv₁, _⟩ := hd
  have hsr : T.sep k ≤ r := (T.apply_eq_one_iff_sep_le hm hr₁).mp hv₁
  have := T.zero_lt_sep hm; have hp := T.pred_sep_mem_sdiff hm; have hs := T.sep_mem_sdiff hm
  exact ⟨Finset.mem_sdiff.mpr ⟨outer.up_left_mem (by omega) le_rfl (Finset.mem_sdiff.mp hr₂).1,
      fun hin ↦ (Finset.mem_sdiff.mp hp).2 (inner.up_left_mem le_rfl (Nat.le_succ k) hin)⟩,
    Finset.mem_sdiff.mpr ⟨outer.up_left_mem hsr le_rfl (Finset.mem_sdiff.mp hr₂).1,
      fun hin ↦ (Finset.mem_sdiff.mp hs).2 (inner.up_left_mem le_rfl (Nat.le_succ k) hin)⟩⟩

private theorem m2_self_mem_sdiff {T : TwelveTable inner outer} {k : ℕ}
    (hd : T.IsDescent k) (hm : T.colType (k + 1) = .mixed) :
    (T.sep (k + 1) - 1, k) ∈ outer.cells \ inner.cells ∧
      (T.sep (k + 1), k) ∈ outer.cells \ inner.cells := by
  have ⟨r, hr₁, hr₂, _, hv₂⟩ := hd
  have hrs : r < T.sep (k + 1) := (T.apply_eq_zero_iff_lt_sep hm hr₂).mp hv₂
  have := T.zero_lt_sep hm; have hp := T.pred_sep_mem_sdiff hm; have hs := T.sep_mem_sdiff hm
  exact ⟨Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (Nat.le_succ k) (Finset.mem_sdiff.mp hp).1,
      fun hin ↦ (Finset.mem_sdiff.mp hr₁).2 (inner.up_left_mem (by omega) le_rfl hin)⟩,
    Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl (Nat.le_succ k) (Finset.mem_sdiff.mp hs).1,
      fun hin ↦ (Finset.mem_sdiff.mp hr₁).2 (inner.up_left_mem (by omega) le_rfl hin)⟩⟩

private theorem resTable_succ_of_M1 {T : TwelveTable inner outer} {k : ℕ}
    (hd : T.IsDescent k) (h1 : T.colType k = .mixed) (h2 : T.colType (k + 1) = .zeroPure) :
    (resTable T k).colType (k + 1) = .mixed ∧ (resTable T k).sep (k + 1) = T.sep k := by
  obtain ⟨hp, hm⟩ := m1_succ_mem_sdiff hd h1; have hlt := T.zero_lt_sep h1
  have h0 : resTable T k (T.sep k - 1) (k + 1) = 0 := by
    simp [resTable_apply, resEntry, resColEntry, hp, h1, h2, show T.sep k - 1 < T.sep k by omega]
  have h1' : resTable T k (T.sep k) (k + 1) = 1 := by
    simp [resTable_apply, resEntry, resColEntry, hm, h1, h2]
  exact TwelveTable.sep_eq_of_mem_sdiff hlt hp hm h0 h1'

private theorem resTable_self_of_2M {T : TwelveTable inner outer} {k : ℕ}
    (hd : T.IsDescent k) (h1 : T.colType k = .onePure) (h2 : T.colType (k + 1) = .mixed) :
    (resTable T k).colType k = .mixed ∧ (resTable T k).sep k = T.sep (k + 1) := by
  obtain ⟨hp, hm⟩ := m2_self_mem_sdiff hd h2; have hlt := T.zero_lt_sep h2
  have h0 : resTable T k (T.sep (k + 1) - 1) k = 0 := by
    simp [resTable_apply, resEntry, resColEntry, hp, h1, h2,
      show T.sep (k + 1) - 1 < T.sep (k + 1) by omega]
  have h1' : resTable T k (T.sep (k + 1)) k = 1 := by
    simp [resTable_apply, resEntry, resColEntry, hm, h1, h2]
  exact TwelveTable.sep_eq_of_mem_sdiff hlt hp hm h0 h1'

private theorem colType_resTable_self (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (resTable P.1 k).colType k = P.1.colType (k + 1) := by
  have ⟨r, hr₁, _, _, _⟩ := hk
  rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ((TwelveTable.colType_eq_zeroPure_iff _ _).mpr ⟨⟨r, hr₁⟩, fun r' hr' ↦ by
      simp [resTable_apply, resEntry, resColEntry, hr', h1, h2]⟩).trans h2.symm
  · rw [h2]; exact (resTable_self_of_2M hk h1 h2).1
  · exact ((TwelveTable.colType_eq_zeroPure_iff _ _).mpr ⟨⟨r, hr₁⟩, fun r' hr' ↦ by
      simp [resTable_apply, resEntry, resColEntry, hr', h1, h2]⟩).trans h2.symm

private theorem colType_resTable_succ (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (resTable P.1 k).colType (k + 1) = P.1.colType k := by
  have ⟨r, _, hr₂, _, _⟩ := hk
  rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; exact (resTable_succ_of_M1 hk h1 h2).1
  · exact ((TwelveTable.colType_eq_onePure_iff _ _).mpr ⟨⟨r, hr₂⟩, fun r' hr' ↦ by
      simp [resTable_apply, resEntry, resColEntry, hr', h1, h2]⟩).trans h1.symm
  · exact ((TwelveTable.colType_eq_onePure_iff _ _).mpr ⟨⟨r, hr₂⟩, fun r' hr' ↦ by
      simp [resTable_apply, resEntry, resColEntry, hr', h1, h2]⟩).trans h1.symm

private theorem filter_map_sep_congr {T₁ T₂ : TwelveTable inner outer} {L : List ℕ}
    (h : ∀ j ∈ L, T₁.colType j = T₂.colType j ∧ T₁.sep j = T₂.sep j) :
    (L.filter fun j ↦ decide (T₁.colType j = .mixed)).map T₁.sep =
      (L.filter fun j ↦ decide (T₂.colType j = .mixed)).map T₂.sep := by
  rw [List.filter_congr fun j hj ↦ by rw [(h j hj).1]]
  exact List.map_congr_left fun j hj ↦ (h j (List.mem_filter.mp hj).1).2

private theorem seplist_resTable (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (resTable P.1 k).seplist = P.1.seplist := by
  have ⟨r, _, hr₂, _, _⟩ := hk
  have hk1 : k + 1 < outer.rowLen 0 :=
    (mem_sdiff_iff_rowLen.mp hr₂).2.trans_le (outer.rowLen_anti 0 r (Nat.zero_le _))
  have hne : ∀ j, j ≠ k → j ≠ k + 1 →
      (resTable P.1 k).colType j = P.1.colType j ∧ (resTable P.1 k).sep j = P.1.sep j := by
    intro j hj1 hj2
    have hcol : ∀ i, resTable P.1 k i j = P.1 i j := fun i ↦ by
      by_cases hc : (i, j) ∈ outer.cells \ inner.cells
      · simp [resTable_apply, resEntry, hc, hj1, hj2]
      · rw [(resTable P.1 k).zeros_of_notMem_sdiff hc, P.1.zeros_of_notMem_sdiff hc]
    exact ⟨TwelveTable.colType_congr_col hcol, TwelveTable.sep_congr_col hcol⟩
  have hleft := filter_map_sep_congr (T₁ := resTable P.1 k) (T₂ := P.1)
    (L := List.range k) fun j hj ↦ by rw [List.mem_range] at hj; exact hne j (by omega) (by omega)
  have hright := filter_map_sep_congr (T₁ := resTable P.1 k) (T₂ := P.1)
    (L := List.range' (k + 2) (outer.rowLen 0 - (k + 2))) fun j hj ↦ by
      rw [List.mem_range'] at hj; exact hne j (by omega) (by omega)
  have hmid : ([k, k + 1].filter fun j ↦ decide ((resTable P.1 k).colType j = .mixed)).map
      (resTable P.1 k).sep =
      ([k, k + 1].filter fun j ↦ decide (P.1.colType j = .mixed)).map P.1.sep := by
    rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc1 := colType_resTable_self P k hk; have hc2 := resTable_succ_of_M1 hk h1 h2
      simp [h1, h2, hc1, hc2.1, hc2.2]
    · have hc2 := colType_resTable_succ P k hk; have hc1 := resTable_self_of_2M hk h1 h2
      simp [h1, h2, hc2, hc1.1, hc1.2]
    · simp [h1, h2, colType_resTable_self P k hk, colType_resTable_succ P k hk]
  simp only [TwelveTable.seplist_def, TwelveTable.range_split_pair hk1,
    List.filter_append, List.map_append, hleft, hmid, hright]

/-- **Descent resolution** `res P k hk` at a descent `k` of a benign 12-table `P`. -/
def res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) : BenignTable inner outer :=
  ⟨resTable P.1 k, by simpa only [TwelveTable.IsBenign, seplist_resTable P k hk] using P.2⟩

/-- Unfolds `BenignTable.res`. -/
theorem res_def (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) (i j : ℕ) :
    (res P k hk).1 i j =
      if (i, j) ∈ outer.cells \ inner.cells then
        if j = k then
          match P.1.colType k, P.1.colType (k + 1) with
          | .mixed, .zeroPure => 0 | .onePure, .mixed => if i < P.1.sep (k + 1) then 0 else 1
          | .onePure, .zeroPure => 0 | _, _ => P.1 i j
        else if j = k + 1 then
          match P.1.colType k, P.1.colType (k + 1) with
          | .mixed, .zeroPure => if i < P.1.sep k then 0 else 1
          | .onePure, .mixed => 1 | .onePure, .zeroPure => 1 | _, _ => P.1 i j
        else P.1 i j
      else 0 := (rfl)

/-- Outside columns `k` and `k + 1`, `res P k hk` agrees with `P`. -/
theorem res_apply_of_ne (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k)
    {i j : ℕ} (hj : j ≠ k ∧ j ≠ k + 1) : (res P k hk).1 i j = P.1 i j := by
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · simp [res_def, hc, hj.1, hj.2]
  · rw [(res P k hk).1.zeros_of_notMem_sdiff hc, P.1.zeros_of_notMem_sdiff hc]

/-- Resolving descent `k` sets the column type of column `k` to `P.1.colType (k + 1)`. -/
theorem colType_res_self (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.colType k = P.1.colType (k + 1) := colType_resTable_self P k hk

/-- Resolving descent `k` sets the column type of column `k + 1` to `P.1.colType k`. -/
theorem colType_res_succ (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.colType (k + 1) = P.1.colType k := colType_resTable_succ P k hk

/-- In case `(M1)`, the new separator in column `k + 1` equals the old separator in column `k`. -/
theorem sep_res_succ_of_M1 (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k)
    (h1 : P.1.colType k = .mixed) (h2 : P.1.colType (k + 1) = .zeroPure) :
    (res P k hk).1.sep (k + 1) = P.1.sep k := (resTable_succ_of_M1 hk h1 h2).2

/-- In case `(2M)`, the new separator in column `k` equals the old separator in column `k + 1`. -/
theorem sep_res_self_of_2M (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k)
    (h1 : P.1.colType k = .onePure) (h2 : P.1.colType (k + 1) = .mixed) :
    (res P k hk).1.sep k = P.1.sep (k + 1) := (resTable_self_of_2M hk h1 h2).2

/-- Resolving a descent preserves `seplist`. -/
theorem seplist_res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.seplist = P.1.seplist := seplist_resTable P k hk

/-- Locality of descent resolution: `res P k hk` differs from `P` only in columns `k` and
`k + 1`. -/
theorem res_eq_of_ne (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    ∀ i j, j ≠ k → j ≠ k + 1 → (res P k hk).1 i j = P.1 i j :=
  fun _ _ h1 h2 ↦ res_apply_of_ne P k hk ⟨h1, h2⟩

/-- Two-column congruence of descent resolution: columns `k` and `k + 1` of `res P k hk` depend
only on columns `k` and `k + 1` of `P`. -/
theorem res_col_congr {P₁ P₂ : BenignTable inner outer} {k : ℕ}
    (h₁ : P₁.1.IsDescent k) (h₂ : P₂.1.IsDescent k)
    (hcol : ∀ i, P₁.1 i k = P₂.1 i k ∧ P₁.1 i (k + 1) = P₂.1 i (k + 1)) :
    ∀ i, (res P₁ k h₁).1 i k = (res P₂ k h₂).1 i k ∧
      (res P₁ k h₁).1 i (k + 1) = (res P₂ k h₂).1 i (k + 1) := by
  have hk := TwelveTable.colType_congr_col fun i ↦ (hcol i).1
  have hk1 := TwelveTable.colType_congr_col fun i ↦ (hcol i).2
  have hsk := TwelveTable.sep_congr_col fun i ↦ (hcol i).1
  have hsk1 := TwelveTable.sep_congr_col fun i ↦ (hcol i).2
  intro i; simp only [res_def, hk, hk1, hsk, hsk1, (hcol i).1, (hcol i).2, and_self]

/-- Resolving a descent preserves the column-equality vector `ceq`. -/
theorem ceq_res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.ceq = P.1.ceq := TwelveTable.ceq_eq_of_seplist_eq (seplist_res P k hk)

private theorem colType_res_eq_swap (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k)
    (j : ℕ) : (res P k hk).1.colType j = P.1.colType (Equiv.swap k (k + 1) j) := by
  rcases eq_or_ne j k with rfl | hj1
  · rw [Equiv.swap_apply_left, colType_res_self]
  · rcases eq_or_ne j (k + 1) with rfl | hj2
    · rw [Equiv.swap_apply_right, colType_res_succ]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      exact TwelveTable.colType_congr_col fun i ↦ res_apply_of_ne P k hk ⟨hj1, hj2⟩

private theorem card_filter_col_swap {P : BenignTable inner outer} {k : ℕ}
    (hk : P.1.IsDescent k) (p₁ p₂ : ℕ → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ j, p₁ j ↔ p₂ (Equiv.swap k (k + 1) j)) :
    ((Finset.range (outer.rowLen 0)).filter p₁).card =
      ((Finset.range (outer.rowLen 0)).filter p₂).card := by
  have ⟨r, _, hr₂, _, _⟩ := hk
  have hk1 : k + 1 < outer.rowLen 0 :=
    (mem_sdiff_iff_rowLen.mp hr₂).2.trans_le (outer.rowLen_anti 0 r (Nat.zero_le _))
  have swap_lt : ∀ j ∈ Finset.range (outer.rowLen 0),
      Equiv.swap k (k + 1) j ∈ Finset.range (outer.rowLen 0) := fun j hj ↦ by
    rw [Finset.mem_range] at hj ⊢
    rcases eq_or_ne j k with rfl | hj1
    · simpa [Equiv.swap_apply_left] using hk1
    · rcases eq_or_ne j (k + 1) with rfl | hj2
      · rw [Equiv.swap_apply_right]; omega
      · rwa [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  refine Finset.card_nbij' (Equiv.swap k (k + 1)) (Equiv.swap k (k + 1))
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun j _ ↦ Equiv.swap_apply_self _ _ _) (fun j _ ↦ Equiv.swap_apply_self _ _ _)
  · rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢; exact ⟨swap_lt j hj.1, (hp j).mp hj.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
    exact ⟨swap_lt j hj.1, (hp _).mpr (by simpa [Equiv.swap_apply_self] using hj.2)⟩

/-- Resolving a descent preserves the irredundant content `ircont`. -/
theorem ircont_res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.ircont = P.1.ircont := by
  ext a; rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
  · obtain rfl : a = 0 := by omega
    rw [TwelveTable.ircont_apply_eq_card_filter_col, TwelveTable.ircont_apply_eq_card_filter_col]
    refine card_filter_col_swap hk _ _ fun j ↦ ?_
    rw [TwelveTable.mem_colLetterPairs_zero_iff, TwelveTable.mem_colLetterPairs_zero_iff,
      colType_res_eq_swap]
  · rw [TwelveTable.ircont_apply_eq_card_filter_col, TwelveTable.ircont_apply_eq_card_filter_col]
    refine card_filter_col_swap hk _ _ fun j ↦ ?_
    rw [TwelveTable.mem_colLetterPairs_one_iff, TwelveTable.mem_colLetterPairs_one_iff,
      colType_res_eq_swap]
  · rw [(res P k hk).1.ircont_eq_zero_of_two_le (by omega), P.1.ircont_eq_zero_of_two_le (by omega)]

/-- Flip-reversibility of descent resolution (descent existence): `k` is a descent of
`flipBenign (res P k hk)`. -/
theorem isDescent_flip_res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (flipBenign (res P k hk)).1.IsDescent k := by
  have ⟨r, hr₁, hr₂, _, _⟩ := hk
  rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hpred, _⟩ := m1_succ_mem_sdiff hk h1; have hpred' := P.1.pred_sep_mem_sdiff h1
    have hc1 : (res P k hk).1.colType k = .zeroPure := by rw [colType_res_self, h2]
    have hc2 : (res P k hk).1.colType (k + 1) = .mixed := by rw [colType_res_succ, h1]
    have hv2 : (flipBenign (res P k hk)).1 (P.1.sep k - 1) (k + 1) = 0 := by
      rw [coe_flipBenign, (res P k hk).1.flip_apply_mixed hc2]
      exact (res P k hk).1.apply_eq_zero_of_lt_sep hc2
        (by rw [sep_res_succ_of_M1 P k hk h1 h2]; exact Nat.sub_lt (P.1.zero_lt_sep h1) Nat.one_pos)
    exact ⟨P.1.sep k - 1, hpred', hpred, (res P k hk).1.flip_apply_zeroPure hpred' hc1, hv2⟩
  · obtain ⟨_, hmem⟩ := m2_self_mem_sdiff hk h2; have hmem' := P.1.sep_mem_sdiff h2
    have hc1 : (res P k hk).1.colType k = .mixed := by rw [colType_res_self, h2]
    have hc2 : (res P k hk).1.colType (k + 1) = .onePure := by rw [colType_res_succ, h1]
    have hv1 : (flipBenign (res P k hk)).1 (P.1.sep (k + 1)) k = 1 := by
      rw [coe_flipBenign, (res P k hk).1.flip_apply_mixed hc1]
      exact (res P k hk).1.apply_eq_one_of_sep_le hc1
        (by rw [sep_res_self_of_2M P k hk h1 h2]) hmem
    exact ⟨P.1.sep (k + 1), hmem, hmem', hv1, (res P k hk).1.flip_apply_onePure hmem' hc2⟩
  · have hc1 : (res P k hk).1.colType k = .zeroPure := by rw [colType_res_self, h2]
    have hc2 : (res P k hk).1.colType (k + 1) = .onePure := by rw [colType_res_succ, h1]
    exact ⟨r, hr₁, hr₂, (res P k hk).1.flip_apply_zeroPure hr₁ hc1,
      (res P k hk).1.flip_apply_onePure hr₂ hc2⟩

/-- Flip-reversibility of descent resolution (involution identity):
`res (flipBenign (res P k hk)) k _ = flipBenign P`. -/
theorem res_flip_res (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    res (flipBenign (res P k hk)) k (isDescent_flip_res P k hk) = flipBenign P := by
  refine ext fun i j ↦ ?_
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · by_cases hj : j = k ∨ j = k + 1
    · rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hr1 : (res P k hk).1.flip.colType k = .onePure := by
          rw [TwelveTable.colType_flip, colType_res_self, h2]
        have hr2 : (res P k hk).1.flip.colType (k + 1) = .mixed := by
          rw [TwelveTable.colType_flip, colType_res_succ, h1]
        have hsep : (res P k hk).1.flip.sep (k + 1) = P.1.sep k := by
          rw [TwelveTable.sep_flip, sep_res_succ_of_M1 P k hk h1 h2]
        rcases hj with hjk | hjk <;> subst j
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp only [hc, ↓reduceIte, hr1, hr2, hsep, P.1.flip_apply_mixed h1]
          split_ifs with hi
          · exact (P.1.apply_eq_zero_of_lt_sep h1 hi).symm
          · exact (P.1.apply_eq_one_of_sep_le h1 (not_lt.mp hi) hc).symm
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp [hc, Nat.add_eq_left, hr1, hr2, P.1.flip_apply_zeroPure hc h2]
      · have hr1 : (res P k hk).1.flip.colType k = .mixed := by
          rw [TwelveTable.colType_flip, colType_res_self, h2]
        have hr2 : (res P k hk).1.flip.colType (k + 1) = .zeroPure := by
          rw [TwelveTable.colType_flip, colType_res_succ, h1]
        have hsep : (res P k hk).1.flip.sep k = P.1.sep (k + 1) := by
          rw [TwelveTable.sep_flip, sep_res_self_of_2M P k hk h1 h2]
        rcases hj with hjk | hjk <;> subst j
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp [hc, hr1, hr2, P.1.flip_apply_onePure hc h1]
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp only [hc, ↓reduceIte, Nat.add_eq_left, Nat.add_one_ne_zero, hr1, hr2, hsep,
            P.1.flip_apply_mixed h2]
          split_ifs with hi
          · exact (P.1.apply_eq_zero_of_lt_sep h2 hi).symm
          · exact (P.1.apply_eq_one_of_sep_le h2 (not_lt.mp hi) hc).symm
      · have hr1 : (res P k hk).1.flip.colType k = .onePure := by
          rw [TwelveTable.colType_flip, colType_res_self, h2]
        have hr2 : (res P k hk).1.flip.colType (k + 1) = .zeroPure := by
          rw [TwelveTable.colType_flip, colType_res_succ, h1]
        rcases hj with hjk | hjk <;> subst j
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp [hc, hr1, hr2, P.1.flip_apply_onePure hc h1]
        · rw [res_def, coe_flipBenign, coe_flipBenign]
          simp [hc, Nat.add_eq_left, hr1, hr2, P.1.flip_apply_zeroPure hc h2]
    · push Not at hj
      rw [res_apply_of_ne _ _ _ hj, coe_flipBenign, coe_flipBenign,
        TwelveTable.flip_def, TwelveTable.flip_def]
      have hcol := TwelveTable.colType_congr_col fun r' ↦ res_apply_of_ne P k hk hj
      simp only [hc, ↓reduceIte, hcol, res_apply_of_ne P k hk hj]
  · rw [(res _ _ _).1.zeros_of_notMem_sdiff hc, (flipBenign P).1.zeros_of_notMem_sdiff hc]

/-- Resolving a descent strictly decreases the signature weight `ell`. -/
theorem ell_res_lt (P : BenignTable inner outer) (k : ℕ) (hk : P.1.IsDescent k) :
    (res P k hk).1.ell < P.1.ell := by
  have ⟨r, _, hr₂, _, _⟩ := hk
  have hk1 : k + 1 < outer.rowLen 0 :=
    (mem_sdiff_iff_rowLen.mp hr₂).2.trans_le (outer.rowLen_anti 0 r (Nat.zero_le _))
  have hsig_lt : P.1.sig k < P.1.sig (k + 1) := by
    rcases P.1.descentCase P.2 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hsig_swap : ∀ h, (res P k hk).1.sig h = P.1.sig (Equiv.swap k (k + 1) h) := fun h ↦ by
    simp only [TwelveTable.sig_def, colType_res_eq_swap]
  have hsplit : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.range (outer.rowLen 0), (h + 1) * f h =
      (k + 1) * f k + (k + 2) * f (k + 1) +
        ∑ h ∈ (Finset.range (outer.rowLen 0)).filter (fun h ↦ h ≠ k ∧ h ≠ k + 1),
          (h + 1) * f h := fun f ↦ by
    have h1 : k ∈ Finset.range (outer.rowLen 0) := Finset.mem_range.mpr (by omega)
    have h2 : k + 1 ∈ (Finset.range (outer.rowLen 0)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hk1⟩
    rw [← Finset.add_sum_erase _ (fun h ↦ (h + 1) * f h) h1,
      ← Finset.add_sum_erase _ (fun h ↦ (h + 1) * f h) h2]
    have hfilt : ((Finset.range (outer.rowLen 0)).erase k).erase (k + 1) =
        (Finset.range (outer.rowLen 0)).filter (fun h ↦ h ≠ k ∧ h ≠ k + 1) := by
      ext h; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter, ne_eq]; tauto
    rw [hfilt, show k + 1 + 1 = k + 2 from rfl, Nat.add_assoc]
  rw [TwelveTable.ell_def, TwelveTable.ell_def, hsplit, hsplit]
  have hsum_eq : ∑ h ∈ (Finset.range (outer.rowLen 0)).filter (fun h ↦ h ≠ k ∧ h ≠ k + 1),
      (h + 1) * (res P k hk).1.sig h =
      ∑ h ∈ (Finset.range (outer.rowLen 0)).filter (fun h ↦ h ≠ k ∧ h ≠ k + 1),
        (h + 1) * P.1.sig h := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    obtain ⟨_, hne1, hne2⟩ := Finset.mem_filter.mp hh
    rw [hsig_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hsum_eq, hsig_swap k, hsig_swap (k + 1), Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmul : ∀ x, (k + 2) * x = (k + 1) * x + x := fun x ↦ Nat.add_one_mul (k + 1) x
  rw [hmul, hmul]
  exact Nat.add_lt_add_right (by omega) _

end BenignTable

end Papers.arxiv_1509_03803
