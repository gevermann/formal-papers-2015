module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.RibbonDiagram

/-!
# Irreducible Components of 12-RPPs and Tight Interval Decompositions

Formalization of the combinatorial decomposition theory for seplist-partitions of 12-rpps from
Section 7.1 of Pavel Galashin, Darij Grinberg, and Gaku Liu, *Refined dual stable Grothendieck
polynomials and generalized Bender-Knuth involutions* (`arXiv:1509.03803v2`, `groth1.tex`).

All Young diagram coordinates `(i, j) : ℕ × ℕ` and separator entries `ν : List ℕ` are 0-indexed
(matching `YoungDiagram`). Row `i` of `outer / inner` occupies `[inner.rowLen i, outer.rowLen i)`,
and the shared columns of rows `i` and `i + 1` form `rowSupport inner outer i`.

## Main declarations

- **Column-fullness, connectedness, and row support**: `rowSupport`, `rowSupport_def`,
  `mem_rowSupport`, `rowSupport_endpoints_anti`, `HasNoEmptyCols`, `hasNoEmptyCols_def`,
  `hasNoEmptyCols_iff_colLen`, `isConnectedDiagram_sdiff_iff`.
- **Column restriction**: `restrictColsInner`, `restrictColsOuter`, `restrictCols`,
  `mem_restrictColsInner`, `mem_restrictColsOuter`, `rowLen_restrictColsInner`,
  `rowLen_restrictColsOuter`, `rowLen_restrictColsOuter_zero`,
  `restrictColsInner_le_restrictColsOuter`, `mem_restrictCols_sdiff_iff`,
  `rowSupport_restrictCols`, `restrictCols_hasNoEmptyCols`, `restrictCols_isConnectedDiagram`.
- **Admissible, representable, and irreducible separator partitions**: `IsAdmissibleSep`,
  `subInterval`, `intersectInterval`, `isAdmissibleSep_restrictCols`, `IsRepresentable`,
  `IsIrreducible`, `IsReducible`, `isIrreducible_iff_not_isReducible`,
  `subInterval_length_union_eq`.
- **Tight decomposition and irreducible components**: `TightDecomp`, `TightDecomp.compStart`,
  `TightDecomp.compEnd`, `TightDecomp.compUnion`, `TightDecomp.blockUnion`, `tightDecomp`,
  `existsUnique_tightDecomp`, `decompConcat`, `tightDecomp_concat_eq`,
  `tightDecomp_component_isIrreducible`, `compDegree`, `compDegree_pos`,
  `sum_compDegree_add_length`.
- **Tight-block cell and boundary lemmas**: `mem_rowSupport_of_tight`,
  `notMem_sdiff_left_of_tight`, `notMem_sdiff_right_of_tight`, `witness_runningExample_decomp`.

## Source correspondence (`groth1.tex`, Section 7.1)

- Standing assumptions (lines 2783–2787): `HasNoEmptyCols`, `hasNoEmptyCols_iff_colLen`,
  `isConnectedDiagram_sdiff_iff`.
- Row support and admissibility (Eq. (10), Remark 7.1, lines 2779–2835): `rowSupport`,
  `IsAdmissibleSep`, `subInterval`, `intersectInterval`.
- Representability and inclusion-exclusion (lines 2838–2878): `IsRepresentable`,
  `IsIrreducible`, `IsReducible`, `subInterval_length_union_eq`.
- Lemma 7.2 **(a)**–**(c)**, Definition 7.3, and Example 7.4 (lines 2880–2932):
  `existsUnique_tightDecomp`, `tightDecomp_concat_eq`, `tightDecomp_component_isIrreducible`,
  `compDegree`, `compDegree_pos`, `sum_compDegree_add_length`.
- Eq. (11) and boundary exclusion (lines 2860–2866): `mem_rowSupport_of_tight`,
  `notMem_sdiff_left_of_tight`, `notMem_sdiff_right_of_tight`.
-/

public section

namespace Papers.arxiv_1509_03803

/-! ### Row Supports, Column-Fullness, and Connectedness -/
section RowSupportAndConn
/-- Columns belonging to both row `i` and row `i + 1` of the skew diagram `outer / inner`. -/
def rowSupport (inner outer : YoungDiagram) (i : ℕ) : Finset ℕ :=
  Finset.Ico (inner.rowLen i) (outer.rowLen (i + 1))
theorem rowSupport_def (inner outer : YoungDiagram) (i : ℕ) :
    rowSupport inner outer i = Finset.Ico (inner.rowLen i) (outer.rowLen (i + 1)) := by
  rw [rowSupport]
@[simp, grind =] theorem mem_rowSupport {inner outer : YoungDiagram} {i j : ℕ} :
    j ∈ rowSupport inner outer i ↔
      (i, j) ∈ outer.cells \ inner.cells ∧ (i + 1, j) ∈ outer.cells \ inner.cells := by
  rw [rowSupport_def, Finset.mem_Ico]
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨Nat.le_of_not_lt h1, h2⟩⟩
  have ho := outer.up_left_mem (Nat.le_succ i) le_rfl (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
  have hi1 : (i + 1, j) ∉ inner := fun hm ↦ Nat.not_lt_of_ge h1
    (YoungDiagram.mem_iff_lt_rowLen.mp (inner.up_left_mem (Nat.le_succ i) le_rfl hm))
  exact ⟨⟨YoungDiagram.mem_iff_lt_rowLen.mp ho, Nat.not_lt_of_ge h1⟩,
    ⟨h2, fun hm ↦ hi1 (YoungDiagram.mem_iff_lt_rowLen.mpr hm)⟩⟩
theorem rowSupport_nonempty_iff {inner outer : YoungDiagram} {i : ℕ} :
    (rowSupport inner outer i).Nonempty ↔ inner.rowLen i < outer.rowLen (i + 1) := by
  rw [rowSupport_def, Finset.nonempty_Ico]
/-- As the row index decreases (`i₂ ≤ i₁`), both endpoints of `rowSupport` weakly increase. -/
theorem rowSupport_endpoints_anti (inner outer : YoungDiagram) {i₁ i₂ : ℕ} (hi : i₂ ≤ i₁) :
    inner.rowLen i₁ ≤ inner.rowLen i₂ ∧ outer.rowLen (i₁ + 1) ≤ outer.rowLen (i₂ + 1) :=
  ⟨inner.rowLen_anti i₂ i₁ hi, outer.rowLen_anti (i₂ + 1) (i₁ + 1) (Nat.succ_le_succ hi)⟩
theorem rowSupport_subset_Ico_iff {inner outer : YoungDiagram} {i a b : ℕ}
    (hne : (rowSupport inner outer i).Nonempty) :
    rowSupport inner outer i ⊆ Finset.Ico a b ↔ a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b := by
  rw [rowSupport_nonempty_iff] at hne; rw [rowSupport_def, Finset.Ico_subset_Ico_iff hne]
theorem rowSupport_inter_Ico_nonempty_iff {inner outer : YoungDiagram} {i a b : ℕ} :
    (rowSupport inner outer i ∩ Finset.Ico a b).Nonempty ↔
      inner.rowLen i < outer.rowLen (i + 1) ∧ a < b ∧
        inner.rowLen i < b ∧ a < outer.rowLen (i + 1) := by
  rw [rowSupport_def, Finset.Ico_inter_Ico, Finset.nonempty_Ico]
  simp only [max_lt_iff, lt_min_iff]; tauto
/-- A skew diagram `outer / inner` has no empty columns if every column `j < outer.rowLen 0`
contains at least one skew cell. -/
def HasNoEmptyCols (inner outer : YoungDiagram) : Prop :=
  ∀ j < outer.rowLen 0, ∃ i, (i, j) ∈ outer.cells \ inner.cells
theorem hasNoEmptyCols_def (inner outer : YoungDiagram) :
    HasNoEmptyCols inner outer ↔
      ∀ j < outer.rowLen 0, ∃ i, (i, j) ∈ outer.cells \ inner.cells := Iff.rfl
@[simp, grind =] theorem hasNoEmptyCols_iff_colLen (inner outer : YoungDiagram) :
    HasNoEmptyCols inner outer ↔ ∀ j < outer.rowLen 0, inner.colLen j < outer.colLen j := by
  rw [hasNoEmptyCols_def]; refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h j hj
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hi
    omega
  · exact ⟨inner.colLen j, by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      exact ⟨h j hj, Nat.lt_irrefl _⟩⟩
/-- Connectedness of `outer \ inner` is equivalent to nonemptiness plus nonempty row support
between every pair of adjacent rows from `minRow` to `maxRow`. -/
theorem isConnectedDiagram_sdiff_iff (inner outer : YoungDiagram) :
    SchurQ.IsConnectedDiagram (outer.cells \ inner.cells) ↔
      (outer.cells \ inner.cells).Nonempty ∧
        ∀ i : ℕ, SchurQ.minRow (outer.cells \ inner.cells) ≤ i →
          i < SchurQ.maxRow (outer.cells \ inner.cells) → (rowSupport inner outer i).Nonempty := by
  refine ⟨fun hc ↦ ?_, fun ⟨hne, hov⟩ ↦ ?_⟩
  · have hne := (SchurQ.isConnectedDiagram_def _).mp hc |>.1
    have hro := (SchurQ.isConnectedDiagram_iff_rowOverlap
      (SchurQ.isSkewDiagram_sdiff inner outer) hne).mp hc
    exact ⟨hne, fun i hlo hhi ↦ let ⟨j, h1, h2⟩ := hro i hlo hhi; ⟨j, mem_rowSupport.mpr ⟨h1, h2⟩⟩⟩
  · exact (SchurQ.isConnectedDiagram_iff_rowOverlap
      (SchurQ.isSkewDiagram_sdiff inner outer) hne).mpr fun i hlo hhi ↦
      let ⟨j, hj⟩ := hov i hlo hhi; ⟨j, mem_rowSupport.mp hj⟩
end RowSupportAndConn

/-! ### Column Restriction -/
section RestrictCols
private def restrictColsDiagram (μ : YoungDiagram) (a b : ℕ) : YoungDiagram where
  cells := ((Finset.range (μ.colLen 0)) ×ˢ (Finset.range (μ.rowLen 0))).filter
    fun p ↦ a + p.2 < min (μ.rowLen p.1) b
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    have := μ.rowLen_anti i₁ i₂ hi; have := μ.rowLen_anti 0 i₁ (Nat.zero_le _)
    exact ⟨⟨lt_of_le_of_lt hi hp.1.1, by omega⟩, by omega⟩
private lemma mem_restrictColsDiagram {μ : YoungDiagram} {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ restrictColsDiagram μ a b ↔ a + c.2 < min (μ.rowLen c.1) b := by
  rw [← YoungDiagram.mem_cells]
  change c ∈ ((Finset.range (μ.colLen 0)) ×ˢ (Finset.range (μ.rowLen 0))).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · rw [← YoungDiagram.mem_iff_lt_colLen]; have h1 : c.2 < μ.rowLen c.1 := by omega
    exact μ.up_left_mem le_rfl (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.mpr h1)
  · have := μ.rowLen_anti 0 c.1 (Nat.zero_le _); omega
/-- Inner Young diagram obtained by restricting `inner` to columns `[a, b)` shifted left by `a`. -/
def restrictColsInner (inner : YoungDiagram) (a b : ℕ) : YoungDiagram :=
  restrictColsDiagram inner a b
/-- Outer Young diagram obtained by restricting `outer` to columns `[a, b)` shifted left by `a`. -/
def restrictColsOuter (outer : YoungDiagram) (a b : ℕ) : YoungDiagram :=
  restrictColsDiagram outer a b
theorem restrictColsInner_def (inner : YoungDiagram) (a b : ℕ) :
    (restrictColsInner inner a b).cells =
      ((Finset.range (inner.colLen 0)) ×ˢ (Finset.range (inner.rowLen 0))).filter
        fun p ↦ a + p.2 < min (inner.rowLen p.1) b := by rw [restrictColsInner, restrictColsDiagram]
theorem restrictColsOuter_def (outer : YoungDiagram) (a b : ℕ) :
    (restrictColsOuter outer a b).cells =
      ((Finset.range (outer.colLen 0)) ×ˢ (Finset.range (outer.rowLen 0))).filter
        fun p ↦ a + p.2 < min (outer.rowLen p.1) b := by rw [restrictColsOuter, restrictColsDiagram]
@[simp, grind =] theorem mem_restrictColsInner {inner : YoungDiagram} {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ restrictColsInner inner a b ↔ a + c.2 < min (inner.rowLen c.1) b := by
  rw [restrictColsInner]; exact mem_restrictColsDiagram
@[simp, grind =] theorem mem_restrictColsOuter {outer : YoungDiagram} {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ restrictColsOuter outer a b ↔ a + c.2 < min (outer.rowLen c.1) b := by
  rw [restrictColsOuter]; exact mem_restrictColsDiagram
private lemma rowLen_restrictColsDiagram (μ : YoungDiagram) (a b i : ℕ) :
    (restrictColsDiagram μ a b).rowLen i = min (μ.rowLen i) b - a := by
  apply le_antisymm
  · by_contra hgt; have hm := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hgt)
    rw [mem_restrictColsDiagram] at hm; dsimp only at hm; omega
  · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦
      mem_restrictColsDiagram.mpr (by dsimp only; omega)
@[simp, grind =] theorem rowLen_restrictColsInner (inner : YoungDiagram) (a b i : ℕ) :
    (restrictColsInner inner a b).rowLen i = min (inner.rowLen i) b - a := by
  rw [restrictColsInner]; exact rowLen_restrictColsDiagram inner a b i
@[simp, grind =] theorem rowLen_restrictColsOuter (outer : YoungDiagram) (a b i : ℕ) :
    (restrictColsOuter outer a b).rowLen i = min (outer.rowLen i) b - a := by
  rw [restrictColsOuter]; exact rowLen_restrictColsDiagram outer a b i
/-- Restrict a skew shape `(inner, outer)` to columns `[a, b)` shifted left by `a`. -/
def restrictCols (inner outer : YoungDiagram) (a b : ℕ) : YoungDiagram × YoungDiagram :=
  (restrictColsInner inner a b, restrictColsOuter outer a b)
theorem restrictCols_def (inner outer : YoungDiagram) (a b : ℕ) :
    restrictCols inner outer a b = (restrictColsInner inner a b, restrictColsOuter outer a b) := by
  rw [restrictCols]
@[simp, grind =] theorem restrictCols_fst (inner outer : YoungDiagram) (a b : ℕ) :
    (restrictCols inner outer a b).1 = restrictColsInner inner a b := by rw [restrictCols]
@[simp, grind =] theorem restrictCols_snd (inner outer : YoungDiagram) (a b : ℕ) :
    (restrictCols inner outer a b).2 = restrictColsOuter outer a b := by rw [restrictCols]
theorem rowLen_restrictColsOuter_zero {inner outer : YoungDiagram} {a b : ℕ}
    (hb : b ≤ outer.rowLen 0) : (restrictCols inner outer a b).2.rowLen 0 = b - a := by
  rw [restrictCols_snd, rowLen_restrictColsOuter, min_eq_right hb]
theorem restrictColsInner_le_restrictColsOuter {inner outer : YoungDiagram} {a b : ℕ}
    (hle : inner ≤ outer) :
    (restrictCols inner outer a b).1 ≤ (restrictCols inner outer a b).2 := fun c hc ↦ by
  rw [restrictCols_fst, mem_restrictColsInner] at hc; rw [restrictCols_snd, mem_restrictColsOuter]
  have := YoungDiagram.rowLen_le_of_le hle c.1; omega
theorem mem_restrictCols_sdiff_iff {inner outer : YoungDiagram} {a b i j' : ℕ} :
    (i, j') ∈ (restrictCols inner outer a b).2.cells \ (restrictCols inner outer a b).1.cells ↔
      a + j' < b ∧ (i, a + j') ∈ outer.cells \ inner.cells := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    restrictCols_fst, restrictCols_snd, rowLen_restrictColsOuter, rowLen_restrictColsInner]; omega
theorem rowSupport_restrictCols {inner outer : YoungDiagram} {a b i j' : ℕ} :
    j' ∈ rowSupport (restrictCols inner outer a b).1 (restrictCols inner outer a b).2 i ↔
      a + j' ∈ rowSupport inner outer i ∩ Finset.Ico a b := by
  rw [mem_rowSupport, mem_restrictCols_sdiff_iff, mem_restrictCols_sdiff_iff,
    Finset.mem_inter, mem_rowSupport, Finset.mem_Ico]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨⟨h2, h3⟩, Nat.le_add_right _ _, h1⟩,
    fun ⟨⟨h2, h3⟩, _, h1⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
/-- Column restriction preserves the non-empty-columns property. -/
theorem restrictCols_hasNoEmptyCols {inner outer : YoungDiagram} {a b : ℕ}
    (hne : HasNoEmptyCols inner outer) :
    HasNoEmptyCols (restrictCols inner outer a b).1 (restrictCols inner outer a b).2 := by
  rw [hasNoEmptyCols_def]; intro j' hj'; rw [restrictCols_snd, rowLen_restrictColsOuter] at hj'
  obtain ⟨i, hi⟩ := hne (a + j') (by omega)
  exact ⟨i, mem_restrictCols_sdiff_iff.mpr ⟨by omega, hi⟩⟩
/-- Restricting a connected skew diagram with no empty columns to a nonempty column range
`[a, b) ⊆ [0, outer.rowLen 0)` preserves connectedness. -/
theorem restrictCols_isConnectedDiagram {inner outer : YoungDiagram} {a b : ℕ}
    (hab : a < b) (hb : b ≤ outer.rowLen 0) (hne : HasNoEmptyCols inner outer)
    (hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells)) :
    SchurQ.IsConnectedDiagram
      ((restrictCols inner outer a b).2.cells \ (restrictCols inner outer a b).1.cells) := by
  obtain ⟨i₀, hi₀⟩ := hne a (lt_of_lt_of_le hab hb)
  have hD'ne :
      ((restrictCols inner outer a b).2.cells \ (restrictCols inner outer a b).1.cells).Nonempty :=
    ⟨(i₀, 0), mem_restrictCols_sdiff_iff.mpr ⟨by omega, hi₀⟩⟩
  refine (isConnectedDiagram_sdiff_iff _ _).mpr ⟨hD'ne, fun i hlo hhi ↦ ?_⟩
  obtain ⟨⟨i₁, j₁'⟩, h1, h1r⟩ := SchurQ.exists_mem_minRow hD'ne
  obtain ⟨⟨i₂, j₂'⟩, h2, h2r⟩ := SchurQ.exists_mem_maxRow hD'ne; dsimp only at h1r h2r
  obtain ⟨hj1b, h1D⟩ := mem_restrictCols_sdiff_iff.mp h1
  obtain ⟨hj2b, h2D⟩ := mem_restrictCols_sdiff_iff.mp h2
  have h1_min := SchurQ.minRow_le h1D; have h2_max := SchurQ.le_maxRow h2D
  obtain ⟨j₀, hj₀⟩ :=
    ((isConnectedDiagram_sdiff_iff inner outer).mp hconn).2 i (by omega) (by omega)
  have hsupp_ne := rowSupport_nonempty_iff.mp ⟨j₀, hj₀⟩
  have h1_not : (i, a + j₁') ∉ inner := fun hm ↦ (Finset.mem_sdiff.mp h1D).2
    ((YoungDiagram.mem_cells _).mpr (inner.up_left_mem (by omega) le_rfl hm))
  have hi_lt_b : inner.rowLen i < b := by
    have := mt YoungDiagram.mem_iff_lt_rowLen.mpr h1_not; omega
  have h2_in : (i + 1, a + j₂') ∈ outer :=
    outer.up_left_mem (by omega) le_rfl ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h2D).1)
  have ha_lt_out : a < outer.rowLen (i + 1) := by
    have := YoungDiagram.mem_iff_lt_rowLen.mp h2_in; omega
  let j := max (inner.rowLen i) a
  have hj_mem : j ∈ rowSupport inner outer i ∩ Finset.Ico a b := by
    rw [Finset.mem_inter, rowSupport_def, Finset.mem_Ico, Finset.mem_Ico]; omega
  exact ⟨j - a, rowSupport_restrictCols.mpr (by rwa [Nat.add_sub_cancel' (le_max_right _ _)])⟩
end RestrictCols

/-! ### Admissible, Representable, and Irreducible Separator Partitions -/
section SeparatorPartitions
/-- A weakly decreasing list `ν : List ℕ` is an *admissible separator partition* for
`outer / inner` if every entry `i ∈ ν` has nonempty `rowSupport inner outer i`. -/
def IsAdmissibleSep (inner outer : YoungDiagram) (ν : List ℕ) : Prop :=
  ν.Pairwise (· ≥ ·) ∧ ∀ i ∈ ν, (rowSupport inner outer i).Nonempty
theorem isAdmissibleSep_def (inner outer : YoungDiagram) (ν : List ℕ) :
    IsAdmissibleSep inner outer ν ↔
      ν.Pairwise (· ≥ ·) ∧ ∀ i ∈ ν, (rowSupport inner outer i).Nonempty := Iff.rfl
@[simp] theorem isAdmissibleSep_nil (inner outer : YoungDiagram) : IsAdmissibleSep inner outer [] :=
  ⟨.nil, fun _ h ↦ absurd h List.not_mem_nil⟩
@[simp] theorem isAdmissibleSep_cons {inner outer : YoungDiagram} {i : ℕ} {ν : List ℕ} :
    IsAdmissibleSep inner outer (i :: ν) ↔
      (∀ k ∈ ν, i ≥ k) ∧ (rowSupport inner outer i).Nonempty ∧ IsAdmissibleSep inner outer ν := by
  simp only [isAdmissibleSep_def, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]; tauto
theorem IsAdmissibleSep.sublist {inner outer : YoungDiagram} {ν₁ ν₂ : List ℕ}
    (h : IsAdmissibleSep inner outer ν₂) (hs : List.Sublist ν₁ ν₂) :
    IsAdmissibleSep inner outer ν₁ := ⟨h.1.sublist hs, fun i hi ↦ h.2 i (hs.mem hi)⟩
/-- Sublist of `ν` consisting of separators whose row support fits inside `[a, b)`. -/
def subInterval (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) : List ℕ :=
  if a < b then ν.filter fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b) else []
theorem subInterval_def (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) :
    subInterval inner outer ν a b =
      if a < b then ν.filter fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)
      else [] := by rw [subInterval]
@[simp, grind =] theorem mem_subInterval_iff {inner outer : YoungDiagram} {ν : List ℕ} {a b i : ℕ} :
    i ∈ subInterval inner outer ν a b ↔
      a < b ∧ i ∈ ν ∧ a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b := by
  rw [subInterval_def]; split_ifs with hab <;> simp [hab]
theorem mem_subInterval_iff_subset {inner outer : YoungDiagram} {ν : List ℕ}
    (hadm : IsAdmissibleSep inner outer ν) {a b i : ℕ} :
    i ∈ subInterval inner outer ν a b ↔ i ∈ ν ∧ rowSupport inner outer i ⊆ Finset.Ico a b := by
  rw [mem_subInterval_iff]
  refine ⟨fun ⟨_, hi, h1, h2⟩ ↦ ⟨hi, (rowSupport_subset_Ico_iff (hadm.2 i hi)).mpr ⟨h1, h2⟩⟩,
    fun ⟨hi, hsub⟩ ↦ ?_⟩
  have hne := hadm.2 i hi; obtain ⟨h1, h2⟩ := (rowSupport_subset_Ico_iff hne).mp hsub
  have := rowSupport_nonempty_iff.mp hne; exact ⟨by omega, hi, h1, h2⟩
theorem subInterval_sublist (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) :
    List.Sublist (subInterval inner outer ν a b) ν := by
  rw [subInterval_def]; split_ifs <;> [exact List.filter_sublist; exact List.nil_sublist ν]
theorem subInterval_isAdmissibleSep {inner outer : YoungDiagram} {ν : List ℕ}
    (h : IsAdmissibleSep inner outer ν) (a b : ℕ) :
    IsAdmissibleSep inner outer (subInterval inner outer ν a b) :=
  h.sublist (subInterval_sublist inner outer ν a b)
/-- Sublist of `ν` consisting of separators whose row support intersects `[a, b)`. -/
def intersectInterval (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) : List ℕ :=
  if a < b then ν.filter fun i ↦ decide (inner.rowLen i < b ∧ a < outer.rowLen (i + 1)) else []
theorem intersectInterval_def (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) :
    intersectInterval inner outer ν a b =
      if a < b then ν.filter fun i ↦ decide (inner.rowLen i < b ∧ a < outer.rowLen (i + 1))
      else [] := by rw [intersectInterval]
@[simp, grind =] theorem mem_intersectInterval_iff
    {inner outer : YoungDiagram} {ν : List ℕ} {a b i : ℕ} :
    i ∈ intersectInterval inner outer ν a b ↔
      a < b ∧ i ∈ ν ∧ inner.rowLen i < b ∧ a < outer.rowLen (i + 1) := by
  rw [intersectInterval_def]; split_ifs with hab <;> simp [hab]
theorem mem_intersectInterval_iff_inter {inner outer : YoungDiagram} {ν : List ℕ}
    (hadm : IsAdmissibleSep inner outer ν) {a b i : ℕ} :
    i ∈ intersectInterval inner outer ν a b ↔
      i ∈ ν ∧ (rowSupport inner outer i ∩ Finset.Ico a b).Nonempty := by
  rw [mem_intersectInterval_iff, rowSupport_inter_Ico_nonempty_iff]
  refine ⟨fun ⟨hab, hi, h1, h2⟩ ↦ ⟨hi, rowSupport_nonempty_iff.mp (hadm.2 i hi), hab, h1, h2⟩,
    fun ⟨hi, _, hab, h1, h2⟩ ↦ ⟨hab, hi, h1, h2⟩⟩
theorem intersectInterval_sublist (inner outer : YoungDiagram) (ν : List ℕ) (a b : ℕ) :
    List.Sublist (intersectInterval inner outer ν a b) ν := by
  rw [intersectInterval_def]; split_ifs <;> [exact List.filter_sublist; exact List.nil_sublist ν]
theorem intersectInterval_isAdmissibleSep {inner outer : YoungDiagram} {ν : List ℕ}
    (h : IsAdmissibleSep inner outer ν) (a b : ℕ) :
    IsAdmissibleSep inner outer (intersectInterval inner outer ν a b) :=
  h.sublist (intersectInterval_sublist inner outer ν a b)
private lemma filter_and_isInfix {α : Type*} {R : α → α → Prop} {p₁ p₂ : α → Bool}
    {l : List α} (hl : l.Pairwise R) (hp₁ : ∀ a b, R a b → p₁ a = true → p₁ b = true)
    (hp₂ : ∀ a b, R a b → p₂ b = true → p₂ a = true) :
    List.IsInfix (l.filter fun x ↦ p₂ x && p₁ x) l := by
  have hsuf : ∀ m : List α, m.Pairwise R → List.IsSuffix (m.filter p₁) m := fun m hm ↦ by
    induction m with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hm; by_cases ha : p₁ a = true
      · rw [List.filter_cons_of_pos ha, List.filter_eq_self.mpr fun b hb ↦ hp₁ a b (hm.1 b hb) ha]
      · rw [List.filter_cons_of_neg ha]; exact (ih hm.2).trans (List.suffix_cons a t)
  have hpre : ∀ m : List α, m.Pairwise R → List.IsPrefix (m.filter p₂) m := fun m hm ↦ by
    induction m with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hm; by_cases ha : p₂ a = true
      · rw [List.filter_cons_of_pos ha]; exact List.cons_prefix_cons.mpr ⟨rfl, ih hm.2⟩
      · rw [List.filter_cons_of_neg ha,
          List.filter_eq_nil_iff.mpr fun b hb hqb ↦ ha (hp₂ a b (hm.1 b hb) hqb)]
        exact List.nil_prefix
  rw [← List.filter_filter]
  exact (hpre (l.filter p₁) (hl.sublist List.filter_sublist)).isInfix.trans (hsuf l hl).isInfix
theorem subInterval_isInfix {inner outer : YoungDiagram} {ν : List ℕ}
    (hν : ν.Pairwise (· ≥ ·)) (a b : ℕ) : List.IsInfix (subInterval inner outer ν a b) ν := by
  rw [subInterval_def]; split_ifs with hab
  · have heq : (fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)) =
        (fun i ↦ decide (outer.rowLen (i + 1) ≤ b) && decide (a ≤ inner.rowLen i)) := by
      ext i; simp [Bool.and_comm]
    rw [heq]; exact filter_and_isInfix hν
      (fun _ _ h h1 ↦ decide_eq_true ((decide_eq_true_eq.mp h1).trans
        (rowSupport_endpoints_anti inner outer h).1))
      (fun _ _ h h2 ↦ decide_eq_true ((rowSupport_endpoints_anti inner outer h).2.trans
        (decide_eq_true_eq.mp h2)))
  · exact List.nil_infix
theorem intersectInterval_isInfix {inner outer : YoungDiagram} {ν : List ℕ}
    (hν : ν.Pairwise (· ≥ ·)) (a b : ℕ) : List.IsInfix (intersectInterval inner outer ν a b) ν := by
  rw [intersectInterval_def]; split_ifs with hab
  · have heq : (fun i ↦ decide (inner.rowLen i < b ∧ a < outer.rowLen (i + 1))) =
        (fun i ↦ decide (inner.rowLen i < b) && decide (a < outer.rowLen (i + 1))) := by ext i; simp
    rw [heq]; exact filter_and_isInfix hν
      (fun _ _ h h1 ↦ decide_eq_true (lt_of_lt_of_le (decide_eq_true_eq.mp h1)
        (rowSupport_endpoints_anti inner outer h).2))
      (fun _ _ h h2 ↦ decide_eq_true (lt_of_le_of_lt
        (rowSupport_endpoints_anti inner outer h).1 (decide_eq_true_eq.mp h2)))
  · exact List.nil_infix
/-- `intersectInterval inner outer ν a b` is admissible for `restrictCols inner outer a b`. -/
theorem isAdmissibleSep_restrictCols {inner outer : YoungDiagram} {ν : List ℕ}
    (hν : IsAdmissibleSep inner outer ν) (a b : ℕ) :
    IsAdmissibleSep (restrictCols inner outer a b).1 (restrictCols inner outer a b).2
      (intersectInterval inner outer ν a b) := by
  refine ⟨hν.1.sublist (intersectInterval_sublist inner outer ν a b), fun i hi ↦ ?_⟩
  obtain ⟨_, j, hj⟩ := (mem_intersectInterval_iff_inter hν).mp hi
  exact ⟨j - a, rowSupport_restrictCols.mpr <| by
    rwa [Nat.add_sub_cancel' (Finset.mem_Ico.mp (Finset.mem_inter.mp hj).2).1]⟩
/-- An admissible separator partition `ν` is *representable* if every interval `[a, b)` with
`a < b` satisfies `(subInterval inner outer ν a b).length ≤ b - a`. -/
def IsRepresentable (inner outer : YoungDiagram) (ν : List ℕ) : Prop :=
  IsAdmissibleSep inner outer ν ∧ ∀ a b : ℕ, a < b → (subInterval inner outer ν a b).length ≤ b - a
theorem isRepresentable_def (inner outer : YoungDiagram) (ν : List ℕ) :
    IsRepresentable inner outer ν ↔
      IsAdmissibleSep inner outer ν ∧
        ∀ a b : ℕ, a < b → (subInterval inner outer ν a b).length ≤ b - a := Iff.rfl
/-- An admissible separator partition `ν` is *irreducible* if every interval `[a, b)` with `a < b`
satisfies `(subInterval inner outer ν a b).length < b - a`. -/
def IsIrreducible (inner outer : YoungDiagram) (ν : List ℕ) : Prop :=
  IsAdmissibleSep inner outer ν ∧ ∀ a b : ℕ, a < b → (subInterval inner outer ν a b).length < b - a
theorem isIrreducible_def (inner outer : YoungDiagram) (ν : List ℕ) :
    IsIrreducible inner outer ν ↔
      IsAdmissibleSep inner outer ν ∧
        ∀ a b : ℕ, a < b → (subInterval inner outer ν a b).length < b - a := Iff.rfl
theorem IsIrreducible.isRepresentable {inner outer : YoungDiagram} {ν : List ℕ}
    (h : IsIrreducible inner outer ν) : IsRepresentable inner outer ν :=
  ⟨h.1, fun a b hab ↦ le_of_lt (h.2 a b hab)⟩
/-- A representable separator partition `ν` is *reducible* if equality holds for some `a < b`. -/
def IsReducible (inner outer : YoungDiagram) (ν : List ℕ) : Prop :=
  IsRepresentable inner outer ν ∧ ∃ a b : ℕ, a < b ∧ (subInterval inner outer ν a b).length = b - a
theorem isReducible_def (inner outer : YoungDiagram) (ν : List ℕ) :
    IsReducible inner outer ν ↔
      IsRepresentable inner outer ν ∧
        ∃ a b : ℕ, a < b ∧ (subInterval inner outer ν a b).length = b - a := Iff.rfl
theorem isIrreducible_iff_not_isReducible {inner outer : YoungDiagram} {ν : List ℕ} :
    IsIrreducible inner outer ν ↔ IsRepresentable inner outer ν ∧ ¬ IsReducible inner outer ν := by
  refine ⟨fun h ↦ ⟨h.isRepresentable, fun ⟨_, a, b, hab, heq⟩ ↦ (h.2 a b hab).ne heq⟩,
    fun ⟨hrep, hnot⟩ ↦ ⟨hrep.1, fun a b hab ↦
      lt_of_le_of_ne (hrep.2 a b hab) fun heq ↦ hnot ⟨hrep, a, b, hab, heq⟩⟩⟩
private lemma filter_length_union_le {α : Type*} (l : List α) (P Q R S : α → Bool)
    (hPQ_S : ∀ x ∈ l, P x = true → Q x = true → S x = true)
    (hP_R : ∀ x ∈ l, P x = true → R x = true) (hQ_R : ∀ x ∈ l, Q x = true → R x = true) :
    (l.filter P).length + (l.filter Q).length ≤ (l.filter R).length + (l.filter S).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy ↦ hPQ_S y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hP_R y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hQ_R y (List.mem_cons_of_mem x hy))
    by_cases hp : P x = true <;> by_cases hq : Q x = true
    · simp [hp, hq, hPQ_S x List.mem_cons_self hp hq, hP_R x List.mem_cons_self hp]; omega
    · by_cases hs : S x = true <;> simp [hp, hq, hP_R x List.mem_cons_self hp, hs] <;> omega
    · by_cases hs : S x = true <;> simp [hp, hq, hQ_R x List.mem_cons_self hq, hs] <;> omega
    · by_cases hr : R x = true <;> by_cases hs : S x = true <;> simp [hp, hq, hr, hs] <;> omega
/-- Inclusion-exclusion for tight intervals: if `ν` is representable and `[a, b)` and `[c, d)`
with `a ≤ c ≤ b ≤ d` are both tight, then `[a, d)` is tight. -/
theorem subInterval_length_union_eq {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {a b c d : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hab : a < b) (hcd : c < d)
    (ht1 : (subInterval inner outer ν a b).length = b - a)
    (ht2 : (subInterval inner outer ν c d).length = d - c) :
    (subInterval inner outer ν a d).length = d - a := by
  let P : ℕ → Bool := fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)
  let Q : ℕ → Bool := fun i ↦ decide (c ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ d)
  let R : ℕ → Bool := fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ d)
  let S : ℕ → Bool := fun i ↦ decide (c < b ∧ c ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)
  have hle := filter_length_union_le ν P Q R S
    (fun i hi hp hq ↦ by
      simp only [decide_eq_true_eq, P, Q, S] at hp hq ⊢
      have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi); exact ⟨by omega, hq.1, hp.2⟩)
    (fun i _ hp ↦ by simp only [decide_eq_true_eq, P, R] at hp ⊢; exact ⟨hp.1, hp.2.trans hbd⟩)
    (fun i _ hq ↦ by simp only [decide_eq_true_eq, Q, R] at hq ⊢; exact ⟨hac.trans hq.1, hq.2⟩)
  have hP_eq : ν.filter P = subInterval inner outer ν a b := by
    rw [subInterval_def, ite_eq_left hab]
  have hQ_eq : ν.filter Q = subInterval inner outer ν c d := by
    rw [subInterval_def, ite_eq_left hcd]
  have hR_eq : ν.filter R = subInterval inner outer ν a d := by
    rw [subInterval_def, ite_eq_left (lt_of_lt_of_le hab hbd)]
  have hS_le : (ν.filter S).length ≤ b - c := by
    rcases eq_or_lt_of_le hcb with rfl | hcb'
    · have hnil : ν.filter S = [] := List.filter_eq_nil_iff.mpr fun i _ ↦ by simp [S]
      simp [hnil]
    · have hS_eq : ν.filter S = subInterval inner outer ν c b := by
        rw [subInterval_def, ite_eq_left hcb']; exact List.filter_congr fun i _ ↦ by simp [S, hcb']
      rw [hS_eq]; exact hrep.2 c b hcb'
  rw [hP_eq, hQ_eq, hR_eq, ht1, ht2] at hle; have := hrep.2 a d (lt_of_lt_of_le hab hbd); omega
/-- Every tight interval `[a, b)` for a representable partition lies within
`[0, outer.rowLen 0)`. -/
theorem le_rowLen_zero_of_tight {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {a b : ℕ} (hab : a < b)
    (ht : (subInterval inner outer ν a b).length = b - a) : b ≤ outer.rowLen 0 := by
  by_contra hgt; have hlt : outer.rowLen 0 < b := Nat.lt_of_not_le hgt
  by_cases ha : outer.rowLen 0 ≤ a
  · have hnil : subInterval inner outer ν a b = [] := by
      rw [subInterval_def, ite_eq_left hab, List.filter_eq_nil_iff]
      intro i hi hsat; simp only [decide_eq_true_eq] at hsat
      have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi)
      have := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _); omega
    rw [hnil, List.length_nil] at ht; omega
  · have ha' : a < outer.rowLen 0 := Nat.lt_of_not_le ha
    have heq : subInterval inner outer ν a b = subInterval inner outer ν a (outer.rowLen 0) := by
      rw [subInterval_def, ite_eq_left hab, subInterval_def, ite_eq_left ha']
      refine List.filter_congr fun i _ ↦ ?_
      have hanti := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
      simp [show outer.rowLen (i + 1) ≤ b from hanti.trans hlt.le, hanti]
    have hbd := hrep.2 a (outer.rowLen 0) ha'; rw [← heq, ht] at hbd; omega
theorem length_lt_rowLen_zero_of_isIrreducible {inner outer : YoungDiagram} {ν : List ℕ}
    (hirr : IsIrreducible inner outer ν) (hpos : 0 < outer.rowLen 0) :
    ν.length < outer.rowLen 0 := by
  have heq : subInterval inner outer ν 0 (outer.rowLen 0) = ν := by
    rw [subInterval_def, ite_eq_left hpos]
    exact List.filter_eq_self.mpr fun i _ ↦ by simp [outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)]
  simpa [heq] using hirr.2 0 (outer.rowLen 0) hpos
end SeparatorPartitions

/-! ### Tight Interval Decomposition -/
section TightDecomposition
/-- A sequence of pairwise strictly separated nonempty intervals `[a_1, b_1), ..., [a_r, b_r)`
inside `[0, M)`. -/
@[ext] structure TightDecomp (M : ℕ) where
  /-- The ordered list of tight blocks `(a_k, b_k)` with `a_k < b_k`. -/
  blocks : List (ℕ × ℕ)
  /-- Each block `(a, b)` is nonempty (`a < b`). -/
  nonempty_block : ∀ p ∈ blocks, p.1 < p.2
  /-- Adjacent blocks are separated by at least `1` (`b_k < a_{k+1}`). -/
  ordered : blocks.Pairwise fun p q ↦ p.2 < q.1
  /-- Every block lies within `[0, M)`. -/
  le_bound : ∀ p ∈ blocks, p.2 ≤ M

namespace TightDecomp
variable {M : ℕ}
/-- Left endpoint `b_k` of the `k`-th component (`b_0 = 0`, `b_k = blocks[k - 1].2` for `k ≥ 1`). -/
def compStart (d : TightDecomp M) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k ≤ d.blocks.length then d.blocks[k - 1].2 else 0
/-- Right endpoint `a_{k+1}` of the `k`-th component (`blocks[k].1` for `k < r`, else `M`). -/
def compEnd (d : TightDecomp M) (k : ℕ) : ℕ :=
  if h : k < d.blocks.length then d.blocks[k].1 else M
theorem compStart_def (d : TightDecomp M) (k : ℕ) :
    d.compStart k = if h : 0 < k ∧ k ≤ d.blocks.length then d.blocks[k - 1].2 else 0 := by
  rw [compStart]
theorem compEnd_def (d : TightDecomp M) (k : ℕ) :
    d.compEnd k = if h : k < d.blocks.length then d.blocks[k].1 else M := by rw [compEnd]
@[simp, grind =] theorem compStart_zero (d : TightDecomp M) : d.compStart 0 = 0 := by
  simp [compStart_def]
@[simp, grind =] theorem compStart_succ (d : TightDecomp M) {k : ℕ} (hk : k < d.blocks.length) :
    d.compStart (k + 1) = d.blocks[k].2 := by simp [compStart_def, hk]
@[simp, grind =] theorem compEnd_of_lt (d : TightDecomp M) {k : ℕ} (hk : k < d.blocks.length) :
    d.compEnd k = d.blocks[k].1 := by simp [compEnd_def, hk]
@[simp, grind =] theorem compEnd_length (d : TightDecomp M) : d.compEnd d.blocks.length = M := by
  simp [compEnd_def]
theorem compStart_le_compEnd (d : TightDecomp M) {k : ℕ} (hk : k ≤ d.blocks.length) :
    d.compStart k ≤ d.compEnd k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [compStart_zero]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · rw [compEnd_length, compStart_def, dite_eq_left ⟨hk0, le_rfl⟩]
      exact d.le_bound _ (List.getElem_mem _)
    · rw [compEnd_of_lt d hklt, compStart_def, dite_eq_left ⟨hk0, hk⟩]
      exact le_of_lt ((List.pairwise_iff_getElem.mp d.ordered) (k - 1) k (by omega) hklt (by omega))
theorem compEnd_le_bound (d : TightDecomp M) {k : ℕ} (hk : k ≤ d.blocks.length) :
    d.compEnd k ≤ M := by
  rcases eq_or_lt_of_le hk with rfl | hklt
  · rw [compEnd_length]
  · rw [compEnd_of_lt d hklt]
    exact le_trans (le_of_lt (d.nonempty_block _ (List.getElem_mem hklt)))
      (d.le_bound _ (List.getElem_mem hklt))
theorem compEnd_lt_compStart_succ (d : TightDecomp M) {k : ℕ} (hk : k < d.blocks.length) :
    d.compEnd k < d.compStart (k + 1) := by
  rw [compEnd_of_lt d hk, compStart_succ d hk]; exact d.nonempty_block _ (List.getElem_mem hk)
/-- The union `⋃ k ≤ r, [b_k, a_{k+1})` of the irreducible component intervals. -/
def compUnion (d : TightDecomp M) : Set ℕ :=
  ⋃ k ∈ Set.Iic d.blocks.length, Set.Ico (d.compStart k) (d.compEnd k)
theorem compUnion_def (d : TightDecomp M) :
    d.compUnion = ⋃ k ∈ Set.Iic d.blocks.length, Set.Ico (d.compStart k) (d.compEnd k) := by
  rw [compUnion]
@[simp, grind =] theorem mem_compUnion (d : TightDecomp M) {x : ℕ} :
    x ∈ d.compUnion ↔ ∃ k ≤ d.blocks.length, d.compStart k ≤ x ∧ x < d.compEnd k := by
  rw [compUnion_def, Set.mem_iUnion₂]
  exact ⟨fun ⟨k, hk, h1, h2⟩ ↦ ⟨k, hk, h1, h2⟩, fun ⟨k, hk, h1, h2⟩ ↦ ⟨k, hk, h1, h2⟩⟩
/-- The union `⋃ p ∈ blocks, [p.1, p.2)` of the tight blocks. -/
def blockUnion (d : TightDecomp M) : Set ℕ := ⋃ p ∈ d.blocks, Set.Ico p.1 p.2
theorem blockUnion_def (d : TightDecomp M) :
    d.blockUnion = ⋃ p ∈ d.blocks, Set.Ico p.1 p.2 := by rw [blockUnion]
@[simp, grind =] theorem mem_blockUnion (d : TightDecomp M) {x : ℕ} :
    x ∈ d.blockUnion ↔ ∃ p ∈ d.blocks, p.1 ≤ x ∧ x < p.2 := by
  rw [blockUnion_def, Set.mem_iUnion₂]
  exact ⟨fun ⟨p, hp, h1, h2⟩ ↦ ⟨p, hp, h1, h2⟩, fun ⟨p, hp, h1, h2⟩ ↦ ⟨p, hp, h1, h2⟩⟩
private lemma compEnd_lt_compStart_of_lt (d : TightDecomp M) {k₁ k₂ : ℕ} (h12 : k₁ < k₂)
    (hk2 : k₂ ≤ d.blocks.length) : d.compEnd k₁ < d.compStart k₂ := by
  have hk1 : k₁ < d.blocks.length := lt_of_lt_of_le h12 hk2
  have h1 := d.compEnd_lt_compStart_succ hk1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with rfl | hlt
  · exact h1
  · rw [compStart_succ d hk1] at h1; rw [compStart_def, dite_eq_left ⟨by omega, hk2⟩]
    have hord := (List.pairwise_iff_getElem.mp d.ordered) k₁ (k₂ - 1) hk1 (by omega) (by omega)
    exact lt_trans h1 (lt_trans hord (d.nonempty_block _ (List.getElem_mem _)))
theorem disjoint_compUnion_blockUnion (d : TightDecomp M) : Disjoint d.compUnion d.blockUnion := by
  rw [Set.disjoint_left]; intro x hxc hxb; rw [mem_compUnion] at hxc; rw [mem_blockUnion] at hxb
  obtain ⟨k, hk, hxk1, hxk2⟩ := hxc; obtain ⟨p, hp, hxp1, hxp2⟩ := hxb
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · have := d.compEnd_lt_compStart_of_lt hkm hm.le
    have := d.compStart_le_compEnd hm.le; rw [compEnd_of_lt d hm] at this; omega
  · rw [compEnd_of_lt d hm] at hxk2; omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmk) with h_eq | hlt
    · rw [← h_eq, compStart_succ d hm] at hxk1; omega
    · have h1 := d.compEnd_lt_compStart_of_lt hlt hk
      have h2 := d.compStart_le_compEnd (k := m + 1) hm
      rw [compStart_succ d hm] at h2; have h_eq : m.succ = m + 1 := rfl; rw [h_eq] at h1; omega
theorem compUnion_union_blockUnion (d : TightDecomp M) :
    d.compUnion ∪ d.blockUnion = Set.Ico 0 M := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with hxc | hxb
    · rw [mem_compUnion] at hxc; obtain ⟨k, hk, _, hxk2⟩ := hxc
      exact ⟨Nat.zero_le _, lt_of_lt_of_le hxk2 (d.compEnd_le_bound hk)⟩
    · rw [mem_blockUnion] at hxb; obtain ⟨p, hp, _, hxp2⟩ := hxb
      exact ⟨Nat.zero_le _, lt_of_lt_of_le hxp2 (d.le_bound p hp)⟩
  · rw [Set.mem_Ico] at hx; by_cases hxb : x ∈ d.blockUnion
    · exact Or.inr hxb
    refine Or.inl ?_; rw [mem_blockUnion] at hxb; push Not at hxb
    let ks := (Finset.range (d.blocks.length + 1)).filter fun k ↦ x < d.compEnd k
    have hks : ks.Nonempty := ⟨d.blocks.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simpa [compEnd_length] using hx.2⟩⟩
    let k := ks.min' hks; have hkm := Finset.mem_filter.mp (ks.min'_mem hks)
    have hk : k ≤ d.blocks.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm.1)
    refine (mem_compUnion d).mpr ⟨k, hk, ?_, hkm.2⟩
    by_cases hk0 : k = 0
    · rw [hk0, compStart_zero]; exact Nat.zero_le _
    · have hnot : k - 1 ∉ ks := fun hm ↦ Nat.not_lt_of_ge (Finset.min'_le ks _ hm) (by omega)
      have hkm1 : k - 1 < d.blocks.length := by omega
      simp only [ks, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
      have hle := hnot (by omega); rw [compEnd_of_lt d hkm1] at hle
      rw [compStart_def, dite_eq_left ⟨Nat.pos_of_ne_zero hk0, hk⟩]
      exact hxb d.blocks[k - 1] (List.getElem_mem hkm1) hle
theorem compUnion_subset_iff_blockUnion_subset {d₁ d₂ : TightDecomp M} :
    d₁.compUnion ⊆ d₂.compUnion ↔ d₂.blockUnion ⊆ d₁.blockUnion := by
  have h1 := d₁.compUnion_union_blockUnion; have h2 := d₂.compUnion_union_blockUnion
  have hd1 := d₁.disjoint_compUnion_blockUnion; have hd2 := d₂.disjoint_compUnion_blockUnion
  constructor
  · intro hsub x hx2; rcases (h1 ▸ h2 ▸ Set.mem_union_right _ hx2) with hx1 | hx1
    · exact absurd (hsub hx1) fun hm ↦ Set.disjoint_left.mp hd2 hm hx2
    · exact hx1
  · intro hsub x hx1; rcases (h2 ▸ h1 ▸ Set.mem_union_left _ hx1) with hx2 | hx2
    · exact hx2
    · exact absurd (hsub hx2) (Set.disjoint_left.mp hd1 hx1)
private lemma blocks_eq_of_blockUnion_eq :
    ∀ {bs₁ bs₂ : List (ℕ × ℕ)},
      (∀ p ∈ bs₁, p.1 < p.2) → bs₁.Pairwise (fun p q ↦ p.2 < q.1) →
      (∀ p ∈ bs₂, p.1 < p.2) → bs₂.Pairwise (fun p q ↦ p.2 < q.1) →
      (⋃ p ∈ bs₁, Set.Ico p.1 p.2) = (⋃ p ∈ bs₂, Set.Ico p.1 p.2) → bs₁ = bs₂
  | [], [], _, _, _, _, _ => rfl
  | [], p :: bs, _, _, hne2, _, heq => by
    have hp : p.1 ∈ ⋃ q ∈ (p :: bs), Set.Ico q.1 q.2 :=
      Set.mem_iUnion₂.mpr ⟨p, List.mem_cons_self, le_rfl, hne2 p List.mem_cons_self⟩
    rw [← heq] at hp; simp at hp
  | p :: bs, [], hne1, _, _, _, heq => by
    have hp : p.1 ∈ ⋃ q ∈ (p :: bs), Set.Ico q.1 q.2 :=
      Set.mem_iUnion₂.mpr ⟨p, List.mem_cons_self, le_rfl, hne1 p List.mem_cons_self⟩
    rw [heq] at hp; simp at hp
  | p₁ :: bs₁, p₂ :: bs₂, hne1, ho1, hne2, ho2, heq => by
    rw [List.pairwise_cons] at ho1 ho2
    have hmin : ∀ {a : ℕ × ℕ} {as : List (ℕ × ℕ)} {b : ℕ × ℕ} {bs : List (ℕ × ℕ)},
        (∀ q ∈ a :: as, q.1 < q.2) → (∀ q ∈ as, a.2 < q.1) →
        (∀ q ∈ b :: bs, q.1 < q.2) → (∀ q ∈ bs, b.2 < q.1) →
        (⋃ q ∈ a :: as, Set.Ico q.1 q.2) = (⋃ q ∈ b :: bs, Set.Ico q.1 q.2) →
        b.1 ≤ a.1 ∧ ¬ a.2 < b.2 := fun {a as b bs} ha hao hb hbo heq' ↦ by
      have ha_in : a.1 ∈ ⋃ q ∈ b :: bs, Set.Ico q.1 q.2 :=
        heq' ▸ Set.mem_iUnion₂.mpr ⟨a, List.mem_cons_self, le_rfl, ha a List.mem_cons_self⟩
      simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, List.mem_cons] at ha_in
      have hba : b.1 ≤ a.1 := by
        rcases ha_in with ⟨q, rfl | hq, hq1, _⟩; · exact hq1
        exact le_trans (le_of_lt (hb _ List.mem_cons_self)) (le_trans (le_of_lt (hbo q hq)) hq1)
      refine ⟨hba, fun hlt ↦ ?_⟩
      have hm : a.2 ∈ ⋃ q ∈ a :: as, Set.Ico q.1 q.2 := heq'.symm ▸ Set.mem_iUnion₂.mpr
        ⟨b, List.mem_cons_self, hba.trans (le_of_lt (ha _ List.mem_cons_self)), hlt⟩
      simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, List.mem_cons] at hm
      rcases hm with ⟨q, rfl | hq, hq1, _⟩; · omega
      · exact absurd hq1 (not_le_of_gt (hao q hq))
    have h12 := hmin hne1 ho1.1 hne2 ho2.1 heq; have h21 := hmin hne2 ho2.1 hne1 ho1.1 heq.symm
    have hp_eq : p₁ = p₂ := Prod.ext (le_antisymm h21.1 h12.1) (by omega); subst hp_eq
    have htail_iff : ∀ {bs : List (ℕ × ℕ)}, (∀ q ∈ bs, p₁.2 < q.1) → ∀ x,
        (x ∈ ⋃ q ∈ bs, Set.Ico q.1 q.2) ↔
          (p₁.2 < x ∧ x ∈ ⋃ q ∈ p₁ :: bs, Set.Ico q.1 q.2) := fun {bs} hbs x ↦ by
      simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop, List.mem_cons]
      refine ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨lt_of_lt_of_le (hbs q hq) h1, ⟨q, Or.inr hq, h1, h2⟩⟩,
        fun ⟨hgt, ⟨q, hq, h1, h2⟩⟩ ↦ ?_⟩
      rcases hq with rfl | hq; · omega
      · exact ⟨q, hq, h1, h2⟩
    have heq_tail : (⋃ q ∈ bs₁, Set.Ico q.1 q.2) = (⋃ q ∈ bs₂, Set.Ico q.1 q.2) := by
      ext x; rw [htail_iff ho1.1, htail_iff ho2.1, heq]
    congr 1; exact blocks_eq_of_blockUnion_eq (fun q hq ↦ hne1 q (List.mem_cons_of_mem _ hq)) ho1.2
      (fun q hq ↦ hne2 q (List.mem_cons_of_mem _ hq)) ho2.2 heq_tail
theorem eq_of_blockUnion_eq {d₁ d₂ : TightDecomp M} (h : d₁.blockUnion = d₂.blockUnion) :
    d₁ = d₂ :=
  TightDecomp.ext (blocks_eq_of_blockUnion_eq d₁.nonempty_block d₁.ordered d₂.nonempty_block
    d₂.ordered h)
end TightDecomp

private def tightUnionFinset (inner outer : YoungDiagram) (ν : List ℕ) : Finset ℕ :=
  (Finset.range (outer.rowLen 0)).filter fun x ↦
    ∃ a ≤ x, ∃ b ≤ outer.rowLen 0, x < b ∧ (subInterval inner outer ν a b).length = b - a
private lemma mem_tightUnionFinset {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {x : ℕ} :
    x ∈ tightUnionFinset inner outer ν ↔
      ∃ a b : ℕ, a ≤ x ∧ x < b ∧ (subInterval inner outer ν a b).length = b - a := by
  simp only [tightUnionFinset, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, a, ha, b, _, hxb, ht⟩ ↦ ⟨a, b, ha, hxb, ht⟩, fun ⟨a, b, ha, hxb, ht⟩ ↦ ?_⟩
  have hb := le_rowLen_zero_of_tight hrep (lt_of_le_of_lt ha hxb) ht
  exact ⟨lt_of_lt_of_le hxb hb, a, ha, b, hb, hxb, ht⟩
private lemma gapSet_nonempty {S : Finset ℕ} (h : S.Nonempty) :
    ((Finset.Ioc (S.min' h) (S.max' h + 1)).filter (· ∉ S)).Nonempty :=
  ⟨S.max' h + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le (Finset.min'_le _ _ (S.max'_mem h)), le_rfl⟩,
     fun hm ↦ Nat.not_succ_le_self _ (Finset.le_max' S _ hm)⟩⟩
private def maximalIntervals (S : Finset ℕ) : List (ℕ × ℕ) :=
  if h : S.Nonempty then
    let a := S.min' h
    let b := ((Finset.Ioc a (S.max' h + 1)).filter (· ∉ S)).min' (gapSet_nonempty h)
    have _hcard : (S.filter (b < ·)).card < S.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hba := (Finset.mem_filter.mp (by rw [heq]; exact Finset.min'_mem S h :
        a ∈ S.filter (b < ·))).2
      have hba' : a < b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp
        (Finset.min'_mem _ (gapSet_nonempty h))).1).1
      omega
    (a, b) :: maximalIntervals (S.filter (b < ·))
  else []
termination_by S.card
private lemma maximalIntervals_spec (M : ℕ) (S : Finset ℕ) (hSM : ∀ x ∈ S, x < M) :
    (∀ p ∈ maximalIntervals S, p.1 < p.2) ∧
    (maximalIntervals S).Pairwise (fun p q ↦ p.2 < q.1) ∧
    (∀ p ∈ maximalIntervals S, p.2 ≤ M) ∧
    (∀ x, x ∈ S ↔ ∃ p ∈ maximalIntervals S, p.1 ≤ x ∧ x < p.2) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h; let B := (Finset.Ioc a (S.max' h + 1)).filter (· ∉ S)
      let b := B.min' (gapSet_nonempty h)
      have hb_mem := Finset.mem_filter.mp (Finset.min'_mem B (gapSet_nonempty h))
      have hab : a < b := (Finset.mem_Ioc.mp hb_mem.1).1
      have hbM : b ≤ M := by
        have := hSM (S.max' h) (S.max'_mem h); have := (Finset.mem_Ioc.mp hb_mem.1).2; omega
      have hIco_S : ∀ y, a ≤ y → y < b → y ∈ S := fun y hay hyb ↦ by
        rcases eq_or_lt_of_le hay with rfl | hay'; · exact Finset.min'_mem S h
        by_contra hyS; have hle := (Finset.mem_Ioc.mp hb_mem.1).2
        exact Nat.not_lt_of_ge (Finset.min'_le B y (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hay', (le_of_lt hyb).trans hle⟩, hyS⟩)) hyb
      have hcard' : (S.filter (b < ·)).card < n := by
        rw [← hn]; refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro heq; have := (Finset.mem_filter.mp (by rw [heq]; exact Finset.min'_mem S h :
          a ∈ S.filter (b < ·))).2; omega
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (S.filter (b < ·)).card hcard' (S.filter (b < ·))
        (fun x hx ↦ hSM x (Finset.mem_filter.mp hx).1) rfl
      have hm_eq : maximalIntervals S = (a, b) :: maximalIntervals (S.filter (b < ·)) := by
        conv_lhs => rw [maximalIntervals]
        exact dite_eq_left h
      rw [hm_eq]
      refine ⟨fun p hp ↦ ?_, List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, ih2⟩, fun p hp ↦ ?_,
        fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hp with rfl | hp'; exacts [hab, ih1 p hp']
      · exact (Finset.mem_filter.mp ((ih4 q.1).mpr ⟨q, hq, le_rfl, ih1 q hq⟩)).2
      · rcases List.mem_cons.mp hp with rfl | hp'; exacts [hbM, ih3 p hp']
      · have hax : a ≤ x := Finset.min'_le S x hx; by_cases hxb : x < b
        · exact ⟨(a, b), List.mem_cons_self, hax, hxb⟩
        · have hxb' : b < x := lt_of_le_of_ne (Nat.le_of_not_lt hxb) fun heq ↦ by
            have hnot : b ∉ S := hb_mem.2; rw [heq] at hnot; exact hnot hx
          obtain ⟨q, hq, hq1, hq2⟩ := (ih4 x).mp (Finset.mem_filter.mpr ⟨hx, hxb'⟩)
          exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
      · rintro ⟨q, hq, hq1, hq2⟩; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hIco_S x hq1 hq2
        · exact (Finset.mem_filter.mp ((ih4 x).mpr ⟨q, hq', hq1, hq2⟩)).1
    · have hm_eq : maximalIntervals S = [] := by
        conv_lhs => rw [maximalIntervals]
        exact dite_eq_right h
      rw [hm_eq]; simp [Finset.not_nonempty_iff_eq_empty.mp h]
/-- The canonical maximal tight decomposition associated to `(inner, outer, ν)`. -/
def tightDecomp (inner outer : YoungDiagram) (ν : List ℕ) : TightDecomp (outer.rowLen 0) :=
  let S := tightUnionFinset inner outer ν
  have hSM : ∀ x ∈ S, x < outer.rowLen 0 := fun _ hx ↦
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hspec := maximalIntervals_spec (outer.rowLen 0) S hSM
  { blocks := maximalIntervals S, nonempty_block := hspec.1,
    ordered := hspec.2.1, le_bound := hspec.2.2.1 }
private lemma tightDecomp_blocks_eq (inner outer : YoungDiagram) (ν : List ℕ) :
    (tightDecomp inner outer ν).blocks = maximalIntervals (tightUnionFinset inner outer ν) := by
  unfold tightDecomp; rfl
private lemma mem_blockUnion_tightDecomp_iff {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {x : ℕ} :
    x ∈ (tightDecomp inner outer ν).blockUnion ↔
      ∃ a b : ℕ, a ≤ x ∧ x < b ∧ (subInterval inner outer ν a b).length = b - a := by
  have hSM : ∀ y ∈ tightUnionFinset inner outer ν, y < outer.rowLen 0 := fun _ hy ↦
    Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have hspec := maximalIntervals_spec (outer.rowLen 0) (tightUnionFinset inner outer ν) hSM
  rw [TightDecomp.mem_blockUnion, ← mem_tightUnionFinset hrep, tightDecomp_blocks_eq]
  exact (hspec.2.2.2 x).symm
private lemma notMem_blockUnion_endpoints {M : ℕ} (d : TightDecomp M) {a b : ℕ}
    (hp : (a, b) ∈ d.blocks) : (0 < a → a - 1 ∉ d.blockUnion) ∧ b ∉ d.blockUnion := by
  obtain ⟨i, hi, heq_i⟩ := List.mem_iff_getElem.mp hp
  have hord := List.pairwise_iff_getElem.mp d.ordered
  refine ⟨fun ha0 hm ↦ ?_, fun hm ↦ ?_⟩ <;>
  · rw [TightDecomp.mem_blockUnion] at hm; obtain ⟨q, hq, hq1, hq2⟩ := hm
    obtain ⟨j, hj, heq_j⟩ := List.mem_iff_getElem.mp hq
    rcases lt_trichotomy j i with hji | rfl | hij
    · have := hord j i hj hi hji; have := d.nonempty_block (a, b) hp; rw [heq_i, heq_j] at *; omega
    · have hq_eq : q = (a, b) := heq_j.symm.trans heq_i; rw [hq_eq] at hq1 hq2; omega
    · have := hord i j hi hj hij; have := d.nonempty_block (a, b) hp; rw [heq_i, heq_j] at *; omega
theorem tightDecomp_blocks_tight {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) :
    ∀ p ∈ (tightDecomp inner outer ν).blocks,
      (subInterval inner outer ν p.1 p.2).length = p.2 - p.1 := by
  rintro ⟨a, b⟩ hp; let d := tightDecomp inner outer ν
  have hab : a < b := d.nonempty_block (a, b) hp
  obtain ⟨ha_not, hb_not⟩ := notMem_blockUnion_endpoints d hp
  have hbound : ∀ x c e : ℕ, a ≤ x → x < b → c ≤ x → x < e →
      (subInterval inner outer ν c e).length = e - c → a ≤ c ∧ e ≤ b := fun x c e _ _ _ _ hte ↦ by
    have hsub : ∀ y, c ≤ y → y < e → y ∈ d.blockUnion := fun y hcy hye ↦
      (mem_blockUnion_tightDecomp_iff hrep).mpr ⟨c, e, hcy, hye, hte⟩
    exact ⟨by by_contra hlt; exact ha_not (by omega) (hsub (a - 1) (by omega) (by omega)),
      by by_contra hlt; exact hb_not (hsub b (by omega) (by omega))⟩
  have ha_in : a ∈ d.blockUnion := (TightDecomp.mem_blockUnion d).mpr ⟨(a, b), hp, le_rfl, hab⟩
  obtain ⟨c₀, e₀, hc0, he0, ht0⟩ := (mem_blockUnion_tightDecomp_iff hrep).mp ha_in
  obtain ⟨hac0, heb0⟩ := hbound a c₀ e₀ le_rfl hab hc0 he0 ht0
  have hc0_eq : c₀ = a := le_antisymm hc0 hac0; rw [hc0_eq] at ht0
  let Bt := (Finset.Ioc a b).filter fun e ↦ (subInterval inner outer ν a e).length = e - a
  have he0_in : e₀ ∈ Bt := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he0, heb0⟩, ht0⟩
  let b' := Bt.max' ⟨e₀, he0_in⟩; have hb'_mem := Finset.mem_filter.mp (Bt.max'_mem ⟨e₀, he0_in⟩)
  have hab' : a < b' := (Finset.mem_Ioc.mp hb'_mem.1).1
  have hb'b : b' ≤ b := (Finset.mem_Ioc.mp hb'_mem.1).2
  rcases eq_or_lt_of_le hb'b with hb'_eq | hb'_lt
  · change (subInterval inner outer ν a b).length = b - a
    rw [← hb'_eq]; exact hb'_mem.2
  have hb'_in : b' ∈ d.blockUnion :=
    (TightDecomp.mem_blockUnion d).mpr ⟨(a, b), hp, le_of_lt hab', hb'_lt⟩
  obtain ⟨c, e, hc, he, hte⟩ := (mem_blockUnion_tightDecomp_iff hrep).mp hb'_in
  obtain ⟨hac, heb⟩ := hbound b' c e (le_of_lt hab') hb'_lt hc he hte
  have htae := subInterval_length_union_eq hrep hac hc (le_of_lt he) hab'
    (lt_of_le_of_lt hc he) hb'_mem.2 hte
  have := Finset.le_max' Bt e
    (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans hab' he, heb⟩, htae⟩)
  omega
theorem Ico_subset_tightDecomp_blockUnion {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {c d : ℕ}
    (ht : (subInterval inner outer ν c d).length = d - c) :
    Set.Ico c d ⊆ (tightDecomp inner outer ν).blockUnion := fun _ hx ↦
  (mem_blockUnion_tightDecomp_iff hrep).mpr ⟨c, d, (Set.mem_Ico.mp hx).1, (Set.mem_Ico.mp hx).2, ht⟩
theorem tightDecomp_compUnion_minimal {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (d' : TightDecomp (outer.rowLen 0))
    (hd' : ∀ p ∈ d'.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) :
    (tightDecomp inner outer ν).compUnion ⊆ d'.compUnion := by
  rw [TightDecomp.compUnion_subset_iff_blockUnion_subset]; intro x hx
  obtain ⟨p, hp, hpx1, hpx2⟩ := (TightDecomp.mem_blockUnion d').mp hx
  exact Ico_subset_tightDecomp_blockUnion hrep (hd' p hp) (Set.mem_Ico.mpr ⟨hpx1, hpx2⟩)
/-- Existence and uniqueness of the minimal tight interval decomposition for a representable
separator partition `ν`. -/
theorem existsUnique_tightDecomp {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) :
    ∃! d : TightDecomp (outer.rowLen 0),
      (∀ p ∈ d.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) ∧
      (∀ d' : TightDecomp (outer.rowLen 0),
        (∀ p ∈ d'.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) →
        d.compUnion ⊆ d'.compUnion) := by
  refine ⟨tightDecomp inner outer ν,
    ⟨tightDecomp_blocks_tight hrep, tightDecomp_compUnion_minimal hrep⟩, fun d' ⟨hd't, hd'm⟩ ↦ ?_⟩
  exact TightDecomp.eq_of_blockUnion_eq (Set.Subset.antisymm
    (TightDecomp.compUnion_subset_iff_blockUnion_subset.mp
      (tightDecomp_compUnion_minimal hrep d' hd't))
    (TightDecomp.compUnion_subset_iff_blockUnion_subset.mp
      (hd'm (tightDecomp inner outer ν) (tightDecomp_blocks_tight hrep))))
theorem tightDecomp_eq_of_minimal {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (d : TightDecomp (outer.rowLen 0))
    (hdt : ∀ p ∈ d.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1)
    (hdm : ∀ d' : TightDecomp (outer.rowLen 0),
      (∀ p ∈ d'.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) →
      d.compUnion ⊆ d'.compUnion) : d = tightDecomp inner outer ν :=
  (existsUnique_tightDecomp hrep).unique ⟨hdt, hdm⟩
    ⟨tightDecomp_blocks_tight hrep, tightDecomp_compUnion_minimal hrep⟩
/-- Alternating concatenation of component intersections and tight blocks along `d`. -/
def decompConcat (inner outer : YoungDiagram) (ν : List ℕ)
    (d : TightDecomp (outer.rowLen 0)) : List ℕ :=
  ((List.finRange d.blocks.length).flatMap fun k : Fin d.blocks.length ↦
      intersectInterval inner outer ν (d.compStart k.val) (d.compEnd k.val) ++
        subInterval inner outer ν (d.compEnd k.val) (d.compStart (k.val + 1))) ++
    intersectInterval inner outer ν (d.compStart d.blocks.length) (d.compEnd d.blocks.length)
theorem decompConcat_def (inner outer : YoungDiagram) (ν : List ℕ)
    (d : TightDecomp (outer.rowLen 0)) :
    decompConcat inner outer ν d =
      ((List.finRange d.blocks.length).flatMap fun k : Fin d.blocks.length ↦
          intersectInterval inner outer ν (d.compStart k.val) (d.compEnd k.val) ++
            subInterval inner outer ν (d.compEnd k.val) (d.compStart (k.val + 1))) ++
        intersectInterval inner outer ν (d.compStart d.blocks.length)
          (d.compEnd d.blocks.length) := by rw [decompConcat]
private def decompConcatFrom (inner outer : YoungDiagram) (ν : List ℕ) (M start : ℕ) :
    List (ℕ × ℕ) → List ℕ
  | [] => intersectInterval inner outer ν start M
  | (a, b) :: bs => intersectInterval inner outer ν start a ++
      subInterval inner outer ν a b ++ decompConcatFrom inner outer ν M b bs
private lemma decompConcat_eq_from (inner outer : YoungDiagram) (ν : List ℕ)
    (d : TightDecomp (outer.rowLen 0)) :
    decompConcat inner outer ν d = decompConcatFrom inner outer ν (outer.rowLen 0) 0 d.blocks := by
  have hgen : ∀ (bs : List (ℕ × ℕ)) (f g : ℕ → ℕ) (start : ℕ), f 0 = start →
      (∀ k, k < bs.length → f (k + 1) = (bs.getD k (0, 0)).2) →
      (∀ k, k < bs.length → g k = (bs.getD k (0, 0)).1) → g bs.length = outer.rowLen 0 →
      ((List.finRange bs.length).flatMap fun k : Fin bs.length ↦
        intersectInterval inner outer ν (f k.val) (g k.val) ++
          subInterval inner outer ν (g k.val) (f (k.val + 1))) ++
        intersectInterval inner outer ν (f bs.length) (g bs.length) =
      decompConcatFrom inner outer ν (outer.rowLen 0) start bs := fun bs ↦ by
    induction bs with
    | nil => intro f g start hf0 _ _ hg0
             rw [List.length_nil, List.finRange_zero, List.flatMap_nil, List.nil_append, hf0]
             rw [List.length_nil] at hg0; rw [hg0]; rfl
    | cons p bs ih =>
      rcases p with ⟨a, b⟩; intro f g start hf0 hf1 hg1 hgl
      rw [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.append_assoc]
      have hih := ih (fun k ↦ f (k + 1)) (fun k ↦ g (k + 1)) b
        (by simpa using hf1 0 (Nat.zero_lt_succ _))
        (fun k hk ↦ by simpa using hf1 (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk ↦ by simpa using hg1 (k + 1) (Nat.succ_lt_succ hk)) hgl
      have hf_0 : f 0 = start := hf0
      have hg_0 : g 0 = a := by simpa using hg1 0 (Nat.zero_lt_succ _)
      have hf_1 : f 1 = b := by simpa using hf1 0 (Nat.zero_lt_succ _)
      simp only [Fin.val_zero, Fin.val_succ, hf_0, hg_0, hf_1] at hih ⊢
      change (intersectInterval inner outer ν start a ++ subInterval inner outer ν a b) ++
          (List.flatMap (fun x : Fin bs.length ↦
            intersectInterval inner outer ν (f (x.val + 1)) (g (x.val + 1)) ++
              subInterval inner outer ν (g (x.val + 1)) (f (x.val + 1 + 1)))
            (List.finRange bs.length) ++
            intersectInterval inner outer ν (f (bs.length + 1)) (g (bs.length + 1))) = _
      rw [hih, decompConcatFrom, List.append_assoc]
  rw [decompConcat_def]; exact hgen d.blocks d.compStart d.compEnd 0 d.compStart_zero
    (fun k hk ↦ by rw [d.compStart_succ hk, List.getD_eq_getElem _ _ hk])
    (fun k hk ↦ by rw [d.compEnd_of_lt hk, List.getD_eq_getElem _ _ hk]) d.compEnd_length
private lemma eq_append_filter_three {α : Type*} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    (p₁ p₂ p₃ : α → Bool)
    (h123 : ∀ x ∈ l, (p₁ x = true ∧ p₂ x = false ∧ p₃ x = false) ∨
      (p₁ x = false ∧ p₂ x = true ∧ p₃ x = false) ∨ (p₁ x = false ∧ p₂ x = false ∧ p₃ x = true))
    (hm21 : ∀ a b, R a b → p₂ a = true → p₁ b = false)
    (hm31 : ∀ a b, R a b → p₃ a = true → p₁ b = false)
    (hm32 : ∀ a b, R a b → p₃ a = true → p₂ b = false) :
    l = l.filter p₁ ++ l.filter p₂ ++ l.filter p₃ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have ih' := ih hl.2 (fun y hy ↦ h123 y (List.mem_cons_of_mem a hy))
    rcases h123 a List.mem_cons_self with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [List.filter_cons_of_pos h1, List.filter_cons_of_neg (by simp [h2]),
        List.filter_cons_of_neg (by simp [h3]), List.cons_append, List.cons_append]
      exact congrArg (a :: ·) ih'
    · have hf1 : t.filter p₁ = [] := List.filter_eq_nil_iff.mpr fun b hb hpb ↦
        Bool.noConfusion (hpb.symm.trans (hm21 a b (hl.1 b hb) h2))
      rw [List.filter_cons_of_neg (by simp [h1]), hf1, List.nil_append,
        List.filter_cons_of_pos h2, List.filter_cons_of_neg (by simp [h3]), List.cons_append]
      conv_lhs => rw [ih']; simp [hf1]
    · have hf1 : t.filter p₁ = [] := List.filter_eq_nil_iff.mpr fun b hb hpb ↦
        Bool.noConfusion (hpb.symm.trans (hm31 a b (hl.1 b hb) h3))
      have hf2 : t.filter p₂ = [] := List.filter_eq_nil_iff.mpr fun b hb hpb ↦
        Bool.noConfusion (hpb.symm.trans (hm32 a b (hl.1 b hb) h3))
      rw [List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_neg (by simp [h2]),
        List.filter_cons_of_pos h3, hf1, hf2, List.nil_append, List.nil_append]
      conv_lhs => rw [ih']; simp [hf1, hf2]
private lemma tightBlock_exists_mem {inner outer : YoungDiagram} {ν : List ℕ} {a b : ℕ}
    (hab : a < b) (ht : (subInterval inner outer ν a b).length = b - a) :
    ∃ i₀ ∈ ν, a ≤ inner.rowLen i₀ ∧ outer.rowLen (i₀ + 1) ≤ b := by
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega :
    0 < (subInterval inner outer ν a b).length))
  obtain ⟨_, hi₀ν, h1, h2⟩ := mem_subInterval_iff.mp hi₀; exact ⟨i₀, hi₀ν, h1, h2⟩
theorem decompConcat_eq_of_blocks_tight {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (d : TightDecomp (outer.rowLen 0))
    (hd : ∀ p ∈ d.blocks, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) :
    ν = decompConcat inner outer ν d := by
  rw [decompConcat_eq_from]
  have hrec : ∀ (bs : List (ℕ × ℕ)) (start : ℕ), start ≤ outer.rowLen 0 →
      (∀ p ∈ bs, p.1 < p.2) → bs.Pairwise (fun p q ↦ p.2 < q.1) →
      (∀ p ∈ bs, p.2 ≤ outer.rowLen 0) → (∀ p ∈ bs, start ≤ p.1 ∧ (start = 0 ∨ start < p.1)) →
      (∀ p ∈ bs, (subInterval inner outer ν p.1 p.2).length = p.2 - p.1) →
      ν.filter (fun i ↦ decide (start < outer.rowLen (i + 1))) =
        decompConcatFrom inner outer ν (outer.rowLen 0) start bs := fun bs ↦ by
    induction bs with
    | nil =>
      intro start hle _ _ _ _ _; rw [decompConcatFrom, intersectInterval_def]; split_ifs with hlt
      · exact List.filter_congr fun i hi ↦ by
          have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi)
          have := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
          simp [show inner.rowLen i < outer.rowLen 0 by omega]
      · exact List.filter_eq_nil_iff.mpr fun i _ hsat ↦ by
          have := outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
          simp only [decide_eq_true_eq] at hsat; omega
    | cons p bs ih =>
      rcases p with ⟨a, b⟩; intro start hle hne hpw hbd hst ht; rw [List.pairwise_cons] at hpw
      have hab : a < b := hne (a, b) List.mem_cons_self
      have hbM : b ≤ outer.rowLen 0 := hbd (a, b) List.mem_cons_self
      have hsta := hst (a, b) List.mem_cons_self
      obtain ⟨i₀, _, hi01, hi02⟩ := tightBlock_exists_mem hab (ht (a, b) List.mem_cons_self)
      have hnostr : ∀ i, ¬ (inner.rowLen i < a ∧ b < outer.rowLen (i + 1)) := fun i ⟨hL, hR⟩ ↦ by
        rcases le_total i i₀ with hle' | hle'
        · have := (rowSupport_endpoints_anti inner outer hle').1; omega
        · have := (rowSupport_endpoints_anti inner outer hle').2; omega
      let ν_s := ν.filter (fun i ↦ decide (start < outer.rowLen (i + 1)))
      let p₁ : ℕ → Bool := fun i ↦ decide (inner.rowLen i < a)
      let p₂ : ℕ → Bool := fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)
      let p₃ : ℕ → Bool := fun i ↦ decide (b < outer.rowLen (i + 1))
      have hsplit := eq_append_filter_three
        (hrep.1.1.sublist (List.filter_sublist : List.Sublist ν_s ν)) p₁ p₂ p₃
        (fun i _ ↦ by
          have := hnostr i
          by_cases c1 : inner.rowLen i < a <;> by_cases c2 : outer.rowLen (i + 1) ≤ b <;>
            simp [p₁, p₂, p₃, c1, c2] <;> omega)
        (fun i₁ i₂ hge h2 ↦ by
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, p₂, p₁] at h2 ⊢
          have := (rowSupport_endpoints_anti inner outer hge).1; omega)
        (fun i₁ i₂ hge h3 ↦ by
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, p₃, p₁] at h3 ⊢
          have := (rowSupport_endpoints_anti inner outer hge).2
          have := hnostr i₂; omega)
        (fun i₁ i₂ hge h3 ↦ by
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, p₃, p₂] at h3 ⊢
          have := (rowSupport_endpoints_anti inner outer hge).2; omega)
      have hp1_eq : ν_s.filter p₁ = intersectInterval inner outer ν start a := by
        dsimp only [ν_s]; rw [List.filter_filter, intersectInterval_def]; split_ifs with hlt
        · exact List.filter_congr fun i _ ↦ Bool.eq_iff_iff.mpr
            (by simp only [p₁, Bool.and_eq_true, decide_eq_true_eq])
        · exact List.filter_eq_nil_iff.mpr fun i _ hsat ↦ by
            simp only [p₁, Bool.and_eq_true, decide_eq_true_eq] at hsat; omega
      have hp2_eq : ν_s.filter p₂ = subInterval inner outer ν a b := by
        dsimp only [ν_s]; rw [List.filter_filter, subInterval_def, ite_eq_left hab]
        exact List.filter_congr fun i hi ↦ Bool.eq_iff_iff.mpr (by
          have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi)
          simp only [p₂, Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hp3_eq : ν_s.filter p₃ = ν.filter (fun i ↦ decide (b < outer.rowLen (i + 1))) := by
        dsimp only [ν_s]; rw [List.filter_filter]
        exact List.filter_congr fun i _ ↦ Bool.eq_iff_iff.mpr (by
          simp only [p₃, Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hih := ih b hbM (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)) hpw.2
        (fun q hq ↦ hbd q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ ⟨le_of_lt (hpw.1 q hq), Or.inr (hpw.1 q hq)⟩)
        (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq))
      change ν.filter (fun i ↦ decide (start < outer.rowLen (i + 1))) = _ at hsplit
      rw [hp1_eq, hp2_eq, hp3_eq, hih] at hsplit; exact hsplit
  have hzero : ν.filter (fun i ↦ decide (0 < outer.rowLen (i + 1))) = ν :=
    List.filter_eq_self.mpr fun i hi ↦ by
      have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi); simp; omega
  conv_lhs => rw [← hzero]
  exact hrec d.blocks 0 (Nat.zero_le _) d.nonempty_block d.ordered d.le_bound
    (fun _ _ ↦ ⟨Nat.zero_le _, Or.inl rfl⟩) hd
/-- Alternating concatenation formula for the canonical tight decomposition of `ν`. -/
theorem tightDecomp_concat_eq {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) :
    ν = decompConcat inner outer ν (tightDecomp inner outer ν) :=
  decompConcat_eq_of_blocks_tight hrep (tightDecomp inner outer ν) (tightDecomp_blocks_tight hrep)
private lemma filter_length_three_disjoint_le {α : Type*} (l : List α)
    (P₁ P₂ P₃ R : α → Bool) (h12 : ∀ x ∈ l, P₁ x = true → P₂ x = true → False)
    (h23 : ∀ x ∈ l, P₂ x = true → P₃ x = true → False)
    (h13 : ∀ x ∈ l, P₁ x = true → P₃ x = true → False)
    (h1R : ∀ x ∈ l, P₁ x = true → R x = true) (h2R : ∀ x ∈ l, P₂ x = true → R x = true)
    (h3R : ∀ x ∈ l, P₃ x = true → R x = true) :
    (l.filter P₁).length + (l.filter P₂).length + (l.filter P₃).length ≤ (l.filter R).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy ↦ h12 y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ h23 y (List.mem_cons_of_mem x hy)) (fun y hy ↦ h13 y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ h1R y (List.mem_cons_of_mem x hy)) (fun y hy ↦ h2R y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ h3R y (List.mem_cons_of_mem x hy))
    by_cases h1 : P₁ x = true <;> by_cases h2 : P₂ x = true <;> by_cases h3 : P₃ x = true
    · exact absurd h2 (h12 x List.mem_cons_self h1)
    · exact absurd h2 (h12 x List.mem_cons_self h1)
    · exact absurd h3 (h13 x List.mem_cons_self h1)
    · simp [h1, h2, h3, h1R x List.mem_cons_self h1]; omega
    · exact absurd h3 (h23 x List.mem_cons_self h2)
    · simp [h1, h2, h3, h2R x List.mem_cons_self h2]; omega
    · simp [h1, h2, h3, h3R x List.mem_cons_self h3]; omega
    · by_cases hr : R x = true <;> simp [h1, h2, h3, hr] <;> omega
/-- Each component `intersectInterval inner outer ν (compStart k) (compEnd k)` is irreducible with
respect to `restrictCols inner outer (compStart k) (compEnd k)`. -/
theorem tightDecomp_component_isIrreducible {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) (k : ℕ)
    (hk : k ≤ (tightDecomp inner outer ν).blocks.length) :
    let d := tightDecomp inner outer ν
    IsIrreducible (restrictCols inner outer (d.compStart k) (d.compEnd k)).1
      (restrictCols inner outer (d.compStart k) (d.compEnd k)).2
      (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)) := by
  intro d; have hk' : k ≤ d.blocks.length := hk
  set a := d.compStart k; set b := d.compEnd k
  set J := restrictCols inner outer a b; set ν' := intersectInterval inner outer ν a b
  refine ⟨isAdmissibleSep_restrictCols hrep.1 a b, fun c' d' hcd' ↦ ?_⟩
  by_cases hca : b - a ≤ c'
  · have hnil : subInterval J.1 J.2 ν' c' d' = [] := by
      rw [subInterval_def, ite_eq_left hcd', List.filter_eq_nil_iff]
      intro i hi hsat; simp only [decide_eq_true_eq] at hsat
      have := mem_intersectInterval_iff.mp hi
      have hJ1 : J.1.rowLen i = min (inner.rowLen i) b - a := by
        rw [restrictCols_fst, rowLen_restrictColsInner]
      omega
    rw [hnil, List.length_nil]; omega
  · have hc'lt : c' < b - a := Nat.lt_of_not_le hca; have hab : a < b := by omega
    let d'' := min d' (b - a); have hcd'' : c' < d'' := lt_min hcd' hc'lt
    have hsub_eq : subInterval J.1 J.2 ν' c' d' = subInterval J.1 J.2 ν' c' d'' := by
      rw [subInterval_def, ite_eq_left hcd', subInterval_def, ite_eq_left hcd'']
      refine List.filter_congr fun i _ ↦ Bool.eq_iff_iff.mpr ?_
      have hJ2 : J.2.rowLen (i + 1) = min (outer.rowLen (i + 1)) b - a := by
        rw [restrictCols_snd, rowLen_restrictColsOuter]
      have hle_ba : J.2.rowLen (i + 1) ≤ b - a := by rw [hJ2]; omega
      simp only [decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨h.1, le_min h.2 hle_ba⟩, fun h ↦ ⟨h.1, h.2.trans (min_le_left _ _)⟩⟩
    suffices hlt : (subInterval J.1 J.2 ν' c' d'').length < d'' - c' by
      rw [hsub_eq]; exact lt_of_lt_of_le hlt (by have := min_le_left d' (b - a); omega)
    by_contra hge
    have hge' : d'' - c' ≤ (subInterval J.1 J.2 ν' c' d'').length := Nat.le_of_not_lt hge
    let c := a + c'; let e := a + d''
    have hace : a ≤ c ∧ c < e ∧ e ≤ b :=
      ⟨Nat.le_add_right _ _, by omega, by have := min_le_right d' (b - a); omega⟩
    let L_lo := if h : 0 < k ∧ c = a then (d.blocks[k - 1]'(by omega)).1 else c
    let R_hi := if h : k < d.blocks.length ∧ e = b then (d.blocks[k]'(h.1)).2 else e
    let P₁ : ℕ → Bool := fun i ↦
      decide (0 < k ∧ c = a ∧ L_lo ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ a)
    let P₂ : ℕ → Bool := fun i ↦ decide (inner.rowLen i < b ∧ a < outer.rowLen (i + 1) ∧
      c' ≤ J.1.rowLen i ∧ J.2.rowLen (i + 1) ≤ d'')
    let P₃ : ℕ → Bool := fun i ↦
      decide (k < d.blocks.length ∧ e = b ∧ b ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ R_hi)
    let PR : ℕ → Bool := fun i ↦ decide (L_lo ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ R_hi)
    have hL : L_lo ≤ c ∧ (∀ i ∈ subInterval J.1 J.2 ν' c' d'', L_lo ≤ inner.rowLen i) ∧
        (ν.filter P₁).length = c - L_lo := by
      by_cases hL : 0 < k ∧ c = a
      · have hs := d.compStart_succ (k := k - 1) (by omega)
        rw [Nat.sub_add_cancel hL.1] at hs
        have hcomp_a : (d.blocks[k - 1]'(by omega)).2 = a := hs.symm
        have hbl := d.nonempty_block _ (List.getElem_mem (by omega : k - 1 < d.blocks.length))
        have htb := tightDecomp_blocks_tight hrep _
          (List.getElem_mem (by omega : k - 1 < d.blocks.length))
        obtain ⟨iL, _, hiL1, hiL2⟩ := tightBlock_exists_mem hbl htb; rw [hcomp_a] at hiL2
        have hLeq' : L_lo = (d.blocks[k - 1]'(by omega)).1 := by
          dsimp only [L_lo]; rw [dite_eq_left hL]
        have hLlt : L_lo < a := by rw [hLeq', ← hcomp_a]; exact hbl
        have hP1_eq : ν.filter P₁ = subInterval inner outer ν L_lo a := by
          rw [subInterval_def, ite_eq_left hLlt]; exact List.filter_congr fun i _ ↦ by simp [P₁, hL]
        refine ⟨by rw [hLeq', hL.2, ← hcomp_a]; exact le_of_lt hbl, fun i hi ↦ ?_, by
          rw [hP1_eq, hL.2, hLeq', ← hcomp_a]; exact htb⟩
        rw [hLeq']
        have ha_out := (mem_intersectInterval_iff.mp (mem_subInterval_iff.mp hi).2.1).2.2.2
        have hlt_i : i < iL := by
          by_contra hle_i
          have := (rowSupport_endpoints_anti inner outer (Nat.le_of_not_lt hle_i)).2; omega
        exact hiL1.trans (rowSupport_endpoints_anti inner outer (le_of_lt hlt_i)).1
      · have hLeq : L_lo = c := by dsimp only [L_lo]; rw [dite_eq_right hL]
        have hnil : ν.filter P₁ = [] := List.filter_eq_nil_iff.mpr fun i _ h ↦ by
          simp only [P₁, decide_eq_true_eq] at h; exact hL ⟨h.1, h.2.1⟩
        refine ⟨le_of_eq hLeq, fun i hi ↦ ?_, by simp [hnil, hLeq]⟩
        rw [hLeq]
        rcases Nat.eq_zero_or_pos c' with hc'0 | hc'pos
        · have hk0 : k = 0 := by omega
          have ha0 : a = 0 := by dsimp only [a]; rw [hk0, d.compStart_zero]
          rw [show c = 0 by omega]; exact Nat.zero_le _
        · have h1 := (mem_subInterval_iff.mp hi).2.2.1
          rw [restrictCols_fst, rowLen_restrictColsInner] at h1; omega
    have hR : e ≤ R_hi ∧ (∀ i ∈ subInterval J.1 J.2 ν' c' d'', outer.rowLen (i + 1) ≤ R_hi) ∧
        (ν.filter P₃).length = R_hi - e := by
      by_cases hR : k < d.blocks.length ∧ e = b
      · have hcomp_b : d.blocks[k].1 = b := (d.compEnd_of_lt hR.1).symm
        have hbl := d.nonempty_block _ (List.getElem_mem hR.1)
        have htb := tightDecomp_blocks_tight hrep _ (List.getElem_mem hR.1)
        obtain ⟨iR, _, hiR1, hiR2⟩ := tightBlock_exists_mem hbl htb; rw [hcomp_b] at hiR1
        have hReq' : R_hi = d.blocks[k].2 := by dsimp only [R_hi]; rw [dite_eq_left hR]
        have hRlt : b < R_hi := by rw [hReq', ← hcomp_b]; exact hbl
        have hP3_eq : ν.filter P₃ = subInterval inner outer ν b R_hi := by
          rw [subInterval_def, ite_eq_left hRlt]; exact List.filter_congr fun i _ ↦ by simp [P₃, hR]
        refine ⟨by rw [hReq', hR.2, ← hcomp_b]; exact le_of_lt hbl, fun i hi ↦ ?_, by
          rw [hP3_eq, hR.2, hReq', ← hcomp_b]; exact htb⟩
        rw [hReq']
        have hb_in := (mem_intersectInterval_iff.mp (mem_subInterval_iff.mp hi).2.1).2.2.1
        have hlt_i : iR < i := by
          by_contra hle_i
          have := (rowSupport_endpoints_anti inner outer (Nat.le_of_not_lt hle_i)).1; omega
        exact (rowSupport_endpoints_anti inner outer (le_of_lt hlt_i)).2.trans hiR2
      · have hReq : R_hi = e := by dsimp only [R_hi]; rw [dite_eq_right hR]
        have hnil : ν.filter P₃ = [] := List.filter_eq_nil_iff.mpr fun i _ h ↦ by
          simp only [P₃, decide_eq_true_eq] at h; exact hR ⟨h.1, h.2.1⟩
        refine ⟨le_of_eq hReq.symm, fun i hi ↦ ?_, by simp [hnil, hReq]⟩
        rw [hReq]
        have h2 := (mem_subInterval_iff.mp hi).2.2.2
        rw [restrictCols_snd, rowLen_restrictColsOuter] at h2
        have ha_out := (mem_intersectInterval_iff.mp (mem_subInterval_iff.mp hi).2.1).2.2.2
        by_cases heb : e = b
        · have hk_eq : k = d.blocks.length := by omega
          have hbM : b = outer.rowLen 0 := by dsimp only [b]; rw [hk_eq, d.compEnd_length]
          rw [heb, hbM]; exact outer.rowLen_anti 0 (i + 1) (Nat.zero_le _)
        · omega
    have hP2_eq : ν.filter P₂ = subInterval J.1 J.2 ν' c' d'' := by
      rw [subInterval_def, ite_eq_left hcd'']
      dsimp only [ν']; rw [intersectInterval_def, ite_eq_left hab, List.filter_filter]
      refine List.filter_congr fun i _ ↦ Bool.eq_iff_iff.mpr ?_; simp [P₂]; tauto
    have hPR_eq : ν.filter PR = subInterval inner outer ν L_lo R_hi := by
      rw [subInterval_def, ite_eq_left (by omega : L_lo < R_hi)]
    have hsum_le := filter_length_three_disjoint_le ν P₁ P₂ P₃ PR
      (fun i _ hp1 hp2 ↦ by simp only [decide_eq_true_eq, P₁, P₂] at hp1 hp2; omega)
      (fun i _ hp2 hp3 ↦ by simp only [decide_eq_true_eq, P₂, P₃] at hp2 hp3; omega)
      (fun i hi hp1 hp3 ↦ by
        simp only [decide_eq_true_eq, P₁, P₃] at hp1 hp3
        have := rowSupport_nonempty_iff.mp (hrep.1.2 i hi); omega)
      (fun i _ hp1 ↦ by
        simp only [decide_eq_true_eq, P₁, PR] at hp1 ⊢
        exact ⟨hp1.2.2.1, hp1.2.2.2.trans (by omega)⟩)
      (fun i hi hp2 ↦ by
        have him : i ∈ subInterval J.1 J.2 ν' c' d'' := by
          rw [← hP2_eq, List.mem_filter]; exact ⟨hi, hp2⟩
        simp only [decide_eq_true_eq, PR]; exact ⟨hL.2.1 i him, hR.2.1 i him⟩)
      (fun i _ hp3 ↦ by
        simp only [decide_eq_true_eq, P₃, PR] at hp3 ⊢; exact ⟨by omega, hp3.2.2.2⟩)
    rw [hL.2.2, hP2_eq, hR.2.2, hPR_eq] at hsum_le
    have htight_LR : (subInterval inner outer ν L_lo R_hi).length = R_hi - L_lo :=
      le_antisymm (hrep.2 L_lo R_hi (by omega)) (by omega)
    exact Set.disjoint_left.mp d.disjoint_compUnion_blockUnion
      ((TightDecomp.mem_compUnion d).mpr ⟨k, hk', hace.1, lt_of_lt_of_le hace.2.1 hace.2.2⟩)
      (Ico_subset_tightDecomp_blockUnion hrep htight_LR
        (Set.mem_Ico.mpr ⟨hL.1, lt_of_lt_of_le hace.2.1 hR.1⟩))
/-- The degree `(a_{k+1} - b_k) - #(ν ∩ [b_k, a_{k+1}))` of the `k`-th irreducible component. -/
def compDegree (inner outer : YoungDiagram) (ν : List ℕ)
    (d : TightDecomp (outer.rowLen 0)) (k : ℕ) : ℕ :=
  (d.compEnd k - d.compStart k) -
    (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length
theorem compDegree_def (inner outer : YoungDiagram) (ν : List ℕ)
    (d : TightDecomp (outer.rowLen 0)) (k : ℕ) :
    compDegree inner outer ν d k = (d.compEnd k - d.compStart k) -
      (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length := by rw [compDegree]
theorem length_intersectInterval_lt_of_comp {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {k : ℕ}
    (hk : k ≤ (tightDecomp inner outer ν).blocks.length)
    (hlt : (tightDecomp inner outer ν).compStart k < (tightDecomp inner outer ν).compEnd k) :
    (intersectInterval inner outer ν ((tightDecomp inner outer ν).compStart k)
      ((tightDecomp inner outer ν).compEnd k)).length <
      (tightDecomp inner outer ν).compEnd k - (tightDecomp inner outer ν).compStart k := by
  let d := tightDecomp inner outer ν; change d.compStart k < d.compEnd k at hlt
  have hirr := tightDecomp_component_isIrreducible hrep k hk
  have hlen := @rowLen_restrictColsOuter_zero inner outer (d.compStart k) (d.compEnd k)
    (d.compEnd_le_bound hk)
  have hlt_len := length_lt_rowLen_zero_of_isIrreducible hirr (by rw [hlen]; omega)
  rwa [hlen] at hlt_len
/-- Every nonempty irreducible component (`b_k < a_{k+1}`) has strictly positive degree. -/
theorem compDegree_pos {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {k : ℕ}
    (hk : k ≤ (tightDecomp inner outer ν).blocks.length)
    (hlt : (tightDecomp inner outer ν).compStart k < (tightDecomp inner outer ν).compEnd k) :
    0 < compDegree inner outer ν (tightDecomp inner outer ν) k := by
  rw [compDegree_def]; have := length_intersectInterval_lt_of_comp hrep hk hlt; omega
private lemma sum_compSpan_add_take_blocks {M : ℕ} (d : TightDecomp M) :
    ∀ m ≤ d.blocks.length, (∑ k ∈ Finset.range (m + 1), (d.compEnd k - d.compStart k)) +
      ((d.blocks.take m).map fun p ↦ p.2 - p.1).sum = d.compEnd m
  | 0, _ => by simp
  | m + 1, hm => by
    have hih := sum_compSpan_add_take_blocks d m (Nat.le_of_succ_le hm)
    rw [Finset.sum_range_succ, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have := d.compEnd_of_lt hm; have := d.compStart_succ hm
    have := d.nonempty_block _ (List.getElem_mem hm); have := d.compStart_le_compEnd hm; omega
/-- Total-length identity: the sum of the component degrees plus `#ν` equals `outer.rowLen 0`. -/
theorem sum_compDegree_add_length {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) :
    (∑ k ∈ Finset.range ((tightDecomp inner outer ν).blocks.length + 1),
      compDegree inner outer ν (tightDecomp inner outer ν) k) + ν.length = outer.rowLen 0 := by
  let d := tightDecomp inner outer ν
  change (∑ k ∈ Finset.range (d.blocks.length + 1), compDegree inner outer ν d k) + ν.length =
    outer.rowLen 0
  have hsum_fin : ∀ (r : ℕ) (f : ℕ → ℕ),
      ((List.finRange r).map fun k : Fin r ↦ f k.val).sum = ∑ k ∈ Finset.range r, f k :=
    fun r f ↦ by
    rw [← List.sum_toFinset _ (List.nodup_finRange _)]
    have hfin : (List.finRange r).toFinset = Finset.univ := by ext x; simp
    rw [hfin, Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk ↦ dite_eq_left (Finset.mem_range.mp hk)
  have hget : ∀ (bs : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
      (List.finRange bs.length).map (fun k : Fin bs.length ↦ f (bs.getD k.val (0, 0))) =
        bs.map f := fun bs f ↦ by
    induction bs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (f x :: ·) ih
  have hlen_cat : ν.length =
      (∑ k ∈ Finset.range (d.blocks.length + 1),
        (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length) +
      (d.blocks.map fun p ↦ p.2 - p.1).sum := by
    have hcat := tightDecomp_concat_eq hrep; change ν = decompConcat inner outer ν d at hcat
    rw [decompConcat_def] at hcat; conv_lhs => rw [hcat]
    rw [List.length_append, List.length_flatMap]
    have hmap : ((List.finRange d.blocks.length).map fun k : Fin d.blocks.length ↦
        (intersectInterval inner outer ν (d.compStart k.val) (d.compEnd k.val) ++
          subInterval inner outer ν (d.compEnd k.val) (d.compStart (k.val + 1))).length) =
        (List.finRange d.blocks.length).map fun k : Fin d.blocks.length ↦
          (intersectInterval inner outer ν (d.compStart k.val) (d.compEnd k.val)).length +
            ((d.blocks.getD k.val (0, 0)).2 - (d.blocks.getD k.val (0, 0)).1) :=
      List.map_congr_left fun k _ ↦ by
        rw [List.length_append, d.compEnd_of_lt k.isLt, d.compStart_succ k.isLt,
          tightDecomp_blocks_tight hrep _ (List.getElem_mem k.isLt),
          List.getD_eq_getElem _ _ k.isLt]
    rw [hmap, List.sum_map_add, hsum_fin d.blocks.length
      (fun k ↦ (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length),
      hget d.blocks (fun p ↦ p.2 - p.1), Finset.sum_range_succ]; omega
  have hdeg_sum :
      (∑ k ∈ Finset.range (d.blocks.length + 1), compDegree inner outer ν d k) +
        (∑ k ∈ Finset.range (d.blocks.length + 1),
          (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length) =
      ∑ k ∈ Finset.range (d.blocks.length + 1), (d.compEnd k - d.compStart k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d.blocks.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [compDegree_def]
    have hle_diff : (intersectInterval inner outer ν (d.compStart k) (d.compEnd k)).length ≤
        d.compEnd k - d.compStart k := by
      rcases eq_or_lt_of_le (d.compStart_le_compEnd hkle) with heq | hlt
      · rw [intersectInterval_def, ite_eq_right (by omega)]; simp
      · exact le_of_lt (length_intersectInterval_lt_of_comp hrep hkle hlt)
    omega
  have htot := sum_compSpan_add_take_blocks d d.blocks.length le_rfl
  rw [List.take_length, d.compEnd_length] at htot; omega
theorem sum_compDegree_eq_sub {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) :
    (∑ k ∈ Finset.range ((tightDecomp inner outer ν).blocks.length + 1),
      compDegree inner outer ν (tightDecomp inner outer ν) k) = outer.rowLen 0 - ν.length := by
  have := sum_compDegree_add_length hrep; omega
end TightDecomposition

/-! ### Tight-Block Cell and Boundary Lemmas -/
section TightBlockCells
/-- Inside any tight interval `[a, b)` for a representable partition `ν`, the `t`-th separator
`sub[t]` has column `a + t` in its row support. -/
theorem mem_rowSupport_of_tight {inner outer : YoungDiagram} {ν : List ℕ}
    (hrep : IsRepresentable inner outer ν) {a b : ℕ}
    (htight : (subInterval inner outer ν a b).length = b - a) {t : ℕ}
    (ht : t < (subInterval inner outer ν a b).length) :
    a + t ∈ rowSupport inner outer (subInterval inner outer ν a b)[t] := by
  let sub := subInterval inner outer ν a b; change a + t ∈ rowSupport inner outer sub[t]
  have htight' : sub.length = b - a := htight
  obtain ⟨_, hiν, hlo, hhi⟩ := mem_subInterval_iff.mp (List.getElem_mem ht)
  have hsub_pw : sub.Pairwise (· ≥ ·) := (subInterval_isAdmissibleSep hrep.1 a b).1
  let b' := outer.rowLen (sub[t] + 1)
  have hlt_b' : a < b' := lt_of_le_of_lt hlo (rowSupport_nonempty_iff.mp (hrep.1.2 sub[t] hiν))
  have htake_sub : List.Sublist (sub.take (t + 1)) (subInterval inner outer ν a b') := by
    rw [subInterval_def, ite_eq_left hlt_b']
    have hfil := ((List.take_sublist (t + 1) sub).trans
      (subInterval_sublist inner outer ν a b)).filter
      fun i ↦ decide (a ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b')
    rwa [List.filter_eq_self.mpr fun i hi ↦ ?_] at hfil
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hi
    rw [List.length_take_of_le (Nat.succ_le_of_lt ht)] at hk; rw [List.getElem_take] at hki
    have hka := (mem_subInterval_iff.mp (List.getElem_mem (by omega : k < sub.length))).2.2.1
    have hge : sub[t] ≤ sub[k] := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hkt; · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsub_pw k t (by omega) ht hkt
    rw [← hki]; exact decide_eq_true ⟨hka, (rowSupport_endpoints_anti inner outer hge).2⟩
  have hupper : t + 1 ≤ b' - a := by
    have h1 := htake_sub.length_le; rw [List.length_take_of_le (Nat.succ_le_of_lt ht)] at h1
    exact h1.trans (hrep.2 a b' hlt_b')
  let a' := inner.rowLen sub[t]
  have hlt_a' : a' < b := lt_of_lt_of_le (rowSupport_nonempty_iff.mp (hrep.1.2 sub[t] hiν)) hhi
  have hdrop_sub : List.Sublist (sub.drop t) (subInterval inner outer ν a' b) := by
    rw [subInterval_def, ite_eq_left hlt_a']
    have hfil := ((List.drop_sublist t sub).trans (subInterval_sublist inner outer ν a b)).filter
      fun i ↦ decide (a' ≤ inner.rowLen i ∧ outer.rowLen (i + 1) ≤ b)
    rwa [List.filter_eq_self.mpr fun i hi ↦ ?_] at hfil
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hi
    rw [List.length_drop] at hk; rw [List.getElem_drop] at hki
    have hkb := (mem_subInterval_iff.mp (List.getElem_mem (by omega : t + k < sub.length))).2.2.2
    have hle : sub[t + k] ≤ sub[t] := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0; · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsub_pw t (t + k) ht (by omega) (by omega)
    rw [← hki]; exact decide_eq_true ⟨(rowSupport_endpoints_anti inner outer hle).1, hkb⟩
  have hlower : b - a - t ≤ b - a' := by
    have h1 := hdrop_sub.length_le; rw [List.length_drop, htight'] at h1
    exact h1.trans (hrep.2 a' b hlt_a')
  rw [rowSupport_def, Finset.mem_Ico]; dsimp only [a', b'] at hupper hlower hlt_b' hlt_a'; omega
/-- Left boundary exclusion for a tight interval `[a, b)` (`0 < a`): column `a - 1` contains no
skew cell at or above the top separator `sub[0]`. -/
theorem notMem_sdiff_left_of_tight {inner outer : YoungDiagram} {ν : List ℕ} {a b : ℕ}
    (hab : a < b) (htight : (subInterval inner outer ν a b).length = b - a) (ha0 : 0 < a) {x : ℕ}
    (hx : x ≤ (subInterval inner outer ν a b)[0]'(htight.symm ▸ Nat.sub_pos_of_lt hab)) :
    (x, a - 1) ∉ outer.cells \ inner.cells := by
  have ha_le := (mem_subInterval_iff.mp
    (List.getElem_mem (htight.symm ▸ Nat.sub_pos_of_lt hab))).2.2.1
  have := (rowSupport_endpoints_anti inner outer hx).1
  intro hcell; have hnot := (Finset.mem_sdiff.mp hcell).2
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hnot; omega
/-- Right boundary exclusion for a tight interval `[a, b)`: column `b` contains no skew cell at or
below row `sub[sub.length - 1] + 1`. -/
theorem notMem_sdiff_right_of_tight {inner outer : YoungDiagram} {ν : List ℕ} {a b : ℕ}
    (hab : a < b) (htight : (subInterval inner outer ν a b).length = b - a) {x : ℕ}
    (hx : (subInterval inner outer ν a b)[(subInterval inner outer ν a b).length - 1]'(Nat.sub_lt
      (htight.symm ▸ Nat.sub_pos_of_lt hab) Nat.zero_lt_one) + 1 ≤ x) :
    (x, b) ∉ outer.cells \ inner.cells := by
  have hpos : 0 < (subInterval inner outer ν a b).length := htight.symm ▸ Nat.sub_pos_of_lt hab
  have hb_ge := (mem_subInterval_iff.mp (List.getElem_mem (Nat.sub_lt hpos Nat.zero_lt_one))).2.2.2
  have := outer.rowLen_anti _ x hx; intro hcell; have hin := (Finset.mem_sdiff.mp hcell).1
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hin; omega
end TightBlockCells

/-! ### Concrete Running Example Witness -/
section Witness
private lemma rowLen_ofRowLens_getD (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  apply le_antisymm
  · by_contra hgt; have hm := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hgt)
    rw [YoungDiagram.mem_ofRowLens] at hm; obtain ⟨hi, hlt⟩ := hm
    dsimp only at hi hlt; rw [List.getD_eq_getElem _ _ hi] at hlt; omega
  · refine YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ ?_; rw [YoungDiagram.mem_ofRowLens]
    by_cases hi : i < w.length
    · rw [List.getD_eq_getElem _ _ hi] at hj; exact ⟨hi, hj⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at hj; omega
/-- Concrete non-vacuity and faithfulness witness from the paper's running example:
`outer = (7, 7, 7, 4, 4)`, `inner = (5, 3, 2)`, and `ν = [3, 2, 2, 1]` (0-indexed), with single
tight block `[2, 4)` and component degrees `1` and `2`. -/
theorem witness_runningExample_decomp :
    let outer := YoungDiagram.ofRowLens [7, 7, 7, 4, 4] (by decide)
    let inner := YoungDiagram.ofRowLens [5, 3, 2] (by decide)
    let ν := [3, 2, 2, 1]
    inner ≤ outer ∧ HasNoEmptyCols inner outer ∧
      SchurQ.IsConnectedDiagram (outer.cells \ inner.cells) ∧
      IsRepresentable inner outer ν ∧ IsReducible inner outer ν ∧
      (tightDecomp inner outer ν).blocks = [(2, 4)] ∧
      compDegree inner outer ν (tightDecomp inner outer ν) 0 = 1 ∧
      compDegree inner outer ν (tightDecomp inner outer ν) 1 = 2 := by
  let outer := YoungDiagram.ofRowLens [7, 7, 7, 4, 4] (by decide)
  let inner := YoungDiagram.ofRowLens [5, 3, 2] (by decide); let ν := [3, 2, 2, 1]
  have ho : ∀ i, outer.rowLen i = ([7, 7, 7, 4, 4] : List ℕ).getD i 0 := rowLen_ofRowLens_getD _ _
  have hi : ∀ i, inner.rowLen i = ([5, 3, 2] : List ℕ).getD i 0 := rowLen_ofRowLens_getD _ _
  have hlen5 : ([7, 7, 7, 4, 4] : List ℕ).length = 5 := rfl
  have ho0 : outer.rowLen 0 = 7 := by rw [ho 0]; rfl
  have hi3 : ∀ i, 3 ≤ i → inner.rowLen i = 0 := fun i h ↦ by
    rw [hi i]; exact List.getD_eq_default _ _ h
  have hle : inner ≤ outer := YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
    rcases i with _ | _ | _ | _ | _ | i
    · rw [hi 0, ho 0]; decide
    · rw [hi 1, ho 1]; decide
    · rw [hi 2, ho 2]; decide
    · rw [hi3 _ (by omega), ho 3]; simp [List.getD]
    · rw [hi3 _ (by omega), ho 4]; simp [List.getD]
    · rw [hi3 _ (by omega), ho (i + 5), List.getD_eq_default _ _ (by rw [hlen5]; omega)]
  have hcell : ∀ i j, j < outer.rowLen i → inner.rowLen i ≤ j →
      (i, j) ∈ outer.cells \ inner.cells := fun i j h1 h2 ↦
    Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr h1),
      fun hm ↦ by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hm; omega⟩
  have hnec : HasNoEmptyCols inner outer := fun j hj ↦ by
    rw [ho0] at hj; by_cases hj2 : j < 2
    · exact ⟨3, hcell 3 j (by rw [ho 3]; simp [List.getD]; omega)
        (by rw [hi3 3 le_rfl]; exact Nat.zero_le _)⟩
    · exact ⟨2, hcell 2 j (by rw [ho 2]; simp [List.getD]; omega)
        (by rw [hi 2]; simp [List.getD]; omega)⟩
  have hsupp_ne : ∀ i < 4, (rowSupport inner outer i).Nonempty := fun i hi4 ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ⟨5, by rw [rowSupport_def, Finset.mem_Ico, hi 0, ho 1]; decide⟩
    · exact ⟨3, by rw [rowSupport_def, Finset.mem_Ico, hi 1, ho 2]; decide⟩
    · exact ⟨2, by rw [rowSupport_def, Finset.mem_Ico, hi 2, ho 3]; decide⟩
    · exact ⟨0, by rw [rowSupport_def, Finset.mem_Ico, hi3 3 le_rfl, ho 4]; decide⟩
  have hconn : SchurQ.IsConnectedDiagram (outer.cells \ inner.cells) := by
    have h05 : (0, 5) ∈ outer.cells \ inner.cells :=
      hcell 0 5 (by rw [ho0]; omega) (by rw [hi 0]; simp [List.getD])
    refine (isConnectedDiagram_sdiff_iff inner outer).mpr ⟨⟨(0, 5), h05⟩, fun i _ hhi ↦ ?_⟩
    have hmax : SchurQ.maxRow (outer.cells \ inner.cells) ≤ 4 := by
      obtain ⟨p, hp, _⟩ := SchurQ.exists_mem_maxRow ⟨(0, 5), h05⟩
      have hp1 := YoungDiagram.mem_iff_lt_rowLen.mp
        ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hp).1)
      by_contra hgt; rw [ho p.1, List.getD_eq_default _ _ (by rw [hlen5]; omega)] at hp1; omega
    exact hsupp_ne i (by omega)
  have hadm : IsAdmissibleSep inner outer ν := ⟨by decide, fun i hmem ↦ by
    have hi4 : i < 4 := by simp only [ν, List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    exact hsupp_ne i hi4⟩
  have h4 : (3 : ℕ) + 1 = 4 := rfl; have h3 : (2 : ℕ) + 1 = 3 := rfl
  have h2 : (1 : ℕ) + 1 = 2 := rfl
  have hsub_len : ∀ a b, a < b → (subInterval inner outer ν a b).length =
      (if a ≤ 0 ∧ 4 ≤ b then 1 else 0) + (if a ≤ 2 ∧ 4 ≤ b then 2 else 0) +
        (if a ≤ 3 ∧ 7 ≤ b then 1 else 0) := fun a b hab ↦ by
    have hfc : ∀ (p : ℕ → Bool) (x : ℕ) (xs : List ℕ),
        (List.filter p (x :: xs)).length = (if p x then 1 else 0) + (List.filter p xs).length :=
      fun p x xs ↦ by rw [List.filter_cons]; cases h : p x <;> simp; omega
    rw [subInterval_def, ite_eq_left hab]; dsimp only [ν]
    rw [hfc, hfc, hfc, hfc, List.filter_nil, List.length_nil, h4, h3, h2,
      hi3 3 le_rfl, ho 4, hi 2, ho 3, hi 1, ho 2]
    simp only [List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]; split_ifs <;> omega
  have hrep : IsRepresentable inner outer ν :=
    ⟨hadm, fun a b hab ↦ by rw [hsub_len a b hab]; split_ifs <;> omega⟩
  have hred : IsReducible inner outer ν :=
    ⟨hrep, 2, 4, by omega, by rw [hsub_len 2 4 (by omega)]; simp⟩
  let d₀ : TightDecomp (outer.rowLen 0) :=
    { blocks := [(2, 4)],
      nonempty_block := fun p hp ↦ by rw [List.mem_singleton] at hp; rw [hp]; omega,
      ordered := by simp,
      le_bound := fun p hp ↦ by rw [List.mem_singleton] at hp; rw [hp, ho0]; omega }
  have hd_eq : tightDecomp inner outer ν = d₀ := by
    symm; refine tightDecomp_eq_of_minimal hrep d₀ (fun p hp ↦ by
        dsimp only [d₀] at hp; rw [List.mem_singleton] at hp
        rw [hp, hsub_len 2 4 (by omega)]; simp) fun d' hd' ↦ ?_
    rw [TightDecomp.compUnion_subset_iff_blockUnion_subset]; intro x hx
    obtain ⟨p, hp, h1, h2⟩ := (TightDecomp.mem_blockUnion d').mp hx
    have ht := hd' p hp; rw [hsub_len p.1 p.2 (d'.nonempty_block p hp)] at ht
    have h24 : p.1 = 2 ∧ p.2 = 4 := by split_ifs at ht <;> omega
    exact (TightDecomp.mem_blockUnion d₀).mpr ⟨(2, 4), by simp [d₀], by omega, by omega⟩
  have hdeg0 : compDegree inner outer ν (tightDecomp inner outer ν) 0 = 1 := by
    have he0 : d₀.compEnd 0 = 2 := d₀.compEnd_of_lt (show 0 < d₀.blocks.length by simp [d₀])
    rw [compDegree_def, hd_eq, TightDecomp.compStart_zero, he0, intersectInterval_def,
      ite_eq_left (by omega)]
    simp only [ν, List.filter_cons, List.filter_nil, h4, h3, h2, hi3 3 le_rfl, ho 4, hi 2, ho 3,
      hi 1, ho 2, List.getD_cons_zero, List.getD_cons_succ]; simp
  have hdeg1 : compDegree inner outer ν (tightDecomp inner outer ν) 1 = 2 := by
    have hs1 : d₀.compStart 1 = 4 := d₀.compStart_succ (k := 0) (by simp [d₀])
    have he1 : d₀.compEnd 1 = outer.rowLen 0 := d₀.compEnd_length
    rw [compDegree_def, hd_eq, hs1, he1, intersectInterval_def, ite_eq_left (by rw [ho0]; omega)]
    simp only [ν, List.filter_cons, List.filter_nil, h4, h3, h2, hi3 3 le_rfl, ho 4, hi 2, ho 3,
      hi 1, ho 2, ho0, List.getD_cons_zero, List.getD_cons_succ]; simp
  exact ⟨hle, hnec, hconn, hrep, hred, by rw [hd_eq], hdeg0, hdeg1⟩
end Witness
end Papers.arxiv_1509_03803
