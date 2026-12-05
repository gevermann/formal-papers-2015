module

public import Papers.arxiv_1509_03803.GeneralizedBK
public import TauCeti.Combinatorics.Young.BenderKnuth
import all TauCeti.Combinatorics.Young.BenderKnuth

/-!
# Classical Bender-Knuth involutions on skew semistandard Young tableaux

This module formalizes the classical Bender-Knuth involution `skewBK` on skew semistandard Young
tableaux `TauCeti.SkewSemistandardYoungTableau` and proves that it agrees with the restriction of
`SkewReversePlanePartition.genBK`, following Section 6 of Pavel Galashin, Darij Grinberg, and
Gaku Liu, *Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, `groth1.tex`).

Rows, columns, and entries are 0-indexed `ℕ`: `skewBK v` acts on `{v, v + 1}` (corresponding to
`{i, i + 1} ⊆ ℕ₊` in the source), fixing every entry in an ignored column (containing both `v` and
`v + 1`) and swapping the counts of non-ignored `v`s and `(v + 1)`s in every row.

## Main declarations

* `rowEndLt`, `InBlock`, `IsIgnoredCol`, `cutLower`, `cutUpper`, `bkCut`,
  `mem_ignored_fst_iff`, `mem_free_fst_iff`, `mem_free_snd_iff`, `mem_ignored_snd_iff`:
  row-interval endpoints and four-segment ignored/free decomposition of each row's `{v, v + 1}`
  block.
* `skewBK`, `skewBK_def`, `skewBK_apply`, `skewBK_apply_of_inBlock`,
  `skewBK_apply_of_not_inBlock`, `skewBK_apply_of_ignored`, `skewBK_skewBK`, `skewBK_involutive`,
  `content_skewBK`: classical Bender-Knuth involution on skew semistandard tableaux
  (Proposition 6.1).
* `botEquiv_skewBK`: agreement of `skewBK` on straight shapes with
  `SemistandardYoungTableau.benderKnuth`.
* `toBoundedSkewRPP`, `twelveBK_ofBoundedSkewSSYT`, `ofSkewSSYT_skewBK`: agreement of `skewBK`
  with `SkewReversePlanePartition.genBK` via `SkewReversePlanePartition.ofSkewSSYT`
  (Proposition 6.2).

## Source correspondence (`groth1.tex`)

* Section 6 (lines 2433–2482): `IsIgnoredCol`, `cutLower`, `cutUpper`, `bkCut`, `skewBK`.
* Section 6 (Proposition 6.1, lines 2569–2574): `skewBK_skewBK`, `skewBK_involutive`,
  `content_skewBK`.
* Section 6 (Proposition 6.2, lines 2580–2702): `twelveBK_ofBoundedSkewSSYT`,
  `ofSkewSSYT_skewBK`.
-/

public section

namespace Papers.arxiv_1509_03803

open TauCeti

section RowIntervals

variable {inner outer : YoungDiagram}

private lemma rowLen_le_of_le (hle : inner ≤ outer) (r : ℕ) :
    inner.rowLen r ≤ outer.rowLen r := by
  by_contra hlt
  exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
    (hle (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt))))

/-- Column index immediately after all entries `< x` in row `r` of a skew semistandard tableau. -/
def rowEndLt (T : SkewSemistandardYoungTableau inner outer) (r x : ℕ) : ℕ :=
  inner.rowLen r + ∑ k ∈ Finset.range x, T.rowCount r k

/-- Unfolds `rowEndLt`. -/
theorem rowEndLt_def (T : SkewSemistandardYoungTableau inner outer) (r x : ℕ) :
    rowEndLt T r x = inner.rowLen r + ∑ k ∈ Finset.range x, T.rowCount r k := (rfl)

/-- At `x = 0`, `rowEndLt` equals `inner.rowLen r`. -/
@[simp, grind =] theorem rowEndLt_zero (T : SkewSemistandardYoungTableau inner outer) (r : ℕ) :
    rowEndLt T r 0 = inner.rowLen r := by simp [rowEndLt_def]

/-- `inner.rowLen r ≤ rowEndLt T r x`. -/
theorem rowLen_le_rowEndLt (T : SkewSemistandardYoungTableau inner outer) (r x : ℕ) :
    inner.rowLen r ≤ rowEndLt T r x := Nat.le_add_right _ _

/-- `rowEndLt T r x ≤ outer.rowLen r`. -/
theorem rowEndLt_le_rowLen (T : SkewSemistandardYoungTableau inner outer) (r x : ℕ) :
    rowEndLt T r x ≤ outer.rowLen r := by
  have := rowLen_le_of_le T.le r; have := T.sum_range_rowCount_le r x; rw [rowEndLt_def]; omega

/-- `rowEndLt T r x` is weakly increasing in `x`. -/
theorem rowEndLt_mono (T : SkewSemistandardYoungTableau inner outer) (r : ℕ) {x y : ℕ}
    (hxy : x ≤ y) : rowEndLt T r x ≤ rowEndLt T r y :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hxy)) _

/-- Column strictness inequality: `rowEndLt T (r + 1) (x + 1) ≤ rowEndLt T r x`. -/
theorem rowEndLt_succ_le (T : SkewSemistandardYoungTableau inner outer) (r x : ℕ) :
    rowEndLt T (r + 1) (x + 1) ≤ rowEndLt T r x :=
  T.rowLen_add_sum_range_rowCount_succ_le r x

/-- On a skew cell `(r, j)`, `j < rowEndLt T r x` iff `T r j < x`. -/
theorem lt_rowEndLt_iff (T : SkewSemistandardYoungTableau inner outer) {r j x : ℕ}
    (h : (r, j) ∈ outer.cells \ inner.cells) : j < rowEndLt T r x ↔ T r j < x := by
  obtain ⟨hi, ho⟩ := mem_sdiff_iff_rowLen.mp h; rw [rowEndLt_def, T.apply_lt_iff hi ho]; omega

/-- Predicate asserting that `(r, j)` is a skew cell whose entry in `T` lies in `{v, v + 1}`. -/
def InBlock (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) : Prop :=
  (r, j) ∈ outer.cells \ inner.cells ∧ (T r j = v ∨ T r j = v + 1)

/-- Unfolds `InBlock`. -/
theorem inBlock_def (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    InBlock T v r j ↔ (r, j) ∈ outer.cells \ inner.cells ∧ (T r j = v ∨ T r j = v + 1) := Iff.rfl

/-- Membership in the `{v, v + 1}` block is decidable. -/
instance instDecidableInBlock (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    Decidable (InBlock T v r j) :=
  inferInstanceAs (Decidable ((r, j) ∈ outer.cells \ inner.cells ∧ (T r j = v ∨ T r j = v + 1)))

/-- Cell `(r, j)` lies in the `{v, v + 1}` block iff
`j ∈ [rowEndLt T r v, rowEndLt T r (v + 2))`. -/
theorem inBlock_iff (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    InBlock T v r j ↔ rowEndLt T r v ≤ j ∧ j < rowEndLt T r (v + 2) := by
  refine ⟨fun ⟨hc, hval⟩ ↦ ⟨not_lt.mp ((lt_rowEndLt_iff T (x := v) hc).not.mpr (by omega)),
    (lt_rowEndLt_iff T (x := v + 2) hc).mpr (by omega)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hc := mem_sdiff_iff_rowLen.mpr
    ⟨(rowLen_le_rowEndLt T r v).trans h1, h2.trans_le (rowEndLt_le_rowLen T r (v + 2))⟩
  have := (lt_rowEndLt_iff T (x := v) hc).not.mp (not_lt.mpr h1)
  have := (lt_rowEndLt_iff T (x := v + 2) hc).mp h2; exact ⟨hc, by omega⟩

/-- Column `j` is **ignored** for `{v, v + 1}` if it contains both `v` and `v + 1` in `T`. -/
def IsIgnoredCol (T : SkewSemistandardYoungTableau inner outer) (v j : ℕ) : Prop :=
  (∃ r₁, (r₁, j) ∈ outer.cells \ inner.cells ∧ T r₁ j = v) ∧
    (∃ r₂, (r₂, j) ∈ outer.cells \ inner.cells ∧ T r₂ j = v + 1)

/-- Unfolds `IsIgnoredCol`. -/
theorem isIgnoredCol_def (T : SkewSemistandardYoungTableau inner outer) (v j : ℕ) :
    IsIgnoredCol T v j ↔
      (∃ r₁, (r₁, j) ∈ outer.cells \ inner.cells ∧ T r₁ j = v) ∧
        (∃ r₂, (r₂, j) ∈ outer.cells \ inner.cells ∧ T r₂ j = v + 1) := Iff.rfl

private lemma col_succ_of_eq_succ (T : SkewSemistandardYoungTableau inner outer) {r₁ r₂ j v : ℕ}
    (h₁ : (r₁, j) ∈ outer.cells \ inner.cells) (h₂ : (r₂, j) ∈ outer.cells \ inner.cells)
    (hv₁ : T r₁ j = v) (hv₂ : T r₂ j = v + 1) : r₂ = r₁ + 1 := by
  have hlt : r₁ < r₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · omega
    · have := T.col_strict hgt (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1; omega
  by_contra hne
  have hm := col_interval_mem_sdiff h₁ h₂ (Nat.le_succ r₁) (by omega)
  have := T.col_strict (Nat.lt_add_one r₁) (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp hm).1
  have := T.col_strict (show r₁ + 1 < r₂ by omega) (Finset.mem_sdiff.mp hm).2
    (Finset.mem_sdiff.mp h₂).1; omega

/-- A `v` at skew cell `(r, j)` is ignored iff `(r + 1, j)` is a skew cell carrying `v + 1`. -/
theorem isIgnoredCol_iff_of_eq (T : SkewSemistandardYoungTableau inner outer) {v r j : ℕ}
    (hc : (r, j) ∈ outer.cells \ inner.cells) (hv : T r j = v) :
    IsIgnoredCol T v j ↔ (r + 1, j) ∈ outer.cells \ inner.cells ∧ T (r + 1) j = v + 1 :=
  ⟨fun ⟨_, ⟨_, hr₂, hv₂⟩⟩ ↦ col_succ_of_eq_succ T hc hr₂ hv hv₂ ▸ ⟨hr₂, hv₂⟩,
   fun ⟨hr₂, hv₂⟩ ↦ ⟨⟨r, hc, hv⟩, ⟨r + 1, hr₂, hv₂⟩⟩⟩

/-- A `v + 1` at skew cell `(r, j)` is ignored iff `0 < r` and `(r - 1, j)` is a skew cell
carrying `v`. -/
theorem isIgnoredCol_iff_of_eq_succ (T : SkewSemistandardYoungTableau inner outer) {v r j : ℕ}
    (hc : (r, j) ∈ outer.cells \ inner.cells) (hv : T r j = v + 1) :
    IsIgnoredCol T v j ↔
      0 < r ∧ (r - 1, j) ∈ outer.cells \ inner.cells ∧ T (r - 1) j = v :=
  ⟨fun ⟨⟨r₁, hr₁, hv₁⟩, _⟩ ↦ by
    have hEq := col_succ_of_eq_succ T hr₁ hc hv₁ hv
    exact ⟨by omega, by simpa [hEq] using hr₁, by simpa [hEq] using hv₁⟩,
   fun ⟨_, hr₁, hv₁⟩ ↦ ⟨⟨r - 1, hr₁, hv₁⟩, ⟨r, hc, hv⟩⟩⟩

private def prevBlockStart (T : SkewSemistandardYoungTableau inner outer) (v : ℕ) : ℕ → ℕ
  | 0 => rowEndLt T 0 (v + 2)
  | k + 1 => rowEndLt T k v

/-- Lower endpoint of the free `{v, v + 1}` sub-interval in row `r` of `T`. -/
def cutLower (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) : ℕ :=
  max (rowEndLt T r v) (rowEndLt T (r + 1) (v + 2))
/-- Unfolds `cutLower`. -/
theorem cutLower_def (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    cutLower T v r = max (rowEndLt T r v) (rowEndLt T (r + 1) (v + 2)) := (rfl)

/-- Upper endpoint of the free `{v, v + 1}` sub-interval in row `r` of `T`. -/
def cutUpper (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) : ℕ :=
  min (rowEndLt T r (v + 2)) (prevBlockStart T v r)
/-- Value of `cutUpper` on row `0`. -/
@[simp, grind =] theorem cutUpper_zero (T : SkewSemistandardYoungTableau inner outer) (v : ℕ) :
    cutUpper T v 0 = rowEndLt T 0 (v + 2) := min_self _
/-- Value of `cutUpper` on row `k + 1`. -/
@[simp, grind =] theorem cutUpper_succ (T : SkewSemistandardYoungTableau inner outer) (v k : ℕ) :
    cutUpper T v (k + 1) = min (rowEndLt T (k + 1) (v + 2)) (rowEndLt T k v) := (rfl)

/-- `cutLower T v r ≤ rowEndLt T r (v + 1)`. -/
theorem cutLower_le (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    cutLower T v r ≤ rowEndLt T r (v + 1) :=
  max_le (rowEndLt_mono T r (Nat.le_succ v)) (rowEndLt_succ_le T r (v + 1))

/-- `rowEndLt T r (v + 1) ≤ cutUpper T v r`. -/
theorem le_cutUpper (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    rowEndLt T r (v + 1) ≤ cutUpper T v r :=
  le_min (rowEndLt_mono T r (Nat.le_succ (v + 1))) (by
    cases r with
    | zero => exact rowEndLt_mono T 0 (Nat.le_succ (v + 1))
    | succ k => exact rowEndLt_succ_le T k v)

/-- Reflected splitting point in row `r` for the classical Bender-Knuth involution at `v`. -/
def bkCut (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) : ℕ :=
  cutLower T v r + cutUpper T v r - rowEndLt T r (v + 1)
/-- Unfolds `bkCut`. -/
theorem bkCut_def (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    bkCut T v r = cutLower T v r + cutUpper T v r - rowEndLt T r (v + 1) := (rfl)
/-- `cutLower T v r ≤ bkCut T v r`. -/
theorem cutLower_le_bkCut (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    cutLower T v r ≤ bkCut T v r := by have := le_cutUpper T v r; rw [bkCut_def]; omega
/-- `bkCut T v r ≤ cutUpper T v r`. -/
theorem bkCut_le_cutUpper (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    bkCut T v r ≤ cutUpper T v r := by have := cutLower_le T v r; rw [bkCut_def]; omega

/-- Columns in `[rowEndLt T r v, cutLower T v r)` are precisely the ignored `v`s in row `r`. -/
theorem mem_ignored_fst_iff (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    (rowEndLt T r v ≤ j ∧ j < cutLower T v r) ↔
      (r, j) ∈ outer.cells \ inner.cells ∧ T r j = v ∧ IsIgnoredCol T v j := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hc, hv, hign⟩ ↦ ?_⟩
  · have hj_lt : j < rowEndLt T (r + 1) (v + 2) := by rw [cutLower_def] at h2; omega
    have hle1 := cutLower_le T v r; have hle2 := rowEndLt_mono T r (Nat.le_succ (v + 1))
    have hblk := (inBlock_iff T v r j).mpr ⟨h1, h2.trans_le (hle1.trans hle2)⟩
    have hv : T r j = v := by
      have := (lt_rowEndLt_iff T (x := v + 1) hblk.1).mp (h2.trans_le hle1); have := hblk.2; omega
    have hc₂ : (r + 1, j) ∈ outer.cells \ inner.cells := mem_sdiff_iff_rowLen.mpr
      ⟨(inner.rowLen_anti r (r + 1) (Nat.le_succ r)).trans ((rowLen_le_rowEndLt T r v).trans h1),
        hj_lt.trans_le (rowEndLt_le_rowLen T (r + 1) (v + 2))⟩
    have := (lt_rowEndLt_iff T (x := v + 2) hc₂).mp hj_lt
    have := T.col_strict (Nat.lt_add_one r) (Finset.mem_sdiff.mp hblk.1).2
      (Finset.mem_sdiff.mp hc₂).1
    exact ⟨hblk.1, hv, (isIgnoredCol_iff_of_eq T hblk.1 hv).mpr ⟨hc₂, by omega⟩⟩
  · obtain ⟨hc₂, hv₂⟩ := (isIgnoredCol_iff_of_eq T hc hv).mp hign; rw [cutLower_def]
    exact ⟨not_lt.mp ((lt_rowEndLt_iff T (x := v) hc).not.mpr (by omega)),
      ((lt_rowEndLt_iff T (x := v + 2) hc₂).mpr (by omega)).trans_le (le_max_right _ _)⟩

/-- Columns in `[cutLower T v r, rowEndLt T r (v + 1))` are precisely the free `v`s in row `r`. -/
theorem mem_free_fst_iff (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    (cutLower T v r ≤ j ∧ j < rowEndLt T r (v + 1)) ↔
      (r, j) ∈ outer.cells \ inner.cells ∧ T r j = v ∧ ¬ IsIgnoredCol T v j := by
  have h1 : rowEndLt T r v ≤ cutLower T v r := le_max_left _ _
  have h2 := rowEndLt_mono T r (Nat.le_succ (v + 1))
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hc, hv, hn⟩ ↦ ?_⟩
  · have hblk := (inBlock_iff T v r j).mpr ⟨h1.trans hlo, hhi.trans_le h2⟩
    have hv : T r j = v := by
      have := (lt_rowEndLt_iff T (x := v + 1) hblk.1).mp hhi; have := hblk.2; omega
    exact ⟨hblk.1, hv, fun hi ↦
      absurd ((mem_ignored_fst_iff T v r j).mpr ⟨hblk.1, hv, hi⟩).2 (not_lt.mpr hlo)⟩
  · have hlo := not_lt.mp ((lt_rowEndLt_iff T (x := v) hc).not.mpr (by omega))
    exact ⟨not_lt.mp fun hlt ↦ hn ((mem_ignored_fst_iff T v r j).mp ⟨hlo, hlt⟩).2.2,
      (lt_rowEndLt_iff T (x := v + 1) hc).mpr (by omega)⟩

/-- Columns in `[cutUpper T v r, rowEndLt T r (v + 2))` are precisely the ignored `(v + 1)`s in
row `r`. -/
theorem mem_ignored_snd_iff (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    (cutUpper T v r ≤ j ∧ j < rowEndLt T r (v + 2)) ↔
      (r, j) ∈ outer.cells \ inner.cells ∧ T r j = v + 1 ∧ IsIgnoredCol T v j := by
  have h01 := rowEndLt_mono T r (Nat.le_succ v); have h1u := le_cutUpper T v r
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hc, hv, hign⟩ ↦ ?_⟩
  · have hblk := (inBlock_iff T v r j).mpr ⟨(h01.trans h1u).trans hlo, hhi⟩
    have hv : T r j = v + 1 := by
      have := (lt_rowEndLt_iff T (x := v + 1) hblk.1).not.mp (not_lt.mpr (h1u.trans hlo))
      have := hblk.2; omega
    cases r with
    | zero => rw [cutUpper_zero] at hlo; omega
    | succ k =>
      rw [cutUpper_succ] at hlo; have hge : rowEndLt T k v ≤ j := by omega
      have hc₁ := mem_sdiff_iff_rowLen.mpr ⟨(rowLen_le_rowEndLt T k v).trans hge,
        (mem_sdiff_iff_rowLen.mp hblk.1).2.trans_le (outer.rowLen_anti k (k + 1) (Nat.le_succ k))⟩
      have := (lt_rowEndLt_iff T (x := v) hc₁).not.mp (not_lt.mpr hge)
      have := T.col_strict (Nat.lt_add_one k) (Finset.mem_sdiff.mp hc₁).2
        (Finset.mem_sdiff.mp hblk.1).1
      exact ⟨hblk.1, hv, (isIgnoredCol_iff_of_eq_succ T hblk.1 hv).mpr
        ⟨Nat.succ_pos k, by simpa using hc₁, by simp; omega⟩⟩
  · obtain ⟨hpos, hc₁, hv₁⟩ := (isIgnoredCol_iff_of_eq_succ T hc hv).mp hign
    have hhi := (lt_rowEndLt_iff T (x := v + 2) hc).mpr (by omega)
    cases r with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at hc₁ hv₁; rw [cutUpper_succ]
      exact ⟨(min_le_right _ _).trans
        (not_lt.mp ((lt_rowEndLt_iff T (x := v) hc₁).not.mpr (by omega))), hhi⟩

/-- Columns in `[rowEndLt T r (v + 1), cutUpper T v r)` are precisely the free `(v + 1)`s in
row `r`. -/
theorem mem_free_snd_iff (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    (rowEndLt T r (v + 1) ≤ j ∧ j < cutUpper T v r) ↔
      (r, j) ∈ outer.cells \ inner.cells ∧ T r j = v + 1 ∧ ¬ IsIgnoredCol T v j := by
  have h01 := rowEndLt_mono T r (Nat.le_succ v)
  have hu2 : cutUpper T v r ≤ rowEndLt T r (v + 2) := min_le_left _ _
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hc, hv, hn⟩ ↦ ?_⟩
  · have hblk := (inBlock_iff T v r j).mpr ⟨h01.trans hlo, hhi.trans_le hu2⟩
    have hv : T r j = v + 1 := by
      have := (lt_rowEndLt_iff T (x := v + 1) hblk.1).not.mp (not_lt.mpr hlo)
      have := hblk.2; omega
    exact ⟨hblk.1, hv, fun hi ↦
      absurd ((mem_ignored_snd_iff T v r j).mpr ⟨hblk.1, hv, hi⟩).1 (not_le.mpr hhi)⟩
  · have hhi := (lt_rowEndLt_iff T (x := v + 2) hc).mpr (by omega)
    exact ⟨not_lt.mp ((lt_rowEndLt_iff T (x := v + 1) hc).not.mpr (by omega)),
      not_le.mp fun hge ↦ hn ((mem_ignored_snd_iff T v r j).mp ⟨hge, hhi⟩).2.2⟩

end RowIntervals

/-! ### Classical Bender-Knuth involution on skew semistandard Young tableaux -/

section SkewBK

variable {inner outer : YoungDiagram}

private def skewBKEntry (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r j : ℕ) : ℕ :=
  if InBlock T v r j then (if j < bkCut T v r then v else v + 1) else T r j

/-- The **classical Bender-Knuth involution** `skewBK v` on skew semistandard Young tableaux. -/
def skewBK (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) :
    SkewSemistandardYoungTableau inner outer where
  entry := skewBKEntry v T
  le := T.le
  row_weak' {r j₁ j₂} hj h₁ h₂ := by
    have hc₁ := Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩
    have hc₂ := Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem le_rfl hj.le hin)⟩
    have hle := T.row_weak hj h₂; dsimp only [skewBKEntry]
    by_cases hb₁ : InBlock T v r j₁ <;> by_cases hb₂ : InBlock T v r j₂ <;>
      simp only [hb₁, hb₂, ↓reduceIte]
    · split_ifs <;> omega
    · have := hb₁.2; have : ¬ (T r j₂ = v ∨ T r j₂ = v + 1) := fun h ↦ hb₂ ⟨hc₂, h⟩
      split_ifs <;> omega
    · have := hb₂.2; have : ¬ (T r j₁ = v ∨ T r j₁ = v + 1) := fun h ↦ hb₁ ⟨hc₁, h⟩
      split_ifs <;> omega
    · exact hle
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have hc₁ := Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hc₂ := Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩
    have hlt := T.col_strict hi h₁ h₂; dsimp only [skewBKEntry]
    by_cases hb₁ : InBlock T v i₁ j <;> by_cases hb₂ : InBlock T v i₂ j <;>
      simp only [hb₁, hb₂, ↓reduceIte]
    · have hv₁ : T i₁ j = v := by have := hb₁.2; have := hb₂.2; omega
      have hv₂ : T i₂ j = v + 1 := by have := hb₁.2; have := hb₂.2; omega
      obtain rfl := col_succ_of_eq_succ T hc₁ hc₂ hv₁ hv₂
      have hj₁ : j < bkCut T v i₁ :=
        ((lt_rowEndLt_iff T (x := v + 2) hc₂).mpr (by omega)).trans_le
          ((le_max_right _ _).trans (cutLower_le_bkCut T v i₁))
      have hcu : cutUpper T v (i₁ + 1) ≤ rowEndLt T i₁ v := by
        rw [cutUpper_succ]; exact min_le_right _ _
      have hj₂ : ¬ j < bkCut T v (i₁ + 1) := not_lt.mpr <|
        (bkCut_le_cutUpper T v (i₁ + 1)).trans <| hcu.trans
          (not_lt.mp ((lt_rowEndLt_iff T (x := v) hc₁).not.mpr (by omega)))
      simp [hj₁, hj₂]
    · have := hb₁.2; have : ¬ (T i₂ j = v ∨ T i₂ j = v + 1) := fun h ↦ hb₂ ⟨hc₂, h⟩
      split_ifs <;> omega
    · have := hb₂.2; have : ¬ (T i₁ j = v ∨ T i₁ j = v + 1) := fun h ↦ hb₁ ⟨hc₁, h⟩
      split_ifs <;> omega
    · exact hlt
  zeros_inner' {r j} h := by
    have hb : ¬ InBlock T v r j := fun hb ↦ (Finset.mem_sdiff.mp hb.1).2 h
    simp only [skewBKEntry, hb, ↓reduceIte]; exact T.zeros_of_mem_inner h
  zeros' {r j} h := by
    have hb : ¬ InBlock T v r j := fun hb ↦ h (Finset.mem_sdiff.mp hb.1).1
    simp only [skewBKEntry, hb, ↓reduceIte]; exact T.zeros h

/-- Entrywise defining formula for `skewBK`. -/
theorem skewBK_def (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r j : ℕ) :
    skewBK v T r j =
      if InBlock T v r j then (if j < bkCut T v r then v else v + 1) else T r j := (rfl)

/-- Entrywise evaluation of `skewBK`. -/
theorem skewBK_apply (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r j : ℕ) :
    skewBK v T r j =
      if InBlock T v r j then (if j < bkCut T v r then v else v + 1) else T r j := (rfl)

/-- Value of `skewBK v T` on a cell in the `{v, v + 1}` block. -/
theorem skewBK_apply_of_inBlock (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) {r j : ℕ}
    (h : InBlock T v r j) : skewBK v T r j = if j < bkCut T v r then v else v + 1 := by
  simp only [skewBK_apply, h, ↓reduceIte]

/-- `skewBK v T` leaves entries outside the `{v, v + 1}` block unchanged. -/
theorem skewBK_apply_of_not_inBlock (v : ℕ) (T : SkewSemistandardYoungTableau inner outer)
    {r j : ℕ} (h : ¬ InBlock T v r j) : skewBK v T r j = T r j := by
  simp only [skewBK_apply, h, ↓reduceIte]

/-- `skewBK v T` fixes every entry in an ignored column. -/
theorem skewBK_apply_of_ignored (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) {r j : ℕ}
    (hign : IsIgnoredCol T v j) : skewBK v T r j = T r j := by
  by_cases hb : InBlock T v r j
  · rw [skewBK_apply_of_inBlock v T hb]
    rcases hb.2 with hv | hv
    · simp [((mem_ignored_fst_iff T v r j).mpr ⟨hb.1, hv, hign⟩).2.trans_le
        (cutLower_le_bkCut T v r), hv]
    · simp [not_lt.mpr ((bkCut_le_cutUpper T v r).trans
        ((mem_ignored_snd_iff T v r j).mpr ⟨hb.1, hv, hign⟩).1), hv]
  · exact skewBK_apply_of_not_inBlock v T hb

/-- `skewBK v` preserves membership in the `{v, v + 1}` block. -/
theorem inBlock_skewBK_iff (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r j : ℕ) :
    InBlock (skewBK v T) v r j ↔ InBlock T v r j := by
  by_cases hb : InBlock T v r j
  · refine iff_of_true ⟨hb.1, ?_⟩ hb; rw [skewBK_apply_of_inBlock v T hb]; split_ifs <;> simp
  · refine iff_of_false (fun hb' ↦ hb ⟨hb'.1, ?_⟩) hb
    simpa [skewBK_apply_of_not_inBlock v T hb] using hb'.2

private lemma rowEndLt_skewBK_of_or (v : ℕ) (T : SkewSemistandardYoungTableau inner outer)
    (r x : ℕ) (hx : x ≤ v ∨ v + 2 ≤ x) : rowEndLt (skewBK v T) r x = rowEndLt T r x := by
  rw [rowEndLt_def, rowEndLt_def, (skewBK v T).sum_range_rowCount, T.sum_range_rowCount]
  congr 1; refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  by_cases hb : InBlock T v r j
  · rw [skewBK_apply_of_inBlock v T hb]; have := hb.2; split_ifs <;> omega
  · rw [skewBK_apply_of_not_inBlock v T hb]

/-- `skewBK v` preserves `rowEndLt` for all thresholds `x ≤ v`. -/
theorem rowEndLt_skewBK_of_le (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r : ℕ)
    {x : ℕ} (hx : x ≤ v) : rowEndLt (skewBK v T) r x = rowEndLt T r x :=
  rowEndLt_skewBK_of_or v T r x (Or.inl hx)

/-- `skewBK v` preserves `rowEndLt` for all thresholds `x ≥ v + 2`. -/
theorem rowEndLt_skewBK_of_ge (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r : ℕ)
    {x : ℕ} (hx : v + 2 ≤ x) : rowEndLt (skewBK v T) r x = rowEndLt T r x :=
  rowEndLt_skewBK_of_or v T r x (Or.inr hx)

/-- After `skewBK v`, the `{v, v + 1}` splitting point in row `r` is `bkCut T v r`. -/
theorem rowEndLt_skewBK_succ (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r : ℕ) :
    rowEndLt (skewBK v T) r (v + 1) = bkCut T v r := by
  have hlo : inner.rowLen r ≤ bkCut T v r :=
    (rowLen_le_rowEndLt T r v).trans ((le_max_left _ _).trans (cutLower_le_bkCut T v r))
  have hhi : bkCut T v r ≤ outer.rowLen r :=
    (bkCut_le_cutUpper T v r).trans ((min_le_left _ _).trans (rowEndLt_le_rowLen T r (v + 2)))
  have hfilt : ((Finset.Ico (inner.rowLen r) (outer.rowLen r)).filter fun j ↦
      skewBK v T r j < v + 1) = Finset.Ico (inner.rowLen r) (bkCut T v r) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hj₁, hj₂⟩, hlt⟩ ↦ ⟨hj₁, ?_⟩, fun ⟨hj₁, hj₂⟩ ↦ ?_⟩
    · have hc := mem_sdiff_iff_rowLen.mpr ⟨hj₁, hj₂⟩
      by_cases hb : InBlock T v r j
      · rw [skewBK_apply_of_inBlock v T hb] at hlt; by_contra hge; simp [hge] at hlt
      · rw [skewBK_apply_of_not_inBlock v T hb] at hlt
        have : ¬ (T r j = v ∨ T r j = v + 1) := fun h ↦ hb ⟨hc, h⟩
        exact ((lt_rowEndLt_iff T (x := v) hc).mpr (by omega)).trans_le
          ((le_max_left _ _).trans (cutLower_le_bkCut T v r))
    · have hj_out := hj₂.trans_le hhi; refine ⟨⟨hj₁, hj_out⟩, ?_⟩
      by_cases hb : InBlock T v r j
      · rw [skewBK_apply_of_inBlock v T hb]; simp [hj₂]
      · rw [skewBK_apply_of_not_inBlock v T hb]
        have hc := mem_sdiff_iff_rowLen.mpr ⟨hj₁, hj_out⟩
        have := (lt_rowEndLt_iff T (x := v + 2) hc).mp <|
          hj₂.trans_le ((bkCut_le_cutUpper T v r).trans (min_le_left _ _))
        have : ¬ (T r j = v ∨ T r j = v + 1) := fun h ↦ hb ⟨hc, h⟩; omega
  rw [rowEndLt_def, (skewBK v T).sum_range_rowCount, hfilt, Nat.card_Ico]; omega

private lemma bkCut_skewBK (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (r : ℕ) :
    bkCut (skewBK v T) v r = rowEndLt T r (v + 1) := by
  have hlow : cutLower (skewBK v T) v r = cutLower T v r := by
    rw [cutLower_def, cutLower_def, rowEndLt_skewBK_of_le v T r le_rfl,
      rowEndLt_skewBK_of_ge v T (r + 1) le_rfl]
  have hhigh : cutUpper (skewBK v T) v r = cutUpper T v r := by
    cases r with
    | zero => rw [cutUpper_zero, cutUpper_zero, rowEndLt_skewBK_of_ge v T 0 le_rfl]
    | succ k =>
      rw [cutUpper_succ, cutUpper_succ, rowEndLt_skewBK_of_ge v T (k + 1) le_rfl,
        rowEndLt_skewBK_of_le v T k le_rfl]
  have := cutLower_le T v r; have := le_cutUpper T v r
  rw [bkCut_def, hlow, hhigh, rowEndLt_skewBK_succ, bkCut_def]; omega

/-- **Proposition 6.1, involution identity**: applying `skewBK v` twice returns
the original skew semistandard Young tableau. -/
@[simp, grind =]
theorem skewBK_skewBK (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) :
    skewBK v (skewBK v T) = T := by
  ext r j
  by_cases hb : InBlock T v r j
  · rw [skewBK_apply_of_inBlock v (skewBK v T) ((inBlock_skewBK_iff v T r j).mpr hb),
      bkCut_skewBK]
    have := lt_rowEndLt_iff T (x := v + 1) hb.1; have := hb.2; split_ifs <;> omega
  · rw [skewBK_apply_of_not_inBlock v (skewBK v T)
      (fun h ↦ hb ((inBlock_skewBK_iff v T r j).mp h)), skewBK_apply_of_not_inBlock v T hb]

/-- **Proposition 6.1**: `skewBK v` is an involution on skew semistandard Young
tableaux of any skew shape `outer / inner`. -/
theorem skewBK_involutive (inner outer : YoungDiagram) (v : ℕ) :
    Function.Involutive (skewBK (inner := inner) (outer := outer) v) :=
  skewBK_skewBK v

end SkewBK

/-! ### Agreement with `TauCeti`'s straight-shape Bender-Knuth involution -/

section StraightAgreement

private lemma rowEndLt_eq_rowCountLt_botEquiv {μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau ⊥ μ) (r x : ℕ) :
    rowEndLt T r x = (SkewSemistandardYoungTableau.botEquiv μ T).rowCountLt r x := by
  have hbot : (⊥ : YoungDiagram).rowLen r = 0 := by
    by_contra hne
    exact absurd (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
      (YoungDiagram.notMem_bot (r, 0))
  rw [rowEndLt_def, T.sum_range_rowCount, hbot, Nat.zero_add, Nat.Ico_zero_eq_range]
  have hfilt : ((Finset.range (μ.rowLen r)).filter fun j ↦ T r j < x) =
      (Finset.range (μ.rowLen r)).filter fun j ↦
        SkewSemistandardYoungTableau.botEquiv μ T r j < x :=
    Finset.filter_congr fun j _ ↦ by rw [SkewSemistandardYoungTableau.botEquiv_apply]
  rw [hfilt, (SkewSemistandardYoungTableau.botEquiv μ T).filter_lt_eq_range r x,
    Finset.card_range]

private def straightPrevBlockStart {μ : YoungDiagram} (S : SemistandardYoungTableau μ)
    (v : ℕ) : ℕ → ℕ
  | 0 => S.rowCountLt 0 (v + 2)
  | k + 1 => S.rowCountLt k v

private lemma benderKnuth_apply_of_inBlock_straight {μ : YoungDiagram}
    (S : SemistandardYoungTableau μ) (v : ℕ) {r j : ℕ} (h : S.InBlock v r j) :
    S.benderKnuth v r j =
      if j < max (S.rowCountLt r v) (S.rowCountLt (r + 1) (v + 2)) +
          min (S.rowCountLt r (v + 2)) (straightPrevBlockStart S v r) -
          S.rowCountLt r (v + 1)
      then v else v + 1 := by
  let cut : ℕ → ℕ := fun i ↦
    max (S.rowCountLt i v) (S.rowCountLt (i + 1) (v + 2)) +
      min (S.rowCountLt i (v + 2)) (straightPrevBlockStart S v i) - S.rowCountLt i (v + 1)
  have hlow : ∀ i,
      max (S.rowCountLt i v) (S.rowCountLt (i + 1) (v + 2)) ≤ S.rowCountLt i (v + 1) :=
    fun i ↦ max_le (S.rowCountLt_mono i (Nat.le_succ v)) (S.rowCountLt_succ_le i (v + 1))
  have hhigh : ∀ i, S.rowCountLt i (v + 1) ≤
      min (S.rowCountLt i (v + 2)) (straightPrevBlockStart S v i) := fun i ↦
    le_min (S.rowCountLt_mono i (Nat.le_succ (v + 1))) (by
      cases i with
      | zero => exact S.rowCountLt_mono 0 (Nat.le_succ (v + 1))
      | succ k => exact S.rowCountLt_succ_le k v)
  have hcut : S.IsCut v cut :=
    ⟨fun i ↦ by have := hhigh i; dsimp only [cut]; omega,
     fun i ↦ by have := hlow i; have := hhigh i; dsimp only [cut]; omega,
     fun i ↦ by have := hhigh i; dsimp only [cut]; omega,
     fun i ↦ by
       have := hlow (i + 1); have := hhigh (i + 1)
       dsimp only [cut, straightPrevBlockStart]; omega⟩
  have heq : S.benderKnuth v = S.recut v cut hcut := rfl
  rw [heq]; exact SemistandardYoungTableau.recut_apply_of_inBlock hcut h

/-- On straight shapes `⊥ / μ`, `skewBK` coincides with `SemistandardYoungTableau.benderKnuth`
via `SkewSemistandardYoungTableau.botEquiv`. -/
theorem botEquiv_skewBK (μ : YoungDiagram) (v : ℕ)
    (T : SkewSemistandardYoungTableau ⊥ μ) :
    SkewSemistandardYoungTableau.botEquiv μ (skewBK v T) =
      (SkewSemistandardYoungTableau.botEquiv μ T).benderKnuth v := by
  let S := SkewSemistandardYoungTableau.botEquiv μ T
  ext r j; rw [SkewSemistandardYoungTableau.botEquiv_apply]
  have hblk : InBlock T v r j ↔ S.InBlock v r j := by
    rw [inBlock_iff, S.inBlock_iff, rowEndLt_eq_rowCountLt_botEquiv,
      rowEndLt_eq_rowCountLt_botEquiv]
  by_cases hb : InBlock T v r j
  · rw [skewBK_apply_of_inBlock v T hb,
      benderKnuth_apply_of_inBlock_straight S v (hblk.mp hb), bkCut_def, cutLower_def]
    cases r <;> simp only [S, straightPrevBlockStart, cutUpper_zero, cutUpper_succ,
      rowEndLt_eq_rowCountLt_botEquiv, min_self]; rfl
  · rw [skewBK_apply_of_not_inBlock v T hb,
      S.benderKnuth_apply_of_not_inBlock v (fun h ↦ hb (hblk.mpr h)),
      SkewSemistandardYoungTableau.botEquiv_apply]

end StraightAgreement

/-! ### Proposition 6.2: agreement of `skewBK` and `genBK` -/

section AgreementWithGenBK

variable {inner outer : YoungDiagram}

/-- Canonical embedding of a 12-sst (`BoundedSkewSSYT 2`) into 12-rpps (`BoundedSkewRPP 2`). -/
def toBoundedSkewRPP (T : BoundedSkewSSYT 2 inner outer) : BoundedSkewRPP 2 inner outer :=
  ⟨SkewReversePlanePartition.ofSkewSSYT T.1, fun i j hc ↦ by
    rw [SkewReversePlanePartition.ofSkewSSYT_apply]; exact T.entry_lt hc⟩

/-- Evaluating `toBoundedSkewRPP T` recovers the entries of `T`. -/
@[simp, grind =] theorem toBoundedSkewRPP_apply (T : BoundedSkewSSYT 2 inner outer) (i j : ℕ) :
    (toBoundedSkewRPP T).1 i j = T.1 i j := SkewReversePlanePartition.ofSkewSSYT_apply T.1 i j

private lemma toBoundedSkewRPP_toTwelveTable_apply (T : BoundedSkewSSYT 2 inner outer)
    (i j : ℕ) : (toBoundedSkewRPP T).toTwelveTable i j = T.1 i j := by
  rw [BoundedSkewRPP.toTwelveTable_apply, toBoundedSkewRPP_apply]
private lemma rowEndLt_two_of_bounded (T : BoundedSkewSSYT 2 inner outer) (r : ℕ) :
    rowEndLt T.1 r 2 = outer.rowLen r := by
  have := rowLen_le_of_le T.1.le r
  rw [rowEndLt_def, T.1.sum_range_rowCount_of_forall_lt
    fun j hj₁ hj₂ ↦ T.entry_lt (mem_sdiff_iff_rowLen.mpr ⟨hj₁, hj₂⟩)]; omega
private lemma inBlock_zero_of_bounded (T : BoundedSkewSSYT 2 inner outer) {r j : ℕ}
    (hc : (r, j) ∈ outer.cells \ inner.cells) : InBlock T.1 0 r j :=
  ⟨hc, by have := T.entry_lt hc; omega⟩
private def skewBKZeroBounded (T : BoundedSkewSSYT 2 inner outer) :
    BoundedSkewSSYT 2 inner outer :=
  ⟨skewBK 0 T.1, fun r j hc ↦ by
    rw [skewBK_apply_of_inBlock 0 T.1 (inBlock_zero_of_bounded T hc)]; split_ifs <;> omega⟩

private lemma unique_row_of_mem_free (T : BoundedSkewSSYT 2 inner outer) {r j : ℕ}
    (hlo : cutLower T.1 0 r ≤ j) (hhi : j < cutUpper T.1 0 r) :
    (r, j) ∈ outer.cells \ inner.cells ∧ ¬ IsIgnoredCol T.1 0 j ∧
      ∀ r', (r', j) ∈ outer.cells \ inner.cells → r' = r := by
  have hpair : (r, j) ∈ outer.cells \ inner.cells ∧ ¬ IsIgnoredCol T.1 0 j := by
    by_cases hlt : j < rowEndLt T.1 r 1
    · have h := (mem_free_fst_iff T.1 0 r j).mp ⟨hlo, hlt⟩; exact ⟨h.1, h.2.2⟩
    · have h := (mem_free_snd_iff T.1 0 r j).mp ⟨not_lt.mp hlt, hhi⟩; exact ⟨h.1, h.2.2⟩
  refine ⟨hpair.1, hpair.2, fun r' hr' ↦ ?_⟩; by_contra hne
  have := T.entry_lt hpair.1; have := T.entry_lt hr'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := T.1.col_strict hlt (Finset.mem_sdiff.mp hr').2 (Finset.mem_sdiff.mp hpair.1).1
    exact hpair.2 ⟨⟨r', hr', by omega⟩, ⟨r, hpair.1, by omega⟩⟩
  · have := T.1.col_strict hgt (Finset.mem_sdiff.mp hpair.1).2 (Finset.mem_sdiff.mp hr').1
    exact hpair.2 ⟨⟨r, hpair.1, by omega⟩, ⟨r', hr', by omega⟩⟩

private lemma free_interval_of_not_ignored (T : BoundedSkewSSYT 2 inner outer) {r j : ℕ}
    (hc : (r, j) ∈ outer.cells \ inner.cells) (hnign : ¬ IsIgnoredCol T.1 0 j) :
    cutLower T.1 0 r ≤ j ∧ j < cutUpper T.1 0 r := by
  have hlt := T.entry_lt hc
  rcases show T.1 r j = 0 ∨ T.1 r j = 1 by omega with h0 | h1
  · have h := (mem_free_fst_iff T.1 0 r j).mpr ⟨hc, h0, hnign⟩
    exact ⟨h.1, h.2.trans_le (le_cutUpper T.1 0 r)⟩
  · have h := (mem_free_snd_iff T.1 0 r j).mpr ⟨hc, h1, hnign⟩
    exact ⟨(cutLower_le T.1 0 r).trans h.1, h.2⟩

private lemma sorted_binary_ico {f : ℕ → ℕ} {L U c : ℕ}
    (h01 : ∀ j, L ≤ j → j < U → f j = 0 ∨ f j = 1)
    (hstep : ∀ k, L ≤ k → k + 1 < U → ¬ (f k = 1 ∧ f (k + 1) = 0))
    (hcard : ((Finset.Ico L U).filter fun j ↦ f j = 0).card = c) :
    ∀ j, L ≤ j → j < U → f j = if j < L + c then 0 else 1 := by
  have hmono : ∀ a b, L ≤ a → a ≤ b → b < U → f a ≤ f b := fun a b ha hab hb ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := ih (by omega); have := h01 k (by omega) (by omega)
      have := h01 (k + 1) (by omega) hb; have := hstep k (by omega) hb; omega
  have hsub : ((Finset.Ico L U).filter fun j ↦ f j = 0) ⊆ Finset.Ico L (L + c) := by
    intro j hj; rw [Finset.mem_filter, Finset.mem_Ico] at hj; rw [Finset.mem_Ico]
    refine ⟨hj.1.1, ?_⟩; by_contra hge
    have hsub' : Finset.Ico L (j + 1) ⊆ (Finset.Ico L U).filter fun k ↦ f k = 0 := by
      intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_filter, Finset.mem_Ico]
      have := hmono k j hk.1 (by omega) hj.1.2; exact ⟨⟨hk.1, by omega⟩, by omega⟩
    have := Finset.card_le_card hsub'; rw [Nat.card_Ico, hcard] at this; omega
  have heq : ((Finset.Ico L U).filter fun j ↦ f j = 0) = Finset.Ico L (L + c) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico, hcard]; omega)
  intro j hj₁ hj₂
  have hiff : f j = 0 ↔ j < L + c := by
    have hmem : j ∈ (Finset.Ico L U).filter (fun k ↦ f k = 0) ↔ j ∈ Finset.Ico L (L + c) := by
      rw [heq]
    simpa [Finset.mem_filter, Finset.mem_Ico, hj₁, hj₂] using hmem
  rcases h01 j hj₁ hj₂ with h0 | h1
  · simp [hiff.mp h0, h0]
  · simp [show ¬ j < L + c from fun h ↦ by have := hiff.mpr h; omega, h1]

private def SameRowFreeCounts (T : BoundedSkewSSYT 2 inner outer)
    (P : BenignTable inner outer) : Prop :=
  (∀ r j, IsIgnoredCol T.1 0 j → P.1 r j = T.1 r j) ∧
    ∀ r, ((Finset.Ico (cutLower T.1 0 r) (cutUpper T.1 0 r)).filter fun j ↦ P.1 r j = 0).card =
      cutUpper T.1 0 r - rowEndLt T.1 r 1

private lemma resStar_of_sameRowFreeCounts (T : BoundedSkewSSYT 2 inner outer)
    (P : BenignTable inner outer) (hP : SameRowFreeCounts T P) :
    ResStar P (toBoundedSkewRPP (skewBKZeroBounded T)).toBenignTable := by
  let target := (toBoundedSkewRPP (skewBKZeroBounded T)).toBenignTable
  suffices h : ∀ n (Q : BenignTable inner outer), Q.1.ell = n → SameRowFreeCounts T Q →
      ResStar Q target from h P.1.ell P rfl hP
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQell hQ
    by_cases hinv : ∃ r k, cutLower T.1 0 r ≤ k ∧ k + 1 < cutUpper T.1 0 r ∧
        Q.1 r k = 1 ∧ Q.1 r (k + 1) = 0
    · obtain ⟨r, k, hk_lo, hk_hi, hQ1, hQ0⟩ := hinv
      obtain ⟨hck, hnk, huniq_k⟩ := unique_row_of_mem_free T hk_lo (by omega)
      obtain ⟨hck1, hnk1, huniq_k1⟩ := unique_row_of_mem_free T (by omega) hk_hi
      have hdesc : Q.1.IsDescent k :=
        (TwelveTable.isDescent_def Q.1 k).mpr ⟨r, hck, hck1, hQ1, hQ0⟩
      have hcol_k : Q.1.colType k = .onePure := (TwelveTable.colType_eq_onePure_iff Q.1 k).mpr
        ⟨⟨r, hck⟩, fun r' hr' ↦ (huniq_k r' hr') ▸ hQ1⟩
      have hcol_k1 : Q.1.colType (k + 1) = .zeroPure :=
        (TwelveTable.colType_eq_zeroPure_iff Q.1 (k + 1)).mpr
          ⟨⟨r, hck1⟩, fun r' hr' ↦ (huniq_k1 r' hr') ▸ hQ0⟩
      let Q' := BenignTable.res Q k hdesc
      have hQ'_k : Q'.1 r k = 0 := by simp [Q', BenignTable.res_def, hck, hcol_k, hcol_k1]
      have hQ'_k1 : Q'.1 r (k + 1) = 1 := by
        simp [Q', BenignTable.res_def, hck1, Nat.add_eq_left, hcol_k, hcol_k1]
      have hQ'_inv : SameRowFreeCounts T Q' := by
        refine ⟨fun i j hign ↦ ?_, fun r' ↦ ?_⟩
        · rw [BenignTable.res_eq_of_ne Q k hdesc i j (fun h ↦ hnk (h ▸ hign))
            (fun h ↦ hnk1 (h ▸ hign))]; exact hQ.1 i j hign
        · by_cases hrr' : r' = r
          · subst hrr'; rw [← hQ.2 r']
            refine Finset.card_nbij' (Equiv.swap k (k + 1)) (Equiv.swap k (k + 1))
              (fun j hj ↦ ?_) (fun j hj ↦ ?_)
              (fun _ _ ↦ Equiv.swap_apply_self _ _ _) (fun _ _ ↦ Equiv.swap_apply_self _ _ _)
            · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
              rcases eq_or_ne j k with rfl | hjk
              · rw [Equiv.swap_apply_left]; exact ⟨⟨by omega, hk_hi⟩, hQ0⟩
              · rcases eq_or_ne j (k + 1) with rfl | hjk1
                · omega
                · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk1]
                  rwa [BenignTable.res_eq_of_ne Q k hdesc r' j hjk hjk1] at hj
            · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
              rcases eq_or_ne j k with rfl | hjk
              · omega
              · rcases eq_or_ne j (k + 1) with rfl | hjk1
                · rw [Equiv.swap_apply_right]; exact ⟨⟨hk_lo, by omega⟩, hQ'_k⟩
                · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk1]
                  rwa [BenignTable.res_eq_of_ne Q k hdesc r' j hjk hjk1]
          · rw [← hQ.2 r']; refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
            rw [Finset.mem_Ico] at hj
            have huniq_j := (unique_row_of_mem_free T hj.1 hj.2).2.2
            rw [BenignTable.res_eq_of_ne Q k hdesc r' j
              (fun h ↦ hrr' (huniq_j r (h ▸ hck)).symm)
              (fun h ↦ hrr' (huniq_j r (h ▸ hck1)).symm)]
      exact ResStar.head (ResStep.res hdesc)
        (ih Q'.1.ell (hQell ▸ BenignTable.ell_res_lt Q k hdesc) Q' rfl hQ'_inv)
    · push Not at hinv
      have hEq : Q = target := BenignTable.ext fun r j ↦ by
        by_cases hc : (r, j) ∈ outer.cells \ inner.cells
        · rw [show target.1 r j = skewBK 0 T.1 r j from
            (BoundedSkewRPP.coe_toBenignTable _ ▸ toBoundedSkewRPP_toTwelveTable_apply _ r j)]
          by_cases hign : IsIgnoredCol T.1 0 j
          · rw [hQ.1 r j hign, skewBK_apply_of_ignored 0 T.1 hign]
          · obtain ⟨hlo, hhi⟩ := free_interval_of_not_ignored T hc hign
            have hsort := sorted_binary_ico (f := Q.1 r)
              (fun j' _ _ ↦ Q.1.entry_eq_zero_or_one r j')
              (fun k hk₁ hk₂ ⟨h1, h0⟩ ↦ hinv r k hk₁ hk₂ h1 h0) (hQ.2 r) j hlo hhi
            rw [hsort, skewBK_apply_of_inBlock 0 T.1 (inBlock_zero_of_bounded T hc), bkCut_def]
            have h1 := cutLower_le T.1 0 r; have h2 := le_cutUpper T.1 0 r
            simp only [Nat.zero_add] at h1 h2
            rw [show cutLower T.1 0 r + (cutUpper T.1 0 r - rowEndLt T.1 r 1) =
              cutLower T.1 0 r + cutUpper T.1 0 r - rowEndLt T.1 r 1 by omega]
        · rw [Q.1.zeros_of_notMem_sdiff hc, target.1.zeros_of_notMem_sdiff hc]
      exact hEq ▸ ResStar.refl target

/-- **Proposition 6.2, 12-sst case**: on every semistandard tableau `T` with entries in
`{0, 1}`, `BoundedSkewRPP.twelveBK` coincides with `skewBK 0`. -/
theorem twelveBK_ofBoundedSkewSSYT (T : BoundedSkewSSYT 2 inner outer) :
    (toBoundedSkewRPP T).twelveBK.1 = SkewReversePlanePartition.ofSkewSSYT (skewBK 0 T.1) := by
  let Trpp := toBoundedSkewRPP T
  have hflip : SameRowFreeCounts T (BenignTable.flipBenign Trpp.toBenignTable) := by
    refine ⟨fun r j hign ↦ ?_, fun r ↦ ?_⟩
    · have hmix : Trpp.toTwelveTable.colType j = .mixed :=
        (TwelveTable.colType_eq_mixed_iff Trpp.toTwelveTable j).mpr <| by
          simpa only [isIgnoredCol_def, Nat.zero_add, Trpp,
            toBoundedSkewRPP_toTwelveTable_apply] using hign
      rw [BenignTable.coe_flipBenign, BoundedSkewRPP.coe_toBenignTable,
        Trpp.toTwelveTable.flip_apply_mixed hmix, toBoundedSkewRPP_toTwelveTable_apply]
    · have hfilt : ((Finset.Ico (cutLower T.1 0 r) (cutUpper T.1 0 r)).filter fun j ↦
          (BenignTable.flipBenign Trpp.toBenignTable).1 r j = 0) =
          Finset.Ico (rowEndLt T.1 r 1) (cutUpper T.1 0 r) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
        have hlo1 := cutLower_le T.1 0 r
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hval⟩; refine ⟨?_, hhi⟩; by_contra hlt
          obtain ⟨hc, hv0, _⟩ := (mem_free_fst_iff T.1 0 r j).mp ⟨hlo, not_le.mp hlt⟩
          have huniq := (unique_row_of_mem_free T hlo hhi).2.2
          have hz : Trpp.toTwelveTable.colType j = .zeroPure :=
            (TwelveTable.colType_eq_zeroPure_iff Trpp.toTwelveTable j).mpr ⟨⟨r, hc⟩,
              fun r' hr' ↦ by rw [toBoundedSkewRPP_toTwelveTable_apply, huniq r' hr', hv0]⟩
          rw [BenignTable.coe_flipBenign, BoundedSkewRPP.coe_toBenignTable,
            Trpp.toTwelveTable.flip_apply_zeroPure hc hz] at hval; omega
        · rintro ⟨hlo, hhi⟩; refine ⟨⟨hlo1.trans hlo, hhi⟩, ?_⟩
          obtain ⟨hc, hv1, _⟩ := (mem_free_snd_iff T.1 0 r j).mp ⟨hlo, hhi⟩
          have huniq := (unique_row_of_mem_free T (hlo1.trans hlo) hhi).2.2
          have ho : Trpp.toTwelveTable.colType j = .onePure :=
            (TwelveTable.colType_eq_onePure_iff Trpp.toTwelveTable j).mpr ⟨⟨r, hc⟩,
              fun r' hr' ↦ by rw [toBoundedSkewRPP_toTwelveTable_apply, huniq r' hr', hv1]⟩
          rw [BenignTable.coe_flipBenign, BoundedSkewRPP.coe_toBenignTable,
            Trpp.toTwelveTable.flip_apply_onePure hc ho]
      rw [hfilt, Nat.card_Ico]
  have hnorm : Trpp.twelveBK = toBoundedSkewRPP (skewBKZeroBounded T) := by
    rw [BoundedSkewRPP.twelveBK_def]
    exact BenignTable.norm_eq_of_resStar (resStar_of_sameRowFreeCounts T _ hflip)
  exact congrArg Subtype.val hnorm

private def stripSSYT (T : SkewSemistandardYoungTableau inner outer) (v : ℕ) :
    BoundedSkewSSYT 2 ((SkewReversePlanePartition.ofSkewSSYT T).stripInner v)
      ((SkewReversePlanePartition.ofSkewSSYT T).stripOuter v) :=
  let R := SkewReversePlanePartition.ofSkewSSYT T
  ⟨{ entry := (R.extractStrip v).1
     le := (R.extractStrip v).1.le
     row_weak' := fun hj h₁ h₂ ↦ (R.extractStrip v).1.row_weak' hj h₁ h₂
     col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       have hc₁ := Finset.mem_sdiff.mpr ⟨(R.stripOuter v).up_left_mem hi.le le_rfl h₂, h₁⟩
       have hc₂ := Finset.mem_sdiff.mpr
         ⟨h₂, fun hin ↦ h₁ ((R.stripInner v).up_left_mem hi.le le_rfl hin)⟩
       rw [R.extractStrip_apply_of_mem_strip hc₁, R.extractStrip_apply_of_mem_strip hc₂]
       obtain ⟨hs₁, hv₁⟩ := SkewReversePlanePartition.mem_strip_sdiff_iff.mp hc₁
       obtain ⟨hs₂, hv₂⟩ := SkewReversePlanePartition.mem_strip_sdiff_iff.mp hc₂
       have hlt := T.col_strict hi (Finset.mem_sdiff.mp hs₁).2 (Finset.mem_sdiff.mp hs₂).1
       simp only [R, SkewReversePlanePartition.ofSkewSSYT_apply] at hv₁ hv₂ ⊢; omega
     zeros_inner' := fun h ↦ (R.extractStrip v).1.zeros_of_mem_inner h
     zeros' := fun h ↦ (R.extractStrip v).1.zeros h },
   (R.extractStrip v).2⟩

private lemma stripSSYT_apply (T : SkewSemistandardYoungTableau inner outer) (v r j : ℕ) :
    (stripSSYT T v).1 r j =
      ((SkewReversePlanePartition.ofSkewSSYT T).extractStrip v).1 r j := rfl

private lemma rowLen_eq_rowEndLt_of_iff (T : SkewSemistandardYoungTableau inner outer)
    (D : YoungDiagram) (r x : ℕ)
    (hD : ∀ j, (r, j) ∈ D ↔ (r, j) ∈ outer ∧ ((r, j) ∈ inner ∨ T r j < x)) :
    D.rowLen r = rowEndLt T r x := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    obtain ⟨ho, hi | hlt⟩ := (hD (rowEndLt T r x)).mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hgt))
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hi; have := rowLen_le_rowEndLt T r x; omega
    · have hc := mem_sdiff_iff_rowLen.mpr
        ⟨rowLen_le_rowEndLt T r x, YoungDiagram.mem_iff_lt_rowLen.mp ho⟩
      have := (lt_rowEndLt_iff T (x := x) hc).mpr hlt; omega
  · by_contra hgt
    have hj_lt : D.rowLen r < rowEndLt T r x := not_le.mp hgt
    have hnot : (r, D.rowLen r) ∉ D := fun hm ↦
      Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)
    have ho : (r, D.rowLen r) ∈ outer :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (hj_lt.trans_le (rowEndLt_le_rowLen T r x))
    by_cases hi : (r, D.rowLen r) ∈ inner
    · exact hnot ((hD _).mpr ⟨ho, Or.inl hi⟩)
    · exact hnot ((hD _).mpr ⟨ho, Or.inr
        ((lt_rowEndLt_iff T (x := x) (Finset.mem_sdiff.mpr ⟨ho, hi⟩)).mp hj_lt)⟩)

private lemma stripInner_rowLen_eq (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    ((SkewReversePlanePartition.ofSkewSSYT T).stripInner v).rowLen r = rowEndLt T r v :=
  rowLen_eq_rowEndLt_of_iff T _ r v fun j ↦ by
    rw [SkewReversePlanePartition.mem_stripInner, SkewReversePlanePartition.ofSkewSSYT_apply]

private lemma stripOuter_rowLen_eq (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    ((SkewReversePlanePartition.ofSkewSSYT T).stripOuter v).rowLen r = rowEndLt T r (v + 2) :=
  rowLen_eq_rowEndLt_of_iff T _ r (v + 2) fun j ↦ by
    rw [SkewReversePlanePartition.mem_stripOuter, SkewReversePlanePartition.ofSkewSSYT_apply]
    dsimp only
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, h.imp id fun hle ↦ by omega⟩,
      fun ⟨ho, h⟩ ↦ ⟨ho, h.imp id fun hlt ↦ by omega⟩⟩

private lemma rowEndLt_stripSSYT_one (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    rowEndLt (stripSSYT T v).1 r 1 = rowEndLt T r (v + 1) := by
  let R := SkewReversePlanePartition.ofSkewSSYT T
  have h1 : rowEndLt T r v ≤ rowEndLt T r (v + 1) := rowEndLt_mono T r (by omega)
  have h2 : rowEndLt T r (v + 1) ≤ rowEndLt T r (v + 2) := rowEndLt_mono T r (by omega)
  rw [rowEndLt_def, (stripSSYT T v).1.sum_range_rowCount, stripInner_rowLen_eq,
    stripOuter_rowLen_eq]
  have hfilt : ((Finset.Ico (rowEndLt T r v) (rowEndLt T r (v + 2))).filter fun j ↦
      (stripSSYT T v).1 r j < 1) = Finset.Ico (rowEndLt T r v) (rowEndLt T r (v + 1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
    have hval : ∀ hj₁ : rowEndLt T r v ≤ j, ∀ hj₂ : j < rowEndLt T r (v + 2),
        (stripSSYT T v).1 r j = T r j - v := fun hj₁ hj₂ ↦ by
      have hs : (r, j) ∈ (R.stripOuter v).cells \ (R.stripInner v).cells :=
        mem_sdiff_iff_rowLen.mpr ⟨(stripInner_rowLen_eq T v r).symm ▸ hj₁,
          (stripOuter_rowLen_eq T v r).symm ▸ hj₂⟩
      rw [stripSSYT_apply, R.extractStrip_apply_of_mem_strip hs,
        SkewReversePlanePartition.ofSkewSSYT_apply]
    constructor
    · rintro ⟨⟨hj₁, hj₂⟩, hlt⟩
      have := hval hj₁ hj₂; have hblk := (inBlock_iff T v r j).mpr ⟨hj₁, hj₂⟩; have := hblk.2
      exact ⟨hj₁, (lt_rowEndLt_iff T (x := v + 1) hblk.1).mpr (by omega)⟩
    · rintro ⟨hj₁, hj₂⟩; have hj₂' := hj₂.trans_le h2
      have := hval hj₁ hj₂'; have hblk := (inBlock_iff T v r j).mpr ⟨hj₁, hj₂'⟩
      have := (lt_rowEndLt_iff T (x := v + 1) hblk.1).mp hj₂; have := hblk.2
      exact ⟨⟨hj₁, hj₂'⟩, by omega⟩
  rw [hfilt, Nat.card_Ico]; omega

private lemma bkCut_stripSSYT (T : SkewSemistandardYoungTableau inner outer) (v r : ℕ) :
    bkCut (stripSSYT T v).1 0 r = bkCut T v r := by
  have h0 : ∀ k, rowEndLt (stripSSYT T v).1 k 0 = rowEndLt T k v := fun k ↦ by
    rw [rowEndLt_zero, stripInner_rowLen_eq]
  have h2 : ∀ k, rowEndLt (stripSSYT T v).1 k 2 = rowEndLt T k (v + 2) := fun k ↦ by
    rw [rowEndLt_two_of_bounded (stripSSYT T v), stripOuter_rowLen_eq]
  have hlow : cutLower (stripSSYT T v).1 0 r = cutLower T v r := by
    rw [cutLower_def, cutLower_def, h0 r, h2 (r + 1)]
  have hhigh : cutUpper (stripSSYT T v).1 0 r = cutUpper T v r := by
    cases r with
    | zero => rw [cutUpper_zero, cutUpper_zero, h2 0]
    | succ k => rw [cutUpper_succ, cutUpper_succ, h2 (k + 1), h0 k]
  rw [bkCut_def, bkCut_def, hlow, hhigh, rowEndLt_stripSSYT_one]

/-- **Proposition 6.2**: for every skew semistandard Young tableau `T` and index `v`,
the classical Bender-Knuth involution `skewBK v T` coincides with the generalized Bender-Knuth
involution `(ofSkewSSYT T).genBK v`. -/
theorem ofSkewSSYT_skewBK (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) :
    SkewReversePlanePartition.ofSkewSSYT (skewBK v T) =
      (SkewReversePlanePartition.ofSkewSSYT T).genBK v := by
  let R := SkewReversePlanePartition.ofSkewSSYT T
  have hextract : toBoundedSkewRPP (stripSSYT T v) = R.extractStrip v :=
    BoundedSkewRPP.ext fun r j _ ↦ by rw [toBoundedSkewRPP_apply, stripSSYT_apply]
  ext r j; rw [SkewReversePlanePartition.ofSkewSSYT_apply]
  by_cases hs : (r, j) ∈ (R.stripOuter v).cells \ (R.stripInner v).cells
  · have hb : InBlock T v r j := (inBlock_def T v r j).mpr <| by
      simpa only [R, SkewReversePlanePartition.ofSkewSSYT_apply] using
        SkewReversePlanePartition.mem_strip_sdiff_iff.mp hs
    rw [skewBK_apply_of_inBlock v T hb, R.genBK_apply_of_mem_strip hs, ← hextract,
      twelveBK_ofBoundedSkewSSYT (stripSSYT T v), SkewReversePlanePartition.ofSkewSSYT_apply,
      skewBK_apply_of_inBlock 0 (stripSSYT T v).1 (inBlock_zero_of_bounded (stripSSYT T v) hs),
      bkCut_stripSSYT T v r]
    split_ifs <;> omega
  · have hnb : ¬ InBlock T v r j := fun hb ↦
      hs (SkewReversePlanePartition.mem_strip_sdiff_iff.mpr (by
        simpa only [R, SkewReversePlanePartition.ofSkewSSYT_apply] using
          (inBlock_def T v r j).mp hb))
    rw [skewBK_apply_of_not_inBlock v T hnb, R.genBK_apply_of_notMem_strip hs,
      SkewReversePlanePartition.ofSkewSSYT_apply]

/-- `skewBK v` exchanges the multiplicities of `v` and `v + 1` and preserves all other letter
multiplicities in `T.content`. -/
theorem content_skewBK (v : ℕ) (T : SkewSemistandardYoungTableau inner outer) (k : ℕ) :
    (skewBK v T).content k = T.content (Equiv.swap v (v + 1) k) := by
  rw [← SkewReversePlanePartition.ircont_ofSkewSSYT, ofSkewSSYT_skewBK,
    SkewReversePlanePartition.ircont_genBK_apply, SkewReversePlanePartition.ircont_ofSkewSSYT]

end AgreementWithGenBK

end Papers.arxiv_1509_03803
