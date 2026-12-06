module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Perm

/-!
# Pan Galactic Solitaire

This module formalizes Section 5 (Pan Galactic Solitaire) of Doyle and Qiu, *Division by four*
(`arXiv:1504.01402v1`), proved under standard Lean axioms:

Single-card Ship Out moves on `SolitaireBoard n m := Equiv.Perm (Fin n × Fin m)` (including
`Solitaire52 := SolitaireBoard 4 13`):
- `solitaireMove_suit_symm`: invariance of rules, fixed columns, and won boards under suit
  permutations `Equiv.Perm (Fin n)`.
- `solitaireMove_home_row_preserved` and `solitaire_fixed_column_preserved`: once a card reaches
  its suit-appropriate row it remains in that row, and once a column is fixed every card in that
  column is locked forever.
- `solitaire_wellFounded_iff`: complete classification showing termination holds for all initial
  deals if and only if `n ≤ 2 ∨ m ≤ 1`, with positive termination proofs for `n ≤ 2` and `m ≤ 1`
  and explicit 6-cycles when `3 ≤ n` and `2 ≤ m` (including `Solitaire52`).
- Explicit winning move sequences and counterexamples on `SolitaireBoard 4 2` and `Solitaire52`.

## Main declarations

- `SolitaireBoard`, `Solitaire52`, `IsFixedColumn`, `IsWonBoard`, `SolitaireMove`,
  `solitaireMove_of_swap`, `solitaireMove_target_apply`
- `solitaireSuitConjugate`, `isFixedColumn_suit_symm`, `isWonBoard_suit_symm`,
  `solitaireMove_suit_symm`
- `solitaireHomeCards`, `solitaireMove_home_row_preserved`,
  `solitaire_reachable_home_row_preserved`, `solitaireMove_homeCards_subset`,
  `solitaire_reachable_homeCards_subset`
- `solitaireMove_fixed_column_spot`, `solitaire_reachable_fixed_column_spot`,
  `solitaire_fixed_column_preserved`, `solitaire_won_no_move`
- `solitaire_wellFounded_of_le_two`, `solitaire_wellFounded_of_le_one`,
  `solitaire_not_wellFounded_of_three_le_of_two_le`, `solitaire_not_wellFounded_52`,
  `solitaire_wellFounded_iff`
- `solitaire_single_spot_not_locked`, `solitaire_win_example_4x2`, `solitaire_win_example_52`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 5 (Pan Galactic Solitaire): Pan Galactic Solitaire rules, suit symmetry, fixed
    columns, and dynamics.
-/

public section

open Function Set

namespace Papers.arxiv_1504_01402

/-! ### Pan Galactic Solitaire -/

section PanGalacticSolitaire

/-- A Pan Galactic Solitaire board with `n` suits and `m` ranks. -/
abbrev SolitaireBoard (n m : ℕ) : Type :=
  Equiv.Perm (Fin n × Fin m)

/-- The standard 52-card Pan Galactic Solitaire board with 4 suits and 13 ranks. -/
abbrev Solitaire52 : Type :=
  SolitaireBoard 4 13

/-- Column `r` of `board` is fixed when all `n` cards in column `r` have the same rank `x` and each
card sits in its suit-appropriate spot `(i, r)`. -/
@[expose] def IsFixedColumn {n m : ℕ} (board : SolitaireBoard n m) (r : Fin m) : Prop :=
  ∃ x : Fin m, ∀ i : Fin n, board (i, r) = (i, x)

/-- Decidability of `IsFixedColumn board r`. -/
instance instDecidableIsFixedColumn {n m : ℕ} (board : SolitaireBoard n m) (r : Fin m) :
    Decidable (IsFixedColumn board r) :=
  Fintype.decidableExistsFintype

@[simp, grind =]
theorem isFixedColumn_iff {n m : ℕ} (board : SolitaireBoard n m) (r : Fin m) :
    IsFixedColumn board r ↔ ∃ x : Fin m, ∀ i : Fin n, board (i, r) = (i, x) :=
  Iff.rfl

/-- A board is won when every column `r : Fin m` is fixed. -/
@[expose] def IsWonBoard {n m : ℕ} (board : SolitaireBoard n m) : Prop :=
  ∀ r : Fin m, IsFixedColumn board r

/-- Decidability of `IsWonBoard board`. -/
instance instDecidableIsWonBoard {n m : ℕ} (board : SolitaireBoard n m) :
    Decidable (IsWonBoard board) :=
  Fintype.decidableForallFintype

@[simp, grind =]
theorem isWonBoard_iff {n m : ℕ} (board : SolitaireBoard n m) :
    IsWonBoard board ↔ ∀ r : Fin m, IsFixedColumn board r :=
  Iff.rfl

/-- Single-card Ship Out move in Pan Galactic Solitaire: if in column `r`, card `(s, x)` sits at
`(s, r)` and card `(s, y)` sits at `(i, r)` with `i ≠ s`, we swap `(i, r)` with `board.symm (i, x)`.
-/
def SolitaireMove {n m : ℕ} (board board' : SolitaireBoard n m) : Prop :=
  ∃ (s : Fin n) (r : Fin m) (i : Fin n) (x y : Fin m),
    i ≠ s ∧
    board (s, r) = (s, x) ∧
    board (i, r) = (s, y) ∧
    board' = board * Equiv.swap (i, r) (board.symm (i, x))

@[simp, grind =]
theorem solitaireMove_iff {n m : ℕ} (board board' : SolitaireBoard n m) :
    SolitaireMove board board' ↔
      ∃ (s : Fin n) (r : Fin m) (i : Fin n) (x y : Fin m),
        i ≠ s ∧
        board (s, r) = (s, x) ∧
        board (i, r) = (s, y) ∧
        board' = board * Equiv.swap (i, r) (board.symm (i, x)) :=
  Iff.rfl

/-- Constructor for a `SolitaireMove` when the spot `q` holding `(i, x)` is given explicitly. -/
theorem solitaireMove_of_swap {n m : ℕ} {board : SolitaireBoard n m}
    (s : Fin n) (r : Fin m) (i : Fin n) (x y : Fin m) (q : Fin n × Fin m)
    (his : i ≠ s) (hs : board (s, r) = (s, x)) (hi : board (i, r) = (s, y))
    (hq : board q = (i, x)) :
    SolitaireMove board (board * Equiv.swap (i, r) q) := by
  have hsymm : board.symm (i, x) = q := board.symm_apply_eq.mpr hq.symm
  exact ⟨s, r, i, x, y, his, hs, hi, by rw [hsymm]⟩

/-- After swapping `(i, r)` with `board.symm (i, x)`, spot `(i, r)` holds `(i, x)`. -/
theorem solitaireMove_target_apply {n m : ℕ} (board : SolitaireBoard n m)
    (i : Fin n) (r : Fin m) (x : Fin m) :
    (board * Equiv.swap (i, r) (board.symm (i, x))) (i, r) = (i, x) := by
  simp

/-- Conjugating a board by a suit permutation `σ : Equiv.Perm (Fin n)` relabels both card suits and
row indices by `σ`. -/
@[expose] def solitaireSuitConjugate {n m : ℕ}
    (σ : Equiv.Perm (Fin n)) (board : SolitaireBoard n m) :
    SolitaireBoard n m :=
  Equiv.permCongr (Equiv.prodCongr σ (Equiv.refl (Fin m))) board

@[simp]
theorem solitaireSuitConjugate_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (board : SolitaireBoard n m) (i : Fin n) (r : Fin m) :
    solitaireSuitConjugate σ board (i, r) =
      (σ (board (σ.symm i, r)).1, (board (σ.symm i, r)).2) :=
  rfl

@[simp]
theorem solitaireSuitConjugate_symm_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (board : SolitaireBoard n m) (i : Fin n) (r : Fin m) :
    (solitaireSuitConjugate σ board).symm (i, r) =
      (σ (board.symm (σ.symm i, r)).1, (board.symm (σ.symm i, r)).2) :=
  rfl

/-- Suit symmetry preserves fixed columns. -/
theorem isFixedColumn_suit_symm {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (board : SolitaireBoard n m) (r : Fin m) :
    IsFixedColumn (solitaireSuitConjugate σ board) r ↔ IsFixedColumn board r := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i ↦ ?_⟩
    have h := hx (σ i)
    simp only [solitaireSuitConjugate_apply, σ.symm_apply_apply] at h
    exact Prod.ext (σ.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i ↦ by simp [hx (σ.symm i)]⟩

/-- Suit symmetry preserves won boards. -/
theorem isWonBoard_suit_symm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (board : SolitaireBoard n m) :
    IsWonBoard (solitaireSuitConjugate σ board) ↔ IsWonBoard board :=
  forall_congr' (fun r ↦ isFixedColumn_suit_symm σ board r)

private lemma prodSwap_conj {n m : ℕ} (τ : Equiv.Perm (Fin n)) (a b y : Fin n × Fin m) :
    Equiv.swap (τ a.1, a.2) (τ b.1, b.2) y =
      (τ (Equiv.swap a b (τ.symm y.1, y.2)).1, (Equiv.swap a b (τ.symm y.1, y.2)).2) := by
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; rcases y with ⟨y₁, y₂⟩
  simp only [Equiv.swap_apply_def, Prod.mk.injEq, τ.symm_apply_eq]
  split_ifs <;> exact Prod.ext (by simp) rfl

/-- Suit symmetry conjugates legal moves. -/
theorem solitaireMove_suit_symm {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (board board' : SolitaireBoard n m) :
    SolitaireMove (solitaireSuitConjugate σ board) (solitaireSuitConjugate σ board') ↔
      SolitaireMove board board' := by
  have step : ∀ (τ : Equiv.Perm (Fin n)) (b b' : SolitaireBoard n m),
      SolitaireMove b b' →
      SolitaireMove (solitaireSuitConjugate τ b) (solitaireSuitConjugate τ b') := by
    rintro τ b _ ⟨s, r, i, x, y, his, hs, hi, rfl⟩
    refine ⟨τ s, r, τ i, x, y, fun h ↦ his (τ.injective h), ?_, ?_, ?_⟩
    · simp [hs]
    · simp [hi]
    · ext p : 1
      rcases p with ⟨j, c⟩
      have hsw := prodSwap_conj τ (i, r) (b.symm (i, x)) (j, c)
      dsimp only at hsw
      change (solitaireSuitConjugate τ (b * Equiv.swap (i, r) (b.symm (i, x)))) (j, c) =
        (solitaireSuitConjugate τ b)
          (Equiv.swap (τ i, r) ((solitaireSuitConjugate τ b).symm (τ i, x)) (j, c))
      have hs_eq : Equiv.swap (τ i, r) ((solitaireSuitConjugate τ b).symm (τ i, x)) =
          Equiv.swap (τ i, r) (τ (b.symm (i, x)).1, (b.symm (i, x)).2) := by simp
      rw [hs_eq, hsw]
      simp [solitaireSuitConjugate_apply, Equiv.Perm.mul_apply]
  constructor
  · intro h
    have hback := step σ.symm (solitaireSuitConjugate σ board) (solitaireSuitConjugate σ board') h
    have hid : ∀ b : SolitaireBoard n m,
        solitaireSuitConjugate σ.symm (solitaireSuitConjugate σ b) = b := fun b ↦ by
      ext ⟨j, c⟩ <;> simp
    rwa [hid board, hid board'] at hback
  · exact step σ board board'

/-- Cards currently placed in their suit-appropriate row: `{ c | (board.symm c).1 = c.1 }`. -/
def solitaireHomeCards {n m : ℕ} (board : SolitaireBoard n m) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun c : Fin n × Fin m ↦ (board.symm c).1 = c.1

@[simp]
theorem mem_solitaireHomeCards {n m : ℕ} (board : SolitaireBoard n m) (c : Fin n × Fin m) :
    c ∈ solitaireHomeCards board ↔ (board.symm c).1 = c.1 := by
  simp [solitaireHomeCards]

/-- Every card that has reached its suit-appropriate row `s` stays in row `s` after any move. -/
theorem solitaireMove_home_row_preserved {n m : ℕ} {board board' : SolitaireBoard n m}
    (h : SolitaireMove board board') {s : Fin n} {r : Fin m} {x : Fin m}
    (hsr : board (s, r) = (s, x)) :
    ∃ r' : Fin m, board' (s, r') = (s, x) := by
  obtain ⟨s', r', i', x', y', his', _, hi', rfl⟩ := h
  by_cases hix : (i', x') = (s, x)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hix
    exact ⟨r', solitaireMove_target_apply board i' r' x'⟩
  · refine ⟨r, ?_⟩
    have hp1 : (s, r) ≠ (i', r') := by
      intro hpeq; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpeq
      exact his' (Prod.ext_iff.mp (hi'.symm.trans hsr)).1.symm
    have hp2 : (s, r) ≠ board.symm (i', x') := fun hpeq ↦
      hix (hsr.symm.trans ((congrArg board hpeq).trans (by simp))).symm
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp1 hp2, hsr]

/-- Across any finite sequence of moves, every card that has reached its suit-appropriate row `s`
stays in row `s`. -/
theorem solitaire_reachable_home_row_preserved {n m : ℕ} {board board' : SolitaireBoard n m}
    (h : Relation.ReflTransGen SolitaireMove board board') {s : Fin n} {r : Fin m} {x : Fin m}
    (hsr : board (s, r) = (s, x)) :
    ∃ r' : Fin m, board' (s, r') = (s, x) := by
  induction h generalizing r with
  | refl => exact ⟨r, hsr⟩
  | tail _ hstep ih => obtain ⟨r₁, hr₁⟩ := ih hsr; exact solitaireMove_home_row_preserved hstep hr₁

/-- The set of cards in their suit-appropriate row is monotone non-decreasing on every move. -/
theorem solitaireMove_homeCards_subset {n m : ℕ} {board board' : SolitaireBoard n m}
    (h : SolitaireMove board board') :
    solitaireHomeCards board ⊆ solitaireHomeCards board' := by
  rintro ⟨s, x⟩ hc
  rw [mem_solitaireHomeCards] at hc ⊢
  have hbr : board (s, (board.symm (s, x)).2) = (s, x) := by
    calc board (s, (board.symm (s, x)).2)
        = board ((board.symm (s, x)).1, (board.symm (s, x)).2) := by rw [hc]
      _ = board (board.symm (s, x)) := rfl
      _ = (s, x) := board.apply_symm_apply (s, x)
  obtain ⟨r', hr'⟩ := solitaireMove_home_row_preserved h hbr
  have hsymm : board'.symm (s, x) = (s, r') := board'.symm_apply_eq.mpr hr'.symm
  rw [hsymm]

/-- Across any finite sequence of moves, `solitaireHomeCards` is monotone non-decreasing. -/
theorem solitaire_reachable_homeCards_subset {n m : ℕ} {board board' : SolitaireBoard n m}
    (h : Relation.ReflTransGen SolitaireMove board board') :
    solitaireHomeCards board ⊆ solitaireHomeCards board' := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hstep ih => exact ih.trans (solitaireMove_homeCards_subset hstep)

/-- Once column `r` is fixed, every spot `(i, r)` in column `r` is invariant under any move. -/
theorem solitaireMove_fixed_column_spot {n m : ℕ} {board board' : SolitaireBoard n m}
    {r : Fin m} (hfix : IsFixedColumn board r) (hmove : SolitaireMove board board')
    (i : Fin n) :
    board' (i, r) = board (i, r) := by
  obtain ⟨x, hx⟩ := hfix
  obtain ⟨s', r', i', x', y', his', hs', hi', rfl⟩ := hmove
  have hr_ne : r ≠ r' := by
    rintro rfl; exact his' (congrArg Prod.fst ((hx i').symm.trans hi'))
  have hp1 : (i, r) ≠ (i', r') := fun h ↦ hr_ne (Prod.ext_iff.mp h).2
  have hp2 : (i, r) ≠ board.symm (i', x') := by
    intro h
    have hcard : (i, x) = (i', x') := by
      calc (i, x) = board (i, r) := (hx i).symm
        _ = board (board.symm (i', x')) := congrArg board h
        _ = (i', x') := board.apply_symm_apply _
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hcard
    exact hr_ne (Prod.ext_iff.mp (board.injective ((hx s').trans hs'.symm))).2
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp1 hp2]

/-- Across any finite sequence of moves, every spot in a fixed column `r` remains unchanged. -/
theorem solitaire_reachable_fixed_column_spot {n m : ℕ} {board board' : SolitaireBoard n m}
    {r : Fin m} (hfix : IsFixedColumn board r)
    (hreach : Relation.ReflTransGen SolitaireMove board board') (i : Fin n) :
    board' (i, r) = board (i, r) := by
  induction hreach generalizing i with
  | refl => rfl
  | @tail b_mid _ _ hstep ih =>
    obtain ⟨x, hx⟩ := hfix
    exact (solitaireMove_fixed_column_spot ⟨x, fun j ↦ (ih j).trans (hx j)⟩ hstep i).trans (ih i)

/-- Once a column `r` is fixed, it remains fixed across any finite sequence of legal moves. -/
theorem solitaire_fixed_column_preserved {n m : ℕ} {board board' : SolitaireBoard n m}
    {r : Fin m} (hfix : IsFixedColumn board r)
    (hreach : Relation.ReflTransGen SolitaireMove board board') :
    IsFixedColumn board' r := by
  obtain ⟨x, hx⟩ := hfix
  exact ⟨x, fun i ↦ (solitaire_reachable_fixed_column_spot ⟨x, hx⟩ hreach i).trans (hx i)⟩

/-- No legal move can be made on a won board. -/
theorem solitaire_won_no_move {n m : ℕ} {board board' : SolitaireBoard n m}
    (hwon : IsWonBoard board) :
    ¬ SolitaireMove board board' := by
  rintro ⟨s, r, i, x, y, his, _, hi, _⟩
  obtain ⟨z, hz⟩ := hwon r
  exact his (congrArg Prod.fst ((hz i).symm.trans hi))

private def solitaireFixedCols {n m : ℕ} (board : SolitaireBoard n m) : Finset (Fin m) :=
  Finset.univ.filter fun r : Fin m ↦ IsFixedColumn board r

private lemma mem_solitaireFixedCols {n m : ℕ} (board : SolitaireBoard n m) (r : Fin m) :
    r ∈ solitaireFixedCols board ↔ IsFixedColumn board r := by
  simp [solitaireFixedCols]

private def solitaireMeasure {n m : ℕ} (board : SolitaireBoard n m) : ℕ :=
  (n * m - (solitaireHomeCards board).card) * (m + 1) + (m - (solitaireFixedCols board).card)

private lemma solitaireMove_strict_of_le_two {n m : ℕ} (hn : n ≤ 2)
    {board board' : SolitaireBoard n m} (h : SolitaireMove board board') :
    solitaireMeasure board' < solitaireMeasure board := by
  have hhome_le := Finset.card_le_card (solitaireMove_homeCards_subset h)
  have hhome_bound : (solitaireHomeCards board').card ≤ n * m := by
    have := Finset.card_le_univ (solitaireHomeCards board')
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hcol_bound : (solitaireFixedCols board').card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (solitaireFixedCols board')
  by_cases hlt : (solitaireHomeCards board).card < (solitaireHomeCards board').card
  · dsimp only [solitaireMeasure]
    have h1 : n * m - (solitaireHomeCards board').card + 1 ≤
        n * m - (solitaireHomeCards board).card := by omega
    have h2 : (n * m - (solitaireHomeCards board').card + 1) * (m + 1) ≤
        (n * m - (solitaireHomeCards board).card) * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) h1
    have h3 : (n * m - (solitaireHomeCards board').card + 1) * (m + 1) =
        (n * m - (solitaireHomeCards board').card) * (m + 1) + (m + 1) :=
      Nat.add_one_mul _ _
    omega
  · have heq : (solitaireHomeCards board').card = (solitaireHomeCards board).card :=
      le_antisymm (not_lt.mp hlt) hhome_le
    obtain ⟨s, r, i, x, y, his, hs, hi, rfl⟩ := h
    set board' := board * Equiv.swap (i, r) (board.symm (i, x))
    have hin_ix : (i, x) ∈ solitaireHomeCards board' := by
      rw [mem_solitaireHomeCards]
      have hsymm : board'.symm (i, x) = (i, r) :=
        board'.symm_apply_eq.mpr (solitaireMove_target_apply board i r x).symm
      rw [hsymm]
    have hssub : solitaireHomeCards board = solitaireHomeCards board' :=
      Finset.eq_of_subset_of_card_le
        (solitaireMove_homeCards_subset ⟨s, r, i, x, y, his, hs, hi, rfl⟩) heq.le
    have hix_old : (i, x) ∈ solitaireHomeCards board := hssub ▸ hin_ix
    rw [mem_solitaireHomeCards] at hix_old
    have hr'_eq : board.symm (i, x) = (i, (board.symm (i, x)).2) := Prod.ext hix_old rfl
    have hr_not_fixed : r ∉ solitaireFixedCols board := by
      rw [mem_solitaireFixedCols]; rintro ⟨z, hz⟩
      exact his (congrArg Prod.fst ((hz i).symm.trans hi))
    have hr_fixed : r ∈ solitaireFixedCols board' := by
      rw [mem_solitaireFixedCols]
      refine ⟨x, fun j ↦ ?_⟩
      have hj : j = s ∨ j = i := by omega
      rcases hj with rfl | rfl
      · have hp1 : (j, r) ≠ (i, r) := fun hpeq ↦ his (Prod.ext_iff.mp hpeq).1.symm
        have hp2 : (j, r) ≠ board.symm (i, x) := by
          rw [hr'_eq]; exact fun hpeq ↦ his (Prod.ext_iff.mp hpeq).1.symm
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp1 hp2, hs]
      · exact solitaireMove_target_apply board j r x
    have hcol_sub : solitaireFixedCols board ⊆ solitaireFixedCols board' := fun c hc ↦ by
      rw [mem_solitaireFixedCols] at hc ⊢
      exact solitaire_fixed_column_preserved hc
        (Relation.ReflTransGen.single ⟨s, r, i, x, y, his, hs, hi, rfl⟩)
    have hcol_lt : (solitaireFixedCols board).card < (solitaireFixedCols board').card :=
      Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset hcol_sub).mpr ⟨r, hr_fixed, hr_not_fixed⟩)
    dsimp only [solitaireMeasure]; rw [heq]; omega

/-- **Termination for `n ≤ 2` suits**: when `n ≤ 2`, every sequence of Pan Galactic Solitaire moves
terminates in finitely many steps. -/
theorem solitaire_wellFounded_of_le_two {n m : ℕ} (hn : n ≤ 2) :
    WellFounded (fun b' b : SolitaireBoard n m ↦ SolitaireMove b b') :=
  Subrelation.wf (fun h ↦ solitaireMove_strict_of_le_two hn h)
    (InvImage.wf solitaireMeasure Nat.lt_wfRel.wf)

private lemma solitaireMove_strict_of_le_one {n m : ℕ} (hm : m ≤ 1)
    {board board' : SolitaireBoard n m} (h : SolitaireMove board board') :
    n * m - (solitaireHomeCards board').card < n * m - (solitaireHomeCards board).card := by
  have hhome_bound : (solitaireHomeCards board').card ≤ n * m := by
    have := Finset.card_le_univ (solitaireHomeCards board')
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  obtain ⟨s, r, i, x, y, his, hs, hi, rfl⟩ := h
  set board' := board * Equiv.swap (i, r) (board.symm (i, x))
  have hin_ix : (i, x) ∈ solitaireHomeCards board' := by
    rw [mem_solitaireHomeCards]
    have hsymm : board'.symm (i, x) = (i, r) :=
      board'.symm_apply_eq.mpr (solitaireMove_target_apply board i r x).symm
    rw [hsymm]
  have hnot_ix : (i, x) ∉ solitaireHomeCards board := by
    rw [mem_solitaireHomeCards]; intro hix
    have hr_sub : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hpeq : board.symm (i, x) = (i, r) := Prod.ext hix (Subsingleton.elim _ _)
    have hcard : (i, x) = (s, y) := by
      calc (i, x) = board (board.symm (i, x)) := (board.apply_symm_apply (i, x)).symm
        _ = board (i, r) := congrArg board hpeq
        _ = (s, y) := hi
    exact his (Prod.ext_iff.mp hcard).1
  have hlt : (solitaireHomeCards board).card < (solitaireHomeCards board').card :=
    Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset
        (solitaireMove_homeCards_subset ⟨s, r, i, x, y, his, hs, hi, rfl⟩)).mpr
        ⟨(i, x), hin_ix, hnot_ix⟩)
  omega

/-- **Termination for `m ≤ 1` racks**: when `m ≤ 1`, every sequence of Pan Galactic Solitaire
moves terminates in finitely many steps. -/
theorem solitaire_wellFounded_of_le_one {n m : ℕ} (hm : m ≤ 1) :
    WellFounded (fun b' b : SolitaireBoard n m ↦ SolitaireMove b b') :=
  Subrelation.wf (fun h ↦ solitaireMove_strict_of_le_one hm h)
    (InvImage.wf (fun b : SolitaireBoard n m ↦ n * m - (solitaireHomeCards b).card)
      Nat.lt_wfRel.wf)

private lemma swap_row_apply_ne {n m : ℕ} {s j : Fin n} (h : j ≠ s) (r₀ r₁ r : Fin m) :
    Equiv.swap (s, r₀) (s, r₁) (j, r) = (j, r) :=
  Equiv.swap_apply_of_ne_of_ne (fun e ↦ h (Prod.ext_iff.mp e).1)
    (fun e ↦ h (Prod.ext_iff.mp e).1)

private lemma swap_row_comm {n m : ℕ} {s₁ s₂ : Fin n} (hs : s₁ ≠ s₂) (r₀ r₁ : Fin m)
    (p : Fin n × Fin m) :
    Equiv.swap (s₁, r₀) (s₁, r₁) (Equiv.swap (s₂, r₀) (s₂, r₁) p) =
      Equiv.swap (s₂, r₀) (s₂, r₁) (Equiv.swap (s₁, r₀) (s₁, r₁) p) := by
  rcases p with ⟨j, c⟩
  by_cases hj1 : j = s₁
  · subst hj1
    rw [swap_row_apply_ne hs]
    rcases eq_or_ne c r₀ with rfl | hc0
    · rw [Equiv.swap_apply_left, swap_row_apply_ne hs]
    · rcases eq_or_ne c r₁ with rfl | hc1
      · rw [Equiv.swap_apply_right, swap_row_apply_ne hs]
      · have hne : (j, c) ≠ (j, r₀) ∧ (j, c) ≠ (j, r₁) :=
          ⟨fun e ↦ hc0 (Prod.ext_iff.mp e).2, fun e ↦ hc1 (Prod.ext_iff.mp e).2⟩
        rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, swap_row_apply_ne hs]
  · rw [swap_row_apply_ne hj1]
    by_cases hj2 : j = s₂
    · subst hj2
      rcases eq_or_ne c r₀ with rfl | hc0
      · rw [Equiv.swap_apply_left, swap_row_apply_ne hj1]
      · rcases eq_or_ne c r₁ with rfl | hc1
        · rw [Equiv.swap_apply_right, swap_row_apply_ne hj1]
        · have hne : (j, c) ≠ (j, r₀) ∧ (j, c) ≠ (j, r₁) :=
            ⟨fun e ↦ hc0 (Prod.ext_iff.mp e).2, fun e ↦ hc1 (Prod.ext_iff.mp e).2⟩
          rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, swap_row_apply_ne hj1]
    · rw [swap_row_apply_ne hj2, swap_row_apply_ne hj1]

private lemma solitaireCycleBoard0_exists {n m : ℕ} (s0 s1 s2 : Fin n) (r0 r1 : Fin m)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) (hr01 : r0 ≠ r1) :
    ∃ b0 : SolitaireBoard n m,
      b0 (s0, r0) = (s0, r1) ∧
      b0 (s0, r1) = (s2, r0) ∧
      b0 (s2, r0) = (s1, r0) ∧
      b0 (s1, r0) = (s0, r0) ∧
      b0 (s1, r1) = (s1, r1) ∧
      b0 (s2, r1) = (s2, r1) := by
  let b0 : SolitaireBoard n m :=
    (Equiv.swap (s2, r0) (s1, r0)).trans
      ((Equiv.swap (s0, r1) (s2, r0)).trans (Equiv.swap (s0, r0) (s0, r1)))
  refine ⟨b0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [b0, Equiv.trans_apply, Equiv.swap_apply_def, Prod.mk.injEq,
      h01, h01.symm, h02, h02.symm, h12, h12.symm, hr01, hr01.symm, and_false, and_true,
      ↓reduceIte]

private lemma solitaireMove_of_trans {n m : ℕ} {board : SolitaireBoard n m}
    (s : Fin n) (r : Fin m) (i : Fin n) (x y : Fin m) (q : Fin n × Fin m)
    (his : i ≠ s) (hs : board (s, r) = (s, x)) (hi : board (i, r) = (s, y))
    (hq : board q = (i, x)) :
    SolitaireMove board ((Equiv.swap (i, r) q).trans board) :=
  solitaireMove_of_swap s r i x y q his hs hi hq

private lemma solitaireCycle_loop {n m : ℕ} (τ0 τ1 τ2 b0 : SolitaireBoard n m)
    (h1 : ∀ q, τ2 (τ0 q) = τ0 (τ2 q)) (h2 : ∀ q, τ2 (τ1 q) = τ1 (τ2 q))
    (h3 : ∀ q, τ0 (τ1 q) = τ1 (τ0 q))
    (s0e : ∀ q, τ0 (τ0 q) = q) (s1e : ∀ q, τ1 (τ1 q) = q) (s2e : ∀ q, τ2 (τ2 q) = q) :
    τ2.trans (τ0.trans (τ1.trans (τ2.trans (τ0.trans (τ1.trans b0))))) = b0 := by
  refine Equiv.ext fun p ↦ congrArg b0 ?_
  rw [← h1 p, ← h2 (τ0 p), s2e, h3, s1e, s0e]

/-- **Non-termination for `n ≥ 3` suits and `m ≥ 2` racks**: whenever `3 ≤ n` and `2 ≤ m`
(including `Solitaire52 := SolitaireBoard 4 13`), there exists an explicit 6-cycle of legal
`SolitaireMove`s, so `SolitaireMove` is not well-founded. -/
theorem solitaire_not_wellFounded_of_three_le_of_two_le {n m : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ¬ WellFounded (fun b' b : SolitaireBoard n m ↦ SolitaireMove b b') := by
  intro hwf
  obtain ⟨s0, s1, s2, h01, h02, h12⟩ :
      ∃ s0 s1 s2 : Fin n, s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  obtain ⟨r0, r1, hr01⟩ : ∃ r0 r1 : Fin m, r0 ≠ r1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨b0, h00, h01', h20, h10, h11, h21⟩ :=
    solitaireCycleBoard0_exists s0 s1 s2 r0 r1 h01 h02 h12 hr01
  let τ0 : SolitaireBoard n m := Equiv.swap (s0, r0) (s0, r1)
  let τ1 : SolitaireBoard n m := Equiv.swap (s1, r0) (s1, r1)
  let τ2 : SolitaireBoard n m := Equiv.swap (s2, r0) (s2, r1)
  let b1 : SolitaireBoard n m := τ1.trans b0
  let b2 : SolitaireBoard n m := τ0.trans b1
  let b3 : SolitaireBoard n m := τ2.trans b2
  let b4 : SolitaireBoard n m := τ1.trans b3
  let b5 : SolitaireBoard n m := τ0.trans b4
  have hm01 : SolitaireMove b0 b1 :=
    solitaireMove_of_trans s0 r0 s1 r1 r0 (s1, r1) h01.symm h00 h10 h11
  have hb1_21 : b1 (s2, r1) = (s2, r1) := by
    dsimp only [b1, τ1, Equiv.trans_apply]; rw [swap_row_apply_ne h12.symm, h21]
  have hb1_01 : b1 (s0, r1) = (s2, r0) := by
    dsimp only [b1, τ1, Equiv.trans_apply]; rw [swap_row_apply_ne h01, h01']
  have hb1_00 : b1 (s0, r0) = (s0, r1) := by
    dsimp only [b1, τ1, Equiv.trans_apply]; rw [swap_row_apply_ne h01, h00]
  have hm12 : SolitaireMove b1 b2 := by
    have h := solitaireMove_of_trans s2 r1 s0 r1 r0 (s0, r0) h02 hb1_21 hb1_01 hb1_00
    rwa [Equiv.swap_comm (s0, r1) (s0, r0)] at h
  have hb2_10 : b2 (s1, r0) = (s1, r1) := by
    dsimp only [b2, b1, τ0, τ1, Equiv.trans_apply]
    rw [swap_row_apply_ne h01.symm, Equiv.swap_apply_left, h11]
  have hb2_20 : b2 (s2, r0) = (s1, r0) := by
    dsimp only [b2, b1, τ0, τ1, Equiv.trans_apply]
    rw [swap_row_apply_ne h02.symm, swap_row_apply_ne h12.symm, h20]
  have hb2_21 : b2 (s2, r1) = (s2, r1) := by
    dsimp only [b2, τ0, Equiv.trans_apply]; rw [swap_row_apply_ne h02.symm, hb1_21]
  have hm23 : SolitaireMove b2 b3 :=
    solitaireMove_of_trans s1 r0 s2 r1 r0 (s2, r1) h12.symm hb2_10 hb2_20 hb2_21
  have hb3_01 : b3 (s0, r1) = (s0, r1) := by
    dsimp only [b3, b2, τ2, τ0, Equiv.trans_apply]
    rw [swap_row_apply_ne h02, Equiv.swap_apply_right, hb1_00]
  have hb3_11 : b3 (s1, r1) = (s0, r0) := by
    dsimp only [b3, b2, b1, τ2, τ0, τ1, Equiv.trans_apply]
    rw [swap_row_apply_ne h12, swap_row_apply_ne h01.symm, Equiv.swap_apply_right, h10]
  have hb3_10 : b3 (s1, r0) = (s1, r1) := by
    dsimp only [b3, τ2, Equiv.trans_apply]; rw [swap_row_apply_ne h12, hb2_10]
  have hm34 : SolitaireMove b3 b4 := by
    have h := solitaireMove_of_trans s0 r1 s1 r1 r0 (s1, r0) h01.symm hb3_01 hb3_11 hb3_10
    rwa [Equiv.swap_comm (s1, r1) (s1, r0)] at h
  have hb4_20 : b4 (s2, r0) = (s2, r1) := by
    dsimp only [b4, b3, τ1, τ2, Equiv.trans_apply]
    rw [swap_row_apply_ne h12.symm, Equiv.swap_apply_left, hb2_21]
  have hb4_00 : b4 (s0, r0) = (s2, r0) := by
    dsimp only [b4, b3, b2, τ1, τ2, τ0, Equiv.trans_apply]
    rw [swap_row_apply_ne h01, swap_row_apply_ne h02, Equiv.swap_apply_left, hb1_01]
  have hb4_01 : b4 (s0, r1) = (s0, r1) := by
    dsimp only [b4, τ1, Equiv.trans_apply]; rw [swap_row_apply_ne h01, hb3_01]
  have hm45 : SolitaireMove b4 b5 :=
    solitaireMove_of_trans s2 r0 s0 r1 r0 (s0, r1) h02 hb4_20 hb4_00 hb4_01
  have hb5_11 : b5 (s1, r1) = (s1, r1) := by
    dsimp only [b5, b4, τ0, τ1, Equiv.trans_apply]
    rw [swap_row_apply_ne h01.symm, Equiv.swap_apply_right, hb3_10]
  have hb5_21 : b5 (s2, r1) = (s1, r0) := by
    dsimp only [b5, b4, b3, τ0, τ1, τ2, Equiv.trans_apply]
    rw [swap_row_apply_ne h02.symm, swap_row_apply_ne h12.symm, Equiv.swap_apply_right, hb2_20]
  have hb5_20 : b5 (s2, r0) = (s2, r1) := by
    dsimp only [b5, τ0, Equiv.trans_apply]; rw [swap_row_apply_ne h02.symm, hb4_20]
  have hm50 : SolitaireMove b5 b0 := by
    have h := solitaireMove_of_trans s1 r1 s2 r1 r0 (s2, r0) h12.symm hb5_11 hb5_21 hb5_20
    rw [Equiv.swap_comm (s2, r1) (s2, r0)] at h
    exact (solitaireCycle_loop τ0 τ1 τ2 b0 (swap_row_comm h02.symm r0 r1)
      (swap_row_comm h12.symm r0 r1) (swap_row_comm h01 r0 r1)
      (Equiv.swap_apply_self _ _) (Equiv.swap_apply_self _ _) (Equiv.swap_apply_self _ _)) ▸ h
  have hcycle : ∀ b, b ∉ ({b0, b1, b2, b3, b4, b5} : Finset (SolitaireBoard n m)) := by
    intro b
    induction b using hwf.induction with
    | h x ih =>
      intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ih b1 hm01 (by simp)
      · exact ih b2 hm12 (by simp)
      · exact ih b3 hm23 (by simp)
      · exact ih b4 hm34 (by simp)
      · exact ih b5 hm45 (by simp)
      · exact ih b0 hm50 (by simp)
  exact hcycle b0 (by simp)

/-- In standard 52-card Pan Galactic Solitaire (`Solitaire52 := SolitaireBoard 4 13`), there exists
an explicit 6-cycle of legal moves, so `SolitaireMove` is not well-founded. -/
theorem solitaire_not_wellFounded_52 :
    ¬ WellFounded (fun b' b : Solitaire52 ↦ SolitaireMove b b') :=
  solitaire_not_wellFounded_of_three_le_of_two_le (by decide) (by decide)

/-- **Complete classification of termination in Pan Galactic Solitaire**: `SolitaireMove` is
well-founded on `SolitaireBoard n m` if and only if `n ≤ 2 ∨ m ≤ 1`. -/
theorem solitaire_wellFounded_iff {n m : ℕ} :
    WellFounded (fun b' b : SolitaireBoard n m ↦ SolitaireMove b b') ↔ n ≤ 2 ∨ m ≤ 1 := by
  constructor
  · intro hwf
    by_contra hnot
    push Not at hnot
    exact solitaire_not_wellFounded_of_three_le_of_two_le hnot.1 hnot.2 hwf
  · rintro (hn | hm)
    · exact solitaire_wellFounded_of_le_two hn
    · exact solitaire_wellFounded_of_le_one hm

/-- Counterexample showing that without a full fixed column, a single card `(0, 0)` sitting in its
suit spot `(0, 0)` can be transferred to another column `(0, 1)` during a legal move in column `1`.
-/
theorem solitaire_single_spot_not_locked :
    ∃ (b b' : SolitaireBoard 4 2),
      b (0, 0) = (0, 0) ∧ SolitaireMove b b' ∧ b' (0, 0) ≠ (0, 0) := by
  let p00 : Fin 4 × Fin 2 := (0, 0)
  let p11 : Fin 4 × Fin 2 := (1, 1)
  let p01 : Fin 4 × Fin 2 := (0, 1)
  let p10 : Fin 4 × Fin 2 := (1, 0)
  let σ₁ : SolitaireBoard 4 2 := Equiv.swap p11 p10
  let σ₂ : SolitaireBoard 4 2 := Equiv.swap p01 p10
  let b : SolitaireBoard 4 2 := σ₁ * σ₂
  let b' : SolitaireBoard 4 2 := b * Equiv.swap p01 p00
  have hb00 : b p00 = p00 := by
    have hm : b p00 = σ₁ (σ₂ p00) := rfl
    have h2 : σ₂ p00 = p00 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [hm, h2]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hb11 : b p11 = p10 := by
    have hm : b p11 = σ₁ (σ₂ p11) := rfl
    have h2 : σ₂ p11 = p11 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [hm, h2]; exact Equiv.swap_apply_left p11 p10
  have hb01 : b p01 = p11 := by
    have hm : b p01 = σ₁ (σ₂ p01) := rfl
    have h2 : σ₂ p01 = p10 := Equiv.swap_apply_left p01 p10
    rw [hm, h2]; exact Equiv.swap_apply_right p11 p10
  have hb'00 : b' p00 = p11 := by
    have hm : b' p00 = b (Equiv.swap p01 p00 p00) := rfl
    rw [hm, Equiv.swap_apply_right p01 p00]; exact hb01
  exact ⟨b, b', hb00, solitaireMove_of_swap 1 1 0 0 1 p00 (by decide) hb11 hb01 hb00,
    by rw [hb'00]; decide⟩

/-- Benchmark winning example on a 4-suit, 2-rank board (`SolitaireBoard 4 2`) solved to a won
board in a single legal move. -/
theorem solitaire_win_example_4x2 :
    ∃ (b₀ b₁ : SolitaireBoard 4 2),
      ¬ IsWonBoard b₀ ∧ SolitaireMove b₀ b₁ ∧ IsWonBoard b₁ := by
  let b₀ : SolitaireBoard 4 2 := Equiv.swap ((1 : Fin 4), (0 : Fin 2)) ((0 : Fin 4), (1 : Fin 2))
  let b₁ : SolitaireBoard 4 2 :=
    b₀ * Equiv.swap ((1 : Fin 4), (0 : Fin 2)) ((0 : Fin 4), (1 : Fin 2))
  have hm : SolitaireMove b₀ b₁ :=
    solitaireMove_of_swap 0 0 1 0 1 ((0 : Fin 4), (1 : Fin 2)) (by decide)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
      (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
  have h1 : b₁ = 1 := by ext p : 1; exact Equiv.swap_apply_self _ _ p
  refine ⟨b₀, b₁, by decide, hm, ?_⟩; rw [h1]; decide

/-- Benchmark winning example on a full 52-card deck (`Solitaire52 := SolitaireBoard 4 13`): starts
from a non-won deal, performs two explicit legal Ship Out moves, and reaches a won board where
every column is fixed. -/
theorem solitaire_win_example_52 :
    ∃ (b₀ b₁ b₂ : Solitaire52),
      ¬ IsWonBoard b₀ ∧
      SolitaireMove b₀ b₁ ∧
      ¬ IsWonBoard b₁ ∧
      SolitaireMove b₁ b₂ ∧
      IsWonBoard b₂ := by
  let q00 : Fin 4 × Fin 13 := (0, 0)
  let q10 : Fin 4 × Fin 13 := (1, 0)
  let q01 : Fin 4 × Fin 13 := (0, 1)
  let q20 : Fin 4 × Fin 13 := (2, 0)
  let q02 : Fin 4 × Fin 13 := (0, 2)
  let τ₁ : Solitaire52 := Equiv.swap q10 q01
  let τ₂ : Solitaire52 := Equiv.swap q20 q02
  let b₀ : Solitaire52 := τ₁ * τ₂
  let b₁ : Solitaire52 := b₀ * τ₁
  let b₂ : Solitaire52 := b₁ * τ₂
  have hb0_00 : b₀ q00 = q00 :=
    (Equiv.Perm.mul_apply τ₁ τ₂ q00).trans
      ((congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))).trans
        (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)))
  have hb0_10 : b₀ q10 = q01 :=
    (Equiv.Perm.mul_apply τ₁ τ₂ q10).trans
      ((congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))).trans
        (Equiv.swap_apply_left q10 q01))
  have hb0_01 : b₀ q01 = q10 :=
    (Equiv.Perm.mul_apply τ₁ τ₂ q01).trans
      ((congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))).trans
        (Equiv.swap_apply_right q10 q01))
  have hm₁ : SolitaireMove b₀ b₁ :=
    solitaireMove_of_swap 0 0 1 0 1 q01 (by decide) hb0_00 hb0_10 hb0_01
  have hb1_eq : b₁ = τ₂ := by
    ext p : 1
    change τ₁ (τ₂ (τ₁ p)) = τ₂ p
    rcases eq_or_ne p q10 with rfl | h1
    · rw [Equiv.swap_apply_left]
      have h2 : τ₂ q01 = q01 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have h3 : τ₂ q10 = q10 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      rw [h2, h3, Equiv.swap_apply_right]
    · rcases eq_or_ne p q01 with rfl | h2
      · rw [Equiv.swap_apply_right]
        have h3 : τ₂ q10 = q10 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have h4 : τ₂ q01 = q01 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        rw [h3, h4, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rcases eq_or_ne p q20 with rfl | h3
        · rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        · rcases eq_or_ne p q02 with rfl | h4
          · rw [Equiv.swap_apply_right]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          · have ht : τ₂ p = p := Equiv.swap_apply_of_ne_of_ne h3 h4
            rw [ht]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hb1_00 : b₁ q00 = q00 :=
    hb1_eq ▸ Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hb1_20 : b₁ q20 = q02 := hb1_eq ▸ Equiv.swap_apply_left q20 q02
  have hb1_02 : b₁ q02 = q20 := hb1_eq ▸ Equiv.swap_apply_right q20 q02
  have hm₂ : SolitaireMove b₁ b₂ :=
    solitaireMove_of_swap 0 0 2 0 2 q02 (by decide) hb1_00 hb1_20 hb1_02
  have hb2_eq : b₂ = 1 := by
    ext p : 1; have hm : b₂ p = b₁ (τ₂ p) := rfl; rw [hm, hb1_eq]
    exact Equiv.swap_apply_self q20 q02 p
  have hnot0 : ¬ IsWonBoard b₀ := by
    intro hwon; obtain ⟨z, hz⟩ := hwon 0
    have h0 := (Prod.ext_iff.mp ((hz 0).symm.trans hb0_00)).2
    have h1 := (Prod.ext_iff.mp ((hz 1).symm.trans hb0_10)).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hnot1 : ¬ IsWonBoard b₁ := by
    intro hwon; obtain ⟨z, hz⟩ := hwon 0
    have h0 := (Prod.ext_iff.mp ((hz 0).symm.trans hb1_00)).2
    have h2 := (Prod.ext_iff.mp ((hz 2).symm.trans hb1_20)).2
    exact absurd (h0.symm.trans h2) (by decide)
  have hwon2 : IsWonBoard b₂ := by
    rw [hb2_eq]; intro r; exact ⟨r, fun _ ↦ rfl⟩
  exact ⟨b₀, b₁, b₂, hnot0, hm₁, hnot1, hm₂, hwon2⟩

end PanGalacticSolitaire

end Papers.arxiv_1504_01402
