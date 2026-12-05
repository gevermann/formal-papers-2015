module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "On the signed graphs with two
   distinct eigenvalues", arXiv:1511.03511 (v5), https://arxiv.org/abs/1511.03511v5. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03511.RamanujanGraphs

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Bipartite Complements, Disjoint Four-Cycles, and Bipartite Good Signatures

This module formalizes under standard Lean axioms the second half of Section 4, Part 1
(*Some Ramanujan graphs*, lines 488–530) of F. Ramezani, *On the signed graphs with two distinct
eigenvalues* (`arXiv:1511.03511v5`), building on `Papers.arxiv_1511_03511.RamanujanGraphs`:

1. **Bipartite complements (`bipartiteCompl`, `bipartiteComplOn`, Lemma 7)**:
   - Structural properties, involutivity on bipartitioned graphs, adjacency-matrix decomposition
     `A(G_b^c) + A(G) = A(K_{X, Y})`, regularity `|n| - k`, commutativity of `A(G)` and
     `A(K_{n, n})`, exact interior characteristic-root preservation (`roots_charpoly_bipartiteCompl`
     and `adjEigenvalues_bipartiteCompl_interior`), and Ramanujan preservation
     `isRamanujanGraph_bipartiteCompl` / `isRamanujanGraph_bipartiteComplOn`.
2. **Disjoint four-cycles and their bipartite complements (Lemma 8)**:
   - `disjointFourCycles k` ($k C_4$) with exact characteristic roots
     `roots_charpoly_disjointFourCycles`, exact spectrum of `(k C_4)_b^c`
     (`roots_charpoly_bipartiteCompl_disjointFourCycles` for `2 ≤ k`), Ramanujan property
     (`isRamanujanGraph_bipartiteCompl_disjointFourCycles`), and exact connectedness threshold
     `connected_bipartiteCompl_disjointFourCycles_iff` (`↔ 3 ≤ k`).
3. **Bipartite orthogonal good signatures and `n = 1` sharpness (Lemma 9)**:
   - `IsOrthogonalSignedWith.isGoodSignature_bipartiteSignedGraphOfMatrix` (`2 ≤ α`), the repaired
     unconditional `2 ≤ Fintype.card n` theorems
     `isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card` and
     `isGoodSignature_of_isOrthogonalSigned_of_two_le_card`, positive `Fin 2` witness
     `isRamanujanGraph_and_isGoodSignature_hadamardTwo`, and the `Fin 1` Hadamard counterexample
     `lemmaNine_counterexample_fin_one`.

## Main declarations

* `Papers.arxiv_1511_03511.bipartiteCompl`, `Papers.arxiv_1511_03511.bipartiteComplOn`,
  `Papers.arxiv_1511_03511.roots_charpoly_bipartiteCompl`,
  `Papers.arxiv_1511_03511.adjEigenvalues_bipartiteCompl_interior`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_bipartiteCompl`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_bipartiteComplOn`
* `Papers.arxiv_1511_03511.disjointFourCycles`,
  `Papers.arxiv_1511_03511.roots_charpoly_disjointFourCycles`,
  `Papers.arxiv_1511_03511.roots_charpoly_bipartiteCompl_disjointFourCycles`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_bipartiteCompl_disjointFourCycles`,
  `Papers.arxiv_1511_03511.connected_bipartiteCompl_disjointFourCycles_iff`
* `Papers.arxiv_1511_03511.isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card`,
  `Papers.arxiv_1511_03511.isGoodSignature_of_isOrthogonalSigned_of_two_le_card`,
  `Papers.arxiv_1511_03511.lemmaNine_counterexample_fin_one`

## Source correspondence

* Section 4, Lemma 7 (`main.tex` lines 488–515): `bipartiteCompl`, `bipartiteComplOn`,
  `adjEigenvalues_bipartiteCompl_zero`, `adjEigenvalues_bipartiteCompl_last`,
  `adjEigenvalues_bipartiteCompl_interior`, `isRamanujanGraph_bipartiteCompl`,
  `isRamanujanGraph_bipartiteComplOn`.
* Section 4, Lemma 8 (`main.tex` lines 517–524): `disjointFourCycles`,
  `roots_charpoly_disjointFourCycles`, `roots_charpoly_bipartiteCompl_disjointFourCycles`,
  `isRamanujanGraph_bipartiteCompl_disjointFourCycles`,
  `connected_bipartiteCompl_disjointFourCycles`, `connected_bipartiteCompl_disjointFourCycles_iff`.
* Section 4, Lemma 9 (`main.tex` lines 526–529):
  `IsOrthogonalSignedWith.isGoodSignature_bipartiteSignedGraphOfMatrix`,
  `isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card`,
  `isGoodSignature_of_isOrthogonalSigned_of_two_le_card`,
  `isRamanujanGraph_and_isGoodSignature_hadamardTwo`, `lemmaNine_counterexample_fin_one`.

## Formalization notes

* Section 4, Lemma 9 (`arXiv:1511.03511v5`, `main.tex` lines 526–529): requires `n ≥ 2` (or
  `α ≥ 2`); for `n = 1` and `C = [1]`, `K_2` is `1`-regular Ramanujan (`λ_2 = -1 ≤ 0`) while
  `λ_1(C^*) = 1 > 0` fails `IsGoodSignature` (`lemmaNine_counterexample_fin_one`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### 1. Bipartite Complements and Lemma 7 -/

section BipartiteComplementRamanujan

/-- The *bipartite complement* $G_b^c$ of a simple graph `G` on `X ⊕ Y`. -/
def bipartiteCompl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) : SimpleGraph (X ⊕ Y) where
  Adj | .inl x, .inr y => ¬G.Adj (.inl x) (.inr y)
      | .inr y, .inl x => ¬G.Adj (.inr y) (.inl x) | _, _ => False
  symm := ⟨by rintro (x₁ | y₁) (x₂ | y₂) h <;> first | exact h | exact fun hadj ↦ h hadj.symm⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Definitional expansion of `bipartiteCompl`. -/
theorem bipartiteCompl_def {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    bipartiteCompl G =
      { Adj := fun u v ↦ match u, v with
          | .inl x, .inr y => ¬G.Adj (.inl x) (.inr y)
          | .inr y, .inl x => ¬G.Adj (.inr y) (.inl x) | _, _ => False
        symm := ⟨by
          rintro (x₁ | y₁) (x₂ | y₂) h <;> first | exact h | exact fun hadj ↦ h hadj.symm⟩
        loopless := ⟨by rintro (x | y) h <;> exact h⟩ } := by rfl

@[simp] theorem bipartiteCompl_adj_inl_inl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (x₁ x₂ : X) :
    ¬(bipartiteCompl G).Adj (Sum.inl x₁) (Sum.inl x₂) := by exact id

@[simp, grind =] theorem bipartiteCompl_adj_inl_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (x : X) (y : Y) :
    (bipartiteCompl G).Adj (Sum.inl x) (Sum.inr y) ↔ ¬G.Adj (Sum.inl x) (Sum.inr y) := by rfl

@[simp, grind =] theorem bipartiteCompl_adj_inr_inl {X Y : Type*} (G : SimpleGraph (X ⊕ Y))
    (y : Y) (x : X) :
    (bipartiteCompl G).Adj (Sum.inr y) (Sum.inl x) ↔ ¬G.Adj (Sum.inr y) (Sum.inl x) := by rfl

@[simp] theorem bipartiteCompl_adj_inr_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) (y₁ y₂ : Y) :
    ¬(bipartiteCompl G).Adj (Sum.inr y₁) (Sum.inr y₂) := by exact id

/-- `bipartiteCompl G` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteCompl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    (bipartiteCompl G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
  rintro (x₁ | y₁) (x₂ | y₂) h <;>
    [exact False.elim h; exact Or.inl ⟨⟨x₁, rfl⟩, ⟨y₂, rfl⟩⟩;
      exact Or.inr ⟨⟨y₁, rfl⟩, ⟨x₂, rfl⟩⟩; exact False.elim h]

/-- `bipartiteCompl G` is bipartite. -/
theorem isBipartite_bipartiteCompl {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    (bipartiteCompl G).IsBipartite := (isBipartiteWith_bipartiteCompl G).isBipartite

private lemma not_adj_inl_inl_of_isBipartiteWith {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (x₁ x₂ : X) :
    ¬G.Adj (Sum.inl x₁) (Sum.inl x₂) := fun hadj ↦ by
  rcases hBip.mem_of_adj hadj with ⟨_, ⟨_, hy⟩⟩ | ⟨⟨_, hy⟩, _⟩ <;> exact Sum.inr_ne_inl hy

private lemma not_adj_inr_inr_of_isBipartiteWith {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (y₁ y₂ : Y) :
    ¬G.Adj (Sum.inr y₁) (Sum.inr y₂) := fun hadj ↦ by
  rcases hBip.mem_of_adj hadj with ⟨⟨_, hx⟩, _⟩ | ⟨_, ⟨_, hx⟩⟩ <;> exact Sum.inl_ne_inr hx

/-- `bipartiteCompl` is involutive on graphs bipartite with respect to `range inl` and `range inr`.
-/
theorem bipartiteCompl_bipartiteCompl_of_isBipartiteWith {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    bipartiteCompl (bipartiteCompl G) = G := by
  ext (x₁ | y₁) (x₂ | y₂) <;>
    simp [not_adj_inl_inl_of_isBipartiteWith hBip, not_adj_inr_inr_of_isBipartiteWith hBip]

/-- Adjacency matrix decomposition `A(G_b^c) + A(G) = A(K_{X, Y})`. -/
theorem adjMatrix_bipartiteCompl_add {X Y : Type*} {G : SimpleGraph (X ⊕ Y)}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (R : Type*) [AddZeroClass R] [One R] [DecidableRel G.Adj]
    [DecidableRel (bipartiteCompl G).Adj] [DecidableRel (completeBipartiteGraph X Y).Adj] :
    (bipartiteCompl G).adjMatrix R + G.adjMatrix R = (completeBipartiteGraph X Y).adjMatrix R := by
  ext (x₁ | y₁) (x₂ | y₂)
  · simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip]
  · by_cases hadj : G.Adj (Sum.inl x₁) (Sum.inr y₂) <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  · by_cases hadj : G.Adj (Sum.inr y₁) (Sum.inl x₂) <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  · simp [SimpleGraph.adjMatrix_apply, not_adj_inr_inr_of_isBipartiteWith hBip]

/-- In a `k`-regular bipartite graph `G` on `n ⊕ n` (`Nonempty n`), `k ≤ Fintype.card n`. -/
theorem le_card_part_of_isBipartiteWith_of_isRegularOfDegree {n : Type*} [Fintype n] [Nonempty n]
    {G : SimpleGraph (n ⊕ n)} [G.LocallyFinite] {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) : k ≤ Fintype.card n := by
  classical obtain ⟨i₀⟩ := ‹Nonempty n›
  have hsub : G.neighborFinset (Sum.inl i₀) ⊆ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rintro (i | j) hmem <;> [exact False.elim (not_adj_inl_inl_of_isBipartiteWith hBip i₀ i
      ((G.mem_neighborFinset _ _).mp hmem)); simp]
  exact ((hReg (Sum.inl i₀)).symm.trans (G.card_neighborFinset_eq_degree _).symm).trans_le
    ((Finset.card_le_card hsub).trans_eq (by simp))

/-- `bipartiteCompl G` is `(Fintype.card n - k)`-regular for a `k`-regular bipartite `G` on `n ⊕ n`.
-/
theorem isRegularOfDegree_bipartiteCompl {n : Type*} [Fintype n]
    {G : SimpleGraph (n ⊕ n)} [G.LocallyFinite] [(bipartiteCompl G).LocallyFinite] {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) :
    (bipartiteCompl G).IsRegularOfDegree (Fintype.card n - k) := by
  classical
  let _ : DecidableEq (n ⊕ n) := Classical.decEq (n ⊕ n)
  rintro (i | j) <;> rw [← (bipartiteCompl G).card_neighborFinset_eq_degree]
  · let R : Finset (n ⊕ n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hsub : G.neighborFinset (Sum.inl i) ⊆ R := by
      rintro (i' | j') hmem <;> [exact False.elim (not_adj_inl_inl_of_isBipartiteWith hBip i i'
        ((G.mem_neighborFinset _ _).mp hmem)); simp [R]]
    have heq : (bipartiteCompl G).neighborFinset (Sum.inl i) = R \ G.neighborFinset (Sum.inl i) :=
      by ext (i' | j') <;> simp [R, SimpleGraph.mem_neighborFinset]
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_map, Finset.card_univ,
      G.card_neighborFinset_eq_degree, hReg (Sum.inl i)]
  · let L : Finset (n ⊕ n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : G.neighborFinset (Sum.inr j) ⊆ L := by
      rintro (i' | j') hmem <;> [simp [L]; exact False.elim (not_adj_inr_inr_of_isBipartiteWith hBip
        j j' ((G.mem_neighborFinset _ _).mp hmem))]
    have heq : (bipartiteCompl G).neighborFinset (Sum.inr j) = L \ G.neighborFinset (Sum.inr j) :=
      by ext (i' | j') <;> simp [L, SimpleGraph.mem_neighborFinset]
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_map, Finset.card_univ,
      G.card_neighborFinset_eq_degree, hReg (Sum.inr j)]

private lemma sum_adjMatrix_inl_inr_of_regular {n : Type*} [Fintype n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (i : n) :
    ∑ y : n, G.adjMatrix ℝ (Sum.inl i) (Sum.inr y) = (k : ℝ) := by
  have hmv := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := 1) (v := Sum.inl i)
  rw [hReg (Sum.inl i), mul_one, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hmv
  simp only [Function.const_apply, mul_one] at hmv
  have h0 : ∑ x : n, G.adjMatrix ℝ (Sum.inl i) (Sum.inl x) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
    simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip]
  rw [h0, zero_add] at hmv; exact hmv

private lemma sum_adjMatrix_inr_inl_of_regular {n : Type*} [Fintype n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (j : n) :
    ∑ x : n, G.adjMatrix ℝ (Sum.inr j) (Sum.inl x) = (k : ℝ) := by
  have hmv := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := 1) (v := Sum.inr j)
  rw [hReg (Sum.inr j), mul_one, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hmv
  simp only [Function.const_apply, mul_one] at hmv
  have h0 : ∑ y : n, G.adjMatrix ℝ (Sum.inr j) (Sum.inr y) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
    simp [SimpleGraph.adjMatrix_apply, not_adj_inr_inr_of_isBipartiteWith hBip]
  rw [h0, add_zero] at hmv; exact hmv

/-- For a `k`-regular bipartite graph `G` on `n ⊕ n` (`G.IsBipartiteWith (range inl) (range inr)`),
`G.adjMatrix ℝ` commutes with `(completeBipartiteGraph n n).adjMatrix ℝ`. -/
theorem commute_adjMatrix_completeBipartiteGraph {n : Type*} [Fintype n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k)
    [DecidableRel (completeBipartiteGraph n n).Adj] :
    Commute (G.adjMatrix ℝ) ((completeBipartiteGraph n n).adjMatrix ℝ) := by
  rw [Commute, SemiconjBy]
  ext (i₁ | j₁) (i₂ | j₂) <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · have hL0 : ∑ x : n, G.adjMatrix ℝ (Sum.inl i₁) (Sum.inl x) *
        (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inl x) (Sum.inl i₂) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by
        simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip]
    have hR0 : ∑ x : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inl i₁) (Sum.inl x) *
        G.adjMatrix ℝ (Sum.inl x) (Sum.inl i₂) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
    rw [hL0, hR0, zero_add, zero_add]; trans (k : ℝ)
    · simpa [SimpleGraph.adjMatrix_apply] using sum_adjMatrix_inl_inr_of_regular hBip hReg i₁
    · symm; simpa [SimpleGraph.adjMatrix_apply, G.adj_comm] using
        sum_adjMatrix_inl_inr_of_regular hBip hReg i₂
  · simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip,
      not_adj_inr_inr_of_isBipartiteWith hBip]
  · simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip,
      not_adj_inr_inr_of_isBipartiteWith hBip]
  · have hL0 : ∑ y : n, G.adjMatrix ℝ (Sum.inr j₁) (Sum.inr y) *
        (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inr y) (Sum.inr j₂) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by
        simp [SimpleGraph.adjMatrix_apply, not_adj_inr_inr_of_isBipartiteWith hBip]
    have hR0 : ∑ y : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inr j₁) (Sum.inr y) *
        G.adjMatrix ℝ (Sum.inr y) (Sum.inr j₂) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
    rw [hL0, hR0, add_zero, add_zero]; trans (k : ℝ)
    · simpa [SimpleGraph.adjMatrix_apply] using sum_adjMatrix_inr_inl_of_regular hBip hReg j₁
    · symm; simpa [SimpleGraph.adjMatrix_apply, G.adj_comm] using
        sum_adjMatrix_inr_inl_of_regular hBip hReg j₂

/-- Top adjacency eigenvalue `(Fintype.card n : ℝ) - k` of `bipartiteCompl G`. -/
theorem adjEigenvalues_bipartiteCompl_zero {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    {k : ℕ} (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (hn : 1 ≤ Fintype.card n) :
    (bipartiteCompl G).adjEigenvalues ⟨0, by rw [Fintype.card_sum]; omega⟩ =
      (Fintype.card n : ℝ) - (k : ℝ) := by
  have : Nonempty n := Fintype.card_pos_iff.mp hn
  rw [adjEigenvalues_zero_eq_of_isRegularOfDegree (isRegularOfDegree_bipartiteCompl hBip hReg),
    Nat.cast_sub (le_card_part_of_isBipartiteWith_of_isRegularOfDegree hBip hReg)]

/-- Bottom adjacency eigenvalue `(k : ℝ) - Fintype.card n` of `bipartiteCompl G`. -/
theorem adjEigenvalues_bipartiteCompl_last {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    {k : ℕ} (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (hn : 1 ≤ Fintype.card n) :
    (bipartiteCompl G).adjEigenvalues
      ⟨Fintype.card (n ⊕ n) - 1, by rw [Fintype.card_sum]; omega⟩ =
        (k : ℝ) - (Fintype.card n : ℝ) := by
  have hpos : 0 < Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  have hrev : (⟨Fintype.card (n ⊕ n) - 1, by rw [Fintype.card_sum]; omega⟩ :
      Fin (Fintype.card (n ⊕ n))) = Fin.rev ⟨0, hpos⟩ := by ext; simp [Fin.rev]
  rw [hrev, (isBipartite_bipartiteCompl G).adjEigenvalues_rev ⟨0, hpos⟩,
    adjEigenvalues_bipartiteCompl_zero hBip hReg hn]; ring

private lemma exists_shared_interior_roots_bipartiteCompl {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    {k : ℕ} (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (hn : 1 ≤ Fintype.card n) :
    ∃ S : Multiset ℝ,
      (∀ x ∈ S, |x| ≤ (k : ℝ) ∧ |x| ≤ ((Fintype.card n - k : ℕ) : ℝ)) ∧
      (G.adjMatrix ℝ).charpoly.roots = {(k : ℝ), -(k : ℝ)} + S ∧
      ((bipartiteCompl G).adjMatrix ℝ).charpoly.roots =
        {((Fintype.card n - k : ℕ) : ℝ), -((Fintype.card n - k : ℕ) : ℝ)} + S := by
  classical
  set m : ℕ := Fintype.card n
  have hcard_sum : Fintype.card (n ⊕ n) = 2 * m := by rw [Fintype.card_sum]; omega
  have : Nonempty n := Fintype.card_pos_iff.mp hn
  have hkm : k ≤ m := le_card_part_of_isBipartiteWith_of_isRegularOfDegree hBip hReg
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let c : ℝ := 1 / Real.sqrt (2 * (m : ℝ))
  have hc_ne : c ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr h2m_pos)
  have hc_sq : 2 * (m : ℝ) * (c * c) = 1 := by
    dsimp [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h2m_pos.le,
      mul_one_div_cancel h2m_pos.ne']
  let uPos : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (Function.const (n ⊕ n) c)
  let uNeg : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (Sum.elim (fun _ ↦ c) (fun _ ↦ -c))
  let pair : Fin 2 → EuclideanSpace ℝ (n ⊕ n) := ![uPos, uNeg]
  have hpair_ortho : Orthonormal ℝ pair := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · fin_cases p
      · have hsq : ‖uPos‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [uPos, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_sum]
          push_cast; linarith [hc_sq]
        simpa [pair] using (by nlinarith [norm_nonneg uPos] : ‖uPos‖ = 1)
      · have hsq : ‖uNeg‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [uNeg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg, neg_mul, neg_neg,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change (m : ℝ) * (c * c) + (m : ℝ) * (c * c) = 1
          linarith [hc_sq]
        simpa [pair] using (by nlinarith [norm_nonneg uNeg] : ‖uNeg‖ = 1)
    · fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | (
        simp only [pair, uPos, uNeg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fintype.sum_sum_type]
        simp [mul_neg, neg_mul])
  let W : Submodule ℝ (EuclideanSpace ℝ (n ⊕ n)) := (Submodule.span ℝ (Set.range pair))ᗮ
  have hmem_W : ∀ x : EuclideanSpace ℝ (n ⊕ n),
      x ∈ W ↔ inner ℝ uPos x = 0 ∧ inner ℝ uNeg x = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal]
    exact ⟨fun h ↦ ⟨h uPos (Submodule.subset_span ⟨0, rfl⟩),
        h uNeg (Submodule.subset_span ⟨1, rfl⟩)⟩,
      fun ⟨h0, h1⟩ y hy ↦ Submodule.span_induction
        (by rintro _ ⟨p, rfl⟩; fin_cases p <;> [exact h0; exact h1]) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hy⟩
  have hG_uPos : G.adjMatrix ℝ *ᵥ ⇑uPos = (k : ℝ) • ⇑uPos := by
    ext v; change (G.adjMatrix ℝ *ᵥ Function.const (n ⊕ n) c) v = _
    rw [SimpleGraph.adjMatrix_mulVec_const_apply, hReg v]; simp [uPos]
  have hG_uNeg : G.adjMatrix ℝ *ᵥ ⇑uNeg = (-(k : ℝ)) • ⇑uNeg := by
    ext (i | j) <;> rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · have h0 : ∑ x : n, G.adjMatrix ℝ (Sum.inl i) (Sum.inl x) * (⇑uNeg) (Sum.inl x) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          simp [SimpleGraph.adjMatrix_apply, not_adj_inl_inl_of_isBipartiteWith hBip]
      rw [h0, zero_add]
      have h1 : ∑ y : n, G.adjMatrix ℝ (Sum.inl i) (Sum.inr y) * (⇑uNeg) (Sum.inr y) =
          (∑ y : n, G.adjMatrix ℝ (Sum.inl i) (Sum.inr y)) * (-c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1, sum_adjMatrix_inl_inr_of_regular hBip hReg i]; simp [uNeg]
    · have h0 : ∑ y : n, G.adjMatrix ℝ (Sum.inr j) (Sum.inr y) * (⇑uNeg) (Sum.inr y) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          simp [SimpleGraph.adjMatrix_apply, not_adj_inr_inr_of_isBipartiteWith hBip]
      rw [h0, add_zero]
      have h1 : ∑ x : n, G.adjMatrix ℝ (Sum.inr j) (Sum.inl x) * (⇑uNeg) (Sum.inl x) =
          (∑ x : n, G.adjMatrix ℝ (Sum.inr j) (Sum.inl x)) * c := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1, sum_adjMatrix_inr_inl_of_regular hBip hReg j]; simp [uNeg]
  let T : Module.End ℝ (EuclideanSpace ℝ (n ⊕ n)) := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hTsym : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hT_uPos : T uPos = (k : ℝ) • uPos := by
    ext v; simpa [T, Matrix.toLpLin_apply] using congrFun hG_uPos v
  have hT_uNeg : T uNeg = (-(k : ℝ)) • uNeg := by
    ext v; simpa [T, Matrix.toLpLin_apply] using congrFun hG_uNeg v
  have hInvW : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
    obtain ⟨hx0, hx1⟩ := (hmem_W x).mp hx
    refine (hmem_W (T x)).mpr ⟨?_, ?_⟩
    · rw [← hTsym uPos x, hT_uPos, inner_smul_left, RCLike.conj_to_real, hx0, mul_zero]
    · rw [← hTsym uNeg x, hT_uNeg, inner_smul_left, RCLike.conj_to_real, hx1, mul_zero]
  have hnW : Module.finrank ℝ W = 2 * m - 2 := by
    have horth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range pair))
    rw [finrank_span_eq_card hpair_ortho.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace, hcard_sum] at horth
    dsimp only [W]; omega
  let hTW : (T.restrict hInvW).IsSymmetric := hTsym.restrict_invariant hInvW
  let bW : OrthonormalBasis (Fin (2 * m - 2)) ℝ W := hTW.eigenvectorBasis hnW
  let μ : Fin (2 * m - 2) → ℝ := hTW.eigenvalues hnW
  have heigG_W : ∀ r : Fin (2 * m - 2),
      G.adjMatrix ℝ *ᵥ ⇑(bW r : EuclideanSpace ℝ (n ⊕ n)) =
        μ r • ⇑(bW r : EuclideanSpace ℝ (n ⊕ n)) := fun r ↦ by
    have hr := congrArg Subtype.val (hTW.apply_eigenvectorBasis hnW r)
    ext v; exact congrFun (congrArg WithLp.ofLp hr) v
  have heigGc_W : ∀ r : Fin (2 * m - 2),
      (bipartiteCompl G).adjMatrix ℝ *ᵥ ⇑(bW r : EuclideanSpace ℝ (n ⊕ n)) =
        (-μ r) • ⇑(bW r : EuclideanSpace ℝ (n ⊕ n)) := fun r ↦ by
    obtain ⟨h0, h1⟩ := (hmem_W _).mp (bW r).2
    let x : (n ⊕ n) → ℝ := ⇑(bW r : EuclideanSpace ℝ (n ⊕ n))
    have hsum_pos : (∑ a : n, x (Sum.inl a)) + (∑ b : n, x (Sum.inr b)) = 0 := by
      simp only [uPos, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Function.const_apply, Fintype.sum_sum_type, ← Finset.sum_mul] at h0
      have h0' : ((∑ a : n, x (Sum.inl a)) + ∑ b : n, x (Sum.inr b)) * c = 0 := by
        change _ at h0; linarith
      exact (mul_eq_zero.mp h0').resolve_right hc_ne
    have hsum_neg : (∑ a : n, x (Sum.inl a)) - (∑ b : n, x (Sum.inr b)) = 0 := by
      simp only [uNeg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul] at h1
      have h1' : ((∑ a : n, x (Sum.inl a)) - ∑ b : n, x (Sum.inr b)) * c = 0 := by
        change _ at h1; linarith
      exact (mul_eq_zero.mp h1').resolve_right hc_ne
    have hK_zero : (completeBipartiteGraph n n).adjMatrix ℝ *ᵥ x = 0 := by
      ext (a | b) <;> rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · have h00 : ∑ a' : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inl a) (Sum.inl a') *
            x (Sum.inl a') = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
        have h01 : ∑ b' : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inl a) (Sum.inr b') *
            x (Sum.inr b') = ∑ b' : n, x (Sum.inr b') :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
        rw [h00, h01, zero_add, Pi.zero_apply]; linarith
      · have h10 : ∑ a' : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inr b) (Sum.inl a') *
            x (Sum.inl a') = ∑ a' : n, x (Sum.inl a') :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
        have h11 : ∑ b' : n, (completeBipartiteGraph n n).adjMatrix ℝ (Sum.inr b) (Sum.inr b') *
            x (Sum.inr b') = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply]
        rw [h10, h11, add_zero, Pi.zero_apply]; linarith
    have hadd : (bipartiteCompl G).adjMatrix ℝ *ᵥ x + G.adjMatrix ℝ *ᵥ x =
        (completeBipartiteGraph n n).adjMatrix ℝ *ᵥ x := by
      rw [← Matrix.add_mulVec, adjMatrix_bipartiteCompl_add hBip ℝ]
    rw [hK_zero, show G.adjMatrix ℝ *ᵥ x = μ r • x from heigG_W r] at hadd
    ext v; have hv := congrFun hadd v
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hv ⊢; linarith
  let vecSum : Fin 2 ⊕ Fin (2 * m - 2) → EuclideanSpace ℝ (n ⊕ n) :=
    Sum.elim pair fun r ↦ (bW r : EuclideanSpace ℝ (n ⊕ n))
  have hvec_ortho : Orthonormal ℝ vecSum := by
    refine ⟨?_, ?_⟩
    · rintro (p | r) <;> [exact hpair_ortho.1 p; exact bW.orthonormal.1 r]
    · rintro (p₁ | r₁) (p₂ | r₂) hne
      · exact hpair_ortho.2 fun h ↦ hne (congrArg Sum.inl h)
      · have hW := (hmem_W _).mp (bW r₂).2; fin_cases p₁ <;> [exact hW.1; exact hW.2]
      · have hW := (hmem_W _).mp (bW r₁).2
        rw [real_inner_comm]; fin_cases p₂ <;> [exact hW.1; exact hW.2]
      · exact bW.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hcard_idx : Fintype.card (Fin 2 ⊕ Fin (2 * m - 2)) = Fintype.card (n ⊕ n) := by
    simp [hcard_sum]; omega
  have hRegc : (bipartiteCompl G).IsRegularOfDegree (m - k) :=
    isRegularOfDegree_bipartiteCompl hBip hReg
  have hGc_uPos : (bipartiteCompl G).adjMatrix ℝ *ᵥ ⇑uPos = ((m - k : ℕ) : ℝ) • ⇑uPos := by
    ext v; change ((bipartiteCompl G).adjMatrix ℝ *ᵥ Function.const (n ⊕ n) c) v = _
    rw [SimpleGraph.adjMatrix_mulVec_const_apply, hRegc v]; simp [uPos]
  have hGc_uNeg : (bipartiteCompl G).adjMatrix ℝ *ᵥ ⇑uNeg = (-((m - k : ℕ) : ℝ)) • ⇑uNeg := by
    have hK_uNeg : (completeBipartiteGraph n n).adjMatrix ℝ *ᵥ ⇑uNeg = -(m : ℝ) • ⇑uNeg := by
      ext (a | b) <;> rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;>
        simp [uNeg, SimpleGraph.adjMatrix_apply, m]
    have hadd : (bipartiteCompl G).adjMatrix ℝ *ᵥ ⇑uNeg + G.adjMatrix ℝ *ᵥ ⇑uNeg =
        (completeBipartiteGraph n n).adjMatrix ℝ *ᵥ ⇑uNeg := by
      rw [← Matrix.add_mulVec, adjMatrix_bipartiteCompl_add hBip ℝ]
    rw [hK_uNeg, hG_uNeg] at hadd
    ext v; have hv := congrFun hadd v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rw [Nat.cast_sub hkm]
    change ((bipartiteCompl G).adjMatrix ℝ *ᵥ ⇑uNeg) v + -(k : ℝ) * (⇑uNeg) v =
      -(m : ℝ) * (⇑uNeg) v at hv
    linarith
  have hsplit : ∀ (f : Fin 2 → ℝ) (g : Fin (2 * m - 2) → ℝ),
      Multiset.map (Sum.elim f g) Finset.univ.val =
        {f 0, f 1} + Multiset.map g Finset.univ.val := fun f g ↦ by
    change Multiset.map (Sum.elim f g) (Finset.univ.val.disjSum Finset.univ.val) = _
    rw [Multiset.map_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [Multiset.insert_eq_cons]
  have hrG := roots_charpoly_eq_map_of_orthonormal hcard_idx (G.adjMatrix ℝ) hvec_ortho
    (Sum.elim ![(k : ℝ), -(k : ℝ)] μ) (by
      rintro (p | r)
      · fin_cases p <;> [simpa [vecSum, pair] using hG_uPos; simpa [vecSum, pair] using hG_uNeg]
      · simpa [vecSum] using heigG_W r)
  have hrGc := roots_charpoly_eq_map_of_orthonormal hcard_idx ((bipartiteCompl G).adjMatrix ℝ)
    hvec_ortho (Sum.elim ![((m - k : ℕ) : ℝ), -((m - k : ℕ) : ℝ)] fun r ↦ -μ r) (by
      rintro (p | r)
      · fin_cases p <;> [simpa [vecSum, pair] using hGc_uPos; simpa [vecSum, pair] using hGc_uNeg]
      · simpa [vecSum] using heigGc_W r)
  rw [hsplit] at hrG hrGc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrG hrGc
  let S : Multiset ℝ := Multiset.map μ Finset.univ.val
  have hS_neg : Multiset.map (fun r ↦ -μ r) Finset.univ.val = S := by
    have hmap : (G.adjMatrix ℝ).charpoly.roots.map Neg.neg = (G.adjMatrix ℝ).charpoly.roots := by
      rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map]
      have hfun : (Neg.neg ∘ G.adjEigenvalues) = G.adjEigenvalues ∘ Fin.revPerm := by
        funext q; simp [hBip.isBipartite.adjEigenvalues_rev]
      rw [hfun, ← Multiset.map_map,
        show Multiset.map ⇑Fin.revPerm Finset.univ.val = Finset.univ.val from
          congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)]
    rw [hrG, Multiset.map_add, Multiset.map_map] at hmap
    have hpair_neg : Multiset.map Neg.neg {(k : ℝ), -(k : ℝ)} = {(k : ℝ), -(k : ℝ)} := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, neg_neg]
      exact Multiset.cons_swap _ _ 0
    rw [hpair_neg] at hmap; exact add_left_cancel hmap
  rw [hS_neg] at hrGc
  have hne_bW : ∀ r : Fin (2 * m - 2),
      (⇑(bW r : EuclideanSpace ℝ (n ⊕ n)) : (n ⊕ n) → ℝ) ≠ 0 := fun r h0 ↦ by
    have hnorm : ‖bW r‖ = 1 := bW.orthonormal.1 r
    have h0' : bW r = 0 := Subtype.ext <| by ext v; exact congrFun h0 v
    simp [h0'] at hnorm
  refine ⟨S, fun x hx ↦ ?_, hrG, hrGc⟩
  have hx' : x ∈ S := hx
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx'
  have habsG := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul (hne_bW r) (heigG_W r)
  rw [← SimpleGraph.adjSpectralRadius_def, adjSpectralRadius_eq_of_isRegularOfDegree hReg] at habsG
  have habsGc := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul (hne_bW r) (heigGc_W r)
  rw [abs_neg, ← SimpleGraph.adjSpectralRadius_def,
    adjSpectralRadius_eq_of_isRegularOfDegree hRegc] at habsGc
  exact ⟨habsG, habsGc⟩

/-- Multiset relation between the characteristic roots of `bipartiteCompl G` and `G`. -/
theorem roots_charpoly_bipartiteCompl {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    {k : ℕ} (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k) (hn : 1 ≤ Fintype.card n) :
    ((bipartiteCompl G).adjMatrix ℝ).charpoly.roots + {(k : ℝ), -(k : ℝ)} =
      (G.adjMatrix ℝ).charpoly.roots +
        {((Fintype.card n - k : ℕ) : ℝ), -((Fintype.card n - k : ℕ) : ℝ)} := by
  obtain ⟨S, -, hrG, hrGc⟩ := exists_shared_interior_roots_bipartiteCompl hBip hReg hn
  rw [hrG, hrGc]; ac_rfl

/-- **Interior sorted eigenvalue preservation under `bipartiteCompl`**: for a `k`-regular bipartite
graph `G` on `n ⊕ n`, every interior index `i` (`0 < i` and `i + 1 < Fintype.card (n ⊕ n)`)
satisfies `(bipartiteCompl G).adjEigenvalues i = G.adjEigenvalues i`. -/
theorem adjEigenvalues_bipartiteCompl_interior {n : Type*} [Fintype n] [DecidableEq n]
    {G : SimpleGraph (n ⊕ n)} [DecidableRel G.Adj] [DecidableRel (bipartiteCompl G).Adj]
    {k : ℕ} (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hReg : G.IsRegularOfDegree k)
    {i : Fin (Fintype.card (n ⊕ n))} (hi₀ : 0 < (i : ℕ))
    (hi₁ : (i : ℕ) + 1 < Fintype.card (n ⊕ n)) :
    (bipartiteCompl G).adjEigenvalues i = G.adjEigenvalues i := by
  have hn : 1 ≤ Fintype.card n := by have := Fintype.card_sum (α := n) (β := n); omega
  obtain ⟨S, hS_bounds, hrG, hrGc⟩ := exists_shared_interior_roots_bipartiteCompl hBip hReg hn
  let L : List ℝ := S.sort (· ≥ ·)
  have hL_sorted : L.Pairwise (· ≥ ·) := S.pairwise_sort (· ≥ ·)
  have hL_coe : (L : Multiset ℝ) = S := S.sort_eq (· ≥ ·)
  have hL_mem : ∀ x ∈ L, |x| ≤ (k : ℝ) ∧ |x| ≤ ((Fintype.card n - k : ℕ) : ℝ) := fun x hx ↦
    hS_bounds x (hL_coe ▸ Multiset.mem_coe.mpr hx)
  have hsort_helper : ∀ {H : SimpleGraph (n ⊕ n)} [DecidableRel H.Adj] (a : ℝ),
      0 ≤ a → (∀ x ∈ L, |x| ≤ a) → (H.adjMatrix ℝ).charpoly.roots = {a, -a} + S →
      List.ofFn H.adjEigenvalues = a :: (L ++ [-a]) := by
    intro H _ a ha hbound hrH; rw [SimpleGraph.adjEigenvalues_def]
    refine list_ofFn_eigenvalues₀_eq_of_roots H.isHermitian_adjMatrix_real _ ?_ ?_
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, List.pairwise_append.mpr ⟨hL_sorted, List.pairwise_singleton _ _,
          fun x hx y hy ↦ ?_⟩⟩
      · rcases List.mem_append.mp hy with hyL | hya
        · exact (abs_le.mp (hbound y hyL)).2
        · rw [List.mem_singleton.mp hya]; linarith
      · rw [List.mem_singleton.mp hy]; exact (abs_le.mp (hbound x hx)).1
    · rw [hrH, ← hL_coe]; ext z; simp [List.count_cons, List.count_append]
  have hlistG := hsort_helper (H := G) (k : ℝ) (Nat.cast_nonneg k)
    (fun x hx ↦ (hL_mem x hx).1) hrG
  have hlistGc := hsort_helper (H := bipartiteCompl G) ((Fintype.card n - k : ℕ) : ℝ)
    (Nat.cast_nonneg _) (fun x hx ↦ (hL_mem x hx).2) hrGc
  have hlen : L.length + 2 = Fintype.card (n ⊕ n) := by
    simpa using (congrArg List.length hlistG).symm
  obtain ⟨t, ht⟩ : ∃ t, (i : ℕ) = t + 1 := ⟨(i : ℕ) - 1, by omega⟩
  have htL : t < L.length := by omega
  have ht_lt : t + 1 < Fintype.card (n ⊕ n) := ht ▸ i.isLt
  have hgetG := congrArg (fun l : List ℝ ↦ l[t + 1]?) hlistG
  have hgetGc := congrArg (fun l : List ℝ ↦ l[t + 1]?) hlistGc
  simp only [List.getElem?_ofFn, ht_lt, ↓reduceDIte, List.getElem?_cons_succ,
    List.getElem?_append_left htL] at hgetG hgetGc
  have hi_eq : (⟨t + 1, ht_lt⟩ : Fin (Fintype.card (n ⊕ n))) = i := Fin.ext ht.symm
  rw [← hi_eq]; exact Option.some.inj (hgetGc.trans hgetG.symm)

/-- **Bipartite complement Ramanujan preservation**: if `G : SimpleGraph (n ⊕ n)` is bipartite with
parts `Set.range Sum.inl` and `Set.range Sum.inr`, satisfies `IsRamanujanGraph G k`, and
`k ≤ |n| / 2`, then `bipartiteCompl G` is an `(|n| - k)`-regular Ramanujan graph. -/
theorem isRamanujanGraph_bipartiteCompl {n : Type*} [Fintype n]
    {G : SimpleGraph (n ⊕ n)} {k : ℕ}
    (hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hRam : IsRamanujanGraph G k) (hk : (k : ℝ) ≤ (Fintype.card n : ℝ) / 2) :
    IsRamanujanGraph (bipartiteCompl G) (Fintype.card n - k) := by
  classical
  have hk1 : 1 ≤ k := hRam.one_le_degree
  have h2k_real : ((2 * k : ℕ) : ℝ) ≤ (Fintype.card n : ℝ) := by push_cast; linarith
  have h2k : 2 * k ≤ Fintype.card n := Nat.cast_le.mp h2k_real
  have hcard : 4 ≤ Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  refine isRamanujanGraph_iff.mpr ⟨by omega, by omega,
    isRegularOfDegree_bipartiteCompl hBip hRam.isRegularOfDegree, ?_⟩
  rw [adjEigenvalues_bipartiteCompl_interior hBip hRam.isRegularOfDegree
    (show 0 < (⟨1, by omega⟩ : Fin (Fintype.card (n ⊕ n))).val from Nat.one_pos) (by simp; omega)]
  refine hRam.adjEigenvalues_one_le.trans ?_
  have hle_deg : (k : ℝ) - 1 ≤ ((Fintype.card n - k : ℕ) : ℝ) - 1 := by
    have : (k : ℝ) ≤ ((Fintype.card n - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); linarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_deg) (by positivity)

/-- General vertex-set bipartite complement of `G : SimpleGraph V` across `X, Y : Set V`. -/
def bipartiteComplOn {V : Type*} (G : SimpleGraph V) (X Y : Set V) : SimpleGraph V where
  Adj u v := ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧ u ≠ v ∧ ¬G.Adj u v
  symm := ⟨fun _ _ ⟨hpart, hne, hnadj⟩ ↦
    ⟨hpart.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩), hne.symm,
      fun hadj ↦ hnadj hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `bipartiteComplOn`. -/
theorem bipartiteComplOn_def {V : Type*} (G : SimpleGraph V) (X Y : Set V) :
    bipartiteComplOn G X Y =
      { Adj := fun u v ↦ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧ u ≠ v ∧ ¬G.Adj u v
        symm := ⟨fun _ _ ⟨hpart, hne, hnadj⟩ ↦
          ⟨hpart.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩), hne.symm,
            fun hadj ↦ hnadj hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem bipartiteComplOn_adj {V : Type*} (G : SimpleGraph V) (X Y : Set V)
    (u v : V) : (bipartiteComplOn G X Y).Adj u v ↔
      ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧ u ≠ v ∧ ¬G.Adj u v := by rfl

@[simp] theorem bipartiteComplOn_range_inl_inr {X Y : Type*} (G : SimpleGraph (X ⊕ Y)) :
    bipartiteComplOn G (Set.range Sum.inl) (Set.range Sum.inr) = bipartiteCompl G := by
  ext (x₁ | y₁) (x₂ | y₂) <;> simp [bipartiteComplOn_adj]

/-- General vertex-set version of `isRamanujanGraph_bipartiteCompl` on `G : SimpleGraph V`. -/
theorem isRamanujanGraph_bipartiteComplOn {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Set V} {m k : ℕ}
    (hBip : G.IsBipartiteWith X Y) (hDisj : Disjoint X Y) (hUniv : X ∪ Y = Set.univ)
    (hcardX : Nat.card X = m) (hcardY : Nat.card Y = m)
    (hRam : IsRamanujanGraph G k) (hk : (k : ℝ) ≤ (m : ℝ) / 2) :
    IsRamanujanGraph (bipartiteComplOn G X Y) (m - k) := by
  classical
  have hCompl : Y = Xᶜ := by
    ext v; have hall : v ∈ X ∪ Y := hUniv ▸ Set.mem_univ v
    exact ⟨fun hvY hvX ↦ Set.disjoint_left.mp hDisj hvX hvY, fun hvXc ↦ hall.resolve_left hvXc⟩
  have hFcardX : Fintype.card X = m := by rwa [← Nat.card_eq_fintype_card]
  have hFcardXc : Fintype.card (Xᶜ : Set V) = m := by
    rw [← Nat.card_eq_fintype_card, ← hCompl]; exact hcardY
  let eX : Fin m ≃ X := (Fintype.equivFinOfCardEq hFcardX).symm
  let eXc : Fin m ≃ (Xᶜ : Set V) := (Fintype.equivFinOfCardEq hFcardXc).symm
  let e : Fin m ⊕ Fin m ≃ V := (Equiv.sumCongr eX eXc).trans (Equiv.Set.sumCompl X)
  let G' : SimpleGraph (Fin m ⊕ Fin m) := G.comap e
  let φ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hBip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · rcases hBip.mem_of_adj hadj with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact False.elim (Set.disjoint_left.mp hDisj (eX i₂).2 h2);
          exact False.elim (Set.disjoint_left.mp hDisj (eX i₁).2 h1)]
    · exact Or.inl ⟨⟨i₁, rfl⟩, ⟨j₂, rfl⟩⟩
    · exact Or.inr ⟨⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩
    · rcases hBip.mem_of_adj hadj with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [exact False.elim ((eXc j₁).2 h1); exact False.elim ((eXc j₂).2 h2)]
  have hRamCompl' : IsRamanujanGraph (bipartiteCompl G') (m - k) := by
    simpa [Fintype.card_fin] using isRamanujanGraph_bipartiteCompl hBip'
      ((Iso.isRamanujanGraph_iff φ).mpr hRam) (by simpa [Fintype.card_fin] using hk)
  let ψ : bipartiteCompl G' ≃g bipartiteComplOn G X Y :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v; rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
        · simp only [bipartiteCompl_adj_inl_inl, iff_false, bipartiteComplOn_adj]
          rintro ⟨⟨_, h2⟩ | ⟨h1, _⟩, _, _⟩ <;>
            [exact Set.disjoint_left.mp hDisj (eX i₂).2 h2;
              exact Set.disjoint_left.mp hDisj (eX i₁).2 h1]
        · exact ⟨fun ⟨_, _, hn⟩ ↦ hn, fun hn ↦
            ⟨Or.inl ⟨(eX i₁).2, hCompl.symm ▸ (eXc j₂).2⟩, e.injective.ne Sum.inl_ne_inr, hn⟩⟩
        · exact ⟨fun ⟨_, _, hn⟩ ↦ hn, fun hn ↦
            ⟨Or.inr ⟨hCompl.symm ▸ (eXc j₁).2, (eX i₂).2⟩, e.injective.ne Sum.inr_ne_inl, hn⟩⟩
        · simp only [bipartiteCompl_adj_inr_inr, iff_false, bipartiteComplOn_adj]
          rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, _, _⟩ <;> [exact (eXc j₁).2 h1; exact (eXc j₂).2 h2] }
  exact (Iso.isRamanujanGraph_iff ψ).mp hRamCompl'

end BipartiteComplementRamanujan

/-! ### 2. Disjoint Four-Cycles and Their Bipartite Complements (Lemma 8) -/

section DisjointFourCycles

/-- `k` disjoint copies of `C_4 = K_{2, 2}` on `(Fin k × Fin 2) ⊕ (Fin k × Fin 2)`. -/
def disjointFourCycles (k : ℕ) : SimpleGraph ((Fin k × Fin 2) ⊕ (Fin k × Fin 2)) where
  Adj | .inl p, .inr q => p.1 = q.1 | .inr q, .inl p => q.1 = p.1 | _, _ => False
  symm := ⟨by rintro (p₁ | q₁) (p₂ | q₂) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (p | q) h <;> exact h⟩

/-- Definitional expansion of `disjointFourCycles`. -/
theorem disjointFourCycles_def (k : ℕ) :
    disjointFourCycles k =
      { Adj := fun u v ↦ match u, v with
          | .inl p, .inr q => p.1 = q.1 | .inr q, .inl p => q.1 = p.1 | _, _ => False
        symm := ⟨by rintro (p₁ | q₁) (p₂ | q₂) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by rintro (p | q) h <;> exact h⟩ } := by rfl

@[simp] theorem disjointFourCycles_adj_inl_inl (k : ℕ) (p₁ p₂ : Fin k × Fin 2) :
    ¬(disjointFourCycles k).Adj (Sum.inl p₁) (Sum.inl p₂) := by exact id

@[simp, grind =] theorem disjointFourCycles_adj_inl_inr (k : ℕ) (p q : Fin k × Fin 2) :
    (disjointFourCycles k).Adj (Sum.inl p) (Sum.inr q) ↔ p.1 = q.1 := by rfl

@[simp, grind =] theorem disjointFourCycles_adj_inr_inl (k : ℕ) (q p : Fin k × Fin 2) :
    (disjointFourCycles k).Adj (Sum.inr q) (Sum.inl p) ↔ q.1 = p.1 := by rfl

@[simp] theorem disjointFourCycles_adj_inr_inr (k : ℕ) (q₁ q₂ : Fin k × Fin 2) :
    ¬(disjointFourCycles k).Adj (Sum.inr q₁) (Sum.inr q₂) := by exact id

/-- Constructive decidability of adjacency on `disjointFourCycles k`. -/
instance instDecidableRelDisjointFourCyclesAdj (k : ℕ) :
    DecidableRel (disjointFourCycles k).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [disjointFourCycles_adj_inl_inl, disjointFourCycles_adj_inl_inr,
    disjointFourCycles_adj_inr_inl, disjointFourCycles_adj_inr_inr] <;> infer_instance

/-- `disjointFourCycles k` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_disjointFourCycles (k : ℕ) :
    (disjointFourCycles k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
  rintro (p₁ | q₁) (p₂ | q₂) h <;>
    [exact False.elim h; exact Or.inl ⟨⟨p₁, rfl⟩, ⟨q₂, rfl⟩⟩;
      exact Or.inr ⟨⟨q₁, rfl⟩, ⟨p₂, rfl⟩⟩; exact False.elim h]

/-- `disjointFourCycles k` is bipartite. -/
theorem isBipartite_disjointFourCycles (k : ℕ) : (disjointFourCycles k).IsBipartite :=
  (isBipartiteWith_disjointFourCycles k).isBipartite

/-- `disjointFourCycles k` is `2`-regular for every `k : ℕ`. -/
theorem isRegularOfDegree_disjointFourCycles (k : ℕ) :
    (disjointFourCycles k).IsRegularOfDegree 2 := by
  rintro (⟨c, a⟩ | ⟨c, b⟩) <;> rw [← (disjointFourCycles k).card_neighborFinset_eq_degree]
  · have hnb : (disjointFourCycles k).neighborFinset (Sum.inl (c, a)) =
        {Sum.inr (c, 0), Sum.inr (c, 1)} := by
      ext (⟨c', a'⟩ | ⟨c', b'⟩) <;> [simp [SimpleGraph.mem_neighborFinset];
        (fin_cases b' <;> simp [SimpleGraph.mem_neighborFinset, eq_comm])]
    rw [hnb, Finset.card_pair (by simp)]
  · have hnb : (disjointFourCycles k).neighborFinset (Sum.inr (c, b)) =
        {Sum.inl (c, 0), Sum.inl (c, 1)} := by
      ext (⟨c', a'⟩ | ⟨c', b'⟩)
      · fin_cases a' <;> simp [SimpleGraph.mem_neighborFinset, eq_comm]
      · simp [SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_pair (by simp)]

/-- Exact characteristic-root multiset of `disjointFourCycles k`: `2^k, (-2)^k, 0^{2k}`. -/
theorem roots_charpoly_disjointFourCycles (k : ℕ) :
    ((disjointFourCycles k).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate k 2 + Multiset.replicate k (-2) + Multiset.replicate (2 * k) 0 := by
  classical
  have hK₂₂_eq : bipartiteCompl (⊥ : SimpleGraph (Fin 2 ⊕ Fin 2)) =
      completeBipartiteGraph (Fin 2) (Fin 2) := by ext (a | b) (a' | b') <;> simp
  have hBip_bot : (⊥ : SimpleGraph (Fin 2 ⊕ Fin 2)).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := ⟨by simp [Set.disjoint_iff_forall_ne], by simp⟩
  have hReg_bot : (⊥ : SimpleGraph (Fin 2 ⊕ Fin 2)).IsRegularOfDegree 0 := fun _ ↦ by simp
  have hr_bot := roots_charpoly_bipartiteCompl hBip_bot hReg_bot (by decide : 1 ≤ Fintype.card _)
  rw [SimpleGraph.adjMatrix_bot, Matrix.charpoly_zero, Fintype.card_sum, Fintype.card_fin,
    Polynomial.roots_X_pow] at hr_bot
  have hr₄ : ((completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix ℝ).charpoly.roots =
      {2, -2, 0, 0} := by
    rw [← hK₂₂_eq]; ext z; have hz := congrArg (Multiset.count z) hr_bot
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_nsmul,
      Nat.cast_zero, neg_zero] at hz ⊢
    rcases eq_or_ne z 2 with rfl | h2
    · norm_num at hz ⊢; omega
    · rcases eq_or_ne z (-2) with rfl | hn2
      · norm_num at hz ⊢; omega
      · rcases eq_or_ne z 0 with rfl | h0
        · norm_num at hz ⊢; omega
        · norm_num [h2, hn2, h0, Ne.symm h2, Ne.symm hn2, Ne.symm h0] at hz ⊢; omega
  have hroots_k : ∀ t : ℕ, ((disjointFourCycles t).adjMatrix ℝ).charpoly.roots =
      t • ({2, -2, 0, 0} : Multiset ℝ) := by
    intro t
    let e : (Σ _ : Fin t, Fin 2 ⊕ Fin 2) ≃ ((Fin t × Fin 2) ⊕ (Fin t × Fin 2)) :=
      { toFun | ⟨c, .inl a⟩ => .inl (c, a) | ⟨c, .inr b⟩ => .inr (c, b)
        invFun | .inl (c, a) => ⟨c, .inl a⟩ | .inr (c, b) => ⟨c, .inr b⟩
        left_inv := by rintro ⟨c, a | b⟩ <;> rfl
        right_inv := by rintro (⟨c, a⟩ | ⟨c, b⟩) <;> rfl }
    have hsub : ((disjointFourCycles t).adjMatrix ℝ).reindex e.symm e.symm =
        Matrix.blockDiagonal' (fun _ : Fin t ↦
          (completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix ℝ) := by
      ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
      by_cases hc : c₁ = c₂
      · subst hc; rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂ <;>
          simp [e, Matrix.reindex_apply, SimpleGraph.adjMatrix_apply]
      · rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂ <;>
          simp [e, hc, Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne,
            SimpleGraph.adjMatrix_apply]
    have hchar : ((disjointFourCycles t).adjMatrix ℝ).charpoly =
        (Matrix.blockDiagonal' (fun _ : Fin t ↦
          (completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix ℝ)).charpoly := by
      rw [← hsub, Matrix.charpoly_reindex]
    rw [hchar, Matrix.roots_charpoly_blockDiagonal', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hr₄]
  rw [hroots_k k]
  induction k with
  | zero => simp
  | succ t ih =>
    rw [succ_nsmul, ih, Multiset.replicate_succ, Multiset.replicate_succ,
      show 2 * (t + 1) = 2 * t + 2 by ring, Multiset.replicate_add]
    ext z; simp [Multiset.count_cons, Multiset.count_add]; ring

/-- For `1 ≤ k`, `disjointFourCycles k` is a `2`-regular Ramanujan graph. -/
theorem isRamanujanGraph_disjointFourCycles {k : ℕ} (hk : 1 ≤ k) :
    IsRamanujanGraph (disjointFourCycles k) 2 := by
  have hcard : 2 ≤ Fintype.card ((Fin k × Fin 2) ⊕ (Fin k × Fin 2)) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  refine isRamanujanGraph_iff.mpr ⟨hcard, by decide, isRegularOfDegree_disjointFourCycles k, ?_⟩
  have hle := adjEigenvalues_le_of_isRegularOfDegree (isRegularOfDegree_disjointFourCycles k)
    ⟨1, by omega⟩
  norm_num at hle ⊢; exact hle

/-- `bipartiteCompl (disjointFourCycles k)` is `(2 * k - 2)`-regular. -/
theorem isRegularOfDegree_bipartiteCompl_disjointFourCycles (k : ℕ)
    [(bipartiteCompl (disjointFourCycles k)).LocallyFinite] :
    (bipartiteCompl (disjointFourCycles k)).IsRegularOfDegree (2 * k - 2) := by
  have hcard : Fintype.card (Fin k × Fin 2) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  simpa [hcard] using isRegularOfDegree_bipartiteCompl (isBipartiteWith_disjointFourCycles k)
    (isRegularOfDegree_disjointFourCycles k)

/-- **Exact spectrum of `(k C_4)_b^c` (`2 ≤ k`)**: `±(2k - 2), (±2)^{k - 1}, 0^{2k}`. -/
theorem roots_charpoly_bipartiteCompl_disjointFourCycles {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (bipartiteCompl (disjointFourCycles k)).Adj] :
    ((bipartiteCompl (disjointFourCycles k)).adjMatrix ℝ).charpoly.roots =
      {((2 * k - 2 : ℕ) : ℝ), -((2 * k - 2 : ℕ) : ℝ)} + Multiset.replicate (k - 1) 2 +
        Multiset.replicate (k - 1) (-2) + Multiset.replicate (2 * k) 0 := by
  have hcard : Fintype.card (Fin k × Fin 2) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hrel := roots_charpoly_bipartiteCompl (isBipartiteWith_disjointFourCycles k)
    (isRegularOfDegree_disjointFourCycles k) (by omega)
  rw [hcard, roots_charpoly_disjointFourCycles] at hrel
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
  · ext z; have hz := congrArg (Multiset.count z) hrel
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
      Multiset.count_singleton] at hz ⊢
    rcases eq_or_ne z 2 with rfl | hz2
    · norm_num at hz ⊢; omega
    · rcases eq_or_ne z (-2) with rfl | hzn2
      · norm_num at hz ⊢; omega
      · rcases eq_or_ne z 0 with rfl | hz0
        · norm_num at hz ⊢; omega
        · norm_num [hz2, hzn2, hz0, Ne.symm hz2, Ne.symm hzn2, Ne.symm hz0] at hz ⊢; omega
  · have hpos_top : (2 : ℝ) < ((2 * (m + 1) - 2 : ℕ) : ℝ) := by
      have hnat : 2 < 2 * (m + 1) - 2 := by omega
      exact_mod_cast hnat
    have hneg_bot : -((2 * (m + 1) - 2 : ℕ) : ℝ) < (-2 : ℝ) := by linarith
    ext z; have hz := congrArg (Multiset.count z) hrel
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at hz ⊢
    rcases eq_or_ne z 2 with rfl | hz2
    · have hne : (2 : ℝ) ≠ ((2 * (m + 1) - 2 : ℕ) : ℝ) := hpos_top.ne
      have hne' : (2 : ℝ) ≠ -((2 * (m + 1) - 2 : ℕ) : ℝ) := by linarith
      norm_num [hne, hne', hne.symm, hne'.symm] at hz ⊢; omega
    · rcases eq_or_ne z (-2) with rfl | hzn2
      · have hne : (-2 : ℝ) ≠ ((2 * (m + 1) - 2 : ℕ) : ℝ) := by linarith
        have hne' : (-2 : ℝ) ≠ -((2 * (m + 1) - 2 : ℕ) : ℝ) := hneg_bot.ne'
        norm_num [hne, hne', hne.symm, hne'.symm] at hz ⊢; omega
      · norm_num [hz2, hzn2, Ne.symm hz2, Ne.symm hzn2] at hz ⊢; omega

/-- **Ramanujan property of `(k C_4)_b^c` (`2 ≤ k`)**. -/
theorem isRamanujanGraph_bipartiteCompl_disjointFourCycles {k : ℕ} (hk : 2 ≤ k) :
    IsRamanujanGraph (bipartiteCompl (disjointFourCycles k)) (2 * k - 2) := by
  have hcard : Fintype.card (Fin k × Fin 2) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hk_real : (2 : ℝ) ≤ (Fintype.card (Fin k × Fin 2) : ℝ) / 2 := by
    rw [hcard]; push_cast; have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  simpa [hcard] using isRamanujanGraph_bipartiteCompl (isBipartiteWith_disjointFourCycles k)
    (isRamanujanGraph_disjointFourCycles (by omega)) hk_real

/-- For `3 ≤ k`, `bipartiteCompl (disjointFourCycles k)` is connected. -/
theorem connected_bipartiteCompl_disjointFourCycles {k : ℕ} (hk : 3 ≤ k) :
    (bipartiteCompl (disjointFourCycles k)).Connected := by
  let H := bipartiteCompl (disjointFourCycles k)
  let c₀ : Fin k := ⟨0, by omega⟩; let c₁ : Fin k := ⟨1, by omega⟩; let c₂ : Fin k := ⟨2, by omega⟩
  let v₀ : (Fin k × Fin 2) ⊕ (Fin k × Fin 2) := Sum.inl (c₀, 0)
  have : Nonempty ((Fin k × Fin 2) ⊕ (Fin k × Fin 2)) := ⟨v₀⟩
  have hreach : ∀ v, H.Reachable v₀ v := by
    have hc₀₁ : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
    have hc₀₂ : c₀ ≠ c₂ := by simp [c₀, c₂, Fin.ext_iff]
    have hc₁₂ : c₁ ≠ c₂ := by simp [c₁, c₂, Fin.ext_iff]
    have hr_inr : ∀ (c : Fin k) (b : Fin 2), c ≠ c₀ → H.Reachable v₀ (Sum.inr (c, b)) :=
      fun c b hc ↦ SimpleGraph.Adj.reachable (by simp [H, v₀, hc.symm])
    have hr_inl : ∀ (c : Fin k) (a : Fin 2), H.Reachable v₀ (Sum.inl (c, a)) := fun c a ↦ by
      by_cases hc1 : c = c₁
      · subst hc1; exact (hr_inr c₂ 0 hc₀₂.symm).trans
          (SimpleGraph.Adj.reachable (by simp [H, hc₁₂.symm]))
      · exact (hr_inr c₁ 0 hc₀₁.symm).trans
          (SimpleGraph.Adj.reachable (by simp [H, Ne.symm hc1]))
    rintro (⟨c, a⟩ | ⟨c, b⟩)
    · exact hr_inl c a
    · by_cases hc0 : c = c₀
      · subst hc0; exact (hr_inl c₁ 0).trans (SimpleGraph.Adj.reachable (by simp [H, hc₀₁.symm]))
      · exact hr_inr c b hc0
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- Exact connectedness threshold: `bipartiteCompl (disjointFourCycles k)` is connected iff `3 ≤ k`.
-/
theorem connected_bipartiteCompl_disjointFourCycles_iff {k : ℕ} :
    (bipartiteCompl (disjointFourCycles k)).Connected ↔ 3 ≤ k := by
  refine ⟨fun hconn ↦ ?_, connected_bipartiteCompl_disjointFourCycles⟩
  by_contra! hlt; interval_cases k
  · obtain ⟨⟨c, _⟩ | ⟨c, _⟩⟩ := hconn.nonempty <;> exact Fin.elim0 c
  · obtain ⟨w⟩ := hconn (Sum.inl (0, 0)) (Sum.inr (0, 0))
    cases w with
    | @cons _ y _ hadj _ =>
      rcases y with ⟨c, a⟩ | ⟨c, b⟩ <;> [exact False.elim hadj; exact hadj (Subsingleton.elim _ _)]
  · let P : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → Prop
      | .inl (c, _) => c = 0 | .inr (c, _) => c = 1
    have hclosed : ∀ {u v}, (bipartiteCompl (disjointFourCycles 2)).Adj u v → P u → P v := by
      rintro (⟨c₁, _⟩ | ⟨c₁, _⟩) (⟨c₂, _⟩ | ⟨c₂, _⟩) hadj hpu
      · exact False.elim hadj
      · change c₁ ≠ c₂ at hadj; change c₁ = 0 at hpu; subst hpu
        fin_cases c₂ <;> [exact (hadj rfl).elim; rfl]
      · change c₁ ≠ c₂ at hadj; change c₁ = 1 at hpu; subst hpu
        fin_cases c₂ <;> [rfl; exact (hadj rfl).elim]
      · exact False.elim hadj
    obtain ⟨w⟩ := hconn (Sum.inl (0, 0)) (Sum.inl (1, 0))
    have hreach : ∀ {u v} (p : (bipartiteCompl (disjointFourCycles 2)).Walk u v), P u → P v := by
      intro u v p; induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun hpu ↦ ih (hclosed hadj hpu)
    exact absurd (hreach w rfl : (1 : Fin 2) = 0) (by decide)

end DisjointFourCycles

/-! ### 3. Bipartite Orthogonal Good Signatures (Lemma 9) and `n = 1` Sharpness -/

section BipartiteOrthogonalGoodSignature

/-- For `C : Matrix n n ℝ` on nonempty `n` with `IsOrthogonalSignedWith α C` and `2 ≤ α`,
`bipartiteSignatureOfMatrix C` is a good signature on `bipartiteSignedGraphOfMatrix C`. -/
theorem IsOrthogonalSignedWith.isGoodSignature_bipartiteSignedGraphOfMatrix
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {α : ℕ} {C : Matrix n n ℝ}
    (hC : IsOrthogonalSignedWith α C) (hα : 2 ≤ α) :
    IsGoodSignature (bipartiteSignedGraphOfMatrix C) α (bipartiteSignatureOfMatrix C) := by
  refine isGoodSignature_iff.mpr ⟨Fintype.card_pos, by omega, ?_⟩
  rw [hC.signedEigenvalues_bipartiteSignedGraphOfMatrix_zero]
  exact sqrt_le_two_mul_sqrt_sub_one hα

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @SimpleGraph.IsRegularOfDegree V G l₁ d ↔ @SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

/-- When `2 ≤ Fintype.card n` and `IsOrthogonalSignedWith α C`, `IsRamanujan` on
`bipartiteSignedGraphOfMatrix C` forces `2 ≤ α`. -/
theorem two_le_of_isOrthogonalSignedWith_of_isRamanujan
    {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ}
    (hn : 2 ≤ Fintype.card n) (hC : IsOrthogonalSignedWith α C)
    (hRam : IsRamanujan (bipartiteSignedGraphOfMatrix C)) : 2 ≤ α := by
  classical
  have hpos : 0 < α := hC.pos
  by_contra! hlt
  have hα1 : α = 1 := by omega
  subst hα1
  have hcard : 3 ≤ Fintype.card (n ⊕ n) := by rw [Fintype.card_sum]; omega
  let _ : DecidableRel (bipartiteSignedGraphOfMatrix C).Adj := fun u v ↦ Classical.propDecidable _
  exact not_isRamanujan_of_isRegularOfDegree_one hcard
    ((isRegularOfDegree_congr _ _ 1).mp hC.isRegularOfDegree_bipartiteSignedGraphOfMatrix) hRam

/-- For `2 ≤ Fintype.card n`, if `C : Matrix n n ℝ` satisfies `IsOrthogonalSignedWith α C` and
`bipartiteSignedGraphOfMatrix C` is Ramanujan, then `bipartiteSignatureOfMatrix C` is a good
signature on `bipartiteSignedGraphOfMatrix C` for degree `α`. -/
theorem isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card
    {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ}
    (hn : 2 ≤ Fintype.card n) (hC : IsOrthogonalSignedWith α C)
    (hRam : IsRamanujan (bipartiteSignedGraphOfMatrix C)) :
    IsGoodSignature (bipartiteSignedGraphOfMatrix C) α (bipartiteSignatureOfMatrix C) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  exact hC.isGoodSignature_bipartiteSignedGraphOfMatrix
    (two_le_of_isOrthogonalSignedWith_of_isRamanujan hn hC hRam)

/-- For `2 ≤ Fintype.card n`, if `C : Matrix n n ℝ` is an orthogonal signed matrix and
`bipartiteSignedGraphOfMatrix C` is a `d`-regular Ramanujan graph, then
`bipartiteSignatureOfMatrix C` is a good signature on `bipartiteSignedGraphOfMatrix C` for degree
`d`. -/
theorem isGoodSignature_of_isOrthogonalSigned_of_two_le_card
    {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} {d : ℕ}
    (hn : 2 ≤ Fintype.card n) (hC : IsOrthogonalSigned C)
    (hRam : IsRamanujanGraph (bipartiteSignedGraphOfMatrix C) d) :
    IsGoodSignature (bipartiteSignedGraphOfMatrix C) d (bipartiteSignatureOfMatrix C) := by
  classical rcases isOrthogonalSigned_iff.mp hC with ⟨α, hCα⟩
  let _ : DecidableRel (bipartiteSignedGraphOfMatrix C).Adj := fun u v ↦ Classical.propDecidable _
  have hd_eq : d = α := hRam.degree_unique
    ((isRegularOfDegree_congr _ _ α).mp hCα.isRegularOfDegree_bipartiteSignedGraphOfMatrix)
  subst hd_eq; exact isGoodSignature_bipartiteSignedGraphOfMatrix_of_two_le_card hn hCα
    hRam.isRamanujan

/-- On `Fin 2` (`α = 2`), `bipartiteSignedGraphOfMatrix hadamardTwo` is a `2`-regular Ramanujan
graph and `bipartiteSignatureOfMatrix hadamardTwo` is a good signature for degree `2`. -/
theorem isRamanujanGraph_and_isGoodSignature_hadamardTwo :
    IsRamanujanGraph (bipartiteSignedGraphOfMatrix hadamardTwo) 2 ∧
      IsGoodSignature (bipartiteSignedGraphOfMatrix hadamardTwo) 2
        (bipartiteSignatureOfMatrix hadamardTwo) := by
  classical
  have hReg : (bipartiteSignedGraphOfMatrix hadamardTwo).IsRegularOfDegree 2 :=
    isOrthogonalSignedWith_hadamardTwo.isRegularOfDegree_bipartiteSignedGraphOfMatrix
  have hRam : IsRamanujanGraph (bipartiteSignedGraphOfMatrix hadamardTwo) 2 := by
    refine isRamanujanGraph_iff.mpr ⟨by simp, by decide, hReg, ?_⟩
    have hle := adjEigenvalues_le_of_isRegularOfDegree hReg ⟨1, by decide⟩
    norm_num at hle ⊢; exact hle
  exact ⟨hRam, isGoodSignature_of_isOrthogonalSigned_of_two_le_card (by decide)
    isOrthogonalSignedWith_hadamardTwo.isOrthogonalSigned hRam⟩

/-- Small-order boundary counterexample on `Fin 1`: `C = 1 : Matrix (Fin 1) (Fin 1) ℝ` satisfies
`C.IsHadamard` and `IsOrthogonalSignedWith 1 C`, and `bipartiteSignedGraphOfMatrix C` ($K_{1,1}$) is
a `1`-regular Ramanujan graph, yet `bipartiteSignatureOfMatrix C` has top signed eigenvalue `1` and
satisfies `¬IsGoodSignature (bipartiteSignedGraphOfMatrix C) 1 (bipartiteSignatureOfMatrix C)`. -/
theorem lemmaNine_counterexample_fin_one :
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    C.IsHadamard ∧ IsOrthogonalSignedWith 1 C ∧
      IsRamanujanGraph (bipartiteSignedGraphOfMatrix C) 1 ∧
      signedEigenvalues (bipartiteSignedGraphOfMatrix C) (bipartiteSignatureOfMatrix C)
        ⟨0, by decide⟩ = 1 ∧
      ¬IsGoodSignature (bipartiteSignedGraphOfMatrix C) 1 (bipartiteSignatureOfMatrix C) := by
  classical let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hHad : C.IsHadamard :=
    ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [C], by simp [C], by simp [C]⟩
  have hOrth : IsOrthogonalSignedWith 1 C := by
    simpa using isOrthogonalSignedWith_of_isHadamard_real hHad
  let G := bipartiteSignedGraphOfMatrix C
  let _ : DecidableRel G.Adj := fun u v ↦ Classical.propDecidable _
  have hBip : G.IsBipartite := isBipartite_bipartiteSignedGraphOfMatrix C
  have hReg : G.IsRegularOfDegree 1 :=
    (isRegularOfDegree_congr _ _ 1).mp hOrth.isRegularOfDegree_bipartiteSignedGraphOfMatrix
  have h0 : G.adjEigenvalues ⟨0, by decide⟩ = 1 := by
    simpa using adjEigenvalues_zero_eq_of_isRegularOfDegree hReg (by decide)
  have hrev : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 1 ⊕ Fin 1))) = Fin.rev ⟨0, by decide⟩ := by
    ext; decide
  have h1 : G.adjEigenvalues ⟨1, by decide⟩ = -1 := by rw [hrev, hBip.adjEigenvalues_rev, h0]
  have hRam : IsRamanujanGraph G 1 := by
    refine isRamanujanGraph_iff.mpr ⟨by decide, le_rfl, hReg, ?_⟩; rw [h1]; norm_num
  have hse0 : signedEigenvalues G (bipartiteSignatureOfMatrix C) ⟨0, by decide⟩ = 1 := by
    simpa using hOrth.signedEigenvalues_bipartiteSignedGraphOfMatrix_zero
  have hnotGood : ¬IsGoodSignature G 1 (bipartiteSignatureOfMatrix C) := fun hgood ↦ by
    have hle := hgood.signedEigenvalues_zero_le
    have hse0' : signedEigenvalues G (bipartiteSignatureOfMatrix C) ⟨0, hgood.card_pos⟩ = 1 := hse0
    rw [hse0'] at hle; norm_num at hle
  exact ⟨hHad, hOrth, hRam, hse0, hnotGood⟩

end BipartiteOrthogonalGoodSignature

end Papers.arxiv_1511_03511
