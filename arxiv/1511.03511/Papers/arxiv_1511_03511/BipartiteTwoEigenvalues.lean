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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_1511_03511.SignedGraphSpectrum

/-!
# Bipartite Signed Graphs with Two Distinct Eigenvalues

This module formalizes under standard Lean axioms the characterization of bipartite signed graphs
with two distinct eigenvalues via orthogonal signed matrices, Hadamard matrices, and conference
matrices from F. Ramezani, *On the signed graphs with two distinct eigenvalues*
(`arXiv:1511.03511v5`, Section 2.2):

1. **Bipartite signed graph construction from `(0, ±1)` matrices**:
   - `bipartiteSignedGraphOfMatrix C` and `bipartiteSignatureOfMatrix C` on `m ⊕ n`, whose signed
     adjacency matrix equals `bipartiteBlockMatrix C`, together with bipartiteness, `α`-regularity,
     and spectrum `{√α, -√α}` when `IsOrthogonalSignedWith α C`.
2. **Orthogonal signed matrix characterization of two-eigenvalue bipartite signed graphs**:
   - `bipartite_hasTwoDistinctSignedEigenvalues_iff` and
     `bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff`: on a `2n`-vertex bipartite
     graph (`1 ≤ n`), `HasTwoDistinctSignedEigenvalues G s` holds if and only if `signedAdjMatrix`
     is permutation-similar to `bipartiteBlockMatrix C` for an `n × n` orthogonal signed matrix `C`.
3. **Complete bipartite (Hadamard) and `(n - 1)`-regular (conference) specializations**:
   - `completeBipartiteGraph_hasTwoDistinctSignedEigenvalues`,
     `completeBipartiteGraph_fin_hasTwoDistinctSignedEigenvalues_iff`, and
     `completeBipartiteGraph_hasTwoDistinctSignedEigenvalues_iff` characterizing two-eigenvalue
     signatures on `K_{n,n}` via `n × n` real Hadamard matrices.
   - `bipartite_pred_regular_hasTwoDistinctSignedEigenvalues` and
     `IsConferenceMatrix.hasTwoDistinctSignedEigenvalues` characterizing two-eigenvalue signatures
     on `(n - 1)`-regular `2n`-vertex bipartite graphs via `n × n` conference matrices (aligning the
     parts along the unique missing perfect matching).
4. **Concrete non-vacuity witnesses**:
   - `hadamardTwo` (`2 × 2` Sylvester–Hadamard matrix on `K_{2,2}`), `conferenceTwo` (`2 × 2`
     antisymmetric conference matrix with spectrum `{±1}`), and `conferenceFour` (`4 × 4`
     antisymmetric conference matrix inducing a `3`-regular `8`-vertex bipartite signed graph with
     spectrum `{±√3}`).

## Main declarations

* `Papers.arxiv_1511_03511.bipartiteSignedGraphOfMatrix`,
  `Papers.arxiv_1511_03511.bipartiteSignatureOfMatrix`,
  `Papers.arxiv_1511_03511.signedAdjMatrix_bipartiteSignedGraphOfMatrix`
* `Papers.arxiv_1511_03511.bipartite_hasTwoDistinctSignedEigenvalues_iff`,
  `Papers.arxiv_1511_03511.bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff`
* `Papers.arxiv_1511_03511.completeBipartiteGraph_hasTwoDistinctSignedEigenvalues`,
  `Papers.arxiv_1511_03511.completeBipartiteGraph_fin_hasTwoDistinctSignedEigenvalues_iff`,
  `Papers.arxiv_1511_03511.completeBipartiteGraph_hasTwoDistinctSignedEigenvalues_iff`
* `Papers.arxiv_1511_03511.bipartite_pred_regular_hasTwoDistinctSignedEigenvalues`,
  `Papers.arxiv_1511_03511.IsConferenceMatrix.hasTwoDistinctSignedEigenvalues`
* `Papers.arxiv_1511_03511.hadamardTwo`,
  `Papers.arxiv_1511_03511.conferenceTwo`,
  `Papers.arxiv_1511_03511.conferenceFour`

## Source correspondence

* Section 2.2, Bipartite signed graphs (`main.tex` lines 253–304):
  * Lemma 2 (`main.tex` lines 256–288): `bipartite_hasTwoDistinctSignedEigenvalues_iff`,
    `bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff`.
  * Corollary 1 (`main.tex` lines 296–299):
    `completeBipartiteGraph_hasTwoDistinctSignedEigenvalues`,
    `completeBipartiteGraph_fin_hasTwoDistinctSignedEigenvalues_iff`,
    `completeBipartiteGraph_hasTwoDistinctSignedEigenvalues_iff`.
  * Corollary 2 (`main.tex` lines 300–303):
    `bipartite_pred_regular_hasTwoDistinctSignedEigenvalues`,
    `IsConferenceMatrix.hasTwoDistinctSignedEigenvalues`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1511_03511

/-! ### Bipartite Signed Graphs with Two Distinct Eigenvalues -/

section BipartiteTwoEigenvalues

/-- The bipartite simple graph on `m ⊕ n` associated to a real matrix `C : Matrix m n ℝ`, with
`Sum.inl i` adjacent to `Sum.inr j` iff `C i j ≠ 0`. -/
def bipartiteSignedGraphOfMatrix {m n : Type*} (C : Matrix m n ℝ) : SimpleGraph (m ⊕ n) where
  Adj
    | .inl i, .inr j => C i j ≠ 0
    | .inr j, .inl i => C i j ≠ 0
    | _, _ => False
  symm := ⟨by rintro (i₁ | j₁) (i₂ | j₂) h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Definitional expansion of `bipartiteSignedGraphOfMatrix`. -/
theorem bipartiteSignedGraphOfMatrix_def {m n : Type*} (C : Matrix m n ℝ) :
    bipartiteSignedGraphOfMatrix C =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => C i j ≠ 0
          | .inr j, .inl i => C i j ≠ 0
          | _, _ => False
        symm := ⟨by rintro (i₁ | j₁) (i₂ | j₂) h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩ } := by rfl

@[simp]
theorem bipartiteSignedGraphOfMatrix_adj_inl_inl {m n : Type*} (C : Matrix m n ℝ) (i₁ i₂ : m) :
    ¬(bipartiteSignedGraphOfMatrix C).Adj (Sum.inl i₁) (Sum.inl i₂) := by exact id

@[simp, grind =]
theorem bipartiteSignedGraphOfMatrix_adj_inl_inr {m n : Type*} (C : Matrix m n ℝ) (i : m) (j : n) :
    (bipartiteSignedGraphOfMatrix C).Adj (Sum.inl i) (Sum.inr j) ↔ C i j ≠ 0 := by rfl

@[simp, grind =]
theorem bipartiteSignedGraphOfMatrix_adj_inr_inl {m n : Type*} (C : Matrix m n ℝ) (j : n) (i : m) :
    (bipartiteSignedGraphOfMatrix C).Adj (Sum.inr j) (Sum.inl i) ↔ C i j ≠ 0 := by rfl

@[simp]
theorem bipartiteSignedGraphOfMatrix_adj_inr_inr {m n : Type*} (C : Matrix m n ℝ) (j₁ j₂ : n) :
    ¬(bipartiteSignedGraphOfMatrix C).Adj (Sum.inr j₁) (Sum.inr j₂) := by exact id

/-- `bipartiteSignedGraphOfMatrix C` is bipartite with parts `range Sum.inl` and `range Sum.inr`. -/
theorem isBipartiteWith_bipartiteSignedGraphOfMatrix {m n : Type*} (C : Matrix m n ℝ) :
    (bipartiteSignedGraphOfMatrix C).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨by simp [Set.disjoint_iff_forall_ne], ?_⟩
  rintro (i₁ | j₁) (i₂ | j₂) hadj
  · exact False.elim hadj
  · exact Or.inl ⟨⟨i₁, rfl⟩, ⟨j₂, rfl⟩⟩
  · exact Or.inr ⟨⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩
  · exact False.elim hadj

/-- `bipartiteSignedGraphOfMatrix C` is bipartite. -/
theorem isBipartite_bipartiteSignedGraphOfMatrix {m n : Type*} (C : Matrix m n ℝ) :
    (bipartiteSignedGraphOfMatrix C).IsBipartite := by
  exact (isBipartiteWith_bipartiteSignedGraphOfMatrix C).isBipartite

/-- The canonical edge signature on `bipartiteSignedGraphOfMatrix C` assigning `+1` where
`C i j = 1` and `-1` otherwise. -/
noncomputable def bipartiteSignatureOfMatrix {m n : Type*} (C : Matrix m n ℝ) :
    (bipartiteSignedGraphOfMatrix C).EdgeLabeling ℤˣ := by
  classical
  exact SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ match u, v with
      | .inl i, .inr j => if C i j = 1 then 1 else -1
      | .inr j, .inl i => if C i j = 1 then 1 else -1
      | _, _ => 1)
    (by rintro (i₁ | j₁) (i₂ | j₂) _ <;> rfl)

/-- Definitional expansion of `bipartiteSignatureOfMatrix`. -/
theorem bipartiteSignatureOfMatrix_def {m n : Type*} (C : Matrix m n ℝ) :
    bipartiteSignatureOfMatrix C = by
      classical
      exact SimpleGraph.EdgeLabeling.mk
        (fun u v _ ↦ match u, v with
          | .inl i, .inr j => if C i j = 1 then 1 else -1
          | .inr j, .inl i => if C i j = 1 then 1 else -1
          | _, _ => 1)
        (by rintro (i₁ | j₁) (i₂ | j₂) _ <;> rfl) := by rfl

@[grind =]
theorem bipartiteSignatureOfMatrix_get_inl_inr {m n : Type*} (C : Matrix m n ℝ)
    (i : m) (j : n) (h : (bipartiteSignedGraphOfMatrix C).Adj (Sum.inl i) (Sum.inr j))
    [Decidable (C i j = 1)] :
    (bipartiteSignatureOfMatrix C).get (Sum.inl i) (Sum.inr j) h =
      if C i j = 1 then 1 else -1 := by
  rw [bipartiteSignatureOfMatrix_def]
  dsimp only [SimpleGraph.EdgeLabeling.get_mk]
  split_ifs <;> rfl

@[grind =]
theorem bipartiteSignatureOfMatrix_get_inr_inl {m n : Type*} (C : Matrix m n ℝ)
    (j : n) (i : m) (h : (bipartiteSignedGraphOfMatrix C).Adj (Sum.inr j) (Sum.inl i))
    [Decidable (C i j = 1)] :
    (bipartiteSignatureOfMatrix C).get (Sum.inr j) (Sum.inl i) h =
      if C i j = 1 then 1 else -1 := by
  rw [bipartiteSignatureOfMatrix_def]
  dsimp only [SimpleGraph.EdgeLabeling.get_mk]
  split_ifs <;> rfl

/-- When `C` has entries in `{0, 1, -1}`, the signed adjacency matrix of
`(bipartiteSignedGraphOfMatrix C, bipartiteSignatureOfMatrix C)` over `ℝ` equals
`bipartiteBlockMatrix C`. -/
@[simp, grind =]
theorem signedAdjMatrix_bipartiteSignedGraphOfMatrix {m n : Type*} {C : Matrix m n ℝ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) :
    signedAdjMatrix (bipartiteSignedGraphOfMatrix C) (bipartiteSignatureOfMatrix C) ℝ =
      bipartiteBlockMatrix C := by
  classical
  ext (i₁ | j₁) (i₂ | j₂)
  · rw [bipartiteBlockMatrix_inl_inl]
    exact signedAdjMatrix_apply_of_not_adj _ ℝ id
  · by_cases hij : (bipartiteSignedGraphOfMatrix C).Adj (Sum.inl i₁) (Sum.inr j₂)
    · rw [signedAdjMatrix_apply_of_adj _ ℝ hij, bipartiteBlockMatrix_inl_inr,
        bipartiteSignatureOfMatrix_get_inl_inr]
      rw [bipartiteSignedGraphOfMatrix_adj_inl_inr] at hij
      rcases hC i₁ j₂ with h0 | h1 | hneg
      · exact (hij h0).elim
      · simp [h1]
      · norm_num [hneg]
    · rw [signedAdjMatrix_apply_of_not_adj _ ℝ hij, bipartiteBlockMatrix_inl_inr]
      rw [bipartiteSignedGraphOfMatrix_adj_inl_inr, not_not] at hij
      exact hij.symm
  · by_cases hij : (bipartiteSignedGraphOfMatrix C).Adj (Sum.inr j₁) (Sum.inl i₂)
    · rw [signedAdjMatrix_apply_of_adj _ ℝ hij, bipartiteBlockMatrix_inr_inl,
        bipartiteSignatureOfMatrix_get_inr_inl]
      rw [bipartiteSignedGraphOfMatrix_adj_inr_inl] at hij
      rcases hC i₂ j₁ with h0 | h1 | hneg
      · exact (hij h0).elim
      · simp [h1]
      · norm_num [hneg]
    · rw [signedAdjMatrix_apply_of_not_adj _ ℝ hij, bipartiteBlockMatrix_inr_inl]
      rw [bipartiteSignedGraphOfMatrix_adj_inr_inl, not_not] at hij
      exact hij.symm
  · rw [bipartiteBlockMatrix_inr_inr]
    exact signedAdjMatrix_apply_of_not_adj _ ℝ id

/-- If `C : Matrix n n ℝ` satisfies `IsOrthogonalSignedWith α C`, then
`bipartiteSignedGraphOfMatrix C` is `α`-regular. -/
theorem IsOrthogonalSignedWith.isRegularOfDegree_bipartiteSignedGraphOfMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ}
    (hC : IsOrthogonalSignedWith α C) [(bipartiteSignedGraphOfMatrix C).LocallyFinite] :
    (bipartiteSignedGraphOfMatrix C).IsRegularOfDegree α := by
  classical
  rintro (i | j)
  · rw [← (bipartiteSignedGraphOfMatrix C).card_neighborFinset_eq_degree,
      ← hC.card_filter_ne_zero_row_eq i]
    refine Finset.card_bij (fun x hx ↦ match x, hx with
      | .inr j, _ => j
      | .inl i', hx => False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))
      ?_ ?_ ?_
    · rintro (i' | j') hx
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)
      · simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hx
    · rintro (i₁ | j₁) hx₁ (i₂ | j₂) hx₂ heq
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₁)
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₁)
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₂)
      · exact congrArg Sum.inr heq
    · intro j' hj'
      exact ⟨Sum.inr j', (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hj'), rfl⟩
  · rw [← (bipartiteSignedGraphOfMatrix C).card_neighborFinset_eq_degree,
      ← hC.card_filter_ne_zero_col_eq j]
    refine Finset.card_bij (fun x hx ↦ match x, hx with
      | .inl i, _ => i
      | .inr j', hx => False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))
      ?_ ?_ ?_
    · rintro (i' | j') hx
      · simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)
    · rintro (i₁ | j₁) hx₁ (i₂ | j₂) hx₂ heq
      · exact congrArg Sum.inl heq
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₂)
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₁)
      · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hx₁)
    · intro i' hi'
      exact ⟨Sum.inl i', (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hi'), rfl⟩

/-- When `IsOrthogonalSignedWith α C` holds on a nonempty `n`, `bipartiteSignedGraphOfMatrix C` has
spectrum `{Real.sqrt α, -Real.sqrt α}`. -/
theorem IsOrthogonalSignedWith.signedSpectrum_bipartiteSignedGraphOfMatrix
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {α : ℕ} {C : Matrix n n ℝ}
    (hC : IsOrthogonalSignedWith α C) :
    signedSpectrum (bipartiteSignedGraphOfMatrix C) (bipartiteSignatureOfMatrix C) =
      {Real.sqrt α, -Real.sqrt α} := by
  ext μ
  rw [mem_signedSpectrum_iff_mem_roots_charpoly,
    signedAdjMatrix_bipartiteSignedGraphOfMatrix hC.entry_dichotomy,
    hC.roots_charpoly_bipartiteBlockMatrix, Multiset.mem_add,
    Multiset.mem_replicate, Multiset.mem_replicate]
  simp [Fintype.card_ne_zero]

/-- Top eigenvalue of `(bipartiteSignedGraphOfMatrix C, bipartiteSignatureOfMatrix C)` when
`IsOrthogonalSignedWith α C` and `Nonempty n`. -/
theorem IsOrthogonalSignedWith.signedEigenvalues_bipartiteSignedGraphOfMatrix_zero
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {α : ℕ} {C : Matrix n n ℝ}
    (hC : IsOrthogonalSignedWith α C) :
    signedEigenvalues (bipartiteSignedGraphOfMatrix C) (bipartiteSignatureOfMatrix C)
      ⟨0, Fintype.card_pos⟩ = Real.sqrt α := by
  apply IsOrthogonalSignedWith.signedEigenvalues_zero_eq_sqrt
  rw [signedAdjMatrix_bipartiteSignedGraphOfMatrix hC.entry_dichotomy]
  exact hC.isOrthogonalSignedWith_bipartiteBlockMatrix

private lemma hasTwoDistinctSignedEigenvalues_of_submatrix_bipartiteBlockMatrix
    {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
    {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ}
    (e : n ⊕ n ≃ V) {C : Matrix n n ℝ} (hC : IsOrthogonalSigned C)
    (hsub : (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C) :
    HasTwoDistinctSignedEigenvalues G s := by
  classical
  obtain ⟨α, hCα⟩ := isOrthogonalSigned_iff.mp hC
  have hreindex : (signedAdjMatrix G s ℝ).reindex e.symm e.symm = bipartiteBlockMatrix C := by
    simpa [Matrix.reindex_apply] using hsub
  have hchar : (signedAdjMatrix G s ℝ).charpoly = (bipartiteBlockMatrix C).charpoly := by
    rw [← hreindex, Matrix.charpoly_reindex]
  rw [hasTwoDistinctSignedEigenvalues_iff_card_toFinset_roots, hchar,
    hCα.roots_charpoly_bipartiteBlockMatrix]
  have hr_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hCα.pos)
  have hr_ne : Real.sqrt α ≠ -Real.sqrt α := by linarith
  have hfin :
      (Multiset.replicate (Fintype.card n) (Real.sqrt α) +
          Multiset.replicate (Fintype.card n) (-Real.sqrt α)).toFinset =
        {Real.sqrt α, -Real.sqrt α} := by
    ext x
    simp [Fintype.card_ne_zero]
  rw [hfin, Finset.card_pair hr_ne]

private lemma isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix
    {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    {G : SimpleGraph V} [G.LocallyFinite] {s : G.EdgeLabeling ℤˣ} {d : ℕ}
    (hd : 1 ≤ d) (hReg : G.IsRegularOfDegree d) (h2 : HasTwoDistinctSignedEigenvalues G s)
    (e : n ⊕ n ≃ V) {C : Matrix n n ℝ}
    (hsub : (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C) :
    IsOrthogonalSignedWith d C := by
  obtain ⟨lam, mu, _, hsp⟩ := Set.ncard_eq_two.mp (hasTwoDistinctSignedEigenvalues_iff.mp h2)
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by have := h2.two_le_card_verts; omega)
  obtain ⟨v₀⟩ := hneV
  have hd_eq : -(lam * mu) = (d : ℝ) := by
    have hv₀ := HasTwoDistinctSignedEigenvalues.degree_cast_eq_neg_mul hsp v₀
    rw [hReg v₀] at hv₀
    exact hv₀.symm
  have hquadA := sq_sub_add_smul_add_mul_smul_eq_zero (isSymm_signedAdjMatrix G s ℝ)
    ((signedSpectrum_def G s ▸ hsp).subset)
  let Φ := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have hΦA : Φ (signedAdjMatrix G s ℝ) = bipartiteBlockMatrix C := by
    simpa [Φ, Matrix.reindex_apply] using hsub
  have hquadB :
      (bipartiteBlockMatrix C) ^ 2 - (lam + mu) • bipartiteBlockMatrix C +
        (lam * mu) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
    have hmap := congrArg Φ hquadA
    rw [map_add, map_sub, map_pow, map_smul, map_smul, map_one, map_zero, hΦA] at hmap
    exact hmap
  rw [bipartiteBlockMatrix_sq] at hquadB
  have hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1 := by
    intro i j
    have hij := congr_fun (congr_fun hsub (Sum.inl i)) (Sum.inr j)
    rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inl_inr] at hij
    rw [← hij]
    exact signedAdjMatrix_entry_dichotomy G s ℝ (e (Sum.inl i)) (e (Sum.inr j))
  refine isOrthogonalSignedWith_iff.mpr ⟨hd, hentry, ?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hquadB (Sum.inl i)) (Sum.inl j)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.fromBlocks_apply₁₁, bipartiteBlockMatrix_inl_inl,
      Sum.inl.injEq, smul_eq_mul, mul_zero, sub_zero] at hij
    rw [← hd_eq]
    by_cases h : i = j <;>
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
        h, ↓reduceIte] at hij ⊢ <;>
      linarith
  · ext i j
    have hij := congr_fun (congr_fun hquadB (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.fromBlocks_apply₂₂, bipartiteBlockMatrix_inr_inr,
      Sum.inr.injEq, smul_eq_mul, mul_zero, sub_zero] at hij
    rw [← hd_eq]
    by_cases h : i = j <;>
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
        h, ↓reduceIte] at hij ⊢ <;>
      linarith

private lemma finTwo_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma exists_equipartition_of_isBipartite_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {n d : ℕ} (hd : 1 ≤ d) (hcard : Fintype.card V = 2 * n)
    (hBip : G.IsBipartite) (hReg : G.IsRegularOfDegree d) :
    ∃ X : Finset V, G.IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V) ∧
      X.card = n ∧ (Xᶜ : Finset V).card = n := by
  obtain ⟨c⟩ := hBip
  let X : Finset V := Finset.univ.filter fun v ↦ c v = 0
  have hBipWith : G.IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V) := by
    refine ⟨by simp [Finset.coe_compl, disjoint_compl_right], fun u v hadj ↦ ?_⟩
    have hne : c u ≠ c v := c.valid hadj
    by_cases hu : u ∈ X
    · have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
      have hv : v ∉ X := fun hvX ↦ hne (hcu.trans (Finset.mem_filter.mp hvX).2.symm)
      exact Or.inl ⟨hu, Finset.mem_compl.mpr hv⟩
    · have hcu0 : c u ≠ 0 := fun h0 ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩)
      have hv : v ∈ X := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        by_contra hcv0
        exact hne ((finTwo_eq_one_of_ne_zero hcu0).trans (finTwo_eq_one_of_ne_zero hcv0).symm)
      exact Or.inr ⟨Finset.mem_compl.mpr hu, hv⟩
  have hsum_deg := SimpleGraph.isBipartiteWith_sum_degrees_eq hBipWith
  simp only [hReg.degree_eq, Finset.sum_const, smul_eq_mul] at hsum_deg
  have hXY : X.card = (Xᶜ : Finset V).card := Nat.eq_of_mul_eq_mul_right hd hsum_deg
  have htot : X.card + (Xᶜ : Finset V).card = 2 * n :=
    (Finset.card_add_card_compl X).trans hcard
  exact ⟨X, hBipWith, by omega, by omega⟩

private lemma submatrix_eq_bipartiteBlockMatrix_of_isBipartiteWith
    {V n : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ)
    {X : Finset V} (hBipWith : G.IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V))
    (eX : n ≃ {v : V // v ∈ X})
    (eY : n ≃ {v : V // v ∉ X}) :
    let eX' : n ≃ {v : V // v ∈ (X : Set V)} :=
      eX.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)
    let eY' : n ≃ {v : V // v ∈ ((X : Set V)ᶜ)} :=
      eY.trans (Equiv.subtypeEquivRight fun _ ↦ (Set.mem_compl_iff _ _).trans
        (not_congr Finset.mem_coe).symm)
    let e : n ⊕ n ≃ V := (Equiv.sumCongr eX' eY').trans (Equiv.Set.sumCompl (X : Set V))
    (signedAdjMatrix G s ℝ).submatrix e e =
      bipartiteBlockMatrix (Matrix.of fun i j ↦ signedAdjMatrix G s ℝ (eX i).1 (eY j).1) := by
  intro eX' eY' e
  ext (i₁ | j₁) (i₂ | j₂)
  · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inl_inl]
    apply signedAdjMatrix_apply_of_not_adj s ℝ
    intro hadj
    have hmem := hBipWith.mem_of_adj hadj
    have hx₁ : e (Sum.inl i₁) ∈ X := (eX i₁).2
    have hx₂ : e (Sum.inl i₂) ∈ X := (eX i₂).2
    simp only [Finset.coe_compl, Finset.mem_coe, Set.mem_compl_iff] at hmem
    exact hmem.elim (fun h ↦ h.2 hx₂) (fun h ↦ h.1 hx₁)
  · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inl_inr, Matrix.of_apply]
    rfl
  · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inr_inl, Matrix.of_apply]
    exact (isSymm_signedAdjMatrix G s ℝ).apply (e (Sum.inl i₂)) (e (Sum.inr j₁))
  · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inr_inr]
    apply signedAdjMatrix_apply_of_not_adj s ℝ
    intro hadj
    have hmem := hBipWith.mem_of_adj hadj
    have hy₁ : e (Sum.inr j₁) ∉ X := (eY j₁).2
    have hy₂ : e (Sum.inr j₂) ∉ X := (eY j₂).2
    simp only [Finset.coe_compl, Finset.mem_coe, Set.mem_compl_iff] at hmem
    exact hmem.elim (fun h ↦ hy₁ h.1) (fun h ↦ hy₂ h.2)

/-- Characterization of bipartite signed graphs with two distinct eigenvalues: on a bipartite graph
`G` with `2n` vertices (`1 ≤ n`), `(G, s)` has exactly two distinct eigenvalues if and only if
`signedAdjMatrix G s ℝ` is permutation-similar via `e : Fin n ⊕ Fin n ≃ V` to
`bipartiteBlockMatrix C` for an `n × n` orthogonal signed matrix `C`. -/
theorem bipartite_hasTwoDistinctSignedEigenvalues_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = 2 * n) (hBip : G.IsBipartite) :
    HasTwoDistinctSignedEigenvalues G s ↔
      ∃ (e : Fin n ⊕ Fin n ≃ V) (C : Matrix (Fin n) (Fin n) ℝ),
        IsOrthogonalSigned C ∧
          (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h2
    classical
    obtain ⟨d, hd, hReg⟩ := h2.exists_isRegularOfDegree
    obtain ⟨X, hBipWith, hX, hXc⟩ :=
      exists_equipartition_of_isBipartite_isRegularOfDegree hd hcard hBip hReg
    have hcardX : Fintype.card {v : V // v ∈ X} = Fintype.card (Fin n) := by
      rw [Fintype.card_coe, hX, Fintype.card_fin]
    have hcardY : Fintype.card {v : V // v ∉ X} = Fintype.card (Fin n) := by
      have heq : {v : V // v ∉ X} ≃ {v : V // v ∈ Xᶜ} :=
        Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm
      rw [Fintype.card_congr heq, Fintype.card_coe, hXc, Fintype.card_fin]
    let eX : Fin n ≃ {v : V // v ∈ X} := (Fintype.equivOfCardEq hcardX).symm
    let eY : Fin n ≃ {v : V // v ∉ X} := (Fintype.equivOfCardEq hcardY).symm
    let eX' : Fin n ≃ {v : V // v ∈ (X : Set V)} :=
      eX.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)
    let eY' : Fin n ≃ {v : V // v ∈ ((X : Set V)ᶜ)} :=
      eY.trans (Equiv.subtypeEquivRight fun _ ↦ (Set.mem_compl_iff _ _).trans
        (not_congr Finset.mem_coe).symm)
    let e : Fin n ⊕ Fin n ≃ V := (Equiv.sumCongr eX' eY').trans (Equiv.Set.sumCompl (X : Set V))
    let C : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ signedAdjMatrix G s ℝ (eX i).1 (eY j).1
    have hsub : (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C :=
      submatrix_eq_bipartiteBlockMatrix_of_isBipartiteWith s hBipWith eX eY
    have hOrth : IsOrthogonalSignedWith d C :=
      isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix hd hReg h2 e hsub
    exact ⟨e, C, hOrth.isOrthogonalSigned, hsub⟩
  · rintro ⟨e, C, hC, hsub⟩
    exact hasTwoDistinctSignedEigenvalues_of_submatrix_bipartiteBlockMatrix e hC hsub

/-- For an `n × n` matrix `C` on a nonempty index type `n` with entries in `{0, 1, -1}`, the
constructed bipartite signed graph `(bipartiteSignedGraphOfMatrix C, bipartiteSignatureOfMatrix C)`
has two distinct eigenvalues if and only if `IsOrthogonalSigned C` holds. -/
theorem bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) :
    HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix C)
      (bipartiteSignatureOfMatrix C) ↔ IsOrthogonalSigned C := by
  classical
  have hmat := signedAdjMatrix_bipartiteSignedGraphOfMatrix hC
  have hsub : (signedAdjMatrix (bipartiteSignedGraphOfMatrix C)
      (bipartiteSignatureOfMatrix C) ℝ).submatrix (Equiv.refl _) (Equiv.refl _) =
      bipartiteBlockMatrix C := by
    simpa using hmat
  refine ⟨fun h2 ↦ ?_, fun horth ↦
    hasTwoDistinctSignedEigenvalues_of_submatrix_bipartiteBlockMatrix (Equiv.refl _) horth hsub⟩
  obtain ⟨d, hd, hReg⟩ := h2.exists_isRegularOfDegree
  exact (isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix hd hReg h2
    (Equiv.refl _) hsub).isOrthogonalSigned

/-- On a complete bipartite graph `completeBipartiteGraph α β` with `2n` vertices (`1 ≤ n`), if
`HasTwoDistinctSignedEigenvalues (completeBipartiteGraph α β) s` holds, then `|α| = |β| = n` and
the biadjacency matrix under any part identifications is an `n × n` real Hadamard matrix. -/
theorem completeBipartiteGraph_hasTwoDistinctSignedEigenvalues
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {s : (completeBipartiteGraph α β).EdgeLabeling ℤˣ} {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card (α ⊕ β) = 2 * n)
    (h2 : HasTwoDistinctSignedEigenvalues (completeBipartiteGraph α β) s) :
    Fintype.card α = n ∧ Fintype.card β = n ∧
      ∃ (e : Fin n ⊕ Fin n ≃ α ⊕ β) (C : Matrix (Fin n) (Fin n) ℝ),
        C.IsHadamard ∧
          (signedAdjMatrix (completeBipartiteGraph α β) s ℝ).submatrix e e =
            bipartiteBlockMatrix C := by
  classical
  obtain ⟨d, _, hReg⟩ := h2.exists_isRegularOfDegree
  have hneα : Nonempty α := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hbot : completeBipartiteGraph α β = ⊥ := by
      ext (a | b₁) (a' | b₂) <;> first | exact isEmptyElim a | exact isEmptyElim a' | simp
    have hA0 : signedAdjMatrix (completeBipartiteGraph α β) s ℝ = 0 := by
      ext u v
      apply signedAdjMatrix_apply_of_not_adj
      rw [hbot]; simp
    exact ((hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq _ s).mp h2).1 hA0
  have hneβ : Nonempty β := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hbot : completeBipartiteGraph α β = ⊥ := by
      ext (a₁ | b) (a₂ | b') <;> first | exact isEmptyElim b | exact isEmptyElim b' | simp
    have hA0 : signedAdjMatrix (completeBipartiteGraph α β) s ℝ = 0 := by
      ext u v
      apply signedAdjMatrix_apply_of_not_adj
      rw [hbot]; simp
    exact ((hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq _ s).mp h2).1 hA0
  obtain ⟨a₀⟩ := hneα
  obtain ⟨b₀⟩ := hneβ
  have hdeg_inl : (completeBipartiteGraph α β).degree (Sum.inl a₀) = Fintype.card β := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph α β).neighborFinset (Sum.inl a₀) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp
    rw [hnb, Finset.card_map, Finset.card_univ]
  have hdeg_inr : (completeBipartiteGraph α β).degree (Sum.inr b₀) = Fintype.card α := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph α β).neighborFinset (Sum.inr b₀) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (a | b) <;> simp
    rw [hnb, Finset.card_map, Finset.card_univ]
  have hβd : Fintype.card β = d := hdeg_inl.symm.trans (hReg (Sum.inl a₀))
  have hαd : Fintype.card α = d := hdeg_inr.symm.trans (hReg (Sum.inr b₀))
  rw [Fintype.card_sum] at hcard
  have hαn : Fintype.card α = n := by omega
  have hβn : Fintype.card β = n := by omega
  have hdn : d = n := by omega
  subst hdn
  let eα : Fin d ≃ α := (Fintype.equivFinOfCardEq hαn).symm
  let eβ : Fin d ≃ β := (Fintype.equivFinOfCardEq hβn).symm
  let e : Fin d ⊕ Fin d ≃ α ⊕ β := Equiv.sumCongr eα eβ
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
    signedAdjMatrix (completeBipartiteGraph α β) s ℝ (Sum.inl (eα i)) (Sum.inr (eβ j))
  have hsub : (signedAdjMatrix (completeBipartiteGraph α β) s ℝ).submatrix e e =
      bipartiteBlockMatrix C := by
    ext (i₁ | j₁) (i₂ | j₂)
    · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inl_inl]
      exact signedAdjMatrix_apply_of_not_adj s ℝ (by simp [e])
    · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inl_inr]
      rfl
    · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inr_inl]
      exact (isSymm_signedAdjMatrix _ s ℝ).apply _ _
    · rw [Matrix.submatrix_apply, bipartiteBlockMatrix_inr_inr]
      exact signedAdjMatrix_apply_of_not_adj s ℝ (by simp [e])
  have hOrth : IsOrthogonalSignedWith d C :=
    isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix hn hReg h2 e hsub
  have : Nonempty (Fin d) := ⟨⟨0, hn⟩⟩
  have hpm : ∀ i j : Fin d, C i j = 1 ∨ C i j = -1 := fun i j ↦
    signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s ℝ (by simp)
  have hHad : C.IsHadamard :=
    isHadamard_real_iff_entry_and_isOrthogonalSignedWith.mpr ⟨hpm, by simpa using hOrth⟩
  exact ⟨hαn, hβn, e, C, hHad, hsub⟩

/-- On `completeBipartiteGraph (Fin n) (Fin n)` (`1 ≤ n`), `(G, s)` has two distinct eigenvalues if
and only if its upper-right `n × n` biadjacency block `toBlocks₁₂` is a real Hadamard matrix. -/
theorem completeBipartiteGraph_fin_hasTwoDistinctSignedEigenvalues_iff
    {n : ℕ} (hn : 1 ≤ n) (s : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling ℤˣ) :
    HasTwoDistinctSignedEigenvalues (completeBipartiteGraph (Fin n) (Fin n)) s ↔
      ((signedAdjMatrix (completeBipartiteGraph (Fin n) (Fin n)) s ℝ).toBlocks₁₂).IsHadamard := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let C : Matrix (Fin n) (Fin n) ℝ := (signedAdjMatrix G s ℝ).toBlocks₁₂
  have hblock : signedAdjMatrix G s ℝ = bipartiteBlockMatrix C := by
    ext (i₁ | j₁) (i₂ | j₂)
    · rw [bipartiteBlockMatrix_inl_inl]
      exact signedAdjMatrix_apply_of_not_adj s ℝ (by simp)
    · rw [bipartiteBlockMatrix_inl_inr]
      rfl
    · rw [bipartiteBlockMatrix_inr_inl]
      exact (isSymm_signedAdjMatrix G s ℝ).apply (Sum.inl i₂) (Sum.inr j₁)
    · rw [bipartiteBlockMatrix_inr_inr]
      exact signedAdjMatrix_apply_of_not_adj s ℝ (by simp)
  have hsub : (signedAdjMatrix G s ℝ).submatrix (Equiv.refl _) (Equiv.refl _) =
      bipartiteBlockMatrix C := by
    simpa using hblock
  have hpm : ∀ i j : Fin n, C i j = 1 ∨ C i j = -1 := fun i j ↦
    signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s ℝ (by simp)
  constructor
  · intro h2
    obtain ⟨d, _, hReg⟩ := h2.exists_isRegularOfDegree
    have hdeg0 : G.degree (Sum.inl ⟨0, hn⟩) = n := by
      rw [← G.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset (Sum.inl ⟨0, hn⟩) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (a | b) <;> simp [G]
      rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdn : d = n := (hReg (Sum.inl ⟨0, hn⟩)).symm.trans hdeg0
    subst hdn
    have hOrth := isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix hn hReg h2
      (Equiv.refl _) hsub
    exact isHadamard_real_iff_entry_and_isOrthogonalSignedWith.mpr ⟨hpm, by simpa using hOrth⟩
  · intro hHad
    exact hasTwoDistinctSignedEigenvalues_of_submatrix_bipartiteBlockMatrix (Equiv.refl _)
      (isOrthogonalSignedWith_of_isHadamard_real hHad).isOrthogonalSigned hsub

/-- Every real Hadamard matrix `C : Matrix n n ℝ` induces `completeBipartiteGraph n n` via
`bipartiteSignedGraphOfMatrix C`. -/
theorem bipartiteSignedGraphOfMatrix_eq_completeBipartiteGraph_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} (hC : C.IsHadamard) :
    bipartiteSignedGraphOfMatrix C = completeBipartiteGraph n n := by
  ext (i₁ | j₁) (i₂ | j₂)
  · simp
  · simp only [bipartiteSignedGraphOfMatrix_adj_inl_inr, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, iff_true]
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hC.apply_mem i₁ j₂) with h1 | h1 <;> simp [h1]
  · simp only [bipartiteSignedGraphOfMatrix_adj_inr_inl, completeBipartiteGraph_adj,
      Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, and_self,
      or_true, iff_true]
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hC.apply_mem i₂ j₁) with h1 | h1 <;> simp [h1]
  · simp

/-- Any real Hadamard matrix `C` on a nonempty finite index type `n` gives two distinct signed
eigenvalues on `(bipartiteSignedGraphOfMatrix C, bipartiteSignatureOfMatrix C)`. -/
theorem hasTwoDistinctSignedEigenvalues_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ} (hC : C.IsHadamard) :
    HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix C)
      (bipartiteSignatureOfMatrix C) := by
  have hOrth := isOrthogonalSignedWith_of_isHadamard_real hC
  exact (bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff
    hOrth.entry_dichotomy).mpr hOrth.isOrthogonalSigned

/-- Isomorphism-invariant complete-bipartite two-eigenvalue characterization: if `G` on `2n`
vertices (`1 ≤ n`) is isomorphic to `completeBipartiteGraph α β`, then `(G, s)` has two distinct
eigenvalues if and only if `|α| = n`, `|β| = n`, and `signedAdjMatrix G s ℝ` is permutation-similar
to `bipartiteBlockMatrix C` for a real Hadamard matrix `C : Matrix (Fin n) (Fin n) ℝ`. -/
theorem completeBipartiteGraph_hasTwoDistinctSignedEigenvalues_iff
    {V α β : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Fintype β]
    (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V = 2 * n) (hIso : Nonempty (G ≃g completeBipartiteGraph α β)) :
    HasTwoDistinctSignedEigenvalues G s ↔
      Fintype.card α = n ∧ Fintype.card β = n ∧
        ∃ (e : Fin n ⊕ Fin n ≃ V) (C : Matrix (Fin n) (Fin n) ℝ),
          C.IsHadamard ∧ (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C := by
  classical
  obtain ⟨φ⟩ := hIso
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h2
    have hcard' : Fintype.card (α ⊕ β) = 2 * n := (Fintype.card_congr φ.symm.toEquiv).trans hcard
    have h2' : HasTwoDistinctSignedEigenvalues (completeBipartiteGraph α β)
        (s.pullback φ.symm.toHom) :=
      (hasTwoDistinctSignedEigenvalues_iso_iff φ s).mpr h2
    obtain ⟨hα, hβ, e', C, hHad, hsub'⟩ :=
      completeBipartiteGraph_hasTwoDistinctSignedEigenvalues hn hcard' h2'
    refine ⟨hα, hβ, e'.trans φ.symm.toEquiv, C, hHad, ?_⟩
    rw [← hsub']
    ext u v
    exact congr_fun (congr_fun (submatrix_signedAdjMatrix_embedding φ.symm.toEmbedding s ℝ)
      (e' u)) (e' v)
  · rintro ⟨_, _, e, C, hHad, hsub⟩
    exact hasTwoDistinctSignedEigenvalues_of_submatrix_bipartiteBlockMatrix e
      (isOrthogonalSignedWith_of_isHadamard_real hHad).isOrthogonalSigned hsub

/-- If `G` is a bipartite `(n - 1)`-regular graph on `2n` vertices and `(G, s)` has two distinct
eigenvalues, then `2 ≤ n` and there exist `e : Fin n ⊕ Fin n ≃ V` and a conference matrix
`C : Matrix (Fin n) (Fin n) ℝ` such that
`(signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C`. -/
theorem bipartite_pred_regular_hasTwoDistinctSignedEigenvalues
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {s : G.EdgeLabeling ℤˣ} {n : ℕ} (hcard : Fintype.card V = 2 * n)
    (hBip : G.IsBipartite) (hReg : G.IsRegularOfDegree (n - 1))
    (h2 : HasTwoDistinctSignedEigenvalues G s) :
    2 ≤ n ∧ ∃ (e : Fin n ⊕ Fin n ≃ V) (C : Matrix (Fin n) (Fin n) ℝ),
      IsConferenceMatrix C ∧
        (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C := by
  obtain ⟨d, hd, hdReg⟩ := h2.exists_isRegularOfDegree
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by have := h2.two_le_card_verts; omega)
  obtain ⟨v₀⟩ := hneV
  have hdn : d = n - 1 := (hdReg v₀).symm.trans (hReg v₀)
  have hn2 : 2 ≤ n := by omega
  have hd_pos : 1 ≤ n - 1 := by omega
  obtain ⟨X, hBipWith, hX, hXc⟩ :=
    exists_equipartition_of_isBipartite_isRegularOfDegree hd_pos hcard hBip hReg
  have hReg' : ∀ v : V, (G.neighborFinset v).card = n - 1 := fun v ↦
    (G.card_neighborFinset_eq_degree v).trans (hReg v)
  let Y : Finset V := Xᶜ
  have hY_nonadj : ∀ x : {v : V // v ∈ X}, ∃! y : {v : V // v ∉ X}, ¬G.Adj x.1 y.1 := by
    intro x
    have hsub : G.neighborFinset x.1 ⊆ Y :=
      SimpleGraph.isBipartiteWith_neighborFinset_subset hBipWith x.2
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [hReg' x.1, hXc] at hsdiff
    have h1 : (Y \ G.neighborFinset x.1).card = 1 := by omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp h1
    have hy₀_mem : y₀ ∈ Y \ G.neighborFinset x.1 := by
      rw [hy₀]; exact Finset.mem_singleton_self y₀
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy₀_mem
    refine ⟨⟨y₀, Finset.mem_compl.mp hy₀_mem.1⟩, hy₀_mem.2, ?_⟩
    rintro ⟨y, hy⟩ hny
    ext1
    have hmem : y ∈ Y \ G.neighborFinset x.1 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hy, by rwa [SimpleGraph.mem_neighborFinset]⟩
    rw [hy₀, Finset.mem_singleton] at hmem
    exact hmem
  have hX_nonadj : ∀ y : {v : V // v ∉ X}, ∃! x : {v : V // v ∈ X}, ¬G.Adj x.1 y.1 := by
    intro y
    have hyY : y.1 ∈ Y := Finset.mem_compl.mpr y.2
    have hsub : G.neighborFinset y.1 ⊆ X :=
      SimpleGraph.isBipartiteWith_neighborFinset_subset' hBipWith hyY
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [hReg' y.1, hX] at hsdiff
    have h1 : (X \ G.neighborFinset y.1).card = 1 := by omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    have hx₀_mem : x₀ ∈ X \ G.neighborFinset y.1 := by
      rw [hx₀]; exact Finset.mem_singleton_self x₀
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, G.adj_comm] at hx₀_mem
    refine ⟨⟨x₀, hx₀_mem.1⟩, hx₀_mem.2, ?_⟩
    rintro ⟨x, hx⟩ hnx
    ext1
    have hmem : x ∈ X \ G.neighborFinset y.1 :=
      Finset.mem_sdiff.mpr ⟨hx, by rwa [SimpleGraph.mem_neighborFinset, G.adj_comm]⟩
    rw [hx₀, Finset.mem_singleton] at hmem
    exact hmem
  classical
  let f : {v : V // v ∈ X} ≃ {v : V // v ∉ X} :=
    { toFun := fun x ↦ (hY_nonadj x).exists.choose
      invFun := fun y ↦ (hX_nonadj y).exists.choose
      left_inv := fun x ↦ by
        have h1 : ¬G.Adj x.1 ((hY_nonadj x).exists.choose).1 :=
          (hY_nonadj x).exists.choose_spec
        have h2' : ¬G.Adj ((hX_nonadj ((hY_nonadj x).exists.choose)).exists.choose).1
            ((hY_nonadj x).exists.choose).1 :=
          (hX_nonadj ((hY_nonadj x).exists.choose)).exists.choose_spec
        exact (hX_nonadj ((hY_nonadj x).exists.choose)).unique h2' h1
      right_inv := fun y ↦ by
        have h1 : ¬G.Adj ((hX_nonadj y).exists.choose).1 y.1 :=
          (hX_nonadj y).exists.choose_spec
        have h2' : ¬G.Adj ((hX_nonadj y).exists.choose).1
            ((hY_nonadj ((hX_nonadj y).exists.choose)).exists.choose).1 :=
          (hY_nonadj ((hX_nonadj y).exists.choose)).exists.choose_spec
        exact (hY_nonadj ((hX_nonadj y).exists.choose)).unique h2' h1 }
  have hf_iff : ∀ (x : {v : V // v ∈ X}) (y : {v : V // v ∉ X}),
      G.Adj x.1 y.1 ↔ y ≠ f x := by
    intro x y
    have hfx : ¬G.Adj x.1 (f x).1 := (hY_nonadj x).exists.choose_spec
    constructor
    · intro hadj heq
      rw [heq] at hadj
      exact hfx hadj
    · intro hne
      by_contra hnadj
      exact hne ((hY_nonadj x).unique hnadj hfx)
  have hcardX : Fintype.card {v : V // v ∈ X} = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, hX, Fintype.card_fin]
  let eX : Fin n ≃ {v : V // v ∈ X} := (Fintype.equivOfCardEq hcardX).symm
  let eY : Fin n ≃ {v : V // v ∉ X} := eX.trans f
  let eX' : Fin n ≃ {v : V // v ∈ (X : Set V)} :=
    eX.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)
  let eY' : Fin n ≃ {v : V // v ∈ ((X : Set V)ᶜ)} :=
    eY.trans (Equiv.subtypeEquivRight fun _ ↦ (Set.mem_compl_iff _ _).trans
      (not_congr Finset.mem_coe).symm)
  let e : Fin n ⊕ Fin n ≃ V := (Equiv.sumCongr eX' eY').trans (Equiv.Set.sumCompl (X : Set V))
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ signedAdjMatrix G s ℝ (eX i).1 (eY j).1
  have hsub : (signedAdjMatrix G s ℝ).submatrix e e = bipartiteBlockMatrix C :=
    submatrix_eq_bipartiteBlockMatrix_of_isBipartiteWith s hBipWith eX eY
  have hOrth : IsOrthogonalSignedWith (n - 1) C :=
    isOrthogonalSignedWith_of_submatrix_bipartiteBlockMatrix hd_pos hReg h2 e hsub
  have hConf : IsConferenceMatrix C := by
    refine isConferenceMatrix_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · have hnadj : ¬G.Adj (eX i).1 (eY i).1 := by
        rw [hf_iff (eX i) (eY i)]
        simp [eY]
      exact signedAdjMatrix_apply_of_not_adj s ℝ hnadj
    · have hadj : G.Adj (eX i).1 (eY j).1 := by
        rw [hf_iff (eX i) (eY j)]
        intro heq
        exact hij (eX.injective (f.injective heq)).symm
      exact signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s ℝ hadj
    · simpa [Fintype.card_fin] using hOrth.transpose_mul
  exact ⟨hn2, e, C, hConf, hsub⟩

/-- Converse of the conference-matrix characterization: for `2 ≤ Fintype.card n`, any real
conference matrix `C : Matrix n n ℝ` defines an `(|n| - 1)`-regular bipartite signed graph on
`n ⊕ n` with exactly two distinct eigenvalues. -/
theorem IsConferenceMatrix.hasTwoDistinctSignedEigenvalues
    {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : IsConferenceMatrix C) (hn : 2 ≤ Fintype.card n)
    [(bipartiteSignedGraphOfMatrix C).LocallyFinite] :
    (bipartiteSignedGraphOfMatrix C).IsRegularOfDegree (Fintype.card n - 1) ∧
      HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix C)
        (bipartiteSignatureOfMatrix C) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hOrth := hC.isOrthogonalSignedWith hn
  exact ⟨hOrth.isRegularOfDegree_bipartiteSignedGraphOfMatrix,
    (bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff hC.entry_dichotomy).mpr
      hOrth.isOrthogonalSigned⟩

end BipartiteTwoEigenvalues

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- The `2 × 2` real Sylvester–Hadamard matrix
$H_2 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, -1]]

/-- Definitional expansion of `hadamardTwo`. -/
theorem hadamardTwo_def : hadamardTwo = Matrix.of ![![(1 : ℝ), 1], ![1, -1]] := by rfl

@[simp, grind =]
theorem hadamardTwo_apply (i j : Fin 2) :
    hadamardTwo i j = ![![(1 : ℝ), 1], ![1, -1]] i j := by rfl

/-- `hadamardTwo` is symmetric (`hadamardTwoᵀ = hadamardTwo`). -/
@[simp, grind =]
theorem transpose_hadamardTwo : hadamardTwoᵀ = hadamardTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `hadamardTwo` satisfies `Matrix.IsSymm`. -/
theorem isSymm_hadamardTwo : hadamardTwo.IsSymm := by exact transpose_hadamardTwo

/-- `hadamardTwo` is a real Hadamard matrix. -/
theorem isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff_eq_one_or_eq_neg_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_eq_transpose_of_trivial] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_eq_transpose_of_trivial] <;>
      norm_num

/-- `hadamardTwo` satisfies `IsOrthogonalSignedWith 2`. -/
theorem isOrthogonalSignedWith_hadamardTwo : IsOrthogonalSignedWith 2 hadamardTwo := by
  simpa using isOrthogonalSignedWith_of_isHadamard_real isHadamard_hadamardTwo

/-- The bipartite signed graph of `hadamardTwo` on `K_{2,2}` has two distinct eigenvalues `±√2`. -/
theorem hasTwoDistinctSignedEigenvalues_hadamardTwo :
    HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix hadamardTwo)
      (bipartiteSignatureOfMatrix hadamardTwo) ∧
    signedSpectrum (bipartiteSignedGraphOfMatrix hadamardTwo)
      (bipartiteSignatureOfMatrix hadamardTwo) = {Real.sqrt 2, -Real.sqrt 2} := by
  exact ⟨hasTwoDistinctSignedEigenvalues_of_isHadamard isHadamard_hadamardTwo, by
    simpa using isOrthogonalSignedWith_hadamardTwo.signedSpectrum_bipartiteSignedGraphOfMatrix⟩

/-- Concrete `2 × 2` antisymmetric real conference matrix
$Co_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def conferenceTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional expansion of `conferenceTwo`. -/
theorem conferenceTwo_def : conferenceTwo = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by rfl

@[simp, grind =]
theorem conferenceTwo_apply (i j : Fin 2) :
    conferenceTwo i j = ![![(0 : ℝ), 1], ![-1, 0]] i j := by rfl

/-- `conferenceTwo` is antisymmetric (`conferenceTwoᵀ = -conferenceTwo`). -/
@[simp, grind =]
theorem transpose_conferenceTwo : conferenceTwoᵀ = -conferenceTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `conferenceTwo` is a genuine `2 × 2` real conference matrix. -/
theorem isConferenceMatrix_conferenceTwo : IsConferenceMatrix conferenceTwo := by
  refine isConferenceMatrix_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `conferenceTwo` satisfies `IsOrthogonalSignedWith 1`. -/
theorem isOrthogonalSignedWith_conferenceTwo : IsOrthogonalSignedWith 1 conferenceTwo := by
  simpa using isConferenceMatrix_conferenceTwo.isOrthogonalSignedWith (by decide)

/-- The `4`-vertex `1`-regular bipartite signed graph built from `conferenceTwo` has two distinct
eigenvalues `1` and `-1`. -/
theorem hasTwoDistinctSignedEigenvalues_conferenceTwo :
    HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix conferenceTwo)
      (bipartiteSignatureOfMatrix conferenceTwo) ∧
    signedSpectrum (bipartiteSignedGraphOfMatrix conferenceTwo)
      (bipartiteSignatureOfMatrix conferenceTwo) = {1, -1} := by
  exact ⟨(bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff
      isConferenceMatrix_conferenceTwo.entry_dichotomy).mpr
        isOrthogonalSignedWith_conferenceTwo.isOrthogonalSigned,
    by simpa using isOrthogonalSignedWith_conferenceTwo.signedSpectrum_bipartiteSignedGraphOfMatrix⟩

/-- Concrete `4 × 4` antisymmetric real conference matrix `Co_4`. -/
def conferenceFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 1, 1], ![-1, 0, -1, 1], ![-1, 1, 0, -1], ![-1, -1, 1, 0]]

/-- Definitional expansion of `conferenceFour`. -/
theorem conferenceFour_def :
    conferenceFour =
      Matrix.of ![![(0 : ℝ), 1, 1, 1], ![-1, 0, -1, 1], ![-1, 1, 0, -1], ![-1, -1, 1, 0]] := by
  rfl

@[simp, grind =]
theorem conferenceFour_apply (i j : Fin 4) :
    conferenceFour i j =
      ![![(0 : ℝ), 1, 1, 1], ![-1, 0, -1, 1], ![-1, 1, 0, -1], ![-1, -1, 1, 0]] i j := by rfl

/-- `conferenceFour` is antisymmetric (`conferenceFourᵀ = -conferenceFour`). -/
@[simp, grind =]
theorem transpose_conferenceFour : conferenceFourᵀ = -conferenceFour := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `conferenceFour` is a genuine `4 × 4` conference matrix. -/
theorem isConferenceMatrix_conferenceFour : IsConferenceMatrix conferenceFour := by
  refine isConferenceMatrix_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `conferenceFour` satisfies `IsOrthogonalSignedWith 3`. -/
theorem isOrthogonalSignedWith_conferenceFour : IsOrthogonalSignedWith 3 conferenceFour := by
  simpa using isConferenceMatrix_conferenceFour.isOrthogonalSignedWith (by decide)

/-- The `8`-vertex bipartite signed graph built from `conferenceFour` has two distinct eigenvalues
`√3` and `-√3`. -/
theorem hasTwoDistinctSignedEigenvalues_conferenceFour :
    HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix conferenceFour)
      (bipartiteSignatureOfMatrix conferenceFour) ∧
    signedSpectrum (bipartiteSignedGraphOfMatrix conferenceFour)
      (bipartiteSignatureOfMatrix conferenceFour) = {Real.sqrt 3, -Real.sqrt 3} := by
  exact ⟨(bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff
      isConferenceMatrix_conferenceFour.entry_dichotomy).mpr
        isOrthogonalSignedWith_conferenceFour.isOrthogonalSigned,
    by simpa using
      isOrthogonalSignedWith_conferenceFour.signedSpectrum_bipartiteSignedGraphOfMatrix⟩

end ConcreteWitnesses

end Papers.arxiv_1511_03511
