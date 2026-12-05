module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Glynn, "A Basis for Slicing Birkhoff
   Polytopes", arXiv:1509.07597 (v1), https://arxiv.org/abs/1509.07597. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimplePolytope.DelzantChop
public import Papers.arxiv_1509_07597.BirkhoffEdges
public import Papers.arxiv_1509_07597.GlynnCycle
public import Papers.arxiv_1509_07597.Slicing

/-!
# Unimodular Slicing Basis for Birkhoff Polytopes, Example 13, and Figure 3

Formalization of Section 3 (`basis.tex`, lines 1–137), including
Example 13 (`eq:matrices`, `(3.1)`) and Figure 3 (`fig:vertices`), of Trevor Glynn's *A Basis for
Slicing Birkhoff Polytopes* (`arXiv:1509.07597v1`), proved under standard Lean axioms:
basis matrices `glynnBasisElem` and hyperplane `glynnHyperplane n`, coordinate ordering
`glynnCoordOrder`, unimodular basis `glynnBasisVec` and affine equivalence `glynnSliceEquiv`,
Example 13 (`example13Basis`), `1`-general position of `glynnSliceBirkhoff n`, and Figure 3
(`fig3VerticesB3`, `fig3VerticesB4`).
-/

public section
open Set Finset Matrix
open scoped BigOperators Pointwise
namespace Papers.arxiv_1509_07597

/-! ### 1. Glynn basis matrices and the slicing hyperplane -/

section GlynnBasisMatrices
/-- Integer basis matrix indexed by `p : Fin n × Fin n` for the Glynn slicing basis:
elementary matrices on row `0`, column `0`, and `(1, 1)`, and
$E_{i,j} - (\mathbf{V}_n)_{i,j} E_{1,1}$ on interior positions `(i, j) ≠ (1, 1)` when `2 ≤ n`. -/
def glynnBasisElem (n : ℕ) (p : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  if hn : 2 ≤ n then
    if (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0 then Matrix.single p.1 p.2 1
    else if (p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = 1 then Matrix.single p.1 p.2 1
    else Matrix.single p.1 p.2 1 -
      glynnMatrixInt n p.1 p.2 • Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
  else Matrix.single p.1 p.2 1
theorem glynnBasisElem_def (n : ℕ) (p : Fin n × Fin n) : glynnBasisElem n p =
    if hn : 2 ≤ n then
      if (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0 then Matrix.single p.1 p.2 1
      else if (p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = 1 then Matrix.single p.1 p.2 1
      else Matrix.single p.1 p.2 1 -
        glynnMatrixInt n p.1 p.2 • Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
    else Matrix.single p.1 p.2 1 := by rfl
/-- Entrywise evaluation of `glynnBasisElem`. -/
theorem glynnBasisElem_apply (n : ℕ) (p : Fin n × Fin n) (i j : Fin n) :
    glynnBasisElem n p i j = if 2 ≤ n then
      if (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0 then if p.1 = i ∧ p.2 = j then 1 else 0
      else if (p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = 1 then if p.1 = i ∧ p.2 = j then 1 else 0
      else (if p.1 = i ∧ p.2 = j then 1 else 0) -
        if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then glynnMatrixInt n p.1 p.2 else 0
    else if p.1 = i ∧ p.2 = j then 1 else 0 := by
  by_cases hn : 2 ≤ n
  · by_cases h0 : (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0
    · simp only [glynnBasisElem_def, hn, h0, ↓reduceDIte, ↓reduceIte, Matrix.single_apply]
    · by_cases h11 : (p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = 1
      · rcases h11 with ⟨hp1, hp2⟩; simp [glynnBasisElem_def, hn, hp1, hp2, Matrix.single_apply]
      · simp only [glynnBasisElem_def, hn, h0, h11, ↓reduceDIte, ↓reduceIte, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Fin.ext_iff]
        congr 1; by_cases hij : (i : ℕ) = 1 ∧ (j : ℕ) = 1
        · rcases hij with ⟨hi1, hj1⟩; simp [hi1, hj1]
        · have hij' : ¬ (1 = (i : ℕ) ∧ 1 = (j : ℕ)) := fun ⟨h1, h2⟩ ↦ hij ⟨h1.symm, h2.symm⟩
          simp [hij, hij']
  · simp only [glynnBasisElem_def, hn, ↓reduceDIte, ↓reduceIte, Matrix.single_apply]
/-- For `n ≤ 1`, `glynnBasisElem n p` is the elementary matrix `Matrix.single p.1 p.2 1`. -/
theorem glynnBasisElem_of_le_one {n : ℕ} (hn : n ≤ 1) (p : Fin n × Fin n) :
    glynnBasisElem n p = Matrix.single p.1 p.2 1 := by
  simp only [glynnBasisElem_def, show ¬ (2 ≤ n) by omega, ↓reduceDIte]
/-- On row `0` or column `0`, `glynnBasisElem n p` is `Matrix.single p.1 p.2 1`. -/
theorem glynnBasisElem_top_or_left (n : ℕ) {p : Fin n × Fin n}
    (hp : (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0) : glynnBasisElem n p = Matrix.single p.1 p.2 1 := by
  rw [glynnBasisElem_def]; split_ifs <;> rfl
/-- At `(1, 1)` for `2 ≤ n`, `glynnBasisElem n` is the elementary matrix at `(1, 1)`. -/
theorem glynnBasisElem_one_one {n : ℕ} (hn : 2 ≤ n) :
    glynnBasisElem n (⟨1, by omega⟩, ⟨1, by omega⟩) =
      Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := by simp [glynnBasisElem_def, hn]
/-- On interior positions `1 ≤ i, j` not both `1`, `glynnBasisElem n p` subtracts the `(1, 1)`
offset weighted by `glynnMatrixInt n`. -/
theorem glynnBasisElem_interior {n : ℕ} (hn : 2 ≤ n) {p : Fin n × Fin n}
    (hi : 1 ≤ (p.1 : ℕ)) (hj : 1 ≤ (p.2 : ℕ)) (hne : p ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    glynnBasisElem n p = Matrix.single p.1 p.2 1 -
      glynnMatrixInt n p.1 p.2 • Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := by
  have h11 : ¬ ((p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = 1) :=
    fun ⟨h1, h2⟩ ↦ hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  simp only [glynnBasisElem_def, hn, show ¬ ((p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0) by omega, h11,
    ↓reduceDIte, ↓reduceIte]
private def glynnPivot {n : ℕ} (hn : 0 < n) : Fin n × Fin n :=
  if hn2 : 2 ≤ n then (⟨1, by omega⟩, ⟨1, by omega⟩) else (⟨0, hn⟩, ⟨0, hn⟩)
private lemma glynnMatrixInt_pivot {n : ℕ} (hn : 0 < n) :
    glynnMatrixInt n (glynnPivot hn).1 (glynnPivot hn).2 = 1 := by
  unfold glynnPivot; split_ifs with hn2
  · rw [glynnMatrixInt_pos_apply hn2 (by simp)]; norm_num
  · obtain rfl : n = 1 := by omega
    exact glynnMatrixInt_one _ _
private lemma glynnBasisElem_pivot {n : ℕ} (hn : 0 < n) :
    glynnBasisElem n (glynnPivot hn) = Matrix.single (glynnPivot hn).1 (glynnPivot hn).2 1 := by
  unfold glynnPivot; split_ifs with hn2
  · exact glynnBasisElem_one_one hn2
  · exact glynnBasisElem_of_le_one (by omega) _
private lemma glynnBasisElem_of_ne_pivot {n : ℕ} (hn : 0 < n) {p : Fin n × Fin n}
    (hp : p ≠ glynnPivot hn) : glynnBasisElem n p = Matrix.single p.1 p.2 1 -
      glynnMatrixInt n p.1 p.2 • Matrix.single (glynnPivot hn).1 (glynnPivot hn).2 1 := by
  unfold glynnPivot at hp ⊢; split_ifs at hp ⊢ with hn2
  · by_cases h0 : (p.1 : ℕ) = 0 ∨ (p.2 : ℕ) = 0
    · rw [glynnBasisElem_top_or_left n h0, h0.elim (fun hi ↦ glynnMatrixInt_zero_row hn2 hi p.2)
        (glynnMatrixInt_zero_col hn2 p.1), zero_smul, sub_zero]
    · push Not at h0; exact glynnBasisElem_interior hn2 (by omega) (by omega) hp
  · obtain rfl : n = 1 := by omega
    exact absurd (Subsingleton.elim p _) hp
private lemma glynnBasisElem_one_one_apply_of_ne {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n × Fin n} (hq : q ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    glynnBasisElem n q ⟨1, by omega⟩ ⟨1, by omega⟩ = -glynnMatrixInt n q.1 q.2 := by
  have hn0 : 0 < n := by omega
  have hne : ¬ (q.1 = ⟨1, by omega⟩ ∧ q.2 = ⟨1, by omega⟩) := fun h ↦ hq (Prod.ext h.1 h.2)
  rw [glynnBasisElem_of_ne_pivot hn0 (by simpa [glynnPivot, hn] using hq)]
  simp only [glynnPivot, hn, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, hne, and_self, ↓reduceIte, smul_eq_mul, mul_one, zero_sub]
private lemma glynnBasisElem_apply_of_ne_one_one {n : ℕ} (hn : 2 ≤ n)
    (q r : Fin n × Fin n) (hr : r ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    glynnBasisElem n q r.1 r.2 = if q = r then 1 else 0 := by
  have hn0 : 0 < n := by omega
  have hr' : r ≠ glynnPivot hn0 := by simpa [glynnPivot, hn] using hr
  have hs : ∀ a : Fin n × Fin n, Matrix.single a.1 a.2 (1 : ℤ) r.1 r.2 = if a = r then 1 else 0 :=
    fun a ↦ by simp only [Matrix.single_apply, ← Prod.ext_iff]
  by_cases hq : q = glynnPivot hn0
  · subst hq; rw [glynnBasisElem_pivot hn0, hs]
  · rw [glynnBasisElem_of_ne_pivot hn0 hq, Matrix.sub_apply, Matrix.smul_apply, hs q, hs]
    simp [hr'.symm]
private lemma matrixDotInt_single_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (c : ℤ) : matrixDotInt A (Matrix.single i j c) = A i j * c := by
  rw [matrixDotInt_def, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]; · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro r _ hr; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hr]
  · simp
/-- Every non-offset basis matrix `glynnBasisElem n p` (`p ≠ (1, 1)`, `2 ≤ n`) has zero inner
product with `glynnMatrixInt n`. -/
theorem matrixDotInt_glynnMatrixInt_glynnBasisElem_of_ne {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n × Fin n} (hp : p ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    matrixDotInt (glynnMatrixInt n) (glynnBasisElem n p) = 0 := by
  have hn0 : 0 < n := by omega
  rw [glynnBasisElem_of_ne_pivot hn0 (by simpa [glynnPivot, hn] using hp), matrixDotInt_comm,
    matrixDotInt_sub_left, matrixDotInt_comm, matrixDotInt_single_right, matrixDotInt_comm]
  have hsingle_eq :
      glynnMatrixInt n p.1 p.2 • Matrix.single (glynnPivot hn0).1 (glynnPivot hn0).2 (1 : ℤ) =
        Matrix.single (glynnPivot hn0).1 (glynnPivot hn0).2 (glynnMatrixInt n p.1 p.2) := by
    ext i j; simp [Matrix.single_apply]
  rw [hsingle_eq, matrixDotInt_single_right, glynnMatrixInt_pivot hn0]; ring
/-- The offset basis matrix at `(1, 1)` (`2 ≤ n`) has inner product `1` with `glynnMatrixInt n`. -/
theorem matrixDotInt_glynnMatrixInt_glynnBasisElem_one_one {n : ℕ} (hn : 2 ≤ n) :
    matrixDotInt (glynnMatrixInt n) (glynnBasisElem n (⟨1, by omega⟩, ⟨1, by omega⟩)) = 1 := by
  rw [glynnBasisElem_one_one hn, matrixDotInt_single_right,
    glynnMatrixInt_pos_apply hn (by simp)]; norm_num
/-- The linear hyperplane $H_n = \{X \in \mathbb{R}^{n \times n} \mid \mathbf{V}_n \cdot X = 0\}$
orthogonal to `glynnMatrix n`. -/
def glynnHyperplane (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | matrixDot (glynnMatrix n) X = 0}
  add_mem' {A B} hA hB := by
    change matrixDot (glynnMatrix n) (A + B) = 0
    have hadd : matrixDot (glynnMatrix n) (A + B) =
        matrixDot (glynnMatrix n) A + matrixDot (glynnMatrix n) B := by
      simp only [matrixDot_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, hA, hB, add_zero]
  zero_mem' := by simp [matrixDot_def]
  smul_mem' r {A} hA := by
    change matrixDot (glynnMatrix n) (r • A) = 0; rw [matrixDot_smul_right, hA, mul_zero]
theorem coe_glynnHyperplane (n : ℕ) : (glynnHyperplane n : Set (Matrix (Fin n) (Fin n) ℝ)) =
    {X | matrixDot (glynnMatrix n) X = 0} := by rfl
@[simp, grind =] theorem mem_glynnHyperplane_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ glynnHyperplane n ↔ matrixDot (glynnMatrix n) X = 0 := by rfl
/-- Every real matrix `X` (`2 ≤ n`) expands uniquely in the real-cast `glynnBasisElem n` family. -/
theorem sum_glynnBasisElem_real {n : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixDot (glynnMatrix n) X •
        (glynnBasisElem n (⟨1, by omega⟩, ⟨1, by omega⟩)).map (Int.cast : ℤ → ℝ) +
      (∑ p : {q : Fin n × Fin n // q ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)},
        X p.1.1 p.1.2 • (glynnBasisElem n p.1).map (Int.cast : ℤ → ℝ)) = X := by
  classical
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
    smul_eq_mul]
  by_cases hij : (i, j) = (⟨1, by omega⟩, ⟨1, by omega⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; let p₀ : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hdot : matrixDot (glynnMatrix n) X = X p₀.1 p₀.2 +
        ∑ p : {q : Fin n × Fin n // q ≠ p₀},
          (glynnMatrixInt n p.1.1 p.1.2 : ℝ) * X p.1.1 p.1.2 := by
      rw [matrixDot_def, ← Fintype.sum_prod_type', Fintype.sum_eq_add_sum_subtype_ne _ p₀]
      have hp0 : glynnMatrix n p₀.1 p₀.2 * X p₀.1 p₀.2 = X p₀.1 p₀.2 := by
        dsimp [p₀]; rw [glynnMatrix_apply, glynnMatrixInt_pos_apply hn (by simp)]; norm_num
      rw [hp0]; congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [glynnMatrix_apply]
    have h11 : glynnBasisElem n p₀ p₀.1 p₀.2 = 1 := by
      dsimp [p₀]; rw [glynnBasisElem_one_one hn]; simp
    have hsum : (∑ p : {q : Fin n × Fin n // q ≠ p₀},
          X p.1.1 p.1.2 * (glynnBasisElem n p.1 p₀.1 p₀.2 : ℝ)) =
        -∑ p : {q : Fin n × Fin n // q ≠ p₀},
          (glynnMatrixInt n p.1.1 p.1.2 : ℝ) * X p.1.1 p.1.2 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [p₀]; rw [glynnBasisElem_one_one_apply_of_ne hn p.2, Int.cast_neg]; ring
    change matrixDot (glynnMatrix n) X * (glynnBasisElem n p₀ p₀.1 p₀.2 : ℝ) +
      (∑ p : {q : Fin n × Fin n // q ≠ p₀},
        X p.1.1 p.1.2 * (glynnBasisElem n p.1 p₀.1 p₀.2 : ℝ)) = X p₀.1 p₀.2
    rw [h11, Int.cast_one, mul_one, hsum, hdot]; ring
  · rw [glynnBasisElem_apply_of_ne_one_one hn _ (i, j) hij]
    simp only [Ne.symm hij, ↓reduceIte, Int.cast_zero, mul_zero, zero_add]
    rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · rw [glynnBasisElem_apply_of_ne_one_one hn (i, j) (i, j) hij]; simp
    · intro p _ hp; rw [glynnBasisElem_apply_of_ne_one_one hn p.1 (i, j) hij]
      simp [show p.1 ≠ (i, j) from fun heq ↦ hp (Subtype.ext heq)]
    · simp
/-- Each of the `n^2 - 1` non-offset basis matrices (`2 ≤ n`) casts into `glynnHyperplane n`. -/
theorem glynnBasisElem_mem_glynnHyperplane {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n × Fin n} (hp : p ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    (glynnBasisElem n p).map (Int.cast : ℤ → ℝ) ∈ glynnHyperplane n := by
  rw [mem_glynnHyperplane_iff, matrixDot_glynnMatrix_intCast_right, matrixDotInt_comm,
    matrixDotInt_glynnMatrixInt_glynnBasisElem_of_ne hn hp, Int.cast_zero]
/-- The `n^2 - 1` non-offset basis matrices (`2 ≤ n`) are linearly independent over `ℝ`. -/
theorem linearIndependent_glynnHyperplaneBasis {n : ℕ} (hn : 2 ≤ n) :
    LinearIndependent ℝ (fun p : {q : Fin n × Fin n // q ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)} ↦
      (glynnBasisElem n p.1).map (Int.cast : ℤ → ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg r
  have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r.1.1 r.1.2) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.map_apply,
    smul_eq_mul] at hval
  rw [Finset.sum_eq_single r] at hval
  · rw [glynnBasisElem_apply_of_ne_one_one hn r.1 r.1 r.2] at hval; simpa using hval
  · intro q _ hqr; rw [glynnBasisElem_apply_of_ne_one_one hn q.1 r.1 r.2]
    simp [show q.1 ≠ r.1 from fun heq ↦ hqr (Subtype.ext heq)]
  · simp
/-- The `n^2 - 1` non-offset basis matrices (`2 ≤ n`) span `glynnHyperplane n`. -/
theorem span_glynnHyperplaneBasis {n : ℕ} (hn : 2 ≤ n) :
    Submodule.span ℝ (Set.range fun p : {q : Fin n × Fin n // q ≠ (⟨1, by omega⟩, ⟨1, by omega⟩)} ↦
      (glynnBasisElem n p.1).map (Int.cast : ℤ → ℝ)) = glynnHyperplane n := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact glynnBasisElem_mem_glynnHyperplane hn p.2
  · intro X hX; have hexp := sum_glynnBasisElem_real hn X
    rw [mem_glynnHyperplane_iff.mp hX, zero_smul, zero_add] at hexp; rw [← hexp]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
end GlynnBasisMatrices

/-! ### 2. Coordinate ordering, unimodular basis, and `glynnSliceEquiv` -/

section UnimodularBasisAndChangeOfBasis
/-- Coordinate permutation on `Fin (n * n)` placing `(1, 1)` (row-major index `n + 1` when `2 ≤ n`)
at index `0` and the remaining `n^2 - 1` entries in strictly increasing row-major order. -/
def glynnCoordOrder (n : ℕ) : Fin (n * n) ≃ Fin (n * n) where
  toFun k := if hn : 2 ≤ n then
      if _ : (k : ℕ) = 0 then ⟨n + 1, by nlinarith⟩
      else if _ : (k : ℕ) ≤ n + 1 then ⟨(k : ℕ) - 1, by have := k.2; omega⟩ else k
    else k
  invFun m := if hn : 2 ≤ n then
      if _ : (m : ℕ) = n + 1 then ⟨0, by nlinarith⟩
      else if _ : (m : ℕ) < n + 1 then ⟨(m : ℕ) + 1, by nlinarith⟩ else m
    else m
  left_inv k := by
    have hk := k.2; have hnn : 2 ≤ n → n + 1 < n * n := fun h ↦ by nlinarith
    apply Fin.ext; dsimp only; split_ifs <;> simp_all <;> omega
  right_inv m := by
    have hm := m.2; have hnn : 2 ≤ n → n + 1 < n * n := fun h ↦ by nlinarith
    apply Fin.ext; dsimp only; split_ifs <;> simp_all <;> omega
@[simp, grind =] theorem coe_glynnCoordOrder (n : ℕ) (k : Fin (n * n)) :
    (glynnCoordOrder n k : ℕ) = if 2 ≤ n then
      if (k : ℕ) = 0 then n + 1 else if (k : ℕ) ≤ n + 1 then (k : ℕ) - 1 else (k : ℕ)
    else (k : ℕ) := by dsimp [glynnCoordOrder]; split_ifs <;> rfl
@[simp, grind =] theorem coe_glynnCoordOrder_symm (n : ℕ) (m : Fin (n * n)) :
    ((glynnCoordOrder n).symm m : ℕ) = if 2 ≤ n then
      if (m : ℕ) = n + 1 then 0 else if (m : ℕ) < n + 1 then (m : ℕ) + 1 else (m : ℕ)
    else (m : ℕ) := by dsimp [glynnCoordOrder]; split_ifs <;> rfl
/-- When `n ≤ 1`, `glynnCoordOrder n` is the identity equivalence. -/
theorem glynnCoordOrder_of_le_one {n : ℕ} (hn : n ≤ 1) :
    glynnCoordOrder n = Equiv.refl (Fin (n * n)) := by ext k; simp [show ¬ (2 ≤ n) by omega]
/-- When `2 ≤ n`, `glynnCoordOrder n` maps slot `0` to row-major index `n + 1`. -/
theorem glynnCoordOrder_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    glynnCoordOrder n ⟨0, by nlinarith⟩ = ⟨n + 1, by nlinarith⟩ := by apply Fin.ext; simp [hn]
/-- On positive coordinate slots `1 .. n^2 - 1`, `glynnCoordOrder n` is strictly increasing. -/
theorem glynnCoordOrder_strictMono_tail (n : ℕ) {k₁ k₂ : Fin (n * n)}
    (hk₁ : 0 < (k₁ : ℕ)) (hlt : k₁ < k₂) : glynnCoordOrder n k₁ < glynnCoordOrder n k₂ := by
  rw [Fin.lt_def] at hlt ⊢; rw [coe_glynnCoordOrder, coe_glynnCoordOrder]; split_ifs <;> omega
private lemma glynnCoordOrder_zero_eq_pivot {n : ℕ} (hn : 0 < n) :
    glynnCoordOrder n ⟨0, mul_pos hn hn⟩ = finProdFinEquiv (glynnPivot hn) := by
  apply Fin.ext; rw [coe_glynnCoordOrder]; unfold glynnPivot
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceDIte, ↓reduceIte]; change n + 1 = 1 + n * 1; omega
  · simp only [hn2, ↓reduceDIte, ↓reduceIte]; rfl
/-- Ordered family of flattened Glynn basis vectors in `Fin (n * n) → ℤ`, indexed via
`glynnCoordOrder n` so that index `0` is the slice-offset basis vector. -/
def glynnBasisVec (n : ℕ) (k : Fin (n * n)) : Fin (n * n) → ℤ :=
  flattenMatrixIntEquiv n (glynnBasisElem n (finProdFinEquiv.symm (glynnCoordOrder n k)))
theorem glynnBasisVec_def (n : ℕ) : glynnBasisVec n = fun k ↦
    flattenMatrixIntEquiv n
      (glynnBasisElem n (finProdFinEquiv.symm (glynnCoordOrder n k))) := by rfl
@[simp, grind =] theorem glynnBasisVec_apply (n : ℕ) (k m : Fin (n * n)) :
    glynnBasisVec n k m = glynnBasisElem n (finProdFinEquiv.symm (glynnCoordOrder n k))
      (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := by
  rw [glynnBasisVec, flattenMatrixIntEquiv_apply]
private lemma single_apply_finProd {n : ℕ} (p : Fin n × Fin n) (m : Fin (n * n)) :
    Matrix.single p.1 p.2 (1 : ℤ) (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 =
      if m = finProdFinEquiv p then 1 else 0 := by
  simp only [Matrix.single_apply, ← Prod.ext_iff, Equiv.eq_symm_apply, eq_comm]
private lemma glynnBasisVec_zero_apply {n : ℕ} (hn : 0 < n) (m : Fin (n * n)) :
    glynnBasisVec n ⟨0, mul_pos hn hn⟩ m =
      if m = glynnCoordOrder n ⟨0, mul_pos hn hn⟩ then 1 else 0 := by
  rw [glynnBasisVec_apply, glynnCoordOrder_zero_eq_pivot hn, Equiv.symm_apply_apply,
    glynnBasisElem_pivot hn, single_apply_finProd]
private lemma glynnBasisVec_ne_zero_apply {n : ℕ} (hn : 0 < n) {k : Fin (n * n)}
    (hk : k ≠ ⟨0, mul_pos hn hn⟩) (m : Fin (n * n)) :
    glynnBasisVec n k m = (if m = glynnCoordOrder n k then 1 else 0) -
      if m = glynnCoordOrder n ⟨0, mul_pos hn hn⟩ then
        flattenMatrixIntEquiv n (glynnMatrixInt n) (glynnCoordOrder n k) else 0 := by
  have hp_ne : finProdFinEquiv.symm (glynnCoordOrder n k) ≠ glynnPivot hn := fun heq ↦
    hk ((glynnCoordOrder n).injective (by
      rw [glynnCoordOrder_zero_eq_pivot hn, ← heq, Equiv.apply_symm_apply]))
  rw [glynnBasisVec_apply, glynnBasisElem_of_ne_pivot hn hp_ne, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, single_apply_finProd, single_apply_finProd,
    Equiv.apply_symm_apply, ← glynnCoordOrder_zero_eq_pivot hn, flattenMatrixIntEquiv_apply,
    mul_ite, mul_one, mul_zero]
/-- Integer coordinate-transformation matrix mapping any flattened matrix `z : Fin (n * n) → ℤ`
to its coordinates in `glynnBasisVec n`. -/
def glynnCoordMatrix (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℤ :=
  Matrix.of fun (k m : Fin (n * n)) ↦
    if (k : ℕ) = 0 then flattenMatrixIntEquiv n (glynnMatrixInt n) m
    else if m = glynnCoordOrder n k then 1 else 0
theorem glynnCoordMatrix_def (n : ℕ) : glynnCoordMatrix n = Matrix.of fun (k m : Fin (n * n)) ↦
    if (k : ℕ) = 0 then flattenMatrixIntEquiv n (glynnMatrixInt n) m
    else if m = glynnCoordOrder n k then 1 else 0 := by rfl
@[simp, grind =] theorem glynnCoordMatrix_apply (n : ℕ) (k m : Fin (n * n)) :
    glynnCoordMatrix n k m = if (k : ℕ) = 0 then flattenMatrixIntEquiv n (glynnMatrixInt n) m
      else if m = glynnCoordOrder n k then 1 else 0 := by rfl
/-- Right-inverse identity `glynnCoordMatrix n * (Matrix.of (glynnBasisVec n))ᵀ = 1`. -/
theorem glynnCoordMatrix_mul_basisTranspose (n : ℕ) :
    glynnCoordMatrix n * (Matrix.of (glynnBasisVec n))ᵀ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext k; exact Fin.elim0 k
  have hvm0 :
      flattenMatrixIntEquiv n (glynnMatrixInt n) (glynnCoordOrder n ⟨0, mul_pos hn hn⟩) = 1 := by
    rw [flattenMatrixIntEquiv_apply, glynnCoordOrder_zero_eq_pivot hn, Equiv.symm_apply_apply,
      glynnMatrixInt_pivot hn]
  ext k j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hk : k = ⟨0, mul_pos hn hn⟩
  · subst hk; by_cases hj : j = ⟨0, mul_pos hn hn⟩
    · subst hj; simp only [↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (glynnCoordOrder n ⟨0, mul_pos hn hn⟩)]
      · rw [glynnCoordMatrix_apply, glynnBasisVec_zero_apply hn]
        simp only [↓reduceIte, mul_one, hvm0]
      · intro m _ hm; rw [glynnBasisVec_zero_apply hn]; simp only [hm, ↓reduceIte, mul_zero]
      · simp
    · simp only [Ne.symm hj, ↓reduceIte]
      have hterm : ∀ m : Fin (n * n),
          glynnCoordMatrix n ⟨0, mul_pos hn hn⟩ m * (Matrix.of (glynnBasisVec n))ᵀ m j =
            (if m = glynnCoordOrder n j then flattenMatrixIntEquiv n (glynnMatrixInt n) m else 0) -
              if m = glynnCoordOrder n ⟨0, mul_pos hn hn⟩ then
                flattenMatrixIntEquiv n (glynnMatrixInt n) m *
                  flattenMatrixIntEquiv n (glynnMatrixInt n) (glynnCoordOrder n j)
              else 0 := fun m ↦ by
        simp only [glynnCoordMatrix_apply, ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply,
          glynnBasisVec_ne_zero_apply hn hj]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hvm0, one_mul, sub_self]
  · have hk_val : (k : ℕ) ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    have hmk_ne : glynnCoordOrder n k ≠ glynnCoordOrder n ⟨0, mul_pos hn hn⟩ :=
      fun heq ↦ hk ((glynnCoordOrder n).injective heq)
    rw [Finset.sum_eq_single (glynnCoordOrder n k)]
    · simp only [glynnCoordMatrix_apply, hk_val, ↓reduceIte, one_mul,
        Matrix.transpose_apply, Matrix.of_apply]
      by_cases hj : j = ⟨0, mul_pos hn hn⟩
      · subst hj; rw [glynnBasisVec_zero_apply hn]; simp only [hmk_ne, hk, ↓reduceIte]
      · rw [glynnBasisVec_ne_zero_apply hn hj]
        simp only [hmk_ne, ↓reduceIte, sub_zero, (glynnCoordOrder n).injective.eq_iff]
    · intro m _ hm; simp [glynnCoordMatrix_apply, hk_val, hm]
    · simp
/-- Left-inverse identity `(Matrix.of (glynnBasisVec n))ᵀ * glynnCoordMatrix n = 1`. -/
theorem basisTranspose_mul_glynnCoordMatrix (n : ℕ) :
    (Matrix.of (glynnBasisVec n))ᵀ * glynnCoordMatrix n = 1 :=
  mul_eq_one_comm.mp (glynnCoordMatrix_mul_basisTranspose n)
/-- The Glynn basis `glynnBasisVec n` is unimodular for every `n : ℕ`. -/
theorem glynnBasisVec_isUnimodularBasis (n : ℕ) : IsUnimodularBasis (glynnBasisVec n) := by
  rw [isUnimodularBasis_iff]
  have hdet := congrArg Matrix.det (basisTranspose_mul_glynnCoordMatrix n)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact IsUnit.of_mul_eq_one _ hdet
/-- The Glynn basis `glynnBasisVec n` is a $\mathbb{Z}$-basis of `Fin (n * n) → ℤ`. -/
theorem glynnBasisVec_isZBasis (n : ℕ) : IsZBasis (glynnBasisVec n) :=
  isZBasis_iff_isUnimodularBasis.mpr (glynnBasisVec_isUnimodularBasis n)
/-- Flattening `glynnBasisElem n` in standard `finProdFinEquiv` order is unimodular. -/
theorem isUnimodularBasis_flatten_glynnBasisElem (n : ℕ) : IsUnimodularBasis
    (fun k ↦ flattenMatrixIntEquiv n (glynnBasisElem n (finProdFinEquiv.symm k))) := by
  have heq : (fun k ↦ flattenMatrixIntEquiv n (glynnBasisElem n (finProdFinEquiv.symm k))) =
      glynnBasisVec n ∘ (glynnCoordOrder n).symm := by ext k m; simp [glynnBasisVec_def]
  rw [heq]; exact (glynnBasisVec_isUnimodularBasis n).comp_equiv (glynnCoordOrder n).symm
/-- Flattening `glynnBasisElem n` in standard `finProdFinEquiv` order gives a $\mathbb{Z}$-basis. -/
theorem isZBasis_flatten_glynnBasisElem (n : ℕ) :
    IsZBasis (fun k ↦ flattenMatrixIntEquiv n (glynnBasisElem n (finProdFinEquiv.symm k))) :=
  isZBasis_iff_isUnimodularBasis.mpr (isUnimodularBasis_flatten_glynnBasisElem n)
/-- Invertible integer matrix in $GL_{n^2}(\mathbb{Z})$ implementing the Glynn change of basis. -/
def glynnChangeOfBasisGL (n : ℕ) : Matrix.GeneralLinearGroup (Fin (n * n)) ℤ where
  val := glynnCoordMatrix n
  inv := (Matrix.of (glynnBasisVec n))ᵀ
  val_inv := glynnCoordMatrix_mul_basisTranspose n
  inv_val := basisTranspose_mul_glynnCoordMatrix n
@[simp, grind =] theorem coe_glynnChangeOfBasisGL (n : ℕ) :
    ((glynnChangeOfBasisGL n : Matrix.GeneralLinearGroup (Fin (n * n)) ℤ) :
      Matrix (Fin (n * n)) (Fin (n * n)) ℤ) = glynnCoordMatrix n := by rfl
theorem coe_glynnChangeOfBasisGL_inv (n : ℕ) :
    (((glynnChangeOfBasisGL n)⁻¹ : Matrix.GeneralLinearGroup (Fin (n * n)) ℤ) :
      Matrix (Fin (n * n)) (Fin (n * n)) ℤ) = (Matrix.of (glynnBasisVec n))ᵀ := by rfl
/-- Unimodular affine equivalence mapping a flattened matrix to its `glynnBasisVec n` coords. -/
noncomputable def glynnSliceEquiv (n : ℕ) : (Fin (n * n) → ℝ) ≃ᵃ[ℝ] (Fin (n * n) → ℝ) :=
  LatticePolytope.matrixAffineEquiv (glynnChangeOfBasisGL n) 0
theorem glynnSliceEquiv_def (n : ℕ) :
    glynnSliceEquiv n = LatticePolytope.matrixAffineEquiv (glynnChangeOfBasisGL n) 0 := by rfl
theorem glynnSliceEquiv_apply (n : ℕ) (x : Fin (n * n) → ℝ) :
    glynnSliceEquiv n x = ((glynnCoordMatrix n).map (Int.cast : ℤ → ℝ)) *ᵥ x := by
  rw [glynnSliceEquiv_def, LatticePolytope.matrixAffineEquiv_apply, coe_glynnChangeOfBasisGL,
    LatticePolytope.intCast_zero, add_zero]
/-- `glynnSliceEquiv n` is a unimodular affine equivalence for every `n : ℕ`. -/
theorem isUnimodularAffineEquiv_glynnSliceEquiv (n : ℕ) :
    LatticePolytope.IsUnimodularAffineEquiv (glynnSliceEquiv n) :=
  LatticePolytope.isUnimodularAffineEquiv_matrixAffineEquiv (glynnChangeOfBasisGL n) 0
/-- Basis expansion identity: `glynnSliceEquiv n x` gives the coordinates of `x` in
`glynnBasisVec n`. -/
theorem sum_glynnSliceEquiv_smul_glynnBasisVec (n : ℕ) (x : Fin (n * n) → ℝ) :
    ∑ k : Fin (n * n),
      glynnSliceEquiv n x k • LatticePolytope.intCast (glynnBasisVec n k) = x := by
  have hsymm := (glynnSliceEquiv n).symm_apply_apply x
  rw [glynnSliceEquiv_def, LatticePolytope.matrixAffineEquiv_symm_apply,
    coe_glynnChangeOfBasisGL_inv, LatticePolytope.intCast_zero, sub_zero,
    ← glynnSliceEquiv_def] at hsymm
  conv_rhs => rw [← hsymm]
  ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LatticePolytope.intCast_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
/-- Integer coordinate map `Fin (n * n) → ℤ` in the basis `glynnBasisVec n`. -/
def glynnCoordInt (n : ℕ) (z : Fin (n * n) → ℤ) : Fin (n * n) → ℤ := glynnCoordMatrix n *ᵥ z
theorem glynnCoordInt_def (n : ℕ) (z : Fin (n * n) → ℤ) :
    glynnCoordInt n z = glynnCoordMatrix n *ᵥ z := by rfl
@[simp, grind =] theorem glynnSliceEquiv_intCast (n : ℕ) (z : Fin (n * n) → ℤ) :
    glynnSliceEquiv n (LatticePolytope.intCast z) =
      LatticePolytope.intCast (glynnCoordInt n z) := by
  rw [glynnSliceEquiv_def, LatticePolytope.matrixAffineEquiv_intCast, coe_glynnChangeOfBasisGL,
    add_zero, glynnCoordInt_def]
/-- Integer basis expansion identity for `glynnCoordInt n`. -/
theorem sum_glynnCoordInt_smul_glynnBasisVec (n : ℕ) (z : Fin (n * n) → ℤ) :
    ∑ k : Fin (n * n), glynnCoordInt n z k • glynnBasisVec n k = z := by
  have h := congrArg (fun M ↦ M *ᵥ z) (basisTranspose_mul_glynnCoordMatrix n)
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h; conv_rhs => rw [← h]
  ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, glynnCoordInt_def,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
/-- For `0 < n`, coordinate `0` of `glynnSliceEquiv n (flattenMatrixCLE n X)` equals
`matrixDot (glynnMatrix n) X`. -/
theorem glynnSliceEquiv_flattenMatrixCLE_zero {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) :
    glynnSliceEquiv n (flattenMatrixCLE n X) ⟨0, mul_pos hn hn⟩ = matrixDot (glynnMatrix n) X := by
  rw [glynnSliceEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply, glynnCoordMatrix_apply, ↓reduceIte, flattenMatrixIntEquiv_apply,
    flattenMatrixCLE_apply]
  rw [matrixDot_def, ← Fintype.sum_prod_type']
  refine (Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin n × Fin n ↦ (glynnMatrixInt n p.1 p.2 : ℝ) * X p.1 p.2)).trans ?_
  exact Finset.sum_congr rfl fun p _ ↦ by rw [glynnMatrix_apply]
/-- First-coordinate projection formula: for `0 < n`, `projPrefix` onto coordinate `0` of
`glynnSliceEquiv n (flattenMatrixCLE n X)` equals `matrixDot (glynnMatrix n) X`. -/
theorem projPrefix_glynnSliceEquiv_flattenMatrixCLE_zero {n : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    projPrefix (Nat.succ_le_of_lt (mul_pos hn hn))
        (glynnSliceEquiv n (flattenMatrixCLE n X)) 0 = matrixDot (glynnMatrix n) X := by
  rw [projPrefix_apply]; exact glynnSliceEquiv_flattenMatrixCLE_zero hn X
/-- On every coordinate slot `k ≠ 0`, `glynnSliceEquiv n (flattenMatrixCLE n X) k` extracts
`flattenMatrixCLE n X (glynnCoordOrder n k)`. -/
theorem glynnSliceEquiv_flattenMatrixCLE_of_ne_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin (n * n)} (hk : (k : ℕ) ≠ 0) :
    glynnSliceEquiv n (flattenMatrixCLE n X) k = flattenMatrixCLE n X (glynnCoordOrder n k) := by
  rw [glynnSliceEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (glynnCoordOrder n k)]
  · simp [glynnCoordMatrix_apply, hk]
  · intro m _ hm; simp [glynnCoordMatrix_apply, hk, hm]
  · simp
end UnimodularBasisAndChangeOfBasis

/-! ### 3. Example 13 and Equation `(3.1)` (`basis.tex`, lines 22–74, 87–90) -/

section Example13
/-- Enumeration of `Fin 3 × Fin 3` listing `(0,0), (0,1), (0,2), (1,0), (2,0), (1,2), (2,1),
(2,2), (1,1)`. -/
def example13BasisOrder : Fin 9 ≃ Fin 3 × Fin 3 where
  toFun | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 0) | 4 => (2, 0)
        | 5 => (1, 2) | 6 => (2, 1) | 7 => (2, 2) | 8 => (1, 1)
  invFun | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | (1, 0) => 3 | (1, 1) => 8 | (1, 2) => 5
         | (2, 0) => 4 | (2, 1) => 6 | (2, 2) => 7
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
/-- The nine $3 \times 3$ integer basis matrices associated to `glynnMatrixInt 3`. -/
def example13Basis (k : Fin 9) : Matrix (Fin 3) (Fin 3) ℤ :=
  glynnBasisElem 3 (example13BasisOrder k)
theorem example13Basis_def :
    example13Basis = fun k ↦ glynnBasisElem 3 (example13BasisOrder k) := by rfl
/-- Entry-by-entry agreement of `example13Basis` with the nine displayed $3 \times 3$ matrices. -/
theorem example13Basis_eq : example13Basis = ![
    !![1, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, -2, 1; 0, 0, 0],
    !![0, 0, 0; 0, -3, 0; 0, 1, 0], !![0, 0, 0; 0, -6, 0; 0, 0, 1],
    !![0, 0, 0; 0, 1, 0; 0, 0, 0]] := by
  ext k i j; rw [example13Basis, glynnBasisElem_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [example13BasisOrder, glynnMatrixInt_apply]
/-- Each of the first eight matrices in `example13Basis` is orthogonal to `glynnMatrixInt 3`. -/
theorem matrixDotInt_example13Basis_castSucc (k : Fin 8) :
    matrixDotInt (glynnMatrixInt 3) (example13Basis (Fin.castSucc k)) = 0 :=
  matrixDotInt_glynnMatrixInt_glynnBasisElem_of_ne (by decide) (by fin_cases k <;> decide)
/-- Each of the first eight matrices in `example13Basis` lies in `glynnHyperplane 3`. -/
theorem example13Basis_castSucc_mem_glynnHyperplane (k : Fin 8) :
    (example13Basis (Fin.castSucc k)).map (Int.cast : ℤ → ℝ) ∈ glynnHyperplane 3 := by
  rw [mem_glynnHyperplane_iff, matrixDot_glynnMatrix_intCast_right, matrixDotInt_comm,
    matrixDotInt_example13Basis_castSucc k, Int.cast_zero]
/-- The first eight matrices of `example13Basis` span the slicing hyperplane `glynnHyperplane 3`. -/
theorem span_example13Basis_first_eight : Submodule.span ℝ (Set.range fun k : Fin 8 ↦
    (example13Basis (Fin.castSucc k)).map (Int.cast : ℤ → ℝ)) = glynnHyperplane 3 := by
  have hrange :
      (Set.range fun k : Fin 8 ↦ (example13Basis (Fin.castSucc k)).map (Int.cast : ℤ → ℝ)) =
        Set.range fun p : {q : Fin 3 × Fin 3 // q ≠ (⟨1, by decide⟩, ⟨1, by decide⟩)} ↦
          (glynnBasisElem 3 p.1).map (Int.cast : ℤ → ℝ) := by
    ext M; refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨example13BasisOrder (Fin.castSucc k), by fin_cases k <;> decide⟩, rfl⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩; let k9 := example13BasisOrder.symm p
      have hk9 : k9 ≠ 8 := fun h8 ↦ hp (by
        have h := congrArg example13BasisOrder h8; rw [Equiv.apply_symm_apply] at h; exact h)
      have hcs : Fin.castSucc (⟨k9.1, by omega⟩ : Fin 8) = k9 := Fin.ext rfl
      exact ⟨⟨k9.1, by omega⟩, by simp [example13Basis, hcs, k9]⟩
  rw [hrange]; exact span_glynnHyperplaneBasis (by decide : 2 ≤ 3)
/-- The ninth matrix of `example13Basis` has inner product `1` with `glynnMatrixInt 3`. -/
theorem matrixDotInt_example13Basis_last :
    matrixDotInt (glynnMatrixInt 3) (example13Basis 8) = 1 :=
  matrixDotInt_glynnMatrixInt_glynnBasisElem_one_one (by decide : 2 ≤ 3)
/-- Row-flattened $9$-vector family corresponding to `example13Basis`. -/
def example13BasisVec (k : Fin 9) : Fin 9 → ℤ := flattenMatrixIntEquiv 3 (example13Basis k)
theorem example13BasisVec_def :
    example13BasisVec = fun k ↦ flattenMatrixIntEquiv 3 (example13Basis k) := by rfl
/-- The flattened nine-vector family `example13BasisVec` is unimodular. -/
theorem example13BasisVec_isUnimodularBasis : IsUnimodularBasis example13BasisVec := by
  let e : Fin 9 ≃ Fin 9 :=
    example13BasisOrder.trans (finProdFinEquiv.trans (glynnCoordOrder 3).symm)
  have heq : example13BasisVec = glynnBasisVec 3 ∘ e := by
    ext k m; simp [example13BasisVec, example13Basis, glynnBasisVec_def, e]
  rw [heq]; exact (glynnBasisVec_isUnimodularBasis 3).comp_equiv e
/-- The flattened nine-vector family `example13BasisVec` is a $\mathbb{Z}$-basis of `Fin 9 → ℤ`. -/
theorem example13BasisVec_isZBasis : IsZBasis example13BasisVec :=
  isZBasis_iff_isUnimodularBasis.mpr example13BasisVec_isUnimodularBasis
end Example13

/-! ### 4. Transformed Birkhoff polytope `glynnSliceBirkhoff` and `1`-general position -/

section GlynnSliceBirkhoff
private lemma isKGeneralPosition_one_glynnSliceEquiv_image {n : ℕ} (hn : 0 < n)
    {P : Set (Fin (n * n) → ℝ)}
    (hedges : ∀ e : Set (Fin (n * n) → ℝ), Convex.IsEdge P e → ∃ σ τ : Equiv.Perm (Fin n),
      (σ⁻¹ * τ).IsCycle ∧ e = segment ℝ (flattenMatrixCLE n (σ.permMatrix ℝ))
        (flattenMatrixCLE n (τ.permMatrix ℝ))) :
    IsKGeneralPosition 1 (glynnSliceEquiv n '' P) := by
  have hD : 1 ≤ n * n := Nat.succ_le_of_lt (mul_pos hn hn)
  rw [isKGeneralPosition_one_iff_no_edge_parallel hD]
  intro e' he' y hle; let e : Set (Fin (n * n) → ℝ) := (glynnSliceEquiv n).symm '' e'
  have himg : glynnSliceEquiv n '' e = e' := (glynnSliceEquiv n).toEquiv.image_symm_image e'
  obtain ⟨σ, τ, hcyc, he_seg⟩ :=
    hedges e ((Convex.isEdge_image_affineEquiv_iff (glynnSliceEquiv n) P e).mp (himg ▸ he'))
  let u := flattenMatrixCLE n (σ.permMatrix ℝ); let v := flattenMatrixCLE n (τ.permMatrix ℝ)
  have hu' : glynnSliceEquiv n u ∈ e' := himg ▸ ⟨u, he_seg ▸ left_mem_segment ℝ u v, rfl⟩
  have hv' : glynnSliceEquiv n v ∈ e' := himg ▸ ⟨v, he_seg ▸ right_mem_segment ℝ u v, rfl⟩
  have hvsub : glynnSliceEquiv n v - glynnSliceEquiv n u ∈ vectorSpan ℝ e' := by
    simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hv' hu'
  have hker : projPrefix hD (glynnSliceEquiv n v - glynnSliceEquiv n u) = 0 :=
    LinearMap.mem_ker.mp ((slicingSpace_direction hD y ▸ hle) hvsub)
  have h0 := congrFun hker 0
  rw [map_sub, Pi.sub_apply, Pi.zero_apply,
    projPrefix_glynnSliceEquiv_flattenMatrixCLE_zero hn (τ.permMatrix ℝ),
    projPrefix_glynnSliceEquiv_flattenMatrixCLE_zero hn (σ.permMatrix ℝ),
    ← matrixDot_sub_right] at h0
  exact matrixDot_glynnMatrix_ne_zero_of_isCycle hcyc h0
/-- Because `glynnSliceEquiv n` is unimodular, it preserves full-dimensional ambient
`LatticePolytope.normalizedVolume` on every subset `P ⊆ ℝ^{n^2}`. -/
theorem glynnSliceEquiv_normalizedVolume_image (n : ℕ) (P : Set (Fin (n * n) → ℝ)) :
    LatticePolytope.normalizedVolume (glynnSliceEquiv n '' P) =
      LatticePolytope.normalizedVolume P :=
  LatticePolytope.normalizedVolume_image_affineEquiv
    (isUnimodularAffineEquiv_glynnSliceEquiv n) P
/-- The $n$-th Birkhoff polytope transformed into Glynn slicing-basis coordinates. -/
noncomputable def glynnSliceBirkhoff (n : ℕ) : Set (Fin (n * n) → ℝ) :=
  glynnSliceEquiv n '' birkhoffPolytope n
theorem glynnSliceBirkhoff_def (n : ℕ) :
    glynnSliceBirkhoff n = glynnSliceEquiv n '' birkhoffPolytope n := by rfl
/-- `glynnSliceBirkhoff n` is a convex polytope. -/
theorem glynnSliceBirkhoff_isPolytope (n : ℕ) : Convex.IsPolytope (glynnSliceBirkhoff n) :=
  (birkhoffPolytope_isPolytope n).image_affineEquiv (glynnSliceEquiv n)
/-- `glynnSliceBirkhoff n` is a lattice polytope without coordinate scaling. -/
theorem glynnSliceBirkhoff_isLatticePolytope (n : ℕ) :
    LatticePolytope.IsLatticePolytope (glynnSliceBirkhoff n) :=
  (birkhoffPolytope_isLatticePolytope n).image_affineEquiv
    (isUnimodularAffineEquiv_glynnSliceEquiv n)
/-- `glynnSliceBirkhoff n` is `0`-integral without coordinate scaling. -/
theorem glynnSliceBirkhoff_isKIntegral_zero (n : ℕ) : IsKIntegral 0 (glynnSliceBirkhoff n) :=
  (isKIntegral_zero_iff_isLatticePolytope (glynnSliceBirkhoff_isPolytope n)).mpr
    (glynnSliceBirkhoff_isLatticePolytope n)
/-- `glynnSliceBirkhoff n` has the same affine dimension as `birkhoffPolytope n`. -/
theorem glynnSliceBirkhoff_affineDim_eq (n : ℕ) :
    LatticePolytope.affineDim (glynnSliceBirkhoff n) =
      LatticePolytope.affineDim (birkhoffPolytope n) :=
  LatticePolytope.affineDim_image_affineEquiv (glynnSliceEquiv n) (birkhoffPolytope n)
/-- `glynnSliceBirkhoff n` has the same integer lattice-point count as `birkhoffPolytope n` at
every dilation `q : ℕ` without coordinate scaling. -/
theorem glynnSliceBirkhoff_ehrCount_eq (n q : ℕ) :
    LatticePolytope.ehrCount (glynnSliceBirkhoff n) q =
      LatticePolytope.ehrCount (birkhoffPolytope n) q :=
  LatticePolytope.ehrCount_image_affineEquiv
    (isUnimodularAffineEquiv_glynnSliceEquiv n) (birkhoffPolytope n) q
/-- Every dilate `q • birkhoffPolytope n` contains at least one integer lattice point, so
`LatticePolytope.ehrCount (birkhoffPolytope n) q` is strictly positive for all `n, q : ℕ`. -/
theorem birkhoffPolytope_ehrCount_pos (n q : ℕ) :
    0 < LatticePolytope.ehrCount (birkhoffPolytope n) q := by
  rw [LatticePolytope.ehrCount_def]
  refine (Set.ncard_pos (LatticePolytope.finite_latticeSet_of_isBounded
    (birkhoffPolytope_isLatticePolytope n).isBounded q)).mpr ?_
  refine ⟨q • flattenMatrixIntEquiv n (1 : Matrix (Fin n) (Fin n) ℤ), ?_⟩
  rw [LatticePolytope.mem_latticeSet, ← LatticePolytope.intCast_def,
    LatticePolytope.intCast_smul_nat, intCast_flattenMatrixIntEquiv]
  refine ⟨flattenMatrixCLE n ((1 : Matrix (Fin n) (Fin n) ℤ).map Int.cast), ?_, rfl⟩
  rw [mem_birkhoffPolytope_iff, ContinuousLinearEquiv.symm_apply_apply,
    show ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = (1 : Matrix (Fin n) (Fin n) ℝ) by
      ext i j; simp [Matrix.one_apply]]
  exact (doublyStochastic ℝ (Fin n)).one_mem
/-- `glynnSliceBirkhoff n` has strictly positive Ehrhart lattice-point count at every dilation
`q : ℕ`. -/
theorem glynnSliceBirkhoff_ehrCount_pos (n q : ℕ) :
    0 < LatticePolytope.ehrCount (glynnSliceBirkhoff n) q := by
  rw [glynnSliceBirkhoff_ehrCount_eq]; exact birkhoffPolytope_ehrCount_pos n q
/-- `glynnSliceBirkhoff n` has the same Ehrhart generating series as `birkhoffPolytope n`. -/
theorem glynnSliceBirkhoff_ehrhartSeries_eq (n : ℕ) :
    LatticePolytope.ehrhartSeries (glynnSliceBirkhoff n) =
      LatticePolytope.ehrhartSeries (birkhoffPolytope n) := by
  ext q
  rw [LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
    glynnSliceBirkhoff_ehrCount_eq]
/-- `glynnSliceBirkhoff n` has the same intrinsic $h^*$-polynomial as `birkhoffPolytope n`. -/
theorem glynnSliceBirkhoff_hStarPoly_eq (n : ℕ) :
    LatticePolytope.hStarPoly (glynnSliceBirkhoff n) =
      LatticePolytope.hStarPoly (birkhoffPolytope n) := by
  rw [LatticePolytope.hStarPoly_def, LatticePolytope.hStarPoly_def,
    glynnSliceBirkhoff_affineDim_eq, LatticePolytope.hStarPolyAt_def,
    LatticePolytope.hStarPolyAt_def, glynnSliceBirkhoff_ehrhartSeries_eq]
/-- `glynnSliceBirkhoff n` and `birkhoffPolytope n` share the same intrinsic relative normalized
volume `(hStarPoly _).eval 1` in dimension `affineDim (birkhoffPolytope n)`. -/
theorem glynnSliceBirkhoff_eval_one_hStarPoly_eq (n : ℕ) :
    (LatticePolytope.hStarPoly (glynnSliceBirkhoff n)).eval 1 =
      (LatticePolytope.hStarPoly (birkhoffPolytope n)).eval 1 := by
  rw [glynnSliceBirkhoff_hStarPoly_eq]
/-- For every `0 < n`, `glynnSliceBirkhoff n` is in `1`-general position. -/
theorem glynnSliceBirkhoff_isKGeneralPosition_one {n : ℕ} (hn : 0 < n) :
    IsKGeneralPosition 1 (glynnSliceBirkhoff n) :=
  isKGeneralPosition_one_glynnSliceEquiv_image hn fun _ he ↦ isEdge_birkhoffPolytope_iff.mp he
end GlynnSliceBirkhoff

/-! ### 5. Figure 3 (`fig:vertices`, `basis.tex`, lines 92–137) -/

section Figure3
/-- Closed-form Glynn-basis integer coordinates of a flattened permutation matrix. -/
theorem glynnCoordInt_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n * n)) :
    glynnCoordInt n (flattenMatrixIntEquiv n (σ.permMatrix ℤ)) k =
      if (k : ℕ) = 0 then ∑ i : Fin n, glynnMatrixInt n i (σ i)
      else if σ (finProdFinEquiv.symm (glynnCoordOrder n k)).1 =
          (finProdFinEquiv.symm (glynnCoordOrder n k)).2 then 1 else 0 := by
  have hperm : ∀ i j : Fin n, σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := fun i j ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [glynnCoordInt_def, Matrix.mulVec, dotProduct]; by_cases hk : (k : ℕ) = 0
  · simp only [glynnCoordMatrix_apply, hk, ↓reduceIte, flattenMatrixIntEquiv_apply, hperm]
    refine (Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin n × Fin n ↦ glynnMatrixInt n p.1 p.2 * if σ p.1 = p.2 then 1 else 0)).trans ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i)]; · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · simp only [hk, ↓reduceIte]; rw [Finset.sum_eq_single (glynnCoordOrder n k)]
    · simp only [glynnCoordMatrix_apply, hk, ↓reduceIte, one_mul,
        flattenMatrixIntEquiv_apply, hperm]
    · intro m _ hm; simp [glynnCoordMatrix_apply, hk, hm]
    · simp
/-- Extreme points of `glynnSliceBirkhoff n` as integer casts of Glynn-coordinates of permutation
matrices. -/
theorem extremePoints_glynnSliceBirkhoff (n : ℕ) : (glynnSliceBirkhoff n).extremePoints ℝ =
    LatticePolytope.intCast '' ((Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦
      glynnCoordInt n (flattenMatrixIntEquiv n (σ.permMatrix ℤ))) : Set (Fin (n * n) → ℤ)) := by
  have hcast : ∀ σ : Equiv.Perm (Fin n), flattenMatrixCLE n (σ.permMatrix ℝ) =
      LatticePolytope.intCast (flattenMatrixIntEquiv n (σ.permMatrix ℤ)) := fun σ ↦ by
    rw [intCast_flattenMatrixIntEquiv]; congr 1; ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [glynnSliceBirkhoff_def, ← LatticePolytope.affineEquiv_image_extremePoints,
    extremePoints_birkhoffPolytope, show {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} =
      Set.range (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) from rfl,
    ← Set.range_comp, ← Set.range_comp, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    ← Set.range_comp]
  congr 1; funext σ; simp only [Function.comp_apply, hcast, glynnSliceEquiv_intCast]
/-- The six integer $9$-tuples of transformed $B_3$ vertices. -/
def fig3VerticesB3 : Finset (Fin 9 → ℤ) :=
  {![1,0,0,1,0,0,1,0,0], ![2,0,1,0,0,1,1,0,0], ![3,0,0,1,1,0,0,1,0],
   ![5,1,0,0,0,1,0,1,0], ![6,0,1,0,1,0,0,0,1], ![7,1,0,0,0,0,0,0,1]}
theorem fig3VerticesB3_def : fig3VerticesB3 =
    {![1,0,0,1,0,0,1,0,0], ![2,0,1,0,0,1,1,0,0], ![3,0,0,1,1,0,0,1,0],
     ![5,1,0,0,0,1,0,1,0], ![6,0,1,0,1,0,0,0,1], ![7,1,0,0,0,0,0,0,1]} := by rfl
/-- `fig3VerticesB3` has cardinality `6`. -/
theorem card_fig3VerticesB3 : fig3VerticesB3.card = 6 := by decide
/-- The twenty-four integer $16$-tuples of transformed $B_4$ vertices. -/
def fig3VerticesB4 : Finset (Fin 16 → ℤ) :=
  {![6,0,0,0,1,0,1,0,0,1,0,0,1,0,0,0], ![7,0,0,1,0,0,0,1,0,1,0,0,1,0,0,0],
   ![9,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0], ![11,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0],
   ![13,0,0,1,0,0,0,0,0,0,0,1,1,0,0,0], ![14,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0],
   ![18,0,0,0,1,0,1,0,1,0,0,0,0,1,0,0], ![19,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0],
   ![24,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0], ![27,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],
   ![28,0,0,1,0,1,0,0,0,0,0,1,0,1,0,0], ![30,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],
   ![33,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0], ![35,0,1,0,0,0,0,1,1,0,0,0,0,0,1,0],
   ![36,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0], ![39,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
   ![44,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0], ![45,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0],
   ![49,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1], ![50,0,1,0,0,0,1,0,1,0,0,0,0,0,0,1],
   ![52,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1], ![54,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],
   ![56,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1], ![57,1,0,0,0,0,0,0,0,0,1,0,0,0,0,1]}
theorem fig3VerticesB4_def : fig3VerticesB4 =
    {![6,0,0,0,1,0,1,0,0,1,0,0,1,0,0,0], ![7,0,0,1,0,0,0,1,0,1,0,0,1,0,0,0],
     ![9,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0], ![11,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0],
     ![13,0,0,1,0,0,0,0,0,0,0,1,1,0,0,0], ![14,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0],
     ![18,0,0,0,1,0,1,0,1,0,0,0,0,1,0,0], ![19,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0],
     ![24,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0], ![27,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0],
     ![28,0,0,1,0,1,0,0,0,0,0,1,0,1,0,0], ![30,1,0,0,0,0,1,0,0,0,0,1,0,1,0,0],
     ![33,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0], ![35,0,1,0,0,0,0,1,1,0,0,0,0,0,1,0],
     ![36,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0], ![39,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
     ![44,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0], ![45,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0],
     ![49,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1], ![50,0,1,0,0,0,1,0,1,0,0,0,0,0,0,1],
     ![52,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1], ![54,1,0,0,0,0,1,0,0,1,0,0,0,0,0,1],
     ![56,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1], ![57,1,0,0,0,0,0,0,0,0,1,0,0,0,0,1]} := by rfl
/-- `fig3VerticesB4` has cardinality `24`. -/
theorem card_fig3VerticesB4 : fig3VerticesB4.card = 24 := by decide
private def allPermTuples3 : List (Fin 3 × Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun a ↦ ((List.finRange 3).filter (· ≠ a)).flatMap fun b ↦
  ((List.finRange 3).filter fun c ↦ c ≠ a ∧ c ≠ b).map fun c ↦ (a, b, c)
private def allPermTuples4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun a ↦ ((List.finRange 4).filter (· ≠ a)).flatMap fun b ↦
  ((List.finRange 4).filter fun c ↦ c ≠ a ∧ c ≠ b).flatMap fun c ↦
  ((List.finRange 4).filter fun d ↦ d ≠ a ∧ d ≠ b ∧ d ≠ c).map fun d ↦ (a, b, c, d)
private def tupleCoordVec3 (t : Fin 3 × Fin 3 × Fin 3) : Fin 9 → ℤ :=
  let (a, b, c) := t
  ![(b : ℤ) + 3 * (c : ℤ), if a = 0 then 1 else 0, if a = 1 then 1 else 0, if a = 2 then 1 else 0,
    if b = 0 then 1 else 0, if b = 2 then 1 else 0,
    if c = 0 then 1 else 0, if c = 1 then 1 else 0, if c = 2 then 1 else 0]
private def tupleCoordVec4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 16 → ℤ :=
  let (a, b, c, d) := t
  ![(b : ℤ) + 4 * (c : ℤ) + 16 * (d : ℤ),
    if a = 0 then 1 else 0, if a = 1 then 1 else 0, if a = 2 then 1 else 0, if a = 3 then 1 else 0,
    if b = 0 then 1 else 0, if b = 2 then 1 else 0, if b = 3 then 1 else 0,
    if c = 0 then 1 else 0, if c = 1 then 1 else 0, if c = 2 then 1 else 0, if c = 3 then 1 else 0,
    if d = 0 then 1 else 0, if d = 1 then 1 else 0, if d = 2 then 1 else 0, if d = 3 then 1 else 0]
private lemma glynnCoordInt_perm_three_eq (σ : Equiv.Perm (Fin 3)) :
    glynnCoordInt 3 (flattenMatrixIntEquiv 3 (σ.permMatrix ℤ)) =
      tupleCoordVec3 (σ 0, σ 1, σ 2) := by
  ext k; rw [glynnCoordInt_permMatrix]; fin_cases k
  · simp [Fin.sum_univ_three, glynnMatrixInt_apply, tupleCoordVec3]; ring
  all_goals (simp only [tupleCoordVec3, Fin.isValue]; rfl)
private lemma glynnCoordInt_perm_four_eq (σ : Equiv.Perm (Fin 4)) :
    glynnCoordInt 4 (flattenMatrixIntEquiv 4 (σ.permMatrix ℤ)) =
      tupleCoordVec4 (σ 0, σ 1, σ 2, σ 3) := by
  ext k; rw [glynnCoordInt_permMatrix]; fin_cases k
  · simp [Fin.sum_univ_four, glynnMatrixInt_apply, tupleCoordVec4]; ring
  all_goals (simp only [tupleCoordVec4, Fin.isValue]; rfl)
private lemma mem_allPermTuples3_iff (t : Fin 3 × Fin 3 × Fin 3) :
    t ∈ allPermTuples3 ↔ ∃ σ : Equiv.Perm (Fin 3), (σ 0, σ 1, σ 2) = t := by
  refine ⟨?_, ?_⟩
  · rcases t with ⟨a, b, c⟩; intro ht
    simp only [allPermTuples3, List.mem_flatMap, List.mem_filter, List.mem_map,
      decide_eq_true_eq, Prod.mk.injEq] at ht
    obtain ⟨a', _, b', ⟨_, hba⟩, c', ⟨_, hca, hcb⟩, rfl, rfl, rfl⟩ := ht
    have hinj : Function.Injective ![a', b', c'] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    exact ⟨Equiv.ofBijective ![a', b', c'] (Finite.injective_iff_bijective.mp hinj), rfl⟩
  · rintro ⟨σ, rfl⟩
    simp only [allPermTuples3, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨σ 0, List.mem_finRange _, σ 1, ⟨List.mem_finRange _, σ.injective.ne (by decide)⟩,
      σ 2, ⟨List.mem_finRange _, σ.injective.ne (by decide), σ.injective.ne (by decide)⟩, rfl⟩
private lemma mem_allPermTuples4_iff (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    t ∈ allPermTuples4 ↔ ∃ σ : Equiv.Perm (Fin 4), (σ 0, σ 1, σ 2, σ 3) = t := by
  refine ⟨?_, ?_⟩
  · rcases t with ⟨a, b, c, d⟩; intro ht
    simp only [allPermTuples4, List.mem_flatMap, List.mem_filter, List.mem_map,
      decide_eq_true_eq, Prod.mk.injEq] at ht
    obtain ⟨a', _, b', ⟨_, hba⟩, c', ⟨_, hca, hcb⟩, d', ⟨_, hda, hdb, hdc⟩,
      rfl, rfl, rfl, rfl⟩ := ht
    have hinj : Function.Injective ![a', b', c', d'] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    exact ⟨Equiv.ofBijective ![a', b', c', d'] (Finite.injective_iff_bijective.mp hinj), rfl⟩
  · rintro ⟨σ, rfl⟩
    simp only [allPermTuples4, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨σ 0, List.mem_finRange _, σ 1, ⟨List.mem_finRange _, σ.injective.ne (by decide)⟩,
      σ 2, ⟨List.mem_finRange _, σ.injective.ne (by decide), σ.injective.ne (by decide)⟩,
      σ 3, ⟨List.mem_finRange _, σ.injective.ne (by decide), σ.injective.ne (by decide),
        σ.injective.ne (by decide)⟩, rfl⟩
/-- Integer coordinates of $3 \times 3$ permutation matrices in `glynnBasisVec 3` equal
`fig3VerticesB3`. -/
theorem image_permMatrix_glynnCoordInt_three : Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦
    glynnCoordInt 3 (flattenMatrixIntEquiv 3 (σ.permMatrix ℤ))) = fig3VerticesB3 := by
  have hdec : (allPermTuples3.map tupleCoordVec3).toFinset = fig3VerticesB3 := by decide
  rw [← hdec]; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map, mem_allPermTuples3_iff]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨_, ⟨σ, rfl⟩, h ▸ (glynnCoordInt_perm_three_eq σ).symm⟩,
    fun ⟨_, ⟨σ, rfl⟩, h⟩ ↦ ⟨σ, (glynnCoordInt_perm_three_eq σ).trans h⟩⟩
/-- Integer coordinates of $4 \times 4$ permutation matrices in `glynnBasisVec 4` equal
`fig3VerticesB4`. -/
theorem image_permMatrix_glynnCoordInt_four : Finset.univ.image (fun σ : Equiv.Perm (Fin 4) ↦
    glynnCoordInt 4 (flattenMatrixIntEquiv 4 (σ.permMatrix ℤ))) = fig3VerticesB4 := by
  have hdec : (allPermTuples4.map tupleCoordVec4).toFinset = fig3VerticesB4 := by decide
  rw [← hdec]; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map, mem_allPermTuples4_iff]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨_, ⟨σ, rfl⟩, h ▸ (glynnCoordInt_perm_four_eq σ).symm⟩,
    fun ⟨_, ⟨σ, rfl⟩, h⟩ ↦ ⟨σ, (glynnCoordInt_perm_four_eq σ).trans h⟩⟩
/-- The extreme points of `glynnSliceBirkhoff 3` are the integer casts of `fig3VerticesB3`. -/
theorem extremePoints_glynnSliceBirkhoff_three : (glynnSliceBirkhoff 3).extremePoints ℝ =
    LatticePolytope.intCast '' (fig3VerticesB3 : Set (Fin 9 → ℤ)) := by
  rw [extremePoints_glynnSliceBirkhoff, image_permMatrix_glynnCoordInt_three]
/-- Convex-hull vertex representation of `glynnSliceBirkhoff 3`. -/
theorem glynnSliceBirkhoff_three_eq_convexHull : glynnSliceBirkhoff 3 =
    convexHull ℝ (LatticePolytope.intCast '' (fig3VerticesB3 : Set (Fin 9 → ℤ))) := by
  rw [(glynnSliceBirkhoff_isPolytope 3).convexHull_extremePoints,
    extremePoints_glynnSliceBirkhoff_three]
/-- The extreme points of `glynnSliceBirkhoff 4` are the integer casts of `fig3VerticesB4`. -/
theorem extremePoints_glynnSliceBirkhoff_four : (glynnSliceBirkhoff 4).extremePoints ℝ =
    LatticePolytope.intCast '' (fig3VerticesB4 : Set (Fin 16 → ℤ)) := by
  rw [extremePoints_glynnSliceBirkhoff, image_permMatrix_glynnCoordInt_four]
/-- Convex-hull vertex representation of `glynnSliceBirkhoff 4`. -/
theorem glynnSliceBirkhoff_four_eq_convexHull : glynnSliceBirkhoff 4 =
    convexHull ℝ (LatticePolytope.intCast '' (fig3VerticesB4 : Set (Fin 16 → ℤ))) := by
  rw [(glynnSliceBirkhoff_isPolytope 4).convexHull_extremePoints,
    extremePoints_glynnSliceBirkhoff_four]
end Figure3

end Papers.arxiv_1509_07597
