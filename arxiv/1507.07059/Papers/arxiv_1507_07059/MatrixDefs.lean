module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lihua You, Yujie Shu, Pingzhi Yuan, "Sharp upper and lower bounds for the spectral radius of a
nonnegative irreducible matrix and its applications", arXiv:1507.07059 (v1),
https://arxiv.org/abs/1507.07059. Original paper copyright (c) 2015 Lihua You, Yujie Shu,
Pingzhi Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix Invariants, Spectral-Radius Bridges, and Row-Sum Bounds

This module establishes the foundational definitions, irreducibility and spectral-radius bridges,
and Horn–Johnson row-sum bounds (`\label{lem23}`) of Section 2 of Lihua You, Yujie Shu, and
Pingzhi Yuan, *Sharp upper and lower bounds for the spectral radius of a nonnegative irreducible
matrix and its applications* (`arXiv:1507.07059v1`), reusing `Matrix.rowSum` from
`PaperLib.Combinatorics.GaleRyser.Basic` and `Matrix.realSpectralRadius` from
`PaperLib.Combinatorics.SpectralGraph.SpectralRadius`.

## Main declarations

- **Matrix invariants and bipartite predicates**:
  `Papers.arxiv_1507_07059.HasBipartiteSupport`,
  `Papers.arxiv_1507_07059.secondRowSum`,
  `Papers.arxiv_1507_07059.diagShiftPairBound`,
  `Papers.arxiv_1507_07059.nonzeroEntryPairs`,
  `Papers.arxiv_1507_07059.offDiagPairs`,
  `Papers.arxiv_1507_07059.HasBipartiteDiagBalance`.
- **Irreducibility and spectral-radius bridges**:
  `Papers.arxiv_1507_07059.isIrreducible_add_diagonal_nonneg`,
  `Papers.arxiv_1507_07059.exists_pos_out_of_isIrreducible`,
  `Papers.arxiv_1507_07059.nontrivial_of_isIrreducible_of_diag_zero`,
  `Papers.arxiv_1507_07059.realSpectralRadius_eq_perronRoot`,
  `Papers.arxiv_1507_07059.realSpectralRadius_conj_diagonal`,
  `Papers.arxiv_1507_07059.isIrreducible_conj_diagonal`,
  `Papers.arxiv_1507_07059.rowSum_pos_of_isIrreducible`,
  `Papers.arxiv_1507_07059.secondRowSum_pos_of_isIrreducible`,
  `Papers.arxiv_1507_07059.nonzeroEntryPairs_nonempty_of_isIrreducible`.
- **Row-sum bounds and equality characterizations**:
  `Papers.arxiv_1507_07059.min_rowSum_le_realSpectralRadius`,
  `Papers.arxiv_1507_07059.realSpectralRadius_le_max_rowSum`,
  `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSum_iff`,
  `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSum_iff`.

## Source correspondence

- `main.tex` (`arXiv:1507.07059v1`, Section 2):
  - `\label{lem23}`: `Papers.arxiv_1507_07059.min_rowSum_le_realSpectralRadius`,
    `Papers.arxiv_1507_07059.realSpectralRadius_le_max_rowSum`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSum_iff`,
    `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSum_iff`.
-/

public section

namespace Papers.arxiv_1507_07059

open Matrix
open scoped Matrix NNReal ENNReal

section BipartiteSupportDefs

variable {V : Type*}

/-- A matrix `A` has bipartite off-diagonal support with respect to a nonempty bipartition
`(U, W)` of `V` if `U` and `W` partition `Set.univ` into nonempty disjoint subsets and every
nonzero entry of `A` joins a vertex of `U` to a vertex of `W` or vice versa. -/
@[expose]
def HasBipartiteSupport (A : Matrix V V ℝ) (U W : Set V) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
    ∀ i j, A i j ≠ 0 → (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ U)

/-- Definitional unfolding of `HasBipartiteSupport`. -/
lemma hasBipartiteSupport_def (A : Matrix V V ℝ) (U W : Set V) :
    HasBipartiteSupport A U W ↔
      U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧ U ∪ W = Set.univ ∧
        ∀ i j, A i j ≠ 0 → (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ U) := Iff.rfl

/-- Symmetry of `HasBipartiteSupport` upon swapping `U` and `W`. -/
theorem HasBipartiteSupport.symm {A : Matrix V V ℝ} {U W : Set V}
    (h : HasBipartiteSupport A U W) : HasBipartiteSupport A W U :=
  ⟨h.2.1, h.1, h.2.2.1.symm, Set.union_comm U W ▸ h.2.2.2.1,
    fun i j hij ↦ (h.2.2.2.2 i j hij).symm⟩

end BipartiteSupportDefs

section BasicDefs

variable {V : Type*} [Fintype V]

/-- The `i`-th second row sum `s_i = ∑ j, A i j * A.rowSum j` of a square real matrix `A`. -/
def secondRowSum (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j : V, A i j * A.rowSum j

/-- Definitional unfolding of `secondRowSum`. -/
lemma secondRowSum_def (A : Matrix V V ℝ) (i : V) :
    secondRowSum A i = ∑ j : V, A i j * A.rowSum j := by rfl

/-- The pairwise spectral bound function
`f(i, j) = (t i + t j + √((t i - t j)² + 4 (s_i s_j) / (r_i r_j))) / 2` associated to a matrix
`A` and diagonal shift `t : V → ℝ`. -/
noncomputable def diagShiftPairBound (A : Matrix V V ℝ) (t : V → ℝ) (i j : V) : ℝ :=
  (t i + t j + Real.sqrt ((t i - t j) ^ 2 +
    4 * (secondRowSum A i * secondRowSum A j) / (A.rowSum i * A.rowSum j))) / 2

/-- Definitional unfolding of `diagShiftPairBound`. -/
lemma diagShiftPairBound_def (A : Matrix V V ℝ) (t : V → ℝ) (i j : V) :
    diagShiftPairBound A t i j =
      (t i + t j + Real.sqrt ((t i - t j) ^ 2 +
        4 * (secondRowSum A i * secondRowSum A j) / (A.rowSum i * A.rowSum j))) / 2 := by rfl

/-- `diagShiftPairBound` is symmetric in the vertex pair `(i, j)`. -/
theorem diagShiftPairBound_comm (A : Matrix V V ℝ) (t : V → ℝ) (i j : V) :
    diagShiftPairBound A t i j = diagShiftPairBound A t j i := by
  simp only [diagShiftPairBound_def]
  have h1 : t i + t j = t j + t i := add_comm _ _
  have h2 : (t i - t j) ^ 2 = (t j - t i) ^ 2 := by ring
  have h3 : secondRowSum A i * secondRowSum A j = secondRowSum A j * secondRowSum A i :=
    mul_comm _ _
  have h4 : A.rowSum i * A.rowSum j = A.rowSum j * A.rowSum i := mul_comm _ _
  rw [h1, h2, h3, h4]

/-- The finset of index pairs `(i, j)` where `A i j ≠ 0`. -/
noncomputable def nonzeroEntryPairs (A : Matrix V V ℝ) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ A p.1 p.2 ≠ 0

/-- Definitional unfolding of `nonzeroEntryPairs`. -/
lemma nonzeroEntryPairs_def (A : Matrix V V ℝ)
    [DecidablePred fun p : V × V ↦ A p.1 p.2 ≠ 0] :
    nonzeroEntryPairs A = Finset.univ.filter fun p : V × V ↦ A p.1 p.2 ≠ 0 := by
  classical
  unfold nonzeroEntryPairs
  congr 1

/-- Membership characterization of `nonzeroEntryPairs`. -/
@[simp, grind =]
theorem mem_nonzeroEntryPairs {A : Matrix V V ℝ} {p : V × V} :
    p ∈ nonzeroEntryPairs A ↔ A p.1 p.2 ≠ 0 := by
  classical simp [nonzeroEntryPairs]

/-- Bipartite diagonal-shift balance condition for `B = A + diagonal t`: there exist a bipartite
support partition `(U, W)` of `A`, a positive scaling parameter `l > 0`, and a common constant `m`
such that `t i + l * s_i / r_i = m` for `i ∈ U` and `t j + s_j / (l * r_j) = m` for `j ∈ W`. -/
@[expose]
def HasBipartiteDiagBalance (A : Matrix V V ℝ) (t : V → ℝ) (U W : Set V) (l : ℝ) : Prop :=
  HasBipartiteSupport A U W ∧ 0 < l ∧
    ∃ m : ℝ, (∀ i ∈ U, t i + l * secondRowSum A i / A.rowSum i = m) ∧
      (∀ j ∈ W, t j + secondRowSum A j / (l * A.rowSum j) = m)

/-- Definitional unfolding of `HasBipartiteDiagBalance`. -/
lemma hasBipartiteDiagBalance_def (A : Matrix V V ℝ) (t : V → ℝ) (U W : Set V) (l : ℝ) :
    HasBipartiteDiagBalance A t U W l ↔
      HasBipartiteSupport A U W ∧ 0 < l ∧
        ∃ m : ℝ, (∀ i ∈ U, t i + l * secondRowSum A i / A.rowSum i = m) ∧
          (∀ j ∈ W, t j + secondRowSum A j / (l * A.rowSum j) = m) := Iff.rfl

/-- Swapping the bipartition `(U, W)` replaces the scaling parameter `l` by `l⁻¹`. -/
theorem HasBipartiteDiagBalance.swap {A : Matrix V V ℝ} {t : V → ℝ} {U W : Set V} {l : ℝ}
    (h : HasBipartiteDiagBalance A t U W l) :
    HasBipartiteDiagBalance A t W U l⁻¹ := by
  rcases h with ⟨hsup, hl, m, hU, hW⟩
  refine ⟨hsup.symm, inv_pos.mpr hl, m, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have := hW j hj
    convert this using 2
    field_simp [hl.ne']
  · have := hU i hi
    convert this using 2
    field_simp [hl.ne']

end BasicDefs

section OffDiagPairs

/-- The finset of ordered pairs of distinct vertices `(i, j)` with `i ≠ j`. -/
noncomputable def offDiagPairs (V : Type*) [Fintype V] : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2

/-- Membership characterization of `offDiagPairs`. -/
@[simp, grind =]
theorem mem_offDiagPairs {V : Type*} [Fintype V] {p : V × V} :
    p ∈ offDiagPairs V ↔ p.1 ≠ p.2 := by
  classical simp [offDiagPairs]

/-- On a nontrivial finite type, `offDiagPairs V` is nonempty. -/
theorem offDiagPairs_nonempty {V : Type*} [Fintype V] [Nontrivial V] :
    (offDiagPairs V).Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨(u, v), mem_offDiagPairs.mpr huv⟩

end OffDiagPairs

section IrreducibleHelpers

variable {V : Type*}

private noncomputable def liftQuiverPath {A B : Matrix V V ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j)
    {u v : V} (q : @Quiver.Path V A.toQuiver u v) : @Quiver.Path V B.toQuiver u v := by
  let _ : Quiver V := A.toQuiver
  induction q with
  | nil => exact @Quiver.Path.nil V B.toQuiver _
  | @cons b c _ e ih =>
    exact @Quiver.Path.cons V B.toQuiver _ _ _ ih (PLift.up (hpos b c e.down))

private lemma liftQuiverPath_length {A B : Matrix V V ℝ} (hpos : ∀ i j, 0 < A i j → 0 < B i j)
    {u v : V} (q : @Quiver.Path V A.toQuiver u v) :
    @Quiver.Path.length V B.toQuiver _ _ (liftQuiverPath hpos q) =
      @Quiver.Path.length V A.toQuiver _ _ q := by
  let _ : Quiver V := A.toQuiver
  induction q with
  | nil => rfl
  | @cons b c q' e ih =>
    change @Quiver.Path.length V B.toQuiver _ _
      (@Quiver.Path.cons V B.toQuiver _ _ _ (liftQuiverPath hpos q') (PLift.up (hpos b c e.down))) =
      @Quiver.Path.length V A.toQuiver _ _ (q'.cons e)
    rw [@Quiver.Path.length_cons V B.toQuiver, @Quiver.Path.length_cons V A.toQuiver, ih]

/-- If `A` is irreducible and `t ≥ 0`, then `A + diagonal t` is irreducible. -/
theorem isIrreducible_add_diagonal_nonneg [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {t : V → ℝ} (ht : ∀ i, 0 ≤ t i) :
    (A + diagonal t).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ (A + diagonal t) i j := fun i j ↦ by
    by_cases h : i = j
    · subst h; simpa using add_nonneg (hA.nonneg i i) (ht i)
    · simpa [h] using hA.nonneg i j
  have hpos : ∀ i j, 0 < A i j → 0 < (A + diagonal t) i j := fun i j hij ↦ by
    by_cases h : i = j
    · subst h; simpa using add_pos_of_pos_of_nonneg hij (ht i)
    · simpa [h] using hij
  refine ⟨hnn, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  exact ⟨liftQuiverPath hpos p, by rw [liftQuiverPath_length]; exact hp⟩

/-- In an irreducible matrix `A`, every vertex has an outgoing strictly positive entry. -/
theorem exists_pos_out_of_isIrreducible {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i : V) :
    ∃ j : V, 0 < A i j := by
  let _ : Quiver V := A.toQuiver
  obtain ⟨p, hp⟩ := hA.connected i i
  have haux : ∀ {u v : V} (q : Quiver.Path u v), 0 < q.length → ∃ j, 0 < A u j := by
    intro u v q
    induction q with
    | nil => intro h; simp at h
    | @cons b c q' e ih =>
      intro _
      cases q' with
      | nil => exact ⟨c, e.down⟩
      | cons q'' e' => exact ih (by simp)
  exact haux p hp

/-- An irreducible matrix with zero diagonal on a nonempty type forces `Nontrivial V`. -/
theorem nontrivial_of_isIrreducible_of_diag_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (hdiag : ∀ i, A i i = 0) : Nontrivial V := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
  refine ⟨⟨i, j, ?_⟩⟩
  rintro rfl
  simp [hdiag i] at hij

end IrreducibleHelpers

section SpectralRadiusBridges

variable {V : Type*} [Fintype V]

/-- `Matrix.realSpectralRadius` coincides with `Matrix.perronRoot`. -/
theorem realSpectralRadius_eq_perronRoot (A : Matrix V V ℝ) :
    A.realSpectralRadius = A.perronRoot := by
  rw [realSpectralRadius_def, perronRoot_def]
  rfl

/-- Diagonal similarity with a strictly positive diagonal vector preserves `realSpectralRadius`. -/
theorem realSpectralRadius_conj_diagonal [DecidableEq V] {A : Matrix V V ℝ} {d : V → ℝ}
    (hd : ∀ i, 0 < d i) :
    (diagonal (fun i ↦ (d i)⁻¹) * A * diagonal d).realSpectralRadius = A.realSpectralRadius := by
  let D : Matrix V V ℂ := diagonal fun i ↦ (d i : ℂ)
  let Dinv : Matrix V V ℂ := diagonal fun i ↦ ((d i)⁻¹ : ℂ)
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')]
    · simp [h]
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')]
    · simp [h]
  let u : (Matrix V V ℂ)ˣ := ⟨Dinv, D, hDinvD, hDDinv⟩
  have hmap :
      ((diagonal (fun i ↦ (d i)⁻¹) * A * diagonal d).map Complex.ofRealHom : Matrix V V ℂ) =
        (u : Matrix V V ℂ) * (A.map Complex.ofRealHom : Matrix V V ℂ) *
          ((u⁻¹ : (Matrix V V ℂ)ˣ) : Matrix V V ℂ) := by
    ext i j
    change ((((diagonal (fun k ↦ (d k)⁻¹) * A * diagonal d) i j : ℝ) : ℂ)) =
      (Dinv * (A.map Complex.ofRealHom : Matrix V V ℂ) * D) i j
    simp [Matrix.mul_apply, diagonal_apply, D, Dinv]
  have hspec :
      spectrum ℂ ((u : Matrix V V ℂ) * (A.map Complex.ofRealHom : Matrix V V ℂ) *
          ((u⁻¹ : (Matrix V V ℂ)ˣ) : Matrix V V ℂ)) =
        spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) := by
    ext z
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hconj :
        z • (1 : Matrix V V ℂ) -
            (u : Matrix V V ℂ) * (A.map Complex.ofRealHom : Matrix V V ℂ) *
              ((u⁻¹ : (Matrix V V ℂ)ˣ) : Matrix V V ℂ) =
          (u : Matrix V V ℂ) * (z • (1 : Matrix V V ℂ) - A.map Complex.ofRealHom) *
            ((u⁻¹ : (Matrix V V ℂ)ˣ) : Matrix V V ℂ) := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]
    rw [hconj, IsUnit.mul_iff, IsUnit.mul_iff]
    simp [Units.isUnit]
  rw [realSpectralRadius_def, realSpectralRadius_def, hmap, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- Diagonal similarity with a strictly positive diagonal vector preserves irreducibility. -/
theorem isIrreducible_conj_diagonal [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal (fun i ↦ (d i)⁻¹) * A * diagonal d).IsIrreducible := by
  have hentry : ∀ i j, (diagonal (fun k ↦ (d k)⁻¹) * A * diagonal d) i j =
      (d i)⁻¹ * A i j * d j := fun i j ↦ by
    simp [Matrix.mul_apply, diagonal_apply]
  have hnn : ∀ i j, 0 ≤ (diagonal (fun k ↦ (d k)⁻¹) * A * diagonal d) i j := fun i j ↦ by
    rw [hentry]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd i).le) (hA.nonneg i j)) (hd j).le
  have hpos : ∀ i j, 0 < A i j → 0 < (diagonal (fun k ↦ (d k)⁻¹) * A * diagonal d) i j :=
    fun i j hij ↦ by
      rw [hentry]
      exact mul_pos (mul_pos (inv_pos.mpr (hd i)) hij) (hd j)
  refine ⟨hnn, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  exact ⟨liftQuiverPath hpos p, by rw [liftQuiverPath_length]; exact hp⟩

/-- Every row sum of an irreducible matrix on a nonempty finite type is strictly positive. -/
theorem rowSum_pos_of_isIrreducible {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    (i : V) : 0 < A.rowSum i := by
  obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
  exact Finset.sum_pos' (fun k _ ↦ hA.nonneg i k) ⟨j, Finset.mem_univ j, hij⟩

/-- Every second row sum of an irreducible matrix on a nonempty finite type is strictly positive. -/
theorem secondRowSum_pos_of_isIrreducible {A : Matrix V V ℝ} (hA : A.IsIrreducible)
    (i : V) : 0 < secondRowSum A i := by
  obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hA.nonneg i k) (rowSum_pos_of_isIrreducible hA k).le)
    ⟨j, Finset.mem_univ j, mul_pos hij (rowSum_pos_of_isIrreducible hA j)⟩

/-- For an irreducible matrix on a nonempty finite type, `nonzeroEntryPairs A` is nonempty. -/
theorem nonzeroEntryPairs_nonempty_of_isIrreducible [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) : (nonzeroEntryPairs A).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨j, hij⟩ := exists_pos_out_of_isIrreducible hA i
  exact ⟨(i, j), mem_nonzeroEntryPairs.mpr hij.ne'⟩

end SpectralRadiusBridges

/-! ### Row-sum bounds for nonnegative and irreducible matrices -/

section RowSumBounds

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Lower row-sum bound** (Horn–Johnson): for any entrywise nonnegative real square matrix `A` on
a nonempty finite type, `min_i r_i ≤ ρ(A)`. -/
theorem min_rowSum_le_realSpectralRadius {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Finset.univ.inf' Finset.univ_nonempty A.rowSum ≤ A.realSpectralRadius := by
  rw [realSpectralRadius_eq_perronRoot]
  have hnn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty A.rowSum := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.sum_nonneg fun j _ ↦ hA i j
  exact le_perronRoot_of_le_rowSum hA hnn fun i ↦
    Finset.inf'_le A.rowSum (Finset.mem_univ i)

/-- **Upper row-sum bound** (Horn–Johnson): for any entrywise nonnegative real square matrix `A` on
a nonempty finite type, `ρ(A) ≤ max_i r_i`. -/
theorem realSpectralRadius_le_max_rowSum {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.realSpectralRadius ≤ Finset.univ.sup' Finset.univ_nonempty A.rowSum := by
  obtain ⟨r, hr, hρ, v, hv_nn, hv_ne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hrho : A.realSpectralRadius = r := by
    rw [realSpectralRadius_def]
    change (spectralRadius ℂ (A.map Complex.ofReal)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr]
  rw [hrho]
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hvp_pos : 0 < v p := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le ((hv_nn j).lt_of_ne' hj) (hp_max j (Finset.mem_univ j))
  have hmul : r * v p ≤ A.rowSum p * v p := by
    have hrow := congrFun hAv p
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow, rowSum_apply, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hp_max j (Finset.mem_univ j)) (hA p j)
  exact (le_of_mul_le_mul_right hmul hvp_pos).trans
    (Finset.le_sup' A.rowSum (Finset.mem_univ p))

/-- For an irreducible nonnegative real matrix `A`, `ρ(A) = max_i r_i` if and only if all row sums
of `A` are equal. -/
theorem realSpectralRadius_eq_max_rowSum_iff {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) :
    A.realSpectralRadius = Finset.univ.sup' Finset.univ_nonempty A.rowSum ↔
      ∀ i j : V, A.rowSum i = A.rowSum j := by
  constructor
  · intro heq
    obtain ⟨r, _, v, hv_pos, hAv⟩ := hA.exists_mulVec_eq_smul
    have hrho : A.realSpectralRadius = r :=
      realSpectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv_pos hAv
    set M := Finset.univ.sup' Finset.univ_nonempty A.rowSum
    have hrM : r = M := hrho.symm.trans heq
    have hle : A *ᵥ (fun _ ↦ (1 : ℝ)) ≤ r • (fun _ ↦ (1 : ℝ)) := by
      intro i
      simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, hrM]
      exact Finset.le_sup' A.rowSum (Finset.mem_univ i)
    have hsub : r • (fun _ : V ↦ (-1 : ℝ)) ≤ A *ᵥ (fun _ : V ↦ (-1 : ℝ)) := by
      intro i
      have hi := hle i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_neg, mul_one,
        Finset.sum_neg_distrib] at hi ⊢
      linarith
    have hneg_eq := hA.mulVec_eq_smul_of_smul_le_mulVec hv_pos hAv hsub
    have hrow_eq : ∀ i, A.rowSum i = r := fun i ↦ by
      have hi := congrFun hneg_eq i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_neg, mul_one,
        Finset.sum_neg_distrib] at hi
      rw [rowSum_apply]
      linarith
    intro i j
    rw [hrow_eq i, hrow_eq j]
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hsup : Finset.univ.sup' Finset.univ_nonempty A.rowSum = A.rowSum i₀ := by
      refine le_antisymm ?_ (Finset.le_sup' A.rowSum (Finset.mem_univ i₀))
      rw [Finset.sup'_le_iff]
      intro i _
      exact (hconst i i₀).le
    have hinf : Finset.univ.inf' Finset.univ_nonempty A.rowSum = A.rowSum i₀ := by
      refine le_antisymm (Finset.inf'_le A.rowSum (Finset.mem_univ i₀)) ?_
      rw [Finset.le_inf'_iff]
      intro i _
      exact (hconst i₀ i).le
    have h1 := min_rowSum_le_realSpectralRadius hA.nonneg
    have h2 := realSpectralRadius_le_max_rowSum hA.nonneg
    linarith

/-- For an irreducible nonnegative real matrix `A`, `ρ(A) = min_i r_i` if and only if all row sums
of `A` are equal. -/
theorem realSpectralRadius_eq_min_rowSum_iff {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) :
    A.realSpectralRadius = Finset.univ.inf' Finset.univ_nonempty A.rowSum ↔
      ∀ i j : V, A.rowSum i = A.rowSum j := by
  constructor
  · intro heq
    obtain ⟨r, _, v, hv_pos, hAv⟩ := hA.exists_mulVec_eq_smul
    have hrho : A.realSpectralRadius = r :=
      realSpectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv_pos hAv
    set m := Finset.univ.inf' Finset.univ_nonempty A.rowSum
    have hrm : r = m := hrho.symm.trans heq
    have hsub : r • (fun _ : V ↦ (1 : ℝ)) ≤ A *ᵥ (fun _ : V ↦ (1 : ℝ)) := by
      intro i
      simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, hrm]
      exact Finset.inf'_le A.rowSum (Finset.mem_univ i)
    have heq_vec := hA.mulVec_eq_smul_of_smul_le_mulVec hv_pos hAv hsub
    have hrow_eq : ∀ i, A.rowSum i = r := fun i ↦ by
      have hi := congrFun heq_vec i
      simpa [rowSum_apply, mulVec, dotProduct] using hi
    intro i j
    rw [hrow_eq i, hrow_eq j]
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hsup : Finset.univ.sup' Finset.univ_nonempty A.rowSum = A.rowSum i₀ := by
      refine le_antisymm ?_ (Finset.le_sup' A.rowSum (Finset.mem_univ i₀))
      rw [Finset.sup'_le_iff]
      intro i _
      exact (hconst i i₀).le
    have hinf : Finset.univ.inf' Finset.univ_nonempty A.rowSum = A.rowSum i₀ := by
      refine le_antisymm (Finset.inf'_le A.rowSum (Finset.mem_univ i₀)) ?_
      rw [Finset.le_inf'_iff]
      intro i _
      exact (hconst i₀ i).le
    have h1 := min_rowSum_le_realSpectralRadius hA.nonneg
    have h2 := realSpectralRadius_le_max_rowSum hA.nonneg
    linarith

end RowSumBounds

end Papers.arxiv_1507_07059
