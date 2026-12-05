module

public import PaperLib.Combinatorics.Digraph.CycleExtremal
public import PaperLib.Combinatorics.Hypergraph.SpectralDigraph
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeaklyIrreducible
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Preliminaries on Weakly Irreducible Tensors, Extremal Circuits, and Spectral Hypergraphs

Formalization of Section 1 (Definition 1.1) and Section 2 (Lemmas 2.1, 2.2, 2.3, and 2.4) of
Lizhu Sun, Baodong Zheng, Yimin Wei, and Changjiang Bu, *Characterizations of the spectral radius
of nonnegative weakly irreducible tensors via digraph* (`arXiv:1507.07460v1`, `CC0 1.0`,
`main.tex`).

## Main declarations

- `Papers.arxiv_1507_07460.isWeaklyIrreducible_iff_digraph_isStronglyConnected`,
  `Papers.arxiv_1507_07460.forall_outNeighborSet_digraph_nonempty_of_isWeaklyIrreducible`,
  `Papers.arxiv_1507_07460.ne_zero_of_egirth_digraph_ne_top`:
  equivalence between weak irreducibility and strong connectivity of `A.digraph` for nonnegative
  order-`m` (`2 ≤ m`) hypermatrices, out-neighborhood nonemptiness, and nonvanishing from finite
  digirth.
- `Papers.arxiv_1507_07460.exists_extremal_outNeighbor_circuits_digraph`:
  Brualdi's extremal out-neighbor circuits on `A.digraph` for any real vertex labeling `f : V → ℝ`.
- `Papers.arxiv_1507_07460.perronFrobenius_weaklyIrreducible`:
  Friedland–Gaubert–Han Perron–Frobenius theorem for nonnegative weakly irreducible hypermatrices.
- `Papers.arxiv_1507_07460.diag_ne_zero_of_isDiag_of_isUnit`,
  `Papers.arxiv_1507_07460.diagSim_matrix_entry`,
  `Papers.arxiv_1507_07460.diagSim_matrix_same_spectrum`,
  `Papers.arxiv_1507_07460.digraph_diagSim_matrix`,
  `Papers.arxiv_1507_07460.isWeaklyIrreducible_diagSim_matrix_iff`:
  Shao's diagonal similarity via invertible diagonal matrices `D : Matrix V V ℝ`, preserving real
  and complex spectra, spectral radius, associated digraph, and weak irreducibility.
- `Papers.arxiv_1507_07460.isWeaklyIrreducible_adj_and_signlessLap_iff`:
  Pearson–Zhang weak-irreducibility equivalence for the adjacency and signless Laplacian tensors
  of a `k`-uniform (`2 ≤ k`) hypergraph.

## Source correspondence

- `main.tex` (`arXiv:1507.07460v1`, `CC0 1.0`):
  - Section 1, Definition 1.1 (`main.tex:73-75`):
    `Papers.arxiv_1507_07460.isWeaklyIrreducible_iff_digraph_isStronglyConnected`,
    `Papers.arxiv_1507_07460.forall_outNeighborSet_digraph_nonempty_of_isWeaklyIrreducible`,
    `Papers.arxiv_1507_07460.ne_zero_of_egirth_digraph_ne_top`.
  - Section 2, Lemma 2.1 (`main.tex:117-119`):
    `Papers.arxiv_1507_07460.exists_extremal_outNeighbor_circuits_digraph`.
  - Section 2, Lemma 2.2 (`main.tex:122-125`):
    `Papers.arxiv_1507_07460.perronFrobenius_weaklyIrreducible`.
  - Section 2, Lemma 2.3 (`main.tex:127-133`):
    `Papers.arxiv_1507_07460.diag_ne_zero_of_isDiag_of_isUnit`,
    `Papers.arxiv_1507_07460.diagSim_matrix_entry`,
    `Papers.arxiv_1507_07460.diagSim_matrix_same_spectrum`,
    `Papers.arxiv_1507_07460.digraph_diagSim_matrix`,
    `Papers.arxiv_1507_07460.isWeaklyIrreducible_diagSim_matrix_iff`.
  - Section 2, Lemma 2.4 (`main.tex:135-138`):
    `Papers.arxiv_1507_07460.isWeaklyIrreducible_adj_and_signlessLap_iff`.
-/

public section

namespace Papers.arxiv_1507_07460

section HypermatrixPreliminaries

open Hypermatrix

section WeakIrreducibilityDigraph

/-- For an entrywise nonnegative order-`m` (`2 ≤ m`) real hypermatrix `A`, weak irreducibility is
equivalent to strong connectivity of the associated digraph `A.digraph`. -/
theorem isWeaklyIrreducible_iff_digraph_isStronglyConnected {m : ℕ} {V : Type*} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    A.IsWeaklyIrreducible ↔ A.digraph.IsStronglyConnected :=
  (isStronglyConnected_digraph_iff_isWeaklyIrreducible hm hA).symm

/-- Every vertex of a nonnegative weakly irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` has
a nonempty out-neighborhood in `A.digraph`, provided either `Nontrivial V` or `A ≠ 0`. -/
theorem forall_outNeighborSet_digraph_nonempty_of_isWeaklyIrreducible {m : ℕ} {V : Type*}
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    (hne : Nontrivial V ∨ A ≠ 0) :
    ∀ v : V, (A.digraph.outNeighborSet v).Nonempty :=
  fun v ↦ hIrr.outNeighborSet_digraph_nonempty hm hA hne v

/-- If the associated digraph `A.digraph` of a real hypermatrix `A` has finite extended digirth
(`A.digraph.egirth ≠ ⊤`), then `A` is nonzero. -/
theorem ne_zero_of_egirth_digraph_ne_top {m : ℕ} {V : Type*} {A : Hypermatrix m V ℝ}
    (hfin : A.digraph.egirth ≠ ⊤) : A ≠ 0 := by
  obtain ⟨t, ht, γ, -⟩ := Digraph.exists_indexedCycle_length_eq_egirth hfin
  obtain ⟨m₀, hm₀_ne, -⟩ := (digraph_adj A _ _).mp (γ.adj_step ⟨0, ht⟩)
  intro hA0
  exact hm₀_ne (congrFun hA0 m₀)

end WeakIrreducibilityDigraph

section ExtremalCircuits

/-- **Brualdi's extremal out-neighbor circuits on `A.digraph`**: on a finite nonempty vertex type
`V`, if every vertex has nonempty out-neighborhood in `A.digraph`, then for any real vertex
labeling `f : V → ℝ` there exist positive-length directed circuits `γMax` and `γMin` whose
successive vertices maximize and minimize `f` on each out-neighborhood in `A.digraph`. -/
theorem exists_extremal_outNeighbor_circuits_digraph {m : ℕ} {V : Type*} [Finite V] [Nonempty V]
    {A : Hypermatrix m V ℝ} (hOut : ∀ v : V, (A.digraph.outNeighborSet v).Nonempty)
    (f : V → ℝ) :
    (∃ (k : ℕ) (_ : 1 ≤ k) (γMax : A.digraph.IndexedCycle k),
      ∀ j : Fin k, IsMaxOn f (A.digraph.outNeighborSet (γMax.vertex j))
        (γMax.vertex ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)) ∧
    (∃ (s : ℕ) (_ : 1 ≤ s) (γMin : A.digraph.IndexedCycle s),
      ∀ l : Fin s, IsMinOn f (A.digraph.outNeighborSet (γMin.vertex l))
        (γMin.vertex ⟨(l.val + 1) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩)) :=
  ⟨Digraph.exists_indexedCycle_isMaxOn_outNeighborSet hOut f,
    Digraph.exists_indexedCycle_isMinOn_outNeighborSet hOut f⟩

end ExtremalCircuits

section PerronFrobenius

/-- **Friedland–Gaubert–Han Perron–Frobenius theorem**: for any entrywise nonnegative weakly
irreducible order-`m` (`2 ≤ m`) real hypermatrix `A` on a finite nonempty index type `V`,
`A.spectralRadius` is a real eigenvalue of `A`, and there exists a strictly positive eigenvector
`x ∈ posOrthant V` corresponding to `A.spectralRadius` that is unique up to positive scalar
multiplication. -/
theorem perronFrobenius_weaklyIrreducible {m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    A.IsEigenvalue A.spectralRadius ∧
      ∃ x ∈ posOrthant V, A.IsEigenvector A.spectralRadius x ∧
        ∀ y ∈ posOrthant V, A.IsEigenvector A.spectralRadius y → ∃ c : ℝ, 0 < c ∧ y = c • x :=
  ⟨isEigenvalue_spectralRadius_of_isWeaklyIrreducible hm hA hIrr,
    perronEigenvector hm A,
    perronEigenvector_mem_posOrthant hm A,
    isEigenvector_perronEigenvector hm hA hIrr,
    fun _ hy_pos hy_eig ↦
      exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant
        hm hA hIrr hy_pos hy_eig⟩

end PerronFrobenius

section DiagonalSimilarity

/-- Every diagonal entry `D i i` of an invertible diagonal matrix `D : Matrix V V R` over a
nontrivial semiring `R` is nonzero. -/
theorem diag_ne_zero_of_isDiag_of_isUnit {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] [Nontrivial R] {D : Matrix V V R} (hDiag : D.IsDiag) (hUnit : IsUnit D)
    (i : V) : D i i ≠ 0 := by
  obtain ⟨u, hu⟩ := hUnit
  have hmul : (D * (↑u⁻¹ : Matrix V V R)) i i = 1 := by
    rw [← hu, Units.mul_inv]
    simp
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
  · exact left_ne_zero_of_mul_eq_one hmul
  · intro k _ hki
    rw [hDiag hki.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Entrywise formula for Shao's diagonal similarity `diagSim D.diag A` of an order-`m`
(`1 ≤ m`) real hypermatrix `A` by a matrix `D : Matrix V V ℝ`. -/
theorem diagSim_matrix_entry {m : ℕ} {V : Type*} (hm : 1 ≤ m) (D : Matrix V V ℝ)
    (A : Hypermatrix m V ℝ) (ι : Fin m → V) :
    diagSim D.diag A ι =
      (D (ι ⟨0, hm⟩) (ι ⟨0, hm⟩))⁻¹ ^ (m - 1) * A ι *
        ∏ j : Fin (m - 1), D (ι ⟨j.val + 1, by omega⟩) (ι ⟨j.val + 1, by omega⟩) := by
  simpa only [Matrix.diag_apply] using diagSim_apply_of_pos hm D.diag A ι

/-- **Shao's diagonal similarity spectrum invariance**: for any order `m : ℕ` and any invertible
diagonal matrix `D : Matrix V V ℝ`, `diagSim D.diag A` and `A` have identical real eigenvalues,
identical complex eigenvalues, and identical spectral radius. -/
theorem diagSim_matrix_same_spectrum {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hDiag : D.IsDiag) (hUnit : IsUnit D) (A : Hypermatrix m V ℝ) :
    (∀ μ : ℝ, (diagSim D.diag A).IsEigenvalue μ ↔ A.IsEigenvalue μ) ∧
      (∀ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex (diagSim D.diag A)) μ ↔
        IsEigenvalue (R := ℂ) (toComplex A) μ) ∧
      (diagSim D.diag A).spectralRadius = A.spectralRadius := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [diagSim_zero_order]
    exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, rfl⟩
  · have hd : ∀ i : V, D.diag i ≠ 0 := fun i ↦ by
      simpa only [Matrix.diag_apply] using diag_ne_zero_of_isDiag_of_isUnit hDiag hUnit i
    have hdC : ∀ i : V, (D.diag i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hd i)
    refine ⟨fun μ ↦ isEigenvalue_diagSim_iff hm hd A μ, fun μ ↦ ?_, spectralRadius_diagSim hm hd A⟩
    rw [toComplex_diagSim]
    exact isEigenvalue_diagSim_iff hm hdC (toComplex A) μ

/-- Diagonal similarity by an invertible diagonal matrix `D : Matrix V V ℝ` preserves the
associated digraph `A.digraph`. -/
theorem digraph_diagSim_matrix {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hDiag : D.IsDiag) (hUnit : IsUnit D) (A : Hypermatrix m V ℝ) :
    (diagSim D.diag A).digraph = A.digraph :=
  digraph_diagSim (fun i ↦ by
    simpa only [Matrix.diag_apply] using diag_ne_zero_of_isDiag_of_isUnit hDiag hUnit i) A

/-- Diagonal similarity of a nonnegative order-`m` (`2 ≤ m`) real hypermatrix `A` by an
invertible diagonal matrix `D : Matrix V V ℝ` with nonnegative diagonal entries preserves and
reflects weak irreducibility. -/
theorem isWeaklyIrreducible_diagSim_matrix_iff {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {D : Matrix V V ℝ} (hDiag : D.IsDiag) (hUnit : IsUnit D)
    (hD : ∀ i : V, 0 ≤ D i i) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    (diagSim D.diag A).IsWeaklyIrreducible ↔ A.IsWeaklyIrreducible := by
  have hpos : ∀ i : V, 0 < D.diag i := fun i ↦ by
    simpa only [Matrix.diag_apply] using
      lt_of_le_of_ne (hD i) (diag_ne_zero_of_isDiag_of_isUnit hDiag hUnit i).symm
  exact isWeaklyIrreducible_diagSim_iff hm hpos hA

end DiagonalSimilarity

end HypermatrixPreliminaries

section HypergraphPreliminaries

open Hypergraph

/-- **Pearson–Zhang weak irreducibility equivalence for hypergraph tensors**: for a `k`-uniform
(`2 ≤ k`) hypergraph `H` on a nonempty vertex type `V` with `V(H) = Set.univ`, both the
adjacency tensor `H.adjTensor k` and the signless Laplacian tensor `H.signlessLapTensor k` are
entrywise nonnegative, and each is weakly irreducible if and only if `H` is connected. -/
theorem isWeaklyIrreducible_adj_and_signlessLap_iff {V : Type*} [Nonempty V] {k : ℕ}
    (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) :
    ((H.adjTensor k).IsNonneg ∧ ((H.adjTensor k).IsWeaklyIrreducible ↔ H.IsConnected)) ∧
    ((H.signlessLapTensor k).IsNonneg ∧
      ((H.signlessLapTensor k).IsWeaklyIrreducible ↔ H.IsConnected)) :=
  ⟨⟨H.isNonneg_adjTensor k, H.isWeaklyIrreducible_adjTensor_iff hk hV hU⟩,
    ⟨H.isNonneg_signlessLapTensor k, H.isWeaklyIrreducible_signlessLapTensor_iff hk hV hU⟩⟩

end HypergraphPreliminaries

end Papers.arxiv_1507_07460
