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

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Signed Adjacency Spectra, Orthogonal Matrices, Switching Classes, and Regularity

This module formalizes under standard Lean axioms the foundational signed-graph spectral theory,
bipartite block and orthogonal/conference matrix definitions, switching-class enumeration, and
minimal-polynomial and regularity properties from F. Ramezani, *On the signed graphs with two
distinct eigenvalues* (`arXiv:1511.03511v5`, Sections 1 and 2.0):

1. **Signed adjacency matrices and `(0, ±1)` matrix correspondence** (`SignedAdjMatrix`):
   `signedAdjMatrix G s R`, `|signedAdjMatrix G s ℝ u v| = G.adjMatrix ℝ u v`, and the bijection
   with zero-diagonal symmetric `(0, ±1)` matrices (`IsZeroDiagSignedSymm`, `groundGraphOfMatrix`,
   `signatureOfMatrix`).
2. **Signed eigenvalues, spectrum, and two-eigenvalue predicate** (`SignedSpectrum`):
   `signedEigenvalues G s`, `signedSpectrum G s`, and `HasTwoDistinctSignedEigenvalues G s`.
3. **Bipartite block, orthogonal signed, and conference matrices** (`OrthogonalAndBlockMatrices`):
   `bipartiteBlockMatrix`, `IsOrthogonalSignedWith`, `IsOrthogonalSigned`,
   `IsOrthogonalSignedGraph`, `IsConferenceMatrix`, and Hadamard/conference bridges.
4. **Spectral polynomial identities and block roots** (`SpectralPolynomialIdentities`):
   `(bipartiteBlockMatrix C).charpoly.roots = replicate n (√α) + replicate n (-√α)` and squarefree
   minimal-polynomial and quadratic annihilating identities for symmetric matrices.
5. **Switching invariance, switching-class enumeration, and regularity** (`SwitchingAndRegularity`):
   `SimpleGraph.switchSet` conjugation, spectral switching invariance, `card_switchingClasses_eq`
   (`2 ^ (m + c - n) = 2 ^ G.cyclomaticNumber`, witnessed on `K_4`), and
   `HasTwoDistinctSignedEigenvalues.exists_isRegularOfDegree`.

## Main declarations

* `Papers.arxiv_1511_03511.signedAdjMatrix`, `Papers.arxiv_1511_03511.IsZeroDiagSignedSymm`,
  `Papers.arxiv_1511_03511.groundGraphOfMatrix`, `Papers.arxiv_1511_03511.signatureOfMatrix`,
  `Papers.arxiv_1511_03511.signedEigenvalues`, `Papers.arxiv_1511_03511.signedSpectrum`,
  `Papers.arxiv_1511_03511.HasTwoDistinctSignedEigenvalues`
* `Papers.arxiv_1511_03511.bipartiteBlockMatrix`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith`,
  `Papers.arxiv_1511_03511.IsOrthogonalSigned`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedGraph`,
  `Papers.arxiv_1511_03511.IsConferenceMatrix`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.roots_charpoly_bipartiteBlockMatrix`
* `Papers.arxiv_1511_03511.switchingSetoid`, `Papers.arxiv_1511_03511.card_switchingClasses_eq`,
  `Papers.arxiv_1511_03511.card_switchingClasses_eq_pow_cyclomaticNumber`,
  `Papers.arxiv_1511_03511.cast_card_switchingClasses_eq_zpow`,
  `Papers.arxiv_1511_03511.card_switchingClasses_completeGraph_fin_four`,
  `Papers.arxiv_1511_03511.minpoly_of_isSymm_spectrum_eq_pair`,
  `Papers.arxiv_1511_03511.HasTwoDistinctSignedEigenvalues.exists_isRegularOfDegree`

## Source correspondence

* Section 1 (`main.tex` lines 92–158): `signedAdjMatrix`, `abs_signedAdjMatrix_apply`,
  `IsZeroDiagSignedSymm`, `groundGraphOfMatrix`, `signatureOfMatrix`,
  `signedAdjMatrix_groundGraphOfMatrix`, `groundGraphOfMatrix_signedAdjMatrix`,
  `signedEigenvalues`, `signedSpectrum`, `HasTwoDistinctSignedEigenvalues`, `bipartiteBlockMatrix`,
  `IsOrthogonalSignedWith`, `IsOrthogonalSigned`, `IsOrthogonalSignedGraph`, `IsConferenceMatrix`.
* Section 2, Preliminaries (`main.tex` lines 163–199): `signedAdjMatrix_switchVertex`,
  `signedAdjMatrix_switchSet`, `charpoly_signedAdjMatrix_of_isSwitchingEquiv`,
  `signedSpectrum_of_isSwitchingEquiv`, `signedEigenvalues_of_isSwitchingEquiv`, `switchingSetoid`,
  Proposition 1 (`\label{dif}`, `card_switchingClasses_eq`,
  `card_switchingClasses_eq_pow_cyclomaticNumber`, `cast_card_switchingClasses_eq_zpow`,
  `card_switchingClasses_completeGraph_fin_four`), spectral polynomial identities
  (`aeval_eq_zero_iff_forall_mem_spectrum`, `minpoly_of_isSymm_real`,
  `mul_sub_smul_eq_zero_iff_spectrum_subset`, `sq_sub_add_smul_add_mul_smul_eq_zero`,
  `minpoly_of_isSymm_spectrum_eq_pair`, `hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq`), and
  Lemma 1 (`HasTwoDistinctSignedEigenvalues.exists_isRegularOfDegree`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### Signed Adjacency Matrices and `(0, ±1)` Symmetric Matrix Correspondence -/

section SignedAdjMatrix

variable {V W : Type*}

/-- The signed adjacency matrix $A^s$ of a signed simple graph $(G, s)$ over a ring `R`, with entry
`((s.get u v h : ℤ) : R)` when `G.Adj u v` and `0` otherwise. -/
noncomputable def signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] : Matrix V V R := by
  classical
  exact Matrix.of fun u v ↦ if h : G.Adj u v then ((s.get u v h : ℤ) : R) else 0

theorem signedAdjMatrix_def (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    signedAdjMatrix G s R = by
      classical
      exact Matrix.of fun u v ↦ if h : G.Adj u v then ((s.get u v h : ℤ) : R) else 0 := by rfl

@[grind =]
theorem signedAdjMatrix_apply (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R]
    (u v : V) [Decidable (G.Adj u v)] :
    signedAdjMatrix G s R u v = if h : G.Adj u v then ((s.get u v h : ℤ) : R) else 0 := by
  rw [signedAdjMatrix_def]; dsimp only [Matrix.of_apply]; split_ifs <;> rfl

@[simp, grind =]
theorem signedAdjMatrix_apply_self (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] (v : V) : signedAdjMatrix G s R v v = 0 := by
  classical
  rw [signedAdjMatrix_apply]
  split_ifs with h
  · exact (G.loopless.irrefl v h).elim
  · rfl

/-- On an adjacent vertex pair `u ~ v`, `signedAdjMatrix G s R u v` equals the edge sign cast to
`R`. -/
theorem signedAdjMatrix_apply_of_adj {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ) (R : Type*)
    [Ring R] {u v : V} (h : G.Adj u v) : signedAdjMatrix G s R u v = ((s.get u v h : ℤ) : R) := by
  classical
  rw [signedAdjMatrix_apply]; split_ifs; rfl

/-- On a non-adjacent vertex pair, `signedAdjMatrix G s R u v` is `0`. -/
theorem signedAdjMatrix_apply_of_not_adj {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ) (R : Type*)
    [Ring R] {u v : V} (h : ¬G.Adj u v) : signedAdjMatrix G s R u v = 0 := by
  classical
  rw [signedAdjMatrix_apply]; split_ifs; rfl

/-- On an adjacent pair `u ~ v`, `signedAdjMatrix G s R u v` is `1` or `-1`. -/
theorem signedAdjMatrix_apply_eq_one_or_neg_one_of_adj {G : SimpleGraph V} (s : G.EdgeLabeling ℤˣ)
    (R : Type*) [Ring R] {u v : V} (h : G.Adj u v) :
    signedAdjMatrix G s R u v = 1 ∨ signedAdjMatrix G s R u v = -1 := by
  rw [signedAdjMatrix_apply_of_adj s R h]
  rcases Int.units_eq_one_or (s.get u v h) with h1 | h1 <;> simp [h1]

/-- Every entry of `signedAdjMatrix G s R` belongs to `{0, 1, -1}`. -/
theorem signedAdjMatrix_entry_dichotomy (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*)
    [Ring R] (u v : V) : signedAdjMatrix G s R u v = 0 ∨
      signedAdjMatrix G s R u v = 1 ∨ signedAdjMatrix G s R u v = -1 := by
  by_cases h : G.Adj u v
  · exact Or.inr (signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s R h)
  · exact Or.inl (signedAdjMatrix_apply_of_not_adj s R h)

@[simp, grind =]
theorem transpose_signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*)
    [Ring R] : (signedAdjMatrix G s R)ᵀ = signedAdjMatrix G s R := by
  ext u v; by_cases h : G.Adj u v
  · rw [Matrix.transpose_apply, signedAdjMatrix_apply_of_adj s R h.symm,
      signedAdjMatrix_apply_of_adj s R h, SimpleGraph.EdgeLabeling.get_comm]
  · rw [Matrix.transpose_apply, signedAdjMatrix_apply_of_not_adj s R (fun hvu ↦ h hvu.symm),
      signedAdjMatrix_apply_of_not_adj s R h]

/-- The signed adjacency matrix is symmetric over any ring `R`. -/
theorem isSymm_signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    (signedAdjMatrix G s R).IsSymm := by exact transpose_signedAdjMatrix G s R

/-- Over `ℝ`, the signed adjacency matrix is Hermitian. -/
theorem isHermitian_signedAdjMatrix_real (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix G s ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_signedAdjMatrix]

@[simp, grind =]
theorem trace_signedAdjMatrix [Fintype V] (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) (R : Type*)
    [Ring R] : (signedAdjMatrix G s R).trace = 0 := by simp [Matrix.trace]

@[simp, grind =]
theorem signedAdjMatrix_bot (s : (⊥ : SimpleGraph V).EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    signedAdjMatrix (⊥ : SimpleGraph V) s R = 0 := by
  ext u v; exact signedAdjMatrix_apply_of_not_adj s R (by simp)

@[simp, grind =]
theorem signedAdjMatrix_allPositiveSignature (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [Ring R] : signedAdjMatrix G (SimpleGraph.allPositiveSignature G) R = G.adjMatrix R := by
  ext u v; rw [signedAdjMatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp

@[simp, grind =]
theorem map_signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) {R S : Type*} [Ring R]
    [Ring S] (f : R →+* S) : (signedAdjMatrix G s R).map f = signedAdjMatrix G s S := by
  ext u v; by_cases h : G.Adj u v
  · rw [Matrix.map_apply, signedAdjMatrix_apply_of_adj s R h,
      signedAdjMatrix_apply_of_adj s S h]; simp
  · rw [Matrix.map_apply, signedAdjMatrix_apply_of_not_adj s R h,
      signedAdjMatrix_apply_of_not_adj s S h, map_zero]

/-- Pulling back a signed adjacency matrix along a graph embedding agrees with `EdgeLabeling`
pullback. -/
theorem submatrix_signedAdjMatrix_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (s : H.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    (signedAdjMatrix H s R).submatrix f f = signedAdjMatrix G (s.pullback f.toHom) R := by
  ext u v
  by_cases h : G.Adj u v
  · rw [Matrix.submatrix_apply, signedAdjMatrix_apply_of_adj s R (f.map_rel_iff.mpr h),
      signedAdjMatrix_apply_of_adj _ R h, SimpleGraph.EdgeLabeling.get_pullback]
  · rw [Matrix.submatrix_apply,
      signedAdjMatrix_apply_of_not_adj s R (fun h' ↦ h (f.map_rel_iff.mp h')),
      signedAdjMatrix_apply_of_not_adj _ R h]

/-- Reindexing `signedAdjMatrix` along a graph isomorphism `e : G ≃g H`. -/
theorem reindex_signedAdjMatrix_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] :
    (signedAdjMatrix G s R).reindex e e = signedAdjMatrix H (s.pullback e.symm.toHom) R := by
  exact submatrix_signedAdjMatrix_embedding e.symm.toEmbedding s R

@[simp, grind =]
theorem signedAdjMatrix_apply_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (u v : V) :
    (signedAdjMatrix G s R u v) ^ 2 = G.adjMatrix R u v := by
  by_cases h : G.Adj u v
  · rcases signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s R h with h1 | h1 <;>
      simp [h1, SimpleGraph.adjMatrix_apply, h]
  · simp [signedAdjMatrix_apply_of_not_adj s R h, SimpleGraph.adjMatrix_apply, h]

/-- Entrywise absolute value of `signedAdjMatrix G s ℝ` recovers `G.adjMatrix ℝ` (`A(G) = |A^s|`).
-/
@[simp, grind =]
theorem abs_signedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : G.EdgeLabeling ℤˣ) (u v : V) :
    |signedAdjMatrix G s ℝ u v| = G.adjMatrix ℝ u v := by
  by_cases h : G.Adj u v
  · rcases signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s ℝ h with h1 | h1 <;>
      simp [h1, SimpleGraph.adjMatrix_apply, h]
  · simp [signedAdjMatrix_apply_of_not_adj s ℝ h, SimpleGraph.adjMatrix_apply, h]

/-- Matrix identity `|A^s| = A(G)` over `ℝ`. -/
theorem abs_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.EdgeLabeling ℤˣ) :
    Matrix.of (fun u v ↦ |signedAdjMatrix G s ℝ u v|) = G.adjMatrix ℝ := by
  exact Matrix.ext (abs_signedAdjMatrix_apply G s)

/-- Every diagonal entry of `(signedAdjMatrix G s R) ^ 2` equals `(G.degree v : R)`. -/
theorem signedAdjMatrix_sq_diag [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (s : G.EdgeLabeling ℤˣ) (R : Type*) [Ring R] (v : V) :
    ((signedAdjMatrix G s R) ^ 2) v v = (G.degree v : R) := by
  classical
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ w : V, signedAdjMatrix G s R v w * signedAdjMatrix G s R w v =
      if G.Adj v w then (1 : R) else 0 := fun w ↦ by
    have hsymm : signedAdjMatrix G s R w v = signedAdjMatrix G s R v w := by
      simpa using congr_fun (congr_fun (transpose_signedAdjMatrix G s R) v) w
    rw [hsymm]
    by_cases hvw : G.Adj v w
    · rcases signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s R hvw with h1 | h1 <;> simp [h1, hvw]
    · simp [signedAdjMatrix_apply_of_not_adj s R hvw, hvw]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun w : V ↦ G.Adj v w) = G.neighborFinset v := by ext w; simp
  rw [hfilt, G.card_neighborFinset_eq_degree]

/-- Predicate characterizing symmetric real `(0, ±1)` matrices with zero diagonal. -/
def IsZeroDiagSignedSymm (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ A u v = 1 ∨ A u v = -1

theorem isZeroDiagSignedSymm_def (A : Matrix V V ℝ) :
    IsZeroDiagSignedSymm A ↔
      A.IsSymm ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ A u v = 1 ∨ A u v = -1 := by rfl

@[simp, grind =]
theorem isZeroDiagSignedSymm_iff {A : Matrix V V ℝ} :
    IsZeroDiagSignedSymm A ↔
      A.IsSymm ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ A u v = 1 ∨ A u v = -1 := by rfl

/-- Symmetry projection of `IsZeroDiagSignedSymm`. -/
theorem IsZeroDiagSignedSymm.isSymm {A : Matrix V V ℝ} (hA : IsZeroDiagSignedSymm A) :
    A.IsSymm := by exact hA.1

/-- Zero-diagonal projection of `IsZeroDiagSignedSymm`. -/
theorem IsZeroDiagSignedSymm.diag_eq_zero {A : Matrix V V ℝ} (hA : IsZeroDiagSignedSymm A)
    (v : V) : A v v = 0 := by exact hA.2.1 v

/-- Entry dichotomy projection of `IsZeroDiagSignedSymm`. -/
theorem IsZeroDiagSignedSymm.entry_dichotomy {A : Matrix V V ℝ} (hA : IsZeroDiagSignedSymm A)
    (u v : V) : A u v = 0 ∨ A u v = 1 ∨ A u v = -1 := by exact hA.2.2 u v

/-- Every `signedAdjMatrix G s ℝ` is a zero-diagonal symmetric `(0, ±1)` matrix. -/
theorem isZeroDiagSignedSymm_signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    IsZeroDiagSignedSymm (signedAdjMatrix G s ℝ) := by
  exact ⟨isSymm_signedAdjMatrix G s ℝ, signedAdjMatrix_apply_self G s ℝ,
    signedAdjMatrix_entry_dichotomy G s ℝ⟩

/-- The ground simple graph associated to a zero-diagonal symmetric `(0, ±1)` real matrix `A`,
where `u` and `v` are adjacent iff `A u v ≠ 0`. -/
def groundGraphOfMatrix (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) : SimpleGraph V where
  Adj u v := A u v ≠ 0
  symm := ⟨fun _ _ huv ↦ by rwa [hA.isSymm.apply]⟩
  loopless := ⟨fun v hv ↦ hv (hA.diag_eq_zero v)⟩

theorem groundGraphOfMatrix_def (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) :
    groundGraphOfMatrix A hA =
      { Adj := fun u v ↦ A u v ≠ 0
        symm := ⟨fun _ _ huv ↦ by rwa [hA.isSymm.apply]⟩
        loopless := ⟨fun v hv ↦ hv (hA.diag_eq_zero v)⟩ } := by rfl

@[simp, grind =]
theorem groundGraphOfMatrix_adj (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) (u v : V) :
    (groundGraphOfMatrix A hA).Adj u v ↔ A u v ≠ 0 := by rfl

/-- The canonical edge signature on `groundGraphOfMatrix A hA` induced by a zero-diagonal symmetric
`(0, ±1)` matrix `A`. -/
noncomputable def signatureOfMatrix (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) :
    (groundGraphOfMatrix A hA).EdgeLabeling ℤˣ := by
  classical
  exact SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if A u v = 1 then 1 else -1)
    (fun u v _ ↦ by rw [hA.isSymm.apply v u])

theorem signatureOfMatrix_def (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) :
    signatureOfMatrix A hA = by
      classical
      exact SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if A u v = 1 then 1 else -1)
        (fun u v _ ↦ by rw [hA.isSymm.apply v u]) := by rfl

@[grind =]
theorem signatureOfMatrix_get (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A)
    {u v : V} (h : (groundGraphOfMatrix A hA).Adj u v) [Decidable (A u v = 1)] :
    (signatureOfMatrix A hA).get u v h = if A u v = 1 then 1 else -1 := by
  rw [signatureOfMatrix_def]; dsimp only [SimpleGraph.EdgeLabeling.get_mk]; split_ifs <;> rfl

@[simp, grind =]
theorem cast_signatureOfMatrix_get (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A)
    {u v : V} (h : (groundGraphOfMatrix A hA).Adj u v) :
    (((signatureOfMatrix A hA).get u v h : ℤ) : ℝ) = A u v := by
  classical
  rw [signatureOfMatrix_get]
  rcases hA.entry_dichotomy u v with h0 | h1 | hneg
  · exact (h h0).elim
  · simp [h1]
  · norm_num [hneg]

/-- Reconstructing `signedAdjMatrix` from `(groundGraphOfMatrix A hA, signatureOfMatrix A hA)`
yields `A`. -/
@[simp, grind =]
theorem signedAdjMatrix_groundGraphOfMatrix (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A) :
    signedAdjMatrix (groundGraphOfMatrix A hA) (signatureOfMatrix A hA) ℝ = A := by
  ext u v
  by_cases h : (groundGraphOfMatrix A hA).Adj u v
  · rw [signedAdjMatrix_apply_of_adj _ ℝ h, cast_signatureOfMatrix_get]
  · rw [signedAdjMatrix_apply_of_not_adj _ ℝ h]
    rw [groundGraphOfMatrix_adj, not_not] at h
    exact h.symm

/-- The ground graph of `signedAdjMatrix G s ℝ` is `G` itself. -/
@[simp, grind =]
theorem groundGraphOfMatrix_signedAdjMatrix (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    groundGraphOfMatrix (signedAdjMatrix G s ℝ) (isZeroDiagSignedSymm_signedAdjMatrix G s) = G := by
  ext u v
  rw [groundGraphOfMatrix_adj]
  refine ⟨fun hne ↦ by by_contra hnadj; exact hne (signedAdjMatrix_apply_of_not_adj s ℝ hnadj),
    fun hadj ↦ ?_⟩
  rcases signedAdjMatrix_apply_eq_one_or_neg_one_of_adj s ℝ hadj with h1 | h1 <;> simp [h1]

/-- Entrywise absolute value `|A u v|` equals the ordinary adjacency matrix of
`groundGraphOfMatrix A hA`. -/
theorem adjMatrix_groundGraphOfMatrix_apply (A : Matrix V V ℝ) (hA : IsZeroDiagSignedSymm A)
    [DecidableRel (groundGraphOfMatrix A hA).Adj] (u v : V) :
    (groundGraphOfMatrix A hA).adjMatrix ℝ u v = |A u v| := by
  have h := abs_signedAdjMatrix_apply (groundGraphOfMatrix A hA) (signatureOfMatrix A hA) u v
  rwa [signedAdjMatrix_groundGraphOfMatrix, eq_comm] at h

end SignedAdjMatrix

/-! ### Eigenvalues, Spectrum, and Two-Eigenvalue Predicate -/

section SignedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real eigenvalues of a finite signed graph `(G, s)`, indexed in nonincreasing order by
`Fin (Fintype.card V)`. -/
noncomputable def signedEigenvalues (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    Fin (Fintype.card V) → ℝ :=
  (isHermitian_signedAdjMatrix_real G s).eigenvalues₀

theorem signedEigenvalues_def (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    signedEigenvalues G s = (isHermitian_signedAdjMatrix_real G s).eigenvalues₀ := by rfl

/-- The ordered eigenvalue tuple `signedEigenvalues G s` is antitone. -/
theorem signedEigenvalues_antitone (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    Antitone (signedEigenvalues G s) := by
  exact (isHermitian_signedAdjMatrix_real G s).eigenvalues₀_antitone

/-- The multiset of roots of `(signedAdjMatrix G s ℝ).charpoly` coincides with the multiset of
entries of `signedEigenvalues G s`. -/
theorem roots_charpoly_signedAdjMatrix_real (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix G s ℝ).charpoly.roots =
      Multiset.map (signedEigenvalues G s) Finset.univ.val := by
  simpa [signedEigenvalues_def] using
    (isHermitian_signedAdjMatrix_real G s).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(signedAdjMatrix G s ℝ).charpoly` over `ℝ`. -/
theorem charpoly_signedAdjMatrix_real_eq_prod (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix G s ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (signedEigenvalues G s i)) := by
  rw [(isHermitian_signedAdjMatrix_real G s).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of all signed adjacency eigenvalues of `(G, s)` is `0`. -/
theorem sum_signedEigenvalues_eq_zero (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    ∑ i : Fin (Fintype.card V), signedEigenvalues G s i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), signedEigenvalues G s i =
      ∑ v : V, (isHermitian_signedAdjMatrix_real G s).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [trace_signedAdjMatrix G s ℝ] using
    (isHermitian_signedAdjMatrix_real G s).trace_eq_sum_eigenvalues.symm

@[simp, grind =]
theorem signedEigenvalues_allPositiveSignature (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedEigenvalues G (SimpleGraph.allPositiveSignature G) = G.adjEigenvalues := by
  rw [signedEigenvalues_def, SimpleGraph.adjEigenvalues_def]
  have hH₁ : (signedAdjMatrix G (SimpleGraph.allPositiveSignature G) ℝ).IsHermitian :=
    isHermitian_signedAdjMatrix_real G (SimpleGraph.allPositiveSignature G)
  have hH₂ : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have heq : hH₁.eigenvalues = hH₂.eigenvalues :=
    (hH₁.eigenvalues_eq_eigenvalues_iff hH₂).mpr
      (congrArg Matrix.charpoly (signedAdjMatrix_allPositiveSignature G ℝ))
  ext i
  rw [← hH₁.eigenvalues_apply_equivOfCardEq, ← hH₂.eigenvalues_apply_equivOfCardEq]
  exact congrFun heq _

/-- The set of distinct real eigenvalues of a finite signed graph `(G, s)`. -/
noncomputable def signedSpectrum (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) : Set ℝ :=
  spectrum ℝ (signedAdjMatrix G s ℝ)

theorem signedSpectrum_def (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    signedSpectrum G s = spectrum ℝ (signedAdjMatrix G s ℝ) := by rfl

@[simp, grind =]
theorem mem_signedSpectrum_iff {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ} {μ : ℝ} :
    μ ∈ signedSpectrum G s ↔ μ ∈ spectrum ℝ (signedAdjMatrix G s ℝ) := by rfl

/-- Membership in `signedSpectrum G s` is equivalent to membership in the root multiset of
`(signedAdjMatrix G s ℝ).charpoly`. -/
theorem mem_signedSpectrum_iff_mem_roots_charpoly (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ)
    (μ : ℝ) : μ ∈ signedSpectrum G s ↔ μ ∈ (signedAdjMatrix G s ℝ).charpoly.roots := by
  rw [signedSpectrum_def, Matrix.mem_spectrum_iff_mem_roots_charpoly]

/-- `signedSpectrum G s` equals `Set.range (signedEigenvalues G s)`. -/
theorem signedSpectrum_eq_range_signedEigenvalues (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    signedSpectrum G s = Set.range (signedEigenvalues G s) := by
  rw [signedSpectrum_def, (isHermitian_signedAdjMatrix_real G s).spectrum_real_eq_range_eigenvalues]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  ext μ
  simp only [Set.mem_range, Matrix.IsHermitian.eigenvalues, signedEigenvalues_def]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa [e] using hi⟩⟩

/-- The number of distinct eigenvalues of `(G, s)` equals
`(signedAdjMatrix G s ℝ).charpoly.roots.toFinset.card`. -/
theorem ncard_signedSpectrum_eq_card_toFinset_roots (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    (signedSpectrum G s).ncard = (signedAdjMatrix G s ℝ).charpoly.roots.toFinset.card := by
  classical
  rw [signedSpectrum_def, Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly]

/-- Predicate asserting that the finite signed graph `(G, s)` has exactly two distinct real
eigenvalues. -/
def HasTwoDistinctSignedEigenvalues (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) : Prop :=
  (signedSpectrum G s).ncard = 2

theorem hasTwoDistinctSignedEigenvalues_def (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) :
    HasTwoDistinctSignedEigenvalues G s ↔ (signedSpectrum G s).ncard = 2 := by rfl

@[simp, grind =]
theorem hasTwoDistinctSignedEigenvalues_iff {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ} :
    HasTwoDistinctSignedEigenvalues G s ↔ (signedSpectrum G s).ncard = 2 := by rfl

/-- Characterization of `HasTwoDistinctSignedEigenvalues` via distinct characteristic roots. -/
theorem hasTwoDistinctSignedEigenvalues_iff_card_toFinset_roots (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) :
    HasTwoDistinctSignedEigenvalues G s ↔
      (signedAdjMatrix G s ℝ).charpoly.roots.toFinset.card = 2 := by
  rw [hasTwoDistinctSignedEigenvalues_def, ncard_signedSpectrum_eq_card_toFinset_roots]

/-- Any signed graph with two distinct eigenvalues has at least `2` vertices. -/
theorem HasTwoDistinctSignedEigenvalues.two_le_card_verts {G : SimpleGraph V}
    {s : G.EdgeLabeling ℤˣ} (h : HasTwoDistinctSignedEigenvalues G s) :
    2 ≤ Fintype.card V := by
  have hle := Matrix.ncard_spectrum_real_mulVecLin_le_card (signedAdjMatrix G s ℝ)
  rwa [Matrix.spectrum_real_mulVecLin_eq, ← signedSpectrum_def, h] at hle

/-- Isomorphic signed graphs have identical characteristic polynomials over any commutative ring. -/
theorem charpoly_signedAdjMatrix_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : G.EdgeLabeling ℤˣ)
    (R : Type*) [CommRing R] :
    (signedAdjMatrix H (s.pullback e.symm.toHom) R).charpoly =
      (signedAdjMatrix G s R).charpoly := by
  rw [← reindex_signedAdjMatrix_iso e s R, Matrix.charpoly_reindex]

/-- Isomorphic signed graphs have identical `signedSpectrum`. -/
theorem signedSpectrum_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : G.EdgeLabeling ℤˣ) :
    signedSpectrum H (s.pullback e.symm.toHom) = signedSpectrum G s := by
  ext μ
  rw [mem_signedSpectrum_iff_mem_roots_charpoly, mem_signedSpectrum_iff_mem_roots_charpoly,
    charpoly_signedAdjMatrix_iso e s ℝ]

/-- Graph isomorphisms preserve `HasTwoDistinctSignedEigenvalues`. -/
theorem hasTwoDistinctSignedEigenvalues_iso_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : G.EdgeLabeling ℤˣ) :
    HasTwoDistinctSignedEigenvalues H (s.pullback e.symm.toHom) ↔
      HasTwoDistinctSignedEigenvalues G s := by
  rw [hasTwoDistinctSignedEigenvalues_def, hasTwoDistinctSignedEigenvalues_def,
    signedSpectrum_iso e s]

end SignedSpectrum

/-! ### Bipartite Block Matrices, Orthogonal Signed Matrices, and Conference Matrices -/

section OrthogonalAndBlockMatrices

/-- The symmetric bipartite block matrix $A^* = \begin{pmatrix} O & A \\ A^t & O \end{pmatrix}$
on `m ⊕ n` built from an `m × n` matrix `A`. -/
def bipartiteBlockMatrix {m n R : Type*} [Zero R] (A : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 0 A Aᵀ 0

theorem bipartiteBlockMatrix_def {m n R : Type*} [Zero R] (A : Matrix m n R) :
    bipartiteBlockMatrix A = Matrix.fromBlocks 0 A Aᵀ 0 := by rfl

@[simp, grind =]
theorem bipartiteBlockMatrix_inl_inl {m n R : Type*} [Zero R] (A : Matrix m n R) (i₁ i₂ : m) :
    bipartiteBlockMatrix A (Sum.inl i₁) (Sum.inl i₂) = 0 := by rfl

@[simp, grind =]
theorem bipartiteBlockMatrix_inl_inr {m n R : Type*} [Zero R] (A : Matrix m n R) (i : m) (j : n) :
    bipartiteBlockMatrix A (Sum.inl i) (Sum.inr j) = A i j := by rfl

@[simp, grind =]
theorem bipartiteBlockMatrix_inr_inl {m n R : Type*} [Zero R] (A : Matrix m n R) (j : n) (i : m) :
    bipartiteBlockMatrix A (Sum.inr j) (Sum.inl i) = A i j := by rfl

@[simp, grind =]
theorem bipartiteBlockMatrix_inr_inr {m n R : Type*} [Zero R] (A : Matrix m n R) (j₁ j₂ : n) :
    bipartiteBlockMatrix A (Sum.inr j₁) (Sum.inr j₂) = 0 := by rfl

@[simp, grind =]
theorem bipartiteBlockMatrix_apply_self {m n R : Type*} [Zero R] (A : Matrix m n R) (x : m ⊕ n) :
    bipartiteBlockMatrix A x x = 0 := by cases x <;> rfl

@[simp, grind =]
theorem transpose_bipartiteBlockMatrix {m n R : Type*} [Zero R] (A : Matrix m n R) :
    (bipartiteBlockMatrix A)ᵀ = bipartiteBlockMatrix A := by ext (i₁ | j₁) (i₂ | j₂) <;> rfl

/-- `bipartiteBlockMatrix A` satisfies `Matrix.IsSymm`. -/
theorem isSymm_bipartiteBlockMatrix {m n R : Type*} [Zero R] (A : Matrix m n R) :
    (bipartiteBlockMatrix A).IsSymm := by exact transpose_bipartiteBlockMatrix A

/-- Over `ℝ`, `bipartiteBlockMatrix A` is Hermitian. -/
theorem isHermitian_bipartiteBlockMatrix_real {m n : Type*} (A : Matrix m n ℝ) :
    (bipartiteBlockMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_bipartiteBlockMatrix]

@[simp, grind =]
theorem trace_bipartiteBlockMatrix {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) : (bipartiteBlockMatrix A).trace = 0 := by simp [Matrix.trace]

/-- Squaring `bipartiteBlockMatrix A` produces `Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A)`. -/
theorem bipartiteBlockMatrix_sq {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Semiring R] (A : Matrix m n R) :
    (bipartiteBlockMatrix A) ^ 2 = Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
  rw [sq, bipartiteBlockMatrix_def, Matrix.fromBlocks_multiply]; simp

/-- If `C` has entries in `{0, 1, -1}`, then `bipartiteBlockMatrix C` satisfies
`IsZeroDiagSignedSymm`. -/
theorem isZeroDiagSignedSymm_bipartiteBlockMatrix {m n : Type*} {C : Matrix m n ℝ}
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) :
    IsZeroDiagSignedSymm (bipartiteBlockMatrix C) := by
  refine ⟨isSymm_bipartiteBlockMatrix C, bipartiteBlockMatrix_apply_self C, ?_⟩
  rintro (i₁ | j₁) (i₂ | j₂)
  · exact Or.inl rfl
  · exact hC i₁ j₂
  · exact hC i₂ j₁
  · exact Or.inl rfl

/-- An `n × n` matrix `C` over `R` is an *orthogonal signed matrix with parameter `α`* if `α > 0`,
every entry of `C` lies in `{0, 1, -1}`, and `C * Cᵀ = Cᵀ * C = α • 1`. -/
def IsOrthogonalSignedWith {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (α : ℕ) (C : Matrix n n R) : Prop :=
  0 < α ∧ (∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) ∧
    C * Cᵀ = (α : R) • (1 : Matrix n n R) ∧ Cᵀ * C = (α : R) • (1 : Matrix n n R)

theorem isOrthogonalSignedWith_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (α : ℕ) (C : Matrix n n R) : IsOrthogonalSignedWith α C ↔ 0 < α ∧
      (∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = (α : R) • (1 : Matrix n n R) ∧ Cᵀ * C = (α : R) • (1 : Matrix n n R) := by rfl

@[simp, grind =]
theorem isOrthogonalSignedWith_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} : IsOrthogonalSignedWith α C ↔ 0 < α ∧
      (∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) ∧
        C * Cᵀ = (α : R) • (1 : Matrix n n R) ∧ Cᵀ * C = (α : R) • (1 : Matrix n n R) := by rfl

/-- Parameter positivity projection of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.pos {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) : 0 < α := by exact hC.1

/-- Entry dichotomy projection of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.entry_dichotomy {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) (i j : n) :
    C i j = 0 ∨ C i j = 1 ∨ C i j = -1 := by exact hC.2.1 i j

/-- Row orthogonality projection `C * Cᵀ = α • 1` of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.mul_transpose {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) :
    C * Cᵀ = (α : R) • (1 : Matrix n n R) := by exact hC.2.2.1

/-- Column orthogonality projection `Cᵀ * C = α • 1` of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.transpose_mul {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) :
    Cᵀ * C = (α : R) • (1 : Matrix n n R) := by exact hC.2.2.2

/-- An `n × n` matrix `C` over `R` is an *orthogonal signed matrix* if `IsOrthogonalSignedWith α C`
holds for some positive integer `α`. -/
def IsOrthogonalSigned {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) : Prop := ∃ α : ℕ, IsOrthogonalSignedWith α C

theorem isOrthogonalSigned_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) : IsOrthogonalSigned C ↔ ∃ α : ℕ, IsOrthogonalSignedWith α C := by rfl

@[simp, grind =]
theorem isOrthogonalSigned_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} : IsOrthogonalSigned C ↔ ∃ α : ℕ, IsOrthogonalSignedWith α C := by rfl

/-- Forgetful implication from `IsOrthogonalSignedWith α C` to `IsOrthogonalSigned C`. -/
theorem IsOrthogonalSignedWith.isOrthogonalSigned {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSigned C := by exact ⟨α, hC⟩

/-- A finite signed graph `(G, s)` is *orthogonal* if `signedAdjMatrix G s ℝ` is an orthogonal
signed matrix. -/
def IsOrthogonalSignedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) : Prop :=
  IsOrthogonalSigned (signedAdjMatrix G s ℝ)

theorem isOrthogonalSignedGraph_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) :
    IsOrthogonalSignedGraph G s ↔ IsOrthogonalSigned (signedAdjMatrix G s ℝ) := by rfl

@[simp, grind =]
theorem isOrthogonalSignedGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s : G.EdgeLabeling ℤˣ} :
    IsOrthogonalSignedGraph G s ↔ IsOrthogonalSigned (signedAdjMatrix G s ℝ) := by rfl

/-- Transpose closure of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.transpose {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) : IsOrthogonalSignedWith α Cᵀ := by
  exact ⟨hC.1, fun i j ↦ hC.2.1 j i, by simpa using hC.2.2.2, by simpa using hC.2.2.1⟩

/-- Transpose closure of `IsOrthogonalSigned`. -/
theorem IsOrthogonalSigned.transpose {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsOrthogonalSigned C) : IsOrthogonalSigned Cᵀ := by
  obtain ⟨α, hα⟩ := hC; exact ⟨α, hα.transpose⟩

/-- Negation closure of `IsOrthogonalSignedWith`. -/
theorem IsOrthogonalSignedWith.neg {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith α (-C) := by
  refine ⟨hC.1, fun i j ↦ ?_, by simpa using hC.2.2.1, by simpa using hC.2.2.2⟩
  rcases hC.2.1 i j with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inl (by simp [h]))

/-- Negation closure of `IsOrthogonalSigned`. -/
theorem IsOrthogonalSigned.neg {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsOrthogonalSigned C) : IsOrthogonalSigned (-C) := by
  obtain ⟨α, hα⟩ := hC; exact ⟨α, hα.neg⟩

/-- Reindexing rows and columns of an orthogonal signed matrix preserves `IsOrthogonalSignedWith`.
-/
theorem IsOrthogonalSignedWith.reindex {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] {α : ℕ} {C : Matrix n n R} (e₁ e₂ : n ≃ m)
    (hC : IsOrthogonalSignedWith α C) : IsOrthogonalSignedWith α (C.reindex e₁ e₂) := by
  refine ⟨hC.1, fun i j ↦ hC.2.1 (e₁.symm i) (e₂.symm j), ?_, ?_⟩
  · simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hC.2.2.1, Matrix.submatrix_smul]
  · simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hC.2.2.2, Matrix.submatrix_smul]

/-- Reindexing rows and columns preserves `IsOrthogonalSigned`. -/
theorem IsOrthogonalSigned.reindex {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] {C : Matrix n n R} (e₁ e₂ : n ≃ m) (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (C.reindex e₁ e₂) := by obtain ⟨α, hα⟩ := hC; exact ⟨α, hα.reindex e₁ e₂⟩

/-- Over `ℝ`, one-sided row orthogonality `C * Cᵀ = α • 1` (`0 < α`) implies two-sided
`IsOrthogonalSignedWith α C`. -/
theorem isOrthogonalSignedWith_of_mul_transpose {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ}
    {C : Matrix n n ℝ} (hα : 0 < α) (hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1)
    (hmul : C * Cᵀ = (α : ℝ) • (1 : Matrix n n ℝ)) : IsOrthogonalSignedWith α C := by
  refine ⟨hα, hentry, hmul, ?_⟩
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have h1 : C * ((α : ℝ)⁻¹ • Cᵀ) = 1 := by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  have h2 : ((α : ℝ)⁻¹ • Cᵀ) * C = 1 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc
    Cᵀ * C = (α : ℝ) • ((α : ℝ)⁻¹ • (Cᵀ * C)) := by
      rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    _ = (α : ℝ) • 1 := by rw [h2]

/-- Over `ℝ`, one-sided column orthogonality `Cᵀ * C = α • 1` (`0 < α`) implies two-sided
`IsOrthogonalSignedWith α C`. -/
theorem isOrthogonalSignedWith_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ}
    {C : Matrix n n ℝ} (hα : 0 < α) (hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1)
    (hmul : Cᵀ * C = (α : ℝ) • (1 : Matrix n n ℝ)) : IsOrthogonalSignedWith α C := by
  have hT : IsOrthogonalSignedWith α Cᵀ :=
    isOrthogonalSignedWith_of_mul_transpose hα (fun i j ↦ hentry j i) (by simpa using hmul)
  simpa using hT.transpose

/-- Over `ℝ`, every row of an orthogonal signed matrix with parameter `α` contains `α` nonzero
entries. -/
theorem IsOrthogonalSignedWith.card_filter_ne_zero_row_eq {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℕ} {C : Matrix n n ℝ} (hC : IsOrthogonalSignedWith α C) (i : n)
    [DecidablePred fun j : n ↦ C i j ≠ 0] :
    (Finset.univ.filter fun j : n ↦ C i j ≠ 0).card = α := by
  have hdiag := congr_fun (congr_fun hC.2.2.1 i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one] at hdiag
  have hsq : ∀ j : n, C i j * C i j = if C i j ≠ 0 then (1 : ℝ) else 0 := fun j ↦ by
    rcases hC.2.1 i j with h | h | h <;> simp [h]
  simp_rw [hsq] at hdiag; rw [Finset.sum_boole] at hdiag; exact_mod_cast hdiag

/-- Over `ℝ`, every column of an orthogonal signed matrix with parameter `α` contains `α` nonzero
entries. -/
theorem IsOrthogonalSignedWith.card_filter_ne_zero_col_eq {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℕ} {C : Matrix n n ℝ} (hC : IsOrthogonalSignedWith α C) (j : n)
    [DecidablePred fun i : n ↦ C i j ≠ 0] :
    (Finset.univ.filter fun i : n ↦ C i j ≠ 0).card = α := by
  let _ : DecidablePred (fun k : n ↦ Cᵀ j k ≠ 0) := fun k ↦ by
    change Decidable (C k j ≠ 0); infer_instance
  exact hC.transpose.card_filter_ne_zero_row_eq j

/-- On a nonempty index type, the orthogonality parameter `α` of `C : Matrix n n ℝ` satisfies
`α ≤ Fintype.card n`. -/
theorem IsOrthogonalSignedWith.le_card {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {α : ℕ} {C : Matrix n n ℝ} (hC : IsOrthogonalSignedWith α C) : α ≤ Fintype.card n := by
  classical
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [← hC.card_filter_ne_zero_row_eq i]; exact Finset.card_filter_le _ _

/-- If `C` satisfies `IsOrthogonalSignedWith α C`, then `bipartiteBlockMatrix C` squares to
`(α : R) • 1`. -/
theorem IsOrthogonalSignedWith.sq_bipartiteBlockMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {α : ℕ} {C : Matrix n n R} (hC : IsOrthogonalSignedWith α C) :
    (bipartiteBlockMatrix C) ^ 2 = (α : R) • (1 : Matrix (n ⊕ n) (n ⊕ n) R) := by
  rw [bipartiteBlockMatrix_sq, hC.2.2.1, hC.2.2.2,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp

/-- `bipartiteBlockMatrix` preserves `IsOrthogonalSignedWith α`. -/
theorem IsOrthogonalSignedWith.isOrthogonalSignedWith_bipartiteBlockMatrix {n R : Type*}
    [Fintype n] [DecidableEq n] [Ring R] {α : ℕ} {C : Matrix n n R}
    (hC : IsOrthogonalSignedWith α C) : IsOrthogonalSignedWith α (bipartiteBlockMatrix C) := by
  have hsq := hC.sq_bipartiteBlockMatrix; rw [sq] at hsq
  refine ⟨hC.1, ?_, by rwa [transpose_bipartiteBlockMatrix],
    by rwa [transpose_bipartiteBlockMatrix]⟩
  rintro (i₁ | j₁) (i₂ | j₂)
  · exact Or.inl rfl
  · exact hC.2.1 i₁ j₂
  · exact hC.2.1 i₂ j₁
  · exact Or.inl rfl

/-- An `n × n` matrix `C` over `R` is a *conference matrix* (`Co_n`) if it has `0` on the diagonal,
`±1` off the diagonal, and satisfies `Cᵀ * C = (n - 1) • 1`. -/
def IsConferenceMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) : Prop :=
  (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
    Cᵀ * C = ((Fintype.card n - 1 : ℕ) : R) • (1 : Matrix n n R)

theorem isConferenceMatrix_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) : IsConferenceMatrix C ↔ (∀ i, C i i = 0) ∧
      (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        Cᵀ * C = ((Fintype.card n - 1 : ℕ) : R) • (1 : Matrix n n R) := by rfl

@[simp, grind =]
theorem isConferenceMatrix_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} : IsConferenceMatrix C ↔ (∀ i, C i i = 0) ∧
      (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
        Cᵀ * C = ((Fintype.card n - 1 : ℕ) : R) • (1 : Matrix n n R) := by rfl

/-- Zero-diagonal projection of `IsConferenceMatrix`. -/
theorem IsConferenceMatrix.diag_eq_zero {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsConferenceMatrix C) (i : n) : C i i = 0 := by exact hC.1 i

/-- Off-diagonal `(±1)` projection of `IsConferenceMatrix`. -/
theorem IsConferenceMatrix.ne_diag_dichotomy {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsConferenceMatrix C) {i j : n} (hij : i ≠ j) :
    C i j = 1 ∨ C i j = -1 := by exact hC.2.1 i j hij

/-- Column orthogonality projection `Cᵀ * C = (n - 1) • 1` of `IsConferenceMatrix`. -/
theorem IsConferenceMatrix.transpose_mul {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsConferenceMatrix C) :
    Cᵀ * C = ((Fintype.card n - 1 : ℕ) : R) • (1 : Matrix n n R) := by exact hC.2.2

/-- Every entry of a conference matrix lies in `{0, 1, -1}`. -/
theorem IsConferenceMatrix.entry_dichotomy {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : IsConferenceMatrix C) (i j : n) :
    C i j = 0 ∨ C i j = 1 ∨ C i j = -1 := by
  by_cases hij : i = j
  · subst hij; exact Or.inl (hC.1 i)
  · exact Or.inr (hC.2.1 i j hij)

/-- Over `ℝ`, every conference matrix of order `≥ 2` satisfies
`IsOrthogonalSignedWith (Fintype.card n - 1)`. -/
theorem IsConferenceMatrix.isOrthogonalSignedWith {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsConferenceMatrix C) (hn : 2 ≤ Fintype.card n) :
    IsOrthogonalSignedWith (Fintype.card n - 1) C := by
  exact isOrthogonalSignedWith_of_transpose_mul (by omega) hC.entry_dichotomy hC.2.2

/-- Over `ℝ`, every conference matrix satisfies row orthogonality `C * Cᵀ = (n - 1) • 1`. -/
theorem IsConferenceMatrix.mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsConferenceMatrix C) :
    C * Cᵀ = ((Fintype.card n - 1 : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
  by_cases hn : 2 ≤ Fintype.card n
  · exact (hC.isOrthogonalSignedWith hn).2.2.1
  · have hle : Fintype.card n ≤ 1 := by omega
    have hsub : Fintype.card n - 1 = 0 := by omega
    have hzero : C = 0 := Matrix.ext fun i j ↦ by
      rcases Fintype.card_le_one_iff.mp hle i j with rfl; exact hC.1 i
    simp [hsub, hzero]

/-- Over `ℝ`, the transpose of a conference matrix is a conference matrix. -/
theorem IsConferenceMatrix.transpose {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsConferenceMatrix C) : IsConferenceMatrix Cᵀ := by
  exact ⟨fun i ↦ hC.1 i, fun i j hij ↦ hC.2.1 j i hij.symm, by simpa using hC.mul_transpose⟩

/-- Over `ℝ`, a real Hadamard matrix `C : Matrix n n ℝ` on a nonempty index type `n` satisfies
`IsOrthogonalSignedWith (Fintype.card n) C`. -/
theorem isOrthogonalSignedWith_of_isHadamard_real {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {C : Matrix n n ℝ} (hC : C.IsHadamard) :
    IsOrthogonalSignedWith (Fintype.card n) C := by
  exact ⟨Fintype.card_pos,
    fun i j ↦ Or.inr (Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hC.apply_mem i j)),
    by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_conjTranspose,
    by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.conjTranspose_mul⟩

/-- Characterization of real Hadamard matrices via `(±1)` entries and `IsOrthogonalSignedWith`. -/
theorem isHadamard_real_iff_entry_and_isOrthogonalSignedWith {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ} : C.IsHadamard ↔
      (∀ i j, C i j = 1 ∨ C i j = -1) ∧ IsOrthogonalSignedWith (Fintype.card n) C := by
  exact ⟨fun hC ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hC.apply_mem i j),
      isOrthogonalSignedWith_of_isHadamard_real hC⟩,
    fun ⟨hpm, horth⟩ ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j),
      by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using horth.2.2.1,
      by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using horth.2.2.2⟩⟩

end OrthogonalAndBlockMatrices

/-! ### Spectral Evaluation, Minimal Polynomials, and Roots of Orthogonal Block Matrices -/

section SpectralPolynomialIdentities

private lemma aeval_diagonal_real {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (p : ℝ[X]) : Polynomial.aeval (Matrix.diagonal d) p =
      Matrix.diagonal (fun i ↦ Polynomial.eval (d i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]; ext i j
    by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Matrix.diagonal_pow]; ext i j
    by_cases hij : i = j <;>
      simp [hij, Algebra.algebraMap_eq_smul_one, Polynomial.eval_monomial]

/-- For a real symmetric matrix `A : Matrix V V ℝ` and polynomial `p : ℝ[X]`, `aeval A p = 0` holds
if and only if `p` vanishes at every eigenvalue in `spectrum ℝ A`. -/
theorem aeval_eq_zero_iff_forall_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (p : ℝ[X]) :
    Polynomial.aeval A p = 0 ↔ ∀ μ ∈ spectrum ℝ A, Polynomial.eval μ p = 0 := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.eq
  let Φ : Matrix V V ℝ ≃ₐ[ℝ] Matrix V V ℝ :=
    (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hHerm.eigenvectorUnitary).toAlgEquiv
  have hspec : A = Φ (Matrix.diagonal hHerm.eigenvalues) := by
    simpa [Φ] using hHerm.spectral_theorem
  have haeval : Polynomial.aeval A p =
      Φ (Matrix.diagonal (fun i ↦ Polynomial.eval (hHerm.eigenvalues i) p)) := by
    conv_lhs => rw [hspec]
    change Polynomial.aeval (Φ.toAlgHom (Matrix.diagonal hHerm.eigenvalues)) p =
      Φ.toAlgHom (Matrix.diagonal (fun i ↦ Polynomial.eval (hHerm.eigenvalues i) p))
    rw [Polynomial.aeval_algHom_apply, aeval_diagonal_real]
  rw [haeval, map_eq_zero_iff Φ Φ.injective, Matrix.diagonal_eq_zero, funext_iff,
    hHerm.spectrum_real_eq_range_eigenvalues]; simp

/-- If `C : Matrix n n ℝ` satisfies `IsOrthogonalSignedWith α C`, then the characteristic roots of
`bipartiteBlockMatrix C` consist of `√α` with multiplicity `|n|` and `-√α` with multiplicity `|n|`.
-/
theorem IsOrthogonalSignedWith.roots_charpoly_bipartiteBlockMatrix {n : Type*} [Fintype n]
    [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ} (hC : IsOrthogonalSignedWith α C) :
    (bipartiteBlockMatrix C).charpoly.roots =
      Multiset.replicate (Fintype.card n) (Real.sqrt α) +
        Multiset.replicate (Fintype.card n) (-Real.sqrt α) := by
  have hsymm : (bipartiteBlockMatrix C).IsSymm := isSymm_bipartiteBlockMatrix C
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hC.1
  let r : ℝ := Real.sqrt α
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hα_pos
  have hr_ne : r ≠ -r := by linarith
  have hsq : Polynomial.aeval (bipartiteBlockMatrix C)
      (Polynomial.X ^ 2 - Polynomial.C (α : ℝ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_eq_zero]; exact hC.sq_bipartiteBlockMatrix
  have hmem_roots : ∀ μ ∈ (bipartiteBlockMatrix C).charpoly.roots, μ = r ∨ μ = -r := fun μ hμ ↦ by
    have hev := (aeval_eq_zero_iff_forall_mem_spectrum hsymm _).mp hsq μ
      ((Matrix.mem_spectrum_iff_mem_roots_charpoly _ μ).mpr hμ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hev
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hev, Real.sq_sqrt hα_pos.le])
  let a : ℕ := (bipartiteBlockMatrix C).charpoly.roots.count r
  let b : ℕ := (bipartiteBlockMatrix C).charpoly.roots.count (-r)
  have hdecomp : (bipartiteBlockMatrix C).charpoly.roots =
      Multiset.replicate a r + Multiset.replicate b (-r) := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxr : x = r
    · subst hxr; simp [a, hr_ne.symm]
    · by_cases hxnr : x = -r
      · subst hxnr; simp [b, hr_ne]
      · simp [Ne.symm hxr, Ne.symm hxnr,
          Multiset.count_eq_zero.mpr fun hx ↦ (hmem_roots x hx).elim hxr hxnr]
  have hcard : a + b = 2 * Fintype.card n := by
    have hc := hsymm.card_roots_charpoly_eq_card
    rw [hdecomp, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
      Fintype.card_sum] at hc; omega
  have hsum : (a : ℝ) * r + (b : ℝ) * (-r) = 0 := by
    have htr := Matrix.trace_eq_sum_roots_charpoly_of_splits hsymm.splits_charpoly_real
    rw [trace_bipartiteBlockMatrix, hdecomp, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at htr; exact htr.symm
  have hab_real : (a : ℝ) = (b : ℝ) := by
    rcases mul_eq_zero.mp (show ((a : ℝ) - (b : ℝ)) * r = 0 by linarith) with h0 | h0 <;> linarith
  have hab : a = b := Nat.cast_inj.mp hab_real
  rw [hdecomp, show a = Fintype.card n by omega, show b = Fintype.card n by omega]

/-- The minimal polynomial of any real symmetric matrix `A : Matrix V V ℝ` is the monic product of
`(X - C μ)` over its distinct eigenvalues `A.charpoly.roots.toFinset`. -/
theorem minpoly_of_isSymm_real {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) :
    minpoly ℝ A = ∏ μ ∈ A.charpoly.roots.toFinset, (Polynomial.X - Polynomial.C μ) := by
  classical
  let S : Finset ℝ := A.charpoly.roots.toFinset
  let q : ℝ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun μ _ ↦ Polynomial.monic_X_sub_C μ
  have hmin_monic : (minpoly ℝ A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have hq_aeval : Polynomial.aeval A q = 0 := by
    rw [aeval_eq_zero_iff_forall_mem_spectrum hA]; intro μ hμ; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero
      (Multiset.mem_toFinset.mpr ((Matrix.mem_spectrum_iff_mem_roots_charpoly A μ).mp hμ))
      (by simp)
  have hdvd₁ : minpoly ℝ A ∣ q := minpoly.dvd ℝ A hq_aeval
  have hdvd₂ : q ∣ minpoly ℝ A := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hxy))) fun μ hμ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact (aeval_eq_zero_iff_forall_mem_spectrum hA (minpoly ℝ A)).mp (minpoly.aeval ℝ A) μ
      ((Matrix.mem_spectrum_iff_mem_roots_charpoly A μ).mpr (Multiset.mem_toFinset.mp hμ))
  exact Polynomial.eq_of_monic_of_associated hmin_monic hq_monic
    (associated_of_dvd_dvd hdvd₁ hdvd₂)

/-- For a real symmetric matrix `A`, `(A - λ • 1) * (A - μ • 1) = 0` holds if and only if
`spectrum ℝ A ⊆ {λ, μ}`. -/
theorem mul_sub_smul_eq_zero_iff_spectrum_subset {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (lam mu : ℝ) :
    (A - lam • (1 : Matrix V V ℝ)) * (A - mu • (1 : Matrix V V ℝ)) = 0 ↔
      spectrum ℝ A ⊆ {lam, mu} := by
  have haeval :
      Polynomial.aeval A ((Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu)) =
        (A - lam • (1 : Matrix V V ℝ)) * (A - mu • (1 : Matrix V V ℝ)) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← haeval, aeval_eq_zero_iff_forall_mem_spectrum hA]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by rcases h hx with rfl | rfl <;> simp⟩
  have hx0 := h x hx
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hx0; exact hx0

/-- Expanded quadratic annihilating identity `A ^ 2 - (λ + μ) • A + (λ * μ) • 1 = 0` for a real
symmetric matrix whose spectrum is contained in `{λ, μ}`. -/
theorem sq_sub_add_smul_add_mul_smul_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {lam mu : ℝ} (hsp : spectrum ℝ A ⊆ {lam, mu}) :
    A ^ 2 - (lam + mu) • A + (lam * mu) • (1 : Matrix V V ℝ) = 0 := by
  have hprod := (mul_sub_smul_eq_zero_iff_spectrum_subset hA lam mu).mpr hsp
  have hexp : A ^ 2 - (lam + mu) • A + (lam * mu) • (1 : Matrix V V ℝ) =
      (A - lam • (1 : Matrix V V ℝ)) * (A - mu • (1 : Matrix V V ℝ)) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_mul_smul_comm, mul_one, ← sq, add_smul]; abel
  rw [hexp, hprod]

/-- If `A` is real symmetric and `spectrum ℝ A = {λ, μ}` with `λ ≠ μ`, then
`minpoly ℝ A = (X - C λ) * (X - C μ)`. -/
theorem minpoly_of_isSymm_spectrum_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {lam mu : ℝ} (hne : lam ≠ mu)
    (hsp : spectrum ℝ A = {lam, mu}) :
    minpoly ℝ A = (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) := by
  classical
  rw [minpoly_of_isSymm_real hA]
  have hfin : A.charpoly.roots.toFinset = {lam, mu} := by
    ext x; rw [Multiset.mem_toFinset, ← Matrix.mem_spectrum_iff_mem_roots_charpoly, hsp]; simp
  rw [hfin, Finset.prod_pair hne]

/-- Quadratic minimal polynomial of `signedAdjMatrix G s ℝ` when `signedSpectrum G s = {λ, μ}` with
`λ ≠ μ`. -/
theorem minpoly_signedAdjMatrix_of_signedSpectrum_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ} {lam mu : ℝ} (hne : lam ≠ mu)
    (hsp : signedSpectrum G s = {lam, mu}) : minpoly ℝ (signedAdjMatrix G s ℝ) =
      (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) := by
  exact minpoly_of_isSymm_spectrum_eq_pair (isSymm_signedAdjMatrix G s ℝ) hne hsp

/-- A finite signed graph `(G, s)` has two distinct eigenvalues if and only if
`signedAdjMatrix G s ℝ ≠ 0` and `signedAdjMatrix G s ℝ` satisfies a monic quadratic equation
`A ^ 2 + a • A + b • 1 = 0`. -/
theorem hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : G.EdgeLabeling ℤˣ) : HasTwoDistinctSignedEigenvalues G s ↔
      signedAdjMatrix G s ℝ ≠ 0 ∧ ∃ a b : ℝ, (signedAdjMatrix G s ℝ) ^ 2 +
        a • signedAdjMatrix G s ℝ + b • (1 : Matrix V V ℝ) = 0 := by
  have hsymm : (signedAdjMatrix G s ℝ).IsSymm := isSymm_signedAdjMatrix G s ℝ
  have hHerm : (signedAdjMatrix G s ℝ).IsHermitian := isHermitian_signedAdjMatrix_real G s
  constructor
  · intro h2
    obtain ⟨lam, mu, _, hsp⟩ := Set.ncard_eq_two.mp h2
    have hA_ne : signedAdjMatrix G s ℝ ≠ 0 := fun h0 ↦ by
      have hsub : signedSpectrum G s ⊆ {0} := fun x hx ↦ by
        rw [signedSpectrum_def, h0] at hx
        have hmem := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx
        rw [Matrix.charpoly_zero, Polynomial.IsRoot.def, Polynomial.eval_pow,
          Polynomial.eval_X] at hmem; exact eq_zero_of_pow_eq_zero hmem
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      rw [h2, Set.ncard_singleton] at hle; omega
    refine ⟨hA_ne, -(lam + mu), lam * mu, ?_⟩
    have hq := sq_sub_add_smul_add_mul_smul_eq_zero hsymm hsp.subset
    rwa [neg_smul, ← sub_eq_add_neg]
  · rintro ⟨hA_ne, a, b, hquad⟩
    have hneV : Nonempty V := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      exact hA_ne (Matrix.ext fun i ↦ isEmptyElim i)
    obtain ⟨v₀⟩ := hneV; have : Nonempty V := ⟨v₀⟩
    let r₁ : ℝ := hHerm.eigenvalues v₀; let r₂ : ℝ := -a - r₁
    have hr₁_mem : r₁ ∈ spectrum ℝ (signedAdjMatrix G s ℝ) := hHerm.eigenvalues_mem_spectrum_real v₀
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
    have hp_aeval : Polynomial.aeval (signedAdjMatrix G s ℝ) p = 0 := by
      simpa [p, Algebra.algebraMap_eq_smul_one] using hquad
    have hr₁_root : r₁ ^ 2 + a * r₁ + b = 0 := by
      simpa [p] using (aeval_eq_zero_iff_forall_mem_spectrum hsymm p).mp hp_aeval r₁ hr₁_mem
    have hsub : spectrum ℝ (signedAdjMatrix G s ℝ) ⊆ {r₁, r₂} := fun x hx ↦ by
      have hx_root : x ^ 2 + a * x + b = 0 := by
        simpa [p] using (aeval_eq_zero_iff_forall_mem_spectrum hsymm p).mp hp_aeval x hx
      have hfac : (x - r₁) * (x - r₂) = 0 := by dsimp only [r₂]; linarith
      exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
    have hle2 : (spectrum ℝ (signedAdjMatrix G s ℝ)).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub ((Set.finite_singleton r₂).insert r₁)).trans
        ((Set.ncard_insert_le r₁ {r₂}).trans (by simp))
    have hfin_sp : (spectrum ℝ (signedAdjMatrix G s ℝ)).Finite :=
      hHerm.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _
    have hpos : 0 < (spectrum ℝ (signedAdjMatrix G s ℝ)).ncard :=
      (Set.ncard_pos hfin_sp).mpr ⟨r₁, hr₁_mem⟩
    have hne1 : (spectrum ℝ (signedAdjMatrix G s ℝ)).ncard ≠ 1 := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
      have heig : ∀ v : V, hHerm.eigenvalues v = c := fun v ↦
        Set.mem_singleton_iff.mp (hc ▸ hHerm.eigenvalues_mem_spectrum_real v)
      have htr := hHerm.trace_eq_sum_eigenvalues
      simp only [trace_signedAdjMatrix, heig, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at htr
      have hc0 : c = 0 :=
        (mul_eq_zero.mp htr.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact hA_ne (hHerm.eigenvalues_eq_zero_iff.mp (funext fun v ↦ (heig v).trans hc0))
    rw [hasTwoDistinctSignedEigenvalues_def, signedSpectrum_def]; omega

end SpectralPolynomialIdentities

/-! ### Switching Invariance, Switching-Class Enumeration, and Regularity -/

section SwitchingAndRegularity

/-- Diagonal `±1` conjugation formula for `signedAdjMatrix` under vertex-set switching
`SimpleGraph.switchSet`. -/
theorem signedAdjMatrix_switchSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) (S : Finset V) (R : Type*) [Ring R] :
    signedAdjMatrix G (SimpleGraph.switchSet s S) R =
      Matrix.diagonal (fun x ↦ if x ∈ S then (-1 : R) else 1) * signedAdjMatrix G s R *
        Matrix.diagonal (fun x ↦ if x ∈ S then (-1 : R) else 1) := by
  ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : G.Adj u v
  · classical
    rw [signedAdjMatrix_apply_of_adj _ R h, signedAdjMatrix_apply_of_adj s R h,
      SimpleGraph.switchSet_get]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  · rw [signedAdjMatrix_apply_of_not_adj _ R h, signedAdjMatrix_apply_of_not_adj s R h]; simp

/-- Diagonal `±1` conjugation formula for `signedAdjMatrix` under single-vertex switching
`SimpleGraph.switchVertex`. -/
theorem signedAdjMatrix_switchVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) (v : V) (R : Type*) [Ring R] :
    signedAdjMatrix G (SimpleGraph.switchVertex s v) R =
      Matrix.diagonal (fun x ↦ if x = v then (-1 : R) else 1) * signedAdjMatrix G s R *
        Matrix.diagonal (fun x ↦ if x = v then (-1 : R) else 1) := by
  simpa [SimpleGraph.switchSet_singleton] using signedAdjMatrix_switchSet G s {v} R

/-- Switching-equivalent signatures have identical characteristic polynomials over any commutative
ring `R`. -/
theorem charpoly_signedAdjMatrix_of_isSwitchingEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv s s')
    (R : Type*) [CommRing R] :
    (signedAdjMatrix G s R).charpoly = (signedAdjMatrix G s' R).charpoly := by
  obtain ⟨S, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  let D : Matrix V V R := Matrix.diagonal (fun x ↦ if x ∈ S then (-1 : R) else 1)
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext x; split_ifs <;> simp
  rw [signedAdjMatrix_switchSet, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-- Switching-equivalent signatures have identical ordered real eigenvalues `signedEigenvalues`. -/
theorem signedEigenvalues_of_isSwitchingEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv s s') :
    signedEigenvalues G s = signedEigenvalues G s' := by
  obtain ⟨S, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  let d : V → ℝ := fun x ↦ if x ∈ S then -1 else 1
  have hd : ∀ v, d v = 1 ∨ d v = -1 := fun v ↦ by dsimp [d]; split_ifs <;> simp
  have hH : (signedAdjMatrix G s ℝ).IsHermitian := isHermitian_signedAdjMatrix_real G s
  have hHS : (signedAdjMatrix G (SimpleGraph.switchSet s S) ℝ).IsHermitian :=
    isHermitian_signedAdjMatrix_real G (SimpleGraph.switchSet s S)
  ext i
  have hconj := hH.eigenvalues₀_conj_diagonal_sign hd i
  have heig : hHS.eigenvalues = (hH.conj_diagonal d).eigenvalues :=
    (hHS.eigenvalues_eq_eigenvalues_iff (hH.conj_diagonal d)).mpr
      (by rw [signedAdjMatrix_switchSet G s S ℝ])
  have h0 : signedEigenvalues G (SimpleGraph.switchSet s S) i =
      (hH.conj_diagonal d).eigenvalues₀ i := by
    rw [signedEigenvalues_def, ← hHS.eigenvalues_apply_equivOfCardEq,
      ← (hH.conj_diagonal d).eigenvalues_apply_equivOfCardEq]; exact congrFun heig _
  exact (h0.trans hconj).symm

/-- Switching-equivalent signatures have identical `signedSpectrum`. -/
theorem signedSpectrum_of_isSwitchingEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv s s') :
    signedSpectrum G s = signedSpectrum G s' := by
  rw [signedSpectrum_eq_range_signedEigenvalues, signedSpectrum_eq_range_signedEigenvalues,
    signedEigenvalues_of_isSwitchingEquiv h]

/-- Switching equivalence preserves `HasTwoDistinctSignedEigenvalues`. -/
theorem hasTwoDistinctSignedEigenvalues_of_isSwitchingEquiv_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ}
    (h : SimpleGraph.IsSwitchingEquiv s s') :
    HasTwoDistinctSignedEigenvalues G s ↔ HasTwoDistinctSignedEigenvalues G s' := by
  rw [hasTwoDistinctSignedEigenvalues_def, hasTwoDistinctSignedEigenvalues_def,
    signedSpectrum_of_isSwitchingEquiv h]

/-- Switching equivalence preserves `IsOrthogonalSignedGraph`. -/
theorem isOrthogonalSignedGraph_of_isSwitchingEquiv_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s s' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv s s') :
    IsOrthogonalSignedGraph G s ↔ IsOrthogonalSignedGraph G s' := by
  suffices ∀ {τ₁ τ₂ : G.EdgeLabeling ℤˣ}, SimpleGraph.IsSwitchingEquiv τ₁ τ₂ →
      IsOrthogonalSignedGraph G τ₁ → IsOrthogonalSignedGraph G τ₂ from ⟨this h, this h.symm⟩
  intro τ₁ τ₂ hτ ⟨α, hα⟩
  obtain ⟨S, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hτ
  refine ⟨α, isOrthogonalSignedWith_of_mul_transpose hα.1
    (signedAdjMatrix_entry_dichotomy G _ ℝ) ?_⟩
  let D : Matrix V V ℝ := Matrix.diagonal (fun x ↦ if x ∈ S then (-1 : ℝ) else 1)
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext x; split_ifs <;> simp
  have hsq : signedAdjMatrix G τ₁ ℝ * signedAdjMatrix G τ₁ ℝ = (α : ℝ) • 1 := by
    simpa [transpose_signedAdjMatrix] using hα.2.2.1
  rw [transpose_signedAdjMatrix, signedAdjMatrix_switchSet G τ₁ S ℝ]
  change (D * signedAdjMatrix G τ₁ ℝ * D) * (D * signedAdjMatrix G τ₁ ℝ * D) = (α : ℝ) • 1
  calc
    (D * signedAdjMatrix G τ₁ ℝ * D) * (D * signedAdjMatrix G τ₁ ℝ * D)
        = D * (signedAdjMatrix G τ₁ ℝ * (D * D) * signedAdjMatrix G τ₁ ℝ) * D := by
          simp only [Matrix.mul_assoc]
    _ = D * ((α : ℝ) • 1) * D := by rw [hDD, Matrix.mul_one, hsq]
    _ = (α : ℝ) • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hDD]

/-- The setoid on `G.EdgeLabeling ℤˣ` generated by vertex-switching equivalence
`SimpleGraph.IsSwitchingEquiv`. -/
def switchingSetoid {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Setoid (G.EdgeLabeling ℤˣ) where
  r := SimpleGraph.IsSwitchingEquiv
  iseqv := ⟨SimpleGraph.isSwitchingEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
theorem switchingSetoid_rel {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (s s' : G.EdgeLabeling ℤˣ) :
    (switchingSetoid G).r s s' ↔ SimpleGraph.IsSwitchingEquiv s s' := by rfl

section SwitchingEnumeration

variable {V : Type*} [Fintype V] [DecidableEq V]

private def signToZModTwo (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1
private def zmodTwoToSign (x : ZMod 2) : ℤˣ := if x = 0 then 1 else -1

private lemma zmodTwoToSign_signToZModTwo (u : ℤˣ) : zmodTwoToSign (signToZModTwo u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma signToZModTwo_zmodTwoToSign (x : ZMod 2) : signToZModTwo (zmodTwoToSign x) = x := by
  fin_cases x <;> rfl

private lemma signToZModTwo_neg (u : ℤˣ) : signToZModTwo (-u) = signToZModTwo u + 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private def edgeLabelingEquivZModTwo (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.EdgeLabeling ℤˣ ≃ (G.edgeFinset → ZMod 2) where
  toFun σ e := signToZModTwo (σ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩)
  invFun f e := zmodTwoToSign (f ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩)
  left_inv σ := funext fun e ↦ zmodTwoToSign_signToZModTwo (σ e)
  right_inv f := funext fun e ↦ signToZModTwo_zmodTwoToSign (f e)

private def modTwoCoboundary (G : SimpleGraph V) [Fintype G.edgeSet] :
    (V → ZMod 2) →ₗ[ZMod 2] (G.edgeFinset → ZMod 2) where
  toFun g e := ∑ v : V, if v ∈ e.1 then g v else 0
  map_add' f g := by
    ext e; simp only [Pi.add_apply, apply_ite₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

private lemma modTwoCoboundary_sym2 {G : SimpleGraph V} [Fintype G.edgeSet]
    (g : V → ZMod 2) {u w : V} (hadj : G.Adj u w) :
    modTwoCoboundary G g ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr hadj⟩ = g u + g w := by
  have hne : u ≠ w := G.ne_of_adj hadj
  change (∑ v : V, if v ∈ s(u, w) then g v else 0) = g u + g w
  have hsplit : ∀ v : V, (if v ∈ s(u, w) then g v else 0) =
      (if v = u then g u else 0) + (if v = w then g w else 0) := fun v ↦ by
    simp only [Sym2.mem_iff]
    by_cases hvu : v = u <;> by_cases hvw : v = w
    · exact (hne (hvu.symm.trans hvw)).elim
    · subst hvu; simp [hvw]
    · subst hvw; simp [hvu]
    · simp [hvu, hvw]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

private lemma edgeLabelingEquivZModTwo_switchSet (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : G.EdgeLabeling ℤˣ) (S : Finset V) :
    edgeLabelingEquivZModTwo G (SimpleGraph.switchSet σ S) =
      edgeLabelingEquivZModTwo G σ +
        modTwoCoboundary G (fun v ↦ if v ∈ S then (1 : ZMod 2) else 0) := by
  classical
  ext ⟨e, he⟩; have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := he'
    change signToZModTwo (SimpleGraph.switchSet σ S ⟨s(u, w), he'⟩) =
      signToZModTwo (σ ⟨s(u, w), he'⟩) +
        modTwoCoboundary G (fun v ↦ if v ∈ S then (1 : ZMod 2) else 0) ⟨s(u, w), he⟩
    rw [SimpleGraph.switchSet_apply, modTwoCoboundary_sym2 _ hadj]
    simp only [Sym2.crosses_mk_iff, Finset.mem_coe]
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
      simp [hu, hw, CharTwo.add_self_eq_zero, signToZModTwo_neg]

private lemma isSwitchingEquiv_iff_sub_mem_range_coboundary (G : SimpleGraph V)
    [Fintype G.edgeSet] (σ σ' : G.EdgeLabeling ℤˣ) : SimpleGraph.IsSwitchingEquiv σ σ' ↔
      edgeLabelingEquivZModTwo G σ' - edgeLabelingEquivZModTwo G σ ∈
        LinearMap.range (modTwoCoboundary G) := by
  rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨fun v ↦ if v ∈ S then 1 else 0, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · subst hS; rw [edgeLabelingEquivZModTwo_switchSet, add_sub_cancel_left]
  · let S : Finset V := Finset.univ.filter fun v ↦ g v = 1
    have hg_eq : (fun v ↦ if v ∈ S then (1 : ZMod 2) else 0) = g := by
      ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize g v = x; split_ifs with h
      · exact h.symm
      · fin_cases x <;> [rfl; exact (h rfl).elim]
    refine ⟨S, (edgeLabelingEquivZModTwo G).injective ?_⟩
    rw [edgeLabelingEquivZModTwo_switchSet, hg_eq, hg, add_sub_cancel]

private noncomputable def switchingQuotientEquiv (G : SimpleGraph V) [Fintype G.edgeSet] :
    Quotient (switchingSetoid G) ≃
      ((G.edgeFinset → ZMod 2) ⧸ LinearMap.range (modTwoCoboundary G)) where
  toFun := Quotient.lift (fun σ ↦ Submodule.Quotient.mk (edgeLabelingEquivZModTwo G σ))
    (fun σ σ' h ↦ (Submodule.Quotient.eq _).mpr <|
      (isSwitchingEquiv_iff_sub_mem_range_coboundary G σ' σ).mp h.symm)
  invFun := Quotient.lift
    (fun f ↦ Quotient.mk (switchingSetoid G) ((edgeLabelingEquivZModTwo G).symm f))
    (fun f f' h ↦ Quotient.sound <| ((isSwitchingEquiv_iff_sub_mem_range_coboundary G _ _).mpr
      (by simpa using (Submodule.quotientRel_def _).mp h)).symm)
  left_inv q := Quotient.inductionOn q fun σ ↦
    congrArg (Quotient.mk (switchingSetoid G)) ((edgeLabelingEquivZModTwo G).symm_apply_apply σ)
  right_inv q := Quotient.inductionOn q fun f ↦
    congrArg Submodule.Quotient.mk ((edgeLabelingEquivZModTwo G).apply_symm_apply f)

private noncomputable def kerModTwoCoboundaryEquiv (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (modTwoCoboundary G) where
  toFun h := ⟨fun v ↦ h (G.connectedComponentMk v), by
    rw [LinearMap.mem_ker]; ext ⟨e, he⟩
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := he'
      rw [modTwoCoboundary_sym2 _ hadj, Pi.zero_apply,
        SimpleGraph.ConnectedComponent.sound hadj.reachable]
      exact CharTwo.add_self_eq_zero _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g c := Quot.liftOn c g.1 fun u w huw ↦ by
    rcases huw with ⟨p⟩
    induction p with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      have hker := congr_fun (LinearMap.mem_ker.mp g.2)
        ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      rw [modTwoCoboundary_sym2 _ hadj, Pi.zero_apply] at hker
      exact (CharTwo.add_eq_zero.mp hker).trans ih
  left_inv h := funext fun c ↦ SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) c
  right_inv _ := Subtype.ext rfl

/-- Enumeration of switching classes of signed graphs on a finite labeled graph `G` with `m` edges,
`n` vertices, and `c` connected components: there are `2 ^ (m + c - n)` switching-inequivalent
signed graphs on `G`. -/
theorem card_switchingClasses_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nat.card (Quotient (switchingSetoid G)) =
      2 ^ (G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_congr (switchingQuotientEquiv G)]
  let Q := (G.edgeFinset → ZMod 2) ⧸ LinearMap.range (modTwoCoboundary G)
  have hcardQ : Nat.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
    classical
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2]
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (modTwoCoboundary G))
  have hrn := LinearMap.finrank_range_add_finrank_ker (modTwoCoboundary G)
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (modTwoCoboundary G)) =
      Nat.card G.ConnectedComponent := by
    rw [← (kerModTwoCoboundaryEquiv G).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hquot
  rw [Module.finrank_fintype_fun_eq_card (ZMod 2), hker] at hrn
  have hle := G.card_verts_le_card_edgeFinset_add_card_connectedComponent
  rw [hcardQ, show Module.finrank (ZMod 2) Q =
      G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V by dsimp only [Q]; omega]

/-- Switching-class count expressed in terms of `G.cyclomaticNumber`. -/
theorem card_switchingClasses_eq_pow_cyclomaticNumber (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nat.card (Quotient (switchingSetoid G)) = 2 ^ G.cyclomaticNumber := by
  rw [card_switchingClasses_eq, G.cyclomaticNumber_def]

/-- Real integer-power form `2 ^ (m - n + c)` of the switching-class count on `G`. -/
theorem cast_card_switchingClasses_eq_zpow (G : SimpleGraph V) [Fintype G.edgeSet] :
    (Nat.card (Quotient (switchingSetoid G)) : ℝ) =
      (2 : ℝ) ^ ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) +
        (Nat.card G.ConnectedComponent : ℤ)) := by
  have hle := G.card_verts_le_card_edgeFinset_add_card_connectedComponent
  have hexp :
      (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + (Nat.card G.ConnectedComponent : ℤ) =
        ((G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V : ℕ) : ℤ) := by omega
  rw [card_switchingClasses_eq, hexp, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

end SwitchingEnumeration

/-- Concrete switching-class count witness on `K_4`: `|E(K_4)| = 6`, `|V(K_4)| = 4`, `c(K_4) = 1`,
giving `2 ^ (6 + 1 - 4) = 8` distinct signed switching classes. -/
theorem card_switchingClasses_completeGraph_fin_four :
    Nat.card (Quotient (switchingSetoid (SimpleGraph.completeGraph (Fin 4)))) = 8 := by
  rw [card_switchingClasses_eq_pow_cyclomaticNumber,
    SimpleGraph.cyclomaticNumber_completeGraph_fin_four]; norm_num

/-- If `(G, s)` has distinct eigenvalues `λ ≠ μ` with `signedSpectrum G s = {λ, μ}`, then every
vertex degree of `G` equals `-λ * μ`. -/
theorem HasTwoDistinctSignedEigenvalues.degree_cast_eq_neg_mul {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {s : G.EdgeLabeling ℤˣ} {lam mu : ℝ}
    (hsp : signedSpectrum G s = {lam, mu}) (v : V) : (G.degree v : ℝ) = -(lam * mu) := by
  have hvv := congr_fun (congr_fun
    (sq_sub_add_smul_add_mul_smul_eq_zero (isSymm_signedAdjMatrix G s ℝ) hsp.subset) v) v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    Matrix.zero_apply, signedAdjMatrix_apply_self, smul_eq_mul, mul_zero, sub_zero, mul_one] at hvv
  rw [signedAdjMatrix_sq_diag] at hvv; linarith

/-- Any finite signed graph `(G, s)` with exactly two distinct eigenvalues has a regular ground
graph `G` of positive degree `d ≥ 1`. -/
theorem HasTwoDistinctSignedEigenvalues.exists_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {s : G.EdgeLabeling ℤˣ}
    (h : HasTwoDistinctSignedEigenvalues G s) : ∃ d : ℕ, 1 ≤ d ∧ G.IsRegularOfDegree d := by
  obtain ⟨lam, mu, _, hsp⟩ := Set.ncard_eq_two.mp h
  have h2 := h.two_le_card_verts
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let d : ℕ := G.degree v₀
  have hreg : G.IsRegularOfDegree d := fun v ↦ Nat.cast_inj.mp
    ((HasTwoDistinctSignedEigenvalues.degree_cast_eq_neg_mul hsp v).trans
      (HasTwoDistinctSignedEigenvalues.degree_cast_eq_neg_mul hsp v₀).symm)
  refine ⟨d, ?_, hreg⟩; by_contra hd0; have hd_zero : d = 0 := by omega
  have hA0 : signedAdjMatrix G s ℝ = 0 := Matrix.ext fun u v ↦ by
    by_cases huv : G.Adj u v
    · have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rw [hreg u, hd_zero] at hpos; omega
    · exact signedAdjMatrix_apply_of_not_adj s ℝ huv
  exact ((hasTwoDistinctSignedEigenvalues_iff_exists_quad_eq G s).mp h).1 hA0

/-- If `C : Matrix V V ℝ` is a zero-diagonal symmetric matrix satisfying
`IsOrthogonalSignedWith α C`, then `groundGraphOfMatrix C hSymm` is `α`-regular. -/
theorem IsOrthogonalSignedWith.isRegularOfDegree_groundGraphOfMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {α : ℕ} {C : Matrix V V ℝ} (hSymm : IsZeroDiagSignedSymm C)
    (hOrth : IsOrthogonalSignedWith α C) [(groundGraphOfMatrix C hSymm).LocallyFinite] :
    (groundGraphOfMatrix C hSymm).IsRegularOfDegree α := by
  classical
  intro v; rw [← (groundGraphOfMatrix C hSymm).card_neighborFinset_eq_degree]
  have hfilt : (groundGraphOfMatrix C hSymm).neighborFinset v =
      Finset.univ.filter (fun w : V ↦ C v w ≠ 0) := by ext w; simp
  rw [hfilt]; exact hOrth.card_filter_ne_zero_row_eq v

/-- If `(G, s)` is a finite signed graph on a nonempty vertex set whose signed adjacency matrix
satisfies `IsOrthogonalSignedWith α (signedAdjMatrix G s ℝ)`, then its largest eigenvalue
`signedEigenvalues G s ⟨0, Fintype.card_pos⟩` equals `Real.sqrt α`. -/
theorem IsOrthogonalSignedWith.signedEigenvalues_zero_eq_sqrt {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {s : G.EdgeLabeling ℤˣ} {α : ℕ}
    (hOrth : IsOrthogonalSignedWith α (signedAdjMatrix G s ℝ)) :
    signedEigenvalues G s ⟨0, Fintype.card_pos⟩ = Real.sqrt α := by
  have hsymm : (signedAdjMatrix G s ℝ).IsSymm := isSymm_signedAdjMatrix G s ℝ
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hOrth.1
  let r : ℝ := Real.sqrt α; have hr_pos : 0 < r := Real.sqrt_pos.mpr hα_pos
  have haeval : Polynomial.aeval (signedAdjMatrix G s ℝ)
      (Polynomial.X ^ 2 - Polynomial.C (α : ℝ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_eq_zero]
    simpa [sq, transpose_signedAdjMatrix] using hOrth.2.2.1
  have heig_dich : ∀ i : Fin (Fintype.card V),
      signedEigenvalues G s i = r ∨ signedEigenvalues G s i = -r := fun i ↦ by
    have hmem : signedEigenvalues G s i ∈ spectrum ℝ (signedAdjMatrix G s ℝ) := by
      rw [← signedSpectrum_def, signedSpectrum_eq_range_signedEigenvalues]; exact ⟨i, rfl⟩
    have hev := (aeval_eq_zero_iff_forall_mem_spectrum hsymm _).mp haeval _ hmem
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hev
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hev, Real.sq_sqrt hα_pos.le])
  rcases heig_dich ⟨0, Fintype.card_pos⟩ with hpos | hneg
  · exact hpos
  · exfalso
    have hall : ∀ i : Fin (Fintype.card V), signedEigenvalues G s i = -r := fun i ↦ by
      have hle : signedEigenvalues G s i ≤ signedEigenvalues G s ⟨0, Fintype.card_pos⟩ :=
        signedEigenvalues_antitone G s (Fin.zero_le i)
      rw [hneg] at hle; rcases heig_dich i with hi | hi <;> [linarith; exact hi]
    have hsum := sum_signedEigenvalues_eq_zero G s
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

end SwitchingAndRegularity

end Papers.arxiv_1511_03511
