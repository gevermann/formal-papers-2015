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

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_1511_03511.BipartiteTwoEigenvalues

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Ramanujan Graphs, Commuting Symmetric Spectra, and Complement Spectra

This module formalizes under standard Lean axioms Section 1 (Ramanujan graph definition) and
the first half of Section 4, Part 1 (*Some Ramanujan graphs*, lines 443–485) of F. Ramezani,
*On the signed graphs with two distinct eigenvalues* (`arXiv:1511.03511v5`):

1. **Simultaneous orthogonal diagonalization of commuting symmetric matrices**
   (`CommutingSymmetric`):
   - `exists_orthonormalBasis_of_isSymm_of_commute`,
     `exists_orthonormalBasis_sub_of_isSymm_of_commute`, `exists_perm_eigenvalues₀_add_of_commute`,
     and `exists_perm_eigenvalues₀_add_of_isSymm_of_commute`, plus helper infrastructure
     `roots_charpoly_eq_map_of_orthonormal` and `list_ofFn_eigenvalues₀_eq_of_roots`.
2. **Ramanujan graphs and good signatures** (`RamanujanAndGoodSignatures`):
   - `IsRamanujanGraph`, `IsRamanujan`, `IsGoodSignature`,
     `adjSpectralRadius_eq_of_isRegularOfDegree`, `adjEigenvalues_zero_eq_of_isRegularOfDegree`,
     `abs_adjEigenvalues_le_of_isRegularOfDegree`,
     `IsRamanujanGraph.abs_adjEigenvalues_le_of_isBipartite`,
     `isGoodSignature_of_isSwitchingEquiv_iff`, `Iso.isRamanujanGraph_iff`, and
     `Iso.isGoodSignature_iff`.
3. **Complement spectra and regular-complement Ramanujan criterion** (`ComplementRamanujan`):
   - Exact ordered complement eigenvalues `adjEigenvalues_compl_zero_of_regular` and
     `adjEigenvalues_compl_of_regular` (`n - 1 - k, -1 - λ_n(G), ..., -1 - λ_2(G)`), together with
     `isRamanujanGraph_compl_of_regular` and `isRamanujan_compl_of_regular`.
4. **Symmetric orthogonal signed matrices and zero-diagonal sharpness**
   (`SymmetricOrthogonalRamanujan`):
   - `sqrt_le_two_mul_sqrt_sub_one`, `not_isRamanujan_of_isRegularOfDegree_one`,
     `IsOrthogonalSignedWith.le_card_sub_one_of_isZeroDiagSignedSymm`,
     `isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix`,
     `isRamanujanGraph_and_isGoodSignature_bipartiteBlockMatrix_hadamardTwo`, and the `4 × 4`
     Kronecker counterexample `propFour_counterexample_without_zero_diag` showing that the
     zero-diagonal hypothesis cannot be omitted.

## Main declarations

* `Papers.arxiv_1511_03511.exists_orthonormalBasis_of_isSymm_of_commute`,
  `Papers.arxiv_1511_03511.exists_perm_eigenvalues₀_add_of_commute`
* `Papers.arxiv_1511_03511.IsRamanujanGraph`, `Papers.arxiv_1511_03511.IsRamanujan`,
  `Papers.arxiv_1511_03511.IsGoodSignature`
* `Papers.arxiv_1511_03511.adjEigenvalues_compl_of_regular`,
  `Papers.arxiv_1511_03511.isRamanujanGraph_compl_of_regular`
* `Papers.arxiv_1511_03511.isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix`,
  `Papers.arxiv_1511_03511.propFour_counterexample_without_zero_diag`

## Source correspondence

* Section 1 (`main.tex` lines 145–147) & Section 4 (`main.tex` lines 444–447):
  `IsRamanujanGraph`, `IsRamanujan`, `IsGoodSignature`.
* Section 4 (`main.tex` lines 453–456): `exists_orthonormalBasis_of_isSymm_of_commute`,
  `exists_perm_eigenvalues₀_add_of_commute`, `exists_perm_eigenvalues₀_add_of_isSymm_of_commute`.
* Section 4, Lemma 6 (`\label{ram}`, `main.tex` lines 458–473):
  `adjEigenvalues_compl_zero_of_regular`, `adjEigenvalues_compl_of_regular`,
  `isRamanujanGraph_compl_of_regular`.
* Section 4, Proposition 4 (`main.tex` lines 474–485):
  `IsOrthogonalSignedWith.le_card_sub_one_of_isZeroDiagSignedSymm`,
  `isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix`,
  `isRamanujanGraph_and_isGoodSignature_bipartiteBlockMatrix_hadamardTwo`,
  `propFour_counterexample_without_zero_diag`.

## Formalization notes

* Section 4, Proposition 4 (`arXiv:1511.03511v5`, `main.tex` lines 474–478): `C` must have zero
  diagonal (`IsZeroDiagSignedSymm C`); without zero diagonal, `I_2 ⊗ H_2` on `4` vertices gives a
  counterexample (`propFour_counterexample_without_zero_diag`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### 1. Simultaneous Orthogonal Diagonalization of Commuting Symmetric Matrices -/

section CommutingSymmetric

private lemma multiset_map_univ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Multiset.map e Finset.univ.val = Finset.univ.val :=
  congrArg Finset.val (Finset.map_univ_equiv e)

private lemma charpoly_eq_prod_of_orthonormalBasis_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (γ : V → ℝ)
    (heig : ∀ v : V, M *ᵥ ⇑(b v) = γ v • ⇑(b v)) :
    M.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (γ v)) := by
  let U : Matrix.unitaryGroup V ℝ :=
    ⟨(EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU : ∀ v : V, (U : Matrix V V ℝ) *ᵥ Pi.single v 1 = ⇑(b v) := fun v ↦ by
    ext i; rw [Matrix.mulVec_single_one]; rfl
  have hstarU : ∀ v : V, (star (U : Matrix V V ℝ)) *ᵥ ⇑(b v) = Pi.single v 1 := fun v ↦ by
    rw [← hU v, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  have hdiag : star (U : Matrix V V ℝ) * M * (U : Matrix V V ℝ) = Matrix.diagonal γ := by
    apply Matrix.ext_of_mulVec_single fun v ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU, heig v,
      Matrix.mulVec_smul, hstarU, Matrix.diagonal_mulVec_single]
    ext j; simp [Pi.single_apply]
  have hUU : (U : Matrix V V ℝ) * star (U : Matrix V V ℝ) = 1 := by simp
  have hchar : (star (U : Matrix V V ℝ) * M * (U : Matrix V V ℝ)).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [← hchar, hdiag, Matrix.charpoly_diagonal]

private lemma roots_charpoly_eq_map_of_orthonormalBasis_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℝ) (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V))
    (γ : V → ℝ) (heig : ∀ v : V, M *ᵥ ⇑(b v) = γ v • ⇑(b v)) :
    M.charpoly.roots = Multiset.map γ Finset.univ.val := by
  rw [charpoly_eq_prod_of_orthonormalBasis_mulVec M b γ heig, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- If `vec : ι → EuclideanSpace ℝ V` is an orthonormal family of cardinality `|ι| = |V|` with
`M *ᵥ vec i = γ i • vec i` for all `i : ι`, then `M.charpoly.roots` equals `Multiset.map γ univ`. -/
theorem roots_charpoly_eq_map_of_orthonormal {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (hcard : Fintype.card ι = Fintype.card V) (M : Matrix V V ℝ)
    {vec : ι → EuclideanSpace ℝ V} (hvec : Orthonormal ℝ vec) (γ : ι → ℝ)
    (heig : ∀ i : ι, M *ᵥ ⇑(vec i) = γ i • ⇑(vec i)) :
    M.charpoly.roots = Multiset.map γ Finset.univ.val := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    have hdeg : M.charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.roots_C]; simp
  · let bι : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V) :=
      OrthonormalBasis.mk hvec (ge_of_eq (hvec.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [finrank_euclideanSpace, hcard])))
    let e : ι ≃ V := Fintype.equivOfCardEq hcard
    let b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := bι.reindex e
    have hr := roots_charpoly_eq_map_of_orthonormalBasis_mulVec M b (γ ∘ e.symm) fun v ↦ by
      have hbv : b v = vec (e.symm v) := by simp [b, bι]
      rw [hbv]; exact heig (e.symm v)
    rw [hr, ← Multiset.map_map, multiset_map_univ_equiv e.symm]

/-- If `M : Matrix V V ℝ` is Hermitian and `L : List ℝ` is non-increasing (`L.Pairwise (· ≥ ·)`)
with `(L : Multiset ℝ) = M.charpoly.roots`, then `List.ofFn hM.eigenvalues₀ = L`. -/
theorem list_ofFn_eigenvalues₀_eq_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (L : List ℝ) (hpair : L.Pairwise (· ≥ ·))
    (hroots : M.charpoly.roots = (L : Multiset ℝ)) : List.ofFn hM.eigenvalues₀ = L := by
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hre : M.charpoly.roots.map RCLike.re = M.charpoly.roots := by simp
  rw [hre, hroots, Multiset.coe_sort, List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq]; exact hpair)] at hsort
  exact hsort.symm

private lemma eigenvalues₀_eq_of_antitone_of_roots_charpoly_eq {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (f : Fin (Fintype.card V) → ℝ) (hf : Antitone f)
    (hroots : M.charpoly.roots = Multiset.map f Finset.univ.val) : hM.eigenvalues₀ = f := by
  refine List.ofFn_inj.mp (list_ofFn_eigenvalues₀_eq_of_roots hM (List.ofFn f) ?_ ?_)
  · exact List.sortedGE_iff_pairwise.mp hf.sortedGE_ofFn
  · rw [hroots, Fin.univ_val_map]

private lemma exists_equiv_eigenvalues₀_of_roots_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (γ : V → ℝ)
    (hroots : M.charpoly.roots = Multiset.map γ Finset.univ.val) :
    ∃ σ : Fin (Fintype.card V) ≃ V, hM.eigenvalues₀ = γ ∘ σ := by
  let e₀ : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Fin (Fintype.card V) ≃ V := (Tuple.sortDesc (γ ∘ e₀)).trans e₀
  refine ⟨σ, eigenvalues₀_eq_of_antitone_of_roots_charpoly_eq hM (γ ∘ σ)
    (Tuple.antitone_sortDesc (γ ∘ e₀)) ?_⟩
  rw [← Multiset.map_map, multiset_map_univ_equiv σ, hroots]

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**: if
`A, B : Matrix V V ℝ` are symmetric and commute (`Commute A B`), there exist an orthonormal basis
`b` of `EuclideanSpace ℝ V` and eigenvalue families `α, β : V → ℝ` simultaneously diagonalizing
`A`, `B`, and `A + B` and realizing the characteristic-root multisets of `A`, `B`, and `A + B`. -/
theorem exists_orthonormalBasis_of_isSymm_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hcomm : Commute A B) :
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (α β : V → ℝ),
      (∀ v : V, A *ᵥ ⇑(b v) = α v • ⇑(b v)) ∧ (∀ v : V, B *ᵥ ⇑(b v) = β v • ⇑(b v)) ∧
      (∀ v : V, (A + B) *ᵥ ⇑(b v) = (α v + β v) • ⇑(b v)) ∧
      A.charpoly.roots = Multiset.map α Finset.univ.val ∧
      B.charpoly.roots = Multiset.map β Finset.univ.val ∧
      (A + B).charpoly.roots = Multiset.map (fun v ↦ α v + β v) Finset.univ.val := by
  classical
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  let S : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin B
  have hTsym : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hSsym : S.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
  have hTS : ∀ x : EuclideanSpace ℝ V, T (S x) = S (T x) := fun x ↦ by
    ext i; simpa only [T, S, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg (· *ᵥ ⇑x) hcomm.eq) i
  have hInv : ∀ (μ : Module.End.Eigenvalues T) (x : EuclideanSpace ℝ V),
      x ∈ Module.End.eigenspace T μ → S x ∈ Module.End.eigenspace T μ := fun μ x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢; rw [hTS x, hx, map_smul]
  let hSμ := fun μ : Module.End.Eigenvalues T ↦ hSsym.restrict_invariant (hInv μ)
  let fam := fun μ : Module.End.Eigenvalues T ↦ (hSμ μ).eigenvectorBasis rfl
  let bSigma :=
    hTsym.direct_sum_isInternal.collectedOrthonormalBasis hTsym.orthogonalFamily_eigenspaces' fam
  have hcard : Fintype.card
      (Σ μ : Module.End.Eigenvalues T, Fin (Module.finrank ℝ (Module.End.eigenspace T μ))) =
      Fintype.card V := by
    have hfr := Module.finrank_eq_card_basis bSigma.toBasis
    rwa [finrank_euclideanSpace, eq_comm] at hfr
  let e := Fintype.equivOfCardEq hcard
  let b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := bSigma.reindex e
  let α : V → ℝ := fun v ↦ (e.symm v).1.val
  let β : V → ℝ := fun v ↦ (hSμ (e.symm v).1).eigenvalues rfl (e.symm v).2
  have heigA : ∀ v : V, A *ᵥ ⇑(b v) = α v • ⇑(b v) := fun v ↦ by
    have hmem : b v ∈ Module.End.eigenspace T (e.symm v).1 := by
      simpa [b] using hTsym.direct_sum_isInternal.collectedOrthonormalBasis_mem
        hTsym.orthogonalFamily_eigenspaces' fam (e.symm v)
    have hTbv : T (b v) = α v • b v := Module.End.mem_eigenspace_iff.mp hmem
    ext i; simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
      congrFun (congrArg WithLp.ofLp hTbv) i
  have heigB : ∀ v : V, B *ᵥ ⇑(b v) = β v • ⇑(b v) := fun v ↦ by
    have hbv : b v = ((fam (e.symm v).1 (e.symm v).2 :
        Module.End.eigenspace T (e.symm v).1) : EuclideanSpace ℝ V) := by
      simp [b, bSigma, DirectSum.IsInternal.collectedOrthonormalBasis]
    have hSbv : S (b v) = β v • b v := by
      rw [hbv]; exact congrArg Subtype.val ((hSμ (e.symm v).1).apply_eigenvectorBasis rfl
        (e.symm v).2)
    ext i; simpa only [S, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
      congrFun (congrArg WithLp.ofLp hSbv) i
  have heigAB : ∀ v : V, (A + B) *ᵥ ⇑(b v) = (α v + β v) • ⇑(b v) := fun v ↦ by
    rw [Matrix.add_mulVec, heigA v, heigB v, add_smul]
  exact ⟨b, α, β, heigA, heigB, heigAB,
    roots_charpoly_eq_map_of_orthonormalBasis_mulVec A b α heigA,
    roots_charpoly_eq_map_of_orthonormalBasis_mulVec B b β heigB,
    roots_charpoly_eq_map_of_orthonormalBasis_mulVec (A + B) b _ heigAB⟩

/-- Difference companion to `exists_orthonormalBasis_of_isSymm_of_commute`. -/
theorem exists_orthonormalBasis_sub_of_isSymm_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hcomm : Commute A B) :
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (α β : V → ℝ),
      (∀ v : V, A *ᵥ ⇑(b v) = α v • ⇑(b v)) ∧ (∀ v : V, B *ᵥ ⇑(b v) = β v • ⇑(b v)) ∧
      (∀ v : V, (A - B) *ᵥ ⇑(b v) = (α v - β v) • ⇑(b v)) ∧
      A.charpoly.roots = Multiset.map α Finset.univ.val ∧
      B.charpoly.roots = Multiset.map β Finset.univ.val ∧
      (A - B).charpoly.roots = Multiset.map (fun v ↦ α v - β v) Finset.univ.val := by
  obtain ⟨b, α, β, heigA, heigB, _, hrA, hrB, _⟩ :=
    exists_orthonormalBasis_of_isSymm_of_commute hA hB hcomm
  have heigSub : ∀ v : V, (A - B) *ᵥ ⇑(b v) = (α v - β v) • ⇑(b v) := fun v ↦ by
    rw [Matrix.sub_mulVec, heigA v, heigB v, sub_smul]
  exact ⟨b, α, β, heigA, heigB, heigSub, hrA, hrB,
    roots_charpoly_eq_map_of_orthonormalBasis_mulVec (A - B) b _ heigSub⟩

/-- For commuting real Hermitian matrices `A` and `B`, `(hA.add hB).eigenvalues₀` equals the sum
of permuted `eigenvalues₀` of `A` and `B`. -/
theorem exists_perm_eigenvalues₀_add_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : Commute A B) :
    ∃ π₁ π₂ : Equiv.Perm (Fin (Fintype.card V)),
      ∀ i : Fin (Fintype.card V),
        (hA.add hB).eigenvalues₀ i = hA.eigenvalues₀ (π₁ i) + hB.eigenvalues₀ (π₂ i) := by
  obtain ⟨_, α, β, _, _, _, hrA, hrB, hrAB⟩ := exists_orthonormalBasis_of_isSymm_of_commute
    (Matrix.isHermitian_iff_isSymm.mp hA) (Matrix.isHermitian_iff_isSymm.mp hB) hcomm
  obtain ⟨σA, hσA⟩ := exists_equiv_eigenvalues₀_of_roots_charpoly_eq hA α hrA
  obtain ⟨σB, hσB⟩ := exists_equiv_eigenvalues₀_of_roots_charpoly_eq hB β hrB
  obtain ⟨σAB, hσAB⟩ := exists_equiv_eigenvalues₀_of_roots_charpoly_eq (hA.add hB) _ hrAB
  refine ⟨σAB.trans σA.symm, σAB.trans σB.symm, fun i ↦ ?_⟩
  rw [hσAB, hσA, hσB]; simp

/-- `Matrix.IsSymm` wrapper for `exists_perm_eigenvalues₀_add_of_commute`. -/
theorem exists_perm_eigenvalues₀_add_of_isSymm_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hcomm : Commute A B) :
    ∃ π₁ π₂ : Equiv.Perm (Fin (Fintype.card V)),
      ∀ i : Fin (Fintype.card V),
        ((Matrix.isHermitian_iff_isSymm.mpr hA).add
          (Matrix.isHermitian_iff_isSymm.mpr hB)).eigenvalues₀ i =
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ (π₁ i) +
            (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ (π₂ i) :=
  exists_perm_eigenvalues₀_add_of_commute (Matrix.isHermitian_iff_isSymm.mpr hA)
    (Matrix.isHermitian_iff_isSymm.mpr hB) hcomm

end CommutingSymmetric

/-! ### 2. Ramanujan Graphs and Good Signatures -/

section RamanujanAndGoodSignatures

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjEigenvalues V _ d₁ G r₁ = @SimpleGraph.adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr; rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @SimpleGraph.IsRegularOfDegree V G l₁ d ↔ @SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

private lemma signedEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : G.EdgeLabeling ℤˣ} (d₁ d₂ : DecidableEq V) :
    @signedEigenvalues V _ d₁ G s = @signedEigenvalues V _ d₂ G s := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd; rfl

/-- A finite simple graph `G` on `V` is a `d`-regular *Ramanujan graph* if `|V| ≥ 2`, `1 ≤ d`, `G`
is `d`-regular, and `λ₂(G) ≤ 2 √(d - 1)`. -/
def IsRamanujanGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop := by
  classical exact ∃ hcard : 2 ≤ Fintype.card V, 1 ≤ d ∧ G.IsRegularOfDegree d ∧
    G.adjEigenvalues ⟨1, by omega⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Definitional expansion of `IsRamanujanGraph`. -/
theorem isRamanujanGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsRamanujanGraph G d ↔ by
      classical exact ∃ hcard : 2 ≤ Fintype.card V, 1 ≤ d ∧ G.IsRegularOfDegree d ∧
        G.adjEigenvalues ⟨1, by omega⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by rfl

/-- Explicit-instance characterization of `IsRamanujanGraph`. -/
@[grind =]
theorem isRamanujanGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    IsRamanujanGraph G d ↔ ∃ hcard : 2 ≤ Fintype.card V, 1 ≤ d ∧ G.IsRegularOfDegree d ∧
      G.adjEigenvalues ⟨1, by omega⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical simp only [IsRamanujanGraph, isRegularOfDegree_congr inferInstance _,
    adjEigenvalues_congr inferInstance _ inferInstance _]

/-- A finite simple graph `G` is *Ramanujan* if `IsRamanujanGraph G d` holds for some `d : ℕ`. -/
def IsRamanujan {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∃ d : ℕ, IsRamanujanGraph G d

/-- Definitional expansion of `IsRamanujan`. -/
theorem isRamanujan_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsRamanujan G ↔ ∃ d : ℕ, IsRamanujanGraph G d := by rfl

/-- Characterization of `IsRamanujan` via `IsRamanujanGraph`. -/
@[grind =]
theorem isRamanujan_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsRamanujan G ↔ ∃ d : ℕ, IsRamanujanGraph G d := by rfl

/-- Vertex-count lower bound `2 ≤ Fintype.card V` of `IsRamanujanGraph`. -/
theorem IsRamanujanGraph.two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : IsRamanujanGraph G d) : 2 ≤ Fintype.card V := by classical exact h.1

/-- Positive-degree bound `1 ≤ d` of `IsRamanujanGraph`. -/
theorem IsRamanujanGraph.one_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : IsRamanujanGraph G d) : 1 ≤ d := by classical exact h.2.1

/-- Regularity projection of `IsRamanujanGraph`. -/
theorem IsRamanujanGraph.isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (h : IsRamanujanGraph G d) : G.IsRegularOfDegree d := by
  classical exact (isRegularOfDegree_congr _ _ d).mp h.2.2.1

/-- Second-eigenvalue Ramanujan bound projection `G.adjEigenvalues 1 ≤ 2 √(d - 1)`. -/
theorem IsRamanujanGraph.adjEigenvalues_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : IsRamanujanGraph G d) :
    G.adjEigenvalues ⟨1, lt_of_lt_of_le Nat.one_lt_two h.two_le_card⟩ ≤
      2 * Real.sqrt ((d : ℝ) - 1) := (isRamanujanGraph_iff.mp h).2.2.2

/-- Forgetful implication from `IsRamanujanGraph G d` to `IsRamanujan G`. -/
theorem IsRamanujanGraph.isRamanujan {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : IsRamanujanGraph G d) : IsRamanujan G := ⟨d, h⟩

@[simp] theorem not_isRamanujanGraph_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ¬IsRamanujanGraph G 0 := fun h ↦ by have := h.one_le_degree; omega

@[simp] theorem not_isRamanujan_bot {V : Type*} [Fintype V] : ¬IsRamanujan (⊥ : SimpleGraph V) := by
  rintro ⟨d, hd⟩; classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two hd.two_le_card)
  have hdeg := hd.isRegularOfDegree v₀; simp only [SimpleGraph.bot_degree] at hdeg
  have := hd.one_le_degree; omega

/-- On a Ramanujan graph, the regularity degree `d` is uniquely determined. -/
theorem IsRamanujanGraph.degree_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d d' : ℕ} (h : IsRamanujanGraph G d) (h' : G.IsRegularOfDegree d') :
    d = d' := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two h.two_le_card)
  exact (h.isRegularOfDegree v₀).symm.trans (h' v₀)

/-- Graph isomorphisms preserve and reflect `IsRamanujanGraph`. -/
theorem Iso.isRamanujanGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    IsRamanujanGraph G d ↔ IsRamanujanGraph H d := by
  classical
  rw [Papers.arxiv_1511_03511.isRamanujanGraph_iff,
    Papers.arxiv_1511_03511.isRamanujanGraph_iff]
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hr : G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d :=
    ⟨fun h w ↦ by rw [← e.apply_symm_apply w, e.degree_eq]; exact h (e.symm w),
      fun h v ↦ by rw [← e.degree_eq v]; exact h (e v)⟩
  have heig : ∀ (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W),
      G.adjEigenvalues ⟨1, by omega⟩ = H.adjEigenvalues ⟨1, by omega⟩ := fun _ _ ↦
    (congrFun e.adjEigenvalues_eq ⟨1, by omega⟩).trans (congrArg H.adjEigenvalues (Fin.ext rfl))
  exact ⟨fun ⟨hV, hd1, hG, hl⟩ ↦ ⟨hc ▸ hV, hd1, hr.mp hG, heig hV (hc ▸ hV) ▸ hl⟩,
    fun ⟨hW, hd1, hH, hl⟩ ↦ ⟨hc.symm ▸ hW, hd1, hr.mpr hH, (heig (hc.symm ▸ hW) hW).symm ▸ hl⟩⟩

/-- Graph isomorphisms preserve and reflect `IsRamanujan`. -/
theorem Iso.isRamanujan_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : IsRamanujan G ↔ IsRamanujan H :=
  exists_congr fun _ ↦ Iso.isRamanujanGraph_iff e

/-- For any `d`-regular finite simple graph `G` on nonempty `V`, `G.adjSpectralRadius = d`. -/
theorem adjSpectralRadius_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have heig : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) = (d : ℝ) • Function.const V (1 : ℝ) := by
    ext v; rw [SimpleGraph.adjMatrix_mulVec_const_apply, hReg v]; simp
  rw [SimpleGraph.adjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig

/-- For any `d`-regular finite simple graph `G` on nonempty `V`, `G.adjEigenvalues 0 = d`. -/
theorem adjEigenvalues_zero_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d)
    (hne : 0 < Fintype.card V) : G.adjEigenvalues ⟨0, hne⟩ = (d : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hne
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact adjSpectralRadius_eq_of_isRegularOfDegree hReg

/-- The top adjacency eigenvalue of a `d`-regular Ramanujan graph equals `d`. -/
theorem IsRamanujanGraph.adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : IsRamanujanGraph G d) :
    G.adjEigenvalues ⟨0, lt_of_lt_of_le Nat.zero_lt_two h.two_le_card⟩ = (d : ℝ) :=
  adjEigenvalues_zero_eq_of_isRegularOfDegree h.isRegularOfDegree _

/-- Every adjacency eigenvalue of a `d`-regular finite simple graph satisfies `|λᵢ(G)| ≤ d`. -/
theorem abs_adjEigenvalues_le_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) : |G.adjEigenvalues i| ≤ (d : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp i.pos
  exact (G.abs_adjEigenvalues_le_adjSpectralRadius i).trans_eq
    (adjSpectralRadius_eq_of_isRegularOfDegree hReg)

/-- Lower bound `-(d : ℝ) ≤ G.adjEigenvalues i` for any `d`-regular graph `G`. -/
theorem neg_le_adjEigenvalues_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) : -(d : ℝ) ≤ G.adjEigenvalues i :=
  neg_le.mp ((neg_le_abs _).trans (abs_adjEigenvalues_le_of_isRegularOfDegree hReg i))

/-- Upper bound `G.adjEigenvalues i ≤ d` for any `d`-regular graph `G`. -/
theorem adjEigenvalues_le_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hReg : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) : G.adjEigenvalues i ≤ (d : ℝ) :=
  (le_abs_self _).trans (abs_adjEigenvalues_le_of_isRegularOfDegree hReg i)

/-- **Two-sided bipartite Ramanujan bound**: if `G` is bipartite and `IsRamanujanGraph G d`, then
every interior eigenvalue `G.adjEigenvalues i` (`0 < i` and `i + 1 < |V|`) satisfies
`|G.adjEigenvalues i| ≤ 2 √(d - 1)`. -/
theorem IsRamanujanGraph.abs_adjEigenvalues_le_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hBip : G.IsBipartite) (hRam : IsRamanujanGraph G d)
    {i : Fin (Fintype.card V)} (hi₀ : 0 < (i : ℕ)) (hi₁ : (i : ℕ) + 1 < Fintype.card V) :
    |G.adjEigenvalues i| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  have hcard := hRam.two_le_card
  let idx₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hup := (G.adjEigenvalues_antitone (show idx₁ ≤ i from hi₀)).trans hRam.adjEigenvalues_one_le
  have hrev_ge : idx₁ ≤ Fin.rev i := Fin.le_iff_val_le_val.mpr (by simp [idx₁, Fin.rev]; omega)
  have hlow : -G.adjEigenvalues i ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
    rw [← hBip.adjEigenvalues_rev i]
    exact (G.adjEigenvalues_antitone hrev_ge).trans hRam.adjEigenvalues_one_le
  exact abs_le.mpr ⟨neg_le.mp hlow, hup⟩

/-- A signature `s : G.EdgeLabeling ℤˣ` on `G` is a *good signature* for degree `d` (Bilu–Linial)
if `|V| > 0`, `1 ≤ d`, and `λ₁(A^s) ≤ 2 √(d - 1)`. -/
def IsGoodSignature {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (s : G.EdgeLabeling ℤˣ) : Prop := by
  classical exact ∃ hne : 0 < Fintype.card V, 1 ≤ d ∧
    signedEigenvalues G s ⟨0, hne⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Definitional expansion of `IsGoodSignature`. -/
theorem isGoodSignature_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (s : G.EdgeLabeling ℤˣ) : IsGoodSignature G d s ↔ by
      classical exact ∃ hne : 0 < Fintype.card V, 1 ≤ d ∧
        signedEigenvalues G s ⟨0, hne⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by rfl

/-- Explicit-instance characterization of `IsGoodSignature`. -/
@[grind =]
theorem isGoodSignature_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {s : G.EdgeLabeling ℤˣ} :
    IsGoodSignature G d s ↔ ∃ hne : 0 < Fintype.card V, 1 ≤ d ∧
      signedEigenvalues G s ⟨0, hne⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical simp only [IsGoodSignature, signedEigenvalues_congr inferInstance _]

/-- Vertex-count positivity projection of `IsGoodSignature`. -/
theorem IsGoodSignature.card_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {s : G.EdgeLabeling ℤˣ} (h : IsGoodSignature G d s) : 0 < Fintype.card V := by
  classical exact h.1

/-- Nonemptiness projection of `IsGoodSignature`. -/
theorem IsGoodSignature.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {s : G.EdgeLabeling ℤˣ} (h : IsGoodSignature G d s) : Nonempty V :=
  Fintype.card_pos_iff.mp h.card_pos

/-- Positive-degree projection of `IsGoodSignature`. -/
theorem IsGoodSignature.one_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {s : G.EdgeLabeling ℤˣ} (h : IsGoodSignature G d s) : 1 ≤ d := by classical exact h.2.1

/-- Top signed eigenvalue bound `signedEigenvalues G s 0 ≤ 2 √(d - 1)` of `IsGoodSignature`. -/
theorem IsGoodSignature.signedEigenvalues_zero_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} {s : G.EdgeLabeling ℤˣ} (h : IsGoodSignature G d s) :
    signedEigenvalues G s ⟨0, h.card_pos⟩ ≤ 2 * Real.sqrt ((d : ℝ) - 1) :=
  (isGoodSignature_iff.mp h).2.2

@[simp] theorem not_isGoodSignature_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : G.EdgeLabeling ℤˣ) : ¬IsGoodSignature G 0 s := fun h ↦ by have := h.one_le_degree; omega

/-- Switching-equivalent signatures have the same `IsGoodSignature` status. -/
theorem isGoodSignature_of_isSwitchingEquiv_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} {s s' : G.EdgeLabeling ℤˣ}
    (h : SimpleGraph.IsSwitchingEquiv s s') :
    IsGoodSignature G d s ↔ IsGoodSignature G d s' := by
  rw [isGoodSignature_iff, isGoodSignature_iff, signedEigenvalues_of_isSwitchingEquiv h]

/-- Isomorphic signed graphs have equal decreasingly sorted signed eigenvalues up to `finCongr`. -/
theorem signedEigenvalues_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : G.EdgeLabeling ℤˣ) :
    signedEigenvalues H (s.pullback e.symm.toHom) =
      signedEigenvalues G s ∘ finCongr (Fintype.card_congr e.toEquiv).symm := by
  have hlist : List.ofFn (signedEigenvalues H (s.pullback e.symm.toHom)) =
      List.ofFn (signedEigenvalues G s) := by
    rw [signedEigenvalues_def, signedEigenvalues_def,
      ← (isHermitian_signedAdjMatrix_real H _).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_signedAdjMatrix_real G s).sort_roots_charpoly_eq_eigenvalues₀,
      charpoly_signedAdjMatrix_iso e s ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiV : i.val < Fintype.card V := (Fintype.card_congr e.toEquiv).symm ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiV, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (signedEigenvalues G s) (Fin.ext rfl))

/-- Graph isomorphisms preserve and reflect `IsGoodSignature`. -/
theorem Iso.isGoodSignature_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : G.EdgeLabeling ℤˣ) {d : ℕ} :
    IsGoodSignature H d (s.pullback e.symm.toHom) ↔ IsGoodSignature G d s := by
  classical
  rw [Papers.arxiv_1511_03511.isGoodSignature_iff, Papers.arxiv_1511_03511.isGoodSignature_iff]
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have heig : ∀ (hW : 0 < Fintype.card W) (hV : 0 < Fintype.card V),
      signedEigenvalues H (s.pullback e.symm.toHom) ⟨0, hW⟩ = signedEigenvalues G s ⟨0, hV⟩ :=
    fun hW _ ↦ by simpa using congrFun (signedEigenvalues_iso e s) ⟨0, hW⟩
  exact ⟨fun ⟨hW, hd1, hl⟩ ↦ ⟨hc.symm ▸ hW, hd1, heig hW (hc.symm ▸ hW) ▸ hl⟩,
    fun ⟨hV, hd1, hl⟩ ↦ ⟨hc ▸ hV, hd1, (heig (hc ▸ hV) hV).symm ▸ hl⟩⟩

end RamanujanAndGoodSignatures

/-! ### 3. Complement Spectrum and Regular-Complement Ramanujan Criterion (Lemma 6) -/

section ComplementRamanujan

/-- In any `k`-regular simple graph on nonempty `V`, `k ≤ Fintype.card V - 1`. -/
theorem le_card_sub_one_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hReg : G.IsRegularOfDegree k) :
    k ≤ Fintype.card V - 1 := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm, Finset.mem_univ w⟩
  exact ((hReg v₀).symm.trans (G.card_neighborFinset_eq_degree v₀).symm).trans_le
    ((Finset.card_le_card hsub).trans_eq (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]))

/-- If `G` is `k`-regular on `V`, then its complement `Gᶜ` is `(Fintype.card V - 1 - k)`-regular. -/
theorem isRegularOfDegree_compl_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [Gᶜ.LocallyFinite] {k : ℕ}
    (hReg : G.IsRegularOfDegree k) : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  intro v; rw [← Gᶜ.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
  have heq : Gᶜ.neighborFinset v = (Finset.univ.erase v) \ G.neighborFinset v := by
    ext w; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, eq_comm]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, G.card_neighborFinset_eq_degree, hReg v]

/-- Top eigenvalue of `Gᶜ` for a `k`-regular graph `G` on nonempty `V`. -/
theorem adjEigenvalues_compl_zero_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {k : ℕ}
    (hReg : G.IsRegularOfDegree k) (hne : 1 ≤ Fintype.card V) :
    Gᶜ.adjEigenvalues ⟨0, hne⟩ = ((Fintype.card V - 1 - k : ℕ) : ℝ) :=
  adjEigenvalues_zero_eq_of_isRegularOfDegree (isRegularOfDegree_compl_of_regular hReg) hne

/-- **Exact ordered complement-eigenvalue formula**: if `G` is a `k`-regular simple graph on `V`,
then for every `i : Fin (Fintype.card V)` with `0 < (i : ℕ)`,
`Gᶜ.adjEigenvalues i = -1 - G.adjEigenvalues ⟨Fintype.card V - (i : ℕ), ...⟩`. -/
theorem adjEigenvalues_compl_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {k : ℕ}
    (hReg : G.IsRegularOfDegree k) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    Gᶜ.adjEigenvalues i =
      -1 - G.adjEigenvalues ⟨Fintype.card V - (i : ℕ), Nat.sub_lt (by omega) hi⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := 1 / Real.sqrt (Fintype.card V : ℝ)
  have hc_ne : c ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (Function.const V c)
  have hones_norm : ‖ones‖ = 1 := by
    have hsq : ‖ones‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [ones, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
    nlinarith [norm_nonneg ones]
  let U : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hTsym : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hG_ones : G.adjMatrix ℝ *ᵥ ⇑ones = (k : ℝ) • ⇑ones := by
    ext v; change (G.adjMatrix ℝ *ᵥ Function.const V c) v = _
    rw [SimpleGraph.adjMatrix_mulVec_const_apply, hReg v]; simp [ones]
  have hT_ones : T ones = (k : ℝ) • ones := by
    ext v; simpa [T, Matrix.toLpLin_apply] using congrFun hG_ones v
  have hInvU : ∀ x ∈ U, T x ∈ U := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [real_inner_comm, ← hTsym ones x, hT_ones, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm, hx, mul_zero]
  have hnU : Module.finrank ℝ U = m := by
    have hones_ne : ones ≠ 0 := fun h0 ↦ by simp [h0] at hones_norm
    have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace, hm] at horth
    dsimp only [U]; omega
  let hTU : (T.restrict hInvU).IsSymmetric := hTsym.restrict_invariant hInvU
  let bU : OrthonormalBasis (Fin m) ℝ U := hTU.eigenvectorBasis hnU
  let μ : Fin m → ℝ := hTU.eigenvalues hnU
  have hμ_anti : Antitone μ := hTU.eigenvalues_antitone hnU
  let vec : Fin (m + 1) → EuclideanSpace ℝ V := Fin.cons ones fun j ↦ (bU j : EuclideanSpace ℝ V)
  have hvec_ortho : Orthonormal ℝ vec := by
    refine ⟨fun p ↦ Fin.cases (by simpa [vec] using hones_norm)
        (fun j ↦ bU.orthonormal.1 j) p, ?_⟩
    rintro p q hpq
    cases p using Fin.cases with
    | zero => cases q using Fin.cases with
      | zero => exact (hpq rfl).elim
      | succ j₂ =>
        change inner ℝ ones (bU j₂ : EuclideanSpace ℝ V) = 0
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bU j₂).2
    | succ j₁ => cases q using Fin.cases with
      | zero =>
        change inner ℝ (bU j₁ : EuclideanSpace ℝ V) ones = 0
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bU j₁).2
      | succ j₂ => exact bU.orthonormal.2 fun h ↦ hpq (congrArg Fin.succ h)
  have heigG_U : ∀ j : Fin m,
      G.adjMatrix ℝ *ᵥ ⇑(bU j : EuclideanSpace ℝ V) = μ j • ⇑(bU j : EuclideanSpace ℝ V) :=
    fun j ↦ by
      have hj := congrArg Subtype.val (hTU.apply_eigenvectorBasis hnU j)
      ext v; exact congrFun (congrArg WithLp.ofLp hj) v
  have heigGc_U : ∀ j : Fin m,
      Gᶜ.adjMatrix ℝ *ᵥ ⇑(bU j : EuclideanSpace ℝ V) =
        (-1 - μ j) • ⇑(bU j : EuclideanSpace ℝ V) := fun j ↦ by
    have horth0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bU j).2
    have hsum0 : ∑ w : V, ((bU j : EuclideanSpace ℝ V) : V → ℝ) w = 0 := by
      simp only [ones, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Function.const_apply] at horth0
      rw [← Finset.mul_sum] at horth0
      exact (mul_eq_zero.mp horth0).resolve_left hc_ne
    ext v
    have hpt : (Gᶜ.adjMatrix ℝ *ᵥ ⇑(bU j : EuclideanSpace ℝ V)) v +
        (G.adjMatrix ℝ *ᵥ ⇑(bU j : EuclideanSpace ℝ V)) v +
        ((bU j : EuclideanSpace ℝ V) : V → ℝ) v =
        ∑ w : V, ((bU j : EuclideanSpace ℝ V) : V → ℝ) w := by
      have hv_eq : ((bU j : EuclideanSpace ℝ V) : V → ℝ) v =
          ∑ w : V, if v = w then ((bU j : EuclideanSpace ℝ V) : V → ℝ) w else 0 := by simp
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, hv_eq, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hvw : v = w
      · subst hvw; simp [SimpleGraph.adjMatrix_apply]
      · by_cases hadj : G.Adj v w <;>
          simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, hvw, hadj]
    rw [hsum0, heigG_U j] at hpt; simp only [Pi.smul_apply, smul_eq_mul] at hpt ⊢; linarith
  have hne_bU : ∀ j : Fin m, (⇑(bU j : EuclideanSpace ℝ V) : V → ℝ) ≠ 0 := fun j h0 ↦ by
    have hnorm : ‖bU j‖ = 1 := bU.orthonormal.1 j
    have h0' : bU j = 0 := Subtype.ext <| by ext v; exact congrFun h0 v
    simp [h0'] at hnorm
  have hcard_m1 : Fintype.card (Fin (m + 1)) = Fintype.card V := by simp [hm]
  have hRegc : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) :=
    isRegularOfDegree_compl_of_regular hReg
  have hGc_ones : Gᶜ.adjMatrix ℝ *ᵥ ⇑ones = ((Fintype.card V - 1 - k : ℕ) : ℝ) • ⇑ones := by
    ext v; change (Gᶜ.adjMatrix ℝ *ᵥ Function.const V c) v = _
    rw [SimpleGraph.adjMatrix_mulVec_const_apply, hRegc v]; simp [ones]
  have hlistG : List.ofFn G.adjEigenvalues = (k : ℝ) :: List.ofFn μ := by
    rw [SimpleGraph.adjEigenvalues_def, ← List.ofFn_cons]
    refine list_ofFn_eigenvalues₀_eq_of_roots G.isHermitian_adjMatrix_real _ ?_ ?_
    · rw [List.ofFn_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.sortedGE_iff_pairwise.mp hμ_anti.sortedGE_ofFn⟩
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
      have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul (hne_bU q) (heigG_U q)
      rw [← SimpleGraph.adjSpectralRadius_def, adjSpectralRadius_eq_of_isRegularOfDegree hReg]
        at habs
      exact (le_abs_self _).trans habs
    · rw [roots_charpoly_eq_map_of_orthonormal hcard_m1 (G.adjMatrix ℝ) hvec_ortho
        (Fin.cons (k : ℝ) μ) fun p ↦ Fin.cases (by simpa [vec] using hG_ones)
          (fun j ↦ by simpa [vec] using heigG_U j) p, Fin.univ_val_map]
  let μc : Fin m → ℝ := fun j ↦ -1 - μ (Fin.rev j)
  have hμc_anti : Antitone μc := fun a b hab ↦ by
    have hle := hμ_anti (Fin.rev_le_rev.mpr hab); simp only [μc]; linarith
  have hlistGc : List.ofFn Gᶜ.adjEigenvalues =
      ((Fintype.card V - 1 - k : ℕ) : ℝ) :: List.ofFn μc := by
    rw [SimpleGraph.adjEigenvalues_def, ← List.ofFn_cons]
    refine list_ofFn_eigenvalues₀_eq_of_roots Gᶜ.isHermitian_adjMatrix_real _ ?_ ?_
    · rw [List.ofFn_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.sortedGE_iff_pairwise.mp hμc_anti.sortedGE_ofFn⟩
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
      have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul (hne_bU (Fin.rev q))
        (heigGc_U (Fin.rev q))
      rw [← SimpleGraph.adjSpectralRadius_def, adjSpectralRadius_eq_of_isRegularOfDegree hRegc]
        at habs
      exact (le_abs_self _).trans habs
    · rw [roots_charpoly_eq_map_of_orthonormal hcard_m1 (Gᶜ.adjMatrix ℝ) hvec_ortho
        (Fin.cons ((Fintype.card V - 1 - k : ℕ) : ℝ) fun j ↦ -1 - μ j) fun p ↦
          Fin.cases (by simpa [vec] using hGc_ones) (fun j ↦ by simpa [vec] using heigGc_U j) p]
      let τ : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 fun j ↦ (Fin.rev j).succ
          invFun := Fin.cases 0 fun j ↦ (Fin.rev j).succ
          left_inv := fun p ↦ by cases p using Fin.cases <;> simp
          right_inv := fun p ↦ by cases p using Fin.cases <;> simp }
      rw [← multiset_map_univ_equiv τ, Multiset.map_map, Fin.univ_val_map]
      refine Multiset.coe_eq_coe.mpr (List.Perm.of_eq <| List.ofFn_inj.mpr (funext fun p ↦ ?_))
      cases p using Fin.cases <;> simp [τ, μc]
  let j : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  have hij : (i : ℕ) = j.val + 1 := by simp [j]; omega
  have hgetGc := congrArg (fun l : List ℝ ↦ l[j.val + 1]?) hlistGc
  have hgetG := congrArg (fun l : List ℝ ↦ l[(Fin.rev j).val + 1]?) hlistG
  have hj1 : j.val + 1 < Fintype.card V := hij ▸ i.isLt
  have hr1 : (Fin.rev j).val + 1 < Fintype.card V := by simp [Fin.rev, hm]; omega
  simp only [List.getElem?_ofFn, List.getElem?_cons_succ, hj1, hr1, j.isLt,
    (Fin.rev j).isLt] at hgetGc hgetG
  have hgetGc' : Gᶜ.adjEigenvalues ⟨j.val + 1, hj1⟩ = μc ⟨j.val, j.isLt⟩ := by
    simpa [hj1, j.isLt] using hgetGc
  have hgetG' :
      G.adjEigenvalues ⟨(Fin.rev j).val + 1, hr1⟩ = μ ⟨(Fin.rev j).val, (Fin.rev j).isLt⟩ := by
    simpa [hr1, (Fin.rev j).isLt] using hgetG
  have hi_eq : (⟨j.val + 1, hj1⟩ : Fin (Fintype.card V)) = i := Fin.ext hij.symm
  have hr_eq : (⟨(Fin.rev j).val + 1, hr1⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - (i : ℕ), Nat.sub_lt (by omega) hi⟩ :=
    Fin.ext (by simp [Fin.rev, j]; omega)
  calc
    Gᶜ.adjEigenvalues i = Gᶜ.adjEigenvalues ⟨j.val + 1, hj1⟩ :=
        congrArg Gᶜ.adjEigenvalues hi_eq.symm
    _ = -1 - μ (Fin.rev j) := hgetGc'
    _ = -1 - G.adjEigenvalues ⟨(Fin.rev j).val + 1, hr1⟩ := by rw [hgetG']
    _ = -1 - G.adjEigenvalues ⟨Fintype.card V - (i : ℕ), Nat.sub_lt (by omega) hi⟩ :=
        congrArg (fun q ↦ -1 - G.adjEigenvalues q) hr_eq

/-- **Complement Ramanujan criterion**: if `G` is a `k`-regular graph on `V` satisfying
`(1 / 4) (k - 1)^2 + k + 2 ≤ |V|`, then its complement `Gᶜ` is an `(|V| - 1 - k)`-regular
Ramanujan graph. -/
theorem isRamanujanGraph_compl_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hReg : G.IsRegularOfDegree k)
    (hbound : (1 / 4 : ℝ) * ((k : ℝ) - 1) ^ 2 + (k : ℝ) + 2 ≤ (Fintype.card V : ℝ)) :
    IsRamanujanGraph Gᶜ (Fintype.card V - 1 - k) := by
  classical
  have hk2_real : (k : ℝ) + 2 ≤ (Fintype.card V : ℝ) := by
    linarith [show 0 ≤ (1 / 4 : ℝ) * ((k : ℝ) - 1) ^ 2 by positivity]
  have hk2 : k + 2 ≤ Fintype.card V := by exact_mod_cast hk2_real
  refine isRamanujanGraph_iff.mpr ⟨by omega, by omega,
    isRegularOfDegree_compl_of_regular ((isRegularOfDegree_congr _ _ k).mp hReg), ?_⟩
  rw [adjEigenvalues_compl_of_regular ((isRegularOfDegree_congr _ _ k).mp hReg)
    (show 0 < (⟨1, by omega⟩ : Fin (Fintype.card V)).val from Nat.one_pos)]
  have hlow : -(k : ℝ) ≤ G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ :=
    neg_le_adjEigenvalues_of_isRegularOfDegree ((isRegularOfDegree_congr _ _ k).mp hReg) _
  have hsub : ((Fintype.card V - 1 - k : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : (((k : ℝ) - 1) / 2) ^ 2 ≤ ((Fintype.card V - 1 - k : ℕ) : ℝ) - 1 := by
    rw [hsub]; linarith
  linarith [Real.le_sqrt_of_sq_le hsq]

/-- Forgetful `IsRamanujan` corollary of `isRamanujanGraph_compl_of_regular`. -/
theorem isRamanujan_compl_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hReg : G.IsRegularOfDegree k)
    (hbound : (1 / 4 : ℝ) * ((k : ℝ) - 1) ^ 2 + (k : ℝ) + 2 ≤ (Fintype.card V : ℝ)) :
    IsRamanujan Gᶜ := (isRamanujanGraph_compl_of_regular hReg hbound).isRamanujan

end ComplementRamanujan

/-! ### 4. Symmetric Orthogonal Signed Matrices and Zero-Diagonal Sharpness (Proposition 4) -/

section SymmetricOrthogonalRamanujan

/-- For every integer `α ≥ 2`, `√α ≤ 2 √(α - 1)`. -/
theorem sqrt_le_two_mul_sqrt_sub_one {α : ℕ} (hα : 2 ≤ α) :
    Real.sqrt (α : ℝ) ≤ 2 * Real.sqrt ((α : ℝ) - 1) := by
  have hα_real : (2 : ℝ) ≤ (α : ℝ) := Nat.ofNat_le_cast.mpr hα
  have hsub_nn : 0 ≤ (α : ℝ) - 1 := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    (α : ℝ) ≤ 4 * ((α : ℝ) - 1) := by linarith
    _ = 4 * (Real.sqrt ((α : ℝ) - 1)) ^ 2 := by rw [Real.sq_sqrt hsub_nn]
    _ = (2 * Real.sqrt ((α : ℝ) - 1)) ^ 2 := by ring

private lemma adjMatrix_sq_eq_one_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hReg : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ) ^ 2 = (1 : Matrix V V ℝ) := by
  have huniq : ∀ u : V, ∃ w₀ : V, G.neighborFinset u = {w₀} := fun u ↦
    Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans (hReg u))
  ext u v; rw [sq, Matrix.mul_apply]
  obtain ⟨w₀, hw₀⟩ := huniq u
  have huw₀ : G.Adj u w₀ := (G.mem_neighborFinset u w₀).mp (hw₀ ▸ Finset.mem_singleton_self w₀)
  obtain ⟨u', hu'⟩ := huniq w₀
  have hu_eq : u = u' := Finset.mem_singleton.mp (hu' ▸ (G.mem_neighborFinset w₀ u).mpr huw₀.symm)
  subst hu_eq
  have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v =
      if w = w₀ then G.adjMatrix ℝ w₀ v else 0 := fun w ↦ by
    by_cases hww₀ : w = w₀
    · subst hww₀; simp [SimpleGraph.adjMatrix_apply, huw₀]
    · have hn : ¬G.Adj u w := fun h ↦ hww₀ (Finset.mem_singleton.mp (hw₀ ▸
        (G.mem_neighborFinset u w).mpr h))
      simp [SimpleGraph.adjMatrix_apply, hn, hww₀]
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ w₀]
  simp only [Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply, Matrix.one_apply]
  by_cases hvu : u = v
  · subst hvu; simp [huw₀.symm]
  · have hn : ¬G.Adj w₀ v := fun h ↦ hvu (Finset.mem_singleton.mp (hu' ▸
      (G.mem_neighborFinset w₀ v).mpr h)).symm
    simp [hn, hvu]

/-- No `1`-regular graph on `3` or more vertices is Ramanujan. -/
theorem not_isRamanujan_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcard : 3 ≤ Fintype.card V)
    (hReg : G.IsRegularOfDegree 1) : ¬IsRamanujan G := by
  classical
  have hsq : (G.adjMatrix ℝ) ^ 2 = 1 :=
    adjMatrix_sq_eq_one_of_isRegularOfDegree_one ((isRegularOfDegree_congr _ _ 1).mp hReg)
  have hsymm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  have haeval : Polynomial.aeval (G.adjMatrix ℝ) (Polynomial.X ^ 2 - 1 : ℝ[X]) = 0 := by simp [hsq]
  have hmem : ∀ μ ∈ (G.adjMatrix ℝ).charpoly.roots, μ = 1 ∨ μ = -1 := fun μ hμ ↦ by
    have hev := (aeval_eq_zero_iff_forall_mem_spectrum hsymm _).mp haeval μ
      ((Matrix.mem_spectrum_iff_mem_roots_charpoly _ μ).mpr hμ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero] at hev
    exact sq_eq_one_iff.mp hev
  let a : ℕ := (G.adjMatrix ℝ).charpoly.roots.count 1
  let b : ℕ := (G.adjMatrix ℝ).charpoly.roots.count (-1)
  have hdecomp : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate a 1 + Multiset.replicate b (-1) := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; norm_num [a]
    · by_cases hxn1 : x = -1
      · subst hxn1; norm_num [b]
      · simp [Ne.symm hx1, Ne.symm hxn1,
          Multiset.count_eq_zero.mpr fun hx ↦ (hmem x hx).elim hx1 hxn1]
  have hab_sum : a + b = Fintype.card V := by
    have hc := hsymm.card_roots_charpoly_eq_card
    rw [hdecomp, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hc
    exact hc
  have hab_eq : a = b := by
    have htr := Matrix.trace_eq_sum_roots_charpoly_of_splits hsymm.splits_charpoly_real
    rw [G.trace_adjMatrix ℝ, hdecomp, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at htr
    exact Nat.cast_inj.mp (by linarith : (a : ℝ) = (b : ℝ))
  have h1_le : (1 : ℝ) ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
    by_contra! hlt
    have hcnt : a = (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.adjEigenvalues i = 1).card := by
      rw [Finset.card_def, Finset.filter_val]
      have hc := congrArg (Multiset.count (1 : ℝ)) G.roots_charpoly_adjMatrix_real
      rw [Multiset.count_map] at hc
      exact hc.trans (congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm))
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = 1) ⊆
        {⟨0, by omega⟩} := fun i hi ↦ by
      rw [Finset.mem_singleton]; by_contra hne0
      have hge1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i :=
        Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
      linarith [G.adjEigenvalues_antitone hge1, (Finset.mem_filter.mp hi).2]
    have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _); omega
  rintro ⟨d, hd⟩; have hd1 : d = 1 := hd.degree_unique hReg; subst hd1
  have hlam1 := hd.adjEigenvalues_one_le; norm_num at hlam1; linarith

/-- On nonempty `V`, any zero-diagonal symmetric `C` with `IsOrthogonalSignedWith α C` satisfies
`α ≤ Fintype.card V - 1`. -/
theorem IsOrthogonalSignedWith.le_card_sub_one_of_isZeroDiagSignedSymm
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : ℕ} {C : Matrix V V ℝ}
    (hSymm : IsZeroDiagSignedSymm C) (hOrth : IsOrthogonalSignedWith α C) :
    α ≤ Fintype.card V - 1 := by
  classical obtain ⟨i₀⟩ := ‹Nonempty V›; rw [← hOrth.card_filter_ne_zero_row_eq i₀]
  have hsub : (Finset.univ.filter fun j : V ↦ C i₀ j ≠ 0) ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.mpr
      ⟨fun hji ↦ (Finset.mem_filter.mp hj).2 (hji ▸ hSymm.diag_eq_zero i₀), Finset.mem_univ j⟩
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ])

/-- **Ramanujan ground graph and good signature from a symmetric orthogonal signed matrix**. -/
theorem isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {α : ℕ} {C : Matrix V V ℝ}
    (hSymm : IsZeroDiagSignedSymm C) (hOrth : IsOrthogonalSignedWith α C) (hα : 2 ≤ α)
    (hbound : (1 / 4 : ℝ) * (((Fintype.card V - 1 - α : ℕ) : ℝ) - 1) ^ 2 +
        ((Fintype.card V - 1 - α : ℕ) : ℝ) + 2 ≤ (Fintype.card V : ℝ)) :
    IsRamanujanGraph (groundGraphOfMatrix C hSymm) α ∧
      IsGoodSignature (groundGraphOfMatrix C hSymm) α (signatureOfMatrix C hSymm) := by
  classical
  have hcard2_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hsq_nn : 0 ≤ (1 / 4 : ℝ) * (((Fintype.card V - 1 - α : ℕ) : ℝ) - 1) ^ 2 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V - 1 - α)]
  have hcard2 : 2 ≤ Fintype.card V := by exact_mod_cast hcard2_real
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hα_le : α ≤ Fintype.card V - 1 := hOrth.le_card_sub_one_of_isZeroDiagSignedSymm hSymm
  let G := groundGraphOfMatrix C hSymm; let s := signatureOfMatrix C hSymm
  have hRegGc : Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - α) :=
    isRegularOfDegree_compl_of_regular (hOrth.isRegularOfDegree_groundGraphOfMatrix hSymm)
  have hRamG : IsRamanujanGraph G α := by
    simpa [compl_compl, show Fintype.card V - 1 - (Fintype.card V - 1 - α) = α by omega] using
      isRamanujanGraph_compl_of_regular hRegGc hbound
  have hOrthGs : IsOrthogonalSignedWith α (signedAdjMatrix G s ℝ) := by
    simpa [G, s, signedAdjMatrix_groundGraphOfMatrix C hSymm] using hOrth
  refine ⟨hRamG, isGoodSignature_iff.mpr ⟨Fintype.card_pos, by omega, ?_⟩⟩
  rw [hOrthGs.signedEigenvalues_zero_eq_sqrt]; exact sqrt_le_two_mul_sqrt_sub_one hα

/-- Non-vacuity witness for `isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix`:
`bipartiteBlockMatrix hadamardTwo` on `Fin 2 ⊕ Fin 2` (`n = 4, α = 2, k = 1`). -/
theorem isRamanujanGraph_and_isGoodSignature_bipartiteBlockMatrix_hadamardTwo :
    let hSymm := isZeroDiagSignedSymm_bipartiteBlockMatrix
      isOrthogonalSignedWith_hadamardTwo.entry_dichotomy
    IsRamanujanGraph (groundGraphOfMatrix (bipartiteBlockMatrix hadamardTwo) hSymm) 2 ∧
      IsGoodSignature (groundGraphOfMatrix (bipartiteBlockMatrix hadamardTwo) hSymm) 2
        (signatureOfMatrix (bipartiteBlockMatrix hadamardTwo) hSymm) := by
  intro hSymm
  exact isRamanujanGraph_and_isGoodSignature_groundGraphOfMatrix hSymm
    isOrthogonalSignedWith_hadamardTwo.isOrthogonalSignedWith_bipartiteBlockMatrix (by decide)
    (by norm_num [Fintype.card_sum, Fintype.card_fin])

/-- The `4 × 4` symmetric orthogonal signed matrix `I_2 ⊗ H_2` on `Fin 2 × Fin 2`. -/
def propFourCounterexampleMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) hadamardTwo

/-- Definitional expansion of `propFourCounterexampleMatrix`. -/
theorem propFourCounterexampleMatrix_def :
    propFourCounterexampleMatrix =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) hadamardTwo := by rfl

@[simp, grind =] theorem propFourCounterexampleMatrix_apply (p q : Fin 2 × Fin 2) :
    propFourCounterexampleMatrix p q =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) p.1 q.1 * hadamardTwo p.2 q.2 := by rfl

/-- The loopless off-diagonal simple graph `u ≠ v ∧ A u v ≠ 0` of a symmetric real matrix `A`. -/
def offDiagGraphOfMatrix {V : Type*} (A : Matrix V V ℝ) (hA : A.IsSymm) : SimpleGraph V where
  Adj u v := u ≠ v ∧ A u v ≠ 0
  symm := ⟨fun _ _ ⟨hne, hne0⟩ ↦ ⟨hne.symm, by rwa [hA.apply]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `offDiagGraphOfMatrix`. -/
theorem offDiagGraphOfMatrix_def {V : Type*} (A : Matrix V V ℝ) (hA : A.IsSymm) :
    offDiagGraphOfMatrix A hA =
      { Adj := fun u v ↦ u ≠ v ∧ A u v ≠ 0
        symm := ⟨fun _ _ ⟨hne, hne0⟩ ↦ ⟨hne.symm, by rwa [hA.apply]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =] theorem offDiagGraphOfMatrix_adj {V : Type*} (A : Matrix V V ℝ) (hA : A.IsSymm)
    (u v : V) : (offDiagGraphOfMatrix A hA).Adj u v ↔ u ≠ v ∧ A u v ≠ 0 := by rfl

/-- `propFourCounterexampleMatrix` is symmetric. -/
theorem isSymm_propFourCounterexampleMatrix : propFourCounterexampleMatrix.IsSymm := by
  rw [Matrix.IsSymm, propFourCounterexampleMatrix_def, ← Matrix.kroneckerMap_transpose]
  simp [transpose_hadamardTwo]

/-- Non-zero-diagonal counterexample on `Fin 2 × Fin 2` (`n = 4`): `C = I_2 ⊗ H_2` satisfies
`C.IsSymm`, `IsOrthogonalSignedWith 2 C`, and `(1 / 4) * (k - 1) ^ 2 + k + 2 ≤ 4` for
`k = 4 - 1 - 2`, yet `C` has non-vanishing diagonal entries and its off-diagonal graph `G₀` is
`1`-regular (not `2`-regular) and satisfies `¬IsRamanujan G₀`. -/
theorem propFour_counterexample_without_zero_diag :
    let C := propFourCounterexampleMatrix
    let k : ℕ := Fintype.card (Fin 2 × Fin 2) - 1 - 2
    let G₀ := offDiagGraphOfMatrix C isSymm_propFourCounterexampleMatrix
    C.IsSymm ∧ IsOrthogonalSignedWith 2 C ∧
      (1 / 4 : ℝ) * ((k : ℝ) - 1) ^ 2 + (k : ℝ) + 2 ≤ (Fintype.card (Fin 2 × Fin 2) : ℝ) ∧
      ¬(∀ v : Fin 2 × Fin 2, C v v = 0) ∧
      ∀ [G₀.LocallyFinite],
        G₀.IsRegularOfDegree 1 ∧ ¬G₀.IsRegularOfDegree 2 ∧ ¬IsRamanujan G₀ := by
  classical dsimp only
  have hmul : propFourCounterexampleMatrix * propFourCounterexampleMatrixᵀ = (2 : ℝ) • 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        propFourCounterexampleMatrix_apply, hadamardTwo_apply] <;> norm_num
  have hOrth : IsOrthogonalSignedWith 2 propFourCounterexampleMatrix := by
    refine isOrthogonalSignedWith_iff.mpr ⟨by decide, ?_, by exact_mod_cast hmul, ?_⟩
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂
      · subst hi; simpa [propFourCounterexampleMatrix_apply] using
          isOrthogonalSignedWith_hadamardTwo.entry_dichotomy j₁ j₂
      · exact Or.inl (by simp [propFourCounterexampleMatrix_apply, hi])
    · rw [isSymm_propFourCounterexampleMatrix.eq] at hmul ⊢; exact_mod_cast hmul
  have hnot_diag : ¬(∀ v : Fin 2 × Fin 2, propFourCounterexampleMatrix v v = 0) := fun h ↦ by
    have h00 := h (0, 0); simp [propFourCounterexampleMatrix_apply, hadamardTwo_apply] at h00
  let G₀ := offDiagGraphOfMatrix propFourCounterexampleMatrix isSymm_propFourCounterexampleMatrix
  refine ⟨isSymm_propFourCounterexampleMatrix, hOrth,
    by norm_num [Fintype.card_prod, Fintype.card_fin], hnot_diag, fun [G₀.LocallyFinite] ↦ ?_⟩
  let _ : DecidableRel G₀.Adj := fun u v ↦ by
    dsimp [G₀, offDiagGraphOfMatrix]; infer_instance
  have hReg1_cl : G₀.IsRegularOfDegree 1 := by
    rintro ⟨i, j⟩; rw [← G₀.card_neighborFinset_eq_degree]
    have hnb : G₀.neighborFinset (i, j) = {(i, 1 - j)} := by
      ext ⟨i', j'⟩; fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        simp [G₀, SimpleGraph.mem_neighborFinset, propFourCounterexampleMatrix_apply,
          hadamardTwo_apply]
    rw [hnb, Finset.card_singleton]
  have hReg1 : G₀.IsRegularOfDegree 1 := (isRegularOfDegree_congr _ _ 1).mp hReg1_cl
  exact ⟨hReg1, fun h2 ↦ by have := (hReg1 (0, 0)).symm.trans (h2 (0, 0)); omega,
    not_isRamanujan_of_isRegularOfDegree_one (by decide : 3 ≤ Fintype.card (Fin 2 × Fin 2)) hReg1⟩

end SymmetricOrthogonalRamanujan

end Papers.arxiv_1511_03511
