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

public import Mathlib.Data.Matrix.Composition
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_1511_03511.BipartiteTwoEigenvalues

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Orthogonal Matrix Constructions, Williamson Arrays, and Paley Conference Matrices

This module formalizes under standard Lean axioms the orthogonal signed matrix constructions and
associated bipartite signed graphs with two distinct eigenvalues from F. Ramezani, *On the signed
graphs with two distinct eigenvalues* (`arXiv:1511.03511v5`, Section 3):

1. **Kronecker product spectrum and orthogonal closure**: symmetry of `A ⊗ₖ B`,
   the characteristic-root product identity
   `(A ⊗ₖ B).charpoly.roots = (A.charpoly.roots ×ˢ B.charpoly.roots).map (fun p ↦ p.1 * p.2)` for
   real symmetric matrices, and Kronecker closure of `IsOrthogonalSignedWith` and
   `IsOrthogonalSigned`.
2. **Bipartite two-eigenvalue product families**: `4mn`-vertex and `2mn`-vertex bipartite product
   constructions, plus `kronIdentityHadamardTwo n = I_n ⊗ₖ H_2` with spectrum `(±√2)^n` and `4n`-
   vertex `2`-regular bipartite signed graphs.
3. **Symmetric block doubling and antisymmetric identity shifts**: `doubledSymmOrthogonal C` with
   square `((2 * α + 2 : ℕ) : R) • 1` (`lemmaFourScalarWitness` separating `2 * α + 2` from
   `α + 2`), and `C ↦ C + 1` on antisymmetric zero-diagonal orthogonal signed matrices.
4. **Williamson block arrays and repaired orthogonality criterion**: `williamsonMatrix A₁ A₂ A₃ A₄`,
   the non-symmetric criterion from symmetric products `A_r * A_sᵀ`, the repaired characterization
   `williamsonMatrix_isOrthogonalSigned_iff` requiring `0 < ∑ r : Fin 4, k r` together with
   `williamsonMatrix_zero_counterexample`, and the substitutions `(C, C, C, C)`,
   `(C, C, C - 1, C + 1)`, and `(C + 1, C + 1, C - 1, C - 1)`.
5. **Paley symmetric conference matrices**: `paleyConferenceMatrix F` over finite fields with
   `|F| ≡ 1 (mod 4)`, prime-power existence on `Fin (p ^ k + 1)`, and the order-`6` benchmark
   `paleyConferenceSix`.

## Main declarations

* `Papers.arxiv_1511_03511.roots_charpoly_kronecker_of_isSymm`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.kronecker`,
  `Papers.arxiv_1511_03511.IsOrthogonalSigned.kronecker`
* `Papers.arxiv_1511_03511.exists_bipartite_hasTwoDistinctSignedEigenvalues_four_mul_mul`,
  `Papers.arxiv_1511_03511.kronIdentityHadamardTwo`,
  `Papers.arxiv_1511_03511.roots_charpoly_kronIdentityHadamardTwo`,
  `Papers.arxiv_1511_03511.exists_isOrthogonalSignedWith_two_mul_and_bipartite_four_mul`
* `Papers.arxiv_1511_03511.doubledSymmOrthogonal`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.doubledSymmOrthogonal`,
  `Papers.arxiv_1511_03511.lemmaFourScalarWitness`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.add_one_of_transpose_eq_neg`
* `Papers.arxiv_1511_03511.williamsonMatrix`,
  `Papers.arxiv_1511_03511.williamsonMatrix_isOrthogonalSigned_iff`,
  `Papers.arxiv_1511_03511.williamsonMatrix_zero_counterexample`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.williamsonMatrix_cases_of_isSymm`,
  `Papers.arxiv_1511_03511.IsOrthogonalSignedWith.williamsonMatrix_const`
* `Papers.arxiv_1511_03511.paleyConferenceMatrix`,
  `Papers.arxiv_1511_03511.isConferenceMatrix_paleyConferenceMatrix`,
  `Papers.arxiv_1511_03511.exists_symm_isConferenceMatrix_prime_pow`,
  `Papers.arxiv_1511_03511.paleyConferenceSix`

## Source correspondence

* Section 3 (`main.tex` lines 306–442):
  * Kronecker spectrum & Lemma 3 (`main.tex` lines 312–332): `isSymm_kronecker`,
    `charpoly_kronecker_of_isSymm`, `roots_charpoly_kronecker_of_isSymm`,
    `spectrum_real_kronecker_of_isSymm`, `IsOrthogonalSignedWith.kronecker`,
    `IsOrthogonalSigned.kronecker`.
  * Corollaries 3 & 4 (`main.tex` lines 335–353):
    `exists_bipartite_hasTwoDistinctSignedEigenvalues_four_mul_mul`, `kronIdentityHadamardTwo`,
    `isOrthogonalSignedWith_kronIdentityHadamardTwo`, `roots_charpoly_kronIdentityHadamardTwo`,
    `exists_isOrthogonalSignedWith_two_mul_and_bipartite_four_mul`.
  * Lemmas 4 & 5 (`main.tex` lines 354–381): `doubledSymmOrthogonal`, `sq_doubledSymmOrthogonal`,
    `IsOrthogonalSignedWith.doubledSymmOrthogonal`, `lemmaFourScalarWitness`,
    `IsOrthogonalSignedWith.add_one_of_transpose_eq_neg`.
  * Theorem 1 & Propositions 2–3 (`main.tex` lines 393–435): `williamsonMatrix`,
    `williamsonMatrix_mul_transpose_eq_smul_one_iff`, `williamsonMatrix_isOrthogonalSigned_iff`,
    `williamsonMatrix_zero_counterexample`,
    `IsOrthogonalSignedWith.williamsonMatrix_cases_of_isSymm`,
    `IsOrthogonalSignedWith.williamsonMatrix_const`.
  * Paley conference matrices (`main.tex` lines 436–441): `paleyConferenceMatrix`,
    `isConferenceMatrix_paleyConferenceMatrix`, `exists_symm_isConferenceMatrix_prime_pow`,
    `paleyConferenceSix`.

## Formalization notes

* **Theorem 1 (`main.tex` lines 393–406, `arXiv:1511.03511v5`)**: When
  `A_1 = A_2 = A_3 = A_4 = O_n` (`n ≥ 1`), each `A_i` is symmetric with entries in `{0, ±1}`, has a
  constant number `n` of zeros (`k_i = 0` nonzeros) per row, commutes with the others, and satisfies
  `∑_{i=1}^4 A_i^2 = O_n = 0 · I_n`, whereas `H = O_{4n}` is not an orthogonal signed matrix
  because orthogonality (`main.tex` line 131) requires `H H^t = α I_{4n}` with `α > 0`. Adding
  `0 < ∑_{i=1}^4 k_i` gives the exact characterization (`williamsonMatrix_isOrthogonalSigned_iff`);
  the `n = 2` counterexample is formalized in `williamsonMatrix_zero_counterexample`.
* **Note on Lemma 4's proof (`main.tex` lines 366–371, `arXiv:1511.03511v5`)**: In the display for
  `B^2`, `(C + I)^2 + (C - I)^2` equals `2 C^2 + 2 I = (2α + 2) I` rather than `(α + 2) I`
  (`sq_doubledSymmOrthogonal_lemmaFourScalarWitness`); the statement of Lemma 4 itself holds.
-/

public section

open scoped Kronecker Matrix Polynomial

namespace Papers.arxiv_1511_03511

/-! ### Kronecker Product Symmetry, Eigenvalue Spectrum, and Orthogonal Closure -/

section KroneckerSpectrumAndOrthogonality

private lemma transpose_kronecker {l m n p R : Type*} [Mul R] (A : Matrix l m R)
    (B : Matrix n p R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (Matrix.kroneckerMap_transpose (· * ·) A B).symm

/-- The Kronecker product of two symmetric matrices is symmetric. -/
theorem isSymm_kronecker {m n R : Type*} [Mul R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [Matrix.IsSymm, transpose_kronecker, hA.eq, hB.eq]

private lemma multiset_map_product {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    s.map f ×ˢ t.map g = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih]

/-- Linear factorization of `(A ⊗ₖ B).charpoly` for real Hermitian matrices `A` and `B` in terms of
pairwise products of their eigenvalues. -/
theorem charpoly_kronecker_of_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly =
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) := by
  let U : Matrix m m ℝ := hA.eigenvectorUnitary
  let V : Matrix n n ℝ := hB.eigenvectorUnitary
  let U' : Matrix m m ℝ := star (hA.eigenvectorUnitary : Matrix m m ℝ)
  let V' : Matrix n n ℝ := star (hB.eigenvectorUnitary : Matrix n n ℝ)
  have hU_left : U' * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV_left : V' * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * U' := by
    simpa [U, U', Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hB_eq : B = V * Matrix.diagonal hB.eigenvalues * V' := by
    simpa [V, V', Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  let W : Matrix (m × n) (m × n) ℝ := U ⊗ₖ V
  let W' : Matrix (m × n) (m × n) ℝ := U' ⊗ₖ V'
  let D : Matrix (m × n) (m × n) ℝ :=
    Matrix.diagonal fun p : m × n ↦ hA.eigenvalues p.1 * hB.eigenvalues p.2
  have hW_left : W' * W = 1 := by
    dsimp only [W, W']
    rw [← Matrix.mul_kronecker_mul, hU_left, hV_left, Matrix.one_kronecker_one]
  have hAB_eq : A ⊗ₖ B = W * D * W' := by
    rw [hA_eq, hB_eq, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal]
  rw [hAB_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW_left, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- Linear factorization of `(A ⊗ₖ B).charpoly` for real symmetric matrices `A` and `B`. -/
theorem charpoly_kronecker_of_isSymm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (A ⊗ₖ B).charpoly =
      ∏ p : m × n,
        (Polynomial.X - Polynomial.C
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues p.1 *
            (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues p.2)) :=
  charpoly_kronecker_of_isHermitian
    (Matrix.isHermitian_iff_isSymm.mpr hA) (Matrix.isHermitian_iff_isSymm.mpr hB)

/-- For real Hermitian matrices `A` and `B`, the characteristic roots of `A ⊗ₖ B` (counted with
multiplicity) are all pairwise products `λ * μ` of the characteristic roots of `A` and `B`. -/
theorem roots_charpoly_kronecker_of_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map (fun p ↦ p.1 * p.2) := by
  have hrootsA : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa using hA.roots_charpoly_eq_eigenvalues
  have hrootsB : B.charpoly.roots = Multiset.map hB.eigenvalues Finset.univ.val := by
    simpa using hB.roots_charpoly_eq_eigenvalues
  rw [charpoly_kronecker_of_isHermitian hA hB, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [hrootsA, hrootsB, multiset_map_product, Multiset.map_map]
    have huniv : (Finset.univ : Finset (m × n)).val =
        (Finset.univ : Finset m).val ×ˢ (Finset.univ : Finset n).val := by
      rw [← Finset.product_val, Finset.univ_product_univ]
    rw [huniv]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ Polynomial.X_sub_C_ne_zero _

/-- For real symmetric matrices `A` and `B`, the characteristic roots of `A ⊗ₖ B` (counted with
multiplicity) equal `(A.charpoly.roots ×ˢ B.charpoly.roots).map (fun p ↦ p.1 * p.2)`. -/
theorem roots_charpoly_kronecker_of_isSymm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (A ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map (fun p ↦ p.1 * p.2) :=
  roots_charpoly_kronecker_of_isHermitian
    (Matrix.isHermitian_iff_isSymm.mpr hA) (Matrix.isHermitian_iff_isSymm.mpr hB)

/-- For real symmetric matrices `A` and `B`, the real spectrum of `A ⊗ₖ B` is the pointwise product
`Set.image2 (· * ·) (spectrum ℝ A) (spectrum ℝ B)`. -/
theorem spectrum_real_kronecker_of_isSymm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    spectrum ℝ (A ⊗ₖ B) = Set.image2 (· * ·) (spectrum ℝ A) (spectrum ℝ B) := by
  ext x
  simp only [Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_kronecker_of_isSymm hA hB, Multiset.mem_map, Multiset.mem_product,
    Set.mem_image2, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Kronecker product closure of `IsOrthogonalSignedWith`: if `A` has parameter `α` and `B` has
parameter `β` over a commutative ring `R`, then `A ⊗ₖ B` has parameter `α * β`. -/
theorem IsOrthogonalSignedWith.kronecker {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] {α β : ℕ}
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsOrthogonalSignedWith α A) (hB : IsOrthogonalSignedWith β B) :
    IsOrthogonalSignedWith (α * β) (A ⊗ₖ B) := by
  refine isOrthogonalSignedWith_iff.mpr ⟨Nat.mul_pos hA.pos hB.pos, ?_, ?_, ?_⟩
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.kronecker_apply]
    rcases hA.entry_dichotomy i₁ j₁ with h1 | h1 | h1 <;>
      rcases hB.entry_dichotomy i₂ j₂ with h2 | h2 | h2 <;> simp [h1, h2]
  · rw [transpose_kronecker, ← Matrix.mul_kronecker_mul, hA.mul_transpose, hB.mul_transpose,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Nat.cast_mul]
  · rw [transpose_kronecker, ← Matrix.mul_kronecker_mul, hA.transpose_mul, hB.transpose_mul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Nat.cast_mul]

/-- Kronecker product closure of `IsOrthogonalSigned`: if `A` and `B` are orthogonal signed
matrices over a commutative ring `R`, then so is `A ⊗ₖ B`. -/
theorem IsOrthogonalSigned.kronecker {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsOrthogonalSigned A) (hB : IsOrthogonalSigned B) :
    IsOrthogonalSigned (A ⊗ₖ B) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hA
  obtain ⟨β, hβ⟩ := isOrthogonalSigned_iff.mp hB
  exact (hα.kronecker hβ).isOrthogonalSigned

end KroneckerSpectrumAndOrthogonality

/-! ### Bipartite Signed Graphs from Kronecker Products -/

section KroneckerBipartiteCorollaries

private def comapGraphEquiv {W V' : Type*} (e : V' ≃ W) (G : SimpleGraph W) : SimpleGraph V' where
  Adj u v := G.Adj (e u) (e v)
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl (e u) h⟩

private lemma exists_bipartite_on_type_of_card_eq {W V' : Type*} [Fintype W] [DecidableEq W]
    [Fintype V'] [DecidableEq V'] {G : SimpleGraph W} {s : G.EdgeLabeling ℤˣ}
    (hBip : G.IsBipartite) (h2 : HasTwoDistinctSignedEigenvalues G s)
    (hcard : Fintype.card W = Fintype.card V') :
    ∃ (G' : SimpleGraph V') (s' : G'.EdgeLabeling ℤˣ),
      G'.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G' s' := by
  let e : V' ≃ W := (Fintype.equivOfCardEq hcard).symm
  let G' : SimpleGraph V' := comapGraphEquiv e G
  let φ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  obtain ⟨c⟩ := hBip
  exact ⟨G', s.pullback φ.toHom, ⟨c.comp φ.toHom⟩,
    (hasTwoDistinctSignedEigenvalues_iso_iff φ.symm s).mpr h2⟩

/-- Given bipartite signed graphs `(G₁, s₁)` on `2n` vertices and `(G₂, s₂)` on `2m` vertices, each
having exactly two distinct signed eigenvalues, there exists a bipartite signed graph on
`Fin (4 * m * n)` with exactly two distinct signed eigenvalues. -/
theorem exists_bipartite_hasTwoDistinctSignedEigenvalues_four_mul_mul
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {s₁ : G₁.EdgeLabeling ℤˣ}
    {G₂ : SimpleGraph V₂} {s₂ : G₂.EdgeLabeling ℤˣ} {n m : ℕ}
    (hcard₁ : Fintype.card V₁ = 2 * n) (hcard₂ : Fintype.card V₂ = 2 * m)
    (hBip₁ : G₁.IsBipartite) (hBip₂ : G₂.IsBipartite)
    (h₁ : HasTwoDistinctSignedEigenvalues G₁ s₁)
    (h₂ : HasTwoDistinctSignedEigenvalues G₂ s₂) :
    ∃ (G : SimpleGraph (Fin (4 * m * n))) (s : G.EdgeLabeling ℤˣ),
      G.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G s := by
  have hn : 1 ≤ n := by have := h₁.two_le_card_verts; omega
  have hm : 1 ≤ m := by have := h₂.two_le_card_verts; omega
  obtain ⟨_, C₁, hC₁', _⟩ :=
    (bipartite_hasTwoDistinctSignedEigenvalues_iff G₁ s₁ hn hcard₁ hBip₁).mp h₁
  obtain ⟨α, hC₁⟩ := isOrthogonalSigned_iff.mp hC₁'
  obtain ⟨_, C₂, hC₂', _⟩ :=
    (bipartite_hasTwoDistinctSignedEigenvalues_iff G₂ s₂ hm hcard₂ hBip₂).mp h₂
  obtain ⟨β, hC₂⟩ := isOrthogonalSigned_iff.mp hC₂'
  let M : Matrix ((Fin n ⊕ Fin n) × Fin m) ((Fin n ⊕ Fin n) × Fin m) ℝ :=
    bipartiteBlockMatrix C₁ ⊗ₖ C₂
  have hM : IsOrthogonalSignedWith (α * β) M :=
    hC₁.isOrthogonalSignedWith_bipartiteBlockMatrix.kronecker hC₂
  have : Nonempty ((Fin n ⊕ Fin n) × Fin m) := ⟨(Sum.inl ⟨0, hn⟩, ⟨0, hm⟩)⟩
  have h2M : HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix M)
      (bipartiteSignatureOfMatrix M) :=
    (bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff hM.entry_dichotomy).mpr
      hM.isOrthogonalSigned
  refine exists_bipartite_on_type_of_card_eq (isBipartite_bipartiteSignedGraphOfMatrix M) h2M ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Existential form of the `4mn`-vertex bipartite two-eigenvalue product construction on
`Fin (2 * n)` and `Fin (2 * m)`. -/
theorem exists_bipartite_fin_four_mul_mul_of_exists {n m : ℕ}
    (h₁ : ∃ (G₁ : SimpleGraph (Fin (2 * n))) (s₁ : G₁.EdgeLabeling ℤˣ),
      G₁.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G₁ s₁)
    (h₂ : ∃ (G₂ : SimpleGraph (Fin (2 * m))) (s₂ : G₂.EdgeLabeling ℤˣ),
      G₂.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G₂ s₂) :
    ∃ (G : SimpleGraph (Fin (4 * m * n))) (s : G.EdgeLabeling ℤˣ),
      G.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G s := by
  obtain ⟨G₁, s₁, hBip₁, h2₁⟩ := h₁
  obtain ⟨G₂, s₂, hBip₂, h2₂⟩ := h₂
  exact exists_bipartite_hasTwoDistinctSignedEigenvalues_four_mul_mul
    (Fintype.card_fin (2 * n)) (Fintype.card_fin (2 * m)) hBip₁ hBip₂ h2₁ h2₂

/-- Direct `2mn`-vertex bipartite two-eigenvalue product construction obtained by taking `C₁ ⊗ₖ C₂`
on the underlying `n × n` and `m × m` orthogonal signed matrices. -/
theorem exists_bipartite_hasTwoDistinctSignedEigenvalues_two_mul_mul
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {s₁ : G₁.EdgeLabeling ℤˣ}
    {G₂ : SimpleGraph V₂} {s₂ : G₂.EdgeLabeling ℤˣ} {n m : ℕ}
    (hcard₁ : Fintype.card V₁ = 2 * n) (hcard₂ : Fintype.card V₂ = 2 * m)
    (hBip₁ : G₁.IsBipartite) (hBip₂ : G₂.IsBipartite)
    (h₁ : HasTwoDistinctSignedEigenvalues G₁ s₁)
    (h₂ : HasTwoDistinctSignedEigenvalues G₂ s₂) :
    ∃ (G : SimpleGraph (Fin (2 * m * n))) (s : G.EdgeLabeling ℤˣ),
      G.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G s := by
  have hn : 1 ≤ n := by have := h₁.two_le_card_verts; omega
  have hm : 1 ≤ m := by have := h₂.two_le_card_verts; omega
  obtain ⟨_, C₁, hC₁', _⟩ :=
    (bipartite_hasTwoDistinctSignedEigenvalues_iff G₁ s₁ hn hcard₁ hBip₁).mp h₁
  obtain ⟨α, hC₁⟩ := isOrthogonalSigned_iff.mp hC₁'
  obtain ⟨_, C₂, hC₂', _⟩ :=
    (bipartite_hasTwoDistinctSignedEigenvalues_iff G₂ s₂ hm hcard₂ hBip₂).mp h₂
  obtain ⟨β, hC₂⟩ := isOrthogonalSigned_iff.mp hC₂'
  let M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := C₁ ⊗ₖ C₂
  have hM : IsOrthogonalSignedWith (α * β) M := hC₁.kronecker hC₂
  have : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have h2M : HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix M)
      (bipartiteSignatureOfMatrix M) :=
    (bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff hM.entry_dichotomy).mpr
      hM.isOrthogonalSigned
  refine exists_bipartite_on_type_of_card_eq (isBipartite_bipartiteSignedGraphOfMatrix M) h2M ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The Kronecker product `I_n ⊗ₖ H_2` of the `n × n` identity matrix with the `2 × 2`
Sylvester–Hadamard matrix `hadamardTwo`. -/
def kronIdentityHadamardTwo (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ hadamardTwo

/-- Definitional expansion of `kronIdentityHadamardTwo`. -/
theorem kronIdentityHadamardTwo_def (n : ℕ) :
    kronIdentityHadamardTwo n = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ hadamardTwo := by rfl

@[simp, grind =]
theorem kronIdentityHadamardTwo_apply (n : ℕ) (p q : Fin n × Fin 2) :
    kronIdentityHadamardTwo n p q =
      (1 : Matrix (Fin n) (Fin n) ℝ) p.1 q.1 * hadamardTwo p.2 q.2 := by rfl

/-- `kronIdentityHadamardTwo n` is symmetric for every `n`. -/
theorem isSymm_kronIdentityHadamardTwo (n : ℕ) : (kronIdentityHadamardTwo n).IsSymm :=
  isSymm_kronecker Matrix.isSymm_one isSymm_hadamardTwo

/-- The `n × n` identity matrix over any ring with `1` satisfies `IsOrthogonalSignedWith 1`. -/
theorem isOrthogonalSignedWith_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] :
    IsOrthogonalSignedWith 1 (1 : Matrix n n R) := by
  refine isOrthogonalSignedWith_iff.mpr ⟨Nat.zero_lt_one, fun i j ↦ ?_, by simp, by simp⟩
  by_cases hij : i = j
  · subst hij; exact Or.inr (Or.inl (Matrix.one_apply_eq i))
  · exact Or.inl (Matrix.one_apply_ne hij)

/-- For every `n : ℕ`, `kronIdentityHadamardTwo n` satisfies `IsOrthogonalSignedWith 2`. -/
theorem isOrthogonalSignedWith_kronIdentityHadamardTwo (n : ℕ) :
    IsOrthogonalSignedWith 2 (kronIdentityHadamardTwo n) := by
  have h := (isOrthogonalSignedWith_one (n := Fin n) (R := ℝ)).kronecker
    isOrthogonalSignedWith_hadamardTwo
  rwa [Nat.one_mul] at h

/-- Any real symmetric matrix `M` of order `2 * n` with `M.trace = 0` satisfying
`IsOrthogonalSignedWith α M` has characteristic roots `√α` and `-√α`, each of multiplicity `n`. -/
theorem IsOrthogonalSignedWith.roots_charpoly_of_isSymm_trace_zero {V : Type*}
    [Fintype V] [DecidableEq V] {α n : ℕ} {M : Matrix V V ℝ}
    (hM : IsOrthogonalSignedWith α M) (hSymm : M.IsSymm)
    (htr : M.trace = 0) (hcard : Fintype.card V = 2 * n) :
    M.charpoly.roots =
      Multiset.replicate n (Real.sqrt α) + Multiset.replicate n (-Real.sqrt α) := by
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hM.pos
  let r : ℝ := Real.sqrt α
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hα_pos
  have hr_ne : r ≠ -r := by linarith
  have hMsq : M ^ 2 = (α : ℝ) • (1 : Matrix V V ℝ) := by
    rw [sq, ← hSymm.eq]
    nth_rw 1 [hSymm.eq]
    exact hM.mul_transpose
  have hsq : Polynomial.aeval M (Polynomial.X ^ 2 - Polynomial.C (α : ℝ)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_eq_zero]
    exact hMsq
  have hmem_roots : ∀ μ ∈ M.charpoly.roots, μ = r ∨ μ = -r := fun μ hμ ↦ by
    have hev := (aeval_eq_zero_iff_forall_mem_spectrum hSymm _).mp hsq μ
      ((Matrix.mem_spectrum_iff_mem_roots_charpoly M μ).mpr hμ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hev
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hev, Real.sq_sqrt hα_pos.le])
  let a : ℕ := M.charpoly.roots.count r
  let b : ℕ := M.charpoly.roots.count (-r)
  have hdecomp : M.charpoly.roots = Multiset.replicate a r + Multiset.replicate b (-r) := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxr : x = r
    · subst hxr; simp [a, hr_ne.symm]
    · by_cases hxnr : x = -r
      · subst hxnr; simp [b, hr_ne]
      · simp [Ne.symm hxr, Ne.symm hxnr,
          Multiset.count_eq_zero.mpr fun hx ↦ (hmem_roots x hx).elim hxr hxnr]
  have hab_card : a + b = 2 * n := by
    have hc := hSymm.card_roots_charpoly_eq_card
    rw [hdecomp, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, hcard] at hc
    omega
  have hsum : (a : ℝ) * r + (b : ℝ) * (-r) = 0 := by
    have htr' := Matrix.trace_eq_sum_roots_charpoly_of_splits hSymm.splits_charpoly_real
    rw [htr, hdecomp, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul] at htr'
    exact htr'.symm
  have hab_real : (a : ℝ) = (b : ℝ) := by
    rcases mul_eq_zero.mp (show ((a : ℝ) - (b : ℝ)) * r = 0 by linarith) with h0 | h0 <;> linarith
  have hab : a = b := Nat.cast_inj.mp hab_real
  rw [hdecomp, show a = n by omega, show b = n by omega]

/-- The characteristic roots of `kronIdentityHadamardTwo n` consist of `√2` with multiplicity `n`
and `-√2` with multiplicity `n`. -/
theorem roots_charpoly_kronIdentityHadamardTwo (n : ℕ) :
    (kronIdentityHadamardTwo n).charpoly.roots =
      Multiset.replicate n (Real.sqrt 2) + Multiset.replicate n (-Real.sqrt 2) := by
  have htr2 : hadamardTwo.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
  have htr : (kronIdentityHadamardTwo n).trace = 0 := by
    rw [kronIdentityHadamardTwo_def, Matrix.trace_kronecker, htr2, mul_zero]
  simpa using (isOrthogonalSignedWith_kronIdentityHadamardTwo n).roots_charpoly_of_isSymm_trace_zero
    (isSymm_kronIdentityHadamardTwo n) htr (by simp [Nat.mul_comm])

/-- For every positive integer `n` (`1 ≤ n`), there exist an orthogonal signed matrix
`A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ` with parameter `2` and a `2`-regular bipartite signed
graph `(G, s)` on `Fin (4 * n)` having two distinct signed eigenvalues. -/
theorem exists_isOrthogonalSignedWith_two_mul_and_bipartite_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (∃ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, IsOrthogonalSignedWith 2 A) ∧
      ∃ (G : SimpleGraph (Fin (4 * n))) (s : G.EdgeLabeling ℤˣ),
        G.IsBipartite ∧ HasTwoDistinctSignedEigenvalues G s := by
  have hcardA : Fintype.card (Fin n × Fin 2) = Fintype.card (Fin (2 * n)) := by
    simp [Nat.mul_comm]
  let eA : Fin n × Fin 2 ≃ Fin (2 * n) := Fintype.equivOfCardEq hcardA
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := (kronIdentityHadamardTwo n).reindex eA eA
  have hA : IsOrthogonalSignedWith 2 A :=
    (isOrthogonalSignedWith_kronIdentityHadamardTwo n).reindex eA eA
  refine ⟨⟨A, hA⟩, ?_⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have h2A : HasTwoDistinctSignedEigenvalues (bipartiteSignedGraphOfMatrix A)
      (bipartiteSignatureOfMatrix A) :=
    (bipartiteSignedGraphOfMatrix_hasTwoDistinctSignedEigenvalues_iff hA.entry_dichotomy).mpr
      hA.isOrthogonalSigned
  refine exists_bipartite_on_type_of_card_eq (isBipartite_bipartiteSignedGraphOfMatrix A) h2A ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end KroneckerBipartiteCorollaries

/-! ### Symmetric Block Doubling and Antisymmetric Identity Shifts -/

section BlockDoublingAndSkewShift

/-- The `2 × 2` symmetric block doubling
`B = [[C + 1, C - 1], [C - 1, -C - 1]]` on `n ⊕ n` associated to a square matrix `C`. -/
def doubledSymmOrthogonal {n R : Type*} [DecidableEq n] [Ring R]
    (C : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)

/-- Definitional expansion of `doubledSymmOrthogonal`. -/
theorem doubledSymmOrthogonal_def {n R : Type*} [DecidableEq n] [Ring R] (C : Matrix n n R) :
    doubledSymmOrthogonal C = Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) := by rfl

@[simp, grind =] theorem doubledSymmOrthogonal_inl_inl {n R : Type*} [DecidableEq n] [Ring R]
    (C : Matrix n n R) (i j : n) : doubledSymmOrthogonal C (Sum.inl i) (Sum.inl j) = (C + 1) i j :=
  by rfl
@[simp, grind =] theorem doubledSymmOrthogonal_inl_inr {n R : Type*} [DecidableEq n] [Ring R]
    (C : Matrix n n R) (i j : n) : doubledSymmOrthogonal C (Sum.inl i) (Sum.inr j) = (C - 1) i j :=
  by rfl
@[simp, grind =] theorem doubledSymmOrthogonal_inr_inl {n R : Type*} [DecidableEq n] [Ring R]
    (C : Matrix n n R) (i j : n) : doubledSymmOrthogonal C (Sum.inr i) (Sum.inl j) = (C - 1) i j :=
  by rfl
@[simp, grind =] theorem doubledSymmOrthogonal_inr_inr {n R : Type*} [DecidableEq n] [Ring R]
    (C : Matrix n n R) (i j : n) :
    doubledSymmOrthogonal C (Sum.inr i) (Sum.inr j) = (-C - 1) i j := by rfl

/-- If `C` is symmetric, then `doubledSymmOrthogonal C` is symmetric. -/
theorem isSymm_doubledSymmOrthogonal {n R : Type*} [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hC : C.IsSymm) : (doubledSymmOrthogonal C).IsSymm :=
  Matrix.IsSymm.fromBlocks (hC.add Matrix.isSymm_one) (hC.sub Matrix.isSymm_one).eq
    (hC.neg.sub Matrix.isSymm_one)

/-- Unconditional block-square formula for `doubledSymmOrthogonal C` over any ring `R`: both
diagonal blocks equal `2 • (C ^ 2) + 2 • 1` and both off-diagonal blocks vanish. -/
theorem sq_doubledSymmOrthogonal_eq_fromBlocks {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) :
    (doubledSymmOrthogonal C) ^ 2 =
      Matrix.fromBlocks (2 • (C ^ 2) + 2 • (1 : Matrix n n R)) 0
        0 (2 • (C ^ 2) + 2 • (1 : Matrix n n R)) := by
  rw [sq, doubledSymmOrthogonal_def, Matrix.fromBlocks_multiply]
  have h11 : (C + 1) * (C + 1) + (C - 1) * (C - 1) = 2 • (C ^ 2) + 2 • (1 : Matrix n n R) := by
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul,
      ← sq, two_smul, two_smul]; abel
  have hpm1 : (C + 1) * (C - 1) = C * C - (1 : Matrix n n R) := by
    rw [add_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul]; abel
  have hpm2 : (C - 1) * (C + 1) = C * C - (1 : Matrix n n R) := by
    rw [sub_mul, mul_add, mul_add, mul_one, one_mul, one_mul]; abel
  have hneg : -C - (1 : Matrix n n R) = -(C + 1) := by abel
  have h12 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = (0 : Matrix n n R) := by
    rw [hneg, mul_neg, hpm1, hpm2, add_neg_cancel]
  have h21 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = (0 : Matrix n n R) := by
    rw [hneg, neg_mul, hpm2, hpm1, add_neg_cancel]
  have h22 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) = 2 • (C ^ 2) + 2 • (1 : Matrix n n R) := by
    rw [hneg, neg_mul_neg, add_comm, h11]
  rw [h11, h12, h21, h22]

/-- If `C` is symmetric and satisfies `IsOrthogonalSignedWith α C`, then
`(doubledSymmOrthogonal C) ^ 2 = ((2 * α + 2 : ℕ) : R) • 1`. -/
theorem sq_doubledSymmOrthogonal {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] {α : ℕ}
    {C : Matrix n n R} (hSymm : C.IsSymm) (hC : IsOrthogonalSignedWith α C) :
    (doubledSymmOrthogonal C) ^ 2 = ((2 * α + 2 : ℕ) : R) • (1 : Matrix (n ⊕ n) (n ⊕ n) R) := by
  have hCsq : C ^ 2 = (α : R) • (1 : Matrix n n R) := by
    rw [sq]; nth_rw 2 [← hSymm.eq]; exact hC.mul_transpose
  have hblock : 2 • (C ^ 2) + 2 • (1 : Matrix n n R) =
      ((2 * α + 2 : ℕ) : R) • (1 : Matrix n n R) := by
    rw [hCsq]; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [two_smul, two_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_mul,
        ← one_add_one_eq_two]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, add_zero]
  rw [sq_doubledSymmOrthogonal_eq_fromBlocks, hblock, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]; simp

private lemma entry_dichotomy_add_one {n R : Type*} [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hdiag : ∀ i, C i i = 0)
    (hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) (i j : n) :
    (C + 1) i j = 0 ∨ (C + 1) i j = 1 ∨ (C + 1) i j = -1 := by
  by_cases hij : i = j
  · subst hij; exact Or.inr (Or.inl (by simp [hdiag i]))
  · simpa [Matrix.one_apply_ne hij] using hentry i j

private lemma entry_dichotomy_sub_one {n R : Type*} [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hdiag : ∀ i, C i i = 0)
    (hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) (i j : n) :
    (C - 1) i j = 0 ∨ (C - 1) i j = 1 ∨ (C - 1) i j = -1 := by
  by_cases hij : i = j
  · subst hij; exact Or.inr (Or.inr (by simp [hdiag i]))
  · simpa [Matrix.one_apply_ne hij] using hentry i j

private lemma entry_dichotomy_neg_sub_one {n R : Type*} [DecidableEq n] [Ring R]
    {C : Matrix n n R} (hdiag : ∀ i, C i i = 0)
    (hentry : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) (i j : n) :
    (-C - 1) i j = 0 ∨ (-C - 1) i j = 1 ∨ (-C - 1) i j = -1 := by
  by_cases hij : i = j
  · subst hij; exact Or.inr (Or.inr (by simp [hdiag i]))
  · simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_ne hij, sub_zero]
    rcases hentry i j with h | h | h <;>
      [exact Or.inl (by simp [h]); exact Or.inr (Or.inr (by simp [h]));
        exact Or.inr (Or.inl (by simp [h]))]

/-- If `C` is symmetric, has zero diagonal, and satisfies `IsOrthogonalSignedWith α C`, then
`doubledSymmOrthogonal C` satisfies `IsOrthogonalSignedWith (2 * α + 2)`. -/
theorem IsOrthogonalSignedWith.doubledSymmOrthogonal {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {α : ℕ} {C : Matrix n n R} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (2 * α + 2) (doubledSymmOrthogonal C) := by
  have hBsymm := isSymm_doubledSymmOrthogonal hSymm
  have hsq := sq_doubledSymmOrthogonal hSymm hC; rw [sq] at hsq
  refine isOrthogonalSignedWith_iff.mpr ⟨by omega, ?_, by rwa [hBsymm.eq], by rwa [hBsymm.eq]⟩
  rintro (i | i) (j | j)
  · exact entry_dichotomy_add_one hdiag hC.entry_dichotomy i j
  · exact entry_dichotomy_sub_one hdiag hC.entry_dichotomy i j
  · exact entry_dichotomy_sub_one hdiag hC.entry_dichotomy i j
  · exact entry_dichotomy_neg_sub_one hdiag hC.entry_dichotomy i j

/-- If `C` is symmetric, has zero diagonal, and satisfies `IsOrthogonalSigned C`, then
`doubledSymmOrthogonal C` is a symmetric orthogonal signed matrix. -/
theorem IsOrthogonalSigned.doubledSymmOrthogonal {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {C : Matrix n n R} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (doubledSymmOrthogonal C) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  exact (hα.doubledSymmOrthogonal hSymm hdiag).isOrthogonalSigned

/-- Concrete `2 × 2` zero-diagonal symmetric orthogonal signed matrix `[[0, 1], [1, 0]]` with
parameter `α = 1`, witnessing `(doubledSymmOrthogonal C) ^ 2 = (2 * α + 2) • 1 = 4 • 1 ≠ 3 • 1`. -/
def lemmaFourScalarWitness : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional expansion of `lemmaFourScalarWitness`. -/
theorem lemmaFourScalarWitness_def :
    lemmaFourScalarWitness = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by rfl

@[simp, grind =]
theorem lemmaFourScalarWitness_apply (i j : Fin 2) :
    lemmaFourScalarWitness i j = ![![(0 : ℝ), 1], ![1, 0]] i j := by rfl

/-- `lemmaFourScalarWitness` is symmetric, has zero diagonal, satisfies `IsOrthogonalSignedWith 1`,
and satisfies `(doubledSymmOrthogonal lemmaFourScalarWitness) ^ 2 = 4 • 1 ≠ 3 • 1`. -/
theorem sq_doubledSymmOrthogonal_lemmaFourScalarWitness :
    lemmaFourScalarWitness.IsSymm ∧
      (∀ i : Fin 2, lemmaFourScalarWitness i i = 0) ∧
      IsOrthogonalSignedWith 1 lemmaFourScalarWitness ∧
      (doubledSymmOrthogonal lemmaFourScalarWitness) ^ 2 =
        (4 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
      (doubledSymmOrthogonal lemmaFourScalarWitness) ^ 2 ≠
        ((1 + 2 : ℕ) : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
  have hSymm : lemmaFourScalarWitness.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdiag : ∀ i : Fin 2, lemmaFourScalarWitness i i = 0 := fun i ↦ by fin_cases i <;> simp
  have hOrth : IsOrthogonalSignedWith 1 lemmaFourScalarWitness := by
    refine isOrthogonalSignedWith_of_mul_transpose Nat.zero_lt_one
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : (doubledSymmOrthogonal lemmaFourScalarWitness) ^ 2 =
      (4 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    simpa using sq_doubledSymmOrthogonal hSymm hOrth
  refine ⟨hSymm, hdiag, hOrth, hsq, fun hbad ↦ ?_⟩
  have h00 := congr_fun (congr_fun (hsq.symm.trans hbad) (Sum.inl 0)) (Sum.inl 0)
  simp at h00

/-- If `C` is antisymmetric (`Cᵀ = -C`), has zero diagonal, and satisfies
`IsOrthogonalSignedWith α C`, then `C + 1` satisfies `IsOrthogonalSignedWith (α + 1)`. -/
theorem IsOrthogonalSignedWith.add_one_of_transpose_eq_neg {n R : Type*} [Fintype n]
    [DecidableEq n] [Ring R] {α : ℕ} {C : Matrix n n R}
    (hskew : Cᵀ = -C) (hdiag : ∀ i, C i i = 0) (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (α + 1) (C + 1) := by
  refine isOrthogonalSignedWith_iff.mpr
    ⟨by omega, entry_dichotomy_add_one hdiag hC.entry_dichotomy, ?_, ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, mul_add,
      mul_one, one_mul, one_mul, hC.mul_transpose, hskew]
    ext i j; by_cases hij : i = j <;> simp [hij, hdiag]
  · rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, mul_add,
      mul_one, one_mul, one_mul, hC.transpose_mul, hskew]
    ext i j; by_cases hij : i = j <;> simp [hij, hdiag]

/-- Existential orthogonal signed closure of `C ↦ C + 1` for antisymmetric zero-diagonal matrices.
-/
theorem IsOrthogonalSigned.add_one_of_transpose_eq_neg {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {C : Matrix n n R} (hskew : Cᵀ = -C) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSigned C) : IsOrthogonalSigned (C + 1) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  exact (hα.add_one_of_transpose_eq_neg hskew hdiag).isOrthogonalSigned

/-- Over `ℝ`, antisymmetry `Cᵀ = -C` automatically forces zero diagonal, so `IsOrthogonalSignedWith`
passes directly from `C` to `C + 1`. -/
theorem IsOrthogonalSignedWith.add_one_of_transpose_eq_neg_real {n : Type*} [Fintype n]
    [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ}
    (hskew : Cᵀ = -C) (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (α + 1) (C + 1) := by
  have hdiag : ∀ i : n, C i i = 0 := fun i ↦ by
    have hii := congr_fun (congr_fun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
    linarith
  exact hC.add_one_of_transpose_eq_neg hskew hdiag

/-- Concrete skew-Hadamard instance: shifting `conferenceFour` by `1` produces an order-`4` real
Hadamard matrix (`IsOrthogonalSignedWith 4 (conferenceFour + 1)`). -/
theorem isHadamard_conferenceFour_add_one : (conferenceFour + 1).IsHadamard := by
  have hOrth : IsOrthogonalSignedWith 4 (conferenceFour + 1) :=
    isOrthogonalSignedWith_conferenceFour.add_one_of_transpose_eq_neg_real transpose_conferenceFour
  have hOrth' : IsOrthogonalSignedWith (Fintype.card (Fin 4)) (conferenceFour + 1) := by
    rwa [Fintype.card_fin]
  refine isHadamard_real_iff_entry_and_isOrthogonalSignedWith.mpr ⟨fun i j ↦ ?_, hOrth'⟩
  by_cases hij : i = j
  · subst hij
    exact Or.inl (by
      rw [Matrix.add_apply, isConferenceMatrix_conferenceFour.diag_eq_zero i,
        Matrix.one_apply_eq, zero_add])
  · simpa [Matrix.one_apply_ne hij] using isConferenceMatrix_conferenceFour.ne_diag_dichotomy hij

end BlockDoublingAndSkewShift

/-! ### Williamson Block Array, Repaired Orthogonality Criterion, and Specializations -/

section WilliamsonMethod

/-- The `4 × 4` block array `[[A₁, A₂, A₃, A₄], [-A₂, A₁, -A₄, A₃], [-A₃, A₄, A₁, -A₂],
[-A₄, -A₃, A₂, A₁]]` in `Matrix (Fin 4) (Fin 4) (Matrix n n R)` underlying `williamsonMatrix`. -/
def williamsonBlockArray {n R : Type*} [Neg R]
    (A₁ A₂ A₃ A₄ : Matrix n n R) : Matrix (Fin 4) (Fin 4) (Matrix n n R) :=
  Matrix.of ![![A₁, A₂, A₃, A₄], ![-A₂, A₁, -A₄, A₃], ![-A₃, A₄, A₁, -A₂], ![-A₄, -A₃, A₂, A₁]]

/-- Definitional expansion of `williamsonBlockArray`. -/
theorem williamsonBlockArray_def {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R) :
    williamsonBlockArray A₁ A₂ A₃ A₄ =
      Matrix.of
        ![![A₁, A₂, A₃, A₄], ![-A₂, A₁, -A₄, A₃], ![-A₃, A₄, A₁, -A₂], ![-A₄, -A₃, A₂, A₁]] := by
  rfl

/-- Williamson's `4n × 4n` block matrix on `Fin 4 × n` built from four `n × n` matrices
`A₁, A₂, A₃, A₄` via the quaternion-type block array `williamsonBlockArray`. -/
def williamsonMatrix {n R : Type*} [Neg R]
    (A₁ A₂ A₃ A₄ : Matrix n n R) : Matrix (Fin 4 × n) (Fin 4 × n) R :=
  Matrix.comp (Fin 4) (Fin 4) n n R (williamsonBlockArray A₁ A₂ A₃ A₄)

/-- Definitional expansion of `williamsonMatrix`. -/
theorem williamsonMatrix_def {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R) :
    williamsonMatrix A₁ A₂ A₃ A₄ =
      Matrix.comp (Fin 4) (Fin 4) n n R (williamsonBlockArray A₁ A₂ A₃ A₄) := by rfl

/-- Entrywise evaluation of `williamsonMatrix` via `williamsonBlockArray`. -/
@[grind =]
theorem williamsonMatrix_apply {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (r s : Fin 4) (i j : n) :
    williamsonMatrix A₁ A₂ A₃ A₄ (r, i) (s, j) = williamsonBlockArray A₁ A₂ A₃ A₄ r s i j := by rfl

@[simp] theorem williamsonMatrix_zero_zero {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (0, i) (0, j) = A₁ i j := by rfl
@[simp] theorem williamsonMatrix_zero_one {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (0, i) (1, j) = A₂ i j := by rfl
@[simp] theorem williamsonMatrix_zero_two {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (0, i) (2, j) = A₃ i j := by rfl
@[simp] theorem williamsonMatrix_zero_three {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (0, i) (3, j) = A₄ i j := by rfl
@[simp] theorem williamsonMatrix_one_zero {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (1, i) (0, j) = -A₂ i j := by rfl
@[simp] theorem williamsonMatrix_one_one {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (1, i) (1, j) = A₁ i j := by rfl
@[simp] theorem williamsonMatrix_one_two {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (1, i) (2, j) = -A₄ i j := by rfl
@[simp] theorem williamsonMatrix_one_three {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (1, i) (3, j) = A₃ i j := by rfl
@[simp] theorem williamsonMatrix_two_zero {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (2, i) (0, j) = -A₃ i j := by rfl
@[simp] theorem williamsonMatrix_two_one {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (2, i) (1, j) = A₄ i j := by rfl
@[simp] theorem williamsonMatrix_two_two {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (2, i) (2, j) = A₁ i j := by rfl
@[simp] theorem williamsonMatrix_two_three {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (2, i) (3, j) = -A₂ i j := by rfl
@[simp] theorem williamsonMatrix_three_zero {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (3, i) (0, j) = -A₄ i j := by rfl
@[simp] theorem williamsonMatrix_three_one {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (3, i) (1, j) = -A₃ i j := by rfl
@[simp] theorem williamsonMatrix_three_two {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (3, i) (2, j) = A₂ i j := by rfl
@[simp] theorem williamsonMatrix_three_three {n R : Type*} [Neg R] (A₁ A₂ A₃ A₄ : Matrix n n R)
    (i j : n) : williamsonMatrix A₁ A₂ A₃ A₄ (3, i) (3, j) = A₁ i j := by rfl

private lemma williamsonMatrix_entry_dichotomy {n R : Type*} [Ring R]
    {A : Fin 4 → Matrix n n R}
    (hentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1) (p q : Fin 4 × n) :
    williamsonMatrix (A 0) (A 1) (A 2) (A 3) p q = 0 ∨
      williamsonMatrix (A 0) (A 1) (A 2) (A 3) p q = 1 ∨
      williamsonMatrix (A 0) (A 1) (A 2) (A 3) p q = -1 := by
  have hneg : ∀ {x : R}, (x = 0 ∨ x = 1 ∨ x = -1) → (-x = 0 ∨ -x = 1 ∨ -x = -1) := by
    rintro x (h | h | h) <;> [exact Or.inl (by simp [h]); exact Or.inr (Or.inr (by simp [h]));
      exact Or.inr (Or.inl (by simp [h]))]
  rcases p with ⟨r, i⟩; rcases q with ⟨s, j⟩
  fin_cases r <;> fin_cases s <;> first | exact hentry _ i j | exact hneg (hentry _ i j)

/-- Master block-orthogonality identity for `williamsonMatrix`: over any commutative ring `R`, if
`A r * (A s)ᵀ` is symmetric for every `r, s : Fin 4`, then `H * Hᵀ` is the `4 × 4` block-diagonal
matrix with every diagonal block equal to `∑ r : Fin 4, A r * (A r)ᵀ`. -/
theorem williamsonMatrix_mul_transpose_of_isSymm_mul_transpose
    {n R : Type*} [Fintype n] [CommRing R]
    (A : Fin 4 → Matrix n n R) (hsymm : ∀ r s : Fin 4, (A r * (A s)ᵀ).IsSymm) :
    williamsonMatrix (A 0) (A 1) (A 2) (A 3) *
        (williamsonMatrix (A 0) (A 1) (A 2) (A 3))ᵀ =
      Matrix.comp (Fin 4) (Fin 4) n n R
        (Matrix.diagonal fun _ : Fin 4 ↦ ∑ r : Fin 4, A r * (A r)ᵀ) := by
  have hswap : ∀ r s : Fin 4, A s * (A r)ᵀ = A r * (A s)ᵀ := fun r s ↦ by
    have h := (hsymm r s).eq
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at h
  let W := williamsonBlockArray (A 0) (A 1) (A 2) (A 3)
  change Matrix.compRingEquiv (Fin 4) n R W *
      Matrix.compRingEquiv (Fin 4) n R (Wᵀ.map (·ᵀ)) =
    Matrix.comp (Fin 4) (Fin 4) n n R
      (Matrix.diagonal fun _ : Fin 4 ↦ ∑ r : Fin 4, A r * (A r)ᵀ)
  rw [← map_mul (Matrix.compRingEquiv (Fin 4) n R), Matrix.compRingEquiv_apply]
  congr 1
  refine Matrix.ext fun r s ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> decide
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [W, williamsonBlockArray, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.transpose_neg, mul_neg, neg_mul, neg_neg,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
      hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3] <;>
    abel

/-- Pairwise commuting symmetric matrices satisfy `(A r * (A s)ᵀ).IsSymm` for all `r, s`. -/
theorem isSymm_mul_transpose_of_isSymm_commute {n R : Type*} [Fintype n] [CommRing R]
    {A : Fin 4 → Matrix n n R} (hsymm : ∀ r, (A r).IsSymm) (hcomm : ∀ r s, Commute (A r) (A s))
    (r s : Fin 4) : (A r * (A s)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, (hsymm r).eq, (hsymm s).eq,
    (hcomm s r).eq]

private lemma comp_diagonal_eq_smul_one_iff {n R : Type*} [DecidableEq n] [Ring R]
    (S : Matrix n n R) (c : R) :
    Matrix.comp (Fin 4) (Fin 4) n n R (Matrix.diagonal fun _ : Fin 4 ↦ S) =
        c • (1 : Matrix (Fin 4 × n) (Fin 4 × n) R) ↔
      S = c • (1 : Matrix n n R) := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, ?_⟩
  · simpa [Matrix.one_apply] using congr_fun (congr_fun h (0, i)) (0, j)
  · rintro rfl; ext ⟨r, i⟩ ⟨s, j⟩; by_cases hrs : r = s <;> by_cases hij : i = j <;> simp [hrs, hij]

/-- Unconditional algebraic identity for commuting symmetric blocks: for any scalar `c : R` over a
commutative ring `R`, `williamsonMatrix (A 0) (A 1) (A 2) (A 3) * (...)ᵀ = c • 1` holds if and only
if `∑ r : Fin 4, (A r) ^ 2 = c • 1`. -/
theorem williamsonMatrix_mul_transpose_eq_smul_one_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Fin 4 → Matrix n n R) (hsymm : ∀ r, (A r).IsSymm)
    (hcomm : ∀ r s, Commute (A r) (A s)) (c : R) :
    williamsonMatrix (A 0) (A 1) (A 2) (A 3) *
        (williamsonMatrix (A 0) (A 1) (A 2) (A 3))ᵀ =
          c • (1 : Matrix (Fin 4 × n) (Fin 4 × n) R) ↔
      ∑ r : Fin 4, (A r) ^ 2 = c • (1 : Matrix n n R) := by
  rw [williamsonMatrix_mul_transpose_of_isSymm_mul_transpose A
    (isSymm_mul_transpose_of_isSymm_commute hsymm hcomm), comp_diagonal_eq_smul_one_iff]
  have hsq : (∑ r : Fin 4, A r * (A r)ᵀ) = ∑ r : Fin 4, (A r) ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [(hsymm r).eq, sq]
  rw [hsq]

/-- Bridge between constant row zero-count `z` and constant row nonzero-support count
`Fintype.card n - z` on a finite index type `n`. -/
theorem card_filter_ne_zero_eq_sub_of_card_filter_eq_zero {n R : Type*} [Fintype n] [Zero R]
    (M : Matrix n n R) [∀ i j, Decidable (M i j = 0)] [∀ i j, Decidable (M i j ≠ 0)]
    {z : ℕ} {i : n} (hz : (Finset.univ.filter fun j : n ↦ M i j = 0).card = z) :
    (Finset.univ.filter fun j : n ↦ M i j ≠ 0).card = Fintype.card n - z := by
  have hsum : ∑ j : n, ((if M i j = 0 then (1 : ℕ) else 0) +
      (if M i j ≠ 0 then 1 else 0)) = ∑ _ : n, 1 :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases hj : M i j = 0 <;> simp [hj]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ] at hsum
  simp only [Nat.cast_id, smul_eq_mul, mul_one, hz] at hsum
  omega

private lemma sq_diag_eq_card_filter_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} [∀ i j, Decidable (M i j ≠ 0)]
    (hsymm : M.IsSymm) (hentry : ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) (i : n) :
    (M ^ 2) i i = ((Finset.univ.filter fun j : n ↦ M i j ≠ 0).card : ℝ) := by
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ j : n, M i j * M j i = if M i j ≠ 0 then (1 : ℝ) else 0 := fun j ↦ by
    rw [hsymm.apply i j]
    rcases hentry i j with h | h | h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- Repaired Williamson orthogonality characterization: for mutually commuting symmetric `(0, ±1)`
matrices `A : Fin 4 → Matrix n n ℝ` on a nonempty finite index type `n` with constant row-support
counts `k : Fin 4 → ℕ`, `williamsonMatrix (A 0) (A 1) (A 2) (A 3)` is an orthogonal signed matrix
iff `0 < ∑ r : Fin 4, k r` and `∑ r : Fin 4, (A r) ^ 2 = ((∑ r : Fin 4, k r : ℕ) : ℝ) • 1`. -/
theorem williamsonMatrix_isOrthogonalSigned_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Fin 4 → Matrix n n ℝ) (k : Fin 4 → ℕ)
    [∀ r i j, Decidable (A r i j ≠ 0)]
    (hsymm : ∀ r, (A r).IsSymm)
    (hentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1)
    (hrow : ∀ r i, (Finset.univ.filter fun j : n ↦ A r i j ≠ 0).card = k r)
    (hcomm : ∀ r s, Commute (A r) (A s)) :
    IsOrthogonalSigned (williamsonMatrix (A 0) (A 1) (A 2) (A 3)) ↔
      0 < ∑ r : Fin 4, k r ∧
        ∑ r : Fin 4, (A r) ^ 2 = ((∑ r : Fin 4, k r : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
  constructor
  · intro hOrth
    obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hOrth
    have hsum : ∑ r : Fin 4, (A r) ^ 2 = (α : ℝ) • (1 : Matrix n n ℝ) :=
      (williamsonMatrix_mul_transpose_eq_smul_one_iff A hsymm hcomm (α : ℝ)).mp hα.mul_transpose
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hdiag := congr_fun (congr_fun hsum i₀) i₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      at hdiag
    have hrow_sum : ∑ r : Fin 4, ((A r) ^ 2) i₀ i₀ = ((∑ r : Fin 4, k r : ℕ) : ℝ) := by
      calc
        ∑ r : Fin 4, ((A r) ^ 2) i₀ i₀ =
            ∑ r : Fin 4, ((Finset.univ.filter fun j : n ↦ A r i₀ j ≠ 0).card : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ sq_diag_eq_card_filter_ne_zero (hsymm r) (hentry r) i₀
        _ = ∑ r : Fin 4, (k r : ℝ) := Finset.sum_congr rfl fun r _ ↦ by rw [hrow r i₀]
        _ = ((∑ r : Fin 4, k r : ℕ) : ℝ) := by push_cast; rfl
    rw [hrow_sum] at hdiag
    have hα_eq : α = ∑ r : Fin 4, k r := Nat.cast_inj.mp hdiag.symm
    subst hα_eq
    exact ⟨hα.pos, hsum⟩
  · rintro ⟨hpos, hsum⟩
    have hmul := (williamsonMatrix_mul_transpose_eq_smul_one_iff A hsymm hcomm
      ((∑ r : Fin 4, k r : ℕ) : ℝ)).mpr hsum
    exact (isOrthogonalSignedWith_of_mul_transpose hpos
      (williamsonMatrix_entry_dichotomy hentry) hmul).isOrthogonalSigned

/-- Pure biconditional form of the Williamson orthogonality criterion when at least one of the four
symmetric `(0, ±1)` blocks has positive row support (`0 < ∑ r : Fin 4, k r`). -/
theorem williamsonMatrix_isOrthogonalSigned_iff_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Fin 4 → Matrix n n ℝ) (k : Fin 4 → ℕ)
    [∀ r i j, Decidable (A r i j ≠ 0)]
    (hpos : 0 < ∑ r : Fin 4, k r) (hsymm : ∀ r, (A r).IsSymm)
    (hentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1)
    (hrow : ∀ r i, (Finset.univ.filter fun j : n ↦ A r i j ≠ 0).card = k r)
    (hcomm : ∀ r s, Commute (A r) (A s)) :
    IsOrthogonalSigned (williamsonMatrix (A 0) (A 1) (A 2) (A 3)) ↔
      ∑ r : Fin 4, (A r) ^ 2 = ((∑ r : Fin 4, k r : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
  rw [williamsonMatrix_isOrthogonalSigned_iff A k hsymm hentry hrow hcomm, and_iff_right hpos]

/-- Williamson orthogonality characterization phrased directly in terms of constant row zero-counts
`z : Fin 4 → ℕ`, with nonzero row counts `k r = Fintype.card n - z r`. -/
theorem williamsonMatrix_isOrthogonalSigned_iff_of_const_zeros {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Fin 4 → Matrix n n ℝ) (z : Fin 4 → ℕ)
    [∀ r i j, Decidable (A r i j = 0)] (hsymm : ∀ r, (A r).IsSymm)
    (hentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1)
    (hzero : ∀ r i, (Finset.univ.filter fun j : n ↦ A r i j = 0).card = z r)
    (hcomm : ∀ r s, Commute (A r) (A s)) :
    IsOrthogonalSigned (williamsonMatrix (A 0) (A 1) (A 2) (A 3)) ↔
      0 < ∑ r : Fin 4, (Fintype.card n - z r) ∧
        ∑ r : Fin 4, (A r) ^ 2 =
          ((∑ r : Fin 4, (Fintype.card n - z r) : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
  classical
  exact williamsonMatrix_isOrthogonalSigned_iff A (fun r ↦ Fintype.card n - z r) hsymm hentry
    (fun r i ↦ card_filter_ne_zero_eq_sub_of_card_filter_eq_zero (A r) (hzero r i)) hcomm

/-- Counterexample on `Fin 2` to the unguarded `⇐` implication when `∑ r, k r = 0`: taking all four
matrices equal to `0 : Matrix (Fin 2) (Fin 2) ℝ` satisfies symmetry, `{0, 1, -1}` entries, constant
`2` zeros (`0` nonzeros) per row, mutual commutativity, and `∑ r, (A r) ^ 2 = (∑ r, k r) • 1`, yet
`williamsonMatrix 0 0 0 0` is not an orthogonal signed matrix. -/
theorem williamsonMatrix_zero_counterexample :
    let A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let k : Fin 4 → ℕ := fun _ ↦ 0
    (∀ r, (A r).IsSymm) ∧
      (∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1) ∧
      (∀ r i, (Finset.univ.filter fun j : Fin 2 ↦ A r i j = 0).card = 2) ∧
      (∀ r i, (Finset.univ.filter fun j : Fin 2 ↦ A r i j ≠ 0).card = k r) ∧
      (∀ r s, Commute (A r) (A s)) ∧
      (∑ r : Fin 4, (A r) ^ 2 = ((∑ r : Fin 4, k r : ℕ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬IsOrthogonalSigned (williamsonMatrix (A 0) (A 1) (A 2) (A 3)) := by
  dsimp only
  refine ⟨fun _ ↦ Matrix.isSymm_zero, fun _ _ _ ↦ Or.inl rfl, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ Commute.zero_left 0, by simp, fun hOrth ↦ ?_⟩
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hOrth
  have hH0 : williamsonMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 = 0 := by
    ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;> simp
  have hmul := hα.mul_transpose
  rw [hH0, Matrix.transpose_zero, Matrix.mul_zero] at hmul
  have h00 := congr_fun (congr_fun hmul (0, 0)) (0, 0)
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hpos : (0 : ℝ) < α := Nat.cast_pos.mpr hα.pos
  linarith

/-- General non-symmetric Williamson construction: if `A : Fin 4 → Matrix n n ℝ` has entries in
`{0, 1, -1}`, pairwise symmetric products `A r * (A s)ᵀ`, and `∑ r : Fin 4, A r * (A r)ᵀ = α • 1`
with `0 < α`, then `williamsonMatrix (A 0) (A 1) (A 2) (A 3)` satisfies
`IsOrthogonalSignedWith α`. -/
theorem isOrthogonalSignedWith_williamsonMatrix_of_isSymm_mul_transpose
    {n : Type*} [Fintype n] [DecidableEq n] {α : ℕ} (hα : 0 < α) (A : Fin 4 → Matrix n n ℝ)
    (hentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1)
    (hsymm : ∀ r s : Fin 4, (A r * (A s)ᵀ).IsSymm)
    (hsum : ∑ r : Fin 4, A r * (A r)ᵀ = (α : ℝ) • (1 : Matrix n n ℝ)) :
    IsOrthogonalSignedWith α (williamsonMatrix (A 0) (A 1) (A 2) (A 3)) := by
  refine isOrthogonalSignedWith_of_mul_transpose hα (williamsonMatrix_entry_dichotomy hentry) ?_
  rw [williamsonMatrix_mul_transpose_of_isSymm_mul_transpose A hsymm, hsum]
  exact (comp_diagonal_eq_smul_one_iff _ _).mpr rfl

/-- Substituting the same orthogonal signed matrix `C` (not necessarily symmetric) into all four
slots of `williamsonMatrix` produces an orthogonal signed matrix with parameter `4 * α`. -/
theorem IsOrthogonalSignedWith.williamsonMatrix_const {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℕ} {C : Matrix n n ℝ} (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (4 * α) (williamsonMatrix C C C C) := by
  have hpos : 0 < 4 * α := Nat.mul_pos (by decide) hC.pos
  refine isOrthogonalSignedWith_williamsonMatrix_of_isSymm_mul_transpose hpos
    (fun _ ↦ C) (fun _ ↦ hC.entry_dichotomy)
    (fun _ _ ↦ by rw [hC.mul_transpose]; exact Matrix.isSymm_one.smul (α : ℝ)) ?_
  simp only [hC.mul_transpose, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext i j; by_cases hij : i = j <;> simp [hij, Nat.cast_mul]

/-- Existential orthogonal signed closure of `C ↦ williamsonMatrix C C C C` without symmetry. -/
theorem IsOrthogonalSigned.williamsonMatrix_const {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (williamsonMatrix C C C C) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  exact hα.williamsonMatrix_const.isOrthogonalSigned

private lemma commute_matrix_pm_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) :
    Commute C (C - 1) ∧ Commute C (C + 1) ∧
      Commute (C - 1) C ∧ Commute (C + 1) C ∧
      Commute (C - 1) (C + 1) ∧ Commute (C + 1) (C - 1) := by
  have hC : Commute C C := Commute.refl C
  have h1R : Commute C 1 := Commute.one_right C
  have h1L : Commute 1 C := Commute.one_left C
  exact ⟨hC.sub_right h1R, hC.add_right h1R, hC.sub_left h1L, hC.add_left h1L,
    (hC.add_right h1R).sub_left (h1L.add_right (Commute.one_left 1)),
    (hC.sub_right h1R).add_left (h1L.sub_right (Commute.one_left 1))⟩

private lemma sq_sub_one_add_sq_add_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (C : Matrix n n R) :
    (C - 1) ^ 2 + (C + 1) ^ 2 = 2 • (C ^ 2) + 2 • (1 : Matrix n n R) := by
  rw [sq (C - 1), sq (C + 1), sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add,
    mul_one, one_mul, one_mul, ← sq, two_smul, two_smul]
  abel

/-- For a symmetric zero-diagonal matrix `C` satisfying `IsOrthogonalSignedWith α C`, substituting
`(C, C, C - 1, C + 1)` into `williamsonMatrix` yields `IsOrthogonalSignedWith (4 * α + 2)`. -/
theorem IsOrthogonalSignedWith.williamsonMatrix_sub_one_add_one {n : Type*} [Fintype n]
    [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (4 * α + 2) (williamsonMatrix C C (C - 1) (C + 1)) := by
  let A : Fin 4 → Matrix n n ℝ := fun r ↦ match r.val with
    | 0 => C | 1 => C | 2 => C - 1 | _ => C + 1
  have hAsymm : ∀ r : Fin 4, (A r).IsSymm := fun r ↦ by
    fin_cases r <;> simp only [A] <;>
      (first | exact hSymm | exact hSymm.sub Matrix.isSymm_one | exact hSymm.add Matrix.isSymm_one)
  have hAentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1 := fun r i j ↦ by
    fin_cases r <;> simp only [A] <;>
      (first | exact hC.entry_dichotomy i j |
        exact entry_dichotomy_sub_one hdiag hC.entry_dichotomy i j |
        exact entry_dichotomy_add_one hdiag hC.entry_dichotomy i j)
  have hc := commute_matrix_pm_one C
  have hAcomm : ∀ r s : Fin 4, Commute (A r) (A s) := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> simp only [A] <;>
      (first | exact Commute.refl _ | exact hc.1 | exact hc.2.1 | exact hc.2.2.1 |
        exact hc.2.2.2.1 | exact hc.2.2.2.2.1 | exact hc.2.2.2.2.2)
  have hCsq : C ^ 2 = (α : ℝ) • (1 : Matrix n n ℝ) := by
    rw [sq]; nth_rw 2 [← hSymm.eq]; exact hC.mul_transpose
  have hsum_sq : ∑ r : Fin 4, (A r) ^ 2 = ((4 * α + 2 : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
    rw [Fin.sum_univ_four]
    change C ^ 2 + C ^ 2 + (C - 1) ^ 2 + (C + 1) ^ 2 = _
    rw [add_assoc (C ^ 2 + C ^ 2), sq_sub_one_add_sq_add_one, hCsq]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, two_smul,
        smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, add_zero]
  have hmul := (williamsonMatrix_mul_transpose_eq_smul_one_iff A hAsymm hAcomm
    ((4 * α + 2 : ℕ) : ℝ)).mpr hsum_sq
  exact isOrthogonalSignedWith_of_mul_transpose (by omega)
    (williamsonMatrix_entry_dichotomy hAentry) hmul

/-- Existential orthogonal signed closure of `williamsonMatrix C C (C - 1) (C + 1)`. -/
theorem IsOrthogonalSigned.williamsonMatrix_sub_one_add_one {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (williamsonMatrix C C (C - 1) (C + 1)) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  exact (hα.williamsonMatrix_sub_one_add_one hSymm hdiag).isOrthogonalSigned

/-- For a symmetric zero-diagonal matrix `C` satisfying `IsOrthogonalSignedWith α C`, substituting
`(C + 1, C + 1, C - 1, C - 1)` into `williamsonMatrix` yields `IsOrthogonalSignedWith (4 * α + 4)`.
-/
theorem IsOrthogonalSignedWith.williamsonMatrix_add_one_sub_one {n : Type*} [Fintype n]
    [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (4 * α + 4) (williamsonMatrix (C + 1) (C + 1) (C - 1) (C - 1)) := by
  let A : Fin 4 → Matrix n n ℝ := fun r ↦ match r.val with
    | 0 => C + 1 | 1 => C + 1 | _ => C - 1
  have hAsymm : ∀ r : Fin 4, (A r).IsSymm := fun r ↦ by
    fin_cases r <;> simp only [A] <;>
      (first | exact hSymm.add Matrix.isSymm_one | exact hSymm.sub Matrix.isSymm_one)
  have hAentry : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1 := fun r i j ↦ by
    fin_cases r <;> simp only [A] <;>
      (first | exact entry_dichotomy_add_one hdiag hC.entry_dichotomy i j |
        exact entry_dichotomy_sub_one hdiag hC.entry_dichotomy i j)
  have hc := commute_matrix_pm_one C
  have hAcomm : ∀ r s : Fin 4, Commute (A r) (A s) := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> simp only [A] <;>
      (first | exact Commute.refl _ | exact hc.2.2.2.2.1 | exact hc.2.2.2.2.2)
  have hCsq : C ^ 2 = (α : ℝ) • (1 : Matrix n n ℝ) := by
    rw [sq]; nth_rw 2 [← hSymm.eq]; exact hC.mul_transpose
  have hsum_sq : ∑ r : Fin 4, (A r) ^ 2 = ((4 * α + 4 : ℕ) : ℝ) • (1 : Matrix n n ℝ) := by
    rw [Fin.sum_univ_four]
    change (C + 1) ^ 2 + (C + 1) ^ 2 + (C - 1) ^ 2 + (C - 1) ^ 2 = _
    have h4 : (C + 1) ^ 2 + (C + 1) ^ 2 + (C - 1) ^ 2 + (C - 1) ^ 2 =
        ((C - 1) ^ 2 + (C + 1) ^ 2) + ((C - 1) ^ 2 + (C + 1) ^ 2) := by abel
    rw [h4, sq_sub_one_add_sq_add_one, hCsq]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, two_smul,
        smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, add_zero]
  have hmul := (williamsonMatrix_mul_transpose_eq_smul_one_iff A hAsymm hAcomm
    ((4 * α + 4 : ℕ) : ℝ)).mpr hsum_sq
  exact isOrthogonalSignedWith_of_mul_transpose (by omega)
    (williamsonMatrix_entry_dichotomy hAentry) hmul

/-- Existential orthogonal signed closure of `williamsonMatrix (C + 1) (C + 1) (C - 1) (C - 1)`. -/
theorem IsOrthogonalSigned.williamsonMatrix_add_one_sub_one {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hdiag : ∀ i, C i i = 0)
    (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (williamsonMatrix (C + 1) (C + 1) (C - 1) (C - 1)) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  exact (hα.williamsonMatrix_add_one_sub_one hSymm hdiag).isOrthogonalSigned

/-- Combined three-case Williamson specialization for a symmetric orthogonal signed matrix `C` with
parameter `α`, producing parameters `4 * α`, `4 * α + 2`, and `4 * α + 4` (under zero diagonal in
the second and third cases). -/
theorem IsOrthogonalSignedWith.williamsonMatrix_cases_of_isSymm {n : Type*} [Fintype n]
    [DecidableEq n] {α : ℕ} {C : Matrix n n ℝ} (hSymm : C.IsSymm)
    (hC : IsOrthogonalSignedWith α C) :
    IsOrthogonalSignedWith (4 * α) (williamsonMatrix C C C C) ∧
      ((∀ i, C i i = 0) →
        IsOrthogonalSignedWith (4 * α + 2) (williamsonMatrix C C (C - 1) (C + 1)) ∧
          IsOrthogonalSignedWith (4 * α + 4)
            (williamsonMatrix (C + 1) (C + 1) (C - 1) (C - 1))) :=
  ⟨hC.williamsonMatrix_const,
    fun hdiag ↦ ⟨hC.williamsonMatrix_sub_one_add_one hSymm hdiag,
      hC.williamsonMatrix_add_one_sub_one hSymm hdiag⟩⟩

/-- Existential three-case Williamson specialization for a symmetric orthogonal signed matrix `C`.
-/
theorem IsOrthogonalSigned.williamsonMatrix_cases_of_isSymm {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℝ} (hSymm : C.IsSymm) (hC : IsOrthogonalSigned C) :
    IsOrthogonalSigned (williamsonMatrix C C C C) ∧
      ((∀ i, C i i = 0) →
        IsOrthogonalSigned (williamsonMatrix C C (C - 1) (C + 1)) ∧
          IsOrthogonalSigned (williamsonMatrix (C + 1) (C + 1) (C - 1) (C - 1))) := by
  obtain ⟨α, hα⟩ := isOrthogonalSigned_iff.mp hC
  obtain ⟨h1, h23⟩ := hα.williamsonMatrix_cases_of_isSymm hSymm
  exact ⟨h1.isOrthogonalSigned,
    fun hdiag ↦ ⟨(h23 hdiag).1.isOrthogonalSigned, (h23 hdiag).2.isOrthogonalSigned⟩⟩

end WilliamsonMethod

/-! ### Paley Symmetric Conference Matrices -/

section PaleyConferenceMatrices

/-- Reindexing both rows and columns of a conference matrix along `e : m ≃ n` preserves
`IsConferenceMatrix`. -/
theorem IsConferenceMatrix.reindex_self {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Ring R] {C : Matrix m m R} (e : m ≃ n)
    (hC : IsConferenceMatrix C) : IsConferenceMatrix (C.reindex e e) := by
  refine isConferenceMatrix_iff.mpr ⟨fun i ↦ hC.diag_eq_zero (e.symm i),
    fun i j hij ↦ hC.ne_diag_dichotomy (e.symm.injective.ne hij), ?_⟩
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, hC.transpose_mul, Fintype.card_congr e]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- The Paley conference matrix on `Option F` over a finite field `F`, with `0` at `(none, none)`,
`1` along the border `(none, some _)` and `(some _, none)`, and `(quadraticChar F (x - y) : ℝ)` on
the `F × F` core `(some x, some y)`. -/
def paleyConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => (quadraticChar F (x - y) : ℝ)

/-- Definitional expansion of `paleyConferenceMatrix`. -/
theorem paleyConferenceMatrix_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyConferenceMatrix F =
      Matrix.of fun u v ↦ match u, v with
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some x, some y => (quadraticChar F (x - y) : ℝ) := by rfl

/-- Top-left `(none, none)` entry of `paleyConferenceMatrix` is `0`. -/
@[grind =]
theorem paleyConferenceMatrix_none_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyConferenceMatrix F none none = 0 := by rfl

@[simp, grind =]
theorem paleyConferenceMatrix_none_some (F : Type*) [Field F] [Fintype F] [DecidableEq F] (y : F) :
    paleyConferenceMatrix F none (some y) = 1 := by rfl

@[simp, grind =]
theorem paleyConferenceMatrix_some_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    paleyConferenceMatrix F (some x) none = 1 := by rfl

@[simp, grind =]
theorem paleyConferenceMatrix_some_some (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x y : F) :
    paleyConferenceMatrix F (some x) (some y) = (quadraticChar F (x - y) : ℝ) := by rfl

@[simp, grind =]
theorem paleyConferenceMatrix_diag (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u : Option F) : paleyConferenceMatrix F u u = 0 := by
  cases u with
  | none => rfl
  | some x => simp

private lemma ringChar_ne_two_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h2; have := FiniteField.even_card_of_char_two h2; omega

private lemma quadraticChar_neg_eq_self_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 1) (a : F) :
    quadraticChar F (-a) = quadraticChar F a := by
  have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hneg1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  rw [show -a = (-1 : F) * a by ring, map_mul, hneg1, one_mul]

private def paleyMoebiusEquiv {F : Type*} [Field F] {d : F} (hd : d ≠ 0) : F ≃ F where
  toFun t := 1 - d * t⁻¹
  invFun u := d * (1 - u)⁻¹
  left_inv t := by
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hd, ht]; ring
  right_inv u := by
    by_cases hu : u = 1
    · simp [hu]
    · have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
      field_simp [hd, h1u]; ring

private lemma jacobsthal_sum_eq_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ t : F, quadraticChar F (t - d) * quadraticChar F t = -1 := by
  let φ : F ≃ F := paleyMoebiusEquiv hd
  have hterm : ∀ t : F,
      (if t = 0 then (1 : ℤ) else 0) + quadraticChar F (t - d) * quadraticChar F t =
        quadraticChar F (φ t) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [φ, paleyMoebiusEquiv]
    · simp only [ht, ↓reduceIte, zero_add]
      have hfac : t - d = t * (φ t) := by
        change t - d = t * (1 - d * t⁻¹)
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm t d, mul_assoc, mul_inv_cancel₀ ht, mul_one]
      rw [hfac, map_mul]
      have hsq : quadraticChar F t ^ 2 = 1 := quadraticChar_sq_one ht
      calc
        quadraticChar F t * quadraticChar F (φ t) * quadraticChar F t =
            (quadraticChar F t ^ 2) * quadraticChar F (φ t) := by ring
        _ = quadraticChar F (φ t) := by rw [hsq, one_mul]
  have hsum : ∑ t : F, ((if t = 0 then (1 : ℤ) else 0) +
      quadraticChar F (t - d) * quadraticChar F t) = ∑ t : F, quadraticChar F (φ t) :=
    Finset.sum_congr rfl fun t _ ↦ hterm t
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ 0,
    Equiv.sum_comp φ, quadraticChar_sum_zero hchar] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  omega

/-- Whenever `Fintype.card F % 4 = 1`, `paleyConferenceMatrix F` is symmetric. -/
theorem isSymm_paleyConferenceMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 1) : (paleyConferenceMatrix F).IsSymm := by
  ext (x | x) (y | y) <;> try rfl
  simp only [Matrix.transpose_apply, paleyConferenceMatrix_some_some]
  rw [show y - x = -(x - y) by ring, quadraticChar_neg_eq_self_of_card_mod_four_eq_one hmod]

/-- Whenever `Fintype.card F % 4 = 1`, `paleyConferenceMatrix F` is a real conference matrix of
order `Fintype.card F + 1`. -/
theorem isConferenceMatrix_paleyConferenceMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 1) : IsConferenceMatrix (paleyConferenceMatrix F) := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hmod
  have hsymm : (paleyConferenceMatrix F).IsSymm := isSymm_paleyConferenceMatrix hmod
  refine isConferenceMatrix_iff.mpr ⟨paleyConferenceMatrix_diag F, ?_, ?_⟩
  · rintro (x | x) (y | y) hne
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr fun h ↦ hne (congrArg some h)) with h1 | hm1
      · exact Or.inl (by simp [h1])
      · exact Or.inr (by simp [hm1])
  · rw [hsymm.eq]
    ext u v
    simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_option, Nat.add_sub_cancel, smul_eq_mul, mul_boole]
    rcases u with (_ | x) <;> rcases v with (_ | y)
    · simp
    · simp only [paleyConferenceMatrix_none_none, paleyConferenceMatrix_none_some,
        paleyConferenceMatrix_some_some, zero_mul, one_mul, zero_add, reduceCtorEq, ↓reduceIte]
      have htr : ∑ z : F, quadraticChar F (z - y) = 0 := by
        rw [← Equiv.sum_comp (Equiv.addRight y)]
        change ∑ t : F, quadraticChar F (t + y - y) = 0
        simp_rw [add_sub_cancel_right]
        exact quadraticChar_sum_zero hchar
      exact_mod_cast htr
    · simp only [paleyConferenceMatrix_some_none, paleyConferenceMatrix_none_none,
        paleyConferenceMatrix_some_some, mul_zero, mul_one, zero_add, reduceCtorEq, ↓reduceIte]
      have htr : ∑ z : F, quadraticChar F (x - z) = 0 := by
        rw [← Equiv.sum_comp (Equiv.subLeft x)]
        change ∑ t : F, quadraticChar F (x - (x - t)) = 0
        simp_rw [sub_sub_cancel]
        exact quadraticChar_sum_zero hchar
      exact_mod_cast htr
    · by_cases hxy : x = y
      · subst hxy
        simp only [paleyConferenceMatrix_some_none, paleyConferenceMatrix_none_some,
          paleyConferenceMatrix_some_some, mul_one, ↓reduceIte]
        have hsq_term : ∀ z : F, (quadraticChar F (x - z) : ℝ) * (quadraticChar F (z - x) : ℝ) =
            1 - if z = x then 1 else 0 := fun z ↦ by
          rw [show x - z = -(z - x) by ring,
            quadraticChar_neg_eq_self_of_card_mod_four_eq_one hmod]
          by_cases hzx : z = x
          · subst hzx; simp
          · have hsq := quadraticChar_sq_one (sub_ne_zero.mpr hzx)
            have hsqR : ((quadraticChar F (z - x) : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq
            simpa [hzx, sq] using hsqR
        simp_rw [hsq_term]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Finset.sum_ite_eq' Finset.univ x]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      · have hne : (some x : Option F) ≠ some y := (Option.some_injective F).ne hxy
        simp only [paleyConferenceMatrix_some_none, paleyConferenceMatrix_none_some,
          paleyConferenceMatrix_some_some, mul_one, hne, ↓reduceIte]
        have hflip : ∀ z : F, quadraticChar F (x - z) = quadraticChar F (z - x) := fun z ↦ by
          rw [show x - z = -(z - x) by ring,
            quadraticChar_neg_eq_self_of_card_mod_four_eq_one hmod]
        have hjac : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (z - y) = -1 := by
          simp_rw [hflip]
          rw [← Equiv.sum_comp (Equiv.addRight y)]
          change ∑ t : F, quadraticChar F (t + y - x) * quadraticChar F (t + y - y) = -1
          have hsub : ∀ t : F, t + y - x = t - (x - y) := fun t ↦ by ring
          simp_rw [hsub, add_sub_cancel_right]
          exact jacobsthal_sum_eq_neg_one hchar (sub_ne_zero.mpr hxy)
        have hjacR : ∑ z : F, (quadraticChar F (x - z) : ℝ) * (quadraticChar F (z - y) : ℝ) =
            -1 := by exact_mod_cast hjac
        linarith

/-- Whenever `Fintype.card F % 4 = 1`, `paleyConferenceMatrix F` satisfies
`IsOrthogonalSignedWith (Fintype.card F)`. -/
theorem isOrthogonalSignedWith_paleyConferenceMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 1) :
    IsOrthogonalSignedWith (Fintype.card F) (paleyConferenceMatrix F) := by
  have hcard : 2 ≤ Fintype.card (Option F) := by
    rw [Fintype.card_option]; have := Fintype.one_lt_card (α := F); omega
  have h := (isConferenceMatrix_paleyConferenceMatrix hmod).isOrthogonalSignedWith hcard
  rwa [Fintype.card_option, Nat.add_sub_cancel] at h

/-- For every prime `p` and `1 ≤ k` with `(p ^ k) % 4 = 1`, there exists a symmetric real conference
matrix `C : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℝ` satisfying
`IsOrthogonalSignedWith (p ^ k) C`. -/
theorem exists_symm_isConferenceMatrix_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hmod : (p ^ k) % 4 = 1) :
    ∃ C : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℝ,
      C.IsSymm ∧ IsConferenceMatrix C ∧ IsOrthogonalSignedWith (p ^ k) C := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k (by omega)
  have hmodF : Fintype.card F % 4 = 1 := by rwa [hcardF]
  have hcardOpt : Fintype.card (Option F) = Fintype.card (Fin (p ^ k + 1)) := by
    rw [Fintype.card_option, hcardF, Fintype.card_fin]
  let e : Option F ≃ Fin (p ^ k + 1) := Fintype.equivOfCardEq hcardOpt
  have hOrthF : IsOrthogonalSignedWith (p ^ k) (paleyConferenceMatrix F) :=
    hcardF ▸ isOrthogonalSignedWith_paleyConferenceMatrix hmodF
  exact ⟨(paleyConferenceMatrix F).reindex e e,
    (isSymm_paleyConferenceMatrix hmodF).reindex e,
    (isConferenceMatrix_paleyConferenceMatrix hmodF).reindex_self e,
    hOrthF.reindex e e⟩

/-- Concrete order-`6` symmetric real conference matrix obtained by reindexing
`paleyConferenceMatrix (ZMod 5)` along `(finSuccEquiv 5).symm : Option (ZMod 5) ≃ Fin 6`. -/
noncomputable def paleyConferenceSix : Matrix (Fin 6) (Fin 6) ℝ :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩;
  (paleyConferenceMatrix (ZMod 5)).reindex (finSuccEquiv 5).symm (finSuccEquiv 5).symm

/-- Definitional expansion of `paleyConferenceSix`. -/
theorem paleyConferenceSix_def :
    paleyConferenceSix =
      (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩;
      (paleyConferenceMatrix (ZMod 5)).reindex (finSuccEquiv 5).symm (finSuccEquiv 5).symm) := by
  rfl

/-- Top-left `(0, 0)` entry of `paleyConferenceSix` is `0`. -/
@[grind =]
theorem paleyConferenceSix_zero_zero : paleyConferenceSix 0 0 = 0 := by rfl

@[simp, grind =]
theorem paleyConferenceSix_zero_succ (i : Fin 5) : paleyConferenceSix 0 i.succ = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  change paleyConferenceMatrix (ZMod 5) (finSuccEquiv 5 0) (finSuccEquiv 5 i.succ) = 1
  rw [finSuccEquiv_zero, finSuccEquiv_succ]
  rfl

@[simp, grind =]
theorem paleyConferenceSix_succ_zero (i : Fin 5) : paleyConferenceSix i.succ 0 = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  change paleyConferenceMatrix (ZMod 5) (finSuccEquiv 5 i.succ) (finSuccEquiv 5 0) = 1
  rw [finSuccEquiv_succ, finSuccEquiv_zero]
  rfl

/-- `paleyConferenceSix` is symmetric. -/
theorem isSymm_paleyConferenceSix : paleyConferenceSix.IsSymm := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card 5]
  exact (isSymm_paleyConferenceMatrix hmod).reindex (finSuccEquiv 5).symm

/-- `paleyConferenceSix` is a real conference matrix of order `6`. -/
theorem isConferenceMatrix_paleyConferenceSix : IsConferenceMatrix paleyConferenceSix := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card 5]
  exact (isConferenceMatrix_paleyConferenceMatrix hmod).reindex_self (finSuccEquiv 5).symm

/-- `paleyConferenceSix` satisfies `IsOrthogonalSignedWith 5`. -/
theorem isOrthogonalSignedWith_paleyConferenceSix :
    IsOrthogonalSignedWith 5 paleyConferenceSix := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card 5]
  have h := (isOrthogonalSignedWith_paleyConferenceMatrix hmod).reindex
    (finSuccEquiv 5).symm (finSuccEquiv 5).symm
  rwa [ZMod.card 5] at h

/-- `paleyConferenceSix` has zero diagonal. -/
@[simp, grind =]
theorem diag_paleyConferenceSix (i : Fin 6) : paleyConferenceSix i i = 0 :=
  isConferenceMatrix_paleyConferenceSix.diag_eq_zero i

/-- Non-degenerate benchmark combining Paley conference matrices with symmetric block doubling and
all three Williamson substitutions: `paleyConferenceSix` yields a `12 × 12` symmetric orthogonal
signed matrix of parameter `12` and `24 × 24` Williamson orthogonal signed matrices of parameters
`20`, `22`, and `24`. -/
theorem paleyConferenceSix_orthogonal_constructions :
    IsOrthogonalSignedWith 12 (doubledSymmOrthogonal paleyConferenceSix) ∧
      IsOrthogonalSignedWith 20
        (williamsonMatrix paleyConferenceSix paleyConferenceSix
          paleyConferenceSix paleyConferenceSix) ∧
      IsOrthogonalSignedWith 22
        (williamsonMatrix paleyConferenceSix paleyConferenceSix
          (paleyConferenceSix - 1) (paleyConferenceSix + 1)) ∧
      IsOrthogonalSignedWith 24
        (williamsonMatrix (paleyConferenceSix + 1) (paleyConferenceSix + 1)
          (paleyConferenceSix - 1) (paleyConferenceSix - 1)) := by
  have hSymm := isSymm_paleyConferenceSix
  have hOrth := isOrthogonalSignedWith_paleyConferenceSix
  have hdiag := diag_paleyConferenceSix
  exact ⟨hOrth.doubledSymmOrthogonal hSymm hdiag,
    hOrth.williamsonMatrix_const,
    hOrth.williamsonMatrix_sub_one_add_one hSymm hdiag,
    hOrth.williamsonMatrix_add_one_sub_one hSymm hdiag⟩

end PaleyConferenceMatrices

end Papers.arxiv_1511_03511
