module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511, https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bordered Jacobian Matrices and Scaled Taylor Remainder Identities

This module provides the matrix-algebraic and multivariate-polynomial Taylor machinery used in
Sections 3 and 4 of `arXiv:1508.05511` (`v1`):

* For an arbitrary injective minor column selection `σ : Fin r ↪ Fin n`, `borderedJacobianMatrix`
  borders the `r × n` Jacobian matrix `(∂f_i/∂Y_j)` by an `(n - r) × (n - r)` identity block in the
  complement coordinates, yielding `det H = M` and `borderedJacobianAdj` `G = N • adj(H)`
  satisfying `G * H = (M * N) • 1`, `H * G = (M * N) • 1`, and `(∂f_i/∂Y) G_j = (M * N) δ_{σ i, j}`.
* The scaled multivariate Taylor expansion modulo `h_k = s (Y_k - y'_k) - d (G(y') T)_k` produces
  the quadratic remainder `taylorScaledQuadRemainder ∈ (T)² ⊆ D[T]` and the linear identity
  `s^p F(Y) - s^p F(y') ≡ s^(p-1) d ∑_k (∂F/∂Y_k)(y') (G(y') T)_k + d² Q` modulo `(h)`.

## Main declarations

* `Papers.arxiv_1508_05511.borderedJacobianMatrix`
* `Papers.arxiv_1508_05511.borderedJacobianAdj`
* `Papers.arxiv_1508_05511.det_borderedJacobianMatrix`
* `Papers.arxiv_1508_05511.borderedJacobianAdj_mul`
* `Papers.arxiv_1508_05511.mul_borderedJacobianAdj`
* `Papers.arxiv_1508_05511.sum_pderiv_mul_borderedJacobianAdj`
* `Papers.arxiv_1508_05511.taylorScaledQuadRemainder`
* `Papers.arxiv_1508_05511.taylorScaledQuadRemainder_mem_sq`
* `Papers.arxiv_1508_05511.scaled_taylor_congruence`

## Source correspondence

* Section 3 (`main.tex:530-550`), Section 4 (`main.tex:570-576`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section BorderedJacobian

/-- Bordered `n × n` Jacobian matrix `H` for `f : Fin r → R[Y₁, ..., Yₙ]` and injective column
selection `σ : Fin r ↪ Fin n`: row `σ i` is `(∂f_i/∂Y_j)_j`, and complement rows `k ∉ range σ`
are standard basis vectors `if k = j then 1 else 0`. -/
noncomputable def borderedJacobianMatrix {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (f : Fin r → MvPolynomial (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  let _ := Classical.decPred (· ∈ Set.range σ)
  Matrix.of fun k j ↦
    if hk : k ∈ Set.range σ then pderiv j (f hk.choose)
    else if k = j then 1 else 0

/-- Definitional equality for `borderedJacobianMatrix`. -/
theorem borderedJacobianMatrix_def {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (f : Fin r → MvPolynomial (Fin n) R) :
    borderedJacobianMatrix σ f =
      let _ := Classical.decPred (· ∈ Set.range σ)
      Matrix.of fun k j ↦
        if hk : k ∈ Set.range σ then pderiv j (f hk.choose)
        else if k = j then 1 else 0 := by
  unfold borderedJacobianMatrix
  rfl

/-- Row `σ i` of `borderedJacobianMatrix σ f` equals `(∂f_i / ∂Y_j)_j`. -/
@[simp]
theorem borderedJacobianMatrix_apply_coe {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (f : Fin r → MvPolynomial (Fin n) R) (i : Fin r) (j : Fin n) :
    borderedJacobianMatrix σ f (σ i) j = pderiv j (f i) := by
  have hk : σ i ∈ Set.range σ := ⟨i, rfl⟩
  dsimp only [borderedJacobianMatrix, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  exact congrArg (fun a ↦ pderiv j (f a)) (σ.injective (of_eq_true (eq_true hk)).choose_spec)

/-- Complement rows `k ∉ range σ` of `borderedJacobianMatrix σ f` are standard basis rows. -/
theorem borderedJacobianMatrix_apply_notMem {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (f : Fin r → MvPolynomial (Fin n) R) {k : Fin n}
    (hk : k ∉ Set.range σ) (j : Fin n) :
    borderedJacobianMatrix σ f k j = if k = j then 1 else 0 := by
  dsimp only [borderedJacobianMatrix, Matrix.of_apply]
  rw [dite_eq_right_of_eq_false (eq_false hk)]

/-- Equivalence splitting `Fin n` into `Fin r ⊕ {k // k ∉ range σ}` via `σ`. -/
private noncomputable def splitSumOfEmbedding {n r : ℕ} (σ : Fin r ↪ Fin n) :
    Fin r ⊕ {k : Fin n // k ∉ Set.range σ} ≃ Fin n :=
  let _ := Classical.decPred (· ∈ Set.range σ)
  { toFun := Sum.elim σ Subtype.val
    invFun := fun k ↦ if hk : k ∈ Set.range σ then Sum.inl hk.choose else Sum.inr ⟨k, hk⟩
    left_inv := by
      rintro (i | ⟨k, hk⟩)
      · have h : σ i ∈ Set.range σ := ⟨i, rfl⟩
        dsimp only [Sum.elim_inl]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact congrArg Sum.inl (σ.injective (of_eq_true (eq_true h)).choose_spec)
      · dsimp only [Sum.elim_inr]
        rw [dite_eq_right_of_eq_false (eq_false hk)]
    right_inv := by
      intro k
      by_cases hk : k ∈ Set.range σ
      · simp [hk, hk.choose_spec]
      · simp [hk] }

/-- Determinant of `borderedJacobianMatrix σ f` equals the chosen `r × r` Jacobian minor
`det (∂f_i/∂Y_{σ j})`. -/
theorem det_borderedJacobianMatrix {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (f : Fin r → MvPolynomial (Fin n) R) :
    (borderedJacobianMatrix σ f).det =
      Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i)) := by
  classical
  let e := splitSumOfEmbedding σ
  let B : Matrix (Fin r ⊕ {k : Fin n // k ∉ Set.range σ})
      (Fin r ⊕ {k : Fin n // k ∉ Set.range σ}) (MvPolynomial (Fin n) R) :=
    (borderedJacobianMatrix σ f).reindex e.symm e.symm
  have hre : (borderedJacobianMatrix σ f).det = B.det := by
    rw [Matrix.det_reindex_self e.symm]
  have h21 : B.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun ⟨k, hk⟩ j ↦ ?_
    change (borderedJacobianMatrix σ f) k (σ j) = 0
    rw [borderedJacobianMatrix_apply_notMem σ f hk]
    have hne : k ≠ σ j := fun h ↦ hk ⟨j, h.symm⟩
    simp [hne]
  have h22 : B.toBlocks₂₂ = 1 := by
    refine Matrix.ext fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ?_
    change (borderedJacobianMatrix σ f) k₁ k₂ =
      (1 : Matrix {k : Fin n // k ∉ Set.range σ} {k : Fin n // k ∉ Set.range σ} _)
        ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    rw [borderedJacobianMatrix_apply_notMem σ f hk₁, Matrix.one_apply]
    simp [Subtype.ext_iff]
  have h11 : B.toBlocks₁₁ = Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i) := by
    refine Matrix.ext fun i j ↦ ?_
    change (borderedJacobianMatrix σ f) (σ i) (σ j) = pderiv (σ j) (f i)
    exact borderedJacobianMatrix_apply_coe σ f i (σ j)
  rw [hre, ← Matrix.fromBlocks_toBlocks B, h21, Matrix.det_fromBlocks_zero₂₁, h11, h22,
    Matrix.det_one, mul_one]

/-- Scaled adjugate `G = N • adj(H)` (`main.tex:530`). -/
noncomputable def borderedJacobianAdj {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  N • (borderedJacobianMatrix σ f).adjugate

/-- Definitional equality for `borderedJacobianAdj`. -/
theorem borderedJacobianAdj_def {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) :
    borderedJacobianAdj σ N f = N • (borderedJacobianMatrix σ f).adjugate := by
  unfold borderedJacobianAdj
  rfl

/-- Entrywise evaluation of `borderedJacobianAdj`. -/
@[simp]
theorem borderedJacobianAdj_apply {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) (i j : Fin n) :
    borderedJacobianAdj σ N f i j = N * (borderedJacobianMatrix σ f).adjugate i j := by
  unfold borderedJacobianAdj
  rfl

/-- `G * H = (M * N) • 1` (`main.tex:531`). -/
theorem borderedJacobianAdj_mul {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) :
    borderedJacobianAdj σ N f * borderedJacobianMatrix σ f =
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i)) * N) • 1 := by
  rw [borderedJacobianAdj, Matrix.smul_mul, Matrix.adjugate_mul, det_borderedJacobianMatrix,
    smul_smul, mul_comm N]

/-- `H * G = (M * N) • 1` (`main.tex:531`). -/
theorem mul_borderedJacobianAdj {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) :
    borderedJacobianMatrix σ f * borderedJacobianAdj σ N f =
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i)) * N) • 1 := by
  rw [borderedJacobianAdj, Matrix.mul_smul, Matrix.mul_adjugate, det_borderedJacobianMatrix,
    smul_smul, mul_comm N]

/-- `(∂f_i/∂Y) * G = (M * N) δ_{σ i, j}` (`main.tex:549`). -/
theorem sum_pderiv_mul_borderedJacobianAdj {R : Type*} [CommRing R] {n r : ℕ}
    (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) R)
    (f : Fin r → MvPolynomial (Fin n) R) (i : Fin r) (j : Fin n) :
    ∑ k : Fin n, pderiv k (f i) * borderedJacobianAdj σ N f k j =
      if σ i = j then
        Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (σ b) (f a)) * N
      else 0 := by
  have hrow := congrFun (congrFun (mul_borderedJacobianAdj σ N f) (σ i)) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hrow
  simpa only [borderedJacobianMatrix_apply_coe] using hrow

end BorderedJacobian

section ScaledTaylor

/-- Quadratic-and-higher scaled Taylor remainder `Q ∈ D[T]` (`main.tex:548-549`):
`Q(T) = ∑_{|α| ≥ 2} coeff_α(taylor y' F) * s^(p - |α|) * d^(|α| - 2) * ∏_k (∑_j G_{kj} T_j)^{α_k}`.
-/
noncomputable def taylorScaledQuadRemainder {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (F : MvPolynomial (Fin n) D) : MvPolynomial (Fin n) D :=
  ∑ α ∈ (taylor y' F).support with 2 ≤ α.sum (fun _ m ↦ m),
    C ((taylor y' F).coeff α * s ^ (p - α.sum (fun _ m ↦ m)) *
      d ^ (α.sum (fun _ m ↦ m) - 2)) *
        ∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k

/-- Definitional equality for `taylorScaledQuadRemainder`. -/
theorem taylorScaledQuadRemainder_def {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (F : MvPolynomial (Fin n) D) :
    taylorScaledQuadRemainder s d y' G p F =
      ∑ α ∈ (taylor y' F).support with 2 ≤ α.sum (fun _ m ↦ m),
        C ((taylor y' F).coeff α * s ^ (p - α.sum (fun _ m ↦ m)) *
          d ^ (α.sum (fun _ m ↦ m) - 2)) *
            ∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k := by
  unfold taylorScaledQuadRemainder
  rfl

private lemma prod_pow_mem_ideal_pow {R ι : Type*} [CommRing R] (J : Ideal R)
    (s : Finset ι) (g : ι → R) (hg : ∀ k ∈ s, g k ∈ J) (e : ι → ℕ) :
    (∏ k ∈ s, g k ^ e k) ∈ J ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks, pow_add]
    exact Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (hg k (Finset.mem_insert_self k s)) _)
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

/-- `taylorScaledQuadRemainder` lies in `(T)² = (Ideal.span (Set.range X)) ^ 2`. -/
theorem taylorScaledQuadRemainder_mem_sq {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (F : MvPolynomial (Fin n) D) :
    taylorScaledQuadRemainder s d y' G p F ∈
      (Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) D))) ^ 2 := by
  classical
  let J : Ideal (MvPolynomial (Fin n) D) := Ideal.span (Set.range X)
  refine Ideal.sum_mem _ fun α hα ↦ ?_
  have hdeg : 2 ≤ α.sum (fun _ m ↦ m) := (Finset.mem_filter.mp hα).2
  refine Ideal.mul_mem_left _ _ ?_
  have hlin : ∀ k ∈ (Finset.univ : Finset (Fin n)), (∑ j : Fin n, C (G k j) * X j) ∈ J :=
    fun k _ ↦ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hmem_pow := prod_pow_mem_ideal_pow J Finset.univ
    (fun k ↦ ∑ j : Fin n, C (G k j) * X j) hlin α
  have hsum_eq : ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) := by simp [Finsupp.sum_fintype]
  rw [hsum_eq] at hmem_pow
  exact Ideal.pow_le_pow_right hdeg hmem_pow

private lemma prod_sub_prod_mem_ideal {R ι : Type*} [CommRing R] (I : Ideal R)
    (s : Finset ι) (f g : ι → R) (h : ∀ x ∈ s, f x - g x ∈ I) :
    (∏ x ∈ s, f x) - ∏ x ∈ s, g x ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    have hx := h x (Finset.mem_insert_self x s)
    have hs := ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
    have hid : f x * (∏ y ∈ s, f y) - g x * (∏ y ∈ s, g y) =
        (f x - g x) * (∏ y ∈ s, f y) + g x * ((∏ y ∈ s, f y) - ∏ y ∈ s, g y) := by ring
    rw [hid]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hs)

private lemma rename_inl_eq_aeval_taylor {D : Type*} [CommRing D] {n : ℕ}
    (y' : Fin n → D) (F : MvPolynomial (Fin n) D) :
    rename Sum.inl F =
      aeval (fun k ↦ X (Sum.inl k) - C (y' k) : Fin n → MvPolynomial (Fin n ⊕ Fin n) D)
        (taylor y' F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, taylor_X, map_add, aeval_X, aeval_C, algebraMap_eq]
    rw [hp]
    ring

private lemma finsupp_sum_eq_one_iff {n : ℕ} (α : Fin n →₀ ℕ) :
    α.sum (fun _ m ↦ m) = 1 ↔ ∃ k : Fin n, α = Finsupp.single k 1 := by
  constructor
  · intro h1
    have hsum : ∑ k : Fin n, α k = 1 := by
      simpa [Finsupp.sum_fintype] using h1
    have hne : ∃ k : Fin n, α k ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun k _ ↦ hall k] at hsum
      omega
    obtain ⟨k, hk0⟩ := hne
    have hle : α k ≤ 1 := by
      have hk := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hk1 : α k = 1 := by omega
    refine ⟨k, Finsupp.ext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [hk1]
    · have hpair : α k + α j ≤ ∑ t : Fin n, α t :=
        Finset.add_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k) (Finset.mem_univ j) (Ne.symm hjk)
      have hj0 : α j = 0 := by omega
      simp [Ne.symm hjk, hj0]
  · rintro ⟨k, rfl⟩
    simp

private lemma finsupp_sum_eq_zero_iff {n : ℕ} (α : Fin n →₀ ℕ) :
    α.sum (fun _ m ↦ m) = 0 ↔ α = 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext k
    exact h k (Finset.mem_univ k)
  · rintro rfl k _
    rfl

/-- Scaled Taylor remainder identity in `D[Y, T]` modulo `h_k = s(Y_k - y'_k) - d(G T)_k`:
`s^p F(Y) - s^p F(y') ≡ s^(p-1) d ∑_k (∂F/∂Y_k)(y') (G T)_k + d² Q(T) mod (h)`
for `F.totalDegree ≤ p`. -/
theorem scaled_taylor_congruence {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) {p : ℕ}
    {F : MvPolynomial (Fin n) D} (hpF : F.totalDegree ≤ p) :
    let h : Fin n → MvPolynomial (Fin n ⊕ Fin n) D := fun k ↦
      C s * (X (Sum.inl k) - C (y' k)) - C d * ∑ j : Fin n, C (G k j) * X (Sum.inr j)
    C (s ^ p) * rename Sum.inl F - C (s ^ p * eval y' F) -
        (C (s ^ (p - 1) * d) * ∑ k : Fin n, C (eval y' (pderiv k F)) *
          ∑ j : Fin n, C (G k j) * X (Sum.inr j) +
          C (d ^ 2) * rename Sum.inr (taylorScaledQuadRemainder s d y' G p F)) ∈
      Ideal.span (Set.range h) := by
  classical
  dsimp only
  let h : Fin n → MvPolynomial (Fin n ⊕ Fin n) D := fun k ↦
    C s * (X (Sum.inl k) - C (y' k)) - C d * ∑ j : Fin n, C (G k j) * X (Sum.inr j)
  let I_h := Ideal.span (Set.range h)
  have hcong_k : ∀ k : Fin n,
      C s * (X (Sum.inl k) - C (y' k)) - C d * ∑ j : Fin n, C (G k j) * X (Sum.inr j) ∈ I_h :=
    fun k ↦ Ideal.subset_span ⟨k, rfl⟩
  let L : Fin n → MvPolynomial (Fin n ⊕ Fin n) D := fun k ↦ C s * (X (Sum.inl k) - C (y' k))
  let R : Fin n → MvPolynomial (Fin n ⊕ Fin n) D :=
    fun k ↦ C d * ∑ j : Fin n, C (G k j) * X (Sum.inr j)
  have hprod_cong : ∀ α : Fin n →₀ ℕ,
      (∏ k : Fin n, L k ^ α k) - ∏ k : Fin n, R k ^ α k ∈ I_h := by
    intro α
    refine prod_sub_prod_mem_ideal I_h Finset.univ _ _ fun k _ ↦ ?_
    induction α k with
    | zero => simp
    | succ m ih =>
      have hid : L k ^ (m + 1) - R k ^ (m + 1) =
          (L k - R k) * L k ^ m + R k * (L k ^ m - R k ^ m) := by ring
      rw [hid]
      exact I_h.add_mem (I_h.mul_mem_right _ (hcong_k k)) (I_h.mul_mem_left _ ih)
  have hF_exp : C (s ^ p) * rename Sum.inl F =
      ∑ α ∈ (taylor y' F).support, C ((taylor y' F).coeff α * s ^ (p - α.sum (fun _ m ↦ m))) *
        ∏ k : Fin n, L k ^ α k := by
    rw [rename_inl_eq_aeval_taylor y' F]
    conv_lhs =>
      rhs
      rw [(taylor y' F).as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg_le : α.sum (fun _ m ↦ m) ≤ p :=
      le_trans (Finset.le_sup (f := fun β : Fin n →₀ ℕ ↦ β.sum fun _ m ↦ m) hα)
        ((totalDegree_taylor_le y' F).trans hpF)
    have hprod_aeval : aeval (fun k ↦ X (Sum.inl k) - C (y' k) :
        Fin n → MvPolynomial (Fin n ⊕ Fin n) D) (monomial α ((taylor y' F).coeff α)) =
        C ((taylor y' F).coeff α) * ∏ k : Fin n, (X (Sum.inl k) - C (y' k)) ^ α k := by
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd]
      congr 1
      rw [Finsupp.prod, ← Finset.prod_subset (Finset.subset_univ α.support)]
      · refine Finset.prod_congr rfl fun k _ ↦ by simp
      · intro k _ hk; simp [Finsupp.notMem_support_iff.mp hk]
    rw [hprod_aeval]
    have hsum_k : ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) := by simp [Finsupp.sum_fintype]
    have hpow_prod : (∏ k : Fin n, s ^ α k) = s ^ α.sum (fun _ m ↦ m) := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_k]
    have hsp : s ^ p = s ^ (p - α.sum (fun _ m ↦ m)) * ∏ k : Fin n, s ^ α k := by
      rw [hpow_prod, ← pow_add, Nat.sub_add_cancel hdeg_le]
    rw [hsp]
    simp only [map_mul]
    simp_rw [L, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    ring
  have hRHS_exp : ∑ α ∈ (taylor y' F).support,
      C ((taylor y' F).coeff α * s ^ (p - α.sum (fun _ m ↦ m))) * ∏ k : Fin n, R k ^ α k =
      C (s ^ p * eval y' F) +
        (C (s ^ (p - 1) * d) * ∑ k : Fin n, C (eval y' (pderiv k F)) *
          ∑ j : Fin n, C (G k j) * X (Sum.inr j) +
          C (d ^ 2) * rename Sum.inr (taylorScaledQuadRemainder s d y' G p F)) := by
    let T_term : (Fin n →₀ ℕ) → MvPolynomial (Fin n ⊕ Fin n) D := fun α ↦
      C ((taylor y' F).coeff α * s ^ (p - α.sum (fun _ m ↦ m))) * ∏ k : Fin n, R k ^ α k
    have hsplit : ∑ α ∈ (taylor y' F).support, T_term α =
        (∑ α ∈ (taylor y' F).support with α.sum (fun _ m ↦ m) = 0, T_term α) +
        ((∑ α ∈ (taylor y' F).support with α.sum (fun _ m ↦ m) = 1, T_term α) +
        (∑ α ∈ (taylor y' F).support with 2 ≤ α.sum (fun _ m ↦ m), T_term α)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (taylor y' F).support)
        (p := fun α ↦ α.sum (fun _ m ↦ m) = 0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (s := (taylor y' F).support.filter
        (fun α ↦ ¬ α.sum (fun _ m ↦ m) = 0)) (p := fun α ↦ α.sum (fun _ m ↦ m) = 1)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext α
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨hm, _, h1⟩ ↦ ⟨hm, h1⟩, fun ⟨hm, h1⟩ ↦ ⟨hm, by omega, h1⟩⟩
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext α
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨hm, h0, h1⟩ ↦ ⟨hm, by omega⟩, fun ⟨hm, h2⟩ ↦ ⟨hm, by omega, by omega⟩⟩
    rw [hsplit]
    have h0 : ∑ α ∈ (taylor y' F).support with α.sum (fun _ m ↦ m) = 0, T_term α =
        C (s ^ p * eval y' F) := by
      have heq : (taylor y' F).support.filter (fun α ↦ α.sum (fun _ m ↦ m) = 0) =
          if (0 : Fin n →₀ ℕ) ∈ (taylor y' F).support then {0} else ∅ := by
        ext α
        split_ifs with h0
        · simp only [Finset.mem_filter, finsupp_sum_eq_zero_iff, Finset.mem_singleton]
          exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨ha ▸ h0, ha⟩⟩
        · simp only [Finset.mem_filter, finsupp_sum_eq_zero_iff, Finset.notMem_empty, iff_false]
          rintro ⟨hmem, rfl⟩
          exact h0 hmem
      rw [heq]
      split_ifs with h0
      · simp only [Finset.sum_singleton, T_term, Finsupp.sum_zero_index, tsub_zero,
          Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, map_mul]
        rw [← constantCoeff_eq, constantCoeff_taylor, mul_comm]
      · have hzero : eval y' F = 0 := by
          rw [← constantCoeff_taylor, constantCoeff_eq]
          exact notMem_support_iff.mp h0
        simp [hzero]
    have h1 : ∑ α ∈ (taylor y' F).support with α.sum (fun _ m ↦ m) = 1, T_term α =
        C (s ^ (p - 1) * d) * ∑ k : Fin n, C (eval y' (pderiv k F)) *
          ∑ j : Fin n, C (G k j) * X (Sum.inr j) := by
      rw [Finset.mul_sum]
      trans ∑ k : Fin n,
          if Finsupp.single k (1 : ℕ) ∈ (taylor y' F).support then T_term (Finsupp.single k 1)
          else 0
      · have hfilt : (taylor y' F).support.filter (fun α ↦ α.sum (fun _ m ↦ m) = 1) =
            Finset.image (fun k : Fin n ↦ Finsupp.single k 1)
              (Finset.univ.filter fun k ↦ Finsupp.single k 1 ∈ (taylor y' F).support) := by
          ext α
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            finsupp_sum_eq_one_iff]
          constructor
          · rintro ⟨hmem, k, rfl⟩
            exact ⟨k, hmem, rfl⟩
          · rintro ⟨k, hmem, rfl⟩
            exact ⟨hmem, k, rfl⟩
        rw [hfilt, Finset.sum_image]
        · rw [Finset.sum_filter]
        · intro k₁ _ k₂ _ hk
          exact Finsupp.single_left_injective (by norm_num) hk
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · have hRprod : ∏ j : Fin n, R j ^ (Finsupp.single k 1) j = R k := by
            rw [Finset.prod_eq_single k]
            · simp
            · intro j _ hjk; simp [hjk]
            · intro h; exact absurd (Finset.mem_univ k) h
          have hsum1 : (Finsupp.single k 1).sum (fun _ m ↦ m) = 1 := by simp
          simp only [T_term, hsum1, hRprod, coeff_single_one_taylor, R, map_mul]
          ring
        · have hzero : eval y' (pderiv k F) = 0 := by
            rw [← coeff_single_one_taylor]
            exact notMem_support_iff.mp hk
          simp [hzero]
    have h2 : ∑ α ∈ (taylor y' F).support with 2 ≤ α.sum (fun _ m ↦ m), T_term α =
        C (d ^ 2) * rename Sum.inr (taylorScaledQuadRemainder s d y' G p F) := by
      rw [taylorScaledQuadRemainder, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg2 : 2 ≤ α.sum (fun _ m ↦ m) := (Finset.mem_filter.mp hα).2
      have hsum_k : ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) := by simp [Finsupp.sum_fintype]
      have hd_pow : d ^ α.sum (fun _ m ↦ m) = d ^ 2 * d ^ (α.sum (fun _ m ↦ m) - 2) := by
        rw [← pow_add, Nat.add_sub_of_le hdeg2]
      have hR_split : ∏ k : Fin n, R k ^ α k =
          C (d ^ α.sum (fun _ m ↦ m)) *
            rename Sum.inr (∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k) := by
        simp_rw [R, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        rw [Finset.prod_pow_eq_pow_sum, hsum_k, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp [map_pow, map_sum, map_mul]
      simp only [T_term, hR_split, map_mul, hd_pow, rename_C]
      ring
    rw [h0, h1, h2]
  rw [hF_exp, sub_sub, ← hRHS_exp, ← Finset.sum_sub_distrib]
  refine I_h.sum_mem fun α _ ↦ ?_
  rw [← mul_sub]
  exact I_h.mul_mem_left _ (hprod_cong α)

end ScaledTaylor

end Papers.arxiv_1508_05511
