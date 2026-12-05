module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Papers.arxiv_1502_03500.GraphLaplacian

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Canonical Jordan Decomposition of the Directed Graph Laplacian

This module constructs the canonical Jordan similarity decomposition of the complexified Laplacian
`complexLaplacian G` of a communication digraph `G : Digraph (Fin N)` possessing a directed
spanning tree (`arXiv:1502.03500v1`, Section II.A and Section III, equations (8)–(9)):

1. **Block-diagonal Laplacian Jordan form**: `splitFirstEquiv` and
   `laplacianJordanForm hN J = diag(0, J_{2:N})`, isolating the simple consensus eigenvalue `0` in
   index `0` and the `(N - 1) × (N - 1)` disagreement Jordan matrix `J_{2:N}` in indices
   `1, ..., N - 1`.
2. **Canonical decomposition and simplicity of `0`**: `LaplacianJordanDecomposition G`,
   `exists_laplacianJordanDecomposition`, `laplacianJordan G hG` satisfying
   `S_L⁻¹ * complexLaplacian G * S_L = diag(0, J_{2:N})` with first column `1_N` and positive-size
   Jordan blocks in `J_{2:N}` all satisfying `spectralMargin G ≤ (μ_k).re`, together with
   algebraic multiplicity `rootMultiplicity_zero_charpoly_eq_one`.
3. **Spectral margin positivity and coupling gain bound**: `spectralMargin_pos`
   (`0 < \mathrm{Re}(\lambda_2)` when `2 ≤ N`) and `one_le_mul_re_of_inv_spectralMargin_le`
   (`1 \le c \, \mathrm{Re}(\mu)` whenever `1 / \mathrm{Re}(\lambda_2) \le c`).

## Main declarations

- `Papers.arxiv_1502_03500.splitFirstEquiv`,
  `Papers.arxiv_1502_03500.laplacianJordanForm`,
  `Papers.arxiv_1502_03500.charpoly_laplacianJordanForm`
- `Papers.arxiv_1502_03500.LaplacianJordanDecomposition`,
  `Papers.arxiv_1502_03500.exists_laplacianJordanDecomposition`,
  `Papers.arxiv_1502_03500.laplacianJordan`
- `Papers.arxiv_1502_03500.rootMultiplicity_zero_charpoly_eq_one`,
  `Papers.arxiv_1502_03500.spectralMargin_pos`,
  `Papers.arxiv_1502_03500.pos_of_inv_spectralMargin_le`,
  `Papers.arxiv_1502_03500.one_le_mul_re_of_inv_spectralMargin_le`

## Source correspondence

- Section II.A (`ETCdirGraph_arxiv.tex`, lines 72–74) and Section III (`ETCdirGraph_arxiv.tex`,
  equations (8)–(9), lines 128–149).
-/

@[expose] public section

namespace Papers.arxiv_1502_03500

open scoped Matrix Polynomial

section JordanDecomposition

/-- Canonical equivalence splitting `Fin N` (for `1 ≤ N`) into the consensus index `0` and the
`(N - 1)` disagreement indices `1, ..., N - 1`. -/
def splitFirstEquiv {N : ℕ} (hN : 1 ≤ N) : Fin 1 ⊕ Fin (N - 1) ≃ Fin N where
  toFun
    | Sum.inl _ => ⟨0, hN⟩
    | Sum.inr k => ⟨k.1 + 1, by omega⟩
  invFun i := if hi : i.1 = 0 then Sum.inl 0 else Sum.inr ⟨i.1 - 1, by omega⟩
  left_inv x := by
    rcases x with a | k
    · fin_cases a
      rfl
    · simp
  right_inv i := by
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]
      exact Fin.ext hi.symm
    · simp only [hi, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

/-- Evaluation of `splitFirstEquiv` on `Sum.inl`. -/
@[simp, grind =]
theorem splitFirstEquiv_inl {N : ℕ} (hN : 1 ≤ N) (a : Fin 1) :
    splitFirstEquiv hN (Sum.inl a) = ⟨0, hN⟩ :=
  rfl

/-- Evaluation of `splitFirstEquiv` on `Sum.inr`. -/
@[simp, grind =]
theorem splitFirstEquiv_inr {N : ℕ} (hN : 1 ≤ N) (k : Fin (N - 1)) :
    splitFirstEquiv hN (Sum.inr k) = ⟨k.1 + 1, by omega⟩ :=
  rfl

/-- Evaluation of `(splitFirstEquiv hN).symm` at `⟨0, hN⟩`. -/
@[simp, grind =]
theorem splitFirstEquiv_symm_zero {N : ℕ} (hN : 1 ≤ N) :
    (splitFirstEquiv hN).symm ⟨0, hN⟩ = Sum.inl 0 := by
  simp [splitFirstEquiv]

/-- Evaluation of `(splitFirstEquiv hN).symm` at `⟨k.1 + 1, _⟩`. -/
@[simp, grind =]
theorem splitFirstEquiv_symm_succ {N : ℕ} (hN : 1 ≤ N) (k : Fin (N - 1)) :
    (splitFirstEquiv hN).symm ⟨k.1 + 1, by omega⟩ = Sum.inr k := by
  simp [splitFirstEquiv]

/-- Block-diagonal Laplacian Jordan matrix `\mathcal{L}_J = \mathrm{diag}(0, J_{2:N})` on `Fin N`
for `1 ≤ N`. -/
def laplacianJordanForm {N : ℕ} (hN : 1 ≤ N) (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.reindex (splitFirstEquiv hN) (splitFirstEquiv hN) (Matrix.fromBlocks 0 0 0 J)

/-- Definitional expansion of `laplacianJordanForm`. -/
theorem laplacianJordanForm_def {N : ℕ} (hN : 1 ≤ N)
    (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) :
    laplacianJordanForm hN J =
      Matrix.reindex (splitFirstEquiv hN) (splitFirstEquiv hN) (Matrix.fromBlocks 0 0 0 J) :=
  rfl

/-- Row `0` of `laplacianJordanForm hN J` vanishes identically. -/
@[simp, grind =]
theorem laplacianJordanForm_zero_left {N : ℕ} (hN : 1 ≤ N)
    (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) (j : Fin N) :
    laplacianJordanForm hN J ⟨0, hN⟩ j = 0 := by
  rw [laplacianJordanForm_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    splitFirstEquiv_symm_zero]
  rcases (splitFirstEquiv hN).symm j with b | k <;> rfl

/-- Column `0` of `laplacianJordanForm hN J` vanishes identically. -/
@[simp, grind =]
theorem laplacianJordanForm_zero_right {N : ℕ} (hN : 1 ≤ N)
    (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) (i : Fin N) :
    laplacianJordanForm hN J i ⟨0, hN⟩ = 0 := by
  rw [laplacianJordanForm_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    splitFirstEquiv_symm_zero]
  rcases (splitFirstEquiv hN).symm i with a | k <;> rfl

/-- Lower-right `(N - 1) × (N - 1)` block of `laplacianJordanForm hN J` equals `J`. -/
@[simp, grind =]
theorem laplacianJordanForm_succ_succ {N : ℕ} (hN : 1 ≤ N)
    (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) (a b : Fin (N - 1)) :
    laplacianJordanForm hN J ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = J a b := by
  rw [laplacianJordanForm_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    splitFirstEquiv_symm_succ, splitFirstEquiv_symm_succ, Matrix.fromBlocks_apply₂₂]

/-- Characteristic polynomial of `laplacianJordanForm hN J` splits as `X * J.charpoly`. -/
theorem charpoly_laplacianJordanForm {N : ℕ} (hN : 1 ≤ N)
    (J : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) :
    (laplacianJordanForm hN J).charpoly = Polynomial.X * J.charpoly := by
  rw [laplacianJordanForm_def, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hzero : (0 : Matrix (Fin 1) (Fin 1) ℂ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  rw [hzero]

private theorem jordanNormalMatrix_head_zero_eq_laplacianJordanForm {p' N : ℕ}
    (r : Fin (p' + 1) → ℕ) (μ : Fin (p' + 1) → ℂ) (hsum : ∑ k, r k = N) (hr0 : r 0 = 1)
    (hμ0 : μ 0 = 0) :
    let hN1 : 1 ≤ N := by
      have hsucc := Fin.sum_univ_succ r
      omega
    let hsum_tail : ∑ j : Fin p', r j.succ = N - 1 := by
      have hsucc := Fin.sum_univ_succ r
      omega
    Matrix.jordanNormalMatrix r μ hsum =
      laplacianJordanForm hN1
        (Matrix.jordanNormalMatrix (fun j ↦ r j.succ) (fun j ↦ μ j.succ) hsum_tail) := by
  intro hN1 hsum_tail
  let r_tail : Fin p' → ℕ := fun j ↦ r j.succ
  let μ_tail : Fin p' → ℂ := fun j ↦ μ j.succ
  let e : (Σ k : Fin (p' + 1), Fin (r k)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr hsum)
  let e_tail : (Σ j : Fin p', Fin (r_tail j)) ≃ Fin (N - 1) :=
    finSigmaFinEquiv.trans (finCongr hsum_tail)
  have he0 (i₀ : Fin (r 0)) : e ⟨0, i₀⟩ = ⟨0, hN1⟩ := by
    apply Fin.ext
    have hi₀ : (i₀ : ℕ) = 0 := by have := i₀.isLt; omega
    simp [e, finSigmaFinEquiv_apply, hi₀]
  have he_succ (j : Fin p') (b : Fin (r_tail j)) :
      e ⟨j.succ, b⟩ = ⟨(e_tail ⟨j, b⟩).1 + 1, by have := (e_tail ⟨j, b⟩).isLt; omega⟩ := by
    apply Fin.ext
    simp only [e, e_tail, Equiv.trans_apply, finCongr_apply_coe, finSigmaFinEquiv_apply]
    have hcast_sum :
        (∑ l : Fin (j.succ : ℕ), r (Fin.castLE j.succ.isLt.le l)) =
          1 + ∑ l : Fin (j : ℕ), r_tail (Fin.castLE j.isLt.le l) := by
      have hfin : (∑ l : Fin ((j : ℕ) + 1), r (Fin.castLE (by omega) l)) =
          r 0 + ∑ l : Fin (j : ℕ), r_tail (Fin.castLE j.isLt.le l) := by
        rw [Fin.sum_univ_succ]
        congr 1
      simpa [hr0] using hfin
    rw [hcast_sum]
    omega
  ext x y
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective y
  rcases Fin.eq_zero_or_eq_succ k₁ with rfl | ⟨j₁, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨j₂, rfl⟩
    · have hi : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
      subst hi
      have h00 : e ⟨0, i₁⟩ = ⟨0, hN1⟩ := he0 i₁
      change Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₁⟩)) =
        laplacianJordanForm hN1 (Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail)
          (e ⟨0, i₁⟩) (e ⟨0, i₁⟩)
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag, hμ0, h00,
        laplacianJordanForm_zero_left]
    · have hleft : e ⟨0, i₁⟩ = ⟨0, hN1⟩ := he0 i₁
      change Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨j₂.succ, i₂⟩)) =
        laplacianJordanForm hN1 (Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail)
          (e ⟨0, i₁⟩) (e ⟨j₂.succ, i₂⟩)
      rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum (Fin.succ_ne_zero j₂).symm, hleft,
        laplacianJordanForm_zero_left]
  · rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨j₂, rfl⟩
    · have hright : e ⟨0, i₂⟩ = ⟨0, hN1⟩ := he0 i₂
      change Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨j₁.succ, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₂⟩)) =
        laplacianJordanForm hN1 (Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail)
          (e ⟨j₁.succ, i₁⟩) (e ⟨0, i₂⟩)
      rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum (Fin.succ_ne_zero j₁), hright,
        laplacianJordanForm_zero_right]
    · have h1 : e ⟨j₁.succ, i₁⟩ =
          ⟨(e_tail ⟨j₁, i₁⟩).1 + 1, by have := (e_tail ⟨j₁, i₁⟩).isLt; omega⟩ :=
        he_succ j₁ i₁
      have h2 : e ⟨j₂.succ, i₂⟩ =
          ⟨(e_tail ⟨j₂, i₂⟩).1 + 1, by have := (e_tail ⟨j₂, i₂⟩).isLt; omega⟩ :=
        he_succ j₂ i₂
      change Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨j₁.succ, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨j₂.succ, i₂⟩)) =
        laplacianJordanForm hN1 (Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail)
          (e ⟨j₁.succ, i₁⟩) (e ⟨j₂.succ, i₂⟩)
      rw [h1, h2, laplacianJordanForm_succ_succ]
      change _ = Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail
        (Fin.cast hsum_tail (finSigmaFinEquiv ⟨j₁, i₁⟩))
        (Fin.cast hsum_tail (finSigmaFinEquiv ⟨j₂, i₂⟩))
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.jordanNormalMatrix_apply_same, Matrix.jordanNormalMatrix_apply_same]
      · have hjsucc : j₁.succ ≠ j₂.succ := fun h ↦ hj (Fin.succ_injective _ h)
        rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum hjsucc,
          Matrix.jordanNormalMatrix_apply_ne r_tail μ_tail hsum_tail hj]

/-- Canonical Jordan decomposition data for the complexified graph Laplacian
`complexLaplacian G` of a communication digraph `G : Digraph (Fin N)`, splitting off the simple
consensus eigenvalue `0` with right eigenvector `1_N` in column `0` and positive-real-part Jordan
blocks `J_{2:N}` on the remaining `N - 1` coordinates. -/
structure LaplacianJordanDecomposition {N : ℕ} (G : Digraph (Fin N)) where
  /-- Positivity of the agent count (`1 ≤ N`). -/
  one_le : 1 ≤ N
  /-- Right similarity matrix `S_L`. -/
  S_L : Matrix (Fin N) (Fin N) ℂ
  /-- Explicit inverse `S_L⁻¹` of `S_L`. -/
  S_L_inv : Matrix (Fin N) (Fin N) ℂ
  /-- Right inverse relation `S_L * S_L_inv = 1`. -/
  mul_inv : S_L * S_L_inv = 1
  /-- Left inverse relation `S_L_inv * S_L = 1`. -/
  inv_mul : S_L_inv * S_L = 1
  /-- Number of Jordan blocks in the `(N - 1) × (N - 1)` disagreement block `J_{2:N}`. -/
  numBlocks : ℕ
  /-- Sizes of the Jordan blocks in `J_{2:N}`. -/
  blockSizes : Fin numBlocks → ℕ
  /-- Eigenvalues `\lambda_2, ..., \lambda_N` of the Jordan blocks in `J_{2:N}`. -/
  blockEigenvalues : Fin numBlocks → ℂ
  /-- Block sizes sum to `N - 1`. -/
  sum_blockSizes : ∑ k, blockSizes k = N - 1
  /-- Every Jordan block in `J_{2:N}` has positive size. -/
  blockSizes_pos : ∀ k, 0 < blockSizes k
  /-- Every Jordan block eigenvalue in `J_{2:N}` is nonzero. -/
  eigenvalues_ne_zero : ∀ k, blockEigenvalues k ≠ 0
  /-- Every Jordan block eigenvalue in `J_{2:N}` has strictly positive real part. -/
  eigenvalues_re_pos : ∀ k, 0 < (blockEigenvalues k).re
  /-- Every Jordan block eigenvalue in `J_{2:N}` has real part at least `spectralMargin G`. -/
  eigenvalues_re_ge : ∀ k, spectralMargin G ≤ (blockEigenvalues k).re
  /-- Every Jordan block eigenvalue in `J_{2:N}` is a root of `(complexLaplacian G).charpoly`. -/
  eigenvalues_isRoot : ∀ k, (complexLaplacian G).charpoly.IsRoot (blockEigenvalues k)
  /-- Column `0` of `S_L` is the normalized consensus eigenvector `1_N`. -/
  first_col_ones : ∀ i : Fin N, S_L i ⟨0, one_le⟩ = 1
  /-- Jordan similarity `S_L⁻¹ \mathcal{L}_{\mathbb{C}} S_L = \mathrm{diag}(0, J_{2:N})`. -/
  similarity :
    S_L_inv * complexLaplacian G * S_L =
      laplacianJordanForm one_le
        (Matrix.jordanNormalMatrix blockSizes blockEigenvalues sum_blockSizes)

/-- **Existence of a canonical Laplacian Jordan decomposition**: every communication digraph
`G : Digraph (Fin N)` possessing a directed spanning tree admits a
`LaplacianJordanDecomposition G`. -/
theorem exists_laplacianJordanDecomposition {N : ℕ} {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) : Nonempty (LaplacianJordanDecomposition G) := by
  classical
  have hN1 : 1 ≤ N := hG.pos
  obtain ⟨p, r, μ, hsum, hr_pos, hsim⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix (complexLaplacian G)
  have hcard0 : (Finset.univ.filter (fun i : Fin p ↦ μ i = 0)).card = 1 := by
    have h1 := hsim.finrank_ker_sub_pow_eq 0 1
    rw [map_zero, sub_zero, sub_zero, pow_one, pow_one,
      finrank_ker_complexLaplacian_eq_one hG] at h1
    have hker := Matrix.finrank_ker_jordanNormalMatrix_sub r μ hsum hr_pos (0 : ℂ)
    rw [map_zero, sub_zero] at hker
    exact (hker.symm.trans h1.symm)
  obtain ⟨k₀, hk₀_singleton⟩ := Finset.card_eq_one.mp hcard0
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun i : Fin p ↦ μ i = 0) :=
    hk₀_singleton ▸ Finset.mem_singleton_self k₀
  have hμ_k₀ : μ k₀ = 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_unique (i : Fin p) (hi : μ i = 0) : i = k₀ := by
    have hmem : i ∈ ({k₀} : Finset (Fin p)) :=
      hk₀_singleton ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact Finset.mem_singleton.mp hmem
  have hr_k₀ : r k₀ = 1 := by
    have h2 := hsim.finrank_ker_sub_pow_eq 0 2
    rw [map_zero, sub_zero, sub_zero, finrank_ker_sq_complexLaplacian_eq_one hG] at h2
    have hker2 := Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum (0 : ℂ) 2
    rw [map_zero, sub_zero, hk₀_singleton, Finset.sum_singleton] at hker2
    have hmin : min 2 (r k₀) = 1 := hker2.symm.trans h2.symm
    have hpos := hr_pos k₀
    omega
  obtain ⟨p', rfl⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, by have := k₀.pos; omega⟩
  let σ : Fin (p' + 1) ≃ Fin (p' + 1) := Equiv.swap 0 k₀
  let r' : Fin (p' + 1) → ℕ := r ∘ σ
  let μ' : Fin (p' + 1) → ℂ := μ ∘ σ
  have hsum' : ∑ i, r' i = N := by
    simpa [r'] using (Equiv.sum_comp σ r).trans hsum
  have hsim_perm :
      Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
        (Matrix.jordanNormalMatrix r' μ' hsum') :=
    Matrix.isSimilar_jordanNormalMatrix_equiv hsum hsum' σ.symm (fun i ↦ by simp [r'])
      (fun i ↦ by simp [μ'])
  have hsim' : Matrix.IsSimilar (complexLaplacian G) (Matrix.jordanNormalMatrix r' μ' hsum') :=
    hsim.trans hsim_perm
  have hr'0 : r' 0 = 1 := by simpa [r', σ] using hr_k₀
  have hμ'0 : μ' 0 = 0 := by simpa [μ', σ] using hμ_k₀
  let r_tail : Fin p' → ℕ := fun j ↦ r' j.succ
  let μ_tail : Fin p' → ℂ := fun j ↦ μ' j.succ
  have hsum_tail : ∑ j : Fin p', r_tail j = N - 1 := by
    have hsucc : ∑ i : Fin (p' + 1), r' i = r' 0 + ∑ j : Fin p', r_tail j :=
      Fin.sum_univ_succ r'
    rw [hsum', hr'0] at hsucc
    omega
  have hjordan_eq :
      Matrix.jordanNormalMatrix r' μ' hsum' =
        laplacianJordanForm hN1 (Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail) :=
    jordanNormalMatrix_head_zero_eq_laplacianJordanForm r' μ' hsum' hr'0 hμ'0
  have hr_tail_pos : ∀ j : Fin p', 0 < r_tail j := fun j ↦ hr_pos (σ j.succ)
  have hμ_tail_ne : ∀ j : Fin p', μ_tail j ≠ 0 := by
    intro j hj0
    have hσ : σ j.succ = k₀ := hk₀_unique (σ j.succ) hj0
    have h0 : σ 0 = k₀ := Equiv.swap_apply_left 0 k₀
    exact Fin.succ_ne_zero j (σ.injective (hσ.trans h0.symm))
  have hμ_tail_root : ∀ j : Fin p', (complexLaplacian G).charpoly.IsRoot (μ_tail j) := by
    intro j
    rw [isRoot_charpoly_iff_hasEigenvalue, hsim'.hasEigenvalue_iff,
      Matrix.hasEigenvalue_jordanNormalMatrix_iff r' μ' hsum' (fun i ↦ hr_pos (σ i))]
    exact ⟨j.succ, rfl⟩
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim'
  rw [hjordan_eq] at hP
  let S₀ : Matrix (Fin N) (Fin N) ℂ := P.inv
  let S₀_inv : Matrix (Fin N) (Fin N) ℂ := P.val
  let J_tail := Matrix.jordanNormalMatrix r_tail μ_tail hsum_tail
  have hmul₀ : S₀ * S₀_inv = 1 := P.inv_val
  have hinv₀ : S₀_inv * S₀ = 1 := P.val_inv
  have hconj₀ : S₀_inv * complexLaplacian G * S₀ = laplacianJordanForm hN1 J_tail := hP
  have hcomm₀ : complexLaplacian G * S₀ = S₀ * laplacianJordanForm hN1 J_tail := by
    calc
      complexLaplacian G * S₀ = (S₀ * S₀_inv) * (complexLaplacian G * S₀) := by rw [hmul₀, one_mul]
      _ = S₀ * (S₀_inv * complexLaplacian G * S₀) := by simp only [Matrix.mul_assoc]
      _ = S₀ * laplacianJordanForm hN1 J_tail := by rw [hconj₀]
  let v₀ : Fin N → ℂ := fun i ↦ S₀ i ⟨0, hN1⟩
  have hv₀_ker : complexLaplacian G *ᵥ v₀ = 0 := by
    ext i
    have hi := congrFun₂ hcomm₀ i ⟨0, hN1⟩
    have hlhs : (complexLaplacian G * S₀) i ⟨0, hN1⟩ = (complexLaplacian G *ᵥ v₀) i := rfl
    have hrhs : (S₀ * laplacianJordanForm hN1 J_tail) i ⟨0, hN1⟩ = 0 := by
      simp [Matrix.mul_apply]
    rw [← hlhs, hi, hrhs, Pi.zero_apply]
  obtain ⟨α, hα_eq⟩ := (complexLaplacian_mulVec_eq_zero_iff hG).mp hv₀_ker
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hv₀_zero : v₀ = 0 := by rw [hα_eq, hα0]; rfl
    have h1 : (S₀_inv * S₀) ⟨0, hN1⟩ ⟨0, hN1⟩ = (S₀_inv *ᵥ v₀) ⟨0, hN1⟩ := rfl
    rw [hinv₀, Matrix.one_apply_eq, hv₀_zero, Matrix.mulVec_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  refine ⟨{
    one_le := hN1
    S_L := α⁻¹ • S₀
    S_L_inv := α • S₀_inv
    mul_inv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, hmul₀]
    inv_mul := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul, hinv₀]
    numBlocks := p'
    blockSizes := r_tail
    blockEigenvalues := μ_tail
    sum_blockSizes := hsum_tail
    blockSizes_pos := hr_tail_pos
    eigenvalues_ne_zero := hμ_tail_ne
    eigenvalues_re_pos := fun j ↦ re_pos_of_isRoot_charpoly (hμ_tail_ne j) (hμ_tail_root j)
    eigenvalues_re_ge := fun j ↦ spectralMargin_le_re (hμ_tail_ne j) (hμ_tail_root j)
    eigenvalues_isRoot := hμ_tail_root
    first_col_ones := fun i ↦ by
      change α⁻¹ * v₀ i = 1
      rw [congrFun hα_eq i, inv_mul_cancel₀ hα_ne]
    similarity := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne,
        one_smul, hconj₀]
  }⟩

/-- Canonical choice of `LaplacianJordanDecomposition G` for a communication digraph `G` with a
directed spanning tree. -/
noncomputable def laplacianJordan {N : ℕ} (G : Digraph (Fin N))
    (hG : HasDirectedSpanningTree G) : LaplacianJordanDecomposition G :=
  Classical.choice (exists_laplacianJordanDecomposition hG)

/-- Under `HasDirectedSpanningTree G`, `0` is a simple root (algebraic multiplicity `1`) of the
characteristic polynomial `(complexLaplacian G).charpoly`. -/
theorem rootMultiplicity_zero_charpoly_eq_one {N : ℕ} {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) :
    (complexLaplacian G).charpoly.rootMultiplicity 0 = 1 := by
  let D := laplacianJordan G hG
  let P : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨D.S_L_inv, D.S_L, D.inv_mul, D.mul_inv⟩
  have hsim :
      Matrix.IsSimilar (complexLaplacian G)
        (laplacianJordanForm D.one_le
          (Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes)) :=
    ⟨P, D.similarity⟩
  set J_tail := Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes
  have hcp : (complexLaplacian G).charpoly = Polynomial.X * J_tail.charpoly :=
    hsim.charpoly_eq.trans (charpoly_laplacianJordanForm D.one_le J_tail)
  have hJ_ne : J_tail.charpoly ≠ 0 := (Matrix.charpoly_monic J_tail).ne_zero
  have hnot_root : ¬ J_tail.charpoly.IsRoot 0 := by
    intro hroot0
    rw [isRoot_charpoly_iff_hasEigenvalue,
      Matrix.hasEigenvalue_jordanNormalMatrix_iff D.blockSizes D.blockEigenvalues D.sum_blockSizes
        D.blockSizes_pos] at hroot0
    obtain ⟨k, hk⟩ := hroot0
    exact D.eigenvalues_ne_zero k hk
  have hmul_ne : Polynomial.X * J_tail.charpoly ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hJ_ne
  rw [hcp, Polynomial.rootMultiplicity_mul hmul_ne,
    Polynomial.rootMultiplicity_eq_zero hnot_root, add_zero]
  have hX : Polynomial.X = (Polynomial.X - Polynomial.C (0 : ℂ)) := by simp
  rw [hX, Polynomial.rootMultiplicity_X_sub_C]
  simp

/-- When `HasDirectedSpanningTree G` and `2 ≤ N`, `nonzeroEigenvalueReSet G` is nonempty. -/
theorem nonzeroEigenvalueReSet_nonempty {N : ℕ} {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N) :
    (nonzeroEigenvalueReSet G).Nonempty := by
  let D := laplacianJordan G hG
  have hp_pos : 0 < D.numBlocks := by
    by_contra hp0
    have hp_zero : D.numBlocks = 0 := Nat.eq_zero_of_not_pos hp0
    have hsum := D.sum_blockSizes
    have hzero_sum : ∑ k : Fin D.numBlocks, D.blockSizes k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
    omega
  let k₀ : Fin D.numBlocks := ⟨0, hp_pos⟩
  exact ⟨(D.blockEigenvalues k₀).re, D.blockEigenvalues k₀, D.eigenvalues_ne_zero k₀,
    D.eigenvalues_isRoot k₀, rfl⟩

/-- When `HasDirectedSpanningTree G` and `2 ≤ N`, `spectralMargin G` is attained by a nonzero
eigenvalue of `complexLaplacian G`. -/
theorem spectralMargin_mem_nonzeroEigenvalueReSet {N : ℕ} {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N) :
    spectralMargin G ∈ nonzeroEigenvalueReSet G := by
  have hne := nonzeroEigenvalueReSet_nonempty hG hN
  have hfin := nonzeroEigenvalueReSet_finite G
  obtain ⟨m, hm_mem, hm_min⟩ := hfin.exists_minimalFor id _ hne
  have hm_eq : spectralMargin G = m := by
    refine le_antisymm (csInf_le (nonzeroEigenvalueReSet_bddBelow G) hm_mem) ?_
    refine le_csInf hne fun x hx ↦ ?_
    by_contra hlt
    exact absurd (hm_min hx (le_of_not_ge hlt)) (not_le_of_gt (lt_of_not_ge hlt))
  rwa [hm_eq]

/-- **Strict positivity of the spectral margin `\mathrm{Re}(\lambda_2)`**: for any communication
digraph `G : Digraph (Fin N)` with `2 ≤ N` and `HasDirectedSpanningTree G`,
`0 < spectralMargin G`. -/
theorem spectralMargin_pos {N : ℕ} {G : Digraph (Fin N)} (hG : HasDirectedSpanningTree G)
    (hN : 2 ≤ N) : 0 < spectralMargin G := by
  obtain ⟨μ, hμ, hroot, hre⟩ := spectralMargin_mem_nonzeroEigenvalueReSet hG hN
  rw [hre]
  exact re_pos_of_isRoot_charpoly hμ hroot

/-- Any coupling gain `c` satisfying `1 / spectralMargin G ≤ c` under `HasDirectedSpanningTree G`
and `2 ≤ N` is strictly positive (`0 < c`). -/
theorem pos_of_inv_spectralMargin_le {N : ℕ} {G : Digraph (Fin N)} {c : ℝ}
    (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N) (hc : 1 / spectralMargin G ≤ c) : 0 < c :=
  lt_of_lt_of_le (one_div_pos.mpr (spectralMargin_pos hG hN)) hc

/-- Under the coupling-gain condition `1 / spectralMargin G ≤ c` (with `HasDirectedSpanningTree G`
and `2 ≤ N`), every nonzero eigenvalue `μ` of `complexLaplacian G` satisfies `1 ≤ c * μ.re`. -/
theorem one_le_mul_re_of_inv_spectralMargin_le {N : ℕ} {G : Digraph (Fin N)} {c : ℝ} {μ : ℂ}
    (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N) (hc : 1 / spectralMargin G ≤ c) (hμ : μ ≠ 0)
    (hroot : (complexLaplacian G).charpoly.IsRoot μ) : 1 ≤ c * μ.re := by
  have hpos : 0 < spectralMargin G := spectralMargin_pos hG hN
  have hc_nonneg : 0 ≤ c := (pos_of_inv_spectralMargin_le hG hN hc).le
  have h1 : 1 ≤ c * spectralMargin G := (div_le_iff₀ hpos).mp hc
  exact h1.trans (mul_le_mul_of_nonneg_left (spectralMargin_le_re hμ hroot) hc_nonneg)

end JordanDecomposition

end Papers.arxiv_1502_03500
