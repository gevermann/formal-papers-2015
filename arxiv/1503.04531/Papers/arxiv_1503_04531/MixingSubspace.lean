module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1503_04531.Defs
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Mixing Subspaces, Spectral Characterization, and Potential Matrix Classes

Proves algebraic, spectral, and topological properties of $L_-(V)$, $L_0(V) = L_-(V)^\perp$,
and $\mathbf{V}^+, \mathbf{V}_{ind}, \mathbf{V}_{ind}' \subseteq \mathbf{V}$
(`arXiv:1503.04531`, Lemma 13, Lemma 14, Lemma 1).

## Main declarations

- `Papers.arxiv_1503_04531.hamMatrixCLM_mem_mixingSubspace`,
  `Papers.arxiv_1503_04531.mixingSubspace_eq_span_hamMatrix_pow_gUnit`,
  `Papers.arxiv_1503_04531.mixingSubspace_eq_span_hamMatrix_pow_g1`,
  `Papers.arxiv_1503_04531.hamFlow_mem_invariantNullSubspace`,
  `Papers.arxiv_1503_04531.mem_invariantNullSubspace_iff_forall_pPart_zero`
- `Papers.arxiv_1503_04531.mixingCoordSubspace_eq_span_of_orthonormalEigenbasis`,
  `Papers.arxiv_1503_04531.finrank_invariantNullSubspace_eq_of_orthonormalEigenbasis`,
  `Papers.arxiv_1503_04531.finrank_invariantNullSubspace_eq_eigenvectorBasis`,
  `Papers.arxiv_1503_04531.inner_eVec_zero_ne_zero_of_eigenvector_of_mem_Vplus`,
  `Papers.arxiv_1503_04531.injective_eigenvalues_of_mem_Vplus`,
  `Papers.arxiv_1503_04531.mem_Vplus_iff_eigenvalues_injective_and_eigenvectorBasis`
- `Papers.arxiv_1503_04531.krylovMatrix`, `Papers.arxiv_1503_04531.isOpen_Vplus`,
  `Papers.arxiv_1503_04531.posDefSet_subset_closure_Vplus`,
  `Papers.arxiv_1503_04531.dense_Vplus_in_posDefSet`,
  `Papers.arxiv_1503_04531.Vplus_subset_closure_Vplus_inter_Vind`,
  `Papers.arxiv_1503_04531.posDefSet_subset_closure_Vplus_inter_Vind`,
  `Papers.arxiv_1503_04531.Vplus_subset_closure_Vplus_inter_VindSharp`,
  `Papers.arxiv_1503_04531.posDefSet_subset_closure_Vplus_inter_VindSharp`
-/

public section

open MeasureTheory Measure Module Set Filter Metric
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1503_04531

noncomputable section

section MixingSubspaceInvariance

variable {N : ℕ}

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin N) (Fin N) ℝ) (x : CoordSpace N) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_pow_apply (A : Matrix (Fin N) (Fin N) ℝ) (k : ℕ)
    (x : CoordSpace N) :
    Matrix.toEuclideanLin (A ^ k) x = (Matrix.toEuclideanLin A ^ k) x := by
  induction k with
  | zero => simp [Matrix.toEuclideanLin]
  | succ k ih => rw [pow_succ', toEuclideanLin_mul_apply, ih, pow_succ', mul_apply_eq_comp]

private lemma hamMatrix_toEuclideanLin_mkPhase (V : Matrix (Fin N) (Fin N) ℝ)
    (q p : CoordSpace N) :
    Matrix.toEuclideanLin (hamMatrix V) (mkPhase q p) =
      mkPhase p (-Matrix.toEuclideanLin V q) := by
  rw [← Matrix.toEuclideanCLM_apply, hamMatrix_toEuclideanCLM_apply, qPart_mkPhase, pPart_mkPhase]

private lemma smul_mkPhase_neg_right (c : ℝ) (p : CoordSpace N) :
    c • mkPhase (0 : CoordSpace N) (-p) = (-1 * c) • mkPhase 0 p := by
  rw [show mkPhase (0 : CoordSpace N) (-p) = -mkPhase 0 p by rw [← mkPhase_neg, neg_zero],
    smul_neg, ← neg_smul, neg_eq_neg_one_mul]

private lemma smul_mkPhase_neg_left (c : ℝ) (q : CoordSpace N) :
    c • mkPhase (-q) (0 : CoordSpace N) = (-1 * c) • mkPhase q 0 := by
  rw [show mkPhase (-q) (0 : CoordSpace N) = -mkPhase q 0 by rw [← mkPhase_neg, neg_zero],
    smul_neg, ← neg_smul, neg_eq_neg_one_mul]

private lemma span_range_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (f : ℕ → E) (hf : ∀ k : ℕ, ⟪v, f k⟫_ℝ = 0)
    {u : E} (hu : u ∈ Submodule.span ℝ (Set.range f)) : ⟪u, v⟫_ℝ = 0 := by
  rw [real_inner_comm]
  refine Submodule.span_induction (p := fun y _ ↦ ⟪v, y⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
  rintro _ ⟨k, rfl⟩; exact hf k

/-- The coordinate mixing subspace $l_V$ is invariant under $V$. -/
lemma toEuclideanLin_mem_mixingCoordSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    {x : CoordSpace N} (hx : x ∈ mixingCoordSubspace V) :
    Matrix.toEuclideanLin V x ∈ mixingCoordSubspace V := by
  rw [mixingCoordSubspace_def] at hx ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hw ↦ by rw [map_add]; exact Submodule.add_mem _ hu hw)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨k, rfl⟩; rw [← toEuclideanLin_mul_apply, ← pow_succ']
  exact Submodule.subset_span ⟨k + 1, rfl⟩

/-- Lemma 13 (`main.tex:1581-1586`, part 1): $L_-(V)$ is invariant
under `Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)`. -/
lemma hamMatrixCLM_mem_mixingSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    {ψ : PhaseSpace N} (hψ : ψ ∈ mixingSubspace V) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ ∈ mixingSubspace V := by
  rw [mem_mixingSubspace_iff] at hψ ⊢
  rw [hamMatrix_toEuclideanCLM_apply, qPart_mkPhase, pPart_mkPhase]
  exact ⟨hψ.2, Submodule.neg_mem _ (toEuclideanLin_mem_mixingCoordSubspace V hψ.1)⟩

/-- $L_-(V)$ is invariant under `Matrix.toEuclideanLin (hamMatrix V)`. -/
lemma hamMatrix_toEuclideanLin_mem_mixingSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    {ψ : PhaseSpace N} (hψ : ψ ∈ mixingSubspace V) :
    Matrix.toEuclideanLin (hamMatrix V) ψ ∈ mixingSubspace V := by
  rw [← Matrix.toEuclideanCLM_apply]; exact hamMatrixCLM_mem_mixingSubspace V hψ

private lemma hamMatrix_pow_even_gUnit [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin (hamMatrix V) ^ (2 * k)) gUnit =
      (-1 : ℝ) ^ k • mkPhase 0 (Matrix.toEuclideanLin (V ^ k) (eVec 0)) := by
  induction k with
  | zero => simp [gUnit_def]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ', mul_apply_eq_comp,
      pow_succ', mul_apply_eq_comp, ih, map_smul, map_smul, hamMatrix_toEuclideanLin_mkPhase,
      map_zero, neg_zero, hamMatrix_toEuclideanLin_mkPhase, ← toEuclideanLin_mul_apply,
      ← pow_succ', smul_mkPhase_neg_right, show (-1 : ℝ) * (-1) ^ k = (-1) ^ (k + 1) by ring]

private lemma hamMatrix_pow_odd_gUnit [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin (hamMatrix V) ^ (2 * k + 1)) gUnit =
      (-1 : ℝ) ^ k • mkPhase (Matrix.toEuclideanLin (V ^ k) (eVec 0)) 0 := by
  rw [pow_succ', mul_apply_eq_comp, hamMatrix_pow_even_gUnit, map_smul,
    hamMatrix_toEuclideanLin_mkPhase, map_zero, neg_zero]

/-- Lemma 13 (`main.tex:1581-1586`, part 2):
$L_-(V) = \mathrm{span}_{\mathbb{R}} \{A^k (0, e_1)^T : k \ge 0\}$. -/
theorem mixingSubspace_eq_span_hamMatrix_pow_gUnit [NeZero N]
    (V : Matrix (Fin N) (Fin N) ℝ) :
    mixingSubspace V =
      Submodule.span ℝ (Set.range fun k : ℕ ↦
        (Matrix.toEuclideanLin (hamMatrix V) ^ k) gUnit) := by
  apply le_antisymm
  · intro ψ hψ
    rw [mem_mixingSubspace_iff, mixingCoordSubspace_def] at hψ
    set S := Submodule.span ℝ (Set.range fun k : ℕ ↦
      (Matrix.toEuclideanLin (hamMatrix V) ^ k) gUnit)
    have hq_mem : mkPhase (qPart ψ) 0 ∈ S := by
      refine Submodule.span_induction (p := fun q _ ↦ mkPhase q 0 ∈ S) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by
          rw [← zero_add (0 : CoordSpace N), mkPhase_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by
          rw [← smul_zero c, mkPhase_smul]; exact Submodule.smul_mem _ c ha) hψ.1
      rintro _ ⟨k, rfl⟩
      rw [show mkPhase (Matrix.toEuclideanLin (V ^ k) (eVec 0)) 0 =
          (-1 : ℝ) ^ k • (Matrix.toEuclideanLin (hamMatrix V) ^ (2 * k + 1)) gUnit by
        rw [hamMatrix_pow_odd_gUnit, smul_smul, ← mul_pow]; simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
    have hp_mem : mkPhase 0 (pPart ψ) ∈ S := by
      refine Submodule.span_induction (p := fun p _ ↦ mkPhase 0 p ∈ S) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by
          rw [← zero_add (0 : CoordSpace N), mkPhase_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha ↦ by
          rw [← smul_zero c, mkPhase_smul]; exact Submodule.smul_mem _ c ha) hψ.2
      rintro _ ⟨k, rfl⟩
      rw [show mkPhase 0 (Matrix.toEuclideanLin (V ^ k) (eVec 0)) =
          (-1 : ℝ) ^ k • (Matrix.toEuclideanLin (hamMatrix V) ^ (2 * k)) gUnit by
        rw [hamMatrix_pow_even_gUnit, smul_smul, ← mul_pow]; simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2 * k, rfl⟩)
    rw [show ψ = mkPhase (qPart ψ) 0 + mkPhase 0 (pPart ψ) by
      rw [← mkPhase_add, add_zero, zero_add, mkPhase_qPart_pPart]]
    exact Submodule.add_mem _ hq_mem hp_mem
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; dsimp only
    induction k with
    | zero =>
      rw [pow_zero, one_apply_eq_self, SetLike.mem_coe, mem_mixingSubspace_iff,
        qPart_gUnit, pPart_gUnit, mixingCoordSubspace_def]
      exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨0, by simp⟩⟩
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]; exact hamMatrix_toEuclideanLin_mem_mixingSubspace V ih

/-- Lemma 13 (`main.tex:1581-1586`, for $g_1 = \sqrt{2h}\,(0,e_1)^T$,
$h > 0$). -/
theorem mixingSubspace_eq_span_hamMatrix_pow_g1 [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    {h : ℝ} (hh : 0 < h) :
    mixingSubspace V =
      Submodule.span ℝ (Set.range fun k : ℕ ↦
        (Matrix.toEuclideanLin (hamMatrix V) ^ k) (g1 h)) := by
  have hsqrt : Real.sqrt (2 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mixingSubspace_eq_span_hamMatrix_pow_gUnit]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; dsimp only
    rw [show (Matrix.toEuclideanLin (hamMatrix V) ^ k) gUnit =
        (Real.sqrt (2 * h))⁻¹ • (Matrix.toEuclideanLin (hamMatrix V) ^ k) (g1 h) by
      rw [g1_def, map_smul, smul_smul, inv_mul_cancel₀ hsqrt, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩; dsimp only; rw [g1_def, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- For symmetric $V$, $L_0(V) = L_-(V)^\perp$ is invariant under `hamMatrix V`
(`main.tex:1592-1594`). -/
lemma hamMatrixCLM_mem_invariantNullSubspace [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.IsHermitian) {ψ : PhaseSpace N} (hψ : ψ ∈ invariantNullSubspace V) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ ∈ invariantNullSubspace V := by
  rw [invariantNullSubspace_def, Submodule.mem_orthogonal] at hψ ⊢
  intro u hu; rw [mem_mixingSubspace_iff] at hu
  rw [hamMatrix_toEuclideanCLM_apply, inner_phaseSpace_eq, qPart_mkPhase, pPart_mkPhase,
    inner_neg_right]
  have hq0 : ⟪qPart u, pPart ψ⟫_ℝ = 0 := by
    simpa [inner_phaseSpace_eq] using hψ (mkPhase 0 (qPart u)) (by
      rw [mem_mixingSubspace_iff, qPart_mkPhase, pPart_mkPhase]
      exact ⟨Submodule.zero_mem _, hu.1⟩)
  have hp0 : ⟪Matrix.toEuclideanLin V (pPart u), qPart ψ⟫_ℝ = 0 := by
    simpa [inner_phaseSpace_eq] using hψ (mkPhase (Matrix.toEuclideanLin V (pPart u)) 0) (by
      rw [mem_mixingSubspace_iff, qPart_mkPhase, pPart_mkPhase]
      exact ⟨toEuclideanLin_mem_mixingCoordSubspace V hu.2, Submodule.zero_mem _⟩)
  have hsym : ⟪pPart u, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ =
      ⟪Matrix.toEuclideanLin V (pPart u), qPart ψ⟫_ℝ := by
    calc ⟪pPart u, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ
        = ⟪(Matrix.toEuclideanLin V).adjoint (pPart u), qPart ψ⟫_ℝ :=
          (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪Matrix.toEuclideanLin V (pPart u), qPart ψ⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hV.eq]
  rw [hq0, hsym, hp0, neg_zero, add_zero]

/-- For symmetric $V$, $L_0(V) = L_-(V)^\perp$ is invariant under the Hamiltonian flow
$e^{tA}$ (`main.tex:1592-1594`). -/
theorem hamFlow_mem_invariantNullSubspace [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.IsHermitian) (t : ℝ) {ψ : PhaseSpace N} (hψ : ψ ∈ invariantNullSubspace V) :
    hamFlow V t ψ ∈ invariantNullSubspace V := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  have hpow : ∀ n : ℕ, ((n.factorial⁻¹ : ℝ) • (t • A) ^ n) ψ ∈ invariantNullSubspace V := by
    intro n; rw [smul_apply]; refine Submodule.smul_mem _ _ ?_
    induction n with
    | zero => simpa using hψ
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      exact Submodule.smul_mem _ t (hamMatrixCLM_mem_invariantNullSubspace hV ih)
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial⁻¹ : ℝ) • (t • A) ^ n) ψ) (hamFlow V t ψ) := by
    have hE := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
    let hL : (PhaseSpace N →L[ℝ] PhaseSpace N) →L[ℝ] PhaseSpace N :=
      ContinuousLinearMap.apply ℝ (PhaseSpace N) ψ
    have hval : hL (NormedSpace.exp (t • A)) = hamFlow V t ψ := by
      dsimp only [hL]; rw [ContinuousLinearMap.apply_apply, hamFlow_def]
    simpa only [Function.comp_def, hL, ContinuousLinearMap.apply_apply, hval] using
      hE.map hL hL.continuous
  have hclosed : IsClosed (invariantNullSubspace V : Set (PhaseSpace N)) := by
    rw [invariantNullSubspace_def]; exact Submodule.isClosed_orthogonal _
  exact hclosed.mem_of_tendsto hsum (Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun n _ ↦ hpow n)

private lemma clm_adjoint_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (n : ℕ) : (T ^ n).adjoint = T.adjoint ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | succ n ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ih]

private lemma hamMatrixCLM_adj_mkPhase {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.IsHermitian)
    (q p : CoordSpace N) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).adjoint (mkPhase q p) =
      mkPhase (-Matrix.toEuclideanLin V p) q := by
  have happly (ψ : PhaseSpace N) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).adjoint ψ =
        mkPhase (-Matrix.toEuclideanLin V (pPart ψ)) (qPart ψ) := by
    rw [Matrix.adjoint_toEuclideanCLM]; ext x; rw [Matrix.toEuclideanCLM_apply]
    change ((hamMatrix V)ᴴ *ᵥ ψ.ofLp) x = _
    rw [hamMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg, hV.eq, Matrix.mulVec, dotProduct]
    cases x with
    | inl i =>
      simp [Fintype.sum_sum_type, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    | inr i => simp [Fintype.sum_sum_type, Matrix.one_apply]
  rw [happly, qPart_mkPhase, pPart_mkPhase]

private lemma hamMatrixCLM_adj_pow_even_gUnit [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.IsHermitian) (k : ℕ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).adjoint ^ (2 * k)) gUnit =
      (-1 : ℝ) ^ k • mkPhase 0 (Matrix.toEuclideanLin (V ^ k) (eVec 0)) := by
  induction k with
  | zero => simp [gUnit_def]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ', mul_apply_eq_comp,
      pow_succ', mul_apply_eq_comp, ih, map_smul, map_smul, hamMatrixCLM_adj_mkPhase hV,
      hamMatrixCLM_adj_mkPhase hV, map_zero, neg_zero, ← toEuclideanLin_mul_apply, ← pow_succ',
      smul_mkPhase_neg_right, show (-1 : ℝ) * (-1) ^ k = (-1) ^ (k + 1) by ring]

private lemma hamMatrixCLM_adj_pow_odd_gUnit [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.IsHermitian) (k : ℕ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)).adjoint ^ (2 * k + 1)) gUnit =
      (-1 : ℝ) ^ (k + 1) • mkPhase (Matrix.toEuclideanLin (V ^ (k + 1)) (eVec 0)) 0 := by
  rw [pow_succ', mul_apply_eq_comp, hamMatrixCLM_adj_pow_even_gUnit hV, map_smul,
    hamMatrixCLM_adj_mkPhase hV, ← toEuclideanLin_mul_apply, ← pow_succ',
    smul_mkPhase_neg_left, show (-1 : ℝ) * (-1) ^ k = (-1) ^ (k + 1) by ring]

private lemma eVec_zero_mem_span_succ_of_det_ne_zero [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (hdet : V.det ≠ 0) :
    eVec 0 ∈ Submodule.span ℝ
      (Set.range fun k : ℕ ↦ Matrix.toEuclideanLin (V ^ (k + 1)) (eVec 0)) := by
  let p := V.charpoly
  have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦
    hdet (by have hd := Matrix.det_eq_sign_charpoly_coeff V; rw [show p.coeff 0 = 0 from h0,
      mul_zero] at hd; exact hd)
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) =
      (-(p.coeff 0)⁻¹) • (V * Polynomial.aeval V p.divX) := by
    have ha := congrArg (Polynomial.aeval V) (Polynomial.X_mul_divX_add p)
    rw [Matrix.aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at ha
    calc (1 : Matrix (Fin N) (Fin N) ℝ)
        = (p.coeff 0)⁻¹ • (p.coeff 0 • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = (-(p.coeff 0)⁻¹) • (V * Polynomial.aeval V p.divX) := by
          rw [eq_neg_of_add_eq_zero_right ha, smul_neg, ← neg_smul]
  suffices hmem : Matrix.toEuclideanLin
      (-(p.coeff 0)⁻¹ • (V * Polynomial.aeval V p.divX)) (eVec 0) ∈ Submodule.span ℝ
        (Set.range fun k : ℕ ↦ Matrix.toEuclideanLin (V ^ (k + 1)) (eVec 0)) by
    rwa [show Matrix.toEuclideanLin (-(p.coeff 0)⁻¹ • (V * Polynomial.aeval V p.divX)) (eVec 0) =
        eVec 0 by rw [← h1]; simp [Matrix.toEuclideanLin]] at hmem
  rw [map_smul, LinearMap.smul_apply]; refine Submodule.smul_mem _ _ ?_
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, _root_.map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, LinearMap.smul_apply, ← pow_succ']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Lemma 13 (`main.tex:1594-1597`, symmetric invertible form):
$\psi \in L_0(V)$ iff $p_1(e^{tA}\psi) = 0$ for all $t \in \mathbb{R}$. -/
lemma mem_invariantNullSubspace_iff_forall_pPart_zero_of_isHermitian [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.IsHermitian) (hdet : V.det ≠ 0)
    (ψ : PhaseSpace N) :
    ψ ∈ invariantNullSubspace V ↔ ∀ t : ℝ, pPart (hamFlow V t ψ) 0 = 0 := by
  constructor
  · intro hψ t
    have ht := hamFlow_mem_invariantNullSubspace hV t hψ
    rw [invariantNullSubspace_def, Submodule.mem_orthogonal] at ht
    rw [← inner_gUnit_right, real_inner_comm]
    exact ht gUnit (by
      rw [mem_mixingSubspace_iff, qPart_gUnit, pPart_gUnit, mixingCoordSubspace_def]
      exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨0, by simp⟩⟩)
  · intro hp
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
    have hderiv : ∀ (n : ℕ) (φ : PhaseSpace N),
        (∀ t : ℝ, pPart (hamFlow V t φ) 0 = 0) → pPart ((A ^ n) φ) 0 = 0 := by
      intro n; induction n with
      | zero => intro φ hφ; simpa using hφ 0
      | succ n ih =>
        intro φ hφ; rw [pow_succ, mul_apply_eq_comp]; refine ih (A φ) fun s ↦ ?_
        let L : PhaseSpace N →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (pPartCLM N)
        have hLa : ∀ x : PhaseSpace N, L x = pPart x 0 :=
          fun x ↦ congrArg (· 0) (pPartCLM_apply x)
        have hLg := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_hamFlow V φ s)
        rw [show (⇑L ∘ fun r ↦ hamFlow V r φ) = fun _ ↦ 0 from
          funext fun r ↦ (hLa _).trans (hφ r)] at hLg
        have hval := hLg.unique (hasDerivAt_const s 0)
        have hflow : A (hamFlow V s φ) = hamFlow V s (A φ) := by
          have hcomm := Commute.exp_left ((Commute.refl A).smul_left s)
          rw [hamFlow_def]
          change (A * NormedSpace.exp (s • A)) φ = (NormedSpace.exp (s • A) * A) φ
          rw [hcomm.eq]
        rw [hflow, hLa] at hval; exact hval
    have hinner : ∀ n : ℕ, ⟪ψ, (A.adjoint ^ n) gUnit⟫_ℝ = 0 := fun n ↦ by
      rw [← clm_adjoint_pow, ContinuousLinearMap.adjoint_inner_right, inner_gUnit_right]
      exact hderiv n ψ hp
    have hp_ortho : ∀ k : ℕ, ⟪pPart ψ, Matrix.toEuclideanLin (V ^ k) (eVec 0)⟫_ℝ = 0 := fun k ↦ by
      have h0 := hinner (2 * k)
      rw [hamMatrixCLM_adj_pow_even_gUnit hV k, inner_smul_right, inner_phaseSpace_eq,
        qPart_mkPhase, pPart_mkPhase, inner_zero_right, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k (by norm_num))
    have hq_succ_ortho :
        ∀ k : ℕ, ⟪qPart ψ, Matrix.toEuclideanLin (V ^ (k + 1)) (eVec 0)⟫_ℝ = 0 := fun k ↦ by
      have h0 := hinner (2 * k + 1)
      rw [hamMatrixCLM_adj_pow_odd_gUnit hV k, inner_smul_right, inner_phaseSpace_eq,
        qPart_mkPhase, pPart_mkPhase, inner_zero_right, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero (k + 1) (by norm_num))
    have hq_ortho : ∀ k : ℕ, ⟪qPart ψ, Matrix.toEuclideanLin (V ^ k) (eVec 0)⟫_ℝ = 0 := fun k ↦ by
      cases k with
      | zero =>
        rw [pow_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
          ← real_inner_comm]
        exact span_range_inner_eq_zero (qPart ψ) _ hq_succ_ortho
          (eVec_zero_mem_span_succ_of_det_ne_zero hdet)
      | succ k => exact hq_succ_ortho k
    rw [invariantNullSubspace_def, Submodule.mem_orthogonal]
    intro u hu; rw [mem_mixingSubspace_iff, mixingCoordSubspace_def] at hu
    rw [inner_phaseSpace_eq, span_range_inner_eq_zero (qPart ψ) _ hq_ortho hu.1,
      span_range_inner_eq_zero (pPart ψ) _ hp_ortho hu.2, add_zero]

/-- Lemma 13 (`main.tex:1594-1597`): for positive-definite $V$,
$\psi \in L_0(V)$ iff $p_1(e^{tA}\psi) = 0$ for all $t \in \mathbb{R}$. -/
theorem mem_invariantNullSubspace_iff_forall_pPart_zero [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (ψ : PhaseSpace N) :
    ψ ∈ invariantNullSubspace V ↔ ∀ t : ℝ, pPart (hamFlow V t ψ) 0 = 0 :=
  mem_invariantNullSubspace_iff_forall_pPart_zero_of_isHermitian hV.isHermitian
    hV.det_pos.ne' ψ

end MixingSubspaceInvariance

section SimpleSpectrumDimension

variable {N : ℕ}

private lemma aeval_toEuclideanLin_eigenvector {V : Matrix (Fin N) (Fin N) ℝ}
    {u : CoordSpace N} {μ : ℝ} (heig : Matrix.toEuclideanLin V u = μ • u) (P : Polynomial ℝ) :
    Polynomial.aeval (Matrix.toEuclideanLin V) P u = P.eval μ • u := by
  have hpow : ∀ n : ℕ, (Matrix.toEuclideanLin V ^ n) u = (μ ^ n) • u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, pow_succ', mul_comm μ]
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Polynomial.eval_eq_sum_range,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, hpow k, smul_smul]

private lemma aeval_toEuclideanLin_mem_mixingCoordSubspace [NeZero N]
    (V : Matrix (Fin N) (Fin N) ℝ) (P : Polynomial ℝ) :
    Polynomial.aeval (Matrix.toEuclideanLin V) P (eVec 0) ∈ mixingCoordSubspace V := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [LinearMap.smul_apply]; refine Submodule.smul_mem _ _ ?_
  rw [← toEuclideanLin_pow_apply, mixingCoordSubspace_def]; exact Submodule.subset_span ⟨k, rfl⟩

/-- Given a symmetric matrix $V$ with simple spectrum and orthonormal eigenbasis $v$,
$l_V = \mathrm{span}\{v_k : (e_1, v_k) \ne 0\}$. -/
theorem mixingCoordSubspace_eq_span_of_orthonormalEigenbasis [NeZero N]
    (V : SymMatrix N) (v : OrthonormalBasis (Fin N) ℝ (CoordSpace N)) (lam : Fin N → ℝ)
    (hlam : Function.Injective lam)
    (heig : ∀ k : Fin N,
      Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (v k) = lam k • v k) :
    mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ) =
      Submodule.span ℝ (v '' {k : Fin N | ⟪eVec 0, v k⟫_ℝ ≠ 0}) := by
  apply le_antisymm
  · rw [mixingCoordSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩; dsimp only
    have hrepr : (Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) ^ m) (eVec 0) =
        ∑ k : Fin N, ⟪v k, eVec 0⟫_ℝ •
          (Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) ^ m) (v k) := by
      simp_rw [← map_smul]; rw [← _root_.map_sum, v.sum_repr']
    rw [toEuclideanLin_pow_apply, hrepr]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hpow : (Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) ^ m) (v k) =
        (lam k ^ m) • v k := by
      simpa using aeval_toEuclideanLin_eigenvector (heig k) (Polynomial.X ^ m)
    rw [hpow, smul_smul]
    by_cases hk : ⟪eVec 0, v k⟫_ℝ = 0
    · rw [real_inner_comm] at hk; simp [hk]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, hk, rfl⟩
    let P : Polynomial ℝ := ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (lam j))
    let T := Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ)
    have hval : Polynomial.aeval T P (eVec 0) = (⟪v k, eVec 0⟫_ℝ * P.eval (lam k)) • v k := by
      rw [show Polynomial.aeval T P (eVec 0) =
          ∑ j : Fin N, Polynomial.aeval T P (⟪v j, eVec 0⟫_ℝ • v j) by
        rw [← _root_.map_sum, v.sum_repr']]
      have hterm : ∀ j : Fin N, Polynomial.aeval T P (⟪v j, eVec 0⟫_ℝ • v j) =
          if j = k then (⟪v k, eVec 0⟫_ℝ * P.eval (lam k)) • v k else 0 := fun j ↦ by
        rw [map_smul, aeval_toEuclideanLin_eigenvector (heig j) P, smul_smul]
        split_ifs with hjk
        · subst hjk; rfl
        · have hP0 : P.eval (lam j) = 0 := by
            dsimp only [P]; rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (by simp)
          simp [hP0]
      simp_rw [hterm]; simp
    have hc : ⟪v k, eVec 0⟫_ℝ * P.eval (lam k) ≠ 0 := by
      refine mul_ne_zero (by rwa [real_inner_comm]) ?_
      dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        simpa [sub_eq_zero] using hlam.ne (Finset.mem_erase.mp hj).1.symm
    rw [show v k = (⟪v k, eVec 0⟫_ℝ * P.eval (lam k))⁻¹ • Polynomial.aeval T P (eVec 0) by
      rw [hval, smul_smul, inv_mul_cancel₀ hc, one_smul]]
    exact Submodule.smul_mem _ _ (aeval_toEuclideanLin_mem_mixingCoordSubspace _ P)

/-- Dimension of $L_-(V)$ for simple-spectrum $V$:
$\dim L_-(V) = 2 \#\{k : (e_1, v_k) \ne 0\}$. -/
theorem finrank_mixingSubspace_eq_of_orthonormalEigenbasis [NeZero N]
    (V : SymMatrix N) (v : OrthonormalBasis (Fin N) ℝ (CoordSpace N)) (lam : Fin N → ℝ)
    (hlam : Function.Injective lam)
    (heig : ∀ k : Fin N,
      Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (v k) = lam k • v k) :
    Module.finrank ℝ (mixingSubspace (V : Matrix (Fin N) (Fin N) ℝ)) =
      2 * Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ ≠ 0} := by
  have hcoord : Module.finrank ℝ (mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ)) =
      Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ ≠ 0} := by
    rw [mixingCoordSubspace_eq_span_of_orthonormalEigenbasis V v lam hlam heig, Set.image_eq_range]
    exact finrank_span_eq_card
      (v.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hmap : mixingSubspace (V : Matrix (Fin N) (Fin N) ℝ) =
      Submodule.map (phaseProdEquiv N).toLinearMap
        ((mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ)).prod
          (mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ))) := by
    ext ψ; simp only [mem_mixingSubspace_iff, Submodule.mem_map, Submodule.mem_prod,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
    exact ⟨fun ⟨hq, hp⟩ ↦ ⟨(qPart ψ, pPart ψ), ⟨hq, hp⟩, by simp⟩,
      fun ⟨⟨q, p⟩, ⟨hq, hp⟩, h⟩ ↦ by subst h; simp [hq, hp]⟩
  rw [hmap, LinearEquiv.finrank_map_eq (phaseProdEquiv N).toLinearEquiv]
  let e : ((mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ)).prod
      (mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ))) ≃ₗ[ℝ]
      (mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ) ×
        mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ)) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩,
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, hcoord, two_mul]

/-- Lemma 14 (`main.tex:1598-1602`): for symmetric $V$ with simple spectrum and
orthonormal eigenbasis $v$, $\dim L_0(V) = 2 \#\{k : (e_1, v_k) = 0\}$. -/
theorem finrank_invariantNullSubspace_eq_of_orthonormalEigenbasis [NeZero N]
    (V : SymMatrix N) (v : OrthonormalBasis (Fin N) ℝ (CoordSpace N)) (lam : Fin N → ℝ)
    (hlam : Function.Injective lam)
    (heig : ∀ k : Fin N,
      Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (v k) = lam k • v k) :
    Module.finrank ℝ (invariantNullSubspace (V : Matrix (Fin N) (Fin N) ℝ)) =
      2 * Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ = 0} := by
  have hsum : Module.finrank ℝ (mixingSubspace (V : Matrix (Fin N) (Fin N) ℝ)) +
      Module.finrank ℝ (invariantNullSubspace (V : Matrix (Fin N) (Fin N) ℝ)) = 2 * N := by
    rw [invariantNullSubspace_def, Submodule.finrank_add_finrank_orthogonal,
      finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hmix := finrank_mixingSubspace_eq_of_orthonormalEigenbasis V v lam hlam heig
  have hcompl := Fintype.card_subtype_compl (fun k : Fin N ↦ ⟪eVec 0, v k⟫_ℝ = 0)
  have hle : Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ = 0} ≤ N := by
    simpa using Fintype.card_subtype_le (fun k : Fin N ↦ ⟪eVec 0, v k⟫_ℝ = 0)
  rw [Fintype.card_fin] at hcompl
  have hadd : Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ ≠ 0} +
      Fintype.card {k : Fin N // ⟪eVec 0, v k⟫_ℝ = 0} = N := by
    change Fintype.card {k : Fin N // ¬ ⟪eVec 0, v k⟫_ℝ = 0} + _ = N
    rw [hcompl, Nat.sub_add_cancel hle]
  omega

private lemma toEuclideanLin_eigenvectorBasis (V : SymMatrix N) (k : Fin N) :
    Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (V.2.isHermitian.eigenvectorBasis k) =
      V.2.isHermitian.eigenvalues k • V.2.isHermitian.eigenvectorBasis k := by
  ext i; exact congrArg (· i) (V.2.isHermitian.mulVec_eigenvectorBasis k)

/-- Corollary of Lemma 14 (`main.tex:1598-1602`) for `eigenvectorBasis`. -/
theorem finrank_invariantNullSubspace_eq_eigenvectorBasis [NeZero N]
    (V : SymMatrix N) (hspec : Function.Injective V.2.isHermitian.eigenvalues) :
    Module.finrank ℝ (invariantNullSubspace (V : Matrix (Fin N) (Fin N) ℝ)) =
      2 * Fintype.card {k : Fin N // ⟪eVec 0, V.2.isHermitian.eigenvectorBasis k⟫_ℝ = 0} :=
  finrank_invariantNullSubspace_eq_of_orthonormalEigenbasis V
    V.2.isHermitian.eigenvectorBasis V.2.isHermitian.eigenvalues hspec
    (toEuclideanLin_eigenvectorBasis V)

private lemma mixingCoordSubspace_eq_top_of_mixingSubspace_eq_top [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (h : mixingSubspace V = ⊤) : mixingCoordSubspace V = ⊤ := by
  rw [eq_top_iff]; intro q _
  have hmem : mkPhase q 0 ∈ mixingSubspace V := by rw [h]; trivial
  rw [mem_mixingSubspace_iff, qPart_mkPhase] at hmem; exact hmem.1

/-- For $V \in \mathbf{V}^+$, every nonzero eigenvector $u$ of $V$ satisfies $(e_1, u) \ne 0$. -/
theorem inner_eVec_zero_ne_zero_of_eigenvector_of_mem_Vplus [NeZero N]
    {V : SymMatrix N} (hV : V ∈ Vplus N) {u : CoordSpace N} (hu : u ≠ 0) {μ : ℝ}
    (heig : Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) u = μ • u) :
    ⟪eVec 0, u⟫_ℝ ≠ 0 := by
  intro h0; rw [mem_Vplus_iff] at hV
  have hpow_inner : ∀ k : ℕ, ⟪u, Matrix.toEuclideanLin ((V : Matrix (Fin N) (Fin N) ℝ) ^ k)
      (eVec 0)⟫_ℝ = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_comm]
      exact h0
    | succ k ih =>
      rw [pow_succ', toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, V.2.isHermitian.eq, heig,
        inner_smul_left, RCLike.conj_to_real, ih, mul_zero]
  have hu_ortho : u ∈ (mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ))ᗮ := by
    rw [Submodule.mem_orthogonal, mixingCoordSubspace_def]
    exact fun _ hx ↦ span_range_inner_eq_zero u _ hpow_inner hx
  rw [mixingCoordSubspace_eq_top_of_mixingSubspace_eq_top hV.2,
    Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu_ortho
  exact hu hu_ortho

/-- For $V \in \mathbf{V}^+$, every spectral basis vector satisfies $(e_1, v_k) \ne 0$. -/
theorem eigenvectorBasis_inner_eVec_zero_ne_zero_of_mem_Vplus [NeZero N]
    {V : SymMatrix N} (hV : V ∈ Vplus N) (k : Fin N) :
    ⟪eVec 0, V.2.isHermitian.eigenvectorBasis k⟫_ℝ ≠ 0 :=
  inner_eVec_zero_ne_zero_of_eigenvector_of_mem_Vplus hV
    (V.2.isHermitian.eigenvectorBasis.orthonormal.ne_zero k) (toEuclideanLin_eigenvectorBasis V k)

/-- For $V \in \mathbf{V}^+$, the spectrum of $V$ is simple (`eigenvalues` is injective). -/
theorem injective_eigenvalues_of_mem_Vplus [NeZero N] {V : SymMatrix N} (hV : V ∈ Vplus N) :
    Function.Injective V.2.isHermitian.eigenvalues := by
  intro i j hij; by_contra hne
  let b := V.2.isHermitian.eigenvectorBasis; let lam := V.2.isHermitian.eigenvalues
  let u : CoordSpace N := ⟪eVec 0, b j⟫_ℝ • b i - ⟪eVec 0, b i⟫_ℝ • b j
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hbi := congrArg (fun x ↦ ⟪b i, x⟫_ℝ) hu0
    dsimp only [u] at hbi
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_zero_right,
      orthonormal_iff_ite.mp b.orthonormal i i, orthonormal_iff_ite.mp b.orthonormal i j] at hbi
    simp only [↓reduceIte, hne, mul_one, mul_zero, sub_zero] at hbi
    exact eigenvectorBasis_inner_eVec_zero_ne_zero_of_mem_Vplus hV j hbi
  have heig : Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) u = lam i • u := by
    dsimp only [u]
    rw [map_sub, map_smul, map_smul, toEuclideanLin_eigenvectorBasis V i,
      toEuclideanLin_eigenvectorBasis V j, ← hij, smul_comm _ (lam i), smul_comm _ (lam i),
      ← smul_sub]
  have hinner0 : ⟪eVec 0, u⟫_ℝ = 0 := by
    dsimp only [u]; rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
  exact inner_eVec_zero_ne_zero_of_eigenvector_of_mem_Vplus hV hu_ne heig hinner0

/-- Sufficient condition for $V \in \mathbf{V}^+$ via an orthonormal eigenbasis. -/
theorem mem_Vplus_of_orthonormalEigenbasis [NeZero N] {V : SymMatrix N}
    (hpos : V ∈ posDefSet N) (v : OrthonormalBasis (Fin N) ℝ (CoordSpace N)) (lam : Fin N → ℝ)
    (hlam : Function.Injective lam)
    (heig : ∀ k : Fin N,
      Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (v k) = lam k • v k)
    (hnon0 : ∀ k : Fin N, ⟪eVec 0, v k⟫_ℝ ≠ 0) : V ∈ Vplus N := by
  rw [mem_Vplus_iff]; refine ⟨hpos, ?_⟩
  have hcoord : mixingCoordSubspace (V : Matrix (Fin N) (Fin N) ℝ) = ⊤ := by
    rw [mixingCoordSubspace_eq_span_of_orthonormalEigenbasis V v lam hlam heig,
      show (v '' {k : Fin N | ⟪eVec 0, v k⟫_ℝ ≠ 0}) = Set.range v by ext x; simp [hnon0]]
    exact v.toBasis.span_eq
  ext ψ; simp only [mem_mixingSubspace_iff, hcoord, Submodule.mem_top, and_self]

/-- Complete spectral characterization of $\mathbf{V}^+$. -/
theorem mem_Vplus_iff_eigenvalues_injective_and_eigenvectorBasis [NeZero N] (V : SymMatrix N) :
    V ∈ Vplus N ↔ V ∈ posDefSet N ∧ Function.Injective V.2.isHermitian.eigenvalues ∧
      ∀ k : Fin N, ⟪eVec 0, V.2.isHermitian.eigenvectorBasis k⟫_ℝ ≠ 0 :=
  ⟨fun hV ↦ ⟨((mem_Vplus_iff V).mp hV).1, injective_eigenvalues_of_mem_Vplus hV,
      eigenvectorBasis_inner_eVec_zero_ne_zero_of_mem_Vplus hV⟩,
    fun ⟨hpos, hlam, hnon0⟩ ↦ mem_Vplus_of_orthonormalEigenbasis hpos
      V.2.isHermitian.eigenvectorBasis V.2.isHermitian.eigenvalues hlam
      (toEuclideanLin_eigenvectorBasis V) hnon0⟩

end SimpleSpectrumDimension

section VSetsTopology

variable {N : ℕ}

/-- The $N \times N$ Krylov matrix $[e_1, A e_1, \dots, A^{N-1} e_1]$. -/
def krylovMatrix [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0) i

lemma krylovMatrix_def [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) :
    krylovMatrix A =
      Matrix.of fun i j : Fin N ↦ Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0) i := by rfl

@[simp] lemma krylovMatrix_apply [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    krylovMatrix A i j = Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0) i := by rfl

private lemma mixingCoordSubspace_eq_span_fin [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) :
    mixingCoordSubspace A =
      Submodule.span ℝ (Set.range fun j : Fin N ↦
        Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0)) := by
  apply le_antisymm
  · rw [mixingCoordSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [Matrix.pow_eq_aeval_mod_charpoly A k, Polynomial.aeval_eq_sum_range, _root_.map_sum,
      LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hcoeff : (Polynomial.X ^ k %ₘ A.charpoly).coeff m = 0
    · rw [hcoeff, zero_smul, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        LinearMap.smul_apply]
      have hchar : A.charpoly.natDegree = N := by simp
      have hdeg : (Polynomial.X ^ k %ₘ A.charpoly).natDegree < A.charpoly.natDegree :=
        Polynomial.natDegree_modByMonic_lt _ (Matrix.charpoly_monic A)
          fun h1 ↦ NeZero.ne N (by simpa using congrArg Polynomial.natDegree h1)
      have hm_lt : m < N :=
        lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hcoeff) (hdeg.trans_eq hchar)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm_lt⟩, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩; rw [mixingCoordSubspace_def]; exact Submodule.subset_span ⟨(j : ℕ), rfl⟩

/-- $L_-(A) = L$ iff $\det [e_1, A e_1, \dots, A^{N-1} e_1] \ne 0$. -/
theorem mixingSubspace_eq_top_iff_det_krylovMatrix_ne_zero [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℝ) : mixingSubspace A = ⊤ ↔ (krylovMatrix A).det ≠ 0 := by
  have htop : mixingSubspace A = ⊤ ↔ mixingCoordSubspace A = ⊤ :=
    ⟨mixingCoordSubspace_eq_top_of_mixingSubspace_eq_top,
      fun h ↦ by ext ψ; simp only [mem_mixingSubspace_iff, h, Submodule.mem_top, and_self]⟩
  rw [htop, mixingCoordSubspace_eq_span_fin]
  constructor
  · intro hspan
    have hsurj : Function.Surjective (Matrix.mulVecLin (krylovMatrix A)) := fun x ↦ by
      have hx : WithLp.toLp 2 x ∈ Submodule.span ℝ
          (Set.range fun j : Fin N ↦ Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0)) := by
        rw [hspan]; trivial
      rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx with ⟨c, hc⟩
      refine ⟨c, ?_⟩; ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (· i) hc
    intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
    exact hv_ne ((LinearMap.injective_iff_surjective.mpr hsurj) (by simpa using hv0))
  · intro hdet
    let e : (Fin N → ℝ) ≃ₗ[ℝ] CoordSpace N := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
    have hli : LinearIndependent ℝ
        (fun j : Fin N ↦ Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0)) := by
      have hcomp : (fun j : Fin N ↦ Matrix.toEuclideanLin (A ^ (j : ℕ)) (eVec 0)) =
          e ∘ (krylovMatrix A).col := by funext j; ext i; rfl
      rw [hcomp]
      exact (Matrix.linearIndependent_cols_of_det_ne_zero hdet).map' e.toLinearMap e.ker
    exact hli.span_eq_top_of_card_eq_finrank (by simp)

private lemma continuous_symMatrix_val :
    Continuous (fun V : SymMatrix N ↦ (V : Matrix (Fin N) (Fin N) ℝ)) :=
  continuous_matrix selfAdjoint.continuous_coe_apply

private lemma continuous_krylovMatrix [NeZero N] :
    Continuous (fun V : SymMatrix N ↦ krylovMatrix (V : Matrix (Fin N) (Fin N) ℝ)) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun V : SymMatrix N ↦
    ∑ k : Fin N, ((V : Matrix (Fin N) (Fin N) ℝ) ^ (j : ℕ)) i k * (eVec 0) k
  exact continuous_finsetSum _ fun k _ ↦
    (((continuous_pow (j : ℕ)).comp continuous_symMatrix_val).matrix_elem i k).mul
      continuous_const

/-- Lemma 1 (`main.tex:209-215`, openness): $\mathbf{V}^+$ is open in
`SymMatrix N`. -/
theorem isOpen_Vplus [NeZero N] : IsOpen (Vplus N) := by
  have heq : Vplus N = posDefSet N ∩
      {V : SymMatrix N | (krylovMatrix (V : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0} := by
    ext V; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Vplus_iff,
      mixingSubspace_eq_top_iff_det_krylovMatrix_ne_zero]
  have hpos_open : IsOpen (posDefSet N) := by
    rw [show posDefSet N = {A : SymMatrix N | (A : Matrix (Fin N) (Fin N) ℝ).PosDef} from
      Set.ext fun A ↦ mem_posDefSet_iff A]
    exact TauCeti.isOpen_posDefMatrix N
  rw [heq]
  exact hpos_open.inter (isOpen_compl_singleton.preimage continuous_krylovMatrix.matrix_det)

/-- Lemma 1 (`main.tex:209-215`, openness in $\mathbf{V}$):
$\mathbf{V}^+$ is open in `posDefSet N`. -/
theorem isOpen_Vplus_in_posDefSet [NeZero N] : IsOpen {V : posDefSet N | V.1 ∈ Vplus N} :=
  isOpen_Vplus.preimage continuous_subtype_val

/-- Lemma 1 (`main.tex:209-215`, openness in coordinates): image of
$\mathbf{V}^+$ under `TauCeti.symmetricCoordinates N` is open in $\mathbb{R}^{N(N+1)/2}$. -/
theorem isOpen_symmetricCoordinates_image_Vplus [NeZero N] :
    IsOpen (TauCeti.symmetricCoordinates N '' Vplus N) :=
  (TauCeti.symmetricCoordinates N).toHomeomorph.isOpen_image.mpr isOpen_Vplus

private lemma continuous_symMatrix_of_entries {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin N) (Fin N) ℝ} (hf_herm : ∀ a, (f a).IsHermitian)
    (hf_cont : ∀ i j : Fin N, Continuous fun a ↦ f a i j) :
    Continuous (fun a ↦ (⟨f a, hf_herm a⟩ : SymMatrix N)) := by
  rw [← (TauCeti.symmetricCoordinates N).toHomeomorph.comp_continuous_iff, continuous_pi_iff]
  intro ij; simpa only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph,
    TauCeti.symmetricCoordinates_apply] using hf_cont ij.1.1 ij.1.2

private lemma vecMul_injective_of_mem_unitaryGroup {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℝ) : Function.Injective Q.vecMul := by
  intro x y hxy; have hmul : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hQ
  calc x = x ᵥ* (1 : Matrix (Fin N) (Fin N) ℝ) := (Matrix.vecMul_one x).symm
    _ = (x ᵥ* Q) ᵥ* Qᴴ := by rw [← hmul, Matrix.vecMul_vecMul]
    _ = (y ᵥ* Q) ᵥ* Qᴴ := congrArg (· ᵥ* Qᴴ) hxy
    _ = y := by rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]

private lemma matrix_mul_diagonal_mul_conjTranspose_isHermitian (Q : Matrix (Fin N) (Fin N) ℝ)
    (d : Fin N → ℝ) : (Q * Matrix.diagonal d * Qᴴ).IsHermitian := by
  change (Q * Matrix.diagonal d * Qᴴ)ᴴ = Q * Matrix.diagonal d * Qᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; simp

private def symConjugate (Q : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) : SymMatrix N :=
  ⟨Q * Matrix.diagonal d * Qᴴ, matrix_mul_diagonal_mul_conjTranspose_isHermitian Q d⟩

private lemma unitary_basis_eigenvector {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℝ) (d : Fin N → ℝ) (k : Fin N) :
    let v : OrthonormalBasis (Fin N) ℝ (CoordSpace N) :=
      (EuclideanSpace.basisFun (Fin N) ℝ).map
        (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩)
    Matrix.toEuclideanLin (Q * Matrix.diagonal d * Qᴴ) (v k) = d k • v k := by
  intro v
  have hcol : (v k).ofLp = Q *ᵥ Pi.single k 1 := by
    have h2 : Q.col k = Q *ᵥ Pi.single k 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    rw [← h2]; simp [v, OrthonormalBasis.map_apply]
  have hQH : Qᴴ *ᵥ (Q *ᵥ Pi.single k 1) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff').mp hQ, Matrix.one_mulVec]
  have hDmul : Matrix.diagonal d *ᵥ Pi.single k 1 = d k • Pi.single k 1 := by
    ext j; by_cases hj : j = k <;> simp [Matrix.mulVec, dotProduct, hj, Pi.single_apply]
  ext i; change ((Q * Matrix.diagonal d * Qᴴ) *ᵥ (v k).ofLp) i = (d k • v k).ofLp i
  have hMeig : (Q * Matrix.diagonal d * Qᴴ) *ᵥ (Q *ᵥ Pi.single k 1) =
      d k • (Q *ᵥ Pi.single k 1) := by
    rw [← Matrix.mulVec_mulVec, hQH, ← Matrix.mulVec_mulVec, hDmul, Matrix.mulVec_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, hcol]; exact congrArg (· i) hMeig

private lemma unitary_conj_diagonal_eigenvalues_eq (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℝ) (d : Fin N → ℝ) (hd : Function.Injective d) :
    ∃ σ : Equiv.Perm (Fin N), (symConjugate Q d).2.isHermitian.eigenvalues = d ∘ σ := by
  have hM := (symConjugate Q d).2.isHermitian
  have hchar : (Q * Matrix.diagonal d * Qᴴ).charpoly = (Matrix.diagonal d).charpoly := by
    have hmul : Qᴴ * Q = 1 := (Matrix.mem_unitaryGroup_iff').mp hQ
    calc (Q * Matrix.diagonal d * Qᴴ).charpoly
        = (Q * (Matrix.diagonal d * Qᴴ)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((Matrix.diagonal d * Qᴴ) * Q).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal d).charpoly := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  change (symConjugate Q d : Matrix (Fin N) (Fin N) ℝ).charpoly = _ at hchar
  rw [hM.charpoly_eq, Matrix.charpoly_diagonal] at hchar
  have hroots : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    simpa [Polynomial.roots_prod_X_sub_C_map] using congrArg Polynomial.roots hchar
  have hinj_ev : Function.Injective hM.eigenvalues := by
    have hnodup : (Multiset.map hM.eigenvalues Finset.univ.val).Nodup := by
      rw [hroots]; exact Finset.univ.nodup.map hd
    exact fun i j hij ↦ Finset.nodup_map_iff_injOn.mp hnodup
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hbij : ∀ i : Fin N, ∃ j : Fin N, hM.eigenvalues i = d j := fun i ↦ by
    have hi := Multiset.mem_map_of_mem hM.eigenvalues (Finset.mem_val.mpr (Finset.mem_univ i))
    rw [hroots, Multiset.mem_map] at hi; rcases hi with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
  choose σ hσ using hbij
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h12 ↦ hinj_ev (by rw [hσ i₁, hσ i₂, h12])
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩),
    funext hσ⟩

private lemma matrix_exp_mem_unitary (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : K ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    NormedSpace.exp K ∈ Matrix.unitaryGroup (Fin N) ℝ := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := TauCeti.normedAlgebraRatOfReal
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hK

private lemma continuous_matrix_exp_smul (K : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • K)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := TauCeti.normedAlgebraRatOfReal
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma tendsto_slope_matrix_exp_smul_vec (K : Matrix (Fin N) (Fin N) ℝ)
    (c : Fin N → ℝ) (k : Fin N) :
    Tendsto (slope (fun t : ℝ ↦ (NormedSpace.exp (t • K) *ᵥ c) k) 0) (𝓝[≠] 0)
      (𝓝 ((K *ᵥ c) k)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) K (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (A *ᵥ c) k, map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec],
        map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  exact hasDerivAt_iff_tendsto_slope.mp (L.hasFDerivAt.comp_hasDerivAt 0 hexp)

/-- Lemma 1 (`main.tex:209-215`, density of $\mathbf{V}^+$ in $\mathbf{V}$):
every positive-definite symmetric matrix lies in the closure of $\mathbf{V}^+$. -/
theorem posDefSet_subset_closure_Vplus [NeZero N] : posDefSet N ⊆ closure (Vplus N) := by
  intro V hV; rw [mem_posDefSet_iff] at hV
  let b0 := V.2.isHermitian.eigenvectorBasis; let lam := V.2.isHermitian.eigenvalues
  let U0 : Matrix (Fin N) (Fin N) ℝ := (V.2.isHermitian.eigenvectorUnitary : Matrix _ _ _)
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin N) ℝ := V.2.isHermitian.eigenvectorUnitary.2
  have hk0 : ∃ k₀ : Fin N, ⟪eVec 0, b0 k₀⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall
    have he0 : (eVec 0 : CoordSpace N) = 0 := by
      rw [← b0.sum_repr' (eVec 0)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_comm, hall k, zero_smul]
    exact absurd (norm_eVec (0 : Fin N)) (by simp [he0])
  rcases hk0 with ⟨k₀, hk₀⟩
  let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    (if i = k₀ ∧ j ≠ k₀ then (1 : ℝ) else 0) - (if j = k₀ ∧ i ≠ k₀ then 1 else 0)
  have hK_skew : K ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℝ) := by
    rw [skewAdjoint.mem_iff]; ext i j; change K j i = -K i j; simp only [K, Matrix.of_apply]; ring
  let Q : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ U0 * NormedSpace.exp (t • K)
  have hQ_mem : ∀ t : ℝ, Q t ∈ Matrix.unitaryGroup (Fin N) ℝ := fun t ↦ by
    refine Submonoid.mul_mem _ hU0 (matrix_exp_mem_unitary (t • K) ?_)
    rw [skewAdjoint.mem_iff] at hK_skew ⊢; rw [star_smul, star_trivial, hK_skew, smul_neg]
  let d : ℝ → Fin N → ℝ := fun t k ↦ lam k + t * (k : ℝ)
  let γ : ℝ → SymMatrix N := fun t ↦ symConjugate (Q t) (d t)
  have hγ_cont : Continuous γ := by
    have hQ_cont : Continuous Q := continuous_const.matrix_mul (continuous_matrix_exp_smul K)
    have hD_cont : Continuous (fun t ↦ Matrix.diagonal (d t)) := Continuous.matrix_diagonal
      (continuous_pi fun _ ↦ continuous_const.add (continuous_id.mul continuous_const))
    exact continuous_symMatrix_of_entries
      (fun t ↦ matrix_mul_diagonal_mul_conjTranspose_isHermitian (Q t) (d t))
      (fun i j ↦ ((hQ_cont.matrix_mul hD_cont).matrix_mul
        hQ_cont.matrix_conjTranspose).matrix_elem i j)
  have hγ_zero : γ 0 = V := by
    ext i j
    have hspec := V.2.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] at hspec
    change (Q 0 * Matrix.diagonal (d 0) * (Q 0)ᴴ) i j = (V : Matrix (Fin N) (Fin N) ℝ) i j
    have hQ0 : Q 0 = U0 := by simp [Q]
    have hD0 : Matrix.diagonal (d 0) = Matrix.diagonal lam := by ext a b; simp [d]
    dsimp only [U0, lam] at hQ0 hD0 ⊢; rw [hQ0, hD0, ← hspec]
  have hd_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : Fin N, 0 < d t k :=
    Eventually.mono self_mem_nhdsWithin fun t ht k ↦
      add_pos_of_pos_of_nonneg (hV.eigenvalues_pos k) (mul_nonneg ht.le (Nat.cast_nonneg _))
  have hd_inj : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (d t) := by
    have hpair : ∀ i j : Fin N, i ≠ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), d t i ≠ d t j := fun i j hij ↦ by
      by_cases hlam_eq : lam i = lam j
      · exact Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
          have hcast : (i : ℝ) ≠ (j : ℝ) := fun h ↦ hij (Fin.ext (Nat.cast_injective h))
          simp only [d, hlam_eq]
          exact (add_right_injective (lam j)).ne ((mul_right_injective₀ ht.ne').ne hcast)
      · have hc : Continuous fun t : ℝ ↦ d t i - d t j :=
          (continuous_const.add (continuous_id.mul continuous_const)).sub
            (continuous_const.add (continuous_id.mul continuous_const))
        exact ((hc.continuousAt.eventually_ne (by simp [d, sub_ne_zero.mpr hlam_eq])).filter_mono
          nhdsWithin_le_nhds).mono fun _ h ↦ sub_ne_zero.mp h
    have hdiag : ∀ i j : Fin N, ∀ᶠ t in 𝓝[>] (0 : ℝ), d t i = d t j → i = j := fun i j ↦ by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ ↦ hij
      · exact (hpair i j hij).mono fun _ h h' ↦ absurd h' h
    exact (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hdiag i j).mono
      fun t ht i j h ↦ ht i j h
  let b : ℝ → OrthonormalBasis (Fin N) ℝ (CoordSpace N) := fun t ↦
    (EuclideanSpace.basisFun (Fin N) ℝ).map
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q t, hQ_mem t⟩)
  let c : Fin N → ℝ := U0ᵀ *ᵥ (eVec 0).ofLp
  have hc_k0 : c k₀ ≠ 0 := by
    have hcol : c k₀ = ⟪eVec 0, b0 k₀⟫_ℝ := by
      simp only [c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply,
        RCLike.inner_apply, starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U0, b0]; rw [V.2.isHermitian.eigenvectorUnitary_apply, mul_comm]
    rwa [hcol]
  have hinner_eq : ∀ t k, ⟪eVec 0, b t k⟫_ℝ = (NormedSpace.exp (t • (-K)) *ᵥ c) k := fun t k ↦ by
    have hbt : (b t k).ofLp = (Q t).col k := by simp [b, OrthonormalBasis.map_apply]
    have hinner : ⟪eVec 0, b t k⟫_ℝ = ((Q t)ᵀ *ᵥ (eVec 0).ofLp) k := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (b t k) i = Q t i k from congrArg (· i) hbt, mul_comm]
    have hKT : Kᵀ = -K := by
      simpa [Matrix.star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hK_skew
    have hQT : (Q t)ᵀ = NormedSpace.exp (t • (-K)) * U0ᵀ := by
      rw [show Q t = U0 * NormedSpace.exp (t • K) from rfl, Matrix.transpose_mul,
        ← Matrix.exp_transpose, Matrix.transpose_smul, hKT]
    rw [hinner, hQT, Matrix.mulVec_mulVec]
  have hb_ne0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : Fin N, ⟪eVec 0, b t k⟫_ℝ ≠ 0 := by
    refine eventually_all.mpr fun k ↦ ?_
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (NormedSpace.exp (t • (-K)) *ᵥ c) k ≠ 0 := by
      have hf0 : (NormedSpace.exp ((0 : ℝ) • (-K)) *ᵥ c) k = c k := by simp
      by_cases hck : c k = 0
      · have hkne : k ≠ k₀ := fun h ↦ hc_k0 (h ▸ hck)
        have hderiv_val : ((-K) *ᵥ c) k = c k₀ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, K, Matrix.of_apply]
          rw [Finset.sum_eq_single k₀]
          · simp [hkne]
          · intro j _ hj; simp [hj, hkne]
          · intro hk0'; exact absurd (Finset.mem_univ k₀) hk0'
        have htend := tendsto_slope_matrix_exp_smul_vec (-K) c k
        rw [hderiv_val] at htend
        exact (((htend.eventually_ne hc_k0).and self_mem_nhdsWithin).mono
          fun t ⟨hs, _⟩ hft ↦ hs (by
            rw [slope_def_field, hft, hf0, hck, sub_zero, zero_div])).filter_mono
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      · have hcont : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • (-K)) *ᵥ c) k := by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun j _ ↦
            ((continuous_matrix_exp_smul (-K)).matrix_elem k j).mul continuous_const
        exact (hcont.continuousAt.eventually_ne (by rwa [hf0])).filter_mono nhdsWithin_le_nhds
    exact hev.mono fun t ht ↦ by rwa [hinner_eq]
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 V) := by
    rw [← hγ_zero]; exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  refine (hd_pos.and (hd_inj.and hb_ne0)).mono fun t ⟨hpos, hinj, hne0⟩ ↦ ?_
  have hposDef : γ t ∈ posDefSet N := by
    rw [mem_posDefSet_iff]
    exact (Matrix.PosDef.diagonal hpos).mul_mul_conjTranspose_same
      (vecMul_injective_of_mem_unitaryGroup (hQ_mem t))
  exact mem_Vplus_of_orthonormalEigenbasis hposDef (b t) (d t) hinj
    (unitary_basis_eigenvector (hQ_mem t) (d t)) hne0

/-- Lemma 1 (`main.tex:209-215`): $\mathbf{V}^+$ is dense in $\mathbf{V}$. -/
theorem dense_Vplus_in_posDefSet [NeZero N] : Dense {V : posDefSet N | V.1 ∈ Vplus N} := by
  rw [Subtype.dense_iff]
  have himg : ((↑) : posDefSet N → SymMatrix N) '' {V : posDefSet N | V.1 ∈ Vplus N} =
      Vplus N := by
    ext V; exact ⟨fun ⟨⟨_, _⟩, h, rfl⟩ ↦ h, fun h ↦ ⟨⟨V, ((mem_Vplus_iff V).mp h).1⟩, h, rfl⟩⟩
  rw [himg]; exact posDefSet_subset_closure_Vplus

private lemma exists_linearIndependent_rat_mem_Ioo :
    ∀ (n : ℕ) (c r : Fin n → ℝ), (∀ k, 0 < r k) →
      ∃ x : Fin n → ℝ, (∀ k, x k ∈ Set.Ioo (c k - r k) (c k + r k)) ∧ LinearIndependent ℚ x
  | 0, _, _, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, linearIndependent_empty_type⟩
  | n + 1, c, r, hr => by
    rcases exists_linearIndependent_rat_mem_Ioo n (Fin.init c) (Fin.init r)
      (fun k ↦ hr k.castSucc) with ⟨x', hx'_Ioo, hx'_li⟩
    let S : Set ℝ := Set.range fun q : Fin n → ℚ ↦ ∑ i : Fin n, (q i : ℝ) * x' i
    have hIoo_uncount : ¬ (Set.Ioo (c (Fin.last n) - r (Fin.last n))
        (c (Fin.last n) + r (Fin.last n))).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff]; linarith [hr (Fin.last n)]
    rcases Set.not_subset.mp (fun hsub ↦ hIoo_uncount ((Set.countable_range _).mono hsub) :
        ¬ Set.Ioo (c (Fin.last n) - r (Fin.last n)) (c (Fin.last n) + r (Fin.last n)) ⊆ S) with
      ⟨y, hy_Ioo, hy_not⟩
    refine ⟨Fin.snoc x' y, fun k ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hy_Ioo)
      (fun i ↦ by simpa [Fin.snoc_castSucc, Fin.init] using hx'_Ioo i) k, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro q hq; rw [Fin.sum_univ_castSucc] at hq
    have hqlast : q (Fin.last n) = 0 := by
      by_contra hq0
      refine hy_not ⟨fun i ↦ -(q i.castSucc / q (Fin.last n)), ?_⟩
      have hq' : (q (Fin.last n) : ℝ) * y = -(∑ i : Fin n, (q i.castSucc : ℝ) * x' i) := by
        have h1 : (∑ i : Fin n, (q i.castSucc : ℝ) * x' i) + (q (Fin.last n) : ℝ) * y = 0 := by
          simpa [Fin.snoc_castSucc, Fin.snoc_last, Rat.smul_def] using hq
        linarith
      calc ∑ i : Fin n, ((-(q i.castSucc / q (Fin.last n)) : ℚ) : ℝ) * x' i
          = (q (Fin.last n) : ℝ)⁻¹ * (-(∑ i : Fin n, (q i.castSucc : ℝ) * x' i)) := by
            push_cast; rw [← Finset.sum_neg_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = y := by rw [← hq', inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hq0)]
    exact Fin.lastCases hqlast ((Fintype.linearIndependent_iff.mp hx'_li) _ (by
      simpa [Fin.snoc_castSucc, Fin.snoc_last, hqlast] using hq))

private lemma exists_Vplus_with_eigenvalues_near [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ : Fin N → ℝ, (∀ k, |μ k - V.2.isHermitian.eigenvalues k| < δ) →
      let W := symConjugate (V.2.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) μ
      W ∈ Vplus N ∧ W ∈ Metric.ball V ε := by
  let U0 : Matrix (Fin N) (Fin N) ℝ := (V.2.isHermitian.eigenvectorUnitary : Matrix _ _ _)
  let lam := V.2.isHermitian.eigenvalues
  have hmat_cont : Continuous (fun μ : Fin N → ℝ ↦ symConjugate U0 μ) :=
    continuous_symMatrix_of_entries
      (fun μ ↦ matrix_mul_diagonal_mul_conjTranspose_isHermitian U0 μ)
      fun i j ↦ ((continuous_const.matrix_mul
        (Continuous.matrix_diagonal continuous_id)).matrix_mul continuous_const).matrix_elem i j
  have hmat_lam : symConjugate U0 lam = V := by
    ext i j
    have hst := V.2.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] at hst
    exact congrArg (· i j) hst.symm
  have hopen := (isOpen_Vplus.inter (Metric.isOpen_ball (x := V) (ε := ε))).preimage hmat_cont
  have hmem : lam ∈ (fun μ ↦ symConjugate U0 μ) ⁻¹' (Vplus N ∩ Metric.ball V ε) := by
    rw [Set.mem_preimage, hmat_lam]; exact ⟨hV, Metric.mem_ball_self hε⟩
  rcases Metric.isOpen_iff.mp hopen lam hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun μ hμ ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  exact fun k ↦ by simpa [Real.dist_eq] using hμ k

private lemma dense_subtype_Vplus [NeZero N] {S : Set (SymMatrix N)}
    (h : Vplus N ⊆ closure (Vplus N ∩ S)) : Dense {V : Vplus N | V.1 ∈ S} := by
  rw [Subtype.dense_iff]
  have himg : ((↑) : Vplus N → SymMatrix N) '' {V : Vplus N | V.1 ∈ S} = Vplus N ∩ S := by
    ext V; exact ⟨fun ⟨⟨_, _⟩, hS, rfl⟩ ↦ ⟨‹_›, hS⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨V, h1⟩, h2, rfl⟩⟩
  rw [himg]; exact h

private lemma dense_subtype_posDefSet [NeZero N] {S : Set (SymMatrix N)}
    (h : posDefSet N ⊆ closure (Vplus N ∩ S)) : Dense {V : posDefSet N | V.1 ∈ Vplus N ∩ S} := by
  rw [Subtype.dense_iff]
  have himg : ((↑) : posDefSet N → SymMatrix N) ''
      {V : posDefSet N | V.1 ∈ Vplus N ∩ S} = Vplus N ∩ S := by
    ext V; exact ⟨fun ⟨⟨_, _⟩, hS, rfl⟩ ↦ hS,
      fun hS ↦ ⟨⟨V, ((mem_Vplus_iff V).mp hS.1).1⟩, hS, rfl⟩⟩
  rw [himg]; exact h

/-- Lemma 1 (`main.tex:209-215`): $\mathbf{V}^+ \cap \mathbf{V}_{ind}$ is dense
in $\mathbf{V}^+$. -/
theorem Vplus_subset_closure_Vplus_inter_Vind [NeZero N] :
    Vplus N ⊆ closure (Vplus N ∩ Vind N) := by
  intro V hV; rw [Metric.mem_closure_iff]; intro ε hε
  rcases exists_Vplus_with_eigenvalues_near hV ε hε with ⟨δ, hδ, hnear⟩
  rcases exists_linearIndependent_rat_mem_Ioo N V.2.isHermitian.eigenvalues
    (fun _ ↦ δ) (fun _ ↦ hδ) with ⟨μ, hμ_Ioo, hμ_li⟩
  obtain ⟨hW_plus, hW_ball⟩ := hnear μ fun k ↦
    abs_sub_lt_iff.mpr ⟨by linarith [(hμ_Ioo k).2], by linarith [(hμ_Ioo k).1]⟩
  let U0 : Matrix (Fin N) (Fin N) ℝ := (V.2.isHermitian.eigenvectorUnitary : Matrix _ _ _)
  rcases unitary_conj_diagonal_eigenvalues_eq U0 V.2.isHermitian.eigenvectorUnitary.2 μ
    hμ_li.injective with ⟨σ, hσ⟩
  refine ⟨symConjugate U0 μ, ⟨hW_plus, ?_⟩, ?_⟩
  · rw [mem_Vind_iff]
    exact ⟨(mem_posDefSet_iff _).mp ((mem_Vplus_iff _).mp hW_plus).1,
      by rw [hσ]; exact hμ_li.comp σ σ.injective⟩
  · rw [Metric.mem_ball, dist_comm] at hW_ball; exact hW_ball

/-- Lemma 1 (`main.tex:209-215`): $\mathbf{V}^+ \cap \mathbf{V}_{ind}$ is dense
in $\mathbf{V}$. -/
theorem posDefSet_subset_closure_Vplus_inter_Vind [NeZero N] :
    posDefSet N ⊆ closure (Vplus N ∩ Vind N) := fun _ hV ↦
  closure_minimal Vplus_subset_closure_Vplus_inter_Vind isClosed_closure
    (posDefSet_subset_closure_Vplus hV)

/-- Lemma 1 (`main.tex:209-215`): $\mathbf{V}^+ \cap \mathbf{V}_{ind}$ is dense
in $\mathbf{V}^+$ (subtype topology). -/
theorem dense_Vplus_inter_Vind_in_Vplus [NeZero N] : Dense {V : Vplus N | V.1 ∈ Vind N} :=
  dense_subtype_Vplus Vplus_subset_closure_Vplus_inter_Vind

/-- Lemma 1 (`main.tex:209-215`): $\mathbf{V}^+ \cap \mathbf{V}_{ind}$ is dense
in $\mathbf{V}$ (subtype topology). -/
theorem dense_Vplus_inter_Vind_in_posDefSet [NeZero N] :
    Dense {V : posDefSet N | V.1 ∈ Vplus N ∩ Vind N} :=
  dense_subtype_posDefSet posDefSet_subset_closure_Vplus_inter_Vind

/-- Repaired Lemma 1 (`main.tex:209-215`, under `VindSharp`):
$\mathbf{V}^+ \cap \mathbf{V}_{ind}'$ is dense in $\mathbf{V}^+$ (holds for all $N \ge 1$). -/
theorem Vplus_subset_closure_Vplus_inter_VindSharp [NeZero N] :
    Vplus N ⊆ closure (Vplus N ∩ VindSharp N) := by
  intro V hV; rw [Metric.mem_closure_iff]; intro ε hε
  rcases exists_Vplus_with_eigenvalues_near hV ε hε with ⟨δ, hδ, hnear⟩
  let lam := V.2.isHermitian.eigenvalues
  have hV_pos := (mem_posDefSet_iff V).mp ((mem_Vplus_iff V).mp hV).1
  let ω₀ : Fin N → ℝ := fun k ↦ Real.sqrt (lam k)
  have hrad : ∀ k : Fin N, ∃ r > 0, r ≤ ω₀ k ∧
      ∀ y : ℝ, |y - ω₀ k| < r → |y ^ 2 - lam k| < δ := fun k ↦ by
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ 2) (ω₀ k) := (continuous_pow 2).continuousAt
    have hsq : (ω₀ k) ^ 2 = lam k := Real.sq_sqrt (hV_pos.eigenvalues_pos k).le
    rcases Metric.continuousAt_iff.mp hcont δ hδ with ⟨r₁, hr₁, hr₁_bound⟩
    refine ⟨min r₁ (ω₀ k), lt_min hr₁ (Real.sqrt_pos.mpr (hV_pos.eigenvalues_pos k)),
      min_le_right _ _, fun y hy ↦ ?_⟩
    simpa [Real.dist_eq, hsq] using
      hr₁_bound (by simpa [Real.dist_eq] using lt_of_lt_of_le hy (min_le_left _ _))
  choose rad hrad_pos hrad_le hrad_sq using hrad
  rcases exists_linearIndependent_rat_mem_Ioo N ω₀ rad hrad_pos with ⟨ω, hω_Ioo, hω_li⟩
  let μ : Fin N → ℝ := fun k ↦ (ω k) ^ 2
  have hω_pos : ∀ k, 0 < ω k := fun k ↦ by linarith [(hω_Ioo k).1, hrad_le k]
  obtain ⟨hW_plus, hW_ball⟩ := hnear μ fun k ↦
    hrad_sq k (ω k) (abs_sub_lt_iff.mpr ⟨by linarith [(hω_Ioo k).2], by linarith [(hω_Ioo k).1]⟩)
  let U0 : Matrix (Fin N) (Fin N) ℝ := (V.2.isHermitian.eigenvectorUnitary : Matrix _ _ _)
  have hμ_inj : Function.Injective μ := fun i j hij ↦
    hω_li.injective (by nlinarith [hω_pos i, hω_pos j, show (ω i) ^ 2 = (ω j) ^ 2 from hij])
  rcases unitary_conj_diagonal_eigenvalues_eq U0 V.2.isHermitian.eigenvectorUnitary.2 μ hμ_inj
    with ⟨σ, hσ⟩
  refine ⟨symConjugate U0 μ, ⟨hW_plus, ?_⟩, ?_⟩
  · rw [mem_VindSharp_iff]
    refine ⟨(mem_posDefSet_iff _).mp ((mem_Vplus_iff _).mp hW_plus).1, ?_⟩
    have hW_sqrt : (fun k : Fin N ↦ Real.sqrt ((symConjugate U0 μ).2.isHermitian.eigenvalues k)) =
        ω ∘ σ := by
      funext k; rw [congrFun hσ k]; exact Real.sqrt_sq (hω_pos (σ k)).le
    rw [hW_sqrt]; exact hω_li.comp σ σ.injective
  · rw [Metric.mem_ball, dist_comm] at hW_ball; exact hW_ball

/-- Repaired Lemma 1 (`main.tex:209-215`, under `VindSharp`):
$\mathbf{V}^+ \cap \mathbf{V}_{ind}'$ is dense in $\mathbf{V}$ (holds for all $N \ge 1$). -/
theorem posDefSet_subset_closure_Vplus_inter_VindSharp [NeZero N] :
    posDefSet N ⊆ closure (Vplus N ∩ VindSharp N) := fun _ hV ↦
  closure_minimal Vplus_subset_closure_Vplus_inter_VindSharp isClosed_closure
    (posDefSet_subset_closure_Vplus hV)

/-- Repaired Lemma 1 (`main.tex:209-215`, under `VindSharp`):
$\mathbf{V}^+ \cap \mathbf{V}_{ind}'$ is dense in $\mathbf{V}^+$ (subtype topology). -/
theorem dense_Vplus_inter_VindSharp_in_Vplus [NeZero N] :
    Dense {V : Vplus N | V.1 ∈ VindSharp N} :=
  dense_subtype_Vplus Vplus_subset_closure_Vplus_inter_VindSharp

/-- Repaired Lemma 1 (`main.tex:209-215`, under `VindSharp`):
$\mathbf{V}^+ \cap \mathbf{V}_{ind}'$ is dense in $\mathbf{V}$ (subtype topology). -/
theorem dense_Vplus_inter_VindSharp_in_posDefSet [NeZero N] :
    Dense {V : posDefSet N | V.1 ∈ Vplus N ∩ VindSharp N} :=
  dense_subtype_posDefSet posDefSet_subset_closure_Vplus_inter_VindSharp

end VSetsTopology

end

end Papers.arxiv_1503_04531
