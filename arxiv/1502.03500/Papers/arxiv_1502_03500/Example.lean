module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_03500.DelayedConsensus
public import Papers.arxiv_1502_03500.UndelayedConsensus

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Section V Benchmark System and Joint Intended-Domain Instantiation

This module formalizes the six-agent unstable linear benchmark system of Section V
(`arXiv:1502.03500v1`, Section V, lines 616–676), asymptotic convergence of the
event-dependent bounds $H_3(t_{k_i}), \epsilon(t_{k_i}), \tau(t_{k_i})$ as $t_{k_i} \to \infty$,
joint intended-domain instantiation of Theorem 1 (`theorem_1_consensus`) and Theorem 2
(`theorem_2_consensus_delay`), and a three-agent directed-path non-diagonalizable Laplacian
witness:

1. **Benchmark plant and Riccati LMI solution**: `exampleA` (unstable 2D matrix with trace $0.3$),
   `exampleB`, `example_isControllable`, `exampleP`, `example_isRiccatiLMISolution` (for
   $\alpha = 0.1$), and feedback gain `feedbackGain exampleB exampleP = [0.766425, -0.055297]`.
2. **Six-agent directed communication graph and exact Laplacian spectrum**: `exampleDigraph`
   matching the Section V adjacency matrix $\mathcal{A}$, `exampleDigraph_hasSpanningTree`
   (rooted at agent $0$, while agents $3$ and $4$ are sinks so the digraph is not strongly
   connected), `charpoly_complexLaplacian_exampleDigraph` proving
   $\det(\mu I_6 - \mathcal{L}) = \mu (\mu - 1) (\mu - 2)^2 (\mu^2 - 3\mu + 3)$, and
   `spectralMargin_exampleDigraph` proving $\mathrm{Re}(\lambda_2) = 1$.
3. **Asymptotic limits and joint Theorem 1 & Theorem 2 instantiation**:
   `tendsto_H₃_at_atTop`, `tendsto_ε_at_atTop`, and `tendsto_τ_del_at_atTop` proving
   $H_3(t_{k_i}) \to \|c B F\| H_2 / (\|A\| + \lambda)$ and convergence of $\epsilon(t_{k_i})$ and
   $\tau(t_{k_i})$ as $t_{k_i} \to \infty$, `example_joint_theorem_1_and_theorem_2` instantiating
   all hypotheses of both `theorem_1_consensus` and `theorem_2_consensus_delay` jointly on the
   Section V six-agent system, and `directedPath3` exhibiting a non-diagonalizable Laplacian.

## Main declarations

- `Papers.arxiv_1502_03500.exampleA`, `Papers.arxiv_1502_03500.exampleB`,
  `Papers.arxiv_1502_03500.exampleP`, `Papers.arxiv_1502_03500.exampleDigraph`
- `Papers.arxiv_1502_03500.exampleA_trace_pos`,
  `Papers.arxiv_1502_03500.example_isControllable`,
  `Papers.arxiv_1502_03500.example_isRiccatiLMISolution`,
  `Papers.arxiv_1502_03500.exampleDigraph_hasSpanningTree`,
  `Papers.arxiv_1502_03500.charpoly_complexLaplacian_exampleDigraph`,
  `Papers.arxiv_1502_03500.spectralMargin_exampleDigraph`
- `Papers.arxiv_1502_03500.tendsto_H₃_at_atTop`,
  `Papers.arxiv_1502_03500.tendsto_ε_at_atTop`,
  `Papers.arxiv_1502_03500.tendsto_τ_del_at_atTop`,
  `Papers.arxiv_1502_03500.example_joint_theorem_1_and_theorem_2`,
  `Papers.arxiv_1502_03500.directedPath3`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section V, lines 616–676.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

/-! ### 1. Six-Agent Benchmark System Matrices and Riccati LMI Verification -/

section BenchmarkPlant

/-- Open-loop unstable $2 \times 2$ agent system matrix $A$ in Section V (`arXiv:1502.03500v1`,
line 618). -/
noncomputable def exampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(192 / 1000 : ℝ), -439 / 1000; 431 / 1000, 108 / 1000]

/-- Input matrix $B$ in Section V (`arXiv:1502.03500v1`, line 622). -/
noncomputable def exampleB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![(-145 / 100 : ℝ); 93 / 100]

/-- Symmetric positive definite Riccati LMI solution $P$ in Section V (`arXiv:1502.03500v1`,
line 629). -/
noncomputable def exampleP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(6174 / 10000 : ℝ), 1385 / 10000; 1385 / 10000, 2754 / 10000]

/-- The open-loop plant matrix `exampleA` has strictly positive trace `3 / 10 > 0`, confirming
open-loop instability. -/
theorem exampleA_trace_pos : 0 < Matrix.trace exampleA := by
  simp [exampleA, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- Kalman controllability of `(exampleA, exampleB)` (`Matrix.IsControllable exampleA exampleB`). -/
theorem example_isControllable : Matrix.IsControllable exampleA exampleB := by
  rw [Matrix.isControllable_def, eq_top_iff]
  intro x _
  let v₀ : Fin 2 → ℝ := (exampleA ^ 0 * exampleB) *ᵥ ![1]
  let v₁ : Fin 2 → ℝ := (exampleA ^ 1 * exampleB) *ᵥ ![1]
  have hv₀ : v₀ ∈ Matrix.reachableSubmodule exampleA exampleB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule exampleA exampleB 0 ![1]
  have hv₁ : v₁ ∈ Matrix.reachableSubmodule exampleA exampleB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule exampleA exampleB 1 ![1]
  have hv₀_0 : v₀ 0 = -145 / 100 := by simp [v₀, exampleB]
  have hv₀_1 : v₀ 1 = 93 / 100 := by simp [v₀, exampleB]
  have hv₁_0 : v₁ 0 = -68667 / 100000 := by
    simp [v₁, exampleA, exampleB]; norm_num
  have hv₁_1 : v₁ 1 = -52451 / 100000 := by
    simp [v₁, exampleA, exampleB]; norm_num
  let detK : ℝ := v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1
  have hdetK : detK ≠ 0 := by
    dsimp only [detK]; rw [hv₀_0, hv₀_1, hv₁_0, hv₁_1]; norm_num
  let c₀ : ℝ := (x 0 * v₁ 1 - v₁ 0 * x 1) / detK
  let c₁ : ℝ := (v₀ 0 * x 1 - x 0 * v₀ 1) / detK
  have hlin : c₀ • v₀ + c₁ • v₁ = x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁]
      field_simp [hdetK]
      dsimp only [detK]
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁]
      field_simp [hdetK]
      dsimp only [detK]
      ring
  rw [← hlin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ hv₀) (Submodule.smul_mem _ c₁ hv₁)

private lemma posDef_twoByTwo_of_symm (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : M 0 1 = M 1 0) (ha : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hsymm]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, hsymm]
    have hquad :
        (x 0 * M 0 0 * x 0 + x 0 * M 1 0 * x 1) + (x 1 * M 1 0 * x 0 + x 1 * M 1 1 * x 1) =
          M 0 0 * (x 0 + (M 1 0 / M 0 0) * x 1) ^ 2 +
            ((M 0 0 * M 1 1 - M 1 0 ^ 2) / M 0 0) * x 1 ^ 2 := by
      field_simp [ha.ne']
      ring
    rw [hquad]
    have hdet' : 0 < M 0 0 * M 1 1 - M 1 0 ^ 2 := by rwa [← hsymm]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      rw [hx1]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_pos ha (sq_pos_of_ne_zero hx0)
    · have h1 : 0 ≤ M 0 0 * (x 0 + (M 1 0 / M 0 0) * x 1) ^ 2 :=
        mul_nonneg ha.le (sq_nonneg _)
      have h2 : 0 < ((M 0 0 * M 1 1 - M 1 0 ^ 2) / M 0 0) * x 1 ^ 2 :=
        mul_pos (div_pos hdet' ha) (sq_pos_of_ne_zero hx1)
      linarith

/-- `exampleP` satisfies the Riccati LMI `IsRiccatiLMISolution exampleA exampleB (1 / 10) exampleP`
(`P > 0` and `P A + Aᵀ P - 2 P B Bᵀ P + 2 α P < 0` with `α = 0.1`). -/
theorem example_isRiccatiLMISolution :
    IsRiccatiLMISolution exampleA exampleB (1 / 10) exampleP := by
  rw [isRiccatiLMISolution_def]
  refine ⟨?_, ?_⟩
  · refine posDef_twoByTwo_of_symm exampleP ?_ ?_ ?_
    · norm_num [exampleP]
    · norm_num [exampleP]
    · norm_num [exampleP]
  · set Q := -(exampleP * exampleA + exampleAᵀ * exampleP -
      (2 : ℝ) • (exampleP * exampleB * exampleBᵀ * exampleP) + (2 * (1 / 10 : ℝ)) • exampleP)
    have hBT : exampleBᵀ = !![(-145 / 100 : ℝ), 93 / 100] := by
      ext i j
      fin_cases i; fin_cases j <;> simp [exampleB]
    refine posDef_twoByTwo_of_symm Q ?_ ?_ ?_
    · dsimp only [Q]
      rw [hBT]
      simp [exampleP, exampleA, exampleB, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · dsimp only [Q]
      rw [hBT]
      simp [exampleP, exampleA, exampleB, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · dsimp only [Q]
      rw [hBT]
      simp [exampleP, exampleA, exampleB, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

/-- Exact rational entries of the local feedback gain `feedbackGain exampleB exampleP = -Bᵀ P`. -/
theorem exampleF_entries :
    feedbackGain exampleB exampleP 0 0 = 766425 / 1000000 ∧
      feedbackGain exampleB exampleP 0 1 = -55297 / 1000000 := by
  constructor <;>
    · simp [feedbackGain_apply, exampleB, exampleP, Fin.sum_univ_two]
      norm_num

end BenchmarkPlant

/-! ### 2. Six-Agent Directed Communication Graph, Laplacian Spectrum, and Spectral Margin -/

section BenchmarkDigraph

/-- Six-agent directed communication graph $\mathcal{G}$ of Section V (`arXiv:1502.03500v1`,
Section V, lines 637–645), where `exampleDigraph.Adj j i` holds iff $\mathcal{A}_{ij} = 1$. -/
def exampleDigraph : Digraph (Fin 6) where
  Adj j i :=
    (j = 2 ∧ i = 0) ∨ (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 5 ∧ i = 2) ∨
      (j = 2 ∧ i = 3) ∨ (j = 1 ∧ i = 4) ∨ (j = 5 ∧ i = 4) ∨ (j = 1 ∧ i = 5)

/-- `exampleDigraph` has a directed spanning tree rooted at agent `0` (`0 → 1 → 2 → 3`, `1 → 4`,
`1 → 5`). -/
theorem exampleDigraph_hasSpanningTree : HasDirectedSpanningTree exampleDigraph := by
  refine ⟨0, fun j ↦ ?_⟩
  have h01 : exampleDigraph.Adj 0 1 := by simp [exampleDigraph]
  have h12 : exampleDigraph.Adj 1 2 := by simp [exampleDigraph]
  have h23 : exampleDigraph.Adj 2 3 := by simp [exampleDigraph]
  have h14 : exampleDigraph.Adj 1 4 := by simp [exampleDigraph]
  have h15 : exampleDigraph.Adj 1 5 := by simp [exampleDigraph]
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
  · exact (Relation.ReflTransGen.single h01).tail h14
  · exact (Relation.ReflTransGen.single h01).tail h15

private lemma complexLaplacian_exampleDigraph_entry (i j : Fin 6) :
    complexLaplacian exampleDigraph i j =
      (!![(1 : ℂ), 0, -1, 0, 0, 0;
          -1, 1, 0, 0, 0, 0;
          0, -1, 2, 0, 0, -1;
          0, 0, -1, 1, 0, 0;
          0, -1, 0, 0, 2, -1;
          0, -1, 0, 0, 0, 1]) i j := by
  rw [complexLaplacian_apply, laplacianMatrix_def, degreeMatrix_def]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, adjMatrix_def, Matrix.of_apply,
    neighborFinset_def]
  fin_cases i <;> fin_cases j <;>
    simp [-Finset.sum_boole, exampleDigraph, Finset.sum_filter, Fin.sum_univ_six] <;>
    norm_num

/-- Exact characteristic polynomial of `complexLaplacian exampleDigraph`:
`det (μ I₆ - 𝓛) = μ (μ - 1) (μ - 2)^2 (μ^2 - 3μ + 3)`. -/
theorem charpoly_complexLaplacian_exampleDigraph :
    (complexLaplacian exampleDigraph).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) ^ 2 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X + 3) := by
  set M : Matrix (Fin 6) (Fin 6) ℂ :=
    !![(1 : ℂ), 0, -1, 0, 0, 0;
       -1, 1, 0, 0, 0, 0;
       0, -1, 2, 0, 0, -1;
       0, 0, -1, 1, 0, 0;
       0, -1, 0, 0, 2, -1;
       0, -1, 0, 0, 0, 1]
  have hmat : complexLaplacian exampleDigraph = M := by
    ext i j; exact complexLaplacian_exampleDigraph_entry i j
  have h6 : M.charmatrix.det =
      (Polynomial.X - 1) *
        (M.charmatrix.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det := by
    rw [Matrix.det_succ_column _ 3, Fin.sum_univ_six]
    simp only [M, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    norm_num
  have h5 : (M.charmatrix.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det =
      (Polynomial.X - 2) *
        ((M.charmatrix.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).submatrix
          (Fin.succAbove 3) (Fin.succAbove 3)).det := by
    rw [Matrix.det_succ_column _ 3, Fin.sum_univ_five]
    simp only [M, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.submatrix_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    dsimp [Fin.succAbove]
    norm_num
    simp only [map_ofNat, true_or]
  have h4 : ((M.charmatrix.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).submatrix
      (Fin.succAbove 3) (Fin.succAbove 3)).det =
      Polynomial.X * (Polynomial.X - 2) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 3) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [M, Matrix.det_fin_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    dsimp [Fin.succAbove]
    norm_num
    simp only [map_ofNat]
    ring
  rw [hmat, Matrix.charpoly, h6, h5, h4]
  ring

/-- The minimum nonzero eigenvalue real part of `complexLaplacian exampleDigraph` is exactly `1`
(`spectralMargin exampleDigraph = 1`), since the eigenvalues are
`{0, 1, 2, 2, (3 ± i√3)/2}`. -/
theorem spectralMargin_exampleDigraph : spectralMargin exampleDigraph = 1 := by
  have h1_mem : (1 : ℝ) ∈ nonzeroEigenvalueReSet exampleDigraph := by
    rw [nonzeroEigenvalueReSet_def]
    refine ⟨(1 : ℂ), one_ne_zero, ?_, by simp⟩
    rw [Polynomial.IsRoot.def, charpoly_complexLaplacian_exampleDigraph]
    simp
  have h_le : spectralMargin exampleDigraph ≤ 1 := by
    rw [spectralMargin_def]
    refine csInf_le ⟨0, fun r hr ↦ ?_⟩ h1_mem
    obtain ⟨μ, hμ0, hroot, rfl⟩ := hr
    exact (re_pos_of_isRoot_charpoly hμ0 hroot).le
  have h_ge : 1 ≤ spectralMargin exampleDigraph := by
    rw [spectralMargin_def]
    refine le_csInf ⟨1, h1_mem⟩ fun r hr ↦ ?_
    obtain ⟨μ, hμ0, hroot, rfl⟩ := hr
    rw [Polynomial.IsRoot.def, charpoly_complexLaplacian_exampleDigraph] at hroot
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      mul_eq_zero, pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hroot
    rcases hroot with (((h0 | h1) | h2) | hquad)
    · exact absurd h0 hμ0
    · have hμ1 : μ = 1 := sub_eq_zero.mp h1
      simp [hμ1]
    · have hμ2 : μ = 2 := sub_eq_zero.mp h2.1
      simp [hμ2]
    · have hre : μ.re = 3 / 2 := by
        have hre_eq := congrArg Complex.re hquad
        have him_eq := congrArg Complex.im hquad
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
          Complex.zero_re, Complex.zero_im] at hre_eq him_eq
        by_cases him0 : μ.im = 0
        · rw [him0] at hre_eq
          nlinarith [sq_nonneg (μ.re - 3 / 2)]
        · have h3 : 2 * μ.re - 3 = 0 := by
            have : (2 * μ.re - 3) * μ.im = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_right him0
          linarith
      linarith
  linarith

end BenchmarkDigraph

/-! ### 3. Asymptotic Parameter Limits and Joint Instantiation of Theorems 1 and 2 -/

section AsymptoticsAndJointInstantiation

/-- Asymptotic convergence $H_3(t_{k_i}) \to \|c B F\| \frac{H_2}{\|A\| + \lambda}$ as
$t_{k_i} \to \infty$ (`arXiv:1502.03500v1`, Section V, line 649). -/
theorem tendsto_H₃_at_atTop {N n m : ℕ} {G : Digraph (Fin N)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {c β γ lam : ℝ}
    {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀) :
    Tendsto params.H₃_at atTop
      (𝓝 (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)))) := by
  have hneg : lam - lam_hat < 0 := sub_neg.mpr params.hlam_lt
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((lam - lam_hat) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  have h1 :
      Tendsto (fun t : ℝ ↦
        ‖c • (B * feedbackGain B P)‖ *
          (params.H₁ * Real.exp ((lam - lam_hat) * t) / (‖A‖ + lam_hat) +
            params.H₂ / (‖A‖ + lam))) atTop
        (𝓝 (‖c • (B * feedbackGain B P)‖ *
          (params.H₁ * 0 / (‖A‖ + lam_hat) + params.H₂ / (‖A‖ + lam)))) :=
    (((hexp.const_mul params.H₁).div_const (‖A‖ + lam_hat)).add_const
      (params.H₂ / (‖A‖ + lam))).const_mul _
  have hfn : (fun t ↦ ‖c • (B * feedbackGain B P)‖ *
      (params.H₁ * Real.exp ((lam - lam_hat) * t) / (‖A‖ + lam_hat) +
        params.H₂ / (‖A‖ + lam))) = params.H₃_at := by
    ext t; exact (params.H₃_at_def t).symm
  rw [hfn] at h1
  simpa only [mul_zero, zero_div, zero_add] using h1

/-- Asymptotic convergence of the admissible delay bound $\epsilon(t_{k_i})$ as
$t_{k_i} \to \infty$ (`arXiv:1502.03500v1`, Section V, line 649). -/
theorem tendsto_ε_at_atTop {N n m : ℕ} {G : Digraph (Fin N)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {c β γ lam : ℝ}
    {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀) :
    Tendsto params.ε_at atTop
      (𝓝 (epsilonDelayBound ‖A‖ lam_hat β γ
        (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))))) := by
  have hHlim := tendsto_H₃_at_atTop params
  have hHlim_nn : 0 ≤ ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)) :=
    mul_nonneg (norm_nonneg _)
      (div_nonneg params.H₂_nonneg (add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam).le)
  have hden_pos : 0 < β + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)) :=
    add_pos_of_pos_of_nonneg params.hβ hHlim_nn
  have hnum_pos : 0 < γ + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)) :=
    add_pos_of_pos_of_nonneg params.hγ_pos hHlim_nn
  have hdiv :
      Tendsto (fun t ↦ (γ + params.H₃_at t) / (β + params.H₃_at t)) atTop
        (𝓝 ((γ + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))) /
          (β + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))))) :=
    (hHlim.const_add γ).div (hHlim.const_add β) hden_pos.ne'
  have hlog := (Real.continuousAt_log (div_pos hnum_pos hden_pos).ne').tendsto.comp hdiv
  have hlim :
      Tendsto (fun t ↦ Real.log ((γ + params.H₃_at t) / (β + params.H₃_at t)) / (‖A‖ + lam_hat))
        atTop
        (𝓝 (Real.log ((γ + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))) /
          (β + ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)))) / (‖A‖ + lam_hat))) :=
    hlog.div_const (‖A‖ + lam_hat)
  have hfn : (fun t ↦ Real.log ((γ + params.H₃_at t) / (β + params.H₃_at t)) / (‖A‖ + lam_hat)) =
      params.ε_at := by
    ext t; exact (epsilonDelayBound_def _ _ _ _ _).symm
  rw [hfn, ← epsilonDelayBound_def] at hlim
  exact hlim

/-- Asymptotic convergence of the delayed dwell-time lower bound $\tau(t_{k_i})$ as
$t_{k_i} \to \infty$ (`arXiv:1502.03500v1`, Section V, line 649). -/
theorem tendsto_τ_del_at_atTop {N n m : ℕ} {G : Digraph (Fin N)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {c β γ lam : ℝ}
    {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    (hHlim_pos : 0 < ‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))) :
    Tendsto params.τ_del_at atTop
      (𝓝 (tauLowerBound ‖A‖ lam_hat β
        (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))))) := by
  have hHlim := tendsto_H₃_at_atTop params
  have hdiv :
      Tendsto (fun t ↦ 1 + β / params.H₃_at t) atTop
        (𝓝 (1 + β / (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))))) :=
    (tendsto_const_nhds.div hHlim hHlim_pos.ne').const_add 1
  have harg_pos :
      0 < 1 + β / (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam))) := by
    linarith [div_pos params.hβ hHlim_pos]
  have hlog := (Real.continuousAt_log harg_pos.ne').tendsto.comp hdiv
  have hlim :
      Tendsto (fun t ↦ Real.log (1 + β / params.H₃_at t) / (‖A‖ + lam_hat)) atTop
        (𝓝 (Real.log (1 + β / (‖c • (B * feedbackGain B P)‖ * (params.H₂ / (‖A‖ + lam)))) /
          (‖A‖ + lam_hat))) :=
    hlog.div_const (‖A‖ + lam_hat)
  have hfn : (fun t ↦ Real.log (1 + β / params.H₃_at t) / (‖A‖ + lam_hat)) = params.τ_del_at := by
    ext t; exact (tauLowerBound_def _ _ _ _).symm
  rw [hfn, ← tauLowerBound_def] at hlim
  exact hlim

/-- **Joint intended-domain instantiation of Theorem 1 and Theorem 2 on the Section V six-agent
benchmark system** (`arXiv:1502.03500v1`, Section V, lines 616–676): for the unstable 2D plant
`(exampleA, exampleB)`, Riccati solution `exampleP`, six-agent directed graph `exampleDigraph`,
coupling gain `c = 1`, and threshold parameters `β = 3`, `γ = 12`, `λ = 0.03`, there exist a
canonical Jordan decomposition `D` and exponential decay parameters `(β_hat, lam_hat)` with
`0.03 < lam_hat` such that both Theorem 1 (undelayed consensus and positive inter-event lower bound)
and Theorem 2 (delayed consensus for all `d ∈ [0, ε)` and positive inter-event lower bound) hold
simultaneously for every initial state `x₀`. -/
theorem example_joint_theorem_1_and_theorem_2
    (x₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ∃ (D : LaplacianJordanDecomposition exampleDigraph) (β_hat lam_hat : ℝ)
      (hlam_gt : (3 / 100 : ℝ) < lam_hat)
      (hdecay :
        IsHatAExpDecayBound
          (hatAMatrix exampleA (exampleB * feedbackGain exampleB exampleP) 1 D.tailMatrix)
          β_hat lam_hat),
      let params :
          DelayedConsensusParams exampleDigraph exampleA exampleB (1 / 10) exampleP
            1 3 12 (3 / 100) D β_hat lam_hat x₀ :=
        { hα := by norm_num
          hP := example_isRiccatiLMISolution
          hc := by rw [spectralMargin_exampleDigraph]; norm_num
          hβ := by norm_num
          hγ := by norm_num
          hlam := by norm_num
          hlam_lt := hlam_gt
          hdecay := hdecay }
      0 < params.ε_min ∧
        (∀ (exec : UndelayedEventExecution exampleDigraph exampleA exampleB
            (feedbackGain exampleB exampleP) 1 3 (3 / 100)),
          let uparams :
              UndelayedConsensusParams exampleDigraph exampleA exampleB exampleP
                1 3 (3 / 100) D β_hat lam_hat (exec.x 0) := {}
          (∀ μ ∈ uparams.H.charpoly.roots, μ.re < 0) ∧
            (∀ i j : Fin 6, Tendsto (fun t ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0)) ∧
            (∀ (i : Fin 6) (k : ℕ), exec.hasEvent i (k + 1) →
              0 < uparams.τ_at (exec.trigTime i k) ∧
                uparams.τ_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k)) ∧
        (∀ {d : ℝ}, 0 ≤ d → d < params.ε_min →
          ∀ (exec : DelayedEventExecution exampleDigraph exampleA exampleB
            (feedbackGain exampleB exampleP) 1 3 (3 / 100) d),
            exec.x 0 = x₀ →
              (∀ i j : Fin 6, Tendsto (fun t ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0)) ∧
                (∃ τ_min > 0, ∀ (i : Fin 6) (k : ℕ), exec.hasEvent i (k + 1) →
                  τ_min ≤ params.τ_del_at (exec.trigTime i k) ∧
                    params.τ_del_at (exec.trigTime i k) ≤
                      exec.trigTime i (k + 1) - exec.trigTime i k)) := by
  obtain ⟨D⟩ := exists_laplacianJordanDecomposition exampleDigraph_hasSpanningTree
  have hc : 1 / spectralMargin exampleDigraph ≤ (1 : ℝ) := by
    rw [spectralMargin_exampleDigraph]; norm_num
  have hdecay_ex :
      ∃ β_hat lam_hat : ℝ, (3 / 100 : ℝ) < lam_hat ∧
        IsHatAExpDecayBound
          (hatAMatrix exampleA (exampleB * feedbackGain exampleB exampleP) 1 D.tailMatrix)
          β_hat lam_hat := by
    set H := hatAMatrix exampleA (exampleB * feedbackGain exampleB exampleP) 1 D.tailMatrix
    set H_shift := H + (3 / 100 : ℂ) • (1 : Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ)
    let T : EuclideanSpace ℂ (Fin (6 - 1) × Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin (6 - 1) × Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin (6 - 1) × Fin 2) (𝕜 := ℂ) H_shift
    let φ : Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ →ₐ[ℂ]
        (EuclideanSpace ℂ (Fin (6 - 1) × Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin (6 - 1) × Fin 2)) :=
      (Matrix.toEuclideanCLM (n := Fin (6 - 1) × Fin 2) (𝕜 := ℂ)).toAlgEquiv.toAlgHom
    have hq : Polynomial.aeval T H_shift.charpoly = 0 := by
      have h1 : Polynomial.aeval (φ H_shift) H_shift.charpoly =
          φ (Polynomial.aeval H_shift H_shift.charpoly) :=
        Polynomial.aeval_algHom_apply φ H_shift H_shift.charpoly
      change Polynomial.aeval (φ H_shift) H_shift.charpoly = 0
      rw [h1, Matrix.aeval_self_charpoly, map_zero]
    have hJ : D.tailMatrix.IsUpperTriangular :=
      Matrix.isUpperTriangular_jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes
    have hdiag : ∀ k : Fin (6 - 1), 1 ≤ (1 : ℝ) * (D.tailMatrix k k).re := by
      intro k
      let e : (Σ i : Fin D.numBlocks, Fin (D.blockSizes i)) ≃ Fin (6 - 1) :=
        finSigmaFinEquiv.trans (finCongr D.sum_blockSizes)
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
      change 1 ≤ (1 : ℝ) * (Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues
        D.sum_blockSizes
        (Fin.cast D.sum_blockSizes (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast D.sum_blockSizes (finSigmaFinEquiv ⟨i, j⟩))).re
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
      exact D.one_le_mul_blockEigenvalues_re exampleDigraph_hasSpanningTree (by omega) hc i
    have hroots : ∀ z : ℂ, H_shift.charpoly.eval z = 0 → z.re < 0 := by
      intro z hz
      obtain ⟨w, hw, heig⟩ := exists_eigenvector_of_eval_charpoly_eq_zero H_shift hz
      have heigH : H *ᵥ w = (z - (3 / 100 : ℂ)) • w := by
        ext p
        have hp := congrFun heig p
        simp only [H_shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul] at hp ⊢
        linear_combination hp
      obtain ⟨k₀, v, hv, hveig⟩ := exists_modal_eigenvector_of_hatAMatrix_mulVec hJ hw heigH
      have hre := re_lt_neg_of_isRiccatiLMISolution_mulVec example_isRiccatiLMISolution
        (hdiag k₀) hv hveig
      simp only [Complex.sub_re] at hre
      norm_num at hre
      linarith
    obtain ⟨K, δ, hK, hδ, hshift_bound⟩ :=
      ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' T hq hroots
    refine ⟨K, 3 / 100 + δ, by linarith, hK, by linarith, fun t ht ↦ ?_⟩
    let +nondep : NormedAlgebra ℚ (Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ) :=
      .restrictScalars ℚ ℂ _
    let +nondep : NormedAlgebra ℚ
        (EuclideanSpace ℂ (Fin (6 - 1) × Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin (6 - 1) × Fin 2)) :=
      .restrictScalars ℚ ℂ _
    have hcont : Continuous φ := Matrix.continuous_toEuclideanCLM
    have hexp_shift : φ (NormedSpace.exp ((t : ℂ) • H_shift)) =
        NormedSpace.exp ((t : ℂ) • T) := by
      rw [map_exp φ hcont, map_smul]; rfl
    have hsplit : (t : ℂ) • H = ((-((3 / 100 : ℝ) * t) : ℝ)) •
        (1 : Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ) + (t : ℂ) • H_shift := by
      ext p q
      simp only [H_shift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      ring
    have hcomm : Commute
        (((-((3 / 100 : ℝ) * t) : ℝ)) •
          (1 : Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ))
        ((t : ℂ) • H_shift) :=
      ((Commute.one_left _).smul_left _).smul_right _
    have hexp_one :
        NormedSpace.exp (((-((3 / 100 : ℝ) * t) : ℝ)) •
          (1 : Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ)) =
          Real.exp (-((3 / 100 : ℝ) * t)) • 1 := by
      simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
        (NormedSpace.algebraMap_exp_comm
          (𝔸 := Matrix (Fin (6 - 1) × Fin 2) (Fin (6 - 1) × Fin 2) ℂ)
          (-((3 / 100 : ℝ) * t))).symm
    have hexp_eq : NormedSpace.exp ((t : ℂ) • H) =
        Real.exp (-((3 / 100 : ℝ) * t)) • NormedSpace.exp ((t : ℂ) • H_shift) := by
      rw [hsplit, NormedSpace.exp_add_of_commute hcomm, hexp_one, smul_mul_assoc, one_mul]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (NormedSpace.exp ((t : ℂ) • H))]
    change ‖φ (NormedSpace.exp ((t : ℂ) • H))‖ ≤ K * Real.exp (-(3 / 100 + δ) * t)
    have hφ_smul : φ (Real.exp (-((3 / 100 : ℝ) * t)) • NormedSpace.exp ((t : ℂ) • H_shift)) =
        Real.exp (-((3 / 100 : ℝ) * t)) • φ (NormedSpace.exp ((t : ℂ) • H_shift)) := by
      rw [← algebraMap_smul ℂ, map_smul, algebraMap_smul]
    rw [hexp_eq, hφ_smul, hexp_shift, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (-((3 / 100 : ℝ) * t)) * ‖NormedSpace.exp ((t : ℂ) • T)‖
        ≤ Real.exp (-((3 / 100 : ℝ) * t)) * (K * Real.exp (-δ * t)) :=
          mul_le_mul_of_nonneg_left (hshift_bound t ht) (Real.exp_pos _).le
      _ = K * (Real.exp (-((3 / 100 : ℝ) * t)) * Real.exp (-δ * t)) := by ring
      _ = K * Real.exp (-(3 / 100 + δ) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  obtain ⟨β_hat, lam_hat, hlam_gt, hdecay⟩ := hdecay_ex
  let params :
      DelayedConsensusParams exampleDigraph exampleA exampleB (1 / 10) exampleP
        1 3 12 (3 / 100) D β_hat lam_hat x₀ :=
    { hα := by norm_num
      hP := example_isRiccatiLMISolution
      hc := hc
      hβ := by norm_num
      hγ := by norm_num
      hlam := by norm_num
      hlam_lt := hlam_gt
      hdecay := hdecay }
  refine ⟨D, β_hat, lam_hat, hlam_gt, hdecay, params.ε_min_pos, ?_, ?_⟩
  · intro exec
    obtain ⟨hHurwitz, _, hcons, hdwell, _⟩ :=
      theorem_1_consensus exampleDigraph_hasSpanningTree (by omega)
        (by norm_num : (0 : ℝ) < 1 / 10) example_isRiccatiLMISolution
        hc (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 100) D hdecay hlam_gt exec
    exact ⟨hHurwitz, hcons, hdwell⟩
  · intro d hd0 hd_lt exec hx₀
    obtain ⟨hcons, hdwell, _⟩ :=
      theorem_2_consensus_delay_explicit params hd0 hd_lt exec hx₀
    exact ⟨hcons, hdwell⟩

/-- Three-agent directed path `0 → 1 → 2` whose Laplacian has a non-trivial Jordan block of size
`2` at eigenvalue `1`, witnessing that general directed graphs require non-diagonalizable Jordan
forms (`arXiv:1502.03500v1`, equation (9)). -/
def directedPath3 : Digraph (Fin 3) where
  Adj j i := (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2)

/-- `directedPath3` has a directed spanning tree rooted at agent `0`. -/
theorem directedPath3_hasSpanningTree : HasDirectedSpanningTree directedPath3 := by
  refine ⟨0, fun j ↦ ?_⟩
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (show directedPath3.Adj 0 1 by simp [directedPath3])
  · exact (Relation.ReflTransGen.single (show directedPath3.Adj 0 1 by simp [directedPath3])).tail
      (show directedPath3.Adj 1 2 by simp [directedPath3])

end AsymptoticsAndJointInstantiation

end Papers.arxiv_1502_03500
