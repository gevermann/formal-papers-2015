module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Supporting Hyperplane Theorem on $\mathbb{R}^n$ and $\mathbb{C}^n$

Finite-dimensional convex geometry and supporting hyperplanes on $\mathbb{R}^n$ and
$\mathbb{C}^n$, formalizing Appendix B of Sean Prendiville, *Four variants of the
Fourier-analytic transference principle* (`arXiv:1509.09200v1`), strictly inside
`namespace Papers.arxiv_1509_09200`.

## Main declarations

* `Papers.arxiv_1509_09200.IsAffinelyDependent`,
  `Papers.arxiv_1509_09200.IsAffinelyIndependent`,
  `Papers.arxiv_1509_09200.isAffinelyDependent_iff_not_linearIndependent_sub`,
  `Papers.arxiv_1509_09200.isAffinelyIndependent_iff_linearIndependent_sub`,
  `Papers.arxiv_1509_09200.isAffinelyIndependent_iff_affineIndependent`: affine dependence and
  affine independence of $(k + 1)$-tuples in $\mathbb{R}^n$ and their equivalence with linear
  independence of differences and Mathlib's `AffineIndependent`.
* `Papers.arxiv_1509_09200.not_equiv_affinelyDependent_from_one_zero`,
  `Papers.arxiv_1509_09200.exists_not_equiv_affinelyDependent_from_one`: counterexamples
  witnessing that omitting the $i = 0$ term from the affine dependence sum breaks equivalence with
  linear dependence of $x_1 - x_0, \dots, x_k - x_0$.
* `Papers.arxiv_1509_09200.openSimplex`,
  `Papers.arxiv_1509_09200.openSimplex_nonempty`,
  `Papers.arxiv_1509_09200.openSimplex_nonempty_and_isOpen_of_affineIndependent`,
  `Papers.arxiv_1509_09200.openSimplex_nonempty_and_isOpen`: nonemptiness and openness of the
  open simplex spanned by $n + 1$ affinely independent points in $\mathbb{R}^n$.
* `Papers.arxiv_1509_09200.ball_pi_eq_setOf_abs_sub_lt`,
  `Papers.arxiv_1509_09200.exists_affineIndependent_update_last`,
  `Papers.arxiv_1509_09200.exists_isAffinelyIndependent_update_last`: $\ell^\infty$ balls on
  $\mathbb{R}^n$ and openness of affine independence under perturbation of $x_n$.
* `Papers.arxiv_1509_09200.interior_eq_empty_iff_interior_closure_eq_empty`,
  `Papers.arxiv_1509_09200.halfOpenSegment`,
  `Papers.arxiv_1509_09200.left_mem_halfOpenSegment`,
  `Papers.arxiv_1509_09200.halfOpenSegment_subset_interior`,
  `Papers.arxiv_1509_09200.interior_eq_interior_closure`: $\mathrm{int}(C) =
  \mathrm{int}(\overline{C})$ for convex $C \subseteq \mathbb{R}^n$.
* `Papers.arxiv_1509_09200.exists_supporting_hyperplane_real`,
  `Papers.arxiv_1509_09200.stdInner`,
  `Papers.arxiv_1509_09200.complexPiRealCLE`,
  `Papers.arxiv_1509_09200.re_stdInner_eq_dotProduct_complexPiRealCLE`,
  `Papers.arxiv_1509_09200.exists_supporting_hyperplane_complex`: real and complex supporting
  hyperplane theorems at points outside the interior of a convex set.

## Source correspondence

Anchored to `BoundedApproximation.tex` (`arXiv:1509.09200v1`):

* Appendix B, Definition of affine independence (lines 862--867): `IsAffinelyDependent`,
  `IsAffinelyIndependent`, `isAffinelyDependent_iff_not_linearIndependent_sub`,
  `isAffinelyIndependent_iff_linearIndependent_sub`,
  `isAffinelyIndependent_iff_affineIndependent`,
  `not_equiv_affinelyDependent_from_one_zero`, `exists_not_equiv_affinelyDependent_from_one`.
* Appendix B, `\eqref{eqn:Simplex}` and `\label{lem:OpenSimplex}` (lines 869--875): `openSimplex`,
  `openSimplex_nonempty`, `openSimplex_nonempty_and_isOpen_of_affineIndependent`,
  `openSimplex_nonempty_and_isOpen`.
* Appendix B, $\ell^\infty$ ball (line 893) and `\label{lem:AffPerturb}` (lines 896--898):
  `ball_pi_eq_setOf_abs_sub_lt`, `exists_affineIndependent_update_last`,
  `exists_isAffinelyIndependent_update_last`.
* Appendix B, `\label{lem:EmptyCase}` (lines 915--917):
  `interior_eq_empty_iff_interior_closure_eq_empty`.
* Appendix B, half-open segment lemma (lines 937--942): `halfOpenSegment`,
  `left_mem_halfOpenSegment`, `halfOpenSegment_subset_interior`.
* Appendix B, `\label{lem:ConvInt}` (lines 972--977): `interior_eq_interior_closure`.
* Appendix B, `\label{SuppHypThm}` (lines 992--996): `exists_supporting_hyperplane_real`.
* Section 5 (line 621) and Appendix B, `\label{lem:CompSuppHyp}` (lines 1047--1052): `stdInner`,
  `complexPiRealCLE`, `re_stdInner_eq_dotProduct_complexPiRealCLE`,
  `exists_supporting_hyperplane_complex`.
-/

public section

namespace Papers.arxiv_1509_09200

open Filter Finset Function Metric Module Set Topology

/-! ### Affine dependence, affine independence, and open simplices -/

/-- Points $x_0, \dots, x_k \in \mathbb{R}^n$ are affinely dependent if there exist scalars
$\lambda_0, \dots, \lambda_k \in \mathbb{R}$, not all zero, such that
$\sum_{i=0}^k \lambda_i x_i = 0$ and $\sum_{i=0}^k \lambda_i = 0$. -/
def IsAffinelyDependent {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) : Prop :=
  ∃ lam : Fin (k + 1) → ℝ, (∃ i, lam i ≠ 0) ∧ ∑ i, lam i • x i = 0 ∧ ∑ i, lam i = 0

/-- Definitional equality for `IsAffinelyDependent`. -/
theorem isAffinelyDependent_def {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) :
    IsAffinelyDependent x =
      ∃ lam : Fin (k + 1) → ℝ, (∃ i, lam i ≠ 0) ∧ ∑ i, lam i • x i = 0 ∧ ∑ i, lam i = 0 := by
  rfl

@[grind =]
theorem isAffinelyDependent_iff {n k : ℕ} {x : Fin (k + 1) → Fin n → ℝ} :
    IsAffinelyDependent x ↔
      ∃ lam : Fin (k + 1) → ℝ, (∃ i, lam i ≠ 0) ∧ ∑ i, lam i • x i = 0 ∧ ∑ i, lam i = 0 := by
  exact Iff.rfl

/-- Points $x_0, \dots, x_k \in \mathbb{R}^n$ are affinely independent if they are not affinely
dependent. -/
def IsAffinelyIndependent {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) : Prop :=
  ¬ IsAffinelyDependent x

/-- Definitional equality for `IsAffinelyIndependent`. -/
theorem isAffinelyIndependent_def {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) :
    IsAffinelyIndependent x = ¬ IsAffinelyDependent x := by
  rfl

@[grind =]
theorem isAffinelyIndependent_iff {n k : ℕ} {x : Fin (k + 1) → Fin n → ℝ} :
    IsAffinelyIndependent x ↔ ¬ IsAffinelyDependent x := by
  exact Iff.rfl

/-- A $(k + 1)$-tuple $x_0, \dots, x_k \in \mathbb{R}^n$ is affinely dependent if and only if the
difference vectors $x_1 - x_0, \dots, x_k - x_0$ fail to be linearly independent over
$\mathbb{R}$. -/
theorem isAffinelyDependent_iff_not_linearIndependent_sub {n k : ℕ}
    {x : Fin (k + 1) → Fin n → ℝ} :
    IsAffinelyDependent x ↔ ¬ LinearIndependent ℝ (fun j : Fin k ↦ x j.succ - x 0) := by
  rw [isAffinelyDependent_iff, Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨lam, ⟨i₀, hi₀⟩, hsum_x, hsum_lam⟩
    rw [Fin.sum_univ_succ] at hsum_x hsum_lam
    have hlam0 : lam 0 = -∑ j : Fin k, lam j.succ := eq_neg_of_add_eq_zero_left hsum_lam
    refine ⟨fun j ↦ lam j.succ, ?_, ?_⟩
    · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [sub_eq_zero, eq_neg_of_add_eq_zero_right hsum_x, hlam0, neg_smul, neg_neg]
    · by_contra! hzero
      exact hi₀ (Fin.cases (by simp [hlam0, hzero]) hzero i₀)
  · rintro ⟨g, hg_sum, j₀, hj₀⟩
    refine ⟨Fin.cons (-∑ j : Fin k, g j) g, ⟨j₀.succ, by simpa using hj₀⟩, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, neg_smul]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hg_sum
      rw [neg_add_eq_zero]
      exact (sub_eq_zero.mp hg_sum).symm
    · simp [Fin.sum_univ_succ]

/-- A $(k + 1)$-tuple $x_0, \dots, x_k \in \mathbb{R}^n$ is affinely independent if and only if the
differences $x_1 - x_0, \dots, x_k - x_0$ are linearly independent over $\mathbb{R}$. -/
theorem isAffinelyIndependent_iff_linearIndependent_sub {n k : ℕ}
    {x : Fin (k + 1) → Fin n → ℝ} :
    IsAffinelyIndependent x ↔ LinearIndependent ℝ (fun j : Fin k ↦ x j.succ - x 0) := by
  rw [isAffinelyIndependent_iff, isAffinelyDependent_iff_not_linearIndependent_sub, not_not]

/-- `IsAffinelyIndependent` is equivalent to Mathlib's `AffineIndependent ℝ`. -/
theorem isAffinelyIndependent_iff_affineIndependent {n k : ℕ}
    {x : Fin (k + 1) → Fin n → ℝ} :
    IsAffinelyIndependent x ↔ AffineIndependent ℝ x := by
  rw [isAffinelyIndependent_iff, isAffinelyDependent_iff, affineIndependent_iff_of_fintype]
  push Not
  constructor
  · intro h w hw hsub i
    have hsum : ∑ j, w j • x j = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w x hw 0,
        Finset.weightedVSubOfPoint_apply] at hsub
      simpa using hsub
    by_contra hwi
    exact h w ⟨i, hwi⟩ hsum hw
  · rintro h lam ⟨i, hi⟩ hsum_x hsum_lam
    refine hi (h lam hsum_lam ?_ i)
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ lam x hsum_lam 0,
      Finset.weightedVSubOfPoint_apply]
    simpa using hsum_x

/-- For the zero pair $x_0 = x_1 = 0$ in $\mathbb{R}^n$, the difference $x_1 - x_0 = 0$ is linearly
dependent, whereas no nonzero scalar $\lambda_1 \in \mathbb{R}$ can satisfy the $i = 1$ sum
$\lambda_1 = 0$. -/
theorem not_equiv_affinelyDependent_from_one_zero (n : ℕ) :
    let x : Fin 2 → Fin n → ℝ := fun _ ↦ 0
    ¬ LinearIndependent ℝ (fun j : Fin 1 ↦ x j.succ - x 0) ∧
      ¬ ∃ lam : Fin 1 → ℝ,
        (∃ j, lam j ≠ 0) ∧ ∑ j : Fin 1, lam j • x j.succ = 0 ∧ ∑ j : Fin 1, lam j = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    push Not
    exact ⟨fun _ ↦ 1, by simp, 0, one_ne_zero⟩
  · rintro ⟨lam, ⟨j, hj⟩, -, hsum⟩
    rw [Fin.sum_univ_one] at hsum
    exact hj (Subsingleton.elim j 0 ▸ hsum)

/-- In $\mathbb{R}^n$ for every $n \ge 1$, there exists a pair of nonzero equal vectors
$x_0 = x_1 \ne 0$ whose difference $x_1 - x_0$ is linearly dependent while the $i = 1$ sum
$\sum_{i=1}^1 \lambda_i x_i = 0$, $\sum_{i=1}^1 \lambda_i = 0$ admits no nonzero $\lambda_1$. -/
theorem exists_not_equiv_affinelyDependent_from_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin 2 → Fin n → ℝ,
      x 0 ≠ 0 ∧
      ¬ LinearIndependent ℝ (fun j : Fin 1 ↦ x j.succ - x 0) ∧
      ¬ ∃ lam : Fin 1 → ℝ,
        (∃ j, lam j ≠ 0) ∧ ∑ j : Fin 1, lam j • x j.succ = 0 ∧ ∑ j : Fin 1, lam j = 0 := by
  refine ⟨fun _ ↦ Pi.single ⟨0, hn⟩ 1, fun h0 ↦ ?_, ?_, ?_⟩
  · have h1 := congrFun h0 ⟨0, hn⟩
    simp at h1
  · rw [Fintype.linearIndependent_iff]
    push Not
    exact ⟨fun _ ↦ 1, by simp, 0, one_ne_zero⟩
  · rintro ⟨lam, ⟨j, hj⟩, -, hsum⟩
    rw [Fin.sum_univ_one] at hsum
    exact hj (Subsingleton.elim j 0 ▸ hsum)

/-- The open simplex in $\mathbb{R}^n$ spanned by $n + 1$ vertices $x_0, \dots, x_n \in
\mathbb{R}^n$, consisting of all strict convex combinations $\sum_{i=0}^n \lambda_i x_i$ with
$\lambda_i > 0$ and $\sum_{i=0}^n \lambda_i = 1$. -/
def openSimplex {n : ℕ} (x : Fin (n + 1) → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ lam : Fin (n + 1) → ℝ, (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ z = ∑ i, lam i • x i}

/-- Definitional equality for `openSimplex`. -/
theorem openSimplex_def {n : ℕ} (x : Fin (n + 1) → Fin n → ℝ) :
    openSimplex x =
      {z | ∃ lam : Fin (n + 1) → ℝ, (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ z = ∑ i, lam i • x i} := by
  rfl

@[simp, grind =]
theorem mem_openSimplex_iff {n : ℕ} {x : Fin (n + 1) → Fin n → ℝ} {z : Fin n → ℝ} :
    z ∈ openSimplex x ↔
      ∃ lam : Fin (n + 1) → ℝ, (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ z = ∑ i, lam i • x i := by
  exact Iff.rfl

/-- For any $(n + 1)$-tuple $x$ in $\mathbb{R}^n$, `openSimplex x` is nonempty (containing the
barycenter with equal weights $1 / (n + 1)$). -/
theorem openSimplex_nonempty {n : ℕ} (x : Fin (n + 1) → Fin n → ℝ) :
    (openSimplex x).Nonempty := by
  let w : Fin (n + 1) → ℝ := fun _ ↦ 1 / ((n : ℝ) + 1)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨∑ i, w i • x i, ?_⟩
  rw [mem_openSimplex_iff]
  refine ⟨w, fun _ ↦ div_pos one_pos hpos, ?_, rfl⟩
  simp [w, div_eq_inv_mul, hpos.ne']

/-- If $x_0, \dots, x_n \in \mathbb{R}^n$ satisfy `AffineIndependent ℝ x`, then the open simplex
`openSimplex x` is nonempty and open in $\mathbb{R}^n$. -/
theorem openSimplex_nonempty_and_isOpen_of_affineIndependent {n : ℕ}
    {x : Fin (n + 1) → Fin n → ℝ} (hx : AffineIndependent ℝ x) :
    (openSimplex x).Nonempty ∧ IsOpen (openSimplex x) := by
  refine ⟨openSimplex_nonempty x, ?_⟩
  have hv : LinearIndependent ℝ (fun j : Fin n ↦ x j.succ - x 0) :=
    isAffinelyIndependent_iff_linearIndependent_sub.mp
      (isAffinelyIndependent_iff_affineIndependent.mpr hx)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun j : Fin n ↦ x j.succ - x 0) hv (by simp)
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ b.equivFun (z - x 0)
  let Δ : Set (Fin n → ℝ) :=
    (⋂ j : Fin n, {μ : Fin n → ℝ | (0 : ℝ) < μ j}) ∩ {μ : Fin n → ℝ | ∑ j, μ j < (1 : ℝ)}
  have hsum_cont : Continuous (fun μ : Fin n → ℝ ↦ ∑ j : Fin n, μ j) := by fun_prop
  have hΔ : IsOpen Δ :=
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt hsum_cont continuous_const)
  have hφ : Continuous φ :=
    b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  suffices openSimplex x = φ ⁻¹' Δ by rw [this]; exact hΔ.preimage hφ
  ext z
  simp only [mem_openSimplex_iff, Set.mem_preimage, Δ, φ, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨lam, hpos, hsum1, rfl⟩
    have hdiff : (∑ i, lam i • x i) - x 0 = ∑ j : Fin n, lam j.succ • b j := by
      have hx0 : x 0 = (∑ i, lam i) • x 0 := by rw [hsum1, one_smul]
      nth_rw 1 [hx0]
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      simp [b, smul_sub, Finset.sum_sub_distrib]
    have hcoord : b.equivFun ((∑ i, lam i • x i) - x 0) = fun j ↦ lam j.succ := by
      rw [hdiff, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    rw [hcoord]
    rw [Fin.sum_univ_succ] at hsum1
    exact ⟨fun j ↦ hpos j.succ, by linarith [hpos 0]⟩
  · rintro ⟨hμ_pos, hμ_lt⟩
    let μ : Fin n → ℝ := b.equivFun (z - x 0)
    let lam : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ j, μ j) μ
    refine ⟨lam, Fin.cases (by simp only [lam, Fin.cons_zero]; linarith) hμ_pos,
      by simp [lam, Fin.sum_univ_succ], ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [lam, Fin.cons_zero, Fin.cons_succ, sub_smul, one_smul]
    have hbz : ∑ j : Fin n, μ j • (x j.succ - x 0) = z - x 0 := by
      simpa [μ, b] using b.sum_equivFun (z - x 0)
    have hexpand :
        ∑ j : Fin n, μ j • x j.succ - (∑ j : Fin n, μ j) • x 0 =
          ∑ j : Fin n, μ j • (x j.succ - x 0) := by
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    calc
      z = x 0 + (z - x 0) := (add_sub_cancel _ _).symm
      _ = x 0 + ∑ j : Fin n, μ j • (x j.succ - x 0) := by rw [hbz]
      _ = x 0 + (∑ j : Fin n, μ j • x j.succ - (∑ j : Fin n, μ j) • x 0) := by rw [hexpand]
      _ = x 0 - (∑ j : Fin n, μ j) • x 0 + ∑ j : Fin n, μ j • x j.succ := by abel

/-- If $x_0, \dots, x_n \in \mathbb{R}^n$ are affinely independent, then the open simplex
`openSimplex x` is a nonempty open subset of $\mathbb{R}^n$. -/
theorem openSimplex_nonempty_and_isOpen {n : ℕ} {x : Fin (n + 1) → Fin n → ℝ}
    (hx : IsAffinelyIndependent x) :
    (openSimplex x).Nonempty ∧ IsOpen (openSimplex x) :=
  openSimplex_nonempty_and_isOpen_of_affineIndependent
    (isAffinelyIndependent_iff_affineIndependent.mp hx)

/-- On $\mathbb{R}^n$ (`Fin n → ℝ`), the metric open ball of positive radius $\varepsilon > 0$
around $x$ coincides with the $\ell^\infty$ open ball
$\{y \in \mathbb{R}^n : \forall i, |x_i - y_i| < \varepsilon\}$. -/
theorem ball_pi_eq_setOf_abs_sub_lt {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Metric.ball x ε = {y : Fin n → ℝ | ∀ i, |x i - y i| < ε} := by
  ext y
  simp only [Metric.mem_ball, dist_pi_lt_iff hε, Real.dist_eq, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ by rw [abs_sub_comm]

/-- If $x_0, \dots, x_n \in \mathbb{R}^n$ satisfy `AffineIndependent ℝ x`, there exists
$\varepsilon > 0$ such that replacing $x_n$ by any $y$ in the $\ell^\infty$ ball of radius
$\varepsilon$ around $x_n$ preserves `AffineIndependent ℝ`. -/
theorem exists_affineIndependent_update_last {n : ℕ} {x : Fin (n + 1) → Fin n → ℝ}
    (hx : AffineIndependent ℝ x) :
    ∃ ε > 0, ∀ y : Fin n → ℝ, (∀ i, |x (Fin.last n) i - y i| < ε) →
      AffineIndependent ℝ (Function.update x (Fin.last n) y) := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ Function.update x (Fin.last n) y) :=
    continuous_const.update (Fin.last n) continuous_id
  have hopen : IsOpen {y : Fin n → ℝ | AffineIndependent ℝ (Function.update x (Fin.last n) y)} :=
    isOpen_setOfPred_affineIndependent.preimage hcont
  have hx_mem : x (Fin.last n) ∈
      {y : Fin n → ℝ | AffineIndependent ℝ (Function.update x (Fin.last n) y)} := by
    simpa [Set.mem_ofPred_eq] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (x (Fin.last n)) hx_mem
  rw [ball_pi_eq_setOf_abs_sub_lt (x (Fin.last n)) hε] at hball
  exact ⟨ε, hε, fun y hy ↦ hball hy⟩

/-- If $x_0, \dots, x_n \in \mathbb{R}^n$ are affinely independent, there exists $\varepsilon > 0$
such that for every $y \in \mathbb{R}^n$ with $\max_i |x_{n, i} - y_i| < \varepsilon$, the tuple
$x_0, \dots, x_{n-1}, y$ is also affinely independent. -/
theorem exists_isAffinelyIndependent_update_last {n : ℕ} {x : Fin (n + 1) → Fin n → ℝ}
    (hx : IsAffinelyIndependent x) :
    ∃ ε > 0, ∀ y : Fin n → ℝ, (∀ i, |x (Fin.last n) i - y i| < ε) →
      IsAffinelyIndependent (Function.update x (Fin.last n) y) := by
  obtain ⟨ε, hε, hupd⟩ :=
    exists_affineIndependent_update_last (isAffinelyIndependent_iff_affineIndependent.mp hx)
  exact ⟨ε, hε, fun y hy ↦ isAffinelyIndependent_iff_affineIndependent.mpr (hupd y hy)⟩

/-! ### Convex interiors and the supporting hyperplane theorem -/

private lemma openSimplex_subset_of_convex {n : ℕ} {C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    {x : Fin (n + 1) → Fin n → ℝ} (hxC : ∀ i, x i ∈ C) :
    openSimplex x ⊆ C := by
  intro z hz
  rw [mem_openSimplex_iff] at hz
  rcases hz with ⟨lam, hpos, hsum1, rfl⟩
  exact hC.sum_mem (fun i _ ↦ (hpos i).le) hsum1 (fun i _ ↦ hxC i)

/-- For a convex subset $C \subseteq \mathbb{R}^n$, $\mathrm{int}(C) = \emptyset$ if and only if
$\mathrm{int}(\overline{C}) = \emptyset$. -/
theorem interior_eq_empty_iff_interior_closure_eq_empty {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) :
    interior C = ∅ ↔ interior (closure C) = ∅ := by
  constructor
  · intro h_empty
    by_contra h_ne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr h_ne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    let p : Fin (n + 1) → Fin n → ℝ :=
      Fin.cons x₀ (fun j : Fin n ↦ x₀ + (ε / 2) • Pi.single j 1)
    have hp_cl : ∀ i, p i ∈ closure C := by
      refine Fin.cases (hball (Metric.mem_ball_self hε)) (fun j ↦ hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro k
      simp only [p, Fin.cons_succ, Real.dist_eq, Pi.add_apply, add_sub_cancel_left,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε, hε]
    have hp_ind : AffineIndependent ℝ p := by
      rw [← isAffinelyIndependent_iff_affineIndependent,
        isAffinelyIndependent_iff_linearIndependent_sub, Fintype.linearIndependent_iff]
      intro g hg j
      have hgj : (∑ i : Fin n, g i • (p i.succ - p 0)) j = 0 := congrFun hg j
      simp only [p, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_left, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul] at hgj
      have hgj' : g j * (ε / 2) = 0 := by simpa [mul_ite] using hgj
      exact (mul_eq_zero.mp hgj').resolve_right (half_pos hε).ne'
    obtain ⟨δ, hδ, hδ_ind⟩ := Metric.isOpen_iff.mp isOpen_setOfPred_affineIndependent p hp_ind
    choose q hqC hq_dist using fun i ↦ Metric.mem_closure_iff.mp (hp_cl i) δ hδ
    have hq_ind : AffineIndependent ℝ q :=
      hδ_ind ((Metric.mem_ball.trans (dist_pi_lt_iff hδ)).mpr fun i ↦
        dist_comm (p i) (q i) ▸ hq_dist i)
    obtain ⟨⟨z, hz⟩, hopen⟩ := openSimplex_nonempty_and_isOpen_of_affineIndependent hq_ind
    exact Set.notMem_empty z
      (h_empty ▸ interior_maximal (openSimplex_subset_of_convex hC hqC) hopen hz)
  · exact eq_empty_of_subset (interior_mono subset_closure)

/-- The half-open line segment $[x, y) := \{(1 - \lambda) x + \lambda y : \lambda \in [0, 1)\}$
in $\mathbb{R}^n$. -/
def halfOpenSegment {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t ∈ Set.Ico (0 : ℝ) 1, z = (1 - t) • x + t • y}

/-- Definitional equality for `halfOpenSegment`. -/
theorem halfOpenSegment_def {n : ℕ} (x y : Fin n → ℝ) :
    halfOpenSegment x y = {z | ∃ t ∈ Set.Ico (0 : ℝ) 1, z = (1 - t) • x + t • y} := by
  rfl

@[simp, grind =]
theorem mem_halfOpenSegment_iff {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ halfOpenSegment x y ↔ ∃ t ∈ Set.Ico (0 : ℝ) 1, z = (1 - t) • x + t • y := by
  exact Iff.rfl

/-- The left endpoint $x$ belongs to the half-open segment $[x, y)$. -/
theorem left_mem_halfOpenSegment {n : ℕ} (x y : Fin n → ℝ) :
    x ∈ halfOpenSegment x y := by
  rw [mem_halfOpenSegment_iff]
  exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- If $C \subseteq \mathbb{R}^n$ is convex with $x \in \mathrm{int}(C)$ and $y \in \overline{C}$,
then the half-open segment $[x, y)$ is contained in $\mathrm{int}(C)$. -/
theorem halfOpenSegment_subset_interior {n : ℕ} {C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    {x y : Fin n → ℝ} (hx : x ∈ interior C) (hy : y ∈ closure C) :
    halfOpenSegment x y ⊆ interior C := by
  intro z hz
  rw [mem_halfOpenSegment_iff] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact hC.combo_interior_closure_mem_interior hx hy (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- For every convex subset $C \subseteq \mathbb{R}^n$, $\mathrm{int}(C) =
\mathrm{int}(\overline{C})$. -/
theorem interior_eq_interior_closure {n : ℕ} {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) :
    interior C = interior (closure C) := by
  rcases (interior C).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, (interior_eq_empty_iff_interior_closure_eq_empty hC).mp hempty]
  · exact (hC.interior_closure_eq_interior_of_nonempty_interior hne).symm

private lemma continuous_dotProduct_uncurry {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct p.1 p.2) := by
  change Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, p.1 i * p.2 i
  fun_prop

private lemma strongDual_eq_dotProduct {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ)) (z : Fin n → ℝ) :
    f z = dotProduct z (fun i ↦ f (Pi.single i 1)) := by
  have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  simp [dotProduct, map_smul, smul_eq_mul]

private lemma exists_unit_supporting_outside_closure {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) (hne : C.Nonempty) {z : Fin n → ℝ} (hz : z ∉ closure C) :
    ∃ ψ : Fin n → ℝ, ‖ψ‖ = 1 ∧ ∀ y ∈ closure C, dotProduct y ψ ≤ dotProduct z ψ := by
  obtain ⟨f, _, hfC, hfz⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hz
  let φ : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
  obtain ⟨y₀, hy₀⟩ := hne
  have hlt : f y₀ < f z := (hfC y₀ (subset_closure hy₀)).trans hfz
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hlt.ne (by
    rw [strongDual_eq_dotProduct f y₀, strongDual_eq_dotProduct f z]
    change dotProduct y₀ φ = dotProduct z φ
    simp [h0])
  refine ⟨‖φ‖⁻¹ • φ, norm_smul_inv_norm hφ_ne, fun y hy ↦ ?_⟩
  have hle : dotProduct y φ ≤ dotProduct z φ := by
    rw [← strongDual_eq_dotProduct f y, ← strongDual_eq_dotProduct f z]
    exact ((hfC y hy).trans hfz).le
  simp only [dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg φ))

/-- **Supporting hyperplane theorem** on $\mathbb{R}^n$: for $n \ge 1$, a convex set
$C \subseteq \mathbb{R}^n$, and $x \notin \mathrm{int}(C)$, there exists a nonzero vector
$\varphi \in \mathbb{R}^n \setminus \{0\}$ such that $y \cdot \varphi \le x \cdot \varphi$ for
all $y \in \overline{C}$. -/
theorem exists_supporting_hyperplane_real {n : ℕ} (hn : 1 ≤ n) {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) {x : Fin n → ℝ} (hx : x ∉ interior C) :
    ∃ φ : Fin n → ℝ, φ ≠ 0 ∧ ∀ y ∈ closure C, dotProduct y φ ≤ dotProduct x φ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨Pi.single ⟨0, hn⟩ 1, fun h0 ↦ ?_, by simp⟩
    have h1 := congrFun h0 ⟨0, hn⟩
    simp at h1
  · have hx_cl : x ∉ interior (closure C) := by rwa [← interior_eq_interior_closure hC]
    have hseq : ∀ m : ℕ, ∃ z : Fin n → ℝ, dist z x < 1 / ((m : ℝ) + 1) ∧ z ∉ closure C := by
      intro m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      by_contra! hsub
      exact hx_cl (mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨1 / ((m : ℝ) + 1), hpos, hsub⟩))
    choose z hz_dist hz_notMem using hseq
    choose ψ hψ_norm hψ_le using
      fun m ↦ exists_unit_supporting_outside_closure hC hne (hz_notMem m)
    have hψ_mem : ∀ m, ψ m ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun m ↦ by simp [hψ_norm m]
    obtain ⟨φ, hφ_mem, k, hk_mono, hk_tend⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hψ_mem
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hnorm : ‖φ‖ = 1 := by simpa using hφ_mem
      simp [h0] at hnorm
    have hz_tend : Tendsto z atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun m ↦ (hz_dist m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    refine ⟨φ, hφ_ne, fun y hy ↦ ?_⟩
    have hlhs : Tendsto (fun m ↦ dotProduct y (ψ (k m))) atTop (𝓝 (dotProduct y φ)) :=
      continuous_dotProduct_uncurry.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hk_tend)
    have hrhs : Tendsto (fun m ↦ dotProduct (z (k m)) (ψ (k m))) atTop (𝓝 (dotProduct x φ)) :=
      continuous_dotProduct_uncurry.continuousAt.tendsto.comp
        ((hz_tend.comp hk_mono.tendsto_atTop).prodMk_nhds hk_tend)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ hψ_le (k m) y hy)

/-! ### Standard sesquilinear inner product and complex supporting hyperplanes -/

/-- The standard sesquilinear inner product $\langle x, y \rangle := \sum_{i} x_i \overline{y_i}$
on $\mathbb{C}^n$ (`Fin n → ℂ`), linear in the first argument and conjugate-linear in the second. -/
def stdInner {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, x i * star (y i)

/-- Definitional equality for `stdInner`. -/
theorem stdInner_def {n : ℕ} (x y : Fin n → ℂ) :
    stdInner x y = ∑ i : Fin n, x i * star (y i) := by
  rfl

@[grind =]
theorem stdInner_apply {n : ℕ} (x y : Fin n → ℂ) :
    stdInner x y = ∑ i : Fin n, x i * star (y i) := by
  rfl

@[simp, grind =]
theorem stdInner_zero_left {n : ℕ} (y : Fin n → ℂ) : stdInner 0 y = 0 := by simp [stdInner]

@[simp, grind =]
theorem stdInner_zero_right {n : ℕ} (x : Fin n → ℂ) : stdInner x 0 = 0 := by simp [stdInner]

@[simp, grind =]
theorem stdInner_add_left {n : ℕ} (x₁ x₂ y : Fin n → ℂ) :
    stdInner (x₁ + x₂) y = stdInner x₁ y + stdInner x₂ y := by
  simp [stdInner, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem stdInner_add_right {n : ℕ} (x y₁ y₂ : Fin n → ℂ) :
    stdInner x (y₁ + y₂) = stdInner x y₁ + stdInner x y₂ := by
  simp [stdInner, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem stdInner_neg_left {n : ℕ} (x y : Fin n → ℂ) : stdInner (-x) y = -stdInner x y := by
  simp [stdInner, Finset.sum_neg_distrib]

@[simp, grind =]
theorem stdInner_neg_right {n : ℕ} (x y : Fin n → ℂ) : stdInner x (-y) = -stdInner x y := by
  simp [stdInner, Finset.sum_neg_distrib]

@[simp, grind =]
theorem stdInner_sub_left {n : ℕ} (x₁ x₂ y : Fin n → ℂ) :
    stdInner (x₁ - x₂) y = stdInner x₁ y - stdInner x₂ y := by simp [sub_eq_add_neg]

@[simp, grind =]
theorem stdInner_sub_right {n : ℕ} (x y₁ y₂ : Fin n → ℂ) :
    stdInner x (y₁ - y₂) = stdInner x y₁ - stdInner x y₂ := by simp [sub_eq_add_neg]

@[simp, grind =]
theorem stdInner_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    stdInner (c • x) y = c * stdInner x y := by simp [stdInner, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem stdInner_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    stdInner x (c • y) = star c * stdInner x y := by
  simp only [stdInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem stdInner_real_smul_left {n : ℕ} (r : ℝ) (x y : Fin n → ℂ) :
    stdInner (r • x) y = (r : ℂ) * stdInner x y := by
  simp [stdInner, Complex.real_smul, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem stdInner_real_smul_right {n : ℕ} (r : ℝ) (x y : Fin n → ℂ) :
    stdInner x (r • y) = (r : ℂ) * stdInner x y := by
  simp only [stdInner, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem star_stdInner {n : ℕ} (x y : Fin n → ℂ) : star (stdInner x y) = stdInner y x := by
  simp [stdInner, mul_comm]

/-- Conjugating both arguments of `stdInner` conjugates the inner product. -/
theorem stdInner_conj_conj {n : ℕ} (x y : Fin n → ℂ) :
    stdInner (star x) (star y) = star (stdInner x y) := by simp [stdInner]

/-- Adjointness of coordinatewise multiplication with respect to `stdInner`:
$\langle x, y z \rangle = \langle x \overline{y}, z \rangle$. -/
theorem stdInner_mul_right {n : ℕ} (x y z : Fin n → ℂ) :
    stdInner x (y * z) = stdInner (x * star y) z := by
  simp only [stdInner, Pi.mul_apply, Pi.star_apply, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Canonical $\mathbb{R}$-linear homeomorphism $\mathbb{C}^n \simeq_{L[\mathbb{R}]}
\mathbb{R}^{n+n}$ splitting real and imaginary coordinates via `finSumFinEquiv`. -/
noncomputable def complexPiRealCLE (n : ℕ) :
    (Fin n → ℂ) ≃L[ℝ] (Fin (n + n) → ℝ) where
  toFun x := Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) ∘ finSumFinEquiv.symm
  invFun u i := Complex.equivRealProdCLM.symm
    (u (finSumFinEquiv (Sum.inl i)), u (finSumFinEquiv (Sum.inr i)))
  map_add' x y := by
    ext k; dsimp
    rcases finSumFinEquiv.symm k with i | i <;> simp
  map_smul' r x := by
    ext k; dsimp
    rcases finSumFinEquiv.symm k with i | i <;> simp
  left_inv x := by
    ext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exact Complex.equivRealProdCLM.symm_apply_apply (x i)
  right_inv u := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  continuous_toFun := continuous_pi fun k ↦ by
    dsimp
    rcases finSumFinEquiv.symm k with i | i
    · simp only [Sum.elim_inl]; fun_prop
    · simp only [Sum.elim_inr]; fun_prop
  continuous_invFun := by fun_prop

/-- Compatibility between the real part of `stdInner` on $\mathbb{C}^n$ and the real dot product
under `complexPiRealCLE`. -/
theorem re_stdInner_eq_dotProduct_complexPiRealCLE {n : ℕ} (x y : Fin n → ℂ) :
    (stdInner x y).re = dotProduct (complexPiRealCLE n x) (complexPiRealCLE n y) := by
  rw [stdInner_def, Complex.re_sum]
  symm
  calc
    dotProduct (complexPiRealCLE n x) (complexPiRealCLE n y)
      = ∑ k : Fin (n + n), complexPiRealCLE n x k * complexPiRealCLE n y k := rfl
    _ = ∑ s : Fin n ⊕ Fin n,
          complexPiRealCLE n x (finSumFinEquiv s) * complexPiRealCLE n y (finSumFinEquiv s) :=
        (Equiv.sum_comp finSumFinEquiv _).symm
    _ = (∑ i : Fin n, (x i).re * (y i).re) + ∑ i : Fin n, (x i).im * (y i).im := by
        rw [Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
          simp only [complexPiRealCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Equiv.symm_apply_apply,
            Sum.elim_inl, Sum.elim_inr]
    _ = ∑ i : Fin n, (x i * star (y i)).re := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_re]

/-- **Complex supporting hyperplane theorem**: for $n \ge 1$, a convex subset $C \subseteq
\mathbb{C}^n$, and $x \notin \mathrm{int}(C)$, there exists $\varphi \in \mathbb{C}^n \setminus
\{0\}$ such that $\mathrm{Re}\,\langle y, \varphi \rangle \le \mathrm{Re}\,\langle x, \varphi
\rangle$ for all $y \in \overline{C}$. -/
theorem exists_supporting_hyperplane_complex {n : ℕ} (hn : 1 ≤ n) {C : Set (Fin n → ℂ)}
    (hC : Convex ℝ C) {x : Fin n → ℂ} (hx : x ∉ interior C) :
    ∃ φ : Fin n → ℂ, φ ≠ 0 ∧
      ∀ y ∈ closure C, (stdInner y φ).re ≤ (stdInner x φ).re := by
  let e := complexPiRealCLE n
  have hn2 : 1 ≤ n + n := by omega
  have hC' : Convex ℝ (e '' C) := hC.linear_image e.toLinearMap
  have hx' : e x ∉ interior (e '' C) := by
    change e.toHomeomorph x ∉ interior (e.toHomeomorph '' C)
    rw [← e.toHomeomorph.image_interior C]
    exact fun hmem ↦ hx ((e.injective.mem_set_image).mp hmem)
  obtain ⟨ψ, hψ_ne, hψ_le⟩ := exists_supporting_hyperplane_real hn2 hC' hx'
  refine ⟨e.symm ψ, fun h0 ↦ hψ_ne (by simpa using congrArg e h0), fun y hy ↦ ?_⟩
  rw [re_stdInner_eq_dotProduct_complexPiRealCLE, re_stdInner_eq_dotProduct_complexPiRealCLE,
    e.apply_symm_apply]
  have hy' : e y ∈ closure (e '' C) := by
    change e.toHomeomorph y ∈ closure (e.toHomeomorph '' C)
    rw [← e.toHomeomorph.image_closure C]
    exact mem_image_of_mem e.toHomeomorph hy
  exact hψ_le (e y) hy'

end Papers.arxiv_1509_09200
