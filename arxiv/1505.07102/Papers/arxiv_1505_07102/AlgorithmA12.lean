module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Farooq and Abdellah Salhi,
   "A New Lanczos-type Algorithm for Systems of Linear Equations", arXiv:1505.07102 (v1),
   https://arxiv.org/abs/1505.07102 (Journal of Prime Research in Mathematics 10 (2015),
   106-121). Original paper copyright (c) 2015 Muhammad Farooq and Abdellah Salhi, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1505_07102.RecurrenceA12
public import Papers.arxiv_1505_07102.TestProblems

/-!
# Algorithm $A_{12}$, Stopping Soundness, and Benchmark Verification

This module formalizes Section 3.2 and the `Algorithm A_{12}` benchmark runs of Section 4 of
Muhammad Farooq and Abdellah Salhi, *"A New Lanczos-type Algorithm for Systems of Linear
Equations"* (`arXiv:1505.07102v1`): the iterative solver `a12Seq` and tolerance-guarded runner
`a12Run`, residual invariants, Petrov–Galerkin realization, exact $n$-step and Krylov-grade
termination, the line-475 pseudocode transcription counterexample on $H_3$, and multi-step
exact-arithmetic benchmarks on `hilbertMatrix ℝ 3` and `convDiffBlock 4 (1 / 5)`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1505_07102`:

* `a12Seq`, `a12Run`, `A12NonBreakdown`, `a12Seq_linearResidual`, `a12Seq_exists_fop`,
  `a12Seq_isLanczosIterate`, `a12Seq_eq_lanczosIterateOfPoly_formalOrthogPoly`,
  `a12Seq_exact_at_dim`, `a12Seq_exact_at_krylov_finrank`, `a12Run_eq_a12Seq_of_forall_le`,
  `a12Run_linearResidual`, `a12Run_norm_linearResidual_lt`.
* `paperAlg2ShiftedStep3`, `erratum_alg2_line475_hilbert_counterexample`,
  `a12Seq_hilbertMatrix_three_exact`, `a12Seq_convDiffBlock_four_exact`.

## Source correspondence

* `08-Farooq.tex` (`arXiv:1505.07102v1`):
  * Section 3.2 (lines 454–497, Algorithm 2 `Algorithm A_{12}`): `a12Seq`, `a12Run`,
    `A12NonBreakdown`, `a12Seq_linearResidual`, `a12Seq_isLanczosIterate`, `a12Seq_exact_at_dim`,
    `a12Seq_exact_at_krylov_finrank`, `a12Run_linearResidual`, `a12Run_norm_linearResidual_lt`.
  * Section 4.1–4.2 (lines 503–609): `a12Seq_hilbertMatrix_three_exact`,
    `erratum_alg2_line475_hilbert_counterexample`, `a12Seq_convDiffBlock_four_exact`.

## Formalization notes

In Section 3.2 (`Algorithm 2`, lines 473–475 of `08-Farooq.tex`), the pseudocode writes
`q_1 = A r_{k-1}, q_2 = A q_1, q_3 = A r_{k-2}` instead of the vectors
`q_1 = A r_{k-2}, q_2 = A q_1, q_3 = A r_{k-3}` required by Eqs. (37)–(38),
and tests `‖r_k‖ ≥ ε` at `k = 3` before `r_3` is computed. `a12Seq` and `a12Run`
formalize the consistent Section 3.1 update, while `erratum_alg2_line475_hilbert_counterexample`
witnesses the discrepancy of the shifted line-475 update on $H_3$ (see `README.md`).
-/

public section

noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace Papers.arxiv_1505_07102

section AlgorithmA12

private def a12StepA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (r₂ r₃ : EuclideanSpace ℝ (Fin n)) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂
  let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 3)) y) r₃
  let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₂
  let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₃
  let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₂
  let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₃
  let s := inner ℝ ((Aᵀ.toEuclideanLin ^ (k + 1)) y) r₂
  let t := inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₃
  let Fₖ := -a₁₁ / a₁₃; let b₁ := -a₂₁ - a₂₃ * Fₖ; let b₂ := -a₃₁ - a₃₃ * Fₖ
  let b₃ := -s - t * Fₖ; let Δₖ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
  let Bₖ := (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δₖ
  let Gₖ := (b₁ - a₁₁ * Bₖ) / a₁₃; let Cₖ := (b₂ - a₂₁ * Bₖ - a₂₃ * Gₖ) / a₁₁
  (1 / (Cₖ + Gₖ), Bₖ, Cₖ, Fₖ, Gₖ)

private def a12StepGuards {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (r₂ r₃ : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ × ℝ :=
  let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂
  let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 3)) y) r₃
  let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₂
  let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₃
  let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₂
  let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₃
  (a₁₁, a₁₃, a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁))

private def a12State {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : ℕ →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  | 0 =>
    let r₀ := A.linearResidual b x₀; let p := A.toEuclideanLin r₀; let p₁ := A.toEuclideanLin p
    let c₀ := inner ℝ y r₀; let c₁ := inner ℝ y p
    let c₂ := inner ℝ y p₁; let c₃ := inner ℝ y (A.toEuclideanLin p₁)
    let δ := c₁ * c₃ - c₂ ^ 2; let α := (c₀ * c₃ - c₁ * c₂) / δ; let β := (c₀ * c₂ - c₁ ^ 2) / δ
    ((x₀, r₀), (x₀ + (c₀ / c₁) • r₀, r₀ - (c₀ / c₁) • p),
      (x₀ + α • r₀ - β • p, r₀ - α • p + β • p₁))
  | m + 1 =>
    let prev := a12State A b x₀ y m; let p := a12StepA A y (m + 3) prev.2.1.2 prev.1.2
    (prev.2.1, prev.2.2,
      (a12IterateUpdate A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        prev.2.1.1 prev.1.1 prev.2.1.2 prev.1.2,
       a12ResidualUpdate A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 prev.2.1.2 prev.1.2))

/-- The repaired iterate-residual sequence `(xₖ, rₖ)` generated by Algorithm $A_{12}$. -/
def a12Seq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (a12State A b x₀ y 0).1 | 1 => (a12State A b x₀ y 0).2.1
  | 2 => (a12State A b x₀ y 0).2.2 | m + 3 => (a12State A b x₀ y (m + 1)).2.2

/-- Step-`0` equation for `a12Seq`. -/
@[simp, grind =] theorem a12Seq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : a12Seq A b x₀ y 0 = (x₀, A.linearResidual b x₀) := by rfl

/-- Step-`1` equation for `a12Seq`. -/
theorem a12Seq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    let r₀ := A.linearResidual b x₀; let c₀ := lanczosMoment A y r₀ 0
    let c₁ := lanczosMoment A y r₀ 1
    a12Seq A b x₀ y 1 = (x₀ + (c₀ / c₁) • r₀, r₀ - (c₀ / c₁) • A.toEuclideanLin r₀) := by
  dsimp only; rw [lanczosMoment_zero, lanczosMoment_eq_inner_pow, pow_one]; rfl

/-- Step-`2` equation for `a12Seq`. -/
theorem a12Seq_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    let r₀ := A.linearResidual b x₀
    let c₀ := lanczosMoment A y r₀ 0; let c₁ := lanczosMoment A y r₀ 1
    let c₂ := lanczosMoment A y r₀ 2; let c₃ := lanczosMoment A y r₀ 3
    let δ := c₁ * c₃ - c₂ ^ 2; let α := (c₀ * c₃ - c₁ * c₂) / δ; let β := (c₀ * c₂ - c₁ ^ 2) / δ
    a12Seq A b x₀ y 2 = (x₀ + α • r₀ - β • A.toEuclideanLin r₀,
        r₀ - α • A.toEuclideanLin r₀ + β • (A.toEuclideanLin ^ 2) r₀) := by
  dsimp only; rw [lanczosMoment_zero, lanczosMoment_eq_inner_pow, lanczosMoment_eq_inner_pow,
    lanczosMoment_eq_inner_pow, pow_one, pow_two,
    show (A.toEuclideanLin ^ 3) (A.linearResidual b x₀) =
      A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin (A.linearResidual b x₀))) by
      rw [pow_succ', mul_apply_eq_comp, pow_two, mul_apply_eq_comp]]
  simp only [a12Seq, a12State, pow_two, mul_apply_eq_comp]

private lemma a12State_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    (a12State A b x₀ y m).1 = a12Seq A b x₀ y m ∧
      (a12State A b x₀ y m).2.1 = a12Seq A b x₀ y (m + 1) ∧
      (a12State A b x₀ y m).2.2 = a12Seq A b x₀ y (m + 2) := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih => exact ⟨ih.2.1, ih.2.2, rfl⟩

private lemma a12Seq_add_three_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    a12Seq A b x₀ y (m + 3) =
      let p := a12StepA A y (m + 3) (a12Seq A b x₀ y (m + 1)).2 (a12Seq A b x₀ y m).2
      (a12IterateUpdate A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          (a12Seq A b x₀ y (m + 1)).1 (a12Seq A b x₀ y m).1
          (a12Seq A b x₀ y (m + 1)).2 (a12Seq A b x₀ y m).2,
        a12ResidualUpdate A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          (a12Seq A b x₀ y (m + 1)).2 (a12Seq A b x₀ y m).2) := by
  have hsh := a12State_shift A b x₀ y m
  change (a12State A b x₀ y (m + 1)).2.2 = _
  dsimp only [a12State]; rw [hsh.1, hsh.2.1]

/-- Step-$(m + 3)$ recurrence equation for `a12Seq`. -/
theorem a12Seq_add_three {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    let x₂ := (a12Seq A b x₀ y (m + 1)).1; let r₂ := (a12Seq A b x₀ y (m + 1)).2
    let x₃ := (a12Seq A b x₀ y m).1; let r₃ := (a12Seq A b x₀ y m).2
    let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 1)) y) r₂
    let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ m) y) r₃
    let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 2)) y) r₂
    let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 1)) y) r₃
    let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 3)) y) r₂
    let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 2)) y) r₃
    let s := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 4)) y) r₂
    let t := inner ℝ ((Aᵀ.toEuclideanLin ^ (m + 3)) y) r₃
    let Fₖ := -a₁₁ / a₁₃; let b₁ := -a₂₁ - a₂₃ * Fₖ; let b₂ := -a₃₁ - a₃₃ * Fₖ
    let b₃ := -s - t * Fₖ; let Δₖ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
    let Bₖ := (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δₖ
    let Gₖ := (b₁ - a₁₁ * Bₖ) / a₁₃; let Cₖ := (b₂ - a₂₁ * Bₖ - a₂₃ * Gₖ) / a₁₁
    a12Seq A b x₀ y (m + 3) = (a12IterateUpdate A (1 / (Cₖ + Gₖ)) Bₖ Cₖ Fₖ Gₖ x₂ x₃ r₂ r₃,
      a12ResidualUpdate A (1 / (Cₖ + Gₖ)) Bₖ Cₖ Fₖ Gₖ r₂ r₃) := by
  dsimp only; rw [a12Seq_add_three_step]; dsimp only [a12StepA]
  rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega]

private def a12RunAux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0, k => a12Seq A b x₀ y k
  | steps + 1, k =>
    let cur := a12Seq A b x₀ y k; if ‖cur.2‖ < ε then cur else a12RunAux A b x₀ y ε steps (k + 1)

/-- Bounded-step execution of Algorithm $A_{12}$ starting at $k = 0$ and stopping early as soon as
$\|r_k\| < \varepsilon$. -/
def a12Run {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := a12RunAux A b x₀ y ε maxSteps 0

theorem a12Run_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) :
    a12Run A b x₀ y ε maxSteps =
      Nat.rec (fun k ↦ a12Seq A b x₀ y k)
        (fun _ rec k ↦ let cur := a12Seq A b x₀ y k; if ‖cur.2‖ < ε then cur else rec (k + 1))
        maxSteps 0 := by
  have haux : ∀ s k : ℕ, a12RunAux A b x₀ y ε s k =
      Nat.rec (fun k ↦ a12Seq A b x₀ y k)
        (fun _ rec k ↦ let cur := a12Seq A b x₀ y k; if ‖cur.2‖ < ε then cur else rec (k + 1))
        s k := fun s ↦ by
    induction s with
    | zero => intro k; rfl
    | succ s ih =>
      intro k
      change (if ‖(a12Seq A b x₀ y k).2‖ < ε then a12Seq A b x₀ y k
        else a12RunAux A b x₀ y ε s (k + 1)) = _; rw [ih (k + 1)]
  exact haux maxSteps 0

@[simp, grind =] theorem a12Run_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    a12Run A b x₀ y ε 0 = a12Seq A b x₀ y 0 := by rfl

/-- Non-breakdown predicate for Algorithm $A_{12}$ up to step $k$, recording nonzero denominators at
steps $1$, $2$, and every $3 \le j \le k$. -/
def A12NonBreakdown {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  let r₀ := A.linearResidual b x₀
  (1 ≤ k → lanczosMoment A y r₀ 1 ≠ 0) ∧
  (2 ≤ k → lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 3 - lanczosMoment A y r₀ 2 ^ 2 ≠ 0) ∧
  (∀ j : ℕ, 3 ≤ j → j ≤ k →
    let r₂ := (a12Seq A b x₀ y (j - 2)).2; let r₃ := (a12Seq A b x₀ y (j - 3)).2
    let p := a12StepA A y j r₂ r₃; let g := a12StepGuards A y j r₂ r₃
    g.1 ≠ 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 ≠ 0 ∧ p.2.2.1 + p.2.2.2.2 ≠ 0)

theorem a12NonBreakdown_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    A12NonBreakdown A b x₀ y k ↔
      (1 ≤ k → lanczosMoment A y (A.linearResidual b x₀) 1 ≠ 0) ∧
      (2 ≤ k → lanczosMoment A y (A.linearResidual b x₀) 1 *
          lanczosMoment A y (A.linearResidual b x₀) 3 -
        lanczosMoment A y (A.linearResidual b x₀) 2 ^ 2 ≠ 0) ∧
      (∀ j : ℕ, 3 ≤ j → j ≤ k →
        let r₂ := (a12Seq A b x₀ y (j - 2)).2; let r₃ := (a12Seq A b x₀ y (j - 3)).2
        let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 2)) y) r₂
        let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 3)) y) r₃
        let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 1)) y) r₂
        let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 2)) y) r₃
        let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ j) y) r₂
        let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 1)) y) r₃
        let Fⱼ := -a₁₁ / a₁₃; let b₁ := -a₂₁ - a₂₃ * Fⱼ; let b₂ := -a₃₁ - a₃₃ * Fⱼ
        let b₃ := -inner ℝ ((Aᵀ.toEuclideanLin ^ (j + 1)) y) r₂ -
          inner ℝ ((Aᵀ.toEuclideanLin ^ j) y) r₃ * Fⱼ
        let Δⱼ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
        let Bⱼ := (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δⱼ
        let Gⱼ := (b₁ - a₁₁ * Bⱼ) / a₁₃; let Cⱼ := (b₂ - a₂₁ * Bⱼ - a₂₃ * Gⱼ) / a₁₁
        a₁₁ ≠ 0 ∧ a₁₃ ≠ 0 ∧ Δⱼ ≠ 0 ∧ Cⱼ + Gⱼ ≠ 0) := by rfl

@[simp, grind =] theorem a12NonBreakdown_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    A12NonBreakdown A b x₀ y k ↔
      (1 ≤ k → lanczosMoment A y (A.linearResidual b x₀) 1 ≠ 0) ∧
      (2 ≤ k → lanczosMoment A y (A.linearResidual b x₀) 1 *
          lanczosMoment A y (A.linearResidual b x₀) 3 -
        lanczosMoment A y (A.linearResidual b x₀) 2 ^ 2 ≠ 0) ∧
      (∀ j : ℕ, 3 ≤ j → j ≤ k →
        let r₂ := (a12Seq A b x₀ y (j - 2)).2; let r₃ := (a12Seq A b x₀ y (j - 3)).2
        let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 2)) y) r₂
        let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 3)) y) r₃
        let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 1)) y) r₂
        let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 2)) y) r₃
        let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ j) y) r₂
        let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ (j - 1)) y) r₃
        let Fⱼ := -a₁₁ / a₁₃; let b₁ := -a₂₁ - a₂₃ * Fⱼ; let b₂ := -a₃₁ - a₃₃ * Fⱼ
        let b₃ := -inner ℝ ((Aᵀ.toEuclideanLin ^ (j + 1)) y) r₂ -
          inner ℝ ((Aᵀ.toEuclideanLin ^ j) y) r₃ * Fⱼ
        let Δⱼ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
        let Bⱼ := (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δⱼ
        let Gⱼ := (b₁ - a₁₁ * Bⱼ) / a₁₃; let Cⱼ := (b₂ - a₂₁ * Bⱼ - a₂₃ * Gⱼ) / a₁₁
        a₁₁ ≠ 0 ∧ a₁₃ ≠ 0 ∧ Δⱼ ≠ 0 ∧ Cⱼ + Gⱼ ≠ 0) := by rfl

/-- At iteration index $0$, `A12NonBreakdown` holds vacuously for every system and seed. -/
theorem a12NonBreakdown_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : A12NonBreakdown A b x₀ y 0 :=
  ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega), fun _ h3 h0 ↦ absurd (h3.trans h0)
    (by omega)⟩

/-- Monotonicity of `A12NonBreakdown` to smaller step indices $j \le k$. -/
theorem A12NonBreakdown.mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    (hk : A12NonBreakdown A b x₀ y k) : A12NonBreakdown A b x₀ y j :=
  ⟨fun hj1 ↦ hk.1 (hj1.trans hjk), fun hj2 ↦ hk.2.1 (hj2.trans hjk),
   fun m hm3 hmj ↦ hk.2.2 m hm3 (hmj.trans hjk)⟩

private lemma a12StepA_eq_coeffs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ P₃ : ℝ[X]) {r₂ r₃ : EuclideanSpace ℝ (Fin n)}
    (hr₂ : r₂ = (aeval A.toEuclideanLin P₂) r₀) (hr₃ : r₃ = (aeval A.toEuclideanLin P₃) r₀) :
    let c := lanczosFunctional A y r₀
    a12StepA A y k r₂ r₃ = (a12CoeffA c k P₂ P₃, a12CoeffB c k P₂ P₃,
      a12CoeffC c k P₂ P₃, a12CoeffF c k P₂ P₃, a12CoeffG c k P₂ P₃) := by
  have hm (m : ℕ) (r : EuclideanSpace ℝ (Fin n)) (P : ℝ[X])
      (hr : r = (aeval A.toEuclideanLin P) r₀) :
      inner ℝ ((Aᵀ.toEuclideanLin ^ m) y) r = lanczosFunctional A y r₀ (X ^ m * P) := by
    rw [hr, lanczosFunctional_X_pow_mul]
  dsimp only [a12StepA]
  rw [hm (k - 2) r₂ P₂ hr₂, hm (k - 3) r₃ P₃ hr₃, hm (k - 1) r₂ P₂ hr₂, hm (k - 2) r₃ P₃ hr₃,
      hm k r₂ P₂ hr₂, hm (k - 1) r₃ P₃ hr₃, hm (k + 1) r₂ P₂ hr₂, hm k r₃ P₃ hr₃,
      a12CoeffA_def, a12CoeffC_def, a12CoeffG_def,
      a12CoeffB_def, a12CoeffF_def, a12Delta_def]
  simp only [a12Rhs_zero, a12Rhs_one, a12Rhs_two, mul_comm]

private lemma a12StepGuards_eq_coeffs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ P₃ : ℝ[X]) {r₂ r₃ : EuclideanSpace ℝ (Fin n)}
    (hr₂ : r₂ = (aeval A.toEuclideanLin P₂) r₀) (hr₃ : r₃ = (aeval A.toEuclideanLin P₃) r₀) :
    let c := lanczosFunctional A y r₀
    a12StepGuards A y k r₂ r₃ =
      (c (X ^ (k - 2) * P₂), c (X ^ (k - 3) * P₃), a12Delta c k P₂ P₃) := by
  have hm (m : ℕ) (r : EuclideanSpace ℝ (Fin n)) (P : ℝ[X])
      (hr : r = (aeval A.toEuclideanLin P) r₀) :
      inner ℝ ((Aᵀ.toEuclideanLin ^ m) y) r = lanczosFunctional A y r₀ (X ^ m * P) := by
    rw [hr, lanczosFunctional_X_pow_mul]
  dsimp only [a12StepGuards]
  rw [hm (k - 2) r₂ P₂ hr₂, hm (k - 3) r₃ P₃ hr₃, hm (k - 1) r₂ P₂ hr₂, hm (k - 2) r₃ P₃ hr₃,
      hm k r₂ P₂ hr₂, hm (k - 1) r₃ P₃ hr₃, a12Delta_def]

/-- Residual invariant: under `A12NonBreakdown A b x₀ y k`, the second component of
`a12Seq A b x₀ y k` equals the true linear residual `A.linearResidual b (a12Seq ...).1`. -/
theorem a12Seq_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hnb : A12NonBreakdown A b x₀ y k) :
    (a12Seq A b x₀ y k).2 = A.linearResidual b (a12Seq A b x₀ y k).1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | _ | m
    · simp
    · rw [a12Seq_one]; dsimp only
      conv_rhs => rw [linearResidual_def, map_add, map_smul, sub_add_eq_sub_sub,
        ← linearResidual_def]
    · rw [a12Seq_two]; dsimp only
      rw [show (A.toEuclideanLin ^ 2) (A.linearResidual b x₀) =
        A.toEuclideanLin (A.toEuclideanLin (A.linearResidual b x₀)) by
        rw [pow_two, mul_apply_eq_comp],
        linearResidual_def (x := x₀ + _ - _), map_sub, map_add, map_smul, map_smul,
        linearResidual_def (x := x₀)]; abel
    · have hCG : (a12StepA A y (m + 3) (a12Seq A b x₀ y (m + 1)).2
            (a12Seq A b x₀ y m).2).2.2.1 +
          (a12StepA A y (m + 3) (a12Seq A b x₀ y (m + 1)).2
            (a12Seq A b x₀ y m).2).2.2.2.2 ≠ 0 := by
        simpa [Nat.add_sub_cancel] using (hnb.2.2 (m + 3) (by omega) le_rfl).2.2.2
      rw [a12Seq_add_three_step]; dsimp only
      exact (linearResidual_a12IterateUpdate A (one_div_mul_cancel hCG)
        (ih (m + 1) (by omega) (hnb.mono (by omega)))
        (ih m (by omega) (hnb.mono (by omega)))).symm

/-- Existence of a formal orthogonal polynomial realizing each step of `a12Seq` under
`A12NonBreakdown`. -/
theorem a12Seq_exists_fop {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hnb : A12NonBreakdown A b x₀ y k) :
    let r₀ := A.linearResidual b x₀; let c := lanczosFunctional A y r₀
    ∃ Pₖ : ℝ[X], IsFormalOrthogPoly c k Pₖ ∧
      (a12Seq A b x₀ y k).2 = (aeval A.toEuclideanLin Pₖ) r₀ ∧
      (a12Seq A b x₀ y k).1 = lanczosIterateOfPoly A b x₀ Pₖ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    dsimp only; set r₀ := A.linearResidual b x₀; set c := lanczosFunctional A y r₀
    rcases k with _ | _ | _ | m
    · exact ⟨1, isFormalOrthogPoly_zero_iff.mpr rfl, by simp [r₀], by simp⟩
    · have hc₁ : lanczosMoment A y r₀ 1 ≠ 0 := hnb.1 le_rfl
      have hH₁ : hankelDet1 c 1 ≠ 0 := by simpa [hankelDet1_one, c] using hc₁
      refine ⟨formalOrthogPoly c 1, isFormalOrthogPoly_formalOrthogPoly hH₁, ?_, ?_⟩
      · have hres := linearResidual_formalOrthogPoly_one A b x₀ y hc₁; dsimp only at hres
        rw [← linearResidual_lanczosIterateOfPoly A b x₀
          (isFormalOrthogPoly_formalOrthogPoly hH₁).eval_zero, hres, a12Seq_one]
      · have hit := lanczosIterateOfPoly_formalOrthogPoly_one A b x₀ y hc₁; dsimp only at hit
        rw [hit, a12Seq_one]
    · have hδ : lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 3 -
          lanczosMoment A y r₀ 2 ^ 2 ≠ 0 := hnb.2.1 le_rfl
      have hH₂ : hankelDet1 c 2 ≠ 0 := by simpa [hankelDet1_two, c] using hδ
      refine ⟨formalOrthogPoly c 2, isFormalOrthogPoly_formalOrthogPoly hH₂, ?_, ?_⟩
      · have hres := linearResidual_formalOrthogPoly_two A b x₀ y hδ; dsimp only at hres
        rw [← linearResidual_lanczosIterateOfPoly A b x₀
          (isFormalOrthogPoly_formalOrthogPoly hH₂).eval_zero, hres, a12Seq_two]
      · have hit := lanczosIterateOfPoly_formalOrthogPoly_two A b x₀ y hδ; dsimp only at hit
        rw [hit, a12Seq_two]
    · have hk3 : 3 ≤ m + 3 := by omega
      rcases ih (m + 1) (by omega) (hnb.mono (by omega)) with ⟨P₂, hP₂, hr₂, hx₂⟩
      rcases ih m (by omega) (hnb.mono (by omega)) with ⟨P₃, hP₃, hr₃, hx₃⟩
      have hpar := a12StepA_eq_coeffs A y r₀ (m + 3) P₂ P₃ hr₂ hr₃
      have hgd := a12StepGuards_eq_coeffs A y r₀ (m + 3) P₂ P₃ hr₂ hr₃
      dsimp only at hpar hgd
      have hguard := hnb.2.2 (m + 3) hk3 le_rfl; dsimp only at hguard
      rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, hgd, hpar] at hguard
      rcases hguard with ⟨ha11, ha13, hΔ, hCG⟩; dsimp only at ha11 ha13 hΔ hCG
      have hk_fop : IsFormalOrthogPoly c (m + 3) (a12NextPoly c (m + 3) P₂ P₃) :=
        isFormalOrthogPoly_a12NextPoly hk3 (by simpa using hP₂) (by simpa using hP₃)
          (by simpa using ha11) (by simpa using ha13) hΔ hCG
      refine ⟨a12NextPoly c (m + 3) P₂ P₃, hk_fop, ?_, ?_⟩
      · rw [a12Seq_add_three_step, hpar]; dsimp only
        rw [a12NextPoly_def, aeval_a12Poly_apply, hr₂, hr₃]
      · rw [a12Seq_add_three_step, hpar]; dsimp only
        set Aₖ := a12CoeffA c (m + 3) P₂ P₃
        set Bₖ := a12CoeffB c (m + 3) P₂ P₃
        set Cₖ := a12CoeffC c (m + 3) P₂ P₃
        set Fₖ := a12CoeffF c (m + 3) P₂ P₃
        set Gₖ := a12CoeffG c (m + 3) P₂ P₃
        have hACG : Aₖ * (Cₖ + Gₖ) = 1 := by
          rw [show Aₖ = a12CoeffA c (m + 3) P₂ P₃ from rfl,
            a12CoeffA_def, one_div_mul_cancel hCG]
        have hfac (P : ℝ[X]) (hP0 : P.eval 0 = 1) : X * (1 - P).divX = 1 - P := by
          have hd := X_mul_divX_add (1 - P)
          have hc : (1 - P).coeff 0 = 0 := by
            rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, hP0, sub_self]
          rwa [hc, C_0, add_zero] at hd
        have hq_id : (1 - a12NextPoly c (m + 3) P₂ P₃).divX =
            C Aₖ * (C Cₖ * (1 - P₂).divX + C Gₖ * (1 - P₃).divX -
              (X * P₂ + C Bₖ * P₂ + C Fₖ * P₃)) := by
          refine mul_right_injective₀ X_ne_zero ?_; dsimp only
          rw [hfac _ hk_fop.eval_zero, a12NextPoly_def, a12Poly_def]
          have hC_ac : C Aₖ * (C Cₖ + C Gₖ) = 1 := by rw [← map_add, ← map_mul, hACG, map_one]
          calc
            1 - C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Fₖ * X + C Gₖ) * P₃)
                = C Aₖ * (C Cₖ + C Gₖ) -
                    C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Fₖ * X + C Gₖ) * P₃) := by
                  rw [hC_ac]
            _ = C Aₖ * (C Cₖ * (1 - P₂) + C Gₖ * (1 - P₃) -
                  X * (X * P₂ + C Bₖ * P₂ + C Fₖ * P₃)) := by ring
            _ = C Aₖ * (C Cₖ * (X * (1 - P₂).divX) + C Gₖ * (X * (1 - P₃).divX) -
                  X * (X * P₂ + C Bₖ * P₂ + C Fₖ * P₃)) := by
                  rw [hfac _ hP₂.eval_zero, hfac _ hP₃.eval_zero]
            _ = X * (C Aₖ * (C Cₖ * (1 - P₂).divX + C Gₖ * (1 - P₃).divX -
                  (X * P₂ + C Bₖ * P₂ + C Fₖ * P₃))) := by ring
        rw [a12IterateUpdate_def, hx₂, hx₃, hr₂, hr₃,
          lanczosIterateOfPoly_def, lanczosIterateOfPoly_def, lanczosIterateOfPoly_def, hq_id]
        simp only [map_mul, map_sub, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, mul_apply_eq_comp, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.smul_apply]
        have hx0 : x₀ = (Aₖ * (Cₖ + Gₖ)) • x₀ := by rw [hACG, one_smul]
        conv_rhs => lhs; rw [hx0]
        change Aₖ • (Cₖ • (x₀ + (aeval A.toEuclideanLin (1 - P₂).divX) r₀) +
            Gₖ • (x₀ + (aeval A.toEuclideanLin (1 - P₃).divX) r₀) -
            (A.toEuclideanLin ((aeval A.toEuclideanLin P₂) r₀) +
              Bₖ • (aeval A.toEuclideanLin P₂) r₀ + Fₖ • (aeval A.toEuclideanLin P₃) r₀)) =
          (Aₖ * (Cₖ + Gₖ)) • x₀ +
            Aₖ • (Cₖ • (aeval A.toEuclideanLin (1 - P₂).divX) r₀ +
              Gₖ • (aeval A.toEuclideanLin (1 - P₃).divX) r₀ -
              (A.toEuclideanLin ((aeval A.toEuclideanLin P₂) r₀) +
                Bₖ • (aeval A.toEuclideanLin P₂) r₀ + Fₖ • (aeval A.toEuclideanLin P₃) r₀))
        module

/-- Petrov–Galerkin realization: under `A12NonBreakdown A b x₀ y k`, `(a12Seq A b x₀ y k).1` is a
Petrov–Galerkin Lanczos iterate `IsLanczosIterate A b x₀ y k`. -/
theorem a12Seq_isLanczosIterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hnb : A12NonBreakdown A b x₀ y k) :
    IsLanczosIterate A b x₀ y k (a12Seq A b x₀ y k).1 := by
  rcases a12Seq_exists_fop A b x₀ y k hnb with ⟨Pₖ, hPₖ, -, hxₖ⟩
  rw [hxₖ]; exact isLanczosIterate_lanczosIterateOfPoly A b x₀ y hPₖ

/-- Uniqueness bridge: under `A12NonBreakdown A b x₀ y k` and $H_k^{(1)} \ne 0$,
`(a12Seq A b x₀ y k).1` coincides with `lanczosIterateOfPoly A b x₀ (formalOrthogPoly c k)`. -/
theorem a12Seq_eq_lanczosIterateOfPoly_formalOrthogPoly {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hnb : A12NonBreakdown A b x₀ y k)
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k ≠ 0) :
    (a12Seq A b x₀ y k).1 = lanczosIterateOfPoly A b x₀
      (formalOrthogPoly (lanczosFunctional A y (A.linearResidual b x₀)) k) :=
  eq_lanczosIterateOfPoly_of_isLanczosIterate hH (a12Seq_isLanczosIterate A b x₀ y k hnb)

/-- Exact-arithmetic $n$-step termination of Algorithm $A_{12}$: if `A12NonBreakdown A b x₀ y n`
and $H_n^{(1)} \ne 0$, then $(a12Seq\, A\, b\, x_0\, y\, n).2 = 0$ and $A x_n = b$. -/
theorem a12Seq_exact_at_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (hnb : A12NonBreakdown A b x₀ y n)
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) n ≠ 0) :
    (a12Seq A b x₀ y n).2 = 0 ∧ A.toEuclideanLin (a12Seq A b x₀ y n).1 = b := by
  have hex := lanczosIterate_exact_at_dim hH (a12Seq_isLanczosIterate A b x₀ y n hnb)
  exact ⟨(a12Seq_linearResidual A b x₀ y n hnb).trans hex.2.1, hex.2.2⟩

/-- Early exact termination of Algorithm $A_{12}$ at the Krylov grade
$d = \dim_{\mathbb{R}} K_A(b - A x_0)$ when `IsUnit A`, `A12NonBreakdown A b x₀ y d`, and
$H_d^{(1)} \ne 0$. -/
theorem a12Seq_exact_at_krylov_finrank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hA : IsUnit A)
    (hnb : A12NonBreakdown A b x₀ y
      (Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀))))
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀))
      (Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀))) ≠
        0) :
    let d :=
      Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀))
    d ≤ n ∧ (a12Seq A b x₀ y d).2 = 0 ∧ A.toEuclideanLin (a12Seq A b x₀ y d).1 = b := by
  dsimp only
  rcases lanczosIterate_exact_at_krylov_finrank hA hH (a12Seq_isLanczosIterate A b x₀ y _ hnb) with
    ⟨hd, hr0, hAx⟩
  exact ⟨hd, (a12Seq_linearResidual A b x₀ y _ hnb).trans hr0, hAx⟩

private lemma a12RunAux_exists_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ∀ steps k : ℕ, ∃ j, k ≤ j ∧ j ≤ k + steps ∧ a12RunAux A b x₀ y ε steps k = a12Seq A b x₀ y j
  | 0, k => ⟨k, le_rfl, by omega, rfl⟩
  | steps + 1, k => by
    unfold a12RunAux; dsimp only; split_ifs
    · exact ⟨k, le_rfl, by omega, rfl⟩
    · rcases a12RunAux_exists_le A b x₀ y ε steps (k + 1) with ⟨j, _, _, heq⟩
      exact ⟨j, by omega, by omega, heq⟩

private lemma a12RunAux_eq_of_forall_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ∀ steps k : ℕ, (∀ j, k ≤ j → j < k + steps → ε ≤ ‖(a12Seq A b x₀ y j).2‖) →
      a12RunAux A b x₀ y ε steps k = a12Seq A b x₀ y (k + steps)
  | 0, _, _ => rfl
  | steps + 1, k, hge => by
    unfold a12RunAux; dsimp only
    rw [ite_eq_right (not_lt_of_ge (hge k le_rfl (by omega))),
      a12RunAux_eq_of_forall_le A b x₀ y ε steps (k + 1)
        (fun j _ _ ↦ hge j (by omega) (by omega))]
    congr 1; omega

private lemma a12RunAux_norm_lt_of_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ∀ steps k : ℕ, (∃ j, k ≤ j ∧ j ≤ k + steps ∧ ‖(a12Seq A b x₀ y j).2‖ < ε) →
      ‖(a12RunAux A b x₀ y ε steps k).2‖ < ε
  | 0, k, ⟨j, _, _, hlt⟩ => by
    obtain rfl : j = k := by omega
    simpa [a12RunAux] using hlt
  | steps + 1, k, ⟨j, hkj, _, hlt⟩ => by
    unfold a12RunAux; dsimp only; split_ifs with hk
    · exact hk
    · refine a12RunAux_norm_lt_of_exists A b x₀ y ε steps (k + 1) ⟨j, ?_, by omega, hlt⟩
      rcases eq_or_lt_of_le hkj with rfl | _
      · exact absurd hlt hk
      · omega

/-- Whenever all intermediate residual norms strictly before `maxSteps` are at least `ε`, `a12Run`
executes through step `maxSteps` and agrees with `a12Seq`. -/
theorem a12Run_eq_a12Seq_of_forall_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ)
    (hge : ∀ j < maxSteps, ε ≤ ‖(a12Seq A b x₀ y j).2‖) :
    a12Run A b x₀ y ε maxSteps = a12Seq A b x₀ y maxSteps := by
  simpa [a12Run] using a12RunAux_eq_of_forall_le A b x₀ y ε maxSteps 0 fun j _ hj ↦
    hge j (by omega)

/-- Residual invariant for `a12Run`: under `A12NonBreakdown A b x₀ y maxSteps`, the returned
state `(x, r)` satisfies `r = b - A x`. -/
theorem a12Run_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ)
    (hnb : A12NonBreakdown A b x₀ y maxSteps) :
    (a12Run A b x₀ y ε maxSteps).2 = A.linearResidual b (a12Run A b x₀ y ε maxSteps).1 := by
  rcases a12RunAux_exists_le A b x₀ y ε maxSteps 0 with ⟨j, -, hj, heq⟩
  change (a12RunAux A b x₀ y ε maxSteps 0).2 =
    A.linearResidual b (a12RunAux A b x₀ y ε maxSteps 0).1
  rw [heq]; exact a12Seq_linearResidual A b x₀ y j (hnb.mono (by omega))

/-- Stopping-criterion soundness for `a12Run`: under `A12NonBreakdown A b x₀ y maxSteps`, if
the returned residual satisfies `‖r‖ < ε` (or if some iterate `j ≤ maxSteps` of `a12Seq` satisfies
`‖r_j‖ < ε`), then the returned vector `x` satisfies `‖b - A x‖ < ε`. -/
theorem a12Run_norm_linearResidual_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ)
    (hnb : A12NonBreakdown A b x₀ y maxSteps) :
    (‖(a12Run A b x₀ y ε maxSteps).2‖ < ε →
        ‖A.linearResidual b (a12Run A b x₀ y ε maxSteps).1‖ < ε) ∧
      ((∃ j ≤ maxSteps, ‖(a12Seq A b x₀ y j).2‖ < ε) →
        ‖A.linearResidual b (a12Run A b x₀ y ε maxSteps).1‖ < ε) := by
  rw [← a12Run_linearResidual A b x₀ y ε maxSteps hnb]
  exact ⟨id, fun ⟨j, _, hlt⟩ ↦
    a12RunAux_norm_lt_of_exists A b x₀ y ε maxSteps 0 ⟨j, Nat.zero_le j, by omega, hlt⟩⟩

end AlgorithmA12

section BenchmarksAndErrata

/-- Step-$3$ update executing lines 475–492 of `Algorithm 2` literally with the shifted
pseudocode vectors `q₁ = A r₂`, `q₂ = A q₁`, and `q₃ = A r₁` instead of `A r₁`, `A q₁`, `A r₀`. -/
def paperAlg2ShiftedStep3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let s₁ := a12Seq A b x₀ y 1; let s₂ := a12Seq A b x₀ y 2; let r₃ := A.linearResidual b x₀
  let q₁ := A.toEuclideanLin s₂.2; let q₂ := A.toEuclideanLin q₁; let q₃ := A.toEuclideanLin s₁.2
  let p := a12StepA A y 3 s₁.2 r₃
  (p.1 • (p.2.2.1 • s₁.1 + p.2.2.2.2 • x₀ - (q₁ + p.2.1 • s₁.2 + p.2.2.2.1 • r₃)),
    p.1 • (q₂ + p.2.1 • q₁ + p.2.2.1 • s₁.2 + p.2.2.2.1 • q₃ + p.2.2.2.2 • r₃))

theorem paperAlg2ShiftedStep3_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    paperAlg2ShiftedStep3 A b x₀ y =
      let s₁ := a12Seq A b x₀ y 1; let s₂ := a12Seq A b x₀ y 2
      let r₃ := A.linearResidual b x₀; let q₁ := A.toEuclideanLin s₂.2
      let q₂ := A.toEuclideanLin q₁; let q₃ := A.toEuclideanLin s₁.2
      let a₁₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ 1) y) s₁.2
      let a₁₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ 0) y) r₃
      let a₂₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ 2) y) s₁.2
      let a₂₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ 1) y) r₃
      let a₃₁ := inner ℝ ((Aᵀ.toEuclideanLin ^ 3) y) s₁.2
      let a₃₃ := inner ℝ ((Aᵀ.toEuclideanLin ^ 2) y) r₃
      let s := inner ℝ ((Aᵀ.toEuclideanLin ^ 4) y) s₁.2
      let t := inner ℝ ((Aᵀ.toEuclideanLin ^ 3) y) r₃
      let F₃ := -a₁₁ / a₁₃; let b₁ := -a₂₁ - a₂₃ * F₃; let b₂ := -a₃₁ - a₃₃ * F₃
      let b₃ := -s - t * F₃; let Δ₃ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
      let B₃ := (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δ₃
      let G₃ := (b₁ - a₁₁ * B₃) / a₁₃; let C₃ := (b₂ - a₂₁ * B₃ - a₂₃ * G₃) / a₁₁
      let A₃ := 1 / (C₃ + G₃)
      (A₃ • (C₃ • s₁.1 + G₃ • x₀ - (q₁ + B₃ • s₁.2 + F₃ • r₃)),
        A₃ • (q₂ + B₃ • q₁ + C₃ • s₁.2 + F₃ • q₃ + G₃ • r₃)) := by rfl

private lemma a12NonBreakdown_step_of_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {j m1 m2 : ℕ} (hm1 : j - 2 = m1) (hm2 : j - 3 = m2)
    {Aⱼ Bⱼ Cⱼ Fⱼ Gⱼ a₁₁ a₁₃ Δⱼ : ℝ}
    (hpar : a12StepA A y j (a12Seq A b x₀ y m1).2 (a12Seq A b x₀ y m2).2 = (Aⱼ, Bⱼ, Cⱼ, Fⱼ, Gⱼ))
    (hgd : a12StepGuards A y j (a12Seq A b x₀ y m1).2 (a12Seq A b x₀ y m2).2 = (a₁₁, a₁₃, Δⱼ))
    (hcond : a₁₁ ≠ 0 ∧ a₁₃ ≠ 0 ∧ Δⱼ ≠ 0 ∧ Cⱼ + Gⱼ ≠ 0) :
    let r₂ := (a12Seq A b x₀ y (j - 2)).2; let r₃ := (a12Seq A b x₀ y (j - 3)).2
    let p := a12StepA A y j r₂ r₃; let g := a12StepGuards A y j r₂ r₃
    g.1 ≠ 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 ≠ 0 ∧ p.2.2.1 + p.2.2.2.2 ≠ 0 := by
  dsimp only; rw [hm1, hm2, hpar, hgd]; exact hcond

private lemma inner_eq_sum_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_eq_sum_fin4 (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 +
      u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma hilb3_mul (x₀ x₁ x₂ : ℝ) :
    (hilbertMatrix ℝ 3).toEuclideanLin (WithLp.toLp 2 ![x₀, x₁, x₂]) =
      WithLp.toLp 2 ![x₀ + (1 / 2) * x₁ + (1 / 3) * x₂,
        (1 / 2) * x₀ + (1 / 3) * x₁ + (1 / 4) * x₂,
        (1 / 3) * x₀ + (1 / 4) * x₁ + (1 / 5) * x₂] := by
  apply WithLp.ofLp_injective 2; ext i; simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec,
    dotProduct, Fin.sum_univ_three, hilbertMatrix_real_apply]; fin_cases i <;> norm_num

private lemma injective_toEuclideanLin_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : Function.Injective A.toEuclideanLin := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  have hv' : A *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)
  have hm : (A⁻¹ * A) *ᵥ v.ofLp = 0 := by rw [← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm; exact WithLp.ofLp_injective 2 hm

private lemma hilb3_data :
    let A := hilbertMatrix ℝ 3; let b := testProblemRhs A; let y := onesVec 3
    let r₀ := A.linearResidual b 0; let c := lanczosFunctional A y r₀
    y ≠ 0 ∧ r₀ = WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60] ∧ A12NonBreakdown A b 0 y 3 ∧
      hankelDet1 c 1 ≠ 0 ∧ hankelDet1 c 2 ≠ 0 ∧ hankelDet1 c 3 ≠ 0 ∧
      a12Seq A b 0 y 1 = (WithLp.toLp 2 ![4070 / 3089, 2405 / 3089, 1739 / 3089],
        WithLp.toLp 2 ![-189 / 3089, 75 / 3089, 114 / 3089]) ∧
      a12Seq A b 0 y 2 = (WithLp.toLp 2 ![23918 / 24233, 25970 / 24233, 22568 / 24233],
        WithLp.toLp 2 ![3 / 48466, -21 / 96932, 15 / 96932]) ∧
      a12StepA A y 3 (a12Seq A b 0 y 1).2 r₀ =
        (111204 / 37, -21 / 148, 1 / 2664, 3519 / 228586, -39 / 914344) ∧
      a12Seq A b 0 y 3 = (onesVec 3, 0) := by
  dsimp only; set A := hilbertMatrix ℝ 3; set b := testProblemRhs A
  set y := onesVec 3; set r₀ := A.linearResidual b 0
  have hy0 : y = WithLp.toLp 2 ![1, 1, 1] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [y])
  have hr0 : r₀ = WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60] := by
    rw [show r₀ = b from A.linearResidual_zero_right b]; apply WithLp.ofLp_injective 2; ext i
    simp only [b, ofLp_testProblemRhs_apply, Fin.sum_univ_three, A, hilbertMatrix_real_apply]
    fin_cases i <;> norm_num
  have hAr0 : A.toEuclideanLin r₀ = WithLp.toLp 2 ![949 / 360, 1061 / 720, 3739 / 3600] := by
    rw [hr0, hilb3_mul]; exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hA2r0 : (A.toEuclideanLin ^ 2) r₀ =
      WithLp.toLp 2 ![80333 / 21600, 89377 / 43200, 314243 / 216000] := by
    rw [pow_two, mul_apply_eq_comp, hAr0, hilb3_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hA3r0 : (A.toEuclideanLin ^ 3) r₀ =
      WithLp.toLp 2 ![6789121 / 1296000, 7550249 / 2592000, 26540791 / 12960000] := by
    rw [pow_succ', mul_apply_eq_comp, hA2r0, hilb3_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hc0 : lanczosMoment A y r₀ 0 = 37 / 10 := by
    rw [lanczosMoment_zero, hy0, hr0, inner_eq_sum_fin3]; norm_num
  have hc1 : lanczosMoment A y r₀ 1 = 3089 / 600 := by
    rw [lanczosMoment_eq_inner_pow, pow_one, hy0, hAr0, inner_eq_sum_fin3]; norm_num
  have hc2 : lanczosMoment A y r₀ 2 = 260743 / 36000 := by
    rw [lanczosMoment_eq_inner_pow, hy0, hA2r0, inner_eq_sum_fin3]; norm_num
  have hc3 : lanczosMoment A y r₀ 3 = 22030541 / 2160000 := by
    rw [lanczosMoment_eq_inner_pow, hy0, hA3r0, inner_eq_sum_fin3]; norm_num
  have hseq1 : a12Seq A b 0 y 1 = (WithLp.toLp 2 ![4070 / 3089, 2405 / 3089, 1739 / 3089],
      WithLp.toLp 2 ![-189 / 3089, 75 / 3089, 114 / 3089]) := by
    rw [a12Seq_one, show A.linearResidual b 0 = r₀ from rfl, hc0, hc1, hr0, hilb3_mul]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  have hseq2 : a12Seq A b 0 y 2 = (WithLp.toLp 2 ![23918 / 24233, 25970 / 24233, 22568 / 24233],
      WithLp.toLp 2 ![3 / 48466, -21 / 96932, 15 / 96932]) := by
    rw [a12Seq_two, show A.linearResidual b 0 = r₀ from rfl, hc0, hc1, hc2, hc3, hA2r0, hAr0, hr0]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  have hAT : Aᵀ = A := isSymm_hilbertMatrix 3
  have hy1 : Aᵀ.toEuclideanLin y = r₀ := by
    rw [hAT, hy0, hr0, hilb3_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hy2 : (Aᵀ.toEuclideanLin ^ 2) y = A.toEuclideanLin r₀ := by
    rw [pow_two, mul_apply_eq_comp, hy1, hAT]
  have hy3 : (Aᵀ.toEuclideanLin ^ 3) y = (A.toEuclideanLin ^ 2) r₀ := by
    rw [pow_succ', mul_apply_eq_comp, hy2, hAT, ← mul_apply_eq_comp, ← pow_two]
  have hy4 : (Aᵀ.toEuclideanLin ^ 4) y = (A.toEuclideanLin ^ 3) r₀ := by
    rw [pow_succ', mul_apply_eq_comp, hy3, hAT, ← mul_apply_eq_comp, ← pow_succ']
  have hr1 := congrArg Prod.snd hseq1
  have hstep3_pars : a12StepA A y 3 (a12Seq A b 0 y 1).2 r₀ =
      (111204 / 37, -21 / 148, 1 / 2664, 3519 / 228586, -39 / 914344) := by
    dsimp only [a12StepA]; rw [show (3 : ℕ) - 3 = 0 by omega, show (3 : ℕ) - 2 = 1 by omega,
      show (3 : ℕ) - 1 = 2 by omega, pow_zero, one_apply_eq_self, pow_one,
      hr1, hy1, hy2, hy3, hy4, hy0, hAr0, hA2r0, hA3r0, hr0]
    simp only [inner_eq_sum_fin3, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hguards3 : a12StepGuards A y 3 (a12Seq A b 0 y 1).2 r₀ =
      (-3519 / 61780, 37 / 10, -36963 / 305341472000) := by
    dsimp only [a12StepGuards]; rw [show (3 : ℕ) - 3 = 0 by omega, show (3 : ℕ) - 2 = 1 by omega,
      show (3 : ℕ) - 1 = 2 by omega, pow_zero, one_apply_eq_self, pow_one,
      hr1, hy1, hy2, hy3, hy0, hAr0, hA2r0, hr0]
    simp only [inner_eq_sum_fin3, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnb3 : A12NonBreakdown A b 0 y 3 :=
    ⟨fun _ ↦ by rw [show A.linearResidual b 0 = r₀ from rfl, hc1]; norm_num,
      fun _ ↦ by rw [show A.linearResidual b 0 = r₀ from rfl, hc1, hc2, hc3]; norm_num,
      fun j hj3 hjk ↦ by
        obtain rfl : j = 3 := by omega
        exact a12NonBreakdown_step_of_eq rfl rfl
          (by simpa [a12Seq_zero, show A.linearResidual b 0 = r₀ from rfl] using hstep3_pars)
          (by simpa [a12Seq_zero, show A.linearResidual b 0 = r₀ from rfl] using hguards3)
          (by norm_num)⟩
  have hK_det : (lanczosKrylovMatrix A r₀).det ≠ 0 := by
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![11 / 6, 949 / 360, 80333 / 21600],
      ![13 / 12, 1061 / 720, 89377 / 43200], ![47 / 60, 3739 / 3600, 314243 / 216000]]
    have hK_eq : lanczosKrylovMatrix A r₀ = K := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [K, lanczosKrylovMatrix_apply, Matrix.of_apply] <;>
        first | (rw [pow_zero, one_apply_eq_self, hr0]; rfl) | (rw [pow_one, hAr0]; rfl) |
          (rw [hA2r0]; rfl)
    rw [hK_eq, Matrix.det_fin_three]; simp only [K, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Matrix.cons_val]; norm_num
  have hS_det : (lanczosShadowMatrix A y).det ≠ 0 := by
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![11 / 6, 13 / 12, 47 / 60],
      ![949 / 360, 1061 / 720, 3739 / 3600]]
    have hS_eq : lanczosShadowMatrix A y = S := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [S, lanczosShadowMatrix_apply, Matrix.of_apply] <;>
        first | (rw [pow_zero, one_apply_eq_self, hy0]; rfl) |
          (rw [pow_one, hy1, hr0]; rfl) | (rw [hy2, hAr0]; rfl)
    rw [hS_eq, Matrix.det_fin_three]; simp only [S, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Matrix.cons_val]; norm_num
  have hH3 : hankelDet1 (lanczosFunctional A y r₀) 3 ≠ 0 := by
    rw [hankelDet1_lanczosFunctional_eq_det_mul]
    exact mul_ne_zero (mul_ne_zero hS_det (det_hilbertMatrix_pos 3).ne') hK_det
  have hseq3 : a12Seq A b 0 y 3 = (onesVec 3, 0) := by
    obtain ⟨hr3_0, hAx3⟩ := a12Seq_exact_at_dim A b 0 y hnb3 hH3
    have hlr := linearResidual_testProblemRhs_onesVec A
    rw [A.linearResidual_def, sub_eq_zero] at hlr
    have hunit : IsUnit A := (isUnit_iff_isUnit_det _).mpr (det_hilbertMatrix_pos 3).ne'.isUnit
    exact Prod.ext (injective_toEuclideanLin_of_isUnit hunit (hAx3.trans hlr)) hr3_0
  have hH1 : hankelDet1 (lanczosFunctional A y r₀) 1 ≠ 0 := by
    rw [hankelDet1_one, lanczosFunctional_X, hc1]; norm_num
  have hH2 : hankelDet1 (lanczosFunctional A y r₀) 2 ≠ 0 := by
    rw [hankelDet1_two, lanczosFunctional_X, lanczosFunctional_X_pow, lanczosFunctional_X_pow,
      hc1, hc2, hc3]; norm_num
  exact ⟨onesVec_ne_zero 3, hr0, hnb3, hH1, hH2, hH3, hseq1, hseq2, hstep3_pars,
    hseq3⟩

/-- Concrete $3$-step exact termination on the $3 \times 3$ Hilbert matrix benchmark
(`Test problems II`, $n = 3$). -/
theorem a12Seq_hilbertMatrix_three_exact :
    let A := hilbertMatrix ℝ 3; let b := testProblemRhs A
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0; let y := onesVec 3
    let c := lanczosFunctional A y (A.linearResidual b x₀)
    y ≠ 0 ∧ A12NonBreakdown A b x₀ y 3 ∧
      hankelDet1 c 1 ≠ 0 ∧ hankelDet1 c 2 ≠ 0 ∧ hankelDet1 c 3 ≠ 0 ∧
      a12Seq A b x₀ y 3 = (onesVec 3, 0) := by
  obtain ⟨hy, -, hnb, h1, h2, h3, -, -, -, hseq3⟩ := hilb3_data
  exact ⟨hy, hnb, h1, h2, h3, hseq3⟩

/-- Compiled-source erratum counterexample on the $3 \times 3$ Hilbert system: under every
standing assumption (`y ≠ 0`, `A12NonBreakdown`, `H_1^{(1)}, H_2^{(1)}, H_3^{(1)} ≠ 0`),
the literal shifted line-475 pseudocode step `paperAlg2ShiftedStep3` violates both the residual
invariant `r₃ = b - A x₃` and exact $3$-step termination `x₃ = (1, 1, 1)^T`. -/
theorem erratum_alg2_line475_hilbert_counterexample :
    let A := hilbertMatrix ℝ 3; let b := testProblemRhs A
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0; let y := onesVec 3
    let c := lanczosFunctional A y (A.linearResidual b x₀)
    let sh := paperAlg2ShiftedStep3 A b x₀ y
    y ≠ 0 ∧ A12NonBreakdown A b x₀ y 3 ∧
      hankelDet1 c 1 ≠ 0 ∧ hankelDet1 c 2 ≠ 0 ∧ hankelDet1 c 3 ≠ 0 ∧
      sh.2 ≠ A.linearResidual b sh.1 ∧ sh.1 ≠ onesVec 3 := by
  obtain ⟨hy, hr0_eq, hnb, h1, h2, h3, hseq1, hseq2, hstep3_pars, -⟩ := hilb3_data
  dsimp only; set A := hilbertMatrix ℝ 3; set b := testProblemRhs A
  set y := onesVec 3
  have hsh_val : paperAlg2ShiftedStep3 A b 0 y =
      (WithLp.toLp 2 ![-196266635 / 1793242, -139457347 / 3586484, -356183027 / 17932420],
       WithLp.toLp 2 ![-818704352775 / 409910015812, -591318333273 / 819820031624,
         -1546568980317 / 4099100158120]) := by
    unfold paperAlg2ShiftedStep3; dsimp only; rw [hstep3_pars]; dsimp only
    rw [hseq1, hseq2]; dsimp only; rw [hr0_eq, hilb3_mul, hilb3_mul, hilb3_mul]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  refine ⟨hy, hnb, h1, h2, h3, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    rw [hsh_val] at h0; dsimp only at h0
    rw [A.linearResidual_apply, ofLp_testProblemRhs_apply, Fin.sum_univ_three] at h0
    simp only [A, hilbertMatrix_real_apply, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0; norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    rw [hsh_val] at h0; dsimp only at h0; rw [ofLp_onesVec] at h0; norm_num at h0

private lemma conv4_mul (x₀ x₁ x₂ x₃ : ℝ) :
    (convDiffBlock 4 (1 / 5)).toEuclideanLin (WithLp.toLp 2 ![x₀, x₁, x₂, x₃]) =
      WithLp.toLp 2 ![4 * x₀ - (4 / 5) * x₁, -(6 / 5) * x₀ + 4 * x₁ - (4 / 5) * x₂,
        -(6 / 5) * x₁ + 4 * x₂ - (4 / 5) * x₃, -(6 / 5) * x₂ + 4 * x₃] := by
  apply WithLp.ofLp_injective 2; ext i; simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec,
    dotProduct, Fin.sum_univ_four, convDiffBlock_apply]; fin_cases i <;> norm_num <;> ring

private lemma conv4T_mul (x₀ x₁ x₂ x₃ : ℝ) :
    (convDiffBlock 4 (1 / 5))ᵀ.toEuclideanLin (WithLp.toLp 2 ![x₀, x₁, x₂, x₃]) =
      WithLp.toLp 2 ![4 * x₀ - (6 / 5) * x₁, -(4 / 5) * x₀ + 4 * x₁ - (6 / 5) * x₂,
        -(4 / 5) * x₁ + 4 * x₂ - (6 / 5) * x₃, -(4 / 5) * x₂ + 4 * x₃] := by
  apply WithLp.ofLp_injective 2; ext i; simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec,
    dotProduct, Fin.sum_univ_four, transpose_apply, convDiffBlock_apply]
  fin_cases i <;> norm_num <;> ring

private lemma conv4_steps_one_two :
    let A := convDiffBlock 4 (1 / 5); let b := testProblemRhs A
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; let r₀ := A.linearResidual b 0
    r₀ = WithLp.toLp 2 ![16 / 5, 2, 2, 14 / 5] ∧
      A.toEuclideanLin r₀ = WithLp.toLp 2 ![56 / 5, 64 / 25, 84 / 25, 44 / 5] ∧
      (A.toEuclideanLin ^ 2) r₀ =
        WithLp.toLp 2 ![5344 / 125, -736 / 125, 416 / 125, 3896 / 125] ∧
      (A.toEuclideanLin ^ 3) r₀ =
        WithLp.toLp 2 ![109824 / 625, -48448 / 625, -2848 / 625, 75424 / 625] ∧
      lanczosMoment A y r₀ 1 = 56 / 5 ∧ lanczosMoment A y r₀ 2 = 5344 / 125 ∧
      lanczosMoment A y r₀ 3 = 109824 / 625 ∧
      a12Seq A b 0 y 1 = (WithLp.toLp 2 ![32 / 35, 4 / 7, 4 / 7, 4 / 5],
        WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7]) ∧
      a12Seq A b 0 y 2 = (WithLp.toLp 2 ![4267 / 4282, 4207 / 4282, 7859 / 8564, 8161 / 8564],
        WithLp.toLp 2 ![0, 0, 2897 / 10705, 383 / 4282]) := by
  dsimp only; set A := convDiffBlock 4 (1 / 5); set b := testProblemRhs A
  set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; set r₀ := A.linearResidual b 0
  have hy0 : y = WithLp.toLp 2 ![1, 0, 0, 0] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [y, EuclideanSpace.single])
  have hr0 : r₀ = WithLp.toLp 2 ![16 / 5, 2, 2, 14 / 5] := by
    rw [show r₀ = b from A.linearResidual_zero_right b]; apply WithLp.ofLp_injective 2; ext i
    simp only [b, ofLp_testProblemRhs_apply, Fin.sum_univ_four, A, convDiffBlock_apply]
    fin_cases i <;> norm_num
  have hAr0 : A.toEuclideanLin r₀ = WithLp.toLp 2 ![56 / 5, 64 / 25, 84 / 25, 44 / 5] := by
    rw [hr0, conv4_mul]; exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hA2r0 : (A.toEuclideanLin ^ 2) r₀ =
      WithLp.toLp 2 ![5344 / 125, -736 / 125, 416 / 125, 3896 / 125] := by
    rw [pow_two, mul_apply_eq_comp, hAr0, conv4_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hA3r0 : (A.toEuclideanLin ^ 3) r₀ =
      WithLp.toLp 2 ![109824 / 625, -48448 / 625, -2848 / 625, 75424 / 625] := by
    rw [pow_succ', mul_apply_eq_comp, hA2r0, conv4_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hc0 : lanczosMoment A y r₀ 0 = 16 / 5 := by
    rw [lanczosMoment_zero, hy0, hr0, inner_eq_sum_fin4]; norm_num
  have hc1 : lanczosMoment A y r₀ 1 = 56 / 5 := by
    rw [lanczosMoment_eq_inner_pow, pow_one, hy0, hAr0, inner_eq_sum_fin4]; norm_num
  have hc2 : lanczosMoment A y r₀ 2 = 5344 / 125 := by
    rw [lanczosMoment_eq_inner_pow, hy0, hA2r0, inner_eq_sum_fin4]; norm_num
  have hc3 : lanczosMoment A y r₀ 3 = 109824 / 625 := by
    rw [lanczosMoment_eq_inner_pow, hy0, hA3r0, inner_eq_sum_fin4]; norm_num
  have hseq1 : a12Seq A b 0 y 1 = (WithLp.toLp 2 ![32 / 35, 4 / 7, 4 / 7, 4 / 5],
      WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7]) := by
    rw [a12Seq_one, show A.linearResidual b 0 = r₀ from rfl, hc0, hc1, hr0, conv4_mul]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  have hseq2 : a12Seq A b 0 y 2 =
      (WithLp.toLp 2 ![4267 / 4282, 4207 / 4282, 7859 / 8564, 8161 / 8564],
       WithLp.toLp 2 ![0, 0, 2897 / 10705, 383 / 4282]) := by
    rw [a12Seq_two, show A.linearResidual b 0 = r₀ from rfl, hc0, hc1, hc2, hc3, hA2r0, hAr0, hr0]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  exact ⟨hr0, hAr0, hA2r0, hA3r0, hc1, hc2, hc3, hseq1, hseq2⟩

private lemma conv4_shadow_and_det :
    let A := convDiffBlock 4 (1 / 5); let b := testProblemRhs A
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; let r₀ := A.linearResidual b 0
    y = WithLp.toLp 2 ![1, 0, 0, 0] ∧ Aᵀ.toEuclideanLin y = WithLp.toLp 2 ![4, -4 / 5, 0, 0] ∧
      (Aᵀ.toEuclideanLin ^ 2) y = WithLp.toLp 2 ![424 / 25, -32 / 5, 16 / 25, 0] ∧
      (Aᵀ.toEuclideanLin ^ 3) y = WithLp.toLp 2 ![1888 / 25, -4992 / 125, 192 / 25, -64 / 125] ∧
      (Aᵀ.toEuclideanLin ^ 4) y =
        WithLp.toLp 2 ![218752 / 625, -28672 / 125, 39552 / 625, -1024 / 125] ∧
      (Aᵀ.toEuclideanLin ^ 5) y =
        WithLp.toLp 2 ![209408 / 125, -795904 / 625, 55808 / 125, -260608 / 3125] ∧
      hankelDet1 (lanczosFunctional A y r₀) 4 ≠ 0 := by
  obtain ⟨hr0_eq, hAr0, hA2r0, hA3r0, -⟩ := conv4_steps_one_two
  dsimp only; set A := convDiffBlock 4 (1 / 5); set b := testProblemRhs A
  set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; set r₀ := A.linearResidual b 0
  have hy0 : y = WithLp.toLp 2 ![1, 0, 0, 0] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [y, EuclideanSpace.single])
  have hy1 : Aᵀ.toEuclideanLin y = WithLp.toLp 2 ![4, -4 / 5, 0, 0] := by
    rw [hy0, conv4T_mul]; exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hy2 : (Aᵀ.toEuclideanLin ^ 2) y = WithLp.toLp 2 ![424 / 25, -32 / 5, 16 / 25, 0] := by
    rw [pow_two, mul_apply_eq_comp, hy1, conv4T_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hy3 : (Aᵀ.toEuclideanLin ^ 3) y =
      WithLp.toLp 2 ![1888 / 25, -4992 / 125, 192 / 25, -64 / 125] := by
    rw [pow_succ', mul_apply_eq_comp, hy2, conv4T_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hy4 : (Aᵀ.toEuclideanLin ^ 4) y =
      WithLp.toLp 2 ![218752 / 625, -28672 / 125, 39552 / 625, -1024 / 125] := by
    rw [pow_succ', mul_apply_eq_comp, hy3, conv4T_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hy5 : (Aᵀ.toEuclideanLin ^ 5) y =
      WithLp.toLp 2 ![209408 / 125, -795904 / 625, 55808 / 125, -260608 / 3125] := by
    rw [pow_succ', mul_apply_eq_comp, hy4, conv4T_mul]
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num)
  have hH4 : hankelDet1 (lanczosFunctional A y r₀) 4 ≠ 0 := by
    rw [hankelDet1_lanczosFunctional_eq_det_mul]
    let Smat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![4, -4 / 5, 0, 0],
      ![424 / 25, -32 / 5, 16 / 25, 0], ![1888 / 25, -4992 / 125, 192 / 25, -64 / 125]]
    have hS_eq : lanczosShadowMatrix A y = Smat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Smat, lanczosShadowMatrix_apply, Matrix.of_apply] <;>
        first | (rw [pow_zero, one_apply_eq_self, hy0]; rfl) | (rw [pow_one, hy1]; rfl) |
          (rw [hy2]; rfl) | (rw [hy3]; rfl)
    have hlt : Smat.IsLowerTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
    have hS_det : (lanczosShadowMatrix A y).det ≠ 0 := by
      rw [hS_eq, Matrix.det_of_isLowerTriangular _ hlt, Fin.prod_univ_four]
      simp only [Smat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    let Kmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![16 / 5, 56 / 5, 5344 / 125, 109824 / 625], ![2, 64 / 25, -736 / 125, -48448 / 625],
        ![2, 84 / 25, 416 / 125, -2848 / 625], ![14 / 5, 44 / 5, 3896 / 125, 75424 / 625]]
    have hK_eq : lanczosKrylovMatrix A r₀ = Kmat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Kmat, lanczosKrylovMatrix_apply, Matrix.of_apply] <;>
        first | (rw [pow_zero, one_apply_eq_self, hr0_eq]; rfl) | (rw [pow_one, hAr0]; rfl) |
          (rw [hA2r0]; rfl) | (rw [hA3r0]; rfl)
    have hsub (c : Fin 4) : (Kmat.submatrix Fin.succ (Fin.succAbove c)).det =
        (Matrix.of fun i j : Fin 3 ↦ Kmat i.succ (c.succAbove j)).det := rfl
    have hK_det : (lanczosKrylovMatrix A r₀).det ≠ 0 := by
      rw [hK_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four, hsub 0, hsub 1, hsub 2, hsub 3]
      simp only [Kmat, Matrix.det_fin_three, Matrix.of_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove, Fin.castSucc_lt_iff_succ_le]; norm_num
    have hA_det : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (isUnit_convDiffBlock 4 (1 / 5))).ne_zero
    exact mul_ne_zero (mul_ne_zero hS_det hA_det) hK_det
  exact ⟨hy0, hy1, hy2, hy3, hy4, hy5, hH4⟩

private lemma conv4_step3_data :
    let A := convDiffBlock 4 (1 / 5); let b := testProblemRhs A
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; let r₀ := A.linearResidual b 0
    a12StepA A y 3 (a12Seq A b 0 y 1).2 r₀ =
      (362125 / 5390848, -47717 / 5794, 1179037 / 72425, 111 / 350, -504337 / 362125) ∧
    a12StepGuards A y 3 (a12Seq A b 0 y 1).2 r₀ = (-888 / 875, 16 / 5, -189857792 / 95703125) ∧
    (a12Seq A b 0 y 3).2 ≠ 0 := by
  obtain ⟨hr0_eq, hAr0, -, -, -, -, -, hseq1, -⟩ := conv4_steps_one_two
  obtain ⟨hy0, hy1, hy2, hy3, hy4, -, -⟩ := conv4_shadow_and_det
  dsimp only; set A := convDiffBlock 4 (1 / 5); set b := testProblemRhs A
  set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; set r₀ := A.linearResidual b 0
  have hr1_eq : (a12Seq A b 0 y 1).2 = WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7] :=
    congrArg Prod.snd hseq1
  have hx1_eq : (a12Seq A b 0 y 1).1 = WithLp.toLp 2 ![32 / 35, 4 / 7, 4 / 7, 4 / 5] :=
    congrArg Prod.fst hseq1
  have hAr1 : A.toEuclideanLin (WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7]) =
      WithLp.toLp 2 ![-888 / 875, 3712 / 875, 2108 / 875, -92 / 875] := by
    rw [conv4_mul]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hA2r1 : (A.toEuclideanLin ^ 2) (WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7]) =
      WithLp.toLp 2 ![-32608 / 4375, 71136 / 4375, 20256 / 4375, -14488 / 4375] := by
    rw [pow_two, mul_apply_eq_comp, hAr1, conv4_mul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hstep3_pars : a12StepA A y 3 (a12Seq A b 0 y 1).2 r₀ =
      (362125 / 5390848, -47717 / 5794, 1179037 / 72425, 111 / 350, -504337 / 362125) := by
    dsimp only [a12StepA]; rw [show (3 : ℕ) - 3 = 0 by omega, show (3 : ℕ) - 2 = 1 by omega,
      show (3 : ℕ) - 1 = 2 by omega, pow_zero, one_apply_eq_self, pow_one,
      hr1_eq, hr0_eq, hy1, hy2, hy3, hy4, hy0]
    simp only [inner_eq_sum_fin4, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hguards3 : a12StepGuards A y 3 (a12Seq A b 0 y 1).2 r₀ =
      (-888 / 875, 16 / 5, -189857792 / 95703125) := by
    dsimp only [a12StepGuards]; rw [show (3 : ℕ) - 3 = 0 by omega, show (3 : ℕ) - 2 = 1 by omega,
      show (3 : ℕ) - 1 = 2 by omega, pow_zero, one_apply_eq_self, pow_one,
      hr1_eq, hr0_eq, hy1, hy2, hy3, hy0]
    simp only [inner_eq_sum_fin4, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hseq3 : a12Seq A b 0 y 3 =
      (WithLp.toLp 2 ![1179037 / 1179248, 1178193 / 1179248, 2348579 / 2358496, 578019 / 589624],
       WithLp.toLp 2 ![0, 0, 0, 434449 / 5896240]) := by
    rw [a12Seq_add_three_step A b 0 y 0, show (a12Seq A b 0 y 0).2 = r₀ from rfl, hstep3_pars]
    dsimp only; rw [hx1_eq, hr1_eq, a12Seq_zero]; dsimp only
    rw [a12IterateUpdate_def, a12ResidualUpdate_def, hAr0, hr0_eq, hAr1, hA2r1]
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (WithLp.ofLp_injective 2 ?_) <;>
      (ext i; fin_cases i <;> norm_num)
  exact ⟨hstep3_pars, hguards3, fun h0 ↦ by
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 3) h0
    rw [hseq3] at h3; norm_num at h3⟩

/-- Concrete non-symmetric $4 \times 4$ intended-domain non-vacuity and multi-step termination on
the convection-diffusion matrix `convDiffBlock 4 (1 / 5)` (`Test problems I`, $\delta = 0.2$). -/
theorem a12Seq_convDiffBlock_four_exact :
    let A := convDiffBlock 4 (1 / 5); let b := testProblemRhs A
    let x₀ : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let c := lanczosFunctional A y (A.linearResidual b x₀)
    ¬ A.IsSymm ∧ y ≠ 0 ∧ A12NonBreakdown A b x₀ y 4 ∧ hankelDet1 c 4 ≠ 0 ∧
      (a12Seq A b x₀ y 3).2 ≠ 0 ∧ a12Seq A b x₀ y 4 = (onesVec 4, 0) := by
  obtain ⟨-, -, -, -, hc1, hc2, hc3, hseq1, hseq2⟩ := conv4_steps_one_two
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hH4⟩ := conv4_shadow_and_det
  obtain ⟨hstep3_pars, hguards3, hr3_ne⟩ := conv4_step3_data
  dsimp only; set A := convDiffBlock 4 (1 / 5); set b := testProblemRhs A
  set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1; set r₀ := A.linearResidual b 0
  have hr1_eq := congrArg Prod.snd hseq1; have hr2_eq := congrArg Prod.snd hseq2
  have hstep4_pars : a12StepA A y 4 (a12Seq A b 0 y 2).2 (a12Seq A b 0 y 1).2 =
      (53525 / 914196, -4804 / 555, 16472 / 925, 40558 / 237651, -57652 / 79217) := by
    dsimp only [a12StepA]; rw [show (4 : ℕ) - 3 = 1 by omega, show (4 : ℕ) - 2 = 2 by omega,
      show (4 : ℕ) - 1 = 3 by omega, pow_one, hr2_eq, hr1_eq, hy1, hy2, hy3, hy4, hy5]
    simp only [inner_eq_sum_fin4, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hguards4 : a12StepGuards A y 4 (a12Seq A b 0 y 2).2 (a12Seq A b 0 y 1).2 =
      (46352 / 267625, -888 / 875, 43850515488768 / 1566756201171875) := by
    dsimp only [a12StepGuards]; rw [show (4 : ℕ) - 3 = 1 by omega, show (4 : ℕ) - 2 = 2 by omega,
      show (4 : ℕ) - 1 = 3 by omega, pow_one, hr2_eq, hr1_eq, hy1, hy2, hy3, hy4]
    simp only [inner_eq_sum_fin4, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnb4 : A12NonBreakdown A b 0 y 4 :=
    ⟨fun _ ↦ by rw [show A.linearResidual b 0 = r₀ from rfl, hc1]; norm_num,
      fun _ ↦ by rw [show A.linearResidual b 0 = r₀ from rfl, hc1, hc2, hc3]; norm_num,
      fun j hj3 hjk ↦ by
        rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl
        · exact a12NonBreakdown_step_of_eq rfl rfl
            (by simpa [a12Seq_zero, show A.linearResidual b 0 = r₀ from rfl] using hstep3_pars)
            (by simpa [a12Seq_zero, show A.linearResidual b 0 = r₀ from rfl] using hguards3)
            (by norm_num)
        · exact a12NonBreakdown_step_of_eq rfl rfl hstep4_pars hguards4 (by norm_num)⟩
  have hnotSymm : ¬ A.IsSymm := by rw [isSymm_convDiffBlock_iff (by decide)]; norm_num
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h0
    rw [hy0] at h; norm_num at h
  obtain ⟨hr4_0, hAx4⟩ := a12Seq_exact_at_dim A b 0 y hnb4 hH4
  have hlr : A.linearResidual b (onesVec 4) = 0 :=
    linearResidual_testProblemRhs_onesVec A
  rw [A.linearResidual_def, sub_eq_zero] at hlr
  exact ⟨hnotSymm, hy_ne, hnb4, hH4, hr3_ne,
    Prod.ext (injective_toEuclideanLin_of_isUnit (isUnit_convDiffBlock 4 (1 / 5))
      (hAx4.trans hlr)) hr4_0⟩

end BenchmarksAndErrata

end Papers.arxiv_1505_07102

end
