module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Hill.Asymptotics
public import Papers.arxiv_1504_06547.HarmonicSums
public import Papers.arxiv_1504_06547.PotentialRegularity

/-!
# Spectral Projections, Shifted Denominators, and Perturbation Series Definitions

This module defines the $L^2([0, 1])$ inner product, unperturbed half-mode eigenvalue differences,
two-mode eigenfunction projections and remainders, and the first-, second-, and third-order
perturbation series used throughout Alp Arslan Kıraç, *Some inverse problems associated with Hill
operator* (`arXiv:1504.06547v1`, public domain), under standard Lean axioms.

All definitions are parameterized uniformly by the half-integer frequency index $K \in \mathbb{N}$,
specializing to $K = 2m + 2$ for the periodic Hill problem and to $K = 2m + 1$ for the
anti-periodic Hill problem.

## Main declarations

* `Papers.arxiv_1504_06547.hillInner`: $L^2([0, 1])$ sesquilinear inner product
  $\int_0^1 f(x)\overline{g(x)}\,\mathrm{d}x$.
* `Papers.arxiv_1504_06547.hillModeShift`: shifted spectral denominator
  $\lambda - (K - 2k)^2 \pi^2$.
* `Papers.arxiv_1504_06547.hillProjPos`, `Papers.arxiv_1504_06547.hillProjNeg`,
  `Papers.arxiv_1504_06547.hillEigenRemainder`: projections onto $e^{\pm i K \pi x}$ and
  complementary Fourier remainder.
* `Papers.arxiv_1504_06547.hillSeriesA1`, `Papers.arxiv_1504_06547.hillSeriesA2`,
  `Papers.arxiv_1504_06547.hillSeriesB1`, `Papers.arxiv_1504_06547.hillSeriesB2`,
  `Papers.arxiv_1504_06547.hillRemainderR2`: positive-mode perturbation series and third-order
  remainder.
* `Papers.arxiv_1504_06547.hillSeriesA1Prime`, `Papers.arxiv_1504_06547.hillSeriesA2Prime`,
  `Papers.arxiv_1504_06547.hillSeriesB1Prime`, `Papers.arxiv_1504_06547.hillSeriesB2Prime`,
  `Papers.arxiv_1504_06547.hillRemainderR2Prime`: negative-mode perturbation series and
  third-order remainder.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, (2.3),
Lemma 2.1, (2.6), (2.7), (2.8), (2.9), (2.10),
(2.14)).

## Implementation notes

In (2.10) (`main.tex` line 210 of `arXiv:1504.06547v1`), the inner-product factor in the
negative-mode third-order remainder $R'_2$ is printed with exponent $+i(2(m+m_1+m_2+m_3)+2)\pi x$
instead of $-i(2(m+m_1+m_2+m_3)+2)\pi x$; `hillRemainderR2Prime` uses the mathematically sound
negative-phase half-mode `PaperLib.ODE.hillHalfMode (-((K : ℤ) + 2 * (m₁ + m₂ + m₃)))`.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate Interval Real

namespace Papers.arxiv_1504_06547

/-! ### 1. Inner Product, Spectral Denominators, and Two-Mode Projections -/

/-- The $L^2([0, 1])$ inner product $(f, g) = \int_0^1 f(x)\overline{g(x)}\,\mathrm{d}x$,
linear in the first argument and conjugate-linear in the second. -/
noncomputable def hillInner (f g : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * star (g x)

theorem hillInner_def : hillInner = fun f g ↦ ∫ x in (0 : ℝ)..1, f x * star (g x) := by rfl

@[simp]
theorem hillInner_apply (f g : ℝ → ℂ) :
    hillInner f g = ∫ x in (0 : ℝ)..1, f x * star (g x) := by rfl

/-- Fourier coefficients of a real potential `q` agree with `hillInner` against even half-modes
`e^{i 2n \pi x}`. -/
theorem hillFourierCoeff_eq_hillInner (q : ℝ → ℝ) (n : ℤ) :
    hillFourierCoeff q n = hillInner (fun x ↦ (q x : ℂ)) (ODE.hillHalfMode (2 * n)) := by
  rw [hillFourierCoeff_eq_integral, hillInner_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← ODE.hillHalfMode_neg, ODE.hillHalfMode_def, mul_comm]
  congr 1
  push_cast
  ring_nf

/-- Self-inner product equals the $L^2([0, 1])$ norm-square integral. -/
theorem hillInner_self_eq_integral_norm_sq (f : ℝ → ℂ) :
    hillInner f f = ((∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [hillInner_apply, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj (f x)

/-- Shifted spectral denominator $\Lambda(\lambda, K, k) = \lambda - (K - 2k)^2 \pi^2$.
For $K = 2m + 2$ and $\lambda = \lambda_{2m+j}$, this equals
$\Lambda_{m,j,m-k} = \lambda_{2m+j} - (2(m-k)+2)^2 \pi^2$. -/
noncomputable def hillModeShift (lam : ℝ) (K : ℕ) (k : ℤ) : ℝ :=
  lam - (((K : ℤ) - 2 * k : ℤ) : ℝ) ^ 2 * Real.pi ^ 2

theorem hillModeShift_def :
    hillModeShift = fun (lam : ℝ) (K : ℕ) (k : ℤ) ↦
      lam - (((K : ℤ) - 2 * k : ℤ) : ℝ) ^ 2 * Real.pi ^ 2 := by rfl

@[simp]
theorem hillModeShift_apply (lam : ℝ) (K : ℕ) (k : ℤ) :
    hillModeShift lam K k = lam - (((K : ℤ) - 2 * k : ℤ) : ℝ) ^ 2 * Real.pi ^ 2 := by rfl

theorem hillModeShift_zero (lam : ℝ) (K : ℕ) :
    hillModeShift lam K 0 = lam - ((K : ℝ) * Real.pi) ^ 2 := by
  rw [hillModeShift_apply]
  push_cast
  ring

theorem hillModeShift_self (lam : ℝ) (K : ℕ) :
    hillModeShift lam K (K : ℤ) = lam - ((K : ℝ) * Real.pi) ^ 2 := by
  rw [hillModeShift_apply]
  push_cast
  ring

theorem hillModeShift_neg (lam : ℝ) (K : ℕ) (k : ℤ) :
    hillModeShift lam K (-k) = lam - (((K : ℤ) + 2 * k : ℤ) : ℝ) ^ 2 * Real.pi ^ 2 := by
  rw [hillModeShift_apply]
  push_cast
  ring

theorem hillModeShift_unperturbed (K : ℕ) (k : ℤ) :
    hillModeShift (((K : ℝ) * Real.pi) ^ 2) K k =
      4 * Real.pi ^ 2 * (k : ℝ) * ((K : ℝ) - k) := by
  rw [hillModeShift_apply]
  push_cast
  ring

/-- Projection $u = (\Psi, e^{i K \pi x})$ onto the positive resonant half-mode. -/
noncomputable def hillProjPos (Ψ : ℝ → ℂ) (K : ℕ) : ℂ :=
  hillInner Ψ (ODE.hillHalfMode (K : ℤ))

theorem hillProjPos_def :
    hillProjPos = fun (Ψ : ℝ → ℂ) (K : ℕ) ↦ hillInner Ψ (ODE.hillHalfMode (K : ℤ)) := by rfl

@[simp]
theorem hillProjPos_apply (Ψ : ℝ → ℂ) (K : ℕ) :
    hillProjPos Ψ K = hillInner Ψ (ODE.hillHalfMode (K : ℤ)) := by rfl

/-- Projection $v = (\Psi, e^{-i K \pi x})$ onto the negative resonant half-mode. -/
noncomputable def hillProjNeg (Ψ : ℝ → ℂ) (K : ℕ) : ℂ :=
  hillInner Ψ (ODE.hillHalfMode (-(K : ℤ)))

theorem hillProjNeg_def :
    hillProjNeg = fun (Ψ : ℝ → ℂ) (K : ℕ) ↦ hillInner Ψ (ODE.hillHalfMode (-(K : ℤ))) := by rfl

@[simp]
theorem hillProjNeg_apply (Ψ : ℝ → ℂ) (K : ℕ) :
    hillProjNeg Ψ K = hillInner Ψ (ODE.hillHalfMode (-(K : ℤ))) := by rfl

/-- Remainder $h_K(x) = \Psi(x) - u\,e^{i K \pi x} - v\,e^{-i K \pi x}$ orthogonal to the two
resonant half-modes $e^{\pm i K \pi x}$. -/
noncomputable def hillEigenRemainder (Ψ : ℝ → ℂ) (K : ℕ) (x : ℝ) : ℂ :=
  Ψ x - hillProjPos Ψ K * ODE.hillHalfMode (K : ℤ) x -
    hillProjNeg Ψ K * ODE.hillHalfMode (-(K : ℤ)) x

theorem hillEigenRemainder_def :
    hillEigenRemainder = fun (Ψ : ℝ → ℂ) (K : ℕ) (x : ℝ) ↦
      Ψ x - hillProjPos Ψ K * ODE.hillHalfMode (K : ℤ) x -
        hillProjNeg Ψ K * ODE.hillHalfMode (-(K : ℤ)) x := by rfl

@[simp]
theorem hillEigenRemainder_apply (Ψ : ℝ → ℂ) (K : ℕ) (x : ℝ) :
    hillEigenRemainder Ψ K x =
      Ψ x - hillProjPos Ψ K * ODE.hillHalfMode (K : ℤ) x -
        hillProjNeg Ψ K * ODE.hillHalfMode (-(K : ℤ)) x := by rfl

/-! ### 2. Perturbation Series and Third-Order Remainders -/

/-- First-order diagonal perturbation series
$a_1(\lambda, K) = \sum_{m_1 \neq 0, K} c_{m_1} c_{-m_1} / \Lambda(\lambda, K, m_1)$. -/
noncomputable def hillSeriesA1 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
    hillFourierCoeff q m₁.1 * hillFourierCoeff q (-m₁.1) / (hillModeShift lam K m₁.1 : ℂ)

theorem hillSeriesA1_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA1 q lam K =
      ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff q m₁.1 * hillFourierCoeff q (-m₁.1) /
          (hillModeShift lam K m₁.1 : ℂ) := by rfl

/-- Second-order diagonal perturbation series
$a_2(\lambda, K) = \sum c_{m_1} c_{m_2} c_{-m_1-m_2} /
  (\Lambda(\lambda, K, m_1)\,\Lambda(\lambda, K, m_1 + m_2))$
over $m_1 \neq 0, K$ and $m_1 + m_2 \neq 0, K$. -/
noncomputable def hillSeriesA2 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 * hillFourierCoeff q (-p.1.1 - p.1.2) /
      ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2) : ℂ))

theorem hillSeriesA2_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA2 q lam K =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
          hillFourierCoeff q (-p.1.1 - p.1.2) /
            ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2) : ℂ)) := by rfl

/-- First-order off-diagonal perturbation series
$b_1(\lambda, K) = \sum_{m_1 \neq 0, K} c_{m_1} c_{K - m_1} / \Lambda(\lambda, K, m_1)$. -/
noncomputable def hillSeriesB1 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
    hillFourierCoeff q m₁.1 * hillFourierCoeff q ((K : ℤ) - m₁.1) / (hillModeShift lam K m₁.1 : ℂ)

theorem hillSeriesB1_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB1 q lam K =
      ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ (K : ℤ)},
        hillFourierCoeff q m₁.1 * hillFourierCoeff q ((K : ℤ) - m₁.1) /
          (hillModeShift lam K m₁.1 : ℂ) := by rfl

/-- Second-order off-diagonal perturbation series
$b_2(\lambda, K) = \sum c_{m_1} c_{m_2} c_{K - m_1 - m_2} /
  (\Lambda(\lambda, K, m_1)\,\Lambda(\lambda, K, m_1 + m_2))$
over $m_1 \neq 0, K$ and $m_1 + m_2 \neq 0, K$. -/
noncomputable def hillSeriesB2 (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
      hillFourierCoeff q ((K : ℤ) - p.1.1 - p.1.2) /
        ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2) : ℂ))

theorem hillSeriesB2_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB2 q lam K =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
          hillFourierCoeff q ((K : ℤ) - p.1.1 - p.1.2) /
            ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2) : ℂ)) := by rfl

/-- Third-order remainder $R_2$ in the positive-mode eigenfunction iteration. -/
noncomputable def hillRemainderR2 (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
      p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
      hillInner (fun x ↦ (q x : ℂ) * Ψ x)
        (ODE.hillHalfMode ((K : ℤ) - 2 * (p.1.1 + p.1.2.1 + p.1.2.2))) /
      ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2.1) : ℂ) *
        (hillModeShift lam K (p.1.1 + p.1.2.1 + p.1.2.2) : ℂ))

theorem hillRemainderR2_def (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) :
    hillRemainderR2 q lam Ψ K =
      ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧
          p.1 + p.2.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
          hillInner (fun x ↦ (q x : ℂ) * Ψ x)
            (ODE.hillHalfMode ((K : ℤ) - 2 * (p.1.1 + p.1.2.1 + p.1.2.2))) /
          ((hillModeShift lam K p.1.1 : ℂ) * (hillModeShift lam K (p.1.1 + p.1.2.1) : ℂ) *
            (hillModeShift lam K (p.1.1 + p.1.2.1 + p.1.2.2) : ℂ)) := by rfl

/-- First-order negative-mode diagonal perturbation series $a'_1(\lambda, K)$ over
$m_1 \neq 0, -K$ with shifted denominators
$\Lambda(\lambda, K, -m_1) = \lambda - (K + 2m_1)^2\pi^2$. -/
noncomputable def hillSeriesA1Prime (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
    hillFourierCoeff q m₁.1 * hillFourierCoeff q (-m₁.1) / (hillModeShift lam K (-m₁.1) : ℂ)

theorem hillSeriesA1Prime_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA1Prime q lam K =
      ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
        hillFourierCoeff q m₁.1 * hillFourierCoeff q (-m₁.1) /
          (hillModeShift lam K (-m₁.1) : ℂ) := by rfl

/-- Second-order negative-mode diagonal perturbation series $a'_2(\lambda, K)$ over
$m_1 \neq 0, -K$ and $m_1 + m_2 \neq 0, -K$. -/
noncomputable def hillSeriesA2Prime (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 * hillFourierCoeff q (-p.1.1 - p.1.2) /
      ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2)) : ℂ))

theorem hillSeriesA2Prime_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesA2Prime q lam K =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
          hillFourierCoeff q (-p.1.1 - p.1.2) /
            ((hillModeShift lam K (-p.1.1) : ℂ) *
              (hillModeShift lam K (-(p.1.1 + p.1.2)) : ℂ)) := by rfl

/-- First-order negative-mode off-diagonal perturbation series $b'_1(\lambda, K)$ over
$m_1 \neq 0, -K$. -/
noncomputable def hillSeriesB1Prime (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
    hillFourierCoeff q m₁.1 * hillFourierCoeff q (-(K : ℤ) - m₁.1) /
      (hillModeShift lam K (-m₁.1) : ℂ)

theorem hillSeriesB1Prime_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB1Prime q lam K =
      ∑' m₁ : {m₁ : ℤ // m₁ ≠ 0 ∧ m₁ ≠ -(K : ℤ)},
        hillFourierCoeff q m₁.1 * hillFourierCoeff q (-(K : ℤ) - m₁.1) /
          (hillModeShift lam K (-m₁.1) : ℂ) := by rfl

/-- Second-order negative-mode off-diagonal perturbation series $b'_2(\lambda, K)$ over
$m_1 \neq 0, -K$ and $m_1 + m_2 \neq 0, -K$. -/
noncomputable def hillSeriesB2Prime (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
      hillFourierCoeff q (-(K : ℤ) - p.1.1 - p.1.2) /
        ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2)) : ℂ))

theorem hillSeriesB2Prime_def (q : ℝ → ℝ) (lam : ℝ) (K : ℕ) :
    hillSeriesB2Prime q lam K =
      ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2 *
          hillFourierCoeff q (-(K : ℤ) - p.1.1 - p.1.2) /
            ((hillModeShift lam K (-p.1.1) : ℂ) *
              (hillModeShift lam K (-(p.1.1 + p.1.2)) : ℂ)) := by rfl

/-- Third-order remainder $R'_2$ in the negative-mode eigenfunction iteration, with the
negative-phase half-mode $e^{-i(K + 2(m_1 + m_2 + m_3))\pi x}$. -/
noncomputable def hillRemainderR2Prime (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) : ℂ :=
  ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧
      p.1 + p.2.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
    hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
      hillInner (fun x ↦ (q x : ℂ) * Ψ x)
        (ODE.hillHalfMode (-((K : ℤ) + 2 * (p.1.1 + p.1.2.1 + p.1.2.2)))) /
      ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2.1)) : ℂ) *
        (hillModeShift lam K (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ))

theorem hillRemainderR2Prime_def (q : ℝ → ℝ) (lam : ℝ) (Ψ : ℝ → ℂ) (K : ℕ) :
    hillRemainderR2Prime q lam Ψ K =
      ∑' p : {p : ℤ × ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧
          p.1 + p.2.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
        hillFourierCoeff q p.1.1 * hillFourierCoeff q p.1.2.1 * hillFourierCoeff q p.1.2.2 *
          hillInner (fun x ↦ (q x : ℂ) * Ψ x)
            (ODE.hillHalfMode (-((K : ℤ) + 2 * (p.1.1 + p.1.2.1 + p.1.2.2)))) /
          ((hillModeShift lam K (-p.1.1) : ℂ) * (hillModeShift lam K (-(p.1.1 + p.1.2.1)) : ℂ) *
            (hillModeShift lam K (-(p.1.1 + p.1.2.1 + p.1.2.2)) : ℂ)) := by rfl

end Papers.arxiv_1504_06547

end
