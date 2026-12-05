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

public import Papers.arxiv_1505_07102.FormalOrthogonal

/-!
# Recurrence Relation $A_{12}$ and Krylov Vector Updates

This module formalizes Section 3.1 of Muhammad Farooq and Abdellah Salhi, *"A New Lanczos-type
Algorithm for Systems of Linear Equations"* (`arXiv:1505.07102v1`): the 7-parameter formal
orthogonal polynomial ansatz Eq. (22), elimination of $D_k, E_k$ and determination of $F_k$,
the $3 \times 3$ Cramer system for $(B_k, C_k, G_k)$ with determinant $\Delta_k$, synthesis of
the reduced 5-parameter recurrence $A_{12}$ for all $k \ge 3$, exact degree $k$ and determinantal
uniqueness, and the Krylov residual/iterate vector recurrences Eqs. (36)–(38) with their
Euclidean inner-product coefficient bridges.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1505_07102`:

* `a12GeneralPoly`, `apply_X_pow_mul_a12GeneralPoly`, `a12GeneralPoly_orthog_of_add_six_lt`,
  `a12GeneralPoly_eq_zero_D`, `a12GeneralPoly_eq_zero_E`, `a12CoeffF`,
  `a12GeneralPoly_eq_a12CoeffF`.
* `a12Matrix`, `a12Rhs`, `a12Delta`, `det_a12Matrix_eq_a12Delta`, `a12HighOrthog_iff_mulVec`,
  `a12CoeffB`, `a12CoeffG`, `a12CoeffC`, `a12CoeffA`, `a12Matrix_mulVec_a12Coeffs`,
  `eq_a12Coeffs_of_mulVec`.
* `a12Poly`, `a12NextPoly`, `isFormalOrthogPoly_a12NextPoly`, `natDegree_a12NextPoly`,
  `a12NextPoly_eq_formalOrthogPoly`.
* `a12ResidualUpdate`, `a12IterateUpdate`, `aeval_a12Poly_apply`,
  `linearResidual_a12IterateUpdate`, `lanczosFunctional_a11_eq_inner`,
  `lanczosFunctional_a13_eq_inner`, `a12CoeffF_lanczosFunctional_eq_inner`,
  `a12Matrix_lanczosFunctional_eq_inner`, `a12Rhs_lanczosFunctional_eq_inner`.

## Source correspondence

* `08-Farooq.tex` (`arXiv:1505.07102v1`):
  * Section 3.1 (lines 304–432, Eqs. (22)–(38)).
-/

public section

noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace Papers.arxiv_1505_07102

section A12Recurrence

variable {K : Type*} [Field K]

/-- The 7-parameter ansatz $A_k ((x^2 + B_k x + C_k) P_2 + (D_k x^3 + E_k x^2 + F_k x + G_k) P_3)$
used to derive recurrence relation $A_{12}$. -/
def a12GeneralPoly (Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) : K[X] :=
  C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Dₖ * X ^ 3 + C Eₖ * X ^ 2 + C Fₖ * X + C Gₖ) * P₃)

/-- Definitional expansion of `a12GeneralPoly`. -/
theorem a12GeneralPoly_def (Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) :
    a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃ =
      C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ +
        (C Dₖ * X ^ 3 + C Eₖ * X ^ 2 + C Fₖ * X + C Gₖ) * P₃) := by rfl

/-- Moment expansion of $c(X^i P)$ for `a12GeneralPoly`. -/
theorem apply_X_pow_mul_a12GeneralPoly (c : K[X] →ₗ[K] K) (i : ℕ)
    (Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) :
    c (X ^ i * a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃) =
      Aₖ * (c (X ^ (i + 2) * P₂) + Bₖ * c (X ^ (i + 1) * P₂) + Cₖ * c (X ^ i * P₂) +
        Dₖ * c (X ^ (i + 3) * P₃) + Eₖ * c (X ^ (i + 2) * P₃) + Fₖ * c (X ^ (i + 1) * P₃) +
        Gₖ * c (X ^ i * P₃)) := by
  rw [a12GeneralPoly_def]
  have hexp : X ^ i * (C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ +
        (C Dₖ * X ^ 3 + C Eₖ * X ^ 2 + C Fₖ * X + C Gₖ) * P₃)) =
      Aₖ • (X ^ (i + 2) * P₂ + Bₖ • (X ^ (i + 1) * P₂) + Cₖ • (X ^ i * P₂) +
        Dₖ • (X ^ (i + 3) * P₃) + Eₖ • (X ^ (i + 2) * P₃) + Fₖ • (X ^ (i + 1) * P₃) +
        Gₖ • (X ^ i * P₃)) := by simp only [smul_eq_C_mul, pow_add]; ring
  rw [hexp, map_smul, map_add, map_add, map_add, map_add, map_add, map_add]
  simp only [map_smul, smul_eq_mul]

/-- Evaluation at $0$ of `a12GeneralPoly` when $P_2(0) = 1$ and $P_3(0) = 1$. -/
theorem eval_zero_a12GeneralPoly {Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K} {P₂ P₃ : K[X]}
    (hP₂ : P₂.eval 0 = 1) (hP₃ : P₃.eval 0 = 1) :
    (a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃).eval 0 = Aₖ * (Cₖ + Gₖ) := by
  rw [a12GeneralPoly_def]; simp [hP₂, hP₃]

/-- Unit constant-term normalization condition for `a12GeneralPoly`. -/
theorem eval_zero_a12GeneralPoly_eq_one_iff {Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K} {P₂ P₃ : K[X]}
    (hP₂ : P₂.eval 0 = 1) (hP₃ : P₃.eval 0 = 1) :
    (a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃).eval 0 = 1 ↔ Aₖ * (Cₖ + Gₖ) = 1 := by
  rw [eval_zero_a12GeneralPoly hP₂ hP₃]

/-- Automatic low-index orthogonality $c(X^i P) = 0$ for all $i + 6 < k$. -/
theorem a12GeneralPoly_orthog_of_add_six_lt {c : K[X] →ₗ[K] K} {k i : ℕ} {P₂ P₃ : K[X]}
    (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    (hi : i + 6 < k) (Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K) :
    c (X ^ i * a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃) = 0 := by
  rw [apply_X_pow_mul_a12GeneralPoly, hP₂.orthog (by omega), hP₂.orthog (by omega),
    hP₂.orthog (by omega), hP₃.orthog (by omega), hP₃.orthog (by omega),
    hP₃.orthog (by omega), hP₃.orthog (by omega)]; ring

/-- Vanishing of $D_k$ from orthogonality at $i = k - 6$ when $k \ge 6$. -/
theorem a12GeneralPoly_eq_zero_D {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 6 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    {Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ : K} (hA : Aₖ ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (horth : c (X ^ (k - 6) * a12GeneralPoly Aₖ Bₖ Cₖ Dₖ Eₖ Fₖ Gₖ P₂ P₃) = 0) : Dₖ = 0 := by
  rw [apply_X_pow_mul_a12GeneralPoly, show k - 6 + 2 = k - 4 by omega,
    show k - 6 + 1 = k - 5 by omega, show k - 6 + 3 = k - 3 by omega,
    hP₂.orthog (i := k - 4) (by omega), hP₂.orthog (i := k - 5) (by omega),
    hP₂.orthog (i := k - 6) (by omega), hP₃.orthog (i := k - 4) (by omega),
    hP₃.orthog (i := k - 5) (by omega), hP₃.orthog (i := k - 6) (by omega)] at horth
  have hmul : Aₖ * (Dₖ * c (X ^ (k - 3) * P₃)) = 0 := by linear_combination horth
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA)).resolve_right ha13

/-- Vanishing of $E_k$ from orthogonality at $i = k - 5$ when $k \ge 5$ and $D_k = 0$. -/
theorem a12GeneralPoly_eq_zero_E {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 5 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    {Aₖ Bₖ Cₖ Eₖ Fₖ Gₖ : K} (hA : Aₖ ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (horth : c (X ^ (k - 5) * a12GeneralPoly Aₖ Bₖ Cₖ 0 Eₖ Fₖ Gₖ P₂ P₃) = 0) : Eₖ = 0 := by
  rw [apply_X_pow_mul_a12GeneralPoly, show k - 5 + 2 = k - 3 by omega,
    show k - 5 + 1 = k - 4 by omega, hP₂.orthog (i := k - 3) (by omega),
    hP₂.orthog (i := k - 4) (by omega), hP₂.orthog (i := k - 5) (by omega),
    hP₃.orthog (i := k - 4) (by omega), hP₃.orthog (i := k - 5) (by omega)] at horth
  have hmul : Aₖ * (Eₖ * c (X ^ (k - 3) * P₃)) = 0 := by linear_combination horth
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA)).resolve_right ha13

/-- Coefficient $F_k = -c(X^{k-2} P_2) / c(X^{k-3} P_3)$ in recurrence relation $A_{12}$. -/
def a12CoeffF (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  -c (X ^ (k - 2) * P₂) / c (X ^ (k - 3) * P₃)

/-- Definitional expansion of `a12CoeffF`. -/
theorem a12CoeffF_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12CoeffF c k P₂ P₃ = -c (X ^ (k - 2) * P₂) / c (X ^ (k - 3) * P₃) := by rfl

/-- Determination of $F_k$ from orthogonality at $i = k - 4$ when $k \ge 4$ and $D_k = E_k = 0$. -/
theorem a12GeneralPoly_eq_a12CoeffF {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 4 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    {Aₖ Bₖ Cₖ Fₖ Gₖ : K} (hA : Aₖ ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (horth : c (X ^ (k - 4) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) = 0) :
    Fₖ = a12CoeffF c k P₂ P₃ := by
  rw [apply_X_pow_mul_a12GeneralPoly, show k - 4 + 2 = k - 2 by omega,
    show k - 4 + 1 = k - 3 by omega, hP₂.orthog (i := k - 3) (by omega),
    hP₂.orthog (i := k - 4) (by omega), hP₃.orthog (i := k - 4) (by omega)] at horth
  have hsum : Aₖ * (c (X ^ (k - 2) * P₂) + Fₖ * c (X ^ (k - 3) * P₃)) = 0 := by
    linear_combination horth
  rw [a12CoeffF_def, eq_div_iff ha13]; linear_combination (mul_eq_zero.mp hsum).resolve_left hA

/-- The $3 \times 3$ coefficient matrix for $(B_k, C_k, G_k)$ in recurrence relation $A_{12}$. -/
def a12Matrix (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => c (X ^ (k - 2) * P₂) | 0, 1 => 0                    | 0, 2 => c (X ^ (k - 3) * P₃)
    | 1, 0 => c (X ^ (k - 1) * P₂) | 1, 1 => c (X ^ (k - 2) * P₂) | 1, 2 => c (X ^ (k - 2) * P₃)
    | 2, 0 => c (X ^ k * P₂)       | 2, 1 => c (X ^ (k - 1) * P₂) | 2, 2 => c (X ^ (k - 1) * P₃)

theorem a12Matrix_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12Matrix c k P₂ P₃ = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => c (X ^ (k - 2) * P₂) | 0, 1 => 0 | 0, 2 => c (X ^ (k - 3) * P₃)
      | 1, 0 => c (X ^ (k - 1) * P₂) | 1, 1 => c (X ^ (k - 2) * P₂) | 1, 2 => c (X ^ (k - 2) * P₃)
      | 2, 0 => c (X ^ k * P₂) | 2, 1 => c (X ^ (k - 1) * P₂) | 2, 2 => c (X ^ (k - 1) * P₃) := by
  rfl

@[simp, grind =] theorem a12Matrix_apply (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X])
    (i j : Fin 3) :
    a12Matrix c k P₂ P₃ i j = match i, j with
      | 0, 0 => c (X ^ (k - 2) * P₂) | 0, 1 => 0 | 0, 2 => c (X ^ (k - 3) * P₃)
      | 1, 0 => c (X ^ (k - 1) * P₂) | 1, 1 => c (X ^ (k - 2) * P₂) | 1, 2 => c (X ^ (k - 2) * P₃)
      | 2, 0 => c (X ^ k * P₂) | 2, 1 => c (X ^ (k - 1) * P₂) | 2, 2 => c (X ^ (k - 1) * P₃) := by
  rfl

/-- Right-hand side vector $(b_1, b_2, b_3)^T$ of the $3 \times 3$ system in $A_{12}$. -/
def a12Rhs (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) (Fₖ : K) : Fin 3 → K
  | 0 => -c (X ^ (k - 1) * P₂) - Fₖ * c (X ^ (k - 2) * P₃)
  | 1 => -c (X ^ k * P₂) - Fₖ * c (X ^ (k - 1) * P₃)
  | 2 => -c (X ^ (k + 1) * P₂) - Fₖ * c (X ^ k * P₃)

theorem a12Rhs_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) (Fₖ : K) :
    a12Rhs c k P₂ P₃ Fₖ = fun i : Fin 3 ↦ match i with
      | 0 => -c (X ^ (k - 1) * P₂) - Fₖ * c (X ^ (k - 2) * P₃)
      | 1 => -c (X ^ k * P₂) - Fₖ * c (X ^ (k - 1) * P₃)
      | 2 => -c (X ^ (k + 1) * P₂) - Fₖ * c (X ^ k * P₃) := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem a12Rhs_zero (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) (Fₖ : K) :
    a12Rhs c k P₂ P₃ Fₖ 0 = -c (X ^ (k - 1) * P₂) - Fₖ * c (X ^ (k - 2) * P₃) := by rfl
@[simp, grind =] theorem a12Rhs_one (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) (Fₖ : K) :
    a12Rhs c k P₂ P₃ Fₖ 1 = -c (X ^ k * P₂) - Fₖ * c (X ^ (k - 1) * P₃) := by rfl
@[simp, grind =] theorem a12Rhs_two (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) (Fₖ : K) :
    a12Rhs c k P₂ P₃ Fₖ 2 = -c (X ^ (k + 1) * P₂) - Fₖ * c (X ^ k * P₃) := by rfl

/-- Expanded determinant $\Delta_k$ of the $3 \times 3$ linear system for $(B_k, C_k, G_k)$. -/
def a12Delta (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  c (X ^ (k - 2) * P₂) * (c (X ^ (k - 2) * P₂) * c (X ^ (k - 1) * P₃) -
      c (X ^ (k - 1) * P₂) * c (X ^ (k - 2) * P₃)) +
    c (X ^ (k - 3) * P₃) * (c (X ^ (k - 1) * P₂) * c (X ^ (k - 1) * P₂) -
      c (X ^ k * P₂) * c (X ^ (k - 2) * P₂))

theorem a12Delta_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12Delta c k P₂ P₃ =
      c (X ^ (k - 2) * P₂) * (c (X ^ (k - 2) * P₂) * c (X ^ (k - 1) * P₃) -
          c (X ^ (k - 1) * P₂) * c (X ^ (k - 2) * P₃)) +
        c (X ^ (k - 3) * P₃) * (c (X ^ (k - 1) * P₂) * c (X ^ (k - 1) * P₂) -
          c (X ^ k * P₂) * c (X ^ (k - 2) * P₂)) := by rfl

/-- Cramer's rule coefficient $B_k$ in recurrence relation $A_{12}$. -/
def a12CoeffB (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  let Fₖ := a12CoeffF c k P₂ P₃
  (a12Rhs c k P₂ P₃ Fₖ 0 * (c (X ^ (k - 2) * P₂) * c (X ^ (k - 1) * P₃) -
        c (X ^ (k - 1) * P₂) * c (X ^ (k - 2) * P₃)) +
      c (X ^ (k - 3) * P₃) * (a12Rhs c k P₂ P₃ Fₖ 1 * c (X ^ (k - 1) * P₂) -
        a12Rhs c k P₂ P₃ Fₖ 2 * c (X ^ (k - 2) * P₂))) / a12Delta c k P₂ P₃

theorem a12CoeffB_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12CoeffB c k P₂ P₃ =
      (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 0 * (c (X ^ (k - 2) * P₂) * c (X ^ (k - 1) * P₃) -
            c (X ^ (k - 1) * P₂) * c (X ^ (k - 2) * P₃)) +
          c (X ^ (k - 3) * P₃) *
            (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 1 * c (X ^ (k - 1) * P₂) -
              a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 2 * c (X ^ (k - 2) * P₂))) /
        a12Delta c k P₂ P₃ := by rfl

/-- Coefficient $G_k$ solved from row `0` of the $3 \times 3$ linear system. -/
def a12CoeffG (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 0 - c (X ^ (k - 2) * P₂) * a12CoeffB c k P₂ P₃) /
    c (X ^ (k - 3) * P₃)

theorem a12CoeffG_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12CoeffG c k P₂ P₃ =
      (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 0 - c (X ^ (k - 2) * P₂) * a12CoeffB c k P₂ P₃) /
        c (X ^ (k - 3) * P₃) := by rfl

/-- Coefficient $C_k$ solved from row `1` of the $3 \times 3$ linear system. -/
def a12CoeffC (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 1 - c (X ^ (k - 1) * P₂) * a12CoeffB c k P₂ P₃ -
      c (X ^ (k - 2) * P₃) * a12CoeffG c k P₂ P₃) / c (X ^ (k - 2) * P₂)

theorem a12CoeffC_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12CoeffC c k P₂ P₃ =
      (a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 1 - c (X ^ (k - 1) * P₂) * a12CoeffB c k P₂ P₃ -
          c (X ^ (k - 2) * P₃) * a12CoeffG c k P₂ P₃) / c (X ^ (k - 2) * P₂) := by rfl

/-- Normalization coefficient $A_k = 1 / (C_k + G_k)$ in recurrence relation $A_{12}$. -/
def a12CoeffA (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K :=
  1 / (a12CoeffC c k P₂ P₃ + a12CoeffG c k P₂ P₃)

theorem a12CoeffA_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12CoeffA c k P₂ P₃ = 1 / (a12CoeffC c k P₂ P₃ + a12CoeffG c k P₂ P₃) := by rfl

/-- Exact determinant identity $\det(\mathrm{a12Matrix}\, c\, k\, P_2\, P_3) = \Delta_k$. -/
theorem det_a12Matrix_eq_a12Delta (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    (a12Matrix c k P₂ P₃).det = a12Delta c k P₂ P₃ := by
  rw [Matrix.det_fin_three, a12Delta_def]; simp only [a12Matrix_apply]; ring

/-- Equivalence between the high-index orthogonality conditions ($i = k-3, k-2, k-1$) for
`a12GeneralPoly` (with $D_k = E_k = 0$) and the $3 \times 3$ linear system. -/
theorem a12HighOrthog_iff_mulVec {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 3 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) {Aₖ : K} (hA : Aₖ ≠ 0)
    (Bₖ Cₖ Fₖ Gₖ : K) :
    (c (X ^ (k - 3) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) = 0 ∧
        c (X ^ (k - 2) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) = 0 ∧
        c (X ^ (k - 1) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) = 0) ↔
      a12Matrix c k P₂ P₃ *ᵥ ![Bₖ, Cₖ, Gₖ] = a12Rhs c k P₂ P₃ Fₖ := by
  have hvec2 (x y z : K) : (![x, y, z] : Fin 3 → K) 2 = z := by rfl
  have hrow0 : c (X ^ (k - 3) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) =
      Aₖ * ((a12Matrix c k P₂ P₃ *ᵥ ![Bₖ, Cₖ, Gₖ]) 0 - a12Rhs c k P₂ P₃ Fₖ 0) := by
    rw [apply_X_pow_mul_a12GeneralPoly, show k - 3 + 2 = k - 1 by omega,
      show k - 3 + 1 = k - 2 by omega, hP₂.orthog (i := k - 3) (by omega)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, a12Rhs_zero]; ring
  have hrow1 : c (X ^ (k - 2) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) =
      Aₖ * ((a12Matrix c k P₂ P₃ *ᵥ ![Bₖ, Cₖ, Gₖ]) 1 - a12Rhs c k P₂ P₃ Fₖ 1) := by
    rw [apply_X_pow_mul_a12GeneralPoly, show k - 2 + 2 = k by omega,
      show k - 2 + 1 = k - 1 by omega]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, a12Rhs_one]; ring
  have hrow2 : c (X ^ (k - 1) * a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃) =
      Aₖ * ((a12Matrix c k P₂ P₃ *ᵥ ![Bₖ, Cₖ, Gₖ]) 2 - a12Rhs c k P₂ P₃ Fₖ 2) := by
    rw [apply_X_pow_mul_a12GeneralPoly, show k - 1 + 2 = k + 1 by omega,
      show k - 1 + 1 = k by omega]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, a12Rhs_two]; ring
  rw [hrow0, hrow1, hrow2]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hvec ↦ ?_⟩
  · ext i; fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hA)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hA)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hA)
  · simp only [congrFun hvec 0, congrFun hvec 1, congrFun hvec 2, sub_self, mul_zero, and_self]

/-- Existence: `![a12CoeffB, a12CoeffC, a12CoeffG]` solves the $3 \times 3$ linear system when
$a_{11} \ne 0$, $a_{13} \ne 0$, and $\Delta_k \ne 0$. -/
theorem a12Matrix_mulVec_a12Coeffs {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (ha11 : c (X ^ (k - 2) * P₂) ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (hΔ : a12Delta c k P₂ P₃ ≠ 0) :
    a12Matrix c k P₂ P₃ *ᵥ ![a12CoeffB c k P₂ P₃, a12CoeffC c k P₂ P₃, a12CoeffG c k P₂ P₃] =
      a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) := by
  have hvec2 (x y z : K) : (![x, y, z] : Fin 3 → K) 2 = z := by rfl
  let a₁₁ := c (X ^ (k - 2) * P₂); let a₁₃ := c (X ^ (k - 3) * P₃)
  let a₂₁ := c (X ^ (k - 1) * P₂); let a₂₃ := c (X ^ (k - 2) * P₃)
  let a₃₁ := c (X ^ k * P₂); let a₃₃ := c (X ^ (k - 1) * P₃)
  let b₁ := a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 0
  let b₂ := a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 1
  let b₃ := a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃) 2
  let Δ := a₁₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (a₂₁ * a₂₁ - a₃₁ * a₁₁)
  have hB : a12CoeffB c k P₂ P₃ =
      (b₁ * (a₁₁ * a₃₃ - a₂₁ * a₂₃) + a₁₃ * (b₂ * a₂₁ - b₃ * a₁₁)) / Δ := by rw [a12CoeffB_def]; rfl
  have hG : a12CoeffG c k P₂ P₃ = (b₁ - a₁₁ * a12CoeffB c k P₂ P₃) / a₁₃ := by rw [a12CoeffG_def]
  have hC : a12CoeffC c k P₂ P₃ =
      (b₂ - a₂₁ * a12CoeffB c k P₂ P₃ - a₂₃ * a12CoeffG c k P₂ P₃) / a₁₁ := by rw [a12CoeffC_def]
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2]
    change a₁₁ * a12CoeffB c k P₂ P₃ + 0 * a12CoeffC c k P₂ P₃ + a₁₃ * a12CoeffG c k P₂ P₃ = b₁
    rw [hG, mul_div_cancel₀ _ ha13]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2]
    change a₂₁ * a12CoeffB c k P₂ P₃ + a₁₁ * a12CoeffC c k P₂ P₃ + a₂₃ * a12CoeffG c k P₂ P₃ = b₂
    rw [hC, mul_div_cancel₀ _ ha11]; ring
  · have ha11_ne : a₁₁ ≠ 0 := ha11; have ha13_ne : a₁₃ ≠ 0 := ha13
    have hΔ_ne : Δ ≠ 0 := by simpa [Δ, a12Delta_def, a₁₁, a₁₃, a₂₁, a₂₃, a₃₁, a₃₃] using hΔ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, a12Matrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hvec2]
    change a₃₁ * a12CoeffB c k P₂ P₃ + a₂₁ * a12CoeffC c k P₂ P₃ + a₃₃ * a12CoeffG c k P₂ P₃ = b₃
    rw [hC, hG, hB]; field_simp; ring

/-- Uniqueness of the solution $(B_k, C_k, G_k)$ to the $3 \times 3$ linear system when
$a_{11} \ne 0$, $a_{13} \ne 0$, and $\Delta_k \ne 0$. -/
theorem eq_a12Coeffs_of_mulVec {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (ha11 : c (X ^ (k - 2) * P₂) ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (hΔ : a12Delta c k P₂ P₃ ≠ 0) {Bₖ Cₖ Gₖ : K}
    (hsol : a12Matrix c k P₂ P₃ *ᵥ ![Bₖ, Cₖ, Gₖ] = a12Rhs c k P₂ P₃ (a12CoeffF c k P₂ P₃)) :
    Bₖ = a12CoeffB c k P₂ P₃ ∧ Cₖ = a12CoeffC c k P₂ P₃ ∧ Gₖ = a12CoeffG c k P₂ P₃ := by
  have hunit : IsUnit (a12Matrix c k P₂ P₃).det :=
    (det_a12Matrix_eq_a12Delta c k P₂ P₃) ▸ hΔ.isUnit
  have heq := hsol.trans (a12Matrix_mulVec_a12Coeffs ha11 ha13 hΔ).symm
  have hmul : ![Bₖ, Cₖ, Gₖ] = ![a12CoeffB c k P₂ P₃, a12CoeffC c k P₂ P₃, a12CoeffG c k P₂ P₃] := by
    rw [← Matrix.one_mulVec ![Bₖ, Cₖ, Gₖ], ← Matrix.nonsing_inv_mul _ hunit, ← Matrix.mulVec_mulVec,
      heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  exact ⟨congrFun hmul 0, congrFun hmul 1, congrFun hmul 2⟩

/-- The reduced 5-parameter $A_{12}$ recurrence polynomial
$A_k ((x^2 + B_k x + C_k) P_2 + (F_k x + G_k) P_3)$. -/
def a12Poly (Aₖ Bₖ Cₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) : K[X] :=
  C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Fₖ * X + C Gₖ) * P₃)

/-- Definitional expansion of `a12Poly`. -/
theorem a12Poly_def (Aₖ Bₖ Cₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) :
    a12Poly Aₖ Bₖ Cₖ Fₖ Gₖ P₂ P₃ =
      C Aₖ * ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Fₖ * X + C Gₖ) * P₃) := by rfl

/-- Setting $D_k = E_k = 0$ reduces `a12GeneralPoly` to `a12Poly`. -/
@[simp] theorem a12GeneralPoly_zero_D_E (Aₖ Bₖ Cₖ Fₖ Gₖ : K) (P₂ P₃ : K[X]) :
    a12GeneralPoly Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ P₂ P₃ = a12Poly Aₖ Bₖ Cₖ Fₖ Gₖ P₂ P₃ := by
  simp [a12GeneralPoly_def, a12Poly_def]

/-- The order-$k$ polynomial synthesized by recurrence relation $A_{12}$ from $(P_2, P_3)$. -/
def a12NextPoly (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) : K[X] :=
  a12Poly (a12CoeffA c k P₂ P₃) (a12CoeffB c k P₂ P₃) (a12CoeffC c k P₂ P₃)
    (a12CoeffF c k P₂ P₃) (a12CoeffG c k P₂ P₃) P₂ P₃

/-- Definitional expansion of `a12NextPoly`. -/
theorem a12NextPoly_def (c : K[X] →ₗ[K] K) (k : ℕ) (P₂ P₃ : K[X]) :
    a12NextPoly c k P₂ P₃ =
      a12Poly (a12CoeffA c k P₂ P₃) (a12CoeffB c k P₂ P₃) (a12CoeffC c k P₂ P₃)
        (a12CoeffF c k P₂ P₃) (a12CoeffG c k P₂ P₃) P₂ P₃ := by rfl

/-- Main $A_{12}$ recurrence synthesis theorem: for every $k \ge 3$, given order-$(k-2)$ and
order-$(k-3)$ formal orthogonal polynomials $P_2, P_3$ with $a_{11} \ne 0$, $a_{13} \ne 0$,
$\Delta_k \ne 0$, and $C_k + G_k \ne 0$, `a12NextPoly c k P₂ P₃` is a unit-normalized formal
orthogonal polynomial of order $k$. -/
theorem isFormalOrthogPoly_a12NextPoly {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 3 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    (ha11 : c (X ^ (k - 2) * P₂) ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (hΔ : a12Delta c k P₂ P₃ ≠ 0) (hCG : a12CoeffC c k P₂ P₃ + a12CoeffG c k P₂ P₃ ≠ 0) :
    IsFormalOrthogPoly c k (a12NextPoly c k P₂ P₃) := by
  set Aₖ := a12CoeffA c k P₂ P₃; set Bₖ := a12CoeffB c k P₂ P₃; set Cₖ := a12CoeffC c k P₂ P₃
  set Fₖ := a12CoeffF c k P₂ P₃; set Gₖ := a12CoeffG c k P₂ P₃
  have hACG : Aₖ * (Cₖ + Gₖ) = 1 := by
    rw [show Aₖ = a12CoeffA c k P₂ P₃ from rfl, a12CoeffA_def, one_div_mul_cancel hCG]
  have hA_ne : Aₖ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hACG; exact zero_ne_one hACG
  have hdeg_le : a12NextPoly c k P₂ P₃ ∈ degreeLE K k := by
    rw [mem_degreeLE, a12NextPoly_def, a12Poly_def]; refine (degree_mul_le _ _).trans ?_
    calc
      (C Aₖ).degree + ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂ + (C Fₖ * X + C Gₖ) * P₃).degree
          ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le ((degree_add_le _ _).trans (max_le ?_ ?_))
      _ = k := zero_add _
    · have hq2 : (X ^ 2 + C Bₖ * X + C Cₖ).degree ≤ (2 : WithBot ℕ) :=
        (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans
          (max_le (degree_X_pow_le 2) ((degree_C_mul_X_le Bₖ).trans (by decide))))
          (degree_C_le.trans (by decide)))
      have hp2 := mem_degreeLE.mp (mem_residualPolySet_iff.mp hP₂.mem_residualPolySet).1
      exact (degree_mul_le _ _).trans ((add_le_add hq2 hp2).trans
        (by exact_mod_cast (by omega : 2 + (k - 2) ≤ k)))
    · have hq3 : (C Fₖ * X + C Gₖ).degree ≤ (1 : WithBot ℕ) :=
        (degree_add_le _ _).trans (max_le (degree_C_mul_X_le Fₖ) (degree_C_le.trans (by decide)))
      have hp3 := mem_degreeLE.mp (mem_residualPolySet_iff.mp hP₃.mem_residualPolySet).1
      exact (degree_mul_le _ _).trans ((add_le_add hq3 hp3).trans
        (by exact_mod_cast (by omega : 1 + (k - 3) ≤ k)))
  have heval0 : (a12NextPoly c k P₂ P₃).eval 0 = 1 := by
    rw [a12NextPoly_def, ← a12GeneralPoly_zero_D_E,
      eval_zero_a12GeneralPoly hP₂.eval_zero hP₃.eval_zero]; exact hACG
  rw [isFormalOrthogPoly_iff, mem_residualPolySet_iff]
  refine ⟨⟨hdeg_le, heval0⟩, fun i hi ↦ ?_⟩
  rw [a12NextPoly_def, ← a12GeneralPoly_zero_D_E]
  have hhigh := (a12HighOrthog_iff_mulVec hk hP₂ hA_ne Bₖ Cₖ Fₖ Gₖ).mpr
    (a12Matrix_mulVec_a12Coeffs ha11 ha13 hΔ)
  rcases (by omega : i + 6 < k ∨ (6 ≤ k ∧ i = k - 6) ∨ (5 ≤ k ∧ i = k - 5) ∨
      (4 ≤ k ∧ i = k - 4) ∨ i = k - 3 ∨ i = k - 2 ∨ i = k - 1) with
    h6lt | ⟨hk6, rfl⟩ | ⟨hk5, rfl⟩ | ⟨hk4, rfl⟩ | rfl | rfl | rfl
  · exact a12GeneralPoly_orthog_of_add_six_lt hP₂ hP₃ h6lt Aₖ Bₖ Cₖ 0 0 Fₖ Gₖ
  · rw [apply_X_pow_mul_a12GeneralPoly, show k - 6 + 2 = k - 4 by omega,
      show k - 6 + 1 = k - 5 by omega, show k - 6 + 3 = k - 3 by omega,
      hP₂.orthog (i := k - 4) (by omega), hP₂.orthog (i := k - 5) (by omega),
      hP₂.orthog (i := k - 6) (by omega), hP₃.orthog (i := k - 4) (by omega),
      hP₃.orthog (i := k - 5) (by omega), hP₃.orthog (i := k - 6) (by omega)]; ring
  · rw [apply_X_pow_mul_a12GeneralPoly, show k - 5 + 2 = k - 3 by omega,
      show k - 5 + 1 = k - 4 by omega, hP₂.orthog (i := k - 3) (by omega),
      hP₂.orthog (i := k - 4) (by omega), hP₂.orthog (i := k - 5) (by omega),
      hP₃.orthog (i := k - 4) (by omega), hP₃.orthog (i := k - 5) (by omega)]; ring
  · rw [apply_X_pow_mul_a12GeneralPoly, show k - 4 + 2 = k - 2 by omega,
      show k - 4 + 1 = k - 3 by omega, hP₂.orthog (i := k - 3) (by omega),
      hP₂.orthog (i := k - 4) (by omega), hP₃.orthog (i := k - 4) (by omega)]
    have hF : c (X ^ (k - 2) * P₂) + Fₖ * c (X ^ (k - 3) * P₃) = 0 := by
      rw [show Fₖ = a12CoeffF c k P₂ P₃ from rfl, a12CoeffF_def, div_mul_cancel₀ _ ha13]; ring
    linear_combination Aₖ * hF
  · exact hhigh.1
  · exact hhigh.2.1
  · exact hhigh.2.2

/-- Exact degree of `a12Poly Aₖ Bₖ Cₖ Fₖ Gₖ P₂ P₃` when $k \ge 3$, $A_k \ne 0$,
$\mathrm{natDegree}(P_2) = k - 2$, and $\mathrm{natDegree}(P_3) \le k - 3$. -/
theorem natDegree_a12Poly {k : ℕ} (hk : 3 ≤ k) {Aₖ Bₖ Cₖ Fₖ Gₖ : K} (hA : Aₖ ≠ 0)
    {P₂ P₃ : K[X]} (hP₂ : P₂.natDegree = k - 2) (hP₃ : P₃.natDegree ≤ k - 3) :
    (a12Poly Aₖ Bₖ Cₖ Fₖ Gₖ P₂ P₃).natDegree = k := by
  have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP₂; omega
  have hm2 : (X ^ 2 + C Bₖ * X + C Cₖ : K[X]).Monic := by
    have hdeg1 : (C Bₖ * X + C Cₖ : K[X]).degree < (X ^ 2 : K[X]).degree := by
      rw [degree_X_pow]
      exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le Bₖ).trans_lt (by decide))
        (degree_C_le.trans_lt (by decide)))
    simpa [add_assoc] using (monic_X_pow 2).add_of_left hdeg1
  have hdeg_q2 : (X ^ 2 + C Bₖ * X + C Cₖ : K[X]).natDegree = 2 := by
    have hdeg1 : (C Bₖ * X + C Cₖ : K[X]).natDegree < (X ^ 2 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      have hcb := (natDegree_C_mul_le Bₖ X).trans natDegree_X.le
      have hc0 := natDegree_C Cₖ
      exact (natDegree_add_le _ _).trans_lt (by omega)
    simpa [add_assoc] using (natDegree_add_eq_left_of_natDegree_lt hdeg1).trans (natDegree_X_pow 2)
  have hdeg_left : ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂).natDegree = k := by
    rw [hm2.natDegree_mul' hP₂_ne, hdeg_q2, hP₂]; omega
  have hdeg_right : ((C Fₖ * X + C Gₖ) * P₃).natDegree <
      ((X ^ 2 + C Bₖ * X + C Cₖ) * P₂).natDegree := by
    rw [hdeg_left]
    have hq3 : (C Fₖ * X + C Gₖ : K[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le Fₖ X).trans natDegree_X.le)
        (by simp))
    exact (natDegree_mul_le (p := C Fₖ * X + C Gₖ) (q := P₃)).trans_lt (by omega)
  rw [a12Poly_def, natDegree_C_mul hA, natDegree_add_eq_left_of_natDegree_lt hdeg_right, hdeg_left]

/-- Exact degree $k$ of `a12NextPoly c k P₂ P₃` when $k \ge 3$, $C_k + G_k \ne 0$,
$\mathrm{natDegree}(P_2) = k - 2$, and $\mathrm{natDegree}(P_3) \le k - 3$. -/
theorem natDegree_a12NextPoly {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 3 ≤ k) (hP₂ : P₂.natDegree = k - 2) (hP₃ : P₃.natDegree ≤ k - 3)
    (hCG : a12CoeffC c k P₂ P₃ + a12CoeffG c k P₂ P₃ ≠ 0) :
    (a12NextPoly c k P₂ P₃).natDegree = k :=
  natDegree_a12Poly hk (by rw [a12CoeffA_def]; exact one_div_ne_zero hCG) hP₂ hP₃

/-- Identification of `a12NextPoly c k P₂ P₃` with `formalOrthogPoly c k` when $H_k^{(1)} \ne 0$. -/
theorem a12NextPoly_eq_formalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ} {P₂ P₃ : K[X]}
    (hk : 3 ≤ k) (hP₂ : IsFormalOrthogPoly c (k - 2) P₂) (hP₃ : IsFormalOrthogPoly c (k - 3) P₃)
    (ha11 : c (X ^ (k - 2) * P₂) ≠ 0) (ha13 : c (X ^ (k - 3) * P₃) ≠ 0)
    (hΔ : a12Delta c k P₂ P₃ ≠ 0) (hCG : a12CoeffC c k P₂ P₃ + a12CoeffG c k P₂ P₃ ≠ 0)
    (hH : hankelDet1 c k ≠ 0) : a12NextPoly c k P₂ P₃ = formalOrthogPoly c k :=
  eq_formalOrthogPoly_of_isFormalOrthogPoly hH
    (isFormalOrthogPoly_a12NextPoly hk hP₂ hP₃ ha11 ha13 hΔ hCG)

end A12Recurrence

section VectorRecurrences

/-- Residual recurrence update Eq. (37) for Algorithm $A_{12}$:
$A_k ((A^2 + B_k A + C_k I) r_2 + (F_k A + G_k I) r_3)$. -/
def a12ResidualUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ)
    (r₂ r₃ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Aₖ • ((A.toEuclideanLin ^ 2) r₂ + Bₖ • A.toEuclideanLin r₂ + Cₖ • r₂ +
    Fₖ • A.toEuclideanLin r₃ + Gₖ • r₃)

/-- Definitional expansion of `a12ResidualUpdate`. -/
theorem a12ResidualUpdate_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ)
    (r₂ r₃ : EuclideanSpace ℝ (Fin n)) :
    a12ResidualUpdate A Aₖ Bₖ Cₖ Fₖ Gₖ r₂ r₃ =
      Aₖ • ((A.toEuclideanLin ^ 2) r₂ + Bₖ • A.toEuclideanLin r₂ + Cₖ • r₂ +
        Fₖ • A.toEuclideanLin r₃ + Gₖ • r₃) := by rfl

/-- Iterate recurrence update Eq. (38) for Algorithm $A_{12}$:
$A_k (C_k x_2 + G_k x_3 - (A r_2 + B_k r_2 + F_k r_3))$. -/
def a12IterateUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ)
    (x₂ x₃ r₂ r₃ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Aₖ • (Cₖ • x₂ + Gₖ • x₃ - (A.toEuclideanLin r₂ + Bₖ • r₂ + Fₖ • r₃))

/-- Definitional expansion of `a12IterateUpdate`. -/
theorem a12IterateUpdate_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ)
    (x₂ x₃ r₂ r₃ : EuclideanSpace ℝ (Fin n)) :
    a12IterateUpdate A Aₖ Bₖ Cₖ Fₖ Gₖ x₂ x₃ r₂ r₃ =
      Aₖ • (Cₖ • x₂ + Gₖ • x₃ - (A.toEuclideanLin r₂ + Bₖ • r₂ + Fₖ • r₃)) := by rfl

/-- Krylov realization of the 5-parameter polynomial recurrence Eq. (36)/(37). -/
theorem aeval_a12Poly_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ) (P₂ P₃ : ℝ[X]) (r₀ : EuclideanSpace ℝ (Fin n)) :
    (aeval A.toEuclideanLin (a12Poly Aₖ Bₖ Cₖ Fₖ Gₖ P₂ P₃)) r₀ =
      a12ResidualUpdate A Aₖ Bₖ Cₖ Fₖ Gₖ
        ((aeval A.toEuclideanLin P₂) r₀) ((aeval A.toEuclideanLin P₃) r₀) := by
  rw [a12Poly_def, a12ResidualUpdate_def]
  simp only [map_mul, map_add, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, smul_add, smul_smul]
  rw [pow_two, mul_apply_eq_comp]; abel

/-- Residual preservation for the iterate recurrence Eq. (38): when $A_k (C_k + G_k) = 1$,
$r_2 = b - A x_2$, and $r_3 = b - A x_3$, the linear residual of `a12IterateUpdate` equals
`a12ResidualUpdate`. -/
theorem linearResidual_a12IterateUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin n)} {Aₖ Bₖ Cₖ Fₖ Gₖ : ℝ} (hACG : Aₖ * (Cₖ + Gₖ) = 1)
    {x₂ x₃ r₂ r₃ : EuclideanSpace ℝ (Fin n)}
    (hr₂ : r₂ = A.linearResidual b x₂) (hr₃ : r₃ = A.linearResidual b x₃) :
    A.linearResidual b (a12IterateUpdate A Aₖ Bₖ Cₖ Fₖ Gₖ x₂ x₃ r₂ r₃) =
      a12ResidualUpdate A Aₖ Bₖ Cₖ Fₖ Gₖ r₂ r₃ := by
  have hx₂ : A.toEuclideanLin x₂ = b - r₂ := by rw [hr₂, A.linearResidual_def]; abel
  have hx₃ : A.toEuclideanLin x₃ = b - r₃ := by rw [hr₃, A.linearResidual_def]; abel
  rw [a12IterateUpdate_def, a12ResidualUpdate_def, A.linearResidual_def,
    map_smul, map_sub, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, hx₂, hx₃]
  have hb : b = (Aₖ * (Cₖ + Gₖ)) • b := by rw [hACG, one_smul]
  conv_lhs => lhs; rw [hb]
  rw [pow_two, mul_apply_eq_comp]; module

/-- Inner-product expression for $a_{11} = c(X^{k-2} P_2) = \langle y_{k-2}, r_2 \rangle$. -/
theorem lanczosFunctional_a11_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ : ℝ[X]) :
    let r₂ := (aeval A.toEuclideanLin P₂) r₀
    lanczosFunctional A y r₀ (X ^ (k - 2) * P₂) = inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂ :=
  lanczosFunctional_X_pow_mul A y r₀ (k - 2) P₂

/-- Inner-product expression for $a_{13} = c(X^{k-3} P_3) = \langle y_{k-3}, r_3 \rangle$. -/
theorem lanczosFunctional_a13_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₃ : ℝ[X]) :
    let r₃ := (aeval A.toEuclideanLin P₃) r₀
    lanczosFunctional A y r₀ (X ^ (k - 3) * P₃) = inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 3)) y) r₃ :=
  lanczosFunctional_X_pow_mul A y r₀ (k - 3) P₃

/-- Inner-product expression for $F_k$ (Eq. (24)). -/
theorem a12CoeffF_lanczosFunctional_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ P₃ : ℝ[X]) :
    let r₂ := (aeval A.toEuclideanLin P₂) r₀
    let r₃ := (aeval A.toEuclideanLin P₃) r₀
    a12CoeffF (lanczosFunctional A y r₀) k P₂ P₃ =
      -inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂ /
        inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 3)) y) r₃ := by
  dsimp only
  rw [a12CoeffF_def, lanczosFunctional_X_pow_mul, lanczosFunctional_X_pow_mul]

/-- Entrywise inner-product representation of `a12Matrix (lanczosFunctional A y r₀) k P₂ P₃`. -/
theorem a12Matrix_lanczosFunctional_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ P₃ : ℝ[X]) :
    let r₂ := (aeval A.toEuclideanLin P₂) r₀
    let r₃ := (aeval A.toEuclideanLin P₃) r₀
    a12Matrix (lanczosFunctional A y r₀) k P₂ P₃ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂ | 0, 1 => 0
        | 0, 2 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 3)) y) r₃
        | 1, 0 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₂
        | 1, 1 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₂
        | 1, 2 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₃
        | 2, 0 => inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₂
        | 2, 1 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₂
        | 2, 2 => inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₃ := by
  dsimp only
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [a12Matrix_apply, lanczosFunctional_X_pow_mul]

/-- Inner-product representation of `a12Rhs (lanczosFunctional A y r₀) k P₂ P₃ Fₖ`. -/
theorem a12Rhs_lanczosFunctional_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (P₂ P₃ : ℝ[X]) (Fₖ : ℝ) :
    let r₂ := (aeval A.toEuclideanLin P₂) r₀
    let r₃ := (aeval A.toEuclideanLin P₃) r₀
    a12Rhs (lanczosFunctional A y r₀) k P₂ P₃ Fₖ = fun i : Fin 3 ↦ match i with
      | 0 => -inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₂ -
          Fₖ * inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 2)) y) r₃
      | 1 => -inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₂ -
          Fₖ * inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) r₃
      | 2 => -inner ℝ ((Aᵀ.toEuclideanLin ^ (k + 1)) y) r₂ -
          Fₖ * inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) r₃ := by
  dsimp only
  ext i; fin_cases i <;> simp [lanczosFunctional_X_pow_mul]

end VectorRecurrences

end Papers.arxiv_1505_07102

end
