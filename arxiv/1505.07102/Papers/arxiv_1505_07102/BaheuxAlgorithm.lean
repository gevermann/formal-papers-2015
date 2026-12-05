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
public import Papers.arxiv_1505_07102.TestProblems

/-!
# Baheux's Coupled Recurrence Algorithm $A_8 / B_{10}$

This module formalizes Section 2 of Muhammad Farooq and Abdellah Salhi, *"A New Lanczos-type
Algorithm for Systems of Linear Equations"* (`arXiv:1505.07102v1`): Baheux's coupled recurrence
relations $A_8$ and $B_{10}$ between unit-normalized formal orthogonal polynomials $P_k(x)$ and
monic adjacent formal orthogonal polynomials $P_k^{(1)}(x)$, their Euclidean inner-product
realizations for the Lanczos moment functional, the iterative solver `Algorithm A_8/B_{10}`, its
unconditional residual invariant, tolerance-guarded stopping soundness, Petrov–Galerkin Krylov
realization, exact $n$-step termination, and concrete exact-arithmetic executions on the Section 4
convection-diffusion and Hilbert benchmark systems.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1505_07102`:

* `a8GeneralPoly`, `a8Poly`, `a8Coeff`, `eq_a8Coeff_of_apply_X_pow_mul_a8Poly_eq_zero`,
  `eq_a8Coeff_of_isFormalOrthogPoly_a8Poly`, `a8GeneralPoly_coeffs_of_isFormalOrthogPoly`,
  `isFormalOrthogPoly_a8Poly`, `a8Poly_eq_formalOrthogPoly`, `coeff_a8Poly_self`.
* `b10GeneralPoly`, `b10Poly`, `b10CoeffB`, `b10Poly_coeffs_of_isAdjacentMonicFOP`,
  `b10GeneralPoly_coeffs_of_isAdjacentMonicFOP`, `isAdjacentMonicFOP_b10Poly`,
  `b10Poly_eq_adjacentMonicFOP`.
* `lanczosFunctional_X_pow_mul_pair`, `a8Coeff_lanczosFunctional`, `aeval_a8Poly_apply`,
  `lanczosIterateOfPoly_a8Poly`, `b10CoeffB_lanczosFunctional`, `aeval_b10Poly_apply`.
* `BaheuxState`, `baheuxInit`, `baheuxStep`, `baheuxSeq`, `baheuxRunFrom`, `baheuxRun`,
  `baheuxSeq_y`, `baheuxSeq_linearResidual`, `baheuxRun_linearResidual`,
  `baheuxRun_eq_baheuxSeq_of_forall_le`, `baheuxRun_norm_linearResidual_lt`.
* `BaheuxNonBreakdown`, `baheuxSeq_exists_fop`, `baheuxSeq_isLanczosIterate`,
  `BaheuxNonBreakdown.hankelDet1_eq_prod`, `BaheuxNonBreakdown.hankelDet1_ne_zero`,
  `baheuxSeq_eq_lanczosIterateOfPoly_formalOrthogPoly`, `baheuxSeq_exact_at_dim`,
  `baheuxSeq_exact_at_krylov_finrank`.
* `baheuxSeq_convDiffBlock_four_exact`, `baheuxSeq_hilbertMatrix_three_exact`.

## Source correspondence

* `08-Farooq.tex` (`arXiv:1505.07102v1`):
  * Section 2.1 (lines 214–238, Eqs. (10)–(16)):
    `a8GeneralPoly`, `a8GeneralPoly_baheux`, `a8Poly`, `a8Coeff`,
    `eq_a8Coeff_of_apply_X_pow_mul_a8Poly_eq_zero`,
    `a8GeneralPoly_coeffs_of_isFormalOrthogPoly`, `isFormalOrthogPoly_a8Poly`,
    `a8Poly_eq_formalOrthogPoly`, `coeff_a8Poly_self`, `lanczosFunctional_X_pow_mul_pair`,
    `a8Coeff_lanczosFunctional`.
  * Section 2.2 (lines 240–260, Eqs. (17)–(21)):
    `b10GeneralPoly`, `b10GeneralPoly_baheux`, `b10Poly`, `b10CoeffB`,
    `b10Poly_coeffs_of_isAdjacentMonicFOP`, `b10GeneralPoly_coeffs_of_isAdjacentMonicFOP`,
    `isAdjacentMonicFOP_b10Poly`, `b10Poly_eq_adjacentMonicFOP`, `b10CoeffB_lanczosFunctional`,
    `aeval_b10Poly_apply`.
  * Section 2.3 (lines 262–298, Algorithm 1 `Algorithm A_8/B_{10}`):
    `BaheuxState`, `baheuxInit`, `baheuxStep`, `baheuxSeq`, `baheuxRun`, `baheuxSeq_y`,
    `baheuxSeq_linearResidual`, `baheuxRun_linearResidual`, `baheuxRun_norm_linearResidual_lt`,
    `BaheuxNonBreakdown`, `baheuxSeq_exists_fop`, `baheuxSeq_isLanczosIterate`,
    `baheuxSeq_eq_lanczosIterateOfPoly_formalOrthogPoly`, `baheuxSeq_exact_at_dim`,
    `baheuxSeq_convDiffBlock_four_exact`, `baheuxSeq_hilbertMatrix_three_exact`.

## Formalization notes

In Eq. (20) (line 253), the displayed ratio writes $c(\mathbf{y}_k, \mathbf{r}_k)$ and
$c(\mathbf{y}_k, \mathbf{z}_{k-1})$, conflating the moment functional symbol $c$ with the Euclidean
inner product $(\cdot, \cdot)$. Consistent with Eq. (15) and Algorithm 1 (line 291),
the functional coefficient is formalized as `b10CoeffB`
($-C_k^1 c(X^k P_k) / c(X^k P_{k-1}^{(1)})$) and bridged to
$-C_k^1 \langle y_k, r_k \rangle / \langle y_k, z_{k-1} \rangle =
-C_k^1 \langle y_k, r_k \rangle / \langle y_{k-1}, A z_{k-1} \rangle$ in
`b10CoeffB_lanczosFunctional`.
-/

public section

noncomputable section

open Polynomial Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_1505_07102

section Field
variable {K : Type*} [Field K]

/-! ### 1. Recurrence Relation $A_8$ -/

/-- General four-parameter $A_8$ recurrence template
$(A_k X + B_k) Q_{\mathrm{prev}} + (C_k X + D_k) P_{\mathrm{prev}}$. -/
def a8GeneralPoly (Aₖ Bₖ Cₖ Dₖ : K) (Q_prev P_prev : K[X]) : K[X] :=
  (C Aₖ * X + C Bₖ) * Q_prev + (C Cₖ * X + C Dₖ) * P_prev

theorem a8GeneralPoly_def (Aₖ Bₖ Cₖ Dₖ : K) (Q_prev P_prev : K[X]) :
    a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev =
      (C Aₖ * X + C Bₖ) * Q_prev + (C Cₖ * X + C Dₖ) * P_prev := by rfl
@[simp, grind =] theorem a8GeneralPoly_baheux (Aₖ : K) (Q_prev P_prev : K[X]) :
    a8GeneralPoly Aₖ 0 0 1 Q_prev P_prev = C Aₖ * X * Q_prev + P_prev := by
  rw [a8GeneralPoly_def]; simp

/-- Reduced Baheux $A_8$ recurrence polynomial
$P_k(X) = P_{\mathrm{prev}}(X) + A_k X Q_{\mathrm{prev}}(X)$. -/
def a8Poly (Aₖ : K) (Q_prev P_prev : K[X]) : K[X] := P_prev + C Aₖ * X * Q_prev

theorem a8Poly_def (Aₖ : K) (Q_prev P_prev : K[X]) :
    a8Poly Aₖ Q_prev P_prev = P_prev + C Aₖ * X * Q_prev := by rfl

/-- Specializing `a8GeneralPoly` at $(B_k, C_k, D_k) = (0, 0, 1)$ yields `a8Poly`. -/
theorem a8GeneralPoly_eq_a8Poly (Aₖ : K) (Q_prev P_prev : K[X]) :
    a8GeneralPoly Aₖ 0 0 1 Q_prev P_prev = a8Poly Aₖ Q_prev P_prev := by
  rw [a8GeneralPoly_baheux, a8Poly_def, add_comm]

@[simp, grind =] theorem eval_zero_a8Poly (Aₖ : K) (Q_prev P_prev : K[X]) :
    (a8Poly Aₖ Q_prev P_prev).eval 0 = P_prev.eval 0 := by rw [a8Poly_def]; simp

/-- General `WithBot ℕ` degree bound for `a8Poly Aₖ Q_prev P_prev`. -/
theorem degree_a8Poly_le (Aₖ : K) (Q_prev P_prev : K[X]) :
    (a8Poly Aₖ Q_prev P_prev).degree ≤ max P_prev.degree (Q_prev.degree + 1) := by
  rw [a8Poly_def]
  refine (degree_add_le _ _).trans (max_le_max le_rfl ?_)
  rcases eq_or_ne Q_prev 0 with rfl | hQ0
  · simp
  · refine (degree_mul_le _ _).trans ?_
    rw [degree_eq_natDegree hQ0]
    exact (add_le_add_left (degree_C_mul_X_le Aₖ) (Q_prev.natDegree : WithBot ℕ)).trans_eq
      (add_comm _ _)

/-- Closure of `residualPolySet` under `a8Poly` when $1 \le k$,
$P_{\mathrm{prev}} \in \mathcal{P}_{k-1}^{(1)}(K)$, and $\mathrm{natDegree}(Q_{\mathrm{prev}}) \le
k - 1$. -/
theorem a8Poly_mem_residualPolySet {k : ℕ} (hk : 1 ≤ k) (Aₖ : K) {Q_prev P_prev : K[X]}
    (hQ : Q_prev.natDegree ≤ k - 1) (hP : P_prev ∈ residualPolySet K (k - 1)) :
    a8Poly Aₖ Q_prev P_prev ∈ residualPolySet K k := by
  rw [mem_residualPolySet_iff]
  rcases mem_residualPolySet_iff.mp hP with ⟨hP_deg, hP0⟩
  refine ⟨mem_degreeLE.mpr ((degree_a8Poly_le Aₖ Q_prev P_prev).trans (max_le ?_ ?_)), ?_⟩
  · exact (mem_degreeLE.mp hP_deg).trans (Nat.cast_le.mpr (by omega))
  · rcases eq_or_ne Q_prev 0 with rfl | hQ0
    · simp
    · rw [degree_eq_natDegree hQ0]; exact_mod_cast (by omega : Q_prev.natDegree + 1 ≤ k)
  · rw [eval_zero_a8Poly, hP0]

/-- Leading degree-$k$ coefficient of `a8Poly`: when $1 \le k$,
$P_{\mathrm{prev}} \in \mathcal{P}_{k-1}^{(1)}(K)$, and $Q_{\mathrm{prev}}$ is a monic adjacent
formal orthogonal polynomial of degree $k - 1$, the $X^k$-coefficient of
`a8Poly Aₖ Q_prev P_prev` equals $A_k$. -/
theorem coeff_a8Poly_self {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k) (Aₖ : K)
    {Q_prev P_prev : K[X]} (hP : P_prev ∈ residualPolySet K (k - 1))
    (hQ : IsAdjacentMonicFOP c (k - 1) Q_prev) :
    (a8Poly Aₖ Q_prev P_prev).coeff k = Aₖ := by
  have hP_deg : P_prev.natDegree ≤ k - 1 :=
    natDegree_le_of_degree_le (mem_degreeLE.mp (mem_residualPolySet_iff.mp hP).1)
  have hP_coeff : P_prev.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [a8Poly_def, coeff_add, hP_coeff, zero_add, mul_assoc, coeff_C_mul, hk_eq, coeff_X_mul,
    ← hQ.natDegree_eq, coeff_natDegree, hQ.monic.leadingCoeff, mul_one]

/-- Functional coefficient $A_k = -c(X^{k-1} P_{\mathrm{prev}}) / c(X^k Q_{\mathrm{prev}})$ in the
$A_8$ recurrence relation. -/
def a8Coeff (c : K[X] →ₗ[K] K) (k : ℕ) (Q_prev P_prev : K[X]) : K :=
  -c (X ^ (k - 1) * P_prev) / c (X ^ k * Q_prev)

theorem a8Coeff_def (c : K[X] →ₗ[K] K) (k : ℕ) (Q_prev P_prev : K[X]) :
    a8Coeff c k Q_prev P_prev = -c (X ^ (k - 1) * P_prev) / c (X ^ k * Q_prev) := by rfl

private lemma apply_X_pow_mul_a8Poly (c : K[X] →ₗ[K] K) (i : ℕ) (Aₖ : K)
    (Q_prev P_prev : K[X]) :
    c (X ^ i * a8Poly Aₖ Q_prev P_prev) =
      c (X ^ i * P_prev) + Aₖ * c (X ^ (i + 1) * Q_prev) := by
  rw [a8Poly_def, mul_add,
    show X ^ i * (C Aₖ * X * Q_prev) = Aₖ • (X ^ (i + 1) * Q_prev) by
      rw [smul_eq_C_mul, pow_succ']; ring,
    map_add, map_smul, smul_eq_mul]

/-- Necessity of `a8Coeff`: for $1 \le k$ and $c(X^k Q_{\mathrm{prev}}) \ne 0$, the top moment
orthogonality condition $c(X^{k-1} (P_{\mathrm{prev}} + A_k X Q_{\mathrm{prev}})) = 0$ uniquely
forces $A_k = \mathrm{a8Coeff}\, c\, k\, Q_{\mathrm{prev}}\, P_{\mathrm{prev}}$. -/
theorem eq_a8Coeff_of_apply_X_pow_mul_a8Poly_eq_zero {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Aₖ : K} {Q_prev P_prev : K[X]} (hcQ : c (X ^ k * Q_prev) ≠ 0)
    (horth : c (X ^ (k - 1) * a8Poly Aₖ Q_prev P_prev) = 0) :
    Aₖ = a8Coeff c k Q_prev P_prev := by
  rw [apply_X_pow_mul_a8Poly, Nat.sub_add_cancel hk] at horth
  rw [a8Coeff_def, eq_div_iff hcQ]
  linear_combination horth

/-- Necessity of `a8Coeff` from full order-$k$ formal orthogonality of `a8Poly`. -/
theorem eq_a8Coeff_of_isFormalOrthogPoly_a8Poly {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Aₖ : K} {Q_prev P_prev : K[X]} (hcQ : c (X ^ k * Q_prev) ≠ 0)
    (hP : IsFormalOrthogPoly c k (a8Poly Aₖ Q_prev P_prev)) :
    Aₖ = a8Coeff c k Q_prev P_prev :=
  eq_a8Coeff_of_apply_X_pow_mul_a8Poly_eq_zero hk hcQ (hP.orthog (by omega))

/-- Full four-parameter necessity for `a8GeneralPoly`: for $k \ge 3$, when $P_{\mathrm{prev}}$ and
$Q_{\mathrm{prev}}$ are the order-$(k - 1)$ unit-normalized and monic adjacent formal orthogonal
polynomials with nonvanishing boundary moments $c(Q_{\mathrm{prev}}) \ne 0$,
$c(X^{k-1} P_{\mathrm{prev}}) \ne 0$, and $c(X^k Q_{\mathrm{prev}}) \ne 0$, order-$k$ formal
orthogonality of `a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev` uniquely forces
$B_k = 0$, $C_k = 0$, $D_k = 1$, and $A_k = \mathrm{a8Coeff}\, c\, k\, Q_{\mathrm{prev}}\,
P_{\mathrm{prev}}$. -/
theorem a8GeneralPoly_coeffs_of_isFormalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 3 ≤ k)
    {Aₖ Bₖ Cₖ Dₖ : K} {Q_prev P_prev : K[X]}
    (hP_prev : IsFormalOrthogPoly c (k - 1) P_prev)
    (hQ_prev : IsAdjacentMonicFOP c (k - 1) Q_prev)
    (hcQ0 : c Q_prev ≠ 0) (hcP : c (X ^ (k - 1) * P_prev) ≠ 0) (hcQ : c (X ^ k * Q_prev) ≠ 0)
    (hP : IsFormalOrthogPoly c k (a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev)) :
    Bₖ = 0 ∧ Cₖ = 0 ∧ Dₖ = 1 ∧ Aₖ = a8Coeff c k Q_prev P_prev := by
  have horth0 : c (a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev) = 0 := by
    simpa using hP.orthog (by omega : 0 < k)
  have hB : Bₖ = 0 := by
    have hexp : a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev =
        Aₖ • (X ^ (0 + 1) * Q_prev) + Bₖ • Q_prev +
          Cₖ • (X ^ 1 * P_prev) + Dₖ • (X ^ 0 * P_prev) := by
      rw [a8GeneralPoly_def]; simp only [smul_eq_C_mul, zero_add, pow_one, pow_zero]; ring
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hQ_prev.orthog (by omega : 0 < k - 1), hP_prev.orthog (by omega : 1 < k - 1),
      hP_prev.orthog (by omega : 0 < k - 1)] at horth0
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at horth0
    exact (mul_eq_zero.mp horth0).resolve_right hcQ0
  have horth_k2 := hP.orthog (by omega : k - 2 < k)
  have hC : Cₖ = 0 := by
    have hk1 : (k - 2) + 1 = k - 1 := by omega
    have hk2 : k - 2 = (k - 3) + 1 := by omega
    have hexp : X ^ (k - 2) * a8GeneralPoly Aₖ Bₖ Cₖ Dₖ Q_prev P_prev =
        Aₖ • (X ^ ((k - 2) + 1) * Q_prev) + Bₖ • (X ^ (k - 2) * Q_prev) +
          Cₖ • (X ^ ((k - 2) + 1) * P_prev) + Dₖ • (X ^ (k - 2) * P_prev) := by
      rw [a8GeneralPoly_def]; simp only [smul_eq_C_mul, pow_add, pow_one]; ring
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hQ_prev.orthog (by omega : k - 2 < k - 1), hk2,
      hQ_prev.orthog (by omega : k - 3 < k - 1), ← hk2, hk1,
      hP_prev.orthog (by omega : k - 2 < k - 1)] at horth_k2
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at horth_k2
    exact (mul_eq_zero.mp horth_k2).resolve_right hcP
  have hD : Dₖ = 1 := by
    have heval := hP.eval_zero
    rw [a8GeneralPoly_def, hB, hC] at heval
    simpa [hP_prev.eval_zero] using heval
  subst hB hC hD
  rw [a8GeneralPoly_eq_a8Poly] at hP
  exact ⟨rfl, rfl, rfl, eq_a8Coeff_of_isFormalOrthogPoly_a8Poly (by omega) hcQ hP⟩

/-- Sufficiency of the $A_8$ recurrence: for $1 \le k$, if $P_{\mathrm{prev}}$ is an order-$(k - 1)$
unit-normalized formal orthogonal polynomial, $Q_{\mathrm{prev}}$ is a degree-$(k - 1)$ monic
adjacent formal orthogonal polynomial, and $c(X^k Q_{\mathrm{prev}}) \ne 0$, then
`a8Poly (a8Coeff c k Q_prev P_prev) Q_prev P_prev` is an order-$k$ unit-normalized formal
orthogonal polynomial for $c$. -/
theorem isFormalOrthogPoly_a8Poly {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Q_prev P_prev : K[X]} (hP : IsFormalOrthogPoly c (k - 1) P_prev)
    (hQ : IsAdjacentMonicFOP c (k - 1) Q_prev) (hcQ : c (X ^ k * Q_prev) ≠ 0) :
    IsFormalOrthogPoly c k (a8Poly (a8Coeff c k Q_prev P_prev) Q_prev P_prev) := by
  rw [isFormalOrthogPoly_iff]
  refine ⟨a8Poly_mem_residualPolySet hk _ hQ.natDegree_eq.le hP.mem_residualPolySet, fun i hi ↦ ?_⟩
  rw [apply_X_pow_mul_a8Poly]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | rfl
  · rw [hP.orthog hlt, hQ.orthog hlt, mul_zero, add_zero]
  · rw [Nat.sub_add_cancel hk, a8Coeff_def, div_mul_cancel₀ _ hcQ, add_neg_cancel]

/-- Uniqueness bridge for the $A_8$ recurrence: when $H_k^{(1)} \ne 0$ in addition to the
hypotheses of `isFormalOrthogPoly_a8Poly`, `a8Poly` coincides with the determinantal polynomial
`formalOrthogPoly c k`. -/
theorem a8Poly_eq_formalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Q_prev P_prev : K[X]} (hP : IsFormalOrthogPoly c (k - 1) P_prev)
    (hQ : IsAdjacentMonicFOP c (k - 1) Q_prev) (hcQ : c (X ^ k * Q_prev) ≠ 0)
    (hH : hankelDet1 c k ≠ 0) :
    a8Poly (a8Coeff c k Q_prev P_prev) Q_prev P_prev = formalOrthogPoly c k :=
  eq_formalOrthogPoly_of_isFormalOrthogPoly hH (isFormalOrthogPoly_a8Poly hk hP hQ hcQ)

/-! ### 2. Recurrence Relation $B_{10}$ -/

/-- General three-parameter $B_{10}$ recurrence template
$(A_k^1 X + B_k^1) Q_{\mathrm{prev}} + C_k^1 P_k$. -/
def b10GeneralPoly (A1ₖ B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) : K[X] :=
  (C A1ₖ * X + C B1ₖ) * Q_prev + C C1ₖ * Pₖ

theorem b10GeneralPoly_def (A1ₖ B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) :
    b10GeneralPoly A1ₖ B1ₖ C1ₖ Q_prev Pₖ = (C A1ₖ * X + C B1ₖ) * Q_prev + C C1ₖ * Pₖ := by rfl
@[simp, grind =] theorem b10GeneralPoly_baheux (B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) :
    b10GeneralPoly 0 B1ₖ C1ₖ Q_prev Pₖ = C B1ₖ * Q_prev + C C1ₖ * Pₖ := by
  rw [b10GeneralPoly_def]; simp

/-- Reduced Baheux $B_{10}$ recurrence polynomial
$P_k^{(1)}(X) = B_k^1 Q_{\mathrm{prev}}(X) + C_k^1 P_k(X)$. -/
def b10Poly (B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) : K[X] := C B1ₖ * Q_prev + C C1ₖ * Pₖ

theorem b10Poly_def (B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) :
    b10Poly B1ₖ C1ₖ Q_prev Pₖ = C B1ₖ * Q_prev + C C1ₖ * Pₖ := by rfl

/-- Specializing `b10GeneralPoly` at $A_k^1 = 0$ yields `b10Poly`. -/
theorem b10GeneralPoly_eq_b10Poly (B1ₖ C1ₖ : K) (Q_prev Pₖ : K[X]) :
    b10GeneralPoly 0 B1ₖ C1ₖ Q_prev Pₖ = b10Poly B1ₖ C1ₖ Q_prev Pₖ := by
  rw [b10GeneralPoly_baheux, b10Poly_def]

/-- Functional coefficient $B_k^1 = -C_k^1 c(X^k P_k) / c(X^k Q_{\mathrm{prev}})$ in the $B_{10}$
recurrence relation. -/
def b10CoeffB (c : K[X] →ₗ[K] K) (k : ℕ) (C1ₖ : K) (Q_prev Pₖ : K[X]) : K :=
  -C1ₖ * c (X ^ k * Pₖ) / c (X ^ k * Q_prev)

theorem b10CoeffB_def (c : K[X] →ₗ[K] K) (k : ℕ) (C1ₖ : K) (Q_prev Pₖ : K[X]) :
    b10CoeffB c k C1ₖ Q_prev Pₖ = -C1ₖ * c (X ^ k * Pₖ) / c (X ^ k * Q_prev) := by rfl

private lemma apply_X_pow_mul_b10Poly (c : K[X] →ₗ[K] K) (m : ℕ) (B1ₖ C1ₖ : K)
    (Q_prev Pₖ : K[X]) :
    c (X ^ m * b10Poly B1ₖ C1ₖ Q_prev Pₖ) =
      B1ₖ * c (X ^ m * Q_prev) + C1ₖ * c (X ^ m * Pₖ) := by
  rw [b10Poly_def, mul_add,
    show X ^ m * (C B1ₖ * Q_prev) = B1ₖ • (X ^ m * Q_prev) by rw [smul_eq_C_mul]; ring,
    show X ^ m * (C C1ₖ * Pₖ) = C1ₖ • (X ^ m * Pₖ) by rw [smul_eq_C_mul]; ring,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Necessity of the $B_{10}$ coefficient relations: for $1 \le k$, if $Q_{\mathrm{prev}}$ has
degree $k - 1$ as a monic adjacent formal orthogonal polynomial, $c(X^k Q_{\mathrm{prev}}) \ne 0$,
and `b10Poly B1ₖ C1ₖ Q_prev Pₖ` is a degree-$k$ monic adjacent formal orthogonal polynomial, then
$C_k^1 \cdot \mathrm{coeff}(P_k, k) = 1$ and $B_k^1 = \mathrm{b10CoeffB}\, c\, k\, C_k^1\,
Q_{\mathrm{prev}}\, P_k$. -/
theorem b10Poly_coeffs_of_isAdjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {B1ₖ C1ₖ : K} {Q_prev Pₖ : K[X]} (hQ_prev : IsAdjacentMonicFOP c (k - 1) Q_prev)
    (hcQ : c (X ^ k * Q_prev) ≠ 0) (hQ : IsAdjacentMonicFOP c k (b10Poly B1ₖ C1ₖ Q_prev Pₖ)) :
    C1ₖ * Pₖ.coeff k = 1 ∧ B1ₖ = b10CoeffB c k C1ₖ Q_prev Pₖ := by
  have hQ_coeff : Q_prev.coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hQ_prev.natDegree_eq]; omega)
  have hmonic : (b10Poly B1ₖ C1ₖ Q_prev Pₖ).coeff k = 1 := by
    rw [← hQ.natDegree_eq, coeff_natDegree, hQ.monic.leadingCoeff]
  rw [b10Poly_def, coeff_add, coeff_C_mul, coeff_C_mul, hQ_coeff, mul_zero, zero_add] at hmonic
  have horth := hQ.orthog (by omega : k - 1 < k)
  rw [Nat.sub_add_cancel hk, apply_X_pow_mul_b10Poly] at horth
  refine ⟨hmonic, ?_⟩
  rw [b10CoeffB_def, eq_div_iff hcQ]
  linear_combination horth

/-- Full three-parameter necessity for `b10GeneralPoly`: for $k \ge 2$, when $Q_{\mathrm{prev}}$ is
an order-$(k - 1)$ monic adjacent formal orthogonal polynomial, $P_k$ is an order-$k$
unit-normalized formal orthogonal polynomial, and $c(X^k Q_{\mathrm{prev}}) \ne 0$, order-$k$ monic
adjacent formal orthogonality of `b10GeneralPoly A1ₖ B1ₖ C1ₖ Q_prev Pₖ` forces $A_k^1 = 0$,
$C_k^1 \cdot \mathrm{coeff}(P_k, k) = 1$, and
$B_k^1 = \mathrm{b10CoeffB}\, c\, k\, C_k^1\, Q_{\mathrm{prev}}\, P_k$. -/
theorem b10GeneralPoly_coeffs_of_isAdjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 2 ≤ k)
    {A1ₖ B1ₖ C1ₖ : K} {Q_prev Pₖ : K[X]} (hQ_prev : IsAdjacentMonicFOP c (k - 1) Q_prev)
    (hPₖ : IsFormalOrthogPoly c k Pₖ) (hcQ : c (X ^ k * Q_prev) ≠ 0)
    (hQ : IsAdjacentMonicFOP c k (b10GeneralPoly A1ₖ B1ₖ C1ₖ Q_prev Pₖ)) :
    A1ₖ = 0 ∧ C1ₖ * Pₖ.coeff k = 1 ∧ B1ₖ = b10CoeffB c k C1ₖ Q_prev Pₖ := by
  have horth := hQ.orthog (by omega : k - 2 < k)
  have hk1 : (k - 2) + 1 = k - 1 := by omega
  have hk0 : (X : K[X]) ^ k = X ^ (k - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hA1 : A1ₖ = 0 := by
    have hexp : X ^ (k - 1) * b10GeneralPoly A1ₖ B1ₖ C1ₖ Q_prev Pₖ =
        A1ₖ • (X ^ k * Q_prev) + B1ₖ • (X ^ ((k - 2) + 1) * Q_prev) +
          C1ₖ • (X ^ (k - 1) * Pₖ) := by
      rw [b10GeneralPoly_def, hk1, hk0]; simp only [smul_eq_C_mul]; ring
    rw [hk1, hexp, map_add, map_add, map_smul, map_smul, map_smul,
      hQ_prev.orthog (by omega : k - 2 < k - 1), hPₖ.orthog (by omega : k - 1 < k)] at horth
    simp only [smul_eq_mul, mul_zero, add_zero] at horth
    exact (mul_eq_zero.mp horth).resolve_right hcQ
  subst hA1
  rw [b10GeneralPoly_eq_b10Poly] at hQ
  exact ⟨rfl, b10Poly_coeffs_of_isAdjacentMonicFOP (by omega) hQ_prev hcQ hQ⟩

/-- Sufficiency of the $B_{10}$ recurrence: for $1 \le k$, if $Q_{\mathrm{prev}}$ is a degree-$(k -
1)$ monic adjacent formal orthogonal polynomial, $P_k$ is an order-$k$ unit-normalized formal
orthogonal polynomial with nonzero degree-$k$ coefficient $A_k \ne 0$, and
$c(X^k Q_{\mathrm{prev}}) \ne 0$, then setting $C_k^1 = A_k^{-1}$ and
$B_k^1 = \mathrm{b10CoeffB}\, c\, k\, A_k^{-1}\, Q_{\mathrm{prev}}\, P_k$ yields a degree-$k$ monic
adjacent formal orthogonal polynomial `b10Poly B1ₖ Aₖ⁻¹ Q_prev Pₖ`. -/
theorem isAdjacentMonicFOP_b10Poly {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Q_prev Pₖ : K[X]} {Aₖ : K} (hQ_prev : IsAdjacentMonicFOP c (k - 1) Q_prev)
    (hPₖ : IsFormalOrthogPoly c k Pₖ) (hcoeff : Pₖ.coeff k = Aₖ) (hAₖ : Aₖ ≠ 0)
    (hcQ : c (X ^ k * Q_prev) ≠ 0) :
    IsAdjacentMonicFOP c k (b10Poly (b10CoeffB c k Aₖ⁻¹ Q_prev Pₖ) Aₖ⁻¹ Q_prev Pₖ) := by
  set B1ₖ := b10CoeffB c k Aₖ⁻¹ Q_prev Pₖ
  set Qₖ := b10Poly B1ₖ Aₖ⁻¹ Q_prev Pₖ
  have hdeg_le : Qₖ.natDegree ≤ k := by
    rw [show Qₖ = C B1ₖ * Q_prev + C Aₖ⁻¹ * Pₖ from b10Poly_def _ _ _ _]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by rw [hQ_prev.natDegree_eq]; omega))
      ((natDegree_C_mul_le _ _).trans hPₖ.natDegree_le))
  have hcoeff_k : Qₖ.coeff k = 1 := by
    have hQ_coeff : Q_prev.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hQ_prev.natDegree_eq]; omega)
    rw [show Qₖ = C B1ₖ * Q_prev + C Aₖ⁻¹ * Pₖ from b10Poly_def _ _ _ _,
      coeff_add, coeff_C_mul, coeff_C_mul, hQ_coeff, hcoeff, mul_zero, zero_add,
      inv_mul_cancel₀ hAₖ]
  have hdeg : Qₖ.natDegree = k :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (hcoeff_k.trans_ne one_ne_zero))
  rw [isAdjacentMonicFOP_iff]
  refine ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff_k], hdeg, fun i hi ↦ ?_⟩
  rw [show Qₖ = b10Poly B1ₖ Aₖ⁻¹ Q_prev Pₖ from rfl, apply_X_pow_mul_b10Poly]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | rfl
  · rw [hQ_prev.orthog hlt, hPₖ.orthog (by omega : i + 1 < k), mul_zero, mul_zero, add_zero]
  · rw [Nat.sub_add_cancel hk]; dsimp only [B1ₖ]; rw [b10CoeffB_def, div_mul_cancel₀ _ hcQ]; ring

/-- Uniqueness bridge for the $B_{10}$ recurrence: when $H_k^{(1)} \ne 0$ in addition to the
hypotheses of `isAdjacentMonicFOP_b10Poly`, `b10Poly` coincides with the determinantal monic
adjacent formal orthogonal polynomial `adjacentMonicFOP c k`. -/
theorem b10Poly_eq_adjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ} (hk : 1 ≤ k)
    {Q_prev Pₖ : K[X]} {Aₖ : K} (hQ_prev : IsAdjacentMonicFOP c (k - 1) Q_prev)
    (hPₖ : IsFormalOrthogPoly c k Pₖ) (hcoeff : Pₖ.coeff k = Aₖ) (hAₖ : Aₖ ≠ 0)
    (hcQ : c (X ^ k * Q_prev) ≠ 0) (hH : hankelDet1 c k ≠ 0) :
    b10Poly (b10CoeffB c k Aₖ⁻¹ Q_prev Pₖ) Aₖ⁻¹ Q_prev Pₖ = adjacentMonicFOP c k :=
  eq_adjacentMonicFOP_of_isAdjacentMonicFOP hH
    (isAdjacentMonicFOP_b10Poly hk hQ_prev hPₖ hcoeff hAₖ hcQ)

end Field

/-! ### 3. Inner-Product Identities and Polynomial Operator Updates on $\mathbb{R}^n$ -/

private lemma inner_euclidean_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i : Fin n, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_transpose_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Aᵀ.toEuclideanLin u) v = inner ℝ u (A.toEuclideanLin v) := by
  rw [inner_euclidean_eq_sum, inner_euclidean_eq_sum]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coupled inner-product moment identities for residual vector $r_k = P_k(A) r_0$, auxiliary
vector $z_k = Q_k(A) r_0$, and shadow Krylov vector $y_k = (A^T)^k y$:
$c(X^k P_k) = \langle y_k, r_k \rangle$ and $c(X^k Q_k) = \langle y_k, z_k \rangle$. -/
theorem lanczosFunctional_X_pow_mul_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (Pₖ Qₖ : ℝ[X]) :
    let yₖ := (Aᵀ.toEuclideanLin ^ k) y
    let rₖ := (aeval A.toEuclideanLin Pₖ) r₀
    let zₖ := (aeval A.toEuclideanLin Qₖ) r₀
    lanczosFunctional A y r₀ (X ^ k * Pₖ) = inner ℝ yₖ rₖ ∧
      lanczosFunctional A y r₀ (X ^ k * Qₖ) = inner ℝ yₖ zₖ :=
  ⟨lanczosFunctional_X_pow_mul A y r₀ k Pₖ, lanczosFunctional_X_pow_mul A y r₀ k Qₖ⟩

/-- Euclidean inner-product representations of `a8Coeff` for `lanczosFunctional A y r₀` when
$1 \le k$: both $-\langle y_{k-1}, r_{k-1} \rangle / \langle y_k, z_{k-1} \rangle$ and
$-\langle y_{k-1}, r_{k-1} \rangle / \langle y_{k-1}, A z_{k-1} \rangle$. -/
theorem a8Coeff_lanczosFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (Q_prev P_prev : ℝ[X]) :
    let y_prev := (Aᵀ.toEuclideanLin ^ (k - 1)) y
    let yₖ := (Aᵀ.toEuclideanLin ^ k) y
    let r_prev := (aeval A.toEuclideanLin P_prev) r₀
    let z_prev := (aeval A.toEuclideanLin Q_prev) r₀
    a8Coeff (lanczosFunctional A y r₀) k Q_prev P_prev =
        -inner ℝ y_prev r_prev / inner ℝ yₖ z_prev ∧
      a8Coeff (lanczosFunctional A y r₀) k Q_prev P_prev =
        -inner ℝ y_prev r_prev / inner ℝ y_prev (A.toEuclideanLin z_prev) := by
  dsimp only
  have h1 : a8Coeff (lanczosFunctional A y r₀) k Q_prev P_prev =
      -inner ℝ ((Aᵀ.toEuclideanLin ^ (k - 1)) y) ((aeval A.toEuclideanLin P_prev) r₀) /
        inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) ((aeval A.toEuclideanLin Q_prev) r₀) := by
    rw [a8Coeff_def, lanczosFunctional_X_pow_mul, lanczosFunctional_X_pow_mul]
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', mul_apply_eq_comp]
  exact inner_transpose_toEuclideanLin A _ _

/-- Operator evaluation of `a8Poly`: $(P_{\mathrm{prev}} + A_k X Q_{\mathrm{prev}})(A) r_0 =
P_{\mathrm{prev}}(A) r_0 + A_k A (Q_{\mathrm{prev}}(A) r_0)$. -/
theorem aeval_a8Poly_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Aₖ : ℝ)
    (Q_prev P_prev : ℝ[X]) (r₀ : EuclideanSpace ℝ (Fin n)) :
    (aeval A.toEuclideanLin (a8Poly Aₖ Q_prev P_prev)) r₀ =
      (aeval A.toEuclideanLin P_prev) r₀ +
        Aₖ • A.toEuclideanLin ((aeval A.toEuclideanLin Q_prev) r₀) := by
  rw [a8Poly_def, map_add, map_mul, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]

/-- Krylov iterate update induced by `a8Poly`: when $P_{\mathrm{prev}}(0) = 1$,
$\mathrm{lanczosIterateOfPoly}\, A\, b\, x_0\, (\mathrm{a8Poly}\, A_k\, Q_{\mathrm{prev}}\,
P_{\mathrm{prev}}) = \mathrm{lanczosIterateOfPoly}\, A\, b\, x_0\, P_{\mathrm{prev}} -
A_k Q_{\mathrm{prev}}(A) r_0$. -/
theorem lanczosIterateOfPoly_a8Poly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (Aₖ : ℝ) (Q_prev : ℝ[X]) {P_prev : ℝ[X]}
    (hP0 : P_prev.eval 0 = 1) :
    lanczosIterateOfPoly A b x₀ (a8Poly Aₖ Q_prev P_prev) =
      lanczosIterateOfPoly A b x₀ P_prev -
        Aₖ • (aeval A.toEuclideanLin Q_prev) (A.linearResidual b x₀) := by
  have hc0_prev : (1 - P_prev).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, hP0, sub_self]
  have hfac_prev : X * (1 - P_prev).divX = 1 - P_prev := by
    have h := X_mul_divX_add (1 - P_prev); rwa [hc0_prev, C_0, add_zero] at h
  have hc0_new : (1 - a8Poly Aₖ Q_prev P_prev).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, eval_zero_a8Poly, hP0, sub_self]
  have hfac_new : X * (1 - a8Poly Aₖ Q_prev P_prev).divX = 1 - a8Poly Aₖ Q_prev P_prev := by
    have h := X_mul_divX_add (1 - a8Poly Aₖ Q_prev P_prev); rwa [hc0_new, C_0, add_zero] at h
  have hdiv : (1 - a8Poly Aₖ Q_prev P_prev).divX = (1 - P_prev).divX - C Aₖ * Q_prev := by
    refine mul_right_injective₀ X_ne_zero ?_
    dsimp only
    rw [hfac_new, a8Poly_def, mul_sub]
    linear_combination -hfac_prev
  rw [lanczosIterateOfPoly_def, lanczosIterateOfPoly_def, hdiv, map_sub, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sub_apply,
    LinearMap.smul_apply, add_sub_assoc]

/-- Euclidean inner-product representations of `b10CoeffB` for `lanczosFunctional A y r₀` when
$1 \le k$: both $-C_k^1 \langle y_k, r_k \rangle / \langle y_k, z_{k-1} \rangle$ and
$-C_k^1 \langle y_k, r_k \rangle / \langle y_{k-1}, A z_{k-1} \rangle$. -/
theorem b10CoeffB_lanczosFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (C1ₖ : ℝ) (Q_prev Pₖ : ℝ[X]) :
    let y_prev := (Aᵀ.toEuclideanLin ^ (k - 1)) y
    let yₖ := (Aᵀ.toEuclideanLin ^ k) y
    let rₖ := (aeval A.toEuclideanLin Pₖ) r₀
    let z_prev := (aeval A.toEuclideanLin Q_prev) r₀
    b10CoeffB (lanczosFunctional A y r₀) k C1ₖ Q_prev Pₖ =
        -C1ₖ * inner ℝ yₖ rₖ / inner ℝ yₖ z_prev ∧
      b10CoeffB (lanczosFunctional A y r₀) k C1ₖ Q_prev Pₖ =
        -C1ₖ * inner ℝ yₖ rₖ / inner ℝ y_prev (A.toEuclideanLin z_prev) := by
  dsimp only
  have h1 : b10CoeffB (lanczosFunctional A y r₀) k C1ₖ Q_prev Pₖ =
      -C1ₖ * inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) ((aeval A.toEuclideanLin Pₖ) r₀) /
        inner ℝ ((Aᵀ.toEuclideanLin ^ k) y) ((aeval A.toEuclideanLin Q_prev) r₀) := by
    rw [b10CoeffB_def, lanczosFunctional_X_pow_mul, lanczosFunctional_X_pow_mul]
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', mul_apply_eq_comp]
  exact inner_transpose_toEuclideanLin A _ _

/-- Operator evaluation of `b10Poly` yielding the auxiliary-vector recurrence
$z_k = B_k^1 z_{k-1} + C_k^1 r_k$. -/
theorem aeval_b10Poly_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B1ₖ C1ₖ : ℝ)
    (Q_prev Pₖ : ℝ[X]) (r₀ : EuclideanSpace ℝ (Fin n)) :
    (aeval A.toEuclideanLin (b10Poly B1ₖ C1ₖ Q_prev Pₖ)) r₀ =
      B1ₖ • (aeval A.toEuclideanLin Q_prev) r₀ +
        C1ₖ • (aeval A.toEuclideanLin Pₖ) r₀ := by
  rw [b10Poly_def, map_add, map_mul, map_mul, aeval_C, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    smul_mul_assoc, one_mul, one_mul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]

/-! ### 4. Baheux's Iterative Solver (`Algorithm A_8/B_{10}`) and Invariants -/

/-- Iteration state $(x, r, z, y)$ of Baheux's coupled recurrence solver on $\mathbb{R}^n$. -/
@[ext]
structure BaheuxState (n : ℕ) where
  /-- Current approximate solution vector $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual vector $r_k \in \mathbb{R}^n$. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Current auxiliary direction vector $z_k \in \mathbb{R}^n$. -/
  z : EuclideanSpace ℝ (Fin n)
  /-- Current shadow Krylov vector $y_k \in \mathbb{R}^n$. -/
  y : EuclideanSpace ℝ (Fin n)

/-- Initial state $(x_0, b - A x_0, b - A x_0, y)$ of Baheux's coupled recurrence solver. -/
def baheuxInit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : BaheuxState n :=
  ⟨x₀, A.linearResidual b x₀, A.linearResidual b x₀, y⟩

theorem baheuxInit_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) :
    baheuxInit A b x₀ y = ⟨x₀, A.linearResidual b x₀, A.linearResidual b x₀, y⟩ := by rfl
@[simp, grind =] theorem baheuxInit_x {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : (baheuxInit A b x₀ y).x = x₀ := by rfl
@[simp, grind =] theorem baheuxInit_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : (baheuxInit A b x₀ y).r = A.linearResidual b x₀ := by
  rfl
@[simp, grind =] theorem baheuxInit_z {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : (baheuxInit A b x₀ y).z = A.linearResidual b x₀ := by
  rfl
@[simp, grind =] theorem baheuxInit_y {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : (baheuxInit A b x₀ y).y = y := by rfl

/-- One full iteration step of Baheux's $A_8 / B_{10}$ solver on $\mathbb{R}^n$. -/
def baheuxStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) : BaheuxState n :=
  let A_next := -inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)
  let r_next := s.r + A_next • A.toEuclideanLin s.z
  let x_next := s.x - A_next • s.z
  let y_next := Aᵀ.toEuclideanLin s.y
  let C1_next := A_next⁻¹
  let B1_next := -C1_next * inner ℝ y_next r_next / inner ℝ s.y (A.toEuclideanLin s.z)
  let z_next := B1_next • s.z + C1_next • r_next
  ⟨x_next, r_next, z_next, y_next⟩

theorem baheuxStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) :
    baheuxStep A s =
      let A_next := -inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)
      let r_next := s.r + A_next • A.toEuclideanLin s.z
      let x_next := s.x - A_next • s.z
      let y_next := Aᵀ.toEuclideanLin s.y
      let C1_next := A_next⁻¹
      let B1_next := -C1_next * inner ℝ y_next r_next / inner ℝ s.y (A.toEuclideanLin s.z)
      let z_next := B1_next • s.z + C1_next • r_next
      ⟨x_next, r_next, z_next, y_next⟩ := by rfl

theorem baheuxStep_x {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) :
    (baheuxStep A s).x =
      s.x - (-inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)) • s.z := by rfl
theorem baheuxStep_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) :
    (baheuxStep A s).r =
      s.r + (-inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)) • A.toEuclideanLin s.z := by
  rfl
theorem baheuxStep_z {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) :
    (baheuxStep A s).z =
      let A_next := -inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)
      let r_next := s.r + A_next • A.toEuclideanLin s.z
      let y_next := Aᵀ.toEuclideanLin s.y
      let C1_next := A_next⁻¹
      let B1_next := -C1_next * inner ℝ y_next r_next / inner ℝ s.y (A.toEuclideanLin s.z)
      B1_next • s.z + C1_next • r_next := by rfl
@[simp, grind =] theorem baheuxStep_y {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : BaheuxState n) :
    (baheuxStep A s).y = Aᵀ.toEuclideanLin s.y := by rfl

/-- Unconditional iterate sequence `k ↦ s_k` generated by `baheuxInit` and `baheuxStep`. -/
def baheuxSeq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : ℕ → BaheuxState n
  | 0 => baheuxInit A b x₀ y
  | k + 1 => baheuxStep A (baheuxSeq A b x₀ y k)

@[simp, grind =] theorem baheuxSeq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : baheuxSeq A b x₀ y 0 = baheuxInit A b x₀ y := by rfl
@[simp, grind =] theorem baheuxSeq_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    baheuxSeq A b x₀ y (k + 1) = baheuxStep A (baheuxSeq A b x₀ y k) := by rfl

/-- Representation of `baheuxSeq` as `Function.iterate` of `baheuxStep` from `baheuxInit`. -/
theorem baheuxSeq_eq_iterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    baheuxSeq A b x₀ y k = (baheuxStep A)^[k] (baheuxInit A b x₀ y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [baheuxSeq_succ, ih, Function.iterate_succ_apply']

/-- Tail-recursive tolerance-guarded loop executing at most `steps` iterations of Baheux's
$A_8 / B_{10}$ solver from starting state `s`, halting as soon as $\|r_{\mathrm{next}}\| <
\varepsilon$. -/
def baheuxRunFrom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    ℕ → BaheuxState n → BaheuxState n
  | 0, s => s
  | m + 1, s =>
    let A_next := -inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)
    let r_next := s.r + A_next • A.toEuclideanLin s.z
    let x_next := s.x - A_next • s.z
    if ε ≤ ‖r_next‖ then baheuxRunFrom A ε m (baheuxStep A s) else ⟨x_next, r_next, s.z, s.y⟩

@[simp, grind =] theorem baheuxRunFrom_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (s : BaheuxState n) : baheuxRunFrom A ε 0 s = s := by rfl
theorem baheuxRunFrom_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (m : ℕ)
    (s : BaheuxState n) :
    baheuxRunFrom A ε (m + 1) s =
      let A_next := -inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)
      let r_next := s.r + A_next • A.toEuclideanLin s.z
      let x_next := s.x - A_next • s.z
      if ε ≤ ‖r_next‖ then baheuxRunFrom A ε m (baheuxStep A s) else ⟨x_next, r_next, s.z, s.y⟩ :=
  by rfl

/-- Tolerance-guarded execution of Baheux's $A_8 / B_{10}$ algorithm from `(x₀, b - A x₀, b - A
x₀, y)` for at most `maxSteps` iterations with stopping threshold `ε`. -/
def baheuxRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) : BaheuxState n :=
  baheuxRunFrom A ε maxSteps (baheuxInit A b x₀ y)

theorem baheuxRun_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) :
    baheuxRun A b x₀ y ε maxSteps = baheuxRunFrom A ε maxSteps (baheuxInit A b x₀ y) := by rfl
@[simp, grind =] theorem baheuxRun_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    baheuxRun A b x₀ y ε 0 = baheuxInit A b x₀ y := by rfl

/-- Unconditional shadow-vector formula: at every step $k \in \mathbb{N}$,
`(baheuxSeq A b x₀ y k).y = (Aᵀ.toEuclideanLin ^ k) y`. -/
@[simp, grind =] theorem baheuxSeq_y {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (baheuxSeq A b x₀ y k).y = (Aᵀ.toEuclideanLin ^ k) y := by
  induction k with
  | zero => simp
  | succ k ih => rw [baheuxSeq_succ, baheuxStep_y, ih, pow_succ', mul_apply_eq_comp]

private lemma linearResidual_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x z : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    A.linearResidual b (x - α • z) = A.linearResidual b x + α • A.toEuclideanLin z := by
  rw [linearResidual_def, linearResidual_def, map_sub, map_smul]; abel

private lemma baheuxStep_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : BaheuxState n} (hs : s.r = A.linearResidual b s.x) :
    (baheuxStep A s).r = A.linearResidual b (baheuxStep A s).x := by
  rw [baheuxStep_x, baheuxStep_r, linearResidual_sub_smul, ← hs]

/-- Unconditional residual invariant for `baheuxSeq`: for every $k \in \mathbb{N}$ (even across
zero denominators), $r_k = b - A x_k$. -/
theorem baheuxSeq_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (baheuxSeq A b x₀ y k).r = A.linearResidual b (baheuxSeq A b x₀ y k).x := by
  induction k with
  | zero => simp
  | succ k ih => exact baheuxStep_linearResidual A b ih

private lemma baheuxRunFrom_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (steps : ℕ) {s : BaheuxState n}
    (hs : s.r = A.linearResidual b s.x) :
    (baheuxRunFrom A ε steps s).r = A.linearResidual b (baheuxRunFrom A ε steps s).x := by
  induction steps generalizing s with
  | zero => exact hs
  | succ m ih =>
    rw [baheuxRunFrom_succ]; dsimp only; split_ifs
    · exact ih (baheuxStep_linearResidual A b hs)
    · simp only [linearResidual_sub_smul, ← hs]

/-- Unconditional residual invariant for the tolerance-guarded runner `baheuxRun`: at every step
budget `maxSteps`, the returned state satisfies $r = b - A x$. -/
theorem baheuxRun_linearResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) :
    (baheuxRun A b x₀ y ε maxSteps).r =
      A.linearResidual b (baheuxRun A b x₀ y ε maxSteps).x :=
  baheuxRunFrom_linearResidual A b ε maxSteps rfl

private lemma baheuxRunFrom_eq_iterate_of_forall_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (steps : ℕ) (s : BaheuxState n)
    (hge : ∀ j < steps, ε ≤ ‖((baheuxStep A)^[j + 1] s).r‖) :
    baheuxRunFrom A ε steps s = (baheuxStep A)^[steps] s := by
  induction steps generalizing s with
  | zero => rfl
  | succ m ih =>
    have h0 : ε ≤ ‖(baheuxStep A s).r‖ := by simpa using hge 0 (Nat.zero_lt_succ m)
    rw [baheuxRunFrom_succ]; dsimp only
    rw [show s.r + (-inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)) • A.toEuclideanLin s.z =
      (baheuxStep A s).r from rfl, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
      ih (baheuxStep A s) fun j hj ↦ ?_, Function.iterate_succ_apply]
    simpa [Function.iterate_succ_apply] using hge (j + 1) (Nat.succ_lt_succ hj)

/-- Whenever all intermediate residual norms through step `maxSteps` are at least `ε`, `baheuxRun`
executes all `maxSteps` full steps and agrees identically with `baheuxSeq`. -/
theorem baheuxRun_eq_baheuxSeq_of_forall_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ)
    (hge : ∀ j < maxSteps, ε ≤ ‖(baheuxSeq A b x₀ y (j + 1)).r‖) :
    baheuxRun A b x₀ y ε maxSteps = baheuxSeq A b x₀ y maxSteps := by
  rw [baheuxRun_def, baheuxSeq_eq_iterate]
  refine baheuxRunFrom_eq_iterate_of_forall_le A ε maxSteps (baheuxInit A b x₀ y) fun j hj ↦ ?_
  rw [← baheuxSeq_eq_iterate]; exact hge j hj

private lemma baheuxRunFrom_norm_r_lt_of_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (steps : ℕ) (s : BaheuxState n)
    (hlt : ∃ j < steps, ‖((baheuxStep A)^[j + 1] s).r‖ < ε) :
    ‖(baheuxRunFrom A ε steps s).r‖ < ε := by
  induction steps generalizing s with
  | zero => rcases hlt with ⟨_, hj, -⟩; omega
  | succ m ih =>
    rw [baheuxRunFrom_succ]; dsimp only
    set r_next :=
      s.r + (-inner ℝ s.y s.r / inner ℝ s.y (A.toEuclideanLin s.z)) • A.toEuclideanLin s.z
    have hr_eq : r_next = (baheuxStep A s).r := rfl
    split_ifs with hge
    · rcases hlt with ⟨_ | j, hj, hj_lt⟩
      · simp only [zero_add, Function.iterate_one, ← hr_eq] at hj_lt
        exact absurd hj_lt (not_lt.mpr hge)
      · exact ih (baheuxStep A s) ⟨j, by omega, by simpa [Function.iterate_succ_apply] using hj_lt⟩
    · exact lt_of_not_ge hge

/-- Stopping soundness for `baheuxRun`: if the returned state has `‖r‖ < ε` (or if some iterate
`j + 1` with $j < \mathrm{maxSteps}$ of `baheuxSeq` satisfies `‖r_{j+1}‖ < ε`), the returned vector
`x` satisfies `‖b - A x‖ < ε`. -/
theorem baheuxRun_norm_linearResidual_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (maxSteps : ℕ) :
    (‖(baheuxRun A b x₀ y ε maxSteps).r‖ < ε →
        ‖A.linearResidual b (baheuxRun A b x₀ y ε maxSteps).x‖ < ε) ∧
      ((∃ j < maxSteps, ‖(baheuxSeq A b x₀ y (j + 1)).r‖ < ε) →
        ‖A.linearResidual b (baheuxRun A b x₀ y ε maxSteps).x‖ < ε) := by
  rw [← baheuxRun_linearResidual A b x₀ y ε maxSteps]
  refine ⟨id, fun ⟨j, hj, hlt⟩ ↦ ?_⟩
  rw [baheuxRun_def]
  exact baheuxRunFrom_norm_r_lt_of_exists A ε maxSteps (baheuxInit A b x₀ y)
    ⟨j, hj, by rwa [← baheuxSeq_eq_iterate]⟩

/-! ### 5. Non-Breakdown, Formal Orthogonal Polynomial Realization, and Exact Termination -/

/-- Exact non-breakdown predicate for `baheuxSeq` through step $k$: all denominators
$\langle y_j, A z_j \rangle$ for $j < k$ are nonzero, and all numerators $\langle y_j, r_j \rangle$
needed to form intermediate auxiliary vectors $z_{j+1}$ ($j + 1 < k$) are nonzero. -/
def BaheuxNonBreakdown {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  (∀ j < k, inner ℝ (baheuxSeq A b x₀ y j).y (A.toEuclideanLin (baheuxSeq A b x₀ y j).z) ≠ 0) ∧
    (∀ j, j + 1 < k → inner ℝ (baheuxSeq A b x₀ y j).y (baheuxSeq A b x₀ y j).r ≠ 0)

theorem baheuxNonBreakdown_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    BaheuxNonBreakdown A b x₀ y k ↔
      (∀ j < k,
          inner ℝ (baheuxSeq A b x₀ y j).y (A.toEuclideanLin (baheuxSeq A b x₀ y j).z) ≠ 0) ∧
        (∀ j, j + 1 < k → inner ℝ (baheuxSeq A b x₀ y j).y (baheuxSeq A b x₀ y j).r ≠ 0) := by
  rfl
@[simp, grind =] theorem baheuxNonBreakdown_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    BaheuxNonBreakdown A b x₀ y k ↔
      (∀ j < k,
          inner ℝ (baheuxSeq A b x₀ y j).y (A.toEuclideanLin (baheuxSeq A b x₀ y j).z) ≠ 0) ∧
        (∀ j, j + 1 < k → inner ℝ (baheuxSeq A b x₀ y j).y (baheuxSeq A b x₀ y j).r ≠ 0) := by
  rfl
/-- At iteration index $0$, `BaheuxNonBreakdown` holds vacuously for every system and seed. -/
theorem baheuxNonBreakdown_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) : BaheuxNonBreakdown A b x₀ y 0 :=
  ⟨fun _ hj ↦ absurd hj (by omega), fun _ hj ↦ absurd hj (by omega)⟩

/-- Downward monotonicity of `BaheuxNonBreakdown` in the iteration index. -/
theorem BaheuxNonBreakdown.mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k m : ℕ}
    (hnb : BaheuxNonBreakdown A b x₀ y k) (hmk : m ≤ k) :
    BaheuxNonBreakdown A b x₀ y m :=
  ⟨fun j hj ↦ hnb.1 j (hj.trans_le hmk), fun j hj ↦ hnb.2 j (hj.trans_le hmk)⟩

private lemma baheuxSeq_exists_fop_and_adjacent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (m : ℕ)
    (hAz : ∀ j < m,
      inner ℝ (baheuxSeq A b x₀ y j).y (A.toEuclideanLin (baheuxSeq A b x₀ y j).z) ≠ 0)
    (hyr : ∀ j < m, inner ℝ (baheuxSeq A b x₀ y j).y (baheuxSeq A b x₀ y j).r ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    ∃ P Q : ℝ[X],
      IsFormalOrthogPoly c m P ∧ IsAdjacentMonicFOP c m Q ∧
      (baheuxSeq A b x₀ y m).r = (aeval A.toEuclideanLin P) r₀ ∧
      (baheuxSeq A b x₀ y m).x = lanczosIterateOfPoly A b x₀ P ∧
      (baheuxSeq A b x₀ y m).z = (aeval A.toEuclideanLin Q) r₀ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  induction m with
  | zero =>
    refine ⟨1, 1, isFormalOrthogPoly_zero_iff.mpr rfl, isAdjacentMonicFOP_zero_iff.mpr rfl, ?_,
      ?_, ?_⟩ <;> simp [r₀]
  | succ m ih =>
    rcases ih (fun j hj ↦ hAz j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hyr j (Nat.lt_succ_of_lt hj)) with
      ⟨P_m, Q_m, hP_m, hQ_m, hr_m, hx_m, hz_m⟩
    set s_m := baheuxSeq A b x₀ y m
    have hy_m : s_m.y = (Aᵀ.toEuclideanLin ^ m) y := baheuxSeq_y A b x₀ y m
    have hcQ_ne : c (X ^ (m + 1) * Q_m) ≠ 0 := by
      rw [lanczosFunctional_X_pow_mul, pow_succ', mul_apply_eq_comp,
        inner_transpose_toEuclideanLin, ← hy_m, ← hz_m]
      exact hAz m (Nat.lt_succ_self m)
    have hA_eq : -inner ℝ s_m.y s_m.r / inner ℝ s_m.y (A.toEuclideanLin s_m.z) =
        a8Coeff c (m + 1) Q_m P_m := by
      have h := (a8Coeff_lanczosFunctional A y r₀ (k := m + 1) (Nat.succ_pos m) Q_m P_m).2
      rw [Nat.add_sub_cancel, ← hy_m, ← hr_m, ← hz_m] at h
      exact h.symm
    set A_next := a8Coeff c (m + 1) Q_m P_m
    set P_next := a8Poly A_next Q_m P_m
    have hP_next : IsFormalOrthogPoly c (m + 1) P_next :=
      isFormalOrthogPoly_a8Poly (Nat.succ_pos m) hP_m hQ_m hcQ_ne
    have hr_next : (baheuxSeq A b x₀ y (m + 1)).r = (aeval A.toEuclideanLin P_next) r₀ := by
      rw [baheuxSeq_succ, baheuxStep_r, show baheuxSeq A b x₀ y m = s_m from rfl, hA_eq,
        aeval_a8Poly_apply, ← hr_m, ← hz_m]
    have hx_next : (baheuxSeq A b x₀ y (m + 1)).x = lanczosIterateOfPoly A b x₀ P_next := by
      rw [baheuxSeq_succ, baheuxStep_x, show baheuxSeq A b x₀ y m = s_m from rfl, hA_eq,
        lanczosIterateOfPoly_a8Poly A b x₀ A_next Q_m hP_m.eval_zero, ← hx_m, ← hz_m]
    have hcoeff_next : P_next.coeff (m + 1) = A_next :=
      coeff_a8Poly_self (Nat.succ_pos m) A_next hP_m.mem_residualPolySet hQ_m
    have hA_ne : A_next ≠ 0 := hA_eq ▸ div_ne_zero
      (neg_ne_zero.mpr (hyr m (Nat.lt_succ_self m))) (hAz m (Nat.lt_succ_self m))
    have hB1_eq :
        -A_next⁻¹ * inner ℝ (Aᵀ.toEuclideanLin s_m.y) (baheuxSeq A b x₀ y (m + 1)).r /
            inner ℝ s_m.y (A.toEuclideanLin s_m.z) =
          b10CoeffB c (m + 1) A_next⁻¹ Q_m P_next := by
      have h :=
        (b10CoeffB_lanczosFunctional A y r₀ (k := m + 1) (Nat.succ_pos m) A_next⁻¹ Q_m P_next).2
      rw [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp, ← hy_m, ← hr_next, ← hz_m] at h
      exact h.symm
    set B1_next := b10CoeffB c (m + 1) A_next⁻¹ Q_m P_next
    set Q_next := b10Poly B1_next A_next⁻¹ Q_m P_next
    refine ⟨P_next, Q_next, hP_next,
      isAdjacentMonicFOP_b10Poly (Nat.succ_pos m) hQ_m hP_next hcoeff_next hA_ne hcQ_ne,
      hr_next, hx_next, ?_⟩
    rw [baheuxSeq_succ, baheuxStep_z, show baheuxSeq A b x₀ y m = s_m from rfl]
    dsimp only
    rw [hA_eq, show s_m.r + A_next • A.toEuclideanLin s_m.z =
      (baheuxSeq A b x₀ y (m + 1)).r by rw [baheuxSeq_succ, baheuxStep_r, hA_eq],
      hB1_eq, aeval_b10Poly_apply, ← hz_m, ← hr_next]

/-- Polynomial realization of Baheux's algorithm: under `BaheuxNonBreakdown A b x₀ y k`, there
exists an order-$k$ unit-normalized formal orthogonal polynomial $P_k$ for
`lanczosFunctional A y (b - A x₀)` realizing both $r_k = P_k(A) r_0$ and
$x_k = \mathrm{lanczosIterateOfPoly}\, A\, b\, x_0\, P_k$. -/
theorem baheuxSeq_exists_fop {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hnb : BaheuxNonBreakdown A b x₀ y k) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    ∃ Pₖ : ℝ[X],
      IsFormalOrthogPoly c k Pₖ ∧
      (baheuxSeq A b x₀ y k).r = (aeval A.toEuclideanLin Pₖ) r₀ ∧
      (baheuxSeq A b x₀ y k).x = lanczosIterateOfPoly A b x₀ Pₖ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  rcases k with _ | m
  · refine ⟨1, isFormalOrthogPoly_zero_iff.mpr rfl, ?_, ?_⟩ <;> simp [r₀]
  · rcases baheuxSeq_exists_fop_and_adjacent (A := A) (b := b) (x₀ := x₀) (y := y) m
        (fun j hj ↦ hnb.1 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hnb.2 j (Nat.succ_lt_succ hj)) with
      ⟨P_m, Q_m, hP_m, hQ_m, hr_m, hx_m, hz_m⟩
    set s_m := baheuxSeq A b x₀ y m
    have hy_m : s_m.y = (Aᵀ.toEuclideanLin ^ m) y := baheuxSeq_y A b x₀ y m
    have hcQ_ne : c (X ^ (m + 1) * Q_m) ≠ 0 := by
      rw [lanczosFunctional_X_pow_mul, pow_succ', mul_apply_eq_comp,
        inner_transpose_toEuclideanLin, ← hy_m, ← hz_m]
      exact hnb.1 m (Nat.lt_succ_self m)
    have hA_eq : -inner ℝ s_m.y s_m.r / inner ℝ s_m.y (A.toEuclideanLin s_m.z) =
        a8Coeff c (m + 1) Q_m P_m := by
      have h := (a8Coeff_lanczosFunctional A y r₀ (k := m + 1) (Nat.succ_pos m) Q_m P_m).2
      rw [Nat.add_sub_cancel, ← hy_m, ← hr_m, ← hz_m] at h
      exact h.symm
    set A_next := a8Coeff c (m + 1) Q_m P_m
    refine ⟨a8Poly A_next Q_m P_m,
      isFormalOrthogPoly_a8Poly (Nat.succ_pos m) hP_m hQ_m hcQ_ne, ?_, ?_⟩
    · rw [baheuxSeq_succ, baheuxStep_r, show baheuxSeq A b x₀ y m = s_m from rfl, hA_eq,
        aeval_a8Poly_apply, ← hr_m, ← hz_m]
    · rw [baheuxSeq_succ, baheuxStep_x, show baheuxSeq A b x₀ y m = s_m from rfl, hA_eq,
        lanczosIterateOfPoly_a8Poly A b x₀ A_next Q_m hP_m.eval_zero, ← hx_m, ← hz_m]

/-- Under `BaheuxNonBreakdown A b x₀ y k`, `(baheuxSeq A b x₀ y k).x` is a $k$-th Petrov–Galerkin
Lanczos iterate for $(A, b, x_0, y)$. -/
theorem baheuxSeq_isLanczosIterate {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hnb : BaheuxNonBreakdown A b x₀ y k) :
    IsLanczosIterate A b x₀ y k (baheuxSeq A b x₀ y k).x := by
  rcases baheuxSeq_exists_fop hnb with ⟨Pₖ, hPₖ, -, hx⟩
  rw [hx]; exact isLanczosIterate_lanczosIterateOfPoly A b x₀ y hPₖ

/-- Product formula for the shifted Hankel determinant along a breakdown-free Baheux trajectory:
$H_k^{(1)} = \prod_{j=0}^{k-1} \langle y_j, A z_j \rangle$. -/
theorem BaheuxNonBreakdown.hankelDet1_eq_prod {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hnb : BaheuxNonBreakdown A b x₀ y k) :
    hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k =
      ∏ j : Fin k,
        inner ℝ (baheuxSeq A b x₀ y j).y (A.toEuclideanLin (baheuxSeq A b x₀ y j).z) := by
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  induction k with
  | zero => simp
  | succ m ih =>
    have hnb_m : BaheuxNonBreakdown A b x₀ y m := hnb.mono (Nat.le_succ m)
    have hprod_m := ih hnb_m
    have hHm_ne : hankelDet1 c m ≠ 0 :=
      hprod_m ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hnb_m.1 j j.isLt
    rcases baheuxSeq_exists_fop_and_adjacent (A := A) (b := b) (x₀ := x₀) (y := y) m
        (fun j hj ↦ hnb.1 j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hnb.2 j (Nat.succ_lt_succ hj)) with
      ⟨_, Q_m, -, hQ_m, -, -, hz_m⟩
    have hQ_eq : Q_m = adjacentMonicFOP c m := eq_adjacentMonicFOP_of_isAdjacentMonicFOP hHm_ne hQ_m
    have hdiv := apply_X_pow_succ_mul_adjacentMonicFOP (c := c) (k := m) hHm_ne
    rw [← hQ_eq, lanczosFunctional_X_pow_mul, pow_succ', mul_apply_eq_comp,
      inner_transpose_toEuclideanLin, ← baheuxSeq_y A b x₀ y m, ← hz_m] at hdiv
    have hstep : hankelDet1 c (m + 1) =
        hankelDet1 c m *
          inner ℝ (baheuxSeq A b x₀ y m).y (A.toEuclideanLin (baheuxSeq A b x₀ y m).z) := by
      rw [← (eq_div_iff hHm_ne).mp hdiv, mul_comm]
    rw [hstep, hprod_m, Fin.prod_univ_castSucc]; rfl

/-- Every breakdown-free Baheux run through step $k$ automatically has $H_k^{(1)} \ne 0$. -/
theorem BaheuxNonBreakdown.hankelDet1_ne_zero {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hnb : BaheuxNonBreakdown A b x₀ y k) :
    hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k ≠ 0 := by
  rw [hnb.hankelDet1_eq_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hnb.1 j j.isLt

/-- Determinantal identification of Baheux's $k$-th iterate under `BaheuxNonBreakdown`. -/
theorem baheuxSeq_eq_lanczosIterateOfPoly_formalOrthogPoly {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x₀ y : EuclideanSpace ℝ (Fin n)}
    (hnb : BaheuxNonBreakdown A b x₀ y k) :
    (baheuxSeq A b x₀ y k).x = lanczosIterateOfPoly A b x₀
      (formalOrthogPoly (lanczosFunctional A y (A.linearResidual b x₀)) k) :=
  eq_lanczosIterateOfPoly_of_isLanczosIterate hnb.hankelDet1_ne_zero
    (baheuxSeq_isLanczosIterate hnb)

/-- Exact full-dimension termination of Baheux's $A_8 / B_{10}$ algorithm on $\mathbb{R}^n$: if
`BaheuxNonBreakdown A b x₀ y n`, then $A$ is nonsingular, at step $n$ the residual vanishes
(`r_n = 0`), and `A x_n = b`. -/
theorem baheuxSeq_exact_at_dim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hnb : BaheuxNonBreakdown A b x₀ y n) :
    IsUnit A ∧ (baheuxSeq A b x₀ y n).r = 0 ∧ A.toEuclideanLin (baheuxSeq A b x₀ y n).x = b := by
  rcases lanczosIterate_exact_at_dim hnb.hankelDet1_ne_zero (baheuxSeq_isLanczosIterate hnb) with
    ⟨hA, hr0, hAx⟩
  rw [baheuxSeq_linearResidual]; exact ⟨hA, hr0, hAx⟩

/-- Early exact termination of Baheux's $A_8 / B_{10}$ algorithm at the Krylov grade
$d = \dim_{\mathbb{R}} K_A(b - A x_0)$ when `IsUnit A` and `BaheuxNonBreakdown A b x₀ y d`. -/
theorem baheuxSeq_exact_at_krylov_finrank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} (hA : IsUnit A)
    (hnb : BaheuxNonBreakdown A b x₀ y
      (Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀)))) :
    let d :=
      Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀))
    d ≤ n ∧ (baheuxSeq A b x₀ y d).r = 0 ∧ A.toEuclideanLin (baheuxSeq A b x₀ y d).x = b := by
  dsimp only
  rcases lanczosIterate_exact_at_krylov_finrank hA hnb.hankelDet1_ne_zero
      (baheuxSeq_isLanczosIterate hnb) with
    ⟨hd, hr0, hAx⟩
  rw [baheuxSeq_linearResidual]; exact ⟨hd, hr0, hAx⟩

/-! ### 6. Concrete Non-Vacuity Benchmarks on Convection-Diffusion and Hilbert Systems -/

section Benchmarks

private lemma inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
  rw [inner_euclidean_eq_sum]; rfl

private lemma baheuxStep_toLp_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (xv rv zv yv Azv xv' rv' zv' yv' : Fin n → ℝ) (yr yAz A_next B1_next : ℝ)
    (hAz : A *ᵥ zv = Azv) (hyr : dotProduct yv rv = yr) (hyAz : dotProduct yv Azv = yAz)
    (hA : -yr / yAz = A_next) (hr' : rv + A_next • Azv = rv') (hx' : xv - A_next • zv = xv')
    (hy' : Aᵀ *ᵥ yv = yv') (hB1 : -A_next⁻¹ * dotProduct yv' rv' / yAz = B1_next)
    (hz' : B1_next • zv + A_next⁻¹ • rv' = zv') :
    let s : BaheuxState n :=
      ⟨WithLp.toLp 2 xv, WithLp.toLp 2 rv, WithLp.toLp 2 zv, WithLp.toLp 2 yv⟩
    baheuxStep A s =
      ⟨WithLp.toLp 2 xv', WithLp.toLp 2 rv', WithLp.toLp 2 zv', WithLp.toLp 2 yv'⟩ ∧
      inner ℝ s.y s.r = yr ∧ inner ℝ s.y (A.toEuclideanLin s.z) = yAz := by
  dsimp only
  have hAz_lp : A.toEuclideanLin (WithLp.toLp 2 zv) = WithLp.toLp 2 Azv :=
    WithLp.ofLp_injective 2 hAz
  have hy_lp : Aᵀ.toEuclideanLin (WithLp.toLp 2 yv) = WithLp.toLp 2 yv' :=
    WithLp.ofLp_injective 2 hy'
  have hin_yr : inner ℝ (WithLp.toLp 2 yv) (WithLp.toLp 2 rv) = yr :=
    (inner_toLp_eq_dotProduct yv rv).trans hyr
  have hin_yAz : inner ℝ (WithLp.toLp 2 yv) (A.toEuclideanLin (WithLp.toLp 2 zv)) = yAz := by
    rw [hAz_lp]; exact (inner_toLp_eq_dotProduct yv Azv).trans hyAz
  refine ⟨?_, hin_yr, hin_yAz⟩
  rw [baheuxStep_def]; dsimp only; rw [hin_yr, hin_yAz, hA, hAz_lp, hy_lp]
  have hr_lp : WithLp.toLp 2 rv + A_next • WithLp.toLp 2 Azv = WithLp.toLp 2 rv' :=
    WithLp.ofLp_injective 2 hr'
  have hx_lp : WithLp.toLp 2 xv - A_next • WithLp.toLp 2 zv = WithLp.toLp 2 xv' :=
    WithLp.ofLp_injective 2 hx'
  have hz_lp : B1_next • WithLp.toLp 2 zv + A_next⁻¹ • WithLp.toLp 2 rv' = WithLp.toLp 2 zv' :=
    WithLp.ofLp_injective 2 hz'
  rw [hr_lp, hx_lp, inner_toLp_eq_dotProduct yv' rv', hB1, hz_lp]

/-- Concrete exact-arithmetic benchmark on the non-symmetric $4 \times 4$ 5-point
convection-diffusion block $A = B_4(1 / 5)$ with $b = A (1, 1, 1, 1)^T$, $x_0 = 0$, and
$y = e_0$: $A$ is non-symmetric, `BaheuxNonBreakdown A b x₀ y 4` and $H_4^{(1)} \ne 0$ hold,
$r_3 \ne 0$ (no early termination before step $4$), and step $4$ achieves $r_4 = 0$ and
$x_4 = (1, 1, 1, 1)^T$. -/
theorem baheuxSeq_convDiffBlock_four_exact :
    let A : Matrix (Fin 4) (Fin 4) ℝ := convDiffBlock 4 (1 / 5)
    let b : EuclideanSpace ℝ (Fin 4) := testProblemRhs A
    let x₀ : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    ¬ A.IsSymm ∧ y ≠ 0 ∧ BaheuxNonBreakdown A b x₀ y 4 ∧
      hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) 4 ≠ 0 ∧
      (baheuxSeq A b x₀ y 3).r ≠ 0 ∧
      (baheuxSeq A b x₀ y 4).r = 0 ∧
      (baheuxSeq A b x₀ y 4).x = onesVec 4 := by
  dsimp only
  set A : Matrix (Fin 4) (Fin 4) ℝ := convDiffBlock 4 (1 / 5)
  have hA : A = convDiffBlock 4 (1 / 5) := rfl
  set b : EuclideanSpace ℝ (Fin 4) := testProblemRhs A
  have hb : b = testProblemRhs A := rfl
  set x₀ : EuclideanSpace ℝ (Fin 4) := 0
  set y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hnsymm : ¬ A.IsSymm := by rw [hA, isSymm_convDiffBlock_iff (by decide : 2 ≤ 4)]; norm_num
  have hy_lp : y = WithLp.toLp 2 ![1, 0, 0, 0] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [y]
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg (WithLp.ofLp (p := 2)) (hy_lp.symm.trans h0)) 0; norm_num at hc
  have hr0_lp : A.linearResidual b x₀ = WithLp.toLp 2 ![16 / 5, 2, 2, 14 / 5] := by
    rw [A.linearResidual_zero_right]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [hb, hA, ofLp_testProblemRhs_apply, convDiffBlock_apply,
      Fin.sum_univ_four]
  have hs0 : baheuxSeq A b x₀ y 0 =
      ⟨WithLp.toLp 2 ![0, 0, 0, 0], WithLp.toLp 2 ![16 / 5, 2, 2, 14 / 5],
        WithLp.toLp 2 ![16 / 5, 2, 2, 14 / 5], WithLp.toLp 2 ![1, 0, 0, 0]⟩ := by
    rw [baheuxSeq_zero, baheuxInit_def, hr0_lp, hy_lp]; congr 1
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  obtain ⟨hs1_step, hyr0, hyAz0⟩ := baheuxStep_toLp_spec A
    ![0, 0, 0, 0] ![16 / 5, 2, 2, 14 / 5] ![16 / 5, 2, 2, 14 / 5] ![1, 0, 0, 0]
    ![56 / 5, 64 / 25, 84 / 25, 44 / 5]
    ![32 / 35, 4 / 7, 4 / 7, 4 / 5] ![0, 222 / 175, 26 / 25, 2 / 7]
    ![-888 / 875, -888 / 175, -748 / 175, -236 / 125] ![4, -4 / 5, 0, 0]
    (16 / 5) (56 / 5) (-2 / 7) (-111 / 350)
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hs1 : baheuxSeq A b x₀ y 1 =
      ⟨WithLp.toLp 2 ![32 / 35, 4 / 7, 4 / 7, 4 / 5],
        WithLp.toLp 2 ![0, 222 / 175, 26 / 25, 2 / 7],
        WithLp.toLp 2 ![-888 / 875, -888 / 175, -748 / 175, -236 / 125],
        WithLp.toLp 2 ![4, -4 / 5, 0, 0]⟩ := by rw [baheuxSeq_succ, hs0]; exact hs1_step
  obtain ⟨hs2_step, hyr1, hyAz1⟩ := baheuxStep_toLp_spec A
    ![32 / 35, 4 / 7, 4 / 7, 4 / 5] ![0, 222 / 175, 26 / 25, 2 / 7]
    ![-888 / 875, -888 / 175, -748 / 175, -236 / 125] ![4, -4 / 5, 0, 0]
    ![0, -68512 / 4375, -5936 / 625, -424 / 175]
    ![4267 / 4282, 4207 / 4282, 7859 / 8564, 8161 / 8564]
    ![0, 0, 2897 / 10705, 383 / 4282]
    ![46352 / 267625, 46352 / 53525, 1089272 / 267625, 381728 / 267625]
    ![424 / 25, -32 / 5, 16 / 25, 0]
    (-888 / 875) (274048 / 21875) (2775 / 34256) (-40558 / 237651)
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hs2 : baheuxSeq A b x₀ y 2 =
      ⟨WithLp.toLp 2 ![4267 / 4282, 4207 / 4282, 7859 / 8564, 8161 / 8564],
        WithLp.toLp 2 ![0, 0, 2897 / 10705, 383 / 4282],
        WithLp.toLp 2 ![46352 / 267625, 46352 / 53525, 1089272 / 267625, 381728 / 267625],
        WithLp.toLp 2 ![424 / 25, -32 / 5, 16 / 25, 0]⟩ := by
    rw [baheuxSeq_succ, hs1]; exact hs2_step
  obtain ⟨hs3_step, hyr2, hyAz2⟩ := baheuxStep_toLp_spec A
    ![4267 / 4282, 4207 / 4282, 7859 / 8564, 8161 / 8564] ![0, 0, 2897 / 10705, 383 / 4282]
    ![46352 / 267625, 46352 / 53525, 1089272 / 267625, 381728 / 267625]
    ![424 / 25, -32 / 5, 16 / 25, 0]
    ![0, 0, 18867968 / 1338125, 1098928 / 1338125]
    ![1179037 / 1179248, 1178193 / 1179248, 2348579 / 2358496, 578019 / 589624]
    ![0, 0, 0, 434449 / 5896240]
    ![-1737796 / 46064375, -1737796 / 9212875, -40838206 / 46064375, -38231512 / 9212875]
    ![1888 / 25, -4992 / 125, 192 / 25, -64 / 125]
    (46352 / 267625) (301887488 / 33453125) (-362125 / 18867968) (-930155309 / 4270351820)
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;>
      norm_num [hA, convDiffBlock_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_four])
    (by norm_num [dotProduct, Fin.sum_univ_four])
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hs3 : baheuxSeq A b x₀ y 3 =
      ⟨WithLp.toLp 2 ![1179037 / 1179248, 1178193 / 1179248, 2348579 / 2358496, 578019 / 589624],
        WithLp.toLp 2 ![0, 0, 0, 434449 / 5896240],
        WithLp.toLp 2 ![-1737796 / 46064375, -1737796 / 9212875, -40838206 / 46064375,
          -38231512 / 9212875],
        WithLp.toLp 2 ![1888 / 25, -4992 / 125, 192 / 25, -64 / 125]⟩ := by
    rw [baheuxSeq_succ, hs2]; exact hs3_step
  have hyAz3 : inner ℝ (baheuxSeq A b x₀ y 3).y
      (A.toEuclideanLin (baheuxSeq A b x₀ y 3).z) ≠ 0 := by
    rw [hs3]
    have hAz3 : A.toEuclideanLin
        (WithLp.toLp 2 ![-1737796 / 46064375, -1737796 / 9212875, -40838206 / 46064375,
          -38231512 / 9212875]) =
        WithLp.toLp 2 ![0, 0, 0, -3578121964 / 230321875] := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> norm_num [hA, convDiffBlock_apply, mulVec, dotProduct, Fin.sum_univ_four]
    rw [hAz3, inner_toLp_eq_dotProduct]; norm_num [dotProduct, Fin.sum_univ_four]
  have hnb : BaheuxNonBreakdown A b x₀ y 4 := by
    rw [baheuxNonBreakdown_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · interval_cases j
      · rw [hs0, hyAz0]; norm_num
      · rw [hs1, hyAz1]; norm_num
      · rw [hs2, hyAz2]; norm_num
      · exact hyAz3
    · have hj3 : j < 3 := by omega
      interval_cases j
      · rw [hs0, hyr0]; norm_num
      · rw [hs1, hyr1]; norm_num
      · rw [hs2, hyr2]; norm_num
  have hH4 : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) 4 ≠ 0 :=
    hnb.hankelDet1_ne_zero
  have hr3_ne : (baheuxSeq A b x₀ y 3).r ≠ 0 := by
    rw [hs3]; intro h0
    have hc := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) 3; norm_num at hc
  obtain ⟨_, hr4_zero, _⟩ := baheuxSeq_exact_at_dim hnb
  have hx4_eq : (baheuxSeq A b x₀ y 4).x = onesVec 4 := by
    refine eq_onesVec_of_linearResidual_testProblemRhs_eq_zero (isUnit_convDiffBlock 4 (1 / 5)) ?_
    rwa [← hb, ← baheuxSeq_linearResidual A b x₀ y 4]
  exact ⟨hnsymm, hy_ne, hnb, hH4, hr3_ne, hr4_zero, hx4_eq⟩

/-- Concrete exact-arithmetic benchmark on the $3 \times 3$ Hilbert matrix
$A = \mathrm{hilbertMatrix}\, \mathbb{R}\, 3$ with $b = A (1, 1, 1)^T$, $x_0 = 0$, and
$y = (1, 1, 1)^T$: $y \ne 0$, `BaheuxNonBreakdown A b x₀ y 3` and $H_3^{(1)} \ne 0$ hold, and step
$3$ achieves $r_3 = 0$ and $x_3 = (1, 1, 1)^T$. -/
theorem baheuxSeq_hilbertMatrix_three_exact :
    let A : Matrix (Fin 3) (Fin 3) ℝ := hilbertMatrix ℝ 3
    let b : EuclideanSpace ℝ (Fin 3) := testProblemRhs A
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let y : EuclideanSpace ℝ (Fin 3) := onesVec 3
    y ≠ 0 ∧ BaheuxNonBreakdown A b x₀ y 3 ∧
      hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) 3 ≠ 0 ∧
      (baheuxSeq A b x₀ y 3).r = 0 ∧
      (baheuxSeq A b x₀ y 3).x = onesVec 3 := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := hilbertMatrix ℝ 3
  have hA : A = hilbertMatrix ℝ 3 := rfl
  set b : EuclideanSpace ℝ (Fin 3) := testProblemRhs A
  have hb : b = testProblemRhs A := rfl
  set x₀ : EuclideanSpace ℝ (Fin 3) := 0
  set y : EuclideanSpace ℝ (Fin 3) := onesVec 3
  have hy_ne : y ≠ 0 := onesVec_ne_zero 3
  have hy_lp : y = WithLp.toLp 2 ![1, 1, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [y]
  have hr0_lp : A.linearResidual b x₀ = WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60] := by
    rw [A.linearResidual_zero_right]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [hb, hA, ofLp_testProblemRhs_apply, hilbertMatrix_apply,
      Fin.sum_univ_three]
  have hs0 : baheuxSeq A b x₀ y 0 =
      ⟨WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60],
        WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60], WithLp.toLp 2 ![1, 1, 1]⟩ := by
    rw [baheuxSeq_zero, baheuxInit_def, hr0_lp, hy_lp]; congr 1
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  obtain ⟨hs1_step, hyr0, hyAz0⟩ := baheuxStep_toLp_spec A
    ![0, 0, 0] ![11 / 6, 13 / 12, 47 / 60] ![11 / 6, 13 / 12, 47 / 60] ![1, 1, 1]
    ![949 / 360, 1061 / 720, 3739 / 3600]
    ![4070 / 3089, 2405 / 3089, 1739 / 3089] ![-189 / 3089, 75 / 3089, 114 / 3089]
    ![879 / 15445, -1247 / 24712, -1567 / 24712] ![11 / 6, 13 / 12, 47 / 60]
    (37 / 10) (3089 / 600) (-2220 / 3089) (-3519 / 228586)
    (by ext i; fin_cases i <;>
      norm_num [hA, hilbertMatrix_apply, mulVec, dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;>
      norm_num [hA, hilbertMatrix_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hs1 : baheuxSeq A b x₀ y 1 =
      ⟨WithLp.toLp 2 ![4070 / 3089, 2405 / 3089, 1739 / 3089],
        WithLp.toLp 2 ![-189 / 3089, 75 / 3089, 114 / 3089],
        WithLp.toLp 2 ![879 / 15445, -1247 / 24712, -1567 / 24712],
        WithLp.toLp 2 ![11 / 6, 13 / 12, 47 / 60]⟩ := by rw [baheuxSeq_succ, hs0]; exact hs1_step
  obtain ⟨hs2_step, hyr1, hyAz1⟩ := baheuxStep_toLp_spec A
    ![4070 / 3089, 2405 / 3089, 1739 / 3089] ![-189 / 3089, 75 / 3089, 114 / 3089]
    ![879 / 15445, -1247 / 24712, -1567 / 24712] ![11 / 6, 13 / 12, 47 / 60]
    ![7817 / 741360, -6253 / 1482720, -3127 / 494240]
    ![23918 / 24233, 25970 / 24233, 22568 / 24233] ![3 / 48466, -21 / 96932, 15 / 96932]
    ![7 / 1163184, -193 / 5815920, 37 / 1163184] ![949 / 360, 1061 / 720, 3739 / 3600]
    (-3519 / 61780) (24233 / 2471200) (140760 / 24233) (-3089 / 37900412)
    (by ext i; fin_cases i <;>
      norm_num [hA, hilbertMatrix_apply, mulVec, dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, smul_eq_mul])
    (by ext i; fin_cases i <;>
      norm_num [hA, hilbertMatrix_apply, transpose_apply, mulVec, dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hs2 : baheuxSeq A b x₀ y 2 =
      ⟨WithLp.toLp 2 ![23918 / 24233, 25970 / 24233, 22568 / 24233],
        WithLp.toLp 2 ![3 / 48466, -21 / 96932, 15 / 96932],
        WithLp.toLp 2 ![7 / 1163184, -193 / 5815920, 37 / 1163184],
        WithLp.toLp 2 ![949 / 360, 1061 / 720, 3739 / 3600]⟩ := by
    rw [baheuxSeq_succ, hs1]; exact hs2_step
  have hyAz2 : inner ℝ (baheuxSeq A b x₀ y 2).y
      (A.toEuclideanLin (baheuxSeq A b x₀ y 2).z) ≠ 0 := by
    rw [hs2]
    have hAz2 : A.toEuclideanLin
        (WithLp.toLp 2 ![7 / 1163184, -193 / 5815920, 37 / 1163184]) =
        WithLp.toLp 2 ![1 / 34895520, -7 / 69791040, 1 / 13958208] := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> norm_num [hA, hilbertMatrix_apply, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hAz2, inner_toLp_eq_dotProduct]; norm_num [dotProduct, Fin.sum_univ_three]
  have hnb : BaheuxNonBreakdown A b x₀ y 3 := by
    rw [baheuxNonBreakdown_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · interval_cases j
      · rw [hs0, hyAz0]; norm_num
      · rw [hs1, hyAz1]; norm_num
      · exact hyAz2
    · have hj2 : j < 2 := by omega
      interval_cases j
      · rw [hs0, hyr0]; norm_num
      · rw [hs1, hyr1]; norm_num
  have hH3 : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) 3 ≠ 0 :=
    hnb.hankelDet1_ne_zero
  obtain ⟨_, hr3_zero, _⟩ := baheuxSeq_exact_at_dim hnb
  have hx3_eq : (baheuxSeq A b x₀ y 3).x = onesVec 3 := by
    refine eq_onesVec_of_linearResidual_testProblemRhs_eq_zero (isUnit_hilbertMatrix 3) ?_
    rwa [← hb, ← baheuxSeq_linearResidual A b x₀ y 3]
  exact ⟨hy_ne, hnb, hH3, hr3_zero, hx3_eq⟩

end Benchmarks

end Papers.arxiv_1505_07102

end
