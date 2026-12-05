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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Formal Orthogonal Polynomials and the Petrov–Galerkin Lanczos Process

This module formalizes Sections 1.1–1.2 and the low-degree determinantal formulas of Section 3.1 of
Farooq and Salhi, *"A New Lanczos-type Algorithm for Systems of Linear Equations"*
(`arXiv:1505.07102v1`): unit-normalized formal orthogonal polynomials $P_k(x)$, monic adjacent
formal orthogonal polynomials $P_k^{(1)}(x)$ for $c^{(1)}(p) = c(x p)$, Hankel determinants
$H_k^{(1)}$, determinantal representations, breakdown criteria, Petrov–Galerkin Lanczos iterates on
$\mathbb{R}^n$, and exact-arithmetic termination at dimension $n$ and at the Krylov grade.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1505_07102`:

* `shiftedFunctional`, `hankelDet1`, `IsFormalOrthogPoly`, `IsAdjacentMonicFOP`,
  `lanczosCandidatePoly`, `isFormalOrthogPoly_lanczosCandidatePoly_iff`,
  `exists_isFormalOrthogPoly_iff_mem_range`.
* `formalOrthogDetMatrix`, `formalOrthogPoly`, `isFormalOrthogPoly_formalOrthogPoly`,
  `eq_formalOrthogPoly_of_isFormalOrthogPoly`, `existsUnique_isFormalOrthogPoly`,
  `exists_hankelDet1_eq_zero_and_not_exists_isFormalOrthogPoly`, `coeff_formalOrthogPoly_self`,
  `natDegree_formalOrthogPoly_eq_iff`, `apply_X_pow_mul_formalOrthogPoly_self`,
  `formalOrthogPoly_one`, `formalOrthogPoly_two`.
* `adjacentMonicDetMatrix`, `adjacentMonicFOP`, `isAdjacentMonicFOP_adjacentMonicFOP`,
  `eq_adjacentMonicFOP_of_isAdjacentMonicFOP`, `existsUnique_isAdjacentMonicFOP`,
  `apply_X_pow_succ_mul_adjacentMonicFOP`.
* `lanczosMoment`, `lanczosFunctional`, `lanczosFunctional_X_pow_mul`, `IsLanczosIterate`,
  `lanczosIterateOfPoly`, `linearResidual_lanczosIterateOfPoly`, `linearResidual_sub_krylov_sum`,
  `isLanczosIterate_lanczosIterateOfPoly`, `eq_lanczosIterateOfPoly_of_isLanczosIterate`,
  `existsUnique_isLanczosIterate`.
* `lanczosShadowMatrix`, `lanczosKrylovMatrix`,
  `hankelMatrix_shiftedFunctional_lanczosFunctional_eq`,
  `hankelDet1_lanczosFunctional_eq_det_mul`, `lanczosIterate_exact_at_dim`,
  `hankelDet1_lanczosFunctional_eq_zero_of_gt`, `lanczosIterate_exact_at_krylov_finrank`.
* `erratum_eq5_residual_counterexample`, `erratum_moment_rk_counterexample`.

## Source correspondence

* `08-Farooq.tex` (`arXiv:1505.07102v1`):
  * Section 1.1 (lines 114–151, Eqs. (1)–(7)): `IsLanczosIterate`,
    `isLanczosIterate_iff_forall_lt`, `lanczosIterateOfPoly`,
    `lanczosIterateOfPoly_lanczosCandidatePoly`, `linearResidual_sub_krylov_sum`,
    `linearResidual_lanczosIterateOfPoly`, `lanczosFunctional_X_pow_mul`,
    `isFormalOrthogPoly_lanczosCandidatePoly_iff`, `existsUnique_isLanczosIterate`.
  * Section 1.2 (lines 152–190, Eqs. (8)–(9)): `lanczosMoment`, `lanczosFunctional`,
    `shiftedFunctional`, `hankelDet1`, `IsFormalOrthogPoly`, `formalOrthogDetMatrix`,
    `formalOrthogPoly`, `existsUnique_isFormalOrthogPoly`,
    `exists_isFormalOrthogPoly_iff_mem_range`,
    `exists_hankelDet1_eq_zero_and_not_exists_isFormalOrthogPoly`,
    `hankelDet1_lanczosFunctional_eq_det_mul`, `lanczosIterate_exact_at_dim`,
    `hankelDet1_lanczosFunctional_eq_zero_of_gt`, `lanczosIterate_exact_at_krylov_finrank`.
  * Sections 1.3 & 2.1–2.2 adjacent monic FOPs (lines 194, 243): `IsAdjacentMonicFOP`,
    `adjacentMonicFOP`, `existsUnique_isAdjacentMonicFOP`,
    `apply_X_pow_succ_mul_adjacentMonicFOP`.
  * Section 3.1 low-degree formulas $P_1, P_2$ (lines 434–453): `formalOrthogPoly_one`,
    `formalOrthogPoly_two`, `lanczosIterateOfPoly_formalOrthogPoly_one`,
    `linearResidual_formalOrthogPoly_one`, `lanczosIterateOfPoly_formalOrthogPoly_two`,
    `linearResidual_formalOrthogPoly_two`.

## Formalization notes

Two typographical display discrepancies in Section 1 of `arXiv:1505.07102v1` are documented in
`README.md` (`## Formalization Notes`) with $2 \times 2$ counterexamples (`IsUnit A`, $y \ne 0$,
$H_1^{(1)}, H_2^{(1)} \ne 0$): Eq. (5) (line 133) omits one factor of $A$ on each $\alpha_j$ term
(repaired in `linearResidual_sub_krylov_sum`; witnessed in `erratum_eq5_residual_counterexample`),
and the moment display on line 158 writes $r_k$ for $r_0$ (formalized with $r_0$ in
`lanczosMoment`; witnessed in `erratum_moment_rk_counterexample`).
-/

public section

noncomputable section

open Polynomial PaperLib.Polynomial Matrix
open scoped Matrix

namespace Papers.arxiv_1505_07102

/-! ### 1. Shifted Moment Functionals, Hankel Determinants $H_k^{(1)}$, and FOP Predicates -/

section CommRing
variable {R : Type*} [CommRing R]

/-- The shifted linear functional $c^{(1)}(p) = c(X p)$ associated with $c : R[X] \to_R R$. -/
def shiftedFunctional (c : R[X] →ₗ[R] R) : R[X] →ₗ[R] R := c.comp (LinearMap.mulLeft R X)

theorem shiftedFunctional_def (c : R[X] →ₗ[R] R) :
    shiftedFunctional c = c.comp (LinearMap.mulLeft R X) := by rfl
@[grind =] theorem shiftedFunctional_apply (c : R[X] →ₗ[R] R) (p : R[X]) :
    shiftedFunctional c p = c (X * p) := by rfl
@[simp, grind =] theorem shiftedFunctional_X_pow (c : R[X] →ₗ[R] R) (i : ℕ) :
    shiftedFunctional c (X ^ i) = c (X ^ (i + 1)) := by rw [shiftedFunctional_apply, ← pow_succ']
@[simp, grind =] theorem shiftedFunctional_one (c : R[X] →ₗ[R] R) :
    shiftedFunctional c 1 = c X := by rw [shiftedFunctional_apply, mul_one]
@[simp, grind =] theorem shiftedFunctional_X (c : R[X] →ₗ[R] R) :
    shiftedFunctional c X = c (X ^ 2) := by rw [shiftedFunctional_apply, ← sq]
@[simp, grind =] theorem shiftedFunctional_C (c : R[X] →ₗ[R] R) (r : R) :
    shiftedFunctional c (C r) = r * c X := by
  rw [shiftedFunctional_apply, mul_comm X (C r), ← smul_eq_C_mul, map_smul, smul_eq_mul]
@[simp, grind =] theorem shiftedFunctional_X_pow_mul (c : R[X] →ₗ[R] R) (i : ℕ) (p : R[X]) :
    shiftedFunctional c (X ^ i * p) = c (X ^ (i + 1) * p) := by
  rw [shiftedFunctional_apply, ← mul_assoc, ← pow_succ']
@[simp, grind =] theorem shiftedFunctional_X_mul (c : R[X] →ₗ[R] R) (p : R[X]) :
    shiftedFunctional c (X * p) = c (X ^ 2 * p) := by
  rw [shiftedFunctional_apply, ← mul_assoc, ← sq]
@[grind =] theorem hankelMatrix_shiftedFunctional_apply (c : R[X] →ₗ[R] R) (k : ℕ) (i j : Fin k) :
    hankelMatrix (shiftedFunctional c) k i j = c (X ^ ((i : ℕ) + (j : ℕ) + 1)) := by
  rw [hankelMatrix_apply, shiftedFunctional_X_pow]

/-- The shifted Hankel determinant $H_k^{(1)} = \det (c(X^{i+j+1}))_{0 \le i, j < k}$. -/
def hankelDet1 (c : R[X] →ₗ[R] R) (k : ℕ) : R := (hankelMatrix (shiftedFunctional c) k).det

theorem hankelDet1_def (c : R[X] →ₗ[R] R) (k : ℕ) :
    hankelDet1 c k = (hankelMatrix (shiftedFunctional c) k).det := by rfl
@[simp, grind =] theorem hankelDet1_zero (c : R[X] →ₗ[R] R) : hankelDet1 c 0 = 1 := by
  rw [hankelDet1_def, Matrix.det_fin_zero]

/-- The order-`1` shifted Hankel determinant $H_1^{(1)}$ equals $c(X)$. -/
theorem hankelDet1_one (c : R[X] →ₗ[R] R) : hankelDet1 c 1 = c X := by
  rw [hankelDet1_def, Matrix.det_fin_one, hankelMatrix_shiftedFunctional_apply]; simp

/-- The order-`2` shifted Hankel determinant $H_2^{(1)}$ equals $c(X) c(X^3) - c(X^2)^2$. -/
theorem hankelDet1_two (c : R[X] →ₗ[R] R) :
    hankelDet1 c 2 = c X * c (X ^ 3) - c (X ^ 2) ^ 2 := by
  rw [hankelDet1_def, Matrix.det_fin_two]
  simp only [hankelMatrix_shiftedFunctional_apply, Fin.val_zero, Fin.val_one, zero_add]; ring_nf

/-- A polynomial $P \in R[X]$ is a unit-normalized formal orthogonal polynomial of order $k$ with
respect to $c$ if $\deg(P) \le k$, $P(0) = 1$, and $c(X^i P) = 0$ for all $0 \le i < k$. -/
def IsFormalOrthogPoly (c : R[X] →ₗ[R] R) (k : ℕ) (P : R[X]) : Prop :=
  P ∈ residualPolySet R k ∧ ∀ i < k, c (X ^ i * P) = 0

theorem isFormalOrthogPoly_def (c : R[X] →ₗ[R] R) (k : ℕ) (P : R[X]) :
    IsFormalOrthogPoly c k P ↔ P ∈ residualPolySet R k ∧ ∀ i < k, c (X ^ i * P) = 0 := by rfl
@[simp, grind =] theorem isFormalOrthogPoly_iff {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]} :
    IsFormalOrthogPoly c k P ↔ P ∈ residualPolySet R k ∧ ∀ i < k, c (X ^ i * P) = 0 := by rfl

/-- Membership in `residualPolySet R k` for a unit-normalized formal orthogonal polynomial. -/
theorem IsFormalOrthogPoly.mem_residualPolySet {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) : P ∈ residualPolySet R k := hP.1

/-- Unit constant-term normalization $P(0) = 1$. -/
theorem IsFormalOrthogPoly.eval_zero {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) : P.eval 0 = 1 := (Polynomial.mem_residualPolySet_iff.mp hP.1).2

/-- Degree bound $\mathrm{natDegree}(P) \le k$. -/
theorem IsFormalOrthogPoly.natDegree_le {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) : P.natDegree ≤ k :=
  natDegree_le_of_degree_le (mem_degreeLE.mp (Polynomial.mem_residualPolySet_iff.mp hP.1).1)

/-- Monomial orthogonality $c(X^i P) = 0$ for $i < k$. -/
theorem IsFormalOrthogPoly.orthog {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) {i : ℕ} (hi : i < k) : c (X ^ i * P) = 0 := hP.2 i hi

/-- Orthogonality $c(q P) = 0$ against any polynomial $q$ with $\deg(q) < k$. -/
theorem IsFormalOrthogPoly.orthog_of_degree_lt {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) {q : R[X]} (hq : q.degree < k) : c (q * P) = 0 := by
  rw [mul_comm]; exact apply_mul_eq_zero_of_forall_lt_X_pow hP.2 hq

/-- Orthogonality $c(q P) = 0$ against any $q \in \mathrm{degreeLT}\, R\, k$. -/
theorem IsFormalOrthogPoly.orthog_of_mem_degreeLT {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) {q : R[X]} (hq : q ∈ degreeLT R k) : c (q * P) = 0 :=
  hP.orthog_of_degree_lt (mem_degreeLT.mp hq)

/-- Orthogonality $c(q P) = 0$ against any $q$ with $\mathrm{natDegree}(q) < k$. -/
theorem IsFormalOrthogPoly.orthog_of_natDegree_lt {c : R[X] →ₗ[R] R} {k : ℕ} {P : R[X]}
    (hP : IsFormalOrthogPoly c k P) {q : R[X]} (hq : q.natDegree < k) : c (q * P) = 0 := by
  refine hP.orthog_of_degree_lt ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · exact WithBot.bot_lt_coe k
  · exact (degree_eq_natDegree hq0).trans_lt (Nat.cast_lt.mpr hq)

/-- At order $0$, `IsFormalOrthogPoly c 0 P` holds if and only if $P = 1$. -/
@[grind =] theorem isFormalOrthogPoly_zero_iff {c : R[X] →ₗ[R] R} {P : R[X]} :
    IsFormalOrthogPoly c 0 P ↔ P = 1 := by
  refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ ⟨one_mem_residualPolySet 0, fun _ hi ↦ absurd hi (by omega)⟩⟩
  rcases mem_residualPolySet_iff_exists_degreeLT.mp hP.1 with ⟨q, hq, rfl⟩
  have hq0 : q = 0 := by
    by_contra hne; exact not_lt_of_ge (zero_le_degree_iff.mpr hne) (mem_degreeLT.mp hq)
  simp [hq0]

/-- A polynomial $Q \in R[X]$ is a monic adjacent formal orthogonal polynomial $P_k^{(1)}$ of
degree $k$ with respect to $c$ if $Q$ is monic, $\mathrm{natDegree}(Q) = k$, and
$c(X^{i+1} Q) = 0$ for all $0 \le i < k$. -/
def IsAdjacentMonicFOP (c : R[X] →ₗ[R] R) (k : ℕ) (Q : R[X]) : Prop :=
  Q.Monic ∧ Q.natDegree = k ∧ ∀ i < k, c (X ^ (i + 1) * Q) = 0

theorem isAdjacentMonicFOP_def (c : R[X] →ₗ[R] R) (k : ℕ) (Q : R[X]) :
    IsAdjacentMonicFOP c k Q ↔ Q.Monic ∧ Q.natDegree = k ∧ ∀ i < k, c (X ^ (i + 1) * Q) = 0 := by
  rfl
@[simp, grind =] theorem isAdjacentMonicFOP_iff {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]} :
    IsAdjacentMonicFOP c k Q ↔ Q.Monic ∧ Q.natDegree = k ∧ ∀ i < k, c (X ^ (i + 1) * Q) = 0 := by
  rfl

/-- Monicity projection from `IsAdjacentMonicFOP`. -/
theorem IsAdjacentMonicFOP.monic {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]}
    (hQ : IsAdjacentMonicFOP c k Q) : Q.Monic := hQ.1

/-- Degree projection from `IsAdjacentMonicFOP`. -/
theorem IsAdjacentMonicFOP.natDegree_eq {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]}
    (hQ : IsAdjacentMonicFOP c k Q) : Q.natDegree = k := hQ.2.1

/-- Shifted monomial orthogonality $c(X^{i+1} Q) = 0$ for $i < k$. -/
theorem IsAdjacentMonicFOP.orthog {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]}
    (hQ : IsAdjacentMonicFOP c k Q) {i : ℕ} (hi : i < k) : c (X ^ (i + 1) * Q) = 0 := hQ.2.2 i hi

/-- Lower-degree orthogonality $c(X q Q) = 0$ whenever $\deg(q) < k$. -/
theorem IsAdjacentMonicFOP.orthog_of_degree_lt {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]}
    (hQ : IsAdjacentMonicFOP c k Q) {q : R[X]} (hq : q.degree < k) : c (X * q * Q) = 0 := by
  have horth : ∀ j < k, shiftedFunctional c (X ^ j * Q) = 0 := fun j hj ↦ by
    rw [shiftedFunctional_X_pow_mul]; exact hQ.orthog hj
  have h0 := apply_mul_eq_zero_of_forall_lt_X_pow horth hq
  rwa [shiftedFunctional_apply, show X * (Q * q) = X * q * Q by ring] at h0

/-- `natDegree` form of lower-degree orthogonality for `IsAdjacentMonicFOP`. -/
theorem IsAdjacentMonicFOP.orthog_of_natDegree_lt {c : R[X] →ₗ[R] R} {k : ℕ} {Q : R[X]}
    (hQ : IsAdjacentMonicFOP c k Q) {q : R[X]} (hq : q.natDegree < k) : c (X * q * Q) = 0 := by
  refine hQ.orthog_of_degree_lt ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · exact WithBot.bot_lt_coe k
  · exact (degree_eq_natDegree hq0).trans_lt (Nat.cast_lt.mpr hq)

/-- At degree $0$, `IsAdjacentMonicFOP c 0 Q` holds if and only if $Q = 1$. -/
@[grind =] theorem isAdjacentMonicFOP_zero_iff {c : R[X] →ₗ[R] R} {Q : R[X]} :
    IsAdjacentMonicFOP c 0 Q ↔ Q = 1 := by
  refine ⟨fun hQ ↦ ?_, fun h ↦ h ▸ ⟨monic_one, natDegree_one, fun _ hi ↦ absurd hi (by omega)⟩⟩
  rw [eq_C_of_natDegree_eq_zero hQ.2.1, ← hQ.2.1, coeff_natDegree, hQ.1.leadingCoeff, C_1]

/-! ### 2. Candidate Residual Polynomials and the Moment Linear System -/

/-- The candidate residual polynomial $P(x) = 1 + \sum_{j=0}^{k-1} \alpha_j x^{j+1}$ parameterized
by $\alpha : \mathrm{Fin}\, k \to R$. -/
def lanczosCandidatePoly {k : ℕ} (α : Fin k → R) : R[X] :=
  1 + ∑ j : Fin k, C (α j) * X ^ ((j : ℕ) + 1)

theorem lanczosCandidatePoly_def {k : ℕ} (α : Fin k → R) :
    lanczosCandidatePoly α = 1 + ∑ j : Fin k, C (α j) * X ^ ((j : ℕ) + 1) := by rfl
@[simp, grind =] theorem lanczosCandidatePoly_zero (α : Fin 0 → R) :
    lanczosCandidatePoly α = 1 := by simp [lanczosCandidatePoly_def]
@[simp, grind =] theorem eval_zero_lanczosCandidatePoly {k : ℕ} (α : Fin k → R) :
    (lanczosCandidatePoly α).eval 0 = 1 := by
  rw [lanczosCandidatePoly_def, eval_add, eval_one, ← coe_evalRingHom, map_sum]; simp
@[simp, grind =] theorem coeff_lanczosCandidatePoly_zero {k : ℕ} (α : Fin k → R) :
    (lanczosCandidatePoly α).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_lanczosCandidatePoly]
@[simp, grind =] theorem coeff_lanczosCandidatePoly_succ {k : ℕ} (α : Fin k → R) (j : Fin k) :
    (lanczosCandidatePoly α).coeff ((j : ℕ) + 1) = α j := by
  rw [lanczosCandidatePoly_def, coeff_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _),
    zero_add, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro _ _ hbj; exact ite_eq_right (by omega)
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Coefficient formula for `lanczosCandidatePoly α` at arbitrary degree $m \in \mathbb{N}$. -/
theorem coeff_lanczosCandidatePoly {k : ℕ} (α : Fin k → R) (m : ℕ) :
    (lanczosCandidatePoly α).coeff m =
      if m = 0 then 1 else if hm : m - 1 < k then α ⟨m - 1, hm⟩ else 0 := by
  rcases m with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m < k
    · rw [dite_eq_left hm]; exact coeff_lanczosCandidatePoly_succ α ⟨m, hm⟩
    · rw [dite_eq_right hm, lanczosCandidatePoly_def, coeff_add, coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), zero_add, ← lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Injectivity of `lanczosCandidatePoly` in $\alpha : \mathrm{Fin}\, k \to R$. -/
theorem lanczosCandidatePoly_injective {k : ℕ} :
    Function.Injective (lanczosCandidatePoly (R := R) (k := k)) := fun _ _ h ↦ by
  ext j; simpa using congrArg (fun p : R[X] ↦ p.coeff ((j : ℕ) + 1)) h

/-- Every `lanczosCandidatePoly α` belongs to `residualPolySet R k`. -/
theorem lanczosCandidatePoly_mem_residualPolySet {k : ℕ} (α : Fin k → R) :
    lanczosCandidatePoly α ∈ residualPolySet R k := by
  rw [mem_residualPolySet_iff]
  refine ⟨mem_degreeLE.mpr ?_, eval_zero_lanczosCandidatePoly α⟩
  rw [lanczosCandidatePoly_def]
  refine (degree_add_le _ _).trans (max_le (degree_one_le.trans (by simp)) ?_)
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (degree_C_mul_X_pow_le ((j : ℕ) + 1) (α j)).trans (Nat.cast_le.mpr (by omega))

/-- Reconstruction of any $P \in \mathcal{P}_k^{(1)}(R)$ from its positive-degree coefficients. -/
theorem lanczosCandidatePoly_coeff {k : ℕ} {P : R[X]} (hP : P ∈ residualPolySet R k) :
    lanczosCandidatePoly (fun j : Fin k ↦ P.coeff ((j : ℕ) + 1)) = P := by
  ext m; rw [coeff_lanczosCandidatePoly]
  rcases m with _ | m
  · simp [coeff_zero_eq_eval_zero, (mem_residualPolySet_iff.mp hP).2]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m < k
    · rw [dite_eq_left hm]
    · rw [dite_eq_right hm]
      have hdeg : P.natDegree ≤ k :=
        natDegree_le_of_degree_le (mem_degreeLE.mp (mem_residualPolySet_iff.mp hP).1)
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Surjective parameterization of `residualPolySet R k` by `lanczosCandidatePoly`. -/
theorem mem_residualPolySet_iff_exists_lanczosCandidatePoly {k : ℕ} {P : R[X]} :
    P ∈ residualPolySet R k ↔ ∃ α : Fin k → R, lanczosCandidatePoly α = P :=
  ⟨fun hP ↦ ⟨fun j ↦ P.coeff ((j : ℕ) + 1), lanczosCandidatePoly_coeff hP⟩,
    fun ⟨α, hα⟩ ↦ hα ▸ lanczosCandidatePoly_mem_residualPolySet α⟩

/-- Equivalence between $c(X^i P_k) = 0$ ($0 \le i < k$) for $P_k = 1 + \sum_{j=0}^{k-1} \alpha_j
X^{j+1}$ and the shifted Hankel linear system $H_k^{(1)} \alpha = -(c(X^i))_{0 \le i < k}$. -/
theorem isFormalOrthogPoly_lanczosCandidatePoly_iff {c : R[X] →ₗ[R] R} {k : ℕ} {α : Fin k → R} :
    IsFormalOrthogPoly c k (lanczosCandidatePoly α) ↔
      hankelMatrix (shiftedFunctional c) k *ᵥ α = -fun i : Fin k ↦ c (X ^ (i : ℕ)) := by
  rw [isFormalOrthogPoly_iff, and_iff_right (lanczosCandidatePoly_mem_residualPolySet α)]
  have hrow (i : Fin k) : c (X ^ (i : ℕ) * lanczosCandidatePoly α) =
      c (X ^ (i : ℕ)) + (hankelMatrix (shiftedFunctional c) k *ᵥ α) i := by
    rw [lanczosCandidatePoly_def, mul_add, mul_one, Finset.mul_sum, map_add, map_sum,
      Matrix.mulVec, dotProduct]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hankelMatrix_shiftedFunctional_apply,
      show X ^ (i : ℕ) * (C (α j) * X ^ ((j : ℕ) + 1)) =
        α j • X ^ ((i : ℕ) + (j : ℕ) + 1) by
        rw [smul_eq_C_mul, ← mul_assoc, mul_comm (X ^ (i : ℕ)) (C (α j)), mul_assoc, ← pow_add,
          add_assoc], map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun horth ↦ _root_.funext fun i ↦ eq_neg_of_add_eq_zero_right ((hrow i).symm.trans
    (horth i i.isLt)), fun hsys i hi ↦ ?_⟩
  let idx : Fin k := ⟨i, hi⟩
  change c (X ^ (idx : ℕ) * lanczosCandidatePoly α) = 0
  rw [hrow idx, congrFun hsys idx, Pi.neg_apply, add_neg_cancel]

/-- Breakdown characterization: an order-$k$ unit-normalized formal orthogonal polynomial exists
if and only if $-(c(X^i))_{0 \le i < k}$ lies in the column space of $H_k^{(1)}$. -/
theorem exists_isFormalOrthogPoly_iff_mem_range (c : R[X] →ₗ[R] R) (k : ℕ) :
    (∃ P : R[X], IsFormalOrthogPoly c k P) ↔
      -(fun i : Fin k ↦ c (X ^ (i : ℕ))) ∈
        LinearMap.range (hankelMatrix (shiftedFunctional c) k).mulVecLin := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨α, hα⟩ ↦
    ⟨lanczosCandidatePoly α, isFormalOrthogPoly_lanczosCandidatePoly_iff.mpr hα⟩⟩
  rcases mem_residualPolySet_iff_exists_lanczosCandidatePoly.mp hP.1 with ⟨α, rfl⟩
  exact ⟨α, isFormalOrthogPoly_lanczosCandidatePoly_iff.mp hP⟩

end CommRing

/-! ### 3. Determinantal Formula, Existence, Uniqueness, and Breakdown Witness over Fields -/

section Field
variable {K : Type*} [Field K]

/-- The $(k + 1) \times (k + 1)$ polynomial matrix whose row $0$ is $(1, X, \dots, X^k)$ and whose
row $i + 1$ ($0 \le i < k$) is $(c(X^i), c(X^{i+1}), \dots, c(X^{i+k}))$. -/
def formalOrthogDetMatrix (c : K[X] →ₗ[K] K) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] :=
  Matrix.of fun i j ↦
    Fin.cases (X ^ (j : ℕ)) (fun i₀ : Fin k ↦ C (c (X ^ ((i₀ : ℕ) + (j : ℕ))))) i

theorem formalOrthogDetMatrix_def (c : K[X] →ₗ[K] K) (k : ℕ) :
    formalOrthogDetMatrix c k = Matrix.of fun i j ↦
      Fin.cases (X ^ (j : ℕ)) (fun i₀ : Fin k ↦ C (c (X ^ ((i₀ : ℕ) + (j : ℕ))))) i := by rfl
@[simp, grind =] theorem formalOrthogDetMatrix_zero_row (c : K[X] →ₗ[K] K) (k : ℕ)
    (j : Fin (k + 1)) : formalOrthogDetMatrix c k 0 j = X ^ (j : ℕ) := by
  simp [formalOrthogDetMatrix_def]
@[simp, grind =] theorem formalOrthogDetMatrix_succ_row (c : K[X] →ₗ[K] K) (k : ℕ)
    (i : Fin k) (j : Fin (k + 1)) :
    formalOrthogDetMatrix c k i.succ j = C (c (X ^ ((i : ℕ) + (j : ℕ)))) := by
  simp [formalOrthogDetMatrix_def]

/-- Determinantal formal orthogonal polynomial
$P_k(X) = (H_k^{(1)})^{-1} \det(\mathrm{formalOrthogDetMatrix}\, c\, k)$. -/
def formalOrthogPoly (c : K[X] →ₗ[K] K) (k : ℕ) : K[X] :=
  C (hankelDet1 c k)⁻¹ * (formalOrthogDetMatrix c k).det

theorem formalOrthogPoly_def (c : K[X] →ₗ[K] K) (k : ℕ) :
    formalOrthogPoly c k = C (hankelDet1 c k)⁻¹ * (formalOrthogDetMatrix c k).det := by rfl
@[simp, grind =] theorem formalOrthogPoly_zero (c : K[X] →ₗ[K] K) :
    formalOrthogPoly c 0 = 1 := by
  rw [formalOrthogPoly_def, hankelDet1_zero, inv_one, C_1, one_mul, Matrix.det_fin_one,
    formalOrthogDetMatrix_zero_row, Fin.val_zero, pow_zero]

private def formalOrthogCofactorMatrix (c : K[X] →ₗ[K] K) {k : ℕ} (j : Fin (k + 1)) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i m ↦ c (X ^ ((i : ℕ) + (j.succAbove m : ℕ)))

private lemma det_formalOrthogDetMatrix_eq_sum (c : K[X] →ₗ[K] K) (k : ℕ) :
    (formalOrthogDetMatrix c k).det = ∑ j : Fin (k + 1),
      C ((-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det) * X ^ (j : ℕ) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (formalOrthogDetMatrix c k).submatrix Fin.succ j.succAbove =
      C.mapMatrix (formalOrthogCofactorMatrix c j) := by ext i m; simp [formalOrthogCofactorMatrix]
  rw [formalOrthogDetMatrix_zero_row, hsub, ← RingHom.map_det, map_mul, map_pow, map_neg, map_one]
  ring

private lemma det_formalOrthogDetMatrix_mem_degreeLE (c : K[X] →ₗ[K] K) (k : ℕ) :
    (formalOrthogDetMatrix c k).det ∈ degreeLE K k := by
  rw [mem_degreeLE, det_formalOrthogDetMatrix_eq_sum]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (degree_C_mul_X_pow_le (j : ℕ) _).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))

private lemma coeff_det_formalOrthogDetMatrix (c : K[X] →ₗ[K] K) {k : ℕ} (j : Fin (k + 1)) :
    (formalOrthogDetMatrix c k).det.coeff (j : ℕ) =
      (-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det := by
  rw [det_formalOrthogDetMatrix_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro _ _ hbj; exact ite_eq_right (Fin.val_ne_of_ne hbj.symm)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eval_zero_det_formalOrthogDetMatrix (c : K[X] →ₗ[K] K) (k : ℕ) :
    (formalOrthogDetMatrix c k).det.eval 0 = hankelDet1 c k := by
  rw [← coeff_zero_eq_eval_zero]
  have h0 := coeff_det_formalOrthogDetMatrix c (0 : Fin (k + 1))
  rw [Fin.val_zero, pow_zero, one_mul] at h0
  have hmat : formalOrthogCofactorMatrix c (0 : Fin (k + 1)) =
      hankelMatrix (shiftedFunctional c) k := by
    ext i m; simp [formalOrthogCofactorMatrix, add_assoc]
  rw [h0, hmat, hankelDet1_def]

private lemma coeff_det_formalOrthogDetMatrix_self (c : K[X] →ₗ[K] K) (k : ℕ) :
    (formalOrthogDetMatrix c k).det.coeff k = (-1 : K) ^ k * (hankelMatrix c k).det := by
  have hk := coeff_det_formalOrthogDetMatrix c (Fin.last k)
  rw [Fin.val_last] at hk
  have hmat : formalOrthogCofactorMatrix c (Fin.last k) = hankelMatrix c k := by
    ext i m; simp [formalOrthogCofactorMatrix, Fin.succAbove_last]
  rw [hk, hmat]

private lemma apply_X_pow_mul_det_formalOrthogDetMatrix_of_lt (c : K[X] →ₗ[K] K) {k i : ℕ}
    (hi : i < k) : c (X ^ i * (formalOrthogDetMatrix c k).det) = 0 := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r j ↦
    Fin.cases (c (X ^ (i + (j : ℕ)))) (fun i₀ : Fin k ↦ c (X ^ ((i₀ : ℕ) + (j : ℕ)))) r
  have hexp : c (X ^ i * (formalOrthogDetMatrix c k).det) = B.det := by
    rw [det_formalOrthogDetMatrix_eq_sum, Finset.mul_sum, map_sum, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : B.submatrix Fin.succ j.succAbove = formalOrthogCofactorMatrix c j := by
      ext r m; simp [B, formalOrthogCofactorMatrix]
    rw [show X ^ i * (C ((-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det) * X ^ (j : ℕ)) =
        ((-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det) • X ^ (i + (j : ℕ)) by
        rw [smul_eq_C_mul, pow_add]; ring, map_smul, smul_eq_mul, hsub]
    simp only [B, Matrix.of_apply, Fin.cases_zero]; ring
  rw [hexp]
  let idx : Fin k := ⟨i, hi⟩
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero idx).symm ?_
  ext j; simp [B, idx]

private lemma apply_X_pow_mul_det_formalOrthogDetMatrix_self (c : K[X] →ₗ[K] K) (k : ℕ) :
    c (X ^ k * (formalOrthogDetMatrix c k).det) =
      (-1 : K) ^ k * (hankelMatrix c (k + 1)).det := by
  rw [Matrix.det_succ_row (hankelMatrix c (k + 1)) (Fin.last k),
    det_formalOrthogDetMatrix_eq_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (hankelMatrix c (k + 1)).submatrix (Fin.last k).succAbove j.succAbove =
      formalOrthogCofactorMatrix c j := by
    ext i m; simp [formalOrthogCofactorMatrix, Fin.succAbove_last]
  have hpow : (-1 : K) ^ k * (-1 : K) ^ (k + (j : ℕ)) = (-1 : K) ^ (j : ℕ) := by
    rw [pow_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hsub, Fin.val_last, hankelMatrix_apply, Fin.val_last,
    show X ^ k * (C ((-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det) * X ^ (j : ℕ)) =
      ((-1 : K) ^ (j : ℕ) * (formalOrthogCofactorMatrix c j).det) • X ^ (k + (j : ℕ)) by
      rw [smul_eq_C_mul, pow_add]; ring, map_smul, smul_eq_mul]
  linear_combination -c (X ^ (k + (j : ℕ))) * (formalOrthogCofactorMatrix c j).det * hpow

/-- Helper solving $M v = 0 \implies v = 0$ from `IsUnit M.det`. -/
private lemma eq_zero_of_isUnit_det_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) K}
    (hM : IsUnit M.det) {v : Fin m → K} (hv : M *ᵥ v = 0) : v = 0 := by
  calc
    v = (1 : Matrix (Fin m) (Fin m) K) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hM]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- When $H_k^{(1)} \ne 0$, `formalOrthogPoly c k` is a unit-normalized formal orthogonal
polynomial of order $k$ for $c$. -/
theorem isFormalOrthogPoly_formalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) : IsFormalOrthogPoly c k (formalOrthogPoly c k) := by
  rw [isFormalOrthogPoly_iff, mem_residualPolySet_iff]
  refine ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [formalOrthogPoly_def, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (det_formalOrthogDetMatrix_mem_degreeLE c k)
  · rw [formalOrthogPoly_def, eval_mul, eval_C, eval_zero_det_formalOrthogDetMatrix,
      inv_mul_cancel₀ hH]
  · rw [formalOrthogPoly_def,
      show X ^ i * (C (hankelDet1 c k)⁻¹ * (formalOrthogDetMatrix c k).det) =
        (hankelDet1 c k)⁻¹ • (X ^ i * (formalOrthogDetMatrix c k).det) by
        rw [smul_eq_C_mul]; ring,
      map_smul, apply_X_pow_mul_det_formalOrthogDetMatrix_of_lt c hi, smul_zero]

/-- Uniqueness of the unit-normalized formal orthogonal polynomial when $H_k^{(1)} \ne 0$. -/
theorem eq_formalOrthogPoly_of_isFormalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) {P : K[X]} (hP : IsFormalOrthogPoly c k P) :
    P = formalOrthogPoly c k := by
  have hQ := isFormalOrthogPoly_formalOrthogPoly hH
  rcases mem_residualPolySet_iff_exists_lanczosCandidatePoly.mp hP.1 with ⟨α, rfl⟩
  rcases mem_residualPolySet_iff_exists_lanczosCandidatePoly.mp hQ.1 with ⟨β, hβ⟩
  rw [← hβ]; congr 1
  have hsub : hankelMatrix (shiftedFunctional c) k *ᵥ (α - β) = 0 := by
    rw [Matrix.mulVec_sub, isFormalOrthogPoly_lanczosCandidatePoly_iff.mp hP,
      isFormalOrthogPoly_lanczosCandidatePoly_iff.mp (hβ ▸ hQ), sub_self]
  exact sub_eq_zero.mp (eq_zero_of_isUnit_det_mulVec (hankelDet1_def c k ▸ hH).isUnit hsub)

/-- Existence and uniqueness of the order-$k$ unit-normalized FOP when $H_k^{(1)} \ne 0$. -/
theorem existsUnique_isFormalOrthogPoly {c : K[X] →ₗ[K] K} {k : ℕ} (hH : hankelDet1 c k ≠ 0) :
    ∃! P : K[X], IsFormalOrthogPoly c k P :=
  ⟨formalOrthogPoly c k, isFormalOrthogPoly_formalOrthogPoly hH,
    fun _ hP ↦ eq_formalOrthogPoly_of_isFormalOrthogPoly hH hP⟩

/-- Breakdown witness: for $c(1) = 1$ and $c(X^n) = 0$ ($n \ge 1$), $H_1^{(1)} = 0$ and no
unit-normalized formal orthogonal polynomial of order $1$ exists. -/
theorem exists_hankelDet1_eq_zero_and_not_exists_isFormalOrthogPoly :
    ∃ c : K[X] →ₗ[K] K,
      c 1 = 1 ∧ hankelDet1 c 1 = 0 ∧ ¬ ∃ P : K[X], IsFormalOrthogPoly c 1 P := by
  let c : K[X] →ₗ[K] K := momentFunctional fun n ↦ if n = 0 then 1 else 0
  refine ⟨c, by simp [c], by simp [c, hankelDet1_one], fun ⟨P, hP⟩ ↦ ?_⟩
  rcases mem_residualPolySet_iff_exists_lanczosCandidatePoly.mp hP.1 with ⟨α, rfl⟩
  have hsys := congrFun (isFormalOrthogPoly_lanczosCandidatePoly_iff.mp hP) 0
  simp [c, Matrix.mulVec, dotProduct] at hsys

/-- Degree-$k$ coefficient of `formalOrthogPoly c k` when $H_k^{(1)} \ne 0$. -/
theorem coeff_formalOrthogPoly_self {c : K[X] →ₗ[K] K} {k : ℕ} (hH : hankelDet1 c k ≠ 0) :
    (formalOrthogPoly c k).coeff k =
      (-1 : K) ^ k * (hankelMatrix c k).det / hankelDet1 c k := by
  rw [eq_div_iff hH, formalOrthogPoly_def, coeff_C_mul, coeff_det_formalOrthogDetMatrix_self,
    mul_comm _ (hankelDet1 c k), ← mul_assoc, mul_inv_cancel₀ hH, one_mul]

/-- Exact degree characterization: when $H_k^{(1)} \ne 0$, `formalOrthogPoly c k` has exact degree
$k$ if and only if $\det(H_k) \ne 0$. -/
theorem natDegree_formalOrthogPoly_eq_iff {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) :
    (formalOrthogPoly c k).natDegree = k ↔ (hankelMatrix c k).det ≠ 0 := by
  rcases k with _ | k
  · simp [Matrix.det_fin_zero]
  · have hle := (isFormalOrthogPoly_formalOrthogPoly hH).natDegree_le
    have hcoeff := coeff_formalOrthogPoly_self hH
    have hsign : (-1 : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    refine ⟨fun hdeg hdet0 ↦ ?_, fun hdet ↦ le_antisymm hle (le_natDegree_of_ne_zero ?_)⟩
    · have hne : formalOrthogPoly c (k + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, natDegree_zero] at hdeg; omega
      have hlead : (formalOrthogPoly c (k + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
      rw [leadingCoeff, hdeg, hcoeff, hdet0, mul_zero, zero_div] at hlead; exact hlead rfl
    · rw [hcoeff]; exact div_ne_zero (mul_ne_zero hsign hdet) hH

/-- Exact degree of `formalOrthogPoly c k` when both $H_k^{(1)} \ne 0$ and $\det(H_k) \ne 0$. -/
theorem natDegree_formalOrthogPoly_eq {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) (hdet : (hankelMatrix c k).det ≠ 0) :
    (formalOrthogPoly c k).natDegree = k :=
  (natDegree_formalOrthogPoly_eq_iff hH).mpr hdet

/-- Leading moment $c(X^k P_k) = (-1)^k \det(H_{k+1}) / H_k^{(1)}$ when $H_k^{(1)} \ne 0$. -/
theorem apply_X_pow_mul_formalOrthogPoly_self {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) :
    c (X ^ k * formalOrthogPoly c k) =
      (-1 : K) ^ k * (hankelMatrix c (k + 1)).det / hankelDet1 c k := by
  rw [eq_div_iff hH, formalOrthogPoly_def,
    show X ^ k * (C (hankelDet1 c k)⁻¹ * (formalOrthogDetMatrix c k).det) =
      (hankelDet1 c k)⁻¹ • (X ^ k * (formalOrthogDetMatrix c k).det) by
      rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, apply_X_pow_mul_det_formalOrthogDetMatrix_self,
    mul_comm _ (hankelDet1 c k), ← mul_assoc, mul_inv_cancel₀ hH, one_mul]

/-- Explicit degree-$1$ formal orthogonal polynomial: when $c(X) \ne 0$,
$P_1(X) = 1 - (c(1) / c(X)) X$. -/
theorem formalOrthogPoly_one {c : K[X] →ₗ[K] K} (hc₁ : c X ≠ 0) :
    formalOrthogPoly c 1 = 1 - C (c 1 / c X) * X := by
  have hH : hankelDet1 c 1 ≠ 0 := by rwa [hankelDet1_one]
  symm; refine eq_formalOrthogPoly_of_isFormalOrthogPoly hH ?_
  rw [isFormalOrthogPoly_iff, mem_residualPolySet_iff]
  refine ⟨⟨mem_degreeLE.mpr ?_, by simp⟩, fun i hi ↦ ?_⟩
  · exact (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by simp))
      ((degree_C_mul_X_le _).trans le_rfl))
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, one_mul, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc₁,
      sub_self]

/-- Explicit degree-$2$ formal orthogonal polynomial: when
$\delta = c(X) c(X^3) - c(X^2)^2 \ne 0$,
$P_2(X) = 1 - \frac{c(1) c(X^3) - c(X) c(X^2)}{\delta} X +
  \frac{c(1) c(X^2) - c(X)^2}{\delta} X^2$. -/
theorem formalOrthogPoly_two {c : K[X] →ₗ[K] K}
    (hδ : c X * c (X ^ 3) - c (X ^ 2) ^ 2 ≠ 0) :
    formalOrthogPoly c 2 =
      1 - C ((c 1 * c (X ^ 3) - c X * c (X ^ 2)) / (c X * c (X ^ 3) - c (X ^ 2) ^ 2)) * X +
        C ((c 1 * c (X ^ 2) - c X ^ 2) / (c X * c (X ^ 3) - c (X ^ 2) ^ 2)) * X ^ 2 := by
  set δ : K := c X * c (X ^ 3) - c (X ^ 2) ^ 2
  set α : K := (c 1 * c (X ^ 3) - c X * c (X ^ 2)) / δ
  set β : K := (c 1 * c (X ^ 2) - c X ^ 2) / δ
  have hH : hankelDet1 c 2 ≠ 0 := by rwa [hankelDet1_two]
  symm; refine eq_formalOrthogPoly_of_isFormalOrthogPoly hH ?_
  rw [isFormalOrthogPoly_iff, mem_residualPolySet_iff]
  refine ⟨⟨mem_degreeLE.mpr ?_, by simp⟩, fun i hi ↦ ?_⟩
  · refine (degree_add_le _ _).trans (max_le ((degree_sub_le _ _).trans
      (max_le (degree_one_le.trans (by simp)) ((degree_C_mul_X_le _).trans (by decide))))
        ((degree_C_mul_X_pow_le 2 β).trans le_rfl))
  · interval_cases i
    · rw [pow_zero, one_mul, map_add, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [α, β]; field_simp; dsimp only [δ]; ring
    · rw [pow_one, show X * (1 - C α * X + C β * X ^ 2) =
          X - α • X ^ 2 + β • X ^ 3 by simp only [smul_eq_C_mul]; ring,
        map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [α, β]; field_simp; dsimp only [δ]; ring

/-! ### 4. Determinantal Formula, Existence, and Uniqueness of Monic Adjacent FOPs $P_k^{(1)}$ -/

/-- The $(k + 1) \times (k + 1)$ polynomial matrix whose row `i.castSucc` ($0 \le i < k$) is
$(c(X^{i+1}), \dots, c(X^{i+k+1}))$ and whose last row `Fin.last k` is $(1, X, \dots, X^k)$. -/
def adjacentMonicDetMatrix (c : K[X] →ₗ[K] K) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] :=
  Matrix.of fun i j ↦
    Fin.lastCases (X ^ (j : ℕ)) (fun i₀ : Fin k ↦ C (c (X ^ ((i₀ : ℕ) + (j : ℕ) + 1)))) i

theorem adjacentMonicDetMatrix_def (c : K[X] →ₗ[K] K) (k : ℕ) :
    adjacentMonicDetMatrix c k = Matrix.of fun i j ↦
      Fin.lastCases (X ^ (j : ℕ))
        (fun i₀ : Fin k ↦ C (c (X ^ ((i₀ : ℕ) + (j : ℕ) + 1)))) i := by rfl
@[simp, grind =] theorem adjacentMonicDetMatrix_last_row (c : K[X] →ₗ[K] K) (k : ℕ)
    (j : Fin (k + 1)) : adjacentMonicDetMatrix c k (Fin.last k) j = X ^ (j : ℕ) := by
  simp [adjacentMonicDetMatrix_def]
@[simp, grind =] theorem adjacentMonicDetMatrix_castSucc_row (c : K[X] →ₗ[K] K) (k : ℕ)
    (i : Fin k) (j : Fin (k + 1)) :
    adjacentMonicDetMatrix c k i.castSucc j = C (c (X ^ ((i : ℕ) + (j : ℕ) + 1))) := by
  simp [adjacentMonicDetMatrix_def]

/-- Monic adjacent formal orthogonal polynomial
$P_k^{(1)}(X) = (H_k^{(1)})^{-1} \det(\mathrm{adjacentMonicDetMatrix}\, c\, k)$. -/
def adjacentMonicFOP (c : K[X] →ₗ[K] K) (k : ℕ) : K[X] :=
  C (hankelDet1 c k)⁻¹ * (adjacentMonicDetMatrix c k).det

theorem adjacentMonicFOP_def (c : K[X] →ₗ[K] K) (k : ℕ) :
    adjacentMonicFOP c k = C (hankelDet1 c k)⁻¹ * (adjacentMonicDetMatrix c k).det := by rfl
@[simp, grind =] theorem adjacentMonicFOP_zero (c : K[X] →ₗ[K] K) :
    adjacentMonicFOP c 0 = 1 := by
  rw [adjacentMonicFOP_def, hankelDet1_zero, inv_one, C_1, one_mul, Matrix.det_fin_one]
  simpa using adjacentMonicDetMatrix_last_row c 0 0

private def adjacentCofactorMatrix (c : K[X] →ₗ[K] K) {k : ℕ} (j : Fin (k + 1)) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i m ↦ c (X ^ ((i : ℕ) + (j.succAbove m : ℕ) + 1))

private lemma det_adjacentMonicDetMatrix_eq_sum (c : K[X] →ₗ[K] K) (k : ℕ) :
    (adjacentMonicDetMatrix c k).det = ∑ j : Fin (k + 1),
      C ((-1 : K) ^ (k + (j : ℕ)) * (adjacentCofactorMatrix c j).det) * X ^ (j : ℕ) := by
  rw [Matrix.det_succ_row _ (Fin.last k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (adjacentMonicDetMatrix c k).submatrix (Fin.last k).succAbove j.succAbove =
      C.mapMatrix (adjacentCofactorMatrix c j) := by
    ext i m; simp [adjacentCofactorMatrix, Fin.succAbove_last]
  rw [Fin.val_last, adjacentMonicDetMatrix_last_row, hsub, ← RingHom.map_det, map_mul, map_pow,
    map_neg, map_one]; ring

private lemma det_adjacentMonicDetMatrix_natDegree_le (c : K[X] →ₗ[K] K) (k : ℕ) :
    (adjacentMonicDetMatrix c k).det.natDegree ≤ k := by
  refine natDegree_le_of_degree_le ?_
  rw [det_adjacentMonicDetMatrix_eq_sum]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (degree_C_mul_X_pow_le (j : ℕ) _).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))

private lemma coeff_det_adjacentMonicDetMatrix_self (c : K[X] →ₗ[K] K) (k : ℕ) :
    (adjacentMonicDetMatrix c k).det.coeff k = hankelDet1 c k := by
  rw [det_adjacentMonicDetMatrix_eq_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hmat : adjacentCofactorMatrix c (Fin.last k) = hankelMatrix (shiftedFunctional c) k := by
      ext i m; simp [adjacentCofactorMatrix, Fin.succAbove_last]
    have hsign : (-1 : K) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [Fin.val_last, hsign, hmat, hankelDet1_def]
  · intro b _ hbk
    exact ite_eq_right fun hval ↦ hbk (Fin.ext (hval.symm.trans (Fin.val_last k).symm))
  · intro hk; exact absurd (Finset.mem_univ (Fin.last k)) hk

private lemma apply_X_pow_succ_mul_det_adjacentMonicDetMatrix_of_lt (c : K[X] →ₗ[K] K) {k i : ℕ}
    (hi : i < k) : c (X ^ (i + 1) * (adjacentMonicDetMatrix c k).det) = 0 := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r j ↦
    Fin.lastCases (c (X ^ (i + (j : ℕ) + 1)))
      (fun i₀ : Fin k ↦ c (X ^ ((i₀ : ℕ) + (j : ℕ) + 1))) r
  have hexp : c (X ^ (i + 1) * (adjacentMonicDetMatrix c k).det) = B.det := by
    rw [det_adjacentMonicDetMatrix_eq_sum, Finset.mul_sum, map_sum,
      Matrix.det_succ_row B (Fin.last k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : B.submatrix (Fin.last k).succAbove j.succAbove = adjacentCofactorMatrix c j := by
      ext r m; simp [B, adjacentCofactorMatrix, Fin.succAbove_last]
    rw [Fin.val_last, hsub,
      show X ^ (i + 1) * (C ((-1 : K) ^ (k + (j : ℕ)) * (adjacentCofactorMatrix c j).det) *
          X ^ (j : ℕ)) =
        ((-1 : K) ^ (k + (j : ℕ)) * (adjacentCofactorMatrix c j).det) •
          X ^ (i + (j : ℕ) + 1) by
        rw [smul_eq_C_mul, show i + (j : ℕ) + 1 = (i + 1) + (j : ℕ) by omega, pow_add]; ring,
      map_smul, smul_eq_mul]
    simp only [B, Matrix.of_apply, Fin.lastCases_last]; ring
  rw [hexp]
  let idx : Fin k := ⟨i, hi⟩
  refine Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last idx) ?_
  ext j
  simp only [B, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, idx]

private lemma apply_X_pow_succ_mul_det_adjacentMonicDetMatrix_self (c : K[X] →ₗ[K] K) (k : ℕ) :
    c (X ^ (k + 1) * (adjacentMonicDetMatrix c k).det) = hankelDet1 c (k + 1) := by
  rw [hankelDet1_def,
    Matrix.det_succ_row (hankelMatrix (shiftedFunctional c) (k + 1)) (Fin.last k),
    det_adjacentMonicDetMatrix_eq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub :
      (hankelMatrix (shiftedFunctional c) (k + 1)).submatrix (Fin.last k).succAbove j.succAbove =
        adjacentCofactorMatrix c j := by
    ext i m; simp [adjacentCofactorMatrix, Fin.succAbove_last]
  rw [hsub, Fin.val_last, hankelMatrix_shiftedFunctional_apply, Fin.val_last,
    show X ^ (k + 1) * (C ((-1 : K) ^ (k + (j : ℕ)) * (adjacentCofactorMatrix c j).det) *
        X ^ (j : ℕ)) =
      ((-1 : K) ^ (k + (j : ℕ)) * (adjacentCofactorMatrix c j).det) •
        X ^ (k + (j : ℕ) + 1) by
      rw [smul_eq_C_mul, show k + (j : ℕ) + 1 = (k + 1) + (j : ℕ) by omega, pow_add]; ring,
    map_smul, smul_eq_mul]; ring

/-- When $H_k^{(1)} \ne 0$, `adjacentMonicFOP c k` is a monic adjacent FOP of degree $k$. -/
theorem isAdjacentMonicFOP_adjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) : IsAdjacentMonicFOP c k (adjacentMonicFOP c k) := by
  have hdeg_le : (adjacentMonicFOP c k).natDegree ≤ k := by
    rw [adjacentMonicFOP_def]
    exact (natDegree_C_mul_le _ _).trans (det_adjacentMonicDetMatrix_natDegree_le c k)
  have hcoeff_k : (adjacentMonicFOP c k).coeff k = 1 := by
    rw [adjacentMonicFOP_def, coeff_C_mul, coeff_det_adjacentMonicDetMatrix_self,
      inv_mul_cancel₀ hH]
  have hdeg : (adjacentMonicFOP c k).natDegree = k :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (hcoeff_k.trans_ne one_ne_zero))
  refine ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff_k], hdeg, fun i hi ↦ ?_⟩
  rw [adjacentMonicFOP_def,
    show X ^ (i + 1) * (C (hankelDet1 c k)⁻¹ * (adjacentMonicDetMatrix c k).det) =
      (hankelDet1 c k)⁻¹ • (X ^ (i + 1) * (adjacentMonicDetMatrix c k).det) by
      rw [smul_eq_C_mul]; ring,
    map_smul, apply_X_pow_succ_mul_det_adjacentMonicDetMatrix_of_lt c hi, smul_zero]

/-- Uniqueness of the monic adjacent formal orthogonal polynomial $P_k^{(1)}$ when
$H_k^{(1)} \ne 0$. -/
theorem eq_adjacentMonicFOP_of_isAdjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) {Q : K[X]} (hQ : IsAdjacentMonicFOP c k Q) :
    Q = adjacentMonicFOP c k := by
  have hA := isAdjacentMonicFOP_adjacentMonicFOP hH
  set d : K[X] := Q - adjacentMonicFOP c k
  suffices hd0 : d = 0 by exact sub_eq_zero.mp hd0
  by_contra hd_ne
  have hdeg_lt : d.degree < (k : WithBot ℕ) := by
    have hQd : Q.degree = k := (degree_eq_natDegree hQ.1.ne_zero).trans (congrArg Nat.cast hQ.2.1)
    have hAd : (adjacentMonicFOP c k).degree = k :=
      (degree_eq_natDegree hA.1.ne_zero).trans (congrArg Nat.cast hA.2.1)
    exact (degree_sub_lt_left (hQd.trans hAd.symm) hQ.1.ne_zero
      (hQ.1.leadingCoeff.trans hA.1.leadingCoeff.symm)).trans_eq hQd
  let β : Fin k → K := fun j ↦ d.coeff j
  have hd_sum : d = ∑ j : Fin k, C (β j) * X ^ (j : ℕ) := by
    simpa [← Fin.sum_univ_eq_sum_range, β] using
      as_sum_range_C_mul_X_pow' d ((natDegree_lt_iff_degree_lt hd_ne).mpr hdeg_lt)
  have hmul0 : hankelMatrix (shiftedFunctional c) k *ᵥ β = 0 := by
    ext i
    have horth : c (X ^ ((i : ℕ) + 1) * d) = 0 := by
      rw [mul_sub, map_sub, hQ.orthog i.isLt, hA.orthog i.isLt, sub_self]
    rw [hd_sum, Finset.mul_sum, map_sum] at horth
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← horth]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hankelMatrix_shiftedFunctional_apply,
      show X ^ ((i : ℕ) + 1) * (C (β j) * X ^ (j : ℕ)) =
        β j • X ^ ((i : ℕ) + (j : ℕ) + 1) by
        rw [smul_eq_C_mul, show (i : ℕ) + (j : ℕ) + 1 = ((i : ℕ) + 1) + (j : ℕ) by omega,
          pow_add]; ring, map_smul, smul_eq_mul, mul_comm]
  have hβ0 := eq_zero_of_isUnit_det_mulVec (hankelDet1_def c k ▸ hH).isUnit hmul0
  exact hd_ne (hd_sum.trans (Finset.sum_eq_zero fun j _ ↦ by simp [hβ0]))

/-- Existence and uniqueness of the monic adjacent FOP $P_k^{(1)}$ when $H_k^{(1)} \ne 0$. -/
theorem existsUnique_isAdjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ} (hH : hankelDet1 c k ≠ 0) :
    ∃! Q : K[X], IsAdjacentMonicFOP c k Q :=
  ⟨adjacentMonicFOP c k, isAdjacentMonicFOP_adjacentMonicFOP hH,
    fun _ hQ ↦ eq_adjacentMonicFOP_of_isAdjacentMonicFOP hH hQ⟩

/-- Leading shifted moment $c(X^{k+1} P_k^{(1)}) = H_{k+1}^{(1)} / H_k^{(1)}$ when
$H_k^{(1)} \ne 0$. -/
theorem apply_X_pow_succ_mul_adjacentMonicFOP {c : K[X] →ₗ[K] K} {k : ℕ}
    (hH : hankelDet1 c k ≠ 0) :
    c (X ^ (k + 1) * adjacentMonicFOP c k) = hankelDet1 c (k + 1) / hankelDet1 c k := by
  rw [eq_div_iff hH, adjacentMonicFOP_def,
    show X ^ (k + 1) * (C (hankelDet1 c k)⁻¹ * (adjacentMonicDetMatrix c k).det) =
      (hankelDet1 c k)⁻¹ • (X ^ (k + 1) * (adjacentMonicDetMatrix c k).det) by
      rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, apply_X_pow_succ_mul_det_adjacentMonicDetMatrix_self,
    mul_comm _ (hankelDet1 c k), ← mul_assoc, mul_inv_cancel₀ hH, one_mul]

end Field

/-! ### 5. Lanczos Moments, Moment Functional, and Inner-Product Bridge on $\mathbb{R}^n$ -/

private lemma eq_of_isUnit_det_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsUnit M.det) {u v : Fin m → ℝ} (huv : M *ᵥ u = M *ᵥ v) : u = v := by
  calc
    u = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M hM]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_mulVec, huv]
    _ = (M⁻¹ * M) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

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

private lemma inner_transpose_pow_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    inner ℝ ((Aᵀ.toEuclideanLin ^ i) u) v = inner ℝ u ((A.toEuclideanLin ^ i) v) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, inner_transpose_toEuclideanLin,
      ← mul_apply_eq_comp, ← pow_succ']

/-- The $i$-th Lanczos moment $c_i = \langle (A^T)^i y, r_0 \rangle_{\mathbb{R}}$. -/
def lanczosMoment {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y r₀ : EuclideanSpace ℝ (Fin n))
    (i : ℕ) : ℝ :=
  inner ℝ ((Aᵀ.toEuclideanLin ^ i) y) r₀

theorem lanczosMoment_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    lanczosMoment A y r₀ i = inner ℝ ((Aᵀ.toEuclideanLin ^ i) y) r₀ := by rfl
@[simp, grind =] theorem lanczosMoment_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) : lanczosMoment A y r₀ 0 = inner ℝ y r₀ := by
  simp [lanczosMoment_def]

/-- Adjoint identity $\langle (A^T)^i y, r_0 \rangle = \langle y, A^i r_0 \rangle$. -/
theorem lanczosMoment_eq_inner_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    lanczosMoment A y r₀ i = inner ℝ y ((A.toEuclideanLin ^ i) r₀) :=
  inner_transpose_pow_toEuclideanLin A y r₀ i

/-- The $\mathbb{R}$-linear Lanczos moment functional $c : \mathbb{R}[X] \to_{\mathbb{R}}
\mathbb{R}$ sending $X^i$ to `lanczosMoment A y r₀ i`. -/
def lanczosFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) : ℝ[X] →ₗ[ℝ] ℝ :=
  momentFunctional (lanczosMoment A y r₀)

theorem lanczosFunctional_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) :
    lanczosFunctional A y r₀ = momentFunctional (lanczosMoment A y r₀) := by rfl
@[simp, grind =] theorem lanczosFunctional_X_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    lanczosFunctional A y r₀ (X ^ i) = lanczosMoment A y r₀ i := by
  rw [lanczosFunctional_def, momentFunctional_X_pow]
@[simp, grind =] theorem lanczosFunctional_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) : lanczosFunctional A y r₀ 1 = inner ℝ y r₀ := by
  rw [lanczosFunctional_def, momentFunctional_one, lanczosMoment_zero]
@[simp, grind =] theorem lanczosFunctional_X {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) :
    lanczosFunctional A y r₀ X = lanczosMoment A y r₀ 1 := by
  rw [lanczosFunctional_def, momentFunctional_X]

/-- Inner-product bridge in right-action form: $c(X^i P) = \langle y, A^i P(A) r_0 \rangle$. -/
theorem lanczosFunctional_X_pow_mul_eq_inner_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) (P : ℝ[X]) :
    lanczosFunctional A y r₀ (X ^ i * P) =
      inner ℝ y ((A.toEuclideanLin ^ i) ((aeval A.toEuclideanLin P) r₀)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, LinearMap.add_apply, map_add, inner_add_right]
  | monomial m α =>
    rw [← C_mul_X_pow_eq_monomial,
      show X ^ i * (C α * X ^ m) = α • X ^ (i + m) by rw [smul_eq_C_mul, pow_add]; ring,
      map_smul, lanczosFunctional_X_pow, smul_eq_mul, lanczosMoment_eq_inner_pow,
      map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul, inner_smul_right, pow_add, mul_apply_eq_comp]

/-- Inner-product bridge in shadow-vector form: $c(X^i P) = \langle (A^T)^i y, P(A) r_0 \rangle$. -/
theorem lanczosFunctional_X_pow_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) (P : ℝ[X]) :
    lanczosFunctional A y r₀ (X ^ i * P) =
      inner ℝ ((Aᵀ.toEuclideanLin ^ i) y) ((aeval A.toEuclideanLin P) r₀) := by
  rw [lanczosFunctional_X_pow_mul_eq_inner_pow, inner_transpose_pow_toEuclideanLin]

/-- Inner-product evaluation $c(P) = \langle y, P(A) r_0 \rangle$. -/
theorem lanczosFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (P : ℝ[X]) :
    lanczosFunctional A y r₀ P = inner ℝ y ((aeval A.toEuclideanLin P) r₀) := by
  simpa using lanczosFunctional_X_pow_mul A y r₀ 0 P

/-! ### 6. Petrov–Galerkin Lanczos Iterates and Polynomial Realization -/

/-- The Petrov–Galerkin Lanczos iterate condition at step $k$: $x_k - x_0 \in
\mathcal{K}_k(A, r_0)$ and $r_k = b - A x_k \perp \mathcal{K}_k(A^T, y)$, where
$r_0 = b - A x_0$. -/
def IsLanczosIterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (xₖ : EuclideanSpace ℝ (Fin n)) : Prop :=
  xₖ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k ∧
    ∀ v ∈ Module.End.krylovSubspace Aᵀ.toEuclideanLin y k,
      inner ℝ v (A.linearResidual b xₖ) = 0

theorem isLanczosIterate_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (xₖ : EuclideanSpace ℝ (Fin n)) :
    IsLanczosIterate A b x₀ y k xₖ ↔
      xₖ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k ∧
        ∀ v ∈ Module.End.krylovSubspace Aᵀ.toEuclideanLin y k,
          inner ℝ v (A.linearResidual b xₖ) = 0 := by rfl
@[simp, grind =] theorem isLanczosIterate_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} {xₖ : EuclideanSpace ℝ (Fin n)} :
    IsLanczosIterate A b x₀ y k xₖ ↔
      xₖ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k ∧
        ∀ v ∈ Module.End.krylovSubspace Aᵀ.toEuclideanLin y k,
          inner ℝ v (A.linearResidual b xₖ) = 0 := by rfl

/-- Krylov search-space projection from `IsLanczosIterate`. -/
theorem IsLanczosIterate.sub_mem_krylovSubspace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} {xₖ : EuclideanSpace ℝ (Fin n)}
    (hx : IsLanczosIterate A b x₀ y k xₖ) :
    xₖ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k := hx.1

/-- Petrov–Galerkin orthogonality projection from `IsLanczosIterate`. -/
theorem IsLanczosIterate.orthog {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} {xₖ : EuclideanSpace ℝ (Fin n)}
    (hx : IsLanczosIterate A b x₀ y k xₖ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Module.End.krylovSubspace Aᵀ.toEuclideanLin y k) :
    inner ℝ v (A.linearResidual b xₖ) = 0 := hx.2 v hv

/-- Monomial basis characterization of `IsLanczosIterate`. -/
theorem isLanczosIterate_iff_forall_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)} {k : ℕ} {xₖ : EuclideanSpace ℝ (Fin n)} :
    IsLanczosIterate A b x₀ y k xₖ ↔
      xₖ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k ∧
        ∀ i < k, inner ℝ ((Aᵀ.toEuclideanLin ^ i) y) (A.linearResidual b xₖ) = 0 := by
  rw [isLanczosIterate_iff]
  refine and_congr_right' ⟨fun h i hi ↦
    h _ (Module.End.pow_apply_mem_krylovSubspace Aᵀ.toEuclideanLin y hi), fun h v hv ↦ ?_⟩
  rw [Module.End.krylovSubspace_def] at hv
  refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, ih₁, ih₂, add_zero])
    (fun c _ _ ih ↦ by rw [inner_smul_left, ih, mul_zero]) hv
  rcases hw with ⟨i, hi, rfl⟩; exact h i hi

/-- Realization of a candidate iterate $x_k = x_0 + q(A) r_0$ from a residual polynomial $P \in
\mathbb{R}[X]$ via $q(X) = \mathrm{divX}(1 - P)$. -/
def lanczosIterateOfPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (P : ℝ[X]) : EuclideanSpace ℝ (Fin n) :=
  x₀ + (aeval A.toEuclideanLin (1 - P).divX) (A.linearResidual b x₀)

theorem lanczosIterateOfPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (P : ℝ[X]) :
    lanczosIterateOfPoly A b x₀ P =
      x₀ + (aeval A.toEuclideanLin (1 - P).divX) (A.linearResidual b x₀) := by rfl
@[simp, grind =] theorem lanczosIterateOfPoly_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : lanczosIterateOfPoly A b x₀ 1 = x₀ := by
  simp [lanczosIterateOfPoly_def]

private lemma divX_one_sub_eq_of_eval_zero {P q : ℝ[X]} (h : 1 - P = X * q) :
    (1 - P).divX = q := by
  have hc0 : (1 - P).coeff 0 = 0 := by rw [h, coeff_X_mul_zero]
  have hdiv : X * (1 - P).divX = X * q := by
    have hx := X_mul_divX_add (1 - P)
    rw [hc0, C_0, add_zero] at hx
    exact hx.trans h
  exact mul_right_injective₀ X_ne_zero hdiv

/-- Explicit Krylov expansion $x_k = x_0 - \sum_{j=0}^{k-1} \alpha_j A^j r_0$ on
`lanczosCandidatePoly α`. -/
theorem lanczosIterateOfPoly_lanczosCandidatePoly {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (α : Fin k → ℝ) :
    lanczosIterateOfPoly A b x₀ (lanczosCandidatePoly α) =
      x₀ - ∑ j : Fin k, α j • (A.toEuclideanLin ^ (j : ℕ)) (A.linearResidual b x₀) := by
  have hdiv : (1 - lanczosCandidatePoly α).divX = -∑ j : Fin k, C (α j) * X ^ (j : ℕ) := by
    refine divX_one_sub_eq_of_eval_zero ?_
    rw [lanczosCandidatePoly_def, sub_add_cancel_left, mul_neg, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [lanczosIterateOfPoly_def, hdiv, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply,
    ← sub_eq_add_neg]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply]

/-- When $P \in \mathcal{P}_k^{(1)}(\mathbb{R})$, `lanczosIterateOfPoly A b x₀ P - x₀` belongs to
$\mathcal{K}_k(A, r_0)$. -/
theorem lanczosIterateOfPoly_sub_mem_krylovSubspace {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {P : ℝ[X]} (hP : P ∈ residualPolySet ℝ k) :
    lanczosIterateOfPoly A b x₀ P - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b x₀) k := by
  rw [lanczosIterateOfPoly_def, add_sub_cancel_left,
    Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  refine ⟨(1 - P).divX, mem_degreeLT.mpr ?_, rfl⟩
  rcases eq_or_ne (1 - P) 0 with h0 | hne
  · simp [h0]
  · exact (degree_divX_lt hne).trans_le ((degree_sub_le 1 P).trans
      (max_le (degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
        (mem_degreeLE.mp (mem_residualPolySet_iff.mp hP).1)))

/-- Polynomial residual identity: when $P(0) = 1$, $b - A x_k = P(A) r_0$. -/
theorem linearResidual_lanczosIterateOfPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {P : ℝ[X]} (hP0 : P.eval 0 = 1) :
    A.linearResidual b (lanczosIterateOfPoly A b x₀ P) =
      (aeval A.toEuclideanLin P) (A.linearResidual b x₀) := by
  set r₀ := A.linearResidual b x₀
  have hc0 : (1 - P).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, hP0, sub_self]
  have hfac : 1 - X * (1 - P).divX = P := by
    have hdiv := X_mul_divX_add (1 - P)
    rw [hc0, C_0, add_zero] at hdiv; rw [hdiv, sub_sub_cancel]
  have hr0_def : r₀ = b - A.toEuclideanLin x₀ := A.linearResidual_def b x₀
  have hres : A.linearResidual b (lanczosIterateOfPoly A b x₀ P) =
      r₀ - A.toEuclideanLin ((aeval A.toEuclideanLin (1 - P).divX) r₀) := by
    rw [lanczosIterateOfPoly_def, linearResidual_def, map_add, sub_add_eq_sub_sub, ← hr0_def]
  rw [hres]
  conv_rhs => rw [← hfac]
  rw [map_sub, map_one, map_mul, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp]

/-- Residual expansion for $x_k - x_0 = -\sum_{j=0}^{k-1} \alpha_j A^j r_0$:
$r_k = r_0 + \sum_{j=0}^{k-1} \alpha_j A^{j+1} r_0$. -/
theorem linearResidual_sub_krylov_sum {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ xₖ : EuclideanSpace ℝ (Fin n)) (α : Fin k → ℝ)
    (hx : xₖ - x₀ = -∑ j : Fin k, α j • (A.toEuclideanLin ^ (j : ℕ)) (A.linearResidual b x₀)) :
    A.linearResidual b xₖ = A.linearResidual b x₀ +
      ∑ j : Fin k, α j • (A.toEuclideanLin ^ ((j : ℕ) + 1)) (A.linearResidual b x₀) := by
  have hx' : xₖ = x₀ - ∑ j : Fin k, α j • (A.toEuclideanLin ^ (j : ℕ)) (A.linearResidual b x₀) := by
    rw [← sub_add_cancel xₖ x₀, hx]; abel
  rw [hx', linearResidual_def, map_sub, sub_sub_eq_add_sub, add_sub_right_comm,
    ← linearResidual_def, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, pow_succ', mul_apply_eq_comp]

/-- Every formal orthogonal polynomial $P$ of order $k$ for `lanczosFunctional A y (b - A x₀)`
yields a Petrov–Galerkin Lanczos iterate via `lanczosIterateOfPoly`. -/
theorem isLanczosIterate_lanczosIterateOfPoly {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n)) {P : ℝ[X]}
    (hP : IsFormalOrthogPoly (lanczosFunctional A y (A.linearResidual b x₀)) k P) :
    IsLanczosIterate A b x₀ y k (lanczosIterateOfPoly A b x₀ P) := by
  rw [isLanczosIterate_iff_forall_lt]
  refine ⟨lanczosIterateOfPoly_sub_mem_krylovSubspace A b x₀ hP.mem_residualPolySet, fun i hi ↦ ?_⟩
  rw [linearResidual_lanczosIterateOfPoly A b x₀ hP.eval_zero, ← lanczosFunctional_X_pow_mul]
  exact hP.orthog hi

private lemma isLanczosIterate_unique_of_hankelDet1_ne_zero {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x₀ y : EuclideanSpace ℝ (Fin n)}
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k ≠ 0)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsLanczosIterate A b x₀ y k x₁) (hx₂ : IsLanczosIterate A b x₀ y k x₂) :
    x₁ = x₂ := by
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  have hdiff_mem : x₁ - x₂ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k := by
    rw [show x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) by abel]
    exact Submodule.sub_mem _ hx₁.1 hx₂.1
  rcases Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hdiff_mem with ⟨q, hq, hq_eval⟩
  let β : Fin k → ℝ := fun j ↦ q.coeff j
  have hq_sum : q = ∑ j : Fin k, C (β j) * X ^ (j : ℕ) := by
    by_cases hq0 : q = 0
    · subst hq0; simp [β]
    · simpa [← Fin.sum_univ_eq_sum_range, β] using
        as_sum_range_C_mul_X_pow' q ((natDegree_lt_iff_degree_lt hq0).mpr (mem_degreeLT.mp hq))
  have hmul0 : hankelMatrix (shiftedFunctional c) k *ᵥ β = 0 := by
    ext i
    have hres_diff : A.toEuclideanLin (x₁ - x₂) =
        A.linearResidual b x₂ - A.linearResidual b x₁ := by
      rw [linearResidual_def, linearResidual_def, map_sub]; abel
    have horth : inner ℝ ((Aᵀ.toEuclideanLin ^ (i : ℕ)) y) (A.toEuclideanLin (x₁ - x₂)) = 0 := by
      rw [hres_diff, inner_sub_right, (isLanczosIterate_iff_forall_lt.mp hx₂).2 i i.isLt,
        (isLanczosIterate_iff_forall_lt.mp hx₁).2 i i.isLt, sub_self]
    rw [← hq_eval, hq_sum, map_sum, LinearMap.sum_apply, map_sum, inner_sum] at horth
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← horth]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul, inner_smul_right, ← mul_apply_eq_comp, ← pow_succ',
      inner_transpose_pow_toEuclideanLin, ← mul_apply_eq_comp, ← pow_add, ← add_assoc,
      hankelMatrix_shiftedFunctional_apply, lanczosFunctional_X_pow, lanczosMoment_eq_inner_pow,
      mul_comm]
  have hβ0 : β = 0 := eq_of_isUnit_det_mulVec (hankelDet1_def c k ▸ hH).isUnit
    (hmul0.trans (Matrix.mulVec_zero _).symm)
  have hq0 : q = 0 := hq_sum.trans (Finset.sum_eq_zero fun j _ ↦ by simp [hβ0])
  rw [hq0, map_zero, LinearMap.zero_apply] at hq_eval
  exact sub_eq_zero.mp hq_eval.symm

/-- Uniqueness and determinantal polynomial representation of the $k$-th Lanczos iterate when
$H_k^{(1)} \ne 0$. -/
theorem eq_lanczosIterateOfPoly_of_isLanczosIterate {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y xₖ : EuclideanSpace ℝ (Fin n)}
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k ≠ 0)
    (hx : IsLanczosIterate A b x₀ y k xₖ) :
    xₖ = lanczosIterateOfPoly A b x₀
      (formalOrthogPoly (lanczosFunctional A y (A.linearResidual b x₀)) k) :=
  isLanczosIterate_unique_of_hankelDet1_ne_zero hH hx
    (isLanczosIterate_lanczosIterateOfPoly A b x₀ y (isFormalOrthogPoly_formalOrthogPoly hH))

/-- Existence and uniqueness of the $k$-th Petrov–Galerkin Lanczos iterate when
$H_k^{(1)} \ne 0$. -/
theorem existsUnique_isLanczosIterate {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y : EuclideanSpace ℝ (Fin n)}
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) k ≠ 0) :
    ∃! xₖ : EuclideanSpace ℝ (Fin n), IsLanczosIterate A b x₀ y k xₖ :=
  ⟨lanczosIterateOfPoly A b x₀
      (formalOrthogPoly (lanczosFunctional A y (A.linearResidual b x₀)) k),
    isLanczosIterate_lanczosIterateOfPoly A b x₀ y (isFormalOrthogPoly_formalOrthogPoly hH),
    fun _ hx ↦ eq_lanczosIterateOfPoly_of_isLanczosIterate hH hx⟩

/-- Explicit step-$1$ Lanczos iterate $x_1 = x_0 + (c_0 / c_1) r_0$ when $c_1 \ne 0$. -/
theorem lanczosIterateOfPoly_formalOrthogPoly_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n))
    (hc₁ : lanczosMoment A y (A.linearResidual b x₀) 1 ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    lanczosIterateOfPoly A b x₀ (formalOrthogPoly c 1) =
      x₀ + (lanczosMoment A y r₀ 0 / lanczosMoment A y r₀ 1) • r₀ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  have hcX : c X ≠ 0 := by simpa [c] using hc₁
  have hdiv : (1 - formalOrthogPoly c 1).divX = C (c 1 / c X) :=
    divX_one_sub_eq_of_eval_zero (by rw [formalOrthogPoly_one hcX]; ring)
  rw [lanczosIterateOfPoly_def, hdiv, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, lanczosFunctional_one, lanczosFunctional_X,
    lanczosMoment_zero]

/-- Explicit step-$1$ Lanczos residual $r_1 = r_0 - (c_0 / c_1) A r_0$ when $c_1 \ne 0$. -/
theorem linearResidual_formalOrthogPoly_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n))
    (hc₁ : lanczosMoment A y (A.linearResidual b x₀) 1 ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    A.linearResidual b (lanczosIterateOfPoly A b x₀ (formalOrthogPoly c 1)) =
      r₀ - (lanczosMoment A y r₀ 0 / lanczosMoment A y r₀ 1) • A.toEuclideanLin r₀ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  have hH : hankelDet1 c 1 ≠ 0 := by simpa [hankelDet1_one, c] using hc₁
  have hcX : c X ≠ 0 := by simpa [c] using hc₁
  rw [linearResidual_lanczosIterateOfPoly A b x₀ (isFormalOrthogPoly_formalOrthogPoly hH).eval_zero,
    formalOrthogPoly_one hcX, map_sub, map_one, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smul_apply, lanczosFunctional_one, lanczosFunctional_X,
    lanczosMoment_zero]

/-- Explicit step-$2$ Lanczos iterate $x_2 = x_0 + \alpha r_0 - \beta A r_0$ when
$\delta = c_1 c_3 - c_2^2 \ne 0$. -/
theorem lanczosIterateOfPoly_formalOrthogPoly_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n))
    (hδ : lanczosMoment A y (A.linearResidual b x₀) 1 *
        lanczosMoment A y (A.linearResidual b x₀) 3 -
      lanczosMoment A y (A.linearResidual b x₀) 2 ^ 2 ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    let δ := lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 3 - lanczosMoment A y r₀ 2 ^ 2
    let α := (lanczosMoment A y r₀ 0 * lanczosMoment A y r₀ 3 -
      lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 2) / δ
    let β := (lanczosMoment A y r₀ 0 * lanczosMoment A y r₀ 2 -
      lanczosMoment A y r₀ 1 ^ 2) / δ
    lanczosIterateOfPoly A b x₀ (formalOrthogPoly c 2) =
      x₀ + α • r₀ - β • A.toEuclideanLin r₀ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  have hδc : c X * c (X ^ 3) - c (X ^ 2) ^ 2 ≠ 0 := by simpa [c] using hδ
  set α := (c 1 * c (X ^ 3) - c X * c (X ^ 2)) / (c X * c (X ^ 3) - c (X ^ 2) ^ 2)
  set β := (c 1 * c (X ^ 2) - c X ^ 2) / (c X * c (X ^ 3) - c (X ^ 2) ^ 2)
  have hdiv : (1 - formalOrthogPoly c 2).divX = C α - C β * X :=
    divX_one_sub_eq_of_eval_zero (by rw [formalOrthogPoly_two hδc]; ring)
  rw [lanczosIterateOfPoly_def, hdiv, map_sub, aeval_C, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.smul_apply,
    add_sub_assoc]
  simp only [α, β, c, lanczosFunctional_one, lanczosFunctional_X, lanczosFunctional_X_pow,
    lanczosMoment_zero]; rfl

/-- Explicit step-$2$ Lanczos residual $r_2 = r_0 - \alpha A r_0 + \beta A^2 r_0$ when
$\delta = c_1 c_3 - c_2^2 \ne 0$. -/
theorem linearResidual_formalOrthogPoly_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ y : EuclideanSpace ℝ (Fin n))
    (hδ : lanczosMoment A y (A.linearResidual b x₀) 1 *
        lanczosMoment A y (A.linearResidual b x₀) 3 -
      lanczosMoment A y (A.linearResidual b x₀) 2 ^ 2 ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    let δ := lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 3 - lanczosMoment A y r₀ 2 ^ 2
    let α := (lanczosMoment A y r₀ 0 * lanczosMoment A y r₀ 3 -
      lanczosMoment A y r₀ 1 * lanczosMoment A y r₀ 2) / δ
    let β := (lanczosMoment A y r₀ 0 * lanczosMoment A y r₀ 2 -
      lanczosMoment A y r₀ 1 ^ 2) / δ
    A.linearResidual b (lanczosIterateOfPoly A b x₀ (formalOrthogPoly c 2)) =
      r₀ - α • A.toEuclideanLin r₀ + β • (A.toEuclideanLin ^ 2) r₀ := by
  dsimp only
  set r₀ := A.linearResidual b x₀
  set c := lanczosFunctional A y r₀
  have hδc : c X * c (X ^ 3) - c (X ^ 2) ^ 2 ≠ 0 := by simpa [c] using hδ
  have hH : hankelDet1 c 2 ≠ 0 := by rwa [hankelDet1_two]
  rw [linearResidual_lanczosIterateOfPoly A b x₀ (isFormalOrthogPoly_formalOrthogPoly hH).eval_zero,
    formalOrthogPoly_two hδc, map_add, map_sub, map_one, map_mul, map_mul, aeval_C, aeval_C,
    aeval_X, aeval_X_pow, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [c, lanczosFunctional_one, lanczosFunctional_X, lanczosFunctional_X_pow,
    lanczosMoment_zero]
  rfl

/-! ### 7. Exact-Arithmetic $n$-Step and Krylov-Grade Termination -/

/-- The $n \times n$ shadow Krylov matrix whose $i$-th row consists of the coordinates of
$(A^T)^i y$. -/
def lanczosShadowMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((Aᵀ.toEuclideanLin ^ (i : ℕ)) y).ofLp j

theorem lanczosShadowMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    lanczosShadowMatrix A y = Matrix.of fun i j : Fin n ↦
      ((Aᵀ.toEuclideanLin ^ (i : ℕ)) y).ofLp j := by rfl
@[simp, grind =] theorem lanczosShadowMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lanczosShadowMatrix A y i j = ((Aᵀ.toEuclideanLin ^ (i : ℕ)) y).ofLp j := by rfl

/-- The $n \times n$ primal Krylov matrix whose $j$-th column consists of the coordinates of
$A^j r_0$. -/
def lanczosKrylovMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((A.toEuclideanLin ^ (j : ℕ)) r₀).ofLp i

theorem lanczosKrylovMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) :
    lanczosKrylovMatrix A r₀ = Matrix.of fun i j : Fin n ↦
      ((A.toEuclideanLin ^ (j : ℕ)) r₀).ofLp i := by rfl
@[simp, grind =] theorem lanczosKrylovMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lanczosKrylovMatrix A r₀ i j = ((A.toEuclideanLin ^ (j : ℕ)) r₀).ofLp i := by rfl

/-- Exact matrix factorization $H_n^{(1)} = S(A, y) \cdot A \cdot K(A, r_0)$. -/
theorem hankelMatrix_shiftedFunctional_lanczosFunctional_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (y r₀ : EuclideanSpace ℝ (Fin n)) :
    hankelMatrix (shiftedFunctional (lanczosFunctional A y r₀)) n =
      lanczosShadowMatrix A y * A * lanczosKrylovMatrix A r₀ := by
  ext i j
  rw [hankelMatrix_shiftedFunctional_apply, lanczosFunctional_X_pow, lanczosMoment_eq_inner_pow,
    add_assoc, pow_add, mul_apply_eq_comp, ← inner_transpose_pow_toEuclideanLin,
    pow_succ', mul_apply_eq_comp, inner_euclidean_eq_sum]
  simp only [Matrix.mul_apply, lanczosShadowMatrix_apply, lanczosKrylovMatrix_apply,
    toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Determinant factorization $H_n^{(1)} = \det S(A, y) \cdot \det A \cdot \det K(A, r_0)$. -/
theorem hankelDet1_lanczosFunctional_eq_det_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) :
    hankelDet1 (lanczosFunctional A y r₀) n =
      (lanczosShadowMatrix A y).det * A.det * (lanczosKrylovMatrix A r₀).det := by
  rw [hankelDet1_def, hankelMatrix_shiftedFunctional_lanczosFunctional_eq, Matrix.det_mul,
    Matrix.det_mul]

/-- Exact-arithmetic full-dimension termination: if $H_n^{(1)} \ne 0$, then $A$ is nonsingular
and every $n$-th Lanczos iterate solves $A x_n = b$ with zero residual. -/
theorem lanczosIterate_exact_at_dim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y xₙ : EuclideanSpace ℝ (Fin n)}
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀)) n ≠ 0)
    (hx : IsLanczosIterate A b x₀ y n xₙ) :
    IsUnit A ∧ A.linearResidual b xₙ = 0 ∧ A.toEuclideanLin xₙ = b := by
  rw [hankelDet1_lanczosFunctional_eq_det_mul] at hH
  have hSA_ne : (lanczosShadowMatrix A y).det * A.det ≠ 0 := left_ne_zero_of_mul hH
  have hS_ne : (lanczosShadowMatrix A y).det ≠ 0 := left_ne_zero_of_mul hSA_ne
  have hA_unit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (right_ne_zero_of_mul hSA_ne).isUnit
  have hmul0 : lanczosShadowMatrix A y *ᵥ (A.linearResidual b xₙ).ofLp = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
      ← (isLanczosIterate_iff_forall_lt.mp hx).2 i i.isLt, inner_euclidean_eq_sum]
    rfl
  have hr0_lp : (A.linearResidual b xₙ).ofLp = 0 :=
    eq_of_isUnit_det_mulVec hS_ne.isUnit (hmul0.trans (Matrix.mulVec_zero _).symm)
  have hr0 : A.linearResidual b xₙ = 0 := WithLp.ofLp_injective 2 hr0_lp
  exact ⟨hA_unit, hr0, linearResidual_eq_zero_iff.mp hr0⟩

/-- Dimension bound: for every $k > n$ on $\mathbb{R}^n$, $H_k^{(1)} = 0$. -/
theorem hankelDet1_lanczosFunctional_eq_zero_of_gt {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y r₀ : EuclideanSpace ℝ (Fin n)) (hk : n < k) :
    hankelDet1 (lanczosFunctional A y r₀) k = 0 := by
  by_contra hH
  let H := hankelMatrix (shiftedFunctional (lanczosFunctional A y r₀)) k
  let S : Matrix (Fin k) (Fin n) ℝ :=
    Matrix.of fun i a ↦ ((Aᵀ.toEuclideanLin ^ (i : ℕ)) y).ofLp a
  let M : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun a j ↦ ((A.toEuclideanLin ^ ((j : ℕ) + 1)) r₀).ofLp a
  have hfac : H = S * M := by
    ext i j; dsimp only [H]
    rw [hankelMatrix_shiftedFunctional_apply, lanczosFunctional_X_pow, lanczosMoment_eq_inner_pow,
      add_assoc, pow_add, mul_apply_eq_comp, ← inner_transpose_pow_toEuclideanLin,
      inner_euclidean_eq_sum, Matrix.mul_apply]; rfl
  have hinj_H : Function.Injective H.mulVecLin := fun _ _ huv ↦
    eq_of_isUnit_det_mulVec (IsUnit.mk0 H.det (by rwa [← hankelDet1_def])) huv
  have hinj_M : Function.Injective M.mulVecLin := by
    refine Function.Injective.of_comp (f := S.mulVecLin) ?_
    have hcomp : S.mulVecLin ∘ M.mulVecLin = H.mulVecLin := by ext v i; simp [hfac, mulVec_mulVec]
    rwa [hcomp]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj_M
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle; omega

/-- Early exact-arithmetic termination at the Krylov grade: if $A$ is nonsingular,
$d = \dim_{\mathbb{R}} K_A(r_0)$, and $H_d^{(1)} \ne 0$, then $d \le n$ and every $d$-th Lanczos
iterate $x_d$ solves $A x_d = b$ with zero residual. -/
theorem lanczosIterate_exact_at_krylov_finrank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ y x_d : EuclideanSpace ℝ (Fin n)} (hA : IsUnit A)
    (hH : hankelDet1 (lanczosFunctional A y (A.linearResidual b x₀))
      (Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀))) ≠ 0)
    (hx : IsLanczosIterate A b x₀ y
      (Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀)))
      x_d) :
    Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin (A.linearResidual b x₀)) ≤ n ∧
      A.linearResidual b x_d = 0 ∧ A.toEuclideanLin x_d = b := by
  set r₀ := A.linearResidual b x₀
  set d := Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin r₀)
  have hd_le : d ≤ n := by
    simpa [d, finrank_euclideanSpace_fin] using
      Submodule.finrank_le (Module.End.krylovSubmodule A.toEuclideanLin r₀)
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hf_unit : IsUnit (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨⟨A.toEuclideanLin, A⁻¹.toEuclideanLin, ?_, ?_⟩, rfl⟩
    · refine LinearMap.ext fun v ↦ WithLp.ofLp_injective 2 ?_
      change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
    · refine LinearMap.ext fun v ↦ WithLp.ofLp_injective 2 ?_
      change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  rcases Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank hf_unit r₀ with
    ⟨z, hz_mem, hz_eq⟩
  let x_star : EuclideanSpace ℝ (Fin n) := x₀ + z
  have hr0_def : r₀ = b - A.toEuclideanLin x₀ := A.linearResidual_def b x₀
  have hres_star : A.linearResidual b x_star = 0 := by
    rw [linearResidual_def, map_add, hz_eq, hr0_def]; abel
  have hx_star : IsLanczosIterate A b x₀ y d x_star :=
    ⟨by simpa [x_star] using hz_mem, fun _ _ ↦ by rw [hres_star, inner_zero_right]⟩
  have hr0 : A.linearResidual b x_d = 0 :=
    isLanczosIterate_unique_of_hankelDet1_ne_zero hH hx hx_star ▸ hres_star
  exact ⟨hd_le, hr0, linearResidual_eq_zero_iff.mp hr0⟩

/-! ### 8. Section 1 Compiled-Source Discrepancy Counterexamples -/

section Counterexamples

private lemma diag23_pow_rhs (i : ℕ) :
    ((Matrix.diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ^ i)
        (WithLp.toLp 2 ![2, 3]) =
      WithLp.toLp 2 ![(2 : ℝ) ^ (i + 1), (3 : ℝ) ^ (i + 1)] := by
  induction i with
  | zero => apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    apply WithLp.ofLp_injective 2; ext j
    fin_cases j <;> simp [toLpLin_apply, mulVec_diagonal, pow_succ']

private lemma diag23_moments_and_dets :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsUnit A ∧ y ≠ 0 ∧ lanczosMoment A y b 0 = 5 ∧ lanczosMoment A y b 1 = 13 ∧
      hankelDet1 (lanczosFunctional A y b) 1 = 13 ∧
      hankelDet1 (lanczosFunctional A y b) 2 = 36 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hdetA : A.det = 6 := by simp [A, det_diagonal, Fin.prod_univ_two]; norm_num
  have hunitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdetA ▸ (by norm_num : (6 : ℝ) ≠ 0).isUnit)
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    simpa [y] using congrFun (congrArg (WithLp.ofLp (p := 2)) h0) 0
  have hm (i : ℕ) : lanczosMoment A y b i = (2 : ℝ) ^ (i + 1) + (3 : ℝ) ^ (i + 1) := by
    rw [lanczosMoment_eq_inner_pow, diag23_pow_rhs, inner_euclidean_eq_sum, Fin.sum_univ_two]
    simp [y]
  have hc0 : lanczosMoment A y b 0 = 5 := by rw [hm 0]; norm_num
  have hc1 : lanczosMoment A y b 1 = 13 := by rw [hm 1]; norm_num
  have hc2 : lanczosMoment A y b 2 = 35 := by rw [hm 2]; norm_num
  have hc3 : lanczosMoment A y b 3 = 97 := by rw [hm 3]; norm_num
  refine ⟨hunitA, hy_ne, hc0, hc1, by rw [hankelDet1_one, lanczosFunctional_X, hc1], ?_⟩
  rw [hankelDet1_two, lanczosFunctional_X, lanczosFunctional_X_pow, lanczosFunctional_X_pow,
    hc1, hc2, hc3]; norm_num

/-- Counterexample on $A = \mathrm{diag}(2, 3)$, $b = (2, 3)^T$, $x_0 = 0$, $y = (1, 1)^T$
($A$ nonsingular, $y \ne 0$, $H_1^{(1)} = 13 \ne 0$, $H_2^{(1)} = 36 \ne 0$): at $k = 1$ with
$\alpha_1 = -c_0 / c_1$ and $x_1 = x_0 - \alpha_1 r_0$, the literal unshifted expression
$r_0 + \alpha_1 r_0$ differs from $b - A x_1$, whereas $r_0 + \alpha_1 A r_0 = b - A x_1$. -/
theorem erratum_eq5_residual_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    let α₁ : ℝ := -lanczosMoment A y r₀ 0 / lanczosMoment A y r₀ 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ - α₁ • r₀
    IsUnit A ∧ y ≠ 0 ∧ hankelDet1 c 1 ≠ 0 ∧ hankelDet1 c 2 ≠ 0 ∧
      IsLanczosIterate A b x₀ y 1 x₁ ∧
      r₀ + α₁ • r₀ ≠ A.linearResidual b x₁ ∧
      r₀ + α₁ • A.toEuclideanLin r₀ = A.linearResidual b x₁ := by
  obtain ⟨hunit, hy_ne, hc0, hc1, hH1, hH2⟩ := diag23_moments_and_dets
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hr0 : A.linearResidual b 0 = b := A.linearResidual_zero_right b
  rw [hr0]
  set α₁ : ℝ := -lanczosMoment A y b 0 / lanczosMoment A y b 1
  have hα₁ : α₁ = -5 / 13 := by
    rw [show α₁ = -lanczosMoment A y b 0 / lanczosMoment A y b 1 from rfl, hc0, hc1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := (0 : EuclideanSpace ℝ (Fin 2)) - α₁ • b
  have hx₁_poly : x₁ = lanczosIterateOfPoly A b 0
      (formalOrthogPoly (lanczosFunctional A y b) 1) := by
    have hpoly := lanczosIterateOfPoly_formalOrthogPoly_one A b 0 y (by rw [hr0, hc1]; norm_num)
    dsimp only at hpoly; rw [hr0] at hpoly
    rw [hpoly]; dsimp only [x₁, α₁]
    rw [show -lanczosMoment A y b 0 / lanczosMoment A y b 1 =
      -(lanczosMoment A y b 0 / lanczosMoment A y b 1) by ring, neg_smul, sub_neg_eq_add]
  have hx₁_iter : IsLanczosIterate A b 0 y 1 x₁ := by
    rw [hx₁_poly]
    exact isLanczosIterate_lanczosIterateOfPoly A b 0 y
      (hr0.symm ▸ isFormalOrthogPoly_formalOrthogPoly (hH1.trans_ne (by norm_num)))
  have hrep : b + α₁ • A.toEuclideanLin b = A.linearResidual b x₁ := by
    simpa [hr0] using (linearResidual_sub_krylov_sum A b 0 x₁ ![α₁] (by simp [x₁])).symm
  have hneq : b + α₁ • b ≠ A.linearResidual b x₁ := by
    rw [← hrep]; intro heq
    have h0 := congrFun (congrArg (WithLp.ofLp (p := 2)) heq) 0
    simp [b, A, toLpLin_apply, mulVec_diagonal, hα₁] at h0
  exact ⟨hunit, hy_ne, hH1.trans_ne (by norm_num), hH2.trans_ne (by norm_num),
    hx₁_iter, hneq, hrep⟩

/-- Counterexample on the same non-degenerate $2 \times 2$ system: at $k = 1$, replacing $r_0$ by
$r_1 = b - A x_1$ in the moment formula gives $\langle y, r_1 \rangle = 0 \ne 5 = c_0$. -/
theorem erratum_moment_rk_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let r₀ := A.linearResidual b x₀
    let c := lanczosFunctional A y r₀
    let x₁ := lanczosIterateOfPoly A b x₀ (formalOrthogPoly c 1)
    IsUnit A ∧ y ≠ 0 ∧ hankelDet1 c 1 ≠ 0 ∧ hankelDet1 c 2 ≠ 0 ∧
      IsLanczosIterate A b x₀ y 1 x₁ ∧
      inner ℝ y (A.linearResidual b x₁) = 0 ∧
      inner ℝ y (A.linearResidual b x₁) ≠ lanczosMoment A y r₀ 0 := by
  obtain ⟨hunit, hy_ne, hc0, _, hH1, hH2⟩ := diag23_moments_and_dets
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hr0 : A.linearResidual b 0 = b := A.linearResidual_zero_right b
  rw [hr0]
  have hH1_ne : hankelDet1 (lanczosFunctional A y b) 1 ≠ 0 := hH1.trans_ne (by norm_num)
  have hx₁ : IsLanczosIterate A b 0 y 1
      (lanczosIterateOfPoly A b 0 (formalOrthogPoly (lanczosFunctional A y b) 1)) :=
    isLanczosIterate_lanczosIterateOfPoly A b 0 y
      (hr0.symm ▸ isFormalOrthogPoly_formalOrthogPoly hH1_ne)
  have hinner0 : inner ℝ y (A.linearResidual b
      (lanczosIterateOfPoly A b 0 (formalOrthogPoly (lanczosFunctional A y b) 1))) = 0 := by
    simpa using (isLanczosIterate_iff_forall_lt.mp hx₁).2 0 Nat.zero_lt_one
  refine ⟨hunit, hy_ne, hH1_ne, hH2.trans_ne (by norm_num), hx₁, hinner0, ?_⟩
  rw [hinner0, hc0]; norm_num

end Counterexamples

end Papers.arxiv_1505_07102

end
