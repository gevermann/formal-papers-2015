module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insu Han, Dmitry Malioutov, Jinwoo Shin,
   "Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions",
   arXiv:1503.06394 (v1), https://arxiv.org/abs/1503.06394. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroBasis
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Stochastic Chebyshev Log-Determinant Approximation

Core definitions, Chebyshev polynomial interpolation equivalences, three-term Chebyshev
matrix-vector recurrences, Algorithms 1 and 2, and sample/degree complexity functions from
Sections 2–3 of Han, Malioutov, and Shin (`arXiv:1503.06394v1`).

## Main declarations

* `chebyshevApproxCoeff`, `chebyshevApproxPoly`: degree-`n` Chebyshev expansion coefficients and
  interpolating polynomial `∑ j ∈ Finset.range (n + 1), c_j T_j` (Section 2.1, Eq. (1)).
* `chebyshevApproxPoly_eq_lagrangeInterpolate`: equivalence between `chebyshevApproxPoly f n` and
  nodal Lagrange interpolation at `Polynomial.Chebyshev.chebyshevZeroNode n`.
* `affineToInterval`, `intervalToAffine`: affine bijections between `[-1, 1]` and `[δ, 1 - δ]`.
* `logOneSubChebyshevCoeff`, `logOneSubChebyshevPoly`: Chebyshev coefficients for
  `x ↦ log (1 - ((1 - 2 * δ) * x + 1) / 2)` and the composed polynomial `(p_n ∘ g⁻¹)` on
  `[δ, 1 - δ]`.
* `chebyshevRecurrenceVec`, `chebyshevPolyVecMul`: three-term Chebyshev matrix-vector recurrence
  `w_{j+1} = 2 X w_j - w_{j-1}` (Section 2.2) and inner loop of Algorithm 1.
* `alg1Estimate`, `alg2Estimate`: Algorithm 1 (positive definite matrices with spectrum in
  `[δ, 1 - δ]`) and Algorithm 2 (general non-singular matrices with singular values in
  `[σ_min, σ_max]`).
* `bernsteinRateK`, `sampleComplexityM`, `degreeComplexityN`: Bernstein ellipse convergence rate
  `K` and sample/degree bounds `ℳ(ε, κ, ζ)`, `𝒩(ε, κ)` from Theorems 1 and 2.
-/

@[expose] public section

open scoped Matrix Polynomial BigOperators

namespace Papers.arxiv_1503_06394

/-! ### 1. Chebyshev Approximation Coefficients and Polynomials (Section 2.1) -/

/-- The `i`-th Chebyshev approximation coefficient `c_i` of degree `n` for `f : ℝ → ℝ` at the
`(n + 1)` first-kind Chebyshev nodes `x_k = cos (π (k + 1/2) / (n + 1))` (Section 2.1, Eq. (1)). -/
noncomputable def chebyshevApproxCoeff (f : ℝ → ℝ) (n i : ℕ) : ℝ :=
  if i = 0 then
    (1 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
      f (Polynomial.Chebyshev.chebyshevZeroNode n k) *
        (Polynomial.Chebyshev.T ℝ 0).eval (Polynomial.Chebyshev.chebyshevZeroNode n k)
  else
    (2 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
      f (Polynomial.Chebyshev.chebyshevZeroNode n k) *
        (Polynomial.Chebyshev.T ℝ i).eval (Polynomial.Chebyshev.chebyshevZeroNode n k)

theorem chebyshevApproxCoeff_def (f : ℝ → ℝ) (n i : ℕ) :
    chebyshevApproxCoeff f n i =
      if i = 0 then
        (1 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          f (Polynomial.Chebyshev.chebyshevZeroNode n k) *
            (Polynomial.Chebyshev.T ℝ 0).eval (Polynomial.Chebyshev.chebyshevZeroNode n k)
      else
        (2 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          f (Polynomial.Chebyshev.chebyshevZeroNode n k) *
            (Polynomial.Chebyshev.T ℝ i).eval (Polynomial.Chebyshev.chebyshevZeroNode n k) := rfl

@[simp]
theorem chebyshevApproxCoeff_zero (f : ℝ → ℝ) (n : ℕ) :
    chebyshevApproxCoeff f n 0 =
      (1 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
        f (Polynomial.Chebyshev.chebyshevZeroNode n k) := by
  simp [chebyshevApproxCoeff_def]

@[simp]
theorem chebyshevApproxCoeff_succ (f : ℝ → ℝ) (n i : ℕ) :
    chebyshevApproxCoeff f n (i + 1) =
      (2 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
        f (Polynomial.Chebyshev.chebyshevZeroNode n k) *
          (Polynomial.Chebyshev.T ℝ (i + 1)).eval (Polynomial.Chebyshev.chebyshevZeroNode n k) := by
  simp [chebyshevApproxCoeff_def]

/-- The degree-`n` Chebyshev polynomial approximation `p_n(x) = ∑_{j=0}^n c_j T_j(x)`
(Section 2.1). -/
noncomputable def chebyshevApproxPoly (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), chebyshevApproxCoeff f n j • Polynomial.Chebyshev.T ℝ j

theorem chebyshevApproxPoly_def (f : ℝ → ℝ) (n : ℕ) :
    chebyshevApproxPoly f n =
      ∑ j ∈ Finset.range (n + 1), chebyshevApproxCoeff f n j • Polynomial.Chebyshev.T ℝ j := rfl

/-- `chebyshevApproxPoly f n` coincides with the Lagrange interpolant of `f` at the `(n + 1)`
first-kind Chebyshev zero nodes `Polynomial.Chebyshev.chebyshevZeroNode n`. -/
theorem chebyshevApproxPoly_eq_lagrangeInterpolate (f : ℝ → ℝ) (n : ℕ) :
    chebyshevApproxPoly f n =
      Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode n)
        (fun k : Fin (n + 1) ↦ f (Polynomial.Chebyshev.chebyshevZeroNode n k)) := by
  rw [chebyshevApproxPoly_def, Lagrange.interpolate_apply]
  simp_rw [Polynomial.Chebyshev.chebyshevZeroLagrangeBasis_eq_chebyshevZeroLagrangePoly,
    Polynomial.Chebyshev.chebyshevZeroLagrangePoly_def]
  have hsplit : ∀ g : ℕ → ℝ[X],
      ∑ j ∈ Finset.range (n + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 n, g j := fun g ↦ by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
        by have := Finset.mem_Icc.mp hr; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit]
  simp only [chebyshevApproxCoeff_zero, Polynomial.Chebyshev.T_zero, Nat.cast_zero,
    Finset.smul_sum, smul_add, smul_smul, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_mul', smul_smul]
    congr 1
    ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1
    simp only [chebyshevApproxCoeff_def, hj0, ↓reduceIte, Finset.mul_sum, Finset.sum_smul,
      Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.chebyshevZeroNode_def,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hang : (j : ℝ) * (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) =
        ((2 * (k : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1)) := by
      ring
    rw [hang, Polynomial.C_mul', smul_smul]
    congr 1
    ring

/-! ### 2. Affine Rescaling Between `[-1, 1]` and `[δ, 1 - δ]` (Section 3.1 & 4.1) -/

/-- Affine map `g(x) = ((1 - 2 δ) x + 1) / 2` sending `[-1, 1]` onto `[δ, 1 - δ]`. -/
noncomputable def affineToInterval (δ x : ℝ) : ℝ := ((1 - 2 * δ) * x + 1) / 2

theorem affineToInterval_def (δ x : ℝ) :
    affineToInterval δ x = ((1 - 2 * δ) * x + 1) / 2 := rfl

@[simp]
theorem affineToInterval_neg_one (δ : ℝ) : affineToInterval δ (-1) = δ := by
  rw [affineToInterval_def]; ring

@[simp]
theorem affineToInterval_one (δ : ℝ) : affineToInterval δ 1 = 1 - δ := by
  rw [affineToInterval_def]; ring

/-- Inverse affine map `g⁻¹(y) = (2 y - 1) / (1 - 2 δ)` sending `[δ, 1 - δ]` onto `[-1, 1]`. -/
noncomputable def intervalToAffine (δ y : ℝ) : ℝ := (2 * y - 1) / (1 - 2 * δ)

theorem intervalToAffine_def (δ y : ℝ) :
    intervalToAffine δ y = (2 * y - 1) / (1 - 2 * δ) := rfl

theorem affineToInterval_intervalToAffine {δ : ℝ} (hδ : δ ≠ 1 / 2) (y : ℝ) :
    affineToInterval δ (intervalToAffine δ y) = y := by
  have hne : 1 - 2 * δ ≠ 0 := by intro h; apply hδ; linarith
  rw [affineToInterval_def, intervalToAffine_def]
  field_simp [hne]
  ring

theorem intervalToAffine_affineToInterval {δ : ℝ} (hδ : δ ≠ 1 / 2) (x : ℝ) :
    intervalToAffine δ (affineToInterval δ x) = x := by
  have hne : 1 - 2 * δ ≠ 0 := by intro h; apply hδ; linarith
  rw [affineToInterval_def, intervalToAffine_def]
  field_simp [hne]
  ring

/-- The `i`-th Chebyshev approximation coefficient of degree `n` for
`x ↦ log (1 - ((1 - 2 δ) x + 1) / 2)` (Algorithm 1, Step 4). -/
noncomputable def logOneSubChebyshevCoeff (δ : ℝ) (n i : ℕ) : ℝ :=
  chebyshevApproxCoeff (fun x ↦ Real.log (1 - affineToInterval δ x)) n i

theorem logOneSubChebyshevCoeff_def (δ : ℝ) (n i : ℕ) :
    logOneSubChebyshevCoeff δ n i =
      chebyshevApproxCoeff (fun x ↦ Real.log (1 - affineToInterval δ x)) n i := rfl

/-- The rescaled Chebyshev polynomial `(p_n ∘ g⁻¹)(y) = ∑_{j=0}^n c_j T_j((2y - 1)/(1 - 2δ))`
approximating `y ↦ log (1 - y)` on `[δ, 1 - δ]` (Section 4.1). -/
noncomputable def logOneSubChebyshevPoly (δ : ℝ) (n : ℕ) : ℝ[X] :=
  (chebyshevApproxPoly (fun x ↦ Real.log (1 - affineToInterval δ x)) n).comp
    (Polynomial.C (-(1 - 2 * δ)⁻¹) + Polynomial.C (2 * (1 - 2 * δ)⁻¹) * Polynomial.X)

theorem logOneSubChebyshevPoly_def (δ : ℝ) (n : ℕ) :
    logOneSubChebyshevPoly δ n =
      (chebyshevApproxPoly (fun x ↦ Real.log (1 - affineToInterval δ x)) n).comp
        (Polynomial.C (-(1 - 2 * δ)⁻¹) + Polynomial.C (2 * (1 - 2 * δ)⁻¹) * Polynomial.X) := rfl

@[simp]
theorem eval_logOneSubChebyshevPoly (δ : ℝ) (n : ℕ) (y : ℝ) :
    (logOneSubChebyshevPoly δ n).eval y =
      (chebyshevApproxPoly (fun x ↦ Real.log (1 - affineToInterval δ x)) n).eval
        (intervalToAffine δ y) := by
  rw [logOneSubChebyshevPoly_def, Polynomial.eval_comp]
  congr 1
  simp [intervalToAffine_def, div_eq_mul_inv]
  ring

/-! ### 3. Three-Term Chebyshev Matrix-Vector Recurrence and Algorithms 1 & 2 -/

/-- Three-term Chebyshev vector recurrence `w_0 = v`, `w_1 = X *ᵥ v`,
`w_{j+2} = 2 X *ᵥ w_{j+1} - w_j` (Section 2.2, following Eq. (2)). -/
noncomputable def chebyshevRecurrenceVec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ℕ → (Fin d → ℝ)
  | 0 => v
  | 1 => X *ᵥ v
  | j + 2 => (2 : ℝ) • (X *ᵥ chebyshevRecurrenceVec X v (j + 1)) -
      chebyshevRecurrenceVec X v j

@[simp]
theorem chebyshevRecurrenceVec_zero {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    chebyshevRecurrenceVec X v 0 = v := rfl

@[simp]
theorem chebyshevRecurrenceVec_one {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    chebyshevRecurrenceVec X v 1 = X *ᵥ v := rfl

@[simp]
theorem chebyshevRecurrenceVec_add_two {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (j : ℕ) :
    chebyshevRecurrenceVec X v (j + 2) =
      (2 : ℝ) • (X *ᵥ chebyshevRecurrenceVec X v (j + 1)) -
        chebyshevRecurrenceVec X v j := rfl

/-- `chebyshevRecurrenceVec X v j` equals `(T_j(X)) *ᵥ v`. -/
theorem chebyshevRecurrenceVec_eq_aeval_mulVec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (j : ℕ) :
    chebyshevRecurrenceVec X v j = (Polynomial.aeval X (Polynomial.Chebyshev.T ℝ j)) *ᵥ v := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · simp
    · simp
    · rw [chebyshevRecurrenceVec_add_two, ih (j + 1) (by omega), ih j (by omega)]
      have hrec : Polynomial.Chebyshev.T ℝ ((j + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (j : ℤ) := by
        simp
      have htwo : (2 : Matrix (Fin d) (Fin d) ℝ) =
          (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext a b; by_cases h : a = b <;> simp [Matrix.ofNat_apply, h]
      rw [hrec, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X, htwo,
        Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.smul_mul,
        Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Inner loop of Algorithm 1 computing `u = ∑_{j=0}^n c_j T_j(X) v` via the three-term
Chebyshev vector recurrence. -/
noncomputable def chebyshevPolyVecMul {d : ℕ} (c : ℕ → ℝ) (n : ℕ) (X : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  ∑ j ∈ Finset.range (n + 1), c j • chebyshevRecurrenceVec X v j

theorem chebyshevPolyVecMul_def {d : ℕ} (c : ℕ → ℝ) (n : ℕ) (X : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    chebyshevPolyVecMul c n X v =
      ∑ j ∈ Finset.range (n + 1), c j • chebyshevRecurrenceVec X v j := rfl

theorem chebyshevPolyVecMul_eq_aeval_mulVec {d : ℕ} (c : ℕ → ℝ) (n : ℕ)
    (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    chebyshevPolyVecMul c n X v =
      (Polynomial.aeval X (∑ j ∈ Finset.range (n + 1), c j • Polynomial.Chebyshev.T ℝ j)) *ᵥ v := by
  rw [chebyshevPolyVecMul_def, map_sum]
  simp_rw [chebyshevRecurrenceVec_eq_aeval_mulVec, map_smul]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Output `Γ` of **Algorithm 1** (`alg1`, Section 3.1) for positive definite `B ∈ ℝ^{d × d}` with
spectrum in `[δ, 1 - δ]`, sample count `m`, polynomial degree `n`, and probing vectors
`v : Fin m → Fin d → ℝ`. -/
noncomputable def alg1Estimate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) (m n : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  let A : Matrix (Fin d) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ) - B
  let A_scaled : Matrix (Fin d) (Fin d) ℝ :=
    (-(1 - 2 * δ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * (1 - 2 * δ)⁻¹) • A
  (m : ℝ)⁻¹ * ∑ q : Fin m,
    dotProduct (v q) (chebyshevPolyVecMul (logOneSubChebyshevCoeff δ n) n A_scaled (v q))

theorem alg1Estimate_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) (m n : ℕ)
    (v : Fin m → Fin d → ℝ) :
    alg1Estimate B δ m n v =
      let A : Matrix (Fin d) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ) - B
      let A_scaled : Matrix (Fin d) (Fin d) ℝ :=
        (-(1 - 2 * δ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * (1 - 2 * δ)⁻¹) • A
      (m : ℝ)⁻¹ * ∑ q : Fin m,
        dotProduct (v q) (chebyshevPolyVecMul (logOneSubChebyshevCoeff δ n) n A_scaled (v q)) := rfl

/-- `alg1Estimate` coincides with the multi-sample Hutchinson trace estimator
`ProbabilityTheory.hutchinsonSampleEst` applied to `(p_n ∘ g⁻¹)(I - B)`. -/
theorem alg1Estimate_eq_hutchinsonSampleEst {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (m n : ℕ) (v : Fin m → Fin d → ℝ) :
    alg1Estimate B δ m n v =
      ProbabilityTheory.hutchinsonSampleEst
        (Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B) (logOneSubChebyshevPoly δ n)) m
        (fun q i (_ : Unit) ↦ v q i) () := by
  rw [alg1Estimate_def, ProbabilityTheory.hutchinsonSampleEst_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [chebyshevPolyVecMul_eq_aeval_mulVec, ProbabilityTheory.hutchinsonEst_def,
    ProbabilityTheory.quadForm_def (n := Fin d) (Ω := Unit)]
  have hC : ∀ r : ℝ,
      Polynomial.aeval (R := ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) - B) (Polynomial.C r) =
        r • (1 : Matrix (Fin d) (Fin d) ℝ) := fun r ↦ by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hpoly :
      Polynomial.aeval
        ((-(1 - 2 * δ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (2 * (1 - 2 * δ)⁻¹) • ((1 : Matrix (Fin d) (Fin d) ℝ) - B))
        (∑ j ∈ Finset.range (n + 1),
          logOneSubChebyshevCoeff δ n j • Polynomial.Chebyshev.T ℝ j) =
      Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B) (logOneSubChebyshevPoly δ n) := by
    rw [logOneSubChebyshevPoly_def, Polynomial.aeval_comp, Polynomial.aeval_add,
      Polynomial.aeval_mul, hC, hC, Polynomial.aeval_X, Matrix.smul_mul, Matrix.one_mul]
    rfl
  rw [hpoly]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Output `Γ` of **Algorithm 2** (`alg2`, Section 3.2) for general non-singular `C ∈ ℝ^{d × d}`
with singular values in `[σ_min, σ_max]`. -/
noncomputable def alg2Estimate {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (σMin σMax : ℝ) (m n : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  let B : Matrix (Fin d) (Fin d) ℝ := (σMin ^ 2 + σMax ^ 2)⁻¹ • (Cᵀ * C)
  let δ : ℝ := σMin ^ 2 / (σMin ^ 2 + σMax ^ 2)
  (alg1Estimate B δ m n v + (d : ℝ) * Real.log (σMin ^ 2 + σMax ^ 2)) / 2

theorem alg2Estimate_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (σMin σMax : ℝ) (m n : ℕ)
    (v : Fin m → Fin d → ℝ) :
    alg2Estimate C σMin σMax m n v =
      let B : Matrix (Fin d) (Fin d) ℝ := (σMin ^ 2 + σMax ^ 2)⁻¹ • (Cᵀ * C)
      let δ : ℝ := σMin ^ 2 / (σMin ^ 2 + σMax ^ 2)
      (alg1Estimate B δ m n v + (d : ℝ) * Real.log (σMin ^ 2 + σMax ^ 2)) / 2 := rfl

/-! ### 4. Bernstein Convergence Parameter and Complexity Functions (Section 3 & 4) -/

/-- Bernstein ellipse convergence parameter `K = (√(2 - δ) + √δ) / (√(2 - δ) - √δ)`
(Section 4.1). -/
noncomputable def bernsteinRateK (δ : ℝ) : ℝ :=
  (Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ)

theorem bernsteinRateK_def (δ : ℝ) :
    bernsteinRateK δ = (Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ) :=
  rfl

/-- Sample complexity bound `ℳ(ε, κ, ζ) = (14 / ε²) (log (1 + κ²))² log (2 / ζ)`
from Theorem 2 (Section 3.2). -/
noncomputable def sampleComplexityM (ε κ ζ : ℝ) : ℝ :=
  (14 / ε ^ 2) * (Real.log (1 + κ ^ 2)) ^ 2 * Real.log (2 / ζ)

theorem sampleComplexityM_def (ε κ ζ : ℝ) :
    sampleComplexityM ε κ ζ = (14 / ε ^ 2) * (Real.log (1 + κ ^ 2)) ^ 2 * Real.log (2 / ζ) := rfl

/-- Polynomial degree bound `𝒩(ε, κ)` from Theorem 2 (Section 3.2). -/
noncomputable def degreeComplexityN (ε κ : ℝ) : ℝ :=
  Real.log ((20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
    (Real.log (1 + κ ^ 2) * Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ)))) /
    Real.log ((Real.sqrt (2 * κ ^ 2 + 1) + 1) / (Real.sqrt (2 * κ ^ 2 + 1) - 1))

theorem degreeComplexityN_def (ε κ : ℝ) :
    degreeComplexityN ε κ =
      Real.log ((20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
        (Real.log (1 + κ ^ 2) * Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ)))) /
        Real.log ((Real.sqrt (2 * κ ^ 2 + 1) + 1) / (Real.sqrt (2 * κ ^ 2 + 1) - 1)) := rfl

end Papers.arxiv_1503_06394

end
