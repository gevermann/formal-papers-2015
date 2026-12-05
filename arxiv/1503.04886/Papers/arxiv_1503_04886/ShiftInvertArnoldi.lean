module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ting-ting Feng, Gang Wu, and Yimin Wei,
"Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential", arXiv:1503.04886 (v1),
https://arxiv.org/abs/1503.04886. Original paper copyright (c) 2015 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Papers.arxiv_1503_04886.GSFStability

/-!
# Exact and Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponentials

Formalization of Section 2 and Section 3.2 of Feng, Wu, and Wei (`arXiv:1503.04886v1`), connecting
Gohberg--Semencul Toeplitz system errors to the ODE residual of the shift-and-invert Arnoldi
approximation `y_m(t) = V_m u_m(t)` for `y(t) = exp(-t A) v`:

1. **Exact ODE derivative and shift-and-invert Arnoldi residual**: time derivatives
   `deriv (arnoldiExpCoeff γ H β) t` and `deriv (arnoldiExpApprox V γ H β) t`, the exact residual
   identity `r_m(t) = ((h_{m+1,m} / γ) e_{m-1}ᵀ H_m⁻¹ u_m(t)) • (I + γ A) v_{m+1}`, and its
   Euclidean 2-norm formula.
2. **Backward operator perturbation and computed residual**: rewriting the inexact shift-and-invert
   Arnoldi relation via `G = -(1/γ)(I + γ A) F_m H̃_m⁻¹ V_mᵀ` as
   `(A + G) V_m = V_m ((1/γ)(H̃_m⁻¹ - I)) - (h̃_{m+1,m} / γ)(I + γ A) v_{m+1} e_{m-1}ᵀ H̃_m⁻¹`,
   evaluating `r^{comp}(t)` and `‖r^{comp}(t)‖₂`, and identifying
   `r^{real}(t) - r^{comp}(t) = G V_m u_m(t) = -(1/γ)(I + γ A) F_m H̃_m⁻¹ u_m(t)`.
3. **Residual-discrepancy bounds and stopping criterion**: bounding each column error
   `f_j = T̃⁻¹ v_j - T⁻¹ v_j` and `‖F_m H̃_m⁻¹ u_m(t)‖₂`, proving both the exact non-asymptotic
   bound and the `ε̃ ≤ ε` stopping-criterion theorem
   (`‖r^{real} - r^{comp}‖₂ ≤ (1 + ε + ε² / 3) tolExp`), together with the GSF-condition-number
   reformulation of the stopping threshold.
4. **Intended-domain joint non-vacuity witness**: an explicit non-symmetric `3 × 3` real Toeplitz
   matrix `A`, shift `γ = 1`, step `m = 1`, exact/perturbed GSF boundary solves `x, y, x̃, ỹ`, and
   nontrivial inexact shift-and-invert Arnoldi data (`F ≠ 0`, `hSub ≠ 0`) simultaneously inhabiting
   all main-theorem hypotheses.

## Main declarations

- `Papers.arxiv_1503_04886.hasDerivAt_arnoldiExpCoeff`,
  `Papers.arxiv_1503_04886.deriv_arnoldiExpCoeff`,
  `Papers.arxiv_1503_04886.hasDerivAt_arnoldiExpApprox`,
  `Papers.arxiv_1503_04886.deriv_arnoldiExpApprox`.
- `Papers.arxiv_1503_04886.arnoldiExpResidual_eq_exact`,
  `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_eq_exact`,
  `Papers.arxiv_1503_04886.shiftInvertMatrix_inv_eq_gsfInv`.
- `Papers.arxiv_1503_04886.add_inexactShiftInvertPerturb_mul`,
  `Papers.arxiv_1503_04886.inexactArnoldiComputedResidual_eq`,
  `Papers.arxiv_1503_04886.norm_inexactArnoldiComputedResidual_eq`,
  `Papers.arxiv_1503_04886.arnoldiExpResidual_sub_computed_eq`,
  `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le`.
- `Papers.arxiv_1503_04886.norm_gsf_inexact_col_le`,
  `Papers.arxiv_1503_04886.norm_mulVec_le_max_col_mul_sqrt`,
  `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_gsf`,
  `Papers.arxiv_1503_04886.inexactArnoldiTolerance_eq_gsf`,
  `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance`,
  `Papers.arxiv_1503_04886.norm_arnoldiExpResidual_sub_computed_le_add_higher_order`.
- `Papers.arxiv_1503_04886.exists_nondegenerate_inexact_shift_invert_arnoldi_witness`.

## Source correspondence

Corresponds to `arXiv:1503.04886v1`, Sections 2 & 3.2:
- Eqs. (2.1)–(2.4) and unnumbered Section 2 displays:
  `deriv_arnoldiExpCoeff`, `deriv_arnoldiExpApprox`, `arnoldiExpResidual_eq_exact`,
  `norm_arnoldiExpResidual_eq_exact`, `shiftInvertMatrix_inv_eq_gsfInv`.
- Eq. (3.24) and Lemma 3.1 / Eq. (3.25): `add_inexactShiftInvertPerturb_mul`.
- Eqs. (3.26)–(3.29): `inexactArnoldiComputedResidual_eq`,
  `norm_inexactArnoldiComputedResidual_eq`, `arnoldiExpResidual_sub_computed_eq`,
  `norm_arnoldiExpResidual_sub_computed_le`.
- Eqs. (3.30)–(3.31) and following unnumbered display:
  `norm_gsf_inexact_col_le`, `norm_mulVec_le_max_col_mul_sqrt`,
  `norm_arnoldiExpResidual_sub_computed_le_gsf`.
- Theorem 3.3 / Eq. (3.32) and Remark 3.3 / Eq. (3.33):
  `inexactArnoldiTolerance_eq_gsf`,
  `norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance`,
  `norm_arnoldiExpResidual_sub_computed_le_add_higher_order`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_1503_04886

/-! ### 1. Time Derivatives of the Projected Exponential and Exact Section 2 Residual -/

section ExactShiftInvertCurve

open scoped Matrix.Norms.Operator

/-- Exact GSF representation of `(I + γ A)⁻¹` when `A` is Toeplitz, `I + γ A` is invertible,
`(I + γ A) x = e₀`, `(I + γ A) y = e_{n-1}`, and `x 0 ≠ 0`. -/
theorem shiftInvertMatrix_inv_eq_gsfInv {n : ℕ} [NeZero n] {γ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsToeplitz) (hU : IsUnit (shiftInvertMatrix γ A))
    {x y : Fin n → ℝ} (hx : shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1)
    (hy : shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin n).rev 1) (hx0 : x 0 ≠ 0) :
    (shiftInvertMatrix γ A)⁻¹ = gsfInv x y :=
  (isToeplitz_shiftInvertMatrix γ hA).inv_eq_gsfInv hU hx hy hx0

/-- Time derivative of the compressed exponential vector `u_m(t)`:
`HasDerivAt (arnoldiExpCoeff γ H β) (-(γ⁻¹ • (H⁻¹ - 1)).toEuclideanLin (u_m t)) t`. -/
theorem hasDerivAt_arnoldiExpCoeff {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    HasDerivAt (arnoldiExpCoeff γ H β)
      ((-(γ⁻¹ • (H⁻¹ - 1))).toEuclideanLin (arnoldiExpCoeff γ H β t)) t := by
  let M : Matrix (Fin m) (Fin m) ℝ := -(γ⁻¹ • (H⁻¹ - 1))
  let v₀ : Fin m → ℝ := β • Pi.single 0 1
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ WithLp.toLp 2 (X *ᵥ v₀)
        map_add' := fun X Y ↦ by apply WithLp.ofLp_injective 2; simp [add_mulVec]
        map_smul' := fun c X ↦ by apply WithLp.ofLp_injective 2; simp [smul_mulVec] }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t :=
    hasDerivAt_exp_smul_const' M t
  have hcomp : HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp (s • M)))
      (L (M * NormedSpace.exp (t • M))) t :=
    HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt hexp
  have hfun : (fun s : ℝ ↦ L (NormedSpace.exp (s • M))) = arnoldiExpCoeff γ H β := by
    ext s i
    simp [L, M, v₀, arnoldiExpCoeff_def, div_eq_mul_inv, mul_smul, neg_smul]
  have hval : L (M * NormedSpace.exp (t • M)) = M.toEuclideanLin (arnoldiExpCoeff γ H β t) := by
    apply WithLp.ofLp_injective 2
    have hts : -(t / γ) • (H⁻¹ - 1) = t • M := by
      simp [M, div_eq_mul_inv, mul_smul, neg_smul]
    simp [L, v₀, toLpLin_apply, arnoldiExpCoeff_ofLp, hts, mulVec_mulVec]
  rwa [hfun, hval] at hcomp

/-- Explicit formula for `deriv (arnoldiExpCoeff γ H β) t`:
`u_m'(t) = -(γ⁻¹ • (H⁻¹ - I)) u_m(t)`. -/
theorem deriv_arnoldiExpCoeff {m : ℕ} [NeZero m] (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    deriv (arnoldiExpCoeff γ H β) t =
      (-(γ⁻¹ • (H⁻¹ - 1))).toEuclideanLin (arnoldiExpCoeff γ H β t) :=
  (hasDerivAt_arnoldiExpCoeff γ H β t).deriv

/-- Time derivative of `y_m(t) = V_m u_m(t)`:
`HasDerivAt (arnoldiExpApprox V γ H β) (V.toEuclideanLin (u_m'(t))) t`. -/
theorem hasDerivAt_arnoldiExpApprox {I : Type*} [Finite I] {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    let _ := Fintype.ofFinite I
    HasDerivAt (arnoldiExpApprox V γ H β)
      (V.toEuclideanLin ((-(γ⁻¹ • (H⁻¹ - 1))).toEuclideanLin (arnoldiExpCoeff γ H β t))) t := by
  let _ := Fintype.ofFinite I
  let LV : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ I :=
    LinearMap.toContinuousLinearMap V.toEuclideanLin
  exact HasFDerivAt.comp_hasDerivAt t LV.hasFDerivAt (hasDerivAt_arnoldiExpCoeff γ H β t)

/-- Explicit formula for `deriv (arnoldiExpApprox V γ H β) t`:
`y_m'(t) = V_m u_m'(t) = -V_m ((1/γ)(H_m⁻¹ - I)) u_m(t)`. -/
theorem deriv_arnoldiExpApprox {I : Type*} [Finite I] {m : ℕ} [NeZero m]
    (V : Matrix I (Fin m) ℝ) (γ : ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    let _ := Fintype.ofFinite I
    deriv (arnoldiExpApprox V γ H β) t =
      V.toEuclideanLin ((-(γ⁻¹ • (H⁻¹ - 1))).toEuclideanLin (arnoldiExpCoeff γ H β t)) := by
  let _ := Fintype.ofFinite I
  exact (hasDerivAt_arnoldiExpApprox V γ H β t).deriv

end ExactShiftInvertCurve

section ExactShiftInvertArnoldi

/-- Algebraic rewriting of an `m`-step inexact shift-and-invert Arnoldi decomposition
`(I + γ A)⁻¹ V_m + F_m = V_m H̃_m + h̃_{m+1,m} v_{m+1} e_{m-1}ᵀ`: when `γ ≠ 0`, `I + γ A` is
invertible, and `H̃_m` is invertible,
`(A + G) V_m = V_m (γ⁻¹ • (H̃_m⁻¹ - I)) - (h̃_{m+1,m} / γ) • (I + γ A) v_{m+1} e_{m-1}ᵀ H̃_m⁻¹`
where `G = inexactShiftInvertPerturb γ A V F H`. -/
theorem add_inexactShiftInvertPerturb_mul {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix I I ℝ} (hTA : IsUnit (shiftInvertMatrix γ A))
    {V F : Matrix I (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (hArn : IsInexactShiftInvertArnoldi γ A V F H hSub vNext) :
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0
    (A + inexactShiftInvertPerturb γ A V F H) * V =
      V * (γ⁻¹ • (H⁻¹ - 1)) - (γ⁻¹ • (shiftInvertMatrix γ A * R * H⁻¹)) := by
  intro R
  have hdetT : IsUnit (shiftInvertMatrix γ A).det :=
    (shiftInvertMatrix γ A).isUnit_iff_isUnit_det.mp hTA
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have hVtV : Vᵀ * V = 1 := by simpa [conjTranspose_eq_transpose_of_trivial] using hArn.1
  have hrel : (shiftInvertMatrix γ A)⁻¹ * V + F = V * H + R := hArn.2.2.2.2
  have hmulT : V + shiftInvertMatrix γ A * F =
      shiftInvertMatrix γ A * V * H + shiftInvertMatrix γ A * R := by
    have h1 := congrArg (shiftInvertMatrix γ A * ·) hrel
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc,
      mul_nonsing_inv (shiftInvertMatrix γ A) hdetT, Matrix.one_mul,
      ← Matrix.mul_assoc] at h1
    exact h1
  have hmulH : V * H⁻¹ + shiftInvertMatrix γ A * F * H⁻¹ =
      shiftInvertMatrix γ A * V + shiftInvertMatrix γ A * R * H⁻¹ := by
    have h2 := congrArg (· * H⁻¹) hmulT
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (shiftInvertMatrix γ A * V) H H⁻¹,
      mul_nonsing_inv H hdetH, Matrix.mul_one] at h2
    exact h2
  have hTV : shiftInvertMatrix γ A * V = V + γ • (A * V) := by
    rw [shiftInvertMatrix_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hGV : inexactShiftInvertPerturb γ A V F H * V =
      -(γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹)) := by
    rw [inexactShiftInvertPerturb_def, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_assoc (shiftInvertMatrix γ A * F * H⁻¹) Vᵀ V, hVtV, Matrix.mul_one]
  have hγ_AV : γ • (A * V) =
      V * (H⁻¹ - 1) + shiftInvertMatrix γ A * F * H⁻¹ - shiftInvertMatrix γ A * R * H⁻¹ := by
    rw [hTV] at hmulH
    calc γ • (A * V)
        = (V + γ • (A * V) + shiftInvertMatrix γ A * R * H⁻¹) - V -
            shiftInvertMatrix γ A * R * H⁻¹ := by abel
      _ = (V * H⁻¹ + shiftInvertMatrix γ A * F * H⁻¹) - V -
            shiftInvertMatrix γ A * R * H⁻¹ := by rw [hmulH]
      _ = V * (H⁻¹ - 1) + shiftInvertMatrix γ A * F * H⁻¹ -
            shiftInvertMatrix γ A * R * H⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_one]; abel
  have hAV : A * V =
      γ⁻¹ • (V * (H⁻¹ - 1)) + γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹) -
        γ⁻¹ • (shiftInvertMatrix γ A * R * H⁻¹) := by
    calc A * V = γ⁻¹ • (γ • (A * V)) := by rw [inv_smul_smul₀ hγ]
      _ = γ⁻¹ • (V * (H⁻¹ - 1) + shiftInvertMatrix γ A * F * H⁻¹ -
            shiftInvertMatrix γ A * R * H⁻¹) := by rw [hγ_AV]
      _ = γ⁻¹ • (V * (H⁻¹ - 1)) + γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹) -
            γ⁻¹ • (shiftInvertMatrix γ A * R * H⁻¹) := by rw [smul_sub, smul_add]
  rw [Matrix.add_mul, hAV, hGV, Matrix.mul_smul]
  abel

private lemma rankOneLast_mul_mulVec {I : Type*} {m : ℕ} [NeZero m]
    (hSub : ℝ) (vNext : EuclideanSpace ℝ I) (H : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    let R : Matrix I (Fin m) ℝ := Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0
    (R * H⁻¹) *ᵥ u.ofLp = (hSub * (H⁻¹ *ᵥ u.ofLp) (0 : Fin m).rev) • vNext.ofLp := by
  intro R
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [← mulVec_mulVec]
  ext i
  simp only [mulVec, dotProduct, R, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hlast : ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 := by simp
    have hrev : (0 : Fin (k + 1)).rev = Fin.last k := Fin.ext (by simp)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlast).elim, hrev]
    ring
  · intro j _ hj
    have hj_ne : ¬ ((j : ℕ) + 1 = k + 1) := fun h ↦ hj (Fin.ext (by simp; omega))
    rw [ite_eq_right_iff.mpr fun h ↦ (hj_ne h).elim, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Computed residual formula**: for any `m`-step inexact shift-and-invert
Arnoldi decomposition (`m ≥ 1`) with `γ ≠ 0`, `I + γ A` invertible, and `H̃_m` invertible,
`r^{comp}(t) = ((h̃_{m+1,m} / γ) * (H̃_m⁻¹ *ᵥ u_m(t))_{m-1}) • (I + γ A) v_{m+1}`. -/
theorem inexactArnoldiComputedResidual_eq {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix I I ℝ}
    (hTA : IsUnit (shiftInvertMatrix γ A)) {V F : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (hArn : IsInexactShiftInvertArnoldi γ A V F H hSub vNext) (β t : ℝ) :
    inexactArnoldiComputedResidual A V F γ H β t =
      ((hSub / γ) * (H⁻¹ *ᵥ (arnoldiExpCoeff γ H β t).ofLp) (0 : Fin m).rev) •
        (shiftInvertMatrix γ A).toEuclideanLin vNext := by
  have hderiv : deriv (arnoldiExpApprox V γ H β) t =
      V.toEuclideanLin ((-(γ⁻¹ • (H⁻¹ - 1))).toEuclideanLin (arnoldiExpCoeff γ H β t)) := by
    let LV : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ I :=
      LinearMap.toContinuousLinearMap V.toEuclideanLin
    exact (HasFDerivAt.comp_hasDerivAt t LV.hasFDerivAt
      (hasDerivAt_arnoldiExpCoeff γ H β t)).deriv
  rw [inexactArnoldiComputedResidual_def, hderiv, arnoldiExpApprox_def]
  have hrew := add_inexactShiftInvertPerturb_mul hγ hTA hH hArn
  apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, toLpLin_apply,
    mulVec_mulVec]
  rw [hrew, Matrix.mul_neg]
  simp only [sub_mulVec, smul_mulVec, neg_mulVec]
  have hrank := rankOneLast_mul_mulVec hSub vNext H (arnoldiExpCoeff γ H β t)
  have hassoc :
      (shiftInvertMatrix γ A *
          (Matrix.of fun i (j : Fin m) ↦
            if (j : ℕ) + 1 = m then hSub * vNext.ofLp i else 0) * H⁻¹) *ᵥ
        (arnoldiExpCoeff γ H β t).ofLp =
      (hSub * (H⁻¹ *ᵥ (arnoldiExpCoeff γ H β t).ofLp) (0 : Fin m).rev) •
        (shiftInvertMatrix γ A *ᵥ vNext.ofLp) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, hrank, mulVec_smul]
  rw [hassoc]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **Euclidean 2-norm of the computed residual**:
`‖r^{comp}(t)‖₂ = |(h̃_{m+1,m} / γ) * (H̃_m⁻¹ u_m(t))_{m-1}| * ‖(I + γ A) v_{m+1}‖₂`. -/
theorem norm_inexactArnoldiComputedResidual_eq {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix I I ℝ}
    (hTA : IsUnit (shiftInvertMatrix γ A)) {V F : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (hArn : IsInexactShiftInvertArnoldi γ A V F H hSub vNext) (β t : ℝ) :
    ‖inexactArnoldiComputedResidual A V F γ H β t‖ =
      |(hSub / γ) * (H⁻¹ *ᵥ (arnoldiExpCoeff γ H β t).ofLp) (0 : Fin m).rev| *
        ‖(shiftInvertMatrix γ A).toEuclideanLin vNext‖ := by
  rw [inexactArnoldiComputedResidual_eq hγ hTA hH hArn β t, norm_smul, Real.norm_eq_abs]

/-- **Exact shift-and-invert Arnoldi ODE residual formula**: for an exact
`m`-step shift-and-invert Arnoldi decomposition `((I + γ A)⁻¹).IsArnoldiDecomp V H hSub vNext`
with `γ ≠ 0`, `I + γ A` invertible, and `H` invertible,
`r_m(t) = ((h_{m+1,m} / γ) * (H⁻¹ u_m(t))_{m-1}) • (I + γ A) v_{m+1}`. -/
theorem arnoldiExpResidual_eq_exact {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix I I ℝ}
    (hTA : IsUnit (shiftInvertMatrix γ A)) {V : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (hArn : ((shiftInvertMatrix γ A)⁻¹).IsArnoldiDecomp V H hSub vNext) (β t : ℝ) :
    arnoldiExpResidual A V γ H β t =
      ((hSub / γ) * (H⁻¹ *ᵥ (arnoldiExpCoeff γ H β t).ofLp) (0 : Fin m).rev) •
        (shiftInvertMatrix γ A).toEuclideanLin vNext := by
  have hinex : IsInexactShiftInvertArnoldi γ A V 0 H hSub vNext :=
    (isInexactShiftInvertArnoldi_zero_iff γ A V H hSub vNext).mpr hArn
  simpa only [inexactArnoldiComputedResidual_zero_error] using
    inexactArnoldiComputedResidual_eq hγ hTA hH hinex β t

/-- **Exact shift-and-invert Arnoldi residual 2-norm formula**:
`‖r_m(t)‖₂ = |(h_{m+1,m} / γ) * (H⁻¹ u_m(t))_{m-1}| * ‖(I + γ A) v_{m+1}‖₂`. -/
theorem norm_arnoldiExpResidual_eq_exact {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix I I ℝ}
    (hTA : IsUnit (shiftInvertMatrix γ A)) {V : Matrix I (Fin m) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {hSub : ℝ} {vNext : EuclideanSpace ℝ I}
    (hArn : ((shiftInvertMatrix γ A)⁻¹).IsArnoldiDecomp V H hSub vNext) (β t : ℝ) :
    ‖arnoldiExpResidual A V γ H β t‖ =
      |(hSub / γ) * (H⁻¹ *ᵥ (arnoldiExpCoeff γ H β t).ofLp) (0 : Fin m).rev| *
        ‖(shiftInvertMatrix γ A).toEuclideanLin vNext‖ := by
  rw [arnoldiExpResidual_eq_exact hγ hTA hH hArn β t, norm_smul, Real.norm_eq_abs]

end ExactShiftInvertArnoldi

/-! ### 2. Real vs Computed Residual Discrepancy and Stopping Criterion -/

section ResidualDiscrepancyAndStopping

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_pos_of_isUnit {k : ℕ} [NeZero k] {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M) : 0 < ‖M‖ := by
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single 0 1
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  have hne : M *ᵥ e0.ofLp ≠ 0 := by
    intro h0
    have h1 : (M⁻¹ * M) *ᵥ e0.ofLp = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    rw [nonsing_inv_mul M hdet, one_mulVec] at h1
    have hc := congr_fun h1 0
    simp [e0, EuclideanSpace.single] at hc
  have hpos : 0 < ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (M *ᵥ e0.ofLp)‖ :=
    norm_pos_iff.mpr fun hz ↦ hne (congrArg (WithLp.ofLp (p := 2)) hz)
  have hmul := M.l2_opNorm_mulVec e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [he0, mul_one] at hmul
  exact lt_of_lt_of_le hpos hmul

private lemma l2_opNorm_inv_pos_of_isUnit {k : ℕ} [NeZero k] {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M) : 0 < ‖M⁻¹‖ := by
  have hdet := M.isUnit_iff_isUnit_det.mp hM
  have hMinv : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹, M, nonsing_inv_mul M hdet, mul_nonsing_inv M hdet⟩, rfl⟩
  exact l2_opNorm_pos_of_isUnit hMinv

/-- **Exact residual-discrepancy vector identity**: when `V` has orthonormal columns
(`Vᴴ * V = 1`),
`r^{real}(t) - r^{comp}(t) = G V u_m(t) = -(1 / γ) • (I + γ A) F_m H̃_m⁻¹ u_m(t)`. -/
theorem arnoldiExpResidual_sub_computed_eq {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {V : Matrix I (Fin m) ℝ} (hV : Vᴴ * V = 1)
    (A : Matrix I I ℝ) (F : Matrix I (Fin m) ℝ) (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t =
      (inexactShiftInvertPerturb γ A V F H).toEuclideanLin (arnoldiExpApprox V γ H β t) ∧
    arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t =
      -(γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)) := by
  have hVtV : Vᵀ * V = 1 := by simpa [conjTranspose_eq_transpose_of_trivial] using hV
  have h1 :
      arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t =
        (inexactShiftInvertPerturb γ A V F H).toEuclideanLin (arnoldiExpApprox V γ H β t) := by
    rw [arnoldiExpResidual_def, inexactArnoldiComputedResidual_def, map_add, LinearMap.add_apply]
    abel
  refine ⟨h1, ?_⟩
  rw [h1, arnoldiExpApprox_def]
  have hGV : inexactShiftInvertPerturb γ A V F H * V =
      -(γ⁻¹ • (shiftInvertMatrix γ A * F * H⁻¹)) := by
    rw [inexactShiftInvertPerturb_def, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_assoc (shiftInvertMatrix γ A * F * H⁻¹) Vᵀ V, hVtV, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  simp only [toLpLin_apply, mulVec_mulVec, hGV, WithLp.ofLp_neg, WithLp.ofLp_smul,
    neg_mulVec, smul_mulVec]

/-- **Operator-norm residual-discrepancy bound**:
`‖r^{real}(t) - r^{comp}(t)‖₂ ≤ |1 / γ| * ‖I + γ A‖₂ * ‖F_m H̃_m⁻¹ u_m(t)‖₂`. -/
theorem norm_arnoldiExpResidual_sub_computed_le {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] {V : Matrix I (Fin m) ℝ} (hV : Vᴴ * V = 1)
    (A : Matrix I I ℝ) (F : Matrix I (Fin m) ℝ) (γ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖ ≤
      |1 / γ| * ‖shiftInvertMatrix γ A‖ *
        ‖(F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖ := by
  rw [(arnoldiExpResidual_sub_computed_eq hV A F γ H β t).2, norm_neg, norm_smul, Real.norm_eq_abs,
    one_div]
  have hmul :
      ‖(shiftInvertMatrix γ A * F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖ ≤
        ‖shiftInvertMatrix γ A‖ * ‖(F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖ := by
    rw [Matrix.mul_assoc]
    simpa [toLpLin_apply] using
      (shiftInvertMatrix γ A).l2_opNorm_mulVec
        ((F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t))
  calc |γ⁻¹| * ‖(shiftInvertMatrix γ A * F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖
      ≤ |γ⁻¹| * (‖shiftInvertMatrix γ A‖ *
          ‖(F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖) :=
        mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
    _ = |γ⁻¹| * ‖shiftInvertMatrix γ A‖ *
          ‖(F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t)‖ := (mul_assoc _ _ _).symm

/-- Orthonormal-column norm property: if `Vᴴ * V = 1`, every column `j` of `V` has Euclidean 2-norm
equal to `1`. -/
theorem norm_col_eq_one_of_conjTranspose_mul_self {I : Type*} [Fintype I]
    {m : ℕ} {V : Matrix I (Fin m) ℝ} (hV : Vᴴ * V = 1) (j : Fin m) :
    ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1 := by
  have hjj := congr_fun (congr_fun hV j) j
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.one_apply_eq] at hjj
  have hsq : ‖(WithLp.toLp 2 (fun i ↦ V i j) : EuclideanSpace ℝ I)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [sq] using hjj
  have hnn : 0 ≤ ‖(WithLp.toLp 2 (fun i ↦ V i j) : EuclideanSpace ℝ I)‖ := norm_nonneg _
  nlinarith

/-- **Column-error bound for inexact GSF products**: if `F_m` has columns
`f_j = T̃⁻¹ v_j - T⁻¹ v_j` where `T = I + γ A` is Toeplitz and invertible, `V_m` has orthonormal
columns, `x 0 ≠ 0`, `‖x̃ - x‖₁ / ‖x‖₁ ≤ ε`, and `‖ỹ - y‖₁ / ‖y‖₁ ≤ ε`, then every column `f_j`
satisfies `‖f_j‖₂ ≤ |2 / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * ‖x‖₁ * ‖y‖₁`. -/
theorem norm_gsf_inexact_col_le {n m : ℕ} [NeZero n] {γ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsToeplitz) (hTA : IsUnit (shiftInvertMatrix γ A))
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : Vᴴ * V = 1)
    {x y xTilde yTilde : Fin n → ℝ}
    (hx : shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1)
    (hy : shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) (j : Fin m) :
    let F := (gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹) * V
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    ‖WithLp.toLp 2 (fun i ↦ F i j)‖ ≤
      |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := by
  intro F εTilde
  let D : Matrix (Fin n) (Fin n) ℝ := gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹
  let vj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ V i j)
  have hvj : ‖vj‖ = 1 := norm_col_eq_one_of_conjTranspose_mul_self hV j
  have hcol : WithLp.toLp 2 (fun i ↦ F i j) = D.toEuclideanLin vj := by
    apply WithLp.ofLp_injective 2
    ext i
    have hFD : F = D * V := rfl
    simp [hFD, vj, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol]
  have hop : ‖D.toEuclideanLin vj‖ ≤ ‖(shiftInvertMatrix γ A)⁻¹ - gsfInv xTilde yTilde‖ := by
    have hmul := D.l2_opNorm_mulVec vj
    have hnormD : ‖D‖ = ‖(shiftInvertMatrix γ A)⁻¹ - gsfInv xTilde yTilde‖ :=
      norm_sub_rev (gsfInv xTilde yTilde) (shiftInvertMatrix γ A)⁻¹
    rw [hvj, mul_one, hnormD] at hmul
    exact hmul
  exact hop.trans
    (l2_opNorm_inv_sub_gsfInv_le (isToeplitz_shiftInvertMatrix γ hA) hTA hx hy hx0 hx_err hy_err)

/-- **Column-sum Cauchy--Schwarz bound**: if every column `j` of `F : Matrix (Fin n) (Fin m) ℝ`
has Euclidean 2-norm at most `C ≥ 0`, then for every `w : EuclideanSpace ℝ (Fin m)`,
`‖F.toEuclideanLin w‖₂ ≤ C * l1Norm w ≤ C * √m * ‖w‖₂`. -/
theorem norm_mulVec_le_max_col_mul_sqrt {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin m, ‖(WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n))‖ ≤ C)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖F.toEuclideanLin w‖ ≤ C * l1Norm w.ofLp ∧
      C * l1Norm w.ofLp ≤ C * Real.sqrt m * ‖w‖ := by
  have hdecomp : F.toEuclideanLin w =
      ∑ j : Fin m, w.ofLp j • (WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [toLpLin_apply, mulVec, dotProduct, mul_comm]
  have h1 : ‖F.toEuclideanLin w‖ ≤ C * l1Norm w.ofLp := by
    rw [hdecomp]
    calc ‖∑ j : Fin m,
            w.ofLp j • (WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n))‖
        ≤ ∑ j : Fin m,
            ‖w.ofLp j • (WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin m,
            |w.ofLp j| * ‖(WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n))‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin m, |w.ofLp j| * C :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
      _ = C * l1Norm w.ofLp := by rw [l1Norm_def, ← Finset.sum_mul, mul_comm]
  have h2 : C * l1Norm w.ofLp ≤ C * Real.sqrt m * ‖w‖ := by
    have hcs : l1Norm w.ofLp ≤ Real.sqrt m * ‖w‖ := by
      have h := PiLp.sum_norm_le_sqrt_card_mul_norm w
      rw [Fintype.card_fin] at h
      simpa [l1Norm_def] using h
    calc C * l1Norm w.ofLp ≤ C * (Real.sqrt m * ‖w‖) := mul_le_mul_of_nonneg_left hcs hC
      _ = C * Real.sqrt m * ‖w‖ := (mul_assoc _ _ _).symm
  exact ⟨h1, h2⟩

/-- **Exact non-asymptotic inexact shift-and-invert residual bound**:
for `F_m = (T̃⁻¹ - T⁻¹) V_m` with `T = I + γ A` invertible Toeplitz, `V_mᴴ V_m = 1`, `x 0 ≠ 0`,
and `‖x̃ - x‖₁ / ‖x‖₁ ≤ ε`, `‖ỹ - y‖₁ / ‖y‖₁ ≤ ε`,
`‖r^{real}(t) - r^{comp}(t)‖₂ ≤`
`|1/γ| ‖I + γ A‖₂ |2 / x 0| [ε + (ε + (1+ε)ε̃)(1+ε)] ‖x‖₁ ‖y‖₁ √m ‖H̃_m⁻¹‖₂ ‖u_m(t)‖₂`. -/
theorem norm_arnoldiExpResidual_sub_computed_le_gsf {n m : ℕ} [NeZero n] [NeZero m]
    {γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsToeplitz)
    (hTA : IsUnit (shiftInvertMatrix γ A))
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : Vᴴ * V = 1)
    {x y xTilde yTilde : Fin n → ℝ}
    (hx : shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1)
    (hy : shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε)
    (H : Matrix (Fin m) (Fin m) ℝ) (β t : ℝ) :
    let F := (gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹) * V
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖ ≤
      |1 / γ| * ‖shiftInvertMatrix γ A‖ *
        (|2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y) *
        Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := by
  intro F εTilde
  set C : ℝ := |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y
  have hcol : ∀ j : Fin m, ‖(WithLp.toLp 2 (fun i ↦ F i j) : EuclideanSpace ℝ (Fin n))‖ ≤ C :=
    fun j ↦ norm_gsf_inexact_col_le hA hTA hV hx hy hx0 hx_err hy_err j
  have hC : 0 ≤ C := (norm_nonneg _).trans (hcol 0)
  let w : EuclideanSpace ℝ (Fin m) := H⁻¹.toEuclideanLin (arnoldiExpCoeff γ H β t)
  have hw_eq : (F * H⁻¹).toEuclideanLin (arnoldiExpCoeff γ H β t) = F.toEuclideanLin w := by
    apply WithLp.ofLp_injective 2
    simp [w, toLpLin_apply, mulVec_mulVec]
  have hw_norm : ‖w‖ ≤ ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := by
    simpa [w, toLpLin_apply] using H⁻¹.l2_opNorm_mulVec (arnoldiExpCoeff γ H β t)
  have hFw : ‖F.toEuclideanLin w‖ ≤ C * Real.sqrt m * (‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖) := by
    have hcs := norm_mulVec_le_max_col_mul_sqrt F hC hcol w
    exact (hcs.1.trans hcs.2).trans
      (mul_le_mul_of_nonneg_left hw_norm (mul_nonneg hC (Real.sqrt_nonneg m)))
  have hbase := norm_arnoldiExpResidual_sub_computed_le hV A F γ H β t
  rw [hw_eq] at hbase
  calc ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖
      ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ * ‖F.toEuclideanLin w‖ := hbase
    _ ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (C * Real.sqrt m * (‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖)) :=
        mul_le_mul_of_nonneg_left hFw (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = |1 / γ| * ‖shiftInvertMatrix γ A‖ * C *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := by ring

/-- **Equivalence of the two stopping-threshold formulas**:
whenever `I + γ A` is invertible, `inexactArnoldiTolerance = inexactArnoldiToleranceGSF`. -/
theorem inexactArnoldiTolerance_eq_gsf {n m : ℕ} [NeZero n] [NeZero m]
    {γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hTA : IsUnit (shiftInvertMatrix γ A))
    (x y : Fin n → ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (β t tolExp : ℝ) :
    inexactArnoldiTolerance γ A x y H β t tolExp =
      inexactArnoldiToleranceGSF γ A x y H β t tolExp := by
  have hT1_ne : maxColL1Norm (shiftInvertMatrix γ A) ≠ 0 := by
    intro h0
    have h1 : 1 ≤ (shiftInvertMatrix γ A).l1CondNumber := one_le_l1CondNumber hTA
    rw [l1CondNumber_def, h0, zero_mul] at h1
    linarith
  rw [inexactArnoldiTolerance_def, inexactArnoldiToleranceGSF_def, gsfCondNumber_def]
  by_cases hx0 : |x 0| / l1Norm x = 0
  · simp [hx0]
  · by_cases hy0 : l1Norm y = 0
    · simp [hy0]
    · field_simp [hT1_ne, hx0, hy0]

private lemma gsf_poly_le_cubic {ε εTilde : ℝ} (hε : 0 ≤ ε) (hεTilde : εTilde ≤ ε) :
    ε + (ε + (1 + ε) * εTilde) * (1 + ε) ≤ 3 * ε + 3 * ε ^ 2 + ε ^ 3 := by
  have hmul1 : (1 + ε) * εTilde ≤ (1 + ε) * ε :=
    mul_le_mul_of_nonneg_left hεTilde (by linarith)
  have hmul2 : (ε + (1 + ε) * εTilde) * (1 + ε) ≤ (ε + (1 + ε) * ε) * (1 + ε) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hexp : ε + (ε + (1 + ε) * ε) * (1 + ε) = 3 * ε + 3 * ε ^ 2 + ε ^ 3 := by ring
  linarith

/-- **Stopping-criterion theorem for inexact shift-and-invert Arnoldi** (multiplicative
`1 + ε + (1/3) ε²` form): for any Toeplitz `A` with `I + γ A` invertible, `γ ≠ 0`, `x 0 ≠ 0`,
`IsUnit H`, `u_m(t) ≠ 0`, relative errors at most `ε`, `ε̃ ≤ ε`, and
`ε ≤ inexactArnoldiTolerance γ A x y H β t tolExp` (extending cleanly to `ε = 0` and `x̃ 0 = 0`
via `0⁻¹ = 0`), `‖r^{real}(t) - r^{comp}(t)‖₂ ≤ (1 + ε + (1 / 3) * ε²) * tolExp`. -/
theorem norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance {n m : ℕ} [NeZero n] [NeZero m]
    {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsToeplitz)
    (hTA : IsUnit (shiftInvertMatrix γ A))
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : Vᴴ * V = 1)
    {x y xTilde yTilde : Fin n → ℝ}
    (hx : shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1)
    (hy : shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε)
    (hεTilde_le : |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0| ≤ ε)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {β t tolExp : ℝ} (hu : arnoldiExpCoeff γ H β t ≠ 0)
    (htol : ε ≤ inexactArnoldiTolerance γ A x y H β t tolExp) :
    let F := (gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹) * V
    ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖ ≤
      (1 + ε + (1 / 3 : ℝ) * ε ^ 2) * tolExp := by
  intro F
  set εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
  have hε : 0 ≤ ε := nonneg_of_l1Norm_div_le hx0 hx_err
  have hpoly : ε + (ε + (1 + ε) * εTilde) * (1 + ε) ≤
      3 * ε * (1 + ε + (1 / 3 : ℝ) * ε ^ 2) :=
    (gsf_poly_le_cubic hε hεTilde_le).trans_eq (by ring)
  have hT_pos : 0 < ‖shiftInvertMatrix γ A‖ := l2_opNorm_pos_of_isUnit hTA
  have hHinv_pos : 0 < ‖H⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hH
  have hu_pos : 0 < ‖arnoldiExpCoeff γ H β t‖ := norm_pos_iff.mpr hu
  have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hx_pos : 0 < l1Norm x := l1Norm_pos_of_head_ne_zero hx0
  have hy_pos : 0 < l1Norm y := l1Norm_pos_of_mulVec_single hy
  have hx0_pos : 0 < |x 0| := abs_pos.mpr hx0
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  set K : ℝ :=
    (6 * Real.sqrt m * ‖shiftInvertMatrix γ A‖ * l1Norm x * l1Norm y *
        ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖) / (|γ| * |x 0|)
  have hK_pos : 0 < K := by positivity
  have htol_eq : K * inexactArnoldiTolerance γ A x y H β t tolExp = tolExp := by
    dsimp [K]
    rw [inexactArnoldiTolerance_def]
    field_simp [hγ_pos.ne', hx0_pos.ne', hx_pos.ne', hy_pos.ne', hT_pos.ne', hm_pos.ne',
      hHinv_pos.ne', hu_pos.ne']
  have hKε : K * ε ≤ tolExp := by
    calc K * ε ≤ K * inexactArnoldiTolerance γ A x y H β t tolExp :=
          mul_le_mul_of_nonneg_left htol hK_pos.le
      _ = tolExp := htol_eq
  have hgsf := norm_arnoldiExpResidual_sub_computed_le_gsf hA hTA hV hx hy hx0 hx_err hy_err H β t
  have h2div : |2 / x 0| = 2 / |x 0| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1γ : |1 / γ| = 1 / |γ| := by
    rw [abs_div, abs_one]
  have hrhs_eq :
      |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (|2 / x 0| * (3 * ε * (1 + ε + (1 / 3 : ℝ) * ε ^ 2)) *
            l1Norm x * l1Norm y) *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ =
        (1 + ε + (1 / 3 : ℝ) * ε ^ 2) * (K * ε) := by
    dsimp [K]
    rw [h2div, h1γ]
    field_simp [hγ_pos.ne', hx0_pos.ne']
    ring
  calc ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖
      ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (|2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y) *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := hgsf
    _ ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (|2 / x 0| * (3 * ε * (1 + ε + (1 / 3 : ℝ) * ε ^ 2)) *
            l1Norm x * l1Norm y) *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := by
        gcongr
    _ = (1 + ε + (1 / 3 : ℝ) * ε ^ 2) * (K * ε) := hrhs_eq
    _ ≤ (1 + ε + (1 / 3 : ℝ) * ε ^ 2) * tolExp :=
        mul_le_mul_of_nonneg_left hKε (by positivity)

/-- **Additive higher-order form of the stopping-criterion bound**: under the hypotheses of
`norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance`, separating the leading linear term
`3 ε` from the `O(ε²)` remainder `3 ε² + ε³` gives
`‖r^{real}(t) - r^{comp}(t)‖₂ ≤ tolExp + M * (3 * ε ^ 2 + ε ^ 3)` where
`M = (|2 / x 0| / |γ|) * ‖I + γ A‖₂ * ‖x‖₁ * ‖y‖₁ * √m * ‖H̃_m⁻¹‖₂ * ‖u_m(t)‖₂`. -/
theorem norm_arnoldiExpResidual_sub_computed_le_add_higher_order {n m : ℕ} [NeZero n] [NeZero m]
    {γ : ℝ} (hγ : γ ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsToeplitz)
    (hTA : IsUnit (shiftInvertMatrix γ A))
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : Vᴴ * V = 1)
    {x y xTilde yTilde : Fin n → ℝ}
    (hx : shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1)
    (hy : shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε)
    (hεTilde_le : |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0| ≤ ε)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H)
    {β t tolExp : ℝ} (hu : arnoldiExpCoeff γ H β t ≠ 0)
    (htol : ε ≤ inexactArnoldiTolerance γ A x y H β t tolExp) :
    let F := (gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹) * V
    let M := |1 / γ| * ‖shiftInvertMatrix γ A‖ * (|2 / x 0| * l1Norm x * l1Norm y) *
      Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖
    ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖ ≤
      tolExp + M * (3 * ε ^ 2 + ε ^ 3) := by
  intro F M
  set εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
  have hε : 0 ≤ ε := nonneg_of_l1Norm_div_le hx0 hx_err
  have hpoly : ε + (ε + (1 + ε) * εTilde) * (1 + ε) ≤ 3 * ε + (3 * ε ^ 2 + ε ^ 3) :=
    (gsf_poly_le_cubic hε hεTilde_le).trans_eq (by ring)
  have hT_pos : 0 < ‖shiftInvertMatrix γ A‖ := l2_opNorm_pos_of_isUnit hTA
  have hHinv_pos : 0 < ‖H⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hH
  have hu_pos : 0 < ‖arnoldiExpCoeff γ H β t‖ := norm_pos_iff.mpr hu
  have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hx_pos : 0 < l1Norm x := l1Norm_pos_of_head_ne_zero hx0
  have hy_pos : 0 < l1Norm y := l1Norm_pos_of_mulVec_single hy
  have hx0_pos : 0 < |x 0| := abs_pos.mpr hx0
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  have hM_pos : 0 < M := by
    dsimp [M]
    have h1 : 0 < |1 / γ| := by rw [one_div, abs_inv]; exact inv_pos.mpr hγ_pos
    have h2 : 0 < |2 / x 0| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; positivity
    positivity
  have h3M_tol : 3 * M * inexactArnoldiTolerance γ A x y H β t tolExp = tolExp := by
    dsimp [M]
    rw [inexactArnoldiTolerance_def, abs_div, abs_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hγ_pos.ne', hx0_pos.ne', hx_pos.ne', hy_pos.ne', hT_pos.ne', hm_pos.ne',
      hHinv_pos.ne', hu_pos.ne']
    ring
  have h3Mε : M * (3 * ε) ≤ tolExp := by
    calc M * (3 * ε) = 3 * M * ε := by ring
      _ ≤ 3 * M * inexactArnoldiTolerance γ A x y H β t tolExp :=
          mul_le_mul_of_nonneg_left htol (by positivity)
      _ = tolExp := h3M_tol
  have hgsf := norm_arnoldiExpResidual_sub_computed_le_gsf hA hTA hV hx hy hx0 hx_err hy_err H β t
  calc ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖
      ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (|2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y) *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := hgsf
    _ ≤ |1 / γ| * ‖shiftInvertMatrix γ A‖ *
          (|2 / x 0| * (3 * ε + (3 * ε ^ 2 + ε ^ 3)) * l1Norm x * l1Norm y) *
          Real.sqrt m * ‖H⁻¹‖ * ‖arnoldiExpCoeff γ H β t‖ := by gcongr
    _ = M * (3 * ε) + M * (3 * ε ^ 2 + ε ^ 3) := by dsimp [M]; ring
    _ ≤ tolExp + M * (3 * ε ^ 2 + ε ^ 3) := add_le_add_left h3Mε _

end ResidualDiscrepancyAndStopping

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness (`n = 3, m = 1`) -/

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator

private def witnessA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 1, 1 | 2, 2 => 1
  | 0, 1 | 1, 2 => 1
  | 1, 0 | 2, 1 => -1
  | _, _ => 0

private noncomputable def witnessInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 2, 2 => 5 / 12
    | 1, 1 => 4 / 12
    | 1, 0 | 2, 1 => 2 / 12
    | 0, 1 | 1, 2 => -(2 / 12)
    | 0, 2 | 2, 0 => 1 / 12

private noncomputable def witnessX : Fin 3 → ℝ := ![5 / 12, 2 / 12, 1 / 12]
private noncomputable def witnessY : Fin 3 → ℝ := ![1 / 12, -(2 / 12), 5 / 12]
private def witnessV : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private noncomputable def witnessVNext : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 2 / Real.sqrt 5, 1 / Real.sqrt 5]

private lemma witnessA_props :
    witnessA.IsToeplitz ∧ witnessAᵀ ≠ witnessA ∧ IsUnit (shiftInvertMatrix 1 witnessA) ∧
      (shiftInvertMatrix 1 witnessA)⁻¹ = witnessInv ∧
      shiftInvertMatrix 1 witnessA *ᵥ witnessX = Pi.single 0 1 ∧
      shiftInvertMatrix 1 witnessA *ᵥ witnessY = Pi.single (0 : Fin 3).rev 1 := by
  let T := shiftInvertMatrix 1 witnessA
  have hA_toep : witnessA.IsToeplitz := by
    rw [isToeplitz_def]
    intro i₁ j₁ i₂ j₂ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [witnessA]
  have hA_nonsymm : witnessAᵀ ≠ witnessA := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp [witnessA] at h01
    norm_num at h01
  have hT_entries : T = Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 | 2, 2 => 2
      | 0, 1 | 1, 2 => 1
      | 1, 0 | 2, 1 => -1
      | _, _ => 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, shiftInvertMatrix_def, witnessA] <;> norm_num
  have hTS : T * witnessInv = 1 := by
    ext i j; rw [hT_entries]
    fin_cases i <;> fin_cases j <;>
      simp [witnessInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hST : witnessInv * T = 1 := by
    ext i j; rw [hT_entries]
    fin_cases i <;> fin_cases j <;>
      simp [witnessInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hx : T *ᵥ witnessX = Pi.single 0 1 := by
    ext i; rw [hT_entries]
    fin_cases i <;> simp [witnessX, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hy : T *ᵥ witnessY = Pi.single (0 : Fin 3).rev 1 := by
    ext i; rw [hT_entries]
    fin_cases i <;> simp [witnessY, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  exact ⟨hA_toep, hA_nonsymm, ⟨⟨T, witnessInv, hTS, hST⟩, rfl⟩,
    Matrix.inv_eq_right_inv hTS, hx, hy⟩

private lemma witness_gsf_scale :
    gsfInv ((51 / 50 : ℝ) • witnessX) ((51 / 50 : ℝ) • witnessY) =
      (51 / 50 : ℝ) • witnessInv := by
  obtain ⟨hA_toep, -, hTA, hTinv, hx, hy⟩ := witnessA_props
  have hx0 : witnessX 0 ≠ 0 := by norm_num [witnessX]
  have hS : gsfInv witnessX witnessY = witnessInv := by
    rw [← hTinv, ← shiftInvertMatrix_inv_eq_gsfInv hA_toep hTA hx hy hx0]
  rw [gsfInv_def, gsfCore_def, gsfLower_smul, gsfUpper_smul,
    gsfStrictLower_smul, gsfStrictUpper_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← smul_sub, smul_smul]
  have hc : ((51 / 50 : ℝ) * witnessX 0)⁻¹ * ((51 / 50 : ℝ) * (51 / 50 : ℝ)) =
      (51 / 50 : ℝ) * (witnessX 0)⁻¹ := by
    field_simp [hx0]
  rw [Pi.smul_apply, smul_eq_mul, hc, ← smul_smul, ← gsfCore_def, ← gsfInv_def, hS]

private lemma witness_arnoldi_props :
    let F := (gsfInv ((51 / 50 : ℝ) • witnessX) ((51 / 50 : ℝ) • witnessY) -
      (shiftInvertMatrix 1 witnessA)⁻¹) * witnessV
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (51 / 50 : ℝ) * (5 / 12)
    let hSub : ℝ := (51 / 50 : ℝ) * (Real.sqrt 5 / 12)
    witnessVᴴ * witnessV = 1 ∧
      IsInexactShiftInvertArnoldi 1 witnessA witnessV F H hSub witnessVNext ∧
      IsUnit H ∧ F ≠ 0 ∧ hSub ≠ 0 ∧ arnoldiExpCoeff 1 H 1 1 ≠ 0 := by
  obtain ⟨-, -, -, hTinv, -, -⟩ := witnessA_props
  let F := (gsfInv ((51 / 50 : ℝ) • witnessX) ((51 / 50 : ℝ) • witnessY) -
    (shiftInvertMatrix 1 witnessA)⁻¹) * witnessV
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (51 / 50 : ℝ) * (5 / 12)
  let hSub : ℝ := (51 / 50 : ℝ) * (Real.sqrt 5 / 12)
  have hSV : ∀ i : Fin 3, (witnessInv * witnessV) i 0 = witnessX i := fun i ↦ by
    fin_cases i <;> simp [witnessInv, witnessV, witnessX, Matrix.mul_apply]
  have hF_entries : ∀ i : Fin 3, F i 0 = (1 / 50 : ℝ) * witnessX i := fun i ↦ by
    have hsub : F = ((51 / 50 : ℝ) • witnessInv - witnessInv) * witnessV := by
      dsimp [F]; rw [witness_gsf_scale, hTinv]
    rw [hsub, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, hSV i,
      smul_eq_mul]
    ring
  have hF_ne : F ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [hF_entries 0] at h00
    norm_num [witnessX] at h00
  have hV_orth : witnessVᴴ * witnessV = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [witnessV, Matrix.mul_apply]
  have hv_orth : witnessVᴴ.toEuclideanLin witnessVNext = 0 := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      WithLp.ofLp_zero, Pi.zero_apply]
    fin_cases j
    simp [witnessV, witnessVNext]
  have hv_norm : ‖witnessVNext‖ = 1 := by
    have hsq : ‖witnessVNext‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [witnessVNext, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    nlinarith [norm_nonneg witnessVNext]
  have hH_hess : H.IsUpperHessenberg := by
    rw [isUpperHessenberg_fin_iff]; intro i j _; fin_cases i; fin_cases j; omega
  have hArn : IsInexactShiftInvertArnoldi 1 witnessA witnessV F H hSub witnessVNext := by
    refine ⟨hV_orth, hv_orth, Or.inr hv_norm, hH_hess, ?_⟩
    have hlhs : (shiftInvertMatrix 1 witnessA)⁻¹ * witnessV + F =
        (51 / 50 : ℝ) • (witnessInv * witnessV) := by
      dsimp [F]; rw [Matrix.sub_mul, add_sub_cancel, witness_gsf_scale, Matrix.smul_mul]
    rw [hlhs]
    ext i j
    rw [Subsingleton.elim j 0, Matrix.smul_apply, smul_eq_mul, hSV i, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i
    · simp [witnessX, witnessV, H, witnessVNext]
    · change (51 / 50 : ℝ) * (2 / 12) = 0 * ((51 / 50) * (5 / 12)) + hSub * (2 / Real.sqrt 5)
      dsimp [hSub]; field_simp [hs5]; ring
    · change (51 / 50 : ℝ) * (1 / 12) = 0 * ((51 / 50) * (5 / 12)) + hSub * (1 / Real.sqrt 5)
      dsimp [hSub]; field_simp [hs5]; ring
  let HinvMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ((51 / 50 : ℝ) * (5 / 12))⁻¹
  have hHH : H * HinvMat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [H, HinvMat, Matrix.mul_apply]; norm_num
  have hH_unit : IsUnit H := ⟨⟨H, HinvMat, hHH, by
    ext i j; fin_cases i; fin_cases j; simp [H, HinvMat, Matrix.mul_apply]; norm_num⟩, rfl⟩
  have hhSub_ne : hSub ≠ 0 := by
    have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [hSub]; positivity
  have hu_ne : arnoldiExpCoeff 1 H 1 1 ≠ 0 := by
    intro hu0
    let X : Matrix (Fin 1) (Fin 1) ℝ := -((1 : ℝ) / 1) • (H⁻¹ - 1)
    have hexp : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
      rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    have hvec : (NormedSpace.exp X) *ᵥ ((1 : ℝ) • Pi.single 0 1) = 0 := by
      simpa [X, arnoldiExpCoeff_ofLp] using congrArg (WithLp.ofLp (p := 2)) hu0
    have hmul : (NormedSpace.exp (-X) * NormedSpace.exp X) *ᵥ ((1 : ℝ) • Pi.single 0 1) = 0 := by
      rw [← mulVec_mulVec, hvec, mulVec_zero]
    rw [hexp, one_mulVec] at hmul
    have hc := congr_fun hmul 0
    simp at hc
  exact ⟨hV_orth, hArn, hH_unit, hF_ne, hhSub_ne, hu_ne⟩

/-- **Joint intended-domain non-vacuity witness** on `Fin 3` (`n = 3, m = 1`): for the
non-symmetric real Toeplitz matrix `A = [[1, 1, 0], [-1, 1, 1], [0, -1, 1]]` with shift `γ = 1`
and time `t = 1` (so `I + γ A = [[2, 1, 0], [-1, 2, 1], [0, -1, 2]]`), exact boundary solves
`x = (5/12, 2/12, 1/12)` and `y = (1/12, -2/12, 5/12)`, genuinely perturbed solves `x̃ ≠ x` and
`ỹ ≠ y` at `ε = 1 / 50`, and a 1-step inexact shift-and-invert Arnoldi decomposition with
nonzero inexactness `F ≠ 0` and nonzero subdiagonal `hSub ≠ 0`, all hypotheses of the GSF
stability theorems and the inexact shift-and-invert Arnoldi stopping theorem hold simultaneously. -/
theorem exists_nondegenerate_inexact_shift_invert_arnoldi_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ)
      (V : Matrix (Fin 3) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ)
      (hSub : ℝ) (vNext : EuclideanSpace ℝ (Fin 3))
      (x y xTilde yTilde : Fin 3 → ℝ) (ε β t tolExp : ℝ),
      let F := (gsfInv xTilde yTilde - (shiftInvertMatrix γ A)⁻¹) * V
      A.IsToeplitz ∧ Aᵀ ≠ A ∧ γ ≠ 0 ∧ t ≠ 0 ∧ IsUnit (shiftInvertMatrix γ A) ∧
      shiftInvertMatrix γ A *ᵥ x = Pi.single 0 1 ∧
      shiftInvertMatrix γ A *ᵥ y = Pi.single (0 : Fin 3).rev 1 ∧
      0 < ε ∧ x 0 ≠ 0 ∧ xTilde 0 ≠ 0 ∧ xTilde ≠ x ∧ yTilde ≠ y ∧
      l1Norm (xTilde - x) / l1Norm x ≤ ε ∧
      l1Norm (yTilde - y) / l1Norm y ≤ ε ∧
      |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0| ≤ ε ∧
      IsInexactShiftInvertArnoldi γ A V F H hSub vNext ∧
      IsUnit H ∧ F ≠ 0 ∧ hSub ≠ 0 ∧ arnoldiExpCoeff γ H β t ≠ 0 ∧
      ε ≤ inexactArnoldiTolerance γ A x y H β t tolExp ∧
      ‖arnoldiExpResidual A V γ H β t - inexactArnoldiComputedResidual A V F γ H β t‖ ≤
        (1 + ε + (1 / 3 : ℝ) * ε ^ 2) * tolExp := by
  obtain ⟨hA_toep, hA_nonsymm, hTA, -, hx, hy⟩ := witnessA_props
  obtain ⟨hV_orth, hArn, hH_unit, hF_ne, hhSub_ne, hu_ne⟩ := witness_arnoldi_props
  let γ : ℝ := 1
  let β : ℝ := 1
  let t : ℝ := 1
  let ε : ℝ := 1 / 50
  let xTilde : Fin 3 → ℝ := (51 / 50 : ℝ) • witnessX
  let yTilde : Fin 3 → ℝ := (51 / 50 : ℝ) • witnessY
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (51 / 50 : ℝ) * (5 / 12)
  let hSub : ℝ := (51 / 50 : ℝ) * (Real.sqrt 5 / 12)
  have hε : 0 < ε := by norm_num [ε]
  have hx0 : witnessX 0 ≠ 0 := by norm_num [witnessX]
  have hxTilde0 : xTilde 0 ≠ 0 := by norm_num [xTilde, witnessX]
  have hx_ne : xTilde ≠ witnessX := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [xTilde, witnessX] at h0
  have hy_ne : yTilde ≠ witnessY := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [yTilde, witnessY] at h0
  have hl1_x : l1Norm witnessX = 2 / 3 := by
    simp [l1Norm_def, Fin.sum_univ_three, witnessX]; norm_num
  have hl1_y : l1Norm witnessY = 2 / 3 := by
    simp [l1Norm_def, Fin.sum_univ_three, witnessY]; norm_num
  have hx_err : l1Norm (xTilde - witnessX) / l1Norm witnessX ≤ ε := by
    have hsub : xTilde - witnessX = (1 / 50 : ℝ) • witnessX := by ext i; simp [xTilde]; ring
    rw [hsub, l1Norm_smul, hl1_x]; norm_num [ε]
  have hy_err : l1Norm (yTilde - witnessY) / l1Norm witnessY ≤ ε := by
    have hsub : yTilde - witnessY = (1 / 50 : ℝ) • witnessY := by ext i; simp [yTilde]; ring
    rw [hsub, l1Norm_smul, hl1_y]; norm_num [ε]
  have hεTilde_le : |(1 / witnessX 0) - (1 / xTilde 0)| / |1 / witnessX 0| ≤ ε := by
    norm_num [xTilde, witnessX, ε]
  let T := shiftInvertMatrix γ witnessA
  let tolExp : ℝ :=
    ε * ((6 * ‖T‖ * l1Norm witnessX * l1Norm witnessY * ‖H⁻¹‖ *
        ‖arnoldiExpCoeff γ H β t‖) / (|γ| * |witnessX 0|))
  have hT_pos : 0 < ‖shiftInvertMatrix γ witnessA‖ := l2_opNorm_pos_of_isUnit hTA
  have hHinv_pos : 0 < ‖H⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hH_unit
  have hu_pos : 0 < ‖arnoldiExpCoeff γ H β t‖ := norm_pos_iff.mpr hu_ne
  have hε_tol : ε ≤ inexactArnoldiTolerance γ witnessA witnessX witnessY H β t tolExp := by
    have heq : inexactArnoldiTolerance γ witnessA witnessX witnessY H β t tolExp = ε := by
      dsimp [tolExp, T]
      rw [inexactArnoldiTolerance_def, hl1_x, hl1_y]
      have hx0_abs : |witnessX 0| ≠ 0 := abs_ne_zero.mpr hx0
      have hγ_abs : |γ| ≠ 0 := by norm_num [γ]
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      field_simp [hT_pos.ne', hHinv_pos.ne', hu_pos.ne', hx0_abs, hγ_abs]
    exact heq.ge
  have hγ_ne : γ ≠ 0 := by norm_num [γ]
  have ht_ne : t ≠ 0 := by norm_num [t]
  have hstop := norm_arnoldiExpResidual_sub_computed_le_of_le_tolerance
    hγ_ne hA_toep hTA hV_orth hx hy hx0 hx_err hy_err hεTilde_le hH_unit hu_ne hε_tol
  exact ⟨witnessA, γ, witnessV, H, hSub, witnessVNext, witnessX, witnessY, xTilde, yTilde,
    ε, β, t, tolExp, hA_toep, hA_nonsymm, hγ_ne, ht_ne, hTA, hx, hy, hε, hx0, hxTilde0,
    hx_ne, hy_ne, hx_err, hy_err, hεTilde_le, hArn, hH_unit, hF_ne, hhSub_ne, hu_ne,
    hε_tol, hstop⟩

end NonVacuityWitness

end Papers.arxiv_1503_04886
