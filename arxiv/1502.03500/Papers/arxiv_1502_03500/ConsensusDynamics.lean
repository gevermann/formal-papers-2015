module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_03500.ControllerGain
public import Papers.arxiv_1502_03500.ModalDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Linear Multi-Agent ODEs, Variation-of-Constants Bounds, and Threshold Equations

This module provides the shared analytical machinery for both undelayed (`Section III`) and
constant-delay (`Section IV`) decentralized event-triggered consensus (`arXiv:1502.03500v1`):

1. **Matrix-exponential propagation and variation of constants**: Exact derivative of
   `t ↦ NormedSpace.exp ((t - t₀) • A) *ᵥ v`, Duhamel's variation-of-constants identity for
   forced linear systems $\dot{x} = A x + f(t)$, and exponential-norm Gronwall/Duhamel bounds
   $\|e(t)\| \le e^{\|A\|(t - t_0)} \|e(t_0)\| + \int_{t_0}^t e^{\|A\|(t - s)} \|f(s)\|\,ds$.
2. **Closed-form exponential integrals and modal decay**: Evaluation of
   $\int_{t_a}^{t_a + \tau} e^{\|A\|(t_a + \tau - s)} e^{-\mu s}\,ds$ and the modal tail bound
   $\|\hat{x}_{2:N}(t)\| \le \hat{\beta} \hat{x}_0 e^{-\hat{\lambda} t} +
   \frac{\sqrt{N} \eta \hat{\beta} \|\hat{B}\|}{\hat{\lambda} - \lambda}
   (e^{-\lambda t} - e^{-\hat{\lambda} t}) \to 0$ (equations (14)–(15) and (41)).
3. **Closed-form threshold-crossing equations**: Explicit logarithmic formulas and strict
   monotonicity bounds for the undelayed inter-event lower bound $\tau$ (eqs. (11), (24)–(29))
   and the maximum admissible communication delay $\epsilon$ (equations (48)–(53)).

## Main declarations

- `Papers.arxiv_1502_03500.matMulVec`, `Papers.arxiv_1502_03500.hasDerivAt_exp_sub_mulVec`,
  `Papers.arxiv_1502_03500.norm_sub_exp_mulVec_le_integral`,
  `Papers.arxiv_1502_03500.integral_exp_norm_mul_exp_neg`
- `Papers.arxiv_1502_03500.modalDecayBound`,
  `Papers.arxiv_1502_03500.tendsto_modalDecayBound_zero`,
  `Papers.arxiv_1502_03500.norm_modalTail_duh_le`
- `Papers.arxiv_1502_03500.tauLowerBound`,
  `Papers.arxiv_1502_03500.tauLowerBound_pos`,
  `Papers.arxiv_1502_03500.lt_threshold_of_lt_tauLowerBound`,
  `Papers.arxiv_1502_03500.epsilonDelayBound`,
  `Papers.arxiv_1502_03500.epsilonDelayBound_pos`,
  `Papers.arxiv_1502_03500.lt_delay_threshold_of_lt_epsilonDelayBound`

## Source correspondence

- Section III (`ETCdirGraph_arxiv.tex`, equations (11), (14)–(15), (23)–(29), lines 188–352) and
  Section IV (`ETCdirGraph_arxiv.tex`, equations (37), (41), (47)–(55), lines 452–614).
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

/-! ### 1. Euclidean Matrix Action and Exponential Propagation -/

section MatrixPropagation

/-- Continuous linear action of a matrix `M : Matrix ι₁ ι₂ 𝕜` on `EuclideanSpace 𝕜 ι₂`. -/
noncomputable def matMulVec {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ 𝕜) (v : EuclideanSpace 𝕜 ι₂) :
    EuclideanSpace 𝕜 ι₁ :=
  toLp 2 (M *ᵥ v.ofLp)

/-- Definitional coordinate evaluation of `matMulVec`. -/
@[simp, grind =]
theorem ofLp_matMulVec {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ 𝕜) (v : EuclideanSpace 𝕜 ι₂) (i : ι₁) :
    (matMulVec M v).ofLp i = (M *ᵥ v.ofLp) i :=
  rfl

/-- `matMulVec M v` equals `M.toEuclideanLin.toContinuousLinearMap v`. -/
theorem matMulVec_eq_toEuclideanLin {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Finite ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (M : Matrix ι₁ ι₂ 𝕜) (v : EuclideanSpace 𝕜 ι₂) :
    matMulVec M v =
      (have := Fintype.ofFinite ι₁; M.toEuclideanLin.toContinuousLinearMap) v :=
  rfl

/-- `ℓ²` operator-norm bound `‖matMulVec M v‖ ≤ ‖M‖ * ‖v‖`. -/
theorem norm_matMulVec_le {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (M : Matrix ι₁ ι₂ 𝕜) (v : EuclideanSpace 𝕜 ι₂) :
    ‖matMulVec M v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

/-- Addition compatibility of `matMulVec`. -/
@[simp]
theorem matMulVec_add {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ 𝕜) (u v : EuclideanSpace 𝕜 ι₂) :
    matMulVec M (u + v) = matMulVec M u + matMulVec M v := by
  ext i
  simp [Matrix.mulVec_add]

/-- Subtraction compatibility of `matMulVec`. -/
@[simp]
theorem matMulVec_sub {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ 𝕜) (u v : EuclideanSpace 𝕜 ι₂) :
    matMulVec M (u - v) = matMulVec M u - matMulVec M v := by
  ext i
  simp [Matrix.mulVec_sub]

/-- Scalar multiplication compatibility of `matMulVec`. -/
@[simp]
theorem matMulVec_smul {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ 𝕜) (c : 𝕜) (v : EuclideanSpace 𝕜 ι₂) :
    matMulVec M (c • v) = c • matMulVec M v := by
  ext i
  simp [Matrix.mulVec_smul]

/-- Composition compatibility `matMulVec M₁ (matMulVec M₂ v) = matMulVec (M₁ * M₂) v`. -/
theorem matMulVec_matMulVec {𝕜 ι₁ ι₂ ι₃ : Type*} [RCLike 𝕜] [Fintype ι₂] [Fintype ι₃]
    (M₁ : Matrix ι₁ ι₂ 𝕜) (M₂ : Matrix ι₂ ι₃ 𝕜) (v : EuclideanSpace 𝕜 ι₃) :
    matMulVec M₁ (matMulVec M₂ v) = matMulVec (M₁ * M₂) v := by
  ext i
  change (M₁ *ᵥ (M₂ *ᵥ v.ofLp)) i = ((M₁ * M₂) *ᵥ v.ofLp) i
  rw [Matrix.mulVec_mulVec]

/-- For `0 ≤ s`, `‖NormedSpace.exp (s • A)‖ ≤ Real.exp (s * ‖A‖)`. -/
theorem norm_exp_smul_le_of_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • A)‖ ≤ Real.exp (s * ‖A‖) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (1 : Matrix (Fin n) (Fin n) ℝ)) v = v := by
      ext i
      simp
    rw [hv, one_mul]
  calc
    ‖NormedSpace.exp (s • A)‖ ≤ Real.exp (‖A‖ * ‖s‖) := TauCeti.norm_exp_smul_le h1 A s
    _ = Real.exp (s * ‖A‖) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs, mul_comm]

private noncomputable def matrixRealCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearMap

private lemma intervalIntegrable_clm_apply_of_continuous {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Φ : ℝ → E →L[𝕜] F} (hΦ : Continuous Φ)
    {g : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ Φ s (g s)) volume a b := by
  let bE := Module.finBasis 𝕜 E
  have hdecomp : (fun s ↦ Φ s (g s)) =
      ∑ i : Fin (Module.finrank 𝕜 E), fun s ↦ bE.repr (g s) i • Φ s (bE i) := by
    ext s
    rw [Finset.sum_apply]
    conv_lhs => rw [← bE.sum_repr (g s), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [hdecomp]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  let coordCLM := (bE.coord i).toContinuousLinearMap
  have hcoord : IntervalIntegrable (fun s ↦ bE.repr (g s) i) volume a b :=
    ⟨coordCLM.integrable_comp hg.1, coordCLM.integrable_comp hg.2⟩
  have hvec : ContinuousOn (fun s ↦ Φ s (bE i)) (uIcc a b) :=
    (hΦ.clm_apply continuous_const).continuousOn
  exact hcoord.smul_continuousOn hvec

/-- Derivative of `t ↦ matMulVec (NormedSpace.exp ((t - t₀) • A)) v` at any `t : ℝ`. -/
theorem hasDerivAt_exp_sub_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ matMulVec (NormedSpace.exp ((r - t₀) • A)) v)
      (matMulVec A (matMulVec (NormedSpace.exp ((t - t₀) • A)) v)) t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hd_sub : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hd_exp :
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t₀) • A))
        (A * NormedSpace.exp ((t - t₀) • A)) t := by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_exp_smul_const' A (t - t₀)).scomp t hd_sub
  let evalV : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).comp (matrixRealCLM n)
  have hd_eval := evalV.hasFDerivAt.comp_hasDerivAt t hd_exp
  refine hd_eval.congr_deriv ?_
  change matMulVec (A * NormedSpace.exp ((t - t₀) • A)) v =
    matMulVec A (matMulVec (NormedSpace.exp ((t - t₀) • A)) v)
  exact (matMulVec_matMulVec A (NormedSpace.exp ((t - t₀) • A)) v).symm

/-- **Variation-of-constants integral identity** for `e : ℝ → EuclideanSpace ℝ (Fin n)`
satisfying `e'(s) = A e(s) + g(s)` on `[t₀, t]`:
`e(t) - exp((t - t₀) A) e(t₀) = ∫ s in t₀..t, exp((t - s) A) g(s)`. -/
theorem sub_exp_mulVec_eq_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {e g : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (he_cont : ContinuousOn e (Icc t₀ t))
    (he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt e (matMulVec A (e s) + g s) s)
    (hg_int : IntervalIntegrable g volume t₀ t) :
    e t - matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) =
      ∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [matMulVec]
  let clm := matrixRealCLM n
  let Φ (s : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    clm (NormedSpace.exp ((t - s) • A))
  have hΦ_deriv (s : ℝ) :
      HasDerivAt Φ (clm (-(NormedSpace.exp ((t - s) • A) * A))) s := by
    have hd_sub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
    have hd_exp :
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
          (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const A (t - s)).scomp s hd_sub
    exact clm.hasFDerivAt.comp_hasDerivAt s hd_exp
  let F (s : ℝ) : EuclideanSpace ℝ (Fin n) := Φ s (e s)
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hF_cont : ContinuousOn F (Icc t₀ t) := hΦ_cont.continuousOn.clm_apply he_cont
  have hF_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt F (Φ s (g s)) s := by
    intro s hs
    have hd := (hΦ_deriv s).clm_apply (he_deriv s hs)
    refine hd.congr_deriv ?_
    have hcancel :
        clm (-(NormedSpace.exp ((t - s) • A) * A)) (e s) + Φ s (matMulVec A (e s)) = 0 := by
      ext i
      simp [Φ, clm, matrixRealCLM, matMulVec, Matrix.mulVec_mulVec]
    rw [map_add, ← add_assoc, hcancel, zero_add]
  have hΦg_int : IntervalIntegrable (fun s ↦ Φ s (g s)) volume t₀ t :=
    intervalIntegrable_clm_apply_of_continuous hΦ_cont hg_int
  have hF_right : Tendsto F (𝓝[>] t₀) (𝓝 (F t₀)) :=
    (hF_cont.continuousWithinAt (left_mem_Icc.mpr ht)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hlt))
  have hF_left : Tendsto F (𝓝[<] t) (𝓝 (F t)) :=
    (hF_cont.continuousWithinAt (right_mem_Icc.mpr ht)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hlt))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hF_deriv hΦg_int
    hF_right hF_left
  have hFt : F t = e t := by
    ext i
    simp [F, Φ, clm, matrixRealCLM]
  have hFt₀ : F t₀ = matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) := rfl
  rw [← hFt, ← hFt₀, ← hftc]
  rfl

/-- **Variation-of-constants norm bound** (equations (23), (47), and (55)):
`‖e(t)‖ ≤ exp(‖A‖ (t - t₀)) ‖e(t₀)‖ + ∫ s in t₀..t, exp(‖A‖ (t - s)) ‖g(s)‖`. -/
theorem norm_sub_exp_mulVec_le_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {e g : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (he_cont : ContinuousOn e (Icc t₀ t))
    (he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt e (matMulVec A (e s) + g s) s)
    (hg_int : IntervalIntegrable g volume t₀ t) :
    ‖e t‖ ≤
      Real.exp (‖A‖ * (t - t₀)) * ‖e t₀‖ +
        ∫ s in t₀..t, Real.exp (‖A‖ * (t - s)) * ‖g s‖ := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hdiff := sub_exp_mulVec_eq_integral A ht he_cont he_deriv hg_int
  have he_eq :
      e t =
        matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) +
          ∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s) := by
    calc
      e t = (e t - matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀)) +
            matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) := (sub_add_cancel _ _).symm
      _ = matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) +
            ∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s) := by
          rw [hdiff, add_comm]
  have hinit :
      ‖matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀)‖ ≤
        Real.exp (‖A‖ * (t - t₀)) * ‖e t₀‖ := by
    calc
      ‖matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀)‖
        ≤ ‖NormedSpace.exp ((t - t₀) • A)‖ * ‖e t₀‖ := norm_matMulVec_le _ _
      _ ≤ Real.exp ((t - t₀) * ‖A‖) * ‖e t₀‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_smul_le_of_nonneg A (sub_nonneg.mpr ht))
            (norm_nonneg _)
      _ = Real.exp (‖A‖ * (t - t₀)) * ‖e t₀‖ := by ring_nf
  let clm := matrixRealCLM n
  have hΦ_cont :
      Continuous fun s : ℝ ↦ clm (NormedSpace.exp ((t - s) • A)) := by
    have h1 : Continuous fun s : ℝ ↦ (t - s) • A := by fun_prop
    exact clm.continuous.comp (NormedSpace.exp_continuous.comp h1)
  have hint_le :
      ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s)‖ ≤
        ∫ s in t₀..t, Real.exp (‖A‖ * (t - s)) * ‖g s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
    · exact (intervalIntegrable_clm_apply_of_continuous hΦ_cont hg_int).norm
    · have hcont_exp : ContinuousOn (fun s : ℝ ↦ Real.exp (‖A‖ * (t - s))) (uIcc t₀ t) := by
        fun_prop
      exact hg_int.norm.continuousOn_mul hcont_exp
    · calc
        ‖matMulVec (NormedSpace.exp ((t - s) • A)) (g s)‖
          ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖g s‖ := norm_matMulVec_le _ _
        _ ≤ Real.exp ((t - s) * ‖A‖) * ‖g s‖ :=
            mul_le_mul_of_nonneg_right (norm_exp_smul_le_of_nonneg A (sub_nonneg.mpr hs.2))
              (norm_nonneg _)
        _ = Real.exp (‖A‖ * (t - s)) * ‖g s‖ := by ring_nf
  calc
    ‖e t‖ =
        ‖matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀) +
          ∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s)‖ := by rw [he_eq]
    _ ≤ ‖matMulVec (NormedSpace.exp ((t - t₀) • A)) (e t₀)‖ +
          ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (g s)‖ := norm_add_le _ _
    _ ≤ Real.exp (‖A‖ * (t - t₀)) * ‖e t₀‖ +
          ∫ s in t₀..t, Real.exp (‖A‖ * (t - s)) * ‖g s‖ := add_le_add hinit hint_le

/-- Closed-form exponential integral (used in equations (14), (23), (41), (47), and (55)):
for `a + μ ≠ 0`, `∫ s in t₀..(t₀ + τ), exp(a (t₀ + τ - s)) * exp(-μ s) =`
`((exp(a τ) - exp(-μ τ)) / (a + μ)) * exp(-μ t₀)`. -/
theorem integral_exp_norm_mul_exp_neg {a μ t₀ τ : ℝ} (hsum : a + μ ≠ 0) :
    (∫ s in t₀..(t₀ + τ), Real.exp (a * (t₀ + τ - s)) * Real.exp (-μ * s)) =
      ((Real.exp (a * τ) - Real.exp (-μ * τ)) / (a + μ)) * Real.exp (-μ * t₀) := by
  let F (s : ℝ) : ℝ := -(Real.exp (a * (t₀ + τ) - (a + μ) * s) / (a + μ))
  have hF_deriv :
      ∀ s ∈ uIcc t₀ (t₀ + τ),
        HasDerivAt F (Real.exp (a * (t₀ + τ - s)) * Real.exp (-μ * s)) s := by
    intro s _
    have hd1 : HasDerivAt (fun r : ℝ ↦ a * (t₀ + τ) - (a + μ) * r) (-(a + μ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (a + μ)).const_sub (a * (t₀ + τ))
    have hd2 := (Real.hasDerivAt_exp (a * (t₀ + τ) - (a + μ) * s)).comp s hd1
    have hd3 := (hd2.div_const (a + μ)).neg
    refine hd3.congr_deriv ?_
    change -(Real.exp (a * (t₀ + τ) - (a + μ) * s) * -(a + μ) / (a + μ)) =
      Real.exp (a * (t₀ + τ - s)) * Real.exp (-μ * s)
    have hexp :
        Real.exp (a * (t₀ + τ) - (a + μ) * s) =
          Real.exp (a * (t₀ + τ - s)) * Real.exp (-μ * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [hsum]
  have hcont : Continuous fun s : ℝ ↦ Real.exp (a * (t₀ + τ - s)) * Real.exp (-μ * s) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable t₀ (t₀ + τ))]
  dsimp only [F]
  have htop :
      Real.exp (a * (t₀ + τ) - (a + μ) * (t₀ + τ)) =
        Real.exp (-μ * τ) * Real.exp (-μ * t₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbot :
      Real.exp (a * (t₀ + τ) - (a + μ) * t₀) =
        Real.exp (a * τ) * Real.exp (-μ * t₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [htop, hbot]
  ring

end MatrixPropagation

/-! ### 2. Modal Variation-of-Constants Decay Bound (Equations (14) and (41)) -/

section ModalDecay

/-- Right-hand side of the modal disagreement decay bound (equations (14) and (41)):
`β_hat * x_hat_0 * exp(-lam_hat * t) +`
`(√N * η * β_hat * norm_B_hat / (lam_hat - lam)) * (exp(-lam * t) - exp(-lam_hat * t))`. -/
noncomputable def modalDecayBound (N : ℕ) (η β_hat lam_hat lam norm_B_hat x_hat_0 t : ℝ) : ℝ :=
  β_hat * x_hat_0 * Real.exp (-lam_hat * t) +
    (Real.sqrt N * η * β_hat * norm_B_hat / (lam_hat - lam)) *
      (Real.exp (-lam * t) - Real.exp (-lam_hat * t))

/-- Definitional expansion of `modalDecayBound`. -/
theorem modalDecayBound_def (N : ℕ) (η β_hat lam_hat lam norm_B_hat x_hat_0 t : ℝ) :
    modalDecayBound N η β_hat lam_hat lam norm_B_hat x_hat_0 t =
      β_hat * x_hat_0 * Real.exp (-lam_hat * t) +
        (Real.sqrt N * η * β_hat * norm_B_hat / (lam_hat - lam)) *
          (Real.exp (-lam * t) - Real.exp (-lam_hat * t)) :=
  rfl

/-- Nonnegativity of `modalDecayBound` for all `t ≥ 0` when `0 < lam < lam_hat` and all amplitude
parameters are nonnegative. -/
theorem modalDecayBound_nonneg {N : ℕ} {η β_hat lam_hat lam norm_B_hat x_hat_0 t : ℝ}
    (hη : 0 ≤ η) (hβ : 0 ≤ β_hat) (hB : 0 ≤ norm_B_hat) (hx0 : 0 ≤ x_hat_0)
    (hlam_lt : lam < lam_hat) (ht : 0 ≤ t) :
    0 ≤ modalDecayBound N η β_hat lam_hat lam norm_B_hat x_hat_0 t := by
  rw [modalDecayBound_def]
  have h1 : 0 ≤ β_hat * x_hat_0 * Real.exp (-lam_hat * t) := by positivity
  have hdiff_nn : 0 ≤ Real.exp (-lam * t) - Real.exp (-lam_hat * t) := by
    rw [sub_nonneg, Real.exp_le_exp]
    nlinarith
  have h2 :
      0 ≤ (Real.sqrt N * η * β_hat * norm_B_hat / (lam_hat - lam)) *
        (Real.exp (-lam * t) - Real.exp (-lam_hat * t)) := by
    have hnum : 0 ≤ Real.sqrt N * η * β_hat * norm_B_hat := by positivity
    have hden : 0 < lam_hat - lam := sub_pos.mpr hlam_lt
    exact mul_nonneg (div_nonneg hnum hden.le) hdiff_nn
  linarith

/-- Asymptotic convergence `lim_{t → ∞} modalDecayBound ... t = 0` whenever `0 < lam` and
`0 < lam_hat` (equation (15)). -/
theorem tendsto_modalDecayBound_zero (N : ℕ) (η β_hat norm_B_hat x_hat_0 : ℝ) {lam_hat lam : ℝ}
    (hlam_hat : 0 < lam_hat) (hlam : 0 < lam) :
    Tendsto (modalDecayBound N η β_hat lam_hat lam norm_B_hat x_hat_0) atTop (𝓝 0) := by
  have he_hat : Tendsto (fun t : ℝ ↦ Real.exp (-lam_hat * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_hat)
  have he_lam : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
  have hlim :
      Tendsto (modalDecayBound N η β_hat lam_hat lam norm_B_hat x_hat_0) atTop
        (𝓝 (β_hat * x_hat_0 * 0 +
          (Real.sqrt N * η * β_hat * norm_B_hat / (lam_hat - lam)) * (0 - 0))) := by
    unfold modalDecayBound
    exact (he_hat.const_mul _).add ((he_lam.sub he_hat).const_mul _)
  simpa using hlim

/-- **Modal disagreement integral bound** (equations (14) and (41)):
If `IsHatAExpDecayBound H β_hat lam_hat`, `0 < lam < lam_hat`, `0 ≤ η`, and
`‖e_vec s‖ ≤ √N * η * exp(-lam * s)` on `[0, t]`, then
`‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0 +`
`∫ s in 0..t, matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖ ≤`
`modalDecayBound N η β_hat lam_hat lam ‖B_hat‖ ‖x0‖ t`. -/
theorem norm_modalTail_duh_le {M N n : ℕ}
    {H : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ}
    {B_hat : Matrix (Fin M × Fin n) (Fin N × Fin n) ℂ}
    {β_hat lam_hat lam η : ℝ} (hdecay : IsHatAExpDecayBound H β_hat lam_hat)
    (hlam_lt : lam < lam_hat) (hη : 0 ≤ η)
    (x0 : EuclideanSpace ℂ (Fin M × Fin n))
    {e_vec : ℝ → EuclideanSpace ℂ (Fin N × Fin n)}
    (he_int_t : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable e_vec volume 0 t)
    (he_bound : ∀ s : ℝ, 0 ≤ s → ‖e_vec s‖ ≤ Real.sqrt N * η * Real.exp (-lam * s))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0 +
      ∫ s in (0 : ℝ)..t,
        matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖ ≤
      modalDecayBound N η β_hat lam_hat lam ‖B_hat‖ ‖x0‖ t := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ) :=
    .restrictScalars ℚ ℂ _
  rcases hdecay with ⟨hβ_pos, hlam_hat_pos, hexp_bound⟩
  have hinit :
      ‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0‖ ≤
        β_hat * ‖x0‖ * Real.exp (-lam_hat * t) := by
    calc
      ‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0‖
        ≤ ‖NormedSpace.exp ((t : ℂ) • H)‖ * ‖x0‖ := norm_matMulVec_le _ _
      _ ≤ (β_hat * Real.exp (-lam_hat * t)) * ‖x0‖ :=
          mul_le_mul_of_nonneg_right (hexp_bound t ht) (norm_nonneg _)
      _ = β_hat * ‖x0‖ * Real.exp (-lam_hat * t) := by ring
  let C : ℝ := Real.sqrt N * η * β_hat * ‖B_hat‖
  have hC_nn : 0 ≤ C := by positivity
  let clmH : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ →L[ℂ]
      EuclideanSpace ℂ (Fin M × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin M × Fin n) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearMap
  let clmB : EuclideanSpace ℂ (Fin N × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin M × Fin n) :=
    B_hat.toEuclideanLin.toContinuousLinearMap
  have hΦ_cont :
      Continuous fun s : ℝ ↦ clmH (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) := by
    have h1 : Continuous fun s : ℝ ↦ (((t - s : ℝ) : ℂ) • H) := by fun_prop
    exact clmH.continuous.comp (NormedSpace.exp_continuous.comp h1)
  have hint_le :
      ‖∫ s in (0 : ℝ)..t,
          matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖ ≤
        ∫ s in (0 : ℝ)..t, C * (Real.exp (-lam_hat * (t - s)) * Real.exp (-lam * s)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
    · have hBe_int : IntervalIntegrable (fun s ↦ clmB (e_vec s)) volume 0 t :=
        ⟨clmB.integrable_comp (he_int_t t ht).1, clmB.integrable_comp (he_int_t t ht).2⟩
      exact (intervalIntegrable_clm_apply_of_continuous hΦ_cont hBe_int).norm
    · have hcont_rhs :
          Continuous fun s : ℝ ↦ C * (Real.exp (-lam_hat * (t - s)) * Real.exp (-lam * s)) := by
        fun_prop
      exact hcont_rhs.intervalIntegrable 0 t
    · calc
        ‖matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖
          ≤ ‖NormedSpace.exp (((t - s : ℝ) : ℂ) • H)‖ * ‖matMulVec B_hat (e_vec s)‖ :=
              norm_matMulVec_le _ _
        _ ≤ (β_hat * Real.exp (-lam_hat * (t - s))) * (‖B_hat‖ * ‖e_vec s‖) :=
              mul_le_mul (hexp_bound (t - s) (sub_nonneg.mpr hs.2))
                (norm_matMulVec_le B_hat (e_vec s)) (norm_nonneg _) (by positivity)
        _ ≤ (β_hat * Real.exp (-lam_hat * (t - s))) *
              (‖B_hat‖ * (Real.sqrt N * η * Real.exp (-lam * s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (he_bound s hs.1) (norm_nonneg _)) (by positivity)
        _ = C * (Real.exp (-lam_hat * (t - s)) * Real.exp (-lam * s)) := by
              dsimp only [C]
              ring
  have hsum_ne : (-lam_hat) + lam ≠ 0 := by linarith
  have hclosed :
      (∫ s in (0 : ℝ)..t, C * (Real.exp (-lam_hat * (t - s)) * Real.exp (-lam * s))) =
        (C / (lam_hat - lam)) * (Real.exp (-lam * t) - Real.exp (-lam_hat * t)) := by
    rw [intervalIntegral.integral_const_mul]
    have h0t : (0 : ℝ) + t = t := zero_add t
    have hi :=
      integral_exp_norm_mul_exp_neg (a := -lam_hat) (μ := lam) (t₀ := 0) (τ := t) hsum_ne
    rw [h0t] at hi
    rw [hi]
    have hneg_den : -lam_hat + lam = -(lam_hat - lam) := by ring
    have hden_ne : lam_hat - lam ≠ 0 := (sub_pos.mpr hlam_lt).ne'
    rw [hneg_den, mul_zero, Real.exp_zero, mul_one]
    field_simp [hden_ne]
    ring
  calc
    ‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0 +
        ∫ s in (0 : ℝ)..t,
          matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖
      ≤ ‖matMulVec (NormedSpace.exp ((t : ℂ) • H)) x0‖ +
          ‖∫ s in (0 : ℝ)..t,
            matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (e_vec s))‖ :=
          norm_add_le _ _
    _ ≤ β_hat * ‖x0‖ * Real.exp (-lam_hat * t) +
          (C / (lam_hat - lam)) * (Real.exp (-lam * t) - Real.exp (-lam_hat * t)) := by
          linarith [hinit, hint_le, hclosed]
    _ = modalDecayBound N η β_hat lam_hat lam ‖B_hat‖ ‖x0‖ t := rfl

end ModalDecay

/-! ### 3. Closed-Form Threshold Equations (Equations (11), (24)–(29), (37), and (48)–(54)) -/

section ThresholdEquations

/-- Explicit inter-event lower bound `τ = ln(1 + β / K₃) / (norm_A + lam_hat)`
(equations (11) and (37)). -/
noncomputable def tauLowerBound (norm_A lam_hat β K₃ : ℝ) : ℝ :=
  Real.log (1 + β / K₃) / (norm_A + lam_hat)

/-- Definitional expansion of `tauLowerBound`. -/
theorem tauLowerBound_def (norm_A lam_hat β K₃ : ℝ) :
    tauLowerBound norm_A lam_hat β K₃ = Real.log (1 + β / K₃) / (norm_A + lam_hat) :=
  rfl

/-- Strict positivity `0 < tauLowerBound norm_A lam_hat β K₃` whenever `0 ≤ norm_A`, `0 < lam_hat`,
`0 < β`, and `0 < K₃`. -/
theorem tauLowerBound_pos {norm_A lam_hat β K₃ : ℝ} (hA : 0 ≤ norm_A) (hlam : 0 < lam_hat)
    (hβ : 0 < β) (hK₃ : 0 < K₃) :
    0 < tauLowerBound norm_A lam_hat β K₃ := by
  rw [tauLowerBound_def]
  refine div_pos (Real.log_pos ?_) (by linarith)
  linarith [div_pos hβ hK₃]

/-- Exact algebraic equation (28): for `τ = tauLowerBound norm_A lam_hat β K₃`,
`K₃ * (exp(norm_A * τ) - exp(-lam_hat * τ)) = β * exp(-lam_hat * τ)`. -/
theorem tauLowerBound_eq {norm_A lam_hat β K₃ : ℝ} (hA : 0 ≤ norm_A) (hlam : 0 < lam_hat)
    (hβ : 0 < β) (hK₃ : 0 < K₃) :
    let τ := tauLowerBound norm_A lam_hat β K₃
    K₃ * (Real.exp (norm_A * τ) - Real.exp (-lam_hat * τ)) = β * Real.exp (-lam_hat * τ) := by
  intro τ
  have hden : norm_A + lam_hat ≠ 0 := by linarith
  have hsum_eq : (norm_A + lam_hat) * τ = Real.log (1 + β / K₃) := by
    dsimp only [τ, tauLowerBound]
    exact mul_div_cancel₀ _ hden
  have h1_pos : 0 < 1 + β / K₃ := by linarith [div_pos hβ hK₃]
  have hexp_sum : Real.exp ((norm_A + lam_hat) * τ) = 1 + β / K₃ := by
    rw [hsum_eq, Real.exp_log h1_pos]
  have hexp_pos : Real.exp (norm_A * τ) = (1 + β / K₃) * Real.exp (-lam_hat * τ) := by
    calc
      Real.exp (norm_A * τ) = Real.exp ((norm_A + lam_hat) * τ) * Real.exp (-lam_hat * τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = (1 + β / K₃) * Real.exp (-lam_hat * τ) := by rw [hexp_sum]
  rw [hexp_pos]
  field_simp [hK₃.ne']
  ring

/-- **Strict sub-threshold bound for `0 ≤ δ < tauLowerBound`**: for every `δ ∈ [0, τ)`,
`K₃ * (exp(norm_A * δ) - exp(-lam_hat * δ)) < β * exp(-lam_hat * δ)`
(and hence `< β * exp(-lam * δ)` when `lam < lam_hat`). -/
theorem lt_threshold_of_lt_tauLowerBound {norm_A lam_hat lam β K₃ δ : ℝ}
    (hA : 0 ≤ norm_A) (hlam_hat : 0 < lam_hat) (hlam_lt : lam < lam_hat)
    (hβ : 0 < β) (hK₃ : 0 ≤ K₃) (hδ0 : 0 ≤ δ)
    (hδ_lt : K₃ = 0 ∨ δ < tauLowerBound norm_A lam_hat β K₃) :
    K₃ * (Real.exp (norm_A * δ) - Real.exp (-lam_hat * δ)) < β * Real.exp (-lam * δ) := by
  have hexp_lam : β * Real.exp (-lam_hat * δ) ≤ β * Real.exp (-lam * δ) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    nlinarith
  rcases hδ_lt with rfl | hδ
  · simp only [zero_mul]
    exact lt_of_lt_of_le (mul_pos hβ (Real.exp_pos _)) hexp_lam
  · have hK₃_pos : 0 < K₃ := lt_of_le_of_ne hK₃ fun h0 ↦ by
      rw [← h0, tauLowerBound_def, div_zero, add_zero, Real.log_one, zero_div] at hδ
      linarith
    have hden : 0 < norm_A + lam_hat := by linarith
    have hprod_lt : (norm_A + lam_hat) * δ < Real.log (1 + β / K₃) := by
      have h1 := mul_lt_mul_of_pos_left hδ hden
      have h2 : (norm_A + lam_hat) * tauLowerBound norm_A lam_hat β K₃ =
          Real.log (1 + β / K₃) := by
        rw [tauLowerBound_def]
        exact mul_div_cancel₀ _ hden.ne'
      rwa [h2] at h1
    have h1_pos : 0 < 1 + β / K₃ := by linarith [div_pos hβ hK₃_pos]
    have hexp_lt : Real.exp ((norm_A + lam_hat) * δ) < 1 + β / K₃ := by
      calc
        Real.exp ((norm_A + lam_hat) * δ) < Real.exp (Real.log (1 + β / K₃)) :=
          Real.exp_lt_exp.mpr hprod_lt
        _ = 1 + β / K₃ := Real.exp_log h1_pos
    have hstrict : K₃ * (Real.exp (norm_A * δ) - Real.exp (-lam_hat * δ)) <
        β * Real.exp (-lam_hat * δ) := by
      have hexp_rel :
          Real.exp (norm_A * δ) =
            Real.exp ((norm_A + lam_hat) * δ) * Real.exp (-lam_hat * δ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_rel]
      have hmul := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-lam_hat * δ))
      have hmulK := mul_lt_mul_of_pos_left hmul hK₃_pos
      have hrhs : K₃ * ((1 + β / K₃) * Real.exp (-lam_hat * δ)) =
          K₃ * Real.exp (-lam_hat * δ) + β * Real.exp (-lam_hat * δ) := by
        field_simp [hK₃_pos.ne']
      linarith
    exact lt_of_lt_of_le hstrict hexp_lam

/-- Explicit maximum admissible delay `ε = ln((γ + H₃) / (β + H₃)) / (norm_A + lam_hat)`
(equation (53)). -/
noncomputable def epsilonDelayBound (norm_A lam_hat β γ H₃ : ℝ) : ℝ :=
  Real.log ((γ + H₃) / (β + H₃)) / (norm_A + lam_hat)

/-- Definitional expansion of `epsilonDelayBound`. -/
theorem epsilonDelayBound_def (norm_A lam_hat β γ H₃ : ℝ) :
    epsilonDelayBound norm_A lam_hat β γ H₃ =
      Real.log ((γ + H₃) / (β + H₃)) / (norm_A + lam_hat) :=
  rfl

/-- Strict positivity `0 < epsilonDelayBound norm_A lam_hat β γ H₃` whenever `0 ≤ norm_A`,
`0 < lam_hat`, `0 < β < γ`, and `0 ≤ H₃`. -/
theorem epsilonDelayBound_pos {norm_A lam_hat β γ H₃ : ℝ} (hA : 0 ≤ norm_A) (hlam : 0 < lam_hat)
    (hβ : 0 < β) (hγ : β < γ) (hH₃ : 0 ≤ H₃) :
    0 < epsilonDelayBound norm_A lam_hat β γ H₃ := by
  rw [epsilonDelayBound_def]
  refine div_pos (Real.log_pos ?_) (by linarith)
  rw [one_lt_div (by linarith)]
  linarith

/-- **Strict delay-threshold bound for `0 ≤ d < epsilonDelayBound`** (equations (48)–(53)):
for every `d ∈ [0, ε)`, `β * exp(norm_A * d) + H₃ * (exp(norm_A * d) - exp(-lam_hat * d)) <`
`γ * exp(-lam * d)`. -/
theorem lt_delay_threshold_of_lt_epsilonDelayBound {norm_A lam_hat lam β γ H₃ d : ℝ}
    (hA : 0 ≤ norm_A) (hlam_hat : 0 < lam_hat) (hlam_lt : lam < lam_hat)
    (hβ : 0 < β) (hγ : β < γ) (hH₃ : 0 ≤ H₃) (hd0 : 0 ≤ d)
    (hd : d < epsilonDelayBound norm_A lam_hat β γ H₃) :
    β * Real.exp (norm_A * d) + H₃ * (Real.exp (norm_A * d) - Real.exp (-lam_hat * d)) <
      γ * Real.exp (-lam * d) := by
  have hexp_lam : γ * Real.exp (-lam_hat * d) ≤ γ * Real.exp (-lam * d) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    nlinarith
  have hden : 0 < norm_A + lam_hat := by linarith
  have hprod_lt : (norm_A + lam_hat) * d < Real.log ((γ + H₃) / (β + H₃)) := by
    have h1 := mul_lt_mul_of_pos_left hd hden
    have h2 : (norm_A + lam_hat) * epsilonDelayBound norm_A lam_hat β γ H₃ =
        Real.log ((γ + H₃) / (β + H₃)) := by
      rw [epsilonDelayBound_def]
      exact mul_div_cancel₀ _ hden.ne'
    rwa [h2] at h1
  have hratio_pos : 0 < (γ + H₃) / (β + H₃) := div_pos (by linarith) (by linarith)
  have hexp_lt : Real.exp ((norm_A + lam_hat) * d) < (γ + H₃) / (β + H₃) := by
    calc
      Real.exp ((norm_A + lam_hat) * d) < Real.exp (Real.log ((γ + H₃) / (β + H₃))) :=
        Real.exp_lt_exp.mpr hprod_lt
      _ = (γ + H₃) / (β + H₃) := Real.exp_log hratio_pos
  have hβH_pos : 0 < β + H₃ := by linarith
  have hmul_lt : (β + H₃) * Real.exp ((norm_A + lam_hat) * d) < γ + H₃ := by
    have h1 := (lt_div_iff₀ hβH_pos).mp hexp_lt
    linarith
  have hexp_rel :
      Real.exp (norm_A * d) = Real.exp ((norm_A + lam_hat) * d) * Real.exp (-lam_hat * d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hstrict :
      β * Real.exp (norm_A * d) + H₃ * (Real.exp (norm_A * d) - Real.exp (-lam_hat * d)) <
        γ * Real.exp (-lam_hat * d) := by
    rw [hexp_rel]
    have h1 := mul_lt_mul_of_pos_right hmul_lt (Real.exp_pos (-lam_hat * d))
    linarith
  exact lt_of_lt_of_le hstrict hexp_lam

end ThresholdEquations

end Papers.arxiv_1502_03500
