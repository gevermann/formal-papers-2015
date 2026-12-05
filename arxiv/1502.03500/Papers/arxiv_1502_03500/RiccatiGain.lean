module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Riccati LMI Controller Gains and Modal Hurwitz Stability

This module formalizes the Riccati linear matrix inequality, constructive state-feedback gain
design from Kalman controllability, and modal Hurwitz eigenvalue margin (`arXiv:1502.03500v1`,
Section III, equations (6)–(8), lines 121–131):

1. **Riccati LMI and state-feedback controller gain**: `IsRiccatiLMISolution A B α P`
   representing $P > 0$ and $P A + A^\top P - 2 P B B^\top P + 2 \alpha P < 0$, the local feedback
   gain `feedbackGain B P = -B^\top P`, and constructive existence
   `exists_isRiccatiLMISolution_of_isControllable` (with selector `riccatiLMIMatrix`) from Kalman
   controllability `Matrix.IsControllable A B` and $\alpha > 0$ via the exponentially weighted
   controllability Gramian.
2. **Modal Hurwitz stability**: `re_lt_neg_of_isRiccatiLMISolution_mulVec` and
   `re_lt_neg_of_isRiccatiLMISolution_charpoly` proving that for any complex mode
   $\lambda \in \mathbb{C}$ and coupling gain $c \in \mathbb{R}$ satisfying
   $1 \le c\,\mathrm{Re}(\lambda)$, every eigenvalue $\mu$ of $A + c \lambda B F$ satisfies
   $\mathrm{Re}(\mu) < -\alpha < 0$.

## Main declarations

- `Papers.arxiv_1502_03500.IsRiccatiLMISolution`,
  `Papers.arxiv_1502_03500.isRiccatiLMISolution_def`,
  `Papers.arxiv_1502_03500.isRiccatiLMISolution_iff`,
  `Papers.arxiv_1502_03500.IsRiccatiLMISolution.posDef`,
  `Papers.arxiv_1502_03500.IsRiccatiLMISolution.lmi_neg_posDef`,
  `Papers.arxiv_1502_03500.IsRiccatiLMISolution.isSymm`
- `Papers.arxiv_1502_03500.feedbackGain`,
  `Papers.arxiv_1502_03500.feedbackGain_def`,
  `Papers.arxiv_1502_03500.feedbackGain_apply`,
  `Papers.arxiv_1502_03500.exists_isRiccatiLMISolution_of_isControllable`,
  `Papers.arxiv_1502_03500.riccatiLMIMatrix`,
  `Papers.arxiv_1502_03500.isRiccatiLMISolution_riccatiLMIMatrix`
- `Papers.arxiv_1502_03500.modalClosedLoopMatrix`,
  `Papers.arxiv_1502_03500.re_lt_neg_of_isRiccatiLMISolution_mulVec`,
  `Papers.arxiv_1502_03500.re_lt_neg_of_isRiccatiLMISolution_charpoly`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section III, equations (6)–(8),
  lines 121–131.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

/-! ### 1. Riccati LMI, Feedback Gain, and Constructive Existence -/

section RiccatiLMI

/-- Symmetric positive definite solution predicate for the Riccati linear matrix inequality
$P > 0$ and $P A + A^\top P - 2 P B B^\top P + 2 \alpha P < 0$. -/
def IsRiccatiLMISolution {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ (-(P * A + Aᵀ * P - (2 : ℝ) • (P * B * Bᵀ * P) + (2 * α) • P)).PosDef

/-- Definitional unfolding of `IsRiccatiLMISolution`. -/
theorem isRiccatiLMISolution_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiLMISolution A B α P =
      (P.PosDef ∧ (-(P * A + Aᵀ * P - (2 : ℝ) • (P * B * Bᵀ * P) + (2 * α) • P)).PosDef) :=
  rfl

/-- Logical characterization of `IsRiccatiLMISolution`. -/
@[simp, grind =]
theorem isRiccatiLMISolution_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsRiccatiLMISolution A B α P ↔
      P.PosDef ∧ (-(P * A + Aᵀ * P - (2 : ℝ) • (P * B * Bᵀ * P) + (2 * α) • P)).PosDef :=
  Iff.rfl

/-- Positive definiteness of a Riccati LMI solution `P`. -/
theorem IsRiccatiLMISolution.posDef {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRiccatiLMISolution A B α P) : P.PosDef :=
  hP.1

/-- Strict negative definiteness of $P A + A^\top P - 2 P B B^\top P + 2 \alpha P$, expressed as
positive definiteness of its negation. -/
theorem IsRiccatiLMISolution.lmi_neg_posDef {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRiccatiLMISolution A B α P) :
    (-(P * A + Aᵀ * P - (2 : ℝ) • (P * B * Bᵀ * P) + (2 * α) • P)).PosDef :=
  hP.2

/-- Symmetry ($P^\top = P$) of any Riccati LMI solution over $\mathbb{R}$. -/
theorem IsRiccatiLMISolution.isSymm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRiccatiLMISolution A B α P) : P.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hP.1.isHermitian

/-- Invertibility (`IsUnit P`) of any Riccati LMI solution. -/
theorem IsRiccatiLMISolution.isUnit {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRiccatiLMISolution A B α P) : IsUnit P :=
  hP.1.isUnit

/-- Local state-feedback gain matrix $F = -B^\top P$. -/
def feedbackGain {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -Bᵀ * P

/-- Definitional unfolding of `feedbackGain`. -/
theorem feedbackGain_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    feedbackGain B P = -Bᵀ * P :=
  rfl

/-- Entrywise formula for `feedbackGain B P`. -/
@[simp, grind =]
theorem feedbackGain_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    feedbackGain B P i j = -∑ k : Fin n, B k i * P k j := by
  simp [feedbackGain_def, Matrix.mul_apply, Finset.sum_neg_distrib]

/-- Product identity $B F = -B B^\top P$ for `F = feedbackGain B P`. -/
theorem mul_feedbackGain {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    B * feedbackGain B P = -(B * Bᵀ * P) := by
  rw [feedbackGain_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma posSemidef_mul_transpose_self {l m : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) :
    (M * Mᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M

private lemma exp_neg_shifted_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β s : ℝ) :
    NormedSpace.exp (s • -(A + β • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      Real.exp (-β * s) • NormedSpace.exp ((-s) • A) := by
  have h1 : s • -(A + β • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (-β * s) • (1 : Matrix (Fin n) (Fin n) ℝ) + (-s) • A := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-β * s) • (1 : Matrix (Fin n) (Fin n) ℝ)) ((-s) • A) :=
    ((Commute.one_left A).smul_left (-β * s)).smul_right (-s)
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [h1, Matrix.exp_add_of_commute _ _ hcomm, NormedSpace.exp_real_smul_one, smul_mul_assoc,
    one_mul]

private lemma exp_neg_shifted_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β s : ℝ) :
    NormedSpace.exp (s • (-(A + β • (1 : Matrix (Fin n) (Fin n) ℝ)))ᵀ) =
      Real.exp (-β * s) • NormedSpace.exp ((-s) • Aᵀ) := by
  have hT : (-(A + β • (1 : Matrix (Fin n) (Fin n) ℝ)))ᵀ =
      -(Aᵀ + β • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  rw [hT, exp_neg_shifted_eq]

private lemma hasDerivAt_gramian_integrand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (β s : ℝ) :
    let Aβ : Matrix (Fin n) (Fin n) ℝ := -(A + β • 1)
    let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦
      NormedSpace.exp (r • Aβ) * (B * Bᵀ) * NormedSpace.exp (r • Aβᵀ)
    HasDerivAt G (Aβ * G s + G s * Aβᵀ) s := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  intro Aβ G
  have hdL : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Aβ))
      (Aβ * NormedSpace.exp (s • Aβ)) s := hasDerivAt_exp_smul_const' Aβ s
  have hdR : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Aβᵀ))
      (NormedSpace.exp (s • Aβᵀ) * Aβᵀ) s := hasDerivAt_exp_smul_const Aβᵀ s
  have hdLC : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Aβ) * (B * Bᵀ))
      ((Aβ * NormedSpace.exp (s • Aβ)) * (B * Bᵀ)) s := hdL.mul_const (B * Bᵀ)
  refine (hdLC.mul hdR).congr_deriv ?_
  dsimp only [G]
  simp only [Matrix.mul_assoc]

/-- **Constructive existence of a Riccati LMI solution from Kalman controllability.**
If $(A, B)$ is controllable (`Matrix.IsControllable A B`) and $\alpha > 0$, then there exists a
symmetric positive definite matrix $P$ satisfying
$P A + A^\top P - 2 P B B^\top P + 2 \alpha P < 0$. -/
theorem exists_isRiccatiLMISolution_of_isControllable {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {α : ℝ} (hα : 0 < α) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsRiccatiLMISolution A B α P := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  set β : ℝ := 2 * α
  set S : ℝ → ℝ := fun s ↦ Real.exp (-2 * β * s)
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.weightedControllabilityGramian A B S 0 1
  have hS_cont : Continuous S := by
    dsimp only [S]
    fun_prop
  have hW_pos : W.PosDef := by
    refine Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl zero_lt_one
      hS_cont.continuousOn (fun s _ ↦ (Real.exp_pos _).le) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact Real.exp_pos _
  have hW_inv_pos : W⁻¹.PosDef := hW_pos.inv
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pos.isUnit
  set P : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • W⁻¹
  have hP_pos : P.PosDef := hW_inv_pos.smul (by norm_num)
  refine ⟨P, hP_pos, ?_⟩
  set Aβ : Matrix (Fin n) (Fin n) ℝ := -(A + β • 1)
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    NormedSpace.exp (s • Aβ) * (B * Bᵀ) * NormedSpace.exp (s • Aβᵀ)
  have hG_eq : ∀ s : ℝ, G s =
      S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) := by
    intro s
    dsimp only [G, Aβ, S]
    rw [exp_neg_shifted_eq A β s, exp_neg_shifted_transpose_eq A β s, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
    have hexp : -β * s + -β * s = -2 * β * s := by ring
    rw [hexp, Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) B Bᵀ]
  have hW_eq_int : W = ∫ s in (0 : ℝ)..1, G s := by
    dsimp only [W]
    rw [Matrix.weightedControllabilityGramian_def]
    exact intervalIntegral.integral_congr fun s _ ↦ (hG_eq s).symm
  have hG_cont : Continuous G := by
    have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp (s • Aβ) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const Aβ s).continuousAt
    have h2 : Continuous fun s : ℝ ↦ NormedSpace.exp (s • Aβᵀ) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const Aβᵀ s).continuousAt
    exact (h1.mul continuous_const).mul h2
  have hd_int : IntervalIntegrable (fun s ↦ Aβ * G s + G s * Aβᵀ) volume 0 1 :=
    ((continuous_const.mul hG_cont).add (hG_cont.mul continuous_const)).intervalIntegrable 0 1
  have hftc : (∫ s in (0 : ℝ)..1, (Aβ * G s + G s * Aβᵀ)) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_gramian_integrand A B β s) hd_int
  have hG_int : IntervalIntegrable G volume 0 1 := hG_cont.intervalIntegrable (μ := volume) 0 1
  have hL_comm : (∫ s in (0 : ℝ)..1, Aβ * G s) = Aβ * W := by
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Aβ
    have h := L.intervalIntegral_comp_comm hG_int
    simpa only [L, ContinuousLinearMap.mul_apply', hW_eq_int] using h
  have hR_comm : (∫ s in (0 : ℝ)..1, G s * Aβᵀ) = W * Aβᵀ := by
    let R : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip Aβᵀ
    have h := R.intervalIntegral_comp_comm hG_int
    simpa only [R, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', hW_eq_int]
      using h
  have hint_add : (∫ s in (0 : ℝ)..1, (Aβ * G s + G s * Aβᵀ)) = Aβ * W + W * Aβᵀ := by
    have hint1 : IntervalIntegrable (fun s ↦ Aβ * G s) volume 0 1 :=
      (continuous_const.mul hG_cont).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s ↦ G s * Aβᵀ) volume 0 1 :=
      (hG_cont.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint1 hint2, hL_comm, hR_comm]
  have hG0 : G 0 = B * Bᵀ := by
    simp [G]
  have hlyapW : A * W + W * Aᵀ + (2 * β) • W = B * Bᵀ - G 1 := by
    have hAβW : Aβ * W + W * Aβᵀ = -(A * W + W * Aᵀ + (2 * β) • W) := by
      have h1 : Aβ * W = -(A * W) - β • W := by
        dsimp only [Aβ]
        rw [Matrix.neg_mul, Matrix.add_mul, smul_mul_assoc, one_mul, neg_add_rev, sub_eq_add_neg,
          add_comm]
      have h2 : W * Aβᵀ = -(W * Aᵀ) - β • W := by
        dsimp only [Aβ]
        rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.mul_neg, Matrix.mul_add, mul_smul_comm, mul_one,
          neg_add_rev, sub_eq_add_neg, add_comm]
      rw [h1, h2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have heq : G 1 - B * Bᵀ = -(A * W + W * Aᵀ + (2 * β) • W) := by
      rw [← hG0, ← hftc, hint_add, hAβW]
    have hneg := congrArg Neg.neg heq
    simpa only [neg_sub, neg_neg] using hneg.symm
  have hWP : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
  have hPW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW_det
  have hWinv_lyap : W⁻¹ * A + Aᵀ * W⁻¹ + (2 * β) • W⁻¹ =
      W⁻¹ * (B * Bᵀ) * W⁻¹ - W⁻¹ * G 1 * W⁻¹ := by
    have hcong := congrArg (fun M ↦ W⁻¹ * M * W⁻¹) hlyapW
    have hlhs : W⁻¹ * (A * W + W * Aᵀ + (2 * β) • W) * W⁻¹ =
        W⁻¹ * A + Aᵀ * W⁻¹ + (2 * β) • W⁻¹ := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      have t1 : W⁻¹ * (A * W) * W⁻¹ = W⁻¹ * A := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hWP, Matrix.mul_one]
      have t2 : W⁻¹ * (W * Aᵀ) * W⁻¹ = Aᵀ * W⁻¹ := by
        rw [← Matrix.mul_assoc W⁻¹ W Aᵀ, hPW, Matrix.one_mul]
      have t3 : W⁻¹ * ((2 * β) • W) * W⁻¹ = (2 * β) • W⁻¹ := by
        rw [mul_smul_comm, smul_mul_assoc, hPW, Matrix.one_mul]
      rw [t1, t2, t3]
    have hrhs : W⁻¹ * (B * Bᵀ - G 1) * W⁻¹ = W⁻¹ * (B * Bᵀ) * W⁻¹ - W⁻¹ * G 1 * W⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rwa [hlhs, hrhs] at hcong
  have hWinv_eq : W⁻¹ = (2 : ℝ) • P := by
    dsimp only [P]
    rw [smul_smul]
    norm_num
  have hP_lyap : -(P * A + Aᵀ * P - (2 : ℝ) • (P * B * Bᵀ * P) + (2 * α) • P) =
      (2 * α) • P + (2 : ℝ) • (P * G 1 * P) := by
    have h1 := hWinv_lyap
    rw [hWinv_eq] at h1
    have hlhs : ((2 : ℝ) • P) * A + Aᵀ * ((2 : ℝ) • P) + (2 * β) • ((2 : ℝ) • P) =
        (2 : ℝ) • (P * A + Aᵀ * P + (2 * α) • P + (2 * α) • P) := by
      dsimp only [β]
      ext i j
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrhs : ((2 : ℝ) • P) * (B * Bᵀ) * ((2 : ℝ) • P) -
        ((2 : ℝ) • P) * G 1 * ((2 : ℝ) • P) =
        (2 : ℝ) • ((2 : ℝ) • (P * B * Bᵀ * P) - (2 : ℝ) • (P * G 1 * P)) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs, hrhs] at h1
    have hhalf := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) • M) h1
    simp only [smul_smul] at hhalf
    norm_num at hhalf
    ext i j
    have hij := congrFun (congrFun hhalf i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    linarith
  rw [hP_lyap]
  have h2αP_pos : ((2 * α) • P).PosDef := hP_pos.smul (by linarith)
  have hPG1P_psd : ((2 : ℝ) • (P * G 1 * P)).PosSemidef := by
    let M₁ : Matrix (Fin n) (Fin m) ℝ := P * (NormedSpace.exp ((1 : ℝ) • Aβ) * B)
    have hPherm : Pᵀ = P := Matrix.isHermitian_iff_isSymm.mp hP_pos.isHermitian
    have hfac : P * G 1 * P = M₁ * M₁ᵀ := by
      dsimp only [G, M₁]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPherm, ← Matrix.exp_transpose,
        Matrix.transpose_smul, one_smul, one_smul]
      simp only [Matrix.mul_assoc]
    rw [hfac]
    exact (posSemidef_mul_transpose_self M₁).smul (by norm_num)
  exact h2αP_pos.add_posSemidef hPG1P_psd

/-- Canonical symmetric positive definite matrix solving the Riccati LMI for a controllable pair
$(A, B)$ and decay margin $\alpha > 0$. -/
noncomputable def riccatiLMIMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B) {α : ℝ} (hα : 0 < α) :
    Matrix (Fin n) (Fin n) ℝ :=
  (exists_isRiccatiLMISolution_of_isControllable hctrl hα).choose

/-- `riccatiLMIMatrix hctrl hα` satisfies `IsRiccatiLMISolution A B α`. -/
theorem isRiccatiLMISolution_riccatiLMIMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B) {α : ℝ} (hα : 0 < α) :
    IsRiccatiLMISolution A B α (riccatiLMIMatrix hctrl hα) :=
  (exists_isRiccatiLMISolution_of_isControllable hctrl hα).choose_spec

end RiccatiLMI

/-! ### 2. Modal Hurwitz Stability of $A + c \lambda B F$ -/

section ModalHurwitz

/-- Complex modal closed-loop matrix $A_{\mathbb{C}} + (c \lambda) (B F)_{\mathbb{C}}$ associated
with a Laplacian eigenvalue $\lambda \in \mathbb{C}$ and coupling scalar $c \in \mathbb{R}$. -/
def modalClosedLoopMatrix {n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map Complex.ofReal + ((c : ℂ) * lam) • BF.map Complex.ofReal

/-- Definitional unfolding of `modalClosedLoopMatrix`. -/
theorem modalClosedLoopMatrix_def {n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (lam : ℂ) :
    modalClosedLoopMatrix A BF c lam =
      A.map Complex.ofReal + ((c : ℂ) * lam) • BF.map Complex.ofReal :=
  rfl

/-- Entrywise formula for `modalClosedLoopMatrix`. -/
@[simp, grind =]
theorem modalClosedLoopMatrix_apply {n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (lam : ℂ)
    (i j : Fin n) :
    modalClosedLoopMatrix A BF c lam i j = (A i j : ℂ) + (c : ℂ) * lam * (BF i j : ℂ) := by
  simp [modalClosedLoopMatrix_def, mul_assoc]

private lemma re_star_dotProduct_map_ofReal_mulVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℂ) :
    (star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ (fun i ↦ (z i).re)) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ (fun i ↦ (z i).im)) := by
  set u : Fin n → ℝ := fun i ↦ (z i).re
  set v : Fin n → ℝ := fun i ↦ (z i).im
  have h1 :
      (star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z)).re =
        ∑ i : Fin n, ∑ j : Fin n, S i j * (u i * u j + v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, v, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma re_star_dotProduct_map_ofReal_pos_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z)).re := by
  rw [re_star_dotProduct_map_ofReal_mulVec S z]
  set u : Fin n → ℝ := fun i ↦ (z i).re
  set v : Fin n → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hz
    ext i
    exact Complex.ext (congrFun hnot.1 i) (congrFun hnot.2 i)
  rcases huv with hu | hv
  · have h1 : 0 < u ⬝ᵥ (S *ᵥ u) := by simpa [star_trivial] using hS.dotProduct_mulVec_pos hu
    have h2 : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
      simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg v
    linarith
  · have h1 : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by
      simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg u
    have h2 : 0 < v ⬝ᵥ (S *ᵥ v) := by simpa [star_trivial] using hS.dotProduct_mulVec_pos hv
    linarith

private lemma re_star_dotProduct_map_ofReal_nonneg_of_posSemidef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (z : Fin n → ℂ) :
    0 ≤ (star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z)).re := by
  rw [re_star_dotProduct_map_ofReal_mulVec S z]
  have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ (fun i ↦ (z i).re)) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ (fun i ↦ (z i).im)) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_nonneg _
  linarith

private lemma map_ofReal_mul {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma conjTranspose_map_ofReal {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (X.map Complex.ofReal)ᴴ = Xᵀ.map Complex.ofReal := by
  ext i j
  simp

/-- **Modal Hurwitz eigenvalue margin from the Riccati LMI (eigenvector form).**
If $P$ solves `IsRiccatiLMISolution A B α P`, $F = -B^\top P$, and $1 \le c\,\mathrm{Re}(\lambda)$,
then every nonzero complex eigenvector $z \ne 0$ of $A + c \lambda B F$ with eigenvalue $\mu$
satisfies $\mathrm{Re}(\mu) < -\alpha$. -/
theorem re_lt_neg_of_isRiccatiLMISolution_mulVec {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} {lam μ : ℂ} (hc : 1 ≤ c * lam.re) {z : Fin n → ℂ} (hz : z ≠ 0)
    (heig : modalClosedLoopMatrix A (B * feedbackGain B P) c lam *ᵥ z = μ • z) :
    μ.re < -α := by
  set M := modalClosedLoopMatrix A (B * feedbackGain B P) c lam
  set Pℂ : Matrix (Fin n) (Fin n) ℂ := P.map Complex.ofReal
  have hPsymm : P.IsSymm := hP.isSymm
  have hPℂ_herm : Pℂᴴ = Pℂ := by
    rw [conjTranspose_map_ofReal, hPsymm.eq]
  have hquad_pos : 0 < (star z ⬝ᵥ (Pℂ *ᵥ z)).re :=
    re_star_dotProduct_map_ofReal_pos_of_posDef hP.posDef hz
  have hsum_quad :
      (star z ⬝ᵥ ((Pℂ * M + Mᴴ * Pℂ) *ᵥ z)).re = 2 * μ.re * (star z ⬝ᵥ (Pℂ *ᵥ z)).re := by
    have h1 : star z ⬝ᵥ ((Pℂ * M) *ᵥ z) = μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : star z ⬝ᵥ ((Mᴴ * Pℂ) *ᵥ z) = star μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
      calc
        star z ⬝ᵥ ((Mᴴ * Pℂ) *ᵥ z) = (star z ᵥ* Mᴴ) ⬝ᵥ (Pℂ *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star (M *ᵥ z) ⬝ᵥ (Pℂ *ᵥ z) := by rw [Matrix.vecMul_conjTranspose, star_star]
        _ = star (μ • z) ⬝ᵥ (Pℂ *ᵥ z) := by rw [heig]
        _ = star μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by rw [star_smul, smul_dotProduct, smul_eq_mul]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2, ← add_mul]
    have hμadd : μ + star μ = (2 * μ.re : ℝ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hμadd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  set R : Matrix (Fin n) (Fin n) ℝ := P * B * Bᵀ * P
  have hBF : B * feedbackGain B P = -(B * Bᵀ * P) := mul_feedbackGain B P
  have hlyap_mat :
      Pℂ * M + Mᴴ * Pℂ =
        (P * A + Aᵀ * P - (2 * (c * lam.re)) • R).map Complex.ofReal := by
    dsimp only [M, modalClosedLoopMatrix, Pℂ, R]
    rw [hBF, Matrix.map_neg _ Complex.ofReal_neg, smul_neg, ← sub_eq_add_neg]
    have hM_adj : (A.map Complex.ofReal - ((c : ℂ) * lam) • (B * Bᵀ * P).map Complex.ofReal)ᴴ =
        Aᵀ.map Complex.ofReal - ((c : ℂ) * star lam) • (P * B * Bᵀ).map Complex.ofReal := by
      rw [Matrix.conjTranspose_sub, conjTranspose_map_ofReal, Matrix.conjTranspose_smul,
        conjTranspose_map_ofReal, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def]
      congr 2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm.eq,
        Matrix.mul_assoc]
    rw [Matrix.mul_sub, hM_adj, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      ← map_ofReal_mul P A, ← map_ofReal_mul Aᵀ P, ← map_ofReal_mul P (B * Bᵀ * P),
      ← map_ofReal_mul (P * B * Bᵀ) P]
    have hR1 : P * (B * Bᵀ * P) = P * B * Bᵀ * P := by simp only [Matrix.mul_assoc]
    rw [hR1]
    have hsc : (c : ℂ) * lam + (c : ℂ) * star lam = (2 : ℂ) * ((c : ℂ) * (lam.re : ℂ)) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have hsc_ij := congrArg (fun w : ℂ ↦ w * ((P * B * Bᵀ * P) i j : ℂ)) hsc
    linear_combination -hsc_ij
  set Q : Matrix (Fin n) (Fin n) ℝ :=
    -(P * A + Aᵀ * P - (2 : ℝ) • R + (2 * α) • P)
  have hQ_pos : Q.PosDef := hP.lmi_neg_posDef
  have hdecomp : P * A + Aᵀ * P - (2 * (c * lam.re)) • R =
      -Q - (2 * α) • P - (2 * (c * lam.re - 1)) • R := by
    dsimp only [Q]
    rw [neg_neg, show (2 * (c * lam.re) : ℝ) = 2 + 2 * (c * lam.re - 1) by ring, add_smul]
    abel
  have hR_psd : R.PosSemidef := by
    have hR_fac : R = (P * B) * (P * B)ᵀ := by
      dsimp only [R]
      rw [Matrix.transpose_mul, hPsymm.eq]
      simp only [Matrix.mul_assoc]
    rw [hR_fac]
    exact posSemidef_mul_transpose_self (P * B)
  have hrem_psd : ((2 * (c * lam.re - 1)) • R).PosSemidef :=
    hR_psd.smul (by linarith)
  have hQ_quad : 0 < (star z ⬝ᵥ (Q.map Complex.ofReal *ᵥ z)).re :=
    re_star_dotProduct_map_ofReal_pos_of_posDef hQ_pos hz
  have hrem_quad : 0 ≤ (star z ⬝ᵥ (((2 * (c * lam.re - 1)) • R).map Complex.ofReal *ᵥ z)).re :=
    re_star_dotProduct_map_ofReal_nonneg_of_posSemidef hrem_psd z
  have hmap_decomp :
      (P * A + Aᵀ * P - (2 * (c * lam.re)) • R).map Complex.ofReal =
        -Q.map Complex.ofReal - ((2 * α : ℝ) : ℂ) • Pℂ -
          ((2 * (c * lam.re - 1)) • R).map Complex.ofReal := by
    rw [hdecomp]
    ext i j
    simp [Pℂ]
  have hineq : 2 * μ.re * (star z ⬝ᵥ (Pℂ *ᵥ z)).re < -2 * α * (star z ⬝ᵥ (Pℂ *ᵥ z)).re := by
    rw [← hsum_quad, hlyap_mat, hmap_decomp]
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.neg_re]
    have hα_re : (((2 * α : ℝ) : ℂ) * (star z ⬝ᵥ (Pℂ *ᵥ z))).re =
        2 * α * (star z ⬝ᵥ (Pℂ *ᵥ z)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hα_re]
    linarith
  nlinarith

/-- Helper extracting a nonzero complex eigenvector from a root of a complex matrix characteristic
polynomial. -/
theorem exists_eigenvector_of_eval_charpoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {μ : ℂ} (hμ : H.charpoly.eval μ = 0) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ H *ᵥ w = μ • w := by
  have hdet0 : (μ • (1 : Matrix ι ι ℂ) - H).det = 0 := by
    have h1 := Matrix.eval_charpoly H μ
    have hsc : Matrix.scalar ι μ = μ • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hsc, hμ] at h1
    exact h1.symm
  have hnot_unit : ¬IsUnit (μ • (1 : Matrix ι ι ℂ) - H) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr hdet0
  have hnot_inj : ¬Function.Injective (μ • (1 : Matrix ι ι ℂ) - H).mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit]
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot_inj
  refine ⟨u - v, sub_ne_zero.mpr huv_ne, ?_⟩
  have hsub : (μ • (1 : Matrix ι ι ℂ) - H) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv_eq, sub_self]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

/-- **Modal Hurwitz eigenvalue margin (characteristic polynomial root form).**
Under `IsRiccatiLMISolution A B α P` and $1 \le c\,\mathrm{Re}(\lambda)$, every root $\mu$ of the
characteristic polynomial of `modalClosedLoopMatrix A (B * feedbackGain B P) c lam` satisfies
$\mathrm{Re}(\mu) < -\alpha$ (and when $\alpha > 0$, $\mathrm{Re}(\mu) < 0$). -/
theorem re_lt_neg_of_isRiccatiLMISolution_charpoly {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} {lam μ : ℂ} (hc : 1 ≤ c * lam.re)
    (hroot : (modalClosedLoopMatrix A (B * feedbackGain B P) c lam).charpoly.eval μ = 0) :
    μ.re < -α := by
  obtain ⟨z, hz, heig⟩ := exists_eigenvector_of_eval_charpoly_eq_zero _ hroot
  exact re_lt_neg_of_isRiccatiLMISolution_mulVec hP hc hz heig

end ModalHurwitz

end Papers.arxiv_1502_03500
