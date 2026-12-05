module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karina Gulyaeva, Sergei Kalmykov, Elena
   Prilepkina, "Extremal decomposition problems in the Euclidean space", arXiv:1511.01662v1,
   https://arxiv.org/abs/1511.01662. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_01662.Defs
public import Papers.arxiv_1511_01662.RemovableSingularity
public import Papers.arxiv_1511_01662.Uniqueness
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Ball Green Function and 3D Unit-Ball Neumann Function

Explicit Robin functions and regular constants for Euclidean balls and the 3D unit-ball Neumann
function, in Lean with standard axioms.

## Main declarations

* Ball Dirichlet Green kernel: `Papers.arxiv_1511_01662.ballDirichletGreen`,
  `ballDirichletGreen_def`, `ballDirichletGreen_comm`, `ballDirichletGreen_eq_zero_of_mem_sphere`,
  `isRobinFunction_ballDirichletGreen`, `isWeakRobinPair_ball`, `isAdmissiblePair_ball`,
  `harmonicRadius_ball`, `robinFunction_ball_eq`, `tendsto_ballDirichletGreen_atTop`.
* 3D unit-ball Neumann function: `Papers.arxiv_1511_01662.reflectionPoly3D`,
  `reflectionPoly3D_def`, `reflectionPoly3D_comm`, `reflectionPoly3D_nonneg`,
  `reflectionPoly3D_pos`, `unitBallNeumann3D`, `unitBallNeumann3D_def`, `unitBallNeumann3D_comm`,
  `unitBallNeumann3D_eq_paper`, `unitBallNeumann3D_regularConst`,
  `unitBallNeumann3D_regularConst_def`, `unitBallNeumann3D_regularConst_pos`,
  `isRobinFunction_unitBallNeumann3D`, `isWeakRobinPair_unitBall_empty`,
  `isAdmissiblePair_unitBall_empty`, `reducedModulus_unitBall_empty_two`,
  `reducedModulus_unitBall_empty_two_ne_zero`.

## Source correspondence

* Euclidean harmonic radius, 3D unit-ball Neumann function, and two-pole reduced modulus
  (`arXiv:1511.01662v1`, `main.tex` lines 103–115, 378–395, 461–480).
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. General Euclidean ball Dirichlet Green kernel -/

section BallGreen

/-- Explicit Dirichlet Green kernel of `Metric.ball c ρ` in `ℝⁿ` (`n ≥ 3`). -/
def ballDirichletGreen (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ (2 - (n : ℝ)) * TauCeti.ballGreenKernel n (ρ⁻¹ • (z₀ - c)) (ρ⁻¹ • (z - c))

theorem ballDirichletGreen_def (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin n)) : ballDirichletGreen n c ρ z₀ z =
      ρ ^ (2 - (n : ℝ)) * TauCeti.ballGreenKernel n (ρ⁻¹ • (z₀ - c)) (ρ⁻¹ • (z - c)) := by rfl

/-- Symmetry of the ball Dirichlet Green kernel in pole and evaluation point. -/
theorem ballDirichletGreen_comm (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin n)) :
    ballDirichletGreen n c ρ z₀ z = ballDirichletGreen n c ρ z z₀ := by
  rw [ballDirichletGreen_def, ballDirichletGreen_def, TauCeti.ballGreenKernel_comm]

/-- Vanishing of the ball Dirichlet Green kernel on `Metric.sphere c ρ`. -/
theorem ballDirichletGreen_eq_zero_of_mem_sphere (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (z₀ : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.sphere c ρ) :
    ballDirichletGreen n c ρ z₀ z = 0 := by
  have hnorm : ‖ρ⁻¹ • (z - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← dist_eq_norm,
      mem_sphere.mp hz, inv_mul_cancel₀ hρ.ne']
  rw [ballDirichletGreen_def, TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right _ hnorm,
    mul_zero]

private lemma fundamentalConst_eq_ballGreenCorrector_const (n : ℕ) :
    ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ =
      fundamentalConst n := by
  rw [fundamentalConst_def, unitSphereArea_eq_mul_volume_unitBall]; ring_nf

private lemma ballDirichletGreen_sub_fundamental (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (z₀ z : EuclideanSpace ℝ (Fin n)) :
    ballDirichletGreen n c ρ z₀ z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)) =
      -(ρ ^ (2 - (n : ℝ)) *
        TauCeti.ballGreenCorrector n (ρ⁻¹ • (z₀ - c)) (ρ⁻¹ • (z - c))) := by
  rw [ballDirichletGreen_def, TauCeti.ballGreenKernel_def, mul_sub, ← smul_sub,
    sub_sub_sub_cancel_right, TauCeti.newtonianKernel_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← mul_assoc,
    ← Real.mul_rpow hρ.le (inv_nonneg.mpr hρ.le), mul_inv_cancel₀ hρ.ne', Real.one_rpow,
    one_mul, newtonianKernel_eq_fundamentalConst_mul]; ring

/-- `ballDirichletGreen n c ρ z₀` is a weak Robin function on `Metric.ball c ρ` with full
Dirichlet boundary and regular constant `-λ_n * ((ρ^2 - ‖z₀ - c‖^2) / ρ)^(2 - n)`. -/
theorem isRobinFunction_ballDirichletGreen {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ Metric.ball c ρ) :
    IsRobinFunction (Metric.ball c ρ) (frontier (Metric.ball c ρ)) z₀
      (ballDirichletGreen n c ρ z₀)
      (-fundamentalConst n * ((ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ) ^ (2 - (n : ℝ))) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z₀ - c)
  have hx₀ : ‖x₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← dist_eq_norm, inv_mul_lt_iff₀ hρ,
      mul_one]; exact mem_ball.mp hz₀
  have hharm : ∀ z ∈ closedBall c ρ \ {z₀}, HarmonicAt (ballDirichletGreen n c ρ z₀) z :=
    fun z ⟨hz_cb, hz_ne⟩ ↦ by
      have hy₀ : ‖ρ⁻¹ • (z - c)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← dist_eq_norm,
          inv_mul_le_iff₀ hρ, mul_one]; exact mem_closedBall.mp hz_cb
      have hmul := (mul_le_of_le_one_right (norm_nonneg _) hy₀).trans_lt hx₀
      have hne : ρ⁻¹ • (z - c) ≠ x₀ := fun heq ↦ hz_ne (by
        simpa [x₀, smul_smul, mul_inv_cancel₀ hρ.ne'] using congrArg (fun w ↦ ρ • w + c) heq)
      have hcomp := (TauCeti.harmonicAt_comp_const_add_smul_iff (-(ρ⁻¹ • c))
        (inv_ne_zero hρ.ne')).mpr ((show -(ρ⁻¹ • c) + ρ⁻¹ • z = ρ⁻¹ • (z - c) by
          rw [smul_sub, sub_eq_neg_add, add_comm]).symm ▸ TauCeti.harmonicAt_ballGreenKernel
            (n := n) (x := x₀) (y := ρ⁻¹ • (z - c)) hne
            (TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hmul.ne))
      rw [show ballDirichletGreen n c ρ z₀ = ρ ^ (2 - (n : ℝ)) • fun w ↦
          TauCeti.ballGreenKernel n x₀ (-(ρ⁻¹ • c) + ρ⁻¹ • w) from funext fun w ↦ by
        simp [ballDirichletGreen_def, x₀, smul_sub, sub_eq_neg_add, add_comm]]
      exact hcomp.const_smul
  have htend : Tendsto
      (fun z ↦ ballDirichletGreen n c ρ z₀ z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))
      (𝓝[≠] z₀) (𝓝 (-fundamentalConst n * ((ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ) ^ (2 - (n : ℝ)))) := by
    have hcorr := TauCeti.harmonicAt_ballGreenCorrector (n := n)
      (TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by nlinarith [norm_nonneg x₀]))
    have hf : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ⁻¹ • (z - c)) z₀ := by fun_prop
    have hcont : ContinuousAt (fun z ↦ -(ρ ^ (2 - (n : ℝ)) *
        TauCeti.ballGreenCorrector n x₀ (ρ⁻¹ • (z - c)))) z₀ :=
      ((hcorr.1.continuousAt.comp_of_eq hf rfl).const_mul (ρ ^ (2 - (n : ℝ)))).neg
    have hval : -(ρ ^ (2 - (n : ℝ)) * TauCeti.ballGreenCorrector n x₀ (ρ⁻¹ • (z₀ - c))) =
        -fundamentalConst n * ((ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ) ^ (2 - (n : ℝ)) := by
      change -(ρ ^ (2 - (n : ℝ)) * TauCeti.ballGreenCorrector n x₀ x₀) = _
      rw [TauCeti.ballGreenCorrector_def, fundamentalConst_eq_ballGreenCorrector_const]
      have h1x : 0 < 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
      have hrad : ρ * (1 - ‖x₀‖ ^ 2) = (ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ := by
        simp only [x₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]; field_simp [hρ.ne']
      rw [show ‖x₀‖ ^ 2 * ‖x₀‖ ^ 2 - 2 * ⟪x₀, x₀⟫_ℝ + 1 = (1 - ‖x₀‖ ^ 2) ^ 2 by
          rw [real_inner_self_eq_norm_sq]; ring, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1x.le]
      rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, ← hrad, Real.mul_rpow hρ.le h1x.le]; ring
    rw [funext (ballDirichletGreen_sub_fundamental n c hρ z₀)]
    simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact isRobinFunction_frontier_of_harmonicOnNhd (by omega) (isBoundedDomain_ball c hρ) hz₀
    (fun z hz ↦ hharm z ⟨ball_subset_closedBall hz.1, hz.2⟩)
    (closure_ball c hρ.ne' ▸ fun z hz ↦ (hharm z hz).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ ballDirichletGreen_eq_zero_of_mem_sphere n c hρ z₀ (frontier_ball c hρ.ne' ▸ hz))
    htend

/-- `(Metric.ball c ρ, frontier (Metric.ball c ρ))` is a weak Robin pair for `n ≥ 3`, `ρ > 0`. -/
theorem isWeakRobinPair_ball {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) : IsWeakRobinPair (Metric.ball c ρ) (frontier (Metric.ball c ρ)) :=
  isWeakRobinPair_iff.mpr ⟨hn, isBoundedDomain_ball c hρ, subset_rfl, isClosed_frontier,
    fun z₀ hz₀ ↦ ⟨ballDirichletGreen n c ρ z₀, _, isRobinFunction_ballDirichletGreen hn c hρ hz₀⟩⟩

/-- `(Metric.ball c ρ, frontier (Metric.ball c ρ))` is an admissible pair for `n ≥ 3`, `ρ > 0`. -/
theorem isAdmissiblePair_ball {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) : IsAdmissiblePair (Metric.ball c ρ) (frontier (Metric.ball c ρ)) :=
  (isWeakRobinPair_ball hn c hρ).isAdmissiblePair_frontier

/-- The ball Dirichlet Green function is locally Lipschitz off finitely many points and admissible
(with empty exceptional set $E = \emptyset$), witnessing non-vacuity of
`IsLocallyLipOffFiniteAdmissible`. -/
theorem isLocallyLipOffFiniteAdmissible_ballDirichletGreen {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ Metric.ball c ρ) :
    IsLocallyLipOffFiniteAdmissible (Metric.ball c ρ) (frontier (Metric.ball c ρ))
      ![z₀] ![1] ![-fundamentalConst n * ((ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ) ^ (2 - (n : ℝ))]
      (ballDirichletGreen n c ρ z₀) := by
  have hg := isRobinFunction_ballDirichletGreen hn c hρ hz₀
  have hrange : Set.range (![z₀] : Fin 1 → EuclideanSpace ℝ (Fin n)) = {z₀} := by
    ext x; simp
  refine isLocallyLipOffFiniteAdmissible_iff.mpr ⟨hg.isBoundedDomain, ⟨∅, Set.finite_empty, ?_⟩,
    by simpa [hrange] using hg.continuousOn, hg.eq_zero_on, fun k ↦ ?_, fun r hr ↦ ?_⟩
  · intro x hx
    rw [Set.union_empty, hrange] at hx
    have hopen : IsOpen (Metric.ball c ρ \ {z₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hlip := ContDiffOn.locallyLipschitzOn (convex_ball x ε)
      ((hg.contDiffOn.mono hball).of_le one_le_two) (Metric.mem_ball_self hε)
    obtain ⟨K, t, ht, hK⟩ := hlip
    refine ⟨K, t, ?_, hK⟩
    rw [Set.union_empty, hrange]
    rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))] at ht
    exact nhdsWithin_le_nhds ht
  · fin_cases k
    simpa [one_mul] using hg.tendsto_sub
  · have hp : puncturedDomain (Metric.ball c ρ) ![z₀] r = Metric.ball c ρ \ Metric.ball z₀ r := by
      ext x
      simp only [mem_puncturedDomain_iff, Set.mem_sdiff, Metric.mem_ball, not_lt,
        Fin.forall_fin_one, Matrix.cons_val_zero]
    rw [hp]
    exact hg.integrableOn_norm_gradient_sq_sdiff_ball hr

/-- Concrete 3D unit-ball non-vacuity witness for `IsLocallyLipOffFiniteAdmissible`. -/
theorem isLocallyLipOffFiniteAdmissible_unitBall3D_witness :
    IsLocallyLipOffFiniteAdmissible (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
      ![0] ![1] ![-(4 * Real.pi)⁻¹] (ballDirichletGreen 3 0 1 0) := by
  have h := isLocallyLipOffFiniteAdmissible_ballDirichletGreen (n := 3) le_rfl 0 zero_lt_one
    (Metric.mem_ball_self zero_lt_one)
  have hb : (![-fundamentalConst 3 * ((1 ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 3)) - 0‖ ^ 2) / 1) ^
      (2 - ((3 : ℕ) : ℝ))] : Fin 1 → ℝ) = ![-(4 * Real.pi)⁻¹] := by
    ext k; fin_cases k
    simp [fundamentalConst_three]
  exact hb ▸ h

private lemma robinFunction_ball_eq_and_const {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ ball c ρ) :
    EqOn (robinFunction (ball c ρ) (frontier (ball c ρ)) z₀) (ballDirichletGreen n c ρ z₀)
        (closedBall c ρ \ {z₀}) ∧
      robinRegularConst (ball c ρ) (frontier (ball c ρ)) z₀ =
        -fundamentalConst n * ((ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ) ^ (2 - (n : ℝ)) := by
  have heq := ((isWeakRobinPair_ball hn c hρ).isRobinFunction_robinFunction hz₀).eq_of_nonempty
    hn ((isBoundedDomain_ball c hρ).frontier_nonempty (by omega))
    (isRobinFunction_ballDirichletGreen hn c hρ hz₀)
  rw [closure_ball c hρ.ne', robinFunction_self] at heq; exact heq

/-- Exact harmonic radius `r(B(c, ρ), z₀) = (ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ` of a Euclidean ball. -/
theorem harmonicRadius_ball {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ Metric.ball c ρ) :
    harmonicRadius (Metric.ball c ρ) z₀ = (ρ ^ 2 - ‖z₀ - c‖ ^ 2) / ρ := by
  have hlt := mem_ball.mp hz₀; rw [dist_eq_norm] at hlt
  exact harmonicRadius_apply ▸ robinRadius_eq_of_diag hn
    (div_pos (by nlinarith [norm_nonneg (z₀ - c)]) hρ)
    (robinFunction_self.trans (robinFunction_ball_eq_and_const hn c hρ hz₀).2)

/-- On `Metric.closedBall c ρ \ {z₀}`, `robinFunction` agrees with `ballDirichletGreen`. -/
theorem robinFunction_ball_eq {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ Metric.ball c ρ) :
    Set.EqOn (robinFunction (Metric.ball c ρ) (frontier (Metric.ball c ρ)) z₀)
      (ballDirichletGreen n c ρ z₀) (Metric.closedBall c ρ \ {z₀}) :=
  (robinFunction_ball_eq_and_const hn c hρ hz₀).1

/-- Asymptotics as `ρ → ∞` for `Metric.ball 0 ρ` (`n ≥ 3`): `ballDirichletGreen n 0 ρ z₀ z` tends
to `fundamentalConst n * ‖z - z₀‖ ^ (2 - n)` and `robinRegularConst` tends to `0`. -/
theorem tendsto_ballDirichletGreen_atTop {n : ℕ} (hn : 3 ≤ n)
    (z₀ z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ρ ↦ ballDirichletGreen n 0 ρ z₀ z) atTop
        (𝓝 (fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)))) ∧
      Tendsto (fun ρ ↦ robinRegularConst (Metric.ball 0 ρ) (frontier (Metric.ball 0 ρ)) z₀)
        atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (2 - (n : ℝ))) atTop (𝓝 0) := by
    rw [show (2 : ℝ) - n = -((n : ℝ) - 2) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr (by exact_mod_cast (show 2 < n by omega)))
  have hs : ∀ v : EuclideanSpace ℝ (Fin n), Tendsto (fun ρ : ℝ ↦ ρ⁻¹ • v) atTop (𝓝 0) :=
    fun v ↦ by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
  refine ⟨?_, ?_⟩
  · have hsub : ∀ᶠ ρ in atTop, ballDirichletGreen n 0 ρ z₀ z =
        fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ)) - fundamentalConst n * (ρ ^ (2 - (n : ℝ)) *
          (‖ρ⁻¹ • z₀‖ ^ 2 * ‖ρ⁻¹ • z‖ ^ 2 - 2 * ⟪ρ⁻¹ • z₀, ρ⁻¹ • z⟫_ℝ + 1) ^
            ((2 - (n : ℝ)) / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have h1 := ballDirichletGreen_sub_fundamental n 0 hρ z₀ z
      rw [sub_zero, sub_zero, TauCeti.ballGreenCorrector_def,
        fundamentalConst_eq_ballGreenCorrector_const] at h1; linarith
    have hp : Tendsto (fun ρ : ℝ ↦
        ‖ρ⁻¹ • z₀‖ ^ 2 * ‖ρ⁻¹ • z‖ ^ 2 - 2 * ⟪ρ⁻¹ • z₀, ρ⁻¹ • z⟫_ℝ + 1) atTop (𝓝 1) := by
      simpa using ((((hs z₀).norm.pow 2).mul ((hs z).norm.pow 2)).sub
        (((hs z₀).inner (hs z)).const_mul 2)).add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (tendsto_const_nhds.sub ((hrpow0.mul (hp.rpow_const (Or.inl one_ne_zero))
      ).const_mul (fundamentalConst n))).congr' (hsub.mono fun _ h ↦ h.symm)
  · have hreg : ∀ᶠ ρ in atTop, robinRegularConst (ball 0 ρ) (frontier (ball 0 ρ)) z₀ =
        -fundamentalConst n * ((ρ ^ 2 - ‖z₀‖ ^ 2) / ρ) ^ (2 - (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop ‖z₀‖] with ρ hρ
      simpa [sub_zero] using (robinFunction_ball_eq_and_const hn 0 ((norm_nonneg z₀).trans_lt hρ)
        (by simpa [mem_ball, dist_zero_right] using hρ)).2
    have hdiv : Tendsto (fun ρ : ℝ ↦ (ρ ^ 2 - ‖z₀‖ ^ 2) / ρ) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := -1)))
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_ge_atTop (max (‖z₀‖ ^ 2) 1)] with ρ hρ hmax
      have hle : ‖z₀‖ ^ 2 * ρ⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ hρ).mpr (by simpa using (le_max_left _ _).trans hmax)
      rw [show (ρ ^ 2 - ‖z₀‖ ^ 2) / ρ = ρ - ‖z₀‖ ^ 2 * ρ⁻¹ by field_simp [hρ.ne']]
      simp only [id_eq]; linarith
    simpa using ((hrpow0.comp hdiv).const_mul (-fundamentalConst n)).congr'
      (hreg.mono fun _ h ↦ h.symm)

end BallGreen

/-! ### 2. The 3D unit-ball Neumann function -/

section UnitBallNeumann

/-- Reflection polynomial `P(x, y) = ‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` in `ℝ³`. -/
def reflectionPoly3D (x y : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1
theorem reflectionPoly3D_def (x y : EuclideanSpace ℝ (Fin 3)) :
    reflectionPoly3D x y = ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by rfl
theorem reflectionPoly3D_comm (x y : EuclideanSpace ℝ (Fin 3)) :
    reflectionPoly3D x y = reflectionPoly3D y x := by
  rw [reflectionPoly3D_def, reflectionPoly3D_def, mul_comm (‖x‖ ^ 2), real_inner_comm]
theorem reflectionPoly3D_nonneg (x y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ reflectionPoly3D x y :=
  (sq_nonneg (1 - ‖x‖ * ‖y‖)).trans (TauCeti.one_sub_norm_mul_norm_sq_le x y)

/-- Strict positivity of `reflectionPoly3D x y` whenever `‖x‖ * ‖y‖ ≠ 1`. -/
theorem reflectionPoly3D_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (h : ‖x‖ * ‖y‖ ≠ 1) : 0 < reflectionPoly3D x y :=
  TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos h
private lemma log_arg_pos {x y : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ * ‖y‖ < 1) :
    0 < 1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y) := by
  linarith [(real_inner_le_norm x y).trans_lt h, Real.sqrt_nonneg (reflectionPoly3D x y)]
private lemma one_sub_inner_eq (y : EuclideanSpace ℝ (Fin 3)) :
    (fun z ↦ 1 - ⟪z, y⟫_ℝ) = fun z ↦ 1 - innerSL ℝ y z :=
  funext fun z ↦ by simp [real_inner_comm]

/-- Explicit Neumann function of `Metric.ball 0 1` in `ℝ³` (Sadybekov–Torebek–Turmetov),
expressed continuously across `y = 0` via `reflectionPoly3D`. -/
def unitBallNeumann3D (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ * (‖x - y‖⁻¹ + (Real.sqrt (reflectionPoly3D x y))⁻¹ -
    Real.log (1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y)))
theorem unitBallNeumann3D_def (y x : EuclideanSpace ℝ (Fin 3)) : unitBallNeumann3D y x =
    (4 * Real.pi)⁻¹ * (‖x - y‖⁻¹ + (Real.sqrt (reflectionPoly3D x y))⁻¹ -
      Real.log (1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y))) := by rfl
/-- Symmetry of the 3D unit-ball Neumann function in pole and variable. -/
theorem unitBallNeumann3D_comm (y x : EuclideanSpace ℝ (Fin 3)) :
    unitBallNeumann3D y x = unitBallNeumann3D x y := by
  rw [unitBallNeumann3D_def, unitBallNeumann3D_def, norm_sub_rev, reflectionPoly3D_comm,
    real_inner_comm]

private lemma norm_smul_sq_sub_eq_mul_sqrt (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖‖y‖ ^ 2 • x - y‖ = ‖y‖ * Real.sqrt (reflectionPoly3D x y) := by
  have hsq : ‖‖y‖ ^ 2 • x - y‖ ^ 2 = ‖y‖ ^ 2 * reflectionPoly3D x y := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (sq_nonneg _), real_inner_smul_left,
      reflectionPoly3D_def]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- Agreement with the literal Sadybekov–Torebek–Turmetov formula when `y ≠ 0` and
`‖x‖ * ‖y‖ < 1`. -/
theorem unitBallNeumann3D_eq_paper {x y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0)
    (hxy : ‖x‖ * ‖y‖ < 1) :
    unitBallNeumann3D y x = (4 * Real.pi)⁻¹ * (‖x - y‖⁻¹ + ‖y‖ / ‖‖y‖ ^ 2 • x - y‖ -
      Real.log |1 - ⟪x, y⟫_ℝ + ‖‖y‖ ^ 2 • x - y‖ / ‖y‖|) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hP_pos := Real.sqrt_pos.mpr (reflectionPoly3D_pos hxy.ne)
  have hnorm_eq : ‖‖y‖ ^ 2 • x - y‖ / ‖y‖ = Real.sqrt (reflectionPoly3D x y) := by
    rw [norm_smul_sq_sub_eq_mul_sqrt, mul_div_cancel_left₀ _ hy_pos.ne']
  have hinv_eq : ‖y‖ / ‖‖y‖ ^ 2 • x - y‖ = (Real.sqrt (reflectionPoly3D x y))⁻¹ := by
    rw [norm_smul_sq_sub_eq_mul_sqrt]; field_simp [hy_pos.ne', hP_pos.ne']
  rw [unitBallNeumann3D_def, hnorm_eq, hinv_eq, abs_of_pos (log_arg_pos hxy)]

/-- Explicit regular constant of `unitBallNeumann3D y` at `y ∈ Metric.ball 0 1`. -/
def unitBallNeumann3D_regularConst (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ * ((1 - ‖y‖ ^ 2)⁻¹ - Real.log (2 * (1 - ‖y‖ ^ 2)))
theorem unitBallNeumann3D_regularConst_def (y : EuclideanSpace ℝ (Fin 3)) :
    unitBallNeumann3D_regularConst y =
      (4 * Real.pi)⁻¹ * ((1 - ‖y‖ ^ 2)⁻¹ - Real.log (2 * (1 - ‖y‖ ^ 2))) := by rfl

/-- Positivity of `unitBallNeumann3D_regularConst y` for every `y ∈ Metric.ball 0 1`. -/
theorem unitBallNeumann3D_regularConst_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1) :
    0 < unitBallNeumann3D_regularConst y := by
  have hu : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hlog : Real.log (2 * (1 - ‖y‖ ^ 2)) < 1 :=
    (Real.log_le_log (by positivity) (by nlinarith [norm_nonneg y])).trans_lt
      ((Real.log_lt_sub_one_of_pos two_pos (by norm_num)).trans_eq (by norm_num))
  have hinv : 1 ≤ (1 - ‖y‖ ^ 2)⁻¹ := (one_le_inv₀ hu).mpr (by nlinarith [norm_nonneg y])
  rw [unitBallNeumann3D_regularConst_def]; exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)

/-- Existence of a radius `R > 1` such that `‖x‖ * ‖y‖ < 1` on `ball 0 R` when `‖y‖ < 1`. -/
theorem exists_radius_gt_one_mul_lt_one (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ < 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x‖ * ‖y‖ < 1 := by
  by_cases hy0 : y = 0
  · exact ⟨2, one_lt_two, fun _ _ ↦ by simp [hy0]⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h1y : 1 < ‖y‖⁻¹ := (one_lt_inv₀ hy_pos).mpr hy
    refine ⟨(1 + ‖y‖⁻¹) / 2, by linarith, fun x hx ↦ ?_⟩
    rw [mem_ball, dist_zero_right] at hx
    exact (mul_lt_mul_of_pos_right (hx.trans (by linarith)) hy_pos).trans_eq
      (inv_mul_cancel₀ hy_pos.ne')

private lemma unitBallNeumann3D_eq_kern_add_corr_sub_log (y x : EuclideanSpace ℝ (Fin 3)) :
    unitBallNeumann3D y x = TauCeti.newtonianKernel 3 (x - y) + TauCeti.ballGreenCorrector 3 y x -
      (4 * Real.pi)⁻¹ * Real.log (1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y)) := by
  have h1 : (Real.sqrt (reflectionPoly3D x y))⁻¹ =
      (‖y‖ ^ 2 * ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + 1) ^ ((2 - ((3 : ℕ) : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (reflectionPoly3D_nonneg x y), reflectionPoly3D_comm,
      reflectionPoly3D_def]; ring_nf
  rw [newtonianKernel_eq_fundamentalConst_mul, fundamentalConst_three, show (2 : ℝ) -
    ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, TauCeti.ballGreenCorrector_def,
    fundamentalConst_eq_ballGreenCorrector_const, fundamentalConst_three, ← h1,
    unitBallNeumann3D_def]; ring

private lemma hasGradientAt_reflectionPoly3D (y x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z ↦ reflectionPoly3D z y) ((2 : ℝ) • (‖y‖ ^ 2 • x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun z ↦ reflectionPoly3D z y) = fun z ↦
    ‖z‖ ^ 2 * ‖y‖ ^ 2 - 2 * innerSL ℝ y z + 1 from funext fun z ↦ by
      simp [reflectionPoly3D_def, real_inner_comm]]
  refine (((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (‖y‖ ^ 2)).sub
    (((innerSL ℝ y).hasFDerivAt (x := x)).const_mul 2)).add_const 1)).congr_fderiv ?_
  ext v; simp only [toDual_apply_apply, sub_apply, smul_apply, innerSL_apply_apply,
    inner_sub_left, inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, conj_trivial]; ring

private lemma hasFDerivAt_log_arg_unitBallNeumann3D {x y : EuclideanSpace ℝ (Fin 3)}
    (hPz : 0 < reflectionPoly3D x y) :
    HasFDerivAt (fun z ↦ 1 - ⟪z, y⟫_ℝ + Real.sqrt (reflectionPoly3D z y))
      (toDual ℝ (EuclideanSpace ℝ (Fin 3))
        ((Real.sqrt (reflectionPoly3D x y))⁻¹ • (‖y‖ ^ 2 • x - y) - y)) x := by
  have hR : HasFDerivAt (fun z ↦ Real.sqrt (reflectionPoly3D z y))
      (toDual ℝ (EuclideanSpace ℝ (Fin 3))
        ((Real.sqrt (reflectionPoly3D x y))⁻¹ • (‖y‖ ^ 2 • x - y))) x :=
    ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_reflectionPoly3D y x)).sqrt
      hPz.ne').congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hlin : HasFDerivAt (fun z ↦ 1 - ⟪z, y⟫_ℝ) (toDual ℝ (EuclideanSpace ℝ (Fin 3)) (-y)) x := by
    rw [one_sub_inner_eq]; exact ((hasFDerivAt_const (1 : ℝ) x).sub ((innerSL ℝ y).hasFDerivAt
      (x := x))).congr_fderiv (by ext v; simp)
  exact (hlin.add hR).congr_fderiv (by ext v; simp; ring)

private lemma laplacian_reflectionPoly3D (y x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun z ↦ reflectionPoly3D z y) x = 6 * ‖y‖ ^ 2 := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦ reflectionPoly3D z y) =
      (‖y‖ ^ 2 • fun z ↦ ‖z‖ ^ 2) + fun z ↦ -2 * ⟪y, z⟫_ℝ + 1 := by
    funext z; simp [reflectionPoly3D_def, real_inner_comm, smul_eq_mul]; ring
  have h1 : ContDiffAt ℝ 2 (‖y‖ ^ 2 • fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) x :=
    (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 3))).contDiffAt.const_smul (‖y‖ ^ 2)
  have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ -2 * ⟪y, z⟫_ℝ + 1) x :=
    (contDiffAt_const.mul (innerSL ℝ y).contDiff.contDiffAt).add contDiffAt_const
  have hf2 : fderiv ℝ (fun z ↦ -2 * ⟪y, z⟫_ℝ + 1) = fun _ ↦ (-2 : ℝ) • innerSL ℝ y := funext fun z ↦
    (((innerSL ℝ y).hasFDerivAt (x := z)).const_mul (-2 : ℝ)).add_const 1 |>.fderiv
  rw [hfun, h1.laplacian_add h2, laplacian_smul _ (contDiff_norm_sq ℝ).contDiffAt,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, TauCeti.laplacian_eq_traceL, hf2,
    fderiv_const_apply, map_zero, add_zero]; norm_num [smul_eq_mul]; ring

private lemma deriv_deriv_sqrt {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -(4 * t * Real.sqrt t)⁻¹ := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 t] fun s ↦ (2 * Real.sqrt s)⁻¹ :=
    Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
      simpa [one_div] using (Real.hasDerivAt_sqrt hs.ne').deriv
  rw [hev.deriv_eq]; change deriv (fun y ↦ 2 * Real.sqrt y)⁻¹ t = _
  rw [(((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv (by positivity)).deriv]
  field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; rw [Real.sq_sqrt ht.le]; ring

private lemma harmonicAt_log_unitBallNeumann3D {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : ‖x‖ * ‖y‖ < 1) :
    HarmonicAt (fun z ↦ Real.log (1 - ⟪z, y⟫_ℝ + Real.sqrt (reflectionPoly3D z y))) x := by
  let P : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ reflectionPoly3D z y
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ Real.sqrt (P z)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ 1 - ⟪z, y⟫_ℝ + R z
  have hP_cd : ContDiff ℝ ∞ P := by
    rw [show P = fun z ↦ ‖z‖ ^ 2 * ‖y‖ ^ 2 - 2 * innerSL ℝ y z + 1 from funext fun z ↦ by
      simp [P, reflectionPoly3D_def, real_inner_comm]]
    exact (((contDiff_norm_sq ℝ).mul contDiff_const).sub
      (contDiff_const.mul (innerSL ℝ y).contDiff)).add contDiff_const
  have hlin_cd : ∀ z, ContDiffAt ℝ 2 (fun w ↦ 1 - ⟪w, y⟫_ℝ) z := fun z ↦
    one_sub_inner_eq y ▸ contDiffAt_const.sub (innerSL ℝ y).contDiff.contDiffAt
  refine ⟨((hlin_cd x).add ((hP_cd.of_le (by simp)).contDiffAt.sqrt
    (reflectionPoly3D_pos hxy.ne).ne')).log (log_arg_pos hxy).ne', ?_⟩
  filter_upwards [(isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds hxy]
    with z hz
  have hPz : 0 < P z := reflectionPoly3D_pos hz.ne
  have hRz : 0 < R z := Real.sqrt_pos.mpr hPz
  have hqz : 0 < q z := log_arg_pos hz
  have hP_cd2 : ContDiffAt ℝ 2 P z := (hP_cd.of_le (by simp)).contDiffAt
  have hgradP_sq : ‖∇ P z‖ ^ 2 = 4 * ‖y‖ ^ 2 * P z := by
    rw [(hasGradientAt_reflectionPoly3D y z).gradient, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, norm_sub_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    simp only [P, reflectionPoly3D_def]; ring
  have hΔR : Δ R z = 2 * ‖y‖ ^ 2 / R z := by
    change Δ (Real.sqrt ∘ P) z = _
    rw [(Real.contDiffAt_sqrt hPz.ne').laplacian_comp hP_cd2, (Real.hasDerivAt_sqrt hPz.ne').deriv,
      deriv_deriv_sqrt hPz, hgradP_sq, laplacian_reflectionPoly3D y z]
    change -(4 * P z * R z)⁻¹ * (4 * ‖y‖ ^ 2 * P z) + 1 / (2 * R z) * (6 * ‖y‖ ^ 2) = _
    field_simp [hPz.ne', hRz.ne']; ring
  have hΔlin : Δ (fun w ↦ 1 - ⟪w, y⟫_ℝ) z = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun w ↦ 1 - ⟪w, y⟫_ℝ) = fun _ ↦ -innerSL ℝ y
      from funext fun w ↦ by rw [one_sub_inner_eq, fderiv_const_sub, (innerSL ℝ y).fderiv],
      fderiv_const_apply, map_zero]
  have hgradq_sq : ‖∇ q z‖ ^ 2 = 2 * ‖y‖ ^ 2 * q z / R z := by
    rw [(hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_log_arg_unitBallNeumann3D hPz)).gradient,
      norm_sub_sq_real, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRz.le),
      mul_pow, norm_sub_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    change _ = 2 * ‖y‖ ^ 2 * (1 - ⟪z, y⟫_ℝ + R z) / R z
    have hRz' : Real.sqrt (reflectionPoly3D z y) ≠ 0 := hRz.ne'
    have hR2 : Real.sqrt (reflectionPoly3D z y) ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + 1 := by
      simpa [R, P, reflectionPoly3D_def, mul_comm (‖z‖ ^ 2)] using Real.sq_sqrt hPz.le
    dsimp only [R, P] at hR2 ⊢; field_simp [hRz']; nlinarith [hR2]
  change Δ (Real.log ∘ q) z = 0
  rw [(Real.contDiffAt_log.mpr hqz.ne').laplacian_comp ((hlin_cd z).add (hP_cd2.sqrt hPz.ne')),
    Real.deriv_log', (hasDerivAt_inv hqz.ne').deriv, hgradq_sq, show Δ q z = 2 * ‖y‖ ^ 2 / R z by
      change Δ ((fun w ↦ 1 - ⟪w, y⟫_ℝ) + R) z = _
      rw [(hlin_cd z).laplacian_add (hP_cd2.sqrt hPz.ne'), hΔlin, zero_add, hΔR]]
  field_simp [hqz.ne', hRz.ne']; ring

/-- Harmonicity of `unitBallNeumann3D y` at `x ≠ y` whenever `‖x‖ * ‖y‖ < 1`. -/
theorem harmonicAt_unitBallNeumann3D {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : ‖x‖ * ‖y‖ < 1) (hxne : x ≠ y) : HarmonicAt (unitBallNeumann3D y) x := by
  have hfun : unitBallNeumann3D y = (fun z ↦ TauCeti.newtonianKernel 3 (z - y)) +
      TauCeti.ballGreenCorrector 3 y -
        (4 * Real.pi)⁻¹ • fun z ↦ Real.log (1 - ⟪z, y⟫_ℝ + Real.sqrt (reflectionPoly3D z y)) :=
    funext (unitBallNeumann3D_eq_kern_add_corr_sub_log y)
  have hP := TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (x := y) (y := x)
    (by rw [mul_comm]; exact hxy.ne)
  exact hfun ▸ ((TauCeti.harmonicAt_newtonianKernel_sub 3 hxne).add
    (TauCeti.harmonicAt_ballGreenCorrector hP)).sub
      (harmonicAt_log_unitBallNeumann3D hxy).const_smul

/-- Constant radial normal derivative `⟪∇ (unitBallNeumann3D y) x, x⟫_ℝ = -(4π)⁻¹` on `S(0, 1)`. -/
theorem inner_gradient_unitBallNeumann3D_sphere {y x : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ < 1) (hx : ‖x‖ = 1) :
    ⟪∇ (unitBallNeumann3D y) x, x⟫_ℝ = -(4 * Real.pi)⁻¹ := by
  have hxy : ‖x‖ * ‖y‖ < 1 := by simpa [hx] using hy
  have hne : x ≠ y := fun h ↦ by linarith [h ▸ hx]
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hP_pos := reflectionPoly3D_pos hxy.ne
  have hP_eq : reflectionPoly3D x y = ‖x - y‖ ^ 2 := by
    rw [reflectionPoly3D_def, norm_sub_sq_real, hx]; ring
  have hR_eq : Real.sqrt (reflectionPoly3D x y) = ‖x - y‖ := hP_eq ▸ Real.sqrt_sq hd.le
  have hq_pos := log_arg_pos hxy
  have hω : (((3 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ =
      (4 * Real.pi)⁻¹ := by
    have h := unitSphereArea_eq_mul_volume_unitBall 3
    rw [unitSphereArea_three] at h; rw [← h]
  have hf1 := TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by norm_num) hne
  have hf2 := TauCeti.hasFDerivAt_ballGreenCorrector (n := 3) (x := y) (y := x) (by norm_num)
    (by simpa [reflectionPoly3D_def, mul_comm (‖y‖ ^ 2), real_inner_comm] using hP_pos)
  have hf := ((hf1.add hf2).sub (((hasFDerivAt_log_arg_unitBallNeumann3D hP_pos).log
    hq_pos.ne').const_mul (4 * Real.pi)⁻¹)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simpa [Pi.sub_apply, Pi.add_apply] using unitBallNeumann3D_eq_kern_add_corr_sub_log y z)
  rw [inner_gradient_left, hf.fderiv, hR_eq]
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply,
    toDual_apply_apply, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hx,
    smul_eq_mul, conj_trivial]
  rw [hω, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
  have hpow1 : ‖x - y‖ ^ (-(3 : ℝ)) = (‖x - y‖ ^ 3)⁻¹ := by
    rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast]
  have hpow2 : (‖y‖ ^ 2 * 1 ^ 2 - 2 * ⟪y, x⟫_ℝ + 1) ^ (-(3 : ℝ) / 2) = (‖x - y‖ ^ 3)⁻¹ := by
    rw [show ‖y‖ ^ 2 * 1 ^ 2 - 2 * ⟪y, x⟫_ℝ + 1 = ‖x - y‖ ^ 2 by
      rw [← hP_eq, reflectionPoly3D_def, mul_comm (‖y‖ ^ 2), real_inner_comm, hx, one_pow],
      ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hd.le]
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-(3 : ℝ) / 2) = -(3 : ℝ) by norm_num] using hpow1
  have h_dist_sq : ‖x - y‖ ^ 2 = 1 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by rw [norm_sub_sq_real, hx]; ring
  simp_rw [real_inner_comm x y] at hpow2 ⊢
  rw [hpow1, hpow2]; field_simp [hd.ne', (hR_eq ▸ hq_pos).ne']
  rw [show ‖x - y‖ ^ 3 = ‖x - y‖ * ‖x - y‖ ^ 2 by ring]; nlinarith [h_dist_sq]

/-- Pole expansion limit of `unitBallNeumann3D y` at `y ∈ Metric.ball 0 1`. -/
theorem tendsto_unitBallNeumann3D_sub {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1) :
    Tendsto (fun x ↦ unitBallNeumann3D y x - fundamentalConst 3 * ‖x - y‖ ^ (2 - (3 : ℝ)))
      (nhdsWithin y {y}ᶜ) (𝓝 (unitBallNeumann3D_regularConst y)) := by
  have hfun : ∀ x ≠ y, unitBallNeumann3D y x - fundamentalConst 3 * ‖x - y‖ ^ (2 - (3 : ℝ)) =
      (4 * Real.pi)⁻¹ * ((Real.sqrt (reflectionPoly3D x y))⁻¹ -
        Real.log (1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y))) := fun x _ ↦ by
    rw [unitBallNeumann3D_def, fundamentalConst_three,
      show ‖x - y‖ ^ (2 - (3 : ℝ)) = ‖x - y‖⁻¹ by
        rw [show (2 : ℝ) - (3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]; ring
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hfun x hx).symm) ?_
  have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y, hy]
  have hRy : Real.sqrt (reflectionPoly3D y y) = 1 - ‖y‖ ^ 2 := by
    rw [show reflectionPoly3D y y = (1 - ‖y‖ ^ 2) ^ 2 by
      rw [reflectionPoly3D_def, real_inner_self_eq_norm_sq]; ring, Real.sqrt_sq h1y.le]
  have hRc : ContinuousAt (fun x ↦ Real.sqrt (reflectionPoly3D x y)) y := by
    simp only [reflectionPoly3D_def]; fun_prop
  have hcont : ContinuousAt (fun x ↦ (4 * Real.pi)⁻¹ * ((Real.sqrt (reflectionPoly3D x y))⁻¹ -
      Real.log (1 - ⟪x, y⟫_ℝ + Real.sqrt (reflectionPoly3D x y)))) y :=
    ((hRc.inv₀ (hRy ▸ h1y.ne')).sub ((continuousAt_const.sub
      (continuous_id.inner continuous_const).continuousAt).add hRc |>.log
        (by simp [hRy]; nlinarith [norm_nonneg y]))).const_mul _
  have hval : (4 * Real.pi)⁻¹ * ((Real.sqrt (reflectionPoly3D y y))⁻¹ -
      Real.log (1 - ⟪y, y⟫_ℝ + Real.sqrt (reflectionPoly3D y y))) =
      unitBallNeumann3D_regularConst y := by
    rw [hRy, real_inner_self_eq_norm_sq, show 1 - ‖y‖ ^ 2 + (1 - ‖y‖ ^ 2) = 2 * (1 - ‖y‖ ^ 2)
      by ring, unitBallNeumann3D_regularConst_def]
  simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end UnitBallNeumann

/-! ### 3. Radial shell cutoff helper and unit-ball Neumann theorem -/

section RadialShellHelper

private def radialShellCutoff (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ - (1 - 2 * ε)) / ε)
/-- Radial shell bump derivative kernel `ε⁻¹ * deriv smoothTransition ((ρ - (1 - 2 * ε)) / ε)`. -/
def radialShellKernel (ε ρ : ℝ) : ℝ :=
  ε⁻¹ * deriv Real.smoothTransition ((ρ - (1 - 2 * ε)) / ε)
theorem radialShellKernel_def (ε ρ : ℝ) :
    radialShellKernel ε ρ = ε⁻¹ * deriv Real.smoothTransition ((ρ - (1 - 2 * ε)) / ε) := by rfl
private lemma radialShellCutoff_eq_one_of_le {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1 - 2 * ε) : radialShellCutoff ε x = 1 := by
  rw [radialShellCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), sub_zero]
private lemma radialShellCutoff_eq_zero_of_le {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 - ε ≤ ‖x‖) : radialShellCutoff ε x = 0 := by
  rw [radialShellCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)),
    sub_self]
private lemma abs_radialShellCutoff_le_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |radialShellCutoff ε x| ≤ 1 := by
  rw [radialShellCutoff, abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  linarith [Real.smoothTransition.nonneg ((‖x‖ - (1 - 2 * ε)) / ε)]
private lemma contDiff_radialShellCutoff {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ContDiff ℝ ∞ (radialShellCutoff ε) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (ball_mem_nhds 0 (by linarith : 0 < 1 - 2 * ε)) fun y hy ↦
        radialShellCutoff_eq_one_of_le hε0 (dist_zero_right y ▸ mem_ball.mp hy).le)
  · exact contDiffAt_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const ε))
private lemma gradient_radialShellCutoff_of_ne {ε : ℝ} (_hε0 : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∇ (radialShellCutoff ε) x = -(radialShellKernel ε ‖x‖) • (‖x‖⁻¹ • x) := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa [Real.rpow_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne 1 hx
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ - (1 - 2 * ε)) / ε)
      (ε⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using (hnorm.sub_const (1 - 2 * ε)).const_mul ε⁻¹
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  change (fderiv ℝ (fun y ↦ 1 - Real.smoothTransition ((‖y‖ - (1 - 2 * ε)) / ε)) x) v = _
  rw [(harg.smoothTransition.const_sub 1).fderiv]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    conj_trivial, radialShellKernel]; ring
private lemma gradient_radialShellCutoff_eq_zero_of_lt {ε : ℝ} (hε0 : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1 - 2 * ε) : ∇ (radialShellCutoff ε) x = 0 := by
  have hev : radialShellCutoff ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Eventually.mono ((continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hx)
      fun _ hy ↦ radialShellCutoff_eq_one_of_le hε0 (le_of_lt hy)
  simp [gradient, hev.fderiv_eq]
private lemma exists_bound_gradient_radialShellCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖∇ (radialShellCutoff ε) x‖ ≤ C / ε := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨L, (norm_nonneg _).trans (hL 0), fun ε ⟨hε0, _⟩ x ↦ ?_⟩
  by_cases hx : ‖x‖ < 1 - 2 * ε
  · rw [gradient_radialShellCutoff_eq_zero_of_lt hε0 hx, norm_zero]
    exact div_nonneg ((norm_nonneg _).trans (hL 0)) hε0.le
  · have hx_ne : x ≠ 0 := fun h0 ↦ hx (by simp [h0]; linarith)
    rw [gradient_radialShellCutoff_of_ne hε0 hx_ne, norm_smul, norm_neg, Real.norm_eq_abs,
      radialShellKernel, abs_mul, abs_of_pos (inv_pos.mpr hε0), norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), mul_one,
      ← Real.norm_eq_abs, div_eq_mul_inv L ε, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hL _) (inv_pos.mpr hε0).le
private lemma continuous_radialShellKernel (ε : ℝ) : Continuous (radialShellKernel ε) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    ((continuous_id.sub continuous_const).div_const ε))
private lemma radialShellKernel_nonneg {ε : ℝ} (hε0 : 0 < ε) (ρ : ℝ) :
    0 ≤ radialShellKernel ε ρ :=
  mul_nonneg (inv_pos.mpr hε0).le Real.smoothTransition.monotone.deriv_nonneg
private lemma radialShellKernel_eq_zero_of_lt {ε ρ : ℝ} (hε0 : 0 < ε) (h : ρ < 1 - 2 * ε) :
    radialShellKernel ε ρ = 0 := by
  rw [radialShellKernel, Real.smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith)
    hε0), mul_zero]
private lemma radialShellKernel_eq_zero_of_gt {ε ρ : ℝ} (hε0 : 0 < ε) (h : 1 - ε < ρ) :
    radialShellKernel ε ρ = 0 := by
  rw [radialShellKernel, Real.smoothTransition.deriv_of_one_lt ((one_lt_div hε0).mpr (by linarith)),
    mul_zero]
private lemma setIntegral_Ioo_radialShellKernel_eq_one {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ = 1 := by
  have hfun : radialShellKernel ε =
      fun ρ ↦ ε⁻¹ * deriv Real.smoothTransition (ε⁻¹ * (ρ - (1 - 2 * ε))) := by
    funext ρ; simp [radialShellKernel, div_eq_inv_mul]
  have hset : ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ = ∫ ρ : ℝ, radialShellKernel ε ρ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ ?_
    have hout : ρ ∉ closedBall (1 - 2 * ε) (ε⁻¹)⁻¹ := by
      rw [inv_inv, Real.closedBall_eq_Icc, mem_Icc]
      exact fun ⟨h1, h2⟩ ↦ hρ ⟨by linarith, by linarith⟩
    rw [hfun]; dsimp only; rw [Real.smoothTransition.deriv_mul_sub_eq_zero (inv_pos.mpr hε0) hout,
      mul_zero]
  exact hset.trans (hfun ▸ Real.smoothTransition.integral_mul_deriv_mul_sub _ (inv_pos.mpr hε0))
private lemma integrableOn_radialShellKernel_Ioo (ε : ℝ) :
    IntegrableOn (radialShellKernel ε) (Ioo (0 : ℝ) 1) volume :=
  ((continuous_radialShellKernel ε).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self
private lemma setIntegral_ball_radialShellKernel_le {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, radialShellKernel ε ‖x‖ ≤ 4 * Real.pi := by
  have h_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ radialShellKernel ε ‖x‖)
      (ball 0 1) volume :=
    (((continuous_radialShellKernel ε).comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere 0 1 h_int]
  simp only [finrank_euclideanSpace_fin]
  have h_sphere : ∫ ρ in Ioo (0 : ℝ) 1, ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      radialShellKernel ε ‖x‖ ∂μHE[2] =
      ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * (4 * Real.pi * ρ ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      have hc : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ,
          radialShellKernel ε ‖y‖ = radialShellKernel ε ρ := fun y hy ↦ by
        rw [show ‖y‖ = ρ by simpa [dist_zero_right] using mem_sphere.mp hy]
      have hμ := euclideanHausdorffMeasure_sphere_eq_ofReal 3 (0 : EuclideanSpace ℝ (Fin 3)) hρ.1
      rw [setIntegral_congr_fun isClosed_sphere.measurableSet hc, setIntegral_const, smul_eq_mul,
        Measure.real_def, show μHE[2] (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ) =
          μHE[3 - 1] (sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ) from rfl, hμ,
        ENNReal.toReal_ofReal (mul_nonneg (unitSphereArea_nonneg 3) (pow_nonneg hρ.1.le _)),
        unitSphereArea_three]; norm_num; ring
  have hle := setIntegral_mono_on
    ((((continuous_radialShellKernel ε).mul (continuous_const.mul (continuous_pow 2))).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    ((integrableOn_radialShellKernel_Ioo ε).mul_const (4 * Real.pi)) measurableSet_Ioo
    fun ρ hρ ↦ mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (by nlinarith [hρ.1, hρ.2])) (radialShellKernel_nonneg hε0 ρ)
  rw [h_sphere]
  rwa [integral_mul_const, setIntegral_Ioo_radialShellKernel_eq_one hε0 hε4, one_mul] at hle

/-- Radial shell integration-by-parts boundary limit on 3D domains inside `ball 0 1` with
constant unit-sphere radial flux. -/
theorem radialShell_sdiff_ball_tendsto
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsBoundedDomain D)
    (hD_sub : D ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) {y : EuclideanSpace ℝ (Fin 3)}
    {R : ℝ} (hR : 1 < R) {g w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 w (ball 0 R)) (hharm_cl : ∀ z ∈ closure D \ {y}, HarmonicAt g z)
    {r r₂ : ℝ} (hr : 0 < r) (hr₂_le : r₂ ≤ r)
    (hw_eq : ∀ z ∈ closure D, z ∉ ball y r₂ → w =ᶠ[𝓝 z] g)
    (hw_eq_sph : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, w =ᶠ[𝓝 z] g)
    (φ : TauCeti.W1p volume ⟨D, hD.isOpen⟩ 2) {φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (closure D))
    (hφ_val : TauCeti.W1p.value φ =ᵐ[volume.restrict D] φ₀)
    (hφ₀_dir : ∀ z ∈ frontier D, z ∉ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → φ₀ z = 0)
    (hφ₀_pole : ∀ z ∈ closedBall y r, φ₀ z = 0)
    {α : ℝ} (h_rad : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ⟪∇ g z, z⟫_ℝ = α) :
    Tendsto (fun ε : ℝ ↦ α * ∫ x in D, radialShellKernel ε ‖x‖ * φ₀ x)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x in D \ ball y r, ⟪∇ g x, TauCeti.W1p.gradient φ x⟫_ℝ)) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨D, hD.isOpen⟩
  have hcl_ballR : closure D ⊆ ball 0 R :=
    (closure_minimal (hD_sub.trans ball_subset_closedBall)
      isClosed_closedBall).trans (closedBall_subset_ball hR)
  have hw_c2_D : ContDiffOn ℝ 2 w D := hw_c2.mono (hD_sub.trans (ball_subset_ball hR.le))
  have hgradw_ball : ContinuousOn (∇ w) (ball 0 R) := fun z hz ↦
    ((hw_c2.contDiffAt (isOpen_ball.mem_nhds hz)).gradient_right (m := 1)
      le_rfl).continuousAt.continuousWithinAt
  have hgradw_cont : ContinuousOn (∇ w) (closure D) := hgradw_ball.mono hcl_ballR
  obtain ⟨u_w, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (Omega := Ω) (hw_c2_D.of_le one_le_two)
    ((hw_c2.continuousOn.mono hcl_ballR).memLp_restrict_of_subset_isCompact
      (μ := volume) hD.isCompact_closure hD.isOpen.measurableSet subset_closure 2)
    (hgradw_cont.memLp_restrict_of_subset_isCompact (μ := volume)
      hD.isCompact_closure hD.isOpen.measurableSet subset_closure 2)
  have hΔ_memLp : MemLp (Δ w) 2 (volume.restrict D) :=
    ((hw_c2.continuousOn_laplacian isOpen_ball).mono hcl_ballR).memLp_restrict_of_subset_isCompact
      hD.isCompact_closure hD.isOpen.measurableSet subset_closure 2
  have hint_prod : IntegrableOn (fun x ↦ ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ) D volume :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u_w) (TauCeti.W1p.gradient φ)).congr
      (hu_grad.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hV_open : IsOpen (D ∩ ball y r) := hD.isOpen.inter isOpen_ball
  have hgrad_φ_zero : ∀ᵐ x ∂volume.restrict (D ∩ ball y r), TauCeti.W1p.gradient φ x = 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (Omega := Ω)
      (V := ⟨D ∩ ball y r, hV_open⟩) inter_subset_left <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hφ_val,
        ae_restrict_mem hV_open.measurableSet] with z hz_val hzV
      rw [hz_val, hφ₀_pole z (ball_subset_closedBall hzV.2)]
  have hunion := setIntegral_union (disjoint_sdiff_left.mono_right inter_subset_right)
    hV_open.measurableSet (hint_prod.mono_set sdiff_subset) (hint_prod.mono_set inter_subset_left)
  rw [sdiff_union_inter, integral_eq_zero_of_ae (hgrad_φ_zero.mono fun _ hx ↦ by simp [hx]),
    add_zero] at hunion
  have h_eq : ∫ x in D \ ball y r, ⟪∇ g x, TauCeti.W1p.gradient φ x⟫_ℝ =
      ∫ x in D, ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ :=
    (setIntegral_congr_fun (hD.isOpen.measurableSet.diff isOpen_ball.measurableSet) fun x hx ↦ by
      simp only [gradient, (hw_eq x (subset_closure hx.1)
        fun h ↦ hx.2 (ball_subset_ball hr₂_le h)).fderiv_eq]).trans hunion.symm
  rw [h_eq]
  have hΔ_cancel : ∀ x ∈ D, Δ w x * φ₀ x = 0 := fun x hxD ↦ by
    by_cases hxr : x ∈ closedBall y r
    · rw [hφ₀_pole x hxr, mul_zero]
    · rw [(laplacian_congr_nhds (hw_eq x (subset_closure hxD)
        fun h ↦ hxr (ball_subset_closedBall (ball_subset_ball hr₂_le h)))).eq_of_nhds]
      have hh := hharm_cl x ⟨subset_closure hxD, fun h ↦ hxr (h ▸ mem_closedBall_self hr.le)⟩
      simp [hh.2.self_of_nhds]
  have hrad_w : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ⟪∇ w z, z⟫_ℝ = α := fun z hz ↦ by
    simp only [gradient, (hw_eq_sph z hz).fderiv_eq]; exact h_rad z hz
  let err_fn : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun ε x ↦
    φ₀ x * (⟪∇ w x, ∇ (radialShellCutoff ε) x⟫_ℝ + radialShellKernel ε ‖x‖ * α)
  have hint_err : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), IntegrableOn (err_fn ε) D volume := fun ε hε ↦ by
    have hχg : ContinuousOn (∇ (radialShellCutoff ε)) (closure D) :=
      (((contDiff_radialShellCutoff hε.1 hε.2).gradient_right (m := 1)
        (by simp)).continuous).continuousOn
    exact ((hφ₀_cont.mul ((hgradw_cont.inner hχg).add (((continuous_radialShellKernel ε).comp
      continuous_norm).continuousOn.mul continuousOn_const))).integrableOn_compact
      hD.isCompact_closure).mono_set subset_closure
  have htend_err : Tendsto (fun ε : ℝ ↦ ∫ x in D, err_fn ε x) (𝓝[>] 0) (𝓝 0) := by
    let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1 \ ball 0 (1 / 2)
    have hK_cpt : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    let f_rad : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪∇ w x, ‖x‖⁻¹ • x⟫_ℝ - α
    have hf_rad_cont : ContinuousOn f_rad K :=
      ((hgradw_ball.mono (sdiff_subset.trans (closedBall_subset_ball hR))).inner
        fun z hz ↦ ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr fun h0 ↦
          hz.2 (by simp [h0]))).smul continuousAt_id).continuousWithinAt).sub continuousOn_const
    obtain ⟨M₀, hM₀⟩ := hD.isCompact_closure.exists_bound_of_continuousOn hφ₀_cont
    let Mφ : ℝ := max M₀ 0
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cpt.uniformContinuousOn_of_continuous hf_rad_cont) (η / ((Mφ + 1) * (4 * Real.pi)))
      (div_pos hη (by positivity))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < min (1 / 8) (δ₀ / 4))] with ε ⟨hε0, hεδ⟩
    have hε4 : ε < 1 / 4 := hεδ.trans_le ((min_le_left _ _).trans (by norm_num))
    have h2ε_δ₀ : 2 * ε < δ₀ := by have := hεδ.trans_le (min_le_right _ _); linarith
    let c₀ : ℝ := Mφ * (η / ((Mφ + 1) * (4 * Real.pi)))
    have hpt : ∀ x ∈ D, ‖err_fn ε x‖ ≤ c₀ * radialShellKernel ε ‖x‖ := fun x hxD ↦ by
      have hxn : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hD_sub hxD
      by_cases hlt : ‖x‖ < 1 - 2 * ε
      · dsimp only [err_fn]
        rw [gradient_radialShellCutoff_eq_zero_of_lt hε0 hlt,
          radialShellKernel_eq_zero_of_lt hε0 hlt]
        simp
      · have hx_ge : 1 - 2 * ε ≤ ‖x‖ := not_lt.mp hlt
        have hx_ne : x ≠ 0 := fun h0 ↦ hlt (by simp [h0]; linarith)
        let z : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
        have hzn : ‖z‖ = 1 := by simp [z, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
        have hdist : dist x z < δ₀ := by
          rw [dist_eq_norm, show x - z = ((‖x‖ - 1) / ‖x‖) • x by
            simp [z, sub_div, div_self (norm_ne_zero_iff.mpr hx_ne), sub_smul], norm_smul,
            Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx_ne),
            abs_of_nonpos (by linarith)]; linarith
        have hf_rad_le : |f_rad x| ≤ η / ((Mφ + 1) * (4 * Real.pi)) := by
          have hxK : x ∈ K := ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hxn.le),
            by simp [mem_ball, dist_zero_right]; linarith⟩
          have hzK : z ∈ K := ⟨mem_closedBall.mpr (by rw [dist_zero_right, hzn]),
            by simp [mem_ball, dist_zero_right, hzn]; norm_num⟩
          have hfz : f_rad z = 0 := by
            simp only [f_rad, hzn, inv_one, one_smul]
            rw [hrad_w z (by simpa [mem_sphere, dist_zero_right] using hzn), sub_self]
          simpa [hfz, Real.dist_eq] using (huc x hxK z hzK hdist).le
        rw [Real.norm_eq_abs, show err_fn ε x = φ₀ x * (-(radialShellKernel ε ‖x‖) * f_rad x) by
          simp only [err_fn, gradient_radialShellCutoff_of_ne hε0 hx_ne, inner_smul_right, f_rad]
          ring, abs_mul, abs_mul, abs_neg, abs_of_nonneg (radialShellKernel_nonneg hε0 ‖x‖)]
        have hMφx : |φ₀ x| ≤ Mφ :=
          (Real.norm_eq_abs _ ▸ hM₀ x (subset_closure hxD)).trans (le_max_left _ _)
        exact (mul_le_mul hMφx (mul_le_mul_of_nonneg_left hf_rad_le
          (radialShellKernel_nonneg hε0 _)) (mul_nonneg (radialShellKernel_nonneg hε0 _)
            (abs_nonneg _)) (le_max_right _ _)).trans_eq (by ring)
    have hK_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ c₀ * radialShellKernel ε ‖x‖)
        (ball 0 1) volume :=
      ((continuous_const.mul ((continuous_radialShellKernel ε).comp
        continuous_norm)).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hnorm_le : ‖∫ x in D, err_fn ε x‖ ≤ Mφ / (Mφ + 1) * η :=
      (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (hint_err ε ⟨hε0, hε4⟩).norm (hK_int.mono_set hD_sub)
        hD.isOpen.measurableSet hpt).trans <|
      (setIntegral_mono_set hK_int (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (radialShellKernel_nonneg hε0 _)) hD_sub.eventuallySubset).trans <| by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (setIntegral_ball_radialShellKernel_le hε0 hε4)
          (by positivity)).trans_eq (by dsimp only [c₀]; field_simp [Real.pi_pos.ne'])
    rw [Real.dist_eq, sub_zero]
    have hlt1 : Mφ / (Mφ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact hnorm_le.trans_lt (by nlinarith [le_max_right M₀ 0])
  have htend_main : Tendsto (fun ε : ℝ ↦
      ∫ x in D, radialShellCutoff ε x * ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x in D, ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ‖) (Eventually.of_forall fun ε ↦
        ((continuous_const.sub (Real.smoothTransition.continuous.comp
          ((continuous_norm.sub continuous_const).div_const ε))).aestronglyMeasurable).mul
            hint_prod.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_radialShellCutoff_le_one ε x))
      hint_prod.norm ?_
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hxD
    have hxn : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hD_sub hxD
    refine tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hxn)
      three_pos)) fun ε hε ↦ by
      dsimp only; rw [radialShellCutoff_eq_one_of_le hε.1 (by linarith [hε.2]), one_mul])
  obtain ⟨C, -, hC⟩ := exists_bound_gradient_radialShellCutoff
  simpa only [zero_add] using (htend_err.add htend_main).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (1 / 4 : ℝ))] with ε hε
    have hχ_cd := contDiff_radialShellCutoff hε.1 hε.2
    let M : ℝ := max 1 (C / ε)
    have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    have hχ_bdd : ∀ x ∈ (Ω : Set _), |radialShellCutoff ε x| ≤ M := fun x _ ↦
      (abs_radialShellCutoff_le_one ε x).trans (le_max_left _ _)
    have hgrad_bdd : ∀ x ∈ (Ω : Set _), ‖∇ (radialShellCutoff ε) x‖ ≤ M := fun x _ ↦
      (hC ε hε x).trans (le_max_right _ _)
    let φ_ε := TauCeti.W1p.contDiffSMul (radialShellCutoff ε) hχ_cd hM0 hχ_bdd hgrad_bdd φ
    have hφ_ε_val : TauCeti.W1p.value φ_ε =ᵐ[volume.restrict D]
        fun x ↦ radialShellCutoff ε x * φ₀ x := by
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hχ_cd hM0 hχ_bdd hgrad_bdd φ, hφ_val]
        with x hx1 hx2; rw [hx1, hx2, smul_eq_mul]
    have hφ_ε_mem : φ_ε ∈ TauCeti.w1p0Submodule volume Ω 2 := by
      refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
        hD.isBounded (hχ_cd.continuous.continuousOn.mul hφ₀_cont) (fun z hz ↦ ?_) hφ_ε_val
      by_cases hzs : z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      · have hzn : ‖z‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp hzs
        rw [Pi.mul_apply, radialShellCutoff_eq_zero_of_le hε.1 (by linarith [hε.1, hzn]), zero_mul]
      · rw [Pi.mul_apply, hφ₀_dir z hz hzs, mul_zero]
    have hgreen := TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (Omega := Ω) hw_c2_D hu_val hΔ_memLp ⟨φ_ε, hφ_ε_mem⟩
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at hgreen
    have hlhs0 : ∫ x in D, ⟪∇ w x, TauCeti.W1p.gradient φ_ε x⟫_ℝ = 0 :=
      (integral_congr_ae (hu_grad.mono fun x hx ↦ by
        dsimp only; rw [hx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm])).trans <| hgreen.trans <| integral_eq_zero_of_ae (by
            filter_upwards [hφ_ε_val, ae_restrict_mem hD.isOpen.measurableSet] with x hxv hxD
            rw [hxv]; change -(Δ w x) * (radialShellCutoff ε x * φ₀ x) = 0
            linear_combination -radialShellCutoff ε x * hΔ_cancel x hxD)
    have hsplit_ae : (fun x ↦ ⟪∇ w x, TauCeti.W1p.gradient φ_ε x⟫_ℝ) =ᵐ[volume.restrict D]
        fun x ↦ radialShellCutoff ε x * ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ +
          φ₀ x * ⟪∇ w x, ∇ (radialShellCutoff ε) x⟫_ℝ := by
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hχ_cd hM0 hχ_bdd hgrad_bdd φ,
        hφ_val] with x hgx hvx
      rw [hgx, hvx, inner_add_right, inner_smul_right, inner_smul_right]
    have hχg : ContinuousOn (∇ (radialShellCutoff ε)) (closure D) :=
      ((hχ_cd.gradient_right (m := 1) (by simp)).continuous).continuousOn
    have hint1 := hint_prod.bdd_mul hχ_cd.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ Real.norm_eq_abs _ ▸ abs_radialShellCutoff_le_one ε x)
    have hint2 : IntegrableOn (fun x ↦ φ₀ x * ⟪∇ w x, ∇ (radialShellCutoff ε) x⟫_ℝ) D volume :=
      ((hφ₀_cont.mul (hgradw_cont.inner hχg)).integrableOn_compact hD.isCompact_closure).mono_set
        subset_closure
    have hid : ∫ x in D, φ₀ x * ⟪∇ w x, ∇ (radialShellCutoff ε) x⟫_ℝ =
        -∫ x in D, radialShellCutoff ε x * ⟪∇ w x, TauCeti.W1p.gradient φ x⟫_ℝ := by
      have hsum := (integral_add hint1 hint2).symm.trans ((integral_congr_ae hsplit_ae).symm.trans
        hlhs0)
      linarith
    have hdiff : (∫ x in D, err_fn ε x) - ∫ x in D, φ₀ x * ⟪∇ w x, ∇ (radialShellCutoff ε) x⟫_ℝ =
        α * ∫ x in D, radialShellKernel ε ‖x‖ * φ₀ x := by
      rw [← integral_sub (hint_err ε hε) hint2, ← integral_const_mul]
      exact setIntegral_congr_fun hD.isOpen.measurableSet fun _ _ ↦ by dsimp only [err_fn]; ring
    linarith)

private lemma tendsto_radialShell_sphere_integral {φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ₀_cb : ContinuousOn φ₀ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        radialShellKernel ε ‖x‖ * φ₀ x)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ z in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ₀ z ∂μHE[2])) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
  let A₀ : ℝ → ℝ := fun ρ ↦ ρ ^ 2 * ∫ u in S, φ₀ (ρ • u) ∂μHE[2]
  let A : ℝ := ∫ z in S, φ₀ z ∂μHE[2]
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    1).exists_bound_of_continuousOn hφ₀_cb
  have hμ_lt : μHE[2] S < ⊤ := euclideanHausdorffMeasure_sphere_lt_top 3 0 zero_lt_one
  have h_norm : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ u ∈ S,
      ρ • u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun ρ hρ u hu ↦ by
    have hu1 : ‖u‖ = 1 := by simpa [S, dist_zero_right] using mem_sphere.mp hu
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith [hρ.1]),
      hu1, mul_one]; exact hρ.2
  have h_int_lim : Tendsto (fun ρ ↦ ∫ u in S, φ₀ (ρ • u) ∂μHE[2])
      (nhdsWithin 1 (Icc (1 / 2 : ℝ) 1)) (𝓝 A) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (eventually_mem_nhdsWithin.mono fun ρ hρ ↦
        (hφ₀_cb.comp ((continuousOn_const (c := ρ)).smul continuousOn_id)
          (h_norm ρ hρ)).aestronglyMeasurable isClosed_sphere.measurableSet)
      (eventually_mem_nhdsWithin.mono fun ρ hρ ↦ (ae_restrict_mem
        isClosed_sphere.measurableSet).mono fun u hu ↦
          (hM₀ _ (h_norm ρ hρ u hu)).trans (le_max_left _ _))
      (integrableOn_const hμ_lt.ne)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu ↦ by
        have h_maps : Tendsto (fun ρ : ℝ ↦ ρ • u)
            (nhdsWithin 1 (Icc (1 / 2 : ℝ) 1)) (nhdsWithin u (closedBall 0 1)) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            have hcont : Continuous (fun ρ : ℝ ↦ ρ • u) := continuous_id.smul continuous_const
            simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun ρ hρ ↦ h_norm ρ hρ u hu⟩
        exact (hφ₀_cb u (sphere_subset_closedBall hu)).tendsto.comp h_maps)
  have hA₀_lim : Tendsto A₀ (nhdsWithin 1 (Icc (1 / 2 : ℝ) 1)) (𝓝 A) := by
    simpa [A₀] using (((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds).mul h_int_lim
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhdsWithin_iff.mp
    (hA₀_lim (Metric.ball_mem_nhds A (half_pos hη)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 < δ / 3))] with ε ⟨hε0, hεδ⟩
  have hε4 : ε < 1 / 4 := hεδ.trans_le (min_le_left _ _)
  have h2εδ : 2 * ε < δ := by have := hεδ.trans_le (min_le_right _ _); linarith
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      radialShellKernel ε ‖x‖ * φ₀ x) (ball 0 1) volume :=
    ((((continuous_radialShellKernel ε).comp continuous_norm).continuousOn.mul
      hφ₀_cb).integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
        1)).mono_set ball_subset_closedBall
  have hsphere_eq : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      radialShellKernel ε ‖y‖ * φ₀ y ∂μHE[2] = radialShellKernel ε ρ * A₀ ρ := fun ρ hρ ↦ by
    have hc : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ,
        radialShellKernel ε ‖y‖ * φ₀ y = radialShellKernel ε ρ * φ₀ y := fun y hy ↦ by
      rw [show ‖y‖ = ρ by simpa [dist_zero_right] using mem_sphere.mp hy]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hc, integral_const_mul,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 0 hρ.1]
    simp only [zero_add, smul_eq_mul, A₀, S]
  have hball_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, radialShellKernel ε ‖x‖ * φ₀ x =
      ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * A₀ ρ := by
    rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere 0 1 hint_ball]
    simp only [finrank_euclideanSpace_fin]; exact setIntegral_congr_fun measurableSet_Ioo hsphere_eq
  have hint_KA₀ : IntegrableOn (fun ρ ↦ radialShellKernel ε ρ * A₀ ρ) (Ioo (0 : ℝ) 1) volume := by
    have hind := (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_ball
    refine ((TauCeti.integrableOn_Ioi_setIntegral_sphere 0 hind).mono_set
      Ioo_subset_Ioi_self).congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioo
    simp only [finrank_euclideanSpace_fin]; rw [← hsphere_eq ρ hρ]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    have hyn : ‖y‖ = ρ := by simpa [dist_zero_right] using mem_sphere.mp hy
    exact Set.indicator_of_mem (by simpa [mem_ball, dist_zero_right, hyn] using hρ.2) _
  have hdiff_eq : (∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * A₀ ρ) - A =
      ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * (A₀ ρ - A) := by
    have h1 : ∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * A = A := by
      rw [integral_mul_const, setIntegral_Ioo_radialShellKernel_eq_one hε0 hε4, one_mul]
    conv_lhs => rw [← h1]
    rw [← integral_sub hint_KA₀ ((integrableOn_radialShellKernel_Ioo ε).mul_const A)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hpt_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ‖radialShellKernel ε ρ * (A₀ ρ - A)‖ ≤ radialShellKernel ε ρ * (η / 2) := fun ρ _ ↦ by
    by_cases h1 : ρ < 1 - 2 * ε
    · simp [radialShellKernel_eq_zero_of_lt hε0 h1]
    · by_cases h2 : 1 - ε < ρ
      · simp [radialShellKernel_eq_zero_of_gt hε0 h2]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialShellKernel_nonneg hε0 ρ)]
        have hρ12 : 1 - 2 * ε ≤ ρ := not_lt.mp h1
        have hρ11 : ρ ≤ 1 - ε := not_lt.mp h2
        have hmem : ρ ∈ ball (1 : ℝ) δ ∩ Icc (1 / 2 : ℝ) 1 := ⟨mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith), ⟨by linarith, by linarith⟩⟩
        exact mul_le_mul_of_nonneg_left (Real.dist_eq (A₀ ρ) A ▸ (hδA hmem).le)
          (radialShellKernel_nonneg hε0 ρ)
  have hint_diff : IntegrableOn (fun ρ ↦ radialShellKernel ε ρ * (A₀ ρ - A)) (Ioo (0 : ℝ) 1)
      volume :=
    (hint_KA₀.sub ((integrableOn_radialShellKernel_Ioo ε).mul_const A)).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
  have hnorm_le : ‖(∫ ρ in Ioo (0 : ℝ) 1, radialShellKernel ε ρ * A₀ ρ) - A‖ ≤ η / 2 :=
    hdiff_eq ▸ (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hint_diff.norm
        ((integrableOn_radialShellKernel_Ioo ε).mul_const (η / 2)) measurableSet_Ioo hpt_le).trans
        (by rw [integral_mul_const, setIntegral_Ioo_radialShellKernel_eq_one hε0 hε4, one_mul])
  rw [Real.dist_eq, hball_eq, ← Real.norm_eq_abs]; linarith

/-- $C^2$ regularity of `(1 - ψ) * unitBallNeumann3D y` away from the pole cutoff neighborhood. -/
theorem contDiffAt_cutoff_mul_unitBallNeumann3D
    {y z : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_one : closedBall y (r / 2) ⊆ interior (ψ ⁻¹' {1})) (hzm : ‖z‖ * ‖y‖ < 1) :
    ContDiffAt ℝ 2 (fun u ↦ (1 - ψ u) * unitBallNeumann3D y u) z := by
  by_cases hz₁ : z ∈ ball y (r / 2)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₁) fun u hu ↦ by
        simp [mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hψ_one
          (ball_subset_closedBall hu))))])
  · exact ((contDiff_const.sub (hψ_cd.of_le (by simp))).contDiffAt).mul
      (harmonicAt_unitBallNeumann3D hzm (fun h ↦ hz₁ (h ▸ mem_ball_self (half_pos hr)))).1

/-- Square-integrability of `∇ g` on `D \ ball y r` when `g` is harmonic on `closure D \ {y}`. -/
theorem integrableOn_norm_grad_sq_of_harmonicOnNhd_closure
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsBoundedDomain D)
    {y : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hharm : ∀ z ∈ closure D \ {y}, HarmonicAt g z) :
    ∀ r > 0, IntegrableOn (fun z ↦ ‖∇ g z‖ ^ 2) (D \ ball y r) volume := fun r hr ↦ by
  have hc : ContinuousOn (fun z ↦ ‖∇ g z‖ ^ 2) (closure D \ ball y r) :=
    (show ContinuousOn (∇ g) (closure D \ ball y r) from fun z hz ↦
      ((hharm z ⟨hz.1, fun h0 ↦ hz.2 (h0 ▸ mem_ball_self hr)⟩).1.gradient_right (m := 1)
        le_rfl).continuousAt.continuousWithinAt).norm.pow 2
  exact (hc.integrableOn_compact (hD.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff isOpen_ball) sdiff_subset)).mono_set
      (sdiff_subset_sdiff_left subset_closure)

/-- `unitBallNeumann3D y` is a weak Robin function on `(Metric.ball 0 1, ∅)` with regular
constant `unitBallNeumann3D_regularConst y`. -/
theorem isRobinFunction_unitBallNeumann3D {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1) :
    IsRobinFunction (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ y
      (unitBallNeumann3D y) (unitBallNeumann3D_regularConst y) := by
  have hD := isBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
  have hharm_cb : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {y},
      HarmonicAt (unitBallNeumann3D y) z := fun z ⟨hz_cb, hz_ne⟩ ↦
    harmonicAt_unitBallNeumann3D ((mul_le_of_le_one_left (norm_nonneg y)
      (by simpa [mem_closedBall, dist_zero_right] using hz_cb)).trans_lt hy) hz_ne
  rw [isRobinFunction_iff]
  refine ⟨hD, empty_subset _, isClosed_empty, by simpa [mem_ball, dist_zero_right] using hy,
    fun z hz ↦ hharm_cb z ⟨ball_subset_closedBall hz.1, hz.2⟩,
    closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸
      fun z hz ↦ (hharm_cb z hz).1.continuousAt.continuousWithinAt,
    fun _ h ↦ False.elim h, tendsto_unitBallNeumann3D_sub hy,
    integrableOn_norm_grad_sq_of_harmonicOnNhd_closure hD
      (closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸ hharm_cb),
    fun hne ↦ False.elim (not_nonempty_empty hne), fun _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [boundaryArea_unitBall (by norm_num)]; exact unitSphereArea_pos (by norm_num)
  · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
    exact euclideanHausdorffMeasure_sphere_lt_top 3 0 zero_lt_one
  · intro r hr φ φ₀ hφ₀_cont hφ_val hφ₀_pole
    obtain ⟨R, hR, hR_mul⟩ := exists_radius_gt_one_mul_lt_one y hy
    let r₂ : ℝ := min (r / 2) ((1 - ‖y‖) / 2)
    have hr₂ : 0 < r₂ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hy))
    have hcb₂_ball : closedBall y r₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z hz ↦ by
      rw [mem_ball, dist_zero_right]
      have htri := dist_triangle z y 0; simp_rw [dist_zero_right] at htri
      have hzy : dist z y ≤ r₂ := mem_closedBall.mp hz
      linarith [min_le_right (r / 2) ((1 - ‖y‖) / 2)]
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_ts⟩ :=
      (isCompact_closedBall y (r₂ / 2)).exists_contDiff_cutoff isOpen_ball
        (closedBall_subset_ball (half_lt_self hr₂))
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (1 - ψ z) * unitBallNeumann3D y z
    have hw_eq : ∀ z, z ∉ ball y r₂ → w =ᶠ[𝓝 z] unitBallNeumann3D y := fun z hz ↦
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hψ_ts h)).mono fun u hu ↦ by simp [w, hu]
    have hlim1 := radialShell_sdiff_ball_tendsto hD Subset.rfl hR (w := w)
      (fun z hz ↦ (contDiffAt_cutoff_mul_unitBallNeumann3D hr₂ hψ_cd hψ_one
        (hR_mul z hz)).contDiffWithinAt)
      (closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸ hharm_cb) hr
      ((min_le_left _ _).trans (half_le_self hr.le)) (fun z _ hz ↦ hw_eq z hz)
      (fun z hz ↦ hw_eq z fun h ↦ by
        have h1 := hcb₂_ball (ball_subset_closedBall h)
        rw [mem_ball, dist_zero_right] at h1; rw [mem_sphere, dist_zero_right] at hz; linarith)
      φ hφ₀_cont hφ_val
      (fun _ hz hnz ↦ False.elim (hnz (frontier_ball (0 : EuclideanSpace ℝ (Fin 3))
        one_ne_zero ▸ hz))) hφ₀_pole fun z hz ↦ inner_gradient_unitBallNeumann3D_sphere hy
          (by simpa [dist_zero_right] using mem_sphere.mp hz)
    have hlim2 := (tendsto_radialShell_sphere_integral
      (closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero ▸ hφ₀_cont)).const_mul
      (-(4 * Real.pi)⁻¹)
    rw [boundaryArea_unitBall (by norm_num), unitSphereArea_three,
      frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
    exact tendsto_nhds_unique hlim1 hlim2

/-- `(Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∅)` is a weak Robin pair. -/
theorem isWeakRobinPair_unitBall_empty :
    IsWeakRobinPair (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ :=
  isWeakRobinPair_iff.mpr ⟨le_rfl, isBoundedDomain_ball 0 zero_lt_one, empty_subset _,
    isClosed_empty, fun y hy ↦ ⟨unitBallNeumann3D y, unitBallNeumann3D_regularConst y,
      isRobinFunction_unitBallNeumann3D (by simpa [mem_ball, dist_zero_right] using hy)⟩⟩

/-- `(Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∅)` is an admissible pair. -/
theorem isAdmissiblePair_unitBall_empty :
    IsAdmissiblePair (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ :=
  isWeakRobinPair_unitBall_empty.isAdmissiblePair_empty

/-- Explicit reduced modulus `M(B(0, 1), ∅, ![a₁, a₂], ![1, -1])` in `ℝ³` valid for all distinct
`a₁, a₂ ∈ Metric.ball 0 1` (including `a₂ = 0`). -/
theorem reducedModulus_unitBall_empty_two {a₁ a₂ : EuclideanSpace ℝ (Fin 3)}
    (ha₁ : a₁ ∈ Metric.ball 0 1) (ha₂ : a₂ ∈ Metric.ball 0 1) (hne : a₁ ≠ a₂) :
    reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] =
      (4 * Real.pi)⁻¹ *
        (-2 * ‖a₁ - a₂‖⁻¹ - 2 * (Real.sqrt (reflectionPoly3D a₁ a₂))⁻¹ +
          2 * Real.log (1 - ⟪a₁, a₂⟫_ℝ + Real.sqrt (reflectionPoly3D a₁ a₂)) +
          (1 - ‖a₁‖ ^ 2)⁻¹ + (1 - ‖a₂‖ ^ 2)⁻¹ -
          Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2))) := by
  have ha₁' : ‖a₁‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha₁
  have ha₂' : ‖a₂‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha₂
  have hvalid : IsValidPoleConfig (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] := by
    rw [isValidPoleConfig_iff]
    refine ⟨fun k ↦ by fin_cases k <;> assumption, fun i j hij ↦ ?_, fun _ ↦ by simp⟩
    fin_cases i <;> fin_cases j <;> simp_all
  have hg : ∀ k : Fin 2, IsRobinFunction (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅
      (![a₁, a₂] k) (unitBallNeumann3D (![a₁, a₂] k))
      (unitBallNeumann3D_regularConst (![a₁, a₂] k)) := fun k ↦ by
    fin_cases k <;> [exact isRobinFunction_unitBallNeumann3D ha₁';
      exact isRobinFunction_unitBallNeumann3D ha₂']
  rw [← reducedModulusWith_eq_reducedModulus isWeakRobinPair_unitBall_empty hvalid hg,
    reducedModulusWith_def, Fin.sum_univ_two]
  simp only [expansionConstWith_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} from by decide,
    Finset.sum_singleton, Finset.sum_singleton,
    show ![a₁, a₂] 1 = a₂ from rfl, show ![a₁, a₂] 0 = a₁ from rfl,
    show (![1, -1] : Fin 2 → ℝ) 0 = 1 from rfl, show (![1, -1] : Fin 2 → ℝ) 1 = -1 from rfl,
    unitBallNeumann3D_comm a₂ a₁, unitBallNeumann3D_regularConst_def,
    unitBallNeumann3D_regularConst_def, unitBallNeumann3D_def, norm_sub_rev a₂ a₁,
    reflectionPoly3D_comm a₂ a₁, real_inner_comm a₂ a₁]
  have hlog : Real.log (2 * (1 - ‖a₁‖ ^ 2)) + Real.log (2 * (1 - ‖a₂‖ ^ 2)) =
      Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2)) := by
    rw [← Real.log_mul (by nlinarith [norm_nonneg a₁]) (by nlinarith [norm_nonneg a₂])]
    congr 1; ring
  linear_combination -(4 * Real.pi)⁻¹ * hlog

/-- Literal `main.tex:474–480` formula for `4 * π * M(B(0, 1), ∅, ![a₁, a₂], ![1, -1])` when
`a₂ ≠ 0`. -/
theorem reducedModulus_unitBall_empty_two_ne_zero {a₁ a₂ : EuclideanSpace ℝ (Fin 3)}
    (ha₁ : a₁ ∈ Metric.ball 0 1) (ha₂ : a₂ ∈ Metric.ball 0 1) (hne : a₁ ≠ a₂) (ha₂0 : a₂ ≠ 0) :
    (4 * Real.pi) *
        reducedModulus (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∅ ![a₁, a₂] ![1, -1] =
      -2 / ‖a₁ - a₂‖ - 2 * ‖a₂‖ / ‖‖a₂‖ ^ 2 • a₁ - a₂‖ +
        2 * Real.log |1 - ⟪a₁, a₂⟫_ℝ + ‖‖a₂‖ ^ 2 • a₁ - a₂‖ / ‖a₂‖| +
        (1 - ‖a₁‖ ^ 2)⁻¹ + (1 - ‖a₂‖ ^ 2)⁻¹ -
        Real.log (4 * (1 - ‖a₁‖ ^ 2) * (1 - ‖a₂‖ ^ 2)) := by
  have ha₁' : ‖a₁‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha₁
  have ha₂' : ‖a₂‖ < 1 := by simpa [mem_ball, dist_zero_right] using ha₂
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have heq := unitBallNeumann3D_eq_paper ha₂0
    ((mul_le_of_le_one_left (norm_nonneg a₂) ha₁'.le).trans_lt ha₂')
  rw [unitBallNeumann3D_def] at heq
  have hinner := mul_left_cancel₀ (inv_ne_zero h4pi) heq
  rw [reducedModulus_unitBall_empty_two ha₁ ha₂ hne, ← mul_assoc, mul_inv_cancel₀ h4pi, one_mul,
    show -2 / ‖a₁ - a₂‖ = -2 * ‖a₁ - a₂‖⁻¹ from by rw [div_eq_mul_inv],
    show 2 * ‖a₂‖ / ‖‖a₂‖ ^ 2 • a₁ - a₂‖ = 2 * (‖a₂‖ / ‖‖a₂‖ ^ 2 • a₁ - a₂‖) from by ring]
  linear_combination -2 * hinner

end RadialShellHelper

end Papers.arxiv_1511_01662

end
