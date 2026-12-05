module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gugan Thoppe, Vivek S. Borkar, "A
   Concentration Bound for Stochastic Approximation via Alekseev's Formula",
   arXiv:1506.08657v6 (2019-03-30), https://arxiv.org/abs/1506.08657. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_08657.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local ODE Flow Localization Witness

Concrete witness for Thoppe and Borkar (`arXiv:1506.08657v6`, 2019-03-30,
`TB_Concentration_Bound_SSY_Corrected_v1.tex`, Remark 1.2 at lines 226–229 and Section 3 at
line 413), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_1506_08657.erratum_local_lase_no_global_ode_flow`: exhibits a globally `C²`
  drift `h(x) = -x + x^3` on `EuclideanSpace ℝ (Fin 1)` satisfying `IsDriftAssump h 0` and
  local `IsLyapunovAssump` on `Metric.ball 0 (1 / 2)` for which no global forward ODE
  trajectory exists from `u₀ = 2`. This motivates smoothly truncating `h` outside a ball
  containing `V^r` via `cutoffDrift` and `localODEFlow` in `Defs.lean`.

## Main declarations

* `Papers.arxiv_1506_08657.erratum_local_lase_no_global_ode_flow`
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1506_08657

section LocalODEFlowWitness

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

private noncomputable def cubicBlowupDrift : E₁ → E₁ :=
  fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ -(x i) + (x i) ^ 3)

private lemma contDiff_cubicBlowupDrift : ContDiff ℝ 2 cubicBlowupDrift :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.neg).add
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 3))

private lemma fderiv_cubicBlowupDrift_zero :
    fderiv ℝ cubicBlowupDrift 0 = -(ContinuousLinearMap.id ℝ E₁) := by
  have hcoord : ∀ i : Fin 1,
      HasFDerivAt (fun x : E₁ ↦ -(x i) + (x i) ^ 3) (-(EuclideanSpace.proj (𝕜 := ℝ) i)) 0 :=
    fun i ↦ by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := (0 : E₁)).fun_neg
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := (0 : E₁))).pow 3
      simpa using h1.fun_add h2
  have hpi := hasFDerivAt_pi.mpr hcoord
  let L : (Fin 1 → ℝ) →L[ℝ] E₁ := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hcomp : HasFDerivAt cubicBlowupDrift
      (L.comp (ContinuousLinearMap.pi fun i : Fin 1 ↦ -(EuclideanSpace.proj (𝕜 := ℝ) i))) 0 :=
    (ContinuousLinearMap.hasFDerivAt L).comp 0 hpi
  have hid : L.comp
      (ContinuousLinearMap.pi fun i : Fin 1 ↦ -(EuclideanSpace.proj (𝕜 := ℝ) i)) =
      -(ContinuousLinearMap.id ℝ E₁) := by
    ext x i; simp [L]
  rw [hid] at hcomp
  exact hcomp.fderiv

/-- **Local ODE flow localization witness** (Remark 1.2 and Section 3,
`TB_Concentration_Bound_SSY_Corrected_v1.tex:226-229`, `413`):
even for a globally `C²` drift `h(x) = -x + x^3` on `EuclideanSpace ℝ (Fin 1)` satisfying
`IsDriftAssump h 0` and local `IsLyapunovAssump` on `domV = Metric.ball 0 (1 / 2)`, a trajectory
initiated outside the basin at `u₀ = 2` blows up in finite time, so no global forward ODE
solution `γ : ℝ → EuclideanSpace ℝ (Fin 1)` exists from `u₀`. -/
theorem erratum_local_lase_no_global_ode_flow :
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ -(x i) + (x i) ^ 3)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let domV : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 2)
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 4)
    let u₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![2]
    IsDriftAssump h 0 ∧
    IsLyapunovAssump h 0 V domV B (1 / 8) (1 / 16) (1 / 16) (1 / 16) ∧
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1), γ 0 = u₀ ∧ ∀ t ≥ 0, HasDerivAt γ (h (γ t)) t := by
  intro h V domV B u₀
  change IsDriftAssump cubicBlowupDrift 0 ∧
    IsLyapunovAssump cubicBlowupDrift 0 V domV B (1 / 8) (1 / 16) (1 / 16) (1 / 16) ∧
    ¬ ∃ γ : ℝ → E₁, γ 0 = u₀ ∧ ∀ t ≥ 0, HasDerivAt γ (cubicBlowupDrift (γ t)) t
  have hdrift : IsDriftAssump cubicBlowupDrift 0 := by
    rw [isDriftAssump_iff]
    refine ⟨contDiff_cubicBlowupDrift, by ext i; simp [cubicBlowupDrift], ?_⟩
    rw [fderiv_cubicBlowupDrift_zero]
    exact ContinuousLinearMap.isHurwitzStable_neg_id
  have hlyap : IsLyapunovAssump cubicBlowupDrift 0 V domV B (1 / 8) (1 / 16) (1 / 16) (1 / 16) := by
    rw [isLyapunovAssump_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num), (contDiff_norm_sq ℝ).contDiffOn, by simp [V], ?_, ?_,
      measurableSet_closedBall, ?_, ?_, ?_⟩
    · intro x hx hx0
      have hx_norm : ‖x‖ < 1 / 2 := by simpa [domV, Metric.mem_ball, dist_zero_right] using hx
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      refine ⟨hx_pos, ?_⟩
      change fderiv ℝ (fun y : E₁ ↦ ‖y‖ ^ 2) x (cubicBlowupDrift x) < 0
      rw [fderiv_norm_sq_apply x]
      simp only [smul_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat]
      change (2 : ℝ) *
        ⟪x, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ -(x i) + (x i) ^ 3)⟫ < 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp only [star_trivial, Fin.isValue, PiLp.continuousLinearEquiv_symm_apply]
      have hxsq : (x 0) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hxsq_pos : 0 < (x 0) ^ 2 := hxsq.symm ▸ hx_pos
      have hxsq_lt : (x 0) ^ 2 < 1 / 4 := by rw [hxsq]; nlinarith [norm_nonneg x]
      nlinarith [show (-(x 0) + (x 0) ^ 3) * x 0 = (x 0) ^ 2 * ((x 0) ^ 2 - 1) by ring]
    · have heq : lyapunovSublevel V domV (1 / 8) = Metric.closedBall (0 : E₁) √(1 / 8) := by
        ext x
        simp only [mem_lyapunovSublevel_iff, domV, Metric.mem_ball, Metric.mem_closedBall,
          dist_zero_right, V]
        constructor
        · rintro ⟨_, hle⟩
          exact Real.le_sqrt_of_sq_le hle
        · intro hle
          have hsq : ‖x‖ ^ 2 ≤ 1 / 8 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8), norm_nonneg x]
          refine ⟨?_, hsq⟩
          have : ‖x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
          nlinarith [norm_nonneg x]
      rw [heq]
      exact isCompact_closedBall 0 √(1 / 8)
    · exact Metric.closedBall_subset_closedBall (by norm_num)
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [mem_lyapunovSublevel_iff]
      exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith),
        by dsimp only [V]; nlinarith [norm_nonneg x]⟩
    · rintro y ⟨x, hx, hyx⟩
      rw [mem_lyapunovSublevel_iff] at hx ⊢
      have hx1 : ‖x‖ ≤ 1 / 4 := by
        have : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by dsimp only [V] at hx; linarith
        nlinarith [norm_nonneg x]
      have hy_norm : ‖y‖ ≤ 5 / 16 := calc
        ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 1 / 4 := add_le_add hyx hx1
        _ = 5 / 16 := by norm_num
      exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith),
        by dsimp only [V]; nlinarith [norm_nonneg y]⟩
  refine ⟨hdrift, hlyap, fun ⟨γ, hγ0, hγ⟩ ↦ ?_⟩
  let y : ℝ → ℝ := fun t ↦ γ t 0
  have hy0 : y 0 = 2 := by simp [y, hγ0, u₀]
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (-(y t) + (y t) ^ 3) t := fun t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    simpa [y, cubicBlowupDrift, Function.comp_def] using hd
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  have hy_ge_two : ∀ t ≥ 0, 2 ≤ y t := by
    intro t₁ ht₁
    by_contra hlt
    push Not at hlt
    let K : Set ℝ := Set.Icc 0 t₁ ∩ y ⁻¹' Set.Ici 2
    have hK_comp : IsCompact K :=
      isCompact_Icc.of_isClosed_subset
        ((hy_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
        Set.inter_subset_left
    have hK_ne : K.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, by simp [hy0]⟩
    let T := sSup K
    have hT_mem : T ∈ K := hK_comp.sSup_mem hK_ne
    have hT_y : 2 ≤ y T := hT_mem.2
    have hT_lt : T < t₁ := lt_of_le_of_ne hT_mem.1.2 fun heq ↦ by
      rw [heq] at hT_y
      linarith
    have hT_deriv : HasDerivAt y (-(y T) + (y T) ^ 3) T := hy_deriv T hT_mem.1.1
    have hT_pos : 0 < -(y T) + (y T) ^ 3 := by
      have hsq : 4 ≤ (y T) ^ 2 := by nlinarith
      have hcub : 8 ≤ (y T) ^ 3 := by nlinarith
      nlinarith
    have hslope := hT_deriv.tendsto_slope_zero_right
    have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (y (T + h) - y T) := by
      simpa [smul_eq_mul] using hslope.eventually (lt_mem_nhds hT_pos)
    obtain ⟨h, hh_slope, hh_mem⟩ :=
      (hev1.and (Ioo_mem_nhdsGT (sub_pos.mpr hT_lt))).exists
    have hh0 : 0 < h := hh_mem.1
    have hTh_mem : T + h ∈ Set.Icc 0 t₁ := ⟨by linarith [hT_mem.1.1], by linarith [hh_mem.2]⟩
    have hTh_gt : 2 ≤ y (T + h) := by
      have hdiff : 0 < y (T + h) - y T := by
        have := mul_pos hh0 hh_slope
        rwa [← mul_assoc, mul_inv_cancel₀ hh0.ne', one_mul] at this
      linarith
    have hle_T : T + h ≤ T := le_csSup hK_comp.bddAbove ⟨hTh_mem, hTh_gt⟩
    linarith [hh0]
  let g : ℝ → ℝ := fun t ↦ -((y t) ^ 2)⁻¹ - (3 / 2 : ℝ) * t
  have hg_deriv : ∀ t ≥ 0, HasDerivAt g (2 * (1 - ((y t) ^ 2)⁻¹) - 3 / 2) t := fun t ht ↦ by
    have hyt : 2 ≤ y t := hy_ge_two t ht
    have hsq_pos : 0 < (y t) ^ 2 := by positivity
    have hd := (((hy_deriv t ht).fun_pow 2).inv hsq_pos.ne').fun_neg.fun_sub
      ((hasDerivAt_id t).const_mul (3 / 2))
    refine hd.congr_deriv ?_
    have hy_ne : y t ≠ 0 := by linarith
    field_simp [hy_ne]
    ring
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg_deriv s hs.1.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg_deriv s hs.1.le).deriv]
      have hsq : 4 ≤ (y s) ^ 2 := by nlinarith [hy_ge_two s hs.1.le]
      have hinv : ((y s) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hsq
      linarith
  have hg01 : g 0 ≤ g 1 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = -(1 / 4 : ℝ) := by dsimp only [g]; rw [hy0]; norm_num
  have hg1 : g 1 ≤ -(3 / 2 : ℝ) := by
    have hnn : 0 ≤ ((y 1) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    dsimp only [g]
    linarith
  linarith

end LocalODEFlowWitness

end Papers.arxiv_1506_08657
