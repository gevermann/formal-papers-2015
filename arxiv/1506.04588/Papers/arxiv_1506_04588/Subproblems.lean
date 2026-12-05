module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanqin Bai, Renli Liang, and Zhouwang Yang, "Splitting and successively solving augmented
Lagrangian method for optimization with semicontinuous variables and cardinality constraint",
arXiv:1506.04588 (v1), https://arxiv.org/abs/1506.04588v1. Original paper copyright (c) 2015 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_1506_04588.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Subproblem Theory for Splitting Augmented Lagrangian Optimization

Convex `x`-subproblem calculus and well-posedness, separable quadratic `y`-subproblem reduction and
closed-form binary knapsack optimization, and portfolio-selection and compressed-sensing subproblem
characterizations for the splitting and successively solving augmented Lagrangian (SSAL) method
(`arXiv:1506.04588v1`).

## Main declarations

- **Convex `x`-subproblem `(P_x)`**:
  `Papers.arxiv_1506_04588.hasGradientAt_splitAugLagrangian_fst`,
  `Papers.arxiv_1506_04588.gradient_splitAugLagrangian_fst`,
  `Papers.arxiv_1506_04588.contDiff_splitAugLagrangian_fst`,
  `Papers.arxiv_1506_04588.convexOn_splitAugLagrangian_fst`,
  `Papers.arxiv_1506_04588.strictConvexOn_splitAugLagrangian_fst`,
  `Papers.arxiv_1506_04588.existsUnique_isMinOn_splitAugLagrangian_fst`.
- **Separable quadratic `y`-subproblem `(P_y)`, `(MIP)`, and `(ILP)`**:
  `Papers.arxiv_1506_04588.zeroBranchSq`, `Papers.arxiv_1506_04588.boxClamp`,
  `Papers.arxiv_1506_04588.boxBranchSq`, `Papers.arxiv_1506_04588.boxClamp_mem_Icc`,
  `Papers.arxiv_1506_04588.boxClamp_eq_clampBox_of_le`,
  `Papers.arxiv_1506_04588.boxBranchSq_eq_sub_boxClamp_sq`,
  `Papers.arxiv_1506_04588.isMinOn_sq_sub_Icc_boxClamp`,
  `Papers.arxiv_1506_04588.pyCostDiff`, `Papers.arxiv_1506_04588.pyUpdateVec`,
  `Papers.arxiv_1506_04588.sqCoordDist_pyUpdateVec_eq`,
  `Papers.arxiv_1506_04588.pyUpdateVec_mem_mipFeasibleSet`,
  `Papers.arxiv_1506_04588.le_sqCoordDist_of_mem_mipFeasibleSet`,
  `Papers.arxiv_1506_04588.ilpUnconstrainedSol`,
  `Papers.arxiv_1506_04588.isMinOn_ilpObj_binary_ilpUnconstrainedSol`,
  `Papers.arxiv_1506_04588.isMinOn_ilpObj_ilpUnconstrainedSol_of_ge`,
  `Papers.arxiv_1506_04588.ilpSortedSol`,
  `Papers.arxiv_1506_04588.ilpSortedSol_mem_ilpFeasibleSet`,
  `Papers.arxiv_1506_04588.isMinOn_ilpObj_ilpSortedSol`,
  `Papers.arxiv_1506_04588.ilpGeneralSol`,
  `Papers.arxiv_1506_04588.ilpGeneralSol_mem_ilpFeasibleSet`,
  `Papers.arxiv_1506_04588.isMinOn_ilpObj_ilpGeneralSol`,
  `Papers.arxiv_1506_04588.isMinOn_splitAugLagrangian_pyUpdateVec_of_isMinOn_ilpObj`,
  `Papers.arxiv_1506_04588.pyOptSol`,
  `Papers.arxiv_1506_04588.pyOptSol_mem_semicontCardSet`,
  `Papers.arxiv_1506_04588.isMinOn_splitAugLagrangian_pyOptSol`.
- **Portfolio selection `(QCQP)` and compressed sensing `(NCSB)` subproblems**:
  `Papers.arxiv_1506_04588.isCompact_pnsBoxConstraintSet`,
  `Papers.arxiv_1506_04588.convex_pnsBoxConstraintSet`,
  `Papers.arxiv_1506_04588.strictConvexOn_qcqpObj`,
  `Papers.arxiv_1506_04588.existsUnique_isMinOn_qcqpObj`,
  `Papers.arxiv_1506_04588.hasGradientAt_csObj`, `Papers.arxiv_1506_04588.gradient_csObj`,
  `Papers.arxiv_1506_04588.isMinOn_splitAugLagrangian_csObj_univ_iff`,
  `Papers.arxiv_1506_04588.existsUnique_isMinOn_splitAugLagrangian_csObj_univ`,
  `Papers.arxiv_1506_04588.meanSqError`,
  `Papers.arxiv_1506_04588.meanSqError_eq_one_div_mul_norm_sq`,
  `Papers.arxiv_1506_04588.meanSqError_nonneg`,
  `Papers.arxiv_1506_04588.meanSqError_eq_zero_iff`,
  `Papers.arxiv_1506_04588.fin3_unsorted_pyOptSol_benchmark`.

## Source correspondence

Corresponds to Sections 4 and 5 of `arXiv:1506.04588v1`:
- Subsection 4.1: `hasGradientAt_splitAugLagrangian_fst`, `gradient_splitAugLagrangian_fst`,
  `contDiff_splitAugLagrangian_fst`, `convexOn_splitAugLagrangian_fst`,
  `strictConvexOn_splitAugLagrangian_fst`, `existsUnique_isMinOn_splitAugLagrangian_fst`.
- Subsection 4.2 (Equation (4.3), Theorems 4.1–4.2): `zeroBranchSq`, `boxClamp`, `boxBranchSq`,
  `boxClamp_mem_Icc`, `boxClamp_eq_clampBox_of_le`, `boxBranchSq_eq_sub_boxClamp_sq`,
  `isMinOn_sq_sub_Icc_boxClamp`, `pyCostDiff`, `pyUpdateVec`, `sqCoordDist_pyUpdateVec_eq`,
  `pyUpdateVec_mem_mipFeasibleSet`, `le_sqCoordDist_of_mem_mipFeasibleSet`,
  `ilpUnconstrainedSol`, `isMinOn_ilpObj_binary_ilpUnconstrainedSol`,
  `isMinOn_ilpObj_ilpUnconstrainedSol_of_ge`, `ilpSortedSol`, `ilpSortedSol_mem_ilpFeasibleSet`,
  `isMinOn_ilpObj_ilpSortedSol`, `ilpGeneralSol`, `ilpGeneralSol_mem_ilpFeasibleSet`,
  `isMinOn_ilpObj_ilpGeneralSol`, `isMinOn_splitAugLagrangian_pyUpdateVec_of_isMinOn_ilpObj`,
  `pyOptSol`, `pyOptSol_mem_semicontCardSet`, `isMinOn_splitAugLagrangian_pyOptSol`.
- Section 5 (Subsections 5.1–5.2): `isCompact_pnsBoxConstraintSet`, `convex_pnsBoxConstraintSet`,
  `strictConvexOn_qcqpObj`, `existsUnique_isMinOn_qcqpObj`, `hasGradientAt_csObj`,
  `gradient_csObj`, `isMinOn_splitAugLagrangian_csObj_univ_iff`,
  `existsUnique_isMinOn_splitAugLagrangian_csObj_univ`, `meanSqError`,
  `meanSqError_eq_one_div_mul_norm_sq`, `meanSqError_nonneg`, `meanSqError_eq_zero_iff`,
  `fin3_unsorted_pyOptSol_benchmark`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1506_04588

open Set Filter
open Optimization (IsBinary isBinary_ite)
open scoped Topology BigOperators Matrix InnerProductSpace RealInnerProductSpace Gradient

/-! ### 1. Convex `x`-Subproblem `(P_x)` -/

section ConvexXSubproblem

variable {n : ℕ}

/-- Pointwise gradient of `x ↦ splitAugLagrangian f ρ x yBar lamBar` at a differentiability point
`x` of `f`. -/
theorem hasGradientAt_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    {x yBar lamBar : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (fun z ↦ splitAugLagrangian f ρ z yBar lamBar)
      (∇ f x - lamBar - ρ • (yBar - x)) x := by
  have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x)) x :=
    hf.hasGradientAt.hasFDerivAt
  have hsub : HasFDerivAt (fun z ↦ yBar - z)
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    simpa [zero_sub] using (hasFDerivAt_const (𝕜 := ℝ) yBar x).fun_sub (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun z ↦ ⟪lamBar, yBar - z⟫_ℝ)
      ((innerSL ℝ lamBar).comp (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
    (innerSL ℝ lamBar).hasFDerivAt.comp x hsub
  have h3 : HasFDerivAt (fun z ↦ (ρ / 2) * ‖yBar - z‖ ^ 2)
      ((ρ / 2) • (2 • (innerSL ℝ (yBar - x)).comp
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) x :=
    hsub.norm_sq.const_mul (ρ / 2)
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun z ↦ splitAugLagrangian f ρ z yBar lamBar) =
      fun z ↦ (f z + ⟪lamBar, yBar - z⟫_ℝ) + (ρ / 2) * ‖yBar - z‖ ^ 2 from
      funext fun z ↦ splitAugLagrangian_def f ρ z yBar lamBar]
  convert (h1.add h2).add h3 using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_add, FunLike.coe_neg, FunLike.coe_smul, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    inner_neg_right, smul_eq_mul, conj_trivial]
  ring

/-- Gradient formula `∇_x L_ρ(x, ȳ, λ̄) = ∇ f(x) - λ̄ - ρ • (ȳ - x)` for differentiable `f`. -/
theorem gradient_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
    {x yBar lamBar : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    ∇ (fun z ↦ splitAugLagrangian f ρ z yBar lamBar) x = ∇ f x - lamBar - ρ • (yBar - x) :=
  (hasGradientAt_splitAugLagrangian_fst hf).gradient

/-- Smoothness preservation: if `f` is `C^k`, then `x ↦ splitAugLagrangian f ρ x yBar lamBar` is
`C^k`. -/
theorem contDiff_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k f) (ρ : ℝ) (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) := by
  rw [show (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) =
      fun x ↦ f x + ⟪lamBar, yBar - x⟫_ℝ + (ρ / 2) * ‖yBar - x‖ ^ 2 from
    funext fun x ↦ splitAugLagrangian_def f ρ x yBar lamBar]
  have hsub : ContDiff ℝ k (fun x ↦ yBar - x) := contDiff_const.sub contDiff_id
  exact (hf.add (contDiff_const.inner ℝ hsub)).add (contDiff_const.mul (hsub.norm_sq ℝ))

private lemma strongConvexOn_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hf : ConvexOn ℝ X f)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn X ρ (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) := by
  rw [strongConvexOn_iff_convex]
  have haff_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      splitAugLagrangian f ρ x yBar lamBar - ρ / 2 * ‖x‖ ^ 2) =
      fun x ↦ f x + (-(innerSL ℝ (lamBar + ρ • yBar)) x +
        (⟪lamBar, yBar⟫_ℝ + (ρ / 2) * ‖yBar‖ ^ 2)) := by
    ext x; rw [splitAugLagrangian_def, norm_sub_sq_real]
    simp only [innerSL_apply_apply, inner_sub_right, inner_add_left, inner_smul_left, conj_trivial]
    ring
  rw [haff_eq]
  exact hf.add (((-(innerSL ℝ (lamBar + ρ • yBar)).toLinearMap).convexOn hf.1).add_const _)

/-- Convexity of the `x`-subproblem objective: when `f` is convex on `X` and `0 ≤ ρ`,
`x ↦ splitAugLagrangian f ρ x yBar lamBar` is convex on `X`. -/
theorem convexOn_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hf : ConvexOn ℝ X f) (hρ : 0 ≤ ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ X (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) :=
  strongConvexOn_zero.mp ((strongConvexOn_splitAugLagrangian_fst hf yBar lamBar).mono hρ)

/-- Strict convexity of the `x`-subproblem objective: when `f` is convex on `X` and `0 < ρ`,
`x ↦ splitAugLagrangian f ρ x yBar lamBar` is strictly convex on `X`. -/
theorem strictConvexOn_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hf : ConvexOn ℝ X f) (hρ : 0 < ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ X (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) :=
  (strongConvexOn_splitAugLagrangian_fst hf yBar lamBar).strictConvexOn hρ

private lemma eq_of_isMinOn_of_strictConvexOn {X : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hg : StrictConvexOn ℝ X g) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn g X x₁) (hmin₂ : IsMinOn g X x₂) : x₁ = x₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ X := hg.1 hx₁ hx₂ hhalf.le hhalf.le hsum
  have hlt := hg.2 hx₁ hx₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have h1 : g x₂ ≤ g ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₂ hmid
  have h2 : g x₂ ≤ g x₁ := hmin₂ hx₁
  have h3 : g x₁ ≤ g x₂ := hmin₁ hx₂
  linarith

/-- Existence and uniqueness of the global minimizer for the convex `x`-subproblem `(P_x)` on any
nonempty closed convex set `X` when `f` is convex and differentiable on `ℝⁿ` and `0 < ρ`. -/
theorem existsUnique_isMinOn_splitAugLagrangian_fst {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hX_ne : X.Nonempty) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hρ : 0 < ρ) (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    ∃! xBar, xBar ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X xBar := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ splitAugLagrangian f ρ x yBar lamBar
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hg_sc := strongConvexOn_splitAugLagrangian_fst hf_conv (ρ := ρ) yBar lamBar
  have hg_diff : DifferentiableAt ℝ g x₀ :=
    (hasGradientAt_splitAugLagrangian_fst (hf_diff x₀)).differentiableAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z ↦
    (hasGradientAt_splitAugLagrangian_fst (hf_diff z)).continuousAt
  let S : Set (EuclideanSpace ℝ (Fin n)) := X ∩ {x | g x ≤ g x₀}
  have hS_closed : IsClosed S := hX_closed.inter (isClosed_le hg_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨(2 / ρ) * ‖∇ g x₀‖, fun x hx ↦ Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    have htan := hg_sc.add_add_le_of_hasFDerivWithinAt (mem_univ x₀) (mem_univ x)
      hg_diff.hasFDerivAt.hasFDerivWithinAt
    rw [← inner_gradient_left] at htan
    have hcs : -⟪∇ g x₀, x - x₀⟫_ℝ ≤ ‖∇ g x₀‖ * ‖x - x₀‖ := by
      calc -⟪∇ g x₀, x - x₀⟫_ℝ = ⟪-∇ g x₀, x - x₀⟫_ℝ := (inner_neg_left _ _).symm
        _ ≤ ‖-∇ g x₀‖ * ‖x - x₀‖ := real_inner_le_norm _ _
        _ = ‖∇ g x₀‖ * ‖x - x₀‖ := by rw [norm_neg]
    have hgx : g x ≤ g x₀ := hx.2
    have hquad : ρ / 2 * ‖x - x₀‖ ^ 2 ≤ ‖∇ g x₀‖ * ‖x - x₀‖ := by linarith
    by_cases h0 : ‖x - x₀‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : (ρ / 2 * ‖x - x₀‖) * ‖x - x₀‖ ≤ ‖∇ g x₀‖ * ‖x - x₀‖ := by
        simpa [sq, mul_assoc] using hquad
      have hle := le_of_mul_le_mul_right hmul hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨xBar, ⟨hxBarX, hxBarLe⟩, hminS⟩ :=
    hS_comp.exists_isMinOn ⟨x₀, hx₀, le_refl (g x₀)⟩ hg_cont.continuousOn
  have hminX : IsMinOn g X xBar := fun x hx ↦
    if hle : g x ≤ g x₀ then hminS ⟨hx, hle⟩ else hxBarLe.trans (le_of_not_ge hle)
  have hstrict :=
    strictConvexOn_splitAugLagrangian_fst (hf_conv.subset (subset_univ X) hX_conv) hρ yBar lamBar
  exact ⟨xBar, ⟨hxBarX, hminX⟩,
    fun y ⟨hyX, hminY⟩ ↦ eq_of_isMinOn_of_strictConvexOn hstrict hyX hxBarX hminY hminX⟩

end ConvexXSubproblem

/-! ### 2. Separable Quadratic `y`-Subproblem `(P_y)` and Closed-Form Knapsack Solution -/

section SeparableYSubproblem

variable {n : ℕ}

/-- Auxiliary zero-branch squared cost `q_i = (w i)² = min_{y_i = 0} (y_i - w_i)²`. -/
def zeroBranchSq (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ := (w i) ^ 2
lemma zeroBranchSq_def (w : EuclideanSpace ℝ (Fin n)) : zeroBranchSq w = fun i ↦ (w i) ^ 2 := rfl
@[simp, grind =] lemma zeroBranchSq_apply (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    zeroBranchSq w i = (w i) ^ 2 := rfl

/-- Coordinatewise clamping `min (b i) (max (w i) (a i))` onto the interval `[a i, b i]`. -/
def boxClamp (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  min (b i) (max (w i) (a i))
lemma boxClamp_def (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    boxClamp a b w = fun i ↦ min (b i) (max (w i) (a i)) := rfl
@[simp, grind =] lemma boxClamp_apply (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    boxClamp a b w i = min (b i) (max (w i) (a i)) := rfl

/-- Auxiliary active-branch squared cost `r_i = min_{a_i ≤ y_i ≤ b_i} (y_i - w_i)²`. -/
def boxBranchSq (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if w i < a i then (a i - w i) ^ 2 else if w i ≤ b i then 0 else (b i - w i) ^ 2
lemma boxBranchSq_def (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    boxBranchSq a b w = fun i ↦
      if w i < a i then (a i - w i) ^ 2 else if w i ≤ b i then 0 else (b i - w i) ^ 2 := rfl
@[simp, grind =] lemma boxBranchSq_apply (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : boxBranchSq a b w i =
      if w i < a i then (a i - w i) ^ 2 else if w i ≤ b i then 0 else (b i - w i) ^ 2 := rfl

/-- Whenever `a i ≤ b i`, `boxClamp a b w i` lies in `Set.Icc (a i) (b i)`. -/
theorem boxClamp_mem_Icc {a b : Fin n → ℝ} (w : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hab : a i ≤ b i) : boxClamp a b w i ∈ Set.Icc (a i) (b i) :=
  ⟨le_min hab (le_max_right (w i) (a i)), min_le_left (b i) (max (w i) (a i))⟩

/-- Whenever `a i ≤ b i`, `boxClamp a b w i` coincides with
`AugmentedLagrangian.clampBox a b (WithLp.ofLp w) i`. -/
theorem boxClamp_eq_clampBox_of_le {a b : Fin n → ℝ} (w : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hab : a i ≤ b i) : boxClamp a b w i = AugmentedLagrangian.clampBox a b (WithLp.ofLp w) i := by
  rw [boxClamp_apply, AugmentedLagrangian.clampBox_apply]
  rcases le_total (w i) (a i) with hwa | haw
  · rw [max_eq_right hwa, min_eq_right hab, min_eq_right (hwa.trans hab), max_eq_left hwa]
  · rcases le_total (w i) (b i) with hwb | hbw
    · rw [max_eq_left haw, min_eq_right hwb, max_eq_right haw]
    · rw [max_eq_left haw, min_eq_left hbw, max_eq_right hab]

/-- Whenever `a i ≤ b i`, the piecewise cost `boxBranchSq a b w i` equals the squared distance from
`w i` to `boxClamp a b w i`. -/
theorem boxBranchSq_eq_sub_boxClamp_sq {a b : Fin n → ℝ} (w : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hab : a i ≤ b i) : boxBranchSq a b w i = (boxClamp a b w i - w i) ^ 2 := by
  rw [boxBranchSq_apply, boxClamp_apply]
  split_ifs with hwa hwb
  · rw [max_eq_right hwa.le, min_eq_right hab]
  · rw [max_eq_left (not_lt.mp hwa), min_eq_right hwb, sub_self, zero_pow two_ne_zero]
  · rw [max_eq_left (not_lt.mp hwa), min_eq_left (le_of_not_ge hwb)]

/-- Whenever `a i ≤ b i`, `boxClamp a b w i` minimizes `t ↦ (t - w i)²` over `Set.Icc (a i) (b i)`.
-/
theorem isMinOn_sq_sub_Icc_boxClamp {a b : Fin n → ℝ} (w : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hab : a i ≤ b i) :
    IsMinOn (fun t : ℝ ↦ (t - w i) ^ 2) (Set.Icc (a i) (b i)) (boxClamp a b w i) := by
  intro t ⟨hta, htb⟩
  change (boxClamp a b w i - w i) ^ 2 ≤ (t - w i) ^ 2
  rw [← boxBranchSq_eq_sub_boxClamp_sq w hab, boxBranchSq_apply]
  split_ifs with hwa hwb
  · nlinarith
  · exact sq_nonneg (t - w i)
  · nlinarith [lt_of_not_ge hwb]

/-- Coordinatewise cost difference `v_i = r_i - w_i²` for the binary knapsack problem `(ILP)`. -/
def pyCostDiff (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  boxBranchSq a b w i - (w i) ^ 2
lemma pyCostDiff_def (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    pyCostDiff a b w = fun i ↦ boxBranchSq a b w i - (w i) ^ 2 := rfl
@[simp, grind =] lemma pyCostDiff_apply (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : pyCostDiff a b w i = boxBranchSq a b w i - (w i) ^ 2 := rfl

/-- Primal `y`-update vector `ȳ_i = z_i * min (b_i) (max (w_i) (a_i))` associated with a binary
indicator `z`. -/
def pyUpdateVec (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z i * min (b i) (max (w i) (a i)))
lemma pyUpdateVec_def (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) :
    pyUpdateVec a b w z = WithLp.toLp 2 (fun i ↦ z i * min (b i) (max (w i) (a i))) := rfl
@[simp, grind =] lemma pyUpdateVec_apply (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℝ) (i : Fin n) :
    pyUpdateVec a b w z i = z i * min (b i) (max (w i) (a i)) := rfl

/-- Exact objective decomposition of `sqCoordDist w (pyUpdateVec a b w z)` into the constant
`∑ i, (w i)²` plus the linear knapsack objective `ilpObj (pyCostDiff a b w) z` on binary `z`. -/
theorem sqCoordDist_pyUpdateVec_eq {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (w : EuclideanSpace ℝ (Fin n)) {z : Fin n → ℝ} (hz : ∀ i, IsBinary (z i)) :
    sqCoordDist w (pyUpdateVec a b w z) = (∑ i, (w i) ^ 2) + ilpObj (pyCostDiff a b w) z := by
  rw [sqCoordDist_def, ilpObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pyUpdateVec_apply, pyCostDiff_apply, boxBranchSq_eq_sub_boxClamp_sq w (hab i), boxClamp_apply]
  rcases hz i with hz0 | hz1 <;> [rw [hz0]; rw [hz1]] <;> ring

/-- Lifting feasibility: for `∀ i, a i ≤ b i` and `z ∈ ilpFeasibleSet n K`, the pair
`(pyUpdateVec a b w z, z)` belongs to `mipFeasibleSet a b K` and its primal component belongs to
`semicontCardSet a b K`. -/
theorem pyUpdateVec_mem_mipFeasibleSet {a b : Fin n → ℝ} {K : ℕ} (hab : ∀ i, a i ≤ b i)
    (w : EuclideanSpace ℝ (Fin n)) {z : Fin n → ℝ} (hz : z ∈ ilpFeasibleSet n K) :
    (pyUpdateVec a b w z, z) ∈ mipFeasibleSet a b K ∧
      pyUpdateVec a b w z ∈ semicontCardSet a b K := by
  rcases mem_ilpFeasibleSet_iff.mp hz with ⟨hsum, hbin⟩
  have hmip : (pyUpdateVec a b w z, z) ∈ mipFeasibleSet a b K := by
    rw [mem_mipFeasibleSet_iff]
    refine ⟨hsum, fun i ↦ ?_, hbin⟩
    have hmem := boxClamp_mem_Icc w (hab i)
    rw [boxClamp_apply, mem_Icc] at hmem
    simp only [pyUpdateVec_apply]
    rcases hbin i with hz0 | hz1
    · rw [hz0]; simp
    · rw [hz1]; simpa only [one_mul] using hmem
  exact ⟨hmip, fst_mem_semicontCardSet_of_mem_mipFeasibleSet hmip⟩

/-- Lower bound on the mixed-integer objective over `mipFeasibleSet a b K` in terms of the reduced
binary knapsack objective `ilpObj (pyCostDiff a b w)`. -/
theorem le_sqCoordDist_of_mem_mipFeasibleSet {a b : Fin n → ℝ} {K : ℕ} (hab : ∀ i, a i ≤ b i)
    (w : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)}
    (hp : p ∈ mipFeasibleSet a b K) :
    (∑ i, (w i) ^ 2) + ilpObj (pyCostDiff a b w) p.2 ≤ sqCoordDist w p.1 := by
  rcases mem_mipFeasibleSet_iff.mp hp with ⟨-, hbox, hbin⟩
  rw [ilpObj_def, sqCoordDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pyCostDiff_apply]
  rcases hbin i with hz0 | hz1
  · have hb := hbox i; rw [hz0, zero_mul, zero_mul] at hb
    rw [hz0, le_antisymm hb.2 hb.1]; linarith
  · have hb := hbox i; rw [hz1, one_mul, one_mul] at hb
    have hmin := isMinOn_sq_sub_Icc_boxClamp w (hab i) hb
    change (boxClamp a b w i - w i) ^ 2 ≤ (p.1 i - w i) ^ 2 at hmin
    rw [← boxBranchSq_eq_sub_boxClamp_sq w (hab i)] at hmin
    rw [hz1]; linarith

end SeparableYSubproblem

section KnapsackClosedForm

variable {n : ℕ}

/-- Unconstrained binary minimizer `z̄_i = 1` if `v_i ≤ 0` and `0` otherwise for the
void-cardinality case `n ≤ K`. -/
def ilpUnconstrainedSol (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ if v i ≤ 0 then 1 else 0
lemma ilpUnconstrainedSol_def (v : Fin n → ℝ) :
    ilpUnconstrainedSol v = fun i ↦ if v i ≤ 0 then 1 else 0 := rfl
@[simp, grind =] lemma ilpUnconstrainedSol_apply (v : Fin n → ℝ) (i : Fin n) :
    ilpUnconstrainedSol v i = if v i ≤ 0 then 1 else 0 := rfl

/-- `ilpUnconstrainedSol v` globally minimizes `ilpObj v` over the binary hypercube `{0, 1}ⁿ`. -/
theorem isMinOn_ilpObj_binary_ilpUnconstrainedSol (v : Fin n → ℝ) :
    IsMinOn (ilpObj v) {z : Fin n → ℝ | ∀ i, IsBinary (z i)} (ilpUnconstrainedSol v) := by
  intro z hz
  change ilpObj v (ilpUnconstrainedSol v) ≤ ilpObj v z
  rw [ilpObj_def, ilpObj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ilpUnconstrainedSol_apply]
  rcases hz i with hz0 | hz1 <;> split_ifs with hv <;> [rw [hz0]; rw [hz0]; rw [hz1]; rw [hz1]] <;>
    linarith

/-- When `n ≤ K`, the cardinality constraint is inactive and `ilpUnconstrainedSol v` globally
minimizes `ilpObj v` over `ilpFeasibleSet n K`. -/
theorem isMinOn_ilpObj_ilpUnconstrainedSol_of_ge {K : ℕ} (hK : n ≤ K) (v : Fin n → ℝ) :
    IsMinOn (ilpObj v) (ilpFeasibleSet n K) (ilpUnconstrainedSol v) := by
  rw [ilpFeasibleSet_eq_binary_of_ge hK]
  exact isMinOn_ilpObj_binary_ilpUnconstrainedSol v

/-- Closed-form binary knapsack solution `z̄_i = 1` if `(i : ℕ) < K ∧ v i ≤ 0`, else `0`, for an
ascendingly sorted cost vector `v`. -/
def ilpSortedSol (K : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < K ∧ v i ≤ 0 then 1 else 0
lemma ilpSortedSol_def (K : ℕ) (v : Fin n → ℝ) :
    ilpSortedSol K v = fun i : Fin n ↦ if (i : ℕ) < K ∧ v i ≤ 0 then 1 else 0 := rfl
@[simp, grind =] lemma ilpSortedSol_apply (K : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ilpSortedSol K v i = if (i : ℕ) < K ∧ v i ≤ 0 then 1 else 0 := rfl

/-- For every `K` and `v`, `ilpSortedSol K v` belongs to `ilpFeasibleSet n K`. -/
theorem ilpSortedSol_mem_ilpFeasibleSet (K : ℕ) (v : Fin n → ℝ) :
    ilpSortedSol K v ∈ ilpFeasibleSet n K := by
  rw [mem_ilpFeasibleSet_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < K)
    have hle1 : ∑ i : Fin n, ilpSortedSol K v i ≤
        ∑ i : Fin n, if (i : ℕ) < K then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [ilpSortedSol_apply]
      split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd h1.1 h2; norm_num; exact le_rfl]
    have hsumA : (∑ i : Fin n, if (i : ℕ) < K then (1 : ℝ) else 0) = (A.card : ℝ) := by
      rw [← Finset.sum_filter (s := Finset.univ)]; simp [A]
    have hcard : A.card ≤ K := by
      have hmap : (A.map ⟨Fin.val, Fin.val_injective⟩).card ≤ (Finset.range K).card :=
        Finset.card_le_card fun m hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨i, hiA, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hiA).2
      simpa using hmap
    exact hle1.trans (hsumA.trans_le (Nat.cast_le.mpr hcard))
  · rw [ilpSortedSol_apply]; exact isBinary_ite _

/-- Closed-form optimality for sorted knapsack costs: whenever `v` is monotone (`v₀ ≤ v₁ ≤ ⋯`),
`ilpSortedSol K v` globally minimizes `ilpObj v` over `ilpFeasibleSet n K`. -/
theorem isMinOn_ilpObj_ilpSortedSol (K : ℕ) {v : Fin n → ℝ} (hv : Monotone v) :
    IsMinOn (ilpObj v) (ilpFeasibleSet n K) (ilpSortedSol K v) := by
  intro z hz
  rcases mem_ilpFeasibleSet_iff.mp hz with ⟨hz_sum, hz_bin⟩
  change ilpObj v (ilpSortedSol K v) ≤ ilpObj v z
  by_cases hall : ∀ i : Fin n, v i ≤ 0 → (i : ℕ) < K
  · rw [ilpObj_def, ilpObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ilpSortedSol_apply]
    rcases hz_bin i with hz0 | hz1
    · rw [hz0, mul_zero]; split_ifs with h <;> [linarith [h.2]; linarith]
    · rw [hz1, mul_one]
      by_cases hvi : v i ≤ 0
      · rw [ite_eq_left ⟨hall i hvi, hvi⟩, mul_one]
      · rw [ite_eq_right (fun h ↦ hvi h.2), mul_zero]; linarith
  · push Not at hall
    obtain ⟨i₀, hvi₀, hKi₀⟩ := hall
    have hKn : K < n := lt_of_le_of_lt hKi₀ i₀.isLt
    let kFin : Fin n := ⟨K, hKn⟩
    have hvk_nonpos : v kFin ≤ 0 := (hv (Fin.le_def.mpr hKi₀)).trans hvi₀
    have hsol_eq : ∀ i : Fin n, ilpSortedSol K v i = if (i : ℕ) < K then 1 else 0 := fun i ↦ by
      rw [ilpSortedSol_apply]
      by_cases hiK : (i : ℕ) < K
      · rw [ite_eq_left ⟨hiK, (hv (Fin.le_def.mpr hiK.le)).trans hvk_nonpos⟩, ite_eq_left hiK]
      · rw [ite_eq_right (fun h ↦ hiK h.1), ite_eq_right hiK]
    have hsum_sol : ∑ i : Fin n, ilpSortedSol K v i = (K : ℝ) := by
      simp only [hsol_eq, ← Finset.sum_filter]
      let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < K)
      have hmap : A.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range K := by
        ext m
        simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        exact ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦ ⟨⟨m, hm.trans hKn⟩, hm, rfl⟩⟩
      have hcard : A.card = K := by simpa using congr_arg Finset.card hmap
      simp [A, hcard]
    have hdiff_sum : 0 ≤ ∑ i : Fin n, (ilpSortedSol K v i - z i) := by
      rw [Finset.sum_sub_distrib, hsum_sol]; linarith
    have hterm : ∀ i : Fin n, v i * (ilpSortedSol K v i - z i) ≤
        v kFin * (ilpSortedSol K v i - z i) := fun i ↦ by
      rw [hsol_eq i]
      by_cases hiK : (i : ℕ) < K
      · rw [ite_eq_left hiK]
        exact mul_le_mul_of_nonneg_right (hv (Fin.le_def.mpr hiK.le))
          (sub_nonneg.mpr (hz_bin i).le_one)
      · rw [ite_eq_right hiK]
        have hk_le : kFin ≤ i := Fin.le_def.mpr (not_lt.mp hiK)
        nlinarith [hv hk_le, (hz_bin i).nonneg]
    have hsum_le : ∑ i : Fin n, v i * (ilpSortedSol K v i - z i) ≤
        v kFin * ∑ i : Fin n, (ilpSortedSol K v i - z i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
    have hsub_nonpos : ilpObj v (ilpSortedSol K v) - ilpObj v z ≤ 0 := by
      rw [ilpObj_def, ilpObj_def, ← Finset.sum_sub_distrib,
        show (∑ i : Fin n, (v i * ilpSortedSol K v i - v i * z i)) =
          ∑ i : Fin n, v i * (ilpSortedSol K v i - z i) from
          Finset.sum_congr rfl fun i _ ↦ (mul_sub (v i) _ _).symm]
      exact hsum_le.trans (mul_nonpos_of_nonpos_of_nonneg hvk_nonpos hdiff_sum)
    linarith

/-- General binary knapsack solution for an arbitrary (possibly unsorted) cost vector `v`, obtained
by sorting `v` via `Tuple.sort v`, applying `ilpSortedSol`, and pulling back along
`(Tuple.sort v).symm`. -/
def ilpGeneralSol (K : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ilpSortedSol K (v ∘ Tuple.sort v) ((Tuple.sort v).symm i)
lemma ilpGeneralSol_def (K : ℕ) (v : Fin n → ℝ) :
    ilpGeneralSol K v = fun i ↦ ilpSortedSol K (v ∘ Tuple.sort v) ((Tuple.sort v).symm i) := rfl
@[simp, grind =] lemma ilpGeneralSol_apply (K : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ilpGeneralSol K v i = ilpSortedSol K (v ∘ Tuple.sort v) ((Tuple.sort v).symm i) := rfl

/-- For every `K` and arbitrary `v`, `ilpGeneralSol K v` belongs to `ilpFeasibleSet n K`. -/
theorem ilpGeneralSol_mem_ilpFeasibleSet (K : ℕ) (v : Fin n → ℝ) :
    ilpGeneralSol K v ∈ ilpFeasibleSet n K := by
  have hmem := ilpSortedSol_mem_ilpFeasibleSet K (v ∘ Tuple.sort v)
  rw [mem_ilpFeasibleSet_iff] at hmem ⊢
  exact ⟨(Equiv.sum_comp (Tuple.sort v).symm
    (ilpSortedSol K (v ∘ Tuple.sort v))).trans_le hmem.1,
    fun i ↦ hmem.2 ((Tuple.sort v).symm i)⟩

/-- Global optimality of `ilpGeneralSol K v` for the binary knapsack subproblem `(ILP)` for any
(not necessarily sorted) cost vector `v : Fin n → ℝ`. -/
theorem isMinOn_ilpObj_ilpGeneralSol (K : ℕ) (v : Fin n → ℝ) :
    IsMinOn (ilpObj v) (ilpFeasibleSet n K) (ilpGeneralSol K v) := by
  intro z hz
  rcases mem_ilpFeasibleSet_iff.mp hz with ⟨hz_sum, hz_bin⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort v
  have hz'_mem : z ∘ σ ∈ ilpFeasibleSet n K :=
    mem_ilpFeasibleSet_iff.mpr ⟨(Equiv.sum_comp σ z).trans_le hz_sum, fun j ↦ hz_bin (σ j)⟩
  have hmin_sorted := isMinOn_ilpObj_ilpSortedSol K (Tuple.monotone_sort v) hz'_mem
  change ilpObj (v ∘ σ) (ilpSortedSol K (v ∘ σ)) ≤ ilpObj (v ∘ σ) (z ∘ σ) at hmin_sorted
  have hlhs : ilpObj v (ilpGeneralSol K v) = ilpObj (v ∘ σ) (ilpSortedSol K (v ∘ σ)) := by
    rw [ilpObj_def, ilpObj_def]
    exact (Equiv.sum_comp σ (fun i ↦ v i * ilpGeneralSol K v i)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by simp [σ])
  have hrhs : ilpObj v z = ilpObj (v ∘ σ) (z ∘ σ) := by
    rw [ilpObj_def, ilpObj_def]; exact (Equiv.sum_comp σ (fun i ↦ v i * z i)).symm
  change ilpObj v (ilpGeneralSol K v) ≤ ilpObj v z
  linarith

end KnapsackClosedForm

section PyOptimality

variable {n : ℕ}

/-- Explicit primal-dual optimality theorem for `(P_y)` and `(MIP)`: given `0 < ρ`,
`∀ i, a i ≤ b i`, and any minimizer `zBar ∈ ilpFeasibleSet n K` of `(ILP)` with cost
`pyCostDiff a b (proxCenter ρ xBar lamBar)`, the primal vector
`pyUpdateVec a b (proxCenter ρ xBar lamBar) zBar` is feasible for both `(MIP)` and `(P_y)` and
globally minimizes both objectives. -/
theorem isMinOn_splitAugLagrangian_pyUpdateVec_of_isMinOn_ilpObj
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) {a b : Fin n → ℝ}
    (hab : ∀ i, a i ≤ b i) {K : ℕ} (xBar lamBar : EuclideanSpace ℝ (Fin n)) {zBar : Fin n → ℝ}
    (hzFeas : zBar ∈ ilpFeasibleSet n K)
    (hzMin : IsMinOn (ilpObj (pyCostDiff a b (proxCenter ρ xBar lamBar)))
      (ilpFeasibleSet n K) zBar) :
    let w := proxCenter ρ xBar lamBar
    (pyUpdateVec a b w zBar, zBar) ∈ mipFeasibleSet a b K ∧
      pyUpdateVec a b w zBar ∈ semicontCardSet a b K ∧
      IsMinOn (fun q ↦ sqCoordDist w q.1) (mipFeasibleSet a b K) (pyUpdateVec a b w zBar, zBar) ∧
      IsMinOn (fun y ↦ splitAugLagrangian f ρ xBar y lamBar) (semicontCardSet a b K)
        (pyUpdateVec a b w zBar) := by
  set w := proxCenter ρ xBar lamBar
  obtain ⟨hmip, hsemi⟩ := pyUpdateVec_mem_mipFeasibleSet hab w hzFeas
  have hmin_mip : IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦ sqCoordDist w q.1)
      (mipFeasibleSet a b K) (pyUpdateVec a b w zBar, zBar) := fun q hq ↦ by
    change sqCoordDist w (pyUpdateVec a b w zBar) ≤ sqCoordDist w q.1
    rcases mem_mipFeasibleSet_iff.mp hq with ⟨hq_sum, -, hq_bin⟩
    have hilp_le : ilpObj (pyCostDiff a b w) zBar ≤ ilpObj (pyCostDiff a b w) q.2 :=
      hzMin (mem_ilpFeasibleSet_iff.mpr ⟨hq_sum, hq_bin⟩)
    linarith [sqCoordDist_pyUpdateVec_eq hab w (mem_ilpFeasibleSet_iff.mp hzFeas).2,
      le_sqCoordDist_of_mem_mipFeasibleSet hab w hq]
  have hmin_sq := (isMinOn_mipFeasibleSet_iff w a b K (pyUpdateVec a b w zBar, zBar)).mp hmin_mip
  exact ⟨hmip, hsemi, hmin_mip,
    (isMinOn_splitAugLagrangian_snd_iff_sqCoordDist f hρ xBar lamBar a b K
      (pyUpdateVec a b w zBar)).mpr hmin_sq⟩

/-- Canonical closed-form global minimizer of the `y`-subproblem `(P_y)` obtained by combining
`pyUpdateVec` with `ilpGeneralSol`. -/
def pyOptSol (ρ : ℝ) (a b : Fin n → ℝ) (K : ℕ) (xBar lamBar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  pyUpdateVec a b (proxCenter ρ xBar lamBar)
    (ilpGeneralSol K (pyCostDiff a b (proxCenter ρ xBar lamBar)))
lemma pyOptSol_def (ρ : ℝ) (a b : Fin n → ℝ) (K : ℕ) (xBar lamBar : EuclideanSpace ℝ (Fin n)) :
    pyOptSol ρ a b K xBar lamBar = pyUpdateVec a b (proxCenter ρ xBar lamBar)
      (ilpGeneralSol K (pyCostDiff a b (proxCenter ρ xBar lamBar))) := rfl

/-- Feasibility of the closed-form `y`-update `pyOptSol` in `semicontCardSet a b K` whenever
`∀ i, a i ≤ b i`. -/
theorem pyOptSol_mem_semicontCardSet (ρ : ℝ) {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (K : ℕ)
    (xBar lamBar : EuclideanSpace ℝ (Fin n)) :
    pyOptSol ρ a b K xBar lamBar ∈ semicontCardSet a b K := by
  rw [pyOptSol_def]
  exact (pyUpdateVec_mem_mipFeasibleSet hab (proxCenter ρ xBar lamBar)
    (ilpGeneralSol_mem_ilpFeasibleSet K _)).2

/-- Closed-form global optimality of `pyOptSol ρ a b K xBar lamBar` for the nonconvex `y`-subproblem
`(P_y)` whenever `0 < ρ` and `∀ i, a i ≤ b i`. -/
theorem isMinOn_splitAugLagrangian_pyOptSol (f : EuclideanSpace ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (K : ℕ)
    (xBar lamBar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ splitAugLagrangian f ρ xBar y lamBar) (semicontCardSet a b K)
      (pyOptSol ρ a b K xBar lamBar) := by
  rw [pyOptSol_def]
  exact (isMinOn_splitAugLagrangian_pyUpdateVec_of_isMinOn_ilpObj f hρ hab xBar lamBar
    (ilpGeneralSol_mem_ilpFeasibleSet K _) (isMinOn_ilpObj_ilpGeneralSol K _)).2.2.2

end PyOptimality

/-! ### 3. Portfolio Selection `(QCQP)` and Compressed Sensing `(NCSB)` Subproblems -/

section PortfolioSubproblem

variable {n : ℕ}

private lemma isClosed_boxSet (b : Fin n → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i ≤ b i} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i ≤ b i} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc 0 (b i) by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous

/-- Compactness of the box-tightened continuous constraint set `pnsBoxConstraintSet d σ₀ α ρ₀ b`
of the portfolio `(QCQP)` `x`-update subproblem. -/
theorem isCompact_pnsBoxConstraintSet (d : Fin n → ℝ) (σ₀ : ℝ) (α : EuclideanSpace ℝ (Fin n))
    (ρ₀ : ℝ) (b : Fin n → ℝ) : IsCompact (pnsBoxConstraintSet d σ₀ α ρ₀ b) := by
  have hclosed : IsClosed (pnsBoxConstraintSet d σ₀ α ρ₀ b) := by
    rw [show pnsBoxConstraintSet d σ₀ α ρ₀ b =
        pnsConstraintSet d σ₀ α ρ₀ ∩ {x | ∀ i, 0 ≤ x i ∧ x i ≤ b i} by ext x; simp]
    exact (isClosed_pnsConstraintSet d σ₀ α ρ₀).inter (isClosed_boxSet b)
  have hB : IsCompact (Set.univ.pi fun i : Fin n ↦ Set.Icc (0 : ℝ) (b i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  refine (hB.image e.continuous).of_isClosed_subset hclosed fun x hx ↦ ?_
  exact ⟨WithLp.ofLp x, fun i _ ↦ (mem_pnsBoxConstraintSet_iff.mp hx).2 i, by ext i; rfl⟩

/-- Convexity of `pnsBoxConstraintSet d σ₀ α ρ₀ b` whenever `∀ i, 0 ≤ d i`. -/
theorem convex_pnsBoxConstraintSet {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (σ₀ : ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ) (b : Fin n → ℝ) :
    Convex ℝ (pnsBoxConstraintSet d σ₀ α ρ₀ b) := by
  have hbox_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i ≤ b i} := by
    intro x hx y hy u v hu hv huv i
    refine ⟨add_nonneg (mul_nonneg hu (hx i).1) (mul_nonneg hv (hy i).1), ?_⟩
    calc u * x i + v * y i ≤ u * b i + v * b i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 hu) (mul_le_mul_of_nonneg_left (hy i).2 hv)
      _ = b i := by rw [← add_mul, huv, one_mul]
  rw [show pnsBoxConstraintSet d σ₀ α ρ₀ b =
      pnsConstraintSet d σ₀ α ρ₀ ∩ {x | ∀ i, 0 ≤ x i ∧ x i ≤ b i} by ext x; simp]
  exact (convex_pnsConstraintSet hd σ₀ α ρ₀).inter hbox_conv

/-- Strict convexity of the `(QCQP)` objective `qcqpObj Q d ρ yBar lamBar` on any convex set `S`
whenever `Q` is positive semidefinite, `∀ i, 0 ≤ d i`, and `0 < ρ`. -/
theorem strictConvexOn_qcqpObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) : StrictConvexOn ℝ S (qcqpObj Q d ρ yBar lamBar) := by
  have hQD_conv : ConvexOn ℝ S (covQuadObj (Q + Matrix.diagonal d)) := by
    rw [show covQuadObj (Q + Matrix.diagonal d) = fun x ↦ covQuadObj Q x + diagQuad d x by
      ext x; rw [covQuadObj_add_matrix, diagQuad_eq_covQuadObj_diagonal]]
    exact ((convexOn_covQuadObj hQ).add (convexOn_diagQuad hd)).subset (subset_univ S) hS
  have hstrict_lag := strictConvexOn_splitAugLagrangian_fst hQD_conv hρ yBar lamBar
  rw [show qcqpObj Q d ρ yBar lamBar = fun x ↦
      splitAugLagrangian (covQuadObj (Q + Matrix.diagonal d)) ρ x yBar lamBar +
        (-(⟪lamBar, yBar⟫_ℝ + (ρ / 2) * ‖yBar‖ ^ 2)) by
    ext x; rw [splitAugLagrangian_covQuadObj_eq_qcqpObj]; ring]
  exact hstrict_lag.add_const _

/-- Existence and uniqueness of the global minimizer for the portfolio `(QCQP)` `x`-update
subproblem on a nonempty `pnsBoxConstraintSet d σ₀ α ρ₀ b` when `Q` is positive semidefinite,
`∀ i, 0 ≤ d i`, and `0 < ρ`. -/
theorem existsUnique_isMinOn_qcqpObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {σ₀ : ℝ} {α : EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ}
    {b : Fin n → ℝ} (hne : (pnsBoxConstraintSet d σ₀ α ρ₀ b).Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    ∃! xBar, xBar ∈ pnsBoxConstraintSet d σ₀ α ρ₀ b ∧
      IsMinOn (qcqpObj Q d ρ yBar lamBar) (pnsBoxConstraintSet d σ₀ α ρ₀ b) xBar := by
  let S := pnsBoxConstraintSet d σ₀ α ρ₀ b
  have hcont : Continuous (qcqpObj Q d ρ yBar lamBar) := by
    rw [funext (qcqpObj_def Q d ρ yBar lamBar)]
    exact (contDiff_covQuadObj _ (k := 0)).continuous.sub (continuous_const.inner continuous_id)
  obtain ⟨xBar, hxBar, hmin⟩ :=
    (isCompact_pnsBoxConstraintSet d σ₀ α ρ₀ b).exists_isMinOn hne hcont.continuousOn
  have hstrict := strictConvexOn_qcqpObj hQ hd hρ yBar lamBar
    (convex_pnsBoxConstraintSet hd σ₀ α ρ₀ b)
  exact ⟨xBar, ⟨hxBar, hmin⟩,
    fun y ⟨hy, hminY⟩ ↦ eq_of_isMinOn_of_strictConvexOn hstrict hy hxBar hminY hmin⟩

end PortfolioSubproblem

section CompressedSensingSubproblem

private def matrixEuclCLM {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm :
      (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p)).comp <|
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private lemma matrixEuclCLM_apply {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    matrixEuclCLM A x i = (A *ᵥ WithLp.ofLp x) i := rfl

private lemma inner_matrixEuclCLM_right {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matrixEuclCLM A v⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp u), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h1 : (∑ i : Fin p, matrixEuclCLM A v i * u i) = (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp v) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [matrixEuclCLM_apply, mul_comm]
  have h2 : (∑ j : Fin n, v j * (Aᵀ *ᵥ WithLp.ofLp u) j) =
      (Aᵀ *ᵥ WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v := by simp only [dotProduct, mul_comm]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma csObj_eq_half_norm_sq {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    csObj A bObs x = (1 / 2) * ‖matrixEuclCLM A x - bObs‖ ^ 2 := by
  rw [csObj_def, EuclideanSpace.real_norm_sq_eq]
  refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [PiLp.sub_apply, matrixEuclCLM_apply]; simp [Matrix.mulVec, dotProduct]

/-- Pointwise gradient of the compressed-sensing least-squares objective `csObj A bObs`. -/
theorem hasGradientAt_csObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (csObj A bObs)
      (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp x - WithLp.ofLp bObs))) x := by
  have hsub : HasFDerivAt (fun z ↦ matrixEuclCLM A z - bObs) (matrixEuclCLM A) x := by
    simpa [sub_zero] using (matrixEuclCLM A).hasFDerivAt.fun_sub (hasFDerivAt_const (𝕜 := ℝ) bObs x)
  rw [hasGradientAt_iff_hasFDerivAt, funext (csObj_eq_half_norm_sq A bObs)]
  convert hsub.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hvec : WithLp.ofLp (matrixEuclCLM A x - bObs) = A *ᵥ WithLp.ofLp x - WithLp.ofLp bObs := by
    ext i; rw [PiLp.sub_apply, matrixEuclCLM_apply]; rfl
  rw [inner_matrixEuclCLM_right A (matrixEuclCLM A x - bObs) v, hvec]; ring

/-- Gradient formula `∇ (csObj A bObs) x = Aᵀ (A x - bObs)` in `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_csObj {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (csObj A bObs) x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp x - WithLp.ofLp bObs)) :=
  (hasGradientAt_csObj A bObs x).gradient

/-- Normal-equation optimality characterization for the unconstrained quadratic `(NCSB)`
`x`-subproblem: for `0 < ρ`, `xBar` globally minimizes
`x ↦ splitAugLagrangian (csObj A bObs) ρ x yBar lamBar` on `Set.univ` if and only if
`(Aᵀ * A + ρ • 1) *ᵥ xBar = Aᵀ *ᵥ bObs + lamBar + ρ • yBar`. -/
theorem isMinOn_splitAugLagrangian_csObj_univ_iff {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar lamBar xBar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ splitAugLagrangian (csObj A bObs) ρ x yBar lamBar) Set.univ xBar ↔
      (Aᵀ * A + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp xBar =
        Aᵀ *ᵥ WithLp.ofLp bObs + WithLp.ofLp lamBar + ρ • WithLp.ofLp yBar := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ splitAugLagrangian (csObj A bObs) ρ x yBar lamBar
  have hg_grad : ∀ x, HasGradientAt g
      (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp x - WithLp.ofLp bObs)) -
        lamBar - ρ • (yBar - x)) x := fun x ↦ by
    have h := hasGradientAt_splitAugLagrangian_fst (ρ := ρ) (yBar := yBar) (lamBar := lamBar)
      (hasGradientAt_csObj A bObs x).differentiableAt
    rwa [gradient_csObj] at h
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_splitAugLagrangian_fst (convexOn_csObj A bObs) hρ.le yBar lamBar
  have hgrad_zero_iff : ∇ g xBar = 0 ↔
      (Aᵀ * A + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp xBar =
        Aᵀ *ᵥ WithLp.ofLp bObs + WithLp.ofLp lamBar + ρ • WithLp.ofLp yBar := by
    rw [(hg_grad xBar).gradient, PiLp.ext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    have hlhs : ((Aᵀ * A + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp xBar) i =
        (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp xBar)) i + ρ * xBar i := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsubA : (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp xBar - WithLp.ofLp bObs)) i =
        (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp xBar)) i - (Aᵀ *ᵥ WithLp.ofLp bObs) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hlhs, hsubA]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hgrad_zero_iff]
  constructor
  · intro hmin
    have h0 : ⟪∇ g xBar, ∇ g xBar⟫_ℝ ≤ 0 := by
      set d : EuclideanSpace ℝ (Fin n) := -∇ g xBar
      set h : ℝ → ℝ := fun t ↦ g (xBar + t • d)
      have hline :=
        (hg_grad xBar).hasFDerivAt.hasFDerivWithinAt (s := Set.univ).hasLineDerivWithinAt d
      have hh : HasDerivWithinAt h ⟪∇ g xBar, d⟫_ℝ (Ioi 0) 0 := by
        have hmono := HasDerivWithinAt.mono_of_mem_nhdsWithin (s := Ioi (0 : ℝ)) hline
          (Filter.Eventually.of_forall fun _ ↦ trivial)
        convert hmono using 1
        rw [(hg_grad xBar).gradient]; rfl
      have hslope : Tendsto (slope h 0) (𝓝[>] 0) (𝓝 ⟪∇ g xBar, d⟫_ℝ) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hh
      have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope h 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hle : g xBar ≤ h t := hmin (mem_univ _)
        simp only [slope_def_field, h, sub_zero, zero_smul, add_zero]
        exact div_nonneg (sub_nonneg.mpr hle) ht.le
      have hge : 0 ≤ ⟪∇ g xBar, d⟫_ℝ := ge_of_tendsto hslope hnonneg
      rw [inner_neg_right] at hge; linarith
    exact real_inner_self_nonpos.mp h0
  · intro hgrad0 x _
    change g xBar ≤ g x
    have htan := (strongConvexOn_zero.mpr hg_conv).add_add_le_of_hasFDerivWithinAt
      (mem_univ xBar) (mem_univ x) (hg_grad xBar).hasFDerivAt.hasFDerivWithinAt
    have hinner : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ WithLp.ofLp xBar - WithLp.ofLp bObs)) -
          lamBar - ρ • (yBar - xBar))) (x - xBar) = ⟪∇ g xBar, x - xBar⟫_ℝ := by
      rw [(hg_grad xBar).gradient]; rfl
    rw [hinner, hgrad0, inner_zero_left] at htan; linarith

/-- Existence and uniqueness of the unconstrained quadratic `(NCSB)` `x`-update minimizer for
`0 < ρ`. -/
theorem existsUnique_isMinOn_splitAugLagrangian_csObj_univ {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (bObs : EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) :
    ∃! xBar, IsMinOn (fun x ↦ splitAugLagrangian (csObj A bObs) ρ x yBar lamBar) Set.univ xBar := by
  have hex := existsUnique_isMinOn_splitAugLagrangian_fst isClosed_univ convex_univ ⟨0, mem_univ 0⟩
    (convexOn_csObj A bObs) (fun x ↦ (hasGradientAt_csObj A bObs x).differentiableAt) hρ yBar lamBar
  simpa only [mem_univ, true_and] using hex

/-- Mean squared signal-recovery error `(1 / n) * ‖sig - sigHat‖²` on `EuclideanSpace ℝ (Fin n)`,
instantiated via `Statistics.sampleMSE`. -/
def meanSqError {n : ℕ} (sig sigHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  PaperLib.Statistics.sampleMSE Finset.univ (WithLp.ofLp sig) (WithLp.ofLp sigHat)
lemma meanSqError_def {n : ℕ} (sig sigHat : EuclideanSpace ℝ (Fin n)) :
    meanSqError sig sigHat =
      PaperLib.Statistics.sampleMSE Finset.univ (WithLp.ofLp sig) (WithLp.ofLp sigHat) := rfl

/-- Explicit Euclidean norm evaluation of `meanSqError`:
`meanSqError sig sigHat = (1 / (n : ℝ)) * ‖sig - sigHat‖ ^ 2`. -/
theorem meanSqError_eq_one_div_mul_norm_sq {n : ℕ} (sig sigHat : EuclideanSpace ℝ (Fin n)) :
    meanSqError sig sigHat = (1 / (n : ℝ)) * ‖sig - sigHat‖ ^ 2 := by
  rw [meanSqError_def, PaperLib.Statistics.sampleMSE_apply, Finset.card_univ, Fintype.card_fin,
    EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]; ring

/-- Nonnegativity of the mean squared error `meanSqError sig sigHat`. -/
theorem meanSqError_nonneg {n : ℕ} (sig sigHat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ meanSqError sig sigHat :=
  PaperLib.Statistics.sampleMSE_nonneg Finset.univ (WithLp.ofLp sig) (WithLp.ofLp sigHat)

/-- For positive dimension `0 < n`, `meanSqError sig sigHat = 0` if and only if `sig = sigHat`. -/
theorem meanSqError_eq_zero_iff {n : ℕ} (hn : 0 < n) (sig sigHat : EuclideanSpace ℝ (Fin n)) :
    meanSqError sig sigHat = 0 ↔ sig = sigHat := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [meanSqError_def, PaperLib.Statistics.sampleMSE_eq_zero_iff hne]
  exact ⟨fun h ↦ by ext i; exact h i (Finset.mem_univ i), fun h i _ ↦ congr_arg (· i) h⟩

end CompressedSensingSubproblem

/-! ### 4. Concrete `Fin 3` Unsorted Benchmark Witness -/

section BenchmarkWitness

/-- Concrete `n = 3`, `K = 2` (`0 < K < 3`, `0 < a i < b i`) benchmark witness with genuinely
unsorted knapsack cost vector `v = ![0, -15, -4]`, verifying exact closed-form evaluation and
global optimality of `ilpGeneralSol` and `pyOptSol`. -/
theorem fin3_unsorted_pyOptSol_benchmark :
    let a : Fin 3 → ℝ := ![1, 1, 1]
    let b : Fin 3 → ℝ := ![3, 3, 3]
    let xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 4, 2]
    let lamBar : EuclideanSpace ℝ (Fin 3) := 0
    (∀ i : Fin 3, 0 < a i ∧ a i < b i) ∧
    ¬ Monotone (pyCostDiff a b (proxCenter 1 xBar lamBar)) ∧
    ilpGeneralSol 2 (pyCostDiff a b (proxCenter 1 xBar lamBar)) = ![0, 1, 1] ∧
    pyOptSol 1 a b 2 xBar lamBar = WithLp.toLp 2 ![0, 3, 2] ∧
    pyOptSol 1 a b 2 xBar lamBar ∈ semicontCardSet a b 2 ∧
    IsMinOn (fun y ↦ splitAugLagrangian (fun _ ↦ 0) 1 xBar y lamBar)
      (semicontCardSet a b 2) (pyOptSol 1 a b 2 xBar lamBar) := by
  set a : Fin 3 → ℝ := ![1, 1, 1]
  set b : Fin 3 → ℝ := ![3, 3, 3]
  set xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 4, 2]
  set lamBar : EuclideanSpace ℝ (Fin 3) := 0
  have hab_strict : ∀ i : Fin 3, 0 < a i ∧ a i < b i := by intro i; fin_cases i <;> simp [a, b]
  have hab : ∀ i : Fin 3, a i ≤ b i := fun i ↦ (hab_strict i).2.le
  set v := pyCostDiff a b (proxCenter 1 xBar lamBar)
  have hv_eval : ∀ (i : Fin 3) (c : ℝ),
      (if xBar i < a i then (a i - xBar i) ^ 2 else if xBar i ≤ b i then 0 else (b i - xBar i) ^ 2)
        - (xBar i) ^ 2 = c → v i = c := fun i c hc ↦ by
    change pyCostDiff a b (proxCenter 1 xBar lamBar) i = c
    rw [pyCostDiff_apply, boxBranchSq_apply, proxCenter_apply]
    simpa [lamBar] using hc
  have hv0 : v 0 = 0 := hv_eval 0 0 (by simp [a, b, xBar]; norm_num)
  have hv1 : v 1 = -15 := hv_eval 1 (-15) (by simp [a, b, xBar]; norm_num)
  have hv2 : v 2 = -4 := hv_eval 2 (-4) (by simp [a, b, xBar]; norm_num)
  have hnot_mono : ¬ Monotone v := fun hm ↦ by
    linarith [hm (by decide : (0 : Fin 3) ≤ 1)]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hsort : σ = Tuple.sort v := by
    rw [Tuple.eq_sort_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij hveq ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · change v (σ 0) ≤ v (σ 1); rw [hσ0, hσ1, hv1, hv2]; norm_num
      · change v (σ 0) ≤ v (σ 2); rw [hσ0, hσ2, hv1, hv0]; norm_num
      · exact absurd hij (by decide)
      · exact le_rfl
      · change v (σ 1) ≤ v (σ 2); rw [hσ1, hσ2, hv2, hv0]; norm_num
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · change v (σ 0) = v (σ 1) at hveq; rw [hσ0, hσ1, hv1, hv2] at hveq; norm_num at hveq
      · change v (σ 0) = v (σ 2) at hveq; rw [hσ0, hσ2, hv1, hv0] at hveq; norm_num at hveq
      · exact absurd hij (by decide)
      · exact le_rfl
      · change v (σ 1) = v (σ 2) at hveq; rw [hσ1, hσ2, hv2, hv0] at hveq; norm_num at hveq
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
  have hilp : ilpGeneralSol 2 v = ![0, 1, 1] := by
    ext i; rw [ilpGeneralSol_apply, ← hsort]
    have hsymm0 : σ.symm 0 = 2 := by decide
    have hsymm1 : σ.symm 1 = 0 := by decide
    have hsymm2 : σ.symm 2 = 1 := by decide
    fin_cases i
    · change ilpSortedSol 2 (v ∘ σ) (σ.symm 0) = (![0, 1, 1] : Fin 3 → ℝ) 0
      rw [hsymm0, ilpSortedSol_apply, Function.comp_apply, hσ2, hv0]; simp
    · change ilpSortedSol 2 (v ∘ σ) (σ.symm 1) = (![0, 1, 1] : Fin 3 → ℝ) 1
      rw [hsymm1, ilpSortedSol_apply, Function.comp_apply, hσ0, hv1]; simp
    · change ilpSortedSol 2 (v ∘ σ) (σ.symm 2) = (![0, 1, 1] : Fin 3 → ℝ) 2
      rw [hsymm2, ilpSortedSol_apply, Function.comp_apply, hσ1, hv2]; simp
  have hpy : pyOptSol 1 a b 2 xBar lamBar = WithLp.toLp 2 ![0, 3, 2] := by
    ext i; rw [pyOptSol_def, pyUpdateVec_apply]
    change ilpGeneralSol 2 v i *
      min (b i) (max (proxCenter 1 xBar lamBar i) (a i)) = (![0, 3, 2] : Fin 3 → ℝ) i
    rw [hilp, proxCenter_apply]
    fin_cases i <;> simp [a, b, xBar, lamBar] <;> norm_num
  exact ⟨hab_strict, hnot_mono, hilp, hpy,
    pyOptSol_mem_semicontCardSet 1 hab 2 xBar lamBar,
    isMinOn_splitAugLagrangian_pyOptSol (fun _ ↦ 0) zero_lt_one hab 2 xBar lamBar⟩

end BenchmarkWitness

end Papers.arxiv_1506_04588
