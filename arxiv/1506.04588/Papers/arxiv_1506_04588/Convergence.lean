module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanqin Bai, Renli Liang, and Zhouwang Yang, "Splitting and successively solving augmented
Lagrangian method for optimization with semicontinuous variables and cardinality constraint",
arXiv:1506.04588 (v1), https://arxiv.org/abs/1506.04588v1. Original paper copyright (c) 2015 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1506_04588.Stationarity
public import Papers.arxiv_1506_04588.Subproblems

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# SSAL Algorithm and Convergence Analysis

Formalization of the Splitting and Successively Solving Augmented Lagrangian (SSAL) iterative
algorithm and its global accumulation-point stationarity theory for optimization with
semicontinuous variables and a cardinality constraint (`arXiv:1506.04588v1`).

## Main declarations

- **SSAL iteration predicate and canonical rollout**: `Papers.arxiv_1506_04588.IsSSALRun`,
  `Papers.arxiv_1506_04588.IsSSALRun.mem_probFeasibleSet_of_eq`,
  `Papers.arxiv_1506_04588.IsSSALRun.stopping_feasible_of_norm_sub_sq_le`,
  `Papers.arxiv_1506_04588.ssalXStep`, `Papers.arxiv_1506_04588.ssalXStep_spec`,
  `Papers.arxiv_1506_04588.ssalXStep_eq_of_isMinOn`,
  `Papers.arxiv_1506_04588.ssalRollout`, `Papers.arxiv_1506_04588.isSSALRun_ssalRollout`.
- **Per-iteration subproblem optimality and multiplier existence**:
  `Papers.arxiv_1506_04588.IsKthStationaryMultiplier`,
  `Papers.arxiv_1506_04588.zero_mem_kth_xSubproblem_normalCone`,
  `Papers.arxiv_1506_04588.exists_kth_ySubproblem_multiplier`,
  `Papers.arxiv_1506_04588.exists_kth_stationaryMultiplier`.
- **Primal consensus, multiplier boundedness, and stationary accumulation**:
  `Papers.arxiv_1506_04588.eq_of_isSSALRun_of_subseq_tendsto`,
  `Papers.arxiv_1506_04588.mem_innerFrechetNormalCone_of_tendsto_of_convex`,
  `Papers.arxiv_1506_04588.exists_subseq_isBounded_kth_multipliers`,
  `Papers.arxiv_1506_04588.satisfiesStationaryCond_of_accumulation`,
  `Papers.arxiv_1506_04588.satisfiesStationaryCond_of_accumulation_pos`,
  `Papers.arxiv_1506_04588.exists_accumulation_of_isBounded_lamSeq`.
- **Non-degenerate intended-domain convergence benchmark**:
  `Papers.arxiv_1506_04588.ssalBenchmarkInitLam`,
  `Papers.arxiv_1506_04588.ssalBenchmarkLimitLam`,
  `Papers.arxiv_1506_04588.ssalConvergenceBenchmark_spec`.

## Source correspondence

Corresponds to Section 4 (Algorithm 1 and Subsection 4.3) of `arXiv:1506.04588v1`:
- Algorithm 1 and Equation (4.4): `IsSSALRun`, `IsSSALRun.mem_probFeasibleSet_of_eq`,
  `IsSSALRun.stopping_feasible_of_norm_sub_sq_le`, `ssalXStep`, `ssalXStep_spec`,
  `ssalXStep_eq_of_isMinOn`, `ssalRollout`, `isSSALRun_ssalRollout`.
- Lemma 4.4 and Equations (4.6)–(4.12): `IsKthStationaryMultiplier`,
  `zero_mem_kth_xSubproblem_normalCone`, `exists_kth_ySubproblem_multiplier`,
  `exists_kth_stationaryMultiplier`.
- Lemma 4.5 and Equations (4.13)–(4.19): `eq_of_isSSALRun_of_subseq_tendsto`,
  `mem_innerFrechetNormalCone_of_tendsto_of_convex`, `exists_subseq_isBounded_kth_multipliers`.
- Theorem 4.3 and Equation (4.5): `satisfiesStationaryCond_of_accumulation`,
  `satisfiesStationaryCond_of_accumulation_pos`, `exists_accumulation_of_isBounded_lamSeq`,
  `ssalConvergenceBenchmark_spec`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1506_04588

open Set Filter
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace Gradient Pointwise

/-! ### 1. SSAL Iteration Predicate and Canonical Rollout -/

section SSALAlgorithm
variable {n : ℕ}

/-- Trajectory predicate for the Splitting and Successively Solving Augmented Lagrangian (SSAL)
method with penalty parameter `ρ > 0` and dual step-size `ω`: starting from `y⁰ ∈ Y` and an
optimal solution `x⁰ ∈ X` of `(P_x)` at `(y⁰, λ⁰)`, each iteration updates `y^{k+1} ∈ Y` minimizing
`L_ρ(x^k, ·, λ^k)` on `Y`, `x^{k+1} ∈ X` minimizing `L_ρ(·, y^{k+1}, λ^k)` on `X`, and
`λ^{k+1} = λ^k + (ω * ρ) • (y^{k+1} - x^{k+1})`. -/
def IsSSALRun (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (a b : Fin n → ℝ) (K : ℕ) (ρ ω : ℝ) (xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < ρ ∧ ySeq 0 ∈ semicontCardSet a b K ∧
    (xSeq 0 ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq 0) (lamSeq 0)) X (xSeq 0)) ∧
    ∀ k : ℕ, (ySeq (k + 1) ∈ semicontCardSet a b K ∧
        IsMinOn (fun y ↦ splitAugLagrangian f ρ (xSeq k) y (lamSeq k))
          (semicontCardSet a b K) (ySeq (k + 1))) ∧
      (xSeq (k + 1) ∈ X ∧
        IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq (k + 1)) (lamSeq k)) X (xSeq (k + 1))) ∧
      lamSeq (k + 1) = lamSeq k + (ω * ρ) • (ySeq (k + 1) - xSeq (k + 1))

lemma isSSALRun_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (a b : Fin n → ℝ) (K : ℕ) (ρ ω : ℝ) (xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq = (0 < ρ ∧ ySeq 0 ∈ semicontCardSet a b K ∧
      (xSeq 0 ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq 0) (lamSeq 0)) X (xSeq 0)) ∧
      ∀ k : ℕ, (ySeq (k + 1) ∈ semicontCardSet a b K ∧
          IsMinOn (fun y ↦ splitAugLagrangian f ρ (xSeq k) y (lamSeq k))
            (semicontCardSet a b K) (ySeq (k + 1))) ∧
        (xSeq (k + 1) ∈ X ∧
          IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq (k + 1)) (lamSeq k)) X (xSeq (k + 1))) ∧
        lamSeq (k + 1) = lamSeq k + (ω * ρ) • (ySeq (k + 1) - xSeq (k + 1))) := rfl

@[simp, grind =] lemma isSSALRun_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {K : ℕ} {ρ ω : ℝ}
    {xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq ↔ 0 < ρ ∧ ySeq 0 ∈ semicontCardSet a b K ∧
      (xSeq 0 ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq 0) (lamSeq 0)) X (xSeq 0)) ∧
      ∀ k : ℕ, (ySeq (k + 1) ∈ semicontCardSet a b K ∧
          IsMinOn (fun y ↦ splitAugLagrangian f ρ (xSeq k) y (lamSeq k))
            (semicontCardSet a b K) (ySeq (k + 1))) ∧
        (xSeq (k + 1) ∈ X ∧
          IsMinOn (fun x ↦ splitAugLagrangian f ρ x (ySeq (k + 1)) (lamSeq k)) X (xSeq (k + 1))) ∧
        lamSeq (k + 1) = lamSeq k + (ω * ρ) • (ySeq (k + 1) - xSeq (k + 1)) := Iff.rfl

section RunProjections
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {a b : Fin n → ℝ} {K : ℕ} {ρ ω : ℝ} {xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)}

private lemma IsSSALRun.rho_pos (h : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) : 0 < ρ := h.1
private lemma IsSSALRun.xSeq_mem (h : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (k : ℕ) :
    xSeq k ∈ X := by cases k <;> [exact h.2.2.1.1; exact (h.2.2.2 _).2.1.1]
private lemma IsSSALRun.ySeq_mem (h : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (k : ℕ) :
    ySeq k ∈ semicontCardSet a b K := by cases k <;> [exact h.2.1; exact (h.2.2.2 _).1.1]

/-- At any SSAL iterate where `ySeq k = xSeq k`, `xSeq k ∈ probFeasibleSet X a b K`. -/
theorem IsSSALRun.mem_probFeasibleSet_of_eq (h : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq)
    {k : ℕ} (heq : ySeq k = xSeq k) : xSeq k ∈ probFeasibleSet X a b K :=
  mem_probFeasibleSet_iff.mpr ⟨h.xSeq_mem k, heq ▸ h.ySeq_mem k⟩

/-- Stopping-rule feasibility for `while ‖x^k - y^k‖^2 > ε`: whenever `‖xSeq k - ySeq k‖ ^ 2 ≤ ε`,
`xSeq k ∈ X`, `ySeq k ∈ semicontCardSet a b K`, and for `ε ≤ 0` exact primal consensus
`ySeq k = xSeq k` and `xSeq k ∈ probFeasibleSet X a b K` hold. -/
theorem IsSSALRun.stopping_feasible_of_norm_sub_sq_le
    (h : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) {k : ℕ} {ε : ℝ}
    (htol : ‖xSeq k - ySeq k‖ ^ 2 ≤ ε) :
    xSeq k ∈ X ∧ ySeq k ∈ semicontCardSet a b K ∧ ‖xSeq k - ySeq k‖ ^ 2 ≤ ε ∧
      (ε ≤ 0 → ySeq k = xSeq k ∧ xSeq k ∈ probFeasibleSet X a b K) := by
  refine ⟨h.xSeq_mem k, h.ySeq_mem k, htol, fun hε ↦ ?_⟩
  have heq : ySeq k = xSeq k := (sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (htol.trans hε) (sq_nonneg _))))).symm
  exact ⟨heq, h.mem_probFeasibleSet_of_eq heq⟩

end RunProjections

/-- Canonical `x`-subproblem update operator selecting a global minimizer of
`x ↦ splitAugLagrangian f ρ x yBar lamBar` over `X` when one exists, and `0` otherwise. -/
def ssalXStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ) (yBar lamBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ xBar, xBar ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X xBar)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma ssalXStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ) (yBar lamBar : EuclideanSpace ℝ (Fin n)) : ssalXStep f X ρ yBar lamBar =
      @dite _ (∃ xBar, xBar ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X xBar)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- When `X` is nonempty, closed, and convex, `f` is convex and differentiable on `ℝⁿ`, and
`0 < ρ`, `ssalXStep f X ρ yBar lamBar` belongs to `X` and globally minimizes
`x ↦ splitAugLagrangian f ρ x yBar lamBar` on `X`. -/
theorem ssalXStep_spec {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℝ} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_ne : X.Nonempty)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hρ : 0 < ρ)
    (yBar lamBar : EuclideanSpace ℝ (Fin n)) : ssalXStep f X ρ yBar lamBar ∈ X ∧
      IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X (ssalXStep f X ρ yBar lamBar) := by
  obtain ⟨xBar, hxBar, -⟩ := existsUnique_isMinOn_splitAugLagrangian_fst hX_closed hX_conv hX_ne
    hf_conv hf_diff hρ yBar lamBar
  have hex : ∃ z, z ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X z :=
    ⟨xBar, hxBar⟩
  rw [ssalXStep_def, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Uniqueness characterization of `ssalXStep`: when `f` is convex on `X` and `0 < ρ`, any
`xBar ∈ X` minimizing `x ↦ splitAugLagrangian f ρ x yBar lamBar` on `X` coincides with
`ssalXStep f X ρ yBar lamBar`. -/
theorem ssalXStep_eq_of_isMinOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hf_conv : ConvexOn ℝ X f) (hρ : 0 < ρ)
    {yBar lamBar xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ X)
    (hmin : IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X xBar) :
    ssalXStep f X ρ yBar lamBar = xBar := by
  have hex : ∃ z, z ∈ X ∧ IsMinOn (fun x ↦ splitAugLagrangian f ρ x yBar lamBar) X z :=
    ⟨xBar, hxBar, hmin⟩
  rw [ssalXStep_def, dite_eq_left hex]; rcases Classical.choose_spec hex with ⟨hzX, hzMin⟩
  set z := Classical.choose hex; by_contra hne
  have hstrict := strictConvexOn_splitAugLagrangian_fst hf_conv hρ yBar lamBar
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hstrict.2 hzX hxBar hne hhalf hhalf hsum; simp only [smul_eq_mul] at hlt
  have h1 : splitAugLagrangian f ρ xBar yBar lamBar ≤ splitAugLagrangian f ρ
      ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • xBar) yBar lamBar :=
    hmin (hstrict.1 hzX hxBar hhalf.le hhalf.le hsum)
  have h2 : splitAugLagrangian f ρ xBar yBar lamBar ≤ splitAugLagrangian f ρ z yBar lamBar :=
    hmin hzX
  have h3 : splitAugLagrangian f ρ z yBar lamBar ≤ splitAugLagrangian f ρ xBar yBar lamBar :=
    hzMin hxBar
  linarith

/-- Canonical SSAL primal-dual rollout `(x^k, y^k, λ^k)` initialized from `y₀` and `λ₀` using
the closed-form `y`-update `pyOptSol` and convex `x`-update `ssalXStep`. -/
def ssalRollout (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (a b : Fin n → ℝ) (K : ℕ) (ρ ω : ℝ) (y₀ lam₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (ssalXStep f X ρ y₀ lam₀, y₀, lam₀)
  | k + 1 =>
    let p := ssalRollout f X a b K ρ ω y₀ lam₀ k
    let yNext := pyOptSol ρ a b K p.1 p.2.2; let xNext := ssalXStep f X ρ yNext p.2.2
    (xNext, yNext, p.2.2 + (ω * ρ) • (yNext - xNext))

@[simp, grind =] lemma ssalRollout_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) (ρ ω : ℝ)
    (y₀ lam₀ : EuclideanSpace ℝ (Fin n)) :
    ssalRollout f X a b K ρ ω y₀ lam₀ 0 = (ssalXStep f X ρ y₀ lam₀, y₀, lam₀) := rfl

@[simp, grind =] lemma ssalRollout_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (K : ℕ) (ρ ω : ℝ)
    (y₀ lam₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ssalRollout f X a b K ρ ω y₀ lam₀ (k + 1) =
      let p := ssalRollout f X a b K ρ ω y₀ lam₀ k
      let yNext := pyOptSol ρ a b K p.1 p.2.2; let xNext := ssalXStep f X ρ yNext p.2.2
      (xNext, yNext, p.2.2 + (ω * ρ) • (yNext - xNext)) := rfl

/-- Well-posedness of the canonical SSAL rollout: when `X` is nonempty, closed, and convex, `f` is
convex and differentiable on `ℝⁿ`, `0 < ρ`, `∀ i, a i ≤ b i`, and `y₀ ∈ semicontCardSet a b K`,
`ssalRollout` generates a valid infinite trajectory satisfying `IsSSALRun`. -/
theorem isSSALRun_ssalRollout {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {K : ℕ} {ρ : ℝ} (ω : ℝ)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_ne : X.Nonempty)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hρ : 0 < ρ)
    (hab : ∀ i, a i ≤ b i) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ semicontCardSet a b K)
    (lam₀ : EuclideanSpace ℝ (Fin n)) :
    let traj := ssalRollout f X a b K ρ ω y₀ lam₀
    IsSSALRun f X a b K ρ ω (fun k ↦ (traj k).1) (fun k ↦ (traj k).2.1) (fun k ↦ (traj k).2.2) := by
  refine ⟨hρ, hy₀, ssalXStep_spec hX_closed hX_conv hX_ne hf_conv hf_diff hρ y₀ lam₀, fun k ↦ ?_⟩
  simp only [ssalRollout_succ]; set p := ssalRollout f X a b K ρ ω y₀ lam₀ k
  exact ⟨⟨pyOptSol_mem_semicontCardSet ρ hab K p.1 p.2.2,
      isMinOn_splitAugLagrangian_pyOptSol f hρ hab K p.1 p.2.2⟩,
    ssalXStep_spec hX_closed hX_conv hX_ne hf_conv hf_diff hρ (pyOptSol ρ a b K p.1 p.2.2) p.2.2,
    trivial⟩

end SSALAlgorithm

/-! ### 2. Subproblem Optimality and Per-Iteration Stationary Multipliers -/

section KthStationaryMultipliers
variable {n : ℕ}

/-- Approximate `k`-th iteration stationary multiplier system associating multipliers `(ν, η, κ)`
with consecutive SSAL iterates `(xPrev, xNext, yNext)` and penalty parameter `ρ`. -/
def IsKthStationaryMultiplier (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (ρ : ℝ)
    (xPrev xNext yNext ν η κ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n)) ∈ (∇ f xNext + ν - η + κ + ρ • (xNext - xPrev)) +ᵥ
      VariationalAnalysis.innerFrechetNormalCone X xNext ∧
    (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (yNext i - b i) = 0) ∧
    (∀ i, η i * (yNext i - a i) = 0) ∧ ∀ j ∈ supportFinset yNext, κ j = 0

lemma isKthStationaryMultiplier_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (a b : Fin n → ℝ) (ρ : ℝ)
    (xPrev xNext yNext ν η κ : EuclideanSpace ℝ (Fin n)) :
    IsKthStationaryMultiplier f X a b ρ xPrev xNext yNext ν η κ =
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ (∇ f xNext + ν - η + κ + ρ • (xNext - xPrev)) +ᵥ
          VariationalAnalysis.innerFrechetNormalCone X xNext ∧
        (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (yNext i - b i) = 0) ∧
        (∀ i, η i * (yNext i - a i) = 0) ∧ ∀ j ∈ supportFinset yNext, κ j = 0) := rfl

@[simp, grind =] lemma isKthStationaryMultiplier_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {ρ : ℝ}
    {xPrev xNext yNext ν η κ : EuclideanSpace ℝ (Fin n)} :
    IsKthStationaryMultiplier f X a b ρ xPrev xNext yNext ν η κ ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ (∇ f xNext + ν - η + κ + ρ • (xNext - xPrev)) +ᵥ
          VariationalAnalysis.innerFrechetNormalCone X xNext ∧
        (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, ν i * (yNext i - b i) = 0) ∧
        (∀ i, η i * (yNext i - a i) = 0) ∧ ∀ j ∈ supportFinset yNext, κ j = 0 := Iff.rfl

/-- First-order normal-cone optimality inclusion for the `x`-update step of an SSAL trajectory: if
`f` is differentiable at `xSeq (k + 1)`, then `0` belongs to
`(∇ f (xSeq (k + 1)) - lamSeq k - ρ • (ySeq (k + 1) - xSeq (k + 1))) +ᵥ N_X(xSeq (k + 1))`. -/
theorem zero_mem_kth_xSubproblem_normalCone {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {K : ℕ} {ρ ω : ℝ}
    {xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (k : ℕ)
    (hf : DifferentiableAt ℝ f (xSeq (k + 1))) : (0 : EuclideanSpace ℝ (Fin n)) ∈
      (∇ f (xSeq (k + 1)) - lamSeq k - ρ • (ySeq (k + 1) - xSeq (k + 1))) +ᵥ
        VariationalAnalysis.innerFrechetNormalCone X (xSeq (k + 1)) := by
  rcases (hrun.2.2.2 k).2.1 with ⟨hxX, hmin⟩
  set g := ∇ f (xSeq (k + 1)) - lamSeq k - ρ • (ySeq (k + 1) - xSeq (k + 1))
  have hgrad := (hasGradientAt_splitAugLagrangian_fst (ρ := ρ) (yBar := ySeq (k + 1))
    (lamBar := lamSeq k) hf).hasFDerivAt
  have hdual : innerSL ℝ (-g) = -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g) := by
    ext v; simp
  rw [zero_mem_vadd_innerFrechetNormalCone_iff, VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    hdual]
  exact VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    hxX hmin.isLocalMinOn hgrad

private lemma sq_sub_min_on_Icc_of_isMinOn_sqCoordDist {a b : Fin n → ℝ} {K : ℕ}
    {w yBar : EuclideanSpace ℝ (Fin n)} (hy : yBar ∈ semicontCardSet a b K)
    (hmin : IsMinOn (sqCoordDist w) (semicontCardSet a b K) yBar) {i : Fin n}
    (hi : i ∈ supportFinset yBar) {t : ℝ} (ht : t ∈ Set.Icc (a i) (b i)) :
    (yBar i - w i) ^ 2 ≤ (t - w i) ^ 2 := by
  classical
  let y' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (WithLp.ofLp yBar) i t)
  have hy'_apply : ∀ j : Fin n, y' j = if j = i then t else yBar j := fun j ↦ by
    simp [y', Function.update_apply]
  have hsupp_sub : supportFinset y' ⊆ supportFinset yBar := fun j hj ↦ by
    have hj_ne := mem_supportFinset_iff.mp hj; rw [hy'_apply] at hj_ne
    by_cases hji : j = i
    · exact hji ▸ hi
    · rw [ite_eq_right hji] at hj_ne; exact mem_supportFinset_iff.mpr hj_ne
  have hy'_mem : y' ∈ semicontCardSet a b K := by
    rcases mem_semicontCardSet_iff.mp hy with ⟨hcard, hsemi⟩
    rw [mem_semicontCardSet_iff, l0Norm_eq_card_supportFinset]
    refine ⟨(Finset.card_le_card hsupp_sub).trans hcard, fun j ↦ ?_⟩
    rw [hy'_apply]; split_ifs with hji
    · exact hji ▸ mem_semicontInterval_of_mem_Icc ht
    · exact hsemi j
  have hle : sqCoordDist w yBar ≤ sqCoordDist w y' := hmin hy'_mem
  rw [sqCoordDist_def, sqCoordDist_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (yBar j - w j) ^ 2) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (y' j - w j) ^ 2) (Finset.mem_univ i)] at hle
  have herase : ∑ j ∈ Finset.univ.erase i, (y' j - w j) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, (yBar j - w j) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hy'_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [herase, hy'_apply, ite_eq_left rfl] at hle; linarith

/-- Explicit KKT multiplier system for the separable `y`-update subproblem `(P_y)`: for `0 < ρ` and
any global minimizer `yBar ∈ semicontCardSet a b K` of `y ↦ splitAugLagrangian f ρ xBar y lamBar`
over `semicontCardSet a b K`, there exist `(ν, η, κ)` satisfying
`ρ • (yBar - xBar) + lamBar + ν - η + κ = 0`, nonnegativity, bound complementarity, and
`κ j = 0` on `supportFinset yBar`. -/
theorem exists_kth_ySubproblem_multiplier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : Fin n → ℝ} {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {xBar yBar lamBar : EuclideanSpace ℝ (Fin n)} (hy : yBar ∈ semicontCardSet a b K)
    (hmin : IsMinOn (fun y ↦ splitAugLagrangian f ρ xBar y lamBar) (semicontCardSet a b K) yBar) :
    ∃ ν η κ : EuclideanSpace ℝ (Fin n),
      ρ • (yBar - xBar) + lamBar + ν - η + κ = 0 ∧ (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ η i) ∧
      (∀ i, ν i * (yBar i - b i) = 0) ∧ (∀ i, η i * (yBar i - a i) = 0) ∧
      ∀ j ∈ supportFinset yBar, κ j = 0 := by
  classical
  have hmin_sq :=
    (isMinOn_splitAugLagrangian_snd_iff_sqCoordDist f hρ xBar lamBar a b K yBar).mp hmin
  set w := proxCenter ρ xBar lamBar
  set g : EuclideanSpace ℝ (Fin n) := ρ • (yBar - xBar) + lamBar
  have hg_eq : ∀ i, g i = ρ * (yBar i - w i) := fun i ↦ by
    simp only [g, w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, proxCenter_apply, smul_eq_mul]
    field_simp [hρ.ne']; ring
  let ν : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if i ∈ supportFinset yBar then (if g i ≤ 0 then -g i else 0) else 0
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if i ∈ supportFinset yBar then (if g i ≤ 0 then 0 else g i) else 0
  let κ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if i ∈ supportFinset yBar then 0 else -g i
  refine ⟨ν, η, κ, ?_, fun i ↦ by simp only [ν]; split_ifs <;> linarith,
    fun i ↦ by simp only [η]; split_ifs <;> linarith, fun i ↦ ?_, fun i ↦ ?_,
    fun j hj ↦ by simp [κ, hj]⟩
  · ext i; simp only [ν, η, κ, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply]
    by_cases hi : i ∈ supportFinset yBar <;> by_cases hgi : g i ≤ 0 <;> simp [hi, hgi]
  · simp only [ν]; split_ifs with hi hgi
    · rcases eq_or_lt_of_le hgi with hg0 | hglt
      · simp [hg0]
      · have hy_box := mem_Icc_of_mem_semicontInterval_of_ne_zero
          ((mem_semicontCardSet_iff.mp hy).2 i) (mem_supportFinset_iff.mp hi)
        have hyw : yBar i < w i := by
          rw [hg_eq i] at hglt; linarith [neg_of_mul_neg_right hglt hρ.le]
        have hyb : yBar i = b i := le_antisymm hy_box.2 (le_of_not_gt fun hlt ↦ by
          have hsq := sq_sub_min_on_Icc_of_isMinOn_sqCoordDist hy hmin_sq hi
            ⟨hy_box.1.trans (le_min hlt.le hyw.le), min_le_left _ _⟩
          nlinarith [lt_min hlt hyw, min_le_right (b i) (w i)])
        rw [hyb, sub_self, mul_zero]
    · exact zero_mul _
    · exact zero_mul _
  · simp only [η]; split_ifs with hi hgi
    · exact zero_mul _
    · push Not at hgi
      have hy_box := mem_Icc_of_mem_semicontInterval_of_ne_zero
        ((mem_semicontCardSet_iff.mp hy).2 i) (mem_supportFinset_iff.mp hi)
      have hwy : w i < yBar i := by rw [hg_eq i] at hgi; linarith [pos_of_mul_pos_right hgi hρ.le]
      have hya : yBar i = a i := le_antisymm (le_of_not_gt fun hlt ↦ by
        have hsq := sq_sub_min_on_Icc_of_isMinOn_sqCoordDist hy hmin_sq hi
          ⟨le_max_left _ _, (max_lt hlt hwy).le.trans hy_box.2⟩
        nlinarith [max_lt hlt hwy, le_max_right (a i) (w i)]) hy_box.1
      rw [hya, sub_self, mul_zero]
    · exact zero_mul _

/-- Existence of `k`-th iteration stationary multipliers: for every step `k` of an `IsSSALRun`
trajectory at which `f` is differentiable at `xSeq (k + 1)`, there exist `(ν, η, κ)` satisfying
`IsKthStationaryMultiplier f X a b ρ (xSeq k) (xSeq (k + 1)) (ySeq (k + 1)) ν η κ`. -/
theorem exists_kth_stationaryMultiplier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {K : ℕ} {ρ ω : ℝ}
    {xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (k : ℕ)
    (hf : DifferentiableAt ℝ f (xSeq (k + 1))) : ∃ ν η κ : EuclideanSpace ℝ (Fin n),
      IsKthStationaryMultiplier f X a b ρ (xSeq k) (xSeq (k + 1)) (ySeq (k + 1)) ν η κ := by
  obtain ⟨ν, η, κ, hrob_y, hν_pos, hη_pos, hν_comp, hη_comp, hκ_zero⟩ :=
    exists_kth_ySubproblem_multiplier hrun.rho_pos (hrun.2.2.2 k).1.1 (hrun.2.2.2 k).1.2
  have hx_norm := zero_mem_kth_xSubproblem_normalCone hrun k hf
  have hvec_eq : ∇ f (xSeq (k + 1)) - lamSeq k - ρ • (ySeq (k + 1) - xSeq (k + 1)) =
      ∇ f (xSeq (k + 1)) + ν - η + κ + ρ • (xSeq (k + 1) - xSeq k) := by
    ext i; have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hrob_y
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hi ⊢; linarith
  exact ⟨ν, η, κ, hvec_eq ▸ hx_norm, hν_pos, hη_pos, hν_comp, hη_comp, hκ_zero⟩

end KthStationaryMultipliers

/-! ### 3. Primal Consensus, Multiplier Boundedness, and Stationary Accumulation -/

section ConvergenceTheory
variable {n : ℕ}

/-- Outer semicontinuity (graph closedness) of `VariationalAnalysis.innerFrechetNormalCone X` on a
convex set `X`: if `v j ∈ innerFrechetNormalCone X (u j)`, `u j → xHat ∈ X`, and `v j → vHat`, then
`vHat ∈ innerFrechetNormalCone X xHat`. -/
theorem mem_innerFrechetNormalCone_of_tendsto_of_convex {X : Set (EuclideanSpace ℝ (Fin n))}
    {u v : ℕ → EuclideanSpace ℝ (Fin n)} {xHat vHat : EuclideanSpace ℝ (Fin n)}
    (hX : Convex ℝ X) (hxHat : xHat ∈ X)
    (hv : ∀ j, v j ∈ VariationalAnalysis.innerFrechetNormalCone X (u j))
    (hu_lim : Tendsto u atTop (𝓝 xHat)) (hv_lim : Tendsto v atTop (𝓝 vHat)) :
    vHat ∈ VariationalAnalysis.innerFrechetNormalCone X xHat := by
  have hlim : vHat ∈ VariationalAnalysis.innerLimitingNormalCone X xHat :=
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.mpr
      ⟨u, v, fun j ↦ (VariationalAnalysis.mem_innerFrechetNormalCone_iff.mp (hv j)).1,
        hu_lim, hv_lim, hv⟩
  rwa [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hX hxHat,
    ← VariationalAnalysis.mem_innerFrechetNormalCone_iff] at hlim

private lemma continuous_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (∇ f) := by
  have heq : ∇ f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ f :=
    funext fun x ↦ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_eq.mpr
      toDual_gradient.symm).symm
  rw [heq]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma scaled_kth_multiplier_limit {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {a b : Fin n → ℝ} {ρ : ℝ}
    {xSeq ySeq νSeq ηSeq κSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hX_conv : Convex ℝ X) (hf : ContDiff ℝ 1 f)
    {xHat νLim ηLim κLim : EuclideanSpace ℝ (Fin n)} (hxHat_X : xHat ∈ X)
    {θ : ℕ → ℕ} (hx_succ : Tendsto (fun m ↦ xSeq (θ m + 1)) atTop (𝓝 xHat))
    (hy_succ : Tendsto (fun m ↦ ySeq (θ m + 1)) atTop (𝓝 xHat))
    (hdx_zero : Tendsto (fun m ↦ xSeq (θ m + 1) - xSeq (θ m)) atTop (𝓝 0))
    {c : ℕ → ℝ} {cHat : ℝ} (hc_nonneg : ∀ m, 0 ≤ c m) (hc_lim : Tendsto c atTop (𝓝 cHat))
    (hμ_lim : Tendsto (fun m ↦ (c m • νSeq (θ m), c m • ηSeq (θ m), c m • κSeq (θ m)))
      atTop (𝓝 (νLim, ηLim, κLim)))
    (hmult : ∀ k, IsKthStationaryMultiplier f X a b ρ
      (xSeq k) (xSeq (k + 1)) (ySeq (k + 1)) (νSeq k) (ηSeq k) (κSeq k)) :
    -(cHat • ∇ f xHat + νLim - ηLim + κLim) ∈ VariationalAnalysis.innerFrechetNormalCone X xHat ∧
      (∀ i, 0 ≤ νLim i) ∧ (∀ i, 0 ≤ ηLim i) ∧ (∀ i, νLim i * (xHat i - b i) = 0) ∧
      (∀ i, ηLim i * (-a i + xHat i) = 0) ∧ ∀ j ∈ supportFinset xHat, κLim j = 0 := by
  have hν_lim := (continuous_fst.tendsto _).comp hμ_lim
  have hη_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hμ_lim
  have hκ_lim := ((continuous_snd.comp continuous_snd).tendsto _).comp hμ_lim
  have hgrad_lim := hc_lim.smul (((continuous_gradient_of_contDiff hf).tendsto xHat).comp hx_succ)
  have hpen_lim : Tendsto (fun m ↦ c m • (ρ • (xSeq (θ m + 1) - xSeq (θ m)))) atTop (𝓝 0) := by
    simpa using hc_lim.smul (hdx_zero.const_smul ρ)
  let vSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    -(c m • ∇ f (xSeq (θ m + 1)) + c m • νSeq (θ m) - c m • ηSeq (θ m) + c m • κSeq (θ m) +
      c m • (ρ • (xSeq (θ m + 1) - xSeq (θ m))))
  have hvSeq_mem : ∀ m, vSeq m ∈ VariationalAnalysis.innerFrechetNormalCone X (xSeq (θ m + 1)) :=
    fun m ↦ by
      have hk := zero_mem_vadd_innerFrechetNormalCone_iff.mp (hmult (θ m)).1
      convert VariationalAnalysis.smul_mem_innerFrechetNormalCone (hc_nonneg m) hk using 1
      simp only [vSeq, smul_neg, smul_add, smul_sub]
  have hvSeq_lim : Tendsto vSeq atTop (𝓝 (-(cHat • ∇ f xHat + νLim - ηLim + κLim))) := by
    simpa [vSeq] using ((((hgrad_lim.add hν_lim).sub hη_lim).add hκ_lim).add hpen_lim).neg
  have hcoord : ∀ i : Fin n, Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  refine ⟨mem_innerFrechetNormalCone_of_tendsto_of_convex hX_conv hxHat_X hvSeq_mem hx_succ
    hvSeq_lim, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · exact ge_of_tendsto (((hcoord i).tendsto νLim).comp hν_lim) <|
      Eventually.of_forall fun m ↦ mul_nonneg (hc_nonneg m) ((hmult (θ m)).2.1 i)
  · exact ge_of_tendsto (((hcoord i).tendsto ηLim).comp hη_lim) <|
      Eventually.of_forall fun m ↦ mul_nonneg (hc_nonneg m) ((hmult (θ m)).2.2.1 i)
  · exact tendsto_nhds_unique ((((hcoord i).tendsto νLim).comp hν_lim).mul
      ((((hcoord i).tendsto xHat).comp hy_succ).sub tendsto_const_nhds))
      (tendsto_const_nhds.congr fun m ↦ by
        change 0 = (c m * νSeq (θ m) i) * (ySeq (θ m + 1) i - b i)
        rw [mul_assoc, (hmult (θ m)).2.2.2.1 i, mul_zero])
  · have heq0 : ηLim i * (xHat i - a i) = 0 := tendsto_nhds_unique
      ((((hcoord i).tendsto ηLim).comp hη_lim).mul
        ((((hcoord i).tendsto xHat).comp hy_succ).sub tendsto_const_nhds))
      (tendsto_const_nhds.congr fun m ↦ by
        change 0 = (c m * ηSeq (θ m) i) * (ySeq (θ m + 1) i - a i)
        rw [mul_assoc, (hmult (θ m)).2.2.2.2.1 i, mul_zero])
    linarith
  · have hev_zero : ∀ᶠ m in atTop, (c m • κSeq (θ m)) j = 0 := by
      filter_upwards [eventually_supportFinset_subset_of_tendsto hy_succ] with m hm
      simp only [PiLp.smul_apply, smul_eq_mul, (hmult (θ m)).2.2.2.2.2 j (hm hj), mul_zero]
    exact tendsto_nhds_unique (((hcoord j).tendsto κLim).comp hκ_lim)
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ hm ↦ hm.symm))

private lemma exists_diverging_of_not_isBounded
    {E : Type*} [SeminormedAddCommGroup E] {μ : ℕ → E × E × E}
    (hunbdd : ¬ Bornology.IsBounded (Set.range μ)) :
    ∃ α : ℕ → ℕ, Tendsto α atTop atTop ∧
      (∀ m, 0 < ‖(μ (α m)).1‖ + ‖(μ (α m)).2.1‖ + ‖(μ (α m)).2.2‖) ∧
      Tendsto (fun m ↦ (‖(μ (α m)).1‖ + ‖(μ (α m)).2.1‖ + ‖(μ (α m)).2.2‖)⁻¹) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun j ↦ ‖(μ j).1‖ + ‖(μ j).2.1‖ + ‖(μ j).2.2‖
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ by dsimp [s]; positivity
  have hforall_ge : ∀ (M : ℝ) (N : ℕ), ∃ j ≥ N, M < s j := fun M N ↦ by
    let B : ℝ := max M (∑ i ∈ Finset.range N, s i)
    have ⟨j, hj⟩ : ∃ j, B < s j := by
      by_contra hle; push Not at hle
      refine hunbdd (Metric.isBounded_closedBall (x := (0 : E × E × E)) (r := B).subset ?_)
      rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
      refine (max_le ?_ (max_le ?_ ?_)).trans (hle j) <;> dsimp [s] <;>
        linarith [norm_nonneg (μ j).1, norm_nonneg (μ j).2.1, norm_nonneg (μ j).2.2]
    refine ⟨j, le_of_not_gt fun hjN ↦ ?_, (le_max_left _ _).trans_lt hj⟩
    linarith [Finset.single_le_sum (fun i _ ↦ hs_nonneg i) (Finset.mem_range.mpr hjN),
      le_max_right M (∑ i ∈ Finset.range N, s i)]
  choose α hα_ge hα_gt using fun m : ℕ ↦ hforall_ge ((m : ℝ) + 1) m
  have hs_pos : ∀ m, 0 < s (α m) := fun m ↦ (by positivity : (0 : ℝ) < (m : ℝ) + 1).trans (hα_gt m)
  exact ⟨α, tendsto_atTop_mono hα_ge tendsto_id, hs_pos,
    squeeze_zero (fun m ↦ inv_nonneg.mpr (hs_pos m).le)
      (fun m ↦ by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (hα_gt m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

section TrajectoryConvergence
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {a b : Fin n → ℝ} {K : ℕ} {ρ ω : ℝ} {xSeq ySeq lamSeq : ℕ → EuclideanSpace ℝ (Fin n)}

/-- Primal consensus and feasibility at subsequential limits of SSAL: if `ω ≠ 0`, `X` is closed,
`(xSeq (φ j), ySeq (φ j), lamSeq (φ j)) → (xHat, yHat, lamHat)` along `StrictMono φ`, and the
consecutive iterate differences `(x^{k+1} - x^k, y^{k+1} - y^k, λ^{k+1} - λ^k)` converge to `0`,
then `xHat = yHat`, `xHat ∈ probFeasibleSet X a b K`, `xSeq (φ j + 1) → xHat`, and
`ySeq (φ j + 1) → yHat`. -/
theorem eq_of_isSSALRun_of_subseq_tendsto
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (hX : IsClosed X) (hω : ω ≠ 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xHat yHat lamHat : EuclideanSpace ℝ (Fin n)}
    (hsub : Tendsto (fun j ↦ (xSeq (φ j), ySeq (φ j), lamSeq (φ j)))
      atTop (𝓝 (xHat, yHat, lamHat)))
    (hstep : Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k,
      lamSeq (k + 1) - lamSeq k)) atTop (𝓝 0)) :
    xHat = yHat ∧ xHat ∈ probFeasibleSet X a b K ∧ Tendsto (fun j ↦ xSeq (φ j + 1)) atTop (𝓝 xHat) ∧
      Tendsto (fun j ↦ ySeq (φ j + 1)) atTop (𝓝 yHat) := by
  let z0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := 0
  have hx_sub := (continuous_fst.tendsto _).comp hsub
  have hy_sub := ((continuous_fst.comp continuous_snd).tendsto _).comp hsub
  have hdx := ((continuous_fst.tendsto z0).comp hstep).comp hφ.tendsto_atTop
  have hdy := (((continuous_fst.comp continuous_snd).tendsto z0).comp hstep).comp hφ.tendsto_atTop
  have hdlam := ((continuous_snd.comp continuous_snd).tendsto z0).comp hstep
  have hx_succ : Tendsto (fun j ↦ xSeq (φ j + 1)) atTop (𝓝 xHat) := by
    simpa [z0] using hdx.add hx_sub
  have hy_succ : Tendsto (fun j ↦ ySeq (φ j + 1)) atTop (𝓝 yHat) := by
    simpa [z0] using hdy.add hy_sub
  have hρ_ne : ρ ≠ 0 := hrun.rho_pos.ne'
  have hyx_zero : Tendsto (fun k ↦ ySeq (k + 1) - xSeq (k + 1)) atTop (𝓝 0) := by
    have heq : (fun k ↦ ySeq (k + 1) - xSeq (k + 1)) =
        fun k ↦ (ω * ρ)⁻¹ • (lamSeq (k + 1) - lamSeq k) := by
      ext k i; have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hrun.2.2.2 k).2.2
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hω, hρ_ne]; linarith
    rw [heq]; simpa [z0] using hdlam.const_smul (ω * ρ)⁻¹
  have hxy : xHat = yHat := (sub_eq_zero.mp <|
    tendsto_nhds_unique (hy_succ.sub hx_succ) (hyx_zero.comp hφ.tendsto_atTop)).symm
  have hxHat_X := hX.mem_of_tendsto hx_sub (Eventually.of_forall fun j ↦ hrun.xSeq_mem (φ j))
  have hyHat_Y := (isClosed_semicontCardSet a b K).mem_of_tendsto hy_sub
    (Eventually.of_forall fun j ↦ hrun.ySeq_mem (φ j))
  exact ⟨hxy, mem_probFeasibleSet_iff.mpr ⟨hxHat_X, hxy.symm ▸ hyHat_Y⟩, hx_succ, hy_succ⟩

/-- Subsequential multiplier boundedness and convergence under the Robinson constraint
qualification: along any convergent subsequence `φ` of an `IsSSALRun` trajectory with vanishing
step differences, if `a i ≠ 0` and `b i ≠ 0` for all `i`, `ω ≠ 0`, and `SatisfiesRobinsonCQ` holds
at the limit `xHat`, then any sequence of `k`-th iteration stationary multipliers `(νSeq, ηSeq,
κSeq)` is bounded along `φ` and admits a further convergent subsequence `ψ`. -/
theorem exists_subseq_isBounded_kth_multipliers
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hf : ContDiff ℝ 1 f)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hω : ω ≠ 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xHat yHat lamHat : EuclideanSpace ℝ (Fin n)}
    (hsub : Tendsto (fun j ↦ (xSeq (φ j), ySeq (φ j), lamSeq (φ j)))
      atTop (𝓝 (xHat, yHat, lamHat)))
    (hstep : Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k,
      lamSeq (k + 1) - lamSeq k)) atTop (𝓝 0))
    (hrob : SatisfiesRobinsonCQ X a b xHat) {νSeq ηSeq κSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hmult : ∀ k, IsKthStationaryMultiplier f X a b ρ
      (xSeq k) (xSeq (k + 1)) (ySeq (k + 1)) (νSeq k) (ηSeq k) (κSeq k)) :
    Bornology.IsBounded (Set.range fun j ↦ (νSeq (φ j), ηSeq (φ j), κSeq (φ j))) ∧
      ∃ (ψ : ℕ → ℕ) (νHat ηHat κHat : EuclideanSpace ℝ (Fin n)), StrictMono ψ ∧
        Tendsto (fun m ↦ (νSeq (φ (ψ m)), ηSeq (φ (ψ m)), κSeq (φ (ψ m))))
          atTop (𝓝 (νHat, ηHat, κHat)) := by
  obtain ⟨hxy, hxHat_feas, hx_succ, hy_succ⟩ :=
    eq_of_isSSALRun_of_subseq_tendsto hrun hX_closed hω hφ hsub hstep
  have hxHat_X : xHat ∈ X := (mem_probFeasibleSet_iff.mp hxHat_feas).1
  let μ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (νSeq (φ j), ηSeq (φ j), κSeq (φ j))
  have hbdd : Bornology.IsBounded (Set.range μ) := by
    by_contra hunbdd
    obtain ⟨α, hα, hs_pos, hinv_lim⟩ := exists_diverging_of_not_isBounded hunbdd
    let c : ℕ → ℝ := fun m ↦ (‖(μ (α m)).1‖ + ‖(μ (α m)).2.1‖ + ‖(μ (α m)).2.2‖)⁻¹
    have hc_pos : ∀ m, 0 < c m := fun m ↦ inv_pos.mpr (hs_pos m)
    let S₁ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) := {p | ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ = 1}
    have hS₁_closed : IsClosed S₁ := isClosed_eq (((continuous_fst.norm).add
      ((continuous_fst.comp continuous_snd).norm)).add ((continuous_snd.comp continuous_snd).norm))
      continuous_const
    have hS₁_bdd : Bornology.IsBounded S₁ :=
      (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
        have hp1 : ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ = 1 := hp
        refine max_le ?_ (max_le ?_ ?_) <;> linarith [norm_nonneg p.1, norm_nonneg p.2.1,
          norm_nonneg p.2.2]
    have hμBar_mem : ∀ m, c m • μ (α m) ∈ S₁ := fun m ↦ by
      change ‖c m • (μ (α m)).1‖ + ‖c m • (μ (α m)).2.1‖ + ‖c m • (μ (α m)).2.2‖ = 1
      simp only [norm_smul, Real.norm_of_nonneg (hc_pos m).le, ← left_distrib]
      exact inv_mul_cancel₀ (hs_pos m).ne'
    obtain ⟨⟨νBar, ηBar, κBar⟩, hpBar_S₁, β, hβ, hβ_lim⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hS₁_closed hS₁_bdd).tendsto_subseq hμBar_mem
    have hαβ : Tendsto (fun m ↦ α (β m)) atTop atTop := hα.comp hβ.tendsto_atTop
    have hdx_zero : Tendsto (fun m ↦ xSeq (φ (α (β m)) + 1) - xSeq (φ (α (β m)))) atTop (𝓝 0) :=
      (((continuous_fst.tendsto (0 : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).comp hstep).comp
        (hφ.tendsto_atTop.comp hαβ))
    obtain ⟨hnorm_raw, hνBar_pos, hηBar_pos, hνBar_comp, hηBar_comp, hκBar_supp⟩ :=
      scaled_kth_multiplier_limit hX_conv hf hxHat_X (hx_succ.comp hαβ) (hxy ▸ hy_succ.comp hαβ)
        hdx_zero (fun m ↦ (hc_pos (β m)).le) (hinv_lim.comp hβ.tendsto_atTop) hβ_lim hmult
    have hnorm_hat : -νBar + ηBar - κBar ∈ VariationalAnalysis.innerFrechetNormalCone X xHat := by
      convert hnorm_raw using 1; simp only [zero_smul, zero_add]; abel
    have hνBar_supp : ∀ i ∉ supportFinset xHat, νBar i = 0 := fun i hi ↦ by
      have hc := hνBar_comp i; rw [notMem_supportFinset_iff.mp hi, zero_sub, mul_neg,
        neg_eq_zero] at hc; exact (mul_eq_zero.mp hc).resolve_right (hb i)
    have hηBar_supp : ∀ i ∉ supportFinset xHat, ηBar i = 0 := fun i hi ↦ by
      have hc := hηBar_comp i; rw [notMem_supportFinset_iff.mp hi, add_zero, mul_neg,
        neg_eq_zero] at hc; exact (mul_eq_zero.mp hc).resolve_right (ha i)
    obtain ⟨hν0, hη0, hκ0⟩ := eq_zero_of_satisfiesRobinsonCQ hrob hnorm_hat
      hνBar_pos hηBar_pos hνBar_comp hηBar_comp hνBar_supp hηBar_supp hκBar_supp
    have hnorm1 : ‖νBar‖ + ‖ηBar‖ + ‖κBar‖ = 1 := hpBar_S₁; simp [hν0, hη0, hκ0] at hnorm1
  obtain ⟨⟨νHat, ηHat, κHat⟩, -, ψ, hψ, hψ_lim⟩ :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).tendsto_subseq
      fun j ↦ subset_closure (mem_range_self j)
  exact ⟨hbdd, ψ, νHat, ηHat, κHat, hψ, hψ_lim⟩

/-- Global accumulation-point stationarity theorem for SSAL: let `(xHat, yHat, lamHat)` be any
accumulation point (`MapClusterPt`) of `(xSeq k, ySeq k, lamSeq k)` generated by `IsSSALRun` with
`ω ≠ 0`, closed convex `X`, `C¹` objective `f`, nonzero semicontinuous bounds `a i ≠ 0` and
`b i ≠ 0`, and vanishing step differences `(x^{k+1} - x^k, y^{k+1} - y^k, λ^{k+1} - λ^k) → 0`. If
`SatisfiesRobinsonCQ X a b xHat` holds, then `xHat = yHat`, `xHat ∈ probFeasibleSet X a b K`, and
`xHat` satisfies the first-order stationary conditions `SatisfiesStationaryCond f X a b xHat`. -/
theorem satisfiesStationaryCond_of_accumulation
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hf : ContDiff ℝ 1 f) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hω : ω ≠ 0) {xHat yHat lamHat : EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xHat, yHat, lamHat) atTop (fun k ↦ (xSeq k, ySeq k, lamSeq k)))
    (hstep : Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k,
      lamSeq (k + 1) - lamSeq k)) atTop (𝓝 0))
    (hrob : SatisfiesRobinsonCQ X a b xHat) :
    xHat = yHat ∧ xHat ∈ probFeasibleSet X a b K ∧ SatisfiesStationaryCond f X a b xHat := by
  obtain ⟨φ, hφ, hsub⟩ := hacc.tendsto_subseq
  obtain ⟨hxy, hxHat_feas, hx_succ, hy_succ⟩ :=
    eq_of_isSSALRun_of_subseq_tendsto hrun hX_closed hω hφ hsub hstep
  choose νSeq ηSeq κSeq hmult using
    fun k ↦ exists_kth_stationaryMultiplier hrun k (hf.differentiable one_ne_zero (xSeq (k + 1)))
  obtain ⟨-, ψ, νHat, ηHat, κHat, hψ, hψ_lim⟩ := exists_subseq_isBounded_kth_multipliers hrun
    hX_closed hX_conv hf ha hb hω hφ hsub hstep hrob hmult
  have hdx_zero : Tendsto (fun m ↦ xSeq (φ (ψ m) + 1) - xSeq (φ (ψ m))) atTop (𝓝 0) :=
    (((continuous_fst.tendsto (0 : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).comp hstep).comp
      (hφ.comp hψ).tendsto_atTop)
  obtain ⟨hnorm_raw, hνHat_pos, hηHat_pos, hνHat_comp, hηHat_comp, hκHat_zero⟩ :=
    scaled_kth_multiplier_limit hX_conv hf (mem_probFeasibleSet_iff.mp hxHat_feas).1
      (hx_succ.comp hψ.tendsto_atTop) (hxy ▸ hy_succ.comp hψ.tendsto_atTop) hdx_zero
      (c := fun _ ↦ 1) (cHat := 1) (fun _ ↦ zero_le_one) tendsto_const_nhds
      (by simpa only [one_smul] using hψ_lim) hmult
  rw [one_smul] at hnorm_raw
  exact ⟨hxy, hxHat_feas, satisfiesStationaryCond_iff.mpr ⟨νHat, ηHat, κHat,
    isStationaryMultiplier_iff.mpr ⟨zero_mem_vadd_innerFrechetNormalCone_iff.mpr hnorm_raw,
      hνHat_pos, hηHat_pos, hνHat_comp, hηHat_comp, hκHat_zero⟩⟩⟩

/-- Standing-domain specialization of `satisfiesStationaryCond_of_accumulation` for strictly
positive separated bounds `0 < a i < b i`. -/
theorem satisfiesStationaryCond_of_accumulation_pos
    (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (hf : ContDiff ℝ 1 f) (hab : ∀ i, 0 < a i ∧ a i < b i) (hω : ω ≠ 0)
    {xHat yHat lamHat : EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt (xHat, yHat, lamHat) atTop (fun k ↦ (xSeq k, ySeq k, lamSeq k)))
    (hstep : Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k,
      lamSeq (k + 1) - lamSeq k)) atTop (𝓝 0))
    (hrob : SatisfiesRobinsonCQ X a b xHat) :
    xHat = yHat ∧ xHat ∈ probFeasibleSet X a b K ∧ SatisfiesStationaryCond f X a b xHat :=
  satisfiesStationaryCond_of_accumulation hrun hX_closed hX_conv hf
    (fun i ↦ (hab i).1.ne') (fun i ↦ ((hab i).1.trans (hab i).2).ne') hω hacc hstep hrob

private lemma convex_subgradient_ineq (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    f x₀ + ⟪∇ f x₀, x - x₀⟫_ℝ ≤ f x := by
  let g : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x₀ x t)
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    (hf_conv.comp_affineMap (AffineMap.lineMap x₀ x)).subset (subset_univ _) (convex_Icc 0 1)
  have hg_deriv : HasDerivAt g (fderiv ℝ f x₀ (x - x₀)) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x₀) (AffineMap.lineMap x₀ x (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]; exact (hf_diff x₀).hasFDerivAt
    exact hf'.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hslope := hg_conv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hg_deriv
  rw [slope_def_field, sub_zero, div_one, ← inner_gradient_left] at hslope
  change f x₀ + ⟪∇ f x₀, x - x₀⟫_ℝ ≤ f x; simpa [g] using add_le_of_le_sub_left hslope

/-- Primal iterate boundedness and accumulation-point existence under multiplier boundedness: if
`f` is convex and differentiable on `ℝⁿ` and the dual multiplier sequence `lamSeq` of an
`IsSSALRun` trajectory is bounded, then both `xSeq` and `ySeq` are bounded and the joint primal-dual
sequence `(xSeq k, ySeq k, lamSeq k)` admits at least one accumulation point `(xHat, yHat, lamHat)`.
-/
theorem exists_accumulation_of_isBounded_lamSeq (hrun : IsSSALRun f X a b K ρ ω xSeq ySeq lamSeq)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hlam_bdd : Bornology.IsBounded (Set.range lamSeq)) :
    Bornology.IsBounded (Set.range xSeq) ∧ Bornology.IsBounded (Set.range ySeq) ∧
      ∃ xHat yHat lamHat : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xHat, yHat, lamHat) atTop (fun k ↦ (xSeq k, ySeq k, lamSeq k)) := by
  have hy_bdd : Bornology.IsBounded (Set.range ySeq) :=
    (isBounded_semicontCardSet a b K).subset (range_subset_iff.mpr hrun.ySeq_mem)
  obtain ⟨M_lam, hM_lam⟩ := hlam_bdd.subset_closedBall 0
  obtain ⟨M_y, hM_y⟩ := hy_bdd.subset_closedBall (xSeq 0)
  have hM_lam_bound : ∀ k, ‖lamSeq k‖ ≤ max 0 M_lam := fun k ↦ by
    have hk := hM_lam (mem_range_self k); rw [Metric.mem_closedBall, dist_zero_right] at hk
    exact hk.trans (le_max_right 0 M_lam)
  have hM_y_bound : ∀ k, ‖ySeq k - xSeq 0‖ ≤ max 0 M_y := fun k ↦ by
    have hk := hM_y (mem_range_self k); rw [Metric.mem_closedBall, dist_eq_norm] at hk
    exact hk.trans (le_max_right 0 M_y)
  let B : ℝ := (2 / ρ) * (max 0 M_lam + ρ * max 0 M_y + ‖∇ f (xSeq 0)‖)
  have hB_nonneg : 0 ≤ B := by dsimp [B]; have := hrun.rho_pos; positivity
  have hx_bound : ∀ k, ‖xSeq k - xSeq 0‖ ≤ B := fun k ↦ by
    cases k with
    | zero => simpa using hB_nonneg
    | succ m =>
      have hmin := (hrun.2.2.2 m).2.1.2 (hrun.xSeq_mem 0)
      change splitAugLagrangian f ρ (xSeq (m + 1)) (ySeq (m + 1)) (lamSeq m) ≤
        splitAugLagrangian f ρ (xSeq 0) (ySeq (m + 1)) (lamSeq m) at hmin
      rw [splitAugLagrangian_def, splitAugLagrangian_def] at hmin
      set u := xSeq (m + 1) - xSeq 0; set v := ySeq (m + 1) - xSeq 0
      have hv_sub : ySeq (m + 1) - xSeq (m + 1) = v - u := by dsimp [u, v]; abel
      have hsubgrad := convex_subgradient_ineq hf_conv hf_diff (xSeq 0) (xSeq (m + 1))
      have hquad : (ρ / 2) * ‖u‖ ^ 2 ≤ ⟪lamSeq m + ρ • v - ∇ f (xSeq 0), u⟫_ℝ := by
        have hexp : ⟪lamSeq m + ρ • v - ∇ f (xSeq 0), u⟫_ℝ =
            ⟪lamSeq m, u⟫_ℝ + ρ * ⟪v, u⟫_ℝ - ⟪∇ f (xSeq 0), u⟫_ℝ := by
          rw [inner_sub_left, inner_add_left, inner_smul_left]; simp
        rw [hv_sub, inner_sub_right, norm_sub_sq_real v u] at hmin; linarith
      have hcs : ⟪lamSeq m + ρ • v - ∇ f (xSeq 0), u⟫_ℝ ≤
          (max 0 M_lam + ρ * max 0 M_y + ‖∇ f (xSeq 0)‖) * ‖u‖ := by
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
        have htri := (norm_sub_le (lamSeq m + ρ • v) (∇ f (xSeq 0))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
        rw [norm_smul, Real.norm_of_nonneg hrun.rho_pos.le] at htri
        linarith [hM_lam_bound m, mul_le_mul_of_nonneg_left (hM_y_bound (m + 1)) hrun.rho_pos.le]
      have hineq := hquad.trans hcs
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0]; exact hB_nonneg
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have hmul : (ρ / 2 * ‖u‖) * ‖u‖ ≤
            (max 0 M_lam + ρ * max 0 M_y + ‖∇ f (xSeq 0)‖) * ‖u‖ := by
          simpa [sq, mul_assoc] using hineq
        have hle := le_of_mul_le_mul_right hmul hu_pos
        dsimp [B]; rw [div_mul_eq_mul_div, le_div_iff₀ hrun.rho_pos]; linarith
  have hx_bdd := (Metric.isBounded_closedBall (x := xSeq 0) (r := B)).subset <|
    range_subset_iff.mpr fun k ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx_bound k
  have hprod_bdd : Bornology.IsBounded (Set.range fun k ↦ (xSeq k, ySeq k, lamSeq k)) :=
    (hx_bdd.prod (hy_bdd.prod hlam_bdd)).subset <|
      range_subset_iff.mpr fun k ↦ ⟨mem_range_self k, mem_range_self k, mem_range_self k⟩
  have hev : ∀ᶠ k in atTop,
      (xSeq k, ySeq k, lamSeq k) ∈ closure (Set.range fun j ↦ (xSeq j, ySeq j, lamSeq j)) :=
    Eventually.of_forall fun k ↦ subset_closure (mem_range_self k)
  obtain ⟨⟨xHat, yHat, lamHat⟩, -, hacc⟩ := (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hprod_bdd.closure) (tendsto_principal.mpr hev)
  exact ⟨hx_bdd, hy_bdd, xHat, yHat, lamHat, hacc⟩
end TrajectoryConvergence
end ConvergenceTheory

/-! ### 4. Non-Degenerate Intended-Domain SSAL Convergence Witness in Dimension 3 -/

section ConvergenceBenchmark

/-- Non-stationary initial dual multiplier `λ⁰ = (-1, -4, -1 / 2)` for the `Fin 3`, `K = 2` SSAL
convergence benchmark. -/
def ssalBenchmarkInitLam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -4, -1 / 2]
lemma ssalBenchmarkInitLam_def : ssalBenchmarkInitLam = WithLp.toLp 2 ![-1, -4, -1 / 2] := rfl
@[simp, grind =] lemma ssalBenchmarkInitLam_apply (i : Fin 3) :
    ssalBenchmarkInitLam i = (![-1, -4, -1 / 2] : Fin 3 → ℝ) i := rfl

/-- Stationary limit dual multiplier `λ* = (0, -1, -1 / 2) = ∇ f(x*)` for the `Fin 3`, `K = 2`
SSAL convergence benchmark. -/
def ssalBenchmarkLimitLam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, -1 / 2]
lemma ssalBenchmarkLimitLam_def : ssalBenchmarkLimitLam = WithLp.toLp 2 ![0, -1, -1 / 2] := rfl
@[simp, grind =] lemma ssalBenchmarkLimitLam_apply (i : Fin 3) :
    ssalBenchmarkLimitLam i = (![0, -1, -1 / 2] : Fin 3 → ℝ) i := rfl

private lemma convexOn_stationarityBenchmarkObj : ConvexOn ℝ Set.univ stationarityBenchmarkObj := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [stationarityBenchmarkObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hv_eq : v = 1 - u := by linarith
  subst hv_eq
  have hid (p q c : ℝ) : (u * p + (1 - u) * q - c) ^ 2 =
      u * (p - c) ^ 2 + (1 - u) * (q - c) ^ 2 - u * (1 - u) * (p - q) ^ 2 := by ring
  rw [hid (x 0) (y 0) 1, hid (x 1) (y 1) 4, hid (x 2) (y 2) (1 / 2)]
  linarith [show 0 ≤ u * (1 - u) * (x 0 - y 0) ^ 2 by positivity,
    show 0 ≤ u * (1 - u) * (x 1 - y 1) ^ 2 by positivity,
    show 0 ≤ u * (1 - u) * (x 2 - y 2) ^ 2 by positivity]

private lemma contDiff_stationarityBenchmarkObj : ContDiff ℝ 1 stationarityBenchmarkObj := by
  rw [funext stationarityBenchmarkObj_def]
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (((((hc 0).sub contDiff_const).pow 2).add
    (((hc 1).sub contDiff_const).pow 2)).add (((hc 2).sub contDiff_const).pow 2))

private lemma eq_stationarityBenchmarkPoint_of_sqCoordDist_le {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ semicontCardSet stationarityBenchmarkLower stationarityBenchmarkUpper 2)
    (hle : sqCoordDist (WithLp.toLp 2 ![1, 4, 1 / 2]) y ≤
      sqCoordDist (WithLp.toLp 2 ![1, 4, 1 / 2]) stationarityBenchmarkPoint) :
    y = stationarityBenchmarkPoint := by
  rcases mem_semicontCardSet_iff.mp hy with ⟨hcard, hsemi⟩
  rw [sqCoordDist_def, sqCoordDist_def, Fin.sum_univ_three, Fin.sum_univ_three] at hle
  simp only [stationarityBenchmarkPoint_zero, stationarityBenchmarkPoint_one,
    stationarityBenchmarkPoint_two] at hle
  have hraw : (y 0 - 1) ^ 2 + (y 1 - 4) ^ 2 + (y 2 - 2⁻¹) ^ 2 ≤ (3 - 4) ^ 2 + (2 ^ 2)⁻¹ := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hle
  have hle' : (y 0 - 1) ^ 2 + (y 1 - 4) ^ 2 + (y 2 - 1 / 2) ^ 2 ≤ 5 / 4 := by linarith
  have hy1_box : 1 ≤ y 1 ∧ y 1 ≤ 3 := by
    rcases mem_semicontInterval_iff.mp (hsemi 1) with h0 | hbox
    · exfalso; rw [h0] at hle'; nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 2 - 1 / 2)]
    · simpa using hbox
  have hy1_sq : 1 ≤ (y 1 - 4) ^ 2 := by nlinarith
  have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by rw [h0] at hle'; nlinarith [sq_nonneg (y 2 - 1 / 2)]
  have hy1_ne : y 1 ≠ 0 := by linarith
  have hy2_eq : y 2 = 0 := by
    by_contra hy2_ne
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ supportFinset y := fun i _ ↦ by
      fin_cases i <;> simp [hy0_ne, hy1_ne, hy2_ne]
    have h3 : 3 ≤ EuclideanSpace.l0Norm y := by
      rw [l0Norm_eq_card_supportFinset]; simpa using Finset.card_le_card hsub
    omega
  rw [hy2_eq] at hle'; ext i; fin_cases i
  · change y 0 = 1; nlinarith [sq_nonneg (y 0 - 1)]
  · change y 1 = 3; nlinarith [sq_nonneg (y 0 - 1)]
  · exact hy2_eq

/-- Non-degenerate end-to-end SSAL convergence witness in `EuclideanSpace ℝ (Fin 3)` with
cardinality bound `K = 2` (`0 < 2 < 3`), positive separated bounds `0 < a i < b i`, `ρ = 1 > 0`,
and `ω = 1 > 0`: starting from `y⁰ = 0 ≠ x*` and `λ⁰ = ssalBenchmarkInitLam`, `ssalRollout`
generates a non-constant geometric trajectory `(x^k, y^k, λ^k)` satisfying `IsSSALRun`, bounded
iterates, vanishing step differences, convergence to `(stationarityBenchmarkPoint,
stationarityBenchmarkPoint, ssalBenchmarkLimitLam)`, `SatisfiesRobinsonCQ`, and
`SatisfiesStationaryCond` via `satisfiesStationaryCond_of_accumulation_pos`. -/
theorem ssalConvergenceBenchmark_spec :
    let traj := ssalRollout stationarityBenchmarkObj Set.univ
      stationarityBenchmarkLower stationarityBenchmarkUpper 2 1 1 0 ssalBenchmarkInitLam
    let xSeq := fun k ↦ (traj k).1; let ySeq := fun k ↦ (traj k).2.1
    let lamSeq := fun k ↦ (traj k).2.2
    (∀ i : Fin 3, 0 < stationarityBenchmarkLower i ∧
      stationarityBenchmarkLower i < stationarityBenchmarkUpper i) ∧
    IsSSALRun stationarityBenchmarkObj Set.univ
      stationarityBenchmarkLower stationarityBenchmarkUpper 2 1 1 xSeq ySeq lamSeq ∧
    xSeq 0 ≠ stationarityBenchmarkPoint ∧
    Bornology.IsBounded (Set.range xSeq) ∧ Bornology.IsBounded (Set.range lamSeq) ∧
    Tendsto (fun k ↦ (xSeq k, ySeq k, lamSeq k)) atTop
      (𝓝 (stationarityBenchmarkPoint, stationarityBenchmarkPoint, ssalBenchmarkLimitLam)) ∧
    Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k, lamSeq (k + 1) - lamSeq k))
      atTop (𝓝 0) ∧
    SatisfiesRobinsonCQ Set.univ stationarityBenchmarkLower stationarityBenchmarkUpper
      stationarityBenchmarkPoint ∧
    SatisfiesStationaryCond stationarityBenchmarkObj Set.univ stationarityBenchmarkLower
      stationarityBenchmarkUpper stationarityBenchmarkPoint := by
  set traj := ssalRollout stationarityBenchmarkObj Set.univ
    stationarityBenchmarkLower stationarityBenchmarkUpper 2 1 1 0 ssalBenchmarkInitLam
  set xSeq := fun k ↦ (traj k).1; set ySeq := fun k ↦ (traj k).2.1
  set lamSeq := fun k ↦ (traj k).2.2
  obtain ⟨hab_strict, hp_feas, -, -, hrob, -⟩ := stationarityBenchmark_spec
  have hconv := convexOn_stationarityBenchmarkObj; have hcd := contDiff_stationarityBenchmarkObj
  have hrun := isSSALRun_ssalRollout 1 isClosed_univ convex_univ ⟨0, mem_univ 0⟩ hconv
    (hcd.differentiable one_ne_zero) zero_lt_one (fun i ↦ (hab_strict i).2.le)
    (zero_mem_semicontCardSet _ _ 2) ssalBenchmarkInitLam
  let δ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -3, 0]
  have hstep_min (yBar lamBar xOpt : EuclideanSpace ℝ (Fin 3))
      (hx0 : xOpt 0 = (1 + yBar 0 + lamBar 0) / 2) (hx1 : xOpt 1 = (4 + yBar 1 + lamBar 1) / 2)
      (hx2 : xOpt 2 = (1 / 2 + yBar 2 + lamBar 2) / 2) :
      ssalXStep stationarityBenchmarkObj Set.univ 1 yBar lamBar = xOpt := by
    refine ssalXStep_eq_of_isMinOn hconv zero_lt_one (mem_univ xOpt) fun x _ ↦ ?_
    change splitAugLagrangian stationarityBenchmarkObj 1 xOpt yBar lamBar ≤
      splitAugLagrangian stationarityBenchmarkObj 1 x yBar lamBar
    rw [splitAugLagrangian_def, splitAugLagrangian_def, stationarityBenchmarkObj_def,
      stationarityBenchmarkObj_def, PiLp.inner_apply, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hdiff (c y_i l_i x_i xo : ℝ) (hxo : xo = (c + y_i + l_i) / 2) :
        ((1 / 2) * (x_i - c) ^ 2 + (y_i - x_i) * l_i + (1 / 2) * (y_i - x_i) ^ 2) -
        ((1 / 2) * (xo - c) ^ 2 + (y_i - xo) * l_i + (1 / 2) * (y_i - xo) ^ 2) =
        (x_i - xo) ^ 2 := by subst hxo; ring
    nlinarith [hdiff 1 (yBar 0) (lamBar 0) (x 0) (xOpt 0) hx0,
      hdiff 4 (yBar 1) (lamBar 1) (x 1) (xOpt 1) hx1,
      hdiff (1 / 2) (yBar 2) (lamBar 2) (x 2) (xOpt 2) hx2,
      sq_nonneg (x 0 - xOpt 0), sq_nonneg (x 1 - xOpt 1), sq_nonneg (x 2 - xOpt 2)]
  have htraj : ∀ k : ℕ, xSeq k = stationarityBenchmarkPoint + ((1 / 2 : ℝ) ^ k) • δ₀ ∧
      lamSeq k = ssalBenchmarkLimitLam + ((1 / 2 : ℝ) ^ k) • δ₀ ∧
      (0 < k → ySeq k = stationarityBenchmarkPoint) := fun k ↦ by
    induction k with
    | zero =>
      have hx0 : xSeq 0 = 0 := hstep_min 0 ssalBenchmarkInitLam 0
        (by simp) (by simp) (by simp; norm_num)
      refine ⟨by rw [hx0]; ext i; fin_cases i <;> simp [δ₀], ?_, fun hk ↦ absurd hk (lt_irrefl 0)⟩
      change ssalBenchmarkInitLam = _; ext i; fin_cases i <;> [simp [δ₀]; (simp [δ₀]; norm_num);
        simp [δ₀]]
    | succ m ih =>
      rcases ih with ⟨hxm, hlamm, -⟩
      have hw_eq : proxCenter 1 (xSeq m) (lamSeq m) = WithLp.toLp 2 ![1, 4, 1 / 2] := by
        ext i; rw [proxCenter_apply, hxm, hlamm]; fin_cases i <;> [simp [δ₀];
          (simp [δ₀]; ring); (simp [δ₀]; norm_num)]
      have hy_succ : ySeq (m + 1) = stationarityBenchmarkPoint := by
        have hmin_sq := (isMinOn_splitAugLagrangian_snd_iff_sqCoordDist stationarityBenchmarkObj
          zero_lt_one (xSeq m) (lamSeq m) stationarityBenchmarkLower stationarityBenchmarkUpper 2
          (ySeq (m + 1))).mp (hrun.2.2.2 m).1.2
        rw [hw_eq] at hmin_sq; exact eq_stationarityBenchmarkPoint_of_sqCoordDist_le
          (hrun.ySeq_mem (m + 1)) (hmin_sq (mem_probFeasibleSet_iff.mp hp_feas).2)
      have hx_succ : xSeq (m + 1) = stationarityBenchmarkPoint + ((1 / 2 : ℝ) ^ (m + 1)) • δ₀ := by
        change ssalXStep stationarityBenchmarkObj Set.univ 1 (ySeq (m + 1)) (lamSeq m) = _
        rw [hy_succ, hlamm]; refine hstep_min stationarityBenchmarkPoint
          (ssalBenchmarkLimitLam + ((1 / 2 : ℝ) ^ m) • δ₀)
          (stationarityBenchmarkPoint + ((1 / 2 : ℝ) ^ (m + 1)) • δ₀) ?_ ?_ ?_ <;>
          (simp [δ₀, pow_succ]; ring)
      have hlam_succ : lamSeq (m + 1) = ssalBenchmarkLimitLam + ((1 / 2 : ℝ) ^ (m + 1)) • δ₀ := by
        change lamSeq m + ((1 : ℝ) * 1) • (ySeq (m + 1) - xSeq (m + 1)) = _
        rw [hlamm, hy_succ, hx_succ]; ext i; fin_cases i <;> [
          (simp [δ₀, pow_succ]; ring); (simp [δ₀, pow_succ]; ring); simp [δ₀]]
      exact ⟨hx_succ, hlam_succ, fun _ ↦ hy_succ⟩
  have hx0_ne : xSeq 0 ≠ stationarityBenchmarkPoint := fun heq ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) ((htraj 0).1.symm.trans heq)
    simp [δ₀] at h0
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hx_lim : Tendsto xSeq atTop (𝓝 stationarityBenchmarkPoint) := by
    rw [funext fun k ↦ (htraj k).1]; simpa using tendsto_const_nhds.add (hpow.smul_const δ₀)
  have hlam_lim : Tendsto lamSeq atTop (𝓝 ssalBenchmarkLimitLam) := by
    rw [funext fun k ↦ (htraj k).2.1]; simpa using tendsto_const_nhds.add (hpow.smul_const δ₀)
  have hy_lim : Tendsto ySeq atTop (𝓝 stationarityBenchmarkPoint) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun k hk ↦ ((htraj k).2.2 hk).symm
  have hprod_lim := hx_lim.prodMk_nhds (hy_lim.prodMk_nhds hlam_lim)
  have hstep_lim : Tendsto (fun k ↦ (xSeq (k + 1) - xSeq k, ySeq (k + 1) - ySeq k,
      lamSeq (k + 1) - lamSeq k)) atTop (𝓝 0) := by
    simpa using (hprod_lim.comp (tendsto_add_atTop_nat 1)).sub hprod_lim
  have hlam_bdd : Bornology.IsBounded (Set.range lamSeq) :=
    (Metric.isBounded_closedBall (x := ssalBenchmarkLimitLam) (r := ‖δ₀‖)).subset <|
      range_subset_iff.mpr fun k ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, (htraj k).2.1, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg δ₀) (pow_le_one₀ (by positivity) (by norm_num))
  have hx_bdd := (exists_accumulation_of_isBounded_lamSeq hrun hconv
    (hcd.differentiable one_ne_zero) hlam_bdd).1
  have hstat := (satisfiesStationaryCond_of_accumulation_pos hrun isClosed_univ convex_univ
    hcd hab_strict one_ne_zero (mapClusterPt_def.mpr (.of_le_nhds hprod_lim)) hstep_lim hrob).2.2
  exact ⟨hab_strict, hrun, hx0_ne, hx_bdd, hlam_bdd, hprod_lim, hstep_lim, hrob, hstat⟩

end ConvergenceBenchmark

end Papers.arxiv_1506_04588
