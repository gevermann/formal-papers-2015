module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanya Kostova, Geoffrey Oxberry, Kyle
   Chand, William Arrighi, "Error bounds and analysis of proper orthogonal decomposition model
   reduction methods using snapshots from the solution and the time derivatives",
   arXiv:1501.02004, https://arxiv.org/abs/1501.02004. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_02004.Projections
public import Papers.arxiv_1501_02004.GronwallError
public import Papers.arxiv_1501_02004.InterpolationBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies and Joint Non-Vacuity Witness

This module provides machine-checked counterexamples for three mathematical discrepancies identified
in `arXiv:1501.02004v1` together with a joint non-vacuity witness for the main analytical bounds:

1. **Empty middle-block projection norm (`erratum1_prop1_empty_block_counterexample`,
   Proposition 2.1)**: When `l = m ≤ n`, the middle projection `projBreve u l m` has an empty index
   set, so `projBreve u 1 1 = 0` and `‖projBreve u 1 1‖ = 0 ≠ 1`.
2. **Local vs. global subinterval derivative bound
   (`erratum2_local_interval_bound_counterexample`, Propositions 3.2–3.3, Eqs. (3.19) and (3.25))**:
   On `[0, 2]` with `n = 3`, `m = 3 ≤ n`, snapshot times `0, 1, 2`, Lipschitz constant `Λ = 1`, and
   `l = 1`, a $C^2$ ODE system in `ℝ³` whose trajectory varies only on `[0, 1]` and is constant on
   `[1, 2]` satisfies `Ψ₁ = 0` and `σ^Y_2 = 0` (0-indexed `singularValue Y 1 = 0`), making the
   un-maximized local subinterval formula on `[1, 2]` evaluate to `0` at `t = 2`, whereas
   `‖podError y yP 2‖ = 1 / 140 > 0`.
3. **Hermite derivative-term coefficient (`erratum3_hermite_coeff_counterexample`, Proposition 3.3,
   Eq. (3.25))**: On `[0, 1000]` with `n = 1` and `l = 0`, the quadratic trajectory
   `y(t) = t (1 - t / 1000)` has `y(0) = y(1000) = 0`, `y'(0) = 1`, `y'(1000) = -1`, `y''''(t) = 0`,
   and `σ^Z_1 = √2` (0-indexed `singularValue Z 0 = √2`), so at `t = 500` we have
   `‖projOrth uZ 0 (y 500)‖ = 250 > √2 (59 / 54 + 4 / 27 · 1000)`, disproving the `4 / 27 · Δ_i`
   coefficient in Eq. (3.25) (where a factor of `2` was dropped in passing from Eq. (3.24)) while
   satisfying the sharp `1 + Δ_i / 4` coefficient.
4. **Joint non-vacuity witness (`main_theorems_joint_nonvacuity_witness`)**: Instantiates a
   coupled two-dimensional linear ODE `dy/dt = A y` with distinct nonzero eigenvalues `-1, -2`,
   nontrivial initial condition `y(0) = (1, 1)`, snapshot grid `0, 1/2, 1`, and `l = 1`, verifying
   joint satisfaction of `volterra_gronwall` (Theorem 3.1), `norm_pod_error_le_exp_bound`,
   `norm_sub_lagrangeLinearInterp_le`, and `norm_sub_hermiteCubicInterp_le`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1501_02004

/-! ### Counterexample 1: Empty middle-block projection norm -/

/-- Counterexample to the unconditional unit-norm claim `‖P̆‖ = 1` in Proposition 2.1 when `l = m`:
for the standard orthonormal basis `u` of `EuclideanSpace ℝ (Fin 2)` and `l = 1 ≤ m = 1 ≤ n = 2`,
the middle projection `projBreve u 1 1` vanishes and satisfies `‖projBreve u 1 1‖ = 0 ≠ 1`. -/
theorem erratum1_prop1_empty_block_counterexample :
    let u := EuclideanSpace.basisFun (Fin 2) ℝ
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧
      projBreve u 1 1 = 0 ∧ ‖projBreve u 1 1‖ = 0 ∧ ‖projBreve u 1 1‖ ≠ 1 := by
  intro u
  have hzero : projBreve u 1 1 = 0 := by
    ext x i; simp only [projBreve_apply, zero_apply, PiLp.zero_apply]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega]; rfl
  exact ⟨le_rfl, by omega, hzero, by simp [hzero], by simp [hzero]⟩

/-! ### Counterexample 2: Local vs. global subinterval bound -/

private noncomputable def ce2Poly (t : ℝ) : ℝ :=
  t ^ 4 / 4 - 3 * t ^ 5 / 5 + t ^ 6 / 2 - t ^ 7 / 7
private noncomputable def ce2Y1 (t : ℝ) : ℝ := if t ≤ 1 then 1 + ce2Poly t else 1 + 1 / 140
private noncomputable def ce2Psi (t : ℝ) : ℝ := if t ≤ 1 then t ^ 3 * (1 - t) ^ 3 else 0
private noncomputable def ce2Phi (t : ℝ) : ℝ :=
  if t ≤ 1 then 3 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) else 0
private noncomputable def ce2PhiDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 6 * t * (1 - t) * (5 * t ^ 2 - 5 * t + 1) else 0
private noncomputable def ce2Vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma ce2Vec_eq_smul_add (a b : ℝ) : ce2Vec a b = a • ce2Vec 1 0 + b • ce2Vec 0 1 := by
  ext i; fin_cases i <;> simp [ce2Vec]
private lemma hasDerivAt_ce2Vec {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ce2Vec (f s) (g s)) (ce2Vec f' g') t := by
  have hfun : (fun s ↦ ce2Vec (f s) (g s)) = fun s ↦ f s • ce2Vec 1 0 + g s • ce2Vec 0 1 :=
    funext fun s ↦ ce2Vec_eq_smul_add (f s) (g s)
  rw [hfun, ce2Vec_eq_smul_add f' g']
  exact (hf.smul_const (ce2Vec 1 0)).add (hg.smul_const (ce2Vec 0 1))
private lemma hasDerivAt_ce2Poly (t : ℝ) : HasDerivAt ce2Poly (t ^ 3 * (1 - t) ^ 3) t := by
  exact (((((hasDerivAt_pow 4 t).div_const 4).sub
    (((hasDerivAt_pow 5 t).const_mul 3).div_const 5)).add
    ((hasDerivAt_pow 6 t).div_const 2)).sub
    ((hasDerivAt_pow 7 t).div_const 7)).congr_deriv (by norm_num; ring)
private lemma hasDerivAt_piecewise_const_right {p p' : ℝ → ℝ} {c : ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp1 : p 1 = c) (hp'1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ 1 then p s else c) (if t ≤ 1 then p' t else 0) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : (fun s ↦ if s ≤ 1 then p s else c) =ᶠ[nhds t] p := by
      filter_upwards [eventually_le_nhds ht] with s hs; simp [hs]
    simpa [ht.le] using (hp t).congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]; rw [hp'1, hasDerivAt_iff_tendsto_slope]
    have hp_lim := hasDerivAt_iff_tendsto_slope.mp (hp'1 ▸ hp 1)
    rw [Metric.tendsto_nhdsWithin_nhds] at hp_lim ⊢
    intro ε hε; obtain ⟨δ, hδ, h⟩ := hp_lim ε hε
    refine ⟨δ, hδ, fun s hs_ne hs_dist ↦ ?_⟩
    by_cases hs : s ≤ 1
    · simp only [slope, hs, ↓reduceIte, le_rfl]; simpa only [slope, hp1] using h hs_ne hs_dist
    · simp [slope, hs, hp1, hε]
  · have hev : (fun s ↦ if s ≤ 1 then p s else c) =ᶠ[nhds t] fun _ ↦ c := by
      filter_upwards [eventually_gt_nhds ht] with s hs; simp [not_le.mpr hs]
    simpa [not_le.mpr ht] using (hasDerivAt_const t c).congr_of_eventuallyEq hev
private lemma hasDerivAt_ce2Y1 (t : ℝ) : HasDerivAt ce2Y1 (ce2Psi t) t :=
  hasDerivAt_piecewise_const_right (fun s ↦ (hasDerivAt_ce2Poly s).const_add 1)
    (by norm_num [ce2Poly]) (by norm_num) t
private lemma hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
  simpa using (hasDerivAt_id s).const_sub 1
private lemma hasDerivAt_ce2Psi (t : ℝ) : HasDerivAt ce2Psi (ce2Phi t) t :=
  hasDerivAt_piecewise_const_right
    (p := fun s ↦ s ^ 3 * (1 - s) ^ 3) (p' := fun s ↦ 3 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s))
    (fun s ↦ ((hasDerivAt_pow 3 s).mul
      (HasDerivAt.pow (hasDerivAt_one_sub s) 3)).congr_deriv (by norm_num; ring))
    (by norm_num) (by norm_num) t
private lemma hasDerivAt_ce2Phi (t : ℝ) : HasDerivAt ce2Phi (ce2PhiDeriv t) t :=
  hasDerivAt_piecewise_const_right
    (p := fun s ↦ 3 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s))
    (p' := fun s ↦ 6 * s * (1 - s) * (5 * s ^ 2 - 5 * s + 1))
    (fun s ↦ by
      have hc : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) s := by
        convert ((hasDerivAt_id s).const_mul 2).const_sub 1 using 1 <;> [ext u; ring]; simp
      exact ((((hasDerivAt_pow 2 s).const_mul 3).mul
        (HasDerivAt.pow (hasDerivAt_one_sub s) 2)).mul hc).congr_deriv (by norm_num; ring))
    (by norm_num) (by norm_num) t

private noncomputable def ce3DVec (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private lemma ce3DVec_eq_smul_add (a b c : ℝ) :
    ce3DVec a b c = a • ce3DVec 1 0 0 + b • ce3DVec 0 1 0 + c • ce3DVec 0 0 1 := by
  ext i; fin_cases i <;> simp [ce3DVec]
private lemma hasDerivAt_ce3DVec {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ce3DVec (f s) (g s) 0) (ce3DVec f' g' 0) t := by
  have hfun : (fun s ↦ ce3DVec (f s) (g s) 0) =
      fun s ↦ f s • ce3DVec 1 0 0 + g s • ce3DVec 0 1 0 := funext fun s ↦ by
    rw [ce3DVec_eq_smul_add, zero_smul, add_zero]
  rw [hfun, ce3DVec_eq_smul_add f' g' 0, zero_smul, add_zero]
  exact (hf.smul_const (ce3DVec 1 0 0)).add (hg.smul_const (ce3DVec 0 1 0))
private lemma projTilde_one_apply_fin3
    (u : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) : projTilde u 1 v = ⟪v, u 0⟫_ℝ • u 0 := by
  have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ (k : ℕ) < 1) = {0} := by
    ext k; fin_cases k <;> simp
  simp only [projTilde_apply, hfilt, Finset.sum_singleton]

private lemma projTilde_one_apply (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : projTilde u 1 v = ⟪v, u 0⟫_ℝ • u 0 := by
  have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ (k : ℕ) < 1) = {0} := by
    ext k; fin_cases k <;> simp
  simp only [projTilde_apply, hfilt, Finset.sum_singleton]

/-- Counterexample to the un-maximized local subinterval error bound in Eq. (3.19) and
Proposition 3.2: on `[0, 2]` with `n = 3`, `m = 3 ≤ n`, snapshot grid `t_grid = ![0, 1, 2]`,
Lipschitz constant `Λ = 1`, and `l = 1`, a $C^2$ ODE system in `ℝ³` whose solution varies only on
`[0, 1]` and is constant on `[1, 2]` has `Ψ₁ = 0` on `[1, 2]` and `singularValue Y 1 = 0`, so the
local subinterval bound evaluates to `0` at `t = 2`, while `‖podError y yP 2‖ = 1 / 140 > 0`. -/
theorem erratum2_local_interval_bound_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (y y' y'' yP : ℝ → EuclideanSpace ℝ (Fin 3))
      (t_grid : Fin 3 → ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ)
      (u : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      t_grid 0 = 0 ∧ t_grid 1 = 1 ∧ t_grid 2 = 2 ∧
      (∀ i : Fin 3, matrixCol Y i = y (t_grid i)) ∧
      IsPodBasisOf Y u ∧
      singularValue Y 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt y (y' t) t ∧ y' t = f (y t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt y' (y'' t) t) ∧
      yP 0 = projTilde u 1 (y 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt yP (projTilde u 1 (f (yP t) t)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ x z : EuclideanSpace ℝ (Fin 3),
        ‖projTilde u 1 (f x t - f z t)‖ ≤ 1 * ‖x - z‖) ∧
      (∀ t ∈ Set.Icc (t_grid 1) (t_grid 2), ‖y'' t‖ ≤ 0) ∧
      (2 * singularValue Y 1 + 0 * (t_grid 2 - t_grid 1) ^ 2 / 8) * Real.exp (1 * 2) = 0 ∧
      ‖podError y yP 2‖ = 1 / 140 ∧
      0 < ‖podError y yP 2‖ := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x t ↦ ce3DVec (x.ofLp 1) (ce2Phi t) 0
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ce3DVec (ce2Y1 t) (ce2Psi t) 0
  let y' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ce3DVec (ce2Psi t) (ce2Phi t) 0
  let y'' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ce3DVec (ce2Phi t) (ce2PhiDeriv t) 0
  let yP : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ ce3DVec 1 0 0
  let t_grid : Fin 3 → ℝ := ![0, 1, 2]
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r i ↦ (y (t_grid i)).ofLp r
  obtain ⟨u, hu⟩ := exists_isPodBasisOf Y
  have hy0 : y 0 = ce3DVec 1 0 0 := by
    ext i; fin_cases i <;> simp [y, ce2Y1, ce2Psi, ce2Poly, ce3DVec]
  have hy2 : y 2 = ce3DVec (1 + 1 / 140) 0 0 := by
    ext i; fin_cases i <;> simp [y, ce2Y1, ce2Psi, ce3DVec]
  have hY_row1 : ∀ i : Fin 3, Y 1 i = 0 := fun i ↦ by
    fin_cases i <;> simp [Y, t_grid, y, ce2Psi, ce3DVec]
  have hY_row2 : ∀ i : Fin 3, Y 2 i = 0 := fun i ↦ by
    fin_cases i <;> simp [Y, t_grid, y, ce3DVec]
  have hrange_le : Module.finrank ℝ (LinearMap.range Y.toEuclideanLin) ≤ 1 := by
    have hsub : LinearMap.range Y.toEuclideanLin ≤
        Submodule.span ℝ ({ce3DVec 1 0 0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rintro _ ⟨x, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(Y.toEuclideanLin x).ofLp 0, ?_⟩; ext i; fin_cases i
      · simp [ce3DVec]
      · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, hY_row1, ce3DVec]
      · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, hY_row2, ce3DVec]
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans_eq (by simp))
  have hσ1 : singularValue Y 1 = 0 := by
    rw [singularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range]; exact hrange_le
  have hσ0_ne : singularValue Y 0 ≠ 0 := by
    intro h0
    have hcol0 : matrixCol Y 0 = 0 := by
      have hle := norm_projOrth_matrixCol_le hu 0 0; rw [h0] at hle
      have hp0 : projOrth u 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
        ext x i; simp [projOrth_apply, projTilde_apply]
      rw [hp0, ContinuousLinearMap.id_apply, norm_le_zero_iff] at hle; exact hle
    have h10 : (matrixCol Y 0).ofLp 0 = 1 := by simp [matrixCol_apply, Y, t_grid, hy0, ce3DVec]
    rw [hcol0] at h10; norm_num at h10
  have hu0_one : (u 0).ofLp 1 = 0 := by
    have heq : u 0 = leftSingularVec Y 0 := hu 0 0 rfl hσ0_ne
    have hrel := Y.toEuclideanLin.apply_rightSingularBasis
      (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3))
    rw [← leftSingularVec_def, ← singularValue_def, ← heq] at hrel
    have hrow : (Y.toEuclideanLin (Y.toEuclideanLin.rightSingularBasis
        (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3)))).ofLp 1 = 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, hY_row1]
    rw [hrel, PiLp.smul_apply, smul_eq_mul, mul_eq_zero] at hrow
    exact hrow.resolve_left hσ0_ne
  have hu0_two : (u 0).ofLp 2 = 0 := by
    have heq : u 0 = leftSingularVec Y 0 := hu 0 0 rfl hσ0_ne
    have hrel := Y.toEuclideanLin.apply_rightSingularBasis
      (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3))
    rw [← leftSingularVec_def, ← singularValue_def, ← heq] at hrel
    have hrow : (Y.toEuclideanLin (Y.toEuclideanLin.rightSingularBasis
        (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3)))).ofLp 2 = 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, hY_row2]
    rw [hrel, PiLp.smul_apply, smul_eq_mul, mul_eq_zero] at hrow
    exact hrow.resolve_left hσ0_ne
  have hu0_sq : (u 0).ofLp 0 ^ 2 = 1 := by
    have hnorm := u.norm_eq_one 0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hu0_one, hu0_two] at hnorm
    have hsq := congrArg (fun r ↦ r ^ 2) hnorm
    rw [Real.sq_sqrt (by positivity)] at hsq; simpa using hsq
  have hproj_u0 : projTilde u 1 (ce3DVec 1 0 0) = ce3DVec 1 0 0 := by
    rw [projTilde_one_apply_fin3]; ext i; fin_cases i
    · simp [PiLp.inner_apply, Fin.sum_univ_three, ce3DVec]; simpa [sq] using hu0_sq
    · simp [hu0_one, ce3DVec]
    · simp [hu0_two, ce3DVec]
  have hnorm1 : ‖ce3DVec 1 0 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [ce3DVec]
  have herr_norm : ‖podError y yP 2‖ = 1 / 140 := by
    rw [podError_apply, hy2]
    have hdiff : ce3DVec (1 + 1 / 140) 0 0 - yP 2 = (1 / 140 : ℝ) • ce3DVec 1 0 0 := by
      ext i; fin_cases i <;> simp [yP, ce3DVec]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hnorm1, mul_one]
  refine ⟨f, y, y', y'', yP, t_grid, Y, u, rfl, rfl, rfl,
    fun i ↦ by ext r; rfl, hu, hσ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, herr_norm, ?_⟩
  · intro t _
    exact ⟨hasDerivAt_ce3DVec (hasDerivAt_ce2Y1 t) (hasDerivAt_ce2Psi t),
      by simp [y', f, y, ce3DVec]⟩
  · intro t _; exact hasDerivAt_ce3DVec (hasDerivAt_ce2Psi t) (hasDerivAt_ce2Phi t)
  · rw [hy0, hproj_u0]
  · intro t _
    have hf0 : f (yP t) t = ce3DVec 0 (ce2Phi t) 0 := by simp [f, yP, ce3DVec]
    have hf_proj : projTilde u 1 (ce3DVec 0 (ce2Phi t) 0) = 0 := by
      rw [projTilde_one_apply_fin3]
      simp [PiLp.inner_apply, Fin.sum_univ_three, ce3DVec, hu0_one]
    rw [hf0, hf_proj]; exact hasDerivAt_const t (ce3DVec 1 0 0)
  · intro t _ x z
    have hdiff : f x t - f z t = (x.ofLp 1 - z.ofLp 1) • ce3DVec 1 0 0 := by
      ext i; fin_cases i <;> simp [f, ce3DVec]
    have hnorm_diff : ‖f x t - f z t‖ ≤ ‖x - z‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - z) (1 : Fin 3)
    calc ‖projTilde u 1 (f x t - f z t)‖
        ≤ ‖projTilde u 1‖ * ‖f x t - f z t‖ := (projTilde u 1).le_opNorm _
      _ ≤ 1 * ‖x - z‖ :=
          mul_le_mul (norm_projTilde_le_one u 1) hnorm_diff (norm_nonneg _) zero_le_one
  · intro t ht
    simp only [t_grid, Matrix.cons_val_one, Matrix.cons_val_two, Set.mem_Icc] at ht
    by_cases ht1 : t = 1
    · subst ht1
      have h0 : y'' 1 = 0 := by ext i; fin_cases i <;> simp [y'', ce2Phi, ce2PhiDeriv, ce3DVec]
      simp [h0]
    · have hgt : ¬ t ≤ 1 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht1))
      simp [show y'' t = 0 by
        ext i; fin_cases i <;> simp [y'', ce2Phi, ce2PhiDeriv, hgt, ce3DVec]]
  · simp [hσ1]
  · rw [herr_norm]; positivity

/-! ### Counterexample 3: Hermite derivative-term coefficient -/

private noncomputable def ce3Vec (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a]
private lemma ce3Vec_eq_smul (a : ℝ) : ce3Vec a = a • ce3Vec 1 := by
  ext i; fin_cases i; simp [ce3Vec]
private lemma hasDerivAt_ce3Vec {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ce3Vec (f s)) (ce3Vec f') t := by
  have hfun : (fun s ↦ ce3Vec (f s)) = fun s ↦ f s • ce3Vec 1 :=
    funext fun s ↦ ce3Vec_eq_smul (f s)
  rw [hfun, ce3Vec_eq_smul f']; exact hf.smul_const (ce3Vec 1)

/-- Counterexample to the derivative-term coefficient `4 / 27 · Δ_i` in Eq. (3.25) and
Proposition 3.3 (where a factor of `2` was dropped in passing from Eq. (3.24)): on `[0, 1000]`
with `n = 1` and `l = 0`, the quadratic trajectory `y(t) = t (1 - t / 1000)` has
`y(0) = y(1000) = 0`, `y'(0) = 1`, `y'(1000) = -1`, `y''''(t) = 0` (`Φ₀ = 0`), and
`singularValue Z 0 = √2`, so at `t = 500` we have `‖projOrth uZ 0 (y 500)‖ = 250`, strictly
exceeding `√2 (59 / 54 + 4 / 27 · 1000)` while satisfying the sharp `1 + Δ₀ / 4` bound. -/
theorem erratum3_hermite_coeff_counterexample :
    ∃ (y y₁ y₂ y₃ y₄ : ℝ → EuclideanSpace ℝ (Fin 1))
      (Y F : Matrix (Fin 1) (Fin 2) ℝ)
      (uZ : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))),
      y 0 = 0 ∧ y 1000 = 0 ∧
      y₁ 0 = WithLp.toLp 2 ![1] ∧ y₁ 1000 = WithLp.toLp 2 ![-1] ∧
      matrixCol Y 0 = y 0 ∧ matrixCol Y 1 = y 1000 ∧
      matrixCol F 0 = y₁ 0 ∧ matrixCol F 1 = y₁ 1000 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1000, HasDerivAt y (y₁ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1000, HasDerivAt y₁ (y₂ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1000, HasDerivAt y₂ (y₃ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1000, HasDerivAt y₃ (y₄ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1000, ‖y₄ t‖ ≤ 0) ∧
      IsPodBasisOf (combinedSnapshots Y F) uZ ∧
      singularValue (combinedSnapshots Y F) 0 = Real.sqrt 2 ∧
      ‖projOrth uZ 0 (y 500)‖ = 250 ∧
      singularValue (combinedSnapshots Y F) 0 * (59 / 54 + 4 / 27 * (1000 - 0)) +
        0 * ((1000 - 0) ^ 4 / 384) < ‖projOrth uZ 0 (y 500)‖ ∧
      ‖projOrth uZ 0 (y 500)‖ ≤
        singularValue (combinedSnapshots Y F) 0 * (1 + (1000 - 0) / 4) +
          0 * ((1000 - 0) ^ 4 / 384) := by
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ce3Vec (t * (1 - t / 1000))
  let y₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ce3Vec (1 - t / 500)
  let y₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ce3Vec (-1 / 500)
  let y₃ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y₄ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun r i ↦ (y (![0, 1000] i)).ofLp r
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun r i ↦ (y₁ (![0, 1000] i)).ofLp r
  let Z := combinedSnapshots Y F
  obtain ⟨uZ, huZ⟩ := exists_isPodBasisOf Z
  have hσZ0 : singularValue Z 0 = Real.sqrt 2 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := ce3Vec 1
    have he0 : ‖e0‖ = 1 := by simp [e0, ce3Vec, EuclideanSpace.norm_eq]
    have hsing := (LinearMap.adjoint Z.toEuclideanLin).singularValues_eq_single_of_finrank_eq_one
      (by simp) he0
    rw [LinearMap.singularValues_adjoint] at hsing
    rw [singularValue_def, hsing, Finsupp.single_eq_same]
    have hadj : LinearMap.adjoint Z.toEuclideanLin e0 = WithLp.toLp 2 ![0, 0, 1, -1] := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext i; fin_cases i <;>
        simp [Z, Y, F, e0, ce3Vec, y, y₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          combinedSnapshots_def]; norm_num
    rw [hadj, EuclideanSpace.norm_eq, Fin.sum_univ_four]; norm_num
  have hproj_500 : ‖projOrth uZ 0 (y 500)‖ = 250 := by
    have hp0 : projOrth uZ 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext x i; simp [projOrth_apply, projTilde_apply]
    rw [hp0, ContinuousLinearMap.id_apply]
    simp only [y, ce3Vec, EuclideanSpace.norm_eq, Fin.sum_univ_one, Matrix.cons_val_zero,
      Real.norm_eq_abs, sq_abs]
    rw [show (500 * (1 - (500 : ℝ) / 1000)) ^ 2 = 250 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨y, y₁, y₂, y₃, y₄, Y, F, uZ,
    by ext i; fin_cases i; simp [y, ce3Vec], by ext i; fin_cases i; simp [y, ce3Vec],
    by ext i; fin_cases i; simp [y₁, ce3Vec], by ext i; fin_cases i; simp [y₁, ce3Vec]; norm_num,
    by ext r; rfl, by ext r; rfl, by ext r; rfl, by ext r; rfl,
    ?_, ?_, ?_, ?_, fun t _ ↦ by simp [y₄], huZ, hσZ0, hproj_500, ?_, ?_⟩
  · intro t _; refine hasDerivAt_ce3Vec ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / 1000) (-1 / 1000) t := by
      convert ((hasDerivAt_id t).div_const 1000).const_sub 1 using 1 <;> [ext s; ring]; simp
    exact ((hasDerivAt_id t).mul h1).congr_deriv (by simp only [id]; ring)
  · intro t _; refine hasDerivAt_ce3Vec ?_
    convert ((hasDerivAt_id t).div_const 500).const_sub 1 using 1 <;> [ext s; ring]; simp
  · intro t _
    have h0 : ce3Vec 0 = 0 := by ext i; fin_cases i; simp [ce3Vec]
    simpa only [y₂, y₃, h0] using hasDerivAt_ce3Vec (hasDerivAt_const t (-1 / 500 : ℝ))
  · intro t _; exact hasDerivAt_const t 0
  · rw [hσZ0, hproj_500]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · rw [hσZ0, hproj_500]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ### Joint non-vacuity witness for the main analytical theorems -/

private noncomputable def jnwMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -2]
private noncomputable def jnwMatCLM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) A
private noncomputable def jnwTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ce2Vec (2 * Real.exp (-t) - Real.exp (-2 * t)) (Real.exp (-2 * t))
private noncomputable def jnwDeriv (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (jnwMatCLM jnwMatrix)^[k] (jnwTrajectory t)
private noncomputable def jnwGrid : Fin 3 → ℝ := ![0, 1 / 2, 1]
private noncomputable def jnwSnapY : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun r i ↦ (jnwTrajectory (jnwGrid i)).ofLp r
private noncomputable def jnwYP
    (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (⟪jnwTrajectory 0, u 0⟫_ℝ * Real.exp (⟪jnwMatCLM jnwMatrix (u 0), u 0⟫_ℝ * t)) • u 0
private noncomputable def jnwLambda
    (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ‖(projTilde u 1).comp (jnwMatCLM jnwMatrix)‖

private lemma hasDerivAt_jnwTrajectory (t : ℝ) :
    HasDerivAt jnwTrajectory (jnwMatCLM jnwMatrix (jnwTrajectory t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hm : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    simpa [mul_comm] using hm.exp
  refine (hasDerivAt_ce2Vec ((h1.const_mul 2).sub h2) h2).congr_deriv ?_
  ext i; fin_cases i <;> simp [jnwMatCLM, jnwTrajectory, jnwMatrix, ce2Vec] <;> ring

private lemma hasDerivAt_jnwDeriv :
    ∀ (k : ℕ) (t : ℝ), HasDerivAt (jnwDeriv k) (jnwDeriv (k + 1) t) t
  | 0, t => hasDerivAt_jnwTrajectory t
  | k + 1, t => by
      have h := (jnwMatCLM jnwMatrix).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_jnwDeriv k t)
      convert h using 1 <;> [ext s; skip] <;> simp [jnwDeriv, Function.iterate_succ_apply']

private lemma jnwMatrix_hasEigenvalue_neg_one :
    Module.End.HasEigenvalue jnwMatrix.toEuclideanLin (-1) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ce2Vec 1 0) ⟨?_, ?_⟩
  · rw [Module.End.mem_genEigenspace_one]
    ext i; fin_cases i <;> simp [jnwMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ce2Vec]
  · intro h0; have h1 : (ce2Vec 1 0).ofLp 0 = 1 := rfl; rw [h0] at h1; norm_num at h1

private lemma jnwMatrix_hasEigenvalue_neg_two :
    Module.End.HasEigenvalue jnwMatrix.toEuclideanLin (-2) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ce2Vec 1 (-1)) ⟨?_, ?_⟩
  · rw [Module.End.mem_genEigenspace_one]
    ext i; fin_cases i <;> simp [jnwMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ce2Vec]
    norm_num
  · intro h0; have h1 : (ce2Vec 1 (-1)).ofLp 0 = 1 := rfl; rw [h0] at h1; norm_num at h1

private lemma hasDerivAt_jnwYP
    (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    HasDerivAt (jnwYP u) (projTilde u 1 (jnwMatCLM jnwMatrix (jnwYP u t))) t := by
  set α : ℝ := ⟪jnwMatCLM jnwMatrix (u 0), u 0⟫_ℝ
  set c₀ : ℝ := ⟪jnwTrajectory 0, u 0⟫_ℝ
  have hexp : HasDerivAt (fun s : ℝ ↦ c₀ * Real.exp (α * s))
      (c₀ * (α * Real.exp (α * t))) t := by
    have hm : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    simpa [mul_comm] using hm.exp.const_mul c₀
  refine (hexp.smul_const (u 0)).congr_deriv ?_
  rw [projTilde_one_apply]; simp only [jnwYP, map_smul, real_inner_smul_left]; simp only [α, c₀]
  ring_nf

private lemma jnw_gronwall_and_exp_bound
    (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) {G₀ : ℝ}
    (hG₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖podOrthProject (projTilde u 1) (jnwTrajectory s)‖ ≤ G₀) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖podError jnwTrajectory (jnwYP u) t‖ ≤
      ‖podOrthProject (projTilde u 1) (jnwTrajectory t)‖ + ∫ s in (0 : ℝ)..t,
        jnwLambda u * ‖podOrthProject (projTilde u 1) (jnwTrajectory s)‖ *
          Real.exp (∫ _ in s..t, jnwLambda u)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖podError jnwTrajectory (jnwYP u) t‖ ≤ Real.exp (jnwLambda u * t) * max 0 G₀) := by
  have hy_cont : Continuous jnwTrajectory :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_jnwTrajectory s).continuousAt
  have hyP_cont : Continuous (jnwYP u) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_jnwYP u s).continuousAt
  have hyP0 : jnwYP u 0 = projTilde u 1 (jnwTrajectory 0) := by
    rw [projTilde_one_apply]; simp [jnwYP]
  have hf_cont : ContinuousOn (fun s ↦ jnwMatCLM jnwMatrix (jnwTrajectory s)) (Set.Icc 0 1) :=
    ((jnwMatCLM jnwMatrix).continuous.comp hy_cont).continuousOn
  have hPf_cont : ContinuousOn (fun s ↦
      projTilde u 1 (jnwMatCLM jnwMatrix (jnwTrajectory s) - jnwMatCLM jnwMatrix (jnwYP u s)))
      (Set.Icc 0 1) :=
    (((projTilde u 1).continuous.comp (((jnwMatCLM jnwMatrix).continuous.comp hy_cont).sub
      ((jnwMatCLM jnwMatrix).continuous.comp hyP_cont))).continuousOn)
  have hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖projTilde u 1 (jnwMatCLM jnwMatrix (jnwTrajectory s) - jnwMatCLM jnwMatrix (jnwYP u s))‖ ≤
        jnwLambda u * ‖podError jnwTrajectory (jnwYP u) s‖ := by
    intro s _; rw [← map_sub, ← ContinuousLinearMap.comp_apply, podError_apply]
    exact ((projTilde u 1).comp (jnwMatCLM jnwMatrix)).le_opNorm _
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine volterra_gronwall zero_le_one
      (((podOrthProject (projTilde u 1)).continuous.comp hy_cont).norm.continuousOn)
      (fun _ _ ↦ norm_nonneg _) continuousOn_const (fun _ _ ↦ norm_nonneg _)
      (hy_cont.sub hyP_cont).norm.continuousOn (fun s hs ↦ ?_) t ht
    simpa only [intervalIntegral.integral_const_mul, podError_apply, Function.comp_apply,
      Pi.sub_apply, jnwLambda] using
      norm_pod_error_le_integral (f := fun v _ ↦ jnwMatCLM jnwMatrix v) zero_le_one
        (fun r _ ↦ hasDerivAt_jnwTrajectory r) hyP0 (fun r _ ↦ hasDerivAt_jnwYP u r)
        hf_cont hPf_cont hLip hs
  · exact norm_pod_error_le_exp_bound (f := fun v _ ↦ jnwMatCLM jnwMatrix v) zero_le_one
      (norm_nonneg _) (fun s _ ↦ hasDerivAt_jnwTrajectory s) hyP0
      (fun s _ ↦ hasDerivAt_jnwYP u s) hf_cont hPf_cont hLip ht
      (fun s hs ↦ (hG₀ s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_right 0 G₀))

private lemma jnw_interp_bounds {Ψ₀ Φ₀ : ℝ}
    (hΨ₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖jnwDeriv 2 s‖ ≤ Ψ₀)
    (hΦ₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖jnwDeriv 4 s‖ ≤ Φ₀) :
    (∀ (k : Fin 2), ∀ t ∈ Set.Icc (jnwGrid k.castSucc) (jnwGrid k.succ),
      ‖jnwTrajectory t - lagrangeLinearInterp (jnwGrid k.castSucc) (jnwGrid k.succ)
        (jnwTrajectory (jnwGrid k.castSucc)) (jnwTrajectory (jnwGrid k.succ)) t‖ ≤
        max 0 Ψ₀ * ((jnwGrid k.succ - jnwGrid k.castSucc) ^ 2 / 8)) ∧
    (∀ (k : Fin 2), ∀ t ∈ Set.Icc (jnwGrid k.castSucc) (jnwGrid k.succ),
      ‖jnwTrajectory t - hermiteCubicInterp (jnwGrid k.castSucc) (jnwGrid k.succ)
        (jnwTrajectory (jnwGrid k.castSucc)) (jnwTrajectory (jnwGrid k.succ))
        (jnwDeriv 1 (jnwGrid k.castSucc)) (jnwDeriv 1 (jnwGrid k.succ)) t‖ ≤
        max 0 Φ₀ * ((jnwGrid k.succ - jnwGrid k.castSucc) ^ 4 / 384)) := by
  have hgrid_lt : ∀ k : Fin 2, jnwGrid k.castSucc < jnwGrid k.succ := by
    intro k; fin_cases k <;> simp [jnwGrid]; norm_num
  have hgrid_sub : ∀ k : Fin 2,
      Set.Icc (jnwGrid k.castSucc) (jnwGrid k.succ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro k; fin_cases k <;> simp only [jnwGrid]
    · exact Set.Icc_subset_Icc le_rfl (by norm_num)
    · exact Set.Icc_subset_Icc (by norm_num) le_rfl
  refine ⟨fun k t ht ↦ ?_, fun k t ht ↦ ?_⟩
  · exact norm_sub_lagrangeLinearInterp_le (hgrid_lt k) (le_max_left _ _)
      (fun s _ ↦ hasDerivAt_jnwDeriv 0 s) (fun s _ ↦ hasDerivAt_jnwDeriv 1 s)
      (fun s hs ↦ (hΨ₀ s (hgrid_sub k hs)).trans (le_max_right 0 Ψ₀)) ht
  · exact norm_sub_hermiteCubicInterp_le (hgrid_lt k) (le_max_left _ _)
      (fun s _ ↦ hasDerivAt_jnwDeriv 0 s) (fun s _ ↦ hasDerivAt_jnwDeriv 1 s)
      (fun s _ ↦ hasDerivAt_jnwDeriv 2 s) (fun s _ ↦ hasDerivAt_jnwDeriv 3 s)
      (fun s hs ↦ (hΦ₀ s (hgrid_sub k hs)).trans (le_max_right 0 Φ₀)) ht

/-- Joint non-vacuity witness demonstrating that a non-degenerate two-dimensional coupled linear
ODE `dy/dt = A y` on `[0, 1]` with `A = !![-1, 1; 0, -2]`, distinct nonzero eigenvalues `-1, -2`,
initial condition `y(0) = (1, 1)`, snapshot grid `0, 1/2, 1`, and `l = 1` simultaneously satisfies
all hypotheses of `volterra_gronwall`, `norm_pod_error_le_exp_bound`,
`norm_sub_lagrangeLinearInterp_le`, and `norm_sub_hermiteCubicInterp_le`. -/
theorem main_theorems_joint_nonvacuity_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (y y₁ y₂ y₃ y₄ yP : ℝ → EuclideanSpace ℝ (Fin 2))
      (t_grid : Fin 3 → ℝ) (Y : Matrix (Fin 2) (Fin 3) ℝ)
      (u : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (Λ G Ψ Φ : ℝ),
      A 0 1 ≠ 0 ∧
      Module.End.HasEigenvalue A.toEuclideanLin (-1) ∧
      Module.End.HasEigenvalue A.toEuclideanLin (-2) ∧
      y 0 ≠ 0 ∧
      t_grid 0 = 0 ∧ t_grid 1 = 1 / 2 ∧ t_grid 2 = 1 ∧
      (∀ i : Fin 3, matrixCol Y i = y (t_grid i)) ∧
      IsPodBasisOf Y u ∧
      0 ≤ Λ ∧ 0 ≤ G ∧ 0 ≤ Ψ ∧ 0 ≤ Φ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (y₁ t) t ∧ y₁ t = A.toEuclideanLin (y t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₁ (y₂ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₂ (y₃ t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₃ (y₄ t) t) ∧
      yP 0 = projTilde u 1 (y 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt yP (projTilde u 1 (A.toEuclideanLin (yP t))) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖podError y yP t‖ ≤
          ‖podOrthProject (projTilde u 1) (y t)‖ +
            ∫ s in (0 : ℝ)..t,
              Λ * ‖podOrthProject (projTilde u 1) (y s)‖ * Real.exp (∫ _ in s..t, Λ)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖podError y yP t‖ ≤ Real.exp (Λ * t) * G) ∧
      (∀ (k : Fin 2), ∀ t ∈ Set.Icc (t_grid k.castSucc) (t_grid k.succ),
        ‖y t - lagrangeLinearInterp (t_grid k.castSucc) (t_grid k.succ)
          (y (t_grid k.castSucc)) (y (t_grid k.succ)) t‖ ≤
          Ψ * ((t_grid k.succ - t_grid k.castSucc) ^ 2 / 8)) ∧
      (∀ (k : Fin 2), ∀ t ∈ Set.Icc (t_grid k.castSucc) (t_grid k.succ),
        ‖y t - hermiteCubicInterp (t_grid k.castSucc) (t_grid k.succ)
          (y (t_grid k.castSucc)) (y (t_grid k.succ))
          (y₁ (t_grid k.castSucc)) (y₁ (t_grid k.succ)) t‖ ≤
          Φ * ((t_grid k.succ - t_grid k.castSucc) ^ 4 / 384)) := by
  obtain ⟨u, hu⟩ := exists_isPodBasisOf jnwSnapY
  have hd_cont (k : ℕ) : Continuous (jnwDeriv k) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_jnwDeriv k t).continuousAt
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((podOrthProject (projTilde u 1)).continuous.comp (hd_cont 0)).continuousOn
  obtain ⟨Ψ₀, hΨ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd_cont 2).continuousOn
  obtain ⟨Φ₀, hΦ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd_cont 4).continuousOn
  have hy0_ne : jnwTrajectory 0 ≠ 0 := by
    intro h0; have h1 : (jnwTrajectory 0).ofLp 1 = 1 := by simp [jnwTrajectory, ce2Vec]
    rw [h0] at h1; norm_num at h1
  have hyP0 : jnwYP u 0 = projTilde u 1 (jnwTrajectory 0) := by
    rw [projTilde_one_apply]; simp [jnwYP]
  obtain ⟨hgron, hexp⟩ := jnw_gronwall_and_exp_bound u (fun s hs ↦ hG₀ s hs)
  obtain ⟨hlag, hherm⟩ := jnw_interp_bounds (fun s hs ↦ hΨ₀ s hs) (fun s hs ↦ hΦ₀ s hs)
  exact ⟨jnwMatrix, jnwTrajectory, jnwDeriv 1, jnwDeriv 2, jnwDeriv 3, jnwDeriv 4, jnwYP u,
    jnwGrid, jnwSnapY, u, jnwLambda u, max 0 G₀, max 0 Ψ₀, max 0 Φ₀,
    by simp [jnwMatrix], jnwMatrix_hasEigenvalue_neg_one, jnwMatrix_hasEigenvalue_neg_two,
    hy0_ne, rfl, rfl, rfl, fun i ↦ by ext r; rfl, hu, norm_nonneg _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _,
    fun t _ ↦ ⟨hasDerivAt_jnwDeriv 0 t, Matrix.toEuclideanCLM_apply jnwMatrix (jnwTrajectory t)⟩,
    fun t _ ↦ hasDerivAt_jnwDeriv 1 t, fun t _ ↦ hasDerivAt_jnwDeriv 2 t,
    fun t _ ↦ hasDerivAt_jnwDeriv 3 t, hyP0,
    fun t _ ↦ by simpa only [jnwMatCLM, Matrix.toEuclideanCLM_apply] using hasDerivAt_jnwYP u t,
    hgron, hexp, hlag, hherm⟩

end Papers.arxiv_1501_02004
