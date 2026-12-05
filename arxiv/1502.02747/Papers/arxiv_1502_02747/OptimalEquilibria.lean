module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, David W. Casbeer, Meir
   Pachter, "Active Target Defense Differential Game with a Fast Defender", arXiv:1502.02747 (v1),
   https://arxiv.org/abs/1502.02747. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_1502_02747.CriticalSpeed
public import Papers.arxiv_1502_02747.PolarSextic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Active Target Defense Differential Game: Optimal Equilibria and Benchmark Examples

This module formalizes the minimax/maximin equilibrium theorems for the aimpoint game on the
Defender–Attacker Apollonius circle (both when the Target starts outside and strictly inside the
circle), the rational counterexamples to the omitted `r_A` factor in `dJ/dφ` and off-equilibrium
`u*(v) = v`, and the three Section VI benchmark examples under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1502.02747».exists_outsideMinimax_of_not_mem`,
  `Papers.«arxiv-1502.02747».exists_outsideOptimalInterception`: minimax reduction, uniqueness of
  the optimal interception point `I*`, and global `IsSaddlePointOn` equilibrium on `C_DA × C_DA`
  when `T` starts strictly outside the Apollonius circle.
* `Papers.«arxiv-1502.02747».exists_insideMaximinEquilibrium`,
  `Papers.«arxiv-1502.02747».exists_insideMaximinEquilibrium_of_criticalSpeedRatio_lt`: sharp
  maximin equilibrium theorems along `EscapeArc × C_DA` when `T` starts strictly inside the
  Apollonius circle in the escaping regime (`criticalSpeedRatio < α < 1`).
* `Papers.«arxiv-1502.02747».insideAimpointPayoff_off_equilibrium_counterexample`,
  `Papers.«arxiv-1502.02747».polarCost_deriv_omitted_radius_counterexample`: rational
  counterexamples showing `u = v` need not minimize `u ↦ J(u, v)` for an off-equilibrium escaping
  aimpoint `v ∈ C_DA` and that omitting `r_A` in the polar derivative formulas yields strictly false
  derivative values.
* `Papers.«arxiv-1502.02747».example1_outside_apollonius_benchmark`,
  `Papers.«arxiv-1502.02747».example2_inside_apollonius_benchmark`,
  `Papers.«arxiv-1502.02747».example3_robustness_nonoptimal_attacker`: verification of the
  three Section VI benchmark scenarios and non-optimal Attacker robustness guarantee.

## Source correspondence

* Section V-A, Proposition 3 (`prop:outside`) and Theorem 1 (`\label{eq:fdervp}`):
  `exists_outsideMinimax_of_not_mem`, `exists_outsideOptimalInterception`,
  `polarCost_deriv_omitted_radius_counterexample`.
* Section V-B, Proposition 4 (`\label{eq:JxyProb2}`, `\label{eq:Jxy2}`), Theorem 2
  (`\label{eq:fdervpin}`), and Section IV survival bridge (`\label{eq:alphasol}`):
  `exists_insideMaximinEquilibrium`, `exists_insideMaximinEquilibrium_of_criticalSpeedRatio_lt`,
  `insideAimpointPayoff_off_equilibrium_counterexample`,
  `polarCost_deriv_omitted_radius_counterexample`.
* Section VI, Examples 1–3 (`sec:examples`):
  `example1_outside_apollonius_benchmark`, `example2_inside_apollonius_benchmark`,
  `example3_robustness_nonoptimal_attacker`.

## Formalization Notes

* In Section V, Equations (43) (`arXiv:1502.02747v1`, lines 463–465) and (49) (lines 553–555), the
  displayed expressions for `dJ/dφ` omit the common positive Apollonius radius factor `r_A` in the
  numerators (`polarCost_deriv_omitted_radius_counterexample`); dividing `dJ/dφ = 0` by `r_A > 0`
  leaves the stationarity Equation (44) and sixth-order polynomial Equation (41) unchanged.
* In Section V-B, Proposition 4 (`arXiv:1502.02747v1`, lines 497–519), the statement writes
  `u*(v) = arg min_u J(u, v) = v` for an arbitrary Target aimpoint `v` on the Defender–Attacker
  Apollonius circle. At the optimal escaping aimpoint `v = I*` maximizing Equation (47), `u = I*` is
  indeed the unique global minimizer of `u ↦ J(u, I*)` on the Apollonius circle, so the maximin
  value `max_v min_u J(u, v)` equals `max_{I ∈ C_DA} J(I, I)` with `u* = v* = I*`
  (`exists_insideMaximinEquilibrium`). However, for an off-equilibrium escaping aimpoint `v` on the
  Apollonius circle, `u = v` need not minimize `u ↦ J(u, v)` (`x_A = 4`, `γ = 4 / 5`, `α = 3 / 4`,
  `T = (4, 16 / 3)`, `v = (4, 32 / 3)`, `u = (3172 / 657, 2560 / 219)`, proved in
  `insideAimpointPayoff_off_equilibrium_counterexample`).
-/

@[expose] public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace Polynomial

namespace Papers.arxiv_1502_02747

/-! ### Target Outside the Apollonius Circle: Minimax Reduction and Global Saddle Point -/

/-- Minimax reduction whenever `T` does not lie on the Defender–Attacker Apollonius circle:
for `0 ≤ x_A`, `0 ≤ γ < 1`, and `0 ≤ α`, `outsideCartesianCost` attains its minimum on the
Apollonius circle at some `I*`, `v*(u) = u` maximizes `outsideAimpointPayoff` for every `u` on the
circle, and the minimax value `⨅ u : C_DA, ⨆ v : C_DA, outsideAimpointPayoff x_A α T u v` equals
`outsideCartesianCost x_A (T 0) (T 1) α (I* 0) (I* 1)` attained at `(I*, I*)`. -/
theorem exists_outsideMinimax_of_not_mem {x_A γ α : ℝ} {T : EuclideanSpace ℝ (Fin 2)}
    (hxA : 0 ≤ x_A) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα : 0 ≤ α)
    (hT : T ∉ EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) :
    let s := EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ
    ∃ IStar ∈ s,
      (∀ I ∈ s, outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ≤
        outsideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) ∧
      (∀ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        (⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
          outsideAimpointPayoff x_A α T u.1 v.1) = outsideAimpointPayoff x_A α T u.1 u.1) ∧
      (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
          outsideAimpointPayoff x_A α T u.1 v.1) =
        outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  have hs_comp : IsCompact (s : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_sphere s.center s.radius
  have hs_ne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨apolloniusPolarPoint x_A γ 0, apolloniusPolarPoint_mem_apolloniusSphere hxA hγ0 hγ1 0⟩
  have hcont : Continuous (fun I : EuclideanSpace ℝ (Fin 2) ↦
      outsideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) := by
    have h_eq : (fun I : EuclideanSpace ℝ (Fin 2) ↦
        outsideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) =
        fun I ↦ dist I T + α * dist I A := by
      ext I; exact outsideCartesianCost_eq_dist x_A T α I
    rw [h_eq]
    exact (continuous_id.dist continuous_const).add
      (continuous_const.mul (continuous_id.dist continuous_const))
  obtain ⟨IStar, hIStar_mem, hIStar_min⟩ := hs_comp.exists_isMinOn hs_ne hcont.continuousOn
  have : Nonempty (s : Set (EuclideanSpace ℝ (Fin 2))) := ⟨⟨IStar, hIStar_mem⟩⟩
  have hsup_eq : ∀ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
      (⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
        outsideAimpointPayoff x_A α T u.1 v.1) = outsideAimpointPayoff x_A α T u.1 u.1 := by
    intro u
    have huT : u.1 ≠ T := fun h ↦ hT (h ▸ u.2)
    have hbdd : BddAbove (Set.range (fun v : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
        outsideAimpointPayoff x_A α T u.1 v.1)) :=
      ⟨outsideAimpointPayoff x_A α T u.1 u.1, by
        rintro _ ⟨v, rfl⟩; exact outsideAimpointPayoff_le_diag hα huT v.1⟩
    exact le_antisymm
      (ciSup_le fun v ↦ outsideAimpointPayoff_le_diag hα huT v.1)
      (le_ciSup hbdd u)
  refine ⟨IStar, hIStar_mem, fun I hI ↦ hIStar_min hI, hsup_eq, ?_⟩
  have hIStarT : IStar ≠ T := fun h ↦ hT (h ▸ hIStar_mem)
  have hdiag_IStar : outsideAimpointPayoff x_A α T IStar IStar =
      outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    rw [outsideAimpointPayoff_diag_eq_dist hα hIStarT, outsideCartesianCost_eq_dist]
  have hval_le : ∀ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
      outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ≤
        ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))), outsideAimpointPayoff x_A α T u.1 v.1 := by
    intro u
    have huT : u.1 ≠ T := fun h ↦ hT (h ▸ u.2)
    rw [hsup_eq u, outsideAimpointPayoff_diag_eq_dist hα huT, ← outsideCartesianCost_eq_dist]
    exact hIStar_min u.2
  have hbdd_inf : BddBelow (Set.range (fun u : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
      ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))), outsideAimpointPayoff x_A α T u.1 v.1)) :=
    ⟨outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1), by
      rintro _ ⟨u, rfl⟩; exact hval_le u⟩
  refine le_antisymm ?_ (le_ciInf hval_le)
  calc (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))), outsideAimpointPayoff x_A α T u.1 v.1)
      ≤ ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))), outsideAimpointPayoff x_A α T IStar v.1 :=
        ciInf_le hbdd_inf ⟨IStar, hIStar_mem⟩
    _ = outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
        rw [hsup_eq ⟨IStar, hIStar_mem⟩, hdiag_IStar]

private theorem hasDerivAt_dist_apolloniusPolarPoint {x_A γ φ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : apolloniusPolarPoint x_A γ φ ≠ p) :
    let I := apolloniusPolarPoint x_A γ φ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let u_tan : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin φ, Real.cos φ]
    HasDerivAt (fun s ↦ dist (apolloniusPolarPoint x_A γ s) p)
      (r_A * ⟪(dist I p)⁻¹ • (I - p), u_tan⟫) φ := by
  let I := apolloniusPolarPoint x_A γ φ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let a := ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A
  have hd_pos : 0 < dist I p := dist_pos.mpr hp
  have hsq_pos : (I 0 - p 0) ^ 2 + (I 1 - p 1) ^ 2 ≠ 0 := by
    have h := dist_fin_two_eq_sqrt I p
    intro h0; rw [h0, Real.sqrt_zero] at h; exact hd_pos.ne' h
  have h_eq : (fun s ↦ dist (apolloniusPolarPoint x_A γ s) p) =
      fun s ↦ Real.sqrt (((a - r_A * Real.cos s) - p 0) ^ 2 +
        (r_A * Real.sin s - p 1) ^ 2) := by
    ext s; exact dist_fin_two_eq_sqrt (apolloniusPolarPoint x_A γ s) p
  have h0 : HasDerivAt (fun s ↦ (a - r_A * Real.cos s) - p 0) (r_A * Real.sin φ) φ := by
    convert ((hasDerivAt_const φ a).sub ((Real.hasDerivAt_cos φ).const_mul r_A)).sub_const (p 0)
      using 1
    ring
  have h1 : HasDerivAt (fun s ↦ r_A * Real.sin s - p 1) (r_A * Real.cos φ) φ :=
    ((Real.hasDerivAt_sin φ).const_mul r_A).sub_const (p 1)
  have hquad : HasDerivAt
      (fun s ↦ ((a - r_A * Real.cos s) - p 0) ^ 2 + (r_A * Real.sin s - p 1) ^ 2)
      (2 * (I 0 - p 0) * (r_A * Real.sin φ) + 2 * (I 1 - p 1) * (r_A * Real.cos φ)) φ := by
    convert (h0.pow 2).add (h1.pow 2) using 1
    change _ = 2 * ((a - r_A * Real.cos φ) - p 0) ^ (2 - 1) * (r_A * Real.sin φ) +
      2 * (r_A * Real.sin φ - p 1) ^ (2 - 1) * (r_A * Real.cos φ)
    simp only [Nat.reduceSub, pow_one]; rfl
  rw [h_eq]
  convert hquad.sqrt hsq_pos using 1
  have hsqrt_eq : Real.sqrt (((a - r_A * Real.cos φ) - p 0) ^ 2 +
      (r_A * Real.sin φ - p 1) ^ 2) = dist I p :=
    (dist_fin_two_eq_sqrt I p).symm
  change _ * ⟪(dist I p)⁻¹ • (I - p), (WithLp.toLp 2 ![Real.sin φ, Real.cos φ] :
      EuclideanSpace ℝ (Fin 2))⟫ = _
  rw [hsqrt_eq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  field_simp [hd_pos.ne']
  ring

private theorem fin_two_ortho_decomp (φ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    let u_tan : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin φ, Real.cos φ]
    let u_rad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.cos φ, Real.sin φ]
    w = ⟪w, u_tan⟫ • u_tan + ⟪w, u_rad⟫ • u_rad := by
  intro u_tan u_rad
  have hcs := Real.cos_sq_add_sin_sq φ
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [u_tan, u_rad, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.reduceFinMk]
  · linear_combination -w 0 * hcs
  · linear_combination -w 1 * hcs

private theorem norm_unit_rad (φ : ℝ) :
    ‖(WithLp.toLp 2 ![-Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h : (-Real.cos φ) ^ 2 + Real.sin φ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq φ
  rw [h, Real.sqrt_one]

private theorem inner_unit_rad_sphere_sub {x_A γ φ : ℝ}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) :
    let I := apolloniusPolarPoint x_A γ φ
    let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
    let u_rad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.cos φ, Real.sin φ]
    ⟪u_rad, u - I⟫ = -‖u - I‖ ^ 2 / (2 * r_A) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let C₁ := EuclideanGeometry.apolloniusCenter A D γ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let I := apolloniusPolarPoint x_A γ φ
  let u_rad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.cos φ, Real.sin φ]
  have hγ2 : γ ^ 2 ≠ 1 := by nlinarith
  have hr_pos : 0 < r_A := mul_pos (div_pos (by linarith) (by nlinarith)) hxA
  have hI_mem : I ∈ EuclideanGeometry.apolloniusSphere A D γ :=
    apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 φ
  have hu_norm : ‖u - C₁‖ = r_A := by
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1] at hu
    rwa [← dist_eq_norm]
  have hI_rad : I - C₁ = r_A • u_rad := by
    dsimp only [C₁, I, u_rad, r_A]
    rw [EuclideanGeometry.apolloniusCenter_symm_xAxis x_A hγ2]
    ext i; fin_cases i
    · change (((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.cos φ -
        ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A) =
        ((2 * γ / (1 - γ ^ 2)) * x_A) * (-Real.cos φ)
      ring
    · change ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ - 0 =
        ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φ
      ring
  have h_expand : ‖u - C₁‖ ^ 2 = ‖I - C₁‖ ^ 2 + 2 * ⟪I - C₁, u - I⟫ + ‖u - I‖ ^ 2 := by
    have hsum : u - C₁ = (I - C₁) + (u - I) := by abel
    rw [hsum, norm_add_sq_real]
  have hI_norm : ‖I - C₁‖ = r_A := by
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1] at hI_mem
    rwa [← dist_eq_norm]
  rw [hu_norm, hI_norm, hI_rad, real_inner_smul_left] at h_expand
  have h2r : 2 * r_A ≠ 0 := by linarith
  rw [eq_div_iff h2r]
  linarith

/-- Complete minimax and global saddle-point theorem when the Target starts strictly outside the
Defender–Attacker Apollonius disk (`r_A < dist T C₁`): for `0 < x_A`, `0 < γ < 1`, and `0 < α < 1`,
there exists a unique optimal interception point `I*` on the Apollonius circle `C_DA` minimizing
`outsideCartesianCost`, `(I*, I*)` is a genuine global saddle point
`IsSaddlePointOn C_DA C_DA (outsideAimpointPayoff x_A α T) I* I*`, every Attacker deviation
`u ∈ C_DA` with `u ≠ I*` strictly increases the terminal separation, and both the minimax and
maximin game values equal `outsideCartesianCost x_A (T 0) (T 1) α (I* 0) (I* 1)`. -/
theorem exists_outsideOptimalInterception {x_A γ α : ℝ} {T : EuclideanSpace ℝ (Fin 2)}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTout : EuclideanGeometry.apolloniusRadius
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ <
      dist T (EuclideanGeometry.apolloniusCenter
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ)) :
    let s := EuclideanGeometry.apolloniusSphere
      (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ
    ∃! IStar : EuclideanSpace ℝ (Fin 2),
      IStar ∈ s ∧
      (∀ I ∈ s, outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ≤
        outsideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) ∧
      IsSaddlePointOn (s : Set (EuclideanSpace ℝ (Fin 2))) (s : Set (EuclideanSpace ℝ (Fin 2)))
        (outsideAimpointPayoff x_A α T) IStar IStar ∧
      (∀ u ∈ s, u ≠ IStar →
        outsideAimpointPayoff x_A α T IStar IStar < outsideAimpointPayoff x_A α T u IStar) ∧
      (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        ⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
          outsideAimpointPayoff x_A α T u.1 v.1) =
        outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ∧
      (⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
        ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          outsideAimpointPayoff x_A α T u.1 v.1) =
        outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  let C₁ := EuclideanGeometry.apolloniusCenter A D γ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  have hr_eq : EuclideanGeometry.apolloniusRadius A D γ = r_A :=
    EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1
  have hr_pos : 0 < r_A := mul_pos (div_pos (by linarith) (by nlinarith)) hxA
  have hT_not_mem : T ∉ s := by
    intro hmem
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius] at hmem
    exact hTout.ne' hmem
  obtain ⟨IStar, hIStar_mem, hIStar_min, hsup_eq, hminimax⟩ :=
    exists_outsideMinimax_of_not_mem hxA.le hγ0.le hγ1 hα0.le hT_not_mem
  obtain ⟨φStar, _, hφStar⟩ := exists_apolloniusPolarPoint_eq hxA.le hγ0.le hγ1 hIStar_mem
  have hAD_ne : A ≠ D := by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [A, D] at h0; linarith
  have hA_in : dist A C₁ < EuclideanGeometry.apolloniusRadius A D γ :=
    EuclideanGeometry.left_mem_ball_apollonius hAD_ne hγ0 hγ1
  have hIStarT : IStar ≠ T := fun h ↦ hT_not_mem (h ▸ hIStar_mem)
  have hIStarA : IStar ≠ A := by
    intro h
    rw [h, EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius] at hIStar_mem
    exact hA_in.ne hIStar_mem
  let u_tan : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin φStar, Real.cos φStar]
  let u_rad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.cos φStar, Real.sin φStar]
  let eStar : EuclideanSpace ℝ (Fin 2) := (dist T IStar)⁻¹ • (T - IStar)
  let eA : EuclideanSpace ℝ (Fin 2) := (dist IStar A)⁻¹ • (IStar - A)
  have hdT_pos : 0 < dist T IStar := dist_pos.mpr hIStarT.symm
  have hdA_pos : 0 < dist IStar A := dist_pos.mpr hIStarA
  have heStar_norm : ‖eStar‖ = 1 := by
    dsimp [eStar]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdT_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hdT_pos.ne']
  have heA_norm : ‖eA‖ = 1 := by
    dsimp [eA]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdA_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hdA_pos.ne']
  have hloc_min : IsLocalMin (fun φ ↦
      dist (apolloniusPolarPoint x_A γ φ) T +
        α * dist (apolloniusPolarPoint x_A γ φ) A) φStar := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    change dist (apolloniusPolarPoint x_A γ φStar) T +
        α * dist (apolloniusPolarPoint x_A γ φStar) A ≤
      dist (apolloniusPolarPoint x_A γ φ) T + α * dist (apolloniusPolarPoint x_A γ φ) A
    rw [hφStar, ← outsideCartesianCost_eq_dist x_A T α IStar,
      ← outsideCartesianCost_eq_dist x_A T α (apolloniusPolarPoint x_A γ φ)]
    exact hIStar_min (apolloniusPolarPoint x_A γ φ)
      (apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 φ)
  have hderiv_curve : HasDerivAt (fun φ ↦
      dist (apolloniusPolarPoint x_A γ φ) T +
        α * dist (apolloniusPolarPoint x_A γ φ) A)
      (r_A * ⟪-eStar + α • eA, u_tan⟫) φStar := by
    have hT_d := hasDerivAt_dist_apolloniusPolarPoint (x_A := x_A) (γ := γ) (φ := φStar)
      (p := T) (by rwa [hφStar])
    have hA_d := hasDerivAt_dist_apolloniusPolarPoint (x_A := x_A) (γ := γ) (φ := φStar)
      (p := A) (by rwa [hφStar])
    convert hT_d.add (hA_d.const_mul α) using 1
    have hneg_e : (dist (apolloniusPolarPoint x_A γ φStar) T)⁻¹ •
        (apolloniusPolarPoint x_A γ φStar - T) = -eStar := by
      rw [hφStar, dist_comm IStar T]; dsimp [eStar]; rw [← smul_neg, neg_sub]
    have heA' : (dist (apolloniusPolarPoint x_A γ φStar) A)⁻¹ •
        (apolloniusPolarPoint x_A γ φStar - A) = eA := by rw [hφStar]
    dsimp only
    rw [hneg_e, heA', inner_add_left, real_inner_smul_left]
    ring
  have htan_zero : ⟪-eStar + α • eA, u_tan⟫ = 0 := by
    have h0 := hloc_min.hasDerivAt_eq_zero hderiv_curve
    exact (mul_eq_zero.mp h0).resolve_left hr_pos.ne'
  let m : ℝ := ⟪-eStar + α • eA, u_rad⟫
  have hgrad_rad : -eStar + α • eA = m • u_rad := by
    have hdec := fin_two_ortho_decomp φStar (-eStar + α • eA)
    dsimp only [u_tan, u_rad] at hdec
    rw [htan_zero, zero_smul, zero_add] at hdec
    exact hdec
  have hm_neg : m < 0 := by
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      have heq : α • eA = eStar := by
        have h1 : -eStar + α • eA = 0 := by rw [hgrad_rad, hm0, zero_smul]
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)
      have hn := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg hα0.le, heA_norm, heStar_norm, mul_one] at hn
      exact hα1.ne hn
    by_contra hm_not_lt
    have hm_pos : 0 < m := lt_of_le_of_ne (not_lt.mp hm_not_lt) hm_ne_zero.symm
    have hsum_e : eStar + m • u_rad = α • eA := by rw [← hgrad_rad]; abel
    have hnorm_sq : ‖eStar + m • u_rad‖ ^ 2 = α ^ 2 := by
      rw [hsum_e, norm_smul, Real.norm_of_nonneg hα0.le, heA_norm, mul_one]
    rw [norm_add_sq_real, heStar_norm, norm_smul, Real.norm_of_nonneg hm_pos.le,
      norm_unit_rad φStar, mul_one, real_inner_smul_right] at hnorm_sq
    have hinner_neg : ⟪eStar, u_rad⟫ < 0 := by nlinarith [sq_pos_of_pos hm_pos]
    have hIStar_rad : IStar - C₁ = r_A • u_rad := by
      rw [← hφStar]; dsimp [C₁, u_rad, r_A]
      rw [EuclideanGeometry.apolloniusCenter_symm_xAxis x_A (by nlinarith)]
      ext i; fin_cases i
      · change (((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - ((2 * γ / (1 - γ ^ 2)) * x_A) *
          Real.cos φStar - ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A) =
          ((2 * γ / (1 - γ ^ 2)) * x_A) * (-Real.cos φStar)
        ring
      · change ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φStar - 0 =
          ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φStar
        ring
    have hTI_inner_neg : ⟪IStar - C₁, T - IStar⟫ < 0 := by
      have h1 : ⟪u_rad, T - IStar⟫ = (dist T IStar) * ⟪eStar, u_rad⟫ := by
        dsimp [eStar]; rw [real_inner_smul_left, real_inner_comm (T - IStar) u_rad]
        field_simp [hdT_pos.ne']
      have h2 : ⟪u_rad, T - IStar⟫ < 0 := by
        rw [h1]; exact mul_neg_of_pos_of_neg hdT_pos hinner_neg
      rw [hIStar_rad, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hr_pos h2
    let t : ℝ := -2 * ⟪IStar - C₁, T - IStar⟫ / ‖T - IStar‖ ^ 2
    have hTI_norm_pos : 0 < ‖T - IStar‖ := by rwa [← dist_eq_norm]
    have ht_pos : 0 < t := div_pos (by linarith) (sq_pos_of_pos hTI_norm_pos)
    have hTC_sq : r_A ^ 2 < ‖T - C₁‖ ^ 2 := by
      rw [← dist_eq_norm, ← hr_eq]
      exact (sq_lt_sq₀ (EuclideanGeometry.apolloniusRadius_nonneg A D γ)
        dist_nonneg).mpr hTout
    have hIC_norm : ‖IStar - C₁‖ = r_A := by
      rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
        EuclideanGeometry.apolloniusSphere_radius, hr_eq] at hIStar_mem
      rwa [← dist_eq_norm]
    have hTC_expand : ‖T - C₁‖ ^ 2 =
        r_A ^ 2 + 2 * ⟪IStar - C₁, T - IStar⟫ + ‖T - IStar‖ ^ 2 := by
      have hsum : T - C₁ = (IStar - C₁) + (T - IStar) := by abel
      rw [hsum, norm_add_sq_real, hIC_norm]
    have ht_lt_one : t < 1 := by
      dsimp [t]; rw [div_lt_one (sq_pos_of_pos hTI_norm_pos)]; linarith
    let q : EuclideanSpace ℝ (Fin 2) := IStar + t • (T - IStar)
    have hq_mem : q ∈ s := by
      rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
        EuclideanGeometry.apolloniusSphere_radius, hr_eq, dist_eq_norm,
        ← sq_eq_sq₀ (norm_nonneg _) hr_pos.le]
      have hqC : q - C₁ = (IStar - C₁) + t • (T - IStar) := by dsimp [q]; abel
      rw [hqC, norm_add_sq_real, hIC_norm, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow]
      dsimp [t]; field_simp [hTI_norm_pos.ne']; ring
    have hqT : dist q T = (1 - t) * dist IStar T := by
      have hsub : q - T = (1 - t) • (IStar - T) := by
        dsimp [q]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
    have hqA : dist q A ≤ (1 - t) * dist IStar A + t * dist T A := by
      have hsub : q - A = (1 - t) • (IStar - A) + t • (T - A) := by
        dsimp [q]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      calc dist q A = ‖q - A‖ := dist_eq_norm _ _
        _ ≤ ‖(1 - t) • (IStar - A)‖ + ‖t • (T - A)‖ := by rw [hsub]; exact norm_add_le _ _
        _ = (1 - t) * dist IStar A + t * dist T A := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, ← dist_eq_norm]
    have hTA_strict : α * dist T A < dist IStar T + α * dist IStar A := by
      have htri := dist_triangle T IStar A
      rw [dist_comm T IStar] at htri
      have hIT_pos : 0 < dist IStar T := dist_pos.mpr hIStarT
      nlinarith
    have hmin_q := hIStar_min q hq_mem
    dsimp only at hmin_q
    rw [outsideCartesianCost_eq_dist x_A T α IStar,
      outsideCartesianCost_eq_dist x_A T α q, hqT] at hmin_q
    nlinarith
  have hquad_lb : ∀ u ∈ s,
      outsideAimpointPayoff x_A α T IStar IStar + (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 ≤
        outsideAimpointPayoff x_A α T u IStar := by
    intro u hu
    have hpay_u : outsideAimpointPayoff x_A α T u IStar =
        ‖(T - u) + (α * dist u A) • eStar‖ := by
      rw [outsideAimpointPayoff_def, outsideTargetTerminal_def, dist_eq_norm]
      congr 1; dsimp [eStar]; rw [div_eq_mul_inv, smul_smul]; abel
    have hcs1 : ⟪(T - u) + (α * dist u A) • eStar, eStar⟫ ≤
        ‖(T - u) + (α * dist u A) • eStar‖ := by
      simpa [heStar_norm] using real_inner_le_norm ((T - u) + (α * dist u A) • eStar) eStar
    have hcs1_eq : ⟪(T - u) + (α * dist u A) • eStar, eStar⟫ =
        dist IStar T - ⟪eStar, u - IStar⟫ + α * dist u A := by
      have hTu : T - u = (T - IStar) - (u - IStar) := by abel
      have hTI_in : ⟪T - IStar, eStar⟫ = dist IStar T := by
        dsimp [eStar]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm, sq, inv_mul_cancel_left₀ hdT_pos.ne', dist_comm]
      have hee : ⟪eStar, eStar⟫ = 1 := by rw [real_inner_self_eq_norm_sq, heStar_norm, one_pow]
      rw [inner_add_left, hTu, inner_sub_left, real_inner_smul_left, hTI_in, hee, mul_one,
        real_inner_comm (u - IStar) eStar]
    have hcs2 : dist IStar A + ⟪eA, u - IStar⟫ ≤ dist u A := by
      have huA : u - A = (IStar - A) + (u - IStar) := by abel
      have hIA_in : ⟪IStar - A, eA⟫ = dist IStar A := by
        dsimp [eA]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm, sq, inv_mul_cancel_left₀ hdA_pos.ne']
      have hle : ⟪u - A, eA⟫ ≤ ‖u - A‖ := by
        simpa [heA_norm] using real_inner_le_norm (u - A) eA
      rw [← dist_eq_norm] at hle
      rw [huA, inner_add_left, hIA_in, real_inner_comm eA (u - IStar)] at hle
      exact hle
    have hgrad_in : -⟪eStar, u - IStar⟫ + α * ⟪eA, u - IStar⟫ =
        (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 := by
      have h1 : -⟪eStar, u - IStar⟫ + α * ⟪eA, u - IStar⟫ =
          ⟪-eStar + α • eA, u - IStar⟫ := by
        simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
      have hrad_sub := inner_unit_rad_sphere_sub hxA hγ0 hγ1 hu (φ := φStar)
      dsimp only [u_rad, r_A] at hrad_sub
      rw [hφStar] at hrad_sub
      have h2 : ⟪-eStar + α • eA, u - IStar⟫ = (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 := by
        rw [hgrad_rad, real_inner_smul_left, hrad_sub]; ring
      exact h1.trans h2
    rw [outsideAimpointPayoff_diag_eq_dist hα0.le hIStarT, hpay_u]
    have hrad_ineq : ‖(T - u) + (α * dist u A) • eStar‖ ≥
        dist IStar T + α * dist IStar A + (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 := by
      nlinarith [hcs1, hcs1_eq, mul_le_mul_of_nonneg_left hcs2 hα0.le, hgrad_in]
    exact hrad_ineq
  have hsaddle : IsSaddlePointOn (s : Set (EuclideanSpace ℝ (Fin 2)))
      (s : Set (EuclideanSpace ℝ (Fin 2))) (outsideAimpointPayoff x_A α T) IStar IStar := by
    intro u hu v hv
    calc outsideAimpointPayoff x_A α T IStar v
        ≤ outsideAimpointPayoff x_A α T IStar IStar :=
          outsideAimpointPayoff_le_diag hα0.le hIStarT v
      _ ≤ outsideAimpointPayoff x_A α T u IStar := by
          have hpos_term : 0 ≤ (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 :=
            mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
          linarith [hquad_lb u hu]
  have hstrict_dev : ∀ u ∈ s, u ≠ IStar →
      outsideAimpointPayoff x_A α T IStar IStar < outsideAimpointPayoff x_A α T u IStar := by
    intro u hu hne
    have hpos_term : 0 < (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 :=
      mul_pos (div_pos (by linarith) (by linarith)) (sq_pos_of_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr hne)))
    linarith [hquad_lb u hu]
  have : Nonempty (s : Set (EuclideanSpace ℝ (Fin 2))) := ⟨⟨IStar, hIStar_mem⟩⟩
  have hmaximin : (⨆ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
      ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        outsideAimpointPayoff x_A α T u.1 v.1) =
      outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    have hdiag_IStar : outsideAimpointPayoff x_A α T IStar IStar =
        outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
      rw [outsideAimpointPayoff_diag_eq_dist hα0.le hIStarT, outsideCartesianCost_eq_dist]
    have hinf_IStar : (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        outsideAimpointPayoff x_A α T u.1 IStar) =
        outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
      have hbdd : BddBelow (Set.range (fun u : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
          outsideAimpointPayoff x_A α T u.1 IStar)) :=
        ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
      refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
      · rw [← hdiag_IStar]; exact ciInf_le hbdd ⟨IStar, hIStar_mem⟩
      · rw [← hdiag_IStar]; exact hsaddle u.1 u.2 IStar hIStar_mem
    have hinf_ub : ∀ v : (s : Set (EuclideanSpace ℝ (Fin 2))),
        (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          outsideAimpointPayoff x_A α T u.1 v.1) ≤
          outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
      intro v
      have hbdd : BddBelow (Set.range (fun u : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
          outsideAimpointPayoff x_A α T u.1 v.1)) :=
        ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
      calc (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
            outsideAimpointPayoff x_A α T u.1 v.1)
          ≤ outsideAimpointPayoff x_A α T IStar v.1 := ciInf_le hbdd ⟨IStar, hIStar_mem⟩
        _ ≤ outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
            rw [← hdiag_IStar]; exact outsideAimpointPayoff_le_diag hα0.le hIStarT v.1
    have hbdd_sup : BddAbove (Set.range (fun v : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
        ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))), outsideAimpointPayoff x_A α T u.1 v.1)) :=
      ⟨outsideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1), by
        rintro _ ⟨v, rfl⟩; exact hinf_ub v⟩
    refine le_antisymm (ciSup_le hinf_ub) ?_
    rw [← hinf_IStar]; exact le_ciSup hbdd_sup ⟨IStar, hIStar_mem⟩
  refine ⟨IStar, ⟨hIStar_mem, hIStar_min, hsaddle, hstrict_dev, hminimax, hmaximin⟩, ?_⟩
  rintro J ⟨hJ_mem, hJ_min, -⟩
  by_contra hne
  have hJT : J ≠ T := fun h ↦ hT_not_mem (h ▸ hJ_mem)
  have h1 := hstrict_dev J hJ_mem hne
  have h2 := outsideAimpointPayoff_le_diag (x_A := x_A) hα0.le hJT IStar
  have h3 : outsideAimpointPayoff x_A α T J J ≤ outsideAimpointPayoff x_A α T IStar IStar := by
    rw [outsideAimpointPayoff_diag_eq_dist hα0.le hJT,
      outsideAimpointPayoff_diag_eq_dist hα0.le hIStarT,
      ← outsideCartesianCost_eq_dist, ← outsideCartesianCost_eq_dist]
    exact hJ_min IStar hIStar_mem
  have h3' : outsideAimpointPayoff x_A α T J IStar ≤ outsideAimpointPayoff x_A α T IStar IStar :=
    h2.trans h3
  exact h1.not_ge h3'

/-! ### Target Inside the Apollonius Circle: Maximin Equilibrium and Counterexample -/

/-- Sharp maximin equilibrium theorem when the Target starts strictly inside the Defender–Attacker
Apollonius circle (`dist T C₁ < r_A`) in the escaping regime (`∃ v ∈ C_DA, dist v T < α * dist v A`,
`0 < α < 1`): let `EscapeArc` be the admissible escaping aimpoints
`{v ∈ C_DA | dist v T ≤ α * dist v A}`. Then at any maximizer `I* ∈ C_DA` of `insideCartesianCost`:
1. `0 < insideCartesianCost x_A (T 0) (T 1) α (I* 0) (I* 1)` and `I* ∈ EscapeArc`;
2. `u = I*` is the strict unique best response of the Attacker to `v = I*` over `C_DA`
   (`insideAimpointPayoff x_A α T I* I* ≤ insideAimpointPayoff x_A α T u I*`, strict for `u ≠ I*`);
3. for every `v ∈ EscapeArc`, `⨅ u : C_DA, insideAimpointPayoff x_A α T u v ≤
   insideCartesianCost ... v ≤ insideCartesianCost ... I*`;
4. the maximin value `⨆ v : EscapeArc, ⨅ u : C_DA, insideAimpointPayoff x_A α T u v` equals
   `insideCartesianCost x_A (T 0) (T 1) α (I* 0) (I* 1)`, attained at `(u*, v*) = (I*, I*)`. -/
theorem exists_insideMaximinEquilibrium {x_A γ α : ℝ} {T : EuclideanSpace ℝ (Fin 2)}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hTin : dist T (EuclideanGeometry.apolloniusCenter
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) <
      EuclideanGeometry.apolloniusRadius
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ)
    (hesc_ex : ∃ v ∈ EuclideanGeometry.apolloniusSphere
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ,
      dist v T < α * dist v (WithLp.toLp 2 ![x_A, 0])) :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let s := EuclideanGeometry.apolloniusSphere A (WithLp.toLp 2 ![-x_A, 0]) γ
    let EscapeArc : Set (EuclideanSpace ℝ (Fin 2)) := {v ∈ (s : Set _) | dist v T ≤ α * dist v A}
    ∃ IStar : EuclideanSpace ℝ (Fin 2),
      IStar ∈ EscapeArc ∧
      0 < insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ∧
      (∀ I ∈ s, insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1) ≤
        insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1)) ∧
      (∀ u ∈ s, insideAimpointPayoff x_A α T IStar IStar ≤
        insideAimpointPayoff x_A α T u IStar) ∧
      (∀ u ∈ s, u ≠ IStar →
        insideAimpointPayoff x_A α T IStar IStar < insideAimpointPayoff x_A α T u IStar) ∧
      (∀ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
        (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          insideAimpointPayoff x_A α T u.1 v.1) ≤
          insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1)) ∧
      (⨆ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
        ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          insideAimpointPayoff x_A α T u.1 v.1) =
        insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  let C₁ := EuclideanGeometry.apolloniusCenter A D γ
  let r_A := (2 * γ / (1 - γ ^ 2)) * x_A
  let EscapeArc : Set (EuclideanSpace ℝ (Fin 2)) := {v ∈ (s : Set _) | dist v T ≤ α * dist v A}
  have hr_eq : EuclideanGeometry.apolloniusRadius A D γ = r_A :=
    EuclideanGeometry.apolloniusRadius_symm_xAxis hxA.le hγ0.le hγ1
  have hr_pos : 0 < r_A := mul_pos (div_pos (by linarith) (by nlinarith)) hxA
  have hT_not_mem : T ∉ s := by
    intro hmem
    rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius] at hmem
    exact hTin.ne hmem
  have hs_comp : IsCompact (s : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_sphere s.center s.radius
  have hs_ne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨apolloniusPolarPoint x_A γ 0, apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 0⟩
  have hcont : Continuous (fun I : EuclideanSpace ℝ (Fin 2) ↦
      insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) := by
    have h_eq : (fun I : EuclideanSpace ℝ (Fin 2) ↦
        insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1)) =
        fun I ↦ α * dist I A - dist I T := by
      ext I; exact insideCartesianCost_eq_dist x_A T α I
    rw [h_eq]
    exact (continuous_const.mul (continuous_id.dist continuous_const)).sub
      (continuous_id.dist continuous_const)
  obtain ⟨IStar, hIStar_mem, hIStar_max⟩ := hs_comp.exists_isMaxOn hs_ne hcont.continuousOn
  obtain ⟨φStar, _, hφStar⟩ := exists_apolloniusPolarPoint_eq hxA.le hγ0.le hγ1 hIStar_mem
  obtain ⟨v0, hv0_mem, hv0_lt⟩ := hesc_ex
  have hcost_pos : 0 < insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    have hv0_le := hIStar_max hv0_mem
    change insideCartesianCost x_A (T 0) (T 1) α (v0 0) (v0 1) ≤
      insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) at hv0_le
    rw [insideCartesianCost_eq_dist] at hv0_le
    linarith
  have hesc_IStar : dist IStar T ≤ α * dist IStar A := by
    have h_eq := insideCartesianCost_eq_dist x_A T α IStar
    linarith
  have hIStar_esc : IStar ∈ EscapeArc := ⟨hIStar_mem, hesc_IStar⟩
  have hAD_ne : A ≠ D := by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [A, D] at h0; linarith
  have hA_in : dist A C₁ < EuclideanGeometry.apolloniusRadius A D γ :=
    EuclideanGeometry.left_mem_ball_apollonius hAD_ne hγ0 hγ1
  have hIStarT : IStar ≠ T := fun h ↦ hT_not_mem (h ▸ hIStar_mem)
  have hIStarA : IStar ≠ A := by
    intro h; rw [h] at hIStar_mem
    have hmem' : dist A s.center = s.radius := hIStar_mem
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius] at hmem'
    exact hA_in.ne hmem'
  let u_tan : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin φStar, Real.cos φStar]
  let u_rad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.cos φStar, Real.sin φStar]
  let eStar : EuclideanSpace ℝ (Fin 2) := (dist IStar T)⁻¹ • (IStar - T)
  let eA : EuclideanSpace ℝ (Fin 2) := (dist IStar A)⁻¹ • (IStar - A)
  have hdT_pos : 0 < dist IStar T := dist_pos.mpr hIStarT
  have hdA_pos : 0 < dist IStar A := dist_pos.mpr hIStarA
  have heStar_norm : ‖eStar‖ = 1 := by
    dsimp [eStar]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdT_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hdT_pos.ne']
  have heA_norm : ‖eA‖ = 1 := by
    dsimp [eA]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdA_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hdA_pos.ne']
  have hloc_max : IsLocalMax (fun φ ↦
      α * dist (apolloniusPolarPoint x_A γ φ) A -
        dist (apolloniusPolarPoint x_A γ φ) T) φStar := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    change α * dist (apolloniusPolarPoint x_A γ φ) A - dist (apolloniusPolarPoint x_A γ φ) T ≤
      α * dist (apolloniusPolarPoint x_A γ φStar) A - dist (apolloniusPolarPoint x_A γ φStar) T
    rw [hφStar, ← insideCartesianCost_eq_dist x_A T α IStar,
      ← insideCartesianCost_eq_dist x_A T α (apolloniusPolarPoint x_A γ φ)]
    exact hIStar_max (apolloniusPolarPoint_mem_apolloniusSphere hxA.le hγ0.le hγ1 φ)
  have hderiv_curve : HasDerivAt (fun φ ↦
      α * dist (apolloniusPolarPoint x_A γ φ) A -
        dist (apolloniusPolarPoint x_A γ φ) T)
      (r_A * ⟪-eStar + α • eA, u_tan⟫) φStar := by
    have hT_d := hasDerivAt_dist_apolloniusPolarPoint (x_A := x_A) (γ := γ) (φ := φStar)
      (p := T) (by rwa [hφStar])
    have hA_d := hasDerivAt_dist_apolloniusPolarPoint (x_A := x_A) (γ := γ) (φ := φStar)
      (p := A) (by rwa [hφStar])
    convert (hA_d.const_mul α).sub hT_d using 1
    have heStar' : (dist (apolloniusPolarPoint x_A γ φStar) T)⁻¹ •
        (apolloniusPolarPoint x_A γ φStar - T) = eStar := by rw [hφStar]
    have heA' : (dist (apolloniusPolarPoint x_A γ φStar) A)⁻¹ •
        (apolloniusPolarPoint x_A γ φStar - A) = eA := by rw [hφStar]
    have hlhs : r_A * ⟪-eStar + α • eA, u_tan⟫ =
        α * (r_A * ⟪eA, u_tan⟫) - r_A * ⟪eStar, u_tan⟫ := by
      simp only [inner_add_left, inner_neg_left, real_inner_smul_left]; ring
    rw [hlhs, heStar', heA']
  have htan_zero : ⟪-eStar + α • eA, u_tan⟫ = 0 := by
    have h0 := hloc_max.hasDerivAt_eq_zero hderiv_curve
    exact (mul_eq_zero.mp h0).resolve_left hr_pos.ne'
  let m : ℝ := ⟪-eStar + α • eA, u_rad⟫
  have hgrad_rad : -eStar + α • eA = m • u_rad := by
    have hdec := fin_two_ortho_decomp φStar (-eStar + α • eA)
    dsimp only [u_tan, u_rad] at hdec
    rw [htan_zero, zero_smul, zero_add] at hdec
    exact hdec
  have hm_neg : m < 0 := by
    have hIStar_rad : IStar - C₁ = r_A • u_rad := by
      rw [← hφStar]; dsimp [C₁, u_rad, r_A]
      rw [EuclideanGeometry.apolloniusCenter_symm_xAxis x_A (by nlinarith)]
      ext i; fin_cases i
      · change (((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A - ((2 * γ / (1 - γ ^ 2)) * x_A) *
          Real.cos φStar - ((1 + γ ^ 2) / (1 - γ ^ 2)) * x_A) =
          ((2 * γ / (1 - γ ^ 2)) * x_A) * (-Real.cos φStar)
        ring
      · change ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φStar - 0 =
          ((2 * γ / (1 - γ ^ 2)) * x_A) * Real.sin φStar
        ring
    have hcs_TC : ⟪T - C₁, u_rad⟫ ≤ dist T C₁ := by
      have h1 := real_inner_le_norm (T - C₁) u_rad
      rwa [norm_unit_rad φStar, mul_one, ← dist_eq_norm] at h1
    have hIT_rad_pos : 0 < ⟪IStar - T, u_rad⟫ := by
      have hsub : IStar - T = r_A • u_rad - (T - C₁) := by rw [← hIStar_rad]; abel
      have hu_self : ⟪u_rad, u_rad⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_unit_rad φStar, one_pow]
      rw [hsub, inner_sub_left, real_inner_smul_left, hu_self, mul_one]
      rw [hr_eq] at hTin
      linarith
    have heStar_rad_pos : 0 < ⟪eStar, u_rad⟫ := by
      dsimp [eStar]; rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hdT_pos) hIT_rad_pos
    have hsum_e : eStar + m • u_rad = α • eA := by rw [← hgrad_rad]; abel
    have hnorm_sq : ‖eStar + m • u_rad‖ ^ 2 = α ^ 2 := by
      rw [hsum_e, norm_smul, Real.norm_of_nonneg hα0.le, heA_norm, mul_one]
    rw [norm_add_sq_real, heStar_norm, norm_smul, Real.norm_eq_abs,
      norm_unit_rad φStar, mul_one, sq_abs, real_inner_smul_right] at hnorm_sq
    by_contra hm_not_lt
    have hm_nonneg : 0 ≤ m := not_lt.mp hm_not_lt
    nlinarith [mul_nonneg hm_nonneg heStar_rad_pos.le, sq_nonneg m]
  have hquad_lb : ∀ u ∈ s,
      insideAimpointPayoff x_A α T IStar IStar + (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 ≤
        insideAimpointPayoff x_A α T u IStar := by
    intro u hu
    have hpay_u : insideAimpointPayoff x_A α T u IStar =
        ‖(T - u) + (α * dist u A) • eStar‖ := by
      rw [insideAimpointPayoff_def, insideTargetTerminal_def, dist_eq_norm]
      congr 1; dsimp [eStar]; rw [div_eq_mul_inv, smul_smul]; abel
    have hcs1 : ⟪(T - u) + (α * dist u A) • eStar, eStar⟫ ≤
        ‖(T - u) + (α * dist u A) • eStar‖ := by
      simpa [heStar_norm] using real_inner_le_norm ((T - u) + (α * dist u A) • eStar) eStar
    have hcs1_eq : ⟪(T - u) + (α * dist u A) • eStar, eStar⟫ =
        -dist IStar T - ⟪eStar, u - IStar⟫ + α * dist u A := by
      have hTu : T - u = -(IStar - T) - (u - IStar) := by abel
      have hIT_in : ⟪IStar - T, eStar⟫ = dist IStar T := by
        dsimp [eStar]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm, sq, inv_mul_cancel_left₀ hdT_pos.ne']
      have hee : ⟪eStar, eStar⟫ = 1 := by rw [real_inner_self_eq_norm_sq, heStar_norm, one_pow]
      rw [inner_add_left, hTu, inner_sub_left, inner_neg_left, real_inner_smul_left, hIT_in, hee,
        mul_one, real_inner_comm (u - IStar) eStar]
    have hcs2 : dist IStar A + ⟪eA, u - IStar⟫ ≤ dist u A := by
      have huA : u - A = (IStar - A) + (u - IStar) := by abel
      have hIA_in : ⟪IStar - A, eA⟫ = dist IStar A := by
        dsimp [eA]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          ← dist_eq_norm, sq, inv_mul_cancel_left₀ hdA_pos.ne']
      have hle : ⟪u - A, eA⟫ ≤ ‖u - A‖ := by
        simpa [heA_norm] using real_inner_le_norm (u - A) eA
      rw [← dist_eq_norm] at hle
      rw [huA, inner_add_left, hIA_in, real_inner_comm eA (u - IStar)] at hle
      exact hle
    have hgrad_in : -⟪eStar, u - IStar⟫ + α * ⟪eA, u - IStar⟫ =
        (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 := by
      have h1 : -⟪eStar, u - IStar⟫ + α * ⟪eA, u - IStar⟫ =
          ⟪-eStar + α • eA, u - IStar⟫ := by
        simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
      have hrad_sub := inner_unit_rad_sphere_sub hxA hγ0 hγ1 hu (φ := φStar)
      dsimp only [u_rad, r_A] at hrad_sub
      rw [hφStar] at hrad_sub
      have h2 : ⟪-eStar + α • eA, u - IStar⟫ = (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 := by
        rw [hgrad_rad, real_inner_smul_left, hrad_sub]; ring
      exact h1.trans h2
    rw [insideAimpointPayoff_diag_eq_dist hesc_IStar hIStarT, hpay_u]
    nlinarith [mul_le_mul_of_nonneg_left hcs2 hα0.le, hgrad_in]
  have hbest : ∀ u ∈ s,
      insideAimpointPayoff x_A α T IStar IStar ≤ insideAimpointPayoff x_A α T u IStar := by
    intro u hu
    have hpos_term : 0 ≤ (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith [hquad_lb u hu]
  have hstrict_dev : ∀ u ∈ s, u ≠ IStar →
      insideAimpointPayoff x_A α T IStar IStar < insideAimpointPayoff x_A α T u IStar := by
    intro u hu hne
    have hpos_term : 0 < (-m / (2 * r_A)) * ‖u - IStar‖ ^ 2 :=
      mul_pos (div_pos (by linarith) (by linarith))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hquad_lb u hu]
  have : Nonempty (s : Set (EuclideanSpace ℝ (Fin 2))) := ⟨⟨IStar, hIStar_mem⟩⟩
  have : Nonempty (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))) := ⟨⟨IStar, hIStar_esc⟩⟩
  have hdiag_IStar : insideAimpointPayoff x_A α T IStar IStar =
      insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) :=
    insideAimpointPayoff_diag_eq_insideCartesianCost hesc_IStar hIStarT
  have hinf_ub : ∀ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
      (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        insideAimpointPayoff x_A α T u.1 v.1) ≤
        insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    intro v
    have hv_mem : v.1 ∈ s := v.2.1
    have hv_esc : dist v.1 T ≤ α * dist v.1 A := v.2.2
    have hvT : v.1 ≠ T := fun h ↦ hT_not_mem (h ▸ hv_mem)
    have hbdd : BddBelow (Set.range (fun u : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
        insideAimpointPayoff x_A α T u.1 v.1)) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
    calc (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          insideAimpointPayoff x_A α T u.1 v.1)
        ≤ insideAimpointPayoff x_A α T v.1 v.1 := ciInf_le hbdd ⟨v.1, hv_mem⟩
      _ = insideCartesianCost x_A (T 0) (T 1) α (v.1 0) (v.1 1) :=
          insideAimpointPayoff_diag_eq_insideCartesianCost hv_esc hvT
      _ ≤ insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := hIStar_max hv_mem
  have hinf_IStar : (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
      insideAimpointPayoff x_A α T u.1 IStar) =
      insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    have hbdd : BddBelow (Set.range (fun u : (s : Set (EuclideanSpace ℝ (Fin 2))) ↦
        insideAimpointPayoff x_A α T u.1 IStar)) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm ?_ (le_ciInf fun u ↦ ?_)
    · rw [← hdiag_IStar]; exact ciInf_le hbdd ⟨IStar, hIStar_mem⟩
    · rw [← hdiag_IStar]; exact hbest u.1 u.2
  have hbdd_sup : BddAbove (Set.range (fun v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))) ↦
      ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))), insideAimpointPayoff x_A α T u.1 v.1)) :=
    ⟨insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1), by
      rintro _ ⟨v, rfl⟩; exact hinf_ub v⟩
  have hmaximin : (⨆ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
      ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
        insideAimpointPayoff x_A α T u.1 v.1) =
      insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
    refine le_antisymm (ciSup_le hinf_ub) ?_
    rw [← hinf_IStar]; exact le_ciSup hbdd_sup ⟨IStar, hIStar_esc⟩
  exact ⟨IStar, hIStar_esc, hcost_pos, fun I hI ↦ hIStar_max hI, hbest, hstrict_dev,
    hinf_ub, hmaximin⟩

/-- Sharp maximin equilibrium theorem for the inside-Apollonius game directly from the critical
speed ratio bound `criticalSpeedRatio x_A (T 0) (T 1) γ < α < 1`: for `0 < x_A`, `0 < γ < 1`, and
a Target strictly inside `daApolloniusCircle x_A γ` satisfying
`criticalSpeedRatio x_A (T 0) (T 1) γ < α < 1`, positivity `0 < α`, non-capture `T ≠ A`, and
existence of an escaping aimpoint on `C_DA` follow automatically, yielding the full maximin
equilibrium on `EscapeArc × C_DA`. -/
theorem exists_insideMaximinEquilibrium_of_criticalSpeedRatio_lt {x_A γ α : ℝ}
    {T : EuclideanSpace ℝ (Fin 2)}
    (hxA : 0 < x_A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα1 : α < 1)
    (hTin : dist T (daApolloniusCenter x_A γ) < daApolloniusRadius x_A γ)
    (hcrit : criticalSpeedRatio x_A (T 0) (T 1) γ < α) :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let s := EuclideanGeometry.apolloniusSphere A (WithLp.toLp 2 ![-x_A, 0]) γ
    let EscapeArc : Set (EuclideanSpace ℝ (Fin 2)) :=
      {v ∈ (s : Set _) | dist v T ≤ α * dist v A}
    ∃ IStar : EuclideanSpace ℝ (Fin 2),
      IStar ∈ EscapeArc ∧
      0 < insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) ∧
      (∀ I ∈ s, insideCartesianCost x_A (T 0) (T 1) α (I 0) (I 1) ≤
        insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1)) ∧
      (∀ u ∈ s, insideAimpointPayoff x_A α T IStar IStar ≤
        insideAimpointPayoff x_A α T u IStar) ∧
      (∀ u ∈ s, u ≠ IStar →
        insideAimpointPayoff x_A α T IStar IStar < insideAimpointPayoff x_A α T u IStar) ∧
      (∀ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
        (⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          insideAimpointPayoff x_A α T u.1 v.1) ≤
          insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1)) ∧
      (⨆ v : (EscapeArc : Set (EuclideanSpace ℝ (Fin 2))),
        ⨅ u : (s : Set (EuclideanSpace ℝ (Fin 2))),
          insideAimpointPayoff x_A α T u.1 v.1) =
        insideCartesianCost x_A (T 0) (T 1) α (IStar 0) (IStar 1) := by
  have hT_eq : targetPos (T 0) (T 1) = T := by
    ext i; fin_cases i <;> simp
  have hball : targetPos (T 0) (T 1) ∈
      Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ) := by
    rw [Metric.mem_ball, hT_eq]; exact hTin
  have hcrit_pos : 0 < criticalSpeedRatio x_A (T 0) (T 1) γ :=
    (criticalSpeedRatio_pos_iff hxA hγ0 hγ1).mpr hball
  have hα0 : 0 < α := hcrit_pos.trans hcrit
  have hTA : targetPos (T 0) (T 1) ≠ attackerPos x_A :=
    (criticalSpeedRatio_lt_one_iff hxA hγ0 hγ1).mp (hcrit.trans hα1)
  obtain ⟨v, hv_mem, hv_lt⟩ :=
    (exists_interception_dist_lt_iff_criticalSpeedRatio_lt hxA hγ0 hγ1 hball hTA hα0 hα1).mpr
      hcrit
  rw [hT_eq, attackerPos_def] at hv_lt
  rw [daApolloniusCircle_def, attackerPos_def, defenderPos_def] at hv_mem
  have hTin' : dist T (EuclideanGeometry.apolloniusCenter
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ) <
      EuclideanGeometry.apolloniusRadius
        (WithLp.toLp 2 ![x_A, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-x_A, 0]) γ := by
    rw [← attackerPos_def, ← defenderPos_def,
      ← EuclideanGeometry.apolloniusSphere_center,
      ← EuclideanGeometry.apolloniusSphere_radius,
      ← daApolloniusCircle_def, daApolloniusCircle_center x_A hγ0.le hγ1,
      daApolloniusCircle_radius hxA.le hγ0.le hγ1]
    exact hTin
  exact exists_insideMaximinEquilibrium hxA hγ0 hγ1 hα0 hα1 hTin' ⟨v, hv_mem, hv_lt⟩

/-- Rational counterexample to the off-equilibrium assertion `u*(v) = arg min_u J(u, v) = v` in the
inside-Apollonius aimpoint game: with `x_A = 4`, `γ = 4 / 5`, `α = 3 / 4`, and `T = (4, 16 / 3)`
strictly inside the Apollonius disk (`T ≠ A` and `0 < ᾱ < α < 1`), the escaping aimpoint
`v = (4, 32 / 3) ∈ C_DA` satisfies `dist v T < α * dist v A` and
`insideAimpointPayoff 4 (3 / 4) T v v = 8 / 3 > 0`, yet the distinct point
`u = (3172 / 657, 2560 / 219) ∈ C_DA` yields a strictly smaller separation
`insideAimpointPayoff 4 (3 / 4) T u v < insideAimpointPayoff 4 (3 / 4) T v v`. -/
theorem insideAimpointPayoff_off_equilibrium_counterexample :
    let x_A : ℝ := 4
    let γ : ℝ := 4 / 5
    let α : ℝ := 3 / 4
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
    let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 16 / 3]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 32 / 3]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3172 / 657, 2560 / 219]
    let s := EuclideanGeometry.apolloniusSphere A D γ
    (0 < x_A ∧ 0 < γ ∧ γ < 1 ∧ 0 < α ∧ α < 1) ∧
      dist T s.center < s.radius ∧
      T ≠ A ∧
      0 < criticalSpeedRatio 4 4 (16 / 3) (4 / 5) ∧
      criticalSpeedRatio 4 4 (16 / 3) (4 / 5) < 3 / 4 ∧
      v ∈ s ∧ u ∈ s ∧
      dist v T < α * dist v A ∧
      insideAimpointPayoff x_A α T v v = 8 / 3 ∧
      insideAimpointPayoff x_A α T u v < insideAimpointPayoff x_A α T v v := by
  let x_A : ℝ := 4
  let γ : ℝ := 4 / 5
  let α : ℝ := 3 / 4
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 16 / 3]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 32 / 3]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3172 / 657, 2560 / 219]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  have hparam : (0 : ℝ) < x_A ∧ (0 : ℝ) < γ ∧ γ < 1 ∧ (0 : ℝ) < α ∧ α < 1 := by norm_num
  have hTin : dist T s.center < s.radius := by
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.dist_lt_apolloniusRadius_iff (by norm_num) (by norm_num),
      ← sq_lt_sq₀ dist_nonneg (by positivity), mul_pow,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp only [T, A, D, x_A, γ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    norm_num
  have hTA : T ≠ A := by
    intro h; have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [T, A] at h1
  have hcrit_pos : 0 < criticalSpeedRatio 4 4 (16 / 3) (4 / 5) := by
    rw [criticalSpeedRatio_def]
    refine div_pos (sub_pos.mpr ?_) (by norm_num)
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hcrit_lt : criticalSpeedRatio 4 4 (16 / 3) (4 / 5) < 3 / 4 := by
    rw [criticalSpeedRatio_def, div_lt_iff₀ (by norm_num)]
    have hs1 : Real.sqrt ((4 + 4 : ℝ) ^ 2 + (16 / 3) ^ 2) < 29 / 3 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hs2 : Real.sqrt ((4 - 4 : ℝ) ^ 2 + (16 / 3) ^ 2) = 16 / 3 := by
      rw [sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
    rw [hs2]; linarith
  have hv_mem : v ∈ s := by
    rw [EuclideanGeometry.mem_apolloniusSphere_iff (by norm_num) (by norm_num)]
    have hd1 : dist v A = 32 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [v, A, x_A, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have hd2 : dist v D = 40 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
      simp [v, D, x_A, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
    rw [hd1, hd2]; norm_num
  have hu_mem : u ∈ s := by
    have hc : s.center = WithLp.toLp 2 ![164 / 9, 0] := by
      rw [EuclideanGeometry.apolloniusSphere_center,
        EuclideanGeometry.apolloniusCenter_symm_xAxis 4 (by norm_num)]
      ext i; fin_cases i <;> norm_num
    have hr : s.radius = 160 / 9 := by
      rw [EuclideanGeometry.apolloniusSphere_radius,
        EuclideanGeometry.apolloniusRadius_symm_xAxis
          (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [EuclideanGeometry.mem_sphere, hc, hr,
      ← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [u, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hvA : dist v A = 32 / 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [v, A, x_A, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hvT : dist v T = 16 / 3 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [v, T, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hv_esc : dist v T < α * dist v A := by rw [hvT, hvA]; norm_num
  have hvT_ne : v ≠ T := by
    intro h; have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [v, T] at h1
  have hdiag_val : insideAimpointPayoff x_A α T v v = 8 / 3 := by
    rw [insideAimpointPayoff_diag_eq_dist hv_esc.le hvT_ne, hvA, hvT]; norm_num
  have huA_sq : dist u A ^ 2 = (544 / 657) ^ 2 + (2560 / 219) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [u, A, x_A, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have huA_ub : dist u A < 1172 / 100 := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by rw [huA_sq]; norm_num)
  have huA_lb : 1171 / 100 < dist u A := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.lt_sqrt_of_sq_lt (by rw [huA_sq]; norm_num)
  have hterm_eq : insideTargetTerminal x_A α T u v =
      WithLp.toLp 2 ![4, 16 / 3 + (3 / 4) * dist u A] := by
    rw [insideTargetTerminal_def, hvT]
    ext i; fin_cases i
    · simp [T, v, α]
    · simp [T, v, α]; ring
  have hpay_sq : insideAimpointPayoff x_A α T u v ^ 2 < (8 / 3) ^ 2 := by
    rw [insideAimpointPayoff_def, hterm_eq, EuclideanSpace.dist_sq_eq]
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    nlinarith [huA_lb, huA_ub]
  have hpay_lt : insideAimpointPayoff x_A α T u v < 8 / 3 := by
    nlinarith [dist_nonneg (x := insideTargetTerminal x_A α T u v) (y := u)]
  exact ⟨hparam, hTin, hTA, hcrit_pos, hcrit_lt, hv_mem, hu_mem, hv_esc, hdiag_val,
    hdiag_val ▸ hpay_lt⟩

/-- Rational fast-Defender counterexamples showing that omitting the common Apollonius radius factor
`r_A` from the numerators of the polar first derivatives of `outsidePolarCost` and
`insidePolarCost` produces strictly false derivative formulas on valid exterior and escaping
interior configurations (`x_A = 4`, `γ = 4 / 5`, `r_A = 160 / 9`, `M = 128 / 9`, `φ = π / 2`). -/
theorem polarCost_deriv_omitted_radius_counterexample :
    let x_A : ℝ := 4
    let γ : ℝ := 4 / 5
    let α_out : ℝ := 1 / 4
    let α_in : ℝ := 3 / 4
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
    let T_out : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![164 / 9, 20]
    let T_in : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![164 / 9, 8]
    let s := EuclideanGeometry.apolloniusSphere A D γ
    let r_A : ℝ := (2 * γ / (1 - γ ^ 2)) * x_A
    let M : ℝ := apolloniusAttackerCenterDist x_A γ
    let N_out : ℝ := apolloniusTargetCenterDist x_A (T_out 0) (T_out 1) γ
    let lam_out : ℝ := apolloniusTargetAngle x_A (T_out 0) (T_out 1) γ
    let N_in : ℝ := apolloniusTargetCenterDist x_A (T_in 0) (T_in 1) γ
    let lam_in : ℝ := apolloniusTargetAngle x_A (T_in 0) (T_in 1) γ
    let φ : ℝ := Real.pi / 2
    (0 < x_A ∧ 0 < γ ∧ γ < 1 ∧ 0 < α_out ∧ α_out < 1 ∧ 0 < α_in ∧ α_in < 1) ∧
      s.radius = r_A ∧
      s.radius < dist T_out s.center ∧
      dist T_in s.center < s.radius ∧
      T_in ≠ A ∧
      0 < criticalSpeedRatio x_A (T_in 0) (T_in 1) γ ∧
      criticalSpeedRatio x_A (T_in 0) (T_in 1) γ < α_in ∧
      deriv (outsidePolarCost r_A M N_out α_out lam_out) φ ≠
        (N_out * Real.sin (φ - lam_out)) /
            Real.sqrt (r_A ^ 2 + N_out ^ 2 - 2 * N_out * r_A * Real.cos (φ - lam_out)) +
          (α_out * M * Real.sin φ) /
            Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) ∧
      deriv (insidePolarCost r_A M N_in α_in lam_in) φ ≠
        (α_in * M * Real.sin φ) /
            Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
          (N_in * Real.sin (φ - lam_in)) /
            Real.sqrt (r_A ^ 2 + N_in ^ 2 - 2 * N_in * r_A * Real.cos (φ - lam_in)) := by
  let x_A : ℝ := 4
  let γ : ℝ := 4 / 5
  let α_out : ℝ := 1 / 4
  let α_in : ℝ := 3 / 4
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T_out : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![164 / 9, 20]
  let T_in : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![164 / 9, 8]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  let r_A : ℝ := (2 * γ / (1 - γ ^ 2)) * x_A
  let M : ℝ := apolloniusAttackerCenterDist x_A γ
  let N_out : ℝ := apolloniusTargetCenterDist x_A (T_out 0) (T_out 1) γ
  let lam_out : ℝ := apolloniusTargetAngle x_A (T_out 0) (T_out 1) γ
  let N_in : ℝ := apolloniusTargetCenterDist x_A (T_in 0) (T_in 1) γ
  let lam_in : ℝ := apolloniusTargetAngle x_A (T_in 0) (T_in 1) γ
  let φ : ℝ := Real.pi / 2
  have hparam : (0 : ℝ) < x_A ∧ (0 : ℝ) < γ ∧ γ < 1 ∧ (0 : ℝ) < α_out ∧ α_out < 1 ∧
      (0 : ℝ) < α_in ∧ α_in < 1 := by norm_num
  have hc : s.center = WithLp.toLp 2 ![164 / 9, 0] := by
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusCenter_symm_xAxis 4 (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hr_s : s.radius = r_A := by
    rw [EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis
        (by norm_num) (by norm_num) (by norm_num)]
  have hr_val : r_A = 160 / 9 := by dsimp [r_A, x_A, γ]; norm_num
  have hM_val : M = 128 / 9 := by dsimp [M, x_A, γ]; norm_num
  have hTout : s.radius < dist T_out s.center := by
    rw [hc, hr_s, hr_val, ← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp [T_out, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hTin : dist T_in s.center < s.radius := by
    rw [hc, hr_s, hr_val, ← sq_lt_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [T_in, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hTin_A : T_in ≠ A := by
    intro h; have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [T_in, A] at h1
  have hcrit_pos : 0 < criticalSpeedRatio x_A (T_in 0) (T_in 1) γ := by
    have hT_eq : targetPos (T_in 0) (T_in 1) = T_in := by
      ext i; fin_cases i <;> simp [T_in]
    have hball : targetPos (T_in 0) (T_in 1) ∈
        Metric.ball (daApolloniusCenter x_A γ) (daApolloniusRadius x_A γ) := by
      rw [Metric.mem_ball, hT_eq, ← daApolloniusCircle_center x_A (by norm_num) (by norm_num),
        ← daApolloniusCircle_radius (by norm_num) (by norm_num) (by norm_num),
        daApolloniusCircle_def, attackerPos_def, defenderPos_def]
      exact hTin
    exact (criticalSpeedRatio_pos_iff (by norm_num) (by norm_num) (by norm_num)).mpr hball
  have hcrit_lt : criticalSpeedRatio x_A (T_in 0) (T_in 1) γ < α_in := by
    simp only [T_in, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [criticalSpeedRatio_def, div_lt_iff₀ (by norm_num)]
    have hs1 : Real.sqrt ((4 + 164 / 9 : ℝ) ^ 2 + 8 ^ 2) < 213 / 9 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hs2 : 146 / 9 < Real.sqrt ((4 - 164 / 9 : ℝ) ^ 2 + 8 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [x_A, γ, α_in]; nlinarith
  have hN_out_val : N_out = 20 := by
    dsimp [N_out, T_out, x_A, γ]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by positivity)]
    norm_num
  have hN_in_val : N_in = 8 := by
    dsimp [N_in, T_in, x_A, γ]
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by positivity)]
    norm_num
  obtain ⟨hcos_out, hsin_out⟩ := apolloniusTargetCenterDist_mul_cos_sin x_A (T_out 0) (T_out 1) γ
  obtain ⟨hcos_in, hsin_in⟩ := apolloniusTargetCenterDist_mul_cos_sin x_A (T_in 0) (T_in 1) γ
  have hsin_lam_out : Real.sin (φ - lam_out) = 0 := by
    have h0 : N_out * Real.cos lam_out = 0 := by
      rw [← hcos_out]; simp [T_out, x_A, γ]; norm_num
    have hcos0 : Real.cos lam_out = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by rw [hN_out_val]; norm_num)
    simpa [φ, Real.sin_pi_div_two_sub] using hcos0
  have hcos_lam_out : Real.cos (φ - lam_out) = 1 := by
    have h1 : N_out * Real.sin lam_out = 20 := by
      rw [← hsin_out]; simp [T_out]
    have hsin1 : Real.sin lam_out = 1 := by rw [hN_out_val] at h1; linarith
    simpa [φ, Real.cos_pi_div_two_sub] using hsin1
  have hsin_lam_in : Real.sin (φ - lam_in) = 0 := by
    have h0 : N_in * Real.cos lam_in = 0 := by
      rw [← hcos_in]; simp [T_in, x_A, γ]; norm_num
    have hcos0 : Real.cos lam_in = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by rw [hN_in_val]; norm_num)
    simpa [φ, Real.sin_pi_div_two_sub] using hcos0
  have hcos_lam_in : Real.cos (φ - lam_in) = 1 := by
    have h1 : N_in * Real.sin lam_in = 8 := by
      rw [← hsin_in]; simp [T_in]
    have hsin1 : Real.sin lam_in = 1 := by rw [hN_in_val] at h1; linarith
    simpa [φ, Real.cos_pi_div_two_sub] using hsin1
  have hsin_φ : Real.sin φ = 1 := Real.sin_pi_div_two
  have hcos_φ : Real.cos φ = 0 := Real.cos_pi_div_two
  have hN_out_rad : r_A ^ 2 + N_out ^ 2 - 2 * N_out * r_A * Real.cos (φ - lam_out) ≠ 0 := by
    rw [hr_val, hN_out_val, hcos_lam_out]; norm_num
  have hN_in_rad : r_A ^ 2 + N_in ^ 2 - 2 * N_in * r_A * Real.cos (φ - lam_in) ≠ 0 := by
    rw [hr_val, hN_in_val, hcos_lam_in]; norm_num
  have hM_rad : r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ ≠ 0 := by
    rw [hr_val, hM_val, hcos_φ]; norm_num
  have hden_pos : 0 < Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) := by
    rw [Real.sqrt_pos, hr_val, hM_val, hcos_φ]; norm_num
  have hout_ne : deriv (outsidePolarCost r_A M N_out α_out lam_out) φ ≠
      (N_out * Real.sin (φ - lam_out)) /
          Real.sqrt (r_A ^ 2 + N_out ^ 2 - 2 * N_out * r_A * Real.cos (φ - lam_out)) +
        (α_out * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) := by
    rw [(hasDerivAt_outsidePolarCost hN_out_rad hM_rad).deriv, hsin_lam_out, hsin_φ]
    simp only [mul_zero, zero_div, zero_add]
    set q := (α_out * M * 1) / Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ)
    have hq_pos : 0 < q := by
      dsimp only [q]; refine div_pos ?_ hden_pos; rw [hM_val]; dsimp [α_out]; norm_num
    have hr1 : 1 < r_A := by rw [hr_val]; norm_num
    nlinarith
  have hin_ne : deriv (insidePolarCost r_A M N_in α_in lam_in) φ ≠
      (α_in * M * Real.sin φ) /
          Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ) -
        (N_in * Real.sin (φ - lam_in)) /
          Real.sqrt (r_A ^ 2 + N_in ^ 2 - 2 * N_in * r_A * Real.cos (φ - lam_in)) := by
    rw [(hasDerivAt_insidePolarCost hN_in_rad hM_rad).deriv, hsin_lam_in, hsin_φ]
    simp only [mul_zero, zero_div, sub_zero]
    set q := (α_in * M * 1) / Real.sqrt (r_A ^ 2 + M ^ 2 - 2 * M * r_A * Real.cos φ)
    have hq_pos : 0 < q := by
      dsimp only [q]; refine div_pos ?_ hden_pos; rw [hM_val]; dsimp [α_in]; norm_num
    have hr1 : 1 < r_A := by rw [hr_val]; norm_num
    nlinarith
  exact ⟨hparam, hr_s, hTout, hTin, hTin_A, hcrit_pos, hcrit_lt, hout_ne, hin_ne⟩

/-! ### Section VI Benchmark Examples -/

/-- Outside-circle benchmark scenario (`α = 1/4`, `γ = 4/5`, `A = (4, 0)`, `D = (-4, 0)`,
`T = (1/2, 4)`): verifies the Apollonius center `(164 / 9, 0)` and radius `160 / 9`, proves `T`
starts strictly outside the Apollonius circle, and verifies the global saddle-point
minimax/maximin equilibrium and nonzero sixth-order complex exponential polynomial
characterization. -/
theorem example1_outside_apollonius_benchmark :
    let x_A : ℝ := 4
    let γ : ℝ := 4 / 5
    let α : ℝ := 1 / 4
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
    let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 4]
    let s := EuclideanGeometry.apolloniusSphere A D γ
    s.center = WithLp.toLp 2 ![164 / 9, 0] ∧
      s.radius = 160 / 9 ∧
      s.radius < dist T s.center ∧
      (∃! IStar : EuclideanSpace ℝ (Fin 2),
        IStar ∈ s ∧
        IsSaddlePointOn (s : Set _) (s : Set _) (outsideAimpointPayoff x_A α T) IStar IStar ∧
        (∀ I ∈ s, outsideCartesianCost x_A (1 / 2) 4 α (IStar 0) (IStar 1) ≤
          outsideCartesianCost x_A (1 / 2) 4 α (I 0) (I 1))) ∧
      (∃ φStar ∈ Set.Ioc (-Real.pi) Real.pi,
        (interceptionSexticPoly (160 / 9) (apolloniusAttackerCenterDist 4 (4 / 5))
          (apolloniusTargetCenterDist 4 (1 / 2) 4 (4 / 5)) α
          (Complex.exp (apolloniusTargetAngle 4 (1 / 2) 4 (4 / 5) * Complex.I))).IsRoot
          (Complex.exp (φStar * Complex.I))) := by
  let x_A : ℝ := 4
  let γ : ℝ := 4 / 5
  let α : ℝ := 1 / 4
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 4]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  have hc : s.center = WithLp.toLp 2 ![164 / 9, 0] := by
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusCenter_symm_xAxis 4 (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hr : s.radius = 160 / 9 := by
    rw [EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hTout : s.radius < dist T s.center := by
    rw [hc, hr, ← sq_lt_sq₀ (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq]
    simp [T, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hTout' : EuclideanGeometry.apolloniusRadius A D γ <
      dist T (EuclideanGeometry.apolloniusCenter A D γ) := by
    simpa [s, EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusSphere_radius] using hTout
  have hT_not : T ∉ s := fun h ↦ hTout.ne' h
  obtain ⟨IStar, ⟨hI_mem, hI_min, hI_sad, hI_strict, -⟩, _⟩ :=
    exists_outsideOptimalInterception (x_A := 4) (γ := 4 / 5) (α := 1 / 4) (T := T)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hTout'
  obtain ⟨_, φStar, hφ_Ioc, _, _, _, hφ_root⟩ :=
    exists_outsideOptimalPolarAngle (x_A := 4) (x_T := 1 / 2) (y_T := 4)
      (γ := 4 / 5) (α := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hT_not
  refine ⟨hc, hr, hTout, ⟨IStar, ⟨hI_mem, hI_sad, hI_min⟩, ?_⟩, φStar, hφ_Ioc, ?_⟩
  · rintro J ⟨hJ_mem, hJ_sad, hJ_min⟩
    by_contra hne
    have hJT : J ≠ T := fun h ↦ hT_not (h ▸ hJ_mem)
    have hIStarT : IStar ≠ T := fun h ↦ hT_not (h ▸ hI_mem)
    have h1 := hI_strict J hJ_mem hne
    have h2 := outsideAimpointPayoff_le_diag (x_A := 4) (α := 1 / 4) (T := T)
      (by norm_num) hJT IStar
    have h3 : outsideAimpointPayoff 4 (1 / 4) T J J ≤
        outsideAimpointPayoff 4 (1 / 4) T IStar IStar := by
      rw [outsideAimpointPayoff_diag_eq_dist (by norm_num) hJT,
        outsideAimpointPayoff_diag_eq_dist (by norm_num) hIStarT,
        ← outsideCartesianCost_eq_dist, ← outsideCartesianCost_eq_dist]
      exact hJ_min IStar hI_mem
    have h3' : outsideAimpointPayoff 4 (1 / 4) T J IStar ≤
        outsideAimpointPayoff 4 (1 / 4) T IStar IStar := h2.trans h3
    exact h1.not_ge h3'
  · convert hφ_root using 2; norm_num

/-- Inside-circle benchmark scenario (`α = 1/2`, `γ = 93/100`, `A = (6, 0)`, `D = (-6, 0)`,
`T = (31/10, 27/10)`): verifies the Apollonius center `(111894 / 1351, 0)` and radius
`111600 / 1351`, proves `T` starts strictly inside the Apollonius circle, verifies
`0 < ᾱ < 1 / 2` (confirming Target survival with an explicit escaping aimpoint on `C_DA`), and
obtains the maximin equilibrium and sextic characterization. -/
theorem example2_inside_apollonius_benchmark :
    let x_A : ℝ := 6
    let γ : ℝ := 93 / 100
    let α : ℝ := 1 / 2
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
    let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![31 / 10, 27 / 10]
    let s := EuclideanGeometry.apolloniusSphere A D γ
    s.center = WithLp.toLp 2 ![111894 / 1351, 0] ∧
      s.radius = 111600 / 1351 ∧
      dist T s.center < s.radius ∧
      0 < criticalSpeedRatio 6 (31 / 10) (27 / 10) (93 / 100) ∧
      criticalSpeedRatio 6 (31 / 10) (27 / 10) (93 / 100) < α ∧
      (∃ v ∈ s, dist v T < α * dist v A) ∧
      (∃ IStar ∈ s, 0 < insideCartesianCost 6 (31 / 10) (27 / 10) α (IStar 0) (IStar 1) ∧
        (∀ u ∈ s, insideAimpointPayoff 6 α T IStar IStar ≤
          insideAimpointPayoff 6 α T u IStar)) ∧
      (∃ φStar ∈ Set.Ioc (-Real.pi) Real.pi,
        (interceptionSexticPoly (111600 / 1351) (apolloniusAttackerCenterDist 6 (93 / 100))
          (apolloniusTargetCenterDist 6 (31 / 10) (27 / 10) (93 / 100)) α
          (Complex.exp (apolloniusTargetAngle 6 (31 / 10) (27 / 10) (93 / 100) * Complex.I))).IsRoot
          (Complex.exp (φStar * Complex.I))) := by
  let x_A : ℝ := 6
  let γ : ℝ := 93 / 100
  let α : ℝ := 1 / 2
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![31 / 10, 27 / 10]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  have hc : s.center = WithLp.toLp 2 ![111894 / 1351, 0] := by
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusCenter_symm_xAxis 6 (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hr : s.radius = 111600 / 1351 := by
    rw [EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hTin : dist T s.center < s.radius := by
    rw [hc, hr, ← sq_lt_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [T, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hTin_da : dist T (daApolloniusCenter 6 (93 / 100)) <
      daApolloniusRadius 6 (93 / 100) := by
    rw [← daApolloniusCircle_center 6 (by norm_num) (by norm_num),
      ← daApolloniusCircle_radius (by norm_num) (by norm_num) (by norm_num),
      daApolloniusCircle_def, attackerPos_def, defenderPos_def]
    exact hTin
  have hT_not : T ∉ s := fun h ↦ hTin.ne h
  have hcrit_pos : 0 < criticalSpeedRatio 6 (31 / 10) (27 / 10) (93 / 100) :=
    (criticalSpeedRatio_pos_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by simpa [targetPos_def, Metric.mem_ball] using hTin_da)
  have hcrit_lt : criticalSpeedRatio 6 (31 / 10) (27 / 10) (93 / 100) < α := by
    rw [criticalSpeedRatio_def, div_lt_iff₀ (by norm_num)]
    have hs1 : Real.sqrt ((6 + 31 / 10 : ℝ) ^ 2 + (27 / 10) ^ 2) < 95 / 10 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hs2 : 39 / 10 < Real.sqrt ((6 - 31 / 10 : ℝ) ^ 2 + (27 / 10) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [α]; nlinarith
  obtain ⟨IStar, hI_esc, hI_pos, _, hbest, -⟩ :=
    exists_insideMaximinEquilibrium_of_criticalSpeedRatio_lt (x_A := 6) (γ := 93 / 100)
      (α := 1 / 2) (T := T) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hTin_da hcrit_lt
  have hesc_ex : ∃ v ∈ s, dist v T < α * dist v A := by
    refine ⟨IStar, hI_esc.1, ?_⟩
    have hcost := insideCartesianCost_eq_dist 6 T α IStar
    dsimp only [α, A, x_A] at hcost ⊢
    linarith
  obtain ⟨_, φStar, hφ_Ioc, _, _, _, hφ_root⟩ :=
    exists_insideOptimalPolarAngle (x_A := 6) (x_T := 31 / 10) (y_T := 27 / 10)
      (γ := 93 / 100) (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hT_not
  refine ⟨hc, hr, hTin, hcrit_pos, hcrit_lt, hesc_ex, ⟨IStar, hI_esc.1, hI_pos, hbest⟩,
    φStar, hφ_Ioc, ?_⟩
  convert hφ_root using 2; norm_num

/-- Non-optimal Attacker robustness benchmark (`α = 3/5`, `γ = 17/20`, `A = (10, 0)`,
`D = (-10, 0)`, `T = (3, 15/2)`): verifies `T` starts strictly inside the Apollonius circle,
verifies `0 < ᾱ < 3 / 5`, and establishes the game-theoretic robustness guarantee: if the Target
and Defender commit to the optimal inside aimpoint `I*`, then for ANY Attacker deviation
`u ∈ C_DA`, the resulting terminal separation is at least `J*` (strictly greater whenever
`u ≠ I*`). -/
theorem example3_robustness_nonoptimal_attacker :
    let x_A : ℝ := 10
    let γ : ℝ := 17 / 20
    let α : ℝ := 3 / 5
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
    let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
    let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 15 / 2]
    let s := EuclideanGeometry.apolloniusSphere A D γ
    dist T s.center < s.radius ∧
      0 < criticalSpeedRatio 10 3 (15 / 2) (17 / 20) ∧
      criticalSpeedRatio 10 3 (15 / 2) (17 / 20) < α ∧
      (∃ IStar ∈ s,
        0 < insideCartesianCost 10 3 (15 / 2) α (IStar 0) (IStar 1) ∧
        (∀ I ∈ s, insideCartesianCost 10 3 (15 / 2) α (I 0) (I 1) ≤
          insideCartesianCost 10 3 (15 / 2) α (IStar 0) (IStar 1)) ∧
        (∀ u ∈ s, insideCartesianCost 10 3 (15 / 2) α (IStar 0) (IStar 1) ≤
          insideAimpointPayoff 10 α T u IStar) ∧
        (∀ u ∈ s, u ≠ IStar →
          insideCartesianCost 10 3 (15 / 2) α (IStar 0) (IStar 1) <
            insideAimpointPayoff 10 α T u IStar)) := by
  let x_A : ℝ := 10
  let γ : ℝ := 17 / 20
  let α : ℝ := 3 / 5
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x_A, 0]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x_A, 0]
  let T : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 15 / 2]
  let s := EuclideanGeometry.apolloniusSphere A D γ
  have hc : s.center = WithLp.toLp 2 ![6890 / 111, 0] := by
    rw [EuclideanGeometry.apolloniusSphere_center,
      EuclideanGeometry.apolloniusCenter_symm_xAxis 10 (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hr : s.radius = 6800 / 111 := by
    rw [EuclideanGeometry.apolloniusSphere_radius,
      EuclideanGeometry.apolloniusRadius_symm_xAxis
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hTin : dist T s.center < s.radius := by
    rw [hc, hr, ← sq_lt_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
    simp [T, Fin.sum_univ_two, Real.dist_eq, sq_abs]; norm_num
  have hTin_da : dist T (daApolloniusCenter 10 (17 / 20)) <
      daApolloniusRadius 10 (17 / 20) := by
    rw [← daApolloniusCircle_center 10 (by norm_num) (by norm_num),
      ← daApolloniusCircle_radius (by norm_num) (by norm_num) (by norm_num),
      daApolloniusCircle_def, attackerPos_def, defenderPos_def]
    exact hTin
  have hT_not : T ∉ s := fun h ↦ hTin.ne h
  have hcrit_pos : 0 < criticalSpeedRatio 10 3 (15 / 2) (17 / 20) :=
    (criticalSpeedRatio_pos_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by simpa [targetPos_def, Metric.mem_ball] using hTin_da)
  have hcrit_lt : criticalSpeedRatio 10 3 (15 / 2) (17 / 20) < α := by
    rw [criticalSpeedRatio_def, div_lt_iff₀ (by norm_num)]
    have hs1 : Real.sqrt ((10 + 3 : ℝ) ^ 2 + (15 / 2) ^ 2) < 151 / 10 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hs2 : 102 / 10 < Real.sqrt ((10 - 3 : ℝ) ^ 2 + (15 / 2) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [α]; nlinarith
  obtain ⟨IStar, hI_esc, hI_pos, hI_max, hbest, hstrict_dev, -⟩ :=
    exists_insideMaximinEquilibrium_of_criticalSpeedRatio_lt (x_A := 10) (γ := 17 / 20)
      (α := 3 / 5) (T := T) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hTin_da hcrit_lt
  have hIStarT : IStar ≠ T := fun h ↦ hT_not (h ▸ hI_esc.1)
  have hdiag : insideAimpointPayoff 10 (3 / 5) T IStar IStar =
      insideCartesianCost 10 3 (15 / 2) (3 / 5) (IStar 0) (IStar 1) :=
    insideAimpointPayoff_diag_eq_insideCartesianCost hI_esc.2 hIStarT
  refine ⟨hTin, hcrit_pos, hcrit_lt, IStar, hI_esc.1, hI_pos, hI_max, fun u hu ↦ ?_,
    fun u hu hne ↦ ?_⟩
  · exact hdiag ▸ hbest u hu
  · exact hdiag ▸ hstrict_dev u hu hne

end Papers.arxiv_1502_02747
