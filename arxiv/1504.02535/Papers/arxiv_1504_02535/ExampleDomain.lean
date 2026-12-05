module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1504_02535.BlockDiagMetric

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Explicit Open-Domain Manifold of Example 1 (`arXiv:1504.02535v1`, Section 4)

Constructs the open connected 4-manifold `example1Domain ⊆ EuclideanSpace ℝ (Fin 4)` and the
Riemannian metric `example1Metric`, and computes exact coordinate-frame components for `R`, `S`,
`κ`, `∇R`, `g ∧ g`, `g ∧ S`, `S ∧ S`, and `∇S` (`main.tex:367–394`) under standard Lean axioms.

## Sign convention note

TauCeti's `CovariantDerivative.curvatureTensor` adopts J. M. Lee's convention
`R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` and `Ric(u, v) = tr(w ↦ R(w, u)v)`, which
carries the global sign flip `(R, S, κ) ↦ (-R, -S, -κ)` relative to Eisenhart's convention in
Section 4 of `arXiv:1504.02535v1`.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

noncomputable section
/-! ### 2. Example 1 Open Domain, Metric, and Curvature Components -/

section Example1

/-- Defining quartic polynomial for the open manifold domain of Example 1. -/
def example1Poly (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0) ^ 4 * (x 2) ^ 2 * (x 1) ^ 4 + (x 0) ^ 4 * (x 3) ^ 2 * (x 1) ^ 4 +
    2 * (x 0) ^ 4 * x 2 * x 3 * (x 1) ^ 4 - (x 0 + x 1) ^ 2 * (x 2) ^ 4 * (x 3) ^ 4

theorem example1Poly_def (x : EuclideanSpace ℝ (Fin 4)) :
    example1Poly x = (x 0) ^ 4 * (x 2) ^ 2 * (x 1) ^ 4 + (x 0) ^ 4 * (x 3) ^ 2 * (x 1) ^ 4 +
      2 * (x 0) ^ 4 * x 2 * x 3 * (x 1) ^ 4 - (x 0 + x 1) ^ 2 * (x 2) ^ 4 * (x 3) ^ 4 := by rfl

/-- Signed factor `(x¹)² (x²)² (x³ + x⁴) - (x¹ + x²) (x³)² (x⁴)²` appearing in Example 1. -/
def example1Denom (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0) ^ 2 * (x 1) ^ 2 * (x 2 + x 3) - (x 0 + x 1) * (x 2) ^ 2 * (x 3) ^ 2

theorem example1Denom_def (x : EuclideanSpace ℝ (Fin 4)) : example1Denom x =
    (x 0) ^ 2 * (x 1) ^ 2 * (x 2 + x 3) - (x 0 + x 1) * (x 2) ^ 2 * (x 3) ^ 2 := by rfl

theorem example1Poly_eq (x : EuclideanSpace ℝ (Fin 4)) : example1Poly x = example1Denom x *
    ((x 0) ^ 2 * (x 1) ^ 2 * (x 2 + x 3) + (x 0 + x 1) * (x 2) ^ 2 * (x 3) ^ 2) := by
  simp only [example1Poly, example1Denom]; ring

/-- Underlying open set `{x ∈ ℝ⁴ : x^i > 0, example1Poly x > 0}` for Example 1. -/
def example1Set : Set (EuclideanSpace ℝ (Fin 4)) := {x | (∀ i, 0 < x i) ∧ 0 < example1Poly x}

theorem isOpen_example1Set : IsOpen example1Set := by
  rw [show example1Set = (⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Ioi (0 : ℝ)) ∩
    (example1Poly ⁻¹' Set.Ioi (0 : ℝ)) from Set.ext fun x ↦ by simp [example1Set]]
  have hp : Continuous example1Poly := by
    have _ (i : Fin 4) : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x i :=
      (EuclideanSpace.proj i).continuous
    change Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ _; dsimp [example1Poly]; fun_prop
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous).inter (isOpen_Ioi.preimage hp)

/-- Open connected manifold domain `M ⊆ ℝ⁴` of Example 1. -/
def example1Domain : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨example1Set, isOpen_example1Set⟩

theorem mem_example1Domain (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ example1Domain ↔ (∀ i, 0 < x i) ∧ 0 < example1Poly x := Iff.rfl

theorem example1Domain_coord_pos (x : example1Domain) (i : Fin 4) : 0 < x.1 i := x.2.1 i

private theorem denom_pos_iff_phi {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : 0 < a ^ 2 * b ^ 2 * (c + d) - (a + b) * c ^ 2 * d ^ 2 ↔
      (a ^ 2 * b)⁻¹ + (a * b ^ 2)⁻¹ < (c ^ 2 * d)⁻¹ + (c * d ^ 2)⁻¹ := by
  have heq : a ^ 2 * b ^ 2 * (c + d) - (a + b) * c ^ 2 * d ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 *
      (((c ^ 2 * d)⁻¹ + (c * d ^ 2)⁻¹) - ((a ^ 2 * b)⁻¹ + (a * b ^ 2)⁻¹)) := by
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']; ring
  rw [heq, mul_pos_iff_of_pos_left (by positivity), sub_pos]

private theorem example1Denom_pos_of_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ example1Set) :
    0 < example1Denom x := by
  have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2; have h3 := hx.1 3; have hp := hx.2
  rw [example1Poly_eq] at hp; nlinarith [show 0 < (x 0) ^ 2 * (x 1) ^ 2 * (x 2 + x 3) +
    (x 0 + x 1) * (x 2) ^ 2 * (x 3) ^ 2 by positivity]

private theorem mem_example1Set_of_pos_denom {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ i, 0 < x i) (hd : 0 < example1Denom x) : x ∈ example1Set := by
  have := hx 0; have := hx 1; have := hx 2; have := hx 3
  refine ⟨hx, ?_⟩; rw [example1Poly_eq]; exact mul_pos hd (by positivity)

theorem example1Denom_pos (x : example1Domain) : 0 < example1Denom x.1 :=
  example1Denom_pos_of_mem x.2

theorem example1Denom_ne_zero (x : example1Domain) : example1Denom x.1 ≠ 0 :=
  (example1Denom_pos x).ne'

/-- Explicit witness point `(2, 2, 1, 1)` inside `example1Domain`. -/
def example1Witness : example1Domain := ⟨WithLp.toLp 2 ![2, 2, 1, 1],
  mem_example1Set_of_pos_denom (fun i ↦ by fin_cases i <;> norm_num)
    (by change 0 < (2 : ℝ) ^ 2 * 2 ^ 2 * (1 + 1) - (2 + 2) * 1 ^ 2 * 1 ^ 2; norm_num)⟩

@[simp] theorem example1Witness_val (i : Fin 4) :
    example1Witness.1 i = ![2, 2, 1, 1] i := by rfl

private theorem example1_joined_witness {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ example1Set) :
    JoinedIn example1Set x example1Witness.1 := by
  have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2; have h3 := hx.1 3
  let y : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![max (x 0) 2, max (x 1) 2, min (x 2) 1, min (x 3) 1]
  have jseg {p q : EuclideanSpace ℝ (Fin 4)} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
      (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ r : Fin 4 → ℝ, (∀ i, r i = (1 - u) * p i + u * q i) →
        (∀ i, 0 < r i) → (r 0 ^ 2 * r 1)⁻¹ + (r 0 * r 1 ^ 2)⁻¹ <
          (r 2 ^ 2 * r 3)⁻¹ + (r 2 * r 3 ^ 2)⁻¹) : JoinedIn example1Set p q :=
    JoinedIn.ofLine (f := fun u : ℝ ↦ (1 - u) • p + u • q) (Continuous.continuousOn (by fun_prop))
      (by simp) (by simp) (by
        rintro _ ⟨u, hu, rfl⟩
        have hpos (i : Fin 4) : 0 < ((1 - u) • p + u • q) i := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · simp [hp i]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) (hp i).le)
              (mul_pos hu0 (hq i))
        exact mem_example1Set_of_pos_denom hpos ((denom_pos_iff_phi (hpos 0) (hpos 1) (hpos 2)
          (hpos 3)).2 (h u hu _ (fun i ↦ by simp [PiLp.add_apply, PiLp.smul_apply]) hpos)))
  have pmono {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbd : b ≤ d) :
      (c ^ 2 * d)⁻¹ + (c * d ^ 2)⁻¹ ≤ (a ^ 2 * b)⁻¹ + (a * b ^ 2)⁻¹ := by
    have := ha.trans_le hac; have := hb.trans_le hbd; gcongr
  have hypos : ∀ i : Fin 4, 0 < y i := fun i ↦ by fin_cases i <;> dsimp [y] <;> positivity
  have hdx := (denom_pos_iff_phi h0 h1 h2 h3).1 (example1Denom_pos_of_mem hx)
  refine JoinedIn.trans (jseg hx.1 hypos fun u hu r hr hpos ↦ ?_)
      (jseg hypos (fun i ↦ example1Witness.2.1 i) fun u hu r hr hpos ↦ ?_)
  · have hm (i : Fin 4) (hi : x i ≤ y i) : x i ≤ r i := by rw [hr]; nlinarith [hu.1, hu.2]
    have hM (i : Fin 4) (hi : y i ≤ x i) : r i ≤ x i := by rw [hr]; nlinarith [hu.1, hu.2]
    exact lt_of_le_of_lt (pmono h0 h1 (hm 0 (le_max_left _ 2)) (hm 1 (le_max_left _ 2)))
      (lt_of_lt_of_le hdx (pmono (hpos 2) (hpos 3) (hM 2 (min_le_left _ 1))
        (hM 3 (min_le_left _ 1))))
  · have hm (i : Fin 4) {c : ℝ} (hy : c ≤ y i) (hw : example1Witness.1 i = c) : c ≤ r i := by
      rw [hr, hw]; nlinarith [hu.1, hu.2]
    have hM (i : Fin 4) {c : ℝ} (hy : y i ≤ c) (hw : example1Witness.1 i = c) : r i ≤ c := by
      rw [hr, hw]; nlinarith [hu.1, hu.2]
    have h1 := pmono (by norm_num) (by norm_num) (hm 0 (le_max_right _ 2 : 2 ≤ y 0) rfl)
      (hm 1 (le_max_right _ 2 : 2 ≤ y 1) rfl)
    have h2 := pmono (hpos 2) (hpos 3) (hM 2 (min_le_right _ 1 : y 2 ≤ 1) rfl)
      (hM 3 (min_le_right _ 1 : y 3 ≤ 1) rfl)
    norm_num at h1 h2; simp only [mul_inv] at h1 h2 ⊢; linarith

instance pathConnectedSpace_example1Domain : PathConnectedSpace example1Domain := by
  change PathConnectedSpace ↥example1Set; rw [← isPathConnected_iff_pathConnectedSpace]
  exact ⟨example1Witness.1, example1Witness.2, fun _ hx ↦ (example1_joined_witness hx).symm⟩

theorem connectedSpace_example1Domain : ConnectedSpace example1Domain := inferInstance

theorem preconnectedSpace_example1Domain : PreconnectedSpace example1Domain := inferInstance

/-- Metric weights `(x², x¹, x⁴, x³)` for the diagonal metric of Example 1. -/
def example1Weights (i : Fin 4) (x : example1Domain) : ℝ := ![x.1 1, x.1 0, x.1 3, x.1 2] i

theorem example1Weights_apply (i : Fin 4) (x : example1Domain) :
    example1Weights i x = ![x.1 1, x.1 0, x.1 3, x.1 2] i := by rfl

theorem contMDiff_example1Weights (i : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (example1Weights i) := by
  fin_cases i <;> exact (EuclideanSpace.proj _).contDiff.contMDiff.comp
    (contMDiff_subtype_val (I := 𝓡 4) (U := example1Domain))

theorem example1Weights_ne_zero (i : Fin 4) (x : example1Domain) :
    example1Weights i x ≠ 0 := by fin_cases i <;> exact (example1Domain_coord_pos x _).ne'

/-- Explicit semi-Riemannian (in fact Riemannian) metric of Example 1 on `example1Domain`. -/
def example1Metric : ContMDiffNondegenerateMetric (I := 𝓡 4) (M := example1Domain) :=
  diagMetric example1Domain example1Weights contMDiff_example1Weights example1Weights_ne_zero

theorem example1Metric_def : example1Metric = diagMetric example1Domain example1Weights
    contMDiff_example1Weights example1Weights_ne_zero := by rfl

@[simp] theorem example1Metric_apply_coordVec (x : example1Domain) (i j : Fin 4) :
    example1Metric x (coordVec example1Domain i x) (coordVec example1Domain j x) =
      if i = j then example1Weights i x else 0 :=
  diagMetric_apply_coordVec example1Domain example1Weights contMDiff_example1Weights
    example1Weights_ne_zero x i j

/-- Christoffel symbols `Γ^m_{ij}` for `example1Metric`. -/
def example1Christoffel (x : example1Domain) (i j m : Fin 4) : ℝ :=
  match i, j, m with
  | 0, 1, 0 | 1, 0, 0 => (2 * x.1 1)⁻¹ | 1, 1, 0 => -(2 * x.1 1)⁻¹
  | 0, 0, 1 => -(2 * x.1 0)⁻¹ | 0, 1, 1 | 1, 0, 1 => (2 * x.1 0)⁻¹
  | 2, 3, 2 | 3, 2, 2 => (2 * x.1 3)⁻¹ | 3, 3, 2 => -(2 * x.1 3)⁻¹
  | 2, 2, 3 => -(2 * x.1 2)⁻¹ | 2, 3, 3 | 3, 2, 3 => (2 * x.1 2)⁻¹
  | _, _, _ => 0

private theorem example1Christoffel_eq (x : example1Domain) (i j m : Fin 4) :
    example1Christoffel x i j m =
      if i.1 / 2 = 0 ∧ j.1 / 2 = 0 ∧ m.1 / 2 = 0 then swapProdG 0 1 x i j m
      else if i.1 / 2 = 1 ∧ j.1 / 2 = 1 ∧ m.1 / 2 = 1 then swapProdG 2 3 x i j m else 0 := by
  have b0 := (isBlock2_pair (n := 4) (p := 0) (q := 1) rfl rfl).2.2
  have b1 := (isBlock2_pair (n := 4) (p := 2) (q := 3) rfl rfl).2.2
  split_ifs with h0 h1
  · rcases b0 _ h0.1 with rfl | rfl <;> rcases b0 _ h0.2.1 with rfl | rfl <;>
      rcases b0 _ h0.2.2 with rfl | rfl <;> simp [example1Christoffel, swapProdG_def]
  · rcases b1 _ h1.1 with rfl | rfl <;> rcases b1 _ h1.2.1 with rfl | rfl <;>
      rcases b1 _ h1.2.2 with rfl | rfl <;> simp [example1Christoffel, swapProdG_def]
  · dsimp only [example1Christoffel]; split <;> first
      | exact absurd ⟨rfl, rfl, rfl⟩ h0 | exact absurd ⟨rfl, rfl, rfl⟩ h1 | rfl

private theorem example1Christoffel_block (x : example1Domain) (i j m : Fin 4)
    (h : example1Christoffel x i j m ≠ 0) : i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = m.1 / 2 := by
  rw [example1Christoffel_eq] at h; split_ifs at h with h0 h1
  exacts [⟨h0.1.trans h0.2.1.symm, h0.1.trans h0.2.2.symm⟩,
    ⟨h1.1.trans h1.2.1.symm, h1.1.trans h1.2.2.symm⟩, absurd rfl h]

private theorem contMDiff_example1Christoffel (i j m : Fin 4) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y ↦ example1Christoffel y i j m) := by
  have hp (k : Fin 4) (y : example1Domain) := (example1Domain_coord_pos y k).ne'
  simp_rw [example1Christoffel_eq]; split_ifs
  exacts [contMDiff_swapProdG 0 1 (hp 0) (hp 1) i j m,
    contMDiff_swapProdG 2 3 (hp 2) (hp 3) i j m, contMDiff_const]

private theorem diagChristoffel_example1 (x : example1Domain) (i j m : Fin 4) :
    diagChristoffel example1Domain example1Weights x i j m = example1Christoffel x i j m := by
  have hw (k : Fin 4) : example1Weights k = fun y ↦ y.1 (![1, 0, 3, 2] k) := by
    fin_cases k <;> rfl
  rw [example1Christoffel_eq]; split_ifs with h0 h1
  · exact diagChristoffel_swapProdG example1Weights (p := 0) (q := 1) (by decide) rfl rfl x
      ((isBlock2_pair rfl rfl).2.2 _ h0.1) ((isBlock2_pair rfl rfl).2.2 _ h0.2.1)
      ((isBlock2_pair rfl rfl).2.2 _ h0.2.2)
  · exact diagChristoffel_swapProdG example1Weights (p := 2) (q := 3) (by decide) rfl rfl x
      ((isBlock2_pair rfl rfl).2.2 _ h1.1) ((isBlock2_pair rfl rfl).2.2 _ h1.2.1)
      ((isBlock2_pair rfl rfl).2.2 _ h1.2.2)
  · refine diagChristoffel_off_block example1Weights (fun y k p hpk ↦ ?_) x fun ⟨hij, him⟩ ↦ ?_
    · rw [hw, mvfderiv_coord_coordVec]
      simp [show p ≠ ![1, 0, 3, 2] k from fun h ↦ hpk (by fin_cases k <;> simp_all)]
    · rcases (by omega : i.1 / 2 = 0 ∨ i.1 / 2 = 1) with hb | hb
      · exact h0 ⟨hb, hij.symm.trans hb, him.symm.trans hb⟩
      · exact h1 ⟨hb, hij.symm.trans hb, him.symm.trans hb⟩

theorem leviCivitaConnection_example1Metric_coordVec (x : example1Domain) (i j : Fin 4) :
    example1Metric.leviCivitaConnection (coordVec example1Domain j) x
        (coordVec example1Domain i x) =
      ∑ m : Fin 4, example1Christoffel x i j m • coordVec example1Domain m x := by
  rw [example1Metric_def, leviCivitaConnection_diagMetric_coordVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [diagChristoffel_example1]

private theorem example1Christoffel_deriv_block (x : example1Domain) (i j m p : Fin 4)
    (hp : p.1 / 2 ≠ i.1 / 2) : mvfderiv (𝓡 4) (fun y ↦ example1Christoffel y i j m) x
      (coordVec example1Domain p x) = 0 := by
  have hpos (k : Fin 4) (y : example1Domain) := (example1Domain_coord_pos y k).ne'
  simp_rw [example1Christoffel_eq]; split_ifs with h0 h1
  · exact mvfderiv_swapProdG_off 0 1 (hpos 0) (hpos 1) x
      (by rintro rfl; exact hp h0.1.symm) (by rintro rfl; exact hp h0.1.symm) i j m
  · exact mvfderiv_swapProdG_off 2 3 (hpos 2) (hpos 3) x
      (by rintro rfl; exact hp h1.1.symm) (by rintro rfl; exact hp h1.1.symm) i j m
  · rw [mvfderiv_const, _root_.zero_apply]

private theorem example1_riemann_diag_pair (x : example1Domain) {p q : Fin 4}
    (hpq : (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 3)) : evalCovTensor0 (riemannField example1Metric x)
      ![coordVec example1Domain p x, coordVec example1Domain q x, coordVec example1Domain p x,
        coordVec example1Domain q x] = -(x.1 p + x.1 q) / (4 * x.1 p * x.1 q) := by
  rw [example1Metric_def]; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact riemann_swapProdBlock contMDiff_example1Christoffel
      leviCivitaConnection_example1Metric_coordVec x (by decide)
      (example1Domain_coord_pos x _).ne' (example1Domain_coord_pos x _).ne' rfl
      (by ext y; simp only [example1Christoffel, pow_one])
      (by ext y; simp only [example1Christoffel, pow_one, Pi.neg_apply]) ⟨rfl, rfl, rfl, rfl⟩
      (fun m _ _ ↦ by fin_cases m <;> simp_all [example1Christoffel])

private theorem example1_riemann_offblock (x : example1Domain) {u v s t : Fin 4}
    (h : ¬(u.1 / 2 = v.1 / 2 ∧ u.1 / 2 = s.1 / 2 ∧ u.1 / 2 = t.1 / 2)) :
    evalCovTensor0 (riemannField example1Metric x) ![coordVec example1Domain u x,
      coordVec example1Domain v x, coordVec example1Domain s x,
      coordVec example1Domain t x] = 0 := by
  rw [example1Metric_def]; exact evalCovTensor0_riemannField_block_vanish
    contMDiff_example1Christoffel leviCivitaConnection_example1Metric_coordVec
    example1Christoffel_block example1Christoffel_deriv_block x h

/-- Exact Riemann curvature tensor components `R(e_a, e_b, e_c, e_d)` of `example1Metric`
under TauCeti's Lee sign convention (`R_Lee = -R_paper`). -/
theorem evalCovTensor0_riemannField_example1 (x : example1Domain) (a b c d : Fin 4) :
    evalCovTensor0 (riemannField example1Metric x)
        ![coordVec example1Domain a x, coordVec example1Domain b x,
          coordVec example1Domain c x, coordVec example1Domain d x] =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then
        if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then
          if a = c then -(x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)
          else (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)
        else 0
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then
        if (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2) then
          if a = c then -(x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3)
          else (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3)
        else 0
      else 0 := by
  by_cases hblk : a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2
  · rcases (by omega : a.1 / 2 = 0 ∨ a.1 / 2 = 1) with hb0 | hb1
    · have hn : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb0
      rw [riemann_block2_match example1Metric x (p := 0) (q := 1) (isBlock2_pair rfl rfl)
        (negval := (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)) (by ring)
        (example1_riemann_diag_pair x (Or.inl ⟨rfl, rfl⟩))
        ⟨hb0, hblk.1.symm.trans hb0, hblk.2.1.symm.trans hb0, hblk.2.2.symm.trans hb0⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    · have hn : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb1
      rw [riemann_block2_match example1Metric x (p := 2) (q := 3) (isBlock2_pair rfl rfl)
        (negval := (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3)) (by ring)
        (example1_riemann_diag_pair x (Or.inr ⟨rfl, rfl⟩))
        ⟨hb1, hblk.1.symm.trans hb1, hblk.2.1.symm.trans hb1, hblk.2.2.symm.trans hb1⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  · rw [example1_riemann_offblock x hblk]; symm; split_ifs with h1 h2 _ h4 h5 <;> first
      | rfl | exact False.elim (hblk (block2_quad_of_pairs (p := 0) (q := 1) rfl h1 h2))
      | exact False.elim (hblk (block2_quad_of_pairs (p := 2) (q := 3) rfl h4 h5))

/-- Diagonal Ricci tensor components `S(e_i, e_i)` of `example1Metric`. -/
def example1RicciDiag (x : example1Domain) (i : Fin 4) : ℝ :=
  ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
    (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3), (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)] i

/-- Exact Ricci tensor components `S(e_a, e_b)` of `example1Metric` under TauCeti's Lee
sign convention (`S_Lee = -S_paper`). -/
theorem evalCovTensor0_ricciField_example1 (x : example1Domain) (a b : Fin 4) :
    evalCovTensor0 (ricciField example1Metric x)
        ![coordVec example1Domain a x, coordVec example1Domain b x] =
      if a = b then
        ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
          (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3), (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)] a
      else 0 := by
  have hrb : RiemannBlockVanish example1Metric := fun y _ _ _ _ h ↦ example1_riemann_offblock y h
  rw [example1Metric_def] at hrb ⊢; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have d01 := ricci_block2_diag hrb x (isBlock2_pair (p := 0) (q := 1) rfl rfl)
    have d23 := ricci_block2_diag hrb x (isBlock2_pair (p := 2) (q := 3) rfl rfl)
    have r01 := example1_riemann_diag_pair x (Or.inl ⟨rfl, rfl⟩)
    have r23 := example1_riemann_diag_pair x (Or.inr ⟨rfl, rfl⟩)
    rw [example1Metric_def] at r01 r23; have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
    · rw [d01.1, r01]; simp [example1Weights]; field_simp [hx 0, hx 1]; ring
    · rw [d01.2, r01]; simp [example1Weights]; field_simp [hx 0, hx 1]; ring
    · rw [d23.1, r23]; simp [example1Weights]; field_simp [hx 2, hx 3]; ring
    · rw [d23.2, r23]; simp [example1Weights]; field_simp [hx 2, hx 3]; ring
  · simp only [hab, ↓reduceIte]; exact ricci_block2_off hrb x hab

/-- Exact scalar curvature `κ` of `example1Metric` under TauCeti's Lee sign convention
(`κ_Lee = -κ_paper`). -/
theorem scalarCurv_example1 (x : example1Domain) : scalarCurv example1Metric x =
    (x.1 0 + x.1 1) / (2 * x.1 0 ^ 2 * x.1 1 ^ 2) +
      (x.1 2 + x.1 3) / (2 * x.1 2 ^ 2 * x.1 3 ^ 2) := by
  rw [example1Metric_def, scalarCurv_diag, ← example1Metric_def, Fin.sum_univ_four]
  have hr (i : Fin 4) : evalCovTensor0 (ricciField example1Metric x)
      ![coordVec example1Domain i x, coordVec example1Domain i x] = example1RicciDiag x i := by
    rw [evalCovTensor0_ricciField_example1]; simp only [↓reduceIte]; rfl
  simp_rw [hr]; have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  change (x.1 1)⁻¹ * _ + (x.1 0)⁻¹ * _ + (x.1 3)⁻¹ * _ + (x.1 2)⁻¹ * _ = _
  dsimp [example1RicciDiag]; field_simp [hx 0, hx 1, hx 2, hx 3]; ring

private theorem example1_riemann_deriv_helper (x : example1Domain) (p q r s t : Fin 4)
    (_hpq : p.1 / 2 = q.1 / 2) (_hpr : p.1 / 2 = r.1 / 2) (_hps : p.1 / 2 = s.1 / 2)
    (ht : t.1 / 2 ≠ p.1 / 2) : mvfderiv (𝓡 4) (fun z ↦ evalCovTensor0 (riemannField
      example1Metric z) ![coordVec example1Domain p z, coordVec example1Domain q z,
      coordVec example1Domain r z, coordVec example1Domain s z]) x
      (coordVec example1Domain t x) = 0 := by
  have hp (k : Fin 4) (y : example1Domain) := (example1Domain_coord_pos y k).ne'
  have hne {k : Fin 4} (hk : k.1 / 2 = p.1 / 2) : t ≠ k := fun h ↦ ht (h ▸ hk)
  have hoff {u v : Fin 4} (hu : t ≠ u) (hv : t ≠ v) :=
    mvfderiv_swapProd_curv_off x u v t (hp u) (hp v) hu hv
  have hneg {u v : Fin 4} (hu : t ≠ u) (hv : t ≠ v) : mvfderiv (𝓡 4) (fun z : example1Domain ↦
      -(z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) x (coordVec example1Domain t x) = 0 := by
    rw [show (fun z : example1Domain ↦ -(z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) =
        -(fun z ↦ (z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) from funext fun _ ↦ by
      simp only [Pi.neg_apply]; ring, mvfderiv_neg, _root_.neg_apply, hoff hu hv, neg_zero]
  simp_rw [evalCovTensor0_riemannField_example1]; split_ifs with h1 _ _ h4
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hneg (hne rfl) (hne rfl)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hoff (hne rfl) (hne rfl)
  · rw [mvfderiv_const, _root_.zero_apply]
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hneg (hne rfl) (hne rfl)
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hoff (hne rfl) (hne rfl)
  · rw [mvfderiv_const, _root_.zero_apply]
  · rw [mvfderiv_const, _root_.zero_apply]

/-- Exact covariant derivative components `(∇R)(e_a, e_b, e_c, e_d, e_e)` of `example1Metric`
under TauCeti's Lee sign convention (`(∇R)_Lee = -(∇R)_paper`). -/
theorem evalCovTensor0_covDerivField_riemannField_example1
    (x : example1Domain) (a b c d e : Fin 4) :
    evalCovTensor0 (covDerivField example1Metric (riemannField example1Metric) x)
        ![coordVec example1Domain a x, coordVec example1Domain b x,
          coordVec example1Domain c x, coordVec example1Domain d x,
          coordVec example1Domain e x] =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then
        if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then
          if e = 0 then if a = c then (x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
            else -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
          else if e = 1 then if a = c then (2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2)
            else -(2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2) else 0
        else 0
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then
        if (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2) then
          if e = 2 then if a = c then (x.1 2 + 2 * x.1 3) / (4 * x.1 2 ^ 2 * x.1 3)
            else -(x.1 2 + 2 * x.1 3) / (4 * x.1 2 ^ 2 * x.1 3)
          else if e = 3 then if a = c then (2 * x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)
            else -(2 * x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2) else 0
        else 0
      else 0 := by
  have hpos (k : Fin 4) (y : example1Domain) := (example1Domain_coord_pos y k).ne'
  by_cases hblk : a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2 ∧ a.1 / 2 = e.1 / 2
  · rcases (by omega : a.1 / 2 = 0 ∨ a.1 / 2 = 1) with hb0 | hb1
    · have hn : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb0
      rw [covDeriv_riemann_swapProdBlock_match example1Metric
        leviCivitaConnection_example1Metric_coordVec x (p := 0) (q := 1) (isBlock2_pair rfl rfl)
        (hpos 0) (hpos 1) (funext fun y ↦ example1_riemann_diag_pair y (Or.inl ⟨rfl, rfl⟩))
        (fun y _ _ _ _ h ↦ example1_riemann_offblock y h) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ⟨hb0, hblk.1.symm.trans hb0, hblk.2.1.symm.trans hb0, hblk.2.2.1.symm.trans hb0,
          hblk.2.2.2.symm.trans hb0⟩, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    · have hn : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb1
      rw [covDeriv_riemann_swapProdBlock_match example1Metric
        leviCivitaConnection_example1Metric_coordVec x (p := 2) (q := 3) (isBlock2_pair rfl rfl)
        (hpos 2) (hpos 3) (funext fun y ↦ example1_riemann_diag_pair y (Or.inr ⟨rfl, rfl⟩))
        (fun y _ _ _ _ h ↦ example1_riemann_offblock y h) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ⟨hb1, hblk.1.symm.trans hb1, hblk.2.1.symm.trans hb1, hblk.2.2.1.symm.trans hb1,
          hblk.2.2.2.symm.trans hb1⟩, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  · rw [evalCovTensor0_covDerivField_riemannField_block_vanish example1Metric
      leviCivitaConnection_example1Metric_coordVec example1Christoffel_block
      (fun y _ _ _ _ h ↦ example1_riemann_offblock y h) example1_riemann_deriv_helper x hblk]
    symm; rw [ite_block2_pair_zero (p := 2) (q := 3) rfl hblk,
      ite_block2_pair_zero (p := 0) (q := 1) rfl hblk]

/-- Exact Kulkarni-Nomizu product `(g ∧ g)` components of `example1Metric`. -/
theorem evalCovTensor0_kulkarniNomizu_metric_metric_example1 (x : example1Domain)
    (a b c d : Fin 4) : evalCovTensor0 (kulkarniNomizuTensor0 (metricField example1Metric)
      (metricField example1Metric) x) ![coordVec example1Domain a x, coordVec example1Domain b x,
      coordVec example1Domain c x, coordVec example1Domain d x] =
      (if a = d ∧ b = c then 2 * example1Weights a x * example1Weights b x else 0) -
        (if a = c ∧ b = d then 2 * example1Weights a x * example1Weights b x else 0) := by
  rw [evalCovTensor0_kulkarniNomizuTensor0_diag example1Domain (A := metricField example1Metric)
    (B := metricField example1Metric) x (fun i ↦ example1Weights i x)
    (fun i ↦ example1Weights i x) (fun _ _ ↦ by simp [evalCovTensor0_metricField])
    (fun _ _ ↦ by simp [evalCovTensor0_metricField]) a b c d]; congr 1 <;> split_ifs <;> ring

/-- Exact Kulkarni-Nomizu product `(g ∧ S)` components of `example1Metric`. -/
theorem evalCovTensor0_kulkarniNomizu_metric_ricci_example1
    (x : example1Domain) (a b c d : Fin 4) :
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField example1Metric)
        (ricciField example1Metric) x) ![coordVec example1Domain a x, coordVec example1Domain b x,
          coordVec example1Domain c x, coordVec example1Domain d x] =
      let σ : Fin 4 → ℝ :=
        ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
          (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3), (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)]
      (if a = d ∧ b = c then example1Weights a x * σ b + example1Weights b x * σ a else 0) -
        (if a = c ∧ b = d then example1Weights a x * σ b + example1Weights b x * σ a else 0) :=
  evalCovTensor0_kulkarniNomizuTensor0_diag example1Domain (A := metricField example1Metric)
    (B := ricciField example1Metric) x (fun i ↦ example1Weights i x) _
    (fun _ _ ↦ by simp [evalCovTensor0_metricField]) (evalCovTensor0_ricciField_example1 x)
    a b c d

/-- Exact Kulkarni-Nomizu product `(S ∧ S)` components of `example1Metric`. -/
theorem evalCovTensor0_kulkarniNomizu_ricci_ricci_example1
    (x : example1Domain) (a b c d : Fin 4) :
    evalCovTensor0 (kulkarniNomizuTensor0 (ricciField example1Metric)
        (ricciField example1Metric) x) ![coordVec example1Domain a x, coordVec example1Domain b x,
          coordVec example1Domain c x, coordVec example1Domain d x] =
      let σ : Fin 4 → ℝ :=
        ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
          (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3), (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)]
      (if a = d ∧ b = c then 2 * σ a * σ b else 0) -
        (if a = c ∧ b = d then 2 * σ a * σ b else 0) := by
  let σ : Fin 4 → ℝ :=
    ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
      (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3), (x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 2)]
  rw [evalCovTensor0_kulkarniNomizuTensor0_diag example1Domain (A := ricciField example1Metric)
    (B := ricciField example1Metric) x σ σ (evalCovTensor0_ricciField_example1 x)
    (evalCovTensor0_ricciField_example1 x) a b c d]; congr 1 <;> split_ifs <;> ring

private theorem example1RicciDiag_deriv_pair (x : example1Domain) (a c : Fin 4) :
    mvfderiv (𝓡 4) (fun y ↦ example1RicciDiag y a) x (coordVec example1Domain c x) =
      let q := ![1, 0, 3, 2] a
      (if c = a then -(x.1 a + 2 * x.1 q) / (4 * x.1 a ^ 3 * x.1 q) else 0) +
        (if c = q then -(4 * x.1 a * x.1 q ^ 2)⁻¹ else 0) := by
  have hp : ∀ {p q : Fin 4}, p ≠ q → mvfderiv (𝓡 4) (fun y : example1Domain ↦
      (y.1 p + y.1 q) / (4 * y.1 p ^ 2 * y.1 q)) x (coordVec example1Domain c x) =
      (if c = p then -(x.1 p + 2 * x.1 q) / (4 * x.1 p ^ 3 * x.1 q) else 0) +
        (if c = q then -(4 * x.1 p * x.1 q ^ 2)⁻¹ else 0) := fun {p q} hpq ↦ by
    have hsplit : (fun y : example1Domain ↦ (y.1 p + y.1 q) / (4 * y.1 p ^ 2 * y.1 q)) =
        (fun y ↦ (4 * y.1 p ^ 1)⁻¹) * (fun y ↦ (1 * y.1 q ^ 1)⁻¹) +
          (fun y ↦ (4 * y.1 p ^ 2)⁻¹) := funext fun y ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, one_mul, pow_one]
      field_simp [(example1Domain_coord_pos y p).ne', (example1Domain_coord_pos y q).ne']
    have hp_nz := (example1Domain_coord_pos x p).ne'
    have hq_nz := (example1Domain_coord_pos x q).ne'
    have hm (d : ℝ) (hd : d ≠ 0) (m : ℕ) (k : Fin 4) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ)
        (fun y : example1Domain ↦ (d * y.1 k ^ m)⁻¹) x := ((contMDiff_inv_const_mul_pow d m k
      (fun y ↦ (example1Domain_coord_pos y k).ne') hd) x).mdifferentiableAt (by simp)
    have hm1 := hm 4 (by norm_num) 1 p; have hm2 := hm 1 (by norm_num) 1 q
    rw [hsplit, mvfderiv_add (hm1.mul hm2) (hm 4 (by norm_num) 2 p), _root_.add_apply,
      mvfderiv_mul hm1 hm2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, mvfderiv_inv_const_mul_pow_coordVec 4 (by norm_num) 1 (by norm_num) p c hp_nz,
      mvfderiv_inv_const_mul_pow_coordVec 1 (by norm_num) 1 (by norm_num) q c hq_nz,
      mvfderiv_inv_const_mul_pow_coordVec 4 (by norm_num) 2 (by norm_num) p c hp_nz]
    by_cases hcp : c = p <;> by_cases hcq : c = q
    · exact absurd (hcp.symm.trans hcq) hpq
    · subst hcp; simp [hcq]; field_simp [hp_nz, hq_nz]; ring
    · subst hcq; simp [hcp]; ring
    · simp [hcp, hcq]
  rw [show (fun y ↦ example1RicciDiag y a) = fun y ↦ (y.1 a + y.1 (![1, 0, 3, 2] a)) /
    (4 * y.1 a ^ 2 * y.1 (![1, 0, 3, 2] a)) from funext fun y ↦ by
    fin_cases a <;> simp [example1RicciDiag] <;> ring]
  exact hp (by fin_cases a <;> decide)

/-- Exact covariant derivative components `(∇S)(e_a, e_b, e_c)` of `example1Metric` under
TauCeti's Lee sign convention (`(∇S)_Lee = -(∇S)_paper`). -/
theorem evalCovTensor0_covDerivField_ricciField_example1 (x : example1Domain) (a b c : Fin 4) :
    evalCovTensor0 (covDerivField example1Metric (ricciField example1Metric) x)
        ![coordVec example1Domain a x, coordVec example1Domain b x,
          coordVec example1Domain c x] =
      if a = b ∧ c.1 / 2 = a.1 / 2 then
        if a = 0 then if c = 0 then -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 3 * x.1 1)
          else -(2 * x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1 ^ 2)
        else if a = 1 then if c = 0 then -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1 ^ 2)
          else -(2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 3)
        else if a = 2 then if c = 2 then -(x.1 2 + 2 * x.1 3) / (4 * x.1 2 ^ 3 * x.1 3)
          else -(2 * x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3 ^ 2)
        else if c = 2 then -(x.1 2 + 2 * x.1 3) / (4 * x.1 2 ^ 2 * x.1 3 ^ 2)
          else -(2 * x.1 2 + x.1 3) / (4 * x.1 2 * x.1 3 ^ 3)
      else 0 := by
  rw [covDeriv_diag_two_form example1Metric leviCivitaConnection_example1Metric_coordVec
    (isSmooth_ricciField example1Domain example1Metric) example1RicciDiag
    evalCovTensor0_ricciField_example1]
  by_cases hblk : a.1 / 2 = b.1 / 2 ∧ c.1 / 2 = a.1 / 2
  · rw [example1RicciDiag_deriv_pair]; have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
    have b0 := (isBlock2_pair (n := 4) (p := 0) (q := 1) rfl rfl).2.2
    have b1 := (isBlock2_pair (n := 4) (p := 2) (q := 3) rfl rfl).2.2
    rcases (by omega : a.1 / 2 = 0 ∨ a.1 / 2 = 1) with hb0 | hb1
    · rcases b0 _ hb0 with rfl | rfl <;> rcases b0 _ (hblk.1.symm.trans hb0) with rfl | rfl <;>
        rcases b0 _ (hblk.2.trans hb0) with rfl | rfl <;>
        simp [example1Christoffel, example1RicciDiag] <;> field_simp [hx 0, hx 1] <;> ring
    · rcases b1 _ hb1 with rfl | rfl <;> rcases b1 _ (hblk.1.symm.trans hb1) with rfl | rfl <;>
        rcases b1 _ (hblk.2.trans hb1) with rfl | rfl <;>
        simp [example1Christoffel, example1RicciDiag] <;> field_simp [hx 2, hx 3] <;> ring
  · simp only [show ¬(a = b ∧ c.1 / 2 = a.1 / 2) from fun ⟨hab, hc⟩ ↦ hblk ⟨hab ▸ rfl, hc⟩,
      ↓reduceIte]
    have hd0 : (if a = b then mvfderiv (𝓡 4) (fun y ↦ example1RicciDiag y a) x
        (coordVec example1Domain c x) else 0) = 0 := by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, example1RicciDiag_deriv_pair,
          show c ≠ a from fun h ↦ hblk ⟨rfl, h ▸ rfl⟩,
          show c ≠ ![1, 0, 3, 2] a from fun h ↦ hblk ⟨rfl, h ▸ by fin_cases a <;> rfl⟩,
          ↓reduceIte, add_zero]
      · simp only [hab, ↓reduceIte]
    have hG1 : example1Christoffel x c a b = 0 := by_contra fun hne ↦
      let ⟨hca, hcb⟩ := example1Christoffel_block x c a b hne; hblk ⟨hca.symm.trans hcb, hca⟩
    have hG2 : example1Christoffel x c b a = 0 := by_contra fun hne ↦
      let ⟨hcb, hca⟩ := example1Christoffel_block x c b a hne; hblk ⟨hca.symm.trans hcb, hca⟩
    rw [hd0, hG1, hG2]; ring

end Example1

end

end Papers.arxiv_1504_02535
