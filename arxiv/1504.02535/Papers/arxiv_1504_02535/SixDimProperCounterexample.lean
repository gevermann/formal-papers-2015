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
# Connected Proper `SGK_6` Manifold with Unique Associated `1`-Forms (Formalization Note #1 Witness)

Constructs a connected 6-dimensional open Riemannian manifold `(0, ∞)^6` (`sixDimPosDomain`,
`sixDimPosMetric`) satisfying:
- `IsSGKWith sixDimPosMetric 0 sixDimPosPhi ((2 : ℝ) • sixDimPosPhi) sixDimPosPhi` globally;
- `tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric) = Set.univ` (proper `SGK_6` at
  every point: `(∇R)_x` is nowhere in the span of `R_x, (S ∧ S)_x, (g ∧ S)_x`);
- `¬ IsRecurrentWith`, `¬ IsHGKWith`, and `¬ IsWGKWith`;
- uniqueness of all four associated `1`-forms (`(π₁', Φ₁', Ψ₁', Θ₁') = (0, Φ, 2Φ, Φ)`),
demonstrating that Theorem 3.1 (`main.tex:227–229`) fails globally even on a
connected manifold satisfying the full non-degeneracy locus condition of Definition 2.3 everywhere,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

section SixDimProper

/-- Underlying open positive orthant `{x ∈ ℝ⁶ : ∀ i, 0 < x i}`. -/
def sixDimPosSet : Set (EuclideanSpace ℝ (Fin 6)) := {x | ∀ i, 0 < x i}

theorem isOpen_sixDimPosSet : IsOpen sixDimPosSet := by
  rw [show sixDimPosSet = ⋂ i : Fin 6, (EuclideanSpace.proj i) ⁻¹' Set.Ioi (0 : ℝ) from
    Set.ext fun x ↦ by simp [sixDimPosSet]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

/-- Connected 6-dimensional open domain `M = (0, ∞)^6 ⊆ ℝ⁶`. -/
def sixDimPosDomain : Opens (EuclideanSpace ℝ (Fin 6)) :=
  ⟨sixDimPosSet, isOpen_sixDimPosSet⟩

theorem sixDimPosDomain_coord_pos (x : sixDimPosDomain) (i : Fin 6) : 0 < x.1 i := x.2 i

/-- Explicit witness point `(1, 1, 1, 1, 1, 1)` in `sixDimPosDomain`. -/
def sixDimPosWitness : sixDimPosDomain :=
  ⟨WithLp.toLp 2 (fun _ : Fin 6 ↦ (1 : ℝ)), fun _ ↦ zero_lt_one⟩

@[simp]
theorem sixDimPosWitness_val (i : Fin 6) : sixDimPosWitness.1 i = 1 := by rfl

instance pathConnectedSpace_sixDimPosDomain : PathConnectedSpace sixDimPosDomain := by
  change PathConnectedSpace ↥sixDimPosSet; rw [← isPathConnected_iff_pathConnectedSpace]
  refine ⟨sixDimPosWitness.1, sixDimPosWitness.2, fun x hx ↦ ?_⟩
  exact JoinedIn.ofLine (f := fun u : ℝ ↦ (1 - u) • sixDimPosWitness.1 + u • x)
    (Continuous.continuousOn (by fun_prop)) (by simp) (by simp) (by
      rintro _ ⟨u, hu, rfl⟩ i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hu.2) (sixDimPosWitness.2 i).le)
          (mul_pos hu0 (hx i)))

theorem connectedSpace_sixDimPosDomain : ConnectedSpace sixDimPosDomain := inferInstance

theorem preconnectedSpace_sixDimPosDomain : PreconnectedSpace sixDimPosDomain := inferInstance

/-- Diagonal metric weights `(x², x¹, (x³)⁻², (x³)⁻², (x⁵)⁻², (x⁵)⁻²)` on `sixDimPosDomain`. -/
def sixDimPosWeights (i : Fin 6) (x : sixDimPosDomain) : ℝ :=
  ![x.1 1, x.1 0, (x.1 2 ^ 2)⁻¹, (x.1 2 ^ 2)⁻¹, (x.1 4 ^ 2)⁻¹, (x.1 4 ^ 2)⁻¹] i

theorem sixDimPosWeights_apply (i : Fin 6) (x : sixDimPosDomain) :
    sixDimPosWeights i x =
      ![x.1 1, x.1 0, (x.1 2 ^ 2)⁻¹, (x.1 2 ^ 2)⁻¹, (x.1 4 ^ 2)⁻¹, (x.1 4 ^ 2)⁻¹] i := by
  rfl

theorem contMDiff_sixDimPosWeights (i : Fin 6) :
    ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (sixDimPosWeights i) := by
  have hc (k : Fin 6) : ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (fun x : sixDimPosDomain ↦ x.1 k) :=
    (EuclideanSpace.proj k).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := 𝓡 6) (U := sixDimPosDomain))
  have hi (k : Fin 6) : ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (fun x : sixDimPosDomain ↦ (x.1 k ^ 2)⁻¹) :=
    ((hc k).pow 2).inv₀ fun x ↦ pow_ne_zero 2 (sixDimPosDomain_coord_pos x k).ne'
  fin_cases i
  exacts [hc 1, hc 0, hi 2, hi 2, hi 4, hi 4]

theorem sixDimPosWeights_ne_zero (i : Fin 6) (x : sixDimPosDomain) :
    sixDimPosWeights i x ≠ 0 := by
  fin_cases i
  · exact (sixDimPosDomain_coord_pos x 1).ne'
  · exact (sixDimPosDomain_coord_pos x 0).ne'
  · exact inv_ne_zero (pow_ne_zero 2 (sixDimPosDomain_coord_pos x 2).ne')
  · exact inv_ne_zero (pow_ne_zero 2 (sixDimPosDomain_coord_pos x 2).ne')
  · exact inv_ne_zero (pow_ne_zero 2 (sixDimPosDomain_coord_pos x 4).ne')
  · exact inv_ne_zero (pow_ne_zero 2 (sixDimPosDomain_coord_pos x 4).ne')

/-- Smooth Riemannian metric `ds² = x²(dx¹)² + x¹(dx²)² + (x³)⁻²((dx³)²+(dx⁴)²) +
(x⁵)⁻²((dx⁵)²+(dx⁶)²)` on `sixDimPosDomain = (0, ∞)^6`. -/
def sixDimPosMetric : ContMDiffNondegenerateMetric (I := 𝓡 6) (M := sixDimPosDomain) :=
  diagMetric sixDimPosDomain sixDimPosWeights contMDiff_sixDimPosWeights sixDimPosWeights_ne_zero

theorem sixDimPosMetric_def :
    sixDimPosMetric = diagMetric sixDimPosDomain sixDimPosWeights contMDiff_sixDimPosWeights
      sixDimPosWeights_ne_zero := by rfl

@[simp]
theorem sixDimPosMetric_apply_coordVec (x : sixDimPosDomain) (i j : Fin 6) :
    sixDimPosMetric x (coordVec sixDimPosDomain i x) (coordVec sixDimPosDomain j x) =
      if i = j then sixDimPosWeights i x else 0 :=
  diagMetric_apply_coordVec sixDimPosDomain sixDimPosWeights contMDiff_sixDimPosWeights
    sixDimPosWeights_ne_zero x i j

/-- Christoffel symbols `Γ^m_{ij}` of `sixDimPosMetric`. -/
def sixDimPosChristoffel (x : sixDimPosDomain) (i j m : Fin 6) : ℝ :=
  if i.1 / 2 = 0 ∧ j.1 / 2 = 0 ∧ m.1 / 2 = 0 then swapProdG 0 1 x i j m
  else if i.1 / 2 = 1 ∧ j.1 / 2 = 1 ∧ m.1 / 2 = 1 then hypG 2 3 x i j m
  else if i.1 / 2 = 2 ∧ j.1 / 2 = 2 ∧ m.1 / 2 = 2 then hypG 4 5 x i j m
  else 0

private theorem sixDimPosChristoffel_block (x : sixDimPosDomain) (i j m : Fin 6)
    (h : sixDimPosChristoffel x i j m ≠ 0) : i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = m.1 / 2 := by
  rw [sixDimPosChristoffel] at h; split_ifs at h with h0 h1 h2
  exacts [⟨h0.1.trans h0.2.1.symm, h0.1.trans h0.2.2.symm⟩,
    ⟨h1.1.trans h1.2.1.symm, h1.1.trans h1.2.2.symm⟩,
    ⟨h2.1.trans h2.2.1.symm, h2.1.trans h2.2.2.symm⟩, absurd rfl h]

private theorem contMDiff_sixDimPosChristoffel (i j m : Fin 6) :
    ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (fun y ↦ sixDimPosChristoffel y i j m) := by
  have hp (k : Fin 6) (y : sixDimPosDomain) := (sixDimPosDomain_coord_pos y k).ne'
  simp_rw [sixDimPosChristoffel]; split_ifs
  exacts [contMDiff_swapProdG 0 1 (hp 0) (hp 1) i j m,
    contMDiff_hypG 2 3 (hp 2) i j m, contMDiff_hypG 4 5 (hp 4) i j m, contMDiff_const]

private theorem diagChristoffel_sixDimPos (x : sixDimPosDomain) (i j m : Fin 6) :
    diagChristoffel sixDimPosDomain sixDimPosWeights x i j m =
      sixDimPosChristoffel x i j m := by
  have hp (k : Fin 6) (y : sixDimPosDomain) := (sixDimPosDomain_coord_pos y k).ne'
  have hw2 : sixDimPosWeights 2 = fun y ↦ (y.1 2 ^ 2)⁻¹ := rfl
  have hw3 : sixDimPosWeights 3 = fun y ↦ (y.1 2 ^ 2)⁻¹ := rfl
  have hw4 : sixDimPosWeights 4 = fun y ↦ (y.1 4 ^ 2)⁻¹ := rfl
  have hw5 : sixDimPosWeights 5 = fun y ↦ (y.1 4 ^ 2)⁻¹ := rfl
  rw [sixDimPosChristoffel]; split_ifs with h0 h1 h2
  · exact diagChristoffel_swapProdG sixDimPosWeights (p := 0) (q := 1) (by decide) rfl rfl x
      ((isBlock2_pair rfl rfl).2.2 _ h0.1) ((isBlock2_pair rfl rfl).2.2 _ h0.2.1)
      ((isBlock2_pair rfl rfl).2.2 _ h0.2.2)
  · exact diagChristoffel_hypG sixDimPosWeights (p := 2) (q := 3) (by decide) (hp 2) hw2 hw3 x
      ((isBlock2_pair rfl rfl).2.2 _ h1.1) ((isBlock2_pair rfl rfl).2.2 _ h1.2.1)
      ((isBlock2_pair rfl rfl).2.2 _ h1.2.2)
  · exact diagChristoffel_hypG sixDimPosWeights (p := 4) (q := 5) (by decide) (hp 4) hw4 hw5 x
      ((isBlock2_pair rfl rfl).2.2 _ h2.1) ((isBlock2_pair rfl rfl).2.2 _ h2.2.1)
      ((isBlock2_pair rfl rfl).2.2 _ h2.2.2)
  · refine diagChristoffel_off_block sixDimPosWeights (fun y k p hpk ↦ ?_) x
        fun ⟨hij, him⟩ ↦ ?_
    · rcases (by fin_cases k <;> simp :
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show sixDimPosWeights 0 = fun z ↦ z.1 1 from rfl, mvfderiv_coord_coordVec]
        simp [show p ≠ 1 from fun h ↦ hpk (h ▸ rfl)]
      · rw [show sixDimPosWeights 1 = fun z ↦ z.1 0 from rfl, mvfderiv_coord_coordVec]
        simp [show p ≠ 0 from fun h ↦ hpk (h ▸ rfl)]
      · rw [show sixDimPosWeights 2 = fun z ↦ (1 * z.1 2 ^ 2)⁻¹ from funext fun _ ↦ by
            simp [sixDimPosWeights],
          mvfderiv_inv_const_mul_pow_coordVec 1 one_ne_zero 2 two_ne_zero 2 p (hp 2 y)]
        simp [show p ≠ 2 from fun h ↦ hpk (h ▸ rfl)]
      · rw [show sixDimPosWeights 3 = fun z ↦ (1 * z.1 2 ^ 2)⁻¹ from funext fun _ ↦ by
            simp [sixDimPosWeights],
          mvfderiv_inv_const_mul_pow_coordVec 1 one_ne_zero 2 two_ne_zero 2 p (hp 2 y)]
        simp [show p ≠ 2 from fun h ↦ hpk (h ▸ rfl)]
      · rw [show sixDimPosWeights 4 = fun z ↦ (1 * z.1 4 ^ 2)⁻¹ from funext fun _ ↦ by
            simp [sixDimPosWeights],
          mvfderiv_inv_const_mul_pow_coordVec 1 one_ne_zero 2 two_ne_zero 4 p (hp 4 y)]
        simp [show p ≠ 4 from fun h ↦ hpk (h ▸ rfl)]
      · rw [show sixDimPosWeights 5 = fun z ↦ (1 * z.1 4 ^ 2)⁻¹ from funext fun _ ↦ by
            simp [sixDimPosWeights],
          mvfderiv_inv_const_mul_pow_coordVec 1 one_ne_zero 2 two_ne_zero 4 p (hp 4 y)]
        simp [show p ≠ 4 from fun h ↦ hpk (h ▸ rfl)]
    · rcases (by omega : i.1 / 2 = 0 ∨ i.1 / 2 = 1 ∨ i.1 / 2 = 2) with hb | hb | hb
      · exact h0 ⟨hb, hij.symm.trans hb, him.symm.trans hb⟩
      · exact h1 ⟨hb, hij.symm.trans hb, him.symm.trans hb⟩
      · exact h2 ⟨hb, hij.symm.trans hb, him.symm.trans hb⟩

theorem leviCivitaConnection_sixDimPosMetric_coordVec (x : sixDimPosDomain) (i j : Fin 6) :
    sixDimPosMetric.leviCivitaConnection (coordVec sixDimPosDomain j) x
        (coordVec sixDimPosDomain i x) =
      ∑ m : Fin 6, sixDimPosChristoffel x i j m • coordVec sixDimPosDomain m x := by
  rw [sixDimPosMetric_def, leviCivitaConnection_diagMetric_coordVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [diagChristoffel_sixDimPos]

private theorem sixDimPosChristoffel_deriv_block (x : sixDimPosDomain) (i j m p : Fin 6)
    (hp : p.1 / 2 ≠ i.1 / 2) :
    mvfderiv (𝓡 6) (fun y ↦ sixDimPosChristoffel y i j m) x
      (coordVec sixDimPosDomain p x) = 0 := by
  have hpos (k : Fin 6) (y : sixDimPosDomain) := (sixDimPosDomain_coord_pos y k).ne'
  simp_rw [sixDimPosChristoffel]; split_ifs with h0 h1 h2
  · exact mvfderiv_swapProdG_off 0 1 (hpos 0) (hpos 1) x
      (by rintro rfl; exact hp h0.1.symm) (by rintro rfl; exact hp h0.1.symm) i j m
  · exact mvfderiv_hypG_off 2 3 (hpos 2) x (by rintro rfl; exact hp h1.1.symm) i j m
  · exact mvfderiv_hypG_off 4 5 (hpos 4) x (by rintro rfl; exact hp h2.1.symm) i j m
  · rw [mvfderiv_const, _root_.zero_apply]

private theorem sixDimPos_riemann_diag_pair01 (x : sixDimPosDomain) :
    evalCovTensor0 (riemannField sixDimPosMetric x)
        ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
          coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x] =
      -(x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1) := by
  rw [sixDimPosMetric_def]
  exact riemann_swapProdBlock contMDiff_sixDimPosChristoffel
    leviCivitaConnection_sixDimPosMetric_coordVec x (by decide)
    (sixDimPosDomain_coord_pos x 0).ne' (sixDimPosDomain_coord_pos x 1).ne' rfl
    (by ext y; simp only [sixDimPosChristoffel, swapProdG_def, pow_one, Fin.isValue]; norm_num)
    (by ext y; simp only [sixDimPosChristoffel, swapProdG_def, pow_one, Pi.neg_apply,
      Fin.isValue]; norm_num)
    (by simp [sixDimPosChristoffel, swapProdG_def])
    (fun m hm0 hm1 ↦ by
      have hm_blk : m.1 / 2 ≠ 0 := by omega
      simp [sixDimPosChristoffel, hm_blk])

private theorem sixDimPos_riemann_diag_hyp (x : sixDimPosDomain) {p q : Fin 6}
    (hpq : (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5)) :
    evalCovTensor0 (riemannField sixDimPosMetric x)
        ![coordVec sixDimPosDomain p x, coordVec sixDimPosDomain q x,
          coordVec sixDimPosDomain p x, coordVec sixDimPosDomain q x] =
      (x.1 p ^ 4)⁻¹ := by
  rw [sixDimPosMetric_def]
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact riemann_hypBlock contMDiff_sixDimPosChristoffel
      leviCivitaConnection_sixDimPosMetric_coordVec x (by decide)
      (sixDimPosDomain_coord_pos x 2).ne' rfl
      (by ext y; simp [sixDimPosChristoffel, hypG_def])
      (by ext y; simp [sixDimPosChristoffel, hypG_def])
      (by simp [sixDimPosChristoffel, hypG_def])
      (fun m hm2 hm3 ↦ by
        have hm_blk : m.1 / 2 ≠ 1 := by omega
        simp [sixDimPosChristoffel, hm_blk])
  · exact riemann_hypBlock contMDiff_sixDimPosChristoffel
      leviCivitaConnection_sixDimPosMetric_coordVec x (by decide)
      (sixDimPosDomain_coord_pos x 4).ne' rfl
      (by ext y; simp [sixDimPosChristoffel, hypG_def])
      (by ext y; simp [sixDimPosChristoffel, hypG_def])
      (by simp [sixDimPosChristoffel, hypG_def])
      (fun m hm4 hm5 ↦ by
        have hm_blk : m.1 / 2 ≠ 2 := by omega
        simp [sixDimPosChristoffel, hm_blk])

private theorem sixDimPos_riemann_offblock (x : sixDimPosDomain) {u v s t : Fin 6}
    (h : ¬(u.1 / 2 = v.1 / 2 ∧ u.1 / 2 = s.1 / 2 ∧ u.1 / 2 = t.1 / 2)) :
    evalCovTensor0 (riemannField sixDimPosMetric x)
      ![coordVec sixDimPosDomain u x, coordVec sixDimPosDomain v x,
        coordVec sixDimPosDomain s x, coordVec sixDimPosDomain t x] = 0 := by
  rw [sixDimPosMetric_def]
  exact evalCovTensor0_riemannField_block_vanish contMDiff_sixDimPosChristoffel
    leviCivitaConnection_sixDimPosMetric_coordVec sixDimPosChristoffel_block
    sixDimPosChristoffel_deriv_block x h

/-- Exact Riemann curvature tensor components `R(e_a, e_b, e_c, e_d)` of `sixDimPosMetric`. -/
theorem evalCovTensor0_riemannField_sixDimPos (x : sixDimPosDomain) (a b c d : Fin 6) :
    evalCovTensor0 (riemannField sixDimPosMetric x)
        ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
          coordVec sixDimPosDomain c x, coordVec sixDimPosDomain d x] =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then
        if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then
          if a = c then -(x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)
          else (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)
        else 0
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then
        if (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2) then
          if a = c then (x.1 2 ^ 4)⁻¹ else -(x.1 2 ^ 4)⁻¹
        else 0
      else if (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) then
        if (c = 4 ∧ d = 5) ∨ (c = 5 ∧ d = 4) then
          if a = c then (x.1 4 ^ 4)⁻¹ else -(x.1 4 ^ 4)⁻¹
        else 0
      else 0 := by
  by_cases hblk : a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2
  · rcases (by omega : a.1 / 2 = 0 ∨ a.1 / 2 = 1 ∨ a.1 / 2 = 2) with hb0 | hb1 | hb2
    · have hn1 : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb0
      have hn2 : ¬((a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb0
      rw [riemann_block2_match sixDimPosMetric x (p := 0) (q := 1) (isBlock2_pair rfl rfl)
        (negval := (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1)) (by ring)
        (sixDimPos_riemann_diag_pair01 x)
        ⟨hb0, hblk.1.symm.trans hb0, hblk.2.1.symm.trans hb0, hblk.2.2.symm.trans hb0⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn1, ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
    · have hn0 : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb1
      have hn2 : ¬((a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb1
      rw [riemann_block2_match sixDimPosMetric x (p := 2) (q := 3) (isBlock2_pair rfl rfl)
        (negval := -(x.1 2 ^ 4)⁻¹) rfl (sixDimPos_riemann_diag_hyp x (Or.inl ⟨rfl, rfl⟩))
        ⟨hb1, hblk.1.symm.trans hb1, hblk.2.1.symm.trans hb1, hblk.2.2.symm.trans hb1⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
    · have hn0 : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb2
      have hn1 : ¬((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb2
      rw [riemann_block2_match sixDimPosMetric x (p := 4) (q := 5) (isBlock2_pair rfl rfl)
        (negval := -(x.1 4 ^ 4)⁻¹) rfl (sixDimPos_riemann_diag_hyp x (Or.inr ⟨rfl, rfl⟩))
        ⟨hb2, hblk.1.symm.trans hb2, hblk.2.1.symm.trans hb2, hblk.2.2.symm.trans hb2⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
  · rw [sixDimPos_riemann_offblock x hblk]; symm
    split_ifs with h1 h2 _ h4 h5 _ h7 h8 <;> first
      | rfl
      | exact False.elim (hblk (block2_quad_of_pairs (p := 0) (q := 1) rfl h1 h2))
      | exact False.elim (hblk (block2_quad_of_pairs (p := 2) (q := 3) rfl h4 h5))
      | exact False.elim (hblk (block2_quad_of_pairs (p := 4) (q := 5) rfl h7 h8))

/-- Diagonal Ricci curvature components `S(e_i, e_i)` of `sixDimPosMetric`. -/
def sixDimPosRicciDiag (x : sixDimPosDomain) (i : Fin 6) : ℝ :=
  ![(x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1), (x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2),
    -(x.1 2 ^ 2)⁻¹, -(x.1 2 ^ 2)⁻¹, -(x.1 4 ^ 2)⁻¹, -(x.1 4 ^ 2)⁻¹] i

/-- Exact Ricci tensor components `S(e_a, e_b)` of `sixDimPosMetric`. -/
theorem evalCovTensor0_ricciField_sixDimPos (x : sixDimPosDomain) (a b : Fin 6) :
    evalCovTensor0 (ricciField sixDimPosMetric x)
        ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x] =
      if a = b then sixDimPosRicciDiag x a else 0 := by
  have hrb : RiemannBlockVanish sixDimPosMetric :=
    fun y _ _ _ _ h ↦ sixDimPos_riemann_offblock y h
  rw [sixDimPosMetric_def] at hrb ⊢
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have d01 := ricci_block2_diag hrb x (isBlock2_pair (p := 0) (q := 1) rfl rfl)
    have d23 := ricci_block2_diag hrb x (isBlock2_pair (p := 2) (q := 3) rfl rfl)
    have d45 := ricci_block2_diag hrb x (isBlock2_pair (p := 4) (q := 5) rfl rfl)
    have r01 := sixDimPos_riemann_diag_pair01 x
    have r23 := sixDimPos_riemann_diag_hyp x (Or.inl ⟨rfl, rfl⟩)
    have r45 := sixDimPos_riemann_diag_hyp x (Or.inr ⟨rfl, rfl⟩)
    rw [sixDimPosMetric_def] at r01 r23 r45
    have hx (k : Fin 6) := (sixDimPosDomain_coord_pos x k).ne'
    rcases (by fin_cases a <;> simp :
        a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [d01.1, r01]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 0, hx 1]; ring
    · rw [d01.2, r01]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 0, hx 1]; ring
    · rw [d23.1, r23]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 2]
    · rw [d23.2, r23]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 2]
    · rw [d45.1, r45]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 4]
    · rw [d45.2, r45]; simp [sixDimPosWeights, sixDimPosRicciDiag]
      field_simp [hx 4]
  · simp only [hab, ↓reduceIte]; exact ricci_block2_off hrb x hab

private theorem sixDimPos_riemann_deriv_helper (x : sixDimPosDomain) (p q r s t : Fin 6)
    (hpq : p.1 / 2 = q.1 / 2) (_hpr : p.1 / 2 = r.1 / 2) (_hps : p.1 / 2 = s.1 / 2)
    (ht : t.1 / 2 ≠ p.1 / 2) :
    mvfderiv (𝓡 6) (fun z ↦ evalCovTensor0 (riemannField sixDimPosMetric z)
      ![coordVec sixDimPosDomain p z, coordVec sixDimPosDomain q z,
        coordVec sixDimPosDomain r z, coordVec sixDimPosDomain s z]) x
      (coordVec sixDimPosDomain t x) = 0 := by
  have hp (k : Fin 6) (y : sixDimPosDomain) := (sixDimPosDomain_coord_pos y k).ne'
  have hne {k : Fin 6} (hk : k.1 / 2 = p.1 / 2) : t ≠ k := fun h ↦ ht (h ▸ hk)
  have hoff {u v : Fin 6} (hu : t ≠ u) (hv : t ≠ v) :=
    mvfderiv_swapProd_curv_off x u v t (hp u) (hp v) hu hv
  have hneg {u v : Fin 6} (hu : t ≠ u) (hv : t ≠ v) : mvfderiv (𝓡 6) (fun z : sixDimPosDomain ↦
      -(z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) x (coordVec sixDimPosDomain t x) = 0 := by
    rw [show (fun z : sixDimPosDomain ↦ -(z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) =
        -(fun z ↦ (z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) from funext fun _ ↦ by
      simp only [Pi.neg_apply]; ring, mvfderiv_neg, _root_.neg_apply, hoff hu hv, neg_zero]
  have hhyp (k : Fin 6) (htk : t ≠ k) :
      mvfderiv (𝓡 6) (fun z : sixDimPosDomain ↦ (z.1 k ^ 4)⁻¹) x
        (coordVec sixDimPosDomain t x) = 0 := by
    rw [show (fun z : sixDimPosDomain ↦ (z.1 k ^ 4)⁻¹) = fun z ↦ (1 * z.1 k ^ 4)⁻¹ from
        funext fun _ ↦ by simp,
      mvfderiv_inv_const_mul_pow_coordVec 1 one_ne_zero 4 (by norm_num) k t (hp k x)]
    simp [htk]
  have hhypn (k : Fin 6) (htk : t ≠ k) :
      mvfderiv (𝓡 6) (fun z : sixDimPosDomain ↦ -(z.1 k ^ 4)⁻¹) x
        (coordVec sixDimPosDomain t x) = 0 := by
    rw [show (fun z : sixDimPosDomain ↦ -(z.1 k ^ 4)⁻¹) = -(fun z ↦ (z.1 k ^ 4)⁻¹) from rfl,
      mvfderiv_neg, _root_.neg_apply, hhyp k htk, neg_zero]
  simp_rw [evalCovTensor0_riemannField_sixDimPos]; split_ifs with h1 _ _ h4 _ _ h7
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hneg (hne rfl) (hne rfl)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hoff (hne rfl) (hne rfl)
  · rw [mvfderiv_const, _root_.zero_apply]
  · exact hhyp 2 (hne (by rcases h4 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl))
  · exact hhypn 2 (hne (by rcases h4 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl))
  · rw [mvfderiv_const, _root_.zero_apply]
  · exact hhyp 4 (hne (by rcases h7 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl))
  · exact hhypn 4 (hne (by rcases h7 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl))
  · rw [mvfderiv_const, _root_.zero_apply]
  · rw [mvfderiv_const, _root_.zero_apply]

/-- Exact covariant derivative components `(∇R)(e_a, e_b, e_c, e_d, e_e)` of `sixDimPosMetric`. -/
theorem evalCovTensor0_covDerivField_riemannField_sixDimPos
    (x : sixDimPosDomain) (a b c d e : Fin 6) :
    evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
          coordVec sixDimPosDomain c x, coordVec sixDimPosDomain d x,
          coordVec sixDimPosDomain e x] =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then
        if (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) then
          if e = 0 then if a = c then (x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
            else -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
          else if e = 1 then if a = c then (2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2)
            else -(2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2) else 0
        else 0
      else 0 := by
  have hpos (k : Fin 6) (y : sixDimPosDomain) := (sixDimPosDomain_coord_pos y k).ne'
  by_cases hblk : a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2 ∧ a.1 / 2 = e.1 / 2
  · rcases (by omega : a.1 / 2 = 0 ∨ a.1 / 2 = 1 ∨ a.1 / 2 = 2) with hb0 | hb1 | hb2
    · exact covDeriv_riemann_swapProdBlock_match sixDimPosMetric
        leviCivitaConnection_sixDimPosMetric_coordVec x (p := 0) (q := 1) (isBlock2_pair rfl rfl)
        (hpos 0) (hpos 1) (funext fun y ↦ sixDimPos_riemann_diag_pair01 y)
        (fun y _ _ _ _ h ↦ sixDimPos_riemann_offblock y h)
        (by simp [sixDimPosChristoffel, swapProdG_def])
        (by simp [sixDimPosChristoffel, swapProdG_def])
        ⟨hb0, hblk.1.symm.trans hb0, hblk.2.1.symm.trans hb0, hblk.2.2.1.symm.trans hb0,
          hblk.2.2.2.symm.trans hb0⟩
    · have hn : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb1
      rw [covDeriv_riemann_hypBlock_match sixDimPosMetric
        leviCivitaConnection_sixDimPosMetric_coordVec x (p := 2) (q := 3) (isBlock2_pair rfl rfl)
        (hpos 2) (funext fun y ↦ by simpa only [one_mul] using
          sixDimPos_riemann_diag_hyp y (Or.inl ⟨rfl, rfl⟩))
        (fun y _ _ _ _ h ↦ sixDimPos_riemann_offblock y h)
        (by simp [sixDimPosChristoffel, hypG_def])
        (by simp [sixDimPosChristoffel, hypG_def])
        ⟨hb1, hblk.1.symm.trans hb1, hblk.2.1.symm.trans hb1, hblk.2.2.1.symm.trans hb1,
          hblk.2.2.2.symm.trans hb1⟩]
      simp [hn]
    · have hn : ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hb2
      rw [covDeriv_riemann_hypBlock_match sixDimPosMetric
        leviCivitaConnection_sixDimPosMetric_coordVec x (p := 4) (q := 5) (isBlock2_pair rfl rfl)
        (hpos 4) (funext fun y ↦ by simpa only [one_mul] using
          sixDimPos_riemann_diag_hyp y (Or.inr ⟨rfl, rfl⟩))
        (fun y _ _ _ _ h ↦ sixDimPos_riemann_offblock y h)
        (by simp [sixDimPosChristoffel, hypG_def])
        (by simp [sixDimPosChristoffel, hypG_def])
        ⟨hb2, hblk.1.symm.trans hb2, hblk.2.1.symm.trans hb2, hblk.2.2.1.symm.trans hb2,
          hblk.2.2.2.symm.trans hb2⟩]
      simp [hn]
  · rw [evalCovTensor0_covDerivField_riemannField_block_vanish sixDimPosMetric
      leviCivitaConnection_sixDimPosMetric_coordVec sixDimPosChristoffel_block
      (fun y _ _ _ _ h ↦ sixDimPos_riemann_offblock y h) sixDimPos_riemann_deriv_helper x hblk]
    symm; exact ite_block2_pair_zero (p := 0) (q := 1) rfl hblk _ _

private theorem evalCovTensor0_kn_metric_metric_sixDimPos (x : sixDimPosDomain) (a b c d : Fin 6) :
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
        (metricField sixDimPosMetric) x)
      ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
        coordVec sixDimPosDomain c x, coordVec sixDimPosDomain d x] =
      (if a = d ∧ b = c then 2 * sixDimPosWeights a x * sixDimPosWeights b x else 0) -
        (if a = c ∧ b = d then 2 * sixDimPosWeights a x * sixDimPosWeights b x else 0) := by
  rw [evalCovTensor0_kulkarniNomizuTensor0_diag sixDimPosDomain (A := metricField sixDimPosMetric)
    (B := metricField sixDimPosMetric) x (fun i ↦ sixDimPosWeights i x)
    (fun i ↦ sixDimPosWeights i x) (fun _ _ ↦ by simp [evalCovTensor0_metricField])
    (fun _ _ ↦ by simp [evalCovTensor0_metricField]) a b c d]; congr 1 <;> split_ifs <;> ring

private theorem evalCovTensor0_kn_metric_ricci_sixDimPos (x : sixDimPosDomain) (a b c d : Fin 6) :
    evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
        (ricciField sixDimPosMetric) x)
      ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
        coordVec sixDimPosDomain c x, coordVec sixDimPosDomain d x] =
      (if a = d ∧ b = c then sixDimPosWeights a x * sixDimPosRicciDiag x b +
        sixDimPosWeights b x * sixDimPosRicciDiag x a else 0) -
      (if a = c ∧ b = d then sixDimPosWeights a x * sixDimPosRicciDiag x b +
        sixDimPosWeights b x * sixDimPosRicciDiag x a else 0) :=
  evalCovTensor0_kulkarniNomizuTensor0_diag sixDimPosDomain (A := metricField sixDimPosMetric)
    (B := ricciField sixDimPosMetric) x (fun i ↦ sixDimPosWeights i x)
    (sixDimPosRicciDiag x) (fun _ _ ↦ by simp [evalCovTensor0_metricField])
    (evalCovTensor0_ricciField_sixDimPos x) a b c d

private theorem evalCovTensor0_kn_ricci_ricci_sixDimPos (x : sixDimPosDomain) (a b c d : Fin 6) :
    evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
        (ricciField sixDimPosMetric) x)
      ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
        coordVec sixDimPosDomain c x, coordVec sixDimPosDomain d x] =
      (if a = d ∧ b = c then 2 * sixDimPosRicciDiag x a * sixDimPosRicciDiag x b else 0) -
        (if a = c ∧ b = d then 2 * sixDimPosRicciDiag x a * sixDimPosRicciDiag x b else 0) := by
  rw [evalCovTensor0_kulkarniNomizuTensor0_diag sixDimPosDomain (A := ricciField sixDimPosMetric)
    (B := ricciField sixDimPosMetric) x (sixDimPosRicciDiag x) (sixDimPosRicciDiag x)
    (evalCovTensor0_ricciField_sixDimPos x) (evalCovTensor0_ricciField_sixDimPos x) a b c d]
  congr 1 <;> split_ifs <;> ring

/-- Coordinate components of the unique `1`-form `Φ` (`sixDimPosPhi`) of `sixDimPosMetric`. -/
def sixDimPosPhiCoord (i : Fin 6) (x : sixDimPosDomain) : ℝ :=
  let den := (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2
  match i with
  | 0 => -(2 * x.1 0 * x.1 1 ^ 2 * (x.1 0 + 2 * x.1 1)) / den
  | 1 => -(2 * x.1 0 ^ 2 * x.1 1 * (2 * x.1 0 + x.1 1)) / den
  | _ => 0

private theorem cmd_sixDimPosPhiCoord (i : Fin 6) :
    ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (sixDimPosPhiCoord i) := by
  have hc (k : Fin 6) : ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ (fun x : sixDimPosDomain ↦ x.1 k) :=
    (EuclideanSpace.proj k).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := 𝓡 6) (U := sixDimPosDomain))
  have hden : ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞
      (fun x : sixDimPosDomain ↦ (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2) :=
    (((hc 0).add (hc 1)).add
      (((contMDiff_const (c := (4 : ℝ))).mul ((hc 0).pow 2)).mul ((hc 1).pow 2))).pow 2
  have hdnz (x : sixDimPosDomain) :
      (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2 ≠ 0 := by
    have h0 := sixDimPosDomain_coord_pos x 0; have h1 := sixDimPosDomain_coord_pos x 1
    positivity
  fin_cases i <;> dsimp only [sixDimPosPhiCoord]
  · exact (((((contMDiff_const (c := (2 : ℝ))).mul (hc 0)).mul ((hc 1).pow 2)).mul
      ((hc 0).add ((contMDiff_const (c := (2 : ℝ))).mul (hc 1)))).neg).div₀ hden hdnz
  · exact (((((contMDiff_const (c := (2 : ℝ))).mul ((hc 0).pow 2)).mul (hc 1)).mul
      (((contMDiff_const (c := (2 : ℝ))).mul (hc 0)).add (hc 1))).neg).div₀ hden hdnz
  all_goals exact contMDiff_const

/-- Unique associated `1`-form `Φ` (with `Π = 0`, `Ψ = 2 Φ`, `Θ = Φ`) of `sixDimPosMetric`. -/
def sixDimPosPhi : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1 :=
  mkOneFormOfCoords sixDimPosDomain sixDimPosPhiCoord cmd_sixDimPosPhiCoord

@[simp]
theorem sixDimPosPhi_apply_coordVec (x : sixDimPosDomain) (i : Fin 6) :
    sixDimPosPhi.1 x ![coordVec sixDimPosDomain i x] = sixDimPosPhiCoord i x :=
  mkOneFormOfCoords_apply_coordVec sixDimPosDomain sixDimPosPhiCoord cmd_sixDimPosPhiCoord x i

/-- `(0, ∞)^6` equipped with `sixDimPosMetric` satisfies `SGK_6` globally with
`(0, Φ, 2 Φ, Φ)`. -/
theorem sixDimPos_isSGKWith :
    IsSGKWith sixDimPosMetric 0 sixDimPosPhi ((2 : ℝ) • sixDimPosPhi) sixDimPosPhi := by
  rw [isSGKWith_def, isTensorSGKWith_def]
  refine tensorField0_ext_coordVec sixDimPosDomain fun x f ↦ ?_
  have h5 : (fun r : Fin 5 ↦ coordVec sixDimPosDomain (f r) x) =
      Fin.snoc ![coordVec sixDimPosDomain (f 0) x, coordVec sixDimPosDomain (f 1) x,
        coordVec sixDimPosDomain (f 2) x, coordVec sixDimPosDomain (f 3) x]
        (coordVec sixDimPosDomain (f 4) x) := by ext i; fin_cases i <;> rfl
  have hcov : evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
      (Fin.snoc ![coordVec sixDimPosDomain (f 0) x, coordVec sixDimPosDomain (f 1) x,
        coordVec sixDimPosDomain (f 2) x, coordVec sixDimPosDomain (f 3) x]
        (coordVec sixDimPosDomain (f 4) x)) =
      evalCovTensor0 ((covTensor0 sixDimPosMetric 4 (riemannField sixDimPosMetric) x)
        (coordVec sixDimPosDomain (f 4) x))
        ![coordVec sixDimPosDomain (f 0) x, coordVec sixDimPosDomain (f 1) x,
          coordVec sixDimPosDomain (f 2) x, coordVec sixDimPosDomain (f 3) x] := by
    rw [evalCovTensor0_covDerivField, Fin.snoc_last, Fin.init_snoc]
  rw [h5, Pi.add_apply, Pi.add_apply, Pi.add_apply, evalCovTensor0_add, evalCovTensor0_add,
    evalCovTensor0_add, hcov, evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd,
    evalCovTensor0_oneFormTensorProd, evalCovTensor0_oneFormTensorProd, Fin.snoc_last,
    Fin.init_snoc, ← hcov]
  have hsn : Fin.snoc ![coordVec sixDimPosDomain (f 0) x, coordVec sixDimPosDomain (f 1) x,
      coordVec sixDimPosDomain (f 2) x, coordVec sixDimPosDomain (f 3) x]
      (coordVec sixDimPosDomain (f 4) x) =
      ![coordVec sixDimPosDomain (f 0) x, coordVec sixDimPosDomain (f 1) x,
        coordVec sixDimPosDomain (f 2) x, coordVec sixDimPosDomain (f 3) x,
        coordVec sixDimPosDomain (f 4) x] := by ext i; fin_cases i <;> rfl
  rw [hsn, evalCovTensor0_covDerivField_riemannField_sixDimPos,
    evalCovTensor0_riemannField_sixDimPos, evalCovTensor0_kn_ricci_ricci_sixDimPos,
    evalCovTensor0_kn_metric_ricci_sixDimPos, evalCovTensor0_kn_metric_metric_sixDimPos]
  have h0f : (0 : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1).1 x
      ![coordVec sixDimPosDomain (f 4) x] = 0 := rfl
  have h2f : ((2 : ℝ) • sixDimPosPhi).1 x ![coordVec sixDimPosDomain (f 4) x] =
      2 * sixDimPosPhi.1 x ![coordVec sixDimPosDomain (f 4) x] := rfl
  rw [h0f, h2f, sixDimPosPhi_apply_coordVec]
  generalize f 0 = a; generalize f 1 = b; generalize f 2 = c
  generalize f 3 = d; generalize f 4 = e
  have hx (k : Fin 6) := (sixDimPosDomain_coord_pos x k).ne'
  have hdn1 : x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2 ≠ 0 := by
    have := sixDimPosDomain_coord_pos x 0; have := sixDimPosDomain_coord_pos x 1; positivity
  have hdn2 : x.1 0 + x.1 1 + x.1 0 ^ 2 * x.1 1 ^ 2 * 4 ≠ 0 := by
    have := sixDimPosDomain_coord_pos x 0; have := sixDimPosDomain_coord_pos x 1; positivity
  have hsum (k : Fin 6) (hk : k ≠ 0 ∧ k ≠ 1) :
      sixDimPosRicciDiag x k + sixDimPosWeights k x = 0 := by
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;>
      simp [sixDimPosRicciDiag, sixDimPosWeights]
  have pair_cancel (p q : Fin 6) (hpq : p ≠ q)
      (h01 : ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) (t : ℝ) :
      t * (2 * sixDimPosRicciDiag x p * sixDimPosRicciDiag x q) +
        (2 * t) * (sixDimPosWeights p x * sixDimPosRicciDiag x q +
          sixDimPosWeights q x * sixDimPosRicciDiag x p) +
        t * (2 * sixDimPosWeights p x * sixDimPosWeights q x) = 0 := by
    have hfact : t * (2 * sixDimPosRicciDiag x p * sixDimPosRicciDiag x q) +
        (2 * t) * (sixDimPosWeights p x * sixDimPosRicciDiag x q +
          sixDimPosWeights q x * sixDimPosRicciDiag x p) +
        t * (2 * sixDimPosWeights p x * sixDimPosWeights q x) =
        2 * t * (sixDimPosRicciDiag x p + sixDimPosWeights p x) *
          (sixDimPosRicciDiag x q + sixDimPosWeights q x) := by ring
    rw [hfact]
    by_cases hp : p = 0 ∨ p = 1
    · have hq : q ≠ 0 ∧ q ≠ 1 := by
        rcases hp with rfl | rfl
        · exact ⟨fun h ↦ hpq h.symm, fun h ↦ h01 (.inl ⟨rfl, h⟩)⟩
        · exact ⟨fun h ↦ h01 (.inr ⟨rfl, h⟩), fun h ↦ hpq h.symm⟩
      rw [hsum q hq, mul_zero]
    · have hp' : p ≠ 0 ∧ p ≠ 1 := ⟨fun h ↦ hp (.inl h), fun h ↦ hp (.inr h)⟩
      rw [hsum p hp', mul_zero, zero_mul]
  by_cases hmatch : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · by_cases hab : a = b
    · subst hab
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · have hs : ¬((a = 0 ∧ a = 1) ∨ (a = 1 ∧ a = 0)) := by omega
        have hs2 : ¬((a = 2 ∧ a = 3) ∨ (a = 3 ∧ a = 2)) := by omega
        have hs4 : ¬((a = 4 ∧ a = 5) ∨ (a = 5 ∧ a = 4)) := by omega
        simp only [hs, hs2, hs4, ↓reduceIte, zero_mul, zero_add]
        split_ifs <;> ring
    · by_cases h01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      · have hrhs : sixDimPosPhiCoord e x * (2 * sixDimPosRicciDiag x 0 * sixDimPosRicciDiag x 1) +
            (2 * sixDimPosPhiCoord e x) * (sixDimPosWeights 0 x * sixDimPosRicciDiag x 1 +
              sixDimPosWeights 1 x * sixDimPosRicciDiag x 0) +
            sixDimPosPhiCoord e x * (2 * sixDimPosWeights 0 x * sixDimPosWeights 1 x) =
            if e = 0 then -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
            else if e = 1 then -(2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2) else 0 := by
          set D : ℝ := x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2
          have hD : D ≠ 0 := hdn1
          have h0 : sixDimPosRicciDiag x 0 + sixDimPosWeights 0 x =
              D / (4 * x.1 0 ^ 2 * x.1 1) := by
            simp only [sixDimPosRicciDiag, sixDimPosWeights, D]
            norm_num; field_simp [hx 0, hx 1]
          have h1 : sixDimPosRicciDiag x 1 + sixDimPosWeights 1 x =
              D / (4 * x.1 0 * x.1 1 ^ 2) := by
            simp only [sixDimPosRicciDiag, sixDimPosWeights, D]
            norm_num; field_simp [hx 0, hx 1]
          have hfact :
              sixDimPosPhiCoord e x * (2 * sixDimPosRicciDiag x 0 * sixDimPosRicciDiag x 1) +
              (2 * sixDimPosPhiCoord e x) * (sixDimPosWeights 0 x * sixDimPosRicciDiag x 1 +
                sixDimPosWeights 1 x * sixDimPosRicciDiag x 0) +
              sixDimPosPhiCoord e x * (2 * sixDimPosWeights 0 x * sixDimPosWeights 1 x) =
              2 * sixDimPosPhiCoord e x * (sixDimPosRicciDiag x 0 + sixDimPosWeights 0 x) *
                (sixDimPosRicciDiag x 1 + sixDimPosWeights 1 x) := by ring
          rw [hfact, h0, h1]
          rcases (by fin_cases e <;> simp :
              e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · change 2 * (-(2 * x.1 0 * x.1 1 ^ 2 * (x.1 0 + 2 * x.1 1)) / D ^ 2) *
                (D / (4 * x.1 0 ^ 2 * x.1 1)) * (D / (4 * x.1 0 * x.1 1 ^ 2)) =
                -(x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
            field_simp [hx 0, hx 1, hD]; ring
          · change 2 * (-(2 * x.1 0 ^ 2 * x.1 1 * (2 * x.1 0 + x.1 1)) / D ^ 2) *
                (D / (4 * x.1 0 ^ 2 * x.1 1)) * (D / (4 * x.1 0 * x.1 1 ^ 2)) =
                -(2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2)
            field_simp [hx 0, hx 1, hD]; ring
          all_goals simp [sixDimPosPhiCoord]
        rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · norm_num; split_ifs at hrhs ⊢ <;> linear_combination hrhs
        · norm_num; split_ifs at hrhs ⊢ <;> linear_combination -hrhs
        · norm_num; split_ifs at hrhs ⊢ <;> linear_combination hrhs
        · norm_num; split_ifs at hrhs ⊢ <;> linear_combination -hrhs
      · have hc := pair_cancel a b hab h01 (sixDimPosPhiCoord e x)
        have hne : ¬(a = b ∧ b = a) := fun h ↦ hab h.1
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [h01, ↓reduceIte, hne, and_self, zero_mul, zero_add]
          linear_combination hc
        · simp only [h01, ↓reduceIte, hne, and_self, zero_mul, zero_add]
          linear_combination -hc
  · have hcd : ¬(a = c ∧ b = d) := fun h ↦ hmatch (Or.inl h)
    have hdc : ¬(a = d ∧ b = c) := fun h ↦ hmatch (Or.inr h)
    have hlhs : ¬(((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
        ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) := by
      rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
    simp only [hcd, hdc, ↓reduceIte, zero_mul, sub_zero]
    by_cases h01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · have hcd01 : ¬((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)) := fun h ↦ hlhs ⟨h01, h⟩
      simp [h01, hcd01]
    · simp [h01]

private theorem sixDimPos_solve_coeffs (x : sixDimPosDomain) (e : Fin 6) (p q r s : ℝ)
    (h01 : evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
          coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
          coordVec sixDimPosDomain e x] =
      p * evalCovTensor0 (riemannField sixDimPosMetric x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x] +
        q * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x] +
        r * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x] +
        s * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (metricField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x])
    (h23 : evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
          coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
          coordVec sixDimPosDomain e x] =
      p * evalCovTensor0 (riemannField sixDimPosMetric x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x] +
        q * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x] +
        r * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x] +
        s * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (metricField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 3 x])
    (h02 : evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
          coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
          coordVec sixDimPosDomain e x] =
      p * evalCovTensor0 (riemannField sixDimPosMetric x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x] +
        q * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x] +
        r * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x] +
        s * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (metricField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x,
            coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 2 x])
    (h24 : evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
          coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
          coordVec sixDimPosDomain e x] =
      p * evalCovTensor0 (riemannField sixDimPosMetric x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x] +
        q * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x] +
        r * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x] +
        s * evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (metricField sixDimPosMetric) x)
          ![coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x,
            coordVec sixDimPosDomain 2 x, coordVec sixDimPosDomain 4 x]) :
    p = 0 ∧ q = sixDimPosPhiCoord e x ∧ r = 2 * sixDimPosPhiCoord e x ∧
      s = sixDimPosPhiCoord e x := by
  have hx (k : Fin 6) : x.1 k ≠ 0 := (sixDimPosDomain_coord_pos x k).ne'
  have hxpos (k : Fin 6) : 0 < x.1 k := sixDimPosDomain_coord_pos x k
  have hdn1 : x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2 ≠ 0 := by
    have := hxpos 0; have := hxpos 1; positivity
  have hdn2 : x.1 0 + x.1 1 + x.1 0 ^ 2 * x.1 1 ^ 2 * 4 ≠ 0 := by
    have := hxpos 0; have := hxpos 1; positivity
  have h01' : ((x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2 /
      (8 * x.1 0 ^ 3 * x.1 1 ^ 3)) * sixDimPosPhiCoord e x =
      -(evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
          coordVec sixDimPosDomain 0 x, coordVec sixDimPosDomain 1 x,
          coordVec sixDimPosDomain e x]) := by
    rcases (by fin_cases e <;> simp :
        e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [evalCovTensor0_covDerivField_riemannField_sixDimPos]
      norm_num; simp only [sixDimPosPhiCoord]
      field_simp [hx 0, hx 1, hdn1, hdn2]; ring
    · simp only [evalCovTensor0_covDerivField_riemannField_sixDimPos]
      norm_num; simp only [sixDimPosPhiCoord]
      field_simp [hx 0, hx 1, hdn1, hdn2]; ring
    all_goals
      rw [evalCovTensor0_covDerivField_riemannField_sixDimPos]
      simp [sixDimPosPhiCoord]
  simp only [evalCovTensor0_covDerivField_riemannField_sixDimPos,
    evalCovTensor0_riemannField_sixDimPos, evalCovTensor0_kn_ricci_ricci_sixDimPos,
    evalCovTensor0_kn_metric_ricci_sixDimPos, evalCovTensor0_kn_metric_metric_sixDimPos,
    sixDimPosWeights_apply, sixDimPosRicciDiag] at h01 h01' h23 h02 h24
  norm_num at h01 h01' h23 h02 h24
  have hs_eq : s = r - q := by
    have h24' : (-2 * (x.1 2 ^ 2 * x.1 4 ^ 2)⁻¹) * (q - r + s) = 0 := by
      have h24c := h24
      field_simp [hx 2, hx 4] at h24c ⊢
      linear_combination -h24c
    have hne : -2 * (x.1 2 ^ 2 * x.1 4 ^ 2)⁻¹ ≠ 0 := by
      refine mul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 (hx 2))
        (pow_ne_zero 2 (hx 4))))
    linarith [(mul_eq_zero.mp h24').resolve_left hne]
  have hp_eq : p = 0 := by
    subst hs_eq
    have h23' : p * (x.1 2 ^ 4)⁻¹ = 0 := by
      have h23c := h23
      field_simp [hx 2] at h23c ⊢
      linear_combination -h23c
    exact (mul_eq_zero.mp h23').resolve_right (inv_ne_zero (pow_ne_zero 4 (hx 2)))
  have hr_eq : r = 2 * q := by
    subst hs_eq hp_eq
    have h02' : x.1 1 / (4 * x.1 0 ^ 2 * x.1 1 ^ 2 * x.1 2 ^ 2) *
        (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) * (2 * q - r) = 0 := by
      have h02c := h02
      field_simp [hx 0, hx 1, hx 2] at h02c ⊢
      linear_combination -h02c
    have hpos1 : x.1 1 / (4 * x.1 0 ^ 2 * x.1 1 ^ 2 * x.1 2 ^ 2) *
        (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ≠ 0 := by
      have := hxpos 0; have := hxpos 1; have := hxpos 2; positivity
    linarith [(mul_eq_zero.mp h02').resolve_left hpos1]
  have hq_eq : q = sixDimPosPhiCoord e x := by
    subst hp_eq hr_eq hs_eq
    have hpos2 : (x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2 /
        (8 * x.1 0 ^ 3 * x.1 1 ^ 3) ≠ 0 := by
      have := hxpos 0; have := hxpos 1; positivity
    have h01_q : ((x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2 /
        (8 * x.1 0 ^ 3 * x.1 1 ^ 3)) * q =
        -(if e = 0 then (x.1 0 + 2 * x.1 1) / (4 * x.1 0 ^ 2 * x.1 1)
          else if e = 1 then (2 * x.1 0 + x.1 1) / (4 * x.1 0 * x.1 1 ^ 2) else 0) := by
      rw [h01]; field_simp [hx 0, hx 1]; ring
    have hdiff : ((x.1 0 + x.1 1 + 4 * x.1 0 ^ 2 * x.1 1 ^ 2) ^ 2 /
        (8 * x.1 0 ^ 3 * x.1 1 ^ 3)) * (q - sixDimPosPhiCoord e x) = 0 := by
      rw [mul_sub, h01_q, h01', sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos2)
  exact ⟨hp_eq, hq_eq, by rw [hr_eq, hq_eq], by rw [hs_eq, hr_eq, hq_eq]; ring⟩

private theorem sixDimPos_eval_eq_of_isSGK_terms (x : sixDimPosDomain) (e a b : Fin 6)
    (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1)
    (h : ∀ v : Fin 4 → TangentSpace (𝓡 6) x,
      evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
          (Fin.snoc v (coordVec sixDimPosDomain e x)) =
        π₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (riemannField sixDimPosMetric x) v +
          Φ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
              (ricciField sixDimPosMetric) x) v +
          Ψ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
              (ricciField sixDimPosMetric) x) v +
          Θ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
              (metricField sixDimPosMetric) x) v) :
    evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
        ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
          coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
          coordVec sixDimPosDomain e x] =
      π₁.1 x ![coordVec sixDimPosDomain e x] *
          evalCovTensor0 (riemannField sixDimPosMetric x)
            ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
              coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x] +
        Φ₁.1 x ![coordVec sixDimPosDomain e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
            ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
              coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x] +
        Ψ₁.1 x ![coordVec sixDimPosDomain e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (ricciField sixDimPosMetric) x)
            ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
              coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x] +
        Θ₁.1 x ![coordVec sixDimPosDomain e x] *
          evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
            (metricField sixDimPosMetric) x)
            ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
              coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x] := by
  have hsn : ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
      coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
      coordVec sixDimPosDomain e x] =
      Fin.snoc ![coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x,
        coordVec sixDimPosDomain a x, coordVec sixDimPosDomain b x]
        (coordVec sixDimPosDomain e x) := by ext i; fin_cases i <;> rfl
  rw [hsn]; exact h _

private theorem sixDimPos_solve_from_forms (x : sixDimPosDomain) (e : Fin 6)
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1}
    (hx : covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x =
      oneFormTensorProd π₁ (riemannField sixDimPosMetric) x +
      oneFormTensorProd Φ₁ (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
        (ricciField sixDimPosMetric)) x +
      oneFormTensorProd Ψ₁ (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
        (ricciField sixDimPosMetric)) x +
      oneFormTensorProd Θ₁ (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
        (metricField sixDimPosMetric)) x) :
    π₁.1 x ![coordVec sixDimPosDomain e x] = 0 ∧
      Φ₁.1 x ![coordVec sixDimPosDomain e x] = sixDimPosPhiCoord e x ∧
      Ψ₁.1 x ![coordVec sixDimPosDomain e x] = 2 * sixDimPosPhiCoord e x ∧
      Θ₁.1 x ![coordVec sixDimPosDomain e x] = sixDimPosPhiCoord e x := by
  have hev (v : Fin 4 → TangentSpace (𝓡 6) x) :
      evalCovTensor0 (covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x)
          (Fin.snoc v (coordVec sixDimPosDomain e x)) =
        π₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (riemannField sixDimPosMetric x) v +
          Φ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
              (ricciField sixDimPosMetric) x) v +
          Ψ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
              (ricciField sixDimPosMetric) x) v +
          Θ₁.1 x ![coordVec sixDimPosDomain e x] *
            evalCovTensor0 (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
              (metricField sixDimPosMetric) x) v := by
    have hs := congrArg (fun S ↦ evalCovTensor0 S (Fin.snoc v (coordVec sixDimPosDomain e x))) hx
    simpa only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
      Fin.snoc_last, Fin.init_snoc] using hs
  exact sixDimPos_solve_coeffs x e _ _ _ _
    (sixDimPos_eval_eq_of_isSGK_terms x e 0 1 π₁ Φ₁ Ψ₁ Θ₁ hev)
    (sixDimPos_eval_eq_of_isSGK_terms x e 2 3 π₁ Φ₁ Ψ₁ Θ₁ hev)
    (sixDimPos_eval_eq_of_isSGK_terms x e 0 2 π₁ Φ₁ Ψ₁ Θ₁ hev)
    (sixDimPos_eval_eq_of_isSGK_terms x e 2 4 π₁ Φ₁ Ψ₁ Θ₁ hev)

private theorem sixDimPosPhiCoord_zero_ne (x : sixDimPosDomain) : sixDimPosPhiCoord 0 x ≠ 0 := by
  have h0 := sixDimPosDomain_coord_pos x 0; have h1 := sixDimPosDomain_coord_pos x 1
  simp only [sixDimPosPhiCoord]
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

private theorem sdp_oneFormTensorProd_zero_left {k : ℕ}
    (T : TensorField0 (𝓡 6) sixDimPosDomain k) :
    oneFormTensorProd (0 : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1) T = 0 :=
  tensorField0_ext fun x v ↦ by
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last k)) := (Fin.snoc_init_self v).symm
    rw [hv, Pi.zero_apply, evalCovTensor0_zero, evalCovTensor0_oneFormTensorProd]
    change (0 : ℝ) * _ = 0; rw [zero_mul]

/-- Every point of `(0, ∞)^6` belongs to the properness locus `tensorSGKLocus` of Definition 2.3:
`(∇R)_x` is nowhere a `1`-form linear combination of `R_x`, `(S ∧ S)_x`, and `(g ∧ S)_x`. -/
theorem sixDimPos_tensorSGKLocus_eq_univ :
    tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric) = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro x; rw [mem_tensorSGKLocus]; intro ξ ζ θ hzero
  have hx : covDerivField sixDimPosMetric (riemannField sixDimPosMetric) x =
      oneFormTensorProd ξ (riemannField sixDimPosMetric) x +
      oneFormTensorProd ζ (kulkarniNomizuTensor0 (ricciField sixDimPosMetric)
        (ricciField sixDimPosMetric)) x +
      oneFormTensorProd θ (kulkarniNomizuTensor0 (metricField sixDimPosMetric)
        (ricciField sixDimPosMetric)) x +
      oneFormTensorProd (0 : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1)
        (kulkarniNomizuTensor0 (metricField sixDimPosMetric) (metricField sixDimPosMetric)) x := by
    rw [sdp_oneFormTensorProd_zero_left, Pi.zero_apply, add_zero, ← sub_eq_zero, ← hzero]
    abel
  have hsol := (sixDimPos_solve_from_forms x 0 hx).2.2.2
  change (0 : ℝ) = sixDimPosPhiCoord 0 x at hsol
  exact sixDimPosPhiCoord_zero_ne x hsol.symm

/-- `sixDimPosMetric` is not recurrent (`¬ K_6`) for any `1`-form `π₁`. -/
theorem sixDimPos_not_isRecurrent (π₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1) :
    ¬ IsRecurrentWith sixDimPosMetric π₁ := fun h ↦ by
  rw [isRecurrentWith_def, isTensorRecurrentWith_def] at h
  have hmem := (sixDimPos_tensorSGKLocus_eq_univ ▸ Set.mem_univ sixDimPosWitness :
    sixDimPosWitness ∈ tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric))
  rw [mem_tensorSGKLocus] at hmem
  exact hmem π₁ 0 0 (by simp [h, sdp_oneFormTensorProd_zero_left])

/-- `sixDimPosMetric` is not hyper generalized recurrent (`¬ HGK_6`) for any `(π₁, Ψ₁)`. -/
theorem sixDimPos_not_isHGK (π₁ Ψ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1) :
    ¬ IsHGKWith sixDimPosMetric π₁ Ψ₁ := fun h ↦ by
  rw [isHGKWith_def, isTensorHGKWith_def] at h
  have hmem := (sixDimPos_tensorSGKLocus_eq_univ ▸ Set.mem_univ sixDimPosWitness :
    sixDimPosWitness ∈ tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric))
  rw [mem_tensorSGKLocus] at hmem
  exact hmem π₁ 0 Ψ₁ (by simp [h, sdp_oneFormTensorProd_zero_left])

/-- `sixDimPosMetric` is not weakly generalized recurrent (`¬ WGK_6`) for any `(π₁, Ψ₁)`. -/
theorem sixDimPos_not_isWGK (π₁ Ψ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1) :
    ¬ IsWGKWith sixDimPosMetric π₁ Ψ₁ := fun h ↦ by
  rw [isWGKWith_def, isTensorWGKWith_def] at h
  have hmem := (sixDimPos_tensorSGKLocus_eq_univ ▸ Set.mem_univ sixDimPosWitness :
    sixDimPosWitness ∈ tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric))
  rw [mem_tensorSGKLocus] at hmem
  exact hmem π₁ Ψ₁ 0 (by simp [h, sdp_oneFormTensorProd_zero_left])

/-- Uniqueness of associated `1`-forms on `sixDimPosMetric`: `(0, sixDimPosPhi, 2 • sixDimPosPhi,
sixDimPosPhi)` is the **unique** `4`-tuple of smooth `1`-forms satisfying `IsSGKWith`. -/
theorem sixDimPos_unique_associated_forms
    (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1)
    (h : IsSGKWith sixDimPosMetric π₁ Φ₁ Ψ₁ Θ₁) :
    (π₁, Φ₁, Ψ₁, Θ₁) = (0, sixDimPosPhi, (2 : ℝ) • sixDimPosPhi, sixDimPosPhi) := by
  rw [isSGKWith_def, isTensorSGKWith_def] at h
  have hpt (x : sixDimPosDomain) (e : Fin 6) :=
    sixDimPos_solve_from_forms x e (congrFun h x)
  refine Prod.ext (oneForm_ext_coordVec sixDimPosDomain fun x e ↦ ?_)
    (Prod.ext (oneForm_ext_coordVec sixDimPosDomain fun x e ↦ ?_)
      (Prod.ext (oneForm_ext_coordVec sixDimPosDomain fun x e ↦ ?_)
        (oneForm_ext_coordVec sixDimPosDomain fun x e ↦ ?_)))
  · exact (hpt x e).1
  · rw [sixDimPosPhi_apply_coordVec]; exact (hpt x e).2.1
  · change Ψ₁.1 x ![coordVec sixDimPosDomain e x] =
      2 * sixDimPosPhi.1 x ![coordVec sixDimPosDomain e x]
    rw [sixDimPosPhi_apply_coordVec]; exact (hpt x e).2.2.1
  · rw [sixDimPosPhi_apply_coordVec]; exact (hpt x e).2.2.2

/-- **Erratum #1 proper witness (`main.tex:227–229`)**: `sixDimPosMetric` on `(0, ∞)^6` is
connected, globally `SGK_6`, satisfies the properness locus `tensorSGKLocus = Set.univ`
everywhere (hence is neither `K_6`, `HGK_6`, nor `WGK_6`), yet admits a **unique** `4`-tuple of
associated `1`-forms, refuting Theorem 3.1 even under Definition 2.3's locus condition. -/
theorem th31_false_on_proper_sixDimPos :
    ConnectedSpace sixDimPosDomain ∧
    tensorSGKLocus sixDimPosMetric (riemannField sixDimPosMetric) = Set.univ ∧
    (∀ π₁, ¬ IsRecurrentWith sixDimPosMetric π₁) ∧
    (∀ π₁ Ψ₁, ¬ IsHGKWith sixDimPosMetric π₁ Ψ₁) ∧
    (∀ π₁ Ψ₁, ¬ IsWGKWith sixDimPosMetric π₁ Ψ₁) ∧
    (∃ π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 6) sixDimPosDomain ℝ 1,
      IsSGKWith sixDimPosMetric π₁ Φ₁ Ψ₁ Θ₁ ∧
      ∀ π₁' Φ₁' Ψ₁' Θ₁', IsSGKWith sixDimPosMetric π₁' Φ₁' Ψ₁' Θ₁' →
        (π₁', Φ₁', Ψ₁', Θ₁') = (π₁, Φ₁, Ψ₁, Θ₁)) :=
  ⟨connectedSpace_sixDimPosDomain, sixDimPos_tensorSGKLocus_eq_univ,
    sixDimPos_not_isRecurrent, sixDimPos_not_isHGK, sixDimPos_not_isWGK,
    0, sixDimPosPhi, (2 : ℝ) • sixDimPosPhi, sixDimPosPhi, sixDimPos_isSGKWith,
    sixDimPos_unique_associated_forms⟩

end SixDimProper

end

end Papers.arxiv_1504_02535
