module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing
public import Papers.arxiv_1508_07526.Defs
public import Papers.arxiv_1508_07526.DiscHelpers
public import Papers.arxiv_1508_07526.JoinQuotients

import PaperLib.Topology.JordanCurve.PlanarGraph.CircleMap

/-!
# Topological Planarity of `ringJoinCycle`

Constructive topological planarity proof for `ringJoinCycle` (for all `n ≥ 3`), re-exporting
closed-disc drawing helpers (`DiscHelpers`) and quotient/adjacency lemmas (`JoinQuotients`):

- Each component `G i - p₂ i p₃ i` is embedded inside an angular sector disc `closedBall (C i) r`
  tangent to adjacent sector discs at the identified ring vertices `p₃ i = p₁ (i + 1)`.
- The central apex vertex is placed at `0 : ℂ` inside the inner star-convex hole, connected by
  radial spokes to each `p₂ i`.

## Main declarations

- `ringJoinCycle_isTopologicallyPlanar`
-/

public section

namespace Papers.arxiv_1508_07526

open Complex Function Metric Set SimpleGraph
open scoped unitInterval

/-! ### Topological planarity of `ringJoinCycle` (`n ≥ 3`) -/

section RingJoinPlanarity

/-- **Planarity of Construction 2 (`ringJoinCycle`)**: for every `n ≥ 3`, if each component `G i`
admits a closed-disc planar drawing with `[p₁ i, p₂ i, p₃ i]` in cyclic order on the boundary,
then `ringJoinCycle G p₁ p₂ p₃` is topologically planar. -/
theorem ringJoinCycle_isTopologicallyPlanar {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p₁ p₂ p₃ : ∀ i : Fin n, V i)
    (hdraw : ∀ i : Fin n, (G i).HasBoundaryDiscDrawing [p₁ i, p₂ i, p₃ i]) :
    (ringJoinCycle G p₁ p₂ p₃).IsTopologicallyPlanar := by
  classical
  have hn2 : 2 ≤ n := by omega
  have h1_val : ((1 : Fin n) : ℕ) = 1 := by
    simpa [Fin.coe_ofNat_eq_mod] using Nat.mod_eq_of_lt (show 1 < n by omega)
  have hp13 : ∀ i : Fin n, p₁ i ≠ p₃ i := fun i heq ↦ by
    have hnodup := (hdraw i).nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact hnodup.1.2 heq
  let α : ℝ := Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos hn_pos
  have hα_le : α ≤ Real.pi / 3 := by
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα_le (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hsin_lt : Real.sin α < 1 := by
    have hsq := Real.sin_sq_add_cos_sq α
    nlinarith [sq_pos_of_pos hcos_pos]
  let r : ℝ := Real.tan α
  let c : ℝ := 1 / Real.cos α
  let ρ : ℝ := (1 - Real.sin α) / Real.cos α
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have hc_pos : 0 < c := div_pos one_pos hcos_pos
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hsin_lt) hcos_pos
  let C : Fin n → ℂ := fun i ↦
    (c : ℂ) * Complex.exp (((2 * (i : ℝ) + 1) * α : ℝ) * Complex.I)
  let B : ℤ → ℂ := fun k ↦
    Complex.exp (((2 * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)
  let M : Fin n → ℂ := fun i ↦
    (ρ : ℂ) * Complex.exp (((2 * (i : ℝ) + 1) * α : ℝ) * Complex.I)
  have hB_period : ∀ k : ℤ, B (k + n) = B k := fun k ↦ by
    dsimp only [B]
    have harg : (((2 * ((k + n : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) =
        (((2 * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) +
          (((2 * (1 : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [α]
      push_cast
      field_simp [hn_ne]
    rw [harg, Complex.exp_add, complex_exp_mul_I_two_pi_int 1, mul_one]
  have hB_succ : ∀ i : Fin n, B ((i + 1 : Fin n) : ℕ) = B ((i : ℤ) + 1) := fun i ↦ by
    by_cases hi : (i : ℕ) + 1 < n
    · have hval : ((i + 1 : Fin n) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hi]
      rw [hval]
      push_cast
      rfl
    · have hi_eq : (i : ℕ) + 1 = n := by have := i.isLt; omega
      have hval : ((i + 1 : Fin n) : ℕ) = 0 := by
        rw [Fin.val_add, h1_val, hi_eq, Nat.mod_self]
      rw [hval, show ((i : ℤ) + 1) = (0 : ℤ) + n by omega, hB_period 0]
      rfl
  let θ₁ : Fin n → ℝ := fun i ↦ 2 * (i : ℝ) * α - Real.pi / 2
  let θ₂ : Fin n → ℝ := fun i ↦ 2 * ((i : ℝ) + 1) * α + Real.pi / 2
  let θ₃ : Fin n → ℝ := fun i ↦ (2 * (i : ℝ) + 1) * α + Real.pi
  have hL_cyc : ∀ i : Fin n,
      Circle.IsStrictCyclicList [Circle.exp (θ₁ i), Circle.exp (θ₂ i), Circle.exp (θ₃ i)] := by
    intro i
    let ang : Fin 3 → ℝ
      | 0 => θ₁ i
      | 1 => θ₂ i
      | 2 => θ₃ i
    have hmono : StrictMono ang := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        (dsimp only [ang, θ₁, θ₂, θ₃]; linarith)
    have hrng : ∀ a : Fin 3, ang a ∈ Ico (θ₁ i) (θ₁ i + 2 * Real.pi) := fun a ↦ by
      fin_cases a <;> dsimp only [ang, θ₁, θ₂, θ₃] <;> constructor <;> linarith
    have hcyc := PaperLib.Circle.isStrictCyclicList_of_strictMono_exp hmono hrng
    simpa [ang, List.ofFn_succ] using hcyc
  have hsector : ∀ i : Fin n,
      ∃ (νᵢ : V i → ℂ) (γᵢ : ∀ ⦃u v : V i⦄, (G i).Adj u v → _root_.Path (νᵢ u) (νᵢ v)),
        (G i).IsPlanarDrawing νᵢ γᵢ ∧
          (∀ x : V i, νᵢ x ∈ closedBall (C i) r) ∧
          (∀ ⦃u v : V i⦄ (h : (G i).Adj u v), range (γᵢ h) ⊆ closedBall (C i) r) ∧
          νᵢ (p₁ i) = B (i : ℤ) ∧ νᵢ (p₃ i) = B ((i : ℤ) + 1) ∧ νᵢ (p₂ i) = M i := by
    intro i
    have hperm : (G i).HasBoundaryDiscDrawing [p₁ i, p₃ i, p₂ i] :=
      hasBoundaryDiscDrawing_swap_last (hdraw i)
    obtain ⟨νᵢ, γᵢ, hDᵢ, hcb_v, hcb_e, hmap⟩ :=
      exists_isPlanarDrawing_closedBall hperm (hL_cyc i) rfl (C i) hr_pos
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    refine ⟨νᵢ, γᵢ, hDᵢ, hcb_v, hcb_e, ?_, ?_, ?_⟩
    · rw [hmap.1]
      dsimp only [C, r, B, θ₁, c]
      simp only [Int.cast_natCast]
      rw [show (2 * (i : ℝ) + 1) * α = 2 * (i : ℝ) * α + α by ring]
      exact ring_center_sub_boundary_fst α hcos_pos.ne' (2 * (i : ℝ) * α)
    · rw [hmap.2.1]
      dsimp only [C, r, B, θ₂, c]
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [show (2 * (i : ℝ) + 1) * α = 2 * ((i : ℝ) + 1) * α - α by ring]
      exact ring_center_sub_boundary_snd α hcos_pos.ne' (2 * ((i : ℝ) + 1) * α)
    · rw [hmap.2.2]
      dsimp only [C, r, M, θ₃, c, ρ]
      exact ring_center_sub_inner_mid α hcos_pos.ne' ((2 * (i : ℝ) + 1) * α)
  choose ν₀ γ₀ hD₀ hcb_v₀ hcb_e₀ hp₁_eq hp₃_eq hp₂_eq using hsector
  have hcompat : ∀ i : Fin n, ν₀ i (p₃ i) = ν₀ (i + 1) (p₁ (i + 1)) := fun i ↦ by
    rw [hp₃_eq i, hp₁_eq (i + 1), ← hB_succ i]
  let ν : RingJoinCycleVertex p₁ p₃ → ℂ := ringJoinCycleLift ν₀ 0 hcompat
  have hball_norm : ∀ i : Fin n, ∀ z ∈ closedBall (C i) r, ρ ≤ ‖z‖ := by
    intro i z hz
    rw [mem_closedBall_iff_norm] at hz
    have hC_norm : ‖C i‖ = c := by
      dsimp only [C]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri : ‖C i‖ ≤ ‖z‖ + ‖C i - z‖ := by
      calc ‖C i‖ = ‖z + (C i - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖C i - z‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri
    have hρ_eq : ρ = c - r := by
      dsimp only [ρ, c, r]; rw [Real.tan_eq_sin_div_cos]; ring
    linarith
  have hzero_not_cb : ∀ i : Fin n, (0 : ℂ) ∉ closedBall (C i) r := fun i hz ↦ by
    have h := hball_norm i 0 hz
    simp at h
    linarith
  have hcb_inter : ∀ {i j : Fin n}, i ≠ j → ∀ z : ℂ,
      z ∈ closedBall (C i) r → z ∈ closedBall (C j) r →
        (j = i + 1 ∧ z = B ((i : ℤ) + 1)) ∨ (i = j + 1 ∧ z = B ((j : ℤ) + 1)) := by
    intro i j hij z hzi hzj
    have hzi' : Complex.normSq (z - C i) ≤ r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hzi) 2
    have hzj' : Complex.normSq (z - C j) ≤ r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hzj) 2
    have hpara := normSq_add_normSq_midpoint z (C i) (C j)
    have hdiff_sq : Complex.normSq (C i - C j) =
        4 * c ^ 2 * Real.sin (((i : ℝ) - (j : ℝ)) * α) ^ 2 := by
      dsimp only [C]
      rw [← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_sub_exp]
      have harg : ((2 * (i : ℝ) + 1) * α - (2 * (j : ℝ) + 1) * α) / 2 =
          ((i : ℝ) - (j : ℝ)) * α := by ring
      rw [harg]
      ring
    have hr_sq : 4 * r ^ 2 = 4 * c ^ 2 * Real.sin α ^ 2 := by
      dsimp only [r, c]
      rw [Real.tan_eq_sin_div_cos]
      ring
    let d : ℕ := ((i : ℤ) - (j : ℤ)).natAbs
    have hd_pos : 1 ≤ d := by
      have : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      omega
    have hd_le : d ≤ n - 1 := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hsin_abs : Real.sin (((i : ℝ) - (j : ℝ)) * α) ^ 2 = Real.sin ((d : ℝ) * α) ^ 2 := by
      rcases le_or_gt (j : ℤ) (i : ℤ) with hle | hgt
      · have hd_eqZ : (d : ℤ) = (i : ℤ) - (j : ℤ) := Int.natAbs_of_nonneg (by omega)
        have hd_eq : (d : ℝ) = (i : ℝ) - (j : ℝ) := by exact_mod_cast hd_eqZ
        rw [hd_eq]
      · have hd_eq : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
          have : (d : ℤ) = (j : ℤ) - (i : ℤ) := by omega
          exact_mod_cast this
        rw [show ((i : ℝ) - (j : ℝ)) * α = -((d : ℝ) * α) by rw [hd_eq]; ring,
          Real.sin_neg, neg_sq]
    have h4r_le : 4 * r ^ 2 ≤ Complex.normSq (C i - C j) := by
      rw [hr_sq, hdiff_sq, hsin_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsin_le : Real.sin α ≤ Real.sin ((d : ℝ) * α) := by
        rcases eq_or_lt_of_le hd_pos with hd1 | hd_gt1
        · rw [← hd1, Nat.cast_one, one_mul]
        · rcases eq_or_lt_of_le hd_le with hdn | hd_ltn
          · have : (d : ℝ) * α = Real.pi - α := by
              rw [hdn]
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
              rw [hcast]
              dsimp only [α]
              field_simp [hn_pos.ne']
            rw [this, Real.sin_pi_sub]
          · refine (sin_gt_sin_of_Ioo hα_pos.le ?_ ?_).le
            · exact lt_mul_of_one_lt_left hα_pos (by exact_mod_cast hd_gt1)
            · have hcast : (d : ℝ) < (n : ℝ) - 1 := by
                have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
                rw [← hsub]
                exact_mod_cast hd_ltn
              calc (d : ℝ) * α < ((n : ℝ) - 1) * α := mul_lt_mul_of_pos_right hcast hα_pos
              _ = Real.pi - α := by dsimp only [α]; field_simp [hn_pos.ne']
      exact pow_le_pow_left₀ hsin_pos.le hsin_le 2
    by_cases hstrict : 4 * r ^ 2 < Complex.normSq (C i - C j)
    · exfalso; linarith [Complex.normSq_nonneg (2 * z - (C i + C j))]
    · have heq_norm : 4 * r ^ 2 = Complex.normSq (C i - C j) :=
        le_antisymm h4r_le (not_lt.mp hstrict)
      have hmid_zero : Complex.normSq (2 * z - (C i + C j)) = 0 :=
        le_antisymm (by linarith) (Complex.normSq_nonneg _)
      have hz_mid : z = (C i + C j) / 2 := by
        have hz2 : 2 * z - (C i + C j) = 0 := Complex.normSq_eq_zero.mp hmid_zero
        have : 2 * z = C i + C j := sub_eq_zero.mp hz2
        linear_combination this / 2
      have hsin_eq : Real.sin ((d : ℝ) * α) ^ 2 = Real.sin α ^ 2 := by
        rw [hr_sq, hdiff_sq, hsin_abs] at heq_norm
        have h4c : 4 * c ^ 2 ≠ 0 := by positivity
        exact mul_left_cancel₀ h4c heq_norm.symm
      have hd_cases : d = 1 ∨ d = n - 1 := by
        by_contra hneither
        push Not at hneither
        have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hneither.1)
        have hd_ltn : d < n - 1 := lt_of_le_of_ne hd_le hneither.2
        have hgt : Real.sin α < Real.sin ((d : ℝ) * α) := by
          refine sin_gt_sin_of_Ioo hα_pos.le
            (lt_mul_of_one_lt_left hα_pos (by exact_mod_cast hd_gt1)) ?_
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have hcast : (d : ℝ) < (n : ℝ) - 1 := hsub ▸ (Nat.cast_lt.mpr hd_ltn)
          calc (d : ℝ) * α < ((n : ℝ) - 1) * α := mul_lt_mul_of_pos_right hcast hα_pos
          _ = Real.pi - α := by dsimp only [α]; field_simp [hn_pos.ne']
        have hsq_lt : Real.sin α ^ 2 < Real.sin ((d : ℝ) * α) ^ 2 := by nlinarith
        linarith
      have h_adj_fin : j = i + 1 ∨ i = j + 1 := by
        rcases hd_cases with hd1 | hdn
        · have hij_int : (j : ℤ) = (i : ℤ) + 1 ∨ (i : ℤ) = (j : ℤ) + 1 := by omega
          rcases hij_int with hji | hij'
          · left; ext
            rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < n)]
            omega
          · right; ext
            rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega : (j : ℕ) + 1 < n)]
            omega
        · have hij_int : ((i : ℕ) = 0 ∧ (j : ℕ) = n - 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = n - 1) := by
            have := i.isLt; have := j.isLt; omega
          rcases hij_int with ⟨hi0, hj⟩ | ⟨hj0, hi⟩
          · right; ext
            rw [hi0, Fin.val_add, h1_val, hj, show n - 1 + 1 = n by omega, Nat.mod_self]
          · left; ext
            rw [hj0, Fin.val_add, h1_val, hi, show n - 1 + 1 = n by omega, Nat.mod_self]
      have hmid_eq : ∀ k : Fin n, (C k + C (k + 1)) / 2 = B ((k : ℤ) + 1) := fun k ↦ by
        have hC_succ : C (k + 1) =
            (c : ℂ) * Complex.exp (((2 * ((k : ℝ) + 1) + 1) * α : ℝ) * Complex.I) := by
          dsimp only [C]
          by_cases hk : (k : ℕ) + 1 < n
          · have hval : ((k + 1 : Fin n) : ℕ) = (k : ℕ) + 1 := by
              rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hk]
            rw [hval]
            push_cast
            rfl
          · have hk_eq : (k : ℕ) + 1 = n := by have := k.isLt; omega
            have hval : ((k + 1 : Fin n) : ℕ) = 0 := by
              rw [Fin.val_add, h1_val, hk_eq, Nat.mod_self]
            rw [hval]
            have harg : (((2 * ((k : ℝ) + 1) + 1) * α : ℝ) : ℂ) * Complex.I =
                (((2 * ((0 : ℕ) : ℝ) + 1) * α : ℝ) : ℂ) * Complex.I +
                  (((2 * (1 : ℤ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
              have hkn : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hk_eq
              rw [hkn]
              have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              dsimp only [α]
              push_cast
              field_simp [hn_ne]
              ring
            rw [harg, Complex.exp_add, complex_exp_mul_I_two_pi_int 1, mul_one]
        rw [hC_succ]
        dsimp only [C, B]
        have h1 : (((2 * (k : ℝ) + 1) * α : ℝ) : ℂ) * Complex.I =
            (((2 * (((k : ℤ) + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) +
              ((-(α : ℂ)) * Complex.I) := by
          push_cast; ring
        have h2 : (((2 * ((k : ℝ) + 1) + 1) * α : ℝ) : ℂ) * Complex.I =
            (((2 * (((k : ℤ) + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) +
              ((α : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, h2, Complex.exp_add, Complex.exp_add]
        have hfactor : ((c : ℂ) *
              (Complex.exp (((2 * (((k : ℤ) + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((-(α : ℂ)) * Complex.I)) +
            (c : ℂ) *
              (Complex.exp (((2 * (((k : ℤ) + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((α : ℂ) * Complex.I))) / 2 =
            Complex.exp (((2 * (((k : ℤ) + 1 : ℤ) : ℝ) * α : ℝ) : ℂ) * Complex.I) *
              (((1 / Real.cos α : ℝ) : ℂ) *
                (Complex.exp ((-(α : ℂ)) * Complex.I) + Complex.exp ((α : ℂ) * Complex.I)) /
                2) := by
          dsimp only [c]; ring
        rw [hfactor, ring_midpoint_cancel α hcos_pos.ne', mul_one]
      rcases h_adj_fin with rfl | rfl
      · left; exact ⟨rfl, hz_mid.trans (hmid_eq i)⟩
      · right; exact ⟨rfl, by rw [hz_mid, add_comm]; exact hmid_eq j⟩
  have hν_inj : Injective ν := by
    intro x y hxy
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    rcases x with _ | ⟨i, a⟩ <;> rcases y with _ | ⟨j, b⟩
    · rfl
    · exfalso
      have hcb := hcb_v₀ j b
      change (0 : ℂ) = ν₀ j b at hxy
      rw [← hxy] at hcb
      exact hzero_not_cb j hcb
    · exfalso
      have hcb := hcb_v₀ i a
      change ν₀ i a = 0 at hxy
      rw [hxy] at hcb
      exact hzero_not_cb i hcb
    · change ν₀ i a = ν₀ j b at hxy
      by_cases hij : i = j
      · subst hij
        rw [(hD₀ i).injective_vertex hxy]
      · have hcb₁ := hcb_v₀ i a
        have hcb₂ := hcb_v₀ j b
        rw [hxy] at hcb₁
        rcases hcb_inter hij (ν₀ j b) hcb₁ hcb₂ with ⟨rfl, hzb⟩ | ⟨rfl, hzb⟩
        · have ha_eq : a = p₃ i :=
            (hD₀ i).injective_vertex (hxy.trans hzb |>.trans (hp₃_eq i).symm)
          have hb_eq : b = p₁ (i + 1) :=
            (hD₀ (i + 1)).injective_vertex
              (hzb.trans (hB_succ i).symm |>.trans (hp₁_eq (i + 1)).symm)
          subst ha_eq; subst hb_eq
          exact ringJoinCycleIn_end_eq p₁ p₃ i
        · have hb_eq : b = p₃ j :=
            (hD₀ j).injective_vertex (hzb.trans (hp₃_eq j).symm)
          have ha_eq : a = p₁ (j + 1) :=
            (hD₀ (j + 1)).injective_vertex
              ((hxy.trans hzb).trans (hB_succ j).symm |>.trans (hp₁_eq (j + 1)).symm)
          subst ha_eq; subst hb_eq
          exact (ringJoinCycleIn_end_eq p₁ p₃ j).symm
  let isSpoke (x y : RingJoinCycleVertex p₁ p₃) : Prop :=
    ∃ i : Fin n, s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ i (p₂ i)) = s(x, y)
  have hnonspoke : ∀ {x y : RingJoinCycleVertex p₁ p₃},
      (ringJoinCycle G p₁ p₂ p₃).Adj x y → ¬ isSpoke x y →
        ∃ (i : Fin n) (a b : V i), (G i).Adj a b ∧
          ringJoinCycleIn p₁ p₃ i a = x ∧ ringJoinCycleIn p₁ p₃ i b = y := by
    intro x y hadj hnsp
    rcases (ringJoinCycle_adj_iff G p₁ p₂ p₃).mp hadj with ⟨_, ⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩⟩
    · have hab' : (G i).Adj a b := (deleteEdges_adj.mp hab).1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨i, a, b, hab', ha, hb⟩
      · exact ⟨i, b, a, hab'.symm, hb, ha⟩
    · exact (hnsp ⟨i, heq⟩).elim
  let γ : ∀ ⦃x y : RingJoinCycleVertex p₁ p₃⦄,
      (ringJoinCycle G p₁ p₂ p₃).Adj x y → _root_.Path (ν x) (ν y) := fun x y hadj ↦
    if hsp : isSpoke x y then
      _root_.Path.segment (ν x) (ν y)
    else
      let w := hnonspoke hadj hsp
      let i := w.choose
      let a := w.choose_spec.choose
      let b := w.choose_spec.choose_spec.choose
      let spec := w.choose_spec.choose_spec.choose_spec
      (γ₀ i spec.1).cast
        ((congrArg ν spec.2.1.symm).trans (ringJoinCycleLift_in ν₀ 0 hcompat i a))
        ((congrArg ν spec.2.2.symm).trans (ringJoinCycleLift_in ν₀ 0 hcompat i b))
  have hγ_spoke : ∀ {x y : RingJoinCycleVertex p₁ p₃}
      (hadj : (ringJoinCycle G p₁ p₂ p₃).Adj x y),
      isSpoke x y → ⇑(γ hadj) = ⇑(_root_.Path.segment (ν x) (ν y)) := by
    intro x y hadj hsp
    dsimp only [γ]
    split_ifs
    rfl
  have hγ_nonspoke : ∀ {x y : RingJoinCycleVertex p₁ p₃}
      (hadj : (ringJoinCycle G p₁ p₂ p₃).Adj x y),
      ¬ isSpoke x y →
        ∃ (i : Fin n) (a b : V i) (hab : (G i).Adj a b),
          ringJoinCycleIn p₁ p₃ i a = x ∧ ringJoinCycleIn p₁ p₃ i b = y ∧
          ⇑(γ hadj) = ⇑(γ₀ i hab) := by
    intro x y hadj hsp
    let w := hnonspoke hadj hsp
    refine ⟨w.choose, w.choose_spec.choose, w.choose_spec.choose_spec.choose,
      w.choose_spec.choose_spec.choose_spec.1,
      w.choose_spec.choose_spec.choose_spec.2.1,
      w.choose_spec.choose_spec.choose_spec.2.2, ?_⟩
    dsimp only [γ]
    split_ifs
    rw [_root_.Path.cast_coe]
  have hspoke_ioo : ∀ {x y : RingJoinCycleVertex p₁ p₃} (i : Fin n),
      s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ i (p₂ i)) = s(x, y) →
      {z : ℂ} → z ∈ _root_.Path.segment (ν x) (ν y) '' Ioo (0 : unitInterval) 1 →
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (t : ℂ) * M i ∧ ‖z‖ = t * ρ := by
    intro x y i heq z hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have hM_norm : ‖M i‖ = ρ := by
      dsimp only [M]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hνc : ν (ringJoinCycleCenter p₁ p₃) = 0 := rfl
    have hνp : ν (ringJoinCycleIn p₁ p₃ i (p₂ i)) = M i := by simp [ν, hp₂_eq i]
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(s : ℝ), hs0, hs1, ?_, ?_⟩
      · rw [← hx, ← hy, hνc, hνp, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        simp [Complex.real_smul]
      · rw [← hx, ← hy, hνc, hνp, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hs0.le, hM_norm]
    · refine ⟨1 - (s : ℝ), sub_pos.mpr hs1, sub_lt_self 1 hs0, ?_, ?_⟩
      · rw [← hx, ← hy, hνc, hνp, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        simp [Complex.real_smul]
      · rw [← hx, ← hy, hνc, hνp, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        simp only [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hs1).le,
          hM_norm]
  have hcomp_vertex : ∀ {i j : Fin n} {a b : V i} (hab : (G i).Adj a b) (u : V j),
      ν₀ j u ∉ γ₀ i hab '' Ioo (0 : unitInterval) 1 := by
    intro i j a b hab u hmem
    by_cases hij : i = j
    · subst hij
      exact (hD₀ i).vertex_notMem_image_Ioo hab u hmem
    · have hz_cb : ν₀ j u ∈ closedBall (C i) r :=
        hcb_e₀ i hab (image_subset_range _ _ hmem)
      rcases hcb_inter hij (ν₀ j u) hz_cb (hcb_v₀ j u) with ⟨rfl, hzb⟩ | ⟨rfl, hzb⟩
      · have hp3 : ν₀ i (p₃ i) = ν₀ (i + 1) u := by rw [hp₃_eq i, hzb]
        exact (hD₀ i).vertex_notMem_image_Ioo hab (p₃ i) (hp3 ▸ hmem)
      · have hp1 : ν₀ (j + 1) (p₁ (j + 1)) = ν₀ j u := by
          rw [hp₁_eq (j + 1), hB_succ j, hzb]
        exact (hD₀ (j + 1)).vertex_notMem_image_Ioo hab (p₁ (j + 1)) (hp1 ▸ hmem)
  have hcomp_disjoint : ∀ {x y x' y' : RingJoinCycleVertex p₁ p₃}
      {i j : Fin n} {a b : V i} {c' d' : V j}
      (hab : (G i).Adj a b) (hcd : (G j).Adj c' d'),
      ringJoinCycleIn p₁ p₃ i a = x → ringJoinCycleIn p₁ p₃ i b = y →
      ringJoinCycleIn p₁ p₃ j c' = x' → ringJoinCycleIn p₁ p₃ j d' = y' →
      s(x, y) ≠ s(x', y') →
      Disjoint (γ₀ i hab '' Ioo (0 : unitInterval) 1) (γ₀ j hcd '' Ioo (0 : unitInterval) 1) := by
    intro x y x' y' i j a b c' d' hab hcd hax hby hcx hdy hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hne_ab : s(a, b) ≠ s(c', d') := fun heq ↦ hne <| by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hax, ← hby, ← hcx, ← hdy]
        · rw [← hax, ← hby, ← hcx, ← hdy, Sym2.eq_swap]
      exact Set.disjoint_left.mp ((hD₀ i).disjoint_image_Ioo hab hcd hne_ab) hz hz'
    · have hcb₁ : z ∈ closedBall (C i) r := hcb_e₀ i hab (image_subset_range _ _ hz)
      have hcb₂ : z ∈ closedBall (C j) r := hcb_e₀ j hcd (image_subset_range _ _ hz')
      rcases hcb_inter hij z hcb₁ hcb₂ with ⟨rfl, hzb⟩ | ⟨rfl, hzb⟩
      · exact (hD₀ i).vertex_notMem_image_Ioo hab (p₃ i) ((hp₃_eq i).trans hzb.symm ▸ hz)
      · exact (hD₀ (j + 1)).vertex_notMem_image_Ioo hab (p₁ (j + 1))
          (((hp₁_eq (j + 1)).trans (hB_succ j)).trans hzb.symm ▸ hz)
  refine IsPlanarDrawing.of_unsymmetrized hν_inj γ ?_ ?_ ?_
  · intro x y hadj
    by_cases hsp : isSpoke x y
    · intro u v huv
      have heq := hγ_spoke hadj hsp
      have huv' : _root_.Path.segment (ν x) (ν y) u = _root_.Path.segment (ν x) (ν y) v := by
        simpa [heq] using huv
      exact _root_.Path.segment_injective_of_ne (hν_inj.ne hadj.ne) huv'
    · obtain ⟨i, _, _, hab, _, _, hcoe⟩ := hγ_nonspoke hadj hsp
      intro u v huv
      have huv' : γ₀ i hab u = γ₀ i hab v := by simpa [hcoe] using huv
      exact (hD₀ i).injective_arc hab huv'
  · intro x y hadj w hmem
    by_cases hsp : isSpoke x y
    · rw [hγ_spoke hadj hsp] at hmem
      obtain ⟨i, heq⟩ := hsp
      obtain ⟨t, ht0, _, _, hnorm⟩ := hspoke_ioo i heq hmem
      induction w using Quotient.inductionOn with | _ w =>
      rcases w with _ | ⟨j, u⟩
      · have h0 : ν (ringJoinCycleCenter p₁ p₃) = 0 := rfl
        change ‖ν (ringJoinCycleCenter p₁ p₃)‖ = t * ρ at hnorm
        rw [h0, norm_zero] at hnorm
        nlinarith
      · have hcb : ‖ν (ringJoinCycleIn p₁ p₃ j u)‖ ≥ ρ := hball_norm j _ (hcb_v₀ j u)
        change ‖ν (ringJoinCycleIn p₁ p₃ j u)‖ = t * ρ at hnorm
        rw [hnorm] at hcb
        nlinarith
    · obtain ⟨i, _, _, hab, _, _, hcoe⟩ := hγ_nonspoke hadj hsp
      rw [hcoe] at hmem
      have hz_cb : ν w ∈ closedBall (C i) r :=
        hcb_e₀ i hab (image_subset_range _ _ hmem)
      induction w using Quotient.inductionOn with | _ w =>
      rcases w with _ | ⟨j, u⟩
      · exact hzero_not_cb i hz_cb
      · change ν₀ j u ∈ _ at hmem
        exact hcomp_vertex hab u hmem
  · intro x y x' y' hadj hadj' hne
    by_cases hsp : isSpoke x y <;> by_cases hsp' : isSpoke x' y'
    · rw [hγ_spoke hadj hsp, hγ_spoke hadj' hsp']
      refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      obtain ⟨i, heq⟩ := hsp
      obtain ⟨j, heq'⟩ := hsp'
      obtain ⟨s, hs0, -, hzs, hns⟩ := hspoke_ioo i heq hz
      obtain ⟨t, ht0, -, hzt, hnt⟩ := hspoke_ioo j heq' hz'
      have hst : s = t := by nlinarith
      subst hst
      have hexp : Complex.exp (((2 * (i : ℝ) + 1) * α : ℝ) * Complex.I) =
          Complex.exp (((2 * (j : ℝ) + 1) * α : ℝ) * Complex.I) := by
        have hmul : ((s * ρ : ℝ) : ℂ) * Complex.exp (((2 * (i : ℝ) + 1) * α : ℝ) * Complex.I) =
            ((s * ρ : ℝ) : ℂ) * Complex.exp (((2 * (j : ℝ) + 1) * α : ℝ) * Complex.I) := by
          have : (s : ℂ) * M i = (s : ℂ) * M j := hzs.symm.trans hzt
          dsimp only [M] at this
          simpa [mul_assoc, Complex.ofReal_mul] using this
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hs0 hρ_pos).ne') hmul
      have hcexp : Circle.exp ((2 * (i : ℝ) + 1) * α) = Circle.exp ((2 * (j : ℝ) + 1) * α) :=
        Subtype.ext (by simpa only [Circle.coe_exp] using hexp)
      have hrng_k : ∀ k : Fin n, (2 * (k : ℝ) + 1) * α ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
        fun k ↦ by
          refine ⟨by positivity, ?_⟩
          rw [zero_add]
          have hk : (2 * (k : ℝ) + 1) < 2 * (n : ℝ) := by
            have := k.isLt
            have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          calc (2 * (k : ℝ) + 1) * α < (2 * (n : ℝ)) * α := mul_lt_mul_of_pos_right hk hα_pos
          _ = 2 * Real.pi := by dsimp only [α]; field_simp [hn_pos.ne']
      have heq_ang := Circle.exp_injOn_Ico (by linarith [Real.two_pi_pos])
        (hrng_k i) (hrng_k j) hcexp
      have hij : i = j := by
        have h1 : (2 * (i : ℝ) + 1) = (2 * (j : ℝ) + 1) := mul_right_cancel₀ hα_pos.ne' heq_ang
        exact Fin.ext
          (Nat.cast_injective (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ)))
      subst hij
      exact hne (heq.symm.trans heq')
    · obtain ⟨j, _, _, hab', _, _, hcoe'⟩ := hγ_nonspoke hadj' hsp'
      rw [hγ_spoke hadj hsp, hcoe']
      refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      obtain ⟨i, heq⟩ := hsp
      obtain ⟨_, _, _, hnorm⟩ := hspoke_ioo i heq hz
      have hcb_z := hball_norm j z (hcb_e₀ j hab' (image_subset_range _ _ hz'))
      nlinarith
    · obtain ⟨i, _, _, hab, _, _, hcoe⟩ := hγ_nonspoke hadj hsp
      rw [hcoe, hγ_spoke hadj' hsp']
      refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      obtain ⟨j, heq'⟩ := hsp'
      obtain ⟨_, _, _, hnorm⟩ := hspoke_ioo j heq' hz'
      have hcb_z := hball_norm i z (hcb_e₀ i hab (image_subset_range _ _ hz))
      nlinarith
    · obtain ⟨i, _, _, hab, hax, hby, hcoe⟩ := hγ_nonspoke hadj hsp
      obtain ⟨j, _, _, hcd, hcx, hdy, hcoe'⟩ := hγ_nonspoke hadj' hsp'
      rw [hcoe, hcoe']
      exact hcomp_disjoint hab hcd hax hby hcx hdy hne

end RingJoinPlanarity

end Papers.arxiv_1508_07526

end
