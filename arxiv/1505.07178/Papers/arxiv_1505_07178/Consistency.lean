module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinghui Wang and Shuhe Hu, "A note on the
   strong consistency of M-estimates in linear models", arXiv:1505.07178 (v1),
   https://arxiv.org/abs/1505.07178. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_07178.WeightedSLLN
public import Papers.arxiv_1505_07178.Whitening

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli

/-!
# Strong Consistency of M-Estimates in Linear Models (`arXiv:1505.07178v1`)

Complete proof of **Theorem 1** (Wang & Hu, 2015) and **Theorem A** (Zhao, 2002) for convex
M-estimates in the linear regression model `Y_i = ⟪x_i, β₀⟫ + e_i` (`main.tex`,
`arXiv:1505.07178v1`, lines 54–70 and Appendix lines 91–269):
1. **Uniform nonlinear score-increment lower bound (`ae_eventually_sphere_nonlinear_lower_bound`,
   `main.tex:121–191`)**: Cover the unit sphere in `EuclideanSpace ℝ (Fin p)` by closed balls of
   radius `r_n = 1 / (6n)` of polynomial cardinality (`≤ (⌊12 √p n⌋₊ + 1)^p`), pick the signed
   worst-case representative `γ_{ij}` in each closed ball, apply score coercivity `(4)` and Fubini
   (`intervalIntegral_integral_swap`), and concentrate the centered score increments across the
   cover via Bennett's inequality and Borel–Cantelli (`∑_n 2 C.card exp(-c n^δ) < ∞` for `δ > 0`).
2. **Uniform linear score-sum bound (`ae_eventually_sphere_linear_upper_bound`,
   `main.tex:192–239`)**: Apply `choi_sung_weighted_slln` when `δ = 1` (using only `L^1`
   integrability of `ψ(e_0)`, deduced automatically from `(3)` and `(4)` via
   `integrable_score_of_hasScoreRegularity`) and `weighted_slln_of_rpow_integrable` when
   `0 < δ < 1` (under `E |ψ(e_0)|^{1/δ} < ∞`) to each of the `p` coordinates of
   `n^{-δ/2} ∑_{i < n} x_{ni} ψ(e_i)`.
3. **Convexity confinement & Chen–Zhao spectral rate (`strongConsistency_mEstimate`,
   `strongConsistency_mEstimate_zhao`, `main.tex:240–269`)**: Combine (1) and (2) on the boundary
   sphere of radius `ε n^{δ/2}`, apply `norm_sqrt_sub_le_of_sphere_pos` to confine
   `‖S_n^{1/2} (βhat_n - β₀)‖ ≤ ε n^{δ/2}`, and conclude `βhat_n → β₀` a.s. via
   `norm_le_const_mul_rpow_norm_sqrt_designGram`. Both global-sequence (`IsMEstimate`) and
   eventual-minimizer (`∀ ω, ∀ᶠ n in atTop, IsMinOn ...`) formulations are provided.

## Main declarations

- `Papers.arxiv_1505_07178.ae_eventually_sphere_nonlinear_lower_bound`: uniform almost-sure lower
  bound `(C₁ / 8) * ε^2 * n^δ` on `I_{1n}(u)` over `‖u‖ = 1` (Eq. `(A.7)`, `main.tex:190`).
- `Papers.arxiv_1505_07178.ae_eventually_sphere_linear_upper_bound`: uniform almost-sure upper
  bound `(C₁ / 16) * ε^2 * n^δ` on `|I_{2n}(u)|` over `‖u‖ = 1` (Eq. `(A.8)`, `main.tex:238`).
- `Papers.arxiv_1505_07178.strongConsistency_mEstimate_eventually`,
  `Papers.arxiv_1505_07178.strongConsistency_mEstimate`: **Theorem 1** (`main.tex:66–70`), strong
  consistency `βhat_n → β₀` a.s. under `d_n = O(n^{-1})` without any `q > 1` moment assumption on
  `ψ(e_0)`.
- `Papers.arxiv_1505_07178.strongConsistency_mEstimate_zhao_eventually`,
  `Papers.arxiv_1505_07178.strongConsistency_mEstimate_zhao`: **Theorem A** (`main.tex:55–63`,
  Zhao 2002), strong consistency `βhat_n → β₀` a.s. for all `δ ∈ (0, 1]`.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Theorem A (`lines 55–63`), Theorem 1 (`lines 66–70`), and
  Proof of Theorem 1 (`lines 91–269`).

## Formalization notes

- `main.tex:154, 164, 181, 238, 242`: minor constant typos in intermediate displays (`|w_{ni}' γ|`
  has `√C₂` rather than `C₂` on line 154; line 181 writes `2 ∑ 2 exp(...)` before reverting to `2`
  on line 182; Eq. `(A.8)` on line 238 and line 242 write `C₂ ε^2 n / 16` where `C₁ ε^2 n / 16` is
  needed to subtract from `C₁ ε^2 n / 8` in Eq. `(A.7)` on line 190). All constants are tracked
  exact and proved cleanly in Lean.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1505_07178

section NonlinearTermConcentration

variable {p : ℕ}

private lemma nat_ge_max_design_posDef {x : ℕ → EuclideanSpace ℝ (Fin p)} {n₀ N_d n : ℕ}
    (hS₀ : (designGram x n₀).PosDef) (hn : max (max n₀ N_d) 1 ≤ n) :
    n₀ ≤ n ∧ N_d ≤ n ∧ 1 ≤ n ∧ (0 : ℝ) < n ∧ (designGram x n).PosDef := by
  have hn0 : n₀ ≤ n := ((le_max_left n₀ N_d).trans (le_max_left _ 1)).trans hn
  have hn_d : N_d ≤ n := ((le_max_right n₀ N_d).trans (le_max_left _ 1)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  exact ⟨hn0, hn_d, hn1, Nat.cast_pos.mpr hn1, designGram_posDef_of_le hS₀ hn0⟩

/-- Worst-case point `γ_{ij} ∈ closedBall c r` minimizing `∫_0^{⟪w, γ⟫} (ψ(u + t) - ψ(u)) dt`:
returns the point of `closedBall c r` closest to the hyperplane `⟪w, ·⟫ = 0` (`main.tex:123–128`).
-/
private noncomputable def ballClosestZero (w c : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  if ‖w‖ = 0 then c
  else if r * ‖w‖ < ⟪w, c⟫_ℝ then c - (r / ‖w‖) • w
  else if ⟪w, c⟫_ℝ < -(r * ‖w‖) then c + (r / ‖w‖) • w
  else c - (⟪w, c⟫_ℝ / ‖w‖ ^ 2) • w

private lemma ballClosestZero_mem_closedBall (w c : EuclideanSpace ℝ (Fin p)) {r : ℝ}
    (hr : 0 ≤ r) :
    ballClosestZero w c r ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  dsimp only [ballClosestZero]
  split_ifs with hw hpos hneg
  · simp [hr]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hwn.ne']
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hwn.ne']
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    have habs : |⟪w, c⟫_ℝ| ≤ r * ‖w‖ := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hwn)]
    calc (|⟪w, c⟫_ℝ| / ‖w‖ ^ 2) * ‖w‖ = |⟪w, c⟫_ℝ| / ‖w‖ := by
          field_simp [hwn.ne']
      _ ≤ r := (div_le_iff₀ hwn).mpr habs

private lemma inner_ballClosestZero_bounds (w c u : EuclideanSpace ℝ (Fin p)) {r : ℝ}
    (hu : u ∈ Metric.closedBall c r) :
    let γ := ballClosestZero w c r
    (0 ≤ ⟪w, γ⟫_ℝ ∧ ⟪w, γ⟫_ℝ ≤ ⟪w, u⟫_ℝ) ∨
      (⟪w, u⟫_ℝ ≤ ⟪w, γ⟫_ℝ ∧ ⟪w, γ⟫_ℝ ≤ 0) := by
  intro γ
  have hdist : ‖u - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hcs : |⟪w, u⟫_ℝ - ⟪w, c⟫_ℝ| ≤ r * ‖w‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm w (u - c)).trans
      (mul_comm ‖w‖ ‖u - c‖ ▸ mul_le_mul_of_nonneg_right hdist (norm_nonneg w))
  have hcs_low : ⟪w, c⟫_ℝ - r * ‖w‖ ≤ ⟪w, u⟫_ℝ := by linarith [(abs_le.mp hcs).1]
  have hcs_high : ⟪w, u⟫_ℝ ≤ ⟪w, c⟫_ℝ + r * ‖w‖ := by linarith [(abs_le.mp hcs).2]
  dsimp only [γ, ballClosestZero]
  split_ifs with hw hpos hneg
  · have hw0 : w = 0 := norm_eq_zero.mp hw
    simp [hw0]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    left
    have hval : ⟪w, c - (r / ‖w‖) • w⟫_ℝ = ⟪w, c⟫_ℝ - r * ‖w‖ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hwn.ne']
    rw [hval]
    exact ⟨by linarith, hcs_low⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    right
    have hval : ⟪w, c + (r / ‖w‖) • w⟫_ℝ = ⟪w, c⟫_ℝ + r * ‖w‖ := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hwn.ne']
    rw [hval]
    exact ⟨hcs_high, by linarith⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hw)
    have hval : ⟪w, c - (⟪w, c⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos hwn).ne', sub_self]
    rw [hval]
    rcases le_total 0 ⟪w, u⟫_ℝ with hu0 | hu0
    · exact Or.inl ⟨le_rfl, hu0⟩
    · exact Or.inr ⟨hu0, le_rfl⟩

private lemma intervalIntegral_ballClosestZero_le {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (w c u : EuclideanSpace ℝ (Fin p)) {r : ℝ}
    (hu : u ∈ Metric.closedBall c r) (y : ℝ) :
    ∫ t in (0 : ℝ)..⟪w, ballClosestZero w c r⟫_ℝ, (ψ (y + t) - ψ y) ≤
      ∫ t in (0 : ℝ)..⟪w, u⟫_ℝ, (ψ (y + t) - ψ y) := by
  have hf_mono : Monotone (fun t : ℝ ↦ ψ (y + t) - ψ y) := fun a b hab ↦
    sub_le_sub_right (hψ (by linarith)) _
  rcases inner_ballClosestZero_bounds w c u hu with ⟨_, hle⟩ | ⟨hle, _⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := ⟪w, ballClosestZero w c r⟫_ℝ) (c := ⟪w, u⟫_ℝ)
      hf_mono.intervalIntegrable hf_mono.intervalIntegrable]
    have hrem : 0 ≤ ∫ t in ⟪w, ballClosestZero w c r⟫_ℝ..⟪w, u⟫_ℝ, (ψ (y + t) - ψ y) :=
      intervalIntegral.integral_nonneg hle fun t ht ↦
        sub_nonneg.mpr (hψ (by linarith [ht.1]))
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := ⟪w, ballClosestZero w c r⟫_ℝ) (c := ⟪w, u⟫_ℝ)
      hf_mono.intervalIntegrable hf_mono.intervalIntegrable]
    have hrem : 0 ≤ ∫ t in ⟪w, ballClosestZero w c r⟫_ℝ..⟪w, u⟫_ℝ, (ψ (y + t) - ψ y) := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
      have : ψ (y + t) ≤ ψ y := hψ (by linarith [ht.2])
      linarith
    linarith

private lemma measurable_intervalIntegral_score_sub {ψ : ℝ → ℝ} (hψ : Monotone ψ) (d : ℝ) :
    Measurable (fun y : ℝ ↦ ∫ t in (0 : ℝ)..d, (ψ (y + t) - ψ y)) := by
  have hshift_int : ∀ y a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ψ (y + t)) volume a b :=
    fun y a b ↦ (Monotone.intervalIntegrable (fun u v huv ↦ hψ (by linarith)))
  have heq : (fun y : ℝ ↦ ∫ t in (0 : ℝ)..d, (ψ (y + t) - ψ y)) =
      fun y ↦ (∫ t in (0 : ℝ)..d, ψ (y + t)) - d * ψ y := by
    ext y
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ ψ y) volume 0 d :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hshift_int y 0 d) h2, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  rw [heq]
  have hm_int : Measurable (fun y : ℝ ↦ ∫ t in (0 : ℝ)..d, ψ (y + t)) := by
    rcases le_total 0 d with hd0 | hd0
    · refine Monotone.measurable fun a b hab ↦
        intervalIntegral.integral_mono_on hd0 (hshift_int a 0 d) (hshift_int b 0 d)
          fun t _ ↦ hψ (by linarith)
    · refine Antitone.measurable fun a b hab ↦ ?_
      have hsym_a : (∫ t in (0 : ℝ)..d, ψ (a + t)) = -∫ t in d..0, ψ (a + t) :=
        intervalIntegral.integral_symm d 0
      have hsym_b : (∫ t in (0 : ℝ)..d, ψ (b + t)) = -∫ t in d..0, ψ (b + t) :=
        intervalIntegral.integral_symm d 0
      rw [hsym_a, hsym_b, neg_le_neg_iff]
      exact intervalIntegral.integral_mono_on hd0 (hshift_int a d 0) (hshift_int b d 0)
        fun t _ ↦ hψ (by linarith)
  exact hm_int.sub (measurable_const.mul hψ.measurable)

private lemma sum_sq_ballClosestZero_ge_half {x : ℕ → EuclideanSpace ℝ (Fin p)} {n : ℕ}
    (hS : (designGram x n).PosDef) (hn1 : 1 ≤ n) (hd_le : leverageMax x n ≤ 1)
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) (s : ℝ) :
    (1 / 2 : ℝ) * s ^ 2 ≤
      ∑ i ∈ Finset.range n,
        ⟪s • whitenedDesign x n i,
          ballClosestZero (s • whitenedDesign x n i) (c : EuclideanSpace ℝ (Fin p))
            (1 / (6 * (n : ℝ)))⟫_ℝ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set r : ℝ := 1 / (6 * (n : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  set γ : ℕ → EuclideanSpace ℝ (Fin p) := fun i ↦
    ballClosestZero (s • whitenedDesign x n i) (c : EuclideanSpace ℝ (Fin p)) r
  have hc_norm : ‖(c : EuclideanSpace ℝ (Fin p))‖ = 1 := norm_eq_of_mem_sphere c
  have hγ_dist : ∀ i, ‖γ i - (c : EuclideanSpace ℝ (Fin p))‖ ≤ r := fun i ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm, γ] using
      ballClosestZero_mem_closedBall (s • whitenedDesign x n i) (c : EuclideanSpace ℝ (Fin p)) hr_nn
  have hγ_add_norm : ∀ i, ‖γ i + (c : EuclideanSpace ℝ (Fin p))‖ ≤ 2 + r := fun i ↦ by
    have hrew : γ i + (c : EuclideanSpace ℝ (Fin p)) =
        (γ i - (c : EuclideanSpace ℝ (Fin p))) + (2 : ℝ) • (c : EuclideanSpace ℝ (Fin p)) := by
      module
    calc ‖γ i + (c : EuclideanSpace ℝ (Fin p))‖
        = ‖(γ i - (c : EuclideanSpace ℝ (Fin p))) +
            (2 : ℝ) • (c : EuclideanSpace ℝ (Fin p))‖ := by rw [hrew]
      _ ≤ ‖γ i - (c : EuclideanSpace ℝ (Fin p))‖ +
            ‖(2 : ℝ) • (c : EuclideanSpace ℝ (Fin p))‖ := norm_add_le _ _
      _ ≤ r + 2 := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two, hc_norm, mul_one]
          linarith [hγ_dist i]
      _ = 2 + r := add_comm _ _
  have hdiff_each : ∀ i ∈ Finset.range n,
      |⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2 -
        ⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2| ≤
        r * (2 + r) := fun i hi ↦ by
    have hin : i < n := Finset.mem_range.mp hi
    have hnorm_xi : ‖whitenedDesign x n i‖ ^ 2 ≤ 1 :=
      (norm_sq_whitenedDesign_le_leverageMax hS hin).trans hd_le
    have hfac : ⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2 -
        ⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 =
        ⟪whitenedDesign x n i, γ i - (c : EuclideanSpace ℝ (Fin p))⟫_ℝ *
          ⟪whitenedDesign x n i, γ i + (c : EuclideanSpace ℝ (Fin p))⟫_ℝ := by
      rw [inner_sub_right, inner_add_right]
      ring
    rw [hfac, abs_mul]
    calc |⟪whitenedDesign x n i, γ i - (c : EuclideanSpace ℝ (Fin p))⟫_ℝ| *
          |⟪whitenedDesign x n i, γ i + (c : EuclideanSpace ℝ (Fin p))⟫_ℝ|
        ≤ (‖whitenedDesign x n i‖ * ‖γ i - (c : EuclideanSpace ℝ (Fin p))‖) *
            (‖whitenedDesign x n i‖ * ‖γ i + (c : EuclideanSpace ℝ (Fin p))‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ = ‖whitenedDesign x n i‖ ^ 2 *
            (‖γ i - (c : EuclideanSpace ℝ (Fin p))‖ *
              ‖γ i + (c : EuclideanSpace ℝ (Fin p))‖) := by ring
      _ ≤ 1 * (r * (2 + r)) :=
          mul_le_mul hnorm_xi
            (mul_le_mul (hγ_dist i) (hγ_add_norm i) (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = r * (2 + r) := one_mul _
  have hr_bound : (n : ℝ) * (r * (2 + r)) ≤ 1 / 2 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hr_sixth : r ≤ 1 / 6 := by
      dsimp only [r]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2r : 2 + r ≤ 13 / 6 := by linarith
    calc (n : ℝ) * (r * (2 + r))
        ≤ (n : ℝ) * ((1 / (6 * (n : ℝ))) * (13 / 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2r hr_nn) hn_pos.le
      _ = 13 / 36 := by field_simp [hn_pos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  have hsum_c : ∑ i ∈ Finset.range n,
      ⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 = 1 := by
    rw [sum_inner_whitenedDesign_sq hS, hc_norm, one_pow]
  have hsum_diff : ∑ i ∈ Finset.range n,
      (⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 -
        ⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2) ≤ 1 / 2 := by
    calc ∑ i ∈ Finset.range n,
          (⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2 -
            ⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2)
        ≤ ∑ i ∈ Finset.range n,
            |⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2 -
              ⟪whitenedDesign x n i, (c : EuclideanSpace ℝ (Fin p))⟫_ℝ ^ 2| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_sub_comm]
          exact le_abs_self _
      _ ≤ ∑ _i ∈ Finset.range n, r * (2 + r) := Finset.sum_le_sum hdiff_each
      _ = (n : ℝ) * (r * (2 + r)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := hr_bound
  have hsum_γ : 1 / 2 ≤ ∑ i ∈ Finset.range n, ⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2 := by
    rw [Finset.sum_sub_distrib, hsum_c] at hsum_diff
    linarith
  have hscale : ∑ i ∈ Finset.range n, ⟪s • whitenedDesign x n i, γ i⟫_ℝ ^ 2 =
      s ^ 2 * ∑ i ∈ Finset.range n, ⟪whitenedDesign x n i, γ i⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left]
    simp only [conj_trivial]
    ring
  rw [hscale]
  nlinarith [sq_nonneg s]

private lemma integral_intervalIntegral_score_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {eᵢ : Ω → ℝ} {ψ : ℝ → ℝ} {Δ C₀ : ℝ}
    (heᵢ : AEMeasurable eᵢ P) (hψ : Monotone ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hint0 : Integrable (fun ω ↦ ψ (eᵢ ω)) P)
    {d : ℝ} (hd : |d| < Δ) :
    Integrable (fun ω ↦ ∫ t in (0 : ℝ)..d, (ψ (eᵢ ω + t) - ψ (eᵢ ω))) P ∧
      ∫ ω, (∫ t in (0 : ℝ)..d, (ψ (eᵢ ω + t) - ψ (eᵢ ω))) ∂P =
        ∫ t in (0 : ℝ)..d, (∫ ω, ψ (eᵢ ω + t) ∂P - ∫ ω, ψ (eᵢ ω) ∂P) := by
  have hΔ : 0 < Δ := lt_of_le_of_lt (abs_nonneg d) hd
  have hosc' := (hasOscillationBound_def ψ Δ C₀).mp hosc
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 := hosc' 0 (Δ / 2) (half_pos hΔ) (half_lt_self hΔ)
    have h2 : 0 ≤ ψ (0 + Δ / 2) - ψ 0 := sub_nonneg.mpr (hψ (by linarith))
    linarith
  let e₀ : Ω → ℝ := heᵢ.mk eᵢ
  have he₀_m : Measurable e₀ := heᵢ.measurable_mk
  have he₀_ae : eᵢ =ᵐ[P] e₀ := heᵢ.ae_eq_mk
  let F : ℝ → Ω → ℝ := fun t ω ↦ ψ (e₀ ω + t) - ψ (e₀ ω)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable (fun q : ℝ × Ω ↦ ψ (e₀ q.2 + q.1)) :=
      hψ.measurable.comp ((he₀_m.comp measurable_snd).add measurable_fst)
    have hm2 : Measurable (fun q : ℝ × Ω ↦ ψ (e₀ q.2)) :=
      hψ.measurable.comp (he₀_m.comp measurable_snd)
    exact hm1.sub hm2
  have hfin_uIoc : IsFiniteMeasure (volume.restrict (Set.uIoc 0 d)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top isCompact_uIcc.measure_lt_top.ne (measure_mono uIoc_subset_uIcc))
  have hprod_fin : IsFiniteMeasure ((volume.restrict (Set.uIoc 0 d)).prod P) :=
    @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ hfin_uIoc inferInstance
  have hF_bound : ∀ t ∈ Set.uIoc 0 d, ∀ ω, |F t ω| ≤ C₀ := by
    intro t ht ω
    have ht_lt : |t| < Δ := by
      rcases le_total 0 d with hd0 | hd0
      · rw [Set.uIoc_of_le hd0] at ht
        rw [abs_of_pos ht.1]
        exact lt_of_le_of_lt ht.2 (by rwa [abs_of_nonneg hd0] at hd)
      · rw [Set.uIoc_of_ge hd0] at ht
        have ht_le : t ≤ 0 := ht.2
        rw [abs_of_nonpos ht_le]
        linarith [ht.1, (abs_lt.mp hd).1]
    rw [abs_le]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hup : 0 ≤ ψ (e₀ ω) - ψ (e₀ ω + t) := sub_nonneg.mpr (hψ (by linarith))
      have hdn : ψ (e₀ ω) - ψ (e₀ ω + t) ≤ C₀ := by
        have := hosc' (e₀ ω + t) (-t) (by linarith) (by rwa [abs_of_neg ht_neg] at ht_lt)
        simpa [add_assoc] using this
      dsimp only [F]
      constructor <;> linarith
    · dsimp only [F]
      simp [hC₀_nn]
    · have hup := hosc' (e₀ ω) t ht_pos (by rwa [abs_of_pos ht_pos] at ht_lt)
      have hdn : 0 ≤ ψ (e₀ ω + t) - ψ (e₀ ω) := sub_nonneg.mpr (hψ (by linarith))
      dsimp only [F]
      constructor <;> linarith
  have hprod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 d)).prod P) := by
    have hconst : Integrable (fun _ : ℝ × Ω ↦ C₀)
        ((volume.restrict (Set.uIoc 0 d)).prod P) :=
      @integrable_const _ _ _ _ _ hprod_fin C₀
    have hae_mem : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.uIoc 0 d)).prod P,
        q.1 ∈ Set.uIoc 0 d :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_uIoc)
    refine hconst.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [hae_mem] with q hq
    rw [Real.norm_eq_abs]
    exact hF_bound q.1 hq q.2
  have hswap := (MeasureTheory.intervalIntegral_integral_swap hprod_int).symm
  have hint_F_right : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..d, F t ω) P := by
    rcases le_total 0 d with hd0 | hd0
    · have h1 := hprod_int.integral_prod_right
      refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le hd0, Set.uIoc_of_le hd0]
    · have h1 := hprod_int.integral_prod_right.neg
      refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
      change -(∫ x in Set.uIoc 0 d, F x ω) = ∫ t in (0 : ℝ)..d, F t ω
      rw [intervalIntegral.integral_of_ge hd0, Set.uIoc_of_ge hd0]
  have hint_orig : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..d, (ψ (eᵢ ω + t) - ψ (eᵢ ω))) P := by
    refine hint_F_right.congr ?_
    filter_upwards [he₀_ae] with ω hω
    simp [F, hω]
  refine ⟨hint_orig, ?_⟩
  have hint_eq : ∫ ω, (∫ t in (0 : ℝ)..d, (ψ (eᵢ ω + t) - ψ (eᵢ ω))) ∂P =
      ∫ ω, (∫ t in (0 : ℝ)..d, F t ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he₀_ae] with ω hω
    simp [F, hω]
  rw [hint_eq, hswap]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  have ht_in : t ∈ Set.uIoc 0 d := ht
  have hFt_int : Integrable (F t) P :=
    Integrable.of_bound
      ((hψ.measurable.comp (he₀_m.add_const t)).sub (hψ.measurable.comp he₀_m)).aestronglyMeasurable
      C₀ (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bound t ht_in ω)
  have hint0_e₀ : Integrable (fun ω ↦ ψ (e₀ ω)) P := by
    refine hint0.congr ?_
    filter_upwards [he₀_ae] with ω hω
    simp [hω]
  have hint_t_e₀ : Integrable (fun ω ↦ ψ (e₀ ω + t)) P := by
    have heq : (fun ω ↦ ψ (e₀ ω + t)) = fun ω ↦ F t ω + ψ (e₀ ω) := by ext ω; simp [F]
    rw [heq]
    exact hFt_int.add hint0_e₀
  have h1 : ∫ ω, F t ω ∂P = ∫ ω, ψ (e₀ ω + t) ∂P - ∫ ω, ψ (e₀ ω) ∂P :=
    integral_sub hint_t_e₀ hint0_e₀
  have h2 : ∫ ω, ψ (e₀ ω + t) ∂P = ∫ ω, ψ (eᵢ ω + t) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he₀_ae] with ω hω
    simp [hω]
  have h3 : ∫ ω, ψ (e₀ ω) ∂P = ∫ ω, ψ (eᵢ ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he₀_ae] with ω hω
    simp [hω]
  rw [h1, h2, h3]

/-- **Uniform nonlinear score-increment lower bound (`main.tex:121–191`)**: for any `δ > 0`,
`S_{n₀} > 0`, `d_n ≤ C₂ n^{-δ}`, subgradient selector `ψ` with oscillation bound `(3)` and score
regularity `(4)`, and any small radius parameter `ε > 0` satisfying `2 √C₂ ε < Δ`, almost surely
for all sufficiently large `n`, `(C₁ / 8) * ε^2 * n^δ` lower-bounds
`∑_{i < n} ∫_0^{⟪-(ε n^{δ/2}) x_{ni}, u⟫} (ψ(e_i + t) - ψ(e_i)) dt` uniformly over `‖u‖ = 1`.
-/
theorem ae_eventually_sphere_nonlinear_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {e : ℕ → Ω → ℝ} {ψ : ℝ → ℝ}
    {Δ C₀ C₁ C₂ δ ε : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε)
    (hε_small : 2 * √C₂ * ε < Δ)
    (hS₀ : (designGram x n₀).PosDef)
    (N_d : ℕ) (hd_decay : ∀ n ≥ N_d, leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ))
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hψ_mono : Monotone ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
      (C₁ / 8) * ε ^ 2 * (n : ℝ) ^ δ ≤
        ∑ i ∈ Finset.range n,
          ∫ t in (0 : ℝ)..⟪-(ε * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, u⟫_ℝ,
            (ψ (e i ω + t) - ψ (e i ω)) := by
  have he0_meas : AEMeasurable (e 0) P := (hid 0).aemeasurable_fst
  obtain ⟨hint0, hint_u⟩ :=
    integrable_score_of_hasScoreRegularity hΔ hC₁ he0_meas hψ_mono hosc hreg
  have hmean0 : ∫ ω, ψ (e 0 ω) ∂P = 0 := ((hasScoreRegularity_def P (e 0) ψ Δ C₁).mp hreg).1
  set C₃ : ℝ := 4 * C₀ * √C₂ * ε
  have hC₃_pos : 0 < C₃ := by positivity
  set c₄ : ℝ := C₁ * ε ^ 2 / (32 * C₃)
  have hc₄_pos : 0 < c₄ := by positivity
  have hd_le_one_ev : ∀ᶠ n : ℕ in atTop, C₂ * (n : ℝ) ^ (-δ) ≤ 1 := by
    have htend : Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C₂
    exact (htend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ (Set.mem_Iio.mp h).le
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      2 * (((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1) ^ p : ℕ) : ℝ) *
        Real.exp (-c₄ * (n : ℝ) ^ δ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    let M_poly : ℝ := 2 * (12 * √(p : ℝ) + 2) ^ p
    have hexp_lim : Tendsto (fun n : ℕ ↦
        M_poly * ((n : ℝ) ^ ((p : ℝ) + 2) * Real.exp (-c₄ * (n : ℝ) ^ δ))) atTop (𝓝 0) := by
      have hy_top : Tendsto (fun n : ℕ ↦ c₄ * (n : ℝ) ^ δ) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc₄_pos
          ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
      have hgamma := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (((p : ℝ) + 2) / δ) 1 zero_lt_one).comp hy_top
      have hscale : Tendsto (fun n : ℕ ↦
          (M_poly * c₄ ^ (-(((p : ℝ) + 2) / δ))) *
            ((c₄ * (n : ℝ) ^ δ) ^ (((p : ℝ) + 2) / δ) *
              Real.exp (-1 * (c₄ * (n : ℝ) ^ δ)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          hgamma.const_mul (M_poly * c₄ ^ (-(((p : ℝ) + 2) / δ)))
      refine hscale.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [Real.mul_rpow hc₄_pos.le (Real.rpow_nonneg hn_pos.le δ),
        ← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hδ.ne',
        show -1 * (c₄ * (n : ℝ) ^ δ) = -c₄ * (n : ℝ) ^ δ by ring]
      have hpow_c₄ : c₄ ^ (-(((p : ℝ) + 2) / δ)) * c₄ ^ (((p : ℝ) + 2) / δ) = 1 := by
        rw [← Real.rpow_add hc₄_pos, neg_add_cancel, Real.rpow_zero]
      calc (M_poly * c₄ ^ (-(((p : ℝ) + 2) / δ))) *
            ((c₄ ^ (((p : ℝ) + 2) / δ) * (n : ℝ) ^ ((p : ℝ) + 2)) *
              Real.exp (-c₄ * (n : ℝ) ^ δ))
          = M_poly * (c₄ ^ (-(((p : ℝ) + 2) / δ)) * c₄ ^ (((p : ℝ) + 2) / δ)) *
              ((n : ℝ) ^ ((p : ℝ) + 2) * Real.exp (-c₄ * (n : ℝ) ^ δ)) := by ring
        _ = M_poly * ((n : ℝ) ^ ((p : ℝ) + 2) * Real.exp (-c₄ * (n : ℝ) ^ δ)) := by
            rw [hpow_c₄, mul_one]
    filter_upwards [Filter.eventually_ge_atTop 1,
        hexp_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hfloor_le : ((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
        (12 * √(p : ℝ) + 2) * (n : ℝ) := by
      have hf : (⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ 12 * √(p : ℝ) * (n : ℝ) :=
        Nat.floor_le (by positivity)
      push_cast
      nlinarith
    have hcard_le : 2 * (((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1) ^ p : ℕ) : ℝ) ≤
        M_poly * (n : ℝ) ^ p := by
      push_cast
      calc 2 * ((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ : ℝ) + 1) ^ p
          ≤ 2 * ((12 * √(p : ℝ) + 2) * (n : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hfloor_le) p) zero_le_two
        _ = M_poly * (n : ℝ) ^ p := by dsimp only [M_poly]; rw [mul_pow]; ring
    have hle1 : M_poly * ((n : ℝ) ^ ((p : ℝ) + 2) * Real.exp (-c₄ * (n : ℝ) ^ δ)) ≤ 1 :=
      (Set.mem_Iio.mp hlt).le
    have hp_split : (n : ℝ) ^ p = (n : ℝ) ^ ((p : ℝ) + 2) * (n : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
      exact (Real.rpow_natCast (n : ℝ) p).symm
    calc 2 * (((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1) ^ p : ℕ) : ℝ) *
          Real.exp (-c₄ * (n : ℝ) ^ δ)
        ≤ (M_poly * (n : ℝ) ^ p) * Real.exp (-c₄ * (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = (M_poly * ((n : ℝ) ^ ((p : ℝ) + 2) * Real.exp (-c₄ * (n : ℝ) ^ δ))) *
            (n : ℝ) ^ (-2 : ℝ) := by
          rw [hp_split]; ring
      _ ≤ 1 * (n : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-2 : ℝ) := one_mul _
  let Bad : ℕ → Set Ω := fun n ↦
    {ω | ∃ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 ∧
      ∑ i ∈ Finset.range n,
        (∫ t in (0 : ℝ)..⟪-(ε * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, u⟫_ℝ,
          (ψ (e i ω + t) - ψ (e i ω))) <
        (C₁ / 8) * ε ^ 2 * (n : ℝ) ^ δ}
  have hBad_prob : ∀ᶠ n : ℕ in atTop, P.real (Bad n) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max (max n₀ N_d) 1),
        hd_le_one_ev, htail_ev] with n hn hd_one htail
    obtain ⟨_, hn_d, hn1, hn_pos, hSn⟩ := nat_ge_max_design_posDef hS₀ hn
    have hd_le1 : leverageMax x n ≤ 1 := (hd_decay n hn_d).trans hd_one
    set r_n : ℝ := 1 / (6 * (n : ℝ))
    have hr_pos : 0 < r_n := by positivity
    set s_n : ℝ := -(ε * (n : ℝ) ^ (δ / 2))
    obtain ⟨Cov, _, hCov_sub, hCov_card⟩ :=
      Metric.exists_finset_closedBall_sphere_cover
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)) hr_pos
    let d_ic : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 → ℕ → ℝ := fun c i ↦
      ⟪s_n • whitenedDesign x n i,
        ballClosestZero (s_n • whitenedDesign x n i) (c : EuclideanSpace ℝ (Fin p)) r_n⟫_ℝ
    have hd_ic_lt : ∀ c ∈ Cov, ∀ i < n, |d_ic c i| < 2 * √C₂ * ε := by
      intro c _ i hi
      set γ := ballClosestZero (s_n • whitenedDesign x n i) (c : EuclideanSpace ℝ (Fin p)) r_n
      have hγ_norm : ‖γ‖ < 2 := by
        have hdist : ‖γ - (c : EuclideanSpace ℝ (Fin p))‖ ≤ r_n := by
          simpa [Metric.mem_closedBall, dist_eq_norm, γ] using
            ballClosestZero_mem_closedBall (s_n • whitenedDesign x n i)
              (c : EuclideanSpace ℝ (Fin p)) hr_pos.le
        have hr_lt1 : r_n < 1 := by
          dsimp only [r_n]
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          exact (div_lt_one (by positivity)).mpr (by linarith)
        calc ‖γ‖ = ‖(γ - (c : EuclideanSpace ℝ (Fin p))) + (c : EuclideanSpace ℝ (Fin p))‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖γ - (c : EuclideanSpace ℝ (Fin p))‖ + ‖(c : EuclideanSpace ℝ (Fin p))‖ :=
              norm_add_le _ _
          _ = ‖γ - (c : EuclideanSpace ℝ (Fin p))‖ + 1 := by rw [norm_eq_of_mem_sphere c]
          _ < 1 + 1 := by linarith
          _ = 2 := by ring
      have hnorm_w : ‖s_n • whitenedDesign x n i‖ ≤ ε * √C₂ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs_s : |s_n| = ε * (n : ℝ) ^ (δ / 2) := by
          dsimp only [s_n]
          rw [abs_neg, abs_of_pos (by positivity)]
        have hxi : ‖whitenedDesign x n i‖ ≤ √C₂ * (n : ℝ) ^ (-δ / 2) := by
          calc ‖whitenedDesign x n i‖
              ≤ √(leverageMax x n) := norm_whitenedDesign_le_sqrt_leverageMax hSn hi
            _ ≤ √(C₂ * (n : ℝ) ^ (-δ)) := Real.sqrt_le_sqrt (hd_decay n hn_d)
            _ = √C₂ * √((n : ℝ) ^ (-δ)) := Real.sqrt_mul hC₂.le _
            _ = √C₂ * (n : ℝ) ^ (-δ / 2) := by
                rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (-δ)), ← Real.rpow_mul hn_pos.le]
                ring_nf
        calc |s_n| * ‖whitenedDesign x n i‖
            ≤ (ε * (n : ℝ) ^ (δ / 2)) * (√C₂ * (n : ℝ) ^ (-δ / 2)) := by
              rw [habs_s]
              exact mul_le_mul_of_nonneg_left hxi (by positivity)
          _ = ε * √C₂ * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ / 2)) := by ring
          _ = ε * √C₂ * 1 := by
              rw [← Real.rpow_add hn_pos, show δ / 2 + -δ / 2 = 0 by ring, Real.rpow_zero]
          _ = ε * √C₂ := mul_one _
      calc |d_ic c i| ≤ ‖s_n • whitenedDesign x n i‖ * ‖γ‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * √C₂) * ‖γ‖ := mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg _)
        _ < (ε * √C₂) * 2 := mul_lt_mul_of_pos_left hγ_norm (by positivity)
        _ = 2 * √C₂ * ε := by ring
    let g_mean : ℝ → ℝ := fun d ↦ ∫ t in (0 : ℝ)..d, (∫ y, ψ (e 0 y + t) ∂P)
    have hg_lb : ∀ c ∈ Cov,
        (C₁ / 4) * ε ^ 2 * (n : ℝ) ^ δ ≤ ∑ i ∈ Finset.range n, g_mean (d_ic c i) := by
      intro c hc
      have heach : ∀ i ∈ Finset.range n,
          (C₁ / 2) * (d_ic c i) ^ 2 ≤ g_mean (d_ic c i) := fun i hi ↦
        half_mul_sq_le_intervalIntegral_score_mean hψ_mono hint_u hreg
          ((hd_ic_lt c hc i (Finset.mem_range.mp hi)).trans hε_small)
      have hsum_sq := sum_sq_ballClosestZero_ge_half hSn hn1 hd_le1 c s_n
      have hs_sq : s_n ^ 2 = ε ^ 2 * (n : ℝ) ^ δ := by
        dsimp only [s_n]
        rw [neg_sq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)) 2,
          ← Real.rpow_mul hn_pos.le]
        ring_nf
      calc (C₁ / 4) * ε ^ 2 * (n : ℝ) ^ δ
          = (C₁ / 2) * ((1 / 2 : ℝ) * s_n ^ 2) := by rw [hs_sq]; ring
        _ ≤ (C₁ / 2) * ∑ i ∈ Finset.range n, (d_ic c i) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = ∑ i ∈ Finset.range n, (C₁ / 2) * (d_ic c i) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range n, g_mean (d_ic c i) := Finset.sum_le_sum heach
    let Y_ic : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 → ℕ → Ω → ℝ := fun c i ω ↦
      if i < n then
        (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) - g_mean (d_ic c i)
      else 0
    have hBad_sub : Bad n ⊆ ⋃ c ∈ Cov,
        {ω | (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, g_mean (d_ic c i)) <
          |∑ i ∈ Finset.range n, Y_ic c i ω|} := by
      intro ω hω
      rcases Set.mem_ofPred_eq.mp hω with ⟨u, hu_norm, hu_lt⟩
      let u_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
        ⟨u, by simp [hu_norm]⟩
      obtain ⟨c, hc_mem, huc_ball⟩ :=
        Set.mem_iUnion₂.mp (hCov_sub (Set.mem_univ u_sph))
      have huc_E : u ∈ Metric.closedBall (c : EuclideanSpace ℝ (Fin p)) r_n := by
        rw [Metric.mem_closedBall, Subtype.dist_eq] at huc_ball
        rwa [Metric.mem_closedBall]
      refine Set.mem_iUnion₂.mpr ⟨c, hc_mem, Set.mem_ofPred_eq.mpr ?_⟩
      have hsum_le : ∑ i ∈ Finset.range n,
            (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) ≤
          ∑ i ∈ Finset.range n,
            (∫ t in (0 : ℝ)..⟪s_n • whitenedDesign x n i, u⟫_ℝ,
              (ψ (e i ω + t) - ψ (e i ω))) :=
        Finset.sum_le_sum fun i _ ↦
          intervalIntegral_ballClosestZero_le hψ_mono _ _ u huc_E (e i ω)
      have hY_sum : ∑ i ∈ Finset.range n, Y_ic c i ω =
          (∑ i ∈ Finset.range n,
            (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω)))) -
          (∑ i ∈ Finset.range n, g_mean (d_ic c i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [Y_ic, Finset.mem_range.mp hi]
      have hμ_lb := hg_lb c hc_mem
      have hneg_gt : (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, g_mean (d_ic c i)) <
          -(∑ i ∈ Finset.range n, Y_ic c i ω) := by
        linarith
      exact hneg_gt.trans_le (neg_le_abs _)
    have hben_each : ∀ c ∈ Cov,
        P.real {ω | (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, g_mean (d_ic c i)) <
          |∑ i ∈ Finset.range n, Y_ic c i ω|} ≤
        2 * Real.exp (-c₄ * (n : ℝ) ^ δ) := by
      intro c hc
      set M_c : ℝ := ∑ i ∈ Finset.range n, g_mean (d_ic c i)
      have hMc_lb : (C₁ / 4) * ε ^ 2 * (n : ℝ) ^ δ ≤ M_c := hg_lb c hc
      have hMc_pos : 0 < M_c := lt_of_lt_of_le (by positivity) hMc_lb
      let φ : ℕ → ℝ → ℝ := fun i y ↦
        if i < n then
          (∫ t in (0 : ℝ)..(d_ic c i), (ψ (y + t) - ψ y)) - g_mean (d_ic c i)
        else 0
      have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ by
        by_cases hi : i < n
        · have heq : φ i = fun y ↦
              (∫ t in (0 : ℝ)..(d_ic c i), (ψ (y + t) - ψ y)) - g_mean (d_ic c i) := by
            ext y; simp [φ, hi]
          rw [heq]
          exact (measurable_intervalIntegral_score_sub hψ_mono _).sub measurable_const
        · have heq : φ i = fun _ ↦ 0 := by ext y; simp [φ, hi]
          rw [heq]
          exact measurable_const
      have hY_eq_φ : Y_ic c = fun i ω ↦ φ i (e i ω) := by ext i ω; rfl
      have hY_indep : iIndepFun (Y_ic c) P := by
        rw [hY_eq_φ]
        exact hindep.comp φ hφ_meas
      have hY_meas : ∀ i, AEMeasurable (Y_ic c i) P := fun i ↦ by
        rw [hY_eq_φ]
        exact (hφ_meas i).comp_aemeasurable (hid i).aemeasurable_fst
      have hZ_props : ∀ i < n,
          Integrable (fun ω ↦ ∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) P ∧
          (∫ ω, (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) ∂P =
            g_mean (d_ic c i)) := fun i hi ↦ by
        have hd_lt : |d_ic c i| < Δ := (hd_ic_lt c hc i hi).trans hε_small
        have hint_ei : Integrable (fun ω ↦ ψ (e i ω)) P :=
          ((hid i).comp hψ_mono.measurable).integrable_iff.mpr hint0
        obtain ⟨hint_i, hfub⟩ := integral_intervalIntegral_score_sub
          (hid i).aemeasurable_fst hψ_mono hosc hint_ei hd_lt
        refine ⟨hint_i, hfub.trans ?_⟩
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hid_t : IdentDistrib (fun ω ↦ ψ (e i ω + t)) (fun ω ↦ ψ (e 0 ω + t)) P P :=
          (hid i).comp (hψ_mono.measurable.comp (measurable_id.add_const t))
        have hid_0 : IdentDistrib (fun ω ↦ ψ (e i ω)) (fun ω ↦ ψ (e 0 ω)) P P :=
          (hid i).comp hψ_mono.measurable
        rw [hid_t.integral_eq, hid_0.integral_eq, hmean0, sub_zero]
      have hY_mean : ∀ i, ∫ ω, Y_ic c i ω ∂P = 0 := fun i ↦ by
        by_cases hi : i < n
        · obtain ⟨hint_i, hmean_i⟩ := hZ_props i hi
          have heq : Y_ic c i = fun ω ↦
              (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) - g_mean (d_ic c i) := by
            ext ω; simp [Y_ic, hi]
          rw [heq, integral_sub hint_i (integrable_const _), hmean_i, integral_const,
            probReal_univ, one_smul, sub_self]
        · have heq : Y_ic c i = fun _ ↦ 0 := by ext ω; simp [Y_ic, hi]
          simp [heq]
      have hZ_bound : ∀ i < n, ∀ ω,
          0 ≤ (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) ∧
          (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) ≤ C₃ / 2 := fun i hi ω ↦ by
        refine ⟨signed_intervalIntegral_score_sub_nonneg hψ_mono _ _, ?_⟩
        have hd_lt := hd_ic_lt c hc i hi
        calc ∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))
            ≤ C₀ * |d_ic c i| :=
              abs_intervalIntegral_score_sub_le hψ_mono hosc _ (hd_lt.trans hε_small)
          _ ≤ C₀ * (2 * √C₂ * ε) := mul_le_mul_of_nonneg_left hd_lt.le hC₀.le
          _ = C₃ / 2 := by dsimp only [C₃]; ring
      have hY_bound : ∀ i, ∀ᵐ ω ∂P, |Y_ic c i ω| ≤ C₃ := fun i ↦ Eventually.of_forall fun ω ↦ by
        by_cases hi : i < n
        · obtain ⟨hZ0, hZle⟩ := hZ_bound i hi ω
          obtain ⟨hint_i, hmean_i⟩ := hZ_props i hi
          have hg0 : 0 ≤ g_mean (d_ic c i) := by
            rw [← hmean_i]
            exact integral_nonneg fun y ↦ (hZ_bound i hi y).1
          have hgle : g_mean (d_ic c i) ≤ C₃ / 2 := by
            rw [← hmean_i]
            calc ∫ y, (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i y + t) - ψ (e i y))) ∂P
                ≤ ∫ _y, C₃ / 2 ∂P :=
                  integral_mono hint_i (integrable_const _) fun y ↦ (hZ_bound i hi y).2
              _ = C₃ / 2 := by simp
          have hY_val : Y_ic c i ω =
              (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) - g_mean (d_ic c i) := by
            simp [Y_ic, hi]
          rw [hY_val]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp [Y_ic, hi, hC₃_pos.le]
      have hY_sq : ∑ i ∈ Finset.range n, ∫ ω, (Y_ic c i ω) ^ 2 ∂P ≤ (C₃ / 2) * M_c := by
        calc ∑ i ∈ Finset.range n, ∫ ω, (Y_ic c i ω) ^ 2 ∂P
            ≤ ∑ i ∈ Finset.range n, (C₃ / 2) * g_mean (d_ic c i) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi' := Finset.mem_range.mp hi
              obtain ⟨hint_i, hmean_i⟩ := hZ_props i hi'
              have hvar := integral_sub_integral_sq_le_mul_integral (B := C₃ / 2) hint_i
                (fun ω ↦ (hZ_bound i hi' ω).1) (fun ω ↦ (hZ_bound i hi' ω).2)
              have heq : (fun ω ↦ (Y_ic c i ω) ^ 2) = fun ω ↦
                  ((∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i ω + t) - ψ (e i ω))) -
                    ∫ y, (∫ t in (0 : ℝ)..(d_ic c i), (ψ (e i y + t) - ψ (e i y))) ∂P) ^ 2 := by
                ext ω
                simp [Y_ic, hi', hmean_i]
              rw [heq, ← hmean_i]
              exact hvar
          _ = (C₃ / 2) * M_c := by rw [← Finset.mul_sum]
      have hben := bennett_abs_sum_gt_le_of_sum_sq_le hY_indep hC₃_pos hY_meas hY_mean
        hY_bound (by positivity : 0 < (1 / 2 : ℝ) * M_c) hY_sq
      refine hben.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hsimp_exp : -((1 / 2 : ℝ) * M_c) ^ 2 /
          (2 * C₃ * ((1 / 2 : ℝ) * M_c) + 2 * ((C₃ / 2) * M_c)) =
          -(M_c / (8 * C₃)) := by
        field_simp [hMc_pos.ne', hC₃_pos.ne']
        ring
      rw [hsimp_exp, show -c₄ * (n : ℝ) ^ δ = -(c₄ * (n : ℝ) ^ δ) by ring]
      refine neg_le_neg ?_
      rw [le_div_iff₀ (by positivity : 0 < 8 * C₃)]
      calc c₄ * (n : ℝ) ^ δ * (8 * C₃)
          = (C₁ / 4) * ε ^ 2 * (n : ℝ) ^ δ := by
            dsimp only [c₄]
            field_simp [hC₃_pos.ne']
            ring
        _ ≤ M_c := hMc_lb
    have hcard_eq : 2 * √(p : ℝ) / r_n = 12 * √(p : ℝ) * (n : ℝ) := by
      dsimp only [r_n]
      field_simp [hn_pos.ne']
      ring
    have hCov_le : (Cov.card : ℝ) ≤ (((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1) ^ p : ℕ) : ℝ) := by
      rw [← hcard_eq]
      exact_mod_cast hCov_card
    calc P.real (Bad n)
        ≤ P.real (⋃ c ∈ Cov,
            {ω | (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, g_mean (d_ic c i)) <
              |∑ i ∈ Finset.range n, Y_ic c i ω|}) :=
          measureReal_mono hBad_sub (measure_ne_top P _)
      _ ≤ ∑ c ∈ Cov, P.real
            {ω | (1 / 2 : ℝ) * (∑ i ∈ Finset.range n, g_mean (d_ic c i)) <
              |∑ i ∈ Finset.range n, Y_ic c i ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ Cov, 2 * Real.exp (-c₄ * (n : ℝ) ^ δ) := Finset.sum_le_sum hben_each
      _ = 2 * (Cov.card : ℝ) * Real.exp (-c₄ * (n : ℝ) ^ δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (((⌊12 * √(p : ℝ) * (n : ℝ)⌋₊ + 1) ^ p : ℕ) : ℝ) *
            Real.exp (-c₄ * (n : ℝ) ^ δ) := by gcongr
      _ ≤ (n : ℝ) ^ (-2 : ℝ) := htail
  have hsumm : Summable (fun n : ℕ ↦ P.real (Bad n)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).of_norm_bounded_eventually
      (Nat.cofinite_eq_atTop ▸ hBad_prob.mono fun n hn ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hn)
  have htop : (∑' n : ℕ, P (Bad n)) ≠ ⊤ := by
    rw [show (fun n : ℕ ↦ P (Bad n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (Bad n)) from
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem htop
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with n hn_not u hu_norm
  by_contra hlt
  exact hn_not ⟨u, hu_norm, not_le.mp hlt⟩

end NonlinearTermConcentration

section LinearTermSLLN

variable {p : ℕ}

/-- **Uniform linear score-sum bound (`main.tex:192–239`)**: under either `δ = 1` (using
`choi_sung_weighted_slln` with `L^1` score integrability) or `0 < δ < 1` with
`E |ψ(e_0)|^{1/δ} < ∞` (using `weighted_slln_of_rpow_integrable`), almost surely for all
sufficiently large `n`,
`∀ u, ‖u‖ = 1 → |∑_{i < n} ⟪-(ε n^{δ/2}) x_{ni}, u⟫ ψ(e_i)| ≤ (C₁ / 16) * ε^2 * n^δ`. -/
theorem ae_eventually_sphere_linear_upper_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {e : ℕ → Ω → ℝ} {ψ : ℝ → ℝ}
    {C₁ C₂ δ ε : ℝ} {n₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε)
    (hS₀ : (designGram x n₀).PosDef)
    (N_d : ℕ) (hd_decay : ∀ n ≥ N_d, leverageMax x n ≤ C₂ * (n : ℝ) ^ (-δ))
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hψ_meas : Measurable ψ)
    (hint0 : Integrable (fun ω ↦ ψ (e 0 ω)) P)
    (hmean0 : ∫ ω, ψ (e 0 ω) ∂P = 0)
    (hmom_sub : δ < 1 → Integrable (fun ω ↦ |ψ (e 0 ω)| ^ (1 / δ)) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
      |∑ i ∈ Finset.range n,
          ⟪-(ε * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, u⟫_ℝ * ψ (e i ω)| ≤
        (C₁ / 16) * ε ^ 2 * (n : ℝ) ^ δ := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ψ (e i ω)
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
  have hZ_id : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hid i).comp hψ_meas
  -- Coordinatewise SLLN: for each `k : Fin p`, `n^{-δ/2} ∑_{i < n} (x_{ni})_k ψ(e_i) → 0` a.s.
  have hcoord_ae : ∀ k : Fin p, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω) atTop (𝓝 0) := by
    intro k
    let a_k : ℕ → ℕ → ℝ := fun n i ↦
      if i < n then (n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k else 0
    have ha_sum_eq : ∀ n ω, ∑ i ∈ Finset.range n, a_k n i * Z i ω =
        ∑ i ∈ Finset.range n,
          ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω := fun n ω ↦
      Finset.sum_congr rfl fun i hi ↦ by simp [a_k, Finset.mem_range.mp hi]
    have ha_max : ∀ n ≥ max (max n₀ N_d) 1, ∀ i < n,
        |a_k n i| ≤ √C₂ * (n : ℝ) ^ (-δ) := by
      intro n hn i hi
      obtain ⟨_, hn_d, _, hn_pos, hSn⟩ := nat_ge_max_design_posDef hS₀ hn
      have hcoord_le : |(whitenedDesign x n i).ofLp k| ≤ ‖whitenedDesign x n i‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (whitenedDesign x n i) k
      have hxi : ‖whitenedDesign x n i‖ ≤ √C₂ * (n : ℝ) ^ (-δ / 2) := by
        calc ‖whitenedDesign x n i‖
            ≤ √(leverageMax x n) := norm_whitenedDesign_le_sqrt_leverageMax hSn hi
          _ ≤ √(C₂ * (n : ℝ) ^ (-δ)) := Real.sqrt_le_sqrt (hd_decay n hn_d)
          _ = √C₂ * √((n : ℝ) ^ (-δ)) := Real.sqrt_mul hC₂.le _
          _ = √C₂ * (n : ℝ) ^ (-δ / 2) := by
              rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (-δ)), ← Real.rpow_mul hn_pos.le]
              ring_nf
      simp only [a_k, hi, ↓reduceIte, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      calc (n : ℝ) ^ (-δ / 2) * |(whitenedDesign x n i).ofLp k|
          ≤ (n : ℝ) ^ (-δ / 2) * (√C₂ * (n : ℝ) ^ (-δ / 2)) :=
            mul_le_mul_of_nonneg_left (hcoord_le.trans hxi) (by positivity)
        _ = √C₂ * ((n : ℝ) ^ (-δ / 2) * (n : ℝ) ^ (-δ / 2)) := by ring
        _ = √C₂ * (n : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    rcases hδ1.eq_or_lt with rfl | hδ_lt
    · have hslln := choi_sung_weighted_slln hZ_indep hZ_id hint0 hmean0 a_k
        ⟨√C₂, by positivity, max (max n₀ N_d) 1, fun n hn i hi ↦ by
          have h := ha_max n hn i hi
          rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at h⟩
      refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ha_sum_eq n ω
    · have ha_sq : ∀ n ≥ max n₀ 1, ∑ i ∈ Finset.range n, a_k n i ^ 2 ≤ (n : ℝ) ^ (-δ) := by
        intro n hn
        have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
        have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hSn : (designGram x n).PosDef := designGram_posDef_of_le hS₀ hn0
        let e_k : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single k 1
        have he_norm : ‖e_k‖ ^ 2 = 1 := by simp [e_k]
        have hiso := sum_inner_whitenedDesign_sq hSn e_k
        rw [he_norm] at hiso
        have hinner_eq : ∀ i, ⟪whitenedDesign x n i, e_k⟫_ℝ = (whitenedDesign x n i).ofLp k :=
          fun i ↦ by simp [e_k, EuclideanSpace.single, PiLp.inner_apply]
        have hsum_eq : ∑ i ∈ Finset.range n, a_k n i ^ 2 = (n : ℝ) ^ (-δ) := by
          calc ∑ i ∈ Finset.range n, a_k n i ^ 2
              = ∑ i ∈ Finset.range n,
                  ((n : ℝ) ^ (-δ / 2)) ^ 2 * ⟪whitenedDesign x n i, e_k⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                simp [a_k, Finset.mem_range.mp hi, hinner_eq i, mul_pow]
            _ = ((n : ℝ) ^ (-δ / 2)) ^ 2 *
                  ∑ i ∈ Finset.range n, ⟪whitenedDesign x n i, e_k⟫_ℝ ^ 2 := by
                rw [← Finset.mul_sum]
            _ = (n : ℝ) ^ (-δ) := by
                rw [hiso, mul_one, ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 2)) 2,
                  ← Real.rpow_mul hn_pos.le]
                ring_nf
        exact hsum_eq.le
      have hslln := weighted_slln_of_rpow_integrable hδ0 hδ_lt hZ_indep hZ_id (hmom_sub hδ_lt)
        hmean0 a_k ⟨√C₂, by positivity, max (max n₀ N_d) 1, ha_max⟩ ⟨max n₀ 1, ha_sq⟩
      refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ha_sum_eq n ω
  filter_upwards [ae_all_iff.mpr hcoord_ae] with ω hω
  -- Norm of vector `V_n(ω) = n^{-δ/2} ∑_{i < n} ψ(e_i) x_{ni}` tends to `0`.
  have hsq_tend : Tendsto (fun n : ℕ ↦ ∑ k : Fin p,
      (∑ i ∈ Finset.range n,
        ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω) ^ 2) atTop (𝓝 0) := by
    have hfin : ∀ s : Finset (Fin p), Tendsto (fun n : ℕ ↦ ∑ k ∈ s,
        (∑ i ∈ Finset.range n,
          ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω) ^ 2) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd := ((hω a).pow 2).add ih
        simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hadd
        exact hadd.congr fun n ↦ (Finset.sum_insert ha).symm
    exact hfin Finset.univ
  have hnorm_tend : Tendsto (fun n : ℕ ↦ √(∑ k : Fin p,
      (∑ i ∈ Finset.range n,
        ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω) ^ 2)) atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rwa [Real.sqrt_zero] at hcomp
  filter_upwards [Filter.eventually_ge_atTop 1,
      hnorm_tend.eventually (Iio_mem_nhds (by positivity : 0 < (C₁ / 16) * ε))] with n hn1 hlt
  intro u hu_norm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let V_n : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun k : Fin p ↦
    ∑ i ∈ Finset.range n, ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω
  have hVn_norm : ‖V_n‖ ≤ (C₁ / 16) * ε := by
    have hsq : ‖V_n‖ = √(∑ k : Fin p,
        (∑ i ∈ Finset.range n,
          ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * Z i ω) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg V_n), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [V_n, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact (Set.mem_Iio.mp hlt).le
  have hlin_id : ∑ i ∈ Finset.range n,
        ⟪-(ε * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, u⟫_ℝ * ψ (e i ω) =
      -(ε * (n : ℝ) ^ δ) * ⟪V_n, u⟫_ℝ := by
    have hpow_split : (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ * (n : ℝ) ^ (-δ / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    simp only [Z, V_n, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.smul_apply, smul_eq_mul]
    calc ∑ i ∈ Finset.range n,
          (∑ k : Fin p, u.ofLp k * (-(ε * (n : ℝ) ^ (δ / 2)) * (whitenedDesign x n i).ofLp k)) *
            ψ (e i ω)
        = ∑ i ∈ Finset.range n, ∑ k : Fin p,
            (-(ε * (n : ℝ) ^ δ)) * u.ofLp k *
              (((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * ψ (e i ω)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hpow_split]; ring
      _ = ∑ k : Fin p,
            (-(ε * (n : ℝ) ^ δ)) * u.ofLp k *
              (∑ i ∈ Finset.range n,
                ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * ψ (e i ω)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = -(ε * (n : ℝ) ^ δ) * ∑ k : Fin p, u.ofLp k *
            (∑ i ∈ Finset.range n,
              ((n : ℝ) ^ (-δ / 2) * (whitenedDesign x n i).ofLp k) * ψ (e i ω)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin_id, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ε * (n : ℝ) ^ δ)]
  calc (ε * (n : ℝ) ^ δ) * |⟪V_n, u⟫_ℝ|
      ≤ (ε * (n : ℝ) ^ δ) * (‖V_n‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm V_n u) (by positivity)
    _ ≤ (ε * (n : ℝ) ^ δ) * (((C₁ / 16) * ε) * 1) := by
        rw [hu_norm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (C₁ / 16) * ε ^ 2 * (n : ℝ) ^ δ := by ring

end LinearTermSLLN

section MainConsistencyTheorems

variable {p : ℕ}

/-- Unified master strong-consistency engine covering `0 < δ ≤ 1`: when `δ = 1` no extra moment
beyond `(3)` + `(4)` is needed; when `0 < δ < 1`, `E |ψ(e_0)|^{1/δ} < ∞` suffices. Also handles
`p = 0` directly without `[NeZero p]`, and requires `βhat n ω` to minimize the objective only for
eventually large `n`. -/
private theorem strongConsistency_master
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ ψ : ℝ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    {e : ℕ → Ω → ℝ} {βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Δ C₀ C₁ δ : ℝ} {n₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hsub : HasSubgradientBetween ρ ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁)
    (hS₀ : (designGram x n₀).PosDef)
    (hlev : HasLeverageDecay x δ)
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hint0 : Integrable (fun ω ↦ ψ (e 0 ω)) P)
    (hmom_sub : δ < 1 → Integrable (fun ω ↦ |ψ (e 0 ω)| ^ (1 / δ)) P)
    (hmin_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsMinOn (mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω) Set.univ (βhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) := by
  by_cases hp0 : p = 0
  · subst hp0
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hconst : (fun n ↦ βhat n ω) = fun _ ↦ β₀ := funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  have : NeZero p := ⟨hp0⟩
  rcases (hasLeverageDecay_def x δ).mp hlev with ⟨C₂, hC₂, N_d, hd_decay⟩
  have hψ_mono : Monotone ψ := hsub.monotone
  have hmean0 : ∫ ω, ψ (e 0 ω) ∂P = 0 := ((hasScoreRegularity_def P (e 0) ψ Δ C₁).mp hreg).1
  set C₅ : ℝ := designRateConst hS₀ C₂
  have hC₅_pos : 0 < C₅ := designRateConst_pos hS₀ C₂
  -- For each integer `m : ℕ`, choose small `ε_m > 0` so both `C₅ * ε_m ≤ 1/(m+1)` and
  -- `2 √C₂ ε_m < Δ`.
  have hm_ae : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ‖βhat n ω - β₀‖ ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    set ε_m : ℝ := min (1 / (C₅ * ((m : ℝ) + 1))) (Δ / (4 * √C₂ + 1))
    have hε_pos : 0 < ε_m := lt_min (by positivity) (by positivity)
    have hε_small : 2 * √C₂ * ε_m < Δ := by
      have hle : ε_m ≤ Δ / (4 * √C₂ + 1) := min_le_right _ _
      calc 2 * √C₂ * ε_m ≤ 2 * √C₂ * (Δ / (4 * √C₂ + 1)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ < (4 * √C₂ + 1) * (Δ / (4 * √C₂ + 1)) :=
            mul_lt_mul_of_pos_right (by linarith [Real.sqrt_nonneg C₂]) (by positivity)
        _ = Δ := mul_div_cancel₀ Δ (by positivity)
    have hC₅_ε : C₅ * ε_m ≤ 1 / ((m : ℝ) + 1) := by
      have hle : ε_m ≤ 1 / (C₅ * ((m : ℝ) + 1)) := min_le_left _ _
      calc C₅ * ε_m ≤ C₅ * (1 / (C₅ * ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hle hC₅_pos.le
        _ = 1 / ((m : ℝ) + 1) := by field_simp [hC₅_pos.ne']
    have hnonlin_ae := ae_eventually_sphere_nonlinear_lower_bound hδ0 hΔ hC₀ hC₁ hC₂ hε_pos
      hε_small hS₀ N_d hd_decay hindep hid hψ_mono hosc hreg
    have hlin_ae := ae_eventually_sphere_linear_upper_bound hδ0 hδ1 hC₁ hC₂ hε_pos
      hS₀ N_d hd_decay hindep hid hψ_mono.measurable hint0 hmean0 hmom_sub
    filter_upwards [hmin_ev, hnonlin_ae, hlin_ae] with ω hω_min hω_nonlin hω_lin
    filter_upwards [Filter.eventually_ge_atTop (max (max n₀ N_d) 1),
      hω_min, hω_nonlin, hω_lin] with n hn hmin_n hnl_n hl_n
    obtain ⟨hn0, hn_d, _, hn_pos, hSn⟩ := nat_ge_max_design_posDef hS₀ hn
    set c_n : ℝ := ε_m * (n : ℝ) ^ (δ / 2)
    have hc_pos : 0 < c_n := by positivity
    have hsphere : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
        mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω β₀ <
          mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω
            (β₀ - (CFC.sqrt (designGram x n))⁻¹.toEuclideanLin (c_n • u)) := by
      intro u hu
      have hobj := mEstimateObjective_sub_eq_sum_intervalIntegral_add_linear hsub x β₀ e n ω
        (c_n • u)
      have harg_s : ∀ i, ⟪whitenedDesign x n i, c_n • u⟫_ℝ =
          ⟪-(ε_m * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, -u⟫_ℝ := fun i ↦ by
        rw [inner_smul_right, inner_neg_right, inner_smul_left]
        simp only [conj_trivial, c_n]
        ring
      have h_minus_u : ‖-u‖ = 1 := by simp [hu]
      have h1 := hnl_n (-u) h_minus_u
      have h2 := hl_n (-u) h_minus_u
      have hsum1 : ∑ i ∈ Finset.range n,
            (∫ t in (0 : ℝ)..⟪-(ε_m * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, -u⟫_ℝ,
              (ψ (e i ω + t) - ψ (e i ω))) =
          ∑ i ∈ Finset.range n,
            (∫ t in (0 : ℝ)..⟪whitenedDesign x n i, c_n • u⟫_ℝ,
              (ψ (e i ω + t) - ψ (e i ω))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [harg_s i]
      have hsum2 : ∑ i ∈ Finset.range n,
            ⟪-(ε_m * (n : ℝ) ^ (δ / 2)) • whitenedDesign x n i, -u⟫_ℝ * ψ (e i ω) =
          ∑ i ∈ Finset.range n,
            ⟪whitenedDesign x n i, c_n • u⟫_ℝ * ψ (e i ω) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [harg_s i]
      rw [hsum1] at h1
      rw [hsum2] at h2
      have h2_low := neg_le_of_abs_le h2
      have hpos_diff : 0 < (C₁ / 16) * ε_m ^ 2 * (n : ℝ) ^ δ := by positivity
      linarith
    have hsqrt_le : ‖(CFC.sqrt (designGram x n)).toEuclideanLin (βhat n ω - β₀)‖ ≤ c_n :=
      norm_sqrt_sub_le_of_sphere_pos ((hasSubgradientBetween_def ρ ψ).mp hsub).1 hSn hc_pos
        hmin_n hsphere
    have hrate := norm_le_const_mul_rpow_norm_sqrt_designGram hS₀ hn0 hC₂.le
      (hd_decay n hn_d) (βhat n ω - β₀)
    calc ‖βhat n ω - β₀‖
        ≤ C₅ * (n : ℝ) ^ (-δ / 2) *
            ‖(CFC.sqrt (designGram x n)).toEuclideanLin (βhat n ω - β₀)‖ := hrate
      _ ≤ C₅ * (n : ℝ) ^ (-δ / 2) * (ε_m * (n : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = C₅ * ε_m * ((n : ℝ) ^ (-δ / 2) * (n : ℝ) ^ (δ / 2)) := by ring
      _ = C₅ * ε_m := by
          rw [← Real.rpow_add hn_pos, show -δ / 2 + δ / 2 = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ 1 / ((m : ℝ) + 1) := hC₅_ε
  filter_upwards [ae_all_iff.mpr hm_ae] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (eventually_atTop.mp (hω m)).imp fun N hN n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hN n hn).trans_lt hm

/-- **Strong consistency of M-estimates under `O(n⁻¹)` leverage decay (Wang & Hu, 2015,
eventual-minimizer form)**: in the linear regression model `Y_i = ⟪x_i, β₀⟫ + e_i` with i.i.d.
errors `{e_i}`, convex loss `ρ` with subgradient selector `ψ_- ≤ ψ ≤ ψ_+`, local oscillation bound
`HasOscillationBound ψ Δ C₀`, score regularity `HasScoreRegularity P (e 0) ψ Δ C₁`, positive
definite Gram matrix `S_{n₀} > 0`, and leverage decay `d_n = O(n^{-1})`, any estimator sequence
`βhat` minimizing the M-estimate objective eventually almost surely satisfies `βhat_n → β₀` almost
surely as `n → ∞`, with **no** `q > 1` moment condition on `ψ(e_0)`. -/
theorem strongConsistency_mEstimate_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ ψ : ℝ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    {e : ℕ → Ω → ℝ} {βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Δ C₀ C₁ : ℝ} {n₀ : ℕ}
    (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hsub : HasSubgradientBetween ρ ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁)
    (hS₀ : (designGram x n₀).PosDef)
    (hlev : HasLeverageDecay x 1)
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hmin_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsMinOn (mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω) Set.univ (βhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) := by
  have hint0 : Integrable (fun ω ↦ ψ (e 0 ω)) P :=
    (integrable_score_of_hasScoreRegularity hΔ hC₁ (hid 0).aemeasurable_fst hsub.monotone
      hosc hreg).1
  exact strongConsistency_master zero_lt_one le_rfl hΔ hC₀ hC₁ hsub hosc hreg hS₀ hlev hindep hid
    hint0 (fun hlt ↦ absurd hlt (lt_irrefl 1)) hmin_ev

/-- **Strong consistency of M-estimates under `O(n⁻¹)` leverage decay (Wang & Hu, 2015)**: in the
linear regression model `Y_i = ⟪x_i, β₀⟫ + e_i` with i.i.d. errors `{e_i}`, convex loss `ρ` with
subgradient selector `ψ_- ≤ ψ ≤ ψ_+`, local oscillation bound `HasOscillationBound ψ Δ C₀`, score
regularity `HasScoreRegularity P (e 0) ψ Δ C₁`, `S_{n₀} > 0`, and `d_n = O(n^{-1})`, every global
M-estimate sequence `IsMEstimate ρ x Y βhat` converges almost surely to `β₀` as `n → ∞`, without
requiring `E |ψ(e_0)|^q < ∞` for any `q > 1`. -/
theorem strongConsistency_mEstimate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ ψ : ℝ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    {e : ℕ → Ω → ℝ} {βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Δ C₀ C₁ : ℝ} {n₀ : ℕ}
    (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hsub : HasSubgradientBetween ρ ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁)
    (hS₀ : (designGram x n₀).PosDef)
    (hlev : HasLeverageDecay x 1)
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hM : IsMEstimate ρ x (linearModelResponse x β₀ e) βhat) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) :=
  strongConsistency_mEstimate_eventually hΔ hC₀ hC₁ hsub hosc hreg hS₀ hlev hindep hid
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦
      ((isMEstimate_def ρ x _ βhat).mp hM) n ω)

/-- **Strong consistency of M-estimates under `O(n^{-δ})` leverage decay (Zhao, 2002,
eventual-minimizer form)**: for `δ ∈ (0, 1]`, `d_n = O(n^{-δ})`, and moment condition
`E |ψ(e_0)|^{1/δ} < ∞` if `0 < δ < 1` and `∃ q > 1, E |ψ(e_0)|^q < ∞` if `δ = 1`, any estimator
sequence `βhat` minimizing the M-estimate objective eventually almost surely satisfies
`βhat_n → β₀` almost surely as `n → ∞`. -/
theorem strongConsistency_mEstimate_zhao_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ ψ : ℝ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    {e : ℕ → Ω → ℝ} {βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Δ C₀ C₁ δ : ℝ} {n₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hsub : HasSubgradientBetween ρ ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁)
    (hS₀ : (designGram x n₀).PosDef)
    (hlev : HasLeverageDecay x δ)
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hmom_sub : δ < 1 → Integrable (fun ω ↦ |ψ (e 0 ω)| ^ (1 / δ)) P)
    (hmom_one : δ = 1 → ∃ q : ℝ, 1 < q ∧ Integrable (fun ω ↦ |ψ (e 0 ω)| ^ q) P)
    (hmin_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsMinOn (mEstimateObjective ρ x (linearModelResponse x β₀ e) n ω) Set.univ (βhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) := by
  have hψ_meas : AEMeasurable (fun ω ↦ ψ (e 0 ω)) P :=
    hsub.monotone.measurable.comp_aemeasurable (hid 0).aemeasurable_fst
  rcases hδ1.eq_or_lt with rfl | hδ_lt
  · obtain ⟨q, hq1, hq_int⟩ := hmom_one rfl
    exact strongConsistency_master zero_lt_one le_rfl hΔ hC₀ hC₁ hsub hosc hreg hS₀ hlev hindep
      hid (integrable_of_rpow_integrable hq1.le hψ_meas hq_int)
      (fun hlt ↦ absurd hlt (lt_irrefl 1)) hmin_ev
  · have h1_le : 1 ≤ 1 / δ := (one_lt_one_div hδ0 hδ_lt).le
    exact strongConsistency_master hδ0 hδ_lt.le hΔ hC₀ hC₁ hsub hosc hreg hS₀ hlev hindep hid
      (integrable_of_rpow_integrable h1_le hψ_meas (hmom_sub hδ_lt))
      (fun _ ↦ hmom_sub hδ_lt) hmin_ev

/-- **Strong consistency of M-estimates under `O(n^{-δ})` leverage decay (Zhao, 2002)**: for
`δ ∈ (0, 1]`, `d_n = O(n^{-δ})`, and `E |ψ(e_0)|^{1/δ} < ∞` (`0 < δ < 1`) or
`∃ q > 1, E |ψ(e_0)|^q < ∞` (`δ = 1`), every global M-estimate sequence `IsMEstimate ρ x Y βhat`
satisfies `βhat_n → β₀` almost surely as `n → ∞`. -/
theorem strongConsistency_mEstimate_zhao
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ ψ : ℝ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    {e : ℕ → Ω → ℝ} {βhat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Δ C₀ C₁ δ : ℝ} {n₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hΔ : 0 < Δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hsub : HasSubgradientBetween ρ ψ)
    (hosc : HasOscillationBound ψ Δ C₀)
    (hreg : HasScoreRegularity P (e 0) ψ Δ C₁)
    (hS₀ : (designGram x n₀).PosDef)
    (hlev : HasLeverageDecay x δ)
    (hindep : iIndepFun e P) (hid : ∀ i, IdentDistrib (e i) (e 0) P P)
    (hmom_sub : δ < 1 → Integrable (fun ω ↦ |ψ (e 0 ω)| ^ (1 / δ)) P)
    (hmom_one : δ = 1 → ∃ q : ℝ, 1 < q ∧ Integrable (fun ω ↦ |ψ (e 0 ω)| ^ q) P)
    (hM : IsMEstimate ρ x (linearModelResponse x β₀ e) βhat) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ βhat n ω) atTop (𝓝 β₀) :=
  strongConsistency_mEstimate_zhao_eventually hδ0 hδ1 hΔ hC₀ hC₁ hsub hosc hreg hS₀ hlev hindep
    hid hmom_sub hmom_one
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦
      ((isMEstimate_def ρ x _ βhat).mp hM) n ω)

end MainConsistencyTheorems

end Papers.arxiv_1505_07178
