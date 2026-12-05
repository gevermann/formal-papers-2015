module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06139.TailShift

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Upper Bound Auxiliary Series `K_m^{(h)}(z)`, Lemma 4, and Corollary 2

This module formalizes Section 3 of Gittenberger and Gołębiewski
(`arXiv:1509.06139v1`):

1. **Closed-form tail shift**: `kBoundedSeries_succ_eq` (`K_{m+1}^{(h)} = z^b K_m^{(h)}` for
   `h ≤ m`) and `kBoundedSeries_tail_eq`.
2. **Lemma 4 (`kBoundedFun_hasHalfExp`)**: analytic continuation `kBoundedFun` of
   `K_m^{(h)}(z)` to a rescaled `Δ`-domain with explicit Puiseux constants `cBounded w h m` and
   `dBounded w h m`.
3. **Sharpness `bInf w < dBounded w h m` and Corollary 2 (`lCount_limsup_le_cUpper`)**:
   proves `0 < cUpper w h m` for every admissible weight `w` and all `h, m : ℕ`, and establishes
   `limsup [z^n] L_m(z) / (cUpper n^{-3/2} ρ^{-n}) ≤ 1`.

## Source correspondence

- Equation (11), Lemma 4, and Corollary 2 (`arxiv_ver.tex:486-620`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Tail Shift and Open-Disc Convergence of `K_m^{(h)}` -/

/-- For `h ≤ m`, `K_{m+1}^{(h)}(z) = z^{w.b} K_m^{(h)}(z)`. -/
theorem kBoundedSeries_succ_eq (w : SizeWeights) [hw : IsAdmissible w] {h m : ℕ} (hm : h ≤ m) :
    kBoundedSeries w h (m + 1) = (X : PowerSeries ℝ) ^ w.b * kBoundedSeries w h m := by
  refine tailSeries_succ_eq_of_ge w (kBoundedSeries w h)
    (fun k ↦ lInfSeries w + lBoundedSeries w h k) h ?_ ?_ ?_ m hm
  · intro k hk; rw [lBoundedSeries_eq_of_le w hk]
  · rw [coeff_X_pow_mul']
    split_ifs with hd
    · have ha : 0 < w.a := by have := hw.add_pos; omega
      have h1 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha
      have h2 : coeff 0 (lBoundedSeries w h h) = 0 := by
        have := coeff_lBoundedSeries_le_lInf w h h 0
        have := coeff_nonneg (lBoundedSeries w h h) 0
        linarith
      simp only [Nat.zero_sub, map_add, h1, h2, add_zero]
    · rfl
  · intro k
    have hk := kBoundedSeries_eq w h k
    linear_combination hk

/-- Closed-form polynomial-series equation for `K_m^{(h)}` when `h ≤ m`. -/
theorem kBoundedSeries_tail_eq (w : SizeWeights) [IsAdmissible w] {h m : ℕ} (hm : h ≤ m) :
    (1 - (X : PowerSeries ℝ) ^ w.b) *
        (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
          (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lBoundedSeries w h h)) *
        kBoundedSeries w h m =
      (X : PowerSeries ℝ) ^ (w.a + w.b * m) := by
  have hk := kBoundedSeries_eq w h m
  rw [kBoundedSeries_succ_eq w hm, lBoundedSeries_eq_of_le w hm] at hk
  have h1 : (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
      (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lBoundedSeries w h h)) *
      kBoundedSeries w h m = varTailSeries w m := by
    rw [pow_add]
    linear_combination hk
  calc (1 - (X : PowerSeries ℝ) ^ w.b) *
        (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
          (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lBoundedSeries w h h)) *
        kBoundedSeries w h m
      = (1 - (X : PowerSeries ℝ) ^ w.b) *
          ((1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
            (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lBoundedSeries w h h)) *
            kBoundedSeries w h m) := by ring
    _ = (1 - (X : PowerSeries ℝ) ^ w.b) * varTailSeries w m := by rw [h1]
    _ = (X : PowerSeries ℝ) ^ (w.a + w.b * m) := one_sub_X_pow_mul_varTailSeries w m

theorem rho_le_radius_kBoundedSeries (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    ENNReal.ofReal (rho w) ≤ (kBoundedSeries w h m).radius :=
  (lInfSeries_radius w).symm.trans_le <| radius_le_radius_of_norm_coeff_le fun n ↦ by
    rw [Real.norm_of_nonneg (coeff_nonneg _ n), Real.norm_of_nonneg (coeff_nonneg _ n)]
    exact coeff_kBoundedSeries_le_lInf w h m n

theorem kBoundedSeries_onOpenDisc_rho (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    (kBoundedSeries w h m).OnOpenDisc (rho w) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hrr
  exact isRestricted_of_lt_radius <| by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hr0.le, ← ENNReal.ofReal_eq_coe_nnreal hr0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (rho_pos w)).mpr hrr).trans_le
      (rho_le_radius_kBoundedSeries w h m)

theorem kBoundedSeries_summable_rho (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    Summable (fun n : ℕ ↦ coeff n (kBoundedSeries w h m) * (rho w) ^ n) :=
  (lInfSeries_summable_rho w).of_nonneg_of_le
    (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg (rho_pos w).le n))
    (fun n ↦ mul_le_mul_of_nonneg_right (coeff_kBoundedSeries_le_lInf w h m n)
      (pow_nonneg (rho_pos w).le n))

/-! ### Lemma 4: Analytic Continuation and Puiseux Expansion of `K_m^{(h)}` -/

/-- Step denominator `1 - z^d (L_∞(z) + L_i^{(h)}(z))` in Equation (11). -/
noncomputable def denomBounded (w : SizeWeights) [IsAdmissible w] (h i : ℕ) (z : ℂ) : ℂ :=
  1 - z ^ w.d * (lInfFun w z + (lBoundedSeries w h i).evalAt z)

/-- Tail denominator `1 - z^{b+c} - z^d (L_∞(z) + L_h^{(h)}(z))` in Lemma 4. -/
noncomputable def denomTailBounded (w : SizeWeights) [IsAdmissible w] (h : ℕ) (z : ℂ) : ℂ :=
  1 - z ^ (w.b + w.c) - z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)

theorem denomBounded_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) (z : ℂ) :
    denomBounded w h i z =
      1 - z ^ w.d * (lInfFun w z + (lBoundedSeries w h i).evalAt z) := by rfl

theorem denomTailBounded_def (w : SizeWeights) [IsAdmissible w] (h : ℕ) (z : ℂ) :
    denomTailBounded w h z =
      1 - z ^ (w.b + w.c) - z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z) := by rfl

/-- Analytic continuation of `K_m^{(h)}(z)` (Lemma 4, `arxiv_ver.tex:486-588`). -/
noncomputable def kBoundedFun (w : SizeWeights) [IsAdmissible w] (h m : ℕ) (z : ℂ) : ℂ :=
  if h ≤ m then
    z ^ (w.a + w.b * m) / ((1 - z ^ w.b) * denomTailBounded w h z)
  else
    (z ^ w.a / (1 - z ^ w.b)) *
        (∑ j ∈ Finset.Ico m h, z ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, (denomBounded w h i z)⁻¹) +
      (z ^ (w.a + w.b * h + w.c * (h - m)) / ((1 - z ^ w.b) * denomTailBounded w h z)) *
        (∏ i ∈ Finset.Ico m h, (denomBounded w h i z)⁻¹)

/-- Constant `\tilde{c}_i` in Lemma 4 (`arxiv_ver.tex:492-493`). -/
noncomputable def tildeC (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : ℝ :=
  (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)))⁻¹

/-- Square-root coefficient `\tilde{d}_i` in Lemma 4 (`arxiv_ver.tex:494-495`). -/
noncomputable def tildeD (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : ℝ :=
  bInf w * (rho w) ^ w.d /
    (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w))) ^ 2

/-- Remainder constant `R_{c_m^{(h)}}` in Lemma 4 (`arxiv_ver.tex:536`). -/
noncomputable def remCBounded (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : ℝ :=
  (rho w) ^ (w.a + w.b * h + w.c * (h - m)) /
      ((1 - (rho w) ^ w.b) *
        (1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
    ∏ i ∈ Finset.Ico m h, tildeC w h i

/-- Remainder square-root coefficient `R_{d_m^{(h)}}` in Lemma 4
(`arxiv_ver.tex:538-549`). -/
noncomputable def remDBounded (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : ℝ :=
  (bInf w * (rho w) ^ (w.a + w.b * h + w.c * (h - m) + w.d)) /
      ((1 - (rho w) ^ w.b) *
        (1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
    (∏ i ∈ Finset.Ico m h, tildeC w h i) *
    ((∑ i ∈ Finset.Ico m h, tildeC w h i) +
      (1 - (rho w) ^ (w.b + w.c) -
        (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹)

/-- Constant term `c_m^{(h)}` of `K_m^{(h)}(z)` at `ρ` (Lemma 4,
`arxiv_ver.tex:503-513`). -/
noncomputable def cBounded (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : ℝ :=
  if h ≤ m then
    (rho w) ^ (w.a + w.b * m) /
      ((1 - (rho w) ^ w.b) *
        (1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))))
  else
    ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
        (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, tildeC w h i) +
      remCBounded w h m

/-- Leading square-root coefficient `d_m^{(h)}` of `K_m^{(h)}(z)` at `ρ` (Lemma 4,
`arxiv_ver.tex:516-531`). -/
noncomputable def dBounded (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : ℝ :=
  if h ≤ m then
    (bInf w * (rho w) ^ (w.a + w.b * m + w.d)) /
      ((1 - (rho w) ^ w.b) *
        (1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))) ^ 2)
  else
    ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
        (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
          ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
            ∏ k ∈ Finset.Icc m j, tildeC w h k)) +
      remDBounded w h m

theorem tildeC_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    tildeC w h i = (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)))⁻¹ :=
  by rfl

theorem tildeD_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    tildeD w h i = bInf w * (rho w) ^ w.d /
      (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w))) ^ 2 := by rfl

theorem remCBounded_def (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    remCBounded w h m = (rho w) ^ (w.a + w.b * h + w.c * (h - m)) /
        ((1 - (rho w) ^ w.b) *
          (1 - (rho w) ^ (w.b + w.c) -
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
      ∏ i ∈ Finset.Ico m h, tildeC w h i := by rfl

theorem remDBounded_def (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    remDBounded w h m = (bInf w * (rho w) ^ (w.a + w.b * h + w.c * (h - m) + w.d)) /
        ((1 - (rho w) ^ w.b) *
          (1 - (rho w) ^ (w.b + w.c) -
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) *
      (∏ i ∈ Finset.Ico m h, tildeC w h i) *
      ((∑ i ∈ Finset.Ico m h, tildeC w h i) +
        (1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))⁻¹) := by rfl

theorem cBounded_def (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    cBounded w h m = if h ≤ m then
      (rho w) ^ (w.a + w.b * m) /
        ((1 - (rho w) ^ w.b) *
          (1 - (rho w) ^ (w.b + w.c) -
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))))
    else
      ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, tildeC w h i) +
        remCBounded w h m := by rfl

theorem dBounded_def (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    dBounded w h m = if h ≤ m then
      (bInf w * (rho w) ^ (w.a + w.b * m + w.d)) /
        ((1 - (rho w) ^ w.b) *
          (1 - (rho w) ^ (w.b + w.c) -
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))) ^ 2)
    else
      ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
              ∏ k ∈ Finset.Icc m j, tildeC w h k)) +
        remDBounded w h m := by rfl

private lemma two_mul_rho_pow_d_mul_aInf (w : SizeWeights) [IsAdmissible w] :
    2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := by
  rw [aInf_def]; field_simp [(pow_pos (rho_pos w) w.d).ne']

theorem denomBounded_rho_pos (w : SizeWeights) [hw : IsAdmissible w] (h i : ℕ) :
    0 < 1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)) := by
  have hlt := lBoundedSeries_evalAt_rho_lt_aInf w h i
  have hrd : 0 < (rho w) ^ w.d := pow_pos (rho_pos w) w.d
  have h1c : 0 < (rho w) ^ w.c := pow_pos (rho_pos w) w.c
  have h2 := two_mul_rho_pow_d_mul_aInf w
  nlinarith

theorem tildeC_pos (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : 0 < tildeC w h i :=
  inv_pos.mpr (denomBounded_rho_pos w h i)

theorem denomTailBounded_rho_pos (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ) :
    0 < 1 - (rho w) ^ (w.b + w.c) -
      (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)) := by
  have hlt := lBoundedSeries_evalAt_rho_lt_aInf w h h
  have hrd : 0 < (rho w) ^ w.d := pow_pos (rho_pos w) w.d
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hbc : (rho w) ^ (w.b + w.c) < (rho w) ^ w.c := by
    rw [pow_add]
    exact mul_lt_of_lt_one_left (pow_pos hr0 w.c)
      (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
  have h2 := two_mul_rho_pow_d_mul_aInf w
  nlinarith

private lemma exists_kBoundedRadius (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ) :
    ∃ R : ℝ, 1 < R ∧ R ≤ lInfRadius w ∧ rho w * R < rhoBounded w h ∧
      (∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (∀ i : ℕ, 0 < (denomBounded w h i z).re) ∧ 0 < (denomTailBounded w h z).re) := by
  let g : Fin (h + 2) → ℂ → ℂ := fun k z ↦
    if hk : k.1 ≤ h then denomBounded w h k.1 z else denomTailBounded w h z
  let ΔInf := Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) (lInfRadius w)
  have hR_cap : rho w < rhoBounded w h := rho_lt_rhoBounded_any w h
  have hdiff_lInf : DifferentiableOn ℂ (lInfFun w) (ΔInf ∩ Metric.ball 0 (rhoBounded w h)) :=
    (lInfFun_hasHalfExp w).diff.mono Set.inter_subset_left
  have hdiff_lb : ∀ i : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ (lBoundedSeries w h i).evalAt z)
      (ΔInf ∩ Metric.ball 0 (rhoBounded w h)) := fun i ↦
    (differentiableOn_evalAt_ball (rhoBounded_pos w h)
      (rhoBounded_le_radius_lBoundedSeries w h i)).mono Set.inter_subset_right
  have hg_cont : ∀ k : Fin (h + 2),
      ContinuousOn (g k) (ΔInf ∩ Metric.ball 0 (rhoBounded w h)) := fun k ↦ by
    dsimp only [g]
    split_ifs with hk
    · exact ((differentiableOn_const 1 |>.sub ((differentiableOn_id.pow w.d).mul
        (hdiff_lInf.add (hdiff_lb k.1))))).continuousOn
    · exact (((differentiableOn_const 1 |>.sub (differentiableOn_id.pow (w.b + w.c))).sub
        ((differentiableOn_id.pow w.d).mul (hdiff_lInf.add (hdiff_lb h))))).continuousOn
  have hg_cb : ∀ k : Fin (h + 2),
      ∀ z ∈ Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)}, 0 < (g k z).re := by
    intro k z hz
    have hz_norm : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hlInf_eq : lInfFun w z = (lInfSeries w).evalAt z := lInfFun_eqOn_closedBall_sdiff w hz
    have hnorm_inf : ‖lInfFun w z‖ ≤ aInf w := by
      rw [hlInf_eq, ← lInfSeries_evalAt_rho w]
      exact norm_evalAt_le_of_summable (lInfSeries_summable_rho w) hz_norm
    have hnorm_lb : ∀ i : ℕ, ‖(lBoundedSeries w h i).evalAt z‖ ≤
        (lBoundedSeries w h i).evalAt (rho w) := fun i ↦ by
      have hz_lt : ‖z‖ < rhoBounded w h := hz_norm.trans_lt hR_cap
      have h1 := norm_evalAt_complex_le (lBoundedSeries_onOpenDisc_rhoBounded w h i) hz_lt
      have h2 := evalAt_mono (lBoundedSeries_onOpenDisc_rhoBounded w h i) (norm_nonneg z) hz_norm
        hR_cap
      exact h1.trans h2
    dsimp only [g]
    split_ifs with hk
    · rw [denomBounded_def]
      have hle : (z ^ w.d * (lInfFun w z + (lBoundedSeries w h k.1).evalAt z)).re ≤
          ‖z ^ w.d * (lInfFun w z + (lBoundedSeries w h k.1).evalAt z)‖ := Complex.re_le_norm _
      have hbd : ‖z ^ w.d * (lInfFun w z + (lBoundedSeries w h k.1).evalAt z)‖ < 1 := by
        rw [norm_mul, norm_pow]
        have h1 : ‖z‖ ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ (norm_nonneg z) hz_norm w.d
        have h2 : ‖lInfFun w z + (lBoundedSeries w h k.1).evalAt z‖ ≤
            aInf w + (lBoundedSeries w h k.1).evalAt (rho w) :=
          (norm_add_le _ _).trans (add_le_add hnorm_inf (hnorm_lb k.1))
        have hmul : ‖z‖ ^ w.d * ‖lInfFun w z + (lBoundedSeries w h k.1).evalAt z‖ ≤
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h k.1).evalAt (rho w)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (rho_pos w).le w.d)
        linarith [denomBounded_rho_pos w h k.1]
      simp only [Complex.sub_re, Complex.one_re]; linarith
    · rw [denomTailBounded_def]
      have hle : (z ^ (w.b + w.c) +
          z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)).re ≤
          ‖z ^ (w.b + w.c) + z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)‖ :=
        Complex.re_le_norm _
      have hbd : ‖z ^ (w.b + w.c) +
          z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)‖ < 1 := by
        have h1 : ‖z ^ (w.b + w.c)‖ ≤ (rho w) ^ (w.b + w.c) := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz_norm _
        have h2 : ‖z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)‖ ≤
            (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_norm w.d)
            ((norm_add_le _ _).trans (add_le_add hnorm_inf (hnorm_lb h))) (norm_nonneg _)
            (pow_nonneg (rho_pos w).le w.d)
        have htri := norm_add_le (z ^ (w.b + w.c))
          (z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z))
        linarith [denomTailBounded_rho_pos w h]
      rw [Complex.add_re] at hle
      simp only [Complex.sub_re, Complex.one_re]; linarith
  have hg_lim : ∀ k : Fin (h + 2), ∃ c : ℝ, 0 < c ∧
      Tendsto (g k) (𝓝[ΔInf] (rho w : ℂ)) (𝓝 (c : ℂ)) := fun k ↦ by
    have hlInf_lim :=
      (lInfFun_hasHalfExp w).tendsto_nhdsWithin_rho (rho_pos w) (lInfPhi_pos w).le
    have hlb_lim : ∀ i : ℕ, Tendsto (fun z : ℂ ↦ (lBoundedSeries w h i).evalAt z)
        (𝓝[ΔInf] (rho w : ℂ)) (𝓝 (((lBoundedSeries w h i).evalAt (rho w) : ℝ) : ℂ)) :=
      fun i ↦ by
        have hc : ContinuousAt (fun z : ℂ ↦ (lBoundedSeries w h i).evalAt z) (rho w : ℂ) :=
          (differentiableOn_evalAt_ball (rhoBounded_pos w h)
            (rhoBounded_le_radius_lBoundedSeries w h i)).continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (by
              simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
                Real.norm_of_nonneg (rho_pos w).le] using hR_cap))
        simpa [evalAt_complex_ofReal] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow_lim : ∀ n : ℕ, Tendsto (fun z : ℂ ↦ z ^ n) (𝓝[ΔInf] (rho w : ℂ))
        (𝓝 (((rho w) ^ n : ℝ) : ℂ)) := fun n ↦ by
      simpa using ((continuous_pow n).continuousAt (x := (rho w : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    dsimp only [g]
    split_ifs with hk
    · refine ⟨1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h k.1).evalAt (rho w)),
        denomBounded_rho_pos w h k.1, ?_⟩
      have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((hpow_lim w.d).mul (hlInf_lim.add (hlb_lim k.1)))
      push_cast
      simpa [denomBounded_def] using ht
    · refine ⟨1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)),
        denomTailBounded_rho_pos w h, ?_⟩
      have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hpow_lim (w.b + w.c))).sub
        ((hpow_lim w.d).mul (hlInf_lim.add (hlb_lim h)))
      push_cast
      simpa [denomTailBounded_def] using ht
  obtain ⟨R, hR1, hR_le, hρR_cap, hpos⟩ :=
    exists_rescaledDeltaDomain_re_pos w hR_cap g hg_cont hg_cb hg_lim
  refine ⟨R, hR1, hR_le, hρR_cap, fun z hz ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · by_cases hi : i ≤ h
    · have h0 := hpos z hz ⟨i, by omega⟩
      simpa [g, hi] using h0
    · have him : h ≤ i := by omega
      have h0 := hpos z hz ⟨h, by omega⟩
      have heq_d : denomBounded w h i z = denomBounded w h h z := by
        rw [denomBounded_def, denomBounded_def, lBoundedSeries_eq_of_le w him]
      rw [heq_d]
      simpa [g] using h0
  · have h0 := hpos z hz ⟨h + 1, Nat.lt_succ_self (h + 1)⟩
    have hnot : ¬ h + 1 ≤ h := by omega
    simpa [g, hnot] using h0

/-- Chosen shrunk `Δ`-domain radius `R_h > 1` on which all denominators for `K_m^{(h)}` have
strictly positive real part. -/
noncomputable def kBoundedRadius (w : SizeWeights) [IsAdmissible w] (h : ℕ) : ℝ :=
  Classical.choose (exists_kBoundedRadius w h)

theorem one_lt_kBoundedRadius (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    1 < kBoundedRadius w h :=
  (Classical.choose_spec (exists_kBoundedRadius w h)).1

theorem kBoundedRadius_le_lInfRadius (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    kBoundedRadius w h ≤ lInfRadius w :=
  (Classical.choose_spec (exists_kBoundedRadius w h)).2.1

theorem rho_mul_kBoundedRadius_lt_rhoBounded (w : SizeWeights) [IsAdmissible w] (h : ℕ) :
    rho w * kBoundedRadius w h < rhoBounded w h :=
  (Classical.choose_spec (exists_kBoundedRadius w h)).2.2.1

theorem denomBounded_re_pos (w : SizeWeights) [IsAdmissible w] (h i : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h)) :
    0 < (denomBounded w h i z).re :=
  ((Classical.choose_spec (exists_kBoundedRadius w h)).2.2.2 z hz).1 i

theorem denomTailBounded_re_pos (w : SizeWeights) [IsAdmissible w] (h : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h)) :
    0 < (denomTailBounded w h z).re :=
  ((Classical.choose_spec (exists_kBoundedRadius w h)).2.2.2 z hz).2

theorem denomBounded_ne_zero (w : SizeWeights) [IsAdmissible w] (h i : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h)) :
    denomBounded w h i z ≠ 0 := fun h0 ↦ by
  have := denomBounded_re_pos w h i hz
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem denomTailBounded_ne_zero (w : SizeWeights) [IsAdmissible w] (h : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h)) :
    denomTailBounded w h z ≠ 0 := fun h0 ↦ by
  have := denomTailBounded_re_pos w h hz
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

private lemma kBoundedFun_eq_step (w : SizeWeights) [IsAdmissible w] (h m : ℕ) {z : ℂ}
    (h1b : 1 - z ^ w.b ≠ 0) (hd : ∀ i : ℕ, denomBounded w h i z ≠ 0)
    (ht : denomTailBounded w h z ≠ 0) :
    denomBounded w h m z * kBoundedFun w h m z =
      z ^ (w.a + w.b * m) / (1 - z ^ w.b) + z ^ w.c * kBoundedFun w h (m + 1) z := by
  by_cases hm : h ≤ m
  · have hm1 : h ≤ m + 1 := hm.trans (Nat.le_succ m)
    have hdm : denomBounded w h m z = denomTailBounded w h z + z ^ (w.b + w.c) := by
      rw [denomBounded_def, denomTailBounded_def, lBoundedSeries_eq_of_le w hm]; ring
    simp only [kBoundedFun, hm, hm1, ↓reduceIte]
    rw [hdm, Nat.mul_succ, ← add_assoc, pow_add _ (w.a + w.b * m), pow_add _ w.b w.c]
    field_simp [h1b, ht]
  · have hm_lt : m < h := Nat.lt_of_not_ge hm
    by_cases hm1 : h ≤ m + 1
    · have heq_h : h = m + 1 := by omega
      subst heq_h
      have hdm := hd m
      have hico : Finset.Ico m (m + 1) = {m} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have hicc : Finset.Icc m m = {m} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      simp only [kBoundedFun, Nat.not_succ_le_self, le_refl, ↓reduceIte, hico, Finset.sum_singleton,
        hicc, Finset.prod_singleton, Nat.sub_self, mul_zero, add_zero, Nat.add_sub_cancel_left,
        mul_one]
      rw [show w.a + w.b * (m + 1) = (w.a + w.b * m) + w.b by rw [Nat.mul_succ]; ring, pow_add,
        pow_add, pow_add]
      field_simp [h1b, ht, hdm]
    · have hm1_lt : m + 1 < h := Nat.lt_of_not_ge hm1
      have hdm := hd m
      have hsum_split : ∑ j ∈ Finset.Ico m h, z ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, (denomBounded w h i z)⁻¹ =
          z ^ (w.b * m) * (denomBounded w h m z)⁻¹ +
            z ^ w.c * (denomBounded w h m z)⁻¹ *
              ∑ j ∈ Finset.Ico (m + 1) h, z ^ (w.b * j + w.c * (j - (m + 1))) *
                ∏ i ∈ Finset.Icc (m + 1) j, (denomBounded w h i z)⁻¹ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt]
        have hfirst : z ^ (w.b * m + w.c * (m - m)) *
            ∏ i ∈ Finset.Icc m m, (denomBounded w h i z)⁻¹ =
            z ^ (w.b * m) * (denomBounded w h m z)⁻¹ := by simp
        rw [hfirst, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmj : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hpow : z ^ (w.b * j + w.c * (j - m)) =
            z ^ w.c * z ^ (w.b * j + w.c * (j - (m + 1))) := by
          rw [show w.b * j + w.c * (j - m) = w.c + (w.b * j + w.c * (j - (m + 1))) by
            rw [show j - m = (j - (m + 1)) + 1 by omega, Nat.mul_succ]; ring, pow_add]
        have hprod : ∏ i ∈ Finset.Icc m j, (denomBounded w h i z)⁻¹ =
            (denomBounded w h m z)⁻¹ * ∏ i ∈ Finset.Icc (m + 1) j, (denomBounded w h i z)⁻¹ := by
          have hicc_eq : Finset.Icc m j = insert m (Finset.Icc (m + 1) j) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hicc_eq, Finset.prod_insert (by simp)]
        rw [hpow, hprod]; ring
      have hprod_split : ∏ i ∈ Finset.Ico m h, (denomBounded w h i z)⁻¹ =
          (denomBounded w h m z)⁻¹ * ∏ i ∈ Finset.Ico (m + 1) h, (denomBounded w h i z)⁻¹ :=
        Finset.prod_eq_prod_Ico_succ_bot hm_lt _
      have hpow_rem : z ^ (w.a + w.b * h + w.c * (h - m)) =
          z ^ w.c * z ^ (w.a + w.b * h + w.c * (h - (m + 1))) := by
        rw [show h - m = (h - (m + 1)) + 1 by omega, Nat.mul_succ,
          show w.a + w.b * h + (w.c * (h - (m + 1)) + w.c) =
            w.c + (w.a + w.b * h + w.c * (h - (m + 1))) by ring, pow_add]
      simp only [kBoundedFun, hm, hm1, ↓reduceIte]
      rw [hsum_split, hprod_split, hpow_rem]
      rw [show w.a + w.b * m = w.a + w.b * m by rfl, pow_add]
      field_simp [h1b, ht, hdm]
      ring

/-- Analytic continuation agreement: `kBoundedFun w h m z = (kBoundedSeries w h m).evalAt z`
on `ball 0 (rho w)`. -/
theorem kBoundedFun_eqOn_ball (w : SizeWeights) [hw : IsAdmissible w] (h m : ℕ) :
    Set.EqOn (kBoundedFun w h m) (fun z : ℂ ↦ (kBoundedSeries w h m).evalAt z)
      (Metric.ball (0 : ℂ) (rho w)) := by
  intro z hz
  have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz_lt1 : ‖z‖ < 1 := hz_norm.trans (rho_lt_one w)
  have h1b : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz_lt1 (Nat.ne_of_gt hw.succ_pos)]
  have hz_Δ : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h) :=
    ball_subset_rescaledDeltaDomain (rho_pos w) (lInfPhi_lt_pi_div_two w)
      (one_lt_kBoundedRadius w h).le hz
  have hd : ∀ i : ℕ, denomBounded w h i z ≠ 0 := fun i ↦ denomBounded_ne_zero w h i hz_Δ
  have ht : denomTailBounded w h z ≠ 0 := denomTailBounded_ne_zero w h hz_Δ
  have hlInf_at : (lInfSeries w).evalAt z = lInfFun w z := (lInfFun_eqOn_ball w hz).symm
  have h_ge : ∀ k : ℕ, h ≤ k →
      kBoundedFun w h k z = (kBoundedSeries w h k).evalAt z := fun k hk ↦ by
    have hdisc_k := kBoundedSeries_onOpenDisc_rho w h k
    have hdisc_h := lBoundedSeries_onOpenDisc_rhoBounded w h h
    have hdisc_inf := lInfSeries_onOpenDisc_rho w
    have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
    have h1 : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc (rho w) :=
      onOpenDisc_one.sub (hX.pow w.b)
    have h2 : ((1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
        (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lBoundedSeries w h h)) :
        PowerSeries ℝ).OnOpenDisc (rho w) :=
      (onOpenDisc_one.sub (hX.pow (w.b + w.c))).sub
        ((hX.pow w.d).mul (hdisc_inf.add (hdisc_h.mono (rho_lt_rhoBounded_any w h).le)))
    have hev := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (kBoundedSeries_tail_eq w hk)
    rw [OnOpenDisc.evalAt_mul (h1.mul h2) hdisc_k hz_norm,
      OnOpenDisc.evalAt_mul h1 h2 hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow w.b) hz_norm, evalAt_one,
      onOpenDisc_evalAt_pow hX w.b hz_norm,
      onOpenDisc_evalAt_sub (onOpenDisc_one.sub (hX.pow (w.b + w.c)))
        ((hX.pow w.d).mul (hdisc_inf.add (hdisc_h.mono (rho_lt_rhoBounded_any w h).le))) hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow (w.b + w.c)) hz_norm, evalAt_one,
      onOpenDisc_evalAt_pow hX (w.b + w.c) hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.d)
        (hdisc_inf.add (hdisc_h.mono (rho_lt_rhoBounded_any w h).le)) hz_norm,
      onOpenDisc_evalAt_pow hX w.d hz_norm,
      OnOpenDisc.evalAt_add hdisc_inf (hdisc_h.mono (rho_lt_rhoBounded_any w h).le) hz_norm,
      onOpenDisc_evalAt_pow hX (w.a + w.b * k) hz_norm, evalAt_X, hlInf_at] at hev
    have hden_eq :
        (1 - z ^ (w.b + w.c) - z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)) =
        denomTailBounded w h z := (denomTailBounded_def w h z).symm
    rw [hden_eq] at hev
    simp only [kBoundedFun, hk, ↓reduceIte]
    rw [div_eq_iff (mul_ne_zero h1b ht)]
    linear_combination -hev
  have hstep_ser : ∀ k : ℕ, denomBounded w h k z * (kBoundedSeries w h k).evalAt z =
      z ^ (w.a + w.b * k) / (1 - z ^ w.b) + z ^ w.c * (kBoundedSeries w h (k + 1)).evalAt z :=
    fun k ↦ by
      have hdisc_k := kBoundedSeries_onOpenDisc_rho w h k
      have hdisc_k1 := kBoundedSeries_onOpenDisc_rho w h (k + 1)
      have hdisc_lb := (lBoundedSeries_onOpenDisc_rhoBounded w h k).mono
        (rho_lt_rhoBounded_any w h).le
      have hdisc_inf := lInfSeries_onOpenDisc_rho w
      have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
      have hvar : (varTailSeries w k).OnOpenDisc (rho w) :=
        (varTailSeries_onOpenDisc w k).mono (rho_lt_one w).le
      have hev := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (kBoundedSeries_eq w h k)
      rw [OnOpenDisc.evalAt_add ((hvar.add ((hX.pow w.c).mul hdisc_k1)).add
            (((hX.pow w.d).mul hdisc_k).mul hdisc_inf))
          (((hX.pow w.d).mul hdisc_k).mul hdisc_lb) hz_norm,
        OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc_k1))
          (((hX.pow w.d).mul hdisc_k).mul hdisc_inf) hz_norm,
        OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc_k1) hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc_k1 hz_norm,
        OnOpenDisc.evalAt_mul ((hX.pow w.d).mul hdisc_k) hdisc_inf hz_norm,
        OnOpenDisc.evalAt_mul ((hX.pow w.d).mul hdisc_k) hdisc_lb hz_norm,
        OnOpenDisc.evalAt_mul (hX.pow w.d) hdisc_k hz_norm,
        onOpenDisc_evalAt_pow hX w.c hz_norm, onOpenDisc_evalAt_pow hX w.d hz_norm, evalAt_X,
        evalAt_varTailSeries w k hz_lt1, hlInf_at] at hev
      rw [denomBounded_def]
      linear_combination hev
  by_cases hm : h ≤ m
  · exact h_ge m hm
  · have hdown : ∀ d : ℕ, ∀ k : ℕ, k + d = h →
        kBoundedFun w h k z = (kBoundedSeries w h k).evalAt z := fun d ↦ by
      induction d with
      | zero => intro k hk; simp only [add_zero] at hk; subst hk; exact h_ge k (le_refl k)
      | succ d ih =>
        intro k hk
        have ih1 := ih (k + 1) (by omega)
        have hf := kBoundedFun_eq_step w h k h1b hd ht
        have hs := hstep_ser k
        rw [ih1] at hf
        exact mul_left_cancel₀ (hd k) (hf.trans hs.symm)
    exact hdown (h - m) m (by omega)

private lemma tildeD_div_tildeC (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    tildeD w h i / tildeC w h i = bInf w * (rho w) ^ w.d * tildeC w h i := by
  have hden : 1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)) ≠ 0 :=
    (denomBounded_rho_pos w h i).ne'
  rw [tildeD, tildeC]
  field_simp [hden]

/-- Lemma 4 (`arxiv_ver.tex:491-605`): analytic continuation `kBoundedFun w h m` admits
the square-root Puiseux expansion `cBounded w h m + dBounded w h m (1 - z/ρ)^{1/2} + O(|1 - z/ρ|)`
on `rescaledDeltaDomain (rho w) (lInfPhi w) (kBoundedRadius w h)`. -/
theorem kBoundedFun_hasHalfExp (w : SizeWeights) [hw : IsAdmissible w] (h m : ℕ) :
    HasHalfExp (rho w) (lInfPhi w) (kBoundedRadius w h) (kBoundedFun w h m)
      (cBounded w h m) (dBounded w h m) := by
  let R := kBoundedRadius w h
  have hR1 : 1 < R := one_lt_kBoundedRadius w h
  have hR_le_inf : R ≤ lInfRadius w := kBoundedRadius_le_lInfRadius w h
  have hR_lt_bd : rho w * R < rhoBounded w h := rho_mul_kBoundedRadius_lt_rhoBounded w h
  have hR_le_one : rho w * R ≤ 1 := hR_lt_bd.le.trans (rhoBounded_le_one w h)
  have hρ := rho_pos w
  have hφ0 := (lInfPhi_pos w).le
  have hb := hw.succ_pos
  have hlInf : HasHalfExp (rho w) (lInfPhi w) R (lInfFun w) (aInf w) (bInf w) :=
    (lInfFun_hasHalfExp w).mono le_rfl hR_le_inf
  have hlb : ∀ i : ℕ, HasHalfExp (rho w) (lInfPhi w) R
      (fun z : ℂ ↦ (lBoundedSeries w h i).evalAt z) ((lBoundedSeries w h i).evalAt (rho w)) 0 :=
    fun i ↦ lBoundedSeries_hasHalfExp w h i hR1 hR_lt_bd.le
  have hinv_denom : ∀ i : ℕ, HasHalfExp (rho w) (lInfPhi w) R
      (fun z : ℂ ↦ (denomBounded w h i z)⁻¹) (tildeC w h i) (tildeD w h i) := fun i ↦ by
    have hf : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ w.d * (lInfFun w z + (lBoundedSeries w h i).evalAt z))
        ((rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)))
        ((rho w) ^ w.d * bInf w) := by
      have h1 := (hasHalfExp_pow hρ hR1 w.d).mul hρ hφ0 (hlInf.add (hlb i))
      simpa only [add_zero, zero_mul] using h1
    have hne_pt : (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)) ≠ 1 := by
      linarith [denomBounded_rho_pos w h i]
    have hne_dom : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (1 : ℂ) - z ^ w.d * (lInfFun w z + (lBoundedSeries w h i).evalAt z) ≠ 0 :=
      fun z hz ↦ by simpa only [denomBounded_def] using denomBounded_ne_zero w h i hz
    have hinv := hf.inv_sub hρ hφ0 1 hne_pt hne_dom
    have hfun : (fun z : ℂ ↦ (denomBounded w h i z)⁻¹) =
        fun z : ℂ ↦ ((1 : ℂ) - z ^ w.d * (lInfFun w z + (lBoundedSeries w h i).evalAt z))⁻¹ := by
      ext z; rw [denomBounded_def]
    have hc_eq : (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w)))⁻¹ =
        tildeC w h i := rfl
    have hd_eq : (rho w) ^ w.d * bInf w /
        (1 - (rho w) ^ w.d * (aInf w + (lBoundedSeries w h i).evalAt (rho w))) ^ 2 =
        tildeD w h i := by rw [tildeD]; ring
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hinv
  let tDen := 1 - (rho w) ^ (w.b + w.c) -
    (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w))
  have htDen_pos : 0 < tDen := denomTailBounded_rho_pos w h
  have hinv_tail : HasHalfExp (rho w) (lInfPhi w) R
      (fun z : ℂ ↦ (denomTailBounded w h z)⁻¹) tDen⁻¹ ((rho w) ^ w.d * bInf w / tDen ^ 2) := by
    have hf : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ (w.b + w.c) + z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z))
        ((rho w) ^ (w.b + w.c) + (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))
        ((rho w) ^ w.d * bInf w) := by
      have h1 := (hasHalfExp_pow hρ hR1 (w.b + w.c)).add
        ((hasHalfExp_pow hρ hR1 w.d).mul hρ hφ0 (hlInf.add (hlb h)))
      simpa only [add_zero, zero_mul, zero_add] using h1
    have hne_pt : (rho w) ^ (w.b + w.c) +
        (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)) ≠ 1 := by
      linarith [htDen_pos]
    have hne_dom : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (1 : ℂ) - (z ^ (w.b + w.c) + z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)) ≠
          0 := fun z hz ↦ by
      have h0 := denomTailBounded_ne_zero w h hz
      rw [denomTailBounded_def] at h0
      simpa only [sub_add_eq_sub_sub]
    have hinv := hf.inv_sub hρ hφ0 1 hne_pt hne_dom
    have hfun : (fun z : ℂ ↦ (denomTailBounded w h z)⁻¹) =
        fun z : ℂ ↦ ((1 : ℂ) - (z ^ (w.b + w.c) +
          z ^ w.d * (lInfFun w z + (lBoundedSeries w h h).evalAt z)))⁻¹ := by
      ext z; rw [denomTailBounded_def]; ring_nf
    have hc_eq : (1 - ((rho w) ^ (w.b + w.c) +
        (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)))) = tDen := by
      dsimp only [tDen]; ring
    rw [hfun, ← hc_eq]
    exact hinv
  have h1b_pos : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hρ.le (rho_lt_one w) (Nat.ne_of_gt hb))
  by_cases hm : h ≤ m
  · have hmul := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one (w.a + w.b * m)).mul hρ hφ0
      hinv_tail
    have hfun : kBoundedFun w h m =
        fun z : ℂ ↦ (z ^ (w.a + w.b * m) / (1 - z ^ w.b)) * (denomTailBounded w h z)⁻¹ := by
      ext z
      simp only [kBoundedFun, hm, ↓reduceIte]
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    have hc_eq : (rho w) ^ (w.a + w.b * m) / (1 - (rho w) ^ w.b) * tDen⁻¹ = cBounded w h m := by
      simp only [cBounded, hm, ↓reduceIte]
      dsimp only [tDen]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hd_eq : (rho w) ^ (w.a + w.b * m) / (1 - (rho w) ^ w.b) *
        ((rho w) ^ w.d * bInf w / tDen ^ 2) + 0 * tDen⁻¹ = dBounded w h m := by
      have hpow : (rho w) ^ (w.a + w.b * m + w.d) =
          (rho w) ^ (w.a + w.b * m) * (rho w) ^ w.d := pow_add _ _ _
      simp only [dBounded, hm, ↓reduceIte, zero_mul, add_zero, hpow]
      dsimp only [tDen]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hmul
  · have hterm : ∀ j ∈ Finset.Ico m h, HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, (denomBounded w h i z)⁻¹)
        ((rho w) ^ (w.b * j + w.c * (j - m)) * ∏ i ∈ Finset.Icc m j, tildeC w h i)
        ((rho w) ^ (w.b * j + w.c * (j - m)) *
          ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
            ∏ k ∈ Finset.Icc m j, tildeC w h k)) := fun j hj ↦ by
      have hprod := HasHalfExp.prod hρ hφ0 (Finset.Icc m j) (fun i _ ↦ hinv_denom i)
        (fun i _ ↦ (tildeC_pos w h i).ne')
      have hmul := (hasHalfExp_pow hρ hR1 (w.b * j + w.c * (j - m))).mul hρ hφ0 hprod
      simpa only [zero_mul, add_zero] using hmul
    have hsum := HasHalfExp.sum (Finset.Ico m h) hterm
    have hfirst := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one w.a).mul hρ hφ0 hsum
    have hprod_rem := HasHalfExp.prod hρ hφ0 (Finset.Ico m h) (fun i _ ↦ hinv_denom i)
      (fun i _ ↦ (tildeC_pos w h i).ne')
    have hrem_pref := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one
      (w.a + w.b * h + w.c * (h - m))).mul hρ hφ0 hinv_tail
    have hrem := hrem_pref.mul hρ hφ0 hprod_rem
    have hadd := hfirst.add hrem
    have hfun : kBoundedFun w h m = fun z : ℂ ↦
        (z ^ w.a / (1 - z ^ w.b)) *
          (∑ j ∈ Finset.Ico m h, z ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, (denomBounded w h i z)⁻¹) +
        ((z ^ (w.a + w.b * h + w.c * (h - m)) / (1 - z ^ w.b)) * (denomTailBounded w h z)⁻¹) *
          ∏ i ∈ Finset.Ico m h, (denomBounded w h i z)⁻¹ := by
      ext z
      simp only [kBoundedFun, hm, ↓reduceIte]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hc_eq : (rho w) ^ w.a / (1 - (rho w) ^ w.b) *
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, tildeC w h i) +
        ((rho w) ^ (w.a + w.b * h + w.c * (h - m)) / (1 - (rho w) ^ w.b) * tDen⁻¹) *
          ∏ i ∈ Finset.Ico m h, tildeC w h i = cBounded w h m := by
      simp only [cBounded, hm, ↓reduceIte, remCBounded]
      dsimp only [tDen]
      have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 := h1b_pos.ne'
      have ht_ne : 1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)) ≠ 0 :=
        htDen_pos.ne'
      field_simp [h1b_ne, ht_ne]
    have hd_rem : ((rho w) ^ (w.a + w.b * h + w.c * (h - m)) / (1 - (rho w) ^ w.b) * tDen⁻¹) *
          ((∑ i ∈ Finset.Ico m h, tildeD w h i / tildeC w h i) *
            ∏ i ∈ Finset.Ico m h, tildeC w h i) +
        ((rho w) ^ (w.a + w.b * h + w.c * (h - m)) / (1 - (rho w) ^ w.b) *
          ((rho w) ^ w.d * bInf w / tDen ^ 2) + 0 * tDen⁻¹) *
          ∏ i ∈ Finset.Ico m h, tildeC w h i = remDBounded w h m := by
      have hsum_td : ∑ i ∈ Finset.Ico m h, tildeD w h i / tildeC w h i =
          (bInf w * (rho w) ^ w.d) * ∑ i ∈ Finset.Ico m h, tildeC w h i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ tildeD_div_tildeC w h i
      have hpow : (rho w) ^ (w.a + w.b * h + w.c * (h - m) + w.d) =
          (rho w) ^ (w.a + w.b * h + w.c * (h - m)) * (rho w) ^ w.d := pow_add _ _ _
      rw [hsum_td, remDBounded, hpow]
      dsimp only [tDen]
      have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 := h1b_pos.ne'
      have ht_ne : 1 - (rho w) ^ (w.b + w.c) -
          (rho w) ^ w.d * (aInf w + (lBoundedSeries w h h).evalAt (rho w)) ≠ 0 :=
        htDen_pos.ne'
      field_simp [h1b_ne, ht_ne]
      ring
    have hd_eq : ((rho w) ^ w.a / (1 - (rho w) ^ w.b) *
          (∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, tildeD w h i / tildeC w h i) *
              ∏ k ∈ Finset.Icc m j, tildeC w h k)) +
          0 * ∑ j ∈ Finset.Ico m h, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, tildeC w h i) +
        (((rho w) ^ (w.a + w.b * h + w.c * (h - m)) / (1 - (rho w) ^ w.b) * tDen⁻¹) *
          ((∑ i ∈ Finset.Ico m h, tildeD w h i / tildeC w h i) *
            ∏ i ∈ Finset.Ico m h, tildeC w h i) +
          ((rho w) ^ (w.a + w.b * h + w.c * (h - m)) / (1 - (rho w) ^ w.b) *
            ((rho w) ^ w.d * bInf w / tDen ^ 2) + 0 * tDen⁻¹) *
            ∏ i ∈ Finset.Ico m h, tildeC w h i) = dBounded w h m := by
      rw [hd_rem]
      simp only [dBounded, hm, ↓reduceIte, zero_mul, add_zero]
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hadd

/-! ### Sharp Bounds `c_m^{(h)} < a_∞`, `b_∞ < d_m^{(h)}`, and Corollary 2 -/

/-- `cBounded w h m = (kBoundedSeries w h m).evalAt (rho w)` by Abel continuity along `[0, ρ]`. -/
theorem cBounded_eq_evalAt_rho (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    cBounded w h m = (kBoundedSeries w h m).evalAt (rho w) := by
  let u : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (rho w : ℂ)
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) (rho w) := fun n ↦ by
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn2.le
      linarith
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg (rho_pos w).le]
    exact mul_lt_of_lt_one_left (rho_pos w) h1
  have hu_cb : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : ℂ) (rho w) :=
    fun n ↦ Metric.ball_subset_closedBall (hu_ball n)
  have hu_tend : Tendsto u atTop (𝓝 (rho w : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hct := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using ht)).mul_const (rho w : ℂ)
    simpa [u, one_mul] using hct
  have hu_Δ : ∀ n : ℕ, u n ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h) := fun n ↦
    ball_subset_rescaledDeltaDomain (rho_pos w) (lInfPhi_lt_pi_div_two w)
      (one_lt_kBoundedRadius w h).le (hu_ball n)
  have ht1 : Tendsto (fun n ↦ kBoundedFun w h m (u n)) atTop (𝓝 (cBounded w h m : ℂ)) :=
    ((kBoundedFun_hasHalfExp w h m).tendsto_nhdsWithin_rho (rho_pos w)
      (lInfPhi_pos w).le).comp (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_Δ⟩)
  have hcont_ser : ContinuousWithinAt (fun z : ℂ ↦ (kBoundedSeries w h m).evalAt z)
      (Metric.closedBall (0 : ℂ) (rho w)) (rho w : ℂ) :=
    continuousOn_evalAt_closedBall_of_summable (kBoundedSeries_summable_rho w h m)
      (rho w : ℂ) (by simp [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (rho_pos w).le])
  have ht2 : Tendsto (fun n ↦ (kBoundedSeries w h m).evalAt (u n)) atTop
      (𝓝 (((kBoundedSeries w h m).evalAt (rho w) : ℝ) : ℂ)) := by
    rw [← evalAt_complex_ofReal]
    exact hcont_ser.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_cb⟩)
  have hfun : (fun n ↦ kBoundedFun w h m (u n)) = fun n ↦ (kBoundedSeries w h m).evalAt (u n) :=
    funext fun n ↦ kBoundedFun_eqOn_ball w h m (hu_ball n)
  rw [hfun] at ht1
  exact Complex.ofReal_inj.mp (tendsto_nhds_unique ht1 ht2)

theorem cBounded_pos (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : 0 < cBounded w h m := by
  rw [cBounded_eq_evalAt_rho w h m, evalAt_def]
  have hs : Summable (fun n : ℕ ↦ coeff n (kBoundedSeries w h m) • (rho w) ^ n) := by
    simpa only [smul_eq_mul] using kBoundedSeries_summable_rho w h m
  have hterm : 0 < coeff (w.a + w.b * m) (kBoundedSeries w h m) * (rho w) ^ (w.a + w.b * m) :=
    mul_pos (coeff_kBoundedSeries_pos_at_var w h (le_refl m)) (pow_pos (rho_pos w) _)
  exact lt_of_lt_of_le hterm <|
    hs.le_tsum (w.a + w.b * m) fun k _ ↦
      mul_nonneg (coeff_nonneg _ k) (pow_nonneg (rho_pos w).le k)

theorem cBounded_lt_aInf (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    cBounded w h m < aInf w := by
  rw [cBounded_eq_evalAt_rho w h m, ← lInfSeries_evalAt_rho w, evalAt_def, evalAt_def]
  refine Summable.tsum_lt_tsum (i := w.a + w.c)
    (fun n ↦ mul_le_mul_of_nonneg_right (coeff_kBoundedSeries_le_lInf w h m n)
      (pow_nonneg (rho_pos w).le n))
    ?_ (by simpa only [smul_eq_mul] using kBoundedSeries_summable_rho w h m)
    (lInfSeries_summable_rho w)
  have hpos_l : 0 < coeff (w.a + w.c) (lSeries w m) := coeff_lSeries_pos_at_abs_var w m
  have hadd : coeff (w.a + w.c) (lSeries w m) + coeff (w.a + w.c) (kSeries w m) =
      coeff (w.a + w.c) (lInfSeries w) := by
    rw [← map_add, lSeries_add_kSeries]
  have hlt_k : coeff (w.a + w.c) (kBoundedSeries w h m) < coeff (w.a + w.c) (lInfSeries w) := by
    have := coeff_kBoundedSeries_le_kSeries w h m (w.a + w.c)
    linarith
  exact mul_lt_mul_of_pos_right hlt_k (pow_pos (rho_pos w) _)

private lemma succBounded_abs_iterate (h k : ℕ) (t : DeBruijnTerm) :
    SuccBounded h (DeBruijnTerm.abs^[k] t) ↔ SuccBounded h t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', succBounded_abs, ih]

private lemma isMOpen_abs_iterate (m k : ℕ) (t : DeBruijnTerm) :
    IsMOpen m (DeBruijnTerm.abs^[k] t) ↔ IsMOpen (m + k) t := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', isMOpen_abs, ih, Nat.add_assoc, Nat.add_comm 1 k]

private lemma coeff_lInf_le_shift_sub_kBounded (w : SizeWeights) [hw : IsAdmissible w]
    (h m : ℕ) :
    ∃ k₀ : ℕ, ∀ n : ℕ,
      (lInfCount w n : ℝ) ≤ coeff (n + k₀) (lInfSeries w - kBoundedSeries w h m) := by
  let M₀ : DeBruijnTerm := DeBruijnTerm.abs^[h + 1] (.var h)
  let k₀ : ℕ := weightedSize w M₀ + w.d
  have hM₀_open : IsMOpen m M₀ := by
    dsimp only [M₀]; rw [isMOpen_abs_iterate, isMOpen_var]; omega
  have hM₀_not_k : ¬ IsKBounded h m M₀ := fun hk ↦ isKBounded_not_isMOpen hk hM₀_open
  have hM₀_not_sb : ¬ SuccBounded h M₀ := by
    dsimp only [M₀]; rw [succBounded_abs_iterate, succBounded_var]; exact lt_irrefl h
  refine ⟨k₀, fun n ↦ ?_⟩
  let nonK := {t : DeBruijnTerm // ¬ IsKBounded h m t}
  have : Combinatorics.IsLocallyFiniteSize (fun t : nonK ↦ weightedSize w t.1) := inferInstance
  have hpart : (lInfCount w (n + k₀) : ℝ) =
      (Combinatorics.countingSeq (fun t : nonK ↦ weightedSize w t.1) (n + k₀) : ℝ) +
        (kBoundedCount w h m (n + k₀) : ℝ) := by
    let e : DeBruijnTerm ≃ nonK ⊕ {t : DeBruijnTerm // IsKBounded h m t} :=
      ⟨fun t ↦ if ht : IsKBounded h m t then Sum.inr ⟨t, ht⟩ else Sum.inl ⟨t, ht⟩,
       Sum.elim Subtype.val Subtype.val,
       fun t ↦ by by_cases ht : IsKBounded h m t <;> simp [ht],
       fun x ↦ by rcases x with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp [ht]⟩
    have he : ∀ t : DeBruijnTerm,
        Sum.elim (fun x : nonK ↦ weightedSize w x.1)
          (fun x : {t // IsKBounded h m t} ↦ weightedSize w x.1) (e t) = weightedSize w t :=
      fun t ↦ by by_cases ht : IsKBounded h m t <;> simp [e, ht]
    have hser := congrArg (coeff (n + k₀))
      (show lInfSeries w =
          Combinatorics.ogf ℝ (fun x : nonK ↦ weightedSize w x.1) + kBoundedSeries w h m by
        rw [lInfSeries_def, kBoundedSeries_def, ← Combinatorics.ogf_sumElim,
          ← Combinatorics.ogf_congr_equiv e he])
    simpa [map_add] using hser
  have hinj_le : lInfCount w n ≤
      Combinatorics.countingSeq (fun t : nonK ↦ weightedSize w t.1) (n + k₀) := by
    let f : DeBruijnTerm → nonK := fun N ↦ ⟨.app M₀ N, by
      rw [isKBounded_app]; rintro (h1 | ⟨_, h2, _⟩)
      · exact hM₀_not_k h1
      · exact hM₀_not_sb h2⟩
    have hf : Function.Injective f := fun N₁ N₂ h ↦ (DeBruijnTerm.app.inj (Subtype.mk.inj h)).2
    have hfin := Combinatorics.IsLocallyFiniteSize.finite
      (w := fun t : nonK ↦ weightedSize w t.1) (n + k₀)
    have himg : f '' Combinatorics.sizeFiber (weightedSize w) n ⊆
        Combinatorics.sizeFiber (fun t : nonK ↦ weightedSize w t.1) (n + k₀) := by
      rintro _ ⟨N, hN, rfl⟩
      rw [Combinatorics.mem_sizeFiber_iff] at hN ⊢
      change weightedSize w (.app M₀ N) = n + k₀
      rw [weightedSize_app]
      change weightedSize w N = n at hN
      dsimp only [k₀]
      omega
    rw [lInfCount_def, Combinatorics.countingSeq_def, Combinatorics.countingSeq_def,
      ← Set.ncard_image_of_injective _ hf]
    exact Set.ncard_le_ncard himg hfin
  rw [map_sub, coeff_lInfSeries, coeff_kBoundedSeries]
  linarith [show (lInfCount w n : ℝ) ≤
    Combinatorics.countingSeq (fun t : nonK ↦ weightedSize w t.1) (n + k₀) from
      Nat.cast_le.mpr hinj_le]

/-- `b_∞ < d_m^{(h)}` for every admissible weight and all `h, m : ℕ`
(equivalently `0 < \overline{C}`). -/
theorem bInf_lt_dBounded (w : SizeWeights) [hw : IsAdmissible w] (h m : ℕ) :
    bInf w < dBounded w h m := by
  let R := kBoundedRadius w h
  let f : ℂ → ℂ := fun z ↦ lInfFun w z - kBoundedFun w h m z
  let S : PowerSeries ℝ := lInfSeries w - kBoundedSeries w h m
  have hf_exp : HasHalfExp (rho w) (lInfPhi w) R f (aInf w - cBounded w h m)
      (bInf w - dBounded w h m) :=
    ((lInfFun_hasHalfExp w).mono le_rfl (kBoundedRadius_le_lInfRadius w h)).sub
      (kBoundedFun_hasHalfExp w h m)
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((coeff (R := ℝ) n S : ℝ) : ℂ) * z ^ n) (f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := ((lInfSeries_onOpenDisc_rho w).sub
      (kBoundedSeries_onOpenDisc_rho w h m)).hasSum_evalAt hz_norm
    have hfeq : f z = S.evalAt z := by
      dsimp only [f, S]
      rw [onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
        (kBoundedSeries_onOpenDisc_rho w h m) hz_norm,
        lInfFun_eqOn_ball w hz, kBoundedFun_eqOn_ball w h m hz]
    rw [hfeq]
    simpa only [Complex.real_smul] using hsum
  have hS_nn : ∀ n : ℕ, 0 ≤ coeff n S := fun n ↦ by
    dsimp only [S]; rw [map_sub]; linarith [coeff_kBoundedSeries_le_lInf w h m n]
  have hle : bInf w ≤ dBounded w h m := by
    by_contra hlt
    rw [not_le] at hlt
    have hne : bInf w - dBounded w h m ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heqv := hf_exp.isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
      (one_lt_kBoundedRadius w h) (rho_pos w) hne hc
    have hnz : ∀ᶠ n : ℕ in atTop,
        (-(bInf w - dBounded w h m) / (2 * √Real.pi)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hpos1 : -(bInf w - dBounded w h m) / (2 * √Real.pi) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hlt)) (by positivity)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        exact mul_ne_zero (mul_ne_zero hpos1.ne (Real.rpow_pos_of_pos hn_pos _).ne')
          (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
    have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv
    have hneg_ev := hratio.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hneg_ev
    have hgt1 := hN (max N 1) (le_max_left N 1)
    have hpos_m : 1 ≤ max N 1 := le_max_right N 1
    have hden_neg : (-(bInf w - dBounded w h m) / (2 * √Real.pi)) *
        ((max N 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (max N 1))⁻¹ < 0 := by
      have hpos1 : -(bInf w - dBounded w h m) / (2 * √Real.pi) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hlt)) (by positivity)
      have hn : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hpos_m
      have h1 : 0 < ((max N 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
      have h2 : 0 < ((rho w) ^ (max N 1))⁻¹ := inv_pos.mpr (pow_pos (rho_pos w) _)
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpos1 h1) h2
    have hq_pos : 0 < coeff (max N 1) S /
        ((-(bInf w - dBounded w h m) / (2 * √Real.pi)) *
          ((max N 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (max N 1))⁻¹) := hgt1
    have hnum_neg : coeff (max N 1) S < 0 := by
      rcases div_pos_iff.mp hq_pos with ⟨_, hpos⟩ | ⟨hneg, _⟩
      · linarith
      · exact hneg
    linarith [hS_nn (max N 1)]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hf0 : HasHalfExp (rho w) (lInfPhi w) R f (aInf w - cBounded w h m) 0 := by
    simpa [heq] using hf_exp
  have hlo := hf0.isLittleO_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    (one_lt_kBoundedRadius w h) (rho_pos w) hc
  obtain ⟨k₀, hk₀⟩ := coeff_lInf_le_shift_sub_kBounded w h m
  have hshift_O : (fun n : ℕ ↦ ((n + k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n + k₀))⁻¹)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound ((rho w) ^ k₀)⁻¹ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle_n : (n : ℝ) ≤ ((n + k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k₀
    have hrpow : ((n + k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hle_n (by norm_num)
    have hpow : ((rho w) ^ (n + k₀))⁻¹ = ((rho w) ^ k₀)⁻¹ * ((rho w) ^ n)⁻¹ := by
      rw [pow_add, mul_inv, mul_comm ((rho w) ^ k₀)⁻¹]
    have hnn1 : 0 ≤ ((n + k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n + k₀))⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (inv_nonneg.mpr (pow_nonneg (rho_pos w).le _))
    have hnn2 : 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (inv_nonneg.mpr (pow_nonneg (rho_pos w).le _))
    have hnn3 : 0 ≤ ((rho w) ^ k₀)⁻¹ * ((rho w) ^ n)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (rho_pos w).le _))
        (inv_nonneg.mpr (pow_nonneg (rho_pos w).le _))
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, hpow]
    calc ((n + k₀ : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (((rho w) ^ k₀)⁻¹ * ((rho w) ^ n)⁻¹)
        ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (((rho w) ^ k₀)⁻¹ * ((rho w) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_right hrpow hnn3
      _ = ((rho w) ^ k₀)⁻¹ * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by ring
  have hcomp_lo : (fun n : ℕ ↦ coeff (n + k₀) S) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) :=
    (hlo.comp_tendsto (tendsto_add_atTop_nat k₀)).trans_isBigO hshift_O
  have hdom : (fun n : ℕ ↦ (lInfCount w n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hcomp_lo
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hS_nn _)]
    exact hk₀ n
  have heqv := lInfCount_asymp w
  let c₀ : ℝ := -bInf w / (2 * √Real.pi)
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr (bInf_neg w)) (by positivity)
  have h1 : (fun n : ℕ ↦ c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) :=
    heqv.symm.trans_isLittleO hdom
  rw [Asymptotics.isLittleO_iff] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (half_pos hc₀_pos))
  have hbad := hN (max N 1) (le_max_left N 1)
  have hpos_m : 1 ≤ max N 1 := le_max_right N 1
  have hn_pos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hpos_m
  have hfac_pos : 0 < ((max N 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (max N 1))⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (inv_pos.mpr (pow_pos (rho_pos w) _))
  have hc_nn : 0 ≤ c₀ * ((max N 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (max N 1))⁻¹ := by
    rw [mul_assoc]
    exact mul_nonneg hc₀_pos.le hfac_pos.le
  rw [Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg hfac_pos.le, mul_assoc] at hbad
  have hc_le : c₀ ≤ c₀ / 2 := (mul_le_mul_iff_left₀ hfac_pos).mp hbad
  linarith

/-- Asymptotic upper-bound constant `\overline{C} = (b_∞ - d_m^{(h)}) / Γ(-1/2)` in
Corollary 2 (`arxiv_ver.tex:616`). -/
noncomputable def cUpper (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : ℝ :=
  (bInf w - dBounded w h m) / Real.Gamma (-(1 / 2 : ℝ))

theorem cUpper_def (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    cUpper w h m = (bInf w - dBounded w h m) / Real.Gamma (-(1 / 2 : ℝ)) := by rfl

theorem cUpper_eq (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    cUpper w h m = (dBounded w h m - bInf w) / (2 * √Real.pi) := by
  rw [cUpper_def, gamma_neg_one_half]; ring

theorem cUpper_pos (w : SizeWeights) [IsAdmissible w] (h m : ℕ) : 0 < cUpper w h m := by
  rw [cUpper_eq]
  exact div_pos (sub_pos.mpr (bInf_lt_dBounded w h m)) (by positivity)

/-- Corollary 2 (`arxiv_ver.tex:612-619`): for every admissible weight `w` and all
`h, m : ℕ`, `limsup_{n → ∞} [z^n] L_m(z) / (\overline{C} n^{-3/2} ρ^{-n}) ≤ 1`. -/
theorem lCount_limsup_le_cUpper (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    atTop.limsup
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ 1 := by
  let R := kBoundedRadius w h
  let f : ℂ → ℂ := fun z ↦ lInfFun w z - kBoundedFun w h m z
  let S : PowerSeries ℝ := lInfSeries w - kBoundedSeries w h m
  have hf_exp : HasHalfExp (rho w) (lInfPhi w) R f (aInf w - cBounded w h m)
      (bInf w - dBounded w h m) :=
    ((lInfFun_hasHalfExp w).mono le_rfl (kBoundedRadius_le_lInfRadius w h)).sub
      (kBoundedFun_hasHalfExp w h m)
  have hne : bInf w - dBounded w h m ≠ 0 := sub_ne_zero.mpr (bInf_lt_dBounded w h m).ne
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((coeff (R := ℝ) n S : ℝ) : ℂ) * z ^ n) (f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := ((lInfSeries_onOpenDisc_rho w).sub
      (kBoundedSeries_onOpenDisc_rho w h m)).hasSum_evalAt hz_norm
    have hfeq : f z = S.evalAt z := by
      dsimp only [f, S]
      rw [onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
        (kBoundedSeries_onOpenDisc_rho w h m) hz_norm,
        lInfFun_eqOn_ball w hz, kBoundedFun_eqOn_ball w h m hz]
    rw [hfeq]
    simpa only [Complex.real_smul] using hsum
  have heqv := hf_exp.isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    (one_lt_kBoundedRadius w h) (rho_pos w) hne hc
  have heqv' : (fun n : ℕ ↦ coeff n S) ~[atTop]
      (fun n : ℕ ↦ cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine heqv.congr_right (Eventually.of_forall fun n ↦ ?_)
    rw [cUpper_eq]; ring
  have hnz : ∀ᶠ n : ℕ in atTop,
      cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero (cUpper_pos w h m).ne'
        (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ coeff n S / (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv'
  have hle : (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ coeff n S / (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos (cUpper_pos w h m) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hadd : coeff n (lSeries w m) + coeff n (kSeries w m) = coeff n (lInfSeries w) := by
      rw [← map_add, lSeries_add_kSeries]
    have hnum : (lCount w m n : ℝ) ≤ coeff n S := by
      dsimp only [S]
      rw [map_sub, ← hadd, coeff_lSeries]
      linarith [coeff_kBoundedSeries_le_kSeries w h m n]
    exact hnum
  have hnn : ∀ᶠ n in atTop, 0 ≤ (lCount w m n : ℝ) /
      (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos (cUpper_pos w h m) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cUpper w h m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, hnn⟩
  exact (Filter.limsup_le_limsup hle hcob hratio.isBoundedUnder_le).trans_eq hratio.limsup_eq

end Papers.arxiv_1509_06139
