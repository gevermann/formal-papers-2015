module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_06071.Voronovskaja
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Simultaneous Approximation for Bivariate Generalized Baskakov-Kantorovich Operators

This module formalizes Section 4.3 (Simultaneous approximation) of Goyal and Agrawal's paper on
bivariate generalized Baskakov-Kantorovich operators $K_{n,n}^a$:

* `Papers.arxiv_1505_06071.tsum_baskakovWeight1D_mul_sub_sq`: discrete Baskakov variance identity.
* `Papers.arxiv_1505_06071.abs_deriv_baskakovKantorovich2D_fst_le_of_product_bound`:
  weighted Cauchy--Schwarz derivative bound for remainders dominated by sums of products.
* `Papers.arxiv_1505_06071.IsWeightedContinuous.swap` / `IsWeightedC1.swap` /
  `IsWeightedC2.swap` / `IsWeightedC3.swap`: coordinate-swap symmetry on $I = [0,\infty)^2$.
* `Papers.arxiv_1505_06071.tendsto_deriv_baskakovKantorovich2D_fst` / `_snd`:
  Theorem 6 (`\label{t10}`, equations (4.19)--(4.20)).
* `Papers.arxiv_1505_06071.tendsto_voronovskaja_deriv_baskakovKantorovich2D_fst` / `_snd`:
  Theorem 7 (Voronovskaja-type theorem for first-order partial derivatives).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory BigOperators

/-! ### Discrete Baskakov Variance and Weighted Derivative Tail Estimate -/

/-- Summability of the discrete Baskakov second central moment series
$\sum_{k=0}^\infty W_{n,k}^a(x)(k - nx)^2$. -/
theorem summable_baskakovWeight1D_mul_sub_sq (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) := by
  rw [show (fun k : ℕ ↦ baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) =
      fun k ↦ (baskakovWeight1D a n k x * (k : ℝ) ^ 2 +
        (-2 * (n : ℝ) * x) * (baskakovWeight1D a n k x * (k : ℝ))) +
        ((n : ℝ) * x) ^ 2 * baskakovWeight1D a n k x from funext fun _ ↦ by ring]
  exact ((summable_baskakovWeight1D_mul_sq a n hx).add
    ((summable_baskakovWeight1D_mul_id a n hx).mul_left _)).add
    ((summable_baskakovWeight1D a n hx).mul_left _)

/-- Discrete Baskakov second central moment identity:
$\sum_{k=0}^\infty W_{n,k}^a(x)(k - nx)^2 = nx(1+x) + \left(\frac{ax}{1+x}\right)^2 +
\frac{ax}{1+x}$. -/
theorem tsum_baskakovWeight1D_mul_sub_sq (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) =
      (n : ℝ) * x * (1 + x) + (a * x / (1 + x)) ^ 2 + a * x / (1 + x) := by
  have hs2 := summable_baskakovWeight1D_mul_sq a n hx
  have hs1 := (summable_baskakovWeight1D_mul_id a n hx).mul_left (-2 * (n : ℝ) * x)
  have hs0 := (summable_baskakovWeight1D a n hx).mul_left (((n : ℝ) * x) ^ 2)
  rw [show (fun k : ℕ ↦ baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) =
      fun k ↦ (baskakovWeight1D a n k x * (k : ℝ) ^ 2 +
        (-2 * (n : ℝ) * x) * (baskakovWeight1D a n k x * (k : ℝ))) +
        ((n : ℝ) * x) ^ 2 * baskakovWeight1D a n k x from funext fun _ ↦ by ring,
    (hs2.add hs1).tsum_add hs0, hs2.tsum_add hs1, tsum_mul_left, tsum_mul_left,
    tsum_baskakovWeight1D_mul_sq a n hx, tsum_baskakovWeight1D_mul_id a n hx,
    tsum_baskakovWeight1D a n hx]
  ring

private lemma tsum_baskakovWeight1D_mul_sub_sq_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) ≤
      ((n : ℝ) + 1) * (x * (1 + x) + (a * x / (1 + x)) ^ 2 + a * x / (1 + x)) := by
  rw [tsum_baskakovWeight1D_mul_sub_sq a n hx]
  have h1 : 0 ≤ x * (1 + x) := mul_nonneg hx (by linarith)
  have h2 : 0 ≤ (a * x / (1 + x)) ^ 2 + a * x / (1 + x) := by
    have : 0 ≤ a * x / (1 + x) := div_nonneg (mul_nonneg ha hx) (by linarith); positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma cell_uIcc_subset_halfLine (n k : ℕ) :
    Set.uIcc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) ⊆ halfLine := by
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n k)]
  exact fun u hu ↦ mem_halfLine.mpr ((cellLeft_nonneg n k).trans hu.1)

/-- Jensen's inequality for the univariate Kantorovich cell average:
$\left((n+1)\int_{k/(n+1)}^{(k+1)/(n+1)} g(u)\,du\right)^2 \le
(n+1)\int_{k/(n+1)}^{(k+1)/(n+1)} g(u)^2\,du$. -/
lemma kantorovichCellAvg1D_sq_le (n k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g halfLine) :
    (kantorovichCellAvg1D n k g) ^ 2 ≤ kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2) := by
  let c : ℝ := kantorovichCellAvg1D n k g
  have hgc := hg.mono (cell_uIcc_subset_halfLine n k)
  have hint1 : IntervalIntegrable g volume ((k : ℝ) / ((n : ℝ) + 1))
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) := hgc.intervalIntegrable
  have hint2 : IntervalIntegrable (fun u ↦ (g u) ^ 2) volume ((k : ℝ) / ((n : ℝ) + 1))
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) := (hgc.pow 2).intervalIntegrable
  have hnn : 0 ≤ kantorovichCellAvg1D n k (fun u ↦ (g u - c) ^ 2) :=
    kantorovichCellAvg1D_nonneg n k fun _ _ ↦ sq_nonneg _
  rw [show (fun u ↦ (g u - c) ^ 2) = fun u ↦ ((g u) ^ 2 + (-2 * c) * g u) + c ^ 2 from
      funext fun _ ↦ by ring,
    kantorovichCellAvg1D_add n k (hint2.add (hint1.const_mul _)) intervalIntegrable_const,
    kantorovichCellAvg1D_add n k hint2 (hint1.const_mul _),
    kantorovichCellAvg1D_smul, kantorovichCellAvg1D_const] at hnn
  dsimp [c] at hnn; nlinarith

private lemma summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound {a : ℝ} (ha : 0 ≤ a)
    (n γ : ℕ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g halfLine) (hg_nn : ∀ u ∈ halfLine, 0 ≤ g u)
    (M : ℝ) (hg_bdd : ∀ u ∈ halfLine, g u ≤ M / weight1D γ u) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k x * kantorovichCellAvg1D n k g) := by
  have hdom := (summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n γ hx).mul_left M
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
    (kantorovichCellAvg1D_nonneg n k fun u hu ↦
      hg_nn u (mem_halfLine.mpr ((cellLeft_nonneg n k).trans hu.1)))) (fun k ↦ ?_) hdom
  have hint_w : IntervalIntegrable (fun u ↦ M * (weight1D γ u)⁻¹) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
    simp_rw [inv_weight1D]
    exact (continuous_const.mul (continuous_const.add (continuous_pow γ))).intervalIntegrable _ _
  have hmono : kantorovichCellAvg1D n k g ≤
      M * kantorovichCellAvg1D n k (fun u ↦ (weight1D γ u)⁻¹) := by
    rw [← kantorovichCellAvg1D_smul]
    exact kantorovichCellAvg1D_mono n k
      (hg_cont.mono (cell_uIcc_subset_halfLine n k)).intervalIntegrable hint_w fun u hu ↦ by
        rw [← div_eq_mul_inv]; exact hg_bdd u (mem_halfLine.mpr ((cellLeft_nonneg n k).trans hu.1))
  exact (mul_le_mul_of_nonneg_left hmono (baskakovWeight1D_nonneg ha n k hx)).trans_eq (by ring)

private lemma summable_baskakovWeight1D_kantorovichCellAvg1D_sq_of_bound {a : ℝ} (ha : 0 ≤ a)
    (n γ : ℕ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g halfLine) (hg_nn : ∀ u ∈ halfLine, 0 ≤ g u)
    (M : ℝ) (hg_bdd : ∀ u ∈ halfLine, g u ≤ M / weight1D γ u) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2)) := by
  refine summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound ha n (2 * γ)
    (hg_cont.pow 2) (fun _ _ ↦ sq_nonneg _) (2 * M ^ 2) (fun u hu ↦ ?_) hx
  have hsq : (g u) ^ 2 ≤ M ^ 2 * (weight1D γ u)⁻¹ ^ 2 := by
    have h1 := pow_le_pow_left₀ (hg_nn u hu) ((hg_bdd u hu).trans_eq (div_eq_mul_inv _ _)) 2
    rwa [mul_pow] at h1
  exact (hsq.trans (mul_le_mul_of_nonneg_left (inv_weight1D_sq_le γ (mem_halfLine.mp hu))
    (sq_nonneg M))).trans_eq (by rw [div_eq_mul_inv]; ring)

private lemma abs_sub_mul_cellAvg_le_amgm (n k : ℕ) (x : ℝ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g halfLine) {ε : ℝ} (hε : 0 < ε) :
    |(k : ℝ) - (n : ℝ) * x| * kantorovichCellAvg1D n k g ≤
      (ε / 2) * ((k : ℝ) - (n : ℝ) * x) ^ 2 +
        (1 / (2 * ε)) * kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2) := by
  have hamgm := mul_le_half_eps_sq_add |(k : ℝ) - (n : ℝ) * x| (kantorovichCellAvg1D n k g) hε
  rw [sq_abs] at hamgm
  linarith [mul_le_mul_of_nonneg_left (kantorovichCellAvg1D_sq_le n k hg_cont)
    (by positivity : 0 ≤ 1 / (2 * ε))]

private lemma summable_abs_sub_mul_baskakovWeight1D_cellAvg {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g halfLine) (hg_nn : ∀ u ∈ halfLine, 0 ≤ g u)
    {x : ℝ} (hx : 0 ≤ x)
    (hs2 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2))) :
    Summable (fun k : ℕ ↦
      |(k : ℝ) - (n : ℝ) * x| * baskakovWeight1D a n k x * kantorovichCellAvg1D n k g) := by
  have hdom :=
    ((summable_baskakovWeight1D_mul_sub_sq a n hx).mul_left (1 / 2)).add (hs2.mul_left (1 / 2))
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
    (mul_nonneg (abs_nonneg _) (baskakovWeight1D_nonneg ha n k hx))
    (kantorovichCellAvg1D_nonneg n k fun u hu ↦
      hg_nn u (mem_halfLine.mpr ((cellLeft_nonneg n k).trans hu.1)))) (fun k ↦ ?_) hdom
  linarith [mul_le_mul_of_nonneg_left (abs_sub_mul_cellAvg_le_amgm n k x hg_cont zero_lt_one)
    (baskakovWeight1D_nonneg ha n k hx)]

private lemma tsum_abs_sub_mul_baskakovWeight1D_cellAvg_le {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) {g : ℝ → ℝ} (hg_cont : ContinuousOn g halfLine) (hg_nn : ∀ u ∈ halfLine, 0 ≤ g u)
    {x : ℝ} (hx : 0 ≤ x)
    (hs2 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2))) :
    (∑' k : ℕ, |(k : ℝ) - (n : ℝ) * x| * baskakovWeight1D a n k x * kantorovichCellAvg1D n k g) ≤
      Real.sqrt (∑' k : ℕ, baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) *
        Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g u) ^ 2) x) := by
  refine le_sqrt_mul_of_forall_pos_le
    (tsum_nonneg fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx) (sq_nonneg _))
    (baskakovKantorovich1D_nonneg ha n hx fun _ _ ↦ sq_nonneg _) fun ε hε ↦ ?_
  have hs_lhs := summable_abs_sub_mul_baskakovWeight1D_cellAvg ha n hg_cont hg_nn hx hs2
  have hs_v := (summable_baskakovWeight1D_mul_sub_sq a n hx).mul_left (ε / 2)
  have hs_g := hs2.mul_left (1 / (2 * ε))
  have hle : ∀ k : ℕ,
      |(k : ℝ) - (n : ℝ) * x| * baskakovWeight1D a n k x * kantorovichCellAvg1D n k g ≤
        (ε / 2) * (baskakovWeight1D a n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) +
          (1 / (2 * ε)) * (baskakovWeight1D a n k x *
            kantorovichCellAvg1D n k (fun u ↦ (g u) ^ 2)) := fun k ↦ by
    linarith [mul_le_mul_of_nonneg_left (abs_sub_mul_cellAvg_le_amgm n k x hg_cont hε)
      (baskakovWeight1D_nonneg ha n k hx)]
  exact (hs_lhs.tsum_le_tsum hle (hs_v.add hs_g)).trans_eq (by
    rw [hs_v.tsum_add hs_g, tsum_mul_left, tsum_mul_left, ← baskakovKantorovich1D_def])

private lemma abs_kantorovichCellAvg2D_le_sum_product {R : ℝ × ℝ → ℝ}
    (hRc : ContinuousOn R quadrantI) {ι : Type*} (s : Finset ι) (g₁ g₂ : ι → ℝ → ℝ)
    (hg₁_cont : ∀ i ∈ s, ContinuousOn (g₁ i) halfLine)
    (hg₂_cont : ∀ i ∈ s, ContinuousOn (g₂ i) halfLine)
    (hbound : ∀ p ∈ quadrantI, |R p| ≤ ∑ i ∈ s, g₁ i p.1 * g₂ i p.2) (n₁ n₂ k₁ k₂ : ℕ) :
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ R| ≤
      ∑ i ∈ s, kantorovichCellAvg1D n₁ k₁ (g₁ i) * kantorovichCellAvg1D n₂ k₂ (g₂ i) := by
  let a₁ : ℝ := (k₁ : ℝ) / ((n₁ : ℝ) + 1); let b₁ : ℝ := ((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1)
  let a₂ : ℝ := (k₂ : ℝ) / ((n₂ : ℝ) + 1); let b₂ : ℝ := ((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)
  have hle1 : a₁ ≤ b₁ := cellLeft_le_cellRight n₁ k₁
  have hle2 : a₂ ≤ b₂ := cellLeft_le_cellRight n₂ k₂
  have hinner_abs : ∀ v ∈ Set.Icc a₂ b₂,
      |∫ u in a₁..b₁, R (u, v)| ≤ ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * g₂ i v := fun v hv ↦ by
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    have hR_int : IntervalIntegrable (fun u ↦ |R (u, v)|) volume a₁ b₁ := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hle1]
      exact hRc.abs.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, hv0⟩
    have hsum_int : ∀ i ∈ s, IntervalIntegrable (fun u ↦ g₁ i u * g₂ i v) volume a₁ b₁ :=
      fun i hi ↦
        ((hg₁_cont i hi).mono (cell_uIcc_subset_halfLine n₁ k₁)).intervalIntegrable.mul_const _
    have hsum_int' : IntervalIntegrable (fun u ↦ ∑ i ∈ s, g₁ i u * g₂ i v) volume a₁ b₁ := by
      rw [show (fun u ↦ ∑ i ∈ s, g₁ i u * g₂ i v) = ∑ i ∈ s, fun u ↦ g₁ i u * g₂ i v from
        funext fun u ↦ (Finset.sum_apply u s (fun i u ↦ g₁ i u * g₂ i v)).symm]
      exact IntervalIntegrable.sum s hsum_int
    calc
      |∫ u in a₁..b₁, R (u, v)| ≤ ∫ u in a₁..b₁, |R (u, v)| :=
          intervalIntegral.abs_integral_le_integral_abs hle1
      _ ≤ ∫ u in a₁..b₁, ∑ i ∈ s, g₁ i u * g₂ i v :=
          intervalIntegral.integral_mono_on hle1 hR_int hsum_int'
            fun u hu ↦ hbound (u, v) (mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, hv0⟩)
      _ = ∑ i ∈ s, ∫ u in a₁..b₁, g₁ i u * g₂ i v := intervalIntegral.integral_finsetSum hsum_int
      _ = ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * g₂ i v :=
          Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_mul_const _ _
  have houter_cont : ContinuousOn (fun v ↦ ∫ u in a₁..b₁, R (u, v)) (Set.uIcc a₂ b₂) := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ R (max p.1 0, max p.2 0)
    have hψ : Continuous ψ := hRc.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      fun p ↦ mem_quadrantI.mpr ⟨le_max_right p.1 0, le_max_right p.2 0⟩
    have hψ' : Continuous (Function.uncurry fun v u ↦ ψ (u, v)) := hψ.comp continuous_swap
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hψ' a₁ b₁).continuousOn.congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hle2] at hv
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hle1] at hu; dsimp [ψ]
    rw [max_eq_left ((cellLeft_nonneg n₁ k₁).trans hu.1),
      max_eq_left ((cellLeft_nonneg n₂ k₂).trans hv.1)]
  have hrhs_int : ∀ i ∈ s, IntervalIntegrable (fun v ↦ (∫ u in a₁..b₁, g₁ i u) * g₂ i v)
      volume a₂ b₂ := fun i hi ↦
    ((hg₂_cont i hi).mono (cell_uIcc_subset_halfLine n₂ k₂)).intervalIntegrable.const_mul _
  have hrhs_int' : IntervalIntegrable
      (fun v ↦ ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * g₂ i v) volume a₂ b₂ := by
    rw [show (fun v ↦ ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * g₂ i v) =
      ∑ i ∈ s, fun v ↦ (∫ u in a₁..b₁, g₁ i u) * g₂ i v from
      funext fun v ↦ (Finset.sum_apply v s (fun i v ↦ (∫ u in a₁..b₁, g₁ i u) * g₂ i v)).symm]
    exact IntervalIntegrable.sum s hrhs_int
  rw [kantorovichCellAvg2D_def, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1))]
  change ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * |∫ v in a₂..b₂, ∫ u in a₁..b₁, R (u, v)| ≤ _
  calc
    ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * |∫ v in a₂..b₂, ∫ u in a₁..b₁, R (u, v)|
      ≤ ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ∫ v in a₂..b₂, |∫ u in a₁..b₁, R (u, v)| :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.abs_integral_le_integral_abs hle2) (by positivity)
    _ ≤ ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) *
          ∫ v in a₂..b₂, ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * g₂ i v :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hle2
          houter_cont.abs.intervalIntegrable hrhs_int' hinner_abs) (by positivity)
    _ = ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) *
          ∑ i ∈ s, (∫ u in a₁..b₁, g₁ i u) * (∫ v in a₂..b₂, g₂ i v) := by
        congr 1; rw [intervalIntegral.integral_finsetSum hrhs_int]
        exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    _ = ∑ i ∈ s, kantorovichCellAvg1D n₁ k₁ (g₁ i) * kantorovichCellAvg1D n₂ k₂ (g₂ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [kantorovichCellAvg1D_def, kantorovichCellAvg1D_def]; ring

/-- Weighted Cauchy--Schwarz derivative bound for a polynomially bounded remainder $R$ dominated
on $I = [0,\infty)^2$ by a finite sum of nonnegative product functions $\sum_{i \in s} g_{1,i}(u)
g_{2,i}(v)$. -/
theorem abs_deriv_baskakovKantorovich2D_fst_le_of_product_bound
    {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ} {R : ℝ × ℝ → ℝ} (hR : IsPolyBounded γ₁ γ₂ R)
    {ι : Type*} (s : Finset ι) (g₁ g₂ : ι → ℝ → ℝ) (γg₁ γg₂ : ι → ℕ)
    (hg₁_cont : ∀ i ∈ s, ContinuousOn (g₁ i) halfLine)
    (hg₂_cont : ∀ i ∈ s, ContinuousOn (g₂ i) halfLine)
    (hg₁_nn : ∀ i ∈ s, ∀ u ∈ halfLine, 0 ≤ g₁ i u)
    (hg₂_nn : ∀ i ∈ s, ∀ v ∈ halfLine, 0 ≤ g₂ i v)
    (hg₁_bdd : ∀ i ∈ s, ∃ M ≥ 0, ∀ u ∈ halfLine, g₁ i u ≤ M / weight1D (γg₁ i) u)
    (hg₂_bdd : ∀ i ∈ s, ∃ M ≥ 0, ∀ v ∈ halfLine, g₂ i v ≤ M / weight1D (γg₂ i) v)
    (hbound : ∀ p ∈ quadrantI, |R p| ≤ ∑ i ∈ s, g₁ i p.1 * g₂ i p.2)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    |deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ R ω y) x| ≤
      (x * (1 + x))⁻¹ *
        Real.sqrt (∑' k₁ : ℕ, baskakovWeight1D a n₁ k₁ x * ((k₁ : ℝ) - (n₁ : ℝ) * x) ^ 2) *
        (∑ i ∈ s, Real.sqrt (baskakovKantorovich1D a n₁ (fun u ↦ (g₁ i u) ^ 2) x) *
          baskakovKantorovich1D a n₂ (g₂ i) y) +
      (a / (1 + x) ^ 2) *
        (∑ i ∈ s, baskakovKantorovich1D a n₁ (g₁ i) x *
          baskakovKantorovich1D a n₂ (g₂ i) y) := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have hs1 : ∀ i ∈ s, Summable (fun k₁ : ℕ ↦
      baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ (g₁ i)) := fun i hi ↦ by
    obtain ⟨M, _, hb⟩ := hg₁_bdd i hi
    exact summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound ha n₁ (γg₁ i)
      (hg₁_cont i hi) (hg₁_nn i hi) M hb hx0
  have hs1_sq : ∀ i ∈ s, Summable (fun k₁ : ℕ ↦
      baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ (fun u ↦ (g₁ i u) ^ 2)) :=
    fun i hi ↦ by
      obtain ⟨M, _, hb⟩ := hg₁_bdd i hi
      exact summable_baskakovWeight1D_kantorovichCellAvg1D_sq_of_bound ha n₁ (γg₁ i)
        (hg₁_cont i hi) (hg₁_nn i hi) M hb hx0
  have hs1_abs : ∀ i ∈ s, Summable (fun k₁ : ℕ ↦
      |(k₁ : ℝ) - (n₁ : ℝ) * x| * baskakovWeight1D a n₁ k₁ x *
        kantorovichCellAvg1D n₁ k₁ (g₁ i)) := fun i hi ↦
    summable_abs_sub_mul_baskakovWeight1D_cellAvg ha n₁ (hg₁_cont i hi) (hg₁_nn i hi) hx0
      (hs1_sq i hi)
  have hs2 : ∀ i ∈ s, Summable (fun k₂ : ℕ ↦
      baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg1D n₂ k₂ (g₂ i)) := fun i hi ↦ by
    obtain ⟨M, _, hb⟩ := hg₂_bdd i hi
    exact summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound ha n₂ (γg₂ i)
      (hg₂_cont i hi) (hg₂_nn i hi) M hb hy
  have hK2_nn : ∀ i ∈ s, 0 ≤ baskakovKantorovich1D a n₂ (g₂ i) y := fun i hi ↦
    baskakovKantorovich1D_nonneg ha n₂ hy fun v hv ↦ hg₂_nn i hi v (mem_halfLine.mpr hv)
  let c : ℕ → ℝ := fun k₁ ↦
    ∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ R
  have hc_le : ∀ k₁ : ℕ, |c k₁| ≤
      ∑ i ∈ s, kantorovichCellAvg1D n₁ k₁ (g₁ i) * baskakovKantorovich1D a n₂ (g₂ i) y := by
    intro k₁
    have hterm : ∀ k₂ : ℕ,
        ‖baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ R‖ ≤
          ∑ i ∈ s, kantorovichCellAvg1D n₁ k₁ (g₁ i) *
            (baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg1D n₂ k₂ (g₂ i)) := fun k₂ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight1D_nonneg ha n₂ k₂ hy)]
      refine (mul_le_mul_of_nonneg_left (abs_kantorovichCellAvg2D_le_sum_product hR.continuousOn s
        g₁ g₂ hg₁_cont hg₂_cont hbound n₁ n₂ k₁ k₂) (baskakovWeight1D_nonneg ha n₂ k₂ hy)).trans_eq
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hdom_k2 := summable_sum fun i hi ↦ (hs2 i hi).mul_left (kantorovichCellAvg1D n₁ k₁ (g₁ i))
    have hnorm_s := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom_k2
    rw [← Real.norm_eq_abs]
    exact ((norm_tsum_le_tsum_norm hnorm_s).trans (hnorm_s.tsum_le_tsum hterm hdom_k2)).trans_eq
      (by
        rw [(hasSum_sum fun i hi ↦ ((hs2 i hi).mul_left _).hasSum).tsum_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [tsum_mul_left, ← baskakovKantorovich1D_def])
  let U₁ : ℕ → ℝ := fun k₁ ↦ (x * (1 + x))⁻¹ * ∑ i ∈ s,
    (|(k₁ : ℝ) - (n₁ : ℝ) * x| * baskakovWeight1D a n₁ k₁ x *
      kantorovichCellAvg1D n₁ k₁ (g₁ i)) * baskakovKantorovich1D a n₂ (g₂ i) y
  let U₂ : ℕ → ℝ := fun k₁ ↦ (a / (1 + x) ^ 2) * ∑ i ∈ s,
    (baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ (g₁ i)) *
      baskakovKantorovich1D a n₂ (g₂ i) y
  have hU₁ : Summable U₁ := (summable_sum fun i hi ↦ (hs1_abs i hi).mul_right _).mul_left _
  have hU₂ : Summable U₂ := (summable_sum fun i hi ↦ (hs1 i hi).mul_right _).mul_left _
  have hterm_k1 : ∀ k₁ : ℕ,
      ‖((((k₁ : ℝ) - (n₁ : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2)) *
        baskakovWeight1D a n₁ k₁ x * c k₁‖ ≤ U₁ k₁ + U₂ k₁ := fun k₁ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ hx0),
      baskakovWeight1D_logDeriv_eq_sub a n₁ k₁ hx]
    have hlog_le : |((k₁ : ℝ) - (n₁ : ℝ) * x) / (x * (1 + x)) - a / (1 + x) ^ 2| ≤
        (x * (1 + x))⁻¹ * |(k₁ : ℝ) - (n₁ : ℝ) * x| + a / (1 + x) ^ 2 := by
      have h1 := abs_sub (((k₁ : ℝ) - (n₁ : ℝ) * x) / (x * (1 + x))) (a / (1 + x) ^ 2)
      rw [abs_div, abs_of_pos (by positivity : 0 < x * (1 + x)),
        abs_of_nonneg (div_nonneg ha (sq_nonneg (1 + x)))] at h1
      linarith [div_eq_inv_mul |(k₁ : ℝ) - (n₁ : ℝ) * x| (x * (1 + x))]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog_le (baskakovWeight1D_nonneg ha n₁ k₁ hx0))
      (abs_nonneg (c k₁))
    have h2 := mul_le_mul_of_nonneg_left (hc_le k₁) (mul_nonneg (by positivity :
      0 ≤ (x * (1 + x))⁻¹ * |(k₁ : ℝ) - (n₁ : ℝ) * x| + a / (1 + x) ^ 2)
      (baskakovWeight1D_nonneg ha n₁ k₁ hx0))
    refine (h1.trans h2).trans_eq ?_
    dsimp [U₁, U₂]
    rw [add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_k1 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_k1 (hU₁.add hU₂)
  rw [deriv_baskakovKantorovich2D_fst ha hR n₁ n₂ hx hy, ← Real.norm_eq_abs]
  refine ((norm_tsum_le_tsum_norm hnorm_k1).trans
    ((hnorm_k1.tsum_le_tsum hterm_k1 (hU₁.add hU₂)).trans_eq (hU₁.tsum_add hU₂))).trans
    (add_le_add ?_ ?_)
  · dsimp [U₁]
    rw [tsum_mul_left, (hasSum_sum fun i hi ↦ ((hs1_abs i hi).mul_right _).hasSum).tsum_eq,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left (by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [tsum_mul_right, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tsum_abs_sub_mul_baskakovWeight1D_cellAvg_le ha n₁
        (hg₁_cont i hi) (hg₁_nn i hi) hx0 (hs1_sq i hi)) (hK2_nn i hi)) (by positivity)
  · dsimp [U₂]
    rw [tsum_mul_left, (hasSum_sum fun i hi ↦ ((hs1 i hi).mul_right _).hasSum).tsum_eq]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [tsum_mul_right, ← baskakovKantorovich1D_def]))

/-! ### Coordinate-Swap Symmetry for Weighted Smooth Spaces -/

private lemma swap_mem_quadrantI {p : ℝ × ℝ} (hp : p ∈ quadrantI) : (p.2, p.1) ∈ quadrantI :=
  mem_quadrantI.mpr ⟨(mem_quadrantI.mp hp).2, (mem_quadrantI.mp hp).1⟩

private lemma IsWeightedContinuous.congr {γ₁ γ₂ : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) (hfg : ∀ p ∈ quadrantI, g p = f p) :
    IsWeightedContinuous γ₁ γ₂ g where
  continuousOn := hf.continuousOn.congr hfg
  bounded := by
    have heq : (fun p : ℝ × ℝ ↦ |g p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI =
        (fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI := by
      ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, by rw [← hfg p hp]; exact hr⟩,
        fun ⟨p, hp, hr⟩ ↦ ⟨p, hp, by rw [hfg p hp]; exact hr⟩⟩
    rw [heq]; exact hf.bounded
  uniformContinuousOn := hf.uniformContinuousOn.congr fun p hp ↦ by rw [hfg p hp]

/-- Coordinate-swap symmetry for $C_{\gamma_1,\gamma_2}(I)$. -/
theorem IsWeightedContinuous.swap {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) :
    IsWeightedContinuous γ₂ γ₁ (fun p ↦ f (p.2, p.1)) where
  continuousOn := hf.continuousOn.comp continuous_swap.continuousOn fun _ hp ↦ swap_mem_quadrantI hp
  bounded := by
    have heq : (fun p : ℝ × ℝ ↦ |f (p.2, p.1)| * weight2D γ₂ γ₁ p.1 p.2) '' quadrantI =
        (fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI := by
      ext r; simp only [Set.mem_image]
      refine ⟨fun ⟨p, hp, hr⟩ ↦ ⟨(p.2, p.1), swap_mem_quadrantI hp, ?_⟩,
        fun ⟨p, hp, hr⟩ ↦ ⟨(p.2, p.1), swap_mem_quadrantI hp, ?_⟩⟩ <;>
        (dsimp only; simp only [weight2D_def] at hr ⊢; rw [mul_comm (weight1D _ _) (weight1D _ _)]
         exact hr)
    rw [heq]; exact hf.bounded
  uniformContinuousOn :=
    (hf.uniformContinuousOn.comp
      (uniformContinuous_snd.prodMk uniformContinuous_fst).uniformContinuousOn
      fun _ hp ↦ swap_mem_quadrantI hp).congr fun _ _ ↦ by
        dsimp only [Function.comp_apply]; simp only [weight2D_def]; ring

private lemma partialDerivX_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivX (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivY f (p.2, p.1) := by
  funext p; rw [partialDerivX_def, partialDerivY_def]
private lemma partialDerivY_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivY (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivX f (p.2, p.1) := by
  funext p; rw [partialDerivY_def, partialDerivX_def]
private lemma partialDerivXX_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivXX (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivYY f (p.2, p.1) := by
  rw [partialDerivXX_def, partialDerivX_swap_fn, partialDerivX_swap_fn, partialDerivYY_def]
private lemma partialDerivYY_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivYY (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivXX f (p.2, p.1) := by
  rw [partialDerivYY_def, partialDerivY_swap_fn, partialDerivY_swap_fn, partialDerivXX_def]
private lemma partialDerivXY_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivXY (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivX (partialDerivY f) (p.2, p.1) := by
  rw [partialDerivXY_def, partialDerivX_swap_fn, partialDerivY_swap_fn]
private lemma partialDerivXXX_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivXXX (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivYYY f (p.2, p.1) := by
  rw [partialDerivXXX_def, partialDerivXX_swap_fn, partialDerivX_swap_fn, partialDerivYYY_def]
private lemma partialDerivYYY_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivYYY (fun q ↦ f (q.2, q.1)) = fun p ↦ partialDerivXXX f (p.2, p.1) := by
  rw [partialDerivYYY_def, partialDerivYY_swap_fn, partialDerivY_swap_fn, partialDerivXXX_def]
private lemma partialDerivXXY_swap_fn (f : ℝ × ℝ → ℝ) :
    partialDerivXXY (fun q ↦ f (q.2, q.1)) =
      fun p ↦ partialDerivX (partialDerivYY f) (p.2, p.1) := by
  rw [partialDerivXXY_def, partialDerivXX_swap_fn, partialDerivY_swap_fn]

/-- Coordinate-swap symmetry for $C_{\gamma_1,\gamma_2}^1(I)$. -/
theorem IsWeightedC1.swap {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC1 γ₁ γ₂ f) :
    IsWeightedC1 γ₂ γ₁ (fun p ↦ f (p.2, p.1)) where
  toIsWeightedContinuous := hf.toIsWeightedContinuous.swap
  diffX _ hp := hf.diffY _ (swap_mem_quadrantI hp)
  diffY _ hp := hf.diffX _ (swap_mem_quadrantI hp)
  weighted_x := by rw [partialDerivX_swap_fn]; exact hf.weighted_y.swap
  weighted_y := by rw [partialDerivY_swap_fn]; exact hf.weighted_x.swap

/-- Coordinate-swap symmetry for $C_{\gamma_1,\gamma_2}^2(I)$. -/
theorem IsWeightedC2.swap {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC2 γ₁ γ₂ f) :
    IsWeightedC2 γ₂ γ₁ (fun p ↦ f (p.2, p.1)) where
  toIsWeightedC1 := hf.toIsWeightedC1.swap
  diffXX _ hp := by simp_rw [partialDerivX_swap_fn]; exact hf.diffYY _ (swap_mem_quadrantI hp)
  diffXY _ hp := by simp_rw [partialDerivX_swap_fn]; exact hf.diffYX _ (swap_mem_quadrantI hp)
  diffYX _ hp := by simp_rw [partialDerivY_swap_fn]; exact hf.diffXY _ (swap_mem_quadrantI hp)
  diffYY _ hp := by simp_rw [partialDerivY_swap_fn]; exact hf.diffXX _ (swap_mem_quadrantI hp)
  symm_xy _ hp := by
    rw [partialDerivY_swap_fn, partialDerivX_swap_fn, partialDerivXY_swap_fn, ← partialDerivXY_def]
    exact (hf.symm_xy _ (swap_mem_quadrantI hp)).symm
  weighted_xx := by rw [partialDerivXX_swap_fn]; exact hf.weighted_yy.swap
  weighted_xy := by
    rw [partialDerivXY_swap_fn]
    exact hf.weighted_xy.swap.congr fun _ hp ↦ hf.symm_xy _ (swap_mem_quadrantI hp)
  weighted_yy := by rw [partialDerivYY_swap_fn]; exact hf.weighted_xx.swap

private lemma partialDerivXY_swap_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC2 γ₁ γ₂ f)
    {p : ℝ × ℝ} (hp : p ∈ quadrantI) :
    partialDerivXY (fun q ↦ f (q.2, q.1)) p = partialDerivXY f (p.2, p.1) := by
  rw [partialDerivXY_swap_fn]; exact hf.symm_xy _ (swap_mem_quadrantI hp)

private lemma partialDerivXXY_swap_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC3 γ₁ γ₂ f)
    {p : ℝ × ℝ} (hp : p ∈ quadrantI) :
    partialDerivXXY (fun q ↦ f (q.2, q.1)) p = partialDerivXYY f (p.2, p.1) := by
  rw [partialDerivXXY_swap_fn]; exact hf.symm_xyy _ (swap_mem_quadrantI hp)

private lemma partialDerivXYY_swap_eq {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC3 γ₁ γ₂ f)
    {p : ℝ × ℝ} (hp : p ∈ quadrantI) :
    partialDerivXYY (fun q ↦ f (q.2, q.1)) p = partialDerivXXY f (p.2, p.1) := by
  rw [partialDerivXYY_def, partialDerivY_def]
  have hc : derivWithin (fun v ↦ partialDerivXY (fun q ↦ f (q.2, q.1)) (p.1, v)) (Set.Ici 0) p.2 =
      derivWithin (fun v ↦ partialDerivXY f (v, p.1)) (Set.Ici 0) p.2 :=
    derivWithin_congr
      (fun v hv ↦ partialDerivXY_swap_eq hf.toIsWeightedC2
        (mem_quadrantI.mpr ⟨(mem_quadrantI.mp hp).1, hv⟩))
      (partialDerivXY_swap_eq hf.toIsWeightedC2 hp)
  rw [hc, ← partialDerivX_def (partialDerivXY f) (p.2, p.1)]
  exact hf.symm_xxy _ (swap_mem_quadrantI hp)

/-- Coordinate-swap symmetry for $C_{\gamma_1,\gamma_2}^3(I)$. -/
theorem IsWeightedC3.swap {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC3 γ₁ γ₂ f) :
    IsWeightedC3 γ₂ γ₁ (fun p ↦ f (p.2, p.1)) where
  toIsWeightedC2 := hf.toIsWeightedC2.swap
  diffXXX _ hp := by simp_rw [partialDerivXX_swap_fn]; exact hf.diffYYY _ (swap_mem_quadrantI hp)
  diffXXY _ hp := by simp_rw [partialDerivXX_swap_fn]; exact hf.diffYYX _ (swap_mem_quadrantI hp)
  diffXYX _ hp := (hf.diffXYY _ (swap_mem_quadrantI hp)).congr
    (fun u hu ↦ partialDerivXY_swap_eq hf.toIsWeightedC2
      (mem_quadrantI.mpr ⟨hu, (mem_quadrantI.mp hp).2⟩))
    (partialDerivXY_swap_eq hf.toIsWeightedC2 hp)
  diffXYY _ hp := (hf.diffXYX _ (swap_mem_quadrantI hp)).congr
    (fun v hv ↦ partialDerivXY_swap_eq hf.toIsWeightedC2
      (mem_quadrantI.mpr ⟨(mem_quadrantI.mp hp).1, hv⟩))
    (partialDerivXY_swap_eq hf.toIsWeightedC2 hp)
  diffYYX _ hp := by simp_rw [partialDerivYY_swap_fn]; exact hf.diffXXY _ (swap_mem_quadrantI hp)
  diffYYY _ hp := by simp_rw [partialDerivYY_swap_fn]; exact hf.diffXXX _ (swap_mem_quadrantI hp)
  symm_xxy p hp := by
    rw [partialDerivX_def, partialDerivXXY_swap_eq hf hp]
    have hc : derivWithin (fun u ↦ partialDerivXY (fun q ↦ f (q.2, q.1)) (u, p.2)) (Set.Ici 0) p.1 =
        derivWithin (fun u ↦ partialDerivXY f (p.2, u)) (Set.Ici 0) p.1 :=
      derivWithin_congr
        (fun u hu ↦ partialDerivXY_swap_eq hf.toIsWeightedC2
          (mem_quadrantI.mpr ⟨hu, (mem_quadrantI.mp hp).2⟩))
        (partialDerivXY_swap_eq hf.toIsWeightedC2 hp)
    rw [hc, ← partialDerivY_def (partialDerivXY f) (p.2, p.1), ← partialDerivXYY_def]
  symm_xyy _ hp := by
    rw [partialDerivYY_swap_fn, partialDerivX_swap_fn, partialDerivXYY_swap_eq hf hp,
      ← partialDerivXXY_def]
  weighted_xxx := by rw [partialDerivXXX_swap_fn]; exact hf.weighted_yyy.swap
  weighted_xxy := hf.weighted_xyy.swap.congr fun _ hp ↦ partialDerivXXY_swap_eq hf hp
  weighted_xyy := hf.weighted_xxy.swap.congr fun _ hp ↦ partialDerivXYY_swap_eq hf hp
  weighted_yyy := by rw [partialDerivYYY_swap_fn]; exact hf.weighted_xxx.swap

/-- Reduction of the second-coordinate derivative of $K_{n_1,n_2}^a$ to the first-coordinate
derivative of the coordinate-swapped operator. -/
lemma deriv_baskakovKantorovich2D_snd_eq_fst_swap {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    deriv (fun ν ↦ baskakovKantorovich2D a n₁ n₂ g x ν) y =
      deriv (fun ν ↦ baskakovKantorovich2D a n₂ n₁ (fun p ↦ g (p.2, p.1)) ν x) y := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with ν hν
  exact (baskakovKantorovich2D_swap ha hg n₁ n₂ hx (le_of_lt hν)).symm

/-! ### Explicit Derivatives of Univariate Moments and Remainder Limit -/

private lemma abs_sub_pow_le_div_weight1D_aux (r : ℕ) (x : ℝ) :
    ∃ M ≥ 0, ∀ u ∈ halfLine, |(u - x) ^ r| ≤ M / weight1D r u := by
  refine ⟨(2 * (1 + |x|)) ^ r, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 ≤ u := mem_halfLine.mp hu
  have h1 : |u - x| ≤ (1 + |x|) * (1 + u) := by
    have : |u - x| ≤ u + |x| := by simpa [abs_of_nonneg hu0] using abs_sub u x
    nlinarith [abs_nonneg x]
  have h2 : (1 + u) ^ r ≤ 2 ^ r * (1 + u ^ r) := by
    have hmax : 1 + u ≤ 2 * max 1 u := by rcases le_total 1 u with h | h <;> simp [h] <;> linarith
    have hp := pow_le_pow_left₀ (by linarith) hmax r; rw [mul_pow] at hp
    have hmaxp : (max (1 : ℝ) u) ^ r ≤ 1 + u ^ r := by
      rcases le_total 1 u with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hu0 r]
    exact hp.trans (mul_le_mul_of_nonneg_left hmaxp (by positivity))
  rw [abs_pow, div_eq_mul_inv, inv_weight1D]
  exact ((pow_le_pow_left₀ (abs_nonneg _) h1 r).trans_eq (mul_pow _ _ _)).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by rw [mul_pow]; ring))

private lemma isPolyBounded_sub_pow_mul_sub_pow (r s : ℕ) (x y : ℝ) :
    IsPolyBounded r s (fun p : ℝ × ℝ ↦ (p.1 - x) ^ r * (p.2 - y) ^ s) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := abs_sub_pow_le_div_weight1D_aux r x
  obtain ⟨M₂, hM₂, hb₂⟩ := abs_sub_pow_le_div_weight1D_aux s y
  exact isPolyBounded_mul_split (f₁ := fun u ↦ (u - x) ^ r) (f₂ := fun v ↦ (v - y) ^ s)
    (by fun_prop) (by fun_prop) ⟨M₁, hM₁, fun u hu ↦ hb₁ u (mem_halfLine.mpr hu)⟩
    ⟨M₂, hM₂, fun v hv ↦ hb₂ v (mem_halfLine.mpr hv)⟩

private lemma deriv_baskakovKantorovich2D_fst_add {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p + g p) ω y) x =
      deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ f ω y) x +
        deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ g ω y) x := by
  rw [Filter.EventuallyEq.deriv_eq (by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
    exact baskakovKantorovich2D_add_of_isPolyBounded ha hf hg n₁ n₂ (le_of_lt hω) hy)]
  exact deriv_add (hasDerivAt_baskakovKantorovich2D_fst ha hf n₁ n₂ hx hy).differentiableAt
    (hasDerivAt_baskakovKantorovich2D_fst ha hg n₁ n₂ hx hy).differentiableAt

private lemma deriv_baskakovKantorovich2D_fst_smul {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    (c : ℝ) {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ (fun p ↦ c * g p) ω y) x =
      c * deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ g ω y) x := by
  rw [show (fun ω ↦ baskakovKantorovich2D a n₁ n₂ (fun p ↦ c * g p) ω y) =
    fun ω ↦ c * baskakovKantorovich2D a n₁ n₂ g ω y from
    funext fun ω ↦ baskakovKantorovich2D_smul a n₁ n₂ c g ω y]
  exact deriv_const_mul c (hasDerivAt_baskakovKantorovich2D_fst ha hg n₁ n₂ hx hy).differentiableAt

private lemma hasDerivAt_baskakovKantorovich1D_one (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun _ ↦ (1 : ℝ)) ω) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
  exact baskakovKantorovich1D_one a n (le_of_lt hω)

private lemma hasDerivAt_a_mul_div_one_add (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ω ↦ a * ω / (1 + ω)) (a / (1 + x) ^ 2) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  convert (((hasDerivAt_id' x).const_mul a).div
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)) h1x) using 1
  simp only [Pi.add_apply]; field_simp; ring

private lemma summable_baskakovWeight1D_pow {a : ℝ} (ha : 0 ≤ a) (n r : ℕ)
    {ω : ℝ} (hω : 0 ≤ ω) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k ω * kantorovichCellAvg1D n k (fun t ↦ t ^ r)) :=
  summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound ha n r (continuous_pow r).continuousOn
    (fun _ hu ↦ pow_nonneg (mem_halfLine.mp hu) r) 1
    (fun u _ ↦ by rw [one_div, inv_weight1D]; linarith) hω

private lemma summable_baskakovWeight1D_const (a : ℝ) (n : ℕ) (c : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    Summable (fun k : ℕ ↦ baskakovWeight1D a n k ω * kantorovichCellAvg1D n k (fun _ ↦ c)) := by
  simp_rw [kantorovichCellAvg1D_const]; exact (summable_baskakovWeight1D a n hω).mul_right c

private lemma hasDerivAt_baskakovKantorovich1D_sub_one {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun t ↦ t - x) ω)
      (((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)) x := by
  have hd : HasDerivAt (fun ω ↦ ((n : ℝ) * ω + a * ω / (1 + ω) + 1 / 2) / ((n : ℝ) + 1) - x)
      (((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)) x := by
    have h1 := (((hasDerivAt_id' x).const_mul (n : ℝ)).add (hasDerivAt_a_mul_div_one_add a hx)).add
      (hasDerivAt_const x (1 / 2 : ℝ))
    convert (h1.div_const ((n : ℝ) + 1)).sub (hasDerivAt_const x x) using 1; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
  have hω0 : 0 ≤ ω := le_of_lt hω
  rw [baskakovKantorovich1D_sub a n (f := fun t ↦ t) (g := fun _ ↦ x)
    (fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _)
    (fun _ ↦ intervalIntegrable_const)
    (by simpa only [pow_one] using summable_baskakovWeight1D_pow ha n 1 hω0)
    (summable_baskakovWeight1D_const a n x hω0),
    baskakovKantorovich1D_id a n hω0, baskakovKantorovich1D_const a n x hω0]

private lemma exists_hasDerivAt_baskakovKantorovich1D_sub_two {a : ℝ} (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 < x) :
    ∃ c₀ : ℝ, ∀ n : ℕ,
      HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) ω)
        (((n : ℝ) * (2 * (1 + a * x / (1 + x))) + c₀) / ((n : ℝ) + 1) ^ 2) x := by
  let h : ℝ → ℝ := fun ω ↦ a * ω / (1 + ω)
  let P₂ : ℝ → ℝ := fun ω ↦ (ω - x) ^ 2
  let P₁ : ℝ → ℝ := fun ω ↦ (ω - x) ^ 2 + 2 * (ω - x) * h ω + 2 * ω - x + x ^ 2
  let P₀ : ℝ → ℝ := fun ω ↦ (h ω) ^ 2 + 2 * h ω - 2 * x * h ω + 1 / 3 - x + x ^ 2
  have hd_h : HasDerivAt h (a / (1 + x) ^ 2) x := hasDerivAt_a_mul_div_one_add a hx
  have hd_P₂ : HasDerivAt P₂ 0 x := by
    convert ((hasDerivAt_id' x).sub (hasDerivAt_const x x)).pow 2 using 1
    simp only [Pi.sub_apply]; ring
  have hd_P₁ : HasDerivAt P₁ (2 * (1 + a * x / (1 + x))) x := by
    have h1 : HasDerivAt (fun ω ↦ 2 * (ω - x) * h ω) (2 * h x) x := by
      convert (((hasDerivAt_id' x).sub (hasDerivAt_const x x)).const_mul 2).mul hd_h using 1
      simp only [Pi.sub_apply]; ring
    convert (((hd_P₂.add h1).add ((hasDerivAt_id' x).const_mul 2)).sub
      (hasDerivAt_const x x)).add (hasDerivAt_const x (x ^ 2)) using 1; dsimp [h]; ring
  have hdh : DifferentiableAt ℝ h x := hd_h.differentiableAt
  have hd_P₀ : DifferentiableAt ℝ P₀ x := by dsimp [P₀]; fun_prop (disch := assumption)
  refine ⟨deriv P₀ x, fun n ↦ ?_⟩
  have hd_num : HasDerivAt
      (fun ω ↦ ((n : ℝ) ^ 2 * P₂ ω + (n : ℝ) * P₁ ω + P₀ ω) / ((n : ℝ) + 1) ^ 2)
      (((n : ℝ) * (2 * (1 + a * x / (1 + x))) + deriv P₀ x) / ((n : ℝ) + 1) ^ 2) x := by
    convert ((((hd_P₂.const_mul ((n : ℝ) ^ 2)).add (hd_P₁.const_mul (n : ℝ))).add
      hd_P₀.hasDerivAt).div_const (((n : ℝ) + 1) ^ 2)) using 1; ring
  refine hd_num.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
  have hω0 : 0 ≤ ω := le_of_lt hω
  have hs2 := summable_baskakovWeight1D_pow ha n 2 hω0
  have hs1 := summable_baskakovWeight1D_smul
    (by simpa only [pow_one] using summable_baskakovWeight1D_pow ha n 1 hω0) (2 * x)
  have hc2 : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
  have hc1 : Continuous (fun t : ℝ ↦ 2 * x * t) := by fun_prop
  have hc21 : Continuous (fun t : ℝ ↦ t ^ 2 - 2 * x * t) := hc2.sub hc1
  have hs21 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k ω * kantorovichCellAvg1D n k (fun t ↦ t ^ 2 - 2 * x * t)) :=
    (hs2.sub hs1).congr fun k ↦ by
      rw [← mul_sub, ← kantorovichCellAvg1D_sub n k (hc2.intervalIntegrable _ _)
        (hc1.intervalIntegrable _ _)]
  rw [show (fun t : ℝ ↦ (t - x) ^ 2) = fun t ↦ (t ^ 2 - 2 * x * t) + x ^ 2 from
      funext fun _ ↦ by ring,
    baskakovKantorovich1D_add a n (fun _ ↦ hc21.intervalIntegrable _ _)
      (fun _ ↦ intervalIntegrable_const) hs21 (summable_baskakovWeight1D_const a n (x ^ 2) hω0),
    baskakovKantorovich1D_sub a n (fun _ ↦ hc2.intervalIntegrable _ _)
      (fun _ ↦ hc1.intervalIntegrable _ _) hs2 hs1,
    baskakovKantorovich1D_smul, baskakovKantorovich1D_sq a n hω0,
    baskakovKantorovich1D_id a n hω0, baskakovKantorovich1D_const a n (x ^ 2) hω0]
  have h1ω : 1 + ω ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp [P₂, P₁, P₀, h]; field_simp; ring

private lemma exists_hasDerivAt_baskakovKantorovich1D_sub_three {a : ℝ} (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 < x) :
    ∃ c₁ c₀ : ℝ, ∀ n : ℕ,
      HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 3) ω)
        (((n : ℝ) ^ 2 * (3 * x * (1 + x)) + (n : ℝ) * c₁ + c₀) / ((n : ℝ) + 1) ^ 3) x := by
  let h : ℝ → ℝ := fun ω ↦ a * ω / (1 + ω)
  let Q₃ : ℝ → ℝ := fun ω ↦ (ω - x) ^ 3
  let Q₂ : ℝ → ℝ := fun ω ↦
    (3 * ω ^ 3 + (9 / 2) * ω ^ 2 - 6 * x * ω ^ 2 - 6 * x * ω + 6 * x ^ 2 * ω +
      (3 / 2) * x ^ 2 - 3 * x ^ 3) + 3 * (ω - x) ^ 2 * h ω
  let Q₁ : ℝ → ℝ := fun ω ↦
    (3 / 2) * ω ^ 2 + (ω / 2) * (4 * ω ^ 2 + 6 * ω + 7) + 3 * ω * h ω * (3 + ω + h ω) -
      3 * x * (ω ^ 2 + 2 * ω + 2 * ω * h ω + (h ω) ^ 2 + 2 * h ω + 1 / 3) +
      3 * x ^ 2 * (ω + 2 * (h ω + 1 / 2)) - 3 * x ^ 3
  let Q₀ : ℝ → ℝ := fun ω ↦
    h ω * (7 / 2 + (9 / 2) * h ω + (h ω) ^ 2) + 1 / 4 -
      3 * x * ((h ω) ^ 2 + 2 * h ω + 1 / 3) + 3 * x ^ 2 * (h ω + 1 / 2) - x ^ 3
  have hd_h : HasDerivAt h (a / (1 + x) ^ 2) x := hasDerivAt_a_mul_div_one_add a hx
  have hd_Q₃ : HasDerivAt Q₃ 0 x := by
    convert ((hasDerivAt_id' x).sub (hasDerivAt_const x x)).pow 3 using 1
    simp only [Pi.sub_apply]; ring
  have hd_Q₂ : HasDerivAt Q₂ (3 * x * (1 + x)) x := by
    have hpoly : HasDerivAt (fun ω : ℝ ↦
        3 * ω ^ 3 + (9 / 2) * ω ^ 2 - 6 * x * ω ^ 2 - 6 * x * ω + 6 * x ^ 2 * ω +
          (3 / 2) * x ^ 2 - 3 * x ^ 3) (3 * x * (1 + x)) x := by
      convert (((((((((hasDerivAt_id' x).pow 3).const_mul 3).add
        (((hasDerivAt_id' x).pow 2).const_mul (9 / 2))).sub
        (((hasDerivAt_id' x).pow 2).const_mul (6 * x))).sub
        ((hasDerivAt_id' x).const_mul (6 * x))).add
        ((hasDerivAt_id' x).const_mul (6 * x ^ 2))).add (hasDerivAt_const x _)).sub
        (hasDerivAt_const x _)) using 1; ring
    have hs : HasDerivAt (fun ω : ℝ ↦ 3 * (ω - x) ^ 2) 0 x := by
      convert (((hasDerivAt_id' x).sub (hasDerivAt_const x x)).pow 2).const_mul 3 using 1
      simp only [Pi.sub_apply]; ring
    convert hpoly.add (hs.mul hd_h) using 1; ring
  have hdh : DifferentiableAt ℝ h x := hd_h.differentiableAt
  have hd_Q₁ : DifferentiableAt ℝ Q₁ x := by dsimp [Q₁]; fun_prop (disch := assumption)
  have hd_Q₀ : DifferentiableAt ℝ Q₀ x := by dsimp [Q₀]; fun_prop (disch := assumption)
  refine ⟨deriv Q₁ x, deriv Q₀ x, fun n ↦ ?_⟩
  have hd_num : HasDerivAt
      (fun ω ↦ ((n : ℝ) ^ 3 * Q₃ ω + (n : ℝ) ^ 2 * Q₂ ω + (n : ℝ) * Q₁ ω + Q₀ ω) /
        ((n : ℝ) + 1) ^ 3)
      (((n : ℝ) ^ 2 * (3 * x * (1 + x)) + (n : ℝ) * deriv Q₁ x + deriv Q₀ x) /
        ((n : ℝ) + 1) ^ 3) x := by
    convert (((((hd_Q₃.const_mul ((n : ℝ) ^ 3)).add (hd_Q₂.const_mul ((n : ℝ) ^ 2))).add
      (hd_Q₁.hasDerivAt.const_mul (n : ℝ))).add hd_Q₀.hasDerivAt).div_const
      (((n : ℝ) + 1) ^ 3)) using 1; ring
  refine hd_num.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
  have hω0 : 0 ≤ ω := le_of_lt hω
  have hs3 := summable_baskakovWeight1D_pow ha n 3 hω0
  have hs2 := summable_baskakovWeight1D_smul (summable_baskakovWeight1D_pow ha n 2 hω0) (3 * x)
  have hs1 := summable_baskakovWeight1D_smul
    (by simpa only [pow_one] using summable_baskakovWeight1D_pow ha n 1 hω0) (3 * x ^ 2)
  have hc3 : Continuous (fun t : ℝ ↦ t ^ 3) := by fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ 3 * x * t ^ 2) := by fun_prop
  have hc1 : Continuous (fun t : ℝ ↦ 3 * x ^ 2 * t) := by fun_prop
  have hc32 : Continuous (fun t : ℝ ↦ t ^ 3 - 3 * x * t ^ 2) := hc3.sub hc2
  have hc321 : Continuous (fun t : ℝ ↦ (t ^ 3 - 3 * x * t ^ 2) + 3 * x ^ 2 * t) := hc32.add hc1
  have hs32 : Summable (fun k : ℕ ↦
      baskakovWeight1D a n k ω * kantorovichCellAvg1D n k (fun t ↦ t ^ 3 - 3 * x * t ^ 2)) :=
    (hs3.sub hs2).congr fun k ↦ by
      rw [← mul_sub, ← kantorovichCellAvg1D_sub n k (hc3.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
  have hs321 : Summable (fun k : ℕ ↦ baskakovWeight1D a n k ω *
      kantorovichCellAvg1D n k (fun t ↦ (t ^ 3 - 3 * x * t ^ 2) + 3 * x ^ 2 * t)) :=
    (hs32.add hs1).congr fun k ↦ by
      rw [← mul_add, ← kantorovichCellAvg1D_add n k (hc32.intervalIntegrable _ _)
        (hc1.intervalIntegrable _ _)]
  rw [show (fun t : ℝ ↦ (t - x) ^ 3) =
      fun t ↦ ((t ^ 3 - 3 * x * t ^ 2) + 3 * x ^ 2 * t) - x ^ 3 from funext fun _ ↦ by ring,
    baskakovKantorovich1D_sub a n (fun _ ↦ hc321.intervalIntegrable _ _)
      (fun _ ↦ intervalIntegrable_const) hs321 (summable_baskakovWeight1D_const a n (x ^ 3) hω0),
    baskakovKantorovich1D_add a n (fun _ ↦ hc32.intervalIntegrable _ _)
      (fun _ ↦ hc1.intervalIntegrable _ _) hs32 hs1,
    baskakovKantorovich1D_sub a n (fun _ ↦ hc3.intervalIntegrable _ _)
      (fun _ ↦ hc2.intervalIntegrable _ _) hs3 hs2,
    baskakovKantorovich1D_smul, baskakovKantorovich1D_smul,
    baskakovKantorovich1D_cube a n hω0, baskakovKantorovich1D_sq a n hω0,
    baskakovKantorovich1D_id a n hω0, baskakovKantorovich1D_const a n (x ^ 3) hω0]
  have h1ω : 1 + ω ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp [Q₃, Q₂, Q₁, Q₀, h]; field_simp; ring

private lemma tendsto_inv_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  rw [show (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) from
    funext fun n ↦ by have : (n : ℝ) + 1 ≠ 0 := by positivity
                      field_simp; ring]
  simpa using tendsto_const_nhds.sub tendsto_inv_add_one

private lemma baskakovKantorovich1D_abs_sub_pow_odd_le {a : ℝ} (ha : 0 ≤ a)
    (n q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ |t - x| ^ (2 * q + 1)) x ≤
      Real.sqrt (centralMoment1D a n (4 * q + 2) x) := by
  have hsq : ∀ t : ℝ, (|t - x| ^ (2 * q + 1)) ^ 2 = (t - x) ^ (4 * q + 2) := fun t ↦ by
    rw [← pow_mul, show (2 * q + 1) * 2 = 2 * (2 * q + 1) by omega, pow_mul, sq_abs, ← pow_mul]
    congr 1; omega
  have hf_c : Continuous (fun t : ℝ ↦ |t - x| ^ (2 * q + 1)) :=
    (continuous_id.sub continuous_const).abs.pow _
  obtain ⟨M, _, hMb⟩ := abs_sub_pow_le_div_weight1D_aux (2 * q + 1) x
  have hsb := summable_baskakovWeight1D_kantorovichCellAvg1D_of_bound ha n (2 * q + 1)
    hf_c.continuousOn (fun _ _ ↦ by positivity) M (fun u hu ↦ by simpa [abs_pow] using hMb u hu) hx
  have hcs := baskakovKantorovich1D_mul_le_sqrt ha n hx
    (f := fun t ↦ |t - x| ^ (2 * q + 1)) (g := fun _ ↦ (1 : ℝ))
    (fun _ ↦ (hf_c.mul continuous_const).intervalIntegrable _ _)
    (fun _ ↦ (hf_c.pow 2).intervalIntegrable _ _) (fun _ ↦ intervalIntegrable_const)
    (by simpa using hsb)
    (by simp_rw [hsq]; exact summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n _ hx)
    (by simpa only [one_pow] using summable_baskakovWeight1D_const a n 1 hx)
  simp only [mul_one, one_pow, baskakovKantorovich1D_one a n hx, Real.sqrt_one] at hcs
  simpa only [hsq, ← centralMoment1D_def] using hcs

private lemma baskakovKantorovich1D_sub_even_div_weight1D_sq_le {a : ℝ} (ha : 0 ≤ a)
    (n γ m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun u ↦ ((u - x) ^ (2 * m) / weight1D γ u) ^ 2) x ≤
      2 * baskakovKantorovich1D a n (fun u ↦ (u - x) ^ (4 * m) / weight1D (2 * γ) u) x := by
  have hcl : ContinuousOn (fun u ↦ ((u - x) ^ (2 * m) / weight1D γ u) ^ 2) halfLine := by
    simp_rw [div_eq_mul_inv, inv_weight1D]; fun_prop
  have hcr : ContinuousOn (fun u ↦ 2 * ((u - x) ^ (4 * m) / weight1D (2 * γ) u)) halfLine := by
    simp_rw [div_eq_mul_inv, inv_weight1D]; fun_prop
  have hil := fun k ↦ (hcl.mono (cell_uIcc_subset_halfLine n k)).intervalIntegrable (μ := volume)
  have hir := fun k ↦ (hcr.mono (cell_uIcc_subset_halfLine n k)).intervalIntegrable (μ := volume)
  have hpt : ∀ u : ℝ, 0 ≤ u →
      ((u - x) ^ (2 * m) / weight1D γ u) ^ 2 ≤
        2 * ((u - x) ^ (4 * m) / weight1D (2 * γ) u) := fun u hu ↦ by
    have hpow : ((u - x) ^ (2 * m)) ^ 2 = (u - x) ^ (4 * m) := by rw [← pow_mul]; congr 1; omega
    rw [div_eq_mul_inv, mul_pow, hpow, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (inv_weight1D_sq_le γ hu)
      (by rw [← hpow]; exact sq_nonneg _)).trans_eq (by ring)
  have hs_r : Summable (fun k : ℕ ↦ baskakovWeight1D a n k x *
      kantorovichCellAvg1D n k (fun u ↦ 2 * ((u - x) ^ (4 * m) / weight1D (2 * γ) u))) :=
    ((summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow_div_weight1D
      a n (2 * γ) (4 * m) hx).mul_left 2).congr fun k ↦ by rw [kantorovichCellAvg1D_smul]; ring
  have hs_l := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (baskakovWeight1D_nonneg ha n k hx)
    (kantorovichCellAvg1D_nonneg n k fun _ _ ↦ sq_nonneg _)) (fun k ↦
      mul_le_mul_of_nonneg_left (kantorovichCellAvg1D_mono n k (hil k) (hir k)
        fun u hu ↦ hpt u ((cellLeft_nonneg n k).trans hu.1))
        (baskakovWeight1D_nonneg ha n k hx)) hs_r
  rw [← baskakovKantorovich1D_smul]
  exact baskakovKantorovich1D_mono ha n hx hil hir hs_l hs_r hpt

private lemma sub_pow_div_weight1D_le_bound (γ p : ℕ) (x : ℝ) :
    ∃ M ≥ 0, ∀ u ∈ halfLine, |(u - x) ^ p / weight1D γ u| ≤ M / weight1D (p + γ) u := by
  obtain ⟨M, hM, hMb⟩ := abs_sub_pow_le_div_weight1D_aux p x
  refine ⟨4 * M, by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 ≤ u := mem_halfLine.mp hu
  rw [abs_div, abs_of_pos (weight1D_pos γ hu0), div_eq_mul_inv, div_eq_mul_inv,
    inv_weight1D, inv_weight1D]
  have h1 := hMb u hu; rw [div_eq_mul_inv, inv_weight1D] at h1
  have hprod : (1 + u ^ p) * (1 + u ^ γ) ≤ 4 * (1 + u ^ (p + γ)) := by
    have := pow_le_one_add_pow hu0 (Nat.le_add_right p γ)
    have := pow_le_one_add_pow hu0 (Nat.le_add_left γ p)
    have := (pow_add u p γ).symm; nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith [pow_nonneg hu0 γ] : 0 ≤ 1 + u ^ γ)
  nlinarith [mul_le_mul_of_nonneg_left hprod hM]

private lemma remainder_deriv_bound_step {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ Γ₁ Γ₂ : ℕ} (q : ℕ)
    {R : ℝ × ℝ → ℝ} (hR : IsPolyBounded Γ₁ Γ₂ R) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {B₁ B₂ : ℝ} (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hcm1 : ∀ n : ℕ, Real.sqrt (centralMoment1D a n (4 * q + 2) x) ≤
      B₁ / (((n : ℝ) + 1) ^ q * Real.sqrt ((n : ℝ) + 1)))
    (hcm2 : ∀ n : ℕ, Real.sqrt (centralMoment1D a n (4 * q + 2) y) ≤
      B₂ / (((n : ℝ) + 1) ^ q * Real.sqrt ((n : ℝ) + 1)))
    {ε' C : ℝ} (hε' : 0 < ε') (hC_pos : 0 < C)
    (hCb : ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |R (u, v)| ≤ ε' * |u - x| ^ (2 * q + 1) + ε' * |v - y| ^ (2 * q + 1) +
        C * ((u - x) ^ (2 * q + 2) + (v - y) ^ (2 * q + 2)) / weight2D γ₁ γ₂ u v) :
    ∃ D > 0, ∀ n : ℕ,
      (n : ℝ) ^ q * |deriv (fun ω ↦ baskakovKantorovich2D a n n R ω y) x| ≤
        ((x * (1 + x))⁻¹ *
          Real.sqrt (x * (1 + x) + (a * x / (1 + x)) ^ 2 + a * x / (1 + x)) +
          a / (1 + x) ^ 2) * (ε' * (B₁ + B₂)) +
        D / Real.sqrt ((n : ℝ) + 1) := by
  have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
  let V : ℝ := x * (1 + x) + (a * x / (1 + x)) ^ 2 + a * x / (1 + x)
  let α : ℝ := (x * (1 + x))⁻¹ * Real.sqrt V; let β : ℝ := a / (1 + x) ^ 2
  have hα_nn : 0 ≤ α := by positivity
  have hβ_nn : 0 ≤ β := by positivity
  obtain ⟨D₁, hD₁_pos, hD₁⟩ :=
    baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha (2 * γ₁) (4 * q + 4) hx0
  obtain ⟨D₂, hD₂_pos, hD₂⟩ :=
    baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₁ (2 * q + 2) hx0
  obtain ⟨D₃, hD₃_pos, hD₃⟩ := baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₂ 0 hy0
  obtain ⟨D₄, hD₄_pos, hD₄⟩ := baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha (2 * γ₁) 0 hx0
  obtain ⟨D₅, hD₅_pos, hD₅⟩ := baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₁ 0 hx0
  obtain ⟨D₆, hD₆_pos, hD₆⟩ :=
    baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₂ (2 * q + 2) hy0
  let E₁ : ℝ := C * Real.sqrt (2 * D₁) * D₃ + C * Real.sqrt (2 * D₄) * D₆
  let E₂ : ℝ := C * D₂ * D₃ + C * D₅ * D₆
  have hE₁_nn : 0 ≤ E₁ := by positivity
  have hE₂_nn : 0 ≤ E₂ := by positivity
  refine ⟨α * E₁ + β * E₂ + 1, by positivity, fun n ↦ ?_⟩
  let g₁ : Fin 4 → ℝ → ℝ
    | 0 => fun u ↦ ε' * |u - x| ^ (2 * q + 1) | 1 => fun _ ↦ ε'
    | 2 => fun u ↦ C * ((u - x) ^ (2 * q + 2) / weight1D γ₁ u)
    | 3 => fun u ↦ C * (weight1D γ₁ u)⁻¹
  let g₂ : Fin 4 → ℝ → ℝ
    | 0 => fun _ ↦ 1 | 1 => fun v ↦ |v - y| ^ (2 * q + 1)
    | 2 => fun v ↦ (weight1D γ₂ v)⁻¹ | 3 => fun v ↦ (v - y) ^ (2 * q + 2) / weight1D γ₂ v
  let γg₁ : Fin 4 → ℕ
    | 0 => 2 * q + 1 | 1 => 0 | 2 => (2 * q + 2) + γ₁ | 3 => γ₁
  let γg₂ : Fin 4 → ℕ
    | 0 => 0 | 1 => 2 * q + 1 | 2 => γ₂ | 3 => (2 * q + 2) + γ₂
  have heven : ∀ t : ℝ, 0 ≤ t ^ (2 * q + 2) := fun t ↦ by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hg1_nn : ∀ i : Fin 4, ∀ u ∈ halfLine, 0 ≤ g₁ i u := fun i u hu ↦ by
    have hu0 := mem_halfLine.mp hu
    fin_cases i
    · exact mul_nonneg (le_of_lt hε') (by positivity)
    · exact le_of_lt hε'
    · exact mul_nonneg (le_of_lt hC_pos) (div_nonneg (heven _) (weight1D_nonneg γ₁ hu0))
    · exact mul_nonneg (le_of_lt hC_pos) (inv_nonneg.mpr (weight1D_nonneg γ₁ hu0))
  have hg2_nn : ∀ i : Fin 4, ∀ v ∈ halfLine, 0 ≤ g₂ i v := fun i v hv ↦ by
    have hv0 := mem_halfLine.mp hv
    fin_cases i
    · exact zero_le_one
    · positivity
    · exact inv_nonneg.mpr (weight1D_nonneg γ₂ hv0)
    · exact div_nonneg (heven _) (weight1D_nonneg γ₂ hv0)
  have hderiv := abs_deriv_baskakovKantorovich2D_fst_le_of_product_bound ha hR
    (Finset.univ : Finset (Fin 4)) g₁ g₂ γg₁ γg₂
    (fun i _ ↦ by
      fin_cases i
      · exact (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _)).continuousOn
      · exact continuousOn_const
      · simp_rw [g₁, div_eq_mul_inv, inv_weight1D]; fun_prop
      · simp_rw [g₁, inv_weight1D]; fun_prop)
    (fun i _ ↦ by
      fin_cases i
      · exact continuousOn_const
      · exact ((continuous_id.sub continuous_const).abs.pow _).continuousOn
      · simp_rw [g₂, inv_weight1D]; fun_prop
      · simp_rw [g₂, div_eq_mul_inv, inv_weight1D]; fun_prop)
    (fun i _ ↦ hg1_nn i) (fun i _ ↦ hg2_nn i)
    (fun i _ ↦ by
      fin_cases i
      · obtain ⟨M, hM, hb⟩ := abs_sub_pow_le_div_weight1D_aux (2 * q + 1) x
        exact ⟨ε' * M, by positivity, fun u hu ↦
          (mul_le_mul_of_nonneg_left (by simpa [abs_pow] using hb u hu)
            (le_of_lt hε')).trans_eq (by ring)⟩
      · exact ⟨ε', le_of_lt hε', fun _ _ ↦ by rw [div_eq_mul_inv, inv_weight1D, pow_zero]; linarith⟩
      · obtain ⟨M, hM, hb⟩ := sub_pow_div_weight1D_le_bound γ₁ (2 * q + 2) x
        exact ⟨C * M, by positivity, fun u hu ↦
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb u hu))
            (le_of_lt hC_pos)).trans_eq (by ring)⟩
      · exact ⟨C, le_of_lt hC_pos, fun _ _ ↦ by rw [div_eq_mul_inv]⟩)
    (fun i _ ↦ by
      fin_cases i
      · exact ⟨1, zero_le_one, fun _ _ ↦ by rw [div_eq_mul_inv, inv_weight1D, pow_zero]; norm_num⟩
      · obtain ⟨M, hM, hb⟩ := abs_sub_pow_le_div_weight1D_aux (2 * q + 1) y
        exact ⟨M, hM, fun v hv ↦ by simpa [abs_pow] using hb v hv⟩
      · exact ⟨1, zero_le_one, fun _ _ ↦ by rw [one_div]⟩
      · obtain ⟨M, hM, hb⟩ := sub_pow_div_weight1D_le_bound γ₂ (2 * q + 2) y
        exact ⟨M, hM, fun v hv ↦ (le_abs_self _).trans (hb v hv)⟩)
    (fun p hp ↦ by
      have h1 := hCb hp
      simp only [Fin.sum_univ_four, g₁, g₂, mul_one, weight2D_def, div_eq_mul_inv, mul_inv] at h1 ⊢
      linarith)
    n n hx hy0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let s : ℝ := Real.sqrt ((n : ℝ) + 1); let p : ℝ := ((n : ℝ) + 1) ^ q
  have hsq_pos : 0 < s := Real.sqrt_pos.mpr hn1_pos
  have hsq_ge1 : (1 : ℝ) ≤ s :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hp_pos : 0 < p := by positivity
  have hs_sq : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (le_of_lt hn1_pos)
  have hS_le : (x * (1 + x))⁻¹ *
      Real.sqrt (∑' k₁ : ℕ, baskakovWeight1D a n k₁ x * ((k₁ : ℝ) - (n : ℝ) * x) ^ 2) ≤ α * s := by
    have hsq := Real.sqrt_le_sqrt (tsum_baskakovWeight1D_mul_sub_sq_le ha n hx0)
    rw [Real.sqrt_mul (le_of_lt hn1_pos)] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [α, V, s]; ring)
  have hg1_0_sq : Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ 0 u) ^ 2) x) ≤
      ε' * B₁ / (p * s) := by
    rw [show (fun u : ℝ ↦ (g₁ 0 u) ^ 2) = fun u ↦ ε' ^ 2 * (u - x) ^ (4 * q + 2) from
        funext fun u ↦ by
          dsimp [g₁]; rw [mul_pow, ← pow_mul, show (2 * q + 1) * 2 = 2 * (2 * q + 1) by omega,
            pow_mul, sq_abs, ← pow_mul]; congr 2; omega,
      baskakovKantorovich1D_smul, Real.sqrt_mul (sq_nonneg ε'), Real.sqrt_sq (le_of_lt hε'),
      ← centralMoment1D_def]
    exact (mul_le_mul_of_nonneg_left (hcm1 n) (le_of_lt hε')).trans_eq (by ring)
  have hg1_0 : baskakovKantorovich1D a n (g₁ 0) x ≤ ε' * B₁ / (p * s) := by
    change baskakovKantorovich1D a n (fun u ↦ ε' * |u - x| ^ (2 * q + 1)) x ≤ _
    rw [baskakovKantorovich1D_smul]
    exact (mul_le_mul_of_nonneg_left
      ((baskakovKantorovich1D_abs_sub_pow_odd_le ha n q hx0).trans (hcm1 n))
      (le_of_lt hε')).trans_eq (by ring)
  have hg2_0 : baskakovKantorovich1D a n (g₂ 0) y = 1 := baskakovKantorovich1D_one a n hy0
  have hg1_1_sq : Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ 1 u) ^ 2) x) = ε' := by
    change Real.sqrt (baskakovKantorovich1D a n (fun _ ↦ ε' ^ 2) x) = ε'
    rw [baskakovKantorovich1D_const a n (ε' ^ 2) hx0, Real.sqrt_sq (le_of_lt hε')]
  have hg1_1 : baskakovKantorovich1D a n (g₁ 1) x = ε' := baskakovKantorovich1D_const a n ε' hx0
  have hg2_1 : baskakovKantorovich1D a n (g₂ 1) y ≤ B₂ / (p * s) :=
    (baskakovKantorovich1D_abs_sub_pow_odd_le ha n q hy0).trans (hcm2 n)
  have hg1_2_sq : Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ 2 u) ^ 2) x) ≤
      C * Real.sqrt (2 * D₁) / (p * ((n : ℝ) + 1)) := by
    rw [show (fun u : ℝ ↦ (g₁ 2 u) ^ 2) =
        fun u ↦ C ^ 2 * ((u - x) ^ (2 * (q + 1)) / weight1D γ₁ u) ^ 2 from
        funext fun u ↦ by dsimp [g₁]; rw [mul_pow, show 2 * q + 2 = 2 * (q + 1) by omega],
      baskakovKantorovich1D_smul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (le_of_lt hC_pos)]
    have h2 : baskakovKantorovich1D a n (fun u ↦ (u - x) ^ (4 * (q + 1)) / weight1D (2 * γ₁) u) x ≤
        D₁ / (p * ((n : ℝ) + 1)) ^ 2 := by
      have h := (le_abs_self _).trans (hD₁ n)
      rw [show (4 * q + 4 + 1) / 2 = 2 * q + 2 by omega] at h
      refine (by simpa only [show 4 * (q + 1) = 4 * q + 4 by omega] using h : _ ≤ _).trans_eq ?_
      dsimp [p]; congr 1; rw [mul_pow, ← pow_mul, show q * 2 = 2 * q by omega, ← pow_add]
    have h3 := Real.sqrt_le_sqrt
      ((baskakovKantorovich1D_sub_even_div_weight1D_sq_le ha n γ₁ (q + 1) hx0).trans
        (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    rw [show 2 * (D₁ / (p * ((n : ℝ) + 1)) ^ 2) = (2 * D₁) / (p * ((n : ℝ) + 1)) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at h3
    exact (mul_le_mul_of_nonneg_left h3 (le_of_lt hC_pos)).trans_eq (by ring)
  have hg1_2 : baskakovKantorovich1D a n (g₁ 2) x ≤ C * D₂ / (p * ((n : ℝ) + 1)) := by
    change baskakovKantorovich1D a n (fun u ↦ C * ((u - x) ^ (2 * q + 2) / weight1D γ₁ u)) x ≤ _
    rw [baskakovKantorovich1D_smul]
    have h := (le_abs_self _).trans (hD₂ n)
    rw [show (2 * q + 2 + 1) / 2 = q + 1 by omega, pow_succ] at h
    exact (mul_le_mul_of_nonneg_left h (le_of_lt hC_pos)).trans_eq (by ring)
  have hg2_2 : baskakovKantorovich1D a n (g₂ 2) y ≤ D₃ := by
    simpa [g₂, pow_zero, one_div] using (le_abs_self _).trans (hD₃ n)
  have hg1_3_sq : Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ 3 u) ^ 2) x) ≤
      C * Real.sqrt (2 * D₄) := by
    rw [show (fun u : ℝ ↦ (g₁ 3 u) ^ 2) = fun u ↦ C ^ 2 * ((u - x) ^ (2 * 0) / weight1D γ₁ u) ^ 2
        from funext fun u ↦ by dsimp [g₁]; rw [mul_pow]; simp [one_div],
      baskakovKantorovich1D_smul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (le_of_lt hC_pos)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((baskakovKantorovich1D_sub_even_div_weight1D_sq_le ha n γ₁ 0 hx0).trans
        (mul_le_mul_of_nonneg_left (by simpa using (le_abs_self _).trans (hD₄ n)) (by norm_num))))
      (le_of_lt hC_pos)
  have hg1_3 : baskakovKantorovich1D a n (g₁ 3) x ≤ C * D₅ := by
    change baskakovKantorovich1D a n (fun u ↦ C * (weight1D γ₁ u)⁻¹) x ≤ _
    rw [baskakovKantorovich1D_smul]
    simpa [pow_zero, one_div] using mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD₅ n))
      (le_of_lt hC_pos)
  have hg2_3 : baskakovKantorovich1D a n (g₂ 3) y ≤ D₆ / (p * ((n : ℝ) + 1)) := by
    have h := (le_abs_self _).trans (hD₆ n)
    rwa [show (2 * q + 2 + 1) / 2 = q + 1 by omega, pow_succ] at h
  have hK2_nn : ∀ i : Fin 4, 0 ≤ baskakovKantorovich1D a n (g₂ i) y := fun i ↦
    baskakovKantorovich1D_nonneg ha n hy0 fun v hv ↦ hg2_nn i v (mem_halfLine.mpr hv)
  have hK1_nn : ∀ i : Fin 4, 0 ≤ baskakovKantorovich1D a n (g₁ i) x := fun i ↦
    baskakovKantorovich1D_nonneg ha n hx0 fun u hu ↦ hg1_nn i u (mem_halfLine.mpr hu)
  have hsum1 :
      (∑ i : Fin 4, Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ i u) ^ 2) x) *
        baskakovKantorovich1D a n (g₂ i) y) ≤
      ε' * (B₁ + B₂) / (p * s) + E₁ / (p * ((n : ℝ) + 1)) := by
    simp only [Fin.sum_univ_four, hg2_0, mul_one, hg1_1_sq]
    have ht1 := mul_le_mul_of_nonneg_left hg2_1 (le_of_lt hε')
    have ht2 := mul_le_mul hg1_2_sq hg2_2 (hK2_nn 2) (by positivity)
    have ht3 := mul_le_mul hg1_3_sq hg2_3 (hK2_nn 3) (by positivity)
    have : ε' * (B₁ + B₂) / (p * s) + E₁ / (p * ((n : ℝ) + 1)) =
        ε' * B₁ / (p * s) + ε' * (B₂ / (p * s)) +
          C * Real.sqrt (2 * D₁) / (p * ((n : ℝ) + 1)) * D₃ +
          C * Real.sqrt (2 * D₄) * (D₆ / (p * ((n : ℝ) + 1))) := by dsimp [E₁]; ring
    linarith
  have hsum2 :
      (∑ i : Fin 4, baskakovKantorovich1D a n (g₁ i) x * baskakovKantorovich1D a n (g₂ i) y) ≤
      ε' * (B₁ + B₂) / (p * s) + E₂ / (p * ((n : ℝ) + 1)) := by
    simp only [Fin.sum_univ_four, hg2_0, mul_one, hg1_1]
    have ht1 := mul_le_mul_of_nonneg_left hg2_1 (le_of_lt hε')
    have ht2 := mul_le_mul hg1_2 hg2_2 (hK2_nn 2) (by positivity)
    have ht3 := mul_le_mul hg1_3 hg2_3 (hK2_nn 3) (by positivity)
    have : ε' * (B₁ + B₂) / (p * s) + E₂ / (p * ((n : ℝ) + 1)) =
        ε' * B₁ / (p * s) + ε' * (B₂ / (p * s)) +
          C * D₂ / (p * ((n : ℝ) + 1)) * D₃ + C * D₅ * (D₆ / (p * ((n : ℝ) + 1))) := by
      dsimp [E₂]; ring
    linarith
  have hnq_le : (n : ℝ) ^ q ≤ p := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) q
  have hp0 : p ≠ 0 := ne_of_gt hp_pos
  have hs0 : s ≠ 0 := ne_of_gt hsq_pos
  have hpart1 :
      (n : ℝ) ^ q * ((x * (1 + x))⁻¹ *
        Real.sqrt (∑' k₁ : ℕ, baskakovWeight1D a n k₁ x * ((k₁ : ℝ) - (n : ℝ) * x) ^ 2) *
        (∑ i : Fin 4, Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ i u) ^ 2) x) *
          baskakovKantorovich1D a n (g₂ i) y)) ≤ α * (ε' * (B₁ + B₂)) + α * E₁ / s := by
    have hnn : 0 ≤ ∑ i : Fin 4,
        Real.sqrt (baskakovKantorovich1D a n (fun u ↦ (g₁ i u) ^ 2) x) *
          baskakovKantorovich1D a n (g₂ i) y :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hK2_nn i)
    exact (mul_le_mul hnq_le (mul_le_mul hS_le hsum1 hnn (by positivity))
      (mul_nonneg (by positivity) hnn) (by positivity)).trans_eq (by rw [← hs_sq]; field_simp)
  have hpart2 :
      (n : ℝ) ^ q * (β * (∑ i : Fin 4, baskakovKantorovich1D a n (g₁ i) x *
        baskakovKantorovich1D a n (g₂ i) y)) ≤ β * (ε' * (B₁ + B₂)) + β * E₂ / s := by
    have hnn : 0 ≤ ∑ i : Fin 4,
        baskakovKantorovich1D a n (g₁ i) x * baskakovKantorovich1D a n (g₂ i) y :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK1_nn i) (hK2_nn i)
    have h1 := (mul_le_mul hnq_le (mul_le_mul_of_nonneg_left hsum2 hβ_nn)
      (mul_nonneg hβ_nn hnn) (by positivity)).trans_eq (by
        rw [← hs_sq]; field_simp :
        p * (β * (ε' * (B₁ + B₂) / (p * s) + E₂ / (p * ((n : ℝ) + 1)))) =
          β * (ε' * (B₁ + B₂) / s) + β * (E₂ / s / s))
    have := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hsq_ge1 :
      ε' * (B₁ + B₂) / s ≤ ε' * (B₁ + B₂)) hβ_nn
    have := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hsq_ge1 :
      E₂ / s / s ≤ E₂ / s) hβ_nn
    have : β * (E₂ / s) = β * E₂ / s := by ring
    linarith
  have hmul_deriv := mul_le_mul_of_nonneg_left hderiv (pow_nonneg (Nat.cast_nonneg n) q)
  rw [mul_add] at hmul_deriv
  have hD_le : (α * E₁ + β * E₂) / s ≤ (α * E₁ + β * E₂ + 1) / s :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_pos)
  have : (α * (ε' * (B₁ + B₂)) + α * E₁ / s) + (β * (ε' * (B₁ + B₂)) + β * E₂ / s) =
      (α + β) * (ε' * (B₁ + B₂)) + (α * E₁ + β * E₂) / s := by ring
  linarith

private lemma tendsto_pow_mul_deriv_remainder_zero {a : ℝ} (ha : 0 ≤ a)
    {γ₁ γ₂ Γ₁ Γ₂ : ℕ} (q : ℕ) {R : ℝ × ℝ → ℝ} (hR : IsPolyBounded Γ₁ Γ₂ R)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hrem : ∀ {ε' : ℝ}, 0 < ε' → ∃ C > 0, ∀ {u v : ℝ}, (u, v) ∈ quadrantI →
      |R (u, v)| ≤
        ε' * |u - x| ^ (2 * q + 1) + ε' * |v - y| ^ (2 * q + 1) +
          C * ((u - x) ^ (2 * q + 2) + (v - y) ^ (2 * q + 2)) / weight2D γ₁ γ₂ u v) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ q * deriv (fun ω ↦ baskakovKantorovich2D a n n R ω y) x)
      atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM⟩ := centralMoment1D_abs_le_order ha (4 * q + 2)
  have hcm : ∀ {z : ℝ}, 0 ≤ z → ∀ n : ℕ, Real.sqrt (centralMoment1D a n (4 * q + 2) z) ≤
      Real.sqrt (M * (1 + z) ^ (4 * q + 2)) / (((n : ℝ) + 1) ^ q * Real.sqrt ((n : ℝ) + 1)) := by
    intro z hz n
    have h1 := (le_abs_self _).trans (hM n hz)
    rw [show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div (by positivity),
      show Real.sqrt (((n : ℝ) + 1) ^ (2 * q + 1)) = ((n : ℝ) + 1) ^ q * Real.sqrt ((n : ℝ) + 1) by
        rw [pow_succ, pow_mul, Real.sqrt_mul (by positivity),
          show (((n : ℝ) + 1) ^ 2) ^ q = (((n : ℝ) + 1) ^ q) ^ 2 by
            rw [← pow_mul, ← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]] at h2
    exact h2
  let B₁ : ℝ := Real.sqrt (M * (1 + x) ^ (4 * q + 2))
  let B₂ : ℝ := Real.sqrt (M * (1 + y) ^ (4 * q + 2))
  let C₀ : ℝ := (x * (1 + x))⁻¹ *
    Real.sqrt (x * (1 + x) + (a * x / (1 + x)) ^ 2 + a * x / (1 + x)) + a / (1 + x) ^ 2
  let K₀ : ℝ := C₀ * (B₁ + B₂) + 1
  have hK₀_pos : 0 < K₀ := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε' : ℝ := ε / (2 * K₀)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨C, hC_pos, hCb⟩ := hrem hε'
  obtain ⟨D, hD_pos, hD⟩ := remainder_deriv_bound_step ha q hR hx hy
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hcm (le_of_lt hx)) (hcm (le_of_lt hy))
    hε' hC_pos hCb
  refine ⟨Nat.ceil ((2 * D / ε) ^ 2), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) q)]
  have h1_lt : C₀ * (ε' * (B₁ + B₂)) < ε / 2 := by
    have hm := mul_lt_mul_of_pos_left (show C₀ * (B₁ + B₂) < K₀ by dsimp [K₀]; linarith) hε'
    have : ε' * K₀ = ε / 2 := by dsimp [ε']; field_simp
    linarith
  have h2_lt : D / Real.sqrt ((n : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hN : (2 * D / ε) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hsqrt_lt : 2 * D / ε < Real.sqrt ((n : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * D / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [(div_lt_iff₀ hε).mp hsqrt_lt]
  linarith [hD n]

/-! ### Theorem 6: Simultaneous Approximation -/

private lemma isPolyBounded_taylorRemainder1 {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC1 γ₁ γ₂ f) (x y : ℝ) :
    IsPolyBounded (max γ₁ 1) (max γ₂ 1) (taylorRemainder1 f x y) := by
  have h1x : IsPolyBounded (max γ₁ 1) (max γ₂ 1) (fun p ↦ partialDerivX f (x, y) * (p.1 - x)) :=
    isPolyBounded_smul _ (isPolyBounded_mono (le_max_right _ _) (Nat.zero_le _)
      (by simpa only [pow_one] using isPolyBounded_sub_pow_fst 1 x))
  have h1y : IsPolyBounded (max γ₁ 1) (max γ₂ 1) (fun p ↦ partialDerivY f (x, y) * (p.2 - y)) :=
    isPolyBounded_smul _ (isPolyBounded_mono (Nat.zero_le _) (le_max_right _ _)
      (by simpa only [pow_one] using isPolyBounded_sub_pow_snd 1 y))
  rw [show taylorRemainder1 f x y = fun p ↦
      f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y))
    from funext fun p ↦ taylorRemainder1_def f x y p]
  exact isPolyBounded_sub (isPolyBounded_mono (le_max_left _ _) (le_max_left _ _)
    hf.toIsWeightedContinuous.isPolyBounded)
    (isPolyBounded_add (isPolyBounded_add (isPolyBounded_const _ _ _) h1x) h1y)

/-- Simultaneous approximation of the first-order partial derivative with respect to the first
variable: for $f \in C_{\gamma_1,\gamma_2}^1(I)$ and $(x, y) \in (0, \infty)^2$,
$\lim_{n \to \infty} \left.\frac{\partial}{\partial \omega}
K_{n,n}^a(f; \omega, y)\right|_{\omega=x} = \frac{\partial f}{\partial x}(x, y)$. -/
theorem tendsto_deriv_baskakovKantorovich2D_fst {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedC1 γ₁ γ₂ f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ deriv (fun ω ↦ baskakovKantorovich2D a n n f ω y) x) atTop
      (𝓝 (partialDerivX f (x, y))) := by
  have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
  let Γ₁ : ℕ := max γ₁ 1; let Γ₂ : ℕ := max γ₂ 1
  have hpb_x : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ p.1 - x) :=
    isPolyBounded_mono (le_max_right _ _) (Nat.zero_le _)
      (by simpa only [pow_one] using isPolyBounded_sub_pow_fst 1 x)
  have hpb_y : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ p.2 - y) :=
    isPolyBounded_mono (Nat.zero_le _) (le_max_right _ _)
      (by simpa only [pow_one] using isPolyBounded_sub_pow_snd 1 y)
  have hpb_R : IsPolyBounded Γ₁ Γ₂ (taylorRemainder1 f x y) := isPolyBounded_taylorRemainder1 hf x y
  have hdecomp : ∀ n : ℕ,
      deriv (fun ω ↦ baskakovKantorovich2D a n n f ω y) x =
        (((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)) * partialDerivX f (x, y) +
          deriv (fun ω ↦ baskakovKantorovich2D a n n (taylorRemainder1 f x y) ω y) x := fun n ↦ by
    have hfx := isPolyBounded_smul (partialDerivX f (x, y)) hpb_x
    have hfy := isPolyBounded_smul (partialDerivY f (x, y)) hpb_y
    have hpb_L := isPolyBounded_add (isPolyBounded_const Γ₁ Γ₂ (f (x, y)))
      (isPolyBounded_add hfx hfy)
    conv_lhs => rw [show f = fun p ↦ ((fun _ ↦ f (x, y)) p +
        (partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y))) +
        taylorRemainder1 f x y p from funext fun p ↦ by rw [taylorRemainder1_def]; ring]
    rw [deriv_baskakovKantorovich2D_fst_add ha hpb_L hpb_R n n hx hy0,
      deriv_baskakovKantorovich2D_fst_add ha (isPolyBounded_const _ _ _) (isPolyBounded_add hfx hfy)
        n n hx hy0,
      deriv_baskakovKantorovich2D_fst_add ha hfx hfy n n hx hy0,
      deriv_baskakovKantorovich2D_fst_smul ha _ hpb_x n n hx hy0,
      deriv_baskakovKantorovich2D_fst_smul ha _ hpb_y n n hx hy0]
    have hd0 : deriv (fun ω ↦ baskakovKantorovich2D a n n (fun _ ↦ f (x, y)) ω y) x = 0 := by
      rw [(Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
        exact baskakovKantorovich2D_const a n n (f (x, y)) (le_of_lt hω) hy0)), deriv_const]
    have hdx : deriv (fun ω ↦ baskakovKantorovich2D a n n (fun p ↦ p.1 - x) ω y) x =
        ((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1) := by
      rw [show (fun ω ↦ baskakovKantorovich2D a n n (fun p ↦ p.1 - x) ω y) =
        fun ω ↦ baskakovKantorovich1D a n (fun t ↦ t - x) ω from
        funext fun ω ↦ baskakovKantorovich2D_fst a n n (fun t ↦ t - x) ω hy0]
      exact (hasDerivAt_baskakovKantorovich1D_sub_one ha n hx).deriv
    have hdy : deriv (fun ω ↦ baskakovKantorovich2D a n n (fun p ↦ p.2 - y) ω y) x = 0 := by
      rw [(Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
        exact baskakovKantorovich2D_snd a n n (fun t ↦ t - y) (le_of_lt hω) y)), deriv_const]
    rw [hd0, hdx, hdy]; ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    rw [show (fun n : ℕ ↦ ((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)) =
      fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) + (a / (1 + x) ^ 2) * (1 / ((n : ℝ) + 1)) from
      funext fun n ↦ by ring]
    simpa using tendsto_nat_div_add_one.add (tendsto_inv_add_one.const_mul (a / (1 + x) ^ 2))
  have hrem_lim : Tendsto
      (fun n : ℕ ↦ deriv (fun ω ↦ baskakovKantorovich2D a n n (taylorRemainder1 f x y) ω y) x)
      atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      tendsto_pow_mul_deriv_remainder_zero ha (γ₁ := γ₁) (γ₂ := γ₂) 0 hpb_R hx hy
        (fun {ε'} hε' ↦ by
          obtain ⟨C, hC, hb⟩ :=
            abs_taylorRemainder1_le_add_abs hf (mem_quadrantI.mpr ⟨hx0, hy0⟩) hε'
          exact ⟨C, hC, fun huv ↦ by simpa using hb huv⟩)
  simpa using (h1.mul_const (partialDerivX f (x, y))).add hrem_lim

/-- Simultaneous approximation of the first-order partial derivative with respect to the second
variable: for $f \in C_{\gamma_1,\gamma_2}^1(I)$ and $(x, y) \in (0, \infty)^2$,
$\lim_{n \to \infty} \left.\frac{\partial}{\partial \nu}
K_{n,n}^a(f; x, \nu)\right|_{\nu=y} = \frac{\partial f}{\partial y}(x, y)$. -/
theorem tendsto_deriv_baskakovKantorovich2D_snd {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedC1 γ₁ γ₂ f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ deriv (fun ν ↦ baskakovKantorovich2D a n n f x ν) y) atTop
      (𝓝 (partialDerivY f (x, y))) := by
  have hswap := tendsto_deriv_baskakovKantorovich2D_fst ha hf.swap hy hx
  rw [partialDerivX_swap_fn] at hswap
  exact hswap.congr fun n ↦
    (deriv_baskakovKantorovich2D_snd_eq_fst_swap ha
      hf.toIsWeightedContinuous.isPolyBounded n n (le_of_lt hx) hy).symm

/-! ### Theorem 7: Voronovskaja-Type Theorem for First-Order Partial Derivatives -/

private lemma fin10_sum {α : Type*} [AddCommMonoid α] (F : Fin 10 → α) :
    (∑ i : Fin 10, F i) =
      F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 + (F 6 + (F 7 + (F 8 + F 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private lemma deriv_baskakovKantorovich2D_fst_mul_split (a : ℝ) (n : ℕ)
    {f₁ f₂ : ℝ → ℝ} {d x : ℝ} (y : ℝ)
    (hd : HasDerivAt (fun ω ↦ baskakovKantorovich1D a n f₁ ω) d x) :
    deriv (fun ω ↦ baskakovKantorovich2D a n n (fun p ↦ f₁ p.1 * f₂ p.2) ω y) x =
      d * baskakovKantorovich1D a n f₂ y := by
  rw [show (fun ω ↦ baskakovKantorovich2D a n n (fun p ↦ f₁ p.1 * f₂ p.2) ω y) =
    fun ω ↦ baskakovKantorovich1D a n f₁ ω * baskakovKantorovich1D a n f₂ y from
    funext fun ω ↦ baskakovKantorovich2D_mul_split a n n f₁ f₂ ω y]
  exact (hd.mul_const _).deriv

private lemma isPolyBounded_finset_sum {γ₁ γ₂ : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → ℝ × ℝ → ℝ) (hg : ∀ i ∈ s, IsPolyBounded γ₁ γ₂ (g i)) :
    IsPolyBounded γ₁ γ₂ (fun p ↦ ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyBounded_const γ₁ γ₂ 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact isPolyBounded_add (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma deriv_baskakovKantorovich2D_fst_finset_sum {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {ι : Type*} (s : Finset ι) (g : ι → ℝ × ℝ → ℝ)
    (hg : ∀ i ∈ s, IsPolyBounded γ₁ γ₂ (g i))
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ (fun p ↦ ∑ i ∈ s, g i p) ω y) x =
      ∑ i ∈ s, deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ (g i) ω y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with ω hω
      exact baskakovKantorovich2D_const a n₁ n₂ 0 (le_of_lt hω) hy)), deriv_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hgs : ∀ j ∈ s, IsPolyBounded γ₁ γ₂ (g j) := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [deriv_baskakovKantorovich2D_fst_add ha (hg i (Finset.mem_insert_self i s))
      (isPolyBounded_finset_sum s g hgs) n₁ n₂ hx hy, ih hgs]

/-- Voronovskaja-type asymptotic theorem for the first-order partial derivative of
$K_{n,n}^a(f; \omega, y)$ with respect to the first variable on $C_{\gamma_1,\gamma_2}^3(I)$. -/
theorem tendsto_voronovskaja_deriv_baskakovKantorovich2D_fst {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedC3 γ₁ γ₂ f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        (deriv (fun ω ↦ baskakovKantorovich2D a n n f ω y) x - partialDerivX f (x, y)))
      atTop
      (𝓝 ((-1 + a / (1 + x) ^ 2) * partialDerivX f (x, y) +
        (1 + a * x / (1 + x)) * partialDerivXX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivXY f (x, y) +
        (y / 2) * (1 + y) * partialDerivXYY f (x, y) +
        (x / 2) * (1 + x) * partialDerivXXX f (x, y))) := by
  have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
  let Γ₁ : ℕ := max γ₁ 3; let Γ₂ : ℕ := max γ₂ 3
  let coeff : Fin 10 → ℝ
    | 0 => f (x, y) | 1 => partialDerivX f (x, y) | 2 => partialDerivY f (x, y)
    | 3 => 1 / 2 * partialDerivXX f (x, y) | 4 => partialDerivXY f (x, y)
    | 5 => 1 / 2 * partialDerivYY f (x, y) | 6 => 1 / 6 * partialDerivXXX f (x, y)
    | 7 => 1 / 2 * partialDerivXXY f (x, y) | 8 => 1 / 2 * partialDerivXYY f (x, y)
    | 9 => 1 / 6 * partialDerivYYY f (x, y)
  let degX : Fin 10 → ℕ
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 3 | 7 => 2 | 8 => 1 | 9 => 0
  let degY : Fin 10 → ℕ
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3
  let term : Fin 10 → ℝ × ℝ → ℝ := fun i p ↦
    coeff i * ((p.1 - x) ^ degX i * (p.2 - y) ^ degY i)
  have hpb_mono : ∀ i : Fin 10,
      IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.1 - x) ^ degX i * (p.2 - y) ^ degY i) := fun i ↦
    isPolyBounded_mono (le_trans (by fin_cases i <;> decide) (le_max_right _ _))
      (le_trans (by fin_cases i <;> decide) (le_max_right _ _))
      (isPolyBounded_sub_pow_mul_sub_pow (degX i) (degY i) x y)
  have hpb_term : ∀ i : Fin 10, IsPolyBounded Γ₁ Γ₂ (term i) := fun i ↦
    isPolyBounded_smul (coeff i) (hpb_mono i)
  have hpb_P : IsPolyBounded Γ₁ Γ₂ (fun p ↦ ∑ i : Fin 10, term i p) :=
    isPolyBounded_finset_sum Finset.univ term fun i _ ↦ hpb_term i
  have hf_eq : f = fun p ↦ (∑ i : Fin 10, term i p) + taylorRemainder3 f x y p := by
    ext p; rw [fin10_sum]; dsimp only [term, coeff, degX, degY]; rw [taylorRemainder3_def]; ring
  have hpb_R : IsPolyBounded Γ₁ Γ₂ (taylorRemainder3 f x y) := by
    rw [show taylorRemainder3 f x y = fun p ↦ f p - ∑ i : Fin 10, term i p from
      funext fun p ↦ by have := congrFun hf_eq p; linarith]
    exact isPolyBounded_sub (isPolyBounded_mono (le_max_left _ _) (le_max_left _ _)
      hf.toIsWeightedContinuous.isPolyBounded) hpb_P
  obtain ⟨c₀, hA₂⟩ := exists_hasDerivAt_baskakovKantorovich1D_sub_two ha hx
  obtain ⟨d₁, d₀, hA₃⟩ := exists_hasDerivAt_baskakovKantorovich1D_sub_three ha hx
  let A₁ : ℕ → ℝ := fun n ↦ ((n : ℝ) + a / (1 + x) ^ 2) / ((n : ℝ) + 1)
  let A₂ : ℕ → ℝ := fun n ↦ ((n : ℝ) * (2 * (1 + a * x / (1 + x))) + c₀) / ((n : ℝ) + 1) ^ 2
  let A₃ : ℕ → ℝ := fun n ↦
    ((n : ℝ) ^ 2 * (3 * x * (1 + x)) + (n : ℝ) * d₁ + d₀) / ((n : ℝ) + 1) ^ 3
  have hdecomp : ∀ n : ℕ,
      (n : ℝ) * (deriv (fun ω ↦ baskakovKantorovich2D a n n f ω y) x - partialDerivX f (x, y)) =
        ((n : ℝ) * (A₁ n - 1)) * partialDerivX f (x, y) +
        ((n : ℝ) * (1 / 2) * A₂ n) * partialDerivXX f (x, y) +
        ((n : ℝ) * A₁ n * centralMoment1D a n 1 y) * partialDerivXY f (x, y) +
        ((n : ℝ) * (1 / 2) * A₁ n * centralMoment1D a n 2 y) * partialDerivXYY f (x, y) +
        ((n : ℝ) * (1 / 6) * A₃ n) * partialDerivXXX f (x, y) +
        ((n : ℝ) * (1 / 2) * A₂ n * centralMoment1D a n 1 y) * partialDerivXXY f (x, y) +
        (n : ℝ) * deriv (fun ω ↦ baskakovKantorovich2D a n n (taylorRemainder3 f x y) ω y) x := by
    intro n
    have hd0 : HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 0) ω) 0 x := by
      simpa only [pow_zero] using hasDerivAt_baskakovKantorovich1D_one a n hx
    have hd1 : HasDerivAt (fun ω ↦ baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 1) ω)
        (A₁ n) x := by simpa only [pow_one] using hasDerivAt_baskakovKantorovich1D_sub_one ha n hx
    have hK_deriv : deriv (fun ω ↦ baskakovKantorovich2D a n n f ω y) x =
        (∑ i : Fin 10, coeff i *
          deriv (fun ω ↦ baskakovKantorovich2D a n n
            (fun p ↦ (p.1 - x) ^ degX i * (p.2 - y) ^ degY i) ω y) x) +
        deriv (fun ω ↦ baskakovKantorovich2D a n n (taylorRemainder3 f x y) ω y) x := by
      conv_lhs => rw [hf_eq]
      rw [deriv_baskakovKantorovich2D_fst_add ha hpb_P hpb_R n n hx hy0,
        deriv_baskakovKantorovich2D_fst_finset_sum ha Finset.univ term
          (fun i _ ↦ hpb_term i) n n hx hy0]
      exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦
        deriv_baskakovKantorovich2D_fst_smul ha (coeff i) (hpb_mono i) n n hx hy0)
    rw [hK_deriv, fin10_sum]; dsimp only [coeff, degX, degY]
    rw [deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 0) y hd0,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 0) y hd1,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 1) y hd0,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 0) y (hA₂ n),
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 1) y hd1,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 2) y hd0,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 0) y (hA₃ n),
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 1) y (hA₂ n),
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 2) y hd1,
      deriv_baskakovKantorovich2D_fst_mul_split a n (f₂ := fun v ↦ (v - y) ^ 3) y hd0]
    simp only [zero_mul, mul_zero, ← centralMoment1D_def, centralMoment1D_zero a n hy0, mul_one]
    ring
  simp_rw [hdecomp]
  have hA₁_lim : Tendsto A₁ atTop (𝓝 1) := by
    rw [show A₁ = fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) +
      (a / (1 + x) ^ 2) * (1 / ((n : ℝ) + 1)) from funext fun n ↦ by dsimp [A₁]; ring]
    simpa using tendsto_nat_div_add_one.add (tendsto_inv_add_one.const_mul _)
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (A₁ n - 1)) * partialDerivX f (x, y)) atTop
      (𝓝 ((-1 + a / (1 + x) ^ 2) * partialDerivX f (x, y))) := by
    rw [show (fun n : ℕ ↦ ((n : ℝ) * (A₁ n - 1)) * partialDerivX f (x, y)) =
      fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (-1 + a / (1 + x) ^ 2) * partialDerivX f (x, y) from
      funext fun n ↦ by dsimp [A₁]; have : (n : ℝ) + 1 ≠ 0 := by positivity
                        field_simp; ring]
    simpa using (tendsto_nat_div_add_one.mul_const _).mul_const _
  have hA₂_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * A₂ n) atTop
      (𝓝 (1 + a * x / (1 + x))) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * A₂ n) = fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (1 + a * x / (1 + x)) +
          (((n : ℝ) / ((n : ℝ) + 1)) * (c₀ / 2)) * (1 / ((n : ℝ) + 1)) from
      funext fun n ↦ by dsimp [A₂]; have : (n : ℝ) + 1 ≠ 0 := by positivity
                        field_simp]
    simpa using ((tendsto_nat_div_add_one.pow 2).mul_const _).add
      ((tendsto_nat_div_add_one.mul_const _).mul tendsto_inv_add_one)
  have hu1_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * centralMoment1D a n 1 y) atTop
      (𝓝 (-y + a * y / (1 + y) + 1 / 2)) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) * centralMoment1D a n 1 y) =
      fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (-y + a * y / (1 + y) + 1 / 2) from
      funext fun n ↦ by rw [centralMoment1D_one a n hy0]; ring]
    simpa using tendsto_nat_div_add_one.mul_const _
  have hu1_zero : Tendsto (fun n : ℕ ↦ centralMoment1D a n 1 y) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ centralMoment1D a n 1 y) =
      fun n : ℕ ↦ (-y + a * y / (1 + y) + 1 / 2) * (1 / ((n : ℝ) + 1)) from
      funext fun n ↦ by rw [centralMoment1D_one a n hy0]; ring]
    simpa using tendsto_inv_add_one.const_mul _
  have h3 : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * A₁ n * centralMoment1D a n 1 y) * partialDerivXY f (x, y)) atTop
      (𝓝 ((-y + a * y / (1 + y) + 1 / 2) * partialDerivXY f (x, y))) := by
    simpa [mul_assoc, mul_left_comm] using (hA₁_lim.mul hu1_lim).mul_const (partialDerivXY f (x, y))
  have hu2_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * centralMoment1D a n 2 y) atTop
      (𝓝 ((y / 2) * (1 + y))) := by
    let cy : ℝ := -2 * y + a ^ 2 * y ^ 2 / (1 + y) ^ 2 + 2 * a * y * ((1 - y) / (1 + y)) + 1 / 3
    rw [show (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * centralMoment1D a n 2 y) = fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + 1)) * ((y / 2) * (1 + y)) +
          (((n : ℝ) / ((n : ℝ) + 1)) * (cy / 2)) * (1 / ((n : ℝ) + 1)) from
      funext fun n ↦ by
        rw [centralMoment1D_two a n hy0]; have : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp [cy]; field_simp; ring]
    simpa using (tendsto_nat_div_add_one.mul_const _).add
      ((tendsto_nat_div_add_one.mul_const _).mul tendsto_inv_add_one)
  have h4 : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (1 / 2) * A₁ n * centralMoment1D a n 2 y) * partialDerivXYY f (x, y))
      atTop (𝓝 ((y / 2) * (1 + y) * partialDerivXYY f (x, y))) := by
    rw [show (fun n : ℕ ↦
        ((n : ℝ) * (1 / 2) * A₁ n * centralMoment1D a n 2 y) * partialDerivXYY f (x, y)) =
      fun n : ℕ ↦ (A₁ n * ((n : ℝ) * (1 / 2) * centralMoment1D a n 2 y)) *
        partialDerivXYY f (x, y) from funext fun n ↦ by ring]
    simpa using (hA₁_lim.mul hu2_lim).mul_const _
  have h5 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (1 / 6) * A₃ n) * partialDerivXXX f (x, y)) atTop
      (𝓝 ((x / 2) * (1 + x) * partialDerivXXX f (x, y))) := by
    have hA₃_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 6) * A₃ n) atTop
        (𝓝 ((x / 2) * (1 + x))) := by
      rw [show (fun n : ℕ ↦ (n : ℝ) * (1 / 6) * A₃ n) = fun n : ℕ ↦
          ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * ((x / 2) * (1 + x)) +
            (((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (d₁ / 6)) * (1 / ((n : ℝ) + 1)) +
            (((n : ℝ) / ((n : ℝ) + 1)) * (d₀ / 6)) * ((1 / ((n : ℝ) + 1)) ^ 2) from
        funext fun n ↦ by dsimp [A₃]; have : (n : ℝ) + 1 ≠ 0 := by positivity
                          field_simp; ring]
      simpa using (((tendsto_nat_div_add_one.pow 3).mul_const _).add
        (((tendsto_nat_div_add_one.pow 2).mul_const _).mul tendsto_inv_add_one)).add
        ((tendsto_nat_div_add_one.mul_const _).mul (tendsto_inv_add_one.pow 2))
    exact hA₃_lim.mul_const _
  have h6 : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (1 / 2) * A₂ n * centralMoment1D a n 1 y) * partialDerivXXY f (x, y))
      atTop (𝓝 0) := by simpa using (hA₂_lim.mul hu1_zero).mul_const _
  have h7 : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      deriv (fun ω ↦ baskakovKantorovich2D a n n (taylorRemainder3 f x y) ω y) x) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_mul_deriv_remainder_zero ha (γ₁ := γ₁) (γ₂ := γ₂) 1 hpb_R hx hy
        (fun {ε'} hε' ↦ by
          obtain ⟨C, hC, hb⟩ := abs_taylorRemainder3_le hf (mem_quadrantI.mpr ⟨hx0, hy0⟩) hε'
          exact ⟨C, hC, fun huv ↦ by simpa only [mul_add] using hb huv⟩)
  simpa using (((((h1.add (hA₂_lim.mul_const _)).add h3).add h4).add h5).add h6).add h7

/-- Voronovskaja-type asymptotic theorem for the first-order partial derivative of
$K_{n,n}^a(f; x, \nu)$ with respect to the second variable on $C_{\gamma_1,\gamma_2}^3(I)$. -/
theorem tendsto_voronovskaja_deriv_baskakovKantorovich2D_snd {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedC3 γ₁ γ₂ f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        (deriv (fun ν ↦ baskakovKantorovich2D a n n f x ν) y - partialDerivY f (x, y)))
      atTop
      (𝓝 ((-1 + a / (1 + y) ^ 2) * partialDerivY f (x, y) +
        (1 + a * y / (1 + y)) * partialDerivYY f (x, y) +
        (-x + a * x / (1 + x) + 1 / 2) * partialDerivXY f (x, y) +
        (x / 2) * (1 + x) * partialDerivXXY f (x, y) +
        (y / 2) * (1 + y) * partialDerivYYY f (x, y))) := by
  have hyx : (y, x) ∈ quadrantI := mem_quadrantI.mpr ⟨le_of_lt hy, le_of_lt hx⟩
  have hswap := tendsto_voronovskaja_deriv_baskakovKantorovich2D_fst ha hf.swap hy hx
  rw [partialDerivX_swap_fn, partialDerivXX_swap_fn, partialDerivXY_swap_eq hf.toIsWeightedC2 hyx,
    partialDerivXYY_swap_eq hf hyx, partialDerivXXX_swap_fn] at hswap
  refine hswap.congr fun n ↦ ?_
  rw [deriv_baskakovKantorovich2D_snd_eq_fst_swap ha
    hf.toIsWeightedContinuous.isPolyBounded n n (le_of_lt hx) hy]

end Papers.arxiv_1505_06071

end
