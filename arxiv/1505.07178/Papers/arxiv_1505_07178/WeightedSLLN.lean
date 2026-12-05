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

public import Papers.arxiv_1505_07178.WeightedTail

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.BorelCantelli

/-!
# Weighted Strong Law for `L^{1/δ}` Errors (`arXiv:1505.07178v1`)

Almost-sure weighted strong law of large numbers for triangular arrays `a_{ni}` satisfying
`|a_{ni}| = O(n^{-δ})` and `∑_{i < n} a_{ni}^2 ≤ n^{-δ}` when `0 < δ < 1` and the i.i.d.
centered errors satisfy `E |X_0|^{1/δ} < ∞`, used in proving Theorem A (Zhao, 2002) of `main.tex`
(`arXiv:1505.07178v1`).

## Main declarations

- `Papers.arxiv_1505_07178.weighted_slln_of_rpow_integrable`: for `0 < δ < 1` and i.i.d.
  mean-zero `{X_i}` with `E |X_0|^{1/δ} < ∞`, `∑_{i < n} a_{ni} X_i → 0` a.s. whenever
  `max_{i < n} |a_{ni}| = O(n^{-δ})` and `∑_{i < n} a_{ni}^2 ≤ n^{-δ}`.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Theorem A (`0 < δ < 1` regime, Zhao 2002).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_1505_07178

section WeightedSLLNSubOne

private lemma nat_ge_max_three_pos_log {N₀ n : ℕ} (hn : max N₀ 3 ≤ n) :
    N₀ ≤ n ∧ 3 ≤ n ∧ (0 : ℝ) < n ∧ 0 < Real.log (n : ℝ) := by
  have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  exact ⟨hnN, hn3, by linarith, Real.log_pos (by linarith)⟩

private lemma ae_eventually_centered_truncation_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ C ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) (hε : 0 < ε)
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P)
    (a : ℕ → ℕ → ℝ) (N₀ : ℕ)
    (ha_max : ∀ n ≥ N₀, ∀ i < n, |a n i| ≤ C * (n : ℝ) ^ (-δ))
    (ha_sq : ∀ n ≥ N₀, ∑ i ∈ Finset.range n, a n i ^ 2 ≤ (n : ℝ) ^ (-δ)) :
    let K : ℝ := max 1 (64 * C / ε)
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, a n i *
        (truncSym (levelThreshold K δ n) (X i ω) -
          ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)| ≤ ε / 4 := by
  intro K
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_bnd : 64 * C / ε ≤ K := le_max_right _ _
  have hK0 : 0 < K := by positivity
  set r : ℝ := 1 / δ
  have hr1 : 1 < r := one_lt_one_div hδ0 hδ1
  let α : ℝ := min δ (1 - δ)
  have hα : 0 < α := lt_min hδ0 (sub_pos.mpr hδ1)
  have hX0_meas : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  obtain ⟨M₂, hM₂_nn, hvar_bound⟩ : ∃ M₂ ≥ 0, ∀ n ≥ 3,
      ∫ ω, truncSym (levelThreshold K δ n) (X 0 ω) ^ 2 ∂P ≤
        M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1)) := by
    rcases le_or_gt 2 r with hr2 | hr2
    · have hint2 := integrable_sq_of_rpow_integrable hr2 hX0_meas hint
      refine ⟨max (∫ ω, X 0 ω ^ 2 ∂P) 0, le_max_right _ _, fun n hn3 ↦ ?_⟩
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have h1_le : 1 ≤ (n : ℝ) ^ (max 0 (2 * δ - 1)) :=
        Real.one_le_rpow (by linarith) (le_max_left _ _)
      have ht_int : Integrable (fun ω ↦ truncSym (levelThreshold K δ n) (X 0 ω) ^ 2) P :=
        Integrable.of_bound
          (((measurable_truncSym _).comp_aemeasurable hX0_meas).pow_const 2).aestronglyMeasurable
          ((levelThreshold K δ n) ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_truncSym_le _ _ (levelThreshold_pos hK0 n).le) 2)
      calc ∫ ω, truncSym (levelThreshold K δ n) (X 0 ω) ^ 2 ∂P
          ≤ ∫ ω, X 0 ω ^ 2 ∂P := integral_mono ht_int hint2 fun ω ↦ truncSym_sq_le_sq _ _
        _ ≤ max (∫ ω, X 0 ω ^ 2 ∂P) 0 := le_max_left _ _
        _ ≤ max (∫ ω, X 0 ω ^ 2 ∂P) 0 * (n : ℝ) ^ (max 0 (2 * δ - 1)) :=
          le_mul_of_one_le_right (le_max_right _ _) h1_le
    · refine ⟨∫ ω, |X 0 ω| ^ r ∂P, integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r,
        fun n hn3 ↦ ?_⟩
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hn_pos : (0 : ℝ) < n := by linarith
      set t : ℝ := levelThreshold K δ n
      have ht_nn : 0 ≤ t := (levelThreshold_pos hK0 n).le
      have ht_le : t ≤ (n : ℝ) ^ δ := levelThreshold_le_rpow hK1 hn3
      have ht_pow : t ^ (2 - r) ≤ (n : ℝ) ^ (2 * δ - 1) := by
        have h2r : 0 ≤ 2 - r := by linarith
        calc t ^ (2 - r) ≤ ((n : ℝ) ^ δ) ^ (2 - r) := Real.rpow_le_rpow ht_nn ht_le h2r
          _ = (n : ℝ) ^ (δ * (2 - r)) := (Real.rpow_mul hn_pos.le _ _).symm
          _ = (n : ℝ) ^ (2 * δ - 1) := by
              rw [show δ * (2 - r) = 2 * δ - 1 by simp [r]; field_simp [hδ0.ne']]
      have hpow_le : (n : ℝ) ^ (2 * δ - 1) ≤ (n : ℝ) ^ (max 0 (2 * δ - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      have ht_int : Integrable (fun ω ↦ truncSym t (X 0 ω) ^ 2) P :=
        Integrable.of_bound
          (((measurable_truncSym _).comp_aemeasurable hX0_meas).pow_const 2).aestronglyMeasurable
          (t ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncSym_le _ _ ht_nn) 2)
      calc ∫ ω, truncSym t (X 0 ω) ^ 2 ∂P
          ≤ ∫ ω, t ^ (2 - r) * |X 0 ω| ^ r ∂P :=
            integral_mono ht_int (hint.const_mul _) fun ω ↦
              truncSym_sq_le_of_lt_two hr2 ht_nn _
        _ = t ^ (2 - r) * ∫ ω, |X 0 ω| ^ r ∂P := integral_const_mul _ _
        _ ≤ (n : ℝ) ^ (max 0 (2 * δ - 1)) * ∫ ω, |X 0 ω| ^ r ∂P :=
            mul_le_mul_of_nonneg_right (ht_pow.trans hpow_le)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
        _ = (∫ ω, |X 0 ω| ^ r ∂P) * (n : ℝ) ^ (max 0 (2 * δ - 1)) := mul_comm _ _
  have hvar_small : ∀ᶠ n : ℕ in atTop,
      2 * (M₂ * (n : ℝ) ^ (-α)) ≤ ε ^ 2 / (64 * Real.log (n : ℝ)) := by
    have hlog :=
      (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hα).comp_tendsto tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ 128 * M₂ * Real.log (n : ℝ) / (n : ℝ) ^ α)
        atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_div_assoc] using
        hlog.tendsto_div_nhds_zero.const_mul (128 * M₂)
    filter_upwards [Filter.eventually_ge_atTop 3,
        hlim.eventually (Iio_mem_nhds (mul_pos hε hε))] with n hn3 hlt
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hle : 128 * M₂ * Real.log (n : ℝ) / (n : ℝ) ^ α ≤ ε * ε := (Set.mem_Iio.mp hlt).le
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)] at hle
    rw [le_div_iff₀ (by positivity : 0 < 64 * Real.log (n : ℝ)), Real.rpow_neg hn_pos.le]
    calc 2 * (M₂ * ((n : ℝ) ^ α)⁻¹) * (64 * Real.log (n : ℝ))
        = (128 * M₂ * Real.log (n : ℝ)) * ((n : ℝ) ^ α)⁻¹ := by ring
      _ ≤ (ε * ε * (n : ℝ) ^ α) * ((n : ℝ) ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε ^ 2 := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos α).ne', mul_one, sq]
  have hstep : ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε / 4 < |∑ i ∈ Finset.range n, a n i *
        (truncSym (levelThreshold K δ n) (X i ω) -
          ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)|} ≤
      2 * (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 3), hvar_small] with n hn hvs
    obtain ⟨hnN, hn3, hn_pos, hlog_pos⟩ := nat_ge_max_three_pos_log hn
    set t : ℝ := levelThreshold K δ n
    have ht_pos : 0 < t := levelThreshold_pos hK0 n
    have ht_eq : t = (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) :=
      levelThreshold_eq_of_two_le K δ (by omega)
    set ctr : ℕ → Ω → ℝ := fun i ω ↦
      truncSym t (X i ω) - ∫ y, truncSym t (X 0 y) ∂P
    have htr_meas : Measurable (truncSym t) := measurable_truncSym t
    have hctr_meas : ∀ i, AEMeasurable (ctr i) P := fun i ↦
      (htr_meas.comp_aemeasurable (hid i).aemeasurable_fst).sub aemeasurable_const
    have htr_int : ∀ i, Integrable (fun ω ↦ truncSym t (X i ω)) P := fun i ↦
      Integrable.of_bound
        (htr_meas.comp_aemeasurable (hid i).aemeasurable_fst).aestronglyMeasurable
        t (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_truncSym_le t (X i ω) ht_pos.le)
    have htr_id : ∀ i, IdentDistrib (fun ω ↦ truncSym t (X i ω))
        (fun ω ↦ truncSym t (X 0 ω)) P P := fun i ↦ (hid i).comp htr_meas
    have hctr_mean : ∀ i, ∫ ω, ctr i ω ∂P = 0 := fun i ↦ by
      simp only [ctr]
      rw [integral_sub (htr_int i) (integrable_const _), (htr_id i).integral_eq,
        integral_const, probReal_univ, one_smul, sub_self]
    let W : ℕ → Ω → ℝ := fun i ω ↦ (if i < n then a n i else 0) * ctr i ω
    have hW_sum : ∀ ω, ∑ i ∈ Finset.range n, W i ω =
        ∑ i ∈ Finset.range n, a n i * ctr i ω := fun ω ↦
      Finset.sum_congr rfl fun i hi ↦ by simp [W, Finset.mem_range.mp hi]
    have hW_indep : iIndepFun W P :=
      hindep.comp (fun i x ↦ (if i < n then a n i else 0) *
        (truncSym t x - ∫ y, truncSym t (X 0 y) ∂P))
        fun i ↦ measurable_const.mul (htr_meas.sub measurable_const)
    have hW_meas : ∀ i, AEMeasurable (W i) P := fun i ↦ aemeasurable_const.mul (hctr_meas i)
    have hW_mean : ∀ i, ∫ ω, W i ω ∂P = 0 := fun i ↦ by
      simp only [W, integral_const_mul, hctr_mean i, mul_zero]
    set b_n : ℝ := 2 * C / (K * Real.log (n : ℝ))
    have hb_pos : 0 < b_n := by positivity
    have hctr_bnd : ∀ i ω, |ctr i ω| ≤ 2 * t := fun i ω ↦ by
      have h1 : |truncSym t (X i ω)| ≤ t := abs_truncSym_le t _ ht_pos.le
      have h2 : |∫ y, truncSym t (X 0 y) ∂P| ≤ t := by
        calc |∫ y, truncSym t (X 0 y) ∂P|
            ≤ ∫ y, |truncSym t (X 0 y)| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _y, t ∂P := integral_mono (htr_int 0).abs (integrable_const t) fun y ↦
              abs_truncSym_le t _ ht_pos.le
          _ = t := by simp
      exact (abs_sub _ _).trans (by linarith)
    have hW_bnd : ∀ i, ∀ᵐ ω ∂P, |W i ω| ≤ b_n := fun i ↦ Eventually.of_forall fun ω ↦ by
      by_cases hi : i < n
      · calc |W i ω| = |a n i| * |ctr i ω| := by simp [W, hi, abs_mul]
          _ ≤ (C * (n : ℝ) ^ (-δ)) * (2 * t) :=
              mul_le_mul (ha_max n hnN i hi) (hctr_bnd i ω) (abs_nonneg _) (by positivity)
          _ = 2 * C / (K * Real.log (n : ℝ)) := by
              rw [ht_eq, Real.rpow_neg hn_pos.le]
              field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos δ).ne']
      · have hW0 : |W i ω| = 0 := by simp [W, hi]
        rw [hW0]
        exact hb_pos.le
    have hvar_each : ∀ i, ∫ ω, ctr i ω ^ 2 ∂P ≤ M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1)) := fun i ↦ by
      have hctr_id : IdentDistrib (ctr i) (ctr 0) P P :=
        (hid i).comp (htr_meas.sub measurable_const)
      have hL2 : MemLp (fun ω ↦ truncSym t (X 0 ω)) 2 P :=
        MemLp.of_bound (htr_int 0).aestronglyMeasurable t
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_truncSym_le t _ ht_pos.le)
      have hsq_exp : ∫ ω, ctr 0 ω ^ 2 ∂P ≤ ∫ ω, truncSym t (X 0 ω) ^ 2 ∂P := by
        have h1 : (fun ω ↦ ctr 0 ω ^ 2) =
            fun ω ↦ (truncSym t (X 0 ω) ^ 2 -
              (2 * ∫ y, truncSym t (X 0 y) ∂P) * truncSym t (X 0 ω)) +
              (∫ y, truncSym t (X 0 y) ∂P) ^ 2 := by
          ext ω; simp [ctr]; ring
        have hint_sub : Integrable (fun ω ↦ truncSym t (X 0 ω) ^ 2 -
            (2 * ∫ y, truncSym t (X 0 y) ∂P) * truncSym t (X 0 ω)) P :=
          hL2.integrable_sq.sub ((htr_int 0).const_mul _)
        have hsub_int : ∫ ω, truncSym t (X 0 ω) ^ 2 -
              (2 * ∫ y, truncSym t (X 0 y) ∂P) * truncSym t (X 0 ω) ∂P =
            ∫ ω, truncSym t (X 0 ω) ^ 2 ∂P -
              ∫ ω, (2 * ∫ y, truncSym t (X 0 y) ∂P) * truncSym t (X 0 ω) ∂P :=
          integral_sub hL2.integrable_sq ((htr_int 0).const_mul _)
        have hexp : ∫ ω, ctr 0 ω ^ 2 ∂P =
            ∫ ω, truncSym t (X 0 ω) ^ 2 ∂P - (∫ y, truncSym t (X 0 y) ∂P) ^ 2 := by
          rw [h1, integral_add hint_sub (integrable_const _), hsub_int, integral_const_mul,
            integral_const, probReal_univ, one_smul]
          ring
        linarith [sq_nonneg (∫ y, truncSym t (X 0 y) ∂P)]
      have hsq_id : ∫ ω, ctr i ω ^ 2 ∂P = ∫ ω, ctr 0 ω ^ 2 ∂P :=
        (hctr_id.comp (measurable_id.pow_const 2)).integral_eq
      rw [hsq_id]
      exact hsq_exp.trans (hvar_bound n hn3)
    have hW_sq : ∑ i ∈ Finset.range n, ∫ ω, W i ω ^ 2 ∂P ≤ M₂ * (n : ℝ) ^ (-α) := by
      have hexp_eq : max 0 (2 * δ - 1) - δ = -α := by
        simp only [α]
        rcases le_total (1 / 2 : ℝ) δ with h2 | h2
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      have hW_each : ∀ i ∈ Finset.range n,
          ∫ ω, W i ω ^ 2 ∂P ≤ a n i ^ 2 * (M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1))) := fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        have heq : (fun ω ↦ W i ω ^ 2) = fun ω ↦ a n i ^ 2 * ctr i ω ^ 2 := by
          ext ω; simp [W, hi', mul_pow]
        rw [heq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hvar_each i) (sq_nonneg _)
      calc ∑ i ∈ Finset.range n, ∫ ω, W i ω ^ 2 ∂P
          ≤ ∑ i ∈ Finset.range n, a n i ^ 2 * (M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1))) :=
            Finset.sum_le_sum hW_each
        _ = (∑ i ∈ Finset.range n, a n i ^ 2) * (M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1))) := by
            rw [← Finset.sum_mul]
        _ ≤ (n : ℝ) ^ (-δ) * (M₂ * (n : ℝ) ^ (max 0 (2 * δ - 1))) := by
            gcongr; exact ha_sq n hnN
        _ = M₂ * (n : ℝ) ^ (-α) := by
            rw [← hexp_eq, mul_left_comm, ← Real.rpow_add hn_pos, add_comm (-δ), ← sub_eq_add_neg]
    have hben := bennett_abs_sum_gt_le_of_sum_sq_le hW_indep hb_pos hW_meas hW_mean
      hW_bnd (by positivity : 0 < ε / 4) hW_sq
    simp only [hW_sum] at hben
    refine hben.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hb_term : 2 * b_n * (ε / 4) ≤ ε ^ 2 / (64 * Real.log (n : ℝ)) := by
      have h1 : 2 * b_n * (ε / 4) = C * ε / (K * Real.log (n : ℝ)) := by
        simp only [b_n]; ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      calc C * ε * (64 * Real.log (n : ℝ)) = (64 * C / ε) * ε ^ 2 * Real.log (n : ℝ) := by
            field_simp [hε.ne']
        _ ≤ K * ε ^ 2 * Real.log (n : ℝ) := by gcongr
        _ = ε ^ 2 * (K * Real.log (n : ℝ)) := by ring
    have hden_le : 2 * b_n * (ε / 4) + 2 * (M₂ * (n : ℝ) ^ (-α)) ≤
        ε ^ 2 / (32 * Real.log (n : ℝ)) := by
      have hadd := add_le_add hb_term hvs
      have hsum : ε ^ 2 / (64 * Real.log (n : ℝ)) + ε ^ 2 / (64 * Real.log (n : ℝ)) =
          ε ^ 2 / (32 * Real.log (n : ℝ)) := by
        field_simp [hlog_pos.ne']
        ring
      exact hadd.trans_eq hsum
    have hden_pos : 0 < 2 * b_n * (ε / 4) + 2 * (M₂ * (n : ℝ) ^ (-α)) := by positivity
    have hexp_arg : -(ε / 4) ^ 2 / (2 * b_n * (ε / 4) + 2 * (M₂ * (n : ℝ) ^ (-α))) ≤
        -(2 * Real.log (n : ℝ)) := by
      have h1 : (ε / 4) ^ 2 / (ε ^ 2 / (32 * Real.log (n : ℝ))) = 2 * Real.log (n : ℝ) := by
        field_simp [hε.ne']; ring
      rw [neg_div, neg_le_neg_iff, ← h1]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    calc Real.exp (-(ε / 4) ^ 2 / (2 * b_n * (ε / 4) + 2 * (M₂ * (n : ℝ) ^ (-α))))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
      _ = (n : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos,
            show Real.log (n : ℝ) * (-2 : ℝ) = -(2 * Real.log (n : ℝ)) by ring]
  have hsumm : Summable (fun n : ℕ ↦ P.real {ω | ε / 4 < |∑ i ∈ Finset.range n, a n i *
      (truncSym (levelThreshold K δ n) (X i ω) -
        ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)|}) :=
    ((Real.summable_nat_rpow.mpr
      (by norm_num : (-2 : ℝ) < -1)).mul_left 2).of_norm_bounded_eventually
      (Nat.cofinite_eq_atTop ▸ hstep.mono fun n hn ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hn)
  have htop : (∑' n : ℕ, P {ω | ε / 4 < |∑ i ∈ Finset.range n, a n i *
      (truncSym (levelThreshold K δ n) (X i ω) -
        ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)|}) ≠ ⊤ := by
    rw [show (fun n : ℕ ↦ P {ω | ε / 4 < |∑ i ∈ Finset.range n, a n i *
          (truncSym (levelThreshold K δ n) (X i ω) -
            ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)|}) =
        fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | ε / 4 < |∑ i ∈ Finset.range n, a n i *
          (truncSym (levelThreshold K δ n) (X i ω) -
            ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P)|}) from
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem htop
  exact hbc.mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn

private lemma eventually_truncation_bias_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ K ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hε : 0 < ε)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    (a : ℕ → ℕ → ℝ) (N₀ : ℕ)
    (ha_sq : ∀ n ≥ N₀, ∑ i ∈ Finset.range n, a n i ^ 2 ≤ (n : ℝ) ^ (-δ)) :
    ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, a n i * ∫ y, truncSym (levelThreshold K δ n) (X 0 y) ∂P| ≤
        ε / 4 := by
  set r : ℝ := 1 / δ
  have hr1 : 1 < r := one_lt_one_div hδ0 hδ1
  have hX0_meas : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hint0 : Integrable (X 0) P := integrable_of_rpow_integrable hr1.le hX0_meas hint
  set M_r : ℝ := ∫ ω, |X 0 ω| ^ r ∂P
  have hhalf_pos : (0 : ℝ) < (1 - δ) / 2 := by linarith
  have hlittle := (isLittleO_log_rpow_rpow_atTop (r - 1) hhalf_pos).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      M_r * K ^ (r - 1) * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ ((1 - δ) / 2)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      hlittle.tendsto_div_nhds_zero.const_mul (M_r * K ^ (r - 1))
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 3),
      hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))] with n hn hlt
  obtain ⟨hnN, hn3, hn_pos, hlog_pos⟩ := nat_ge_max_three_pos_log hn
  set t : ℝ := levelThreshold K δ n
  have ht_pos : 0 < t := levelThreshold_pos hK n
  have ht_eq : t = (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) :=
    levelThreshold_eq_of_two_le K δ (by omega)
  have hsum_abs : ∑ i ∈ Finset.range n, |a n i| ≤ (n : ℝ) ^ ((1 - δ) / 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n) (fun _ ↦ (1 : ℝ))
      (fun i ↦ |a n i|)
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
      sq_abs] at hcs
    have hsq_le : √(∑ i ∈ Finset.range n, a n i ^ 2) ≤ (n : ℝ) ^ (-δ / 2) := by
      calc √(∑ i ∈ Finset.range n, a n i ^ 2)
          ≤ √((n : ℝ) ^ (-δ)) := Real.sqrt_le_sqrt (ha_sq n hnN)
        _ = ((n : ℝ) ^ (-δ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ (-δ / 2) := by rw [← Real.rpow_mul hn_pos.le]; ring_nf
    calc ∑ i ∈ Finset.range n, |a n i|
        ≤ √(n : ℝ) * √(∑ i ∈ Finset.range n, a n i ^ 2) := hcs
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-δ / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
      _ = (n : ℝ) ^ ((1 - δ) / 2) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  have htr_int : Integrable (fun ω ↦ truncSym t (X 0 ω)) P :=
    Integrable.of_bound
      ((measurable_truncSym t).comp_aemeasurable hX0_meas).aestronglyMeasurable t
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_truncSym_le t _ ht_pos.le)
  have hmean_eq : ∫ y, truncSym t (X 0 y) ∂P = -∫ y, (X 0 y - truncSym t (X 0 y)) ∂P := by
    rw [integral_sub hint0 htr_int, hmean, zero_sub, neg_neg]
  have hmean_le : |∫ y, truncSym t (X 0 y) ∂P| ≤ M_r / t ^ (r - 1) := by
    rw [hmean_eq, abs_neg]
    calc |∫ y, (X 0 y - truncSym t (X 0 y)) ∂P|
        ≤ ∫ y, |X 0 y - truncSym t (X 0 y)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ y, |X 0 y| ^ r / t ^ (r - 1) ∂P :=
          integral_mono (hint0.sub htr_int).abs (hint.div_const _) fun y ↦
            tail_bound_of_rpow hr1 ht_pos (X 0 y)
      _ = M_r / t ^ (r - 1) := integral_div _ _
  have hcomb : (n : ℝ) ^ ((1 - δ) / 2) * (M_r / t ^ (r - 1)) =
      M_r * K ^ (r - 1) * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ ((1 - δ) / 2)) := by
    have htr1 : t ^ (r - 1) = (n : ℝ) ^ (1 - δ) / (K * Real.log (n : ℝ)) ^ (r - 1) := by
      rw [ht_eq, Real.div_rpow (Real.rpow_nonneg hn_pos.le δ) (by positivity),
        ← Real.rpow_mul hn_pos.le]
      have hdr : δ * (r - 1) = 1 - δ := by
        dsimp only [r]
        field_simp [hδ0.ne']
      rw [hdr]
    have hpow_div : (n : ℝ) ^ ((1 - δ) / 2) / (n : ℝ) ^ (1 - δ) =
        ((n : ℝ) ^ ((1 - δ) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
        show (1 - δ) / 2 + -(1 - δ) = -((1 - δ) / 2) by ring, Real.rpow_neg hn_pos.le]
    rw [htr1, Real.mul_rpow hK.le hlog_pos.le]
    calc (n : ℝ) ^ ((1 - δ) / 2) * (M_r / ((n : ℝ) ^ (1 - δ) / (K ^ (r - 1) *
          (Real.log (n : ℝ)) ^ (r - 1))))
        = (n : ℝ) ^ ((1 - δ) / 2) *
            (M_r * (K ^ (r - 1) * (Real.log (n : ℝ)) ^ (r - 1)) / (n : ℝ) ^ (1 - δ)) := by
            rw [div_div_eq_mul_div]
      _ = ((n : ℝ) ^ ((1 - δ) / 2) / (n : ℝ) ^ (1 - δ)) *
            (M_r * K ^ (r - 1) * (Real.log (n : ℝ)) ^ (r - 1)) := by ring
      _ = ((n : ℝ) ^ ((1 - δ) / 2))⁻¹ *
            (M_r * K ^ (r - 1) * (Real.log (n : ℝ)) ^ (r - 1)) := by rw [hpow_div]
      _ = _ := by ring
  calc |∑ i ∈ Finset.range n, a n i * ∫ y, truncSym t (X 0 y) ∂P|
      ≤ ∑ i ∈ Finset.range n, |a n i * ∫ y, truncSym t (X 0 y) ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ Finset.range n, |a n i|) * |∫ y, truncSym t (X 0 y) ∂P| := by
        simp_rw [abs_mul, Finset.sum_mul]
    _ ≤ (n : ℝ) ^ ((1 - δ) / 2) * (M_r / t ^ (r - 1)) :=
        mul_le_mul hsum_abs hmean_le (abs_nonneg _) (by positivity)
    _ = M_r * K ^ (r - 1) * ((Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ ((1 - δ) / 2)) := hcomb
    _ ≤ ε / 4 := (Set.mem_Iio.mp hlt).le

/-- **Weighted strong law for `L^{1/δ}` errors (`0 < δ < 1`)**: if `{X_n}_{n ≥ 0}` are i.i.d.
mean-zero random variables with `E |X_0|^{1/δ} < ∞`, and `{a_{ni}}` satisfies
`max_{i < n} |a_{ni}| ≤ C n^{-δ}` and `∑_{i < n} a_{ni}^2 ≤ n^{-δ}` for large `n`, then
`∑_{i < n} a_{ni} X_i → 0` almost surely as `n → ∞`. -/
theorem weighted_slln_of_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    (a : ℕ → ℕ → ℝ)
    (ha_max : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i < n, |a n i| ≤ C * (n : ℝ) ^ (-δ))
    (ha_sq : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∑ i ∈ Finset.range n, a n i ^ 2 ≤ (n : ℝ) ^ (-δ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a n i * X i ω) atTop (𝓝 0) := by
  rcases ha_max with ⟨C, hC, N₁, ha_max_b⟩
  rcases ha_sq with ⟨N₂, ha_sq_b⟩
  let N₀ : ℕ := max N₁ N₂
  have ha_max' : ∀ n ≥ N₀, ∀ i < n, |a n i| ≤ C * (n : ℝ) ^ (-δ) := fun n hn i hi ↦
    ha_max_b n ((le_max_left _ _).trans hn) i hi
  have ha_sq' : ∀ n ≥ N₀, ∑ i ∈ Finset.range n, a n i ^ 2 ≤ (n : ℝ) ^ (-δ) := fun n hn ↦
    ha_sq_b n ((le_max_right _ _).trans hn)
  let A : ℕ := Nat.ceil (1 / δ) + 2
  let k₀ : ℕ := Nat.ceil (2 / (1 - δ)) + 1
  have hε_ae : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, a n i * X i ω| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set K : ℝ := max 1 (64 * C / ε)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK0 : 0 < K := by positivity
    set η : ℝ := ε / (8 * max 1 (C * (k₀ : ℝ)))
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ ε / 8 := div_le_div_of_nonneg_left hε.le (by positivity)
      (by nlinarith [le_max_left (1 : ℝ) (C * (k₀ : ℝ))])
    have hη_k0 : (k₀ : ℝ) * C * η ≤ ε / 8 := by
      have hmax : C * (k₀ : ℝ) ≤ max 1 (C * (k₀ : ℝ)) := le_max_right _ _
      calc (k₀ : ℝ) * C * η = (C * (k₀ : ℝ)) * (ε / (8 * max 1 (C * (k₀ : ℝ)))) := by ring
        _ ≤ max 1 (C * (k₀ : ℝ)) * (ε / (8 * max 1 (C * (k₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_right hmax (by positivity)
        _ = ε / 8 := by
            have hne : max (1 : ℝ) (C * (k₀ : ℝ)) ≠ 0 := by positivity
            field_simp [hne]
    have hctr_ae := ae_eventually_centered_truncation_weighted_sum_le hδ0 hδ1 hC hε hindep hid
      hint a N₀ ha_max' ha_sq'
    have htail_ae := ae_eventually_abs_le_mul_rpow hδ0 hη_pos hid hint
    have hsmall_ae := ae_eventually_exceedance_count_le hδ0 hδ1 hK1 hindep hid hint
    have hlarge_ae := ae_eventually_large_weight_exceedance_lt hδ0 hδ1 hK0 hindep hid hint
      a ⟨N₀, ha_sq'⟩
    have hbias_ev := eventually_truncation_bias_weighted_sum_le hδ0 hδ1 hK0 hε hid hint hmean
      a N₀ ha_sq'
    filter_upwards [hctr_ae, htail_ae, hsmall_ae, hlarge_ae] with
      ω hω_ctr hω_tail hω_small hω_large
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hω_tail
    have hfin_tend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ) * ∑ i ∈ Finset.range I₀, |X i ω|)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
      simpa using (h0.const_mul C).mul_const (∑ i ∈ Finset.range I₀, |X i ω|)
    have hfin_ev : ∀ᶠ n : ℕ in atTop,
        C * (n : ℝ) ^ (-δ) * ∑ i ∈ Finset.range I₀, |X i ω| ≤ ε / 8 :=
      (hfin_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε / 8))).mono fun _ h ↦
        (Set.mem_Iio.mp h).le
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 3), hω_ctr, hω_small, hω_large,
      hbias_ev, hfin_ev] with n hn hctr hsmall hlarge hbias hfin
    obtain ⟨hnN, _, hn_pos, hlog_pos⟩ := nat_ge_max_three_pos_log hn
    set t : ℝ := levelThreshold K δ n
    have hsplit : ∑ i ∈ Finset.range n, a n i * X i ω =
        ∑ i ∈ Finset.range n, a n i * (truncSym t (X i ω) - ∫ y, truncSym t (X 0 y) ∂P) +
        ∑ i ∈ Finset.range n, a n i * ∫ y, truncSym t (X 0 y) ∂P +
        ∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have htail_eq : ∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω)) =
        ∑ i ∈ (Finset.range n).filter (fun i ↦ t < |X i ω|), a n i * X i ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : |X i ω| ≤ t
      · rw [truncSym_eq_self h1, sub_self, mul_zero, ite_eq_right_iff.mpr fun h2 ↦
          absurd h1 (not_le.mpr h2)]
      · have h2 : t < |X i ω| := not_le.mp h1
        rw [truncSym_eq_zero h2, sub_zero, ite_eq_left_iff.mpr fun hnot ↦ absurd h2 hnot]
    let E : Finset ℕ := (Finset.range n).filter (fun i ↦ t < |X i ω|)
    let E_bad : Finset ℕ := E.filter (fun i ↦ i < I₀)
    let E_good : Finset ℕ := E.filter (fun i ↦ I₀ ≤ i)
    let E_small : Finset ℕ :=
      E_good.filter (fun i ↦ |a n i| ≤ (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A)
    let E_large : Finset ℕ :=
      E_good.filter (fun i ↦ (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i|)
    have hE_split : E = E_bad ∪ (E_small ∪ E_large) := by
      ext i
      simp only [E_bad, E_small, E_large, E_good, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_or_ge i I₀ with hlt | hge
        · exact Or.inl ⟨hi, hlt⟩
        · rcases le_or_gt |a n i| ((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) with hle | hgt
          · exact Or.inr (Or.inl ⟨⟨hi, hge⟩, hle⟩)
          · exact Or.inr (Or.inr ⟨⟨hi, hge⟩, hgt⟩)
      · rintro (⟨hi, _⟩ | ⟨⟨hi, _⟩, _⟩ | ⟨⟨hi, _⟩, _⟩) <;> exact hi
    have hbad_le : ∑ i ∈ E_bad, |a n i * X i ω| ≤ ε / 8 := by
      calc ∑ i ∈ E_bad, |a n i * X i ω|
          ≤ ∑ i ∈ E_bad, C * (n : ℝ) ^ (-δ) * |X i ω| := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiE := (Finset.mem_filter.mp hi).1
            have hin := Finset.mem_range.mp (Finset.mem_filter.mp hiE).1
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (ha_max' n hnN i hin) (abs_nonneg _)
        _ = C * (n : ℝ) ^ (-δ) * ∑ i ∈ E_bad, |X i ω| := by rw [← Finset.mul_sum]
        _ ≤ C * (n : ℝ) ^ (-δ) * ∑ i ∈ Finset.range I₀, |X i ω| :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                fun _ _ _ ↦ abs_nonneg _)
              (by positivity)
        _ ≤ ε / 8 := hfin
    have hgood_bound : ∀ i ∈ E_good, |X i ω| ≤ η * (n : ℝ) ^ δ := fun i hi ↦ by
      have hiE := (Finset.mem_filter.mp hi).1
      have hin := (Finset.mem_range.mp (Finset.mem_filter.mp hiE).1).le
      have hiI : I₀ ≤ i := (Finset.mem_filter.mp hi).2
      have hXi := hI₀ i hiI
      have hpow : (i : ℝ) ^ δ ≤ (n : ℝ) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg i) (by exact_mod_cast hin) hδ0.le
      exact hXi.trans (mul_le_mul_of_nonneg_left hpow hη_pos.le)
    have hsmall_le : ∑ i ∈ E_small, |a n i * X i ω| ≤ ε / 8 := by
      have hcard_le : (E_small.card : ℝ) ≤ (Real.log (n : ℝ)) ^ A := by
        have hsub : E_small ⊆ E := fun i hi ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hsmall
      calc ∑ i ∈ E_small, |a n i * X i ω|
          ≤ ∑ _i ∈ E_small,
              ((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) * (η * (n : ℝ) ^ δ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (Finset.mem_filter.mp hi).2
              (hgood_bound i (Finset.mem_filter.mp hi).1) (abs_nonneg _) (by positivity)
        _ = (E_small.card : ℝ) *
              (((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) * (η * (n : ℝ) ^ δ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (n : ℝ)) ^ A *
              (((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) * (η * (n : ℝ) ^ δ)) := by
            gcongr
        _ = η := by
            have hnδ : (n : ℝ) ^ (-δ) * (n : ℝ) ^ δ = 1 := by
              rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
            have hlogA_ne : (Real.log (n : ℝ)) ^ A ≠ 0 := (pow_pos hlog_pos A).ne'
            calc (Real.log (n : ℝ)) ^ A *
                  (((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) * (η * (n : ℝ) ^ δ))
                = ((Real.log (n : ℝ)) ^ A / (Real.log (n : ℝ)) ^ A) *
                    (((n : ℝ) ^ (-δ) * (n : ℝ) ^ δ) * η) := by ring
              _ = 1 * (1 * η) := by rw [div_self hlogA_ne, hnδ]
              _ = η := by ring
        _ ≤ ε / 8 := hη_le
    have hlarge_le : ∑ i ∈ E_large, |a n i * X i ω| ≤ ε / 8 := by
      have hcard_lt : E_large.card < k₀ := by
        have hsub : E_large ⊆ (Finset.range n).filter (fun i ↦
            (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧ t < |X i ω|) := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hi_good, ha_gt⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hi_good).1 with ⟨hin, ht_gt⟩
          exact Finset.mem_filter.mpr ⟨hin, ha_gt, ht_gt⟩
        exact (Finset.card_le_card hsub).trans_lt hlarge
      calc ∑ i ∈ E_large, |a n i * X i ω|
          ≤ ∑ _i ∈ E_large, (C * (n : ℝ) ^ (-δ)) * (η * (n : ℝ) ^ δ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_good := (Finset.mem_filter.mp hi).1
            have hi_E := (Finset.mem_filter.mp hi_good).1
            have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi_E).1
            rw [abs_mul]
            exact mul_le_mul (ha_max' n hnN i hin) (hgood_bound i hi_good) (abs_nonneg _)
              (by positivity)
        _ = (E_large.card : ℝ) * ((C * (n : ℝ) ^ (-δ)) * (η * (n : ℝ) ^ δ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k₀ : ℝ) * (C * η) := by
            have hnδ : (n : ℝ) ^ (-δ) * (n : ℝ) ^ δ = 1 := by
              rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
            have hsimp : (C * (n : ℝ) ^ (-δ)) * (η * (n : ℝ) ^ δ) = C * η := by
              calc (C * (n : ℝ) ^ (-δ)) * (η * (n : ℝ) ^ δ) =
                    C * η * ((n : ℝ) ^ (-δ) * (n : ℝ) ^ δ) := by ring
                _ = C * η * 1 := by rw [hnδ]
                _ = C * η := mul_one _
            rw [hsimp]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
        _ = (k₀ : ℝ) * C * η := by ring
        _ ≤ ε / 8 := hη_k0
    have hdisj_sl : Disjoint E_small E_large := by
      refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
      exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdisj_bad : Disjoint E_bad (E_small ∪ E_large) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
      have hi_lt : i < I₀ := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hs | hl
      · exact not_le_of_gt hi_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      · exact not_le_of_gt hi_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have htail_le : |∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω))| ≤
        3 * ε / 8 := by
      rw [htail_eq]
      calc |∑ i ∈ E, a n i * X i ω|
          ≤ ∑ i ∈ E, |a n i * X i ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ E_bad, |a n i * X i ω| +
              (∑ i ∈ E_small, |a n i * X i ω| + ∑ i ∈ E_large, |a n i * X i ω|) := by
            rw [hE_split, Finset.sum_union hdisj_bad, Finset.sum_union hdisj_sl]
        _ ≤ ε / 8 + (ε / 8 + ε / 8) := by gcongr
        _ = 3 * ε / 8 := by ring
    rw [hsplit]
    calc |∑ i ∈ Finset.range n, a n i * (truncSym t (X i ω) - ∫ y, truncSym t (X 0 y) ∂P) +
          ∑ i ∈ Finset.range n, a n i * ∫ y, truncSym t (X 0 y) ∂P +
          ∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω))|
        ≤ |∑ i ∈ Finset.range n, a n i * (truncSym t (X i ω) - ∫ y, truncSym t (X 0 y) ∂P) +
            ∑ i ∈ Finset.range n, a n i * ∫ y, truncSym t (X 0 y) ∂P| +
          |∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω))| := abs_add_le _ _
      _ ≤ (|∑ i ∈ Finset.range n, a n i * (truncSym t (X i ω) - ∫ y, truncSym t (X 0 y) ∂P)| +
            |∑ i ∈ Finset.range n, a n i * ∫ y, truncSym t (X 0 y) ∂P|) +
          |∑ i ∈ Finset.range n, a n i * (X i ω - truncSym t (X i ω))| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ε / 4 + ε / 4 + 3 * ε / 8 := by gcongr
      _ ≤ ε := by linarith
  filter_upwards [ae_all_iff.mpr hε_ae] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (eventually_atTop.mp (hω m)).imp fun N hN n hn ↦ by
    rw [Real.dist_eq, sub_zero]
    exact (hN n hn).trans_lt hm

end WeightedSLLNSubOne

end Papers.arxiv_1505_07178
