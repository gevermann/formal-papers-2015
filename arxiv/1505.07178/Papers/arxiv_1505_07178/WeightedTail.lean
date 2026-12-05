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

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_1505_07178.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.BorelCantelli

/-!
# Moment Integrability, Borel–Cantelli Tails, and Exceedance Counts (`arXiv:1505.07178v1`)

`L^{1/δ}` moment implications, layer-cake tail summability, symmetric truncation threshold
estimates, and Borel–Cantelli exceedance-count bounds for small and large triangular weights,
supporting the `0 < δ < 1` weighted strong law in `Papers.arxiv_1505_07178.WeightedSLLN`.

## Main declarations

- `Papers.arxiv_1505_07178.integrable_of_rpow_integrable`,
  `Papers.arxiv_1505_07178.integrable_sq_of_rpow_integrable`: `L^r` (`r ≥ 1`, `r ≥ 2`) to
  `L^1` / `L^2` embeddings on finite measure spaces.
- `Papers.arxiv_1505_07178.summable_measureReal_abs_gt_rpow`,
  `Papers.arxiv_1505_07178.ae_eventually_abs_le_mul_rpow`: `∑_i P(|X_i| > η i^δ) < ∞` and
  a.s. envelope `|X_i| ≤ η i^δ` under `E |X_0|^{1/δ} < ∞`.
- `Papers.arxiv_1505_07178.truncSym`,
  `Papers.arxiv_1505_07178.levelThreshold`,
  `Papers.arxiv_1505_07178.ae_eventually_exceedance_count_le`,
  `Papers.arxiv_1505_07178.ae_eventually_large_weight_exceedance_lt`: symmetric truncation
  operator and almost-sure bounds on level-`t_n` exceedances over all weights and large weights.

## Source correspondence

- `main.tex` (`arXiv:1505.07178v1`), Theorem A (`0 < δ < 1` regime, Zhao 2002).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_1505_07178

section RpowIntegrability

/-- On a finite measure space, `E |X|^r < ∞` with `1 ≤ r` implies `Integrable X P`. -/
theorem integrable_of_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r) (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    Integrable X P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' hX.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_total |X ω| 1 with hle | hge
  · exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · have hpow : |X ω| ^ (1 : ℝ) ≤ |X ω| ^ r := Real.rpow_le_rpow_of_exponent_le hge hr
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_left zero_le_one)

/-- On a finite measure space, `E |X|^r < ∞` with `2 ≤ r` implies `Integrable (X ^ 2) P`. -/
theorem integrable_sq_of_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {r : ℝ} (hr : 2 ≤ r) (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    Integrable (fun ω ↦ X ω ^ 2) P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono'
    (hX.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  rcases le_total |X ω| 1 with hle | hge
  · have hsq : |X ω| ^ 2 ≤ 1 := by
      have := mul_le_mul hle hle (abs_nonneg _) zero_le_one
      simpa [sq] using this
    exact hsq.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · have hpow : |X ω| ^ (2 : ℝ) ≤ |X ω| ^ r := Real.rpow_le_rpow_of_exponent_le hge hr
    have h2 : |X ω| ^ (2 : ℝ) = |X ω| ^ 2 := by norm_cast
    rw [h2] at hpow
    exact hpow.trans (le_add_of_nonneg_left zero_le_one)

/-- Tail probability summability under `L^{1/δ}` integrability:
`∑_{i} P(|X_i| > η i^δ) < ∞` for every `δ > 0` and `η > 0`. -/
theorem summable_measureReal_abs_gt_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P) :
    Summable (fun i : ℕ ↦ P.real {ω | η * (i : ℝ) ^ δ < |X i ω|}) := by
  set r : ℝ := 1 / δ
  have hr : 0 < r := by positivity
  have hX0_meas : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  let X₀ : Ω → ℝ := hX0_meas.mk (X 0)
  have hX₀_m : Measurable X₀ := hX0_meas.measurable_mk
  have hX₀_ae : X 0 =ᵐ[P] X₀ := hX0_meas.ae_eq_mk
  let Z : Ω → ℝ := fun ω ↦ |X₀ ω / η| ^ r
  have hZ_eq : ∀ ω, |X 0 ω / η| ^ r = η ^ (-r) * |X 0 ω| ^ r := fun ω ↦ by
    rw [div_eq_mul_inv, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv,
      abs_of_pos hη, Real.inv_rpow hη.le, Real.rpow_neg hη.le, mul_comm]
  have hint_Z0 : Integrable (fun ω ↦ |X 0 ω / η| ^ r) P :=
    (hint.const_mul (η ^ (-r))).congr (Eventually.of_forall fun ω ↦ (hZ_eq ω).symm)
  have hintZ : Integrable Z P := by
    refine hint_Z0.congr ?_
    filter_upwards [hX₀_ae] with ω hω
    simp [Z, hω]
  have hZ_meas : Measurable Z :=
    (Real.continuous_rpow_const hr.le).measurable.comp
      (continuous_abs.measurable.comp (hX₀_m.div_const η))
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ Real.rpow_nonneg (abs_nonneg _) r
  have h_layer : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, P.real {ω | (i + 1 : ℝ) ≤ Z ω} ≤ ∫ ω, Z ω ∂P := by
    intro N
    let S : ℕ → Set Ω := fun i ↦ {ω | (i + 1 : ℝ) ≤ Z ω}
    have hSm : ∀ i, MeasurableSet (S i) := fun i ↦ measurableSet_le measurable_const hZ_meas
    have hSint : ∀ i, Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) P := fun i ↦
      (integrable_const (1 : ℝ)).indicator (hSm i)
    have hterm : ∀ i : ℕ, P.real {ω | (i + 1 : ℝ) ≤ Z ω} =
        ∫ ω, (S i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun i ↦ by
      change P.real (S i) = _
      rw [integral_indicator (hSm i), setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [← integral_finsetSum (Finset.range N) fun i _ ↦ hSint i]
    refine integral_mono (integrable_finsetSum _ fun i _ ↦ hSint i) hintZ fun ω ↦ ?_
    have hind : ∑ i ∈ Finset.range N, (S i).indicator (fun _ ↦ (1 : ℝ)) ω =
        ((Finset.range N).filter (fun i : ℕ ↦ (i : ℝ) + 1 ≤ Z ω)).card := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, S, Finset.sum_boole]
    rw [hind]
    have hsub : (Finset.range N).filter (fun i : ℕ ↦ (i : ℝ) + 1 ≤ Z ω) ⊆
        Finset.range ⌊Z ω⌋₊ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hfloor : i + 1 ≤ ⌊Z ω⌋₊ := Nat.le_floor (by exact_mod_cast hi.2)
      omega
    calc (((Finset.range N).filter (fun i : ℕ ↦ (i : ℝ) + 1 ≤ Z ω)).card : ℝ)
        ≤ ((Finset.range ⌊Z ω⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊Z ω⌋₊ : ℝ) := by simp
      _ ≤ Z ω := Nat.floor_le (hZ_nn ω)
  have hsumm_le : Summable (fun i : ℕ ↦ P.real {ω | (i + 1 : ℝ) ≤ Z ω}) :=
    summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) h_layer
  have hsumm_succ :
      Summable (fun i : ℕ ↦ P.real {ω | η * ((i + 1 : ℕ) : ℝ) ^ δ < |X (i + 1) ω|}) := by
    refine hsumm_le.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
    have hstep1 : P.real {ω | η * ((i + 1 : ℕ) : ℝ) ^ δ < |X (i + 1) ω|} ≤
        P.real {ω | (i + 1 : ℝ) < |X (i + 1) ω / η| ^ r} := by
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hdiv : ((i + 1 : ℕ) : ℝ) ^ δ < |X (i + 1) ω / η| := by
        rw [abs_div, abs_of_pos hη, lt_div_iff₀ hη]
        linarith
      have hpow := Real.rpow_lt_rpow (by positivity) hdiv hr
      have hleft : (((i + 1 : ℕ) : ℝ) ^ δ) ^ r = (i + 1 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        have hdr : δ * r = 1 := by simp [r, hδ.ne']
        rw [hdr, Real.rpow_one]
        push_cast
        ring
      rwa [hleft] at hpow
    have hset_m : MeasurableSet {y : ℝ | (i + 1 : ℝ) < |y / η| ^ r} :=
      measurableSet_lt measurable_const
        ((Real.continuous_rpow_const hr.le).measurable.comp
          (continuous_abs.measurable.comp (measurable_id.div_const η)))
    have hstep2 : P.real {ω | (i + 1 : ℝ) < |X (i + 1) ω / η| ^ r} =
        P.real {ω | (i + 1 : ℝ) < |X 0 ω / η| ^ r} := by
      have hid_eq := (hid (i + 1)).measure_mem_eq hset_m
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal hid_eq
    have hstep3 : P.real {ω | (i + 1 : ℝ) < |X 0 ω / η| ^ r} =
        P.real {ω | (i + 1 : ℝ) < Z ω} := by
      refine measureReal_congr ?_
      filter_upwards [hX₀_ae] with ω hω
      simp [Z, hω]
    have hstep4 : P.real {ω | (i + 1 : ℝ) < Z ω} ≤ P.real {ω | (i + 1 : ℝ) ≤ Z ω} :=
      measureReal_mono (fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)) (measure_ne_top P _)
    exact hstep1.trans (hstep2.symm ▸ hstep3.symm ▸ hstep4)
  exact (summable_nat_add_iff 1).mp hsumm_succ

/-- Almost surely, `|X_i| ≤ η * i^δ` for all sufficiently large `i`. -/
theorem ae_eventually_abs_le_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, |X i ω| ≤ η * (i : ℝ) ^ δ := by
  have hsumm := summable_measureReal_abs_gt_rpow hδ hη hid hint
  have htop : (∑' i : ℕ, P {ω | η * (i : ℝ) ^ δ < |X i ω|}) ≠ ⊤ := by
    rw [show (fun i : ℕ ↦ P {ω | η * (i : ℝ) ^ δ < |X i ω|}) =
        fun i : ℕ ↦ ENNReal.ofReal (P.real {ω | η * (i : ℝ) ^ δ < |X i ω|}) from
      funext fun i ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem htop
  exact hbc.mono fun _ hω ↦ hω.mono fun _ hi ↦ not_lt.mp hi

end RpowIntegrability

section TruncationAndThreshold

/-- Symmetric truncation of `x : ℝ` to `[-A, A]`: `x` if `|x| ≤ A`, else `0`. -/
noncomputable def truncSym (A x : ℝ) : ℝ :=
  if |x| ≤ A then x else 0

lemma truncSym_def (A x : ℝ) : truncSym A x = if |x| ≤ A then x else 0 := by rfl

lemma truncSym_eq_self {A x : ℝ} (h : |x| ≤ A) : truncSym A x = x := by
  rw [truncSym_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

lemma truncSym_eq_zero {A x : ℝ} (h : A < |x|) : truncSym A x = 0 := by
  rw [truncSym_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)]

lemma measurable_truncSym (A : ℝ) : Measurable (truncSym A) := by
  rw [show truncSym A = fun x ↦ if |x| ≤ A then x else 0 from funext (truncSym_def A)]
  exact measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const

lemma abs_truncSym_le (A x : ℝ) (hA : 0 ≤ A) : |truncSym A x| ≤ A := by
  rw [truncSym_def]
  split_ifs with h
  · exact h
  · rwa [abs_zero]

lemma tail_bound_of_rpow {r t : ℝ} (hr : 1 < r) (ht : 0 < t) (x : ℝ) :
    |x - truncSym t x| ≤ |x| ^ r / t ^ (r - 1) := by
  rw [truncSym_def]
  split_ifs with h
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero]
    have hxt : t ≤ |x| := (not_le.mp h).le
    have hx0 : 0 < |x| := ht.trans_le hxt
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hpow : t ^ (r - 1) ≤ |x| ^ (r - 1) := Real.rpow_le_rpow ht.le hxt hr1.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
    calc |x| * t ^ (r - 1) ≤ |x| * |x| ^ (r - 1) := mul_le_mul_of_nonneg_left hpow hx0.le
      _ = |x| ^ (1 : ℝ) * |x| ^ (r - 1) := by rw [Real.rpow_one]
      _ = |x| ^ r := by rw [← Real.rpow_add hx0]; ring_nf

lemma truncSym_sq_le_of_lt_two {r t : ℝ} (hr2 : r < 2) (ht : 0 ≤ t) (x : ℝ) :
    truncSym t x ^ 2 ≤ t ^ (2 - r) * |x| ^ r := by
  rw [truncSym_def]
  split_ifs with h
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hxpos : 0 < |x| := abs_pos.mpr hx
      have hr20 : 0 ≤ 2 - r := by linarith
      have hpow : |x| ^ (2 - r) ≤ t ^ (2 - r) := Real.rpow_le_rpow hxpos.le h hr20
      calc x ^ 2 = |x| ^ (2 : ℝ) := by rw [← sq_abs]; norm_cast
        _ = |x| ^ ((2 - r) + r) := by ring_nf
        _ = |x| ^ (2 - r) * |x| ^ r := Real.rpow_add hxpos _ _
        _ ≤ t ^ (2 - r) * |x| ^ r :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hxpos.le r)
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma truncSym_sq_le_sq (t x : ℝ) : truncSym t x ^ 2 ≤ x ^ 2 := by
  rw [truncSym_def]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg x

/-- Level-`n` truncation threshold `n^δ / (K log n)` for `n ≥ 2` (and `1` for `n < 2`). -/
noncomputable def levelThreshold (K δ : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) else 1

lemma levelThreshold_def (K δ : ℝ) (n : ℕ) :
    levelThreshold K δ n = if 2 ≤ n then (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) else 1 := by rfl

lemma levelThreshold_eq_of_two_le (K δ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    levelThreshold K δ n = (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) := by
  rw [levelThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

lemma levelThreshold_pos {K δ : ℝ} (hK : 0 < K) (n : ℕ) : 0 < levelThreshold K δ n := by
  rw [levelThreshold_def]
  split_ifs with hn
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    positivity
  · exact zero_lt_one

lemma levelThreshold_le_rpow {K δ : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 3 ≤ n) :
    levelThreshold K δ n ≤ (n : ℝ) ^ δ := by
  rw [levelThreshold_eq_of_two_le K δ (by omega)]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp 1 ≤ (n : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hden : 1 ≤ K * Real.log (n : ℝ) := by nlinarith
  exact div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) δ) hden

end TruncationAndThreshold

section ExceedanceCounts

private lemma tail_prob_le_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hX : AEMeasurable X P) (hint : Integrable (fun ω ↦ |X ω| ^ r) P) :
    P.real {ω | t < |X ω|} ≤ (∫ ω, |X ω| ^ r ∂P) / t ^ r := by
  let X₀ : Ω → ℝ := hX.mk X
  have hX₀_m : Measurable X₀ := hX.measurable_mk
  have hX₀_ae : X =ᵐ[P] X₀ := hX.ae_eq_mk
  have hm : MeasurableSet {y : ℝ | t < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hS : MeasurableSet {ω | t < |X₀ ω|} := hm.preimage hX₀_m
  have hint_ind : Integrable (({ω | t < |X₀ ω|}).indicator (fun _ ↦ t ^ r)) P :=
    (integrable_const (t ^ r)).indicator hS
  have hint₀ : Integrable (fun ω ↦ |X₀ ω| ^ r) P := by
    refine hint.congr ?_
    filter_upwards [hX₀_ae] with ω hω
    simp [hω]
  have hpt : ∀ ω, ({ω | t < |X₀ ω|}).indicator (fun _ ↦ t ^ r) ω ≤ |X₀ ω| ^ r := fun ω ↦ by
    by_cases hω : t < |X₀ ω|
    · have hmem : ω ∈ {ω | t < |X₀ ω|} := Set.mem_ofPred_eq.mpr hω
      rw [Set.indicator_of_mem hmem]
      exact Real.rpow_le_rpow ht.le hω.le hr.le
    · have hnot : ω ∉ {ω | t < |X₀ ω|} := fun h ↦ hω (Set.mem_ofPred_eq.mp h)
      rw [Set.indicator_of_notMem hnot]
      exact Real.rpow_nonneg (abs_nonneg _) r
  have hint_mono : t ^ r * P.real {ω | t < |X₀ ω|} ≤ ∫ ω, |X₀ ω| ^ r ∂P := by
    have heq : ∫ ω, ({ω | t < |X₀ ω|}).indicator (fun _ ↦ t ^ r) ω ∂P =
        t ^ r * P.real {ω | t < |X₀ ω|} := by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← heq]
    exact integral_mono hint_ind hint₀ hpt
  have hmeas_eq : P.real {ω | t < |X ω|} = P.real {ω | t < |X₀ ω|} := by
    refine measureReal_congr ?_
    filter_upwards [hX₀_ae] with ω hω
    simp [hω]
  have hint_eq : ∫ ω, |X₀ ω| ^ r ∂P = ∫ ω, |X ω| ^ r ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX₀_ae] with ω hω
    simp [hω]
  rw [hmeas_eq, ← hint_eq]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht r)).mpr (by linarith)

/-- Almost surely for large `n`, at most `(log n)^A` indices `i < n` satisfy
`|X_i| > levelThreshold K δ n`, where `A = ⌈1/δ⌉ + 2`. -/
theorem ae_eventually_exceedance_count_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ K : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 1 ≤ K)
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P) :
    let A : ℕ := Nat.ceil (1 / δ) + 2
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ) ≤
        (Real.log (n : ℝ)) ^ A := by
  intro A
  set r : ℝ := 1 / δ
  have hr1 : 1 < r := one_lt_one_div hδ0 hδ1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hA3 : 3 ≤ A := by
    have : 1 ≤ Nat.ceil (1 / δ) := Nat.one_le_ceil_iff.mpr hr0
    dsimp only [A]
    omega
  have hrA : r < (A : ℝ) := by
    have hceil : r ≤ Nat.ceil r := Nat.le_ceil r
    have hA_eq : (A : ℝ) = (Nat.ceil r : ℕ) + 2 := by
      dsimp only [A]
      push_cast
      ring
    linarith
  set M_r : ℝ := ∫ ω, |X 0 ω| ^ r ∂P
  have hlog_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-((A : ℝ) - r))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < (A : ℝ) - r)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hV_ev : ∀ᶠ n : ℕ in atTop,
      M_r * (K * Real.log (n : ℝ)) ^ r ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := by
    have h1 : Tendsto (fun n : ℕ ↦ M_r * K ^ r * (Real.log (n : ℝ)) ^ (-((A : ℝ) - r)))
        atTop (𝓝 0) := by
      simpa using hlog_div.const_mul (M_r * K ^ r)
    filter_upwards [Filter.eventually_ge_atTop 3,
        h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn3 hlt
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hsplit : (Real.log (n : ℝ)) ^ r =
        (Real.log (n : ℝ)) ^ (-((A : ℝ) - r)) * (Real.log (n : ℝ)) ^ A := by
      rw [← Real.rpow_natCast (Real.log (n : ℝ)) A, ← Real.rpow_add hlog_pos]
      ring_nf
    calc M_r * (K * Real.log (n : ℝ)) ^ r
        = M_r * (K ^ r * (Real.log (n : ℝ)) ^ r) := by
          rw [Real.mul_rpow (by linarith) hlog_pos.le]
      _ = (M_r * K ^ r * (Real.log (n : ℝ)) ^ (-((A : ℝ) - r))) * (Real.log (n : ℝ)) ^ A := by
          rw [hsplit]; ring
      _ ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A :=
          mul_le_mul_of_nonneg_right (le_of_lt (Set.mem_Iio.mp hlt)) (pow_nonneg hlog_pos.le A)
  have hlogA_ev : ∀ᶠ n : ℕ in atTop, 16 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ A := by
    have htend : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (A - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : A - 1 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 3, htend.eventually_ge_atTop 16] with n hn3 h16
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    calc 16 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (A - 1) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right h16 hlog_pos.le
      _ = (Real.log (n : ℝ)) ^ A := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ A)]
  have hstep : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (Real.log (n : ℝ)) ^ A <
        (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ)} ≤
      2 * (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3, hV_ev, hlogA_ev] with n hn3 hV hlogA
    have hn1 : 1 ≤ n := by omega
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    set t : ℝ := levelThreshold K δ n
    have ht_pos : 0 < t := levelThreshold_pos (by linarith) n
    have ht_eq : t = (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) :=
      levelThreshold_eq_of_two_le K δ (by omega)
    set p_n : ℝ := P.real {ω | t < |X 0 ω|}
    have hp_le : p_n ≤ M_r / t ^ r :=
      tail_prob_le_of_rpow hr0 ht_pos (hid 0).aemeasurable_fst hint
    have hnp_le : (n : ℝ) * p_n ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := by
      have htr : t ^ r = (n : ℝ) / (K * Real.log (n : ℝ)) ^ r := by
        rw [ht_eq, Real.div_rpow (Real.rpow_nonneg hn_pos.le δ) (by positivity),
          ← Real.rpow_mul hn_pos.le, show δ * r = 1 by simp [r, hδ0.ne'], Real.rpow_one]
      calc (n : ℝ) * p_n ≤ (n : ℝ) * (M_r / t ^ r) :=
            mul_le_mul_of_nonneg_left hp_le hn_pos.le
        _ = M_r * (K * Real.log (n : ℝ)) ^ r := by
            rw [htr]; field_simp [hn_pos.ne']
        _ ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := hV
    let ind : ℝ → ℝ := fun x ↦ if t < |x| then 1 else 0
    have hind_meas : Measurable ind :=
      measurable_const.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const
    let B : ℕ → Ω → ℝ := fun i ω ↦ ind (X i ω) - p_n
    have hB_indep : iIndepFun B P := hindep.comp (fun _ x ↦ ind x - p_n)
      (fun _ ↦ hind_meas.sub measurable_const)
    have hB_meas : ∀ i, AEMeasurable (B i) P := fun i ↦
      (hind_meas.comp_aemeasurable (hid i).aemeasurable_fst).sub aemeasurable_const
    have hB_id : ∀ i, IdentDistrib (fun ω ↦ ind (X i ω)) (fun ω ↦ ind (X 0 ω)) P P := fun i ↦
      (hid i).comp hind_meas
    have hind0_int : Integrable (fun ω ↦ ind (X 0 ω)) P :=
      Integrable.of_bound
        (hind_meas.comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ by simp [ind]; split_ifs <;> norm_num)
    have hind0_mean : ∫ ω, ind (X 0 ω) ∂P = p_n := by
      have hX0_meas := (hid 0).aemeasurable_fst
      let X₀ : Ω → ℝ := hX0_meas.mk (X 0)
      have hX₀_m : Measurable X₀ := hX0_meas.measurable_mk
      have hX₀_ae : X 0 =ᵐ[P] X₀ := hX0_meas.ae_eq_mk
      have hm_set : MeasurableSet {y : ℝ | t < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h0_set : MeasurableSet {ω | t < |X₀ ω|} := hm_set.preimage hX₀_m
      have hind_eq : (fun ω ↦ ind (X₀ ω)) =
          ({ω | t < |X₀ ω|}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hω : t < |X₀ ω|
        · have hmem : ω ∈ {ω | t < |X₀ ω|} := Set.mem_ofPred_eq.mpr hω
          rw [Set.indicator_of_mem hmem]
          simp [ind, hω]
        · have hnot : ω ∉ {ω | t < |X₀ ω|} := fun h ↦ hω (Set.mem_ofPred_eq.mp h)
          rw [Set.indicator_of_notMem hnot]
          simp [ind, hω]
      have hint_ae : ∫ ω, ind (X 0 ω) ∂P = ∫ ω, ind (X₀ ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hX₀_ae] with ω hω
        simp [hω]
      have hp_ae : P.real {ω | t < |X₀ ω|} = p_n := by
        refine measureReal_congr ?_
        filter_upwards [hX₀_ae] with ω hω
        simp [hω]
      rw [hint_ae, hind_eq, integral_indicator h0_set, setIntegral_const, smul_eq_mul, mul_one,
        hp_ae]
    have hB_mean : ∀ i, ∫ ω, B i ω ∂P = 0 := fun i ↦ by
      have hi_int : Integrable (fun ω ↦ ind (X i ω)) P := (hB_id i).integrable_iff.mpr hind0_int
      simp only [B]
      rw [integral_sub hi_int (integrable_const _), (hB_id i).integral_eq, hind0_mean,
        integral_const, probReal_univ, one_smul, sub_self]
    have hB_bound : ∀ i, ∀ᵐ ω ∂P, |B i ω| ≤ 1 := fun i ↦ Eventually.of_forall fun ω ↦ by
      have hp0 : 0 ≤ p_n := measureReal_nonneg
      have hp1 : p_n ≤ 1 := measureReal_le_one
      have hi0 : 0 ≤ ind (X i ω) := by simp only [ind]; split_ifs <;> norm_num
      have hi1 : ind (X i ω) ≤ 1 := by simp only [ind]; split_ifs <;> norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hB_sq :
        ∑ i ∈ Finset.range n, ∫ ω, B i ω ^ 2 ∂P ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := by
      have hvar0 : ∫ ω, B 0 ω ^ 2 ∂P ≤ p_n := by
        have h := integral_sub_integral_sq_le_mul_integral (B := 1) hind0_int
          (fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
          (fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
        simpa [B, hind0_mean, one_mul] using h
      calc ∑ i ∈ Finset.range n, ∫ ω, B i ω ^ 2 ∂P
          = ∑ _i ∈ Finset.range n, ∫ ω, B 0 ω ^ 2 ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hBid : IdentDistrib (B i) (B 0) P P :=
              (hid i).comp (hind_meas.sub measurable_const)
            exact (hBid.comp (measurable_id.pow_const 2)).integral_eq
        _ ≤ ∑ _i ∈ Finset.range n, p_n := Finset.sum_le_sum fun _ _ ↦ hvar0
        _ = (n : ℝ) * p_n := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := hnp_le
    set u_n : ℝ := (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A
    have hu_def : u_n = (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ A := rfl
    have hu_pos : 0 < u_n := by positivity
    have hben := bennett_abs_sum_gt_le_of_sum_sq_le hB_indep zero_lt_one hB_meas hB_mean
      hB_bound hu_pos hB_sq
    have hsub : {ω | (Real.log (n : ℝ)) ^ A <
        (((Finset.range n).filter (fun i ↦ t < |X i ω|)).card : ℝ)} ⊆
        {ω | u_n < |∑ i ∈ Finset.range n, B i ω|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hsum_eq : ∑ i ∈ Finset.range n, B i ω =
          (((Finset.range n).filter (fun i ↦ t < |X i ω|)).card : ℝ) - (n : ℝ) * p_n := by
        simp only [B, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ind, Finset.sum_boole]
      have hpos : u_n < ∑ i ∈ Finset.range n, B i ω := by linarith [hu_def]
      exact hpos.trans_le (le_abs_self _)
    have hexp_le : Real.exp (-u_n ^ 2 / (2 * 1 * u_n + 2 * u_n)) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      have hden : 2 * 1 * u_n + 2 * u_n = 4 * u_n := by ring
      rw [hden]
      have hfrac : -u_n ^ 2 / (4 * u_n) = -(u_n / 4) := by field_simp [hu_pos.ne']
      rw [hfrac]
      have h2log : 2 * Real.log (n : ℝ) ≤ u_n / 4 := by
        simp only [u_n]
        linarith
      calc Real.exp (-(u_n / 4)) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_def_of_pos hn_pos,
              show Real.log (n : ℝ) * (-2 : ℝ) = -(2 * Real.log (n : ℝ)) by ring]
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (hben.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
  have hsumm : Summable (fun n : ℕ ↦ P.real {ω | (Real.log (n : ℝ)) ^ A <
      (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ)}) :=
    ((Real.summable_nat_rpow.mpr
      (by norm_num : (-2 : ℝ) < -1)).mul_left 2).of_norm_bounded_eventually
      (Nat.cofinite_eq_atTop ▸ hstep.mono fun n hn ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hn)
  have htop : (∑' n : ℕ, P {ω | (Real.log (n : ℝ)) ^ A <
      (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ)}) ≠ ⊤ := by
    rw [show (fun n : ℕ ↦ P {ω | (Real.log (n : ℝ)) ^ A <
          (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ)}) =
        fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | (Real.log (n : ℝ)) ^ A <
          (((Finset.range n).filter (fun i ↦ levelThreshold K δ n < |X i ω|)).card : ℝ)}) from
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem htop
  exact hbc.mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn

/-- Almost surely for large `n`, fewer than `k₀ = ⌈2/(1-δ)⌉ + 1` large-weight indices
(`|a_{ni}| > n^{-δ} / (log n)^A`) satisfy `|X_i| > levelThreshold K δ n`. -/
theorem ae_eventually_large_weight_exceedance_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ K : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K)
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ (1 / δ)) P)
    (a : ℕ → ℕ → ℝ)
    (ha_sq : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∑ i ∈ Finset.range n, a n i ^ 2 ≤ (n : ℝ) ^ (-δ)) :
    let A : ℕ := Nat.ceil (1 / δ) + 2
    let k₀ : ℕ := Nat.ceil (2 / (1 - δ)) + 1
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (((Finset.range n).filter (fun i ↦
          (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
          levelThreshold K δ n < |X i ω|)).card) < k₀ := by
  intro A k₀
  rcases ha_sq with ⟨N₀, ha_sq_bound⟩
  set r : ℝ := 1 / δ
  have hr0 : 0 < r := by positivity
  have hk0_ge : 2 ≤ (k₀ : ℝ) * (1 - δ) := by
    have h1 : 2 / (1 - δ) ≤ (k₀ : ℝ) := by
      have : 2 / (1 - δ) ≤ Nat.ceil (2 / (1 - δ)) := Nat.le_ceil _
      have : (Nat.ceil (2 / (1 - δ)) : ℝ) ≤ k₀ := by simp [k₀]
      linarith
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    exact (div_le_iff₀ h1δ).mp h1
  set M_r : ℝ := ∫ ω, |X 0 ω| ^ r ∂P
  set c_const : ℝ := (M_r * K ^ r) ^ k₀
  set e_log : ℝ := (2 * (A : ℝ) + r) * (k₀ : ℝ)
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have h0 := (isLittleO_log_rpow_rpow_atTop e_log (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have h1 : Tendsto
        (fun n : ℕ ↦ c_const * ((Real.log (n : ℝ)) ^ e_log / (n : ℝ) ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using h0.tendsto_div_nhds_zero.const_mul c_const
    filter_upwards [Filter.eventually_ge_atTop 1,
        h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : c_const * ((Real.log (n : ℝ)) ^ e_log / (n : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 :=
      (Set.mem_Iio.mp hlt).le
    calc c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = c_const * ((Real.log (n : ℝ)) ^ e_log / (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, mul_assoc, ← div_eq_mul_inv]
      _ ≤ 1 := hle
  have hstep : ∀ᶠ n : ℕ in atTop,
      P.real {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
          (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
          levelThreshold K δ n < |X i ω|)).card} ≤
      (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 3), hsmall_ev] with n hn hsm
    have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let S_large : Finset ℕ := (Finset.range n).filter
      (fun i ↦ (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i|)
    have hSlarge_card : (S_large.card : ℝ) ≤ (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (2 * A) := by
      have hthr_pos : 0 < (n : ℝ) ^ (-2 * δ) / (Real.log (n : ℝ)) ^ (2 * A) := by positivity
      have hsum_lb : (S_large.card : ℝ) * ((n : ℝ) ^ (-2 * δ) / (Real.log (n : ℝ)) ^ (2 * A)) ≤
          ∑ i ∈ S_large, a n i ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hai := (Finset.mem_filter.mp hi).2
        have hsq := pow_le_pow_left₀ (by positivity) hai.le 2
        rw [sq_abs] at hsq
        have heq : ((n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A) ^ 2 =
            (n : ℝ) ^ (-2 * δ) / (Real.log (n : ℝ)) ^ (2 * A) := by
          rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ)) 2, ← Real.rpow_mul hn_pos.le,
            ← pow_mul, mul_comm A 2]
          ring_nf
        exact heq ▸ hsq
      have hsum_ub : ∑ i ∈ S_large, a n i ^ 2 ≤ (n : ℝ) ^ (-δ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _).trans (ha_sq_bound n hnN)
      calc (S_large.card : ℝ)
          ≤ (n : ℝ) ^ (-δ) / ((n : ℝ) ^ (-2 * δ) / (Real.log (n : ℝ)) ^ (2 * A)) :=
            (le_div_iff₀ hthr_pos).mpr (hsum_lb.trans hsum_ub)
        _ = (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (2 * A) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
              mul_right_comm, ← Real.rpow_add hn_pos]
            ring_nf
    set t : ℝ := levelThreshold K δ n
    have ht_pos : 0 < t := levelThreshold_pos hK n
    have ht_eq : t = (n : ℝ) ^ δ / (K * Real.log (n : ℝ)) :=
      levelThreshold_eq_of_two_le K δ (by omega)
    set p_n : ℝ := P.real {ω | t < |X 0 ω|}
    have hp_le : p_n ≤ M_r * (K * Real.log (n : ℝ)) ^ r / (n : ℝ) := by
      have hp0 := tail_prob_le_of_rpow hr0 ht_pos (hid 0).aemeasurable_fst hint
      have htr : t ^ r = (n : ℝ) / (K * Real.log (n : ℝ)) ^ r := by
        rw [ht_eq, Real.div_rpow (Real.rpow_nonneg hn_pos.le δ) (by positivity),
          ← Real.rpow_mul hn_pos.le, show δ * r = 1 by simp [r, hδ0.ne'], Real.rpow_one]
      rw [htr, div_div_eq_mul_div] at hp0
      exact hp0
    have hsub : {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
          (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧ t < |X i ω|)).card} ⊆
        ⋃ J ∈ S_large.powersetCard k₀, ⋂ i ∈ J, {ω | t < |X i ω|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      obtain ⟨J, hJT, hJcard⟩ := Finset.exists_subset_card_eq hω
      have hJS : J ⊆ S_large := fun i hi ↦ by
        have hm := (Finset.mem_filter.mp (hJT hi))
        exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
      refine Set.mem_iUnion₂.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨hJS, hJcard⟩, ?_⟩
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      exact (Finset.mem_filter.mp (hJT hi)).2.2
    have hm_set : MeasurableSet {y : ℝ | t < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hprod_meas : ∀ J ∈ S_large.powersetCard k₀,
        P.real (⋂ i ∈ J, {ω | t < |X i ω|}) = p_n ^ k₀ := fun J hJ ↦ by
      have hcard : J.card = k₀ := (Finset.mem_powersetCard.mp hJ).2
      have hpre : (⋂ i ∈ J, {ω | t < |X i ω|}) = ⋂ i ∈ J, X i ⁻¹' {y : ℝ | t < |y|} := rfl
      rw [measureReal_def, hpre, hindep.measure_inter_preimage_eq_mul J (fun _ _ ↦ hm_set),
        ENNReal.toReal_prod]
      have hterm : ∀ i ∈ J, (P (X i ⁻¹' {y : ℝ | t < |y|})).toReal = p_n := fun i _ ↦ by
        have heq := (hid i).measure_mem_eq hm_set
        exact congrArg ENNReal.toReal heq
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
    calc P.real {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
            (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧ t < |X i ω|)).card}
        ≤ P.real (⋃ J ∈ S_large.powersetCard k₀, ⋂ i ∈ J, {ω | t < |X i ω|}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ J ∈ S_large.powersetCard k₀, P.real (⋂ i ∈ J, {ω | t < |X i ω|}) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _J ∈ S_large.powersetCard k₀, p_n ^ k₀ := Finset.sum_congr rfl hprod_meas
      _ = ((S_large.card.choose k₀ : ℕ) : ℝ) * p_n ^ k₀ := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ (S_large.card : ℝ) ^ k₀ * p_n ^ k₀ := by
          gcongr
          exact_mod_cast Nat.choose_le_pow S_large.card k₀
      _ = ((S_large.card : ℝ) * p_n) ^ k₀ := by rw [mul_pow]
      _ ≤ ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (2 * A) *
            (M_r * (K * Real.log (n : ℝ)) ^ r / (n : ℝ))) ^ k₀ := by
          gcongr
      _ = c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-((k₀ : ℝ) * (1 - δ))) := by
          have hlog_pow : (Real.log (n : ℝ)) ^ (2 * A) * (K * Real.log (n : ℝ)) ^ r =
              K ^ r * (Real.log (n : ℝ)) ^ (2 * (A : ℝ) + r) := by
            rw [Real.mul_rpow hK.le hlog_pos.le, ← Real.rpow_natCast (Real.log (n : ℝ)) (2 * A)]
            push_cast
            rw [← mul_assoc, mul_comm _ (K ^ r), mul_assoc, ← Real.rpow_add hlog_pos]
          have hpow_n : (n : ℝ) ^ δ / (n : ℝ) = (n : ℝ) ^ (-(1 - δ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
            ring_nf
          have hinner : (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (2 * A) *
              (M_r * (K * Real.log (n : ℝ)) ^ r / (n : ℝ)) =
              (M_r * K ^ r) * (Real.log (n : ℝ)) ^ (2 * (A : ℝ) + r) *
                (n : ℝ) ^ (-(1 - δ)) := by
            calc (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ (2 * A) *
                  (M_r * (K * Real.log (n : ℝ)) ^ r / (n : ℝ))
                = ((n : ℝ) ^ δ / (n : ℝ)) * M_r *
                    ((Real.log (n : ℝ)) ^ (2 * A) * (K * Real.log (n : ℝ)) ^ r) := by ring
              _ = (n : ℝ) ^ (-(1 - δ)) * M_r *
                    (K ^ r * (Real.log (n : ℝ)) ^ (2 * (A : ℝ) + r)) := by
                    rw [hpow_n, hlog_pow]
              _ = _ := by ring
          rw [hinner, mul_pow, mul_pow,
            ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (2 * (A : ℝ) + r)) k₀,
            ← Real.rpow_mul hlog_pos.le,
            ← Real.rpow_natCast ((n : ℝ) ^ (-(1 - δ))) k₀,
            ← Real.rpow_mul hn_pos.le]
          have he1 : (2 * (A : ℝ) + r) * (k₀ : ℝ) = e_log := rfl
          have he2 : -(1 - δ) * (k₀ : ℝ) = -((k₀ : ℝ) * (1 - δ)) := by ring
          rw [he1, he2]
      _ ≤ (c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          have hlexp : -((k₀ : ℝ) * (1 - δ)) ≤ -(1 / 2 : ℝ) + -(3 / 2 : ℝ) := by linarith
          calc c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-((k₀ : ℝ) * (1 - δ)))
              ≤ c_const * (Real.log (n : ℝ)) ^ e_log *
                  (n : ℝ) ^ (-(1 / 2 : ℝ) + -(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hlexp)
                  (by positivity)
            _ = (c_const * (Real.log (n : ℝ)) ^ e_log * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [Real.rpow_add hn_pos]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := one_mul _
  have hsumm : Summable (fun n : ℕ ↦ P.real {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
      (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
      levelThreshold K δ n < |X i ω|)).card}) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).of_norm_bounded_eventually
      (Nat.cofinite_eq_atTop ▸ hstep.mono fun n hn ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hn)
  have htop : (∑' n : ℕ, P {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
      (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
      levelThreshold K δ n < |X i ω|)).card}) ≠ ⊤ := by
    rw [show (fun n : ℕ ↦ P {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
          (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
          levelThreshold K δ n < |X i ω|)).card}) =
        fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | k₀ ≤ ((Finset.range n).filter (fun i ↦
          (n : ℝ) ^ (-δ) / (Real.log (n : ℝ)) ^ A < |a n i| ∧
          levelThreshold K δ n < |X i ω|)).card}) from
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := ae_eventually_notMem htop
  exact hbc.mono fun _ hω ↦ hω.mono fun _ hn ↦ not_le.mp hn

end ExceedanceCounts

end Papers.arxiv_1505_07178
