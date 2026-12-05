module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fang, Wuyang Zhou, "An Effective
   Handover Analysis for the Randomly Distributed Heterogeneous Cellular Networks",
   arXiv:1501.01450 (v1), https://arxiv.org/abs/1501.01450. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_01450.Defs
public import Papers.arxiv_1501_01450.HandoverRateTheorem
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Handover Rate Corollaries, Reciprocity Scaling, and Residence-Time Distribution

Formalizes Section 4.4 (Corollaries 1–6, Eqs. (22)–(31)) and Section 7.4 (Eq. (51)) of Fang and
Zhou (`arXiv:1501.01450v1`):

* `handoverInnerIntegral_inv`: inversion symmetry `I(a) = a * I(1 / a)` for `a > 0`.
* `instantaneousHandoverRate_swap` and `avgHandoverRate_swap`: exact tier-exchange scaling
  `H_k^{m-n} = (α_n / α_m) * H_k^{n-m}` and `λ_h^{m-n} = (α_n / α_m) * λ_h^{n-m}` for the
  paper's Eq. (19)/(21) formulas (Section 7.4, Eq. (51)).
* `instantaneousHandoverRateGeneral_swap` and `corollary_01_general_reciprocity`: unconditional
  forward/reverse reciprocity `H_{k,gen}^{m-n} = H_{k,gen}^{n-m}` and
  `λ_{h,gen}^{m-n} = λ_{h,gen}^{n-m}` for all path-loss exponents `α_m, α_n > 2` once the missing
  `α_m / α_n` chain-rule factor from Sections 7.1–7.2 is restored.
* `corollary_01_repaired` and `corollary_01_counterexample`: forward/reverse handover reciprocity
  for Eq. (21) when `α_m = α_n` (Corollary 1) and a concrete two-tier counterexample when
  `α_1 ≠ α_2`.
* `corollary_02_homogeneous`: single-tier (`N = 1`) handover rate `4 √λ / π * f_u * S * E[v]`
  (Corollary 2, Eqs. (22)–(23)).
* `corollary_03_equal_path_loss`: equal path-loss exponent (`{α_n} = α`) reduction (Corollary 3,
  Eqs. (24)–(25)).
* `corollary_04_residence_time_pdf`, `corollary_04_survival_ode`, `corollary_04_cdf`, and
  `corollary_04_mean`: exponential residence-time distribution with rate `H_k^m / γ_m` and mean
  `γ_m / H_k^m` (Corollary 4, Eqs. (26)–(29)).
* `corollary_05_nonuniform_ue_density`, `corollary_05_uniform_special_case`,
  `corollary_06_tier_dependent_walking`, and `corollary_06_uniform_special_case`: tier-dependent
  UE spatial density (Corollary 5, Eq. (30)) and walking velocity (Corollary 6, Eq. (31))
  generalizations.
* `canonicalTwoTierModel_nonvacuous`: positivity and symmetry verification on the Section 5
  two-tier baseline network.

## Source correspondence

Formalizes Section 4.4 (Corollaries 1–6, Eqs. (22)–(31)) and Section 7.4 (Eq. (51)) of
`bmc_article.tex` (`arXiv:1501.01450v1`).
-/

public section

open Real Set MeasureTheory ProbabilityTheory Filter Topology intervalIntegral
open scoped BigOperators

namespace Papers.arxiv_1501_01450

section InnerIntegralInversion

private lemma mul_image_Ioo_min_inv {a : ℝ} (ha : 0 < a) :
    (fun w : ℝ ↦ a * w) '' Ioo 0 (min 1 (1 / a)) = Ioo 0 (min 1 a) := by
  ext z; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨hz0, hza⟩ ↦ ⟨z / a, ⟨div_pos hz0 ha, lt_min ?_ ?_⟩, mul_div_cancel₀ z ha.ne'⟩⟩
  · rintro ⟨w, ⟨hw0, hwm⟩, rfl⟩
    refine ⟨mul_pos ha hw0, lt_min ?_ ?_⟩
    · have h1 : a * w < a * (1 / a) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hwm (min_le_right 1 (1 / a))) ha
      rwa [mul_one_div_cancel ha.ne'] at h1
    · simpa only [mul_one] using
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hwm (min_le_left 1 (1 / a))) ha
  · rw [div_lt_one ha]; exact lt_of_lt_of_le hza (min_le_right 1 a)
  · rw [div_lt_div_iff_of_pos_right ha]; exact lt_of_lt_of_le hza (min_le_left 1 a)

private lemma handoverInnerKernel_mul_self {a w : ℝ} (ha : 0 < a) :
    handoverInnerKernel a (a * w) = handoverInnerKernel (1 / a) w := by
  rw [handoverInnerKernel_def, handoverInnerKernel_def, add_comm]
  congr 2
  · field_simp [ha.ne']
  · field_simp [ha.ne']

/-- Inversion scaling `handoverInnerIntegral a = a * handoverInnerIntegral (1 / a)` for `a > 0`,
obtained by the substitution `z = a * w` on `(0, min(1, 1/a))` (Section 7.4, Eq. (51)). -/
theorem handoverInnerIntegral_inv {a : ℝ} (ha : 0 < a) :
    handoverInnerIntegral a = a * handoverInnerIntegral (1 / a) := by
  rw [handoverInnerIntegral_def, handoverInnerIntegral_def, ← mul_image_Ioo_min_inv ha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w _ ↦ (by simpa using ((hasDerivAt_id w).const_mul a).hasDerivWithinAt))
      (mul_right_injective₀ ha.ne').injOn, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos ha, handoverInnerKernel_mul_self ha]

end InnerIntegralInversion

section ReciprocityAndCorollary1

private lemma distLowerBound_trans {N : ℕ} (M : HCNModel N)
    (m n i : Fin N) {x : ℝ} (hx : 0 < x) :
    distLowerBound M m i (distLowerBound M n m x) = distLowerBound M n i x := by
  set Pm := M.power m * M.bias m
  set Pn := M.power n * M.bias n
  set Pi := M.power i * M.bias i
  have hPm : 0 < Pm := M.power_bias_pos m
  have hPn : 0 < Pn := M.power_bias_pos n
  have hPi : 0 < Pi := M.power_bias_pos i
  rw [distLowerBound_def, distLowerBound_def, distLowerBound_def]
  change (Pi / Pm) ^ (1 / M.alpha i) *
      ((Pm / Pn) ^ (1 / M.alpha m) * x ^ (M.alpha n / M.alpha m)) ^ (M.alpha m / M.alpha i) =
    (Pi / Pn) ^ (1 / M.alpha i) * x ^ (M.alpha n / M.alpha i)
  have hpow1 : (1 / M.alpha m) * (M.alpha m / M.alpha i) = 1 / M.alpha i := by
    field_simp [M.alpha_ne_zero m, M.alpha_ne_zero i]
  have hpow2 : (M.alpha n / M.alpha m) * (M.alpha m / M.alpha i) = M.alpha n / M.alpha i := by
    field_simp [M.alpha_ne_zero m, M.alpha_ne_zero i]
  have hdiv : (Pi / Pm) * (Pm / Pn) = Pi / Pn := by
    field_simp [hPm.ne', hPn.ne']
  rw [mul_rpow (rpow_nonneg (div_pos hPm hPn).le _) (rpow_nonneg hx.le _),
    ← rpow_mul (div_pos hPm hPn).le, ← rpow_mul hx.le, hpow1, hpow2, ← mul_assoc,
    ← mul_rpow (div_pos hPi hPm).le (div_pos hPm hPn).le, hdiv]

private lemma distLowerBound_image_Ioi {N : ℕ} (M : HCNModel N) (n m : Fin N) :
    distLowerBound M n m '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext R; simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨x, hx, hR⟩ ↦ hR ▸ distLowerBound_pos M n m hx, fun hR ↦ ?_⟩
  refine ⟨distLowerBound M m n R, distLowerBound_pos M m n hR, ?_⟩
  rw [distLowerBound_trans M n m m hR, distLowerBound_self]

private lemma distLowerBound_injOn_Ioi {N : ℕ} (M : HCNModel N) (n m : Fin N) :
    InjOn (distLowerBound M n m) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have h1 := congr_arg (distLowerBound M m n) hxy
  rwa [distLowerBound_trans M m n n hx, distLowerBound_trans M m n n hy,
    distLowerBound_self, distLowerBound_self] at h1

private lemma hasDerivAt_distLowerBound {N : ℕ} (M : HCNModel N)
    (n m : Fin N) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (distLowerBound M n m)
      ((M.alpha n / M.alpha m) * (distLowerBound M n m x / x)) x := by
  set C := ((M.power m * M.bias m) / (M.power n * M.bias n)) ^ (1 / M.alpha m)
  set q := M.alpha n / M.alpha m
  have heq : distLowerBound M n m = fun t : ℝ ↦ C * t ^ q := by
    ext t; exact distLowerBound_def M n m t
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ C * t ^ q) (C * (q * x ^ (q - 1))) x :=
    (hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul C
  refine hd.congr_deriv ?_
  dsimp only
  rw [rpow_sub_one hx.ne']
  ring

/-- Exact tier-exchange scaling for instantaneous handover rates (Section 7.4, Eq. (51)):
changing variables `R_{mk} = R_{n,m}^{lb}(x)` introduces the Jacobian factor `α_n / α_m`, giving
`H_k^{m-n} = (α_n / α_m) * H_k^{n-m}` for Eq. (19). -/
theorem instantaneousHandoverRate_swap {N : ℕ} (M : HCNModel N) (m n : Fin N) (v : ℝ) :
    instantaneousHandoverRate M m n v =
      (M.alpha n / M.alpha m) * instantaneousHandoverRate M n m v := by
  rw [instantaneousHandoverRate_def, instantaneousHandoverRate_def]
  conv_lhs =>
    rw [← distLowerBound_image_Ioi M n m,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x hx ↦ (hasDerivAt_distLowerBound M n m hx).hasDerivWithinAt)
        (distLowerBound_injOn_Ioi M n m)]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (X := ℝ) (E := ℝ) measurableSet_Ioi fun x hx ↦ ?_
  rw [mem_Ioi] at hx
  have hL : 0 < distLowerBound M n m x := distLowerBound_pos M n m hx
  have hder_pos : 0 < (M.alpha n / M.alpha m) * (distLowerBound M n m x / x) :=
    mul_pos (div_pos (M.alpha_pos n) (M.alpha_pos m)) (div_pos hL hx)
  rw [smul_eq_mul, abs_of_pos hder_pos, distLowerBound_trans M m n n hx, distLowerBound_self]
  have hinv := handoverInnerIntegral_inv (div_pos hL hx)
  have h1 : 1 / (distLowerBound M n m x / x) = x / distLowerBound M n m x :=
    one_div_div (distLowerBound M n m x) x
  rw [hinv, h1]
  have hsum : ∑ i : Fin N, M.lambda i * (distLowerBound M m i (distLowerBound M n m x)) ^ 2 =
      ∑ i : Fin N, M.lambda i * (distLowerBound M n i x) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [distLowerBound_trans M m n i hx]
  rw [hsum]
  field_simp [hx.ne']

/-- Unconditional tier-exchange reciprocity for the repaired general unequal-`α` instantaneous
handover rate (Corollary 1, Section 7.4, Eq. (51)): restoring the `α_m / α_n` chain-rule factor
from Sections 7.1–7.2 cancels the `α_n / α_m` Jacobian in Eq. (51), yielding
`H_{k,gen}^{m-n} = H_{k,gen}^{n-m}` for all `m, n : Fin N` (even when `α_m ≠ α_n`). -/
theorem instantaneousHandoverRateGeneral_swap {N : ℕ} (M : HCNModel N) (m n : Fin N) (v : ℝ) :
    instantaneousHandoverRateGeneral M m n v = instantaneousHandoverRateGeneral M n m v := by
  rw [instantaneousHandoverRateGeneral_def, instantaneousHandoverRateGeneral_def]
  conv_lhs =>
    rw [← distLowerBound_image_Ioi M n m,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x hx ↦ (hasDerivAt_distLowerBound M n m hx).hasDerivWithinAt)
        (distLowerBound_injOn_Ioi M n m)]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (X := ℝ) (E := ℝ) measurableSet_Ioi fun x hx ↦ ?_
  rw [mem_Ioi] at hx
  have hL : 0 < distLowerBound M n m x := distLowerBound_pos M n m hx
  have hder_pos : 0 < (M.alpha n / M.alpha m) * (distLowerBound M n m x / x) :=
    mul_pos (div_pos (M.alpha_pos n) (M.alpha_pos m)) (div_pos hL hx)
  rw [smul_eq_mul, abs_of_pos hder_pos, distLowerBound_trans M m n n hx, distLowerBound_self]
  have hinv := handoverInnerIntegral_inv hder_pos
  have h1 : 1 / ((M.alpha n / M.alpha m) * (distLowerBound M n m x / x)) =
      (M.alpha m / M.alpha n) * (x / distLowerBound M n m x) := by
    field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hL.ne', hx.ne']
  rw [hinv, h1]
  have hsum : ∑ i : Fin N, M.lambda i * (distLowerBound M m i (distLowerBound M n m x)) ^ 2 =
      ∑ i : Fin N, M.lambda i * (distLowerBound M n i x) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [distLowerBound_trans M m n i hx]
  rw [hsum]
  field_simp [M.alpha_ne_zero m, M.alpha_ne_zero n, hx.ne']

/-- Unconditional Corollary 1 reciprocity for the repaired general unequal-`α` average handover
arrival rate: `λ_{h,gen}^{m-n} = λ_{h,gen}^{n-m}` holds for all tiers `m, n : Fin N` regardless of
whether `α_m = α_n`. -/
theorem corollary_01_general_reciprocity {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    avgHandoverRateTierGeneral M m n f_u S f_v = avgHandoverRateTierGeneral M n m f_u S f_v := by
  rw [← avgHandoverRateTierGeneral_eq_integral, ← avgHandoverRateTierGeneral_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [instantaneousHandoverRateGeneral_swap]

/-- Exact tier-exchange scaling for average handover arrival rates (Section 7.4, Eq. (51)):
`λ_h^{m-n} = (α_n / α_m) * λ_h^{n-m}` for Eq. (21). -/
theorem avgHandoverRate_swap {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    avgHandoverRateTier M m n f_u S f_v =
      (M.alpha n / M.alpha m) * avgHandoverRateTier M n m f_u S f_v := by
  rw [← avgHandoverRateTier_eq_integral, ← avgHandoverRateTier_eq_integral,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [instantaneousHandoverRate_swap]; ring

/-- Repaired Corollary 1 (for Eq. (21)): forward and reverse handover arrival rates between
tiers `m` and `n` are equal whenever both tiers share the same path-loss exponent `α_m = α_n`. -/
theorem corollary_01_repaired {N : ℕ} (M : HCNModel N)
    {m n : Fin N} (hα : M.alpha m = M.alpha n) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    avgHandoverRateTier M m n f_u S f_v = avgHandoverRateTier M n m f_u S f_v := by
  rw [avgHandoverRate_swap, hα, div_self (M.alpha_ne_zero n), one_mul]

/-- Concrete two-tier HCN model with unequal path-loss exponents (`α₁ = 3`, `α₂ = 4`) and unit
densities, transmit powers, and bias factors, used to witness the failure of unconditional
reciprocity when `α₁ ≠ α₂`. -/
noncomputable def asymmetricAlphaCounterexampleModel : HCNModel 2 where
  lambda := ![1, 1]
  power := ![1, 1]
  alpha := ![3, 4]
  bias := ![1, 1]
  refLoss := 1
  refDist := 1
  lambda_pos i := by fin_cases i <;> norm_num
  power_pos i := by fin_cases i <;> norm_num
  alpha_gt_two i := by fin_cases i <;> norm_num
  bias_pos i := by fin_cases i <;> norm_num
  refLoss_pos := by norm_num
  refDist_pos := by norm_num

private lemma integral_Ioi_uniform_unit_speed :
    ∫ v in Ioi (0 : ℝ), v * (if v ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0) = 1 / 2 := by
  have hcongr : EqOn (fun v : ℝ ↦ v * (if v ∈ Icc (0 : ℝ) 1 then (1 : ℝ) else 0))
      ((Ioc (0 : ℝ) 1).indicator id) (Ioi (0 : ℝ)) := by
    intro v hv; rw [mem_Ioi] at hv
    by_cases hv1 : v ≤ 1
    · have h1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.le, hv1⟩
      have h2 : v ∈ Ioc (0 : ℝ) 1 := ⟨hv, hv1⟩
      simp [h1, h2]
    · have h1 : v ∉ Icc (0 : ℝ) 1 := fun h ↦ hv1 h.2
      have h2 : v ∉ Ioc (0 : ℝ) 1 := fun h ↦ hv1 h.2
      simp [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [id_eq, integral_id]
  norm_num

/-- Counterexample to unconditional Corollary 1 (for Eq. (21)): on
`asymmetricAlphaCounterexampleModel` (`α₁ = 3`, `α₂ = 4`) with uniform speed density `1_{[0,1]}`
(mean speed `1/2`), `λ_h^{1-2} = (4/3) λ_h^{2-1} ≠ λ_h^{2-1}`. -/
theorem corollary_01_counterexample :
    avgHandoverRateTier asymmetricAlphaCounterexampleModel 0 1 1 1
        (fun v ↦ if v ∈ Icc 0 1 then 1 else 0) ≠
      avgHandoverRateTier asymmetricAlphaCounterexampleModel 1 0 1 1
        (fun v ↦ if v ∈ Icc 0 1 then 1 else 0) := by
  set M := asymmetricAlphaCounterexampleModel
  set f_v : ℝ → ℝ := fun v ↦ if v ∈ Icc 0 1 then 1 else 0
  have hpos_inst : 0 < instantaneousHandoverRate M 1 0 1 :=
    instantaneousHandoverRate_pos M 1 0 zero_lt_one
  have hpos_avg : 0 < avgHandoverRateTier M 1 0 1 1 f_v := by
    rw [avgHandoverRateTier_def, integral_Ioi_uniform_unit_speed]
    rw [instantaneousHandoverRate_def] at hpos_inst
    linarith [show (1 : ℝ) * 1 * (1 / 2) *
      (8 * M.lambda 0 * M.lambda 1 * ∫ R in Ioi (0 : ℝ),
        handoverInnerIntegral (R / distLowerBound M 1 0 R) * (distLowerBound M 1 0 R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin 2, M.lambda i * (distLowerBound M 1 i R) ^ 2)) =
      (1 / 2) * (8 * M.lambda 0 * M.lambda 1 * 1 * ∫ R in Ioi (0 : ℝ),
        handoverInnerIntegral (R / distLowerBound M 1 0 R) * (distLowerBound M 1 0 R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin 2, M.lambda i * (distLowerBound M 1 i R) ^ 2)) by ring]
  have hswap := avgHandoverRate_swap M 0 1 1 1 f_v
  have hα0 : M.alpha 0 = 3 := rfl
  have hα1 : M.alpha 1 = 4 := rfl
  rw [hα0, hα1] at hswap
  linarith

end ReciprocityAndCorollary1

section Corollaries2And3

private lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 2) * R)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlo := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).trans_tendsto hexp
  refine hlo.congr' (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun R _ ↦ ?_)
  dsimp only
  rw [rpow_one]

private lemma integral_sq_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ R in Ioi (0 : ℝ), R ^ 2 * Real.exp (-b * R ^ 2) = Real.sqrt (Real.pi / b) / (4 * b) := by
  set F : ℝ → ℝ := fun R ↦ -(1 / (2 * b)) * R * Real.exp (-b * R ^ 2)
  set F' : ℝ → ℝ := fun R ↦
    R ^ 2 * Real.exp (-b * R ^ 2) - (1 / (2 * b)) * Real.exp (-b * R ^ 2)
  have hderiv : ∀ R ∈ Ici (0 : ℝ), HasDerivAt F (F' R) R := by
    intro R _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * b)) * t) (-(1 / (2 * b))) R := by
      simpa using (hasDerivAt_id R).const_mul (-(1 / (2 * b)))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
        (Real.exp (-b * R ^ 2) * (-b * (2 * R))) R := by
      convert (((hasDerivAt_pow 2 R).const_mul (-b)).exp) using 1; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']; field_simp [hb.ne']; ring
  have hint1 : IntegrableOn (fun R : ℝ ↦ R ^ 2 * Real.exp (-b * R ^ 2)) (Ioi (0 : ℝ)) := by
    simpa only [rpow_two] using integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hint2 : IntegrableOn (fun R : ℝ ↦ (1 / (2 * b)) * Real.exp (-b * R ^ 2)) (Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq hb).integrableOn.const_mul (1 / (2 * b))
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_zero, mul_assoc] using
      (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-(1 / (2 * b)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) ht
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_sub hint1 hint2, MeasureTheory.integral_const_mul,
    integral_gaussian_Ioi b] at hftc
  linarith [show (1 / (2 * b)) * (Real.sqrt (Real.pi / b) / 2) =
    Real.sqrt (Real.pi / b) / (4 * b) by ring]

/-- Corollary 2 (Eqs. (22)–(23)): in a single-tier (`N = 1`) homogeneous HCN with BS intensity
`λ`, the total average handover arrival rate is `(4 √λ / π) f_u S ∫_0^∞ v f_v(v) dv`. -/
theorem corollary_02_homogeneous (M : HCNModel 1) {lam : ℝ} (hlam : M.lambda 0 = lam)
    (f_u S : ℝ) (f_v : ℝ → ℝ) :
    totalAvgHandoverRate M f_u S f_v =
      (4 * Real.sqrt lam / Real.pi) * f_u * S * ∫ v in Ioi (0 : ℝ), v * f_v v := by
  have hlam_pos : 0 < lam := hlam ▸ M.lambda_pos 0
  rw [totalAvgHandoverRate_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.sum_singleton, avgHandoverRateTier_def, hlam]
  have hcongr : EqOn
      (fun R : ℝ ↦
        handoverInnerIntegral (R / distLowerBound M 0 0 R) * (distLowerBound M 0 0 R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin 1, M.lambda i * (distLowerBound M 0 i R) ^ 2))
      (fun R : ℝ ↦ 2 * (R ^ 2 * Real.exp (-(Real.pi * lam) * R ^ 2))) (Ioi (0 : ℝ)) := by
    intro R (hR : 0 < R); dsimp only
    simp [div_self hR.ne', handoverInnerIntegral_one, hlam, ← mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_sq_mul_exp_neg_mul_sq_Ioi (mul_pos Real.pi_pos hlam_pos)]
  have hsqrt : Real.sqrt (Real.pi / (Real.pi * lam)) = 1 / Real.sqrt lam := by
    rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsqrt]
  have hlam_sq : lam ^ 2 = (Real.sqrt lam) ^ 4 := by
    calc lam ^ 2 = ((Real.sqrt lam) ^ 2) ^ 2 := by rw [Real.sq_sqrt hlam_pos.le]
      _ = (Real.sqrt lam) ^ 4 := by ring
  calc f_u * S * (∫ v in Ioi (0 : ℝ), v * f_v v) *
        (8 * lam * lam * (2 * (1 / Real.sqrt lam / (4 * (Real.pi * lam)))))
      = (4 * lam ^ 2 / (Real.pi * lam * Real.sqrt lam)) * f_u * S *
          ∫ v in Ioi (0 : ℝ), v * f_v v := by
        field_simp [Real.pi_ne_zero, hlam_pos.ne', (Real.sqrt_pos.mpr hlam_pos).ne']
        ring
    _ = (4 * Real.sqrt lam / Real.pi) * f_u * S * ∫ v in Ioi (0 : ℝ), v * f_v v := by
        rw [hlam_sq]
        field_simp [Real.pi_ne_zero, hlam_pos.ne', (Real.sqrt_pos.mpr hlam_pos).ne']
        rw [Real.sq_sqrt hlam_pos.le]

/-- Corollary 3 (Eqs. (24)–(25)): when all tiers share a common path-loss exponent `{α_i} = α`,
letting `β_i = ((P_i B_i) / (P_m B_m))^{1/α}`, the tier-to-tier average handover arrival rate
simplifies in closed form via
`handoverInnerIntegral (1 / β_n) * β_n ^ 2 = β_n * handoverInnerIntegral (β_n)`. -/
theorem corollary_03_equal_path_loss {N : ℕ} (M : HCNModel N)
    {α : ℝ} (hα : ∀ i : Fin N, M.alpha i = α)
    (m n : Fin N) (f_u S : ℝ) (f_v : ℝ → ℝ) :
    let β : Fin N → ℝ := fun i ↦ ((M.power i * M.bias i) / (M.power m * M.bias m)) ^ (1 / α)
    avgHandoverRateTier M m n f_u S f_v =
      (2 * M.lambda n * M.lambda m * β n * f_u * S /
        (Real.pi * (∑ i : Fin N, M.lambda i * β i ^ 2) ^ ((3 : ℝ) / 2))) *
        (∫ v in Ioi (0 : ℝ), v * f_v v) * handoverInnerIntegral (β n) := by
  dsimp only
  set β : Fin N → ℝ := fun i ↦ ((M.power i * M.bias i) / (M.power m * M.bias m)) ^ (1 / α)
  have hα_pos : 0 < α := hα m ▸ M.alpha_pos m
  have hβ_pos : ∀ i : Fin N, 0 < β i := fun i ↦
    Real.rpow_pos_of_pos (div_pos (M.power_bias_pos i) (M.power_bias_pos m)) _
  have hβ_m : β m = 1 := by
    simp only [β, div_self (M.power_bias_pos m).ne', Real.one_rpow]
  have hdist : ∀ (i : Fin N) {R : ℝ}, 0 < R → distLowerBound M m i R = β i * R := by
    intro i R hR
    rw [distLowerBound_def, hα i, hα m, div_self hα_pos.ne', Real.rpow_one]
  set S_β := ∑ i : Fin N, M.lambda i * β i ^ 2
  have hS_pos : 0 < S_β := by
    have hm_le := Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (M.lambda_pos i).le (sq_nonneg (β i))) (Finset.mem_univ m)
    rw [hβ_m, one_pow, mul_one] at hm_le
    exact lt_of_lt_of_le (M.lambda_pos m) hm_le
  rw [avgHandoverRateTier_def]
  have hcongr : EqOn
      (fun R : ℝ ↦
        handoverInnerIntegral (R / distLowerBound M m n R) * (distLowerBound M m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2))
      (fun R : ℝ ↦
        (β n * handoverInnerIntegral (β n)) * (R ^ 2 * Real.exp (-(Real.pi * S_β) * R ^ 2)))
      (Ioi (0 : ℝ)) := by
    intro R (hR : 0 < R); dsimp only
    have hdivR : R / (β n * R) = 1 / β n := by field_simp [hR.ne', (hβ_pos n).ne']
    rw [hdist n hR, hdivR]
    have hinv : handoverInnerIntegral (1 / β n) =
        (1 / β n) * handoverInnerIntegral (β n) := by
      simpa only [one_div_div, div_one] using
        handoverInnerIntegral_inv (one_div_pos.mpr (hβ_pos n))
    rw [hinv]
    have hsum : ∑ i : Fin N, M.lambda i * (distLowerBound M m i R) ^ 2 = S_β * R ^ 2 := by
      simp_rw [hdist _ hR]
      calc ∑ i : Fin N, M.lambda i * (β i * R) ^ 2
          = ∑ i : Fin N, (M.lambda i * β i ^ 2) * R ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = S_β * R ^ 2 := (Finset.sum_mul _ _ _).symm
    rw [hsum]
    field_simp [(hβ_pos n).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_sq_mul_exp_neg_mul_sq_Ioi (mul_pos Real.pi_pos hS_pos)]
  have hsqrt : Real.sqrt (Real.pi / (Real.pi * S_β)) = 1 / Real.sqrt S_β := by
    rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hpow : S_β ^ ((3 : ℝ) / 2) = S_β * Real.sqrt S_β := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hS_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hsqrt, hpow]
  dsimp only [β]
  field_simp [Real.pi_ne_zero, hS_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']; ring

end Corollaries2And3

section Corollary4ResidenceTime

private lemma tendsto_add_mul_exp_neg_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ -(t + 1 / r) * Real.exp (-r * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hinv := (tendsto_exp_mul_div_rpow_atTop 1 r hr).inv_tendsto_atTop
    refine hinv.congr' (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun t _ ↦ ?_)
    simp only [Pi.inv_apply, rpow_one, div_eq_mul_inv, mul_inv_rev, inv_inv, ← Real.exp_neg,
      neg_mul]
  have h2 : Tendsto (fun t : ℝ ↦ (1 / r) * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    simpa only [mul_zero] using hexp.const_mul (1 / r)
  have hsum := (h1.add h2).neg
  rw [add_zero, neg_zero] at hsum
  refine hsum.congr fun t ↦ by ring

private lemma integral_mul_exp_rate_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t * (r * Real.exp (-r * t)) = 1 / r := by
  set F : ℝ → ℝ := fun t ↦ -(t + 1 / r) * Real.exp (-r * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * (r * Real.exp (-r * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1 / r)) (-1) t :=
      ((hasDerivAt_id t).add_const (1 / r)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (Real.exp (-r * t) * (-r)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-r)).exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hr.ne']; ring
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * (r * Real.exp (-r * t)) := fun t ht ↦
    mul_nonneg (mem_Ioi.mp ht).le (mul_nonneg hr.le (Real.exp_pos _).le)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg (tendsto_add_mul_exp_neg_atTop hr)]
  simp [F]

/-- Corollary 4 (Eq. (26)): for a UE moving at constant speed `v > 0` in a non-empty network,
the residence-time density in a tier-`m` BS coverage equals
`(H_k^m / γ_m) exp(-(H_k^m / γ_m) t)` for `t ≥ 0`. -/
theorem corollary_04_residence_time_pdf {N : ℕ} (M : HCNModel N)
    (m : Fin N) (v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    residenceTimePDF M m v t =
      (totalInstantaneousHandoverRate M m v / tierAssocProb M m) *
        Real.exp (-(totalInstantaneousHandoverRate M m v / tierAssocProb M m) * t) := by
  simp [residenceTimePDF_def, exponentialPDFReal, gammaPDFReal, ht, neg_mul]

/-- Corollary 4 survival ODE (Eq. (28)): the tier-`m` association survival function
`P_{a,k}(t) = γ_m exp(-(H_k^m / γ_m) t)` solves `dP_{a,k}/dt = -(H_k^m / γ_m) P_{a,k}(t)` with
initial value `P_{a,k}(0) = γ_m`. -/
theorem corollary_04_survival_ode {N : ℕ} (M : HCNModel N) (m : Fin N) (v : ℝ) :
    let rate := totalInstantaneousHandoverRate M m v / tierAssocProb M m
    let P_surv : ℝ → ℝ := fun t ↦ tierAssocProb M m * Real.exp (-rate * t)
    (∀ t : ℝ, HasDerivAt P_surv (-rate * P_surv t) t) ∧ P_surv 0 = tierAssocProb M m := by
  dsimp only
  set rate := totalInstantaneousHandoverRate M m v / tierAssocProb M m
  refine ⟨fun t ↦ ?_, by simp⟩
  have hd := (((hasDerivAt_id t).const_mul (-rate)).exp).const_mul (tierAssocProb M m)
  refine hd.congr_deriv ?_
  dsimp only [id_eq]
  ring

/-- Corollary 4 cumulative distribution function (Eqs. (26)–(29)): the residence time
distribution `ProbabilityTheory.expMeasure (H_k^m / γ_m)` has CDF
`1 - exp(-(H_k^m / γ_m) t)` for `t ≥ 0` and `0` for `t < 0`. -/
theorem corollary_04_cdf {N : ℕ} [NeZero N] (M : HCNModel N)
    (m : Fin N) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    let rate := totalInstantaneousHandoverRate M m v / tierAssocProb M m
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure rate) t =
      if 0 ≤ t then 1 - Real.exp (-rate * t) else 0 := by
  dsimp only
  have hrate : 0 < totalInstantaneousHandoverRate M m v / tierAssocProb M m :=
    div_pos (totalInstantaneousHandoverRate_pos M m hv) (tierAssocProb_pos M m)
  rw [cdf_expMeasure_eq hrate t]
  simp [neg_mul]

/-- Corollary 4 mean residence time (Eq. (26)): the expected residence time
`∫_0^∞ t f(T_r^m) dt` in a tier-`m` BS equals `γ_m / H_k^m`. -/
theorem corollary_04_mean {N : ℕ} [NeZero N] (M : HCNModel N)
    (m : Fin N) {v : ℝ} (hv : 0 < v) :
    ∫ t in Ioi (0 : ℝ), t * residenceTimePDF M m v t =
      tierAssocProb M m / totalInstantaneousHandoverRate M m v := by
  set rate := totalInstantaneousHandoverRate M m v / tierAssocProb M m
  have hrate : 0 < rate :=
    div_pos (totalInstantaneousHandoverRate_pos M m hv) (tierAssocProb_pos M m)
  have hcongr : EqOn (fun t : ℝ ↦ t * residenceTimePDF M m v t)
      (fun t : ℝ ↦ t * (rate * Real.exp (-rate * t))) (Ioi (0 : ℝ)) := by
    intro t ht; dsimp only; rw [corollary_04_residence_time_pdf M m v (mem_Ioi.mp ht).le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_exp_rate_Ioi hrate,
    one_div_div]

end Corollary4ResidenceTime

section Corollaries5And6AndNonvacuity

/-- Corollary 5 (Eq. (30)): when UEs have tier-dependent spatial densities `{f_{m,u}}`,
conditioning on tier-`m` admission (`H_k^{m-n} / γ_m`) over expected tier-`m` coverage area
`S γ_m` yields the tier-to-tier handover arrival rate `λ_h^{m-n}({f_{m,u}})`. -/
theorem corollary_05_nonuniform_ue_density {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_tier_u : Fin N → ℝ) (S : ℝ) (f_v : ℝ → ℝ) :
    heteroDensityHandoverRateTier M m n f_tier_u S f_v =
      (instantaneousHandoverRate M m n 1 / tierAssocProb M m) *
        (f_tier_u m * S * tierAssocProb M m) * ∫ v in Ioi (0 : ℝ), v * f_v v := by
  rw [heteroDensityHandoverRateTier_def, avgHandoverRateTier_def, instantaneousHandoverRate_def]
  have hγ : tierAssocProb M m ≠ 0 := (tierAssocProb_pos M m).ne'
  field_simp [hγ]

/-- Uniform-density specialization of Corollary 5 (Eq. (30)): when `f_{m,u} = f_u` for every
tier `m`, `heteroDensityTotalHandoverRate` reduces to `totalAvgHandoverRate`. -/
theorem corollary_05_uniform_special_case {N : ℕ} (M : HCNModel N)
    (f_u S : ℝ) (f_v : ℝ → ℝ) :
    heteroDensityTotalHandoverRate M (fun _ ↦ f_u) S f_v = totalAvgHandoverRate M f_u S f_v := by
  simp only [heteroDensityTotalHandoverRate_def, heteroDensityHandoverRateTier_def,
    totalAvgHandoverRate_def]

/-- Corollary 6 (Eq. (31)): when UEs have tier-dependent walking speed distributions
`{f_{m,v}(v)}`, `λ_h^{m-n}({f_{m,v}})` depends only on the tier-`m` speed density `f_{m,v}`
through `∫_0^∞ v f_{m,v}(v) dv`. -/
theorem corollary_06_tier_dependent_walking {N : ℕ} (M : HCNModel N)
    (m n : Fin N) (f_u S : ℝ) (f_tier_v : Fin N → ℝ → ℝ) :
    heteroVelocityHandoverRateTier M m n f_u S f_tier_v =
      f_u * S * (∫ v in Ioi (0 : ℝ), v * f_tier_v m v) * instantaneousHandoverRate M m n 1 := by
  rw [heteroVelocityHandoverRateTier_def, avgHandoverRateTier_def, instantaneousHandoverRate_def]
  ring

/-- Uniform-walking specialization of Corollary 6 (Eq. (31)): when `f_{m,v} = f_v` for every
tier `m`, `heteroVelocityTotalHandoverRate` reduces to `totalAvgHandoverRate`. -/
theorem corollary_06_uniform_special_case {N : ℕ} (M : HCNModel N)
    (f_u S : ℝ) (f_v : ℝ → ℝ) :
    heteroVelocityTotalHandoverRate M f_u S (fun _ ↦ f_v) = totalAvgHandoverRate M f_u S f_v := by
  simp only [heteroVelocityTotalHandoverRate_def, heteroVelocityHandoverRateTier_def,
    totalAvgHandoverRate_def]

private lemma integral_Ioi_uniform_ten_speed :
    ∫ v in Ioi (0 : ℝ), v * (if v ∈ Icc (0 : ℝ) 10 then (1 / 10 : ℝ) else 0) = 5 := by
  have hcongr : EqOn (fun v : ℝ ↦ v * (if v ∈ Icc (0 : ℝ) 10 then (1 / 10 : ℝ) else 0))
      ((Ioc (0 : ℝ) 10).indicator (fun v : ℝ ↦ (1 / 10 : ℝ) * v)) (Ioi (0 : ℝ)) := by
    intro v hv; rw [mem_Ioi] at hv
    by_cases hv10 : v ≤ 10
    · have h1 : v ∈ Icc (0 : ℝ) 10 := ⟨hv.le, hv10⟩
      have h2 : v ∈ Ioc (0 : ℝ) 10 := ⟨hv, hv10⟩
      simp [h1, h2, mul_comm]
    · have h1 : v ∉ Icc (0 : ℝ) 10 := fun h ↦ hv10 h.2
      have h2 : v ∉ Ioc (0 : ℝ) 10 := fun h ↦ hv10 h.2
      simp [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Non-vacuity witness on `canonicalTwoTierModel` (Section 5 baseline parameters with
`f_u = 100`, `S = 1`, and uniform UE speed on `[0, 10]`): the total average handover arrival rate
is strictly positive and forward/reverse inter-tier handover rates agree (`α₁ = α₂ = 3.5`). -/
theorem canonicalTwoTierModel_nonvacuous :
    0 < totalAvgHandoverRate canonicalTwoTierModel 100 1
        (fun v ↦ if v ∈ Icc 0 10 then 1 / 10 else 0) ∧
      avgHandoverRateTier canonicalTwoTierModel 0 1 100 1
          (fun v ↦ if v ∈ Icc 0 10 then 1 / 10 else 0) =
        avgHandoverRateTier canonicalTwoTierModel 1 0 100 1
          (fun v ↦ if v ∈ Icc 0 10 then 1 / 10 else 0) := by
  refine ⟨?_, corollary_01_repaired canonicalTwoTierModel (m := 0) (n := 1) rfl 100 1 _⟩
  rw [totalAvgHandoverRate_def]
  refine Finset.sum_pos (fun m _ ↦ Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  have hpos_inst : 0 < instantaneousHandoverRate canonicalTwoTierModel m n 1 :=
    instantaneousHandoverRate_pos canonicalTwoTierModel m n zero_lt_one
  rw [avgHandoverRateTier_def, integral_Ioi_uniform_ten_speed]
  rw [instantaneousHandoverRate_def] at hpos_inst
  linarith [show (100 : ℝ) * 1 * 5 *
    (8 * canonicalTwoTierModel.lambda n * canonicalTwoTierModel.lambda m * ∫ R in Ioi (0 : ℝ),
      handoverInnerIntegral (R / distLowerBound canonicalTwoTierModel m n R) *
        (distLowerBound canonicalTwoTierModel m n R) ^ 2 *
        Real.exp (-Real.pi * ∑ i : Fin 2,
          canonicalTwoTierModel.lambda i * (distLowerBound canonicalTwoTierModel m i R) ^ 2)) =
    500 * (8 * canonicalTwoTierModel.lambda n * canonicalTwoTierModel.lambda m * 1 *
      ∫ R in Ioi (0 : ℝ),
        handoverInnerIntegral (R / distLowerBound canonicalTwoTierModel m n R) *
          (distLowerBound canonicalTwoTierModel m n R) ^ 2 *
          Real.exp (-Real.pi * ∑ i : Fin 2,
            canonicalTwoTierModel.lambda i *
              (distLowerBound canonicalTwoTierModel m i R) ^ 2)) by ring]

end Corollaries5And6AndNonvacuity

end Papers.arxiv_1501_01450
