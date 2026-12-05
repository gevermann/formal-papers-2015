module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_08185.Defs
public import Papers.arxiv_1512_08185.OverdampedStability
public import Papers.arxiv_1512_08185.FlowDensity
public import Papers.arxiv_1512_08185.ResonanceInstability
public import Papers.arxiv_1512_08185.SaddlePointInstability
public import Papers.arxiv_1512_08185.RestrictedStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Statement Discrepancy Disproofs and Standing-Hypothesis Non-Vacuity Witnesses

This module proves genuine-carrier refutations under standard Lean axioms for every quantitative
source discrepancy in `arXiv:1512.08185v1` (`main.tex`), together with concrete joint non-vacuity
witnesses inhabiting all standing and local hypotheses of the repaired stability and flow-density
theorems.

## Main declarations

### Statement discrepancy disproofs
- `Papers.arxiv_1512_08185.erratum_lemma_f_t_max`: refutes `|f(t)| ≤ max{c, a + b + c}` in
  Lemma 2 (`main.tex:660–669`) when `a < 0` (`a = -10, b = 10, c = 1, t = ln 2`).
- `Papers.arxiv_1512_08185.erratum_th_stability_4`: refutes `(1 - 2η)a ≤ I` and `0 < I` in
  Theorem 5 (`main.tex:456–474`) when the omitted `L^∞` leader bound fails.
- `Papers.arxiv_1512_08185.erratum_th_stability_5`: refutes the strict inequalities `(1 - η)d < I`
  and `S < (1 + η)d` in Theorem 6 (`main.tex:483–501`) on stationary flow.
- `Papers.arxiv_1512_08185.erratum_lemma_q_k_system`: refutes Lemma 3 under the stated condition
  `√2 ≤ α ≤ 2ω` (`main.tex:836`) at `α = 2, ω = 10`.
- `Papers.arxiv_1512_08185.erratum_th_instab_1`: refutes the `k ≥ 0` initial-velocity equality in
  Theorem 7, Equation (19) (`main.tex:522`) at `k = 0`.
- `Papers.arxiv_1512_08185.erratum_th_instab_2`: refutes both the additive and normalized-ratio
  ray asymptotics using the paper's stated `(c, φ_0)` in Theorem 8
  (`main.tex:537–557, 1170, 1316, 1323–1328`).
- `Papers.arxiv_1512_08185.erratum_lemma_f_mu`: refutes `f(μ) > 0` at the boundary `α = √2 ω`
  in Lemma 6 (`main.tex:1337–1342`), where `f(μ) < 0` for all `μ > 1 / τ`.

### Standing-hypothesis non-vacuity witnesses
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_1`
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_2_part1`
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_2_part2`
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_3`
- `Papers.arxiv_1512_08185.nonvacuity_remark_th3`
- `Papers.arxiv_1512_08185.nonvacuity_corollary_th3`
- `Papers.arxiv_1512_08185.nonvacuity_remark_general_stab`
- `Papers.arxiv_1512_08185.nonvacuity_th_dens`
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_4`
- `Papers.arxiv_1512_08185.nonvacuity_th_stability_5`

## Source correspondence

Corresponds to `README.md` (`## Formalization Notes`, Subsections 1.1–1.7) for
`arXiv:1512.08185v1` (`main.tex`), and verifies non-vacuity of the repaired theorems from
Sections 2–4.

## Formalization Notes

All seven disproofs in this file document and refute the literal statement discrepancies listed
in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology MeasureTheory Real

/-! ### Exponential Integrability and Derivative Helpers -/

private lemma integrableOn_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ici 0) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

private lemma integral_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) :
    ∫ t in Ici (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -(1 / c) * Real.exp (-c * s)) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id' t).const_mul (-c)
    convert h1.exp.const_mul (-(1 / c)) using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun s : ℝ ↦ -(1 / c) * Real.exp (-c * s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ ↦ -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (tendsto_exp_atBot.comp ht).const_mul (-(1 / c))
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at hI
  exact hI

private lemma tsum_ite_eq_single_abs {f : ℕ → ℝ} (hzero : ∀ m : ℕ, m ≠ 0 → f m = 0) :
    Summable (fun m : ℕ ↦ |f m|) ∧ ∑' m : ℕ, |f m| = |f 0| := by
  have hsumm : Summable (fun m : ℕ ↦ |f m|) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      rw [abs_eq_zero]
      exact hzero m (by simpa using hm)
  refine ⟨hsumm, ?_⟩
  rw [tsum_eq_single 0 fun m hm ↦ by rw [hzero m hm, abs_zero]]

private lemma derivWithin_eq_of_hasDerivAt {f f' : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    EqOn (derivWithin f (Ici 0)) f' (Ici 0) :=
  fun t ht ↦ (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-! ### Statement Discrepancy Disproofs -/

/-- Formalization Note 1.1 (Lemma 2, `main.tex:660–669`): `|f(t)| ≤ max{c, a + b + c}` fails
for negative `a` (even with `b, c > 0` and `a + b + c ≥ 0`), witnessed by `a = -10, b = 10,
c = 1, λ_+ = -1, λ_- = -2, t = ln 2`. -/
theorem erratum_lemma_f_t_max :
    ¬ ∀ a b c lamMinus lamPlus : ℝ,
      0 < b → 0 < c → 0 ≤ a + b + c → lamMinus < lamPlus → lamPlus < 0 →
      ∀ t, 0 ≤ t →
        |a * Real.exp (lamPlus * t) + b * Real.exp (lamMinus * t) + c| ≤ max c (a + b + c) := by
  intro hall
  have h := hall (-10) 10 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Real.log 2) (Real.log_nonneg (by norm_num))
  have he1 : Real.exp ((-1 : ℝ) * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have he2 : Real.exp ((-2 : ℝ) * Real.log 2) = 1 / 4 := by
    rw [show (-2 : ℝ) * Real.log 2 = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  rw [he1, he2] at h
  norm_num at h

/-- Formalization Note 1.2 (Theorem 5, `main.tex:456–474`): without an additional `L^∞`
bound on `z_0(t) - v t`, both `(1 - 2η)a ≤ I` and collision-freeness `0 < I` fail at `k = 1,
t = 0` even when `0 < ω`, `√2 ω ≤ α ≤ 2ω`, `0 < d`, `0 < v`, `z_0 ∈ C^2`, and
`θ + β v / (a ω) + σ < 1 / 4`. -/
theorem erratum_th_stability_4 :
    ∃ (α ω d v σ θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ √2 * ω ≤ α ∧ α ≤ 2 * ω ∧ 0 < d ∧ 0 < v ∧
      0 ≤ σ ∧ 0 ≤ θ ∧ 0 ≤ β ∧
      IsTrafficSolution α ω d z ∧ IsC2OnIci (z 0) ∧
      IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume ∧
      ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| = σ * eqSpacing α ω d v ∧
      Summable (fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|) ∧
      ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
        θ * eqSpacing α ω d v ∧
      Summable (fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|) ∧
      ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v ∧
      θ + β * v / (eqSpacing α ω d v * ω) + σ < 1 / 4 ∧
      (let a := eqSpacing α ω d v
       let η := 2 * (θ + β * v / (a * ω) + σ)
       ¬ (((1 - 2 * η) * a : ℝ) : EReal) ≤ infSpacing z ∧ ¬ (0 : EReal) < infSpacing z) := by
  let z₀ : ℝ → ℝ := fun t ↦ t - 10 * Real.exp (-100 * t)
  have hz₀_c2 : ContDiff ℝ 2 z₀ :=
    contDiff_id.sub (contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hz₀_cont : ContinuousOn z₀ (Ici 0) := hz₀_c2.continuous.continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 2) (ω := 1) (d := 1)
    (by norm_num) one_pos hz₀_cont (fun k ↦ -(k : ℝ) * 3) (fun _ ↦ 1)
  have ha_eq : eqSpacing 2 1 1 1 = 3 := by simp; norm_num
  have hsqrt2_le : √2 * 1 ≤ (2 : ℝ) := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hz0_diff : (fun t ↦ z 0 t - 1 * t) = fun t ↦ -10 * Real.exp (-100 * t) := by
    ext t; rw [hz0_eq]; dsimp [z₀]; ring
  have hint_pos : IntegrableOn (fun t ↦ 10 * Real.exp (-100 * t)) (Ici 0) volume :=
    (integrableOn_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 100)).const_mul 10
  have hz0_int : IntegrableOn (fun t ↦ z 0 t - 1 * t) (Ici 0) volume := by
    rw [hz0_diff]
    exact (integrableOn_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 100)).const_mul (-10)
  have hint_val : 1 * ∫ t in Ici (0 : ℝ), |z 0 t - 1 * t| = (1 / 30 : ℝ) * 3 := by
    have hfun : (fun t ↦ |z 0 t - 1 * t|) = fun t ↦ 10 * Real.exp (-100 * t) := by
      ext t
      have ht_eq : z 0 t - 1 * t = -10 * Real.exp (-100 * t) := congrFun hz0_diff t
      rw [ht_eq, abs_mul, abs_of_neg (by norm_num : (-10 : ℝ) < 0), abs_of_pos (exp_pos _)]
      norm_num
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_Ici (by norm_num : (0 : ℝ) < 100)]
    norm_num
  have hq_zero : ∀ m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * 3| = 0 := by
    intro m; rw [(hz_ic (m + 1) (by omega)).1]; push_cast; simp; ring
  have hv_zero : ∀ m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - 1| = 0 := by
    intro m; rw [(hz_ic (m + 1) (by omega)).2]; simp
  refine ⟨2, 1, 1, 1, 1 / 30, 0, 0, z, one_pos, hsqrt2_le, by norm_num, one_pos, one_pos,
    by norm_num, le_rfl, le_rfl, hz_sol, ?_, hz0_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz0_eq]; exact IsC2OnIci.of_contDiff hz₀_c2
  · rw [ha_eq]; exact hint_val
  · simp_rw [ha_eq, hq_zero]; exact summable_zero
  · simp_rw [ha_eq, hq_zero, tsum_zero]; norm_num
  · simp_rw [hv_zero]; exact summable_zero
  · simp_rw [hv_zero, tsum_zero]; norm_num
  · rw [ha_eq]; norm_num
  · intro a η
    have hsp10 : spacing z 1 0 = -7 := by
      rw [spacing_apply, Nat.sub_self, hz0_eq, (hz_ic 1 le_rfl).1]
      dsimp [z₀]
      norm_num
    have hinf_le : infSpacing z ≤ (-7 : ℝ) := by
      have hle : infSpacing z ≤ (spacing z 1 0 : EReal) := by
        rw [infSpacing_def]
        exact iInf_le_of_le 1 <| iInf_le_of_le (le_refl 1) <|
          iInf_le_of_le 0 <| iInf_le_of_le (le_refl 0) le_rfl
      rwa [hsp10] at hle
    have hlo_val : (1 - 2 * η) * a = 13 / 5 := by
      dsimp only [η, a]; rw [ha_eq]; norm_num
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hc := EReal.coe_le_coe_iff.mp (le_trans h1 hinf_le)
      linarith
    · exact not_lt_of_ge hinf_le (lt_trans (EReal.coe_lt_coe_iff.mpr (by norm_num)) h2)

/-- Formalization Note 1.3 (Theorem 6, `main.tex:483–501`): the strict inequalities
`(1 - η)d < I` and `S < (1 + η)d` fail for exact stationary motion (`θ = β = σ = 0`, `η = 0`),
even under all remaining hypotheses (`√2 ω ≤ α ≤ 2ω`, `0 ≤ θ ≤ 1`, `0 ≤ β, σ`). -/
theorem erratum_th_stability_5 :
    ∃ (α ω d σ θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ √2 * ω ≤ α ∧ α ≤ 2 * ω ∧ 0 < d ∧
      0 ≤ σ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ β ∧
      IsTrafficSolution α ω d z ∧ IsC2OnIci (z 0) ∧
      IntegrableOn (fun t ↦
        derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
        (Ici 0) volume ∧
      (1 / ω) * ∫ t in Ici (0 : ℝ),
        |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| =
        σ * d ∧
      Summable (fun m : ℕ ↦ |spacing z (m + 1) 0 - d|) ∧
      ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d ∧
      Summable (fun m : ℕ ↦ |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|) ∧
      ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β ∧
      (let η := 2 * (θ + β / (ω * d) + σ)
       η < 1 ∧
       ¬ (((1 - η) * d : ℝ) : EReal) < infSpacing z ∧
       ¬ supSpacing z < (((1 + η) * d : ℝ) : EReal)) := by
  let z : ℕ → ℝ → ℝ := fun k t ↦ (0 : ℝ) * t - (k : ℝ) * eqSpacing 2 1 1 0
  have hz_sol : IsTrafficSolution 2 1 1 z := stationary_isTrafficSolution (v := 0) one_ne_zero
  have ha_eq : eqSpacing 2 1 1 0 = 1 := by simp
  have hz_eq : ∀ k t, z k t = -(k : ℝ) := fun k t ↦ by dsimp [z]; rw [ha_eq]; ring
  have hz0_eq : z 0 = fun _ ↦ (0 : ℝ) := funext fun t ↦ by simp [hz_eq]
  have hsqrt2_le : √2 * 1 ≤ (2 : ℝ) := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) (fun _ ↦ (0 : ℝ)) (Ici 0) := by
    rw [hz0_eq]
    exact derivWithin_eq_of_hasDerivAt fun _ ↦ hasDerivAt_const _ (0 : ℝ)
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0)) (fun _ ↦ (0 : ℝ)) (Ici 0) :=
    fun t ht ↦ ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr hd1 (hd1 ht)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have hint_zero : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + 2 * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume := by
    refine IntegrableOn.congr_fun (integrableOn_zero) (fun t ht ↦ ?_) measurableSet_Ici
    simp [hd1 ht, hd2 ht]
  have hint_val : (1 / 1 : ℝ) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + 2 * derivWithin (z 0) (Ici 0) t| =
      0 * 1 := by
    have hcongr : Set.EqOn
        (fun t ↦ |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          2 * derivWithin (z 0) (Ici 0) t|)
        (fun _ ↦ (0 : ℝ)) (Ici 0) := fun t ht ↦ by simp [hd1 ht, hd2 ht]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici hcongr, MeasureTheory.integral_zero,
      mul_zero, zero_mul]
  have hr_zero : ∀ m : ℕ, |spacing z (m + 1) 0 - 1| = 0 := fun m ↦ by
    rw [spacing_apply, Nat.add_sub_cancel, hz_eq, hz_eq]; push_cast; simp
  have hv_zero : ∀ m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| = 0 :=
    fun m ↦ by
      have hdm : derivWithin (z m) (Ici 0) 0 = 0 := by
        have hcon : z m = fun _ ↦ -(m : ℝ) := funext fun t ↦ hz_eq m t
        rw [hcon]
        exact (hasDerivAt_const (0 : ℝ) (-(m : ℝ))).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      have hdm1 : derivWithin (z (m + 1)) (Ici 0) 0 = 0 := by
        have hcon : z (m + 1) = fun _ ↦ -((m + 1 : ℕ) : ℝ) := funext fun t ↦ hz_eq (m + 1) t
        rw [hcon]
        exact (hasDerivAt_const (0 : ℝ) (-((m + 1 : ℕ) : ℝ))).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      rw [hdm, hdm1, sub_zero, abs_zero]
  refine ⟨2, 1, 1, 0, 0, 0, z, one_pos, hsqrt2_le, by norm_num, one_pos,
    le_rfl, le_rfl, zero_le_one, le_rfl, hz_sol, ?_, hint_zero, hint_val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz0_eq]; exact IsC2OnIci.of_contDiff contDiff_const
  · simp_rw [hr_zero]; exact summable_zero
  · simp_rw [hr_zero, tsum_zero]; norm_num
  · simp_rw [hv_zero]; exact summable_zero
  · simp_rw [hv_zero, tsum_zero]; norm_num
  · intro η
    have hη0 : η = 0 := by dsimp [η]; norm_num
    have hsp10 : spacing z 1 0 = 1 := by
      rw [spacing_apply, Nat.sub_self, hz_eq, hz_eq]; norm_num
    have hinf_le : infSpacing z ≤ (1 : ℝ) := by
      have hle : infSpacing z ≤ (spacing z 1 0 : EReal) := by
        rw [infSpacing_def]
        exact iInf_le_of_le 1 <| iInf_le_of_le (le_refl 1) <|
          iInf_le_of_le 0 <| iInf_le_of_le (le_refl 0) le_rfl
      rwa [hsp10] at hle
    have hle_sup : ((1 : ℝ) : EReal) ≤ supSpacing z := by
      have hle : (spacing z 1 0 : EReal) ≤ supSpacing z := by
        rw [supSpacing_def]
        exact le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <|
          le_iSup_of_le 0 <| le_iSup_of_le (le_refl 0) le_rfl
      rwa [hsp10] at hle
    rw [hη0]
    refine ⟨by norm_num, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · simp only [sub_zero, one_mul] at h1
      exact not_lt_of_ge hinf_le h1
    · simp only [add_zero, one_mul] at h2
      exact not_lt_of_ge hle_sup h2

/-- Formalization Note 1.4 (Lemma 3, `main.tex:823–840`, line 836): replacing `√2 ω ≤ α` by
`√2 ≤ α` makes the lemma false; at `α = 2, ω = 10` (`√2 ≤ α ≤ 2ω`), a single-particle velocity
perturbation yields `sup_{k,t} |q_k(t)| = +∞`, refuting the uniform bound `2a + 2b/ω + 2ωQ`. -/
theorem erratum_lemma_q_k_system :
    ∃ (α ω a b Q : ℝ) (q : ℕ → ℝ → ℝ),
      0 < ω ∧ 0 < α ∧ √2 ≤ α ∧ α ≤ 2 * ω ∧
      IsAuxiliarySolution α ω q ∧ ContinuousOn (q 0) (Ici 0) ∧
      IntegrableOn (q 0) (Ici 0) volume ∧ ∫ t in Ici (0 : ℝ), |q 0 t| = Q ∧
      Summable (fun m : ℕ ↦ |q (m + 1) 0|) ∧ ∑' m : ℕ, |q (m + 1) 0| = a ∧
      Summable (fun m : ℕ ↦ |derivWithin (q (m + 1)) (Ici 0) 0|) ∧
      ∑' m : ℕ, |derivWithin (q (m + 1)) (Ici 0) 0| = b ∧
      ¬ ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |q k t| ≤ 2 * a + 2 * b / ω + 2 * ω * Q := by
  have hα_lt : (2 : ℝ) < √2 * 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  obtain ⟨z, hz_sol, hz0, hz_init, hv1, hvm, _, htop⟩ :=
    exists_velPerturb_trafficSolution (α := 2) (ω := 10) (d := 1) (v := 0) (ε := 1)
      (by norm_num) (by norm_num) hα_lt one_ne_zero
  have ha_eq : eqSpacing 2 10 1 0 = 1 := by simp
  let q : ℕ → ℝ → ℝ := fun k t ↦ z k t - ((0 : ℝ) * t - (k : ℝ) * eqSpacing 2 10 1 0)
  have hq_sol : IsAuxiliarySolution 2 10 q := isAuxiliarySolution_deviation (by norm_num) hz_sol
  have hq0 : ∀ t, 0 ≤ t → q 0 t = 0 := fun t ht ↦ by simp [q, hz0 t ht]
  have hq0_cont : ContinuousOn (q 0) (Ici 0) :=
    continuousOn_const.congr fun t ht ↦ hq0 t ht
  have hq0_int : IntegrableOn (q 0) (Ici 0) volume :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hq0 t ht).symm) measurableSet_Ici
  have hQ_val : ∫ t in Ici (0 : ℝ), |q 0 t| = 0 := by
    have hcon : EqOn (fun t ↦ |q 0 t|) (fun _ ↦ (0 : ℝ)) (Ici 0) := fun t ht ↦ by
      simp [hq0 t ht]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici hcon, MeasureTheory.integral_zero]
  have hq_zero : ∀ m : ℕ, |q (m + 1) 0| = 0 := fun m ↦ by
    dsimp [q]; rw [hz_init (m + 1)]; simp
  have hv_deriv : ∀ m : ℕ,
      derivWithin (q (m + 1)) (Ici 0) 0 = derivWithin (z (m + 1)) (Ici 0) 0 := fun m ↦ by
    have hfun : q (m + 1) = fun t ↦ z (m + 1) t + ((m + 1 : ℕ) : ℝ) := by
      ext t; dsimp [q]; rw [ha_eq]; ring
    rw [hfun]
    have hd := (isTrafficSolution_def.mp hz_sol (m + 1) (by omega) 0 le_rfl).1.add_const
      ((m + 1 : ℕ) : ℝ)
    exact hd.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hv_single : ∀ m : ℕ, m ≠ 0 → derivWithin (q (m + 1)) (Ici 0) 0 = 0 := fun m hm ↦ by
    rw [hv_deriv m, hvm (m + 1) (by omega)]
  have hv_zero_val : |derivWithin (q (0 + 1)) (Ici 0) 0| = 1 := by
    rw [hv_deriv 0, zero_add, hv1]; norm_num
  obtain ⟨hv_sum, hv_tsum⟩ := tsum_ite_eq_single_abs hv_single
  have hsqrt2_le : √2 ≤ (2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨2, 10, 0, 1, 0, q, by norm_num, by norm_num, hsqrt2_le, by norm_num,
    hq_sol, hq0_cont, hq0_int, hQ_val, ?_, ?_, hv_sum, ?_, ?_⟩
  · simp_rw [hq_zero]; exact summable_zero
  · simp_rw [hq_zero, tsum_zero]
  · rw [hv_tsum, hv_zero_val]
  · intro hbound
    obtain ⟨k, hk, t, ht, hgt⟩ := supSpacing_eq_top_iff.mp htop 2
    have hsp : spacing z k t = 1 + q (k - 1) t - q k t := by
      rw [spacing_apply]
      dsimp only [q]
      rw [ha_eq, Nat.cast_sub hk, Nat.cast_one]
      ring
    have hprev_le : |q (k - 1) t| ≤ 1 / 5 := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp [hq0 t ht]
      · have := hbound (k - 1) (by omega) t ht
        linarith
    have hcur_le : |q k t| ≤ 1 / 5 := by
      have := hbound k hk t ht
      linarith
    have h1 := (abs_le.mp hprev_le).2
    have h2 := (abs_le.mp hcur_le).1
    linarith

/-- Formalization Note 1.5 (Theorem 7, Equation (19), `main.tex:518–531`, line 522): asserting
`z_k'(0) = v` for all `k ≥ 0` contradicts `z_0(t) = t v + sin(ω_0 t)` whenever `ω_0 ≠ 0`,
because `z_0'(0) = v + ω_0 ≠ v`. -/
theorem erratum_th_instab_1 :
    ¬ ∀ ω d v ω₀ : ℝ, 0 < ω → 0 < d → 0 < v → ω₀ ≠ 0 →
      ∃ z : ℕ → ℝ → ℝ,
        IsTrafficSolution 0 ω d z ∧
        (∀ t, 0 ≤ t → z 0 t = t * v + Real.sin (ω₀ * t)) ∧
        (∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 0 ω d v) ∧
        (∀ k : ℕ, derivWithin (z k) (Ici 0) 0 = v) := by
  intro hall
  obtain ⟨z, _, hz₀, _, hv_init⟩ := hall 1 1 1 1 one_pos one_pos one_pos one_ne_zero
  exact (initial_simplest_zero_velocity_ne one_ne_zero hz₀).2.2 hv_init

/-- Formalization Note 1.6 (Theorem 8, `main.tex:537–557, 1170, 1316, 1323–1328`): both
the additive-remainder and quotient-oscillation forms of the asymptotic formula with the paper's
amplitude `c = ε √(2τ / (π ν μ))` and phase `φ_0 = arctan ν` fail on genuine traffic solutions
(witnessed at `α = 0, ω = 1, d = 1, v = 0, ε = 1, μ = 3 / 2`). -/
theorem erratum_th_instab_2 :
    ∃ (α ω d v ε μ : ℝ) (z : ℕ → ℝ → ℝ),
      0 ≤ α ∧ α < 2 * ω ∧ 0 < ω ∧ 0 < d ∧ 0 < ε ∧ 1 / underdampedTau α ω < μ ∧
      IsTrafficSolution α ω d z ∧
      (∀ t, 0 ≤ t → z 0 t = v * t) ∧
      (∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v) ∧
      derivWithin (z 1) (Ici 0) 0 = v + ε ∧
      (∀ m, 2 ≤ m → derivWithin (z m) (Ici 0) 0 = v) ∧
      let c_paper := ε * √(2 * underdampedTau α ω / (Real.pi * saddleNu α ω μ * μ))
      let φ_paper := Real.arctan (saddleNu α ω μ)
      (¬ Tendsto (fun k : ℕ ↦
          √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate α ω μ) *
            (z (k + 1) (μ * (k : ℝ)) -
              (v * (μ * (k : ℝ)) - ((k + 1 : ℕ) : ℝ) * eqSpacing α ω d v)) -
          c_paper * Real.sin (saddleFreq α ω μ * (k : ℝ) + φ_paper))
        atTop (𝓝 0)) ∧
      (¬ Tendsto (fun k : ℕ ↦
          (z (k + 1) (μ * (k : ℝ)) -
              (v * (μ * (k : ℝ)) - ((k + 1 : ℕ) : ℝ) * eqSpacing α ω d v)) /
            (c_paper * Real.exp ((k : ℝ) * saddleRate α ω μ) / √(k : ℝ)) -
          Real.sin (saddleFreq α ω μ * (k : ℝ) + φ_paper))
        atTop (𝓝 0)) := by
  have htau : underdampedTau 0 1 = 1 := by
    rw [underdampedTau_def]; norm_num
  have hμ_gt : 1 / underdampedTau 0 1 < (3 / 2 : ℝ) := by rw [htau]; norm_num
  have hα_lt : (0 : ℝ) < √2 * 1 := by positivity
  obtain ⟨z, hz_sol, hz₀, hz_init, hv1, hvm, _, _⟩ :=
    exists_velPerturb_trafficSolution (α := 0) (ω := 1) (d := 1) (v := 0) (ε := 1)
      le_rfl one_pos hα_lt one_ne_zero
  set ν := saddleNu 0 1 (3 / 2)
  set Ω := saddleFreq 0 1 (3 / 2)
  have hν_pos : 0 < ν := saddleNu_pos le_rfl (by norm_num) hμ_gt
  have hν_sq : ν ^ 2 = 5 / 4 := by
    rw [show ν = saddleNu 0 1 (3 / 2) from rfl, saddleNu_sq le_rfl (by norm_num) hμ_gt, htau]
    norm_num
  have hν_lt : ν < 3 / 2 := by nlinarith
  have hΩ_mem : Ω ∈ Ioo 0 (Real.pi / 2) := by
    have hpos : 0 < Ω := by
      dsimp [Ω]; rw [saddleFreq_apply]; linarith [Real.arctan_lt_self hν_pos]
    have harc_pos : 0 < Real.arctan ν := by
      rw [← Real.arctan_zero]; exact Real.arctan_lt_arctan_iff.mpr hν_pos
    have hlt : Ω < Real.pi / 2 := by
      dsimp [Ω]; rw [saddleFreq_apply]; linarith [Real.pi_gt_three]
    exact ⟨hpos, hlt⟩
  have htrue := th_instab_2 (α := 0) (ω := 1) (d := 1) (v := 0) (ε := 1) (μ := 3 / 2)
    le_rfl (by norm_num) hμ_gt hz_sol hz₀ hz_init hv1 hvm
  set c_paper : ℝ := 1 * √(2 * underdampedTau 0 1 / (Real.pi * ν * (3 / 2)))
  set φ_paper : ℝ := Real.arctan ν
  set c_true : ℝ := saddleAmp 1 0 1 (3 / 2)
  set φ_true : ℝ := saddlePhase 0 1 (3 / 2)
  have hc_paper_pos : 0 < c_paper := by dsimp [c_paper]; positivity
  have hc_true_pos : 0 < c_true := by
    dsimp [c_true]; rw [saddleAmp_apply]; positivity
  let C_paper : ℂ := -Complex.I * ((c_paper : ℂ) * Complex.exp (Complex.I * (φ_paper : ℂ)))
  let C_true : ℂ := -Complex.I * ((c_true : ℂ) * Complex.exp (Complex.I * (φ_true : ℂ)))
  let C : ℂ := C_paper - C_true
  have hnorm_paper : ‖C_paper‖ = c_paper := by
    dsimp [C_paper]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_paper_pos, mul_comm Complex.I (φ_paper : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_true : ‖C_true‖ = c_true := by
    dsimp [C_true]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_true_pos, mul_comm Complex.I (φ_true : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hC_ne : C ≠ 0 := by
    intro h0
    have heq : C_paper = C_true := sub_eq_zero.mp h0
    have hnorms : c_paper = c_true := by rw [← hnorm_paper, ← hnorm_true, heq]
    have hsq : c_paper ^ 2 = c_true ^ 2 := congrArg (· ^ 2) hnorms
    dsimp [c_paper, c_true] at hsq
    rw [saddleAmp_apply, one_mul, one_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), htau] at hsq
    have hν_def : saddleNu 0 1 (3 / 2) = ν := rfl
    rw [hν_def] at hsq
    have hpiν : 0 < Real.pi * ν := mul_pos Real.pi_pos hν_pos
    field_simp [hpiν.ne'] at hsq
    have hν2 : ν ^ 2 = 16 / 9 := by linarith
    linarith
  have hsin_re : ∀ (A φ : ℝ) (k : ℕ),
      A * Real.sin (Ω * (k : ℝ) + φ) =
        ((-Complex.I * ((A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          Complex.exp (Complex.I * ((k : ℝ) * Ω))).re := by
    intro A φ k
    have hexp :
        (-Complex.I * ((A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
            Complex.exp (Complex.I * ((k : ℝ) * Ω)) =
          (A : ℂ) * (-Complex.I * Complex.exp (((Ω * (k : ℝ) + φ : ℝ) : ℂ) * Complex.I)) := by
      have harg : Complex.I * (φ : ℂ) + Complex.I * ((k : ℝ) * (Ω : ℂ)) =
          ((Ω * (k : ℝ) + φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      calc (-Complex.I * ((A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
            Complex.exp (Complex.I * ((k : ℝ) * Ω))
          = (A : ℂ) * (-Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp (Complex.I * ((k : ℝ) * (Ω : ℂ))))) := by push_cast; ring
        _ = (A : ℂ) * (-Complex.I * Complex.exp (((Ω * (k : ℝ) + φ : ℝ) : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add, harg]
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnot_add : ¬ Tendsto (fun k : ℕ ↦
      √(k : ℝ) * Real.exp (-(k : ℝ) * saddleRate 0 1 (3 / 2)) *
        (z (k + 1) ((3 / 2 : ℝ) * (k : ℝ)) -
          (0 * ((3 / 2 : ℝ) * (k : ℝ)) - ((k + 1 : ℕ) : ℝ) * eqSpacing 0 1 1 0)) -
      c_paper * Real.sin (Ω * (k : ℝ) + φ_paper)) atTop (𝓝 0) := by
    intro hpaper
    have hdiff := htrue.sub hpaper
    rw [sub_self] at hdiff
    have hC_lim : Tendsto (fun k : ℕ ↦ (C * Complex.exp (Complex.I * ((k : ℝ) * Ω))).re)
        atTop (𝓝 0) := by
      refine hdiff.congr fun k ↦ ?_
      dsimp only [C, C_paper, C_true]
      rw [sub_mul, Complex.sub_re, ← hsin_re c_paper φ_paper k, ← hsin_re c_true φ_true k]
      ring
    have hcos_lim : Tendsto (fun k : ℕ ↦ ‖C‖ * Real.cos ((k : ℝ) * Ω + C.arg)) atTop (𝓝 0) := by
      refine hC_lim.congr fun k ↦ ?_
      have hprod : C * Complex.exp (Complex.I * ((k : ℝ) * Ω)) =
          (‖C‖ : ℂ) * Complex.exp ((((k : ℝ) * Ω + C.arg : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I C).symm]
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hC_norm : 0 < ‖C‖ := norm_pos_iff.mpr hC_ne
    rw [Metric.tendsto_atTop] at hcos_lim
    obtain ⟨N, hN⟩ := hcos_lim (‖C‖ * √2 / 2) (by positivity)
    obtain ⟨⟨k, hkN, hk_cos⟩, _⟩ := exists_freq_cos_pos_neg hΩ_mem C.arg N
    have hclose := hN k hkN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC_norm.le (by linarith [Real.sqrt_nonneg 2]))] at hclose
    have hle : ‖C‖ * (√2 / 2) ≤ ‖C‖ * Real.cos ((k : ℝ) * Ω + C.arg) :=
      mul_le_mul_of_nonneg_left hk_cos hC_norm.le
    linarith
  refine ⟨0, 1, 1, 0, 1, 3 / 2, z, le_rfl, by norm_num, one_pos, one_pos, one_pos, hμ_gt,
    hz_sol, hz₀, hz_init, hv1, hvm, ?_, ?_⟩
  · exact hnot_add
  · intro hrat
    apply hnot_add
    have hmul := hrat.const_mul c_paper
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hsqrt_ne : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))).ne'
    have hexp_eq : Real.exp (-(k : ℝ) * saddleRate 0 1 (3 / 2)) =
        (Real.exp ((k : ℝ) * saddleRate 0 1 (3 / 2)))⁻¹ := by
      rw [show -(k : ℝ) * saddleRate 0 1 (3 / 2) = -((k : ℝ) * saddleRate 0 1 (3 / 2)) by ring,
        Real.exp_neg]
    have hexp_ne : Real.exp ((k : ℝ) * saddleRate 0 1 (3 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hc_def : 1 * √(2 * underdampedTau 0 1 / (Real.pi * saddleNu 0 1 (3 / 2) * (3 / 2))) =
        c_paper := rfl
    have hφ_def : Real.arctan (saddleNu 0 1 (3 / 2)) = φ_paper := rfl
    dsimp only [Ω]
    rw [hc_def, hφ_def, hexp_eq]
    field_simp [hc_paper_pos.ne', hsqrt_ne, hexp_ne]

/-- Formalization Note 1.7 (Lemma 6, `main.tex:1337–1342`): at the boundary `α = √2 ω` (and for
every `ω > 0`), `saddleRate (√2 * ω) ω μ < 0` for all `μ > 1 / τ`, refuting `α ≤ √2 ω` (and
typo `1 / r` for `1 / τ`). -/
theorem erratum_lemma_f_mu {ω : ℝ} (hω : 0 < ω) :
    (∀ μ : ℝ, 1 / underdampedTau (√2 * ω) ω < μ → saddleRate (√2 * ω) ω μ < 0) ∧
      ¬ ∃ δ > 0, ∀ μ ∈ Ioo (1 / underdampedTau (√2 * ω) ω)
          (1 / underdampedTau (√2 * ω) ω + δ),
        0 < saddleRate (√2 * ω) ω μ := by
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htau : underdampedTau (√2 * ω) ω = ω / √2 := by
    rw [underdampedTau_def]
    have hinner : ω ^ 2 - (√2 * ω) ^ 2 / 4 = (ω / √2) ^ 2 := by
      rw [mul_pow, div_pow, hsq2]; ring
    rw [hinner, Real.sqrt_sq (by positivity)]
  have hneg : ∀ μ : ℝ, 1 / underdampedTau (√2 * ω) ω < μ → saddleRate (√2 * ω) ω μ < 0 := by
    intro μ hμ
    rw [htau, one_div_div] at hμ
    set u : ℝ := μ * ω / √2
    have hu_gt : 1 < u := by
      dsimp only [u]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      rw [div_lt_iff₀ hω] at hμ
      linarith
    have hrate : saddleRate (√2 * ω) ω μ = Real.log u - (u - 1) := by
      rw [saddleRate_apply, htau]
      have hs2 : √2 ≠ 0 := by positivity
      have harg : 2 * (ω / √2) / (μ * ω ^ 2) = u⁻¹ := by
        dsimp only [u]
        field_simp [hω.ne', hs2]
        rw [hsq2]
      have hlin : -(√2 * ω * μ) / 2 + 1 = -(u - 1) := by
        dsimp only [u]
        field_simp [hs2]
        rw [show √2 * (-(√2 * ω * μ) + 2) = -(√2 ^ 2 * ω * μ) + 2 * √2 by ring, hsq2]
        ring
      rw [harg, hlin, Real.log_inv]
      ring
    rw [hrate]
    have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < u) hu_gt.ne'
    linarith
  refine ⟨hneg, fun ⟨δ, hδ, hex⟩ ↦ ?_⟩
  let μ : ℝ := 1 / underdampedTau (√2 * ω) ω + δ / 2
  have hmem : μ ∈ Ioo (1 / underdampedTau (√2 * ω) ω) (1 / underdampedTau (√2 * ω) ω + δ) :=
    ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩
  have h1 := hex μ hmem
  have h2 := hneg μ hmem.1
  linarith

/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `th_stability_1` with strictly positive `δ = 1 / 4` and a
non-stationary sinusoidal leader. -/
theorem nonvacuity_th_stability_1 :
    ∃ (α ω d v δ θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 2 * ω < α ∧ 0 < d ∧ 0 ≤ v ∧
      IsTrafficSolution α ω d z ∧ ContinuousOn (z 0) (Ici 0) ∧
      (∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ θ * eqSpacing α ω d v) ∧
      (∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ β * v) ∧
      (∀ t, 0 ≤ t → |z 0 t - v * t| ≤ δ * eqSpacing α ω d v) ∧
      2 * max δ ((θ + 2 * v * β / (α * eqSpacing α ω d v)) /
        √(1 - (2 * ω / α) ^ 2)) < 1 ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  let z₀ : ℝ → ℝ := fun t ↦ t + (3 / 2) * Real.sin t
  have hz₀_cont : ContinuousOn z₀ (Ici 0) :=
    (continuous_id.add (continuous_const.mul continuous_sin)).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 4) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_cont (fun k ↦ -(k : ℝ) * 6) (fun _ ↦ 1)
  have ha_eq : eqSpacing 4 1 2 1 = 6 := by simp; norm_num
  have hrad_pos : 0 < √(1 - (2 * (1 : ℝ) / 4) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hz_init : ∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * 6| ≤ 0 * 6 := fun k hk ↦ by
    rw [(hz_ic k hk).1]; simp
  have hv_init : ∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - 1| ≤ 0 * 1 := fun k hk ↦ by
    rw [(hz_ic k hk).2]; simp
  have hlead : ∀ t, 0 ≤ t → |z 0 t - 1 * t| ≤ (1 / 4 : ℝ) * 6 := fun t _ ↦ by
    rw [hz0_eq]; dsimp [z₀]
    rw [show t + (3 / 2 : ℝ) * Real.sin t - 1 * t = (3 / 2) * Real.sin t by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have := Real.abs_sin_le_one t
    linarith
  have heps : 2 * max (1 / 4 : ℝ) ((0 + 2 * 1 * 0 / (4 * 6)) /
      √(1 - (2 * 1 / 4) ^ 2)) < 1 := by
    simp only [mul_zero, zero_div, add_zero]
    rw [max_eq_left (by norm_num)]
    norm_num
  have hstab := th_stability_1 (α := 4) (ω := 1) (d := 2) (v := 1) (δ := 1 / 4) (θ := 0) (β := 0)
    one_pos (by norm_num) (by norm_num) (by norm_num) hz_sol (hz0_eq ▸ hz₀_cont)
    (by rw [ha_eq]; exact hz_init) hv_init (by rw [ha_eq]; exact hlead)
    (by rw [ha_eq]; exact heps)
  refine ⟨4, 1, 2, 1, 1 / 4, 0, 0, z, one_pos, by norm_num, by norm_num, zero_le_one,
    hz_sol, hz0_eq ▸ hz₀_cont, (by rw [ha_eq]; exact hz_init), hv_init,
    (by rw [ha_eq]; exact hlead), (by rw [ha_eq]; exact heps), hstab.1,
    lt_of_le_of_lt hstab.2.2.2 (EReal.coe_lt_top _)⟩

/-- Non-vacuity witness for `th_stability_2_part1` and `th_stability_2_part1_pos` with a
non-constant oscillating leader `z_0(t) = t + (1 - cos t) / 2` matching `z_0'(0) = v = 1`. -/
theorem nonvacuity_th_stability_2_part1 :
    ∃ (α ω d v M : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 2 * ω < α ∧ M < v ∧
      IsTrafficSolution α ω d z ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t) ∧
      ContinuousOn (derivWithin (z 0) (Ici 0)) (Ici 0) ∧
      (∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing α ω d v ∧ derivWithin (z k) (Ici 0) 0 = v) ∧
      (∀ t, 0 ≤ t → |derivWithin (z 0) (Ici 0) t - v| ≤ M) ∧
      (∀ k, 1 ≤ k → ∀ t, 0 ≤ t → |derivWithin (z k) (Ici 0) t - v| ≤ M) ∧
      (∀ k t, 0 ≤ t → 0 < derivWithin (z k) (Ici 0) t) := by
  let z₀ : ℝ → ℝ := fun t ↦ t + (1 / 2) * (1 - Real.cos t)
  have hz₀_deriv : ∀ t : ℝ, HasDerivAt z₀ (1 + (1 / 2) * Real.sin t) t := fun t ↦ by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
    have h2 := (hasDerivAt_id' t).add (h1.const_mul (1 / 2 : ℝ))
    convert h2 using 1
    ring
  have hz₀_cont : ContinuousOn z₀ (Ici 0) :=
    (continuous_id.add (continuous_const.mul (continuous_const.sub continuous_cos))).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 4) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_cont (fun k ↦ -(k : ℝ) * 6) (fun _ ↦ 1)
  have ha_eq : eqSpacing 4 1 2 1 = 6 := by simp; norm_num
  have hd_eq : EqOn (derivWithin (z 0) (Ici 0)) (fun t ↦ 1 + (1 / 2) * Real.sin t) (Ici 0) := by
    rw [hz0_eq]
    exact derivWithin_eq_of_hasDerivAt hz₀_deriv
  have hz₀_d : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) t) (Ici 0) t := by
    intro t ht
    rw [hd_eq ht, hz0_eq]
    exact (hz₀_deriv t).hasDerivWithinAt
  have hz₀_dcont : ContinuousOn (derivWithin (z 0) (Ici 0)) (Ici 0) :=
    (continuous_const.add (continuous_const.mul continuous_sin)).continuousOn.congr hd_eq
  have ha_k : ∀ k : ℕ, z k 0 = -(k : ℝ) * 6 ∧ derivWithin (z k) (Ici 0) 0 = 1 := by
    intro k
    cases k with
    | zero =>
      refine ⟨by rw [hz0_eq]; dsimp [z₀]; norm_num, ?_⟩
      rw [hd_eq le_rfl]; norm_num
    | succ m => exact hz_ic (m + 1) (by omega)
  have ha_k' : ∀ k : ℕ, z k 0 = -(k : ℝ) * eqSpacing 4 1 2 1 ∧ derivWithin (z k) (Ici 0) 0 = 1 := by
    rw [ha_eq]; exact ha_k
  have hM : ∀ t, 0 ≤ t → |derivWithin (z 0) (Ici 0) t - 1| ≤ 1 / 2 := fun t ht ↦ by
    rw [hd_eq ht, show 1 + (1 / 2 : ℝ) * Real.sin t - 1 = (1 / 2) * Real.sin t by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := Real.abs_sin_le_one t
    linarith
  have hp1 := th_stability_2_part1 one_pos (by norm_num : 2 * (1 : ℝ) < 4)
    hz_sol hz₀_d hz₀_dcont ha_k' hM
  have hp2 := th_stability_2_part1_pos one_pos (by norm_num : 2 * (1 : ℝ) < 4)
    hz_sol hz₀_d hz₀_dcont ha_k' hM (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨4, 1, 2, 1, 1 / 2, z, one_pos, by norm_num, by norm_num, hz_sol, hz₀_d, hz₀_dcont,
    ha_k', hM, hp1, hp2⟩

/-- Non-vacuity witness for `th_stability_2_part2` with strictly positive `θ = 1 / 8` and
`β = 1 / 4`. -/
theorem nonvacuity_th_stability_2_part2 :
    ∃ (α ω d v θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 2 * ω < α ∧ 0 < d ∧ 0 ≤ v ∧ 0 < θ ∧ 0 < β ∧
      IsTrafficSolution α ω d z ∧ (∀ t, 0 ≤ t → z 0 t = v * t) ∧
      (∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * eqSpacing α ω d v| ≤ θ * eqSpacing α ω d v) ∧
      (∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - v| ≤ β * v) ∧
      2 * ((θ + 2 * v * β / (α * eqSpacing α ω d v)) / √(1 - (2 * ω / α) ^ 2)) < 1 ∧
      (∀ k : ℕ, Tendsto (fun t ↦ z k t - (v * t - (k : ℝ) * eqSpacing α ω d v)) atTop (𝓝 0)) ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  have hz₀_cont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) * t) (Ici 0) :=
    (continuous_const.mul continuous_id).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 4) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_cont (fun k ↦ -(k : ℝ) * 6 + 3 / 4) (fun _ ↦ 5 / 4)
  have ha_eq : eqSpacing 4 1 2 1 = 6 := by simp; norm_num
  have hz₀ : ∀ t, 0 ≤ t → z 0 t = 1 * t := fun t _ ↦ by rw [hz0_eq]
  have hz_init : ∀ k, 1 ≤ k → |z k 0 + (k : ℝ) * 6| ≤ (1 / 8 : ℝ) * 6 := fun k hk ↦ by
    rw [(hz_ic k hk).1]
    norm_num
  have hv_init : ∀ k, 1 ≤ k → |derivWithin (z k) (Ici 0) 0 - 1| ≤ (1 / 4 : ℝ) * 1 := fun k hk ↦ by
    rw [(hz_ic k hk).2]
    norm_num
  have hrad_gt : (1 / 2 : ℝ) < √(1 - (2 * 1 / 4) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hζ : 2 * (((1 / 8 : ℝ) + 2 * 1 * (1 / 4) / (4 * 6)) /
      √(1 - (2 * 1 / 4) ^ 2)) < 1 := by
    rw [show (1 / 8 : ℝ) + 2 * 1 * (1 / 4) / (4 * 6) = 7 / 48 by norm_num]
    have hdiv : (7 / 48 : ℝ) / √(1 - (2 * 1 / 4) ^ 2) < (7 / 48) / (1 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hrad_gt
    linarith
  have hstab := th_stability_2_part2 (α := 4) (ω := 1) (d := 2) (v := 1) (θ := 1 / 8) (β := 1 / 4)
    one_pos (by norm_num) (by norm_num) zero_le_one hz_sol hz₀
    (by rw [ha_eq]; exact hz_init) hv_init (by rw [ha_eq]; exact hζ)
  dsimp only at hstab
  refine ⟨4, 1, 2, 1, 1 / 8, 1 / 4, z, one_pos, by norm_num, by norm_num, zero_le_one,
    by norm_num, by norm_num, hz_sol, hz₀, (by rw [ha_eq]; exact hz_init), hv_init,
    (by rw [ha_eq]; exact hζ), hstab.1, hstab.2.1,
    lt_of_le_of_lt hstab.2.2.2.2 (EReal.coe_lt_top _)⟩

/-- Non-vacuity witness for `th_stability_3` with strictly positive `vMax, aMax, θ, β`. -/
theorem nonvacuity_th_stability_3 :
    ∃ (α ω d vMax aMax θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 2 * ω < α ∧ 0 < d ∧ 0 < vMax ∧ 0 < aMax ∧ 0 < θ ∧ 0 < β ∧
      IsTrafficSolution α ω d z ∧ LeaderBounds (z 0) vMax aMax ∧
      (∀ k, 1 ≤ k → (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d) ∧
      (∀ k, 1 ≤ k → |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ β) ∧
      max (dStar α ω vMax aMax / d) ((θ + 2 * β / (α * d)) / √(1 - (2 * ω / α) ^ 2)) < 1 ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  let z₀ : ℝ → ℝ := fun t ↦ (1 / 4) * Real.sin t
  have hz₀_c2 : ContDiff ℝ 2 z₀ := contDiff_const.mul contDiff_sin
  have hz₀_d1 : ∀ t : ℝ, HasDerivAt z₀ ((1 / 4) * Real.cos t) t := fun t ↦ by
    simpa [z₀] using (Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)
  have hz₀_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 4) * Real.cos s)
      (-(1 / 4) * Real.sin t) t := fun t ↦ by
    have := (Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)
    convert this using 1; ring
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 4) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_c2.continuous.continuousOn
    (fun k ↦ if k = 1 then -2 + 1 / 2 else -(k : ℝ) * 2) (fun _ ↦ 0)
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) (fun t ↦ (1 / 4) * Real.cos t) (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt hz₀_d1
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0))
      (fun t ↦ -(1 / 4) * Real.sin t) (Ici 0) := by
    intro t ht
    exact ((hz₀_d2 t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hlb : LeaderBounds (z 0) (1 / 4) (1 / 4) := by
    rw [leaderBounds_def]
    refine ⟨hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hd1 ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := Real.abs_cos_le_one t; linarith
    · rw [hd2 ht, abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      have := Real.abs_sin_le_one t; linarith
  have hr_init : ∀ k, 1 ≤ k →
      (1 - (1 / 4 : ℝ)) * 2 ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + 1 / 4) * 2 := by
    intro k hk
    rw [spacing_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hz0_eq, (hz_ic 1 le_rfl).1]; dsimp [z₀]; norm_num
    · have hk1' : k - 1 = 1 ∨ 2 ≤ k - 1 := by omega
      have hcur : z k 0 = -(k : ℝ) * 2 := by
        simpa [show k ≠ 1 by omega] using (hz_ic k hk).1
      rcases hk1' with hk1 | hk2'
      · have hprev : z (k - 1) 0 = -2 + 1 / 2 := by
          rw [hk1]; simpa using (hz_ic 1 le_rfl).1
        rw [hprev, hcur, show k = 2 by omega]; norm_num
      · have hprev : z (k - 1) 0 = -((k - 1 : ℕ) : ℝ) * 2 := by
          simpa [show k - 1 ≠ 1 by omega] using (hz_ic (k - 1) (by omega)).1
        rw [hprev, hcur, Nat.cast_sub hk, Nat.cast_one]
        constructor <;> linarith
  have hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ (1 / 4 : ℝ) := by
    intro k hk
    rw [(hz_ic k hk).2, sub_zero]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hd1 le_rfl]; norm_num
    · rw [(hz_ic (k - 1) (by omega)).2]; norm_num
  have hrad_gt : (1 / 2 : ℝ) < √(1 - (2 * 1 / 4) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hη : max (dStar 4 1 (1 / 4) (1 / 4) / 2)
      (((1 / 4 : ℝ) + 2 * (1 / 4) / (4 * 2)) / √(1 - (2 * 1 / 4) ^ 2)) < 1 := by
    refine max_lt (by rw [dStar_apply]; norm_num) ?_
    rw [show (1 / 4 : ℝ) + 2 * (1 / 4) / (4 * 2) = 5 / 16 by norm_num]
    have hdiv : (5 / 16 : ℝ) / √(1 - (2 * 1 / 4) ^ 2) < (5 / 16) / (1 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hrad_gt
    linarith
  have hstab := th_stability_3 (α := 4) (ω := 1) (d := 2) (vMax := 1 / 4) (aMax := 1 / 4)
    (θ := 1 / 4) (β := 1 / 4) one_pos (by norm_num) (by norm_num) hz_sol hlb hr_init hv_init hη
  exact ⟨4, 1, 2, 1 / 4, 1 / 4, 1 / 4, 1 / 4, z, one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hz_sol, hlb, hr_init, hv_init, hη,
    hstab.1, lt_of_le_of_lt hstab.2.2.2 (EReal.coe_lt_top _)⟩

/-- Non-vacuity witness for `remark_th3` (`α = 2ω`) with a non-constant oscillating leader. -/
theorem nonvacuity_remark_th3 :
    ∃ (ω d vMax aMax : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 0 < vMax ∧ 0 < aMax ∧
      IsTrafficSolution (2 * ω) ω d z ∧ LeaderBounds (z 0) vMax aMax ∧
      (∀ k, 1 ≤ k → spacing z k 0 = d) ∧
      (∀ k, 1 ≤ k → derivWithin (z (k - 1)) (Ici 0) 0 = derivWithin (z k) (Ici 0) 0) ∧
      dStar (2 * ω) ω vMax aMax < d ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  let z₀ : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin t
  have hz₀_c2 : ContDiff ℝ 2 z₀ := contDiff_const.mul contDiff_sin
  have hz₀_d1 : ∀ t : ℝ, HasDerivAt z₀ ((1 / 2) * Real.cos t) t := fun t ↦ by
    simpa [z₀] using (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
  have hz₀_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.cos s)
      (-(1 / 2) * Real.sin t) t := fun t ↦ by
    have := (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
    convert this using 1; ring
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 2 * 1) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_c2.continuous.continuousOn (fun k ↦ -(k : ℝ) * 2) (fun _ ↦ 1 / 2)
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) (fun t ↦ (1 / 2) * Real.cos t) (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt hz₀_d1
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0))
      (fun t ↦ -(1 / 2) * Real.sin t) (Ici 0) := by
    intro t ht
    exact ((hz₀_d2 t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hlb : LeaderBounds (z 0) (1 / 2) (1 / 2) := by
    rw [leaderBounds_def]
    refine ⟨hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hd1 ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := Real.abs_cos_le_one t; linarith
    · rw [hd2 ht, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have := Real.abs_sin_le_one t; linarith
  have hr_init : ∀ k, 1 ≤ k → spacing z k 0 = 2 := fun k hk ↦ by
    rw [spacing_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hz0_eq, (hz_ic 1 le_rfl).1]; dsimp [z₀]; norm_num
    · rw [(hz_ic (k - 1) (by omega)).1, (hz_ic k hk).1, Nat.cast_sub hk, Nat.cast_one]
      ring
  have hv_init : ∀ k, 1 ≤ k →
      derivWithin (z (k - 1)) (Ici 0) 0 = derivWithin (z k) (Ici 0) 0 := fun k hk ↦ by
    rw [(hz_ic k hk).2]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hd1 le_rfl]; norm_num
    · rw [(hz_ic (k - 1) (by omega)).2]
  have hdStar : dStar (2 * 1) 1 (1 / 2) (1 / 2) < 2 := by rw [dStar_apply]; norm_num
  have hstab := remark_th3 one_pos hz_sol hlb hr_init hv_init hdStar
  exact ⟨1, 2, 1 / 2, 1 / 2, z, one_pos, by norm_num, by norm_num, hz_sol, hlb, hr_init,
    hv_init, hdStar, hstab.1, lt_of_le_of_lt hstab.2.2.2 (EReal.coe_lt_top _)⟩

/-- Non-vacuity witness for `corollary_th3` (`α ≥ 2ω`) with `α = 3 > 2ω`. -/
theorem nonvacuity_corollary_th3 :
    ∃ (α ω d vMax aMax : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ 2 * ω ≤ α ∧ 0 < vMax ∧ 0 < aMax ∧
      IsTrafficSolution α ω d z ∧ LeaderBounds (z 0) vMax aMax ∧
      (∀ k, 1 ≤ k → spacing z k 0 = d) ∧
      (∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = derivWithin (z 0) (Ici 0) 0) ∧
      dStar α ω vMax aMax < d ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  let z₀ : ℝ → ℝ := fun t ↦ (1 / 4) * Real.sin t
  have hz₀_c2 : ContDiff ℝ 2 z₀ := contDiff_const.mul contDiff_sin
  have hz₀_d1 : ∀ t : ℝ, HasDerivAt z₀ ((1 / 4) * Real.cos t) t := fun t ↦ by
    simpa [z₀] using (Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)
  have hz₀_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 4) * Real.cos s)
      (-(1 / 4) * Real.sin t) t := fun t ↦ by
    have := (Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ)
    convert this using 1; ring
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 3) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_c2.continuous.continuousOn (fun k ↦ -(k : ℝ) * 2) (fun _ ↦ 1 / 4)
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) (fun t ↦ (1 / 4) * Real.cos t) (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt hz₀_d1
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0))
      (fun t ↦ -(1 / 4) * Real.sin t) (Ici 0) := by
    intro t ht
    exact ((hz₀_d2 t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hlb : LeaderBounds (z 0) (1 / 4) (1 / 4) := by
    rw [leaderBounds_def]
    refine ⟨hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hd1 ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := Real.abs_cos_le_one t; linarith
    · rw [hd2 ht, abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      have := Real.abs_sin_le_one t; linarith
  have hr_init : ∀ k, 1 ≤ k → spacing z k 0 = 2 := fun k hk ↦ by
    rw [spacing_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hz0_eq, (hz_ic 1 le_rfl).1]; dsimp [z₀]; norm_num
    · rw [(hz_ic (k - 1) (by omega)).1, (hz_ic k hk).1, Nat.cast_sub hk, Nat.cast_one]
      ring
  have hv_init : ∀ k, 1 ≤ k → derivWithin (z k) (Ici 0) 0 = derivWithin (z 0) (Ici 0) 0 :=
    fun k hk ↦ by rw [(hz_ic k hk).2, hd1 le_rfl]; norm_num
  have hdStar : dStar 3 1 (1 / 4) (1 / 4) < 2 := by rw [dStar_apply]; norm_num
  have hstab := corollary_th3 one_pos (by norm_num : 2 * (1 : ℝ) ≤ 3) hz_sol hlb hr_init hv_init
    hdStar
  exact ⟨3, 1, 2, 1 / 4, 1 / 4, z, one_pos, by norm_num, by norm_num, by norm_num,
    hz_sol, hlb, hr_init, hv_init, hdStar, hstab.1,
    lt_of_le_of_lt hstab.2.2.2 (EReal.coe_lt_top _)⟩

/-- Non-vacuity witness for `remark_general_stab` with `A = 1, B = 2, C = 1, vMax = 1, aMax = 1`,
exhibiting both the stabilizing parameters `(α, ω, d)` and an explicit solution inhabiting the
quantified trajectory hypotheses. -/
theorem nonvacuity_remark_general_stab :
    ∃ α ω d : ℝ, 0 < ω ∧ 2 * ω < α ∧ 0 < d ∧
      ∃ z : ℕ → ℝ → ℝ,
        IsTrafficSolution α ω d z ∧ LeaderBounds (z 0) 1 1 ∧
        (∀ k, 1 ≤ k → (1 : ℝ) ≤ spacing z k 0 ∧ spacing z k 0 ≤ 2) ∧
        (∀ k, 1 ≤ k → |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ 1) ∧
        (0 : EReal) < infSpacing z ∧ infSpacing z ≤ supSpacing z ∧ supSpacing z < ⊤ := by
  obtain ⟨α, ω, d, hω, hα, hd, hstab⟩ :=
    remark_general_stab (A := 1) (B := 2) (C := 1) (vMax := 1) (aMax := 1)
      one_pos (by norm_num) zero_le_one zero_le_one zero_le_one
  have hz₀_c2 : ContDiff ℝ 2 Real.sin := contDiff_sin
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (d := d)
    (by linarith : 0 ≤ α) hω hz₀_c2.continuous.continuousOn
    (fun k ↦ -(k : ℝ) * (3 / 2)) (fun _ ↦ 0)
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) Real.cos (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt Real.hasDerivAt_sin
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0))
      (fun t ↦ -Real.sin t) (Ici 0) := by
    intro t ht
    exact ((Real.hasDerivAt_cos t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have hlb : LeaderBounds (z 0) 1 1 := by
    rw [leaderBounds_def]
    refine ⟨hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hd1 ht]; exact Real.abs_cos_le_one t
    · rw [hd2 ht, abs_neg]; exact Real.abs_sin_le_one t
  have hr_init : ∀ k, 1 ≤ k → (1 : ℝ) ≤ spacing z k 0 ∧ spacing z k 0 ≤ 2 := fun k hk ↦ by
    rw [spacing_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hz0_eq, (hz_ic 1 le_rfl).1]; simp; constructor <;> norm_num
    · rw [(hz_ic (k - 1) (by omega)).1, (hz_ic k hk).1, Nat.cast_sub hk, Nat.cast_one]
      constructor <;> linarith
  have hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ (1 : ℝ) := fun k hk ↦ by
    rw [(hz_ic k hk).2, sub_zero]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hd1 le_rfl, Real.cos_zero, abs_one]
    · rw [(hz_ic (k - 1) (by omega)).2, abs_zero]; exact zero_le_one
  have hres := hstab z hz_sol hlb hr_init hv_init
  exact ⟨α, ω, d, hω, hα, hd, z, hz_sol, hlb, hr_init, hv_init, hres⟩

/-- Non-vacuity witness for `th_dens` with sinusoidal leader `z_0(t) = sin t` and constant
initial spacings `2`. -/
theorem nonvacuity_th_dens :
    ∃ (α ω d θ β L₀ dL₀ : ℝ) (z : ℕ → ℝ → ℝ),
      0 < α ∧ 0 < ω ∧
      IsTrafficSolution α ω d z ∧ ContinuousOn (z 0) (Ici 0) ∧
      HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0 ∧
      (∀ k, 1 ≤ k → (1 - θ) * d ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + θ) * d) ∧
      (∀ k, 1 ≤ k → |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ β) ∧
      Tendsto (fun N : ℕ ↦ meanLength z N 0) atTop (𝓝 L₀) ∧
      Tendsto (fun N : ℕ ↦ derivWithin (meanLength z N) (Ici 0) 0) atTop (𝓝 dL₀) ∧
      ∀ t, 0 ≤ t → Tendsto (fun N : ℕ ↦ meanLength z N t) atTop
        (𝓝 (L₀ + (1 / α) * (1 - Real.exp (-α * t)) * dL₀)) := by
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 2) (ω := 1) (d := 2)
    (by norm_num) one_pos Real.continuous_sin.continuousOn (fun k ↦ -(k : ℝ) * 2) (fun _ ↦ 0)
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) Real.cos (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt Real.hasDerivAt_sin
  have hz₀_deriv : HasDerivWithinAt (z 0) (derivWithin (z 0) (Ici 0) 0) (Ici 0) 0 := by
    rw [hd1 le_rfl, hz0_eq]; exact (Real.hasDerivAt_sin 0).hasDerivWithinAt
  have hr_init : ∀ k, 1 ≤ k →
      (1 - (1 / 2 : ℝ)) * 2 ≤ spacing z k 0 ∧ spacing z k 0 ≤ (1 + 1 / 2) * 2 := fun k hk ↦ by
    rw [spacing_apply]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hz0_eq, (hz_ic 1 le_rfl).1]; simp
    · rw [(hz_ic (k - 1) (by omega)).1, (hz_ic k hk).1, Nat.cast_sub hk, Nat.cast_one]
      constructor <;> linarith
  have hv_init : ∀ k, 1 ≤ k →
      |derivWithin (z (k - 1)) (Ici 0) 0 - derivWithin (z k) (Ici 0) 0| ≤ (1 : ℝ) := fun k hk ↦ by
    rw [(hz_ic k hk).2, sub_zero]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hd1 le_rfl, Real.cos_zero, abs_one]
    · rw [(hz_ic (k - 1) (by omega)).2, abs_zero]; exact zero_le_one
  have hL0 : Tendsto (fun N : ℕ ↦ meanLength z N 0) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [meanLength_apply, hz0_eq, (hz_ic N hN).1, Real.sin_zero]
    field_simp [hN_ne]
    ring
  have hdL0 : Tendsto (fun N : ℕ ↦ derivWithin (meanLength z N) (Ici 0) 0) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hfn : meanLength z N = fun t ↦ (z 0 t - z N t) / (N : ℝ) :=
      funext fun t ↦ meanLength_apply z N t
    rw [hfn]
    have hd_z0 : HasDerivWithinAt (z 0) 1 (Ici 0) 0 := by
      simpa [hd1 le_rfl] using hz₀_deriv
    have hd_zN : HasDerivWithinAt (z N) 0 (Ici 0) 0 := by
      have h := (isTrafficSolution_def.mp hz_sol N hN 0 le_rfl).1
      rwa [(hz_ic N hN).2] at h
    have hmd := ((hd_z0.sub hd_zN).div_const (N : ℝ)).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    rw [show (fun t ↦ (z 0 t - z N t) / (N : ℝ)) = fun x ↦ (z 0 - z N) x / (N : ℝ) from rfl,
      hmd]
    simp
  refine ⟨2, 1, 2, 1 / 2, 1, 2, 0, z, by norm_num, one_pos, hz_sol,
    hz0_eq ▸ Real.continuous_sin.continuousOn, hz₀_deriv, hr_init, hv_init, hL0, hdL0,
    fun t ht ↦ th_dens (by norm_num) one_pos hz_sol (hz0_eq ▸ Real.continuous_sin.continuousOn)
      hz₀_deriv hr_init hv_init hL0 hdL0 ht⟩

/-- Non-vacuity witness for `th_stability_4` and `th_stability_4_safety` in the restricted band
`√2 ω ≤ α ≤ 2ω`, with `α = 2, ω = 1, d = 2, v = 1` and strictly positive `θ = 1 / 16,
σ = 1 / 16`. -/
theorem nonvacuity_th_stability_4 :
    ∃ (α ω d v σ θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ √2 * ω ≤ α ∧ α ≤ 2 * ω ∧ 0 < d ∧ 0 ≤ v ∧
      0 < θ ∧ 0 < σ ∧
      IsTrafficSolution α ω d z ∧ ContinuousOn (z 0) (Ici 0) ∧
      IntegrableOn (fun t ↦ z 0 t - v * t) (Ici 0) volume ∧
      ω * ∫ t in Ici (0 : ℝ), |z 0 t - v * t| ≤ σ * eqSpacing α ω d v ∧
      Summable (fun m : ℕ ↦ |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v|) ∧
      ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * eqSpacing α ω d v| ≤
        θ * eqSpacing α ω d v ∧
      Summable (fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - v|) ∧
      ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - v| ≤ β * v ∧
      (∀ t, 0 ≤ t →
        |z 0 t - v * t| ≤ 2 * (θ + β * v / (eqSpacing α ω d v * ω) + σ) * eqSpacing α ω d v) ∧
      θ + β * v / (eqSpacing α ω d v * ω) + σ < 1 / 4 ∧
      (0 : EReal) < infSpacing z ∧ supSpacing z < ⊤ := by
  let z₀ : ℝ → ℝ := fun t ↦ t + (1 / 4) * Real.exp (-t)
  have hz₀_cont : ContinuousOn z₀ (Ici 0) :=
    (continuous_id.add (continuous_const.mul (continuous_exp.comp continuous_neg))).continuousOn
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 2) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_cont (fun k ↦ if k = 1 then -4 + 1 / 4 else -(k : ℝ) * 4)
    (fun _ ↦ 1)
  have ha_eq : eqSpacing 2 1 2 1 = 4 := by simp; norm_num
  have hsqrt2_le : √2 * 1 ≤ (2 : ℝ) := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hz0_diff : (fun t ↦ z 0 t - 1 * t) = fun t ↦ (1 / 4) * Real.exp (-t) := by
    ext t; rw [hz0_eq]; dsimp [z₀]; ring
  have hz0_int : IntegrableOn (fun t ↦ z 0 t - 1 * t) (Ici 0) volume := by
    rw [hz0_diff]
    have h1 : (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-1 * t)) = fun t ↦ (1 / 4) * Real.exp (-t) := by
      ext t; simp
    rw [← h1]
    exact (integrableOn_exp_neg_mul_Ici one_pos).const_mul (1 / 4)
  have hσ : 1 * ∫ t in Ici (0 : ℝ), |z 0 t - 1 * t| ≤ (1 / 16 : ℝ) * 4 := by
    have hfun : (fun t ↦ |z 0 t - 1 * t|) = fun t ↦ (1 / 4) * Real.exp (-1 * t) := by
      ext t
      have ht_eq : z 0 t - 1 * t = (1 / 4) * Real.exp (-t) := congrFun hz0_diff t
      rw [ht_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (exp_pos _)]
      simp
    rw [hfun, MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ici one_pos]
    norm_num
  have hq_single : ∀ m : ℕ, m ≠ 0 → z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * 4 = 0 := fun m hm ↦ by
    rw [(hz_ic (m + 1) (by omega)).1]
    split_ifs
    · omega
    · push_cast; ring
  have hq0_val : |z (0 + 1) 0 + ((0 + 1 : ℕ) : ℝ) * 4| = 1 / 4 := by
    rw [zero_add, (hz_ic 1 le_rfl).1]
    norm_num
  obtain ⟨hq_sum, hq_tsum⟩ := tsum_ite_eq_single_abs hq_single
  have hθ : ∑' m : ℕ, |z (m + 1) 0 + ((m + 1 : ℕ) : ℝ) * 4| ≤ (1 / 16 : ℝ) * 4 := by
    rw [hq_tsum, hq0_val]; norm_num
  have hv_zero : ∀ m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - 1| = 0 := fun m ↦ by
    rw [(hz_ic (m + 1) (by omega)).2]; simp
  have hv_sum : Summable fun m : ℕ ↦ |derivWithin (z (m + 1)) (Ici 0) 0 - 1| := by
    simp_rw [hv_zero]; exact summable_zero
  have hβ : ∑' m : ℕ, |derivWithin (z (m + 1)) (Ici 0) 0 - 1| ≤ 0 * 1 := by
    simp_rw [hv_zero, tsum_zero]; norm_num
  have hlead : ∀ t, 0 ≤ t → |z 0 t - 1 * t| ≤ 2 * (1 / 16 + 0 * 1 / (4 * 1) + 1 / 16) * 4 := by
    intro t ht
    have ht_eq : z 0 t - 1 * t = (1 / 4) * Real.exp (-t) := congrFun hz0_diff t
    rw [ht_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (exp_pos _)]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsmall : (1 / 16 : ℝ) + 0 * 1 / (4 * 1) + 1 / 16 < 1 / 4 := by norm_num
  have hsafe := th_stability_4_safety (α := 2) (ω := 1) (d := 2) (v := 1) (σ := 1 / 16)
    (θ := 1 / 16) (β := 0) one_pos hsqrt2_le (by norm_num) (by norm_num) zero_le_one hz_sol
    (hz0_eq ▸ hz₀_cont) hz0_int (by rw [ha_eq]; exact hσ)
    (by rw [ha_eq]; exact hq_sum) (by rw [ha_eq]; exact hθ) hv_sum hβ
    (by rw [ha_eq]; exact hlead) (by rw [ha_eq]; exact hsmall)
  exact ⟨2, 1, 2, 1, 1 / 16, 1 / 16, 0, z, one_pos, hsqrt2_le, by norm_num, by norm_num,
    zero_le_one, by norm_num, by norm_num, hz_sol, hz0_eq ▸ hz₀_cont, hz0_int,
    (by rw [ha_eq]; exact hσ), (by rw [ha_eq]; exact hq_sum), (by rw [ha_eq]; exact hθ),
    hv_sum, hβ, (by rw [ha_eq]; exact hlead), (by rw [ha_eq]; exact hsmall), hsafe.1, hsafe.2⟩

/-- Non-vacuity witness for `th_stability_5`, `th_stability_5_strict`, and `th_stability_5_safety`
in the restricted band `√2 ω ≤ α ≤ 2ω`, with `α = 2, ω = 1, d = 2` and strictly positive
`θ = 1 / 8, β = 1 / 4, σ = 1 / 8`. -/
theorem nonvacuity_th_stability_5 :
    ∃ (α ω d σ θ β : ℝ) (z : ℕ → ℝ → ℝ),
      0 < ω ∧ √2 * ω ≤ α ∧ α ≤ 2 * ω ∧ 0 < d ∧
      0 < θ ∧ 0 < β ∧ 0 < σ ∧
      IsTrafficSolution α ω d z ∧ IsC2OnIci (z 0) ∧
      IntegrableOn (fun t ↦
        derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t)
        (Ici 0) volume ∧
      (1 / ω) * ∫ t in Ici (0 : ℝ),
        |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + α * derivWithin (z 0) (Ici 0) t| ≤
        σ * d ∧
      Summable (fun m : ℕ ↦ |spacing z (m + 1) 0 - d|) ∧
      ∑' m : ℕ, |spacing z (m + 1) 0 - d| ≤ θ * d ∧
      Summable (fun m : ℕ ↦ |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0|) ∧
      ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤ β ∧
      θ + β / (ω * d) + σ < 1 / 2 ∧
      (let η := 2 * (θ + β / (ω * d) + σ)
       (0 : EReal) < infSpacing z ∧
       (((1 - η) * d : ℝ) : EReal) < infSpacing z ∧
       infSpacing z ≤ supSpacing z ∧
       supSpacing z < (((1 + η) * d : ℝ) : EReal) ∧
       supSpacing z < ⊤) := by
  let z₀ : ℝ → ℝ := fun t ↦ -(1 / 4) * Real.exp (-t)
  have hz₀_c2 : ContDiff ℝ 2 z₀ :=
    contDiff_const.mul (contDiff_exp.comp contDiff_neg)
  have hz₀_d1 : ∀ t : ℝ, HasDerivAt z₀ ((1 / 4) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert h1.const_mul (-(1 / 4 : ℝ)) using 1; ring
  have hz₀_d2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Real.exp (-s))
      (-(1 / 4) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert h1.const_mul (1 / 4 : ℝ) using 1; ring
  obtain ⟨z, hz0_eq, hz_sol, hz_ic⟩ := exists_isTrafficSolution (α := 2) (ω := 1) (d := 2)
    (by norm_num) one_pos hz₀_c2.continuous.continuousOn (fun k ↦ -(k : ℝ) * 2) (fun _ ↦ 0)
  have hsqrt2_le : √2 * 1 ≤ (2 : ℝ) := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hd1 : EqOn (derivWithin (z 0) (Ici 0)) (fun t ↦ (1 / 4) * Real.exp (-t)) (Ici 0) := by
    rw [hz0_eq]; exact derivWithin_eq_of_hasDerivAt hz₀_d1
  have hd2 : EqOn (derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0))
      (fun t ↦ -(1 / 4) * Real.exp (-t)) (Ici 0) := by
    intro t ht
    exact ((hz₀_d2 t).hasDerivWithinAt.congr hd1 (hd1 ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hcomb_eq : ∀ t ∈ Ici (0 : ℝ),
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + 2 * derivWithin (z 0) (Ici 0) t =
        (1 / 4) * Real.exp (-1 * t) := fun t ht ↦ by
    rw [hd2 ht, hd1 ht]; simp; ring
  have hz₀_int : IntegrableOn (fun t ↦
      derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + 2 * derivWithin (z 0) (Ici 0) t)
      (Ici 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ici one_pos).const_mul (1 / 4))
      (fun t ht ↦ (hcomb_eq t ht).symm) measurableSet_Ici
  have hσ : (1 / 1 : ℝ) * ∫ t in Ici (0 : ℝ),
      |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t + 2 * derivWithin (z 0) (Ici 0) t| ≤
      (1 / 8 : ℝ) * 2 := by
    have hcon : Set.EqOn
        (fun t ↦ |derivWithin (derivWithin (z 0) (Ici 0)) (Ici 0) t +
          2 * derivWithin (z 0) (Ici 0) t|)
        (fun t ↦ (1 / 4) * Real.exp (-1 * t)) (Ici 0) := fun t ht ↦ by
      dsimp only
      rw [hcomb_eq t ht, abs_of_pos (by positivity)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici hcon,
      MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ici one_pos]
    norm_num
  have hr_single : ∀ m : ℕ, m ≠ 0 → spacing z (m + 1) 0 - 2 = 0 := fun m hm ↦ by
    rw [spacing_apply, Nat.add_sub_cancel, (hz_ic m (Nat.pos_of_ne_zero hm)).1,
      (hz_ic (m + 1) (by omega)).1]
    push_cast; ring
  have hr0_val : |spacing z (0 + 1) 0 - 2| = 1 / 4 := by
    rw [zero_add, spacing_apply, Nat.sub_self, hz0_eq, (hz_ic 1 le_rfl).1]
    dsimp [z₀]
    norm_num
  obtain ⟨hr_sum, hr_tsum⟩ := tsum_ite_eq_single_abs hr_single
  have hθ : ∑' m : ℕ, |spacing z (m + 1) 0 - 2| ≤ (1 / 8 : ℝ) * 2 := by
    rw [hr_tsum, hr0_val]; norm_num
  have hv_single : ∀ m : ℕ, m ≠ 0 →
      derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0 = 0 := fun m hm ↦ by
    rw [(hz_ic m (Nat.pos_of_ne_zero hm)).2, (hz_ic (m + 1) (by omega)).2, sub_self]
  have hv0_val : |derivWithin (z 0) (Ici 0) 0 - derivWithin (z (0 + 1)) (Ici 0) 0| = 1 / 4 := by
    rw [zero_add, hd1 le_rfl, (hz_ic 1 le_rfl).2]
    norm_num
  obtain ⟨hv_sum, hv_tsum⟩ := tsum_ite_eq_single_abs hv_single
  have hβ : ∑' m : ℕ, |derivWithin (z m) (Ici 0) 0 - derivWithin (z (m + 1)) (Ici 0) 0| ≤
      (1 / 4 : ℝ) := by
    rw [hv_tsum, hv0_val]
  have hsmall : (1 / 8 : ℝ) + (1 / 4) / (1 * 2) + 1 / 8 < 1 / 2 := by norm_num
  have hstrict := th_stability_5_strict (α := 2) (ω := 1) (d := 2) (σ := 1 / 8) (θ := 1 / 8)
    (β := 1 / 4) one_pos hsqrt2_le (by norm_num) (by norm_num) hz_sol
    (hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2) hz₀_int hσ hr_sum hθ hv_sum hβ (by norm_num)
  have hsafe := th_stability_5_safety (α := 2) (ω := 1) (d := 2) (σ := 1 / 8) (θ := 1 / 8)
    (β := 1 / 4) one_pos hsqrt2_le (by norm_num) (by norm_num) hz_sol
    (hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2) hz₀_int hσ hr_sum hθ hv_sum hβ hsmall
  exact ⟨2, 1, 2, 1 / 8, 1 / 8, 1 / 4, z, one_pos, hsqrt2_le, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hz_sol, hz0_eq ▸ IsC2OnIci.of_contDiff hz₀_c2,
    hz₀_int, hσ, hr_sum, hθ, hv_sum, hβ, hsmall,
    hsafe.1, hstrict.1, hstrict.2.1, hstrict.2.2, hsafe.2⟩

end Papers.arxiv_1512_08185
