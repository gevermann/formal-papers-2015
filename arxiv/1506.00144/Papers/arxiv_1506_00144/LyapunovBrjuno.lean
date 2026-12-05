module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José de Jesús Hernández Serda, "On the
   classificaction of irrational numbers", arXiv:1506.00144 (v2),
   https://arxiv.org/abs/1506.00144v2. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_1506_00144.Defs

import PaperLib.Algebra.ContinuedFractions.Evaluation
import Papers.arxiv_1506_00144.GaussErgodic
import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Gauss Map Differentiability, Lyapunov Exponents, Brjuno, and Diophantine Classes

This module formalizes the dynamical properties of the Gauss map `GenContFract.gaussMap`,
equivalent expressions for the pointwise upper and lower Lyapunov exponents `λ⁺`, `λ⁻`, and `λ`,
the digit Lyapunov exponent inequality `κ ≤ λ`, `Theorem` (`\label{Lyapunov_Diophantine}`:
bounded type implies `λ⁺ < ∞`, finite usual Lyapunov exponent `λ` implies `D(+)`, and finite
upper Lyapunov exponent `λ⁺ < ∞` implies `D(∞)`) from `arXiv:1506.00144v2`, together with the
supplementary Brjuno implication and sharpness witness `[0; 1, 2, 3, 4, 5, …]` retained from `v1`.

## Main declarations

- `hasDerivAt_gaussMap_of_not_int_inv`, `hasDerivAt_gaussMap_of_irrational`,
  `gaussDeriv_of_irrational`, `log_abs_gaussDeriv_of_irrational`,
  `gaussDeriv_eq_zero_of_zero_or_inv_int`, `log_abs_gaussDeriv_nonneg_of_mem_Icc`,
  `measurable_log_abs_gaussDeriv`: differentiability, exact derivative formula, nonnegativity on
  `[0, 1]`, and Borel measurability of `x ↦ Real.log |gaussDeriv x|`.
- `hasDerivAt_iterate_gaussMap_of_irrational`, `log_abs_deriv_iterate_gaussMap_eq_birkhoffSum`:
  chain rule along iterates `G^n` and Birkhoff sum identity.
- `upperLyapunovExp_gaussMap`, `lowerLyapunovExp_gaussMap`, `hasLyapunovExp_gaussMap_iff`:
  shift invariance of `λ⁺`, `λ⁻`, and `HasLyapunovExp` under `GenContFract.gaussMap`.
- `upperLyapunovExp_eq_limsup_two_mul_log_den`, `lowerLyapunovExp_eq_liminf_two_mul_log_den`,
  `hasLyapunovExp_iff_tendsto_two_mul_log_den`, `upperLyapunovExp_eq_limsup_neg_log_dist`,
  `lowerLyapunovExp_eq_neg_limsup_log_dist`: equivalent convergent-denominator and
  rational-distance expressions for `λ⁺`, `λ⁻`, and `λ`.
- `log_gaussDigit_le_log_abs_gaussDeriv`, `log_abs_gaussDeriv_le_two_mul_log_gaussDigit_add_one`,
  `upperDigitLyapunovExp_le_upperLyapunovExp`, `measureDigitLyapunovExp_le_measureLyapunovExp`,
  `measureDigitLyapunovExp_le_measureLyapunovExp_of_isGaussInvariantProb`,
  `two_mul_log_goldenRatio_le_lowerLyapunovExp`: digit bounds `κ⁺ ≤ λ⁺`, `κ_μ ≤ λ_μ` (for every
  `μ ∈ ℳ_G`), and the golden-ratio universal lower bound `2 log φ ≤ λ⁻(α)`.
- `isBrjuno_of_upperLyapunovExp_lt_top`, `exists_isBrjuno_upperLyapunovExp_eq_top`: supplementary
  Brjuno implication (present in `v1` and removed from `v2`) and the `[0; 1, 2, 3, 4, 5, …]`
  witness with `IsBrjuno α` and `λ⁺(α) = ⊤`.
- `upperLyapunovExp_le_two_mul_log_of_partialQuotient_le`,
  `upperLyapunovExp_lt_top_of_isBoundedType`, `isQuadraticIrrational_upperLyapunovExp_lt_top`,
  `mem_diophantineAll_of_hasLyapunovExp`, `mem_diophantineAll_of_lower_eq_upper`,
  `mem_diophantineUnion_of_upperLyapunovExp_lt_top`: `Theorem` (`\label{Lyapunov_Diophantine}`:
  bounded type upper bound with corrected factor of `2`, `HasLyapunovExp α L → α ∈ D(+)`, and
  `λ⁺(α) < ⊤ → α ∈ D(∞)`).

## Source correspondence (`arXiv:1506.00144v2`)

- `main.tex:142-143`: Gauss map derivative, chain rule, and equivalent `limsup` formula for
  `λ⁺(α)` (together with `λ⁻(α)`).
- `main.tex:145-149, 154-171, 187`: Digit bounds `log a₁(x) ≤ log |G'(x)| ≤ 2 log(a₁(x) + 1)`,
  `Theorem`, and quadratic irrational consequence.
- `v1` (removed in `v2`): `isBrjuno_of_upperLyapunovExp_lt_top`,
  `exists_isBrjuno_upperLyapunovExp_eq_top`, and `two_mul_log_goldenRatio_le_lowerLyapunovExp`.

## Formalization notes

See `Papers/arxiv_1506_00144/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full discrepancy notes:
- `main.tex:143`: `λ⁺(α) = -limsup (1/n) log |α - p_n/q_n|` equals `λ⁻(α)` rather than `λ⁺(α)`
  when `λ⁻(α) < λ⁺(α)`; proved here as `lowerLyapunovExp_eq_neg_limsup_log_dist` alongside
  `upperLyapunovExp_eq_limsup_neg_log_dist`.
- `main.tex:154-171`: `λ⁺(α) < ∞` implies `α ∈ D(∞)` (not `D(+)` in general), whereas existence
  of the usual Lyapunov exponent `HasLyapunovExp α L` (equivalently `λ⁻(α) = λ⁺(α) < ⊤`)
  implies `α ∈ D(+)`; the bounded-type upper bound is `2 log(M + 1)` rather than `log(M + 1)`.
-/

namespace Papers.arxiv_1506_00144

open Filter MeasureTheory Set
open scoped ENNReal Topology

public section

/-! ### 1. Gauss Map Differentiability, Explicit `gaussDeriv`, and Measurability -/

/-- Away from `0` and reciprocals of integers, `GenContFract.gaussMap` agrees locally with
`y ↦ y⁻¹ - ⌊x⁻¹⌋` and therefore has derivative `-(x⁻¹ ^ 2)`. -/
theorem hasDerivAt_gaussMap_of_not_int_inv {x : ℝ} (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x⁻¹ ≠ k) :
    HasDerivAt (GenContFract.gaussMap : ℝ → ℝ) (-(x⁻¹ ^ 2)) x := by
  set n : ℤ := ⌊x⁻¹⌋
  have hlt_lo : (n : ℝ) < x⁻¹ :=
    (Int.floor_le x⁻¹).lt_of_ne (fun h ↦ hx n h.symm)
  have hlt_hi : x⁻¹ < (n : ℝ) + 1 := Int.lt_floor_add_one x⁻¹
  have hcont : ContinuousAt (fun y : ℝ ↦ y⁻¹) x := continuousAt_inv₀ hx0
  have hmem : (fun y : ℝ ↦ y⁻¹) ⁻¹' Ioo (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlt_lo, hlt_hi⟩)
  have heq : (GenContFract.gaussMap : ℝ → ℝ) =ᶠ[𝓝 x] fun y : ℝ ↦ y⁻¹ - (n : ℝ) := by
    filter_upwards [hmem] with y hy
    have hfl : ⌊y⁻¹⌋ = n := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    rw [GenContFract.gaussMap_eq_fract_inv, Int.fract, hfl]
  have hd : HasDerivAt (fun y : ℝ ↦ y⁻¹ - (n : ℝ)) (-(x⁻¹ ^ 2)) x := by
    simpa [inv_pow] using (hasDerivAt_inv hx0).sub_const (n : ℝ)
  exact hd.congr_of_eventuallyEq heq

/-- At every irrational real number `x`, `GenContFract.gaussMap` has derivative `-(x⁻¹ ^ 2)`. -/
theorem hasDerivAt_gaussMap_of_irrational {x : ℝ} (hx : Irrational x) :
    HasDerivAt (GenContFract.gaussMap : ℝ → ℝ) (-(x⁻¹ ^ 2)) x :=
  hasDerivAt_gaussMap_of_not_int_inv hx.ne_zero fun k hk ↦ hx.inv.ne_int k hk

/-- Explicit value `gaussDeriv x = -(x⁻¹ ^ 2)` at every irrational `x : ℝ`. -/
theorem gaussDeriv_of_irrational {x : ℝ} (hx : Irrational x) :
    gaussDeriv x = -(x⁻¹ ^ 2) := by
  rw [gaussDeriv_def]
  exact (hasDerivAt_gaussMap_of_irrational hx).deriv

/-- Explicit value `gaussDeriv x = -(x⁻¹ ^ 2)` whenever `x ≠ 0` and `x⁻¹` is not an integer. -/
theorem gaussDeriv_of_not_int_inv {x : ℝ} (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x⁻¹ ≠ k) :
    gaussDeriv x = -(x⁻¹ ^ 2) := by
  rw [gaussDeriv_def]
  exact (hasDerivAt_gaussMap_of_not_int_inv hx0 hx).deriv

/-- Logarithmic derivative `Real.log |gaussDeriv x| = -2 * Real.log |x|` at every
irrational `x`. -/
theorem log_abs_gaussDeriv_of_irrational {x : ℝ} (hx : Irrational x) :
    Real.log |gaussDeriv x| = -2 * Real.log |x| := by
  rw [gaussDeriv_of_irrational hx, abs_neg, abs_of_nonneg (sq_nonneg _), Real.log_pow,
    Real.log_inv, Real.log_abs]
  ring

/-- On `(0, 1)` (or any `x > 0`), `Real.log |gaussDeriv x| = -2 * Real.log x` for
irrational `x`. -/
theorem log_abs_gaussDeriv_of_pos_irrational {x : ℝ} (hx0 : 0 < x) (hx : Irrational x) :
    Real.log |gaussDeriv x| = -2 * Real.log x := by
  rw [log_abs_gaussDeriv_of_irrational hx, abs_of_pos hx0]

private lemma not_continuousAt_gaussMap_zero :
    ¬ ContinuousAt (GenContFract.gaussMap : ℝ → ℝ) 0 := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2)⁻¹
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  have hgu : ∀ n : ℕ, GenContFract.gaussMap (u n) = 1 / 2 := by
    intro n
    rw [GenContFract.gaussMap_eq_fract_inv, inv_inv, Int.fract_natCast_add]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hlim1 : Tendsto (fun n ↦ GenContFract.gaussMap (u n)) atTop (𝓝 (1 / 2)) := by
    simp_rw [hgu]; exact tendsto_const_nhds
  have hlim2 : Tendsto (fun n ↦ GenContFract.gaussMap (u n)) atTop (𝓝 0) := by
    have h := hcont.tendsto.comp hu_tend
    rw [GenContFract.gaussMap_zero] at h
    exact h
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim2
  norm_num at heq

private lemma not_continuousAt_gaussMap_inv_int {k : ℤ} (hk : k ≠ 0) :
    ¬ ContinuousAt (GenContFract.gaussMap : ℝ → ℝ) (k : ℝ)⁻¹ := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ ((k : ℝ) - 1 / ((n : ℝ) + 2))⁻¹
  have hsub_tend : Tendsto (fun n : ℕ ↦ (k : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (k : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hu_tend : Tendsto u atTop (𝓝 (k : ℝ)⁻¹) := hsub_tend.inv₀ hkR
  have hgu : ∀ n : ℕ, 1 / 2 ≤ GenContFract.gaussMap (u n) := by
    intro n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hfrac_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn2
    have hfl : ⌊(k : ℝ) - 1 / ((n : ℝ) + 2)⌋ = k - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
      constructor <;> linarith
    rw [GenContFract.gaussMap_eq_fract_inv, inv_inv, Int.fract, hfl, Int.cast_sub, Int.cast_one]
    linarith
  have hlim1 : Tendsto (fun n ↦ GenContFract.gaussMap (u n)) atTop (𝓝 0) := by
    have h := hcont.tendsto.comp hu_tend
    rw [GenContFract.gaussMap_inv_intCast] at h
    exact h
  have hge : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto' hlim1 hgu
  norm_num at hge

/-- At `x = 0` or `x = k⁻¹` (`k : ℤ`, `k ≠ 0`), `GenContFract.gaussMap` is discontinuous and hence
has `gaussDeriv x = 0` by Mathlib's `deriv_zero_of_not_differentiableAt`. -/
theorem gaussDeriv_eq_zero_of_zero_or_inv_int {x : ℝ}
    (h : x = 0 ∨ ∃ k : ℤ, k ≠ 0 ∧ x = (k : ℝ)⁻¹) :
    gaussDeriv x = 0 := by
  rw [gaussDeriv_def]
  apply deriv_zero_of_not_differentiableAt
  intro hdiff
  rcases h with rfl | ⟨k, hk, rfl⟩
  · exact not_continuousAt_gaussMap_zero hdiff.continuousAt
  · exact not_continuousAt_gaussMap_inv_int hk hdiff.continuousAt

private lemma zero_or_inv_int_iff (x : ℝ) :
    (x = 0 ∨ ∃ k : ℤ, k ≠ 0 ∧ x = (k : ℝ)⁻¹) ↔ x ∈ range (fun k : ℤ ↦ (k : ℝ)⁻¹) := by
  constructor
  · rintro (rfl | ⟨k, _, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · left; simp
    · right; exact ⟨k, hk, rfl⟩

/-- Explicit global formula for `Real.log |gaussDeriv x|` on all of `ℝ` away from `0` and inverse
integers. -/
theorem log_abs_gaussDeriv_of_not_mem_range_inv_int {x : ℝ}
    (hx : x ∉ range (fun k : ℤ ↦ (k : ℝ)⁻¹)) :
    Real.log |gaussDeriv x| = -2 * Real.log |x| := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx ⟨0, by simp [h0]⟩
  have hnot : ∀ k : ℤ, x⁻¹ ≠ k := fun k hk ↦ hx ⟨k, by dsimp only; rw [← hk, inv_inv]⟩
  rw [gaussDeriv_of_not_int_inv hx0 hnot, abs_neg, abs_of_nonneg (sq_nonneg _), Real.log_pow,
    Real.log_inv, Real.log_abs]
  ring

/-- On `[0, 1]`, `Real.log |gaussDeriv x| ≥ 0` everywhere (using `log 0 = 0` at
discontinuities). -/
theorem log_abs_gaussDeriv_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.log |gaussDeriv x| := by
  by_cases hsing : x ∈ range (fun k : ℤ ↦ (k : ℝ)⁻¹)
  · rw [gaussDeriv_eq_zero_of_zero_or_inv_int ((zero_or_inv_int_iff x).mpr hsing), abs_zero,
      Real.log_zero]
  · rw [log_abs_gaussDeriv_of_not_mem_range_inv_int hsing]
    have hx0 : 0 < x := hx.1.lt_of_ne' fun h0 ↦ hsing ⟨0, by simp [h0]⟩
    have hx1 : x < 1 := hx.2.lt_of_ne fun h1 ↦ hsing ⟨1, by simp [h1]⟩
    rw [abs_of_pos hx0]
    have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
    linarith

/-- Borel measurability of `x ↦ Real.log |gaussDeriv x|` on `ℝ`. -/
theorem measurable_log_abs_gaussDeriv :
    Measurable (fun x : ℝ ↦ Real.log |gaussDeriv x|) := by
  classical
  have hmeas_set : MeasurableSet (range (fun k : ℤ ↦ (k : ℝ)⁻¹)) :=
    (countable_range _).measurableSet
  have hmeas_fn : Measurable (fun x : ℝ ↦ -2 * Real.log |x|) :=
    measurable_const.mul continuous_abs.measurable.log
  have heq : (fun x : ℝ ↦ Real.log |gaussDeriv x|) =
      fun x : ℝ ↦ if x ∈ range (fun k : ℤ ↦ (k : ℝ)⁻¹) then 0 else -2 * Real.log |x| := by
    ext x
    split_ifs with hsing
    · rw [gaussDeriv_eq_zero_of_zero_or_inv_int ((zero_or_inv_int_iff x).mpr hsing), abs_zero,
        Real.log_zero]
    · exact log_abs_gaussDeriv_of_not_mem_range_inv_int hsing
  rw [heq]
  exact Measurable.ite hmeas_set measurable_const hmeas_fn

/-- Iterates of `GenContFract.gaussMap` preserve irrationality on all of `ℝ`. -/
theorem irrational_iterate_gaussMap {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Irrational ((GenContFract.gaussMap : ℝ → ℝ)^[n] α) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact GenContFract.Irrational.gaussMap ih

/-- Chain rule for iterates of `GenContFract.gaussMap` at any irrational `α : ℝ`. -/
theorem hasDerivAt_iterate_gaussMap_of_irrational {α : ℝ} (hα : Irrational α) (n : ℕ) :
    HasDerivAt ((GenContFract.gaussMap : ℝ → ℝ)^[n])
      (∏ j ∈ Finset.range n, gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] α)) α := by
  induction n with
  | zero =>
    simpa using hasDerivAt_id α
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    have hirr_n := irrational_iterate_gaussMap hα n
    have hstep : HasDerivAt (GenContFract.gaussMap : ℝ → ℝ)
        (gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[n] α))
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] α) := by
      rw [gaussDeriv_of_irrational hirr_n]
      exact hasDerivAt_gaussMap_of_irrational hirr_n
    exact hstep.comp α ih

/-- Exact Birkhoff-sum identity `log |(G^n)'(α)| = ∑_{j < n} log |G'(G^j α)|` for
irrational `α : ℝ`. -/
theorem log_abs_deriv_iterate_gaussMap_eq_birkhoffSum {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Real.log |deriv ((GenContFract.gaussMap : ℝ → ℝ)^[n]) α| =
      birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) (fun x ↦ Real.log |gaussDeriv x|) n α := by
  rw [(hasDerivAt_iterate_gaussMap_of_irrational hα n).deriv, Real.log_abs, Real.log_prod]
  · simp [birkhoffSum, Real.log_abs]
  · intro j _
    have hirr_j := irrational_iterate_gaussMap hα j
    rw [gaussDeriv_of_irrational hirr_j]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hirr_j.ne_zero))

/-! ### 2. Shift Invariance and Equivalent Formulas for `λ⁺`, `λ⁻`, `λ` -/

private lemma limsup_mul_add_le_of_tendsto {s t u : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 1)) (ht : Tendsto t atTop (𝓝 0)) :
    limsup (fun n ↦ ((s n * u n + t n : ℝ) : EReal)) atTop ≤
      limsup (fun n ↦ (u n : EReal)) atTop := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  obtain ⟨w, hw1, hw2⟩ := EReal.exists_between_coe_real hz
  have hwR : w < z := EReal.coe_lt_coe_iff.mp hw2
  have hev_u : ∀ᶠ n in atTop, (u n : EReal) < (w : EReal) :=
    eventually_lt_of_limsup_lt hw1
  have hev_s : ∀ᶠ n in atTop, (0 : ℝ) < s n :=
    hs.eventually (Ioi_mem_nhds zero_lt_one)
  have hlim_w : Tendsto (fun n ↦ s n * w + t n) atTop (𝓝 w) := by
    simpa using (hs.mul_const w).add ht
  have hev_w : ∀ᶠ n in atTop, s n * w + t n < z :=
    (tendsto_order.mp hlim_w).2 z hwR
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_u, hev_s, hev_w] with n hun hsn hwn
  have hunR : u n < w := EReal.coe_lt_coe_iff.mp hun
  have hmul : s n * u n ≤ s n * w := mul_le_mul_of_nonneg_left hunR.le hsn.le
  exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma limsup_mul_add_eq {s t u : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 1)) (ht : Tendsto t atTop (𝓝 0)) :
    limsup (fun n ↦ ((s n * u n + t n : ℝ) : EReal)) atTop =
      limsup (fun n ↦ (u n : EReal)) atTop := by
  refine le_antisymm (limsup_mul_add_le_of_tendsto hs ht) ?_
  have hs_pos : ∀ᶠ n in atTop, (0 : ℝ) < s n :=
    hs.eventually (Ioi_mem_nhds zero_lt_one)
  have hs' : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 1) := by
    simpa using hs.inv₀ one_ne_zero
  have ht' : Tendsto (fun n ↦ -(s n)⁻¹ * t n) atTop (𝓝 0) := by
    simpa using (hs.inv₀ one_ne_zero).neg.mul ht
  have hcongr : (fun n ↦ (u n : EReal)) =ᶠ[atTop]
      fun n ↦ (((s n)⁻¹ * (s n * u n + t n) + -(s n)⁻¹ * t n : ℝ) : EReal) := by
    filter_upwards [hs_pos] with n hsn
    congr 1
    field_simp [hsn.ne']
    ring
  rw [Filter.limsup_congr hcongr]
  exact limsup_mul_add_le_of_tendsto hs' ht'

private lemma liminf_mul_add_eq {s t u : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 1)) (ht : Tendsto t atTop (𝓝 0)) :
    liminf (fun n ↦ ((s n * u n + t n : ℝ) : EReal)) atTop =
      liminf (fun n ↦ (u n : EReal)) atTop := by
  have h1 : ∀ w : ℕ → ℝ,
      liminf (fun n ↦ (w n : EReal)) atTop =
        -limsup (fun n ↦ ((-w n : ℝ) : EReal)) atTop := by
    intro w
    rw [← EReal.liminf_neg]
    congr 1
    ext n
    simp
  rw [h1 (fun n ↦ s n * u n + t n), h1 u]
  congr 1
  have hneg : (fun n ↦ ((-(s n * u n + t n) : ℝ) : EReal)) =
      fun n ↦ ((s n * (-u n) + (-t n) : ℝ) : EReal) := by
    ext n; congr 1; ring
  rw [hneg]
  exact limsup_mul_add_eq hs (by simpa using ht.neg)

private lemma limsup_add_eq_of_tendsto_zero {u v : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) :
    limsup (fun n ↦ (v n : EReal)) atTop = limsup (fun n ↦ (u n : EReal)) atTop := by
  have heq : (fun n ↦ (v n : EReal)) =
      fun n ↦ (((1 : ℝ) * u n + (v n - u n) : ℝ) : EReal) := by
    ext n; congr 1; ring
  rw [heq]
  exact limsup_mul_add_eq tendsto_const_nhds hdiff

private lemma liminf_add_eq_of_tendsto_zero {u v : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) :
    liminf (fun n ↦ (v n : EReal)) atTop = liminf (fun n ↦ (u n : EReal)) atTop := by
  have heq : (fun n ↦ (v n : EReal)) =
      fun n ↦ (((1 : ℝ) * u n + (v n - u n) : ℝ) : EReal) := by
    ext n; congr 1; ring
  rw [heq]
  exact liminf_mul_add_eq tendsto_const_nhds hdiff

private lemma birkhoffAverage_succ_eq_shift (f : ℝ → ℝ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    birkhoffAverage ℝ f g (n + 1) x =
      ((n : ℝ) / ((n : ℝ) + 1)) * birkhoffAverage ℝ f g n (f x) + g x / ((n : ℝ) + 1) := by
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [birkhoffAverage, birkhoffAverage, birkhoffSum_succ_apply', smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [birkhoffSum_zero_apply]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    field_simp [hden, hnR]
    ring

private lemma limsup_comp_add_one (u : ℕ → EReal) :
    limsup (fun n : ℕ ↦ u (n + 1)) atTop = limsup u atTop := by
  change limsup (u ∘ fun n : ℕ ↦ n + 1) atTop = limsup u atTop
  rw [Filter.limsup_comp, Filter.map_add_atTop_eq_nat]

private lemma liminf_comp_add_one (u : ℕ → EReal) :
    liminf (fun n : ℕ ↦ u (n + 1)) atTop = liminf u atTop := by
  change liminf (u ∘ fun n : ℕ ↦ n + 1) atTop = liminf u atTop
  rw [Filter.liminf_comp, Filter.map_add_atTop_eq_nat]

private lemma tendsto_div_add_one_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Shift invariance of `upperLyapunovExp` under `GenContFract.gaussMap`. -/
theorem upperLyapunovExp_gaussMap (α : ℝ) :
    upperLyapunovExp (GenContFract.gaussMap α) = upperLyapunovExp α := by
  let g : ℝ → ℝ := fun x ↦ Real.log |gaussDeriv x|
  let u : ℕ → ℝ := fun n ↦ birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g n
    (GenContFract.gaussMap α)
  rw [upperLyapunovExp_def, upperLyapunovExp_def]
  rw [← limsup_comp_add_one (fun n ↦
    ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g n α : ℝ) : EReal))]
  have hveq : (fun n : ℕ ↦ ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g (n + 1) α :
      ℝ) : EReal)) =
      fun n : ℕ ↦ ((((n : ℝ) / ((n : ℝ) + 1)) * u n + g α / ((n : ℝ) + 1) : ℝ) : EReal) := by
    ext n; congr 1; exact birkhoffAverage_succ_eq_shift GenContFract.gaussMap g n α
  rw [hveq]
  exact (limsup_mul_add_eq (tendsto_natCast_div_add_atTop (1 : ℝ))
    (tendsto_div_add_one_zero (g α))).symm

/-- Shift invariance of `lowerLyapunovExp` under `GenContFract.gaussMap`. -/
theorem lowerLyapunovExp_gaussMap (α : ℝ) :
    lowerLyapunovExp (GenContFract.gaussMap α) = lowerLyapunovExp α := by
  let g : ℝ → ℝ := fun x ↦ Real.log |gaussDeriv x|
  let u : ℕ → ℝ := fun n ↦ birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g n
    (GenContFract.gaussMap α)
  rw [lowerLyapunovExp_def, lowerLyapunovExp_def]
  rw [← liminf_comp_add_one (fun n ↦
    ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g n α : ℝ) : EReal))]
  have hveq : (fun n : ℕ ↦ ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g (n + 1) α :
      ℝ) : EReal)) =
      fun n : ℕ ↦ ((((n : ℝ) / ((n : ℝ) + 1)) * u n + g α / ((n : ℝ) + 1) : ℝ) : EReal) := by
    ext n; congr 1; exact birkhoffAverage_succ_eq_shift GenContFract.gaussMap g n α
  rw [hveq]
  exact (liminf_mul_add_eq (tendsto_natCast_div_add_atTop (1 : ℝ))
    (tendsto_div_add_one_zero (g α))).symm

/-- Shift invariance of `HasLyapunovExp` under `GenContFract.gaussMap`. -/
theorem hasLyapunovExp_gaussMap_iff (α : ℝ) {L : ℝ} :
    HasLyapunovExp (GenContFract.gaussMap α) L ↔ HasLyapunovExp α L := by
  let g : ℝ → ℝ := fun x ↦ Real.log |gaussDeriv x|
  have hs := tendsto_natCast_div_add_atTop (1 : ℝ)
  have ht := tendsto_div_add_one_zero (g α)
  rw [hasLyapunovExp_iff, hasLyapunovExp_iff]
  constructor
  · intro h
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hcomb : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
        birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g n (GenContFract.gaussMap α) +
        g α / ((n : ℝ) + 1)) atTop (𝓝 (1 * L + 0)) :=
      (hs.mul h).add ht
    rw [one_mul, add_zero] at hcomb
    exact hcomb.congr fun n ↦ (birkhoffAverage_succ_eq_shift GenContFract.gaussMap g n α).symm
  · intro h
    have hshift : Tendsto (fun n : ℕ ↦
        birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g (n + 1) α) atTop (𝓝 L) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr h
    have hs_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
        simpa using hs.inv₀ one_ne_zero
      exact h0.congr fun n ↦ inv_div (n : ℝ) ((n : ℝ) + 1)
    have hrec : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) *
        (birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) g (n + 1) α -
          g α / ((n : ℝ) + 1))) atTop (𝓝 (1 * (L - 0))) :=
      hs_inv.mul (hshift.sub ht)
    rw [sub_zero, one_mul] at hrec
    refine hrec.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [birkhoffAverage_succ_eq_shift GenContFract.gaussMap g n α]
    field_simp [hnR, hden]
    ring

private lemma birkhoffAverage_log_abs_gaussDeriv_sub_two_mul_log_den {α : ℝ}
    (hx : α ∈ Icc (0 : ℝ) 1) (hα : Irrational α) :
    Tendsto (fun n : ℕ ↦
      (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) -
        birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
          (fun x ↦ Real.log |gaussDeriv x|) n α) atTop (𝓝 0) := by
  have hx0 : 0 < α := hx.1.lt_of_ne' hα.ne_zero
  have hx1 : α < 1 := hx.2.lt_of_ne (by simpa using hα.ne_int 1)
  have hxIco : α ∈ Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      |(2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) -
        birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
          (fun x ↦ Real.log |gaussDeriv x|) n α| ≤ (2 * Real.log 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsum : birkhoffSum (GenContFract.gaussMap : ℝ → ℝ)
        (fun x ↦ Real.log |gaussDeriv x|) n α =
        2 * ∑ j ∈ Finset.range n, (-Real.log ((GenContFract.gaussMap : ℝ → ℝ)^[j] α)) := by
      rw [birkhoffSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_irr := irrational_iterate_gaussMap hα j
      have hj_mem := GenContFract.iterate_gaussMap_mem_Ico hxIco j
      have hj_pos : 0 < (GenContFract.gaussMap : ℝ → ℝ)^[j] α :=
        hj_mem.1.lt_of_ne' hj_irr.ne_zero
      rw [log_abs_gaussDeriv_of_pos_irrational hj_pos hj_irr]
      ring
    rw [birkhoffAverage, smul_eq_mul, hsum, Dynamics.den_convergent_eq_convDen hα n]
    have hdiff_eq : (2 / (n : ℝ)) * Real.log (Dynamics.convDen α n : ℝ) -
        (n : ℝ)⁻¹ * (2 * ∑ j ∈ Finset.range n,
          (-Real.log ((GenContFract.gaussMap : ℝ → ℝ)^[j] α))) =
        (2 / (n : ℝ)) * (Real.log (Dynamics.convDen α n : ℝ) -
          ∑ j ∈ Finset.range n, (-Real.log ((GenContFract.gaussMap : ℝ → ℝ)^[j] α))) := by
      field_simp [hnR.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (div_pos two_pos hnR)]
    have hpsi := abs_log_convDen_sub_sum_neg_log_le hxIco hα n
    calc (2 / (n : ℝ)) * |Real.log (Dynamics.convDen α n : ℝ) -
          ∑ j ∈ Finset.range n, (-Real.log ((GenContFract.gaussMap : ℝ → ℝ)^[j] α))|
        ≤ (2 / (n : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hpsi (div_nonneg zero_le_two hnR.le)
      _ = (2 * Real.log 2) / (n : ℝ) := by ring
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2))
  filter_upwards [hbound] with n hn
  simpa [Real.norm_eq_abs] using hn

/-- Equivalent denominator formula `λ⁺(α) = limsup (2/n) log q_n` for irrational `α ∈ [0, 1]`. -/
theorem upperLyapunovExp_eq_limsup_two_mul_log_den {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) :
    upperLyapunovExp α =
      limsup (fun n : ℕ ↦ ((((2 : ℝ) / n) * Real.log ((α.convergent n).den : ℝ)) : EReal))
        atTop := by
  rw [upperLyapunovExp_def]
  exact (limsup_add_eq_of_tendsto_zero
    (birkhoffAverage_log_abs_gaussDeriv_sub_two_mul_log_den hx hα)).symm

/-- Equivalent denominator formula `λ⁻(α) = liminf (2/n) log q_n` for irrational `α ∈ [0, 1]`. -/
theorem lowerLyapunovExp_eq_liminf_two_mul_log_den {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) :
    lowerLyapunovExp α =
      liminf (fun n : ℕ ↦ ((((2 : ℝ) / n) * Real.log ((α.convergent n).den : ℝ)) : EReal))
        atTop := by
  rw [lowerLyapunovExp_def]
  exact (liminf_add_eq_of_tendsto_zero
    (birkhoffAverage_log_abs_gaussDeriv_sub_two_mul_log_den hx hα)).symm

/-- Equivalence of `HasLyapunovExp α L` and `(2/n) log q_n → L` for irrational `α ∈ [0, 1]`. -/
theorem hasLyapunovExp_iff_tendsto_two_mul_log_den {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) {L : ℝ} :
    HasLyapunovExp α L ↔
      Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ)) atTop (𝓝 L) := by
  have hdiff := birkhoffAverage_log_abs_gaussDeriv_sub_two_mul_log_den hx hα
  rw [hasLyapunovExp_iff]
  constructor
  · intro h
    simpa using h.add hdiff
  · intro h
    simpa using h.sub hdiff

/-- For `1 < α`, `GenContFract.gaussMap α = α⁻¹`. -/
theorem gaussMap_of_one_lt {α : ℝ} (hα : 1 < α) :
    GenContFract.gaussMap α = α⁻¹ := by
  rw [GenContFract.gaussMap_eq_fract_inv]
  exact Int.fract_eq_self.mpr ⟨inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ hα⟩

/-- For `1 < α`, `G^2(α) = Int.fract α`, so `λ⁺(α) = λ⁺(Int.fract α)`. -/
theorem upperLyapunovExp_eq_upperLyapunovExp_fract_of_one_lt {α : ℝ} (h1 : 1 < α) :
    upperLyapunovExp α = upperLyapunovExp (Int.fract α) := by
  have hG1 : GenContFract.gaussMap α = α⁻¹ := gaussMap_of_one_lt h1
  have hG2 : GenContFract.gaussMap (GenContFract.gaussMap α) = Int.fract α := by
    rw [hG1, GenContFract.gaussMap_eq_fract_inv, inv_inv]
  rw [← upperLyapunovExp_gaussMap α,
    ← upperLyapunovExp_gaussMap (GenContFract.gaussMap α), hG2]

private lemma neg_log_dist_bounds_of_irrational {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) ≤
        -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)| ∧
      -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)| ≤
        (((n : ℝ) + 1) / (n : ℝ)) *
          ((2 / ((n + 1 : ℕ) : ℝ)) * Real.log ((α.convergent (n + 1)).den : ℝ)) +
          Real.log 2 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hqn_pos : (0 : ℝ) < ((α.convergent n).den : ℝ) := Nat.cast_pos.mpr (α.convergent n).pos
  have hqn1_pos : (0 : ℝ) < ((α.convergent (n + 1)).den : ℝ) :=
    Nat.cast_pos.mpr (α.convergent (n + 1)).pos
  have hmono : ((α.convergent n).den : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast Real.monotone_den_convergent α n.le_succ
  have hlog_mono : Real.log ((α.convergent n).den : ℝ) ≤
      Real.log ((α.convergent (n + 1)).den : ℝ) :=
    Real.log_le_log hqn_pos hmono
  have herr_pos : 0 < |α - (α.convergent n : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat (α.convergent n)))
  have hub := Real.abs_sub_convergent_le α n
  have hlb := Real.one_div_lt_abs_sub_convergent hα n
  have hlog_ub : Real.log |α - (α.convergent n : ℝ)| ≤
      -(Real.log ((α.convergent n).den : ℝ) + Real.log ((α.convergent (n + 1)).den : ℝ)) := by
    have h1 := Real.log_le_log herr_pos hub
    rw [one_div, Real.log_inv, Real.log_mul hqn_pos.ne' hqn1_pos.ne'] at h1
    exact h1
  have hlog_lb : -(Real.log 2 + Real.log ((α.convergent n).den : ℝ) +
      Real.log ((α.convergent (n + 1)).den : ℝ)) ≤ Real.log |α - (α.convergent n : ℝ)| := by
    have h2q : 1 / (2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) ≤
        |α - (α.convergent n : ℝ)| := by
      have hden_le : ((α.convergent n).den : ℝ) *
          (((α.convergent n).den : ℝ) + ((α.convergent (n + 1)).den : ℝ)) ≤
          2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) := by nlinarith
      exact (one_div_le_one_div_of_le (by positivity) hden_le).trans hlb.le
    have h1 := Real.log_le_log (by positivity) h2q
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hqn1_pos.ne',
      Real.log_mul (by norm_num) hqn_pos.ne'] at h1
    linarith
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  constructor
  · have hstep : (1 / (n : ℝ)) * (2 * Real.log ((α.convergent n).den : ℝ)) ≤
        (1 / (n : ℝ)) * (-Real.log |α - (α.convergent n : ℝ)|) :=
      mul_le_mul_of_nonneg_left (by linarith) hinv_nn
    linarith [show (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) =
      (1 / (n : ℝ)) * (2 * Real.log ((α.convergent n).den : ℝ)) by ring,
      show -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)| =
      (1 / (n : ℝ)) * (-Real.log |α - (α.convergent n : ℝ)|) by ring]
  · have hstep : (1 / (n : ℝ)) * (-Real.log |α - (α.convergent n : ℝ)|) ≤
        (1 / (n : ℝ)) * (2 * Real.log ((α.convergent (n + 1)).den : ℝ) + Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hinv_nn
    have hrhs : (1 / (n : ℝ)) * (2 * Real.log ((α.convergent (n + 1)).den : ℝ) + Real.log 2) =
        (((n : ℝ) + 1) / (n : ℝ)) *
          ((2 / ((n + 1 : ℕ) : ℝ)) * Real.log ((α.convergent (n + 1)).den : ℝ)) +
          Real.log 2 / (n : ℝ) := by
      have hn1R : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hnR.ne', hn1R]
    linarith [show -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)| =
      (1 / (n : ℝ)) * (-Real.log |α - (α.convergent n : ℝ)|) by ring]

/-- Distance formula `λ⁺(α) = limsup (-(1/n) log |α - p_n/q_n|)` for irrational `α ∈ [0, 1]`. -/
theorem upperLyapunovExp_eq_limsup_neg_log_dist {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) :
    upperLyapunovExp α =
      limsup (fun n : ℕ ↦
        (((-(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|) : ℝ) : EReal)) atTop := by
  let x : ℕ → ℝ := fun n ↦ (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ)
  let d : ℕ → ℝ := fun n ↦ -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|
  rw [upperLyapunovExp_eq_limsup_two_mul_log_den hx hα]
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EReal.coe_le_coe_iff.mpr (neg_log_dist_bounds_of_irrational hα hn).1
  · have hle : limsup (fun n ↦ (d n : EReal)) atTop ≤
        limsup (fun n : ℕ ↦
          ((((((n : ℝ) + 1) / (n : ℝ)) * x (n + 1) + Real.log 2 / (n : ℝ)) : ℝ) : EReal))
          atTop := by
      refine Filter.limsup_le_limsup ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact EReal.coe_le_coe_iff.mpr (neg_log_dist_bounds_of_irrational hα hn).2
    have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
        tendsto_natCast_div_add_atTop (1 : ℝ)
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =
          fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1))⁻¹ := by
        ext n; rw [inv_div]
      rw [heq]
      simpa using h1.inv₀ one_ne_zero
    have ht : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
    have hshift : limsup (fun n : ℕ ↦ (x (n + 1) : EReal)) atTop =
        limsup (fun n : ℕ ↦ (x n : EReal)) atTop :=
      limsup_comp_add_one (fun n ↦ (x n : EReal))
    exact hle.trans ((limsup_mul_add_eq hs ht).trans hshift).le

/-- Signed distance formula `λ⁻(α) = -limsup ((1/n) log |α - p_n/q_n|)` for irrational
`α ∈ [0, 1]`. -/
theorem lowerLyapunovExp_eq_neg_limsup_log_dist {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) :
    lowerLyapunovExp α =
      -limsup (fun n : ℕ ↦
        ((((1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|) : ℝ) : EReal)) atTop := by
  let x : ℕ → ℝ := fun n ↦ (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ)
  let d : ℕ → ℝ := fun n ↦ -(1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|
  have hneg : -limsup (fun n : ℕ ↦
        ((((1 / (n : ℝ)) * Real.log |α - (α.convergent n : ℝ)|) : ℝ) : EReal)) atTop =
      liminf (fun n : ℕ ↦ (d n : EReal)) atTop := by
    rw [← EReal.liminf_neg]
    congr 1
    ext n
    simp [d, EReal.coe_neg]
  rw [hneg, lowerLyapunovExp_eq_liminf_two_mul_log_den hx hα]
  refine le_antisymm ?_ ?_
  · refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EReal.coe_le_coe_iff.mpr (neg_log_dist_bounds_of_irrational hα hn).1
  · have hle : liminf (fun n ↦ (d n : EReal)) atTop ≤
        liminf (fun n : ℕ ↦
          ((((((n : ℝ) + 1) / (n : ℝ)) * x (n + 1) + Real.log 2 / (n : ℝ)) : ℝ) : EReal))
          atTop := by
      refine Filter.liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact EReal.coe_le_coe_iff.mpr (neg_log_dist_bounds_of_irrational hα hn).2
    have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
        tendsto_natCast_div_add_atTop (1 : ℝ)
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =
          fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1))⁻¹ := by
        ext n; rw [inv_div]
      rw [heq]
      simpa using h1.inv₀ one_ne_zero
    have ht : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
    have hshift : liminf (fun n : ℕ ↦ (x (n + 1) : EReal)) atTop =
        liminf (fun n : ℕ ↦ (x n : EReal)) atTop :=
      liminf_comp_add_one (fun n ↦ (x n : EReal))
    exact hle.trans ((liminf_mul_add_eq hs ht).trans hshift).le

/-! ### 3. Digit Bounds and Golden-Ratio Lower Bound -/

/-- Pointwise lower digit bound `log |a₁(x)| ≤ log |G'(x)|` for irrational `x ∈ (0, 1)`. -/
theorem log_gaussDigit_le_log_abs_gaussDeriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) :
    Real.log |(GenContFract.gaussDigit x : ℝ)| ≤ Real.log |gaussDeriv x| := by
  have hxinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
  have hd_ge : (1 : ℝ) ≤ (GenContFract.gaussDigit x : ℝ) := by
    rw [GenContFract.gaussDigit_eq_floor_inv]
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hxinv_gt.le)
  have hd_le : (GenContFract.gaussDigit x : ℝ) ≤ x⁻¹ := by
    rw [GenContFract.gaussDigit_eq_floor_inv]
    exact Int.floor_le x⁻¹
  have hd_pos : 0 < (GenContFract.gaussDigit x : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  rw [abs_of_pos hd_pos, log_abs_gaussDeriv_of_pos_irrational hx.1 hirr]
  have h1 : Real.log (GenContFract.gaussDigit x : ℝ) ≤ -Real.log x := by
    rw [← Real.log_inv]
    exact Real.log_le_log hd_pos hd_le
  linarith

/-- Pointwise upper digit bound `log |G'(x)| ≤ 2 log (a₁(x) + 1)` for irrational `x ∈ (0, 1)`. -/
theorem log_abs_gaussDeriv_le_two_mul_log_gaussDigit_add_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) :
    Real.log |gaussDeriv x| ≤ 2 * Real.log ((GenContFract.gaussDigit x : ℝ) + 1) := by
  have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx.1
  have hlt : x⁻¹ < (GenContFract.gaussDigit x : ℝ) + 1 := by
    rw [GenContFract.gaussDigit_eq_floor_inv]
    exact Int.lt_floor_add_one x⁻¹
  rw [log_abs_gaussDeriv_of_pos_irrational hx.1 hirr]
  have h1 : -Real.log x ≤ Real.log ((GenContFract.gaussDigit x : ℝ) + 1) := by
    rw [← Real.log_inv]
    exact Real.log_le_log hxinv_pos hlt.le
  linarith

/-- Pointwise inequality `κ⁺(α) ≤ λ⁺(α)` for irrational `α ∈ [0, 1]`. -/
theorem upperDigitLyapunovExp_le_upperLyapunovExp {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) :
    upperDigitLyapunovExp α ≤ upperLyapunovExp α := by
  have hxIco : α ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.lt_of_ne (by simpa using hα.ne_int 1)⟩
  rw [upperDigitLyapunovExp_def, upperLyapunovExp_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
  refine EReal.coe_le_coe_iff.mpr ?_
  rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [birkhoffSum, birkhoffSum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_irr := irrational_iterate_gaussMap hα j
  have hj_Ico := GenContFract.iterate_gaussMap_mem_Ico hxIco j
  have hj_Ioo : (GenContFract.gaussMap : ℝ → ℝ)^[j] α ∈ Ioo (0 : ℝ) 1 :=
    ⟨hj_Ico.1.lt_of_ne' hj_irr.ne_zero, hj_Ico.2⟩
  exact log_gaussDigit_le_log_abs_gaussDeriv hj_Ioo hj_irr

/-- Measure-theoretic inequality `κ_μ ≤ λ_μ` for any measure `μ` giving full mass to
irrational numbers. -/
theorem measureDigitLyapunovExp_le_measureLyapunovExp (μ : Measure ℝ)
    (hrat : ∀ᵐ x ∂μ, Irrational x) :
    measureDigitLyapunovExp μ ≤ measureLyapunovExp μ := by
  rw [measureDigitLyapunovExp_def, measureLyapunovExp_def]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hrat] with x hx hirr
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1.lt_of_ne' hirr.ne_zero, hx.2.lt_of_ne (by simpa using hirr.ne_int 1)⟩
  exact ENNReal.ofReal_le_ofReal (log_gaussDigit_le_log_abs_gaussDeriv hx_Ioo hirr)

/-- Measure-theoretic inequality `κ_μ ≤ λ_μ` for every Gauss-invariant probability measure
`μ ∈ ℳ_G`, with no irrationality assumption (including measures charging `{0}` such as
`Measure.dirac 0`). -/
theorem measureDigitLyapunovExp_le_measureLyapunovExp_of_isGaussInvariantProb {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) :
    measureDigitLyapunovExp μ ≤ measureLyapunovExp μ := by
  obtain ⟨hprob, _, hmp⟩ := isGaussInvariantProb_iff.mp hμ
  have : IsProbabilityMeasure μ := hprob
  have hsub0 : ({0} : Set ℝ) ⊆ (GenContFract.gaussMap : ℝ → ℝ) ⁻¹' {0} := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    simp [GenContFract.gaussMap_zero]
  have hdiff_zero : μ (((GenContFract.gaussMap : ℝ → ℝ) ⁻¹' {0}) \ {0}) = 0 := by
    rw [measure_sdiff hsub0 (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
          (measure_ne_top μ _),
      hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet, tsub_self]
  have hae_not_diff : ∀ᵐ x ∂μ, x ∉ ((GenContFract.gaussMap : ℝ → ℝ) ⁻¹' {0}) \ {0} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hdiff_zero
  rw [measureDigitLyapunovExp_def, measureLyapunovExp_def]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_not_diff] with x hx hnd
  rcases eq_or_ne x 0 with rfl | hx0
  · have hdig0 : GenContFract.gaussDigit (0 : ℝ) = 0 := by
      rw [GenContFract.gaussDigit_eq_floor_inv]
      simp
    simp [hdig0]
  · have hgne : GenContFract.gaussMap x ≠ 0 := by
      intro hg0
      exact hnd ⟨hg0, hx0⟩
    have hnotint : ∀ k : ℤ, x⁻¹ ≠ k := by
      intro k hk
      apply hgne
      rw [GenContFract.gaussMap_eq_fract_inv, hk, Int.fract_intCast]
    have hx_pos : 0 < x := hx.1.lt_of_ne' hx0
    have hx_lt_one : x < 1 := hx.2.lt_of_ne fun h1 ↦ hnotint 1 (by simp [h1])
    have hxinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx_pos).mpr hx_lt_one
    have hd_ge : (1 : ℝ) ≤ (GenContFract.gaussDigit x : ℝ) := by
      rw [GenContFract.gaussDigit_eq_floor_inv]
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hxinv_gt.le)
    have hd_le : (GenContFract.gaussDigit x : ℝ) ≤ x⁻¹ := by
      rw [GenContFract.gaussDigit_eq_floor_inv]
      exact Int.floor_le x⁻¹
    have hd_pos : 0 < (GenContFract.gaussDigit x : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge
    have hlog_neg : Real.log x < 0 := Real.log_neg hx_pos hx_lt_one
    have hlog_deriv : Real.log |gaussDeriv x| = -2 * Real.log x := by
      rw [gaussDeriv_of_not_int_inv hx0 hnotint, abs_neg, abs_of_nonneg (sq_nonneg _),
        Real.log_pow, Real.log_inv]
      ring
    have h1 : Real.log (GenContFract.gaussDigit x : ℝ) ≤ -Real.log x := by
      rw [← Real.log_inv]
      exact Real.log_le_log hd_pos hd_le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos hd_pos, hlog_deriv]
    linarith

private lemma goldenRatio_pow_div_le_fib_succ (n : ℕ) :
    Real.goldenRatio ^ n / Real.goldenRatio ≤ (Nat.fib (n + 1) : ℝ) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hpsi_neg : Real.goldenConj < 0 := Real.goldenConj_neg
  have hfib_le : (Nat.fib n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.fib_mono n.le_succ)
  have hmul : -Real.goldenConj * (Nat.fib n : ℝ) ≤ -Real.goldenConj * (Nat.fib (n + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left hfib_le (neg_nonneg.mpr hpsi_neg.le)
  have hid := Real.fib_succ_sub_goldenConj_mul_fib n
  have hone_sub : 1 - Real.goldenConj = Real.goldenRatio := Real.one_sub_goldenRatio
  have hpow_le : Real.goldenRatio ^ n ≤ Real.goldenRatio * (Nat.fib (n + 1) : ℝ) := by
    calc Real.goldenRatio ^ n
        = (Nat.fib (n + 1) : ℝ) - Real.goldenConj * (Nat.fib n : ℝ) := hid.symm
      _ = (Nat.fib (n + 1) : ℝ) + (-Real.goldenConj * (Nat.fib n : ℝ)) := by ring
      _ ≤ (Nat.fib (n + 1) : ℝ) + (-Real.goldenConj * (Nat.fib (n + 1) : ℝ)) := by linarith
      _ = (1 - Real.goldenConj) * (Nat.fib (n + 1) : ℝ) := by ring
      _ = Real.goldenRatio * (Nat.fib (n + 1) : ℝ) := by rw [hone_sub]
  exact (div_le_iff₀ hphi_pos).mpr (by linarith)

private lemma log_goldenRatio_mul_sub_one_le_log_den {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ((n : ℝ) - 1) * Real.log Real.goldenRatio ≤ Real.log ((α.convergent n).den : ℝ) := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hden_ge : Real.goldenRatio ^ n / Real.goldenRatio ≤ ((α.convergent n).den : ℝ) :=
    (goldenRatio_pow_div_le_fib_succ n).trans
      (Nat.cast_le.mpr (Real.fib_succ_le_den_convergent hα n))
  have hlog := Real.log_le_log (div_pos (pow_pos hphi_pos n) hphi_pos) hden_ge
  rw [Real.log_div (pow_ne_zero n hphi_pos.ne') hphi_pos.ne', Real.log_pow] at hlog
  linarith

/-- Non-strict universal golden-ratio lower bound `2 log φ ≤ λ⁻(α)` for every irrational
`α : ℝ`. -/
theorem two_mul_log_goldenRatio_le_lowerLyapunovExp {α : ℝ} (hα : Irrational α) :
    ((2 * Real.log Real.goldenRatio : ℝ) : EReal) ≤ lowerLyapunovExp α := by
  have hunit : ∀ β : ℝ, β ∈ Icc (0 : ℝ) 1 → Irrational β →
      ((2 * Real.log Real.goldenRatio : ℝ) : EReal) ≤ lowerLyapunovExp β := by
    intro β hβ_mem hβ_irr
    rw [lowerLyapunovExp_eq_liminf_two_mul_log_den hβ_mem hβ_irr]
    have htend : Tendsto
        (fun n : ℕ ↦ (((2 * Real.log Real.goldenRatio -
          (2 * Real.log Real.goldenRatio) / (n : ℝ)) : ℝ) : EReal))
        atTop (𝓝 ((2 * Real.log Real.goldenRatio : ℝ) : EReal)) := by
      rw [EReal.tendsto_coe]
      simpa using tendsto_const_nhds.sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log Real.goldenRatio))
    rw [← htend.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog := log_goldenRatio_mul_sub_one_le_log_den hβ_irr n
    have hmul : (2 / (n : ℝ)) * (((n : ℝ) - 1) * Real.log Real.goldenRatio) ≤
        (2 / (n : ℝ)) * Real.log ((β.convergent n).den : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_two hnR.le)
    have halg : (2 / (n : ℝ)) * (((n : ℝ) - 1) * Real.log Real.goldenRatio) =
        2 * Real.log Real.goldenRatio - (2 * Real.log Real.goldenRatio) / (n : ℝ) := by
      field_simp [hnR.ne']
    exact EReal.coe_le_coe_iff.mpr (halg ▸ hmul)
  rw [← lowerLyapunovExp_gaussMap α]
  exact hunit (GenContFract.gaussMap α) (GenContFract.gaussMap_mem_Icc α)
    (GenContFract.Irrational.gaussMap hα)

/-! ### 4. Finite Upper Lyapunov Exponent Implies Brjuno, and Sharpness Witness -/

/-- Every irrational number `α ∈ [0, 1]` with finite upper Lyapunov exponent `λ⁺(α) < ⊤`
satisfies the Brjuno condition. -/
theorem isBrjuno_of_upperLyapunovExp_lt_top {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) (hfin : upperLyapunovExp α < ⊤) :
    IsBrjuno α := by
  rw [isBrjuno_iff]
  refine ⟨hα, ?_⟩
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hlow : ((2 * Real.log Real.goldenRatio : ℝ) : EReal) ≤ upperLyapunovExp α :=
    (two_mul_log_goldenRatio_le_lowerLyapunovExp hα).trans (by
      rw [lowerLyapunovExp_def, upperLyapunovExp_def]
      exact Filter.liminf_le_limsup)
  have hne_bot : upperLyapunovExp α ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le hlow)
  set L : ℝ := (upperLyapunovExp α).toReal + 1
  have hL_gt : upperLyapunovExp α < (L : EReal) := by
    rw [← EReal.coe_toReal hfin.ne hne_bot]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  rw [upperLyapunovExp_eq_limsup_two_mul_log_den hx hα] at hL_gt
  have hev : ∀ᶠ n : ℕ in atTop,
      (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) < L := by
    filter_upwards [eventually_lt_of_limsup_lt hL_gt] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hev_succ : ∀ᶠ n : ℕ in atTop,
      (2 / ((n + 1 : ℕ) : ℝ)) * Real.log ((α.convergent (n + 1)).den : ℝ) < L :=
    (tendsto_add_atTop_nat 1).eventually hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_succ
  have hr_norm : ‖Real.goldenRatio⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hphi_pos)]
    exact inv_lt_one_of_one_lt₀ hphi_gt
  have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) * Real.goldenRatio⁻¹ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have hsum0 : Summable (fun n : ℕ ↦ Real.goldenRatio⁻¹ ^ n) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hphi_pos.le) (inv_lt_one_of_one_lt₀ hphi_gt)
  have hdom : Summable (fun n : ℕ ↦
      (L * Real.goldenRatio / 2) * ((n : ℝ) * Real.goldenRatio⁻¹ ^ n + Real.goldenRatio⁻¹ ^ n)) :=
    (hsum1.add hsum0).mul_left _
  have hdom_shift : Summable (fun n : ℕ ↦
      (L * Real.goldenRatio / 2) *
        (((n + N : ℕ) : ℝ) * Real.goldenRatio⁻¹ ^ (n + N) + Real.goldenRatio⁻¹ ^ (n + N))) :=
    hdom.comp_injective (add_left_injective N)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom_shift
  · refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact Real.log_nonneg (Nat.one_le_cast.mpr (α.convergent (n + N + 1)).pos)
  · have hbound_n := hN (n + N) (Nat.le_add_left N n)
    have hpos_n1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((α.convergent (n + N + 1)).den : ℝ) ≤
        (L / 2) * ((n + N + 1 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hbound_n.le (div_nonneg hpos_n1.le zero_le_two)
      have halg : (((n + N + 1 : ℕ) : ℝ) / 2) *
          ((2 / ((n + N + 1 : ℕ) : ℝ)) * Real.log ((α.convergent (n + N + 1)).den : ℝ)) =
          Real.log ((α.convergent (n + N + 1)).den : ℝ) := by
        field_simp [hpos_n1.ne']
      linarith
    have hden_ge : Real.goldenRatio ^ (n + N) / Real.goldenRatio ≤
        ((α.convergent (n + N)).den : ℝ) :=
      (goldenRatio_pow_div_le_fib_succ (n + N)).trans
        (Nat.cast_le.mpr (Real.fib_succ_le_den_convergent hα (n + N)))
    have hinv_le : (((α.convergent (n + N)).den : ℝ))⁻¹ ≤
        Real.goldenRatio * Real.goldenRatio⁻¹ ^ (n + N) := by
      have h1 := inv_anti₀ (div_pos (pow_pos hphi_pos (n + N)) hphi_pos) hden_ge
      rw [inv_div, div_eq_mul_inv, ← inv_pow] at h1
      exact h1
    have hL_pos : 0 < L := by
      have h2 : (2 * Real.log Real.goldenRatio : ℝ) ≤ (upperLyapunovExp α).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfin.ne hne_bot]
        exact hlow
      have hlog_phi : 0 < Real.log Real.goldenRatio := Real.log_pos hphi_gt
      linarith
    calc Real.log ((α.convergent (n + N + 1)).den : ℝ) / ((α.convergent (n + N)).den : ℝ)
        = Real.log ((α.convergent (n + N + 1)).den : ℝ) * (((α.convergent (n + N)).den : ℝ))⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ ((L / 2) * ((n + N + 1 : ℕ) : ℝ)) *
          (Real.goldenRatio * Real.goldenRatio⁻¹ ^ (n + N)) :=
          mul_le_mul hlog_le hinv_le (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
      _ = (L * Real.goldenRatio / 2) *
          (((n + N : ℕ) : ℝ) * Real.goldenRatio⁻¹ ^ (n + N) + Real.goldenRatio⁻¹ ^ (n + N)) := by
          push_cast; ring

private lemma pow_le_factorial_add (K m : ℕ) : K ^ m ≤ (K + m).factorial := by
  induction m with
  | zero => exact Nat.factorial_pos K
  | succ m ih =>
    rw [pow_succ', Nat.add_succ, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma factorial_le_self_pow (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (m + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m)

/-- The continued fraction `α = [0; 1, 2, 3, 4, 5, …]` lies in `(0, 1)`, satisfies the Brjuno
condition, and has infinite upper Lyapunov exponent `λ⁺(α) = ⊤`. -/
theorem exists_isBrjuno_upperLyapunovExp_eq_top :
    ∃ α ∈ Ioo (0 : ℝ) 1, IsBrjuno α ∧ upperLyapunovExp α = ⊤ := by
  let a : ℕ → ℕ := fun n ↦ n
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ hi ↦ hi
  let α : ℝ := GenContFract.infEvalInt 0 a
  have hα_pos : 0 < α := GenContFract.infEvalInt_zero_pos ha
  have hα_lt : α < 1 := GenContFract.infEvalInt_zero_lt_one ha
  have hα_Ico : α ∈ Ico (0 : ℝ) 1 := ⟨hα_pos.le, hα_lt⟩
  have hα_Icc : α ∈ Icc (0 : ℝ) 1 := ⟨hα_pos.le, hα_lt.le⟩
  have hα_irr : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  have hpq : ∀ k : ℕ, α.partialQuotient k = k + 1 := by
    intro k
    rw [← PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα_irr k,
      ← GenContFract.cfDigit_eq_cfPartQuotNat hα_Ico k,
      GenContFract.cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]
  have hfact_le : ∀ n : ℕ, n.factorial ≤ (α.convergent n).den := by
    intro n
    induction n with
    | zero =>
      exact (α.convergent 0).pos
    | succ n ih =>
      rw [Nat.factorial_succ]
      have hstep := hα_irr.partialQuotient_mul_den_convergent_le n
      rw [hpq n] at hstep
      exact (Nat.mul_le_mul_left (n + 1) ih).trans hstep
  have hden_le_fact : ∀ n : ℕ, (α.convergent n).den ≤ (n + 1).factorial := by
    intro n
    induction n with
    | zero =>
      rw [Dynamics.den_convergent_eq_convDen hα_irr 0, Dynamics.convDen_zero]
      simp
    | succ n ih =>
      have hstep := hα_irr.den_convergent_succ_le_partialQuotient_add_one_mul n
      rw [hpq n] at hstep
      rw [Nat.factorial_succ]
      exact hstep.trans (Nat.mul_le_mul_left (n + 2) ih)
  refine ⟨α, ⟨hα_pos, hα_lt⟩, isBrjuno_iff.mpr ⟨hα_irr, ?_⟩, ?_⟩
  · have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hr_norm : ‖Real.goldenRatio⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hphi_pos)]
      exact inv_lt_one_of_one_lt₀ hphi_gt
    have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.goldenRatio⁻¹ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
    have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * Real.goldenRatio⁻¹ ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
    have hs0 : Summable (fun n : ℕ ↦ Real.goldenRatio⁻¹ ^ n) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr hphi_pos.le) (inv_lt_one_of_one_lt₀ hphi_gt)
    have hdom : Summable (fun n : ℕ ↦ Real.goldenRatio *
        (((n : ℝ) ^ 2 * Real.goldenRatio⁻¹ ^ n + 4 * ((n : ℝ) * Real.goldenRatio⁻¹ ^ n)) +
          4 * Real.goldenRatio⁻¹ ^ n)) :=
      ((hs2.add (hs1.mul_left 4)).add (hs0.mul_left 4)).mul_left Real.goldenRatio
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (α.convergent (n + 1)).pos))
        (Nat.cast_nonneg _)
    · have hq_le : ((α.convergent (n + 1)).den : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (n + 2) := by
        exact_mod_cast (hden_le_fact (n + 1)).trans (factorial_le_self_pow (n + 2))
      have hlog_le : Real.log ((α.convergent (n + 1)).den : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
        have h1 : Real.log ((α.convergent (n + 1)).den : ℝ) ≤
            ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (Nat.cast_pos.mpr (α.convergent (n + 1)).pos) hq_le
        have h2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))
          linarith
        have h3 : ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) ≤
            ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        have h4 : ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) = ((n : ℝ) + 2) ^ 2 := by
          push_cast; ring
        linarith
      have hden_ge : Real.goldenRatio ^ n / Real.goldenRatio ≤ ((α.convergent n).den : ℝ) :=
        (goldenRatio_pow_div_le_fib_succ n).trans
          (Nat.cast_le.mpr (Real.fib_succ_le_den_convergent hα_irr n))
      have hinv_le : (((α.convergent n).den : ℝ))⁻¹ ≤
          Real.goldenRatio * Real.goldenRatio⁻¹ ^ n := by
        have h1 := inv_anti₀ (div_pos (pow_pos hphi_pos n) hphi_pos) hden_ge
        rw [inv_div, div_eq_mul_inv, ← inv_pow] at h1
        exact h1
      calc Real.log ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ)
          = Real.log ((α.convergent (n + 1)).den : ℝ) * (((α.convergent n).den : ℝ))⁻¹ :=
            div_eq_mul_inv _ _
        _ ≤ ((n : ℝ) + 2) ^ 2 * (Real.goldenRatio * Real.goldenRatio⁻¹ ^ n) :=
            mul_le_mul hlog_le hinv_le (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
        _ = Real.goldenRatio *
            (((n : ℝ) ^ 2 * Real.goldenRatio⁻¹ ^ n + 4 * ((n : ℝ) * Real.goldenRatio⁻¹ ^ n)) +
              4 * Real.goldenRatio⁻¹ ^ n) := by ring
  · rw [upperLyapunovExp_eq_limsup_two_mul_log_den hα_Icc hα_irr, EReal.eq_top_iff_forall_lt]
    intro M
    let K : ℕ := ⌈Real.exp (M + 1)⌉₊ + 2
    have hK_gt : Real.exp (M + 1) < (K : ℝ) := by
      have hle : Real.exp (M + 1) ≤ (⌈Real.exp (M + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (M + 1)⌉₊ : ℝ) < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      exact hle.trans_lt h2
    have hK_pos : (0 : ℝ) < (K : ℝ) := (Real.exp_pos (M + 1)).trans hK_gt
    have hlogK : M + 1 < Real.log (K : ℝ) := by
      rw [← Real.log_exp (M + 1)]
      exact Real.log_lt_log (Real.exp_pos (M + 1)) hK_gt
    have hle_sup : ((M + 1 : ℝ) : EReal) ≤
        limsup (fun n : ℕ ↦ ((((2 : ℝ) / n) * Real.log ((α.convergent n).den : ℝ)) : EReal))
          atTop := by
      refine le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop (2 * K)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hpow : (K : ℝ) ^ (n - K) ≤ ((α.convergent n).den : ℝ) := by
        have h1 : K ^ (n - K) ≤ (K + (n - K)).factorial := pow_le_factorial_add K (n - K)
        rw [Nat.add_sub_cancel' (by omega)] at h1
        exact_mod_cast h1.trans (hfact_le n)
      have hlog_ge : ((n - K : ℕ) : ℝ) * Real.log (K : ℝ) ≤
          Real.log ((α.convergent n).den : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hK_pos _) hpow
      have hratio : (1 : ℝ) ≤ (2 / (n : ℝ)) * ((n - K : ℕ) : ℝ) := by
        have h2 : (n : ℝ) ≤ 2 * ((n - K : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - K))
        rw [div_mul_eq_mul_div, one_le_div hn_pos]
        exact h2
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by
        have : 1 ≤ K := by dsimp only [K]; omega
        exact_mod_cast this)
      have hbound : M + 1 ≤ (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) := by
        calc M + 1 ≤ Real.log (K : ℝ) := hlogK.le
          _ = 1 * Real.log (K : ℝ) := (one_mul _).symm
          _ ≤ ((2 / (n : ℝ)) * ((n - K : ℕ) : ℝ)) * Real.log (K : ℝ) :=
              mul_le_mul_of_nonneg_right hratio hlogK_nn
          _ = (2 / (n : ℝ)) * (((n - K : ℕ) : ℝ) * Real.log (K : ℝ)) := by ring
          _ ≤ (2 / (n : ℝ)) * Real.log ((α.convergent n).den : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_ge (div_nonneg zero_le_two hn_pos.le)
      exact EReal.coe_le_coe_iff.mpr hbound
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_one M)).trans_le hle_sup

/-! ### 5. Bounded Type and Diophantine Classes -/

/-- Quantitative bounded-type upper bound `λ⁺(α) ≤ 2 log(M + 1)` for irrational `α ∈ [0, 1]`
with `α.partialQuotient k ≤ M`. -/
theorem upperLyapunovExp_le_two_mul_log_of_partialQuotient_le {α : ℝ} (hx : α ∈ Icc (0 : ℝ) 1)
    (hα : Irrational α) {M : ℕ} (hM : ∀ k, α.partialQuotient k ≤ M) :
    upperLyapunovExp α ≤ ((2 * Real.log ((M : ℝ) + 1) : ℝ) : EReal) := by
  have hxIco : α ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hx.2.lt_of_ne (by simpa using hα.ne_int 1)⟩
  rw [upperLyapunovExp_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine EReal.coe_le_coe_iff.mpr ?_
  rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
  have hsum_le : ∑ j ∈ Finset.range n,
      Real.log |gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] α)| ≤
      (n : ℝ) * (2 * Real.log ((M : ℝ) + 1)) := by
    calc ∑ j ∈ Finset.range n,
          Real.log |gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] α)|
        ≤ ∑ _j ∈ Finset.range n, (2 * Real.log ((M : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_irr := irrational_iterate_gaussMap hα j
          have hj_Ico := GenContFract.iterate_gaussMap_mem_Ico hxIco j
          have hj_Ioo : (GenContFract.gaussMap : ℝ → ℝ)^[j] α ∈ Ioo (0 : ℝ) 1 :=
            ⟨hj_Ico.1.lt_of_ne' hj_irr.ne_zero, hj_Ico.2⟩
          have hd_eq : (GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[j] α) : ℝ) =
              (α.partialQuotient j : ℝ) := by
            rw [← GenContFract.cfDigit_succ_cast_real hxIco j,
              GenContFract.cfDigit_eq_cfPartQuotNat hxIco j,
              PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα j]
          have hbound := log_abs_gaussDeriv_le_two_mul_log_gaussDigit_add_one hj_Ioo hj_irr
          rw [hd_eq] at hbound
          have hpos : (0 : ℝ) < (α.partialQuotient j : ℝ) + 1 := by positivity
          have hle : (α.partialQuotient j : ℝ) + 1 ≤ (M : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (hM j) 1
          exact hbound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) zero_le_two)
      _ = (n : ℝ) * (2 * Real.log ((M : ℝ) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        Real.log |gaussDeriv ((GenContFract.gaussMap : ℝ → ℝ)^[j] α)|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * Real.log ((M : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnR.le)
    _ = 2 * Real.log ((M : ℝ) + 1) := by field_simp [hnR.ne']

/-- Every real number of bounded type has finite upper Lyapunov exponent `λ⁺(α) < ⊤`. -/
theorem upperLyapunovExp_lt_top_of_isBoundedType {α : ℝ} (hα : IsBoundedType α) :
    upperLyapunovExp α < ⊤ := by
  have hbpq : α.HasBoundedPartialQuotients := by rwa [isBoundedType_def] at hα
  have hG_bpq : (GenContFract.gaussMap α).HasBoundedPartialQuotients := by
    have hmap : GenContFract.gaussMap α = α⁻¹ + ((-⌊α⁻¹⌋ : ℤ) : ℝ) := by
      rw [GenContFract.gaussMap_eq_fract_inv, Int.fract]
      push_cast; ring
    rw [hmap, Real.hasBoundedPartialQuotients_add_intCast_iff,
      Real.hasBoundedPartialQuotients_inv_iff]
    exact hbpq
  obtain ⟨hG_irr, M, hM⟩ := Real.hasBoundedPartialQuotients_iff.mp hG_bpq
  rw [← upperLyapunovExp_gaussMap α]
  exact (upperLyapunovExp_le_two_mul_log_of_partialQuotient_le
    (GenContFract.gaussMap_mem_Icc α) hG_irr hM).trans_lt (EReal.coe_lt_top _)

/-- Every quadratic irrational has finite upper Lyapunov exponent `λ⁺(α) < ⊤`. -/
theorem isQuadraticIrrational_upperLyapunovExp_lt_top {α : ℝ}
    (hα : Real.IsQuadraticIrrational α) :
    upperLyapunovExp α < ⊤ :=
  upperLyapunovExp_lt_top_of_isBoundedType
    (by
      rw [isBoundedType_def]
      exact TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mp hα.badlyApproximable)

private lemma minimalTypeIndex_gaussMap {α : ℝ} (hα : Irrational α) :
    TauCeti.minimalTypeIndex (GenContFract.gaussMap α) = TauCeti.minimalTypeIndex α := by
  let m : ℤ := ⌊α⁻¹⌋
  have hmap : GenContFract.gaussMap α =
      (((-m : ℚ) : ℝ) * α + ((1 : ℚ) : ℝ)) / (((1 : ℚ) : ℝ) * α + ((0 : ℚ) : ℝ)) := by
    rw [GenContFract.gaussMap_eq_fract_inv, Int.fract]
    have hα0 : α ≠ 0 := hα.ne_zero
    push_cast [m]
    field_simp [hα0]
    ring
  rw [hmap]
  exact TauCeti.minimalTypeIndex_mul_add_div_mul_add α (a := (-m : ℚ)) (b := 1) (c := 1) (d := 0)
    (by norm_num)

/-- If an irrational number `α : ℝ` has a finite usual Lyapunov exponent `λ(α) = L`, then
`α ∈ D(+)`. -/
theorem mem_diophantineAll_of_hasLyapunovExp {α L : ℝ} (hα : Irrational α)
    (hL : HasLyapunovExp α L) :
    α ∈ diophantineAll := by
  have hunit : ∀ β : ℝ, β ∈ Icc (0 : ℝ) 1 → Irrational β → HasLyapunovExp β L →
      TauCeti.minimalTypeIndex β = 0 := by
    intro β hβ_mem hβ_irr hβL
    have htend : Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * Real.log ((β.convergent n).den : ℝ))
        atTop (𝓝 L) :=
      (hasLyapunovExp_iff_tendsto_two_mul_log_den hβ_mem hβ_irr).mp hβL
    have hL_pos : 0 < L := by
      have hlow := two_mul_log_goldenRatio_le_lowerLyapunovExp hβ_irr
      have hlim_ereal : Tendsto (fun n : ℕ ↦
          ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
            (fun x ↦ Real.log |gaussDeriv x|) n β : ℝ) : EReal))
          atTop (𝓝 (L : EReal)) :=
        EReal.tendsto_coe.mpr (hasLyapunovExp_iff.mp hβL)
      rw [lowerLyapunovExp_def, hlim_ereal.liminf_eq, EReal.coe_le_coe_iff] at hlow
      have hlog_phi : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
      linarith
    have hratio : Tendsto (fun k : ℕ ↦
        Real.log ((β.convergent (k + 1)).den : ℝ) / Real.log ((β.convergent k).den : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        have h : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
        refine h.congr fun k ↦ ?_
        push_cast; rw [inv_div]
      have h2 : Tendsto (fun k : ℕ ↦
          ((2 / ((k + 1 : ℕ) : ℝ)) * Real.log ((β.convergent (k + 1)).den : ℝ)) /
            ((2 / (k : ℝ)) * Real.log ((β.convergent k).den : ℝ))) atTop (𝓝 (L / L)) :=
        (htend.comp (tendsto_add_atTop_nat 1)).div htend hL_pos.ne'
      rw [div_self hL_pos.ne'] at h2
      have hprod : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) *
          (((2 / ((k + 1 : ℕ) : ℝ)) * Real.log ((β.convergent (k + 1)).den : ℝ)) /
            ((2 / (k : ℝ)) * Real.log ((β.convergent k).den : ℝ)))) atTop (𝓝 (1 * 1)) :=
        h1.mul h2
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1,
        (Real.tendsto_den_convergent hβ_irr).eventually_ge_atTop 2] with k hk hq2
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1R : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hlog_pos : 0 < Real.log ((β.convergent k).den : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (β.convergent k).den))
      field_simp [hkR, hk1R, hlog_pos.ne']
    have henn : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal
          (Real.log ((β.convergent (k + 1)).den : ℝ) / Real.log ((β.convergent k).den : ℝ)))
        atTop (𝓝 1) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hratio
      rw [ENNReal.ofReal_one] at h
      exact h
    have hirrexp : TauCeti.irrationalityExponent β = 2 := by
      rw [TauCeti.irrationalityExponent_eq_one_add_limsup hβ_irr, henn.limsup_eq]
      norm_num
    rw [TauCeti.minimalTypeIndex_eq_irrationalityExponent_sub_two hβ_irr, hirrexp, tsub_self]
  have hmin0 : TauCeti.minimalTypeIndex α = 0 := by
    rw [← minimalTypeIndex_gaussMap hα]
    exact hunit (GenContFract.gaussMap α) (GenContFract.gaussMap_mem_Icc α)
      (GenContFract.Irrational.gaussMap hα) ((hasLyapunovExp_gaussMap_iff α).mpr hL)
  rw [mem_diophantineAll_iff]
  intro γ hγ
  rw [mem_diophantineClassOf_iff_diophantineType]
  refine TauCeti.diophantineType_of_minimalTypeIndex_lt ?_
  rw [hmin0]
  exact ENNReal.ofReal_pos.mpr hγ

/-- If an irrational number `α : ℝ` satisfies `λ⁻(α) = λ⁺(α) < ⊤`, then `α ∈ D(+)`. -/
theorem mem_diophantineAll_of_lower_eq_upper {α : ℝ} (hα : Irrational α)
    (heq : lowerLyapunovExp α = upperLyapunovExp α) (hfin : upperLyapunovExp α < ⊤) :
    α ∈ diophantineAll := by
  have hlow := two_mul_log_goldenRatio_le_lowerLyapunovExp hα
  have hne_bot : upperLyapunovExp α ≠ ⊥ := by
    rw [← heq]
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hlow)
  set L : ℝ := (upperLyapunovExp α).toReal
  have hL_eq : (L : EReal) = upperLyapunovExp α := EReal.coe_toReal hfin.ne hne_bot
  have htend_ereal : Tendsto (fun n : ℕ ↦
      ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
        (fun x ↦ Real.log |gaussDeriv x|) n α : ℝ) : EReal))
      atTop (𝓝 (L : EReal)) :=
    tendsto_of_liminf_eq_limsup
      (by rw [← lowerLyapunovExp_def, heq, hL_eq])
      (by rw [← upperLyapunovExp_def, hL_eq])
  exact mem_diophantineAll_of_hasLyapunovExp hα
    (hasLyapunovExp_iff.mpr (EReal.tendsto_coe.mp htend_ereal))

/-- Every irrational number `α : ℝ` with finite upper Lyapunov exponent `λ⁺(α) < ⊤` belongs
to the Diophantine union `D(∞)`. -/
theorem mem_diophantineUnion_of_upperLyapunovExp_lt_top {α : ℝ} (hα : Irrational α)
    (hfin : upperLyapunovExp α < ⊤) :
    α ∈ diophantineUnion := by
  have hunit : ∀ β : ℝ, β ∈ Icc (0 : ℝ) 1 → Irrational β → upperLyapunovExp β < ⊤ →
      TauCeti.minimalTypeIndex β < ⊤ := by
    intro β hβ_mem hβ_irr hβ_fin
    have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hlog_phi : 0 < Real.log Real.goldenRatio := Real.log_pos hphi_gt
    have hlow : ((2 * Real.log Real.goldenRatio : ℝ) : EReal) ≤ upperLyapunovExp β :=
      (two_mul_log_goldenRatio_le_lowerLyapunovExp hβ_irr).trans (by
        rw [lowerLyapunovExp_def, upperLyapunovExp_def]
        exact Filter.liminf_le_limsup)
    have hne_bot : upperLyapunovExp β ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlow)
    set L : ℝ := (upperLyapunovExp β).toReal + 1
    have hL_pos : 0 < L := by
      have h2 : (2 * Real.log Real.goldenRatio : ℝ) ≤ (upperLyapunovExp β).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hβ_fin.ne hne_bot]
        exact hlow
      linarith
    have hL_gt : upperLyapunovExp β < (L : EReal) := by
      rw [← EReal.coe_toReal hβ_fin.ne hne_bot]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
    rw [upperLyapunovExp_eq_limsup_two_mul_log_den hβ_mem hβ_irr] at hL_gt
    have hev : ∀ᶠ n : ℕ in atTop,
        (2 / (n : ℝ)) * Real.log ((β.convergent n).den : ℝ) < L := by
      filter_upwards [eventually_lt_of_limsup_lt hL_gt] with n hn
      exact EReal.coe_lt_coe_iff.mp hn
    have hev_succ : ∀ᶠ k : ℕ in atTop,
        (2 / ((k + 1 : ℕ) : ℝ)) * Real.log ((β.convergent (k + 1)).den : ℝ) < L :=
      (tendsto_add_atTop_nat 1).eventually hev
    set C : ℝ := 3 * L / (2 * Real.log Real.goldenRatio)
    have hC_pos : 0 < C := by positivity
    have hlim_le : limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log ((β.convergent (k + 1)).den : ℝ) / Real.log ((β.convergent k).den : ℝ)))
        atTop ≤ ENNReal.ofReal C := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev_succ, eventually_ge_atTop 2] with k hk_ub hk2
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hnum : Real.log ((β.convergent (k + 1)).den : ℝ) ≤
          (L / 2) * ((k + 1 : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hk_ub.le (div_nonneg hk1_pos.le zero_le_two)
        have halg : (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 / ((k + 1 : ℕ) : ℝ)) * Real.log ((β.convergent (k + 1)).den : ℝ)) =
            Real.log ((β.convergent (k + 1)).den : ℝ) := by
          field_simp [hk1_pos.ne']
        linarith
      have hden_lb : ((k : ℝ) - 1) * Real.log Real.goldenRatio ≤
          Real.log ((β.convergent k).den : ℝ) :=
        log_goldenRatio_mul_sub_one_le_log_den hβ_irr k
      have hden_pos : 0 < ((k : ℝ) - 1) * Real.log Real.goldenRatio :=
        mul_pos hk_sub_pos hlog_phi
      have hratio_k : ((k + 1 : ℕ) : ℝ) ≤ 3 * ((k : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        push_cast; linarith
      have hdiv_le : Real.log ((β.convergent (k + 1)).den : ℝ) /
          Real.log ((β.convergent k).den : ℝ) ≤ C := by
        calc Real.log ((β.convergent (k + 1)).den : ℝ) / Real.log ((β.convergent k).den : ℝ)
            ≤ ((L / 2) * ((k + 1 : ℕ) : ℝ)) / (((k : ℝ) - 1) * Real.log Real.goldenRatio) :=
              div_le_div₀ (by positivity) hnum hden_pos hden_lb
          _ ≤ ((L / 2) * (3 * ((k : ℝ) - 1))) / (((k : ℝ) - 1) * Real.log Real.goldenRatio) := by
              refine div_le_div_of_nonneg_right ?_ hden_pos.le
              exact mul_le_mul_of_nonneg_left hratio_k (by positivity)
          _ = C := by
              dsimp only [C]
              field_simp [hk_sub_pos.ne', hlog_phi.ne']
      exact ENNReal.ofReal_le_ofReal hdiv_le
    rw [TauCeti.minimalTypeIndex_eq_irrationalityExponent_sub_two hβ_irr,
      TauCeti.irrationalityExponent_eq_one_add_limsup hβ_irr]
    have hlt_top : 1 + limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log ((β.convergent (k + 1)).den : ℝ) / Real.log ((β.convergent k).den : ℝ)))
        atTop < ⊤ :=
      lt_of_le_of_lt (add_le_add_right hlim_le 1)
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
    exact lt_of_le_of_lt tsub_le_self hlt_top
  have hmin_lt : TauCeti.minimalTypeIndex α < ⊤ := by
    rw [← minimalTypeIndex_gaussMap hα]
    exact hunit (GenContFract.gaussMap α) (GenContFract.gaussMap_mem_Icc α)
      (GenContFract.Irrational.gaussMap hα)
      (by rwa [upperLyapunovExp_gaussMap α])
  let γ : ℝ := (TauCeti.minimalTypeIndex α).toReal + 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    linarith [ENNReal.toReal_nonneg (a := TauCeti.minimalTypeIndex α)]
  rw [mem_diophantineUnion_iff]
  refine ⟨γ, hγ_pos, ?_⟩
  rw [mem_diophantineClassOf_iff_diophantineType]
  refine TauCeti.diophantineType_of_minimalTypeIndex_lt ?_
  rw [← ENNReal.ofReal_toReal hmin_lt.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff hγ_pos).mpr (lt_add_one _)

end

end Papers.arxiv_1506_00144

