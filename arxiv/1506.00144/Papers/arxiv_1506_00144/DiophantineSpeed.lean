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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1506_00144.Defs

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.Dynamics.Circle.Ostrowski
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Data.Rat.BoundedDen
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Exponent
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem

/-!
# Diophantine Classes, Speed of Approximation, Bounded Type, and Brjuno Numbers

This module formalizes the arithmetic classifications of irrational numbers and their equivalences
from `arXiv:1506.00144` (*On the classification of irrational numbers*, by José de Jesús Hernández
Serda), proved entirely under standard Lean axioms.

## Main declarations

- `approximatedAtSpeed_minRatDist`, `approximatedAtSpeed_inv_sq`, `not_atDistance_of_inv_sq_lt`:
  baseline approximation speeds `φ₀(q)` and `q⁻²` and impossibility of distance `φ(q) > q⁻²`.
- `diophantineClassOf_zero_eq_badlyApproximable`, monotonicity and strict inclusion theorems
  `diophantineClassOf_zero_ssubset_diophantineAll`, `diophantineAll_ssubset_diophantineClassOf`,
  `diophantineClassOf_ssubset_of_lt`, `diophantineClassOf_ssubset_diophantineUnion`.
- `mem_diophantineAll_iff_not_isFast`, `mem_diophantineUnion_iff_not_isSuperFast` (Proposition 1):
  complementarity between `D(+)` / `D(∞)` and fast / super fast irrational numbers, together with
  `isSuperFast_iff_liouville`, Roth's and Liouville's inclusions `isAlgebraic_mem_diophantineAll`,
  `isAlgebraic_mem_diophantineUnion`, `isAlgebraic_mem_diophantineClassOf`, and
  `liouvilleNumber_ten_not_mem_diophantineUnion`.
- `not_countable_approximatedAtSpeed`, `uncountable_approximatedAtSpeed`: uncountably many
  irrational numbers are approximated at any positive speed `ψ`.
- `one_div_three_mul_partialQuotient_lt_abs_sub_convergent`,
  `abs_sub_convergent_lt_one_div_partialQuotient`, `isSlow_iff_isBadlyApproximable`,
  `boundedType_slow_badlyApproximable_tfae` (Proposition 2): equivalence of bounded type, slow,
  and badly approximable irrational numbers.
- `goldenRatio_pow_pred_le_fib_succ`, `goldenRatio_pow_pred_le_den_convergent`,
  `summable_inv_den_convergent`, `summable_log_div_den_convergent`,
  `mem_diophantineClassOf_iff_exists_den_bound`, `mem_diophantineUnion_isBrjuno`, and
  `exists_isBrjuno_not_mem_diophantineUnion`: Fibonacci growth of convergent denominators,
  convergent-denominator criterion for `D(γ)`, inclusion `D(∞) ⊆ IsBrjuno`, and strictness via
  `[0; 10^{1!}, 10^{2!}, …]`.

## Source correspondence

- `main.tex:48-49, 64-66, 96`: baseline speeds `φ₀` and `q⁻²`, `D(0)` = badly approximable,
  and strict chain `D(0) ⊂ D(+) ⊂ D(γ₁) ⊂ D(γ₂) ⊂ D(∞)`.
- `main.tex:70-81, 83-88`: Proposition 1, Liouville equivalence, Roth's theorem, Liouville's
  inclusion for algebraic irrationals, and Liouville's constant `∑ 10^{-k!}`.
- `main.tex:99-103`: uncountably many irrationals approximated at speed `ψ`.
- `main.tex:107-124`: Proposition 2 and convergent error bounds.
- `main.tex:128-138`: Fibonacci growth, summability of `qₙ⁻¹` and `(log qₙ) / qₙ`,
  denominator criterion for `D(γ)`, `D(∞) ⊆ IsBrjuno`, and the `[0; 10^{n!}]` witness.
-/

namespace Papers.arxiv_1506_00144

open Filter Set
open scoped ENNReal

public section

/-! ### Private Auxiliary Lemmas -/

private lemma rpow_neg_two_eq_one_div_sq (q : ℕ) :
    (q : ℝ) ^ (-2 : ℝ) = 1 / ((q : ℝ) ^ 2) := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_natCast, one_div]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt x ^ k = Real.sqrt (x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hx k)]

private lemma infinite_of_infinite_convergent {α : ℝ} (hα : Irrational α)
    {S : Set ℕ} (hS : S.Infinite) {T : Set ℚ}
    (hsub : ∀ n ∈ S, α.convergent n ∈ T) : T.Infinite := by
  intro hfin
  have hden_fin : (Rat.den '' T).Finite := hfin.image Rat.den
  obtain ⟨M, hM⟩ := hden_fin.bddAbove
  have htend := (Real.tendsto_den_convergent hα).eventually (eventually_ge_atTop (M + 1))
  rw [eventually_atTop] at htend
  obtain ⟨N, hN⟩ := htend
  obtain ⟨n, hnS, hNn⟩ := hS.exists_gt N
  have hle : (α.convergent n).den ≤ M := hM ⟨α.convergent n, hsub n hnS, rfl⟩
  have hge : M + 1 ≤ (α.convergent n).den := hN n hNn.le
  omega

private lemma infEvalInt_zero_mem_Ico {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    GenContFract.infEvalInt 0 a ∈ Ico (0 : ℝ) 1 :=
  ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩

private lemma partialQuotient_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (GenContFract.infEvalInt 0 a).partialQuotient k = a (k + 1) := by
  have hα := GenContFract.irrational_infEvalInt 0 ha
  have hIco := infEvalInt_zero_mem_Ico ha
  rw [← PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα k,
    ← GenContFract.cfDigit_eq_cfPartQuotNat hIco k,
    GenContFract.cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]

private lemma den_convergent_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ((GenContFract.infEvalInt 0 a).convergent n).den = GenContFract.cfDenSeq a n := by
  have hα := GenContFract.irrational_infEvalInt 0 ha
  have hIco := infEvalInt_zero_mem_Ico ha
  rw [Dynamics.den_convergent_eq_convDen hα n,
    ← GenContFract.cfDenSeq_cfDigit_eq_convDen hIco n]
  exact GenContFract.cfDenSeq_congr fun j hj _ ↦ GenContFract.cfDigit_infEvalInt_zero ha hj

private lemma exists_atDistance_of_not_approximatedAtSpeed {α c s : ℝ}
    (hα : Irrational α) (hc : 0 < c)
    (hnot : ¬ ApproximatedAtSpeed (fun q ↦ c * (q : ℝ) ^ (-s)) α) :
    ∃ ε > (0 : ℝ), AtDistance (fun q ↦ ε * (q : ℝ) ^ (-s)) α := by
  classical
  have hfin : {r : ℚ | |α - (r : ℝ)| ≤ c * (r.den : ℝ) ^ (-s)}.Finite := by
    rw [← Set.not_infinite]
    exact fun hinf ↦ hnot (approximatedAtSpeed_iff.mpr ⟨hα, hinf⟩)
  let F : Finset ℚ := hfin.toFinset
  let g : ℚ → ℝ := fun r ↦ |α - (r : ℝ)| * (r.den : ℝ) ^ s
  let S : Finset ℝ := insert c (F.image g)
  have hSne : S.Nonempty := Finset.insert_nonempty c (F.image g)
  let m : ℝ := S.min' hSne
  have hm_pos : 0 < m := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyF
    · exact hc
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hyF
      have hr_ne : α ≠ (r : ℝ) := fun heq ↦ hα ⟨r, heq.symm⟩
      have habs : 0 < |α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hr_ne)
      have hden : (0 : ℝ) < (r.den : ℝ) ^ s :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr r.den_pos) s
      exact mul_pos habs hden
  refine ⟨m / 2, half_pos hm_pos, atDistance_iff.mpr ⟨hα, fun r ↦ ?_⟩⟩
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hrpow_pos : 0 < (r.den : ℝ) ^ (-s) := Real.rpow_pos_of_pos hden_pos (-s)
  by_cases hrF : r ∈ F
  · have hle : m ≤ g r :=
      Finset.min'_le S (g r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hrF))
    have hlt : m / 2 < |α - (r : ℝ)| * (r.den : ℝ) ^ s := (half_lt_self hm_pos).trans_le hle
    have hmul : (m / 2) * (r.den : ℝ) ^ (-s) <
        (|α - (r : ℝ)| * (r.den : ℝ) ^ s) * (r.den : ℝ) ^ (-s) :=
      mul_lt_mul_of_pos_right hlt hrpow_pos
    rwa [mul_assoc, ← Real.rpow_add hden_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  · have hgt : c * (r.den : ℝ) ^ (-s) < |α - (r : ℝ)| := by
      have hnotmem : r ∉ {r : ℚ | |α - (r : ℝ)| ≤ c * (r.den : ℝ) ^ (-s)} := by
        simpa [F] using hrF
      simpa using hnotmem
    have hmc : m ≤ c := Finset.min'_le S c (Finset.mem_insert_self c _)
    have hlt : m / 2 < c := (half_lt_self hm_pos).trans_le hmc
    exact (mul_lt_mul_of_pos_right hlt hrpow_pos).trans hgt

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg (fun n ↦ !(g n n))
  have h := congr_fun hk k
  cases hval : g k k <;> simp [hval] at h

/-! ### 1. Basic Speed, Minimal Distance, and Diophantine Monotonicity -/

/-- Every irrational number `α` is approximated at its minimal rational distance speed
`minRatDist α`. -/
theorem approximatedAtSpeed_minRatDist {α : ℝ} (hα : Irrational α) :
    ApproximatedAtSpeed (minRatDist α) α := by
  rw [approximatedAtSpeed_iff]
  refine ⟨hα, infinite_of_infinite_convergent hα (Set.Ici_infinite 1) fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change |α - (α.convergent (k + 1) : ℝ)| ≤ minRatDist α (α.convergent (k + 1)).den
  set r : ℚ := α.convergent (k + 1)
  have hqpos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hdist : Real.distInt ((r.den : ℝ) * α) =
      |(r.den : ℝ) * α - (r.num : ℝ)| := by
    have hden : r.den = Dynamics.convDen α (k + 1) :=
      Dynamics.den_convergent_eq_convDen hα (k + 1)
    rw [hden, PaperLib.Dynamics.distInt_convDen_succ_eq_cfApproxDist hα k,
      PaperLib.Dynamics.cfApproxDist_eq_abs_convergent hα (k + 1), ← hden]
  have hmul : |(r.den : ℝ) * α - (r.num : ℝ)| = (r.den : ℝ) * |α - (r : ℝ)| := by
    calc |(r.den : ℝ) * α - (r.num : ℝ)|
        = |(r.den : ℝ) * (α - (r.num : ℝ) / r.den)| := by
          rw [mul_sub, mul_div_cancel₀ _ hqpos.ne']
      _ = |(r.den : ℝ)| * |α - (r.num : ℝ) / r.den| := abs_mul _ _
      _ = (r.den : ℝ) * |α - (r : ℝ)| := by rw [abs_of_pos hqpos, ← Rat.cast_def]
  rw [minRatDist_of_pos α r.den_pos, hdist, hmul, mul_div_cancel_left₀ _ hqpos.ne']

/-- Every irrational number `α` is approximated at speed `q ↦ q ^ (-2 : ℝ)`. -/
theorem approximatedAtSpeed_inv_sq {α : ℝ} (hα : Irrational α) :
    ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-2 : ℝ)) α := by
  rw [approximatedAtSpeed_iff]
  refine ⟨hα, infinite_of_infinite_convergent hα Set.infinite_univ fun n _ ↦ ?_⟩
  change |α - (α.convergent n : ℝ)| ≤ ((α.convergent n).den : ℝ) ^ (-2 : ℝ)
  rw [rpow_neg_two_eq_one_div_sq]
  have hle := Real.abs_sub_convergent_le α n
  have hmono : ((α.convergent n).den : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) :=
    Nat.cast_le.mpr (Real.monotone_den_convergent α (Nat.le_succ n))
  have hqpos : (0 : ℝ) < (α.convergent n).den := Nat.cast_pos.mpr (α.convergent n).den_pos
  have hsq_le : ((α.convergent n).den : ℝ) ^ 2 ≤
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hmono hqpos.le
  exact hle.trans (one_div_le_one_div_of_le (sq_pos_of_pos hqpos) hsq_le)

/-- No irrational number can be at distance `φ` from the rationals when `q ^ (-2 : ℝ) < φ q` for
all positive integers `q`. -/
theorem not_atDistance_of_inv_sq_lt {φ : ℕ → ℝ} {α : ℝ}
    (hφ : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (-2 : ℝ) < φ q) : ¬ AtDistance φ α := by
  intro h
  obtain ⟨hα, hdist⟩ := atDistance_iff.mp h
  obtain ⟨r, hr⟩ := (approximatedAtSpeed_iff.mp (approximatedAtSpeed_inv_sq hα)).2.nonempty
  have h1 : (r.den : ℝ) ^ (-2 : ℝ) < φ r.den := hφ r.den r.den_pos
  exact (h1.trans (hdist r)).not_ge hr

/-- The Diophantine class `D(0)` coincides with the set of badly approximable numbers. -/
theorem diophantineClassOf_zero_eq_badlyApproximable :
    DiophantineClassOf 0 = {α : ℝ | IsBadlyApproximable α} := by
  ext α
  simp only [mem_diophantineClassOf_iff, le_refl, true_and, mem_ofPred_eq, isBadlyApproximable_iff]
  norm_num

/-- Monotonicity of Diophantine classes: `D(γ₁) ⊆ D(γ₂)` whenever `γ₁ ≤ γ₂`. -/
theorem diophantineClassOf_subset_of_le {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    DiophantineClassOf γ₁ ⊆ DiophantineClassOf γ₂ := fun _ hα ↦
  mem_diophantineClassOf_iff_diophantineType.mpr
    ((mem_diophantineClassOf_iff_diophantineType.mp hα).mono h)

/-- Inclusion `D(0) ⊆ D(+)`. -/
theorem diophantineClassOf_zero_subset_diophantineAll :
    DiophantineClassOf 0 ⊆ diophantineAll := fun _ hα ↦
  mem_diophantineAll_iff.mpr fun _ hγ ↦ diophantineClassOf_subset_of_le hγ.le hα

/-- Inclusion `D(+) ⊆ D(γ)` for every `γ > 0`. -/
theorem diophantineAll_subset_diophantineClassOf {γ : ℝ} (hγ : 0 < γ) :
    diophantineAll ⊆ DiophantineClassOf γ := fun _ hα ↦
  mem_diophantineAll_iff.mp hα γ hγ

/-- Inclusion `D(γ) ⊆ D(∞)` for every `γ > 0`. -/
theorem diophantineClassOf_subset_diophantineUnion {γ : ℝ} (hγ : 0 < γ) :
    DiophantineClassOf γ ⊆ diophantineUnion := fun _ hα ↦
  mem_diophantineUnion_iff.mpr ⟨γ, hγ, hα⟩

/-! ### 2. Proposition 1: Equivalence of Diophantine Classes and Speed -/

/-- If an irrational number `α` is not approximated at speed `q ↦ q ^ (-(2 + γ))` (`γ ≥ 0`), then
`α ∈ D(γ)`. -/
theorem mem_diophantineClassOf_of_not_approximatedAtSpeed {γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : Irrational α)
    (hnot : ¬ ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α) :
    α ∈ DiophantineClassOf γ := by
  have hnot' : ¬ ApproximatedAtSpeed (fun q ↦ (1 : ℝ) * (q : ℝ) ^ (-(2 + γ))) α := by
    simpa only [one_mul] using hnot
  obtain ⟨ε, hε, hdist⟩ :=
    exists_atDistance_of_not_approximatedAtSpeed hα zero_lt_one hnot'
  exact mem_diophantineClassOf_iff.mpr ⟨hγ, ε, hε, hdist⟩

/-- If `α ∈ D(γ₁)` and `γ₁ < γ₂`, then `α` is not approximated at speed `q ↦ q ^ (-(2 + γ₂))`. -/
theorem not_approximatedAtSpeed_of_mem_diophantineClassOf_lt {γ₁ γ₂ α : ℝ}
    (hmem : α ∈ DiophantineClassOf γ₁) (hlt : γ₁ < γ₂) :
    ¬ ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ₂))) α := by
  obtain ⟨hγ₁, ε, hε, hdist_all⟩ := mem_diophantineClassOf_iff.mp hmem
  obtain ⟨_, hdist⟩ := atDistance_iff.mp hdist_all
  intro hspeed
  obtain ⟨_, hinf⟩ := approximatedAtSpeed_iff.mp hspeed
  have hδ : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
  let B : ℕ := ⌈(ε⁻¹) ^ ((γ₂ - γ₁)⁻¹)⌉₊
  have hsub : {r : ℚ | |α - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + γ₂))} ⊆
      {r : ℚ | r.den ≤ B ∧ (r : ℝ) ∈ Icc (α - 1) (α + 1)} := by
    intro r hr
    have hq_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hq_one : (1 : ℝ) ≤ r.den := Nat.one_le_cast.mpr r.den_pos
    have hchain : ε * (r.den : ℝ) ^ (-(2 + γ₁)) < (r.den : ℝ) ^ (-(2 + γ₂)) :=
      (hdist r).trans_le hr
    have hpow_pos : 0 < (r.den : ℝ) ^ (2 + γ₂) := Real.rpow_pos_of_pos hq_pos _
    have hmul : ε * (r.den : ℝ) ^ (-(2 + γ₁)) * (r.den : ℝ) ^ (2 + γ₂) <
        (r.den : ℝ) ^ (-(2 + γ₂)) * (r.den : ℝ) ^ (2 + γ₂) :=
      mul_lt_mul_of_pos_right hchain hpow_pos
    have hmul' : ε * (r.den : ℝ) ^ (γ₂ - γ₁) < 1 := by
      rw [mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos] at hmul
      have hexp1 : -(2 + γ₁) + (2 + γ₂) = γ₂ - γ₁ := by ring
      have hexp2 : -(2 + γ₂) + (2 + γ₂) = 0 := by ring
      rwa [hexp1, hexp2, Real.rpow_zero] at hmul
    have hlt_inv : (r.den : ℝ) ^ (γ₂ - γ₁) < ε⁻¹ := by
      have := mul_lt_mul_of_pos_left hmul' (inv_pos.mpr hε)
      rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, mul_one] at this
    have hrden_lt : (r.den : ℝ) < (ε⁻¹) ^ ((γ₂ - γ₁)⁻¹) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hq_pos.le _) hlt_inv (inv_pos.mpr hδ)
      rwa [← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hδ.ne', Real.rpow_one] at h1
    have hden_le : r.den ≤ B := by
      exact_mod_cast (hrden_lt.le.trans (Nat.le_ceil _))
    have hrpow_le_one : (r.den : ℝ) ^ (-(2 + γ₂)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq_one (by linarith)
    have habs_le : |α - (r : ℝ)| ≤ 1 := hr.trans hrpow_le_one
    rw [abs_le] at habs_le
    exact ⟨hden_le, by linarith, by linarith⟩
  have hfin : {r : ℚ | r.den ≤ B ∧ (r : ℝ) ∈ Icc (α - 1) (α + 1)}.Finite :=
    (Metric.isBounded_Icc (α - 1) (α + 1)).finite_setOf_rat_den_le B
  exact hinf (hfin.subset hsub)

/-- **Proposition 1 (part 1)**: An irrational number lies in `D(+)` if and only if it is not fast.
-/
theorem mem_diophantineAll_iff_not_isFast {α : ℝ} (hα : Irrational α) :
    α ∈ diophantineAll ↔ ¬ IsFast α := by
  constructor
  · intro hall hfast
    obtain ⟨_, γ, hγ, hspeed⟩ := isFast_iff.mp hfast
    have hmem : α ∈ DiophantineClassOf (γ / 2) :=
      mem_diophantineAll_iff.mp hall (γ / 2) (half_pos hγ)
    exact not_approximatedAtSpeed_of_mem_diophantineClassOf_lt hmem (half_lt_self hγ) hspeed
  · intro hnot
    rw [mem_diophantineAll_iff]
    intro γ hγ
    refine mem_diophantineClassOf_of_not_approximatedAtSpeed hγ.le hα fun hspeed ↦ ?_
    exact hnot (isFast_iff.mpr ⟨hα, γ, hγ, hspeed⟩)

/-- **Proposition 1 (part 2)**: An irrational number lies in `D(∞)` if and only if it is not super
fast. -/
theorem mem_diophantineUnion_iff_not_isSuperFast {α : ℝ} (hα : Irrational α) :
    α ∈ diophantineUnion ↔ ¬ IsSuperFast α := by
  constructor
  · intro hunion hsf
    obtain ⟨γ, hγ, hmem⟩ := mem_diophantineUnion_iff.mp hunion
    have hspeed := (isSuperFast_iff.mp hsf).2 (γ + 1) (by linarith)
    exact not_approximatedAtSpeed_of_mem_diophantineClassOf_lt hmem (lt_add_one γ) hspeed
  · intro hnot
    rw [isSuperFast_iff] at hnot
    push Not at hnot
    obtain ⟨γ, hγ, hnot_speed⟩ := hnot hα
    exact mem_diophantineUnion_iff.mpr
      ⟨γ, hγ, mem_diophantineClassOf_of_not_approximatedAtSpeed hγ.le hα hnot_speed⟩

/-- Super fast irrational numbers coincide with Liouville numbers. -/
theorem isSuperFast_iff_liouville {α : ℝ} : IsSuperFast α ↔ Liouville α := by
  constructor
  · intro hsf
    have hα : Irrational α := (isSuperFast_iff.mp hsf).1
    have hnot_union : α ∉ diophantineUnion := by
      rw [mem_diophantineUnion_iff_not_isSuperFast hα, not_not]
      exact hsf
    have htop : TauCeti.minimalTypeIndex α = ⊤ := by
      rw [eq_top_iff, TauCeti.le_minimalTypeIndex_iff]
      intro ν hdt
      have h1 : TauCeti.DiophantineType (max ν 1) α := hdt.mono (le_max_left ν 1)
      have hpos : 0 < max ν 1 := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
      exact absurd
        (mem_diophantineUnion_iff.mpr
          ⟨max ν 1, hpos, mem_diophantineClassOf_iff_diophantineType.mpr h1⟩)
        hnot_union
    rcases (TauCeti.minimalTypeIndex_eq_top_iff α).mp htop with hrat | hL
    · exact absurd hα hrat
    · exact hL
  · intro hL
    have hα : Irrational α := hL.irrational
    have hnot_union : α ∉ diophantineUnion := by
      intro hunion
      obtain ⟨γ, _, hmem⟩ := mem_diophantineUnion_iff.mp hunion
      have hle : TauCeti.minimalTypeIndex α ≤ ENNReal.ofReal γ :=
        TauCeti.minimalTypeIndex_le_of_diophantineType
          (mem_diophantineClassOf_iff_diophantineType.mp hmem)
      rw [TauCeti.minimalTypeIndex_eq_top_of_liouville hL] at hle
      exact (ENNReal.ofReal_lt_top).not_ge hle
    exact not_not.mp ((mem_diophantineUnion_iff_not_isSuperFast hα).not.mp hnot_union)

/-- By Roth's theorem, every irrational algebraic number belongs to `D(+)`. -/
theorem isAlgebraic_mem_diophantineAll {α : ℝ} (halg : IsAlgebraic ℚ α) (hα : Irrational α) :
    α ∈ diophantineAll := by
  rw [mem_diophantineAll_iff]
  intro γ hγ
  rw [mem_diophantineClassOf_iff_diophantineType]
  refine TauCeti.diophantineType_of_irrationalityExponent_lt hα ?_
  have hle : TauCeti.irrationalityExponent α ≤ 2 := halg.irrationalityExponent_le_two
  have hlt : (2 : ℝ≥0∞) < ENNReal.ofReal (2 + γ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hle.trans_lt hlt

/-- Every irrational algebraic number belongs to `D(∞)`. -/
theorem isAlgebraic_mem_diophantineUnion {α : ℝ} (halg : IsAlgebraic ℚ α) (hα : Irrational α) :
    α ∈ diophantineUnion :=
  diophantineClassOf_subset_diophantineUnion zero_lt_one
    (diophantineAll_subset_diophantineClassOf zero_lt_one
      (isAlgebraic_mem_diophantineAll halg hα))

/-- Every irrational algebraic number belongs to `D(γ)` for every `γ > 0` (in particular to
`D(d)` when `α` has algebraic degree `d ≥ 1`). -/
theorem isAlgebraic_mem_diophantineClassOf {α : ℝ} (halg : IsAlgebraic ℚ α) (hα : Irrational α)
    {γ : ℝ} (hγ : 0 < γ) : α ∈ DiophantineClassOf γ :=
  diophantineAll_subset_diophantineClassOf hγ (isAlgebraic_mem_diophantineAll halg hα)

/-- Liouville's constant `∑ 10 ^ (-k!)` does not belong to `D(∞)`. -/
theorem liouvilleNumber_ten_not_mem_diophantineUnion :
    liouvilleNumber 10 ∉ diophantineUnion := by
  have hL : Liouville (liouvilleNumber 10) := liouville_liouvilleNumber (by norm_num)
  rw [mem_diophantineUnion_iff_not_isSuperFast hL.irrational, not_not, isSuperFast_iff_liouville]
  exact hL

/-! ### 3. Uncountability of Irrationals Approximated at Any Positive Speed -/

private noncomputable def speedStep (ψ : ℕ → ℝ) (q : ℕ) (bit : Bool) : ℕ :=
  ⌈((q : ℝ) ^ 2 * ψ q)⁻¹⌉₊ + if bit then 1 else 2

private lemma one_le_speedStep (ψ : ℕ → ℝ) (q : ℕ) (bit : Bool) :
    1 ≤ speedStep ψ q bit := by
  dsimp only [speedStep]
  split_ifs <;> omega

private lemma speedStep_injective (ψ : ℕ → ℝ) (q : ℕ) :
    Function.Injective (speedStep ψ q) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [speedStep] at h ⊢

private noncomputable def speedDenPair (ψ : ℕ → ℝ) (b : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (1, speedStep ψ 1 (b 0))
  | n + 1 =>
    let p := speedDenPair ψ b n
    (p.2, speedStep ψ p.2 (b (n + 1)) * p.2 + p.1)

private noncomputable def speedDigit (ψ : ℕ → ℝ) (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => speedStep ψ 1 (b 0)
  | n + 2 => speedStep ψ (speedDenPair ψ b n).2 (b (n + 1))

private lemma one_le_speedDigit (ψ : ℕ → ℝ) (b : ℕ → Bool) :
    ∀ i, 1 ≤ i → 1 ≤ speedDigit ψ b i
  | 0, hi => by omega
  | 1, _ => one_le_speedStep ψ 1 (b 0)
  | n + 2, _ => one_le_speedStep ψ (speedDenPair ψ b n).2 (b (n + 1))

private lemma speedDenPair_eq_cfDenSeq (ψ : ℕ → ℝ) (b : ℕ → Bool) (n : ℕ) :
    speedDenPair ψ b n =
      (GenContFract.cfDenSeq (speedDigit ψ b) n,
       GenContFract.cfDenSeq (speedDigit ψ b) (n + 1)) := by
  induction n with
  | zero =>
    simp [speedDenPair, speedDigit]
  | succ n ih =>
    simp only [speedDenPair, ih, Prod.mk.injEq, true_and]
    rw [GenContFract.cfDenSeq_add_two]
    simp [speedDigit, ih]

private lemma speedDigit_succ_eq (ψ : ℕ → ℝ) (b : ℕ → Bool) (n : ℕ) :
    speedDigit ψ b (n + 1) = speedStep ψ (GenContFract.cfDenSeq (speedDigit ψ b) n) (b n) := by
  cases n with
  | zero => simp [speedDigit]
  | succ k => simp [speedDigit, speedDenPair_eq_cfDenSeq]

/-- For every positive speed function `ψ : ℕ → ℝ`, the set of irrational numbers approximated at
speed `ψ` is not countable. -/
theorem not_countable_approximatedAtSpeed {ψ : ℕ → ℝ} (hpos : ∀ q : ℕ, 1 ≤ q → 0 < ψ q) :
    ¬ {α : ℝ | ApproximatedAtSpeed ψ α}.Countable := by
  let f : (ℕ → Bool) → ℝ := fun b ↦ GenContFract.infEvalInt 0 (speedDigit ψ b)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hfeq
    have hdig : ∀ j, 1 ≤ j → speedDigit ψ b₁ j = speedDigit ψ b₂ j := fun j hj ↦ by
      have h1 := GenContFract.cfDigit_infEvalInt_zero (one_le_speedDigit ψ b₁) hj
      have h2 := GenContFract.cfDigit_infEvalInt_zero (one_le_speedDigit ψ b₂) hj
      rw [← h1, ← h2]
      exact congrArg (fun x ↦ GenContFract.cfDigit x j) hfeq
    funext n
    have hden : GenContFract.cfDenSeq (speedDigit ψ b₁) n =
        GenContFract.cfDenSeq (speedDigit ψ b₂) n :=
      GenContFract.cfDenSeq_congr fun j hj _ ↦ hdig j hj
    have hstep : speedStep ψ (GenContFract.cfDenSeq (speedDigit ψ b₁) n) (b₁ n) =
        speedStep ψ (GenContFract.cfDenSeq (speedDigit ψ b₁) n) (b₂ n) := by
      rw [← speedDigit_succ_eq, hden, ← speedDigit_succ_eq]
      exact hdig (n + 1) (Nat.succ_pos n)
    exact speedStep_injective ψ _ hstep
  have hf_mem : ∀ b : ℕ → Bool, ApproximatedAtSpeed ψ (f b) := by
    intro b
    have ha := one_le_speedDigit ψ b
    have hα : Irrational (f b) := GenContFract.irrational_infEvalInt 0 ha
    rw [approximatedAtSpeed_iff]
    refine ⟨hα, infinite_of_infinite_convergent hα Set.infinite_univ fun n _ ↦ ?_⟩
    change |f b - ((f b).convergent n : ℝ)| ≤ ψ ((f b).convergent n).den
    set q : ℕ := ((f b).convergent n).den
    have hq_eq : q = GenContFract.cfDenSeq (speedDigit ψ b) n :=
      den_convergent_infEvalInt_zero ha n
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr ((f b).convergent n).den_pos
    have hψ_pos : 0 < ψ q := hpos q ((f b).convergent n).den_pos
    have hpq : (f b).partialQuotient n = speedStep ψ q (b n) := by
      rw [partialQuotient_infEvalInt_zero ha n, speedDigit_succ_eq, ← hq_eq]
    have hceil_le : ((q : ℝ) ^ 2 * ψ q)⁻¹ ≤ ((f b).partialQuotient n : ℝ) := by
      rw [hpq]
      have h1 : ⌈((q : ℝ) ^ 2 * ψ q)⁻¹⌉₊ ≤ speedStep ψ q (b n) := by
        dsimp only [speedStep]; split_ifs <;> omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hden_ge : (ψ q)⁻¹ ≤ ((f b).partialQuotient n : ℝ) * (q : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hceil_le (sq_nonneg (q : ℝ))
      have hinv : ((q : ℝ) ^ 2 * ψ q)⁻¹ * (q : ℝ) ^ 2 = (ψ q)⁻¹ := by
        rw [mul_inv, mul_comm ((q : ℝ) ^ 2)⁻¹, mul_assoc,
          inv_mul_cancel₀ (sq_pos_of_pos hq_pos).ne', mul_one]
      rwa [hinv] at this
    have hle := hα.abs_sub_convergent_le_one_div_partialQuotient_mul_sq n
    have hinv_le : 1 / (((f b).partialQuotient n : ℝ) * (q : ℝ) ^ 2) ≤ ψ q := by
      rw [one_div]
      calc (((f b).partialQuotient n : ℝ) * (q : ℝ) ^ 2)⁻¹
          ≤ ((ψ q)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hψ_pos) hden_ge
        _ = ψ q := inv_inv (ψ q)
    exact hle.trans hinv_le
  intro hcount
  have : Countable {α : ℝ | ApproximatedAtSpeed ψ α} := hcount.to_subtype
  let g : (ℕ → Bool) → {α : ℝ | ApproximatedAtSpeed ψ α} := fun b ↦ ⟨f b, hf_mem b⟩
  have hg_inj : Function.Injective g := fun b₁ b₂ h ↦ hf_inj (congrArg Subtype.val h)
  exact not_countable_nat_to_bool hg_inj.countable

/-- For every positive speed function `ψ : ℕ → ℝ`, there are uncountably many irrational numbers
approximated at speed `ψ`. -/
theorem uncountable_approximatedAtSpeed {ψ : ℕ → ℝ} (hpos : ∀ q : ℕ, 1 ≤ q → 0 < ψ q) :
    Uncountable {α : ℝ | ApproximatedAtSpeed ψ α} := by
  rw [← not_countable_iff, Set.countable_coe_iff]
  exact not_countable_approximatedAtSpeed hpos

/-! ### 4. Proposition 2: Bounded Type, Slow, and Badly Approximable Numbers -/

/-- Lower convergent approximation bound `1 / (3 * a_{n+1} * q_n^2) < |α - p_n / q_n|`. -/
theorem one_div_three_mul_partialQuotient_lt_abs_sub_convergent
    {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (1 / 3 : ℝ) / ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2) <
      |α - (α.convergent n : ℝ)| := by
  have ha1 : (1 : ℝ) ≤ (α.partialQuotient n : ℝ) :=
    Nat.one_le_cast.mpr (hα.one_le_partialQuotient n)
  have hqpos : (0 : ℝ) < ((α.convergent n).den : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (α.convergent n).den_pos)
  have hden_le : ((α.partialQuotient n : ℝ) + 2) * ((α.convergent n).den : ℝ) ^ 2 ≤
      3 * ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2) := by
    nlinarith
  have hlt := hα.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent n
  have h1 : (1 / 3 : ℝ) / ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2) =
      1 / (3 * ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2)) := by
    rw [div_div]
  rw [h1]
  have hpos_lhs : 0 < ((α.partialQuotient n : ℝ) + 2) * ((α.convergent n).den : ℝ) ^ 2 := by
    positivity
  exact (one_div_le_one_div_of_le hpos_lhs hden_le).trans_lt hlt

/-- Strict upper convergent approximation bound `|α - p_n / q_n| < 1 / (a_{n+1} * q_n^2)`. -/
theorem abs_sub_convergent_lt_one_div_partialQuotient
    {α : ℝ} (hα : Irrational α) (n : ℕ) :
    |α - (α.convergent n : ℝ)| <
      1 / ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2) := by
  set r : ℚ := α.convergent n
  have hqpos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hcf : PaperLib.Dynamics.cfApproxDist α n = (r.den : ℝ) * |α - (r : ℝ)| := by
    rw [PaperLib.Dynamics.cfApproxDist_eq_abs_convergent hα n]
    calc |(r.den : ℝ) * α - (r.num : ℝ)|
        = |(r.den : ℝ) * (α - (r.num : ℝ) / r.den)| := by
          rw [mul_sub, mul_div_cancel₀ _ hqpos.ne']
      _ = |(r.den : ℝ)| * |α - (r.num : ℝ) / r.den| := abs_mul _ _
      _ = (r.den : ℝ) * |α - (r : ℝ)| := by rw [abs_of_pos hqpos, ← Rat.cast_def]
  have hlt1 : PaperLib.Dynamics.cfApproxDist α n < 1 / ((α.convergent (n + 1)).den : ℝ) := by
    rw [Dynamics.den_convergent_eq_convDen hα (n + 1)]
    exact PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen hα n
  have hlt2 : |α - (r : ℝ)| < 1 / ((r.den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) := by
    have hdiv := div_lt_div_of_pos_right hlt1 hqpos
    rw [hcf, mul_div_cancel_left₀ _ hqpos.ne', div_div, mul_comm] at hdiv
    exact hdiv
  have hapos : (0 : ℝ) < α.partialQuotient n := Nat.cast_pos.mpr (hα.one_le_partialQuotient n)
  have hden_ge : (α.partialQuotient n : ℝ) * (r.den : ℝ) ^ 2 ≤
      (r.den : ℝ) * ((α.convergent (n + 1)).den : ℝ) := by
    have hnat : (α.partialQuotient n : ℝ) * (r.den : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast hα.partialQuotient_mul_den_convergent_le n
    nlinarith
  exact hlt2.trans_le (one_div_le_one_div_of_le (mul_pos hapos (sq_pos_of_pos hqpos)) hden_ge)

/-- An irrational number is slow if and only if it is badly approximable. -/
theorem isSlow_iff_isBadlyApproximable {α : ℝ} : IsSlow α ↔ IsBadlyApproximable α := by
  constructor
  · intro h
    obtain ⟨hα, ε, hε, hnot⟩ := isSlow_iff.mp h
    rw [isBadlyApproximable_iff]
    exact exists_atDistance_of_not_approximatedAtSpeed hα hε hnot
  · intro h
    obtain ⟨ε, hε, hdist_all⟩ := isBadlyApproximable_iff.mp h
    obtain ⟨hα, hdist⟩ := atDistance_iff.mp hdist_all
    rw [isSlow_iff]
    refine ⟨hα, ε, hε, fun hspeed ↦ ?_⟩
    obtain ⟨r, hr⟩ := (approximatedAtSpeed_iff.mp hspeed).2.nonempty
    exact (hdist r).not_ge hr

/-- **Proposition 2**: For any real number `α`, being of bounded type, being slow, and being badly
approximable are equivalent. -/
theorem boundedType_slow_badlyApproximable_tfae {α : ℝ} :
    List.TFAE [IsBoundedType α, IsSlow α, IsBadlyApproximable α] := by
  tfae_have 1 → 3 := fun h ↦ by
    rw [isBoundedType_def] at h
    exact isBadlyApproximable_iff_tauCeti.mpr
      (TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mpr h)
  tfae_have 3 → 2 := isSlow_iff_isBadlyApproximable.mpr
  tfae_have 2 → 1 := fun hslow ↦ by
    classical
    obtain ⟨hα, ε, hε, hnot⟩ := isSlow_iff.mp hslow
    rw [isBoundedType_iff]
    refine ⟨hα, ?_⟩
    let S : Set ℕ := {n : ℕ | ⌈ε⁻¹⌉₊ ≤ α.partialQuotient n}
    have hSfin : S.Finite := by
      by_contra hSinf
      refine hnot (approximatedAtSpeed_iff.mpr
        ⟨hα, infinite_of_infinite_convergent hα hSinf fun n hn ↦ ?_⟩)
      change |α - (α.convergent n : ℝ)| ≤ ε * ((α.convergent n).den : ℝ) ^ (-2 : ℝ)
      rw [rpow_neg_two_eq_one_div_sq]
      have hlt := abs_sub_convergent_lt_one_div_partialQuotient hα n
      have ha_ge : ε⁻¹ ≤ (α.partialQuotient n : ℝ) :=
        (Nat.le_ceil ε⁻¹).trans (Nat.cast_le.mpr hn)
      have hqpos : (0 : ℝ) < ((α.convergent n).den : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (α.convergent n).den_pos)
      have hle : 1 / ((α.partialQuotient n : ℝ) * ((α.convergent n).den : ℝ) ^ 2) ≤
          ε * (1 / ((α.convergent n).den : ℝ) ^ 2) := by
        rw [mul_one_div,
          div_le_div_iff₀ (mul_pos (lt_of_lt_of_le (inv_pos.mpr hε) ha_ge) hqpos) hqpos]
        have h1 : (1 : ℝ) ≤ ε * (α.partialQuotient n : ℝ) := by
          have := mul_le_mul_of_nonneg_left ha_ge hε.le
          rwa [mul_inv_cancel₀ hε.ne'] at this
        nlinarith
      exact hlt.le.trans hle
    refine ⟨max ⌈ε⁻¹⌉₊ (hSfin.toFinset.sup α.partialQuotient), fun k ↦ ?_⟩
    by_cases hk : k ∈ S
    · exact le_trans (Finset.le_sup (f := α.partialQuotient) (hSfin.mem_toFinset.mpr hk))
        (le_max_right _ _)
    · exact le_trans (Nat.le_of_not_ge hk) (le_max_left _ _)
  tfae_finish

/-! ### 5. Fibonacci Growth, Denominator Criterion, Strict Inclusions, and Brjuno Numbers -/

private lemma goldenRatio_pow_le_fib_add_two (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [Nat.fib]
    · simp only [pow_one, Nat.reduceAdd, Nat.fib_one, Nat.fib_add_two]
      exact Real.goldenRatio_lt_two.le
    · have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hpow : Real.goldenRatio ^ (m + 2) =
          Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        have hsq := Real.goldenRatio_sq
        calc Real.goldenRatio ^ (m + 2)
            = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [hsq]
          _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by ring
      rw [hpow, Nat.fib_add_two, Nat.cast_add]
      linarith

/-- Lower exponential bound `φ ^ (n - 1) ≤ F_{n + 1}` for Fibonacci numbers. -/
theorem goldenRatio_pow_pred_le_fib_succ (n : ℕ) :
    Real.goldenRatio ^ (n - 1 : ℕ) ≤ (Nat.fib (n + 1) : ℝ) := by
  cases n with
  | zero => simp [Nat.fib]
  | succ k =>
    simpa [Nat.succ_sub_one] using goldenRatio_pow_le_fib_add_two k

/-- Lower exponential bound `φ ^ (n - 1) ≤ q_n` for convergent denominators of any irrational
number `α`. -/
theorem goldenRatio_pow_pred_le_den_convergent {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Real.goldenRatio ^ (n - 1 : ℕ) ≤ ((α.convergent n).den : ℝ) :=
  (goldenRatio_pow_pred_le_fib_succ n).trans
    (Nat.cast_le.mpr (Real.fib_succ_le_den_convergent hα n))

/-- The reciprocal convergent denominators `1 / q_n` are summable for every irrational `α`. -/
theorem summable_inv_den_convergent {α : ℝ} (hα : Irrational α) :
    Summable fun n : ℕ ↦ (1 : ℝ) / ((α.convergent n).den : ℝ) := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have hgeom : Summable fun n : ℕ ↦ Real.goldenRatio * (Real.goldenRatio⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hφpos.le) hinv_lt).mul_left Real.goldenRatio
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hqpos : (0 : ℝ) < (α.convergent n).den := Nat.cast_pos.mpr (α.convergent n).den_pos
  have hpow_le : Real.goldenRatio ^ n ≤ Real.goldenRatio * ((α.convergent n).den : ℝ) := by
    cases n with
    | zero =>
      have h1 : (1 : ℝ) ≤ (α.convergent 0).den := Nat.one_le_cast.mpr (α.convergent 0).den_pos
      simpa using (hφ.le.trans (le_mul_of_one_le_right hφpos.le h1))
    | succ k =>
      have h := goldenRatio_pow_pred_le_den_convergent hα (k + 1)
      rw [Nat.succ_sub_one] at h
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left h hφpos.le
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hqpos (pow_pos hφpos n), one_mul]
  simpa [mul_comm] using hpow_le

/-- The series `∑ (log q_n) / q_n` converges for every irrational `α`. -/
theorem summable_log_div_den_convergent {α : ℝ} (hα : Irrational α) :
    Summable fun n : ℕ ↦
      Real.log ((α.convergent n).den : ℝ) / ((α.convergent n).den : ℝ) := by
  set r : ℝ := Real.sqrt Real.goldenRatio
  have hr_gt : 1 < r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one Real.one_lt_goldenRatio
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hgeom : Summable fun n : ℕ ↦ (2 * r) * (r⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hr_pos.le)
      (inv_lt_one_of_one_lt₀ hr_gt)).mul_left (2 * r)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
  · have hq1 : (1 : ℝ) ≤ (α.convergent n).den := Nat.one_le_cast.mpr (α.convergent n).den_pos
    exact div_nonneg (Real.log_nonneg hq1) (zero_le_one.trans hq1)
  · set q : ℝ := ((α.convergent n).den : ℝ)
    have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (α.convergent n).den_pos
    have hqpos : 0 < q := zero_lt_one.trans_le hq1
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
    have hlog_le : Real.log q ≤ 2 * Real.sqrt q := by
      have h1 : Real.log q = 2 * Real.log (Real.sqrt q) := by
        rw [two_mul, ← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hqpos.le]
      have h2 : Real.log (Real.sqrt q) ≤ Real.sqrt q - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      linarith
    have hdiv_le : Real.log q / q ≤ 2 / Real.sqrt q := by
      have hmul : Real.log q / q ≤ (2 * Real.sqrt q) / (Real.sqrt q * Real.sqrt q) := by
        rw [Real.mul_self_sqrt hqpos.le]
        exact div_le_div_of_nonneg_right hlog_le hqpos.le
      rwa [mul_div_mul_right 2 (Real.sqrt q) hsq_pos.ne'] at hmul
    have hr_le : r ^ n ≤ r * Real.sqrt q := by
      cases n with
      | zero =>
        have h1 : 1 ≤ Real.sqrt q := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt hq1
        simpa using hr_gt.le.trans (le_mul_of_one_le_right hr_pos.le h1)
      | succ k =>
        have h := goldenRatio_pow_pred_le_den_convergent hα (k + 1)
        rw [Nat.succ_sub_one] at h
        have hsq : r ^ k ≤ Real.sqrt q := by
          rw [show r ^ k = Real.sqrt (Real.goldenRatio ^ k) from
            sqrt_pow_eq Real.goldenRatio_pos.le k]
          exact Real.sqrt_le_sqrt h
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hsq hr_pos.le
    have htail : 2 / Real.sqrt q ≤ (2 * r) * (r⁻¹) ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hsq_pos (pow_pos hr_pos n)]
      nlinarith
    exact hdiv_le.trans htail

/-- Convergent-denominator characterization of `D(γ)`: for `γ ≥ 0` and irrational `α`, `α ∈ D(γ)`
if and only if there exists `C > 0` such that `q_{n + 1} < C * q_n ^ (1 + γ)` for all `n`. -/
theorem mem_diophantineClassOf_iff_exists_den_bound {γ α : ℝ} (hγ : 0 ≤ γ) (hα : Irrational α) :
    α ∈ DiophantineClassOf γ ↔
      ∃ C > (0 : ℝ), ∀ n : ℕ,
        ((α.convergent (n + 1)).den : ℝ) < C * ((α.convergent n).den : ℝ) ^ (1 + γ) := by
  constructor
  · intro hmem
    obtain ⟨_, ε, hε, hdist_all⟩ := mem_diophantineClassOf_iff.mp hmem
    obtain ⟨_, hdist⟩ := atDistance_iff.mp hdist_all
    refine ⟨ε⁻¹, inv_pos.mpr hε, fun n ↦ ?_⟩
    set qn : ℝ := ((α.convergent n).den : ℝ)
    set qn1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
    have hqn_pos : 0 < qn := Nat.cast_pos.mpr (α.convergent n).den_pos
    have hqn1_pos : 0 < qn1 := Nat.cast_pos.mpr (α.convergent (n + 1)).den_pos
    have hlt : ε * qn ^ (-(2 + γ)) < 1 / (qn * qn1) :=
      (hdist (α.convergent n)).trans_le (Real.abs_sub_convergent_le α n)
    have hpow : qn ^ (2 + γ) = qn * qn ^ (1 + γ) := by
      rw [show (2 + γ : ℝ) = 1 + (1 + γ) by ring, Real.rpow_add hqn_pos, Real.rpow_one]
    rw [Real.rpow_neg hqn_pos.le, hpow, ← div_eq_mul_inv] at hlt
    have hden_pos : 0 < qn * qn ^ (1 + γ) :=
      mul_pos hqn_pos (Real.rpow_pos_of_pos hqn_pos _)
    rw [div_lt_div_iff₀ hden_pos (mul_pos hqn_pos hqn1_pos), one_mul] at hlt
    have hcancel : ε * qn1 < qn ^ (1 + γ) := by
      have : qn * (ε * qn1) < qn * qn ^ (1 + γ) := by linarith
      exact lt_of_mul_lt_mul_left this hqn_pos.le
    have := mul_lt_mul_of_pos_left hcancel (inv_pos.mpr hε)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at this
  · rintro ⟨C, hC, hbound⟩
    classical
    refine mem_diophantineClassOf_iff.mpr
      ⟨hγ, (2 * C)⁻¹, inv_pos.mpr (by positivity), atDistance_iff.mpr ⟨hα, ?_⟩⟩
    intro r
    set q : ℕ := r.den
    have hq_pos : 0 < q := r.den_pos
    have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hex : ∃ m : ℕ, q < Dynamics.convDen α m := by
      have ht := (Real.tendsto_den_convergent hα).eventually (eventually_ge_atTop (q + 1))
      rw [eventually_atTop] at ht
      obtain ⟨m, hm⟩ := ht
      refine ⟨m, ?_⟩
      rw [← Dynamics.den_convergent_eq_convDen hα m]
      exact Nat.lt_of_succ_le (hm m le_rfl)
    let m : ℕ := Nat.find hex
    have hm_gt : q < Dynamics.convDen α m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, Dynamics.convDen_zero] at hm_gt
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hqn_le : Dynamics.convDen α n ≤ q := by
      have hnot := Nat.find_min hex (m := n) (by omega)
      exact Nat.le_of_not_gt hnot
    have hq_lt : q < Dynamics.convDen α (n + 1) := by simpa [hn] using hm_gt
    have hdist1 : 1 / ((Dynamics.convDen α (n + 1) : ℝ) + (Dynamics.convDen α n : ℝ)) <
        Real.distInt ((q : ℝ) * α) :=
      (PaperLib.Dynamics.one_div_convDen_add_lt_cfApproxDist hα n).trans_le
        (PaperLib.Dynamics.cfApproxDist_le_distInt_of_lt hα n hq_pos hq_lt)
    have hsum_le : (Dynamics.convDen α (n + 1) : ℝ) + (Dynamics.convDen α n : ℝ) <
        2 * C * (q : ℝ) ^ (1 + γ) := by
      have hmono : (Dynamics.convDen α n : ℝ) ≤ (Dynamics.convDen α (n + 1) : ℝ) :=
        Nat.cast_le.mpr (PaperLib.Dynamics.convDen_le_succ hα n)
      have hb : (Dynamics.convDen α (n + 1) : ℝ) < C * (Dynamics.convDen α n : ℝ) ^ (1 + γ) := by
        rw [← Dynamics.den_convergent_eq_convDen hα (n + 1),
          ← Dynamics.den_convergent_eq_convDen hα n]
        exact hbound n
      have hrpow_le : (Dynamics.convDen α n : ℝ) ^ (1 + γ) ≤ (q : ℝ) ^ (1 + γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hqn_le) (by linarith)
      nlinarith
    have hpos_sum : 0 < (Dynamics.convDen α (n + 1) : ℝ) + (Dynamics.convDen α n : ℝ) := by
      have h1 : 1 ≤ Dynamics.convDen α n := Dynamics.one_le_convDen hα n
      positivity
    have hdist2 : 1 / (2 * C * (q : ℝ) ^ (1 + γ)) < Real.distInt ((q : ℝ) * α) :=
      (one_div_lt_one_div_of_lt hpos_sum hsum_le).trans hdist1
    have hdiv := div_lt_div_of_pos_right hdist2 hqR_pos
    have hmin : Real.distInt ((q : ℝ) * α) / (q : ℝ) ≤ |α - (r : ℝ)| := by
      rw [← minRatDist_of_pos α hq_pos]
      have h := minRatDist_le_abs_sub_div α hq_pos r.num
      rwa [← Rat.cast_def] at h
    have hlhs : (2 * C)⁻¹ * (q : ℝ) ^ (-(2 + γ)) =
        (1 / (2 * C * (q : ℝ) ^ (1 + γ))) / (q : ℝ) := by
      rw [Real.rpow_neg hqR_pos.le, show (2 + γ : ℝ) = (1 + γ) + 1 by ring,
        Real.rpow_add hqR_pos, Real.rpow_one]
      ring
    rw [hlhs]
    exact hdiv.trans_le hmin

/-! ### Strictness of the Diophantine Hierarchy -/

/-- The irrational number `[0; 1, 2, 3, …]` belongs to `D(+)` but is not badly approximable. -/
theorem exists_mem_diophantineAll_not_isBadlyApproximable :
    ∃ α : ℝ, α ∈ diophantineAll ∧ ¬ IsBadlyApproximable α := by
  let a : ℕ → ℕ := fun n ↦ n
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ hi
  let α : ℝ := GenContFract.infEvalInt 0 a
  have hα : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  refine ⟨α, ?_, ?_⟩
  · rw [mem_diophantineAll_iff]
    intro γ hγ
    rw [mem_diophantineClassOf_iff_exists_den_bound hγ.le hα]
    set c : ℝ := γ * Real.log Real.goldenRatio
    have hc : 0 < c := mul_pos hγ (Real.log_pos Real.one_lt_goldenRatio)
    refine ⟨3 + 2 / c, by positivity, fun n ↦ ?_⟩
    set qn : ℝ := ((α.convergent n).den : ℝ)
    have hqn_pos : 0 < qn := Nat.cast_pos.mpr (α.convergent n).den_pos
    have hsucc : ((α.convergent (n + 1)).den : ℝ) ≤ ((n : ℝ) + 2) * qn := by
      have hnat := hα.den_convergent_succ_le_partialQuotient_add_one_mul n
      rw [partialQuotient_infEvalInt_zero ha n] at hnat
      have hcast : ((α.convergent (n + 1)).den : ℝ) ≤
          ((n + 1 + 1 : ℕ) : ℝ) * ((α.convergent n).den : ℝ) := by
        have h' := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa [a, Nat.cast_mul] using h'
      push_cast at hcast
      linarith
    have hlin : (n : ℝ) + 2 < (3 + 2 / c) * qn ^ γ := by
      cases n with
      | zero =>
        have h1 : (1 : ℝ) ≤ qn := Nat.one_le_cast.mpr (α.convergent 0).den_pos
        have hpow : (1 : ℝ) ≤ qn ^ γ := Real.one_le_rpow h1 hγ.le
        have hpos_div : 0 < 2 / c := by positivity
        nlinarith
      | succ k =>
        have hφ : Real.goldenRatio ^ k ≤ qn := by
          have h := goldenRatio_pow_pred_le_den_convergent hα (k + 1)
          rw [Nat.succ_sub_one] at h
          exact h
        have hexp : (k : ℝ) * c + 1 ≤ qn ^ γ := by
          have h1 : (Real.goldenRatio ^ k) ^ γ ≤ qn ^ γ :=
            Real.rpow_le_rpow (pow_nonneg Real.goldenRatio_pos.le k) hφ hγ.le
          have h2 : (Real.goldenRatio ^ k) ^ γ = Real.exp ((k : ℝ) * c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le,
              Real.rpow_def_of_pos Real.goldenRatio_pos]
            congr 1; ring
          rw [h2] at h1
          exact (Real.add_one_le_exp _).trans h1
        have hpos_div : 0 < 2 / c := by positivity
        have hcancel : (2 / c) * ((k : ℝ) * c) = 2 * (k : ℝ) := by field_simp [hc.ne']
        have hprod : (3 + 2 / c) * ((k : ℝ) * c + 1) ≤ (3 + 2 / c) * qn ^ γ :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        have hkd : 0 ≤ (k : ℝ) * c := mul_nonneg (Nat.cast_nonneg k) hc.le
        push_cast
        nlinarith
    have hmul : ((n : ℝ) + 2) * qn < ((3 + 2 / c) * qn ^ γ) * qn :=
      mul_lt_mul_of_pos_right hlin hqn_pos
    have hrpow : qn ^ γ * qn = qn ^ (1 + γ) := by
      rw [Real.rpow_add hqn_pos, Real.rpow_one, mul_comm]
    rw [mul_assoc, hrpow] at hmul
    exact hsucc.trans_lt hmul
  · intro hbad
    have hbt : IsBoundedType α :=
      (boundedType_slow_badlyApproximable_tfae.out 3 1).mp hbad
    obtain ⟨_, M, hM⟩ := isBoundedType_iff.mp hbt
    have hle := hM M
    rw [partialQuotient_infEvalInt_zero ha M] at hle
    dsimp only [a] at hle
    omega

private noncomputable def diophDenPair (γ : ℝ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let p := diophDenPair γ n
    (p.2, ⌈(p.2 : ℝ) ^ γ⌉₊ * p.2 + p.1)

private noncomputable def diophDigit (γ : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌈((diophDenPair γ n).2 : ℝ) ^ γ⌉₊

private lemma one_le_diophDenPair_snd (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    1 ≤ (diophDenPair γ n).2 := by
  induction n with
  | zero => simp [diophDenPair]
  | succ n ih =>
    simp only [diophDenPair]
    have hpow : (1 : ℝ) ≤ ((diophDenPair γ n).2 : ℝ) ^ γ :=
      Real.one_le_rpow (Nat.one_le_cast.mpr ih) hγ
    have hceil : 1 ≤ ⌈((diophDenPair γ n).2 : ℝ) ^ γ⌉₊ := by
      exact_mod_cast hpow.trans (Nat.le_ceil _)
    nlinarith

private lemma one_le_diophDigit (γ : ℝ) (hγ : 0 ≤ γ) :
    ∀ i, 1 ≤ i → 1 ≤ diophDigit γ i
  | 0, hi => by omega
  | 1, _ => le_rfl
  | n + 2, _ => by
    simp only [diophDigit]
    have h1 := one_le_diophDenPair_snd γ hγ n
    have hpow : (1 : ℝ) ≤ ((diophDenPair γ n).2 : ℝ) ^ γ :=
      Real.one_le_rpow (Nat.one_le_cast.mpr h1) hγ
    exact_mod_cast hpow.trans (Nat.le_ceil _)

private lemma diophDenPair_eq_cfDenSeq (γ : ℝ) (n : ℕ) :
    diophDenPair γ n =
      (GenContFract.cfDenSeq (diophDigit γ) n,
       GenContFract.cfDenSeq (diophDigit γ) (n + 1)) := by
  induction n with
  | zero => simp [diophDenPair, diophDigit]
  | succ n ih =>
    simp only [diophDenPair, ih, Prod.mk.injEq, true_and]
    rw [GenContFract.cfDenSeq_add_two]
    simp [diophDigit, ih]

/-- For any `0 < γ₁ < γ₂`, there exists an irrational number in `D(γ₂)` outside `D(γ₁)`. -/
theorem exists_mem_diophantineClassOf_not_mem {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hlt : γ₁ < γ₂) :
    ∃ α : ℝ, α ∈ DiophantineClassOf γ₂ ∧ α ∉ DiophantineClassOf γ₁ := by
  have hγ₂ : 0 ≤ γ₂ := (hγ₁.trans hlt).le
  have ha := one_le_diophDigit γ₂ hγ₂
  let α : ℝ := GenContFract.infEvalInt 0 (diophDigit γ₂)
  have hα : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  refine ⟨α, ?_, ?_⟩
  · rw [mem_diophantineClassOf_iff_exists_den_bound hγ₂ hα]
    refine ⟨4, by norm_num, fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [den_convergent_infEvalInt_zero ha 0, den_convergent_infEvalInt_zero ha 1]
      simp [diophDigit]
    | succ k =>
      set q : ℝ := ((α.convergent (k + 1)).den : ℝ)
      have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (α.convergent (k + 1)).den_pos
      have hq_pos : 0 < q := zero_lt_one.trans_le hq1
      have hq_pow : 1 ≤ q ^ γ₂ := Real.one_le_rpow hq1 hγ₂
      have hsucc : ((α.convergent (k + 2)).den : ℝ) ≤
          ((α.partialQuotient (k + 1) : ℝ) + 1) * q := by
        have hnat := hα.den_convergent_succ_le_partialQuotient_add_one_mul (k + 1)
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa [q, Nat.cast_mul, Nat.cast_add] using hcast
      have hpq : α.partialQuotient (k + 1) = ⌈q ^ γ₂⌉₊ := by
        rw [partialQuotient_infEvalInt_zero ha (k + 1), diophDigit, diophDenPair_eq_cfDenSeq,
          ← den_convergent_infEvalInt_zero ha (k + 1)]
      have hceil_lt : (α.partialQuotient (k + 1) : ℝ) < q ^ γ₂ + 1 := by
        rw [hpq]
        exact Nat.ceil_lt_add_one (Real.rpow_nonneg hq_pos.le _)
      have hrpow : q ^ γ₂ * q = q ^ (1 + γ₂) := by
        rw [Real.rpow_add hq_pos, Real.rpow_one, mul_comm]
      have hlt' : ((α.partialQuotient (k + 1) : ℝ) + 1) * q < 4 * q ^ (1 + γ₂) := by
        rw [← hrpow]; nlinarith
      exact hsucc.trans_lt hlt'
  · intro hmem
    rw [mem_diophantineClassOf_iff_exists_den_bound hγ₁.le hα] at hmem
    obtain ⟨C, hC, hbound⟩ := hmem
    have hδ : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
    let M : ℕ := ⌈C ^ ((γ₂ - γ₁)⁻¹)⌉₊ + 1
    have ht := (Real.tendsto_den_convergent hα).eventually (eventually_ge_atTop M)
    rw [eventually_atTop] at ht
    obtain ⟨N, hN⟩ := ht
    let k : ℕ := N
    have hq_ge : (M : ℝ) ≤ ((α.convergent (k + 1)).den : ℝ) :=
      Nat.cast_le.mpr (hN (k + 1) (Nat.le_succ N))
    set q : ℝ := ((α.convergent (k + 1)).den : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr (α.convergent (k + 1)).den_pos
    have hlb : q ^ (1 + γ₂) ≤ ((α.convergent (k + 2)).den : ℝ) := by
      have hnat : (α.partialQuotient (k + 1) : ℝ) * q ≤ ((α.convergent (k + 2)).den : ℝ) := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (hα.partialQuotient_mul_den_convergent_le (k + 1))
        simpa [q, Nat.cast_mul] using hcast
      have hpq : α.partialQuotient (k + 1) = ⌈q ^ γ₂⌉₊ := by
        rw [partialQuotient_infEvalInt_zero ha (k + 1), diophDigit, diophDenPair_eq_cfDenSeq,
          ← den_convergent_infEvalInt_zero ha (k + 1)]
      have hceil : q ^ γ₂ ≤ (α.partialQuotient (k + 1) : ℝ) := by
        rw [hpq]; exact Nat.le_ceil _
      have hrpow : q ^ (1 + γ₂) = q ^ γ₂ * q := by
        rw [Real.rpow_add hq_pos, Real.rpow_one, mul_comm]
      rw [hrpow]
      exact (mul_le_mul_of_nonneg_right hceil hq_pos.le).trans hnat
    have hlt_pow : q ^ (1 + γ₂) < C * q ^ (1 + γ₁) := hlb.trans_lt (hbound (k + 1))
    have hlt_diff : q ^ (γ₂ - γ₁) < C := by
      have h1 : q ^ (1 + γ₂) = q ^ (γ₂ - γ₁) * q ^ (1 + γ₁) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [h1] at hlt_pow
      exact lt_of_mul_lt_mul_right hlt_pow (Real.rpow_pos_of_pos hq_pos _).le
    have hgt_C : C < q ^ (γ₂ - γ₁) := by
      have hC_lt_q : C ^ ((γ₂ - γ₁)⁻¹) < q := by
        have h1 : C ^ ((γ₂ - γ₁)⁻¹) ≤ (⌈C ^ ((γ₂ - γ₁)⁻¹)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈C ^ ((γ₂ - γ₁)⁻¹)⌉₊ : ℝ) < (M : ℝ) := by
          dsimp only [M]; push_cast; linarith
        exact (h1.trans_lt h2).trans_le hq_ge
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hC_lt_q hδ
      rwa [← Real.rpow_mul hC.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hpow
    exact hlt_diff.not_gt hgt_C

/-- Strict inclusion `D(0) ⊂ D(+)`. -/
theorem diophantineClassOf_zero_ssubset_diophantineAll :
    DiophantineClassOf 0 ⊂ diophantineAll := by
  refine ssubset_iff_subset_ne.mpr ⟨diophantineClassOf_zero_subset_diophantineAll, fun heq ↦ ?_⟩
  obtain ⟨α, hall, hnot⟩ := exists_mem_diophantineAll_not_isBadlyApproximable
  rw [← heq, diophantineClassOf_zero_eq_badlyApproximable] at hall
  exact hnot hall

/-- Strict inclusion `D(+) ⊂ D(γ)` for every `γ > 0`. -/
theorem diophantineAll_ssubset_diophantineClassOf {γ : ℝ} (hγ : 0 < γ) :
    diophantineAll ⊂ DiophantineClassOf γ := by
  refine ssubset_iff_subset_ne.mpr ⟨diophantineAll_subset_diophantineClassOf hγ, fun heq ↦ ?_⟩
  obtain ⟨α, hmem, hnot⟩ := exists_mem_diophantineClassOf_not_mem (half_pos hγ) (half_lt_self hγ)
  rw [← heq] at hmem
  exact hnot (mem_diophantineAll_iff.mp hmem (γ / 2) (half_pos hγ))

/-- Strict inclusion `D(γ₁) ⊂ D(γ₂)` for `0 < γ₁ < γ₂`. -/
theorem diophantineClassOf_ssubset_of_lt {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hlt : γ₁ < γ₂) :
    DiophantineClassOf γ₁ ⊂ DiophantineClassOf γ₂ := by
  refine ssubset_iff_subset_ne.mpr ⟨diophantineClassOf_subset_of_le hlt.le, fun heq ↦ ?_⟩
  obtain ⟨α, hmem, hnot⟩ := exists_mem_diophantineClassOf_not_mem hγ₁ hlt
  rw [← heq] at hmem
  exact hnot hmem

/-- Strict inclusion `D(γ) ⊂ D(∞)` for every `γ > 0`. -/
theorem diophantineClassOf_ssubset_diophantineUnion {γ : ℝ} (hγ : 0 < γ) :
    DiophantineClassOf γ ⊂ diophantineUnion := by
  refine ssubset_iff_subset_ne.mpr ⟨diophantineClassOf_subset_diophantineUnion hγ, fun heq ↦ ?_⟩
  obtain ⟨α, hmem, hnot⟩ := exists_mem_diophantineClassOf_not_mem hγ (lt_add_one γ)
  have hunion : α ∈ diophantineUnion :=
    diophantineClassOf_subset_diophantineUnion (by linarith) hmem
  rw [← heq] at hunion
  exact hnot hunion

/-! ### Inclusion `D(∞) ⊆ IsBrjuno` and Strictness -/

/-- Every Diophantine number (`α ∈ D(∞)`) satisfies the Brjuno condition. -/
theorem mem_diophantineUnion_isBrjuno {α : ℝ} (h : α ∈ diophantineUnion) : IsBrjuno α := by
  obtain ⟨γ, hγ, hmem⟩ := mem_diophantineUnion_iff.mp h
  have hα : Irrational α := irrational_of_mem_diophantineClassOf hmem
  obtain ⟨C, hC, hbound⟩ := (mem_diophantineClassOf_iff_exists_den_bound hγ.le hα).mp hmem
  rw [isBrjuno_iff]
  refine ⟨hα, ?_⟩
  have hdom : Summable fun n : ℕ ↦
      Real.log C * ((1 : ℝ) / ((α.convergent n).den : ℝ)) +
        (1 + γ) * (Real.log ((α.convergent n).den : ℝ) / ((α.convergent n).den : ℝ)) :=
    ((summable_inv_den_convergent hα).mul_left (Real.log C)).add
      ((summable_log_div_den_convergent hα).mul_left (1 + γ))
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · have hq1 : (1 : ℝ) ≤ (α.convergent (n + 1)).den :=
      Nat.one_le_cast.mpr (α.convergent (n + 1)).den_pos
    exact div_nonneg (Real.log_nonneg hq1) (Nat.cast_nonneg _)
  · set qn : ℝ := ((α.convergent n).den : ℝ)
    set qn1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
    have hqn_pos : 0 < qn := Nat.cast_pos.mpr (α.convergent n).den_pos
    have hqn1_pos : 0 < qn1 := Nat.cast_pos.mpr (α.convergent (n + 1)).den_pos
    have hlog_le : Real.log qn1 ≤ Real.log C + (1 + γ) * Real.log qn := by
      have h1 : Real.log qn1 ≤ Real.log (C * qn ^ (1 + γ)) :=
        Real.log_le_log hqn1_pos (hbound n).le
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hqn_pos _).ne',
        Real.log_rpow hqn_pos] at h1
      exact h1
    have hdiv := div_le_div_of_nonneg_right hlog_le hqn_pos.le
    calc Real.log qn1 / qn
        ≤ (Real.log C + (1 + γ) * Real.log qn) / qn := hdiv
      _ = Real.log C * (1 / qn) + (1 + γ) * (Real.log qn / qn) := by ring

private lemma cfDenSeq_ten_pow_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    10 ^ n.factorial ≤ GenContFract.cfDenSeq (fun k ↦ 10 ^ k.factorial) n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      rw [GenContFract.cfDenSeq_add_two]
      have h1 : 1 ≤ GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (m + 1) :=
        GenContFract.one_le_cfDenSeq fun j _ _ ↦ Nat.one_le_pow _ _ (by norm_num)
      have hmul : 10 ^ (m + 2).factorial ≤
          10 ^ (m + 2).factorial * GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (m + 1) :=
        Nat.le_mul_of_pos_right _ h1
      exact hmul.trans (Nat.le_add_right _ _)

private lemma cfDenSeq_ten_pow_factorial_le (n : ℕ) :
    GenContFract.cfDenSeq (fun k ↦ 10 ^ k.factorial) n ≤ 10 ^ (2 * n.factorial) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num [GenContFract.cfDenSeq_add_two, Nat.factorial]
    · rw [GenContFract.cfDenSeq_add_two]
      have ha : ∀ j, 1 ≤ j → j ≤ k + 3 → 1 ≤ 10 ^ j.factorial :=
        fun _ _ _ ↦ Nat.one_le_pow _ _ (by norm_num)
      have hmono : GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 1) ≤
          GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 2) :=
        GenContFract.cfDenSeq_mono (fun j h1 h2 ↦ ha j h1 (by omega)) (Nat.le_succ _)
      have hih := ih (k + 2) (by omega)
      have h2 : 10 ^ (k + 3).factorial *
            GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 2) +
          GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 1) ≤
          (10 ^ (k + 3).factorial + 1) *
            GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 2) := by
        nlinarith
      have h3 : (10 ^ (k + 3).factorial + 1) *
            GenContFract.cfDenSeq (fun j ↦ 10 ^ j.factorial) (k + 2) ≤
          10 * 10 ^ (k + 3).factorial * 10 ^ (2 * (k + 2).factorial) := by
        have hpow1 : 1 ≤ 10 ^ (k + 3).factorial := Nat.one_le_pow _ _ (by norm_num)
        have hle10 : 10 ^ (k + 3).factorial + 1 ≤ 10 * 10 ^ (k + 3).factorial := by omega
        exact Nat.mul_le_mul hle10 hih
      have hexp : 1 + (k + 3).factorial + 2 * (k + 2).factorial ≤ 2 * (k + 3).factorial := by
        have hf : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
        have hpos : 1 ≤ (k + 2).factorial := Nat.factorial_pos (k + 2)
        nlinarith
      have h4 : 10 * 10 ^ (k + 3).factorial * 10 ^ (2 * (k + 2).factorial) ≤
          10 ^ (2 * (k + 3).factorial) := by
        calc 10 * 10 ^ (k + 3).factorial * 10 ^ (2 * (k + 2).factorial)
            = 10 ^ (1 + (k + 3).factorial + 2 * (k + 2).factorial) := by
              rw [pow_add, pow_add, pow_one]
          _ ≤ 10 ^ (2 * (k + 3).factorial) := Nat.pow_le_pow_right (by norm_num) hexp
      exact h2.trans (h3.trans h4)

/-- There exists a Brjuno number outside `D(∞)`, witnessed by `[0; 10^{1!}, 10^{2!}, …]`. -/
theorem exists_isBrjuno_not_mem_diophantineUnion :
    ∃ α : ℝ, IsBrjuno α ∧ α ∉ diophantineUnion := by
  let a : ℕ → ℕ := fun k ↦ 10 ^ k.factorial
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ _ ↦ Nat.one_le_pow _ _ (by norm_num)
  let α : ℝ := GenContFract.infEvalInt 0 a
  have hα : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  refine ⟨α, ?_, ?_⟩
  · rw [isBrjuno_iff]
    refine ⟨hα, ?_⟩
    have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfact_sum : Summable fun n : ℕ ↦
        ((n + 1).factorial : ℝ) / ((α.convergent n).den : ℝ) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        (hgeom.mul_left 2)
      cases n with
      | zero =>
        rw [den_convergent_infEvalInt_zero ha 0]
        norm_num [Nat.factorial]
      | succ k =>
        have hq_ge : 10 ^ (k + 1).factorial ≤ (α.convergent (k + 1)).den := by
          rw [den_convergent_infEvalInt_zero ha (k + 1)]
          exact cfDenSeq_ten_pow_factorial_ge (k + 1) (Nat.succ_pos k)
        have hf1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
        have hpow1 : k + 2 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
        have hpow2 : k + 2 ≤ 2 ^ (k + 1).factorial :=
          hpow1.trans (Nat.pow_le_pow_right (by norm_num) hf1)
        have hpow3 : (k + 1).factorial ≤ 2 ^ (k + 1).factorial := Nat.lt_two_pow_self.le
        have hmul_le : (k + 2).factorial * 2 ^ (k + 1) ≤ 10 ^ (k + 1).factorial := by
          have h4 : (k + 2).factorial ≤ 5 ^ (k + 1).factorial := by
            calc (k + 2).factorial
                = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
              _ ≤ 2 ^ (k + 1).factorial * 2 ^ (k + 1).factorial := Nat.mul_le_mul hpow2 hpow3
              _ = 4 ^ (k + 1).factorial := by rw [← mul_pow]; norm_num
              _ ≤ 5 ^ (k + 1).factorial := Nat.pow_le_pow_left (by norm_num) _
          have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + 1).factorial :=
            Nat.pow_le_pow_right (by norm_num) hf1
          calc (k + 2).factorial * 2 ^ (k + 1)
              ≤ 5 ^ (k + 1).factorial * 2 ^ (k + 1).factorial := Nat.mul_le_mul h4 h2
            _ = 10 ^ (k + 1).factorial := by rw [← mul_pow]; norm_num
        have hq_pos : (0 : ℝ) < (α.convergent (k + 1)).den :=
          Nat.cast_pos.mpr (α.convergent (k + 1)).den_pos
        have hreal : ((k + 2).factorial : ℝ) * (2 : ℝ) ^ (k + 1) ≤
            ((α.convergent (k + 1)).den : ℝ) := by
          exact_mod_cast hmul_le.trans hq_ge
        have hle1 : ((k + 2).factorial : ℝ) / ((α.convergent (k + 1)).den : ℝ) ≤
            (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow, div_le_iff₀ hq_pos, inv_mul_eq_div,
            le_div_iff₀ (pow_pos (by norm_num) _)]
          exact hreal
        have hle2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) :=
          le_mul_of_one_le_left (pow_nonneg (by norm_num) _) (by norm_num)
        exact hle1.trans hle2
    have hdom : Summable fun n : ℕ ↦
        Real.log 2 * ((1 : ℝ) / ((α.convergent n).den : ℝ)) +
          Real.log 10 * (((n + 1).factorial : ℝ) / ((α.convergent n).den : ℝ)) +
          Real.log ((α.convergent n).den : ℝ) / ((α.convergent n).den : ℝ) :=
      (((summable_inv_den_convergent hα).mul_left (Real.log 2)).add
        (hfact_sum.mul_left (Real.log 10))).add (summable_log_div_den_convergent hα)
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
    · have hq1 : (1 : ℝ) ≤ (α.convergent (n + 1)).den :=
        Nat.one_le_cast.mpr (α.convergent (n + 1)).den_pos
      exact div_nonneg (Real.log_nonneg hq1) (Nat.cast_nonneg _)
    · set qn : ℝ := ((α.convergent n).den : ℝ)
      set qn1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
      have hqn_pos : 0 < qn := Nat.cast_pos.mpr (α.convergent n).den_pos
      have hqn1_pos : 0 < qn1 := Nat.cast_pos.mpr (α.convergent (n + 1)).den_pos
      have hsucc : qn1 ≤ 2 * (10 : ℝ) ^ (n + 1).factorial * qn := by
        have hnat := hα.den_convergent_succ_le_partialQuotient_add_one_mul n
        rw [partialQuotient_infEvalInt_zero ha n] at hnat
        have ha1 : 1 ≤ a (n + 1) := ha (n + 1) (Nat.succ_pos n)
        have h2a : a (n + 1) + 1 ≤ 2 * a (n + 1) := by omega
        have hnat' : (α.convergent (n + 1)).den ≤ 2 * a (n + 1) * (α.convergent n).den :=
          hnat.trans (Nat.mul_le_mul_right _ h2a)
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat'
        simpa [qn, qn1, a, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hcast
      have hlog : Real.log qn1 ≤ Real.log 2 + ((n + 1).factorial : ℝ) * Real.log 10 +
          Real.log qn := by
        have h1 : Real.log qn1 ≤ Real.log (2 * (10 : ℝ) ^ (n + 1).factorial * qn) :=
          Real.log_le_log hqn1_pos hsucc
        have hp : (10 : ℝ) ^ (n + 1).factorial ≠ 0 := by positivity
        rw [Real.log_mul (by positivity) hqn_pos.ne', Real.log_mul (by norm_num) hp,
          Real.log_pow] at h1
        exact h1
      have hdiv := div_le_div_of_nonneg_right hlog hqn_pos.le
      calc Real.log qn1 / qn
          ≤ (Real.log 2 + ((n + 1).factorial : ℝ) * Real.log 10 + Real.log qn) / qn := hdiv
        _ = Real.log 2 * (1 / qn) + Real.log 10 * (((n + 1).factorial : ℝ) / qn) +
            Real.log qn / qn := by ring
  · intro hunion
    obtain ⟨γ, hγ, hmem⟩ := mem_diophantineUnion_iff.mp hunion
    obtain ⟨C, hC, hbound⟩ := (mem_diophantineClassOf_iff_exists_den_bound hγ.le hα).mp hmem
    let n : ℕ := ⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊ + 1
    have hqn_le : ((α.convergent n).den : ℝ) ≤ (10 : ℝ) ^ (2 * n.factorial) := by
      rw [den_convergent_infEvalInt_zero ha n]
      exact_mod_cast cfDenSeq_ten_pow_factorial_le n
    have hqn1_ge : (10 : ℝ) ^ (n + 1).factorial ≤ ((α.convergent (n + 1)).den : ℝ) := by
      rw [den_convergent_infEvalInt_zero ha (n + 1)]
      exact_mod_cast cfDenSeq_ten_pow_factorial_ge (n + 1) (Nat.succ_pos n)
    have hC_le : C ≤ (10 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 : ⌈C⌉₊ ≤ 10 ^ ⌈C⌉₊ :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by norm_num) _)
      have h2R : (⌈C⌉₊ : ℝ) ≤ (10 : ℝ) ^ ⌈C⌉₊ := by exact_mod_cast h2
      exact h1.trans h2R
    have hpow_le : ((α.convergent n).den : ℝ) ^ (1 + γ) ≤
        (10 : ℝ) ^ (⌈2 * (1 + γ)⌉₊ * n.factorial) := by
      have h1 : ((α.convergent n).den : ℝ) ^ (1 + γ) ≤
          ((10 : ℝ) ^ (2 * n.factorial)) ^ (1 + γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hqn_le (by linarith)
      have h2 : ((10 : ℝ) ^ (2 * n.factorial)) ^ (1 + γ) =
          (10 : ℝ) ^ ((2 * (1 + γ)) * (n.factorial : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have h3 : (10 : ℝ) ^ ((2 * (1 + γ)) * (n.factorial : ℝ)) ≤
          (10 : ℝ) ^ ((⌈2 * (1 + γ)⌉₊ * n.factorial : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
      rw [Real.rpow_natCast] at h3
      exact h1.trans (h2.le.trans h3)
    have hexp : ⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊ * n.factorial ≤ (n + 1).factorial := by
      have h1 : 1 ≤ n.factorial := Nat.factorial_pos n
      have h2 : ⌈C⌉₊ ≤ ⌈C⌉₊ * n.factorial := Nat.le_mul_of_pos_right _ h1
      have h3 : ⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊ * n.factorial ≤ (⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊) * n.factorial := by
        rw [add_mul]; exact Nat.add_le_add_right h2 _
      have h4 : (⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊) * n.factorial ≤ (n + 1) * n.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      exact (h3.trans h4).trans_eq (Nat.factorial_succ n).symm
    have hrhs_le : C * ((α.convergent n).den : ℝ) ^ (1 + γ) ≤ (10 : ℝ) ^ (n + 1).factorial := by
      calc C * ((α.convergent n).den : ℝ) ^ (1 + γ)
          ≤ (10 : ℝ) ^ ⌈C⌉₊ * (10 : ℝ) ^ (⌈2 * (1 + γ)⌉₊ * n.factorial) :=
            mul_le_mul hC_le hpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = (10 : ℝ) ^ (⌈C⌉₊ + ⌈2 * (1 + γ)⌉₊ * n.factorial) := by rw [← pow_add]
        _ ≤ (10 : ℝ) ^ (n + 1).factorial := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
    exact (hbound n).not_ge (hrhs_le.trans hqn1_ge)

end

end Papers.arxiv_1506_00144
