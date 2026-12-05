module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.PseudoMinorization
public import PaperLib.Probability.Kernel.WeakFeller
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_1503_04531.Defs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Doeblin Minorization, Uniform Ergodicity, and Strong Law for Feller-Equivalent Chains

This module formalizes the general Markov-chain ergodicity theory of `arXiv:1503.04531`,
Section 4 (`main.tex:1066-1446`): assumptions `A1)` and `A2)`, small sets, weak Feller
persistence under kernel powers (`IsAssumpA2.pow`), existence of positive small sets
(`minorSetExist`), propagation of minorization (`minorConst`), global minorization on compact
metric spaces (`minorCond`), uniform total-variation convergence and uniqueness of the stationary
law (`markov_chain_ergodic`, Theorem 6), and the Markov-chain strong law of large
numbers (`markovChain_strongLaw`, Theorem 8).

## Main declarations

- `Papers.arxiv_1503_04531.IsSmallSet`, `Papers.arxiv_1503_04531.IsAssumpA1`,
  `Papers.arxiv_1503_04531.IsAssumpA2`
- `Papers.arxiv_1503_04531.IsAssumpA2.isWeakFellerKernel`,
  `Papers.arxiv_1503_04531.IsWeakFellerKernel.comp`,
  `Papers.arxiv_1503_04531.IsWeakFellerKernel.pow`,
  `Papers.arxiv_1503_04531.IsWeakFellerKernel.isAssumpA2`,
  `Papers.arxiv_1503_04531.IsAssumpA2.pow`
- `Papers.arxiv_1503_04531.minorConst`,
  `Papers.arxiv_1503_04531.minorSetExist`,
  `Papers.arxiv_1503_04531.minorCond`,
  `Papers.arxiv_1503_04531.exists_isDoeblinMinorized_pow`
- `Papers.arxiv_1503_04531.markov_chain_ergodic`,
  `Papers.arxiv_1503_04531.markovChain_strongLaw`,
  `Papers.arxiv_1503_04531.markovChain_strongLaw_of_tendsto_tvDist`,
  `Papers.arxiv_1503_04531.markovChain_strongLaw_of_assump`

## Source correspondence

Corresponds to `main.tex`:
- Section 4.1 (`main.tex:1070-1094`): assumptions `A1)`, `A2)`, and Theorem 6.
- Section 4.2 (`main.tex:1198-1417`): small sets (Definition 7), Lemma 9, Lemma 10, Lemma 11, and
  proof of Theorem 6.
- Section 4.3 (`main.tex:1422-1445`): Theorem 8.

## Implementation notes

Instead of invoking the Lebesgue differentiation theorem on an arbitrary compact metric space as
sketched in `main.tex:1240-1244`, `minorSetExist` proves the two-step uniform density lower bound
directly by Fubini's theorem on `{(x, y) | p(x, y) > c}`.
-/

public section

open MeasureTheory Measure Set Filter Metric ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_1503_04531

noncomputable section

section SmallSetsAndAssumptions

/-- A set `C : Set X` is `(ν, n)`-small for transition kernel `P` if `n ≥ 1`, `ν ≠ 0`, and
`P^n(x, B) ≥ ν(B)` for all `x ∈ C` and measurable `B` (`main.tex:1198-1208`). -/
def IsSmallSet {X : Type*} [MeasurableSpace X] (P : Kernel X X) (C : Set X) (ν : Measure X)
    (n : ℕ) : Prop :=
  0 < n ∧ ν ≠ 0 ∧ ∀ x ∈ C, ∀ ⦃B : Set X⦄, MeasurableSet B → ν B ≤ (P ^ n) x B

/-- Definitional unfolding of `IsSmallSet`. -/
lemma isSmallSet_def {X : Type*} [MeasurableSpace X] (P : Kernel X X) (C : Set X) (ν : Measure X)
    (n : ℕ) :
    IsSmallSet P C ν n =
      (0 < n ∧ ν ≠ 0 ∧ ∀ x ∈ C, ∀ ⦃B : Set X⦄, MeasurableSet B → ν B ≤ (P ^ n) x B) := by
  rfl

/-- Characterization of `IsSmallSet`. -/
@[simp, grind =]
lemma isSmallSet_iff {X : Type*} [MeasurableSpace X] {P : Kernel X X} {C : Set X} {ν : Measure X}
    {n : ℕ} :
    IsSmallSet P C ν n ↔
      0 < n ∧ ν ≠ 0 ∧ ∀ x ∈ C, ∀ ⦃B : Set X⦄, MeasurableSet B → ν B ≤ (P ^ n) x B := by
  rfl

section SmallSetAPI

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {C C' : Set X} {ν : Measure X} {n : ℕ}

/-- Positive step count `0 < n` from `IsSmallSet P C ν n`. -/
lemma IsSmallSet.pos_step (h : IsSmallSet P C ν n) : 0 < n := h.1

/-- Nonzero minorizing measure `ν ≠ 0` from `IsSmallSet P C ν n`. -/
lemma IsSmallSet.measure_ne_zero (h : IsSmallSet P C ν n) : ν ≠ 0 := h.2.1

/-- Eventwise minorization bound `ν B ≤ (P ^ n) x B` on `C`. -/
lemma IsSmallSet.le_apply (h : IsSmallSet P C ν n) {x : X} (hx : x ∈ C) {B : Set X}
    (hB : MeasurableSet B) : ν B ≤ (P ^ n) x B :=
  h.2.2 x hx hB

/-- Monotonicity of `IsSmallSet` under shrinking the small set `C' ⊆ C`. -/
lemma IsSmallSet.mono_set (h : IsSmallSet P C ν n) (hC' : C' ⊆ C) : IsSmallSet P C' ν n :=
  ⟨h.pos_step, h.measure_ne_zero, fun _ hx _ hB ↦ h.le_apply (hC' hx) hB⟩

/-- Under `[IsFiniteKernel P]`, any small set with a nonempty carrier has finite minorizing
measure `ν`. -/
lemma IsSmallSet.isFiniteMeasure_of_nonempty [IsFiniteKernel P] (h : IsSmallSet P C ν n)
    (hC : C.Nonempty) : IsFiniteMeasure ν := by
  obtain ⟨x, hx⟩ := hC
  exact ⟨(h.le_apply hx MeasurableSet.univ).trans_lt (measure_lt_top ((P ^ n) x) Set.univ)⟩

/-- Bridge from `IsSmallSet` to `ProbabilityTheory.IsSmallSetDoeblinMinorized`. -/
lemma IsSmallSet.isSmallSetDoeblinMinorized (h : IsSmallSet P C ν n) [IsFiniteMeasure ν] :
    IsSmallSetDoeblinMinorized (P ^ n) C (ν.real Set.univ) ((ν Set.univ)⁻¹ • ν) := by
  have hνpos : 0 < ν Set.univ := Measure.measure_univ_pos.mpr h.measure_ne_zero
  have hνtop : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
  have hprob : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
    ⟨by simp [ENNReal.inv_mul_cancel hνpos.ne' hνtop]⟩
  refine isSmallSetDoeblinMinorized_iff.mpr ⟨measureReal_nonneg, hprob, fun x hx B hB ↦ ?_⟩
  rw [_root_.smul_apply, smul_eq_mul, measureReal_def, ENNReal.ofReal_toReal hνtop, ← mul_assoc,
    ENNReal.mul_inv_cancel hνpos.ne' hνtop, one_mul]
  exact h.le_apply hx hB

/-- Bridge from `IsSmallSet` on `Set.univ` to `ProbabilityTheory.IsDoeblinMinorized`. -/
lemma IsSmallSet.isDoeblinMinorized (h : IsSmallSet P Set.univ ν n) [IsFiniteMeasure ν] :
    IsDoeblinMinorized (P ^ n) (ν.real Set.univ) ((ν Set.univ)⁻¹ • ν) :=
  isSmallSetDoeblinMinorized_univ_iff.mp h.isSmallSetDoeblinMinorized

end SmallSetAPI

/-- Assumption `A1)` (`main.tex:1077-1081`): for `m ≥ 1`, `(P ^ m) x` has measurable transition
density `p x y ≥ 0` w.r.t. a nonzero finite open-positive measure `μ`, and is measure-equivalent
to `μ` for every `x`. -/
def IsAssumpA1 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (P : Kernel X X)
    (μ : Measure X) (m : ℕ) (p : X → X → ℝ) : Prop :=
  0 < m ∧ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ.IsOpenPosMeasure ∧
    Measurable (Function.uncurry p) ∧ (∀ x y, 0 ≤ p x y) ∧
    (∀ x, (P ^ m) x = μ.withDensity (fun y ↦ ENNReal.ofReal (p x y))) ∧
    (∀ x ⦃B : Set X⦄, MeasurableSet B → ((P ^ m) x B = 0 ↔ μ B = 0))

/-- Definitional unfolding of `IsAssumpA1`. -/
lemma isAssumpA1_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (P : Kernel X X)
    (μ : Measure X) (m : ℕ) (p : X → X → ℝ) :
    IsAssumpA1 P μ m p =
      (0 < m ∧ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ.IsOpenPosMeasure ∧
        Measurable (Function.uncurry p) ∧ (∀ x y, 0 ≤ p x y) ∧
        (∀ x, (P ^ m) x = μ.withDensity (fun y ↦ ENNReal.ofReal (p x y))) ∧
        (∀ x ⦃B : Set X⦄, MeasurableSet B → ((P ^ m) x B = 0 ↔ μ B = 0))) := by
  rfl

/-- Characterization of `IsAssumpA1`. -/
@[simp, grind =]
lemma isAssumpA1_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {P : Kernel X X}
    {μ : Measure X} {m : ℕ} {p : X → X → ℝ} :
    IsAssumpA1 P μ m p ↔
      0 < m ∧ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ.IsOpenPosMeasure ∧
        Measurable (Function.uncurry p) ∧ (∀ x y, 0 ≤ p x y) ∧
        (∀ x, (P ^ m) x = μ.withDensity (fun y ↦ ENNReal.ofReal (p x y))) ∧
        (∀ x ⦃B : Set X⦄, MeasurableSet B → ((P ^ m) x B = 0 ↔ μ B = 0)) := by
  rfl

section AssumpA1API

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {P : Kernel X X} {μ : Measure X} {m : ℕ} {p : X → X → ℝ}

/-- Positive step horizon `0 < m` from `IsAssumpA1`. -/
lemma IsAssumpA1.pos_step (h : IsAssumpA1 P μ m p) : 0 < m := h.1

/-- Finiteness of the reference measure `μ` from `IsAssumpA1`. -/
lemma IsAssumpA1.isFiniteMeasure (h : IsAssumpA1 P μ m p) : IsFiniteMeasure μ := h.2.1

/-- Non-zeroness `μ ≠ 0` from `IsAssumpA1`. -/
lemma IsAssumpA1.measure_ne_zero (h : IsAssumpA1 P μ m p) : μ ≠ 0 := h.2.2.1

/-- Open-positivity of `μ` from `IsAssumpA1`. -/
lemma IsAssumpA1.openPos (h : IsAssumpA1 P μ m p) : μ.IsOpenPosMeasure := h.2.2.2.1

/-- Joint measurability of `Function.uncurry p` from `IsAssumpA1`. -/
lemma IsAssumpA1.measurable_density (h : IsAssumpA1 P μ m p) :
    Measurable (Function.uncurry p) := h.2.2.2.2.1

/-- Pointwise nonnegativity of `p x y` from `IsAssumpA1`. -/
lemma IsAssumpA1.density_nonneg (h : IsAssumpA1 P μ m p) (x y : X) :
    0 ≤ p x y := h.2.2.2.2.2.1 x y

/-- Density representation `(P ^ m) x = μ.withDensity (fun y ↦ ENNReal.ofReal (p x y))` from
`IsAssumpA1`. -/
lemma IsAssumpA1.density_eq (h : IsAssumpA1 P μ m p) (x : X) :
    (P ^ m) x = μ.withDensity (fun y ↦ ENNReal.ofReal (p x y)) := h.2.2.2.2.2.2.1 x

/-- Measure equivalence `(P ^ m) x B = 0 ↔ μ B = 0` from `IsAssumpA1`. -/
lemma IsAssumpA1.equiv_measure (h : IsAssumpA1 P μ m p) (x : X) {B : Set X}
    (hB : MeasurableSet B) : (P ^ m) x B = 0 ↔ μ B = 0 :=
  h.2.2.2.2.2.2.2 x hB

/-- Under `IsAssumpA1`, the ambient space `X` is nonempty (since `μ ≠ 0`). -/
lemma IsAssumpA1.nonempty (h : IsAssumpA1 P μ m p) : Nonempty X := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  exact h.measure_ne_zero (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s])

/-- Under `IsAssumpA1`, the transition density `p x y` is `(μ.prod μ)`-a.e. strictly positive
(`main.tex:1220-1221`). -/
lemma ae_pos_density_of_isAssumpA1 (h : IsAssumpA1 P μ m p) :
    ∀ᵐ q ∂(μ.prod μ), 0 < p q.1 q.2 := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  let E : Set (X × X) := {q | p q.1 q.2 ≤ 0}
  have hE : MeasurableSet E := measurableSet_le h.measurable_density measurable_const
  have hzero : (μ.prod μ) E = 0 := by
    rw [Measure.prod_apply hE]
    refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun x ↦ ?_)
    · exact (measurable_measure_prodMk_left hE).aemeasurable
    · let Bx : Set X := Prod.mk x ⁻¹' E
      have hBx : MeasurableSet Bx := hE.preimage measurable_prodMk_left
      refine (h.equiv_measure x hBx).mp ?_
      rw [h.density_eq x, withDensity_apply _ hBx]
      refine setLIntegral_eq_zero hBx fun y hy ↦ ?_
      exact ENNReal.ofReal_of_nonpos hy
  rw [ae_iff]
  convert hzero using 2
  ext q
  simp [E]

end AssumpA1API

/-- Assumption `A2)` (`main.tex:1083`): for every open `O ⊆ X`, `x ↦ P x O` is lower
semicontinuous. -/
def IsAssumpA2 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (P : Kernel X X) : Prop :=
  ∀ O : Set X, IsOpen O → LowerSemicontinuous (fun x : X ↦ P x O)

/-- Definitional unfolding of `IsAssumpA2`. -/
lemma isAssumpA2_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (P : Kernel X X) :
    IsAssumpA2 P = ∀ O : Set X, IsOpen O → LowerSemicontinuous (fun x : X ↦ P x O) := by rfl

/-- Characterization of `IsAssumpA2`. -/
@[simp, grind =]
lemma isAssumpA2_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {P : Kernel X X} :
    IsAssumpA2 P ↔ ∀ O : Set X, IsOpen O → LowerSemicontinuous (fun x : X ↦ P x O) := by rfl

end SmallSetsAndAssumptions

section WeakFellerAndPowers

private lemma lowerSemicontinuous_toReal_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (hf : ∀ x, f x ≠ ∞) :
    LowerSemicontinuous (fun x ↦ (f x).toReal) ↔ LowerSemicontinuous f := by
  refine ⟨fun h x z hz ↦ ?_, fun h x y hy ↦ ?_⟩
  · have hz_top : z ≠ ∞ := (hz.trans_le le_top).ne
    have hz_real : z.toReal < (f x).toReal := ENNReal.toReal_strict_mono (hf x) hz
    filter_upwards [h x z.toReal hz_real] with x' hx'
    have hx_pos : 0 < (f x').toReal := ENNReal.toReal_nonneg.trans_lt hx'
    calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz_top).symm
      _ < ENNReal.ofReal (f x').toReal := (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hx'
      _ = f x' := ENNReal.ofReal_toReal (hf x')
  · by_cases hy0 : y < 0
    · exact Eventually.of_forall fun x' ↦ hy0.trans_le ENNReal.toReal_nonneg
    · have hy_nonneg : 0 ≤ y := not_lt.mp hy0
      have hx_pos : 0 < (f x).toReal := hy_nonneg.trans_lt hy
      have hy_lt : ENNReal.ofReal y < f x := by
        rwa [← ENNReal.ofReal_toReal (hf x), ENNReal.ofReal_lt_ofReal_iff hx_pos]
      filter_upwards [h x (ENNReal.ofReal y) hy_lt] with x' hx'
      have hx_tr : (ENNReal.ofReal y).toReal < (f x').toReal :=
        ENNReal.toReal_strict_mono (hf x') hx'
      rwa [ENNReal.toReal_ofReal hy_nonneg] at hx_tr

/-- Under `IsAssumpA2` and `[IsFiniteKernel P]`, `x ↦ (P x).real O` is lower semicontinuous for
every open set `O`. -/
lemma IsAssumpA2.lowerSemicontinuous_real {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {P : Kernel X X} [IsFiniteKernel P] (hP : IsAssumpA2 P) {O : Set X} (hO : IsOpen O) :
    LowerSemicontinuous (fun x : X ↦ (P x).real O) := by
  simp_rw [measureReal_def]
  exact (lowerSemicontinuous_toReal_iff fun x ↦ measure_ne_top (P x) O).mpr (hP O hO)

private lemma stepApprox_bounds {a : ℝ} {N M : ℕ} (hN : 0 < N) (ha0 : 0 ≤ a) (haM : a < M) :
    a - 1 / (N : ℝ) ≤
      (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range (N * M), (if ((k : ℝ) + 1) / N < a then (1 : ℝ) else 0) ∧
    (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range (N * M), (if ((k : ℝ) + 1) / N < a then (1 : ℝ) else 0) ≤
      a := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℕ := ⌈(N : ℝ) * a⌉₊
  have hc_le : c ≤ N * M := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_left haM.le hNpos.le
  have hsum :
      ∑ k ∈ Finset.range (N * M), (if ((k : ℝ) + 1) / N < a then (1 : ℝ) else 0) =
        ((c - 1 : ℕ) : ℝ) := by
    have hfilt :
        Finset.filter (fun k : ℕ ↦ ((k : ℝ) + 1) / N < a) (Finset.range (N * M)) =
          Finset.range (c - 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hk⟩
        have hk' : ((k + 1 : ℕ) : ℝ) < (N : ℝ) * a := by
          push_cast; rwa [div_lt_iff₀ hNpos, mul_comm] at hk
        have hlt : k + 1 < c := Nat.lt_ceil.mpr hk'
        omega
      · intro hk
        have h1 : k + 1 < c := by omega
        have hk' : ((k + 1 : ℕ) : ℝ) < (N : ℝ) * a := Nat.lt_ceil.mp h1
        refine ⟨by omega, ?_⟩
        rw [div_lt_iff₀ hNpos, mul_comm]
        exact_mod_cast hk'
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp [c]
  · have hc_pos : 0 < c := Nat.ceil_pos.mpr (mul_pos hNpos ha_pos)
    have hc_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hc_cast]
    have h1 : (N : ℝ) * a ≤ c := Nat.le_ceil ((N : ℝ) * a)
    have h2 : (c : ℝ) < (N : ℝ) * a + 1 := Nat.ceil_lt_add_one (mul_pos hNpos ha_pos).le
    constructor
    · rw [sub_le_iff_le_add]
      have hrw : (1 / (N : ℝ)) * ((c : ℝ) - 1) + 1 / (N : ℝ) = (c : ℝ) / N := by
        field_simp [hNpos.ne']
        ring
      rw [hrw, le_div_iff₀ hNpos, mul_comm]
      exact h1
    · rw [one_div_mul_eq_div, div_le_iff₀ hNpos, mul_comm]
      linarith

private lemma lowerSemicontinuous_integral_of_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P]
    (hP : IsAssumpA2 P) (g : X →ᵇ ℝ) (hg : ∀ y, 0 ≤ g y) :
    LowerSemicontinuous (fun x : X ↦ ∫ y, g y ∂(P x)) := by
  intro x₀ r hr
  have hε : 0 < (∫ y, g y ∂(P x₀) - r) / 2 := half_pos (sub_pos.mpr hr)
  obtain ⟨N, hN_pos, hN_lt⟩ :
      ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < (∫ y, g y ∂(P x₀) - r) / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n + 1, Nat.succ_pos n, by simpa [Nat.cast_add, Nat.cast_one] using hn⟩
  let M : ℕ := ⌈‖g‖⌉₊ + 1
  have hgM : ∀ y, g y < M := fun y ↦ by
    have h1 : g y ≤ ‖g y‖ := Real.le_norm_self (g y)
    have h2 : ‖g y‖ ≤ ‖g‖ := g.norm_coe_le_norm y
    have h3 : ‖g‖ ≤ ⌈‖g‖⌉₊ := Nat.le_ceil ‖g‖
    have h4 : (⌈‖g‖⌉₊ : ℝ) < (M : ℝ) := by simp [M]
    linarith
  let O : ℕ → Set X := fun k ↦ g ⁻¹' Ioi (((k : ℝ) + 1) / N)
  have hO_open : ∀ k, IsOpen (O k) := fun k ↦ isOpen_Ioi.preimage g.continuous
  let sN : X → ℝ := fun y ↦
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N * M), ((O k).indicator (fun _ ↦ (1 : ℝ)) y)
  have hsN_meas : Measurable sN := by
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    exact measurable_const.indicator (hO_open k).measurableSet
  have hsN_bounds : ∀ y, g y - 1 / (N : ℝ) ≤ sN y ∧ sN y ≤ g y := fun y ↦ by
    have hst := stepApprox_bounds hN_pos (hg y) (hgM y)
    have heq : sN y = (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range (N * M), (if ((k : ℝ) + 1) / N < g y then (1 : ℝ) else 0) := by
      dsimp only [sN]
      congr 1
    rwa [heq]
  have hsN_int : ∀ x, Integrable sN (P x) := fun x ↦ by
    refine Integrable.mono' (g.integrable (P x)) hsN_meas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y ↦ ?_
    have h0 : 0 ≤ sN y := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (hsN_bounds y).2
  have hsN_eq : ∀ x, ∫ y, sN y ∂(P x) =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N * M), ((P x).real (O k)) := fun x ↦ by
    simp only [sN, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator
      (hO_open k).measurableSet]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (hO_open k).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have hsN_lsc : LowerSemicontinuous (fun x ↦ ∫ y, sN y ∂(P x)) := by
    simp_rw [hsN_eq]
    refine Continuous.comp_lowerSemicontinuous (continuous_const_mul _) ?_
      (fun a b hab ↦ mul_le_mul_of_nonneg_left hab (by positivity))
    exact lowerSemicontinuous_sum fun k _ ↦ hP.lowerSemicontinuous_real (hO_open k)
  have hr_lt : r < ∫ y, sN y ∂(P x₀) := by
    have hle : ∫ y, g y ∂(P x₀) - 1 / (N : ℝ) ≤ ∫ y, sN y ∂(P x₀) := by
      have hsub : ∫ y, (g y - 1 / (N : ℝ)) ∂(P x₀) = ∫ y, g y ∂(P x₀) - 1 / (N : ℝ) := by
        rw [integral_sub (g.integrable (P x₀)) (integrable_const _), integral_const]
        simp
      rw [← hsub]
      exact integral_mono ((g.integrable (P x₀)).sub (integrable_const _)) (hsN_int x₀)
        fun y ↦ (hsN_bounds y).1
    linarith
  filter_upwards [hsN_lsc x₀ r hr_lt] with x hx
  exact hx.trans_le (integral_mono (hsN_int x) (g.integrable (P x)) fun y ↦ (hsN_bounds y).2)

/-- Assumption `A2)` on a Markov kernel on an `OpensMeasurableSpace` implies the weak Feller
property. -/
lemma IsAssumpA2.isWeakFellerKernel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] (hP : IsAssumpA2 P) :
    IsWeakFellerKernel P := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  rw [continuous_iff_lower_upperSemicontinuous]
  let c : ℝ := ‖f‖
  have hsub_cont : Continuous (fun t : ℝ ↦ t - c) := continuous_id.sub continuous_const
  have hf_lsc : LowerSemicontinuous (fun x ↦ ∫ y, f y ∂(P x)) := by
    have hlsc_pos : LowerSemicontinuous (fun x ↦ ∫ y, (f + .const X c) y ∂(P x)) :=
      lowerSemicontinuous_integral_of_nonneg hP (f + .const X c) fun y ↦ by
        exact f.add_norm_nonneg y
    have heq : (fun x ↦ ∫ y, (f + .const X c) y ∂(P x)) =
        fun x ↦ (∫ y, f y ∂(P x)) + c := by
      ext x
      rw [f.integral_add_const c, probReal_univ, smul_eq_mul, one_mul]
    rw [heq] at hlsc_pos
    have hcomp := hsub_cont.comp_lowerSemicontinuous hlsc_pos fun a b hab ↦ sub_le_sub_right hab c
    simpa only [Function.comp_def, add_sub_cancel_right] using hcomp
  have hneg_lsc : LowerSemicontinuous (fun x ↦ -(∫ y, f y ∂(P x))) := by
    have hlsc_neg : LowerSemicontinuous (fun x ↦ ∫ y, (-f + .const X c) y ∂(P x)) :=
      lowerSemicontinuous_integral_of_nonneg hP (-f + .const X c) fun y ↦ by
        have hnn := (-f).add_norm_nonneg y
        rw [norm_neg] at hnn
        exact hnn
    have heq : (fun x ↦ ∫ y, (-f + .const X c) y ∂(P x)) =
        fun x ↦ -(∫ y, f y ∂(P x)) + c := by
      ext x
      rw [(-f).integral_add_const c, probReal_univ, smul_eq_mul, one_mul]
      have hneg : ∫ y, (-f) y ∂(P x) = -∫ y, f y ∂(P x) := by
        change ∫ y, -(f y) ∂(P x) = -∫ y, f y ∂(P x)
        exact integral_neg _
      rw [hneg]
    rw [heq] at hlsc_neg
    have hcomp := hsub_cont.comp_lowerSemicontinuous hlsc_neg fun a b hab ↦ sub_le_sub_right hab c
    simpa only [Function.comp_def, add_sub_cancel_right] using hcomp
  exact ⟨hf_lsc, lowerSemiContinuous_neg_iff.mp hneg_lsc⟩

/-- Weak Feller kernels are closed under kernel composition `η ∘ₖ κ`. -/
lemma IsWeakFellerKernel.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {η : Kernel Y Z} {κ : Kernel X Y}
    (hη : IsWeakFellerKernel η) (hκ : IsWeakFellerKernel κ) :
    IsWeakFellerKernel (η ∘ₖ κ) := by
  have : IsFiniteKernel η := hη.isFiniteKernel
  have : IsFiniteKernel κ := hκ.isFiniteKernel
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  obtain ⟨C, hC, hηC⟩ := IsFiniteKernel.exists_univ_le (κ := η)
  let gFun : Y → ℝ := fun y ↦ ∫ z, f z ∂(η y)
  have hg_cont : Continuous gFun := hη.continuous_integral f
  let g : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gFun hg_cont
    (C.toReal * ‖f‖) fun y ↦ by
      calc ‖gFun y‖ ≤ (η y).real Set.univ * ‖f‖ := f.norm_integral_le_mul_norm (η y)
        _ ≤ C.toReal * ‖f‖ := by
            gcongr
            exact ENNReal.toReal_mono hC.ne (hηC y)
  have heq : (fun x ↦ ∫ z, f z ∂((η ∘ₖ κ) x)) = fun x ↦ ∫ y, g y ∂(κ x) := by
    ext x
    exact Kernel.integral_comp (f.integrable ((η ∘ₖ κ) x))
  rw [heq]
  exact hκ.continuous_integral g

/-- Every power `P ^ n` (`n : ℕ`) of a weak Feller kernel is weak Feller. -/
lemma IsWeakFellerKernel.pow {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Kernel X X} (hP : IsWeakFellerKernel P) (n : ℕ) :
    IsWeakFellerKernel (P ^ n) := by
  induction n with
  | zero =>
    have : IsFiniteKernel (P ^ 0) := by rw [pow_zero, Kernel.one_def]; infer_instance
    rw [isWeakFellerKernel_iff_forall_continuous]
    intro f
    have heq : (fun x : X ↦ ∫ y, f y ∂((P ^ 0) x)) = fun x ↦ f x := by
      ext x
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        integral_dirac' (f : X → ℝ) x f.continuous.measurable.stronglyMeasurable]
    rw [heq]
    exact f.continuous
  | succ n ih =>
    rw [Kernel.pow_add P n 1, pow_one]
    exact IsWeakFellerKernel.comp ih hP

/-- On a metric space with `OpensMeasurableSpace`, every weak Feller kernel satisfies
`IsAssumpA2`. -/
lemma IsWeakFellerKernel.isAssumpA2 {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Q : Kernel X X} (hQ : IsWeakFellerKernel Q) :
    IsAssumpA2 Q := by
  have : IsFiniteKernel Q := hQ.isFiniteKernel
  intro O hO
  by_cases hOu : O = Set.univ
  · subst hOu
    have hlsc_real : LowerSemicontinuous (fun x : X ↦ (Q x).real Set.univ) := by
      have heq : (fun x : X ↦ (Q x).real Set.univ) =
          fun x ↦ ∫ y, (BoundedContinuousFunction.const X (1 : ℝ)) y ∂(Q x) := by
        ext x
        simp
      rw [heq]
      exact (hQ.continuous_integral _).lowerSemicontinuous
    exact (lowerSemicontinuous_toReal_iff fun x ↦ measure_ne_top (Q x) Set.univ).mp
      (by simpa only [measureReal_def] using hlsc_real)
  · have hOc : Oᶜ.Nonempty := Set.nonempty_compl.mpr hOu
    let G : ℕ → (X →ᵇ ℝ) := fun k ↦
      { toFun := fun y ↦ min 1 (((k : ℝ) + 1) * Metric.infDist y Oᶜ)
        continuous_toFun :=
          continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Oᶜ))
        map_bounded' := ⟨1, fun y₁ y₂ ↦ by
          rw [Real.dist_eq]
          have h0 : ∀ z, (0 : ℝ) ≤ min 1 (((k : ℝ) + 1) * Metric.infDist z Oᶜ) := fun z ↦
            le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
          have h1 : ∀ z, min 1 (((k : ℝ) + 1) * Metric.infDist z Oᶜ) ≤ 1 :=
            fun z ↦ min_le_left _ _
          exact abs_sub_le_iff.mpr ⟨by linarith [h1 y₁, h0 y₂], by linarith [h1 y₂, h0 y₁]⟩⟩ }
    have hG_nonneg : ∀ k y, 0 ≤ G k y := fun k y ↦
      le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have hG_mono : Monotone fun k y ↦ ENNReal.ofReal (G k y) := fun k m hkm y ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      change min 1 (((k : ℝ) + 1) * Metric.infDist y Oᶜ) ≤
        min 1 (((m : ℝ) + 1) * Metric.infDist y Oᶜ)
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by gcongr) Metric.infDist_nonneg)
    have hG_sup : (fun y ↦ ⨆ k : ℕ, ENNReal.ofReal (G k y)) = O.indicator (1 : X → ℝ≥0∞) := by
      ext y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, Pi.one_apply]
        have hyc : y ∉ closure Oᶜ := by
          rw [hO.isClosed_compl.closure_eq]
          exact notMem_compl_iff.mpr hy
        have hpos : 0 < Metric.infDist y Oᶜ :=
          (Metric.infDist_pos_iff_notMem_closure hOc).mp hyc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have h1 : 1 ≤ ((k : ℝ) + 1) * Metric.infDist y Oᶜ := by
          have hk' : (1 : ℝ) / ((k : ℝ) + 1) < Metric.infDist y Oᶜ := by
            simpa [Nat.cast_add, Nat.cast_one] using hk
          have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          exact (div_lt_iff₀' hpos_k).mp hk' |>.le
        refine le_antisymm (iSup_le fun j ↦ ?_) ?_
        · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one
        · refine le_iSup_of_le k ?_
          have hGk : G k y = 1 := min_eq_left h1
          simp [hGk]
      · have hyc : y ∈ Oᶜ := hy
        have h0 : Metric.infDist y Oᶜ = 0 := Metric.infDist_zero_of_mem hyc
        rw [indicator_of_notMem hy]
        refine ENNReal.iSup_eq_zero.mpr fun k ↦ ?_
        have hGk : G k y = 0 := by
          change min 1 (((k : ℝ) + 1) * Metric.infDist y Oᶜ) = 0
          simp [h0]
        simp [hGk]
    have hQ_eq : ∀ x : X, Q x O = ⨆ k : ℕ, ENNReal.ofReal (∫ y, G k y ∂(Q x)) := fun x ↦ by
      have hint : Q x O = ∫⁻ y, O.indicator (1 : X → ℝ≥0∞) y ∂(Q x) :=
        (lintegral_indicator_one hO.measurableSet).symm
      rw [hint, ← hG_sup, lintegral_iSup (fun k ↦ (G k).continuous.measurable.ennreal_ofReal)
        hG_mono]
      refine iSup_congr fun k ↦ ?_
      exact (ofReal_integral_eq_lintegral_ofReal ((G k).integrable (Q x))
        (Eventually.of_forall (hG_nonneg k))).symm
    simp_rw [hQ_eq]
    refine lowerSemicontinuous_iSup fun k ↦ ?_
    exact (ENNReal.continuous_ofReal.comp (hQ.continuous_integral (G k))).lowerSemicontinuous

/-- On a metric space with `OpensMeasurableSpace`, `IsAssumpA2` propagates to all powers
`P ^ n`. -/
lemma IsAssumpA2.pow {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] (hP : IsAssumpA2 P) (n : ℕ) :
    IsAssumpA2 (P ^ n) :=
  IsWeakFellerKernel.isAssumpA2 (IsWeakFellerKernel.pow hP.isWeakFellerKernel n)

end WeakFellerAndPowers

section MinorizationLemmas

/-- Lemma 10 (`main.tex:1303-1316`): if `C` is `(ν, n₁)`-small and
`(P ^ n) x C ≥ δ > 0` on `D`, then `D` is `(δ • ν, n + n₁)`-small. -/
lemma minorConst {X : Type*} [MeasurableSpace X] {P : Kernel X X}
    {C D : Set X} {ν : Measure X} {n n₁ : ℕ} {δ : ℝ}
    (hsmall : IsSmallSet P C ν n₁) (hn : 0 < n) (hδ : 0 < δ)
    (hbound : ∀ x ∈ D, ENNReal.ofReal δ ≤ (P ^ n) x C) :
    IsSmallSet P D (ENNReal.ofReal δ • ν) (n + n₁) := by
  refine ⟨Nat.add_pos_left hn n₁, ?_, fun x hx B hB ↦ ?_⟩
  · intro h0
    have hν0 : ν = 0 := Measure.ext fun B hB ↦ by
      have hB0 : (ENNReal.ofReal δ • ν) B = 0 := by rw [h0]; rfl
      rw [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at hB0
      exact hB0.resolve_left (ENNReal.ofReal_pos.mpr hδ).ne'
    exact hsmall.measure_ne_zero hν0
  · calc (ENNReal.ofReal δ • ν) B = ENNReal.ofReal δ * ν B := rfl
      _ ≤ (P ^ n) x C * ν B := mul_le_mul_left (hbound x hx) _
      _ = ∫⁻ _ in C, ν B ∂((P ^ n) x) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in C, (P ^ n₁) y B ∂((P ^ n) x) :=
          setLIntegral_mono ((P ^ n₁).measurable_coe hB) fun y hy ↦ hsmall.le_apply hy hB
      _ ≤ ∫⁻ y, (P ^ n₁) y B ∂((P ^ n) x) := setLIntegral_le_lintegral _ _
      _ = ((P ^ n₁) ∘ₖ (P ^ n)) x B := (Kernel.comp_apply' _ _ _ hB).symm
      _ = (P ^ (n + n₁)) x B := by rw [← Kernel.pow_add P n₁ n, Nat.add_comm n₁ n]

private lemma minorSetExist_two_step {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {P : Kernel X X} {μ : Measure X} {m : ℕ} {p : X → X → ℝ} (hA1 : IsAssumpA1 P μ m p) :
    ∃ (B₁ B₂ : Set X) (ν₁ : Measure X),
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ 0 < μ B₁ ∧ 0 < μ B₂ ∧
        IsSmallSet P B₁ ν₁ (2 * m) ∧
        ∀ C ⊆ B₂, MeasurableSet C → 0 < μ C → 0 < ν₁ C := by
  have : IsFiniteMeasure μ := hA1.isFiniteMeasure
  let M : ℝ := μ.real Set.univ
  have hM_pos : 0 < M :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hA1.measure_ne_zero).ne'
      (measure_ne_top μ Set.univ)
  let Aseq : ℕ → Set (X × X) := fun k ↦ {q | 1 / ((k : ℝ) + 1) < p q.1 q.2}
  have hAseq_meas : ∀ k, MeasurableSet (Aseq k) := fun k ↦
    measurableSet_lt measurable_const hA1.measurable_density
  have hAseq_mono : Monotone Aseq := fun k l hkl q hq ↦ by
    have hle : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact hle.trans_lt hq
  have hAseq_union : (⋃ k, Aseq k) = {q | 0 < p q.1 q.2} := by
    ext q
    simp only [mem_iUnion, mem_ofPred_eq, Aseq]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk, fun hq ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hq
    exact ⟨k, by simpa [Nat.cast_add, Nat.cast_one] using hk⟩
  have hpos_full : (μ.prod μ) {q | 0 < p q.1 q.2} = μ Set.univ * μ Set.univ := by
    have hpos_meas : MeasurableSet {q : X × X | 0 < p q.1 q.2} :=
      measurableSet_lt measurable_const hA1.measurable_density
    have hcompl : (μ.prod μ) {q | 0 < p q.1 q.2}ᶜ = 0 := by
      simpa only [compl_ofPred, not_lt] using ae_iff.mp (ae_pos_density_of_isAssumpA1 hA1)
    rw [← Measure.prod_prod Set.univ Set.univ, univ_prod_univ,
      ← measure_add_measure_compl hpos_meas, hcompl, add_zero]
  have htend_prod : Tendsto (fun k ↦ (μ.prod μ).real (Aseq k)) atTop (𝓝 (M * M)) := by
    have ht1 : Tendsto (fun k ↦ (μ.prod μ) (Aseq k)) atTop
        (𝓝 (μ Set.univ * μ Set.univ)) := by
      rw [← hpos_full, ← hAseq_union]
      exact tendsto_measure_iUnion_atTop hAseq_mono
    have ht2 := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (measure_ne_top μ Set.univ)
      (measure_ne_top μ Set.univ))).comp ht1
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_mul, M] using ht2
  have h34 : (3 / 4 : ℝ) * (M * M) < M * M := by nlinarith [mul_pos hM_pos hM_pos]
  obtain ⟨k₀, hk₀⟩ := ((tendsto_order.1 htend_prod).1 _ h34).exists
  let c : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let A : Set (X × X) := Aseq k₀
  have hA_meas : MeasurableSet A := hAseq_meas k₀
  let AL : X → Set X := fun x ↦ Prod.mk x ⁻¹' A
  let AR : X → Set X := fun z ↦ (fun y ↦ (y, z)) ⁻¹' A
  have hAL_meas : ∀ x, MeasurableSet (AL x) := fun x ↦ hA_meas.preimage measurable_prodMk_left
  have hAR_meas : ∀ z, MeasurableSet (AR z) := fun z ↦
    hA_meas.preimage (measurable_id.prodMk measurable_const)
  let B₁ : Set X := {x | (3 / 4 : ℝ) * M < μ.real (AL x)}
  let B₂ : Set X := {z | (3 / 4 : ℝ) * M < μ.real (AR z)}
  have hB₁_fn : Measurable fun x ↦ μ.real (AL x) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hA_meas)
  have hB₂_fn : Measurable fun z ↦ μ.real (AR z) := by
    have heq : (fun z ↦ μ.real (AR z)) = fun z ↦ (μ (Prod.mk z ⁻¹' (Prod.swap ⁻¹' A))).toReal :=
      rfl
    rw [heq]
    exact ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (hA_meas.preimage measurable_swap))
  have hB₁_meas : MeasurableSet B₁ := measurableSet_lt measurable_const hB₁_fn
  have hB₂_meas : MeasurableSet B₂ := measurableSet_lt measurable_const hB₂_fn
  have hB₁_pos : 0 < μ B₁ := by
    by_contra h0
    have h0' : μ B₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hae_real : ∀ᵐ x ∂μ, μ.real (AL x) ≤ (3 / 4 : ℝ) * M := by
      rw [ae_iff]
      convert h0' using 2
      ext x
      simp [B₁]
    have hae : ∀ᵐ x ∂μ, μ (AL x) ≤ ENNReal.ofReal ((3 / 4 : ℝ) * M) := by
      filter_upwards [hae_real] with x hx
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hx
    have hle : (μ.prod μ) A ≤ ENNReal.ofReal ((3 / 4 : ℝ) * M) * μ Set.univ := by
      rw [Measure.prod_apply hA_meas]
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const])
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at hreal
    change (μ.prod μ).real A ≤ (3 / 4 : ℝ) * M * M at hreal
    linarith
  have hB₂_pos : 0 < μ B₂ := by
    by_contra h0
    have h0' : μ B₂ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hae_real : ∀ᵐ z ∂μ, μ.real (AR z) ≤ (3 / 4 : ℝ) * M := by
      rw [ae_iff]
      convert h0' using 2
      ext z
      simp [B₂]
    have hae : ∀ᵐ z ∂μ, μ (AR z) ≤ ENNReal.ofReal ((3 / 4 : ℝ) * M) := by
      filter_upwards [hae_real] with z hz
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hz
    have hle : (μ.prod μ) A ≤ ENNReal.ofReal ((3 / 4 : ℝ) * M) * μ Set.univ := by
      rw [Measure.prod_apply_symm hA_meas]
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const])
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at hreal
    change (μ.prod μ).real A ≤ (3 / 4 : ℝ) * M * M at hreal
    linarith
  let δ₁ : ℝ := c * c * ((1 / 2 : ℝ) * M)
  have hδ₁_pos : 0 < δ₁ := by positivity
  let ν₁ : Measure X := ENNReal.ofReal δ₁ • μ.restrict B₂
  have hν₁_ne : ν₁ ≠ 0 := by
    intro h0
    have hval : ν₁ B₂ = 0 := by rw [h0]; rfl
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_self, mul_eq_zero] at hval
    exact hB₂_pos.ne' (hval.resolve_left (ENNReal.ofReal_pos.mpr hδ₁_pos).ne')
  have hB₁_small : IsSmallSet P B₁ ν₁ (2 * m) := by
    refine ⟨Nat.mul_pos (by decide) hA1.pos_step, hν₁_ne, fun x hx B hB ↦ ?_⟩
    have hp_meas : Measurable (fun y ↦ ENNReal.ofReal (p x y)) :=
      (hA1.measurable_density.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hbind_meas : Measurable (fun q : X × X ↦
        B.indicator (fun z ↦ ENNReal.ofReal (p q.1 z)) q.2) := by
      have heq : (fun q : X × X ↦ B.indicator (fun z ↦ ENNReal.ofReal (p q.1 z)) q.2) =
          (Prod.snd ⁻¹' B).indicator (fun q ↦ ENNReal.ofReal (p q.1 q.2)) := by
        ext ⟨y, z⟩; by_cases hz : z ∈ B <;> simp [hz]
      rw [heq]
      exact hA1.measurable_density.ennreal_ofReal.indicator (measurable_snd hB)
    have hprod_meas : Measurable (fun q : X × X ↦
        ENNReal.ofReal (p x q.1) * B.indicator (fun z ↦ ENNReal.ofReal (p q.1 z)) q.2) :=
      (hp_meas.comp measurable_fst).mul hbind_meas
    have hstep : (P ^ (2 * m)) x B =
        ∫⁻ z, ∫⁻ y, ENNReal.ofReal (p x y) *
          B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ ∂μ := by
      rw [show 2 * m = m + m by omega, Kernel.pow_add P m m, Kernel.comp_apply' _ _ _ hB,
        hA1.density_eq x, lintegral_withDensity_eq_lintegral_mul μ hp_meas
          ((P ^ m).measurable_coe hB)]
      have heq1 : ∀ y, ENNReal.ofReal (p x y) * (P ^ m) y B =
          ∫⁻ z, ENNReal.ofReal (p x y) *
            B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ := by
        intro y
        have hpy : (P ^ m) y B = ∫⁻ z, B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ := by
          rw [hA1.density_eq y, withDensity_apply _ hB, lintegral_indicator hB]
        rw [hpy, lintegral_const_mul]
        exact (hA1.measurable_density.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
          |>.indicator hB
      simp only [Pi.mul_apply]
      rw [lintegral_congr heq1]
      exact lintegral_lintegral_swap hprod_meas.aemeasurable
    rw [hstep]
    have hinner : ∀ z ∈ B ∩ B₂, ENNReal.ofReal δ₁ ≤
        ∫⁻ y, ENNReal.ofReal (p x y) * B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ := by
      intro z ⟨hzB, hzB₂⟩
      let I : Set X := AL x ∩ AR z
      have hI_meas : MeasurableSet I := (hAL_meas x).inter (hAR_meas z)
      have hI_lb : ENNReal.ofReal ((1 / 2 : ℝ) * M) ≤ μ I := by
        have hU : μ.real (AL x ∪ AR z) ≤ M := measureReal_mono (subset_univ _)
        have hadd := measureReal_union_add_inter (μ := μ) (s := AL x) (t := AR z) (hAR_meas z)
        have hI_real : (1 / 2 : ℝ) * M ≤ μ.real I := by
          have hx' : (3 / 4 : ℝ) * M < μ.real (AL x) := hx
          have hz' : (3 / 4 : ℝ) * M < μ.real (AR z) := hzB₂
          linarith
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hI_real
      calc ENNReal.ofReal δ₁ = ENNReal.ofReal (c * c) * ENNReal.ofReal ((1 / 2 : ℝ) * M) := by
            simp only [δ₁]
            rw [ENNReal.ofReal_mul (mul_nonneg hc_pos.le hc_pos.le)]
        _ ≤ ENNReal.ofReal (c * c) * μ I := mul_le_mul_right hI_lb _
        _ = ∫⁻ _ in I, ENNReal.ofReal (c * c) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in I, ENNReal.ofReal (p x y) *
              B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ := by
            refine setLIntegral_mono (hprod_meas.comp (measurable_id.prodMk measurable_const))
              fun y ⟨hyL, hyR⟩ ↦ ?_
            rw [indicator_of_mem hzB, ENNReal.ofReal_mul hc_pos.le]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt hyL))
              (ENNReal.ofReal_le_ofReal (le_of_lt hyR))
        _ ≤ ∫⁻ y, ENNReal.ofReal (p x y) *
              B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ :=
            setLIntegral_le_lintegral _ _
    calc ν₁ B = ENNReal.ofReal δ₁ * μ (B ∩ B₂) := by
          simp [ν₁, Measure.restrict_apply hB]
      _ = ∫⁻ _ in B ∩ B₂, ENNReal.ofReal δ₁ ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in B ∩ B₂, ∫⁻ y, ENNReal.ofReal (p x y) *
            B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ ∂μ :=
          setLIntegral_mono (Measurable.lintegral_prod_left' hprod_meas) hinner
      _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (p x y) *
            B.indicator (fun z' ↦ ENNReal.ofReal (p y z')) z ∂μ ∂μ :=
          setLIntegral_le_lintegral _ _
  refine ⟨B₁, B₂, ν₁, hB₁_meas, hB₂_meas, hB₁_pos, hB₂_pos, hB₁_small, ?_⟩
  intro C hCB₂ hC_meas hμC
  dsimp only [ν₁]
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas, inter_eq_left.mpr hCB₂]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ₁_pos).ne' hμC.ne'

private lemma minorSetExist_aux {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {μ : Measure X} {m : ℕ} {p : X → X → ℝ}
    (hA1 : IsAssumpA1 P μ m p) :
    ∃ (n₁ : ℕ) (ν : Measure X) (C : Set X),
      0 < n₁ ∧ ν ≠ 0 ∧ MeasurableSet C ∧ IsSmallSet P C ν n₁ ∧ 0 < ν C ∧ 0 < μ C := by
  obtain ⟨B₁, B₂, ν₁, hB₁_meas, hB₂_meas, hB₁_pos, hB₂_pos, hB₁_small, hν₁_pos⟩ :=
    minorSetExist_two_step hA1
  let Cseq : ℕ → Set X := fun k ↦ B₂ ∩ {x | 1 / ((k : ℝ) + 1) < ((P ^ m) x).real B₁}
  have hCseq_meas : ∀ k, MeasurableSet (Cseq k) := fun k ↦
    hB₂_meas.inter (measurableSet_lt measurable_const
      (ENNReal.measurable_toReal.comp ((P ^ m).measurable_coe hB₁_meas)))
  have hCseq_union : (⋃ k, Cseq k) = B₂ := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Cseq]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    have hpos : 0 < ((P ^ m) x).real B₁ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
      exact fun h0 ↦ hB₁_pos.ne' ((hA1.equiv_measure x hB₁_meas).mp h0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact ⟨k, hx, by simpa [Nat.cast_add, Nat.cast_one] using hk⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k, 0 < μ (Cseq k) := by
    by_contra hnot
    push Not at hnot
    have hnull : μ (⋃ k, Cseq k) = 0 :=
      measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hnot k)
    rw [hCseq_union] at hnull
    exact hB₂_pos.ne' hnull
  let C : Set X := Cseq k₁
  let δ' : ℝ := 1 / ((k₁ : ℝ) + 1)
  have hδ'_pos : 0 < δ' := by positivity
  have hsmall_C : IsSmallSet P C (ENNReal.ofReal δ' • ν₁) (m + 2 * m) := by
    refine minorConst hB₁_small hA1.pos_step hδ'_pos fun x hx ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (show δ' < ((P ^ m) x).real B₁ from hx.2))
  refine ⟨m + 2 * m, ENNReal.ofReal δ' • ν₁, C, hsmall_C.pos_step, hsmall_C.measure_ne_zero,
    hCseq_meas k₁, hsmall_C, ?_, hk₁⟩
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ'_pos).ne'
    (hν₁_pos C inter_subset_left (hCseq_meas k₁) hk₁).ne'

/-- Lemma 9 (`main.tex:1211-1301`): under `IsAssumpA1`, there exist
`n₁ ≥ 1`, a nonzero measure `ν`, and a measurable `(ν, n₁)`-small set `C` with `0 < ν C`. -/
lemma minorSetExist {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {μ : Measure X} {m : ℕ} {p : X → X → ℝ}
    (hA1 : IsAssumpA1 P μ m p) :
    ∃ (n₁ : ℕ) (ν : Measure X) (C : Set X),
      0 < n₁ ∧ ν ≠ 0 ∧ MeasurableSet C ∧ IsSmallSet P C ν n₁ ∧ 0 < ν C := by
  obtain ⟨n₁, ν, C, hn₁, hν, hC, hsmall, hνC, _⟩ := minorSetExist_aux hA1
  exact ⟨n₁, ν, C, hn₁, hν, hC, hsmall, hνC⟩

/-- Lemma 11 (`main.tex:1318-1367`): on a compact metric Borel space under
`IsAssumpA1` and `IsAssumpA2`, the entire state space `Set.univ` is small. -/
lemma minorCond {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {μ : Measure X} {m : ℕ} {p : X → X → ℝ}
    (hA1 : IsAssumpA1 P μ m p) (hA2 : IsAssumpA2 P) :
    ∃ (n₂ : ℕ) (ν : Measure X),
      0 < n₂ ∧ ν ≠ 0 ∧ IsFiniteMeasure ν ∧ IsSmallSet P Set.univ ν n₂ := by
  have : Nonempty X := hA1.nonempty
  obtain ⟨n₁, ν₀, C, hn₁, hν₀_ne, hC_meas, hC_small, hν₀C_pos, hμC_pos⟩ :=
    minorSetExist_aux hA1
  have : IsFiniteMeasure ν₀ :=
    hC_small.isFiniteMeasure_of_nonempty (nonempty_of_measure_ne_zero hν₀C_pos.ne')
  obtain ⟨K, hKC, hK_comp, hν₀K_pos⟩ := MeasurableSet.exists_lt_isCompact hC_meas hν₀C_pos
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_small : IsSmallSet P K ν₀ n₁ := hC_small.mono_set hKC
  let A : ℕ → Set X := fun k ↦ {x | 1 / ((k : ℝ) + 1) < ((P ^ m) x).real C}
  let η : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) * ν₀.real K
  have hν₀K_real : 0 < ν₀.real K :=
    ENNReal.toReal_pos hν₀K_pos.ne' (measure_ne_top ν₀ K)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by positivity
  let F : ℕ → Set X := fun k ↦ {x | η k ≤ ((P ^ (m + n₁)) x).real K}
  have hA_sub_F : ∀ k, A k ⊆ F k := fun k x hx ↦ by
    have hsm : IsSmallSet P (A k) (ENNReal.ofReal (1 / ((k : ℝ) + 1)) • ν₀) (m + n₁) :=
      minorConst hC_small hA1.pos_step (by positivity : 0 < 1 / ((k : ℝ) + 1))
        fun y hy ↦ by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal
            (le_of_lt (show 1 / ((k : ℝ) + 1) < ((P ^ m) y).real C from hy))
    have hle := hsm.le_apply hx hK_meas
    rw [_root_.smul_apply, smul_eq_mul] at hle
    have htr := ENNReal.toReal_mono (measure_ne_top ((P ^ (m + n₁)) x) K) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at htr
    exact htr
  have hF_closed : ∀ k, IsClosed (F k) := fun k ↦ by
    have hlsc_c : LowerSemicontinuous (fun x : X ↦ ((P ^ (m + n₁)) x).real Kᶜ) :=
      (hA2.pow (m + n₁)).lowerSemicontinuous_real hK_closed.isOpen_compl
    have husc_K : UpperSemicontinuous (fun x : X ↦ ((P ^ (m + n₁)) x).real K) := by
      have heq : (fun x : X ↦ ((P ^ (m + n₁)) x).real K) =
          fun x ↦ 1 - ((P ^ (m + n₁)) x).real Kᶜ := by
        ext x
        have hadd := measureReal_add_measureReal_compl (μ := (P ^ (m + n₁)) x) hK_meas
        rw [probReal_univ] at hadd
        linarith
      rw [heq]
      exact (continuous_const.sub continuous_id).comp_lowerSemicontinuous_antitone hlsc_c
        fun a b hab ↦ sub_le_sub_left hab 1
    exact husc_K.isClosed_preimage (η k)
  have hcl_sub_F : ∀ k, closure (A k) ⊆ F k := fun k ↦ closure_minimal (hA_sub_F k) (hF_closed k)
  have hA_union : (⋃ k, A k) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, A]
    have hpos : 0 < ((P ^ m) x).real C := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
      exact fun h0 ↦ hμC_pos.ne' ((hA1.equiv_measure x hC_meas).mp h0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact ⟨k, by simpa [Nat.cast_add, Nat.cast_one] using hk⟩
  have hcl_union : (⋃ k, closure (A k)) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ by
      have hx : x ∈ ⋃ k, A k := hA_union.symm ▸ mem_univ x
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨k, subset_closure hk⟩
  obtain ⟨k, hk_int⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun k ↦ isClosed_closure) hcl_union
  let O : Set X := interior (closure (A k))
  have hO_open : IsOpen O := isOpen_interior
  have hO_sub : O ⊆ F k := interior_subset.trans (hcl_sub_F k)
  have hO_small : IsSmallSet P O (ENNReal.ofReal (η k) • ν₀) ((m + n₁) + n₁) := by
    refine minorConst hK_small (Nat.add_pos_left hA1.pos_step n₁) (hη_pos k) fun x hx ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hO_sub hx)
  have hPm_pos : ∀ x : X, 0 < ((P ^ m) x).real O := fun x ↦ by
    have : μ.IsOpenPosMeasure := hA1.openPos
    have hμO : 0 < μ O := hO_open.measure_pos μ hk_int
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
    exact fun h0 ↦ hμO.ne' ((hA1.equiv_measure x hO_open.measurableSet).mp h0)
  have hPm_lsc : LowerSemicontinuousOn (fun x : X ↦ ((P ^ m) x).real O) Set.univ :=
    ((hA2.pow m).lowerSemicontinuous_real hO_open).lowerSemicontinuousOn Set.univ
  obtain ⟨x₀, _, hx₀⟩ := hPm_lsc.exists_isMinOn Set.univ_nonempty isCompact_univ
  let δ' : ℝ := ((P ^ m) x₀).real O
  have hδ'_pos : 0 < δ' := hPm_pos x₀
  have huniv_small :
      IsSmallSet P Set.univ (ENNReal.ofReal δ' • (ENNReal.ofReal (η k) • ν₀))
        (m + ((m + n₁) + n₁)) := by
    refine minorConst hO_small hA1.pos_step hδ'_pos fun x _ ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hx₀ (mem_univ x))
  have hfin : IsFiniteMeasure (ENNReal.ofReal δ' • (ENNReal.ofReal (η k) • ν₀)) :=
    huniv_small.isFiniteMeasure_of_nonempty Set.univ_nonempty
  exact ⟨m + ((m + n₁) + n₁), _, huniv_small.pos_step, huniv_small.measure_ne_zero, hfin,
    huniv_small⟩

/-- Direct bridge from `minorCond` to `ProbabilityTheory.IsDoeblinMinorized`. -/
lemma exists_isDoeblinMinorized_pow {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Kernel X X} [IsMarkovKernel P]
    {μ : Measure X} {m : ℕ} {p : X → X → ℝ} (hA1 : IsAssumpA1 P μ m p) (hA2 : IsAssumpA2 P) :
    ∃ (n₂ : ℕ) (ε : ℝ) (ν₀ : Measure X),
      0 < n₂ ∧ 0 < ε ∧ IsDoeblinMinorized (P ^ n₂) ε ν₀ := by
  obtain ⟨n₂, ν, hn₂, hνne, hfin, hsmall⟩ := minorCond hA1 hA2
  have hε : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hνne).ne' (measure_ne_top ν Set.univ)
  exact ⟨n₂, ν.real Set.univ, (ν Set.univ)⁻¹ • ν, hn₂, hε, hsmall.isDoeblinMinorized⟩

end MinorizationLemmas

section MainTheorems

/-- Probability-scale total-variation representation for uniform eventwise distance. -/
lemma iSup_abs_measureReal_sub_le_tvDist {X Y : Type*} [MeasurableSpace Y]
    {μ : X → Measure Y} {π : Measure Y} [∀ x, IsProbabilityMeasure (μ x)]
    [IsProbabilityMeasure π] {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : X, tvDist (μ x) π / 2 ≤ c) :
    ⨆ (x : X) (A : Set Y) (_ : MeasurableSet A), |(μ x).real A - π.real A| ≤ c := by
  by_cases hX : Nonempty X
  · refine ciSup_le fun x ↦ ?_
    rw [← tvDist_div_two_eq_iSup_abs (μ := μ x) (ν := π) (by simp)]
    exact hle x
  · rw [not_nonempty_iff] at hX
    simpa [Real.iSup_of_isEmpty] using hc

private lemma bddAbove_iSup_abs_measureReal {X Y : Type*} [MeasurableSpace Y]
    (μ : X → Measure Y) (π : Measure Y) [∀ x, IsProbabilityMeasure (μ x)]
    [IsProbabilityMeasure π] :
    BddAbove
      (range fun x : X ↦ ⨆ (A : Set Y) (_ : MeasurableSet A), |(μ x).real A - π.real A|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [← tvDist_div_two_eq_iSup_abs (μ := μ x) (ν := π) (by simp)]
  have h2 : tvDist (μ x) π ≤ 2 := by
    have h := tvDist_le_add (μ := μ x) (ν := π)
    simp only [probReal_univ] at h
    linarith
  linarith

private lemma kernel_pow_apply_eq_dirac_comp {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) (n : ℕ) (x : X) :
    (P ^ n) x = (P ^ n : Kernel X X) ∘ₘ Measure.dirac x := by
  symm
  exact Measure.dirac_bind (P ^ n).measurable x

/-- Theorem 6 (`main.tex:1085-1094, 1370-1417`): under assumptions `A1)` and
`A2)` on a compact metric Borel space, `P` admits a unique invariant probability measure `π` and
`sup_A |P^n(x, A) - π(A)| → 0` uniformly in `x`. -/
theorem markov_chain_ergodic {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {P : Kernel X X} [IsMarkovKernel P] {μ : Measure X} {m : ℕ} {p : X → X → ℝ}
    (hA1 : IsAssumpA1 P μ m p) (hA2 : IsAssumpA2 P) :
    (∃! π : Measure X, IsProbabilityMeasure π ∧ P.Invariant π) ∧
      ∀ π : Measure X, IsProbabilityMeasure π → P.Invariant π →
        Tendsto (fun n : ℕ ↦
          ⨆ (x : X) (A : Set X) (_ : MeasurableSet A), |((P ^ n) x).real A - π.real A|)
          atTop (𝓝 0) := by
  have : Nonempty X := hA1.nonempty
  obtain ⟨n₂, ε, ν₀, hn₂, hε, hdoeb⟩ := exists_isDoeblinMinorized_pow hA1 hA2
  refine ⟨hdoeb.existsUnique_invariant_pow hn₂ hε, fun π hπ hinv ↦ ?_⟩
  have hr0 : 0 ≤ 1 - ε := sub_nonneg.mpr hdoeb.eps_le_one
  have hr1 : 1 - ε < 1 := sub_lt_self 1 hε
  have hr_tend : Tendsto (fun n : ℕ ↦ (1 - ε) ^ (n / n₂)) atTop (𝓝 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp ?_
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b * n₂, fun _ hn ↦ (Nat.le_div_iff_mul_le hn₂).mpr hn⟩
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hr_tend
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have h0 : 0 ≤ ⨆ (A : Set X) (_ : MeasurableSet A), |((P ^ n) x₀).real A - π.real A| := by
      rw [← tvDist_div_two_eq_iSup_abs (μ := (P ^ n) x₀) (ν := π) (by simp)]
      exact div_nonneg tvDist_nonneg zero_le_two
    exact h0.trans (le_ciSup (bddAbove_iSup_abs_measureReal (fun x ↦ (P ^ n) x) π) x₀)
  · refine iSup_abs_measureReal_sub_le_tvDist (pow_nonneg hr0 _) fun x ↦ ?_
    rw [kernel_pow_apply_eq_dirac_comp P n x]
    exact hdoeb.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := Measure.dirac x) hinv n

/-- General strong law of large numbers from pointwise total-variation convergence
(`main.tex:1438-1445`). -/
theorem markovChain_strongLaw_of_tendsto_tvDist {X : Type*} [MeasurableSpace X] {κ : Kernel X X}
    [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    (htv : ∀ x : X, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0))
    {f : X → ℝ} (hf : Integrable f π) (x : X) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (ω k))
        atTop (𝓝 (∫ y, f y ∂π)) := by
  have hharris : κ.IsHarrisRecurrent π :=
    ProbabilityTheory.Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv htv
  have hae := hharris.ae_tendsto_cesaro_dirac hinv hf x
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0]
  filter_upwards [hae] with ω hω
  have hshift := hω.comp (tendsto_add_atTop_nat 1)
  have hmul := hratio.mul hshift
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_def]
  rw [← mul_assoc]
  congr 1
  field_simp [hn0, hn1]

/-- Theorem 8 (`main.tex:1422-1445`): strong law of large numbers for an
invariant Markov chain with uniform total-variation convergence. -/
theorem markovChain_strongLaw {X : Type*} [MeasurableSpace X] {κ : Kernel X X}
    [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    (hunif : Tendsto (fun n : ℕ ↦
      ⨆ (x : X) (A : Set X) (_ : MeasurableSet A), |((κ ^ n) x).real A - π.real A|)
      atTop (𝓝 0))
    {f : X → ℝ} (hf : Integrable f π) (x : X) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (ω k))
        atTop (𝓝 (∫ y, f y ∂π)) := by
  refine markovChain_strongLaw_of_tendsto_tvDist hinv (fun x₀ ↦ ?_) hf x
  have h2 : Tendsto (fun n : ℕ ↦ 2 *
      ⨆ (x : X) (A : Set X) (_ : MeasurableSet A), |((κ ^ n) x).real A - π.real A|)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hunif.const_mul 2
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h2
  have heq : tvDist ((κ ^ n) x₀) π =
      2 * ⨆ (A : Set X) (_ : MeasurableSet A), |((κ ^ n) x₀).real A - π.real A| := by
    rw [← tvDist_div_two_eq_iSup_abs (μ := (κ ^ n) x₀) (ν := π) (by simp)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_iSup_abs_measureReal (fun y ↦ (κ ^ n) y) π) x₀) zero_le_two

/-- Direct corollary combining Theorem 6 and Theorem 8 under `A1)` and
`A2)`. -/
theorem markovChain_strongLaw_of_assump {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Kernel X X} [IsMarkovKernel P]
    {μ : Measure X} {m : ℕ} {p : X → X → ℝ} (hA1 : IsAssumpA1 P μ m p) (hA2 : IsAssumpA2 P)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : P.Invariant π)
    {f : X → ℝ} (hf : Integrable f π) (x : X) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) P),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (ω k))
        atTop (𝓝 (∫ y, f y ∂π)) :=
  markovChain_strongLaw hinv ((markov_chain_ergodic hA1 hA2).2 π inferInstance hinv) hf x

end MainTheorems

end

end Papers.arxiv_1503_04531
