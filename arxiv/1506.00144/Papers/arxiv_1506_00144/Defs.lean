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

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.DiophantineApproximation.MinimalTypeIndex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.Order.LiminfLimsup

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Data.Rat.BoundedDen

/-!
# Core Definitions for Irrational Number Classifications and Gauss-Map Lyapunov Exponents

This module defines the arithmetic and dynamical classifications of irrational numbers studied in
`arXiv:1506.00144` (*On the classification of irrational numbers*, by José de Jesús Hernández
Serda), anchored on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`GenContFract.gaussMap`, `GenContFract.gaussDigit`, `Real.convergent`, `Real.partialQuotient`,
`Real.HasBoundedPartialQuotients`, `TauCeti.BadlyApproximable`, `TauCeti.DiophantineType`,
`MeasureTheory.MeasurePreserving`).

## Main declarations

- `ApproximatedAtSpeed`: approximation at speed `ψ : ℕ → ℝ` by infinitely many rationals.
- `IsSlow`, `IsFast`, `IsSuperFast`: speed-based classification of irrational numbers.
- `minRatDist`: minimal distance `φ₀(q) = min_{p ∈ ℤ} |α - p / q|` to rationals of denominator `q`.
- `AtDistance`: strict lower distance bound `φ(q) < |α - p / q|` from all rationals.
- `IsBadlyApproximable`: badly approximable numbers via `AtDistance`, equivalent to
  `TauCeti.BadlyApproximable`.
- `DiophantineClass`, `DiophantineClassOf`, `diophantineAll`, `diophantineUnion`: Diophantine
  classes `D(γ, ε)`, `D(γ)`, `D(+)`, and `D(∞)`.
- `IsBoundedType`: bounded partial quotients, matching `Real.HasBoundedPartialQuotients`.
- `IsBrjuno`: the Brjuno summability condition `∑ log q_{n+1} / q_n < ∞`.
- `gaussDeriv`, `upperLyapunovExp`, `lowerLyapunovExp`, `HasLyapunovExp`,
  `upperDigitLyapunovExp`: derivative of the Gauss map and pointwise upper, lower, usual, and
  digit Lyapunov exponents.
- `IsGaussInvariantProb`, `measureLyapunovExp`, `measureLyapunovExpReal`,
  `measureDigitLyapunovExp`: Gauss-invariant Borel probability measures `ℳ_G` on `[0, 1]` and
  their associated Lyapunov exponents `λ_μ` and `κ_μ`.

## Source correspondence (`arXiv:1506.00144v2`)

- `main.tex:35-37`: Definition of approximation at speed `ψ`.
- `main.tex:39-44`: Definitions of slow, fast, and super fast irrational numbers.
- `main.tex:47-55`: Monotonicity of speed, `φ₀`, and Definition of distance `φ`.
- `main.tex:56-65`: Definitions of badly approximable, `D(γ, ε)`, `D(γ)`, `D(+)`, `D(∞)`.
- `main.tex:105`: Definition of bounded type.
- `main.tex:134`: Definition of the Brjuno condition `ℬ(α) < ∞`.
- `main.tex:142-149, 189-190`: Gauss map, `λ⁺`, `λ`, `κ⁺`, `ℳ_G`, `λ_μ`, `κ_μ` (`λ⁻` is retained
  for the equivalent distance analysis and `v1` supplementary bounds).

## Formalization notes

See `Papers/arxiv_1506_00144/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full discrepancy notes; this definitions module introduces no repairs beyond guarding
extended-real `limsup`/`liminf` via `EReal` and unsigned measure-theoretic integrals via `ℝ≥0∞`.
-/

namespace Papers.arxiv_1506_00144

open Filter MeasureTheory Set
open scoped ENNReal Topology

public section

/-! ### 1. Speed of Approximation and Speed Classification -/

/-- An irrational number `α` is approximated at speed `ψ : ℕ → ℝ` if infinitely many rational
numbers `r = p / q` (in lowest terms, denominator `q = r.den`) satisfy `|α - r| ≤ ψ r.den`. -/
def ApproximatedAtSpeed (ψ : ℕ → ℝ) (α : ℝ) : Prop :=
  Irrational α ∧ {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}.Infinite

/-- Definitional unfolding of `ApproximatedAtSpeed`. -/
theorem approximatedAtSpeed_def (ψ : ℕ → ℝ) (α : ℝ) :
    ApproximatedAtSpeed ψ α =
      (Irrational α ∧ {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}.Infinite) := by
  rfl

/-- Characterization of `ApproximatedAtSpeed`. -/
@[simp]
theorem approximatedAtSpeed_iff {ψ : ℕ → ℝ} {α : ℝ} :
    ApproximatedAtSpeed ψ α ↔
      Irrational α ∧ {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}.Infinite := by
  rfl

/-- An irrational number `α` is *slow* if there exists `ε > 0` such that `α` is not approximated
at speed `q ↦ ε * q ^ (-2 : ℝ)`. -/
def IsSlow (α : ℝ) : Prop :=
  Irrational α ∧ ∃ ε > (0 : ℝ), ¬ ApproximatedAtSpeed (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α

/-- Definitional unfolding of `IsSlow`. -/
theorem isSlow_def (α : ℝ) :
    IsSlow α =
      (Irrational α ∧ ∃ ε > (0 : ℝ), ¬ ApproximatedAtSpeed (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α) := by
  rfl

/-- Characterization of `IsSlow`. -/
@[simp]
theorem isSlow_iff {α : ℝ} :
    IsSlow α ↔
      Irrational α ∧ ∃ ε > (0 : ℝ), ¬ ApproximatedAtSpeed (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α := by
  rfl

/-- An irrational number `α` is *fast* if there exists `γ > 0` such that `α` is approximated at
speed `q ↦ q ^ (-(2 + γ))`. -/
def IsFast (α : ℝ) : Prop :=
  Irrational α ∧ ∃ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α

/-- Definitional unfolding of `IsFast`. -/
theorem isFast_def (α : ℝ) :
    IsFast α =
      (Irrational α ∧ ∃ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α) := by
  rfl

/-- Characterization of `IsFast`. -/
@[simp]
theorem isFast_iff {α : ℝ} :
    IsFast α ↔
      Irrational α ∧ ∃ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α := by
  rfl

/-- An irrational number `α` is *super fast* if for every `γ > 0`, `α` is approximated at speed
`q ↦ q ^ (-(2 + γ))`. -/
def IsSuperFast (α : ℝ) : Prop :=
  Irrational α ∧ ∀ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α

/-- Definitional unfolding of `IsSuperFast`. -/
theorem isSuperFast_def (α : ℝ) :
    IsSuperFast α =
      (Irrational α ∧ ∀ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α) := by
  rfl

/-- Characterization of `IsSuperFast`. -/
@[simp]
theorem isSuperFast_iff {α : ℝ} :
    IsSuperFast α ↔
      Irrational α ∧ ∀ γ > (0 : ℝ), ApproximatedAtSpeed (fun q ↦ (q : ℝ) ^ (-(2 + γ))) α := by
  rfl

/-- Monotonicity of approximation speed: if `α` is approximated at speed `ψ₀` and `ψ₀ ≤ ψ`, then
`α` is approximated at speed `ψ`. -/
theorem ApproximatedAtSpeed.mono {ψ₀ ψ : ℕ → ℝ} {α : ℝ}
    (h : ApproximatedAtSpeed ψ₀ α) (hle : ∀ q : ℕ, 1 ≤ q → ψ₀ q ≤ ψ q) :
    ApproximatedAtSpeed ψ α := by
  refine ⟨h.1, h.2.mono fun r hr ↦ ?_⟩
  exact hr.trans (hle r.den r.den_pos)

/-- Every super fast irrational number is fast. -/
theorem IsSuperFast.isFast {α : ℝ} (h : IsSuperFast α) : IsFast α := by
  exact ⟨h.1, 1, zero_lt_one, h.2 1 zero_lt_one⟩

/-! ### 2. Minimal Distance `φ₀` and Distance to Rational Numbers -/

/-- Minimal distance `φ₀(q) = min_{p ∈ ℤ} |α - p / q|` from `α` to rationals with denominator
`q ≥ 1` (equal to `Real.distInt (q * α) / q`, totalized to `0` at `q = 0`). -/
noncomputable def minRatDist (α : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then 0 else Real.distInt ((q : ℝ) * α) / (q : ℝ)

/-- Definitional unfolding of `minRatDist`. -/
theorem minRatDist_def (α : ℝ) (q : ℕ) :
    minRatDist α q = if q = 0 then 0 else Real.distInt ((q : ℝ) * α) / (q : ℝ) := by
  rfl

/-- Value of `minRatDist` at `q = 0`. -/
@[simp]
theorem minRatDist_zero (α : ℝ) : minRatDist α 0 = 0 := by
  simp [minRatDist_def]

/-- Value of `minRatDist` for positive denominators `q`. -/
theorem minRatDist_of_pos (α : ℝ) {q : ℕ} (hq : 0 < q) :
    minRatDist α q = Real.distInt ((q : ℝ) * α) / (q : ℝ) := by
  simp [minRatDist_def, hq.ne']

/-- For every `q > 0` and `p : ℤ`, `minRatDist α q ≤ |α - p / q|`. -/
theorem minRatDist_le_abs_sub_div (α : ℝ) {q : ℕ} (hq : 0 < q) (p : ℤ) :
    minRatDist α q ≤ |α - (p : ℝ) / q| := by
  rw [minRatDist_of_pos α hq]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [div_le_iff₀ hqR]
  have hmul : |α - (p : ℝ) / q| * (q : ℝ) = |(q : ℝ) * α - (p : ℝ)| := by
    calc |α - (p : ℝ) / q| * (q : ℝ) = |(q : ℝ)| * |α - (p : ℝ) / q| := by
          rw [abs_of_pos hqR, mul_comm]
      _ = |(q : ℝ) * (α - (p : ℝ) / q)| := (abs_mul _ _).symm
      _ = |(q : ℝ) * α - (p : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hqR.ne']
  rw [hmul, Real.distInt_def]
  exact round_le ((q : ℝ) * α) p

/-- The minimum `minRatDist α q` is attained at `p = round (q * α)`. -/
theorem minRatDist_eq_abs_sub_round_div (α : ℝ) {q : ℕ} (hq : 0 < q) :
    minRatDist α q = |α - (round ((q : ℝ) * α) : ℝ) / q| := by
  rw [minRatDist_of_pos α hq, Real.distInt_def]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul : |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| =
      (q : ℝ) * |α - (round ((q : ℝ) * α) : ℝ) / q| := by
    calc |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|
        = |(q : ℝ) * (α - (round ((q : ℝ) * α) : ℝ) / q)| := by
          rw [mul_sub, mul_div_cancel₀ _ hqR.ne']
      _ = |(q : ℝ)| * |α - (round ((q : ℝ) * α) : ℝ) / q| := abs_mul _ _
      _ = (q : ℝ) * |α - (round ((q : ℝ) * α) : ℝ) / q| := by rw [abs_of_pos hqR]
  rw [hmul, mul_div_cancel_left₀ _ hqR.ne']

/-- `minRatDist α q` is strictly positive for irrational `α` and `q > 0`. -/
theorem minRatDist_pos_of_irrational {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 0 < q) :
    0 < minRatDist α q := by
  rw [minRatDist_eq_abs_sub_round_div α hq, abs_pos, sub_ne_zero]
  intro heq
  exact hα ⟨(round ((q : ℝ) * α) : ℚ) / q, by simpa using heq.symm⟩

/-- An irrational number `α` is at *distance* `φ : ℕ → ℝ` from the rational numbers if every
rational number `r = p / q` satisfies `φ r.den < |α - r|`. -/
def AtDistance (φ : ℕ → ℝ) (α : ℝ) : Prop :=
  Irrational α ∧ ∀ r : ℚ, φ r.den < |α - (r : ℝ)|

/-- Definitional unfolding of `AtDistance`. -/
theorem atDistance_def (φ : ℕ → ℝ) (α : ℝ) :
    AtDistance φ α = (Irrational α ∧ ∀ r : ℚ, φ r.den < |α - (r : ℝ)|) := by
  rfl

/-- Characterization of `AtDistance`. -/
@[simp]
theorem atDistance_iff {φ : ℕ → ℝ} {α : ℝ} :
    AtDistance φ α ↔ Irrational α ∧ ∀ r : ℚ, φ r.den < |α - (r : ℝ)| := by
  rfl

/-- An irrational number `α` cannot be approximated at any speed `ψ` strictly smaller than `φ₀`
on positive denominators. -/
theorem not_approximatedAtSpeed_of_lt_minRatDist {ψ : ℕ → ℝ} {α : ℝ}
    (hlt : ∀ q : ℕ, 1 ≤ q → ψ q < minRatDist α q) :
    ¬ ApproximatedAtSpeed ψ α := by
  intro ⟨_, hinf⟩
  obtain ⟨r, hr⟩ := hinf.nonempty
  have h1 : ψ r.den < minRatDist α r.den := hlt r.den r.den_pos
  have h2 : minRatDist α r.den ≤ |α - (r : ℝ)| := by
    have h := minRatDist_le_abs_sub_div α r.den_pos r.num
    rwa [← Rat.cast_def] at h
  exact (h1.trans_le h2).not_ge hr

/-- If `φ q < minRatDist α q` for every `q ≥ 1` and `α` is irrational, then `α` is at distance
`φ` from the rational numbers. -/
theorem atDistance_of_lt_minRatDist {φ : ℕ → ℝ} {α : ℝ} (hα : Irrational α)
    (hlt : ∀ q : ℕ, 1 ≤ q → φ q < minRatDist α q) :
    AtDistance φ α := by
  refine ⟨hα, fun r ↦ ?_⟩
  have h2 : minRatDist α r.den ≤ |α - (r : ℝ)| := by
    have h := minRatDist_le_abs_sub_div α r.den_pos r.num
    rwa [← Rat.cast_def] at h
  exact (hlt r.den r.den_pos).trans_le h2

/-! ### 3. Badly Approximable and Diophantine Classes -/

/-- An irrational number `α` is *badly approximable* (in the distance formulation) if there exists
`ε > 0` such that `α` is at distance `q ↦ ε * q ^ (-2 : ℝ)` from the rational numbers. -/
def IsBadlyApproximable (α : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), AtDistance (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α

/-- Definitional unfolding of `IsBadlyApproximable`. -/
theorem isBadlyApproximable_def (α : ℝ) :
    IsBadlyApproximable α =
      (∃ ε > (0 : ℝ), AtDistance (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α) := by
  rfl

/-- Characterization of `IsBadlyApproximable`. -/
@[simp]
theorem isBadlyApproximable_iff {α : ℝ} :
    IsBadlyApproximable α ↔
      ∃ ε > (0 : ℝ), AtDistance (fun q ↦ ε * (q : ℝ) ^ (-2 : ℝ)) α := by
  rfl

/-- Equivalence between `IsBadlyApproximable` and the canonical `TauCeti.BadlyApproximable`. -/
theorem isBadlyApproximable_iff_tauCeti {α : ℝ} :
    IsBadlyApproximable α ↔ TauCeti.BadlyApproximable α := by
  rw [isBadlyApproximable_iff, TauCeti.badlyApproximable_iff_forall_ratCast]
  constructor
  · rintro ⟨ε, hε, _, hdist⟩
    refine ⟨ε, hε, fun r ↦ ?_⟩
    have h : ε * (r.den : ℝ) ^ (-2 : ℝ) ≤ |α - (r : ℝ)| := (hdist r).le
    have hpow : ((r.den : ℝ) ^ (-2 : ℝ)) = ((r.den : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast]
    rw [hpow, ← div_eq_mul_inv] at h
    exact h
  · rintro ⟨c, hc, hbound⟩
    have hirr : Irrational α :=
      (TauCeti.badlyApproximable_iff_forall_ratCast.mpr ⟨c, hc, hbound⟩).irrational
    refine ⟨c / 2, half_pos hc, hirr, fun r ↦ ?_⟩
    dsimp only
    have hden_pos : (0 : ℝ) < (r.den : ℝ) ^ 2 := by positivity
    have hpow : ((r.den : ℝ) ^ (-2 : ℝ)) = ((r.den : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast]
    rw [hpow, ← div_eq_mul_inv]
    calc (c / 2) / (r.den : ℝ) ^ 2 < c / (r.den : ℝ) ^ 2 :=
          div_lt_div_of_pos_right (half_lt_self hc) hden_pos
      _ ≤ |α - (r : ℝ)| := hbound r

/-- The Diophantine class `D(γ, ε)` for `γ ≥ 0` and `ε > 0`: irrational numbers at distance
`q ↦ ε * q ^ (-(2 + γ))` from the rational numbers. -/
def DiophantineClass (γ ε : ℝ) : Set ℝ :=
  {α : ℝ | 0 ≤ γ ∧ 0 < ε ∧ AtDistance (fun q ↦ ε * (q : ℝ) ^ (-(2 + γ))) α}

/-- Definitional unfolding of `DiophantineClass`. -/
theorem diophantineClass_def (γ ε : ℝ) :
    DiophantineClass γ ε =
      {α : ℝ | 0 ≤ γ ∧ 0 < ε ∧ AtDistance (fun q ↦ ε * (q : ℝ) ^ (-(2 + γ))) α} := by
  rfl

/-- Membership in `DiophantineClass γ ε`. -/
@[simp]
theorem mem_diophantineClass_iff {γ ε α : ℝ} :
    α ∈ DiophantineClass γ ε ↔
      0 ≤ γ ∧ 0 < ε ∧ AtDistance (fun q ↦ ε * (q : ℝ) ^ (-(2 + γ))) α := by
  rfl

/-- The Diophantine class `D(γ) = ⋃_{ε > 0} D(γ, ε)`. -/
def DiophantineClassOf (γ : ℝ) : Set ℝ :=
  ⋃ (ε : ℝ) (_ : 0 < ε), DiophantineClass γ ε

/-- Definitional unfolding of `DiophantineClassOf`. -/
theorem diophantineClassOf_def (γ : ℝ) :
    DiophantineClassOf γ = ⋃ (ε : ℝ) (_ : 0 < ε), DiophantineClass γ ε := by
  rfl

/-- Membership in `DiophantineClassOf γ`. -/
@[simp]
theorem mem_diophantineClassOf_iff {γ α : ℝ} :
    α ∈ DiophantineClassOf γ ↔
      0 ≤ γ ∧ ∃ ε > (0 : ℝ), AtDistance (fun q ↦ ε * (q : ℝ) ^ (-(2 + γ))) α := by
  simp only [DiophantineClassOf, mem_iUnion, mem_diophantineClass_iff]
  constructor
  · rintro ⟨ε, _, hγ, hε, hdist⟩
    exact ⟨hγ, ε, hε, hdist⟩
  · rintro ⟨hγ, ε, hε, hdist⟩
    exact ⟨ε, hε, hγ, hε, hdist⟩

/-- The set `D(+) = ⋂_{γ > 0} D(γ)` of Diophantine numbers of all positive classes. -/
def diophantineAll : Set ℝ :=
  ⋂ (γ : ℝ) (_ : 0 < γ), DiophantineClassOf γ

/-- Definitional unfolding of `diophantineAll`. -/
theorem diophantineAll_def :
    diophantineAll = ⋂ (γ : ℝ) (_ : 0 < γ), DiophantineClassOf γ := by
  rfl

/-- Membership in `diophantineAll`. -/
@[simp]
theorem mem_diophantineAll_iff {α : ℝ} :
    α ∈ diophantineAll ↔ ∀ γ > (0 : ℝ), α ∈ DiophantineClassOf γ := by
  simp only [diophantineAll, mem_iInter]

/-- The set `D(∞) = ⋃_{γ > 0} D(γ)` of all Diophantine numbers. -/
def diophantineUnion : Set ℝ :=
  ⋃ (γ : ℝ) (_ : 0 < γ), DiophantineClassOf γ

/-- Definitional unfolding of `diophantineUnion`. -/
theorem diophantineUnion_def :
    diophantineUnion = ⋃ (γ : ℝ) (_ : 0 < γ), DiophantineClassOf γ := by
  rfl

/-- Membership in `diophantineUnion`. -/
@[simp]
theorem mem_diophantineUnion_iff {α : ℝ} :
    α ∈ diophantineUnion ↔ ∃ γ > (0 : ℝ), α ∈ DiophantineClassOf γ := by
  simp only [diophantineUnion, mem_iUnion, exists_prop]

/-- Equivalence between `α ∈ DiophantineClassOf γ` and the canonical `TauCeti.DiophantineType γ α`.
-/
theorem mem_diophantineClassOf_iff_diophantineType {γ α : ℝ} :
    α ∈ DiophantineClassOf γ ↔ TauCeti.DiophantineType γ α := by
  rw [mem_diophantineClassOf_iff, TauCeti.diophantineType_def]
  constructor
  · rintro ⟨hγ, ε, hε, _, hdist⟩
    refine ⟨ε, hε, fun p q hq ↦ ?_⟩
    set r : ℚ := (p : ℚ) / q
    have hr_cast : (r : ℝ) = (p : ℝ) / q := by simp [r]
    have hden_le : r.den ≤ q.natAbs := by
      have hdvd : (r.den : ℤ) ∣ q := by
        simpa [r, Rat.divInt_eq_div] using Rat.den_dvd p q
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (Int.natCast_dvd.mp hdvd)
    have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hq_abs_eq : |(q : ℝ)| = (q.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hden_le_R : (r.den : ℝ) ≤ |(q : ℝ)| := by
      rw [hq_abs_eq]; exact_mod_cast hden_le
    have hpow_le : (r.den : ℝ) ^ (2 + γ) ≤ |(q : ℝ)| ^ (2 + γ) :=
      Real.rpow_le_rpow hr_pos.le hden_le_R (by linarith)
    have hdist_r : ε * (r.den : ℝ) ^ (-(2 + γ)) ≤ |α - (r : ℝ)| := (hdist r).le
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv, hr_cast] at hdist_r
    exact (div_le_div_of_nonneg_left hε.le (Real.rpow_pos_of_pos hr_pos _) hpow_le).trans hdist_r
  · intro hdt
    have hγ : 0 ≤ γ := (TauCeti.diophantineType_def γ α).mpr hdt |>.nonneg
    have hirr : Irrational α := (TauCeti.diophantineType_def γ α).mpr hdt |>.irrational
    obtain ⟨K, hK, hbound⟩ := hdt
    refine ⟨hγ, K / 2, half_pos hK, hirr, fun r ↦ ?_⟩
    dsimp only
    have hq_ne : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_pos.ne'
    have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have h := hbound r.num (r.den : ℤ) hq_ne
    rw [Int.cast_natCast, abs_of_pos hr_pos, ← Rat.cast_def] at h
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    calc (K / 2) / (r.den : ℝ) ^ (2 + γ) < K / (r.den : ℝ) ^ (2 + γ) :=
          div_lt_div_of_pos_right (half_lt_self hK) (Real.rpow_pos_of_pos hr_pos _)
      _ ≤ |α - (r : ℝ)| := h

/-- Every member of `DiophantineClassOf γ` is irrational. -/
theorem irrational_of_mem_diophantineClassOf {γ α : ℝ} (h : α ∈ DiophantineClassOf γ) :
    Irrational α :=
  (mem_diophantineClassOf_iff_diophantineType.mp h).irrational

/-- Every member of `diophantineAll` is irrational. -/
theorem irrational_of_mem_diophantineAll {α : ℝ} (h : α ∈ diophantineAll) : Irrational α :=
  irrational_of_mem_diophantineClassOf (mem_diophantineAll_iff.mp h 1 zero_lt_one)

/-- Every member of `diophantineUnion` is irrational. -/
theorem irrational_of_mem_diophantineUnion {α : ℝ} (h : α ∈ diophantineUnion) : Irrational α := by
  obtain ⟨γ, _, hγ⟩ := mem_diophantineUnion_iff.mp h
  exact irrational_of_mem_diophantineClassOf hγ

/-! ### 4. Bounded Type and Brjuno Condition -/

/-- An irrational number `α` is of *bounded type* if its continued fraction partial quotients are
uniformly bounded. This coincides with `Real.HasBoundedPartialQuotients α`. -/
def IsBoundedType (α : ℝ) : Prop :=
  Real.HasBoundedPartialQuotients α

/-- Definitional unfolding of `IsBoundedType`. -/
theorem isBoundedType_def (α : ℝ) :
    IsBoundedType α = Real.HasBoundedPartialQuotients α := by
  rfl

/-- Characterization of `IsBoundedType` in terms of `Real.partialQuotient`. -/
@[simp]
theorem isBoundedType_iff {α : ℝ} :
    IsBoundedType α ↔ Irrational α ∧ ∃ M : ℕ, ∀ k : ℕ, α.partialQuotient k ≤ M := by
  exact Real.hasBoundedPartialQuotients_iff

/-- An irrational number `α` satisfies the *Brjuno condition* if the series
`∑_{n=0}^∞ (log q_{n+1}) / q_n` converges, where `q_n = (α.convergent n).den`. -/
def IsBrjuno (α : ℝ) : Prop :=
  Irrational α ∧
    Summable fun n : ℕ ↦
      Real.log ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ)

/-- Definitional unfolding of `IsBrjuno`. -/
theorem isBrjuno_def (α : ℝ) :
    IsBrjuno α =
      (Irrational α ∧
        Summable fun n : ℕ ↦
          Real.log ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ)) := by
  rfl

/-- Characterization of `IsBrjuno`. -/
@[simp]
theorem isBrjuno_iff {α : ℝ} :
    IsBrjuno α ↔
      Irrational α ∧
        Summable fun n : ℕ ↦
          Real.log ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) := by
  rfl

/-! ### 5. Gauss Map Derivative and Lyapunov Exponents -/

/-- Pointwise derivative `G'(x)` of the canonical Gauss map `GenContFract.gaussMap : ℝ → ℝ`. -/
noncomputable def gaussDeriv (x : ℝ) : ℝ :=
  deriv (GenContFract.gaussMap : ℝ → ℝ) x

/-- Definitional unfolding of `gaussDeriv`. -/
theorem gaussDeriv_def (x : ℝ) :
    gaussDeriv x = deriv (GenContFract.gaussMap : ℝ → ℝ) x := by
  rfl

/-- The upper Lyapunov exponent `λ⁺(α) = limsup_{n → ∞} (1/n) ∑_{j < n} log |G'(G^j α)|` of the
Gauss map at `α`, valued in `EReal` so unbounded divergence is represented faithfully by `⊤`. -/
noncomputable def upperLyapunovExp (α : ℝ) : EReal :=
  limsup (fun n : ℕ ↦
    ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
      (fun x ↦ Real.log |gaussDeriv x|) n α : ℝ) : EReal)) atTop

/-- Definitional unfolding of `upperLyapunovExp`. -/
theorem upperLyapunovExp_def (α : ℝ) :
    upperLyapunovExp α =
      limsup (fun n : ℕ ↦
        ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
          (fun x ↦ Real.log |gaussDeriv x|) n α : ℝ) : EReal)) atTop := by
  rfl

/-- The lower Lyapunov exponent `λ⁻(α) = liminf_{n → ∞} (1/n) ∑_{j < n} log |G'(G^j α)|` of the
Gauss map at `α`, valued in `EReal`. -/
noncomputable def lowerLyapunovExp (α : ℝ) : EReal :=
  liminf (fun n : ℕ ↦
    ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
      (fun x ↦ Real.log |gaussDeriv x|) n α : ℝ) : EReal)) atTop

/-- Definitional unfolding of `lowerLyapunovExp`. -/
theorem lowerLyapunovExp_def (α : ℝ) :
    lowerLyapunovExp α =
      liminf (fun n : ℕ ↦
        ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
          (fun x ↦ Real.log |gaussDeriv x|) n α : ℝ) : EReal)) atTop := by
  rfl

/-- `α` has finite usual Lyapunov exponent `λ(α) = L : ℝ` if the Birkhoff averages
`(1/n) ∑_{j < n} log |G'(G^j α)|` converge to `L` as `n → ∞`. -/
def HasLyapunovExp (α : ℝ) (L : ℝ) : Prop :=
  Tendsto
    (fun n : ℕ ↦
      birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
        (fun x ↦ Real.log |gaussDeriv x|) n α)
    atTop (𝓝 L)

/-- Definitional unfolding of `HasLyapunovExp`. -/
theorem hasLyapunovExp_def (α : ℝ) (L : ℝ) :
    HasLyapunovExp α L =
      Tendsto
        (fun n : ℕ ↦
          birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
            (fun x ↦ Real.log |gaussDeriv x|) n α)
        atTop (𝓝 L) := by
  rfl

/-- Characterization of `HasLyapunovExp`. -/
@[simp]
theorem hasLyapunovExp_iff {α : ℝ} {L : ℝ} :
    HasLyapunovExp α L ↔
      Tendsto
        (fun n : ℕ ↦
          birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
            (fun x ↦ Real.log |gaussDeriv x|) n α)
        atTop (𝓝 L) := by
  rfl

/-- The upper digit Lyapunov exponent `κ⁺(α) = limsup_{n → ∞} (1/n) ∑_{j < n} log |a₁(G^j α)|`
defined via `GenContFract.gaussDigit`. -/
noncomputable def upperDigitLyapunovExp (α : ℝ) : EReal :=
  limsup (fun n : ℕ ↦
    ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
      (fun x ↦ Real.log |(GenContFract.gaussDigit x : ℝ)|) n α : ℝ) : EReal)) atTop

/-- Definitional unfolding of `upperDigitLyapunovExp`. -/
theorem upperDigitLyapunovExp_def (α : ℝ) :
    upperDigitLyapunovExp α =
      limsup (fun n : ℕ ↦
        ((birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ)
          (fun x ↦ Real.log |(GenContFract.gaussDigit x : ℝ)|) n α : ℝ) : EReal)) atTop := by
  rfl

/-! ### 6. Gauss-Invariant Probability Measures `ℳ_G` and Measure Lyapunov Exponents -/

/-- The family `ℳ_G` of Borel probability measures on `[0, 1]` invariant under the Gauss map
`GenContFract.gaussMap`, represented as Borel probability measures on `ℝ` supported on `[0, 1]`. -/
def IsGaussInvariantProb (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    MeasurePreserving (GenContFract.gaussMap : ℝ → ℝ) μ μ

/-- Definitional unfolding of `IsGaussInvariantProb`. -/
theorem isGaussInvariantProb_def (μ : Measure ℝ) :
    IsGaussInvariantProb μ =
      (IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
        MeasurePreserving (GenContFract.gaussMap : ℝ → ℝ) μ μ) := by
  rfl

/-- Characterization of `IsGaussInvariantProb`. -/
@[simp]
theorem isGaussInvariantProb_iff {μ : Measure ℝ} :
    IsGaussInvariantProb μ ↔
      IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
        MeasurePreserving (GenContFract.gaussMap : ℝ → ℝ) μ μ := by
  rfl

/-- The extended-nonnegative Lyapunov exponent `λ_μ = ∫⁻_{x ∈ [0, 1]} log |G'(x)| dμ` of a
measure `μ` on `[0, 1]`, distinguishing finite from infinite integrals without Bochner
totalization. -/
noncomputable def measureLyapunovExp (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.log |gaussDeriv x|) ∂μ

/-- Definitional unfolding of `measureLyapunovExp`. -/
theorem measureLyapunovExp_def (μ : Measure ℝ) :
    measureLyapunovExp μ =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.log |gaussDeriv x|) ∂μ := by
  rfl

/-- The real-valued Bochner Lyapunov exponent `∫ x in [0, 1], log |G'(x)| ∂μ`. -/
noncomputable def measureLyapunovExpReal (μ : Measure ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, Real.log |gaussDeriv x| ∂μ

/-- Definitional unfolding of `measureLyapunovExpReal`. -/
theorem measureLyapunovExpReal_def (μ : Measure ℝ) :
    measureLyapunovExpReal μ = ∫ x in Icc (0 : ℝ) 1, Real.log |gaussDeriv x| ∂μ := by
  rfl

/-- The extended-nonnegative digit Lyapunov exponent `κ_μ = ∫⁻_{x ∈ [0, 1]} log |a₁(x)| dμ`. -/
noncomputable def measureDigitLyapunovExp (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.log |(GenContFract.gaussDigit x : ℝ)|) ∂μ

/-- Definitional unfolding of `measureDigitLyapunovExp`. -/
theorem measureDigitLyapunovExp_def (μ : Measure ℝ) :
    measureDigitLyapunovExp μ =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.log |(GenContFract.gaussDigit x : ℝ)|) ∂μ := by
  rfl

end

end Papers.arxiv_1506_00144
