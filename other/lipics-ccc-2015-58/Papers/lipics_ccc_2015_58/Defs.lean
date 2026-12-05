/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Oded Regev, "The List-Decoding
   Size of Fourier-Sparse Boolean Functions", lipics-ccc-2015-58, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.58. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.FourierMeasures
public import PaperLib.LinearAlgebra.FiniteDimensional.AffineFlat
public import PaperLib.LinearAlgebra.AffineSpace.BinaryAffineIsolation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Haviv–Regev (CCC 2015)

Core definitions and elementary API lemmas for the formalization of Ishay Haviv and Oded Regev,
*The List-Decoding Size of Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main definitions

* `Papers.«lipics-ccc-2015-58».IsBooleanValued`: predicate that `f : (Fin n → Bool) → ℝ` takes
  values in `{0, 1}`.
* `Papers.«lipics-ccc-2015-58».IsSignZeroValued`: predicate that `f : (Fin n → Bool) → ℝ` takes
  values in `{-1, 0, 1}`.
* `Papers.«lipics-ccc-2015-58».IsFourierSparse`: predicate that `fourierSparsity f ≤ k`.
* `Papers.«lipics-ccc-2015-58».funcSupport`: finite support `{x | f x ≠ 0}` of a function.
* `Papers.«lipics-ccc-2015-58».funcDist`: Hamming distance `|{x | f x ≠ g x}|`.
* `Papers.«lipics-ccc-2015-58».nonBooleanPoints`: set of inputs where `f x ∉ {0, 1}`.
* `Papers.«lipics-ccc-2015-58».listDecodingBall`: `k`-Fourier-sparse Boolean functions within
  distance `d` of `f`.
* `Papers.«lipics-ccc-2015-58».affineIndicator`: real indicator function of an affine subspace of
  `𝔽₂ⁿ` transported along the canonical equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`.
* `Papers.«lipics-ccc-2015-58».SampleLearner`: randomized learning algorithm from `q` uniform
  independent random samples.
* `Papers.«lipics-ccc-2015-58».NonAdaptiveOneSidedTester`: non-adaptive one-sided error randomized
  Booleanity tester making `q` queries.
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib.BitString
open PaperLib.BooleanFunction
open PaperLib.BinaryAffine

/-! ### Boolean-valued, ternary, and Fourier-sparse functions -/

/-- A real-valued function `f : (Fin n → Bool) → ℝ` is *Boolean* if its image is contained in
`{0, 1}` (Section 2). -/
def IsBooleanValued {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 0 ∨ f x = 1

/-- A real-valued function `f : (Fin n → Bool) → ℝ` is `{-1, 0, 1}`-valued (Section 3). -/
def IsSignZeroValued {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1

/-- A real-valued function `f : (Fin n → Bool) → ℝ` is `k`-Fourier-sparse if
`|supp(f̂)| ≤ k` (Section 2). -/
def IsFourierSparse {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  fourierSparsity f ≤ k

/-- The support `supp(f) = {x ∈ 𝔽₂ⁿ | f(x) ≠ 0}` as a `Finset` (Section 2). -/
noncomputable def funcSupport {n : ℕ} (f : (Fin n → Bool) → ℝ) : Finset (Fin n → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ f x ≠ 0

/-- The Hamming distance `dist(f, g) = |{x ∈ 𝔽₂ⁿ | f(x) ≠ g(x)}|` (Section 2). -/
noncomputable def funcDist {n : ℕ} (f g : (Fin n → Bool) → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun x ↦ f x ≠ g x).card

/-- The finset of inputs where `f` is non-Boolean: `{x ∈ 𝔽₂ⁿ | f(x) ∉ {0, 1}}` (Claim 2.3). -/
noncomputable def nonBooleanPoints {n : ℕ} (f : (Fin n → Bool) → ℝ) : Finset (Fin n → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ f x ≠ 0 ∧ f x ≠ 1

/-- Real indicator function `1_V : (Fin n → Bool) → ℝ` of an affine subspace `V ⊆ 𝔽₂ⁿ`,
transported along `bitStringZModEquiv` (Claim 2.4). -/
noncomputable def affineIndicator {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (x : Fin n → Bool) : ℝ :=
  by classical exact if bitStringZModEquiv x ∈ V then 1 else 0

/-- Embedding a Boolean-valued function `(Fin n → Bool) → Bool` into `(Fin n → Bool) → ℝ` via
`false ↦ 0`, `true ↦ 1`. -/
def boolToRealFn {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  if g x then 1 else 0

/-- Embedding a ternary function `(Fin n → Bool) → Fin 3` into `(Fin n → Bool) → ℝ` via
`0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`. -/
def ternToRealFn {n : ℕ} (g : (Fin n → Bool) → Fin 3) (x : Fin n → Bool) : ℝ :=
  match g x with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- The finset of `k`-Fourier-sparse Boolean functions `g : (Fin n → Bool) → Bool` (viewed as
`{0, 1}`-valued real functions) of Hamming distance at most `d` from `f` (Theorem 1.1). -/
noncomputable def listDecodingBall {n : ℕ} (k d : ℕ) (f : (Fin n → Bool) → ℝ) :
    Finset ((Fin n → Bool) → Bool) :=
  by classical
     exact Finset.univ.filter fun g ↦
       IsFourierSparse k (boolToRealFn g) ∧ funcDist f (boolToRealFn g) ≤ d

/-- The finset of `k`-Fourier-sparse functions `f : (Fin n → Bool) → {-1, 0, 1}` with
`|supp(f)| ≤ d` (Corollary 3.3). -/
noncomputable def sparseSignZeroBall (n k d : ℕ) : Finset ((Fin n → Bool) → Fin 3) :=
  by classical
     exact Finset.univ.filter fun g ↦
       IsFourierSparse k (ternToRealFn g) ∧ (funcSupport (ternToRealFn g)).card ≤ d

/-- The set of `k`-Fourier-sparse Boolean functions `g : (Fin n → Bool) → Bool`
(Sections 1.1 & 3.1). -/
noncomputable def sparseBooleanFns (n k : ℕ) : Finset ((Fin n → Bool) → Bool) :=
  by classical
     exact Finset.univ.filter fun g ↦ IsFourierSparse k (boolToRealFn g)

/-! ### Learning and property-testing algorithm models -/

/-- A randomized algorithm for exact learning of a class of Boolean functions on `n` variables
from `q` uniform independent random labeled samples `(x_1, f(x_1)), ..., (x_q, f(x_q))`,
parametrized by a finite coin-toss space `R` with distribution `coins : PMF R` (Section 3.1). -/
structure SampleLearner (n q : ℕ) (R : Type*) [Fintype R] where
  /-- Distribution over random coins. -/
  coins : PMF R
  /-- Deterministic hypothesis output given coins `r`, sample points `xs`, and observed labels
  `ys`. -/
  predict : R → (Fin q → Fin n → Bool) → (Fin q → ℝ) → ((Fin n → Bool) → Bool)

/-- The success probability of a `SampleLearner` on a target Boolean function `g`, where the
`q` sample points are drawn uniformly and independently from `𝔽₂ⁿ` and coins are drawn
independently from `A.coins`. -/
noncomputable def SampleLearner.successProb {n q : ℕ} {R : Type*} [Fintype R]
    (A : SampleLearner n q R) (g : (Fin n → Bool) → Bool) : ℝ :=
  by classical
     exact ∑ r : R, (A.coins r).toReal *
       (((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
           A.predict r xs (fun i ↦ boolToRealFn g (xs i)) = g).card : ℝ) /
         ((2 : ℝ) ^ n) ^ q

/-- A non-adaptive randomized tester for Booleanity of real functions `f : (Fin n → Bool) → ℝ`
making `q` queries, represented as a distribution over deterministic non-adaptive testers
`(queries r, decide r)` (Section 4). -/
structure NonAdaptiveTester (n q : ℕ) (R : Type*) [Fintype R] where
  /-- Distribution over random coins. -/
  coins : PMF R
  /-- Non-adaptive query tuple selected using coin outcome `r`. -/
  queries : R → Fin q → Fin n → Bool
  /-- Acceptance predicate (`true` = accept / declare Boolean, `false` = reject) applied to the
  query answers `i ↦ f (queries r i)`. -/
  decide : R → (Fin q → ℝ) → Bool

/-- Acceptance probability of a non-adaptive tester on `f : (Fin n → Bool) → ℝ`. -/
noncomputable def NonAdaptiveTester.acceptProb {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) : ℝ :=
  by classical
     exact ∑ r ∈ Finset.univ.filter (fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = true),
       (T.coins r).toReal

/-- Rejection probability of a non-adaptive tester on `f : (Fin n → Bool) → ℝ`. -/
noncomputable def NonAdaptiveTester.rejectProb {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) : ℝ :=
  by classical
     exact ∑ r ∈ Finset.univ.filter (fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = false),
       (T.coins r).toReal

/-- A non-adaptive tester is a *one-sided error Booleanity tester* for `k`-Fourier-sparse functions
with success probability `p` if it accepts every `k`-Fourier-sparse Boolean function with
probability `1` and rejects every `k`-Fourier-sparse non-Boolean function with probability at least
`p` (Section 4). -/
def NonAdaptiveTester.IsOneSidedBooleanityTester {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (k : ℕ) (p : ℝ) : Prop :=
  (∀ f : (Fin n → Bool) → ℝ, IsFourierSparse k f → IsBooleanValued f → T.acceptProb f = 1) ∧
  (∀ f : (Fin n → Bool) → ℝ, IsFourierSparse k f → ¬ IsBooleanValued f → p ≤ T.rejectProb f)

/-! ### Basic semantic API lemmas -/

theorem isBooleanValued_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsBooleanValued f ↔ ∀ x, f x = 0 ∨ f x = 1 := Iff.rfl

theorem isSignZeroValued_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsSignZeroValued f ↔ ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1 := Iff.rfl

theorem isFourierSparse_iff {n k : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsFourierSparse k f ↔ fourierSparsity f ≤ k := Iff.rfl

theorem IsFourierSparse.mono {n k₁ k₂ : ℕ} {f : (Fin n → Bool) → ℝ}
    (h : IsFourierSparse k₁ f) (hle : k₁ ≤ k₂) : IsFourierSparse k₂ f :=
  le_trans h hle

theorem mem_funcSupport {n : ℕ} {f : (Fin n → Bool) → ℝ} {x : Fin n → Bool} :
    x ∈ funcSupport f ↔ f x ≠ 0 := by
  classical simp [funcSupport]

theorem funcDist_eq_card {n : ℕ} (f g : (Fin n → Bool) → ℝ) [DecidablePred fun x ↦ f x ≠ g x] :
    funcDist f g = (Finset.univ.filter fun x ↦ f x ≠ g x).card := by
  classical
  simp only [funcDist]
  congr 1
  ext x
  simp

theorem funcDist_symm {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    funcDist f g = funcDist g f := by
  classical
  simp only [funcDist]
  congr 1
  ext x
  simp [ne_comm]

theorem funcDist_self {n : ℕ} (f : (Fin n → Bool) → ℝ) : funcDist f f = 0 := by
  classical simp [funcDist]

theorem funcDist_eq_card_funcSupport_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    funcDist f g = (funcSupport (fun x ↦ f x - g x)).card := by
  classical
  simp only [funcDist, funcSupport]
  congr 1
  ext x
  simp [sub_ne_zero]

theorem funcDist_triangle {n : ℕ} (f g h : (Fin n → Bool) → ℝ) :
    funcDist f h ≤ funcDist f g + funcDist g h := by
  classical
  simp only [funcDist]
  have hsub : (Finset.univ.filter fun x ↦ f x ≠ h x) ⊆
      (Finset.univ.filter fun x ↦ f x ≠ g x) ∪ (Finset.univ.filter fun x ↦ g x ≠ h x) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_cases hfg : f x = g x
    · exact Or.inr (hfg ▸ hx)
    · exact Or.inl hfg
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem funcDist_eq_zero_iff {n : ℕ} {f g : (Fin n → Bool) → ℝ} :
    funcDist f g = 0 ↔ f = g := by
  classical
  simp only [funcDist, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_not,
    funext_iff]

theorem mem_nonBooleanPoints {n : ℕ} {f : (Fin n → Bool) → ℝ} {x : Fin n → Bool} :
    x ∈ nonBooleanPoints f ↔ f x ≠ 0 ∧ f x ≠ 1 := by
  classical simp [nonBooleanPoints]

theorem nonBooleanPoints_eq_empty_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    nonBooleanPoints f = ∅ ↔ IsBooleanValued f := by
  classical
  simp only [nonBooleanPoints, filter_eq_empty_iff, mem_univ, true_implies, IsBooleanValued,
    not_and_or, not_not]

theorem nonBooleanPoints_nonempty_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    (nonBooleanPoints f).Nonempty ↔ ¬ IsBooleanValued f := by
  rw [nonempty_iff_ne_empty, not_iff_not, nonBooleanPoints_eq_empty_iff]

theorem affineIndicator_apply {n : ℕ} (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → Bool) [Decidable (bitStringZModEquiv x ∈ V)] :
    affineIndicator V x = if bitStringZModEquiv x ∈ V then 1 else 0 := by
  classical
  simp only [affineIndicator]
  split_ifs <;> rfl

theorem isBooleanValued_affineIndicator {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsBooleanValued (affineIndicator V) := by
  classical
  intro x
  simp only [affineIndicator]
  split_ifs <;> simp

theorem boolToRealFn_apply {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToRealFn g x = if g x then 1 else 0 := by rfl

theorem isBooleanValued_boolToRealFn {n : ℕ} (g : (Fin n → Bool) → Bool) :
    IsBooleanValued (boolToRealFn g) := by
  intro x
  unfold boolToRealFn
  cases g x <;> simp

theorem boolToRealFn_injective {n : ℕ} : Function.Injective (boolToRealFn (n := n)) := by
  intro g₁ g₂ h
  funext x
  have hx := congrFun h x
  unfold boolToRealFn at hx
  cases h1 : g₁ x <;> cases h2 : g₂ x <;> simp [h1, h2] at hx ⊢

theorem exists_boolToRealFn_of_isBooleanValued {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBooleanValued f) : ∃ g : (Fin n → Bool) → Bool, boolToRealFn g = f := by
  classical
  refine ⟨fun x ↦ decide (f x = 1), funext fun x ↦ ?_⟩
  rcases hf x with h0 | h1
  · simp [boolToRealFn, h0]
  · simp [boolToRealFn, h1]

theorem isSignZeroValued_ternToRealFn {n : ℕ} (g : (Fin n → Bool) → Fin 3) :
    IsSignZeroValued (ternToRealFn g) := by
  intro x
  unfold ternToRealFn
  rcases g x with ⟨v, hv⟩
  interval_cases v <;> simp

theorem ternToRealFn_injective {n : ℕ} : Function.Injective (ternToRealFn (n := n)) := by
  intro g₁ g₂ h
  funext x
  have hx := congrFun h x
  unfold ternToRealFn at hx
  rcases h1 : g₁ x with ⟨v₁, hv₁⟩
  rcases h2 : g₂ x with ⟨v₂, hv₂⟩
  rw [h1, h2] at hx
  interval_cases v₁ <;> interval_cases v₂ <;> simp at hx ⊢ <;> norm_num at hx

theorem exists_ternToRealFn_of_isSignZeroValued {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsSignZeroValued f) : ∃ g : (Fin n → Bool) → Fin 3, ternToRealFn g = f := by
  classical
  refine ⟨fun x ↦ if f x = -1 then 0 else if f x = 0 then 1 else 2, funext fun x ↦ ?_⟩
  rcases hf x with hm | h0 | h1
  · simp [ternToRealFn, hm]
  · simp [ternToRealFn, h0]
  · have hne : (1 : ℝ) ≠ -1 := by norm_num
    simp [ternToRealFn, h1, hne]

theorem isSignZeroValued_sub_of_isBooleanValued {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) :
    IsSignZeroValued (fun x ↦ f x - g x) := by
  intro x
  rcases hf x with h | h <;> rcases hg x with k | k <;> simp [h, k]

theorem mem_listDecodingBall {n k d : ℕ} {f : (Fin n → Bool) → ℝ} {g : (Fin n → Bool) → Bool} :
    g ∈ listDecodingBall k d f ↔
      IsFourierSparse k (boolToRealFn g) ∧ funcDist f (boolToRealFn g) ≤ d := by
  classical simp [listDecodingBall]

theorem mem_sparseSignZeroBall {n k d : ℕ} {g : (Fin n → Bool) → Fin 3} :
    g ∈ sparseSignZeroBall n k d ↔
      IsFourierSparse k (ternToRealFn g) ∧ (funcSupport (ternToRealFn g)).card ≤ d := by
  classical simp [sparseSignZeroBall]

theorem mem_sparseBooleanFns {n k : ℕ} {g : (Fin n → Bool) → Bool} :
    g ∈ sparseBooleanFns n k ↔ IsFourierSparse k (boolToRealFn g) := by
  classical simp [sparseBooleanFns]

theorem NonAdaptiveTester.acceptProb_add_rejectProb {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    T.acceptProb f + T.rejectProb f = 1 := by
  classical
  simp only [acceptProb, rejectProb]
  have hdisj : Disjoint
      (Finset.univ.filter fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = true)
      (Finset.univ.filter fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = false) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    simp [h1] at h2
  have hunion :
      (Finset.univ.filter fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = true) ∪
      (Finset.univ.filter fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = false) =
      Finset.univ := by
    ext r
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases T.decide r (fun i ↦ f (T.queries r i)) <;> simp
  rw [← Finset.sum_union hdisj, hunion]
  have hsum : ∑ r : R, T.coins r = 1 := by
    simpa [tsum_fintype] using T.coins.tsum_coe
  have hne : ∀ r ∈ (Finset.univ : Finset R), T.coins r ≠ ⊤ := fun r _ ↦ T.coins.apply_ne_top r
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

theorem NonAdaptiveTester.acceptProb_nonneg {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    0 ≤ T.acceptProb f := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem NonAdaptiveTester.rejectProb_nonneg {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    0 ≤ T.rejectProb f := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem NonAdaptiveTester.acceptProb_eq_sum {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    T.acceptProb f =
      ∑ r ∈ Finset.univ.filter (fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = true),
        (T.coins r).toReal := by
  classical
  simp only [acceptProb]

theorem NonAdaptiveTester.rejectProb_eq_sum {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    T.rejectProb f =
      ∑ r ∈ Finset.univ.filter (fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = false),
        (T.coins r).toReal := by
  classical
  simp only [rejectProb]

theorem NonAdaptiveTester.acceptProb_eq_one_iff {n q : ℕ} {R : Type*} [Fintype R]
    (T : NonAdaptiveTester n q R) (f : (Fin n → Bool) → ℝ) :
    T.acceptProb f = 1 ↔
      ∀ r : R, T.coins r ≠ 0 → T.decide r (fun i ↦ f (T.queries r i)) = true := by
  have hadd := T.acceptProb_add_rejectProb f
  have hrej_zero : T.acceptProb f = 1 ↔ T.rejectProb f = 0 := by
    constructor
    · intro h
      have : T.rejectProb f = 1 - T.acceptProb f := eq_sub_of_add_eq' hadd
      rw [this, h, sub_self]
    · intro h
      rw [h, add_zero] at hadd
      exact hadd
  rw [hrej_zero, T.rejectProb_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  constructor
  · intro h r hr
    by_contra hne
    have hf : T.decide r (fun i ↦ f (T.queries r i)) = false := Bool.eq_false_iff.mpr hne
    have h0 := h r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hf⟩)
    rw [ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | htop
    · exact hr h0
    · exact T.coins.apply_ne_top r htop
  · intro h r hr
    rw [Finset.mem_filter] at hr
    by_cases hcr : T.coins r = 0
    · simp [hcr]
    · have ht := h r hcr
      rw [ht] at hr
      exact absurd hr.2 (by decide)

theorem NonAdaptiveTester.isOneSidedBooleanityTester_iff {n q : ℕ} {R : Type*} [Fintype R]
    {T : NonAdaptiveTester n q R} {k : ℕ} {p : ℝ} :
    T.IsOneSidedBooleanityTester k p ↔
      (∀ f : (Fin n → Bool) → ℝ, IsFourierSparse k f → IsBooleanValued f →
        T.acceptProb f = 1) ∧
      (∀ f : (Fin n → Bool) → ℝ, IsFourierSparse k f → ¬ IsBooleanValued f →
        p ≤ T.rejectProb f) := Iff.rfl

theorem NonAdaptiveTester.IsOneSidedBooleanityTester.acceptProb_eq_one {n q : ℕ} {R : Type*}
    [Fintype R] {T : NonAdaptiveTester n q R} {k : ℕ} {p : ℝ}
    (hT : T.IsOneSidedBooleanityTester k p) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hb : IsBooleanValued f) :
    T.acceptProb f = 1 :=
  hT.1 f hf hb

theorem NonAdaptiveTester.IsOneSidedBooleanityTester.le_rejectProb {n q : ℕ} {R : Type*}
    [Fintype R] {T : NonAdaptiveTester n q R} {k : ℕ} {p : ℝ}
    (hT : T.IsOneSidedBooleanityTester k p) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f) :
    p ≤ T.rejectProb f :=
  hT.2 f hf hnb

theorem SampleLearner.successProb_eq_sum {n q : ℕ} {R : Type*} [Fintype R]
    (A : SampleLearner n q R) (g : (Fin n → Bool) → Bool)
    [∀ r, DecidablePred fun xs : Fin q → Fin n → Bool ↦
      A.predict r xs (fun i ↦ boolToRealFn g (xs i)) = g] :
    A.successProb g = ∑ r : R, (A.coins r).toReal *
      (((Finset.univ : Finset (Fin q → Fin n → Bool)).filter fun xs ↦
          A.predict r xs (fun i ↦ boolToRealFn g (xs i)) = g).card : ℝ) /
        ((2 : ℝ) ^ n) ^ q := by
  classical
  simp only [successProb]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2
  congr 1
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem ternToRealFn_apply {n : ℕ} (g : (Fin n → Bool) → Fin 3) (x : Fin n → Bool) :
    ternToRealFn g x = match g x with
      | ⟨0, _⟩ => -1
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 1 := by rfl

end Papers.lipics_ccc_2015_58
