module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco A. Servedio, Li-Yang Tan, and John
   Wright, "Adaptivity Helps for Testing Juntas", lipics-ccc-2015-264, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.264. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Computability.QueryComplexity.LinearPropertyTesting
public import PaperLib.InformationTheory.Coding.JuntaDegree
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.Probability.Combinatorics.RandomSetContainment

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Adaptivity Helps for Testing Juntas"

Defines `ε`-farness from `k`-juntas (on `PaperLib.Coding.IsJunta` and
`PaperLib.QueryComplexity.relDistToSet`), non-adaptive `(k, ε)`-junta testers (on
`PaperLib.QueryComplexity.NonAdaptiveTester`), directional hypercube edges, `m`-saturation,
down-shift operators `κᵢ`, and the `ε`-biased distributions `D_no`, `D_yes^{(i)}`, `D_yes`, and
`D_yes'` over Boolean functions.
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

/-- A Boolean function `f : (Fin n → Bool) → Bool` is `ε`-far from every `k`-junta if its
relative Hamming distance to the class of `k`-juntas is at least `ε`. -/
@[expose]
def IsFarFromJunta {n : ℕ} (k : ℕ) (ε : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ε ≤ PaperLib.QueryComplexity.relDistToSet f {h | PaperLib.Coding.IsJunta k h}

lemma isFarFromJunta_iff {n : ℕ} (k : ℕ) (ε : ℝ) (f : (Fin n → Bool) → Bool) :
    IsFarFromJunta k ε f ↔
      ∀ h : (Fin n → Bool) → Bool, PaperLib.Coding.IsJunta k h →
        ε ≤ (#(Finset.univ.filter fun x ↦ f x ≠ h x) : ℝ) / (2 : ℝ) ^ n := by
  classical
  have hne : ({h : (Fin n → Bool) → Bool | PaperLib.Coding.IsJunta k h}).Nonempty := by
    refine ⟨fun _ ↦ false, ⟨∅, Nat.zero_le k, fun _ _ _ ↦ rfl⟩⟩
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
  have hdist : ∀ h : (Fin n → Bool) → Bool,
      PaperLib.QueryComplexity.relHammingDist f h =
        (#(Finset.univ.filter fun x ↦ f x ≠ h x) : ℝ) / (2 : ℝ) ^ n := by
    intro h
    rw [PaperLib.QueryComplexity.relHammingDist_eq_div, hcard, hammingDist]
  constructor
  · intro hf h hh
    rw [← hdist h]
    exact hf.trans (PaperLib.QueryComplexity.relDistToSet_le_of_mem f hh)
  · intro hf
    obtain ⟨h, hh, hEq⟩ := PaperLib.QueryComplexity.exists_mem_relDistToSet_eq f hne
    rw [IsFarFromJunta, ← hEq, hdist h]
    exact hf h hh

/-- A randomized non-adaptive `q`-query tester `A` `(k, ε)`-tests juntas if it accepts every
`k`-junta with probability at least `2/3` and rejects every function `ε`-far from `k`-juntas with
probability at least `2/3`. -/
@[expose]
def TestsJuntas (n k q : ℕ) (ε : ℝ)
    (A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin n → Bool) Bool q) : Prop :=
  (∀ f : (Fin n → Bool) → Bool, PaperLib.Coding.IsJunta k f → (2 / 3 : ℝ) ≤ A.acceptProb f) ∧
  (∀ f : (Fin n → Bool) → Bool, IsFarFromJunta k ε f → (2 / 3 : ℝ) ≤ A.rejectProb f)

/-- Flipping coordinate `i` of `x : Fin n → Bool`. -/
@[expose]
def flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

@[simp]
lemma flipCoord_apply_same {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i i = !x i := by simp [flipCoord]

@[simp]
lemma flipCoord_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipCoord x i j = x j := by simp [flipCoord, h]

@[simp]
lemma flipCoord_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord (flipCoord x i) i = x := by
  ext j; by_cases h : j = i <;> simp [flipCoord, h]

/-- Setting coordinate `i` of `x : Fin n → Bool` to `true` (`x^{i ← 1}`). -/
@[expose]
def setCoordTrue {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i true

@[simp]
lemma setCoordTrue_apply_same {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    setCoordTrue x i i = true := by simp [setCoordTrue]

@[simp]
lemma setCoordTrue_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    setCoordTrue x i j = x j := by simp [setCoordTrue, h]

@[simp]
lemma setCoordTrue_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    setCoordTrue (flipCoord x i) i = setCoordTrue x i := by
  ext j; by_cases h : j = i <;> simp [setCoordTrue, flipCoord, h]

/-- Canonical representatives of `i`-edges induced by `S ⊆ {0,1}^n`: vertices `x ∈ S` with
`x i = false` and `flipCoord x i ∈ S`. -/
def dirEdgeFinset {n : ℕ} (S : Finset (Fin n → Bool)) (i : Fin n) : Finset (Fin n → Bool) :=
  S.filter fun x ↦ x i = false ∧ flipCoord x i ∈ S

lemma mem_dirEdgeFinset {n : ℕ} {S : Finset (Fin n → Bool)} {i : Fin n}
    {x : Fin n → Bool} :
    x ∈ dirEdgeFinset S i ↔ x ∈ S ∧ x i = false ∧ flipCoord x i ∈ S := by
  simp [dirEdgeFinset]

/-- Definition 2.3: `S ⊆ {0,1}^n` `m`-saturates direction `i` if `S` induces at least `m` many
`i`-edges. -/
@[expose]
def MSaturates {n : ℕ} (S : Finset (Fin n → Bool)) (m : ℝ) (i : Fin n) : Prop :=
  m ≤ ((dirEdgeFinset S i).card : ℝ)

/-- Integer-threshold version of `m`-saturation (Definition 2.3). -/
@[expose]
def NatMSaturates {n : ℕ} (S : Finset (Fin n → Bool)) (m : ℕ) (i : Fin n) : Prop :=
  m ≤ (dirEdgeFinset S i).card

lemma natMSaturates_iff_mSaturates {n : ℕ} (S : Finset (Fin n → Bool)) (m : ℕ) (i : Fin n) :
    NatMSaturates S m i ↔ MSaturates S (m : ℝ) i := by
  simp [NatMSaturates, MSaturates]

/-- Definition 2.4: the `i`-th down-shift operator `κᵢ` on Boolean functions. -/
@[expose]
def downShift {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Bool :=
  if g x = g (flipCoord x i) then g x else !(x i)

/-- The `ε`-biased distribution `D_no` over functions `{0,1}^{k+1} → {0,1}`. -/
def dNo (k : ℕ) (p : I) : PMF ((Fin (k + 1) → Bool) → Bool) :=
  PaperLib.ProbabilityTheory.bernoulliTable (Fin (k + 1) → Bool) p

/-- The distribution `D_yes^{(i)}` over functions `{0,1}^{k+1} → {0,1}` obtained by making
coordinate `i` irrelevant (`f_yes^{(i)}(x) = f_no(x^{i ← 1})`). -/
def dYesCoord (k : ℕ) (p : I) (i : Fin (k + 1)) : PMF ((Fin (k + 1) → Bool) → Bool) :=
  (dNo k p).map fun f x ↦ f (setCoordTrue x i)

/-- Uniform mixture of `D_yes^{(i)}` over a nonempty set `U ⊆ Fin (k + 1)` of irrelevant
coordinates (`D_yes` when `U = univ`, `D_yes'` when `U` is the unsaturated set). -/
def dYesMixture (k : ℕ) (p : I) (U : Finset (Fin (k + 1))) (hU : U.Nonempty) :
    PMF ((Fin (k + 1) → Bool) → Bool) :=
  let _ : Nonempty U := hU.coe_sort
  (Cslib.Probability.PMF.uniformOfFintype U).bind fun i ↦ dYesCoord k p i.1

/-- The "yes" distribution `D_yes`, uniform mixture over all `k + 1` coordinates. -/
def dYes (k : ℕ) (p : I) : PMF ((Fin (k + 1) → Bool) → Bool) :=
  dYesMixture k p Finset.univ Finset.univ_nonempty

/-- Pushforward distribution of response vectors `f(v(0)), …, f(v(q-1))` on a query tuple `v`. -/
def queryResponsePMF {m q : ℕ} (μ : PMF ((Fin m → Bool) → Bool))
    (v : Fin q → (Fin m → Bool)) : PMF (Fin q → Bool) :=
  μ.map fun f j ↦ f (v j)

lemma queryResponsePMF_apply_toReal {m q : ℕ} (μ : PMF ((Fin m → Bool) → Bool))
    (v : Fin q → (Fin m → Bool)) (y : Fin q → Bool) :
    (queryResponsePMF μ v y).toReal =
      ∑ f : (Fin m → Bool) → Bool, if y = (fun j ↦ f (v j)) then (μ f).toReal else 0 := by
  rw [queryResponsePMF, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  · intro f _
    split_ifs <;> simp [PMF.apply_ne_top]

lemma dYesCoord_apply_map_eval {k : ℕ} (p : I) (i : Fin (k + 1)) :
    dYesCoord k p i = (dNo k p).map fun f x ↦ f (setCoordTrue x i) := by
  unfold dYesCoord; rfl

lemma dYesMixture_eq_bind {k : ℕ} (p : I) (U : Finset (Fin (k + 1))) (hU : U.Nonempty) :
    dYesMixture k p U hU =
      let _ : Nonempty U := hU.coe_sort
      (Cslib.Probability.PMF.uniformOfFintype U).bind fun i ↦ dYesCoord k p i.1 := by
  unfold dYesMixture; rfl

lemma dYes_eq_mixture {k : ℕ} (p : I) :
    dYes k p = dYesMixture k p Finset.univ Finset.univ_nonempty := by
  unfold dYes; rfl

lemma dNo_queryResponsePMF_eq_bernoulliTable (k q : ℕ) (p : I)
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v) (y : Fin q → Bool) :
    (queryResponsePMF (dNo k p) v y).toReal =
      ∏ j : Fin q, (if y j = true then (p : ℝ) else 1 - (p : ℝ)) := by
  classical
  rw [queryResponsePMF_apply_toReal]
  have htsum :
      (∑ f : (Fin (k + 1) → Bool) → Bool,
        if y = (fun j ↦ f (v j)) then (dNo k p f).toReal else 0) =
      ∑ f : (Fin (k + 1) → Bool) → Bool,
        if ∀ j : Fin q, f (v j) = y j then (dNo k p f).toReal else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [funext_iff, eq_comm]
  rw [htsum]
  let S : Finset (Fin (k + 1) → Bool) := Finset.univ.image v
  let target : (Fin (k + 1) → Bool) → Bool := fun x ↦
    if h : x ∈ S then y (Finset.mem_image.mp h).choose else false
  have htarget : ∀ j : Fin q, target (v j) = y j := by
    intro j
    have hjS : v j ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ j)
    simp only [target, hjS, dite_true]
    have hspec := (Finset.mem_image.mp hjS).choose_spec.2
    rw [hv hspec]
  have hcond : ∀ f : (Fin (k + 1) → Bool) → Bool,
      ((∀ j : Fin q, f (v j) = y j) ↔ (∀ x ∈ S, f x = target x)) := by
    intro f
    constructor
    · intro hf x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [hf j, htarget j]
    · intro hf j
      rw [← htarget j]
      exact hf (v j) (Finset.mem_image_of_mem v (Finset.mem_univ j))
  simp_rw [hcond]
  rw [dNo]
  have hpres := PaperLib.ProbabilityTheory.bernoulliTable_prescribed_prob p S target
  rw [show (∑ f : (Fin (k + 1) → Bool) → Bool,
        if ∀ x ∈ S, f x = target x then
          (PaperLib.ProbabilityTheory.bernoulliTable (Fin (k + 1) → Bool) p f).toReal
        else 0) =
      ∏ x ∈ S, (Cslib.Probability.PMF.coin p (target x)).toReal by convert hpres]
  rw [Finset.prod_image (fun a _ b _ hab ↦ hv hab)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [htarget j]
  simp [Cslib.Probability.PMF.coin_apply_toReal]

/-- The `ε`-biased product weight `wt_ε(y) = ε^{|y|} (1 - ε)^{q - |y|}` on `{0,1}^q`. -/
@[expose]
def wtEps {q : ℕ} (p : I) (y : Fin q → Bool) : ℝ :=
  ∏ j : Fin q, (if y j = true then (p : ℝ) else 1 - (p : ℝ))

lemma dNo_queryResponsePMF_eq_wtEps (k q : ℕ) (p : I)
    (v : Fin q → (Fin (k + 1) → Bool)) (hv : Function.Injective v) (y : Fin q → Bool) :
    (queryResponsePMF (dNo k p) v y).toReal = wtEps p y :=
  dNo_queryResponsePMF_eq_bernoulliTable k q p v hv y

/-- A response vector `y : Fin q → Bool` is `i`-monochromatic with respect to `v` if every
`i`-edge in `v` has both endpoints equally labeled by `y`. -/
@[expose]
def isMonoDir {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) : Prop :=
  ∀ j₁ j₂ : Fin q, v j₂ = flipCoord (v j₁) i → y j₁ = y j₂

/-- Number of `i`-edges `{v(j₁), v(j₂)}` (`j₁ < j₂`) with both endpoints labeled `true` by `y`. -/
@[expose]
def countOneOne {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) : ℕ :=
  #(Finset.univ.filter fun e : Fin q × Fin q ↦
    e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = true ∧ y e.2 = true)

/-- Number of `i`-edges `{v(j₁), v(j₂)}` (`j₁ < j₂`) with both endpoints labeled `false` by `y`. -/
@[expose]
def countZeroZero {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) : ℕ :=
  #(Finset.univ.filter fun e : Fin q × Fin q ↦
    e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = false ∧ y e.2 = false)

/-- The factor `i-bias_ε(y) = ε^{-#_i 11(y)} (1 - ε)^{-#_i 00(y)}`. -/
@[expose]
def iBias {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) : ℝ :=
  ((p : ℝ) ^ countOneOne v i y)⁻¹ * ((1 - (p : ℝ)) ^ countZeroZero v i y)⁻¹

/-- The likelihood ratio `Ã(y) = Pr[f'_yes(Q*) = y] / wt_ε(y)`. -/
def tildeA (k : ℕ) {q : ℕ} (p : I) (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    (v : Fin q → (Fin (k + 1) → Bool)) (y : Fin q → Bool) : ℝ :=
  (queryResponsePMF (dYesMixture k p U hU) v y).toReal / wtEps p y

lemma tildeA_eq_div {k q : ℕ} (p : I) (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    (v : Fin q → (Fin (k + 1) → Bool)) (y : Fin q → Bool) :
    tildeA k p U hU v y = (queryResponsePMF (dYesMixture k p U hU) v y).toReal / wtEps p y := by
  unfold tildeA; rfl

lemma flipCoord_eq_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCoord x i = Function.update x i (!x i) := rfl

lemma mSaturates_iff {n : ℕ} (S : Finset (Fin n → Bool)) (m : ℝ) (i : Fin n) :
    MSaturates S m i ↔ m ≤ ((dirEdgeFinset S i).card : ℝ) := Iff.rfl

lemma natMSaturates_iff {n : ℕ} (S : Finset (Fin n → Bool)) (m : ℕ) (i : Fin n) :
    NatMSaturates S m i ↔ m ≤ (dirEdgeFinset S i).card := Iff.rfl

lemma downShift_apply {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    downShift i g x = if g x = g (flipCoord x i) then g x else !(x i) := rfl

lemma wtEps_eq_prod {q : ℕ} (p : I) (y : Fin q → Bool) :
    wtEps p y = ∏ j : Fin q, (if y j = true then (p : ℝ) else 1 - (p : ℝ)) := rfl

lemma countOneOne_eq_card {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    countOneOne v i y =
      #(Finset.univ.filter fun e : Fin q × Fin q ↦
        e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = true ∧ y e.2 = true) := rfl

lemma countZeroZero_eq_card {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    countZeroZero v i y =
      #(Finset.univ.filter fun e : Fin q × Fin q ↦
        e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = false ∧ y e.2 = false) := rfl

lemma iBias_eq {n q : ℕ} (p : I) (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    iBias p v i y =
      ((p : ℝ) ^ countOneOne v i y)⁻¹ * ((1 - (p : ℝ)) ^ countZeroZero v i y)⁻¹ := rfl

end Papers.lipics_ccc_2015_264
