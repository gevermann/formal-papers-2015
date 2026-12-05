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

public import Papers.lipics_ccc_2015_58.Defs
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.BooleanFunction.ParitySpace
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.UncertaintyPrinciple
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries for Haviv–Regev (CCC 2015)

Formalization of Section 2 of Ishay Haviv and Oded Regev, *The List-Decoding Size of Fourier-Sparse
Boolean Functions*, LIPIcs CCC 2015, pp. 58–71 (`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main results

* Algebraic Fourier support and sparsity bounds (`fourierSparsity_zero`, `fourierSparsity_neg`,
  `fourierSparsity_add_le`, `fourierSparsity_sub_le`, `fourierSparsity_const_mul_le`,
  `fourierCoeff_mul`, `fourierSparsity_mul_self_sub_self_le`,
  `fourierSparsity_comp_applyF2Linear_le`, `fourierSparsity_comp_applyF2Linear_eq_of_equiv`).
* `Papers.«lipics-ccc-2015-58».prop_2_1_uncertainty_principle`: Proposition 2.1 (Uncertainty
  Principle), `|supp(f)| · |supp(f̂)| ≥ 2 ^ n` for every nonzero `f : 𝔽₂ⁿ → ℝ`.
* `Papers.«lipics-ccc-2015-58».claim_2_2_dist_mul_ge`,
  `Papers.«lipics-ccc-2015-58».claim_2_2_dist_ge`: Claim 2.2, distinct `k`-Fourier-sparse
  functions have Hamming distance at least `2 ^ n / (2 * k)`.
* `Papers.«lipics-ccc-2015-58».claim_2_3_nonBoolean_card_ge`: Claim 2.3 (Gur–Tamuz), every
  non-Boolean `k`-Fourier-sparse function is non-Boolean on at least
  `2 / (k ^ 2 + k + 2) * 2 ^ n` inputs.
* `Papers.«lipics-ccc-2015-58».claim_2_4_affineIndicator_fourierSparse`,
  `Papers.«lipics-ccc-2015-58».fourierSparsity_add_affineIndicator_le`: Claim 2.4, the indicator
  of a nonempty affine subspace of codimension `k` is `2 ^ k`-Fourier-sparse.
* `Papers.«lipics-ccc-2015-58».thm_2_5_chernoff_hoeffding_explicit`,
  `Papers.«lipics-ccc-2015-58».thm_2_5_chernoff_hoeffding`: Theorem 2.5 (Chernoff–Hoeffding
  bound) for independent bounded random variables on an arbitrary probability space (with
  finite-`PMF` specialization `thm_2_5_chernoff_hoeffding_pmf`).
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib Cslib.BitString
open PaperLib.BooleanFunction
open PaperLib.BinaryAffine

/-! ### Algebraic Fourier sparsity lemmas -/

private theorem fourierSparsity_eq_card {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierSparsity f = (fourierSupport f).card := rfl

/-- The zero function has Fourier sparsity `0`. -/
theorem fourierSparsity_zero {n : ℕ} :
    fourierSparsity (0 : (Fin n → Bool) → ℝ) = 0 := by
  rw [fourierSparsity_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_fourierSupport] at hS
  apply hS
  have h0 : (0 : (Fin n → Bool) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [h0, fourierCoeff_const]
  simp

/-- Negation preserves Fourier sparsity. -/
theorem fourierSparsity_neg {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ -f x) = fourierSparsity f := by
  rw [fourierSparsity_eq_card, fourierSparsity_eq_card]
  congr 1
  ext S
  have hneg : fourierCoeff (fun x ↦ -f x) S = -fourierCoeff f S := by
    simpa only [neg_one_mul] using fourierCoeff_const_mul (-1 : ℝ) f S
  simp [mem_fourierSupport, hneg]

/-- Fourier sparsity is subadditive under pointwise addition. -/
theorem fourierSparsity_add_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ f x + g x) ≤ fourierSparsity f + fourierSparsity g := by
  have hsub : fourierSupport (fun x ↦ f x + g x) ⊆ fourierSupport f ∪ fourierSupport g := by
    intro S hS
    rw [mem_fourierSupport, fourierCoeff_add] at hS
    rw [mem_union, mem_fourierSupport, mem_fourierSupport]
    by_contra h
    push Not at h
    exact hS (by rw [h.1, h.2, add_zero])
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Fourier sparsity is subadditive under pointwise subtraction. -/
theorem fourierSparsity_sub_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ f x - g x) ≤ fourierSparsity f + fourierSparsity g := by
  have hsub : fourierSupport (fun x ↦ f x - g x) ⊆ fourierSupport f ∪ fourierSupport g := by
    intro S hS
    rw [mem_fourierSupport, fourierCoeff_sub] at hS
    rw [mem_union, mem_fourierSupport, mem_fourierSupport]
    by_contra h
    push Not at h
    exact hS (by rw [h.1, h.2, sub_zero])
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Scalar multiplication does not increase Fourier sparsity. -/
theorem fourierSparsity_const_mul_le {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ c * f x) ≤ fourierSparsity f := by
  have hsub : fourierSupport (fun x ↦ c * f x) ⊆ fourierSupport f := by
    intro S hS
    rw [mem_fourierSupport, fourierCoeff_const_mul] at hS
    rw [mem_fourierSupport]
    exact right_ne_zero_of_mul hS
  exact card_le_card hsub

/-- Convolution formula for the Fourier coefficients of a pointwise product. -/
theorem fourierCoeff_mul {n : ℕ} (f g : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f x * g x) U =
      ∑ S ∈ fourierSupport f, fourierCoeff f S * fourierCoeff g (symmDiff S U) := by
  have hfg : (fun x ↦ f x * g x) =
      fun x ↦ ∑ S : Finset (Fin n), fourierCoeff f S * (chi ℝ S x * g x) := by
    funext x
    rw [← sum_fourierCoeff_mul_chi f x, sum_mul]
    exact sum_congr rfl fun S _ ↦ mul_assoc _ _ _
  rw [hfg, fourierCoeff_sum_mul]
  simp_rw [fourierCoeff_chi_mul]
  symm
  refine sum_subset (subset_univ _) fun S _ hS ↦ ?_
  rw [mem_fourierSupport, not_not] at hS
  simp [hS]

private theorem fourierSparsity_mul_self_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ f x * f x) ≤ (fourierSparsity f).choose 2 + 1 := by
  let pairMap (P : Finset (Finset (Fin n))) : Finset (Fin n) :=
    parityVecEquiv.symm (∑ A ∈ P, parityVec A)
  have hsub : fourierSupport (fun x ↦ f x * f x) ⊆
      insert ∅ (((fourierSupport f).powersetCard 2).image pairMap) := by
    intro U hU
    rw [mem_fourierSupport, fourierCoeff_mul] at hU
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
    set T := symmDiff S U
    have hT : T ∈ fourierSupport f := mem_fourierSupport.mpr (right_ne_zero_of_mul hne)
    have hST : symmDiff S T = U := symmDiff_symmDiff_cancel_left S U
    by_cases hEq : S = T
    · have hU0 : U = ∅ := by
        rw [← hST, hEq]
        exact symmDiff_self T
      rw [hU0]
      exact mem_insert_self ∅ _
    · apply mem_insert_of_mem
      rw [mem_image]
      refine ⟨{S, T}, ?_, ?_⟩
      · rw [mem_powersetCard]
        refine ⟨?_, card_pair hEq⟩
        intro A hA
        rw [mem_insert, mem_singleton] at hA
        rcases hA with rfl | rfl <;> assumption
      · simp only [pairMap, sum_pair hEq, ← parityVec_symmDiff, hST]
        exact parityVecEquiv.symm_apply_apply U
  calc fourierSparsity (fun x ↦ f x * f x)
      ≤ (insert ∅ (((fourierSupport f).powersetCard 2).image pairMap)).card := card_le_card hsub
    _ ≤ (((fourierSupport f).powersetCard 2).image pairMap).card + 1 := card_insert_le _ _
    _ ≤ ((fourierSupport f).powersetCard 2).card + 1 := by gcongr; exact card_image_le
    _ = (fourierSparsity f).choose 2 + 1 := by
        rw [card_powersetCard, ← fourierSparsity_eq_card]

/-- Upper bound on the Fourier sparsity of `f · (f - 1)` used in Claim 2.3. -/
theorem fourierSparsity_mul_self_sub_self_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun x ↦ f x * (f x - 1)) ≤
      (fourierSparsity f).choose 2 + fourierSparsity f + 1 := by
  have heq : (fun x ↦ f x * (f x - 1)) = fun x ↦ f x * f x - f x := by
    funext x
    ring
  rw [heq]
  have h1 := fourierSparsity_sub_le (fun x ↦ f x * f x) f
  have h2 := fourierSparsity_mul_self_le f
  omega

/-- Composition with an `𝔽₂`-linear map does not increase Fourier sparsity. -/
theorem fourierSparsity_comp_applyF2Linear_le {n m : ℕ}
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun y ↦ f (applyF2Linear A y)) ≤ fourierSparsity f := by
  have hsub : fourierSupport (fun y ↦ f (applyF2Linear A y)) ⊆
      (fourierSupport f).image (dualParitySet A) := by
    intro U hU
    rw [mem_fourierSupport, fourierCoeff_comp_applyF2Linear] at hU
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
    rw [mem_filter] at hS
    rw [mem_image]
    exact ⟨S, mem_fourierSupport.mpr hne, hS.2⟩
  exact (card_le_card hsub).trans card_image_le

/-- Composition with an invertible `𝔽₂`-linear map preserves Fourier sparsity. -/
theorem fourierSparsity_comp_applyF2Linear_eq_of_equiv {n m : ℕ}
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : (Fin n → Bool) → ℝ) :
    fourierSparsity (fun y ↦ f (applyF2Linear e.toLinearMap y)) = fourierSparsity f := by
  apply le_antisymm
  · exact fourierSparsity_comp_applyF2Linear_le e.toLinearMap f
  · have hback := fourierSparsity_comp_applyF2Linear_le e.symm.toLinearMap
      (fun y ↦ f (applyF2Linear e.toLinearMap y))
    have hid : (fun x ↦ f (applyF2Linear e.toLinearMap (applyF2Linear e.symm.toLinearMap x))) =
        f := by
      funext x
      rw [applyF2Linear_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, applyF2Linear_id]
    rwa [hid] at hback

/-! ### Proposition 2.1, Claim 2.2, and Claim 2.3 -/

/-- **Proposition 2.1 (The Uncertainty Principle)**: every nonzero `f : 𝔽₂ⁿ → ℝ` satisfies
`|supp(f)| · |supp(f̂)| ≥ 2 ^ n`. -/
theorem prop_2_1_uncertainty_principle {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : f ≠ 0) :
    2 ^ n ≤ (funcSupport f).card * fourierSparsity f := by
  classical
  have h := two_pow_card_le_card_mul_card_fourierCoeff_ne_zero hf
  rw [Fintype.card_fin] at h
  have hsupp : (Finset.univ.filter fun x : Fin n → Bool ↦ f x ≠ 0) = funcSupport f := by
    ext x
    simp [mem_funcSupport]
  have hfsp : (Finset.univ.filter fun S : Finset (Fin n) ↦ fourierCoeff f S ≠ 0) =
      fourierSupport f := by
    ext S
    simp [mem_fourierSupport]
  rw [hsupp, hfsp] at h
  exact h

/-- **Claim 2.2** (integer multiplication form): two distinct `k`-Fourier-sparse functions
`f, g : 𝔽₂ⁿ → ℝ` satisfy `2 ^ n ≤ dist(f, g) · (2 * k)`. -/
theorem claim_2_2_dist_mul_ge {n k : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hg : IsFourierSparse k g) (hfg : f ≠ g) :
    2 ^ n ≤ funcDist f g * (2 * k) := by
  have hne : (fun x ↦ f x - g x) ≠ 0 := by
    intro h0
    apply hfg
    funext x
    exact sub_eq_zero.mp (congrFun h0 x)
  have hup := prop_2_1_uncertainty_principle hne
  rw [← funcDist_eq_card_funcSupport_sub] at hup
  have hsp : fourierSparsity (fun x ↦ f x - g x) ≤ 2 * k := by
    have hsub := fourierSparsity_sub_le f g
    rw [isFourierSparse_iff] at hf hg
    omega
  exact hup.trans (Nat.mul_le_mul_left _ hsp)

/-- **Claim 2.2**: every two distinct `k`-Fourier-sparse functions `f, g : 𝔽₂ⁿ → ℝ` satisfy
`dist(f, g) ≥ 2 ^ n / (2 * k)`. -/
theorem claim_2_2_dist_ge {n k : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hg : IsFourierSparse k g) (hfg : f ≠ g) :
    (2 : ℝ) ^ n / (2 * (k : ℝ)) ≤ (funcDist f g : ℝ) := by
  have hnat := claim_2_2_dist_mul_ge hf hg hfg
  have hkpos : 0 < k := by
    by_contra hk
    push Not at hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0, mul_zero, mul_zero] at hnat
    exact absurd hnat (not_le_of_gt (Nat.two_pow_pos n))
  have hden : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  exact_mod_cast hnat

private theorem two_mul_choose_two_add_add_one (k : ℕ) :
    2 * (k.choose 2 + k + 1) = k ^ 2 + k + 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith [sq (m + 1)]

/-- **Claim 2.3 (Gur–Tamuz)**: every non-Boolean `k`-Fourier-sparse function `f : 𝔽₂ⁿ → ℝ` is
non-Boolean on at least `2 / (k ^ 2 + k + 2) · 2 ^ n` inputs. -/
theorem claim_2_3_nonBoolean_card_ge {n k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f) :
    (2 : ℝ) / ((k : ℝ) ^ 2 + (k : ℝ) + 2) * (2 : ℝ) ^ n ≤
      ((nonBooleanPoints f).card : ℝ) := by
  let g : (Fin n → Bool) → ℝ := fun x ↦ f x * (f x - 1)
  have hsupp : funcSupport g = nonBooleanPoints f := by
    ext x
    simp only [mem_funcSupport, mem_nonBooleanPoints, g, mul_ne_zero_iff, sub_ne_zero]
  have hgne : g ≠ 0 := by
    obtain ⟨x, hx⟩ := nonBooleanPoints_nonempty_iff.mpr hnb
    rw [← hsupp, mem_funcSupport] at hx
    intro h0
    exact hx (congrFun h0 x)
  have hup := prop_2_1_uncertainty_principle hgne
  rw [hsupp] at hup
  have hsp : fourierSparsity g ≤ k.choose 2 + k + 1 := by
    have h1 : fourierSparsity g ≤ (fourierSparsity f).choose 2 + fourierSparsity f + 1 :=
      fourierSparsity_mul_self_sub_self_le f
    rw [isFourierSparse_iff] at hf
    have hch : (fourierSparsity f).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hf
    omega
  have hnat : 2 * 2 ^ n ≤ (nonBooleanPoints f).card * (k ^ 2 + k + 2) := by
    calc 2 * 2 ^ n
        ≤ 2 * ((nonBooleanPoints f).card * fourierSparsity g) := Nat.mul_le_mul_left 2 hup
      _ ≤ 2 * ((nonBooleanPoints f).card * (k.choose 2 + k + 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsp)
      _ = (nonBooleanPoints f).card * (2 * (k.choose 2 + k + 1)) := by ring
      _ = (nonBooleanPoints f).card * (k ^ 2 + k + 2) := by rw [two_mul_choose_two_add_add_one]
  have hreal : (2 : ℝ) * (2 : ℝ) ^ n ≤
      ((nonBooleanPoints f).card : ℝ) * ((k : ℝ) ^ 2 + (k : ℝ) + 2) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < (k : ℝ) ^ 2 + (k : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  exact hreal

/-! ### Claim 2.4: Affine subspace indicators -/

private theorem prod_chi_eq_chi_parityVec_sum {n k : ℕ}
    (S : Fin k → Finset (Fin n)) (T : Finset (Fin k)) (x : Fin n → Bool) :
    ∏ i ∈ T, chi ℝ (S i) x = chi ℝ (parityVecEquiv.symm (∑ i ∈ T, parityVec (S i))) x := by
  induction T using Finset.induction_on with
  | empty =>
    simp [parityVecEquiv_symm_zero]
  | insert a s ha ih =>
    rw [prod_insert ha, ih, chi_mul_chi, sum_insert ha]
    congr 1
    apply parityVec_injective
    rw [parityVec_symmDiff]
    have h1 : parityVec (parityVecEquiv.symm (∑ i ∈ s, parityVec (S i))) =
        ∑ i ∈ s, parityVec (S i) := parityVecEquiv.apply_symm_apply _
    have h2 : parityVec (parityVecEquiv.symm (parityVec (S a) + ∑ i ∈ s, parityVec (S i))) =
        parityVec (S a) + ∑ i ∈ s, parityVec (S i) := parityVecEquiv.apply_symm_apply _
    rw [h1, h2]

/-- **Claim 2.4**: for every nonempty affine subspace `V ⊆ 𝔽₂ⁿ` of codimension `k`, the indicator
function `1_V` is `2 ^ k`-Fourier-sparse. -/
theorem claim_2_4_affineIndicator_fourierSparse {n k : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hV : (V : Set (Fin n → ZMod 2)).Nonempty)
    (hcodim : n - Module.finrank (ZMod 2) V.direction = k) :
    IsFourierSparse (2 ^ k) (affineIndicator V) := by
  subst hcodim
  set m := n - Module.finrank (ZMod 2) V.direction
  obtain ⟨lam, beta, _, hmem⟩ := exists_linearIndependent_presentation V hV
  let a : Fin m → Fin n → ZMod 2 := fun i j ↦ lam i (Pi.single j 1)
  let S : Fin m → Finset (Fin n) := fun i ↦ parityVecEquiv.symm (a i)
  let sgn : ZMod 2 → ℝ := fun b ↦ if b = 0 then 1 else -1
  have hlam (i : Fin m) (x : Fin n → Bool) :
      lam i (bitStringZModEquiv x) = boolToZModVal (parityOn (S i) x) := by
    rw [boolToZModVal_parityOn_eq_dot]
    have hpi : bitStringZModEquiv x =
        ∑ j : Fin n, bitStringZModEquiv x j • Pi.single j (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hpi]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    have ha : parityVec (S i) j = a i j := by
      dsimp only [S]
      rw [← parityVecEquiv_apply, Equiv.apply_symm_apply]
    rw [ha]
  have hfactor (i : Fin m) (x : Fin n → Bool) :
      (sgn (beta i) / 2) * chi ℝ (S i) x + (1 / 2 : ℝ) =
        if lam i (bitStringZModEquiv x) = beta i then 1 else 0 := by
    rw [hlam i x, chi_eq_signVal_parityOn]
    rcases ZMod2_eq_zero_or_one (beta i) with hb | hb <;>
      cases parityOn (S i) x <;>
      simp [sgn, hb, boolToZModVal_false, boolToZModVal_true, signVal] <;> norm_num
  have hprod (x : Fin n → Bool) :
      affineIndicator V x =
        ∏ i : Fin m, ((sgn (beta i) / 2) * chi ℝ (S i) x + (1 / 2 : ℝ)) := by
    classical
    rw [affineIndicator_apply]
    simp_rw [hfactor]
    by_cases hx : bitStringZModEquiv x ∈ V
    · simp only [hx, ite_true]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by simp [(hmem _).mp hx i]
    · simp only [hx, ite_false]
      have hnot : ¬ ∀ i, lam i (bitStringZModEquiv x) = beta i := fun hall ↦
        hx ((hmem _).mpr hall)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      symm
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
  let comb (T : Finset (Fin m)) : Finset (Fin n) :=
    parityVecEquiv.symm (∑ i ∈ T, parityVec (S i))
  let coeff (T : Finset (Fin m)) : ℝ :=
    (∏ i ∈ T, sgn (beta i) / 2) * (∏ _i ∈ (univ : Finset (Fin m)) \ T, (1 / 2 : ℝ))
  have hexp : affineIndicator V =
      fun x ↦ ∑ T : Finset (Fin m), coeff T * chi ℝ (comb T) x := by
    funext x
    rw [hprod x, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_chi_eq_chi_parityVec_sum]
    simp only [coeff, comb]
    ring
  have hsub : fourierSupport (affineIndicator V) ⊆ Finset.univ.image comb := by
    intro U hU
    rw [mem_fourierSupport, hexp, fourierCoeff_sum_mul] at hU
    obtain ⟨T, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
    rw [fourierCoeff_chi] at hne
    have hTU : comb T = U := by
      by_contra h
      exact hne (by simp [h])
    rw [mem_image]
    exact ⟨T, mem_univ T, hTU⟩
  rw [isFourierSparse_iff, fourierSparsity_eq_card]
  calc (fourierSupport (affineIndicator V)).card
      ≤ (Finset.univ.image comb).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (Finset (Fin m))).card := card_image_le
    _ = 2 ^ m := by simp [Fintype.card_finset]

/-- Sum of two affine subspace indicators is `(2 ^ k₁ + 2 ^ k₂)`-Fourier-sparse. -/
theorem fourierSparsity_add_affineIndicator_le {n k₁ k₂ : ℕ}
    (V₁ V₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hV₁ : (V₁ : Set (Fin n → ZMod 2)).Nonempty)
    (hV₂ : (V₂ : Set (Fin n → ZMod 2)).Nonempty)
    (h₁ : n - Module.finrank (ZMod 2) V₁.direction = k₁)
    (h₂ : n - Module.finrank (ZMod 2) V₂.direction = k₂) :
    IsFourierSparse (2 ^ k₁ + 2 ^ k₂) (fun x ↦ affineIndicator V₁ x + affineIndicator V₂ x) := by
  have hsp1 := claim_2_4_affineIndicator_fourierSparse V₁ hV₁ h₁
  have hsp2 := claim_2_4_affineIndicator_fourierSparse V₂ hV₂ h₂
  rw [isFourierSparse_iff] at hsp1 hsp2 ⊢
  exact (fourierSparsity_add_le _ _).trans (Nat.add_le_add hsp1 hsp2)

/-! ### Theorem 2.5: Chernoff–Hoeffding Bound -/

/-- Finite-`PMF` specialization of **Theorem 2.5 (Chernoff–Hoeffding Bound, explicit constant
`C = 4`)**: for i.i.d. random variables on a finite probability space taking values in `[-a, a]`
with mean `μ`, and any `ε > 0`, `δ ∈ (0, 1/2]`, and `N ≥ 4 · a² · log(1 / δ) / ε²`, the
empirical average is strictly within `ε` of `μ` with probability at least `1 - δ`. -/
theorem thm_2_5_chernoff_hoeffding_pmf {α : Type*} [Fintype α]
    (p : PMF α) (X : α → ℝ) {a ε δ : ℝ}
    (ha : 0 ≤ a) (hX : ∀ b, |X b| ≤ a) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {N : ℕ} (hN : 4 * a ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi fun _ : Fin N ↦ p).toOuterMeasure
      {ω | |(∑ b, (p b).toReal * X b) - (∑ i : Fin N, X (ω i)) / (N : ℝ)| < ε}).toReal := by
  set q := Cslib.Probability.PMF.pi fun _ : Fin N ↦ p
  set μ := ∑ b, (p b).toReal * X b
  set good : Set (Fin N → α) := {ω | |μ - (∑ i : Fin N, X (ω i)) / (N : ℝ)| < ε}
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hX0 : ∀ b, X b = 0 := fun b ↦ abs_nonpos_iff.mp (hX b)
    have hgood : good = Set.univ := by
      ext ω
      simp [good, μ, hX0, hε]
    have hcompl : (q.toOuterMeasure goodᶜ).toReal = 0 := by
      rw [hgood, Set.compl_univ]
      simp
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q good
    linarith
  · let s : α → ℝ := fun b ↦ X b / a
    have hs : ∀ b, |s b| ≤ 1 := fun b ↦ by
      simp only [s, abs_div, abs_of_pos ha_pos]
      exact (div_le_one ha_pos).mpr (hX b)
    have hγ_pos : 0 < ε / a := div_pos hε ha_pos
    have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := N) p s hs
      (le_of_lt hγ_pos)
    have hbad_eq : goodᶜ =
        {ω : Fin N → α | ε / a ≤ |(∑ i : Fin N, s (ω i)) / (N : ℝ) - ∑ b, (p b).toReal * s b|} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good, not_lt]
      have halg : (∑ i : Fin N, s (ω i)) / (N : ℝ) - ∑ b, (p b).toReal * s b =
          ((∑ i : Fin N, X (ω i)) / (N : ℝ) - μ) / a := by
        simp only [s, μ, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        ring
      rw [halg, abs_div, abs_of_pos ha_pos, abs_sub_comm]
      exact (div_le_div_iff_of_pos_right ha_pos).symm
    have htail : (q.toOuterMeasure goodᶜ).toReal ≤
        2 * Real.exp (-((N : ℝ) * (ε / a) ^ 2) / 2) := by
      rw [hbad_eq]
      exact (ENNReal.le_ofReal_iff_toReal_le
        (Cslib.Probability.PMF.toOuterMeasure_ne_top q _) (by positivity)).mp hhoeff
    have h2le : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hlog2 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2le
    have hN_mul : 2 * Real.log (1 / δ) ≤ (N : ℝ) * (ε / a) ^ 2 / 2 := by
      have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
      have ha2 : (0 : ℝ) < a ^ 2 := sq_pos_of_pos ha_pos
      have h1 : 4 * a ^ 2 * Real.log (1 / δ) ≤ (N : ℝ) * ε ^ 2 :=
        (div_le_iff₀ hε2).mp hN
      have h2 : (N : ℝ) * (ε / a) ^ 2 / 2 = ((N : ℝ) * ε ^ 2) / (2 * a ^ 2) := by
        field_simp
      rw [h2, le_div_iff₀ (by positivity)]
      linarith
    have hexp_arg : -((N : ℝ) * (ε / a) ^ 2) / 2 ≤ Real.log (δ / 2) := by
      have hlog_eq : Real.log (δ / 2) = -(Real.log 2 + Real.log (1 / δ)) := by
        rw [Real.log_div (ne_of_gt hδ0) (by norm_num),
          Real.log_div one_ne_zero (ne_of_gt hδ0), Real.log_one, zero_sub]
        ring
      rw [hlog_eq]
      linarith
    have hexp_le : 2 * Real.exp (-((N : ℝ) * (ε / a) ^ 2) / 2) ≤ δ := by
      calc 2 * Real.exp (-((N : ℝ) * (ε / a) ^ 2) / 2)
          ≤ 2 * Real.exp (Real.log (δ / 2)) := by
            gcongr
        _ = 2 * (δ / 2) := by rw [Real.exp_log (by positivity)]
        _ = δ := by ring
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q good
    linarith

open scoped NNReal in
/-- **Theorem 2.5 (Chernoff–Hoeffding Bound, explicit constant `C = 8`)**: for `N ≥ 1`
independent bounded random variables `X_1, …, X_N` on an arbitrary probability space taking values
in `[-a, a]` with mean `μ`, and any `ε > 0`, `δ ∈ (0, 1/2]`, and
`N ≥ 8 · a² · log(1 / δ) / ε²`, the empirical average is strictly within `ε` of `μ` with
probability at least `1 - δ`. -/
theorem thm_2_5_chernoff_hoeffding_explicit {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {N : ℕ} (hN_pos : 0 < N) (X : Fin N → Ω → ℝ)
    {a μ ε δ : ℝ} (ha : 0 ≤ a) (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i ω, |X i ω| ≤ a) (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hN : 8 * a ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ ≤ (P {ω | |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| < ε}).toReal := by
  set good : Set Ω := {ω | |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| < ε}
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hX0 : ∀ i ω, X i ω = 0 := fun i ω ↦ abs_nonpos_iff.mp (hX i ω)
    have hμ0 : μ = 0 := by
      have hi0 := hmean ⟨0, hN_pos⟩
      have hfun : (fun ω ↦ X ⟨0, hN_pos⟩ ω) = 0 := funext (hX0 ⟨0, hN_pos⟩)
      rw [hfun] at hi0
      simpa using hi0.symm
    have hgood : good = Set.univ := by
      ext ω
      simp [good, hμ0, hX0, hε]
    rw [hgood, MeasureTheory.measure_univ]
    simp only [ENNReal.toReal_one]
    linarith
  · let Z : Fin N → Ω → ℝ := fun i ω ↦ X i ω - μ
    have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
      hindep.comp (fun _ r ↦ r - μ) (fun _ ↦ measurable_id.sub_const μ)
    let c : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩
    have hc_coe : (c : ℝ) = a ^ 2 := rfl
    have hc_eq : (‖a - -a‖₊ / 2 : ℝ≥0) ^ 2 = c := by
      apply NNReal.coe_injective
      have hnn : 0 ≤ a - -a := by linarith
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_of_nonneg hnn, hc_coe]
      ring
    have hZ_subG : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ProbabilityTheory.HasSubgaussianMGF (Z i) c P := by
      intro i _
      have hmem : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-a) a :=
        Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hX i ω)
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (hmeas i).aemeasurable hmem
      rw [hc_eq] at hsg
      simpa only [Z, hmean i] using hsg
    have hS_subG : ProbabilityTheory.HasSubgaussianMGF
        (fun ω ↦ ∑ i : Fin N, Z i ω) (∑ _i : Fin N, c) P :=
      ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hZ_indep hZ_subG
    have hpos := hS_subG.measure_ge_le (ε := (N : ℝ) * ε) (by positivity)
    have hneg := hS_subG.neg.measure_ge_le (ε := (N : ℝ) * ε) (by positivity)
    have hbad_sub : goodᶜ ⊆
        {ω | (N : ℝ) * ε ≤ ∑ i : Fin N, Z i ω} ∪
        {ω | (N : ℝ) * ε ≤ -(∑ i : Fin N, Z i ω)} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good, not_lt] at hω
      have hmul : (N : ℝ) * ε ≤ (N : ℝ) * |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| :=
        mul_le_mul_of_nonneg_left hω hN_real_pos.le
      have halg : (N : ℝ) * |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| = |∑ i : Fin N, Z i ω| := by
        have hsumZ : ∑ i : Fin N, Z i ω = (∑ i : Fin N, X i ω) - (N : ℝ) * μ := by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        calc (N : ℝ) * |μ - (∑ i : Fin N, X i ω) / (N : ℝ)|
            = |(N : ℝ)| * |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| := by
              rw [abs_of_pos hN_real_pos]
          _ = |(N : ℝ) * (μ - (∑ i : Fin N, X i ω) / (N : ℝ))| := (abs_mul _ _).symm
          _ = |((∑ i : Fin N, X i ω) - (N : ℝ) * μ)| := by
              rw [abs_sub_comm]
              congr 1
              field_simp [hN_real_pos.ne']
          _ = |∑ i : Fin N, Z i ω| := by rw [hsumZ]
      rw [halg] at hmul
      exact le_abs.mp hmul
    have hbad_le : P.real goodᶜ ≤
        2 * Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2))) := by
      have h1 : P.real goodᶜ ≤
          P.real {ω | (N : ℝ) * ε ≤ ∑ i : Fin N, Z i ω} +
          P.real {ω | (N : ℝ) * ε ≤ -(∑ i : Fin N, Z i ω)} :=
        (MeasureTheory.measureReal_mono hbad_sub).trans (MeasureTheory.measureReal_union_le _ _)
      have hneg' : P.real {ω | (N : ℝ) * ε ≤ -(∑ i : Fin N, Z i ω)} ≤
          Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2))) := by
        simpa [Pi.neg_apply, hc_coe] using hneg
      have hpos' : P.real {ω | (N : ℝ) * ε ≤ ∑ i : Fin N, Z i ω} ≤
          Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2))) := by
        simpa [hc_coe] using hpos
      linarith
    have h2le : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hlog2 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2le
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hlog2
    have hN4 : 4 * a ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ) := by
      have hnonneg : 0 ≤ 4 * a ^ 2 * Real.log (1 / δ) / ε ^ 2 := by positivity
      have hhalf : 8 * a ^ 2 * Real.log (1 / δ) / ε ^ 2 =
          2 * (4 * a ^ 2 * Real.log (1 / δ) / ε ^ 2) := by ring
      linarith
    have hexp_arg : -((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2)) ≤ Real.log (δ / 2) := by
      have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
      have ha2 : (0 : ℝ) < a ^ 2 := sq_pos_of_pos ha_pos
      have h1 : 4 * a ^ 2 * Real.log (1 / δ) ≤ (N : ℝ) * ε ^ 2 :=
        (div_le_iff₀ hε2).mp hN4
      have hdiv_eq : ((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2)) =
          ((N : ℝ) * ε ^ 2) / (2 * a ^ 2) := by
        field_simp [hN_real_pos.ne', ha_pos.ne']
      have h2 : 2 * Real.log (1 / δ) ≤ ((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2)) := by
        rw [hdiv_eq, le_div_iff₀ (by positivity)]
        linarith
      have hlog_eq : Real.log (δ / 2) = -(Real.log 2 + Real.log (1 / δ)) := by
        rw [Real.log_div (ne_of_gt hδ0) (by norm_num),
          Real.log_div one_ne_zero (ne_of_gt hδ0), Real.log_one, zero_sub]
        ring
      rw [hlog_eq, neg_div]
      linarith
    have hexp_le : 2 * Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2))) ≤ δ := by
      calc 2 * Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ((N : ℝ) * a ^ 2)))
          ≤ 2 * Real.exp (Real.log (δ / 2)) := by gcongr
        _ = 2 * (δ / 2) := by rw [Real.exp_log (by positivity)]
        _ = δ := by ring
    have hgood_meas : MeasurableSet good := by
      have hm_sum : Measurable (fun ω ↦ ∑ i : Fin N, X i ω) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i
      have hm_abs : Measurable (fun ω ↦ |μ - (∑ i : Fin N, X i ω) / (N : ℝ)|) :=
        continuous_abs.measurable.comp (measurable_const.sub (hm_sum.div_const _))
      exact measurableSet_Iio.preimage hm_abs
    have hcompl_eq : P.real goodᶜ = 1 - P.real good := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        MeasureTheory.prob_compl_eq_one_sub hgood_meas,
        ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    rw [← MeasureTheory.measureReal_def]
    linarith

/-- **Theorem 2.5 (Chernoff–Hoeffding Bound)**: existential universal constant form matching
Haviv–Regev (CCC 2015), Theorem 2.5, on an arbitrary probability space. -/
theorem thm_2_5_chernoff_hoeffding.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      {N : ℕ}, 0 < N → ∀ (X : Fin N → Ω → ℝ) {a μ ε δ : ℝ},
      0 ≤ a → (∀ i, Measurable (X i)) →
      ProbabilityTheory.iIndepFun X P → (∀ i ω, |X i ω| ≤ a) →
      (∀ i, ∫ ω, X i ω ∂P = μ) → 0 < ε → 0 < δ → δ ≤ 1 / 2 →
      C * a ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ) →
      1 - δ ≤ (P {ω | |μ - (∑ i : Fin N, X i ω) / (N : ℝ)| < ε}).toReal :=
  ⟨8, by norm_num, fun P _ _ hN_pos X _ _ _ _ ha hmeas hindep hX hmean hε hδ0 hδ1 hN ↦
    thm_2_5_chernoff_hoeffding_explicit P hN_pos X ha hmeas hindep hX hmean hε hδ0 hδ1 hN⟩

end Papers.lipics_ccc_2015_58
