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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.lipics_ccc_2015_58.Prelims
import Papers.lipics_ccc_2015_58.SubspaceRestriction
import Papers.lipics_ccc_2015_58.Learning
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Testing Booleanity Upper Bound for Haviv–Regev (CCC 2015)

Formalization of Section 4.1 (Theorem 1.3) of Ishay Haviv and Oded Regev, *The List-Decoding Size
of Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main results

* `Papers.«lipics-ccc-2015-58».thm_1_3_testing_upper_bound_explicit`: explicit `25000 · k · log₂² k`
  non-adaptive one-sided error Booleanity tester for `k`-Fourier-sparse functions (`2 ≤ k`).
* `Papers.«lipics-ccc-2015-58».thm_1_3_testing_upper_bound`: Theorem 1.3 existential constant
  form (`O(k · log² k)` queries for `2 ≤ k`).
* `Papers.«lipics-ccc-2015-58».thm_1_3_testing_upper_bound_all`,
  `Papers.«lipics-ccc-2015-58».thm_1_3_testing_upper_bound_general`: all-`k` extension (`k : ℕ`)
  with `q ≤ C · k · log₂² k + 4` queries (`4` uniform random queries for `k ≤ 1`).
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open Cslib Cslib.BitString
open PaperLib.BooleanFunction

/-! ### Elementary helper lemmas -/

private theorem logb_two_ge_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hk2

private theorem bitStringZModEquiv_applyF2Linear {m n : ℕ}
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (y : Fin m → Bool) :
    bitStringZModEquiv (applyF2Linear A y) = A (bitStringZModEquiv y) := by
  ext i
  rw [bitStringZModEquiv_apply, applyF2Linear_apply, boolToZModVal_zmodToBoolVal]

private theorem rejectProb_uniformOfFintype_ge {n q : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (T : NonAdaptiveTester n q R)
    (hcoins : T.coins = Cslib.Probability.PMF.uniformOfFintype R)
    {f : (Fin n → Bool) → ℝ} {p : ℝ}
    (hcard : p * (Fintype.card R : ℝ) ≤
      (((Finset.univ : Finset R).filter fun r ↦
        T.decide r (fun i ↦ f (T.queries r i)) = false).card : ℝ)) :
    p ≤ T.rejectProb f := by
  classical
  rw [T.rejectProb_eq_sum]
  have hterm : ∀ r : R, (T.coins r).toReal = 1 / (Fintype.card R : ℝ) := by
    intro r
    rw [hcoins, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
  have hsum :
      ∑ r ∈ Finset.univ.filter (fun r ↦ T.decide r (fun i ↦ f (T.queries r i)) = false),
        (T.coins r).toReal =
      (((Finset.univ : Finset R).filter fun r ↦
        T.decide r (fun i ↦ f (T.queries r i)) = false).card : ℝ) / (Fintype.card R : ℝ) := by
    rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact hcard

/-! ### Subspace restriction tester (`2 ≤ k`, `1 ≤ n`) -/

private noncomputable def subspaceEmbed {n r : ℕ}
    (V : {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r}) :
    (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  V.1.subtype.comp
    (LinearEquiv.ofFinrankEq (Fin r → ZMod 2) V.1
      (by rw [Module.finrank_fin_fun, (mem_subspacesOfDim.mp V.2)])).toLinearMap

private theorem subspaceEmbed_range {n r : ℕ}
    (V : {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r}) :
    LinearMap.range (subspaceEmbed V) = V.1 := by
  rw [subspaceEmbed, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

private noncomputable def subspaceBooleanTester (n r k q : ℕ) (hrn : r ≤ n) :
    NonAdaptiveTester n q
      ({V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r} ×
        (Fin q → Fin r → Bool)) where
  coins :=
    let _ : Nonempty {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r} :=
      ⟨⟨(subspacesOfDim_nonempty hrn).choose, (subspacesOfDim_nonempty hrn).choose_spec⟩⟩
    Cslib.Probability.PMF.uniformOfFintype _
  queries p i := applyF2Linear (subspaceEmbed p.1) (p.2 i)
  decide p ans := by
    classical
    exact decide (∃ g : (Fin r → Bool) → Bool,
      IsFourierSparse k (boolToRealFn g) ∧ ∀ i : Fin q, boolToRealFn g (p.2 i) = ans i)

private theorem subspaceBooleanTester_complete {n r k q : ℕ}
    (hrn : r ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hb : IsBooleanValued f) :
    (subspaceBooleanTester n r k q hrn).acceptProb f = 1 := by
  let _ : Nonempty {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r} :=
    ⟨⟨(subspacesOfDim_nonempty hrn).choose, (subspacesOfDim_nonempty hrn).choose_spec⟩⟩
  rw [NonAdaptiveTester.acceptProb_eq_one_iff]
  intro ⟨V, ys⟩ _
  let gV : (Fin r → Bool) → ℝ := fun y ↦ f (applyF2Linear (subspaceEmbed V) y)
  have hgV_sp : IsFourierSparse k gV := by
    rw [isFourierSparse_iff] at hf ⊢
    exact (fourierSparsity_comp_applyF2Linear_le (subspaceEmbed V) f).trans hf
  have hgV_b : IsBooleanValued gV := isBooleanValued_iff.mpr fun y ↦ (isBooleanValued_iff.mp hb) _
  obtain ⟨g, hg⟩ := exists_boolToRealFn_of_isBooleanValued hgV_b
  have hdec : ∃ g' : (Fin r → Bool) → Bool,
      IsFourierSparse k (boolToRealFn g') ∧
        ∀ i : Fin q, boolToRealFn g' (ys i) = f (applyF2Linear (subspaceEmbed V) (ys i)) := by
    refine ⟨g, ?_, fun i ↦ ?_⟩
    · rwa [hg]
    · exact congrFun hg (ys i)
  classical
  simp only [subspaceBooleanTester, decide_eq_true_eq]
  exact hdec

private theorem nonBoolean_subspace_lift {n r : ℕ}
    {f : (Fin n → Bool) → ℝ}
    (V : {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r})
    (hV : NonBooleanOnSubspace f V.1) :
    ¬ IsBooleanValued (fun y ↦ f (applyF2Linear (subspaceEmbed V) y)) := by
  rcases nonBooleanOnSubspace_iff.mp hV with ⟨x, hxV, hx0, hx1⟩
  have hxrange : bitStringZModEquiv x ∈ LinearMap.range (subspaceEmbed V) := by
    rw [subspaceEmbed_range]
    exact hxV
  rcases LinearMap.mem_range.mp hxrange with ⟨u, hu⟩
  let y : Fin r → Bool := bitStringZModEquiv.symm u
  have hy : applyF2Linear (subspaceEmbed V) y = x := by
    apply bitStringZModEquiv.injective
    rw [bitStringZModEquiv_applyF2Linear]
    simpa [y] using hu
  rw [isBooleanValued_iff, not_forall]
  refine ⟨y, ?_⟩
  simp only [hy, not_or]
  exact ⟨hx0, hx1⟩

private theorem subspaceBooleanTester_sound {n r k q : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k)
    (hr_cond : r = n ∨ Real.logb 2 ((((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (1 / 100)) ≤ (r : ℝ))
    (hq : (2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ))
    {f : (Fin n → Bool) → ℝ} (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f) :
    (9 / 10 : ℝ) ≤ (subspaceBooleanTester n r k q hrn).rejectProb f := by
  classical
  let S := {V : Submodule (ZMod 2) (Fin n → ZMod 2) // V ∈ subspacesOfDim n r}
  let Y := Fin q → Fin r → Bool
  let _ : Nonempty S :=
    ⟨⟨(subspacesOfDim_nonempty hrn).choose, (subspacesOfDim_nonempty hrn).choose_spec⟩⟩
  let goodS : Finset S := Finset.univ.filter fun V ↦ NonBooleanOnSubspace f V.1
  have hS_card : Fintype.card S = (subspacesOfDim n r).card := by
    rw [Fintype.card_coe]
  have hgoodS_card : goodS.card =
      ((subspacesOfDim n r).filter fun V ↦ NonBooleanOnSubspace f V).card := by
    refine Finset.card_bij' (fun V _ ↦ V.1)
      (fun V hV ↦ ⟨V, (Finset.mem_filter.mp hV).1⟩) ?_ ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_filter] at hV ⊢
      exact ⟨V.2, hV.2⟩
    · intro V hV
      rw [Finset.mem_filter] at hV ⊢
      exact ⟨Finset.mem_univ _, hV.2⟩
    · intro ⟨V, _⟩ _; rfl
    · intro V _; rfl
  have hgoodS_frac : (99 / 100 : ℝ) * (Fintype.card S : ℝ) ≤ (goodS.card : ℝ) := by
    have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← le_div_iff₀ hSpos]
    rw [hS_card, hgoodS_card]
    rcases hr_cond with rfl | hrlog
    · have hfilt : (subspacesOfDim r r).filter (fun V ↦ NonBooleanOnSubspace f V) =
          subspacesOfDim r r := by
        rw [subspacesOfDim_self, Finset.filter_eq_self]
        intro V hV
        rw [Finset.mem_singleton] at hV
        subst hV
        exact nonBooleanOnSubspace_top_iff.mpr hnb
      rw [hfilt, div_self (by exact_mod_cast (subspacesOfDim_nonempty le_rfl).card_pos.ne')]
      norm_num
    · have hlem := lemma_4_1_random_subspace_nonBoolean hf hnb hrn
        (by norm_num : (0 : ℝ) < 1 / 100) hrlog
      have hfc :
          @Finset.filter _ (fun V ↦ NonBooleanOnSubspace f V)
              (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r) =
            (subspacesOfDim n r).filter (fun V ↦ NonBooleanOnSubspace f V) :=
        Finset.filter_congr_decidable _ _ _
      rw [hfc] at hlem
      linarith
  let goodY (V : S) : Finset Y :=
    Finset.univ.filter fun ys ↦
      (subspaceBooleanTester n r k q hrn).decide (V, ys)
        (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries (V, ys) i)) = false
  have hgoodY_frac : ∀ V ∈ goodS, (99 / 100 : ℝ) * (Fintype.card Y : ℝ) ≤ ((goodY V).card : ℝ) := by
    intro V hV
    rw [Finset.mem_filter] at hV
    let gV : (Fin r → Bool) → ℝ := fun y ↦ f (applyF2Linear (subspaceEmbed V) y)
    have hgV_sp : IsFourierSparse k gV := by
      rw [isFourierSparse_iff] at hf ⊢
      exact (fourierSparsity_comp_applyF2Linear_le (subspaceEmbed V) f).trans hf
    have hgV_nb : ¬ IsBooleanValued gV := nonBoolean_subspace_lift V hV.2
    let badY : Finset Y :=
      Finset.univ.filter fun ys ↦
        (subspaceBooleanTester n r k q hrn).decide (V, ys)
          (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries (V, ys) i)) = true
    have hbad_sub : badY ⊆ Finset.univ.filter fun ys : Y ↦
        ∃ g ∈ sparseBooleanFns r k,
          boolToRealFn g ≠ gV ∧ ∀ i : Fin q, boolToRealFn g (ys i) = gV (ys i) := by
      intro ys hys
      simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and, subspaceBooleanTester,
        decide_eq_true_eq] at hys ⊢
      obtain ⟨g, hg_sp, hg_agree⟩ := hys
      refine ⟨g, mem_sparseBooleanFns.mpr hg_sp, ?_, hg_agree⟩
      intro heq
      apply hgV_nb
      rw [← heq]
      exact isBooleanValued_boolToRealFn g
    have hY_card : ((2 : ℝ) ^ r) ^ q = (Fintype.card Y : ℝ) := by
      have hnat : (2 ^ r) ^ q = Fintype.card Y := by
        simp [Y, Fintype.card_bool]
      exact_mod_cast hnat
    have hbad_le : ((badY.card : ℝ) / (Fintype.card Y : ℝ)) ≤ 1 / 100 := by
      have hc1 : (badY.card : ℝ) ≤
          (((Finset.univ : Finset Y).filter fun ys ↦
            ∃ g ∈ sparseBooleanFns r k,
              boolToRealFn g ≠ gV ∧ ∀ i : Fin q, boolToRealFn g (ys i) = gV (ys i)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
      have h35 := thm_3_5_learning_elimination_explicit hr1 hk hgV_sp hq
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one hk
      have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hexp : -(94 : ℝ) * (r : ℝ) * Real.logb 2 (k : ℝ) ≤ (-7 : ℝ) := by nlinarith
      have hpow : (2 : ℝ) ^ (-(94 : ℝ) * (r : ℝ) * Real.logb 2 (k : ℝ)) ≤ (1 / 100 : ℝ) := by
        calc (2 : ℝ) ^ (-(94 : ℝ) * (r : ℝ) * Real.logb 2 (k : ℝ))
            ≤ (2 : ℝ) ^ (-7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 / 128 := by
              rw [show (-7 : ℝ) = ((-7 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
              norm_num
          _ ≤ 1 / 100 := by norm_num
      have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
      have hc2 : (badY.card : ℝ) / (Fintype.card Y : ℝ) ≤
          (2 : ℝ) ^ (-(94 : ℝ) * (r : ℝ) * Real.logb 2 (k : ℝ)) := by
        calc (badY.card : ℝ) / (Fintype.card Y : ℝ)
            ≤ (((Finset.univ : Finset Y).filter fun ys ↦
                ∃ g ∈ sparseBooleanFns r k,
                  boolToRealFn g ≠ gV ∧
                    ∀ i : Fin q, boolToRealFn g (ys i) = gV (ys i)).card : ℝ) /
                ((2 : ℝ) ^ r) ^ q := by
              rw [hY_card]
              exact div_le_div_of_nonneg_right hc1 hYpos.le
          _ ≤ (2 : ℝ) ^ (-(94 : ℝ) * (r : ℝ) * Real.logb 2 (k : ℝ)) := h35
      exact hc2.trans hpow
    have hcomp : (goodY V).card + badY.card = Fintype.card Y := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Y))
        (fun ys ↦ (subspaceBooleanTester n r k q hrn).decide (V, ys)
          (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries (V, ys) i)) = true)
      have hfalse : Finset.univ.filter (fun ys : Y ↦
          ¬ ((subspaceBooleanTester n r k q hrn).decide (V, ys)
            (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries (V, ys) i)) = true)) =
            goodY V := by
        ext ys
        simp [goodY, Bool.not_eq_true]
      have htrue : Finset.univ.filter (fun ys : Y ↦
          (subspaceBooleanTester n r k q hrn).decide (V, ys)
            (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries (V, ys) i)) = true) =
            badY := rfl
      rw [hfalse, htrue, Finset.card_univ] at hpart
      omega
    have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    have hbad_mul : (badY.card : ℝ) ≤ (1 / 100 : ℝ) * (Fintype.card Y : ℝ) :=
      (div_le_iff₀ hYpos).mp hbad_le
    have hcomp_real : ((goodY V).card : ℝ) + (badY.card : ℝ) = (Fintype.card Y : ℝ) := by
      exact_mod_cast hcomp
    linarith
  have hsub : (goodS.sigma goodY).image (fun p ↦ (p.1, p.2)) ⊆
      Finset.univ.filter fun p : S × Y ↦
        (subspaceBooleanTester n r k q hrn).decide p
          (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries p i)) = false := by
    intro ⟨V, ys⟩ hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨⟨V', ys'⟩, hmem, heq⟩
    have hVeq : V' = V := congrArg Prod.fst heq
    have hyeq : ys' = ys := congrArg Prod.snd heq
    subst hVeq hyeq
    rw [Finset.mem_sigma] at hmem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hmem.2).2
  have hinj : Function.Injective (fun p : Σ _ : S, Y ↦ (p.1, p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases h
    rfl
  have hcard_ge : (9 / 10 : ℝ) * (Fintype.card (S × Y) : ℝ) ≤
      (((Finset.univ : Finset (S × Y)).filter fun p ↦
        (subspaceBooleanTester n r k q hrn).decide p
          (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries p i)) = false).card : ℝ) := by
    have hcard_sigma : (goodS.sigma goodY).card ≤
        ((Finset.univ : Finset (S × Y)).filter fun p ↦
          (subspaceBooleanTester n r k q hrn).decide p
            (fun i ↦ f ((subspaceBooleanTester n r k q hrn).queries p i)) = false).card := by
      calc (goodS.sigma goodY).card
          = ((goodS.sigma goodY).image (fun p ↦ (p.1, p.2))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsigma_real : (9 / 10 : ℝ) * (Fintype.card (S × Y) : ℝ) ≤
        ((goodS.sigma goodY).card : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul]
      calc (9 / 10 : ℝ) * ((Fintype.card S : ℝ) * (Fintype.card Y : ℝ))
          ≤ ((99 / 100 : ℝ) * (99 / 100 : ℝ)) *
              ((Fintype.card S : ℝ) * (Fintype.card Y : ℝ)) := by
            have : (0 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card Y : ℝ) := by positivity
            nlinarith
        _ = ((99 / 100 : ℝ) * (Fintype.card S : ℝ)) *
              ((99 / 100 : ℝ) * (Fintype.card Y : ℝ)) := by
            ring
        _ ≤ (goodS.card : ℝ) * ((99 / 100 : ℝ) * (Fintype.card Y : ℝ)) := by
            gcongr
        _ = ∑ _V ∈ goodS, (99 / 100 : ℝ) * (Fintype.card Y : ℝ) := by simp
        _ ≤ ∑ V ∈ goodS, ((goodY V).card : ℝ) := Finset.sum_le_sum hgoodY_frac
    exact hsigma_real.trans (Nat.cast_le.mpr hcard_sigma)
  exact rejectProb_uniformOfFintype_ge (subspaceBooleanTester n r k q hrn) rfl hcard_ge

/-! ### Main theorems (Theorem 1.3) -/

/-- **Theorem 1.3 (explicit constant `C = 25000`)**: for all `n` and `k ≥ 2`, there is a
non-adaptive one-sided error Booleanity tester for `k`-Fourier-sparse functions on `n` variables
making `q ≤ 25000 · k · log₂² k` queries with rejection probability at least `9 / 10`. -/
theorem thm_1_3_testing_upper_bound_explicit (n k : ℕ) (hk : 2 ≤ k) :
    ∃ (q : ℕ) (R : Type) (_ : Fintype R) (T : NonAdaptiveTester n q R),
      (q : ℝ) ≤ (25000 : ℝ) * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 ∧
      T.IsOneSidedBooleanityTester k (9 / 10) := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := logb_two_ge_one hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let T : NonAdaptiveTester 0 1 Unit :=
      { coins := PMF.pure ()
        queries := fun _ _ i ↦ Fin.elim0 i
        decide := fun _ ans ↦ decide (ans 0 = 0 ∨ ans 0 = 1) }
    refine ⟨1, Unit, inferInstance, T, ?_, ?_⟩
    · norm_num
      nlinarith [sq_nonneg (Real.logb 2 (k : ℝ) - 1)]
    · rw [NonAdaptiveTester.isOneSidedBooleanityTester_iff]
      refine ⟨?_, ?_⟩
      · intro f _ hb
        rw [NonAdaptiveTester.acceptProb_eq_one_iff]
        intro () _
        simp only [T, decide_eq_true_eq]
        exact (isBooleanValued_iff.mp hb) _
      · intro f _ hnb
        have hall : ∀ x : Fin 0 → Bool, x = fun i ↦ Fin.elim0 i :=
          fun x ↦ funext fun i ↦ Fin.elim0 i
        have hx0 : f (fun i ↦ Fin.elim0 i) ≠ 0 ∧ f (fun i ↦ Fin.elim0 i) ≠ 1 := by
          by_contra h
          push Not at h
          apply hnb
          rw [isBooleanValued_iff]
          intro x
          rw [hall x]
          by_cases h0 : f (fun i ↦ Fin.elim0 i) = 0
          · exact Or.inl h0
          · exact Or.inr (h h0)
        have hdec : T.decide () (fun i ↦ f (T.queries () i)) = false := by
          simp only [T, decide_eq_false_iff_not, not_or]
          exact hx0
        rw [NonAdaptiveTester.rejectProb_eq_sum]
        have hfilt : (Finset.univ.filter fun r : Unit ↦
            T.decide r (fun i ↦ f (T.queries r i)) = false) = {()} := by
          ext r
          cases r
          simp [hdec]
        rw [hfilt, Finset.sum_singleton]
        simp [T]
        norm_num
  · let L : ℝ := ((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2
    let r : ℕ := min n (Nat.ceil (Real.logb 2 (100 * L)))
    have hL_ge : (4 : ℝ) ≤ L := by
      dsimp only [L]
      nlinarith
    have h100L_gt : (2 : ℝ) < 100 * L := by linarith
    have hlog_pos : (1 : ℝ) < Real.logb 2 (100 * L) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) h100L_gt
    have hceil_ge : 1 ≤ Nat.ceil (Real.logb 2 (100 * L)) :=
      Nat.one_le_ceil_iff.mpr (by linarith)
    have hr1 : 1 ≤ r := le_min hn hceil_ge
    have hrn : r ≤ n := min_le_left _ _
    have hr_cond : r = n ∨ Real.logb 2 (L / (1 / 100)) ≤ (r : ℝ) := by
      by_cases hle : n ≤ Nat.ceil (Real.logb 2 (100 * L))
      · left
        exact min_eq_left hle
      · right
        have hr_eq : r = Nat.ceil (Real.logb 2 (100 * L)) := min_eq_right (le_of_not_ge hle)
        rw [hr_eq, show L / (1 / 100) = 100 * L by ring]
        exact Nat.le_ceil _
    have hr_le_real : (r : ℝ) ≤ 10 * Real.logb 2 (k : ℝ) := by
      have h1 : (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (100 * L)) : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      have h2 : (Nat.ceil (Real.logb 2 (100 * L)) : ℝ) < Real.logb 2 (100 * L) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hL_le : 100 * L ≤ (2 : ℝ) ^ 7 * (k : ℝ) ^ 2 := by
        dsimp only [L]
        have hkk : (k : ℝ) ^ 2 + (k : ℝ) + 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hlog_le : Real.logb 2 (100 * L) ≤ 7 + 2 * Real.logb 2 (k : ℝ) := by
        have hlog1_le : Real.logb 2 (100 * L) ≤ Real.logb 2 ((2 : ℝ) ^ 7 * (k : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hL_le
        have hlog_mul : Real.logb 2 ((2 : ℝ) ^ 7 * (k : ℝ) ^ 2) =
            Real.logb 2 ((2 : ℝ) ^ 7) + Real.logb 2 ((k : ℝ) ^ 2) :=
          Real.logb_mul (by positivity) (by positivity)
        have hlog_2 : Real.logb 2 ((2 : ℝ) ^ 7) = 7 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        have hlog_k : Real.logb 2 ((k : ℝ) ^ 2) = 2 * Real.logb 2 (k : ℝ) := by
          rw [Real.logb_pow]
          norm_num
        linarith
      linarith
    let q : ℕ := Nat.ceil ((2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ))
    have hq_ge : (2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
    have hq_le : (q : ℝ) ≤ (25000 : ℝ) * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 := by
      have hq_lt : (q : ℝ) < (2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hr_mul : (2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ) ≤
          20000 * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 := by
        have hkl : 0 ≤ (k : ℝ) * Real.logb 2 (k : ℝ) := by positivity
        calc (2000 : ℝ) * (r : ℝ) * (k : ℝ) * Real.logb 2 (k : ℝ)
            = 2000 * (r : ℝ) * ((k : ℝ) * Real.logb 2 (k : ℝ)) := by ring
          _ ≤ 2000 * (10 * Real.logb 2 (k : ℝ)) * ((k : ℝ) * Real.logb 2 (k : ℝ)) := by
              gcongr
          _ = 20000 * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 := by ring
      have hone_le : (1 : ℝ) ≤ 5000 * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 := by
        have hsq : (1 : ℝ) ≤ (Real.logb 2 (k : ℝ)) ^ 2 := by nlinarith
        nlinarith
      linarith
    refine ⟨q, _, inferInstance, subspaceBooleanTester n r k q hrn, hq_le, ?_⟩
    rw [NonAdaptiveTester.isOneSidedBooleanityTester_iff]
    exact ⟨fun f hf hb ↦ subspaceBooleanTester_complete hrn hf hb,
      fun f hf hnb ↦ subspaceBooleanTester_sound hr1 hrn hk hr_cond hq_ge hf hnb⟩

/-- **Theorem 1.3**: there exists a universal constant `C > 0` such that for all `k ≥ 2` and
all `n`, `k`-Fourier-sparse functions on `n` variables admit a non-adaptive one-sided error
Booleanity tester making at most `C · k · log₂² k` queries with rejection probability `9 / 10`. -/
theorem thm_1_3_testing_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ), 2 ≤ k →
      ∃ q : ℕ, (q : ℝ) ≤ C * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 ∧
      ∃ (R : Type) (_ : Fintype R) (T : NonAdaptiveTester n q R),
        T.IsOneSidedBooleanityTester k (9 / 10) := by
  refine ⟨25000, by norm_num, fun k n hk ↦ ?_⟩
  obtain ⟨q, R, instR, T, hq, hT⟩ := thm_1_3_testing_upper_bound_explicit n k hk
  exact ⟨q, hq, R, instR, T, hT⟩

/-! ### All-`k` extension (`k ≤ 1`) -/

private theorem eq_zero_of_isFourierSparse_zero {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse 0 f) : f = 0 := by
  rw [isFourierSparse_iff] at hf
  have hsupp : fourierSupport f = ∅ := by
    rw [← Finset.card_eq_zero]
    exact Nat.eq_zero_of_le_zero hf
  funext x
  rw [← sum_fourierCoeff_mul_chi f x]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have h0 : fourierCoeff f S = 0 := by
    by_contra hne
    have hmem : S ∈ fourierSupport f := mem_fourierSupport.mpr hne
    rw [hsupp] at hmem
    exact Finset.notMem_empty S hmem
  rw [h0, zero_mul]

private theorem card_chi_eq_of_ne_empty {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ ∅)
    (v : ℝ) (hv : v = 1 ∨ v = -1) :
    ((Finset.univ : Finset (Fin n → Bool)).filter fun x ↦ chi ℝ S x = v).card =
      2 ^ (n - 1) := by
  classical
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x i ↦ if i = j then !x i else x i
  have hflip_inv : Function.Involutive flip := by
    intro x
    ext i
    simp only [flip]
    split_ifs <;> simp
  have hchi_flip : ∀ x : Fin n → Bool, chi ℝ S (flip x) = -chi ℝ S x := by
    intro x
    have hpar : parityOn S (flip x) = !parityOn S x := by
      simp only [parityOn]
      have hcount : (S.filter fun i ↦ flip x i).card =
          if x j then (S.filter fun i ↦ x i).card - 1 else (S.filter fun i ↦ x i).card + 1 := by
        have hdisj1 : S.filter (fun i ↦ flip x i) =
            if x j then (S.filter fun i ↦ x i).erase j else insert j (S.filter fun i ↦ x i) := by
          ext i
          simp only [Finset.mem_filter, flip]
          by_cases hij : i = j
          · subst hij
            cases hxj : x i <;> simp [hj, hxj]
          · cases hxj : x j <;> simp [hij]
        rw [hdisj1]
        cases hxj : x j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          simp [hxj]
        · simp only [↓reduceIte]
          rw [Finset.card_erase_of_mem]
          simp [hj, hxj]
      rw [hcount]
      cases hxj : x j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (S.filter fun i ↦ x i).card with hm | hm <;>
          simp [Nat.add_mod, hm]
      · have hpos : 1 ≤ (S.filter fun i ↦ x i).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hxj⟩⟩
        simp only [↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one ((S.filter fun i ↦ x i).card - 1) with hm | hm
        · have hm' : (S.filter fun i ↦ x i).card % 2 = 1 := by omega
          simp [hm, hm']
        · have hm' : (S.filter fun i ↦ x i).card % 2 = 0 := by omega
          simp [hm, hm']
    rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, hpar]
    cases parityOn S x <;> simp [signVal]
  let posSet := (Finset.univ : Finset (Fin n → Bool)).filter fun x ↦ chi ℝ S x = 1
  let negSet := (Finset.univ : Finset (Fin n → Bool)).filter fun x ↦ chi ℝ S x = -1
  have hbij : posSet.card = negSet.card := by
    refine Finset.card_bij' (fun x _ ↦ flip x) (fun x _ ↦ flip x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hchi_flip, hx.2]⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hchi_flip, hx.2]; ring⟩
    · intro x _; exact hflip_inv x
    · intro x _; exact hflip_inv x
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    linarith
  have hunion : posSet ∪ negSet = Finset.univ := by
    ext x
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rw [chi_eq_signVal_parityOn]
    cases parityOn S x <;> simp [signVal]
  have hsum : posSet.card + negSet.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hn1 : 1 ≤ n := by
    have : 0 < n := Fin.pos j
    omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [h2n] at hsum
  rcases hv with rfl | rfl
  · change posSet.card = 2 ^ (n - 1)
    omega
  · change negSet.card = 2 ^ (n - 1)
    omega

private noncomputable def fourUniformTester (n : ℕ) :
    NonAdaptiveTester n 4 (Fin 4 → Fin n → Bool) where
  coins := Cslib.Probability.PMF.uniformOfFintype _
  queries xs i := xs i
  decide _ ans := by
    classical
    exact decide (∀ i : Fin 4, ans i = 0 ∨ ans i = 1)

private theorem fourUniformTester_isTester_one (n : ℕ) :
    (fourUniformTester n).IsOneSidedBooleanityTester 1 (9 / 10) := by
  classical
  rw [NonAdaptiveTester.isOneSidedBooleanityTester_iff]
  refine ⟨fun f _ hb ↦ ?_, fun f hf hnb ↦ ?_⟩
  · rw [NonAdaptiveTester.acceptProb_eq_one_iff]
    intro xs _
    simp only [fourUniformTester, decide_eq_true_eq]
    intro i
    exact (isBooleanValued_iff.mp hb) (xs i)
  · rw [isFourierSparse_iff] at hf
    change (fourierSupport f).card ≤ 1 at hf
    have hcard_pos : (fourierSupport f).card = 1 := by
      have h0 : (fourierSupport f).card ≠ 0 := by
        intro hzero
        apply hnb
        have hf0 : f = 0 := by
          apply eq_zero_of_isFourierSparse_zero
          rw [isFourierSparse_iff]
          change (fourierSupport f).card ≤ 0
          omega
        rw [hf0, isBooleanValued_iff]
        intro _; left; rfl
      omega
    obtain ⟨S, hS_eq⟩ := Finset.card_eq_one.mp hcard_pos
    let c := fourierCoeff f S
    have hc_ne : c ≠ 0 := by
      rw [← mem_fourierSupport, hS_eq]
      exact Finset.mem_singleton_self S
    have hf_eq : ∀ x : Fin n → Bool, f x = c * chi ℝ S x := by
      intro x
      rw [← sum_fourierCoeff_mul_chi f x]
      refine Finset.sum_eq_single S (fun T _ hTS ↦ ?_) (fun h ↦ absurd (Finset.mem_univ S) h)
      have hT0 : fourierCoeff f T = 0 := by
        by_contra hne
        have hmem : T ∈ fourierSupport f := mem_fourierSupport.mpr hne
        rw [hS_eq, Finset.mem_singleton] at hmem
        exact hTS hmem
      rw [hT0, zero_mul]
    have hall_nonbool : (∀ x, f x ≠ 0 ∧ f x ≠ 1) →
        (9 / 10 : ℝ) ≤ (fourUniformTester n).rejectProb f := by
      intro hnb_all
      refine rejectProb_uniformOfFintype_ge (fourUniformTester n) rfl ?_
      have hfilt : (Finset.univ : Finset (Fin 4 → Fin n → Bool)).filter (fun xs ↦
          (fourUniformTester n).decide xs
            (fun i ↦ f ((fourUniformTester n).queries xs i)) = false) = Finset.univ := by
        ext xs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, fourUniformTester,
          decide_eq_false_iff_not, not_forall, not_or]
        exact ⟨0, hnb_all (xs 0)⟩
      rw [hfilt, Finset.card_univ]
      have hnonneg : (0 : ℝ) ≤ (Fintype.card (Fin 4 → Fin n → Bool) : ℝ) := by positivity
      linarith
    by_cases hc1 : c = 1 ∨ c = -1
    · by_cases hSem : S = ∅
      · subst hSem
        rcases hc1 with hc_eq | hc_eq
        · exfalso
          apply hnb
          rw [isBooleanValued_iff]
          intro x
          right
          simpa [chi_empty, hc_eq] using hf_eq x
        · refine hall_nonbool fun x ↦ ?_
          have hx : f x = -1 := by simpa [chi_empty, hc_eq] using hf_eq x
          rw [hx]
          constructor <;> norm_num
      · have hn1 : 1 ≤ n := by
          obtain ⟨j, _⟩ := Finset.nonempty_iff_ne_empty.mpr hSem
          exact Nat.succ_le_of_lt (Fin.pos j)
        let goodPts := (Finset.univ : Finset (Fin n → Bool)).filter fun x ↦ f x = 1
        have hgoodPts_card : goodPts.card = 2 ^ (n - 1) := by
          have hfc : goodPts =
              (Finset.univ : Finset (Fin n → Bool)).filter fun x ↦ chi ℝ S x = c := by
            ext x
            rcases hc1 with hc_eq | hc_eq <;> simp [goodPts, hf_eq x, hc_eq, neg_eq_iff_eq_neg]
          rw [hfc]
          exact card_chi_eq_of_ne_empty hSem c hc1
        let accSet := (Finset.univ : Finset (Fin 4 → Fin n → Bool)).filter fun xs ↦
          (fourUniformTester n).decide xs
            (fun i ↦ f ((fourUniformTester n).queries xs i)) = true
        have hacc_eq : accSet = Fintype.piFinset fun _ : Fin 4 ↦ goodPts := by
          ext xs
          simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and, fourUniformTester,
            decide_eq_true_eq, Fintype.mem_piFinset, goodPts]
          constructor
          · intro h i
            rcases h i with h0 | h1
            · exfalso
              have hfx := hf_eq (xs i)
              rw [chi_eq_signVal_parityOn] at hfx
              rcases hc1 with hc_eq | hc_eq <;>
                cases hpar : parityOn S (xs i) <;>
                simp [signVal, hc_eq, hpar] at hfx <;>
                linarith
            · exact h1
          · intro h i
            exact Or.inr (h i)
        have hacc_card : accSet.card = (2 ^ (n - 1)) ^ 4 := by
          rw [hacc_eq, Fintype.card_piFinset]
          simp [hgoodPts_card]
        have htot_card : Fintype.card (Fin 4 → Fin n → Bool) = 16 * (2 ^ (n - 1)) ^ 4 := by
          have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, h2n, mul_pow]
          norm_num
        let rejSet := (Finset.univ : Finset (Fin 4 → Fin n → Bool)).filter fun xs ↦
          (fourUniformTester n).decide xs
            (fun i ↦ f ((fourUniformTester n).queries xs i)) = false
        have hpart : accSet.card + rejSet.card = Fintype.card (Fin 4 → Fin n → Bool) := by
          have h1 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 4 → Fin n → Bool)))
            (fun xs ↦ (fourUniformTester n).decide xs
              (fun i ↦ f ((fourUniformTester n).queries xs i)) = true)
          have hfalse : Finset.univ.filter (fun xs : Fin 4 → Fin n → Bool ↦
              ¬ ((fourUniformTester n).decide xs
                (fun i ↦ f ((fourUniformTester n).queries xs i)) = true)) = rejSet := by
            ext xs
            simp [rejSet, Bool.not_eq_true]
          rw [hfalse, Finset.card_univ] at h1
          exact h1
        have hrej_card : rejSet.card = 15 * (2 ^ (n - 1)) ^ 4 := by omega
        refine rejectProb_uniformOfFintype_ge (fourUniformTester n) rfl ?_
        change (9 / 10 : ℝ) * (Fintype.card (Fin 4 → Fin n → Bool) : ℝ) ≤ (rejSet.card : ℝ)
        rw [htot_card, hrej_card]
        push_cast
        have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (n - 1)) ^ 4 := by positivity
        linarith
    · refine hall_nonbool fun x ↦ ?_
      have hfx := hf_eq x
      rw [chi_eq_signVal_parityOn] at hfx
      push Not at hc1
      cases hpx : parityOn S x <;> simp [hpx, signVal] at hfx <;>
        constructor <;> intro h
      · exact hc_ne (by linarith)
      · exact hc1.1 (by linarith)
      · exact hc_ne (by linarith)
      · exact hc1.2 (by linarith)

/-- **Theorem 1.3 (all `k : ℕ`)**: for every `k, n : ℕ`, there is a non-adaptive one-sided error
Booleanity tester for `k`-Fourier-sparse functions on `n` variables making at most
`C · k · log₂² k + 4` queries with rejection probability `9 / 10`. -/
theorem thm_1_3_testing_upper_bound_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ),
      ∃ q : ℕ, (q : ℝ) ≤ C * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 + 4 ∧
      ∃ (R : Type) (_ : Fintype R) (T : NonAdaptiveTester n q R),
        T.IsOneSidedBooleanityTester k (9 / 10) := by
  refine ⟨25000, by norm_num, fun k n ↦ ?_⟩
  rcases le_or_gt 2 k with hk2 | hk1
  · obtain ⟨q, R, instR, T, hq, hT⟩ := thm_1_3_testing_upper_bound_explicit n k hk2
    exact ⟨q, by linarith, R, instR, T, hT⟩
  · have hk_le : k ≤ 1 := by omega
    refine ⟨4, ?_, Fin 4 → Fin n → Bool, inferInstance, fourUniformTester n, ?_⟩
    · have hnn : 0 ≤ (25000 : ℝ) * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 := by positivity
      norm_num
      exact hnn
    · rw [NonAdaptiveTester.isOneSidedBooleanityTester_iff]
      have h1 := fourUniformTester_isTester_one n
      rw [NonAdaptiveTester.isOneSidedBooleanityTester_iff] at h1
      exact ⟨fun f hf hb ↦ h1.1 f (hf.mono hk_le) hb,
        fun f hf hnb ↦ h1.2 f (hf.mono hk_le) hnb⟩

/-- **Theorem 1.3 (general form for all `k, n : ℕ`)**: alias of
`thm_1_3_testing_upper_bound_all`. -/
theorem thm_1_3_testing_upper_bound_general :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ),
      ∃ q : ℕ, (q : ℝ) ≤ C * (k : ℝ) * (Real.logb 2 (k : ℝ)) ^ 2 + 4 ∧
      ∃ (R : Type) (_ : Fintype R) (T : NonAdaptiveTester n q R),
        T.IsOneSidedBooleanityTester k (9 / 10) :=
  thm_1_3_testing_upper_bound_all

end Papers.lipics_ccc_2015_58
