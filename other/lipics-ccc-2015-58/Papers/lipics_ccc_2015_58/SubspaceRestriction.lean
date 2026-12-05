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
public import Papers.lipics_ccc_2015_58.Prelims
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Subspace Restriction (Section 4.1, Lemma 4.1)

Formalization of Section 4.1 (Lemma 4.1) of Ishay Haviv and Oded Regev, *The List-Decoding Size
of Fourier-Sparse Boolean Functions*, LIPIcs CCC 2015, pp. 58–71
(`doi:10.4230/LIPIcs.CCC.2015.58`).

## Main definitions

* `Papers.«lipics-ccc-2015-58».subspacesOfDim`: finset of `r`-dimensional linear subspaces of
  `𝔽₂ⁿ`.
* `Papers.«lipics-ccc-2015-58».NonBooleanOnSubspace`: predicate that `f` takes a non-Boolean
  value on a linear subspace `V ⊆ 𝔽₂ⁿ`.

## Main results

* `Papers.«lipics-ccc-2015-58».hyperplane_boolean_fraction_le`: fraction of hyperplanes on which
  a non-Boolean `k`-Fourier-sparse function is Boolean-valued is at most
  `((k ^ 2 + k + 2) / 2) / 2 ^ n`.
* `Papers.«lipics-ccc-2015-58».subspace_boolean_fraction_le_sum`: multi-step upper bound by
  `∑ j ∈ Icc (r + 1) n, ((k ^ 2 + k + 2) / 2) / 2 ^ j`.
* `Papers.«lipics-ccc-2015-58».lemma_4_1_random_subspace_nonBoolean`: Lemma 4.1, a uniformly
  random `r`-dimensional subspace of `𝔽₂ⁿ` witnesses non-Booleanity with probability at least
  `1 - δ` whenever `r ≥ log₂(((k ^ 2 + k + 2) / 2) / δ)`.
-/

public section

namespace Papers.lipics_ccc_2015_58

open Finset
open PaperLib.BooleanFunction

/-! ### Subspaces of fixed dimension and non-Booleanity on a subspace -/

/-- The finset of linear subspaces of `𝔽₂ⁿ` of dimension `r`. -/
noncomputable def subspacesOfDim (n r : ℕ) : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  by classical
     exact Finset.univ.filter fun V ↦ Module.finrank (ZMod 2) V = r

/-- A function `f : (Fin n → Bool) → ℝ` is non-Boolean on a linear subspace `V ⊆ 𝔽₂ⁿ` if there
exists `x` with `bitStringZModEquiv x ∈ V` and `f x ∉ {0, 1}`. -/
def NonBooleanOnSubspace {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ x : Fin n → Bool, bitStringZModEquiv x ∈ V ∧ f x ≠ 0 ∧ f x ≠ 1

@[simp]
theorem mem_subspacesOfDim {n r : ℕ} {V : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    V ∈ subspacesOfDim n r ↔ Module.finrank (ZMod 2) V = r := by
  classical simp [subspacesOfDim]

theorem card_subspacesOfDim {n r : ℕ} :
    (subspacesOfDim n r).card = qBinom 2 n r := by
  classical
  have h := Submodule.card_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) r
  rw [ZMod.card, Module.finrank_fin_fun] at h
  simp only [subspacesOfDim]
  rw [Finset.filter_congr_decidable]
  exact h

theorem subspacesOfDim_nonempty {n r : ℕ} (hrn : r ≤ n) : (subspacesOfDim n r).Nonempty := by
  rw [← Finset.card_pos, card_subspacesOfDim]
  exact Nat.qBinom_pos 2 hrn

theorem subspacesOfDim_self (n : ℕ) : subspacesOfDim n n = {⊤} := by
  ext V
  simp only [mem_subspacesOfDim, mem_singleton]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun, h]
  · rintro rfl
    rw [finrank_top, Module.finrank_fin_fun]

@[simp]
theorem nonBooleanOnSubspace_top_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    NonBooleanOnSubspace f ⊤ ↔ ¬ IsBooleanValued f := by
  simp only [NonBooleanOnSubspace, Submodule.mem_top, true_and, isBooleanValued_iff, not_forall,
    not_or]

theorem nonBooleanOnSubspace_iff {n : ℕ} {f : (Fin n → Bool) → ℝ}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    NonBooleanOnSubspace f V ↔ ∃ x : Fin n → Bool, bitStringZModEquiv x ∈ V ∧ f x ≠ 0 ∧ f x ≠ 1 :=
  Iff.rfl

/-! ### Helper lemmas for hyperplane counting -/

private theorem zmod2_card_submodule {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]

private theorem qBinom_two_sub_one (m : ℕ) (hm : 1 ≤ m) :
    qBinom 2 m (m - 1) = 2 ^ m - 1 := by
  rw [qBinom_symm (k := 1) 2 hm]
  have hmul := qBinom_one_right_mul_sub_one 2 m
  omega

private theorem card_subspacesOfDim_hyperplane (n : ℕ) (hn : 1 ≤ n) :
    (subspacesOfDim n (n - 1)).card = 2 ^ n - 1 := by
  rw [card_subspacesOfDim, qBinom_two_sub_one n hn]

private def dualEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun u :=
    { toFun := fun v ↦ ∑ j : Fin n, u j * v j
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  invFun φ := fun j ↦ φ (Pi.single j 1)
  left_inv u := by
    ext i
    simp [Pi.single_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod 2) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    change (∑ j : Fin n, φ (Pi.single j 1) * v j) = φ v
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

private theorem dualEquiv_single (n : ℕ) (u : Fin n → ZMod 2) (i : Fin n) :
    dualEquiv n u (Pi.single i 1) = u i := by
  simp [dualEquiv, Pi.single_apply]

private theorem hyperplane_eq_ker_dual {n : ℕ} (hn : 1 ≤ n)
    {H : Submodule (ZMod 2) (Fin n → ZMod 2)} (hH : Module.finrank (ZMod 2) H = n - 1) :
    ∃ φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2, LinearMap.ker φ = H := by
  have hquot : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank H
    rw [hH, Module.finrank_fin_fun] at hadd
    omega
  have hdim : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) =
      Module.finrank (ZMod 2) (ZMod 2) := by
    rw [hquot, Module.finrank_self]
  let e : ((Fin n → ZMod 2) ⧸ H) ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨e.toLinearMap.comp H.mkQ, ?_⟩
  rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

private theorem card_filter_coord_eq_one {n : ℕ} {ℬ : Type*} [Fintype ℬ]
    (emb : ℬ ↪ Fin n) :
    ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun u ↦ ∀ S : ℬ, u (emb S) = 1).card =
      2 ^ (n - Fintype.card ℬ) := by
  classical
  let E := (Finset.univ : Finset ℬ).image emb
  let R := (Finset.univ : Finset (Fin n)) \ E
  have hEcard : E.card = Fintype.card ℬ := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
  have hRcard : R.card = n - Fintype.card ℬ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hEcard]
  have hbij :
      ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun u ↦ ∀ S : ℬ, u (emb S) = 1).card =
        (Finset.univ : Finset (R → ZMod 2)).card := by
    refine Finset.card_bij' (fun u _ j ↦ u j.1)
      (fun g _ j ↦ if hj : j ∈ R then g ⟨j, hj⟩ else 1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro S
      have hnot : emb S ∉ R := by simp [R, E]
      simp [hnot]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      ext j
      by_cases hj : j ∈ R
      · simp [hj]
      · have hjE : j ∈ E := by
          by_contra hjE
          exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjE⟩)
        rcases Finset.mem_image.mp hjE with ⟨S, _, rfl⟩
        simp [hj, hu S]
    · intro g _
      ext ⟨j, hj⟩
      simp [hj]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hRcard, ZMod.card]

/-! ### Single-step hyperplane bound -/

theorem hyperplane_boolean_fraction_le {n k : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f) :
    ((@Finset.filter _ (fun H ↦ ¬ NonBooleanOnSubspace f H) (fun _ ↦ Classical.propDecidable _)
        (subspacesOfDim n (n - 1))).card : ℝ) /
      ((subspacesOfDim n (n - 1)).card : ℝ) ≤
      (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ n := by
  classical
  have hfc :
      @Finset.filter _ (fun H ↦ ¬ NonBooleanOnSubspace f H)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n (n - 1)) =
        (subspacesOfDim n (n - 1)).filter (fun H ↦ ¬ NonBooleanOnSubspace f H) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfc]
  let A : Finset (Fin n → ZMod 2) := (nonBooleanPoints f).image bitStringZModEquiv
  have hAcard : A.card = (nonBooleanPoints f).card :=
    Finset.card_image_of_injective _ bitStringZModEquiv.injective
  have hAne : A.Nonempty := (nonBooleanPoints_nonempty_iff.mpr hnb).image _
  have hAiff : ∀ H : Submodule (ZMod 2) (Fin n → ZMod 2),
      NonBooleanOnSubspace f H ↔ ∃ v ∈ A, v ∈ H := by
    intro H
    constructor
    · rintro ⟨x, hxH, hx0, hx1⟩
      exact ⟨bitStringZModEquiv x,
        Finset.mem_image_of_mem _ (mem_nonBooleanPoints.mpr ⟨hx0, hx1⟩), hxH⟩
    · rintro ⟨v, hvA, hvH⟩
      rcases Finset.mem_image.mp hvA with ⟨x, hx, rfl⟩
      rw [mem_nonBooleanPoints] at hx
      exact ⟨x, hvH, hx.1, hx.2⟩
  have hLpos : (0 : ℝ) < ((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2 := by positivity
  by_cases h0 : (0 : Fin n → ZMod 2) ∈ A
  · have hfilt : (subspacesOfDim n (n - 1)).filter (fun H ↦ ¬ NonBooleanOnSubspace f H) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H _ hnot
      exact hnot ((hAiff H).mpr ⟨0, h0, H.zero_mem⟩)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · let 𝒮 : Finset (Finset (Fin n)) := A.image parityVecEquiv.symm
    obtain ⟨ℬ, hℬ𝒮, hℬcard, _, hℬli⟩ := exists_basis_subset_of_parityDim 𝒮
    let s := parityDim 𝒮
    let W := paritySpan (𝒮 : Set (Finset (Fin n)))
    have hWdim : Module.finrank (ZMod 2) W = s := finrank_paritySpan 𝒮
    have hsn : s ≤ n := by
      rw [← hWdim]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    have hAsubW : ∀ v ∈ A, v ∈ W := by
      intro v hv
      have hSmem : parityVecEquiv.symm v ∈ 𝒮 := Finset.mem_image_of_mem _ hv
      have hmem := mem_paritySpan_of_mem (𝒮 := (𝒮 : Set (Finset (Fin n)))) hSmem
      rwa [← parityVecEquiv_apply, parityVecEquiv.apply_symm_apply] at hmem
    have hA_le_pow : A.card + 1 ≤ 2 ^ s := by
      let _ : Fintype W := Fintype.ofFinite W
      have hWcard : Fintype.card W = 2 ^ s := by
        have h := zmod2_card_submodule W
        rwa [Nat.card_eq_fintype_card, hWdim] at h
      let embA : A ↪ W :=
        { toFun := fun v ↦ ⟨v.1, hAsubW v.1 v.2⟩
          inj' := fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : W → Fin n → ZMod 2) hab) }
      have hle : A.card ≤ (Finset.univ.erase (0 : W)).card := by
        rw [← Fintype.card_coe A]
        refine Finset.card_le_card_of_injOn embA (fun v _ ↦ ?_) (fun a _ b _ h ↦ embA.injective h)
        simp only [Finset.mem_coe, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, embA]
        intro hzero
        apply h0
        have hv0 : v.1 = 0 := congrArg (Subtype.val : W → Fin n → ZMod 2) hzero
        exact hv0 ▸ v.2
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hWcard] at hle
      have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    have hspos : 1 ≤ s := by
      by_contra hs0
      have hs0' : s = 0 := by omega
      rw [hs0', pow_zero] at hA_le_pow
      have hApos := hAne.card_pos
      omega
    obtain ⟨B, emb, hBmap, _⟩ := exists_linearEquiv_extending_finset hℬli
    let U : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun u ↦ ∀ S : ℬ, u (emb S) = 1
    have hUcard : U.card = 2 ^ (n - s) := by
      have h := card_filter_coord_eq_one emb
      rwa [Fintype.card_coe, hℬcard] at h
    let kerOfVec : (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) :=
      fun u ↦ LinearMap.ker ((dualEquiv n u).comp B.symm.toLinearMap)
    have hsub_img :
        ((subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H) ⊆
          U.image kerOfVec := by
      intro H hH
      rw [Finset.mem_filter, mem_subspacesOfDim] at hH
      obtain ⟨φ, rfl⟩ := hyperplane_eq_ker_dual hn hH.1
      let u : Fin n → ZMod 2 := (dualEquiv n).symm (φ.comp B.toLinearMap)
      refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
      · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        intro S
        have hS_in_A : parityVec S.1 ∈ A := by
          have hS𝒮 : S.1 ∈ 𝒮 := hℬ𝒮 S.2
          rcases Finset.mem_image.mp hS𝒮 with ⟨v, hvA, hvS⟩
          have hv : parityVec S.1 = v := by
            rw [← hvS, ← parityVecEquiv_apply, parityVecEquiv.apply_symm_apply]
          rwa [hv]
        have hnotker : parityVec S.1 ∉ LinearMap.ker φ := fun hmem ↦
          hH.2 ((hAiff (LinearMap.ker φ)).mpr ⟨parityVec S.1, hS_in_A, hmem⟩)
        rw [LinearMap.mem_ker] at hnotker
        have hphi1 : φ (parityVec S.1) = 1 := by
          rcases ZMod2_eq_zero_or_one (φ (parityVec S.1)) with hzero | hone
          · exact absurd hzero hnotker
          · exact hone
        have hBemb : B (Pi.single (emb S) 1) = parityVec S.1 := by
          rw [← parityVec_singleton]
          exact hBmap S
        calc u (emb S)
            = dualEquiv n u (Pi.single (emb S) 1) := (dualEquiv_single n u (emb S)).symm
          _ = (φ.comp B.toLinearMap) (Pi.single (emb S) 1) := by simp [u]
          _ = φ (B (Pi.single (emb S) 1)) := rfl
          _ = φ (parityVec S.1) := by rw [hBemb]
          _ = 1 := hphi1
      · have hcomp : (dualEquiv n u).comp B.symm.toLinearMap = φ := by
          ext v
          simp only [u, LinearMap.comp_apply, Equiv.apply_symm_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply]
        simp [kerOfVec, hcomp]
    have hbad_le :
        ((subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H).card ≤
          2 ^ (n - s) := by
      calc ((subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H).card
          ≤ (U.image kerOfVec).card := Finset.card_le_card hsub_img
        _ ≤ U.card := Finset.card_image_le
        _ = 2 ^ (n - s) := hUcard
    have htotal : (subspacesOfDim n (n - 1)).card = 2 ^ n - 1 :=
      card_subspacesOfDim_hyperplane n hn
    have hclaim23 := claim_2_3_nonBoolean_card_ge hf hnb
    rw [← hAcard] at hclaim23
    have h2n_ge : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have h2s_ge1 : (1 : ℕ) ≤ 2 ^ s := Nat.one_le_two_pow
    have h2s_ge : (2 : ℕ) ≤ 2 ^ s := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hspos
    have h2ns_ge : (1 : ℕ) ≤ 2 ^ (n - s) := Nat.one_le_two_pow
    have hmul_nat : 2 ^ (n - s) * (2 ^ s - 1) ≤ 2 ^ n - 1 := by
      have hpow : 2 ^ (n - s) * 2 ^ s = 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hsn]
      zify [h2s_ge1, h2n_ge]
      have hpow' : (2 : ℤ) ^ (n - s) * (2 : ℤ) ^ s = (2 : ℤ) ^ n := by exact_mod_cast hpow
      have h1' : (1 : ℤ) ≤ (2 : ℤ) ^ (n - s) := by exact_mod_cast h2ns_ge
      nlinarith
    have hA_le_sub : A.card ≤ 2 ^ s - 1 := by omega
    have hbad_real :
        (((subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H).card : ℝ) ≤
          (2 : ℝ) ^ (n - s) := by exact_mod_cast hbad_le
    have htot_real : ((subspacesOfDim n (n - 1)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [htotal, Nat.cast_sub h2n_ge]
      push_cast
      rfl
    have h2s1_pos : (0 : ℝ) < (2 : ℝ) ^ s - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h2s_ge
      linarith
    have h2n1_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have h2n2 : (2 : ℕ) ≤ 2 ^ n := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n2
      linarith
    have hA_real_le : (A.card : ℝ) ≤ (2 : ℝ) ^ s - 1 := by
      have : ((A.card : ℕ) : ℝ) ≤ ((2 ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast hA_le_sub
      rwa [Nat.cast_sub h2s_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hmul_real : (2 : ℝ) ^ (n - s) * ((2 : ℝ) ^ s - 1) ≤ (2 : ℝ) ^ n - 1 := by
      have : ((2 ^ (n - s) * (2 ^ s - 1) : ℕ) : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hmul_nat
      rw [Nat.cast_mul, Nat.cast_sub h2s_ge1, Nat.cast_sub h2n_ge] at this
      push_cast at this
      exact this
    have hstep1 :
        (((subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H).card : ℝ) /
          ((subspacesOfDim n (n - 1)).card : ℝ) ≤
          (2 : ℝ) ^ (n - s) / ((2 : ℝ) ^ n - 1) := by
      rw [htot_real]
      exact div_le_div_of_nonneg_right hbad_real (le_of_lt h2n1_pos)
    have hstep2 : (2 : ℝ) ^ (n - s) / ((2 : ℝ) ^ n - 1) ≤ 1 / ((2 : ℝ) ^ s - 1) := by
      rw [div_le_div_iff₀ h2n1_pos h2s1_pos, one_mul]
      exact hmul_real
    have hstep3 : 1 / ((2 : ℝ) ^ s - 1) ≤ 1 / (A.card : ℝ) :=
      one_div_le_one_div_of_le hA_real_pos hA_real_le
    have hstep4 : 1 / (A.card : ℝ) ≤ (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ hA_real_pos (by positivity), one_mul]
      have hden_eq : (2 : ℝ) / ((k : ℝ) ^ 2 + (k : ℝ) + 2) * (2 : ℝ) ^ n =
          (2 : ℝ) ^ n / (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) := by
        field_simp
      rw [hden_eq, div_le_iff₀ hLpos] at hclaim23
      linarith
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-! ### Multi-step subspace restriction bound -/

private theorem card_hyperplanes_containing {n r : ℕ} (hrn : r < n)
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hV : Module.finrank (ZMod 2) V = r) :
    (@Finset.filter _ (fun H ↦ V ≤
      H) (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n (n - 1))).card =
      2 ^ (n - r) - 1 := by
  classical
  have h := Submodule.card_le_and_le_and_finrank_eq (u := V) (a := (⊤ : Submodule (ZMod 2) _))
    le_top (n - 1 - r)
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [ZMod.card, htop, hV] at h
  have heq : (Finset.univ.filter fun H : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
      V ≤ H ∧ H ≤ ⊤ ∧ Module.finrank (ZMod 2) H = r + (n - 1 - r)) =
      (subspacesOfDim n (n - 1)).filter fun H ↦ V ≤ H := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top, mem_subspacesOfDim]
    have hsum : r + (n - 1 - r) = n - 1 := by omega
    rw [hsum]
    tauto
  rw [Finset.filter_congr_decidable] at h
  rw [← heq, h]
  have hsub : n - 1 - r = (n - r) - 1 := by omega
  rw [hsub]
  exact qBinom_two_sub_one (n - r) (by omega)

private theorem card_subspaces_contained_in {n r : ℕ}
    {H : Submodule (ZMod 2) (Fin n → ZMod 2)} (hH : Module.finrank (ZMod 2) H = n - 1) :
    (@Finset.filter _ (fun V ↦ V ≤
      H) (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r)).card =
      qBinom 2 (n - 1) r := by
  classical
  have h := Submodule.card_le_and_finrank_eq H r
  rw [ZMod.card, hH] at h
  have heq : (Finset.univ.filter fun V : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
      V ≤ H ∧ Module.finrank (ZMod 2) V = r) =
      (subspacesOfDim n r).filter fun V ↦ V ≤ H := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subspacesOfDim, and_comm]
  rw [Finset.filter_congr_decidable] at h
  rw [← heq, h]

private theorem double_count_all_pairs {n r : ℕ} (hrn : r < n) :
    (subspacesOfDim n r).card * (2 ^ (n - r) - 1) =
      (subspacesOfDim n (n - 1)).card * qBinom 2 (n - 1) r := by
  classical
  let pairs := ((subspacesOfDim n (n - 1)) ×ˢ (subspacesOfDim n r)).filter fun p ↦ p.2 ≤ p.1
  have h1 : pairs.card =
      ∑ V ∈ subspacesOfDim n r, ((subspacesOfDim n (n - 1)).filter fun H ↦ V ≤ H).card := by
    have hbij : pairs.card =
        ((subspacesOfDim n r).sigma fun V ↦ (subspacesOfDim n (n - 1)).filter fun H ↦ V ≤
          H).card := by
      refine Finset.card_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
      · rintro ⟨H, V⟩ hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
        exact ⟨hp.1.2, hp.1.1, hp.2⟩
      · rintro ⟨V, H⟩ hq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
        exact ⟨⟨hq.2.1, hq.1⟩, hq.2.2⟩
      · rintro ⟨H, V⟩ _; rfl
      · rintro ⟨V, H⟩ _; rfl
    rw [hbij, Finset.card_sigma]
  have h2 : pairs.card =
      ∑ H ∈ subspacesOfDim n (n - 1), ((subspacesOfDim n r).filter fun V ↦ V ≤ H).card := by
    have hbij : pairs.card =
        ((subspacesOfDim n (n - 1)).sigma fun H ↦ (subspacesOfDim n r).filter fun V ↦ V ≤
          H).card := by
      refine Finset.card_bij' (fun p _ ↦ ⟨p.1, p.2⟩) (fun q _ ↦ (q.1, q.2)) ?_ ?_ ?_ ?_
      · rintro ⟨H, V⟩ hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · rintro ⟨H, V⟩ hq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
        exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      · rintro ⟨H, V⟩ _; rfl
      · rintro ⟨H, V⟩ _; rfl
    rw [hbij, Finset.card_sigma]
  have hs1 : ∑ V ∈ subspacesOfDim n r, ((subspacesOfDim n (n - 1)).filter fun H ↦ V ≤ H).card =
      (subspacesOfDim n r).card * (2 ^ (n - r) - 1) := by
    refine Finset.sum_const_nat fun V hV ↦ ?_
    rw [mem_subspacesOfDim] at hV
    exact card_hyperplanes_containing hrn hV
  have hs2 : ∑ H ∈ subspacesOfDim n (n - 1), ((subspacesOfDim n r).filter fun V ↦ V ≤ H).card =
      (subspacesOfDim n (n - 1)).card * qBinom 2 (n - 1) r := by
    refine Finset.sum_const_nat fun H hH ↦ ?_
    rw [mem_subspacesOfDim] at hH
    exact card_subspaces_contained_in hH
  omega

private theorem bitStringZModEquiv_applyF2Linear {m n : ℕ}
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (y : Fin m → Bool) :
    bitStringZModEquiv (applyF2Linear A y) = A (bitStringZModEquiv y) := by
  ext i
  rw [bitStringZModEquiv_apply, applyF2Linear_apply, boolToZModVal_zmodToBoolVal]

private theorem applyF2Linear_bitStringZModEquiv_symm {m n : ℕ}
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (u : Fin m → ZMod 2) :
    bitStringZModEquiv (applyF2Linear A (bitStringZModEquiv.symm u)) = A u := by
  rw [bitStringZModEquiv_applyF2Linear, bitStringZModEquiv.apply_symm_apply]

private theorem card_bad_contained_in_good_hyperplane {n r k : ℕ} (hrn : r < n)
    {f : (Fin n → Bool) → ℝ} (hf : IsFourierSparse k f)
    {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hHdim : Module.finrank (ZMod 2) H = n - 1)
    (hHnon : NonBooleanOnSubspace f H)
    (ih : ∀ {g : (Fin (n - 1) → Bool) → ℝ},
      IsFourierSparse k g → ¬ IsBooleanValued g →
      ((@Finset.filter _ (fun U ↦ ¬ NonBooleanOnSubspace g U) (fun _ ↦ Classical.propDecidable _)
          (subspacesOfDim (n - 1) r)).card : ℝ) /
        ((subspacesOfDim (n - 1) r).card : ℝ) ≤
        ∑ j ∈ Finset.Icc (r + 1) (n - 1), (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j) :
    ((@Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V ∧
      V ≤ H) (fun _ ↦ Classical.propDecidable _)
        (subspacesOfDim n r)).card : ℝ) ≤
      ((qBinom (2 : ℕ) (n - 1) r : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (r + 1) (n - 1), (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j := by
  classical
  have hdim : Module.finrank (ZMod 2) (Fin (n - 1) → ZMod 2) = Module.finrank (ZMod 2) H := by
    rw [Module.finrank_fin_fun, hHdim]
  let e : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] H := LinearEquiv.ofFinrankEq _ _ hdim
  let A : (Fin (n - 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := H.subtype.comp e.toLinearMap
  have hAinj : Function.Injective A := H.injective_subtype.comp e.injective
  have hArange : LinearMap.range A = H := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let g : (Fin (n - 1) → Bool) → ℝ := fun y ↦ f (applyF2Linear A y)
  have hg_sp : IsFourierSparse k g := by
    rw [isFourierSparse_iff] at hf ⊢
    exact (fourierSparsity_comp_applyF2Linear_le A f).trans hf
  have hg_nb : ¬ IsBooleanValued g := by
    rcases hHnon with ⟨x, hxH, hx0, hx1⟩
    have hxrange : bitStringZModEquiv x ∈ LinearMap.range A := hArange ▸ hxH
    rcases LinearMap.mem_range.mp hxrange with ⟨u, hu⟩
    let y : Fin (n - 1) → Bool := bitStringZModEquiv.symm u
    have hy : applyF2Linear A y = x := by
      apply bitStringZModEquiv.injective
      rw [bitStringZModEquiv_applyF2Linear]
      simpa [y] using hu
    rw [isBooleanValued_iff, not_forall]
    refine ⟨y, ?_⟩
    simp only [g, hy, not_or]
    exact ⟨hx0, hx1⟩
  have hnon_iff : ∀ U : Submodule (ZMod 2) (Fin (n - 1) → ZMod 2),
      NonBooleanOnSubspace g U ↔ NonBooleanOnSubspace f (U.map A) := by
    intro U
    constructor
    · rintro ⟨y, hyU, hy0, hy1⟩
      refine ⟨applyF2Linear A y, ?_, hy0, hy1⟩
      rw [bitStringZModEquiv_applyF2Linear]
      exact Submodule.mem_map_of_mem hyU
    · rintro ⟨x, hxU, hx0, hx1⟩
      rcases Submodule.mem_map.mp hxU with ⟨u, huU, hu⟩
      refine ⟨bitStringZModEquiv.symm u, ?_, ?_, ?_⟩
      · simpa using huU
      · have hx : applyF2Linear A (bitStringZModEquiv.symm u) = x := by
          apply bitStringZModEquiv.injective
          rw [applyF2Linear_bitStringZModEquiv_symm]
          exact hu
        simpa [g, hx] using hx0
      · have hx : applyF2Linear A (bitStringZModEquiv.symm u) = x := by
          apply bitStringZModEquiv.injective
          rw [applyF2Linear_bitStringZModEquiv_symm]
          exact hu
        simpa [g, hx] using hx1
  have hbij :
      ((subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V ∧ V ≤ H).card =
        ((subspacesOfDim (n - 1) r).filter fun U ↦ ¬ NonBooleanOnSubspace g U).card := by
    refine Finset.card_bij' (fun V _ ↦ V.comap A) (fun U _ ↦ U.map A) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.mem_filter, mem_subspacesOfDim] at hV ⊢
      have hVrange : V ≤ LinearMap.range A := hArange ▸ hV.2.2
      have hmap : (V.comap A).map A = V := by
        rw [Submodule.map_comap_eq, inf_eq_right.mpr hVrange]
      refine ⟨?_, ?_⟩
      · have hfr : Module.finrank (ZMod 2) ((V.comap A).map A) =
            Module.finrank (ZMod 2) (V.comap A) :=
          ((V.comap A).equivMapOfInjective A hAinj).symm.finrank_eq
        rw [← hfr, hmap, hV.1]
      · rw [hnon_iff, hmap]
        exact hV.2.1
    · intro U hU
      simp only [Finset.mem_filter, mem_subspacesOfDim] at hU ⊢
      have hfr : Module.finrank (ZMod 2) (U.map A) = Module.finrank (ZMod 2) U :=
        (U.equivMapOfInjective A hAinj).symm.finrank_eq
      refine ⟨hfr.trans hU.1, (hnon_iff U).not.mp hU.2, ?_⟩
      intro v hv
      rcases Submodule.mem_map.mp hv with ⟨u, _, rfl⟩
      rw [← hArange]
      exact LinearMap.mem_range_self A u
    · intro V hV
      simp only [Finset.mem_filter] at hV
      have hVrange : V ≤ LinearMap.range A := hArange ▸ hV.2.2
      rw [Submodule.map_comap_eq, inf_eq_right.mpr hVrange]
    · intro U _
      exact Submodule.comap_map_eq_of_injective hAinj U
  have hih := ih hg_sp hg_nb
  have hfc_goal :
      @Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V ∧ V ≤ H)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r) =
        (subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V ∧ V ≤ H :=
    Finset.filter_congr_decidable _ _ _
  have hfc_ih :
      @Finset.filter _ (fun U ↦ ¬ NonBooleanOnSubspace g U)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim (n - 1) r) =
        (subspacesOfDim (n - 1) r).filter fun U ↦ ¬ NonBooleanOnSubspace g U :=
    Finset.filter_congr_decidable _ _ _
  have htot : ((subspacesOfDim (n - 1) r).card : ℝ) = ((qBinom (2 : ℕ) (n - 1) r : ℕ) : ℝ) := by
    exact_mod_cast card_subspacesOfDim (n := n - 1) (r := r)
  have htot_pos : (0 : ℝ) < ((qBinom (2 : ℕ) (n - 1) r : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos 2 (by omega : r ≤ n - 1)
  rw [hfc_goal, hbij]
  rw [hfc_ih, htot, div_le_iff₀ htot_pos] at hih
  linarith

private theorem subspace_boolean_fraction_step {n r k : ℕ} (hrlt : r < n)
    {f : (Fin n → Bool) → ℝ} (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f)
    (ih : ∀ {g : (Fin (n - 1) → Bool) → ℝ},
      IsFourierSparse k g → ¬ IsBooleanValued g →
      ((@Finset.filter _ (fun U ↦ ¬ NonBooleanOnSubspace g U)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim (n - 1) r)).card : ℝ) /
        ((subspacesOfDim (n - 1) r).card : ℝ) ≤
        ∑ j ∈ Finset.Icc (r + 1) (n - 1), (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j) :
    ((@Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V)
        (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r)).card : ℝ) /
      ((subspacesOfDim n r).card : ℝ) ≤
      ∑ j ∈ Finset.Icc (r + 1) n, (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j := by
  classical
  have hfc :
      @Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r) =
        (subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V :=
    Finset.filter_congr_decidable _ _ _
  rw [hfc]
  have hn1 : 1 ≤ n := by omega
  have hrn : r ≤ n := le_of_lt hrlt
  have hrn1 : r ≤ n - 1 := by omega
  let badV := (subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V
  let badH := (subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H
  let goodH := (subspacesOfDim n (n - 1)).filter fun H ↦ NonBooleanOnSubspace f H
  let badPairs := ((subspacesOfDim n (n - 1)) ×ˢ badV).filter fun p ↦ p.2 ≤ p.1
  let q : ℕ := qBinom 2 (n - 1) r
  have h1 : badPairs.card = badV.card * (2 ^ (n - r) - 1) := by
    have hbij : badPairs.card =
        (badV.sigma fun V ↦ (subspacesOfDim n (n - 1)).filter fun H ↦ V ≤ H).card := by
      refine Finset.card_bij' (fun p _ ↦ ⟨p.2, p.1⟩) (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
      · rintro ⟨H, V⟩ hp
        simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
        exact ⟨hp.1.2, hp.1.1, hp.2⟩
      · rintro ⟨V, H⟩ hq
        simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
        exact ⟨⟨hq.2.1, hq.1⟩, hq.2.2⟩
      · rintro ⟨H, V⟩ _; rfl
      · rintro ⟨V, H⟩ _; rfl
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_const_nat fun V hV ↦ ?_
    rw [Finset.mem_filter, mem_subspacesOfDim] at hV
    exact card_hyperplanes_containing hrlt hV.1
  have h2 : badPairs.card =
      ∑ H ∈ subspacesOfDim n (n - 1), (badV.filter fun V ↦ V ≤ H).card := by
    have hbij : badPairs.card =
        ((subspacesOfDim n (n - 1)).sigma fun H ↦ badV.filter fun V ↦ V ≤ H).card := by
      refine Finset.card_bij' (fun p _ ↦ ⟨p.1, p.2⟩) (fun q _ ↦ (q.1, q.2)) ?_ ?_ ?_ ?_
      · rintro ⟨H, V⟩ hp
        simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · rintro ⟨H, V⟩ hq
        simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
        exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      · rintro ⟨H, V⟩ _; rfl
      · rintro ⟨H, V⟩ _; rfl
    rw [hbij, Finset.card_sigma]
  let Sprev : ℝ :=
    ∑ j ∈ Finset.Icc (r + 1) (n - 1), (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j
  have hSprev_nonneg : 0 ≤ Sprev := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsplit :
      (badPairs.card : ℝ) =
        ∑ H ∈ badH, ((badV.filter fun V ↦ V ≤ H).card : ℝ) +
        ∑ H ∈ goodH, ((badV.filter fun V ↦ V ≤ H).card : ℝ) := by
    rw [h2, Nat.cast_sum]
    have hsum := Finset.sum_filter_add_sum_filter_not (subspacesOfDim n (n - 1))
      (fun H ↦ NonBooleanOnSubspace f H) (fun H ↦ ((badV.filter fun V ↦ V ≤ H).card : ℝ))
    dsimp only [goodH, badH]
    linarith
  have hsum_badH :
      ∑ H ∈ badH, ((badV.filter fun V ↦ V ≤ H).card : ℝ) ≤ (badH.card : ℝ) * (q : ℝ) := by
    calc ∑ H ∈ badH, ((badV.filter fun V ↦ V ≤ H).card : ℝ)
        ≤ ∑ _H ∈ badH, (q : ℝ) := by
          refine Finset.sum_le_sum fun H hH ↦ ?_
          rw [Finset.mem_filter, mem_subspacesOfDim] at hH
          have hle : (badV.filter fun V ↦ V ≤ H).card ≤
              ((subspacesOfDim n r).filter fun V ↦ V ≤ H).card := by
            refine Finset.card_le_card fun V hV ↦ ?_
            simp only [badV, Finset.mem_filter] at hV ⊢
            exact ⟨hV.1.1, hV.2⟩
          rw [card_subspaces_contained_in hH.1] at hle
          exact_mod_cast hle
      _ = (badH.card : ℝ) * (q : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_goodH :
      ∑ H ∈ goodH, ((badV.filter fun V ↦ V ≤ H).card : ℝ) ≤
        (goodH.card : ℝ) * ((q : ℝ) * Sprev) := by
    calc ∑ H ∈ goodH, ((badV.filter fun V ↦ V ≤ H).card : ℝ)
        ≤ ∑ _H ∈ goodH, (q : ℝ) * Sprev := by
          refine Finset.sum_le_sum fun H hH ↦ ?_
          rw [Finset.mem_filter, mem_subspacesOfDim] at hH
          have hfilt_eq : badV.filter (fun V ↦ V ≤ H) =
              @Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V ∧ V ≤ H)
                (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r) := by
            rw [Finset.filter_congr_decidable]
            ext V
            simp only [badV, Finset.mem_filter, and_assoc]
          rw [hfilt_eq]
          exact card_bad_contained_in_good_hyperplane hrlt hf hH.1 hH.2 ih
      _ = (goodH.card : ℝ) * ((q : ℝ) * Sprev) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hgoodH_le : (goodH.card : ℝ) ≤ ((subspacesOfDim n (n - 1)).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hbound :
      (badV.card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ) ≤
        (badH.card : ℝ) * (q : ℝ) +
          ((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ) * Sprev := by
    have h1r : (badPairs.card : ℝ) = (badV.card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : (goodH.card : ℝ) * ((q : ℝ) * Sprev) ≤
        ((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ) * Sprev := by
      calc (goodH.card : ℝ) * ((q : ℝ) * Sprev)
          = (goodH.card : ℝ) * (q : ℝ) * Sprev := by ring
        _ ≤ ((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ) * Sprev := by
            gcongr
    linarith
  have hdc :
      ((subspacesOfDim n r).card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ) =
        ((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ) := by
    exact_mod_cast double_count_all_pairs hrlt
  have hVpos : (0 : ℝ) < ((subspacesOfDim n r).card : ℝ) := by
    exact_mod_cast (subspacesOfDim_nonempty hrn).card_pos
  have hHpos : (0 : ℝ) < ((subspacesOfDim n (n - 1)).card : ℝ) := by
    exact_mod_cast (subspacesOfDim_nonempty (by omega : n - 1 ≤ n)).card_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.qBinom_pos 2 hrn1
  have hpowpos_r : (0 : ℝ) < ((2 ^ (n - r) - 1 : ℕ) : ℝ) := by
    have : 0 < 2 ^ (n - r) - 1 := by
      have : 2 ≤ 2 ^ (n - r) := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < ((subspacesOfDim n r).card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ) :=
    mul_pos hVpos hpowpos_r
  have hdiv :
      (badV.card : ℝ) / ((subspacesOfDim n r).card : ℝ) ≤
        (badH.card : ℝ) / ((subspacesOfDim n (n - 1)).card : ℝ) + Sprev := by
    have hlhs : (badV.card : ℝ) / ((subspacesOfDim n r).card : ℝ) =
        ((badV.card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ)) /
          (((subspacesOfDim n r).card : ℝ) * ((2 ^ (n - r) - 1 : ℕ) : ℝ)) := by
      field_simp
    have hrhs : (badH.card : ℝ) / ((subspacesOfDim n (n - 1)).card : ℝ) + Sprev =
        ((badH.card : ℝ) * (q : ℝ) +
          ((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ) * Sprev) /
          (((subspacesOfDim n (n - 1)).card : ℝ) * (q : ℝ)) := by
      field_simp
    rw [hlhs, hrhs]
    rw [← hdc] at hbound ⊢
    exact div_le_div_of_nonneg_right hbound (le_of_lt hden_pos)
  have hhyp := hyperplane_boolean_fraction_le hn1 hf hnb
  have hfc_hyp :
      @Finset.filter _ (fun H ↦ ¬ NonBooleanOnSubspace f H)
          (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n (n - 1)) =
        (subspacesOfDim n (n - 1)).filter fun H ↦ ¬ NonBooleanOnSubspace f H :=
    Finset.filter_congr_decidable _ _ _
  rw [hfc_hyp] at hhyp
  have hIcc : Finset.Icc (r + 1) n = insert n (Finset.Icc (r + 1) (n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not_mem : n ∉ Finset.Icc (r + 1) (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_eq :
      ∑ j ∈ Finset.Icc (r + 1) n, (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j =
        (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ n + Sprev := by
    rw [hIcc, Finset.sum_insert hn_not_mem]
  rw [hsum_eq]
  dsimp only [badV, badH] at hdiv
  linarith

private theorem subspace_boolean_fraction_le_sum_aux :
    ∀ d n r k : ℕ, n - r = d → r ≤ n → ∀ {f : (Fin n → Bool) → ℝ},
      IsFourierSparse k f → ¬ IsBooleanValued f →
      ((@Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V) (fun _ ↦ Classical.propDecidable _)
          (subspacesOfDim n r)).card : ℝ) /
        ((subspacesOfDim n r).card : ℝ) ≤
        ∑ j ∈ Finset.Icc (r + 1) n, (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j
  | 0, n, r, k, hd, hrn, f, hf, hnb => by
    classical
    have hr_eq : r = n := by omega
    subst hr_eq
    have hfc :
        @Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V)
            (fun _ ↦ Classical.propDecidable _) (subspacesOfDim r r) =
          (subspacesOfDim r r).filter fun V ↦ ¬ NonBooleanOnSubspace f V :=
      Finset.filter_congr_decidable _ _ _
    rw [hfc]
    have hfilt : (subspacesOfDim r r).filter (fun V ↦ ¬ NonBooleanOnSubspace f V) = ∅ := by
      rw [subspacesOfDim_self, Finset.filter_eq_empty_iff]
      intro V hV hnot
      rw [Finset.mem_singleton] at hV
      subst hV
      exact hnot (nonBooleanOnSubspace_top_iff.mpr hnb)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    have hIcc : Finset.Icc (r + 1) r = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]
  | d + 1, n, r, k, hd, hrn, f, hf, hnb =>
    subspace_boolean_fraction_step (by omega : r < n) hf hnb
      (fun hg_sp hg_nb ↦
        subspace_boolean_fraction_le_sum_aux d (n - 1) r k (by omega) (by omega) hg_sp hg_nb)

theorem subspace_boolean_fraction_le_sum {n r k : ℕ} (hrn : r ≤ n) {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f) :
    ((@Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V) (fun _ ↦ Classical.propDecidable _)
        (subspacesOfDim n r)).card : ℝ) /
      ((subspacesOfDim n r).card : ℝ) ≤
      ∑ j ∈ Finset.Icc (r + 1) n, (((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / (2 : ℝ) ^ j :=
  subspace_boolean_fraction_le_sum_aux (n - r) n r k rfl hrn hf hnb

/-! ### Lemma 4.1: Random subspace restriction -/

private theorem sum_inv_two_pow_Icc (r d : ℕ) :
    ∑ j ∈ Finset.Icc (r + 1) (r + d), (1 / 2 : ℝ) ^ j =
      (1 / 2 : ℝ) ^ r - (1 / 2 : ℝ) ^ (r + d) := by
  induction d with
  | zero =>
    have hIcc : Finset.Icc (r + 1) (r + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, sub_self]
  | succ m ih =>
    have hIcc : Finset.Icc (r + 1) (r + (m + 1)) =
        insert (r + m + 1) (Finset.Icc (r + 1) (r + m)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : r + m + 1 ∉ Finset.Icc (r + 1) (r + m) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hpow : (1 / 2 : ℝ) ^ (r + m + 1) = (1 / 2 : ℝ) ^ (r + m) * (1 / 2 : ℝ) := by
      rw [pow_succ]
    have hpow2 : (1 / 2 : ℝ) ^ (r + (m + 1)) = (1 / 2 : ℝ) ^ (r + m) * (1 / 2 : ℝ) := by
      rw [← add_assoc, pow_succ]
    linarith

/-- **Lemma 4.1** (Haviv–Regev CCC 2015): let `f : 𝔽₂ⁿ → ℝ` be a `k`-Fourier-sparse function that
is not Boolean-valued, and let `δ > 0`. For `r ≤ n` with
`r ≥ log₂(((k ^ 2 + k + 2) / 2) / δ)`, a uniformly random `r`-dimensional linear subspace `V` of
`𝔽₂ⁿ` witnesses non-Booleanity of `f` with probability at least `1 - δ`. -/
theorem lemma_4_1_random_subspace_nonBoolean {n r k : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsFourierSparse k f) (hnb : ¬ IsBooleanValued f)
    (hrn : r ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hr : Real.logb 2 ((((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2) / δ) ≤ (r : ℝ)) :
    1 - δ ≤ ((@Finset.filter _ (fun V ↦ NonBooleanOnSubspace f V)
      (fun _ ↦ Classical.propDecidable _)
        (subspacesOfDim n r)).card : ℝ) /
      ((subspacesOfDim n r).card : ℝ) := by
  classical
  let L : ℝ := ((k : ℝ) ^ 2 + (k : ℝ) + 2) / 2
  have hLpos : 0 < L := by positivity
  have hsum_le :
      ∑ j ∈ Finset.Icc (r + 1) n, L / (2 : ℝ) ^ j ≤ L / (2 : ℝ) ^ r := by
    have hfactor :
        ∑ j ∈ Finset.Icc (r + 1) n, L / (2 : ℝ) ^ j =
          L * ∑ j ∈ Finset.Icc (r + 1) n, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hgeom : ∑ j ∈ Finset.Icc (r + 1) n, (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ r := by
      have hn_eq : r + (n - r) = n := Nat.add_sub_cancel' hrn
      have hs := sum_inv_two_pow_Icc r (n - r)
      rw [hn_eq] at hs
      rw [hs]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    rw [hfactor]
    calc L * ∑ j ∈ Finset.Icc (r + 1) n, (1 / 2 : ℝ) ^ j
        ≤ L * (1 / 2 : ℝ) ^ r := by gcongr
      _ = L / (2 : ℝ) ^ r := by rw [one_div, inv_pow, div_eq_mul_inv]
  have hLdiv_le : L / (2 : ℝ) ^ r ≤ δ := by
    have hrpow : (2 : ℝ) ^ Real.logb 2 (L / δ) ≤ (2 : ℝ) ^ (r : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
    rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hLpos hδ), Real.rpow_natCast] at hrpow
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at hrpow
    linarith
  have hbad_le :
      (((subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V).card : ℝ) /
        ((subspacesOfDim n r).card : ℝ) ≤ δ := by
    have hsub := (subspace_boolean_fraction_le_sum hrn hf hnb).trans (hsum_le.trans hLdiv_le)
    have hfc_sub :
        @Finset.filter _ (fun V ↦ ¬ NonBooleanOnSubspace f V)
            (fun _ ↦ Classical.propDecidable _) (subspacesOfDim n r) =
          (subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V :=
      Finset.filter_congr_decidable _ _ _
    rwa [hfc_sub] at hsub
  have hcomp := Finset.card_filter_add_card_filter_not (s := subspacesOfDim n r)
    (fun V ↦ NonBooleanOnSubspace f V)
  have htot_pos : (0 : ℝ) < ((subspacesOfDim n r).card : ℝ) := by
    exact_mod_cast (subspacesOfDim_nonempty hrn).card_pos
  have hcomp_real :
      (((subspacesOfDim n r).filter fun V ↦ NonBooleanOnSubspace f V).card : ℝ) +
        (((subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V).card : ℝ) =
        ((subspacesOfDim n r).card : ℝ) := by
    exact_mod_cast hcomp
  have hsum_one :
      (((subspacesOfDim n r).filter fun V ↦ NonBooleanOnSubspace f V).card : ℝ) /
          ((subspacesOfDim n r).card : ℝ) +
        (((subspacesOfDim n r).filter fun V ↦ ¬ NonBooleanOnSubspace f V).card : ℝ) /
          ((subspacesOfDim n r).card : ℝ) = 1 := by
    rw [← add_div, hcomp_real, div_self (ne_of_gt htot_pos)]
  linarith

end Papers.lipics_ccc_2015_58
