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

public import Papers.lipics_ccc_2015_264.Defs

import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributions, Lemma 2.1, Yao's Minimax, and Lemmas 2.7 and 2.10

Formalizes the probabilistic lower-bound setup for non-adaptive junta testing from Sections 2.1,
2.3, and 2.4 of Servedio–Tan–Wright (CCC 2015):

- `dNo_far_from_junta_prob` (Lemma 2.1): a draw from `dNo k p` is `(p / 6)`-far from `k`-juntas
  with probability at least `11 / 12` when `6 * k / 2^k < p ≤ 1 / 2` and `k ≥ 3`.
- `embedPrefix` and junta/farness preservation (`dYesCoord_mem_support_isJunta`,
  `dYes_mem_support_isJunta`, `embedPrefix_isJunta`, `embedPrefix_isFarFromJunta`).
- `yao_minimax_junta`: Yao's minimax reduction from a non-adaptive `(k, ε / 6)`-junta tester
  to an injective `q'`-query tuple (`q' ≤ q`) with `5 / 18 ≤ pmfTVDist`.
- `lem_2_7`: total variation bound between `dYes` and the mixture `dYesMixture` over `U`.
- `lem_2_10`: exact monochromatic edge-bias formula for `tildeA`.
-/

public section
noncomputable section

open Finset
open scoped BigOperators unitInterval

namespace Papers.lipics_ccc_2015_264

private lemma wtEps_eq {q : ℕ} (p : I) (y : Fin q → Bool) :
    wtEps p y = ∏ j : Fin q, (if y j = true then (p : ℝ) else 1 - (p : ℝ)) := rfl

private lemma countOneOne_eq {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    countOneOne v i y = #(Finset.univ.filter fun e : Fin q × Fin q ↦
      e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = true ∧ y e.2 = true) := rfl

private lemma countZeroZero_eq {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) :
    countZeroZero v i y = #(Finset.univ.filter fun e : Fin q × Fin q ↦
      e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i ∧ y e.1 = false ∧ y e.2 = false) := rfl

/-! ### Prefix Embedding and Junta Support -/

/-- Embeds a Boolean function `f` on `k + 1` variables into `n` variables (`k + 1 ≤ n`) by
reading the first `k + 1` coordinates. -/
@[expose]
def embedPrefix {k n : ℕ} (hkn : k + 1 ≤ n)
    (f : (Fin (k + 1) → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f (fun i ↦ x (Fin.castLE hkn i))

@[simp]
theorem embedPrefix_apply {k n : ℕ} (hkn : k + 1 ≤ n)
    (f : (Fin (k + 1) → Bool) → Bool) (x : Fin n → Bool) :
    embedPrefix hkn f x = f (fun i ↦ x (Fin.castLE hkn i)) := rfl

/-- Every function in the support of `dYesCoord k p i` is a `k`-junta. -/
theorem dYesCoord_mem_support_isJunta {k : ℕ} {p : I} {i : Fin (k + 1)}
    {f : (Fin (k + 1) → Bool) → Bool} (hf : f ∈ (dYesCoord k p i).support) :
    PaperLib.Coding.IsJunta k f := by
  rw [dYesCoord_apply_map_eval, PMF.support_map] at hf
  rcases hf with ⟨g, _, rfl⟩
  refine ⟨Finset.univ.erase i, by simp [Finset.card_erase_of_mem (Finset.mem_univ i)],
    fun x y hxy ↦ congrArg g (funext fun j ↦ ?_)⟩
  by_cases hj : j = i
  · simp [hj]
  · simp only [setCoordTrue_apply_ne _ hj]
    exact hxy j (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))

/-- Every function in the support of `dYesMixture k p U hU` is a `k`-junta. -/
theorem dYesMixture_mem_support_isJunta {k : ℕ} {p : I} {U : Finset (Fin (k + 1))}
    (hU : U.Nonempty) {f : (Fin (k + 1) → Bool) → Bool}
    (hf : f ∈ (dYesMixture k p U hU).support) :
    PaperLib.Coding.IsJunta k f := by
  simp only [dYesMixture_eq_bind, PMF.support_bind, Set.mem_iUnion, exists_prop] at hf
  rcases hf with ⟨i, _, hfi⟩
  exact dYesCoord_mem_support_isJunta hfi

/-- Every function in the support of `dYes k p` is a `k`-junta. -/
theorem dYes_mem_support_isJunta {k : ℕ} {p : I}
    {f : (Fin (k + 1) → Bool) → Bool} (hf : f ∈ (dYes k p).support) :
    PaperLib.Coding.IsJunta k f := by
  rw [dYes_eq_mixture] at hf; exact dYesMixture_mem_support_isJunta Finset.univ_nonempty hf

/-- Prefix embedding preserves being a `k`-junta. -/
theorem embedPrefix_isJunta {k n : ℕ} (hkn : k + 1 ≤ n)
    {f : (Fin (k + 1) → Bool) → Bool} (hf : PaperLib.Coding.IsJunta k f) :
    PaperLib.Coding.IsJunta k (embedPrefix hkn f) :=
  hf.comp_subst (Fin.castLE hkn) (fun _ b ↦ b)

private def prefixSplitEquiv {k n : ℕ} (hkn : k + 1 ≤ n) :
    (Fin (k + 1) → Bool) × (Fin (n - (k + 1)) → Bool) ≃ (Fin n → Bool) where
  toFun uw j :=
    if hj : (j : ℕ) < k + 1 then uw.1 ⟨j, hj⟩ else uw.2 ⟨j - (k + 1), by omega⟩
  invFun x := (fun i ↦ x (Fin.castLE hkn i), fun j ↦ x ⟨(k + 1) + j, by omega⟩)
  left_inv uw := Prod.ext
    (funext fun j ↦ by dsimp only; split_ifs with h <;> first | rfl | exact absurd j.isLt h)
    (funext fun j ↦ by
      dsimp only; split_ifs with h
      · omega
      · exact congrArg uw.2 (Fin.ext (by simp)))
  right_inv x := funext fun j ↦ by
    dsimp only; split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))

/-- Prefix embedding preserves being `δ`-far from `k`-juntas. -/
theorem embedPrefix_isFarFromJunta {k n : ℕ} (hkn : k + 1 ≤ n) {δ : ℝ}
    {f : (Fin (k + 1) → Bool) → Bool} (hf : IsFarFromJunta k δ f) :
    IsFarFromJunta k δ (embedPrefix hkn f) := by
  classical
  rw [isFarFromJunta_iff] at hf ⊢
  intro h ⟨J, hJ, hdep⟩
  let Jp := J.preimage (Fin.castLE hkn) (Fin.castLE_injective hkn).injOn
  have hJp_card : Jp.card ≤ k := (Finset.card_le_card_of_injOn (Fin.castLE hkn)
    (fun _ hi ↦ Finset.mem_preimage.mp hi) (Fin.castLE_injective hkn).injOn).trans hJ
  have hfiber : ∀ w : Fin (n - (k + 1)) → Bool, δ * (2 : ℝ) ^ (k + 1) ≤
      (#(Finset.univ.filter fun u : Fin (k + 1) → Bool ↦
        f u ≠ h (prefixSplitEquiv hkn (u, w))) : ℝ) := fun w ↦ by
    refine (le_div_iff₀ (by positivity)).mp (hf _ ⟨Jp, hJp_card, fun u₁ u₂ hu ↦ hdep fun j hj ↦ ?_⟩)
    change (if hj' : (j : ℕ) < k + 1 then u₁ ⟨j, hj'⟩ else w ⟨j - (k + 1), _⟩) =
      (if hj' : (j : ℕ) < k + 1 then u₂ ⟨j, hj'⟩ else w ⟨j - (k + 1), _⟩)
    split_ifs with hlt
    · refine hu ⟨j, hlt⟩ (Finset.mem_coe.mpr (Finset.mem_preimage.mpr ?_))
      have heq : Fin.castLE hkn ⟨(j : ℕ), hlt⟩ = j := Fin.ext rfl
      rw [heq]; exact Finset.mem_coe.mp hj
    · rfl
  have hbij : #(Finset.univ.filter fun x : Fin n → Bool ↦ embedPrefix hkn f x ≠ h x) =
      #(Finset.univ.filter fun uw : (Fin (k + 1) → Bool) × (Fin (n - (k + 1)) → Bool) ↦
        f uw.1 ≠ h (prefixSplitEquiv hkn uw)) := by
    refine Finset.card_bij (fun x _ ↦ (prefixSplitEquiv hkn).symm x) ?_
      (fun _ _ _ _ h12 ↦ (prefixSplitEquiv hkn).symm.injective h12) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hright := (prefixSplitEquiv hkn).apply_symm_apply x
      have hemb : ((prefixSplitEquiv hkn).symm x).1 = fun i ↦ x (Fin.castLE hkn i) := rfl
      rw [hemb, hright]; exact hx
    · intro uw huw; refine ⟨prefixSplitEquiv hkn uw, ?_, (prefixSplitEquiv hkn).symm_apply_apply uw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw ⊢
      have hemb : embedPrefix hkn f (prefixSplitEquiv hkn uw) = f uw.1 :=
        congrArg f (funext fun i ↦ by dsimp [embedPrefix, prefixSplitEquiv]; simp [i.isLt])
      rw [hemb]; exact huw
  have hpow_n : (2 : ℝ) ^ (n - (k + 1)) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [le_div_iff₀ (by positivity), ← hpow_n, mul_left_comm, hbij]
  simp_rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc (2 : ℝ) ^ (n - (k + 1)) * (δ * (2 : ℝ) ^ (k + 1))
      = ∑ _w : Fin (n - (k + 1)) → Bool, δ * (2 : ℝ) ^ (k + 1) := by simp [Fintype.card_pi]
    _ ≤ ∑ w : Fin (n - (k + 1)) → Bool, (#(Finset.univ.filter fun u : Fin (k + 1) → Bool ↦
          f u ≠ h (prefixSplitEquiv hkn (u, w))) : ℝ) := Finset.sum_le_sum fun w _ ↦ hfiber w
    _ = _ := by push_cast [Finset.card_filter]; rfl

/-! ### Lemma 2.1: `dNo` is `(p / 6)`-Far from `k`-Juntas -/

private lemma dNo_apply_toReal (k : ℕ) (p : I) (f : (Fin (k + 1) → Bool) → Bool) :
    (dNo k p f).toReal =
      ∏ x : Fin (k + 1) → Bool, (if f x = true then (p : ℝ) else 1 - (p : ℝ)) := by
  let e := Fintype.equivFin (Fin (k + 1) → Bool)
  let v := e.symm; let y : Fin (Fintype.card (Fin (k + 1) → Bool)) → Bool := fun j ↦ f (v j)
  have hwt := dNo_queryResponsePMF_eq_wtEps k _ p v e.symm.injective y
  rw [queryResponsePMF_apply_toReal, wtEps_eq] at hwt
  have hsingle : ∀ g : (Fin (k + 1) → Bool) → Bool, (y = fun j ↦ g (v j)) ↔ g = f := fun g ↦
    ⟨fun hg ↦ funext fun x ↦ by simpa [y, v] using (congrFun hg (e x)).symm, fun hg ↦ hg ▸ rfl⟩
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hwt
  rw [hwt]; exact Fintype.prod_equiv e.symm _ _ fun j ↦ by simp [y, v]

private def halfHyper {k : ℕ} (i : Fin (k + 1)) := {x : Fin (k + 1) → Bool // x i = false}

private instance {k : ℕ} (i : Fin (k + 1)) : Fintype (halfHyper i) :=
  inferInstanceAs (Fintype {x : Fin (k + 1) → Bool // x i = false})

private lemma card_halfHyper {k : ℕ} (i : Fin (k + 1)) : Fintype.card (halfHyper i) = 2 ^ k := by
  let e : halfHyper i ≃ (Fin k → Bool) :=
    { toFun := fun y j ↦ y.1 (i.succAbove j)
      invFun := fun z ↦ ⟨i.insertNth (α := fun _ ↦ Bool) false z, by simp⟩
      left_inv := fun y ↦ Subtype.ext (funext fun r ↦ by
        by_cases hr : r = i
        · subst hr; simp [y.2]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp)
      right_inv := fun z ↦ funext fun j ↦ by simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def splitHyperEquiv {k : ℕ} (i : Fin (k + 1)) :
    halfHyper i ⊕ halfHyper i ≃ (Fin (k + 1) → Bool) where
  toFun | Sum.inl y => y.1 | Sum.inr y => flipCoord y.1 i
  invFun x := if hx : x i = false then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨flipCoord x i, by simp [Bool.eq_true_of_not_eq_false hx]⟩
  left_inv s := by
    rcases s with y | y
    · dsimp only; split_ifs with hx <;> first | rfl | exact absurd y.2 hx
    · dsimp only; split_ifs with hx
      · simp [y.2] at hx
      · congr 1; exact Subtype.ext (flipCoord_flipCoord y.1 i)
  right_inv x := by by_cases hx : x i = false <;> simp [hx]

private def splitBoolPairEquiv {k : ℕ} (i : Fin (k + 1)) :
    ((Fin (k + 1) → Bool) → Bool) ≃ (halfHyper i → Bool × Bool) where
  toFun f y := (f y.1, f (flipCoord y.1 i))
  invFun g x := if hx : x i = false then (g ⟨x, hx⟩).1
    else (g ⟨flipCoord x i, by simp [Bool.eq_true_of_not_eq_false hx]⟩).2
  left_inv f := funext fun x ↦ by by_cases hx : x i = false <;> simp [hx]
  right_inv g := funext fun y ↦ Prod.ext
    (by dsimp only; split_ifs with hx <;> first | rfl | exact absurd y.2 hx)
    (by dsimp only; split_ifs with hx
        · simp [y.2] at hx
        · congr 2; exact Subtype.ext (flipCoord_flipCoord y.1 i))

private lemma splitBoolPair_symm_fst {k : ℕ} (i : Fin (k + 1))
    (g : halfHyper i → Bool × Bool) (y : halfHyper i) :
    (splitBoolPairEquiv i).symm g y.1 = (g y).1 := by
  change (if hx : y.1 i = false then (g ⟨y.1, hx⟩).1 else (g ⟨flipCoord y.1 i, _⟩).2) = (g y).1
  split_ifs with hx <;> first | rfl | exact absurd y.2 hx

private lemma splitBoolPair_symm_snd {k : ℕ} (i : Fin (k + 1))
    (g : halfHyper i → Bool × Bool) (y : halfHyper i) :
    (splitBoolPairEquiv i).symm g (flipCoord y.1 i) = (g y).2 := by
  change (if hx : flipCoord y.1 i i = false then (g ⟨flipCoord y.1 i, hx⟩).1
    else (g ⟨flipCoord (flipCoord y.1 i) i, _⟩).2) = (g y).2
  split_ifs with hx
  · simp [y.2] at hx
  · congr 2; exact Subtype.ext (flipCoord_flipCoord y.1 i)

private noncomputable def disagreePairs {k : ℕ} (f : (Fin (k + 1) → Bool) → Bool)
    (i : Fin (k + 1)) : Finset (halfHyper i) :=
  Finset.univ.filter fun y ↦ f y.1 ≠ f (flipCoord y.1 i)

private lemma exists_coord_disagree_lt_of_not_isFar {k : ℕ} {δ : ℝ}
    {f : (Fin (k + 1) → Bool) → Bool} (hf : ¬ IsFarFromJunta k δ f) :
    ∃ i : Fin (k + 1), ((disagreePairs f i).card : ℝ) < δ * (2 : ℝ) ^ (k + 1) := by
  classical
  rw [isFarFromJunta_iff] at hf; push Not at hf
  rcases hf with ⟨h, ⟨J, hJk, hdep⟩, hlt⟩
  have hne : J ≠ Finset.univ := fun hJ ↦ by
    have hc : J.card = k + 1 := by rw [hJ]; simp
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 1), i ∉ J := by
    by_contra hcon; push Not at hcon; exact hne (Finset.eq_univ_iff_forall.mpr hcon)
  refine ⟨i, lt_of_le_of_lt ?_ ((div_lt_iff₀ (by positivity)).mp hlt)⟩
  have hconst : ∀ x : Fin (k + 1) → Bool, h x = h (flipCoord x i) := fun x ↦ hdep fun j hj ↦
    (flipCoord_apply_ne x fun hEq ↦ by subst hEq; exact hi (Finset.mem_coe.mp hj)).symm
  have hcard : (disagreePairs f i).card ≤
      #(Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ f x ≠ h x) := by
    refine Finset.card_le_card_of_injOn
      (fun y ↦ if f y.1 ≠ h y.1 then y.1 else flipCoord y.1 i) ?_ ?_
    · intro y hy
      simp only [disagreePairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      by_cases h1 : f y.1 ≠ h y.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]; rw [← hconst y.1, ← not_not.mp h1]; exact hy.symm
    · intro y₁ _ y₂ _ hEq; dsimp only at hEq
      split_ifs at hEq with h1 h2
      · exact Subtype.ext hEq
      · exfalso; have hL := y₁.2; rw [hEq] at hL; simp [y₂.2] at hL
      · exfalso; have hR := y₂.2; rw [← hEq] at hR; simp [y₁.2] at hR
      · have := congrArg (fun z ↦ flipCoord z i) hEq
        simp only [flipCoord_flipCoord] at this; exact Subtype.ext this
  exact_mod_cast hcard

private lemma prob_disagree_chernoff_le {k : ℕ} (p : I) (i : Fin (k + 1)) (t : ℝ)
    (ht : t = 2 * (p : ℝ) * (1 - (p : ℝ)) * ((2 ^ k : ℕ) : ℝ) / 3) :
    (∑ f : (Fin (k + 1) → Bool) → Bool,
        if ((disagreePairs f i).card : ℝ) ≤ t then (dNo k p f).toReal else 0) ≤
      Real.exp (-(2 / 9 : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) * ((2 ^ k : ℕ) : ℝ)) := by
  classical
  let qR : ℝ := 2 * (p : ℝ) * (1 - (p : ℝ))
  let coinR : Bool → ℝ := fun b ↦ if b = true then (p : ℝ) else 1 - (p : ℝ)
  have hq0 : 0 ≤ qR := by have := unitInterval.nonneg p; have := unitInterval.le_one p; nlinarith
  have hq1 : qR ≤ 1 := by have := unitInterval.nonneg p; have := unitInterval.le_one p; nlinarith
  have hmarkov : (∑ f : (Fin (k + 1) → Bool) → Bool,
        if ((disagreePairs f i).card : ℝ) ≤ t then (dNo k p f).toReal else 0) ≤
      Real.exp t * ∑ f : (Fin (k + 1) → Bool) → Bool,
        (dNo k p f).toReal * Real.exp (-((disagreePairs f i).card : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f _ ↦ ?_
    by_cases hf : ((disagreePairs f i).card : ℝ) ≤ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h), mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg (Real.one_le_exp_iff.mpr (by linarith))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf)]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  have hrew : (∑ f : (Fin (k + 1) → Bool) → Bool,
        (dNo k p f).toReal * Real.exp (-((disagreePairs f i).card : ℝ))) =
      ∑ g : halfHyper i → Bool × Bool, ∏ y : halfHyper i,
        coinR (g y).1 * coinR (g y).2 * (if (g y).1 ≠ (g y).2 then Real.exp (-1) else 1) := by
    refine (Fintype.sum_equiv (splitBoolPairEquiv i).symm _ _ fun g ↦ ?_).symm
    have hdNo : (dNo k p ((splitBoolPairEquiv i).symm g)).toReal =
        ∏ y : halfHyper i, coinR (g y).1 * coinR (g y).2 := by
      rw [dNo_apply_toReal, ← (Fintype.prod_equiv (splitHyperEquiv i)
        (fun s ↦ coinR ((splitBoolPairEquiv i).symm g (splitHyperEquiv i s)))
        (fun x ↦ coinR ((splitBoolPairEquiv i).symm g x)) (fun _ ↦ rfl)),
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun y _ ↦ by
        change coinR ((splitBoolPairEquiv i).symm g y.1) *
          coinR ((splitBoolPairEquiv i).symm g (flipCoord y.1 i)) = coinR (g y).1 * coinR (g y).2
        rw [splitBoolPair_symm_fst, splitBoolPair_symm_snd]
    have hexp : Real.exp (-((disagreePairs ((splitBoolPairEquiv i).symm g) i).card : ℝ)) =
        ∏ y : halfHyper i, (if (g y).1 ≠ (g y).2 then Real.exp (-1) else 1) := by
      have hcard : ((disagreePairs ((splitBoolPairEquiv i).symm g) i).card : ℝ) =
          ∑ y : halfHyper i, (if (g y).1 ≠ (g y).2 then (1 : ℝ) else 0) := by
        simp only [disagreePairs, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, splitBoolPair_symm_fst, splitBoolPair_symm_snd]
      rw [hcard, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun y _ ↦ by split_ifs <;> simp
    rw [hdNo, hexp, ← Finset.prod_mul_distrib]
  have hfac : ∀ _ : halfHyper i, (∑ ab : Bool × Bool,
      coinR ab.1 * coinR ab.2 * (if ab.1 ≠ ab.2 then Real.exp (-1) else 1)) =
      qR * Real.exp (-1) + (1 - qR) := fun _ ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, not_true_eq_false,
      Bool.false_eq_true, coinR, qR]; ring
  rw [hrew, ← Fintype.prod_sum (fun (_ : halfHyper i) (ab : Bool × Bool) ↦
    coinR ab.1 * coinR ab.2 * (if ab.1 ≠ ab.2 then Real.exp (-1) else 1)),
    Finset.prod_congr rfl fun y _ ↦ hfac y, Finset.prod_const, Finset.card_univ,
    card_halfHyper] at hmarkov
  have hbase : 0 ≤ qR * Real.exp (-1) + (1 - qR) := by
    have := mul_nonneg hq0 (Real.exp_pos (-1 : ℝ)).le; linarith
  have hpow_le : (qR * Real.exp (-1) + (1 - qR)) ^ (2 ^ k) ≤
      Real.exp (qR * ((2 ^ k : ℕ) : ℝ) * (Real.exp (-1) - 1)) := by
    calc _ ≤ (Real.exp (qR * (Real.exp (-1) - 1))) ^ (2 ^ k) :=
          pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (qR * (Real.exp (-1) - 1))]) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp1 : Real.exp (-1 : ℝ) < 10 / 27 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hqN : 0 ≤ qR * ((2 ^ k : ℕ) : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg _)
  calc _ ≤ Real.exp t * (qR * Real.exp (-1) + (1 - qR)) ^ (2 ^ k) := hmarkov
    _ ≤ Real.exp t * Real.exp (qR * ((2 ^ k : ℕ) : ℝ) * (Real.exp (-1) - 1)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = Real.exp (t + qR * ((2 ^ k : ℕ) : ℝ) * (Real.exp (-1) - 1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [ht]; nlinarith)

private lemma union_bound_exp_le {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) + 1) * Real.exp (-(4 / 3 : ℝ) * k) ≤ 1 / 12 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hneg : Real.exp (-4 : ℝ) < 1 / 48 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; norm_num
      calc (48 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (-(4 / 3 : ℝ) * ((3 : ℕ) : ℝ)) = -4 by norm_num]; norm_num at hneg ⊢; linarith
  | succ k hk ih =>
    have hexp_inv : Real.exp (-(4 / 3 : ℝ)) ≤ 3 / 7 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (4 / 3 : ℝ)])
    have hratio : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hstep : (((k : ℝ) + 2) / ((k : ℝ) + 1)) * Real.exp (-(4 / 3 : ℝ)) ≤ 1 := by
      have := mul_le_mul hratio hexp_inv (Real.exp_pos _).le (by positivity); linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one,
      show -(4 / 3 : ℝ) * ((k : ℝ) + 1) = -(4 / 3 : ℝ) * k + -(4 / 3 : ℝ) by ring, Real.exp_add,
      show ((k : ℝ) + 1 + 1) * (Real.exp (-(4 / 3 : ℝ) * k) * Real.exp (-(4 / 3 : ℝ))) =
        ((((k : ℝ) + 2) / ((k : ℝ) + 1)) * Real.exp (-(4 / 3 : ℝ))) *
          (((k : ℝ) + 1) * Real.exp (-(4 / 3 : ℝ) * k)) by field_simp [hk1_pos.ne']; ring]
    calc _ ≤ 1 * (1 / 12) := mul_le_mul hstep ih (by positivity) (by norm_num)
      _ = 1 / 12 := one_mul _

/-- **Lemma 2.1**: For `k ≥ 3` and `6k / 2^k < p ≤ 1/2`, a random function from `dNo k p` is
`(p / 6)`-far from every `k`-junta with probability at least `11 / 12`. -/
theorem dNo_far_from_junta_prob {k : ℕ} (hk : 3 ≤ k) (p : I)
    (hlo : 6 * (k : ℝ) / (2 : ℝ) ^ k < (p : ℝ)) (hhi : (p : ℝ) ≤ 1 / 2) :
    (11 / 12 : ℝ) ≤ by
      classical
      exact ∑ f : (Fin (k + 1) → Bool) → Bool,
        if IsFarFromJunta k ((p : ℝ) / 6) f then (dNo k p f).toReal else 0 := by
  classical
  let qR : ℝ := 2 * (p : ℝ) * (1 - (p : ℝ))
  have hp_le_q : (p : ℝ) ≤ qR := by
    have := mul_nonneg (unitInterval.nonneg p) (by linarith : 0 ≤ 1 - 2 * (p : ℝ))
    linarith [show qR - (p : ℝ) = (p : ℝ) * (1 - 2 * (p : ℝ)) by ring]
  let t : ℝ := qR * ((2 ^ k : ℕ) : ℝ) / 3
  have hnot_far_le :
      (∑ f : (Fin (k + 1) → Bool) → Bool,
          if ¬ IsFarFromJunta k ((p : ℝ) / 6) f then (dNo k p f).toReal else 0) ≤
        ∑ i : Fin (k + 1), ∑ f : (Fin (k + 1) → Bool) → Bool,
          if ((disagreePairs f i).card : ℝ) ≤ t then (dNo k p f).toReal else 0 := by
    refine (Finset.sum_le_sum fun f _ ↦ ?_).trans Finset.sum_comm.le
    by_cases hf : ¬ IsFarFromJunta k ((p : ℝ) / 6) f
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h)]
      obtain ⟨i, hi⟩ := exists_coord_disagree_lt_of_not_isFar hf
      have h2k : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      have hlt_t : ((disagreePairs f i).card : ℝ) ≤ t := le_of_lt (hi.trans_le (by
        rw [show (p : ℝ) / 6 * (2 : ℝ) ^ (k + 1) = (p : ℝ) * ((2 ^ k : ℕ) : ℝ) / 3 by
          rw [pow_succ, h2k]; ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp_le_q (Nat.cast_nonneg _)) (by norm_num)))
      have hterm : (dNo k p f).toReal =
          if ((disagreePairs f i).card : ℝ) ≤ t then (dNo k p f).toReal else 0 :=
        (ite_eq_left_iff.mpr fun h ↦ absurd hlt_t h).symm
      nth_rw 1 [hterm]
      exact Finset.single_le_sum (f := fun j : Fin (k + 1) ↦
          if ((disagreePairs f j).card : ℝ) ≤ t then (dNo k p f).toReal else 0)
        (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf)]
      exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  have hterm_le : ∀ i : Fin (k + 1),
      (∑ f : (Fin (k + 1) → Bool) → Bool,
          if ((disagreePairs f i).card : ℝ) ≤ t then (dNo k p f).toReal else 0) ≤
        Real.exp (-(4 / 3 : ℝ) * k) := fun i ↦ by
    refine (prob_disagree_chernoff_le p i t rfl).trans (Real.exp_le_exp.mpr ?_)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hp_lo : 6 * (k : ℝ) < (p : ℝ) * (2 : ℝ) ^ k := (div_lt_iff₀ h2k_pos).mp hlo
    have hq_lo : 6 * (k : ℝ) ≤ qR * ((2 ^ k : ℕ) : ℝ) := by
      have h2k : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [h2k]; exact hp_lo.le.trans (mul_le_mul_of_nonneg_right hp_le_q h2k_pos.le)
    linarith
  have hnot_far_bound : (∑ f : (Fin (k + 1) → Bool) → Bool,
        if ¬ IsFarFromJunta k ((p : ℝ) / 6) f then (dNo k p f).toReal else 0) ≤ 1 / 12 :=
    (hnot_far_le.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)).trans
      (by simpa using union_bound_exp_le hk)
  have hsplit_sum :
      (∑ f : (Fin (k + 1) → Bool) → Bool,
          if IsFarFromJunta k ((p : ℝ) / 6) f then (dNo k p f).toReal else 0) +
        (∑ f : (Fin (k + 1) → Bool) → Bool,
          if ¬ IsFarFromJunta k ((p : ℝ) / 6) f then (dNo k p f).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun f _ ↦ by
      by_cases hf : IsFarFromJunta k ((p : ℝ) / 6) f <;> simp [hf]).trans
      (Cslib.Probability.PMF.sum_toReal (dNo k p))
  linarith

/-! ### Yao's Minimax Principle -/

private def queryRuleEquiv (D α : Type*) (q : ℕ) :
    PaperLib.QueryComplexity.QueryRule D α q ≃ (Fin q → D) × ((Fin q → α) → Bool) where
  toFun R := (R.queries, R.decideView)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma acceptProb_eq_sum_fintype {D α : Type*} {q : ℕ}
    (T : PaperLib.QueryComplexity.NonAdaptiveTester D α q)
    [Fintype (PaperLib.QueryComplexity.QueryRule D α q)] (f : D → α) :
    T.acceptProb f = ∑ R : PaperLib.QueryComplexity.QueryRule D α q,
        (T.dist R).toReal * (if R.accepts f = true then (1 : ℝ) else 0) := by
  have htot := Cslib.Probability.PMF.sum_toReal T.dist
  have hrej := T.rejectProb_eq_sum_fintype f
  have hadd := T.acceptProb_add_rejectProb f
  have hsplit : (∑ R : PaperLib.QueryComplexity.QueryRule D α q,
      (T.dist R).toReal * (if R.accepts f = true then (1 : ℝ) else 0)) +
      (∑ R : PaperLib.QueryComplexity.QueryRule D α q,
        (T.dist R).toReal * (if R.accepts f = false then (1 : ℝ) else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun R _ ↦ by cases R.accepts f <;> simp).trans htot
  linarith

private lemma accept_prob_le_pmfTVDist {m q : ℕ}
    (μ ν : PMF ((Fin m → Bool) → Bool)) (v : Fin q → (Fin m → Bool))
    (decide' : (Fin q → Bool) → Bool) :
    (∑ f : (Fin m → Bool) → Bool,
        (μ f).toReal * (if decide' (fun j ↦ f (v j)) = true then (1 : ℝ) else 0)) -
      (∑ f : (Fin m → Bool) → Bool,
        (ν f).toReal * (if decide' (fun j ↦ f (v j)) = true then (1 : ℝ) else 0)) ≤
      InformationTheory.pmfTVDist (queryResponsePMF μ v) (queryResponsePMF ν v) := by
  classical
  let B : Finset (Fin q → Bool) := Finset.univ.filter fun y ↦ decide' y = true
  have hpush : ∀ ρ : PMF ((Fin m → Bool) → Bool),
      (∑ f : (Fin m → Bool) → Bool,
          (ρ f).toReal * (if decide' (fun j ↦ f (v j)) = true then (1 : ℝ) else 0)) =
        ∑ y ∈ B, (queryResponsePMF ρ v y).toReal := fun ρ ↦ by
    simp_rw [queryResponsePMF_apply_toReal]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : decide' (fun j ↦ f (v j)) = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h), mul_one,
        Finset.sum_eq_single (fun j ↦ f (v j))]
      · simp
      · intro y _ hy; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
      · intro hmem; exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf), mul_zero]
      exact (Finset.sum_eq_zero fun y hy ↦ ite_eq_right_iff.mpr
        fun hEq ↦ absurd (hEq ▸ (Finset.mem_filter.mp hy).2) hf).symm
  rw [hpush μ, hpush ν, InformationTheory.pmfTVDist_def]
  have hsplit : (∑ y ∈ B, ((queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal)) +
      (∑ y ∈ Bᶜ, ((queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib,
      Cslib.Probability.PMF.sum_toReal, Cslib.Probability.PMF.sum_toReal, sub_self]
  have hB_le : (∑ y ∈ B, ((queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal)) ≤
      ∑ y ∈ B, |(queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal| :=
    Finset.sum_le_sum fun y _ ↦ le_abs_self _
  have hBc_le : -(∑ y ∈ Bᶜ, ((queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal)) ≤
      ∑ y ∈ Bᶜ, |(queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal| := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun y _ ↦ neg_le_abs _
  have hsum_abs := Finset.sum_add_sum_compl B
    (fun y ↦ |(queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal|)
  have hsub_B : (∑ y ∈ B, ((queryResponsePMF μ v y).toReal - (queryResponsePMF ν v y).toReal)) =
      (∑ y ∈ B, (queryResponsePMF μ v y).toReal) - (∑ y ∈ B, (queryResponsePMF ν v y).toReal) := by
    rw [Finset.sum_sub_distrib]
  linarith

/-- **Yao's Minimax Principle** for non-adaptive junta testing: a `(k, ε / 6)`-tester against
`dNo` and `dYes` yields an injective `q'`-tuple (`q' ≤ q`) of queries distinguishing the
response distributions by at least `5 / 18` in total variation distance. -/
theorem yao_minimax_junta {n k q : ℕ} (hkn : k + 1 ≤ n) (p : I) (ε : ℝ)
    (A : PaperLib.QueryComplexity.NonAdaptiveTester (Fin n → Bool) Bool q)
    (hA : TestsJuntas n k q (ε / 6) A)
    (hNo : (11 / 12 : ℝ) ≤ by
      classical
      exact ∑ f : (Fin (k + 1) → Bool) → Bool,
        if IsFarFromJunta k (ε / 6) f then (dNo k p f).toReal else 0) :
    ∃ q' : ℕ, q' ≤ q ∧ ∃ v : Fin q' → (Fin (k + 1) → Bool),
      Function.Injective v ∧ (5 / 18 : ℝ) ≤
        InformationTheory.pmfTVDist
          (queryResponsePMF (dYes k p) v) (queryResponsePMF (dNo k p) v) := by
  classical
  let _ : Fintype (PaperLib.QueryComplexity.QueryRule (Fin n → Bool) Bool q) :=
    Fintype.ofEquiv _ (queryRuleEquiv (Fin n → Bool) Bool q).symm
  have hYes_exp : (2 / 3 : ℝ) ≤ ∑ f : (Fin (k + 1) → Bool) → Bool,
      (dYes k p f).toReal * A.acceptProb (embedPrefix hkn f) := by
    rw [show (2 / 3 : ℝ) = ∑ f : (Fin (k + 1) → Bool) → Bool, (dYes k p f).toReal * (2 / 3) by
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    by_cases hf : f ∈ (dYes k p).support
    · exact mul_le_mul_of_nonneg_left
        (hA.1 _ (embedPrefix_isJunta hkn (dYes_mem_support_isJunta hf))) ENNReal.toReal_nonneg
    · simp [show dYes k p f = 0 by simpa [PMF.mem_support_iff] using hf]
  have hNo_exp : (∑ f : (Fin (k + 1) → Bool) → Bool,
      (dNo k p f).toReal * A.acceptProb (embedPrefix hkn f)) ≤ 7 / 18 := by
    have hle : (∑ f : (Fin (k + 1) → Bool) → Bool,
        (dNo k p f).toReal * A.acceptProb (embedPrefix hkn f)) ≤
        ∑ f : (Fin (k + 1) → Bool) → Bool,
          (dNo k p f).toReal * (if IsFarFromJunta k (ε / 6) f then (1 / 3 : ℝ) else 1) := by
      refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hf : IsFarFromJunta k (ε / 6) f
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h)]
        linarith [hA.2 _ (embedPrefix_isFarFromJunta hkn hf),
          A.acceptProb_add_rejectProb (embedPrefix hkn f)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf)]; exact A.acceptProb_le_one _
    have hsplit : (∑ f : (Fin (k + 1) → Bool) → Bool,
        (dNo k p f).toReal * (if IsFarFromJunta k (ε / 6) f then (1 / 3 : ℝ) else 1)) =
        (∑ f : (Fin (k + 1) → Bool) → Bool, (dNo k p f).toReal) - (2 / 3 : ℝ) *
          ∑ f : (Fin (k + 1) → Bool) → Bool,
            if IsFarFromJunta k (ε / 6) f then (dNo k p f).toReal else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> ring
    rw [hsplit, Cslib.Probability.PMF.sum_toReal] at hle; linarith
  have hrew : ∀ ρ : PMF ((Fin (k + 1) → Bool) → Bool),
      (∑ f : (Fin (k + 1) → Bool) → Bool, (ρ f).toReal * A.acceptProb (embedPrefix hkn f)) =
        ∑ R : PaperLib.QueryComplexity.QueryRule (Fin n → Bool) Bool q, (A.dist R).toReal *
          ∑ f : (Fin (k + 1) → Bool) → Bool,
            (ρ f).toReal * (if R.accepts (embedPrefix hkn f) = true then (1 : ℝ) else 0) :=
    fun ρ ↦ by
      simp_rw [acceptProb_eq_sum_fintype, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
  let diffR := fun R : PaperLib.QueryComplexity.QueryRule (Fin n → Bool) Bool q ↦
    (∑ f : (Fin (k + 1) → Bool) → Bool,
      (dYes k p f).toReal * (if R.accepts (embedPrefix hkn f) = true then (1 : ℝ) else 0)) -
    (∑ f : (Fin (k + 1) → Bool) → Bool,
      (dNo k p f).toReal * (if R.accepts (embedPrefix hkn f) = true then (1 : ℝ) else 0))
  have hdiff : (5 / 18 : ℝ) ≤ ∑ R, (A.dist R).toReal * diffR R := by
    simp_rw [diffR, mul_sub, Finset.sum_sub_distrib]
    rw [← hrew (dYes k p), ← hrew (dNo k p)]; linarith
  obtain ⟨R, hR⟩ : ∃ R : PaperLib.QueryComplexity.QueryRule (Fin n → Bool) Bool q,
      (5 / 18 : ℝ) ≤ diffR R := by
    by_contra hcon; push Not at hcon
    obtain ⟨R₀, hR₀⟩ := A.dist.support_nonempty
    have hR₀_pos : (0 : ℝ) < (A.dist R₀).toReal :=
      ENNReal.toReal_pos (by simpa [PMF.mem_support_iff] using hR₀) (A.dist.apply_ne_top R₀)
    have hstrict := Finset.sum_lt_sum
      (fun R _ ↦ mul_le_mul_of_nonneg_left (hcon R).le ENNReal.toReal_nonneg)
      ⟨R₀, Finset.mem_univ R₀, mul_lt_mul_of_pos_left (hcon R₀) hR₀_pos⟩
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hstrict; linarith
  rcases R with ⟨queries, decideView⟩
  let w : Fin q → (Fin (k + 1) → Bool) := fun j i ↦ queries j (Fin.castLE hkn i)
  let S : Finset (Fin (k + 1) → Bool) := Finset.univ.image w
  let e : S ≃ Fin S.card := S.equivFin
  let v : Fin S.card → (Fin (k + 1) → Bool) := fun l ↦ (e.symm l).1
  let idx : Fin q → Fin S.card := fun j ↦ e ⟨w j, Finset.mem_image_of_mem w (Finset.mem_univ j)⟩
  let decide' : (Fin S.card → Bool) → Bool := fun z ↦ decideView (fun j ↦ z (idx j))
  have hacc : ∀ f : (Fin (k + 1) → Bool) → Bool,
      (PaperLib.QueryComplexity.QueryRule.mk queries decideView).accepts (embedPrefix hkn f) =
        decide' (fun l ↦ f (v l)) := fun f ↦ by
    rw [PaperLib.QueryComplexity.QueryRule.accepts_mk]
    congr 1; ext j; have hvidx : v (idx j) = w j := by simp [v, idx]
    simp only [Function.comp_def, embedPrefix_apply]; rw [hvidx]
  dsimp only [diffR] at hR; simp_rw [hacc] at hR
  exact ⟨S.card, Finset.card_image_le.trans (by simp), v,
    Subtype.coe_injective.comp e.symm.injective,
    hR.trans (accept_prob_le_pmfTVDist (dYes k p) (dNo k p) v decide')⟩

/-! ### Lemma 2.7: Mixture Total Variation Bound -/

/-- Query response probabilities under `dYesMixture k p U hU` equal the uniform average of query
response probabilities under `dYesCoord k p i` over `i ∈ U`. -/
theorem queryResponsePMF_dYesMixture_apply_toReal {k q : ℕ} (p : I)
    (U : Finset (Fin (k + 1))) (hU : U.Nonempty) (v : Fin q → (Fin (k + 1) → Bool))
    (y : Fin q → Bool) :
    (queryResponsePMF (dYesMixture k p U hU) v y).toReal =
      (1 / (U.card : ℝ)) * ∑ i ∈ U, (queryResponsePMF (dYesCoord k p i) v y).toReal := by
  classical
  rw [queryResponsePMF_apply_toReal]
  have hbind : ∀ f : (Fin (k + 1) → Bool) → Bool, (dYesMixture k p U hU f).toReal =
      (1 / (U.card : ℝ)) * ∑ i ∈ U, (dYesCoord k p i f).toReal := fun f ↦ by
    rw [dYesMixture_eq_bind, PMF.bind_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe]
    rw [ENNReal.toReal_sum fun i _ ↦
      ENNReal.mul_ne_top (by simp [hU.card_ne_zero]) (PMF.apply_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    rw [← Finset.mul_sum, ← Finset.sum_coe_sort U (fun i ↦ (dYesCoord k p i f).toReal)]
  have hrew : (∑ f : (Fin (k + 1) → Bool) → Bool,
      if y = (fun j ↦ f (v j)) then (dYesMixture k p U hU f).toReal else 0) =
      ∑ f : (Fin (k + 1) → Bool) → Bool, (1 / (U.card : ℝ)) * ∑ i ∈ U,
        if y = (fun j ↦ f (v j)) then (dYesCoord k p i f).toReal else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp [hbind f]
  rw [hrew, ← Finset.mul_sum, Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    (queryResponsePMF_apply_toReal (dYesCoord k p i) v y).symm)

/-- **Lemma 2.7**: `d_TV(dYes(v), dNo(v)) ≤ d_TV(dYesMixture(v), dNo(v)) + (1 - |U| / (k + 1))`. -/
theorem lem_2_7 {k q : ℕ} (p : I) (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    (v : Fin q → (Fin (k + 1) → Bool)) :
    InformationTheory.pmfTVDist
        (queryResponsePMF (dYes k p) v) (queryResponsePMF (dNo k p) v) ≤
      InformationTheory.pmfTVDist
        (queryResponsePMF (dYesMixture k p U hU) v) (queryResponsePMF (dNo k p) v) +
        (1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  classical
  refine (InformationTheory.pmfTVDist_triangle _
    (queryResponsePMF (dYesMixture k p U hU) v) _).trans ?_
  rw [add_comm (InformationTheory.pmfTVDist (queryResponsePMF (dYes k p) v)
    (queryResponsePMF (dYesMixture k p U hU) v))]
  refine add_le_add_right ?_ _; rw [InformationTheory.pmfTVDist_def]
  let a : Fin (k + 1) → (Fin q → Bool) → ℝ :=
    fun i y ↦ (queryResponsePMF (dYesCoord k p i) v y).toReal
  let P_U : (Fin q → Bool) → ℝ := fun y ↦ (1 / (U.card : ℝ)) * ∑ i ∈ U, a i y
  have hU_card : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_ne_zero
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hU_le : U.card ≤ k + 1 := (Finset.card_le_univ U).trans (by simp)
  have hdelta_nn : 0 ≤ 1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hleR : (U.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hU_le
    linarith [show (U.card : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 from (div_le_one (by positivity)).mpr hleR]
  have hterm : ∀ y : Fin q → Bool,
      |(queryResponsePMF (dYes k p) v y).toReal -
          (queryResponsePMF (dYesMixture k p U hU) v y).toReal| ≤
        (1 / ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ Uᶜ, a i y) +
          (1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ)) * P_U y := fun y ↦ by
    rw [dYes_eq_mixture,
      queryResponsePMF_dYesMixture_apply_toReal p Finset.univ Finset.univ_nonempty,
      queryResponsePMF_dYesMixture_apply_toReal p U hU]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hsplit : ∑ i : Fin (k + 1), a i y = (∑ i ∈ U, a i y) + (∑ i ∈ Uᶜ, a i y) :=
      (Finset.sum_add_sum_compl U (fun i ↦ a i y)).symm
    have hPU_nn : 0 ≤ P_U y :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hUc_nn : 0 ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ Uᶜ, a i y) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [show (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), a i y -
        (1 / (U.card : ℝ)) * ∑ i ∈ U, a i y =
        (1 / ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ Uᶜ, a i y) -
          (1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ)) * P_U y by
      rw [hsplit]; dsimp only [P_U]; field_simp [hU_card, hk1]; ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hUc_nn, abs_of_nonneg (mul_nonneg hdelta_nn hPU_nn)])
  have hsum_a : ∀ i : Fin (k + 1), ∑ y : Fin q → Bool, a i y = 1 :=
    fun i ↦ Cslib.Probability.PMF.sum_toReal _
  have hsum_PU : ∑ y : Fin q → Bool, P_U y = 1 := by
    dsimp only [P_U]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hsum_a]; simp [hU_card]
  have hsum_Uc : (∑ y : Fin q → Bool, (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i ∈ Uᶜ, a i y) =
      1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hsum_a]
    have hcard_c : ((Uᶜ).card : ℝ) = ((k + 1 : ℕ) : ℝ) - (U.card : ℝ) := by
      have hsub := Finset.card_compl U; rw [Fintype.card_fin] at hsub; rw [hsub, Nat.cast_sub hU_le]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c]; field_simp [hk1]
  calc 1 / 2 * ∑ y : Fin q → Bool, |(queryResponsePMF (dYes k p) v y).toReal -
          (queryResponsePMF (dYesMixture k p U hU) v y).toReal|
      ≤ 1 / 2 * ∑ y : Fin q → Bool, ((1 / ((k + 1 : ℕ) : ℝ)) * (∑ i ∈ Uᶜ, a i y) +
            (1 - (U.card : ℝ) / ((k + 1 : ℕ) : ℝ)) * P_U y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hterm y) (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib, hsum_Uc, ← Finset.mul_sum, hsum_PU, mul_one]; ring

/-! ### Lemma 2.10: Explicit Formula for `tildeA` -/

private lemma queryResponsePMF_dYesCoord_eq_zero_of_not_mono {k q : ℕ} (p : I)
    (i : Fin (k + 1)) (v : Fin q → (Fin (k + 1) → Bool)) (y : Fin q → Bool)
    (hnot : ¬ isMonoDir v i y) :
    (queryResponsePMF (dYesCoord k p i) v y).toReal = 0 := by
  classical
  rw [queryResponsePMF_apply_toReal]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hf : y = (fun j ↦ f (v j))
  · by_cases hsup : f ∈ (dYesCoord k p i).support
    · exfalso; rw [dYesCoord_apply_map_eval, PMF.support_map] at hsup
      rcases hsup with ⟨g, _, rfl⟩
      exact hnot fun j₁ j₂ hj ↦ by
        rw [congrFun hf j₁, congrFun hf j₂, hj]
        dsimp only; rw [setCoordTrue_flipCoord]
    · simp [show dYesCoord k p i f = 0 by simpa [PMF.mem_support_iff] using hsup]
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

private lemma setCoordTrue_eq_iff_eq_or_flip {n : ℕ} (x₁ x₂ : Fin n → Bool) (i : Fin n) :
    setCoordTrue x₁ i = setCoordTrue x₂ i ↔ x₁ = x₂ ∨ x₂ = flipCoord x₁ i := by
  constructor
  · intro h
    by_cases hi : x₁ i = x₂ i
    · left; ext r; by_cases hr : r = i
      · exact hr ▸ hi
      · simpa [setCoordTrue_apply_ne _ hr] using congrFun h r
    · right; ext r; by_cases hr : r = i
      · subst hr; simp only [flipCoord_apply_same]; cases h1 : x₁ r <;> cases h2 : x₂ r <;> simp_all
      · simpa [flipCoord_apply_ne _ hr, setCoordTrue_apply_ne _ hr] using (congrFun h r).symm
  · rintro (rfl | rfl) <;> simp

private noncomputable def monoW {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (j : Fin q) : Fin n → Bool := setCoordTrue (v j) i

private noncomputable def monoS {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n) :
    Finset (Fin n → Bool) := Finset.univ.image (monoW v i)

private noncomputable def monoTarget {n q : ℕ} (v : Fin q → (Fin n → Bool)) (i : Fin n)
    (y : Fin q → Bool) (z : Fin n → Bool) : Bool :=
  if hz : z ∈ monoS v i then y (Finset.mem_image.mp hz).choose else false

private lemma monoTarget_apply {n q : ℕ} {v : Fin q → (Fin n → Bool)} (hv : Function.Injective v)
    {i : Fin n} {y : Fin q → Bool} (hmono : isMonoDir v i y) (j : Fin q) :
    monoTarget v i y (monoW v i j) = y j := by
  have hjS : monoW v i j ∈ monoS v i := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  simp only [monoTarget, hjS, dite_true]
  let j₀ := (Finset.mem_image.mp hjS).choose
  have hj₀ : monoW v i j₀ = monoW v i j := (Finset.mem_image.mp hjS).choose_spec.2
  rcases (setCoordTrue_eq_iff_eq_or_flip (v j₀) (v j) i).mp hj₀ with heq | hflip
  · change y j₀ = y j; rw [hv heq]
  · exact hmono j₀ j hflip

private lemma queryResponsePMF_dYesCoord_eq_prod_target {k q : ℕ} (p : I)
    (i : Fin (k + 1)) {v : Fin q → (Fin (k + 1) → Bool)} (hv : Function.Injective v)
    (y : Fin q → Bool) (hmono : isMonoDir v i y) :
    (queryResponsePMF (dYesCoord k p i) v y).toReal =
      ∏ z ∈ monoS v i, (if monoTarget v i y z = true then (p : ℝ) else 1 - (p : ℝ)) := by
  classical
  rw [queryResponsePMF_apply_toReal]
  have hswap : (∑ f : (Fin (k + 1) → Bool) → Bool,
      if y = (fun j ↦ f (v j)) then (dYesCoord k p i f).toReal else 0) =
      ∑ g : (Fin (k + 1) → Bool) → Bool,
        if y = (fun j ↦ g (monoW v i j)) then (dNo k p g).toReal else 0 := by
    have hmap : ∀ f : (Fin (k + 1) → Bool) → Bool,
        (dYesCoord k p i f).toReal = ∑ g : (Fin (k + 1) → Bool) → Bool,
          if f = (fun x ↦ g (setCoordTrue x i)) then (dNo k p g).toReal else 0 := fun f ↦ by
      rw [dYesCoord_apply_map_eval, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> simp
      · intro g _; split_ifs <;> simp [PMF.apply_ne_top]
    have hinner : ∀ f : (Fin (k + 1) → Bool) → Bool,
        (if y = (fun j ↦ f (v j)) then (dYesCoord k p i f).toReal else 0) =
          ∑ g : (Fin (k + 1) → Bool) → Bool,
            if f = (fun x ↦ g (setCoordTrue x i)) ∧ y = (fun j ↦ g (monoW v i j)) then
              (dNo k p g).toReal else 0 := fun f ↦ by
      rw [hmap f]
      by_cases hf : y = (fun j ↦ f (v j))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hfg : f = (fun x ↦ g (setCoordTrue x i))
        · have hy : y = fun j ↦ g (monoW v i j) := by rw [hf, hfg]; rfl
          simp [hfg, hy]
        · simp [hfg]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf)]
        exact (Finset.sum_eq_zero fun g _ ↦
          ite_eq_right_iff.mpr fun hc ↦ absurd (by rw [hc.2, hc.1]; rfl) hf).symm
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : y = (fun j ↦ g (monoW v i j))
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h),
        Finset.sum_eq_single (fun x ↦ g (setCoordTrue x i))]
      · simp [hg]
      · intro f _ hne; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hne
      · intro hm; exfalso; exact hm (Finset.mem_univ _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
      exact Finset.sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hg
  let e := (monoS v i).equivFin
  let u : Fin (monoS v i).card → (Fin (k + 1) → Bool) := fun l ↦ (e.symm l).1
  let yu : Fin (monoS v i).card → Bool := fun l ↦ monoTarget v i y (u l)
  have hcond : ∀ g : (Fin (k + 1) → Bool) → Bool,
      (y = fun j ↦ g (monoW v i j)) ↔ (yu = fun l ↦ g (u l)) := fun g ↦
    ⟨fun hg ↦ funext fun l ↦ by
      rcases Finset.mem_image.mp (e.symm l).2 with ⟨j, _, hj⟩
      rw [show yu l = monoTarget v i y (monoW v i j) by simp [yu, u, hj],
        monoTarget_apply hv hmono j, congrFun hg j, hj],
     fun hg ↦ funext fun j ↦ by
      have h1 := congrFun hg (e ⟨monoW v i j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      simp only [yu, u, Equiv.symm_apply_apply, monoTarget_apply hv hmono j] at h1; exact h1⟩
  have hwt := dNo_queryResponsePMF_eq_wtEps k (monoS v i).card p u
    (Subtype.coe_injective.comp e.symm.injective) yu
  rw [queryResponsePMF_apply_toReal, wtEps_eq] at hwt
  rw [hswap]; simp_rw [hcond]
  rw [hwt, ← Finset.prod_coe_sort (monoS v i)
    (fun z ↦ if monoTarget v i y z = true then (p : ℝ) else 1 - (p : ℝ))]
  exact (Fintype.prod_equiv e
    (fun z : monoS v i ↦ if monoTarget v i y z.1 = true then (p : ℝ) else 1 - (p : ℝ))
    (fun l : Fin (monoS v i).card ↦ if yu l = true then (p : ℝ) else 1 - (p : ℝ))
    fun z ↦ by simp [yu, u]).symm

private lemma queryResponsePMF_dYesCoord_eq_iBias_mul {k q : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : Fin (k + 1))
    {v : Fin q → (Fin (k + 1) → Bool)} (hv : Function.Injective v)
    (y : Fin q → Bool) (hmono : isMonoDir v i y) :
    (queryResponsePMF (dYesCoord k p i) v y).toReal = iBias p v i y * wtEps p y := by
  classical
  rw [queryResponsePMF_dYesCoord_eq_prod_target p i hv y hmono]
  let coinR : Bool → ℝ := fun b ↦ if b = true then (p : ℝ) else 1 - (p : ℝ)
  let rep : Fin q → Prop := fun j ↦ ∀ j' : Fin q, j' < j → monoW v i j' ≠ monoW v i j
  let E : Finset (Fin q × Fin q) := Finset.univ.filter fun e : Fin q × Fin q ↦
    e.1 < e.2 ∧ v e.2 = flipCoord (v e.1) i
  have hrep_prod : (∏ z ∈ monoS v i, coinR (monoTarget v i y z)) =
      ∏ j ∈ Finset.univ.filter rep, coinR (y j) := by
    symm; refine Finset.prod_bij (fun j _ ↦ monoW v i j)
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) ?_ ?_
      (fun j _ ↦ by rw [monoTarget_apply hv hmono j])
    · intro j₁ hj₁ j₂ hj₂ hw; rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact False.elim ((Finset.mem_filter.mp hj₂).2 j₁ hlt hw)
      · rfl
      · exact False.elim ((Finset.mem_filter.mp hj₁).2 j₂ hgt hw.symm)
    · intro z hz; let fib := Finset.univ.filter fun j : Fin q ↦ monoW v i j = z
      have hne : fib.Nonempty := by
        rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ := fib.min' hne
      refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' hlt hw ↦ ?_⟩,
        (Finset.mem_filter.mp (Finset.min'_mem fib hne)).2⟩
      exact absurd (fib.min'_le j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hw.trans (Finset.mem_filter.mp (Finset.min'_mem fib hne)).2⟩)) (not_le_of_gt hlt)
  have hnonrep_prod : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ rep j), coinR (y j)) =
      (p : ℝ) ^ countOneOne v i y * (1 - (p : ℝ)) ^ countZeroZero v i y := by
    have hbij : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ rep j), coinR (y j)) =
        ∏ e ∈ E, coinR (y e.1) := by
      symm; refine Finset.prod_bij (fun e _ ↦ e.2) ?_ ?_ ?_
        (fun e he ↦ congrArg coinR (hmono e.1 e.2 (Finset.mem_filter.mp he).2.2))
      · intro e he; obtain ⟨hlt, hflip⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr ↦ hr e.1 hlt (by simp [monoW,
          hflip])⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hf1 := (Finset.mem_filter.mp he₁).2.2; have hf2 := (Finset.mem_filter.mp he₂).2.2
        exact Prod.ext (hv (by simpa [hf1, hf2] using congrArg (fun j ↦ flipCoord (v j) i) heq)) heq
      · intro j hj; have hnot := (Finset.mem_filter.mp hj).2
        simp only [rep, not_forall, not_not] at hnot; rcases hnot with ⟨j', hlt, hw⟩
        have hflip : v j = flipCoord (v j') i := by
          rcases (setCoordTrue_eq_iff_eq_or_flip (v j') (v j) i).mp hw with heq | hfl
          · exact False.elim (hlt.ne (hv heq))
          · exact hfl
        exact ⟨(j', j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hflip⟩, rfl⟩
    have hcompl : (E.filter fun e ↦ ¬ y e.1 = true) = E.filter fun e ↦ y e.1 = false := by
      ext e; simp [Bool.not_eq_true]
    have hsplitE : (∏ e ∈ E, coinR (y e.1)) =
        (∏ _ ∈ E.filter (fun e ↦ y e.1 = true), (p : ℝ)) *
          (∏ _ ∈ E.filter (fun e ↦ y e.1 = false), (1 - (p : ℝ))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ y e.1 = true), hcompl]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun e he ↦ by simp [coinR, (Finset.mem_filter.mp he).2])
        (Finset.prod_congr rfl fun e he ↦ by simp [coinR, (Finset.mem_filter.mp he).2])
    have h11 : (E.filter fun e ↦ y e.1 = true).card = countOneOne v i y := by
      rw [countOneOne_eq]; congr 1; ext e
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hlt, hflip⟩, hy1⟩ ↦ ⟨hlt, hflip, hy1, by rw [← hmono e.1 e.2 hflip, hy1]⟩,
        fun ⟨hlt, hflip, hy1, _⟩ ↦ ⟨⟨hlt, hflip⟩, hy1⟩⟩
    have h00 : (E.filter fun e ↦ y e.1 = false).card = countZeroZero v i y := by
      rw [countZeroZero_eq]; congr 1; ext e
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hlt, hflip⟩, hy1⟩ ↦ ⟨hlt, hflip, hy1, by rw [← hmono e.1 e.2 hflip, hy1]⟩,
        fun ⟨hlt, hflip, hy1, _⟩ ↦ ⟨⟨hlt, hflip⟩, hy1⟩⟩
    rw [hbij, hsplitE, Finset.prod_const, Finset.prod_const, h11, h00]
  have hwt : wtEps p y = (∏ j ∈ Finset.univ.filter rep, coinR (y j)) *
      (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ rep j), coinR (y j)) := by
    rw [wtEps_eq]; exact (Finset.prod_filter_mul_prod_filter_not Finset.univ rep _).symm
  rw [hwt, hnonrep_prod, ← hrep_prod, iBias_eq]
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'; have h1p_ne : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
  dsimp only [coinR]; field_simp [hp_ne, h1p_ne]

/-- **Lemma 2.10**: For `0 < p < 1`, nonempty `U`, and injective query tuple `v`, the likelihood
ratio `tildeA k p U hU v y` equals the average over `i ∈ U` of `1[y is i-mono] * iBias p v i y`. -/
theorem lem_2_10 {k q : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (U : Finset (Fin (k + 1))) (hU : U.Nonempty)
    {v : Fin q → (Fin (k + 1) → Bool)} (hv : Function.Injective v) (y : Fin q → Bool) :
    tildeA k p U hU v y =
      (1 / (U.card : ℝ)) * by
        classical
        exact ∑ i ∈ U, (if isMonoDir v i y then iBias p v i y else 0) := by
  classical
  rw [tildeA_eq_div, queryResponsePMF_dYesMixture_apply_toReal p U hU v y]
  have hwt_pos : 0 < wtEps p y := by
    rw [wtEps_eq]; exact Finset.prod_pos fun j _ ↦ by split_ifs <;> linarith
  have hterm : ∀ i ∈ U, (queryResponsePMF (dYesCoord k p i) v y).toReal / wtEps p y =
      if isMonoDir v i y then iBias p v i y else 0 := fun i _ ↦ by
    by_cases hmono : isMonoDir v i y
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmono h),
        queryResponsePMF_dYesCoord_eq_iBias_mul hp0 hp1 i hv y hmono,
        mul_div_cancel_right₀ _ hwt_pos.ne']
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmono),
        queryResponsePMF_dYesCoord_eq_zero_of_not_mono p i v y hmono, zero_div]
  rw [mul_div_assoc, Finset.sum_div]; exact congrArg _ (Finset.sum_congr rfl hterm)

end Papers.lipics_ccc_2015_264
