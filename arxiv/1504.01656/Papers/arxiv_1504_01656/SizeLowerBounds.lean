module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Lauria, Jakob Nordström, "Tight
   Size-Degree Bounds for Sums-of-Squares Proofs", arXiv:1504.01656,
   https://arxiv.org/abs/1504.01656. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_1504_01656.Relativization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Restrictions and Relativized SOS Size Lower Bounds

This module formalizes Section 4.2 (`sec:size-lower-bounds`) of Massimo Lauria and Jakob
Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`): the random
restriction distribution `P` (Definition 4.8, `def:restriction`), the restriction collapse from
`relativize k m F[m]` to `F[k]` (Observation 4.9, `obs:restriction-yields-Fk`), the strong
restriction lemma (Lemma 4.10, `lmm:StrongRestriction`), and the SOS size lower bound theorem
(Theorem 4.11, `thm:size-lower-bounds`).

## Main definitions

* `Papers.arxiv_1504_01656.log2`: base-2 real logarithm `Real.log x / Real.log 2`.
* `Papers.arxiv_1504_01656.RelSample`, `canonEmb`, `relRestriction`: the finite uniform sample
  space for random restrictions of a `k`-relativized formula (Definition 4.8, `def:restriction`).

## Main results

* `Papers.arxiv_1504_01656.restrict_relativized_sos`: restricting an SOS refutation of
  `relativize k m φ_m` by any `ρ ∈ P` yields an SOS refutation of `φ_k` with bounded domain-degree
  (Observation 4.9, `obs:restriction-yields-Fk`).
* `Papers.arxiv_1504_01656.strong_restriction_lemma`: strict probability bound
  `< (4 * k * log2 m) ^ k / m ^ ℓ` for any monomial or box-indicator to survive with
  domain-degree `≥ ℓ` (Lemma 4.10, `lmm:StrongRestriction`).
* `Papers.arxiv_1504_01656.relativized_sos_size_lower_bound` and
  `relativized_pure_sos_size_lower_bound`: SOS size lower bounds
  `m ^ ((ℓ + 2) / 3) / (4 * k * log2 m) ^ k < r.size` (general SOS) and
  `m ^ ((ℓ + 1) / 2) / (4 * k * log2 m) ^ k < r.size` (pure SOS) (Theorem 4.11,
  `thm:size-lower-bounds`).
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Base-2 Logarithm Helpers -/

/-- Base-2 logarithm `log₂ x = ln x / ln 2`. -/
@[expose] noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

theorem log2_eq_div (x : ℝ) : log2 x = Real.log x / Real.log 2 := by
  rfl

theorem log2_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

theorem four_le_log2_of_ge_sixteen {m : ℕ} (hm : 16 ≤ m) : 4 ≤ log2 (m : ℝ) := by
  unfold log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have h16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [← hlog16]
  exact Real.log_le_log (by norm_num) h16

theorem two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (log2 x) = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [mul_div_cancel₀ _ hne, Real.exp_log hx]

theorem inv_two_pow_le_inv_pow_of_ge_mul_log2 {m ℓ t : ℕ} (hm : 1 ≤ m)
    (ht : (ℓ : ℝ) * log2 (m : ℝ) ≤ (t : ℝ)) :
    (1 / 2 : ℝ) ^ t ≤ 1 / (m : ℝ) ^ ℓ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hml_le : (m : ℝ) ^ ℓ ≤ (2 : ℝ) ^ t := by
    have hpow : (m : ℝ) ^ ℓ = (2 : ℝ) ^ ((ℓ : ℝ) * log2 (m : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_log2 hm_pos,
        Real.rpow_natCast]
    rw [hpow, ← Real.rpow_natCast (2 : ℝ) t]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
  rw [one_div_pow, one_div, one_div]
  exact inv_anti₀ (by positivity) hml_le

/-! ### Definition 4.8: Random Restrictions for Relativized Formulas -/

/-- The finite uniform sample space for random restrictions of a `k`-relativized formula over
domain `Fin m` and auxiliary index type `Aux`: a uniform `k`-subset `D ⊆ Fin m` paired with
uniform independent random bits on `Fin m × Aux` (used on indices outside `D`). -/
abbrev RelSample (k m : ℕ) (Aux : Type*) : Type _ :=
  { D : Finset (Fin m) // D.card = k } × (Fin m → Aux → Bool)

/-- Canonical injection `Fin k ↪ Fin m` enumerating a `k`-subset `D ⊆ Fin m`. -/
noncomputable def canonEmb {k m : ℕ} (D : { D : Finset (Fin m) // D.card = k }) : Fin k ↪ Fin m :=
  let e : Fin k ≃ ↥D.1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, D.2])).symm
  ⟨fun r ↦ (e r).1, fun a b h ↦ e.injective (Subtype.ext h)⟩

theorem canonEmb_mem {k m : ℕ} (D : { D : Finset (Fin m) // D.card = k }) (r : Fin k) :
    canonEmb D r ∈ D.1 := by
  unfold canonEmb
  let e : Fin k ≃ ↥D.1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, D.2])).symm
  exact (e r).2

theorem canonEmb_surj {k m : ℕ} (D : { D : Finset (Fin m) // D.card = k })
    {i : Fin m} (hi : i ∈ D.1) : ∃ r : Fin k, canonEmb D r = i := by
  unfold canonEmb
  let e : Fin k ≃ ↥D.1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, D.2])).symm
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

/-- **Definition 4.8 (`def:restriction`)**: The partial assignment `ρ` sampled from
`(D, bits) : RelSample k m Aux`:
* fixes `gᵢ = 1` if `i ∈ D` and `0` otherwise, extended to satisfy `THR_k(g)` via
  `thresholdWitness`;
* fixes every base variable `(i, a)` with `i ∉ D` to `bits i a`;
* leaves every base variable `(i, a)` with `i ∈ D` unset (`none`). -/
noncomputable def relRestriction {k m : ℕ} {Aux : Type*}
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool) :
    RelVar k m Aux → Option Bool
  | .thr v => some (thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) v)
  | .base i a => if i ∈ D.1 then none else some (bits i a)

theorem card_relSample (k m : ℕ) (Aux : Type*) [Fintype Aux] [DecidableEq Aux] :
    Fintype.card (RelSample k m Aux) = m.choose k * 2 ^ (m * Fintype.card Aux) := by
  classical
  have hD : Fintype.card { D : Finset (Fin m) // D.card = k } = m.choose k := by
    have hbij : Fintype.card { D : Finset (Fin m) // D.card = k } =
        (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun D ↦ ⟨D.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, D.2⟩⟩
          invFun := fun D ↦ ⟨D.1, (Finset.mem_powersetCard.1 D.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbits : Fintype.card (Fin m → Aux → Bool) = 2 ^ (m * Fintype.card Aux) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
      mul_comm]
  rw [Fintype.card_prod, hD, hbits]

/-! ### Observation 4.9: Restricting a Relativized SOS Refutation Yields a Refutation of `F[k]` -/

/-- Domain projection `Fin k × Aux → Option (Fin k)` for base symmetric formulas. -/
@[expose] def pairDom {k : ℕ} {Aux : Type*} (v : Fin k × Aux) : Option (Fin k) :=
  some v.1

/-- Combined restriction-and-pullback `ℝ`-algebra homomorphism
`MultilinPoly (RelVar k m Aux) →ₐ[ℝ] MultilinPoly (Fin k × Aux)` induced by `(D, bits)`. -/
private noncomputable def pullRestrictHom {k m : ℕ} {Aux : Type*} [DecidableEq Aux]
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool) :
    MultilinPoly (RelVar k m Aux) →ₐ[ℝ] MultilinPoly (Fin k × Aux) :=
  liftHom
    (fun v ↦
      match v with
      | .thr u => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u then 1 else 0
      | .base i a =>
        if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
        else if bits i a then 1 else 0)
    (fun v ↦ by
      cases v with
      | thr u => dsimp only; split_ifs <;> simp
      | base i a =>
        dsimp only
        by_cases hi : i ∈ D.1
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; split_ifs <;> simp)

private theorem pullRestrictHom_litPoly_eq_ite {k m : ℕ} {Aux : Type*} [DecidableEq Aux]
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    (v : RelVar k m Aux) (b : Bool) :
    pullRestrictHom D bits (litPoly v b) =
      match relRestriction D bits v with
      | some b' => if b' = b then 1 else 0
      | none =>
        match v with
        | .thr _ => 1
        | .base i a =>
          if hi : i ∈ D.1 then litPoly (Classical.choose (canonEmb_surj D hi), a) b else 1 := by
  cases v with
  | thr u =>
    cases b <;> cases h : thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u <;>
      simp [pullRestrictHom, relRestriction, litPoly_true, litPoly_false, h]
  | base i a =>
    by_cases hi : i ∈ D.1
    · cases b <;> simp [pullRestrictHom, relRestriction, litPoly_true, litPoly_false, hi]
    · cases b <;> cases h : bits i a <;>
        simp [pullRestrictHom, relRestriction, litPoly_true, litPoly_false, hi, h]

private theorem pullRestrictHom_domDegree_monomial {k m : ℕ} {Aux : Type*} [DecidableEq Aux]
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    (s : Finset (RelVar k m Aux)) (c : ℝ) :
    (∀ v ∈ s, relRestriction D bits v ≠ some false) →
    domDegree pairDom (pullRestrictHom D bits (monomial s c)) ≤
      (domIndices relDom (s.filter fun v ↦ (relRestriction D bits v).isNone)).card := by
  intro hsurv
  rw [pullRestrictHom, liftHom_monomial]
  refine (domDegree_smul_le _ _ _).trans ?_
  let sKeep := s.filter fun v ↦ (relRestriction D bits v).isNone
  let fBase : RelVar k m Aux → Finset (Fin k × Aux)
    | .thr _ => ∅
    | .base i a => if hi : i ∈ D.1 then {(Classical.choose (canonEmb_surj D hi), a)} else ∅
  let S' : Finset (Fin k × Aux) := sKeep.biUnion fBase
  have hprod : (∏ v ∈ s,
      match v with
      | .thr u => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u then
          (1 : MultilinPoly (Fin k × Aux)) else 0
      | .base i a =>
        if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
        else if bits i a then 1 else 0) = monomial S' 1 := by
    rw [← prod_var, ← Finset.prod_filter_mul_prod_filter_not s
      (fun v ↦ (relRestriction D bits v).isNone = true)]
    have hright : (∏ v ∈ s.filter (fun v ↦ ¬ (relRestriction D bits v).isNone = true),
        match v with
        | .thr u => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u then
            (1 : MultilinPoly (Fin k × Aux)) else 0
        | .base i a =>
          if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
          else if bits i a then 1 else 0) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      obtain ⟨hvs, hnot⟩ := Finset.mem_filter.1 hv
      have hne := hsurv v hvs
      cases v with
      | thr u =>
        simp only [relRestriction] at hne
        cases h : thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u
        · simp [h] at hne
        · simp [h]
      | base i a =>
        by_cases hi : i ∈ D.1
        · simp [relRestriction, hi] at hnot
        · simp only [relRestriction, hi, ↓reduceIte] at hne
          cases h : bits i a
          · simp [h] at hne
          · simp [hi, h]
    rw [hright, mul_one]
    have hS'_eq : ∏ v ∈ sKeep,
        (match v with
        | .thr u => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u then
            (1 : MultilinPoly (Fin k × Aux)) else 0
        | .base i a =>
          if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
          else if bits i a then 1 else 0) = ∏ p ∈ S', var p := by
      have hsub : ∀ v ∈ sKeep, (match v with
          | .thr u => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) u then
              (1 : MultilinPoly (Fin k × Aux)) else 0
          | .base i a =>
            if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
            else if bits i a then 1 else 0) = ∏ p ∈ fBase v, var p := fun v hv ↦ by
        have hisn := (Finset.mem_filter.1 hv).2
        cases v with
        | thr u => simp [relRestriction] at hisn
        | base i a =>
          by_cases hi : i ∈ D.1
          · simp [fBase, hi]
          · simp [relRestriction, hi] at hisn
      rw [Finset.prod_congr rfl hsub]
      have hbi : ∀ (t : Finset (RelVar k m Aux)),
          (∏ v ∈ t, ∏ p ∈ fBase v, var p) = ∏ p ∈ t.biUnion fBase, var p := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t' hat ih =>
          rw [Finset.prod_insert hat, ih, prod_var, prod_var, monomial_mul_monomial, mul_one,
            ← Finset.biUnion_insert, prod_var]
      exact hbi sKeep
    exact hS'_eq
  rw [hprod]
  refine (domDegree_monomial_le pairDom S' 1).trans ?_
  have hcard : (domIndices pairDom S').card ≤ (domIndices relDom sKeep).card := by
    have himg : (domIndices pairDom S').image (canonEmb D) ⊆ domIndices relDom sKeep := by
      intro i hi
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨⟨r', a⟩, hpS, hr'⟩ := (mem_domIndices pairDom S' r).1 hr
      simp only [pairDom, Option.some.injEq] at hr'; subst hr'
      obtain ⟨v, hvs, hpv⟩ := Finset.mem_biUnion.1 hpS
      cases v with
      | thr u => simp [fBase] at hpv
      | base i' a' =>
        by_cases hi' : i' ∈ D.1
        · simp only [fBase, hi', ↓reduceDIte, Finset.mem_singleton, Prod.mk.injEq] at hpv
          obtain ⟨hreq, rfl⟩ := hpv
          rw [hreq, Classical.choose_spec (canonEmb_surj D hi')]
          exact (mem_domIndices relDom sKeep i').2 ⟨.base i' a, hvs, rfl⟩
        · simp [fBase, hi'] at hpv
    rw [← Finset.card_image_of_injective (domIndices pairDom S') (canonEmb D).injective]
    exact Finset.card_le_card himg
  exact hcard

private theorem pullRestrictHom_monomial_zero {k m : ℕ} {Aux : Type*} [DecidableEq Aux]
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    (s : Finset (RelVar k m Aux)) (c : ℝ) {v : RelVar k m Aux} (hv : v ∈ s)
    (hfalse : relRestriction D bits v = some false) :
    pullRestrictHom D bits (monomial s c) = 0 := by
  rw [pullRestrictHom, liftHom_monomial]
  suffices h0 : (∏ u ∈ s,
      match u with
      | .thr w => if thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D) w then
          (1 : MultilinPoly (Fin k × Aux)) else 0
      | .base i a =>
        if hi : i ∈ D.1 then var (Classical.choose (canonEmb_surj D hi), a)
        else if bits i a then 1 else 0) = 0 by
    rw [h0, smul_zero]
  refine Finset.prod_eq_zero hv ?_
  cases v with
  | thr w =>
    simp only [relRestriction, Option.some.injEq] at hfalse
    simp [hfalse]
  | base i a =>
    by_cases hi : i ∈ D.1
    · simp [relRestriction, hi] at hfalse
    · simp only [relRestriction, hi, ↓reduceIte, Option.some.injEq] at hfalse
      simp [hi, hfalse]

private theorem indicator_eq_prod {V : Type*} [DecidableEq V] (s : Finset V) (β : V → Bool) :
    indicator s β = ∏ v ∈ s, litPoly v (β v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [indicator_insert ha, Finset.prod_insert ha, ih]

private theorem pullRestrictHom_indicator_decomp {k m : ℕ} {Aux : Type*} [DecidableEq Aux]
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    (s : Finset (RelVar k m Aux)) (β : RelVar k m Aux → Bool) :
    pullRestrictHom D bits (indicator s β) = 0 ∨
      ∃ (s' : Finset (Fin k × Aux)) (β' : Fin k × Aux → Bool),
        (∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v) ∧
        (domIndices pairDom s').card ≤
          (domIndices relDom (s.filter fun v ↦ (relRestriction D bits v).isNone)).card ∧
        pullRestrictHom D bits (indicator s β) = indicator s' β' := by
  by_cases hcompat : ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v
  · right
    let sKeep := s.filter fun v ↦ (relRestriction D bits v).isNone
    let fBase : RelVar k m Aux → Finset (Fin k × Aux)
      | .thr _ => ∅
      | .base i a => if hi : i ∈ D.1 then {(Classical.choose (canonEmb_surj D hi), a)} else ∅
    let s' : Finset (Fin k × Aux) := sKeep.biUnion fBase
    let β' : Fin k × Aux → Bool := fun p ↦ β (.base (canonEmb D p.1) p.2)
    have hcard : (domIndices pairDom s').card ≤ (domIndices relDom sKeep).card := by
      have himg : (domIndices pairDom s').image (canonEmb D) ⊆ domIndices relDom sKeep := by
        intro i hi
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨⟨r', a⟩, hpS, hr'⟩ := (mem_domIndices pairDom s' r).1 hr
        simp only [pairDom, Option.some.injEq] at hr'; subst hr'
        obtain ⟨v, hvs, hpv⟩ := Finset.mem_biUnion.1 hpS
        cases v with
        | thr _ => simp [fBase] at hpv
        | base i' a' =>
          by_cases hi' : i' ∈ D.1
          · simp only [fBase, hi', ↓reduceDIte, Finset.mem_singleton, Prod.mk.injEq] at hpv
            obtain ⟨hreq, rfl⟩ := hpv
            rw [hreq, Classical.choose_spec (canonEmb_surj D hi')]
            exact (mem_domIndices relDom sKeep i').2 ⟨.base i' a, hvs, rfl⟩
          · simp [fBase, hi'] at hpv
      rw [← Finset.card_image_of_injective (domIndices pairDom s') (canonEmb D).injective]
      exact Finset.card_le_card himg
    refine ⟨s', β', hcompat, hcard, ?_⟩
    rw [indicator_eq_prod, map_prod, ← Finset.prod_filter_mul_prod_filter_not s
      (fun v ↦ (relRestriction D bits v).isNone = true)]
    have hright : (∏ v ∈ s.filter (fun v ↦ ¬ (relRestriction D bits v).isNone = true),
        pullRestrictHom D bits (litPoly v (β v))) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      obtain ⟨hvs, hnot⟩ := Finset.mem_filter.1 hv
      rw [pullRestrictHom_litPoly_eq_ite]
      cases hρ : relRestriction D bits v with
      | none => simp [hρ] at hnot
      | some b' => simp [hcompat v hvs b' hρ]
    rw [hright, mul_one]
    have hleft : ∀ v ∈ sKeep, pullRestrictHom D bits (litPoly v (β v)) =
        ∏ p ∈ fBase v, litPoly p (β' p) := fun v hv ↦ by
      have hisn := (Finset.mem_filter.1 hv).2
      rw [pullRestrictHom_litPoly_eq_ite]
      cases v with
      | thr u => simp [relRestriction] at hisn
      | base i a =>
        by_cases hi : i ∈ D.1
        · simp only [relRestriction, hi, ↓reduceIte, ↓reduceDIte, fBase, Finset.prod_singleton, β',
            Classical.choose_spec (canonEmb_surj D hi)]
        · simp [relRestriction, hi] at hisn
    rw [Finset.prod_congr rfl hleft]
    have hbiUnion : ∀ (t : Finset (RelVar k m Aux)),
        (∏ v ∈ t, ∏ p ∈ fBase v, litPoly p (β' p)) =
          indicator (t.biUnion fBase) β' := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' hat ih =>
        rw [Finset.prod_insert hat, ih, Finset.biUnion_insert, ← indicator_eq_prod (fBase a) β']
        refine (indicator_union_of_agree (s := fBase a) (t := t'.biUnion fBase)
          (β := β') (γ := β') fun _ _ _ ↦ rfl).trans ?_
        congr 1; funext p; split_ifs <;> rfl
    exact hbiUnion sKeep
  · left
    push Not at hcompat
    obtain ⟨v, hvs, b', hρv, hne⟩ := hcompat
    rw [indicator_eq_prod, map_prod]
    refine Finset.prod_eq_zero hvs ?_
    rw [pullRestrictHom_litPoly_eq_ite, hρv]
    simp [hne]

/-- **Observation 4.9 (`obs:restriction-yields-Fk`, SOS form)**: Suppose every clause of `φ_m`
supported inside `D` matches a clause of `φ_k` under `canonEmb D`. Given an SOS refutation `r`
of `relativize k m φ_m`, if under `(D, bits)` every monomial of every `s.q` and every `s.boxDom`
restricts to domain-degree `< ℓ'`, then `φ_k` admits an SOS refutation of domain-degree at most
`3 * ℓ' - 2` (and at most `2 * ℓ' - 1` if `r.IsPureSos`). -/
private theorem restrict_relativized_sos_aux {k m ℓ' : ℕ} {Aux : Type*} [DecidableEq Aux]
    (hℓ' : 1 ≤ ℓ')
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ c₁ ∈ φ_m, clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m)))
    (isPure : Bool) (hpure : isPure = true → r.IsPureSos)
    (hq_small : ∀ s ∈ r.summands, ∀ mon ∈ s.q.coeff.support,
      (∀ v ∈ mon.sets, relRestriction D bits v ≠ some false) →
      (domIndices relDom (mon.sets.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ')
    (hbox_small : ∀ s ∈ r.summands,
      (∀ v ∈ s.boxDom, ∀ b, relRestriction D bits v = some b → b = s.boxAssign v) →
      (domIndices relDom (s.boxDom.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ') :
    SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k)
      (if isPure then 2 * ℓ' - 1 else 3 * ℓ' - 2) := by
  let dBound : ℕ := if isPure then 2 * ℓ' - 1 else 3 * ℓ' - 2
  have heq0 : r.eqTerms = [] := by
    cases he : r.eqTerms with
    | nil => rfl
    | cons t _ => exact False.elim (r.eqTerm_mem t (by simp [he]))
  have hsum_eq : (r.summands.map fun s ↦ pullRestrictHom D bits s.toPoly).sum = -1 := by
    have h := congrArg (pullRestrictHom D bits) r.eq
    rw [heq0, List.map_nil, List.sum_nil, zero_add, map_list_sum, List.map_map, map_neg,
      map_one] at h
    exact h
  rw [sosRefutableInDomDegree_iff]
  change ∃ r' : SosDerivation ∅ (cnfIneqPolys φ_k) (-1), r'.domDegree pairDom ≤ dBound
  rw [← hsum_eq]
  refine SosDerivation.exists_list_sum_domDegree pairDom r.summands
    (fun s ↦ pullRestrictHom D bits s.toPoly) dBound fun s hs ↦ ?_
  have hw : 0 ≤ s.weight := r.weight_nonneg s hs
  let q' : MultilinPoly (Fin k × Aux) := pullRestrictHom D bits s.q
  have hq'_deg : domDegree pairDom q' ≤ ℓ' - 1 := by
    dsimp only [q']
    rw [as_sum s.q, map_sum]
    refine domDegree_sum_le pairDom _ _ fun mon hmon ↦ ?_
    by_cases hsurv : ∀ v ∈ mon.sets, relRestriction D bits v ≠ some false
    · have h1 := pullRestrictHom_domDegree_monomial D bits mon.sets (s.q.coeff mon) hsurv
      have h2 := hq_small s hs mon hmon hsurv
      omega
    · push Not at hsurv
      obtain ⟨v, hv, hfalse⟩ := hsurv
      rw [pullRestrictHom_monomial_zero D bits mon.sets (s.q.coeff mon) hv hfalse]
      simp
  rcases pullRestrictHom_indicator_decomp D bits s.boxDom s.boxAssign with hbox0 |
      ⟨sBox, βBox, hboxCompat, hboxCard, hboxEq⟩
  · have hzero : pullRestrictHom D bits s.toPoly = 0 := by
      rw [SosSummand.toPoly_eq, map_smul, map_mul, map_mul, hbox0, mul_zero, zero_mul, smul_zero]
    rw [hzero]
    exact ⟨SosDerivation.zero _ _, by rw [SosDerivation.domDegree_zero]; exact Nat.zero_le _⟩
  · have hboxDomCard : (domIndices pairDom sBox).card ≤ if isPure then 0 else ℓ' - 1 := by
      cases isPure with
      | true =>
        simp only [↓reduceIte]
        have hemp : s.boxDom = ∅ := hpure rfl s hs
        rw [hemp] at hboxCard
        simp only [Finset.filter_empty, domIndices_empty, Finset.card_empty] at hboxCard
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt := hbox_small s hs hboxCompat
        omega
    have hbaseDeg : 2 * domDegree pairDom q' + (domIndices pairDom sBox).card + 1 ≤ dBound := by
      dsimp only [dBound]
      cases isPure
      · simp only [Bool.false_eq_true, ↓reduceIte] at hboxDomCard ⊢; omega
      · simp only [↓reduceIte] at hboxDomCard ⊢; omega
    -- Analyze `pullRestrictHom D bits (s.ineq.getD 1)`
    cases hineq : s.ineq with
    | none =>
      let sw : SosSummand (Fin k × Aux) := ⟨s.weight, q', sBox, βBox, none⟩
      have hto : sw.toPoly = pullRestrictHom D bits s.toPoly := by
        rw [SosSummand.toPoly_none (by simp [sw]), SosSummand.toPoly_none hineq,
          map_smul, map_mul, map_pow, hboxEq]
      refine ⟨(SosDerivation.ofSummand sw hw (by simp [sw])).cast hto, ?_⟩
      rw [SosDerivation.domDegree_cast]
      exact SosDerivation.domDegree_ofSummand_le pairDom sw hw (by simp [sw]) (by
        rw [SosSummand.domDegree_none pairDom rfl]; dsimp only [sw]; omega)
    | some h =>
      obtain ⟨c, hc, rfl⟩ := r.ineq_mem s hs h hineq
      rw [mem_relativize_iff] at hc
      rcases hc with hthr | hguard
      · -- Threshold clause: satisfied by `thresholdWitness`, so `pullRestrictHom` is constant ≥ 0
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hthr
        let αT := thresholdWitness (fun i ↦ decide (i ∈ D.1)) (canonEmb D)
        have hsat : Clause.eval αT c₀ = true :=
          (CNF.eval_eq_true_iff αT (thresholdFormula k m)).1
            (thresholdFormula_eval_witness (fun i ↦ decide (i ∈ D.1)) (canonEmb D)
              (fun ℓ ↦ decide_eq_true (canonEmb_mem D ℓ))) c₀ hc₀
        have hnonneg : 0 ≤ eval αT (clauseIneqPoly c₀) :=
          (eval_clauseIneqPoly_nonneg_iff αT c₀).2 hsat
        have hconst : pullRestrictHom D bits (clauseIneqPoly (c₀.relabel RelVar.thr)) =
            const (eval αT (clauseIneqPoly c₀)) := by
          rw [clauseIneqPoly_eq, clauseIneqPoly_eq, map_sub, map_one, map_sub, map_one,
            map_sum, map_sum, const_eq_algebraMap, map_sub, map_one, map_sum]
          congr 1
          have hfin : (c₀.relabel (RelVar.thr (Aux := Aux))).toFinset =
              c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Aux)) id) := by
            ext ⟨v, b⟩; simp [Clause.relabel]
          rw [hfin, Finset.sum_image]
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Prod.map_apply, id_eq, pullRestrictHom_litPoly_eq_ite]
            simp only [relRestriction, eval_litPoly]
            dsimp only [αT]
            split_ifs <;> simp only [map_one, map_zero]
          · intro ⟨va, ba⟩ _ ⟨vb, bb⟩ _ hab
            simp only [Prod.map_apply, id_eq, Prod.mk.injEq, RelVar.thr.injEq] at hab
            exact Prod.ext hab.1 hab.2
        let sw : SosSummand (Fin k × Aux) :=
          ⟨s.weight * eval αT (clauseIneqPoly c₀), q', sBox, βBox, none⟩
        have hto : sw.toPoly = pullRestrictHom D bits s.toPoly := by
          rw [SosSummand.toPoly_none (by simp [sw]), SosSummand.toPoly_some hineq,
            map_smul, map_mul, map_mul, map_pow, hboxEq, hconst, const_eq_algebraMap,
            mul_comm _ (algebraMap ℝ _ _), ← Algebra.smul_def, smul_smul]
        refine ⟨(SosDerivation.ofSummand sw (mul_nonneg hw hnonneg) (by simp [sw])).cast hto, ?_⟩
        rw [SosDerivation.domDegree_cast]
        exact SosDerivation.domDegree_ofSummand_le pairDom sw (mul_nonneg hw hnonneg)
          (by simp [sw]) (by
            rw [SosSummand.domDegree_none pairDom rfl]; dsimp only [sw]; omega)
      · -- Guarded base clause `guardClause c₁` (`c₁ ∈ φ_m`)
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 hguard
        by_cases hsubD : clauseDomIndices c₁ ⊆ D.1
        · -- All indices lie in `D`: guards vanish, leaving a copy of some `c₀ ∈ φ_k`
          obtain ⟨c₀, hc₀, hc₀_eq⟩ := hpull c₁ hc₁ hsubD
          have hpull_eq : pullRestrictHom D bits (clauseIneqPoly (guardClause (k := k) c₁)) =
              clauseIneqPoly c₀ := by
            rw [clauseIneqPoly_eq, clauseIneqPoly_eq, map_sub, map_one]
            congr 1
            rw [map_sum, guardClause_eq_append, List.toFinset_append]
            have hdisj : Disjoint
                (((clauseDomIndices c₁).toList.map fun i ↦
                  (RelVar.thr (k := k) (Aux := Aux) (.guard i), false)).toFinset)
                ((c₁.relabel (fun v ↦ RelVar.base v.1 v.2)).toFinset) := by
              refine Finset.disjoint_left.2 fun l h1 h2 ↦ ?_
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
              obtain ⟨_, _, hpair⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
              cases hpair
            rw [Finset.sum_union hdisj]
            have hguard0 : ∑ l ∈ (((clauseDomIndices c₁).toList.map fun i ↦
                (RelVar.thr (k := k) (Aux := Aux) (.guard i), false)).toFinset),
                pullRestrictHom D bits (litPoly l.1 l.2) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
              have hiD : i ∈ D.1 := hsubD (Finset.mem_toList.1 hi)
              rw [pullRestrictHom_litPoly_eq_ite]
              simp [relRestriction, hiD]
            rw [hguard0, zero_add]
            have hbase_fin : (c₁.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset =
                c₀.toFinset.image (Prod.map (fun p : Fin k × Aux ↦
                  RelVar.base (k := k) (canonEmb D p.1) p.2) id) := by
              have h1 : (c₁.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset =
                  c₁.toFinset.image
                    (Prod.map (fun v : Fin m × Aux ↦ RelVar.base (k := k) v.1 v.2) id) := by
                ext ⟨v, b⟩; simp [Clause.relabel]
              have h2 : (c₀.relabel (Prod.map (canonEmb D) id)).toFinset =
                  c₀.toFinset.image (Prod.map (Prod.map (canonEmb D) id) id) := by
                ext ⟨p, b⟩; simp [Clause.relabel]
              rw [h1, ← hc₀_eq, h2, Finset.image_image]
              exact Finset.image_congr fun ⟨⟨_, _⟩, _⟩ _ ↦ rfl
            rw [hbase_fin, Finset.sum_image]
            · refine Finset.sum_congr rfl fun ⟨⟨r, a⟩, b⟩ _ ↦ ?_
              rw [pullRestrictHom_litPoly_eq_ite]
              have hmem : canonEmb D r ∈ D.1 := canonEmb_mem D r
              simp [relRestriction, hmem]
            · intro ⟨⟨r₁, a₁⟩, b₁⟩ _ ⟨⟨r₂, a₂⟩, b₂⟩ _ hab
              have h1 := congrArg Prod.fst hab
              have h2 := congrArg Prod.snd hab
              injection h1 with hr ha
              exact Prod.ext (Prod.ext ((canonEmb D).injective hr) ha) h2
          have hdd_c₀ : domDegree pairDom (clauseIneqPoly c₀) ≤ 1 :=
            domDegree_clauseIneqPoly_le pairDom c₀
          let sw : SosSummand (Fin k × Aux) := ⟨s.weight, q', sBox, βBox, some (clauseIneqPoly c₀)⟩
          have hto : sw.toPoly = pullRestrictHom D bits s.toPoly := by
            rw [SosSummand.toPoly_some rfl, SosSummand.toPoly_some hineq,
              map_smul, map_mul, map_mul, map_pow, hboxEq, hpull_eq]
          refine ⟨(SosDerivation.ofSummand sw hw (fun h' hh' ↦ by
            cases hh'; exact ⟨c₀, hc₀, rfl⟩)).cast hto, ?_⟩
          rw [SosDerivation.domDegree_cast]
          exact SosDerivation.domDegree_ofSummand_le pairDom sw hw
            (fun h' hh' ↦ by cases hh'; exact ⟨c₀, hc₀, rfl⟩) (by
              rw [SosSummand.domDegree_some pairDom rfl]; dsimp only [sw]; omega)
        · -- Some index `i₀ ∈ clauseDomIndices c₁` lies outside `D`: guard `¬g_{i₀}` is `1`,
          -- cancelling `-1` and leaving a sum of `0`, `1`, and single-variable box-indicators
          obtain ⟨i₀, hi₀_mem, hi₀_notD⟩ := Finset.not_subset.1 hsubD
          let l₀ : Literal (RelVar k m Aux) := (RelVar.thr (.guard i₀), false)
          have hl₀_mem : l₀ ∈ (guardClause (k := k) c₁).toFinset := by
            rw [List.mem_toFinset]
            exact List.mem_append_left _ (List.mem_map.2 ⟨i₀, Finset.mem_toList.2 hi₀_mem, rfl⟩)
          have hl₀_one : pullRestrictHom D bits (litPoly l₀.1 l₀.2) = 1 := by
            rw [pullRestrictHom_litPoly_eq_ite]
            simp [l₀, relRestriction, hi₀_notD]
          have hdecomp : pullRestrictHom D bits (clauseIneqPoly (guardClause (k := k) c₁)) =
              ∑ l ∈ (guardClause (k := k) c₁).toFinset.erase l₀,
                pullRestrictHom D bits (litPoly l.1 l.2) := by
            rw [clauseIneqPoly_eq, map_sub, map_one, map_sum,
              ← Finset.add_sum_erase _ _ hl₀_mem, hl₀_one]
            abel
          have hto_sum : pullRestrictHom D bits s.toPoly =
              ∑ l ∈ (guardClause (k := k) c₁).toFinset.erase l₀,
                s.weight • (q' ^ 2 * indicator sBox βBox *
                  pullRestrictHom D bits (litPoly l.1 l.2)) := by
            rw [SosSummand.toPoly_some hineq, map_smul, map_mul, map_mul, map_pow,
              hboxEq, hdecomp, Finset.mul_sum, Finset.smul_sum]
          rw [hto_sum]
          refine SosDerivation.exists_finset_sum_domDegree pairDom _ _ dBound fun l _ ↦ ?_
          cases hρl : relRestriction D bits l.1 with
          | some b' =>
            by_cases hb : b' = l.2
            · have hlit : pullRestrictHom D bits (litPoly l.1 l.2) = 1 := by
                rw [pullRestrictHom_litPoly_eq_ite, hρl]; simp [hb]
              rw [hlit, mul_one]
              let sw : SosSummand (Fin k × Aux) := ⟨s.weight, q', sBox, βBox, none⟩
              have hto : sw.toPoly = s.weight • (q' ^ 2 * indicator sBox βBox) := by
                simp [sw]
              refine ⟨(SosDerivation.ofSummand sw hw (by simp [sw])).cast hto, ?_⟩
              rw [SosDerivation.domDegree_cast]
              exact SosDerivation.domDegree_ofSummand_le pairDom sw hw (by simp [sw]) (by
                rw [SosSummand.domDegree_none pairDom rfl]; dsimp only [sw]; omega)
            · have hlit : pullRestrictHom D bits (litPoly l.1 l.2) = 0 := by
                rw [pullRestrictHom_litPoly_eq_ite, hρl]; simp [hb]
              rw [hlit, mul_zero, smul_zero]
              exact ⟨SosDerivation.zero _ _, by
                rw [SosDerivation.domDegree_zero]; exact Nat.zero_le _⟩
          | none =>
            cases hl1 : l.1 with
            | thr u => simp [hl1, relRestriction] at hρl
            | base i a =>
              have hiD : i ∈ D.1 := by
                by_contra hni; simp [hl1, relRestriction, hni] at hρl
              let p₀ : Fin k × Aux := (Classical.choose (canonEmb_surj D hiD), a)
              have hlit : pullRestrictHom D bits (litPoly (.base i a) l.2) = litPoly p₀ l.2 := by
                rw [pullRestrictHom_litPoly_eq_ite]
                simp [relRestriction, hiD, p₀]
              rw [hlit, ← indicator_singleton p₀ (fun _ ↦ l.2)]
              by_cases hcompat : ∀ p ∈ sBox, p ∈ ({p₀} : Finset _) → βBox p = l.2
              · let sw : SosSummand (Fin k × Aux) :=
                  ⟨s.weight, q', sBox ∪ {p₀}, fun p ↦ if p ∈ sBox then βBox p else l.2, none⟩
                have hto : sw.toPoly = s.weight • (q' ^ 2 * indicator sBox βBox *
                    indicator {p₀} (fun _ ↦ l.2)) := by
                  simp only [sw, SosSummand.toPoly_mk, Option.getD_none, mul_one, mul_assoc]
                  rw [indicator_union_of_agree hcompat]
                have hcard_u : (domIndices pairDom (sBox ∪ {p₀})).card ≤
                    (domIndices pairDom sBox).card + 1 := by
                  rw [domIndices_union, domIndices_singleton]
                  refine (Finset.card_union_le _ _).trans ?_
                  simp [pairDom]
                refine ⟨(SosDerivation.ofSummand sw hw (by simp [sw])).cast hto, ?_⟩
                rw [SosDerivation.domDegree_cast]
                exact SosDerivation.domDegree_ofSummand_le pairDom sw hw (by simp [sw]) (by
                  rw [SosSummand.domDegree_none pairDom rfl]; dsimp only [sw]; omega)
              · push Not at hcompat
                obtain ⟨p, hp1, hp2, hne⟩ := hcompat
                have h0 : s.weight • (q' ^ 2 * indicator sBox βBox *
                    indicator {p₀} (fun _ ↦ l.2)) = 0 := by
                  rw [mul_assoc, indicator_mul_indicator_of_disagree hp1 hp2 hne, mul_zero,
                    smul_zero]
                rw [h0]
                exact ⟨SosDerivation.zero _ _, by
                  rw [SosDerivation.domDegree_zero]; exact Nat.zero_le _⟩

/-- **Observation 4.9 (`obs:restriction-yields-Fk`, general SOS)**: Restricting an SOS refutation
of `relativize k m φ_m` by `(D, bits)` under which every monomial of every `s.q` and every
`s.boxDom` restricts to domain-degree `< ℓ'` yields an SOS refutation of `φ_k` of domain-degree at
most `3 * ℓ' - 2`. -/
theorem restrict_relativized_sos {k m ℓ' : ℕ} {Aux : Type*} [DecidableEq Aux]
    (hℓ' : 1 ≤ ℓ')
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ c₁ ∈ φ_m, clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m)))
    (hq_small : ∀ s ∈ r.summands, ∀ mon ∈ s.q.coeff.support,
      (∀ v ∈ mon.sets, relRestriction D bits v ≠ some false) →
      (domIndices relDom (mon.sets.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ')
    (hbox_small : ∀ s ∈ r.summands,
      (∀ v ∈ s.boxDom, ∀ b, relRestriction D bits v = some b → b = s.boxAssign v) →
      (domIndices relDom (s.boxDom.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ') :
    SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k) (3 * ℓ' - 2) :=
  restrict_relativized_sos_aux hℓ' D bits hpull r false (by simp) hq_small hbox_small

/-- **Observation 4.9 (`obs:restriction-yields-Fk`, pure SOS)**: Under the same hypotheses, if
`r.IsPureSos`, the resulting SOS refutation of `φ_k` has domain-degree at most `2 * ℓ' - 1`. -/
theorem restrict_relativized_pure_sos {k m ℓ' : ℕ} {Aux : Type*} [DecidableEq Aux]
    (hℓ' : 1 ≤ ℓ')
    (D : { D : Finset (Fin m) // D.card = k }) (bits : Fin m → Aux → Bool)
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ c₁ ∈ φ_m, clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m))) (hpure : r.IsPureSos)
    (hq_small : ∀ s ∈ r.summands, ∀ mon ∈ s.q.coeff.support,
      (∀ v ∈ mon.sets, relRestriction D bits v ≠ some false) →
      (domIndices relDom (mon.sets.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ')
    (hbox_small : ∀ s ∈ r.summands,
      (∀ v ∈ s.boxDom, ∀ b, relRestriction D bits v = some b → b = s.boxAssign v) →
      (domIndices relDom (s.boxDom.filter fun v ↦ (relRestriction D bits v).isNone)).card < ℓ') :
    SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k) (2 * ℓ' - 1) :=
  restrict_relativized_sos_aux hℓ' D bits hpull r true (fun _ ↦ hpure) hq_small hbox_small

/-! ### Lemma 4.10: Strong Restriction Lemma -/

/-- Exact natural-number binomial / falling-factorial identity behind the hypergeometric tail:
`C(ℓ', ℓ) * C(m - ℓ, k - ℓ) * m.descFactorial ℓ = C(k, ℓ) * ℓ'.descFactorial ℓ * C(m, k)`. -/
private theorem choose_mul_choose_mul_descFactorial {ℓ' ℓ k m : ℕ}
    (hℓk : ℓ ≤ k) (hkm : k ≤ m) :
    ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) * m.descFactorial ℓ =
      k.choose ℓ * ℓ'.descFactorial ℓ * m.choose k := by
  have h1 : ℓ.factorial * ℓ'.choose ℓ = ℓ'.descFactorial ℓ :=
    (Nat.descFactorial_eq_factorial_mul_choose ℓ' ℓ).symm
  have h2 : (m - ℓ).choose (k - ℓ) * (k - ℓ).factorial * (m - k).factorial = (m - ℓ).factorial := by
    have hsub : m - ℓ - (k - ℓ) = m - k := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega : k - ℓ ≤ m - ℓ)
  have h3 : (m - ℓ).factorial * m.descFactorial ℓ = m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hm := Nat.choose_mul_factorial_mul_factorial (by omega : ℓ ≤ m)
    nlinarith
  have h4 : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkm
  have h5 : k.choose ℓ * ℓ.factorial * (k - ℓ).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hℓk
  have hpos : 0 < ℓ.factorial * (k - ℓ).factorial * (m - k).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) * m.descFactorial ℓ) *
        (ℓ.factorial * (k - ℓ).factorial * (m - k).factorial)
      = (ℓ.factorial * ℓ'.choose ℓ) *
        (((m - ℓ).choose (k - ℓ) * (k - ℓ).factorial * (m - k).factorial) *
          m.descFactorial ℓ) := by ring
    _ = ℓ'.descFactorial ℓ * ((m - ℓ).factorial * m.descFactorial ℓ) := by rw [h1, h2]
    _ = ℓ'.descFactorial ℓ * m.factorial := by rw [h3]
    _ = ℓ'.descFactorial ℓ * (m.choose k * k.factorial * (m - k).factorial) := by rw [h4]
    _ = ℓ'.descFactorial ℓ * (m.choose k * (k.choose ℓ * ℓ.factorial * (k - ℓ).factorial) *
        (m - k).factorial) := by rw [h5]
    _ = (k.choose ℓ * ℓ'.descFactorial ℓ * m.choose k) *
        (ℓ.factorial * (k - ℓ).factorial * (m - k).factorial) := by ring

/-- Monotonicity ratio for falling factorials: when `a ≤ b` and `b ≥ 1`,
`(a.descFactorial ℓ : ℝ) / (b.descFactorial ℓ : ℝ) ≤ (a / b) ^ ℓ`. -/
private theorem descFactorial_div_le_pow {a b ℓ : ℕ} (hab : a ≤ b) (hℓb : ℓ ≤ b) (hb : 1 ≤ b) :
    (a.descFactorial ℓ : ℝ) / (b.descFactorial ℓ : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast
    have hbr_pos : (0 : ℝ) < ((b - r : ℕ) : ℝ) := by
      have : 1 ≤ b - r := by omega
      positivity
    have hdesc_pos : (0 : ℝ) < (b.descFactorial r : ℝ) := by
      have : 0 < b.descFactorial r := Nat.descFactorial_pos.2 (by omega)
      positivity
    have hstep : ((a - r : ℕ) : ℝ) / ((b - r : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hbr_pos (by positivity)]
      by_cases har : r ≤ a
      · have hnat : (a - r) * b ≤ a * (b - r) := by
          zify [har, show r ≤ b by omega]
          nlinarith
        exact_mod_cast hnat
      · have h0 : a - r = 0 := by omega
        rw [h0]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    calc (((a - r : ℕ) : ℝ) * (a.descFactorial r : ℝ)) /
          (((b - r : ℕ) : ℝ) * (b.descFactorial r : ℝ))
        = ((a.descFactorial r : ℝ) / (b.descFactorial r : ℝ)) *
          (((a - r : ℕ) : ℝ) / ((b - r : ℕ) : ℝ)) := by ring
      _ ≤ ((a : ℝ) / (b : ℝ)) ^ r * ((a : ℝ) / (b : ℝ)) :=
          mul_le_mul (ih (by omega)) hstep (by positivity) (by positivity)

/-- Strict inequality `k.choose ℓ < 2 ^ k` whenever `1 ≤ ℓ ≤ k`. -/
private theorem choose_lt_two_pow {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    k.choose ℓ < 2 ^ k := by
  have hsum := Nat.sum_range_choose k
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have hℓ_mem : ℓ ∈ (Finset.range (k + 1)).erase 0 :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  have hge : k.choose 0 + k.choose ℓ ≤ ∑ i ∈ Finset.range (k + 1), k.choose i := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hℓ_mem) _
  rw [hsum, Nat.choose_zero_right] at hge
  omega

/-- Counting Boolean assignments fixing a set `W ⊆ Fin m × Aux` of coordinates. -/
private theorem card_bits_agree_on {m : ℕ} {Aux : Type*} [Fintype Aux] [DecidableEq Aux]
    (W : Finset (Fin m × Aux)) (target : Fin m × Aux → Bool) :
    (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
        ∀ p ∈ W, bits p.1 p.2 = target p).card =
      2 ^ (m * Fintype.card Aux - W.card) := by
  classical
  let e : (Fin m → Aux → Bool) ≃ (Fin m × Aux → Bool) := (Equiv.curry (Fin m) Aux Bool).symm
  have hbij : (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
      ∀ p ∈ W, bits p.1 p.2 = target p).card =
      (Finset.univ.filter fun f : Fin m × Aux → Bool ↦ ∀ p ∈ W, f p = target p).card := by
    refine Finset.card_bij (fun bits _ ↦ e bits) ?_ ?_ ?_
    · intro bits hbits
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p hp ↦ (Finset.mem_filter.1 hbits).2 p hp⟩
    · intro a _ b _ hab; exact e.injective hab
    · intro f hf
      exact ⟨e.symm f, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p hp ↦
        (Finset.mem_filter.1 hf).2 p hp⟩, e.apply_symm_apply f⟩
  rw [hbij]
  let G : Fin m × Aux → Finset Bool := fun p ↦ if p ∈ W then {target p} else Finset.univ
  have hfilt : (Finset.univ.filter fun f : Fin m × Aux → Bool ↦ ∀ p ∈ W, f p = target p) =
      Fintype.piFinset G := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G]
    constructor
    · intro h p; split_ifs with hp <;> simp [h, hp]
    · intro h p hp
      have := h p
      simp only [hp, ↓reduceIte, Finset.mem_singleton] at this
      exact this
  rw [hfilt, Fintype.card_piFinset]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin m × Aux ↦ p ∈ W)]
  have h1 : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Aux ↦ p ∈ W), (G p).card) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp [G, (Finset.mem_filter.1 hp).2]
  have h2 : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Aux ↦ p ∉ W), (G p).card) =
      2 ^ (m * Fintype.card Aux - W.card) := by
    have hcongr : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Aux ↦ p ∉ W), (G p).card) =
        ∏ _p ∈ Finset.univ.filter (fun p : Fin m × Aux ↦ p ∉ W), 2 :=
      Finset.prod_congr rfl fun p hp ↦ by simp [G, (Finset.mem_filter.1 hp).2]
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcompl : (Finset.univ.filter fun p : Fin m × Aux ↦ p ∉ W) = Finset.univ \ W := by
      ext p; simp
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [h1, one_mul, h2]

/-- **Lemma 4.10 (`lmm:StrongRestriction`)**: Let `m ≥ 16`, `1 ≤ ℓ ≤ k ≤ m / (4 log₂ m)`.
For any variable set `s : Finset (RelVar k m Aux)` and target values `β : RelVar k m Aux → Bool`
(covering both monomials via `β = fun _ ↦ true` and box-indicators `indicator s β`), the fraction
of random restrictions `(D, bits) ∈ RelSample k m Aux` under which `s` survives (is not killed to
`0`) with surviving domain-degree `≥ ℓ` is strictly less than `(4 * k * log2 m) ^ k / m ^ ℓ`. -/
theorem strong_restriction_lemma {k ℓ m : ℕ} {Aux : Type*} [Fintype Aux] [DecidableEq Aux]
    (hm16 : 16 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkm : (k : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ)))
    (s : Finset (RelVar k m Aux)) (β : RelVar k m Aux → Bool) :
    ((Finset.univ.filter fun ω : RelSample k m Aux ↦
        (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
        ℓ ≤ (domIndices relDom (s.filter fun v ↦
          (relRestriction ω.1 ω.2 v).isNone)).card).card : ℝ) <
      ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) *
        (Fintype.card (RelSample k m Aux) : ℝ) := by
  classical
  have hk1 : 1 ≤ k := le_trans hℓ1 hℓk
  have hlog4 : 4 ≤ log2 (m : ℝ) := four_le_log2_of_ge_sixteen hm16
  have hlog_pos : 0 < log2 (m : ℝ) := by linarith
  have hk_le_m : k ≤ m := by
    have h1 : (k : ℝ) * (4 * log2 (m : ℝ)) ≤ (m : ℝ) := (le_div_iff₀ (by positivity)).1 hkm
    have h2 : (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast h2
  have htot_pos : (0 : ℝ) < (Fintype.card (RelSample k m Aux) : ℝ) := by
    rw [card_relSample]
    have hch : 0 < m.choose k := Nat.choose_pos hk_le_m
    positivity
  have h4kl_gt1 : (1 : ℝ) < 4 * (k : ℝ) * log2 (m : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  let I : Finset (Fin m) := domIndices relDom s
  let ℓ' : ℕ := I.card
  by_cases hbig : (k : ℝ) + (ℓ : ℝ) * log2 (m : ℝ) ≤ (ℓ' : ℝ)
  · -- Case 1: large domain-degree (`ℓ' - k ≥ ℓ log₂ m`) ⇒ killed by random coins outside `D`
    have hk_le_ℓ' : k ≤ ℓ' := by
      have h0 : (0 : ℝ) ≤ (ℓ : ℝ) * log2 (m : ℝ) := by positivity
      have : (k : ℝ) ≤ (ℓ' : ℝ) := by linarith
      exact_mod_cast this
    have htail : ((ℓ' - k : ℕ) : ℝ) ≥ (ℓ : ℝ) * log2 (m : ℝ) := by
      rw [Nat.cast_sub hk_le_ℓ']; linarith
    have hhalf_le : (1 / 2 : ℝ) ^ (ℓ' - k) ≤ 1 / (m : ℝ) ^ ℓ :=
      inv_two_pow_le_inv_pow_of_ge_mul_log2 (by omega) htail
    -- Count bad `bits` for each fixed `D`
    have hfixD : ∀ D : { D : Finset (Fin m) // D.card = k },
        ((Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
          ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).card : ℝ) ≤
          (1 / 2 : ℝ) ^ (ℓ' - k) * (2 ^ (m * Fintype.card Aux) : ℝ) := by
      intro D
      have hdiff_ge : ℓ' - k ≤ (I \ D.1).card := by
        have h1 : I.card ≤ (I \ D.1).card + D.1.card := by
          calc I.card ≤ ((I \ D.1) ∪ D.1).card := Finset.card_le_card (by
                intro x hx; by_cases hxD : x ∈ D.1 <;> simp [hx, hxD])
            _ ≤ (I \ D.1).card + D.1.card := Finset.card_union_le _ _
        rw [D.2] at h1
        dsimp only [ℓ']; omega
      have hpick : ∀ i ∈ I \ D.1, ∃ a : Aux, RelVar.base (k := k) i a ∈ s := by
        intro i hi
        obtain ⟨v, hvs, hv⟩ := (mem_domIndices relDom s i).1 (Finset.mem_sdiff.1 hi).1
        cases v with
        | thr _ => simp at hv
        | base i' a =>
          simp only [relDom_base, Option.some.injEq] at hv; subst hv
          exact ⟨a, hvs⟩
      let W : Finset (Fin m × Aux) :=
        (I \ D.1).attach.image fun i ↦ (i.1, Classical.choose (hpick i.1 i.2))
      have hW_card : W.card = (I \ D.1).card := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (congrArg Prod.fst hab)
      have hW_le : W.card ≤ m * Fintype.card Aux := by
        calc W.card ≤ (Finset.univ : Finset (Fin m × Aux)).card := Finset.card_le_univ W
          _ = m * Fintype.card Aux := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hsub : (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
            ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v) ⊆
          (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
            ∀ p ∈ W, bits p.1 p.2 = β (.base p.1 p.2)) := by
        intro bits hbits
        refine Finset.mem_filter.2 ⟨Finset.mem_univ bits, fun p hp ↦ ?_⟩
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.1 hp
        have hi_notD : i ∉ D.1 := (Finset.mem_sdiff.1 hi).2
        have hmem_s : RelVar.base (k := k) i (Classical.choose (hpick i hi)) ∈ s :=
          Classical.choose_spec (hpick i hi)
        exact (Finset.mem_filter.1 hbits).2 _ hmem_s (bits i _) (by simp [relRestriction, hi_notD])
      have hcard_le : (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
            ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).card ≤
          2 ^ (m * Fintype.card Aux - (ℓ' - k)) := by
        refine (Finset.card_le_card hsub).trans ?_
        rw [card_bits_agree_on]
        exact Nat.pow_le_pow_right (by norm_num) (by rw [hW_card]; omega)
      have hle_tot : ℓ' - k ≤ m * Fintype.card Aux := le_trans hdiff_ge (hW_card ▸ hW_le)
      have hcast : ((Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
            ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).card : ℝ) ≤
          (2 : ℝ) ^ (m * Fintype.card Aux - (ℓ' - k)) := by exact_mod_cast hcard_le
      refine hcast.trans ?_
      rw [one_div_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hle_tot]
    -- Sum over all `D`
    have hprod_le : ((Finset.univ.filter fun ω : RelSample k m Aux ↦
          (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
          ℓ ≤ (domIndices relDom (s.filter fun v ↦
            (relRestriction ω.1 ω.2 v).isNone)).card).card : ℝ) ≤
        (1 / 2 : ℝ) ^ (ℓ' - k) * (Fintype.card (RelSample k m Aux) : ℝ) := by
      have hsub_fib : (Finset.univ.filter fun ω : RelSample k m Aux ↦
            (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
            ℓ ≤ (domIndices relDom (s.filter fun v ↦
              (relRestriction ω.1 ω.2 v).isNone)).card) ⊆
          Finset.univ.biUnion fun D : { D : Finset (Fin m) // D.card = k } ↦
            (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
              ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).image (D, ·) := by
        intro ⟨D, bits⟩ hω
        refine Finset.mem_biUnion.2 ⟨D, Finset.mem_univ D, Finset.mem_image.2
          ⟨bits, Finset.mem_filter.2 ⟨Finset.mem_univ bits, (Finset.mem_filter.1 hω).2.1⟩, rfl⟩⟩
      have hcard_sum : ((Finset.univ.filter fun ω : RelSample k m Aux ↦
            (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
            ℓ ≤ (domIndices relDom (s.filter fun v ↦
              (relRestriction ω.1 ω.2 v).isNone)).card).card : ℝ) ≤
          ∑ D : { D : Finset (Fin m) // D.card = k },
            ((Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
              ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).card : ℝ) := by
        have hnat : (Finset.univ.filter fun ω : RelSample k m Aux ↦
              (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
              ℓ ≤ (domIndices relDom (s.filter fun v ↦
                (relRestriction ω.1 ω.2 v).isNone)).card).card ≤
            ∑ D : { D : Finset (Fin m) // D.card = k },
              (Finset.univ.filter fun bits : Fin m → Aux → Bool ↦
                ∀ v ∈ s, ∀ b, relRestriction D bits v = some b → b = β v).card := by
          refine (Finset.card_le_card hsub_fib).trans (Finset.card_biUnion_le.trans ?_)
          exact Finset.sum_le_sum fun D _ ↦ Finset.card_image_le
        exact_mod_cast hnat
      calc _ ≤ ∑ _D : { D : Finset (Fin m) // D.card = k },
              ((1 / 2 : ℝ) ^ (ℓ' - k) * (2 ^ (m * Fintype.card Aux) : ℝ)) :=
            hcard_sum.trans (Finset.sum_le_sum fun D _ ↦ hfixD D)
        _ = (Fintype.card { D : Finset (Fin m) // D.card = k } : ℝ) *
              ((1 / 2 : ℝ) ^ (ℓ' - k) * (2 ^ (m * Fintype.card Aux) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (1 / 2 : ℝ) ^ (ℓ' - k) * (Fintype.card (RelSample k m Aux) : ℝ) := by
            rw [Fintype.card_prod]
            have hbits : Fintype.card (Fin m → Aux → Bool) = 2 ^ (m * Fintype.card Aux) := by
              rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                ← pow_mul, mul_comm]
            rw [hbits]; push_cast; ring
    have hstrict : 1 / (m : ℝ) ^ ℓ < (4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ := by
      have hpow_gt1 : (1 : ℝ) < (4 * (k : ℝ) * log2 (m : ℝ)) ^ k :=
        one_lt_pow₀ h4kl_gt1 (by omega)
      exact div_lt_div_of_pos_right hpow_gt1 (by positivity)
    exact hprod_le.trans_lt (mul_lt_mul_of_pos_right (hhalf_le.trans_lt hstrict) htot_pos)
  · -- Case 2: small domain-degree (`ℓ' < k + ℓ log₂ m ≤ 2 k log₂ m`) ⇒ hypergeometric union bound
    push Not at hbig
    have hℓ'_le_real : (ℓ' : ℝ) ≤ 2 * (k : ℝ) * log2 (m : ℝ) := by
      have hℓk_r : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
      nlinarith
    have hℓ'_le_m : ℓ' ≤ m := by
      have h1 : (k : ℝ) * (4 * log2 (m : ℝ)) ≤ (m : ℝ) := (le_div_iff₀ (by positivity)).1 hkm
      have h2 : (ℓ' : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast h2
    let badD : Finset { D : Finset (Fin m) // D.card = k } :=
      Finset.univ.filter fun D ↦ ℓ ≤ (I ∩ D.1).card
    have hsub_badD : (Finset.univ.filter fun ω : RelSample k m Aux ↦
          (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
          ℓ ≤ (domIndices relDom (s.filter fun v ↦
            (relRestriction ω.1 ω.2 v).isNone)).card) ⊆
        badD ×ˢ (Finset.univ : Finset (Fin m → Aux → Bool)) := by
      intro ⟨D, bits⟩ hω
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ D, ?_⟩, Finset.mem_univ _⟩
      have hge := (Finset.mem_filter.1 hω).2.2
      refine hge.trans (Finset.card_le_card fun i hi ↦ ?_)
      obtain ⟨v, hv, hvi⟩ := (mem_domIndices relDom _ i).1 hi
      obtain ⟨hvs, hisn⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_inter.2 ⟨(mem_domIndices relDom s i).2 ⟨v, hvs, hvi⟩, ?_⟩
      cases v with
      | thr _ => simp at hvi
      | base i' a =>
        simp only [relDom_base, Option.some.injEq] at hvi; subst hvi
        by_contra hni; simp [relRestriction, hni] at hisn
    have hbadD_card : badD.card ≤ ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) := by
      let cov : Finset (Finset (Fin m)) :=
        (Finset.powersetCard ℓ I).biUnion fun L ↦
          (Finset.powersetCard (k - ℓ) (Finset.univ \ L)).image (fun R ↦ L ∪ R)
      have hsub_cov : badD.image Subtype.val ⊆ cov := by
        intro D hD
        obtain ⟨⟨D', hD'c⟩, hmem, rfl⟩ := Finset.mem_image.1 hD
        have hge : ℓ ≤ (I ∩ D').card := (Finset.mem_filter.1 hmem).2
        obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hge
        have hLI : L ⊆ I := hLsub.trans Finset.inter_subset_left
        have hLD : L ⊆ D' := hLsub.trans Finset.inter_subset_right
        refine Finset.mem_biUnion.2 ⟨L, Finset.mem_powersetCard.2 ⟨hLI, hLcard⟩,
          Finset.mem_image.2 ⟨D' \ L, Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
            Finset.union_sdiff_of_subset hLD⟩⟩
        · intro x hx; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hx).2⟩
        · rw [Finset.card_sdiff_of_subset hLD, hD'c, hLcard]
      calc badD.card = (badD.image Subtype.val).card :=
            (Finset.card_image_of_injective badD Subtype.val_injective).symm
        _ ≤ cov.card := Finset.card_le_card hsub_cov
        _ ≤ ∑ L ∈ Finset.powersetCard ℓ I,
              ((Finset.powersetCard (k - ℓ) (Finset.univ \ L)).image (fun R ↦ L ∪ R)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ L ∈ Finset.powersetCard ℓ I, (m - ℓ).choose (k - ℓ) := by
            refine Finset.sum_le_sum fun L hL ↦ Finset.card_image_le.trans ?_
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ L),
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.1 hL).2]
        _ = ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    have hratio_lt : (badD.card : ℝ) <
        ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) * (m.choose k : ℝ) := by
      have hdesc_pos : (0 : ℝ) < (m.descFactorial ℓ : ℝ) := by
        have : 0 < m.descFactorial ℓ := Nat.descFactorial_pos.2 (by omega)
        positivity
      have hident : ((ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) : ℕ) : ℝ) =
          (k.choose ℓ : ℝ) * ((ℓ'.descFactorial ℓ : ℝ) / (m.descFactorial ℓ : ℝ)) *
            (m.choose k : ℝ) := by
        have hnat := choose_mul_choose_mul_descFactorial (ℓ' := ℓ') hℓk hk_le_m
        have hcast : ((ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (m.descFactorial ℓ : ℝ) =
            (k.choose ℓ : ℝ) * (ℓ'.descFactorial ℓ : ℝ) * (m.choose k : ℝ) := by
          exact_mod_cast hnat
        field_simp
        linarith
      have hch_lt : (k.choose ℓ : ℝ) < (2 : ℝ) ^ k := by
        exact_mod_cast choose_lt_two_pow hℓ1 hℓk
      have hdesc_le : (ℓ'.descFactorial ℓ : ℝ) / (m.descFactorial ℓ : ℝ) ≤
          ((ℓ' : ℝ) / (m : ℝ)) ^ ℓ :=
        descFactorial_div_le_pow hℓ'_le_m (by omega) (by omega)
      have h2kl_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) * log2 (m : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      have hpow_le : ((ℓ' : ℝ) / (m : ℝ)) ^ ℓ ≤ (2 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ := by
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc (ℓ' : ℝ) ^ ℓ ≤ (2 * (k : ℝ) * log2 (m : ℝ)) ^ ℓ :=
              pow_le_pow_left₀ (by positivity) hℓ'_le_real ℓ
          _ ≤ (2 * (k : ℝ) * log2 (m : ℝ)) ^ k :=
              pow_le_pow_right₀ h2kl_ge1 hℓk
      have hmch_pos : (0 : ℝ) < (m.choose k : ℝ) := by
        have : 0 < m.choose k := Nat.choose_pos hk_le_m
        positivity
      have hbad_cast : (badD.card : ℝ) ≤ ((ℓ'.choose ℓ * (m - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
        exact_mod_cast hbadD_card
      calc (badD.card : ℝ)
          ≤ (k.choose ℓ : ℝ) * ((ℓ'.descFactorial ℓ : ℝ) / (m.descFactorial ℓ : ℝ)) *
              (m.choose k : ℝ) := hbad_cast.trans_eq hident
        _ ≤ (k.choose ℓ : ℝ) * ((2 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) *
              (m.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hdesc_le.trans hpow_le) (by positivity)) (by positivity)
        _ < (2 : ℝ) ^ k * ((2 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) *
              (m.choose k : ℝ) := by
            have hfac_pos : (0 : ℝ) < ((2 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) *
                (m.choose k : ℝ) := by positivity
            have := mul_lt_mul_of_pos_right hch_lt hfac_pos
            linarith
        _ = ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) * (m.choose k : ℝ) := by
            rw [mul_div_assoc', ← mul_pow]; ring_nf
    have hcard_prod : ((Finset.univ.filter fun ω : RelSample k m Aux ↦
          (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
          ℓ ≤ (domIndices relDom (s.filter fun v ↦
            (relRestriction ω.1 ω.2 v).isNone)).card).card : ℝ) ≤
        (badD.card : ℝ) * (2 ^ (m * Fintype.card Aux) : ℝ) := by
      have hnat : (Finset.univ.filter fun ω : RelSample k m Aux ↦
            (∀ v ∈ s, ∀ b, relRestriction ω.1 ω.2 v = some b → b = β v) ∧
            ℓ ≤ (domIndices relDom (s.filter fun v ↦
              (relRestriction ω.1 ω.2 v).isNone)).card).card ≤
          badD.card * 2 ^ (m * Fintype.card Aux) := by
        refine (Finset.card_le_card hsub_badD).trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm (Fintype.card Aux) m]
      exact_mod_cast hnat
    calc _ ≤ (badD.card : ℝ) * (2 ^ (m * Fintype.card Aux) : ℝ) := hcard_prod
      _ < (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) * (m.choose k : ℝ)) *
            (2 ^ (m * Fintype.card Aux) : ℝ) :=
          mul_lt_mul_of_pos_right hratio_lt (by positivity)
      _ = ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ) *
            (Fintype.card (RelSample k m Aux) : ℝ) := by
          rw [card_relSample]; push_cast; ring

/-! ### Theorem 4.11: Relativized SOS Size Lower Bound -/

/-- Shared union-bound driver for Theorem 4.11 (`thm:size-lower-bounds`). -/
private theorem relativized_sos_size_lower_bound_core {k ℓ' m : ℕ} {Aux : Type*}
    [Finite Aux] [DecidableEq Aux]
    (hm16 : 16 ≤ m) (hℓ'1 : 1 ≤ ℓ') (hℓ'k : ℓ' ≤ k)
    (hkm : (k : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ)))
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ (D : { D : Finset (Fin m) // D.card = k }), ∀ c₁ ∈ φ_m,
      clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m)))
    (isPure : Bool) (hpure : isPure = true → r.IsPureSos)
    (hno : ¬ SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k)
      (if isPure then 2 * ℓ' - 1 else 3 * ℓ' - 2)) :
    (m : ℝ) ^ ℓ' / (4 * (k : ℝ) * log2 (m : ℝ)) ^ k < (r.size : ℝ) := by
  classical
  have : Fintype Aux := Fintype.ofFinite Aux
  have hk1 : 1 ≤ k := le_trans hℓ'1 hℓ'k
  have hlog4 : 4 ≤ log2 (m : ℝ) := four_le_log2_of_ge_sixteen hm16
  have h4kl_pos : (0 : ℝ) < (4 * (k : ℝ) * log2 (m : ℝ)) ^ k := by
    have : (0 : ℝ) < (k : ℝ) := by positivity
    have : (0 : ℝ) < log2 (m : ℝ) := by linarith
    positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ ℓ' := by positivity
  have hk_le_m : k ≤ m := by
    have h1 : (k : ℝ) * (4 * log2 (m : ℝ)) ≤ (m : ℝ) := (le_div_iff₀ (by linarith)).1 hkm
    have h2 : (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast h2
  have htot_pos : (0 : ℝ) < (Fintype.card (RelSample k m Aux) : ℝ) := by
    rw [card_relSample]
    have : 0 < m.choose k := Nat.choose_pos hk_le_m
    positivity
  -- Collect all bad events `(s, β)` from `r.summands`: one per monomial of `s.q` plus `s.boxDom`
  let events : List (Finset (RelVar k m Aux) × (RelVar k m Aux → Bool)) :=
    r.summands.flatMap fun s ↦
      (s.boxDom, s.boxAssign) :: s.q.coeff.support.toList.map fun mon ↦ (mon.sets, fun _ ↦ true)
  have hevents_len : events.length ≤ r.size := by
    have hsum_le : ∀ (L : List (SosSummand (RelVar k m Aux))),
        (L.flatMap fun s ↦ (s.boxDom, s.boxAssign) ::
          s.q.coeff.support.toList.map fun mon ↦ (mon.sets, fun _ ↦ true)).length ≤
          (L.map SosSummand.size).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons s l ih =>
        rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
          List.length_cons, List.length_map, Finset.length_toList]
        have h1 := s.q_monomialCount_add_one_le_size
        rw [monomialCount_eq] at h1
        omega
    exact (hsum_le r.summands).trans r.summands_size_le_size
  have hevents_nonempty : events ≠ [] := by
    intro hemp
    have hs_nil : r.summands = [] := by
      cases hs : r.summands with
      | nil => rfl
      | cons s _ => simp [events, hs] at hemp
    have heq0 : r.eqTerms = [] := by
      cases he : r.eqTerms with
      | nil => rfl
      | cons t _ => exact False.elim (r.eqTerm_mem t (by simp [he]))
    have hcontra := congrArg (eval fun _ : RelVar k m Aux ↦ false) r.eq
    rw [heq0, hs_nil] at hcontra
    simp at hcontra
  let badSet : Finset (RelVar k m Aux) × (RelVar k m Aux → Bool) → Finset (RelSample k m Aux) :=
    fun ev ↦ Finset.univ.filter fun ω ↦
      (∀ v ∈ ev.1, ∀ b, relRestriction ω.1 ω.2 v = some b → b = ev.2 v) ∧
      ℓ' ≤ (domIndices relDom (ev.1.filter fun v ↦ (relRestriction ω.1 ω.2 v).isNone)).card
  have hcov : (Finset.univ : Finset (RelSample k m Aux)) ⊆ events.toFinset.biUnion badSet := by
    intro ⟨D, bits⟩ _
    by_contra hnot
    apply hno
    refine restrict_relativized_sos_aux hℓ'1 D bits (hpull D) r isPure hpure ?_ ?_
    · intro s hs mon hmon hsurv
      by_contra hge
      push Not at hge
      apply hnot
      refine Finset.mem_biUnion.2 ⟨(mon.sets, fun _ ↦ true), List.mem_toFinset.2 ?_, ?_⟩
      · exact List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _
          (List.mem_map.2 ⟨mon, Finset.mem_toList.2 hmon, rfl⟩)⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v hv b hρ ↦ ?_, hge⟩
        cases b
        · exact absurd hρ (hsurv v hv)
        · rfl
    · intro s hs hcompat
      by_contra hge
      push Not at hge
      apply hnot
      refine Finset.mem_biUnion.2 ⟨(s.boxDom, s.boxAssign), List.mem_toFinset.2 ?_, ?_⟩
      · exact List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcompat, hge⟩
  have hcard_lt : (Fintype.card (RelSample k m Aux) : ℝ) <
      (events.length : ℝ) * (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
        (Fintype.card (RelSample k m Aux) : ℝ)) := by
    have hne_fin : events.toFinset.Nonempty := by
      cases hev : events with
      | nil => exact absurd hev hevents_nonempty
      | cons a _ => exact ⟨a, List.mem_toFinset.2 (by simp)⟩
    have hnat : Fintype.card (RelSample k m Aux) ≤ ∑ ev ∈ events.toFinset, (badSet ev).card :=
      (Finset.card_univ (α := RelSample k m Aux)).symm.le.trans
        ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
    have hcast : (Fintype.card (RelSample k m Aux) : ℝ) ≤
        ∑ ev ∈ events.toFinset, ((badSet ev).card : ℝ) := by exact_mod_cast hnat
    have hsum_lt : ∑ ev ∈ events.toFinset, ((badSet ev).card : ℝ) <
        ∑ _ev ∈ events.toFinset, (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
          (Fintype.card (RelSample k m Aux) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne_fin fun ev _ ↦
        strong_restriction_lemma hm16 hℓ'1 hℓ'k hkm ev.1 ev.2
    have hfin_le : (events.toFinset.card : ℝ) ≤ (events.length : ℝ) := by
      exact_mod_cast List.toFinset_card_le events
    calc (Fintype.card (RelSample k m Aux) : ℝ)
        < (events.toFinset.card : ℝ) * (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
            (Fintype.card (RelSample k m Aux) : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hcast.trans_lt hsum_lt
      _ ≤ (events.length : ℝ) * (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
            (Fintype.card (RelSample k m Aux) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfin_le (by positivity)
  have h1_lt : 1 < (r.size : ℝ) * ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') := by
    have hev_r : (events.length : ℝ) ≤ (r.size : ℝ) := by exact_mod_cast hevents_len
    have hlt2 : (Fintype.card (RelSample k m Aux) : ℝ) <
        ((r.size : ℝ) * ((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ')) *
          (Fintype.card (RelSample k m Aux) : ℝ) := by
      calc (Fintype.card (RelSample k m Aux) : ℝ)
          < (events.length : ℝ) * (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
              (Fintype.card (RelSample k m Aux) : ℝ)) := hcard_lt
        _ ≤ (r.size : ℝ) * (((4 * (k : ℝ) * log2 (m : ℝ)) ^ k / (m : ℝ) ^ ℓ') *
              (Fintype.card (RelSample k m Aux) : ℝ)) :=
            mul_le_mul_of_nonneg_right hev_r (by positivity)
        _ = _ := by ring
    nlinarith
  rw [div_lt_iff₀ h4kl_pos]
  rw [mul_div_assoc', lt_div_iff₀ hm_pos] at h1_lt
  linarith

/-- **Theorem 4.11 (`thm:size-lower-bounds`, general multilinear SOS)**: If `m ≥ 16`,
`1 ≤ ℓ ≤ k ≤ m / (4 log₂ m)`, and `φ_k` has no SOS refutation of domain-degree `≤ ℓ`, then every
SOS refutation of `relativize k m φ_m` has size strictly greater than
`m ^ ((ℓ + 2) / 3) / (4 * k * log2 m) ^ k`. -/
theorem relativized_sos_size_lower_bound {k ℓ m : ℕ} {Aux : Type*}
    [Finite Aux] [DecidableEq Aux]
    (hm16 : 16 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkm : (k : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ)))
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ (D : { D : Finset (Fin m) // D.card = k }), ∀ c₁ ∈ φ_m,
      clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (hdeg : ¬ SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k) ℓ)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m))) :
    (m : ℝ) ^ ((ℓ + 2) / 3) / (4 * (k : ℝ) * log2 (m : ℝ)) ^ k < (r.size : ℝ) := by
  let ℓ' := (ℓ + 2) / 3
  have hℓ'1 : 1 ≤ ℓ' := by dsimp only [ℓ']; omega
  have hℓ'k : ℓ' ≤ k := by dsimp only [ℓ']; omega
  refine relativized_sos_size_lower_bound_core hm16 hℓ'1 hℓ'k hkm hpull r false (by simp) ?_
  intro href
  apply hdeg
  obtain ⟨r₀, hr₀⟩ := href
  refine ⟨r₀, hr₀.trans ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [ℓ']; omega

/-- **Theorem 4.11 (`thm:size-lower-bounds`, pure SOS without box-indicators)**: Under the same
hypotheses, every pure SOS refutation (`r.IsPureSos`) of `relativize k m φ_m` has size strictly
greater than `m ^ ((ℓ + 1) / 2) / (4 * k * log2 m) ^ k`. -/
theorem relativized_pure_sos_size_lower_bound {k ℓ m : ℕ} {Aux : Type*}
    [Finite Aux] [DecidableEq Aux]
    (hm16 : 16 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkm : (k : ℝ) ≤ (m : ℝ) / (4 * log2 (m : ℝ)))
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hpull : ∀ (D : { D : Finset (Fin m) // D.card = k }), ∀ c₁ ∈ φ_m,
      clauseDomIndices c₁ ⊆ D.1 →
      ∃ c₀ ∈ φ_k, (c₀.relabel (Prod.map (canonEmb D) id)).toFinset = c₁.toFinset)
    (hdeg : ¬ SosRefutableInDomDegree pairDom ∅ (cnfIneqPolys φ_k) ℓ)
    (r : SosRefutation ∅ (cnfIneqPolys (relativize k m φ_m))) (hpure : r.IsPureSos) :
    (m : ℝ) ^ ((ℓ + 1) / 2) / (4 * (k : ℝ) * log2 (m : ℝ)) ^ k < (r.size : ℝ) := by
  let ℓ' := (ℓ + 1) / 2
  have hℓ'1 : 1 ≤ ℓ' := by dsimp only [ℓ']; omega
  have hℓ'k : ℓ' ≤ k := by dsimp only [ℓ']; omega
  refine relativized_sos_size_lower_bound_core hm16 hℓ'1 hℓ'k hkm hpull r true (fun _ ↦ hpure) ?_
  intro href
  apply hdeg
  obtain ⟨r₀, hr₀⟩ := href
  refine ⟨r₀, hr₀.trans ?_⟩
  simp only [↓reduceIte]
  dsimp only [ℓ']; omega

end Papers.arxiv_1504_01656
