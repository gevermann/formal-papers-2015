module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sackman, "Perfect Consistent
   Hashing", arXiv:1503.04988, https://arxiv.org/abs/1503.04988. Original paper copyright (c)
   2015 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Section 1: Hash Functions and Consistent Hashing

This module formalizes the foundational definitions and Section 1 ("Introduction",
`main.tex:92-177`) of Matthew Sackman, *"Perfect Consistent Hashing"* (`arXiv:1503.04988`).

## Main definitions

* `Papers.arxiv_1503_04988.IsUniformHash`: uniformity of a deterministic hash function on a
  finite nonempty key space `K` into a finite nonempty set of hash codes `C`, formulated via
  `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.Probability.PMF.uniformOfFinset`.
* `Papers.arxiv_1503_04988.PreservesExistingOnAdd`: minimal remapping upon adding a hash code
  (no key moves between existing hash codes).
* `Papers.arxiv_1503_04988.PreservesSurvivingOnRemove`: minimal remapping upon removing a hash
  code (no key mapped to a surviving hash code is remapped).
* `Papers.arxiv_1503_04988.modHash`: the simple modular hash function `C[κ mod |C|]`.

## Main results

* `Papers.arxiv_1503_04988.modHash_uniform`: `modHash` is uniform on any positive multiple of
  `|C|`.
* `Papers.arxiv_1503_04988.modHash_unremapped_iff`: exact characterization of unremapped keys
  `{δ + ι * |C| * |C'| | δ < |C|, ι ∈ ℕ}` when `C' = C ++ [τ]`.
* `Papers.arxiv_1503_04988.modHash_unremapped_card_block` and
  `Papers.arxiv_1503_04988.modHash_retention_prob`: in any `|C| * |C'|` consecutive keys,
  exactly `|C|` keys are unremapped, giving retention probability `1 / |C'|`.
* `Papers.arxiv_1503_04988.modHash_retention_tendsto_zero`: retention probability approaches `0`
  as `|C| → ∞`.
* `Papers.arxiv_1503_04988.consistent_add_conditional_retention`: uniformity plus minimal
  remapping on addition forces every existing hash code `σ ∈ C` to retain exact fraction
  `|C| / |C'|` of its keys and donate `1 / |C'|` to the new hash code, yielding overall retention
  `|C| / |C'|` and remapping `1 / |C'|`.
* `Papers.arxiv_1503_04988.consistent_remove_conditional_redistribution`: uniformity plus
  minimal remapping on removal forces the removed hash code's keys to be distributed equally
  (fraction `1 / |C|` each) among the surviving hash codes.
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal Topology

/-! ### Uniformity and consistent-hashing predicates -/

/-- A deterministic hash function `h : K → α` on a finite nonempty key space `K` is *uniform* over
a finite nonempty set of hash codes `C` (`main.tex:94-101`) when pushing the uniform distribution
on `K` forward along `h` yields the uniform distribution on `C`. -/
def IsUniformHash {K α : Type*} [Fintype K] [Nonempty K]
    (C : Finset α) (hC : C.Nonempty) (h : K → α) : Prop :=
  (uniformOfFintype K).map h = uniformOfFinset C hC

/-- Minimal remapping property upon adding a new hash code `τ` (`main.tex:135-140`): no key is
remapped between existing hash codes, so every key either keeps its previous hash code or moves to
the newly added hash code `τ`. -/
def PreservesExistingOnAdd {K α : Type*} (h₁ h₂ : K → α) (τ : α) : Prop :=
  ∀ k : K, h₂ k = h₁ k ∨ h₂ k = τ

/-- Minimal remapping property upon removing hash codes leaving `C` (`main.tex:160-165`): every
key previously mapped to a surviving hash code `σ ∈ C` keeps its assignment. -/
def PreservesSurvivingOnRemove {K α : Type*} (C : Finset α) (h₁ h₂ : K → α) : Prop :=
  ∀ k : K, h₁ k ∈ C → h₂ k = h₁ k

/-- Characterization of `IsUniformHash` as equality of PMFs. -/
theorem isUniformHash_iff {K α : Type*} [Fintype K] [Nonempty K]
    {C : Finset α} {hC : C.Nonempty} {h : K → α} :
    IsUniformHash C hC h ↔ (uniformOfFintype K).map h = uniformOfFinset C hC :=
  Iff.rfl

/-- Characterization of `PreservesExistingOnAdd`. -/
theorem preservesExistingOnAdd_iff {K α : Type*} {h₁ h₂ : K → α} {τ : α} :
    PreservesExistingOnAdd h₁ h₂ τ ↔ ∀ k : K, h₂ k = h₁ k ∨ h₂ k = τ :=
  Iff.rfl

/-- Characterization of `PreservesSurvivingOnRemove`. -/
theorem preservesSurvivingOnRemove_iff {K α : Type*} {C : Finset α} {h₁ h₂ : K → α} :
    PreservesSurvivingOnRemove C h₁ h₂ ↔ ∀ k : K, h₁ k ∈ C → h₂ k = h₁ k :=
  Iff.rfl

/-- Characterization of `IsUniformHash` via exact probability `1 / |C|` for every `σ ∈ C`
(`main.tex:100-101`). -/
theorem isUniformHash_apply {K α : Type*} [Fintype K] [Nonempty K]
    {C : Finset α} {hC : C.Nonempty} {h : K → α}
    (hu : IsUniformHash C hC h) {σ : α} (hσ : σ ∈ C) :
    ((uniformOfFintype K).map h) σ = (C.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [hu, uniformOfFinset_apply]
  simp only [hσ, ↓reduceIte]

/-- A uniform hash function takes all its values inside `C`. -/
theorem isUniformHash_mem {K α : Type*} [Fintype K] [Nonempty K]
    {C : Finset α} {hC : C.Nonempty} {h : K → α}
    (hu : IsUniformHash C hC h) (k : K) : h k ∈ C := by
  have hmem : h k ∈ ((uniformOfFintype K).map h).support := by
    rw [PMF.support_map]
    exact ⟨k, mem_support_uniformOfFintype k, rfl⟩
  rw [hu, mem_support_uniformOfFinset_iff] at hmem
  exact hmem

/-- Exact fiber-count characterization of `IsUniformHash`: `h` maps every key into `C` and every
`σ ∈ C` has fiber size satisfying `|{k | h k = σ}| * |C| = |K|`. -/
theorem isUniformHash_iff_card {K α : Type*} [Fintype K] [Nonempty K] [DecidableEq α]
    {C : Finset α} {hC : C.Nonempty} {h : K → α} :
    IsUniformHash C hC h ↔
      (∀ k : K, h k ∈ C) ∧
      ∀ σ ∈ C, (Finset.univ.filter fun k : K ↦ h k = σ).card * C.card = Fintype.card K := by
  classical
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  have hKne : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hCpos : 0 < C.card := hC.card_pos
  have hCne : (C.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hCpos.ne'
  have hfiber (σ : α) :
      ((uniformOfFintype K).map h) σ =
        ((Finset.univ.filter fun k : K ↦ h k = σ).card : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
    rw [uniformOfFintype_map_apply]
    congr 1
    have hcard : Nat.card {k : K // h k = σ} = (Finset.univ.filter fun k : K ↦ h k = σ).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Nat.cast hcard
  constructor
  · intro hu
    refine ⟨isUniformHash_mem hu, fun σ hσ ↦ ?_⟩
    have hm : ((Finset.univ.filter fun k : K ↦ h k = σ).card : ℝ≥0∞) /
        (Fintype.card K : ℝ≥0∞) = (C.card : ℝ≥0∞)⁻¹ := by
      rw [← hfiber σ]
      exact isUniformHash_apply hu hσ
    have hmul := congrArg (· * ((Fintype.card K : ℝ≥0∞) * (C.card : ℝ≥0∞))) hm
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (Fintype.card K : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel hKne (ENNReal.natCast_ne_top _), one_mul] at hmul
    rw [mul_left_comm, ENNReal.inv_mul_cancel hCne (ENNReal.natCast_ne_top _),
      mul_one, ← Nat.cast_mul] at hmul
    exact Nat.cast_injective hmul
  · rintro ⟨hmem, hcard⟩
    ext σ
    rw [hfiber σ, uniformOfFinset_apply]
    by_cases hσ : σ ∈ C
    · simp only [hσ, ↓reduceIte]
      have hmul :
          ((Finset.univ.filter fun k : K ↦ h k = σ).card : ℝ≥0∞) * (C.card : ℝ≥0∞) =
            (Fintype.card K : ℝ≥0∞) := by
        exact_mod_cast hcard σ hσ
      have hfne : ((Finset.univ.filter fun k : K ↦ h k = σ).card : ℝ≥0∞) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hmul
        exact hKne hmul.symm
      rw [div_eq_mul_inv, ← hmul, ENNReal.mul_inv (Or.inl hfne) (Or.inr hCne)]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hfne (ENNReal.natCast_ne_top _), one_mul]
    · simp only [hσ, ↓reduceIte]
      have hemp : (Finset.univ.filter fun k : K ↦ h k = σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        exact hσ (hk ▸ hmem k)
      rw [hemp, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Exact fiber cardinality for a uniform hash function: every `σ ∈ C` has `|K| / |C|` keys. -/
theorem isUniformHash_fiber_card {K α : Type*} [Fintype K] [Nonempty K] [DecidableEq α]
    {C : Finset α} {hC : C.Nonempty} {h : K → α}
    (hu : IsUniformHash C hC h) {σ : α} (hσ : σ ∈ C) :
    (Finset.univ.filter fun k : K ↦ h k = σ).card * C.card = Fintype.card K :=
  (isUniformHash_iff_card.mp hu).2 σ hσ

/-- Uniformity on a finite key space `K` forces `|C| ∣ |K|`. -/
theorem isUniformHash_card_dvd {K α : Type*} [Fintype K] [Nonempty K]
    {C : Finset α} {hC : C.Nonempty} {h : K → α}
    (hu : IsUniformHash C hC h) : C.card ∣ Fintype.card K := by
  classical
  rcases hC with ⟨σ, hσ⟩
  exact ⟨(Finset.univ.filter fun k : K ↦ h k = σ).card,
    by rw [mul_comm]; exact (isUniformHash_fiber_card hu hσ).symm⟩

/-! ### Section 1: Simple modular hashing (`main.tex:103-122`) -/

/-- The simple modular hash function `h_C(κ) = C[κ mod |C|]` (`main.tex:103-108`). -/
@[expose]
def modHash {α : Type*} (C : List α) (hC : C ≠ []) (κ : ℕ) : α :=
  C[κ % C.length]'(Nat.mod_lt κ (List.length_pos_of_ne_nil hC))

/-- `modHash` always returns a member of `C`. -/
theorem modHash_mem {α : Type*} (C : List α) (hC : C ≠ []) (κ : ℕ) :
    modHash C hC κ ∈ C :=
  List.getElem_mem _

/-- `modHash` depends only on `κ mod |C|`. -/
theorem modHash_mod {α : Type*} (C : List α) (hC : C ≠ []) (κ : ℕ) :
    modHash C hC (κ % C.length) = modHash C hC κ := by
  simp only [modHash, Nat.mod_mod]

/-- Nonemptiness of `(c :: cs).toFinset`. -/
theorem cons_toFinset_nonempty {α : Type*} [DecidableEq α] (c : α) (cs : List α) :
    (c :: cs).toFinset.Nonempty :=
  ⟨c, List.mem_toFinset.mpr List.mem_cons_self⟩

private theorem add_mod_eq_sub {x n : ℕ} (hx : x < 2 * n) (hge : n ≤ x) :
    x % n = x - n := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_cancel_left {a b c n : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have h0 : 0 < n := by omega
  have ha : a % n < n := Nat.mod_lt a h0
  have h1 : (a % n + b) % n = (a % n + c) % n := by
    rw [Nat.mod_add_mod, h, ← Nat.mod_add_mod]
  by_cases hA : a % n + b < n <;> by_cases hB : a % n + c < n
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1
    omega
  · have hBm : (a % n + c) % n = a % n + c - n := add_mod_eq_sub (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hA, hBm] at h1
    omega
  · have hAm : (a % n + b) % n = a % n + b - n := add_mod_eq_sub (by omega) (by omega)
    rw [hAm, Nat.mod_eq_of_lt hB] at h1
    omega
  · have hAm : (a % n + b) % n = a % n + b - n := add_mod_eq_sub (by omega) (by omega)
    have hBm : (a % n + c) % n = a % n + c - n := add_mod_eq_sub (by omega) (by omega)
    rw [hAm, hBm] at h1
    omega

/-- On any contiguous block of `|(c :: cs)| * (m + 1)` keys, `modHash` is perfectly uniform over
distinct hash codes `c :: cs` (`main.tex:98-108`). -/
theorem modHash_uniform {α : Type*} [DecidableEq α]
    (c : α) (cs : List α) (hnodup : (c :: cs).Nodup) (m a : ℕ) :
    IsUniformHash (c :: cs).toFinset (cons_toFinset_nonempty c cs)
      (fun k : Fin ((c :: cs).length * (m + 1)) ↦
        modHash (c :: cs) (List.cons_ne_nil c cs) (a + k.val)) := by
  set C := c :: cs with hC_def
  have hC : C ≠ [] := List.cons_ne_nil c cs
  have hlen : 0 < C.length := List.length_pos_of_ne_nil hC
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ List.mem_toFinset.mpr (modHash_mem C hC (a + k.val)), fun σ hσ ↦ ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin]
  have hσL : σ ∈ C := List.mem_toFinset.mp hσ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσL
  have hfilt :
      (Finset.univ.filter fun k : Fin (C.length * (m + 1)) ↦
          modHash C hC (a + k.val) = C[i]) =
        Finset.univ.filter fun k : Fin (C.length * (m + 1)) ↦ (a + k.val) % C.length = i := by
    refine Finset.filter_congr fun k _ ↦ ?_
    simp only [modHash]
    constructor
    · intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨(a + k.val) % C.length, Nat.mod_lt _ hlen⟩ : Fin C.length) = ⟨i, hi⟩ :=
        hinj heq
      exact congrArg Fin.val hfin
    · intro hmod
      congr 1
  rw [hfilt]
  let r := (i + C.length - a % C.length) % C.length
  have hrlt : r < C.length := Nat.mod_lt _ hlen
  have hrmod : (a + r) % C.length = i := by
    have ha : a % C.length < C.length := Nat.mod_lt _ hlen
    have hsum : a % C.length + (i + C.length - a % C.length) = i + C.length := by omega
    calc
      (a + r) % C.length
          = (a % C.length + (i + C.length - a % C.length) % C.length) % C.length := by
            rw [Nat.add_mod, Nat.mod_mod]
      _ = (a % C.length + (i + C.length - a % C.length)) % C.length :=
            Nat.add_mod_mod _ _ _
      _ = (i + C.length) % C.length := by rw [hsum]
      _ = i % C.length := Nat.add_mod_right i C.length
      _ = i := Nat.mod_eq_of_lt hi
  let f : Fin (m + 1) → Fin (C.length * (m + 1)) := fun q ↦
    ⟨r + q.val * C.length, by
      calc r + q.val * C.length
          < C.length + q.val * C.length := Nat.add_lt_add_right hrlt _
        _ = (q.val + 1) * C.length := by ring
        _ ≤ (m + 1) * C.length := Nat.mul_le_mul_right _ q.isLt
        _ = C.length * (m + 1) := Nat.mul_comm _ _⟩
  have hcard_eq :
      (Finset.univ.filter fun k : Fin (C.length * (m + 1)) ↦ (a + k.val) % C.length = i).card =
        m + 1 := by
    have hbij :
        (Finset.univ : Finset (Fin (m + 1))).card =
          (Finset.univ.filter fun k : Fin (C.length * (m + 1)) ↦
            (a + k.val) % C.length = i).card := by
      refine Finset.card_bij (fun q _ ↦ f q) ?_ ?_ ?_
      · intro q _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (a + (r + q.val * C.length)) % C.length = i
        rw [← Nat.add_assoc, Nat.add_mul_mod_self_right, hrmod]
      · intro q₁ _ q₂ _ hq
        have hv : r + q₁.val * C.length = r + q₂.val * C.length := congrArg Fin.val hq
        have hmul : q₁.val * C.length = q₂.val * C.length := Nat.add_left_cancel hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hlen hmul)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkr : k.val % C.length = r := by
          apply mod_add_cancel_left (a := a) (Nat.mod_lt _ hlen) hrlt
          rw [Nat.add_mod_mod, hk, hrmod]
        have hqlt : k.val / C.length < m + 1 := Nat.div_lt_of_lt_mul k.isLt
        refine ⟨⟨k.val / C.length, hqlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change r + (k.val / C.length) * C.length = k.val
        rw [← hkr]
        exact Nat.mod_add_div' k.val C.length
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard_eq, Nat.mul_comm]

/-- Exact characterization of the keys that are NOT remapped by `modHash` when appending a single
fresh hash code `τ` to `C` (`main.tex:111-115`):
`h_C(κ) = h_{C ++ [τ]}(κ) ↔ ∃ δ < |C|, ∃ ι : ℕ, κ = δ + ι * (|C| * |C ++ [τ]|)`. -/
theorem modHash_unremapped_iff {α : Type*} {C : List α} (hC : C ≠ []) (τ : α)
    (hnodup : (C ++ [τ]).Nodup) (κ : ℕ) :
    modHash C hC κ = modHash (C ++ [τ]) (List.append_ne_nil_of_left_ne_nil hC [τ]) κ ↔
      ∃ δ < C.length, ∃ ι : ℕ, κ = δ + ι * (C.length * (C ++ [τ]).length) := by
  have hlen : 0 < C.length := List.length_pos_of_ne_nil hC
  have hlen' : (C ++ [τ]).length = C.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hlen'_pos : 0 < (C ++ [τ]).length := by omega
  have hcop : Nat.Coprime C.length (C ++ [τ]).length := by
    rw [hlen']
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right C.length)
  constructor
  · intro heq
    have hmod_lt : κ % C.length < (C ++ [τ]).length := by
      have := Nat.mod_lt κ hlen
      omega
    have hget : (C ++ [τ])[κ % C.length]'hmod_lt =
        (C ++ [τ])[κ % (C ++ [τ]).length]'(Nat.mod_lt κ hlen'_pos) := by
      have hlhs : (C ++ [τ])[κ % C.length]'hmod_lt = C[κ % C.length]'(Nat.mod_lt κ hlen) :=
        List.getElem_append_left (Nat.mod_lt κ hlen)
      rw [hlhs]
      exact heq
    have hmod_eq : κ % C.length = κ % (C ++ [τ]).length :=
      congrArg Fin.val <|
        (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨κ % C.length, hmod_lt⟩)
          (a₂ := ⟨κ % (C ++ [τ]).length, Nat.mod_lt κ hlen'_pos⟩) hget
    set δ := κ % C.length
    have hδ_lt : δ < C.length := Nat.mod_lt κ hlen
    have hdvd1 : C.length ∣ κ - δ := by
      have hdiv : C.length * (κ / C.length) = κ - δ := by
        have := Nat.div_add_mod κ C.length
        omega
      exact ⟨κ / C.length, hdiv.symm⟩
    have hdvd2 : (C ++ [τ]).length ∣ κ - δ := by
      have hdiv : (C ++ [τ]).length * (κ / (C ++ [τ]).length) = κ - δ := by
        have := Nat.div_add_mod κ (C ++ [τ]).length
        omega
      exact ⟨κ / (C ++ [τ]).length, hdiv.symm⟩
    have hdvd : C.length * (C ++ [τ]).length ∣ κ - δ := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    rcases hdvd with ⟨ι, hι⟩
    refine ⟨δ, hδ_lt, ι, ?_⟩
    rw [Nat.mul_comm] at hι
    have hle : δ ≤ κ := Nat.mod_le κ C.length
    omega
  · rintro ⟨δ, hδ, ι, rfl⟩
    have hδ' : δ < (C ++ [τ]).length := by omega
    have h1 : (δ + ι * (C.length * (C ++ [τ]).length)) % C.length = δ := by
      rw [show ι * (C.length * (C ++ [τ]).length) = (ι * (C ++ [τ]).length) * C.length by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hδ]
    have h2 : (δ + ι * (C.length * (C ++ [τ]).length)) % (C ++ [τ]).length = δ := by
      rw [show ι * (C.length * (C ++ [τ]).length) = (ι * C.length) * (C ++ [τ]).length by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hδ']
    simp only [modHash, h1, h2]
    symm
    exact List.getElem_append_left hδ

/-- In any contiguous block of `|C| * (|C| + 1)` keys, `modHash` retains **exactly** `|C|` keys
upon appending a fresh hash code `τ` (`main.tex:115-119`). -/
theorem modHash_unremapped_card_block {α : Type*} [DecidableEq α]
    {C : List α} (hC : C ≠ []) (τ : α) (hnodup : (C ++ [τ]).Nodup) (a : ℕ) :
    (Finset.univ.filter fun k : Fin (C.length * (C.length + 1)) ↦
        modHash C hC (a + k.val) =
          modHash (C ++ [τ]) (List.append_ne_nil_of_left_ne_nil hC [τ]) (a + k.val)).card =
      C.length := by
  have hlen : 0 < C.length := List.length_pos_of_ne_nil hC
  have hlen' : (C ++ [τ]).length = C.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hM : 0 < C.length * (C.length + 1) := Nat.mul_pos hlen (Nat.succ_pos _)
  set M := C.length * (C.length + 1)
  have hiff (k : Fin M) :
      modHash C hC (a + k.val) =
          modHash (C ++ [τ]) (List.append_ne_nil_of_left_ne_nil hC [τ]) (a + k.val) ↔
        (a + k.val) % M < C.length := by
    rw [modHash_unremapped_iff hC τ hnodup (a + k.val), hlen']
    constructor
    · rintro ⟨δ, hδ, ι, hκ⟩
      have hδM : δ < M := lt_of_lt_of_le hδ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [hκ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hδM]
      exact hδ
    · intro hlt
      exact ⟨(a + k.val) % M, hlt, (a + k.val) / M, by
        rw [Nat.mul_comm, Nat.mod_add_div]⟩
  have hfilt :
      (Finset.univ.filter fun k : Fin M ↦
          modHash C hC (a + k.val) =
            modHash (C ++ [τ]) (List.append_ne_nil_of_left_ne_nil hC [τ]) (a + k.val)) =
        Finset.univ.filter fun k : Fin M ↦ (a + k.val) % M < C.length :=
    Finset.filter_congr fun k _ ↦ hiff k
  rw [hfilt]
  have hbij :
      (Finset.univ : Finset (Fin C.length)).card =
        (Finset.univ.filter fun k : Fin M ↦ (a + k.val) % M < C.length).card := by
    refine Finset.card_bij
      (fun (δ : Fin C.length) _ ↦ (⟨(δ.val + M - a % M) % M, Nat.mod_lt _ hM⟩ : Fin M)) ?_ ?_ ?_
    · intro δ _
      have hδM : δ.val < M := lt_of_lt_of_le δ.isLt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have haM : a % M < M := Nat.mod_lt _ hM
      have hsum : a % M + (δ.val + M - a % M) = δ.val + M := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod : (a + (δ.val + M - a % M) % M) % M = δ.val := by
        calc
          (a + (δ.val + M - a % M) % M) % M
              = (a % M + (δ.val + M - a % M) % M % M) % M := Nat.add_mod _ _ _
          _ = (a % M + (δ.val + M - a % M) % M) % M := by rw [Nat.mod_mod]
          _ = (a % M + (δ.val + M - a % M)) % M := Nat.add_mod_mod _ _ _
          _ = (δ.val + M) % M := by rw [hsum]
          _ = δ.val % M := Nat.add_mod_right _ _
          _ = δ.val := Nat.mod_eq_of_lt hδM
      rw [hmod]
      exact δ.isLt
    · intro δ₁ _ δ₂ _ heq
      have h1 : δ₁.val < M := lt_of_lt_of_le δ₁.isLt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have h2 : δ₂.val < M := lt_of_lt_of_le δ₂.isLt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have haM : a % M < M := Nat.mod_lt _ hM
      have hval : (δ₁.val + M - a % M) % M = (δ₂.val + M - a % M) % M := congrArg Fin.val heq
      have hadd : (a % M + (δ₁.val + M - a % M)) % M = (a % M + (δ₂.val + M - a % M)) % M := by
        rw [Nat.add_mod, hval, ← Nat.add_mod]
      have hs1 : a % M + (δ₁.val + M - a % M) = δ₁.val + M := by omega
      have hs2 : a % M + (δ₂.val + M - a % M) = δ₂.val + M := by omega
      rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2] at hadd
      exact Fin.ext hadd
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨(a + k.val) % M, hk⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have haM : a % M < M := Nat.mod_lt _ hM
      have hkM : k.val < M := k.isLt
      change ((a + k.val) % M + M - a % M) % M = k.val
      by_cases hle : a % M + k.val < M
      · have hm : (a + k.val) % M = a % M + k.val := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hkM, Nat.mod_eq_of_lt hle]
        rw [hm]
        have hs : a % M + k.val + M - a % M = k.val + M := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt hkM]
      · have hm : (a + k.val) % M = a % M + k.val - M := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hkM]
          exact add_mod_eq_sub (by omega) (by omega)
        rw [hm]
        have hs : a % M + k.val - M + M - a % M = k.val := by omega
        rw [hs, Nat.mod_eq_of_lt hkM]
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- For simple modular hashing on a uniform block of `|c :: cs| * (|c :: cs| + 1)` keys, the
probability that a key is NOT remapped is `1 / (|c :: cs| + 1)` (`main.tex:118-119`). -/
theorem modHash_retention_prob {α : Type*} [DecidableEq α]
    (c : α) (cs : List α) (τ : α) (hnodup : ((c :: cs) ++ [τ]).Nodup) (a : ℕ) :
    ((uniformOfFintype (Fin ((c :: cs).length * ((c :: cs).length + 1)))).map
      (fun k : Fin ((c :: cs).length * ((c :: cs).length + 1)) ↦
        decide (modHash (c :: cs) (List.cons_ne_nil c cs) (a + k.val) =
          modHash ((c :: cs) ++ [τ])
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c cs) [τ]) (a + k.val)))) true =
      (((c :: cs).length + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  set C := c :: cs
  have hC : C ≠ [] := List.cons_ne_nil c cs
  have hlen : 0 < C.length := List.length_pos_of_ne_nil hC
  rw [uniformOfFintype_map_apply, Fintype.card_fin]
  have hcard : Nat.card {k : Fin (C.length * (C.length + 1)) //
      decide (modHash C hC (a + k.val) =
        modHash (C ++ [τ]) (List.append_ne_nil_of_left_ne_nil hC [τ]) (a + k.val)) = true} =
      C.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [decide_eq_true_eq] using modHash_unremapped_card_block hC τ hnodup a
  rw [hcard, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hlen.ne'))
      (Or.inr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))),
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hlen.ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-- As the number of hash codes grows large, the simple modular hash retention probability
`1 / (|C| + 1)` approaches `0` (`main.tex:119-122`). -/
theorem modHash_retention_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) Filter.atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### Section 1: Consistent-hashing uniformity + remapping identities (`main.tex:142-168`) -/

/-- Under `PreservesExistingOnAdd`, no key moves from another existing hash code to `σ ∈ C`:
the new fiber of `σ` equals the intersection of the old and new fibers of `σ`. -/
theorem consistent_add_fiber_eq_inter {K α : Type*} [Fintype K] [DecidableEq α]
    {C : Finset α} {h₁ h₂ : K → α} {τ : α}
    (hτ : τ ∉ C) (hrem : PreservesExistingOnAdd h₁ h₂ τ) {σ : α} (hσ : σ ∈ C) :
    (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ) =
      Finset.univ.filter fun k : K ↦ h₂ k = σ := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro hk2
    refine ⟨?_, hk2⟩
    rcases hrem k with hsame | hnew
    · exact hsame.symm.trans hk2
    · exact absurd (hk2.symm.trans hnew) (fun h ↦ hτ (h ▸ hσ))

/-- Consistent-hashing addition theorem (`main.tex:144-160`): if `h₁` is uniform on `C`, `h₂` is
uniform on `insert τ C` (`τ ∉ C`), and no key moves between existing hash codes, then for every
existing `σ ∈ C`:
1. The exact conditional retention probability `P(h₂(κ) = σ | h₁(κ) = σ)` is `|C| / |insert τ C|`.
2. The exact conditional donation probability `P(h₂(κ) = τ | h₁(κ) = σ)` is `1 / |insert τ C|`.
3. The overall retention probability `P(h₂(κ) = h₁(κ))` is `|C| / |insert τ C|` and overall
   remapping probability `P(h₂(κ) = τ)` is `1 / |insert τ C|` (the complement of modular hashing's
   `1 / |insert τ C|` retention, `main.tex:165-168`). -/
theorem consistent_add_conditional_retention {K α : Type*} [Fintype K] [Nonempty K] [DecidableEq α]
    {C : Finset α} (hC : C.Nonempty) {τ : α} (hτ : τ ∉ C) {h₁ h₂ : K → α}
    (hu₁ : IsUniformHash C hC h₁)
    (hu₂ : IsUniformHash (insert τ C) (Finset.insert_nonempty τ C) h₂)
    (hrem : PreservesExistingOnAdd h₁ h₂ τ) :
    (∀ σ ∈ C,
      ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ).card : ℝ) /
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) =
        (C.card : ℝ) / ((insert τ C).card : ℝ)) ∧
    (∀ σ ∈ C,
      ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ).card : ℝ) /
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) =
        1 / ((insert τ C).card : ℝ)) ∧
    (((Finset.univ.filter fun k : K ↦ h₂ k = h₁ k).card : ℝ) / (Fintype.card K : ℝ) =
      (C.card : ℝ) / ((insert τ C).card : ℝ)) ∧
    (((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) / (Fintype.card K : ℝ) =
      1 / ((insert τ C).card : ℝ)) := by
  classical
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hC'card : (insert τ C).card = C.card + 1 := Finset.card_insert_of_notMem hτ
  have hC'pos : (0 : ℝ) < ((insert τ C).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hret_σ : ∀ σ ∈ C,
      ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ).card : ℝ) /
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) =
        (C.card : ℝ) / ((insert τ C).card : ℝ) := by
    intro σ hσ
    rw [consistent_add_fiber_eq_inter hτ hrem hσ]
    have hf1 : ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) * (C.card : ℝ) =
        (Fintype.card K : ℝ) := by
      exact_mod_cast isUniformHash_fiber_card hu₁ hσ
    have hf2 : ((Finset.univ.filter fun k : K ↦ h₂ k = σ).card : ℝ) * ((insert τ C).card : ℝ) =
        (Fintype.card K : ℝ) := by
      exact_mod_cast isUniformHash_fiber_card hu₂ (Finset.mem_insert_of_mem hσ)
    have hf1_ne : ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hf1
      linarith
    rw [div_eq_div_iff hf1_ne hC'pos.ne']
    linarith
  have hdon_σ : ∀ σ ∈ C,
      ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ).card : ℝ) /
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) =
        1 / ((insert τ C).card : ℝ) := by
    intro σ hσ
    have hdisj : Disjoint
        (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ)
        (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact hτ (h1.2.symm.trans h2.2 ▸ hσ)
    have hunion :
        (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ) ∪
          (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ) =
        Finset.univ.filter fun k : K ↦ h₁ k = σ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hk1
        rcases hrem k with hsame | hnew
        · exact Or.inl ⟨hk1, hsame.trans hk1⟩
        · exact Or.inr ⟨hk1, hnew⟩
    have hsum :
        (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ).card +
          (Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ).card =
        (Finset.univ.filter fun k : K ↦ h₁ k = σ).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hf1 : ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) * (C.card : ℝ) =
        (Fintype.card K : ℝ) := by
      exact_mod_cast isUniformHash_fiber_card hu₁ hσ
    have hf1_ne : ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hf1
      linarith
    have hret := hret_σ σ hσ
    have hsumR :
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ).card : ℝ) +
          ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ).card : ℝ) =
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) := by
      exact_mod_cast hsum
    have hC'R : ((insert τ C).card : ℝ) = (C.card : ℝ) + 1 := by exact_mod_cast hC'card
    have h1 :
        ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = σ).card : ℝ) /
            ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) +
          ((Finset.univ.filter fun k : K ↦ h₁ k = σ ∧ h₂ k = τ).card : ℝ) /
            ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) = 1 := by
      rw [← add_div, hsumR, div_self hf1_ne]
    rw [hret] at h1
    have hsub : (1 : ℝ) - (C.card : ℝ) / ((insert τ C).card : ℝ) =
        1 / ((insert τ C).card : ℝ) := by
      rw [hC'R]
      field_simp
      ring
    linarith
  have htau_prob :
      ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) / (Fintype.card K : ℝ) =
        1 / ((insert τ C).card : ℝ) := by
    have hfτ : ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) * ((insert τ C).card : ℝ) =
        (Fintype.card K : ℝ) := by
      exact_mod_cast isUniformHash_fiber_card hu₂ (Finset.mem_insert_self τ C)
    rw [div_eq_div_iff hKpos.ne' hC'pos.ne']
    linarith
  have htot_ret :
      ((Finset.univ.filter fun k : K ↦ h₂ k = h₁ k).card : ℝ) / (Fintype.card K : ℝ) =
        (C.card : ℝ) / ((insert τ C).card : ℝ) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun k : K ↦ h₂ k = h₁ k)
        (Finset.univ.filter fun k : K ↦ h₂ k = τ) := by
      rw [Finset.disjoint_filter]
      intro k _ hsame hnew
      exact hτ (hnew.symm.trans hsame ▸ isUniformHash_mem hu₁ k)
    have hunion :
        (Finset.univ.filter fun k : K ↦ h₂ k = h₁ k) ∪
          (Finset.univ.filter fun k : K ↦ h₂ k = τ) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hrem k
    have hsum :
        (Finset.univ.filter fun k : K ↦ h₂ k = h₁ k).card +
          (Finset.univ.filter fun k : K ↦ h₂ k = τ).card = Fintype.card K := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsumR :
        ((Finset.univ.filter fun k : K ↦ h₂ k = h₁ k).card : ℝ) +
          ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) = (Fintype.card K : ℝ) := by
      exact_mod_cast hsum
    have hC'R : ((insert τ C).card : ℝ) = (C.card : ℝ) + 1 := by exact_mod_cast hC'card
    have h1 :
        ((Finset.univ.filter fun k : K ↦ h₂ k = h₁ k).card : ℝ) / (Fintype.card K : ℝ) +
          ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) / (Fintype.card K : ℝ) = 1 := by
      rw [← add_div, hsumR, div_self hKpos.ne']
    rw [htau_prob] at h1
    have hsub : (1 : ℝ) - 1 / ((insert τ C).card : ℝ) =
        (C.card : ℝ) / ((insert τ C).card : ℝ) := by
      rw [hC'R]
      field_simp
      ring
    linarith
  exact ⟨hret_σ, hdon_σ, htot_ret, htau_prob⟩

/-- Consistent-hashing removal theorem (`main.tex:160-165`): if `h₂` is uniform on
`insert τ C` (`τ ∉ C`, `C.Nonempty`), `h₁` is uniform on `C`, and every key mapped to a surviving
hash code `σ ∈ C` stays fixed, then the keys formerly mapped to the removed hash code `τ` are
distributed **equally** among the surviving hash codes: each `σ ∈ C` receives exact conditional
fraction `1 / |C|` of `τ`'s keys. -/
theorem consistent_remove_conditional_redistribution
    {K α : Type*} [Fintype K] [Nonempty K] [DecidableEq α]
    {C : Finset α} (hC : C.Nonempty) {τ : α} (hτ : τ ∉ C) {h₂ h₁ : K → α}
    (hu₂ : IsUniformHash (insert τ C) (Finset.insert_nonempty τ C) h₂)
    (hu₁ : IsUniformHash C hC h₁)
    (hrem : PreservesSurvivingOnRemove C h₂ h₁) :
    ∀ σ ∈ C,
      ((Finset.univ.filter fun k : K ↦ h₂ k = τ ∧ h₁ k = σ).card : ℝ) /
        ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) =
        1 / (C.card : ℝ) := by
  classical
  intro σ hσ
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hC'card : (insert τ C).card = C.card + 1 := Finset.card_insert_of_notMem hτ
  have hdisj : Disjoint
      (Finset.univ.filter fun k : K ↦ h₂ k = σ)
      (Finset.univ.filter fun k : K ↦ h₂ k = τ ∧ h₁ k = σ) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    exact hτ (h1.symm.trans h2.1 ▸ hσ)
  have hunion :
      (Finset.univ.filter fun k : K ↦ h₂ k = σ) ∪
        (Finset.univ.filter fun k : K ↦ h₂ k = τ ∧ h₁ k = σ) =
      Finset.univ.filter fun k : K ↦ h₁ k = σ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h2σ | ⟨_, h1σ⟩)
      · exact (hrem k (h2σ ▸ hσ)).trans h2σ
      · exact h1σ
    · intro h1σ
      have hm := isUniformHash_mem hu₂ k
      rw [Finset.mem_insert] at hm
      rcases hm with h2τ | h2C
      · exact Or.inr ⟨h2τ, h1σ⟩
      · exact Or.inl ((hrem k h2C).symm.trans h1σ)
  have hsum :
      (Finset.univ.filter fun k : K ↦ h₂ k = σ).card +
        (Finset.univ.filter fun k : K ↦ h₂ k = τ ∧ h₁ k = σ).card =
      (Finset.univ.filter fun k : K ↦ h₁ k = σ).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hf1 : ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) * (C.card : ℝ) =
      (Fintype.card K : ℝ) := by
    exact_mod_cast isUniformHash_fiber_card hu₁ hσ
  have hf2σ : ((Finset.univ.filter fun k : K ↦ h₂ k = σ).card : ℝ) * ((insert τ C).card : ℝ) =
      (Fintype.card K : ℝ) := by
    exact_mod_cast isUniformHash_fiber_card hu₂ (Finset.mem_insert_of_mem hσ)
  have hf2τ : ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) * ((insert τ C).card : ℝ) =
      (Fintype.card K : ℝ) := by
    exact_mod_cast isUniformHash_fiber_card hu₂ (Finset.mem_insert_self τ C)
  have hf2τ_ne : ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hf2τ
    linarith
  have hsumR :
      ((Finset.univ.filter fun k : K ↦ h₂ k = σ).card : ℝ) +
        ((Finset.univ.filter fun k : K ↦ h₂ k = τ ∧ h₁ k = σ).card : ℝ) =
      ((Finset.univ.filter fun k : K ↦ h₁ k = σ).card : ℝ) := by
    exact_mod_cast hsum
  have hC'R : ((insert τ C).card : ℝ) = (C.card : ℝ) + 1 := by exact_mod_cast hC'card
  have h2eq : ((Finset.univ.filter fun k : K ↦ h₂ k = σ).card : ℝ) =
      ((Finset.univ.filter fun k : K ↦ h₂ k = τ).card : ℝ) := by
    have hpos' : (0 : ℝ) < ((insert τ C).card : ℝ) := by linarith
    nlinarith
  rw [div_eq_div_iff hf2τ_ne hCpos.ne']
  nlinarith

end Papers.arxiv_1503_04988
