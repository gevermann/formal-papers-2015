module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00958.NMTS
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Papers.arxiv_1510_00958.TreeNP

/-!
# Numerical Matching with Target Sums using `K`-sets (`arXiv:1510.00958`, Section 3.1.1)

This module formalizes Section 3.1.1 (`sect:prove-nmtsk`) of `arXiv:1510.00958`: Numerical Matching
with Target Sums using `K`-sets (`NMTSK k`) is Strongly NP-Complete for every `k ≥ 2` via the
pseudo-polynomial transformation `nmtsToNMTSK` from `NMTS` (Equations 1–4 of the paper).

## Main definitions

* `NMTSKInstance`, `encNMTSK`, `maxValNMTSK`, `NMTSK`, `nmtsToNMTSK`

## Main results

* `NMTSK_mem_NP`, `NMTSK_stronglyNPComplete`, `NMTSK_npComplete`
* Shared list-encoding length helpers `length_encList_append`, `length_encList_cons`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding-length helper lemmas -/

/-- Monotone pointwise map preserves or increases `encNatList` length. -/
theorem length_encNatList_map_le {l : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ l, x ≤ f x) :
    (encNatList l).length ≤ (encNatList (l.map f)).length := by
  change (encList encNat l).length ≤ (encList encNat (l.map f)).length
  rw [length_encList, length_encList, List.map_map]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    have h1 := length_encNat_mono (hf a List.mem_cons_self)
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
    omega

/-- Encoding length of a list append equals the sum of encoding lengths. -/
theorem length_encList_append {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  rw [length_encList, length_encList, length_encList, List.map_append, List.sum_append]

/-- Encoding length of a list cons. -/
theorem length_encList_cons {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = 2 * (enc a).length + 1 + (encList enc l).length := by
  rw [length_encList, length_encList, List.map_cons, List.sum_cons]

/-- Encoding length of `flatten` equals the sum of inner encoding lengths. -/
theorem length_encList_flatten {α : Type} (enc : α ↪ List Bool) (ls : List (List α)) :
    (encList enc ls.flatten).length = (ls.map fun l => (encList enc l).length).sum := by
  induction ls with
  | nil => simp [length_encList]
  | cons l ls ih =>
    rw [List.flatten_cons, length_encList_append, List.map_cons, List.sum_cons, ih]

/-- Exact encoding length of a nested `List (List α)`. -/
theorem length_encList_nested_le {α : Type} (enc : α ↪ List Bool) (ls : List (List α)) :
    (encList (encList enc) ls).length =
      2 * (encList enc ls.flatten).length + ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [length_encList_cons, List.flatten_cons, length_encList_append, List.length_cons, ih]
    omega

/-- `listMax` of a flattened list equals `listMax` of the inner maxima. -/
theorem listMax_flatten (ls : List (List ℕ)) :
    listMax ls.flatten = listMax (ls.map listMax) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons, listMax_append, List.map_cons, listMax_cons, ih]

/-- `listMax` of `List.replicate n c` is at most `c`. -/
theorem listMax_replicate_le (n c : ℕ) : listMax (List.replicate n c) ≤ c := by
  rw [listMax_le_iff]
  intro x hx
  exact le_of_eq (List.eq_of_mem_replicate hx)

/-! ### Section 3.1.1: `NMTSK` (Numerical Matching with Target Sums using `K`-sets) -/

/-- An instance of Numerical Matching with Target Sums using `K`-sets (`NMTSK`,
Section 3.1.1, Problem `prob:nmtsk`): `sets` lists the `K` ground multisets `X_1, ..., X_K`
of positive integer sizes and `targets` is the target vector `B = (b_1, ..., b_m)`. -/
@[ext]
structure NMTSKInstance where
  /-- The `K` sets of positive integer sizes `X_1, ..., X_K`. -/
  sets : List (List ℕ)
  /-- The target vector `B = (b_1, ..., b_m)`. -/
  targets : List ℕ
  deriving DecidableEq, Repr

/-- Underlying pair encoding for `NMTSKInstance`. -/
abbrev encNMTSKTuple : (List (List ℕ) × List ℕ) ↪ List Bool :=
  encPair (encList encNatList) encNatList

/-- Canonical binary encoding of `NMTSKInstance`. -/
@[expose] def encNMTSK : NMTSKInstance ↪ List Bool :=
  ⟨fun I => encNMTSKTuple (I.sets, I.targets), fun a b h => by
    have hp := encNMTSKTuple.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hp
    exact congrArg₂ NMTSKInstance.mk hp.1 hp.2⟩

/-- Exact bit-length formula for `encNMTSK`. -/
theorem length_encNMTSK (I : NMTSKInstance) :
    (encNMTSK I).length =
      2 * (encList encNatList I.sets).length + 1 + (encNatList I.targets).length := by
  change (encPair (encList encNatList) encNatList (I.sets, I.targets)).length = _
  rw [length_encPair]

/-- Projection `NMTSKInstance.sets` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmtsk_sets :
    ComputableInPolyTime NMTSKInstance.sets encNMTSK (encList encNatList) := by
  have h1 : ComputableInPolyTime (fun I : NMTSKInstance => (I.sets, I.targets))
      encNMTSK encNMTSKTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst (encList encNatList) encNatList).comp h1

/-- Projection `NMTSKInstance.targets` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmtsk_targets :
    ComputableInPolyTime NMTSKInstance.targets encNMTSK encNatList := by
  have h1 : ComputableInPolyTime (fun I : NMTSKInstance => (I.sets, I.targets))
      encNMTSK encNMTSKTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encList encNatList) encNatList).comp h1

/-- Constructor `NMTSKInstance.mk` from a pair is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nmtsk_mk :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => NMTSKInstance.mk p.1 p.2)
      encNMTSKTuple encNMTSK :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Maximum integer parameter `Max(I)` of an `NMTSK` instance. -/
@[expose] def maxValNMTSK (I : NMTSKInstance) : ℕ :=
  max (listMax (I.sets.map listMax)) (listMax I.targets)

/-- `maxValNMTSK` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_maxValNMTSK :
    ComputableInPolyTime maxValNMTSK encNMTSK encNat := by
  unfold maxValNMTSK
  have h1 : ComputableInPolyTime (fun I : NMTSKInstance => listMax (I.sets.map listMax))
      encNMTSK encNat :=
    computableInPolyTime_listMax.comp
      ((ComputableInPolyTime.map computableInPolyTime_listMax).comp
        computableInPolyTime_nmtsk_sets)
  have h2 : ComputableInPolyTime (fun I : NMTSKInstance => listMax I.targets)
      encNMTSK encNat :=
    computableInPolyTime_listMax.comp computableInPolyTime_nmtsk_targets
  exact ComputableInPolyTime.binary_max' h1 h2

/-- Numerical Matching with Target Sums using `K`-sets (`NMTSK`, Problem `prob:nmtsk`).
An instance `(X_1, ..., X_k; B)` is a YES-instance iff `|sets| = k`, each `X_i` has length
`m = |B|` with positive entries, `B` has positive entries, and there exist permutations
`rows[i]` of `X_i` whose `j`-th column sums to `B[j]` for every `j < m`. -/
@[expose] def NMTSK (k : ℕ) : Set NMTSKInstance :=
  { I | I.sets.length = k ∧
    (∀ X ∈ I.sets, X.length = I.targets.length ∧ ∀ x ∈ X, 0 < x) ∧
    (∀ b ∈ I.targets, 0 < b) ∧
    ∃ rows : List (List ℕ),
      rows.length = k ∧
      (∀ i < k, (rows.getD i []).Perm (I.sets.getD i [])) ∧
      ∀ j < I.targets.length,
        ((List.range k).map fun i => (rows.getD i []).getD j 0).sum = I.targets.getD j 0 }

private def nmtskVerifier (k : ℕ) (p : NMTSKInstance × List (List ℕ)) : Bool :=
  let I := p.1
  let rows := p.2
  (I.sets.length == k) &&
  (I.sets.all fun X => (X.length == I.targets.length) && X.all fun x => decide (0 < x)) &&
  (I.targets.all fun b => decide (0 < b)) &&
  (rows.length == k) &&
  ((List.range k).all fun i => checkPerm (rows.getD i []) (I.sets.getD i [])) &&
  ((List.range I.targets.length).all fun j =>
    ((List.range k).map fun i => (rows.getD i []).getD j 0).sum == I.targets.getD j 0)

private theorem nmtskVerifier_eq_true_iff (k : ℕ) (I : NMTSKInstance) (rows : List (List ℕ)) :
    nmtskVerifier k (I, rows) = true ↔
      I.sets.length = k ∧
      (∀ X ∈ I.sets, X.length = I.targets.length ∧ ∀ x ∈ X, 0 < x) ∧
      (∀ b ∈ I.targets, 0 < b) ∧
      rows.length = k ∧
      (∀ i < k, (rows.getD i []).Perm (I.sets.getD i [])) ∧
      ∀ j < I.targets.length,
        ((List.range k).map fun i => (rows.getD i []).getD j 0).sum = I.targets.getD j 0 := by
  unfold nmtskVerifier
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    checkPerm_eq_true_iff, List.mem_range]
  tauto

/-- `NMTSK k` belongs to `NP encNMTSK` (Section 3.1.1). -/
theorem NMTSK_mem_NP (k : ℕ) : NMTSK k ∈ NP encNMTSK := by
  let encIn := encPair encNMTSK (encList encNatList)
  refine mem_NP_of_check (Decoder.list (Decoder.list Decoder.nat)) (p := Polynomial.X)
    (check := nmtskVerifier k) ?_ ?_ ?_
  · unfold nmtskVerifier
    have h1 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) => p.1.sets.length == k) encIn encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const k)
    have h2 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) =>
          p.1.sets.all fun X => (X.length == p.1.targets.length) && X.all fun x => decide (0 < x))
        encIn encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hl : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × List ℕ => q.2.length == q.1.1.targets.length)
          (encPair encIn encNatList) encBool :=
        ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
      have hp : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × List ℕ => q.2.all fun x => decide (0 < x))
          (encPair encIn encNatList) encBool :=
        ComputableInPolyTime.allWithInput (by fun_prop)
          (ComputableInPolyTime.binary_pos.comp (by fun_prop))
      exact ComputableInPolyTime.bool_and.comp (hl.prod hp)
    have h3 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) => p.1.targets.all fun b => decide (0 < b))
        encIn encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h4 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) => p.2.length == k) encIn encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const k)
    have h5 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) =>
          (List.range k).all fun i => checkPerm (p.2.getD i []) (p.1.sets.getD i []))
        encIn encBool := by
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range k)) ?_
      have hg1 : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ => q.1.2.getD q.2 [])
          (encPair encIn encUnary) encNatList :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
      have hg2 : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ => q.1.1.sets.getD q.2 [])
          (encPair encIn encUnary) encNatList :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
      have hp : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ =>
            (q.1.2.getD q.2 [], q.1.1.sets.getD q.2 []))
          (encPair encIn encUnary) (encPair (encList encNat) (encList encNat)) := by
        change ComputableInPolyTime _ _ (encPair encNatList encNatList)
        exact hg1.prod hg2
      exact (computableInPolyTime_checkPerm encNat).comp hp
    have h6 : ComputableInPolyTime
        (fun p : NMTSKInstance × List (List ℕ) =>
          (List.range p.1.targets.length).all fun j =>
            ((List.range k).map fun i => (p.2.getD i []).getD j 0).sum == p.1.targets.getD j 0)
        encIn encBool := by
      have hr : ComputableInPolyTime
          (fun p : NMTSKInstance × List (List ℕ) => List.range p.1.targets.length)
          encIn (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.allWithInput hr ?_
      have hcol : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ =>
            (List.range k).map fun i => (q.1.2.getD i []).getD q.2 0)
          (encPair encIn encUnary) encNatList := by
        refine ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.const (encOut := encList encUnary) (List.range k)) ?_
        have hrow : ComputableInPolyTime
            (fun r : ((NMTSKInstance × List (List ℕ)) × ℕ) × ℕ => r.1.1.2.getD r.2 [])
            (encPair (encPair encIn encUnary) encUnary) encNatList :=
          ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
        exact ComputableInPolyTime.listGetDWithInput hrow (by fun_prop) 0
      have hsum : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ =>
            ((List.range k).map fun i => (q.1.2.getD i []).getD q.2 0).sum)
          (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.binary_sum.comp hcol
      have htgt : ComputableInPolyTime
          (fun q : (NMTSKInstance × List (List ℕ)) × ℕ => q.1.1.targets.getD q.2 0)
          (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      exact ComputableInPolyTime.beq hsum htgt
    have ha := ComputableInPolyTime.bool_and.comp (h1.prod h2)
    have hb := ComputableInPolyTime.bool_and.comp (ha.prod h3)
    have hc := ComputableInPolyTime.bool_and.comp (hb.prod h4)
    have hd := ComputableInPolyTime.bool_and.comp (hc.prod h5)
    exact ComputableInPolyTime.bool_and.comp (hd.prod h6)
  · intro I rows hw
    obtain ⟨hs, hX, hB, hr, hp, hsum⟩ := (nmtskVerifier_eq_true_iff k I rows).mp hw
    exact ⟨hs, hX, hB, rows, hr, hp, hsum⟩
  · intro I ⟨hs, hX, hB, rows, hr, hp, hsum⟩
    refine ⟨rows, (nmtskVerifier_eq_true_iff k I rows).mpr ⟨hs, hX, hB, hr, hp, hsum⟩, ?_⟩
    simp only [Polynomial.eval_X]
    have hlen_eq : (encList encNatList rows).length = (encList encNatList I.sets).length := by
      rw [length_encList, length_encList]
      congr 1
      apply List.ext_getElem
      · simp [hr, hs]
      · intro i hi _
        have hik : i < k := by simpa [hr] using hi
        simp only [List.getElem_map]
        have hpi := hp i hik
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < rows.length),
          List.getElem?_eq_getElem (by omega : i < I.sets.length)] at hpi
        simp only [Option.getD_some] at hpi
        have heq := length_encList_perm encNat hpi
        change 2 * (encList encNat rows[i]).length + 1 = 2 * (encList encNat I.sets[i]).length + 1
        rw [heq]
    have hlenI := length_encNMTSK I
    change (encList encNatList rows).length ≤ (encNMTSK I).length
    omega

/-- Pseudo-polynomial transformation from `NMTS` to `NMTSK k` (Section 3.1.1, Equations 1–4):
keeps `X_1 = X`, `X_2 = Y`, adds `k - 2` all-ones sets of size `m`, and shifts each target
`b_j` to `b_j + (k - 2)`. -/
@[expose] def nmtsToNMTSK (k : ℕ) (I : NMTSInstance) : NMTSKInstance :=
  ⟨I.xs :: I.ys :: List.replicate (k - 2) (List.replicate I.targets.length 1),
   I.targets.map fun b => b + (k - 2)⟩

private theorem nmtsToNMTSK_mem_iff {k : ℕ} (hk : 2 ≤ k) (I : NMTSInstance) :
    I ∈ NMTS ↔ nmtsToNMTSK k I ∈ NMTSK k := by
  constructor
  · rintro ⟨hlx, hly, hpx, hpy, hpt, xs', ys', hpmx, hpmy, hzip⟩
    refine ⟨by simp [nmtsToNMTSK]; omega, ?_, ?_, ?_⟩
    · intro X hX
      simp only [nmtsToNMTSK, List.mem_cons, List.mem_replicate] at hX
      rcases hX with rfl | rfl | ⟨_, rfl⟩
      · exact ⟨by simp only [nmtsToNMTSK, List.length_map, hlx], hpx⟩
      · exact ⟨by simp only [nmtsToNMTSK, List.length_map, hly], hpy⟩
      · exact ⟨by simp only [nmtsToNMTSK, List.length_map, List.length_replicate],
          fun x hx => by rw [List.eq_of_mem_replicate hx]; omega⟩
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      have := hpt b₀ hb₀; omega
    · refine ⟨xs' :: ys' :: List.replicate (k - 2) (List.replicate I.targets.length 1),
        by simp; omega, ?_, ?_⟩
      · intro i hi
        match i with
        | 0 => exact hpmx
        | 1 => exact hpmy
        | i + 2 =>
          simp only [nmtsToNMTSK, List.getD_cons_succ]
          exact List.Perm.refl _
      · intro j hj
        have hjm : j < I.targets.length := by simpa [nmtsToNMTSK] using hj
        have hkx : xs'.length = I.targets.length := hpmx.length_eq.trans hlx
        have hky : ys'.length = I.targets.length := hpmy.length_eq.trans hly
        have hsum_xy : xs'.getD j 0 + ys'.getD j 0 = I.targets.getD j 0 := by
          have hget := congrArg (fun l : List ℕ => l.getD j 0) hzip
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j < xs'.length),
            List.getElem?_eq_getElem (by omega : j < ys'.length),
            List.getElem?_eq_getElem hjm]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hkx, hky, hjm]),
            List.getElem?_eq_getElem hjm, List.getElem_zipWith] at hget
          simp only [Option.getD_some] at hget ⊢
          exact hget
        have hrange_split : List.range k = 0 :: 1 :: (List.range (k - 2)).map (2 + ·) := by
          have hkeq : k = 2 + (k - 2) := by omega
          conv_lhs => rw [hkeq, List.range_add]
          rfl
        rw [hrange_split, List.map_cons, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hones : ((List.range (k - 2)).map
            ((fun i => ((xs' :: ys' :: List.replicate (k - 2)
              (List.replicate I.targets.length 1)).getD i []).getD j 0) ∘ (2 + ·))) =
            List.replicate (k - 2) 1 := by
          apply List.ext_getElem
          · simp
          · intro t ht _
            have htk : t < k - 2 := by simpa using ht
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
              Function.comp_apply]
            rw [show 2 + t = t + 2 by omega, List.getD_cons_succ, List.getD_cons_succ]
            have hrow_t :
                (List.replicate (k - 2) (List.replicate I.targets.length 1)).getD t [] =
                  List.replicate I.targets.length 1 := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_replicate]; exact htk),
                List.getElem_replicate]
              rfl
            rw [hrow_t, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hjm),
              List.getElem_replicate]
            rfl
        rw [hones, List.sum_replicate, smul_eq_mul, Nat.mul_one]
        simp only [nmtsToNMTSK]
        have htg_map :
            (I.targets.map fun b => b + (k - 2)).getD j 0 = I.targets[j] + (k - 2) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map]; exact hjm),
            List.getElem_map]
          rfl
        have htg : I.targets.getD j 0 = I.targets[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
        rw [htg] at hsum_xy
        rw [htg_map]
        omega
  · rintro ⟨_, hX, _, rows, hrl, hperm, hcol⟩
    have hlx : I.xs.length = I.targets.length := by
      have h := (hX I.xs (by simp [nmtsToNMTSK])).1
      simpa [nmtsToNMTSK] using h
    have hly : I.ys.length = I.targets.length := by
      have h := (hX I.ys (by simp [nmtsToNMTSK])).1
      simpa [nmtsToNMTSK] using h
    have hpx : ∀ x ∈ I.xs, 0 < x := (hX I.xs (by simp [nmtsToNMTSK])).2
    have hpy : ∀ y ∈ I.ys, 0 < y := (hX I.ys (by simp [nmtsToNMTSK])).2
    have hpmx : (rows.getD 0 []).Perm I.xs := by
      simpa [nmtsToNMTSK] using hperm 0 (by omega)
    have hpmy : (rows.getD 1 []).Perm I.ys := by
      simpa [nmtsToNMTSK] using hperm 1 (by omega)
    have hlen0 : (rows.getD 0 []).length = I.targets.length := hpmx.length_eq.trans hlx
    have hlen1 : (rows.getD 1 []).length = I.targets.length := hpmy.length_eq.trans hly
    have htail_one : ∀ i, 2 ≤ i → i < k →
        rows.getD i [] = List.replicate I.targets.length 1 := by
      intro i hi2 hik
      have hpi := hperm i hik
      have hseti : (nmtsToNMTSK k I).sets.getD i [] = List.replicate I.targets.length 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
        simp only [nmtsToNMTSK, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
        rfl
      rw [hseti] at hpi
      rw [List.eq_replicate_iff]
      exact ⟨by simpa using hpi.length_eq, fun x hx => List.eq_of_mem_replicate (hpi.mem_iff.mp hx)⟩
    have hcol_xy : ∀ j < I.targets.length,
        (rows.getD 0 []).getD j 0 + (rows.getD 1 []).getD j 0 = I.targets.getD j 0 := by
      intro j hj
      have hc := hcol j (by simpa [nmtsToNMTSK] using hj)
      have hrange_split : List.range k = 0 :: 1 :: (List.range (k - 2)).map (2 + ·) := by
        have hkeq : k = 2 + (k - 2) := by omega
        conv_lhs => rw [hkeq, List.range_add]
        rfl
      rw [hrange_split, List.map_cons, List.map_cons, List.map_map,
        List.sum_cons, List.sum_cons] at hc
      have hones : ((List.range (k - 2)).map
          ((fun i => (rows.getD i []).getD j 0) ∘ (2 + ·))) = List.replicate (k - 2) 1 := by
        apply List.ext_getElem
        · simp
        · intro t ht _
          have htk : t < k - 2 := by simpa using ht
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
            Function.comp_apply]
          rw [htail_one (2 + t) (by omega) (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hj]), List.getElem_replicate]
          rfl
      rw [hones, List.sum_replicate, smul_eq_mul, Nat.mul_one] at hc
      simp only [nmtsToNMTSK] at hc
      conv at hc =>
        rhs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), List.getElem_map]
      have htg : I.targets.getD j 0 = I.targets[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [htg]
      simp only [Option.getD_some] at hc
      omega
    have hpt : ∀ b ∈ I.targets, 0 < b := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hxy := hcol_xy j hj
      have htg : I.targets.getD j 0 = I.targets[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      have hx0 : 0 < (rows.getD 0 []).getD j 0 := by
        set r0 := rows.getD 0 []
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < r0.length)]
        exact hpx _ (hpmx.mem_iff.mp (List.getElem_mem _))
      omega
    set r0 := rows.getD 0 []
    set r1 := rows.getD 1 []
    refine ⟨hlx, hly, hpx, hpy, hpt, r0, r1, hpmx, hpmy, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_zipWith, hlen0, hlen1, min_self]
    · intro j hj _
      have hj' : j < I.targets.length := by
        simp only [List.length_zipWith, hlen0, hlen1, min_self] at hj
        exact hj
      have hxy := hcol_xy j hj'
      simp only [List.getElem_zipWith]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j < r0.length),
        List.getElem?_eq_getElem (by omega : j < r1.length),
        List.getElem?_eq_getElem hj'] at hxy
      exact hxy

private theorem computableInPolyTime_nmtsToNMTSK (k : ℕ) :
    ComputableInPolyTime (nmtsToNMTSK k) encNMTS encNMTSK := by
  unfold nmtsToNMTSK
  have hones : ComputableInPolyTime
      (fun I : NMTSInstance => List.replicate I.targets.length 1) encNMTS encNatList :=
    ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 1)
  have hrep : ComputableInPolyTime
      (fun I : NMTSInstance => List.replicate (k - 2) (List.replicate I.targets.length 1))
      encNMTS (encList encNatList) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.const (k - 2)) hones
  have hc2 : ComputableInPolyTime
      (fun I : NMTSInstance => I.ys :: List.replicate (k - 2) (List.replicate I.targets.length 1))
      encNMTS (encList encNatList) :=
    (ComputableInPolyTime.cons encNatList).comp (computableInPolyTime_nmts_ys.prod hrep)
  have hc1 : ComputableInPolyTime
      (fun I : NMTSInstance =>
        I.xs :: I.ys :: List.replicate (k - 2) (List.replicate I.targets.length 1))
      encNMTS (encList encNatList) :=
    (ComputableInPolyTime.cons encNatList).comp (computableInPolyTime_nmts_xs.prod hc2)
  have hshift : ComputableInPolyTime
      (fun I : NMTSInstance => I.targets.map fun b => b + (k - 2)) encNMTS encNatList :=
    (ComputableInPolyTime.map
      (ComputableInPolyTime.binary_add' ComputableInPolyTime.id'
        (ComputableInPolyTime.const (k - 2)))).comp computableInPolyTime_nmts_targets
  exact computableInPolyTime_nmtsk_mk.comp (hc1.prod hshift)

/-- **Section 3.1.1**: `NMTSK k` is Strongly NP-Complete for every `k ≥ 2`. -/
theorem NMTSK_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encNMTSK maxValNMTSK (NMTSK k) := by
  refine NMTS_stronglyNPComplete.of_pseudoPolyTransformation
    (NMTSK_mem_NP k) computableInPolyTime_maxValNMTS computableInPolyTime_maxValNMTSK
    ⟨⟨[], []⟩, fun h => by have := h.1; simp at this; omega⟩ ?_
  refine ⟨nmtsToNMTSK k, nmtsToNMTSK_mem_iff hk,
    computableInPolyTime_to_unaryMax (computableInPolyTime_nmtsToNMTSK k), ?_, ?_⟩
  · refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 3, fun I => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [length_encNMTS, length_encNMTSK]
    simp only [nmtsToNMTSK]
    rw [length_encList_cons, length_encList_cons]
    have hshift : (encNatList I.targets).length ≤
        (encNatList (I.targets.map fun b => b + (k - 2))).length :=
      length_encNatList_map_le fun _ _ => Nat.le_add_right _ _
    omega
  · refine ⟨Polynomial.X + Polynomial.C (k + 1), fun I => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    simp only [maxValNMTSK, maxValNMTS_eq_max, nmtsToNMTSK, List.map_cons, listMax_cons,
      List.map_replicate]
    have hrep :
        listMax (List.replicate (k - 2) (listMax (List.replicate I.targets.length 1))) ≤ 1 := by
      exact (listMax_replicate_le _ _).trans (listMax_replicate_le _ _)
    have htg : listMax (I.targets.map fun b => b + (k - 2)) ≤ listMax I.targets + (k - 2) := by
      rw [listMax_le_iff]
      intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have := le_listMax_of_mem hb; omega
    omega

/-- Corollary of Section 3.1.1: `NMTSK k` is NP-Complete for every `k ≥ 2`. -/
theorem NMTSK_npComplete {k : ℕ} (hk : 2 ≤ k) : NPComplete encNMTSK (NMTSK k) :=
  (NMTSK_stronglyNPComplete hk).npComplete computableInPolyTime_maxValNMTSK
    ⟨⟨[], []⟩, fun h => by have := h.1; simp at this; omega⟩

end Papers.arxiv_1510_00958
