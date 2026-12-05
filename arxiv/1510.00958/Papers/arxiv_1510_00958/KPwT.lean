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

public import Papers.arxiv_1510_00958.NMTSK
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
# `K`-Partition with Targets (`arXiv:1510.00958`, Section 3.1.2)

This module formalizes Section 3.1.2 (`sect:prove-kpwt`) of `arXiv:1510.00958`: `K`-Partition with
Targets (`KPwT k`) is Strongly NP-Complete for every `k ≥ 2` via the base-`M` pseudo-polynomial
transformation `nmtskToKPwT` from `NMTSK k` (Equations 5–8 of the paper).

## Main definitions

* `KPwTInstance`, `encKPwT`, `maxValKPwT`, `KPwT`, `isValidNMTSK`, `nmtskToKPwT`

## Main results

* `KPwT_mem_NP`, `KPwT_stronglyNPComplete`, `KPwT_npComplete`
-/

public section

namespace Papers.arxiv_1510_00958

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 3.1.2: `KPwT` (`K`-Partition with Targets) -/

/-- An instance of `K`-Partition with Targets (`KPwT`, Section 3.1.2): a multiset `elems` of
`k * m` positive integer sizes and a target vector `targets` of `m` positive integers. -/
@[ext]
structure KPwTInstance where
  /-- Multiset of `k * m` positive integer sizes. -/
  elems : List ℕ
  /-- Target vector `B = (b_1, ..., b_m)` of `m` positive integers. -/
  targets : List ℕ
  deriving DecidableEq, Repr

/-- Underlying pair encoding for `KPwTInstance`. -/
abbrev encKPwTTuple : (List ℕ × List ℕ) ↪ List Bool :=
  encPair encNatList encNatList

/-- Canonical binary encoding of `KPwTInstance`. -/
@[expose] def encKPwT : KPwTInstance ↪ List Bool :=
  ⟨fun I => encKPwTTuple (I.elems, I.targets), fun a b h => by
    have hp := encKPwTTuple.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hp
    exact congrArg₂ KPwTInstance.mk hp.1 hp.2⟩

/-- Exact bit-length formula for `encKPwT`. -/
theorem length_encKPwT (I : KPwTInstance) :
    (encKPwT I).length = 2 * (encNatList I.elems).length + 1 + (encNatList I.targets).length := by
  change (encPair encNatList encNatList (I.elems, I.targets)).length = _
  rw [length_encPair]

/-- Projection `KPwTInstance.elems` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_kpwt_elems :
    ComputableInPolyTime KPwTInstance.elems encKPwT encNatList := by
  have h1 : ComputableInPolyTime (fun I : KPwTInstance => (I.elems, I.targets))
      encKPwT encKPwTTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNatList encNatList).comp h1

/-- Projection `KPwTInstance.targets` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_kpwt_targets :
    ComputableInPolyTime KPwTInstance.targets encKPwT encNatList := by
  have h1 : ComputableInPolyTime (fun I : KPwTInstance => (I.elems, I.targets))
      encKPwT encKPwTTuple := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encNatList encNatList).comp h1

/-- Constructor `KPwTInstance.mk` from a pair is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_kpwt_mk :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => KPwTInstance.mk p.1 p.2)
      encKPwTTuple encKPwT :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Maximum integer parameter `Max(I)` of a `KPwT` instance. -/
@[expose] def maxValKPwT (I : KPwTInstance) : ℕ :=
  max (listMax I.elems) (listMax I.targets)

/-- `maxValKPwT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_maxValKPwT :
    ComputableInPolyTime maxValKPwT encKPwT encNat := by
  unfold maxValKPwT
  exact ComputableInPolyTime.binary_max'
    (computableInPolyTime_listMax.comp computableInPolyTime_kpwt_elems)
    (computableInPolyTime_listMax.comp computableInPolyTime_kpwt_targets)

/-- `K`-Partition with Targets (`KPwT`, Section 3.1.2): can `elems` (of length `k * m` with
positive entries) be partitioned into `m` groups of size `k` whose sums equal `targets[j]`? -/
@[expose] def KPwT (k : ℕ) : Set KPwTInstance :=
  { I | I.elems.length = k * I.targets.length ∧
    (∀ x ∈ I.elems, 0 < x) ∧
    (∀ b ∈ I.targets, 0 < b) ∧
    ∃ groups : List (List ℕ),
      groups.length = I.targets.length ∧
      (∀ g ∈ groups, g.length = k) ∧
      groups.flatten.Perm I.elems ∧
      ∀ j < I.targets.length, (groups.getD j []).sum = I.targets.getD j 0 }

private def kpwtVerifier (k : ℕ) (p : KPwTInstance × List (List ℕ)) : Bool :=
  let I := p.1
  let groups := p.2
  (I.elems.length == k * I.targets.length) &&
  (I.elems.all fun x => decide (0 < x)) &&
  (I.targets.all fun b => decide (0 < b)) &&
  (groups.length == I.targets.length) &&
  (groups.all fun g => g.length == k) &&
  checkPerm groups.flatten I.elems &&
  ((List.range I.targets.length).all fun j =>
    (groups.getD j []).sum == I.targets.getD j 0)

private theorem kpwtVerifier_eq_true_iff (k : ℕ) (I : KPwTInstance) (groups : List (List ℕ)) :
    kpwtVerifier k (I, groups) = true ↔
      I.elems.length = k * I.targets.length ∧
      (∀ x ∈ I.elems, 0 < x) ∧
      (∀ b ∈ I.targets, 0 < b) ∧
      groups.length = I.targets.length ∧
      (∀ g ∈ groups, g.length = k) ∧
      groups.flatten.Perm I.elems ∧
      ∀ j < I.targets.length, (groups.getD j []).sum = I.targets.getD j 0 := by
  unfold kpwtVerifier
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    checkPerm_eq_true_iff, List.mem_range]
  tauto

/-- `KPwT k` belongs to `NP encKPwT` (Section 3.1.2). -/
theorem KPwT_mem_NP (k : ℕ) : KPwT k ∈ NP encKPwT := by
  let encIn := encPair encKPwT (encList encNatList)
  refine mem_NP_of_check (Decoder.list (Decoder.list Decoder.nat)) (p := Polynomial.X)
    (check := kpwtVerifier k) ?_ ?_ ?_
  · unfold kpwtVerifier
    have h1 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => p.1.elems.length == k * p.1.targets.length)
        encIn encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => p.1.elems.all fun x => decide (0 < x))
        encIn encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h3 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => p.1.targets.all fun b => decide (0 < b))
        encIn encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    have h4 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => p.2.length == p.1.targets.length)
        encIn encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
    have h5 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => p.2.all fun g => g.length == k)
        encIn encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop)
        (ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const k))
    have h6 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) => checkPerm p.2.flatten p.1.elems)
        encIn encBool := by
      have hfl : ComputableInPolyTime
          (fun p : KPwTInstance × List (List ℕ) => p.2.flatten) encIn encNatList :=
        (ComputableInPolyTime.flatten encNat).comp
          (ComputableInPolyTime.snd encKPwT (encList encNatList))
      have hp : ComputableInPolyTime
          (fun p : KPwTInstance × List (List ℕ) => (p.2.flatten, p.1.elems))
          encIn (encPair (encList encNat) (encList encNat)) := by
        change ComputableInPolyTime _ _ (encPair encNatList encNatList)
        exact hfl.prod (computableInPolyTime_kpwt_elems.comp
          (ComputableInPolyTime.fst encKPwT (encList encNatList)))
      exact (computableInPolyTime_checkPerm encNat).comp hp
    have h7 : ComputableInPolyTime
        (fun p : KPwTInstance × List (List ℕ) =>
          (List.range p.1.targets.length).all fun j =>
            (p.2.getD j []).sum == p.1.targets.getD j 0) encIn encBool := by
      have hr : ComputableInPolyTime
          (fun p : KPwTInstance × List (List ℕ) => List.range p.1.targets.length)
          encIn (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.allWithInput hr ?_
      have hg : ComputableInPolyTime
          (fun q : (KPwTInstance × List (List ℕ)) × ℕ => q.1.2.getD q.2 [])
          (encPair encIn encUnary) encNatList :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
      have hsum : ComputableInPolyTime
          (fun q : (KPwTInstance × List (List ℕ)) × ℕ => (q.1.2.getD q.2 []).sum)
          (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.binary_sum.comp hg
      have htgt : ComputableInPolyTime
          (fun q : (KPwTInstance × List (List ℕ)) × ℕ => q.1.1.targets.getD q.2 0)
          (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      exact ComputableInPolyTime.beq hsum htgt
    have ha := ComputableInPolyTime.bool_and.comp (h1.prod h2)
    have hb := ComputableInPolyTime.bool_and.comp (ha.prod h3)
    have hc := ComputableInPolyTime.bool_and.comp (hb.prod h4)
    have hd := ComputableInPolyTime.bool_and.comp (hc.prod h5)
    have he := ComputableInPolyTime.bool_and.comp (hd.prod h6)
    exact ComputableInPolyTime.bool_and.comp (he.prod h7)
  · intro I groups hw
    obtain ⟨hl, hx, hb, hgl, hgk, hpm, hsum⟩ := (kpwtVerifier_eq_true_iff k I groups).mp hw
    exact ⟨hl, hx, hb, groups, hgl, hgk, hpm, hsum⟩
  · intro I ⟨hl, hx, hb, groups, hgl, hgk, hpm, hsum⟩
    refine ⟨groups, (kpwtVerifier_eq_true_iff k I groups).mpr ⟨hl, hx, hb, hgl, hgk, hpm, hsum⟩, ?_⟩
    simp only [Polynomial.eval_X]
    have h1 := length_encList_nested_le encNat groups
    have h2 : (encList encNat groups.flatten).length = (encList encNat I.elems).length :=
      length_encList_perm encNat hpm
    have h3 : groups.length ≤ (encList encNat I.targets).length := by
      rw [hgl]; exact length_le_length_encList encNat I.targets
    have h4 := length_encKPwT I
    change (encList (encList encNat) groups).length ≤ (encKPwT I).length
    have h4e := length_encNatList_eq I.elems
    have h4t := length_encNatList_eq I.targets
    omega

/-- Syntactic validity check for `NMTSK k` instances. -/
@[expose] def isValidNMTSK (k : ℕ) (I : NMTSKInstance) : Bool :=
  (I.sets.length == k) &&
  (I.sets.all fun X => (X.length == I.targets.length) && X.all fun x => decide (0 < x)) &&
  (I.targets.all fun b => decide (0 < b))

private theorem isValidNMTSK_eq_true_iff (k : ℕ) (I : NMTSKInstance) :
    isValidNMTSK k I = true ↔
      I.sets.length = k ∧
      (∀ X ∈ I.sets, X.length = I.targets.length ∧ ∀ x ∈ X, 0 < x) ∧
      (∀ b ∈ I.targets, 0 < b) := by
  unfold isValidNMTSK
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- Base-`M` pseudo-polynomial transformation from `NMTSK k` to `KPwT k` (Section 3.1.2,
Equations 5–8): for valid instances with `m ≥ 1`, sets `M = k * m * maxValNMTSK I`,
`σ = ∑_{i=1}^k M^i`, `s'(x) = s(x) + M^i` for `x ∈ X_i`, and `b'_j = b_j + σ`; invalid
instances map to a length-preserving NO-instance. -/
@[expose] def nmtskToKPwT (k : ℕ) (I : NMTSKInstance) : KPwTInstance :=
  if isValidNMTSK k I then
    if I.targets.length == 0 then ⟨[], []⟩
    else
      let M := k * I.targets.length * maxValNMTSK I
      let σ := ((List.range k).map fun i => M ^ (i + 1)).sum
      ⟨(List.range k).flatMap fun i => (I.sets.getD i []).map fun x => x + M ^ (i + 1),
       I.targets.map fun b => b + σ⟩
  else
    ⟨0 :: I.sets.flatten ++ List.replicate I.sets.length 0, 0 :: I.targets⟩

/-- Base-`M` digit uniqueness for sums
`a₀ + ∑_{i=0}^{k-1} c_i * M^(i+1) = b₀ + ∑_{i=0}^{k-1} M^(i+1)`. -/
private theorem baseM_digits_unique {M : ℕ} (hM : 2 ≤ M) :
    ∀ (k : ℕ) (a₀ b₀ : ℕ) (c : ℕ → ℕ),
      a₀ < M → b₀ < M → (∀ i < k, c i < M) →
      a₀ + ((List.range k).map fun i => c i * M ^ (i + 1)).sum =
        b₀ + ((List.range k).map fun i => M ^ (i + 1)).sum →
      a₀ = b₀ ∧ ∀ i < k, c i = 1 := by
  intro k
  induction k with
  | zero =>
    intro a₀ b₀ _ _ _ _ h
    simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h
    exact ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro a₀ b₀ c ha hb hc hsum
    have hshift : ∀ f : ℕ → ℕ,
        ((List.range (k + 1)).map fun i => f i * M ^ (i + 1)).sum =
          M * (f 0 + ((List.range k).map fun i => f (i + 1) * M ^ (i + 1)).sum) := by
      intro f
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, pow_one]
      have hstep : ((List.range k).map ((fun i => f i * M ^ (i + 1)) ∘ Nat.succ)).sum =
          M * ((List.range k).map fun i => f (i + 1) * M ^ (i + 1)).sum := by
        have hmul_sum : ∀ l : List ℕ, (l.map fun x => M * x).sum = M * l.sum := by
          intro l; induction l with | nil => simp | cons x xs ihx => simp [ihx]; ring
        rw [← hmul_sum, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ']
        ring
      rw [hstep]; ring
    have hL := hshift c
    have hR := hshift (fun _ => 1)
    simp only [Nat.one_mul] at hR
    rw [hL, hR] at hsum
    have hmod : a₀ = b₀ := by
      have h1 := congrArg (· % M) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    have hdiv : c 0 + ((List.range k).map fun i => c (i + 1) * M ^ (i + 1)).sum =
        1 + ((List.range k).map fun i => M ^ (i + 1)).sum := by
      have h1 : M * (c 0 + ((List.range k).map fun i => c (i + 1) * M ^ (i + 1)).sum) =
          M * (1 + ((List.range k).map fun i => M ^ (i + 1)).sum) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    obtain ⟨hc0, hcrest⟩ := ih (c 0) 1 (fun i => c (i + 1))
      (hc 0 (Nat.zero_lt_succ k)) (by omega)
      (fun i hi => hc (i + 1) (Nat.succ_lt_succ hi)) hdiv
    refine ⟨hmod, fun i hi => ?_⟩
    cases i with
    | zero => exact hc0
    | succ i => exact hcrest i (Nat.lt_of_succ_lt_succ hi)

/-- Flattening a mapped list equals `List.flatMap`. -/
private theorem flatten_map_eq_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

/-- Matrix-transpose permutation: flattening row-by-row permutes flattening column-by-column. -/
private theorem flatMap_range_comm {α : Type} (k m : ℕ) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun j => (List.range k).map fun i => f i j).Perm
      ((List.range k).flatMap fun i => (List.range m).map fun j => f i j) := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.map_nil]
    have hnil : ((List.range k).flatMap fun _ => ([] : List α)) = [] := by
      induction k with | zero => rfl | succ k ih =>
        rw [List.range_succ, List.flatMap_append, ih]; rfl
    rw [hnil]
  | succ m ihm =>
    conv_lhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hrhs : ((List.range k).flatMap fun i => (List.range (m + 1)).map fun j => f i j).Perm
        (((List.range k).flatMap fun i => (List.range m).map fun j => f i j) ++
          (List.range k).map fun i => f i m) := by
      have haux : ∀ l : List ℕ,
          (l.flatMap fun i => (List.range m).map (fun j => f i j) ++ [f i m]).Perm
            ((l.flatMap fun i => (List.range m).map fun j => f i j) ++ l.map fun i => f i m) := by
        intro l
        induction l with
        | nil => simp
        | cons a t iha =>
          simp only [List.flatMap_cons, List.map_cons]
          refine (List.Perm.append_left _ iha).trans ?_
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc]
          exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc])
      have hconv : ((List.range k).flatMap fun i => (List.range (m + 1)).map fun j => f i j) =
          (List.range k).flatMap fun i => (List.range m).map (fun j => f i j) ++ [f i m] := by
        congr 1; funext i
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [hconv]
      exact haux (List.range k)
    exact (ihm.append_right _).trans hrhs.symm

private theorem nmtskToKPwT_mem_iff {k : ℕ} (hk : 2 ≤ k) (I : NMTSKInstance) :
    I ∈ NMTSK k ↔ nmtskToKPwT k I ∈ KPwT k := by
  unfold nmtskToKPwT
  by_cases hval : isValidNMTSK k I = true
  · simp only [hval, ↓reduceIte]
    obtain ⟨hsets_len, hX_spec, hB_pos⟩ := (isValidNMTSK_eq_true_iff k I).mp hval
    by_cases hm0 : I.targets.length = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte]
      have htg_nil : I.targets = [] := List.eq_nil_of_length_eq_zero hm0
      constructor
      · intro _
        exact ⟨rfl, fun _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h List.not_mem_nil, [], rfl,
          fun _ h => absurd h List.not_mem_nil, List.Perm.refl _,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · intro _
        refine ⟨hsets_len, hX_spec, hB_pos, List.replicate k [], List.length_replicate,
          fun i hi => ?_, fun _ hj => by omega⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
          List.getElem_replicate, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < I.sets.length)]
        have hlen0 : I.sets[i].length = 0 := by
          have := (hX_spec I.sets[i] (List.getElem_mem _)).1; omega
        simp only [Option.getD_some, List.eq_nil_of_length_eq_zero hlen0]
        exact List.Perm.refl _
    · have hm0b : (I.targets.length == 0) = false := beq_eq_false_iff_ne.mpr hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
      set m := I.targets.length
      set M' := maxValNMTSK I
      set M := k * m * M'
      set σ := ((List.range k).map fun i => M ^ (i + 1)).sum
      have hm_pos : 1 ≤ m := by omega
      have hM'_pos : 1 ≤ M' := by
        have hne : I.targets ≠ [] := fun h => hm0 (by simp [m, h])
        have hmem := listMax_mem_of_ne_nil hne
        have hpos := hB_pos _ hmem
        have hle : listMax I.targets ≤ M' := le_max_right _ _
        omega
      have hM_ge : 2 ≤ M := by
        have : 2 * 1 * 1 ≤ k * m * M' :=
          Nat.mul_le_mul (Nat.mul_le_mul hk hm_pos) hM'_pos
        dsimp only [M]; omega
      have hX_le_M' : ∀ i < k, ∀ x ∈ I.sets.getD i [], x ≤ M' := by
        intro i hi x hx
        have hmem : I.sets.getD i [] ∈ I.sets := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < I.sets.length)]
          exact List.getElem_mem _
        have h1 : x ≤ listMax (I.sets.getD i []) := le_listMax_of_mem hx
        have h2 : listMax (I.sets.getD i []) ≤ listMax (I.sets.map listMax) :=
          le_listMax_of_mem (List.mem_map_of_mem hmem)
        exact (h1.trans h2).trans (le_max_left _ _)
      have hB_le_M' : ∀ b ∈ I.targets, b ≤ M' := fun b hb =>
        (le_listMax_of_mem hb).trans (le_max_right _ _)
      have hX_len : ∀ i < k, (I.sets.getD i []).length = m := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < I.sets.length)]
        exact (hX_spec _ (List.getElem_mem _)).1
      have hX_pos : ∀ i < k, ∀ x ∈ I.sets.getD i [], 0 < x := by
        intro i hi x hx
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < I.sets.length)] at hx
        exact (hX_spec _ (List.getElem_mem _)).2 x hx
      have helems_len : ((List.range k).flatMap fun i =>
          (I.sets.getD i []).map fun x => x + M ^ (i + 1)).length = k * m := by
        rw [List.length_flatMap]
        have hmap : ((List.range k).map fun i =>
            ((I.sets.getD i []).map fun x => x + M ^ (i + 1)).length) = List.replicate k m := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            have hik : i < k := by simpa using hi
            simp only [List.getElem_map, List.getElem_range, List.length_map,
              List.getElem_replicate]
            exact hX_len i hik
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have helems_pos : ∀ y ∈ (List.range k).flatMap (fun i =>
          (I.sets.getD i []).map fun x => x + M ^ (i + 1)), 0 < y := by
        intro y hy
        obtain ⟨i, hi, hyi⟩ := List.mem_flatMap.mp hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hyi
        have := hX_pos i (List.mem_range.mp hi) x hx; omega
      have htargets_pos : ∀ b ∈ I.targets.map (fun b => b + σ), 0 < b := by
        intro b hb
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        have := hB_pos b₀ hb₀; omega
      constructor
      · rintro ⟨_, _, _, rows, hrl, hperm, hcol⟩
        refine ⟨by simpa only [List.length_map] using helems_len, helems_pos, htargets_pos, ?_⟩
        let groups : List (List ℕ) := (List.range m).map fun j =>
          (List.range k).map fun i => (rows.getD i []).getD j 0 + M ^ (i + 1)
        refine ⟨groups, by simp [groups, m], ?_, ?_, ?_⟩
        · intro g hg
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
          simp
        · have hfl : groups.flatten =
              (List.range m).flatMap fun j =>
                (List.range k).map fun i => (rows.getD i []).getD j 0 + M ^ (i + 1) :=
            flatten_map_eq_flatMap _ _
          rw [hfl]
          refine (flatMap_range_comm k m fun i j =>
            (rows.getD i []).getD j 0 + M ^ (i + 1)).trans ?_
          have hflat_perm : ∀ l : List ℕ, (∀ i ∈ l, i < k) →
              (l.flatMap fun i => (List.range m).map fun j =>
                (rows.getD i []).getD j 0 + M ^ (i + 1)).Perm
              (l.flatMap fun i => (I.sets.getD i []).map fun x => x + M ^ (i + 1)) := by
            intro l hl
            induction l with
            | nil => simp
            | cons i is ihl =>
              simp only [List.flatMap_cons]
              have hik : i < k := hl i List.mem_cons_self
              have hrow_eq : (List.range m).map (fun j => (rows.getD i []).getD j 0) =
                  rows.getD i [] := by
                have hlenr : (rows.getD i []).length = m :=
                  (hperm i hik).length_eq.trans (hX_len i hik)
                apply List.ext_getElem
                · rw [List.length_map, List.length_range, hlenr]
                · intro j hj _
                  have hjm : j < m := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have hrow_map :
                  ((List.range m).map fun j => (rows.getD i []).getD j 0 + M ^ (i + 1)) =
                  (rows.getD i []).map (· + M ^ (i + 1)) := by
                conv_rhs => rw [← hrow_eq, List.map_map]
                rfl
              rw [hrow_map]
              exact ((hperm i hik).map _).append (ihl fun x hx => hl x (List.mem_cons_of_mem i hx))
          exact hflat_perm (List.range k) fun _ hi => List.mem_range.mp hi
        · intro j hj
          have hjm : j < m := by simpa [m] using hj
          simp only [groups]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjm]),
            List.getElem_map, List.getElem_range]
          simp only [Option.getD_some]
          have hadd_sum : ∀ l : List ℕ, ∀ f g : ℕ → ℕ,
              (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g
            induction l with | nil => simp | cons a t iha => simp [iha]; omega
          rw [hadd_sum, hcol j hjm]
          have htg_map : (I.targets.map fun b => b + σ).getD j 0 = I.targets[j] + σ := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_map]; exact hjm), List.getElem_map]
            rfl
          have htg0 : I.targets.getD j 0 = I.targets[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
          rw [htg_map, htg0]
      · rintro ⟨_, _, _, groups, hgl, hgk, hpm, hgsum⟩
        refine ⟨hsets_len, hX_spec, hB_pos, ?_⟩
        by_cases hm1 : m = 1
        · -- `m = 1`: single group `g₀` is a permutation of all `k` elements.
          have hsets_single : ∀ i < k, I.sets.getD i [] = [(I.sets.getD i []).getD 0 0] := by
            intro i hi
            have hl1 : (I.sets.getD i []).length = 1 := by rw [hX_len i hi, hm1]
            obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl1
            rw [hx]; rfl
          have hsum_all : (((List.range k).flatMap fun i =>
              (I.sets.getD i []).map fun x => x + M ^ (i + 1)).sum) =
              ((List.range k).map fun i => (I.sets.getD i []).getD 0 0).sum + σ := by
            have hadd_sum : ∀ l : List ℕ, ∀ f g : ℕ → ℕ,
                (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
              intro l f g
              induction l with | nil => simp | cons a t iha => simp [iha]; omega
            have hfl_eq : ((List.range k).flatMap fun i =>
                (I.sets.getD i []).map fun x => x + M ^ (i + 1)) =
                (List.range k).map fun i => (I.sets.getD i []).getD 0 0 + M ^ (i + 1) := by
              have haux : ∀ l : List ℕ, (∀ i ∈ l, i < k) →
                  (l.flatMap fun i => (I.sets.getD i []).map fun x => x + M ^ (i + 1)) =
                  l.map fun i => (I.sets.getD i []).getD 0 0 + M ^ (i + 1) := by
                intro l hl
                induction l with
                | nil => rfl
                | cons i is ihl =>
                  simp only [List.flatMap_cons, List.map_cons]
                  rw [hsets_single i (hl i List.mem_cons_self), List.map_singleton,
                    List.singleton_append, ihl fun x hx => hl x (List.mem_cons_of_mem i hx)]
                  rfl
              exact haux (List.range k) fun _ hi => List.mem_range.mp hi
            rw [hfl_eq, hadd_sum]
          have hgl1 : groups.length = 1 := by simpa [m, hm1] using hgl
          obtain ⟨g0, hg0⟩ := List.length_eq_one_iff.mp hgl1
          have hg0_perm : g0.Perm ((List.range k).flatMap fun i =>
              (I.sets.getD i []).map fun x => x + M ^ (i + 1)) := by
            simpa [hg0] using hpm
          have hg0_sum := hgsum 0 (by simp [m, hm1])
          rw [hg0, List.getD_cons_zero] at hg0_sum
          rw [hg0_perm.sum_eq, hsum_all] at hg0_sum
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [m, hm1]),
            List.getElem_map] at hg0_sum
          simp only [Option.getD_some] at hg0_sum
          refine ⟨I.sets, hsets_len, fun _ _ => List.Perm.refl _, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < I.targets.length)]
          simp only [Option.getD_some]
          omega
        · -- `m ≥ 2`: `k * M' < M` and `k < M`, so base-`M` digits are completely carry-free.
          have hm2 : 2 ≤ m := by omega
          have hkM'_lt : k * M' < M := by
            have : k * M' * 2 ≤ k * M' * m := Nat.mul_le_mul_left (k * M') hm2
            have hpos : 0 < k * M' := Nat.mul_pos (by omega) hM'_pos
            have hMeq : M = k * M' * m := by dsimp only [M]; ring
            omega
          have hk_lt_M : k < M := by
            have : k ≤ k * M' := Nat.le_mul_of_pos_right k hM'_pos
            omega
          have hM'_lt : M' < M := by
            have : M' ≤ k * M' := Nat.le_mul_of_pos_left M' (by omega)
            omega
          have hlog_val : ∀ i < k, ∀ x, 0 < x → x ≤ M' →
              Nat.log M (x + M ^ (i + 1)) = i + 1 ∧ (x + M ^ (i + 1)) % M = x := by
            intro i _ x hx0 hxM'
            have hxM : x < M := lt_of_le_of_lt hxM' hM'_lt
            have hpow_pos : 1 ≤ M ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
            have hlo : M ^ (i + 1) ≤ x + M ^ (i + 1) := by omega
            have hhi : x + M ^ (i + 1) < M ^ (i + 2) := by
              have h1 : x < M ^ (i + 1) := lt_of_lt_of_le hxM (Nat.le_self_pow (by omega) M)
              have h2 : 2 * M ^ (i + 1) ≤ M * M ^ (i + 1) := Nat.mul_le_mul_right _ hM_ge
              conv_rhs => rw [pow_succ']
              omega
            refine ⟨le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi))
              (Nat.le_log_of_pow_le hM_ge hlo), ?_⟩
            rw [pow_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxM]
          have hgl' : groups.length = m := by simpa [m] using hgl
          have hmem_elem : ∀ v ∈ groups.flatten,
              ∃ i < k, ∃ x, 0 < x ∧ x ≤ M' ∧ v = x + M ^ (i + 1) := by
            intro v hv
            obtain ⟨i, hi, hvi⟩ := List.mem_flatMap.mp (hpm.mem_iff.mp hv)
            have hik : i < k := List.mem_range.mp hi
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvi
            exact ⟨i, hik, x, hX_pos i hik x hx, hX_le_M' i hik x hx, rfl⟩
          have hgroup_decomp : ∀ j < m,
              (groups.getD j []).sum =
                ((groups.getD j []).map (· % M)).sum +
                ((List.range k).map fun i =>
                  ((groups.getD j []).countP fun v => Nat.log M v == i + 1) * M ^ (i + 1)).sum ∧
              ((groups.getD j []).map (· % M)).sum < M ∧
              ∀ i < k, ((groups.getD j []).countP fun v => Nat.log M v == i + 1) < M := by
            intro j hj
            have hgj_mem : groups.getD j [] ∈ groups := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : j < groups.length)]
              exact List.getElem_mem _
            have hgj_len : (groups.getD j []).length = k := hgk _ hgj_mem
            have hgj_sub : ∀ v ∈ groups.getD j [],
                ∃ i < k, ∃ x, 0 < x ∧ x ≤ M' ∧ v = x + M ^ (i + 1) := fun v hv =>
              hmem_elem v (List.mem_flatten.mpr ⟨groups.getD j [], hgj_mem, hv⟩)
            have hmod_le : ∀ v ∈ groups.getD j [], v % M ≤ M' := by
              intro v hv
              obtain ⟨i, hik, x, hx0, hxM', rfl⟩ := hgj_sub v hv
              rw [(hlog_val i hik x hx0 hxM').2]
              exact hxM'
            have hmod_sum_lt : ((groups.getD j []).map (· % M)).sum < M := by
              have hle : ((groups.getD j []).map (· % M)).sum ≤ (groups.getD j []).length * M' := by
                have haux : ∀ l : List ℕ, (∀ v ∈ l, v % M ≤ M') →
                    (l.map (· % M)).sum ≤ l.length * M' := by
                  intro l hl
                  induction l with
                  | nil => simp
                  | cons a t ihl =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
                      Nat.one_mul]
                    have h1 := hl a List.mem_cons_self
                    have h2 := ihl fun x hx => hl x (List.mem_cons_of_mem a hx)
                    omega
                exact haux _ hmod_le
              rw [hgj_len] at hle
              omega
            have hcnt_lt : ∀ i < k, ((groups.getD j []).countP fun v => Nat.log M v == i + 1) < M :=
              fun i _ => lt_of_le_of_lt ((List.countP_le_length).trans_eq hgj_len) hk_lt_M
            have hdecomp : ∀ l : List ℕ,
                (∀ v ∈ l, ∃ i < k, ∃ x, 0 < x ∧ x ≤ M' ∧ v = x + M ^ (i + 1)) →
                l.sum = (l.map (· % M)).sum +
                  ((List.range k).map fun i =>
                    (l.countP fun v => Nat.log M v == i + 1) * M ^ (i + 1)).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons v vs ihv =>
                obtain ⟨i₀, hi₀k, x, hx0, hxM', rfl⟩ := hl v List.mem_cons_self
                obtain ⟨hlog, hmod⟩ := hlog_val i₀ hi₀k x hx0 hxM'
                have hvs := ihv fun u hu => hl u (List.mem_cons_of_mem _ hu)
                simp only [List.sum_cons, List.map_cons, hmod]
                have hstep : ((List.range k).map fun i =>
                    (((x + M ^ (i₀ + 1)) :: vs).countP fun w => Nat.log M w == i + 1) *
                      M ^ (i + 1)).sum =
                    M ^ (i₀ + 1) + ((List.range k).map fun i =>
                      (vs.countP fun w => Nat.log M w == i + 1) * M ^ (i + 1)).sum := by
                  have hsplit : ∀ rs : List ℕ, rs.Nodup → i₀ ∈ rs →
                      (rs.map fun i =>
                        (((x + M ^ (i₀ + 1)) :: vs).countP fun w => Nat.log M w == i + 1) *
                          M ^ (i + 1)).sum =
                      M ^ (i₀ + 1) + (rs.map fun i =>
                        (vs.countP fun w => Nat.log M w == i + 1) * M ^ (i + 1)).sum := by
                    intro rs hnd hmem
                    induction rs with
                    | nil => simp at hmem
                    | cons r rs ihrs =>
                      rw [List.nodup_cons] at hnd
                      simp only [List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hmem with rfl | hmem'
                      · have hhead :
                            (((x + M ^ (i₀ + 1)) :: vs).countP fun w => Nat.log M w == i₀ + 1) *
                              M ^ (i₀ + 1) =
                            (vs.countP fun w => Nat.log M w == i₀ + 1) * M ^ (i₀ + 1) +
                              M ^ (i₀ + 1) := by
                          simp [hlog, Nat.add_mul]
                        have hrest : (rs.map fun i =>
                            (((x + M ^ (i₀ + 1)) :: vs).countP fun w => Nat.log M w == i + 1) *
                              M ^ (i + 1)) =
                            rs.map fun i =>
                              (vs.countP fun w => Nat.log M w == i + 1) * M ^ (i + 1) := by
                          apply List.map_congr_left
                          intro i hi
                          have hne : i₀ + 1 ≠ i + 1 := fun h =>
                            hnd.1 ((Nat.add_right_cancel h) ▸ hi)
                          simp [hlog, beq_eq_false_iff_ne.mpr hne]
                        rw [hhead, hrest]; omega
                      · have hne : i₀ + 1 ≠ r + 1 := fun h =>
                          hnd.1 ((Nat.add_right_cancel h) ▸ hmem')
                        have hhead :
                            (((x + M ^ (i₀ + 1)) :: vs).countP fun w => Nat.log M w == r + 1) =
                            (vs.countP fun w => Nat.log M w == r + 1) := by
                          simp [hlog, beq_eq_false_iff_ne.mpr hne]
                        rw [hhead, ihrs hnd.2 hmem']; omega
                  exact hsplit (List.range k) List.nodup_range (List.mem_range.mpr hi₀k)
                rw [hstep, hvs]; omega
            exact ⟨hdecomp _ hgj_sub, hmod_sum_lt, hcnt_lt⟩
          have hgroup_exact : ∀ j < m,
              ((groups.getD j []).map (· % M)).sum = I.targets.getD j 0 ∧
              ∀ i < k, ((groups.getD j []).countP fun v => Nat.log M v == i + 1) = 1 := by
            intro j hj
            obtain ⟨hdec, hmlt, hclt⟩ := hgroup_decomp j hj
            have hsj := hgsum j (by simpa [m] using hj)
            rw [hdec] at hsj
            have htg_map : (I.targets.map fun b => b + σ).getD j 0 = I.targets[j] + σ := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hj), List.getElem_map]
              rfl
            change _ = (I.targets.map fun b => b + σ).getD j 0 at hsj
            rw [htg_map] at hsj
            have htg : I.targets.getD j 0 = I.targets[j] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
            have hbj_lt : I.targets[j] < M :=
              lt_of_le_of_lt (hB_le_M' _ (List.getElem_mem hj)) hM'_lt
            rw [htg]
            exact baseM_digits_unique hM_ge k _ _ _ hmlt hbj_lt hclt hsj
          let pick : ℕ → ℕ → ℕ := fun i j =>
            ((groups.getD j []).filter fun v => Nat.log M v == i + 1).headD 0
          have hpick_spec : ∀ i < k, ∀ j < m,
              ((groups.getD j []).filter fun v => Nat.log M v == i + 1) = [pick i j] ∧
              pick i j % M = pick i j - M ^ (i + 1) ∧
              pick i j = (pick i j - M ^ (i + 1)) + M ^ (i + 1) := by
            intro i hi j hj
            have hlen1 : ((groups.getD j []).filter fun v => Nat.log M v == i + 1).length = 1 := by
              rw [← List.countP_eq_length_filter]
              exact (hgroup_exact j hj).2 i hi
            obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen1
            have hpeq : pick i j = v := by simp only [pick, hv, List.headD_cons]
            rw [hpeq]
            have hv_mem : v ∈ groups.getD j [] := by
              have h1 : v ∈ (groups.getD j []).filter fun w => Nat.log M w == i + 1 := by
                rw [hv]; exact List.mem_singleton_self v
              exact (List.mem_filter.mp h1).1
            have hv_log : Nat.log M v = i + 1 := by
              have h1 : v ∈ (groups.getD j []).filter fun w => Nat.log M w == i + 1 := by
                rw [hv]; exact List.mem_singleton_self v
              exact beq_iff_eq.mp (List.mem_filter.mp h1).2
            have hgj_mem : groups.getD j [] ∈ groups := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : j < groups.length)]
              exact List.getElem_mem _
            obtain ⟨i', hi'k, x, hx0, hxM', rfl⟩ :=
              hmem_elem v (List.mem_flatten.mpr ⟨groups.getD j [], hgj_mem, hv_mem⟩)
            obtain ⟨hli', hmi'⟩ := hlog_val i' hi'k x hx0 hxM'
            have hi_eq : i' = i := by omega
            subst hi_eq
            exact ⟨hv, by rw [hmi', Nat.add_sub_cancel], by omega⟩
          let rows : List (List ℕ) := (List.range k).map fun i =>
            (List.range m).map fun j => pick i j - M ^ (i + 1)
          refine ⟨rows, by simp [rows], ?_, ?_⟩
          · intro i hi
            have hrow_i : rows.getD i [] = (List.range m).map fun j => pick i j - M ^ (i + 1) := by
              simp only [rows]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
                List.getElem_map, List.getElem_range]
              rfl
            rw [hrow_i]
            have hfilt_perm := hpm.filter (fun v => Nat.log M v == i + 1)
            have hlhs : groups.flatten.filter (fun v => Nat.log M v == i + 1) =
                (List.range m).map fun j => pick i j := by
              have hfl_filt : ∀ gs : List (List ℕ),
                  gs.flatten.filter (fun v => Nat.log M v == i + 1) =
                  (gs.map fun g => g.filter fun v => Nat.log M v == i + 1).flatten := by
                intro gs
                induction gs with
                | nil => rfl
                | cons g gs ihg =>
                  rw [List.flatten_cons, List.filter_append, List.map_cons, List.flatten_cons, ihg]
              rw [hfl_filt]
              have hgs_eq : groups = (List.range m).map fun j => groups.getD j [] := by
                apply List.ext_getElem
                · simp [hgl, m]
                · intro j hj _
                  have hjm : j < m := by simpa [hgl, m] using hj
                  simp only [List.getElem_map, List.getElem_range]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              conv_lhs => rw [hgs_eq, List.map_map]
              have hmap_sing : ((List.range m).map
                  ((fun g => g.filter fun v => Nat.log M v == i + 1) ∘
                    fun j => groups.getD j [])) =
                  (List.range m).map fun j => [pick i j] := by
                apply List.map_congr_left
                intro j hj
                exact (hpick_spec i hi j (List.mem_range.mp hj)).1
              rw [hmap_sing]
              have hfl_sing : ∀ (l : List ℕ) (f : ℕ → ℕ),
                  (l.map fun j => [f j]).flatten = l.map f := by
                intro l f; induction l with | nil => rfl | cons a t iht => simp [iht]
              exact hfl_sing _ _
            have hrhs : (((List.range k).flatMap fun i' =>
                (I.sets.getD i' []).map fun x => x + M ^ (i' + 1)).filter
                  fun v => Nat.log M v == i + 1) =
                (I.sets.getD i []).map fun x => x + M ^ (i + 1) := by
              have haux : ∀ rs : List ℕ, rs.Nodup → (∀ r ∈ rs, r < k) → i ∈ rs →
                  ((rs.flatMap fun i' =>
                    (I.sets.getD i' []).map fun x => x + M ^ (i' + 1)).filter
                      fun v => Nat.log M v == i + 1) =
                  (I.sets.getD i []).map fun x => x + M ^ (i + 1) := by
                intro rs hnd hlt hmem
                induction rs with
                | nil => simp at hmem
                | cons r rs ihr =>
                  rw [List.nodup_cons] at hnd
                  rw [List.flatMap_cons, List.filter_append]
                  have hrk : r < k := hlt r List.mem_cons_self
                  rcases List.mem_cons.mp hmem with rfl | hmem'
                  · have hkeep : ((I.sets.getD i []).map fun x => x + M ^ (i + 1)).filter
                        (fun v => Nat.log M v == i + 1) =
                        (I.sets.getD i []).map fun x => x + M ^ (i + 1) := by
                      apply List.filter_eq_self.mpr
                      intro v hv
                      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
                      rw [(hlog_val i hrk x (hX_pos i hrk x hx) (hX_le_M' i hrk x hx)).1,
                        beq_self_eq_true]
                    have hdrop : ((rs.flatMap fun i' =>
                        (I.sets.getD i' []).map fun x => x + M ^ (i' + 1)).filter
                          fun v => Nat.log M v == i + 1) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro v hv
                      obtain ⟨i', hi', hvi'⟩ := List.mem_flatMap.mp hv
                      have hi'k : i' < k := hlt i' (List.mem_cons_of_mem i hi')
                      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvi'
                      rw [(hlog_val i' hi'k x (hX_pos i' hi'k x hx) (hX_le_M' i' hi'k x hx)).1]
                      have hne : i' + 1 ≠ i + 1 := fun h => hnd.1 ((Nat.add_right_cancel h) ▸ hi')
                      simp [beq_eq_false_iff_ne.mpr hne]
                    rw [hkeep, hdrop, List.append_nil]
                  · have hdrop1 : ((I.sets.getD r []).map fun x => x + M ^ (r + 1)).filter
                        (fun v => Nat.log M v == i + 1) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro v hv
                      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
                      rw [(hlog_val r hrk x (hX_pos r hrk x hx) (hX_le_M' r hrk x hx)).1]
                      have hne : r + 1 ≠ i + 1 := fun h => hnd.1 ((Nat.add_right_cancel h) ▸ hmem')
                      simp [beq_eq_false_iff_ne.mpr hne]
                    rw [hdrop1, List.nil_append]
                    exact ihr hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem r hx)) hmem'
              exact haux (List.range k) List.nodup_range (fun _ hr => List.mem_range.mp hr)
                (List.mem_range.mpr hi)
            rw [hlhs, hrhs] at hfilt_perm
            have hsub := hfilt_perm.map (· - M ^ (i + 1))
            rw [List.map_map, List.map_map] at hsub
            have hrhs_id : ((I.sets.getD i []).map ((· - M ^ (i + 1)) ∘ (· + M ^ (i + 1)))) =
                I.sets.getD i [] := by
              have hcomp : ((· - M ^ (i + 1)) ∘ (· + M ^ (i + 1))) = id := by
                funext x; simp
              rw [hcomp, List.map_id]
            rw [hrhs_id] at hsub
            exact hsub
          · intro j hj
            have hjm : j < m := hj
            have hcol_eq : ((List.range k).map fun i => (rows.getD i []).getD j 0) =
                (List.range k).map fun i => pick i j % M := by
              apply List.map_congr_left
              intro i hi
              have hik : i < k := List.mem_range.mp hi
              have hrow_i :
                  rows.getD i [] = (List.range m).map fun t => pick i t - M ^ (i + 1) := by
                simp only [rows]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hik]),
                  List.getElem_map, List.getElem_range]
                rfl
              rw [hrow_i, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hjm]), List.getElem_map, List.getElem_range]
              simp only [Option.getD_some]
              exact (hpick_spec i hik j hjm).2.1.symm
            rw [hcol_eq]
            have hgj_perm : ((List.range k).map fun i => pick i j).Perm (groups.getD j []) := by
              have hgj_mem : groups.getD j [] ∈ groups := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : j < groups.length)]
                exact List.getElem_mem _
              have hpart : ∀ (l : List ℕ), (∀ v ∈ l, Nat.log M v - 1 < k ∧ 1 ≤ Nat.log M v) →
                  ((List.range k).flatMap fun i =>
                    l.filter fun v => Nat.log M v == i + 1).Perm l := by
                intro l hl
                rw [List.perm_iff_count]
                intro v
                rw [count_flatMap_eq_sum]
                by_cases hvm : v ∈ l
                · obtain ⟨hltv, hposv⟩ := hl v hvm
                  rw [sum_ite_eq_single (a := Nat.log M v - 1) List.nodup_range]
                  · simp only [List.mem_range.mpr hltv, ↓reduceIte]
                    rw [List.count_filter]
                    have heq : (Nat.log M v == Nat.log M v - 1 + 1) = true := by
                      rw [beq_iff_eq]; omega
                    simp [heq]
                  · intro i _ hne
                    rw [List.count_eq_zero]
                    intro hm
                    have heq := beq_iff_eq.mp (List.mem_filter.mp hm).2
                    omega
                · rw [List.count_eq_zero.mpr hvm]
                  have hzeros : ((List.range k).map fun i =>
                      (l.filter fun w => Nat.log M w == i + 1).count v) = List.replicate k 0 := by
                    apply List.ext_getElem
                    · simp
                    · intro i hi _
                      simp only [List.getElem_map, List.getElem_replicate]
                      rw [List.count_eq_zero]
                      intro hm
                      exact hvm (List.mem_filter.mp hm).1
                  rw [hzeros, List.sum_replicate, smul_eq_mul, Nat.mul_zero]
              have hlogs : ∀ v ∈ groups.getD j [], Nat.log M v - 1 < k ∧ 1 ≤ Nat.log M v := by
                intro v hv
                obtain ⟨i, hik, x, hx0, hxM', rfl⟩ :=
                  hmem_elem v (List.mem_flatten.mpr ⟨groups.getD j [], hgj_mem, hv⟩)
                rw [(hlog_val i hik x hx0 hxM').1]; omega
              have hp := hpart (groups.getD j []) hlogs
              have hfl_eq : ((List.range k).flatMap fun i =>
                  (groups.getD j []).filter fun v => Nat.log M v == i + 1) =
                  (List.range k).map fun i => pick i j := by
                have haux : ∀ rs : List ℕ, (∀ i ∈ rs, i < k) →
                    (rs.flatMap fun i =>
                      (groups.getD j []).filter fun v => Nat.log M v == i + 1) =
                    rs.map fun i => pick i j := by
                  intro rs hrs
                  induction rs with
                  | nil => rfl
                  | cons i is ihi =>
                    simp only [List.flatMap_cons, List.map_cons]
                    rw [(hpick_spec i (hrs i List.mem_cons_self) j hjm).1,
                      List.singleton_append, ihi fun x hx => hrs x (List.mem_cons_of_mem i hx)]
                exact haux (List.range k) fun _ hi => List.mem_range.mp hi
              rwa [hfl_eq] at hp
            have hmap_perm := hgj_perm.map (· % M)
            rw [List.map_map] at hmap_perm
            dsimp only [Function.comp_def] at hmap_perm
            rw [hmap_perm.sum_eq]
            exact (hgroup_exact j hjm).1
  · have hvf : isValidNMTSK k I = false := Bool.eq_false_iff.mpr hval
    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact absurd ((isValidNMTSK_eq_true_iff k I).mpr ⟨h.1, h.2.1, h.2.2.1⟩) hval
    · intro h
      have h0 := h.2.2.1 0 List.mem_cons_self
      omega

private theorem computableInPolyTime_nmtskToKPwT (k : ℕ) :
    ComputableInPolyTime (nmtskToKPwT k) encNMTSK encKPwT := by
  unfold nmtskToKPwT
  have hval : ComputableInPolyTime (isValidNMTSK k) encNMTSK encBool := by
    unfold isValidNMTSK
    have h1 : ComputableInPolyTime (fun I : NMTSKInstance => I.sets.length == k) encNMTSK encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const k)
    have h2 : ComputableInPolyTime
        (fun I : NMTSKInstance =>
          I.sets.all fun X => (X.length == I.targets.length) && X.all fun x => decide (0 < x))
        encNMTSK encBool := by
      refine ComputableInPolyTime.allWithInput computableInPolyTime_nmtsk_sets ?_
      have hl : ComputableInPolyTime
          (fun q : NMTSKInstance × List ℕ => q.2.length == q.1.targets.length)
          (encPair encNMTSK encNatList) encBool :=
        ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
      have hp : ComputableInPolyTime
          (fun q : NMTSKInstance × List ℕ => q.2.all fun x => decide (0 < x))
          (encPair encNMTSK encNatList) encBool :=
        ComputableInPolyTime.allWithInput (by fun_prop)
          (ComputableInPolyTime.binary_pos.comp (by fun_prop))
      exact ComputableInPolyTime.bool_and.comp (hl.prod hp)
    have h3 : ComputableInPolyTime
        (fun I : NMTSKInstance => I.targets.all fun b => decide (0 < b)) encNMTSK encBool :=
      ComputableInPolyTime.allWithInput computableInPolyTime_nmtsk_targets
        (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  have hinvalid : ComputableInPolyTime
      (fun I : NMTSKInstance =>
        (⟨0 :: I.sets.flatten ++ List.replicate I.sets.length 0, 0 :: I.targets⟩ : KPwTInstance))
      encNMTSK encKPwT := by
    have hfl : ComputableInPolyTime (fun I : NMTSKInstance => I.sets.flatten) encNMTSK encNatList :=
      (ComputableInPolyTime.flatten encNat).comp computableInPolyTime_nmtsk_sets
    have hc0 : ComputableInPolyTime (fun I : NMTSKInstance => 0 :: I.sets.flatten)
        encNMTSK encNatList :=
      (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hfl)
    have hrep : ComputableInPolyTime (fun I : NMTSKInstance => List.replicate I.sets.length 0)
        encNMTSK encNatList :=
      ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0)
    have he : ComputableInPolyTime
        (fun I : NMTSKInstance => 0 :: I.sets.flatten ++ List.replicate I.sets.length 0)
        encNMTSK encNatList :=
      (ComputableInPolyTime.listAppend encNat).comp (hc0.prod hrep)
    have ht : ComputableInPolyTime (fun I : NMTSKInstance => 0 :: I.targets)
        encNMTSK encNatList :=
      (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.const 0).prod computableInPolyTime_nmtsk_targets)
    exact computableInPolyTime_kpwt_mk.comp (he.prod ht)
  refine ComputableInPolyTime.ite' hval ?_ hinvalid
  have hm0 : ComputableInPolyTime (fun I : NMTSKInstance => I.targets.length == 0)
      encNMTSK encBool :=
    ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const 0)
  refine ComputableInPolyTime.ite' hm0 (ComputableInPolyTime.const (⟨[], []⟩ : KPwTInstance)) ?_
  have hm_bin : ComputableInPolyTime (fun I : NMTSKInstance => I.targets.length) encNMTSK encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hM : ComputableInPolyTime
      (fun I : NMTSKInstance => k * I.targets.length * maxValNMTSK I) encNMTSK encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const k).prod hm_bin)).prod
        computableInPolyTime_maxValNMTSK)
  have hpow : ComputableInPolyTime
      (fun q : NMTSKInstance × ℕ => (k * q.1.targets.length * maxValNMTSK q.1) ^ (q.2 + 1))
      (encPair encNMTSK encUnary) encNat :=
    ComputableInPolyTime.binary_pow' (hM.comp (ComputableInPolyTime.fst encNMTSK encUnary))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encNMTSK encUnary)
        (ComputableInPolyTime.const 1))
  have hσ : ComputableInPolyTime
      (fun I : NMTSKInstance =>
        ((List.range k).map fun i => (k * I.targets.length * maxValNMTSK I) ^ (i + 1)).sum)
      encNMTSK encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range k)) hpow)
  have helems : ComputableInPolyTime
      (fun I : NMTSKInstance =>
        (List.range k).flatMap fun i =>
          (I.sets.getD i []).map fun x => x + (k * I.targets.length * maxValNMTSK I) ^ (i + 1))
      encNMTSK encNatList := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range k)) ?_
    have hget : ComputableInPolyTime (fun q : NMTSKInstance × ℕ => q.1.sets.getD q.2 [])
        (encPair encNMTSK encUnary) encNatList :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    refine ComputableInPolyTime.mapWithInput hget ?_
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.snd (encPair encNMTSK encUnary) encNat)
      (hpow.comp (ComputableInPolyTime.fst (encPair encNMTSK encUnary) encNat))
  have htargets : ComputableInPolyTime
      (fun I : NMTSKInstance =>
        I.targets.map fun b =>
          b + ((List.range k).map fun i => (k * I.targets.length * maxValNMTSK I) ^ (i + 1)).sum)
      encNMTSK encNatList :=
    ComputableInPolyTime.mapWithInput computableInPolyTime_nmtsk_targets
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.snd encNMTSK encNat)
        (hσ.comp (ComputableInPolyTime.fst encNMTSK encNat)))
  exact computableInPolyTime_kpwt_mk.comp (helems.prod htargets)

/-- **Section 3.1.2**: `KPwT k` is Strongly NP-Complete for every `k ≥ 2`. -/
theorem KPwT_stronglyNPComplete {k : ℕ} (hk : 2 ≤ k) :
    StronglyNPComplete encKPwT maxValKPwT (KPwT k) := by
  refine (NMTSK_stronglyNPComplete hk).of_pseudoPolyTransformation
    (KPwT_mem_NP k) computableInPolyTime_maxValNMTSK computableInPolyTime_maxValKPwT
    ⟨⟨[0], [0]⟩, fun h => by have := h.2.2.1 0 List.mem_cons_self; omega⟩ ?_
  refine ⟨nmtskToKPwT k, nmtskToKPwT_mem_iff hk,
    computableInPolyTime_to_unaryMax (computableInPolyTime_nmtskToKPwT k), ?_, ?_⟩
  · -- Polynomial length preservation for `nmtskToKPwT k`.
    refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C (2 * k + 4), fun I => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [length_encNMTSK, length_encKPwT]
    have hnest := length_encList_nested_le encNat I.sets
    have hsets_eq : (encList encNatList I.sets).length = (encList (encList encNat) I.sets).length :=
      rfl
    rw [hsets_eq]
    simp only [length_encNatList_eq] at *
    unfold nmtskToKPwT
    by_cases hval : isValidNMTSK k I = true
    · simp only [hval, ↓reduceIte]
      obtain ⟨hsets_len, hX_spec, _⟩ := (isValidNMTSK_eq_true_iff k I).mp hval
      by_cases hm0 : I.targets.length = 0
      · simp only [hm0, beq_self_eq_true, ↓reduceIte]
        have htg0 : I.targets = [] := List.eq_nil_of_length_eq_zero hm0
        have hfl0 : I.sets.flatten = [] := by
          rw [List.flatten_eq_nil_iff]
          intro X hX
          have := (hX_spec X hX).1
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [hfl0] at hnest
        rw [htg0]
        simp only [length_encList, List.map_nil, List.sum_nil] at hnest ⊢
        omega
      · have hm0b : (I.targets.length == 0) = false := beq_eq_false_iff_ne.mpr hm0
        simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
        set M := k * I.targets.length * maxValNMTSK I
        set σ := ((List.range k).map fun i => M ^ (i + 1)).sum
        have htg_le : (encList encNat I.targets).length ≤
            (encList encNat (I.targets.map fun b => b + σ)).length :=
          length_encNatList_map_le fun _ _ => Nat.le_add_right _ _
        have hfl_le : (encList encNat I.sets.flatten).length ≤
            (encList encNat ((List.range k).flatMap fun i =>
              (I.sets.getD i []).map fun x => x + M ^ (i + 1))).length := by
          have hsets_eq : I.sets = (List.range k).map fun i => I.sets.getD i [] := by
            apply List.ext_getElem
            · simp [hsets_len]
            · intro i hi _
              have hik : i < k := by simpa [hsets_len] using hi
              simp only [List.getElem_map, List.getElem_range]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          conv_lhs => rw [hsets_eq]
          rw [flatten_map_eq_flatMap]
          have haux : ∀ l : List ℕ,
              (encList encNat (l.flatMap fun i => I.sets.getD i [])).length ≤
              (encList encNat (l.flatMap fun i =>
                (I.sets.getD i []).map fun x => x + M ^ (i + 1))).length := by
            intro l
            induction l with
            | nil => simp
            | cons i is ihl =>
              simp only [List.flatMap_cons, length_encList_append]
              have h1 := length_encNatList_map_le (l := I.sets.getD i [])
                (f := fun x => x + M ^ (i + 1)) fun _ _ => Nat.le_add_right _ _
              have h1a := length_encNatList_eq (I.sets.getD i [])
              have h1b := length_encNatList_eq
                ((I.sets.getD i []).map fun x => x + M ^ (i + 1))
              omega
          exact haux (List.range k)
        omega
    · have hvf : isValidNMTSK k I = false := Bool.eq_false_iff.mpr hval
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      rw [length_encList_cons, length_encList_append, length_encList_cons]
      have hrep_len : I.sets.length ≤ (encList encNat (List.replicate I.sets.length 0)).length := by
        simpa [List.length_replicate] using
          length_le_length_encList encNat (List.replicate I.sets.length 0)
      omega
  · -- Polynomial bound on `maxValKPwT (nmtskToKPwT k I)` in `maxValNMTSK I + (encNMTSK I).length`
    let p' : Polynomial ℕ :=
      Polynomial.X + Polynomial.C k * (Polynomial.C k * Polynomial.X ^ 2) ^ k
    refine ⟨p', fun I => ?_⟩
    set S := maxValNMTSK I + (encNMTSK I).length
    have hp'_eval : p'.eval S = S + k * (k * S ^ 2) ^ k := by
      simp only [p', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hp'_eval]
    unfold nmtskToKPwT
    by_cases hval : isValidNMTSK k I = true
    · simp only [hval, ↓reduceIte]
      by_cases hm0 : I.targets.length = 0
      · simp only [hm0, beq_self_eq_true, ↓reduceIte, maxValKPwT, listMax_nil, Nat.max_self]
        exact Nat.zero_le _
      · have hm0b : (I.targets.length == 0) = false := beq_eq_false_iff_ne.mpr hm0
        simp only [hm0b, Bool.false_eq_true, ↓reduceIte]
        set M := k * I.targets.length * maxValNMTSK I
        set σ := ((List.range k).map fun i => M ^ (i + 1)).sum
        have hm_le_L : I.targets.length ≤ (encNMTSK I).length := by
          have h1 := length_le_length_encList encNat I.targets
          have h2 := length_encNMTSK I
          rw [length_encNatList_eq] at h2
          omega
        have hM_le : M ≤ k * S ^ 2 := by
          have h1 : I.targets.length ≤ S := le_trans hm_le_L (Nat.le_add_left _ _)
          have h2 : maxValNMTSK I ≤ S := Nat.le_add_right _ _
          have h3 : I.targets.length * maxValNMTSK I ≤ S * S := Nat.mul_le_mul h1 h2
          have h4 : k * (I.targets.length * maxValNMTSK I) ≤ k * (S * S) :=
            Nat.mul_le_mul_left k h3
          have heq1 : M = k * (I.targets.length * maxValNMTSK I) := by dsimp only [M]; ring
          have heq2 : k * S ^ 2 = k * (S * S) := by ring
          omega
        have hM_ge1 : 1 ≤ M := by
          obtain ⟨_, _, hB_pos⟩ := (isValidNMTSK_eq_true_iff k I).mp hval
          have hne : I.targets ≠ [] := fun h => hm0 (by rw [h]; rfl)
          have h1 : 0 < listMax I.targets := hB_pos _ (listMax_mem_of_ne_nil hne)
          have h2 : 1 ≤ maxValNMTSK I := by
            have : listMax I.targets ≤ maxValNMTSK I := le_max_right _ _; omega
          have h3 : 1 ≤ I.targets.length := by omega
          exact Nat.mul_pos (Nat.mul_pos (by omega) h3) h2
        have hσ_le : σ ≤ k * M ^ k := by
          have haux : ∀ l : List ℕ, (∀ i ∈ l, i < k) →
              (l.map fun i => M ^ (i + 1)).sum ≤ l.length * M ^ k := by
            intro l hl
            induction l with
            | nil => simp
            | cons i is ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 : M ^ (i + 1) ≤ M ^ k :=
                Nat.pow_le_pow_right hM_ge1 (hl i List.mem_cons_self)
              have h2 := ihl fun x hx => hl x (List.mem_cons_of_mem i hx)
              omega
          simpa [σ, List.length_range] using haux (List.range k) fun _ hi => List.mem_range.mp hi
        have hpow_le : k * M ^ k ≤ k * (k * S ^ 2) ^ k :=
          Nat.mul_le_mul_left k (Nat.pow_le_pow_left hM_le k)
        have helems_le : listMax ((List.range k).flatMap fun i =>
            (I.sets.getD i []).map fun x => x + M ^ (i + 1)) ≤ S + k * (k * S ^ 2) ^ k := by
          rw [listMax_le_iff]
          intro y hy
          obtain ⟨i, hi, hyi⟩ := List.mem_flatMap.mp hy
          have hik : i < k := List.mem_range.mp hi
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hyi
          obtain ⟨hsets_len, _, _⟩ := (isValidNMTSK_eq_true_iff k I).mp hval
          have hmem : I.sets.getD i [] ∈ I.sets := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < I.sets.length)]
            exact List.getElem_mem _
          have hx_le : x ≤ maxValNMTSK I :=
            ((le_listMax_of_mem hx).trans (le_listMax_of_mem (List.mem_map_of_mem hmem))).trans
              (le_max_left _ _)
          have hp_le : M ^ (i + 1) ≤ k * M ^ k := by
            have h1 : M ^ (i + 1) ≤ M ^ k := Nat.pow_le_pow_right hM_ge1 hik
            have h2 : M ^ k ≤ k * M ^ k := Nat.le_mul_of_pos_left _ (by omega)
            exact h1.trans h2
          omega
        have htargets_le : listMax (I.targets.map fun b => b + σ) ≤ S + k * (k * S ^ 2) ^ k := by
          rw [listMax_le_iff]
          intro y hy
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          have hb_le : b ≤ maxValNMTSK I := (le_listMax_of_mem hb).trans (le_max_right _ _)
          omega
        exact max_le helems_le htargets_le
    · have hvf : isValidNMTSK k I = false := Bool.eq_false_iff.mpr hval
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, maxValKPwT, listMax_cons, listMax_append,
        listMax_flatten]
      have hrep := listMax_replicate_le I.sets.length 0
      have h1 : listMax (I.sets.map listMax) ≤ S :=
        (le_max_left _ _ : listMax (I.sets.map listMax) ≤ maxValNMTSK I).trans
          (Nat.le_add_right _ _)
      have h2 : listMax I.targets ≤ S :=
        (le_max_right _ _ : listMax I.targets ≤ maxValNMTSK I).trans (Nat.le_add_right _ _)
      omega

/-- Corollary of Section 3.1.2: `KPwT k` is NP-Complete for every `k ≥ 2`. -/
theorem KPwT_npComplete {k : ℕ} (hk : 2 ≤ k) : NPComplete encKPwT (KPwT k) :=
  (KPwT_stronglyNPComplete hk).npComplete computableInPolyTime_maxValKPwT
    ⟨⟨[0], [0]⟩, fun h => by have := h.2.2.1 0 List.mem_cons_self; omega⟩

end Papers.arxiv_1510_00958
