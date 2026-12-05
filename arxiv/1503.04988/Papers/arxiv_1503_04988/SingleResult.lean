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
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_1503_04988.ClassicRing
public import Papers.arxiv_1503_04988.Defs
public import Papers.arxiv_1503_04988.MarkerState
public import Papers.arxiv_1503_04988.NewAlgorithm

import Mathlib.Data.List.InsertIdx

/-!
# Section 4c & Section 5: Single-Result Algorithms, Entropy Exhaustion, and Witnesses

This module formalizes the two `O(|C|)` single-result Erlang algorithms in Section 4
(`fig:code:new-one-result`, `main.tex:1004-1033`, and `fig:code:new-one-result-marker`,
`main.tex:1035-1099`), Section 5's key-entropy exhaustion consequences (`main.tex:1108-1112`),
and concrete non-degenerate joint non-vacuity witnesses for the main structures and predicates
of Matthew Sackman, *"Perfect Consistent Hashing"* (`arXiv:1503.04988`).

## Main definitions

* `Papers.arxiv_1503_04988.consistentHashSingle`: exact translation of the `O(|C|)` single-result
  Erlang algorithm without markers (`fig:code:new-one-result`, `main.tex:1013-1033`).
* `Papers.arxiv_1503_04988.MarkerState`, `markerStep`, `consistentHashMarker`: exact 10-branch
  translation of the `O(|C|)` marker-aware single-result Erlang algorithm
  (`fig:code:new-one-result-marker`, `main.tex:1047-1089`).

## Main results

* `Papers.arxiv_1503_04988.consistentHashSingle_eq_head_erlang`: exact equality of
  `consistentHashSingle` (`fig:code:new-one-result`) with the head of `consistentHashErlang`
  (`fig:code:new`), yielding `consistentHashSingle_uniform` and
  `consistentHashSingle_append_preserves_existing`.
* `Papers.arxiv_1503_04988.consistentHashMarker_eq_filteredHead?` and
  `Papers.arxiv_1503_04988.consistentHashMarker_eq_some_filteredHead`: exact equality of the
  10-branch marker-aware state machine (`fig:code:new-one-result-marker`) with the first active
  hash code of `filteredHashPermWith fromStartStrat` for every slot list and every key, together
  with `consistentHashMarkerAux_ne_undefined` (showing the two Erlang terminal clauses are
  exhaustive whenever an active hash code remains).
* `Papers.arxiv_1503_04988.entropy_exhaustion_unreachable_perm`,
  `Papers.arxiv_1503_04988.entropy_exhaustion_fromEnd_unreached_front`, and
  `Papers.arxiv_1503_04988.entropy_exhaustion_erlang_dominates_front`: formal proofs of Section
  5's key-entropy exhaustion claim (`main.tex:1108-1112`).
* `Papers.arxiv_1503_04988.hashRingState_nonvacuous_witness`: unconditional non-degenerate
  witness on `Fin 5` exercising `HashRingState`, removal, internal free-slot reuse, uniformity,
  minimal remapping, and `consistentHashMarker`.
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal Nat

local instance instNonemptyFinFactorialSingle (n : ℕ) : Nonempty (Fin (n !)) :=
  ⟨⟨0, Nat.factorial_pos n⟩⟩

/-! ### Figure 10: Single-result algorithm without markers (`main.tex:1004-1033`) -/

/-- Exact translation of the 4-argument helper in `fig:code:new-one-result`
(`main.tex:1019-1027`). -/
@[expose]
def consistentHashSingleAux {α : Type*} (result : α) (key : ℕ) : List α → ℕ → α
  | [], _ => result
  | hc :: hcs, currentBase =>
    let result1 := if key % currentBase = 0 then hc else result
    consistentHashSingleAux result1 (key / currentBase) hcs (currentBase + 1)

/-- Exact translation of the single-result Erlang entry point `consistent_hash([HC | HashCodes],
Key)` in `fig:code:new-one-result` (`main.tex:1016-1017`). -/
@[expose]
def consistentHashSingle {α : Type*} (hc : α) (hcs : List α) (key : ℕ) : α :=
  consistentHashSingleAux hc key hcs 2

/-- Loop iteration count of `consistentHashSingleAux`, matching the `O(|C|)` complexity bound
(`main.tex:1006-1008`). -/
@[expose]
def singleLoopSteps {α : Type*} : List α → ℕ
  | [] => 0
  | _ :: hcs => 1 + singleLoopSteps hcs

/-- The single-result loop executes exactly `hcs.length` steps (`O(|C|)`, `main.tex:1006-1008`). -/
theorem singleLoopSteps_eq_length {α : Type*} (hcs : List α) :
    singleLoopSteps hcs = hcs.length := by
  induction hcs with
  | nil => rfl
  | cons _ hcs ih =>
    simp only [singleLoopSteps, List.length_cons, ih]
    omega

private theorem consistentHashErlangAux_ne_nil {α : Type*} :
    ∀ (hcs perm : List α) (key base : ℕ), perm ≠ [] → perm.length = base →
      consistentHashErlangAux perm key hcs (base + 1) ≠ []
  | [], _, _, _, hne, _ => hne
  | hc :: hcs, perm, key, base, _, hlen => by
    simp only [consistentHashErlangAux]
    have hlt : key % (base + 1) ≤ perm.length := by
      have hm := Nat.mod_lt key (by omega : 0 < base + 1)
      omega
    rw [insertAt_eq_insertIdx perm hc hlt]
    have hne' : perm.insertIdx (key % (base + 1)) hc ≠ [] := by
      intro h
      have hl := List.length_insertIdx_of_le_length hlt (a := hc)
      rw [h] at hl
      simp only [List.length_nil] at hl
      omega
    exact consistentHashErlangAux_ne_nil hcs _ (key / (base + 1)) (base + 1) hne'
      (by rw [List.length_insertIdx_of_le_length hlt, hlen])

private theorem consistentHashSingleAux_eq_head_erlangAux {α : Type*} :
    ∀ (hcs perm : List α) (key base : ℕ) (hne : perm ≠ []) (hlen : perm.length = base),
      consistentHashSingleAux (perm.head hne) key hcs (base + 1) =
        (consistentHashErlangAux perm key hcs (base + 1)).head
          (consistentHashErlangAux_ne_nil hcs perm key base hne hlen)
  | [], _, _, _, _, _ => rfl
  | hc :: hcs, perm, key, base, hne, hlen => by
    simp only [consistentHashSingleAux, consistentHashErlangAux]
    have hlt : key % (base + 1) ≤ perm.length := by
      have hm := Nat.mod_lt key (by omega : 0 < base + 1)
      omega
    have hins : insertAt perm hc (key % (base + 1)) = perm.insertIdx (key % (base + 1)) hc :=
      insertAt_eq_insertIdx perm hc hlt
    have hne' : insertAt perm hc (key % (base + 1)) ≠ [] := by
      rw [hins]
      intro h
      have hl := List.length_insertIdx_of_le_length hlt (a := hc)
      rw [h] at hl
      simp only [List.length_nil] at hl
      omega
    have hlen' : (insertAt perm hc (key % (base + 1))).length = base + 1 := by
      rw [hins, List.length_insertIdx_of_le_length hlt, hlen]
    have hhead_eq : (if key % (base + 1) = 0 then hc else perm.head hne) =
        (insertAt perm hc (key % (base + 1))).head hne' := by
      simp only [hins]
      by_cases hmod : key % (base + 1) = 0
      · simp only [hmod, ↓reduceIte, List.insertIdx_zero, List.head_cons]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmod
        simp only [hm, Nat.succ_ne_zero, ↓reduceIte]
        cases perm with
        | nil => exact absurd rfl hne
        | cons x xs =>
          simp only [List.insertIdx_succ_cons, List.head_cons]
    rw [hhead_eq]
    exact consistentHashSingleAux_eq_head_erlangAux hcs (insertAt perm hc (key % (base + 1)))
      (key / (base + 1)) (base + 1) hne' hlen'

/-- **Exact Correctness of Figure 10** (`fig:code:new-one-result`, `main.tex:1004-1033`):
`consistentHashSingle hc hcs key` returns the exact head of `consistentHashErlang (hc :: hcs) key`
for all `hc`, `hcs`, and `key`. -/
theorem consistentHashSingle_eq_head_erlang {α : Type*} (hc : α) (hcs : List α) (key : ℕ) :
    consistentHashSingle hc hcs key =
      (consistentHashErlang (hc :: hcs) key).head
        (by
          rw [consistentHashErlang_eq_permWith]
          exact consistentHashPermWith_ne_nil fromStartStrat (List.cons_ne_nil hc hcs) key) := by
  have hstep : consistentHashErlang (hc :: hcs) key = consistentHashErlangAux [hc] key hcs 2 :=
    consistentHashErlang_cons hc hcs key
  have haux := consistentHashSingleAux_eq_head_erlangAux hcs [hc] key 1
    (List.cons_ne_nil hc []) rfl
  simp only [List.head_cons] at haux
  rw [consistentHashSingle, haux]
  simp only [hstep]

/-- Exact `1 / |C|` uniformity of `consistentHashSingle` (`fig:code:new-one-result`,
`main.tex:1004-1033`). -/
theorem consistentHashSingle_uniform {α : Type*} [DecidableEq α] (hc : α) (hcs : List α)
    (hnd : (hc :: hcs).Nodup) :
    IsUniformHash (hc :: hcs).toFinset ⟨hc, List.mem_toFinset.mpr List.mem_cons_self⟩
      (fun k : Fin ((hc :: hcs).length !) ↦ consistentHashSingle hc hcs k.val) := by
  have hu := consistentHashPermWith_head_uniform fromStartStrat hc hcs hnd
  have hfun : (fun k : Fin ((hc :: hcs).length !) ↦ consistentHashSingle hc hcs k.val) =
      (fun k : Fin ((hc :: hcs).length !) ↦
        (consistentHashPermWith fromStartStrat (hc :: hcs) k.val).head
          (consistentHashPermWith_ne_nil fromStartStrat (List.cons_ne_nil hc hcs) k.val)) := by
    funext k
    rw [consistentHashSingle_eq_head_erlang]
    simp only [consistentHashErlang_eq_permWith]
  rwa [hfun]

/-- Minimal remapping under addition for `consistentHashSingle` (`fig:code:new-one-result`). -/
theorem consistentHashSingle_append_preserves_existing {α : Type*} (hc : α) (hcs : List α)
    (τ : α) :
    PreservesExistingOnAdd
      (consistentHashSingle hc hcs) (consistentHashSingle hc (hcs ++ [τ])) τ := by
  rw [preservesExistingOnAdd_iff]
  intro key
  have hpres := preservesExistingOnAdd_iff.mp
    (consistentHashPermWith_append_preserves_existing fromStartStrat hc hcs τ) key
  rw [consistentHashSingle_eq_head_erlang, consistentHashSingle_eq_head_erlang]
  simpa only [consistentHashErlang_eq_permWith, List.cons_append] using hpres

/-! ### Figure 11: Marker-aware single-result algorithm (`main.tex:1035-1099`) -/

/-- Accumulator states of the marker-aware single-result Erlang algorithm
(`fig:code:new-one-result-marker`, `main.tex:1051-1081`):
* `undefined`: Erlang `undefined` (no active hash code seen yet);
* `single hc pos`: Erlang `{HC, Pos}`;
* `candidate hc posC posI`: Erlang `{candidate, HC, PosC, PosI}`. -/
inductive MarkerState (α : Type*) where
  /-- No active hash code has been seen yet (`undefined`). -/
  | undefined : MarkerState α
  /-- Confirmed current leading active hash code `hc` at position `pos` (`{HC, Pos}`). -/
  | single (hc : α) (pos : ℕ) : MarkerState α
  /-- Candidate leading active hash code `hc` at position `posC` behind a marker at `posI`
  (`{candidate, HC, PosC, PosI}`). -/
  | candidate (hc : α) (posC : ℕ) (posI : ℕ) : MarkerState α
  deriving DecidableEq

/-- Verbatim 10-branch transition function of `fig:code:new-one-result-marker`
(`main.tex:1060-1081`). -/
@[expose]
def markerStep {α : Type*} (res : MarkerState α) (hc : Option α) (posN : ℕ) : MarkerState α :=
  match res, hc with
  | .undefined, none => .undefined
  | .undefined, some c => .single c posN
  | .candidate hcc posC posI, hc =>
    if posN > posC then .candidate hcc posC posI
    else match hc with
      | none =>
        if posN ≤ posI then .candidate hcc (posC + 1) posN
        else .candidate hcc (posC + 1) posI
      | some c =>
        if posN ≤ posI then .single c posN
        else .candidate c posN posI
  | .single hcc posC, hc =>
    if posN > posC then .single hcc posC
    else match hc with
      | none => .candidate hcc (posC + 1) posN
      | some c => .single c posN

/-- Extract the final hash code from the terminal `MarkerState` (`main.tex:1053-1056`). -/
@[expose]
def MarkerState.extract {α : Type*} : MarkerState α → Option α
  | .undefined => none
  | .single hc _ => some hc
  | .candidate hc _ _ => some hc

/-- Exact translation of the 4-argument helper in `fig:code:new-one-result-marker`
(`main.tex:1053-1083`). -/
@[expose]
def consistentHashMarkerAux {α : Type*} (res : MarkerState α) (key : ℕ) :
    List (Option α) → ℕ → MarkerState α
  | [], _ => res
  | hc :: hcs, currentBase =>
    let posN := key % currentBase
    let res1 := markerStep res hc posN
    consistentHashMarkerAux res1 (key / currentBase) hcs (currentBase + 1)

/-- Exact translation of `consistent_hash(HashCodes, Key)` in `fig:code:new-one-result-marker`
(`main.tex:1050-1083`), returning `some hc` when an active hash code is present and `none` when all
slots are removed markers (`undefined`). -/
@[expose]
def consistentHashMarker {α : Type*} (slots : List (Option α)) (key : ℕ) : Option α :=
  (consistentHashMarkerAux .undefined key slots 1).extract

/-- First active (`some`) element in a slot permutation together with its 0-based index. -/
private def firstSomeWithIdx {α : Type*} : List (Option α) → Option (α × ℕ)
  | [] => none
  | none :: xs => (firstSomeWithIdx xs).map fun p ↦ (p.1, p.2 + 1)
  | some a :: _ => some (a, 0)

/-- Projection of `MarkerState` forgetting the auxiliary marker position `posI`. -/
private def MarkerState.toFirstActive {α : Type*} : MarkerState α → Option (α × ℕ)
  | .undefined => none
  | .single hc pos => some (hc, pos)
  | .candidate hc posC _ => some (hc, posC)

private theorem firstSomeWithIdx_map_fst {α : Type*} (l : List (Option α)) :
    (firstSomeWithIdx l).map Prod.fst = (l.filterMap id).head? := by
  induction l with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none =>
      simp only [firstSomeWithIdx, Option.map_map]
      have hcomp : Prod.fst ∘ (fun p : α × ℕ ↦ (p.1, p.2 + 1)) = Prod.fst := rfl
      rw [hcomp]
      exact ih
    | some a => rfl

private theorem firstSomeWithIdx_insertIdx {α : Type*} :
    ∀ (l : List (Option α)) (hc : Option α) (pos : ℕ), pos ≤ l.length →
      firstSomeWithIdx (l.insertIdx pos hc) =
        match firstSomeWithIdx l, hc with
        | none, none => none
        | none, some c => some (c, pos)
        | some (hcc, posC), none =>
          if pos > posC then some (hcc, posC) else some (hcc, posC + 1)
        | some (hcc, posC), some c =>
          if pos > posC then some (hcc, posC) else some (c, pos)
  | [], hc, pos, hle => by
    have h0 : pos = 0 := by simp only [List.length_nil] at hle; omega
    subst h0
    cases hc <;> rfl
  | none :: xs, hc, 0, _ => by
    simp only [List.insertIdx_zero]
    cases hxs : firstSomeWithIdx xs with
    | none =>
      cases hc <;> simp only [firstSomeWithIdx, hxs, Option.map_none]
    | some p =>
      rcases p with ⟨hcc, posC⟩
      cases hc <;> simp only [firstSomeWithIdx, hxs, Option.map_some, gt_iff_lt,
        Nat.not_lt_zero, ↓reduceIte]
  | none :: xs, hc, k + 1, hle => by
    simp only [List.length_cons] at hle
    rw [List.insertIdx_succ_cons]
    have ih := firstSomeWithIdx_insertIdx xs hc k (by omega)
    simp only [firstSomeWithIdx, ih]
    cases hxs : firstSomeWithIdx xs with
    | none =>
      cases hc <;> simp only [Option.map_none, Option.map_some]
    | some p =>
      rcases p with ⟨hcc, posC⟩
      have hiff : k + 1 > posC + 1 ↔ k > posC := by omega
      cases hc <;> by_cases hgt : k > posC
      · have hgt' : k + 1 > posC + 1 := hiff.mpr hgt
        simp only [hgt, hgt', ↓reduceIte, Option.map_some]
      · have hgt' : ¬(k + 1 > posC + 1) := fun h ↦ hgt (hiff.mp h)
        simp only [hgt, hgt', ↓reduceIte, Option.map_some]
      · have hgt' : k + 1 > posC + 1 := hiff.mpr hgt
        simp only [hgt, hgt', ↓reduceIte, Option.map_some]
      · have hgt' : ¬(k + 1 > posC + 1) := fun h ↦ hgt (hiff.mp h)
        simp only [hgt, hgt', ↓reduceIte, Option.map_some]
  | some a :: xs, hc, 0, _ => by
    cases hc <;> simp only [List.insertIdx_zero, firstSomeWithIdx, gt_iff_lt, Nat.lt_irrefl,
      ↓reduceIte, Option.map_some]
  | some a :: xs, hc, k + 1, _ => by
    cases hc <;> simp only [List.insertIdx_succ_cons, firstSomeWithIdx, gt_iff_lt, Nat.succ_pos,
      ↓reduceIte]

private theorem markerStep_toFirstActive {α : Type*} (res : MarkerState α) (hc : Option α)
    (posN : ℕ) :
    (markerStep res hc posN).toFirstActive =
      match res.toFirstActive, hc with
      | none, none => none
      | none, some c => some (c, posN)
      | some (hcc, posC), none =>
        if posN > posC then some (hcc, posC) else some (hcc, posC + 1)
      | some (hcc, posC), some c =>
        if posN > posC then some (hcc, posC) else some (c, posN) := by
  cases res with
  | undefined =>
    cases hc <;> rfl
  | single hcc posC =>
    cases hc <;> by_cases hgt : posN > posC <;>
      simp only [markerStep, MarkerState.toFirstActive, hgt, ↓reduceIte]
  | candidate hcc posC posI =>
    cases hc with
    | none =>
      by_cases hgt : posN > posC
      · simp only [markerStep, MarkerState.toFirstActive, hgt, ↓reduceIte]
      · by_cases hle : posN ≤ posI <;>
          simp only [markerStep, MarkerState.toFirstActive, hgt, hle, ↓reduceIte]
    | some c =>
      by_cases hgt : posN > posC
      · simp only [markerStep, MarkerState.toFirstActive, hgt, ↓reduceIte]
      · by_cases hle : posN ≤ posI <;>
          simp only [markerStep, MarkerState.toFirstActive, hgt, hle, ↓reduceIte]

private theorem consistentHashMarkerAux_toFirstActive {α : Type*} :
    ∀ (slots perm : List (Option α)) (res : MarkerState α) (key base : ℕ),
      res.toFirstActive = firstSomeWithIdx perm → perm.length = base →
      (consistentHashMarkerAux res key slots (base + 1)).toFirstActive =
        firstSomeWithIdx (consistentHashErlangAux perm key slots (base + 1))
  | [], _, _, _, _, hinv, _ => hinv
  | hc :: slots, perm, res, key, base, hinv, hlen => by
    simp only [consistentHashMarkerAux, consistentHashErlangAux]
    have hlt : key % (base + 1) ≤ perm.length := by
      have hm := Nat.mod_lt key (by omega : 0 < base + 1)
      omega
    rw [insertAt_eq_insertIdx perm hc hlt]
    apply consistentHashMarkerAux_toFirstActive slots (perm.insertIdx (key % (base + 1)) hc)
      (markerStep res hc (key % (base + 1))) (key / (base + 1)) (base + 1)
    · rw [markerStep_toFirstActive, hinv, firstSomeWithIdx_insertIdx perm hc _ hlt]
    · rw [List.length_insertIdx_of_le_length hlt, hlen]

/-- **Exact Correctness of Figure 11** (`fig:code:new-one-result-marker`, `main.tex:1035-1099`):
for every slot list `slots : List (Option α)` (with arbitrary `none` removed-code markers) and
every key `key : ℕ`, the 10-branch `O(|C|)` marker-aware algorithm `consistentHashMarker` returns
the exact first active hash code of `filteredHashPermWith fromStartStrat slots key`. -/
theorem consistentHashMarker_eq_filteredHead? {α : Type*} (slots : List (Option α)) (key : ℕ) :
    consistentHashMarker slots key = (filteredHashPermWith fromStartStrat slots key).head? := by
  have hex : ∀ s : MarkerState α, s.extract = s.toFirstActive.map Prod.fst := by
    intro s; cases s <;> rfl
  rw [consistentHashMarker, hex,
    consistentHashMarkerAux_toFirstActive slots [] .undefined key 0 rfl rfl,
    firstSomeWithIdx_map_fst]
  exact congrArg List.head? (filteredHashPermWith_fromStart_eq_erlang slots key).symm

/-- Whenever `slots` has at least one active hash code, the final `MarkerState` of Figure 11 is
never `undefined` (`main.tex:1053-1056`), proving that the two Erlang terminal clauses are
exhaustive. -/
theorem consistentHashMarkerAux_ne_undefined {α : Type*} {slots : List (Option α)}
    (hne : slots.filterMap id ≠ []) (key : ℕ) :
    consistentHashMarkerAux .undefined key slots 1 ≠ .undefined := by
  intro h
  have h1 := consistentHashMarker_eq_filteredHead? slots key
  rw [consistentHashMarker, h] at h1
  have hfp_ne : filteredHashPermWith fromStartStrat slots key ≠ [] :=
    filteredHashPermWith_ne_nil fromStartStrat hne key
  rw [List.head?_eq_some_head hfp_ne] at h1
  simp only [MarkerState.extract, reduceCtorEq] at h1

/-- Whenever `slots` contains at least one active hash code, `consistentHashMarker slots key`
equals `some (filteredHashHeadWith fromStartStrat slots hne key)` (`main.tex:1035-1099`). -/
theorem consistentHashMarker_eq_some_filteredHead {α : Type*} {slots : List (Option α)}
    (hne : slots.filterMap id ≠ []) (key : ℕ) :
    consistentHashMarker slots key =
      some (filteredHashHeadWith fromStartStrat slots hne key) := by
  rw [consistentHashMarker_eq_filteredHead?, filteredHashPermWith_head?_eq_some_head]

/-- `consistentHashMarker` is invariant under trimming trailing `none` free-slot markers
(`main.tex:912-914, 1035-1099`). -/
theorem consistentHashMarker_trimTrailingNone {α : Type*} (slots : List (Option α)) (key : ℕ) :
    consistentHashMarker (trimTrailingNone slots) key = consistentHashMarker slots key := by
  rw [consistentHashMarker_eq_filteredHead?, consistentHashMarker_eq_filteredHead?,
    filteredHashPermWith_trimTrailingNone]

/-- Exact `1 / k` uniformity of `consistentHashMarker` over the `k` surviving active hash codes
(`main.tex:1035-1099`). -/
theorem consistentHashMarker_uniform {α : Type*} [DecidableEq α] {slots : List (Option α)}
    (hnd : (slots.filterMap id).Nodup) (hne : slots.filterMap id ≠ []) :
    IsUniformHash ((slots.filterMap id).map some).toFinset
      (by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨some x, List.mem_toFinset.mpr (List.mem_map_of_mem hx)⟩)
      (fun k : Fin (slots.length !) ↦ consistentHashMarker slots k.val) := by
  have hu := filteredHashHeadWith_uniform fromStartStrat hnd hne
  have himg : ((slots.filterMap id).map some).toFinset =
      (slots.filterMap id).toFinset.image some := by
    ext o
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [isUniformHash_iff_card]
  refine ⟨fun k ↦ ?_, fun o ho ↦ ?_⟩
  · rw [consistentHashMarker_eq_some_filteredHead hne k.val, himg]
    exact Finset.mem_image_of_mem some (isUniformHash_mem hu k)
  · rw [himg] at ho ⊢
    rcases Finset.mem_image.mp ho with ⟨σ, hσ, rfl⟩
    rw [Finset.card_image_of_injective _ (Option.some_injective α)]
    have hfilt : (Finset.univ.filter fun k : Fin (slots.length !) ↦
        consistentHashMarker slots k.val = some σ) =
      Finset.univ.filter fun k : Fin (slots.length !) ↦
        filteredHashHeadWith fromStartStrat slots hne k.val = σ := by
      refine Finset.filter_congr fun k _ ↦ ?_
      rw [consistentHashMarker_eq_some_filteredHead hne k.val, Option.some.injEq]
    rw [hfilt]
    exact isUniformHash_fiber_card hu hσ

/-! ### Section 5: Consequences of key-entropy exhaustion (`main.tex:1108-1112`) -/

/-- **Unreachable Permutations under Insufficient Key Entropy** (`main.tex:1108-1112`): if fewer
than `|hcs|!` keys are available (`kMax < hcs.length !`), then at least one permutation of `hcs`
is never reached by `consistentHashPermWith strat hcs`. -/
theorem entropy_exhaustion_unreachable_perm {α : Type*} [DecidableEq α]
    (strat : ∀ k : ℕ, Equiv.Perm (Fin (k + 1))) {hcs : List α} (hnd : hcs.Nodup)
    {kMax : ℕ} (hk : kMax < hcs.length !) :
    ∃ p ∈ permFinset hcs, ∀ k < kMax, consistentHashPermWith strat hcs k ≠ p := by
  let reached : Finset (List α) :=
    (Finset.range kMax).image (consistentHashPermWith strat hcs)
  have hcard_lt : reached.card < (permFinset hcs).card := by
    calc reached.card
        ≤ (Finset.range kMax).card := Finset.card_image_le
      _ = kMax := Finset.card_range kMax
      _ < hcs.length ! := hk
      _ = (permFinset hcs).card := (card_permFinset_of_nodup hnd).symm
  have hsub : reached ⊆ permFinset hcs := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact mem_permFinset_iff.mpr (consistentHashPermWith_perm strat hcs k)
  obtain ⟨p, hp_mem, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨p, hp_mem, fun k hk_lt heq ↦ hp_not ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, heq⟩

/-- **Unreached Front Hash Code under `fromEndStrat`** (`main.tex:1108-1112`): if all keys satisfy
`key < |hcs|!`, then a newly appended hash code `c ∉ hcs` (with `hcs ≠ []`) is always inserted at
the very end of `consistentHashPermFromEnd (hcs ++ [c]) key` and therefore **never** appears at
the front of any resulting permutation. -/
theorem entropy_exhaustion_fromEnd_unreached_front {α : Type*} {hcs : List α} (hne : hcs ≠ [])
    {c : α} (hc : c ∉ hcs) {key : ℕ} (hkey : key < hcs.length !) :
    (consistentHashPermFromEnd (hcs ++ [c]) key).head
      (consistentHashPermWith_ne_nil fromEndStrat
        (List.append_ne_nil_of_left_ne_nil hne [c]) key) ≠ c := by
  have hdiv : key / hcs.length ! = 0 := Nat.div_eq_of_lt hkey
  have happ : consistentHashPermFromEnd (hcs ++ [c]) key =
      (consistentHashPermFromEnd hcs key).insertIdx hcs.length c := by
    rw [consistentHashPermFromEnd_append, hdiv, Nat.zero_mod, Nat.sub_zero]
  have hp_ne : consistentHashPermFromEnd hcs key ≠ [] :=
    consistentHashPermWith_ne_nil fromEndStrat hne key
  have hpos : 0 < hcs.length := List.length_pos_of_ne_nil hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  cases hp : consistentHashPermFromEnd hcs key with
  | nil => exact absurd hp hp_ne
  | cons x xs =>
    have hp' : consistentHashPermWith fromEndStrat hcs key = x :: xs := hp
    have hx_mem : x ∈ hcs :=
      (consistentHashPermWith_perm fromEndStrat hcs key).subset (hp' ▸ List.mem_cons_self)
    have hhead : (consistentHashPermFromEnd (hcs ++ [c]) key).head
        (consistentHashPermWith_ne_nil fromEndStrat
          (List.append_ne_nil_of_left_ne_nil hne [c]) key) = x := by
      simp only [happ, hp, hm, List.insertIdx_succ_cons, List.head_cons]
    rw [hhead]
    exact fun hxc ↦ hc (hxc ▸ hx_mem)

/-- **Front-Position Starvation under `consistentHashErlang`** (`main.tex:1108-1112`): if all keys
satisfy `key < |hcs|!`, then a newly appended hash code `c ∉ hcs` is always inserted at index `0`
by `consistentHashErlang (hcs ++ [c]) key`, so **no** existing hash code `x ∈ hcs` ever appears at
the front of any resulting permutation. -/
theorem entropy_exhaustion_erlang_dominates_front {α : Type*} {hcs : List α} (hne : hcs ≠ [])
    {c : α} (hc : c ∉ hcs) {key : ℕ} (hkey : key < hcs.length !) :
    ∀ x ∈ hcs,
      (consistentHashErlang (hcs ++ [c]) key).head
        (by
          rw [consistentHashErlang_eq_permWith]
          exact consistentHashPermWith_ne_nil fromStartStrat
            (List.append_ne_nil_of_left_ne_nil hne [c]) key) ≠ x := by
  intro x hx
  have hdiv : key / hcs.length ! = 0 := Nat.div_eq_of_lt hkey
  have hhead : (consistentHashErlang (hcs ++ [c]) key).head
      (by
        rw [consistentHashErlang_eq_permWith]
        exact consistentHashPermWith_ne_nil fromStartStrat
          (List.append_ne_nil_of_left_ne_nil hne [c]) key) = c := by
    simp only [consistentHashErlang_append, hdiv, Nat.zero_mod, List.insertIdx_zero,
      List.head_cons]
  rw [hhead]
  exact fun hcx ↦ hc (hcx ▸ hx)

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Unconditional non-degenerate witness exercising `HashRingState`, code removal with internal
free-slot marker, slot reuse, `consistentHashMarker`, uniformity, and minimal remapping on
`Fin 5`. -/
theorem hashRingState_nonvacuous_witness :
    ∃ (st₀ : HashRingState (Fin 5)),
      st₀.slots = [some 0, some 1, some 2, some 3] ∧
      (st₀.removeCode 1).slots = [some 0, none, some 2, some 3] ∧
      (∃ (hfresh : (4 : Fin 5) ∉ (st₀.removeCode 1).slots.filterMap id),
        ((st₀.removeCode 1).addCode 4 hfresh).slots = [some 0, some 4, some 2, some 3]) ∧
      (∀ k : Fin 24, consistentHashMarker (st₀.removeCode 1).slots k.val =
        (filteredHashPermWith fromStartStrat (st₀.removeCode 1).slots k.val).head?) ∧
      (∃ (hne : (st₀.removeCode 1).slots.filterMap id ≠ []),
        IsUniformHash ({0, 2, 3} : Finset (Fin 5)) ⟨0, by decide⟩
          (fun k : Fin 24 ↦
            filteredHashHeadWith fromStartStrat (st₀.removeCode 1).slots hne k.val)) := by
  let st₀ : HashRingState (Fin 5) :=
    { slots := [some 0, some 1, some 2, some 3]
      active_nodup := by decide
      no_trailing_none := by decide }
  have hrem_slots : (st₀.removeCode 1).slots = [some 0, none, some 2, some 3] := by
    rw [HashRingState.removeCode_slots]
    decide
  have hfresh4 : (4 : Fin 5) ∉ (st₀.removeCode 1).slots.filterMap id := by
    rw [hrem_slots]
    decide
  have hadd_slots :
      ((st₀.removeCode 1).addCode 4 hfresh4).slots = [some 0, some 4, some 2, some 3] := by
    rw [HashRingState.addCode_slots, hrem_slots]
    decide
  have hne_rem : (st₀.removeCode 1).slots.filterMap id ≠ [] := by
    rw [hrem_slots]
    decide
  refine ⟨st₀, rfl, hrem_slots, ⟨hfresh4, hadd_slots⟩,
    fun k ↦ consistentHashMarker_eq_filteredHead? (st₀.removeCode 1).slots k.val, ⟨hne_rem, ?_⟩⟩
  have hu := filteredHashHeadWith_uniform fromStartStrat (st₀.removeCode 1).active_nodup hne_rem
  have hfin : ((st₀.removeCode 1).slots.filterMap id).toFinset = ({0, 2, 3} : Finset (Fin 5)) := by
    rw [hrem_slots]
    decide
  have hlen : (st₀.removeCode 1).slots.length ! = 24 := by
    rw [hrem_slots]
    decide
  let e : Fin ((st₀.removeCode 1).slots.length !) ≃ Fin 24 := finCongr hlen
  exact isUniformHash_iff.mpr (by
    rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
    have hcomp :
        (fun k : Fin 24 ↦
          filteredHashHeadWith fromStartStrat (st₀.removeCode 1).slots hne_rem k.val) ∘ e =
        (fun k : Fin ((st₀.removeCode 1).slots.length !) ↦
          filteredHashHeadWith fromStartStrat (st₀.removeCode 1).slots hne_rem k.val) := by
      funext k
      simp only [Function.comp_apply, e, finCongr_apply, Fin.val_cast]
    rw [hcomp]
    have hu' := isUniformHash_iff.mp hu
    simpa only [hfin] using hu')

/-- Unconditional non-degenerate witness exercising `ringHash` and
`ringHash_add_preserves_existing` on a nontrivial ring (`R = 16`, 3 existing hash codes adding a
4th with 2 replica points). -/
theorem ringHash_nonvacuous_witness :
    ∃ (pts newPts : Finset (Fin 16)) (hpts : pts.Nonempty) (label label' : Fin 16 → Fin 4),
      pts.card = 6 ∧ newPts.card = 2 ∧ Disjoint pts newPts ∧
      PreservesExistingOnAdd
        (ringHash pts hpts label)
        (ringHash (pts ∪ newPts) (hpts.mono Finset.subset_union_left) label') 3 := by
  let pts : Finset (Fin 16) := {0, 4, 6, 8, 12, 14}
  let newPts : Finset (Fin 16) := {2, 10}
  let label : Fin 16 → Fin 4 := fun p ↦
    if p = 0 ∨ p = 8 then 0 else if p = 4 ∨ p = 12 then 1 else 2
  let label' : Fin 16 → Fin 4 := fun p ↦ if p ∈ newPts then 3 else label p
  refine ⟨pts, newPts, ⟨0, by decide⟩, label, label', by decide, by decide, by decide, ?_⟩
  refine ringHash_add_preserves_existing (⟨0, by decide⟩ : pts.Nonempty) ?_ ?_
  · intro p hp
    have hnot : p ∉ newPts := by
      revert p hp; decide
    simp only [label', hnot, ↓reduceIte]
  · intro p hp
    simp only [label', hp, ↓reduceIte]

end Papers.arxiv_1503_04988
