module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meo Mespotine, "Mespotine-RLE-basic v0.9 -
   An overhead-reduced and improved Run-Length-Encoding Method", arXiv:1501.05542,
   https://arxiv.org/abs/1501.05542. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_05542.StandardRLE
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic

/-!
# Basic Mespotine-RLE (`Comp_Bit_List`, Encoding, Decoding, and Optimality)

This module formalizes Sections 2.1–2.4 of Meo Mespotine, *Mespotine-RLE-basic v0.9 - An
overhead-reduced and improved Run-Length-Encoding Method* (`arXiv:1501.05542`, `paper.md:67-192`).

## Main definitions

- `Papers.arxiv_1501_05542.basicRunDelta`: per-run counter update implementing Rules (a), (b),
  and (c) (`paper.md:95-97`).
- `Papers.arxiv_1501_05542.basicCounter`: per-symbol net byte savings counter (`paper.md:93-107`).
- `Papers.arxiv_1501_05542.basicCompBitList`: optimal `Comp_Bit_List` setting bit `c` to `true`
  iff `0 < basicCounter s c` (`paper.md:109`).
- `Papers.arxiv_1501_05542.encodeBasicPayload` / `decodeBasicPayload`: untagged `(run_value, run)`
  encoder and decoder driven by any `bitList : α → Bool` (`paper.md:139-192`).
- `Papers.arxiv_1501_05542.totalBasicSavings`: total positive savings across all compressible
  symbols.

## Main results

- `Papers.arxiv_1501_05542.basicCounter_eq_count_sub_two_mul_runs`:
  `basicCounter s c = s.count c - 2 * numRunsOf s c`.
- `Papers.arxiv_1501_05542.decodeBasicPayload_encodeBasicPayload`: lossless round-trip for every
  bit-list `bitList : α → Bool` (`paper.md:17-18, 169-191`).
- `Papers.arxiv_1501_05542.length_encodeBasicPayload_optimal`: `basicCompBitList s` minimizes
  encoded payload length among all bit-lists `bitList : α → Bool`.
- `Papers.arxiv_1501_05542.length_encodeBasicPayload_le_length`: optimal payload never exceeds
  raw input length (`paper.md:18, 162-163`).
- `Papers.arxiv_1501_05542.length_encodeBasicPayload_le_standardRLE`: optimal payload never
  exceeds Standard RLE length.
- `Papers.arxiv_1501_05542.basicTotalBytes_lt_iff_savings_ge_33`: for a 256-symbol ASCII
  alphabet (32-byte `Comp_Bit_List`), strict compression occurs iff at least 33 bytes are saved
  (`paper.md:165`).
-/

public section

namespace Papers.arxiv_1501_05542

section BasicMespotineCore

variable {α : Type*}

/-- Per-run counter increment implementing Rules (a), (b), and (c) (`paper.md:95-97`):
- Rule (a): length `3 + x` adds `1 + x`;
- Rule (b): length `2` adds `0`;
- Rule (c): length `1` subtracts `1`. -/
@[expose] def basicRunDelta : ℕ → ℤ
  | 0 => 0
  | 1 => -1
  | 2 => 0
  | n + 3 => (n : ℤ) + 1

/-- For every positive run length `n ≥ 1`, Rules (a)–(c) unify to `(n : ℤ) - 2`. -/
theorem basicRunDelta_eq {n : ℕ} (hn : 1 ≤ n) : basicRunDelta n = (n : ℤ) - 2 := by
  match n with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    simp only [basicRunDelta]
    omega

/-- Encode a single run `(c, n)` under `bitList`: emit `[enc c, n]` if `bitList c` is `true`,
otherwise emit `n` raw copies of `enc c` (`paper.md:141`). -/
@[expose] def encodeBasicRun (enc : α → ℕ) (bitList : α → Bool) (c : α) (n : ℕ) : List ℕ :=
  if bitList c then [enc c, n] else List.replicate n (enc c)

/-- Encode a run list under basic Mespotine-RLE into an untagged `List ℕ` stream. -/
@[expose] def encodeBasicRuns (enc : α → ℕ) (bitList : α → Bool) : List (α × ℕ) → List ℕ
  | [] => []
  | (c, n) :: rs => encodeBasicRun enc bitList c n ++ encodeBasicRuns enc bitList rs

/-- Decode an untagged `List ℕ` basic Mespotine-RLE payload using `bitList` (`paper.md:169-174`). -/
@[expose] def decodeBasicPayload (dec : ℕ → Option α) (bitList : α → Bool) :
    List ℕ → Option (List α)
  | [] => some []
  | code :: rest =>
    match dec code with
    | none => none
    | some c =>
      if bitList c then
        match rest with
        | [] => none
        | n :: tail =>
          match decodeBasicPayload dec bitList tail with
          | none => none
          | some out => some (List.replicate n c ++ out)
      else
        match decodeBasicPayload dec bitList rest with
        | none => none
        | some out => some (c :: out)

@[simp]
theorem encodeBasicRuns_nil (enc : α → ℕ) (bitList : α → Bool) :
    encodeBasicRuns enc bitList [] = [] := rfl

@[simp]
theorem encodeBasicRuns_cons (enc : α → ℕ) (bitList : α → Bool) (c : α) (n : ℕ)
    (rs : List (α × ℕ)) :
    encodeBasicRuns enc bitList ((c, n) :: rs) =
      encodeBasicRun enc bitList c n ++ encodeBasicRuns enc bitList rs := rfl

@[simp]
theorem decodeBasicPayload_nil (dec : ℕ → Option α) (bitList : α → Bool) :
    decodeBasicPayload dec bitList [] = some [] := rfl

/-- Length of `encodeBasicRun enc bitList c n`. -/
@[simp]
theorem length_encodeBasicRun (enc : α → ℕ) (bitList : α → Bool) (c : α) (n : ℕ) :
    (encodeBasicRun enc bitList c n).length = if bitList c then 2 else n := by
  unfold encodeBasicRun
  cases bitList c <;> simp

private theorem length_encodeBasicRuns (enc : α → ℕ) (bitList : α → Bool) (rs : List (α × ℕ)) :
    (encodeBasicRuns enc bitList rs).length =
      (rs.map fun p ↦ if bitList p.1 then 2 else p.2).sum := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [encodeBasicRuns_cons, List.length_append, length_encodeBasicRun, ih, List.map_cons,
      List.sum_cons]

private theorem decodeBasicPayload_replicate_false {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) {bitList : α → Bool} {c : α} (hfalse : bitList c = false)
    (n : ℕ) (rest : List ℕ) :
    decodeBasicPayload dec bitList (List.replicate n (enc c) ++ rest) =
      match decodeBasicPayload dec bitList rest with
      | none => none
      | some out => some (List.replicate n c ++ out) := by
  induction n with
  | zero =>
    cases h : decodeBasicPayload dec bitList rest <;> simp [h]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeBasicPayload, hdec, hfalse,
      Bool.false_eq_true, ↓reduceIte, ih]
    cases decodeBasicPayload dec bitList rest <;> rfl

private theorem decodeBasicPayload_encodeBasicRuns {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (bitList : α → Bool) (rs : List (α × ℕ)) :
    decodeBasicPayload dec bitList (encodeBasicRuns enc bitList rs) = some (expandRuns rs) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [encodeBasicRuns_cons, encodeBasicRun, expandRuns_cons]
    cases hbit : bitList c with
    | true =>
      simp only [↓reduceIte, List.cons_append, List.nil_append, decodeBasicPayload, hdec, hbit, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [decodeBasicPayload_replicate_false hdec hbit n, ih]

end BasicMespotineCore

section BasicMespotine

variable {α : Type*} [DecidableEq α]

/-- Net symbol savings counter for character `c` in `s` under basic Mespotine-RLE
(`paper.md:93-107`). -/
@[expose] def basicCounter (s : List α) (c : α) : ℤ :=
  (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦ basicRunDelta p.2).sum

/-- Optimal `Comp_Bit_List` for basic Mespotine-RLE (`paper.md:109`): sets bit `c` to `true` iff
`basicCounter s c > 0`. -/
@[expose] def basicCompBitList (s : List α) (c : α) : Bool :=
  decide (0 < basicCounter s c)

/-- Basic Mespotine-RLE payload encoder (`paper.md:139-142`): emits `[enc c, n]` for runs of
symbols with `bitList c = true`, and raw symbols without run counts otherwise. -/
@[expose] def encodeBasicPayload (enc : α → ℕ) (bitList : α → Bool) (s : List α) : List ℕ :=
  encodeBasicRuns enc bitList (runs s)

/-- Total positive savings achievable across all symbols of a finite alphabet. -/
@[expose] def totalBasicSavings [Fintype α] (s : List α) : ℕ :=
  ∑ c : α, if 0 < basicCounter s c then (basicCounter s c).toNat else 0

/-- Total bit size of basic Mespotine-RLE over a finite alphabet `α` with `w`-bit characters
(the `Comp_Bit_List` occupies `Fintype.card α` bits). -/
@[expose] def basicTotalBits [Fintype α] (w : ℕ) (enc : α → ℕ) (s : List α) : ℕ :=
  Fintype.card α + w * (encodeBasicPayload enc (basicCompBitList s) s).length

/-- Exact formula for `basicCounter`: `basicCounter s c = s.count c - 2 * numRunsOf s c`. -/
theorem basicCounter_eq_count_sub_two_mul_runs (s : List α) (c : α) :
    basicCounter s c = (s.count c : ℤ) - 2 * (numRunsOf s c : ℤ) := by
  unfold basicCounter
  rw [numRunsOf_eq_filter_length, ← sum_filter_runs_snd_eq_count s c]
  have hpos : ∀ p ∈ (runs s).filter fun p ↦ decide (p.1 = c), 1 ≤ p.2 := by
    intro p hp
    exact one_le_of_mem_runs (List.mem_of_mem_filter hp)
  generalize (runs s).filter (fun p ↦ decide (p.1 = c)) = l at hpos
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hp : 1 ≤ p.2 := hpos p (by simp)
    rw [basicRunDelta_eq hp, ih (fun q hq ↦ hpos q (by simp [hq]))]
    omega

/-- Rule 1 (`paper.md:104`): `basicCounter s c > 0` iff RLE strictly reduces symbol `c`'s cost. -/
theorem basicCounter_pos_iff (s : List α) (c : α) :
    0 < basicCounter s c ↔ 2 * numRunsOf s c < s.count c := by
  rw [basicCounter_eq_count_sub_two_mul_runs]
  omega

/-- Rule 2 (`paper.md:105`): `basicCounter s c = 0` iff RLE leaves symbol `c`'s cost unchanged. -/
theorem basicCounter_zero_iff (s : List α) (c : α) :
    basicCounter s c = 0 ↔ 2 * numRunsOf s c = s.count c := by
  rw [basicCounter_eq_count_sub_two_mul_runs]
  omega

/-- Rule 3 (`paper.md:106`): `basicCounter s c < 0` iff RLE strictly increases symbol `c`'s cost. -/
theorem basicCounter_neg_iff (s : List α) (c : α) :
    basicCounter s c < 0 ↔ s.count c < 2 * numRunsOf s c := by
  rw [basicCounter_eq_count_sub_two_mul_runs]
  omega

/-- Basic Mespotine-RLE is lossless for EVERY bit-list `bitList : α → Bool`
(`paper.md:17, 169-191`). -/
theorem decodeBasicPayload_encodeBasicPayload {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (bitList : α → Bool) (s : List α) :
    decodeBasicPayload dec bitList (encodeBasicPayload enc bitList s) = some s := by
  unfold encodeBasicPayload
  rw [decodeBasicPayload_encodeBasicRuns hdec, expandRuns_runs]

private theorem sum_filter_basic_cost (bitList : α → Bool) (s : List α) (c : α) :
    (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦
      if bitList p.1 then 2 else p.2).sum =
      if bitList c then 2 * numRunsOf s c else s.count c := by
  rw [numRunsOf_eq_filter_length, ← sum_filter_runs_snd_eq_count s c]
  have hmem : ∀ p ∈ (runs s).filter fun p ↦ decide (p.1 = c), p.1 = c := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  generalize (runs s).filter (fun p ↦ decide (p.1 = c)) = l at hmem
  cases hbit : bitList c with
  | true =>
    simp only [↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = c := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, ↓reduceIte, List.length_cons]
      rw [ih (fun q hq ↦ hmem q (by simp [hq]))]
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = c := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun q hq ↦ hmem q (by simp [hq]))]

/-- Exact per-symbol decomposition of basic Mespotine-RLE payload length over `s.toFinset`
(valid for arbitrary, possibly infinite alphabets `α`). -/
theorem length_encodeBasicPayload_toFinset (enc : α → ℕ) (bitList : α → Bool) (s : List α) :
    (encodeBasicPayload enc bitList s).length =
      ∑ c ∈ s.toFinset, if bitList c then 2 * numRunsOf s c else s.count c := by
  unfold encodeBasicPayload
  rw [length_encodeBasicRuns, sum_runs_eq_sum_toFinset]
  exact Finset.sum_congr rfl fun c _ ↦ sum_filter_basic_cost bitList s c

/-- Exact per-symbol decomposition of basic Mespotine-RLE payload length over a finite alphabet. -/
theorem length_encodeBasicPayload [Fintype α] (enc : α → ℕ) (bitList : α → Bool) (s : List α) :
    (encodeBasicPayload enc bitList s).length =
      ∑ c : α, if bitList c then 2 * numRunsOf s c else s.count c := by
  unfold encodeBasicPayload
  rw [length_encodeBasicRuns, sum_runs_eq_sum_univ]
  exact Finset.sum_congr rfl fun c _ ↦ sum_filter_basic_cost bitList s c

/-- Exact net savings of basic Mespotine-RLE payload for any `bitList` (`paper.md:103-107`). -/
theorem basicPayload_savings_eq [Fintype α] (enc : α → ℕ) (bitList : α → Bool) (s : List α) :
    (s.length : ℤ) - ((encodeBasicPayload enc bitList s).length : ℤ) =
      ∑ c : α, if bitList c then basicCounter s c else 0 := by
  rw [length_eq_sum_count s, length_encodeBasicPayload, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  cases bitList c with
  | true =>
    simp only [↓reduceIte, basicCounter_eq_count_sub_two_mul_runs]
    omega
  | false =>
    simp

/-- Exact payload length under `basicCompBitList` in terms of `totalBasicSavings`:
`s.length = payload.length + totalBasicSavings s`. -/
theorem length_eq_basicPayload_add_savings [Fintype α] (enc : α → ℕ) (s : List α) :
    s.length = (encodeBasicPayload enc (basicCompBitList s) s).length + totalBasicSavings s := by
  have h := basicPayload_savings_eq enc (basicCompBitList s) s
  have htot : (totalBasicSavings s : ℤ) =
      ∑ c : α, if basicCompBitList s c then basicCounter s c else 0 := by
    unfold totalBasicSavings basicCompBitList
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : 0 < basicCounter s c
    · simp only [hc, ↓reduceIte, decide_true]
      exact Int.toNat_of_nonneg (by omega)
    · simp [hc]
  omega

/-- Global optimality: `basicCompBitList s` minimizes the encoded payload length among ALL
bit-lists `bitList : α → Bool` (for any decidable alphabet `α`). -/
theorem length_encodeBasicPayload_optimal (enc : α → ℕ) (bitList : α → Bool) (s : List α) :
    (encodeBasicPayload enc (basicCompBitList s) s).length ≤
      (encodeBasicPayload enc bitList s).length := by
  rw [length_encodeBasicPayload_toFinset, length_encodeBasicPayload_toFinset]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  unfold basicCompBitList
  by_cases hc : 0 < basicCounter s c
  · have hlt : 2 * numRunsOf s c < s.count c := (basicCounter_pos_iff s c).mp hc
    simp only [decide_eq_true hc, ↓reduceIte]
    cases bitList c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hlt.le
    · simp only [↓reduceIte]; exact le_refl _
  · have hge : s.count c ≤ 2 * numRunsOf s c := by
      rw [basicCounter_eq_count_sub_two_mul_runs] at hc
      omega
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    cases bitList c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
    · simp only [↓reduceIte]; exact hge

/-- Zero payload expansion (`paper.md:18, 162-163`): the optimal basic Mespotine-RLE payload never
exceeds the raw input length. -/
theorem length_encodeBasicPayload_le_length (enc : α → ℕ) (s : List α) :
    (encodeBasicPayload enc (basicCompBitList s) s).length ≤ s.length := by
  have h := length_encodeBasicPayload_optimal enc (fun _ ↦ false) s
  have hraw : (encodeBasicPayload enc (fun _ ↦ false) s).length = s.length := by
    rw [length_encodeBasicPayload_toFinset, length_eq_sum_toFinset_count s]
    simp
  omega

/-- Optimal basic Mespotine-RLE payload never exceeds Standard RLE length. -/
theorem length_encodeBasicPayload_le_standardRLE (enc : α → ℕ) (s : List α) :
    (encodeBasicPayload enc (basicCompBitList s) s).length ≤ (standardRLEEncode enc s).length := by
  have h := length_encodeBasicPayload_optimal enc (fun _ ↦ true) s
  have hstd :
      (encodeBasicPayload enc (fun _ ↦ true) s).length = (standardRLEEncode enc s).length := by
    rw [length_encodeBasicPayload_toFinset, length_standardRLEEncode,
      length_runs_eq_sum_toFinset_numRunsOf]
    simp [Finset.mul_sum]
  omega

/-- Worst-case total bit-size bound (`paper.md:18, 163`): including the `Comp_Bit_List` header of
`Fintype.card α` bits, basic Mespotine-RLE adds at most `Fintype.card α` bits over raw data. -/
theorem basicTotalBits_le_raw_add_card [Fintype α] (w : ℕ) (enc : α → ℕ) (s : List α) :
    basicTotalBits w enc s ≤ w * s.length + Fintype.card α := by
  unfold basicTotalBits
  have h := length_encodeBasicPayload_le_length enc s
  have hw : w * (encodeBasicPayload enc (basicCompBitList s) s).length ≤ w * s.length :=
    Nat.mul_le_mul_left w h
  omega

/-- Including the `Comp_Bit_List` header, basic Mespotine-RLE uses at most `Fintype.card α` more
bits than Standard RLE (and strictly fewer whenever avoided uncompressible runs save more than
`Fintype.card α` bits). -/
theorem basicTotalBits_le_standardRLE_add_card [Fintype α] (w : ℕ) (enc : α → ℕ) (s : List α) :
    basicTotalBits w enc s ≤ w * (standardRLEEncode enc s).length + Fintype.card α := by
  unfold basicTotalBits
  have h := length_encodeBasicPayload_le_standardRLE enc s
  have hw : w * (encodeBasicPayload enc (basicCompBitList s) s).length ≤
      w * (standardRLEEncode enc s).length := Nat.mul_le_mul_left w h
  omega

/-- 32-byte worst-case overhead for a 256-symbol ASCII alphabet (`paper.md:18, 163`). -/
theorem basicTotalBytes_le_raw_add_32 (s : List (Fin 256)) :
    32 + (encodeBasicPayload Fin.val (basicCompBitList s) s).length ≤ s.length + 32 := by
  have h := length_encodeBasicPayload_le_length Fin.val s
  omega

/-- 33-byte compression threshold (`paper.md:165`): for a 256-symbol ASCII alphabet (32-byte
`Comp_Bit_List`), total encoded byte size is strictly smaller than `s.length` if and only if
`totalBasicSavings s ≥ 33`. -/
theorem basicTotalBytes_lt_iff_savings_ge_33 (s : List (Fin 256)) :
    32 + (encodeBasicPayload Fin.val (basicCompBitList s) s).length < s.length ↔
      33 ≤ totalBasicSavings s := by
  have h := length_eq_basicPayload_add_savings Fin.val s
  omega

end BasicMespotine

end Papers.arxiv_1501_05542
