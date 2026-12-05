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

public import Papers.arxiv_1501_05542.BasicMespotine
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum

/-!
# Byte-Level Long-Run Mespotine-RLE, File Format, and Section 2.5 Rule a.1 Analysis

This module formalizes the byte-level `long_run` escape mechanism (Section 2.5, `paper.md:193-230`),
the 0–255 implementation scheme and binary file format `[Comp_Bit_List] ++ [Encoded Data]`
(Section 3, `paper.md:257-308`), the worst-case 32-byte overhead bound and savings over bounded
Standard RLE (Section 4, `paper.md:309-316, 474`), and a formal analysis of Rule a.1
(`paper.md:221-223`) with compiling counterexamples and its exact repair.

## Main definitions

- `Papers.arxiv_1501_05542.packCompBitList` / `unpackCompBitList`: exact 32-byte serialization of
  the 256-bit `Comp_Bit_List` into `List (Fin 256)`.
- `Papers.arxiv_1501_05542.encodeLongRunLen` / `decodeLongRunLen`: parameterized byte-level escape
  run-length codec covering both Section 2.5 (`chunk = 255`, 1-indexed 1–256 shifted to 0–255) and
  Section 3 (`chunk = 254`, 0-indexed 1–254 with escape byte 255).
- `Papers.arxiv_1501_05542.encodeBytePayload` / `decodeBytePayload`: untagged `List (Fin 256)`
  payload codec driven by any `bitList : Fin 256 → Bool`.
- `Papers.arxiv_1501_05542.exactLongRunCounter` / `optimalLongRunBitList`: exact net byte savings
  accounting for each full escape byte `⌊(ℓ - 1) / chunk⌋`.
- `Papers.arxiv_1501_05542.encodeByteFile` / `decodeByteFile`: full `[Comp_Bit_List] ++ payload`
  binary file format (`paper.md:296-307`).
- `Papers.arxiv_1501_05542.paperRuleA1Counter` / `paperRuleA1DivCounter`: rational formalizations
  of the source paper's literal Rule a.1 (`paper.md:221-223`).

## Main results

- `Papers.arxiv_1501_05542.unpackCompBitList_pack_append`: exact 32-byte header round-trip.
- `Papers.arxiv_1501_05542.decodeByteFile_encodeByteFile`: lossless round-trip for every byte
  stream `s : List (Fin 256)`.
- `Papers.arxiv_1501_05542.length_encodeBytePayload_optimal`: `optimalLongRunBitList` minimizes
  encoded payload length among all `2^256` bit-lists.
- `Papers.arxiv_1501_05542.length_encodeByteFile_le`: unconditional 32-byte worst-case overhead
  bound `(encodeByteFile chunk h1 h2 s).length ≤ s.length + 32` (`paper.md:18, 315, 474`).
- `Papers.arxiv_1501_05542.length_encodeByteFile_eq_add_32_of_isChain`: tightness of the 32-byte
  bound on every adjacent-distinct byte stream.
- `Papers.arxiv_1501_05542.longRun_saves_one_byte_per_extra_chunk`: savings of 1 byte (8 bits) per
  long-run continuation chunk relative to bounded Standard RLE (`paper.md:313`).
- `Papers.arxiv_1501_05542.paperRuleA1Counter_ne_exactSavings` and
  `Papers.arxiv_1501_05542.paperRuleA1_violates_overhead_bound`: formal disproofs showing that
  subtracting `1/256` per multiple of `256` neither equals exact byte savings nor preserves the
  32-byte worst-case overhead bound.
-/

public section

namespace Papers.arxiv_1501_05542

section BitListPacking

/-- Pack 8 bits (LSB-first) into a single byte `Fin 256`. -/
@[expose] def packByte8 (b : Fin 8 → Bool) : Fin 256 :=
  ⟨∑ k : Fin 8, if b k then 2 ^ k.val else 0, by
    have hle : (∑ k : Fin 8, if b k then 2 ^ k.val else 0) ≤ ∑ k : Fin 8, 2 ^ k.val :=
      Finset.sum_le_sum fun k _ ↦ by cases b k <;> simp
    have hsum : (∑ k : Fin 8, 2 ^ k.val) = 255 := by decide
    omega⟩

/-- Extract bit `k : Fin 8` from byte `x : Fin 256`. -/
@[expose] def unpackByte8 (x : Fin 256) (k : Fin 8) : Bool :=
  decide (x.val.testBit k.val)

private theorem sum_pow_two_lt (t : ℕ) : (∑ k : Fin t, 2 ^ k.val) < 2 ^ t := by
  induction t with
  | zero => simp
  | succ r ihr =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    omega

private theorem testBit_sum_pow_two_aux (n : ℕ) (f : Fin n → Bool) (j : ℕ) (hj : j < n) :
    (∑ k : Fin n, if f k then 2 ^ k.val else 0).testBit j = f ⟨j, hj⟩ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ k : Fin m, if f k.castSucc then 2 ^ k.val else 0) < 2 ^ m := by
      have h1 : (∑ k : Fin m, if f k.castSucc then 2 ^ k.val else 0) ≤
          ∑ k : Fin m, 2 ^ k.val :=
        Finset.sum_le_sum fun k _ ↦ by cases f k.castSucc <;> simp
      exact Nat.lt_of_le_of_lt h1 (sum_pow_two_lt m)
    by_cases hjm : j < m
    · have hdiv : ((∑ k : Fin m, if f k.castSucc then 2 ^ k.val else 0) +
          (if f (Fin.last m) then 2 ^ m else 0)) / 2 ^ j =
          (∑ k : Fin m, if f k.castSucc then 2 ^ k.val else 0) / 2 ^ j +
          (if f (Fin.last m) then 2 ^ (m - j) else 0) := by
        cases f (Fin.last m) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjm)]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      have hmod : (if f (Fin.last m) then 2 ^ (m - j) else 0) % 2 = 0 := by
        cases f (Fin.last m) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hpos : 1 ≤ m - j := by omega
          have hpow : 2 ^ (m - j) = 2 * 2 ^ (m - j - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_mod_right]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv,
        Nat.one_and_eq_mod_two]
      rw [Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod]
      have hrec := ih (fun k ↦ f k.castSucc) hjm
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at hrec
      simpa [Fin.castSucc] using hrec
    · have hjeq : j = m := by omega
      have hfin : (⟨j, hj⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjeq
      rw [hfin]
      subst hjeq
      simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two]
      cases hfl : f (Fin.last j) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hlt]
        rfl
      | true =>
        simp only [↓reduceIte]
        have hdiv : ((∑ k : Fin j, if f k.castSucc then 2 ^ k.val else 0) + 2 ^ j) / 2 ^ j = 1 := by
          have h := Nat.add_div_right (∑ k : Fin j, if f k.castSucc then 2 ^ k.val else 0)
            (Nat.two_pow_pos j)
          rw [Nat.div_eq_of_lt hlt, Nat.zero_add] at h
          exact h
        rw [hdiv]
        rfl

/-- Unpacking a packed byte recovers every bit identically. -/
theorem unpackByte8_packByte8 (b : Fin 8 → Bool) (k : Fin 8) :
    unpackByte8 (packByte8 b) k = b k := by
  unfold unpackByte8 packByte8
  simp only [testBit_sum_pow_two_aux 8 b k.val k.isLt, Fin.eta]
  cases b k <;> rfl

/-- Pack a 256-bit `Comp_Bit_List` (`Fin 256 → Bool`) into exactly 32 bytes (`paper.md:18,137`). -/
@[expose] def packCompBitList (bitList : Fin 256 → Bool) : List (Fin 256) :=
  List.ofFn fun j : Fin 32 ↦ packByte8 fun k : Fin 8 ↦ bitList ⟨8 * j.val + k.val, by omega⟩

/-- Unpack the leading 32 bytes of a byte stream into a 256-bit `Comp_Bit_List` and the remaining
payload bytes (`paper.md:296-300`). -/
@[expose] def unpackCompBitList (stream : List (Fin 256)) :
    Option ((Fin 256 → Bool) × List (Fin 256)) :=
  if h : 32 ≤ stream.length then
    let hdr := stream.take 32
    let rest := stream.drop 32
    let bitList : Fin 256 → Bool := fun c ↦
      unpackByte8 (hdr[c.val / 8]'(by rw [List.length_take]; omega)) ⟨c.val % 8, by omega⟩
    some (bitList, rest)
  else
    none

/-- A packed `Comp_Bit_List` for the 256-symbol ASCII alphabet occupies exactly 32 bytes
(`paper.md:18, 137`). -/
@[simp]
theorem length_packCompBitList (bitList : Fin 256 → Bool) :
    (packCompBitList bitList).length = 32 := by
  simp [packCompBitList]

/-- Unpacking `packCompBitList bitList ++ payload` recovers `(bitList, payload)` identically. -/
theorem unpackCompBitList_pack_append (bitList : Fin 256 → Bool) (payload : List (Fin 256)) :
    unpackCompBitList (packCompBitList bitList ++ payload) = some (bitList, payload) := by
  unfold unpackCompBitList
  have hlen : 32 ≤ (packCompBitList bitList ++ payload).length := by
    simp
  simp only [hlen, ↓reduceDIte]
  have htake : (packCompBitList bitList ++ payload).take 32 = packCompBitList bitList := by
    rw [List.take_left' (length_packCompBitList bitList)]
  have hdrop : (packCompBitList bitList ++ payload).drop 32 = payload := by
    rw [List.drop_left' (length_packCompBitList bitList)]
  simp only [htake, hdrop, Option.some.injEq, Prod.mk.injEq, and_true]
  funext c
  have hget : (packCompBitList bitList)[c.val / 8]'(by rw [length_packCompBitList]; omega) =
      packByte8 (fun k : Fin 8 ↦ bitList ⟨8 * (c.val / 8) + k.val, by omega⟩) := by
    simp only [packCompBitList, List.getElem_ofFn]
  rw [hget, unpackByte8_packByte8]
  congr 1
  ext
  dsimp only
  omega

end BitListPacking

section LongRunByteCodec

/-- Encode a positive run length `n ≥ 1` into byte sequence of `Fin 256` using chunk size `chunk`
(`1 ≤ chunk ≤ 255`):
- Section 2.5 (`chunk = 255`): normal run `r ∈ [1, 255]` encodes as byte `r - 1 ∈ [0, 254]`
  (representing 1-indexed `1..255`), and escape byte `255` (1-indexed `256`) adds `255` and
  continues.
- Section 3 (`chunk = 254`): normal run `r ∈ [1, 254]` encodes as byte `r ∈ [1, 254]`, and escape
  byte `255` adds `254` and continues. -/
@[expose] def encodeLongRunLen (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255) :
    ℕ → List (Fin 256)
  | 0 => []
  | n + 1 =>
    if hle : n + 1 ≤ chunk then
      [⟨n + (255 - chunk), by omega⟩]
    else
      ⟨255, by omega⟩ :: encodeLongRunLen chunk h1 h2 (n + 1 - chunk)
termination_by n => n
decreasing_by omega

/-- Decode one byte-level `long_run` length sequence under chunk size `chunk` (`1 ≤ chunk ≤ 255`),
returning `(decoded_run_length, remaining_stream)`. -/
@[expose] def decodeLongRunLen (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255) :
    List (Fin 256) → Option (ℕ × List (Fin 256))
  | [] => none
  | b :: rest =>
    if b.val = 255 then
      match decodeLongRunLen chunk h1 h2 rest with
      | none => none
      | some (m, tail) => some (chunk + m, tail)
    else if 255 - chunk ≤ b.val then
      some (b.val + 1 - (255 - chunk), rest)
    else
      none

/-- Exact round-trip for a single byte-level `long_run` length `n ≥ 1`. -/
theorem decodeLongRunLen_encodeLongRunLen {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {n : ℕ} (hn : 1 ≤ n) (rest : List (Fin 256)) :
    decodeLongRunLen chunk h1 h2 (encodeLongRunLen chunk h1 h2 n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [encodeLongRunLen]
      by_cases hle : m + 1 ≤ chunk
      · simp only [hle, ↓reduceDIte, List.singleton_append, decodeLongRunLen]
        have hne : m + (255 - chunk) ≠ 255 := by omega
        have hlo : 255 - chunk ≤ m + (255 - chunk) := by omega
        simp only [hne, ↓reduceIte, hlo, Option.some.injEq, Prod.mk.injEq, and_true]
        omega
      · simp only [hle, ↓reduceDIte, List.cons_append, decodeLongRunLen, ↓reduceIte]
        have hpos : 1 ≤ m + 1 - chunk := by omega
        rw [ih (m + 1 - chunk) (by omega) hpos]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        omega

/-- Exact byte length of `encodeLongRunLen chunk h1 h2 n` for `n ≥ 1`: `1 + (n - 1) / chunk`. -/
theorem length_encodeLongRunLen {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {n : ℕ} (hn : 1 ≤ n) :
    (encodeLongRunLen chunk h1 h2 n).length = 1 + (n - 1) / chunk := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [encodeLongRunLen]
      by_cases hle : m + 1 ≤ chunk
      · simp only [hle, ↓reduceDIte, List.length_singleton]
        have hdiv : m / chunk = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      · simp only [hle, ↓reduceDIte, List.length_cons]
        have hpos : 1 ≤ m + 1 - chunk := by omega
        rw [ih (m + 1 - chunk) (by omega) hpos]
        have hdiv : (m + 1 - 1) / chunk = (m + 1 - chunk - 1) / chunk + 1 := by
          have hEq : m + 1 - 1 = m + 1 - chunk - 1 + chunk := by omega
          rw [hEq, Nat.add_div_right _ h1]
        omega

/-- Single-chunk byte encoding under `chunk = 255` when `1 ≤ n ≤ 255`. -/
theorem encodeLongRunLen_255_le {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 255) :
    encodeLongRunLen 255 (by omega) (by omega) n = [⟨n - 1, by omega⟩] := by
  cases n with
  | zero => omega
  | succ m =>
    rw [encodeLongRunLen]
    simp only [h2, ↓reduceDIte]
    rfl

/-- Multi-chunk byte encoding step under `chunk = 255` when `255 < n`. -/
theorem encodeLongRunLen_255_gt {n : ℕ} (hgt : 255 < n) :
    encodeLongRunLen 255 (by omega) (by omega) n =
      ⟨255, by omega⟩ :: encodeLongRunLen 255 (by omega) (by omega) (n - 255) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [encodeLongRunLen]
    have hnot : ¬ (m + 1 ≤ 255) := by omega
    simp only [hnot, ↓reduceDIte]

/-- Encode a single byte run `(c, n)` under `bitList` and chunk size `chunk` (`paper.md:224`). -/
@[expose] def encodeByteRun (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (c : Fin 256) (n : ℕ) : List (Fin 256) :=
  if bitList c then c :: encodeLongRunLen chunk h1 h2 n else List.replicate n c

/-- Byte-run encoding equation when `bitList c = true`. -/
theorem encodeByteRun_of_true {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {bitList : Fin 256 → Bool} {c : Fin 256} (hc : bitList c = true) (n : ℕ) :
    encodeByteRun chunk h1 h2 bitList c n = c :: encodeLongRunLen chunk h1 h2 n := by
  simp [encodeByteRun, hc]

/-- Byte-run encoding equation when `bitList c = false`. -/
theorem encodeByteRun_of_false {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {bitList : Fin 256 → Bool} {c : Fin 256} (hc : bitList c = false) (n : ℕ) :
    encodeByteRun chunk h1 h2 bitList c n = List.replicate n c := by
  simp [encodeByteRun, hc]

/-- Encode a run list into an untagged `List (Fin 256)` byte payload. -/
@[expose] def encodeByteRuns (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) : List (Fin 256 × ℕ) → List (Fin 256)
  | [] => []
  | (c, n) :: rs =>
    encodeByteRun chunk h1 h2 bitList c n ++ encodeByteRuns chunk h1 h2 bitList rs

@[simp]
theorem encodeByteRuns_nil (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) :
    encodeByteRuns chunk h1 h2 bitList [] = [] := rfl

@[simp]
theorem encodeByteRuns_cons (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (c : Fin 256) (n : ℕ) (rs : List (Fin 256 × ℕ)) :
    encodeByteRuns chunk h1 h2 bitList ((c, n) :: rs) =
      encodeByteRun chunk h1 h2 bitList c n ++ encodeByteRuns chunk h1 h2 bitList rs := rfl

/-- Untagged byte-level Mespotine-RLE payload encoder (`paper.md:224, 296-307`). -/
@[expose] def encodeBytePayload (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (s : List (Fin 256)) : List (Fin 256) :=
  encodeByteRuns chunk h1 h2 bitList (runs s)

/-- Expansion of `encodeBytePayload` in terms of `encodeByteRuns` on `runs s`. -/
theorem encodeBytePayload_eq_encodeByteRuns (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (s : List (Fin 256)) :
    encodeBytePayload chunk h1 h2 bitList s = encodeByteRuns chunk h1 h2 bitList (runs s) := rfl

/-- A successful byte-level `long_run` length decode strictly decreases remaining length. -/
theorem length_lt_of_decodeLongRunLen_eq_some {chunk : ℕ} (h1 : 1 ≤ chunk)
    (h2 : chunk ≤ 255) {xs tail : List (Fin 256)} {n : ℕ}
    (h : decodeLongRunLen chunk h1 h2 xs = some (n, tail)) :
    tail.length < xs.length := by
  induction xs generalizing n tail with
  | nil => simp [decodeLongRunLen] at h
  | cons b rest ih =>
    simp only [decodeLongRunLen] at h
    by_cases h255 : b.val = 255
    · simp only [h255, ↓reduceIte] at h
      cases hrec : decodeLongRunLen chunk h1 h2 rest with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨m, tl⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hlt := ih hrec
        simp only [List.length_cons]
        omega
    · simp only [h255, ↓reduceIte] at h
      by_cases hlo : 255 - chunk ≤ b.val
      · simp only [hlo, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp
      · simp [hlo] at h

/-- Untagged byte-level Mespotine-RLE payload decoder (`paper.md:226, 286-293`). -/
@[expose] def decodeBytePayload (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) : List (Fin 256) → Option (List (Fin 256))
  | [] => some []
  | c :: rest =>
    if bitList c then
      match h : decodeLongRunLen chunk h1 h2 rest with
      | none => none
      | some (n, tail) =>
        have hterm : tail.length < (c :: rest).length := by
          have hlt := length_lt_of_decodeLongRunLen_eq_some h1 h2 h
          simp only [List.length_cons]
          omega
        match decodeBytePayload chunk h1 h2 bitList tail with
        | none => none
        | some out => some (List.replicate n c ++ out)
    else
      match decodeBytePayload chunk h1 h2 bitList rest with
      | none => none
      | some out => some (c :: out)
termination_by l => l.length

private theorem decodeBytePayload_replicate_false {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {bitList : Fin 256 → Bool} {c : Fin 256} (hfalse : bitList c = false) (n : ℕ)
    (rest : List (Fin 256)) :
    decodeBytePayload chunk h1 h2 bitList (List.replicate n c ++ rest) =
      match decodeBytePayload chunk h1 h2 bitList rest with
      | none => none
      | some out => some (List.replicate n c ++ out) := by
  induction n with
  | zero =>
    cases h : decodeBytePayload chunk h1 h2 bitList rest <;> simp [h]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decodeBytePayload]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih]
    cases decodeBytePayload chunk h1 h2 bitList rest <;> rfl

private theorem decodeBytePayload_encodeByteRuns {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) {rs : List (Fin 256 × ℕ)} (hpos : ∀ p ∈ rs, 1 ≤ p.2) :
    decodeBytePayload chunk h1 h2 bitList (encodeByteRuns chunk h1 h2 bitList rs) =
      some (expandRuns rs) := by
  induction rs with
  | nil =>
    rw [encodeByteRuns, decodeBytePayload]
    rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    have hn : 1 ≤ n := hpos (c, n) (by simp)
    have htail := ih (fun q hq ↦ hpos q (by simp [hq]))
    simp only [encodeByteRuns, encodeByteRun, expandRuns_cons]
    cases hbit : bitList c with
    | true =>
      simp only [↓reduceIte, List.cons_append]
      rw [decodeBytePayload]
      simp only [hbit, ↓reduceIte]
      have hlen := decodeLongRunLen_encodeLongRunLen h1 h2 hn
        (encodeByteRuns chunk h1 h2 bitList rs)
      split
      · rename_i hnone
        rw [hlen] at hnone
        cases hnone
      · rename_i m tail hsome
        rw [hlen, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        rw [htail]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [decodeBytePayload_replicate_false h1 h2 hbit n, htail]

/-- Lossless payload round-trip for byte-level `long_run` Mespotine-RLE under ANY `bitList`
(`paper.md:224-226`). -/
theorem decodeBytePayload_encodeBytePayload {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (s : List (Fin 256)) :
    decodeBytePayload chunk h1 h2 bitList (encodeBytePayload chunk h1 h2 bitList s) = some s := by
  unfold encodeBytePayload
  rw [decodeBytePayload_encodeByteRuns h1 h2 bitList (fun _ hp ↦ one_le_of_mem_runs hp),
    expandRuns_runs]

end LongRunByteCodec

section ExactCounterAndFileFormat

/-- Exact per-symbol byte savings counter for byte-level `long_run` Mespotine-RLE under chunk
bound `chunk`: every run `(c, ℓ)` costs `2 + ⌊(ℓ - 1) / chunk⌋` bytes when encoded vs `ℓ` bytes
raw. This repairs Section 2.5 Rule a.1 (`paper.md:221-223`). -/
@[expose] def exactLongRunCounter {α : Type*} [DecidableEq α] (chunk : ℕ) (s : List α)
    (c : α) : ℤ :=
  (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦
    (p.2 : ℤ) - (2 + ((p.2 - 1) / chunk : ℕ))).sum

/-- Optimal `Comp_Bit_List` for byte-level `long_run` Mespotine-RLE under chunk bound `chunk`. -/
@[expose] def optimalLongRunBitList {α : Type*} [DecidableEq α] (chunk : ℕ) (s : List α)
    (c : α) : Bool :=
  decide (0 < exactLongRunCounter chunk s c)

/-- Total positive byte savings across all 256 symbols under `optimalLongRunBitList`. -/
@[expose] def totalLongRunSavings (chunk : ℕ) (s : List (Fin 256)) : ℕ :=
  ∑ c : Fin 256, if 0 < exactLongRunCounter chunk s c then
    (exactLongRunCounter chunk s c).toNat else 0

/-- Complete binary file encoder `[Comp_Bit_List (32 bytes)] ++ [Encoded Data]` (`paper.md:296`). -/
@[expose] def encodeByteFile (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) : List (Fin 256) :=
  let bitList := optimalLongRunBitList chunk s
  packCompBitList bitList ++ encodeBytePayload chunk h1 h2 bitList s

/-- Complete binary file decoder reading the 32-byte `Comp_Bit_List` header and decoding the
payload (`paper.md:296-300`). -/
@[expose] def decodeByteFile (chunk : ℕ) (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (file : List (Fin 256)) : Option (List (Fin 256)) :=
  match unpackCompBitList file with
  | none => none
  | some (bitList, payload) => decodeBytePayload chunk h1 h2 bitList payload

/-- Exact byte length of `encodeByteFile`: `32` header bytes plus encoded payload length. -/
theorem length_encodeByteFile_eq {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    (encodeByteFile chunk h1 h2 s).length =
      32 + (encodeBytePayload chunk h1 h2 (optimalLongRunBitList chunk s) s).length := by
  unfold encodeByteFile
  rw [List.length_append, length_packCompBitList]

/-- Characterization of `optimalLongRunBitList` in terms of `exactLongRunCounter`. -/
theorem optimalLongRunBitList_eq {α : Type*} [DecidableEq α] (chunk : ℕ) (s : List α) (c : α) :
    optimalLongRunBitList chunk s c = decide (0 < exactLongRunCounter chunk s c) := rfl

/-- Characterization of `exactLongRunCounter` by filtering `runs s`. -/
theorem exactLongRunCounter_eq_filter_sum {α : Type*} [DecidableEq α] (chunk : ℕ) (s : List α)
    (c : α) :
    exactLongRunCounter chunk s c =
      (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦
        (p.2 : ℤ) - (2 + ((p.2 - 1) / chunk : ℕ))).sum := rfl

/-- Exact closed form for `exactLongRunCounter`:
`s.count c - (2 * numRunsOf s c + longRunEscapes chunk s c)`. -/
theorem exactLongRunCounter_eq {α : Type*} [DecidableEq α] (chunk : ℕ) (s : List α) (c : α) :
    exactLongRunCounter chunk s c =
      (s.count c : ℤ) - (2 * (numRunsOf s c : ℤ) + (longRunEscapes chunk s c : ℤ)) := by
  unfold exactLongRunCounter
  rw [numRunsOf_eq_filter_length, longRunEscapes_eq_filter_sum, ← sum_filter_runs_snd_eq_count s c]
  generalize (runs s).filter (fun p ↦ decide (p.1 = c)) = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- Exact encoded payload byte length decomposed over all 256 symbols. -/
theorem length_encodeBytePayload {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (s : List (Fin 256)) :
    (encodeBytePayload chunk h1 h2 bitList s).length =
      ∑ c : Fin 256,
        if bitList c then 2 * numRunsOf s c + longRunEscapes chunk s c else s.count c := by
  unfold encodeBytePayload
  have hruns_len : ∀ rs : List (Fin 256 × ℕ), (∀ p ∈ rs, 1 ≤ p.2) →
      (encodeByteRuns chunk h1 h2 bitList rs).length =
        (rs.map fun p ↦ if bitList p.1 then 2 + (p.2 - 1) / chunk else p.2).sum := by
    intro rs hpos
    induction rs with
    | nil => rfl
    | cons p rs ih =>
      rcases p with ⟨c, n⟩
      have hn : 1 ≤ n := hpos (c, n) (by simp)
      simp only [encodeByteRuns, encodeByteRun, List.length_append, List.map_cons, List.sum_cons,
        ih (fun q hq ↦ hpos q (by simp [hq]))]
      cases bitList c with
      | true =>
        simp only [↓reduceIte, List.length_cons, length_encodeLongRunLen h1 h2 hn]
        omega
      | false =>
        simp
  rw [hruns_len (runs s) (fun _ hp ↦ one_le_of_mem_runs hp), sum_runs_eq_sum_univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [numRunsOf_eq_filter_length, longRunEscapes_eq_filter_sum, ← sum_filter_runs_snd_eq_count s c]
  have hmem : ∀ p ∈ (runs s).filter fun p ↦ decide (p.1 = c), p.1 = c := fun p hp ↦
    of_decide_eq_true (List.mem_filter.mp hp).2
  generalize (runs s).filter (fun p ↦ decide (p.1 = c)) = l at hmem
  cases hbit : bitList c with
  | true =>
    simp only [↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = c := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, ↓reduceIte, List.length_cons,
        ih (fun q hq ↦ hmem q (by simp [hq]))]
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = c := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, Bool.false_eq_true, ↓reduceIte,
        ih (fun q hq ↦ hmem q (by simp [hq]))]

/-- Exact lossless round-trip for the full `[Comp_Bit_List] ++ [Encoded Data]` file format
(`paper.md:17, 224-226, 296-307`). -/
theorem decodeByteFile_encodeByteFile {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    decodeByteFile chunk h1 h2 (encodeByteFile chunk h1 h2 s) = some s := by
  unfold decodeByteFile encodeByteFile
  rw [unpackCompBitList_pack_append]
  exact decodeBytePayload_encodeBytePayload h1 h2 (optimalLongRunBitList chunk s) s

/-- Global optimality of `optimalLongRunBitList`: minimizes byte-level `long_run` payload length
among ALL `2^256` possible `Comp_Bit_List` choices. -/
theorem length_encodeBytePayload_optimal {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (bitList : Fin 256 → Bool) (s : List (Fin 256)) :
    (encodeBytePayload chunk h1 h2 (optimalLongRunBitList chunk s) s).length ≤
      (encodeBytePayload chunk h1 h2 bitList s).length := by
  rw [length_encodeBytePayload h1 h2, length_encodeBytePayload h1 h2]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  unfold optimalLongRunBitList
  by_cases hc : 0 < exactLongRunCounter chunk s c
  · have hlt : 2 * numRunsOf s c + longRunEscapes chunk s c < s.count c := by
      rw [exactLongRunCounter_eq] at hc
      omega
    simp only [decide_eq_true hc, ↓reduceIte]
    cases bitList c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hlt.le
    · simp only [↓reduceIte]; exact le_refl _
  · have hge : s.count c ≤ 2 * numRunsOf s c + longRunEscapes chunk s c := by
      rw [exactLongRunCounter_eq] at hc
      omega
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    cases bitList c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
    · simp only [↓reduceIte]; exact hge

/-- Zero payload expansion: the optimal byte-level `long_run` payload never exceeds `s.length`. -/
theorem length_encodeBytePayload_le_length {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    (encodeBytePayload chunk h1 h2 (optimalLongRunBitList chunk s) s).length ≤ s.length := by
  have h := length_encodeBytePayload_optimal h1 h2 (fun _ ↦ false) s
  have hraw : (encodeBytePayload chunk h1 h2 (fun _ ↦ false) s).length = s.length := by
    rw [length_encodeBytePayload h1 h2, length_eq_sum_count s]
    simp
  omega

/-- Exact payload-plus-savings conservation identity for byte-level `long_run` Mespotine-RLE. -/
theorem length_eq_bytePayload_add_savings {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    s.length = (encodeBytePayload chunk h1 h2 (optimalLongRunBitList chunk s) s).length +
      totalLongRunSavings chunk s := by
  have hdiff : (s.length : ℤ) -
      ((encodeBytePayload chunk h1 h2 (optimalLongRunBitList chunk s) s).length : ℤ) =
      (totalLongRunSavings chunk s : ℤ) := by
    rw [length_eq_sum_count s, length_encodeBytePayload h1 h2, totalLongRunSavings,
      Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    unfold optimalLongRunBitList
    by_cases hc : 0 < exactLongRunCounter chunk s c
    · simp only [hc, ↓reduceIte, decide_true]
      rw [Int.toNat_of_nonneg (by omega), exactLongRunCounter_eq]
      omega
    · simp [hc]
  omega

/-- Headline worst-case overhead bound (`paper.md:18, 163, 315, 474`): for EVERY byte stream
`s : List (Fin 256)`, the complete encoded file `[Comp_Bit_List] ++ payload` exceeds `s.length` by
at most `32` bytes (valid for both Section 2.5 `chunk = 255` and Section 3 `chunk = 254`). -/
theorem length_encodeByteFile_le {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    (encodeByteFile chunk h1 h2 s).length ≤ s.length + 32 := by
  unfold encodeByteFile
  rw [List.length_append, length_packCompBitList]
  have h := length_encodeBytePayload_le_length h1 h2 s
  omega

/-- Tightness of the 32-byte worst-case overhead bound: whenever `s` has no adjacent equal bytes
(`s.IsChain (· ≠ ·)`), every run has length `1`, `optimalLongRunBitList` is identically `false`,
and `(encodeByteFile chunk h1 h2 s).length = s.length + 32`. -/
theorem length_encodeByteFile_eq_add_32_of_isChain {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    {s : List (Fin 256)} (hchain : s.IsChain (· ≠ ·)) :
    (encodeByteFile chunk h1 h2 s).length = s.length + 32 := by
  have hall : ∀ p ∈ runs s, p.2 = 1 :=
    (length_runs_eq_length_iff_all_one s).mp ((length_runs_eq_length_iff s).mpr hchain)
  have hzero : totalLongRunSavings chunk s = 0 := by
    unfold totalLongRunSavings
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hcnt : exactLongRunCounter chunk s c ≤ 0 := by
      unfold exactLongRunCounter
      have hle0 : ∀ l : List (Fin 256 × ℕ), (∀ p ∈ l, p.2 = 1) →
          (l.map fun p ↦ (p.2 : ℤ) - (2 + ((p.2 - 1) / chunk : ℕ))).sum ≤ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons p l ih =>
          have hp : p.2 = 1 := hl p (by simp)
          have htail := ih (fun q hq ↦ hl q (by simp [hq]))
          simp only [List.map_cons, List.sum_cons, hp, Nat.sub_self, Nat.zero_div, Nat.cast_zero]
          omega
      exact hle0 _ (fun p hp ↦ hall p (List.mem_of_mem_filter hp))
    have hnot : ¬ (0 < exactLongRunCounter chunk s c) := by omega
    simp [hnot]
  unfold encodeByteFile
  rw [List.length_append, length_packCompBitList]
  have hcons := length_eq_bytePayload_add_savings h1 h2 s
  omega

/-- 33-byte compression threshold (`paper.md:165`) for the full byte-level `long_run` file format:
strict compression occurs iff `33 ≤ totalLongRunSavings chunk s`. -/
theorem encodeByteFile_compresses_iff {chunk : ℕ} (h1 : 1 ≤ chunk) (h2 : chunk ≤ 255)
    (s : List (Fin 256)) :
    (encodeByteFile chunk h1 h2 s).length < s.length ↔ 33 ≤ totalLongRunSavings chunk s := by
  unfold encodeByteFile
  rw [List.length_append, length_packCompBitList]
  have hcons := length_eq_bytePayload_add_savings h1 h2 s
  omega

end ExactCounterAndFileFormat

section ComparisonWithBoundedStandardRLE

/-- Single-run comparison with bounded Standard RLE of chunk size `255` (`paper.md:313`):
for any run of length `n ≥ 1`, Mespotine `long_run` saves exactly `(n - 1) / 255` bytes
(i.e. `1` byte = `8` bits for every continuation chunk beyond `255`). -/
theorem longRun_saves_one_byte_per_extra_chunk (c : Fin 256) {n : ℕ} (hn : 1 ≤ n) :
    (boundedStandardRLEChunk 255 (by omega) Fin.val c n).length -
      (encodeByteRun 255 (by omega) (by omega) (fun _ ↦ true) c n).length =
      (n - 1) / 255 := by
  rw [length_boundedStandardRLEChunk (maxRun := 255) (by omega) Fin.val c hn]
  simp only [encodeByteRun, ↓reduceIte, List.length_cons,
    length_encodeLongRunLen (chunk := 255) (by omega) (by omega) hn]
  omega

/-- Downside at exact run length `256` (`paper.md:217`): Mespotine `long_run` uses `3` bytes
(`[c, 256, 1]` in 1-indexed notation) whereas bounded Standard RLE with max run `256` uses `2`
bytes. -/
theorem longRun_256_uses_three_bytes (c : Fin 256) :
    (encodeByteRun 255 (by omega) (by omega) (fun _ ↦ true) c 256).length = 3 ∧
      (boundedStandardRLEChunk 256 (by omega) Fin.val c 256).length = 2 := by
  constructor
  · simp only [encodeByteRun, ↓reduceIte, List.length_cons,
      length_encodeLongRunLen (chunk := 255) (by omega) (by omega) (n := 256) (by omega)]
  · rw [length_boundedStandardRLEChunk (maxRun := 256) (by omega) Fin.val c (n := 256) (by omega)]

/-- Beyond the single exception `n = 256`, Mespotine `long_run` never uses more bytes than bounded
Standard RLE with max run `256`. -/
theorem longRun_le_boundedStandardRLE_256 (c : Fin 256) {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 256) :
    (encodeByteRun 255 (by omega) (by omega) (fun _ ↦ true) c n).length ≤
      (boundedStandardRLEChunk 256 (by omega) Fin.val c n).length := by
  rw [length_boundedStandardRLEChunk (maxRun := 256) (by omega) Fin.val c hn]
  simp only [encodeByteRun, ↓reduceIte, List.length_cons,
    length_encodeLongRunLen (chunk := 255) (by omega) (by omega) hn]
  omega

/-- For every run of length `n ≥ 513`, Mespotine `long_run` is strictly shorter than bounded
Standard RLE with max run `256`. -/
theorem longRun_lt_boundedStandardRLE_256 (c : Fin 256) {n : ℕ} (hn : 513 ≤ n) :
    (encodeByteRun 255 (by omega) (by omega) (fun _ ↦ true) c n).length <
      (boundedStandardRLEChunk 256 (by omega) Fin.val c n).length := by
  rw [length_boundedStandardRLEChunk (maxRun := 256) (by omega) Fin.val c (n := n) (by omega)]
  simp only [encodeByteRun, ↓reduceIte, List.length_cons,
    length_encodeLongRunLen (chunk := 255) (by omega) (by omega) (n := n) (by omega)]
  omega

end ComparisonWithBoundedStandardRLE

section RuleA1Discrepancy

/-- Rational counter implementing the floor-division reading of Section 2.5 Rule a.1
(`paper.md:221-223`): starts from `basicRunDelta ℓ` and subtracts `(ℓ / 256) / 256` per run. -/
@[expose] def paperRuleA1Counter {α : Type*} [DecidableEq α] (s : List α) (c : α) : ℚ :=
  (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦
    (basicRunDelta p.2 : ℚ) - ((p.2 / 256 : ℕ) : ℚ) / 256).sum

/-- Rational counter implementing the strict-divisibility reading of Section 2.5 Rule a.1
(`paper.md:221-223`): subtracts `(ℓ / 256) / 256` only when `256 ∣ ℓ`. -/
@[expose] def paperRuleA1DivCounter {α : Type*} [DecidableEq α] (s : List α) (c : α) : ℚ :=
  (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦
    (basicRunDelta p.2 : ℚ) - if 256 ∣ p.2 then ((p.2 / 256 : ℕ) : ℚ) / 256 else 0).sum

/-- Concrete counterexample word `A^256 B A^256 (B A)^507` of length `1527` (`A = 65`, `B = 66`)
for Section 2.5 Rule a.1 (`paper.md:221-223`). -/
@[expose] def ruleA1Counterexample : List (Fin 256) :=
  List.replicate 256 ⟨65, by omega⟩ ++ [⟨66, by omega⟩] ++ List.replicate 256 ⟨65, by omega⟩ ++
    (List.replicate 507 [⟨66, by omega⟩, ⟨65, by omega⟩]).flatten

/-- Quantitative discrepancy in Section 2.5 Rule a.1 (`paper.md:221-223`): on a single run of `256`
copies of `'A'` (`65`), the exact byte savings is `253` (raw `256` vs encoded `[A, 256, 1]` = `3`),
whereas both readings of Rule a.1 yield `254 - 1/256 = 65023/256 ≠ 253`. -/
theorem paperRuleA1Counter_ne_exactSavings :
    let s : List (Fin 256) := List.replicate 256 ⟨65, by omega⟩
    exactLongRunCounter 255 s ⟨65, by omega⟩ = 253 ∧
      paperRuleA1Counter s ⟨65, by omega⟩ = 65023 / 256 ∧
      paperRuleA1DivCounter s ⟨65, by omega⟩ = 65023 / 256 ∧
      paperRuleA1Counter s ⟨65, by omega⟩ ≠ (exactLongRunCounter 255 s ⟨65, by omega⟩ : ℚ) := by
  have hruns : runs (List.replicate 256 (⟨65, by omega⟩ : Fin 256)) = [(⟨65, by omega⟩, 256)] :=
    runs_replicate (by omega)
  dsimp only
  unfold exactLongRunCounter paperRuleA1Counter paperRuleA1DivCounter
  rw [hruns]
  have hd256 : basicRunDelta 256 = 254 := by rw [basicRunDelta_eq (by omega)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hd256]

private theorem runs_pair_repeat (a b : Fin 256) (hab : a ≠ b) (k : ℕ) :
    runs ((List.replicate k [a, b]).flatten) = (List.replicate k [(a, 1), (b, 1)]).flatten := by
  have hexp : ∀ m : ℕ, expandRuns ((List.replicate m [(a, 1), (b, 1)]).flatten) =
      (List.replicate m [a, b]).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, expandRuns_append, ih, List.replicate_succ,
        List.flatten_cons]
      rfl
  have hcan : IsCanonicalRuns ((List.replicate k [(a, 1), (b, 1)]).flatten) := by
    refine isCanonicalRuns_iff.mpr ⟨?_, ?_⟩
    · intro p hp
      rw [List.mem_flatten] at hp
      rcases hp with ⟨l, hl, hpl⟩
      rw [List.mem_replicate] at hl
      rcases hl with ⟨_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> exact le_refl 1
    · induction k with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp [hab]
        | succ m' =>
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
            List.map_cons, List.isChain_cons_cons] at ih ⊢
          exact ⟨hab, Ne.symm hab, ih⟩
  rw [← hexp k]
  exact runs_expandRuns hcan

private theorem runs_ruleA1Counterexample :
    runs ruleA1Counterexample =
      (⟨65, by omega⟩, 256) :: (⟨66, by omega⟩, 1) :: (⟨65, by omega⟩, 256) ::
        (List.replicate 507 [(⟨66, by omega⟩, 1), (⟨65, by omega⟩, 1)]).flatten := by
  let a : Fin 256 := ⟨65, by omega⟩
  let b : Fin 256 := ⟨66, by omega⟩
  have hab : a ≠ b := by decide
  let rs : List (Fin 256 × ℕ) :=
    (a, 256) :: (b, 1) :: (a, 256) :: (List.replicate 507 [(b, 1), (a, 1)]).flatten
  have htail_runs := runs_pair_repeat b a (Ne.symm hab) 507
  have htail_can : IsCanonicalRuns ((List.replicate 507 [(b, 1), (a, 1)]).flatten) := by
    rw [← htail_runs]
    exact isCanonicalRuns_runs _
  have hcan : IsCanonicalRuns rs := by
    refine isCanonicalRuns_iff.mpr ⟨?_, ?_⟩
    · intro p hp
      simp only [rs, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp'
      · omega
      · omega
      · omega
      · exact (isCanonicalRuns_iff.mp htail_can).1 p hp'
    · have htail_chain := (isCanonicalRuns_iff.mp htail_can).2
      have h507 : (List.replicate 507 [(b, 1), (a, 1)]).flatten =
          (b, 1) :: (a, 1) :: (List.replicate 506 [(b, 1), (a, 1)]).flatten := by
        rw [show (507 : ℕ) = 506 + 1 from rfl, List.replicate_succ, List.flatten_cons]
        rfl
      rw [h507] at htail_chain
      simp only [rs, h507, List.map_cons, List.isChain_cons_cons] at htail_chain ⊢
      exact ⟨hab, Ne.symm hab, hab, htail_chain⟩
  have hexp : expandRuns rs = ruleA1Counterexample := by
    have htail_exp : expandRuns ((List.replicate 507 [(b, 1), (a, 1)]).flatten) =
        (List.replicate 507 [b, a]).flatten := by
      rw [← htail_runs, expandRuns_runs]
    simp only [rs, ruleA1Counterexample, expandRuns_cons, htail_exp, List.replicate_one,
      List.append_assoc]
    rfl
  rw [← hexp]
  exact runs_expandRuns hcan

private theorem sum_map_replicate_nat {β : Type*} (k : ℕ) (x : β) (f : β → ℕ) :
    ((List.replicate k x).map f).sum = k * f x := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem sum_map_replicate_int {β : Type*} (k : ℕ) (x : β) (f : β → ℤ) :
    ((List.replicate k x).map f).sum = (k : ℤ) * f x := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm]

private theorem sum_map_replicate_rat {β : Type*} (k : ℕ) (x : β) (f : β → ℚ) :
    ((List.replicate k x).map f).sum = (k : ℚ) * f x := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm]

private theorem filter_replicate_pair_left (b a : Fin 256) (hba : b ≠ a) (k : ℕ) :
    ((List.replicate k [(b, 1), (a, 1)]).flatten).filter (fun p ↦ decide (p.1 = a)) =
      List.replicate k (a, 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.filter_cons, decide_eq_false hba, decide_true, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_replicate_pair_right (b a : Fin 256) (hab : a ≠ b) (k : ℕ) :
    ((List.replicate k [(b, 1), (a, 1)]).flatten).filter (fun p ↦ decide (p.1 = b)) =
      List.replicate k (b, 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.filter_cons, decide_true, decide_eq_false hab, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_replicate_pair_other (b a c : Fin 256) (hbc : b ≠ c) (hac : a ≠ c)
    (k : ℕ) :
    ((List.replicate k [(b, 1), (a, 1)]).flatten).filter (fun p ↦ decide (p.1 = c)) = [] := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.filter_cons, decide_eq_false hbc, decide_eq_false hac, Bool.false_eq_true, ↓reduceIte,
      ih]

private theorem length_replicate_pair (b a : Fin 256) (k : ℕ) :
    ((List.replicate k [b, a]).flatten).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

/-- Sign & worst-case overhead failure of Section 2.5 Rule a.1 (`paper.md:221-223`):
on `ruleA1Counterexample` (length `1527`), both readings of Rule a.1 compute a strictly positive
counter `254/256 > 0` for `'A'` (`65`) and `-508 < 0` for `'B'` (`66`), so using Rule a.1's
`Comp_Bit_List` yields payload length `1528 > 1527` and total file length `1560 > 1527 + 32`,
violating the paper's 32-byte worst-case overhead bound. By contrast, `optimalLongRunBitList 255`
correctly computes `exactLongRunCounter = -1 < 0` for `'A'` and achieves total file length
`1559 = 1527 + 32`. -/
theorem paperRuleA1_violates_overhead_bound :
    let s := ruleA1Counterexample
    let paperBitList : Fin 256 → Bool := fun c ↦ decide (0 < paperRuleA1Counter s c)
    s.length = 1527 ∧
      paperRuleA1Counter s ⟨65, by omega⟩ = 254 / 256 ∧
      paperRuleA1DivCounter s ⟨65, by omega⟩ = 254 / 256 ∧
      exactLongRunCounter 255 s ⟨65, by omega⟩ = -1 ∧
      (packCompBitList paperBitList ++
        encodeBytePayload 255 (by omega) (by omega) paperBitList s).length = 1560 ∧
      s.length + 32 < (packCompBitList paperBitList ++
        encodeBytePayload 255 (by omega) (by omega) paperBitList s).length ∧
      (encodeByteFile 255 (by omega) (by omega) s).length = s.length + 32 := by
  let a : Fin 256 := ⟨65, by omega⟩
  let b : Fin 256 := ⟨66, by omega⟩
  have hab : a ≠ b := by decide
  have hba : b ≠ a := Ne.symm hab
  have hlen_s : ruleA1Counterexample.length = 1527 := by
    unfold ruleA1Counterexample
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      length_replicate_pair]
  have hruns_ab : runs ruleA1Counterexample =
      (a, 256) :: (b, 1) :: (a, 256) :: (List.replicate 507 [(b, 1), (a, 1)]).flatten :=
    runs_ruleA1Counterexample
  have hfilt_a : (runs ruleA1Counterexample).filter (fun p ↦ decide (p.1 = a)) =
      (a, 256) :: (a, 256) :: List.replicate 507 (a, 1) := by
    rw [hruns_ab]
    simp only [List.filter_cons, decide_true, decide_eq_false hba, Bool.false_eq_true, ↓reduceIte,
      filter_replicate_pair_left b a hba 507]
  have hfilt_b : (runs ruleA1Counterexample).filter (fun p ↦ decide (p.1 = b)) =
      (b, 1) :: List.replicate 507 (b, 1) := by
    rw [hruns_ab]
    simp only [List.filter_cons, decide_true, decide_eq_false hab, Bool.false_eq_true, ↓reduceIte,
      filter_replicate_pair_right b a hab 507]
  have hfilt_other : ∀ c : Fin 256, c ≠ a → c ≠ b →
      (runs ruleA1Counterexample).filter (fun p ↦ decide (p.1 = c)) = [] := by
    intro c hca hcb
    rw [hruns_ab]
    simp only [List.filter_cons, decide_eq_false (Ne.symm hca), decide_eq_false (Ne.symm hcb),
      Bool.false_eq_true, ↓reduceIte,
      filter_replicate_pair_other b a c (Ne.symm hcb) (Ne.symm hca) 507]
  have hd256 : basicRunDelta 256 = 254 := by rw [basicRunDelta_eq (by omega)]; rfl
  have hd1 : basicRunDelta 1 = -1 := by rw [basicRunDelta_eq (by omega)]; rfl
  have hpaper_a : paperRuleA1Counter ruleA1Counterexample a = 254 / 256 := by
    unfold paperRuleA1Counter
    rw [hfilt_a]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_rat]
    norm_num [hd256, hd1]
  have hpaperDiv_a : paperRuleA1DivCounter ruleA1Counterexample a = 254 / 256 := by
    unfold paperRuleA1DivCounter
    rw [hfilt_a]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_rat]
    norm_num [hd256, hd1]
  have hpaper_b : paperRuleA1Counter ruleA1Counterexample b = -508 := by
    unfold paperRuleA1Counter
    rw [hfilt_b]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_rat]
    norm_num [hd1]
  have hexact_a : exactLongRunCounter 255 ruleA1Counterexample a = -1 := by
    unfold exactLongRunCounter
    rw [hfilt_a]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_int]
    norm_num
  have hexact_b : exactLongRunCounter 255 ruleA1Counterexample b = -508 := by
    unfold exactLongRunCounter
    rw [hfilt_b]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_int]
    norm_num
  have hnum_a : numRunsOf ruleA1Counterexample a = 509 := by
    rw [numRunsOf_eq_filter_length, hfilt_a]
    simp only [List.length_cons, List.length_replicate]
  have hcnt_a : ruleA1Counterexample.count a = 1019 := by
    rw [← sum_filter_runs_snd_eq_count, hfilt_a]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_nat]
  have hesc_a : longRunEscapes 255 ruleA1Counterexample a = 2 := by
    rw [longRunEscapes_eq_filter_sum, hfilt_a]
    simp only [List.map_cons, List.sum_cons, sum_map_replicate_nat]
  have hpaper_bit : ∀ c : Fin 256,
      decide (0 < paperRuleA1Counter ruleA1Counterexample c) = decide (c = a) := by
    intro c
    by_cases hca : c = a
    · subst hca
      rw [hpaper_a]
      have hpos : (0 : ℚ) < 254 / 256 := by norm_num
      simp [hpos]
    · by_cases hcb : c = b
      · subst hcb
        rw [hpaper_b]
        have hnot : ¬ ((0 : ℚ) < -508) := by norm_num
        simp [hnot, hba]
      · have h0 : paperRuleA1Counter ruleA1Counterexample c = 0 := by
          unfold paperRuleA1Counter
          rw [hfilt_other c hca hcb]
          rfl
        rw [h0]
        simp [hca]
  have hpayload_paper :
      (encodeBytePayload 255 (by omega) (by omega)
        (fun c ↦ decide (0 < paperRuleA1Counter ruleA1Counterexample c))
        ruleA1Counterexample).length = 1528 := by
    rw [length_encodeBytePayload (by omega) (by omega)]
    have hsplit :
        (∑ c : Fin 256, if decide (0 < paperRuleA1Counter ruleA1Counterexample c) = true then
          2 * numRunsOf ruleA1Counterexample c + longRunEscapes 255 ruleA1Counterexample c
        else ruleA1Counterexample.count c) =
        (∑ c : Fin 256, ruleA1Counterexample.count c) + 1 := by
      have hterm : ∀ c : Fin 256,
          (if decide (0 < paperRuleA1Counter ruleA1Counterexample c) = true then
            2 * numRunsOf ruleA1Counterexample c + longRunEscapes 255 ruleA1Counterexample c
          else ruleA1Counterexample.count c) =
          ruleA1Counterexample.count c + if c = a then 1 else 0 := by
        intro c
        rw [hpaper_bit c]
        by_cases hca : c = a
        · subst hca
          simp only [decide_true, ↓reduceIte, hnum_a, hesc_a, hcnt_a]
        · simp [hca]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ← length_eq_sum_count ruleA1Counterexample, hlen_s]
  have hopt_zero : totalLongRunSavings 255 ruleA1Counterexample = 0 := by
    unfold totalLongRunSavings
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : c = a
    · subst hca; rw [hexact_a]; simp
    · by_cases hcb : c = b
      · subst hcb; rw [hexact_b]; simp
      · have h0 : exactLongRunCounter 255 ruleA1Counterexample c = 0 := by
          unfold exactLongRunCounter
          rw [hfilt_other c hca hcb]
          rfl
        rw [h0]; simp
  have hopt_file : (encodeByteFile 255 (by omega) (by omega) ruleA1Counterexample).length =
      ruleA1Counterexample.length + 32 := by
    unfold encodeByteFile
    rw [List.length_append, length_packCompBitList]
    have hcons := length_eq_bytePayload_add_savings (chunk := 255) (by omega) (by omega)
      ruleA1Counterexample
    omega
  refine ⟨hlen_s, hpaper_a, hpaperDiv_a, hexact_a, ?_, ?_, hopt_file⟩
  · rw [List.length_append, length_packCompBitList, hpayload_paper]
  · rw [List.length_append, length_packCompBitList, hpayload_paper, hlen_s]
    omega

end RuleA1Discrepancy

end Papers.arxiv_1501_05542
