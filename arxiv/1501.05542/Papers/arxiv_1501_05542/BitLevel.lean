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

public import Papers.arxiv_1501_05542.Runs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum

/-!
# Bit-Level Mespotine-RLE and Section 2.6 Long-Run Analysis

This module formalizes Section 2.6 ("Bit Level Application") of Meo Mespotine,
*Mespotine-RLE-basic v0.9 - An overhead-reduced and improved Run-Length-Encoding Method*
(`arXiv:1501.05542`, `paper.md:231-256`).

## Main definitions

- `Papers.arxiv_1501_05542.encodeBit7` / `decodeBit7`: 7-bit unsigned length field codec
  (`Fin 128` ↔ 7 bits `List Bool`).
- `Papers.arxiv_1501_05542.encodeBitRunLen` / `decodeBitRunLen`: 7-bit `long_run` escape codec
  where values `0..126` (1-indexed `1..127`) terminate a run and `127` (1-indexed `128`) represents
  `127` bits plus continuation (`paper.md:248-250`).
- `Papers.arxiv_1501_05542.encodeBitPayload` / `decodeBitPayload`: untagged `List Bool` payload
  codec driven by any 2-bit `bitList : Bool → Bool`.
- `Papers.arxiv_1501_05542.encodeBitStream` / `decodeBitStream`: complete untagged bitstream
  `[bitList false, bitList true] ++ payload` with the 2-bit `Comp_Bit_List` header (`paper.md:235`).
- `Papers.arxiv_1501_05542.optimalBitBitList`: exact compressibility criterion
  `8 * numRunsOf s b + 7 * longRunEscapes 127 s b < s.count b`.
- `Papers.arxiv_1501_05542.paperBitLongRunBitList`: literal rational formalization of the
  paper's Section 2.6 inequality `number_of_bits > number_of_runs * 8 + long_run * (1/128)`
  (`paper.md:253`).

## Main results

- `Papers.arxiv_1501_05542.decodeBitStream_encodeBitStream`: lossless round-trip for every
  `bitList : Bool → Bool` and every bit string `s : List Bool`.
- `Papers.arxiv_1501_05542.length_encodeBitPayload`: exact encoded bit-length formula
  `∑ b : Bool, if bitList b then 8 * numRunsOf s b + 7 * longRunEscapes 127 s b else s.count b`.
- `Papers.arxiv_1501_05542.optimalBitBitList_shortRuns`: when all runs of `b` have length
  `≤ 127`, `optimalBitBitList s b = true ↔ 8 * numRunsOf s b < s.count b` (`paper.md:239, 242`).
- `Papers.arxiv_1501_05542.length_encodeBitPayload_optimal`: `optimalBitBitList s` minimizes
  encoded payload length among all four bit-lists `Bool → Bool`.
- `Papers.arxiv_1501_05542.length_encodeBitStream_le`: unconditional 2-bit worst-case overhead
  bound `(encodeBitStream (optimalBitBitList s) s).length ≤ s.length + 2`.
- `Papers.arxiv_1501_05542.paperBitLongRun_violates_overhead_bound`: concrete counterexample
  showing the literal `1/128` formula (`paper.md:253`) misclassifies `false` on `0^128 (1 0)^17`
  and violates the 2-bit worst-case overhead bound.
-/

public section

namespace Papers.arxiv_1501_05542

section Bit7Codec

/-- Encode a 7-bit value `x : Fin 128` as 7 LSB-first bits. -/
@[expose] def encodeBit7 (x : Fin 128) : List Bool :=
  List.ofFn fun k : Fin 7 ↦ x.val.testBit k.val

/-- Decode 7 LSB-first bits from the head of a bitstream into `Fin 128` and the remaining tail. -/
@[expose] def decodeBit7 (bits : List Bool) : Option (Fin 128 × List Bool) :=
  if h : 7 ≤ bits.length then
    let v : ℕ := ∑ k : Fin 7, if bits[k.val]'(by omega) then 2 ^ k.val else 0
    have hv : v < 128 := by
      have hle : v ≤ ∑ k : Fin 7, 2 ^ k.val :=
        Finset.sum_le_sum fun k _ ↦ by cases bits[k.val]'(by omega) <;> simp
      have hsum : (∑ k : Fin 7, 2 ^ k.val) = 127 := by decide
      omega
    some (⟨v, hv⟩, bits.drop 7)
  else
    none

/-- `encodeBit7 x` always has length `7`. -/
@[simp]
theorem length_encodeBit7 (x : Fin 128) : (encodeBit7 x).length = 7 := by
  simp [encodeBit7]

private theorem sum_testBit_fin128 :
    ∀ x : Fin 128, (∑ k : Fin 7, if x.val.testBit k.val then 2 ^ k.val else 0) = x.val := by
  decide

/-- Round-trip for the 7-bit run-length field codec. -/
theorem decodeBit7_encodeBit7_append (x : Fin 128) (rest : List Bool) :
    decodeBit7 (encodeBit7 x ++ rest) = some (x, rest) := by
  unfold decodeBit7
  have hlen : 7 ≤ (encodeBit7 x ++ rest).length := by simp
  simp only [hlen, ↓reduceDIte]
  have hdrop : (encodeBit7 x ++ rest).drop 7 = rest :=
    List.drop_left' (length_encodeBit7 x)
  simp only [hdrop, Option.some.injEq, Prod.mk.injEq, and_true]
  ext
  dsimp only
  have hsum :
      (∑ k : Fin 7, if (encodeBit7 x ++ rest)[k.val]'(by omega) then 2 ^ k.val else 0) =
      ∑ k : Fin 7, if x.val.testBit k.val then 2 ^ k.val else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val < (encodeBit7 x).length := by simp [k.isLt]
    rw [List.getElem_append_left hk]
    simp only [encodeBit7, List.getElem_ofFn]
  exact hsum.trans (sum_testBit_fin128 x)

/-- A successful 7-bit decode strictly decreases the remaining bitstream length. -/
theorem length_lt_of_decodeBit7_eq_some {bits rest : List Bool} {x : Fin 128}
    (h : decodeBit7 bits = some (x, rest)) : rest.length < bits.length := by
  unfold decodeBit7 at h
  by_cases hlen : 7 ≤ bits.length
  · simp only [hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    rw [List.length_drop]
    omega
  · simp only [hlen, ↓reduceDIte] at h
    cases h

end Bit7Codec

section BitLongRunCodec

/-- Encode a positive bit-run length `n ≥ 1` into 7-bit chunks (`paper.md:248-250`):
values `0..126` (1-indexed `1..127`) terminate the run, while `127` (1-indexed `128`) represents
`127` bits followed by another 7-bit run chunk. -/
@[expose] def encodeBitRunLen : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if h : n + 1 ≤ 127 then
      encodeBit7 ⟨n, by omega⟩
    else
      encodeBit7 ⟨127, by omega⟩ ++ encodeBitRunLen (n + 1 - 127)
termination_by n => n
decreasing_by omega

/-- Single-chunk 7-bit run-length encoding when `1 ≤ n ≤ 127`. -/
theorem encodeBitRunLen_le {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 127) :
    encodeBitRunLen n = encodeBit7 ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [encodeBitRunLen]
    simp only [h2, ↓reduceDIte]
    rfl

/-- Multi-chunk 7-bit run-length encoding step when `127 < n`. -/
theorem encodeBitRunLen_gt {n : ℕ} (hgt : 127 < n) :
    encodeBitRunLen n = encodeBit7 ⟨127, by omega⟩ ++ encodeBitRunLen (n - 127) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [encodeBitRunLen]
    have hnot : ¬ (m + 1 ≤ 127) := by omega
    simp only [hnot, ↓reduceDIte]

/-- Decode one bit-level `long_run` length from the head of a bitstream. -/
@[expose] def decodeBitRunLen (bits : List Bool) : Option (ℕ × List Bool) :=
  match h : decodeBit7 bits with
  | none => none
  | some (x, rest) =>
    if x.val = 127 then
      match decodeBitRunLen rest with
      | none => none
      | some (m, tail) => some (127 + m, tail)
    else
      some (x.val + 1, rest)
termination_by bits.length
decreasing_by exact length_lt_of_decodeBit7_eq_some h

/-- Exact bit length of `encodeBitRunLen n` for `n ≥ 1`: `7 * (1 + (n - 1) / 127)`. -/
theorem length_encodeBitRunLen {n : ℕ} (hn : 1 ≤ n) :
    (encodeBitRunLen n).length = 7 * (1 + (n - 1) / 127) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [encodeBitRunLen]
      by_cases hle : m + 1 ≤ 127
      · simp only [hle, ↓reduceDIte, length_encodeBit7]
        have hdiv : m / 127 = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      · simp only [hle, ↓reduceDIte, List.length_append, length_encodeBit7]
        have hpos : 1 ≤ m + 1 - 127 := by omega
        rw [ih (m + 1 - 127) (by omega) hpos]
        have hdiv : (m + 1 - 1) / 127 = (m + 1 - 127 - 1) / 127 + 1 := by
          have hEq : m + 1 - 1 = m + 1 - 127 - 1 + 127 := by omega
          rw [hEq, Nat.add_div_right _ (by omega)]
        omega

/-- Round-trip for bit-level `long_run` length encoding/decoding. -/
theorem decodeBitRunLen_encodeBitRunLen {n : ℕ} (hn : 1 ≤ n) (rest : List Bool) :
    decodeBitRunLen (encodeBitRunLen n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [encodeBitRunLen]
      by_cases hle : m + 1 ≤ 127
      · simp only [hle, ↓reduceDIte]
        rw [decodeBitRunLen]
        have hd := decodeBit7_encodeBit7_append ⟨m, by omega⟩ rest
        split
        · rename_i hnone
          rw [hd] at hnone
          cases hnone
        · rename_i x tl hsome
          rw [hd, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hne : m ≠ 127 := by omega
          simp [hne]
      · simp only [hle, ↓reduceDIte, List.append_assoc]
        rw [decodeBitRunLen]
        have hd := decodeBit7_encodeBit7_append ⟨127, by omega⟩
          (encodeBitRunLen (m + 1 - 127) ++ rest)
        split
        · rename_i hnone
          rw [hd] at hnone
          cases hnone
        · rename_i x tl hsome
          rw [hd, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          simp only [↓reduceIte]
          have hpos : 1 ≤ m + 1 - 127 := by omega
          rw [ih (m + 1 - 127) (by omega) hpos]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true]
          omega

/-- A successful bit-level `long_run` length decode strictly decreases remaining length. -/
theorem length_lt_of_decodeBitRunLen_eq_some {bits tail : List Bool} {n : ℕ}
    (h : decodeBitRunLen bits = some (n, tail)) : tail.length < bits.length := by
  induction hk : bits.length using Nat.strong_induction_on generalizing bits n tail with
  | _ k ih =>
    rw [decodeBitRunLen] at h
    split at h
    · cases h
    · rename_i x rest hdec
      have hlt : rest.length < bits.length := length_lt_of_decodeBit7_eq_some hdec
      by_cases hx : x.val = 127
      · simp only [hx, ↓reduceIte] at h
        cases hrec : decodeBitRunLen rest with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨m, tl⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have htl := ih rest.length (by omega) hrec rfl
          omega
      · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        omega

/-- Encode a single bit run `(b, n)` under `bitList` (`paper.md:244`). -/
@[expose] def encodeBitRun (bitList : Bool → Bool) (b : Bool) (n : ℕ) : List Bool :=
  if bitList b then b :: encodeBitRunLen n else List.replicate n b

/-- Bit-run encoding equation when `bitList b = true`. -/
theorem encodeBitRun_of_true {bitList : Bool → Bool} {b : Bool} (hb : bitList b = true) (n : ℕ) :
    encodeBitRun bitList b n = b :: encodeBitRunLen n := by
  simp [encodeBitRun, hb]

/-- Encode a run list of bits into an untagged `List Bool` payload. -/
@[expose] def encodeBitRuns (bitList : Bool → Bool) : List (Bool × ℕ) → List Bool
  | [] => []
  | (b, n) :: rs => encodeBitRun bitList b n ++ encodeBitRuns bitList rs

@[simp]
theorem encodeBitRuns_nil (bitList : Bool → Bool) : encodeBitRuns bitList [] = [] := rfl

@[simp]
theorem encodeBitRuns_cons (bitList : Bool → Bool) (b : Bool) (n : ℕ) (rs : List (Bool × ℕ)) :
    encodeBitRuns bitList ((b, n) :: rs) =
      encodeBitRun bitList b n ++ encodeBitRuns bitList rs := rfl

/-- Bit-level Mespotine-RLE payload encoder (`paper.md:244-250`). -/
@[expose] def encodeBitPayload (bitList : Bool → Bool) (s : List Bool) : List Bool :=
  encodeBitRuns bitList (runs s)

/-- Expansion of `encodeBitPayload` in terms of `encodeBitRuns` on `runs s`. -/
theorem encodeBitPayload_eq_encodeBitRuns (bitList : Bool → Bool) (s : List Bool) :
    encodeBitPayload bitList s = encodeBitRuns bitList (runs s) := rfl

/-- Bit-level Mespotine-RLE payload decoder (`paper.md:244`). -/
@[expose] def decodeBitPayload (bitList : Bool → Bool) : List Bool → Option (List Bool)
  | [] => some []
  | b :: rest =>
    if bitList b then
      match h : decodeBitRunLen rest with
      | none => none
      | some (n, tail) =>
        have hterm : tail.length < (b :: rest).length := by
          have hlt := length_lt_of_decodeBitRunLen_eq_some h
          simp only [List.length_cons]
          omega
        match decodeBitPayload bitList tail with
        | none => none
        | some out => some (List.replicate n b ++ out)
    else
      match decodeBitPayload bitList rest with
      | none => none
      | some out => some (b :: out)
termination_by l => l.length

/-- Complete bit-level Mespotine-RLE bitstream `[bitList false, bitList true] ++ payload`
(`paper.md:235`). -/
@[expose] def encodeBitStream (bitList : Bool → Bool) (s : List Bool) : List Bool :=
  bitList false :: bitList true :: encodeBitPayload bitList s

/-- Decode a complete bit-level Mespotine-RLE bitstream by reading the 2-bit `Comp_Bit_List`
header and decoding the remaining payload (`paper.md:235, 244`). -/
@[expose] def decodeBitStream : List Bool → Option (List Bool)
  | b0 :: b1 :: payload => decodeBitPayload (fun b ↦ if b then b1 else b0) payload
  | _ => none

private theorem decodeBitPayload_replicate_false {bitList : Bool → Bool} {b : Bool}
    (hfalse : bitList b = false) (n : ℕ) (rest : List Bool) :
    decodeBitPayload bitList (List.replicate n b ++ rest) =
      match decodeBitPayload bitList rest with
      | none => none
      | some out => some (List.replicate n b ++ out) := by
  induction n with
  | zero =>
    cases h : decodeBitPayload bitList rest <;> simp [h]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decodeBitPayload]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih]
    cases decodeBitPayload bitList rest <;> rfl

private theorem decodeBitPayload_encodeBitRuns (bitList : Bool → Bool) {rs : List (Bool × ℕ)}
    (hpos : ∀ p ∈ rs, 1 ≤ p.2) :
    decodeBitPayload bitList (encodeBitRuns bitList rs) = some (expandRuns rs) := by
  induction rs with
  | nil =>
    rw [encodeBitRuns, decodeBitPayload]
    rfl
  | cons p rs ih =>
    rcases p with ⟨b, n⟩
    have hn : 1 ≤ n := hpos (b, n) (by simp)
    have htail := ih (fun q hq ↦ hpos q (by simp [hq]))
    simp only [encodeBitRuns, encodeBitRun, expandRuns_cons]
    cases hbit : bitList b with
    | true =>
      simp only [↓reduceIte, List.cons_append]
      rw [decodeBitPayload]
      simp only [hbit, ↓reduceIte]
      have hlen := decodeBitRunLen_encodeBitRunLen hn (encodeBitRuns bitList rs)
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
      rw [decodeBitPayload_replicate_false hbit n, htail]

/-- Lossless payload round-trip for bit-level Mespotine-RLE under every `bitList : Bool → Bool`. -/
theorem decodeBitPayload_encodeBitPayload (bitList : Bool → Bool) (s : List Bool) :
    decodeBitPayload bitList (encodeBitPayload bitList s) = some s := by
  unfold encodeBitPayload
  rw [decodeBitPayload_encodeBitRuns bitList (fun _ hp ↦ one_le_of_mem_runs hp), expandRuns_runs]

/-- Lossless round-trip for the full 2-bit-header bitstream format (`paper.md:235-250`). -/
theorem decodeBitStream_encodeBitStream (bitList : Bool → Bool) (s : List Bool) :
    decodeBitStream (encodeBitStream bitList s) = some s := by
  dsimp only [decodeBitStream, encodeBitStream]
  have hfun : (fun b : Bool ↦ if b then bitList true else bitList false) = bitList := by
    funext b
    cases b <;> rfl
  rw [hfun]
  exact decodeBitPayload_encodeBitPayload bitList s

end BitLongRunCodec

section BitLevelOptimalityAndDiscrepancy

/-- Exact bit-level `Comp_Bit_List` criterion repairing Section 2.6 (`paper.md:253`):
bit `b` is compressible iff `8 * numRunsOf s b + 7 * longRunEscapes 127 s b < s.count b`. -/
@[expose] def optimalBitBitList (s : List Bool) (b : Bool) : Bool :=
  decide (8 * numRunsOf s b + 7 * longRunEscapes 127 s b < s.count b)

/-- Exact bit length of `encodeBitPayload bitList s` decomposed over `Bool`. -/
theorem length_encodeBitPayload (bitList : Bool → Bool) (s : List Bool) :
    (encodeBitPayload bitList s).length =
      ∑ b : Bool,
        if bitList b then 8 * numRunsOf s b + 7 * longRunEscapes 127 s b else s.count b := by
  unfold encodeBitPayload
  have hruns_len : ∀ rs : List (Bool × ℕ), (∀ p ∈ rs, 1 ≤ p.2) →
      (encodeBitRuns bitList rs).length =
        (rs.map fun p ↦ if bitList p.1 then 8 + 7 * ((p.2 - 1) / 127) else p.2).sum := by
    intro rs hpos
    induction rs with
    | nil => rfl
    | cons p rs ih =>
      rcases p with ⟨b, n⟩
      have hn : 1 ≤ n := hpos (b, n) (by simp)
      simp only [encodeBitRuns, encodeBitRun, List.length_append, List.map_cons, List.sum_cons,
        ih (fun q hq ↦ hpos q (by simp [hq]))]
      cases bitList b with
      | true =>
        simp only [↓reduceIte, List.length_cons, length_encodeBitRunLen hn]
        omega
      | false =>
        simp
  rw [hruns_len (runs s) (fun _ hp ↦ one_le_of_mem_runs hp), sum_runs_eq_sum_univ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [numRunsOf_eq_filter_length, longRunEscapes_eq_filter_sum, ← sum_filter_runs_snd_eq_count s b]
  have hmem : ∀ p ∈ (runs s).filter fun p ↦ decide (p.1 = b), p.1 = b := fun p hp ↦
    of_decide_eq_true (List.mem_filter.mp hp).2
  generalize (runs s).filter (fun p ↦ decide (p.1 = b)) = l at hmem
  cases hbit : bitList b with
  | true =>
    simp only [↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = b := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, ↓reduceIte, List.length_cons,
        ih (fun q hq ↦ hmem q (by simp [hq]))]
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : p.1 = b := hmem p (by simp)
      simp only [List.map_cons, List.sum_cons, hp, hbit, Bool.false_eq_true, ↓reduceIte,
        ih (fun q hq ↦ hmem q (by simp [hq]))]

/-- Exact match with Section 2.6 short-run rules (`paper.md:239, 242`): whenever every run of bit
`b` in `s` has length at most `127`, `optimalBitBitList s b = true ↔ 8 * numRunsOf s b < s.count b`.
-/
theorem optimalBitBitList_shortRuns {s : List Bool} {b : Bool}
    (hle : ∀ p ∈ runs s, p.1 = b → p.2 ≤ 127) :
    optimalBitBitList s b = true ↔ 8 * numRunsOf s b < s.count b := by
  unfold optimalBitBitList
  rw [longRunEscapes_eq_zero_of_le hle]
  simp

/-- Global optimality: `optimalBitBitList s` minimizes bit-level payload length among all four
choices of `bitList : Bool → Bool`. -/
theorem length_encodeBitPayload_optimal (bitList : Bool → Bool) (s : List Bool) :
    (encodeBitPayload (optimalBitBitList s) s).length ≤ (encodeBitPayload bitList s).length := by
  rw [length_encodeBitPayload, length_encodeBitPayload]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  unfold optimalBitBitList
  by_cases h : 8 * numRunsOf s b + 7 * longRunEscapes 127 s b < s.count b
  · simp only [decide_eq_true h, ↓reduceIte]
    cases bitList b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h.le
    · simp only [↓reduceIte]; exact le_refl _
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    cases bitList b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
    · simp only [↓reduceIte]; omega

/-- Worst-case 2-bit overhead bound for bit-level Mespotine-RLE (`paper.md:235, 246`):
`(encodeBitStream (optimalBitBitList s) s).length ≤ s.length + 2` for every `s : List Bool`. -/
theorem length_encodeBitStream_le (s : List Bool) :
    (encodeBitStream (optimalBitBitList s) s).length ≤ s.length + 2 := by
  unfold encodeBitStream
  have hopt := length_encodeBitPayload_optimal (fun _ ↦ false) s
  have hraw : (encodeBitPayload (fun _ ↦ false) s).length = s.length := by
    rw [length_encodeBitPayload, length_eq_sum_count s]
    simp
  simp only [List.length_cons]
  omega

/-- Literal rational formalization of the Section 2.6 `long_run` compressibility inequality
(`paper.md:253`): `number_of_bits(b) > number_of_runs(b) * 8 + long_run(b) * (1/128)`. -/
@[expose] def paperBitLongRunBitList (s : List Bool) (b : Bool) : Bool :=
  decide ((8 * numRunsOf s b : ℚ) + (longRunEscapes 127 s b : ℚ) * (1 / 128) < (s.count b : ℚ))

/-- Concrete counterexample bit string `0^128 (1 0)^17` of length `162` for Section 2.6
(`paper.md:253`). -/
@[expose] def bitLongRunCounterexample : List Bool :=
  List.replicate 128 false ++ (List.replicate 17 [true, false]).flatten

private theorem runs_bool_pair_repeat (k : ℕ) :
    runs ((List.replicate k [true, false]).flatten) =
      (List.replicate k [(true, 1), (false, 1)]).flatten := by
  have hexp : ∀ m : ℕ, expandRuns ((List.replicate m [(true, 1), (false, 1)]).flatten) =
      (List.replicate m [true, false]).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, expandRuns_append, ih, List.replicate_succ,
        List.flatten_cons]
      rfl
  have hcan : IsCanonicalRuns ((List.replicate k [(true, 1), (false, 1)]).flatten) := by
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
        | zero => simp
        | succ m' =>
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
            List.map_cons, List.isChain_cons_cons] at ih ⊢
          exact ⟨by decide, by decide, ih⟩
  rw [← hexp k]
  exact runs_expandRuns hcan

/-- Discrepancy in Section 2.6 (`paper.md:253`): on `bitLongRunCounterexample` (length `162`),
`false` has `145` bits, `18` runs, and `1` long-run escape (`128`), so the paper's `1/128` formula
checks `145 > 144 + 1/128` and marks `false` compressible, inflating the bitstream to `170` bits
(`> 162 + 2`). The repaired formula `8 * 18 + 7 * 1 = 151 ≥ 145` marks `false` uncompressible and
achieves `164 = 162 + 2` bits. -/
theorem paperBitLongRun_violates_overhead_bound :
    let s := bitLongRunCounterexample
    s.length = 162 ∧
      s.count false = 145 ∧
      numRunsOf s false = 18 ∧
      longRunEscapes 127 s false = 1 ∧
      paperBitLongRunBitList s false = true ∧
      optimalBitBitList s false = false ∧
      (encodeBitStream (paperBitLongRunBitList s) s).length = 170 ∧
      s.length + 2 < (encodeBitStream (paperBitLongRunBitList s) s).length ∧
      (encodeBitStream (optimalBitBitList s) s).length = s.length + 2 := by
  have hruns : runs bitLongRunCounterexample =
      (false, 128) :: (List.replicate 17 [(true, 1), (false, 1)]).flatten := by
    let rs : List (Bool × ℕ) :=
      (false, 128) :: (List.replicate 17 [(true, 1), (false, 1)]).flatten
    have htail_runs := runs_bool_pair_repeat 17
    have htail_can : IsCanonicalRuns ((List.replicate 17 [(true, 1), (false, 1)]).flatten) := by
      rw [← htail_runs]
      exact isCanonicalRuns_runs _
    have hcan : IsCanonicalRuns rs := by
      refine isCanonicalRuns_iff.mpr ⟨?_, ?_⟩
      · intro p hp
        simp only [rs, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · omega
        · exact (isCanonicalRuns_iff.mp htail_can).1 p hp'
      · have htail_chain := (isCanonicalRuns_iff.mp htail_can).2
        have h17 : (List.replicate 17 [(true, 1), (false, 1)]).flatten =
            (true, 1) :: (false, 1) :: (List.replicate 16 [(true, 1), (false, 1)]).flatten := by
          rw [show (17 : ℕ) = 16 + 1 from rfl, List.replicate_succ, List.flatten_cons]
          rfl
        rw [h17] at htail_chain
        simp only [rs, h17, List.map_cons, List.isChain_cons_cons] at htail_chain ⊢
        exact ⟨by decide, htail_chain⟩
    have hexp : expandRuns rs = bitLongRunCounterexample := by
      have htail_exp : expandRuns ((List.replicate 17 [(true, 1), (false, 1)]).flatten) =
          (List.replicate 17 [true, false]).flatten := by
        rw [← htail_runs, expandRuns_runs]
      simp only [rs, bitLongRunCounterexample, expandRuns_cons, htail_exp]
    rw [← hexp]
    exact runs_expandRuns hcan
  have hlen : bitLongRunCounterexample.length = 162 := by
    unfold bitLongRunCounterexample
    have h17 : ((List.replicate 17 [true, false]).flatten).length = 34 := by decide
    rw [List.length_append, List.length_replicate, h17]
  have hcnt0 : bitLongRunCounterexample.count false = 145 := by
    unfold bitLongRunCounterexample
    have h17 : ((List.replicate 17 [true, false]).flatten).count false = 17 := by decide
    rw [List.count_append, List.count_replicate_self, h17]
  have hcnt1 : bitLongRunCounterexample.count true = 17 := by
    unfold bitLongRunCounterexample
    have h17 : ((List.replicate 17 [true, false]).flatten).count true = 17 := by decide
    have h0 : (List.replicate 128 false).count true = 0 := by simp
    rw [List.count_append, h0, h17]
  have hnum0 : numRunsOf bitLongRunCounterexample false = 18 := by
    rw [numRunsOf_eq_filter_length, hruns]; decide
  have hnum1 : numRunsOf bitLongRunCounterexample true = 17 := by
    rw [numRunsOf_eq_filter_length, hruns]; decide
  have hesc0 : longRunEscapes 127 bitLongRunCounterexample false = 1 := by
    rw [longRunEscapes_eq_filter_sum, hruns]; decide
  have hesc1 : longRunEscapes 127 bitLongRunCounterexample true = 0 := by
    rw [longRunEscapes_eq_filter_sum, hruns]; decide
  have hpaper0 : paperBitLongRunBitList bitLongRunCounterexample false = true := by
    unfold paperBitLongRunBitList
    rw [hcnt0, hnum0, hesc0]
    norm_num
  have hpaper1 : paperBitLongRunBitList bitLongRunCounterexample true = false := by
    unfold paperBitLongRunBitList
    rw [hcnt1, hnum1, hesc1]
    norm_num
  have hopt0 : optimalBitBitList bitLongRunCounterexample false = false := by
    unfold optimalBitBitList
    rw [hcnt0, hnum0, hesc0]
    decide
  have hopt1 : optimalBitBitList bitLongRunCounterexample true = false := by
    unfold optimalBitBitList
    rw [hcnt1, hnum1, hesc1]
    decide
  have huniv_bool : (Finset.univ : Finset Bool) = {false, true} := by decide
  have hlen_paper :
      (encodeBitStream (paperBitLongRunBitList bitLongRunCounterexample)
        bitLongRunCounterexample).length = 170 := by
    unfold encodeBitStream
    rw [List.length_cons, List.length_cons, length_encodeBitPayload, huniv_bool,
      Finset.sum_pair (by decide : (false : Bool) ≠ true)]
    rw [hpaper0, hpaper1, hnum0, hesc0, hcnt1]
    simp
  have hlen_opt :
      (encodeBitStream (optimalBitBitList bitLongRunCounterexample)
        bitLongRunCounterexample).length = bitLongRunCounterexample.length + 2 := by
    unfold encodeBitStream
    rw [List.length_cons, List.length_cons, length_encodeBitPayload, huniv_bool,
      Finset.sum_pair (by decide : (false : Bool) ≠ true)]
    rw [hopt0, hopt1, hcnt0, hcnt1, hlen]
    simp
  refine ⟨hlen, hcnt0, hnum0, hesc0, hpaper0, hopt0, hlen_paper, ?_, hlen_opt⟩
  omega

end BitLevelOptimalityAndDiscrepancy

end Papers.arxiv_1501_05542
