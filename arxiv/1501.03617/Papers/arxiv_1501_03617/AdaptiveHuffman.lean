module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marghny H. Mohamed, Yousef B. Mahdy, Wafaa
   Abd El-Wahed Shaban, "Confidential Algorithm for Golden Cryptography Using Haar Wavelet",
   arXiv:1501.03617, https://arxiv.org/abs/1501.03617. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# Synchronized Adaptive Huffman Compression (Section I.A & Algorithms 1–2)

Formalization of one-pass synchronized adaptive Huffman coding (`paper.md:30-48`,
Algorithms 1–2) built directly on `Cslib.Algorithms.Lean.Huffman` (`CodeTree`, `huffman`,
`huffman_spec`, `huffman_optimal`) and `Cslib.Crypto` (`Byte`, `byteBitsBE`, `byteOfBitsBE`).

Both encoder and decoder begin from the same initial tree consisting of a single NYT
(not-yet-transmitted) node `none` of weight `0`, and apply the identical deterministic state
update after each symbol, keeping encoding and decoding permanently synchronized.

## Main definitions

* `AdaptiveState`: synchronized encoder/decoder frequency state (`seen` symbols and `count`).
* `AdaptiveState.initial`, `AdaptiveState.update`, `AdaptiveState.tree`: initial single-NYT
  state, deterministic update procedure, and optimal Huffman `CodeTree (Option Byte)` built via
  `Cslib.Algorithms.Lean.Huffman.huffman`.
* `adaptiveEncode`, `adaptiveDecode`: one-pass adaptive bit-stream encoder and decoder.
* `packBitsToBytes`, `unpackBytesToBits`: lossless bit-stream to byte-list framing.
* `adaptiveCompressBytes`, `adaptiveDecompressBytes`: byte-oriented adaptive Huffman compression
  used by Algorithms 1 and 2 (`paper.md:331, 424`).

## Main results

* `AdaptiveState.tree_initial`: initial tree is a single NYT leaf (`CodeTree.leaf none`).
* `AdaptiveState.tree_optimal`: at every step, the synchronized tree achieves minimum weighted
  external path length (via `Cslib.Algorithms.Lean.Huffman.huffman_optimal`).
* `adaptiveDecode_adaptiveEncode`: exact lossless bit-stream round-trip for every byte list.
* `adaptiveDecompressBytes_adaptiveCompressBytes`: exact lossless byte-stream round-trip for
  every byte list.
-/

public section

namespace Papers.arxiv_1501_03617

open Cslib.Algorithms.Lean.Huffman Cslib.Crypto

/-- Synchronized encoder/decoder state for one-pass adaptive Huffman coding (`paper.md:34`).
`seen` lists the symbols transmitted so far; `count b` tracks the observed frequency of byte `b`. -/
@[ext]
structure AdaptiveState where
  /-- Distinct symbols transmitted so far. -/
  seen : List Byte
  /-- Empirical frequency count for each byte. -/
  count : Byte → ℕ

namespace AdaptiveState

/-- Initial adaptive state before any symbol is transmitted: no seen symbols, all counts `0`. -/
def initial : AdaptiveState where
  seen := []
  count := fun _ ↦ 0

/-- Deterministic update rule applied identically by transmitter and receiver (`paper.md:34`). -/
def update (st : AdaptiveState) (b : Byte) : AdaptiveState where
  seen := if b ∈ st.seen then st.seen else b :: st.seen
  count := fun x ↦ if x = b then st.count x + 1 else st.count x

/-- Symbol weight in the adaptive tree: the NYT node (`none`) has weight `0`, and each seen
symbol `some b` has weight `st.count b` (`paper.md:34`). -/
def weight (st : AdaptiveState) : Option Byte → ℕ
  | none => 0
  | some b => st.count b

/-- Active leaf alphabet `none :: st.seen.map some`, always containing the NYT node `none`. -/
def alphabet (st : AdaptiveState) : List (Option Byte) :=
  none :: st.seen.map some

/-- The synchronized Huffman code tree constructed from the current symbol weights via
`Cslib.Algorithms.Lean.Huffman.huffman`. -/
def tree (st : AdaptiveState) : CodeTree (Option Byte) :=
  (huffman st.weight st.alphabet).getD (.leaf none)

/-- `st.alphabet` is always nonempty because it contains the NYT node `none`. -/
theorem alphabet_ne_nil (st : AdaptiveState) : st.alphabet ≠ [] := by
  simp [alphabet]

/-- `update` preserves duplicate-freeness of `st.seen`. -/
theorem nodup_seen_update {st : AdaptiveState} (h : st.seen.Nodup) (b : Byte) :
    (st.update b).seen.Nodup := by
  simp only [update]
  split_ifs with hb
  · exact h
  · exact List.nodup_cons.mpr ⟨hb, h⟩

/-- If `st.seen` has no duplicates, then `st.alphabet` has no duplicates. -/
theorem nodup_alphabet {st : AdaptiveState} (h : st.seen.Nodup) : st.alphabet.Nodup := by
  simp only [alphabet, List.nodup_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
    not_false_eq_true, true_and]
  exact h.map (Option.some_injective Byte)

/-- Specification of `st.tree`: `huffman` succeeds with `some st.tree` whose leaves are a
permutation of `st.alphabet`. -/
theorem huffman_eq_some_tree (st : AdaptiveState) :
    huffman st.weight st.alphabet = some st.tree ∧ st.tree.leaves.Perm st.alphabet := by
  obtain ⟨T, hT, _, hperm⟩ := huffman_spec (w := st.weight) (syms := st.alphabet)
    (alphabet_ne_nil st) (fun _ _ ↦ Nat.zero_le _)
  have htree : st.tree = T := by simp [tree, hT]
  rw [htree]
  exact ⟨hT, hperm⟩

/-- The NYT node `none` is always a leaf of `st.tree`. -/
theorem mem_leaves_nyt (st : AdaptiveState) : none ∈ st.tree.leaves := by
  have hperm := (huffman_eq_some_tree st).2
  exact hperm.mem_iff.mpr (by simp [alphabet])

/-- Every seen symbol `b ∈ st.seen` is a leaf of `st.tree`. -/
theorem mem_leaves_of_mem_seen {st : AdaptiveState} {b : Byte} (hb : b ∈ st.seen) :
    some b ∈ st.tree.leaves := by
  have hperm := (huffman_eq_some_tree st).2
  exact hperm.mem_iff.mpr (by simp [alphabet, hb])

/-- Initial tree verification (`paper.md:34`): before any symbol is transmitted, the tree
consists of the single NYT leaf `CodeTree.leaf none`. -/
theorem tree_initial : initial.tree = .leaf none := by
  have hperm := (huffman_eq_some_tree initial).2
  have hlen : initial.tree.leaves.length = 1 := by
    rw [hperm.length_eq]
    simp [alphabet, initial]
  have hmem := mem_leaves_nyt initial
  cases hT : initial.tree with
  | leaf a =>
    rw [hT, CodeTree.leaves] at hmem
    simp only [List.mem_singleton] at hmem
    rw [hmem]
  | branch l r =>
    rw [hT, CodeTree.leaves, List.length_append] at hlen
    have hl' : 0 < l.leaves.length := List.length_pos_iff.mpr (CodeTree.leaves_ne_nil l)
    have hr' : 0 < r.leaves.length := List.length_pos_iff.mpr (CodeTree.leaves_ne_nil r)
    omega

/-- Optimality of the synchronized adaptive tree at every step (via
`Cslib.Algorithms.Lean.Huffman.huffman_optimal`): `st.tree` minimizes weighted external path
length among all code trees over `st.alphabet`. -/
theorem tree_optimal (st : AdaptiveState) (T' : CodeTree (Option Byte))
    (hT' : T'.leaves.Perm st.alphabet) :
    st.tree.weightedPathLength st.weight ≤ T'.weightedPathLength st.weight :=
  huffman_optimal (fun _ _ ↦ Nat.zero_le _) (huffman_eq_some_tree st).1 T' hT'

/-- When at least one symbol has been seen, `st.tree` is an internal branch (not a single leaf). -/
theorem exists_branch_of_seen_ne_nil {st : AdaptiveState} (hne : st.seen ≠ []) :
    ∃ l r, st.tree = .branch l r := by
  have hperm := (huffman_eq_some_tree st).2
  have hlen : 2 ≤ st.tree.leaves.length := by
    rw [hperm.length_eq]
    cases h : st.seen with
    | nil => exact absurd h hne
    | cons x xs => simp [alphabet, h]
  cases hT : st.tree with
  | leaf a =>
    rw [hT] at hlen
    simp [CodeTree.leaves] at hlen
  | branch l r => exact ⟨l, r, rfl⟩

/-- Every codeword in a non-leaf `CodeTree` has positive length. -/
private theorem codeword_ne_nil_of_branch {α : Type*} {l r : CodeTree α} {a : α} {c : List Bool}
    (hmem : (a, c) ∈ (CodeTree.branch l r).codewords) : c ≠ [] := by
  simp only [CodeTree.codewords, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨⟨_, _⟩, _, h⟩ | ⟨⟨_, _⟩, _, h⟩
  · intro hc
    have h2 : false :: _ = c := congrArg Prod.snd h
    rw [hc] at h2
    simp at h2
  · intro hc
    have h2 : true :: _ = c := congrArg Prod.snd h
    rw [hc] at h2
    simp at h2

/-- Encode one byte `b` in state `st`: if `b` has already been seen, emit its Huffman codeword;
otherwise emit the NYT codeword followed by the 8-bit big-endian byte representation. -/
def encodeSym (st : AdaptiveState) (b : Byte) : List Bool :=
  if b ∈ st.seen then
    (st.tree.encodeSym (some b)).getD []
  else
    (st.tree.encodeSym none).getD [] ++ byteBitsBE b

/-- Every encoded symbol produces a nonempty bit sequence. -/
theorem encodeSym_ne_nil (st : AdaptiveState) (b : Byte) : st.encodeSym b ≠ [] := by
  simp only [encodeSym]
  split_ifs with hb
  · have hne : st.seen ≠ [] := by
      intro h
      rw [h] at hb
      exact List.not_mem_nil hb
    obtain ⟨l, r, hT⟩ := exists_branch_of_seen_ne_nil hne
    obtain ⟨c, hc⟩ := CodeTree.exists_encodeSym_of_mem_leaves (mem_leaves_of_mem_seen hb)
    have hmem : (some b, c) ∈ st.tree.codewords := CodeTree.mem_codewords_of_encodeSym hc
    rw [hc, Option.getD_some]
    rw [hT] at hmem
    exact codeword_ne_nil_of_branch hmem
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_nil, byteBitsBE,
      Cslib.BitString.length_binaryWord b.isLt] at hlen
    omega

/-- Decode one byte from `bits` using the synchronized tree `st.tree`. -/
def decodeSym (st : AdaptiveState) (bits : List Bool) : Option (Byte × List Bool) :=
  match st.tree.decodeOne bits with
  | some (some b, rest) => some (b, rest)
  | some (none, rest) =>
    if 8 ≤ rest.length then
      some (byteOfBitsBE (rest.take 8), rest.drop 8)
    else
      none
  | none => none

/-- Decoding a symbol strictly decreases the remaining bit-stream length. -/
theorem decodeSym_length_lt {st : AdaptiveState} {bits rest : List Bool} {b : Byte}
    (h : st.decodeSym bits = some (b, rest)) : rest.length < bits.length := by
  simp only [decodeSym] at h
  cases hT : st.tree with
  | leaf a =>
    have hnyt := mem_leaves_nyt st
    rw [hT, CodeTree.leaves, List.mem_singleton] at hnyt
    subst hnyt
    rw [hT] at h
    simp only [CodeTree.decodeOne] at h
    split_ifs at h with h8
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, List.length_drop]
      omega
  | branch l r =>
    rw [hT] at h
    cases hd : CodeTree.decodeOne (CodeTree.branch l r) bits with
    | none =>
      simp only [hd] at h
      simp at h
    | some p =>
      rcases p with ⟨sym, rem⟩
      have hlt := CodeTree.decodeOne_branch_length_lt hd
      simp only [hd] at h
      cases sym with
      | some a =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact hlt
      | none =>
        dsimp only at h
        split_ifs at h with h8
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2, List.length_drop]
          omega

/-- Single-symbol round-trip synchronization:
`decodeSym st (encodeSym st b ++ tail) = some (b, tail)`. -/
theorem decodeSym_encodeSym_append (st : AdaptiveState) (b : Byte) (tail : List Bool) :
    st.decodeSym (st.encodeSym b ++ tail) = some (b, tail) := by
  simp only [encodeSym]
  split_ifs with hb
  · obtain ⟨c, hc⟩ := CodeTree.exists_encodeSym_of_mem_leaves (mem_leaves_of_mem_seen hb)
    have hmem := CodeTree.mem_codewords_of_encodeSym hc
    rw [hc, Option.getD_some, decodeSym, CodeTree.decodeOne_append_of_mem_codewords hmem tail]
  · obtain ⟨c, hc⟩ := CodeTree.exists_encodeSym_of_mem_leaves (mem_leaves_nyt st)
    have hmem := CodeTree.mem_codewords_of_encodeSym hc
    rw [hc, Option.getD_some, List.append_assoc, decodeSym,
      CodeTree.decodeOne_append_of_mem_codewords hmem (byteBitsBE b ++ tail)]
    have hlen : (byteBitsBE b).length = 8 := by
      simp [byteBitsBE, Cslib.BitString.length_binaryWord b.isLt]
    have h8 : 8 ≤ (byteBitsBE b ++ tail).length := by
      rw [List.length_append, hlen]
      omega
    dsimp only
    simp only [h8, ↓reduceIte]
    have htake : (byteBitsBE b ++ tail).take 8 = byteBitsBE b := by
      rw [← hlen, List.take_left]
    have hdrop : (byteBitsBE b ++ tail).drop 8 = tail := by
      rw [← hlen, List.drop_left]
    rw [htake, hdrop, byteOfBitsBE_byteBitsBE]

/-- Stateful one-pass adaptive Huffman bit-stream encoder. -/
def encodeStreamAux (st : AdaptiveState) : List Byte → List Bool
  | [] => []
  | b :: rest => st.encodeSym b ++ encodeStreamAux (st.update b) rest

/-- Stateful one-pass adaptive Huffman bit-stream decoder. -/
def decodeStreamAux (st : AdaptiveState) (bits : List Bool) : Option (List Byte) :=
  match bits with
  | [] => some []
  | b0 :: bs =>
    match h : st.decodeSym (b0 :: bs) with
    | none => none
    | some (sym, rest) =>
      have _ : rest.length < (b0 :: bs).length := decodeSym_length_lt h
      (decodeStreamAux (st.update sym) rest).map (sym :: ·)
termination_by bits.length

/-- Stateful round-trip synchronization theorem for arbitrary initial state `st`
and stream `msg`. -/
theorem decodeStreamAux_encodeStreamAux (st : AdaptiveState) (msg : List Byte) :
    decodeStreamAux st (encodeStreamAux st msg) = some msg := by
  induction msg generalizing st with
  | nil =>
    simp [encodeStreamAux, decodeStreamAux]
  | cons b rest ih =>
    simp only [encodeStreamAux]
    have hne : st.encodeSym b ++ encodeStreamAux (st.update b) rest ≠ [] := by
      intro h
      exact encodeSym_ne_nil st b (List.append_eq_nil_iff.mp h).1
    cases hbits : st.encodeSym b ++ encodeStreamAux (st.update b) rest with
    | nil => exact absurd hbits hne
    | cons b0 bs =>
      have hdec := decodeSym_encodeSym_append st b (encodeStreamAux (st.update b) rest)
      rw [hbits] at hdec
      rw [decodeStreamAux]
      split
      · rename_i heq
        rw [hdec] at heq
        simp at heq
      · rename_i sym rest' heq
        rw [hdec] at heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [ih (st.update b)]
        rfl

end AdaptiveState

/-- One-pass adaptive Huffman bit-stream encoder starting from the single-NYT initial tree
(Section I.A, `paper.md:34`). -/
def adaptiveEncode (msg : List Byte) : List Bool :=
  AdaptiveState.encodeStreamAux AdaptiveState.initial msg

/-- One-pass adaptive Huffman bit-stream decoder starting from the single-NYT initial tree
(Section I.A, `paper.md:34`). -/
def adaptiveDecode (bits : List Bool) : Option (List Byte) :=
  AdaptiveState.decodeStreamAux AdaptiveState.initial bits

/-- Exact lossless synchronization theorem for adaptive Huffman bit-stream coding:
`adaptiveDecode (adaptiveEncode msg) = some msg` for every byte list `msg`. -/
theorem adaptiveDecode_adaptiveEncode (msg : List Byte) :
    adaptiveDecode (adaptiveEncode msg) = some msg :=
  AdaptiveState.decodeStreamAux_encodeStreamAux AdaptiveState.initial msg

/-! ### Lossless Bit-to-Byte Framing for Matrix Block Encryption -/

/-- Split a bit list whose length is a multiple of `8` into big-endian bytes. -/
private def chunkBitsToBytes : List Bool → List Byte
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    byteOfBitsBE [b0, b1, b2, b3, b4, b5, b6, b7] :: chunkBitsToBytes rest
  | _ => []

/-- Recovering bits from `chunkBitsToBytes` is exact whenever `8 ∣ bits.length`. -/
private theorem bytesToBitsBE_chunkBitsToBytes (bits : List Bool) (hdiv : bits.length % 8 = 0) :
    bytesToBitsBE (chunkBitsToBytes bits) = bits := by
  match bits with
  | [] => simp [chunkBitsToBytes, bytesToBitsBE]
  | [b0] => simp at hdiv
  | [b0, b1] => simp at hdiv
  | [b0, b1, b2] => simp at hdiv
  | [b0, b1, b2, b3] => simp at hdiv
  | [b0, b1, b2, b3, b4] => simp at hdiv
  | [b0, b1, b2, b3, b4, b5] => simp at hdiv
  | [b0, b1, b2, b3, b4, b5, b6] => simp at hdiv
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    have hrest : rest.length % 8 = 0 := by
      simp only [List.length_cons] at hdiv
      omega
    simp only [chunkBitsToBytes, bytesToBitsBE]
    rw [byteBitsBE_byteOfBitsBE [b0, b1, b2, b3, b4, b5, b6, b7] rfl,
      bytesToBitsBE_chunkBitsToBytes rest hrest]
    rfl
termination_by bits.length

/-- Pack an arbitrary bit list losslessly into bytes by prepending one padding-length byte
`pad ∈ {0..7}` and right-padding the bit stream with `pad` zero bits. -/
def packBitsToBytes (bits : List Bool) : List Byte :=
  let pad : ℕ := (8 - bits.length % 8) % 8
  let header : Byte := ⟨pad, by omega⟩
  header :: chunkBitsToBytes (bits ++ List.replicate pad false)

/-- Inverse of `packBitsToBytes`: reads the header byte `pad`, converts the payload bytes back to
bits, and drops the trailing `pad` padding bits. -/
def unpackBytesToBits : List Byte → Option (List Bool)
  | [] => none
  | header :: payload =>
    let raw := bytesToBitsBE payload
    if header.val < 8 ∧ header.val ≤ raw.length then
      some (raw.take (raw.length - header.val))
    else
      none

/-- Exact lossless round-trip for bit-to-byte framing. -/
theorem unpackBytesToBits_packBitsToBytes (bits : List Bool) :
    unpackBytesToBits (packBitsToBytes bits) = some bits := by
  have hpad8 : (8 - bits.length % 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hdiv : (bits ++ List.replicate ((8 - bits.length % 8) % 8) false).length % 8 = 0 := by
    rw [List.length_append, List.length_replicate]
    omega
  have hlen : (bits ++ List.replicate ((8 - bits.length % 8) % 8) false).length =
      bits.length + (8 - bits.length % 8) % 8 := by
    rw [List.length_append, List.length_replicate]
  simp only [packBitsToBytes, unpackBytesToBits, bytesToBitsBE_chunkBitsToBytes _ hdiv, hlen,
    hpad8, Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel, List.take_left]

/-- Byte-oriented one-pass adaptive Huffman compression (`CM ← adaptiveHuffmanCoding(M')`,
Algorithm 1, `paper.md:331`). -/
def adaptiveCompressBytes (msg : List Byte) : List Byte :=
  packBitsToBytes (adaptiveEncode msg)

/-- Byte-oriented one-pass adaptive Huffman decompression
(`adaptiveHuffmanCodingDecode(CPlaintext)`, Algorithm 2, `paper.md:424`). -/
def adaptiveDecompressBytes (cm : List Byte) : Option (List Byte) :=
  (unpackBytesToBits cm).bind adaptiveDecode

/-- Exact lossless round-trip theorem for byte-oriented adaptive Huffman compression:
`adaptiveDecompressBytes (adaptiveCompressBytes msg) = some msg` for every byte list `msg`. -/
theorem adaptiveDecompressBytes_adaptiveCompressBytes (msg : List Byte) :
    adaptiveDecompressBytes (adaptiveCompressBytes msg) = some msg := by
  simp only [adaptiveDecompressBytes, adaptiveCompressBytes, unpackBytesToBits_packBitsToBytes,
    Option.bind_some]
  exact adaptiveDecode_adaptiveEncode msg

end Papers.arxiv_1501_03617
