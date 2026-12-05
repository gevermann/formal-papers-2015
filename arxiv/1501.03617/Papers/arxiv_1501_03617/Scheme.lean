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

public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1501_03617.AdaptiveHuffman
public import Papers.arxiv_1501_03617.HaarWavelet
public import Papers.arxiv_1501_03617.RecurrenceMatrices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Golden-Haar Cryptosystem, Complexity, and Security Analysis (Sections II & IV)

Formalization of Algorithms 1 and 2 (`paper.md:299-439`) and the Section IV complexity,
cryptanalysis, and correlation-coefficient properties (`paper.md:488-548`) of `arXiv:1501.03617`,
integrating `AdaptiveHuffman` (built on `Cslib.Algorithms.Lean.Huffman`), `RecurrenceMatrices`,
`HaarWavelet`, and `Cslib.Crypto.HMAC.hmacSHA256`.

## Main definitions

* `RecurrenceKind`, `fibBaseMatrix`, `keyMatrix`: selection of Fibonacci (`Q_p^n`), Lucas
  (`L^{(n)}`), or ELC (`E^{(n)}`) golden matrix followed by zero-padding, `l`-level 2D Haar
  wavelet transform, and additive perturbation (`paper.md:313-315, 340-348`).
* `stringToAsciiBytes`, `asciiBytesToString`: ASCII byte conversion (`paper.md:303, 386`).
* `packOneBlock`, `packBlocks`, `unpackOneBlock`, `unpackBlocks`: `Z × Z` matrix block packing
  with `-1` sentinel padding (`paper.md:349-369`) and exact sentinel-stripping unpacking.
* `CiphertextPacket`, `DecryptionResult`, `senderEncrypt`, `receiverDecrypt`: full sender
  (Algorithm 1) and receiver (Algorithm 2) pipelines with `Cslib.Crypto.HMAC.hmacSHA256`.
* `blockEncryptTime`: schoolbook matrix-multiplication encryption time formula (`paper.md:508`).
* `sampleMean`, `sampleCovSum`, `sampleVarSum`, `pearsonCorr`: sample Pearson correlation
  coefficient (`paper.md:512`).

## Main results

* `unpackBlocks_packBlocks`: exact recovery of any compressed byte list from `-1`-padded
  `Z × Z` blocks (`Z ≥ 1`).
* `sender_receiver_correct`, `sender_receiver_ascii_correct`: end-to-end round-trip decryption
  and HMAC-SHA-256 authentication whenever `E * invE = 1` and `Z ≥ 1`.
* `receiver_detects_tampering`, `receiver_detects_modified_tag`: integrity failure detection.
* `blockEncryptTime_eq_ops`: exact arithmetic operation counts (`G * Z^3` multiplications and
  `G * Z^2 * (Z - 1)` additions) matching `paper.md:508`.
* `block_encrypt_linear`, `known_compressed_block_recovers_E`,
  `known_perturbation_recovers_padded_golden`: formal clarification of the Section IV linearity
  and one-wayness claims (`paper.md:507, 509`).
* `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `pearsonCorr_neg_self`,
  `pearsonCorr_pos_affine`, `pearsonCorr_nonidentical_witness`: Pearson correlation properties
  and affine-invariance clarification (`paper.md:512`).
* `end_to_end_nonvacuity_witness`: unconditional concrete witness encrypting and authenticating
  `"meet me"` using the perturbed `L = 1` Section IV Haar key matrix.
-/

public section

namespace Papers.arxiv_1501_03617

open Cslib.Crypto Cslib.Crypto.HMAC

/-! ### Key Generation: Recurrence Selection, Haar Transform, and Perturbation -/

/-- Type of recurrence relation selected by key parameter `r` (`paper.md:313, 322`). -/
inductive RecurrenceKind : Type
  | fibonacci
  | lucas
  | elc
  deriving DecidableEq, Repr

/-- Dimension of the base recurrence matrix before power-of-two padding. -/
def recurrenceDim : RecurrenceKind → ℕ → ℕ
  | .fibonacci, p => p + 1
  | .lucas, _ => 2
  | .elc, _ => 2

/-- Computable generalized Fibonacci base matrix `Q_p^n` over `ℚ`. -/
def fibBaseMatrix (p : ℕ) (n : ℤ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ :=
  if p = 0 then 1 else genFibQPowerFormula ℚ p n

/-- `fibBaseMatrix p n` agrees with the exact matrix group power `(Q_p)^n` for all `p : ℕ`,
`n : ℤ`. -/
theorem fibBaseMatrix_eq_zpow (p : ℕ) (n : ℤ) :
    fibBaseMatrix p n =
      ((genFibQUnit ℚ p ^ n : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ)ˣ) :
        Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ) := by
  cases p with
  | zero =>
    simp [fibBaseMatrix, genFibQUnit_zero_zpow]
  | succ q =>
    have hp : 1 ≤ q + 1 := Nat.succ_pos q
    simp [fibBaseMatrix, genFibQUnit_zpow_eq_formula ℚ hp n]

/-- Base golden matrix `G` selected by `r ∈ {fibonacci, lucas, elc}` (`paper.md:313, 342`). -/
def baseGoldenMatrix (r : RecurrenceKind) (p : ℕ) (n : ℤ) :
    Matrix (Fin (recurrenceDim r p)) (Fin (recurrenceDim r p)) ℚ :=
  match r with
  | .fibonacci => fibBaseMatrix p n
  | .lucas => lucasMatrix ℚ n
  | .elc => elcMatrix ℚ n

/-- Encryption key matrix `E = Haar2D_l(pad(G)) + perturbation`
(Algorithm 1, `paper.md:347-348`). -/
def keyMatrix (r : RecurrenceKind) (p : ℕ) (n : ℤ) (k l : ℕ) (hl : l ≤ k)
    (perturbation : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ :=
  haar2DLevel ℚ (by norm_num) k l hl (padMatrix (baseGoldenMatrix r p n)) + perturbation

/-! ### ASCII Encoding (`paper.md:303, 327, 386`) -/

/-- Map each character of a string to its low byte (`M' ← ASCII(M)`, `paper.md:327`). -/
def stringToAsciiBytes (s : String) : List Byte :=
  s.toList.map fun c ↦ ⟨c.toNat % 256, Nat.mod_lt _ (by omega)⟩

/-- Map a byte list back to a string (`paper.md:386`). -/
def asciiBytesToString (bs : List Byte) : String :=
  String.ofList (bs.map fun b ↦ Char.ofNat b.val)

/-- Lossless ASCII round-trip for every valid ASCII string (`c.toNat < 128`). -/
theorem asciiBytesToString_stringToAsciiBytes (s : String)
    (h : ∀ c ∈ s.toList, c.toNat < 128) :
    asciiBytesToString (stringToAsciiBytes s) = s := by
  simp only [asciiBytesToString, stringToAsciiBytes, List.map_map]
  have hmap :
      List.map ((fun b : Byte ↦ Char.ofNat b.val) ∘
        fun c : Char ↦ (⟨c.toNat % 256, Nat.mod_lt _ (by omega)⟩ : Byte)) s.toList =
        List.map id s.toList := by
    refine List.map_congr_left ?_
    intro c hc
    have hlt : c.toNat < 128 := h c hc
    have hmod : c.toNat % 256 = c.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [Function.comp_apply, id_eq, hmod, Char.ofNat_toNat]
  rw [hmap, List.map_id, String.ofList_toList]

/-! ### Block Packing with `-1` Sentinel Padding and Unpacking (Algorithms 1 & 2) -/

/-- Pack up to `Z * Z` bytes into a single `Z × Z` rational matrix in row-major order, padding
unused positions with `-1` (`m2[i, j] ← -1`, Algorithm 1, `paper.md:360-369`). -/
def packOneBlock (Z : ℕ) (chunk : List Byte) : Matrix (Fin Z) (Fin Z) ℚ :=
  Matrix.of fun i j ↦
    match chunk[i.val * Z + j.val]? with
    | some b => (b.val : ℚ)
    | none => -1

/-- Partition a compressed byte stream `cm` into `Z × Z` matrices (`Z ≥ 1`), padding the final
incomplete block with `-1` (Algorithm 1, `paper.md:349-369`). -/
def packBlocks (Z : ℕ) (hZ : 1 ≤ Z) (cm : List Byte) : List (Matrix (Fin Z) (Fin Z) ℚ) :=
  match cm with
  | [] => []
  | b :: bs =>
    have hpos : 0 < Z * Z := Nat.mul_pos hZ hZ
    have _ : ((b :: bs).drop (Z * Z)).length < (b :: bs).length := by
      rw [List.length_drop, List.length_cons]
      omega
    packOneBlock Z (b :: bs) :: packBlocks Z hZ ((b :: bs).drop (Z * Z))
termination_by cm.length

/-- Flatten a `Z × Z` matrix in row-major order (`Z ≥ 1`). -/
def flattenBlock (Z : ℕ) (hZ : 1 ≤ Z) (M : Matrix (Fin Z) (Fin Z) ℚ) : List ℚ :=
  (List.finRange (Z * Z)).map fun idx ↦
    M ⟨idx.val / Z, Nat.div_lt_of_lt_mul idx.isLt⟩ ⟨idx.val % Z, Nat.mod_lt _ hZ⟩

/-- Decode a rational matrix entry back to a `Byte` if it represents an integer in `[0, 255]`,
filtering out `-1` padding sentinels. -/
def decodeBlockEntry (q : ℚ) : Option Byte :=
  if h : q.den = 1 ∧ 0 ≤ q.num ∧ q.num < 256 then
    some ⟨q.num.toNat, by omega⟩
  else
    none

/-- Every cast `Byte` decodes back to itself. -/
theorem decodeBlockEntry_byte (b : Byte) : decodeBlockEntry (b.val : ℚ) = some b := by
  have hden : ((b.val : ℚ)).den = 1 := Rat.den_natCast b.val
  have hnum : ((b.val : ℚ)).num = (b.val : ℤ) := Rat.num_natCast b.val
  have hlt : b.val < 256 := b.isLt
  have hcond : ((b.val : ℚ)).den = 1 ∧ 0 ≤ ((b.val : ℚ)).num ∧ ((b.val : ℚ)).num < 256 := by
    rw [hden, hnum]
    omega
  rw [decodeBlockEntry]
  simp [hcond, hnum]

/-- The `-1` padding sentinel decodes to `none`. -/
theorem decodeBlockEntry_neg_one : decodeBlockEntry (-1 : ℚ) = none := by
  simp [decodeBlockEntry]

/-- Unpack one `Z × Z` matrix block back into its unpadded bytes. -/
def unpackOneBlock (Z : ℕ) (hZ : 1 ≤ Z) (M : Matrix (Fin Z) (Fin Z) ℚ) : List Byte :=
  (flattenBlock Z hZ M).filterMap decodeBlockEntry

/-- Unpack a sequence of `Z × Z` blocks back into the compressed byte stream. -/
def unpackBlocks (Z : ℕ) (hZ : 1 ≤ Z) (blocks : List (Matrix (Fin Z) (Fin Z) ℚ)) : List Byte :=
  blocks.flatMap (unpackOneBlock Z hZ)

/-- Helper: `filterMap` over `finRange n` indexing into `chunk[k]?` recovers `chunk.take n`. -/
private theorem filterMap_finRange_getElem? (n : ℕ) (chunk : List Byte) :
    (List.finRange n).filterMap (fun k : Fin n ↦ chunk[k.val]?) = chunk.take n := by
  induction n generalizing chunk with
  | zero => simp
  | succ n ih =>
    cases chunk with
    | nil =>
      simp only [List.take_nil, List.filterMap_eq_nil_iff]
      intro k _
      simp
    | cons x xs =>
      rw [List.finRange_succ, List.filterMap_cons, List.take_succ_cons]
      simp only [Fin.val_zero, List.getElem?_cons_zero]
      congr 1
      rw [List.filterMap_map]
      exact ih xs

/-- Single-block packing/unpacking identity: `unpackOneBlock Z hZ (packOneBlock Z chunk)`
equals `chunk.take (Z * Z)`. -/
theorem unpackOneBlock_packOneBlock (Z : ℕ) (hZ : 1 ≤ Z) (chunk : List Byte) :
    unpackOneBlock Z hZ (packOneBlock Z chunk) = chunk.take (Z * Z) := by
  simp only [unpackOneBlock, flattenBlock, List.filterMap_map]
  have hfn :
      (decodeBlockEntry ∘ fun idx : Fin (Z * Z) ↦
        packOneBlock Z chunk ⟨idx.val / Z, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % Z, Nat.mod_lt _ hZ⟩) =
      fun idx : Fin (Z * Z) ↦ chunk[idx.val]? := by
    funext idx
    have hdivmod : idx.val / Z * Z + idx.val % Z = idx.val := by
      rw [mul_comm]
      exact Nat.div_add_mod idx.val Z
    simp only [Function.comp_apply, packOneBlock, Matrix.of_apply, hdivmod]
    cases hget : chunk[idx.val]? with
    | none => exact decodeBlockEntry_neg_one
    | some b => exact decodeBlockEntry_byte b
  rw [hfn]
  exact filterMap_finRange_getElem? (Z * Z) chunk

/-- Full multi-block packing/unpacking round-trip theorem:
`unpackBlocks Z hZ (packBlocks Z hZ cm) = cm` for every `Z ≥ 1` and every byte list `cm`. -/
theorem unpackBlocks_packBlocks (Z : ℕ) (hZ : 1 ≤ Z) (cm : List Byte) :
    unpackBlocks Z hZ (packBlocks Z hZ cm) = cm := by
  match cm with
  | [] => simp [packBlocks, unpackBlocks]
  | b :: bs =>
    have hpos : 0 < Z * Z := Nat.mul_pos hZ hZ
    have _ : ((b :: bs).drop (Z * Z)).length < (b :: bs).length := by
      rw [List.length_drop, List.length_cons]
      omega
    rw [packBlocks, unpackBlocks, List.flatMap_cons, unpackOneBlock_packOneBlock,
      ← unpackBlocks, unpackBlocks_packBlocks Z hZ ((b :: bs).drop (Z * Z)),
      List.take_append_drop]
termination_by cm.length

/-! ### Algorithms 1 & 2: Full Authenticated Encryption and Decryption Pipeline -/

/-- Transmitted ciphertext packet consisting of encrypted `Z × Z` matrix blocks and the
HMAC-SHA-256 authentication tag over the compressed data (`paper.md:316-317, 338`). -/
@[ext]
structure CiphertextPacket (Z : ℕ) where
  /-- Sequence of encrypted `Z × Z` matrix blocks `C_i = CG_i * E`. -/
  blocks : List (Matrix (Fin Z) (Fin Z) ℚ)
  /-- HMAC-SHA-256 tag over the compressed data `CM`. -/
  macTag : FixedBytes 32

/-- Output of the receiver-side decryption and HMAC verification pipeline (Algorithm 2). -/
@[ext]
structure DecryptionResult where
  /-- Decrypted compressed byte stream `CPlaintext`. -/
  compressedData : List Byte
  /-- Decompressed plaintext bytes (`some M'` on valid adaptive-Huffman stream). -/
  plaintext : Option (List Byte)
  /-- Whether `HMAC(hmacKey, CPlaintext) = macTag` (`"Equality"` vs `"Data attack"`). -/
  macVerified : Bool

/-- Algorithm 1 (sender side, `paper.md:318-376`):
1. Compress `msg` via one-pass adaptive Huffman coding to obtain `CM`;
2. Compute `HMAC-SHA-256` over `CM`;
3. Pack `CM` into `Z × Z` blocks with `-1` padding and right-multiply each block by `E`. -/
def senderEncrypt {Z : ℕ} (hZ : 1 ≤ Z) (E : Matrix (Fin Z) (Fin Z) ℚ)
    (hmacKey msg : List Byte) : CiphertextPacket Z :=
  let cm := adaptiveCompressBytes msg
  { blocks := (packBlocks Z hZ cm).map (· * E)
    macTag := hmacSHA256 hmacKey cm }

/-- Algorithm 2 (receiver side, `paper.md:393-439`):
1. Right-multiply each ciphertext block by `invE = E⁻¹`;
2. Unpack the `Z × Z` blocks (stripping `-1` padding) to recover `CPlaintext`;
3. Decompress `CPlaintext` via adaptive Huffman decoding;
4. Recompute `HMAC-SHA-256` on `CPlaintext` and compare against the received tag. -/
def receiverDecrypt {Z : ℕ} (hZ : 1 ≤ Z) (invE : Matrix (Fin Z) (Fin Z) ℚ)
    (hmacKey : List Byte) (pkt : CiphertextPacket Z) : DecryptionResult :=
  let cm' := unpackBlocks Z hZ (pkt.blocks.map (· * invE))
  let obtMac := hmacSHA256 hmacKey cm'
  { compressedData := cm'
    plaintext := adaptiveDecompressBytes cm'
    macVerified := decide (obtMac = pkt.macTag) }

/-- End-to-end correctness theorem for Algorithms 1 and 2:
whenever `Z ≥ 1` and `E * invE = 1`, decrypting `senderEncrypt hZ E hmacKey msg` recovers the
exact compressed stream, recovers the exact original byte message `msg`, and passes HMAC-SHA-256
verification (`macVerified = true`). -/
theorem sender_receiver_correct {Z : ℕ} (hZ : 1 ≤ Z) {E invE : Matrix (Fin Z) (Fin Z) ℚ}
    (hinv : E * invE = 1) (hmacKey msg : List Byte) :
    let res := receiverDecrypt hZ invE hmacKey (senderEncrypt hZ E hmacKey msg)
    res.compressedData = adaptiveCompressBytes msg ∧
    res.plaintext = some msg ∧
    res.macVerified = true := by
  have hblocks :
      ((packBlocks Z hZ (adaptiveCompressBytes msg)).map (· * E)).map (· * invE) =
        packBlocks Z hZ (adaptiveCompressBytes msg) := by
    rw [List.map_map]
    refine List.map_id'' ?_ _
    intro B
    simp only [Function.comp_apply, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hcm :
      unpackBlocks Z hZ
        (((packBlocks Z hZ (adaptiveCompressBytes msg)).map (· * E)).map (· * invE)) =
      adaptiveCompressBytes msg := by
    rw [hblocks]
    exact unpackBlocks_packBlocks Z hZ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [senderEncrypt, receiverDecrypt, hcm]
  · simp only [senderEncrypt, receiverDecrypt, hcm]
    exact adaptiveDecompressBytes_adaptiveCompressBytes msg
  · simp only [senderEncrypt, receiverDecrypt, hcm, decide_true]

/-- End-to-end ASCII string round-trip corollary for Algorithms 1 and 2 (`paper.md:303, 386`). -/
theorem sender_receiver_ascii_correct {Z : ℕ} (hZ : 1 ≤ Z) {E invE : Matrix (Fin Z) (Fin Z) ℚ}
    (hinv : E * invE = 1) (hmacKey : List Byte) (s : String)
    (hs : ∀ c ∈ s.toList, c.toNat < 128) :
    let res := receiverDecrypt hZ invE hmacKey
      (senderEncrypt hZ E hmacKey (stringToAsciiBytes s))
    res.plaintext.map asciiBytesToString = some s ∧ res.macVerified = true := by
  have h := sender_receiver_correct hZ hinv hmacKey (stringToAsciiBytes s)
  refine ⟨?_, h.2.2⟩
  rw [h.2.1, Option.map_some, asciiBytesToString_stringToAsciiBytes s hs]

/-- Integrity detection theorem (Algorithm 2, `paper.md:433-437`): if a tampered packet decrypts
to a compressed stream whose HMAC-SHA-256 differs from the packet's tag, verification returns
`false` (`"Data attack"`). -/
theorem receiver_detects_tampering {Z : ℕ} (hZ : 1 ≤ Z) (invE : Matrix (Fin Z) (Fin Z) ℚ)
    (hmacKey : List Byte) (pkt : CiphertextPacket Z)
    (htamper : hmacSHA256 hmacKey (unpackBlocks Z hZ (pkt.blocks.map (· * invE))) ≠ pkt.macTag) :
    (receiverDecrypt hZ invE hmacKey pkt).macVerified = false := by
  simp [receiverDecrypt, htamper]

/-- Concrete tamper-detection corollary: altering any single byte of the transmitted MAC tag
causes verification to reject (`macVerified = false`). -/
theorem receiver_detects_modified_tag {Z : ℕ} (hZ : 1 ≤ Z) {E invE : Matrix (Fin Z) (Fin Z) ℚ}
    (hinv : E * invE = 1) (hmacKey msg : List Byte) (badTag : FixedBytes 32)
    (hne : badTag ≠ hmacSHA256 hmacKey (adaptiveCompressBytes msg)) :
    let pkt := senderEncrypt hZ E hmacKey msg
    (receiverDecrypt hZ invE hmacKey { pkt with macTag := badTag }).macVerified = false := by
  have hcorr := sender_receiver_correct hZ hinv hmacKey msg
  apply receiver_detects_tampering hZ invE hmacKey
  have hcm : unpackBlocks Z hZ ((senderEncrypt hZ E hmacKey msg).blocks.map (· * invE)) =
      adaptiveCompressBytes msg := hcorr.1
  rw [hcm]
  exact hne.symm

/-! ### Section IV: Complexity Formula and Formal Cryptanalysis Clarifications -/

/-- Block-encryption time formula from Section IV (`paper.md:508`):
`T_e = G * (Z^3 * Δt_m + Z^2 * (Z - 1) * Δt_a)`. -/
def blockEncryptTime (G Z : ℕ) (dtMul dtAdd : ℝ) : ℝ :=
  (G : ℝ) * ((Z : ℝ) ^ 3 * dtMul + (Z : ℝ) ^ 2 * ((Z : ℝ) - 1) * dtAdd)

/-- Exact arithmetic operation counts for schoolbook multiplication of `G` blocks of `Z × Z`
matrices (`Z ≥ 1`): `G * Z^3` multiplications and `G * (Z^2 * (Z - 1))` additions
(`paper.md:508`). -/
theorem blockEncryptTime_eq_ops {G Z : ℕ} (hZ : 1 ≤ Z) (dtMul dtAdd : ℝ) :
    let mulOps : ℕ := G * (Z * Z * Z)
    let addOps : ℕ := G * (Z * Z * (Z - 1))
    (mulOps : ℝ) * dtMul + (addOps : ℝ) * dtAdd = blockEncryptTime G Z dtMul dtAdd := by
  have hsub : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by
    rw [Nat.cast_sub hZ, Nat.cast_one]
  simp only [blockEncryptTime, Nat.cast_mul, hsub]
  ring

/-- Clarification of Section IV (`paper.md:507, 509`): for a fixed encryption matrix `E`,
the matrix block-encryption step `B ↦ B * E` is linear in the compressed block `B`. -/
theorem block_encrypt_linear {Z : ℕ} (E B₁ B₂ : Matrix (Fin Z) (Fin Z) ℚ) (c : ℚ) :
    (B₁ + B₂) * E = B₁ * E + B₂ * E ∧ (c • B₁) * E = c • (B₁ * E) :=
  ⟨Matrix.add_mul B₁ B₂ E, Matrix.smul_mul c B₁ E⟩

/-- Known-compressed-plaintext key recovery (`paper.md:507`): if an adversary knows an invertible
compressed block `B` (`invB * B = 1`) and its ciphertext block `C = B * E`, then `E = invB * C`. -/
theorem known_compressed_block_recovers_E {Z : ℕ} {B invB E C : Matrix (Fin Z) (Fin Z) ℚ}
    (hB : invB * B = 1) (hC : C = B * E) :
    E = invB * C := by
  rw [hC, ← Matrix.mul_assoc, hB, Matrix.one_mul]

/-- Invertibility of the Haar transform step (`paper.md:507`): given `E = Haar2D_l(pad(G)) + R`
and the perturbation matrix `R`, the padded golden matrix `pad(G)` is uniquely and linearly
recovered via `(haar2DLevelLinearEquiv ...).symm (E - R)`. -/
theorem known_perturbation_recovers_padded_golden (r : RecurrenceKind) (p : ℕ) (n : ℤ)
    (k l : ℕ) (hl : l ≤ k) (perturbation : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ) :
    (haar2DLevelLinearEquiv ℚ (by norm_num) k l hl).symm
      (keyMatrix r p n k l hl perturbation - perturbation) =
      padMatrix (baseGoldenMatrix r p n) := by
  simp only [keyMatrix, add_sub_cancel_right]
  exact haar2DLevel_symm_apply (K := ℚ) (by norm_num) k l hl _

/-! ### Section IV: Sample Pearson Correlation Coefficient (`paper.md:512`) -/

/-- Sample mean `x̄ = (∑ x_i) / N` of a length-`N` real vector. -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i) / (N : ℝ)

/-- Unnormalized sample covariance sum `∑ (x_i - x̄)(y_i - ȳ)`. -/
noncomputable def sampleCovSum {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Unnormalized sample variance sum `∑ (x_i - x̄)^2`. -/
noncomputable def sampleVarSum {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - sampleMean x) ^ 2

/-- Sample Pearson correlation coefficient `r(x, y)` (`paper.md:512`). -/
noncomputable def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCovSum x y / (Real.sqrt (sampleVarSum x) * Real.sqrt (sampleVarSum y))

/-- Nonnegativity of `sampleVarSum`. -/
theorem sampleVarSum_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleVarSum x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Elementary Lagrange / Cauchy–Schwarz inequality on finite real vectors. -/
private theorem fin_cauchy_schwarz {N : ℕ} (u v : Fin N → ℝ) :
    (∑ i : Fin N, u i * v i) ^ 2 ≤ (∑ i : Fin N, u i ^ 2) * (∑ i : Fin N, v i ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      (∑ i : Fin N, ∑ j : Fin N, (u i * v j - u j * v i) ^ 2) =
        2 * ((∑ i : Fin N, u i ^ 2) * (∑ j : Fin N, v j ^ 2) -
          (∑ i : Fin N, u i * v i) ^ 2) := by
    have hterm : ∀ i j : Fin N,
        (u i * v j - u j * v i) ^ 2 =
          u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * ((u i * v i) * (u j * v j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Cauchy–Schwarz bound: `|r(x, y)| ≤ 1` for all `x, y : Fin N → ℝ`. -/
theorem abs_pearsonCorr_le_one {N : ℕ} (x y : Fin N → ℝ) : |pearsonCorr x y| ≤ 1 := by
  have hvx : 0 ≤ sampleVarSum x := sampleVarSum_nonneg x
  have hvy : 0 ≤ sampleVarSum y := sampleVarSum_nonneg y
  have hcs : (sampleCovSum x y) ^ 2 ≤ sampleVarSum x * sampleVarSum y :=
    fin_cauchy_schwarz (fun i ↦ x i - sampleMean x) (fun i ↦ y i - sampleMean y)
  by_cases hden : Real.sqrt (sampleVarSum x) * Real.sqrt (sampleVarSum y) = 0
  · simp [pearsonCorr, hden]
  · have hden_pos : 0 < Real.sqrt (sampleVarSum x) * Real.sqrt (sampleVarSum y) :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
    rw [pearsonCorr, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : |sampleCovSum x y| ^ 2 ≤
        (Real.sqrt (sampleVarSum x) * Real.sqrt (sampleVarSum y)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hvx, Real.sq_sqrt hvy]
      exact hcs
    nlinarith [abs_nonneg (sampleCovSum x y)]

/-- Identical non-constant vectors have Pearson correlation `+1` (`paper.md:512`). -/
theorem pearsonCorr_self {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVarSum x) :
    pearsonCorr x x = 1 := by
  have hcov : sampleCovSum x x = sampleVarSum x := by
    simp only [sampleCovSum, sampleVarSum, sq]
  rw [pearsonCorr, hcov, ← sq, Real.sq_sqrt hx.le, div_self hx.ne']

/-- Negated non-constant vectors have Pearson correlation `-1` (`paper.md:512`). -/
theorem pearsonCorr_neg_self {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVarSum x) :
    pearsonCorr x (-x) = -1 := by
  have hmean : sampleMean (-x) = -sampleMean x := by
    simp [sampleMean, Finset.sum_neg_distrib, neg_div]
  have hcov : sampleCovSum x (-x) = -sampleVarSum x := by
    simp only [sampleCovSum, sampleVarSum, Pi.neg_apply, hmean, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hvar : sampleVarSum (-x) = sampleVarSum x := by
    simp only [sampleVarSum, Pi.neg_apply, hmean]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [pearsonCorr, hcov, hvar, ← sq, Real.sq_sqrt hx.le, neg_div, div_self hx.ne']

/-- Positive affine invariance: for any `a > 0`, `b : ℝ`, and non-constant `x` (`N ≥ 1`),
`pearsonCorr x (fun i ↦ a * x i + b) = 1`. -/
theorem pearsonCorr_pos_affine {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ} (hx : 0 < sampleVarSum x)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    pearsonCorr x (fun i ↦ a * x i + b) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : sampleMean (fun i ↦ a * x i + b) = a * sampleMean x + b := by
    simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne]
  have hcov : sampleCovSum x (fun i ↦ a * x i + b) = a * sampleVarSum x := by
    simp only [sampleCovSum, sampleVarSum, hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hvar : sampleVarSum (fun i ↦ a * x i + b) = a ^ 2 * sampleVarSum x := by
    simp only [sampleVarSum, hmean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [pearsonCorr, hcov, hvar, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hden : Real.sqrt (sampleVarSum x) * (a * Real.sqrt (sampleVarSum x)) =
      a * sampleVarSum x := by
    calc Real.sqrt (sampleVarSum x) * (a * Real.sqrt (sampleVarSum x))
        = a * (Real.sqrt (sampleVarSum x)) ^ 2 := by ring
      _ = a * sampleVarSum x := by rw [Real.sq_sqrt hx.le]
  rw [hden, div_self (mul_pos ha hx).ne']

/-- Clarification witness for Section IV (`paper.md:512`): `r(x, y) = 1` does not require
`y = x`, as shown by `x = (0, 1)` and `y = (1, 3) = 2x + 1`. -/
theorem pearsonCorr_nonidentical_witness :
    let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0 else 1
    let y : Fin 2 → ℝ := fun i ↦ 2 * x i + 1
    y ≠ x ∧ pearsonCorr x y = 1 := by
  intro x y
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [x, y] at h0
  · apply pearsonCorr_pos_affine (by omega) _ (by norm_num) 1
    have hmean : sampleMean x = 1 / 2 := by
      simp [sampleMean, Fin.sum_univ_two, x]
    have hvar : sampleVarSum x = 1 / 2 := by
      simp only [sampleVarSum, Fin.sum_univ_two, hmean, x, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero]
      norm_num
    linarith

/-! ### Unconditional Non-Degenerate End-to-End Witness -/

/-- Perturbed `L = 1` encryption matrix `E = Haar2D_1(pad(Q_0^1)) + I_2 = [[5/4, -1/2], [-1/2, 2]]`
built directly from the Section IV worked example (`paper.md:504, 507`). -/
def witnessKeyMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℚ :=
  keyMatrix .fibonacci 0 1 1 1 (le_refl 1) 1

/-- Explicit inverse `[[8/9, 2/9], [2/9, 5/9]]` of `witnessKeyMatrix`. -/
def witnessInvKeyMatrix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 8 / 9
    | 0, 1 => 2 / 9
    | 1, 0 => 2 / 9
    | _, _ => 5 / 9

/-- Verification that `witnessKeyMatrix * witnessInvKeyMatrix = 1`. -/
theorem witnessKeyMatrix_mul_inv : witnessKeyMatrix * witnessInvKeyMatrix = 1 := by
  have hbase : baseGoldenMatrix .fibonacci 0 1 = genFibQMatrix ℚ 0 := by
    simp only [baseGoldenMatrix, fibBaseMatrix, ↓reduceIte, genFibQMatrix_zero]
    rfl
  have hE : witnessKeyMatrix = exampleL1Expected + 1 := by
    simp only [witnessKeyMatrix, keyMatrix, hbase]
    change haar2DLevel ℚ (by norm_num) 1 1 (le_refl 1) (padMatrix (genFibQMatrix ℚ 0)) + 1 =
      exampleL1Expected + 1
    rw [← exampleL1Padded_eq, example_L1_final]
  rw [hE]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, witnessInvKeyMatrix] <;>
    norm_num

/-- Unconditional non-degenerate end-to-end witness for Algorithms 1 and 2 on the repeated-character
ASCII message `"meet me"`, using the perturbed `L = 1` Section IV Haar key matrix and a concrete
nonempty HMAC-SHA-256 key. -/
theorem end_to_end_nonvacuity_witness :
    let hmacKey : List Byte := stringToAsciiBytes "secret-key"
    let msg := "meet me"
    let res := receiverDecrypt (Z := 2 ^ 1) (by omega) witnessInvKeyMatrix hmacKey
      (senderEncrypt (Z := 2 ^ 1) (by omega) witnessKeyMatrix hmacKey (stringToAsciiBytes msg))
    res.plaintext.map asciiBytesToString = some msg ∧ res.macVerified = true := by
  apply sender_receiver_ascii_correct (by omega) witnessKeyMatrix_mul_inv
  have hall : ("meet me".toList).all (fun c ↦ decide (c.toNat < 128)) = true := by decide
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

end Papers.arxiv_1501_03617
