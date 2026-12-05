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

public import Papers.arxiv_1501_05542.BitLevel
public import Papers.arxiv_1501_05542.Comparisons

/-!
# Worked Examples, Appendix Benchmarks, and Non-Degenerate Witnesses

This module formally verifies every concrete worked example and comparison benchmark from
Meo Mespotine, *Mespotine-RLE-basic v0.9 - An overhead-reduced and improved Run-Length-Encoding
Method* (`arXiv:1501.05542`), together with a non-degenerate strict-compression witness for the
full 32-byte-header ASCII file format (`paper.md:165`):

- Section 1 Standard RLE example `BBBBAAOPPOOOOP` (`paper.md:30-46`).
- Sections 2.2–2.4 Mespotine-RLE examples `AAAABBCCCDB` and `AAABBBAACDAAAABDB`
  (`paper.md:113-191`).
- Section 2.5 `long_run` examples `A^260`, `B^1020`, `A^256`, and `A^255 B^275 C^20`
  (`paper.md:207-212`).
- Section 2.6 bit-level `long_run` example `0^160` (`paper.md:250`).
- Appendix A.1 and A.2 benchmarks (1)–(6) and Tsukiyama/PackBits example `AAABCDAABCDAAAAA`
  (`paper.md:359-460`).
-/

public section

namespace Papers.arxiv_1501_05542

section HelperCodecs

/-- Helper decoding `ℕ → Option (Fin k)`. -/
@[expose] def decFinNat (k : ℕ) (n : ℕ) : Option (Fin k) :=
  if h : n < k then some ⟨n, h⟩ else none

/-- Helper encoding `Fin k → ℤ`. -/
@[expose] def encFinInt {k : ℕ} (x : Fin k) : ℤ := (x.val : ℤ)

/-- Helper decoding `ℤ → Option (Fin k)`. -/
@[expose] def decFinInt (k : ℕ) (z : ℤ) : Option (Fin k) :=
  if h : 0 ≤ z ∧ z.toNat < k then some ⟨z.toNat, h.2⟩ else none

private theorem decFinNat_val {k : ℕ} (x : Fin k) : decFinNat k x.val = some x := by
  unfold decFinNat
  simp [x.isLt]

private theorem decFinInt_encFinInt {k : ℕ} (x : Fin k) :
    decFinInt k (encFinInt x) = some x := by
  unfold decFinInt encFinInt
  have h : (0 : ℤ) ≤ (x.val : ℤ) ∧ ((x.val : ℤ)).toNat < k := ⟨by omega, by simp [x.isLt]⟩
  simp [h]

end HelperCodecs

section Section1And2Examples

/-- Section 1 Standard RLE worked example (`paper.md:30-46`): `BBBBAAOPPOOOOP` (14 characters,
coded on `Fin 4` with `B=0, A=1, O=2, P=3`) encodes to `4B 2A 1O 2P 4O 1P` (12 characters, saving
2 characters) and decodes back losslessly. -/
theorem section1_example_BBBBAAOPPOOOOP :
    let B : Fin 4 := 0; let A : Fin 4 := 1; let O : Fin 4 := 2; let P : Fin 4 := 3
    let s : List (Fin 4) := [B, B, B, B, A, A, O, P, P, O, O, O, O, P]
    s.length = 14 ∧
      standardRLEEncode Fin.val s = [4, 0, 2, 1, 1, 2, 2, 3, 4, 2, 1, 3] ∧
      (standardRLEEncode Fin.val s).length = 12 ∧
      standardRLEDecode (decFinNat 4) (standardRLEEncode Fin.val s) = some s := by
  refine ⟨rfl, rfl, rfl, standardRLEDecode_encode decFinNat_val _⟩

/-- Sections 2.2–2.4 worked example 1 (`paper.md:113-125, 144-155, 176-191`):
`AAAABBCCCDB` (11 chars = 88 bits on `Fin 4` with `A=0, B=1, C=2, D=3`) has counters
`(2, -1, 1, -1)`, `Comp_Bit_List = 1010`, Standard RLE = 10 chars (80 bits), Mespotine-RLE =
`A4 BB C3 D B` (8 chars + 4 bits = 68 bits, saving 12 bits vs Standard RLE), and round-trips. -/
theorem section2_example1_AAAABBCCCDB :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := [A, A, A, A, B, B, C, C, C, D, B]
    s.length = 11 ∧
      basicCounter s A = 2 ∧ basicCounter s B = -1 ∧
      basicCounter s C = 1 ∧ basicCounter s D = -1 ∧
      (List.ofFn (basicCompBitList s)) = [true, false, true, false] ∧
      (standardRLEEncode Fin.val s).length = 10 ∧
      encodeBasicPayload Fin.val (basicCompBitList s) s = [0, 4, 1, 1, 2, 3, 3, 1] ∧
      basicTotalBits 8 Fin.val s = 68 ∧
      decodeBasicPayload (decFinNat 4) (basicCompBitList s)
        (encodeBasicPayload Fin.val (basicCompBitList s) s) = some s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide,
    decodeBasicPayload_encodeBasicPayload decFinNat_val _ _⟩

/-- Sections 2.2–2.3 worked example 2 (`paper.md:127-136, 158-161`):
`AAABBBAACDAAAABDB` (17 chars = 136 bits on `Fin 4`) has counters `(3, -1, -1, -2)`,
`Comp_Bit_List = 1000`, Standard RLE = 18 chars (144 bits), Mespotine-RLE = 14 chars + 4 bits
= 116 bits, and round-trips. -/
theorem section2_example2_AAABBBAACDAAAABDB :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := [A, A, A, B, B, B, A, A, C, D, A, A, A, A, B, D, B]
    s.length = 17 ∧
      basicCounter s A = 3 ∧ basicCounter s B = -1 ∧
      basicCounter s C = -1 ∧ basicCounter s D = -2 ∧
      (List.ofFn (basicCompBitList s)) = [true, false, false, false] ∧
      (standardRLEEncode Fin.val s).length = 18 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 14 ∧
      basicTotalBits 8 Fin.val s = 116 ∧
      decodeBasicPayload (decFinNat 4) (basicCompBitList s)
        (encodeBasicPayload Fin.val (basicCompBitList s) s) = some s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide,
    decodeBasicPayload_encodeBasicPayload decFinNat_val _ _⟩

/-- Section 2.5 `long_run` examples (`paper.md:207-212`):
in shifted 0–255 storage (1-indexed run value = `byte.val + 1`):
- `A^260` encodes as `[A, 255, 4]` (1-indexed `[A, 256, 5]`);
- `B^1020` encodes as `[B, 255, 255, 255, 254]` (1-indexed `[B, 256, 256, 256, 255]`);
- `A^256` encodes as `[A, 255, 0]` (1-indexed `[A, 256, 1]`);
- `A^255 B^275 C^20` encodes as `[A, 254, B, 255, 19, C, 19]` (1-indexed `[A, 255, B, 256, 20,
  C, 20]`; note `paper.md:212` contains a minor typographical slip reading `C 21 times` for
  `[C][20]`). -/
theorem section2_5_longRun_examples :
    let A : Fin 256 := ⟨65, by omega⟩
    let B : Fin 256 := ⟨66, by omega⟩
    let C : Fin 256 := ⟨67, by omega⟩
    let allComp : Fin 256 → Bool := fun _ ↦ true
    encodeByteRun 255 (by omega) (by omega) allComp A 260 = [A, ⟨255, by omega⟩, ⟨4, by omega⟩] ∧
      encodeByteRun 255 (by omega) (by omega) allComp B 1020 =
        [B, ⟨255, by omega⟩, ⟨255, by omega⟩, ⟨255, by omega⟩, ⟨254, by omega⟩] ∧
      encodeByteRun 255 (by omega) (by omega) allComp A 256 =
        [A, ⟨255, by omega⟩, ⟨0, by omega⟩] ∧
      decodeBytePayload 255 (by omega) (by omega) allComp
        [A, ⟨254, by omega⟩, B, ⟨255, by omega⟩, ⟨19, by omega⟩, C, ⟨19, by omega⟩] =
        some (List.replicate 255 A ++ List.replicate 275 B ++ List.replicate 20 C) := by
  let A : Fin 256 := ⟨65, by omega⟩
  let B : Fin 256 := ⟨66, by omega⟩
  let C : Fin 256 := ⟨67, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [encodeByteRun_of_true (by omega) (by omega) rfl,
      encodeLongRunLen_255_gt (by omega), encodeLongRunLen_255_le (by omega) (by omega)]
  · rw [encodeByteRun_of_true (by omega) (by omega) rfl,
      encodeLongRunLen_255_gt (by omega), encodeLongRunLen_255_gt (by omega),
      encodeLongRunLen_255_gt (by omega), encodeLongRunLen_255_le (by omega) (by omega)]
  · rw [encodeByteRun_of_true (by omega) (by omega) rfl,
      encodeLongRunLen_255_gt (by omega), encodeLongRunLen_255_le (by omega) (by omega)]
  · have h1 := decodeBytePayload_encodeBytePayload (chunk := 255) (by omega) (by omega)
      (fun _ ↦ true) (List.replicate 255 A ++ List.replicate 275 B ++ List.replicate 20 C)
    have hruns : runs (List.replicate 255 A ++ List.replicate 275 B ++ List.replicate 20 C) =
        [(A, 255), (B, 275), (C, 20)] := by
      have hcan : IsCanonicalRuns [(A, 255), (B, 275), (C, 20)] :=
        isCanonicalRuns_iff.mpr ⟨by decide, by decide⟩
      have hexp : expandRuns [(A, 255), (B, 275), (C, 20)] =
          List.replicate 255 A ++ List.replicate 275 B ++ List.replicate 20 C := by
        simp only [expandRuns_cons, expandRuns_nil, List.append_nil, List.append_assoc]
      rw [← hexp]
      exact runs_expandRuns hcan
    have henc : encodeBytePayload 255 (by omega) (by omega) (fun _ ↦ true)
        (List.replicate 255 A ++ List.replicate 275 B ++ List.replicate 20 C) =
        [A, ⟨254, by omega⟩, B, ⟨255, by omega⟩, ⟨19, by omega⟩, C, ⟨19, by omega⟩] := by
      rw [encodeBytePayload_eq_encodeByteRuns, hruns, encodeByteRuns_cons, encodeByteRuns_cons,
        encodeByteRuns_cons, encodeByteRuns_nil,
        encodeByteRun_of_true (by omega) (by omega) rfl,
        encodeByteRun_of_true (by omega) (by omega) rfl,
        encodeByteRun_of_true (by omega) (by omega) rfl,
        encodeLongRunLen_255_le (n := 255) (by omega) (by omega),
        encodeLongRunLen_255_gt (n := 275) (by omega),
        encodeLongRunLen_255_le (n := 20) (by omega) (by omega)]
      rfl
    rw [henc] at h1
    exact h1

/-- Section 2.6 bit-level `long_run` example (`paper.md:250`):
a run of `160` zeros encodes as `[0][128][33]` (7-bit values `127` and `32`), occupying `15` bits,
and decodes back to `List.replicate 160 false`. -/
theorem section2_6_example_160_zeros :
    encodeBitRun (fun _ ↦ true) false 160 =
      false :: encodeBit7 ⟨127, by omega⟩ ++ encodeBit7 ⟨32, by omega⟩ ∧
      (encodeBitRun (fun _ ↦ true) false 160).length = 15 ∧
      decodeBitPayload (fun _ ↦ true) (encodeBitRun (fun _ ↦ true) false 160) =
        some (List.replicate 160 false) := by
  have henc : encodeBitRun (fun _ ↦ true) false 160 =
      false :: encodeBit7 ⟨127, by omega⟩ ++ encodeBit7 ⟨32, by omega⟩ := by
    rw [encodeBitRun_of_true rfl, encodeBitRunLen_gt (by omega),
      encodeBitRunLen_le (by omega) (by omega)]
    rfl
  refine ⟨henc, ?_, ?_⟩
  · rw [henc, List.length_append, List.length_cons, length_encodeBit7, length_encodeBit7]
  · have hrt := decodeBitPayload_encodeBitPayload (fun _ ↦ true) (List.replicate 160 false)
    have hruns : runs (List.replicate 160 false) = [(false, 160)] := runs_replicate (by omega)
    have hpay : encodeBitPayload (fun _ ↦ true) (List.replicate 160 false) =
        encodeBitRun (fun _ ↦ true) false 160 := by
      rw [encodeBitPayload_eq_encodeBitRuns, hruns, encodeBitRuns_cons, encodeBitRuns_nil,
        List.append_nil]
    rw [hpay] at hrt
    exact hrt

end Section1And2Examples

section AppendixBenchmarks

/-- Appendix A.1(1) & A.2 Table 1 (`paper.md:360-364, 409-414`):
`AAAAAAAAABBBBBBCDCDCDCDCDCDCDCD` (31 chars = 248 bits):
- `Comp_Bit_List = 1100`
- Standard RLE = `36` chars (`288` bits; note `paper.md:410` has a typo `33chars` while retaining
  the ratio `116.13% = 36/31` and `paper.md:362` correctly lists `36 characters`)
- Tsukiyama = `22` chars, PackBits = `21` chars, Mespotine-RLE = `20` chars + `4` bits = `164` bits.
-/
theorem appendix_benchmark_1 :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) :=
      List.replicate 9 A ++ List.replicate 6 B ++ (List.replicate 8 [C, D]).flatten
    s.length = 31 ∧
      List.ofFn (basicCompBitList s) = [true, true, false, false] ∧
      (standardRLEEncode Fin.val s).length = 36 ∧
      (tsukiyamaEncode Fin.val s).length = 22 ∧
      (packBitsEncode encFinInt s).length = 21 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 20 ∧
      basicTotalBits 8 Fin.val s = 164 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.1(2) & A.2 Table 2 (`paper.md:365-369, 418-423`):
`ABCAABBCCDAAABBBCCCDAAAABBBBCCCCD` (33 chars = 264 bits):
- `Comp_Bit_List = 1110`
- Standard RLE = `30` chars, Tsukiyama = `33` chars, PackBits = `28` chars,
  Mespotine-RLE = `27` chars + `4` bits = `220` bits. -/
theorem appendix_benchmark_2 :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) :=
      [A, B, C, A, A, B, B, C, C, D, A, A, A, B, B, B, C, C, C, D,
        A, A, A, A, B, B, B, B, C, C, C, C, D]
    s.length = 33 ∧
      List.ofFn (basicCompBitList s) = [true, true, true, false] ∧
      (standardRLEEncode Fin.val s).length = 30 ∧
      (tsukiyamaEncode Fin.val s).length = 33 ∧
      (packBitsEncode encFinInt s).length = 28 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 27 ∧
      basicTotalBits 8 Fin.val s = 220 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.1(3) & A.2 Table 3 (`paper.md:370-372, 427-432`):
`AAABBBCCCDDDEEE` (15 chars = 120 bits on `Fin 5`):
- `Comp_Bit_List = 11111`
- Standard RLE = `10` chars, Tsukiyama = `15` chars, PackBits = `10` chars,
  Mespotine-RLE = `10` chars + `5` bits = `85` bits. -/
theorem appendix_benchmark_3 :
    let A : Fin 5 := 0; let B : Fin 5 := 1; let C : Fin 5 := 2
    let D : Fin 5 := 3; let E : Fin 5 := 4
    let s : List (Fin 5) := [A, A, A, B, B, B, C, C, C, D, D, D, E, E, E]
    s.length = 15 ∧
      List.ofFn (basicCompBitList s) = [true, true, true, true, true] ∧
      (standardRLEEncode Fin.val s).length = 10 ∧
      (tsukiyamaEncode Fin.val s).length = 15 ∧
      (packBitsEncode encFinInt s).length = 10 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 10 ∧
      basicTotalBits 8 Fin.val s = 85 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.1(4) & A.2 Table 4 (`paper.md:373-375, 436-441`):
`AABBACCCDAABBB` (14 chars = 112 bits on `Fin 4`):
- `Comp_Bit_List = 0110`
- Standard RLE = `14` chars, Tsukiyama = `17` chars, PackBits = `14` chars,
  Mespotine-RLE = `12` chars + `4` bits = `100` bits. -/
theorem appendix_benchmark_4 :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := [A, A, B, B, A, C, C, C, D, A, A, B, B, B]
    s.length = 14 ∧
      List.ofFn (basicCompBitList s) = [false, true, true, false] ∧
      (standardRLEEncode Fin.val s).length = 14 ∧
      (tsukiyamaEncode Fin.val s).length = 17 ∧
      (packBitsEncode encFinInt s).length = 14 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 12 ∧
      basicTotalBits 8 Fin.val s = 100 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.1(5) & A.2 Table 5 (`paper.md:376-378, 445-450`):
`AAABCDAAACBDAAADBC` (18 chars = 144 bits on `Fin 4`):
- `Comp_Bit_List = 1000`
- Standard RLE = `24` chars, Tsukiyama = `18` chars, PackBits = `18` chars,
  Mespotine-RLE = `15` chars + `4` bits = `124` bits. -/
theorem appendix_benchmark_5 :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := [A, A, A, B, C, D, A, A, A, C, B, D, A, A, A, D, B, C]
    s.length = 18 ∧
      List.ofFn (basicCompBitList s) = [true, false, false, false] ∧
      (standardRLEEncode Fin.val s).length = 24 ∧
      (tsukiyamaEncode Fin.val s).length = 18 ∧
      (packBitsEncode encFinInt s).length = 18 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 15 ∧
      basicTotalBits 8 Fin.val s = 124 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.1(6) & A.2 Table 6 (`paper.md:379-383, 454-459`):
`ABCDABCDABCDABCD` (16 chars = 128 bits on `Fin 4`):
- `Comp_Bit_List = 0000`
- Standard RLE = `32` chars (`200%`), Tsukiyama = `16` chars, PackBits = `17` chars,
  Mespotine-RLE = `16` chars + `4` bits = `132` bits. -/
theorem appendix_benchmark_6 :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := (List.replicate 4 [A, B, C, D]).flatten
    s.length = 16 ∧
      List.ofFn (basicCompBitList s) = [false, false, false, false] ∧
      (standardRLEEncode Fin.val s).length = 32 ∧
      (tsukiyamaEncode Fin.val s).length = 16 ∧
      (packBitsEncode encFinInt s).length = 17 ∧
      (encodeBasicPayload Fin.val (basicCompBitList s) s).length = 16 ∧
      basicTotalBits 8 Fin.val s = 132 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  rw [packBitsEncode_eq_simple _ _ (by decide) (by decide)]
  decide

/-- Appendix A.2 intro example (`paper.md:398, 405`):
`AAABCDAABCDAAAAA` encodes to `AA1BCDAA0BCDAA3` under Tsukiyama, and the paper's merged-literal
PackBits stream `-3A 7 BCDAABCD -5A` decodes losslessly to `AAABCDAABCDAAAAA`. -/
theorem appendix_a2_tsukiyama_packBits_example :
    let A : Fin 4 := 0; let B : Fin 4 := 1; let C : Fin 4 := 2; let D : Fin 4 := 3
    let s : List (Fin 4) := [A, A, A, B, C, D, A, A, B, C, D, A, A, A, A, A]
    tsukiyamaEncode Fin.val s = [0, 0, 1, 1, 2, 3, 0, 0, 0, 1, 2, 3, 0, 0, 3] ∧
      tsukiyamaDecode (decFinNat 4) (tsukiyamaEncode Fin.val s) = some s ∧
      packBitsDecode (decFinInt 4) [-3, 0, 7, 1, 2, 3, 0, 0, 1, 2, 3, -5, 0] = some s ∧
      packBitsDecode (decFinInt 4) (packBitsEncode encFinInt s) = some s := by
  refine ⟨by decide, tsukiyamaDecode_tsukiyamaEncode decFinNat_val _, ?_,
    packBitsDecode_packBitsEncode decFinInt_encFinInt _⟩
  let mid : List (Fin 4) := [1, 2, 3, 0, 0, 1, 2, 3]
  change packBitsDecode (decFinInt 4)
      (-((3 : ℕ) : ℤ) :: encFinInt (0 : Fin 4) ::
        (((mid.length - 1 : ℕ) : ℤ) :: mid.map encFinInt ++
          (-((5 : ℕ) : ℤ) :: encFinInt (0 : Fin 4) :: []))) =
      some [0, 0, 0, 1, 2, 3, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0]
  rw [packBitsDecode_repeat_step decFinInt_encFinInt (by omega) (by omega),
    packBitsDecode_lit_step decFinInt_encFinInt (by decide) (by decide),
    packBitsDecode_repeat_step decFinInt_encFinInt (by omega) (by omega),
    packBitsDecode_nil]
  decide

/-- Non-degenerate full byte-file strict compression witness (`paper.md:165`):
on `A^36 B C D E` (`40` bytes on `Fin 256`), `exactLongRunCounter 255` saves `34 ≥ 33` bytes on
`'A'`, so the full encoded file including the 32-byte `Comp_Bit_List` has length `38 < 40` and
decodes back losslessly. -/
theorem byteFile_strict_compression_witness :
    let A : Fin 256 := ⟨65, by omega⟩
    let B : Fin 256 := ⟨66, by omega⟩
    let C : Fin 256 := ⟨67, by omega⟩
    let D : Fin 256 := ⟨68, by omega⟩
    let E : Fin 256 := ⟨69, by omega⟩
    let s : List (Fin 256) := List.replicate 36 A ++ [B, C, D, E]
    s.length = 40 ∧
      (encodeByteFile 255 (by omega) (by omega) s).length = 38 ∧
      (encodeByteFile 255 (by omega) (by omega) s).length < s.length ∧
      decodeByteFile 255 (by omega) (by omega) (encodeByteFile 255 (by omega) (by omega) s) =
        some s := by
  let A : Fin 256 := ⟨65, by omega⟩
  let B : Fin 256 := ⟨66, by omega⟩
  let C : Fin 256 := ⟨67, by omega⟩
  let D : Fin 256 := ⟨68, by omega⟩
  let E : Fin 256 := ⟨69, by omega⟩
  let s : List (Fin 256) := List.replicate 36 A ++ [B, C, D, E]
  have hlen : s.length = 40 := by decide
  have hruns : runs s = [(A, 36), (B, 1), (C, 1), (D, 1), (E, 1)] := by decide
  have hbitA : optimalLongRunBitList 255 s A = true := by
    rw [optimalLongRunBitList_eq, exactLongRunCounter_eq_filter_sum, hruns]; decide
  have hbitB : optimalLongRunBitList 255 s B = false := by
    rw [optimalLongRunBitList_eq, exactLongRunCounter_eq_filter_sum, hruns]; decide
  have hbitC : optimalLongRunBitList 255 s C = false := by
    rw [optimalLongRunBitList_eq, exactLongRunCounter_eq_filter_sum, hruns]; decide
  have hbitD : optimalLongRunBitList 255 s D = false := by
    rw [optimalLongRunBitList_eq, exactLongRunCounter_eq_filter_sum, hruns]; decide
  have hbitE : optimalLongRunBitList 255 s E = false := by
    rw [optimalLongRunBitList_eq, exactLongRunCounter_eq_filter_sum, hruns]; decide
  have hpay : (encodeBytePayload 255 (by omega) (by omega) (optimalLongRunBitList 255 s) s).length =
      6 := by
    rw [encodeBytePayload_eq_encodeByteRuns, hruns, encodeByteRuns_cons, encodeByteRuns_cons,
      encodeByteRuns_cons, encodeByteRuns_cons, encodeByteRuns_cons, encodeByteRuns_nil,
      encodeByteRun_of_true (by omega) (by omega) hbitA,
      encodeByteRun_of_false (by omega) (by omega) hbitB,
      encodeByteRun_of_false (by omega) (by omega) hbitC,
      encodeByteRun_of_false (by omega) (by omega) hbitD,
      encodeByteRun_of_false (by omega) (by omega) hbitE]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil,
      length_encodeLongRunLen (chunk := 255) (by omega) (by omega) (n := 36) (by omega)]
  have hfile : (encodeByteFile 255 (by omega) (by omega) s).length = 38 := by
    rw [length_encodeByteFile_eq, hpay]
  exact ⟨hlen, hfile, by rw [hfile, hlen]; omega,
    decodeByteFile_encodeByteFile (by omega) (by omega) s⟩

end AppendixBenchmarks

end Papers.arxiv_1501_05542
