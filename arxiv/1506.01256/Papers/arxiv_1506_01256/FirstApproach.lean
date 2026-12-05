module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Ndoundam, Stéphane Gael R.
   Ekodeck, "PDF Steganography based on Chinese Remainder Theorem", arXiv:1506.01256,
   https://arxiv.org/abs/1506.01256. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_01256.ChineseRemainder
public import Papers.arxiv_1506_01256.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First Approach: Binary Remainder Matrix Embedding and Theorem 2

Formalization of **Section 6.1 (`main.tex:165-314`)** of `arXiv:1506.01256`:

* **Hiding method (`main.tex:166-220`)**: coprime moduli `p₁ = 2 ^ ⌈k / 2⌉` and `p₂ = p₁ + 1`,
  splitting `s` into `n` blocks of length `k`, computing remainders `r[1, i] = dec[i] mod p₁`
  and `r[2, i] = dec[i] mod p₂`, binary remainder matrix `binr` with terminal control bit `1`
  in the last row (`0` in all preceding rows), and sequential single-`A0` between-character
  embedding.
* **Theorem 2 (`main.tex:302-309`)** and its sharp analysis:
  * The literal claim `N ≤ |s| + 1` in Theorem 2 relies on `2 * ⌈k / 2⌉ = k` (`main.tex:293-299`),
    which holds for **even** `k` (`theorem2_even`) but fails for **odd** `k`: at `k = 1`,
    `s = [true]` (`n = 1`, `p₁ = 2` prime, `p₂ = 3` prime), `N = 3 > 2 = |s| + 1`
    (`theorem2_counterexample_odd`), and at `k = 3`, `s = [false, true, true]`, `N = 5 > 4`
    (`theorem2_counterexample_k3`).
  * The sharp repaired bound valid for every `k ≥ 1` and `n ≥ 1` is `N ≤ 2 * n * ⌈k / 2⌉ + 1`
    (`theorem2_general_bound`), which is achieved with equality for every `k ≥ 1, n ≥ 1`
    (`theorem2_tight`) and specializes to `N ≤ |s| + 1` when `k` is even (`theorem2_even`).
* **Lossless recovery (`main.tex:222-289`)**: using remainder row width `⌈k / 2⌉ + 1` (preventing
  overflow when `r₂ = p₁ = 2 ^ ⌈k / 2⌉`, documented by `firstApproach_step5_overflow`), and
  noting via `firstApproach_no_adjacent_a0` that single-`A0` insertion never creates `(A0, A0)`,
  `firstApproachRecover` takes the block count `n : ℕ` as an input parameter (scanning
  `2 * n * (⌈k / 2⌉ + 2)` bit positions via `scanBits` and framing them into `2 * n` rows) rather
  than dynamically halting on the control bit `1`, recovering `s` losslessly
  (`firstApproachRecover_hide`).

## Main definitions

* `Papers.arxiv_1506_01256.firstP1`, `Papers.arxiv_1506_01256.firstP2`: coprime moduli
  `2 ^ ⌈k / 2⌉` and `2 ^ ⌈k / 2⌉ + 1`.
* `Papers.arxiv_1506_01256.firstApproachBits`: flattened `binr` bit-stream with control column.
* `Papers.arxiv_1506_01256.firstApproachHide`: full PDF hiding algorithm of Section 6.1.
* `Papers.arxiv_1506_01256.firstApproachRecover`: lossless recovery algorithm for Section 6.1.

## Main results

* `Papers.arxiv_1506_01256.theorem2_counterexample_odd`,
  `Papers.arxiv_1506_01256.theorem2_counterexample_k3`: public counterexamples to literal
  Theorem 2 for odd `k`.
* `Papers.arxiv_1506_01256.theorem2_general_bound`,
  `Papers.arxiv_1506_01256.theorem2_even`, `Papers.arxiv_1506_01256.theorem2_tight`:
  sharp repaired bound, even-`k` Theorem 2, and universal tightness witness.
* `Papers.arxiv_1506_01256.firstApproachRecover_hide`: exact round-trip recovery.
-/

public section

namespace Papers.arxiv_1506_01256

open Cslib.BitString

/-! ### Moduli `p₁ = 2 ^ ⌈k / 2⌉` and `p₂ = p₁ + 1` -/

/-- First modulus `p₁ = 2 ^ ⌈k / 2⌉` (`main.tex:173`). -/
@[expose] def firstP1 (k : ℕ) : ℕ :=
  2 ^ halfCeil k

/-- Second modulus `p₂ = p₁ + 1 = 2 ^ ⌈k / 2⌉ + 1` (`main.tex:173`). -/
@[expose] def firstP2 (k : ℕ) : ℕ :=
  firstP1 k + 1

/-- `firstP1 k` is strictly positive for all `k`. -/
theorem firstP1_pos (k : ℕ) : 0 < firstP1 k :=
  Nat.two_pow_pos (halfCeil k)

/-- `firstP2 k` is strictly positive for all `k`. -/
theorem firstP2_pos (k : ℕ) : 0 < firstP2 k :=
  Nat.succ_pos (firstP1 k)

/-- `p₁` and `p₂ = p₁ + 1` are always coprime (`main.tex:171`). -/
theorem coprime_firstP1_firstP2 (k : ℕ) : Nat.Coprime (firstP1 k) (firstP2 k) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (firstP1 k))

/-- CRT capacity bound: `2 ^ k < p₁ * p₂` for every `k : ℕ`. -/
theorem two_pow_lt_firstP1_mul_firstP2 (k : ℕ) : 2 ^ k < firstP1 k * firstP2 k := by
  have hle : 2 ^ k ≤ 2 ^ (2 * halfCeil k) :=
    Nat.pow_le_pow_right (by norm_num) (le_two_mul_halfCeil k)
  have hsq : 2 ^ (2 * halfCeil k) = firstP1 k * firstP1 k := by
    rw [firstP1, ← pow_add, two_mul]
  have hpos : 0 < firstP1 k := firstP1_pos k
  rw [firstP2, Nat.mul_add_one]
  omega

/-! ### Remainder matrix `binr` and hiding procedure (`main.tex:166-220`) -/

/-- Encode a single remainder `r` in binary on width `w` followed by control bit `ctrl`. -/
@[expose] def firstApproachRow (w r : ℕ) (ctrl : Bool) : List Bool :=
  binaryWord w r ++ [ctrl]

/-- Construct the `2 * n` rows of `binr` for a list of `n` blocks of width `k`, using remainder
bit-width `w` and setting the control bit to `true` solely on the final row `2 * n`. -/
@[expose] def firstApproachRows (w k : ℕ) : List (List Bool) → List (List Bool)
  | [] => []
  | [blk] =>
    let d := binaryValue blk
    [firstApproachRow w (d % firstP1 k) false, firstApproachRow w (d % firstP2 k) true]
  | blk :: blks =>
    let d := binaryValue blk
    firstApproachRow w (d % firstP1 k) false ::
      firstApproachRow w (d % firstP2 k) false ::
      firstApproachRows w k blks

/-- Flattened bit-stream of `binr` (using width `halfCeil k + 1` per remainder so that every
remainder `r ≤ 2 ^ halfCeil k` has exact fixed width without altering the number of `1` bits). -/
@[expose] def firstApproachBits (s : List Bool) (k : ℕ) : List Bool :=
  let n := ceilDiv s.length k
  (firstApproachRows (halfCeil k + 1) k (splitBlocks n k s)).flatten

/-- Multiplicity map for First Approach Step 7 (`main.tex:206-217`): insert one `A0` at location
`i` iff the `i`-th bit of `binr` is `1`. -/
@[expose] def firstApproachMult (s : List Bool) (k : ℕ) (i : ℕ) : ℕ :=
  if (firstApproachBits s k).getD i false then 1 else 0

/-- **First Approach hiding method** (`main.tex:166-220`): embeds `firstApproachBits s k` at
consecutive between-character locations of cover PDF `f`. -/
@[expose] def firstApproachHide (s : List Bool) (k : ℕ) (f : List PdfChar) : List PdfChar :=
  embedAtLocations f (firstApproachMult s k)

private theorem length_firstApproachRow {w r : ℕ} (hr : r < 2 ^ w) (ctrl : Bool) :
    (firstApproachRow w r ctrl).length = w + 1 := by
  simp [firstApproachRow, length_binaryWord hr]

private theorem length_firstApproachRows (w k : ℕ) (blks : List (List Bool)) :
    (firstApproachRows w k blks).length = 2 * blks.length := by
  induction blks with
  | nil => simp [firstApproachRows]
  | cons blk tl ih =>
    cases tl with
    | nil => simp [firstApproachRows]
    | cons blk' rest =>
      simp only [firstApproachRows, List.length_cons] at ih ⊢
      omega

private theorem row_length_mem_firstApproachRows {k : ℕ} (blks : List (List Bool))
    {row : List Bool} (hrow : row ∈ firstApproachRows (halfCeil k + 1) k blks) :
    row.length = halfCeil k + 2 := by
  have hp1_lt : ∀ d, d % firstP1 k < 2 ^ (halfCeil k + 1) := fun d ↦ by
    have h1 : d % firstP1 k < firstP1 k := Nat.mod_lt d (firstP1_pos k)
    have h2 : firstP1 k < 2 ^ (halfCeil k + 1) := by
      rw [firstP1, pow_succ]; linarith [Nat.two_pow_pos (halfCeil k)]
    omega
  have hp2_lt : ∀ d, d % firstP2 k < 2 ^ (halfCeil k + 1) := fun d ↦ by
    have h1 : d % firstP2 k < firstP2 k := Nat.mod_lt d (firstP2_pos k)
    have h2 : firstP2 k ≤ 2 ^ (halfCeil k + 1) := by
      rw [firstP2, firstP1, pow_succ]; linarith [Nat.two_pow_pos (halfCeil k)]
    omega
  induction blks with
  | nil => simp [firstApproachRows] at hrow
  | cons blk tl ih =>
    cases tl with
    | nil =>
      simp only [firstApproachRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl
      · exact length_firstApproachRow (hp1_lt _) false
      · exact length_firstApproachRow (hp2_lt _) true
    | cons blk' rest =>
      simp only [firstApproachRows, List.mem_cons] at hrow
      rcases hrow with rfl | rfl | hrest
      · exact length_firstApproachRow (hp1_lt _) false
      · exact length_firstApproachRow (hp2_lt _) false
      · exact ih hrest

/-- Length of the flattened `binr` bit-stream is `2 * n * (⌈k / 2⌉ + 2)` where `n = ⌈|s| / k⌉`. -/
theorem length_firstApproachBits (s : List Bool) (k : ℕ) :
    (firstApproachBits s k).length = 2 * ceilDiv s.length k * (halfCeil k + 2) := by
  rw [firstApproachBits, List.length_flatten]
  have hall :
      ((firstApproachRows (halfCeil k + 1) k (splitBlocks (ceilDiv s.length k) k s)).map
          List.length) =
        List.replicate (2 * ceilDiv s.length k) (halfCeil k + 2) := by
    apply List.ext_getElem
    · simp [length_firstApproachRows]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_replicate]
      exact row_length_mem_firstApproachRows _ (List.getElem_mem _)
  rw [hall, List.sum_replicate, smul_eq_mul]

private theorem popcount_flatten_firstApproachRows (w k : ℕ) (blks : List (List Bool))
    (hne : blks ≠ []) :
    popcount (firstApproachRows w k blks).flatten =
      (blks.map fun blk ↦
        (binaryValue blk % firstP1 k).bits.count true +
          (binaryValue blk % firstP2 k).bits.count true).sum + 1 := by
  induction blks with
  | nil => exact absurd rfl hne
  | cons blk tl ih =>
    cases tl with
    | nil =>
      simp only [firstApproachRows, List.flatten_cons, List.flatten_nil, List.append_nil,
        popcount_append, firstApproachRow, popcount_binaryWord, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      have hcf : popcount [false] = 0 := rfl
      have hct : popcount [true] = 1 := rfl
      rw [hcf, hct]
      omega
    | cons blk' rest =>
      have hrec := ih (List.cons_ne_nil blk' rest)
      simp only [firstApproachRows, List.flatten_cons, popcount_append, firstApproachRow,
        popcount_binaryWord, List.map_cons, List.sum_cons] at hrec ⊢
      have hcf : popcount [false] = 0 := rfl
      rw [hcf, hrec]
      omega

private theorem a0Count_embed_bits {f : List PdfChar} (hf : IsCleanCover f) (bits : List Bool)
    (hbound : bits.length ≤ f.length - 1) :
    a0Count (embedAtLocations f (fun i ↦ if bits.getD i false then 1 else 0)) = popcount bits := by
  rw [a0Count_embedAtLocations hf]
  have hsplit :
      ∑ i ∈ Finset.range (f.length - 1), (if bits.getD i false then 1 else 0) =
        ∑ i ∈ Finset.range bits.length, (if bits.getD i false then 1 else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro i _ hnot
    have hge : bits.length ≤ i := by
      simp only [Finset.mem_range, not_lt] at hnot; exact hnot
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  rw [hsplit]
  clear hsplit hbound f hf
  induction bits using List.reverseRecOn with
  | nil => simp
  | append_singleton bits b ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, popcount_append]
    have hinit :
        ∑ i ∈ Finset.range bits.length, (if (bits ++ [b]).getD i false then 1 else 0) =
          ∑ i ∈ Finset.range bits.length, (if bits.getD i false then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < bits.length := Finset.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
    rw [hinit, ih]
    have hlast : (bits ++ [b]).getD bits.length false = b := by
      simp [List.getD_eq_getElem?_getD]
    rw [hlast]
    cases b <;> rfl

/-- Exact formula for the number of `A0` insertions performed by the First Approach
(`main.tex:313`): it equals the total Hamming weight of all `2 * n` CRT remainders plus `1` for
the control bit. -/
theorem a0Count_firstApproachHide {s : List Bool} {k : ℕ} {f : List PdfChar}
    (hs : 0 < s.length) (hk : 0 < k) (hf : IsCleanCover f)
    (hcover : 2 * ceilDiv s.length k * (halfCeil k + 2) ≤ f.length - 1) :
    a0Count (firstApproachHide s k f) =
      ((splitBlocks (ceilDiv s.length k) k s).map fun blk ↦
        (binaryValue blk % firstP1 k).bits.count true +
          (binaryValue blk % firstP2 k).bits.count true).sum + 1 := by
  have hlen_bound : (firstApproachBits s k).length ≤ f.length - 1 := by
    rw [length_firstApproachBits]; exact hcover
  have hmult :
      firstApproachMult s k = fun i ↦ if (firstApproachBits s k).getD i false then 1 else 0 :=
    rfl
  rw [firstApproachHide, hmult, a0Count_embed_bits hf _ hlen_bound, firstApproachBits]
  have hne : splitBlocks (ceilDiv s.length k) k s ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [length_splitBlocks, List.length_nil] at hlen
    have := one_le_ceilDiv hs hk
    omega
  exact popcount_flatten_firstApproachRows (halfCeil k + 1) k _ hne

/-! ### Theorem 2 (`main.tex:302-309`): counterexamples for odd `k`, sharp repair, and even `k` -/

/-- **Counterexample to literal Theorem 2 (`main.tex:302-309`) for odd `k = 1`**:
with secret message `s = [true]` (`|s| = 1`), secret key `k = 1` (`n = |s| / k = 1`),
`p₁ = 2 ^ ⌈1 / 2⌉ = 2` (prime), and `p₂ = p₁ + 1 = 3` (prime), the First Approach inserts
`N = 3` copies of `A0` (`1` for `r₁ = 1`, `1` for `r₂ = 1`, and `1` for the control bit),
strictly exceeding the claimed bound `|s| + 1 = 2`. Both remainders also strictly fit inside
`⌈k / 2⌉ = 1` bit (`r₁ < 2`, `r₂ < 2`). -/
theorem theorem2_counterexample_odd :
    let s : List Bool := [true]
    let k : ℕ := 1
    let f : List PdfChar := cleanCover 10
    0 < s.length ∧ k ∣ s.length ∧
    Nat.Prime (firstP1 k) ∧ Nat.Prime (firstP2 k) ∧
    IsCleanCover f ∧
    a0Count (firstApproachHide s k f) = 3 ∧
    s.length + 1 < a0Count (firstApproachHide s k f) := by
  refine ⟨by decide, by decide, by decide, by decide, isCleanCover_cleanCover 10, ?_, ?_⟩
  · decide
  · decide

/-- **Second counterexample to literal Theorem 2 (`main.tex:302-309`) for odd `k = 3`**:
for `s = [false, true, true]` (`|s| = 3`, `n = 1`, `dec = 3`, `p₁ = 4`, `p₂ = 5`, `r₁ = r₂ = 3`),
both remainders fit inside `⌈3 / 2⌉ = 2` bits, yet `N = 2 + 2 + 1 = 5 > 4 = |s| + 1`. -/
theorem theorem2_counterexample_k3 :
    let s : List Bool := [false, true, true]
    let k : ℕ := 3
    let f : List PdfChar := cleanCover 20
    0 < s.length ∧ k ∣ s.length ∧ IsCleanCover f ∧
    a0Count (firstApproachHide s k f) = 5 ∧
    s.length + 1 < a0Count (firstApproachHide s k f) := by
  refine ⟨by decide, by decide, isCleanCover_cleanCover 20, by decide, by decide⟩

/-- **Sharp repaired Theorem 2 (`main.tex:302-309`)**: for every positive secret key `k`,
nonempty secret message `s` split into `n = ⌈|s| / k⌉` blocks, and sufficiently long clean cover
`f`, the number `N` of `A0` insertions satisfies `N ≤ 2 * n * ⌈k / 2⌉ + 1`. -/
theorem theorem2_general_bound {s : List Bool} {k : ℕ} {f : List PdfChar}
    (hs : 0 < s.length) (hk : 0 < k) (hf : IsCleanCover f)
    (hcover : 2 * ceilDiv s.length k * (halfCeil k + 2) ≤ f.length - 1) :
    a0Count (firstApproachHide s k f) ≤ 2 * ceilDiv s.length k * halfCeil k + 1 := by
  rw [a0Count_firstApproachHide hs hk hf hcover]
  have hm : 1 ≤ halfCeil k := one_le_halfCeil hk
  have hterm : ∀ blk : List Bool,
      (binaryValue blk % firstP1 k).bits.count true +
        (binaryValue blk % firstP2 k).bits.count true ≤ 2 * halfCeil k := by
    intro blk
    have hr1 : binaryValue blk % firstP1 k < 2 ^ halfCeil k :=
      Nat.mod_lt _ (firstP1_pos k)
    have hr2 : binaryValue blk % firstP2 k ≤ 2 ^ halfCeil k := by
      have hlt : binaryValue blk % firstP2 k < firstP1 k + 1 := Nat.mod_lt _ (firstP2_pos k)
      rw [firstP1] at hlt; omega
    have hc1 : (binaryValue blk % firstP1 k).bits.count true ≤ halfCeil k := by
      simpa [popcount_binaryWord] using popcount_binaryWord_le_of_lt (w := 0) hr1
    have hc2 : (binaryValue blk % firstP2 k).bits.count true ≤ halfCeil k := by
      simpa [popcount_binaryWord] using popcount_binaryWord_le_of_le (w := 0) hm hr2
    omega
  have hsum :
      ((splitBlocks (ceilDiv s.length k) k s).map fun blk ↦
        (binaryValue blk % firstP1 k).bits.count true +
          (binaryValue blk % firstP2 k).bits.count true).sum ≤
        (splitBlocks (ceilDiv s.length k) k s).length * (2 * halfCeil k) := by
    have hle : ∀ x ∈ (splitBlocks (ceilDiv s.length k) k s).map fun blk ↦
        (binaryValue blk % firstP1 k).bits.count true +
          (binaryValue blk % firstP2 k).bits.count true, x ≤ 2 * halfCeil k := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨blk, _, rfl⟩
      exact hterm blk
    simpa [List.length_map] using List.sum_le_length_nsmul _ _ hle
  simp only [length_splitBlocks] at hsum ⊢
  nlinarith

/-- **Theorem 2 (`main.tex:302-309`) for even block length `k`**: when `k > 0` is even and
`k ∣ |s|` (so `n = |s| / k` blocks), `a0Count (firstApproachHide s k f) ≤ |s| + 1`. -/
theorem theorem2_even {s : List Bool} {k : ℕ} {f : List PdfChar}
    (hs : 0 < s.length) (hk : 0 < k) (heven : Even k) (hdvd : k ∣ s.length)
    (hf : IsCleanCover f)
    (hcover : 2 * ceilDiv s.length k * (halfCeil k + 2) ≤ f.length - 1) :
    a0Count (firstApproachHide s k f) ≤ s.length + 1 := by
  have hgen := theorem2_general_bound hs hk hf hcover
  have hceil : ceilDiv s.length k = s.length / k := ceilDiv_eq_div_of_dvd hk hdvd
  have hmul : 2 * ceilDiv s.length k * halfCeil k = s.length := by
    rw [hceil, mul_assoc, mul_comm (s.length / k) (halfCeil k), ← mul_assoc,
      two_mul_halfCeil_of_even heven, Nat.mul_div_cancel' hdvd]
  omega

/-- **Universal sharpness of repaired Theorem 2**: for every `k ≥ 1` and `n ≥ 1`, there exists
a secret message `s` of length `n * k` achieving the exact upper bound `2 * n * ⌈k / 2⌉ + 1`
(which equals `|s| + 1` for even `k` and `|s| + n + 1` for odd `k`). -/
theorem theorem2_tight {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ s : List Bool,
      s.length = n * k ∧
      a0Count (firstApproachHide s k (cleanCover (2 * n * (halfCeil k + 2) + 1))) =
        2 * n * halfCeil k + 1 := by
  let blk : List Bool := binaryWord k (2 ^ halfCeil k - 1)
  have hval_lt : 2 ^ halfCeil k - 1 < 2 ^ k := by
    have hle : halfCeil k ≤ k := halfCeil_le k
    have hpow : 2 ^ halfCeil k ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hle
    have hpos : 0 < 2 ^ halfCeil k := Nat.two_pow_pos (halfCeil k)
    omega
  have hblk_len : blk.length = k := length_binaryWord hval_lt
  let s : List Bool := (List.replicate n blk).flatten
  have hs_len : s.length = n * k := by
    simp [s, List.length_flatten, List.map_replicate, hblk_len]
  have hs_pos : 0 < s.length := by rw [hs_len]; exact Nat.mul_pos hn hk
  have hceil : ceilDiv s.length k = n := by
    rw [hs_len, ceilDiv_eq_div_of_dvd hk (dvd_mul_left k n), Nat.mul_div_cancel n hk]
  refine ⟨s, hs_len, ?_⟩
  have hcover :
      2 * ceilDiv s.length k * (halfCeil k + 2) ≤
        (cleanCover (2 * n * (halfCeil k + 2) + 1)).length - 1 := by
    rw [hceil, length_cleanCover]; omega
  rw [a0Count_firstApproachHide hs_pos hk (isCleanCover_cleanCover _) hcover, hceil]
  have hrows : splitBlocks n k s = List.replicate n blk := by
    have hflat := splitBlocks_flatten (k := k) (List.replicate n blk) (fun w hw ↦ by
      rw [List.mem_replicate] at hw; exact hw.2 ▸ hblk_len)
    simpa [s, List.length_replicate] using hflat
  rw [hrows, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hbv : binaryValue blk = 2 ^ halfCeil k - 1 := binaryValue_binaryWord k _
  have hlt1 : 2 ^ halfCeil k - 1 < firstP1 k := by
    rw [firstP1]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hlt2 : 2 ^ halfCeil k - 1 < firstP2 k := by
    rw [firstP2]; omega
  have hpop : (2 ^ halfCeil k - 1).bits.count true = halfCeil k := by
    simpa [popcount_binaryWord] using popcount_binaryWord_two_pow_sub_one 0 (halfCeil k)
  rw [hbv, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hpop]
  ring

/-! ### Lossless recovery and documentation of Step 5 / Recovery Step 2 subtleties -/

/-- Step-5 width overflow witness (`main.tex:193-196`): for `k = 4` (`⌈k / 2⌉ = 2`, `p₁ = 4`,
`p₂ = 5`) and block `s = [false, true, false, false]` (`dec = 4`), `r₂ = dec % p₂ = 4 = 2 ^ 2`
cannot be represented on `⌈k / 2⌉ = 2` bits, and truncating to `2` low bits collides with `0`. -/
theorem firstApproach_step5_overflow :
    let k : ℕ := 4
    let s : List Bool := [false, true, false, false]
    binaryValue s % firstP2 k = 2 ^ halfCeil k ∧
    ¬ (binaryValue s % firstP2 k < 2 ^ halfCeil k) ∧
    lowBits (halfCeil k) (binaryValue s % firstP2 k) = lowBits (halfCeil k) 0 := by
  decide

/-- In the First Approach hiding method (where each between-character location receives at most
one `A0`), no two consecutive characters in the stego stream are both `A0`. Consequently,
Recovery Step 2 (`main.tex:248`) cannot rely on `(a = A0 ∧ b = A0)` to terminate, and must
instead stop when the control-bit column equals `1`. -/
theorem firstApproach_no_adjacent_a0 (s : List Bool) (k : ℕ) {f : List PdfChar}
    (hf : IsCleanCover f) :
    (firstApproachHide s k f).IsChain (fun a b ↦ ¬(a.code = a0Byte ∧ b.code = a0Byte)) :=
  no_adjacent_a0_embedAtLocations hf fun i ↦ by simp only [firstApproachMult]; split_ifs <;> omega

/-- Decode paired rows `(row₁, row₂)` of `binr` back into `k`-bit blocks using Garner's algorithm
on `(firstP1 k, firstP2 k)` (Steps 3–7 of First Approach recovery, `main.tex:264-286`). -/
@[expose] def decodeFirstApproachRows (k : ℕ) : List (List Bool) → List (List Bool)
  | row1 :: row2 :: rest =>
    let r1 := binaryValue (row1.dropLast)
    let r2 := binaryValue (row2.dropLast)
    let d := garner [firstP1 k, firstP2 k] [r1, r2]
    binaryWord k d :: decodeFirstApproachRows k rest
  | _ => []

/-- Lossless recovery for First Approach given the stego PDF stream, block length `k`, and block
count `n` (or equivalently scanning `2 * n * (⌈k / 2⌉ + 2)` bit positions via `scanBits`). -/
@[expose] def firstApproachRecover (stego : List PdfChar) (k n : ℕ) : List Bool :=
  let rowW := halfCeil k + 2
  let bits := scanBits (2 * n * rowW) stego
  let rows := listRows (2 * n) rowW bits
  mergeBlocks (decodeFirstApproachRows k rows)

private theorem decodeFirstApproachRows_firstApproachRows {k : ℕ} (blks : List (List Bool))
    (hlen : ∀ blk ∈ blks, blk.length = k) :
    decodeFirstApproachRows k (firstApproachRows (halfCeil k + 1) k blks) = blks := by
  have hdec : ∀ blk : List Bool, blk.length = k →
      binaryWord k
          (garner [firstP1 k, firstP2 k]
            [binaryValue (firstApproachRow (halfCeil k + 1) (binaryValue blk % firstP1 k)
                false).dropLast,
             binaryValue (firstApproachRow (halfCeil k + 1) (binaryValue blk % firstP2 k)
                true).dropLast]) = blk := by
    intro blk hbl
    have hlt : binaryValue blk < firstP1 k * firstP2 k :=
      lt_trans (hbl ▸ binaryValue_lt_two_pow blk) (two_pow_lt_firstP1_mul_firstP2 k)
    simp only [firstApproachRow, List.dropLast_concat, binaryValue_binaryWord]
    rw [garner_two_eq (firstP1_pos k) (firstP2_pos k) (coprime_firstP1_firstP2 k) hlt]
    apply binaryValue_injective_of_length_eq
    · rw [length_binaryWord (hbl ▸ binaryValue_lt_two_pow blk), hbl]
    · rw [binaryValue_binaryWord]
  have hdec_ff : ∀ blk : List Bool, blk.length = k →
      binaryWord k
          (garner [firstP1 k, firstP2 k]
            [binaryValue (firstApproachRow (halfCeil k + 1) (binaryValue blk % firstP1 k)
                false).dropLast,
             binaryValue (firstApproachRow (halfCeil k + 1) (binaryValue blk % firstP2 k)
                false).dropLast]) = blk := by
    intro blk hbl
    have hlt : binaryValue blk < firstP1 k * firstP2 k :=
      lt_trans (hbl ▸ binaryValue_lt_two_pow blk) (two_pow_lt_firstP1_mul_firstP2 k)
    simp only [firstApproachRow, List.dropLast_concat, binaryValue_binaryWord]
    rw [garner_two_eq (firstP1_pos k) (firstP2_pos k) (coprime_firstP1_firstP2 k) hlt]
    apply binaryValue_injective_of_length_eq
    · rw [length_binaryWord (hbl ▸ binaryValue_lt_two_pow blk), hbl]
    · rw [binaryValue_binaryWord]
  induction blks with
  | nil => simp [firstApproachRows, decodeFirstApproachRows]
  | cons blk tl ih =>
    cases tl with
    | nil =>
      simp only [firstApproachRows, decodeFirstApproachRows]
      rw [hdec blk (hlen blk List.mem_cons_self)]
    | cons blk' rest =>
      simp only [firstApproachRows, decodeFirstApproachRows]
      rw [hdec_ff blk (hlen blk List.mem_cons_self),
        ih (fun b hb ↦ hlen b (List.mem_cons_of_mem blk hb))]

/-- **Lossless round-trip recovery for First Approach**: for every `k ≥ 1`, `n ≥ 1`, secret
message `s` with `s.length = n * k`, and sufficiently long clean cover `f`,
`firstApproachRecover (firstApproachHide s k f) k n = s`. -/
theorem firstApproachRecover_hide {s : List Bool} {k n : ℕ} {f : List PdfChar}
    (hk : 0 < k) (hs : s.length = n * k) (hf : IsCleanCover f)
    (hcover : 2 * n * (halfCeil k + 2) ≤ f.length - 1) :
    firstApproachRecover (firstApproachHide s k f) k n = s := by
  have hceil : ceilDiv s.length k = n := by
    rw [hs, ceilDiv_eq_div_of_dvd hk (dvd_mul_left k n), Nat.mul_div_cancel n hk]
  have hbits_len : (firstApproachBits s k).length = 2 * n * (halfCeil k + 2) := by
    rw [length_firstApproachBits, hceil]
  have hscan : scanBits (2 * n * (halfCeil k + 2)) (firstApproachHide s k f) =
      firstApproachBits s k := by
    rw [← hbits_len]
    exact scanBits_embedAtLocations hf (firstApproachBits s k) (by omega)
  rw [firstApproachRecover, hscan, firstApproachBits, hceil]
  have hrows_len : (firstApproachRows (halfCeil k + 1) k (splitBlocks n k s)).length = 2 * n := by
    rw [length_firstApproachRows, length_splitBlocks]
  have hlistRows :
      listRows (2 * n) (halfCeil k + 2)
          (firstApproachRows (halfCeil k + 1) k (splitBlocks n k s)).flatten =
        firstApproachRows (halfCeil k + 1) k (splitBlocks n k s) := by
    rw [← hrows_len]
    exact listRows_flatten _ (fun row hrow ↦ row_length_mem_firstApproachRows _ hrow)
  have hblk_len : ∀ blk ∈ splitBlocks n k s, blk.length = k := fun _ hblk ↦
    length_of_mem_splitBlocks hblk
  rw [hlistRows, decodeFirstApproachRows_firstApproachRows _ hblk_len,
    mergeBlocks_splitBlocks hs]

/-- Joint non-vacuity witness for First Approach (even `k = 4`, `n = 2`, `|s| = 8` including a
block hitting `r₂ = 4 = 2 ^ ⌈k / 2⌉`), demonstrating both Theorem 2 (`N ≤ 9`) and exact recovery. -/
theorem firstApproach_even_witness :
    let s : List Bool := [false, true, false, false, true, false, true, true]
    let f : List PdfChar := cleanCover 30
    IsCleanCover f ∧
    a0Count (firstApproachHide s 4 f) ≤ s.length + 1 ∧
    firstApproachRecover (firstApproachHide s 4 f) 4 2 = s := by
  refine ⟨isCleanCover_cleanCover 30, ?_, ?_⟩
  · exact theorem2_even (by decide) (by decide) ⟨2, rfl⟩ (by decide)
      (isCleanCover_cleanCover 30) (by decide)
  · exact firstApproachRecover_hide (by decide) (by decide)
      (isCleanCover_cleanCover 30) (by decide)

end Papers.arxiv_1506_01256
