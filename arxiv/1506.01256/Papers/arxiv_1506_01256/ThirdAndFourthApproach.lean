module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael Raymond
   Ekodeck, "PDF Steganography based on Chinese Remainder Theorem", arXiv:1506.01256,
   https://arxiv.org/abs/1506.01256. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_01256.FirstApproach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third and Fourth Approaches: Positional Two-Modulus Embeddings, Theorem 4, and Theorem 5

Formalization of **Sections 6.3–6.4 (`main.tex:538-763`)** of `arXiv:1506.01256`:

* **Section 6.3 — Third Approach (`main.tex:538-672`)**:
  * Uses coprime moduli `p₁ = 2 ^ ⌈k / 2⌉` and `p₂ = p₁ + 1` with block stride `h = 2 * p₂`.
  * For each block `i`, encodes remainders `(r₁, r₂)` as two distinct between-character
    positions `i * h + 2 * r₁` (even) and `i * h + 1 + 2 * r₂` (odd) inside `[i * h, (i + 1) * h)`.
  * Sorts the `2 * n` positions, inserts one `A0` at the first `2 * n - 1` positions and two `A0`s
    at the last position (`embedSingleAndEnd`).
  * **Theorem 4 (`main.tex:660-671`)**: `N = 3` if `|s| ≤ k`, else `2 * n + 1`
    (`theorem4_third_approach_count`), plus 100% lossless round-trip recovery
    (`thirdApproachRecover_hide`) for every `k ≥ 1`.
* **Section 6.4 — Fourth Approach (`main.tex:674-763`)**:
  * Keyless embedding using `n = |s|`, `p₁ = 2 ^ ⌊n / 2⌋`, `p₂ = p₁ + 1`, inserting one `A0` at
    locations `n`, `n + 2 * r₁`, and `n + 2 * r₂ + 1`.
  * **Theorem 5 (`main.tex:752-758`)**: `N = 3` (`theorem5_fourth_approach_count`).
  * Exact round-trip recovery for all even-length messages (`fourthApproachRecover_hide_of_even`,
    handling both `r₁ > 0` and the `r₁ = 0` double-`A0` at `n`), together with explicit witnesses
    documenting non-injectivity on odd `n ≥ 3` (`fourthApproach_odd_collision`) and the position
    collision `pos₁ = n` when `p₁ ∣ dec` (`fourthApproach_pos_collision_of_dvd`).

## Main results

* `Papers.arxiv_1506_01256.theorem4_third_approach_count`: Theorem 4 (`main.tex:660-671`).
* `Papers.arxiv_1506_01256.thirdApproachRecover_hide`: lossless recovery for Third Approach.
* `Papers.arxiv_1506_01256.theorem5_fourth_approach_count`: Theorem 5 (`main.tex:752-758`).
* `Papers.arxiv_1506_01256.fourthApproachRecover_hide_of_even`: lossless recovery for even `n`.
* `Papers.arxiv_1506_01256.fourthApproach_odd_collision`: odd-length collision witness (`n = 3`).
-/

public section

namespace Papers.arxiv_1506_01256

open Cslib.BitString

/-! ### Section 6.3: Third Approach (`main.tex:538-672`) -/

/-- Block stride in the cover PDF file for the Third Approach: `h = 2 * p₂` (`main.tex:566`). -/
@[expose] def thirdH (k : ℕ) : ℕ :=
  2 * firstP2 k

/-- Unsorted positions computed in Step 5 of the Third Approach (`main.tex:563-575`). -/
@[expose] def thirdRawPositions (s : List Bool) (k : ℕ) : List ℕ :=
  let n := ceilDiv s.length k
  let blks := splitBlocks n k s
  let p₁ := firstP1 k
  let p₂ := firstP2 k
  let h := thirdH k
  (List.range n).flatMap fun i ↦
    let d := binaryValue (blks.getD i [])
    [i * h + 2 * (d % p₁), i * h + 1 + 2 * (d % p₂)]

/-- Sorted positions for Step 6 of the Third Approach (`main.tex:577`): within each block `i`,
order the even position `i * h + 2 * r₁` and odd position `i * h + 1 + 2 * r₂` ascending. -/
@[expose] def thirdSortedPositions (s : List Bool) (k : ℕ) : List ℕ :=
  let n := ceilDiv s.length k
  let blks := splitBlocks n k s
  let p₁ := firstP1 k
  let p₂ := firstP2 k
  let h := thirdH k
  (List.range n).flatMap fun i ↦
    let d := binaryValue (blks.getD i [])
    let a := i * h + 2 * (d % p₁)
    let b := i * h + 1 + 2 * (d % p₂)
    if a < b then [a, b] else [b, a]

/-- **Third Approach hiding method** (`main.tex:539-580`): embeds single `A0`s at the first
`2 * n - 1` sorted positions and a double-`A0` stop marker at the last sorted position. -/
@[expose] def thirdApproachHide (s : List Bool) (k : ℕ) (f : List PdfChar) : List PdfChar :=
  embedSingleAndEnd f (thirdSortedPositions s k)

private theorem thirdBlockPair_bounds (k i d : ℕ) :
    let h := thirdH k
    let a := i * h + 2 * (d % firstP1 k)
    let b := i * h + 1 + 2 * (d % firstP2 k)
    a ≠ b ∧
    i * h ≤ min a b ∧
    max a b < (i + 1) * h := by
  dsimp only
  have hr1 : d % firstP1 k < firstP1 k := Nat.mod_lt d (firstP1_pos k)
  have hr2 : d % firstP2 k < firstP2 k := Nat.mod_lt d (firstP2_pos k)
  have hh : thirdH k = 2 * firstP2 k := rfl
  have hp : firstP2 k = firstP1 k + 1 := rfl
  have hmul : (i + 1) * thirdH k = i * thirdH k + thirdH k := by ring
  refine ⟨by omega, ?_, ?_⟩
  · exact le_min (by omega) (by omega)
  · rw [hmul]
    exact max_lt (by omega) (by omega)

/-- `thirdSortedPositions s k` has exact length `2 * ⌈|s| / k⌉`. -/
theorem length_thirdSortedPositions (s : List Bool) (k : ℕ) :
    (thirdSortedPositions s k).length = 2 * ceilDiv s.length k := by
  rw [thirdSortedPositions, List.length_flatMap]
  have hmap :
      ((List.range (ceilDiv s.length k)).map fun i ↦
        (let d := binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD i [])
         let a := i * thirdH k + 2 * (d % firstP1 k)
         let b := i * thirdH k + 1 + 2 * (d % firstP2 k)
         if a < b then [a, b] else [b, a]).length) =
        List.replicate (ceilDiv s.length k) 2 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    split_ifs <;> rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- `thirdSortedPositions s k` is a permutation of `thirdRawPositions s k`. -/
theorem thirdSortedPositions_perm (s : List Bool) (k : ℕ) :
    (thirdSortedPositions s k).Perm (thirdRawPositions s k) := by
  rw [thirdSortedPositions, thirdRawPositions]
  have hperm_flatMap :
      ∀ (l : List ℕ) (f g : ℕ → List ℕ), (∀ x ∈ l, (f x).Perm (g x)) →
        (l.flatMap f).Perm (l.flatMap g) := by
    intro l f g hfg
    induction l with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
      simp only [List.flatMap_cons]
      exact (hfg x List.mem_cons_self).append
        (ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy))
  apply hperm_flatMap
  intro i _
  dsimp only
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ []

/-- `thirdSortedPositions s k` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem thirdSortedPositions_pairwise_lt (s : List Bool) (k : ℕ) :
    (thirdSortedPositions s k).Pairwise (· < ·) := by
  rw [thirdSortedPositions]
  let f : ℕ → List ℕ := fun i ↦
    let d := binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD i [])
    let a := i * thirdH k + 2 * (d % firstP1 k)
    let b := i * thirdH k + 1 + 2 * (d % firstP2 k)
    if a < b then [a, b] else [b, a]
  change ((List.range (ceilDiv s.length k)).flatMap f).Pairwise (· < ·)
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · dsimp only [f]
    have hne := (thirdBlockPair_bounds k i
      (binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD i []))).1
    split_ifs with hlt
    · exact List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_singleton.mp hy) ▸ hlt, List.pairwise_singleton _ _⟩
    · have hgt : _ < _ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
      exact List.pairwise_cons.mpr
        ⟨fun y hy ↦ (List.mem_singleton.mp hy) ▸ hgt, List.pairwise_singleton _ _⟩
  · refine (List.pairwise_lt_range).imp_of_mem fun {i j} _ _ hij x hx y hy ↦ ?_
    have hbi := thirdBlockPair_bounds k i
      (binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD i []))
    have hbj := thirdBlockPair_bounds k j
      (binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD j []))
    have hx_lt : x < (i + 1) * thirdH k := by
      dsimp only [f] at hx
      split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl | rfl
        · exact lt_of_le_of_lt (le_max_left _ _) hbi.2.2
        · exact lt_of_le_of_lt (le_max_right _ _) hbi.2.2
      · rcases hx with rfl | rfl
        · exact lt_of_le_of_lt (le_max_right _ _) hbi.2.2
        · exact lt_of_le_of_lt (le_max_left _ _) hbi.2.2
    have hy_ge : j * thirdH k ≤ y := by
      dsimp only [f] at hy
      split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      · rcases hy with rfl | rfl
        · exact le_trans hbj.2.1 (min_le_left _ _)
        · exact le_trans hbj.2.1 (min_le_right _ _)
      · rcases hy with rfl | rfl
        · exact le_trans hbj.2.1 (min_le_right _ _)
        · exact le_trans hbj.2.1 (min_le_left _ _)
    have hstep : (i + 1) * thirdH k ≤ j * thirdH k := Nat.mul_le_mul_right _ hij
    omega

/-- Every embedded position in the Third Approach is strictly below `⌈|s| / k⌉ * (2 * p₂)`. -/
theorem thirdSortedPositions_lt {s : List Bool} {k p : ℕ}
    (hp : p ∈ thirdSortedPositions s k) :
    p < ceilDiv s.length k * thirdH k := by
  rw [thirdSortedPositions, List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp_in⟩
  have hi_lt : i < ceilDiv s.length k := List.mem_range.mp hi
  have hbi := thirdBlockPair_bounds k i
    (binaryValue ((splitBlocks (ceilDiv s.length k) k s).getD i []))
  have hp_lt : p < (i + 1) * thirdH k := by
    dsimp only at hp_in
    split_ifs at hp_in <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in
    · rcases hp_in with rfl | rfl
      · exact lt_of_le_of_lt (le_max_left _ _) hbi.2.2
      · exact lt_of_le_of_lt (le_max_right _ _) hbi.2.2
    · rcases hp_in with rfl | rfl
      · exact lt_of_le_of_lt (le_max_right _ _) hbi.2.2
      · exact lt_of_le_of_lt (le_max_left _ _) hbi.2.2
  have hle : (i + 1) * thirdH k ≤ ceilDiv s.length k * thirdH k :=
    Nat.mul_le_mul_right _ hi_lt
  omega

/-- **Theorem 4 (`main.tex:660-671`, Third Approach `A0` insertion count)**:
given a nonempty secret message `s`, positive secret key `k`, `n = ⌈|s| / k⌉` (equals `|s| / k`
when `k ∣ |s|`), coprime moduli `p₁ = 2 ^ ⌈k / 2⌉` and `p₂ = p₁ + 1`, and a clean cover `f`
having at least `n * 2 * p₂` between-character locations, the number `N` of `A0` insertions is
`3` if `|s| ≤ k` and `2 * n + 1` if `|s| > k`. -/
theorem theorem4_third_approach_count {s : List Bool} {k : ℕ} {f : List PdfChar}
    (hs : 0 < s.length) (hk : 0 < k) (hf : IsCleanCover f)
    (hcover : ceilDiv s.length k * thirdH k ≤ f.length - 1) :
    a0Count (thirdApproachHide s k f) =
      if s.length ≤ k then 3 else 2 * ceilDiv s.length k + 1 := by
  have hne : thirdSortedPositions s k ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_thirdSortedPositions, List.length_nil] at hlen
    have := one_le_ceilDiv hs hk
    omega
  have hnodup : (thirdSortedPositions s k).Nodup :=
    (thirdSortedPositions_pairwise_lt s k).imp ne_of_lt
  have hbound : ∀ p ∈ thirdSortedPositions s k, p < f.length - 1 := fun p hp ↦
    lt_of_lt_of_le (thirdSortedPositions_lt hp) hcover
  rw [thirdApproachHide, a0Count_embedSingleAndEnd hf hne hnodup hbound,
    length_thirdSortedPositions]
  split_ifs with hle
  · rw [ceilDiv_eq_one_of_le hs hle]
  · rfl

/-- Decode consecutive block pairs of sorted positions back into `k`-bit blocks (Steps 4–7 of
Third Approach recovery, `main.tex:627-656`). -/
@[expose] def decodeThirdPositionsAux (k i : ℕ) : List ℕ → List (List Bool)
  | a :: b :: rest =>
    let l := i * thirdH k
    let da := a - l
    let db := b - l
    let (r₁, r₂) := if da % 2 = 0 then (da / 2, db / 2) else (db / 2, da / 2)
    let d := garner [firstP1 k, firstP2 k] [r₁, r₂]
    binaryWord k d :: decodeThirdPositionsAux k (i + 1) rest
  | _ => []

/-- **Third Approach recovery method** (`main.tex:582-656`): recovers sorted positions via the
character-pair scanner, extracts `(r₁, r₂)` by parity within each `h`-wide frame, reconstructs
each block via Garner's algorithm, and merges blocks into `s`. -/
@[expose] def thirdApproachRecover (stego : List PdfChar) (k : ℕ) : List Bool :=
  mergeBlocks (decodeThirdPositionsAux k 0 (scanSingleAndEndPositions stego))

private theorem decodeThirdPositionsAux_eq (s : List Bool) (k n : ℕ) (blks : List (List Bool))
    (hblks : blks = splitBlocks n k s) :
    ∀ (start m : ℕ), start + m = n →
      decodeThirdPositionsAux k start
          (((List.range m).map (start + ·)).flatMap fun i ↦
            let d := binaryValue (blks.getD i [])
            let a := i * thirdH k + 2 * (d % firstP1 k)
            let b := i * thirdH k + 1 + 2 * (d % firstP2 k)
            if a < b then [a, b] else [b, a]) =
        ((List.range m).map (start + ·)).map fun i ↦ blks.getD i [] := by
  intro start m
  induction m generalizing start with
  | zero => intro _; simp [decodeThirdPositionsAux]
  | succ m ih =>
    intro hsum
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_cons]
    have hshift :
        List.map (start + ·) (List.map Nat.succ (List.range m)) =
          List.map (start + 1 + ·) (List.range m) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]; omega
    rw [hshift]
    have hlt_n : start < n := by omega
    have hblk_len : (blks.getD start []).length = k :=
      hblks ▸ length_getD_splitBlocks hlt_n
    set d := binaryValue (blks.getD start [])
    have hd_lt_pow : d < 2 ^ k := hblk_len ▸ binaryValue_lt_two_pow _
    have hd_lt_prod : d < firstP1 k * firstP2 k :=
      lt_trans hd_lt_pow (two_pow_lt_firstP1_mul_firstP2 k)
    have hgarner : garner [firstP1 k, firstP2 k] [d % firstP1 k, d % firstP2 k] = d :=
      garner_two_eq (firstP1_pos k) (firstP2_pos k) (coprime_firstP1_firstP2 k) hd_lt_prod
    have hbw : binaryWord k d = blks.getD start [] := by
      apply binaryValue_injective_of_length_eq
      · rw [length_binaryWord hd_lt_pow, hblk_len]
      · rw [binaryValue_binaryWord]
    have hrec := ih (start + 1) (by omega)
    dsimp only
    split_ifs with hlt
    · simp only [Nat.add_zero, List.cons_append, List.nil_append, decodeThirdPositionsAux]
      have hda : start * thirdH k + 2 * (d % firstP1 k) - start * thirdH k =
          2 * (d % firstP1 k) := by omega
      have hdb : start * thirdH k + 1 + 2 * (d % firstP2 k) - start * thirdH k =
          1 + 2 * (d % firstP2 k) := by omega
      rw [hda, hdb]
      have heven : 2 * (d % firstP1 k) % 2 = 0 := by omega
      have hdiv1 : 2 * (d % firstP1 k) / 2 = d % firstP1 k := by omega
      have hdiv2 : (1 + 2 * (d % firstP2 k)) / 2 = d % firstP2 k := by omega
      simp only [heven, ↓reduceIte, hdiv1, hdiv2, hgarner, hbw, hrec]
    · simp only [Nat.add_zero, List.cons_append, List.nil_append, decodeThirdPositionsAux]
      have hda : start * thirdH k + 1 + 2 * (d % firstP2 k) - start * thirdH k =
          1 + 2 * (d % firstP2 k) := by omega
      have hdb : start * thirdH k + 2 * (d % firstP1 k) - start * thirdH k =
          2 * (d % firstP1 k) := by omega
      rw [hda, hdb]
      have hodd : ¬ ((1 + 2 * (d % firstP2 k)) % 2 = 0) := by omega
      have hdiv1 : 2 * (d % firstP1 k) / 2 = d % firstP1 k := by omega
      have hdiv2 : (1 + 2 * (d % firstP2 k)) / 2 = d % firstP2 k := by omega
      simp only [hodd, ↓reduceIte, hdiv1, hdiv2, hgarner, hbw, hrec]

/-- **Lossless round-trip recovery for Third Approach (`main.tex:538-656`)**:
for every `k ≥ 1`, `n ≥ 1`, secret message `s` with `s.length = n * k`, and sufficiently long
clean cover `f`, `thirdApproachRecover (thirdApproachHide s k f) k = s`. -/
theorem thirdApproachRecover_hide {s : List Bool} {k n : ℕ} {f : List PdfChar}
    (hk : 0 < k) (hn : 0 < n) (hs : s.length = n * k) (hf : IsCleanCover f)
    (hcover : n * thirdH k ≤ f.length - 1) :
    thirdApproachRecover (thirdApproachHide s k f) k = s := by
  have hceil : ceilDiv s.length k = n := by
    rw [hs, ceilDiv_eq_div_of_dvd hk (dvd_mul_left k n), Nat.mul_div_cancel n hk]
  have hne : thirdSortedPositions s k ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_thirdSortedPositions, hceil, List.length_nil] at hlen
    omega
  have hbound : ∀ p ∈ thirdSortedPositions s k, p < f.length - 1 := fun p hp ↦
    lt_of_lt_of_le (thirdSortedPositions_lt hp) (hceil ▸ hcover)
  rw [thirdApproachRecover, thirdApproachHide,
    scanSingleAndEndPositions_embedSingleAndEnd hf hne (thirdSortedPositions_pairwise_lt s k)
      hbound]
  have hpos_eq :
      thirdSortedPositions s k =
        ((List.range n).map (0 + ·)).flatMap fun i ↦
          let d := binaryValue ((splitBlocks n k s).getD i [])
          let a := i * thirdH k + 2 * (d % firstP1 k)
          let b := i * thirdH k + 1 + 2 * (d % firstP2 k)
          if a < b then [a, b] else [b, a] := by
    rw [thirdSortedPositions, hceil]
    simp
  rw [hpos_eq, decodeThirdPositionsAux_eq s k n (splitBlocks n k s) rfl 0 n (Nat.zero_add n)]
  have hblks_eq :
      ((List.range n).map (0 + ·)).map (fun i ↦ (splitBlocks n k s).getD i []) =
        splitBlocks n k s := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map, List.length_range] at hi
      have hi' : i < (splitBlocks n k s).length := by simp [hi]
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [hblks_eq, mergeBlocks_splitBlocks hs]

/-- Benchmark verification of **Table 5 (`main.tex:1003-1021`)**: for `|s| = 304` bits, the
Theorem 4 formula matches every reported value `k ∈ {1, 2, 3, 16, 76, 152, 228, 304, 380, 456}`. -/
theorem table5_third_approach_values :
    let formula (k : ℕ) : ℕ := if 304 ≤ k then 3 else 2 * ceilDiv 304 k + 1
    formula 1 = 609 ∧ formula 2 = 305 ∧ formula 3 = 205 ∧ formula 16 = 39 ∧
    formula 76 = 9 ∧ formula 152 = 5 ∧ formula 228 = 5 ∧ formula 304 = 3 ∧
    formula 380 = 3 ∧ formula 456 = 3 := by
  decide

/-! ### Section 6.4: Fourth Approach (`main.tex:674-763`) -/

/-- First modulus of the Fourth Approach: `p₁ = 2 ^ ⌊n / 2⌋` (`main.tex:687`). -/
@[expose] def fourthP1 (n : ℕ) : ℕ :=
  2 ^ (n / 2)

/-- Second modulus of the Fourth Approach: `p₂ = p₁ + 1 = 2 ^ ⌊n / 2⌋ + 1` (`main.tex:687`). -/
@[expose] def fourthP2 (n : ℕ) : ℕ :=
  fourthP1 n + 1

/-- `fourthP1 n` is strictly positive for all `n`. -/
theorem fourthP1_pos (n : ℕ) : 0 < fourthP1 n :=
  Nat.two_pow_pos (n / 2)

/-- `fourthP2 n` is strictly positive for all `n`. -/
theorem fourthP2_pos (n : ℕ) : 0 < fourthP2 n :=
  Nat.succ_pos (fourthP1 n)

/-- `fourthP1 n` and `fourthP2 n` are always coprime (`main.tex:685`). -/
theorem coprime_fourthP1_fourthP2 (n : ℕ) : Nat.Coprime (fourthP1 n) (fourthP2 n) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (fourthP1 n))

/-- For even `n`, the Fourth Approach CRT modulus exceeds `2 ^ n`: `2 ^ n < p₁ * p₂`. -/
theorem two_pow_lt_fourthP1_mul_fourthP2_of_even {n : ℕ} (hn : Even n) :
    2 ^ n < fourthP1 n * fourthP2 n := by
  rcases hn with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  have hsq : 2 ^ (m + m) = 2 ^ m * 2 ^ m := pow_add 2 m m
  rw [fourthP2, fourthP1, hdiv, hsq, Nat.mul_add_one]
  linarith [Nat.two_pow_pos m]

/-- For odd `n ≥ 3`, the Fourth Approach CRT modulus `p₁ * p₂` is strictly smaller than `2 ^ n`. -/
theorem fourthP1_mul_fourthP2_lt_two_pow_of_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    fourthP1 n * fourthP2 n < 2 ^ n := by
  rcases hn with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [fourthP2, fourthP1, hdiv, Nat.mul_add_one]
  have hpow : 2 ^ (2 * m + 1) = 2 ^ m * 2 ^ m + 2 ^ m * 2 ^ m := by
    rw [pow_succ, ← pow_add, ← two_mul]; ring
  have hlt : 2 ^ m < 2 ^ m * 2 ^ m := by
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    nlinarith [Nat.two_pow_pos m]
  linarith

/-- The three `A0` insertion locations `(pos₀, pos₁, pos₂)` of the Fourth Approach
(`main.tex:683, 702-703`): `pos₀ = n`, `pos₁ = n + 2 * r₁`, `pos₂ = n + 2 * r₂ + 1`. -/
@[expose] def fourthPositions (s : List Bool) : ℕ × ℕ × ℕ :=
  let n := s.length
  let d := binaryValue s
  let r₁ := d % fourthP1 n
  let r₂ := d % fourthP2 n
  (n, n + 2 * r₁, n + 2 * r₂ + 1)

/-- Multiplicity map for the Fourth Approach (`main.tex:683, 706`): inserts one `A0` at each of
`pos₀`, `pos₁`, and `pos₂` (accumulating if `pos₁ = pos₀`, i.e., `r₁ = 0`). -/
@[expose] def fourthApproachMult (s : List Bool) (i : ℕ) : ℕ :=
  let (p₀, p₁, p₂) := fourthPositions s
  (if i = p₀ then 1 else 0) + (if i = p₁ then 1 else 0) + (if i = p₂ then 1 else 0)

/-- **Fourth Approach hiding method** (`main.tex:677-707`): embeds three `A0`s at positions
`n`, `n + 2 * r₁`, and `n + 2 * r₂ + 1` in cover PDF `f`. -/
@[expose] def fourthApproachHide (s : List Bool) (f : List PdfChar) : List PdfChar :=
  embedAtLocations f (fourthApproachMult s)

/-- **Theorem 5 (`main.tex:752-758`, Fourth Approach `A0` insertion count)**:
given any secret message `s` of length `n` and a clean cover `f` with at least
`n + 2 * p₂ + 1` between-character locations (`p₁ = 2 ^ ⌊n / 2⌋`, `p₂ = p₁ + 1`), the number `N`
of `A0` insertions performed in `f` is identically `3`. -/
theorem theorem5_fourth_approach_count {s : List Bool} {f : List PdfChar} (hf : IsCleanCover f)
    (hcover : s.length + 2 * fourthP2 s.length < f.length - 1) :
    a0Count (fourthApproachHide s f) = 3 := by
  rw [fourthApproachHide, a0Count_embedAtLocations hf]
  set p₀ := s.length
  set p₁ := s.length + 2 * (binaryValue s % fourthP1 s.length)
  set p₂ := s.length + 2 * (binaryValue s % fourthP2 s.length) + 1
  have hp₀ : p₀ ∈ Finset.range (f.length - 1) := by
    rw [Finset.mem_range]; omega
  have hp₁ : p₁ ∈ Finset.range (f.length - 1) := by
    rw [Finset.mem_range]
    have hr1 : binaryValue s % fourthP1 s.length < fourthP1 s.length :=
      Nat.mod_lt _ (fourthP1_pos s.length)
    have hle : fourthP1 s.length < fourthP2 s.length := Nat.lt_succ_self _
    have hcov : p₀ + 2 * fourthP2 s.length < f.length - 1 := hcover
    omega
  have hp₂ : p₂ ∈ Finset.range (f.length - 1) := by
    rw [Finset.mem_range]
    have hr2 : binaryValue s % fourthP2 s.length < fourthP2 s.length :=
      Nat.mod_lt _ (fourthP2_pos s.length)
    have hcov : p₀ + 2 * fourthP2 s.length < f.length - 1 := hcover
    omega
  have hfun :
      (fun i ↦ fourthApproachMult s i) =
        fun i ↦ (if i = p₀ then 1 else 0) + (if i = p₁ then 1 else 0) +
          (if i = p₂ then 1 else 0) :=
    rfl
  rw [hfun, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hp₀, hp₁, hp₂, ↓reduceIte]

/-- Expand `(location, multiplicity)` pairs into the sorted multiset of all `A0` locations. -/
@[expose] def expandRuns (runs : List (ℕ × ℕ)) : List ℕ :=
  runs.flatMap fun (loc, cnt) ↦ List.replicate cnt loc

/-- **Fourth Approach recovery method** (`main.tex:709-748`): scans the three `A0` locations
`p₀ ≤ p₁ ≤ p₂`, recovers `n = p₀`, subtracts `n`, swaps if the first offset is odd, computes
`r₁ = evenOffset / 2` and `r₂ = (oddOffset - 1) / 2`, reconstructs `dec` via Garner's algorithm,
and outputs the `n`-bit binary representation. -/
@[expose] def fourthApproachRecover (stego : List PdfChar) : List Bool :=
  match expandRuns (scanPositiveRuns stego) with
  | [n, q₁, q₂] =>
    let d₁ := q₁ - n
    let d₂ := q₂ - n
    let (e, o) := if d₁ % 2 = 1 then (d₂, d₁) else (d₁, d₂)
    let r₁ := e / 2
    let r₂ := (o - 1) / 2
    let dec := garner [fourthP1 n, fourthP2 n] [r₁, r₂]
    binaryWord n dec
  | _ => []

private theorem eq_of_perm_of_pairwise_lt {l₁ l₂ : List ℕ} (hperm : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.nil_eq hperm)
  | cons a tl ih =>
    cases l₂ with
    | nil => exact absurd (List.Perm.nil_eq hperm.symm).symm (List.cons_ne_nil a tl)
    | cons b tl' =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_mem : a ∈ b :: tl' := hperm.subset List.mem_cons_self
      have hb_mem : b ∈ a :: tl := hperm.symm.subset List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb'
          · rfl
          · have h1 := h₂.1 a ha'
            have h2 := h₁.1 b hb'
            omega
      subst hab
      congr 1
      exact ih ((List.perm_cons a).mp hperm) h₁.2 h₂.2

private theorem expandRuns_range_three {L p₀ p₁ p₂ : ℕ}
    (hp₀ : p₀ < L) (hp₁ : p₁ < L) (hp₂ : p₂ < L)
    (hle01 : p₀ ≤ p₁) (hlt02 : p₀ < p₂) (hne12 : p₁ ≠ p₂) :
    expandRuns
        (((List.range L).filter
            (fun i ↦ decide (0 < (if i = p₀ then 1 else 0) + (if i = p₁ then 1 else 0) +
              (if i = p₂ then 1 else 0)))).map
          (fun i ↦ (i, (if i = p₀ then 1 else 0) + (if i = p₁ then 1 else 0) +
              (if i = p₂ then 1 else 0)))) =
      if p₁ < p₂ then [p₀, p₁, p₂] else [p₀, p₂, p₁] := by
  let mult : ℕ → ℕ := fun i ↦
    (if i = p₀ then 1 else 0) + (if i = p₁ then 1 else 0) + (if i = p₂ then 1 else 0)
  change expandRuns (((List.range L).filter (fun i ↦ decide (0 < mult i))).map
      (fun i ↦ (i, mult i))) = _
  have hfilt_sorted : ((List.range L).filter (fun i ↦ decide (0 < mult i))).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  by_cases h01 : p₀ = p₁
  · subst h01
    have hlt12 : p₀ < p₂ := hlt02
    have hfilt_eq : (List.range L).filter (fun i ↦ decide (0 < mult i)) = [p₀, p₂] := by
      have hperm : ((List.range L).filter (fun i ↦ decide (0 < mult i))).Perm [p₀, p₂] := by
        rw [List.perm_ext_iff_of_nodup (hfilt_sorted.imp ne_of_lt)
          (by simp [Nat.ne_of_lt hlt12])]
        intro x
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons,
          List.not_mem_nil, or_false, mult]
        constructor
        · rintro ⟨_, hpos⟩
          by_cases hx0 : x = p₀
          · exact Or.inl hx0
          · by_cases hx2 : x = p₂
            · exact Or.inr hx2
            · simp [hx0, hx2] at hpos
        · rintro (rfl | rfl)
          · exact ⟨hp₀, by simp⟩
          · exact ⟨hp₂, by simp⟩
      have hpair : ([p₀, p₂] : List ℕ).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨by simp [hlt12], List.pairwise_singleton _ _⟩
      exact eq_of_perm_of_pairwise_lt hperm hfilt_sorted hpair
    rw [hfilt_eq]
    have hm0 : mult p₀ = 2 := by simp [mult, Nat.ne_of_lt hlt12]
    have hm2 : mult p₂ = 1 := by simp [mult, Nat.ne_of_gt hlt12]
    simp [expandRuns, hm0, hm2, hlt12]
  · have hlt01 : p₀ < p₁ := Nat.lt_of_le_of_ne hle01 h01
    split_ifs with h12
    · have hfilt_eq : (List.range L).filter (fun i ↦ decide (0 < mult i)) = [p₀, p₁, p₂] := by
        have hpair : ([p₀, p₁, p₂] : List ℕ).Pairwise (· < ·) := by
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨by simp [h12],
            List.pairwise_singleton _ _⟩⟩
          intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> omega
        have hperm : ((List.range L).filter (fun i ↦ decide (0 < mult i))).Perm [p₀, p₁, p₂] := by
          rw [List.perm_ext_iff_of_nodup (hfilt_sorted.imp ne_of_lt) (hpair.imp ne_of_lt)]
          intro x
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons,
            List.not_mem_nil, or_false, mult]
          constructor
          · rintro ⟨_, hpos⟩
            by_cases hx0 : x = p₀
            · exact Or.inl hx0
            · by_cases hx1 : x = p₁
              · exact Or.inr (Or.inl hx1)
              · by_cases hx2 : x = p₂
                · exact Or.inr (Or.inr hx2)
                · simp [hx0, hx1, hx2] at hpos
          · rintro (rfl | rfl | rfl)
            · exact ⟨hp₀, by simp⟩
            · exact ⟨hp₁, by simp⟩
            · exact ⟨hp₂, by simp⟩
        exact eq_of_perm_of_pairwise_lt hperm hfilt_sorted hpair
      rw [hfilt_eq]
      have hm0 : mult p₀ = 1 := by simp [mult, Nat.ne_of_lt hlt01, Nat.ne_of_lt hlt02]
      have hm1 : mult p₁ = 1 := by simp [mult, Nat.ne_of_gt hlt01, Nat.ne_of_lt h12]
      have hm2 : mult p₂ = 1 := by simp [mult, Nat.ne_of_gt hlt02, Nat.ne_of_gt h12]
      simp [expandRuns, hm0, hm1, hm2]
    · have h21 : p₂ < p₁ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h12) (Ne.symm hne12)
      have hfilt_eq : (List.range L).filter (fun i ↦ decide (0 < mult i)) = [p₀, p₂, p₁] := by
        have hpair : ([p₀, p₂, p₁] : List ℕ).Pairwise (· < ·) := by
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨by simp [h21],
            List.pairwise_singleton _ _⟩⟩
          intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> omega
        have hperm : ((List.range L).filter (fun i ↦ decide (0 < mult i))).Perm [p₀, p₂, p₁] := by
          rw [List.perm_ext_iff_of_nodup (hfilt_sorted.imp ne_of_lt) (hpair.imp ne_of_lt)]
          intro x
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons,
            List.not_mem_nil, or_false, mult]
          constructor
          · rintro ⟨_, hpos⟩
            by_cases hx0 : x = p₀
            · exact Or.inl hx0
            · by_cases hx2 : x = p₂
              · exact Or.inr (Or.inl hx2)
              · by_cases hx1 : x = p₁
                · exact Or.inr (Or.inr hx1)
                · simp [hx0, hx1, hx2] at hpos
          · rintro (rfl | rfl | rfl)
            · exact ⟨hp₀, by simp⟩
            · exact ⟨hp₂, by simp⟩
            · exact ⟨hp₁, by simp⟩
        exact eq_of_perm_of_pairwise_lt hperm hfilt_sorted hpair
      rw [hfilt_eq]
      have hm0 : mult p₀ = 1 := by simp [mult, Nat.ne_of_lt hlt01, Nat.ne_of_lt hlt02]
      have hm2 : mult p₂ = 1 := by simp [mult, Nat.ne_of_gt hlt02, Nat.ne_of_lt h21]
      have hm1 : mult p₁ = 1 := by simp [mult, Nat.ne_of_gt hlt01, Nat.ne_of_gt h21]
      simp [expandRuns, hm0, hm1, hm2]

/-- **Lossless round-trip recovery for Fourth Approach on all even-length messages** (including
when `r₁ = 0` causes a double-`A0` at location `n`): for every `s` with `Even s.length` and
sufficiently long clean cover `f`, `fourthApproachRecover (fourthApproachHide s f) = s`. -/
theorem fourthApproachRecover_hide_of_even {s : List Bool} {f : List PdfChar}
    (heven : Even s.length) (hf : IsCleanCover f)
    (hcover : s.length + 2 * fourthP2 s.length < f.length - 1) :
    fourthApproachRecover (fourthApproachHide s f) = s := by
  have hfne : f ≠ [] := by
    intro hnil; subst hnil; simp at hcover
  set n := s.length
  set d := binaryValue s
  set r₁ := d % fourthP1 n
  set r₂ := d % fourthP2 n
  have hr1 : r₁ < fourthP1 n := Nat.mod_lt d (fourthP1_pos n)
  have hr2 : r₂ < fourthP2 n := Nat.mod_lt d (fourthP2_pos n)
  have hp₀ : n < f.length - 1 := by omega
  have hp₁ : n + 2 * r₁ < f.length - 1 := by
    have : fourthP1 n < fourthP2 n := Nat.lt_succ_self _; omega
  have hp₂ : n + 2 * r₂ + 1 < f.length - 1 := by omega
  have hexp :
      expandRuns (scanPositiveRuns (fourthApproachHide s f)) =
        if n + 2 * r₁ < n + 2 * r₂ + 1 then [n, n + 2 * r₁, n + 2 * r₂ + 1]
        else [n, n + 2 * r₂ + 1, n + 2 * r₁] := by
    rw [fourthApproachHide, scanPositiveRuns_embedAtLocations hf hfne]
    exact expandRuns_range_three hp₀ hp₁ hp₂ (by omega) (by omega) (by omega)
  have hd_lt_pow : d < 2 ^ n := binaryValue_lt_two_pow s
  have hd_lt_prod : d < fourthP1 n * fourthP2 n :=
    lt_trans hd_lt_pow (two_pow_lt_fourthP1_mul_fourthP2_of_even heven)
  have hgarner : garner [fourthP1 n, fourthP2 n] [r₁, r₂] = d :=
    garner_two_eq (fourthP1_pos n) (fourthP2_pos n) (coprime_fourthP1_fourthP2 n) hd_lt_prod
  have hbw : binaryWord n d = s := by
    apply binaryValue_injective_of_length_eq
    · rw [length_binaryWord hd_lt_pow]
    · rw [binaryValue_binaryWord]
  rw [fourthApproachRecover, hexp]
  split_ifs with hlt
  · dsimp only
    have hsub1 : n + 2 * r₁ - n = 2 * r₁ := by omega
    have hsub2 : n + 2 * r₂ + 1 - n = 2 * r₂ + 1 := by omega
    rw [hsub1, hsub2]
    have hnotodd : ¬ ((2 * r₁) % 2 = 1) := by omega
    have hdiv1 : 2 * r₁ / 2 = r₁ := by omega
    have hdiv2 : (2 * r₂ + 1 - 1) / 2 = r₂ := by omega
    simp only [hnotodd, ↓reduceIte, hdiv1, hdiv2, hgarner, hbw]
  · dsimp only
    have hsub1 : n + 2 * r₂ + 1 - n = 2 * r₂ + 1 := by omega
    have hsub2 : n + 2 * r₁ - n = 2 * r₁ := by omega
    rw [hsub1, hsub2]
    have hodd : (2 * r₂ + 1) % 2 = 1 := by omega
    have hdiv1 : 2 * r₁ / 2 = r₁ := by omega
    have hdiv2 : (2 * r₂ + 1 - 1) / 2 = r₂ := by omega
    simp only [hodd, ↓reduceIte, hdiv1, hdiv2, hgarner, hbw]

/-- **Odd-length non-injectivity witness for Fourth Approach (`main.tex:687, 717`)**:
for `n = 3`, `p₁ = 2 ^ ⌊3 / 2⌋ = 2`, `p₂ = 3`, and `p₁ * p₂ = 6 < 8 = 2 ^ 3`, so the two
distinct 3-bit messages `s₁ = [false, false, false]` (`dec = 0`) and
`s₂ = [true, true, false]` (`dec = 6`) produce identical remainders, identical insertion
positions `(3, 3, 4)`, and **identical stego PDF files** for every cover `f`. Hence no
recovery algorithm can distinguish `s₁` and `s₂` from the stego file. -/
theorem fourthApproach_odd_collision (f : List PdfChar) :
    let s₁ : List Bool := [false, false, false]
    let s₂ : List Bool := [true, true, false]
    s₁ ≠ s₂ ∧ s₁.length = 3 ∧ s₂.length = 3 ∧
    fourthPositions s₁ = fourthPositions s₂ ∧
    fourthApproachHide s₁ f = fourthApproachHide s₂ f := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hpos : fourthPositions [false, false, false] = fourthPositions [true, true, false] := by
    decide
  exact congrArg (embedAtLocations f) (funext fun i ↦ by simp only [fourthApproachMult, hpos])

/-- **Position-collision witness for Fourth Approach (`main.tex:675, 702`)**:
whenever `p₁ ∣ binaryValue s` (e.g., `s = [false, false]`, `n = 2`, `p₁ = 2`, `r₁ = 0`),
`pos₁ = n = pos₀`, so the `3` inserted `A0`s occupy only `2` distinct between-character
locations rather than three distinct locations. -/
theorem fourthApproach_pos_collision_of_dvd :
    let s : List Bool := [false, false]
    let (p₀, p₁, p₂) := fourthPositions s
    p₀ = p₁ ∧ p₁ ≠ p₂ ∧
    a0Count (fourthApproachHide s (cleanCover 20)) = 3 ∧
    (scanPositiveRuns (fourthApproachHide s (cleanCover 20))).length = 2 := by
  decide

/-- Joint non-vacuity witness for Theorems 4 and 5 (Third Approach with `k = 4, n = 2, |s| = 8`
yielding `N = 5` and exact recovery; Fourth Approach with even `|s| = 6` yielding `N = 3` and
exact recovery). -/
theorem third_and_fourth_approach_witness :
    let s3 : List Bool := [true, false, true, true, false, true, false, false]
    let s4 : List Bool := [true, false, true, true, false, true]
    let f : List PdfChar := cleanCover 40
    IsCleanCover f ∧
    a0Count (thirdApproachHide s3 4 f) = 5 ∧
    thirdApproachRecover (thirdApproachHide s3 4 f) 4 = s3 ∧
    a0Count (fourthApproachHide s4 f) = 3 ∧
    fourthApproachRecover (fourthApproachHide s4 f) = s4 := by
  refine ⟨isCleanCover_cleanCover 40, ?_, ?_, ?_, ?_⟩
  · exact theorem4_third_approach_count (by decide) (by decide)
      (isCleanCover_cleanCover 40) (by decide)
  · exact thirdApproachRecover_hide (n := 2) (by decide) (by decide) (by decide)
      (isCleanCover_cleanCover 40) (by decide)
  · exact theorem5_fourth_approach_count (isCleanCover_cleanCover 40) (by decide)
  · exact fourthApproachRecover_hide_of_even ⟨3, rfl⟩ (isCleanCover_cleanCover 40) (by decide)

end Papers.arxiv_1506_01256
