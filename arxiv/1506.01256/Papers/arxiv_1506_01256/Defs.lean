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

public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PDF Cover Stream Model, Preprocessing, and Bit-Block Primitives

Core definitions for `arXiv:1506.01256` (*PDF Steganography based on Chinese Remainder Theorem*
by René Ndoundam and Stéphane Gael R. Ekodeck):

* **Section 5 (`main.tex:141-160`)**: character-stream model of a cover PDF document (`PdfChar`),
  the non-breaking space byte `0xA0` (`a0Byte`), space byte `0x20` (`spaceByte`), cover
  preprocessing (`preprocess`) that replaces positive-width `A0` characters with `0x20` and
  deletes zero-width `A0` characters, and between-character `A0` insertion/extraction primitives.
* **Section 6 (`main.tex:162-164`)**: bit-string block splitting/merging and fixed-width binary
  conversion built directly on `Cslib.BitString.listRows`, `Cslib.BitString.binaryValue`, and
  `Cslib.BitString.binaryWord` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_1506_01256.PdfChar`: a character in a PDF text stream with ASCII byte and width.
* `Papers.arxiv_1506_01256.preprocess`: cover cleansing algorithm of Section 5.
* `Papers.arxiv_1506_01256.embedAtLocations`: inserts `mult i` zero-width `A0` characters at
  between-character location `i`.
* `Papers.arxiv_1506_01256.embedSingleAndEnd`: embeds single `A0`s at sorted positions and a
  double `A0` end-marker at the last position (Approaches 2 and 3).
* `Papers.arxiv_1506_01256.scanSingleAndEndPositions`: character-pair scanner recovering sorted
  embedded positions up to the double-`A0` stop marker.

## Main results

* `Papers.arxiv_1506_01256.isCleanCover_preprocess`,
  `Papers.arxiv_1506_01256.a0Count_preprocess`: preprocessing removes every `A0` character.
* `Papers.arxiv_1506_01256.a0Count_embedAtLocations`,
  `Papers.arxiv_1506_01256.a0Count_embedSingleAndEnd`: exact count of inserted `A0` characters.
* `Papers.arxiv_1506_01256.scanSingleAndEndPositions_embedSingleAndEnd`: exact recovery of
  strictly increasing between-character positions from the stego stream.
-/

public section

namespace Papers.arxiv_1506_01256

open Cslib.BitString

/-! ### PDF character stream and Section 5 preprocessing -/

/-- The non-breaking space ASCII/Latin-1 byte `0xA0` used as invisible steganographic carrier. -/
@[expose] def a0Byte : UInt8 := 0xA0

/-- The standard space ASCII byte `0x20`. -/
@[expose] def spaceByte : UInt8 := 0x20

/-- A character in a PDF text stream, carrying its byte code and display width (`sizeof`). -/
@[ext] structure PdfChar where
  /-- Byte code of the character (e.g., `0x20` for space, `0xA0` for non-breaking space). -/
  code : UInt8
  /-- Display width in the PDF reader window (`0` for invisible zero-width `A0`). -/
  width : ℕ
  deriving DecidableEq, Repr

/-- A zero-width `A0` character inserted by the null-space steganography schemes. -/
@[expose] def zeroWidthA0 : PdfChar := ⟨a0Byte, 0⟩

/-- A canonical non-`A0` printable character (ASCII `'a'`) for constructing concrete covers. -/
@[expose] def coverCharA : PdfChar := ⟨0x61, 1⟩

/-- Predicate stating that a PDF character stream contains no `A0` characters. -/
@[expose] def IsCleanCover (f : List PdfChar) : Prop :=
  ∀ c ∈ f, c.code ≠ a0Byte

/-- Number of `A0` characters occurring in a PDF character stream. -/
@[expose] def a0Count (f : List PdfChar) : ℕ :=
  (f.filter fun c ↦ c.code == a0Byte).length

/-- Section 5 preprocessing (`main.tex:143-156`): replace every `A0` with `width > 0` by a space
character (`0x20`) and remove every `A0` with `width = 0`. -/
@[expose] def preprocess : List PdfChar → List PdfChar
  | [] => []
  | c :: cs =>
    if c.code == a0Byte then
      if 0 < c.width then ⟨spaceByte, c.width⟩ :: preprocess cs
      else preprocess cs
    else c :: preprocess cs

/-- `preprocess` produces a cover stream containing no `A0` characters. -/
theorem isCleanCover_preprocess (f : List PdfChar) : IsCleanCover (preprocess f) := by
  induction f with
  | nil => intro c hc; simp [preprocess] at hc
  | cons c cs ih =>
    intro x hx
    simp only [preprocess] at hx
    split_ifs at hx with h1 h2
    · rcases List.mem_cons.mp hx with rfl | hx'
      · change spaceByte ≠ a0Byte; decide
      · exact ih x hx'
    · exact ih x hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · intro heq; exact h1 (by simp [heq])
      · exact ih x hx'

/-- A clean cover stream has zero `A0` characters. -/
theorem a0Count_eq_zero_of_clean {f : List PdfChar} (hf : IsCleanCover f) : a0Count f = 0 := by
  rw [a0Count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro c hc
  simp [hf c hc]

/-- Preprocessing leaves zero `A0` characters in the cover PDF file. -/
theorem a0Count_preprocess (f : List PdfChar) : a0Count (preprocess f) = 0 :=
  a0Count_eq_zero_of_clean (isCleanCover_preprocess f)

/-- Preprocessing does not increase the length of the cover PDF file. -/
theorem length_preprocess_le (f : List PdfChar) : (preprocess f).length ≤ f.length := by
  induction f with
  | nil => simp [preprocess]
  | cons c cs ih =>
    simp only [preprocess, List.length_cons]
    split_ifs
    · simp only [List.length_cons]; omega
    · omega
    · simp only [List.length_cons]; omega

/-- `a0Count` is additive over list concatenation. -/
@[simp] theorem a0Count_append (f g : List PdfChar) :
    a0Count (f ++ g) = a0Count f + a0Count g := by
  simp only [a0Count, List.filter_append, List.length_append]

/-- `a0Count` on `List.replicate n zeroWidthA0` equals `n`. -/
@[simp] theorem a0Count_replicate_zeroWidthA0 (n : ℕ) :
    a0Count (List.replicate n zeroWidthA0) = n := by
  induction n with
  | zero => simp [a0Count]
  | succ n ih =>
    rw [List.replicate_succ, a0Count, List.filter_cons]
    have hbeq : (zeroWidthA0.code == a0Byte) = true := rfl
    rw [hbeq]
    simp only [↓reduceIte, List.length_cons]
    rw [← a0Count, ih]

/-- `a0Count` on a single non-`A0` character is zero. -/
theorem a0Count_cons_ne {c : PdfChar} (hc : c.code ≠ a0Byte) (cs : List PdfChar) :
    a0Count (c :: cs) = a0Count cs := by
  have hbeq : (c.code == a0Byte) = false := beq_false_of_ne hc
  simp [a0Count, hbeq]

/-- `a0Count` on a single `A0` character adds `1`. -/
theorem a0Count_cons_eq {c : PdfChar} (hc : c.code = a0Byte) (cs : List PdfChar) :
    a0Count (c :: cs) = a0Count cs + 1 := by
  have hbeq : (c.code == a0Byte) = true := beq_iff_eq.mpr hc
  simp [a0Count, hbeq]

/-- A clean cover of length `L` constructed from `coverCharA`. -/
@[expose] def cleanCover (L : ℕ) : List PdfChar :=
  List.replicate L coverCharA

/-- `cleanCover L` has length `L`. -/
@[simp] theorem length_cleanCover (L : ℕ) : (cleanCover L).length = L := by
  simp [cleanCover]

/-- `cleanCover L` contains no `A0` characters. -/
theorem isCleanCover_cleanCover (L : ℕ) : IsCleanCover (cleanCover L) := by
  intro c hc
  rw [cleanCover, List.mem_replicate] at hc
  rw [hc.2]
  decide

/-! ### Between-character `A0` embedding and scanning -/

/-- Auxiliary worker inserting `mult i` zero-width `A0`s after character index `i`, strictly
between consecutive cover characters (so the last cover character has no trailing insertion). -/
@[expose] def embedAtLocationsAux (mult : ℕ → ℕ) : ℕ → List PdfChar → List PdfChar
  | _, [] => []
  | _, [c] => [c]
  | i, c :: c' :: rest =>
    c :: (List.replicate (mult i) zeroWidthA0 ++ embedAtLocationsAux mult (i + 1) (c' :: rest))

/-- Insert `mult i` copies of `zeroWidthA0` at the `i`-th between-character location of `f`
(between `f[i]` and `f[i+1]`), for `0 ≤ i < f.length - 1`. -/
@[expose] def embedAtLocations (f : List PdfChar) (mult : ℕ → ℕ) : List PdfChar :=
  embedAtLocationsAux mult 0 f

private theorem a0Count_embedAtLocationsAux (mult : ℕ → ℕ) (start : ℕ) (f : List PdfChar)
    (hf : IsCleanCover f) :
    a0Count (embedAtLocationsAux mult start f) =
      ∑ j ∈ Finset.range (f.length - 1), mult (start + j) := by
  induction f generalizing start with
  | nil => simp [embedAtLocationsAux, a0Count]
  | cons c rest ih =>
    cases rest with
    | nil =>
      have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
      rw [embedAtLocationsAux, a0Count_cons_ne hc]
      simp [a0Count]
    | cons c' tail =>
      have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
      have hrest : IsCleanCover (c' :: tail) := fun x hx ↦ hf x (List.mem_cons_of_mem c hx)
      rw [embedAtLocationsAux, a0Count_cons_ne hc, a0Count_append,
        a0Count_replicate_zeroWidthA0, ih (start + 1) hrest]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_assoc, Nat.add_comm 1 j]

/-- On a clean cover PDF file `f`, `embedAtLocations f mult` inserts exactly
`∑ i ∈ Finset.range (f.length - 1), mult i` copies of `A0`. -/
theorem a0Count_embedAtLocations {f : List PdfChar} (hf : IsCleanCover f) (mult : ℕ → ℕ) :
    a0Count (embedAtLocations f mult) = ∑ i ∈ Finset.range (f.length - 1), mult i := by
  simpa [embedAtLocations] using a0Count_embedAtLocationsAux mult 0 f hf

/-- Number of `A0`s inserted at location `i` for a sorted list of distinct positions `ps`, inserting
`1` copy at each non-final position and `2` copies at the final position (end-marker). -/
@[expose] def singleAndEndMult (ps : List ℕ) (i : ℕ) : ℕ :=
  if ps.getLast? = some i then 2
  else if i ∈ ps then 1
  else 0

/-- Embed single `A0`s at all positions of `ps` except the last, and two consecutive `A0`s at the
last position of `ps` (used by Approaches 2 and 3). -/
@[expose] def embedSingleAndEnd (f : List PdfChar) (ps : List ℕ) : List PdfChar :=
  embedAtLocations f (singleAndEndMult ps)

/-- Exact count of `A0` insertions for `embedSingleAndEnd` when `ps` is nonempty, duplicate-free,
and fits within the between-character locations of the clean cover `f`. -/
theorem a0Count_embedSingleAndEnd {f : List PdfChar} (hf : IsCleanCover f) {ps : List ℕ}
    (hne : ps ≠ []) (hnodup : ps.Nodup) (hbound : ∀ p ∈ ps, p < f.length - 1) :
    a0Count (embedSingleAndEnd f ps) = ps.length + 1 := by
  rw [embedSingleAndEnd, a0Count_embedAtLocations hf]
  have hlast_mem : ps.getLast hne ∈ ps := List.getLast_mem hne
  have hlast_eq : ps.getLast? = some (ps.getLast hne) := List.getLast?_eq_some_getLast hne
  have hsplit :
      ∑ i ∈ Finset.range (f.length - 1), singleAndEndMult ps i =
        (∑ i ∈ Finset.range (f.length - 1), if i ∈ ps then 1 else 0) +
          ∑ i ∈ Finset.range (f.length - 1), if i = ps.getLast hne then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [singleAndEndMult, hlast_eq, Option.some.injEq]
    by_cases h1 : ps.getLast hne = i
    · subst h1; simp [hlast_mem]
    · have h1' : i ≠ ps.getLast hne := Ne.symm h1
      simp only [h1, h1', ↓reduceIte, Nat.add_zero]
  rw [hsplit]
  have hpart1 :
      (∑ i ∈ Finset.range (f.length - 1), if i ∈ ps then 1 else 0) = ps.length := by
    rw [← Finset.card_filter]
    have hsub : ps.toFinset = (Finset.range (f.length - 1)).filter (· ∈ ps) := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hx ↦ ⟨hbound x hx, hx⟩, fun h ↦ h.2⟩
    rw [← hsub, List.toFinset_card_of_nodup hnodup]
  have hpart2 :
      (∑ i ∈ Finset.range (f.length - 1), if i = ps.getLast hne then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.range (f.length - 1)) (ps.getLast hne)]
    simp [Finset.mem_range, hbound (ps.getLast hne) hlast_mem]
  omega

/-- Character-pair scanner recovering the sequence of between-character positions where `A0`s were
inserted, stopping upon encountering the double-`A0` marker `(A0, A0)` (Approaches 2 and 3). -/
@[expose] def scanSingleAndEndAux (idx : ℕ) : List PdfChar → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if a.code != a0Byte && b.code == a0Byte then
      idx :: scanSingleAndEndAux (idx + 1) (b :: rest)
    else if a.code != a0Byte && b.code != a0Byte then
      scanSingleAndEndAux (idx + 1) (b :: rest)
    else if a.code == a0Byte && b.code != a0Byte then
      scanSingleAndEndAux idx (b :: rest)
    else
      []

/-- Recover embedded between-character positions from a stego PDF stream up to the first `(A0, A0)`
end-marker. -/
@[expose] def scanSingleAndEndPositions (stego : List PdfChar) : List ℕ :=
  scanSingleAndEndAux 0 stego

/-- `embedAtLocationsAux` always preserves the leading character of a nonempty cover stream. -/
theorem first_of_embedAtLocationsAux (mult : ℕ → ℕ) (i : ℕ) (c : PdfChar)
    (rest : List PdfChar) :
    ∃ tail, embedAtLocationsAux mult i (c :: rest) = c :: tail := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons c' rest' => exact ⟨_, rfl⟩

private theorem no_adjacent_a0_embedAtLocationsAux (mult : ℕ → ℕ) (hmult : ∀ i, mult i ≤ 1) :
    ∀ (f : List PdfChar) (start : ℕ),
      IsCleanCover f →
      (embedAtLocationsAux mult start f).IsChain
        (fun a b ↦ ¬(a.code = a0Byte ∧ b.code = a0Byte)) := by
  intro f
  induction f with
  | nil => intro _ _; simp [embedAtLocationsAux]
  | cons c rest ih =>
    intro start hf
    cases rest with
    | nil => simp [embedAtLocationsAux]
    | cons c' tail =>
      have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
      have hc' : c'.code ≠ a0Byte := hf c' (List.mem_cons_of_mem c List.mem_cons_self)
      have hrest_clean : IsCleanCover (c' :: tail) := fun x hx ↦ hf x (List.mem_cons_of_mem c hx)
      have hrec := ih (start + 1) hrest_clean
      obtain ⟨tail', htail'⟩ := first_of_embedAtLocationsAux mult (start + 1) c' tail
      rw [embedAtLocationsAux]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hmult start) with h0 | h1
      · rw [h0, List.replicate_zero, List.nil_append, htail']
        rw [htail'] at hrec
        exact List.IsChain.cons_cons (by simp [hc]) hrec
      · rw [h1, List.replicate_one, List.cons_append, List.nil_append, htail']
        rw [htail'] at hrec
        exact List.IsChain.cons_cons (by simp [hc])
          (List.IsChain.cons_cons (by simp [hc']) hrec)

/-- When at most one `A0` is inserted at every between-character location of a clean cover `f`,
no two consecutive characters in `embedAtLocations f mult` are both `A0`. -/
theorem no_adjacent_a0_embedAtLocations {f : List PdfChar} (hf : IsCleanCover f)
    {mult : ℕ → ℕ} (hmult : ∀ i, mult i ≤ 1) :
    (embedAtLocations f mult).IsChain (fun a b ↦ ¬(a.code = a0Byte ∧ b.code = a0Byte)) :=
  no_adjacent_a0_embedAtLocationsAux mult hmult f 0 hf

private theorem filter_ge_of_pairwise_lt {ps : List ℕ} (hsort : ps.Pairwise (· < ·)) (s : ℕ) :
    (s ∈ ps → ps.filter (fun p ↦ decide (s ≤ p)) =
      s :: ps.filter (fun p ↦ decide (s + 1 ≤ p))) ∧
    (s ∉ ps → ps.filter (fun p ↦ decide (s ≤ p)) =
      ps.filter (fun p ↦ decide (s + 1 ≤ p))) := by
  constructor
  · intro hmem
    induction ps with
    | nil => simp at hmem
    | cons a tl ih =>
      rw [List.pairwise_cons] at hsort
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hgt : ∀ x ∈ tl, s + 1 ≤ x := fun x hx ↦ hsort.1 x hx
        have hge : ∀ x ∈ tl, s ≤ x := fun x hx ↦ Nat.le_of_lt (hsort.1 x hx)
        simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte,
          show ¬(s + 1 ≤ s) by omega, decide_false, Bool.false_eq_true]
        congr 1
        rw [List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hge x hx)),
          List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hgt x hx))]
      · have hlt : a < s := hsort.1 s htl
        simp only [List.filter_cons, show ¬(s ≤ a) by omega, show ¬(s + 1 ≤ a) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih hsort.2 htl
  · intro hnotmem
    apply List.filter_congr
    intro x hx
    have hne : x ≠ s := fun h ↦ hnotmem (h ▸ hx)
    simp only [decide_eq_decide]
    omega

private theorem filter_ge_last_of_pairwise_lt {ps : List ℕ} (hne : ps ≠ [])
    (hsort : ps.Pairwise (· < ·)) :
    ps.filter (fun p ↦ decide (ps.getLast hne ≤ p)) = [ps.getLast hne] := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [List.pairwise_cons] at hsort
      have htl_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
      rw [List.getLast_cons htl_ne]
      have hlast_mem : (b :: rest).getLast htl_ne ∈ b :: rest := List.getLast_mem htl_ne
      have halt : a < (b :: rest).getLast htl_ne := hsort.1 _ hlast_mem
      rw [List.filter_cons]
      have hcond : decide ((b :: rest).getLast htl_ne ≤ a) = false :=
        decide_eq_false (by omega)
      rw [hcond]
      exact ih htl_ne hsort.2

private theorem scanSingleAndEndAux_embedSingleAndEnd {ps : List ℕ} (hne : ps ≠ [])
    (hsort : ps.Pairwise (· < ·)) :
    ∀ (f : List PdfChar) (start : ℕ),
      IsCleanCover f →
      start ≤ ps.getLast hne →
      ps.getLast hne < start + (f.length - 1) →
      scanSingleAndEndAux start (embedAtLocationsAux (singleAndEndMult ps) start f) =
        ps.filter (fun p ↦ decide (start ≤ p)) := by
  intro f
  induction f with
  | nil =>
    intro start _ hle hlt
    simp at hlt
    omega
  | cons c rest ih =>
    intro start hf hle hlt
    cases rest with
    | nil =>
      simp at hlt
      omega
    | cons c' tail =>
      have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
      have hc' : c'.code ≠ a0Byte := hf c' (List.mem_cons_of_mem c List.mem_cons_self)
      have hrest_clean : IsCleanCover (c' :: tail) := fun x hx ↦ hf x (List.mem_cons_of_mem c hx)
      have hne_c : (c.code != a0Byte) = true := bne_iff_ne.mpr hc
      have hne_c' : (c'.code != a0Byte) = true := bne_iff_ne.mpr hc'
      have hbeq_c' : (c'.code == a0Byte) = false := beq_false_of_ne hc'
      obtain ⟨tail', htail'⟩ := first_of_embedAtLocationsAux (singleAndEndMult ps) (start + 1)
        c' tail
      have hlast_eq : ps.getLast? = some (ps.getLast hne) := List.getLast?_eq_some_getLast hne
      rw [embedAtLocationsAux]
      by_cases hlast : ps.getLast hne = start
      · have hmult : singleAndEndMult ps start = 2 := by
          simp [singleAndEndMult, hlast_eq, hlast]
        rw [hmult]
        simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
        have hstep1 :
            scanSingleAndEndAux start
              (c :: zeroWidthA0 :: zeroWidthA0 ::
                embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) =
              start :: scanSingleAndEndAux (start + 1)
                (zeroWidthA0 :: zeroWidthA0 ::
                  embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) := by
          simp [scanSingleAndEndAux, hne_c, zeroWidthA0]
        have hstep2 :
            scanSingleAndEndAux (start + 1)
              (zeroWidthA0 :: zeroWidthA0 ::
                embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) = [] := by
          simp [scanSingleAndEndAux, zeroWidthA0]
        rw [hstep1, hstep2, ← hlast]
        exact (filter_ge_last_of_pairwise_lt hne hsort).symm
      · have hlt_last : start + 1 ≤ ps.getLast hne := by omega
        have hlt_next : ps.getLast hne < (start + 1) + ((c' :: tail).length - 1) := by
          simp only [List.length_cons] at hlt ⊢; omega
        by_cases hmem : start ∈ ps
        · have hmult : singleAndEndMult ps start = 1 := by
            simp [singleAndEndMult, hlast_eq, hlast, hmem]
          rw [hmult]
          simp only [List.replicate_one, List.cons_append, List.nil_append]
          have hstep1 :
              scanSingleAndEndAux start
                (c :: zeroWidthA0 ::
                  embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) =
                start :: scanSingleAndEndAux (start + 1)
                  (zeroWidthA0 ::
                    embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) := by
            simp [scanSingleAndEndAux, hne_c, zeroWidthA0]
          have hstep2 :
              scanSingleAndEndAux (start + 1)
                (zeroWidthA0 ::
                  embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) =
                scanSingleAndEndAux (start + 1)
                  (embedAtLocationsAux (singleAndEndMult ps) (start + 1) (c' :: tail)) := by
            rw [htail']
            simp [scanSingleAndEndAux, zeroWidthA0, hne_c']
          rw [hstep1, hstep2, ih (start + 1) hrest_clean hlt_last hlt_next,
            (filter_ge_of_pairwise_lt hsort start).1 hmem]
        · have hmult : singleAndEndMult ps start = 0 := by
            simp [singleAndEndMult, hlast_eq, hlast, hmem]
          rw [hmult, List.replicate_zero, List.nil_append, htail']
          have hstep :
              scanSingleAndEndAux start (c :: c' :: tail') =
                scanSingleAndEndAux (start + 1) (c' :: tail') := by
            simp [scanSingleAndEndAux, hne_c, hne_c', hbeq_c']
          rw [hstep, ← htail', ih (start + 1) hrest_clean hlt_last hlt_next,
            (filter_ge_of_pairwise_lt hsort start).2 hmem]

/-- Exact recovery of strictly increasing between-character positions from `embedSingleAndEnd`. -/
theorem scanSingleAndEndPositions_embedSingleAndEnd {f : List PdfChar} (hf : IsCleanCover f)
    {ps : List ℕ} (hne : ps ≠ []) (hsort : ps.Pairwise (· < ·))
    (hbound : ∀ p ∈ ps, p < f.length - 1) :
    scanSingleAndEndPositions (embedSingleAndEnd f ps) = ps := by
  have hlast_bound : ps.getLast hne < 0 + (f.length - 1) := by
    simpa using hbound (ps.getLast hne) (List.getLast_mem hne)
  rw [scanSingleAndEndPositions, embedSingleAndEnd, embedAtLocations,
    scanSingleAndEndAux_embedSingleAndEnd hne hsort f 0 hf (Nat.zero_le _) hlast_bound]
  exact List.filter_eq_self.mpr fun p _ ↦ decide_eq_true (Nat.zero_le p)

/-- Character-pair scanner recovering the bit-vector at the first `m` between-character locations
(returning `true` iff location `i` has an `A0`, for a stream with `mult i ≤ 1`). -/
@[expose] def scanBitsAux : ℕ → List PdfChar → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [_] => []
  | m + 1, a :: b :: rest =>
    if a.code != a0Byte && b.code == a0Byte then
      true :: scanBitsAux m (b :: rest)
    else if a.code != a0Byte && b.code != a0Byte then
      false :: scanBitsAux m (b :: rest)
    else
      scanBitsAux (m + 1) (b :: rest)

/-- Recover `m` consecutive between-character presence bits from a stego PDF stream. -/
@[expose] def scanBits (m : ℕ) (stego : List PdfChar) : List Bool :=
  scanBitsAux m stego

private theorem scanBitsAux_embedAtLocationsAux (mult : ℕ → ℕ) (hmult : ∀ i, mult i ≤ 1) :
    ∀ (f : List PdfChar) (start m : ℕ),
      IsCleanCover f →
      m ≤ f.length - 1 →
      scanBitsAux m (embedAtLocationsAux mult start f) =
        (List.range m).map (fun j ↦ mult (start + j) == 1) := by
  intro f
  induction f with
  | nil =>
    intro start m _ hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [scanBitsAux]
  | cons c rest ih =>
    intro start m hf hm
    cases m with
    | zero => simp [scanBitsAux]
    | succ m =>
      cases rest with
      | nil => simp at hm
      | cons c' tail =>
        have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
        have hc' : c'.code ≠ a0Byte := hf c' (List.mem_cons_of_mem c List.mem_cons_self)
        have hrest_clean : IsCleanCover (c' :: tail) := fun x hx ↦ hf x (List.mem_cons_of_mem c hx)
        have hne_c : (c.code != a0Byte) = true := bne_iff_ne.mpr hc
        have hne_c' : (c'.code != a0Byte) = true := bne_iff_ne.mpr hc'
        have hbeq_c' : (c'.code == a0Byte) = false := beq_false_of_ne hc'
        have hm' : m ≤ (c' :: tail).length - 1 := by simp only [List.length_cons] at hm ⊢; omega
        obtain ⟨tail', htail'⟩ := first_of_embedAtLocationsAux mult (start + 1) c' tail
        rw [embedAtLocationsAux, List.range_succ_eq_map, List.map_cons, List.map_map]
        have hmap_eq :
            List.map ((fun j ↦ mult (start + j) == 1) ∘ Nat.succ) (List.range m) =
              (List.range m).map (fun j ↦ mult (start + 1 + j) == 1) := by
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply]
          rw [show start + (j + 1) = start + 1 + j by omega]
        rw [hmap_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hmult start) with h0 | h1
        · rw [h0, List.replicate_zero, List.nil_append, htail']
          have hstep : scanBitsAux (m + 1) (c :: c' :: tail') =
              false :: scanBitsAux m (c' :: tail') := by
            simp [scanBitsAux, hne_c, hne_c', hbeq_c']
          rw [hstep, ← htail', ih (start + 1) m hrest_clean hm']
          simp [h0]
        · rw [h1, List.replicate_one, List.cons_append, List.nil_append]
          have hstep1 :
              scanBitsAux (m + 1)
                (c :: zeroWidthA0 :: embedAtLocationsAux mult (start + 1) (c' :: tail)) =
                true :: scanBitsAux m
                  (zeroWidthA0 :: embedAtLocationsAux mult (start + 1) (c' :: tail)) := by
            simp [scanBitsAux, hne_c, zeroWidthA0]
          have hstep2 :
              scanBitsAux m
                (zeroWidthA0 :: embedAtLocationsAux mult (start + 1) (c' :: tail)) =
                scanBitsAux m (embedAtLocationsAux mult (start + 1) (c' :: tail)) := by
            cases m with
            | zero => simp [scanBitsAux]
            | succ m' =>
              rw [htail']
              simp [scanBitsAux, zeroWidthA0]
          rw [hstep1, hstep2, ih (start + 1) m hrest_clean hm']
          simp [h1]

/-- Exact recovery of a bit-vector embedded as `0`/`1` `A0`-multiplicities at the first
`bits.length` between-character locations of a clean cover `f`. -/
theorem scanBits_embedAtLocations {f : List PdfChar} (hf : IsCleanCover f) (bits : List Bool)
    (hbound : bits.length ≤ f.length - 1) :
    scanBits bits.length
      (embedAtLocations f (fun i ↦ if bits.getD i false then 1 else 0)) = bits := by
  have hmult : ∀ i, (if bits.getD i false then 1 else 0) ≤ 1 := fun i ↦ by split_ifs <;> omega
  rw [scanBits, embedAtLocations,
    scanBitsAux_embedAtLocationsAux _ hmult f 0 bits.length hf hbound]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cases bits[i] <;> rfl

/-- Extract the exact multiplicity of `zeroWidthA0` at each between-character location (counting
consecutive `A0` runs between non-`A0` characters), returning a list of `(location, count)` pairs
for locations with positive count. -/
@[expose] def scanPositiveRunsAux (idx curRun : ℕ) : List PdfChar → List (ℕ × ℕ)
  | [] => []
  | c :: rest =>
    if c.code == a0Byte then
      scanPositiveRunsAux idx (curRun + 1) rest
    else
      let pref := if curRun > 0 then [(idx - 1, curRun)] else []
      pref ++ scanPositiveRunsAux (idx + 1) 0 rest

/-- Recover all `(location, multiplicity)` pairs where at least one `A0` was inserted. -/
@[expose] def scanPositiveRuns (stego : List PdfChar) : List (ℕ × ℕ) :=
  scanPositiveRunsAux 0 0 stego

private theorem scanPositiveRunsAux_replicate_zeroWidthA0 (idx curRun k : ℕ) (rest : List PdfChar) :
    scanPositiveRunsAux idx curRun (List.replicate k zeroWidthA0 ++ rest) =
      scanPositiveRunsAux idx (curRun + k) rest := by
  induction k generalizing curRun with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, scanPositiveRunsAux]
    have hbeq : (zeroWidthA0.code == a0Byte) = true := rfl
    rw [hbeq]
    simp only [↓reduceIte]
    rw [ih (curRun + 1), Nat.add_assoc, Nat.add_comm 1 k]

private theorem scanPositiveRunsAux_embedAtLocationsAux (mult : ℕ → ℕ) :
    ∀ (f : List PdfChar) (start curRun : ℕ),
      IsCleanCover f →
      f ≠ [] →
      scanPositiveRunsAux start curRun (embedAtLocationsAux mult start f) =
        (if curRun > 0 then [(start - 1, curRun)] else []) ++
          ((List.range (f.length - 1)).filter (fun j ↦ decide (0 < mult (start + j)))).map
            (fun j ↦ (start + j, mult (start + j))) := by
  intro f
  induction f with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons c rest ih =>
    intro start curRun hf _
    have hc : c.code ≠ a0Byte := hf c List.mem_cons_self
    have hbeq_c : (c.code == a0Byte) = false := beq_false_of_ne hc
    cases rest with
    | nil =>
      simp [embedAtLocationsAux, scanPositiveRunsAux, hbeq_c]
    | cons c' tail =>
      have hrest_clean : IsCleanCover (c' :: tail) := fun x hx ↦ hf x (List.mem_cons_of_mem c hx)
      rw [embedAtLocationsAux, scanPositiveRunsAux]
      simp only [hbeq_c, Bool.false_eq_true, ↓reduceIte]
      rw [scanPositiveRunsAux_replicate_zeroWidthA0, Nat.zero_add,
        ih (start + 1) (mult start) hrest_clean (List.cons_ne_nil c' tail)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.filter_cons]
      have hfilter_map :
          (List.filter (fun j ↦ decide (0 < mult (start + j)))
              (List.map Nat.succ (List.range tail.length))).map
              (fun j ↦ (start + j, mult (start + j))) =
            (List.filter (fun j ↦ decide (0 < mult (start + 1 + j)))
              (List.range tail.length)).map
              (fun j ↦ (start + 1 + j, mult (start + 1 + j))) := by
        rw [List.filter_map, List.map_map]
        have hcomp :
            ((fun j ↦ decide (0 < mult (start + j))) ∘ Nat.succ) =
              (fun j ↦ decide (0 < mult (start + 1 + j))) := by
          funext j
          simp only [Function.comp_apply]
          have : start + (j + 1) = start + 1 + j := by omega
          rw [this]
        rw [hcomp]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply]
        have : start + (j + 1) = start + 1 + j := by omega
        rw [this]
      by_cases hpos : 0 < mult start
      · simp only [Nat.add_zero, hpos, decide_true, ↓reduceIte, List.map_cons,
          List.singleton_append, gt_iff_lt]
        rw [← hfilter_map]
      · simp only [Nat.add_zero, hpos, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, gt_iff_lt]
        rw [← hfilter_map]

/-- Exact recovery of all positive-multiplicity `(location, count)` pairs from
`embedAtLocations`. -/
theorem scanPositiveRuns_embedAtLocations {f : List PdfChar} (hf : IsCleanCover f) (hne : f ≠ [])
    (mult : ℕ → ℕ) :
    scanPositiveRuns (embedAtLocations f mult) =
      ((List.range (f.length - 1)).filter (fun i ↦ decide (0 < mult i))).map
        (fun i ↦ (i, mult i)) := by
  simpa [scanPositiveRuns, embedAtLocations] using
    scanPositiveRunsAux_embedAtLocationsAux mult f 0 0 hf hne

/-! ### Bit-string arithmetic and block helpers -/

/-- Ceiling division `⌈a / b⌉` on natural numbers (`0` when `a = 0` or `b = 0`). -/
@[expose] def ceilDiv (a b : ℕ) : ℕ :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Ceiling of `k / 2`, written `⌈k / 2⌉` in Approaches 1 and 3. -/
@[expose] def halfCeil (k : ℕ) : ℕ :=
  (k + 1) / 2

/-- For every `k : ℕ`, `k ≤ 2 * halfCeil k`. -/
theorem le_two_mul_halfCeil (k : ℕ) : k ≤ 2 * halfCeil k := by
  simp only [halfCeil]; omega

/-- For even `k`, `2 * halfCeil k = k`. -/
theorem two_mul_halfCeil_of_even {k : ℕ} (hk : Even k) : 2 * halfCeil k = k := by
  rcases hk with ⟨m, rfl⟩
  simp only [halfCeil]; omega

/-- For odd `k`, `2 * halfCeil k = k + 1`. -/
theorem two_mul_halfCeil_of_odd {k : ℕ} (hk : Odd k) : 2 * halfCeil k = k + 1 := by
  rcases hk with ⟨m, rfl⟩
  simp only [halfCeil]; omega

/-- `halfCeil k ≥ 1` whenever `1 ≤ k`. -/
theorem one_le_halfCeil {k : ℕ} (hk : 1 ≤ k) : 1 ≤ halfCeil k := by
  simp only [halfCeil]; omega

/-- `halfCeil k ≤ k` for every `k : ℕ`. -/
theorem halfCeil_le (k : ℕ) : halfCeil k ≤ k := by
  simp only [halfCeil]; omega

/-- For `0 < b`, if `q * b < a ≤ (q + 1) * b`, then `ceilDiv a b = q + 1`. -/
theorem ceilDiv_eq_succ_of_bounds {a b q : ℕ} (hb : 0 < b) (hlo : q * b < a)
    (hhi : a ≤ (q + 1) * b) : ceilDiv a b = q + 1 := by
  simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte]
  have h1 : (q + 1) * b ≤ a + b - 1 := by
    have : (q + 1) * b = q * b + b := by ring
    omega
  have h2 : a + b - 1 < (q + 2) * b := by
    have : (q + 2) * b = (q + 1) * b + b := by ring
    omega
  exact Nat.le_antisymm
    (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)))
    ((Nat.le_div_iff_mul_le hb).mpr h1)

/-- For positive `a` and `b`, `ceilDiv a b ≥ 1`. -/
theorem one_le_ceilDiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ ceilDiv a b := by
  simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte]
  exact Nat.div_pos (by omega) hb

/-- For `0 < a ≤ b`, `ceilDiv a b = 1`. -/
theorem ceilDiv_eq_one_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : ceilDiv a b = 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte]
  have h1 : b ≤ a + b - 1 := by omega
  have h2 : a + b - 1 < 2 * b := by omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
    (Nat.div_pos h1 hb)

/-- For `b ∣ a` with `0 < b`, `ceilDiv a b = a / b`. -/
theorem ceilDiv_eq_div_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : b ∣ a) : ceilDiv a b = a / b := by
  rcases hdvd with ⟨q, rfl⟩
  simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte]
  cases q with
  | zero => simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  | succ q =>
    have h1 : b * (q + 1) + b - 1 = b * (q + 1) + (b - 1) := by omega
    rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero,
      Nat.mul_div_cancel_left _ hb]

/-- `ceilDiv a b` equals the real ceiling `⌈(a : ℝ) / b⌉₊` for `0 < b`. -/
theorem ceilDiv_eq_natCeil (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ceilDiv a b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  symm
  cases a with
  | zero =>
    simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte, Nat.zero_add, Nat.cast_zero, zero_div,
      Nat.ceil_zero]
    exact (Nat.div_eq_of_lt (by omega : b - 1 < b)).symm
  | succ a =>
    have hpos : 0 < (a + 1 + b - 1) / b := Nat.div_pos (by omega) hb
    rw [ceilDiv, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hb)),
      Nat.ceil_eq_iff (Nat.ne_of_gt hpos)]
    rw [Nat.cast_sub hpos, Nat.cast_one, div_le_iff₀ hbR, lt_div_iff₀ hbR]
    set q := (a + 1 + b - 1) / b
    set r := (a + 1 + b - 1) % b
    have hmod : b * q + r = a + 1 + b - 1 := Nat.div_add_mod (a + 1 + b - 1) b
    have hmod_lt : r < b := Nat.mod_lt (a + 1 + b - 1) hb
    have hlo : (q - 1) * b < a + 1 := by
      have : (q - 1) * b + b = b * q := by
        calc
          (q - 1) * b + b = (q - 1 + 1) * b := by ring
          _ = q * b := by rw [Nat.sub_add_cancel hpos]
          _ = b * q := mul_comm q b
      omega
    have hhi : a + 1 ≤ q * b := by
      have : q * b = b * q := mul_comm q b
      omega
    constructor
    · have hloR : (((q - 1) * b : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlo
      rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hloR
      exact hloR
    · have hhiR : ((a + 1 : ℕ) : ℝ) ≤ ((q * b : ℕ) : ℝ) := Nat.cast_le.mpr hhi
      rw [Nat.cast_mul] at hhiR
      exact hhiR

/-- `a ≤ ceilDiv a b * b` whenever `0 < b`. -/
theorem le_ceilDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  simp only [ceilDiv, Nat.ne_of_gt hb, ↓reduceIte]
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hmod_lt := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm]
  omega

/-- Number of `true` bits (Hamming weight) in a bit string. -/
@[expose] def popcount (w : List Bool) : ℕ :=
  w.count true

/-- `popcount` of the empty bit string is zero. -/
@[simp] theorem popcount_nil : popcount [] = 0 := rfl

/-- `popcount` is additive under list concatenation. -/
@[simp] theorem popcount_append (u v : List Bool) :
    popcount (u ++ v) = popcount u + popcount v := by
  simp [popcount, List.count_append]

/-- `popcount` of all-`false` bits is zero. -/
@[simp] theorem popcount_replicate_false (n : ℕ) :
    popcount (List.replicate n false) = 0 := by
  rw [popcount, List.count_replicate]
  simp

/-- `popcount` of a word never exceeds its length. -/
theorem popcount_le_length (w : List Bool) : popcount w ≤ w.length :=
  List.count_le_length

/-- `popcount` of `binaryWord w a` equals `a.bits.count true`, independent of padding width `w`. -/
theorem popcount_binaryWord (w a : ℕ) : popcount (binaryWord w a) = a.bits.count true := by
  rw [popcount, binaryWord, List.count_append, List.count_replicate, List.count_reverse]
  simp

/-- For `a < 2 ^ m`, the binary word of `a` has at most `m` ones. -/
theorem popcount_binaryWord_le_of_lt {w m a : ℕ} (ha : a < 2 ^ m) :
    popcount (binaryWord w a) ≤ m := by
  rw [popcount_binaryWord]
  calc
    a.bits.count true ≤ a.bits.length := List.count_le_length
    _ = a.size := Nat.size_eq_bits_len a
    _ ≤ m := Nat.size_le.mpr ha

/-- For `a = 2 ^ m`, the binary word of `a` has popcount `1`. -/
theorem popcount_binaryWord_two_pow (w m : ℕ) : popcount (binaryWord w (2 ^ m)) = 1 := by
  rw [popcount_binaryWord]
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = Nat.bit false (2 ^ m) := by
      rw [Nat.bit_val]; simp [pow_succ]; ring
    have hbits : (2 ^ (m + 1)).bits = false :: (2 ^ m).bits := by
      rw [hpow]
      exact Nat.bits_append_bit (2 ^ m) false (fun h ↦ by simp at h)
    rw [hbits, List.count_cons]
    simpa using ih

/-- For `a ≤ 2 ^ m` with `1 ≤ m`, `popcount (binaryWord w a) ≤ m`. -/
theorem popcount_binaryWord_le_of_le {w m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ 2 ^ m) :
    popcount (binaryWord w a) ≤ m := by
  rcases ha.lt_or_eq with hlt | rfl
  · exact popcount_binaryWord_le_of_lt hlt
  · rw [popcount_binaryWord_two_pow]; exact hm

/-- For `m : ℕ`, `2 ^ m - 1` has `m` ones in binary (`popcount = m`). -/
theorem popcount_binaryWord_two_pow_sub_one (w m : ℕ) :
    popcount (binaryWord w (2 ^ m - 1)) = m := by
  have hval : binaryValue (List.replicate m true) = 2 ^ m - 1 := by
    have h := binaryValue_replicate_true m
    omega
  have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  have heq : binaryWord m (2 ^ m - 1) = List.replicate m true := by
    apply binaryValue_injective_of_length_eq
    · rw [length_binaryWord hlt, List.length_replicate]
    · rw [binaryValue_binaryWord, hval]
  rw [popcount_binaryWord, ← popcount_binaryWord m (2 ^ m - 1), heq]
  simp [popcount]

/-- Split a secret bit-string `s` into `n` blocks of width `k`, padding with trailing `false` bits
if `s.length < n * k` (using `Cslib.BitString.listRows`). -/
@[expose] def splitBlocks (n k : ℕ) (s : List Bool) : List (List Bool) :=
  listRows n k s

/-- `splitBlocks n k s` produces exactly `n` blocks. -/
@[simp] theorem length_splitBlocks (n k : ℕ) (s : List Bool) :
    (splitBlocks n k s).length = n := by
  simp [splitBlocks]

/-- Every block in `splitBlocks n k s` has length `k`. -/
theorem length_of_mem_splitBlocks {n k : ℕ} {s blk : List Bool} (h : blk ∈ splitBlocks n k s) :
    blk.length = k :=
  length_of_mem_listRows h

/-- For `i < n`, the `i`-th block of `splitBlocks n k s` (accessed via `getD`) has length `k`. -/
theorem length_getD_splitBlocks {n k i : ℕ} {s : List Bool} (hi : i < n) :
    ((splitBlocks n k s).getD i []).length = k := by
  have hi' : i < (splitBlocks n k s).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact length_of_mem_splitBlocks (List.getElem_mem hi')

/-- Splitting the flattening of `blks` (each of length `k`) recovers `blks`. -/
theorem splitBlocks_flatten {k : ℕ} (blks : List (List Bool)) (h : ∀ w ∈ blks, w.length = k) :
    splitBlocks blks.length k blks.flatten = blks :=
  listRows_flatten blks h

/-- Merge blocks back into a single bit-string via list flattening. -/
@[expose] def mergeBlocks (blocks : List (List Bool)) : List Bool :=
  blocks.flatten

/-- When `s.length = n * k`, splitting into `n` blocks of width `k` and merging recovers `s`. -/
theorem mergeBlocks_splitBlocks {n k : ℕ} {s : List Bool} (hs : s.length = n * k) :
    mergeBlocks (splitBlocks n k s) = s := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hs
    subst hs
    simp [mergeBlocks, splitBlocks, listRows]
  | succ n ih =>
    have hsplit : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
    have htake : (s.take k).length = k := by
      rw [List.length_take, Nat.min_eq_left]
      have : k ≤ (n + 1) * k := by nlinarith
      omega
    have hdrop : (s.drop k).length = n * k := by
      rw [List.length_drop, hs]
      have : (n + 1) * k = n * k + k := by ring
      omega
    calc
      mergeBlocks (splitBlocks (n + 1) k s)
          = mergeBlocks (splitBlocks (n + 1) k (s.take k ++ s.drop k)) := by rw [← hsplit]
      _ = s.take k ++ mergeBlocks (splitBlocks n k (s.drop k)) := by
            rw [splitBlocks, listRows_succ_append n k htake, mergeBlocks, List.flatten_cons]
            rfl
      _ = s.take k ++ s.drop k := by rw [ih hdrop]
      _ = s := hsplit.symm

/-- When `s.length ≤ n * k`, splitting into `n` blocks of width `k`, merging, and taking
`s.length` bits recovers `s`. -/
theorem take_mergeBlocks_splitBlocks {n k : ℕ} {s : List Bool} (hs : s.length ≤ n * k) :
    (mergeBlocks (splitBlocks n k s)).take s.length = s := by
  let pad := s ++ List.replicate (n * k - s.length) false
  have hpad_len : pad.length = n * k := by
    simp only [pad, List.length_append, List.length_replicate]
    omega
  have hrows : splitBlocks n k s = splitBlocks n k pad := by
    simp only [splitBlocks, listRows]
    apply List.map_congr_left
    intro row hrow
    have hrow_lt : row < n := List.mem_range.mp hrow
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [length_listRow] at hi
    rw [getElem_listRow hi, getElem_listRow hi]
    simp only [pad, List.getD_eq_getElem?_getD]
    by_cases hlt : row * k + i < s.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by omega : s.length ≤ row * k + i),
        List.getElem?_append_right (by omega : s.length ≤ row * k + i)]
      have hidx : row * k + i - s.length < n * k - s.length := by
        have : row * k + i < n * k := by
          have : (row + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
          linarith
        omega
      rw [List.getElem?_replicate]
      simp [hidx]
  rw [hrows, mergeBlocks_splitBlocks hpad_len]
  simp [pad]

/-- Exact decimal value formula matching the paper's `∑_{j=1}^k b[k - j + 1] * 2^(j - 1)`:
`binaryValue` of a bit list of length `k` equals `∑ i : Fin k, (w[i].toNat) * 2^(k - 1 - i)`. -/
theorem binaryValue_eq_sum (w : List Bool) :
    binaryValue w = ∑ i : Fin w.length, w[i].toNat * 2 ^ (w.length - 1 - i.val) := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w b ih =>
    rw [binaryValue_snoc, ih]
    symm
    have hlen : (w ++ [b]).length = w.length + 1 := by simp
    let e : Fin (w.length + 1) ≃ Fin (w ++ [b]).length := finCongr hlen.symm
    rw [← Equiv.sum_comp e]
    rw [Fin.sum_univ_castSucc]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last,
      List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mul_one]
    have hlast : (w ++ [b])[Fin.cast hlen.symm (Fin.last w.length)] = b := by
      change (w ++ [b])[w.length] = b
      simp
    rw [hlast, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < w.length := i.isLt
    have hget : (w ++ [b])[Fin.cast hlen.symm i.castSucc] = w[i] := by
      change (w ++ [b])[i.val] = w[i.val]
      exact List.getElem_append_left hi
    rw [hget]
    have hexp : w.length - i.val = (w.length - 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring

end Papers.arxiv_1506_01256
