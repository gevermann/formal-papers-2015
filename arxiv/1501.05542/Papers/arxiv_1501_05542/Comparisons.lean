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

public import Papers.arxiv_1501_05542.LongRunByte

/-!
# Comparison RLE Schemes (Tsukiyama and PackBits) and Asymptotic Overhead Separation

This module formalizes Appendix A.2 of Meo Mespotine, *Mespotine-RLE-basic v0.9 - An
overhead-reduced and improved Run-Length-Encoding Method* (`arXiv:1501.05542`, `paper.md:390-474`),
analyzing Tsukiyama's escape-code RLE and the PackBits algorithm and establishing Mespotine-RLE's
constant worst-case overhead separation against Standard RLE, Tsukiyama, and PackBits.

## Main definitions

- `Papers.arxiv_1501_05542.tsukiyamaEncode` / `tsukiyamaDecode`: untagged escape-code RLE where
  singletons encode as `[c]` and runs of length `n ≥ 2` encode as `[c, c, n - 2]` (`paper.md:394`).
- `Papers.arxiv_1501_05542.packBitsEncode` / `packBitsDecode`: signed-header PackBits RLE with
  `-127..-1` repeat packets, `0..127` literal packets (up to 128 literals), and `-128` NOP
  (`paper.md:399-405`).

## Main results

- `Papers.arxiv_1501_05542.tsukiyamaDecode_tsukiyamaEncode`: Tsukiyama RLE is lossless.
- `Papers.arxiv_1501_05542.length_tsukiyamaEncode_le`: `2 * (tsukiyamaEncode enc s).length ≤
  3 * s.length`, with exact equality `6 * k` on `4 * k`-character pair words (`paper.md:396, 464`).
- `Papers.arxiv_1501_05542.packBitsDecode_packBitsEncode`: PackBits is lossless.
- `Papers.arxiv_1501_05542.packBits_incompressible_lower_bound`: EVERY valid PackBits encoding of
  an adjacent-distinct string `s` satisfies `128 * stream.length ≥ 129 * s.length`, hence overhead
  at least `⌈s.length / 128⌉` (`paper.md:468-470`).
- `Papers.arxiv_1501_05542.mespotine_beats_standard_and_packBits_worst_case`: for every
  `n ≥ 4097`, there exists an `n`-byte string on which Mespotine-RLE's complete file size
  (`n + 32`) is strictly smaller than Standard RLE (`2 * n`) and EVERY valid PackBits encoding
  (`≥ n + 33`) (`paper.md:474`).
-/

public section

namespace Papers.arxiv_1501_05542

section TsukiyamaCore

variable {α : Type*}

/-- Encode a single run `(c, n)` under Tsukiyama's escape-code RLE (`paper.md:394-398`):
- length `1` → `[enc c]`;
- length `n ≥ 2` → `[enc c, enc c, n - 2]`. -/
@[expose] def tsukiyamaEncodeRun (enc : α → ℕ) (c : α) : ℕ → List ℕ
  | 0 => []
  | 1 => [enc c]
  | n + 2 => [enc c, enc c, n]

/-- Encode a canonical run list under Tsukiyama's escape-code RLE into an untagged `List ℕ`. -/
@[expose] def tsukiyamaEncodeRuns (enc : α → ℕ) : List (α × ℕ) → List ℕ
  | [] => []
  | (c, n) :: rs => tsukiyamaEncodeRun enc c n ++ tsukiyamaEncodeRuns enc rs

/-- Decode an untagged `List ℕ` Tsukiyama stream (`paper.md:394-398`): two equal consecutive
symbols `x, x` followed by `k` decode to `k + 2` copies of `x`; otherwise `x` decodes to a single
character. -/
@[expose] def tsukiyamaDecode (dec : ℕ → Option α) : List ℕ → Option (List α)
  | [] => some []
  | [x] =>
    match dec x with
    | none => none
    | some c => some [c]
  | x :: y :: rest =>
    if x = y then
      match rest with
      | [] => none
      | k :: tail =>
        match dec x, tsukiyamaDecode dec tail with
        | some c, some out => some (List.replicate (k + 2) c ++ out)
        | _, _ => none
    else
      match dec x, tsukiyamaDecode dec (y :: rest) with
      | some c, some out => some (c :: out)
      | _, _ => none

@[simp]
theorem tsukiyamaEncodeRuns_nil (enc : α → ℕ) : tsukiyamaEncodeRuns enc [] = [] := rfl

@[simp]
theorem tsukiyamaEncodeRuns_cons (enc : α → ℕ) (c : α) (n : ℕ) (rs : List (α × ℕ)) :
    tsukiyamaEncodeRuns enc ((c, n) :: rs) =
      tsukiyamaEncodeRun enc c n ++ tsukiyamaEncodeRuns enc rs := rfl

private theorem head_tsukiyamaEncodeRuns {enc : α → ℕ} {c : α} {n : ℕ} {rs : List (α × ℕ)}
    (hn : 1 ≤ n) :
    ∃ tail, tsukiyamaEncodeRuns enc ((c, n) :: rs) = enc c :: tail := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact ⟨tsukiyamaEncodeRuns enc rs, rfl⟩
    | succ k => exact ⟨enc c :: k :: tsukiyamaEncodeRuns enc rs, rfl⟩

private theorem tsukiyamaDecode_encodeRuns {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) {rs : List (α × ℕ)} (hrs : IsCanonicalRuns rs) :
    tsukiyamaDecode dec (tsukiyamaEncodeRuns enc rs) = some (expandRuns rs) := by
  have hinj : Function.Injective enc := by
    intro a b h
    have h' := congrArg dec h
    rw [hdec, hdec] at h'
    exact Option.some.inj h'
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    have hn : 1 ≤ n := (isCanonicalRuns_iff.mp hrs).1 (c, n) (by simp)
    have htail : IsCanonicalRuns rs := by
      refine isCanonicalRuns_iff.mpr ⟨fun q hq ↦ (isCanonicalRuns_iff.mp hrs).1 q (by simp [hq]),
        ?_⟩
      have hc := (isCanonicalRuns_iff.mp hrs).2
      simp only [List.map_cons] at hc
      exact hc.tail
    have hih := ih htail
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [tsukiyamaEncodeRuns_cons, tsukiyamaEncodeRun, List.singleton_append,
          expandRuns_cons]
        cases rs with
        | nil =>
          simp [tsukiyamaDecode, hdec]
        | cons q rs' =>
          rcases q with ⟨d, l⟩
          have hl : 1 ≤ l := (isCanonicalRuns_iff.mp htail).1 (d, l) (by simp)
          have hcd : c ≠ d := by
            have hc := (isCanonicalRuns_iff.mp hrs).2
            simp only [List.map_cons, List.isChain_cons_cons] at hc
            exact hc.1
          have hne : enc c ≠ enc d := fun heq ↦ hcd (hinj heq)
          rcases head_tsukiyamaEncodeRuns (enc := enc) (rs := rs') hl with ⟨tl, htl⟩
          rw [htl] at hih ⊢
          rw [tsukiyamaDecode.eq_def]
          simp only [hne, ↓reduceIte, hdec, hih]
          rfl
      | succ k =>
        simp only [tsukiyamaEncodeRuns_cons, tsukiyamaEncodeRun, List.cons_append,
          List.nil_append, expandRuns_cons]
        dsimp only [tsukiyamaDecode]
        simp only [↓reduceIte, hdec, hih]

/-- Per-run encoded length under Tsukiyama RLE (`paper.md:396, 464`): `1` for length `1`, and `3`
for every length `n ≥ 2`. -/
theorem length_tsukiyamaEncodeRun (enc : α → ℕ) (c : α) {n : ℕ} (hn : 1 ≤ n) :
    (tsukiyamaEncodeRun enc c n).length = if n = 1 then 1 else 3 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

end TsukiyamaCore

section Tsukiyama

variable {α : Type*} [DecidableEq α]

/-- Tsukiyama escape-code RLE encoder (`paper.md:394-398`). -/
@[expose] def tsukiyamaEncode (enc : α → ℕ) (s : List α) : List ℕ :=
  tsukiyamaEncodeRuns enc (runs s)

/-- Tsukiyama escape-code RLE is lossless (`paper.md:394`). -/
theorem tsukiyamaDecode_tsukiyamaEncode {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (s : List α) :
    tsukiyamaDecode dec (tsukiyamaEncode enc s) = some s := by
  unfold tsukiyamaEncode
  rw [tsukiyamaDecode_encodeRuns hdec (isCanonicalRuns_runs s), expandRuns_runs]

/-- Exact encoded length of Tsukiyama RLE over maximal runs. -/
theorem length_tsukiyamaEncode (enc : α → ℕ) (s : List α) :
    (tsukiyamaEncode enc s).length = ((runs s).map fun p ↦ if p.2 = 1 then 1 else 3).sum := by
  unfold tsukiyamaEncode
  have hpos := fun p hp ↦ one_le_of_mem_runs (s := s) (p := p) hp
  generalize runs s = rs at hpos
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [tsukiyamaEncodeRuns_cons, List.length_append, List.map_cons, List.sum_cons,
      length_tsukiyamaEncodeRun enc c (hpos (c, n) (by simp)),
      ih (fun q hq ↦ hpos q (by simp [hq]))]

/-- Worst-case `3/2` expansion bound for Tsukiyama RLE (`paper.md:396, 464`):
`2 * (tsukiyamaEncode enc s).length ≤ 3 * s.length` for every input `s`. -/
theorem two_mul_length_tsukiyamaEncode_le (enc : α → ℕ) (s : List α) :
    2 * (tsukiyamaEncode enc s).length ≤ 3 * s.length := by
  rw [length_tsukiyamaEncode, ← sum_runs_snd_eq_length s]
  have hpos := fun p hp ↦ one_le_of_mem_runs (s := s) (p := p) hp
  generalize runs s = rs at hpos
  induction rs with
  | nil => simp
  | cons p rs ih =>
    have hp : 1 ≤ p.2 := hpos p (by simp)
    have htail := ih (fun q hq ↦ hpos q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    by_cases h1 : p.2 = 1
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega

/-- Sharpness of Tsukiyama's `3/2` worst-case expansion: alternating pairs `(a, a, b, b)^k` of
length `4 * k` expand to `6 * k` symbols (`+2 * k = +50%` unbounded linear overhead). -/
theorem length_tsukiyamaEncode_pairs (enc : α → ℕ) {a b : α} (hab : a ≠ b) (k : ℕ) :
    let s := (List.replicate k [a, a, b, b]).flatten
    s.length = 4 * k ∧ (tsukiyamaEncode enc s).length = 6 * k := by
  have hexp : ∀ m : ℕ, expandRuns ((List.replicate m [(a, 2), (b, 2)]).flatten) =
      (List.replicate m [a, a, b, b]).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, expandRuns_append, ih, List.replicate_succ,
        List.flatten_cons]
      rfl
  have hlen : ∀ m : ℕ, ((List.replicate m [a, a, b, b]).flatten).length = 4 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  have hsum : ∀ m : ℕ,
      (((List.replicate m [(a, 2), (b, 2)]).flatten).map fun p ↦ if p.2 = 1 then 1 else 3).sum =
        6 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h21, ↓reduceIte]
      omega
  have hcan : IsCanonicalRuns ((List.replicate k [(a, 2), (b, 2)]).flatten) := by
    refine isCanonicalRuns_iff.mpr ⟨?_, ?_⟩
    · intro p hp
      rw [List.mem_flatten] at hp
      rcases hp with ⟨l, hl, hpl⟩
      rw [List.mem_replicate] at hl
      rcases hl with ⟨_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> omega
    · induction k with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp [hab]
        | succ m' =>
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
            List.map_cons, List.isChain_cons_cons] at ih ⊢
          exact ⟨hab, Ne.symm hab, ih⟩
  have hruns : runs ((List.replicate k [a, a, b, b]).flatten) =
      (List.replicate k [(a, 2), (b, 2)]).flatten := by
    rw [← hexp k]
    exact runs_expandRuns hcan
  refine ⟨hlen k, ?_⟩
  rw [length_tsukiyamaEncode, hruns, hsum k]

end Tsukiyama

section PackBitsCore

variable {α : Type*}

/-- PackBits decoder on an untagged signed-byte `List ℤ` stream (`paper.md:399-405`):
- `-128`: no-op;
- `-127 ≤ h ≤ -1`: repeat the next symbol `|h|` times;
- `0 ≤ h ≤ 127`: copy the next `h + 1` literal symbols (up to `128`). -/
@[expose] def packBitsDecode (dec : ℤ → Option α) : List ℤ → Option (List α)
  | [] => some []
  | h :: rest =>
    if h = -128 then
      packBitsDecode dec rest
    else if -127 ≤ h ∧ h ≤ -1 then
      match rest with
      | [] => none
      | code :: tail =>
        match dec code, packBitsDecode dec tail with
        | some c, some out => some (List.replicate h.natAbs c ++ out)
        | _, _ => none
    else if 0 ≤ h ∧ h ≤ 127 then
      let len := h.toNat + 1
      if hlen : len ≤ rest.length then
        have hterm : (rest.drop len).length < (h :: rest).length := by
          rw [List.length_drop, List.length_cons]
          omega
        match (rest.take len).mapM dec, packBitsDecode dec (rest.drop len) with
        | some lits, some out => some (lits ++ out)
        | _, _ => none
      else
        none
    else
      none
termination_by l => l.length

/-- Encode a single repeat run `(c, n)` (`n ≥ 2`) in PackBits format, splitting at max run `127`
(`paper.md:400, 468`). -/
@[expose] def packBitsEncodeRepeat (enc : α → ℤ) (c : α) : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    if n + 1 ≤ 127 then
      [-((n + 1 : ℕ) : ℤ), enc c]
    else
      [-127, enc c] ++ packBitsEncodeRepeat enc c (n + 1 - 127)
termination_by n => n
decreasing_by omega

/-- Encode a literal block `lits : List α` in PackBits format, splitting into chunks of at most
`128` literals (`0..127` header bytes, `paper.md:401, 468-470`). -/
@[expose] def packBitsEncodeLiterals (enc : α → ℤ) : List α → List ℤ
  | [] => []
  | x :: xs =>
    let blk := (x :: xs).take 128
    let rem := (x :: xs).drop 128
    ((blk.length - 1 : ℕ) : ℤ) :: blk.map enc ++ packBitsEncodeLiterals enc rem
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Auxiliary PackBits encoder accumulating pending singleton runs into literal blocks and flushing
before every run of length `≥ 2` (`paper.md:405, 412-458`). -/
@[expose] def packBitsEncodeRunsAux (enc : α → ℤ) (acc : List α) : List (α × ℕ) → List ℤ
  | [] => packBitsEncodeLiterals enc acc
  | (c, n) :: rs =>
    if n = 1 then
      packBitsEncodeRunsAux enc (acc ++ [c]) rs
    else
      packBitsEncodeLiterals enc acc ++ packBitsEncodeRepeat enc c n ++
        packBitsEncodeRunsAux enc [] rs

/-- Concrete greedy PackBits encoder matching the encodings in Appendix A.2 (`paper.md:405-458`). -/
@[expose] def packBitsEncode [DecidableEq α] (enc : α → ℤ) (s : List α) : List ℤ :=
  packBitsEncodeRunsAux enc [] (runs s)

/-- Structurally recursive PackBits encoder for short inputs (at most `128` runs, each of length
`≤ 127`), agreeing identically with `packBitsEncode`. -/
@[expose] def packBitsEncodeSimpleAux (enc : α → ℤ) (acc : List α) :
    List (α × ℕ) → List ℤ
  | [] => if acc = [] then [] else ((acc.length - 1 : ℕ) : ℤ) :: acc.map enc
  | (c, n) :: rs =>
    if n = 1 then
      packBitsEncodeSimpleAux enc (acc ++ [c]) rs
    else
      (if acc = [] then [] else ((acc.length - 1 : ℕ) : ℤ) :: acc.map enc) ++
        [-((n : ℕ) : ℤ), enc c] ++ packBitsEncodeSimpleAux enc [] rs

/-- Empty PackBits stream decodes to `some []`. -/
@[simp]
theorem packBitsDecode_nil (dec : ℤ → Option α) : packBitsDecode dec [] = some [] := by
  rw [packBitsDecode.eq_def]

/-- Decoding step for a single PackBits repeat packet `-n, enc c` (`1 ≤ n ≤ 127`). -/
theorem packBitsDecode_repeat_step {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 127)
    (c : α) (rest : List ℤ) :
    packBitsDecode dec (-((n : ℕ) : ℤ) :: enc c :: rest) =
      match packBitsDecode dec rest with
      | none => none
      | some out => some (List.replicate n c ++ out) := by
  rw [packBitsDecode.eq_def]
  have hne : (-((n : ℕ) : ℤ)) ≠ -128 := by omega
  have hrange : -127 ≤ -((n : ℕ) : ℤ) ∧ -((n : ℕ) : ℤ) ≤ -1 := by omega
  have habs : (-((n : ℕ) : ℤ)).natAbs = n := by omega
  simp only [hne, ↓reduceIte, hrange, and_self, hdec, habs]
  cases packBitsDecode dec rest <;> rfl

private theorem packBitsEncodeRepeat_le (enc : α → ℤ) (c : α) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n ≤ 127) :
    packBitsEncodeRepeat enc c n = [-((n : ℕ) : ℤ), enc c] := by
  cases n with
  | zero => omega
  | succ m =>
    rw [packBitsEncodeRepeat]
    simp only [h2, ↓reduceIte]

private theorem packBitsEncodeLiterals_nil (enc : α → ℤ) :
    packBitsEncodeLiterals enc [] = [] := by
  rw [packBitsEncodeLiterals]

private theorem packBitsEncodeLiterals_short (enc : α → ℤ) {l : List α}
    (h1 : 1 ≤ l.length) (h2 : l.length ≤ 128) :
    packBitsEncodeLiterals enc l = ((l.length - 1 : ℕ) : ℤ) :: l.map enc := by
  cases l with
  | nil => simp at h1
  | cons x xs =>
    rw [packBitsEncodeLiterals]
    have htake : (x :: xs).take 128 = x :: xs := List.take_of_length_le h2
    have hdrop : (x :: xs).drop 128 = [] := List.drop_eq_nil_of_le h2
    simp only [htake, hdrop, packBitsEncodeLiterals_nil, List.append_nil]

private theorem packBitsEncodeRunsAux_eq_simple (enc : α → ℤ) (acc : List α)
    (rs : List (α × ℕ)) (hacc : acc.length + rs.length ≤ 128)
    (hpos : ∀ p ∈ rs, 1 ≤ p.2 ∧ p.2 ≤ 127) :
    packBitsEncodeRunsAux enc acc rs = packBitsEncodeSimpleAux enc acc rs := by
  induction rs generalizing acc with
  | nil =>
    simp only [packBitsEncodeRunsAux, packBitsEncodeSimpleAux]
    cases acc with
    | nil => simp [packBitsEncodeLiterals_nil]
    | cons x xs =>
      simp only [List.cons_ne_nil, ↓reduceIte]
      exact packBitsEncodeLiterals_short enc (by simp) (by simp at hacc ⊢; omega)
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [packBitsEncodeRunsAux, packBitsEncodeSimpleAux]
    have htail : ∀ q ∈ rs, 1 ≤ q.2 ∧ q.2 ≤ 127 := fun q hq ↦ hpos q (by simp [hq])
    by_cases h1 : n = 1
    · simp only [h1, ↓reduceIte]
      exact ih (acc ++ [c]) (by simp at hacc ⊢; omega) htail
    · simp only [h1, ↓reduceIte]
      have hn : 1 ≤ n ∧ n ≤ 127 := hpos (c, n) (by simp)
      have hlit : packBitsEncodeLiterals enc acc =
          if acc = [] then [] else ((acc.length - 1 : ℕ) : ℤ) :: acc.map enc := by
        cases acc with
        | nil => simp [packBitsEncodeLiterals_nil]
        | cons x xs =>
          simp only [List.cons_ne_nil, ↓reduceIte]
          exact packBitsEncodeLiterals_short enc (by simp) (by simp at hacc ⊢; omega)
      rw [hlit, packBitsEncodeRepeat_le enc c hn.1 hn.2, ih [] (by simp at hacc ⊢; omega) htail]

/-- Equivalence between `packBitsEncode` and the structurally recursive `packBitsEncodeSimpleAux`
for inputs having at most `128` runs, each of length at most `127`. -/
theorem packBitsEncode_eq_simple [DecidableEq α] (enc : α → ℤ) (s : List α)
    (hlen : (runs s).length ≤ 128) (hmax : ∀ p ∈ runs s, p.2 ≤ 127) :
    packBitsEncode enc s = packBitsEncodeSimpleAux enc [] (runs s) := by
  unfold packBitsEncode
  exact packBitsEncodeRunsAux_eq_simple enc [] (runs s) (by simpa using hlen)
    (fun p hp ↦ ⟨one_le_of_mem_runs hp, hmax p hp⟩)

private theorem packBitsDecode_append_repeat {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (c : α) (n : ℕ) (rest : List ℤ) :
    packBitsDecode dec (packBitsEncodeRepeat enc c n ++ rest) =
      match packBitsDecode dec rest with
      | none => none
      | some out => some (List.replicate n c ++ out) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [packBitsEncodeRepeat, List.nil_append, List.replicate_zero]
      cases packBitsDecode dec rest <;> simp
    | succ m =>
      rw [packBitsEncodeRepeat]
      by_cases hle : m + 1 ≤ 127
      · simp only [hle, ↓reduceIte, List.cons_append, List.nil_append]
        rw [packBitsDecode.eq_def]
        have hne : (-((m + 1 : ℕ) : ℤ)) ≠ -128 := by omega
        have hrange : -127 ≤ -((m + 1 : ℕ) : ℤ) ∧ -((m + 1 : ℕ) : ℤ) ≤ -1 := by omega
        have habs : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
        simp only [hne, ↓reduceIte, hrange, and_self, hdec, habs]
        cases packBitsDecode dec rest <;> rfl
      · simp only [hle, ↓reduceIte, List.cons_append, List.nil_append]
        rw [packBitsDecode.eq_def]
        have hne : (-127 : ℤ) ≠ -128 := by omega
        have hrange : (-127 : ℤ) ≤ -127 ∧ (-127 : ℤ) ≤ -1 := by omega
        have habs : (-127 : ℤ).natAbs = 127 := by decide
        simp only [hne, ↓reduceIte, hrange, and_self, hdec, habs]
        rw [ih (m + 1 - 127) (by omega)]
        cases packBitsDecode dec rest with
        | none => rfl
        | some out =>
          simp only [Option.some.injEq, ← List.append_assoc, ← List.replicate_add]
          rw [show 127 + (m + 1 - 127) = m + 1 by omega]

private theorem mapM_dec_map_enc {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (l : List α) :
    (l.map enc).mapM dec = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, hdec, ih]

/-- Decoding step for a single PackBits literal packet `(l.length - 1) :: l.map enc`
(`1 ≤ l.length ≤ 128`). -/
theorem packBitsDecode_lit_step {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) {l : List α} (h1 : 1 ≤ l.length) (h2 : l.length ≤ 128)
    (rest : List ℤ) :
    packBitsDecode dec (((l.length - 1 : ℕ) : ℤ) :: l.map enc ++ rest) =
      match packBitsDecode dec rest with
      | none => none
      | some out => some (l ++ out) := by
  rw [List.cons_append, packBitsDecode.eq_def]
  have hne : ((l.length - 1 : ℕ) : ℤ) ≠ -128 := by omega
  have hnotrep : ¬ (-127 ≤ ((l.length - 1 : ℕ) : ℤ) ∧ ((l.length - 1 : ℕ) : ℤ) ≤ -1) := by omega
  have hlit : 0 ≤ ((l.length - 1 : ℕ) : ℤ) ∧ ((l.length - 1 : ℕ) : ℤ) ≤ 127 := by omega
  have hlen_eq : (((l.length - 1 : ℕ) : ℤ)).toNat + 1 = l.length := by omega
  have hle : l.length ≤ (l.map enc ++ rest).length := by simp
  have htake : (l.map enc ++ rest).take l.length = l.map enc := List.take_left' (by simp)
  have hdrop : (l.map enc ++ rest).drop l.length = rest := List.drop_left' (by simp)
  simp only [hne, hnotrep, ↓reduceIte, hlit, and_self, hlen_eq, hle, ↓reduceDIte, htake, hdrop,
    mapM_dec_map_enc hdec]
  cases packBitsDecode dec rest <;> rfl

private theorem packBitsDecode_append_literals {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (lits : List α) (rest : List ℤ) :
    packBitsDecode dec (packBitsEncodeLiterals enc lits ++ rest) =
      match packBitsDecode dec rest with
      | none => none
      | some out => some (lits ++ out) := by
  induction hn : lits.length using Nat.strong_induction_on generalizing lits with
  | _ k ih =>
    match lits with
    | [] =>
      simp only [packBitsEncodeLiterals, List.nil_append]
      cases packBitsDecode dec rest <;> simp
    | x :: xs =>
      rw [packBitsEncodeLiterals]
      set blk := (x :: xs).take 128
      set rem := (x :: xs).drop 128
      have hblk_pos : 1 ≤ blk.length := by
        simp only [blk, List.length_take, List.length_cons]
        omega
      have hblk_le : blk.length ≤ 128 := by
        simp only [blk, List.length_take]
        omega
      have hlen_eq : (((blk.length - 1 : ℕ) : ℤ).toNat + 1) = blk.length := by omega
      simp only [List.append_assoc, List.cons_append]
      rw [packBitsDecode.eq_def]
      have hne1 : ((blk.length - 1 : ℕ) : ℤ) ≠ -128 := by omega
      have hnotrep : ¬ (-127 ≤ ((blk.length - 1 : ℕ) : ℤ) ∧ ((blk.length - 1 : ℕ) : ℤ) ≤ -1) := by
        omega
      have hlitrange : 0 ≤ ((blk.length - 1 : ℕ) : ℤ) ∧ ((blk.length - 1 : ℕ) : ℤ) ≤ 127 := by
        omega
      have htake_len :
          blk.length ≤ (blk.map enc ++ (packBitsEncodeLiterals enc rem ++ rest)).length := by
        simp
      have htake : (blk.map enc ++ (packBitsEncodeLiterals enc rem ++ rest)).take blk.length =
          blk.map enc := List.take_left' (by simp)
      have hdrop : (blk.map enc ++ (packBitsEncodeLiterals enc rem ++ rest)).drop blk.length =
          packBitsEncodeLiterals enc rem ++ rest := List.drop_left' (by simp)
      simp only [hne1, hnotrep, ↓reduceIte, hlitrange, and_self, hlen_eq, htake_len, ↓reduceDIte,
        htake, hdrop, mapM_dec_map_enc hdec]
      have hrem_lt : rem.length < k := by
        simp only [rem, List.length_drop, List.length_cons] at hn ⊢
        omega
      rw [ih rem.length hrem_lt rem rfl]
      cases packBitsDecode dec rest with
      | none => rfl
      | some out =>
        have hcat : blk ++ rem = x :: xs := List.take_append_drop 128 (x :: xs)
        simp only [← List.append_assoc, hcat, List.cons_append]

private theorem packBitsDecode_encodeRunsAux {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (acc : List α) (rs : List (α × ℕ)) :
    packBitsDecode dec (packBitsEncodeRunsAux enc acc rs) = some (acc ++ expandRuns rs) := by
  induction rs generalizing acc with
  | nil =>
    simp only [packBitsEncodeRunsAux, expandRuns_nil, List.append_nil]
    have h := packBitsDecode_append_literals hdec acc []
    simpa [packBitsDecode] using h
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [packBitsEncodeRunsAux, expandRuns_cons]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, ih, List.replicate_one, List.append_assoc, List.singleton_append]
    · simp only [h1, ↓reduceIte, List.append_assoc]
      rw [packBitsDecode_append_literals hdec, packBitsDecode_append_repeat hdec, ih]
      simp

/-- PackBits is lossless (`paper.md:399-405`). -/
theorem packBitsDecode_packBitsEncode [DecidableEq α] {enc : α → ℤ} {dec : ℤ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (s : List α) :
    packBitsDecode dec (packBitsEncode enc s) = some s := by
  unfold packBitsEncode
  rw [packBitsDecode_encodeRunsAux hdec, List.nil_append, expandRuns_runs]

private theorem isChain_of_append_left {l₁ l₂ : List α} (h : (l₁ ++ l₂).IsChain (· ≠ ·)) :
    l₁.IsChain (· ≠ ·) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isChain_of_append_right {l₁ l₂ : List α} (h : (l₁ ++ l₂).IsChain (· ≠ ·)) :
    l₂.IsChain (· ≠ ·) := by
  induction l₁ with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.cons_append] at h
    exact ih h.tail

private theorem le_one_of_isChain_replicate {n : ℕ} {c : α}
    (h : (List.replicate n c).IsChain (· ≠ ·)) : n ≤ 1 := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    simp only [List.replicate_succ, List.isChain_cons_cons, ne_eq, not_true_eq_false,
      false_and] at h

private theorem length_of_mapM_eq_some {β : Type*} {f : ℤ → Option β} {l : List ℤ} {out : List β}
    (h : l.mapM f = some out) : out.length = l.length := by
  induction l generalizing out with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at h
      | some ys =>
        have hout : out = y :: ys := by simpa [List.mapM_cons, hx, hxs] using h.symm
        rw [hout]
        simp [ih hxs]

/-- Universal PackBits incompressible lower bound (`paper.md:468-470`):
for EVERY adjacent-distinct string `s` (`s.IsChain (· ≠ ·)`) and EVERY valid PackBits stream
`stream` decoding to `s`, we have `128 * stream.length ≥ 129 * s.length`, hence
`s.length + (s.length + 127) / 128 ≤ stream.length` (overhead at least `⌈s.length / 128⌉`). -/
theorem packBits_incompressible_lower_bound {dec : ℤ → Option α} {stream : List ℤ} {s : List α}
    (hdec : packBitsDecode dec stream = some s) (hchain : s.IsChain (· ≠ ·)) :
    129 * s.length ≤ 128 * stream.length := by
  induction hk : stream.length using Nat.strong_induction_on generalizing stream s with
  | _ k ih =>
    match stream with
    | [] =>
      simp only [packBitsDecode, Option.some.injEq] at hdec
      subst hdec
      simp
    | h :: rest =>
      rw [packBitsDecode.eq_def] at hdec
      by_cases hnop : h = -128
      · simp only [hnop, ↓reduceIte] at hdec
        have hrec := ih rest.length (by simp at hk; omega) hdec hchain rfl
        simp only [List.length_cons] at hk
        omega
      · simp only [hnop, ↓reduceIte] at hdec
        by_cases hrep : -127 ≤ h ∧ h ≤ -1
        · simp only [hrep, and_self, ↓reduceIte] at hdec
          cases rest with
          | nil => simp at hdec
          | cons code tail =>
            cases hc : dec code with
            | none => simp [hc] at hdec
            | some c =>
              cases htail : packBitsDecode dec tail with
              | none => simp [hc, htail] at hdec
              | some out =>
                simp only [hc, htail, Option.some.injEq] at hdec
                subst hdec
                have hrep_le : h.natAbs ≤ 1 :=
                  le_one_of_isChain_replicate (isChain_of_append_left hchain)
                have hrec := ih tail.length (by simp at hk; omega) htail
                  (isChain_of_append_right hchain) rfl
                simp only [List.length_cons] at hk
                simp only [List.length_append, List.length_replicate]
                omega
        · simp only [hrep, ↓reduceIte] at hdec
          by_cases hlit : 0 ≤ h ∧ h ≤ 127
          · simp only [hlit, and_self, ↓reduceIte] at hdec
            set len := h.toNat + 1
            have hlen_le_128 : len ≤ 128 := by omega
            by_cases hrest : len ≤ rest.length
            · simp only [hrest, ↓reduceDIte] at hdec
              cases hlits : (rest.take len).mapM dec with
              | none => simp [hlits] at hdec
              | some lits =>
                cases htail : packBitsDecode dec (rest.drop len) with
                | none => simp [hlits, htail] at hdec
                | some out =>
                  simp only [hlits, htail, Option.some.injEq] at hdec
                  subst hdec
                  have hlits_len : lits.length = len := by
                    rw [length_of_mapM_eq_some hlits, List.length_take]
                    omega
                  have hdrop_lt : (rest.drop len).length < k := by
                    rw [List.length_drop]
                    simp only [List.length_cons] at hk
                    omega
                  have hrec := ih (rest.drop len).length hdrop_lt htail
                    (isChain_of_append_right hchain) rfl
                  rw [List.length_drop] at hrec
                  simp only [List.length_cons] at hk
                  simp only [List.length_append, hlits_len]
                  omega
            · simp [hrest] at hdec
          · simp [hlit] at hdec

/-- Corollary: any valid PackBits encoding of an adjacent-distinct string `s` has length at least
`s.length + (s.length + 127) / 128` (`= s.length + ⌈s.length / 128⌉`, `paper.md:468-470`). -/
theorem packBits_incompressible_ceil_bound {dec : ℤ → Option α} {stream : List ℤ} {s : List α}
    (hdec : packBitsDecode dec stream = some s) (hchain : s.IsChain (· ≠ ·)) :
    s.length + (s.length + 127) / 128 ≤ stream.length := by
  have h := packBits_incompressible_lower_bound hdec hchain
  omega

/-- Asymptotic worst-case separation (`paper.md:18, 474`): for EVERY `n ≥ 4097`, there exists an
`n`-byte input `s : List (Fin 256)` on which complete Mespotine-RLE (`n + 32` bytes) is strictly
smaller than BOTH Standard RLE (`2 * n` bytes) AND EVERY valid PackBits encoding (`≥ n + 33`). -/
theorem mespotine_beats_standard_and_packBits_worst_case {n : ℕ} (hn : 4097 ≤ n)
    {dec : ℤ → Option (Fin 256)} :
    ∃ s : List (Fin 256),
      s.length = n ∧
      (encodeByteFile 255 (by omega) (by omega) s).length = n + 32 ∧
      (encodeByteFile 255 (by omega) (by omega) s).length < (standardRLEEncode Fin.val s).length ∧
      ∀ stream : List ℤ, packBitsDecode dec stream = some s →
        (encodeByteFile 255 (by omega) (by omega) s).length < stream.length := by
  let s : List (Fin 256) :=
    List.ofFn fun i : Fin n ↦ if i.val % 2 = 0 then ⟨65, by omega⟩ else ⟨66, by omega⟩
  have hlen : s.length = n := by simp [s]
  have hchain : s.IsChain (· ≠ ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [s, List.getElem_ofFn]
    by_cases hmod : i % 2 = 0
    · have hmod' : (i + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, hmod']
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · have hmod' : (i + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, hmod']
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
  have hmesp : (encodeByteFile 255 (by omega) (by omega) s).length = n + 32 := by
    rw [length_encodeByteFile_eq_add_32_of_isChain (by omega) (by omega) hchain, hlen]
  have hstd : (standardRLEEncode Fin.val s).length = 2 * n := by
    rw [(length_standardRLEEncode_eq_two_mul_iff Fin.val s).mpr hchain, hlen]
  refine ⟨s, hlen, hmesp, by omega, ?_⟩
  intro stream hpb
  have hlb := packBits_incompressible_lower_bound hpb hchain
  rw [hlen] at hlb
  omega

end PackBitsCore

end Papers.arxiv_1501_05542
