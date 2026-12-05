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

/-!
# Standard Run-Length Encoding and Naive Run-Omission Ambiguity

This module formalizes Standard Run-Length Encoding (both unbounded and bounded-run-length
variants) and the ambiguity of naive run-omission discussed in Section 1 and Section 2.5 of
Meo Mespotine, *Mespotine-RLE-basic v0.9 - An overhead-reduced and improved Run-Length-Encoding
Method* (`arXiv:1501.05542`, `paper.md:12-65, 195-198`).

## Main definitions

- `Papers.arxiv_1501_05542.standardRLEEncode` / `standardRLEDecode`: untagged `(run, run_value)`
  Standard RLE on a symbol alphabet embedded into `ℕ`.
- `Papers.arxiv_1501_05542.boundedStandardRLEEncode`: Standard RLE splitting runs exceeding
  maximum run length `maxRun`.
- `Papers.arxiv_1501_05542.naiveOmitSingleEncode`: naive encoder that omits runs for
  short runs (`≤ 2`) into an untagged numeric stream (`paper.md:49-61`).

## Main results

- `Papers.arxiv_1501_05542.standardRLEDecode_encode`: Standard RLE is lossless (`paper.md:35,62`).
- `Papers.arxiv_1501_05542.length_standardRLEEncode_le_two_mul`: worst-case doubling bound
  `(standardRLEEncode enc s).length ≤ 2 * s.length` (`paper.md:13,49`).
- `Papers.arxiv_1501_05542.length_standardRLEEncode_eq_two_mul_iff`: worst-case doubling holds
  if and only if `s` has no adjacent equal symbols.
- `Papers.arxiv_1501_05542.boundedStandardRLEDecode_encode`: bounded Standard RLE is lossless.
- `Papers.arxiv_1501_05542.length_boundedStandardRLEChunk`: exact encoded length
  `2 * (1 + (n - 1) / maxRun)` for a single run of length `n ≥ 1`.
- `Papers.arxiv_1501_05542.naiveOmitSingleEncode_not_injective`: concrete ambiguity witness on
  the paper's ASCII stream `[65, 66, 65, 66, 65, 66]` (`paper.md:53-61`).
-/

public section

namespace Papers.arxiv_1501_05542

section StandardRLECore

variable {α : Type*}

/-- Encode a run list in Standard RLE `(run, run_value)` order into an untagged `List ℕ` stream. -/
@[expose] def standardRLEEncodeRuns (enc : α → ℕ) : List (α × ℕ) → List ℕ
  | [] => []
  | (c, n) :: rs => n :: enc c :: standardRLEEncodeRuns enc rs

/-- Standard RLE decoder (`paper.md:35-46`): reads alternating `(run, run_value)` pairs from an
untagged `List ℕ` stream. -/
@[expose] def standardRLEDecode (dec : ℕ → Option α) : List ℕ → Option (List α)
  | [] => some []
  | [_] => none
  | n :: code :: rest =>
    match dec code, standardRLEDecode dec rest with
    | some c, some tail => some (List.replicate n c ++ tail)
    | _, _ => none

@[simp]
theorem standardRLEEncodeRuns_nil (enc : α → ℕ) :
    standardRLEEncodeRuns enc [] = [] := rfl

@[simp]
theorem standardRLEEncodeRuns_cons (enc : α → ℕ) (c : α) (n : ℕ) (rs : List (α × ℕ)) :
    standardRLEEncodeRuns enc ((c, n) :: rs) = n :: enc c :: standardRLEEncodeRuns enc rs := rfl

@[simp]
theorem standardRLEDecode_nil (dec : ℕ → Option α) :
    standardRLEDecode dec [] = some [] := rfl

@[simp]
theorem standardRLEDecode_singleton (dec : ℕ → Option α) (x : ℕ) :
    standardRLEDecode dec [x] = none := rfl

@[simp]
theorem standardRLEDecode_cons_cons (dec : ℕ → Option α) (n code : ℕ) (rest : List ℕ) :
    standardRLEDecode dec (n :: code :: rest) =
      match dec code, standardRLEDecode dec rest with
      | some c, some tail => some (List.replicate n c ++ tail)
      | _, _ => none := rfl

private theorem standardRLEDecode_encodeRuns {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (rs : List (α × ℕ)) :
    standardRLEDecode dec (standardRLEEncodeRuns enc rs) = some (expandRuns rs) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [standardRLEEncodeRuns_cons, standardRLEDecode_cons_cons, hdec, ih, expandRuns_cons]

/-- Exact length of `standardRLEEncodeRuns`: `2 * rs.length`. -/
@[simp]
theorem length_standardRLEEncodeRuns (enc : α → ℕ) (rs : List (α × ℕ)) :
    (standardRLEEncodeRuns enc rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [standardRLEEncodeRuns_cons, List.length_cons, ih]
    omega

/-- Split a single run `(c, n)` into chunks of length at most `maxRun` (`1 ≤ maxRun`), emitting
`[k, enc c]` for each chunk (`paper.md:197`). -/
@[expose] def boundedStandardRLEChunk (maxRun : ℕ) (hmax : 1 ≤ maxRun) (enc : α → ℕ) (c : α) :
    ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if h : n + 1 ≤ maxRun then
      [n + 1, enc c]
    else
      maxRun :: enc c :: boundedStandardRLEChunk maxRun hmax enc c (n + 1 - maxRun)
termination_by n => n
decreasing_by omega

private theorem standardRLEDecode_append {dec : ℕ → Option α} {l₁ l₂ : List ℕ} {a₁ a₂ : List α}
    (h₁ : standardRLEDecode dec l₁ = some a₁) (h₂ : standardRLEDecode dec l₂ = some a₂) :
    standardRLEDecode dec (l₁ ++ l₂) = some (a₁ ++ a₂) := by
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ a₁ with
  | _ k ih =>
    match l₁ with
    | [] =>
      simp only [standardRLEDecode_nil, Option.some.injEq] at h₁
      subst h₁
      simpa using h₂
    | [x] => simp at h₁
    | n :: code :: rest =>
      simp only [standardRLEDecode_cons_cons] at h₁
      cases hdec : dec code with
      | none => simp [hdec] at h₁
      | some c =>
        cases htail : standardRLEDecode dec rest with
        | none => simp [hdec, htail] at h₁
        | some tail =>
          simp only [hdec, htail, Option.some.injEq] at h₁
          subst h₁
          have hrec := ih rest.length (by simp at hn; omega) htail rfl
          simp only [List.cons_append, standardRLEDecode_cons_cons, hdec, hrec, List.append_assoc]

private theorem standardRLEDecode_boundedChunk {maxRun : ℕ} (hmax : 1 ≤ maxRun)
    {enc : α → ℕ} {dec : ℕ → Option α} (hdec : ∀ a, dec (enc a) = some a) (c : α) (n : ℕ) :
    standardRLEDecode dec (boundedStandardRLEChunk maxRun hmax enc c n) =
      some (List.replicate n c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [boundedStandardRLEChunk]
    | succ m =>
      rw [boundedStandardRLEChunk]
      by_cases hle : m + 1 ≤ maxRun
      · simp [hle, hdec]
      · simp only [hle, ↓reduceDIte, standardRLEDecode_cons_cons, hdec]
        rw [ih (m + 1 - maxRun) (by omega)]
        simp only [Option.some.injEq, ← List.replicate_add]
        congr 1
        omega

/-- Exact encoded length of a single positive run `n ≥ 1` under bounded Standard RLE with maximum
chunk `maxRun`: `2 * (1 + (n - 1) / maxRun)`. -/
theorem length_boundedStandardRLEChunk {maxRun : ℕ} (hmax : 1 ≤ maxRun) (enc : α → ℕ) (c : α)
    {n : ℕ} (hn : 1 ≤ n) :
    (boundedStandardRLEChunk maxRun hmax enc c n).length = 2 * (1 + (n - 1) / maxRun) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [boundedStandardRLEChunk]
      by_cases hle : m + 1 ≤ maxRun
      · simp only [hle, ↓reduceDIte, List.length_cons, List.length_nil]
        have hdiv : m / maxRun = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      · simp only [hle, ↓reduceDIte, List.length_cons]
        have hsub_pos : 1 ≤ m + 1 - maxRun := by omega
        rw [ih (m + 1 - maxRun) (by omega) hsub_pos]
        have hdiv : (m + 1 - 1) / maxRun = (m + 1 - maxRun - 1) / maxRun + 1 := by
          have h1 : m + 1 - 1 = m + 1 - maxRun - 1 + maxRun := by omega
          rw [h1, Nat.add_div_right _ hmax]
        omega

end StandardRLECore

section StandardRLE

variable {α : Type*} [DecidableEq α]

/-- Standard RLE encoder (`paper.md:26-35`): encodes each maximal run `(c, n)` as `[n, enc c]`. -/
@[expose] def standardRLEEncode (enc : α → ℕ) (s : List α) : List ℕ :=
  standardRLEEncodeRuns enc (runs s)

/-- Bounded-run Standard RLE encoder splitting every maximal run into chunks of size at most
`maxRun` (`paper.md:197`). -/
@[expose] def boundedStandardRLEEncode (maxRun : ℕ) (hmax : 1 ≤ maxRun) (enc : α → ℕ)
    (s : List α) : List ℕ :=
  ((runs s).map fun p ↦ boundedStandardRLEChunk maxRun hmax enc p.1 p.2).flatten

/-- Standard RLE is lossless (`paper.md:35, 62`). -/
theorem standardRLEDecode_encode {enc : α → ℕ} {dec : ℕ → Option α}
    (hdec : ∀ a, dec (enc a) = some a) (s : List α) :
    standardRLEDecode dec (standardRLEEncode enc s) = some s := by
  unfold standardRLEEncode
  rw [standardRLEDecode_encodeRuns hdec, expandRuns_runs]

/-- Exact encoded length of Standard RLE: `2 * (runs s).length`. -/
theorem length_standardRLEEncode (enc : α → ℕ) (s : List α) :
    (standardRLEEncode enc s).length = 2 * (runs s).length :=
  length_standardRLEEncodeRuns enc (runs s)

/-- A run of length `1` doubles in size under Standard RLE (`paper.md:47-49`). -/
theorem length_standardRLEEncode_singleton (enc : α → ℕ) (c : α) :
    (standardRLEEncode enc [c]).length = 2 := by
  rw [length_standardRLEEncode]
  rfl

/-- A run of length `2` produces zero compression under Standard RLE (`paper.md:47`). -/
theorem length_standardRLEEncode_pair (enc : α → ℕ) (c : α) :
    (standardRLEEncode enc [c, c]).length = 2 := by
  rw [length_standardRLEEncode, runs_pair]
  rfl

/-- A run of length `n ≥ 1` has Standard RLE length `2`, saving `n - 2` for `n ≥ 3`. -/
theorem length_standardRLEEncode_replicate (enc : α → ℕ) (c : α) {n : ℕ} (hn : 1 ≤ n) :
    (standardRLEEncode enc (List.replicate n c)).length = 2 := by
  rw [length_standardRLEEncode, runs_replicate hn]
  rfl

/-- Worst-case doubling bound for Standard RLE (`paper.md:13, 49`): encoded length is at most
`2 * s.length`. -/
theorem length_standardRLEEncode_le_two_mul (enc : α → ℕ) (s : List α) :
    (standardRLEEncode enc s).length ≤ 2 * s.length := by
  rw [length_standardRLEEncode]
  have h := length_runs_le s
  omega

/-- Worst-case doubling `(standardRLEEncode enc s).length = 2 * s.length` occurs if and only if
no two adjacent characters of `s` are equal. -/
theorem length_standardRLEEncode_eq_two_mul_iff (enc : α → ℕ) (s : List α) :
    (standardRLEEncode enc s).length = 2 * s.length ↔ s.IsChain (· ≠ ·) := by
  rw [length_standardRLEEncode, ← length_runs_eq_length_iff]
  omega

/-- Bounded-run Standard RLE is lossless under the same Standard RLE decoder. -/
theorem boundedStandardRLEDecode_encode {maxRun : ℕ} (hmax : 1 ≤ maxRun)
    {enc : α → ℕ} {dec : ℕ → Option α} (hdec : ∀ a, dec (enc a) = some a) (s : List α) :
    standardRLEDecode dec (boundedStandardRLEEncode maxRun hmax enc s) = some s := by
  unfold boundedStandardRLEEncode
  conv_rhs => rw [← expandRuns_runs s]
  generalize runs s = rs
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [List.map_cons, List.flatten_cons, expandRuns_cons]
    exact standardRLEDecode_append (standardRLEDecode_boundedChunk hmax hdec c n) ih

/-- Exact total encoded length of bounded Standard RLE over all maximal runs of `s`. -/
theorem length_boundedStandardRLEEncode {maxRun : ℕ} (hmax : 1 ≤ maxRun) (enc : α → ℕ)
    (s : List α) :
    (boundedStandardRLEEncode maxRun hmax enc s).length =
      ((runs s).map fun p ↦ 2 * (1 + (p.2 - 1) / maxRun)).sum := by
  unfold boundedStandardRLEEncode
  have hpos := fun p hp ↦ one_le_of_mem_runs (s := s) (p := p) hp
  generalize runs s = rs at hpos
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    rw [length_boundedStandardRLEChunk hmax enc p.1 (hpos p (by simp))]
    rw [ih (fun q hq ↦ hpos q (by simp [hq]))]

end StandardRLE

section NaiveRunOmissionAmbiguity

/-- Naive Standard-RLE variant that omits the run count for runs of length `≤ 2`, writing
symbols and run counts into the same untagged numeric stream (`paper.md:49-61`). -/
@[expose] def naiveOmitSingleEncode (s : List ℕ) : List ℕ :=
  ((runs s).map fun p ↦ if p.2 ≤ 2 then List.replicate p.2 p.1 else [p.2, p.1]).flatten

/-- Concrete ambiguity witness (`paper.md:53-61`): omitting runs for short runs destroys
injectivity on ASCII numeric streams (`A = 65`, `B = 66`), as both `ABABAB` and `B^65 ABAB`
encode to `[65, 66, 65, 66, 65, 66]`. -/
theorem naiveOmitSingleEncode_not_injective :
    let s₁ : List ℕ := [65, 66, 65, 66, 65, 66]
    let s₂ : List ℕ := List.replicate 65 66 ++ [65, 66, 65, 66]
    s₁ ≠ s₂ ∧
      naiveOmitSingleEncode s₁ = [65, 66, 65, 66, 65, 66] ∧
      naiveOmitSingleEncode s₂ = [65, 66, 65, 66, 65, 66] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp at hlen
  · decide
  · have hruns : runs (List.replicate 65 66 ++ [65, 66, 65, 66]) =
        [(66, 65), (65, 1), (66, 1), (65, 1), (66, 1)] := by
      have hcan : IsCanonicalRuns [(66, 65), (65, 1), (66, 1), (65, 1), (66, 1)] :=
        isCanonicalRuns_iff.mpr ⟨by decide, by decide⟩
      have hexp : expandRuns [(66, 65), (65, 1), (66, 1), (65, 1), (66, 1)] =
          List.replicate 65 66 ++ [65, 66, 65, 66] := by
        simp only [expandRuns_cons, expandRuns_nil, List.replicate_one, List.singleton_append,
          List.append_nil]
      rw [← hexp]
      exact runs_expandRuns hcan
    unfold naiveOmitSingleEncode
    rw [hruns]
    decide

end NaiveRunOmissionAmbiguity

end Papers.arxiv_1501_05542
