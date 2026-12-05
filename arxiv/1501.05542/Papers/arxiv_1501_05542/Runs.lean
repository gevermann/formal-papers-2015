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

public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Maximal Run-Length Decomposition of Lists

This module provides the canonical maximal run-length decomposition of finite sequences used
throughout the formalization of Meo Mespotine, *Mespotine-RLE-basic v0.9 - An overhead-reduced and
improved Run-Length-Encoding Method* (`arXiv:1501.05542`).

## Main definitions

- `Papers.arxiv_1501_05542.runs`: splits a list into maximal contiguous constant runs `(c, ℓ)`.
- `Papers.arxiv_1501_05542.expandRuns`: expands a run list back into the underlying sequence.
- `Papers.arxiv_1501_05542.IsCanonicalRuns`: characterizes run lists with positive lengths and
  distinct adjacent symbols.
- `Papers.arxiv_1501_05542.numRunsOf`: counts the number of maximal runs of a given symbol.
- `Papers.arxiv_1501_05542.longRunEscapes`: counts the total number of long-run escape codes
  required for a given symbol under chunk bound `chunk`.

## Main results

- `Papers.arxiv_1501_05542.expandRuns_runs`: exact round-trip `expandRuns (runs s) = s`.
- `Papers.arxiv_1501_05542.isCanonicalRuns_runs`: `runs s` always has positive run lengths and
  distinct adjacent symbols.
- `Papers.arxiv_1501_05542.runs_expandRuns`: uniqueness of maximal run decomposition.
- `Papers.arxiv_1501_05542.sum_runs_snd_eq_length`: sum of run lengths equals list length.
- `Papers.arxiv_1501_05542.sum_filter_runs_snd_eq_count`: per-symbol run-length sum equals
  `List.count`.
- `Papers.arxiv_1501_05542.length_runs_le`: `(runs s).length ≤ s.length`, with equality if and
  only if `s.IsChain (· ≠ ·)` (`length_runs_eq_length_iff`).
-/

public section

namespace Papers.arxiv_1501_05542

section ExpandRuns

variable {α : Type*}

/-- Expand a list of `(symbol, length)` run pairs back into a flat list. -/
@[expose] def expandRuns : List (α × ℕ) → List α
  | [] => []
  | (c, n) :: rs => List.replicate n c ++ expandRuns rs

/-- Predicate stating that `rs` is a canonical maximal run list: every run has length at least `1`
and adjacent runs carry distinct symbols. -/
def IsCanonicalRuns (rs : List (α × ℕ)) : Prop :=
  (∀ p ∈ rs, 1 ≤ p.2) ∧ (rs.map Prod.fst).IsChain (· ≠ ·)

@[simp]
theorem expandRuns_nil : expandRuns ([] : List (α × ℕ)) = [] := rfl

@[simp]
theorem expandRuns_cons (c : α) (n : ℕ) (rs : List (α × ℕ)) :
    expandRuns ((c, n) :: rs) = List.replicate n c ++ expandRuns rs := rfl

@[simp]
theorem expandRuns_append (rs₁ rs₂ : List (α × ℕ)) :
    expandRuns (rs₁ ++ rs₂) = expandRuns rs₁ ++ expandRuns rs₂ := by
  induction rs₁ with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [List.cons_append, expandRuns_cons, ih, List.append_assoc]

/-- Characterization of `IsCanonicalRuns`. -/
theorem isCanonicalRuns_iff {rs : List (α × ℕ)} :
    IsCanonicalRuns rs ↔ (∀ p ∈ rs, 1 ≤ p.2) ∧ (rs.map Prod.fst).IsChain (· ≠ ·) :=
  Iff.rfl

/-- Length of `expandRuns rs` equals the sum of run lengths in `rs`. -/
@[simp]
theorem length_expandRuns (rs : List (α × ℕ)) :
    (expandRuns rs).length = (rs.map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    simp only [expandRuns_cons, List.length_append, List.length_replicate, ih, List.map_cons,
      List.sum_cons]

private theorem length_le_sum_snd (rs : List (α × ℕ)) (hpos : ∀ p ∈ rs, 1 ≤ p.2) :
    rs.length ≤ (rs.map Prod.snd).sum := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hp1 : 1 ≤ p.2 := hpos p (by simp)
    have htail : rs.length ≤ (rs.map Prod.snd).sum := ih (fun q hq ↦ hpos q (by simp [hq]))
    omega

private theorem expandRuns_map_one (s : List α) :
    expandRuns (s.map fun c ↦ (c, 1)) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, expandRuns_cons, List.replicate_one, List.singleton_append, ih]

end ExpandRuns

section Runs

variable {α : Type*} [DecidableEq α]

/-- Auxiliary accumulator for maximal contiguous constant runs: extends the current run `(c, n)`
across matching leading elements of `xs`. -/
@[expose] def runsAux : α → ℕ → List α → List (α × ℕ)
  | c, n, [] => [(c, n)]
  | c, n, x :: xs =>
    if x = c then
      runsAux c (n + 1) xs
    else
      (c, n) :: runsAux x 1 xs

/-- Maximal contiguous constant run decomposition of a finite list `s : List α`, returning pairs
`(run_value, run_length)`. -/
@[expose] def runs : List α → List (α × ℕ)
  | [] => []
  | x :: xs => runsAux x 1 xs

/-- Number of maximal runs of a given symbol `c` in `s`. -/
@[expose] def numRunsOf (s : List α) (c : α) : ℕ :=
  ((runs s).filter fun p ↦ decide (p.1 = c)).length

/-- Total number of long-run escape codes `⌊(ℓ - 1) / chunk⌋` required for symbol `c` across all
maximal runs of `c` in `s`. -/
@[expose] def longRunEscapes (chunk : ℕ) (s : List α) (c : α) : ℕ :=
  (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦ (p.2 - 1) / chunk).sum

/-- Characterization of `numRunsOf` in terms of filtering `runs s`. -/
theorem numRunsOf_eq_filter_length (s : List α) (c : α) :
    numRunsOf s c = ((runs s).filter fun p ↦ decide (p.1 = c)).length := rfl

/-- Characterization of `longRunEscapes` in terms of filtering `runs s`. -/
theorem longRunEscapes_eq_filter_sum (chunk : ℕ) (s : List α) (c : α) :
    longRunEscapes chunk s c =
      (((runs s).filter fun p ↦ decide (p.1 = c)).map fun p ↦ (p.2 - 1) / chunk).sum := rfl

/-- Maximal run decomposition of a two-element constant pair `[c, c]`. -/
theorem runs_pair (c : α) : runs [c, c] = [(c, 2)] := by
  simp [runs, runsAux]

@[simp]
theorem runsAux_nil (c : α) (n : ℕ) : runsAux c n [] = [(c, n)] := rfl

@[simp]
theorem runsAux_cons (c x : α) (n : ℕ) (xs : List α) :
    runsAux c n (x :: xs) = if x = c then runsAux c (n + 1) xs else (c, n) :: runsAux x 1 xs :=
  rfl

@[simp]
theorem runs_nil : runs ([] : List α) = [] := rfl

@[simp]
theorem runs_cons (x : α) (xs : List α) : runs (x :: xs) = runsAux x 1 xs := rfl

private theorem expandRuns_runsAux (c : α) (n : ℕ) (xs : List α) :
    expandRuns (runsAux c n xs) = List.replicate n c ++ xs := by
  induction xs generalizing c n with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = c
    · subst h
      simp only [runsAux_cons, ↓reduceIte, ih, List.replicate_succ', List.append_assoc,
        List.singleton_append]
    · simp only [runsAux_cons, h, ↓reduceIte, expandRuns_cons, ih, List.replicate_one,
        List.singleton_append]

/-- Expanding the maximal run decomposition of `s` recovers `s` identically. -/
@[simp]
theorem expandRuns_runs (s : List α) : expandRuns (runs s) = s := by
  cases s with
  | nil => rfl
  | cons x xs =>
    simp only [runs_cons, expandRuns_runsAux, List.replicate_one, List.singleton_append]

private theorem runsAux_ne_nil (c : α) (n : ℕ) (xs : List α) : runsAux c n xs ≠ [] := by
  induction xs generalizing c n with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = c
    · simp only [runsAux_cons, h, ↓reduceIte]
      exact ih c (n + 1)
    · simp [runsAux_cons, h]

private theorem head_runsAux_fst (c : α) (n : ℕ) (xs : List α) :
    ((runsAux c n xs).head (runsAux_ne_nil c n xs)).1 = c := by
  induction xs generalizing c n with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = c
    · simp only [runsAux_cons, h, ↓reduceIte]
      exact ih c (n + 1)
    · simp [runsAux_cons, h]

private theorem runsAux_pos (c : α) (n : ℕ) (hn : 1 ≤ n) (xs : List α) :
    ∀ p ∈ runsAux c n xs, 1 ≤ p.2 := by
  induction xs generalizing c n with
  | nil =>
    intro p hp
    simp only [runsAux_nil, List.mem_singleton] at hp
    subst hp
    exact hn
  | cons x xs ih =>
    by_cases h : x = c
    · simp only [runsAux_cons, h, ↓reduceIte]
      exact ih c (n + 1) (by omega)
    · intro p hp
      simp only [runsAux_cons, h, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hn
      · exact ih x 1 (le_refl 1) p hp'

private theorem runsAux_isChain (c : α) (n : ℕ) (xs : List α) :
    ((runsAux c n xs).map Prod.fst).IsChain (· ≠ ·) := by
  induction xs generalizing c n with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = c
    · simp only [runsAux_cons, h, ↓reduceIte]
      exact ih c (n + 1)
    · simp only [runsAux_cons, h, ↓reduceIte, List.map_cons]
      have hne : runsAux x 1 xs ≠ [] := runsAux_ne_nil x 1 xs
      cases hEq : runsAux x 1 xs with
      | nil => exact absurd hEq hne
      | cons hd tl =>
        have hhd : hd.1 = x := by
          have := head_runsAux_fst x 1 xs
          simp only [hEq, List.head_cons] at this
          exact this
        have htail : ((hd :: tl).map Prod.fst).IsChain (· ≠ ·) := hEq ▸ ih x 1
        rw [List.map_cons, List.isChain_cons_cons]
        exact ⟨by rw [hhd]; exact Ne.symm h, htail⟩

/-- Every list's run decomposition is canonical (positive run lengths and adjacent-distinct
symbols). -/
theorem isCanonicalRuns_runs (s : List α) : IsCanonicalRuns (runs s) := by
  cases s with
  | nil =>
    exact ⟨fun _ hp ↦ by simp at hp, by simp⟩
  | cons x xs =>
    exact ⟨runsAux_pos x 1 (le_refl 1) xs, runsAux_isChain x 1 xs⟩

/-- Every run in `runs s` has length at least `1`. -/
theorem one_le_of_mem_runs {s : List α} {p : α × ℕ} (hp : p ∈ runs s) : 1 ≤ p.2 :=
  (isCanonicalRuns_runs s).1 p hp

/-- Adjacent runs in `runs s` carry distinct symbols. -/
theorem isChain_ne_runs_fst (s : List α) : ((runs s).map Prod.fst).IsChain (· ≠ ·) :=
  (isCanonicalRuns_runs s).2

/-- `runsAux c n` on `replicate k c ++ ys` absorbs `k` into `n`. -/
private theorem runsAux_replicate_append (c : α) (n k : ℕ) (ys : List α) :
    runsAux c n (List.replicate k c ++ ys) = runsAux c (n + k) ys := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, runsAux_cons, ↓reduceIte]
    rw [ih (n + 1)]
    congr 1
    omega

/-- `runs` of a nonempty constant replicate `replicate n c` (`1 ≤ n`) is `[(c, n)]`. -/
theorem runs_replicate {c : α} {n : ℕ} (hn : 1 ≤ n) :
    runs (List.replicate n c) = [(c, n)] := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [List.replicate_succ, runs_cons]
    have h := runsAux_replicate_append c 1 k []
    simp only [List.append_nil] at h
    rw [h, runsAux_nil]
    congr 2
    omega

/-- Uniqueness of canonical run decomposition: `runs (expandRuns rs) = rs` whenever `rs` has
positive lengths and distinct adjacent symbols. -/
theorem runs_expandRuns {rs : List (α × ℕ)} (hrs : IsCanonicalRuns rs) :
    runs (expandRuns rs) = rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c, n⟩
    have hn : 1 ≤ n := hrs.1 (c, n) (by simp)
    have htail : IsCanonicalRuns rs := by
      refine ⟨fun q hq ↦ hrs.1 q (by simp [hq]), ?_⟩
      have hc := hrs.2
      simp only [List.map_cons] at hc
      exact hc.tail
    cases n with
    | zero => omega
    | succ k =>
      simp only [expandRuns_cons, List.replicate_succ, List.cons_append, runs_cons]
      rw [runsAux_replicate_append c 1 k (expandRuns rs)]
      have h1k : 1 + k = k + 1 := by omega
      rw [h1k]
      cases rs with
      | nil => simp
      | cons q rs' =>
        rcases q with ⟨d, m⟩
        have hm : 1 ≤ m := htail.1 (d, m) (by simp)
        have hcd : c ≠ d := by
          have hc := hrs.2
          simp only [List.map_cons, List.isChain_cons_cons] at hc
          exact hc.1
        cases m with
        | zero => omega
        | succ m' =>
          simp only [expandRuns_cons, List.replicate_succ, List.cons_append, runsAux_cons,
            Ne.symm hcd, ↓reduceIte]
          congr 1
          have hrec := ih htail
          simpa [expandRuns_cons, List.replicate_succ, List.cons_append, runs_cons] using hrec

/-- Sum of run lengths of `runs s` equals `s.length`. -/
theorem sum_runs_snd_eq_length (s : List α) : ((runs s).map Prod.snd).sum = s.length := by
  have h := congrArg List.length (expandRuns_runs s)
  rw [length_expandRuns] at h
  exact h

/-- Count of `c` in `expandRuns rs` equals the sum of lengths of runs of `c` in `rs`. -/
theorem count_expandRuns (rs : List (α × ℕ)) (c : α) :
    (expandRuns rs).count c = ((rs.filter fun p ↦ decide (p.1 = c)).map Prod.snd).sum := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    rcases p with ⟨x, n⟩
    by_cases h : x = c
    · subst h
      simp only [expandRuns_cons, List.count_append, List.count_replicate_self, ih,
        List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp [expandRuns_cons, List.count_append, List.count_replicate, ih, h]

/-- Per-symbol run-length sum equals `List.count`. -/
theorem sum_filter_runs_snd_eq_count (s : List α) (c : α) :
    (((runs s).filter fun p ↦ decide (p.1 = c)).map Prod.snd).sum = s.count c := by
  have h := congrArg (fun l ↦ List.count c l) (expandRuns_runs s)
  rw [count_expandRuns] at h
  exact h

/-- Every symbol occurring in `runs s` occurs in `s`. -/
theorem mem_of_mem_runs {s : List α} {p : α × ℕ} (hp : p ∈ runs s) : p.1 ∈ s := by
  rw [← expandRuns_runs s]
  have hpos : 1 ≤ p.2 := one_le_of_mem_runs hp
  have hsub : ∀ rs : List (α × ℕ), p ∈ rs → 1 ≤ p.2 → p.1 ∈ expandRuns rs := by
    intro rs hrs hp2
    induction rs with
    | nil => cases hrs
    | cons q rs' ih =>
      rcases q with ⟨x, n⟩
      simp only [List.mem_cons] at hrs
      rcases hrs with rfl | hmem
      · simp only [expandRuns_cons, List.mem_append, List.mem_replicate]
        exact Or.inl ⟨by omega, trivial⟩
      · simp only [expandRuns_cons, List.mem_append]
        exact Or.inr (ih hmem)
  exact hsub (runs s) hp hpos

/-- For any finite alphabet `α`, summing a run-level cost function `f` over all runs equals summing
its per-symbol totals across `Finset.univ`. -/
theorem sum_runs_eq_sum_univ [Fintype α] (rs : List (α × ℕ)) (f : α × ℕ → ℕ) :
    (rs.map f).sum = ∑ c : α, ((rs.filter fun p ↦ decide (p.1 = c)).map f).sum := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have hsplit :
        ∑ c : α, ((if decide (p.1 = c) = true then p :: rs.filter (fun q ↦ decide (q.1 = c))
          else rs.filter (fun q ↦ decide (q.1 = c))).map f).sum =
        ∑ c : α, ((if p.1 = c then f p else 0) +
          ((rs.filter fun q ↦ decide (q.1 = c)).map f).sum) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : p.1 = c <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Integer-valued version of `sum_runs_eq_sum_univ`. -/
theorem sum_runs_eq_sum_univ_int [Fintype α] (rs : List (α × ℕ)) (f : α × ℕ → ℤ) :
    (rs.map f).sum = ∑ c : α, ((rs.filter fun p ↦ decide (p.1 = c)).map f).sum := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have hsplit :
        ∑ c : α, ((if decide (p.1 = c) = true then p :: rs.filter (fun q ↦ decide (q.1 = c))
          else rs.filter (fun q ↦ decide (q.1 = c))).map f).sum =
        ∑ c : α, ((if p.1 = c then f p else 0) +
          ((rs.filter fun q ↦ decide (q.1 = c)).map f).sum) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : p.1 = c <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The number of runs of `s` never exceeds `s.length`. -/
theorem length_runs_le (s : List α) : (runs s).length ≤ s.length := by
  rw [← sum_runs_snd_eq_length s]
  exact length_le_sum_snd (runs s) (fun _ hp ↦ one_le_of_mem_runs hp)

/-- Equality `(runs s).length = s.length` holds if and only if every run of `s` has length `1`. -/
theorem length_runs_eq_length_iff_all_one (s : List α) :
    (runs s).length = s.length ↔ ∀ p ∈ runs s, p.2 = 1 := by
  rw [← sum_runs_snd_eq_length s]
  have hpos := fun p hp ↦ one_le_of_mem_runs (s := s) (p := p) hp
  generalize runs s = rs at hpos ⊢
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hp1 : 1 ≤ p.2 := hpos p (by simp)
    have htail : rs.length ≤ (rs.map Prod.snd).sum :=
      length_le_sum_snd rs (fun q hq ↦ hpos q (by simp [hq]))
    have ih' := ih (fun q hq ↦ hpos q (by simp [hq]))
    constructor
    · intro heq
      have hp_eq : p.2 = 1 := by omega
      have hrs_eq : rs.length = (rs.map Prod.snd).sum := by omega
      exact ⟨hp_eq, ih'.mp hrs_eq⟩
    · rintro ⟨hp_eq, hall⟩
      have hrs_eq := ih'.mpr hall
      omega

/-- A list is adjacent-distinct (`s.IsChain (· ≠ ·)`) if and only if its maximal runs are all of
length `1`, equivalently `(runs s).length = s.length`. -/
theorem length_runs_eq_length_iff (s : List α) :
    (runs s).length = s.length ↔ s.IsChain (· ≠ ·) := by
  rw [length_runs_eq_length_iff_all_one]
  constructor
  · intro hall
    have hexp : expandRuns (runs s) = (runs s).map Prod.fst := by
      have hgen : ∀ rs : List (α × ℕ), (∀ p ∈ rs, p.2 = 1) → expandRuns rs = rs.map Prod.fst := by
        intro rs h1
        induction rs with
        | nil => rfl
        | cons p rs ih =>
          rcases p with ⟨c, n⟩
          have hn : n = 1 := h1 (c, n) (by simp)
          subst hn
          simp only [expandRuns_cons, List.replicate_one, List.singleton_append, List.map_cons]
          congr 1
          exact ih (fun q hq ↦ h1 q (by simp [hq]))
      exact hgen (runs s) hall
    rw [← expandRuns_runs s, hexp]
    exact isChain_ne_runs_fst s
  · intro hchain
    have hcan : IsCanonicalRuns (s.map fun c ↦ (c, 1)) := by
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · simp only [List.mem_map] at hp
        rcases hp with ⟨_, _, rfl⟩
        exact le_refl 1
      · simp only [List.map_map, Function.comp_def, List.map_id']
        exact hchain
    have hruns : runs s = s.map fun c ↦ (c, 1) := by
      conv_lhs => rw [← expandRuns_map_one s]
      exact runs_expandRuns hcan
    intro p hp
    rw [hruns, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    rfl

/-- Total run count equals the sum of per-symbol run counts over a finite alphabet. -/
theorem length_runs_eq_sum_numRunsOf [Fintype α] (s : List α) :
    (runs s).length = ∑ c : α, numRunsOf s c := by
  have h := sum_runs_eq_sum_univ (runs s) (fun _ ↦ 1)
  simpa [numRunsOf] using h

/-- Total list length equals the sum of `s.count c` over a finite alphabet. -/
theorem length_eq_sum_count [Fintype α] (s : List α) :
    s.length = ∑ c : α, s.count c := by
  rw [← sum_runs_snd_eq_length s, sum_runs_eq_sum_univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact sum_filter_runs_snd_eq_count s c

/-- For any list `s` over any decidable alphabet `α` (not necessarily finite), summing a run-level
cost function `f` over `runs s` equals summing its per-symbol totals across `s.toFinset`. -/
theorem sum_runs_eq_sum_toFinset (s : List α) (f : α × ℕ → ℕ) :
    ((runs s).map f).sum =
      ∑ c ∈ s.toFinset, (((runs s).filter fun p ↦ decide (p.1 = c)).map f).sum := by
  have hmem : ∀ p ∈ runs s, p.1 ∈ s.toFinset := fun p hp ↦
    List.mem_toFinset.mpr (mem_of_mem_runs hp)
  generalize runs s = rs at hmem
  induction rs with
  | nil => simp
  | cons p rs ih =>
    have hp_mem : p.1 ∈ s.toFinset := hmem p (by simp)
    simp only [List.map_cons, List.sum_cons, ih (fun q hq ↦ hmem q (by simp [hq])),
      List.filter_cons]
    have hsplit :
        ∑ c ∈ s.toFinset, ((if decide (p.1 = c) = true then
            p :: rs.filter (fun q ↦ decide (q.1 = c))
          else rs.filter (fun q ↦ decide (q.1 = c))).map f).sum =
        ∑ c ∈ s.toFinset, ((if p.1 = c then f p else 0) +
          ((rs.filter fun q ↦ decide (q.1 = c)).map f).sum) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : p.1 = c <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, hp_mem, ↓reduceIte]

/-- Total run count equals the sum of per-symbol run counts over `s.toFinset`. -/
theorem length_runs_eq_sum_toFinset_numRunsOf (s : List α) :
    (runs s).length = ∑ c ∈ s.toFinset, numRunsOf s c := by
  have h := sum_runs_eq_sum_toFinset s (fun _ ↦ 1)
  simpa [numRunsOf] using h

/-- Total list length equals the sum of `s.count c` over `s.toFinset`. -/
theorem length_eq_sum_toFinset_count (s : List α) :
    s.length = ∑ c ∈ s.toFinset, s.count c := by
  rw [← sum_runs_snd_eq_length s, sum_runs_eq_sum_toFinset]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact sum_filter_runs_snd_eq_count s c

/-- If every run of `c` in `s` has length at most `chunk`, then `longRunEscapes chunk s c = 0`. -/
theorem longRunEscapes_eq_zero_of_le {chunk : ℕ} {s : List α} {c : α}
    (hle : ∀ p ∈ runs s, p.1 = c → p.2 ≤ chunk) :
    longRunEscapes chunk s c = 0 := by
  unfold longRunEscapes
  have hzero : ∀ l : List (α × ℕ), (∀ p ∈ l, p.2 ≤ chunk) →
      (l.map fun p ↦ (p.2 - 1) / chunk).sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp : p.2 ≤ chunk := hl p (by simp)
      have hdiv : (p.2 - 1) / chunk = 0 := by
        cases hchunk : chunk with
        | zero => simp
        | succ k =>
          apply Nat.div_eq_of_lt
          omega
      rw [hdiv, Nat.zero_add]
      exact ih (fun q hq ↦ hl q (by simp [hq]))
  apply hzero
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  exact hle p hp.1 hp.2

end Runs

end Papers.arxiv_1501_05542
