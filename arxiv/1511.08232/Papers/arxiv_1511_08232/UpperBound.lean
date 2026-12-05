module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Wang, Carole Delporte-Gallet, Hugues
   Fauconnier, Rachid Guerraoui, Anne-Marie Kermarrec, "Beyond One Third Byzantine Failures",
   arXiv:1511.08232, https://arxiv.org/abs/1511.08232. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_08232.LocalMajority
import Mathlib.Tactic.Linarith

/-!
# Lamport's `OM(b)` and Sound Macro-Round Upper Bounds

Establishes Lamport–Shostak–Pease `OM(b)` on full-information views and constructs sound
macro-round reductions (`macroAlgLM3` and `macroAlgLM2`) replacing the refuted pipelined
`View-Transform` / `BA++` construction (see `LocalMajority.lean`), proving unconditional
sufficiency of the tight resilience threshold `n > max {2m + d, 2d + m, b} + 2b` (Theorem 2,
sufficiency direction) in `3(b + 1)` rounds, and of `n ≥ max {2m + 2d, b + 1} + 2b` in
`2(b + 1)` rounds, all under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1511_08232.macroScenarioLM3`, `Papers.arxiv_1511_08232.macroViewLM3`,
  `Papers.arxiv_1511_08232.macroAlgLM3`: `3`-round-per-macro-round compiler using `LM₃` and
  resulting `3(b + 1)`-round BA algorithm.
* `Papers.arxiv_1511_08232.macroScenarioLM2`, `Papers.arxiv_1511_08232.macroViewLM2`,
  `Papers.arxiv_1511_08232.macroAlgLM2`: `2`-round-per-macro-round compiler using `LM₂` and
  resulting `2(b + 1)`-round BA algorithm.
* `Papers.arxiv_1511_08232.trivialOneRoundAlg`: `1`-round algorithm solving BA for `n ≤ 2`
  when `m = 0` or `d = 0`.

## Main results

* `Papers.arxiv_1511_08232.omResolve_eq_of_notMem`: Lamport's Lemma 1 (validity at every
  non-Byzantine node in `OM(b)`).
* `Papers.arxiv_1511_08232.omResolve_eq_omResolve`: Lamport's Theorem 1 (agreement of `OM(b)`).
* `Papers.arxiv_1511_08232.omResolve_eq_of_le`: depth invariance `OM(f) = OM(b)` when
  `|B| ≤ f ≤ b`.
* `Papers.arxiv_1511_08232.solvesBA_omAlg`: `OM(b)` solves `(n, 0, 0, b)`-BA in `b + 1` rounds
  whenever `3b < n`.
* `Papers.arxiv_1511_08232.macroScenarioLM3_admissible`,
  `Papers.arxiv_1511_08232.solvesBA_macroAlgLM3`: `macroAlgLM3` solves `(n, m, d, b)`-BA in
  `3(b + 1)` rounds whenever `resilienceBound m d b < n` and `2 ≤ n`.
* `Papers.arxiv_1511_08232.macroScenarioLM2_admissible`,
  `Papers.arxiv_1511_08232.solvesBA_macroAlgLM2`: `macroAlgLM2` solves `(n, m, d, b)`-BA in
  `2(b + 1)` rounds whenever `fastRoundBound m d b ≤ n` and `2 ≤ n`.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Degenerate zero-partial-fault reductions and `n ≤ 2` base case -/

section ZeroPartial

/-- When `m = 0`, `D` must be empty, so any `(n, 0, d, b)`-scenario is an `(n, 0, 0, b)`-scenario.
-/
theorem IsScenarioWith.toZeroPartial_of_m_eq_zero {P V : Type*} {p₀ : P} {d b k : ℕ}
    {B D : Finset P} {σ : Scenario P V} (hσ : IsScenarioWith p₀ 0 d b k B D σ) :
    IsScenarioWith p₀ 0 0 b k B ∅ σ where
  disjoint := Finset.disjoint_empty_right B
  card_B := hσ.card_B
  card_D := by simp
  correct_honest u hu hpB _ q := by
    have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hσ.card_D)
    exact hσ.correct_honest u hu hpB (by simp [hD]) q
  partial_honest _ hp := by simp at hp

/-- When `d = 0`, every `d`-faulty process has `T = ∅` and relays faithfully, so any
`(n, m, 0, b)`-scenario is an `(n, 0, 0, b)`-scenario with empty `D`. -/
theorem IsScenarioWith.toZeroPartial_of_d_eq_zero {P V : Type*} {p₀ : P} {m b k : ℕ}
    {B D : Finset P} {σ : Scenario P V} (hσ : IsScenarioWith p₀ m 0 b k B D σ) :
    IsScenarioWith p₀ 0 0 b k B ∅ σ where
  disjoint := Finset.disjoint_empty_right B
  card_B := hσ.card_B
  card_D := by simp
  correct_honest u hu hpB _ q := by
    by_cases hpD : lastProc p₀ u ∈ D
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest (lastProc p₀ u) hpD u.length hu
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      exact hrel u rfl rfl q (by simp [hTe])
    · exact hσ.correct_honest u hu hpB hpD q
  partial_honest _ hp := by simp at hp

/-- Trivial `1`-round algorithm outputting the value received directly from `p₀` in round `1`. -/
@[expose] def trivialOneRoundAlg {P V : Type*} : Algorithm P V 1 :=
  fun _ v ↦ v [] (by simp)

/-- For `n ≤ 2` and `m = d = 0`, `trivialOneRoundAlg` solves Byzantine agreement for any `b`
(whenever `p₀ ∈ B`, at most one non-Byzantine process remains). -/
theorem solvesBA_trivialOneRound_of_card_le_two {P V : Type*} [Fintype P]
    {p₀ : P} {b : ℕ} (hn : Fintype.card P ≤ 2) :
    SolvesBA p₀ 0 0 b 1 (trivialOneRoundAlg (P := P) (V := V)) where
  validity σ B D hσ hp₀ p _ := by
    simpa [trivialOneRoundAlg, viewOf_apply] using
      hσ.nonByz_honest_of_zero (u := []) (by simp) (by simpa using hp₀) p
  agreement σ B D hσ p hp q hq := by
    classical
    by_cases hp₀ : p₀ ∈ B
    · have hpq : p = q := by
        by_contra hne
        have hsub : ({p₀, p, q} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
        have hp₀p : p₀ ≠ p := fun h ↦ hp (h ▸ hp₀)
        have hp₀q : p₀ ≠ q := fun h ↦ hq (h ▸ hp₀)
        have hcard : ({p₀, p, q} : Finset P).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hne
          · simp [hp₀p, hp₀q]
        have hle := Finset.card_le_card hsub
        rw [hcard, Finset.card_univ] at hle
        omega
      subst hpq
      rfl
    · have hp1 := hσ.nonByz_honest_of_zero (u := []) (by simp) (by simpa using hp₀) p
      have hq1 := hσ.nonByz_honest_of_zero (u := []) (by simp) (by simpa using hp₀) q
      simpa [trivialOneRoundAlg, viewOf_apply] using hp1.trans hq1.symm

end ZeroPartial

/-! ### Lamport–Shostak–Pease `OM(b)` on full-information views -/

section OralMessages

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Extensionality for `omResolve`: depends only on `val` at suffixes of length `≤ w.length + r`
extending `w`. -/
theorem omResolve_congr {bot : V} {p₀ p : P} {val₁ val₂ : List P → V} :
    ∀ {r : ℕ} {w : List P},
      (∀ u : List P, u.length ≤ w.length + r → val₁ u = val₂ u) →
      omResolve bot p₀ p val₁ r w = omResolve bot p₀ p val₂ r w
  | 0, w, h => by
    rw [omResolve_zero, omResolve_zero]
    exact h w (by omega)
  | r + 1, w, h => by
    rw [omResolve_succ, omResolve_succ]
    refine strictMajorityOn_congr fun l _ ↦ ?_
    by_cases hlp : l = p
    · subst hlp
      simp only [↓reduceIte]
      exact h w (by omega)
    · simp only [hlp, ↓reduceIte]
      exact omResolve_congr fun u hu ↦ h u (by simp at hu; omega)

private lemma card_univ_sdiff_insert_ge (p₀ : P) (w : List P) :
    Fintype.card P ≤ (Finset.univ \ insert p₀ w.toFinset).card + w.length + 1 := by
  have h1 : (insert p₀ w.toFinset).card ≤ w.length + 1 := by
    have h2 := Finset.card_insert_le p₀ w.toFinset
    have h3 := List.toFinset_card_le w
    omega
  have h4 : (Finset.univ \ insert p₀ w.toFinset).card =
      Fintype.card P - (insert p₀ w.toFinset).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

/-- **Lamport's Lemma 1**: in an `(n, 0, 0, b)`-scenario `σ`, if `lastProc p₀ w ∉ B`,
`w.length + r < k`, and `2 * B.card + w.length + r < n`, then `omResolve` at `(r, w)` evaluates to
`σ w` for any process `p` whose view matches `σ` through depth `w.length + r`. -/
theorem omResolve_eq_of_notMem {bot : V} {p₀ p : P} {b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ 0 0 b k B D σ) {val : List P → V} :
    ∀ {r : ℕ} {w : List P},
      w.length + r < k →
      2 * B.card + w.length + r < Fintype.card P →
      lastProc p₀ w ∉ B →
      (∀ u : List P, u.length ≤ w.length + r → val u = σ (u ++ [p])) →
      omResolve bot p₀ p val r w = σ w
  | 0, w, hlen, _, hwB, hval => by
    rw [omResolve_zero, hval w (by omega)]
    exact hσ.nonByz_honest_of_zero (by omega) hwB p
  | r + 1, w, hlen, hcard, hwB, hval => by
    rw [omResolve_succ]
    refine strictMajorityOn_eq_of_bad (bad := B) ?_ ?_
    · intro l hl hlB
      by_cases hlp : l = p
      · subst hlp
        simp only [↓reduceIte]
        rw [hval w (by omega)]
        exact hσ.nonByz_honest_of_zero (by omega) hwB l
      · simp only [hlp, ↓reduceIte]
        have hrec := omResolve_eq_of_notMem (bot := bot) hσ (r := r) (w := w ++ [l])
          (by simp; omega) (by simp; omega) (by simpa using hlB)
          (fun u hu ↦ hval u (by simp at hu; omega))
        rw [hrec]
        exact hσ.nonByz_honest_of_zero (by omega) hwB l
    · have hS := card_univ_sdiff_insert_ge p₀ w
      have hcap : ((Finset.univ \ insert p₀ w.toFinset) ∩ B).card ≤ B.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega

private lemma card_sdiff_insert_append_lt {B : Finset P} {p₀ l : P} {w : List P}
    (hl : l ∈ Finset.univ \ insert p₀ w.toFinset) (hlB : l ∈ B) :
    (B \ insert p₀ (w ++ [l]).toFinset).card + 1 = (B \ insert p₀ w.toFinset).card := by
  have hlnot : l ∉ insert p₀ w.toFinset := (Finset.mem_sdiff.mp hl).2
  have hmem : l ∈ B \ insert p₀ w.toFinset := Finset.mem_sdiff.mpr ⟨hlB, hlnot⟩
  have heq : B \ insert p₀ (w ++ [l]).toFinset = (B \ insert p₀ w.toFinset).erase l := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, List.mem_append,
      List.mem_singleton, Finset.mem_erase, not_or]
    tauto
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ (B \ insert p₀ w.toFinset).card := Finset.one_le_card.mpr ⟨l, hmem⟩
  omega

/-- **Lamport's Theorem 1 (Agreement)**: in an `(n, 0, 0, b)`-scenario `σ`, any two non-Byzantine
processes `p, q ∉ B` compute the same `omResolve` value at `(r, w)` whenever `w.length + r < k`,
`2 * B.card + w.length + r < n`, and `lastProc p₀ w ∈ B → (B \ insert p₀ w.toFinset).card < r`. -/
theorem omResolve_eq_omResolve {bot : V} {p₀ p q : P} {b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ 0 0 b k B D σ)
    (hpB : p ∉ B) (hqB : q ∉ B) {valP valQ : List P → V} :
    ∀ {r : ℕ} {w : List P},
      w.length + r < k →
      2 * B.card + w.length + r < Fintype.card P →
      (lastProc p₀ w ∈ B → (B \ insert p₀ w.toFinset).card < r) →
      (∀ u : List P, u.length ≤ w.length + r → valP u = σ (u ++ [p])) →
      (∀ u : List P, u.length ≤ w.length + r → valQ u = σ (u ++ [q])) →
      omResolve bot p₀ p valP r w = omResolve bot p₀ q valQ r w
  | 0, w, hlen, hcard, hrem, hvalP, hvalQ => by
    have hwB : lastProc p₀ w ∉ B := fun hw ↦ Nat.not_lt_zero _ (hrem hw)
    rw [omResolve_eq_of_notMem hσ hlen hcard hwB hvalP,
      omResolve_eq_of_notMem hσ hlen hcard hwB hvalQ]
  | r + 1, w, hlen, hcard, hrem, hvalP, hvalQ => by
    by_cases hwB : lastProc p₀ w ∈ B
    · have hrem' : (B \ insert p₀ w.toFinset).card < r + 1 := hrem hwB
      rw [omResolve_succ, omResolve_succ]
      refine strictMajorityOn_congr fun l hl ↦ ?_
      by_cases hlp : l = p
      · subst hlp
        by_cases hpq : l = q
        · subst hpq
          simp only [↓reduceIte]
          rw [hvalP w (by omega), hvalQ w (by omega)]
        · simp only [↓reduceIte, hpq]
          rw [hvalP w (by omega)]
          exact (omResolve_eq_of_notMem hσ (r := r) (w := w ++ [l]) (by simp; omega)
            (by simp; omega) (by simpa using hpB)
            (fun u hu ↦ hvalQ u (by simp at hu; omega))).symm
      · by_cases hlq : l = q
        · subst hlq
          simp only [hlp, ↓reduceIte]
          rw [hvalQ w (by omega)]
          exact omResolve_eq_of_notMem hσ (r := r) (w := w ++ [l]) (by simp; omega)
            (by simp; omega) (by simpa using hqB)
            (fun u hu ↦ hvalP u (by simp at hu; omega))
        · simp only [hlp, hlq, ↓reduceIte]
          by_cases hlB : l ∈ B
          · have hdrop := card_sdiff_insert_append_lt hl hlB
            exact omResolve_eq_omResolve hσ hpB hqB (r := r) (w := w ++ [l])
              (by simp; omega) (by simp; omega) (fun _ ↦ by omega)
              (fun u hu ↦ hvalP u (by simp at hu; omega))
              (fun u hu ↦ hvalQ u (by simp at hu; omega))
          · rw [omResolve_eq_of_notMem hσ (r := r) (w := w ++ [l]) (by simp; omega)
              (by simp; omega) (by simpa using hlB)
              (fun u hu ↦ hvalP u (by simp at hu; omega)),
              omResolve_eq_of_notMem hσ (r := r) (w := w ++ [l]) (by simp; omega)
              (by simp; omega) (by simpa using hlB)
              (fun u hu ↦ hvalQ u (by simp at hu; omega))]
    · rw [omResolve_eq_of_notMem hσ hlen hcard hwB hvalP,
        omResolve_eq_of_notMem hσ hlen hcard hwB hvalQ]

/-- Depth invariance of `omResolve`: whenever `r₁ ≤ r₂` and `r₁` already strictly exceeds the
number of remaining Byzantine processes when `lastProc p₀ w ∈ B`, running `OM` to depth `r₁`
agrees with running `OM` to depth `r₂` (used for early decision in `EarlyDecision.lean`). -/
theorem omResolve_eq_of_le {bot : V} {p₀ p : P} {b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ 0 0 b k B D σ) {val : List P → V} :
    ∀ {r₁ r₂ : ℕ} {w : List P},
      r₁ ≤ r₂ →
      w.length + r₂ < k →
      2 * B.card + w.length + r₂ < Fintype.card P →
      (lastProc p₀ w ∈ B → (B \ insert p₀ w.toFinset).card < r₁) →
      (∀ u : List P, u.length ≤ w.length + r₂ → val u = σ (u ++ [p])) →
      omResolve bot p₀ p val r₁ w = omResolve bot p₀ p val r₂ w
  | 0, r₂, w, _, hlen, hcard, hrem, hval => by
    have hwB : lastProc p₀ w ∉ B := fun hw ↦ Nat.not_lt_zero _ (hrem hw)
    rw [omResolve_eq_of_notMem hσ (r := 0) (by omega) (by omega) hwB
      (fun u hu ↦ hval u (by omega)),
      omResolve_eq_of_notMem hσ (r := r₂) hlen hcard hwB hval]
  | r₁ + 1, 0, _, hle, _, _, _, _ => by omega
  | r₁ + 1, r₂ + 1, w, hle, hlen, hcard, hrem, hval => by
    by_cases hwB : lastProc p₀ w ∈ B
    · have hrem' : (B \ insert p₀ w.toFinset).card < r₁ + 1 := hrem hwB
      rw [omResolve_succ, omResolve_succ]
      refine strictMajorityOn_congr fun l hl ↦ ?_
      by_cases hlp : l = p
      · simp [hlp]
      · simp only [hlp, ↓reduceIte]
        by_cases hlB : l ∈ B
        · have hdrop := card_sdiff_insert_append_lt hl hlB
          exact omResolve_eq_of_le hσ (r₁ := r₁) (r₂ := r₂) (w := w ++ [l])
            (by omega) (by simp; omega) (by simp; omega) (fun _ ↦ by omega)
            (fun u hu ↦ hval u (by simp at hu; omega))
        · rw [omResolve_eq_of_notMem hσ (r := r₁) (w := w ++ [l]) (by simp; omega)
            (by simp; omega) (by simpa using hlB)
            (fun u hu ↦ hval u (by simp at hu; omega)),
            omResolve_eq_of_notMem hσ (r := r₂) (w := w ++ [l]) (by simp; omega)
            (by simp; omega) (by simpa using hlB)
            (fun u hu ↦ hval u (by simp at hu; omega))]
    · rw [omResolve_eq_of_notMem hσ (r := r₁ + 1) (by omega) (by omega) hwB
        (fun u hu ↦ hval u (by omega)),
        omResolve_eq_of_notMem hσ (r := r₂ + 1) hlen hcard hwB hval]

/-- **Lamport–Shostak–Pease `OM(b)` solves Byzantine agreement** for any `(n, 0, 0, b)`-system
with `3 * b < n` in `b + 1` rounds. -/
theorem solvesBA_omAlg {bot : V} {p₀ : P} {b : ℕ} (hn : 3 * b < Fintype.card P) :
    SolvesBA p₀ 0 0 b (b + 1) (omAlg bot p₀ b) where
  validity σ B D hσ hp₀ p _ := by
    rw [omAlg_eq]
    have hB := hσ.card_B
    exact omResolve_eq_of_notMem hσ (r := b) (w := []) (by simp) (by simp; omega)
      (by simpa using hp₀)
      (fun u hu ↦ by simp at hu; simp [viewOf_apply, Nat.lt_succ_of_le hu])
  agreement σ B D hσ p hpB q hqB := by
    rw [omAlg_eq, omAlg_eq]
    have hB := hσ.card_B
    refine omResolve_eq_omResolve hσ hpB hqB (r := b) (w := []) (by simp) (by simp; omega) ?_
      (fun u hu ↦ by simp at hu; simp [viewOf_apply, Nat.lt_succ_of_le hu])
      (fun u hu ↦ by simp at hu; simp [viewOf_apply, Nat.lt_succ_of_le hu])
    intro hp₀B
    have hp₀B' : p₀ ∈ B := by simpa using hp₀B
    have hdiff : B \ insert p₀ ([] : List P).toFinset = B.erase p₀ := by
      ext x; simp [and_comm]
    rw [hdiff, Finset.card_erase_of_mem hp₀B']
    have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨p₀, hp₀B'⟩
    omega

end OralMessages

/-! ### Sound 3-round-per-macro-round compiler using `LM₃` (`3(b + 1)` rounds) -/

private lemma lastProc_cons_eq {P : Type*} {x a : P} {rest : List P} :
    lastProc x (a :: rest) = lastProc a rest :=
  lastProc_cons x a rest

section MacroLM3

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Recursive suffix evaluator for the `3`-round-per-macro-round `LM₃` scenario compiler:
each macro-round step `r :: rest` applies `lm3Step` across two intermediate relays `q₁, q₂`
before delivering to `r`. -/
noncomputable def macroSuffixLM3 (bot : V) (m b : ℕ) (p₀ : P) (σ : Scenario P V) :
    List P → List P → V
  | pref, [] => σ pref
  | pref, r :: rest =>
      lm3Step bot m b (lastProc p₀ pref) fun q₁ q₂ ↦
        macroSuffixLM3 bot m b p₀ σ (pref ++ [q₁, q₂, r]) rest

/-- The compiled macro-scenario `macroScenarioLM3 bot m b p₀ σ` induced by `LM₃`. -/
noncomputable def macroScenarioLM3 (bot : V) (m b : ℕ) (p₀ : P) (σ : Scenario P V) :
    Scenario P V :=
  fun u ↦ macroSuffixLM3 bot m b p₀ σ [] u

/-- Helper computing the `k`-round macro-view of process `p` purely from its `K`-round physical
view `v` (with `K ≥ 3 * k`). -/
noncomputable def macroViewAuxLM3 (bot : V) (m b : ℕ) (p₀ : P) {K : ℕ} (v : View P V K) :
    (pref u : List P) → pref.length + 3 * u.length + 2 < K → V
  | pref, [], h =>
      lm3Step bot m b (lastProc p₀ pref) fun q₁ q₂ ↦
        v (pref ++ [q₁, q₂]) (by simp at h ⊢; omega)
  | pref, a :: rest, h =>
      lm3Step bot m b (lastProc p₀ pref) fun q₁ q₂ ↦
        macroViewAuxLM3 bot m b p₀ v (pref ++ [q₁, q₂, a]) rest (by simp at h ⊢; omega)

/-- The `k`-round `LM₃` macro-view extracted from a `3 * k`-round physical view `v`. -/
noncomputable def macroViewLM3 (bot : V) (m b : ℕ) (p₀ : P) {k : ℕ}
    (v : View P V (3 * k)) : View P V k :=
  fun u hu ↦ macroViewAuxLM3 bot m b p₀ v [] u (by simp; omega)

private lemma macroSuffixLM3_honest {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (3 * k) B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    ∀ (u pref : List P) (r : P),
      pref.length + 3 * (u.length + 1) ≤ 3 * k →
      lastProc (lastProc p₀ pref) u ∉ B →
      macroSuffixLM3 bot m b p₀ σ pref (u ++ [r]) = macroSuffixLM3 bot m b p₀ σ pref u
  | [], pref, r, hlen, hB => by
    simp only [List.nil_append, macroSuffixLM3]
    exact lemma_lm3_step_valid hσ hn hn2 (by simp at hlen; omega) (by simpa using hB) r
  | a :: rest, pref, r, hlen, hB => by
    simp only [List.cons_append, macroSuffixLM3]
    refine lemma_lm3_congr fun q₁ _ q₂ _ ↦ ?_
    have hB' : lastProc (lastProc p₀ (pref ++ [q₁, q₂, a])) rest ∉ B := by
      rw [lastProc_cons_eq] at hB
      simpa using hB
    exact macroSuffixLM3_honest hσ hn hn2 rest (pref ++ [q₁, q₂, a]) r
      (by simp at hlen ⊢; omega) hB'

private lemma macroViewAuxLM3_viewOf {bot : V} {m b K : ℕ} {p₀ p : P} {σ : Scenario P V} :
    ∀ (u pref : List P) (h : pref.length + 3 * u.length + 2 < K),
      macroViewAuxLM3 bot m b p₀ (viewOf σ K p) pref u h =
        macroSuffixLM3 bot m b p₀ σ pref (u ++ [p])
  | [], pref, h => by
    simp only [List.nil_append, macroViewAuxLM3, macroSuffixLM3, viewOf_apply]
    refine lemma_lm3_congr fun q₁ _ q₂ _ ↦ ?_
    simp [List.append_assoc]
  | a :: rest, pref, h => by
    simp only [List.cons_append, macroViewAuxLM3, macroSuffixLM3]
    refine lemma_lm3_congr fun q₁ _ q₂ _ ↦ ?_
    exact macroViewAuxLM3_viewOf rest (pref ++ [q₁, q₂, a]) (by simp at h ⊢; omega)

private lemma macroViewAuxLM3_restrictView {bot : V} {m b K₁ K₂ : ℕ} {p₀ : P}
    (hK : K₁ ≤ K₂) (v : View P V K₂) :
    ∀ (u pref : List P) (h : pref.length + 3 * u.length + 2 < K₁),
      macroViewAuxLM3 bot m b p₀ (restrictView hK v) pref u h =
        macroViewAuxLM3 bot m b p₀ v pref u (lt_of_lt_of_le h hK)
  | [], pref, h => by
    simp only [macroViewAuxLM3, restrictView_apply]
  | a :: rest, pref, h => by
    simp only [macroViewAuxLM3]
    refine lemma_lm3_congr fun q₁ _ q₂ _ ↦ ?_
    exact macroViewAuxLM3_restrictView hK v rest (pref ++ [q₁, q₂, a]) (by simp at h ⊢; omega)

/-- `macroScenarioLM3` compiles any `3 * k`-round `(n, m, d, b)`-scenario into a `k`-round
`(n, 0, 0, b)`-scenario with the **same** Byzantine set `B` and the same transmitter initial value
`σ []`. -/
theorem macroScenarioLM3_admissible {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (3 * k) B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    IsScenarioWith p₀ 0 0 b k B ∅ (macroScenarioLM3 bot m b p₀ σ) := by
  refine ⟨Finset.disjoint_empty_right B, hσ.card_B, by simp, ?_, fun _ h ↦ by simp at h⟩
  intro u hu hpB _ r
  exact macroSuffixLM3_honest hσ hn hn2 u [] r (by simp; omega) (by simpa using hpB)

/-- Root value preservation: `macroScenarioLM3 bot m b p₀ σ [] = σ []`. -/
@[simp] theorem macroScenarioLM3_nil {bot : V} {m b : ℕ} {p₀ : P} {σ : Scenario P V} :
    macroScenarioLM3 bot m b p₀ σ [] = σ [] := by
  simp [macroScenarioLM3, macroSuffixLM3]

/-- View-locality of `macroViewLM3`: `macroViewLM3` of process `p`'s `3 * k`-round view equals
`p`'s `k`-round view of `macroScenarioLM3`. -/
theorem macroViewLM3_viewOf {bot : V} {m b k : ℕ} {p₀ p : P} {σ : Scenario P V} :
    macroViewLM3 bot m b p₀ (viewOf σ (3 * k) p) =
      viewOf (macroScenarioLM3 bot m b p₀ σ) k p := by
  funext u hu
  exact macroViewAuxLM3_viewOf u [] (by simp; omega)

/-- Prefix compatibility of `macroViewLM3` with `restrictView` (used for early decision). -/
theorem macroViewLM3_restrictView {bot : V} {m b k₁ k₂ : ℕ} {p₀ : P}
    (hk : k₁ ≤ k₂) (v : View P V (3 * k₂)) :
    macroViewLM3 bot m b p₀ (restrictView (by omega : 3 * k₁ ≤ 3 * k₂) v) =
      restrictView hk (macroViewLM3 bot m b p₀ v) := by
  funext u hu
  exact macroViewAuxLM3_restrictView (by omega : 3 * k₁ ≤ 3 * k₂) v u [] (by simp; omega)

/-- Sound `3(b + 1)`-round Byzantine agreement algorithm `OM(b) ∘ macroViewLM3` achieving the tight
resilience threshold `n > max {2m + d, 2d + m, b} + 2b`. -/
noncomputable def macroAlgLM3 (bot : V) (m b : ℕ) (p₀ : P) : Algorithm P V (3 * (b + 1)) :=
  fun p v ↦ omAlg bot p₀ b p (macroViewLM3 bot m b p₀ v)

/-- **Sound Resilience Upper Bound (3(b + 1) rounds)**: whenever
`n > max {2m + d, 2d + m, b} + 2b` and `n ≥ 2`, `macroAlgLM3` solves Byzantine agreement for the
`(n, m, d, b)`-system in `3(b + 1)` rounds. -/
theorem solvesBA_macroAlgLM3 {bot : V} {p₀ : P} {m d b : ℕ}
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    SolvesBA p₀ m d b (3 * (b + 1)) (macroAlgLM3 bot m b p₀) := by
  have h3b : 3 * b < Fintype.card P := (resilienceBound_lt_iff.mp hn).2.2
  have hom := solvesBA_omAlg (bot := bot) (p₀ := p₀) h3b
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p hpB
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    simpa [macroAlgLM3, macroViewLM3_viewOf, macroScenarioLM3_nil] using
      hom.validity (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ hp₀ p hpB
  · intro σ B D hσ p hpB q hqB
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    simpa [macroAlgLM3, macroViewLM3_viewOf] using
      hom.agreement (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ p hpB q hqB

end MacroLM3

/-- Sufficiency direction of Theorem 2 (`thm-bound`): for any `n > resilienceBound m d b` (even
including `n = 1` when `m = d = b = 0`), Byzantine agreement is solvable in `(n, m, d, b)`. -/
theorem solvableBA_of_resilienceBound_lt {P V : Type*} [Fintype P] {p₀ : P} {m d b : ℕ}
    [Nonempty V] (hn : resilienceBound m d b < Fintype.card P) :
    SolvableBA P V p₀ m d b := by
  classical
  obtain ⟨bot⟩ := ‹Nonempty V›
  by_cases hn2 : 2 ≤ Fintype.card P
  · exact ⟨3 * (b + 1), macroAlgLM3 bot m b p₀, solvesBA_macroAlgLM3 hn hn2⟩
  · have h3b : 3 * b < Fintype.card P := (resilienceBound_lt_iff.mp hn).2.2
    have h2md : 2 * m + d + 2 * b < Fintype.card P := (resilienceBound_lt_iff.mp hn).1
    have hm0 : m = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hm0 hb0
    refine ⟨1, trivialOneRoundAlg, ?_⟩
    have htriv := solvesBA_trivialOneRound_of_card_le_two (P := P) (V := V) (p₀ := p₀) (b := 0)
      (by omega)
    refine ⟨?_, ?_⟩
    · intro σ B D hσ hp₀ p hpB
      exact htriv.validity σ B ∅ hσ.toZeroPartial_of_m_eq_zero hp₀ p hpB
    · intro σ B D hσ p hpB q hqB
      exact htriv.agreement σ B ∅ hσ.toZeroPartial_of_m_eq_zero p hpB q hqB

/-! ### Sound 2-round-per-macro-round compiler using `LM₂` (`2(b + 1)` rounds) -/

section MacroLM2

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Recursive suffix evaluator for the `2`-round-per-macro-round `LM₂` scenario compiler:
each macro-round step `r :: rest` applies `lm2Step` across one intermediate relay `q₁`. -/
noncomputable def macroSuffixLM2 (bot : V) (p₀ : P) (σ : Scenario P V) :
    List P → List P → V
  | pref, [] => σ pref
  | pref, r :: rest =>
      lm2Step bot (lastProc p₀ pref) fun q₁ ↦
        macroSuffixLM2 bot p₀ σ (pref ++ [q₁, r]) rest

/-- The compiled macro-scenario `macroScenarioLM2 bot p₀ σ` induced by `LM₂`. -/
noncomputable def macroScenarioLM2 (bot : V) (p₀ : P) (σ : Scenario P V) : Scenario P V :=
  fun u ↦ macroSuffixLM2 bot p₀ σ [] u

/-- Helper computing the `k`-round `LM₂` macro-view of process `p` purely from its `K`-round
physical view `v` (with `K ≥ 2 * k`). -/
noncomputable def macroViewAuxLM2 (bot : V) (p₀ : P) {K : ℕ} (v : View P V K) :
    (pref u : List P) → pref.length + 2 * u.length + 1 < K → V
  | pref, [], h =>
      lm2Step bot (lastProc p₀ pref) fun q₁ ↦
        v (pref ++ [q₁]) (by simp at h ⊢; omega)
  | pref, a :: rest, h =>
      lm2Step bot (lastProc p₀ pref) fun q₁ ↦
        macroViewAuxLM2 bot p₀ v (pref ++ [q₁, a]) rest (by simp at h ⊢; omega)

/-- The `k`-round `LM₂` macro-view extracted from a `2 * k`-round physical view `v`. -/
noncomputable def macroViewLM2 (bot : V) (p₀ : P) {k : ℕ} (v : View P V (2 * k)) : View P V k :=
  fun u hu ↦ macroViewAuxLM2 bot p₀ v [] u (by simp; omega)

private lemma macroSuffixLM2_honest {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (2 * k) B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hn2 : 2 * b + 1 < Fintype.card P) :
    ∀ (u pref : List P) (r : P),
      pref.length + 2 * (u.length + 1) ≤ 2 * k →
      lastProc (lastProc p₀ pref) u ∉ B →
      macroSuffixLM2 bot p₀ σ pref (u ++ [r]) = macroSuffixLM2 bot p₀ σ pref u
  | [], pref, r, hlen, hB => by
    simp only [List.nil_append, macroSuffixLM2]
    exact lemma_lm2_step_valid hσ hn1 hn2 (by simp at hlen; omega) (by simpa using hB) r
  | a :: rest, pref, r, hlen, hB => by
    simp only [List.cons_append, macroSuffixLM2]
    refine lemma_lm2_congr fun q₁ _ ↦ ?_
    have hB' : lastProc (lastProc p₀ (pref ++ [q₁, a])) rest ∉ B := by
      rw [lastProc_cons_eq] at hB
      simpa using hB
    exact macroSuffixLM2_honest hσ hn1 hn2 rest (pref ++ [q₁, a]) r
      (by simp at hlen ⊢; omega) hB'

private lemma macroViewAuxLM2_viewOf {bot : V} {K : ℕ} {p₀ p : P} {σ : Scenario P V} :
    ∀ (u pref : List P) (h : pref.length + 2 * u.length + 1 < K),
      macroViewAuxLM2 bot p₀ (viewOf σ K p) pref u h =
        macroSuffixLM2 bot p₀ σ pref (u ++ [p])
  | [], pref, h => by
    simp only [List.nil_append, macroViewAuxLM2, macroSuffixLM2, viewOf_apply]
    refine lemma_lm2_congr fun q₁ _ ↦ ?_
    simp [List.append_assoc]
  | a :: rest, pref, h => by
    simp only [List.cons_append, macroViewAuxLM2, macroSuffixLM2]
    refine lemma_lm2_congr fun q₁ _ ↦ ?_
    exact macroViewAuxLM2_viewOf rest (pref ++ [q₁, a]) (by simp at h ⊢; omega)

private lemma macroViewAuxLM2_restrictView {bot : V} {K₁ K₂ : ℕ} {p₀ : P}
    (hK : K₁ ≤ K₂) (v : View P V K₂) :
    ∀ (u pref : List P) (h : pref.length + 2 * u.length + 1 < K₁),
      macroViewAuxLM2 bot p₀ (restrictView hK v) pref u h =
        macroViewAuxLM2 bot p₀ v pref u (lt_of_lt_of_le h hK)
  | [], pref, h => by
    simp only [macroViewAuxLM2, restrictView_apply]
  | a :: rest, pref, h => by
    simp only [macroViewAuxLM2]
    refine lemma_lm2_congr fun q₁ _ ↦ ?_
    exact macroViewAuxLM2_restrictView hK v rest (pref ++ [q₁, a]) (by simp at h ⊢; omega)

/-- `macroScenarioLM2` compiles any `2 * k`-round `(n, m, d, b)`-scenario into a `k`-round
`(n, 0, 0, b)`-scenario with the **same** Byzantine set `B` and the same root value `σ []`. -/
theorem macroScenarioLM2_admissible {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b (2 * k) B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hn2 : 2 * b + 1 < Fintype.card P) :
    IsScenarioWith p₀ 0 0 b k B ∅ (macroScenarioLM2 bot p₀ σ) := by
  refine ⟨Finset.disjoint_empty_right B, hσ.card_B, by simp, ?_, fun _ h ↦ by simp at h⟩
  intro u hu hpB _ r
  exact macroSuffixLM2_honest hσ hn1 hn2 u [] r (by simp; omega) (by simpa using hpB)

/-- Root value preservation: `macroScenarioLM2 bot p₀ σ [] = σ []`. -/
@[simp] theorem macroScenarioLM2_nil {bot : V} {p₀ : P} {σ : Scenario P V} :
    macroScenarioLM2 bot p₀ σ [] = σ [] := by
  simp [macroScenarioLM2, macroSuffixLM2]

/-- View-locality of `macroViewLM2`. -/
theorem macroViewLM2_viewOf {bot : V} {k : ℕ} {p₀ p : P} {σ : Scenario P V} :
    macroViewLM2 bot p₀ (viewOf σ (2 * k) p) =
      viewOf (macroScenarioLM2 bot p₀ σ) k p := by
  funext u hu
  exact macroViewAuxLM2_viewOf u [] (by simp; omega)

/-- Prefix compatibility of `macroViewLM2` with `restrictView` (used for early decision). -/
theorem macroViewLM2_restrictView {bot : V} {k₁ k₂ : ℕ} {p₀ : P}
    (hk : k₁ ≤ k₂) (v : View P V (2 * k₂)) :
    macroViewLM2 bot p₀ (restrictView (by omega : 2 * k₁ ≤ 2 * k₂) v) =
      restrictView hk (macroViewLM2 bot p₀ v) := by
  funext u hu
  exact macroViewAuxLM2_restrictView (by omega : 2 * k₁ ≤ 2 * k₂) v u [] (by simp; omega)

/-- Sound `2(b + 1)`-round Byzantine agreement algorithm `OM(b) ∘ macroViewLM2` under
`n ≥ max {2m + 2d, b + 1} + 2b` (and `n ≥ 2`). -/
noncomputable def macroAlgLM2 (bot : V) (b : ℕ) (p₀ : P) : Algorithm P V (2 * (b + 1)) :=
  fun p v ↦ omAlg bot p₀ b p (macroViewLM2 bot p₀ v)

/-- **Sound Fast Upper Bound (`2(b + 1)` rounds)**: whenever `fastRoundBound m d b ≤ n` and
`2 ≤ n`, `macroAlgLM2` solves Byzantine agreement for the `(n, m, d, b)`-system in `2(b + 1)`
rounds. In particular for `b = 0`, this achieves the optimal `2` rounds matching Lemma 7
(`not_solvesBA_two_rounds_zero_byz`). -/
theorem solvesBA_macroAlgLM2 {bot : V} {p₀ : P} {m d b : ℕ}
    (hn : fastRoundBound m d b ≤ Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    SolvesBA p₀ m d b (2 * (b + 1)) (macroAlgLM2 bot b p₀) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have h2b1 : 2 * b + 1 < Fintype.card P := by omega
  have h3b : 3 * b < Fintype.card P := by omega
  have hom := solvesBA_omAlg (bot := bot) (p₀ := p₀) h3b
  refine ⟨?_, ?_⟩
  · intro σ B D hσ hp₀ p hpB
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    simpa [macroAlgLM2, macroViewLM2_viewOf, macroScenarioLM2_nil] using
      hom.validity (macroScenarioLM2 bot p₀ σ) B ∅ hτ hp₀ p hpB
  · intro σ B D hσ p hpB q hqB
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    simpa [macroAlgLM2, macroViewLM2_viewOf] using
      hom.agreement (macroScenarioLM2 bot p₀ σ) B ∅ hτ p hpB q hqB

end MacroLM2

end Papers.arxiv_1511_08232
