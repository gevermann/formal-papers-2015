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

public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Liveness
public import Papers.arxiv_1511_08232.ResilienceBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Eventually Synchronous Static `(n, m, d, b)`-Systems (Appendix D: `sec-esyn`)

Formalizes Appendix D (`sec-esyn`, `main.tex:1247-1362`) of Wang, Delporte-Gallet, Fauconnier,
Guerraoui, and Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), building
directly on `CslibFrontier.Computability.Distributed.PartialSynchrony.{Basic,Liveness}` under
standard Lean axioms:

* **Case-1 off-by-one witness for `RB₂` (`rb2Literal_hangs_counterexample`)**: Algorithm 7
  (`algo-rb2`, `main.tex:1276`) literally writes *"more than `n - m - d - b`"* (`>`), which hangs
  when `B`, `D`, and `T(p₀)` are disjoint of sizes `b`, `m`, `d` (witnessed on `(6, 1, 1, 1)`),
  whereas its proof (`main.tex:1291-1294`) uses `≥ n - m - d - b`.
* **Repaired `RB₂` (`rb2`, `rb2_safety`, `rb2_liveness`)** and **`RB₃` (`rb3`, `rb3_safety`,
  `rb3_liveness`)**: unconditional pre-GST safety (under arbitrary message omissions) and post-GST
  liveness for `n ≥ 2m + 2d + 2b` (`RB₂`) and `n > max {2m + d, 2d + m, b} + 2b` (`RB₃`).
* **Static partial-synchrony consensus model (`staticPartialSyncState`, `IsStaticGST`,
  `SolvesStaticPartialSync`)** extending `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol`,
  together with the `3`-subround compiler `compileRB3` reducing any pure-Byzantine partial-synchrony
  protocol to a static `(n, m, d, b)`-system.
* **Sufficiency via `CslibFrontier` (`exists_solvesStaticPartialSync_of_resilienceBound_lt`)**:
  compiles `Cslib.Distributed.PartialSynchrony.byzQuorumProtocol` through `rb3` and invokes
  `Cslib.Distributed.PartialSynchrony.solvesByzantinePartialSync_byzQuorumProtocol` to solve
  eventually synchronous consensus whenever `n > max {2m + d, 2d + m, b} + 2b` (`m, d ≥ 1`).
* **Necessity and Appendix D characterization (`not_solvesStaticPartialSync_of_le_three_b`,
  `solvableStaticRB_iff`, `appendixD_static_esyn_iff`)**: pairs
  `Cslib.Distributed.PartialSynchrony.not_solvesByzantinePartialSync` (`n > 3b`) with static
  Lemmas 3–4 (`ResilienceBounds.lean`) for reliable broadcast (`n > max {2m + d, 2d + m} + 2b`),
  and notes (`not_singleTransmitter_esyn_of_pos_b`) why unknown-`GST` single-transmitter validity
  requires multi-source PBFT/DLS validity.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset Cslib.Distributed.PartialSynchrony

/-! ### Threshold voting on optional (possibly omitted) messages -/

section OptionalThreshold

variable {α V : Type*} [DecidableEq V]

/-- Returns `some v` if `v` is the unique value in `V` occurring at least `thresh` times as
`some v` among `{g x : x ∈ s}`, and `none` otherwise. -/
noncomputable def uniqueAtLeastSomeOn (s : Finset α) (g : α → Option V) (thresh : ℕ) : Option V :=
  by
  classical
  exact if h : ∃! v : V, thresh ≤ (s.filter fun x ↦ g x = some v).card then
    some h.choose
  else
    none

/-- If `uniqueAtLeastSomeOn s g thresh = some v`, then `some v` occurs at least `thresh` times. -/
theorem le_card_of_uniqueAtLeastSomeOn_eq_some {s : Finset α} {g : α → Option V}
    {thresh : ℕ} {v : V} (h : uniqueAtLeastSomeOn s g thresh = some v) :
    thresh ≤ (s.filter fun x ↦ g x = some v).card := by
  unfold uniqueAtLeastSomeOn at h
  split_ifs at h with hex
  have hEq : hex.choose = v := Option.some.inj h
  simpa [hEq] using hex.choose_spec.1

/-- If `some v` occurs at least `thresh` times and no other `w ≠ v` occurs `thresh` times, then
`uniqueAtLeastSomeOn s g thresh = some v`. -/
theorem uniqueAtLeastSomeOn_eq_some {s : Finset α} {g : α → Option V} {thresh : ℕ} {v : V}
    (hv : thresh ≤ (s.filter fun x ↦ g x = some v).card)
    (huniq : ∀ w : V, thresh ≤ (s.filter fun x ↦ g x = some w).card → w = v) :
    uniqueAtLeastSomeOn s g thresh = some v := by
  unfold uniqueAtLeastSomeOn
  split_ifs with hex
  · exact congrArg some (huniq hex.choose hex.choose_spec.1)
  · exact absurd ⟨v, hv, huniq⟩ hex

/-- If no value meets `thresh`, `uniqueAtLeastSomeOn` returns `none`. -/
theorem uniqueAtLeastSomeOn_eq_none_of_lt {s : Finset α} {g : α → Option V} {thresh : ℕ}
    (h : ∀ v : V, (s.filter fun x ↦ g x = some v).card < thresh) :
    uniqueAtLeastSomeOn s g thresh = none := by
  unfold uniqueAtLeastSomeOn
  split_ifs with hex
  · exact absurd hex.choose_spec.1 (not_le.mpr (h hex.choose))
  · rfl

end OptionalThreshold

/-! ### Algorithms `RB₂` (Algorithm 7) and `RB₃` (Algorithm 8) -/

section ReliableBroadcast

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Literal `RB₂` from Algorithm 7 (`algo-rb2`, `main.tex:1276`), waiting for **strictly more than**
`n - m - d - b` identical values (`thresh = n - m - d - b + 1`). -/
noncomputable def rb2Literal (m d b : ℕ) (p₀ : P) (g : P → Option V) : Option V :=
  uniqueAtLeastSomeOn (Finset.univ.erase p₀) g (Fintype.card P - m - d - b + 1)

/-- Repaired `RB₂` (matching the proof at `main.tex:1291-1294`), waiting for **at least**
`n - m - d - b` identical values among `p₁ ∈ P \ {p₀}`. -/
noncomputable def rb2 (m d b : ℕ) (p₀ : P) (g : P → Option V) : Option V :=
  uniqueAtLeastSomeOn (Finset.univ.erase p₀) g (Fintype.card P - m - d - b)

/-- **Case-1 counterexample to the literal `>` threshold in `RB₂` (`main.tex:1276`)**:
on `(n, m, d, b) = (6, 1, 1, 1)` (`n = 6 ≥ 2m + 2d + 2b`), with `B = {0}`, `D = {1}`, `p₀ = 1`,
`T(1) = {2}`, and all non-faulty links delivering faithfully (post-GST), `p = 3` receives exactly
`3 = n - m - d - b` copies of `some false` from `{3, 4, 5}`, `none` from `0 ∈ B`, and `some true`
from `2 ∈ T(1)`, so literal `rb2Literal` (`thresh = 4`) returns `none` (hangs forever). -/
theorem rb2Literal_hangs_counterexample :
    2 * 1 + 2 * 1 + 2 * 1 ≤ Fintype.card (Fin 6) ∧
    rb2Literal 1 1 1 (1 : Fin 6)
      (fun p₁ ↦ if p₁ = 0 then none else if p₁ = 2 then some true else some false) = none := by
  refine ⟨by simp, ?_⟩
  unfold rb2Literal
  refine uniqueAtLeastSomeOn_eq_none_of_lt fun v ↦ ?_
  have hth : Fintype.card (Fin 6) - 1 - 1 - 1 + 1 = 4 := by decide
  rw [hth]
  cases v <;> decide

/-- **Pre-GST safety of repaired `RB₂`**: under `2m + 2d + 2b ≤ n` and `d ≥ 1`, if every
`p₁ ∉ B ∪ D ∪ (if p₀ ∈ D then T₀ else ∅)` delivers either `some v₀` or `none`, then `rb2` never
delivers any value `w ≠ v₀`. -/
theorem rb2_safety {m d b : ℕ} {p₀ : P} {B D T₀ : Finset P} {g : P → Option V} {v₀ w : V}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : T₀.card ≤ d)
    (hn : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hd : 1 ≤ d)
    (hgood : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → p₁ ∉ D → (p₀ ∈ D → p₁ ∉ T₀) →
      g p₁ = some v₀ ∨ g p₁ = none)
    (hout : rb2 m d b p₀ g = some w) : w = v₀ := by
  have hcnt := le_card_of_uniqueAtLeastSomeOn_eq_some hout
  by_contra hne
  by_cases hp₀D : p₀ ∈ D
  · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some w) ⊆
        B ∪ (D.erase p₀) ∪ T₀ := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      have hp₁ne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁.1).1
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hnot
      rcases hgood p₁ hp₁.1 hnot.1.1 (fun h ↦ hnot.1.2 hp₁ne h) (fun _ ↦ hnot.2) with h1 | h2
      · rw [hp₁.2] at h1; exact hne (Option.some.inj h1)
      · rw [hp₁.2] at h2; cases h2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (B ∪ D.erase p₀) T₀
    have h3 := Finset.card_union_le B (D.erase p₀)
    have h4 : (D.erase p₀).card = D.card - 1 := Finset.card_erase_of_mem hp₀D
    have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨p₀, hp₀D⟩
    omega
  · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some w) ⊆ B ∪ D := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      rcases hgood p₁ hp₁.1 hnot.1 hnot.2 (fun h ↦ absurd h hp₀D) with h1 | h2
      · rw [hp₁.2] at h1; exact hne (Option.some.inj h1)
      · rw [hp₁.2] at h2; cases h2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B D
    omega

/-- **Post-GST liveness of repaired `RB₂` (Appendix D Lemma, `main.tex:1285-1295`)**:
under `2m + 2d + 2b ≤ n` and `d ≥ 1`, if every correct `p₁ ≠ p₀` outside
`if p₀ ∈ D then T₀ else ∅` delivers `some v₀`, then `rb2` outputs `some v₀`. -/
theorem rb2_liveness {m d b : ℕ} {p₀ : P} {B D T₀ : Finset P} {g : P → Option V} {v₀ : V}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : T₀.card ≤ d)
    (hn : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hd : 1 ≤ d)
    (hgood : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → p₁ ∉ D → (p₀ ∈ D → p₁ ∉ T₀) →
      g p₁ = some v₀) :
    rb2 m d b p₀ g = some v₀ := by
  refine uniqueAtLeastSomeOn_eq_some ?_ fun w hw ↦ ?_
  · by_cases hp₀D : p₀ ∈ D
    · have hsub : Finset.univ \ (B ∪ D ∪ T₀) ⊆
          (Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some v₀ := by
        intro p₁ hp₁
        rw [Finset.mem_sdiff] at hp₁
        simp only [Finset.mem_union, not_or] at hp₁
        have hp₁ne : p₁ ≠ p₀ := fun h ↦ hp₁.2.1.2 (h ▸ hp₀D)
        have hmem : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp₁ne, Finset.mem_univ _⟩
        exact Finset.mem_filter.mpr ⟨hmem, hgood p₁ hmem hp₁.2.1.1 hp₁.2.1.2 (fun _ ↦ hp₁.2.2)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (B ∪ D ∪ T₀) (Finset.univ : Finset P)
      have h3 := Finset.card_union_le (B ∪ D) T₀
      have h4 := Finset.card_union_le B D
      rw [Finset.card_univ] at h2
      omega
    · have hsub : (Finset.univ.erase p₀) \ (B ∪ D) ⊆
          (Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some v₀ := by
        intro p₁ hp₁
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp₁
        exact Finset.mem_filter.mpr ⟨hp₁.1,
          hgood p₁ hp₁.1 hp₁.2.1 hp₁.2.2 (fun h ↦ absurd h hp₀D)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (B ∪ D) (Finset.univ.erase p₀)
      have h3 := Finset.card_union_le B D
      have h4 : (Finset.univ.erase p₀).card = Fintype.card P - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      omega
  · by_contra hne
    by_cases hp₀D : p₀ ∈ D
    · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some w) ⊆
          B ∪ (D.erase p₀) ∪ T₀ := by
        intro p₁ hp₁
        rw [Finset.mem_filter] at hp₁
        have hp₁ne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁.1).1
        by_contra hnot
        simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hnot
        have h1 := hgood p₁ hp₁.1 hnot.1.1 (fun h ↦ hnot.1.2 hp₁ne h) (fun _ ↦ hnot.2)
        rw [hp₁.2] at h1
        exact hne (Option.some.inj h1)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (B ∪ D.erase p₀) T₀
      have h3 := Finset.card_union_le B (D.erase p₀)
      have h4 : (D.erase p₀).card = D.card - 1 := Finset.card_erase_of_mem hp₀D
      have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨p₀, hp₀D⟩
      omega
    · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦ g p₁ = some w) ⊆ B ∪ D := by
        intro p₁ hp₁
        rw [Finset.mem_filter] at hp₁
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 := hgood p₁ hp₁.1 hnot.1 hnot.2 (fun h ↦ absurd h hp₀D)
        rw [hp₁.2] at h1
        exact hne (Option.some.inj h1)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le B D
      omega

/-- **Algorithm 8 (`RB₃`, `algo-rb3`, `main.tex:1297-1316`)**:
Line 2 collects `inner p₁` once `≥ n - m - b - 1` relays `p₂ ≠ p₁` deliver the same `some v`;
Line 3 outputs `some v'` once `≥ n - m - d - b` entries `p₁ ≠ p₀` agree on `some v'`. -/
noncomputable def rb3 (m d b : ℕ) (p₀ : P) (g : P → P → Option V) : Option V :=
  let inner : P → Option V := fun p₁ ↦
    uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂) (Fintype.card P - m - b - 1)
  uniqueAtLeastSomeOn (Finset.univ.erase p₀) inner (Fintype.card P - m - d - b)

private lemma rb3_inner_not_wrong {m d b : ℕ} {B D : Finset P} {T : P → Finset P}
    {g : P → P → Option V} {p₁ : P} {v₀ w : V}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : ∀ p ∈ D, (T p).card ≤ d)
    (h2md : 2 * m + d + 2 * b < Fintype.card P) (hd : 1 ≤ d) (hw : w ≠ v₀)
    (hgood : ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B → p₂ ∉ D → (p₁ ∈ D → p₂ ∉ T p₁) →
      g p₁ p₂ = some v₀ ∨ g p₁ p₂ = none) :
    uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
      (Fintype.card P - m - b - 1) ≠ some w := by
  intro heq
  have hcnt := le_card_of_uniqueAtLeastSomeOn_eq_some heq
  by_cases hp₁D : p₁ ∈ D
  · have hsub : ((Finset.univ.erase p₁).filter fun p₂ ↦ g p₁ p₂ = some w) ⊆
        B ∪ (D.erase p₁) ∪ T p₁ := by
      intro p₂ hp₂
      rw [Finset.mem_filter] at hp₂
      have hp₂ne : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂.1).1
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hnot
      rcases hgood p₂ hp₂.1 hnot.1.1 (fun h ↦ hnot.1.2 hp₂ne h) (fun _ ↦ hnot.2) with h1 | h2
      · rw [hp₂.2] at h1; exact hw (Option.some.inj h1)
      · rw [hp₂.2] at h2; cases h2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (B ∪ D.erase p₁) (T p₁)
    have h3 := Finset.card_union_le B (D.erase p₁)
    have h4 : (D.erase p₁).card = D.card - 1 := Finset.card_erase_of_mem hp₁D
    have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨p₁, hp₁D⟩
    have hTp := hT p₁ hp₁D
    omega
  · have hsub : ((Finset.univ.erase p₁).filter fun p₂ ↦ g p₁ p₂ = some w) ⊆ B ∪ D := by
      intro p₂ hp₂
      rw [Finset.mem_filter] at hp₂
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      rcases hgood p₂ hp₂.1 hnot.1 hnot.2 (fun h ↦ absurd h hp₁D) with h1 | h2
      · rw [hp₂.2] at h1; exact hw (Option.some.inj h1)
      · rw [hp₂.2] at h2; cases h2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B D
    omega

/-- **Pre-GST safety of `RB₃`**: under `2m + d + 2b < n`, `2d + m + 2b < n`, and `d ≥ 1`,
whenever `p₀ ∉ B` has value `v₀` and every non-faulty 2-hop chain `p₀ → p₁ → p₂ → p` delivers
either `some v₀` or `none`, `rb3` can never output a wrong value `w ≠ v₀`. -/
theorem rb3_safety {m d b : ℕ} {p₀ : P} {B D : Finset P} {T : P → Finset P}
    {g : P → P → Option V} {v₀ w : V}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : ∀ p ∈ D, (T p).card ≤ d)
    (h2md : 2 * m + d + 2 * b < Fintype.card P) (h2dm : 2 * d + m + 2 * b < Fintype.card P)
    (hd : 1 ≤ d)
    (hgood : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → (p₀ ∈ D → p₁ ∉ T p₀) →
      ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B → p₂ ∉ D → (p₁ ∈ D → p₂ ∉ T p₁) →
      g p₁ p₂ = some v₀ ∨ g p₁ p₂ = none)
    (hout : rb3 m d b p₀ g = some w) : w = v₀ := by
  have hcnt := le_card_of_uniqueAtLeastSomeOn_eq_some hout
  by_contra hne
  by_cases hp₀D : p₀ ∈ D
  · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦
        uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
          (Fintype.card P - m - b - 1) = some w) ⊆ B ∪ T p₀ := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      exact rb3_inner_not_wrong hB hD hT h2md hd hne
        (hgood p₁ hp₁.1 hnot.1 (fun _ ↦ hnot.2)) hp₁.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B (T p₀)
    have hTp := hT p₀ hp₀D
    omega
  · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦
        uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
          (Fintype.card P - m - b - 1) = some w) ⊆ B := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      by_contra hp₁B
      exact rb3_inner_not_wrong hB hD hT h2md hd hne
        (hgood p₁ hp₁.1 hp₁B (fun h ↦ absurd h hp₀D)) hp₁.2
    have h1 := (Finset.card_le_card hsub).trans hB
    omega

/-- **Post-GST liveness of `RB₃` (Appendix D Lemma, `main.tex:1318-1341`)**:
under `2m + d + 2b < n`, `2d + m + 2b < n`, and `d ≥ 1`, if `p₀ ∉ B` has value `v₀`, every
non-faulty 2-hop chain delivers `some v₀` or `none`, and every fully correct 2-hop chain
(`p₁ ∉ B ∪ D`, `p₂ ∉ B ∪ D`, `p₀ ∈ D → p₁ ∉ T p₀`) delivers `some v₀`, then `rb3` outputs
`some v₀`. -/
theorem rb3_liveness {m d b : ℕ} {p₀ : P} {B D : Finset P} {T : P → Finset P}
    {g : P → P → Option V} {v₀ : V}
    (hB : B.card ≤ b) (hD : D.card ≤ m) (hT : ∀ p ∈ D, (T p).card ≤ d)
    (h2md : 2 * m + d + 2 * b < Fintype.card P) (h2dm : 2 * d + m + 2 * b < Fintype.card P)
    (hd : 1 ≤ d)
    (hsafe : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → (p₀ ∈ D → p₁ ∉ T p₀) →
      ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B → p₂ ∉ D → (p₁ ∈ D → p₂ ∉ T p₁) →
      g p₁ p₂ = some v₀ ∨ g p₁ p₂ = none)
    (hlive : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → p₁ ∉ D → (p₀ ∈ D → p₁ ∉ T p₀) →
      ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B → p₂ ∉ D → g p₁ p₂ = some v₀) :
    rb3 m d b p₀ g = some v₀ := by
  have hinner_live : ∀ p₁ ∈ Finset.univ.erase p₀, p₁ ∉ B → p₁ ∉ D → (p₀ ∈ D → p₁ ∉ T p₀) →
      uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
        (Fintype.card P - m - b - 1) = some v₀ := by
    intro p₁ hp₁ hp₁B hp₁D hp₁T
    refine uniqueAtLeastSomeOn_eq_some ?_ fun w hw ↦ ?_
    · have hsub : (Finset.univ.erase p₁) \ (B ∪ D) ⊆
          (Finset.univ.erase p₁).filter fun p₂ ↦ g p₁ p₂ = some v₀ := by
        intro p₂ hp₂
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp₂
        exact Finset.mem_filter.mpr ⟨hp₂.1, hlive p₁ hp₁ hp₁B hp₁D hp₁T p₂ hp₂.1 hp₂.2.1 hp₂.2.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (B ∪ D) (Finset.univ.erase p₁)
      have h3 := Finset.card_union_le B D
      have h4 : (Finset.univ.erase p₁).card = Fintype.card P - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]
      omega
    · by_contra hne
      have hsub : ((Finset.univ.erase p₁).filter fun p₂ ↦ g p₁ p₂ = some w) ⊆ B ∪ D := by
        intro p₂ hp₂
        rw [Finset.mem_filter] at hp₂
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 := hlive p₁ hp₁ hp₁B hp₁D hp₁T p₂ hp₂.1 hnot.1 hnot.2
        rw [hp₂.2] at h1
        exact hne (Option.some.inj h1)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le B D
      omega
  unfold rb3
  refine uniqueAtLeastSomeOn_eq_some ?_ fun w hw ↦ ?_
  · by_cases hp₀D : p₀ ∈ D
    · have hsub : Finset.univ \ (B ∪ D ∪ T p₀) ⊆
          (Finset.univ.erase p₀).filter fun p₁ ↦
            uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
              (Fintype.card P - m - b - 1) = some v₀ := by
        intro p₁ hp₁
        rw [Finset.mem_sdiff] at hp₁
        simp only [Finset.mem_union, not_or] at hp₁
        have hp₁ne : p₁ ≠ p₀ := fun h ↦ hp₁.2.1.2 (h ▸ hp₀D)
        have hmem : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.mpr ⟨hp₁ne, Finset.mem_univ _⟩
        exact Finset.mem_filter.mpr
          ⟨hmem, hinner_live p₁ hmem hp₁.2.1.1 hp₁.2.1.2 (fun _ ↦ hp₁.2.2)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (B ∪ D ∪ T p₀) (Finset.univ : Finset P)
      have h3 := Finset.card_union_le (B ∪ D) (T p₀)
      have h4 := Finset.card_union_le B D
      have hTp := hT p₀ hp₀D
      rw [Finset.card_univ] at h2
      omega
    · have hsub : (Finset.univ.erase p₀) \ (B ∪ D) ⊆
          (Finset.univ.erase p₀).filter fun p₁ ↦
            uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
              (Fintype.card P - m - b - 1) = some v₀ := by
        intro p₁ hp₁
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp₁
        exact Finset.mem_filter.mpr
          ⟨hp₁.1, hinner_live p₁ hp₁.1 hp₁.2.1 hp₁.2.2 (fun h ↦ absurd h hp₀D)⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (B ∪ D) (Finset.univ.erase p₀)
      have h3 := Finset.card_union_le B D
      have h4 : (Finset.univ.erase p₀).card = Fintype.card P - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      omega
  · by_contra hne
    by_cases hp₀D : p₀ ∈ D
    · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦
          uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
            (Fintype.card P - m - b - 1) = some w) ⊆ B ∪ T p₀ := by
        intro p₁ hp₁
        rw [Finset.mem_filter] at hp₁
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        exact rb3_inner_not_wrong hB hD hT h2md hd hne
          (hsafe p₁ hp₁.1 hnot.1 (fun _ ↦ hnot.2)) hp₁.2
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le B (T p₀)
      have hTp := hT p₀ hp₀D
      omega
    · have hsub : ((Finset.univ.erase p₀).filter fun p₁ ↦
          uniqueAtLeastSomeOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂)
            (Fintype.card P - m - b - 1) = some w) ⊆ B := by
        intro p₁ hp₁
        rw [Finset.mem_filter] at hp₁
        by_contra hp₁B
        exact rb3_inner_not_wrong hB hD hT h2md hd hne
          (hsafe p₁ hp₁.1 hp₁B (fun h ↦ absurd h hp₀D)) hp₁.2
      have h1 := (Finset.card_le_card hsub).trans hB
      omega

end ReliableBroadcast

/-! ### Static Partial-Byzantine Partial-Synchrony Consensus (`CslibFrontier` Reuse) -/

section StaticPartialSynchrony

/-- Post-GST reliable delivery condition for a static `(n, m, d, b)`-system: from round `gst`
onward, every non-faulty link from a non-Byzantine sender `j ∉ B` to a non-Byzantine recipient
`i ∉ B` (with `j ∈ D → i ∉ T j`) delivers its message. -/
@[expose] def IsStaticGST {P : Type*} (deliver : ℕ → P → P → Bool) (B D : Finset P)
    (T : P → Finset P) (gst : ℕ) : Prop :=
  ∀ r, gst ≤ r → ∀ j ∉ B, ∀ i ∉ B, (j ∈ D → i ∉ T j) → deliver r j i = true

/-- State evolution of `π : PartialSyncProtocol P V S M` in an eventually synchronous static
`(n, m, d, b)`-system with Byzantine set `B`, `d`-faulty set `D`, fixed faulty outgoing links `T`,
delivery schedule `deliver`, adversarial messages `adv`, and initial inputs `x`. -/
def staticPartialSyncState {P V S M : Type*} [DecidableEq P]
    (π : PartialSyncProtocol P V S M) (B D : Finset P) (T : P → Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option M) (x : P → V) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i =>
      π.update r i (staticPartialSyncState π B D T deliver adv x r i)
        (fun j ↦
          if j ∈ B ∨ (j ∈ D ∧ i ∈ T j) then adv r j i
          else if deliver r j i then
            some (π.send r j (staticPartialSyncState π B D T deliver adv x r j) i)
          else none)

/-- Optional decision of process `i` after `r` rounds in a static partial-synchrony run. -/
def staticPartialSyncDecision {P V S M : Type*} [DecidableEq P]
    (π : PartialSyncProtocol P V S M) (B D : Finset P) (T : P → Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option M) (x : P → V)
    (r : ℕ) (i : P) : Option V :=
  π.output i (staticPartialSyncState π B D T deliver adv x r i)

/-- When `D = ∅`, `staticPartialSyncState` coincides identically with `CslibFrontier`'s
`PartialSyncProtocol.byzantineState`. -/
theorem staticPartialSyncState_empty_D {P V S M : Type*} [DecidableEq P]
    (π : PartialSyncProtocol P V S M) (B : Finset P) (T : P → Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option M) (x : P → V) :
    ∀ r i, staticPartialSyncState π B ∅ T deliver adv x r i =
      π.byzantineState B deliver adv x r i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [staticPartialSyncState, PartialSyncProtocol.byzantineState,
      Finset.notMem_empty, false_and, or_false]
    congr 1
    · exact staticPartialSyncState_empty_D π B T deliver adv x r i
    · funext j
      split_ifs <;> simp [staticPartialSyncState_empty_D π B T deliver adv x r j]

/-- Admissible static fault configuration `(B, D, T)` for an `(n, m, d, b)`-system. -/
structure ValidStaticFaults {P : Type*} (m d b : ℕ) (B D : Finset P) (T : P → Finset P) : Prop where
  /-- Byzantine and `d`-faulty process sets are disjoint. -/
  disjoint : Disjoint B D
  /-- At most `b` Byzantine processes. -/
  card_B : B.card ≤ b
  /-- At most `m` partially (`d`-)faulty processes. -/
  card_D : D.card ≤ m
  /-- Each `d`-faulty process has at most `d` fixed faulty outgoing links. -/
  card_T : ∀ p ∈ D, (T p).card ≤ d

/-- `π` solves eventually synchronous Byzantine consensus in a static `(n, m, d, b)`-system
(directly generalizing
`Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.SolvesByzantinePartialSync`). -/
structure SolvesStaticPartialSync {P V S M : Type*} [DecidableEq P]
    (π : PartialSyncProtocol P V S M) (m d b : ℕ) : Prop where
  /-- Decisions of non-Byzantine processes are write-once. -/
  irrevocable : ∀ B D T, ValidStaticFaults m d b B D T → ∀ deliver adv x r₁ r₂, r₁ ≤ r₂ →
    ∀ i ∉ B, ∀ v, staticPartialSyncDecision π B D T deliver adv x r₁ i = some v →
      staticPartialSyncDecision π B D T deliver adv x r₂ i = some v
  /-- Unconditional agreement across non-Byzantine processes and rounds (even before `GST`). -/
  agreement : ∀ B D T, ValidStaticFaults m d b B D T → ∀ deliver adv x r₁ r₂,
    ∀ i ∉ B, ∀ j ∉ B, ∀ v₁ v₂,
      staticPartialSyncDecision π B D T deliver adv x r₁ i = some v₁ →
      staticPartialSyncDecision π B D T deliver adv x r₂ j = some v₂ → v₁ = v₂
  /-- Unconditional strong validity: if all non-Byzantine inputs equal `v`, only `v` is decided. -/
  validity : ∀ B D T, ValidStaticFaults m d b B D T → ∀ deliver adv x v,
    (∀ i ∉ B, x i = v) → ∀ r, ∀ i ∉ B, ∀ w,
      staticPartialSyncDecision π B D T deliver adv x r i = some w → w = v
  /-- Post-GST termination: once `IsStaticGST deliver B D T gst` holds, every non-Byzantine
  process eventually decides. -/
  termination : ∀ B D T, ValidStaticFaults m d b B D T → ∀ deliver gst adv x,
    IsStaticGST deliver B D T gst → ∀ i ∉ B,
      ∃ r, (staticPartialSyncDecision π B D T deliver adv x r i).isSome = true

/-- Every protocol solving `SolvesStaticPartialSync m d b` also solves `CslibFrontier`'s
`SolvesByzantinePartialSync b` (by taking `D = ∅`). -/
theorem SolvesStaticPartialSync.toByzantinePartialSync {P V S M : Type*} [DecidableEq P]
    {π : PartialSyncProtocol P V S M} {m d b : ℕ} (h : SolvesStaticPartialSync π m d b) :
    π.SolvesByzantinePartialSync b := by
  have hval : ∀ F : Finset P, F.card ≤ b → ValidStaticFaults m d b F ∅ (fun _ ↦ ∅) := fun F hF ↦
    ⟨Finset.disjoint_empty_right _, hF, by simp, fun _ hp ↦ by simp at hp⟩
  have hdec : ∀ F deliver adv x r i,
      staticPartialSyncDecision π F ∅ (fun _ ↦ ∅) deliver adv x r i =
        π.byzantineDecision F deliver adv x r i := fun F deliver adv x r i ↦
    congrArg (π.output i) (staticPartialSyncState_empty_D π F (fun _ ↦ ∅) deliver adv x r i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF deliver adv x r₁ r₂ hle i hi v hv
    rw [← hdec] at hv ⊢
    exact h.irrevocable F ∅ (fun _ ↦ ∅) (hval F hF) deliver adv x r₁ r₂ hle i hi v hv
  · intro F hF deliver adv x r₁ r₂ i hi j hj v₁ v₂ h1 h2
    rw [← hdec] at h1 h2
    exact h.agreement F ∅ (fun _ ↦ ∅) (hval F hF) deliver adv x r₁ r₂ i hi j hj v₁ v₂ h1 h2
  · intro F hF deliver adv x v hx r i hi w hw
    rw [← hdec] at hw
    exact h.validity F ∅ (fun _ ↦ ∅) (hval F hF) deliver adv x v hx r i hi w hw
  · intro F hF deliver gst adv x hgst i hi
    have hsgst : IsStaticGST deliver F ∅ (fun _ ↦ ∅) gst := fun r hr j hj k hk _ ↦
      hgst r hr j hj k hk
    obtain ⟨r, hr⟩ := h.termination F ∅ (fun _ ↦ ∅) (hval F hF) deliver gst adv x hsgst i hi
    exact ⟨r, by rwa [← hdec]⟩

/-- **Necessity of `3b < n` for multi-source static partial-synchrony consensus** (direct reuse of
`Cslib.Distributed.PartialSynchrony.not_solvesByzantinePartialSync`). -/
theorem not_solvesStaticPartialSync_of_le_three_b {P V S M : Type*} [Fintype P] [DecidableEq P]
    [Nontrivial V] (π : PartialSyncProtocol P V S M) {m d b : ℕ}
    (hn2 : 2 ≤ Fintype.card P) (h3b : Fintype.card P ≤ 3 * b) :
    ¬ SolvesStaticPartialSync π m d b := fun h ↦
  not_solvesByzantinePartialSync π hn2 h3b h.toByzantinePartialSync

/-! ### `RB₃` 3-subround compiler from pure-Byzantine partial synchrony to static `(n, m, d, b)` -/

/-- Local state of the `RB₃`-compiled partial-synchrony protocol. -/
structure RB3State (P S M : Type*) where
  /-- Underlying pure-Byzantine protocol state. -/
  inner : S
  /-- Phase-0 buffer storing values received in subround `3R`. -/
  buf1 : P → Option (P → M)
  /-- Phase-1 buffer storing relayed tables received in subround `3R + 1`. -/
  buf2 : P → P → Option (P → M)

/-- Message alphabet for the 3-subround `RB₃` broadcast compiler. -/
inductive RB3Msg (P M : Type*) where
  /-- Subround `3R`: direct broadcast of `π.send R j s`. -/
  | phase0 (payload : P → M) : RB3Msg P M
  /-- Subround `3R + 1`: first relay of `buf1`. -/
  | phase1 (b1 : P → Option (P → M)) : RB3Msg P M
  /-- Subround `3R + 2`: second relay of `buf2`. -/
  | phase2 (b2 : P → P → Option (P → M)) : RB3Msg P M

/-- Compiles any `PartialSyncProtocol P V S M` through `RB₃` (`3` physical subrounds per macro-round
`R`), turning a `b`-Byzantine partial-synchrony protocol into a static `(n, m, d, b)` protocol. -/
noncomputable def compileRB3 {P V S M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (π : PartialSyncProtocol P V S M) (m d b : ℕ) :
    PartialSyncProtocol P V (RB3State P S M) (RB3Msg P M) where
  init i v := { inner := π.init i v, buf1 := fun _ ↦ none, buf2 := fun _ _ ↦ none }
  send r i s _ :=
    match r % 3 with
    | 0 => .phase0 (π.send (r / 3) i s.inner)
    | 1 => .phase1 s.buf1
    | _ => .phase2 s.buf2
  update r i s recv :=
    match r % 3 with
    | 0 =>
        { s with
          buf1 := fun j ↦ match recv j with | some (.phase0 f) => some f | _ => none }
    | 1 =>
        { s with
          buf2 := fun j q₁ ↦ match recv q₁ with | some (.phase1 b1) => b1 j | _ => none }
    | _ =>
        let delivered : P → Option M := fun j ↦
          (rb3 m d b j (fun q₁ q₂ ↦
            match recv q₂ with
            | some (.phase2 b2) => b2 j q₁
            | _ => none)).map (fun f ↦ f i)
        { inner := π.update (r / 3) i s.inner delivered
          buf1 := fun _ ↦ none
          buf2 := fun _ _ ↦ none }
  output i s := π.output i s.inner

/-- **Simulation Theorem for `compileRB3`**:
if `n > resilienceBound m d b`, `d ≥ 1`, and `π` solves `CslibFrontier`'s
`SolvesByzantinePartialSync b`, then `compileRB3 π m d b` solves `SolvesStaticPartialSync m d b`.
-/
theorem solvesStaticPartialSync_compileRB3 {P V S M : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq M] (π : PartialSyncProtocol P V S M) {m d b : ℕ}
    (hn : resilienceBound m d b < Fintype.card P) (hd : 1 ≤ d)
    (hπ : π.SolvesByzantinePartialSync b) :
    SolvesStaticPartialSync (compileRB3 π m d b) m d b := by
  have ⟨h2md, h2dm, _⟩ := resilienceBound_lt_iff.mp hn
  -- Extract the exact simulation correspondence for any static run.
  have hsim : ∀ (B D : Finset P) (T : P → Finset P), ValidStaticFaults m d b B D T →
      ∀ (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (RB3Msg P M)) (x : P → V),
      ∃ (deliver' : ℕ → P → P → Bool) (adv' : ℕ → P → P → Option M),
        (∀ r : ℕ, ∀ i ∉ B,
          (staticPartialSyncState (compileRB3 π m d b) B D T deliver adv x r i).inner =
            π.byzantineState B deliver' adv' x (r / 3) i) ∧
        (∀ gst : ℕ, IsStaticGST deliver B D T gst → IsGST deliver' B (gst / 3 + 1)) := by
    intro B D T hfaults deliver adv x
    let st := staticPartialSyncState (compileRB3 π m d b) B D T deliver adv x
    -- Define the incoming RB3 table at receiver `i` for sender `j` at subround `3R + 2`.
    let recvAt : ℕ → P → P → Option (RB3Msg P M) := fun r i q ↦
      if q ∈ B ∨ (q ∈ D ∧ i ∈ T q) then adv r q i
      else if deliver r q i then some ((compileRB3 π m d b).send r q (st r q) i)
      else none
    let table : ℕ → P → P → P → P → Option (P → M) := fun R i j q₁ q₂ ↦
      match recvAt (3 * R + 2) i q₂ with
      | some (.phase2 b2) => b2 j q₁
      | _ => none
    let rb3Out : ℕ → P → P → Option (P → M) := fun R i j ↦ rb3 m d b j (table R i j)
    let deliver' : ℕ → P → P → Bool := fun R j i ↦ (rb3Out R i j).isSome
    let adv' : ℕ → P → P → Option M := fun R j i ↦ (rb3Out R i j).map (fun f ↦ f i)
    -- Step-by-step subround invariants for macro-round R.
    have hinner1 : ∀ R i, (st (3 * R + 1) i).inner = (st (3 * R) i).inner := fun R i ↦ by
      change ((compileRB3 π m d b).update (3 * R) i (st (3 * R) i) (recvAt (3 * R) i)).inner = _
      simp [compileRB3, Nat.mul_mod_right]
    have hinner2 : ∀ R i, (st (3 * R + 2) i).inner = (st (3 * R) i).inner := fun R i ↦ by
      have hm1 : (3 * R + 1) % 3 = 1 := by omega
      change ((compileRB3 π m d b).update (3 * R + 1) i (st (3 * R + 1) i)
        (recvAt (3 * R + 1) i)).inner = _
      simp [compileRB3, hm1, hinner1]
    have hbuf1_safe : ∀ R q₁ j, j ∉ B → (j ∈ D → q₁ ∉ T j) →
        (st (3 * R + 1) q₁).buf1 j = some (π.send R j (st (3 * R) j).inner) ∨
        (st (3 * R + 1) q₁).buf1 j = none := by
      intro R q₁ j hjB hjT
      have hnot : ¬ (j ∈ B ∨ (j ∈ D ∧ q₁ ∈ T j)) := fun h ↦
        h.elim hjB (fun ⟨hD, hT⟩ ↦ hjT hD hT)
      have hdiv : 3 * R / 3 = R := by omega
      change ((compileRB3 π m d b).update (3 * R) q₁ (st (3 * R) q₁)
        (recvAt (3 * R) q₁)).buf1 j = _ ∨
        ((compileRB3 π m d b).update (3 * R) q₁ (st (3 * R) q₁)
          (recvAt (3 * R) q₁)).buf1 j = none
      simp only [compileRB3, Nat.mul_mod_right, recvAt, hnot, ↓reduceIte]
      cases deliver (3 * R) j q₁
      · exact Or.inr rfl
      · exact Or.inl (by simp [hdiv])
    have hbuf1_live : ∀ R q₁ j, j ∉ B → (j ∈ D → q₁ ∉ T j) →
        deliver (3 * R) j q₁ = true →
        (st (3 * R + 1) q₁).buf1 j = some (π.send R j (st (3 * R) j).inner) := by
      intro R q₁ j hjB hjT hdel
      have hnot : ¬ (j ∈ B ∨ (j ∈ D ∧ q₁ ∈ T j)) := fun h ↦
        h.elim hjB (fun ⟨hD, hT⟩ ↦ hjT hD hT)
      have hdiv : 3 * R / 3 = R := by omega
      change ((compileRB3 π m d b).update (3 * R) q₁ (st (3 * R) q₁)
        (recvAt (3 * R) q₁)).buf1 j = _
      simp [compileRB3, Nat.mul_mod_right, recvAt, hnot, hdel, hdiv]
    have hbuf2_safe : ∀ R q₂ j q₁, j ∉ B → (j ∈ D → q₁ ∉ T j) →
        q₁ ∉ B → (q₁ ∈ D → q₂ ∉ T q₁) →
        (st (3 * R + 2) q₂).buf2 j q₁ = some (π.send R j (st (3 * R) j).inner) ∨
        (st (3 * R + 2) q₂).buf2 j q₁ = none := by
      intro R q₂ j q₁ hjB hjT hq₁B hq₁T
      have hm1 : (3 * R + 1) % 3 = 1 := by omega
      have hnot : ¬ (q₁ ∈ B ∨ (q₁ ∈ D ∧ q₂ ∈ T q₁)) := fun h ↦
        h.elim hq₁B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change ((compileRB3 π m d b).update (3 * R + 1) q₂ (st (3 * R + 1) q₂)
        (recvAt (3 * R + 1) q₂)).buf2 j q₁ = _ ∨
        ((compileRB3 π m d b).update (3 * R + 1) q₂ (st (3 * R + 1) q₂)
          (recvAt (3 * R + 1) q₂)).buf2 j q₁ = none
      simp only [compileRB3, hm1, recvAt, hnot, ↓reduceIte]
      cases deliver (3 * R + 1) q₁ q₂
      · exact Or.inr rfl
      · exact hbuf1_safe R q₁ j hjB hjT
    have hbuf2_live : ∀ R q₂ j q₁, j ∉ B → (j ∈ D → q₁ ∉ T j) →
        q₁ ∉ B → (q₁ ∈ D → q₂ ∉ T q₁) →
        deliver (3 * R) j q₁ = true → deliver (3 * R + 1) q₁ q₂ = true →
        (st (3 * R + 2) q₂).buf2 j q₁ = some (π.send R j (st (3 * R) j).inner) := by
      intro R q₂ j q₁ hjB hjT hq₁B hq₁T hdel0 hdel1
      have hm1 : (3 * R + 1) % 3 = 1 := by omega
      have hnot : ¬ (q₁ ∈ B ∨ (q₁ ∈ D ∧ q₂ ∈ T q₁)) := fun h ↦
        h.elim hq₁B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change ((compileRB3 π m d b).update (3 * R + 1) q₂ (st (3 * R + 1) q₂)
        (recvAt (3 * R + 1) q₂)).buf2 j q₁ = _
      simp only [compileRB3, hm1, recvAt, hnot, hdel1, ↓reduceIte]
      exact hbuf1_live R q₁ j hjB hjT hdel0
    have htable_safe : ∀ R i j, j ∉ B →
        ∀ q₁ ∈ Finset.univ.erase j, q₁ ∉ B → (j ∈ D → q₁ ∉ T j) →
        ∀ q₂ ∈ Finset.univ.erase q₁, q₂ ∉ B → q₂ ∉ D → (q₁ ∈ D → q₂ ∉ T q₁) →
        table R i j q₁ q₂ = some (π.send R j (st (3 * R) j).inner) ∨
        table R i j q₁ q₂ = none := by
      intro R i j hjB q₁ _ hq₁B hjT q₂ _ hq₂B hq₂D hq₁T
      have hm2 : (3 * R + 2) % 3 = 2 := by omega
      have hnot : ¬ (q₂ ∈ B ∨ (q₂ ∈ D ∧ i ∈ T q₂)) := fun h ↦ h.elim hq₂B (fun ⟨hD, _⟩ ↦ hq₂D hD)
      dsimp only [table, recvAt]
      rw [ite_eq_right hnot]
      cases hdel2 : deliver (3 * R + 2) q₂ i
      · exact Or.inr rfl
      · simpa [compileRB3, hm2] using hbuf2_safe R q₂ j q₁ hjB hjT hq₁B hq₁T
    have hrb3_safe : ∀ R i j, j ∉ B →
        rb3Out R i j = some (π.send R j (st (3 * R) j).inner) ∨ rb3Out R i j = none := by
      intro R i j hjB
      cases hval : rb3Out R i j with
      | none => exact Or.inr rfl
      | some f =>
        left
        have hEq := rb3_safety hfaults.card_B hfaults.card_D hfaults.card_T h2md h2dm hd
          (htable_safe R i j hjB) hval
        exact congrArg some hEq
    -- Main induction on macro-round R.
    have hmacro : ∀ R i, i ∉ B →
        (st (3 * R) i).inner = π.byzantineState B deliver' adv' x R i := by
      intro R
      induction R with
      | zero => intro i _; rfl
      | succ R ih =>
        intro i hiB
        have hstep : 3 * (R + 1) = (3 * R + 2) + 1 := by omega
        have hm2 : (3 * R + 2) % 3 = 2 := by omega
        have hdiv2 : (3 * R + 2) / 3 = R := by omega
        rw [hstep]
        change ((compileRB3 π m d b).update (3 * R + 2) i (st (3 * R + 2) i)
          (recvAt (3 * R + 2) i)).inner = _
        simp only [compileRB3, hm2, hdiv2, hinner2, PartialSyncProtocol.byzantineState]
        rw [ih i hiB]
        congr 1
        funext j
        by_cases hjB : j ∈ B
        · simp only [hjB, ↓reduceIte, adv', rb3Out, table]
          rfl
        · simp only [hjB, ↓reduceIte, deliver']
          rcases hrb3_safe R i j hjB with hsome | hnone
          · change (rb3Out R i j).map (fun f ↦ f i) = _
            rw [hsome, ih j hjB]
            rfl
          · change (rb3Out R i j).map (fun f ↦ f i) = _
            rw [hnone]
            rfl
    refine ⟨deliver', adv', ?_, ?_⟩
    · intro r i hiB
      have hmod : r = 3 * (r / 3) ∨ r = 3 * (r / 3) + 1 ∨ r = 3 * (r / 3) + 2 := by omega
      rcases hmod with h0 | h1 | h2
      · conv_lhs => rw [h0]
        exact hmacro (r / 3) i hiB
      · conv_lhs => rw [h1]
        rw [hinner1]
        exact hmacro (r / 3) i hiB
      · conv_lhs => rw [h2]
        rw [hinner2]
        exact hmacro (r / 3) i hiB
    · intro gst hgst R hR j hjB i hiB
      have hr0 : gst ≤ 3 * R := by omega
      have hr1 : gst ≤ 3 * R + 1 := by omega
      have hr2 : gst ≤ 3 * R + 2 := by omega
      have hlive : rb3Out R i j = some (π.send R j (st (3 * R) j).inner) := by
        refine rb3_liveness hfaults.card_B hfaults.card_D hfaults.card_T h2md h2dm hd
          (htable_safe R i j hjB) fun q₁ _ hq₁B hq₁D hjT q₂ _ hq₂B hq₂D ↦ ?_
        have hm2 : (3 * R + 2) % 3 = 2 := by omega
        have hnot2 : ¬ (q₂ ∈ B ∨ (q₂ ∈ D ∧ i ∈ T q₂)) :=
          fun h ↦ h.elim hq₂B (fun ⟨hD, _⟩ ↦ hq₂D hD)
        have hdel0 : deliver (3 * R) j q₁ = true := hgst (3 * R) hr0 j hjB q₁ hq₁B hjT
        have hdel1 : deliver (3 * R + 1) q₁ q₂ = true :=
          hgst (3 * R + 1) hr1 q₁ hq₁B q₂ hq₂B (fun h ↦ absurd h hq₁D)
        have hdel2 : deliver (3 * R + 2) q₂ i = true :=
          hgst (3 * R + 2) hr2 q₂ hq₂B i hiB (fun h ↦ absurd h hq₂D)
        dsimp only [table, recvAt]
        simp only [hnot2, hdel2, ↓reduceIte, compileRB3, hm2]
        exact hbuf2_live R q₂ j q₁ hjB hjT hq₁B (fun h ↦ absurd h hq₁D) hdel0 hdel1
      simp [deliver', hlive]
  -- Transfer all 4 SolvesStaticPartialSync properties from hπ via hsim.
  have hdecEq : ∀ (B D : Finset P) (T : P → Finset P) deliver adv x
      (del' : ℕ → P → P → Bool) (adv' : ℕ → P → P → Option M),
      (∀ r, ∀ i ∉ B, (staticPartialSyncState (compileRB3 π m d b) B D T deliver adv x r i).inner =
        π.byzantineState B del' adv' x (r / 3) i) →
      ∀ r, ∀ i ∉ B, staticPartialSyncDecision (compileRB3 π m d b) B D T deliver adv x r i =
        π.byzantineDecision B del' adv' x (r / 3) i := by
    intro B D T deliver adv x del' adv' hst r i hi
    change π.output i (staticPartialSyncState (compileRB3 π m d b) B D T deliver adv x r i).inner =
      π.output i (π.byzantineState B del' adv' x (r / 3) i)
    rw [hst r i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B D T hf deliver adv x r₁ r₂ hle i hi v hv
    obtain ⟨del', adv', hst, -⟩ := hsim B D T hf deliver adv x
    rw [hdecEq B D T deliver adv x del' adv' hst r₁ i hi] at hv
    rw [hdecEq B D T deliver adv x del' adv' hst r₂ i hi]
    exact hπ.irrevocable B hf.card_B del' adv' x (r₁ / 3) (r₂ / 3) (Nat.div_le_div_right hle)
      i hi v hv
  · intro B D T hf deliver adv x r₁ r₂ i hi j hj v₁ v₂ h1 h2
    obtain ⟨del', adv', hst, -⟩ := hsim B D T hf deliver adv x
    rw [hdecEq B D T deliver adv x del' adv' hst r₁ i hi] at h1
    rw [hdecEq B D T deliver adv x del' adv' hst r₂ j hj] at h2
    exact hπ.agreement B hf.card_B del' adv' x (r₁ / 3) (r₂ / 3) i hi j hj v₁ v₂ h1 h2
  · intro B D T hf deliver adv x v hx r i hi w hw
    obtain ⟨del', adv', hst, -⟩ := hsim B D T hf deliver adv x
    rw [hdecEq B D T deliver adv x del' adv' hst r i hi] at hw
    exact hπ.validity B hf.card_B del' adv' x v hx (r / 3) i hi w hw
  · intro B D T hf deliver gst adv x hgst i hi
    obtain ⟨del', adv', hst, hgst'⟩ := hsim B D T hf deliver adv x
    obtain ⟨R, hR⟩ := hπ.termination B hf.card_B del' (gst / 3 + 1) adv' x (hgst' gst hgst) i hi
    refine ⟨3 * R, ?_⟩
    rw [hdecEq B D T deliver adv x del' adv' hst (3 * R) i hi]
    have hdiv : 3 * R / 3 = R := by omega
    rwa [hdiv]

/-- **Sufficiency half of Appendix D Theorem (`main.tex:1352-1361`)**:
for any `m, d, b` with `1 ≤ d` and `n > max {2m + d, 2d + m, b} + 2b`, compiling `CslibFrontier`'s
`byzQuorumProtocol` through `rb3` yields a deterministic eventually synchronous consensus protocol
solving `SolvesStaticPartialSync m d b` over any value type `V`. -/
theorem exists_solvesStaticPartialSync_of_resilienceBound_lt.{u, v}
    (P : Type u) (V : Type v) [Fintype P] [DecidableEq P]
    {m d b : ℕ} (hd : 1 ≤ d) (hn : resilienceBound m d b < Fintype.card P) :
    ∃ (S M : Type (max u v)) (π : PartialSyncProtocol P V S M),
      SolvesStaticPartialSync π m d b := by
  classical
  have h3b : 3 * b < Fintype.card P := (resilienceBound_lt_iff.mp hn).2.2
  have hn0 : 0 < Fintype.card P := by omega
  let e := Fintype.equivFin P
  let procs : List P := List.ofFn e.symm
  let leader : ℕ → P := Cslib.Distributed.rotatingCoordinator procs (e.symm ⟨0, hn0⟩)
  let base := byzQuorumProtocol P V procs leader b
  have hbase : base.SolvesByzantinePartialSync b :=
    solvesByzantinePartialSync_byzQuorumProtocol
      (fun p ↦ List.mem_ofFn.2 ⟨e p, e.symm_apply_apply p⟩) _ h3b
  exact ⟨RB3State P (ByzViewState V) (ByzViewMsg V), RB3Msg P (ByzViewMsg V),
    compileRB3 base m d b, solvesStaticPartialSync_compileRB3 base hn hd hbase⟩

end StaticPartialSynchrony

/-! ### Static Reliable Broadcast and Appendix D Tight Characterizations -/

section AppendixDCharacterization

/-- Specification of eventually synchronous Reliable Broadcast for a static `(n, m, d, b)`-system
with broadcaster `p₀` (`main.tex:1251-1254`): when `p₀ ∉ B` starts with `v₀` (and other processes
start with `none`), every non-Byzantine process only ever delivers `v₀` (even before `GST`) and
eventually delivers `v₀` once `IsStaticGST` holds. -/
structure SolvesStaticRB {P V S M : Type*} [DecidableEq P]
    (π : PartialSyncProtocol P (Option V) S M) (p₀ : P) (m d b : ℕ) : Prop where
  /-- Safety: if `p₀ ∉ B`, no non-Byzantine process ever delivers `w ≠ v₀`. -/
  safety : ∀ B D T, ValidStaticFaults m d b B D T → p₀ ∉ B →
    ∀ deliver adv (v₀ : V) r, ∀ i ∉ B, ∀ w : Option V,
      staticPartialSyncDecision π B D T deliver adv (fun p ↦ if p = p₀ then some v₀ else none)
        r i = some w → w = some v₀
  /-- Post-GST liveness: if `p₀ ∉ B` and `IsStaticGST` holds, every non-Byzantine process
  eventually delivers `some v₀`. -/
  liveness : ∀ B D T, ValidStaticFaults m d b B D T → p₀ ∉ B →
    ∀ deliver gst adv (v₀ : V), IsStaticGST deliver B D T gst → ∀ i ∉ B,
      ∃ r, staticPartialSyncDecision π B D T deliver adv
        (fun p ↦ if p = p₀ then some v₀ else none) r i = some (some v₀)

/-- Reliable broadcast protocol built by repeating `RB₃` every `3` physical rounds so that safety
holds unconditionally before `GST` and delivery succeeds in the first macro-round after `GST`. -/
noncomputable def rb3BroadcastProtocol (P V : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    (p₀ : P) (m d b : ℕ) :
    PartialSyncProtocol P (Option V) (Option V × Option V × (P → Option V) × Option V)
      (RB3Msg P (Option V)) where
  init _ v := (v, none, fun _ ↦ none, none)
  send r _ s _ :=
    match r % 3 with
    | 0 => .phase0 (fun _ ↦ s.1)
    | 1 => .phase1 (fun _ ↦ some (fun _ ↦ s.2.1))
    | _ => .phase2 (fun _ q₁ ↦ some (fun _ ↦ s.2.2.1 q₁))
  update r _ s recv :=
    match r % 3 with
    | 0 =>
        let r0 := match recv p₀ with | some (.phase0 f) => f p₀ | _ => none
        (s.1, r0, s.2.2.1, s.2.2.2)
    | 1 =>
        let r1 : P → Option V := fun q₁ ↦
          match recv q₁ with
          | some (.phase1 b1) => (b1 p₀).bind (fun f ↦ f p₀)
          | _ => none
        (s.1, s.2.1, r1, s.2.2.2)
    | _ =>
        let out := rb3 m d b p₀ fun q₁ q₂ ↦
          match recv q₂ with
          | some (.phase2 b2) => (b2 p₀ q₁).bind (fun f ↦ f p₀)
          | _ => none
        let dec := match s.2.2.2 with | some v => some v | none => out
        (s.1, none, fun _ ↦ none, dec)
  output _ s := s.2.2.2.map some

/-- `rb3BroadcastProtocol` solves `SolvesStaticRB` whenever `2m + d + 2b < n`, `2d + m + 2b < n`,
and `1 ≤ d`. -/
theorem solvesStaticRB_rb3Broadcast {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (p₀ : P) {m d b : ℕ} (hd : 1 ≤ d)
    (h2md : 2 * m + d + 2 * b < Fintype.card P) (h2dm : 2 * d + m + 2 * b < Fintype.card P) :
    SolvesStaticRB (rb3BroadcastProtocol P V p₀ m d b) p₀ m d b := by
  let π := rb3BroadcastProtocol P V p₀ m d b
  have hfst : ∀ B D T deliver adv (v₀ : V) r i,
      (staticPartialSyncState π B D T deliver adv (fun p ↦ if p = p₀ then some v₀ else none)
        r i).1 = if i = p₀ then some v₀ else none := by
    intro B D T deliver adv v₀ r
    induction r with
    | zero => intro i; rfl
    | succ r ih =>
      intro i
      change ((π.update r i _ _)).1 = _
      dsimp only [π, rb3BroadcastProtocol]
      split
      · exact ih i
      · exact ih i
      · exact ih i
  have hround : ∀ B D T (hf : ValidStaticFaults m d b B D T) (hp₀B : p₀ ∉ B)
      deliver adv (v₀ : V) (R : ℕ) (i : P),
      let st := staticPartialSyncState π B D T deliver adv
        (fun p ↦ if p = p₀ then some v₀ else none)
      let recvAt := fun r i q ↦
        if q ∈ B ∨ (q ∈ D ∧ i ∈ T q) then adv r q i
        else if deliver r q i then some (π.send r q (st r q) i)
        else none
      let tab := fun q₁ q₂ ↦ match recvAt (3 * R + 2) i q₂ with
        | some (.phase2 b2) => (b2 p₀ q₁).bind (fun f ↦ f p₀) | _ => none
      (∀ q₁ ∈ Finset.univ.erase p₀, q₁ ∉ B → (p₀ ∈ D → q₁ ∉ T p₀) →
        ∀ q₂ ∈ Finset.univ.erase q₁, q₂ ∉ B → q₂ ∉ D → (q₁ ∈ D → q₂ ∉ T q₁) →
        tab q₁ q₂ = some v₀ ∨ tab q₁ q₂ = none) ∧
      (∀ gst, IsStaticGST deliver B D T gst → gst ≤ 3 * R → i ∉ B →
        ∀ q₁ ∈ Finset.univ.erase p₀, q₁ ∉ B → q₁ ∉ D → (p₀ ∈ D → q₁ ∉ T p₀) →
        ∀ q₂ ∈ Finset.univ.erase q₁, q₂ ∉ B → q₂ ∉ D → tab q₁ q₂ = some v₀) := by
    intro B D T hf hp₀B deliver adv v₀ R i st recvAt tab
    have h0 : ∀ q₁, (p₀ ∈ D → q₁ ∉ T p₀) →
        (st (3 * R + 1) q₁).2.1 = some v₀ ∨ (st (3 * R + 1) q₁).2.1 = none := by
      intro q₁ hq₁T
      have hnot : ¬ (p₀ ∈ B ∨ (p₀ ∈ D ∧ q₁ ∈ T p₀)) := fun h ↦
        h.elim hp₀B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change (π.update (3 * R) q₁ (st (3 * R) q₁) (recvAt (3 * R) q₁)).2.1 = _ ∨
        (π.update (3 * R) q₁ (st (3 * R) q₁) (recvAt (3 * R) q₁)).2.1 = none
      simp only [π, rb3BroadcastProtocol, Nat.mul_mod_right, recvAt, hnot, ↓reduceIte]
      cases deliver (3 * R) p₀ q₁
      · exact Or.inr rfl
      · exact Or.inl (by simpa [st] using hfst B D T deliver adv v₀ (3 * R) p₀)
    have h0l : ∀ q₁, (p₀ ∈ D → q₁ ∉ T p₀) → deliver (3 * R) p₀ q₁ = true →
        (st (3 * R + 1) q₁).2.1 = some v₀ := by
      intro q₁ hq₁T hdel
      have hnot : ¬ (p₀ ∈ B ∨ (p₀ ∈ D ∧ q₁ ∈ T p₀)) := fun h ↦
        h.elim hp₀B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change (π.update (3 * R) q₁ (st (3 * R) q₁) (recvAt (3 * R) q₁)).2.1 = _
      simp only [π, rb3BroadcastProtocol, Nat.mul_mod_right, recvAt, hnot, hdel, ↓reduceIte]
      simpa [st] using hfst B D T deliver adv v₀ (3 * R) p₀
    have h1 : ∀ q₂ q₁, q₁ ∉ B → (p₀ ∈ D → q₁ ∉ T p₀) → (q₁ ∈ D → q₂ ∉ T q₁) →
        (st (3 * R + 2) q₂).2.2.1 q₁ = some v₀ ∨ (st (3 * R + 2) q₂).2.2.1 q₁ = none := by
      intro q₂ q₁ hq₁B hp₀T hq₁T
      have hm1 : (3 * R + 1) % 3 = 1 := by omega
      have hnot : ¬ (q₁ ∈ B ∨ (q₁ ∈ D ∧ q₂ ∈ T q₁)) := fun h ↦
        h.elim hq₁B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change (π.update (3 * R + 1) q₂ (st (3 * R + 1) q₂) (recvAt (3 * R + 1) q₂)).2.2.1 q₁ = _ ∨
        (π.update (3 * R + 1) q₂ (st (3 * R + 1) q₂) (recvAt (3 * R + 1) q₂)).2.2.1 q₁ = none
      simp only [π, rb3BroadcastProtocol, hm1, recvAt, hnot, ↓reduceIte]
      cases deliver (3 * R + 1) q₁ q₂
      · exact Or.inr rfl
      · exact h0 q₁ hp₀T
    have h1l : ∀ q₂ q₁, q₁ ∉ B → (p₀ ∈ D → q₁ ∉ T p₀) → (q₁ ∈ D → q₂ ∉ T q₁) →
        deliver (3 * R) p₀ q₁ = true → deliver (3 * R + 1) q₁ q₂ = true →
        (st (3 * R + 2) q₂).2.2.1 q₁ = some v₀ := by
      intro q₂ q₁ hq₁B hp₀T hq₁T hd0 hd1
      have hm1 : (3 * R + 1) % 3 = 1 := by omega
      have hnot : ¬ (q₁ ∈ B ∨ (q₁ ∈ D ∧ q₂ ∈ T q₁)) := fun h ↦
        h.elim hq₁B (fun ⟨hD, hT⟩ ↦ hq₁T hD hT)
      change (π.update (3 * R + 1) q₂ (st (3 * R + 1) q₂) (recvAt (3 * R + 1) q₂)).2.2.1 q₁ = _
      simp only [π, rb3BroadcastProtocol, hm1, recvAt, hnot, hd1, ↓reduceIte, Option.bind_some]
      exact h0l q₁ hp₀T hd0
    constructor
    · intro q₁ _ hq₁B hp₀T q₂ _ hq₂B hq₂D hq₁T
      have hm2 : (3 * R + 2) % 3 = 2 := by omega
      have hnot : ¬ (q₂ ∈ B ∨ (q₂ ∈ D ∧ i ∈ T q₂)) := fun h ↦ h.elim hq₂B (fun ⟨hD, _⟩ ↦ hq₂D hD)
      dsimp only [tab, recvAt]
      rw [ite_eq_right hnot]
      cases deliver (3 * R + 2) q₂ i
      · exact Or.inr rfl
      · simpa [π, rb3BroadcastProtocol, hm2] using h1 q₂ q₁ hq₁B hp₀T hq₁T
    · intro gst hgst hR hiB q₁ _ hq₁B hq₁D hp₀T q₂ _ hq₂B hq₂D
      have hm2 : (3 * R + 2) % 3 = 2 := by omega
      have hnot : ¬ (q₂ ∈ B ∨ (q₂ ∈ D ∧ i ∈ T q₂)) := fun h ↦ h.elim hq₂B (fun ⟨hD, _⟩ ↦ hq₂D hD)
      have hd0 : deliver (3 * R) p₀ q₁ = true := hgst (3 * R) hR p₀ hp₀B q₁ hq₁B hp₀T
      have hd1 : deliver (3 * R + 1) q₁ q₂ = true :=
        hgst (3 * R + 1) (by omega) q₁ hq₁B q₂ hq₂B (fun h ↦ absurd h hq₁D)
      have hd2 : deliver (3 * R + 2) q₂ i = true :=
        hgst (3 * R + 2) (by omega) q₂ hq₂B i hiB (fun h ↦ absurd h hq₂D)
      dsimp only [tab, recvAt]
      simp only [hnot, hd2, ↓reduceIte, π, rb3BroadcastProtocol, hm2, Option.bind_some]
      exact h1l q₂ q₁ hq₁B hp₀T (fun h ↦ absurd h hq₁D) hd0 hd1
  have hsafe_all : ∀ B D T (hf : ValidStaticFaults m d b B D T) (hp₀B : p₀ ∉ B)
      deliver adv (v₀ : V) (r : ℕ) (i : P) (w : V),
      (staticPartialSyncState π B D T deliver adv
        (fun p ↦ if p = p₀ then some v₀ else none) r i).2.2.2 = some w → w = v₀ := by
    intro B D T hf hp₀B deliver adv v₀ r
    induction r with
    | zero => intro _ w hw; cases hw
    | succ r ih =>
      intro i w hw
      let st := staticPartialSyncState π B D T deliver adv
        (fun p ↦ if p = p₀ then some v₀ else none)
      let recv := fun q ↦
        if q ∈ B ∨ (q ∈ D ∧ i ∈ T q) then adv r q i
        else if deliver r q i then some (π.send r q (st r q) i)
        else none
      have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hw' : (st r i).2.2.2 = some w := by
          change (π.update r i (st r i) recv).2.2.2 = some w at hw
          simpa only [π, rb3BroadcastProtocol, h0] using hw
        exact ih i w hw'
      · have hw' : (st r i).2.2.2 = some w := by
          change (π.update r i (st r i) recv).2.2.2 = some w at hw
          simpa only [π, rb3BroadcastProtocol, h1] using hw
        exact ih i w hw'
      · have hw' : (match (st r i).2.2.2 with
            | some v => some v
            | none => rb3 m d b p₀ fun q₁ q₂ ↦ match recv q₂ with
                | some (.phase2 b2) => (b2 p₀ q₁).bind (fun f ↦ f p₀)
                | _ => none) = some w := by
          change (π.update r i (st r i) recv).2.2.2 = some w at hw
          simpa only [π, rb3BroadcastProtocol, h2] using hw
        cases hprev : (st r i).2.2.2 with
        | some u =>
          rw [hprev] at hw'
          exact Option.some.inj hw' ▸ ih i u hprev
        | none =>
          rw [hprev] at hw'
          set q := r / 3
          have hrEq : r = 3 * q + 2 := by omega
          have hs := (hround B D T hf hp₀B deliver adv v₀ q i).1
          dsimp only [recv] at hw'
          rw [hrEq] at hw'
          exact rb3_safety hf.card_B hf.card_D hf.card_T h2md h2dm hd hs hw'
  refine ⟨?_, ?_⟩
  · intro B D T hf hp₀B deliver adv v₀ r i _ w hw
    simp only [staticPartialSyncDecision, rb3BroadcastProtocol, Option.map_eq_some_iff] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg some (hsafe_all B D T hf hp₀B deliver adv v₀ r i u hu)
  · intro B D T hf hp₀B deliver gst adv v₀ hgst i hiB
    let R := gst / 3 + 1
    let st := staticPartialSyncState π B D T deliver adv
      (fun p ↦ if p = p₀ then some v₀ else none)
    let recv := fun q ↦
      if q ∈ B ∨ (q ∈ D ∧ i ∈ T q) then adv (3 * R + 2) q i
      else if deliver (3 * R + 2) q i then some (π.send (3 * R + 2) q (st (3 * R + 2) q) i)
      else none
    refine ⟨3 * (R + 1), ?_⟩
    have hstep : 3 * (R + 1) = (3 * R + 2) + 1 := by omega
    have hm2 : (3 * R + 2) % 3 = 2 := by omega
    rw [hstep]
    change (π.output i (π.update (3 * R + 2) i (st (3 * R + 2) i) recv)) = some (some v₀)
    have hupd : π.output i (π.update (3 * R + 2) i (st (3 * R + 2) i) recv) =
        (match (st (3 * R + 2) i).2.2.2 with
          | some v => some v
          | none => rb3 m d b p₀ fun q₁ q₂ ↦ match recv q₂ with
              | some (.phase2 b2) => (b2 p₀ q₁).bind (fun f ↦ f p₀)
              | _ => none).map some := by
      simp only [π, rb3BroadcastProtocol, hm2]
    rw [hupd, Option.map_eq_some_iff]
    cases hprev : (st (3 * R + 2) i).2.2.2 with
    | some u =>
      exact ⟨u, rfl, congrArg some (hsafe_all B D T hf hp₀B deliver adv v₀ (3 * R + 2) i u hprev)⟩
    | none =>
      have hr := hround B D T hf hp₀B deliver adv v₀ R i
      have hlive := rb3_liveness hf.card_B hf.card_D hf.card_T h2md h2dm hd hr.1
        (hr.2 gst hgst (by omega) hiB)
      exact ⟨v₀, hlive, rfl⟩

private lemma static_five_partition {P : Type*} [Fintype P]
    (p₀ : P) {a c b e : ℕ} (he : 1 ≤ e) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ (a + 1) + c + 2 * b + e) :
    ∃ (k₀ : P) (S₁ S₂ S₃ S₄ S₅ : Finset P),
      p₀ ∈ S₁ ∧ k₀ ∈ S₅ ∧
      (∀ x : P, x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃ ∨ x ∈ S₄ ∨ x ∈ S₅) ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧ Disjoint S₁ S₅ ∧
      Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₂ S₅ ∧
      Disjoint S₃ S₄ ∧ Disjoint S₃ S₅ ∧ Disjoint S₄ S₅ ∧
      S₁.card ≤ a + 1 ∧ S₂.card ≤ c ∧ S₃.card ≤ b ∧ S₄.card ≤ b ∧ S₅.card ≤ e := by
  classical
  let L : List P := (Finset.univ.erase p₀).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLlen : L.length = Fintype.card P - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
  have hLmem : ∀ x : P, x ∈ L ↔ x ≠ p₀ := fun x ↦ by simp [L]
  cases hL : L with
  | nil => rw [hL] at hLlen; simp at hLlen; omega
  | cons k₀ rest =>
    rw [hL] at hLnodup hLlen hLmem
    have hk₀ne : k₀ ≠ p₀ := (hLmem k₀).mp (by simp)
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hLnodup).2
    have hk₀_nr : k₀ ∉ rest := (List.nodup_cons.mp hLnodup).1
    have hp₀_nr : p₀ ∉ rest := fun hp ↦ (hLmem p₀).mp (by simp [hp]) rfl
    let s₁ := rest.take a; let r₁ := rest.drop a
    let s₂ := r₁.take c; let r₂ := r₁.drop c
    let s₃ := r₂.take b; let r₃ := r₂.drop b
    let s₄ := r₃.take b; let s₅ := r₃.drop b
    have hcat : rest = s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by
      simp only [s₁, r₁, s₂, r₂, s₃, r₃, s₄, s₅, List.take_append_drop]
    have hnd1 : (s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅)))).Nodup := by rwa [← hcat]
    have hnd2 : (s₂ ++ (s₃ ++ (s₄ ++ s₅))).Nodup := (List.nodup_append.mp hnd1).2.1
    have hnd3 : (s₃ ++ (s₄ ++ s₅)).Nodup := (List.nodup_append.mp hnd2).2.1
    have hnd4 : (s₄ ++ s₅).Nodup := (List.nodup_append.mp hnd3).2.1
    have hp₀_s : p₀ ∉ s₁ ∧ p₀ ∉ s₂ ∧ p₀ ∉ s₃ ∧ p₀ ∉ s₄ ∧ p₀ ∉ s₅ := by
      have : p₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by rwa [← hcat]
      simpa [not_or] using this
    have hk₀_s : k₀ ∉ s₁ ∧ k₀ ∉ s₂ ∧ k₀ ∉ s₃ ∧ k₀ ∉ s₄ ∧ k₀ ∉ s₅ := by
      have : k₀ ∉ s₁ ++ (s₂ ++ (s₃ ++ (s₄ ++ s₅))) := by rwa [← hcat]
      simpa [not_or] using this
    let S₁ : Finset P := insert p₀ s₁.toFinset
    let S₂ : Finset P := s₂.toFinset
    let S₃ : Finset P := s₃.toFinset
    let S₄ : Finset P := s₄.toFinset
    let S₅ : Finset P := insert k₀ s₅.toFinset
    refine ⟨k₀, S₁, S₂, S₃, S₄, S₅, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x = p₀
      · exact Or.inl (by simp [S₁, hx])
      · rcases List.mem_cons.mp ((hLmem x).mpr hx) with rfl | hxr
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_self _ _))))
        · rw [hcat] at hxr; simp only [List.mem_append] at hxr
          rcases hxr with h1 | h2 | h3 | h4 | h5
          · exact Or.inl (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h1))
          · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
          · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h5)))))
    · exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [S₁, S₂, Finset.mem_insert, List.mem_toFinset] at h1 h2
        rcases h1 with rfl | h1'
        · exact hp₀_s.2.1 h2
        · exact (List.nodup_append.mp hnd1).2.2 x h1' x (by simp [h2]) rfl
    · exact Finset.disjoint_left.mpr fun x h1 h3 ↦ by
        simp only [S₁, S₃, Finset.mem_insert, List.mem_toFinset] at h1 h3
        rcases h1 with rfl | h1'
        · exact hp₀_s.2.2.1 h3
        · exact (List.nodup_append.mp hnd1).2.2 x h1' x (by simp [h3]) rfl
    · exact Finset.disjoint_left.mpr fun x h1 h4 ↦ by
        simp only [S₁, S₄, Finset.mem_insert, List.mem_toFinset] at h1 h4
        rcases h1 with rfl | h1'
        · exact hp₀_s.2.2.2.1 h4
        · exact (List.nodup_append.mp hnd1).2.2 x h1' x (by simp [h4]) rfl
    · exact Finset.disjoint_left.mpr fun x h1 h5 ↦ by
        simp only [S₁, S₅, Finset.mem_insert, List.mem_toFinset] at h1 h5
        rcases h1 with rfl | h1' <;> rcases h5 with rfl | h5'
        · exact hk₀ne rfl
        · exact hp₀_s.2.2.2.2 h5'
        · exact hk₀_s.1 h1'
        · exact (List.nodup_append.mp hnd1).2.2 x h1' x (by simp [h5']) rfl
    · exact Finset.disjoint_left.mpr fun x h2 h3 ↦
        (List.nodup_append.mp hnd2).2.2 x (List.mem_toFinset.mp h2) x
          (by simp [List.mem_toFinset.mp h3]) rfl
    · exact Finset.disjoint_left.mpr fun x h2 h4 ↦
        (List.nodup_append.mp hnd2).2.2 x (List.mem_toFinset.mp h2) x
          (by simp [List.mem_toFinset.mp h4]) rfl
    · exact Finset.disjoint_left.mpr fun x h2 h5 ↦ by
        simp only [S₂, S₅, Finset.mem_insert, List.mem_toFinset] at h2 h5
        rcases h5 with rfl | h5'
        · exact hk₀_s.2.1 h2
        · exact (List.nodup_append.mp hnd2).2.2 x h2 x (by simp [h5']) rfl
    · exact Finset.disjoint_left.mpr fun x h3 h4 ↦
        (List.nodup_append.mp hnd3).2.2 x (List.mem_toFinset.mp h3) x
          (by simp [List.mem_toFinset.mp h4]) rfl
    · exact Finset.disjoint_left.mpr fun x h3 h5 ↦ by
        simp only [S₃, S₅, Finset.mem_insert, List.mem_toFinset] at h3 h5
        rcases h5 with rfl | h5'
        · exact hk₀_s.2.2.1 h3
        · exact (List.nodup_append.mp hnd3).2.2 x h3 x (by simp [h5']) rfl
    · exact Finset.disjoint_left.mpr fun x h4 h5 ↦ by
        simp only [S₄, S₅, Finset.mem_insert, List.mem_toFinset] at h4 h5
        rcases h5 with rfl | h5'
        · exact hk₀_s.2.2.2.1 h4
        · exact (List.nodup_append.mp hnd4).2.2 x h4 x h5' rfl
    · dsimp only [S₁]; have := Finset.card_insert_le p₀ s₁.toFinset
      have := List.toFinset_card_le s₁; have : s₁.length ≤ a := List.length_take_le _ _; omega
    · exact (List.toFinset_card_le s₂).trans (List.length_take_le _ _)
    · exact (List.toFinset_card_le s₃).trans (List.length_take_le _ _)
    · exact (List.toFinset_card_le s₄).trans (List.length_take_le _ _)
    · dsimp only [S₅]; have := Finset.card_insert_le k₀ s₅.toFinset
      have := List.toFinset_card_le s₅
      have : s₅.length = rest.length - a - c - b - b := by simp [s₅, r₃, r₂, r₁]; omega
      simp only [List.length_cons] at hLlen; omega

/-- **Necessity of `2m + d + 2b < n` and `2d + m + 2b < n` for static Reliable Broadcast**
(directly using the static synchronous `GST = 0` indistinguishability scenarios of Lemmas 3 & 4).
-/
theorem not_solvesStaticRB_of_le {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    (π : PartialSyncProtocol P (Option V) S M) {p₀ : P} {m d b : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P)
    (hle : Fintype.card P ≤ 2 * m + d + 2 * b ∨ Fintype.card P ≤ 2 * d + m + 2 * b) :
    ¬ SolvesStaticRB π p₀ m d b := by
  intro hrb
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have hcontra : ∀ (B₁ D₁ B₂ D₂ : Finset P) (T₁ T₂ : P → Finset P) (k₀ : P)
      (hf₁ : ValidStaticFaults m d b B₁ D₁ T₁) (hf₂ : ValidStaticFaults m d b B₂ D₂ T₂)
      (hp₁ : p₀ ∉ B₁) (hp₂ : p₀ ∉ B₂) (hk₁ : k₀ ∉ B₁) (hk₂ : k₀ ∉ B₂)
      (adv₁ adv₂ : ℕ → P → P → Option M),
      (∀ r : ℕ, staticPartialSyncState π B₁ D₁ T₁ (fun _ _ _ ↦ true) adv₁
          (fun p ↦ if p = p₀ then some v₀ else none) r k₀ =
        staticPartialSyncState π B₂ D₂ T₂ (fun _ _ _ ↦ true) adv₂
          (fun p ↦ if p = p₀ then some v₁ else none) r k₀) → False := by
    intro B₁ D₁ B₂ D₂ T₁ T₂ k₀ hf₁ hf₂ hp₁ hp₂ hk₁ hk₂ adv₁ adv₂ heq
    obtain ⟨r, hr⟩ := hrb.liveness B₁ D₁ T₁ hf₁ hp₁ (fun _ _ _ ↦ true) 0 adv₁ v₀
      (fun _ _ _ _ _ _ _ ↦ rfl) k₀ hk₁
    have hr2 : staticPartialSyncDecision π B₂ D₂ T₂ (fun _ _ _ ↦ true) adv₂
        (fun p ↦ if p = p₀ then some v₁ else none) r k₀ = some (some v₀) := by
      simpa [staticPartialSyncDecision, heq r] using hr
    have hEq := hrb.safety B₂ D₂ T₂ hf₂ hp₂ (fun _ _ _ ↦ true) adv₂ v₁ r k₀ hk₂ (some v₀) hr2
    exact hne (Option.some.inj hEq)
  rcases hle with hle1 | hle2
  · -- Partition P = G ∪ H ∪ I ∪ J ∪ K (Lemma 3).
    obtain ⟨k₀, G, H, I, J, K, hp₀G, hk₀K, hcover, hGH, hGI, hGJ, hGK, hHI, hHJ, hHK, hIJ, hIK,
        hJK, hcardG, hcardH, hcardI, hcardJ, hcardK⟩ :=
      static_five_partition p₀ (a := m - 1) (c := m) (b := b) (e := d) hd hn2 (by omega)
    let couple : ℕ → (P → S) × (P → S) := Nat.rec
      (fun i ↦ π.init i (if i = p₀ then some v₀ else none),
       fun i ↦ π.init i (if i = p₀ then some v₁ else none))
      (fun r prev ↦
        (fun i ↦ π.update r i (prev.1 i) fun j ↦
          if j ∈ J ∨ (j ∈ H ∧ i ∈ K) then some (π.send r j (prev.2 j) i)
          else some (π.send r j (prev.1 j) i),
         fun i ↦ π.update r i (prev.2 i) fun j ↦
          if j ∈ I ∨ (j ∈ G ∧ i ∈ K) then some (π.send r j (prev.1 j) i)
          else some (π.send r j (prev.2 j) i)))
    let advA : ℕ → P → P → Option M := fun r j i ↦ some (π.send r j ((couple r).2 j) i)
    let advB : ℕ → P → P → Option M := fun r j i ↦ some (π.send r j ((couple r).1 j) i)
    have hstA : ∀ r i, staticPartialSyncState π J H (fun _ ↦ K) (fun _ _ _ ↦ true) advA
        (fun p ↦ if p = p₀ then some v₀ else none) r i = (couple r).1 i := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih => intro i; simp only [staticPartialSyncState, couple, ↓reduceIte, advA, ih]
    have hstB : ∀ r i, staticPartialSyncState π I G (fun _ ↦ K) (fun _ _ _ ↦ true) advB
        (fun p ↦ if p = p₀ then some v₁ else none) r i = (couple r).2 i := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih => intro i; simp only [staticPartialSyncState, couple, ↓reduceIte, advB, ih]
    have hcouple_K : ∀ r, ∀ k ∈ K, (couple r).1 k = (couple r).2 k := by
      intro r; induction r with
      | zero =>
        intro k hk
        have hkne : k ≠ p₀ := fun h ↦ Finset.disjoint_left.mp hGK hp₀G (h ▸ hk)
        simp [couple, hkne]
      | succ r ih =>
        intro k hk
        change π.update r k ((couple r).1 k) (fun j ↦
            if j ∈ J ∨ (j ∈ H ∧ k ∈ K) then some (π.send r j ((couple r).2 j) k)
            else some (π.send r j ((couple r).1 j) k)) =
          π.update r k ((couple r).2 k) (fun j ↦
            if j ∈ I ∨ (j ∈ G ∧ k ∈ K) then some (π.send r j ((couple r).1 j) k)
            else some (π.send r j ((couple r).2 j) k))
        rw [ih k hk]
        congr 1
        funext j
        rcases hcover j with hjG | hjH | hjI | hjJ | hjK
        · have h1 : j ∉ J := Finset.disjoint_left.mp hGJ hjG
          have h2 : j ∉ H := Finset.disjoint_left.mp hGH hjG
          simp [h1, h2, hjG, hk]
        · have h1 : j ∉ I := Finset.disjoint_left.mp hHI hjH
          have h2 : j ∉ G := Finset.disjoint_right.mp hGH hjH
          simp [hjH, hk, h1, h2]
        · have h1 : j ∉ J := Finset.disjoint_left.mp hIJ hjI
          have h2 : j ∉ H := Finset.disjoint_right.mp hHI hjI
          simp [h1, h2, hjI]
        · have h1 : j ∉ I := Finset.disjoint_right.mp hIJ hjJ
          have h2 : j ∉ G := Finset.disjoint_right.mp hGJ hjJ
          simp [hjJ, h1, h2]
        · have h1 : j ∉ J := Finset.disjoint_right.mp hJK hjK
          have h2 : j ∉ H := Finset.disjoint_right.mp hHK hjK
          have h3 : j ∉ I := Finset.disjoint_right.mp hIK hjK
          have h4 : j ∉ G := Finset.disjoint_right.mp hGK hjK
          simp [h1, h2, h3, h4, ih j hjK]
    exact hcontra J H I G (fun _ ↦ K) (fun _ ↦ K) k₀
      ⟨hHJ.symm, hcardJ, hcardH, fun _ _ ↦ hcardK⟩
      ⟨hGI.symm, hcardI, by omega, fun _ _ ↦ hcardK⟩
      (Finset.disjoint_left.mp hGJ hp₀G) (Finset.disjoint_left.mp hGI hp₀G)
      (Finset.disjoint_right.mp hJK hk₀K) (Finset.disjoint_right.mp hIK hk₀K)
      advA advB (fun r ↦ by rw [hstA, hstB]; exact hcouple_K r k₀ hk₀K)
  · -- Partition P = G ∪ I ∪ J ∪ K ∪ H (Lemma 4 / Appendix A).
    obtain ⟨h₀, G, Iset, Jset, Kset, Hset, hp₀G, hh₀H, hcover, hGI, hGJ, hGK, hGH, hIJ, hIK, hIH,
        hJK, hJH, hKH, hcardG, hcardI, hcardJ, hcardK, hcardH⟩ :=
      static_five_partition p₀ (a := m - 1) (c := d) (b := b) (e := d) hd hn2 (by omega)
    let couple : ℕ → (P → S) × (P → S) := Nat.rec
      (fun i ↦ π.init i (if i = p₀ then some v₀ else none),
       fun i ↦ π.init i (if i = p₀ then some v₁ else none))
      (fun r prev ↦
        (fun i ↦ π.update r i (prev.1 i) fun j ↦
          if j ∈ Jset ∨ (j ∈ G ∧ i ∈ Hset) then some (π.send r j (prev.2 j) i)
          else some (π.send r j (prev.1 j) i),
         fun i ↦ π.update r i (prev.2 i) fun j ↦
          if j ∈ Kset ∨ (j ∈ G ∧ i ∈ Iset) then some (π.send r j (prev.1 j) i)
          else some (π.send r j (prev.2 j) i)))
    let advA : ℕ → P → P → Option M := fun r j i ↦ some (π.send r j ((couple r).2 j) i)
    let advB : ℕ → P → P → Option M := fun r j i ↦ some (π.send r j ((couple r).1 j) i)
    have hstA : ∀ r i, staticPartialSyncState π Jset G (fun _ ↦ Hset) (fun _ _ _ ↦ true) advA
        (fun p ↦ if p = p₀ then some v₀ else none) r i = (couple r).1 i := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih => intro i; simp only [staticPartialSyncState, couple, ↓reduceIte, advA, ih]
    have hstB : ∀ r i, staticPartialSyncState π Kset G (fun _ ↦ Iset) (fun _ _ _ ↦ true) advB
        (fun p ↦ if p = p₀ then some v₁ else none) r i = (couple r).2 i := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih => intro i; simp only [staticPartialSyncState, couple, ↓reduceIte, advB, ih]
    have hcouple_HI : ∀ r, ∀ q, (q ∈ Hset ∨ q ∈ Iset) → (couple r).1 q = (couple r).2 q := by
      intro r; induction r with
      | zero =>
        intro q hq
        have hqne : q ≠ p₀ := fun h ↦ by
          rcases hq with hH | hI
          · exact Finset.disjoint_left.mp hGH hp₀G (h ▸ hH)
          · exact Finset.disjoint_left.mp hGI hp₀G (h ▸ hI)
        simp [couple, hqne]
      | succ r ih =>
        intro q hq
        change π.update r q ((couple r).1 q) (fun j ↦
            if j ∈ Jset ∨ (j ∈ G ∧ q ∈ Hset) then some (π.send r j ((couple r).2 j) q)
            else some (π.send r j ((couple r).1 j) q)) =
          π.update r q ((couple r).2 q) (fun j ↦
            if j ∈ Kset ∨ (j ∈ G ∧ q ∈ Iset) then some (π.send r j ((couple r).1 j) q)
            else some (π.send r j ((couple r).2 j) q))
        rw [ih q hq]
        congr 1
        funext j
        rcases hcover j with hjG | hjI | hjJ | hjK | hjH
        · have h1 : j ∉ Jset := Finset.disjoint_left.mp hGJ hjG
          have h2 : j ∉ Kset := Finset.disjoint_left.mp hGK hjG
          rcases hq with hqH | hqI
          · have hqnI : q ∉ Iset := Finset.disjoint_right.mp hIH hqH
            simp [h1, h2, hjG, hqH, hqnI]
          · have hqnH : q ∉ Hset := Finset.disjoint_left.mp hIH hqI
            simp [h1, h2, hjG, hqI, hqnH]
        · have h1 : j ∉ Jset := Finset.disjoint_left.mp hIJ hjI
          have h2 : j ∉ Kset := Finset.disjoint_left.mp hIK hjI
          have h3 : j ∉ G := Finset.disjoint_right.mp hGI hjI
          simp [h1, h2, h3, ih j (Or.inr hjI)]
        · have h1 : j ∉ Kset := Finset.disjoint_left.mp hJK hjJ
          have h2 : j ∉ G := Finset.disjoint_right.mp hGJ hjJ
          simp [hjJ, h1, h2]
        · have h1 : j ∉ Jset := Finset.disjoint_right.mp hJK hjK
          have h2 : j ∉ G := Finset.disjoint_right.mp hGK hjK
          simp [h1, h2, hjK]
        · have h1 : j ∉ Jset := Finset.disjoint_right.mp hJH hjH
          have h2 : j ∉ Kset := Finset.disjoint_right.mp hKH hjH
          have h3 : j ∉ G := Finset.disjoint_right.mp hGH hjH
          simp [h1, h2, h3, ih j (Or.inl hjH)]
    exact hcontra Jset G Kset G (fun _ ↦ Hset) (fun _ ↦ Iset) h₀
      ⟨hGJ.symm, hcardJ, by omega, fun _ _ ↦ hcardH⟩
      ⟨hGK.symm, hcardK, by omega, fun _ _ ↦ hcardI⟩
      (Finset.disjoint_left.mp hGJ hp₀G) (Finset.disjoint_left.mp hGK hp₀G)
      (Finset.disjoint_right.mp hJH hh₀H) (Finset.disjoint_right.mp hKH hh₀H)
      advA advB (fun r ↦ by rw [hstA, hstB]; exact hcouple_HI r h₀ (Or.inl hh₀H))

/-- **Tight characterization of eventually synchronous static Reliable Broadcast**
(`m, d ≥ 1`, `n ≥ 2`): solvable if and only if `2m + d + 2b < n` and `2d + m + 2b < n`. -/
theorem solvableStaticRB_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (p₀ : P) {m d b : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P) :
    (∃ (S M : Type (max u v)) (π : PartialSyncProtocol P (Option V) S M),
      SolvesStaticRB π p₀ m d b) ↔
    2 * m + d + 2 * b < Fintype.card P ∧ 2 * d + m + 2 * b < Fintype.card P := by
  classical
  constructor
  · rintro ⟨_, _, π, hrb⟩
    by_contra hnot
    have hle : Fintype.card P ≤ 2 * m + d + 2 * b ∨ Fintype.card P ≤ 2 * d + m + 2 * b := by omega
    exact not_solvesStaticRB_of_le π hm hd hn2 hle hrb
  · rintro ⟨h1, h2⟩
    exact ⟨Option V × Option V × (P → Option V) × Option V, RB3Msg P (Option V),
      rb3BroadcastProtocol P V p₀ m d b, solvesStaticRB_rb3Broadcast p₀ hd h1 h2⟩

/-- **Appendix D Theorem (`main.tex:1352-1361`) — Tight Eventually Synchronous Characterization**:
for a static `(n, m, d, b)`-system with `m, d ≥ 1`, `n ≥ 2`, and nontrivial value domain `V`,
both eventually synchronous Reliable Broadcast (`SolvesStaticRB`) and eventually synchronous
multi-source Byzantine consensus (`SolvesStaticPartialSync`, instantiated via `CslibFrontier`'s
`byzQuorumProtocol` over `RB₃`) are solvable if and only if
`n > max {2m + d, 2d + m, b} + 2b`. -/
theorem appendixD_static_esyn_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (p₀ : P) {m d b : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn2 : 2 ≤ Fintype.card P) :
    ((∃ (S₁ M₁ : Type (max u v)) (π₁ : PartialSyncProtocol P (Option V) S₁ M₁),
        SolvesStaticRB π₁ p₀ m d b) ∧
     (∃ (S₂ M₂ : Type (max u v)) (π₂ : PartialSyncProtocol P V S₂ M₂),
        SolvesStaticPartialSync π₂ m d b)) ↔
    resilienceBound m d b < Fintype.card P := by
  classical
  constructor
  · rintro ⟨⟨_, _, π₁, hrb⟩, ⟨_, _, π₂, hcon⟩⟩
    rw [resilienceBound_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact not_solvesStaticRB_of_le π₁ hm hd hn2 (Or.inl (not_lt.mp h)) hrb
    · by_contra h; exact not_solvesStaticRB_of_le π₁ hm hd hn2 (Or.inr (not_lt.mp h)) hrb
    · by_contra h; exact not_solvesStaticPartialSync_of_le_three_b π₂ hn2 (not_lt.mp h) hcon
  · intro hn
    have ⟨h2md, h2dm, _⟩ := resilienceBound_lt_iff.mp hn
    exact ⟨⟨_, _, rb3BroadcastProtocol P V p₀ m d b, solvesStaticRB_rb3Broadcast p₀ hd h2md h2dm⟩,
      exists_solvesStaticPartialSync_of_resilienceBound_lt P V hd hn⟩

/-- **Partial-synchrony model note**: single-transmitter Byzantine agreement with unknown `GST`
cannot simultaneously enforce non-Byzantine-transmitter validity and termination when `p₀ ∈ B` is
silent, for any `n ≥ 2` and `b ≥ 1` (even with `m = d = 0`). This explains why Appendix D's
PBFT-based sufficiency uses multi-source validity (`SolvesStaticPartialSync`). -/
theorem not_singleTransmitter_esyn_of_pos_b {P V S M : Type*} [Fintype P] [DecidableEq P]
    [Nontrivial V] (π : PartialSyncProtocol P (Option V) S M) {p₀ : P} {b : ℕ}
    (hb : 1 ≤ b) (hn2 : 2 ≤ Fintype.card P) :
    ¬ ((∀ (B : Finset P), B.card ≤ b → p₀ ∉ B → ∀ deliver adv (v₀ : V) r, ∀ i ∉ B, ∀ w : Option V,
          π.byzantineDecision B deliver adv (fun p ↦ if p = p₀ then some v₀ else none) r i =
            some w → w = some v₀) ∧
       (∀ (B : Finset P), B.card ≤ b → ∀ deliver gst adv (v₀ : V), IsGST deliver B gst →
          ∀ i ∉ B, ∃ r, (π.byzantineDecision B deliver adv
            (fun p ↦ if p = p₀ then some v₀ else none) r i).isSome = true)) := by
  rintro ⟨hval, hterm⟩
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have hex : (Finset.univ.erase p₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
    omega
  obtain ⟨q, hq⟩ := hex
  have hqne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
  -- Run 1: p₀ ∈ B = {p₀} is completely silent, GST = 0. So q decides some w at round R.
  obtain ⟨R, hR⟩ := hterm {p₀} (by simp [hb]) (fun _ _ _ ↦ true) 0 (fun _ _ _ ↦ none) v₀
    (fun _ _ _ _ _ _ ↦ rfl) q (by simp [hqne])
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hR
  -- Pick v* ≠ w (either v₀ or v₁).
  have hv_pick : ∃ vStar : V, w ≠ some vStar := by
    by_cases h0 : w = some v₀
    · exact ⟨v₁, fun h1 ↦ hne (Option.some.inj (h0.symm.trans h1))⟩
    · exact ⟨v₀, h0⟩
  obtain ⟨vStar, hwne⟩ := hv_pick
  -- Run 2: B = ∅, p₀ has input vStar, deliver drops all messages from p₀ for rounds < R,
  -- and heals at GST = R. Every process i ≠ p₀ has the identical state through round R.
  let del2 : ℕ → P → P → Bool := fun r j _ ↦ if r < R ∧ j = p₀ then false else true
  have hgst2 : IsGST del2 ∅ R := fun r hr j _ _ _ ↦ by
    have : ¬ r < R := not_lt.mpr hr
    simp [del2, this]
  have hsame : ∀ r ≤ R, ∀ i ≠ p₀,
      π.byzantineState ∅ del2 (fun _ _ _ ↦ none) (fun p ↦ if p = p₀ then some vStar else none) r i =
      π.byzantineState {p₀} (fun _ _ _ ↦ true) (fun _ _ _ ↦ none)
        (fun p ↦ if p = p₀ then some v₀ else none) r i := by
    intro r
    induction r with
    | zero => intro _ i hi; simp [PartialSyncProtocol.byzantineState, hi]
    | succ r ih =>
      intro hr i hi
      have hrlt : r < R := by omega
      simp only [PartialSyncProtocol.byzantineState, Finset.notMem_empty, ↓reduceIte]
      rw [ih (by omega) i hi]
      congr 1
      funext j
      by_cases hj : j = p₀
      · subst hj; simp [del2, hrlt]
      · simp only [Finset.mem_singleton, hj, ↓reduceIte]
        have hdel : del2 r j i = true := by simp [del2, hj]
        rw [hdel, ih (by omega) j hj]
        rfl
  have hdec2 : π.byzantineDecision ∅ del2 (fun _ _ _ ↦ none)
      (fun p ↦ if p = p₀ then some vStar else none) R q = some w := by
    simpa [PartialSyncProtocol.byzantineDecision, hsame R le_rfl q hqne] using hw
  exact hwne (hval ∅ (Nat.zero_le b) (by simp) del2 (fun _ _ _ ↦ none) vStar R q (by simp) w hdec2)

end AppendixDCharacterization

end Papers.arxiv_1511_08232
