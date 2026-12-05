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

public import Papers.arxiv_1511_08232.TimeOptimality
import Mathlib.Tactic.Linarith

/-!
# Early-Deciding Byzantine Agreement (Appendix C: `app-early`)

Formalizes Appendix C (`app-early`, `main.tex:1209-1245`) of Wang, Delporte-Gallet, Fauconnier,
Guerraoui, and Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), under
standard Lean axioms:

* **Statement-typo witness (`not_earlyBA_literal_d_bound`)**: refutes the literal
  `min {2(f + 2), 2(d + 1)}` and `min {3(f + 2), 3(d + 1)}` expressions printed in the theorem
  statement (`main.tex:1221-1222`, where `d` is a typographical slip for `b`, as confirmed by
  the proof at `main.tex:1242`) via Theorem 4 (`not_solvesBA_b_add_one_rounds`) on
  `(n, m, d, b) = (32, 1, 1, 10)`.
* **Self-contained early-deciding `OM(b)` (`earlyOM`, `solvesEarlyBA_earlyOM`)**: proves from
  first principles (under standard Lean axioms) that an `(n, 0, 0, b)`-system with `3b < n`
  solves early-deciding Byzantine agreement in `min {f + 2, b + 1}` rounds when `f = |B|` actual
  Byzantine failures occur.
* **Repaired Appendix C Theorem (`solvesEarlyBA_lm2`, `solvesEarlyBA_lm3`)**: composes `earlyOM`
  with the sound `2`-round (`macroViewLM2`) and `3`-round (`macroViewLM3`) macro-round compilers
  to achieve early decision in:
  - `min {2(f + 2), 2(b + 1)}` rounds when `n ≥ max {2m + 2d, b + 1} + 2b` and `n ≥ 2`,
  - `min {3(f + 2), 3(b + 1)}` rounds when `n > max {2m + d, 2d + m, b} + 2b` and `n ≥ 2`.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### Early-deciding algorithm specification -/

/-- An early-deciding algorithm with maximum round horizon `K`: at each round `r ≤ K`, process `p`
examines its `r`-round view and either decides (`some v`) or continues (`none`). -/
abbrev EarlyAlgorithm (P V : Type*) (K : ℕ) :=
  (r : ℕ) → r ≤ K → P → View P V r → Option V

/-- Specification of early-deciding Byzantine agreement with worst-case horizon `K` and
actual-faults round bound `bound : ℕ → ℕ` (where `f = B.card` is the actual number of Byzantine
processes in the execution). -/
structure SolvesEarlyBA {P V : Type*} (p₀ : P) (m d b K : ℕ) (bound : ℕ → ℕ)
    (A : EarlyAlgorithm P V K) : Prop where
  /-- Once a non-Byzantine process decides `v`, it never changes its decision in later rounds. -/
  irrevocable : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b K B D σ → ∀ p ∉ B,
    ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ K) (hr₂ : r₂ ≤ K), r₁ ≤ r₂ →
    ∀ v : V, A r₁ hr₁ p (viewOf σ r₁ p) = some v → A r₂ hr₂ p (viewOf σ r₂ p) = some v
  /-- Every non-Byzantine process decides by round `bound B.card ≤ K`. -/
  decides_by : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b K B D σ → ∀ p ∉ B,
    ∃ hr : bound B.card ≤ K, (A (bound B.card) hr p (viewOf σ (bound B.card) p)).isSome
  /-- Validity: if `p₀ ∉ B`, any value decided by a non-Byzantine process equals `σ []`. -/
  validity : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b K B D σ → p₀ ∉ B → ∀ p ∉ B,
    ∀ (r : ℕ) (hr : r ≤ K) (v : V), A r hr p (viewOf σ r p) = some v → v = σ []
  /-- Agreement: any two non-Byzantine processes that decide output the same value. -/
  agreement : ∀ (σ : Scenario P V) (B D : Finset P),
    IsScenarioWith p₀ m d b K B D σ → ∀ p ∉ B, ∀ q ∉ B,
    ∀ (r₁ : ℕ) (hr₁ : r₁ ≤ K) (r₂ : ℕ) (hr₂ : r₂ ≤ K) (v₁ v₂ : V),
      A r₁ hr₁ p (viewOf σ r₁ p) = some v₁ → A r₂ hr₂ q (viewOf σ r₂ q) = some v₂ → v₁ = v₂

/-! ### Disproof of the literal `d` typo in Appendix C (`main.tex:1221-1222`) -/

section DisproofLiteralTypo

private def extendScenario {P V : Type*} (r₀ : ℕ) (σ : Scenario P V) : Scenario P V :=
  fun u ↦ σ (u.take r₀)

private lemma extendScenario_admissible {P V : Type*} {p₀ : P} {m d b r₀ K : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b r₀ B D σ) :
    IsScenarioWith p₀ m d b K B D (extendScenario r₀ σ) := by
  refine ⟨hσ.disjoint, hσ.card_B, hσ.card_D, ?_, ?_⟩
  · intro u _ hxB hxD q
    by_cases hu : u.length < r₀
    · have h1 : (u ++ [q]).length ≤ r₀ := by simp; omega
      simp only [extendScenario, List.take_of_length_le (le_of_lt hu), List.take_of_length_le h1]
      exact hσ.correct_honest u hu hxB hxD q
    · have hge : r₀ ≤ u.length := not_lt.mp hu
      simp only [extendScenario, List.take_append_of_le_length hge]
  · intro p hpD l _
    by_cases hl : l < r₀
    · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p hpD l hl
      refine ⟨T, hT, fun u hu hlast q hq ↦ ?_⟩
      have h1 : (u ++ [q]).length ≤ r₀ := by simp; omega
      have h2 : u.length ≤ r₀ := by omega
      simp only [extendScenario, List.take_of_length_le h1, List.take_of_length_le h2]
      exact hrel u hu hlast q hq
    · refine ⟨∅, by simp, fun u hu _ q _ ↦ ?_⟩
      have hge : r₀ ≤ u.length := by omega
      simp only [extendScenario, List.take_append_of_le_length hge]

private lemma viewOf_extendScenario {P V : Type*} (r₀ : ℕ) (σ : Scenario P V) (p : P) :
    viewOf (extendScenario r₀ σ) r₀ p = viewOf σ r₀ p := by
  funext u hu
  have h1 : (u ++ [p]).length ≤ r₀ := by simp; omega
  simp [viewOf_apply, extendScenario, List.take_of_length_le h1]

/-- Any early-deciding algorithm that decides by some uniform round `r₀ ≤ K` induces a standard
`r₀`-round Byzantine agreement algorithm. -/
theorem solvesBA_of_solvesEarlyBA_uniform {P V : Type*} [Nonempty V]
    {p₀ : P} {m d b K r₀ : ℕ} {bound : ℕ → ℕ} {A : EarlyAlgorithm P V K}
    (hA : SolvesEarlyBA p₀ m d b K bound A) (hr₀ : r₀ ≤ K)
    (hle : ∀ f ≤ b, bound f ≤ r₀) :
    ∃ F : Algorithm P V r₀, SolvesBA p₀ m d b r₀ F := by
  obtain ⟨bot⟩ := ‹Nonempty V›
  refine ⟨fun p v ↦ (A r₀ hr₀ p v).getD bot, ?_, ?_⟩
  · intro σ B D hσ hp₀ p hpB
    have hσK : IsScenarioWith p₀ m d b K B D (extendScenario r₀ σ) :=
      extendScenario_admissible hσ
    obtain ⟨hbK, hsome⟩ := hA.decides_by (extendScenario r₀ σ) B D hσK p hpB
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hv_r0 : A r₀ hr₀ p (viewOf (extendScenario r₀ σ) r₀ p) = some v :=
      hA.irrevocable (extendScenario r₀ σ) B D hσK p hpB hbK hr₀ (hle B.card hσ.card_B) v hv
    have hvalid := hA.validity (extendScenario r₀ σ) B D hσK hp₀ p hpB r₀ hr₀ v hv_r0
    rw [viewOf_extendScenario] at hv_r0
    simpa [hv_r0, extendScenario] using hvalid
  · intro σ B D hσ p hpB q hqB
    have hσK : IsScenarioWith p₀ m d b K B D (extendScenario r₀ σ) :=
      extendScenario_admissible hσ
    obtain ⟨hbKp, hsomep⟩ := hA.decides_by (extendScenario r₀ σ) B D hσK p hpB
    obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hsomep
    have hvp_r0 :=
      hA.irrevocable (extendScenario r₀ σ) B D hσK p hpB hbKp hr₀ (hle B.card hσ.card_B) vp hvp
    obtain ⟨hbKq, hsomeq⟩ := hA.decides_by (extendScenario r₀ σ) B D hσK q hqB
    obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp hsomeq
    have hvq_r0 :=
      hA.irrevocable (extendScenario r₀ σ) B D hσK q hqB hbKq hr₀ (hle B.card hσ.card_B) vq hvq
    have hagr := hA.agreement (extendScenario r₀ σ) B D hσK p hpB q hqB r₀ hr₀ r₀ hr₀ vp vq
      hvp_r0 hvq_r0
    rw [viewOf_extendScenario] at hvp_r0 hvq_r0
    simp [hvp_r0, hvq_r0, hagr]

/-- **Disproof of the literal `d` typo in Appendix C (`main.tex:1221-1222`)**:
on `(n, m, d, b) = (32, 1, 1, 10)` (`fastRoundBound 1 1 10 = 31 ≤ 32`,
`resilienceBound 1 1 10 = 30 < 32`, `m, d > 0`), no early-deciding algorithm can decide within
`min (2 * (f + 2)) (2 * (d + 1))` or `min (3 * (f + 2)) (3 * (d + 1))` rounds, since both bounds
are at most `6 < 11 = b + 1`, contradicting Theorem 4 (`not_solvesBA_b_add_one_rounds`). -/
theorem not_earlyBA_literal_d_bound :
    fastRoundBound 1 1 10 ≤ Fintype.card (Fin 32) ∧
    resilienceBound 1 1 10 < Fintype.card (Fin 32) ∧
    (∀ (K : ℕ) (A : EarlyAlgorithm (Fin 32) Bool K),
      ¬ SolvesEarlyBA (0 : Fin 32) 1 1 10 K (fun f ↦ min (2 * (f + 2)) (2 * (1 + 1))) A) ∧
    (∀ (K : ℕ) (A : EarlyAlgorithm (Fin 32) Bool K),
      ¬ SolvesEarlyBA (0 : Fin 32) 1 1 10 K (fun f ↦ min (3 * (f + 2)) (3 * (1 + 1))) A) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro K A hA
    obtain ⟨h4K, -⟩ := hA.decides_by (fun _ ↦ false) ∅ ∅ (isScenarioWith_const 0 1 1 10 K false) 0
      (by simp)
    have h4le : 4 ≤ K := by simpa using h4K
    obtain ⟨F, hF⟩ := solvesBA_of_solvesEarlyBA_uniform hA h4le (fun f _ ↦ by omega)
    exact not_solvesBA_b_add_one_rounds (p₀ := (0 : Fin 32)) (m := 1) (d := 1) (b := 10)
      le_rfl le_rfl (by simp) _ (hF.pad (by omega : 4 ≤ 11))
  · intro K A hA
    obtain ⟨h6K, -⟩ := hA.decides_by (fun _ ↦ false) ∅ ∅ (isScenarioWith_const 0 1 1 10 K false) 0
      (by simp)
    have h6le : 6 ≤ K := by simpa using h6K
    obtain ⟨F, hF⟩ := solvesBA_of_solvesEarlyBA_uniform hA h6le (fun f _ ↦ by omega)
    exact not_solvesBA_b_add_one_rounds (p₀ := (0 : Fin 32)) (m := 1) (d := 1) (b := 10)
      le_rfl le_rfl (by simp) _ (hF.pad (by omega : 6 ≤ 11))

end DisproofLiteralTypo

/-! ### Self-contained early-deciding `OM(b)` in `min {f + 2, b + 1}` rounds -/

section EarlyOM

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Early-deciding `OM(b)` for an `(n, 0, 0, b)`-system (`K = b + 1`): at round `r ≤ b + 1`,
process `p` decides `some v` as soon as every admissible `(b + 1)`-round `(n, 0, 0, b)`-scenario
consistent with `p`'s `r`-round view `u` (and with `p` non-Byzantine) produces `omAlg = v`. -/
noncomputable def earlyOM (bot : V) (p₀ : P) (b : ℕ) : EarlyAlgorithm P V (b + 1) :=
  fun r _ p u ↦ by
    classical
    exact if h : ∃ v : V, ∀ (τ : Scenario P V) (B : Finset P),
        IsScenarioWith p₀ 0 0 b (b + 1) B ∅ τ → p ∉ B → viewOf τ r p = u →
        omAlg bot p₀ b p (viewOf τ (b + 1) p) = v then
      some h.choose
    else
      none

private lemma dropLast_cons_append_singleton {α : Type*} (a : α) (w : List α) (l : α) :
    (a :: (w ++ [l])).dropLast = a :: w := by
  have : a :: (w ++ [l]) = (a :: w) ++ [l] := rfl
  rw [this, List.dropLast_append_of_ne_nil (List.cons_ne_nil l []),
    List.dropLast_singleton, List.append_nil]

omit [Fintype P] in
private lemma mem_insert_toFinset_of_dropLast {p₀ : P} {w : List P} {M : Finset P}
    (hdrop : ∀ z ∈ (p₀ :: w).dropLast, z ∈ M) (hlast : lastProc p₀ w ∈ M) :
    insert p₀ w.toFinset ⊆ M := by
  intro z hz
  have hmem : z ∈ p₀ :: w := by
    simp only [Finset.mem_insert, List.mem_toFinset] at hz
    simpa [List.mem_cons] using hz
  cases w using List.reverseRecOn with
  | nil =>
    rw [List.mem_singleton.mp hmem]
    simpa using hlast
  | append_singleton u x _ =>
    have hsplit : p₀ :: (u ++ [x]) = (p₀ :: u) ++ [x] := rfl
    rw [hsplit, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hpre | rfl
    · exact hdrop z (by rwa [dropLast_cons_append_singleton])
    · simpa using hlast

private lemma nodup_append_singleton_of_sdiff {p₀ l : P} {w : List P}
    (hnodup : (p₀ :: w).Nodup) (hl : l ∈ Finset.univ \ insert p₀ w.toFinset) :
    (p₀ :: (w ++ [l])).Nodup := by
  have hlnot : l ∉ p₀ :: w := by
    have h := (Finset.mem_sdiff.mp hl).2
    simpa [Finset.mem_insert, List.mem_toFinset] using h
  have : p₀ :: (w ++ [l]) = (p₀ :: w) ++ [l] := rfl
  rw [this, List.nodup_append]
  refine ⟨hnodup, List.nodup_singleton l, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton.mp hb]
  exact fun hEq ↦ hlnot (hEq ▸ ha)

/-- **Master Lemma for Early Decision in `OM(b)`**:
if `σ` has `f = S.card < b` actual Byzantine faults, `τ` is any `(b + 1)`-round
`(n, 0, 0, b)`-scenario with Byzantine set `B` (`|B| ≤ b`), `p ∉ S ∪ B`, and `τ_p` agrees with
`σ_p` through round `f + 2`, then at every duplicate-free path `p₀ :: w` of length `≤ f + 1`
with `lastProc p₀ w ∉ S` and proper ancestors in `S ∪ B`, `omResolve` on `τ_p` at depth
`b - w.length` equals `σ w`. -/
private lemma earlyOM_master {bot : V} {p₀ p : P} {b : ℕ} {S B : Finset P}
    {σ τ : Scenario P V}
    (hn : 3 * b < Fintype.card P)
    (hσ : IsScenarioWith p₀ 0 0 b (b + 1) S ∅ σ)
    (hτ : IsScenarioWith p₀ 0 0 b (b + 1) B ∅ τ)
    (hf : S.card < b) (hpS : p ∉ S) (hpB : p ∉ B)
    (hagree : viewOf τ (S.card + 2) p = viewOf σ (S.card + 2) p) :
    let valτ : List P → V := fun u ↦ if u.length < b + 1 then τ (u ++ [p]) else bot
    ∀ j ≤ S.card, ∀ w : List P,
      w.length = S.card - j →
      (p₀ :: w).Nodup →
      lastProc p₀ w ∉ S →
      (∀ z ∈ (p₀ :: w).dropLast, z ∈ S ∪ B) →
      omResolve bot p₀ p valτ (b - w.length) w = σ w := by
  intro valτ j
  have hagr_pt : ∀ u : List P, u.length < S.card + 2 → τ (u ++ [p]) = σ (u ++ [p]) := by
    intro u hu
    have h := congrFun (congrFun hagree u) hu
    simpa [viewOf_apply] using h
  have hvalτ_eq : ∀ u : List P, u.length ≤ b → valτ u = τ (u ++ [p]) := by
    intro u hu
    simp [valτ, Nat.lt_succ_of_le hu]
  have hBcard : B.card ≤ b := hτ.card_B
  induction j with
  | zero =>
    intro _ w hwlen hnodup hxS hdrop
    have hwlen' : w.length = S.card := by simpa using hwlen
    by_cases hxB : lastProc p₀ w ∈ B
    · have hsub_SB : insert p₀ w.toFinset ⊆ S ∪ B :=
        mem_insert_toFinset_of_dropLast hdrop (Finset.mem_union_right S hxB)
      have hbsub : b - w.length = (b - w.length - 1) + 1 := by omega
      rw [hbsub, omResolve_succ]
      refine strictMajorityOn_eq_of_bad (bad := S ∪ B) ?_ ?_
      · intro l hl hlSB
        rw [Finset.mem_union, not_or] at hlSB
        by_cases hlp : l = p
        · subst hlp
          simp only [↓reduceIte]
          rw [hvalτ_eq w (by omega), hagr_pt w (by omega)]
          exact hσ.nonByz_honest_of_zero (by omega) hxS l
        · simp only [hlp, ↓reduceIte]
          have hrec := omResolve_eq_of_notMem (bot := bot) hτ
            (r := b - w.length - 1) (w := w ++ [l]) (by simp; omega) (by simp; omega)
            (by simpa using hlSB.2) (fun u hu ↦ hvalτ_eq u (by simp at hu; omega))
          rw [hrec]
          have hτl : τ (w ++ [l]) = σ (w ++ [l]) := by
            have h1 := hτ.nonByz_honest_of_zero (u := w ++ [l]) (by simp; omega)
              (by simpa using hlSB.2) p
            have h2 := hσ.nonByz_honest_of_zero (u := w ++ [l]) (by simp; omega)
              (by simpa using hlSB.1) p
            have h3 := hagr_pt (w ++ [l]) (by simp; omega)
            rw [← h1, h3, h2]
          rw [hτl]
          exact hσ.nonByz_honest_of_zero (by omega) hxS l
      · have hcard_ins : (insert p₀ w.toFinset).card = w.length + 1 := by
          have : insert p₀ w.toFinset = (p₀ :: w).toFinset := by simp
          rw [this, List.toFinset_card_of_nodup hnodup, List.length_cons]
        have hUcard : (Finset.univ \ insert p₀ w.toFinset).card =
            Fintype.card P - (w.length + 1) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_ins]
        have hinter : (Finset.univ \ insert p₀ w.toFinset) ∩ (S ∪ B) =
            (S ∪ B) \ insert p₀ w.toFinset := by
          ext z; simp [and_comm]
        have hbad_card : ((Finset.univ \ insert p₀ w.toFinset) ∩ (S ∪ B)).card ≤
            S.card + B.card - (w.length + 1) := by
          rw [hinter, Finset.card_sdiff_of_subset hsub_SB, hcard_ins]
          have hu := Finset.card_union_le S B
          omega
        omega
    · have hrec := omResolve_eq_of_notMem (bot := bot) hτ
        (r := b - w.length) (w := w) (by omega) (by omega) hxB
        (fun u hu ↦ hvalτ_eq u (by omega))
      rw [hrec]
      have h1 := hτ.nonByz_honest_of_zero (u := w) (by omega) hxB p
      have h2 := hσ.nonByz_honest_of_zero (u := w) (by omega) hxS p
      have h3 := hagr_pt w (by omega)
      rw [← h1, h3, h2]
  | succ j ih =>
    intro hjle w hwlen hnodup hxS hdrop
    by_cases hxB : lastProc p₀ w ∈ B
    · have hbsub : b - w.length = (b - (w.length + 1)) + 1 := by omega
      rw [hbsub, omResolve_succ]
      refine strictMajorityOn_eq_of_bad (bad := S) ?_ ?_
      · intro l hl hlS
        by_cases hlp : l = p
        · subst hlp
          simp only [↓reduceIte]
          rw [hvalτ_eq w (by omega), hagr_pt w (by omega)]
          exact hσ.nonByz_honest_of_zero (by omega) hxS l
        · simp only [hlp, ↓reduceIte]
          have hnodup' := nodup_append_singleton_of_sdiff hnodup hl
          have hdrop' : ∀ z ∈ (p₀ :: (w ++ [l])).dropLast, z ∈ S ∪ B := by
            intro z hz
            rw [dropLast_cons_append_singleton] at hz
            have hsub := mem_insert_toFinset_of_dropLast hdrop (Finset.mem_union_right S hxB)
            exact hsub (by simpa [Finset.mem_insert, List.mem_toFinset] using hz)
          have hih := ih (by omega) (w ++ [l]) (by simp; omega) hnodup'
            (by simpa using hlS) hdrop'
          have hlen_eq : b - (w ++ [l]).length = b - (w.length + 1) := by simp
          rw [hlen_eq] at hih
          rw [hih]
          exact hσ.nonByz_honest_of_zero (by omega) hxS l
      · have hcard_ins : (insert p₀ w.toFinset).card = w.length + 1 := by
          have : insert p₀ w.toFinset = (p₀ :: w).toFinset := by simp
          rw [this, List.toFinset_card_of_nodup hnodup, List.length_cons]
        have hUcard : (Finset.univ \ insert p₀ w.toFinset).card =
            Fintype.card P - (w.length + 1) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_ins]
        have hcap : ((Finset.univ \ insert p₀ w.toFinset) ∩ S).card ≤ S.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
    · have hrec := omResolve_eq_of_notMem (bot := bot) hτ
        (r := b - w.length) (w := w) (by omega) (by omega) hxB
        (fun u hu ↦ hvalτ_eq u (by omega))
      rw [hrec]
      have h1 := hτ.nonByz_honest_of_zero (u := w) (by omega) hxB p
      have h2 := hσ.nonByz_honest_of_zero (u := w) (by omega) hxS p
      have h3 := hagr_pt w (by omega)
      rw [← h1, h3, h2]

private lemma earlyOM_matches_omAlg {bot : V} {p₀ p : P} {b : ℕ} {S B : Finset P}
    {σ τ : Scenario P V}
    (hn : 3 * b < Fintype.card P)
    (hσ : IsScenarioWith p₀ 0 0 b (b + 1) S ∅ σ)
    (hτ : IsScenarioWith p₀ 0 0 b (b + 1) B ∅ τ)
    (hf : S.card < b) (hpS : p ∉ S) (hpB : p ∉ B)
    (hagree : viewOf τ (S.card + 2) p = viewOf σ (S.card + 2) p) :
    omAlg bot p₀ b p (viewOf τ (b + 1) p) = omAlg bot p₀ b p (viewOf σ (b + 1) p) := by
  let valτ : List P → V := fun u ↦ if u.length < b + 1 then τ (u ++ [p]) else bot
  let valσ : List P → V := fun u ↦ if u.length < b + 1 then σ (u ++ [p]) else bot
  have hagr_pt : ∀ u : List P, u.length < S.card + 2 → τ (u ++ [p]) = σ (u ++ [p]) := by
    intro u hu
    have h := congrFun (congrFun hagree u) hu
    simpa [viewOf_apply] using h
  have hmaster := earlyOM_master (bot := bot) hn hσ hτ hf hpS hpB hagree
  have hclaim2 : ∀ k ≤ S.card, ∀ w : List P,
      w.length = S.card - k →
      (p₀ :: w).Nodup →
      (∀ z ∈ (p₀ :: w).dropLast, z ∈ S) →
      omResolve bot p₀ p valτ (b - w.length) w =
        omResolve bot p₀ p valσ (S.card - w.length) w := by
    intro k
    induction k with
    | zero =>
      intro _ w hwlen hnodup hdrop
      have hwlen' : w.length = S.card := by simpa using hwlen
      have hxS : lastProc p₀ w ∉ S := by
        intro hxmem
        have hsub : insert p₀ w.toFinset ⊆ S := mem_insert_toFinset_of_dropLast hdrop hxmem
        have hcard_ins : (insert p₀ w.toFinset).card = w.length + 1 := by
          have : insert p₀ w.toFinset = (p₀ :: w).toFinset := by simp
          rw [this, List.toFinset_card_of_nodup hnodup, List.length_cons]
        have hle := Finset.card_le_card hsub
        omega
      have hL := hmaster 0 (Nat.zero_le _) w hwlen hnodup hxS
        (fun z hz ↦ Finset.mem_union_left B (hdrop z hz))
      have hR := omResolve_eq_of_notMem (bot := bot) (p := p) (val := valσ) hσ
        (r := S.card - w.length) (w := w) (by omega) (by omega) hxS
        (fun u hu ↦ by simp [valσ, show u.length < b + 1 by omega])
      exact hL.trans hR.symm
    | succ k ih =>
      intro hkle w hwlen hnodup hdrop
      by_cases hxS : lastProc p₀ w ∈ S
      · have hsub1 : b - w.length = (b - (w.length + 1)) + 1 := by omega
        have hsub2 : S.card - w.length = (S.card - (w.length + 1)) + 1 := by omega
        rw [hsub1, hsub2, omResolve_succ, omResolve_succ]
        refine strictMajorityOn_congr fun l hl ↦ ?_
        by_cases hlp : l = p
        · subst hlp
          simp only [↓reduceIte, valτ, valσ, show w.length < b + 1 by omega]
          exact hagr_pt w (by omega)
        · simp only [hlp, ↓reduceIte]
          have hnodup' := nodup_append_singleton_of_sdiff hnodup hl
          have hdrop' : ∀ z ∈ (p₀ :: (w ++ [l])).dropLast, z ∈ S := by
            intro z hz
            rw [dropLast_cons_append_singleton] at hz
            exact mem_insert_toFinset_of_dropLast hdrop hxS
              (by simpa [Finset.mem_insert, List.mem_toFinset] using hz)
          have hrec := ih (by omega) (w ++ [l]) (by simp; omega) hnodup' hdrop'
          simpa using hrec
      · have hL := hmaster (k + 1) hkle w hwlen hnodup hxS
          (fun z hz ↦ Finset.mem_union_left B (hdrop z hz))
        have hR := omResolve_eq_of_notMem (bot := bot) (p := p) (val := valσ) hσ
          (r := S.card - w.length) (w := w) (by omega) (by omega) hxS
          (fun u hu ↦ by simp [valσ, show u.length < b + 1 by omega])
        exact hL.trans hR.symm
  have htop := hclaim2 S.card le_rfl [] (by simp) (List.nodup_singleton p₀) (fun _ h ↦ by simp at h)
  have hdepth := omResolve_eq_of_le (bot := bot) hσ (p := p) (val := valσ)
    (r₁ := S.card) (r₂ := b) (w := []) (le_of_lt hf) (by simp) (by simp; omega)
    (fun hp₀S ↦ by
      have hp₀S' : p₀ ∈ S := by simpa using hp₀S
      have hdiff : S \ insert p₀ ([] : List P).toFinset = S.erase p₀ := by
        ext x; simp [and_comm]
      rw [hdiff, Finset.card_erase_of_mem hp₀S']
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨p₀, hp₀S'⟩
      omega)
    (fun u hu ↦ by simp at hu; simp [valσ, Nat.lt_succ_of_le hu])
  rw [omAlg_eq, omAlg_eq]
  have hc1 : omResolve bot p₀ p
      (fun w ↦ if hw : w.length < b + 1 then viewOf τ (b + 1) p w hw else bot) b [] =
      omResolve bot p₀ p valτ b [] :=
    omResolve_congr fun u hu ↦ by simp at hu; simp [valτ, viewOf_apply, Nat.lt_succ_of_le hu]
  have hc2 : omResolve bot p₀ p
      (fun w ↦ if hw : w.length < b + 1 then viewOf σ (b + 1) p w hw else bot) b [] =
      omResolve bot p₀ p valσ b [] :=
    omResolve_congr fun u hu ↦ by simp at hu; simp [valσ, viewOf_apply, Nat.lt_succ_of_le hu]
  rw [hc1, hc2]
  simpa using htop.trans hdepth

/-- **Early-Deciding `OM(b)` Theorem**:
for an `(n, 0, 0, b)`-system with `3b < n`, `earlyOM` solves early-deciding Byzantine agreement
in `min (f + 2) (b + 1)` rounds (where `f = B.card` is the actual number of Byzantine processes),
completely unconditionally under standard Lean axioms. -/
theorem solvesEarlyBA_earlyOM {bot : V} {p₀ : P} {b : ℕ} (hn : 3 * b < Fintype.card P) :
    SolvesEarlyBA p₀ 0 0 b (b + 1) (fun f ↦ min (f + 2) (b + 1)) (earlyOM bot p₀ b) := by
  have hom := solvesBA_omAlg (bot := bot) (p₀ := p₀) hn
  have hconsist : ∀ (σ : Scenario P V) (S D : Finset P)
      (hσ : IsScenarioWith p₀ 0 0 b (b + 1) S D σ)
      {p : P} (hpS : p ∉ S) {r : ℕ} (hr : r ≤ b + 1) {v : V},
      earlyOM bot p₀ b r hr p (viewOf σ r p) = some v →
      v = omAlg bot p₀ b p (viewOf σ (b + 1) p) := by
    intro σ S D hσ p hpS r hr v hv
    have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hσ.card_D)
    subst hD
    unfold earlyOM at hv
    split_ifs at hv with hex
    have hEq := Option.some.inj hv
    rw [← hEq]
    exact (hex.choose_spec σ S hσ hpS rfl).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ S D hσ p hpS r₁ r₂ hr₁ hr₂ hrle v hv
    have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hσ.card_D)
    subst hD
    unfold earlyOM at hv ⊢
    split_ifs at hv with hex₁
    have hvEq : hex₁.choose = v := Option.some.inj hv
    have hex₂ : ∃ w : V, ∀ (τ : Scenario P V) (B : Finset P),
        IsScenarioWith p₀ 0 0 b (b + 1) B ∅ τ → p ∉ B → viewOf τ r₂ p = viewOf σ r₂ p →
        omAlg bot p₀ b p (viewOf τ (b + 1) p) = w := by
      refine ⟨v, fun τ B hτ hpB hview ↦ ?_⟩
      have hview₁ : viewOf τ r₁ p = viewOf σ r₁ p := by
        funext u hu
        have h := congrFun (congrFun hview u) (lt_of_lt_of_le hu hrle)
        simpa [viewOf_apply] using h
      exact (hex₁.choose_spec τ B hτ hpB hview₁).trans hvEq
    simp only [hex₂, ↓reduceDIte]
    congr 1
    have h1 := hex₂.choose_spec σ S hσ hpS rfl
    have h2 := (hex₁.choose_spec σ S hσ hpS rfl).trans hvEq
    exact h1.symm.trans h2
  · intro σ S D hσ p hpS
    have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hσ.card_D)
    subst hD
    refine ⟨Nat.min_le_right _ _, ?_⟩
    unfold earlyOM
    have hex : ∃ v : V, ∀ (τ : Scenario P V) (B : Finset P),
        IsScenarioWith p₀ 0 0 b (b + 1) B ∅ τ → p ∉ B →
        viewOf τ (min (S.card + 2) (b + 1)) p = viewOf σ (min (S.card + 2) (b + 1)) p →
        omAlg bot p₀ b p (viewOf τ (b + 1) p) = v := by
      refine ⟨omAlg bot p₀ b p (viewOf σ (b + 1) p), fun τ B hτ hpB hview ↦ ?_⟩
      by_cases hf : S.card < b
      · have hmin : min (S.card + 2) (b + 1) = S.card + 2 := Nat.min_eq_left (by omega)
        rw [hmin] at hview
        exact earlyOM_matches_omAlg hn hσ hτ hf hpS hpB hview
      · have hmin : min (S.card + 2) (b + 1) = b + 1 := Nat.min_eq_right (by omega)
        rw [hmin] at hview
        rw [hview]
    simp [hex]
  · intro σ S D hσ hp₀ p hpS r hr v hv
    rw [hconsist σ S D hσ hpS hr hv]
    exact hom.validity σ S D hσ hp₀ p hpS
  · intro σ S D hσ p hpS q hqS r₁ hr₁ r₂ hr₂ v₁ v₂ hv₁ hv₂
    rw [hconsist σ S D hσ hpS hr₁ hv₁, hconsist σ S D hσ hqS hr₂ hv₂]
    exact hom.agreement σ S D hσ p hpS q hqS

end EarlyOM

/-! ### Repaired Appendix C Theorem via `LM₂` and `LM₃` Macro-Round Compilers -/

section RepairedAppendixC

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Early-deciding BA algorithm for `(n, m, d, b)` with `n ≥ max {2m + 2d, b + 1} + 2b`:
runs `earlyOM` on the `2`-round-per-macro-round `LM₂` view compiler. -/
noncomputable def earlyOMLM2 (bot : V) (p₀ : P) (b : ℕ) : EarlyAlgorithm P V (2 * (b + 1)) :=
  fun r _ p u ↦
    earlyOM bot p₀ b (r / 2) (by omega) p
      (macroViewLM2 bot p₀ (restrictView (by omega : 2 * (r / 2) ≤ r) u))

/-- **Repaired Appendix C, Bullet 1 (`main.tex:1221, 1244`)**:
when `n ≥ max {2m + 2d, b + 1} + 2b` and `n ≥ 2`, `earlyOMLM2` solves early-deciding Byzantine
agreement in `min (2 * (f + 2)) (2 * (b + 1))` rounds (where `f = B.card`). -/
theorem solvesEarlyBA_lm2 {bot : V} {p₀ : P} {m d b : ℕ}
    (hn : fastRoundBound m d b ≤ Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    SolvesEarlyBA p₀ m d b (2 * (b + 1)) (fun f ↦ min (2 * (f + 2)) (2 * (b + 1)))
      (earlyOMLM2 bot p₀ b) := by
  have ⟨h2m2d, h3b1⟩ := fastRoundBound_le_iff.mp hn
  have h2b1 : 2 * b + 1 < Fintype.card P := by omega
  have h3b : 3 * b < Fintype.card P := by omega
  have he := solvesEarlyBA_earlyOM (bot := bot) (p₀ := p₀) h3b
  have hview_eq : ∀ (σ : Scenario P V) (r : ℕ) (p : P),
      macroViewLM2 bot p₀ (restrictView (by omega : 2 * (r / 2) ≤ r) (viewOf σ r p)) =
        viewOf (macroScenarioLM2 bot p₀ σ) (r / 2) p := by
    intro σ r p
    have hres : restrictView (by omega : 2 * (r / 2) ≤ r) (viewOf σ r p) =
        viewOf σ (2 * (r / 2)) p := rfl
    rw [hres, macroViewLM2_viewOf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ B D hσ p hpB r₁ r₂ hr₁ hr₂ hrle v hv
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    simp only [earlyOMLM2, hview_eq] at hv ⊢
    exact he.irrevocable (macroScenarioLM2 bot p₀ σ) B ∅ hτ p hpB
      (by omega) (by omega) (Nat.div_le_div_right hrle) v hv
  · intro σ B D hσ p hpB
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    refine ⟨Nat.min_le_right _ _, ?_⟩
    simp only [earlyOMLM2, hview_eq]
    have hdiv : min (2 * (B.card + 2)) (2 * (b + 1)) / 2 = min (B.card + 2) (b + 1) := by omega
    obtain ⟨hr, hsome⟩ := he.decides_by (macroScenarioLM2 bot p₀ σ) B ∅ hτ p hpB
    generalize_proofs hle
    revert hle
    rw [hdiv]
    intro _
    exact hsome
  · intro σ B D hσ hp₀ p hpB r hr v hv
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    simp only [earlyOMLM2, hview_eq] at hv
    simpa [macroScenarioLM2_nil] using
      he.validity (macroScenarioLM2 bot p₀ σ) B ∅ hτ hp₀ p hpB (r / 2) (by omega) v hv
  · intro σ B D hσ p hpB q hqB r₁ hr₁ r₂ hr₂ v₁ v₂ hv₁ hv₂
    have hτ := macroScenarioLM2_admissible (bot := bot) hσ h2m2d h2b1
    simp only [earlyOMLM2, hview_eq] at hv₁ hv₂
    exact he.agreement (macroScenarioLM2 bot p₀ σ) B ∅ hτ p hpB q hqB
      (r₁ / 2) (by omega) (r₂ / 2) (by omega) v₁ v₂ hv₁ hv₂

/-- Early-deciding BA algorithm for `(n, m, d, b)` with `n > max {2m + d, 2d + m, b} + 2b`:
runs `earlyOM` on the `3`-round-per-macro-round `LM₃` view compiler. -/
noncomputable def earlyOMLM3 (bot : V) (m b : ℕ) (p₀ : P) : EarlyAlgorithm P V (3 * (b + 1)) :=
  fun r _ p u ↦
    earlyOM bot p₀ b (r / 3) (by omega) p
      (macroViewLM3 bot m b p₀ (restrictView (by omega : 3 * (r / 3) ≤ r) u))

/-- **Repaired Appendix C, Bullet 2 (`main.tex:1222, 1242`)**:
when `n > max {2m + d, 2d + m, b} + 2b` and `n ≥ 2`, `earlyOMLM3` solves early-deciding Byzantine
agreement in `min (3 * (f + 2)) (3 * (b + 1))` rounds (where `f = B.card`). -/
theorem solvesEarlyBA_lm3 {bot : V} {p₀ : P} {m d b : ℕ}
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    SolvesEarlyBA p₀ m d b (3 * (b + 1)) (fun f ↦ min (3 * (f + 2)) (3 * (b + 1)))
      (earlyOMLM3 bot m b p₀) := by
  have h3b : 3 * b < Fintype.card P := (resilienceBound_lt_iff.mp hn).2.2
  have he := solvesEarlyBA_earlyOM (bot := bot) (p₀ := p₀) h3b
  have hview_eq : ∀ (σ : Scenario P V) (r : ℕ) (p : P),
      macroViewLM3 bot m b p₀ (restrictView (by omega : 3 * (r / 3) ≤ r) (viewOf σ r p)) =
        viewOf (macroScenarioLM3 bot m b p₀ σ) (r / 3) p := by
    intro σ r p
    have hres : restrictView (by omega : 3 * (r / 3) ≤ r) (viewOf σ r p) =
        viewOf σ (3 * (r / 3)) p := rfl
    rw [hres, macroViewLM3_viewOf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ B D hσ p hpB r₁ r₂ hr₁ hr₂ hrle v hv
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    simp only [earlyOMLM3, hview_eq] at hv ⊢
    exact he.irrevocable (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ p hpB
      (by omega) (by omega) (Nat.div_le_div_right hrle) v hv
  · intro σ B D hσ p hpB
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    refine ⟨Nat.min_le_right _ _, ?_⟩
    simp only [earlyOMLM3, hview_eq]
    have hdiv : min (3 * (B.card + 2)) (3 * (b + 1)) / 3 = min (B.card + 2) (b + 1) := by omega
    obtain ⟨hr, hsome⟩ := he.decides_by (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ p hpB
    generalize_proofs hle
    revert hle
    rw [hdiv]
    intro _
    exact hsome
  · intro σ B D hσ hp₀ p hpB r hr v hv
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    simp only [earlyOMLM3, hview_eq] at hv
    simpa [macroScenarioLM3_nil] using
      he.validity (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ hp₀ p hpB (r / 3) (by omega) v hv
  · intro σ B D hσ p hpB q hqB r₁ hr₁ r₂ hr₂ v₁ v₂ hv₁ hv₂
    have hτ := macroScenarioLM3_admissible (bot := bot) hσ hn hn2
    simp only [earlyOMLM3, hview_eq] at hv₁ hv₂
    exact he.agreement (macroScenarioLM3 bot m b p₀ σ) B ∅ hτ p hpB q hqB
      (r₁ / 3) (by omega) (r₂ / 3) (by omega) v₁ v₂ hv₁ hv₂

end RepairedAppendixC

end Papers.arxiv_1511_08232
