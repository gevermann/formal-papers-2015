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

public import Papers.arxiv_1511_08232.Defs
import Mathlib.Tactic.Linarith

/-!
# Local-Majority Algorithms (`LM₃`, `LM₂`), View/Scenario-Transform, and `BA++` Refutations

Formalizes Sections 3 and 5 (`sec-algorithm`, `sec-time`) of Wang, Delporte-Gallet, Fauconnier,
Guerraoui, and Kermarrec, *"Beyond One Third Byzantine Failures"* (`arXiv:1511.08232`), under
standard Lean axioms:

* `LM₃` (Algorithm 1, `algo-lm3`) and Lemma 1 (`lemma-lm3`, `main.tex:496-501`).
* `LM₂` (Algorithm 5, `algo-lm2`) and Lemma 5 (`lemma-lm2`, `main.tex:857-862`).
* Exact literal definitions of `View-Transform` (`VTᵖ`, Algorithm 2, `algo-view`),
  `Scenario-Transform` (`ST`, Figure 2, `fig-scenario`), Lamport's `OM(b)` on views,
  `BA++` (Algorithm 3, `algo-bapp`), and `BA++` instantiated with `LM₂` (Section 5,
  `main.tex:890-902`).
* Positive `k = 3` case of `Scenario-Transform` (`scenarioTransformLM3_three_rounds`).
* Explicit standard-Lean-axioms disproofs of:
  1. Lemma 2 (`lemma-scenario`, `main.tex:586-594`) for `k = 4` (`(n, m, d, b) = (4, 1, 1, 0)` and
     `(6, 1, 1, 1)`), where `ST(σ)` fails to be an `(n, 0, 0, b)`-scenario.
  2. Theorem 1 (`thm-upper-bound`, `main.tex:386-391`) on `(n, m, d, b) = (12, 3, 3, 1)`, where
     `BA++` violates Agreement between two correct processes.
  3. The `BA++`-with-`LM₂` construction of Lemma at `main.tex:890-902` on `(18, 4, 4, 1)`, where
     replacing `LM₃` by `LM₂` in `BA++` violates Agreement between two correct processes.
-/

public section

namespace Papers.arxiv_1511_08232

open Finset

/-! ### 3-round Local-Majority (`LM₃`, Algorithm 1, `algo-lm3`) -/

section LocalMajority3

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Single-step `LM₃` aggregation (Algorithm 1, `algo-lm3`, lines 1–3) on the 2-parameter table
`g p₁ p₂` representing `σ^{p₀…pᵢ}_{s p}(pᵢ p₁ p₂)` for `p₁ ∈ P \ {pᵢ}`, `p₂ ∈ P \ {p₁}`. -/
noncomputable def lm3Step (bot : V) (m b : ℕ) (x : P) (g : P → P → V) : V :=
  let thresh := Fintype.card P - m - b - 1
  strictMajorityOptionOn bot (Finset.univ.erase x) fun p₁ ↦
    uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ g p₁ p₂) thresh

/-- View-level `LM₃` (Algorithm 1, `algo-lm3`): evaluates `LM₃(σ^{p₀…pᵢ}_{s p})` from process
`p`'s `k`-round view `v` when `|pref| + |s| + 3 ≤ k`. Here `pref` is `p₁…pᵢ` (length `i`), so the
sender at depth `i` is `lastProc p₀ pref`. -/
noncomputable def lm3 (bot : V) (m b : ℕ) (p₀ : P) {k : ℕ} (pref s : List P)
    (v : View P V k) (hk : pref.length + s.length + 3 ≤ k) : V :=
  lm3Step bot m b (lastProc p₀ pref) fun p₁ p₂ ↦
    v (pref ++ [p₁, p₂] ++ s) (by simp; omega)

/-- First part of Lemma 1 (`lemma-lm3`, `main.tex:499`): `LM₃` depends only on the values
`σ^{p₀…pᵢ}_{s p}(pᵢ p₁ p₂)` for `p₁ ≠ pᵢ` and `p₂ ≠ p₁`. -/
theorem lemma_lm3_congr {bot : V} {m b : ℕ} {x : P} {g₁ g₂ : P → P → V}
    (h : ∀ p₁ ≠ x, ∀ p₂ ≠ p₁, g₁ p₁ p₂ = g₂ p₁ p₂) :
    lm3Step bot m b x g₁ = lm3Step bot m b x g₂ := by
  unfold lm3Step
  refine strictMajorityOptionOn_congr fun p₁ hp₁ ↦ ?_
  have hp₁' : p₁ ≠ x := (Finset.mem_erase.mp hp₁).1
  refine uniqueAtLeastOn_congr fun p₂ hp₂ ↦ ?_
  exact h p₁ hp₁' p₂ (Finset.mem_erase.mp hp₂).1

private theorem lm3_inner_correct {p₀ : P} {m d b k : ℕ} {B D : Finset P} {σ : Scenario P V}
    {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P)
    (hlen : pref.length + 3 ≤ k) (p : P) {p₁ : P} (hp₁B : p₁ ∉ B) (hp₁D : p₁ ∉ D) :
    uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ σ (pref ++ [p₁, p₂, p]))
      (Fintype.card P - m - b - 1) = some (σ (pref ++ [p₁])) := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  have hgood : ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B → p₂ ∉ D →
      σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁]) := by
    intro p₂ _ hp₂B hp₂D
    have hstep1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
      have h1 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
        (by simpa using hp₁B) (by simpa using hp₁D) p₂
      simpa [List.append_assoc] using h1
    have hstep2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
      have h2 := hσ.correct_honest (pref ++ [p₁, p₂]) (by simp; omega)
        (by simp [hp₂B]) (by simp [hp₂D]) p
      simpa [List.append_assoc] using h2
    exact hstep2.trans hstep1
  have hsub : ((Finset.univ.erase p₁) \ (B ∪ D)) ⊆
      (Finset.univ.erase p₁).filter fun p₂ ↦ σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁]) := by
    intro p₂ hp₂
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp₂
    exact Finset.mem_filter.mpr ⟨hp₂.1, hgood p₂ hp₂.1 hp₂.2.1 hp₂.2.2⟩
  have hcard_good : Fintype.card P - m - b - 1 ≤
      ((Finset.univ.erase p₁).filter fun p₂ ↦ σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁])).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.le_card_sdiff (B ∪ D) (Finset.univ.erase p₁)
    have h3 := Finset.card_union_le B D
    have h4 : (Finset.univ.erase p₁).card = Fintype.card P - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]
    have hB := hσ.card_B
    have hD := hσ.card_D
    omega
  by_cases hd0 : d = 0
  · refine uniqueAtLeastOn_eq_some hcard_good fun w hw ↦ ?_
    by_contra hne
    have hgood_d0 : ∀ p₂ ∈ Finset.univ.erase p₁, p₂ ∉ B →
        σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁]) := by
      intro p₂ hp₂ hp₂B
      by_cases hp₂D : p₂ ∈ D
      · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₂ hp₂D (pref.length + 2) (by omega)
        have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd0 ▸ hT))
        have hstep1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
          have h1 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simpa using hp₁B) (by simpa using hp₁D) p₂
          simpa [List.append_assoc] using h1
        have hstep2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
          have h2 := hrel (pref ++ [p₁, p₂]) (by simp) (by simp) p (by simp [hTe])
          simpa [List.append_assoc] using h2
        exact hstep2.trans hstep1
      · exact hgood p₂ hp₂ hp₂B hp₂D
    have hsubw : ((Finset.univ.erase p₁).filter fun p₂ ↦ σ (pref ++ [p₁, p₂, p]) = w) ⊆ B := by
      intro p₂ hp₂
      rw [Finset.mem_filter] at hp₂
      by_contra hp₂B
      exact hne (hp₂.2.symm.trans (hgood_d0 p₂ hp₂.1 hp₂B))
    have hle := (Finset.card_le_card hsubw).trans hσ.card_B
    omega
  · refine uniqueAtLeastOn_eq_some_of_gt_half ?_ hcard_good
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]
    omega

private theorem lm3_inner_dfaulty {p₀ : P} {m d b k : ℕ} {B D : Finset P} {σ : Scenario P V}
    {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hlen : pref.length + 3 ≤ k) (p : P)
    {p₁ : P} (hp₁D : p₁ ∈ D) {w : V}
    (hw : uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ σ (pref ++ [p₁, p₂, p]))
      (Fintype.card P - m - b - 1) = some w) :
    w = σ (pref ++ [p₁]) := by
  have ⟨h2md, _, _⟩ := resilienceBound_lt_iff.mp hn
  have hcardw := le_card_of_uniqueAtLeastOn_eq_some hw
  obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
  by_contra hne
  have hsub : ((Finset.univ.erase p₁).filter fun p₂ ↦ σ (pref ++ [p₁, p₂, p]) = w) ⊆
      B ∪ (D.erase p₁) ∪ T := by
    intro p₂ hp₂
    rw [Finset.mem_filter] at hp₂
    have hp₂ne : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂.1).1
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hnot
    have hp₂B : p₂ ∉ B := hnot.1.1
    have hp₂D : p₂ ∉ D := fun hD ↦ hnot.1.2 hp₂ne hD
    have hp₂T : p₂ ∉ T := hnot.2
    have hstep1 : σ (pref ++ [p₁, p₂]) = σ (pref ++ [p₁]) := by
      have h1 := hrel (pref ++ [p₁]) (by simp) (by simp) p₂ hp₂T
      simpa [List.append_assoc] using h1
    have hstep2 : σ (pref ++ [p₁, p₂, p]) = σ (pref ++ [p₁, p₂]) := by
      have h2 := hσ.correct_honest (pref ++ [p₁, p₂]) (by simp; omega)
        (by simp [hp₂B]) (by simp [hp₂D]) p
      simpa [List.append_assoc] using h2
    exact hne (hp₂.2.symm.trans (hstep2.trans hstep1))
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_union_le (B ∪ D.erase p₁) T
  have hle3 := Finset.card_union_le B (D.erase p₁)
  have hDer : (D.erase p₁).card = D.card - 1 := Finset.card_erase_of_mem hp₁D
  have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨p₁, hp₁D⟩
  have hB := hσ.card_B
  have hD := hσ.card_D
  omega

/-- Second part of Lemma 1 (`lemma-lm3`, `main.tex:500`): if `n > max {2m + d, 2d + m, b} + 2b`
(and `n ≥ 2`, automatic from `d < n - 1` or `m + b > 0`) and `pᵢ = lastProc p₀ pref` is
non-Byzantine, then `LM₃(σ^{p₀…pᵢ}_p) = σ(p₀…pᵢ)`. -/
theorem lemma_lm3_step_valid {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P)
    (hlen : pref.length + 3 ≤ k) (hpB : lastProc p₀ pref ∉ B) (p : P) :
    lm3Step bot m b (lastProc p₀ pref) (fun p₁ p₂ ↦ σ (pref ++ [p₁, p₂, p])) = σ pref := by
  have ⟨h2md, h2dm, h3b⟩ := resilienceBound_lt_iff.mp hn
  set x := lastProc p₀ pref
  set g : P → Option V := fun p₁ ↦
    uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ σ (pref ++ [p₁, p₂, p]))
      (Fintype.card P - m - b - 1)
  change strictMajorityOptionOn bot (Finset.univ.erase x) g = σ pref
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  by_cases hxD : x ∈ D
  · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
    have hgood_sub : (Finset.univ \ (B ∪ D ∪ T₀)) ⊆
        (Finset.univ.erase x).filter fun p₁ ↦ g p₁ = some (σ pref) := by
      intro p₁ hp₁
      rw [Finset.mem_sdiff] at hp₁
      simp only [Finset.mem_union, not_or] at hp₁
      have hp₁B : p₁ ∉ B := hp₁.2.1.1
      have hp₁D : p₁ ∉ D := hp₁.2.1.2
      have hp₁T : p₁ ∉ T₀ := hp₁.2.2
      have hp₁x : p₁ ≠ x := fun heq ↦ hp₁D (heq ▸ hxD)
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp₁x, Finset.mem_univ p₁⟩, ?_⟩
      change uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ σ (pref ++ [p₁, p₂, p]))
        (Fintype.card P - m - b - 1) = some (σ pref)
      rw [lm3_inner_correct hσ hn hn2 hlen p hp₁B hp₁D, hrel₀ pref rfl rfl p₁ hp₁T]
    have hbad_sub : ((Finset.univ.erase x).filter fun p₁ ↦ (g p₁).isSome ∧ g p₁ ≠ some (σ pref)) ⊆
        B ∪ T₀ := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp₁.2.1
      have hwne : w ≠ σ pref := fun hEq ↦ hp₁.2.2 (by rw [hw, hEq])
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have hp₁B : p₁ ∉ B := hnot.1
      have hp₁T : p₁ ∉ T₀ := hnot.2
      have hrel1 : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hp₁T
      by_cases hp₁D : p₁ ∈ D
      · exact hwne ((lm3_inner_dfaulty hσ hn hlen p hp₁D hw).trans hrel1)
      · have hEq := lm3_inner_correct hσ hn hn2 hlen p hp₁B hp₁D
        rw [hrel1] at hEq
        exact hp₁.2.2 hEq
    have h1 := Finset.card_le_card hgood_sub
    have h2 := Finset.le_card_sdiff (B ∪ D ∪ T₀) (Finset.univ : Finset P)
    have h3 := Finset.card_union_le (B ∪ D) T₀
    have h4 := Finset.card_union_le B D
    have h5 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le B T₀)
    have hB := hσ.card_B
    have hD := hσ.card_D
    rw [Finset.card_univ] at h2
    omega
  · have hgood_sub : ((Finset.univ.erase x) \ (B ∪ D)) ⊆
        (Finset.univ.erase x).filter fun p₁ ↦ g p₁ = some (σ pref) := by
      intro p₁ hp₁
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp₁
      refine Finset.mem_filter.mpr ⟨hp₁.1, ?_⟩
      change uniqueAtLeastOn (Finset.univ.erase p₁) (fun p₂ ↦ σ (pref ++ [p₁, p₂, p]))
        (Fintype.card P - m - b - 1) = some (σ pref)
      rw [lm3_inner_correct hσ hn hn2 hlen p hp₁.2.1 hp₁.2.2,
        hσ.correct_honest pref (by omega) hpB hxD p₁]
    have hbad_sub : ((Finset.univ.erase x).filter fun p₁ ↦ (g p₁).isSome ∧ g p₁ ≠ some (σ pref)) ⊆
        B := by
      intro p₁ hp₁
      rw [Finset.mem_filter] at hp₁
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp₁.2.1
      have hwne : w ≠ σ pref := fun hEq ↦ hp₁.2.2 (by rw [hw, hEq])
      by_contra hp₁B
      have hrel1 : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
      by_cases hp₁D : p₁ ∈ D
      · exact hwne ((lm3_inner_dfaulty hσ hn hlen p hp₁D hw).trans hrel1)
      · have hEq := lm3_inner_correct hσ hn hn2 hlen p hp₁B hp₁D
        rw [hrel1] at hEq
        exact hp₁.2.2 hEq
    have h1 := Finset.card_le_card hgood_sub
    have h2 := Finset.le_card_sdiff (B ∪ D) (Finset.univ.erase x)
    have h3 := Finset.card_union_le B D
    have h4 : (Finset.univ.erase x).card = Fintype.card P - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have h5 := (Finset.card_le_card hbad_sub).trans hσ.card_B
    have hB := hσ.card_B
    have hD := hσ.card_D
    omega

/-- View-level statement of Lemma 1 (`lemma-lm3`, `main.tex:496-501`). -/
theorem lemma_lm3_valid {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P)
    (hk : pref.length + 3 ≤ k) (hpB : lastProc p₀ pref ∉ B) (p : P) :
    lm3 bot m b p₀ pref [] (viewOf σ k p) (by simpa using hk) = σ pref := by
  have heq : lm3 bot m b p₀ pref [] (viewOf σ k p) (by simpa using hk) =
      lm3Step bot m b (lastProc p₀ pref) (fun p₁ p₂ ↦ σ (pref ++ [p₁, p₂, p])) := by
    unfold lm3
    refine lemma_lm3_congr fun p₁ _ p₂ _ ↦ ?_
    simp [viewOf_apply, List.append_assoc]
  rw [heq]
  exact lemma_lm3_step_valid hσ hn hn2 hk hpB p

end LocalMajority3

/-! ### 2-round Local-Majority (`LM₂`, Algorithm 5, `algo-lm2`) -/

section LocalMajority2

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Single-step `LM₂` aggregation (Algorithm 5, `algo-lm2`, line 1): strict majority over
`p₁ ∈ P \ {x}`. -/
noncomputable def lm2Step (bot : V) (x : P) (g : P → V) : V :=
  strictMajorityOn bot (Finset.univ.erase x) g

/-- View-level `LM₂` (Algorithm 5, `algo-lm2`): evaluates `LM₂(σ^{p₀…pᵢ}_{s p})` from process
`p`'s `k`-round view `v` when `|pref| + |s| + 2 ≤ k`. -/
noncomputable def lm2 (bot : V) (p₀ : P) {k : ℕ} (pref s : List P)
    (v : View P V k) (hk : pref.length + s.length + 2 ≤ k) : V :=
  lm2Step bot (lastProc p₀ pref) fun p₁ ↦
    v (pref ++ [p₁] ++ s) (by simp; omega)

/-- First part of Lemma 5 (`lemma-lm2`, `main.tex:860`): `LM₂` depends only on `σ^{p₀…pᵢ}_{s p}`
evaluated at `pᵢ p₁` for `p₁ ≠ pᵢ`. -/
theorem lemma_lm2_congr {bot : V} {x : P} {g₁ g₂ : P → V} (h : ∀ p₁ ≠ x, g₁ p₁ = g₂ p₁) :
    lm2Step bot x g₁ = lm2Step bot x g₂ :=
  strictMajorityOn_congr fun p₁ hp₁ ↦ h p₁ (Finset.mem_erase.mp hp₁).1

/-- Second part of Lemma 5 (`lemma-lm2`, `main.tex:861`): if `n ≥ 2m + 2d + 2b` and `n > 2b + 1`
and `pᵢ = lastProc p₀ pref` is non-Byzantine, then `LM₂(σ^{p₀…pᵢ}_p) = σ(p₀…pᵢ)`. -/
theorem lemma_lm2_step_valid {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hn2 : 2 * b + 1 < Fintype.card P)
    (hlen : pref.length + 2 ≤ k) (hpB : lastProc p₀ pref ∉ B) (p : P) :
    lm2Step bot (lastProc p₀ pref) (fun p₁ ↦ σ (pref ++ [p₁, p])) = σ pref := by
  set x := lastProc p₀ pref
  have her : (Finset.univ.erase x).card = Fintype.card P - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  by_cases hd0 : d = 0
  · refine strictMajorityOn_eq_of_bad (bad := B) (fun p₁ _ hp₁B ↦ ?_) ?_
    · have hstep1 : σ (pref ++ [p₁]) = σ pref := by
        by_cases hxD : x ∈ D
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest x hxD pref.length (by omega)
          have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd0 ▸ hT))
          exact hrel pref rfl rfl p₁ (by simp [hTe])
        · exact hσ.correct_honest pref (by omega) hpB hxD p₁
      have hstep2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
        by_cases hp₁D : p₁ ∈ D
        · obtain ⟨T, hT, hrel⟩ := hσ.partial_honest p₁ hp₁D (pref.length + 1) (by omega)
          have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd0 ▸ hT))
          have h2 := hrel (pref ++ [p₁]) (by simp) (by simp) p (by simp [hTe])
          simpa [List.append_assoc] using h2
        · have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simp [hp₁B]) (by simp [hp₁D]) p
          simpa [List.append_assoc] using h2
      exact hstep2.trans hstep1
    · have hle := (Finset.card_le_card (Finset.inter_subset_right
        (s₁ := Finset.univ.erase x) (s₂ := B))).trans hσ.card_B
      omega
  · by_cases hxD : x ∈ D
    · obtain ⟨T₀, hT₀, hrel₀⟩ := hσ.partial_honest x hxD pref.length (by omega)
      refine strictMajorityOn_eq_of_bad (bad := B ∪ D.erase x ∪ T₀) (fun p₁ hp₁ hnot ↦ ?_) ?_
      · have hp₁x : p₁ ≠ x := (Finset.mem_erase.mp hp₁).1
        simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hnot
        have hp₁B : p₁ ∉ B := hnot.1.1
        have hp₁D : p₁ ∉ D := fun hD ↦ hnot.1.2 hp₁x hD
        have hp₁T : p₁ ∉ T₀ := hnot.2
        have hstep1 : σ (pref ++ [p₁]) = σ pref := hrel₀ pref rfl rfl p₁ hp₁T
        have hstep2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
          have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simp [hp₁B]) (by simp [hp₁D]) p
          simpa [List.append_assoc] using h2
        exact hstep2.trans hstep1
      · have hle1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.univ.erase x)
          (s₂ := B ∪ D.erase x ∪ T₀))
        have hle2 := Finset.card_union_le (B ∪ D.erase x) T₀
        have hle3 := Finset.card_union_le B (D.erase x)
        have hDer : (D.erase x).card = D.card - 1 := Finset.card_erase_of_mem hxD
        have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨x, hxD⟩
        have hB := hσ.card_B
        have hD := hσ.card_D
        omega
    · refine strictMajorityOn_eq_of_bad (bad := B ∪ D) (fun p₁ _ hnot ↦ ?_) ?_
      · rw [Finset.mem_union, not_or] at hnot
        have hstep1 : σ (pref ++ [p₁]) = σ pref := hσ.correct_honest pref (by omega) hpB hxD p₁
        have hstep2 : σ (pref ++ [p₁, p]) = σ (pref ++ [p₁]) := by
          have h2 := hσ.correct_honest (pref ++ [p₁]) (by simp; omega)
            (by simp [hnot.1]) (by simp [hnot.2]) p
          simpa [List.append_assoc] using h2
        exact hstep2.trans hstep1
      · have hle1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.univ.erase x)
          (s₂ := B ∪ D))
        have hle2 := Finset.card_union_le B D
        have hB := hσ.card_B
        have hD := hσ.card_D
        omega

/-- View-level statement of Lemma 5 (`lemma-lm2`, `main.tex:857-862`). -/
theorem lemma_lm2_valid {bot : V} {p₀ : P} {m d b k : ℕ} {B D : Finset P}
    {σ : Scenario P V} {pref : List P} (hσ : IsScenarioWith p₀ m d b k B D σ)
    (hn1 : 2 * m + 2 * d + 2 * b ≤ Fintype.card P) (hn2 : 2 * b + 1 < Fintype.card P)
    (hk : pref.length + 2 ≤ k) (hpB : lastProc p₀ pref ∉ B) (p : P) :
    lm2 bot p₀ pref [] (viewOf σ k p) (by simpa using hk) = σ pref := by
  have heq : lm2 bot p₀ pref [] (viewOf σ k p) (by simpa using hk) =
      lm2Step bot (lastProc p₀ pref) (fun p₁ ↦ σ (pref ++ [p₁, p])) := by
    unfold lm2
    refine lemma_lm2_congr fun p₁ _ ↦ ?_
    simp [viewOf_apply, List.append_assoc]
  rw [heq]
  exact lemma_lm2_step_valid hσ hn1 hn2 hk hpB p

end LocalMajority2

/-! ### Lamport's `OM(b)` on views, `View-Transform`, `Scenario-Transform`, and `BA++` -/

section TransformsAndBAPP

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Lamport–Shostak–Pease recursive Oral Messages evaluation `OM(r)` on process `p`'s tree
`val : List P → V`, where a path `w` represents `p₀ :: w` (so `w = []` is commander `p₀`,
and `w ++ [l]` appends lieutenant `l`). At `r = 0`, reads `val w`; at `r + 1`, takes strict
majority over all processes `l ∉ p₀ :: w` of `val w` if `l = p`, else `OM(r)` at `w ++ [l]`. -/
noncomputable def omResolve (bot : V) (p₀ p : P) (val : List P → V) : ℕ → List P → V
  | 0, w => val w
  | r + 1, w =>
    strictMajorityOn bot (Finset.univ \ insert p₀ w.toFinset) fun l ↦
      if l = p then val w else omResolve bot p₀ p val r (w ++ [l])

/-- Base-case equation for `omResolve`. -/
@[simp] theorem omResolve_zero (bot : V) (p₀ p : P) (val : List P → V) (w : List P) :
    omResolve bot p₀ p val 0 w = val w := by
  simp [omResolve]

/-- Recursive-step equation for `omResolve`. -/
theorem omResolve_succ (bot : V) (p₀ p : P) (val : List P → V) (r : ℕ) (w : List P) :
    omResolve bot p₀ p val (r + 1) w =
      strictMajorityOn bot (Finset.univ \ insert p₀ w.toFinset) fun l ↦
        if l = p then val w else omResolve bot p₀ p val r (w ++ [l]) := by
  simp [omResolve]

/-- Evaluate `OM(b)` directly on a `(b + 1)`-round view `v : View P V (b + 1)`. -/
noncomputable def omAlg (bot : V) (p₀ : P) (b : ℕ) : Algorithm P V (b + 1) :=
  fun p v ↦ omResolve bot p₀ p (fun w ↦ if hw : w.length < b + 1 then v w hw else bot) b []

/-- Evaluation equation for `omAlg`. -/
theorem omAlg_eq (bot : V) (p₀ : P) (b : ℕ) (p : P) (v : View P V (b + 1)) :
    omAlg bot p₀ b p v =
      omResolve bot p₀ p (fun w ↦ if hw : w.length < b + 1 then v w hw else bot) b [] := by
  simp [omAlg]

/-- One iteration `VT_i^p` of `View-Transform` (Algorithm 2, `algo-view`, `main.tex:458-471`) with
respect to `LM₃`: replaces `v(p₀ u)` for `i ≤ |u| ≤ k - 3` by `LM₃` applied at prefix `u.take i`
and suffix `u.drop i`. -/
noncomputable def vtStepLM3 (bot : V) (m b : ℕ) (p₀ : P) {k : ℕ} (i : ℕ)
    (v : View P V k) : View P V k :=
  fun u hu ↦
    if hlen : i ≤ u.length ∧ u.length + 2 < k then
      lm3 bot m b p₀ (u.take i) (u.drop i) v (by
        have h1 : (u.take i).length = i := List.length_take_of_le hlen.1
        have h2 : (u.drop i).length = u.length - i := List.length_drop
        omega)
    else
      v u hu

/-- Loop running `vtStepLM3` from `i` down to `0`. -/
noncomputable def vtLoopLM3 (bot : V) (m b : ℕ) (p₀ : P) {k : ℕ} :
    ℕ → View P V k → View P V k
  | 0, v => vtStepLM3 bot m b p₀ 0 v
  | i + 1, v => vtLoopLM3 bot m b p₀ i (vtStepLM3 bot m b p₀ (i + 1) v)

/-- Literal `View-Transform` `VT^p` with respect to `LM₃` (Algorithm 2, `algo-view`,
`main.tex:451-476`): runs `i = k - 3` down to `0` and restricts to the first `k - 2` rounds. -/
noncomputable def viewTransformLM3 (bot : V) (m b : ℕ) (p₀ : P) {k : ℕ} (hk : 3 ≤ k)
    (v : View P V k) : View P V (k - 2) :=
  restrictView (by omega) (vtLoopLM3 bot m b p₀ (k - 3) v)

/-- Literal `BA++` algorithm (Algorithm 3, `algo-bapp`, `main.tex:478-494`): applies `VT^p` with
respect to `LM₃` to a `(b + 3)`-round view and outputs `OM(VT^p(σ_p))`. -/
noncomputable def baPlusPlusLM3 (bot : V) (m d b : ℕ) (p₀ : P) : Algorithm P V (b + 3) :=
  let _ := d
  fun p v ↦
    omAlg bot p₀ b p fun u hu ↦
      viewTransformLM3 bot m b p₀ (k := b + 3) (by omega) v u (by omega)

/-- One iteration `VT_i^p` of `View-Transform` instantiated with `LM₂` (Section 5,
`main.tex:895-902`): replaces `v(p₀ u)` for `i ≤ |u| ≤ k - 2` by `LM₂`. -/
noncomputable def vtStepLM2 (bot : V) (p₀ : P) {k : ℕ} (i : ℕ) (v : View P V k) : View P V k :=
  fun u hu ↦
    if hlen : i ≤ u.length ∧ u.length + 1 < k then
      lm2 bot p₀ (u.take i) (u.drop i) v (by
        have h1 : (u.take i).length = i := List.length_take_of_le hlen.1
        have h2 : (u.drop i).length = u.length - i := List.length_drop
        omega)
    else
      v u hu

/-- Loop running `vtStepLM2` from `i` down to `0`. -/
noncomputable def vtLoopLM2 (bot : V) (p₀ : P) {k : ℕ} : ℕ → View P V k → View P V k
  | 0, v => vtStepLM2 bot p₀ 0 v
  | i + 1, v => vtLoopLM2 bot p₀ i (vtStepLM2 bot p₀ (i + 1) v)

/-- Literal `View-Transform` with respect to `LM₂`: runs `i = k - 2` down to `0` and outputs the
first `k - 1` rounds. -/
noncomputable def viewTransformLM2 (bot : V) (p₀ : P) {k : ℕ} (hk : 2 ≤ k)
    (v : View P V k) : View P V (k - 1) :=
  restrictView (by omega) (vtLoopLM2 bot p₀ (k - 2) v)

/-- Literal `BA++` instantiated with `LM₂` (Section 5, `main.tex:895-902`): applies `VT^p` with
respect to `LM₂` to a `(b + 2)`-round view and outputs `OM(VT^p(σ_p))`. -/
noncomputable def baPlusPlusLM2 (bot : V) (m d b : ℕ) (p₀ : P) : Algorithm P V (b + 2) :=
  let _ := m
  let _ := d
  fun p v ↦
    omAlg bot p₀ b p fun u hu ↦
      viewTransformLM2 bot p₀ (k := b + 2) (by omega) v u (by omega)

/-- One iteration `ST_i` of `Scenario-Transform` (Figure 2, `fig-scenario`, `main.tex:557-584`):
applies `VT_i^p` to non-Byzantine `p ∉ B` (line 2) and copies `σ₁(init)` to `σ₁(init ++ [q])` for
`lastProc p₀ init ∉ B`, `q ∈ B`, `i ≤ init.length ≤ k - 2` (line 3). -/
noncomputable def stStepLM3 (bot : V) (m b : ℕ) (p₀ : P) (k : ℕ) (B : Finset P) (i : ℕ)
    (σ : Scenario P V) : Scenario P V :=
  let σ₁ : Scenario P V := fun u ↦
    match u.reverse with
    | [] => σ []
    | p :: revInit =>
      let init := revInit.reverse
      if hp : p ∉ B ∧ init.length < k then
        vtStepLM3 bot m b p₀ i (viewOf σ k p) init hp.2
      else
        σ u
  fun u ↦
    match u.reverse with
    | [] => σ₁ []
    | q :: revInit =>
      let init := revInit.reverse
      if lastProc p₀ init ∉ B ∧ q ∈ B ∧ i ≤ init.length ∧ init.length ≤ k - 2 then
        σ₁ init
      else
        σ₁ u

/-- Loop running `stStepLM3` from `i` down to `0`. -/
noncomputable def stLoopLM3 (bot : V) (m b : ℕ) (p₀ : P) (k : ℕ) (B : Finset P) :
    ℕ → Scenario P V → Scenario P V
  | 0, σ => stStepLM3 bot m b p₀ k B 0 σ
  | i + 1, σ => stLoopLM3 bot m b p₀ k B i (stStepLM3 bot m b p₀ k B (i + 1) σ)

/-- Literal `Scenario-Transform` `ST(σ)` (Figure 2, `fig-scenario`, `main.tex:557-584`). -/
noncomputable def scenarioTransformLM3 (bot : V) (m b : ℕ) (p₀ : P) (k : ℕ) (B : Finset P)
    (σ : Scenario P V) : Scenario P V :=
  stLoopLM3 bot m b p₀ k B (k - 3) σ

/-- Positive base case (`k = 3`) of Lemma 2 (`lemma-scenario`): for `k = 3`, `ST(σ)` produces a
valid `1`-round `(n, 0, 0, b)`-scenario whose views match `VT^p` for every `p ∉ B` and which
preserves `σ(p₀)`. -/
theorem scenarioTransformLM3_three_rounds {bot : V} {p₀ : P} {m d b : ℕ} {B D : Finset P}
    {σ : Scenario P V} (hσ : IsScenarioWith p₀ m d b 3 B D σ)
    (hn : resilienceBound m d b < Fintype.card P) (hn2 : 2 ≤ Fintype.card P) :
    IsScenarioWith p₀ 0 0 b 1 B ∅ (scenarioTransformLM3 bot m b p₀ 3 B σ) ∧
    (∀ p ∉ B, viewOf (scenarioTransformLM3 bot m b p₀ 3 B σ) 1 p =
      viewTransformLM3 bot m b p₀ (by omega) (viewOf σ 3 p)) ∧
    scenarioTransformLM3 bot m b p₀ 3 B σ [] = σ [] := by
  have hroot : scenarioTransformLM3 bot m b p₀ 3 B σ [] = σ [] := by
    simp [scenarioTransformLM3, stLoopLM3, stStepLM3]
  have hsing : ∀ q : P, scenarioTransformLM3 bot m b p₀ 3 B σ [q] =
      if p₀ ∉ B ∧ q ∈ B then σ []
      else if q ∉ B then lm3 bot m b p₀ [] [] (viewOf σ 3 q) (by simp)
      else σ [q] := by
    intro q
    simp [scenarioTransformLM3, stLoopLM3, stStepLM3, vtStepLM3]
  refine ⟨?_, ?_, hroot⟩
  · refine ⟨Finset.disjoint_empty_right B, hσ.card_B, by simp, ?_, fun _ h ↦ by simp at h⟩
    intro u hu hpB _ q
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hp₀B : p₀ ∉ B := by simpa using hpB
    simp only [List.nil_append, hroot, hsing q]
    by_cases hqB : q ∈ B
    · simp only [hp₀B, hqB, not_false_eq_true, and_self, ↓reduceIte]
    · simp only [hqB, and_false, ↓reduceIte, not_false_eq_true]
      exact lemma_lm3_valid hσ hn hn2 (by simp) hpB q
  · intro p hpB
    funext u hu
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    simp [viewOf_apply, viewTransformLM3, restrictView_apply, vtLoopLM3, vtStepLM3, hsing p, hpB]

end TransformsAndBAPP

/-! ### Case-2 Refutation of Lemma 2 (`lemma-scenario`, `main.tex:586-594`) -/

section RefuteScenarioTransform

private def counterexampleSTScenario4 : Scenario (Fin 4) Bool
  | [_, _, 1, 2] => true
  | _ => false

private theorem counterexampleSTScenario4_admissible :
    IsScenarioWith (0 : Fin 4) 1 1 0 4 ∅ ({1} : Finset (Fin 4)) counterexampleSTScenario4 := by
  refine ⟨Finset.disjoint_empty_left _, by simp, by simp, ?_, ?_⟩
  · intro u hu _ hD q
    match u with
    | [] | [_] | [_, _] => simp [counterexampleSTScenario4]
    | [a, b, c] =>
      have hc : c ≠ 1 := by simpa using hD
      simp [counterexampleSTScenario4, hc]
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega
  · intro p hp l hl
    have hp1 : p = 1 := Finset.mem_singleton.mp hp
    subst hp1
    refine ⟨{2}, by simp, fun u hu _ q hq ↦ ?_⟩
    have hq2 : q ≠ 2 := by simpa using hq
    match u with
    | [] | [_] | [_, _] => simp [counterexampleSTScenario4]
    | [a, b, c] => simp [counterexampleSTScenario4, hq2]
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega

private theorem lm3Step_const4 (v : Bool) :
    lm3Step false 1 0 (0 : Fin 4) (fun _ _ ↦ v) = v := by
  unfold lm3Step
  have hth : Fintype.card (Fin 4) - 1 - 0 - 1 = 2 := by decide
  rw [hth]
  have hinner : ∀ p₁ : Fin 4,
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 4 ↦ v) 2 = some v := by
    intro p₁
    refine uniqueAtLeastOn_eq_some_of_gt_half ?_ ?_
    · rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]; decide
    · have hfilt : ((Finset.univ.erase p₁).filter fun _ : Fin 4 ↦ v = v) =
          Finset.univ.erase p₁ := by ext; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]; decide
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  have h1 : ((Finset.univ.erase (0 : Fin 4)).filter fun p₁ ↦
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 4 ↦ v) 2 = some v) =
      Finset.univ.erase 0 := by ext p₁; simp [hinner]
  have h2 : ((Finset.univ.erase (0 : Fin 4)).filter fun p₁ ↦
      (uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 4 ↦ v) 2).isSome ∧
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 4 ↦ v) 2 ≠ some v) = ∅ := by
    ext p₁; simp [hinner]
  rw [h1, h2]; decide

/-- **Refutation of Lemma 2 (`lemma-scenario`, `main.tex:586-594`) for `k = 4`**:
on `(n, m, d, b) = (4, 1, 1, 0)` (satisfying `resilienceBound 1 1 0 = 3 < 4` and `d = 1 < n - 1`),
there is an admissible `4`-round scenario `σ` whose `Scenario-Transform` output `ST(σ)` fails to be
a `2`-round `(4, 0, 0, 0)`-scenario (for any `B', D'`): specifically `ST(σ)(0 1) = false` while
`ST(σ)(0 1 2) = true` even though `1` is non-Byzantine. The failure stems from `VT_1` not modifying
round-4 entries `[q₁, q₂, 1, 2]` that `VT_0` subsequently reads. -/
theorem scenarioTransformLM3_not_scenario_four_rounds :
    ∃ (B D : Finset (Fin 4)) (σ : Scenario (Fin 4) Bool),
      resilienceBound 1 1 0 < Fintype.card (Fin 4) ∧
      1 < Fintype.card (Fin 4) - 1 ∧
      IsScenarioWith (0 : Fin 4) 1 1 0 4 B D σ ∧
      ¬ ∃ B' D', IsScenarioWith (0 : Fin 4) 0 0 0 2 B' D'
        (scenarioTransformLM3 false 1 0 0 4 B σ) := by
  refine ⟨∅, {1}, counterexampleSTScenario4, by decide, by simp,
    counterexampleSTScenario4_admissible, ?_⟩
  rintro ⟨B', D', hτ⟩
  set τ := scenarioTransformLM3 false 1 0 0 4 ∅ counterexampleSTScenario4
  have hB' : B' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hτ.card_B)
  have hrel : τ [1, 2] = τ [1] :=
    hτ.nonByz_honest_of_zero (u := [1]) (by simp) (by simp [hB']) 2
  set σ₁ := stStepLM3 false 1 0 0 4 ∅ 1 counterexampleSTScenario4
  have hσ₁_len3 : ∀ a b : Fin 4, σ₁ [a, b, 1] = false := by
    intro a b
    simp [σ₁, stStepLM3, vtStepLM3, viewOf_apply, counterexampleSTScenario4]
  have hσ₁_len4 : ∀ a b : Fin 4, σ₁ [a, b, 1, 2] = true := by
    intro a b
    simp [σ₁, stStepLM3, vtStepLM3, viewOf_apply, counterexampleSTScenario4]
  have hτ1 : τ [1] = false := by
    have hstep : τ [1] = lm3Step false 1 0 (0 : Fin 4) (fun p₁ p₂ ↦ σ₁ [p₁, p₂, 1]) := by
      simp [τ, scenarioTransformLM3, stLoopLM3, σ₁, stStepLM3, vtStepLM3, lm3, viewOf_apply]
    rw [hstep, lemma_lm3_congr fun p₁ _ p₂ _ ↦ hσ₁_len3 p₁ p₂, lm3Step_const4]
  have hτ12 : τ [1, 2] = true := by
    have hstep : τ [1, 2] = lm3Step false 1 0 (0 : Fin 4) (fun p₁ p₂ ↦ σ₁ [p₁, p₂, 1, 2]) := by
      simp [τ, scenarioTransformLM3, stLoopLM3, σ₁, stStepLM3, vtStepLM3, lm3, viewOf_apply]
    rw [hstep, lemma_lm3_congr fun p₁ _ p₂ _ ↦ hσ₁_len4 p₁ p₂, lm3Step_const4]
  rw [hτ12, hτ1] at hrel
  exact Bool.noConfusion hrel

private def counterexampleSTScenario6 : Scenario (Fin 6) Bool
  | [_, _, 1, 2] => true
  | _ => false

private theorem counterexampleSTScenario6_admissible :
    IsScenarioWith (0 : Fin 6) 1 1 1 4 ({0} : Finset (Fin 6)) ({1} : Finset (Fin 6))
      counterexampleSTScenario6 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro u hu _ hD q
    match u with
    | [] | [_] | [_, _] => simp [counterexampleSTScenario6]
    | [a, b, c] =>
      have hc : c ≠ 1 := by simpa using hD
      simp [counterexampleSTScenario6, hc]
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega
  · intro p hp l hl
    have hp1 : p = 1 := Finset.mem_singleton.mp hp
    subst hp1
    refine ⟨{2}, by simp, fun u hu _ q hq ↦ ?_⟩
    have hq2 : q ≠ 2 := by simpa using hq
    match u with
    | [] | [_] | [_, _] => simp [counterexampleSTScenario6]
    | [a, b, c] => simp [counterexampleSTScenario6, hq2]
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega

private theorem lm3Step_const6 (v : Bool) :
    lm3Step false 1 1 (0 : Fin 6) (fun _ _ ↦ v) = v := by
  unfold lm3Step
  have hth : Fintype.card (Fin 6) - 1 - 1 - 1 = 3 := by decide
  rw [hth]
  have hinner : ∀ p₁ : Fin 6,
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 6 ↦ v) 3 = some v := by
    intro p₁
    refine uniqueAtLeastOn_eq_some_of_gt_half ?_ ?_
    · rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]; decide
    · have hfilt : ((Finset.univ.erase p₁).filter fun _ : Fin 6 ↦ v = v) =
          Finset.univ.erase p₁ := by ext; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ]; decide
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  have h1 : ((Finset.univ.erase (0 : Fin 6)).filter fun p₁ ↦
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 6 ↦ v) 3 = some v) =
      Finset.univ.erase 0 := by ext p₁; simp [hinner]
  have h2 : ((Finset.univ.erase (0 : Fin 6)).filter fun p₁ ↦
      (uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 6 ↦ v) 3).isSome ∧
      uniqueAtLeastOn (Finset.univ.erase p₁) (fun _ : Fin 6 ↦ v) 3 ≠ some v) = ∅ := by
    ext p₁; simp [hinner]
  rw [h1, h2]; decide

/-- **Refutation of Lemma 2 (`lemma-scenario`, `main.tex:586-594`) with `m, d, b > 0`**:
on `(n, m, d, b) = (6, 1, 1, 1)` (`resilienceBound 1 1 1 = 5 < 6`, `d = 1 < 5`), `ST(σ)` fails to
be a `2`-round `(6, 0, 0, 1)`-scenario with Byzantine set `B(σ) = {0}`. -/
theorem scenarioTransformLM3_not_scenario_pos_b :
    ∃ (B D : Finset (Fin 6)) (σ : Scenario (Fin 6) Bool),
      resilienceBound 1 1 1 < Fintype.card (Fin 6) ∧
      1 < Fintype.card (Fin 6) - 1 ∧
      IsScenarioWith (0 : Fin 6) 1 1 1 4 B D σ ∧
      ¬ IsScenarioWith (0 : Fin 6) 0 0 1 2 B ∅
        (scenarioTransformLM3 false 1 1 0 4 B σ) := by
  refine ⟨{0}, {1}, counterexampleSTScenario6, by decide, by simp,
    counterexampleSTScenario6_admissible, ?_⟩
  intro hτ
  set τ := scenarioTransformLM3 false 1 1 0 4 {0} counterexampleSTScenario6
  have hrel : τ [1, 2] = τ [1] :=
    hτ.nonByz_honest_of_zero (u := [1]) (by simp) (by decide) 2
  set σ₁ := stStepLM3 false 1 1 0 4 {0} 1 counterexampleSTScenario6
  have hσ₁_len3 : ∀ a b : Fin 6, σ₁ [a, b, 1] = false := by
    intro a b
    simp [σ₁, stStepLM3, vtStepLM3, viewOf_apply, counterexampleSTScenario6]
  have hσ₁_len4 : ∀ a b : Fin 6, σ₁ [a, b, 1, 2] = true := by
    intro a b
    simp [σ₁, stStepLM3, vtStepLM3, viewOf_apply, counterexampleSTScenario6]
  have hτ1 : τ [1] = false := by
    have hstep : τ [1] = lm3Step false 1 1 (0 : Fin 6) (fun p₁ p₂ ↦ σ₁ [p₁, p₂, 1]) := by
      simp [τ, scenarioTransformLM3, stLoopLM3, σ₁, stStepLM3, vtStepLM3, lm3, viewOf_apply]
    rw [hstep, lemma_lm3_congr fun p₁ _ p₂ _ ↦ hσ₁_len3 p₁ p₂, lm3Step_const6]
  have hτ12 : τ [1, 2] = true := by
    have hstep : τ [1, 2] = lm3Step false 1 1 (0 : Fin 6) (fun p₁ p₂ ↦ σ₁ [p₁, p₂, 1, 2]) := by
      simp [τ, scenarioTransformLM3, stLoopLM3, σ₁, stStepLM3, vtStepLM3, lm3, viewOf_apply]
    rw [hstep, lemma_lm3_congr fun p₁ _ p₂ _ ↦ hσ₁_len4 p₁ p₂, lm3Step_const6]
  rw [hτ12, hτ1] at hrel
  exact Bool.noConfusion hrel

end RefuteScenarioTransform

/-! ### Case-2 Refutation of Theorem 1 (`thm-upper-bound`, `BA++`, `main.tex:386-391`) -/

section RefuteBAPP

private def bappR1 (q₁ : Fin 12) : Option Bool :=
  if q₁ = 2 ∨ q₁ = 8 ∨ q₁ = 9 ∨ q₁ = 10 ∨ q₁ = 11 then some true else some false

private def bappR2 (q₁ q₂ : Fin 12) : Option Bool :=
  if q₁ = 0 then some false
  else if q₁ = 1 then if q₂ = 8 ∨ q₂ = 9 ∨ q₂ = 10 then some true else some false
  else if q₁ = 2 then if q₂ = 4 ∨ q₂ = 5 ∨ q₂ = 6 then some false else some true
  else if q₁ = 3 then if q₂ = 8 ∨ q₂ = 9 ∨ q₂ = 10 then some true else some false
  else bappR1 q₁

private def bappR3 (q₁ q₂ q₃ : Fin 12) : Option Bool :=
  if q₂ = 0 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else some false
  else if q₂ = 1 then if q₃ = 4 ∨ q₃ = 5 ∨ q₃ = 6 then some false else bappR2 q₁ 1
  else if q₂ = 2 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else bappR2 q₁ 2
  else if q₂ = 3 then if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else bappR2 q₁ 3
  else bappR2 q₁ q₂

private def bappR4 (q₁ q₂ q₃ q₄ : Fin 12) : Option Bool :=
  if q₃ = 0 then some false
  else if q₃ = 1 ∨ q₃ = 2 ∨ q₃ = 3 then
    if q₄ = 4 then some false else if q₄ = 8 then some true else bappR3 q₁ q₂ q₃
  else bappR3 q₁ q₂ q₃

private def bappCounterScenario : Scenario (Fin 12) (Option Bool)
  | [] => some false
  | [q₁] => bappR1 q₁
  | [q₁, q₂] => bappR2 q₁ q₂
  | [q₁, q₂, q₃] => bappR3 q₁ q₂ q₃
  | [q₁, q₂, q₃, q₄] => bappR4 q₁ q₂ q₃ q₄
  | _ => some false

private theorem bappCounterScenario_admissible :
    IsScenarioWith (0 : Fin 12) 3 3 1 4 ({0} : Finset (Fin 12)) ({1, 2, 3} : Finset (Fin 12))
      bappCounterScenario := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro u hu hB hD q
    match u with
    | [] => exact absurd (by simp : (0 : Fin 12) ∈ ({0} : Finset (Fin 12))) hB
    | [q₁] =>
      have h0 : q₁ ≠ 0 := by simpa using hB
      have h123 : q₁ ≠ 1 ∧ q₁ ≠ 2 ∧ q₁ ≠ 3 := by simpa using hD
      simp [bappCounterScenario, bappR2, h0, h123.1, h123.2.1, h123.2.2]
    | [q₁, q₂] =>
      have h0 : q₂ ≠ 0 := by simpa using hB
      have h123 : q₂ ≠ 1 ∧ q₂ ≠ 2 ∧ q₂ ≠ 3 := by simpa using hD
      simp [bappCounterScenario, bappR3, h0, h123.1, h123.2.1, h123.2.2]
    | [q₁, q₂, q₃] =>
      have h0 : q₃ ≠ 0 := by simpa using hB
      have h123 : q₃ ≠ 1 ∧ q₃ ≠ 2 ∧ q₃ ≠ 3 := by simpa using hD
      simp [bappCounterScenario, bappR4, h0, h123.1, h123.2.1, h123.2.2]
    | _ :: _ :: _ :: _ :: _ => simp at hu; omega
  · intro p hp l hl
    have hp123 : p = 1 ∨ p = 2 ∨ p = 3 := by simpa using hp
    match l with
    | 0 =>
      refine ⟨∅, by simp, fun u hu hlast _ _ ↦ ?_⟩
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu0
      have : p = 0 := hlast.symm
      omega
    | 1 =>
      rcases hp123 with rfl | rfl | rfl
      · refine ⟨{8, 9, 10}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 1 := hlast
          subst hq1
          have hq' : q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := by simpa using hq
          simp [bappCounterScenario, bappR2, bappR1, hq'.1, hq'.2.1, hq'.2.2]
        | [] | _ :: _ :: _ => simp at hu
      · refine ⟨{4, 5, 6}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 2 := hlast
          subst hq1
          have hq' : q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 6 := by simpa using hq
          simp [bappCounterScenario, bappR2, bappR1, hq'.1, hq'.2.1, hq'.2.2]
        | [] | _ :: _ :: _ => simp at hu
      · refine ⟨{8, 9, 10}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 3 := hlast
          subst hq1
          have hq' : q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := by simpa using hq
          simp [bappCounterScenario, bappR2, bappR1, hq'.1, hq'.2.1, hq'.2.2]
        | [] | _ :: _ :: _ => simp at hu
    | 2 =>
      rcases hp123 with rfl | rfl | rfl
      · refine ⟨{4, 5, 6}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁, q₂] =>
          have hq2 : q₂ = 1 := hlast
          subst hq2
          have hq' : q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 6 := by simpa using hq
          simp [bappCounterScenario, bappR3, hq'.1, hq'.2.1, hq'.2.2]
        | [] | [_] | _ :: _ :: _ :: _ => simp at hu
      · refine ⟨{8, 9, 10}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁, q₂] =>
          have hq2 : q₂ = 2 := hlast
          subst hq2
          have hq' : q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := by simpa using hq
          simp [bappCounterScenario, bappR3, hq'.1, hq'.2.1, hq'.2.2]
        | [] | [_] | _ :: _ :: _ :: _ => simp at hu
      · refine ⟨{8, 9, 10}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁, q₂] =>
          have hq2 : q₂ = 3 := hlast
          subst hq2
          have hq' : q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := by simpa using hq
          simp [bappCounterScenario, bappR3, hq'.1, hq'.2.1, hq'.2.2]
        | [] | [_] | _ :: _ :: _ :: _ => simp at hu
    | 3 =>
      refine ⟨{4, 8}, by decide, fun u hu hlast q hq ↦ ?_⟩
      match u with
      | [q₁, q₂, q₃] =>
        have hq3 : q₃ = p := hlast
        subst hq3
        have hq' : q ≠ 4 ∧ q ≠ 8 := by simpa using hq
        rcases hp123 with rfl | rfl | rfl <;>
          simp [bappCounterScenario, bappR4, hq'.1, hq'.2]
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hu
    | l + 4 => omega

private def bappInnerSpec (q₃ q₁ : Fin 12) : Option (Option Bool) :=
  if q₁ = 4 ∨ q₁ = 5 ∨ q₁ = 6 ∨ q₁ = 7 then some (some false)
  else if q₁ = 8 ∨ q₁ = 9 ∨ q₁ = 10 ∨ q₁ = 11 then some (some true)
  else if q₁ = 1 ∨ q₁ = 3 then
    if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then none else some (some false)
  else if q₁ = 2 then
    if q₃ = 4 ∨ q₃ = 5 ∨ q₃ = 6 then none else some (some true)
  else none

private def bappInnerOk (a b : Fin 12) : Bool :=
  match bappInnerSpec a b with
  | some v => decide (7 ≤ ((Finset.univ.erase b).filter fun c ↦ bappR3 b c a = v).card)
  | none =>
      decide (((Finset.univ.erase b).filter fun c ↦ bappR3 b c a = none).card < 7 ∧
        ((Finset.univ.erase b).filter fun c ↦ bappR3 b c a = some false).card < 7 ∧
        ((Finset.univ.erase b).filter fun c ↦ bappR3 b c a = some true).card < 7)

private theorem bappInner_eq (q₃ : Fin 12) (hq₃ : q₃ ≠ 0 ∧ q₃ ≠ 1 ∧ q₃ ≠ 2 ∧ q₃ ≠ 3)
    (q₁ : Fin 12) (hq₁ : q₁ ≠ 0) :
    uniqueAtLeastOn (Finset.univ.erase q₁) (fun q₂ ↦ bappR3 q₁ q₂ q₃) 7 =
      bappInnerSpec q₃ q₁ := by
  have hcheck : ∀ (a b : Fin 12), a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → b ≠ 0 →
      bappInnerOk a b = true := by
    decide
  have hspec := hcheck q₃ q₁ hq₃.1 hq₃.2.1 hq₃.2.2.1 hq₃.2.2.2 hq₁
  unfold bappInnerOk at hspec
  cases hval : bappInnerSpec q₃ q₁ with
  | none =>
    rw [hval] at hspec
    have hlt := of_decide_eq_true hspec
    refine uniqueAtLeastOn_eq_none ?_
    rintro ⟨v, hv, -⟩
    rcases v with _ | _ | _
    · exact absurd hv (not_le.mpr hlt.1)
    · exact absurd hv (not_le.mpr hlt.2.1)
    · exact absurd hv (not_le.mpr hlt.2.2)
  | some v =>
    rw [hval] at hspec
    refine uniqueAtLeastOn_eq_some_of_gt_half ?_ (of_decide_eq_true hspec)
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ]; decide

private theorem bappLm3_correct (q₃ : Fin 12) (hq₃ : q₃ ≠ 0 ∧ q₃ ≠ 1 ∧ q₃ ≠ 2 ∧ q₃ ≠ 3) :
    lm3Step (none : Option Bool) 3 1 (0 : Fin 12) (fun q₁ q₂ ↦ bappR3 q₁ q₂ q₃) =
      if q₃ = 8 ∨ q₃ = 9 ∨ q₃ = 10 then some true else some false := by
  unfold lm3Step
  have hthresh : Fintype.card (Fin 12) - 3 - 1 - 1 = 7 := by decide
  rw [hthresh]
  rw [strictMajorityOptionOn_congr fun q₁ hq₁ ↦
    bappInner_eq q₃ hq₃ q₁ (Finset.mem_erase.mp hq₁).1]
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  have hdec : ∀ a : Fin 12, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 →
      ((Finset.univ.erase (0 : Fin 12)).filter fun b ↦
        (bappInnerSpec a b).isSome ∧
        bappInnerSpec a b ≠ some (if a = 8 ∨ a = 9 ∨ a = 10 then some true else some false)).card <
      ((Finset.univ.erase (0 : Fin 12)).filter fun b ↦
        bappInnerSpec a b = some (if a = 8 ∨ a = 9 ∨ a = 10 then some true else some false)).card :=
    by decide
  exact hdec q₃ hq₃.1 hq₃.2.1 hq₃.2.2.1 hq₃.2.2.2

private theorem bappLm3_const (v : Option Bool) :
    lm3Step (none : Option Bool) 3 1 (0 : Fin 12) (fun _ _ ↦ v) = v := by
  unfold lm3Step
  have hth : Fintype.card (Fin 12) - 3 - 1 - 1 = 7 := by decide
  rw [hth]
  have hinner : ∀ q₁ : Fin 12,
      uniqueAtLeastOn (Finset.univ.erase q₁) (fun _ : Fin 12 ↦ v) 7 = some v := by
    intro q₁
    refine uniqueAtLeastOn_eq_some_of_gt_half ?_ ?_
    · rw [Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ]; decide
    · have hfilt : ((Finset.univ.erase q₁).filter fun _ : Fin 12 ↦ v = v) =
          Finset.univ.erase q₁ := by ext; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ]; decide
  refine strictMajorityOptionOn_eq_of_good_gt_bad ?_
  have h1 : ((Finset.univ.erase (0 : Fin 12)).filter fun q₁ ↦
      uniqueAtLeastOn (Finset.univ.erase q₁) (fun _ : Fin 12 ↦ v) 7 = some v) =
      Finset.univ.erase 0 := by ext q₁; simp [hinner]
  have h2 : ((Finset.univ.erase (0 : Fin 12)).filter fun q₁ ↦
      (uniqueAtLeastOn (Finset.univ.erase q₁) (fun _ : Fin 12 ↦ v) 7).isSome ∧
      uniqueAtLeastOn (Finset.univ.erase q₁) (fun _ : Fin 12 ↦ v) 7 ≠ some v) = ∅ := by
    ext q₁; simp [hinner]
  rw [h1, h2]; decide

private theorem vtLM3_four_eq (v : View (Fin 12) (Option Bool) 4) :
    viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) v [] (by simp) =
      lm3Step none 3 1 (0 : Fin 12) (fun q₁ q₂ ↦ v [q₁, q₂] (by simp)) ∧
    ∀ q₃ : Fin 12,
      viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) v [q₃] (by simp) =
        lm3Step none 3 1 (0 : Fin 12) (fun q₁ q₂ ↦ v [q₁, q₂, q₃] (by simp)) := by
  constructor
  · simp [viewTransformLM3, restrictView_apply, vtLoopLM3, vtStepLM3, lm3]
  · intro q₃
    simp [viewTransformLM3, restrictView_apply, vtLoopLM3, vtStepLM3, lm3]

/-- **Refutation of Theorem 1 (`thm-upper-bound`, `main.tex:386-391`)**:
the literal `(b + 3)`-round algorithm `BA++` (Algorithms 1–3) fails Agreement on the `(12, 3, 3, 1)`
system (which satisfies all standing and local hypotheses: `resilienceBound 3 3 1 = 11 < 12`,
`d = 3 < 11 = n - 1`, and `m, d, b > 0`). On the admissible `4`-round scenario
`bappCounterScenario` (`B = {0}`, `D = {1, 2, 3}`), correct process `4` decides `some false` while
correct process `8` decides `some true`. -/
theorem baPlusPlusLM3_not_solvesBA :
    resilienceBound 3 3 1 < Fintype.card (Fin 12) ∧
    3 < Fintype.card (Fin 12) - 1 ∧
    ¬ SolvesBA (0 : Fin 12) 3 3 1 4 (baPlusPlusLM3 (none : Option Bool) 3 3 1 0) := by
  refine ⟨by decide, by simp, ?_⟩
  intro hsol
  have hagr := hsol.agreement bappCounterScenario {0} {1, 2, 3} bappCounterScenario_admissible
    4 (by decide) 8 (by decide)
  have hvt4 := vtLM3_four_eq (viewOf bappCounterScenario 4 4)
  have hvt8 := vtLM3_four_eq (viewOf bappCounterScenario 4 8)
  have hvote4 : ∀ l ∈ Finset.univ \ insert (0 : Fin 12) ∅,
      (if l = 4 then
        viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) (viewOf bappCounterScenario 4 4)
          [] (by simp)
      else
        viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) (viewOf bappCounterScenario 4 4)
          [l] (by simp)) =
      (if l = 8 ∨ l = 9 ∨ l = 10 then some true else some false) := by
    intro l hl
    have hl0 : l ≠ 0 := by simpa using hl
    by_cases hl4 : l = 4
    · subst hl4
      rw [ite_eq_left rfl, hvt4.1]
      exact bappLm3_correct 4 (by decide)
    · rw [ite_eq_right hl4, hvt4.2 l]
      by_cases hlD : l = 1 ∨ l = 2 ∨ l = 3
      · have hconst : ∀ q₁ q₂ : Fin 12,
            viewOf bappCounterScenario 4 4 [q₁, q₂, l] (by simp) = some false := by
          intro q₁ q₂
          rcases hlD with rfl | rfl | rfl <;> rfl
        have hstep : lm3Step (none : Option Bool) 3 1 (0 : Fin 12)
            (fun q₁ q₂ ↦ viewOf bappCounterScenario 4 4 [q₁, q₂, l] (by simp)) =
            lm3Step (none : Option Bool) 3 1 (0 : Fin 12) (fun _ _ ↦ some false) :=
          lemma_lm3_congr fun q₁ _ q₂ _ ↦ hconst q₁ q₂
        rw [hstep, bappLm3_const]
        rcases hlD with rfl | rfl | rfl <;> rfl
      · push Not at hlD
        have heq : ∀ q₁ q₂ : Fin 12,
            viewOf bappCounterScenario 4 4 [q₁, q₂, l] (by simp) = bappR3 q₁ q₂ l := by
          intro q₁ q₂
          simp [viewOf_apply, bappCounterScenario, bappR4, hl0, hlD.1, hlD.2.1, hlD.2.2]
        rw [lemma_lm3_congr fun q₁ _ q₂ _ ↦ heq q₁ q₂]
        exact bappLm3_correct l ⟨hl0, hlD.1, hlD.2.1, hlD.2.2⟩
  have hvote8 : ∀ l ∈ Finset.univ \ insert (0 : Fin 12) ∅,
      (if l = 8 then
        viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) (viewOf bappCounterScenario 4 8)
          [] (by simp)
      else
        viewTransformLM3 (none : Option Bool) 3 1 0 (by omega) (viewOf bappCounterScenario 4 8)
          [l] (by simp)) =
      (if l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 8 ∨ l = 9 ∨ l = 10 then some true else some false) := by
    intro l hl
    have hl0 : l ≠ 0 := by simpa using hl
    by_cases hl8 : l = 8
    · subst hl8
      rw [ite_eq_left rfl, hvt8.1]
      exact bappLm3_correct 8 (by decide)
    · rw [ite_eq_right hl8, hvt8.2 l]
      by_cases hlD : l = 1 ∨ l = 2 ∨ l = 3
      · have hconst : ∀ q₁ q₂ : Fin 12,
            viewOf bappCounterScenario 4 8 [q₁, q₂, l] (by simp) = some true := by
          intro q₁ q₂
          rcases hlD with rfl | rfl | rfl <;> rfl
        have hstep : lm3Step (none : Option Bool) 3 1 (0 : Fin 12)
            (fun q₁ q₂ ↦ viewOf bappCounterScenario 4 8 [q₁, q₂, l] (by simp)) =
            lm3Step (none : Option Bool) 3 1 (0 : Fin 12) (fun _ _ ↦ some true) :=
          lemma_lm3_congr fun q₁ _ q₂ _ ↦ hconst q₁ q₂
        rw [hstep, bappLm3_const]
        rcases hlD with rfl | rfl | rfl <;> rfl
      · push Not at hlD
        have heq : ∀ q₁ q₂ : Fin 12,
            viewOf bappCounterScenario 4 8 [q₁, q₂, l] (by simp) = bappR3 q₁ q₂ l := by
          intro q₁ q₂
          simp [viewOf_apply, bappCounterScenario, bappR4, hl0, hlD.1, hlD.2.1, hlD.2.2]
        rw [lemma_lm3_congr fun q₁ _ q₂ _ ↦ heq q₁ q₂]
        rw [bappLm3_correct l ⟨hl0, hlD.1, hlD.2.1, hlD.2.2⟩]
        simp [hlD.1, hlD.2.1, hlD.2.2]
  have hout4 : baPlusPlusLM3 (none : Option Bool) 3 3 1 0 4 (viewOf bappCounterScenario 4 4) =
      some false := by
    unfold baPlusPlusLM3 omAlg
    simp only [omResolve, List.toFinset_nil, List.nil_append, List.length_nil,
      List.length_singleton, Nat.zero_lt_succ, show 1 < 1 + 1 by omega, ↓reduceDIte]
    rw [strictMajorityOn_congr hvote4]
    refine strictMajorityOn_eq_of_lt ?_
    decide
  have hout8 : baPlusPlusLM3 (none : Option Bool) 3 3 1 0 8 (viewOf bappCounterScenario 4 8) =
      some true := by
    unfold baPlusPlusLM3 omAlg
    simp only [omResolve, List.toFinset_nil, List.nil_append, List.length_nil,
      List.length_singleton, Nat.zero_lt_succ, show 1 < 1 + 1 by omega, ↓reduceDIte]
    rw [strictMajorityOn_congr hvote8]
    refine strictMajorityOn_eq_of_lt ?_
    decide
  rw [hout4, hout8] at hagr
  exact Option.some.inj hagr |> Bool.noConfusion

end RefuteBAPP

/-! ### Case-2 Refutation of `BA++` with `LM₂` (Section 5, `main.tex:890-902`) -/

section RefuteBAPPLM2

private def lm2R1 (q₁ : Fin 18) : Option Bool :=
  if q₁ = 3 ∨ q₁ = 4 ∨ q₁ = 11 ∨ q₁ = 12 ∨ q₁ = 13 ∨ q₁ = 14 ∨ q₁ = 15 ∨ q₁ = 16 ∨ q₁ = 17 then
    some true
  else
    some false

private def lm2R2 (q₁ q₂ : Fin 18) : Option Bool :=
  if q₁ = 0 then some false
  else if q₁ = 3 then if q₂ = 5 ∨ q₂ = 6 ∨ q₂ = 7 ∨ q₂ = 8 then some false else some true
  else if q₁ = 4 then if q₂ = 5 ∨ q₂ = 9 ∨ q₂ = 10 ∨ q₂ = 11 then some false else some true
  else lm2R1 q₁

private def lm2R3 (q₁ q₂ q₃ : Fin 18) : Option Bool :=
  if q₂ = 0 then some false
  else if q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3 ∨ q₂ = 4 then
    if q₃ = 5 then some false else if q₃ = 12 then some true else lm2R2 q₁ q₂
  else lm2R2 q₁ q₂

private def lm2CounterScenario : Scenario (Fin 18) (Option Bool)
  | [] => some false
  | [q₁] => lm2R1 q₁
  | [q₁, q₂] => lm2R2 q₁ q₂
  | [q₁, q₂, q₃] => lm2R3 q₁ q₂ q₃
  | _ => some false

private theorem lm2CounterScenario_admissible :
    IsScenarioWith (0 : Fin 18) 4 4 1 3 ({0} : Finset (Fin 18)) ({1, 2, 3, 4} : Finset (Fin 18))
      lm2CounterScenario := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro u hu hB hD q
    match u with
    | [] => exact absurd (by simp : (0 : Fin 18) ∈ ({0} : Finset (Fin 18))) hB
    | [q₁] =>
      have h0 : q₁ ≠ 0 := by simpa using hB
      have hD' : q₁ ≠ 1 ∧ q₁ ≠ 2 ∧ q₁ ≠ 3 ∧ q₁ ≠ 4 := by simpa using hD
      simp [lm2CounterScenario, lm2R2, h0, hD'.2.2.1, hD'.2.2.2]
    | [q₁, q₂] =>
      have h0 : q₂ ≠ 0 := by simpa using hB
      have hD' : q₂ ≠ 1 ∧ q₂ ≠ 2 ∧ q₂ ≠ 3 ∧ q₂ ≠ 4 := by simpa using hD
      simp [lm2CounterScenario, lm2R3, h0, hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2]
    | _ :: _ :: _ :: _ => simp at hu; omega
  · intro p hp l hl
    have hpD : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by simpa using hp
    match l with
    | 0 =>
      refine ⟨∅, by simp, fun u hu hlast _ _ ↦ ?_⟩
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu0
      have : p = 0 := hlast.symm
      omega
    | 1 =>
      rcases hpD with rfl | rfl | rfl | rfl
      · refine ⟨∅, by simp, fun u hu hlast q _ ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 1 := hlast
          subst hq1
          simp [lm2CounterScenario, lm2R2]
        | [] | _ :: _ :: _ => simp at hu
      · refine ⟨∅, by simp, fun u hu hlast q _ ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 2 := hlast
          subst hq1
          simp [lm2CounterScenario, lm2R2]
        | [] | _ :: _ :: _ => simp at hu
      · refine ⟨{5, 6, 7, 8}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 3 := hlast
          subst hq1
          have hq' : q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 8 := by simpa using hq
          simp [lm2CounterScenario, lm2R2, lm2R1, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2]
        | [] | _ :: _ :: _ => simp at hu
      · refine ⟨{5, 9, 10, 11}, by decide, fun u hu hlast q hq ↦ ?_⟩
        match u with
        | [q₁] =>
          have hq1 : q₁ = 4 := hlast
          subst hq1
          have hq' : q ≠ 5 ∧ q ≠ 9 ∧ q ≠ 10 ∧ q ≠ 11 := by simpa using hq
          simp [lm2CounterScenario, lm2R2, lm2R1, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2]
        | [] | _ :: _ :: _ => simp at hu
    | 2 =>
      refine ⟨{5, 12}, by decide, fun u hu hlast q hq ↦ ?_⟩
      match u with
      | [q₁, q₂] =>
        have hq2 : q₂ = p := hlast
        subst hq2
        have hq' : q ≠ 5 ∧ q ≠ 12 := by simpa using hq
        rcases hpD with rfl | rfl | rfl | rfl <;>
          simp [lm2CounterScenario, lm2R3, hq'.1, hq'.2]
      | [] | [_] | _ :: _ :: _ :: _ => simp at hu
    | l + 3 => omega

private theorem vtLM2_three_len1 (v : View (Fin 18) (Option Bool) 3) (q₂ : Fin 18) :
    viewTransformLM2 (none : Option Bool) 0 (by omega) v [q₂] (by simp) =
      lm2Step none (0 : Fin 18) (fun q₁ ↦ v [q₁, q₂] (by simp)) := by
  simp [viewTransformLM2, restrictView_apply, vtLoopLM2, vtStepLM2, lm2]

private theorem lm2Step_correct18 (q₂ : Fin 18)
    (hq₂ : q₂ ≠ 0 ∧ q₂ ≠ 1 ∧ q₂ ≠ 2 ∧ q₂ ≠ 3 ∧ q₂ ≠ 4) :
    lm2Step (none : Option Bool) (0 : Fin 18) (fun q₁ ↦ lm2R2 q₁ q₂) =
      if q₂ = 5 ∨ q₂ = 6 ∨ q₂ = 7 ∨ q₂ = 8 ∨ q₂ = 9 ∨ q₂ = 10 ∨ q₂ = 11 then
        some false
      else
        some true := by
  unfold lm2Step
  refine strictMajorityOn_eq_of_lt ?_
  have hdec : ∀ a : Fin 18, a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → a ≠ 4 →
      (Finset.univ.erase (0 : Fin 18)).card <
        2 * ((Finset.univ.erase (0 : Fin 18)).filter fun b ↦
          lm2R2 b a = (if a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 then
            some false else some true)).card := by
    decide
  exact hdec q₂ hq₂.1 hq₂.2.1 hq₂.2.2.1 hq₂.2.2.2.1 hq₂.2.2.2.2

private theorem lm2Step_const18 (v : Option Bool) :
    lm2Step (none : Option Bool) (0 : Fin 18) (fun _ ↦ v) = v := by
  unfold lm2Step
  refine strictMajorityOn_eq_of_lt ?_
  have hfilt : ((Finset.univ.erase (0 : Fin 18)).filter fun _ : Fin 18 ↦ v = v) =
      Finset.univ.erase 0 := by ext; simp
  rw [hfilt]; decide

/-- **Refutation of the `BA++`-with-`LM₂` construction (Section 5, `main.tex:890-902`)**:
replacing `LM₃` with `LM₂` in `View-Transform` and `BA++` fails Agreement on the `(18, 4, 4, 1)`
system (`fastRoundBound 4 4 1 = 18 ≤ 18`, `d = 4 < 17 = n - 1`, `m, d, b > 0`). On the admissible
`3`-round scenario `lm2CounterScenario` (`B = {0}`, `D = {1, 2, 3, 4}`), correct process `5`
decides `some false` while correct process `12` decides `some true`. -/
theorem baPlusPlusLM2_not_solvesBA :
    fastRoundBound 4 4 1 ≤ Fintype.card (Fin 18) ∧
    4 < Fintype.card (Fin 18) - 1 ∧
    ¬ SolvesBA (0 : Fin 18) 4 4 1 3 (baPlusPlusLM2 (none : Option Bool) 4 4 1 0) := by
  refine ⟨by decide, by simp, ?_⟩
  intro hsol
  have hagr := hsol.agreement lm2CounterScenario {0} {1, 2, 3, 4} lm2CounterScenario_admissible
    5 (by decide) 12 (by decide)
  have hout5 : baPlusPlusLM2 (none : Option Bool) 4 4 1 0 5 (viewOf lm2CounterScenario 3 5) =
      some false := by
    unfold baPlusPlusLM2 omAlg
    simp only [omResolve, List.toFinset_nil, List.nil_append, List.length_nil,
      List.length_singleton, Nat.zero_lt_succ, show 1 < 1 + 1 by omega, ↓reduceDIte]
    refine strictMajorityOn_eq_of_lt ?_
    have hsub : ({1, 2, 3, 4, 6, 7, 8, 9, 10, 11} : Finset (Fin 18)) ⊆
        (Finset.univ \ insert (0 : Fin 18) ∅).filter fun l ↦
          (if l = 5 then
            viewTransformLM2 (none : Option Bool) 0 (by omega) (viewOf lm2CounterScenario 3 5)
              [] (by simp)
          else
            viewTransformLM2 (none : Option Bool) 0 (by omega) (viewOf lm2CounterScenario 3 5)
              [l] (by simp)) = some false := by
      intro l hl
      have hlne : l ≠ 0 ∧ l ≠ 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine Finset.mem_filter.mpr ⟨by simp [hlne.1], ?_⟩
      rw [ite_eq_right hlne.2, vtLM2_three_len1]
      by_cases hlD : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4
      · have hconst : ∀ q₁ : Fin 18,
            viewOf lm2CounterScenario 3 5 [q₁, l] (by simp) = some false := by
          intro q₁
          rcases hlD with rfl | rfl | rfl | rfl <;> rfl
        rw [lemma_lm2_congr fun q₁ _ ↦ hconst q₁, lm2Step_const18]
      · push Not at hlD
        have heq : ∀ q₁ : Fin 18,
            viewOf lm2CounterScenario 3 5 [q₁, l] (by simp) = lm2R2 q₁ l := by
          intro q₁
          simp [viewOf_apply, lm2CounterScenario, lm2R3, hlne.1,
            hlD.1, hlD.2.1, hlD.2.2.1, hlD.2.2.2]
        rw [lemma_lm2_congr fun q₁ _ ↦ heq q₁,
          lm2Step_correct18 l ⟨hlne.1, hlD.1, hlD.2.1, hlD.2.2.1, hlD.2.2.2⟩]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hlD.1 | exact absurd rfl hlD.2.1 |
          exact absurd rfl hlD.2.2.1 | exact absurd rfl hlD.2.2.2 | rfl
    have hcard := Finset.card_le_card hsub
    have hdom : ((Finset.univ : Finset (Fin 18)) \ insert 0 ∅).card = 17 := by decide
    have hten : ({1, 2, 3, 4, 6, 7, 8, 9, 10, 11} : Finset (Fin 18)).card = 10 := by decide
    omega
  have hout12 : baPlusPlusLM2 (none : Option Bool) 4 4 1 0 12 (viewOf lm2CounterScenario 3 12) =
      some true := by
    unfold baPlusPlusLM2 omAlg
    simp only [omResolve, List.toFinset_nil, List.nil_append, List.length_nil,
      List.length_singleton, Nat.zero_lt_succ, show 1 < 1 + 1 by omega, ↓reduceDIte]
    refine strictMajorityOn_eq_of_lt ?_
    have hsub : ({1, 2, 3, 4, 13, 14, 15, 16, 17} : Finset (Fin 18)) ⊆
        (Finset.univ \ insert (0 : Fin 18) ∅).filter fun l ↦
          (if l = 12 then
            viewTransformLM2 (none : Option Bool) 0 (by omega) (viewOf lm2CounterScenario 3 12)
              [] (by simp)
          else
            viewTransformLM2 (none : Option Bool) 0 (by omega) (viewOf lm2CounterScenario 3 12)
              [l] (by simp)) = some true := by
      intro l hl
      have hlne : l ≠ 0 ∧ l ≠ 12 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine Finset.mem_filter.mpr ⟨by simp [hlne.1], ?_⟩
      rw [ite_eq_right hlne.2, vtLM2_three_len1]
      by_cases hlD : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4
      · have hconst : ∀ q₁ : Fin 18,
            viewOf lm2CounterScenario 3 12 [q₁, l] (by simp) = some true := by
          intro q₁
          rcases hlD with rfl | rfl | rfl | rfl <;> rfl
        rw [lemma_lm2_congr fun q₁ _ ↦ hconst q₁, lm2Step_const18]
      · push Not at hlD
        have heq : ∀ q₁ : Fin 18,
            viewOf lm2CounterScenario 3 12 [q₁, l] (by simp) = lm2R2 q₁ l := by
          intro q₁
          simp [viewOf_apply, lm2CounterScenario, lm2R3, hlne.1,
            hlD.1, hlD.2.1, hlD.2.2.1, hlD.2.2.2]
        rw [lemma_lm2_congr fun q₁ _ ↦ heq q₁,
          lm2Step_correct18 l ⟨hlne.1, hlD.1, hlD.2.1, hlD.2.2.1, hlD.2.2.2⟩]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hlD.1 | exact absurd rfl hlD.2.1 |
          exact absurd rfl hlD.2.2.1 | exact absurd rfl hlD.2.2.2 | rfl
    have hcard := Finset.card_le_card hsub
    have hdom : ((Finset.univ : Finset (Fin 18)) \ insert 0 ∅).card = 17 := by decide
    have hnine : ({1, 2, 3, 4, 13, 14, 15, 16, 17} : Finset (Fin 18)).card = 9 := by decide
    omega
  rw [hout5, hout12] at hagr
  exact Option.some.inj hagr |> Bool.noConfusion

end RefuteBAPPLM2

end Papers.arxiv_1511_08232
