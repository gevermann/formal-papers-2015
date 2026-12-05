module

public import Papers.arxiv_1508_00403.NonBinary

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies and Counterexamples (`arXiv:1508.00403v1`)

Machine-checked counterexamples and repaired statements for the compiled-source statement and proof
discrepancies in Victoria Horan's preprint
*"On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs"* (`arXiv:1508.00403v1`),
corresponding to `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1508_00403.IsStrictPaperBallRel`,
  `Papers.arxiv_1508_00403.isStrictPaperBallRel_def`,
  `Papers.arxiv_1508_00403.isStrictPaperBallRel_iff`,
  `Papers.arxiv_1508_00403.ball_lemma_counterexample`,
  `Papers.arxiv_1508_00403.ball_lemma_counterexample_bfb`,
  `Papers.arxiv_1508_00403.ball_lemma_repaired`:
  refutes the strict-inequality ball characterization of Lemma 2.2 (lines 115–122) on
  genuine vertices in `deBruijnGraph (Fin 3) 4` (e.g. `[0, 1, 2, 0]` to `[0, 1, 2, 1]` at distance
  `2`), and records the weak-inequality repair from `mem_metricBall_deBruijnGraph_iff`.
* `Papers.arxiv_1508_00403.paperCountingFormula`,
  `Papers.arxiv_1508_00403.paperCountingFormula_def`,
  `Papers.arxiv_1508_00403.counting_lemma_counterexample_ternary`,
  `Papers.arxiv_1508_00403.counting_lemma_counterexample_quaternary`,
  `Papers.arxiv_1508_00403.counting_lemma_repaired`:
  refutes the printed bound `1 - d ^ (t / 2) + 2 * ∑ j < t, d ^ j` of Lemma 2.3
  (line 134) at `d = 3, n = 4, t = 2` (`8 > 6`) and `d = 4, n = 4, t = 2` (`10 > 7`), and
  records the sharp repaired bound `2 * ∑ j < t, Fintype.card α ^ j`.
* `Papers.arxiv_1508_00403.binary_four_case1a_counterexample`,
  `Papers.arxiv_1508_00403.binary_case2a_forced_zero`:
  machine-checked refutation of the auxiliary claim in Theorem 3.1 (Section 3, Case 1(a),
  line 510, for `n = 4, a = 1`) and clarification of Case 2(a) (lines 541–555), complementing the
  valid proof of `deBruijnGraph_two_isBallIdentifiable_one` in `Binary.lean`.

## Source correspondence

Corresponds to `README.md` (`## Formalization Notes`) and `main.tex` (`arXiv:1508.00403v1`):
* Section 2, Lemma 2.2 (lines 115–122): `ball_lemma_counterexample`,
  `ball_lemma_counterexample_bfb`, `ball_lemma_repaired`.
* Section 2, Lemma 2.3 (lines 133–135, 208–240):
  `counting_lemma_counterexample_ternary`, `counting_lemma_counterexample_quaternary`,
  `counting_lemma_repaired`.
* Section 3, Theorem 3.1 proof, Case 1(a) (lines 497–510) and Case 2(a) (lines 541–555):
  `binary_four_case1a_counterexample`, `binary_case2a_forced_zero`.

## Formalization notes

This module contains the formal counterexamples and repaired statements documented in
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1508_00403

section BallLemmaErratum

variable {α : Type*}

/-- The literal strict-inequality relation stated in Lemma 2.2 (lines 118–121) of
`arXiv:1508.00403v1`: `y = x`, or an FBF relation with `0 < b`, `f < b`, `g < b`, `f + b + g ≤ t`,
or a BFB relation with `0 < f`, `b < f`, `c < f`, `b + f + c ≤ t`. -/
def IsStrictPaperBallRel {n : ℕ} (x y : DeBruijnVertex α n) (t : ℕ) : Prop :=
  y = x ∨
    (∃ f b g, 0 < b ∧ f < b ∧ g < b ∧ f + b + g ≤ t ∧ DeBruijnVertex.IsFBFRel x f b g y) ∨
    (∃ b f c, 0 < f ∧ b < f ∧ c < f ∧ b + f + c ≤ t ∧ DeBruijnVertex.IsBFBRel x b f c y)

/-- Definitional expansion of `IsStrictPaperBallRel`. -/
lemma isStrictPaperBallRel_def {n : ℕ} (x y : DeBruijnVertex α n) (t : ℕ) :
    IsStrictPaperBallRel x y t =
      (y = x ∨
        (∃ f b g, 0 < b ∧ f < b ∧ g < b ∧ f + b + g ≤ t ∧ DeBruijnVertex.IsFBFRel x f b g y) ∨
        (∃ b f c, 0 < f ∧ b < f ∧ c < f ∧ b + f + c ≤ t ∧ DeBruijnVertex.IsBFBRel x b f c y)) :=
  rfl

/-- Logical characterization of `IsStrictPaperBallRel`. -/
@[simp, grind =]
lemma isStrictPaperBallRel_iff {n : ℕ} {x y : DeBruijnVertex α n} {t : ℕ} :
    IsStrictPaperBallRel x y t ↔
      y = x ∨
        (∃ f b g, 0 < b ∧ f < b ∧ g < b ∧ f + b + g ≤ t ∧ DeBruijnVertex.IsFBFRel x f b g y) ∨
        (∃ b f c, 0 < f ∧ b < f ∧ c < f ∧ b + f + c ≤ t ∧ DeBruijnVertex.IsBFBRel x b f c y) :=
  Iff.rfl

/-- Counterexample to Lemma 2.2 (FBF boundary move `B¹F¹`): in `deBruijnGraph (Fin 3) 4`,
the vertex `y = [0, 1, 2, 1]` lies in `metricBall [0, 1, 2, 0] 2` (`edist = 2`), yet does not
satisfy the strict-inequality condition `IsStrictPaperBallRel [0, 1, 2, 0] [0, 1, 2, 1] 2`. -/
theorem ball_lemma_counterexample :
    let x : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl
    let y : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl
    y ∈ (deBruijnGraph (Fin 3) 4).metricBall x 2 ∧ ¬ IsStrictPaperBallRel x y 2 := by
  intro x y
  refine ⟨mem_metricBall_two_zeroOneTwoZero_zeroOneTwoOne, ?_⟩
  rw [isStrictPaperBallRel_iff]
  rintro (heq | ⟨f, b, g, hb, hfb, hgb, hsum, hrel⟩ | ⟨b, f, c, hf, hbf, hcf, hsum, hrel⟩)
  · revert heq; decide
  · have hcases : (f = 0 ∧ b = 1 ∧ g = 0) ∨ (f = 0 ∧ b = 2 ∧ g = 0) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · revert hrel
        rw [DeBruijnVertex.isFBFRel_iff]
        decide
  · have hcases : (b = 0 ∧ f = 1 ∧ c = 0) ∨ (b = 0 ∧ f = 2 ∧ c = 0) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · revert hrel
        rw [DeBruijnVertex.isBFBRel_iff]
        decide

/-- Counterexample to Lemma 2.2 (BFB boundary move `F¹B¹`): in `deBruijnGraph (Fin 3) 4`,
the vertex `y = [1, 0, 1, 2]` lies in `metricBall [0, 0, 1, 2] 2`, yet violates
`IsStrictPaperBallRel [0, 0, 1, 2] [1, 0, 1, 2] 2`. -/
theorem ball_lemma_counterexample_bfb :
    let x : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk ([0, 0, 1, 2] : List (Fin 3)) rfl
    let y : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk ([1, 0, 1, 2] : List (Fin 3)) rfl
    y ∈ (deBruijnGraph (Fin 3) 4).metricBall x 2 ∧ ¬ IsStrictPaperBallRel x y 2 := by
  intro x y
  refine ⟨?_, ?_⟩
  · rw [mem_metricBall_two_deBruijnGraph_iff]
    right; right; right; right; left
    exact ⟨by decide, rfl⟩
  · rw [isStrictPaperBallRel_iff]
    rintro (heq | ⟨f, b, g, hb, hfb, hgb, hsum, hrel⟩ | ⟨b, f, c, hf, hbf, hcf, hsum, hrel⟩)
    · revert heq; decide
    · have hcases : (f = 0 ∧ b = 1 ∧ g = 0) ∨ (f = 0 ∧ b = 2 ∧ g = 0) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · revert hrel
          rw [DeBruijnVertex.isFBFRel_iff]
          decide
    · have hcases : (b = 0 ∧ f = 1 ∧ c = 0) ∨ (b = 0 ∧ f = 2 ∧ c = 0) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · revert hrel
          rw [DeBruijnVertex.isBFBRel_iff]
          decide

/-- Repaired Lemma 2.2: exact characterization of `(deBruijnGraph α n).metricBall x t`
using weak inequalities `f ≤ b`, `g ≤ b` (for `0 < b`) and `b ≤ f`, `c ≤ f` (for `0 < f`). -/
theorem ball_lemma_repaired {n t : ℕ} (x y : DeBruijnVertex α n) :
    y ∈ (deBruijnGraph α n).metricBall x t ↔
      y = x ∨
        (∃ f b g, 0 < b ∧ f + b + g ≤ t ∧ DeBruijnVertex.IsFBFRel x f b g y) ∨
        (∃ b f c, 0 < f ∧ b + f + c ≤ t ∧ DeBruijnVertex.IsBFBRel x b f c y) :=
  mem_metricBall_deBruijnGraph_iff

end BallLemmaErratum

section CountingLemmaErratum

/-- The upper bound formula `1 - d ^ (t / 2) + 2 * ∑ j ∈ Finset.range t, d ^ j` printed in
Lemma 2.3 (line 134) of `arXiv:1508.00403v1`, evaluated in `ℤ`. -/
def paperCountingFormula (d t : ℕ) : ℤ :=
  1 - (d : ℤ) ^ (t / 2) + 2 * ∑ j ∈ Finset.range t, (d : ℤ) ^ j

/-- Definitional expansion of `paperCountingFormula`. -/
lemma paperCountingFormula_def (d t : ℕ) :
    paperCountingFormula d t =
      1 - (d : ℤ) ^ (t / 2) + 2 * ∑ j ∈ Finset.range t, (d : ℤ) ^ j :=
  rfl

/-- Counterexample to Lemma 2.3 (`d = 3, n = 4, t = 2`): for `y = [0, 1, 2, 2]` in
`deBruijnGraph (Fin 3) 4`, `metricBall y 2 \ prefixFiber 2 y` realizes `8` distinct `2`-prefixes,
strictly exceeding `paperCountingFormula 3 2 = 6`. -/
theorem counting_lemma_counterexample_ternary :
    let y : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk ([0, 1, 2, 2] : List (Fin 3)) rfl
    let cnt :=
      (prefixVertex (by decide : 2 ≤ 4) ''
        ((deBruijnGraph (Fin 3) 4).metricBall y 2 \ prefixFiber 2 y)).ncard
    (cnt : ℤ) = 8 ∧ paperCountingFormula 3 2 = 6 ∧ paperCountingFormula 3 2 < cnt := by
  intro y
  have hformula : paperCountingFormula 3 2 = 6 := by decide
  let s : Finset (DeBruijnVertex (Fin 3) 2) :=
    Finset.univ.filter fun p ↦ p ≠ DeBruijnVertex.mk ([0, 2] : List (Fin 3)) rfl
  have hs_card : s.card = 8 := by decide
  have hs_sub :
      (s : Set (DeBruijnVertex (Fin 3) 2)) ⊆
        prefixVertex (by decide : 2 ≤ 4) ''
          ((deBruijnGraph (Fin 3) 4).metricBall y 2 \ prefixFiber 2 y) := by
    intro p hp
    have hpne : p ≠ DeBruijnVertex.mk ([0, 2] : List (Fin 3)) rfl := (Finset.mem_filter.mp hp).2
    have hcases :
        p = DeBruijnVertex.mk [0, 0] rfl ∨ p = DeBruijnVertex.mk [0, 1] rfl ∨
        p = DeBruijnVertex.mk [1, 0] rfl ∨ p = DeBruijnVertex.mk [1, 1] rfl ∨
        p = DeBruijnVertex.mk [1, 2] rfl ∨ p = DeBruijnVertex.mk [2, 0] rfl ∨
        p = DeBruijnVertex.mk [2, 1] rfl ∨ p = DeBruijnVertex.mk [2, 2] rfl := by
      revert p hpne
      decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨DeBruijnVertex.mk [0, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 0, 2, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [0, 1, 2, 2] rfl,
        ⟨(deBruijnGraph (Fin 3) 4).self_mem_metricBall _ 2,
          by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 1, 2, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 1, 2, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; left; exact ⟨by decide, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 2, 2, 0] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; left; exact ⟨[1, 2, 2], 0, 0, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 2, 2, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 1, 2, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; left; exact ⟨by decide, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 2, 0, 0] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; right; left; exact ⟨by decide, rfl⟩
  have hle : (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 3) 4).metricBall y 2 \ prefixFiber 2 y)).ncard ≤ 8 := by
    have hupper := ncard_prefixVertex_metricBall_diff_prefixFiber_le (α := Fin 3)
      (n := 4) (t := 2) (by decide) (by decide) y
    simpa [Fintype.card_fin] using hupper
  have hge : 8 ≤ (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 3) 4).metricBall y 2 \ prefixFiber 2 y)).ncard := by
    have h1 := Set.ncard_le_ncard hs_sub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hs_card] at h1
  have hcnt : (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 3) 4).metricBall y 2 \ prefixFiber 2 y)).ncard = 8 :=
    le_antisymm hle hge
  refine ⟨by exact_mod_cast hcnt, hformula, ?_⟩
  omega

/-- Counterexample to Lemma 2.3 (`d = 4, n = 4, t = 2`): for `y = [0, 1, 2, 3]` in
`deBruijnGraph (Fin 4) 4`, `metricBall y 2 \ prefixFiber 2 y` realizes `10` distinct `2`-prefixes,
strictly exceeding `paperCountingFormula 4 2 = 7`. -/
theorem counting_lemma_counterexample_quaternary :
    let y : DeBruijnVertex (Fin 4) 4 := DeBruijnVertex.mk ([0, 1, 2, 3] : List (Fin 4)) rfl
    let cnt :=
      (prefixVertex (by decide : 2 ≤ 4) ''
        ((deBruijnGraph (Fin 4) 4).metricBall y 2 \ prefixFiber 2 y)).ncard
    (cnt : ℤ) = 10 ∧ paperCountingFormula 4 2 = 7 ∧ paperCountingFormula 4 2 < cnt := by
  intro y
  have hformula : paperCountingFormula 4 2 = 7 := by decide
  let s : Finset (DeBruijnVertex (Fin 4) 2) :=
    { DeBruijnVertex.mk [0, 0] rfl, DeBruijnVertex.mk [1, 0] rfl,
      DeBruijnVertex.mk [2, 0] rfl, DeBruijnVertex.mk [3, 0] rfl,
      DeBruijnVertex.mk [0, 1] rfl, DeBruijnVertex.mk [1, 1] rfl,
      DeBruijnVertex.mk [2, 1] rfl, DeBruijnVertex.mk [3, 1] rfl,
      DeBruijnVertex.mk [1, 2] rfl, DeBruijnVertex.mk [2, 3] rfl }
  have hs_card : s.card = 10 := by decide
  have hs_sub :
      (s : Set (DeBruijnVertex (Fin 4) 2)) ⊆
        prefixVertex (by decide : 2 ≤ 4) ''
          ((deBruijnGraph (Fin 4) 4).metricBall y 2 \ prefixFiber 2 y) := by
    intro p hp
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨DeBruijnVertex.mk [0, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 0, 3, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 1, 3, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 2, 3, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [3, 0, 1, 2] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; left; exact ⟨[0, 1, 2], 3, 3, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [0, 1, 2, 3] rfl,
        ⟨(deBruijnGraph (Fin 4) 4).self_mem_metricBall _ 2,
          by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 1, 2, 3] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; left; exact ⟨by decide, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 1, 2, 3] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; left; exact ⟨by decide, rfl⟩
    · refine ⟨DeBruijnVertex.mk [3, 1, 2, 3] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; left; exact ⟨by decide, rfl⟩
    · refine ⟨DeBruijnVertex.mk [1, 2, 3, 0] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; left; exact ⟨[1, 2, 3], 0, 0, rfl, rfl⟩
    · refine ⟨DeBruijnVertex.mk [2, 3, 0, 0] rfl, ⟨?_, by rw [mem_prefixFiber_iff]; decide⟩, rfl⟩
      rw [mem_metricBall_two_deBruijnGraph_iff]
      right; right; right; right; right; left; exact ⟨by decide, rfl⟩
  have hle : (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 4) 4).metricBall y 2 \ prefixFiber 2 y)).ncard ≤ 10 := by
    have hupper := ncard_prefixVertex_metricBall_diff_prefixFiber_le (α := Fin 4)
      (n := 4) (t := 2) (by decide) (by decide) y
    simpa [Fintype.card_fin] using hupper
  have hge : 10 ≤ (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 4) 4).metricBall y 2 \ prefixFiber 2 y)).ncard := by
    have h1 := Set.ncard_le_ncard hs_sub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hs_card] at h1
  have hcnt : (prefixVertex (by decide : 2 ≤ 4) ''
      ((deBruijnGraph (Fin 4) 4).metricBall y 2 \ prefixFiber 2 y)).ncard = 10 :=
    le_antisymm hle hge
  refine ⟨by exact_mod_cast hcnt, hformula, ?_⟩
  omega

/-- Repaired Lemma 2.3: for any finite alphabet `α`, `1 ≤ t`, and `2 * t ≤ n`,
the number of distinct `t`-prefixes in `(deBruijnGraph α n).metricBall y t \ prefixFiber t y` is
at most `2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j` (and strictly less than `Fintype.card α ^ t`
whenever `3 ≤ Fintype.card α`). -/
theorem counting_lemma_repaired {α : Type*} [Fintype α] {n t : ℕ} (ht : 1 ≤ t) (htn : 2 * t ≤ n)
    (y : DeBruijnVertex α n) :
    (prefixVertex (by omega : t ≤ n) ''
      ((deBruijnGraph α n).metricBall y t \ prefixFiber t y)).ncard ≤
        2 * ∑ j ∈ Finset.range t, Fintype.card α ^ j :=
  ncard_prefixVertex_metricBall_diff_prefixFiber_le ht htn y

end CountingLemmaErratum

section BinaryProofStepErrata

/-- Refutation of the auxiliary claim in Theorem 3.1 (Section 3, Case 1(a), line 510 of
`arXiv:1508.00403v1`): for `n = 4` and `a = 1`, `x = 0111` has `1`-neighbors `0011` and `1011`
whose second-to-last and third-to-last letters (`x₃ = 1` vs `x₂ = 0`) are distinct, matching
`B₁(y)` (`y = 1110`). -/
theorem binary_four_case1a_counterexample :
    let x : DeBruijnVertex (Fin 2) 4 := DeBruijnVertex.mk ([0, 1, 1, 1] : List (Fin 2)) rfl
    let y : DeBruijnVertex (Fin 2) 4 := DeBruijnVertex.mk ([1, 1, 1, 0] : List (Fin 2)) rfl
    x.val.drop 1 = y.val.take 3 ∧
      ∃ z₁ z₂ : DeBruijnVertex (Fin 2) 4,
        z₁ ≠ z₂ ∧
        z₁ ∈ (deBruijnGraph (Fin 2) 4).metricBall x 1 ∧
        z₂ ∈ (deBruijnGraph (Fin 2) 4).metricBall x 1 ∧
        z₁.val[1]? ≠ z₁.val[2]? ∧
        z₂.val[1]? ≠ z₂.val[2]? := by
  intro x y
  refine ⟨rfl, DeBruijnVertex.mk [0, 0, 1, 1] rfl, DeBruijnVertex.mk [1, 0, 1, 1] rfl,
    by decide, ?_, ?_, by decide, by decide⟩
  · rw [mem_metricBall_one_deBruijnGraph_iff]
    right; right; exact ⟨[0, 1, 1], 0, 1, rfl, rfl⟩
  · rw [mem_metricBall_one_deBruijnGraph_iff]
    right; right; exact ⟨[0, 1, 1], 1, 1, rfl, rfl⟩

/-- Clarification of Theorem 3.1 (Section 3, Case 2(a), lines 541–555 of `arXiv:1508.00403v1`):
the equality `1y₁0x₂…x_{n-2} = 10x₂…x_{n-1}` forces `y₁ = 0` and `x₂ = x₃ = … = x_{n-1} = 0`
(so `a = 0`, and `a = 1` cannot arise in Case 2(a)), while `x = [0, 0, 0, 1], y = [0, 0, 0, 0]`
shows that `xₙ` is not forced to equal `0` by that equation alone. -/
theorem binary_case2a_forced_zero {n : ℕ} (hn : 4 ≤ n)
    {x y : DeBruijnVertex (Fin 2) n}
    (hcase2a :
      (1 : Fin 2) :: y.val[0]'(by rw [y.length_val]; omega) :: 0 :: (x.val.drop 1).take (n - 3) =
        (1 : Fin 2) :: 0 :: (x.val.drop 1).take (n - 2)) :
    y.val[0]'(by rw [y.length_val]; omega) = 0 ∧
      ∀ i, 1 ≤ i → ∀ (hi2 : i < n - 1), x.val[i]'(by rw [x.length_val]; omega) = 0 := by
  have hy0_eq : y.val[0]'(by rw [y.length_val]; omega) = 0 := by
    have h1 := congrArg (fun l : List (Fin 2) ↦ l[1]?) hcase2a
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1
  have htail :
      (0 : Fin 2) :: (x.val.drop 1).take (n - 3) = (x.val.drop 1).take (n - 2) := by
    have h2 := congrArg (List.drop 2) hcase2a
    simpa only [List.drop_succ_cons, List.drop_zero] using h2
  have hx1 : x.val[1]'(by rw [x.length_val]; omega) = 0 := by
    have h0 := congrArg (fun l : List (Fin 2) ↦ l[0]?) htail
    rw [List.getElem?_cons_zero, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by rw [x.length_val]; omega : 1 < x.val.length),
      Option.some.injEq] at h0
    exact h0.symm
  have hx_step : ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < n - 1),
      x.val[k + 1]'(by rw [x.length_val]; omega) = x.val[k]'(by rw [x.length_val]; omega) := by
    intro k hk1 hk2
    have hk := congrArg (fun l : List (Fin 2) ↦ l[k]?) htail
    have hleft : ((0 : Fin 2) :: (x.val.drop 1).take (n - 3))[k]? =
        some (x.val[k]'(by rw [x.length_val]; omega)) := by
      rcases k with _ | k'
      · omega
      · rw [List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega),
          List.getElem?_drop, List.getElem?_eq_getElem (by rw [x.length_val]; omega)]
        congr 2
        omega
    have hright : ((x.val.drop 1).take (n - 2))[k]? =
        some (x.val[k + 1]'(by rw [x.length_val]; omega)) := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getElem?_eq_getElem (by rw [x.length_val]; omega)]
      congr 2
      omega
    rw [hleft, hright, Option.some.injEq] at hk
    exact hk.symm
  refine ⟨hy0_eq, fun i hi1 hi2 ↦ ?_⟩
  have hrec : ∀ m (hm : 1 + m < n - 1),
      x.val[1 + m]'(by rw [x.length_val]; omega) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hx1
    | succ m ih =>
      intro hm
      have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
      have h2 := hx_step (1 + m) (by omega) (by omega)
      calc x.val[1 + (m + 1)]'(by rw [x.length_val]; omega)
          = x.val[(1 + m) + 1]'(by rw [x.length_val]; omega) := by congr 1
        _ = x.val[1 + m]'(by rw [x.length_val]; omega) := h2
        _ = 0 := ih (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi1
  subst hm
  simpa [Nat.add_comm] using hrec m (by omega)

end BinaryProofStepErrata

end Papers.arxiv_1508_00403
