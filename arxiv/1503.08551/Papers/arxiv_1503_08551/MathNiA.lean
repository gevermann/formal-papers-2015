module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cerna, Alexander Leitsch, "Analysis
   of Clause set Schema Aided by Automated Theorem Proving: A Case Study [Extended Paper]",
   arXiv:1503.08551v1, https://arxiv.org/abs/1503.08551v1. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Order.MinMax

/-!
# Mathematical Proof of the Non-Injectivity Assertion (NiA)

This module formalizes Section 3 (`sec:MathNiA`, `main.tex:281-310`) of Cerna and Leitsch
(`arXiv:1503.08551v1`), which proves the Non-Injectivity Assertion (infinitary pigeonhole principle)
for any total function `f : ℕ → Fin n` via the intermediate range-reduction predicate `rr`.

## Main definitions

* `Papers.arxiv_1503_08551.rr`: the range-reduction sentence `rr_f(m)`.

## Main results

* `Papers.arxiv_1503_08551.nia_induc_base`: Lemma `lem:Inducbase` (`main.tex:286-292`).
* `Papers.arxiv_1503_08551.nia_induc_step`: Lemma `lem:inDucstep` (`main.tex:294-300`),
  generalized to arbitrary `m : ℕ` without requiring `2 < m ≤ n`.
* `Papers.arxiv_1503_08551.nia_final`: Theorem `thm:finalpart` (`main.tex:302-308`).
-/

public section

namespace Papers.arxiv_1503_08551

/-- The range-reduction sentence `rr_f(m)` of Section 3 (`main.tex:284`): either `f` attains a
repeated value on two indices `p < q`, or `f` takes values in `{0, ..., m - 2}` cofinally often. -/
def rr {n : ℕ} (f : ℕ → Fin n) (m : ℕ) : Prop :=
  (∃ p q : ℕ, p < q ∧ f p = f q) ∨ ∀ x : ℕ, ∃ y : ℕ, x ≤ y ∧ (f y).val < m - 1

/-- Range reduction holds at the full codomain size `n` for every total `f : ℕ → Fin n`. -/
theorem rr_self {n : ℕ} (f : ℕ → Fin n) : rr f n := by
  classical
  by_cases hcol : ∃ p q : ℕ, p < q ∧ f p = f q
  · exact Or.inl hcol
  · refine Or.inr fun x ↦ ?_
    have hinj : Function.Injective f := by
      intro p q hpq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcol ⟨p, q, hlt, hpq⟩
      · exact hcol ⟨q, p, hgt, hpq.symm⟩
    by_cases hex : ∃ z : ℕ, (f z).val = n - 1
    · obtain ⟨z, hz⟩ := hex
      refine ⟨max x (z + 1), le_max_left _ _, ?_⟩
      have hne : f (max x (z + 1)) ≠ f z := fun heq ↦ by
        have := hinj heq
        have : z + 1 ≤ max x (z + 1) := le_max_right _ _
        omega
      have hval_ne : (f (max x (z + 1))).val ≠ n - 1 := fun hval ↦
        hne (Fin.ext (hval.trans hz.symm))
      have hlt : (f (max x (z + 1))).val < n := (f _).isLt
      omega
    · refine ⟨x, le_refl x, ?_⟩
      have hval_ne : (f x).val ≠ n - 1 := fun hval ↦ hex ⟨x, hval⟩
      have hlt : (f x).val < n := (f x).isLt
      omega

/-- Lemma `lem:Inducbase` (`main.tex:286-292`): for every total function `f : ℕ → Fin n`, either
`rr f n` holds or there exist `p < q` with `f p = f q`. -/
theorem nia_induc_base {n : ℕ} (f : ℕ → Fin n) :
    rr f n ∨ ∃ p q : ℕ, p < q ∧ f p = f q :=
  Or.inl (rr_self f)

/-- Lemma `lem:inDucstep` (`main.tex:294-300`): if `rr f m` holds then `rr f (m - 1)` also holds.
This generalizes the paper's side condition `2 < m ≤ n` to arbitrary `m : ℕ`. -/
theorem nia_induc_step {n m : ℕ} (f : ℕ → Fin n) (h : rr f m) : rr f (m - 1) := by
  classical
  rcases h with hcol | hinf
  · exact Or.inl hcol
  · by_cases hcol : ∃ p q : ℕ, p < q ∧ f p = f q
    · exact Or.inl hcol
    · have hinj : Function.Injective f := by
        intro p q hpq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hcol ⟨p, q, hlt, hpq⟩
        · exact hcol ⟨q, p, hgt, hpq.symm⟩
      refine Or.inr fun x ↦ ?_
      by_cases hm : m ≤ 1
      · obtain ⟨y, _, hy⟩ := hinf 0
        omega
      · by_cases hex : ∃ z : ℕ, (f z).val = m - 2
        · obtain ⟨z, hz⟩ := hex
          obtain ⟨y, hy_ge, hy_lt⟩ := hinf (max x (z + 1))
          have hne : f y ≠ f z := fun heq ↦ by
            have := hinj heq
            have : z + 1 ≤ max x (z + 1) := le_max_right _ _
            omega
          have hval_ne : (f y).val ≠ m - 2 := fun hval ↦
            hne (Fin.ext (hval.trans hz.symm))
          exact ⟨y, le_trans (le_max_left _ _) hy_ge, by omega⟩
        · obtain ⟨y, hy_ge, hy_lt⟩ := hinf x
          have hval_ne : (f y).val ≠ m - 2 := fun hval ↦ hex ⟨y, hval⟩
          exact ⟨y, hy_ge, by omega⟩

private theorem rr_sub_steps {n : ℕ} (f : ℕ → Fin n) (k : ℕ) (h : rr f n) : rr f (n - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hstep := nia_induc_step f ih
    rwa [Nat.sub_sub] at hstep

/-- Theorem `thm:finalpart` (`main.tex:302-308`): every total function `f : ℕ → Fin n` is
non-injective, i.e., there exist `i < j` with `f i = f j`. -/
theorem nia_final {n : ℕ} (f : ℕ → Fin n) :
    ∃ i j : ℕ, i < j ∧ f i = f j := by
  rcases nia_induc_base f with hrr | hcol
  · have h0 : rr f 0 := by
      simpa using rr_sub_steps f n hrr
    rcases h0 with hcol | hinf
    · exact hcol
    · obtain ⟨y, _, hy⟩ := hinf 0
      omega
  · exact hcol

/-- Non-degenerate intended-domain witness for Section 3: the periodic function `k ↦ k mod 3`
satisfies `rr`, the step reduction, and `nia_final`. -/
theorem nia_final_witness :
    let f : ℕ → Fin 3 := fun k ↦ ⟨k % 3, Nat.mod_lt k (by decide)⟩
    rr f 3 ∧ rr f 2 ∧ ∃ i j : ℕ, i < j ∧ f i = f j := by
  refine ⟨rr_self _, nia_induc_step _ (rr_self _), 0, 3, by decide, ?_⟩
  decide

end Papers.arxiv_1503_08551
