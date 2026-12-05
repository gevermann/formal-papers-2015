module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Albert Atserias, Jose L. Balcazar, and Marie Ely Piceno,
"Relative Entailment Among Probabilistic Implications", arXiv:1501.04826 (v5),
https://arxiv.org/abs/1501.04826 (published in Logical Methods in Computer
Science, Vol. 15, Issue 1, 2019, DOI 10.23638/LMCS-15(1:10)2019). Original paper
copyright (c) 2015-2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1501_04826.LPDuality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Confidence Thresholds, Homogeneity, and Few-Premise Relative Characterizations

Complete characterizations of relative entailment `B, Σ ⊨_γ X₀ → Y₀` for one premise, bottom-closed
antecedents, low thresholds `γ < 1 / k`, and high thresholds `γ ≥ (k - 1) / k`; the homogeneity
property `RelEnforcesHomogeneityOn` and its classical-entailment / Horn-unsatisfiability /
common-closure characterizations; and the stand-alone (`B = ∅`) results for Example 1.1, Theorems
3.1–3.2, and Propositions 3.3–3.4, formalized from Sections 1, 3.1, 4, and 5 of Albert Atserias,
José L. Balcázar, and Marie Ely Piceno, *Relative Entailment Among Probabilistic Implications*
(`arXiv:1501.04826v5`, LMCS 15(1:10), 2019).

## Main declarations

- `relEntails_singleton_iff`, `relEntailsOn_singleton_iff` (Theorem 4.1) and
  `entails_singleton_iff`, `entailsOn_singleton_iff` (Theorem 3.1): one-premise relative and
  stand-alone entailment characterizations.
- `classicalEntails_singleton_counterexample`, `classicalEntails_singleton_counterexample_fin3`:
  Example 1.1 showing augmentation failure at every `γ ∈ (0, 1)`.
- `subset_support_iff_entails_union_ante` (Proposition 3.3) and
  `pair_ante_subset_iff_classicalEntails` (Proposition 3.4).
- `relEntailsOn_of_ante_subset_closure_empty`, `relEntails_of_ante_subset_closure_empty`,
  `relEntailsOn_iff_of_ante_subset_closure_empty`: Proposition 4.2 (bottom-closed antecedent).
- `relEntailsOn_tfae_of_lt_inv_card`, `relEntails_tfae_of_lt_inv_card` (Theorem 4.3): low-threshold
  `γ < 1 / k` collapse to a single premise relative to `B`.
- `RelEnforcesHomogeneityOn`, `RelEnforcesHomogeneity`, `EnforcesHomogeneityOn`,
  `EnforcesHomogeneity` (Definition 5.1), `relEnforcesHomogeneityOn_of_relProperEntailsOn`
  (Lemma 5.2), `relEnforcesHomogeneityOn_pair_iff` (Lemma 5.4),
  `relEnforcesHomogeneityOn_iff_classicalEntails`, `relEnforcesHomogeneityOn_iff_horn_unsat`
  (Lemma 5.5), `threePremiseBench`, and `relEnforcesHomogeneityOn_of_common_closure_ante`
  (Lemma 5.6).
- `relEntailsOn_tfae_of_sub_one_div_le`, `relEntails_tfae_of_sub_one_div_le` (Theorem 5.3):
  high-threshold `γ ≥ (k - 1) / k` characterization relative to `B`.
- `entailsOn_pair_iff_of_half_le`, `entails_pair_iff_of_half_le`, `entails_pair_iff_of_lt_half`,
  `exampleOfTwo_entails_iff`, `exampleOfTwo_entails_iff_fin4` (Theorem 3.2 and Eq. (3.1)).

## Source correspondence

Anchored to `journal_revision_with_bib.tex` (`arXiv:1501.04826v5`):

- Section 1 (Example 1.1): `classicalEntails_singleton_counterexample`.
- Section 3.1 (Theorem 3.1, Eq. (3.1), Theorem 3.2, Proposition 3.3, Proposition 3.4):
  `entails_singleton_iff`, `entails_pair_iff_of_half_le`, `entails_pair_iff_of_lt_half`,
  `exampleOfTwo_entails_iff`, `subset_support_iff_entails_union_ante`,
  `pair_ante_subset_iff_classicalEntails`.
- Section 4 (Theorem 4.1, Proposition 4.2, Theorem 4.3): `relEntails_singleton_iff`,
  `relEntailsOn_of_ante_subset_closure_empty`, `relEntailsOn_tfae_of_lt_inv_card`.
- Section 5 (Definition 5.1, Lemma 5.2, Theorem 5.3, Lemma 5.4, Lemma 5.5, Lemma 5.6):
  `RelEnforcesHomogeneityOn`, `relEnforcesHomogeneityOn_of_relProperEntailsOn`,
  `relEntailsOn_tfae_of_sub_one_div_le`, `relEnforcesHomogeneityOn_pair_iff`,
  `relEnforcesHomogeneityOn_iff_classicalEntails`, `relEnforcesHomogeneityOn_iff_horn_unsat`,
  `threePremiseBench`, `relEnforcesHomogeneityOn_of_common_closure_ante`.
-/

public section

namespace Papers.arxiv_1501_04826

/-! ### One-Premise Relative & Stand-Alone Characterizations (Theorems 4.1 & 3.1, Example 1.1) -/

section Singleton

variable {α : Type*}

/-- **Theorem 4.1 (`th:case1withB`)**: at confidence threshold `γ ∈ (0, 1)`, a single partial
premise `r₁` entails `r₀` relative to `B` iff either `r₀.cons ⊆ closure B r₀.ante` or both
`r₁.ante ⊆ closure B r₀.ante` and `r₀.ante ∪ r₀.cons ⊆ closure B (r₁.ante ∪ r₁.cons)`. -/
theorem relEntails_singleton_iff [DecidableEq α] {B : Finset (PartialImpl α)} {γ : ℝ}
    {r₁ r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    RelEntails B ({r₁} : Finset (PartialImpl α)) γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        (r₁.ante ⊆ closure B r₀.ante ∧
          r₀.ante ∪ r₀.cons ⊆ closure B (r₁.ante ∪ r₁.cons)) := by
  constructor
  · intro hEnt
    obtain ⟨Δ, hΔsub, hprop⟩ := exists_minimal_relEntailsOn hEnt
    rcases Finset.subset_singleton_iff.mp hΔsub with rfl | rfl
    · exact Or.inl ((relEntails_empty_iff B hγ₀ hγ₁.le).mp hprop.1)
    · obtain ⟨lam, hsol⟩ := (relEntails_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
      obtain ⟨_, hsupp, _, hante, _, _, _⟩ :=
        relProperEntails_chaos hγ₀ hγ₁ (Finset.singleton_nonempty r₁) hprop hsol
      rw [Finset.singleton_biUnion, PartialImpl.support_def, PartialImpl.support_def] at hsupp
      exact Or.inr ⟨hante r₁ (Finset.mem_singleton_self r₁), hsupp⟩
  · rintro (hsub | ⟨hante, hsupp⟩)
    · exact relEntailsOn_of_cons_subset_closure B id {r₁} hγ₁.le hsub
    · refine IsRelDualWeightSol.relEntailsOn (lam := fun _ ↦ 1)
        ⟨fun _ _ ↦ zero_le_one, fun Z ↦ ?_⟩
      rw [Finset.sum_singleton, one_mul, id_eq]
      by_cases hcl : closure B Z = Z
      · by_cases hwit : r₁.Witnesses Z
        · have hwit₀ : r₀.Witnesses Z := by
            rw [PartialImpl.witnesses_def] at hwit ⊢
            exact hsupp.trans ((closure_mono hwit).trans_eq hcl)
          rw [relWeight_of_witnesses hcl hwit, relWeight_of_witnesses hcl hwit₀]
        · by_cases hvio : r₁.Violates Z
          · rw [relWeight_of_violates hcl hvio]
            exact neg_le_relWeight hγ₀.le
          · have hncov₁ : ¬ r₁.Covers Z := fun hcov ↦
              hvio (PartialImpl.violates_iff_covers_and_not_witnesses.mpr ⟨hcov, hwit⟩)
            have hncov₀ : ¬ r₀.Covers Z := fun hcov₀ ↦
              hncov₁ (PartialImpl.covers_iff.mpr
                (hante.trans ((closure_mono (PartialImpl.covers_iff.mp hcov₀)).trans_eq hcl)))
            rw [relWeight_of_not_covers hncov₁, relWeight_of_not_covers hncov₀]
      · rw [relWeight_of_not_closed hcl, relWeight_of_not_closed hcl]

/-- Indexed singleton version of Theorem 4.1 (`th:case1withB`). -/
theorem relEntailsOn_singleton_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {i : ι} {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    RelEntailsOn B p {i} γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        ((p i).ante ⊆ closure B r₀.ante ∧
          r₀.ante ∪ r₀.cons ⊆ closure B ((p i).ante ∪ (p i).cons)) := by
  rw [← relEntailsOn_image_iff, Finset.image_singleton, relEntails_singleton_iff hγ₀ hγ₁]

/-- **Theorem 3.1 (`th:case1`)**: stand-alone (`B = ∅`) single-premise characterization at
confidence threshold `γ ∈ (0, 1)`. -/
theorem entails_singleton_iff [DecidableEq α] {γ : ℝ} {r₁ r₀ : PartialImpl α}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    Entails ({r₁} : Finset (PartialImpl α)) γ r₀ ↔
      r₀.cons ⊆ r₀.ante ∨ (r₁.ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ r₁.ante ∪ r₁.cons) := by
  simpa only [entails_eq_relEntails, closure_empty_background] using
    relEntails_singleton_iff (B := ∅) (r₁ := r₁) (r₀ := r₀) hγ₀ hγ₁

/-- Indexed stand-alone singleton version of Theorem 3.1 (`th:case1`). -/
theorem entailsOn_singleton_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {i : ι} {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    EntailsOn p {i} γ r₀ ↔
      r₀.cons ⊆ r₀.ante ∨
        ((p i).ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ (p i).ante ∪ (p i).cons) := by
  simpa only [entailsOn_eq_relEntailsOn, closure_empty_background] using
    relEntailsOn_singleton_iff (B := ∅) (p := p) (i := i) (r₀ := r₀) hγ₀ hγ₁

/-- **Example 1.1**: for distinct attributes `a`, `b`, `c`, `{a} ⇒ {b}` classically entails
`{a, c} ⇒ {b, c}`, yet `{a} → {b}` does not entail `{a, c} → {b, c}` at any `γ ∈ (0, 1)`. -/
theorem classicalEntails_singleton_counterexample [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ClassicalEntails ({⟨{a}, {b}⟩} : Finset (PartialImpl α)) ⟨{a, c}, {b, c}⟩ ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
        ¬ Entails ({⟨{a}, {b}⟩} : Finset (PartialImpl α)) γ ⟨{a, c}, {b, c}⟩ := by
  refine ⟨?_, fun γ hγ hEnt ↦ ?_⟩
  · rw [classicalEntails_iff]
    intro Z hZ
    rw [PartialImpl.classicalSatisfies_iff]
    intro hacZ
    have haZ : a ∈ Z := hacZ (Finset.mem_insert_self a {c})
    have hcZ : c ∈ Z := hacZ (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hsat := hZ ⟨{a}, {b}⟩ (Finset.mem_singleton_self _)
    rw [PartialImpl.classicalSatisfies_iff] at hsat
    have hbZ : b ∈ Z := hsat (Finset.singleton_subset_iff.mpr haZ) (Finset.mem_singleton_self b)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxc
    · exact hbZ
    · rw [Finset.mem_singleton.mp hxc]
      exact hcZ
  · rw [entails_singleton_iff hγ.1 hγ.2] at hEnt
    rcases hEnt with hsub | ⟨_, hsupp⟩
    · have hb : b ∈ ({a, c} : Finset α) := hsub (Finset.mem_insert_self b {c})
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hab rfl
      · exact hbc rfl
    · have hc : c ∈ ({a} ∪ {b} : Finset α) :=
        hsupp (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      simp only [Finset.mem_union, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hac rfl
      · exact hbc rfl

/-- Concrete `Fin 3` instance of Example 1.1. -/
theorem classicalEntails_singleton_counterexample_fin3 :
    ClassicalEntails ({⟨{0}, {1}⟩} : Finset (PartialImpl (Fin 3))) ⟨{0, 2}, {1, 2}⟩ ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
        ¬ Entails ({⟨{0}, {1}⟩} : Finset (PartialImpl (Fin 3))) γ ⟨{0, 2}, {1, 2}⟩ :=
  classicalEntails_singleton_counterexample (a := (0 : Fin 3)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)

/-- **Proposition 3.3**: assuming `¬ Y₁ ⊆ X₁ ∪ X₂` (the non-tautology guard of the conclusion
`X₁ ∪ X₂ → Y₁`) and `γ ∈ (0, 1)`, the inclusion `X₂ ⊆ X₁ ∪ Y₁` is equivalent to
`X₁ → Y₁ ⊨_γ X₁ ∪ X₂ → Y₁`. -/
theorem subset_support_iff_entails_union_ante [DecidableEq α] {γ : ℝ}
    {X₁ Y₁ X₂ : Finset α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hnt : ¬ Y₁ ⊆ X₁ ∪ X₂) :
    X₂ ⊆ X₁ ∪ Y₁ ↔ Entails ({⟨X₁, Y₁⟩} : Finset (PartialImpl α)) γ ⟨X₁ ∪ X₂, Y₁⟩ := by
  rw [entails_singleton_iff hγ₀ hγ₁]
  simp only [hnt, false_or, Finset.subset_union_left, true_and]
  constructor
  · intro h
    exact Finset.union_subset (Finset.union_subset Finset.subset_union_left h)
      Finset.subset_union_right
  · intro h
    exact (Finset.subset_union_right.trans Finset.subset_union_left).trans h

/-- **Proposition 3.4**: `X₁ ⊆ X₂ ∪ Y₂` and `X₂ ⊆ X₁ ∪ Y₁` hold jointly iff the classical
implications `X₁ ⇒ Y₁` and `X₂ ⇒ Y₂` entail both `X₁ ⇒ X₁ Y₁ X₂ Y₂` and `X₂ ⇒ X₁ Y₁ X₂ Y₂`. -/
theorem pair_ante_subset_iff_classicalEntails [DecidableEq α] {r₁ r₂ : PartialImpl α} :
    (r₁.ante ⊆ r₂.ante ∪ r₂.cons ∧ r₂.ante ⊆ r₁.ante ∪ r₁.cons) ↔
      ClassicalEntails ({r₁, r₂} : Finset (PartialImpl α))
        ⟨r₁.ante, r₁.ante ∪ r₁.cons ∪ (r₂.ante ∪ r₂.cons)⟩ ∧
      ClassicalEntails ({r₁, r₂} : Finset (PartialImpl α))
        ⟨r₂.ante, r₁.ante ∪ r₁.cons ∪ (r₂.ante ∪ r₂.cons)⟩ := by
  rw [classicalEntails_iff, classicalEntails_iff]
  constructor
  · rintro ⟨h12, h21⟩
    constructor
    · intro Z hZ
      rw [PartialImpl.classicalSatisfies_iff]
      intro h1A
      have h1C : r₁.cons ⊆ Z :=
        PartialImpl.classicalSatisfies_iff.mp (hZ r₁ (Finset.mem_insert_self _ _)) h1A
      have h2A : r₂.ante ⊆ Z := h21.trans (Finset.union_subset h1A h1C)
      have h2C : r₂.cons ⊆ Z :=
        PartialImpl.classicalSatisfies_iff.mp
          (hZ r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h2A
      exact Finset.union_subset (Finset.union_subset h1A h1C) (Finset.union_subset h2A h2C)
    · intro Z hZ
      rw [PartialImpl.classicalSatisfies_iff]
      intro h2A
      have h2C : r₂.cons ⊆ Z :=
        PartialImpl.classicalSatisfies_iff.mp
          (hZ r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h2A
      have h1A : r₁.ante ⊆ Z := h12.trans (Finset.union_subset h2A h2C)
      have h1C : r₁.cons ⊆ Z :=
        PartialImpl.classicalSatisfies_iff.mp (hZ r₁ (Finset.mem_insert_self _ _)) h1A
      exact Finset.union_subset (Finset.union_subset h1A h1C) (Finset.union_subset h2A h2C)
  · rintro ⟨hce1, hce2⟩
    constructor
    · by_contra hnot
      let Z : Finset α := r₂.ante ∪ r₂.cons
      have hZ : ∀ r ∈ ({r₁, r₂} : Finset (PartialImpl α)), r.ClassicalSatisfies Z := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr₂
        · exact fun hA ↦ absurd hA hnot
        · rw [Finset.mem_singleton.mp hr₂]
          exact fun _ ↦ Finset.subset_union_right
      have hsat := PartialImpl.classicalSatisfies_iff.mp (hce2 Z hZ) Finset.subset_union_left
      exact hnot ((Finset.subset_union_left.trans Finset.subset_union_left).trans hsat)
    · by_contra hnot
      let Z : Finset α := r₁.ante ∪ r₁.cons
      have hZ : ∀ r ∈ ({r₁, r₂} : Finset (PartialImpl α)), r.ClassicalSatisfies Z := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr₂
        · exact fun _ ↦ Finset.subset_union_right
        · rw [Finset.mem_singleton.mp hr₂]
          exact fun hA ↦ absurd hA hnot
      have hsat := PartialImpl.classicalSatisfies_iff.mp (hce1 Z hZ) Finset.subset_union_left
      exact hnot ((Finset.subset_union_left.trans Finset.subset_union_right).trans hsat)

end Singleton

/-! ### Empty / Bottom-Closed Antecedent (Proposition 4.2) and Low Thresholds (Theorem 4.3) -/

section LowThreshold

variable {α : Type*}

/-- **Proposition 4.2 (`prop:emptyantec`, indexed `Finset` equivalence)**: when
`r₀.ante ⊆ closure B ∅` and `γ ∈ (0, 1)`, relative entailment from `(p, K)` is equivalent to
either `r₀.cons ⊆ closure B r₀.ante` or single-premise inclusion for some `j ∈ K`. -/
theorem relEntailsOn_iff_of_ante_subset_closure_empty [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι} {r₀ : PartialImpl α}
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hbot : r₀.ante ⊆ closure B ∅) :
    RelEntailsOn B p K γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        ∃ j ∈ K, (p j).ante ⊆ closure B r₀.ante ∧
          r₀.ante ∪ r₀.cons ⊆ closure B ((p j).ante ∪ (p j).cons) := by
  constructor
  · intro hEnt
    obtain ⟨L, hLK, hprop⟩ := exists_minimal_relEntailsOn hEnt
    rcases L.eq_empty_or_nonempty with rfl | hL
    · exact Or.inl ((relEntailsOn_empty_iff B p hγ₀ hγ₁.le).mp hprop.1)
    · obtain ⟨j, hjL⟩ := hL
      have hante : (p j).ante ⊆ closure B r₀.ante :=
        hprop.premise_ante_subset_closure hγ₁ ⟨j, hjL⟩ hjL
      have hr₀_sub_cons : r₀.ante ⊆ closure B (p j).cons :=
        hbot.trans (closure_mono (Finset.empty_subset _))
      have hunion_sub : r₀.ante ∪ (p j).cons ⊆ closure B (p j).cons :=
        Finset.union_subset hr₀_sub_cons (subset_closure B _)
      have hcl_sub : closure B (r₀.ante ∪ (p j).cons) ⊆ closure B (p j).cons :=
        (closure_mono hunion_sub).trans_eq (closure_idem B _)
      have hcons_sub : r₀.cons ⊆ closure B (p j).cons :=
        (hprop.cons_subset_closure_ante_union_cons hγ₁ ⟨j, hjL⟩ hjL).trans hcl_sub
      have hsupp_sub : r₀.ante ∪ r₀.cons ⊆ closure B ((p j).ante ∪ (p j).cons) :=
        (Finset.union_subset hr₀_sub_cons hcons_sub).trans
          (closure_mono Finset.subset_union_right)
      exact Or.inr ⟨j, hLK hjL, hante, hsupp_sub⟩
  · rintro (hsub | ⟨j, hjK, hante, hsupp⟩)
    · exact relEntailsOn_of_cons_subset_closure B p K hγ₁.le hsub
    · have hsing : RelEntailsOn B p {j} γ r₀ :=
        (relEntailsOn_singleton_iff hγ₀ hγ₁).mpr (Or.inr ⟨hante, hsupp⟩)
      exact relEntailsOn_mono (Finset.singleton_subset_iff.mpr hjK) hsing

/-- **Proposition 4.2 (`prop:emptyantec`, `Fin k` form)**: for `k ≥ 1`, `γ ∈ (0, 1)`, and
`r₀.ante ⊆ closure B ∅`, if `B, p 0, ..., p (k-1) ⊨_γ r₀`, then some single premise `p j`
already entails `r₀` relative to `B`. -/
theorem relEntailsOn_of_ante_subset_closure_empty [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hbot : r₀.ante ⊆ closure B ∅)
    (hEnt : RelEntailsOn B p Finset.univ γ r₀) :
    ∃ j : Fin k, RelEntails B ({p j} : Finset (PartialImpl α)) γ r₀ := by
  rw [relEntailsOn_iff_of_ante_subset_closure_empty hγ₀ hγ₁ hbot] at hEnt
  rcases hEnt with hsub | ⟨j, _, hante, hsupp⟩
  · exact ⟨⟨0, hk⟩, (relEntails_singleton_iff hγ₀ hγ₁).mpr (Or.inl hsub)⟩
  · exact ⟨j, (relEntails_singleton_iff hγ₀ hγ₁).mpr (Or.inr ⟨hante, hsupp⟩)⟩

/-- **Proposition 4.2 (`prop:emptyantec`, `Finset` form)**: for nonempty `Γ`, `γ ∈ (0, 1)`, and
`r₀.ante ⊆ closure B ∅`, relative entailment from `Γ` reduces to a single premise `r ∈ Γ`. -/
theorem relEntails_of_ante_subset_closure_empty [DecidableEq α]
    {B Γ : Finset (PartialImpl α)} (hΓ : Γ.Nonempty) {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hbot : r₀.ante ⊆ closure B ∅)
    (hEnt : RelEntails B Γ γ r₀) :
    ∃ r ∈ Γ, RelEntails B ({r} : Finset (PartialImpl α)) γ r₀ := by
  rw [relEntails_eq_relEntailsOn,
    relEntailsOn_iff_of_ante_subset_closure_empty hγ₀ hγ₁ hbot] at hEnt
  rcases hEnt with hsub | ⟨r, hrΓ, hante, hsupp⟩
  · obtain ⟨r₀', hr₀'⟩ := hΓ
    exact ⟨r₀', hr₀', (relEntails_singleton_iff hγ₀ hγ₁).mpr (Or.inl hsub)⟩
  · exact ⟨r, hrΓ, (relEntails_singleton_iff hγ₀ hγ₁).mpr (Or.inr ⟨hante, hsupp⟩)⟩

private lemma relEntailsOn_tfae_of_lt_inv_card_aux [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι} (hK : K.Nonempty)
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlt : γ < 1 / (K.card : ℝ)) :
    List.TFAE
      [RelEntailsOn B p K γ r₀,
        ∃ i ∈ K, RelEntails B ({p i} : Finset (PartialImpl α)) γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ i ∈ K, (p i).ante ⊆ closure B r₀.ante ∧
            r₀.ante ∪ r₀.cons ⊆ closure B ((p i).ante ∪ (p i).cons)] := by
  tfae_have 2 ↔ 3 := by
    simp only [relEntails_singleton_iff hγ₀ hγ₁]
    constructor
    · rintro ⟨i, hi, hsub | hinc⟩
      · exact Or.inl hsub
      · exact Or.inr ⟨i, hi, hinc⟩
    · rintro (hsub | ⟨i, hi, hinc⟩)
      · obtain ⟨i₀, hi₀⟩ := hK
        exact ⟨i₀, hi₀, Or.inl hsub⟩
      · exact ⟨i, hi, Or.inr hinc⟩
  tfae_have 2 → 1 := by
    rintro ⟨i, hi, hEnt⟩
    rw [← Finset.image_singleton, relEntailsOn_image_iff] at hEnt
    exact relEntailsOn_mono (Finset.singleton_subset_iff.mpr hi) hEnt
  tfae_have 1 → 2 := by
    classical
    intro hEnt
    obtain ⟨L, hLK, hprop⟩ := exists_minimal_relEntailsOn hEnt
    by_cases hL0 : L.card = 0
    · have hLe : L = ∅ := Finset.card_eq_zero.mp hL0
      subst hLe
      have hsub : r₀.cons ⊆ closure B r₀.ante :=
        (relEntailsOn_empty_iff B p hγ₀ hγ₁.le).mp hprop.1
      obtain ⟨i₀, hi₀⟩ := hK
      exact ⟨i₀, hi₀, relEntailsOn_of_cons_subset_closure B id {p i₀} hγ₁.le hsub⟩
    · by_cases hL1 : L.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hL1
        have hiK : i ∈ K := hLK (Finset.mem_singleton_self i)
        have hEnti : RelEntails B ({p i} : Finset (PartialImpl α)) γ r₀ := by
          rw [← Finset.image_singleton, relEntailsOn_image_iff]
          exact hprop.1
        exact ⟨i, hiK, hEnti⟩
      · have hL2 : 2 ≤ L.card := by omega
        have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨lam, hsol⟩ :=
          (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
        obtain ⟨_, _, _, hante, _, hsum1, _⟩ :=
          relProperEntailsOn_chaos hγ₀ hγ₁ hLne hprop hsol
        have hnsupp : ∀ i ∈ L, ¬ r₀.support ⊆ closure B (p i).support := by
          intro i hi hsub
          have hEnti : RelEntailsOn B p {i} γ r₀ := by
            rw [relEntailsOn_singleton_iff hγ₀ hγ₁]
            refine Or.inr ⟨hante i hi, ?_⟩
            simpa only [PartialImpl.support_def] using hsub
          have hss : {i} ⊂ L := by
            rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hi)]
            have hne : L ≠ {i} := fun heq ↦ by
              rw [heq, Finset.card_singleton] at hL2
              omega
            obtain ⟨j, hjL, hji⟩ : ∃ j ∈ L, j ≠ i := by
              by_contra hall
              push Not at hall
              apply hne
              ext j
              simp only [Finset.mem_singleton]
              exact ⟨hall j, fun heq ↦ heq ▸ hi⟩
            exact ⟨j, hjL, Finset.notMem_singleton.mpr hji⟩
          exact hprop.2 {i} hss hEnti
        have hlam_le : ∀ i ∈ L, lam i ≤ γ := by
          intro i hi
          let Z : Finset α := closure B (p i).support
          have hZ : closure B Z = Z := closure_idem B _
          have hw₀ : relWeight B Z γ r₀ ≤ 0 := by
            rw [← not_lt, relWeight_pos_iff hγ₀.le hγ₁, PartialImpl.witnesses_def,
              ← PartialImpl.support_def]
            exact fun h ↦ hnsupp i hi h.2
          have hi_wit : i ∈ witnessingPremises p L Z := by
            refine Finset.mem_filter.mpr ⟨hi, ?_⟩
            rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
            exact subset_closure B _
          have hlb := le_sum_relWeight_of_mem_witnessing (γ := γ) hZ hsol.1 hi_wit
          have hU_le : ∑ j ∈ coveringPremises p L Z, lam j ≤ 1 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j hj _ ↦ hsol.nonneg hj).trans_eq hsum1
          have hmul_le : γ * ∑ j ∈ coveringPremises p L Z, lam j ≤ γ := by
            nlinarith
          linarith [hsol.le_relWeight Z]
        have h1_le : (1 : ℝ) ≤ (L.card : ℝ) * γ := by
          calc
            (1 : ℝ) = ∑ i ∈ L, lam i := hsum1.symm
            _ ≤ ∑ _i ∈ L, γ := Finset.sum_le_sum hlam_le
            _ = (L.card : ℝ) * γ := by simp [Finset.sum_const, nsmul_eq_mul]
        have hK_le : (L.card : ℝ) * γ ≤ (K.card : ℝ) * γ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hLK)) hγ₀.le
        have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
        have hge : 1 / (K.card : ℝ) ≤ γ := (div_le_iff₀ hKpos).mpr (by linarith)
        exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)
  tfae_finish

/-- **Theorem 4.3 (`th:lowgamma`, `Fin k` form)**: for `k ≥ 1`, `γ ∈ (0, 1)` with `γ < 1 / k`,
and arbitrary background `B`, relative entailment from `k` premises reduces to a single premise
and equivalently to the single-premise closure-inclusion condition. -/
theorem relEntailsOn_tfae_of_lt_inv_card [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlt : γ < 1 / (k : ℝ)) :
    List.TFAE
      [RelEntailsOn B p Finset.univ γ r₀,
        ∃ i : Fin k, RelEntails B ({p i} : Finset (PartialImpl α)) γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ i : Fin k, (p i).ante ⊆ closure B r₀.ante ∧
            r₀.ante ∪ r₀.cons ⊆ closure B ((p i).ante ∪ (p i).cons)] := by
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hlt' : γ < 1 / ((Finset.univ : Finset (Fin k)).card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hlt
  simpa only [Finset.mem_univ, true_and] using
    relEntailsOn_tfae_of_lt_inv_card_aux (B := B) huniv hγ₀ hγ₁ hlt'

/-- Equivalence (1) ↔ (2) of Theorem 4.3 (`th:lowgamma`). -/
theorem relEntailsOn_iff_exists_singleton_of_lt_inv_card [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlt : γ < 1 / (k : ℝ)) :
    RelEntailsOn B p Finset.univ γ r₀ ↔
      ∃ i : Fin k, RelEntails B ({p i} : Finset (PartialImpl α)) γ r₀ :=
  (relEntailsOn_tfae_of_lt_inv_card hk hγ₀ hγ₁ hlt).out 1 2

/-- **Theorem 4.3 (`th:lowgamma`, `Finset` form)**: unindexed version for nonempty `Γ`. -/
theorem relEntails_tfae_of_lt_inv_card [DecidableEq α] {B Γ : Finset (PartialImpl α)}
    (hΓ : Γ.Nonempty) {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlt : γ < 1 / (Γ.card : ℝ)) :
    List.TFAE
      [RelEntails B Γ γ r₀,
        ∃ r ∈ Γ, RelEntails B ({r} : Finset (PartialImpl α)) γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ r ∈ Γ, r.ante ⊆ closure B r₀.ante ∧
            r₀.ante ∪ r₀.cons ⊆ closure B (r.ante ∪ r.cons)] := by
  exact relEntailsOn_tfae_of_lt_inv_card_aux (B := B) (p := id) hΓ hγ₀ hγ₁ hlt

/-- Stand-alone (`B = ∅`) specialization of Theorem 4.3 (`Fin k`). -/
theorem entailsOn_tfae_of_lt_inv_card [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlt : γ < 1 / (k : ℝ)) :
    List.TFAE
      [EntailsOn p Finset.univ γ r₀,
        ∃ i : Fin k, Entails ({p i} : Finset (PartialImpl α)) γ r₀,
        r₀.cons ⊆ r₀.ante ∨
          ∃ i : Fin k, (p i).ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ (p i).ante ∪ (p i).cons] := by
  simpa only [entailsOn_eq_relEntailsOn, entails_eq_relEntails, closure_empty_background] using
    relEntailsOn_tfae_of_lt_inv_card (B := ∅) (p := p) (r₀ := r₀) hk hγ₀ hγ₁ hlt

end LowThreshold

/-! ### Enforcing Homogeneity (Definition 5.1, Lemmas 5.2, 5.4, 5.5, 5.6) -/

section Homogeneity

variable {α : Type*}

/-- **Definition 5.1**: an indexed family `(p i : i ∈ L)` enforces homogeneous implicational
satisfaction for `B` if every `B`-closed transaction `Z` classically satisfying all `p i` (`i ∈ L`)
either covers none of them or witnesses all of them. -/
@[expose]
def RelEnforcesHomogeneityOn [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) : Prop :=
  ∀ Z : Finset α, closure B Z = Z → (∀ i ∈ L, (p i).ClassicalSatisfies Z) →
    (∀ i ∈ L, ¬ (p i).Covers Z) ∨ (∀ i ∈ L, (p i).Witnesses Z)

/-- Definitional unfolding of `RelEnforcesHomogeneityOn`. -/
theorem relEnforcesHomogeneityOn_def [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) :
    RelEnforcesHomogeneityOn B p L =
      (∀ Z : Finset α, closure B Z = Z → (∀ i ∈ L, (p i).ClassicalSatisfies Z) →
        (∀ i ∈ L, ¬ (p i).Covers Z) ∨ (∀ i ∈ L, (p i).Witnesses Z)) := rfl

/-- Logical equivalence for `RelEnforcesHomogeneityOn`. -/
theorem relEnforcesHomogeneityOn_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} :
    RelEnforcesHomogeneityOn B p L ↔
      ∀ Z : Finset α, closure B Z = Z → (∀ i ∈ L, (p i).ClassicalSatisfies Z) →
        (∀ i ∈ L, ¬ (p i).Covers Z) ∨ (∀ i ∈ L, (p i).Witnesses Z) := Iff.rfl

/-- Unindexed form of Definition 5.1: a finite set `Γ` enforces homogeneity for `B`. -/
@[expose]
def RelEnforcesHomogeneity [DecidableEq α] (B Γ : Finset (PartialImpl α)) : Prop :=
  RelEnforcesHomogeneityOn B id Γ

/-- Definitional unfolding of `RelEnforcesHomogeneity`. -/
theorem relEnforcesHomogeneity_def [DecidableEq α] (B Γ : Finset (PartialImpl α)) :
    RelEnforcesHomogeneity B Γ = RelEnforcesHomogeneityOn B id Γ := rfl

/-- Logical equivalence for `RelEnforcesHomogeneity`. -/
theorem relEnforcesHomogeneity_iff [DecidableEq α] {B Γ : Finset (PartialImpl α)} :
    RelEnforcesHomogeneity B Γ ↔
      ∀ Z : Finset α, closure B Z = Z → (∀ r ∈ Γ, r.ClassicalSatisfies Z) →
        (∀ r ∈ Γ, ¬ r.Covers Z) ∨ (∀ r ∈ Γ, r.Witnesses Z) := by
  simp only [RelEnforcesHomogeneity, relEnforcesHomogeneityOn_iff, id_eq]

/-- Stand-alone (`B = ∅`) indexed homogeneity. -/
@[expose]
def EnforcesHomogeneityOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) : Prop :=
  RelEnforcesHomogeneityOn ∅ p L

/-- Stand-alone (`B = ∅`) unindexed homogeneity. -/
@[expose]
def EnforcesHomogeneity [DecidableEq α] (Γ : Finset (PartialImpl α)) : Prop :=
  RelEnforcesHomogeneity ∅ Γ

/-- Logical equivalence for stand-alone `EnforcesHomogeneityOn`. -/
theorem enforcesHomogeneityOn_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {L : Finset ι} :
    EnforcesHomogeneityOn p L ↔
      ∀ Z : Finset α, (∀ i ∈ L, (p i).ClassicalSatisfies Z) →
        (∀ i ∈ L, ¬ (p i).Covers Z) ∨ (∀ i ∈ L, (p i).Witnesses Z) := by
  simp only [EnforcesHomogeneityOn, relEnforcesHomogeneityOn_iff, closure_empty_background,
    forall_true_left]

/-- Enforcing homogeneity on `L.image p` coincides with `RelEnforcesHomogeneityOn B p L`. -/
theorem relEnforcesHomogeneityOn_image_iff [DecidableEq α] {ι : Type*}
    (B : Finset (PartialImpl α)) (p : ι → PartialImpl α) (L : Finset ι) :
    RelEnforcesHomogeneity B (L.image p) ↔ RelEnforcesHomogeneityOn B p L := by
  simp only [relEnforcesHomogeneity_iff, relEnforcesHomogeneityOn_iff, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Any indexed family of size at most one enforces homogeneity for every `B`. -/
theorem relEnforcesHomogeneityOn_of_card_le_one [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} (hcard : L.card ≤ 1) :
    RelEnforcesHomogeneityOn B p L := by
  rw [relEnforcesHomogeneityOn_iff]
  intro Z _ hZ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    exact Or.inl fun _ h ↦ (Finset.notMem_empty _ h).elim
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rcases PartialImpl.classicalSatisfies_iff_not_covers_or_witnesses.mp
        (hZ i (Finset.mem_singleton_self i)) with hncov | hwit
    · exact Or.inl fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hncov
    · exact Or.inr fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hwit

/-- **Lemma 5.2 (`lem:nicetynew`, indexed form)**: every nonempty proper relative entailment at
threshold `γ ∈ (0, 1)` enforces homogeneity for `B`. -/
theorem relEnforcesHomogeneityOn_of_relProperEntailsOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hL : L.Nonempty) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hprop : RelProperEntailsOn B p L γ r₀) :
    RelEnforcesHomogeneityOn B p L := by
  rw [relEnforcesHomogeneityOn_iff]
  intro Z hZ hsat
  by_cases hnone : ∀ j ∈ L, ¬ (p j).Covers Z
  · exact Or.inl hnone
  · push Not at hnone
    obtain ⟨j, hjL, hjcov⟩ := hnone
    have hjwit : (p j).Witnesses Z :=
      PartialImpl.witnesses_iff_covers_and_not_violates.mpr
        ⟨hjcov, PartialImpl.classicalSatisfies_iff_not_violates.mp (hsat j hjL)⟩
    obtain ⟨lam, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
    have hw_nn : ∀ i ∈ L, 0 ≤ lam i * relWeight B Z γ (p i) := fun i hi ↦
      mul_nonneg (hsol.nonneg hi) ((relWeight_nonneg_iff hZ hγ₀ hγ₁.le).mpr (hsat i hi))
    have hlam_pos : 0 < lam j := hprop.dualWeight_pos hsol hjL
    have hterm_pos : 0 < lam j * relWeight B Z γ (p j) := by
      rw [relWeight_of_witnesses hZ hjwit]
      exact mul_pos hlam_pos (sub_pos.mpr hγ₁)
    have hle_sum : lam j * relWeight B Z γ (p j) ≤ ∑ i ∈ L, lam i * relWeight B Z γ (p i) :=
      Finset.single_le_sum hw_nn hjL
    have hw₀_pos : 0 < relWeight B Z γ r₀ :=
      lt_of_lt_of_le (lt_of_lt_of_le hterm_pos hle_sum) (hsol.le_relWeight Z)
    have hr₀_wit : r₀.Witnesses Z := ((relWeight_pos_iff hγ₀.le hγ₁).mp hw₀_pos).2
    have hr₀_ante : r₀.ante ⊆ Z := (PartialImpl.witnesses_iff.mp hr₀_wit).1
    have hcl_r₀ : closure B r₀.ante ⊆ Z := (closure_mono hr₀_ante).trans_eq hZ
    refine Or.inr fun i hi ↦ ?_
    have hi_cov : (p i).Covers Z := PartialImpl.covers_iff.mpr
      ((hprop.premise_ante_subset_closure hγ₁ hL hi).trans hcl_r₀)
    exact PartialImpl.witnesses_iff_covers_and_not_violates.mpr
      ⟨hi_cov, PartialImpl.classicalSatisfies_iff_not_violates.mp (hsat i hi)⟩

/-- **Lemma 5.2 (`lem:nicetynew`, `Finset` form)**: unindexed version. -/
theorem relEnforcesHomogeneity_of_relProperEntails [DecidableEq α]
    {B Γ : Finset (PartialImpl α)} {γ : ℝ} {r₀ : PartialImpl α} (hΓ : Γ.Nonempty)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hprop : RelProperEntails B Γ γ r₀) :
    RelEnforcesHomogeneity B Γ :=
  relEnforcesHomogeneityOn_of_relProperEntailsOn hΓ hγ₀ hγ₁ hprop

/-- **Lemma 5.4 (indexed `Fin 2` form)**: a pair `![r₁, r₂]` enforces homogeneity for `B` iff
`r₁.ante ⊆ closure B (r₂.ante ∪ r₂.cons)` and `r₂.ante ⊆ closure B (r₁.ante ∪ r₁.cons)`. -/
theorem relEnforcesHomogeneityOn_pair_iff [DecidableEq α] {B : Finset (PartialImpl α)}
    {r₁ r₂ : PartialImpl α} :
    RelEnforcesHomogeneityOn B ![r₁, r₂] Finset.univ ↔
      r₁.ante ⊆ closure B (r₂.ante ∪ r₂.cons) ∧ r₂.ante ⊆ closure B (r₁.ante ∪ r₁.cons) := by
  rw [relEnforcesHomogeneityOn_iff]
  constructor
  · intro h
    constructor
    · let Z : Finset α := closure B (r₂.ante ∪ r₂.cons)
      have hZcl : closure B Z = Z := closure_idem B _
      by_cases h1 : r₁.ante ⊆ Z
      · exact h1
      · have hZ : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
            (![r₁, r₂] i).ClassicalSatisfies Z := fun i _ ↦ by
          fin_cases i
          · exact fun hcov ↦ absurd hcov h1
          · exact fun _ ↦ Finset.subset_union_right.trans (subset_closure B _)
        rcases h Z hZcl hZ with hnone | hall
        · exfalso
          exact hnone 1 (Finset.mem_univ 1)
            (PartialImpl.covers_iff.mpr (Finset.subset_union_left.trans (subset_closure B _)))
        · exact (PartialImpl.witnesses_iff.mp (hall 0 (Finset.mem_univ 0))).1
    · let Z : Finset α := closure B (r₁.ante ∪ r₁.cons)
      have hZcl : closure B Z = Z := closure_idem B _
      by_cases h2 : r₂.ante ⊆ Z
      · exact h2
      · have hZ : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
            (![r₁, r₂] i).ClassicalSatisfies Z := fun i _ ↦ by
          fin_cases i
          · exact fun _ ↦ Finset.subset_union_right.trans (subset_closure B _)
          · exact fun hcov ↦ absurd hcov h2
        rcases h Z hZcl hZ with hnone | hall
        · exfalso
          exact hnone 0 (Finset.mem_univ 0)
            (PartialImpl.covers_iff.mpr (Finset.subset_union_left.trans (subset_closure B _)))
        · exact (PartialImpl.witnesses_iff.mp (hall 1 (Finset.mem_univ 1))).1
  · rintro ⟨h12, h21⟩ Z hZcl hZ
    have hsat1 : r₁.ClassicalSatisfies Z := hZ 0 (Finset.mem_univ 0)
    have hsat2 : r₂.ClassicalSatisfies Z := hZ 1 (Finset.mem_univ 1)
    by_cases hc1 : r₁.ante ⊆ Z
    · have hw1 : r₁.ante ∪ r₁.cons ⊆ Z :=
        Finset.union_subset hc1 (PartialImpl.classicalSatisfies_iff.mp hsat1 hc1)
      have hc2 : r₂.ante ⊆ Z := h21.trans ((closure_mono hw1).trans_eq hZcl)
      have hw2 : r₂.ante ∪ r₂.cons ⊆ Z :=
        Finset.union_subset hc2 (PartialImpl.classicalSatisfies_iff.mp hsat2 hc2)
      refine Or.inr fun i _ ↦ ?_
      fin_cases i
      · rw [PartialImpl.witnesses_def]; exact hw1
      · rw [PartialImpl.witnesses_def]; exact hw2
    · have hnc2 : ¬ r₂.ante ⊆ Z := by
        intro hc2
        have hw2 : r₂.ante ∪ r₂.cons ⊆ Z :=
          Finset.union_subset hc2 (PartialImpl.classicalSatisfies_iff.mp hsat2 hc2)
        exact hc1 (h12.trans ((closure_mono hw2).trans_eq hZcl))
      refine Or.inl fun i _ ↦ ?_
      fin_cases i
      · exact PartialImpl.covers_iff.not.mpr hc1
      · exact PartialImpl.covers_iff.not.mpr hnc2

private lemma image_pair_eq [DecidableEq α] (r₁ r₂ : PartialImpl α) :
    Finset.univ.image ![r₁, r₂] = ({r₁, r₂} : Finset (PartialImpl α)) := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  tauto

/-- **Lemma 5.4 (`Finset` form)**: `{r₁, r₂}` enforces homogeneity for `B` iff
`r₁.ante ⊆ closure B (r₂.ante ∪ r₂.cons)` and `r₂.ante ⊆ closure B (r₁.ante ∪ r₁.cons)`. -/
theorem relEnforcesHomogeneity_pair_iff [DecidableEq α] {B : Finset (PartialImpl α)}
    {r₁ r₂ : PartialImpl α} :
    RelEnforcesHomogeneity B ({r₁, r₂} : Finset (PartialImpl α)) ↔
      r₁.ante ⊆ closure B (r₂.ante ∪ r₂.cons) ∧ r₂.ante ⊆ closure B (r₁.ante ∪ r₁.cons) := by
  rw [← image_pair_eq, relEnforcesHomogeneityOn_image_iff, relEnforcesHomogeneityOn_pair_iff]

/-- **Lemma 5.5 (`lm:antecsnicenew`, indexed form)**: `(p, L)` enforces homogeneity for `B` iff
`B ∪ {p j : j ∈ L}` classically entails `(p i).ante ⇒ ⋃ j ∈ L, (p j).support` for every
`i ∈ L`. -/
theorem relEnforcesHomogeneityOn_iff_classicalEntails [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} :
    RelEnforcesHomogeneityOn B p L ↔
      ∀ i ∈ L, ClassicalEntails (B ∪ L.image p)
        ⟨(p i).ante, L.biUnion (fun j ↦ (p j).support)⟩ := by
  let U : Finset α := L.biUnion (fun j ↦ (p j).support)
  rw [relEnforcesHomogeneityOn_iff]
  constructor
  · intro hnice i hi
    rw [classicalEntails_iff]
    intro Z hZ
    have hZcl : closure B Z = Z :=
      closure_eq_self_iff.mpr fun b hb ↦ hZ b (Finset.mem_union_left _ hb)
    have hZsat : ∀ j ∈ L, (p j).ClassicalSatisfies Z := fun j hj ↦
      hZ (p j) (Finset.mem_union_right _ (Finset.mem_image_of_mem p hj))
    rw [PartialImpl.classicalSatisfies_iff]
    intro hante
    rcases hnice Z hZcl hZsat with hncov | hwit
    · exact absurd (PartialImpl.covers_iff.mpr hante) (hncov i hi)
    · refine Finset.biUnion_subset.mpr fun j hj ↦ ?_
      rw [PartialImpl.support_def, ← PartialImpl.witnesses_def]
      exact hwit j hj
  · intro hce Z hZcl hZsat
    have hZall : ∀ r ∈ B ∪ L.image p, r.ClassicalSatisfies Z := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with hrB | hrImg
      · exact closure_eq_self_iff.mp hZcl r hrB
      · obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hrImg
        exact hZsat j hjL
    by_cases hU : U ⊆ Z
    · refine Or.inr fun i hi ↦ ?_
      rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
      exact (Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) hi).trans hU
    · refine Or.inl fun i hi hcov ↦ hU ?_
      have hsat := classicalEntails_iff.mp (hce i hi) Z hZall
      exact PartialImpl.classicalSatisfies_iff.mp hsat (PartialImpl.covers_iff.mp hcov)

/-- **Lemma 5.5 (`lm:antecsnicenew`, `Finset` form)**: unindexed version. -/
theorem relEnforcesHomogeneity_iff_classicalEntails [DecidableEq α]
    {B Γ : Finset (PartialImpl α)} :
    RelEnforcesHomogeneity B Γ ↔
      ∀ r ∈ Γ, ClassicalEntails (B ∪ Γ) ⟨r.ante, Γ.biUnion PartialImpl.support⟩ := by
  simpa only [RelEnforcesHomogeneity, Finset.image_id, id_eq] using
    relEnforcesHomogeneityOn_iff_classicalEntails (B := B) (p := id) (L := Γ)

/-- **Lemma 5.5 (Horn unsatisfiability form)**: `(p, L)` enforces homogeneity for `B` iff for
every `j ∈ L` and every attribute `a ∈ ⋃ i ∈ L, (p i).support`, no transaction satisfies `B` and
all `p i` classically while containing `(p j).ante` and omitting `a`. -/
theorem relEnforcesHomogeneityOn_iff_horn_unsat [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} :
    RelEnforcesHomogeneityOn B p L ↔
      ∀ j ∈ L, ∀ a ∈ L.biUnion (fun i ↦ (p i).support),
        ¬ ∃ Z : Finset α, (∀ b ∈ B, b.ClassicalSatisfies Z) ∧
          (∀ i ∈ L, (p i).ClassicalSatisfies Z) ∧ (p j).ante ⊆ Z ∧ a ∉ Z := by
  rw [relEnforcesHomogeneityOn_iff_classicalEntails]
  constructor
  · intro h j hj a ha ⟨Z, hZB, hZL, hante, haZ⟩
    have hZall : ∀ r ∈ B ∪ L.image p, r.ClassicalSatisfies Z := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with hrB | hrImg
      · exact hZB r hrB
      · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.mp hrImg
        exact hZL i hiL
    have hsat := PartialImpl.classicalSatisfies_iff.mp
      (classicalEntails_iff.mp (h j hj) Z hZall) hante
    exact haZ (hsat ha)
  · intro h j hj
    rw [classicalEntails_iff]
    intro Z hZall
    rw [PartialImpl.classicalSatisfies_iff]
    intro hante a ha
    by_contra haZ
    exact h j hj a ha ⟨Z, fun b hb ↦ hZall b (Finset.mem_union_left _ hb),
      fun i hi ↦ hZall (p i) (Finset.mem_union_right _ (Finset.mem_image_of_mem p hi)),
      hante, haZ⟩

/-- **Lemma 5.6 (indexed form)**: any indexed family whose antecedents share a common `B`-closure
`X` enforces homogeneity for `B`. -/
theorem relEnforcesHomogeneityOn_of_common_closure_ante [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {X : Finset α}
    (hante : ∀ i ∈ L, closure B (p i).ante = X) :
    RelEnforcesHomogeneityOn B p L := by
  rw [relEnforcesHomogeneityOn_iff]
  intro Z hZcl hZsat
  by_cases hnone : ∀ i ∈ L, ¬ (p i).Covers Z
  · exact Or.inl hnone
  · push Not at hnone
    obtain ⟨j, hjL, hjcov⟩ := hnone
    refine Or.inr fun i hi ↦ ?_
    have hi_sub : (p i).ante ⊆ Z := by
      calc
        (p i).ante ⊆ closure B (p i).ante := subset_closure B _
        _ = X := hante i hi
        _ = closure B (p j).ante := (hante j hjL).symm
        _ ⊆ closure B Z := closure_mono (PartialImpl.covers_iff.mp hjcov)
        _ = Z := hZcl
    exact PartialImpl.witnesses_iff.mpr
      ⟨hi_sub, PartialImpl.classicalSatisfies_iff.mp (hZsat i hi) hi_sub⟩

/-- **Lemma 5.6 (`Finset` form)**: any set of partial implications whose antecedents share a common
`B`-closure `X` enforces homogeneity for `B`. -/
theorem relEnforcesHomogeneity_of_common_closure_ante [DecidableEq α]
    {B Γ : Finset (PartialImpl α)} {X : Finset α}
    (hante : ∀ r ∈ Γ, closure B r.ante = X) :
    RelEnforcesHomogeneity B Γ :=
  relEnforcesHomogeneityOn_of_common_closure_ante hante

/-- The 3-premise homogeneity benchmark `{B → ACH, C → AD, D → AB}` on attributes
`{A, B, C, D, H}` (encoded as `0 = A, 1 = B, 2 = C, 3 = D, 4 = H`). -/
@[expose]
def threePremiseBench : Fin 3 → PartialImpl (Fin 5) :=
  ![⟨{1}, {0, 2, 4}⟩, ⟨{2}, {0, 3}⟩, ⟨{3}, {0, 1}⟩]

/-- `threePremiseBench` enforces homogeneity on all three premises (Section 5.3). -/
theorem threePremiseBench_enforcesHomogeneityOn :
    EnforcesHomogeneityOn threePremiseBench Finset.univ := by
  rw [enforcesHomogeneityOn_iff]
  intro Z hZ
  have h0 : (1 : Fin 5) ∈ Z → (0 : Fin 5) ∈ Z ∧ (2 : Fin 5) ∈ Z ∧ (4 : Fin 5) ∈ Z := by
    intro h1
    have h := PartialImpl.classicalSatisfies_iff.mp (hZ 0 (Finset.mem_univ 0))
      (Finset.singleton_subset_iff.mpr h1)
    exact ⟨h (by decide), h (by decide), h (by decide)⟩
  have h1 : (2 : Fin 5) ∈ Z → (0 : Fin 5) ∈ Z ∧ (3 : Fin 5) ∈ Z := by
    intro h2
    have h := PartialImpl.classicalSatisfies_iff.mp (hZ 1 (Finset.mem_univ 1))
      (Finset.singleton_subset_iff.mpr h2)
    exact ⟨h (by decide), h (by decide)⟩
  have h2 : (3 : Fin 5) ∈ Z → (0 : Fin 5) ∈ Z ∧ (1 : Fin 5) ∈ Z := by
    intro h3
    have h := PartialImpl.classicalSatisfies_iff.mp (hZ 2 (Finset.mem_univ 2))
      (Finset.singleton_subset_iff.mpr h3)
    exact ⟨h (by decide), h (by decide)⟩
  by_cases hm : (1 : Fin 5) ∈ Z ∨ (2 : Fin 5) ∈ Z ∨ (3 : Fin 5) ∈ Z
  · have h1Z : (1 : Fin 5) ∈ Z := by
      rcases hm with h | h | h
      · exact h
      · exact (h2 (h1 h).2).2
      · exact (h2 h).2
    have ⟨h0Z, h2Z, h4Z⟩ := h0 h1Z
    have h3Z := (h1 h2Z).2
    refine Or.inr fun i _ ↦ ?_
    rw [PartialImpl.witnesses_iff]
    fin_cases i <;>
      dsimp [threePremiseBench] <;>
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · exact ⟨h1Z, h0Z, h2Z, h4Z⟩
    · exact ⟨h2Z, h0Z, h3Z⟩
    · exact ⟨h3Z, h0Z, h1Z⟩
  · push Not at hm
    refine Or.inl fun i _ hcov ↦ ?_
    rw [PartialImpl.covers_iff] at hcov
    fin_cases i
    · exact hm.1 (hcov (by decide))
    · exact hm.2.1 (hcov (by decide))
    · exact hm.2.2 (hcov (by decide))

private lemma threePremiseBench_counterexample {Γ : Finset (Fin 3)} {i j : Fin 3}
    (hi : i ∈ Γ) (hj : j ∈ Γ) (Z : Finset (Fin 5))
    (hZ : ∀ k ∈ Γ, (threePremiseBench k).ClassicalSatisfies Z)
    (hcov : (threePremiseBench i).Covers Z) (hncov : ¬ (threePremiseBench j).Covers Z) :
    ¬ EnforcesHomogeneityOn threePremiseBench Γ := by
  intro hnice
  rw [enforcesHomogeneityOn_iff] at hnice
  rcases hnice Z hZ with hnone | hall
  · exact hnone i hi hcov
  · exact hncov (PartialImpl.covers_iff.mpr (PartialImpl.witnesses_iff.mp (hall j hj)).1)

/-- Every 2-element subset of `threePremiseBench` fails to enforce homogeneity. -/
theorem threePremiseBench_not_enforcesHomogeneityOn_of_card_eq_two {Γ : Finset (Fin 3)}
    (hcard : Γ.card = 2) :
    ¬ EnforcesHomogeneityOn threePremiseBench Γ := by
  have hmem : Γ = {0, 1} ∨ Γ = {0, 2} ∨ Γ = {1, 2} := by
    revert Γ hcard
    decide
  rcases hmem with rfl | rfl | rfl
  · refine threePremiseBench_counterexample (i := 1) (j := 0) (by decide) (by decide)
      {0, 2, 3} ?_ (by decide) (by decide)
    intro k hk; fin_cases k <;> simp at hk <;> decide
  · refine threePremiseBench_counterexample (i := 0) (j := 2) (by decide) (by decide)
      {0, 1, 2, 4} ?_ (by decide) (by decide)
    intro k hk; fin_cases k <;> simp at hk <;> decide
  · refine threePremiseBench_counterexample (i := 2) (j := 1) (by decide) (by decide)
      {0, 1, 3} ?_ (by decide) (by decide)
    intro k hk; fin_cases k <;> simp at hk <;> decide

end Homogeneity

/-! ### High-Threshold Characterization (Theorem 5.3) and Two-Premise Theorem (Theorem 3.2) -/

section HighThreshold

variable {α : Type*}

/-- Set-theoretic equivalence of condition (c) in Theorems 5.3 and 6.3:
`Y₀ ⊆ ⋂ i ∈ L, closure B (X₀ ∪ Yᵢ)` iff `∀ i ∈ L, Y₀ ⊆ closure B (X₀ ∪ Yᵢ)`. -/
theorem subset_iInter_closure_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {X₀ Y₀ : Finset α} :
    (Y₀ : Set α) ⊆ ⋂ i ∈ L, (closure B (X₀ ∪ (p i).cons) : Set α) ↔
      ∀ i ∈ L, Y₀ ⊆ closure B (X₀ ∪ (p i).cons) := by
  simp only [Set.subset_iInter_iff, Finset.coe_subset]

private lemma highThreshold_relEntailsOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} (hL : L.Nonempty)
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hge : ((L.card : ℝ) - 1) / (L.card : ℝ) ≤ γ)
    (hnice : RelEnforcesHomogeneityOn B p L)
    (hante_sub : L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante)
    (hsupp_sub : closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)))
    (hcons_sub : ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) :
    RelEntailsOn B p L γ r₀ := by
  classical
  let ℓ : ℝ := (L.card : ℝ)
  have hL_pos : 0 < L.card := hL.card_pos
  have hℓ_pos : 0 < ℓ := Nat.cast_pos.mpr hL_pos
  have hℓ_le_γ : (ℓ - 1) / ℓ - γ ≤ 0 := sub_nonpos.mpr hge
  refine IsRelDualWeightSol.relEntailsOn (lam := fun _ ↦ 1 / ℓ)
    ⟨fun _ _ ↦ by positivity, fun Z ↦ ?_⟩
  by_cases hZcl : closure B Z = Z
  · let X : Finset α := L.biUnion (fun i ↦ (p i).ante)
    by_cases hXZ : X ⊆ Z
    · have hU_eq : coveringPremises p L Z = L := by
        ext i
        simp only [mem_coveringPremises, and_iff_left_iff_imp]
        intro hi
        exact PartialImpl.covers_iff.mpr
          ((Finset.subset_biUnion_of_mem (fun j ↦ (p j).ante) hi).trans hXZ)
      have hsum_eq : ∑ i ∈ L, (1 / ℓ) * relWeight B Z γ (p i) =
          ((witnessingPremises p L Z).card : ℝ) / ℓ - γ := by
        rw [sum_relWeight_eq_witness_sub_mul_covers p L γ _ hZcl, hU_eq]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h1 : (L.card : ℝ) * (1 / ℓ) = 1 := mul_one_div_cancel hℓ_pos.ne'
        rw [h1, mul_one, mul_one_div]
      rw [hsum_eq]
      by_cases hW0 : witnessingPremises p L Z = ∅
      · rw [hW0, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub]
        exact neg_le_relWeight hγ₀.le
      · have hWne : (witnessingPremises p L Z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0
        by_cases hWL : witnessingPremises p L Z = L
        · have hWcard : ((witnessingPremises p L Z).card : ℝ) = ℓ := by rw [hWL]
          rw [hWcard, div_self hℓ_pos.ne']
          have hsuppZ : L.biUnion (fun i ↦ (p i).support) ⊆ Z := by
            refine Finset.biUnion_subset.mpr fun i hi ↦ ?_
            have hiW : i ∈ witnessingPremises p L Z := by rw [hWL]; exact hi
            rw [PartialImpl.support_def, ← PartialImpl.witnesses_def]
            exact (Finset.mem_filter.mp hiW).2
          have hr₀_ante : r₀.ante ⊆ Z :=
            (subset_closure B r₀.ante).trans
              (hsupp_sub.trans ((closure_mono hsuppZ).trans_eq hZcl))
          obtain ⟨i₀, hi₀⟩ := hL
          have hi₀W : i₀ ∈ witnessingPremises p L Z := by rw [hWL]; exact hi₀
          have hcons₀ : (p i₀).cons ⊆ Z :=
            (PartialImpl.witnesses_iff.mp (Finset.mem_filter.mp hi₀W).2).2
          have hr₀_cons : r₀.cons ⊆ Z :=
            (hcons_sub i₀ hi₀).trans
              ((closure_mono (Finset.union_subset hr₀_ante hcons₀)).trans_eq hZcl)
          have hwit_r₀ : r₀.Witnesses Z := PartialImpl.witnesses_iff.mpr ⟨hr₀_ante, hr₀_cons⟩
          rw [relWeight_of_witnesses hZcl hwit_r₀]
        · have hWlt : (witnessingPremises p L Z).card < L.card :=
            Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hWL⟩)
          have hWle : ((witnessingPremises p L Z).card : ℝ) ≤ ℓ - 1 := by
            have hle_cast : ((witnessingPremises p L Z).card : ℝ) ≤ ((L.card - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.le_sub_one_of_lt hWlt)
            rwa [Nat.cast_sub hL_pos, Nat.cast_one] at hle_cast
          have hbound : ((witnessingPremises p L Z).card : ℝ) / ℓ - γ ≤ 0 := by
            have hdiv : ((witnessingPremises p L Z).card : ℝ) / ℓ ≤ (ℓ - 1) / ℓ :=
              div_le_div_of_nonneg_right hWle hℓ_pos.le
            linarith
          obtain ⟨i₀, hi₀W⟩ := hWne
          have hi₀L : i₀ ∈ L := (Finset.mem_filter.mp hi₀W).1
          have hcons₀ : (p i₀).cons ⊆ Z :=
            (PartialImpl.witnesses_iff.mp (Finset.mem_filter.mp hi₀W).2).2
          have hsat₀ : r₀.ClassicalSatisfies Z := by
            rw [PartialImpl.classicalSatisfies_iff]
            intro hr₀_ante
            exact (hcons_sub i₀ hi₀L).trans
              ((closure_mono (Finset.union_subset hr₀_ante hcons₀)).trans_eq hZcl)
          exact hbound.trans ((relWeight_nonneg_iff hZcl hγ₀ hγ₁.le).mpr hsat₀)
    · have hncov₀ : ¬ r₀.Covers Z := fun hcov₀ ↦
        hXZ (hante_sub.trans
          ((closure_mono (PartialImpl.covers_iff.mp hcov₀)).trans_eq hZcl))
      rw [relWeight_of_not_covers hncov₀]
      by_cases hex_wit : ∃ i ∈ L, (p i).Witnesses Z
      · obtain ⟨i, hiL, hiwit⟩ := hex_wit
        have hex_v : ∃ h ∈ L, (p h).Violates Z := by
          by_contra hall_nv
          push Not at hall_nv
          have hsat_all : ∀ k ∈ L, (p k).ClassicalSatisfies Z := fun k hk ↦
            PartialImpl.classicalSatisfies_iff_not_violates.mpr (hall_nv k hk)
          rcases (relEnforcesHomogeneityOn_iff.mp hnice) Z hZcl hsat_all with hnone | hall
          · exact hnone i hiL (PartialImpl.witnesses_iff_covers_and_not_violates.mp hiwit).1
          · exact hXZ (Finset.biUnion_subset.mpr fun k hk ↦
              (PartialImpl.witnesses_iff.mp (hall k hk)).1)
        obtain ⟨h, hhL, hvio⟩ := hex_v
        have hhV : h ∈ violatingPremises p L Z := Finset.mem_filter.mpr ⟨hhL, hvio⟩
        have hle4 := sum_relWeight_le_of_mem_violating (B := B) (p := p) (L := L) (γ := γ)
          (lam := fun _ ↦ 1 / ℓ) hZcl (fun _ _ ↦ by positivity) hhV
        have hhU : h ∈ coveringPremises p L Z :=
          Finset.mem_filter.mpr ⟨hhL, (PartialImpl.violates_iff_covers_and_not_witnesses.mp hvio).1⟩
        have hU_pos : 1 ≤ (coveringPremises p L Z).card := Finset.card_pos.mpr ⟨h, hhU⟩
        have hU_le_L : (coveringPremises p L Z).card ≤ L.card := Finset.card_filter_le _ _
        have hcard_erase : ((coveringPremises p L Z).erase h).card =
            (coveringPremises p L Z).card - 1 := Finset.card_erase_of_mem hhU
        let u : ℝ := ((coveringPremises p L Z).card : ℝ)
        have hu_le : u ≤ ℓ := Nat.cast_le.mpr hU_le_L
        have hrhs : (∑ k ∈ (coveringPremises p L Z).erase h, (1 / ℓ)) -
            γ * (∑ _k ∈ coveringPremises p L Z, (1 / ℓ)) = (u * (1 - γ) - 1) / ℓ := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_erase]
          rw [Nat.cast_sub hU_pos, Nat.cast_one]
          change (u - 1) * (1 / ℓ) - γ * (u * (1 / ℓ)) = (u * (1 - γ) - 1) / ℓ
          ring
        rw [hrhs] at hle4
        have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
        have hnum_le : u * (1 - γ) - 1 ≤ ℓ * (1 - γ) - 1 := by nlinarith
        have hdiv_le : (u * (1 - γ) - 1) / ℓ ≤ (ℓ * (1 - γ) - 1) / ℓ :=
          div_le_div_of_nonneg_right hnum_le hℓ_pos.le
        have hident : (ℓ * (1 - γ) - 1) / ℓ = (ℓ - 1) / ℓ - γ := by
          rw [mul_sub, mul_one, sub_right_comm, sub_div, mul_div_cancel_left₀ γ hℓ_pos.ne']
        dsimp only
        linarith
      · push Not at hex_wit
        dsimp only
        refine Finset.sum_nonpos fun i hi ↦ ?_
        have hw_le : relWeight B Z γ (p i) ≤ 0 := by
          rw [← not_lt, relWeight_pos_iff hγ₀.le hγ₁]
          exact fun h ↦ hex_wit i hi h.2
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw_le
  · rw [relWeight_of_not_closed hZcl]
    dsimp only
    have hzero : ∑ i ∈ L, (1 / ℓ) * relWeight B Z γ (p i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [relWeight_of_not_closed hZcl, mul_zero]
    rw [hzero]

private lemma relEntailsOn_tfae_of_sub_one_div_le_aux [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι} (hK : K.Nonempty)
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hge : ((K.card : ℝ) - 1) / (K.card : ℝ) ≤ γ) :
    List.TFAE
      [RelEntailsOn B p K γ r₀,
        ∃ L ⊆ K, RelProperEntailsOn B p L γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ L ⊆ K, L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
            L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
            ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)] := by
  tfae_have 1 → 2 := fun hEnt ↦ exists_minimal_relEntailsOn hEnt
  tfae_have 2 → 3 := by
    rintro ⟨L, hLK, hprop⟩
    rcases L.eq_empty_or_nonempty with rfl | hL
    · exact Or.inl ((relProperEntailsOn_empty_iff B p hγ₀ hγ₁.le).mp hprop)
    · refine Or.inr ⟨L, hLK, hL,
        relEnforcesHomogeneityOn_of_relProperEntailsOn hL hγ₀ hγ₁ hprop, ?_, ?_, ?_⟩
      · exact Finset.biUnion_subset.mpr fun i hi ↦ hprop.premise_ante_subset_closure hγ₁ hL hi
      · rw [← subset_closure_iff_closure_subset]
        exact r₀.ante_subset_support.trans (hprop.support_subset_closure_biUnion hγ₁ hL)
      · exact fun i hi ↦ hprop.cons_subset_closure_ante_union_cons hγ₁ hL hi
  tfae_have 3 → 1 := by
    rintro (hsub | ⟨L, hLK, hL, hnice, hante_sub, hsupp_sub, hcons_sub⟩)
    · exact relEntailsOn_of_cons_subset_closure B p K hγ₁.le hsub
    · have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
      have hK_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
      have hℓ_le_K : (L.card : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hLK)
      have hgeL : ((L.card : ℝ) - 1) / (L.card : ℝ) ≤ γ := by
        have hsub_le : ((L.card : ℝ) - 1) / (L.card : ℝ) ≤ ((K.card : ℝ) - 1) / (K.card : ℝ) := by
          rw [div_le_div_iff₀ hL_pos hK_pos]
          nlinarith
        exact hsub_le.trans hge
      exact relEntailsOn_mono hLK
        (highThreshold_relEntailsOn hL hγ₀ hγ₁ hgeL hnice hante_sub hsupp_sub hcons_sub)
  tfae_finish

/-- **Theorem 5.3 (`th:mainHGnew`, `Fin k` form)**: for `k ≥ 1`, `γ ∈ (0, 1)` with
`γ ≥ (k - 1) / k`, and arbitrary background `B`, relative entailment is equivalent to proper
sub-entailment, and to `r₀.cons ⊆ closure B r₀.ante` or the existence of a nonempty `L` enforcing
homogeneity for `B` and satisfying conditions (b) and (c). -/
theorem relEntailsOn_tfae_of_sub_one_div_le [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hge : ((k : ℝ) - 1) / (k : ℝ) ≤ γ) :
    List.TFAE
      [RelEntailsOn B p Finset.univ γ r₀,
        ∃ L : Finset (Fin k), RelProperEntailsOn B p L γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ L : Finset (Fin k), L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
            L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
            ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)] := by
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hge' : (((Finset.univ : Finset (Fin k)).card : ℝ) - 1) /
      ((Finset.univ : Finset (Fin k)).card : ℝ) ≤ γ := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hge
  simpa only [Finset.subset_univ, true_and] using
    relEntailsOn_tfae_of_sub_one_div_le_aux (B := B) huniv hγ₀ hγ₁ hge'

/-- Equivalence (1) ↔ (3) of Theorem 5.3 (`th:mainHGnew`, `Fin k` form). -/
theorem relEntailsOn_iff_nice_of_sub_one_div_le [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hge : ((k : ℝ) - 1) / (k : ℝ) ≤ γ) :
    RelEntailsOn B p Finset.univ γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        ∃ L : Finset (Fin k), L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
          L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
          closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
          ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) :=
  (relEntailsOn_tfae_of_sub_one_div_le hk hγ₀ hγ₁ hge).out 1 3

/-- **Theorem 5.3 (`th:mainHGnew`, `Finset` form)**: unindexed version for nonempty `Γ`. -/
theorem relEntails_tfae_of_sub_one_div_le [DecidableEq α] {B Γ : Finset (PartialImpl α)}
    (hΓ : Γ.Nonempty) {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hge : ((Γ.card : ℝ) - 1) / (Γ.card : ℝ) ≤ γ) :
    List.TFAE
      [RelEntails B Γ γ r₀,
        ∃ Δ ⊆ Γ, RelProperEntails B Δ γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ Δ ⊆ Γ, Δ.Nonempty ∧ RelEnforcesHomogeneity B Δ ∧
            Δ.biUnion PartialImpl.ante ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (Δ.biUnion PartialImpl.support) ∧
            ∀ r ∈ Δ, r₀.cons ⊆ closure B (r₀.ante ∪ r.cons)] := by
  exact relEntailsOn_tfae_of_sub_one_div_le_aux (B := B) (p := id) hΓ hγ₀ hγ₁ hge

/-- **Theorem 3.2 (`th:case2`, `Fin 2`, `γ ≥ 1/2`)**: stand-alone (`B = ∅`) two-premise
characterization for `γ ∈ [1/2, 1)`. -/
theorem entailsOn_pair_iff_of_half_le [DecidableEq α] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hhalf : (1 : ℝ) / 2 ≤ γ) {r₀ r₁ r₂ : PartialImpl α} :
    EntailsOn ![r₁, r₂] Finset.univ γ r₀ ↔
      r₀.cons ⊆ r₀.ante ∨
        (r₁.ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ r₁.ante ∪ r₁.cons) ∨
        (r₂.ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ r₂.ante ∪ r₂.cons) ∨
        (r₁.ante ⊆ r₂.ante ∪ r₂.cons ∧ r₂.ante ⊆ r₁.ante ∪ r₁.cons ∧
          r₁.ante ⊆ r₀.ante ∧ r₂.ante ⊆ r₀.ante ∧
          r₀.ante ⊆ r₁.ante ∪ r₂.ante ∪ r₁.cons ∪ r₂.cons ∧
          r₀.cons ⊆ r₀.ante ∪ r₁.cons ∧ r₀.cons ⊆ r₀.ante ∪ r₂.cons) := by
  have hge : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ≤ γ := by norm_num; exact hhalf
  rw [entailsOn_eq_relEntailsOn, relEntailsOn_iff_nice_of_sub_one_div_le (by omega) hγ₀ hγ₁ hge]
  simp only [closure_empty_background]
  refine or_congr_right ?_
  constructor
  · rintro ⟨L, hLne, hnice, hante_sub, hsupp_sub, hcons_sub⟩
    have hcases : ∀ K : Finset (Fin 2), K.Nonempty → K = {0} ∨ K = {1} ∨ K = Finset.univ := by
      decide
    rcases hcases L hLne with rfl | rfl | rfl
    · rw [Finset.singleton_biUnion] at hante_sub hsupp_sub
      dsimp only [Matrix.cons_val_zero] at hante_sub hsupp_sub
      rw [PartialImpl.support_def] at hsupp_sub
      have hc0 : r₀.cons ⊆ r₀.ante ∪ r₁.cons := hcons_sub 0 (Finset.mem_singleton_self 0)
      exact Or.inl ⟨hante_sub,
        Finset.union_subset hsupp_sub (hc0.trans (Finset.union_subset hsupp_sub
          Finset.subset_union_right))⟩
    · rw [Finset.singleton_biUnion] at hante_sub hsupp_sub
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hante_sub hsupp_sub
      rw [PartialImpl.support_def] at hsupp_sub
      have hc1 : r₀.cons ⊆ r₀.ante ∪ r₂.cons := hcons_sub 1 (Finset.mem_singleton_self 1)
      exact Or.inr (Or.inl ⟨hante_sub,
        Finset.union_subset hsupp_sub (hc1.trans (Finset.union_subset hsupp_sub
          Finset.subset_union_right))⟩)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨h12, h21⟩ := relEnforcesHomogeneityOn_pair_iff.mp hnice
      simp only [closure_empty_background] at h12 h21
      have h10 : r₁.ante ⊆ r₀.ante :=
        (Finset.subset_biUnion_of_mem (fun i ↦ (![r₁, r₂] i).ante)
          (Finset.mem_univ 0)).trans hante_sub
      have h20 : r₂.ante ⊆ r₀.ante :=
        (Finset.subset_biUnion_of_mem (fun i ↦ (![r₁, r₂] i).ante)
          (Finset.mem_univ 1)).trans hante_sub
      have hsupp' : r₀.ante ⊆ r₁.ante ∪ r₂.ante ∪ r₁.cons ∪ r₂.cons := by
        intro x hx
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hsupp_sub hx)
        rw [PartialImpl.mem_support] at hxi
        fin_cases i
        · change x ∈ r₁.ante ∨ x ∈ r₁.cons at hxi; rcases hxi with h | h <;> simp [h]
        · change x ∈ r₂.ante ∨ x ∈ r₂.cons at hxi; rcases hxi with h | h <;> simp [h]
      exact ⟨h12, h21, h10, h20, hsupp',
        hcons_sub 0 (Finset.mem_univ 0), hcons_sub 1 (Finset.mem_univ 1)⟩
  · rintro (⟨h10, hsupp1⟩ | ⟨h20, hsupp2⟩ | ⟨h12, h21, h10, h20, hsupp', hc1, hc2⟩)
    · refine ⟨{0}, Finset.singleton_nonempty 0,
        relEnforcesHomogeneityOn_of_card_le_one (by simp), ?_, ?_, ?_⟩
      · simpa only [Finset.singleton_biUnion, Matrix.cons_val_zero] using h10
      · simp only [Finset.singleton_biUnion, Matrix.cons_val_zero, PartialImpl.support_def]
        exact Finset.subset_union_left.trans hsupp1
      · intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact (Finset.subset_union_right.trans hsupp1).trans
          (Finset.union_subset_union_left h10)
    · refine ⟨{1}, Finset.singleton_nonempty 1,
        relEnforcesHomogeneityOn_of_card_le_one (by simp), ?_, ?_, ?_⟩
      · simpa only [Finset.singleton_biUnion, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] using h20
      · simp only [Finset.singleton_biUnion, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          PartialImpl.support_def]
        exact Finset.subset_union_left.trans hsupp2
      · intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact (Finset.subset_union_right.trans hsupp2).trans
          (Finset.union_subset_union_left h20)
    · have hnice_pair :
          RelEnforcesHomogeneityOn (∅ : Finset (PartialImpl α)) ![r₁, r₂] Finset.univ := by
        rw [relEnforcesHomogeneityOn_pair_iff]
        exact ⟨h12, h21⟩
      refine ⟨Finset.univ, Finset.univ_nonempty, hnice_pair, ?_, ?_, ?_⟩
      · refine Finset.biUnion_subset.mpr fun i _ ↦ ?_
        fin_cases i <;> assumption
      · intro x hx
        refine Finset.mem_biUnion.mpr ?_
        have hmem := hsupp' hx
        simp only [Finset.mem_union] at hmem
        rcases hmem with ((h | h) | h) | h
        · exact ⟨0, Finset.mem_univ 0, (PartialImpl.ante_subset_support _) h⟩
        · exact ⟨1, Finset.mem_univ 1, (PartialImpl.ante_subset_support _) h⟩
        · exact ⟨0, Finset.mem_univ 0, (PartialImpl.cons_subset_support _) h⟩
        · exact ⟨1, Finset.mem_univ 1, (PartialImpl.cons_subset_support _) h⟩
      · intro i _
        fin_cases i
        · exact hc1
        · exact hc2

/-- **Theorem 3.2 (`th:case2`, `Finset`, `γ ≥ 1/2`)**: unindexed two-premise characterization. -/
theorem entails_pair_iff_of_half_le [DecidableEq α] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hhalf : (1 : ℝ) / 2 ≤ γ) {r₀ r₁ r₂ : PartialImpl α} :
    Entails ({r₁, r₂} : Finset (PartialImpl α)) γ r₀ ↔
      r₀.cons ⊆ r₀.ante ∨
        (r₁.ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ r₁.ante ∪ r₁.cons) ∨
        (r₂.ante ⊆ r₀.ante ∧ r₀.ante ∪ r₀.cons ⊆ r₂.ante ∪ r₂.cons) ∨
        (r₁.ante ⊆ r₂.ante ∪ r₂.cons ∧ r₂.ante ⊆ r₁.ante ∪ r₁.cons ∧
          r₁.ante ⊆ r₀.ante ∧ r₂.ante ⊆ r₀.ante ∧
          r₀.ante ⊆ r₁.ante ∪ r₂.ante ∪ r₁.cons ∪ r₂.cons ∧
          r₀.cons ⊆ r₀.ante ∪ r₁.cons ∧ r₀.cons ⊆ r₀.ante ∪ r₂.cons) := by
  rw [← image_pair_eq, entailsOn_image_iff, entailsOn_pair_iff_of_half_le hγ₀ hγ₁ hhalf]

/-- For `γ ∈ (0, 1/2)`, two-premise stand-alone entailment reduces to a single premise. -/
theorem entails_pair_iff_of_lt_half [DecidableEq α] {γ : ℝ} (hγ₀ : 0 < γ)
    (hlt : γ < (1 : ℝ) / 2) {r₀ r₁ r₂ : PartialImpl α} :
    Entails ({r₁, r₂} : Finset (PartialImpl α)) γ r₀ ↔
      Entails ({r₁} : Finset (PartialImpl α)) γ r₀ ∨
        Entails ({r₂} : Finset (PartialImpl α)) γ r₀ := by
  have hγ₁ : γ < 1 := by linarith
  have hlt' : γ < 1 / ((2 : ℕ) : ℝ) := by norm_num; exact hlt
  rw [← image_pair_eq, entailsOn_image_iff, entailsOn_eq_relEntailsOn,
    relEntailsOn_iff_exists_singleton_of_lt_inv_card (by omega) hγ₀ hγ₁ hlt']
  simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, entails_eq_relEntails]

/-- **Eq. (3.1)**: for distinct attributes `a`, `b`, `c`, `d` and `γ ∈ (0, 1)`,
`{a} → {b, c}, {a} → {b, d} ⊨_γ {a, c, d} → {b}` holds iff `1 / 2 ≤ γ`. -/
theorem exampleOfTwo_entails_iff [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Entails ({⟨{a}, {b, c}⟩, ⟨{a}, {b, d}⟩} : Finset (PartialImpl α)) γ ⟨{a, c, d}, {b}⟩ ↔
      (1 : ℝ) / 2 ≤ γ := by
  constructor
  · intro hEnt
    by_contra hnot
    push Not at hnot
    rw [entails_pair_iff_of_lt_half hγ.1 hnot, entails_singleton_iff hγ.1 hγ.2,
      entails_singleton_iff hγ.1 hγ.2] at hEnt
    rcases hEnt with (hsub | ⟨_, hsupp⟩) | (hsub | ⟨_, hsupp⟩)
    · have hb : b ∈ ({a, c, d} : Finset α) := hsub (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact hbc rfl
      · exact hbd rfl
    · have hd : d ∈ ({a} ∪ {b, c} : Finset α) := hsupp (by simp)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact had rfl
      · exact hbd rfl
      · exact hcd rfl
    · have hb : b ∈ ({a, c, d} : Finset α) := hsub (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact hbc rfl
      · exact hbd rfl
    · have hc : c ∈ ({a} ∪ {b, d} : Finset α) := hsupp (by simp)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact hac rfl
      · exact hbc rfl
      · exact hcd.symm rfl
  · intro hhalf
    rw [entails_pair_iff_of_half_le hγ.1 hγ.2 hhalf]
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
    · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp

/-- Concrete `Fin 4` instance of Eq. (3.1). -/
theorem exampleOfTwo_entails_iff_fin4 {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Entails ({⟨{0}, {1, 2}⟩, ⟨{0}, {1, 3}⟩} : Finset (PartialImpl (Fin 4))) γ ⟨{0, 2, 3}, {1}⟩ ↔
      (1 : ℝ) / 2 ≤ γ :=
  exampleOfTwo_entails_iff (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hγ

end HighThreshold

end Papers.arxiv_1501_04826
