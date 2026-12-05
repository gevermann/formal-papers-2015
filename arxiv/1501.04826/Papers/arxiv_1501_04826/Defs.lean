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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Partial Implications, Closures, Datasets, Relative Entailment, and Weights

Foundational definitions and API for classical and partial (probabilistic) implications `X → Y`,
background classical implication sets `B` and their finite-step closure operator `closure B`,
transactional datasets, cover counts, confidence satisfaction `D ⊨_γ X → Y`, relative entailment
`B, Σ ⊨_γ X₀ → Y₀` and stand-alone entailment (`B = ∅`), proper entailment, and `B`-closed
transaction weights `w_Z(X → Y)`, formalized from Section 2 and Sections 3.2–3.3 of Albert
Atserias, José L. Balcázar, and Marie Ely Piceno, *Relative Entailment Among Probabilistic
Implications* (`arXiv:1501.04826v5`, LMCS 15(1:10), 2019).

## Main declarations

- `PartialImpl`, `PartialImpl.support`, `PartialImpl.Covers`, `PartialImpl.Violates`,
  `PartialImpl.Witnesses`, `PartialImpl.ClassicalSatisfies`: partial implications over an
  arbitrary attribute type `α` and transaction-level predicates.
- `ClassicalEntailsOn`, `ClassicalEntails`, `DatasetSatisfiesClassical`, `closure`: classical
  entailment, dataset satisfaction of background implications `B`, and the computable closure
  operator `X ↦ cl_B(X)` satisfying extensivity, idempotency, monotonicity, and
  `ClassicalEntails B ⟨X, Y⟩ ↔ Y ⊆ closure B X`.
- `coverCount`, `ofCounts`, `dataSetEquivFun`: dataset cover counts, multiset construction from
  multiplicity maps, and the equivalence with multiplicity functions when `[Fintype α]`.
- `datasetSatisfiesClassical_tfae`: Proposition 2.1, the four-way equivalence between `D ⊨ B`,
  `B`-closedness of all transactions in `D`, closure-respecting covers, and `s_D(X) = s_D(cl_B(X))`.
- `PartialImpl.Satisfies`, `RelEntailsOn`, `RelEntails`, `RelProperEntailsOn`, `RelProperEntails`,
  `EntailsOn`, `Entails`, `ProperEntailsOn`, `ProperEntails`: confidence satisfaction at threshold
  `γ`, relative entailment (Eq. (2.2)), stand-alone entailment (Eq. (2.1)), and proper entailment.
- `relEntailsOn_iff_exists_relProperEntailsOn`, `relEntails_iff_exists_relProperEntails`:
  Proposition 2.2 characterizing relative entailment via proper sub-entailment.
- `weight`, `relWeight`: stand-alone and Definition 3.6 `B`-closed transaction weights `w_Z(r)`.

## Source correspondence

Anchored to `journal_revision_with_bib.tex` (`arXiv:1501.04826v5`):

- Section 2.1 (`prop:closuresdataset`): `PartialImpl.Covers`, `PartialImpl.Violates`,
  `PartialImpl.Witnesses`, `PartialImpl.ClassicalSatisfies`, `ClassicalEntails`,
  `DatasetSatisfiesClassical`, `closure`, `classicalEntails_iff_subset_closure`,
  `datasetSatisfiesClassical_tfae` (Proposition 2.1).
- Section 2.2 (`eqn:entailmentNoB`, `eqn:entailment`, `prop:properent`): `coverCount`,
  `dataSetEquivFun`, `PartialImpl.Satisfies`, `RelEntailsOn`, `RelEntails`, `RelProperEntailsOn`,
  `RelProperEntails`, `EntailsOn`, `Entails`, `ProperEntailsOn`, `ProperEntails`,
  `relEntailsOn_iff_exists_relProperEntailsOn` (Proposition 2.2).
- Sections 3.2–3.3 (Definition 3.6): `weight`, `relWeight`.
-/

public section

namespace Papers.arxiv_1501_04826

/-! ### Partial Implications and Support -/

/-- A partial (or classical) implication `ante → cons` consisting of finite antecedent and
consequent attribute sets over an attribute type `α`. -/
@[ext]
structure PartialImpl (α : Type*) where
  /-- The antecedent attribute set `X` of the implication `X → Y`. -/
  ante : Finset α
  /-- The consequent attribute set `Y` of the implication `X → Y`. -/
  cons : Finset α
  deriving DecidableEq

namespace PartialImpl

section Basic

variable {α : Type*}

/-- The combined attribute support `r.ante ∪ r.cons` of an implication `r`. -/
@[expose]
def support [DecidableEq α] (r : PartialImpl α) : Finset α :=
  r.ante ∪ r.cons

/-- Definitional unfolding of `PartialImpl.support`. -/
theorem support_def [DecidableEq α] (r : PartialImpl α) :
    r.support = r.ante ∪ r.cons := rfl

/-- Membership characterization of `PartialImpl.support`. -/
@[simp, grind =]
theorem mem_support [DecidableEq α] {r : PartialImpl α} {a : α} :
    a ∈ r.support ↔ a ∈ r.ante ∨ a ∈ r.cons :=
  Finset.mem_union

/-- The antecedent of `r` is a subset of `r.support`. -/
theorem ante_subset_support [DecidableEq α] (r : PartialImpl α) :
    r.ante ⊆ r.support :=
  Finset.subset_union_left

/-- The consequent of `r` is a subset of `r.support`. -/
theorem cons_subset_support [DecidableEq α] (r : PartialImpl α) :
    r.cons ⊆ r.support :=
  Finset.subset_union_right

/-! ### Transaction-Level Predicates -/

/-- A transaction `Z` covers `r` if `r.ante ⊆ Z`. -/
@[expose]
def Covers (r : PartialImpl α) (Z : Finset α) : Prop :=
  r.ante ⊆ Z

/-- Decidability of `PartialImpl.Covers`. -/
instance instDecidableCovers [DecidableEq α] (r : PartialImpl α) (Z : Finset α) :
    Decidable (r.Covers Z) :=
  inferInstanceAs (Decidable (r.ante ⊆ Z))

/-- Logical equivalence for `PartialImpl.Covers`. -/
@[simp, grind =]
theorem covers_iff {r : PartialImpl α} {Z : Finset α} :
    r.Covers Z ↔ r.ante ⊆ Z := Iff.rfl

/-- A transaction `Z` violates `r` if `r.ante ⊆ Z` and `¬ r.cons ⊆ Z`. -/
@[expose]
def Violates (r : PartialImpl α) (Z : Finset α) : Prop :=
  r.ante ⊆ Z ∧ ¬ r.cons ⊆ Z

/-- Decidability of `PartialImpl.Violates`. -/
instance instDecidableViolates [DecidableEq α] (r : PartialImpl α) (Z : Finset α) :
    Decidable (r.Violates Z) :=
  inferInstanceAs (Decidable (r.ante ⊆ Z ∧ ¬ r.cons ⊆ Z))

/-- Logical equivalence for `PartialImpl.Violates`. -/
theorem violates_iff {r : PartialImpl α} {Z : Finset α} :
    r.Violates Z ↔ r.ante ⊆ Z ∧ ¬ r.cons ⊆ Z := Iff.rfl

/-- A transaction `Z` witnesses `r` if `r.ante ∪ r.cons ⊆ Z`. -/
@[expose]
def Witnesses [DecidableEq α] (r : PartialImpl α) (Z : Finset α) : Prop :=
  r.ante ∪ r.cons ⊆ Z

/-- Decidability of `PartialImpl.Witnesses`. -/
instance instDecidableWitnesses [DecidableEq α] (r : PartialImpl α) (Z : Finset α) :
    Decidable (r.Witnesses Z) :=
  inferInstanceAs (Decidable (r.ante ∪ r.cons ⊆ Z))

/-- Definitional unfolding of `PartialImpl.Witnesses`. -/
theorem witnesses_def [DecidableEq α] (r : PartialImpl α) (Z : Finset α) :
    r.Witnesses Z = (r.ante ∪ r.cons ⊆ Z) := rfl

/-- Logical equivalence for `PartialImpl.Witnesses`. -/
theorem witnesses_iff [DecidableEq α] {r : PartialImpl α} {Z : Finset α} :
    r.Witnesses Z ↔ r.ante ⊆ Z ∧ r.cons ⊆ Z :=
  Finset.union_subset_iff

/-- A transaction `Z` classically satisfies `r` if `r.ante ⊆ Z → r.cons ⊆ Z`. -/
@[expose]
def ClassicalSatisfies (r : PartialImpl α) (Z : Finset α) : Prop :=
  r.ante ⊆ Z → r.cons ⊆ Z

/-- Decidability of `PartialImpl.ClassicalSatisfies`. -/
instance instDecidableClassicalSatisfies [DecidableEq α] (r : PartialImpl α) (Z : Finset α) :
    Decidable (r.ClassicalSatisfies Z) :=
  inferInstanceAs (Decidable (r.ante ⊆ Z → r.cons ⊆ Z))

/-- Logical equivalence for `PartialImpl.ClassicalSatisfies`. -/
theorem classicalSatisfies_iff {r : PartialImpl α} {Z : Finset α} :
    r.ClassicalSatisfies Z ↔ (r.ante ⊆ Z → r.cons ⊆ Z) := Iff.rfl

/-- `Z` violates `r` iff `Z` covers `r` and does not witness `r`. -/
theorem violates_iff_covers_and_not_witnesses [DecidableEq α]
    {r : PartialImpl α} {Z : Finset α} :
    r.Violates Z ↔ r.Covers Z ∧ ¬ r.Witnesses Z := by
  simp only [violates_iff, covers_iff, witnesses_iff, not_and]
  tauto

/-- `Z` witnesses `r` iff `Z` covers `r` and does not violate `r`. -/
theorem witnesses_iff_covers_and_not_violates [DecidableEq α]
    {r : PartialImpl α} {Z : Finset α} :
    r.Witnesses Z ↔ r.Covers Z ∧ ¬ r.Violates Z := by
  simp only [witnesses_iff, covers_iff, violates_iff, not_and, not_not]
  tauto

/-- `Z` classically satisfies `r` iff `Z` does not violate `r`. -/
theorem classicalSatisfies_iff_not_violates {r : PartialImpl α} {Z : Finset α} :
    r.ClassicalSatisfies Z ↔ ¬ r.Violates Z := by
  simp only [classicalSatisfies_iff, violates_iff, not_and, not_not]

/-- `Z` classically satisfies `r` iff `Z` either does not cover `r` or witnesses `r`. -/
theorem classicalSatisfies_iff_not_covers_or_witnesses [DecidableEq α]
    {r : PartialImpl α} {Z : Finset α} :
    r.ClassicalSatisfies Z ↔ ¬ r.Covers Z ∨ r.Witnesses Z := by
  simp only [classicalSatisfies_iff, covers_iff, witnesses_iff]
  tauto

/-- Restricting a transaction `Z` to a superset `U` of `r.ante` preserves covering. -/
theorem covers_inter_right [DecidableEq α] {r : PartialImpl α} {Z U : Finset α}
    (hU : r.ante ⊆ U) :
    r.Covers (Z ∩ U) ↔ r.Covers Z := by
  simp only [covers_iff, Finset.subset_inter_iff, hU, and_true]

/-- Restricting a transaction `Z` to a superset `U` of `r.support` preserves violation. -/
theorem violates_inter_right [DecidableEq α] {r : PartialImpl α} {Z U : Finset α}
    (hU : r.support ⊆ U) :
    r.Violates (Z ∩ U) ↔ r.Violates Z := by
  have ha : r.ante ⊆ U := r.ante_subset_support.trans hU
  have hc : r.cons ⊆ U := r.cons_subset_support.trans hU
  simp only [violates_iff, Finset.subset_inter_iff, ha, hc, and_true]

/-- Restricting a transaction `Z` to a superset `U` of `r.support` preserves witnessing. -/
theorem witnesses_inter_right [DecidableEq α] {r : PartialImpl α} {Z U : Finset α}
    (hU : r.support ⊆ U) :
    r.Witnesses (Z ∩ U) ↔ r.Witnesses Z := by
  have ha : r.ante ⊆ U := r.ante_subset_support.trans hU
  have hc : r.cons ⊆ U := r.cons_subset_support.trans hU
  simp only [witnesses_iff, Finset.subset_inter_iff, ha, hc, and_true]

/-- Restricting a transaction `Z` to a superset `U` of `r.support` preserves classical
satisfaction. -/
theorem classicalSatisfies_inter_right [DecidableEq α] {r : PartialImpl α} {Z U : Finset α}
    (hU : r.support ⊆ U) :
    r.ClassicalSatisfies (Z ∩ U) ↔ r.ClassicalSatisfies Z := by
  simp only [classicalSatisfies_iff_not_violates, violates_inter_right hU]

end Basic

end PartialImpl

/-! ### Classical Entailment and Closure Spaces -/

section ClassicalEntails

variable {α : Type*}

/-- Classical propositional entailment of `r₀` by an indexed family `(p i : i ∈ L)` of
implications. -/
@[expose]
def ClassicalEntailsOn {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (r₀ : PartialImpl α) : Prop :=
  ∀ Z : Finset α, (∀ i ∈ L, (p i).ClassicalSatisfies Z) → r₀.ClassicalSatisfies Z

/-- Logical equivalence for `ClassicalEntailsOn`. -/
theorem classicalEntailsOn_iff {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {r₀ : PartialImpl α} :
    ClassicalEntailsOn p L r₀ ↔
      ∀ Z : Finset α, (∀ i ∈ L, (p i).ClassicalSatisfies Z) → r₀.ClassicalSatisfies Z := Iff.rfl

/-- Classical propositional entailment of `r₀` by a finite set `Γ` of implications. -/
@[expose]
def ClassicalEntails (Γ : Finset (PartialImpl α)) (r₀ : PartialImpl α) : Prop :=
  ClassicalEntailsOn id Γ r₀

/-- Logical equivalence for `ClassicalEntails`. -/
theorem classicalEntails_iff {Γ : Finset (PartialImpl α)} {r₀ : PartialImpl α} :
    ClassicalEntails Γ r₀ ↔
      ∀ Z : Finset α, (∀ r ∈ Γ, r.ClassicalSatisfies Z) → r₀.ClassicalSatisfies Z := by
  simp only [ClassicalEntails, classicalEntailsOn_iff, id_eq]

/-- Classical entailment by `L.image p` coincides with `ClassicalEntailsOn p L`. -/
theorem classicalEntailsOn_image_iff [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (r₀ : PartialImpl α) :
    ClassicalEntails (L.image p) r₀ ↔ ClassicalEntailsOn p L r₀ := by
  simp only [classicalEntails_iff, classicalEntailsOn_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- A dataset `D` classically satisfies a set `B` of background implications (`D ⊨ B`) if every
transaction `Z ∈ D` classically satisfies every implication in `B`. -/
@[expose]
def DatasetSatisfiesClassical (B : Finset (PartialImpl α)) (D : Multiset (Finset α)) : Prop :=
  ∀ Z ∈ D, ∀ r ∈ B, r.ClassicalSatisfies Z

/-- Logical equivalence for `DatasetSatisfiesClassical`. -/
theorem datasetSatisfiesClassical_iff {B : Finset (PartialImpl α)} {D : Multiset (Finset α)} :
    DatasetSatisfiesClassical B D ↔ ∀ Z ∈ D, ∀ r ∈ B, r.ClassicalSatisfies Z := Iff.rfl

/-- Every dataset satisfies the empty background set `∅`. -/
theorem datasetSatisfiesClassical_empty (D : Multiset (Finset α)) :
    DatasetSatisfiesClassical (∅ : Finset (PartialImpl α)) D :=
  fun _ _ _ hr ↦ (Finset.notMem_empty _ hr).elim

/-- A singleton dataset `{Z}` satisfies `B` iff `Z` classically satisfies every `r ∈ B`. -/
theorem datasetSatisfiesClassical_singleton_iff {B : Finset (PartialImpl α)} {Z : Finset α} :
    DatasetSatisfiesClassical B ({Z} : Multiset (Finset α)) ↔
      ∀ r ∈ B, r.ClassicalSatisfies Z := by
  simp only [datasetSatisfiesClassical_iff, Multiset.mem_singleton, forall_eq]

/-- One forward-chaining closure step for a set `B` of classical implications applied to `X`. -/
@[expose]
def closureStep [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) : Finset α :=
  X ∪ (B.filter (fun r ↦ r.ante ⊆ X)).biUnion PartialImpl.cons

/-- The closure `cl_B(X)` of an attribute set `X` under a finite set `B` of classical
implications, computed by `B.card` forward-chaining steps. -/
@[expose]
def closure [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) : Finset α :=
  (closureStep B)^[B.card] X

private lemma subset_closureStep [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) :
    X ⊆ closureStep B X :=
  Finset.subset_union_left

private lemma subset_closureStep_iterate [DecidableEq α] (B : Finset (PartialImpl α))
    (X : Finset α) (k : ℕ) :
    X ⊆ (closureStep B)^[k] X := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_closureStep B _)

private lemma closureStep_eq_self_of_classicalSatisfies [DecidableEq α]
    {B : Finset (PartialImpl α)} {Z : Finset α}
    (hZ : ∀ r ∈ B, r.ClassicalSatisfies Z) :
    closureStep B Z = Z := by
  refine Finset.Subset.antisymm ?_ (subset_closureStep B Z)
  refine Finset.union_subset Finset.Subset.rfl (Finset.biUnion_subset.mpr fun r hr ↦ ?_)
  obtain ⟨hrB, hrA⟩ := Finset.mem_filter.mp hr
  exact PartialImpl.classicalSatisfies_iff.mp (hZ r hrB) hrA

private lemma closureStep_iterate_subset_of_classicalSatisfies [DecidableEq α]
    {B : Finset (PartialImpl α)} {X Z : Finset α} (hXZ : X ⊆ Z)
    (hZ : ∀ r ∈ B, r.ClassicalSatisfies Z) (k : ℕ) :
    (closureStep B)^[k] X ⊆ Z := by
  induction k with
  | zero => exact hXZ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine Finset.union_subset ih (Finset.biUnion_subset.mpr fun r hr ↦ ?_)
    obtain ⟨hrB, hrA⟩ := Finset.mem_filter.mp hr
    exact PartialImpl.classicalSatisfies_iff.mp (hZ r hrB) (hrA.trans ih)

private lemma card_fired_ge_of_not_classicalSatisfies [DecidableEq α]
    (B : Finset (PartialImpl α)) (X : Finset α) :
    ∀ k : ℕ, (¬ ∀ r ∈ B, r.ClassicalSatisfies ((closureStep B)^[k] X)) →
      k + 1 ≤ (B.filter (fun r ↦ r.ante ⊆ (closureStep B)^[k] X)).card := by
  intro k
  induction k with
  | zero =>
    intro hnot
    push Not at hnot
    obtain ⟨r, hrB, hnr⟩ := hnot
    rw [PartialImpl.classicalSatisfies_iff, not_imp] at hnr
    have hmem : r ∈ B.filter (fun s ↦ s.ante ⊆ X) := Finset.mem_filter.mpr ⟨hrB, hnr.1⟩
    exact Finset.card_pos.mpr ⟨r, hmem⟩
  | succ k ih =>
    intro hnot
    let Fk := (closureStep B)^[k] X
    let Fk1 := (closureStep B)^[k + 1] X
    change ¬ ∀ r ∈ B, r.ClassicalSatisfies Fk1 at hnot
    change k + 1 + 1 ≤ (B.filter (fun r ↦ r.ante ⊆ Fk1)).card
    have hFk_sub : Fk ⊆ Fk1 := by
      dsimp only [Fk, Fk1]
      rw [Function.iterate_succ_apply']
      exact subset_closureStep B Fk
    have hnotk : ¬ ∀ r ∈ B, r.ClassicalSatisfies Fk := by
      intro hsat
      have heq : Fk1 = Fk := by
        dsimp only [Fk, Fk1]
        rw [Function.iterate_succ_apply']
        exact closureStep_eq_self_of_classicalSatisfies hsat
      rw [heq] at hnot
      exact hnot hsat
    have hcardk : k + 1 ≤ (B.filter (fun r ↦ r.ante ⊆ Fk)).card := ih hnotk
    push Not at hnot
    obtain ⟨r₁, hr₁B, hnr₁⟩ := hnot
    rw [PartialImpl.classicalSatisfies_iff, not_imp] at hnr₁
    have hr₁_not_k : ¬ r₁.ante ⊆ Fk := by
      intro hr₁A
      have hcons_sub : r₁.cons ⊆ Fk1 := by
        dsimp only [Fk1]
        rw [Function.iterate_succ_apply']
        refine Finset.Subset.trans ?_ Finset.subset_union_right
        exact Finset.subset_biUnion_of_mem PartialImpl.cons (Finset.mem_filter.mpr ⟨hr₁B, hr₁A⟩)
      exact hnr₁.2 hcons_sub
    have hsub_fired : B.filter (fun r ↦ r.ante ⊆ Fk) ⊆ B.filter (fun r ↦ r.ante ⊆ Fk1) :=
      fun r hr ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hFk_sub⟩
    have hss_fired : B.filter (fun r ↦ r.ante ⊆ Fk) ⊂ B.filter (fun r ↦ r.ante ⊆ Fk1) := by
      rw [Finset.ssubset_iff_of_subset hsub_fired]
      refine ⟨r₁, Finset.mem_filter.mpr ⟨hr₁B, hnr₁.1⟩, ?_⟩
      simp only [Finset.mem_filter, not_and]
      exact fun _ ↦ hr₁_not_k
    have hlt := Finset.card_lt_card hss_fired
    omega

/-- Extensivity of closure: `X ⊆ closure B X`. -/
theorem subset_closure [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) :
    X ⊆ closure B X :=
  subset_closureStep_iterate B X B.card

/-- `closure B X` classically satisfies every background implication in `B`. -/
theorem classicalSatisfies_closure [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) :
    ∀ r ∈ B, r.ClassicalSatisfies (closure B X) := by
  by_contra hnot
  have hge := card_fired_ge_of_not_classicalSatisfies B X B.card hnot
  have hle : (B.filter (fun r ↦ r.ante ⊆ (closureStep B)^[B.card] X)).card ≤ B.card :=
    Finset.card_filter_le _ _
  omega

/-- Minimality of closure: any `B`-satisfying superset `Z` of `X` contains `closure B X`. -/
theorem closure_subset_of_classicalSatisfies [DecidableEq α] {B : Finset (PartialImpl α)}
    {X Z : Finset α} (hXZ : X ⊆ Z) (hZ : ∀ r ∈ B, r.ClassicalSatisfies Z) :
    closure B X ⊆ Z :=
  closureStep_iterate_subset_of_classicalSatisfies hXZ hZ B.card

/-- Monotonicity of closure: `X ⊆ Y → closure B X ⊆ closure B Y`. -/
theorem closure_mono [DecidableEq α] {B : Finset (PartialImpl α)} {X Y : Finset α}
    (hXY : X ⊆ Y) :
    closure B X ⊆ closure B Y :=
  closure_subset_of_classicalSatisfies (hXY.trans (subset_closure B Y))
    (classicalSatisfies_closure B Y)

/-- Idempotency of closure: `closure B (closure B X) = closure B X`. -/
theorem closure_idem [DecidableEq α] (B : Finset (PartialImpl α)) (X : Finset α) :
    closure B (closure B X) = closure B X :=
  Finset.Subset.antisymm
    (closure_subset_of_classicalSatisfies Finset.Subset.rfl (classicalSatisfies_closure B X))
    (subset_closure B (closure B X))

/-- A set `Z` is `B`-closed (`closure B Z = Z`) iff `Z` classically satisfies every `r ∈ B`. -/
theorem closure_eq_self_iff [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α} :
    closure B Z = Z ↔ ∀ r ∈ B, r.ClassicalSatisfies Z := by
  constructor
  · intro heq r hr
    rw [← heq]
    exact classicalSatisfies_closure B Z r hr
  · intro hZ
    exact Finset.Subset.antisymm
      (closure_subset_of_classicalSatisfies Finset.Subset.rfl hZ)
      (subset_closure B Z)

/-- Under the empty background set `B = ∅`, closure is the identity map. -/
@[simp]
theorem closure_empty_background [DecidableEq α] (X : Finset α) :
    closure (∅ : Finset (PartialImpl α)) X = X := rfl

/-- Universal characterization of `closure`: `B ⊨ X ⇒ Y` iff `Y ⊆ closure B X`. -/
theorem classicalEntails_iff_subset_closure [DecidableEq α] {B : Finset (PartialImpl α)}
    {X Y : Finset α} :
    ClassicalEntails B ⟨X, Y⟩ ↔ Y ⊆ closure B X := by
  rw [classicalEntails_iff]
  constructor
  · intro h
    exact PartialImpl.classicalSatisfies_iff.mp
      (h (closure B X) (classicalSatisfies_closure B X)) (subset_closure B X)
  · intro hY Z hZ
    rw [PartialImpl.classicalSatisfies_iff]
    intro hXZ
    exact hY.trans (closure_subset_of_classicalSatisfies hXZ hZ)

/-- `X ⊆ closure B Y` iff `closure B X ⊆ closure B Y`. -/
theorem subset_closure_iff_closure_subset [DecidableEq α] {B : Finset (PartialImpl α)}
    {X Y : Finset α} :
    X ⊆ closure B Y ↔ closure B X ⊆ closure B Y :=
  ⟨fun h ↦ (closure_mono h).trans_eq (closure_idem B Y),
    fun h ↦ (subset_closure B X).trans h⟩

/-- `X ⊆ closure B ∅` iff `closure B X = closure B ∅`. -/
theorem subset_closure_empty_iff [DecidableEq α] {B : Finset (PartialImpl α)} {X : Finset α} :
    X ⊆ closure B ∅ ↔ closure B X = closure B ∅ := by
  constructor
  · intro h
    exact Finset.Subset.antisymm
      ((closure_mono h).trans_eq (closure_idem B ∅))
      (closure_mono (Finset.empty_subset X))
  · intro heq
    rw [← heq]
    exact subset_closure B X

/-- The intersection of two `B`-closed sets is `B`-closed. -/
theorem closure_inter_eq_self [DecidableEq α] {B : Finset (PartialImpl α)} {Z₁ Z₂ : Finset α}
    (h₁ : closure B Z₁ = Z₁) (h₂ : closure B Z₂ = Z₂) :
    closure B (Z₁ ∩ Z₂) = Z₁ ∩ Z₂ := by
  rw [closure_eq_self_iff] at h₁ h₂ ⊢
  intro r hr
  rw [PartialImpl.classicalSatisfies_iff]
  intro hsub
  rw [Finset.subset_inter_iff] at hsub ⊢
  exact ⟨PartialImpl.classicalSatisfies_iff.mp (h₁ r hr) hsub.1,
    PartialImpl.classicalSatisfies_iff.mp (h₂ r hr) hsub.2⟩

/-- Every element of `closure B X` belongs to `X ∪ B.biUnion PartialImpl.cons`. -/
theorem closure_subset_union_biUnion_cons [DecidableEq α] (B : Finset (PartialImpl α))
    (X : Finset α) :
    closure B X ⊆ X ∪ B.biUnion PartialImpl.cons := by
  refine closure_subset_of_classicalSatisfies Finset.subset_union_left fun r hr ↦ ?_
  rw [PartialImpl.classicalSatisfies_iff]
  intro _
  exact (Finset.subset_biUnion_of_mem PartialImpl.cons hr).trans Finset.subset_union_right

/-- Any superset `U` of `B.biUnion PartialImpl.support` is itself `B`-closed. -/
theorem closure_eq_self_of_biUnion_support_subset [DecidableEq α] {B : Finset (PartialImpl α)}
    {U : Finset α} (hU : B.biUnion PartialImpl.support ⊆ U) :
    closure B U = U := by
  rw [closure_eq_self_iff]
  intro r hr
  rw [PartialImpl.classicalSatisfies_iff]
  intro _
  exact r.cons_subset_support.trans
    ((Finset.subset_biUnion_of_mem PartialImpl.support hr).trans hU)

/-- Restricting a transaction `Z` to a superset `U` of `B.biUnion PartialImpl.support` preserves
`B`-closedness. -/
theorem closure_eq_self_inter_right [DecidableEq α] {B : Finset (PartialImpl α)}
    {Z U : Finset α} (hU : B.biUnion PartialImpl.support ⊆ U) :
    closure B (Z ∩ U) = Z ∩ U ↔ closure B Z = Z := by
  rw [closure_eq_self_iff, closure_eq_self_iff]
  refine forall₂_congr fun r hr ↦ ?_
  exact PartialImpl.classicalSatisfies_inter_right
    ((Finset.subset_biUnion_of_mem PartialImpl.support hr).trans hU)

/-- Replacing `X` by `closure B X` inside a union before closing leaves the closure unchanged. -/
theorem closure_union_closure_left [DecidableEq α] (B : Finset (PartialImpl α))
    (X Y : Finset α) :
    closure B (closure B X ∪ Y) = closure B (X ∪ Y) := by
  refine Finset.Subset.antisymm ?_
    (closure_mono (Finset.union_subset_union_left (subset_closure B X)))
  rw [← subset_closure_iff_closure_subset]
  exact Finset.union_subset (closure_mono Finset.subset_union_left)
    (Finset.subset_union_right.trans (subset_closure B (X ∪ Y)))

/-- Replacing `Y` by `closure B Y` inside a union before closing leaves the closure unchanged. -/
theorem closure_union_closure_right [DecidableEq α] (B : Finset (PartialImpl α))
    (X Y : Finset α) :
    closure B (X ∪ closure B Y) = closure B (X ∪ Y) := by
  rw [Finset.union_comm, closure_union_closure_left, Finset.union_comm]

end ClassicalEntails

/-! ### Datasets, Cover Counts, and Proposition 2.1 -/

section CoverCount

variable {α : Type*}

/-- The support count `s_D(X)`: the number of transactions in `D` (with multiplicity) covering
`X`. -/
@[expose]
def coverCount [DecidableEq α] (D : Multiset (Finset α)) (X : Finset α) : ℕ :=
  (D.filter (X ⊆ ·)).card

/-- Definitional unfolding of `coverCount`. -/
theorem coverCount_def [DecidableEq α] (D : Multiset (Finset α)) (X : Finset α) :
    coverCount D X = (D.filter (X ⊆ ·)).card := rfl

/-- Cover count of the empty dataset is `0`. -/
@[simp]
theorem coverCount_zero [DecidableEq α] (X : Finset α) :
    coverCount (0 : Multiset (Finset α)) X = 0 := by
  simp only [coverCount_def, Multiset.filter_zero, Multiset.card_zero]

/-- Cover count on a cons dataset. -/
@[simp]
theorem coverCount_cons [DecidableEq α] (Z : Finset α) (D : Multiset (Finset α))
    (X : Finset α) :
    coverCount (Z ::ₘ D) X = coverCount D X + if X ⊆ Z then 1 else 0 := by
  simp only [coverCount_def, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- Cover count on a singleton dataset. -/
@[simp]
theorem coverCount_singleton [DecidableEq α] (Z X : Finset α) :
    coverCount ({Z} : Multiset (Finset α)) X = if X ⊆ Z then 1 else 0 := by
  rw [← Multiset.cons_zero, coverCount_cons, coverCount_zero, zero_add]

/-- Antimonotonicity of support: if `Y ⊆ X`, then `coverCount D X ≤ coverCount D Y`. -/
theorem coverCount_antitone [DecidableEq α] (D : Multiset (Finset α)) {X Y : Finset α}
    (hYX : Y ⊆ X) :
    coverCount D X ≤ coverCount D Y := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons Z D ih =>
    simp only [coverCount_cons]
    by_cases hX : X ⊆ Z
    · have hY : Y ⊆ Z := hYX.trans hX
      simp only [hX, hY, ↓reduceIte]
      omega
    · simp only [hX, ↓reduceIte, add_zero]
      omega

/-- Transactions covering `r.ante` partition into those covering `r.support` and those violating
`r`. -/
theorem coverCount_ante_eq_support_add_violates [DecidableEq α] (D : Multiset (Finset α))
    (r : PartialImpl α) :
    coverCount D r.ante = coverCount D r.support + (D.filter (fun Z ↦ r.Violates Z)).card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons Z D ih =>
    rw [coverCount_cons, coverCount_cons, Multiset.filter_cons, ih]
    by_cases hA : r.ante ⊆ Z <;> by_cases hC : r.cons ⊆ Z
    · have hS : r.support ⊆ Z := by
        rw [PartialImpl.support_def]
        exact Finset.union_subset hA hC
      simp [hA, hC, hS, PartialImpl.violates_iff]
      omega
    · have hS : ¬ r.support ⊆ Z := fun h ↦ hC (r.cons_subset_support.trans h)
      simp [hA, hC, hS, PartialImpl.violates_iff]
      omega
    · have hS : ¬ r.support ⊆ Z := fun h ↦ hA (r.ante_subset_support.trans h)
      simp [hA, hS, PartialImpl.violates_iff]
    · have hS : ¬ r.support ⊆ Z := fun h ↦ hA (r.ante_subset_support.trans h)
      simp [hA, hS, PartialImpl.violates_iff]

/-- Mapping every transaction in `D` to `Z ∩ U` preserves the cover count of any `X ⊆ U`. -/
theorem coverCount_map_inter [DecidableEq α] (D : Multiset (Finset α)) {X U : Finset α}
    (hU : X ⊆ U) :
    coverCount (D.map (· ∩ U)) X = coverCount D X := by
  rw [coverCount_def, coverCount_def, Multiset.filter_map, Multiset.card_map]
  congr 2
  funext Z
  simp only [Function.comp_apply, Finset.subset_inter_iff, hU, and_true]

/-- Constructs a dataset from a finite support `S` of transactions and a multiplicity map `m`. -/
@[expose]
def ofCounts (S : Finset (Finset α)) (m : Finset α → ℕ) : Multiset (Finset α) :=
  S.val.bind (fun Z ↦ Multiset.replicate (m Z) Z)

/-- Definitional unfolding of `ofCounts`. -/
theorem ofCounts_def (S : Finset (Finset α)) (m : Finset α → ℕ) :
    ofCounts S m = S.val.bind (fun Z ↦ Multiset.replicate (m Z) Z) := rfl

/-- Total number of transactions in `ofCounts S m`. -/
theorem card_ofCounts (S : Finset (Finset α)) (m : Finset α → ℕ) :
    (ofCounts S m).card = ∑ Z ∈ S, m Z := by
  rw [ofCounts_def, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rfl

/-- Membership in `ofCounts S m` implies membership in `S` with positive multiplicity. -/
theorem mem_ofCounts_iff {S : Finset (Finset α)} {m : Finset α → ℕ} {Z : Finset α} :
    Z ∈ ofCounts S m ↔ Z ∈ S ∧ m Z ≠ 0 := by
  rw [ofCounts_def, Multiset.mem_bind]
  constructor
  · rintro ⟨W, hWS, hmem⟩
    obtain ⟨hne, rfl⟩ := Multiset.mem_replicate.mp hmem
    exact ⟨hWS, hne⟩
  · rintro ⟨hZS, hm⟩
    exact ⟨Z, hZS, Multiset.mem_replicate.mpr ⟨hm, rfl⟩⟩

/-- Cover count of `X` in `ofCounts S m`. -/
theorem coverCount_ofCounts [DecidableEq α] (S : Finset (Finset α)) (m : Finset α → ℕ)
    (X : Finset α) :
    coverCount (ofCounts S m) X = ∑ Z ∈ S.filter (X ⊆ ·), m Z := by
  rw [coverCount_def, ofCounts_def, Multiset.filter_bind, Multiset.card_bind, Finset.sum_filter]
  simp only [Function.comp_def]
  change (S.val.map fun Z ↦ (Multiset.filter (X ⊆ ·) (Multiset.replicate (m Z) Z)).card).sum =
    (S.val.map fun Z ↦ if X ⊆ Z then m Z else 0).sum
  congr 1
  refine Multiset.map_congr rfl fun Z _ ↦ ?_
  by_cases h : X ⊆ Z
  · rw [Multiset.filter_eq_self.mpr, Multiset.card_replicate]
    · simp [h]
    · intro W hW
      rw [(Multiset.mem_replicate.mp hW).2]
      exact h
  · rw [Multiset.filter_eq_nil.mpr, Multiset.card_zero]
    · simp [h]
    · intro W hW
      rw [(Multiset.mem_replicate.mp hW).2]
      exact h

/-- Sum of `f` over `ofCounts S m`, weighted by multiplicities `m Z`. -/
theorem map_ofCounts_sum (S : Finset (Finset α)) (m : Finset α → ℕ) (f : Finset α → ℝ) :
    ((ofCounts S m).map f).sum = ∑ Z ∈ S, f Z * (m Z : ℝ) := by
  rw [ofCounts_def, Multiset.map_bind, Multiset.sum_bind]
  change (S.val.map fun Z ↦ ((Multiset.replicate (m Z) Z).map f).sum).sum =
    (S.val.map fun Z ↦ f Z * (m Z : ℝ)).sum
  congr 1
  refine Multiset.map_congr rfl fun Z _ ↦ ?_
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]

private lemma count_ofCounts [DecidableEq α] (S : Finset (Finset α)) (m : Finset α → ℕ)
    (W : Finset α) :
    (ofCounts S m).count W = if W ∈ S then m W else 0 := by
  rw [ofCounts_def, Multiset.count_bind]
  have hmap : S.val.map (fun Z ↦ (Multiset.replicate (m Z) Z).count W) =
      S.val.map (fun Z ↦ if Z = W then m Z else 0) := by
    refine Multiset.map_congr rfl fun Z _ ↦ ?_
    rw [Multiset.count_replicate]
  rw [hmap]
  change (∑ Z ∈ S, if Z = W then m Z else 0) = if W ∈ S then m W else 0
  exact Finset.sum_ite_eq' S W m

/-- Equivalence between datasets `Multiset (Finset α)` and multiplicity functions `Finset α → ℕ`
when the attribute type `α` is finite. -/
@[expose]
def dataSetEquivFun [Fintype α] [DecidableEq α] : Multiset (Finset α) ≃ (Finset α → ℕ) where
  toFun D Z := D.count Z
  invFun m := ofCounts Finset.univ m
  left_inv D := by
    ext W
    simp [count_ofCounts]
  right_inv m := by
    funext W
    simp [count_ofCounts]

/-- Forward application of `dataSetEquivFun`. -/
@[simp]
theorem dataSetEquivFun_apply [Fintype α] [DecidableEq α] (D : Multiset (Finset α))
    (Z : Finset α) :
    dataSetEquivFun D Z = D.count Z := rfl

/-- Inverse application of `dataSetEquivFun`. -/
@[simp]
theorem dataSetEquivFun_symm_apply [Fintype α] [DecidableEq α] (m : Finset α → ℕ) :
    dataSetEquivFun.symm m = ofCounts Finset.univ m := rfl

/-- Over a finite attribute type `α`, `coverCount D X` equals the sum of multiplicities `D.count Z`
over all transactions `Z` covering `X`. -/
theorem coverCount_eq_sum_count [Fintype α] [DecidableEq α] (D : Multiset (Finset α))
    (X : Finset α) :
    coverCount D X = ∑ Z ∈ Finset.univ.filter (X ⊆ ·), D.count Z := by
  have hD : D = ofCounts Finset.univ D.count := (dataSetEquivFun.left_inv D).symm
  conv_lhs => rw [hD, coverCount_ofCounts]

private lemma filter_eq_of_subset_and_card_eq [DecidableEq α] {D : Multiset (Finset α)}
    {X Y : Finset α} (hXY : X ⊆ Y) (hcard : coverCount D X = coverCount D Y) :
    ∀ Z ∈ D, X ⊆ Z → Y ⊆ Z := by
  induction D using Multiset.induction_on with
  | empty => intro Z hZ; exact (Multiset.notMem_zero Z hZ).elim
  | cons W D ih =>
    simp only [coverCount_cons] at hcard
    have hD_le : coverCount D Y ≤ coverCount D X := coverCount_antitone D hXY
    have hW_imp : X ⊆ W → Y ⊆ W := by
      intro hXW
      by_contra hYW
      simp only [hXW, hYW, ↓reduceIte, add_zero] at hcard
      omega
    have hD_eq : coverCount D X = coverCount D Y := by
      by_cases hXW : X ⊆ W
      · have hYW : Y ⊆ W := hW_imp hXW
        simp only [hXW, hYW, ↓reduceIte] at hcard
        omega
      · have hYW : ¬ Y ⊆ W := fun h ↦ hXW (hXY.trans h)
        simp only [hXW, hYW, ↓reduceIte, add_zero] at hcard
        exact hcard
    intro Z hZ hXZ
    rcases Multiset.mem_cons.mp hZ with rfl | hZD
    · exact hW_imp hXZ
    · exact ih hD_eq Z hZD hXZ

/-- **Proposition 2.1 (`prop:closuresdataset`)**: for any dataset `D` and background classical
implication set `B`, the following four statements are equivalent:
1. `D ⊨ B` (`DatasetSatisfiesClassical B D`);
2. every transaction `Z ∈ D` is `B`-closed (`Z = closure B Z`);
3. for every `Z ∈ D` and every `X`, `X ⊆ Z → closure B X ⊆ Z`;
4. for every `X`, `coverCount D X = coverCount D (closure B X)`. -/
theorem datasetSatisfiesClassical_tfae [DecidableEq α] (B : Finset (PartialImpl α))
    (D : Multiset (Finset α)) :
    List.TFAE
      [DatasetSatisfiesClassical B D,
        ∀ Z ∈ D, Z = closure B Z,
        ∀ Z ∈ D, ∀ X : Finset α, X ⊆ Z → closure B X ⊆ Z,
        ∀ X : Finset α, coverCount D X = coverCount D (closure B X)] := by
  tfae_have 1 → 2 := by
    intro hD Z hZ
    exact (closure_eq_self_iff.mpr (hD Z hZ)).symm
  tfae_have 2 → 3 := by
    intro hclosed Z hZ X hXZ
    rw [hclosed Z hZ]
    exact closure_mono hXZ
  tfae_have 3 → 4 := by
    intro hcov X
    rw [coverCount_def, coverCount_def]
    congr 1
    refine Multiset.filter_congr fun Z hZ ↦ ?_
    exact ⟨hcov Z hZ X, fun h ↦ (subset_closure B X).trans h⟩
  tfae_have 4 → 1 := by
    intro hEq Z hZ r hrB
    rw [PartialImpl.classicalSatisfies_iff]
    intro hrA
    have hcl : closure B r.ante ⊆ Z :=
      filter_eq_of_subset_and_card_eq (subset_closure B r.ante) (hEq r.ante) Z hZ hrA
    have hcons : r.cons ⊆ closure B r.ante :=
      PartialImpl.classicalSatisfies_iff.mp
        (classicalSatisfies_closure B r.ante r hrB) (subset_closure B r.ante)
    exact hcons.trans hcl
  tfae_finish

/-- A dataset satisfies `B` iff every transaction `Z ∈ D` satisfies `closure B Z = Z`. -/
theorem datasetSatisfiesClassical_iff_forall_closure_eq [DecidableEq α]
    {B : Finset (PartialImpl α)} {D : Multiset (Finset α)} :
    DatasetSatisfiesClassical B D ↔ ∀ Z ∈ D, closure B Z = Z := by
  have h := (datasetSatisfiesClassical_tfae B D).out 1 2
  rw [h]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- A dataset satisfies `B` iff `coverCount D X = coverCount D (closure B X)` for every `X`. -/
theorem datasetSatisfiesClassical_iff_forall_coverCount_closure [DecidableEq α]
    {B : Finset (PartialImpl α)} {D : Multiset (Finset α)} :
    DatasetSatisfiesClassical B D ↔ ∀ X : Finset α, coverCount D X = coverCount D (closure B X) :=
  (datasetSatisfiesClassical_tfae B D).out 1 4

end CoverCount

/-! ### Confidence Satisfaction, Relative Entailment, and Proposition 2.2 -/

namespace PartialImpl

section Satisfies

variable {α : Type*}

/-- A dataset `D` satisfies a partial implication `r` at confidence threshold `γ` if either no
transaction in `D` covers `r.ante`, or `coverCount D r.support / coverCount D r.ante ≥ γ`. -/
@[expose]
def Satisfies [DecidableEq α] (D : Multiset (Finset α)) (γ : ℝ) (r : PartialImpl α) : Prop :=
  coverCount D r.ante = 0 ∨
    γ ≤ (coverCount D r.support : ℝ) / (coverCount D r.ante : ℝ)

/-- Logical equivalence for `PartialImpl.Satisfies`. -/
theorem satisfies_iff [DecidableEq α] {D : Multiset (Finset α)} {γ : ℝ}
    {r : PartialImpl α} :
    r.Satisfies D γ ↔
      coverCount D r.ante = 0 ∨
        γ ≤ (coverCount D r.support : ℝ) / (coverCount D r.ante : ℝ) := Iff.rfl

/-- Multiplicative reformulation of `PartialImpl.Satisfies` avoiding division by zero. -/
theorem satisfies_iff_mul_le [DecidableEq α] {D : Multiset (Finset α)} {γ : ℝ}
    {r : PartialImpl α} :
    r.Satisfies D γ ↔
      γ * (coverCount D r.ante : ℝ) ≤ (coverCount D r.support : ℝ) := by
  rw [satisfies_iff]
  by_cases h0 : coverCount D r.ante = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (coverCount D r.ante : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    simp only [h0, false_or, le_div_iff₀ hpos]

/-- Every dataset satisfies every partial implication at any nonpositive threshold `γ ≤ 0`. -/
theorem satisfies_of_nonpos [DecidableEq α] {D : Multiset (Finset α)} {γ : ℝ}
    {r : PartialImpl α} (hγ : γ ≤ 0) :
    r.Satisfies D γ := by
  rw [satisfies_iff_mul_le]
  have h1 : γ * (coverCount D r.ante : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hγ (Nat.cast_nonneg _)
  exact h1.trans (Nat.cast_nonneg _)

/-- Any implication with `r.cons ⊆ closure B r.ante` is satisfied by every `B`-satisfying dataset
at every confidence threshold `γ ≤ 1`. -/
theorem satisfies_of_cons_subset_closure [DecidableEq α] {B : Finset (PartialImpl α)}
    {D : Multiset (Finset α)} {γ : ℝ} {r : PartialImpl α}
    (hD : DatasetSatisfiesClassical B D) (hγ : γ ≤ 1) (hsub : r.cons ⊆ closure B r.ante) :
    r.Satisfies D γ := by
  rw [satisfies_iff_mul_le]
  have hsupp_sub : r.support ⊆ closure B r.ante :=
    Finset.union_subset (subset_closure B r.ante) hsub
  have hle₁ : coverCount D (closure B r.ante) ≤ coverCount D r.support :=
    coverCount_antitone D hsupp_sub
  have hle₂ : coverCount D r.ante ≤ coverCount D r.support := by
    rwa [datasetSatisfiesClassical_iff_forall_coverCount_closure.mp hD r.ante]
  have hcast : (coverCount D r.ante : ℝ) ≤ (coverCount D r.support : ℝ) := Nat.cast_le.mpr hle₂
  calc
    γ * (coverCount D r.ante : ℝ) ≤ 1 * (coverCount D r.ante : ℝ) :=
      mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
    _ = (coverCount D r.ante : ℝ) := one_mul _
    _ ≤ (coverCount D r.support : ℝ) := hcast

/-- Any tautological partial implication (`r.cons ⊆ r.ante`) is satisfied by every dataset at
every confidence threshold `γ ≤ 1`. -/
theorem satisfies_of_cons_subset_ante [DecidableEq α] {D : Multiset (Finset α)} {γ : ℝ}
    {r : PartialImpl α} (hγ : γ ≤ 1) (hsub : r.cons ⊆ r.ante) :
    r.Satisfies D γ :=
  satisfies_of_cons_subset_closure (datasetSatisfiesClassical_empty D) hγ hsub

/-- Satisfaction at confidence threshold `1` coincides with classical satisfaction on every
transaction belonging to `D`. -/
theorem satisfies_one_iff [DecidableEq α] {D : Multiset (Finset α)} {r : PartialImpl α} :
    r.Satisfies D 1 ↔ ∀ Z ∈ D, r.ClassicalSatisfies Z := by
  rw [satisfies_iff_mul_le, one_mul, Nat.cast_le, coverCount_ante_eq_support_add_violates]
  constructor
  · intro h Z hZ
    have hcard : (D.filter (fun W ↦ r.Violates W)).card = 0 := by omega
    rw [Multiset.card_eq_zero] at hcard
    rw [classicalSatisfies_iff_not_violates]
    intro hv
    have hmem : Z ∈ D.filter (fun W ↦ r.Violates W) := Multiset.mem_filter.mpr ⟨hZ, hv⟩
    rw [hcard] at hmem
    exact Multiset.notMem_zero Z hmem
  · intro h
    have hempty : D.filter (fun W ↦ r.Violates W) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro Z hZ
      exact classicalSatisfies_iff_not_violates.mp (h Z hZ)
    rw [hempty, Multiset.card_zero, add_zero]

/-- On a singleton dataset `{Z}` at confidence `γ ∈ (0, 1]`, confidence satisfaction is equivalent
to classical satisfaction on `Z`. -/
theorem satisfies_singleton_iff [DecidableEq α] {Z : Finset α} {γ : ℝ}
    {r : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    r.Satisfies ({Z} : Multiset (Finset α)) γ ↔ r.ClassicalSatisfies Z := by
  rw [satisfies_iff_mul_le, coverCount_singleton, coverCount_singleton, classicalSatisfies_iff]
  by_cases hA : r.ante ⊆ Z
  · have hS : r.support ⊆ Z ↔ r.cons ⊆ Z := by
      rw [support_def, Finset.union_subset_iff]
      simp [hA]
    simp only [hA, ↓reduceIte, Nat.cast_one, mul_one, hS, true_implies]
    by_cases hC : r.cons ⊆ Z
    · simp [hC, hγ₁]
    · simp only [hC, ↓reduceIte, Nat.cast_zero, iff_false]
      linarith
  · have hS : ¬ r.support ⊆ Z := fun h ↦ hA (r.ante_subset_support.trans h)
    simp [hA, hS]

end Satisfies

end PartialImpl

section RelEntails

variable {α : Type*}

/-- **Relative entailment (Eq. (2.2))**: `B, {p i : i ∈ L} ⊨_γ r₀`, meaning every dataset `D`
satisfying the background classical implications `B` and every premise `p i` (`i ∈ L`) at
confidence threshold `γ` also satisfies `r₀` at threshold `γ`. -/
@[expose]
def RelEntailsOn [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) : Prop :=
  ∀ D : Multiset (Finset α), DatasetSatisfiesClassical B D →
    (∀ i ∈ L, (p i).Satisfies D γ) → r₀.Satisfies D γ

/-- Logical equivalence for `RelEntailsOn`. -/
theorem relEntailsOn_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} :
    RelEntailsOn B p L γ r₀ ↔
      ∀ D : Multiset (Finset α), DatasetSatisfiesClassical B D →
        (∀ i ∈ L, (p i).Satisfies D γ) → r₀.Satisfies D γ := Iff.rfl

/-- Unindexed relative entailment `B, Γ ⊨_γ r₀`. -/
@[expose]
def RelEntails [DecidableEq α] (B Γ : Finset (PartialImpl α)) (γ : ℝ)
    (r₀ : PartialImpl α) : Prop :=
  RelEntailsOn B id Γ γ r₀

/-- Unindexed relative entailment is the `id`-indexed case of `RelEntailsOn`. -/
theorem relEntails_eq_relEntailsOn [DecidableEq α] (B Γ : Finset (PartialImpl α)) (γ : ℝ)
    (r₀ : PartialImpl α) :
    RelEntails B Γ γ r₀ = RelEntailsOn B id Γ γ r₀ := rfl

/-- Logical equivalence for `RelEntails`. -/
theorem relEntails_iff [DecidableEq α] {B Γ : Finset (PartialImpl α)} {γ : ℝ}
    {r₀ : PartialImpl α} :
    RelEntails B Γ γ r₀ ↔
      ∀ D : Multiset (Finset α), DatasetSatisfiesClassical B D →
        (∀ r ∈ Γ, r.Satisfies D γ) → r₀.Satisfies D γ := by
  simp only [RelEntails, relEntailsOn_iff, id_eq]

/-- Proper (inclusion-minimal) indexed relative entailment relative to `B`. -/
@[expose]
def RelProperEntailsOn [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) : Prop :=
  RelEntailsOn B p L γ r₀ ∧ ∀ Γ ⊂ L, ¬ RelEntailsOn B p Γ γ r₀

/-- Logical equivalence for `RelProperEntailsOn`. -/
theorem relProperEntailsOn_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} :
    RelProperEntailsOn B p L γ r₀ ↔
      RelEntailsOn B p L γ r₀ ∧ ∀ Γ ⊂ L, ¬ RelEntailsOn B p Γ γ r₀ := Iff.rfl

/-- Proper (inclusion-minimal) unindexed relative entailment relative to `B`. -/
@[expose]
def RelProperEntails [DecidableEq α] (B Γ : Finset (PartialImpl α)) (γ : ℝ)
    (r₀ : PartialImpl α) : Prop :=
  RelProperEntailsOn B id Γ γ r₀

/-- Logical equivalence for `RelProperEntails`. -/
theorem relProperEntails_iff [DecidableEq α] {B Γ : Finset (PartialImpl α)} {γ : ℝ}
    {r₀ : PartialImpl α} :
    RelProperEntails B Γ γ r₀ ↔
      RelEntails B Γ γ r₀ ∧ ∀ Δ ⊂ Γ, ¬ RelEntails B Δ γ r₀ := by
  simp only [RelProperEntails, relProperEntailsOn_iff, RelEntails]

/-- **Stand-alone indexed entailment (Eq. (2.1))**: the `B = ∅` case of `RelEntailsOn`. -/
@[expose]
def EntailsOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (γ : ℝ) (r₀ : PartialImpl α) : Prop :=
  RelEntailsOn ∅ p L γ r₀

/-- Stand-alone indexed entailment is the `B = ∅` case of `RelEntailsOn`. -/
theorem entailsOn_eq_relEntailsOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) :
    EntailsOn p L γ r₀ = RelEntailsOn ∅ p L γ r₀ := rfl

/-- Logical equivalence for stand-alone `EntailsOn`. -/
theorem entailsOn_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {γ : ℝ} {r₀ : PartialImpl α} :
    EntailsOn p L γ r₀ ↔
      ∀ D : Multiset (Finset α), (∀ i ∈ L, (p i).Satisfies D γ) → r₀.Satisfies D γ := by
  simp only [EntailsOn, relEntailsOn_iff]
  exact ⟨fun h D hD ↦ h D (datasetSatisfiesClassical_empty D) hD, fun h D _ hD ↦ h D hD⟩

/-- **Stand-alone unindexed entailment (Eq. (2.1))**: the `B = ∅` case of `RelEntails`. -/
@[expose]
def Entails [DecidableEq α] (Γ : Finset (PartialImpl α)) (γ : ℝ) (r₀ : PartialImpl α) : Prop :=
  RelEntails ∅ Γ γ r₀

/-- Stand-alone unindexed entailment is the `B = ∅` case of `RelEntails`. -/
theorem entails_eq_relEntails [DecidableEq α] (Γ : Finset (PartialImpl α)) (γ : ℝ)
    (r₀ : PartialImpl α) :
    Entails Γ γ r₀ = RelEntails ∅ Γ γ r₀ := rfl

/-- Logical equivalence for stand-alone `Entails`. -/
theorem entails_iff [DecidableEq α] {Γ : Finset (PartialImpl α)} {γ : ℝ}
    {r₀ : PartialImpl α} :
    Entails Γ γ r₀ ↔
      ∀ D : Multiset (Finset α), (∀ r ∈ Γ, r.Satisfies D γ) → r₀.Satisfies D γ := by
  simp only [Entails, relEntails_iff]
  exact ⟨fun h D hD ↦ h D (datasetSatisfiesClassical_empty D) hD, fun h D _ hD ↦ h D hD⟩

/-- Stand-alone proper indexed entailment (`B = ∅`). -/
@[expose]
def ProperEntailsOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (γ : ℝ) (r₀ : PartialImpl α) : Prop :=
  RelProperEntailsOn ∅ p L γ r₀

/-- Logical equivalence for `ProperEntailsOn`. -/
theorem properEntailsOn_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} :
    ProperEntailsOn p L γ r₀ ↔
      EntailsOn p L γ r₀ ∧ ∀ Γ ⊂ L, ¬ EntailsOn p Γ γ r₀ := Iff.rfl

/-- Stand-alone proper unindexed entailment (`B = ∅`). -/
@[expose]
def ProperEntails [DecidableEq α] (Γ : Finset (PartialImpl α)) (γ : ℝ)
    (r₀ : PartialImpl α) : Prop :=
  RelProperEntails ∅ Γ γ r₀

/-- Logical equivalence for `ProperEntails`. -/
theorem properEntails_iff [DecidableEq α] {Γ : Finset (PartialImpl α)} {γ : ℝ}
    {r₀ : PartialImpl α} :
    ProperEntails Γ γ r₀ ↔
      Entails Γ γ r₀ ∧ ∀ Δ ⊂ Γ, ¬ Entails Δ γ r₀ := by
  simp only [ProperEntails, relProperEntails_iff, Entails]

/-- Relative entailment by `L.image p` coincides with `RelEntailsOn B p L`. -/
theorem relEntailsOn_image_iff [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) :
    RelEntails B (L.image p) γ r₀ ↔ RelEntailsOn B p L γ r₀ := by
  simp only [relEntails_iff, relEntailsOn_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Stand-alone entailment by `L.image p` coincides with `EntailsOn p L`. -/
theorem entailsOn_image_iff [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) :
    Entails (L.image p) γ r₀ ↔ EntailsOn p L γ r₀ :=
  relEntailsOn_image_iff ∅ p L γ r₀

/-- Relative entailment is monotone in the premise index set. -/
theorem relEntailsOn_mono [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L₁ L₂ : Finset ι} {γ : ℝ} {r₀ : PartialImpl α}
    (hL : L₁ ⊆ L₂) (h : RelEntailsOn B p L₁ γ r₀) :
    RelEntailsOn B p L₂ γ r₀ :=
  fun D hB hD ↦ h D hB fun i hi ↦ hD i (hL hi)

/-- Any premise set entails `r₀` relative to `B` when `r₀.cons ⊆ closure B r₀.ante` and `γ ≤ 1`. -/
theorem relEntailsOn_of_cons_subset_closure [DecidableEq α] {ι : Type*}
    (B : Finset (PartialImpl α)) (p : ι → PartialImpl α) (L : Finset ι) {γ : ℝ}
    {r₀ : PartialImpl α} (hγ : γ ≤ 1) (hsub : r₀.cons ⊆ closure B r₀.ante) :
    RelEntailsOn B p L γ r₀ :=
  fun _ hB _ ↦ PartialImpl.satisfies_of_cons_subset_closure hB hγ hsub

/-- Any premise set entails every implication at any nonpositive threshold `γ ≤ 0`. -/
theorem relEntailsOn_of_nonpos [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) {γ : ℝ} (r₀ : PartialImpl α) (hγ : γ ≤ 0) :
    RelEntailsOn B p L γ r₀ :=
  fun _ _ _ ↦ PartialImpl.satisfies_of_nonpos hγ

/-- At confidence `γ ∈ (0, 1]`, the empty partial-premise family entails `r₀` relative to `B` iff
`r₀.cons ⊆ closure B r₀.ante`. -/
theorem relEntailsOn_empty_iff [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    RelEntailsOn B p ∅ γ r₀ ↔ r₀.cons ⊆ closure B r₀.ante := by
  constructor
  · intro h
    let Z : Finset α := closure B r₀.ante
    have hB : DatasetSatisfiesClassical B ({Z} : Multiset (Finset α)) :=
      datasetSatisfiesClassical_singleton_iff.mpr (classicalSatisfies_closure B r₀.ante)
    have hsat : r₀.Satisfies ({Z} : Multiset (Finset α)) γ :=
      h {Z} hB (fun _ hi ↦ (Finset.notMem_empty _ hi).elim)
    rw [PartialImpl.satisfies_singleton_iff hγ₀ hγ₁, PartialImpl.classicalSatisfies_iff] at hsat
    exact hsat (subset_closure B r₀.ante)
  · exact relEntailsOn_of_cons_subset_closure B p ∅ hγ₁

/-- At confidence `γ ∈ (0, 1]`, `RelEntails B ∅ γ r₀ ↔ r₀.cons ⊆ closure B r₀.ante`. -/
theorem relEntails_empty_iff [DecidableEq α] (B : Finset (PartialImpl α))
    {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    RelEntails B (∅ : Finset (PartialImpl α)) γ r₀ ↔ r₀.cons ⊆ closure B r₀.ante :=
  relEntailsOn_empty_iff B id hγ₀ hγ₁

/-- At confidence `γ ∈ (0, 1]`, the empty stand-alone premise family entails `r₀` iff
`r₀.cons ⊆ r₀.ante`. -/
theorem entailsOn_empty_iff [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    EntailsOn p ∅ γ r₀ ↔ r₀.cons ⊆ r₀.ante :=
  relEntailsOn_empty_iff ∅ p hγ₀ hγ₁

/-- At confidence threshold `1`, relative entailment coincides with classical entailment from
`B ∪ L.image p`. -/
theorem relEntailsOn_one_iff_classicalEntails [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {r₀ : PartialImpl α} :
    RelEntailsOn B p L 1 r₀ ↔ ClassicalEntails (B ∪ L.image p) r₀ := by
  rw [relEntailsOn_iff, classicalEntails_iff]
  constructor
  · intro h Z hZ
    have hB : DatasetSatisfiesClassical B ({Z} : Multiset (Finset α)) :=
      datasetSatisfiesClassical_singleton_iff.mpr fun r hr ↦ hZ r (Finset.mem_union_left _ hr)
    have hsat : r₀.Satisfies ({Z} : Multiset (Finset α)) 1 := by
      refine h {Z} hB fun i hi ↦ ?_
      rw [PartialImpl.satisfies_singleton_iff zero_lt_one le_rfl]
      exact hZ (p i) (Finset.mem_union_right _ (Finset.mem_image_of_mem p hi))
    rwa [PartialImpl.satisfies_singleton_iff zero_lt_one le_rfl] at hsat
  · intro h D hB hD
    rw [PartialImpl.satisfies_one_iff]
    intro Z hZ
    refine h Z fun r hr ↦ ?_
    rcases Finset.mem_union.mp hr with hrB | hrImg
    · exact hB Z hZ r hrB
    · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.mp hrImg
      exact (PartialImpl.satisfies_one_iff.mp (hD i hiL)) Z hZ

/-- At confidence threshold `1`, stand-alone indexed entailment coincides with classical
entailment. -/
theorem entailsOn_one_iff_classicalEntailsOn [DecidableEq α] {ι : Type*}
    {p : ι → PartialImpl α} {L : Finset ι} {r₀ : PartialImpl α} :
    EntailsOn p L 1 r₀ ↔ ClassicalEntailsOn p L r₀ := by
  rw [EntailsOn, relEntailsOn_one_iff_classicalEntails, Finset.empty_union,
    classicalEntailsOn_image_iff]

/-- Proper relative entailment is equivalent to relative entailment together with failure on every
single-element erasure `L.erase i`. -/
theorem relProperEntailsOn_iff_erase [DecidableEq α] {ι : Type*} [DecidableEq ι]
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} :
    RelProperEntailsOn B p L γ r₀ ↔
      RelEntailsOn B p L γ r₀ ∧ ∀ i ∈ L, ¬ RelEntailsOn B p (L.erase i) γ r₀ := by
  rw [relProperEntailsOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ h (L.erase i) (Finset.erase_ssubset hi), ?_⟩
  intro h Γ hΓ hEnt
  obtain ⟨i, hiL, hiΓ⟩ := Finset.exists_of_ssubset hΓ
  have hsub : Γ ⊆ L.erase i := Finset.subset_erase.mpr ⟨hΓ.subset, hiΓ⟩
  exact h i hiL (relEntailsOn_mono hsub hEnt)

/-- Proper stand-alone entailment is equivalent to entailment plus failure on single erasures. -/
theorem properEntailsOn_iff_erase [DecidableEq α] {ι : Type*} [DecidableEq ι]
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} :
    ProperEntailsOn p L γ r₀ ↔
      EntailsOn p L γ r₀ ∧ ∀ i ∈ L, ¬ EntailsOn p (L.erase i) γ r₀ :=
  relProperEntailsOn_iff_erase

/-- Every indexed relative entailment contains a subset of premises on which it holds properly. -/
theorem exists_minimal_relEntailsOn [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {K : Finset ι} {γ : ℝ} {r₀ : PartialImpl α}
    (h : RelEntailsOn B p K γ r₀) :
    ∃ L ⊆ K, RelProperEntailsOn B p L γ r₀ := by
  suffices hgen : ∀ n : ℕ, ∀ M : Finset ι, M.card ≤ n →
      RelEntailsOn B p M γ r₀ → ∃ L ⊆ M, RelProperEntailsOn B p L γ r₀ from
    hgen K.card K le_rfl h
  intro n
  induction n with
  | zero =>
    intro M hM hEnt
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hM)
    subst hM0
    refine ⟨∅, Finset.Subset.rfl, hEnt, fun Γ hΓ ↦ ?_⟩
    exact (Finset.not_ssubset_empty Γ hΓ).elim
  | succ n ih =>
    intro M hM hEnt
    by_cases hmin : ∀ Γ ⊂ M, ¬ RelEntailsOn B p Γ γ r₀
    · exact ⟨M, Finset.Subset.rfl, hEnt, hmin⟩
    · push Not at hmin
      obtain ⟨Γ, hΓss, hΓent⟩ := hmin
      have hcard : Γ.card ≤ n := Nat.lt_succ_iff.mp ((Finset.card_lt_card hΓss).trans_le hM)
      obtain ⟨Δ, hΔΓ, hΔprop⟩ := ih Γ hcard hΓent
      exact ⟨Δ, hΔΓ.trans hΓss.subset, hΔprop⟩

/-- **Proposition 2.2 (`prop:properent`, indexed form)**: `B, {p i : i ∈ K} ⊨_γ r₀` holds iff
there exists `L ⊆ K` such that `B, {p i : i ∈ L} ⊨_γ r₀` holds properly. -/
theorem relEntailsOn_iff_exists_relProperEntailsOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} :
    RelEntailsOn B p K γ r₀ ↔ ∃ L ⊆ K, RelProperEntailsOn B p L γ r₀ :=
  ⟨exists_minimal_relEntailsOn, fun ⟨_, hLK, hprop⟩ ↦ relEntailsOn_mono hLK hprop.1⟩

/-- **Proposition 2.2 (`prop:properent`, `Finset` form)**: `B, Γ ⊨_γ r₀` holds iff there exists
`Δ ⊆ Γ` such that `B, Δ ⊨_γ r₀` holds properly. -/
theorem relEntails_iff_exists_relProperEntails [DecidableEq α] {B Γ : Finset (PartialImpl α)}
    {γ : ℝ} {r₀ : PartialImpl α} :
    RelEntails B Γ γ r₀ ↔ ∃ Δ ⊆ Γ, RelProperEntails B Δ γ r₀ :=
  relEntailsOn_iff_exists_relProperEntailsOn

/-- **Proposition 2.2 (`Fin k` form)**: `B, p 0, ..., p (k-1) ⊨_γ r₀` holds iff there exists
`L : Finset (Fin k)` such that `B, {p i : i ∈ L} ⊨_γ r₀` holds properly. -/
theorem relEntailsOn_univ_iff_exists_relProperEntailsOn [DecidableEq α] {k : ℕ}
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {γ : ℝ} {r₀ : PartialImpl α} :
    RelEntailsOn B p Finset.univ γ r₀ ↔ ∃ L : Finset (Fin k), RelProperEntailsOn B p L γ r₀ := by
  simpa only [Finset.subset_univ, true_and] using
    (relEntailsOn_iff_exists_relProperEntailsOn (B := B) (p := p) (K := Finset.univ)
      (γ := γ) (r₀ := r₀))

/-- At confidence `γ ∈ (0, 1]`, the empty indexed family properly entails `r₀` relative to `B` iff
`r₀.cons ⊆ closure B r₀.ante`. -/
theorem relProperEntailsOn_empty_iff [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    RelProperEntailsOn B p ∅ γ r₀ ↔ r₀.cons ⊆ closure B r₀.ante := by
  rw [relProperEntailsOn_iff, relEntailsOn_empty_iff B p hγ₀ hγ₁]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun Γ hΓ ↦ (Finset.not_ssubset_empty Γ hΓ).elim⟩⟩

/-- If a nonempty indexed premise set properly entails `r₀` relative to `B` at threshold `γ`,
then `0 < γ`. -/
theorem RelProperEntailsOn.pos_of_nonempty [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (h : RelProperEntailsOn B p L γ r₀) (hL : L.Nonempty) :
    0 < γ := by
  by_contra hle
  push Not at hle
  exact h.2 ∅ (Finset.empty_ssubset.mpr hL) (relEntailsOn_of_nonpos B p ∅ r₀ hle)

/-- If a nonempty indexed premise set properly entails `r₀` relative to `B` at threshold `γ ≤ 1`,
then `¬ r₀.cons ⊆ closure B r₀.ante`. -/
theorem RelProperEntailsOn.not_cons_subset_closure [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (h : RelProperEntailsOn B p L γ r₀) (hL : L.Nonempty) (hγ : γ ≤ 1) :
    ¬ r₀.cons ⊆ closure B r₀.ante := by
  intro hsub
  exact h.2 ∅ (Finset.empty_ssubset.mpr hL)
    (relEntailsOn_of_cons_subset_closure B p ∅ hγ hsub)

/-- On a proper indexed relative entailment `RelProperEntailsOn B p L γ r₀`, `p` is injective on
`L`. -/
theorem RelProperEntailsOn.injOn [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α}
    (h : RelProperEntailsOn B p L γ r₀) :
    Set.InjOn p L := by
  classical
  intro i hi j hj hij
  by_contra hne
  refine h.2 (L.erase j) (Finset.erase_ssubset hj) fun D hB hD ↦ h.1 D hB fun k hk ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    rw [← hij]
    exact hD i (Finset.mem_erase.mpr ⟨hne, hi⟩)
  · exact hD k (Finset.mem_erase.mpr ⟨hkj, hk⟩)

end RelEntails

/-! ### Transaction Weights (Stand-Alone and Definition 3.6 `B`-Closed Weights) -/

section Weight

variable {α : Type*}

/-- Stand-alone transaction weight `w_Z(r)` at confidence parameter `γ`: `1 - γ` if `Z` witnesses
`r`, `-γ` if `Z` violates `r`, and `0` if `Z` does not cover `r`. -/
@[expose]
def weight [DecidableEq α] (Z : Finset α) (γ : ℝ) (r : PartialImpl α) : ℝ :=
  if r.Witnesses Z then 1 - γ else if r.Violates Z then -γ else 0

/-- Definitional unfolding of `weight`. -/
theorem weight_def [DecidableEq α] (Z : Finset α) (γ : ℝ) (r : PartialImpl α) :
    weight Z γ r = if r.Witnesses Z then 1 - γ else if r.Violates Z then -γ else 0 := rfl

/-- **Definition 3.6 (`B`-closed transaction weight)**: `w_Z(r)` equals `1 - γ` if `Z` is `B`-closed
and witnesses `r`, `-γ` if `Z` is `B`-closed and violates `r`, and `0` if `Z ≠ closure B Z` or `Z`
does not cover `r`. -/
@[expose]
def relWeight [DecidableEq α] (B : Finset (PartialImpl α)) (Z : Finset α) (γ : ℝ)
    (r : PartialImpl α) : ℝ :=
  if closure B Z = Z then weight Z γ r else 0

/-- Definitional unfolding of `relWeight`. -/
theorem relWeight_def [DecidableEq α] (B : Finset (PartialImpl α)) (Z : Finset α) (γ : ℝ)
    (r : PartialImpl α) :
    relWeight B Z γ r = if closure B Z = Z then weight Z γ r else 0 := rfl

/-- Under `B = ∅`, `relWeight` coincides with `weight`. -/
@[simp]
theorem relWeight_empty_background [DecidableEq α] (Z : Finset α) (γ : ℝ) (r : PartialImpl α) :
    relWeight (∅ : Finset (PartialImpl α)) Z γ r = weight Z γ r := by
  simp only [relWeight_def, closure_empty_background, ↓reduceIte]

/-- For a `B`-closed transaction `Z`, `relWeight B Z γ r = weight Z γ r`. -/
theorem relWeight_of_closed [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hZ : closure B Z = Z) :
    relWeight B Z γ r = weight Z γ r := by
  simp only [relWeight_def, hZ, ↓reduceIte]

/-- For a non-`B`-closed transaction `Z`, `relWeight B Z γ r = 0`. -/
theorem relWeight_of_not_closed [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hZ : closure B Z ≠ Z) :
    relWeight B Z γ r = 0 := by
  simp only [relWeight_def, hZ, ↓reduceIte]

/-- If `Z` witnesses `r`, then `weight Z γ r = 1 - γ`. -/
theorem weight_of_witnesses [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (h : r.Witnesses Z) :
    weight Z γ r = 1 - γ := by
  rw [weight_def]
  split_ifs
  rfl

/-- If `Z` violates `r`, then `weight Z γ r = -γ`. -/
theorem weight_of_violates [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (h : r.Violates Z) :
    weight Z γ r = -γ := by
  have hnw : ¬ r.Witnesses Z := (PartialImpl.violates_iff_covers_and_not_witnesses.mp h).2
  rw [weight_def]
  split_ifs
  rfl

/-- If `Z` does not cover `r`, then `weight Z γ r = 0`. -/
theorem weight_of_not_covers [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (h : ¬ r.Covers Z) :
    weight Z γ r = 0 := by
  have hnw : ¬ r.Witnesses Z := fun hw ↦
    h (PartialImpl.witnesses_iff_covers_and_not_violates.mp hw).1
  have hnv : ¬ r.Violates Z := fun hv ↦
    h (PartialImpl.violates_iff_covers_and_not_witnesses.mp hv).1
  rw [weight_def]
  split_ifs
  rfl

/-- If `Z` is `B`-closed and witnesses `r`, then `relWeight B Z γ r = 1 - γ`. -/
theorem relWeight_of_witnesses [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hZ : closure B Z = Z) (h : r.Witnesses Z) :
    relWeight B Z γ r = 1 - γ := by
  rw [relWeight_of_closed hZ, weight_of_witnesses h]

/-- If `Z` is `B`-closed and violates `r`, then `relWeight B Z γ r = -γ`. -/
theorem relWeight_of_violates [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hZ : closure B Z = Z) (h : r.Violates Z) :
    relWeight B Z γ r = -γ := by
  rw [relWeight_of_closed hZ, weight_of_violates h]

/-- If `Z` does not cover `r`, then `relWeight B Z γ r = 0`. -/
theorem relWeight_of_not_covers [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (h : ¬ r.Covers Z) :
    relWeight B Z γ r = 0 := by
  rw [relWeight_def, weight_of_not_covers h]
  split_ifs <;> rfl

/-- Restricting a transaction `Z` to a superset `U` of `r.support` preserves `weight`. -/
theorem weight_inter_right [DecidableEq α] {Z U : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hU : r.support ⊆ U) :
    weight (Z ∩ U) γ r = weight Z γ r := by
  simp only [weight_def, PartialImpl.witnesses_inter_right hU,
    PartialImpl.violates_inter_right hU]

/-- Restricting a transaction `Z` to a superset `U` of `r.support ∪ B.biUnion PartialImpl.support`
preserves `relWeight B`. -/
theorem relWeight_inter_right [DecidableEq α] {B : Finset (PartialImpl α)} {Z U : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hr : r.support ⊆ U)
    (hB : B.biUnion PartialImpl.support ⊆ U) :
    relWeight B (Z ∩ U) γ r = relWeight B Z γ r := by
  simp only [relWeight_def, closure_eq_self_inter_right hB, weight_inter_right hr]

/-- For `γ ∈ (0, 1]`, `0 ≤ weight Z γ r` iff `Z` classically satisfies `r`. -/
theorem weight_nonneg_iff [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    0 ≤ weight Z γ r ↔ r.ClassicalSatisfies Z := by
  rw [weight_def, PartialImpl.classicalSatisfies_iff_not_violates]
  split_ifs with hw hv
  · have hnv : ¬ r.Violates Z := (PartialImpl.witnesses_iff_covers_and_not_violates.mp hw).2
    exact ⟨fun _ ↦ hnv, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ (h hv).elim⟩
  · exact ⟨fun _ ↦ hv, fun _ ↦ by linarith⟩

/-- For `γ ∈ (0, 1]` and `B`-closed `Z`, `0 ≤ relWeight B Z γ r` iff `Z` classically satisfies
`r`. -/
theorem relWeight_nonneg_iff [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hZ : closure B Z = Z) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    0 ≤ relWeight B Z γ r ↔ r.ClassicalSatisfies Z := by
  rw [relWeight_of_closed hZ, weight_nonneg_iff hγ₀ hγ₁]

/-- For `γ ∈ [0, 1)`, `0 < weight Z γ r` iff `Z` witnesses `r`. -/
theorem weight_pos_iff [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < weight Z γ r ↔ r.Witnesses Z := by
  rw [weight_def]
  split_ifs with hw hv
  · exact ⟨fun _ ↦ hw, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ (hw h).elim⟩
  · exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ (hw h).elim⟩

/-- For `γ ∈ [0, 1)`, `0 < relWeight B Z γ r` iff `Z` is `B`-closed and witnesses `r`. -/
theorem relWeight_pos_iff [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < relWeight B Z γ r ↔ closure B Z = Z ∧ r.Witnesses Z := by
  rw [relWeight_def]
  split_ifs with hZ
  · simp only [hZ, true_and, weight_pos_iff hγ₀ hγ₁]
  · simp only [lt_irrefl, hZ, false_and]

/-- For `γ ∈ (0, 1]`, `weight Z γ r < 0` iff `Z` violates `r`. -/
theorem weight_neg_iff [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    weight Z γ r < 0 ↔ r.Violates Z := by
  rw [← not_iff_not, not_lt, weight_nonneg_iff hγ₀ hγ₁,
    PartialImpl.classicalSatisfies_iff_not_violates]

/-- For `γ ∈ (0, 1]`, `relWeight B Z γ r < 0` iff `Z` is `B`-closed and violates `r`. -/
theorem relWeight_neg_iff [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    relWeight B Z γ r < 0 ↔ closure B Z = Z ∧ r.Violates Z := by
  rw [relWeight_def]
  split_ifs with hZ
  · simp only [hZ, true_and, weight_neg_iff hγ₀ hγ₁]
  · simp only [lt_irrefl, hZ, false_and]

/-- For `0 ≤ γ`, `-γ ≤ weight Z γ r`. -/
theorem neg_le_weight [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hγ : 0 ≤ γ) :
    -γ ≤ weight Z γ r := by
  rw [weight_def]
  split_ifs <;> linarith

/-- For `0 ≤ γ`, `-γ ≤ relWeight B Z γ r`. -/
theorem neg_le_relWeight [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hγ : 0 ≤ γ) :
    -γ ≤ relWeight B Z γ r := by
  rw [relWeight_def]
  split_ifs
  · exact neg_le_weight hγ
  · linarith

/-- For `γ ≤ 1`, `weight Z γ r ≤ 1 - γ`. -/
theorem weight_le_one_sub [DecidableEq α] {Z : Finset α} {γ : ℝ} {r : PartialImpl α}
    (hγ : γ ≤ 1) :
    weight Z γ r ≤ 1 - γ := by
  rw [weight_def]
  split_ifs <;> linarith

/-- For `γ ≤ 1`, `relWeight B Z γ r ≤ 1 - γ`. -/
theorem relWeight_le_one_sub [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hγ : γ ≤ 1) :
    relWeight B Z γ r ≤ 1 - γ := by
  rw [relWeight_def]
  split_ifs
  · exact weight_le_one_sub hγ
  · linarith

/-- For `γ ∈ [0, 1]`, `|relWeight B Z γ r| ≤ 1`. -/
theorem abs_relWeight_le_one [DecidableEq α] {B : Finset (PartialImpl α)} {Z : Finset α}
    {γ : ℝ} {r : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |relWeight B Z γ r| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [neg_le_relWeight (B := B) (Z := Z) (r := r) hγ₀],
    by linarith [relWeight_le_one_sub (B := B) (Z := Z) (r := r) hγ₁]⟩

/-- The `B`-closed weight of `closure B r.support` for `r` is `1 - γ`. -/
theorem relWeight_closure_support [DecidableEq α] (B : Finset (PartialImpl α)) (γ : ℝ)
    (r : PartialImpl α) :
    relWeight B (closure B r.support) γ r = 1 - γ :=
  relWeight_of_witnesses (closure_idem B r.support)
    (by
      rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
      exact subset_closure B r.support)

/-- If `¬ r.cons ⊆ closure B r.ante`, then `relWeight B (closure B r.ante) γ r = -γ`. -/
theorem relWeight_closure_ante_of_not_cons_subset [DecidableEq α] {B : Finset (PartialImpl α)}
    {γ : ℝ} {r : PartialImpl α} (h : ¬ r.cons ⊆ closure B r.ante) :
    relWeight B (closure B r.ante) γ r = -γ :=
  relWeight_of_violates (closure_idem B r.ante)
    (PartialImpl.violates_iff.mpr ⟨subset_closure B r.ante, h⟩)

/-- At confidence threshold `γ = 0`, every `B`-closed transaction weight is nonnegative. -/
theorem relWeight_zero_nonneg [DecidableEq α] (B : Finset (PartialImpl α)) (Z : Finset α)
    (r : PartialImpl α) :
    0 ≤ relWeight B Z 0 r := by
  rw [relWeight_def, weight_def]
  split_ifs <;> norm_num

end Weight

end Papers.arxiv_1501_04826
