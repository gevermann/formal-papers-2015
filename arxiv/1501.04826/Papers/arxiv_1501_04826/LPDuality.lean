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

public import Papers.arxiv_1501_04826.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative LP Duality, Weight-Sum Algebra, and Proper Dual Solutions

Weight-sum characterization of confidence satisfaction for datasets satisfying background
implications `B`, linear programming duality characterization of relative entailment
`B, Σ ⊨_γ X₀ → Y₀` (and stand-alone entailment `B = ∅`) for `γ ∈ [0, 1]`, dual weight-sum
identities and bounds, and the seven structural properties of proper dual weight solutions at
`γ ∈ (0, 1)`, formalized from Sections 3.2–3.4 of Albert Atserias, José L. Balcázar, and Marie Ely
Piceno, *Relative Entailment Among Probabilistic Implications* (`arXiv:1501.04826v5`, LMCS
15(1:10), 2019).

## Main declarations

- `sum_relWeight_eq_coverCount`, `satisfies_iff_sum_relWeight_nonneg`,
  `satisfies_ofCounts_iff_relWeight`, `satisfies_iff_sum_relWeight_mul_count`: Lemma 3.8,
  weight-sum characterization of confidence satisfaction under `D ⊨ B`.
- `IsRelDualWeightSol`, `IsDualWeightSol`: nonnegative dual weight vectors satisfying Eq. (3.3)
  (and Eq. (3.2) for `B = ∅`).
- `relEntailsOn_iff_exists_isRelDualWeightSol`, `relEntails_iff_exists_isRelDualWeightSol`,
  `relEntailsOn_univ_iff_exists_isRelDualWeightSol`: Theorem 3.7, LP duality characterization of
  relative entailment for `γ ∈ [0, 1]`.
- `entailsOn_iff_exists_isDualWeightSol`, `entails_iff_exists_isDualWeightSol`,
  `entailsOn_univ_iff_exists_isDualWeightSol`: Theorem 3.5, stand-alone (`B = ∅`) LP duality.
- `violatingPremises`, `witnessingPremises`, `coveringPremises` (Definition 3.9) and
  `sum_relWeight_eq_sub_of_closed`, `neg_mul_sum_violating_le_sum_relWeight`,
  `sum_relWeight_eq_witness_sub_mul_covers`, `le_sum_relWeight_of_mem_witnessing`,
  `sum_relWeight_le_of_mem_violating`, `relWeight_sum_properties`: Lemma 3.10 (parts 1–4).
- `relProperEntailsOn_chaos`, `relProperEntails_chaos`, `relProperEntailsOn_univ_chaos`, and
  projections `RelProperEntailsOn.dualWeight_pos`, `.support_subset_closure_biUnion`,
  `.sum_dualWeight_le_one`, `.premise_ante_subset_closure`, `.not_premise_support_subset_closure`,
  `.sum_dualWeight_eq_one`, `.cons_subset_closure_ante_union_cons`: Lemma 3.11.

## Source correspondence

Anchored to `journal_revision_with_bib.tex` (`arXiv:1501.04826v5`):

- Section 3.2 (Theorem 3.5, Eq. (3.2)): `IsDualWeightSol`,
  `entailsOn_iff_exists_isDualWeightSol`, `entails_iff_exists_isDualWeightSol`,
  `entailsOn_univ_iff_exists_isDualWeightSol`.
- Section 3.3 (Theorem 3.7, Eq. (3.3), Lemma 3.8, Definition 3.9, Lemma 3.10):
  `IsRelDualWeightSol`, `relEntailsOn_iff_exists_isRelDualWeightSol`,
  `satisfies_iff_sum_relWeight_mul_count`, `violatingPremises`, `witnessingPremises`,
  `coveringPremises`, `relWeight_sum_properties`.
- Section 3.4 (Lemma 3.11): `relProperEntailsOn_chaos`, `relProperEntails_chaos`,
  `relProperEntailsOn_univ_chaos`.
-/

public section

namespace Papers.arxiv_1501_04826

/-! ### Weight-Sum Characterization of Confidence Satisfaction (Lemma 3.8) -/

section WeightSum

variable {α : Type*}

private lemma sum_map_eq_sum_count [DecidableEq α] (S : Finset (Finset α))
    (D : Multiset (Finset α)) (f : Finset α → ℝ) (hS : ∀ W ∈ D, W ∈ S) :
    (D.map f).sum = ∑ Z ∈ S, f Z * (D.count Z : ℝ) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons W D ih =>
    have hW : W ∈ S := hS W (Multiset.mem_cons_self W D)
    have hD : ∀ X ∈ D, X ∈ S := fun X hX ↦ hS X (Multiset.mem_cons_of_mem hX)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hD]
    have hstep : ∑ Z ∈ S, f Z * (((W ::ₘ D).count Z : ℕ) : ℝ) =
        ∑ Z ∈ S, (f Z * (D.count Z : ℝ) + if Z = W then f Z else 0) := by
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      rw [Multiset.count_cons]
      by_cases hZW : Z = W
      · subst hZW
        simp [mul_add]
      · simp [hZW]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' S W f]
    simp only [hW, ↓reduceIte, add_comm]

/-- The sum of stand-alone transaction weights `weight Z γ r` over all transactions in `D` equals
`coverCount D r.support - γ * coverCount D r.ante`. -/
theorem sum_weight_eq_coverCount [DecidableEq α] (D : Multiset (Finset α)) (γ : ℝ)
    (r : PartialImpl α) :
    (D.map (fun Z ↦ weight Z γ r)).sum =
      (coverCount D r.support : ℝ) - γ * (coverCount D r.ante : ℝ) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons Z D ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, coverCount_cons, coverCount_cons]
    by_cases hcov : r.Covers Z
    · have hante : r.ante ⊆ Z := PartialImpl.covers_iff.mp hcov
      by_cases hvio : r.Violates Z
      · have hw : weight Z γ r = -γ := weight_of_violates hvio
        have hcons : ¬ r.cons ⊆ Z := (PartialImpl.violates_iff.mp hvio).2
        have hsupp : ¬ r.support ⊆ Z := fun h ↦ hcons (r.cons_subset_support.trans h)
        simp only [hw, hante, hsupp, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring
      · have hwit : r.Witnesses Z :=
          PartialImpl.witnesses_iff_covers_and_not_violates.mpr ⟨hcov, hvio⟩
        have hw : weight Z γ r = 1 - γ := weight_of_witnesses hwit
        have hcons : r.cons ⊆ Z := (PartialImpl.witnesses_iff.mp hwit).2
        have hsupp : r.support ⊆ Z := by
          rw [PartialImpl.support_def]
          exact Finset.union_subset hante hcons
        simp only [hw, hante, hsupp, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
    · have hw : weight Z γ r = 0 := weight_of_not_covers hcov
      have hante : ¬ r.ante ⊆ Z := PartialImpl.covers_iff.not.mp hcov
      have hsupp : ¬ r.support ⊆ Z := fun h ↦ hante (r.ante_subset_support.trans h)
      simp only [hw, hante, hsupp, ↓reduceIte, add_zero]
      ring

/-- For a dataset `D` satisfying `B`, the sum of `B`-closed weights `relWeight B Z γ r` over `D`
equals `coverCount D r.support - γ * coverCount D r.ante`. -/
theorem sum_relWeight_eq_coverCount [DecidableEq α] {B : Finset (PartialImpl α)}
    {D : Multiset (Finset α)} (hD : DatasetSatisfiesClassical B D) (γ : ℝ) (r : PartialImpl α) :
    (D.map (fun Z ↦ relWeight B Z γ r)).sum =
      (coverCount D r.support : ℝ) - γ * (coverCount D r.ante : ℝ) := by
  have hcongr : D.map (fun Z ↦ relWeight B Z γ r) = D.map (fun Z ↦ weight Z γ r) :=
    Multiset.map_congr rfl fun Z hZ ↦
      relWeight_of_closed (datasetSatisfiesClassical_iff_forall_closure_eq.mp hD Z hZ)
  rw [hcongr, sum_weight_eq_coverCount]

/-- **Lemma 3.8 (multiset form)**: a dataset `D` satisfying `B` satisfies `r` at confidence
threshold `γ` iff the sum of `relWeight B Z γ r` over `D` is nonnegative. -/
theorem satisfies_iff_sum_relWeight_nonneg [DecidableEq α] {B : Finset (PartialImpl α)}
    {D : Multiset (Finset α)} (hD : DatasetSatisfiesClassical B D) {γ : ℝ} {r : PartialImpl α} :
    r.Satisfies D γ ↔ 0 ≤ (D.map (fun Z ↦ relWeight B Z γ r)).sum := by
  rw [PartialImpl.satisfies_iff_mul_le, sum_relWeight_eq_coverCount hD, sub_nonneg]

/-- Stand-alone (`B = ∅`) weight-sum satisfaction equivalence. -/
theorem satisfies_iff_sum_weight_nonneg [DecidableEq α] {D : Multiset (Finset α)} {γ : ℝ}
    {r : PartialImpl α} :
    r.Satisfies D γ ↔ 0 ≤ (D.map (fun Z ↦ weight Z γ r)).sum := by
  simpa only [relWeight_empty_background] using
    satisfies_iff_sum_relWeight_nonneg (B := ∅) (datasetSatisfiesClassical_empty D) (γ := γ)
      (r := r)

/-- For a dataset `ofCounts S m` supported on `B`-closed transactions, confidence satisfaction is
equivalent to `0 ≤ ∑ Z ∈ S, relWeight B Z γ r * m Z`. -/
theorem satisfies_ofCounts_iff_relWeight [DecidableEq α] {B : Finset (PartialImpl α)}
    {S : Finset (Finset α)} {m : Finset α → ℕ}
    (hS : ∀ Z ∈ S, m Z ≠ 0 → closure B Z = Z) {γ : ℝ} {r : PartialImpl α} :
    r.Satisfies (ofCounts S m) γ ↔ 0 ≤ ∑ Z ∈ S, relWeight B Z γ r * (m Z : ℝ) := by
  have hD : DatasetSatisfiesClassical B (ofCounts S m) := by
    rw [datasetSatisfiesClassical_iff_forall_closure_eq]
    intro Z hZ
    obtain ⟨hZS, hm⟩ := mem_ofCounts_iff.mp hZ
    exact hS Z hZS hm
  rw [satisfies_iff_sum_relWeight_nonneg hD, map_ofCounts_sum]

/-- **Lemma 3.8 (`lm:satisfies`, finite attribute type)**: over a finite attribute type `α`, for
any dataset `D` satisfying `B`, `r.Satisfies D γ` holds iff
`0 ≤ ∑ Z : Finset α, relWeight B Z γ r * (D.count Z : ℝ)`. -/
theorem satisfies_iff_sum_relWeight_mul_count [Fintype α] [DecidableEq α]
    {B : Finset (PartialImpl α)} {D : Multiset (Finset α)} (hD : DatasetSatisfiesClassical B D)
    {γ : ℝ} {r : PartialImpl α} :
    r.Satisfies D γ ↔ 0 ≤ ∑ Z : Finset α, relWeight B Z γ r * (D.count Z : ℝ) := by
  have hD_eq : D = ofCounts Finset.univ D.count := (dataSetEquivFun.left_inv D).symm
  have hclosed : ∀ Z ∈ (Finset.univ : Finset (Finset α)), D.count Z ≠ 0 → closure B Z = Z := by
    intro Z _ hne
    exact datasetSatisfiesClassical_iff_forall_closure_eq.mp hD Z (Multiset.count_ne_zero.mp hne)
  conv_lhs => rw [hD_eq, satisfies_ofCounts_iff_relWeight hclosed]

/-- Stand-alone (`B = ∅`) finite-attribute version of Lemma 3.8. -/
theorem satisfies_iff_sum_weight_mul_count [Fintype α] [DecidableEq α] {D : Multiset (Finset α)}
    {γ : ℝ} {r : PartialImpl α} :
    r.Satisfies D γ ↔ 0 ≤ ∑ Z : Finset α, weight Z γ r * (D.count Z : ℝ) := by
  simpa only [relWeight_empty_background] using
    satisfies_iff_sum_relWeight_mul_count (B := ∅) (datasetSatisfiesClassical_empty D) (γ := γ)
      (r := r)

end WeightSum

/-! ### Relative Dual Weight Solutions -/

section DualWeightSol

variable {α : Type*}

/-- A dual weight solution for `(B, p, L)` at threshold `γ` toward `r₀` (Eq. (3.3)): a nonnegative
multiplier vector `lam` on `L` such that
`∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀` for every transaction `Z`. -/
@[expose]
def IsRelDualWeightSol [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) (lam : ι → ℝ) : Prop :=
  (∀ i ∈ L, 0 ≤ lam i) ∧
    ∀ Z : Finset α, ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀

/-- Definitional unfolding of `IsRelDualWeightSol`. -/
theorem isRelDualWeightSol_def [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (r₀ : PartialImpl α) (lam : ι → ℝ) :
    IsRelDualWeightSol B p L γ r₀ lam =
      ((∀ i ∈ L, 0 ≤ lam i) ∧
        ∀ Z : Finset α, ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀) := rfl

/-- Logical equivalence for `IsRelDualWeightSol`. -/
theorem isRelDualWeightSol_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ} :
    IsRelDualWeightSol B p L γ r₀ lam ↔
      (∀ i ∈ L, 0 ≤ lam i) ∧
        ∀ Z : Finset α, ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀ := Iff.rfl

/-- Stand-alone (`B = ∅`) dual weight solution (Eq. (3.2)). -/
@[expose]
def IsDualWeightSol [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (γ : ℝ) (r₀ : PartialImpl α) (lam : ι → ℝ) : Prop :=
  IsRelDualWeightSol ∅ p L γ r₀ lam

/-- Definitional unfolding of `IsDualWeightSol`. -/
theorem isDualWeightSol_def [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (γ : ℝ) (r₀ : PartialImpl α) (lam : ι → ℝ) :
    IsDualWeightSol p L γ r₀ lam = IsRelDualWeightSol ∅ p L γ r₀ lam := rfl

/-- Logical equivalence for `IsDualWeightSol`. -/
theorem isDualWeightSol_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ} :
    IsDualWeightSol p L γ r₀ lam ↔
      (∀ i ∈ L, 0 ≤ lam i) ∧
        ∀ Z : Finset α, ∑ i ∈ L, lam i * weight Z γ (p i) ≤ weight Z γ r₀ := by
  simp only [IsDualWeightSol, isRelDualWeightSol_iff, relWeight_empty_background]

/-- Every index in `L` receives a nonnegative multiplier in a relative dual weight solution. -/
theorem IsRelDualWeightSol.nonneg [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ}
    (h : IsRelDualWeightSol B p L γ r₀ lam) {i : ι} (hi : i ∈ L) :
    0 ≤ lam i := h.1 i hi

/-- Pointwise transaction-weight inequality satisfied by a relative dual weight solution. -/
theorem IsRelDualWeightSol.le_relWeight [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ}
    (h : IsRelDualWeightSol B p L γ r₀ lam) (Z : Finset α) :
    ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀ := h.2 Z

/-- Pointwise transaction-weight inequality for a stand-alone dual weight solution. -/
theorem IsDualWeightSol.le_weight [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ}
    (h : IsDualWeightSol p L γ r₀ lam) (Z : Finset α) :
    ∑ i ∈ L, lam i * weight Z γ (p i) ≤ weight Z γ r₀ :=
  (isDualWeightSol_iff.mp h).2 Z

/-- Removing an index `i` with zero multiplier `lam i = 0` preserves `IsRelDualWeightSol`. -/
theorem isRelDualWeightSol_erase_of_eq_zero [DecidableEq α] {ι : Type*} [DecidableEq ι]
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (h : IsRelDualWeightSol B p L γ r₀ lam)
    {i : ι} (hi : lam i = 0) :
    IsRelDualWeightSol B p (L.erase i) γ r₀ lam := by
  refine ⟨fun j hj ↦ h.nonneg (Finset.mem_of_mem_erase hj), fun Z ↦ ?_⟩
  by_cases him : i ∈ L
  · have hsum : ∑ j ∈ L.erase i, lam j * relWeight B Z γ (p j) =
        ∑ j ∈ L, lam j * relWeight B Z γ (p j) := by
      rw [← Finset.add_sum_erase L (fun j ↦ lam j * relWeight B Z γ (p j)) him,
        hi, zero_mul, zero_add]
    rw [hsum]
    exact h.le_relWeight Z
  · rw [Finset.erase_eq_of_notMem him]
    exact h.le_relWeight Z

/-- Checking the relative dual inequalities over all `Z : Finset α` reduces to checking `B`-closed
subsets of the combined attribute support `U`. -/
theorem isRelDualWeightSol_closed_powerset_iff [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} :
    IsRelDualWeightSol B p L γ r₀ lam ↔
      (∀ i ∈ L, 0 ≤ lam i) ∧
        ∀ Z ∈ (r₀.support ∪ L.biUnion (fun i ↦ (p i).support) ∪
          B.biUnion PartialImpl.support).powerset.filter (fun Z ↦ closure B Z = Z),
          ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ relWeight B Z γ r₀ := by
  let U : Finset α := r₀.support ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support
  have hB : B.biUnion PartialImpl.support ⊆ U := Finset.subset_union_right
  have hr₀ : r₀.support ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hp : ∀ i ∈ L, (p i).support ⊆ U := fun i hi ↦
    ((Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) hi).trans
      Finset.subset_union_right).trans Finset.subset_union_left
  rw [isRelDualWeightSol_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Z _ ↦ h Z, fun h Z ↦ ?_⟩
  by_cases hcl : closure B Z = Z
  · have hZU_cl : closure B (Z ∩ U) = Z ∩ U := (closure_eq_self_inter_right hB).mpr hcl
    have hZU_mem : Z ∩ U ∈ U.powerset.filter (fun W ↦ closure B W = W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hZU_cl⟩
    have hsum : ∑ i ∈ L, lam i * relWeight B (Z ∩ U) γ (p i) =
        ∑ i ∈ L, lam i * relWeight B Z γ (p i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [relWeight_inter_right (hp i hi) hB]
    have hle := h (Z ∩ U) hZU_mem
    rwa [hsum, relWeight_inter_right hr₀ hB] at hle
  · rw [relWeight_of_not_closed hcl]
    have hzero : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [relWeight_of_not_closed hcl, mul_zero]
    rw [hzero]

end DualWeightSol

/-! ### Self-Contained Finite Farkas Lemma via Mathlib Conic Separation -/

section FiniteFarkas

private def fgCone {M T : Type*} [Fintype M] (v : M → (T → ℝ)) : Set (T → ℝ) :=
  {w | ∃ y : M → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j : M, y j • v j = w}

private lemma fgCone_exists_linearIndependent {M T : Type*} [Fintype M]
    (v : M → (T → ℝ)) {w : T → ℝ} (hw : w ∈ fgCone v) :
    ∃ S : Finset M, LinearIndependent ℝ (fun j : ↥S ↦ v j.1) ∧
      ∃ y : ↥S → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j : ↥S, y j • v j.1 = w := by
  classical
  obtain ⟨y₀, hy₀_nn, hy₀_eq⟩ := hw
  suffices hgen : ∀ n : ℕ, ∀ S : Finset M, S.card ≤ n →
      ∀ y : M → ℝ, (∀ j ∈ S, 0 ≤ y j) → ∑ j ∈ S, y j • v j = w →
      ∃ S' : Finset M, LinearIndependent ℝ (fun j : ↥S' ↦ v j.1) ∧
        ∃ y' : ↥S' → ℝ, (∀ j, 0 ≤ y' j) ∧ ∑ j : ↥S', y' j • v j.1 = w by
    exact hgen (Finset.univ : Finset M).card Finset.univ le_rfl y₀ (fun j _ ↦ hy₀_nn j) hy₀_eq
  intro n
  induction n with
  | zero =>
    intro S hS y _ hy_eq
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    refine ⟨∅, linearIndependent_empty_type,
      fun j ↦ (Finset.notMem_empty j.1 j.2).elim,
      fun j ↦ (Finset.notMem_empty j.1 j.2).elim, ?_⟩
    rw [Fintype.sum_empty]
    simpa only [Finset.sum_empty] using hy_eq
  | succ n ih =>
    intro S hS y hy_nn hy_eq
    by_cases hzero : ∃ j ∈ S, y j = 0
    · obtain ⟨j₀, hj₀S, hj₀⟩ := hzero
      have hcard : (S.erase j₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hj₀S]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j₀, hj₀S⟩
        omega
      have hsum' : ∑ j ∈ S.erase j₀, y j • v j = w := by
        rw [← Finset.add_sum_erase S (fun j ↦ y j • v j) hj₀S, hj₀, zero_smul, zero_add] at hy_eq
        exact hy_eq
      exact ih (S.erase j₀) hcard y (fun j hj ↦ hy_nn j (Finset.mem_of_mem_erase hj)) hsum'
    · push Not at hzero
      have hy_pos : ∀ j ∈ S, 0 < y j :=
        fun j hj ↦ lt_of_le_of_ne (hy_nn j hj) (Ne.symm (hzero j hj))
      by_cases hli : LinearIndependent ℝ (fun j : ↥S ↦ v j.1)
      · refine ⟨S, hli, fun j ↦ y j.1, fun j ↦ hy_nn j.1 j.2, ?_⟩
        rw [Finset.sum_coe_sort S (fun j ↦ y j • v j)]
        exact hy_eq
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨c₀, hc₀_sum, j₁, hj₁_ne⟩ := hli
        let c : ↥S → ℝ := if 0 < c₀ j₁ then c₀ else -c₀
        have hc_sum : ∑ j : ↥S, c j • v j.1 = 0 := by
          dsimp only [c]
          split_ifs
          · exact hc₀_sum
          · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc₀_sum, neg_zero]
        have hex_pos : ∃ j : ↥S, 0 < c j := by
          dsimp only [c]
          split_ifs with hpos
          · exact ⟨j₁, hpos⟩
          · refine ⟨j₁, ?_⟩
            have hlt : c₀ j₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₁_ne
            simp only [Pi.neg_apply]
            linarith
        let P : Finset ↥S := Finset.univ.filter (fun j ↦ 0 < c j)
        have hPne : P.Nonempty := by
          obtain ⟨j, hj⟩ := hex_pos
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        obtain ⟨jstar, hjstarP, hjstar_min⟩ :=
          Finset.exists_min_image P (fun j ↦ y j.1 / c j) hPne
        have hcstar_pos : 0 < c jstar := (Finset.mem_filter.mp hjstarP).2
        let t : ℝ := y jstar.1 / c jstar
        let y' : M → ℝ := fun j ↦ if h : j ∈ S then y j - t * c ⟨j, h⟩ else 0
        have hy'_nn : ∀ j ∈ S, 0 ≤ y' j := fun j hj ↦ by
          dsimp only [y']
          simp only [hj, ↓reduceDIte]
          by_cases hcj : 0 < c ⟨j, hj⟩
          · have hmin := hjstar_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)
            have hmul : t * c ⟨j, hj⟩ ≤ y j := (le_div_iff₀ hcj).mp hmin
            linarith
          · have hyj : 0 ≤ y j := hy_nn j hj
            have hcj_le : c ⟨j, hj⟩ ≤ 0 := not_lt.mp hcj
            have ht_pos : 0 < t := div_pos (hy_pos jstar.1 jstar.2) hcstar_pos
            nlinarith
        have hy'_zero : y' jstar.1 = 0 := by
          dsimp only [y', t]
          simp only [jstar.2, ↓reduceDIte]
          rw [div_mul_cancel₀ _ hcstar_pos.ne', sub_self]
        have hsum_y' : ∑ j ∈ S, y' j • v j = w := by
          have h1 : ∑ j ∈ S, y' j • v j =
              ∑ j : ↥S, (y j.1 - t * c j) • v j.1 := by
            rw [← Finset.sum_coe_sort S (fun j ↦ y' j • v j)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [y', j.2, ↓reduceDIte]
          rw [h1]
          have h2 : ∑ j : ↥S, (y j.1 - t * c j) • v j.1 =
              (∑ j : ↥S, y j.1 • v j.1) - t • ∑ j : ↥S, c j • v j.1 := by
            simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
          rw [h2, hc_sum, smul_zero, sub_zero, Finset.sum_coe_sort S (fun j ↦ y j • v j), hy_eq]
        have hcard : (S.erase jstar.1).card ≤ n := by
          rw [Finset.card_erase_of_mem jstar.2]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨jstar.1, jstar.2⟩
          omega
        have hsum_erase : ∑ j ∈ S.erase jstar.1, y' j • v j = w := by
          rw [← Finset.add_sum_erase S (fun j ↦ y' j • v j) jstar.2, hy'_zero,
            zero_smul, zero_add] at hsum_y'
          exact hsum_y'
        exact ih (S.erase jstar.1) hcard y'
          (fun j hj ↦ hy'_nn j (Finset.mem_of_mem_erase hj)) hsum_erase

private lemma isClosed_fgCone {M T : Type*} [Fintype M] [Finite T]
    (v : M → (T → ℝ)) :
    IsClosed (fgCone v) := by
  classical
  let indSets : Finset (Finset M) :=
    Finset.univ.filter (fun S ↦ LinearIndependent ℝ (fun j : ↥S ↦ v j.1))
  have hunion : fgCone v =
      ⋃ S ∈ indSets, {w : T → ℝ | ∃ y : ↥S → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j : ↥S, y j • v j.1 = w} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      indSets]
    constructor
    · intro hw
      obtain ⟨S, hli, y, hy_nn, hy_eq⟩ := fgCone_exists_linearIndependent v hw
      exact ⟨S, hli, y, hy_nn, hy_eq⟩
    · rintro ⟨S, _, y, hy_nn, hy_eq⟩
      refine ⟨fun j ↦ if h : j ∈ S then y ⟨j, h⟩ else 0, fun j ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · exact hy_nn ⟨j, hj⟩
        · exact le_rfl
      · dsimp only
        rw [← hy_eq]
        have hsupp : ∑ j : M, (if h : j ∈ S then y ⟨j, h⟩ else 0) • v j =
            ∑ j ∈ S, (if h : j ∈ S then y ⟨j, h⟩ else 0) • v j := by
          refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
          intro j _ hjS
          simp [hjS]
        rw [hsupp, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [j.2, ↓reduceDIte]
  rw [hunion]
  refine Set.Finite.isClosed_biUnion indSets.finite_toSet fun S hS ↦ ?_
  have hli : LinearIndependent ℝ (fun j : ↥S ↦ v j.1) := (Finset.mem_filter.mp hS).2
  let L : (↥S → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun y ↦ ∑ j : ↥S, y j • v j.1
      map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have h0 : ∑ j : ↥S, y j • v j.1 = 0 := hy
    funext j
    exact Fintype.linearIndependent_iff.mp hli y h0 j
  let e : (↥S → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hinj).toContinuousLinearEquiv
  have hset : {w : T → ℝ | ∃ y : ↥S → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j : ↥S, y j • v j.1 = w} =
      Subtype.val '' (e '' {y : ↥S → ℝ | ∀ j, 0 ≤ y j}) := by
    ext w
    constructor
    · rintro ⟨y, hy_nn, hy_eq⟩
      refine ⟨e y, ⟨y, hy_nn, rfl⟩, ?_⟩
      exact hy_eq
    · rintro ⟨⟨w', hw'⟩, ⟨y, hy_nn, hy_eq⟩, rfl⟩
      refine ⟨y, hy_nn, ?_⟩
      have := congrArg Subtype.val hy_eq
      exact this
  rw [hset]
  have horth_closed : IsClosed {y : ↥S → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : ↥S → ℝ | ∀ j, 0 ≤ y j} = ⋂ j : ↥S, {y : ↥S → ℝ | 0 ≤ y j} := by ext y; simp
    rw [this]
    exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)
  have himg_closed : IsClosed (e '' {y : ↥S → ℝ | ∀ j, 0 ≤ y j}) :=
    e.toHomeomorph.isClosedEmbedding.isClosedMap _ horth_closed
  have hrange_closed : IsClosed (LinearMap.range L : Set (T → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range L)
  exact hrange_closed.isClosedEmbedding_subtypeVal.isClosedMap _ himg_closed

private lemma farkas_ineq {I T : Type*} [Fintype I] [Fintype T]
    (A : I → T → ℝ) (c : T → ℝ)
    (h : ∀ x : T → ℝ, (∀ t, 0 ≤ x t) → (∀ i, 0 ≤ ∑ t, A i t * x t) → 0 ≤ ∑ t, c t * x t) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ t, ∑ i, y i * A i t ≤ c t := by
  classical
  let v : I ⊕ T → (T → ℝ) := Sum.elim A (fun t₀ ↦ Pi.single t₀ (1 : ℝ))
  let C : ProperCone ℝ (T → ℝ) :=
    { carrier := fgCone v
      add_mem' := by
        intro _ _ ha hb
        rcases ha with ⟨y₁, hy₁, rfl⟩
        rcases hb with ⟨y₂, hy₂, rfl⟩
        refine ⟨y₁ + y₂, fun j ↦ add_nonneg (hy₁ j) (hy₂ j), ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      smul_mem' := by
        intro r _ hx
        rcases hx with ⟨y, hy, rfl⟩
        refine ⟨fun j ↦ (r : ℝ) * y j, fun j ↦ mul_nonneg r.2 (hy j), ?_⟩
        change ∑ j, ((r : ℝ) * y j) • v j = (r : ℝ) • ∑ j, y j • v j
        simp only [Finset.smul_sum, mul_smul]
      zero_mem' := ⟨0, fun _ ↦ le_rfl, by simp⟩
      isClosed' := isClosed_fgCone v }
  have hc_mem : c ∈ (C : Set (T → ℝ)) := by
    by_contra hc_nmem
    obtain ⟨f, hf_nn, hf_neg⟩ := C.hyperplane_separation_point hc_nmem
    let x : T → ℝ := fun t ↦ f (Pi.single t 1)
    have hf_eq : ∀ w : T → ℝ, f w = ∑ t : T, w t * x t := fun w ↦ by
      have hw : w = ∑ t : T, w t • Pi.single t (1 : ℝ) := by
        funext t
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hx_nn : ∀ t : T, 0 ≤ x t := fun t ↦ by
      have hv_mem : Pi.single t (1 : ℝ) ∈ (C : Set (T → ℝ)) := by
        refine ⟨Pi.single (Sum.inr t) 1, fun j ↦ ?_, ?_⟩
        · by_cases hj : j = Sum.inr t <;> simp [hj]
        · simp [v, Pi.single_apply]
      exact hf_nn _ hv_mem
    have hAx_nn : ∀ i : I, 0 ≤ ∑ t : T, A i t * x t := fun i ↦ by
      have hv_mem : A i ∈ (C : Set (T → ℝ)) := by
        refine ⟨Pi.single (Sum.inl i) 1, fun j ↦ ?_, ?_⟩
        · by_cases hj : j = Sum.inl i <;> simp [hj]
        · simp [v, Pi.single_apply]
      rw [← hf_eq (A i)]
      exact hf_nn _ hv_mem
    have hcx_nn : 0 ≤ ∑ t : T, c t * x t := h x hx_nn hAx_nn
    rw [hf_eq c] at hf_neg
    linarith
  obtain ⟨y, hy_nn, hy_eq⟩ := hc_mem
  refine ⟨fun i ↦ y (Sum.inl i), fun i ↦ hy_nn (Sum.inl i), fun t ↦ ?_⟩
  have ht := congrFun hy_eq t
  rw [Fintype.sum_sum_type] at ht
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
    Sum.elim_inl, Sum.elim_inr] at ht
  have hs_eq : ∑ t₀ : T, y (Sum.inr t₀) * (Pi.single t₀ (1 : ℝ) : T → ℝ) t = y (Sum.inr t) := by
    have : ∀ t₀ : T, y (Sum.inr t₀) * (Pi.single t₀ (1 : ℝ) : T → ℝ) t =
        if t₀ = t then y (Sum.inr t₀) else 0 := fun t₀ ↦ by
      by_cases h0 : t₀ = t
      · subst h0; simp
      · simp [h0]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hs_eq] at ht
  have hs_nn : 0 ≤ y (Sum.inr t) := hy_nn (Sum.inr t)
  linarith

end FiniteFarkas

/-! ### LP Duality Characterization of Relative and Stand-Alone Entailment (Theorems 3.7 & 3.5) -/

section MainLP

variable {α : Type*}

private lemma sum_finset_mul_multiset_sum {ι β : Type*} (L : Finset ι) (D : Multiset β)
    (lam : ι → ℝ) (w : β → ι → ℝ) :
    ∑ i ∈ L, lam i * (D.map (fun Z ↦ w Z i)).sum =
      (D.map (fun Z ↦ ∑ i ∈ L, lam i * w Z i)).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons Z D ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib, ih]

private lemma multiset_map_sum_le {β : Type*} (D : Multiset β) {f g : β → ℝ}
    (h : ∀ Z, f Z ≤ g Z) :
    (D.map f).sum ≤ (D.map g).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons Z D ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h Z) ih

/-- Soundness of relative dual weight solutions: the existence of a dual weight solution for
`(B, p, L)` at any real threshold `γ` implies `RelEntailsOn B p L γ r₀`. -/
theorem IsRelDualWeightSol.relEntailsOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hsol : IsRelDualWeightSol B p L γ r₀ lam) :
    RelEntailsOn B p L γ r₀ := by
  rw [relEntailsOn_iff]
  intro D hB hD
  rw [satisfies_iff_sum_relWeight_nonneg hB]
  have h1 : 0 ≤ ∑ i ∈ L, lam i * (D.map (fun Z ↦ relWeight B Z γ (p i))).sum :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hsol.nonneg hi) ((satisfies_iff_sum_relWeight_nonneg hB).mp (hD i hi))
  rw [sum_finset_mul_multiset_sum] at h1
  exact h1.trans (multiset_map_sum_le D fun Z ↦ hsol.le_relWeight Z)

/-- Soundness of stand-alone dual weight solutions (`B = ∅`). -/
theorem IsDualWeightSol.entailsOn [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α}
    {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ}
    (hsol : IsDualWeightSol p L γ r₀ lam) :
    EntailsOn p L γ r₀ :=
  IsRelDualWeightSol.relEntailsOn hsol

private lemma relEntailsOn_zero_dual [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (r₀ : PartialImpl α) :
    ∃ lam : ι → ℝ, IsRelDualWeightSol B p L 0 r₀ lam :=
  ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, fun Z ↦ by
    simpa only [zero_mul, Finset.sum_const_zero] using relWeight_zero_nonneg B Z r₀⟩

private lemma relEntailsOn_one_dual [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {r₀ : PartialImpl α}
    (hEnt : RelEntailsOn B p L 1 r₀) :
    ∃ lam : ι → ℝ, IsRelDualWeightSol B p L 1 r₀ lam := by
  classical
  have hclass : ClassicalEntails (B ∪ L.image p) r₀ :=
    relEntailsOn_one_iff_classicalEntails.mp hEnt
  refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun Z ↦ ?_⟩
  by_cases hcl : closure B Z = Z
  · have hB_sat : ∀ b ∈ B, b.ClassicalSatisfies Z := closure_eq_self_iff.mp hcl
    have hnonpos : ∀ j : ι, relWeight B Z 1 (p j) ≤ 0 := fun j ↦ by
      simpa only [sub_self] using relWeight_le_one_sub (B := B) (Z := Z) (r := p j) le_rfl
    by_cases hvio : r₀.Violates Z
    · have hnc : ¬ r₀.ClassicalSatisfies Z := by
        rw [PartialImpl.classicalSatisfies_iff_not_violates, not_not]
        exact hvio
      have hex : ∃ i ∈ L, ¬ (p i).ClassicalSatisfies Z := by
        by_contra hall
        push Not at hall
        refine hnc (classicalEntails_iff.mp hclass Z fun r hr ↦ ?_)
        rcases Finset.mem_union.mp hr with hrB | hrImg
        · exact hB_sat r hrB
        · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.mp hrImg
          exact hall i hiL
      obtain ⟨i, hiL, hni⟩ := hex
      have hvi : (p i).Violates Z := by
        rwa [PartialImpl.classicalSatisfies_iff_not_violates, not_not] at hni
      have hsum_erase : ∑ j ∈ L.erase i, (1 : ℝ) * relWeight B Z 1 (p j) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by simpa only [one_mul] using hnonpos j
      calc
        ∑ j ∈ L, (1 : ℝ) * relWeight B Z 1 (p j)
            = (1 : ℝ) * relWeight B Z 1 (p i) +
                ∑ j ∈ L.erase i, (1 : ℝ) * relWeight B Z 1 (p j) :=
          (Finset.add_sum_erase L (fun j ↦ (1 : ℝ) * relWeight B Z 1 (p j)) hiL).symm
        _ ≤ -1 + 0 := add_le_add (by rw [one_mul, relWeight_of_violates hcl hvi]) hsum_erase
        _ = relWeight B Z 1 r₀ := by rw [add_zero, relWeight_of_violates hcl hvio]
    · have hr₀_nn : 0 ≤ relWeight B Z 1 r₀ :=
        (relWeight_nonneg_iff hcl zero_lt_one le_rfl).mpr
          (PartialImpl.classicalSatisfies_iff_not_violates.mpr hvio)
      have hsum_nonpos : ∑ i ∈ L, (1 : ℝ) * relWeight B Z 1 (p i) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by simpa only [one_mul] using hnonpos j
      exact hsum_nonpos.trans hr₀_nn
  · rw [relWeight_of_not_closed hcl]
    have hzero : ∑ i ∈ L, (1 : ℝ) * relWeight B Z 1 (p i) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [relWeight_of_not_closed hcl, mul_zero]
    rw [hzero]

private lemma lp_primal_nonneg_of_relEntailsOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hEnt : RelEntailsOn B p L γ r₀) :
    let U := r₀.support ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support
    let S := U.powerset.filter (fun Z ↦ closure B Z = Z)
    ∀ x : ↥S → ℝ, (∀ Z, 0 ≤ x Z) →
      (∀ i : ↥L, 0 ≤ ∑ Z : ↥S, relWeight B Z.1 γ (p i.1) * x Z) →
      0 ≤ ∑ Z : ↥S, relWeight B Z.1 γ r₀ * x Z := by
  classical
  intro U S x hx_nn hAx_nn
  by_contra hneg
  push Not at hneg
  have hB_U : B.biUnion PartialImpl.support ⊆ U := Finset.subset_union_right
  have hU_cl : closure B U = U := closure_eq_self_of_biUnion_support_subset hB_U
  let Zstar : ↥S := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hU_cl⟩⟩
  have hU_r₀ : r₀.Witnesses U := by
    rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hU_p : ∀ i : ↥L, (p i.1).Witnesses U := fun i ↦ by
    rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
    exact ((Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) i.2).trans
      Finset.subset_union_right).trans Finset.subset_union_left
  have hc_star : relWeight B Zstar.1 γ r₀ = 1 - γ := relWeight_of_witnesses hU_cl hU_r₀
  have hA_star : ∀ i : ↥L, relWeight B Zstar.1 γ (p i.1) = 1 - γ :=
    fun i ↦ relWeight_of_witnesses hU_cl (hU_p i)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let cx : ℝ := ∑ Z : ↥S, relWeight B Z.1 γ r₀ * x Z
  let δ : ℝ := -cx / (2 * (1 - γ))
  have hδ : 0 < δ := div_pos (neg_pos.mpr hneg) (mul_pos zero_lt_two h1γ)
  have hδ_mul : δ * (1 - γ) = -cx / 2 := by
    dsimp only [δ]
    field_simp [h1γ.ne']
  let x' : ↥S → ℝ := fun Z ↦ if Z = Zstar then x Z + δ else x Z
  have hx'_nn : ∀ Z, 0 ≤ x' Z := fun Z ↦ by
    dsimp only [x']
    split_ifs
    · linarith [hx_nn Z]
    · exact hx_nn Z
  have hcx' : ∑ Z : ↥S, relWeight B Z.1 γ r₀ * x' Z = cx / 2 := by
    have hsplit : ∑ Z : ↥S, relWeight B Z.1 γ r₀ * x' Z =
        ∑ Z : ↥S, (relWeight B Z.1 γ r₀ * x Z +
          if Z = Zstar then relWeight B Z.1 γ r₀ * δ else 0) :=
      Finset.sum_congr rfl fun Z _ ↦ by dsimp only [x']; split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hc_star]
    linarith [hδ_mul]
  have hAx' : ∀ i : ↥L, δ * (1 - γ) ≤ ∑ Z : ↥S, relWeight B Z.1 γ (p i.1) * x' Z := fun i ↦ by
    have hsplit : ∑ Z : ↥S, relWeight B Z.1 γ (p i.1) * x' Z =
        ∑ Z : ↥S, (relWeight B Z.1 γ (p i.1) * x Z +
          if Z = Zstar then relWeight B Z.1 γ (p i.1) * δ else 0) :=
      Finset.sum_congr rfl fun Z _ ↦ by dsimp only [x']; split_ifs <;> ring
    have heq : ∑ Z : ↥S, relWeight B Z.1 γ (p i.1) * x' Z =
        (∑ Z : ↥S, relWeight B Z.1 γ (p i.1) * x Z) + (1 - γ) * δ := by
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hA_star i]
    linarith [hAx_nn i, heq]
  let cx' : ℝ := ∑ Z : ↥S, relWeight B Z.1 γ r₀ * x' Z
  have hM : 0 < min (-cx') (δ * (1 - γ)) := lt_min (by linarith [hcx']) (mul_pos hδ h1γ)
  let M : ℝ := min (-cx') (δ * (1 - γ))
  let η : ℝ := M / ((Fintype.card ↥S : ℝ) + 1)
  have hden_pos : (0 : ℝ) < (Fintype.card ↥S : ℝ) + 1 := by positivity
  have hη_pos : 0 < η := div_pos hM hden_pos
  have hcard_η : (Fintype.card ↥S : ℝ) * η < M := by
    have hmul : ((Fintype.card ↥S : ℝ) + 1) * η = M := mul_div_cancel₀ M hden_pos.ne'
    linarith
  have hrat : ∀ Z : ↥S, ∃ q : ℚ, x' Z < (q : ℝ) ∧ (q : ℝ) < x' Z + η :=
    fun Z ↦ exists_rat_btwn (lt_add_of_pos_right (x' Z) hη_pos)
  choose q hq_lo hq_hi using hrat
  let N : ℕ := ∏ Z : ↥S, (q Z).den
  have hN_pos : 0 < N := Finset.prod_pos fun Z _ ↦ (q Z).pos
  let k : ↥S → ℕ := fun Z ↦ (q Z).num.toNat * (N / (q Z).den)
  have hk_eq : ∀ Z : ↥S, (k Z : ℝ) = (N : ℝ) * (q Z : ℝ) := fun Z ↦ by
    have hq_nn : (0 : ℚ) ≤ q Z := Rat.cast_nonneg.mp ((hx'_nn Z).trans (hq_lo Z).le)
    have hdvd : (q Z).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ Z)
    have hNdiv : ((N / (q Z).den : ℕ) : ℝ) * ((q Z).den : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnum : ((q Z).num.toNat : ℝ) = ((q Z).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq_nn)
    have hqden : (q Z : ℝ) * ((q Z).den : ℝ) = ((q Z).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (q := q Z)
    have hden_ne : ((q Z).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q Z).den_nz
    apply mul_right_cancel₀ hden_ne
    calc
      (k Z : ℝ) * ((q Z).den : ℝ)
          = ((q Z).num.toNat : ℝ) * (((N / (q Z).den : ℕ) : ℝ) * ((q Z).den : ℝ)) := by
        dsimp only [k]; push_cast; ring
      _ = ((q Z).num : ℝ) * (N : ℝ) := by rw [hnum, hNdiv]
      _ = ((N : ℝ) * (q Z : ℝ)) * ((q Z).den : ℝ) := by rw [← hqden]; ring
  let mult : Finset α → ℕ := fun W ↦ if h : W ∈ S then k ⟨W, h⟩ else 0
  let D : Multiset (Finset α) := ofCounts S mult
  have hS_cl : ∀ W ∈ S, mult W ≠ 0 → closure B W = W := fun W hWS _ ↦ (Finset.mem_filter.mp hWS).2
  have hDB : DatasetSatisfiesClassical B D := by
    rw [datasetSatisfiesClassical_iff_forall_closure_eq]
    intro W hW
    obtain ⟨hWS, hm⟩ := mem_ofCounts_iff.mp hW
    exact hS_cl W hWS hm
  have hsum_diff : ∀ r : PartialImpl α,
      |∑ Z : ↥S, relWeight B Z.1 γ r * (q Z : ℝ) -
          ∑ Z : ↥S, relWeight B Z.1 γ r * x' Z| ≤ (Fintype.card ↥S : ℝ) * η := fun r ↦ by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ Z : ↥S, |relWeight B Z.1 γ r * (q Z : ℝ) - relWeight B Z.1 γ r * x' Z|
          = ∑ Z : ↥S, |relWeight B Z.1 γ r| * |(q Z : ℝ) - x' Z| :=
        Finset.sum_congr rfl fun Z _ ↦ by rw [← mul_sub, abs_mul]
      _ ≤ ∑ _Z : ↥S, 1 * η := by
        refine Finset.sum_le_sum fun Z _ ↦
          mul_le_mul (abs_relWeight_le_one hγ₀.le hγ₁.le) ?_ (abs_nonneg _) zero_le_one
        rw [abs_le]
        exact ⟨by linarith [hq_lo Z], by linarith [hq_hi Z]⟩
      _ = (Fintype.card ↥S : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_mult : ∀ r : PartialImpl α,
      ∑ W ∈ S, relWeight B W γ r * (mult W : ℝ) =
        (N : ℝ) * ∑ Z : ↥S, relWeight B Z.1 γ r * (q Z : ℝ) := fun r ↦ by
    have hattach : ∑ W ∈ S, relWeight B W γ r * (mult W : ℝ) =
        ∑ Z : ↥S, relWeight B Z.1 γ r * (k Z : ℝ) := by
      rw [← Finset.sum_coe_sort S (fun W ↦ relWeight B W γ r * (mult W : ℝ))]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      simp only [mult, Z.2, ↓reduceDIte]
    rw [hattach, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ ↦ by rw [hk_eq Z]; ring
  have hprem : ∀ i ∈ L, (p i).Satisfies D γ := fun i hi ↦ by
    rw [satisfies_ofCounts_iff_relWeight hS_cl, hsum_mult (p i)]
    have hq_lb : 0 ≤ ∑ Z : ↥S, relWeight B Z.1 γ (p i) * (q Z : ℝ) := by
      have hdiff := (abs_le.mp (hsum_diff (p i))).1
      have hAx_ge := hAx' ⟨i, hi⟩
      have hM_le : M ≤ δ * (1 - γ) := min_le_right _ _
      linarith
    exact mul_nonneg (Nat.cast_nonneg N) hq_lb
  have hconc : ¬ r₀.Satisfies D γ := by
    rw [satisfies_ofCounts_iff_relWeight hS_cl, hsum_mult r₀, not_le]
    have hq_ub : ∑ Z : ↥S, relWeight B Z.1 γ r₀ * (q Z : ℝ) < 0 := by
      have hdiff := (abs_le.mp (hsum_diff r₀)).2
      have hM_le : M ≤ -cx' := min_le_left _ _
      linarith
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN_pos) hq_ub
  exact hconc (hEnt D hDB hprem)

private lemma relEntailsOn_strict_dual [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hEnt : RelEntailsOn B p L γ r₀) :
    ∃ lam : ι → ℝ, IsRelDualWeightSol B p L γ r₀ lam := by
  classical
  let U : Finset α := r₀.support ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support
  let S : Finset (Finset α) := U.powerset.filter (fun Z ↦ closure B Z = Z)
  let A : ↥L → ↥S → ℝ := fun i Z ↦ relWeight B Z.1 γ (p i.1)
  let c : ↥S → ℝ := fun Z ↦ relWeight B Z.1 γ r₀
  have hprimal := lp_primal_nonneg_of_relEntailsOn hγ₀ hγ₁ hEnt
  obtain ⟨y, hy_nn, hy_le⟩ := farkas_ineq A c hprimal
  let lam : ι → ℝ := fun i ↦ if h : i ∈ L then y ⟨i, h⟩ else 0
  refine ⟨lam, isRelDualWeightSol_closed_powerset_iff.mpr ⟨fun i hi ↦ ?_, fun Z hZ ↦ ?_⟩⟩
  · dsimp only [lam]
    simp only [hi, ↓reduceDIte]
    exact hy_nn ⟨i, hi⟩
  · have hsum : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = ∑ i : ↥L, y i * A i ⟨Z, hZ⟩ := by
      rw [← Finset.sum_coe_sort L (fun i ↦ lam i * relWeight B Z γ (p i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [lam, i.2, ↓reduceDIte, A]
    rw [hsum]
    exact hy_le ⟨Z, hZ⟩

/-- **Theorem 3.7 (`th:mainLP`, indexed form)**: for any confidence threshold `γ ∈ [0, 1]` and
background classical implication set `B`, `B, {p i : i ∈ L} ⊨_γ r₀` iff there exists a relative
dual weight solution `lam` satisfying Eq. (3.3). -/
theorem relEntailsOn_iff_exists_isRelDualWeightSol [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    RelEntailsOn B p L γ r₀ ↔ ∃ lam : ι → ℝ, IsRelDualWeightSol B p L γ r₀ lam := by
  refine ⟨fun hEnt ↦ ?_, fun ⟨_, hsol⟩ ↦ hsol.relEntailsOn⟩
  rcases hγ₀.eq_or_lt with rfl | hγ₀_lt
  · exact relEntailsOn_zero_dual B p L r₀
  · rcases hγ₁.eq_or_lt with rfl | hγ₁_lt
    · exact relEntailsOn_one_dual hEnt
    · exact relEntailsOn_strict_dual hγ₀_lt hγ₁_lt hEnt

/-- **Theorem 3.7 (`th:mainLP`, `Finset` form)**: for `γ ∈ [0, 1]`, `RelEntails B Γ γ r₀` iff
there exists a relative dual weight solution on `Γ` toward `r₀`. -/
theorem relEntails_iff_exists_isRelDualWeightSol [DecidableEq α] {B Γ : Finset (PartialImpl α)}
    {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    RelEntails B Γ γ r₀ ↔ ∃ lam : PartialImpl α → ℝ, IsRelDualWeightSol B id Γ γ r₀ lam :=
  relEntailsOn_iff_exists_isRelDualWeightSol hγ₀ hγ₁

/-- **Theorem 3.7 (`th:mainLP`, `Finset.univ` form)**: over a finite index type `ι` and
`γ ∈ [0, 1]`, `RelEntailsOn B p Finset.univ γ r₀` iff there exists a relative dual weight solution
on `Finset.univ`. -/
theorem relEntailsOn_univ_iff_exists_isRelDualWeightSol [DecidableEq α] {ι : Type*} [Fintype ι]
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {γ : ℝ} {r₀ : PartialImpl α}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    RelEntailsOn B p Finset.univ γ r₀ ↔
      ∃ lam : ι → ℝ, IsRelDualWeightSol B p Finset.univ γ r₀ lam :=
  relEntailsOn_iff_exists_isRelDualWeightSol hγ₀ hγ₁

/-- **Theorem 3.5 (`th:mainLPwithoutB`, indexed form)**: stand-alone (`B = ∅`) LP duality
characterization of entailment for `γ ∈ [0, 1]`. -/
theorem entailsOn_iff_exists_isDualWeightSol [DecidableEq α] {ι : Type*}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    EntailsOn p L γ r₀ ↔ ∃ lam : ι → ℝ, IsDualWeightSol p L γ r₀ lam :=
  relEntailsOn_iff_exists_isRelDualWeightSol hγ₀ hγ₁

/-- **Theorem 3.5 (`th:mainLPwithoutB`, `Finset` form)**: stand-alone (`B = ∅`) LP duality. -/
theorem entails_iff_exists_isDualWeightSol [DecidableEq α] {Γ : Finset (PartialImpl α)}
    {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Entails Γ γ r₀ ↔ ∃ lam : PartialImpl α → ℝ, IsDualWeightSol id Γ γ r₀ lam :=
  relEntails_iff_exists_isRelDualWeightSol hγ₀ hγ₁

/-- **Theorem 3.5 (`th:mainLPwithoutB`, `Finset.univ` form)**: stand-alone (`B = ∅`) LP duality
over a finite index type `ι`. -/
theorem entailsOn_univ_iff_exists_isDualWeightSol [DecidableEq α] {ι : Type*} [Fintype ι]
    {p : ι → PartialImpl α} {γ : ℝ} {r₀ : PartialImpl α} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    EntailsOn p Finset.univ γ r₀ ↔ ∃ lam : ι → ℝ, IsDualWeightSol p Finset.univ γ r₀ lam :=
  relEntailsOn_univ_iff_exists_isRelDualWeightSol hγ₀ hγ₁

end MainLP

/-! ### Premise Partitions (Definition 3.9) and Weight-Sum Algebra (Lemma 3.10) -/

section WeightSumAlgebra

variable {α : Type*}

/-- **Definition 3.9 (`V_Z`)**: premise indices in `L` violated by `Z`. -/
@[expose]
def violatingPremises [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (Z : Finset α) : Finset ι :=
  L.filter (fun i ↦ (p i).Violates Z)

/-- **Definition 3.9 (`W_Z`)**: premise indices in `L` witnessed by `Z`. -/
@[expose]
def witnessingPremises [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (Z : Finset α) : Finset ι :=
  L.filter (fun i ↦ (p i).Witnesses Z)

/-- Filter characterization of `witnessingPremises`. -/
theorem witnessingPremises_eq_filter [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (Z : Finset α) :
    witnessingPremises p L Z = L.filter (fun i ↦ (p i).Witnesses Z) := rfl

/-- **Definition 3.9 (`U_Z`)**: premise indices in `L` covered by `Z`. -/
@[expose]
def coveringPremises [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (Z : Finset α) : Finset ι :=
  L.filter (fun i ↦ (p i).Covers Z)

/-- Filter characterization of `coveringPremises`. -/
theorem coveringPremises_eq_filter [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (Z : Finset α) :
    coveringPremises p L Z = L.filter (fun i ↦ (p i).Covers Z) := rfl

/-- Membership characterization of `coveringPremises`. -/
theorem mem_coveringPremises [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {Z : Finset α} {i : ι} :
    i ∈ coveringPremises p L Z ↔ i ∈ L ∧ (p i).Covers Z :=
  Finset.mem_filter

/-- The covered premises `U_Z` partition disjointly into `W_Z` and `V_Z`. -/
theorem coveringPremises_partition [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (Z : Finset α) :
    (coveringPremises p L Z).filter (fun i ↦ (p i).Witnesses Z) = witnessingPremises p L Z ∧
      (coveringPremises p L Z).filter (fun i ↦ ¬ (p i).Witnesses Z) = violatingPremises p L Z := by
  constructor <;> ext i <;> simp only [coveringPremises, witnessingPremises, violatingPremises,
    Finset.mem_filter]
  · exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, (PartialImpl.witnesses_iff_covers_and_not_violates.mp h.2).1⟩, h.2⟩⟩
  · exact ⟨fun h ↦ ⟨h.1.1, PartialImpl.violates_iff_covers_and_not_witnesses.mpr ⟨h.1.2, h.2⟩⟩,
      fun h ↦ ⟨⟨h.1, (PartialImpl.violates_iff_covers_and_not_witnesses.mp h.2).1⟩,
        (PartialImpl.violates_iff_covers_and_not_witnesses.mp h.2).2⟩⟩

/-- The sum of multipliers over `U_Z` splits into the sum over `V_Z` plus the sum over `W_Z`. -/
theorem sum_coveringPremises_eq [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (lam : ι → ℝ) (Z : Finset α) :
    ∑ i ∈ coveringPremises p L Z, lam i =
      ∑ i ∈ violatingPremises p L Z, lam i + ∑ i ∈ witnessingPremises p L Z, lam i := by
  have hpart := coveringPremises_partition p L Z
  have hsplit := (Finset.sum_filter_add_sum_filter_not (coveringPremises p L Z)
    (fun i ↦ (p i).Witnesses Z) lam).symm
  rw [hpart.1, hpart.2, add_comm] at hsplit
  exact hsplit

/-- **Lemma 3.10(1) (equality)**: for `B`-closed `Z`,
`∑ i ∈ L, lam i * relWeight B Z γ (p i) = (1 - γ) * ∑_{W_Z} lam - γ * ∑_{V_Z} lam`. -/
theorem sum_relWeight_eq_sub_of_closed [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (lam : ι → ℝ)
    {Z : Finset α} (hZ : closure B Z = Z) :
    ∑ i ∈ L, lam i * relWeight B Z γ (p i) =
      (1 - γ) * (∑ i ∈ witnessingPremises p L Z, lam i) -
        γ * (∑ i ∈ violatingPremises p L Z, lam i) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not L (fun i ↦ (p i).Covers Z)
    (fun i ↦ lam i * relWeight B Z γ (p i))).symm
  have hncov : ∑ i ∈ L with ¬ (p i).Covers Z, lam i * relWeight B Z γ (p i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [relWeight_of_not_covers (Finset.mem_filter.mp hi).2, mul_zero]
  have hpart := coveringPremises_partition p L Z
  have hcov : ∑ i ∈ coveringPremises p L Z, lam i * relWeight B Z γ (p i) =
      (1 - γ) * (∑ i ∈ witnessingPremises p L Z, lam i) -
        γ * (∑ i ∈ violatingPremises p L Z, lam i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (coveringPremises p L Z)
      (fun i ↦ (p i).Witnesses Z), hpart.1, hpart.2, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [relWeight_of_witnesses hZ (Finset.mem_filter.mp hi).2, mul_comm]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [relWeight_of_violates hZ (Finset.mem_filter.mp hi).2]
      ring
  change ∑ i ∈ L, lam i * relWeight B Z γ (p i) = _
  rw [hsplit, hncov, add_zero]
  exact hcov

/-- **Lemma 3.10(1) (lower bound)**: for `B`-closed `Z`, `γ ≤ 1`, and nonnegative `lam`,
`-γ * ∑_{V_Z} lam ≤ ∑ i ∈ L, lam i * relWeight B Z γ (p i)`. -/
theorem neg_mul_sum_violating_le_sum_relWeight [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {lam : ι → ℝ}
    {Z : Finset α} (hZ : closure B Z = Z) (hγ₁ : γ ≤ 1) (hlam : ∀ i ∈ L, 0 ≤ lam i) :
    -γ * (∑ i ∈ violatingPremises p L Z, lam i) ≤ ∑ i ∈ L, lam i * relWeight B Z γ (p i) := by
  rw [sum_relWeight_eq_sub_of_closed p L γ lam hZ]
  have hw_nn : 0 ≤ (1 - γ) * ∑ i ∈ witnessingPremises p L Z, lam i :=
    mul_nonneg (sub_nonneg.mpr hγ₁)
      (Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1)
  linarith

/-- **Lemma 3.10(2)**: for `B`-closed `Z`,
`∑ i ∈ L, lam i * relWeight B Z γ (p i) = ∑_{W_Z} lam - γ * ∑_{U_Z} lam`. -/
theorem sum_relWeight_eq_witness_sub_mul_covers [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} (p : ι → PartialImpl α) (L : Finset ι) (γ : ℝ) (lam : ι → ℝ)
    {Z : Finset α} (hZ : closure B Z = Z) :
    ∑ i ∈ L, lam i * relWeight B Z γ (p i) =
      (∑ i ∈ witnessingPremises p L Z, lam i) - γ * (∑ i ∈ coveringPremises p L Z, lam i) := by
  rw [sum_relWeight_eq_sub_of_closed p L γ lam hZ, sum_coveringPremises_eq]
  ring

/-- **Lemma 3.10(3)**: for `B`-closed `Z`, nonnegative `lam`, and any `j ∈ W_Z`,
`lam j - γ * ∑_{U_Z} lam ≤ ∑ i ∈ L, lam i * relWeight B Z γ (p i)`. -/
theorem le_sum_relWeight_of_mem_witnessing [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {lam : ι → ℝ}
    {Z : Finset α} (hZ : closure B Z = Z) (hlam : ∀ i ∈ L, 0 ≤ lam i)
    {j : ι} (hj : j ∈ witnessingPremises p L Z) :
    lam j - γ * (∑ i ∈ coveringPremises p L Z, lam i) ≤
      ∑ i ∈ L, lam i * relWeight B Z γ (p i) := by
  rw [sum_relWeight_eq_witness_sub_mul_covers p L γ lam hZ]
  have hle : lam j ≤ ∑ i ∈ witnessingPremises p L Z, lam i :=
    Finset.single_le_sum (fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1) hj
  linarith

/-- **Lemma 3.10(4)**: for `B`-closed `Z`, nonnegative `lam`, and any `j ∈ V_Z`,
`∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ ∑_{i ∈ U_Z.erase j} lam i - γ * ∑_{U_Z} lam`. -/
theorem sum_relWeight_le_of_mem_violating [DecidableEq α] {ι : Type*} [DecidableEq ι]
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {lam : ι → ℝ}
    {Z : Finset α} (hZ : closure B Z = Z) (hlam : ∀ i ∈ L, 0 ≤ lam i)
    {j : ι} (hj : j ∈ violatingPremises p L Z) :
    ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤
      (∑ i ∈ (coveringPremises p L Z).erase j, lam i) -
        γ * (∑ i ∈ coveringPremises p L Z, lam i) := by
  rw [sum_relWeight_eq_witness_sub_mul_covers p L γ lam hZ]
  have hsub : witnessingPremises p L Z ⊆ (coveringPremises p L Z).erase j := by
    intro i hi
    obtain ⟨hiL, hiw⟩ := Finset.mem_filter.mp hi
    have hjv : (p j).Violates Z := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := by
      rintro rfl
      exact (PartialImpl.violates_iff_covers_and_not_witnesses.mp hjv).2 hiw
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨hiL, (PartialImpl.witnesses_iff_covers_and_not_violates.mp hiw).1⟩⟩
  have hle : ∑ i ∈ witnessingPremises p L Z, lam i ≤
      ∑ i ∈ (coveringPremises p L Z).erase j, lam i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
      hlam i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
  linarith

/-- **Lemma 3.10 (`lm:mainLPBase`, bundled parts 1–4)**: for `γ ∈ (0, 1)`, nonnegative `lam` on
`L`, and `B`-closed `Z`, all four weight-sum identities and bounds hold simultaneously. -/
theorem relWeight_sum_properties [DecidableEq α] {ι : Type*} [DecidableEq ι]
    {B : Finset (PartialImpl α)} (p : ι → PartialImpl α) (L : Finset ι) {γ : ℝ} {lam : ι → ℝ}
    {Z : Finset α} (hγ₁ : γ < 1) (hlam : ∀ i ∈ L, 0 ≤ lam i) (hZ : closure B Z = Z) :
    let Γ := ∑ i ∈ L, lam i * relWeight B Z γ (p i)
    (Γ = (1 - γ) * (∑ i ∈ witnessingPremises p L Z, lam i) -
        γ * (∑ i ∈ violatingPremises p L Z, lam i) ∧
      -γ * (∑ i ∈ violatingPremises p L Z, lam i) ≤ Γ) ∧
    (Γ = (∑ i ∈ witnessingPremises p L Z, lam i) - γ * (∑ i ∈ coveringPremises p L Z, lam i)) ∧
    (∀ j ∈ witnessingPremises p L Z, lam j - γ * (∑ i ∈ coveringPremises p L Z, lam i) ≤ Γ) ∧
    (∀ j ∈ violatingPremises p L Z,
      Γ ≤ (∑ i ∈ (coveringPremises p L Z).erase j, lam i) -
        γ * (∑ i ∈ coveringPremises p L Z, lam i)) :=
  ⟨⟨sum_relWeight_eq_sub_of_closed p L γ lam hZ,
      neg_mul_sum_violating_le_sum_relWeight hZ hγ₁.le hlam⟩,
    sum_relWeight_eq_witness_sub_mul_covers p L γ lam hZ,
    fun _ hj ↦ le_sum_relWeight_of_mem_witnessing hZ hlam hj,
    fun _ hj ↦ sum_relWeight_le_of_mem_violating hZ hlam hj⟩

end WeightSumAlgebra

/-! ### Properties of Proper Dual Solutions (Lemma 3.11) -/

section Chaos

variable {α : Type*}

/-- **Lemma 3.11(1)**: every premise index in a proper relative entailment receives strictly
positive multiplier in any relative dual weight solution. -/
theorem RelProperEntailsOn.dualWeight_pos [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ}
    (hprop : RelProperEntailsOn B p L γ r₀) (hsol : IsRelDualWeightSol B p L γ r₀ lam)
    {i : ι} (hi : i ∈ L) :
    0 < lam i := by
  classical
  rcases (hsol.nonneg hi).eq_or_lt with h0 | hpos
  · exfalso
    have hsol' : IsRelDualWeightSol B p (L.erase i) γ r₀ lam :=
      isRelDualWeightSol_erase_of_eq_zero hsol h0.symm
    exact hprop.2 (L.erase i) (Finset.erase_ssubset hi) hsol'.relEntailsOn
  · exact hpos

private lemma relChaos_support_subset_closure_biUnion [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hL : L.Nonempty)
    (hprop : RelProperEntailsOn B p L γ r₀) (hsol : IsRelDualWeightSol B p L γ r₀ lam) :
    r₀.support ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) := by
  let Z : Finset α := closure B (L.biUnion (fun i ↦ (p i).support))
  have hZ : closure B Z = Z := closure_idem B _
  have hwZ : ∀ i ∈ L, relWeight B Z γ (p i) = 1 - γ := fun i hi ↦ by
    apply relWeight_of_witnesses hZ
    rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
    exact (Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) hi).trans (subset_closure B _)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨i₀, hi₀⟩ := hL
  have hsum_pos : 0 < ∑ i ∈ L, lam i := by
    have h0 : 0 < lam i₀ := hprop.dualWeight_pos hsol hi₀
    have hrest : lam i₀ ≤ ∑ i ∈ L, lam i :=
      Finset.single_le_sum (fun i hi ↦ hsol.nonneg hi) hi₀
    linarith
  have hwt_pos : 0 < relWeight B Z γ r₀ := by
    have hmul : 0 < (∑ i ∈ L, lam i) * (1 - γ) := mul_pos hsum_pos h1γ
    have hsum_eq : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = (∑ i ∈ L, lam i) * (1 - γ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hwZ i hi]
    linarith [hsol.le_relWeight Z]
  have hwit : r₀.Witnesses Z := ((relWeight_pos_iff hγ₀.le hγ₁).mp hwt_pos).2
  rw [PartialImpl.witnesses_def, ← PartialImpl.support_def] at hwit
  exact hwit

private lemma relChaos_sum_le_one [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hγ₁ : γ < 1) (hsol : IsRelDualWeightSol B p L γ r₀ lam)
    (hsupp : r₀.support ⊆ closure B (L.biUnion (fun i ↦ (p i).support))) :
    ∑ i ∈ L, lam i ≤ 1 := by
  let Z : Finset α := closure B (L.biUnion (fun i ↦ (p i).support))
  have hZ : closure B Z = Z := closure_idem B _
  have hwZ_p : ∀ i ∈ L, relWeight B Z γ (p i) = 1 - γ := fun i hi ↦ by
    apply relWeight_of_witnesses hZ
    rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
    exact (Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) hi).trans (subset_closure B _)
  have hwZ_r₀ : relWeight B Z γ r₀ = 1 - γ := by
    apply relWeight_of_witnesses hZ
    rw [PartialImpl.witnesses_def, ← PartialImpl.support_def]
    exact hsupp
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hle : (∑ i ∈ L, lam i) * (1 - γ) ≤ 1 * (1 - γ) := by
    have hsum_eq : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = (∑ i ∈ L, lam i) * (1 - γ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hwZ_p i hi]
    linarith [hsol.le_relWeight Z, hwZ_r₀]
  exact le_of_mul_le_mul_right hle h1γ

private lemma relChaos_ante_and_sum_eq_one [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hL : L.Nonempty)
    (hprop : RelProperEntailsOn B p L γ r₀) (hsol : IsRelDualWeightSol B p L γ r₀ lam)
    (hsum_le : ∑ i ∈ L, lam i ≤ 1) :
    (∀ i ∈ L, (p i).ante ⊆ closure B r₀.ante) ∧
      (∀ i ∈ L, ¬ (p i).support ⊆ closure B r₀.ante) ∧
      ∑ i ∈ L, lam i = 1 := by
  classical
  let Z : Finset α := closure B r₀.ante
  have hZ : closure B Z = Z := closure_idem B r₀.ante
  have hr₀_wt : relWeight B Z γ r₀ = -γ :=
    relWeight_closure_ante_of_not_cons_subset (hprop.not_cons_subset_closure hL hγ₁.le)
  have hle := hsol.le_relWeight Z
  rw [hr₀_wt] at hle
  have hlb := neg_mul_sum_violating_le_sum_relWeight (p := p) hZ hγ₁.le hsol.1
  have hge1 : 1 ≤ ∑ i ∈ violatingPremises p L Z, lam i := by
    have hmul : γ * 1 ≤ γ * ∑ i ∈ violatingPremises p L Z, lam i := by linarith
    exact le_of_mul_le_mul_left hmul hγ₀
  have hpart : ∑ i ∈ violatingPremises p L Z, lam i +
      ∑ i ∈ L.filter (fun i ↦ ¬ (p i).Violates Z), lam i = ∑ i ∈ L, lam i :=
    Finset.sum_filter_add_sum_filter_not L (fun i ↦ (p i).Violates Z) lam
  have hrest_nn : 0 ≤ ∑ i ∈ L.filter (fun i ↦ ¬ (p i).Violates Z), lam i :=
    Finset.sum_nonneg fun i hi ↦ hsol.nonneg (Finset.mem_filter.mp hi).1
  have hsum1 : ∑ i ∈ L, lam i = 1 := by linarith
  have hrest0 : ∑ i ∈ L.filter (fun i ↦ ¬ (p i).Violates Z), lam i = 0 := by linarith
  have hvio_all : ∀ i ∈ L, (p i).Violates Z := fun i hi ↦ by
    by_contra hnvi
    have himem : i ∈ L.filter (fun j ↦ ¬ (p j).Violates Z) := Finset.mem_filter.mpr ⟨hi, hnvi⟩
    have hzero : ∀ j ∈ L.filter (fun j ↦ ¬ (p j).Violates Z), lam j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        hsol.nonneg (Finset.mem_filter.mp hj).1).mp hrest0
    exact (hprop.dualWeight_pos hsol hi).ne' (hzero i himem)
  refine ⟨fun i hi ↦ (PartialImpl.violates_iff.mp (hvio_all i hi)).1,
    fun i hi hsub ↦ (PartialImpl.violates_iff.mp (hvio_all i hi)).2
      ((p i).cons_subset_support.trans hsub), hsum1⟩

private lemma relChaos_cons_subset [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hprop : RelProperEntailsOn B p L γ r₀)
    (hsol : IsRelDualWeightSol B p L γ r₀ lam)
    (hante : ∀ i ∈ L, (p i).ante ⊆ closure B r₀.ante) (hsum1 : ∑ i ∈ L, lam i = 1) :
    ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) := by
  intro i hi
  let Z : Finset α := closure B (r₀.ante ∪ (p i).cons)
  have hZ : closure B Z = Z := closure_idem B _
  have hcl_ante_sub : closure B r₀.ante ⊆ Z := closure_mono Finset.subset_union_left
  have hi_wit : i ∈ witnessingPremises p L Z := by
    refine Finset.mem_filter.mpr ⟨hi, PartialImpl.witnesses_iff.mpr ?_⟩
    exact ⟨(hante i hi).trans hcl_ante_sub,
      Finset.subset_union_right.trans (subset_closure B _)⟩
  have hU_eq : coveringPremises p L Z = L := by
    ext j
    simp only [coveringPremises, Finset.mem_filter, and_iff_left_iff_imp]
    intro hj
    exact PartialImpl.covers_iff.mpr ((hante j hj).trans hcl_ante_sub)
  have hlb := le_sum_relWeight_of_mem_witnessing (γ := γ) hZ hsol.1 hi_wit
  rw [hU_eq, hsum1, mul_one] at hlb
  have hpos_i : 0 < lam i := hprop.dualWeight_pos hsol hi
  have hwt_gt : -γ < relWeight B Z γ r₀ := by linarith [hsol.le_relWeight Z]
  by_contra hnc
  have hvio_r₀ : r₀.Violates Z :=
    PartialImpl.violates_iff.mpr ⟨(subset_closure B r₀.ante).trans hcl_ante_sub, hnc⟩
  rw [relWeight_of_violates hZ hvio_r₀] at hwt_gt
  exact lt_irrefl (-γ) hwt_gt

/-- **Lemma 3.11 (`prop:chaos`, indexed form)**: for `γ ∈ (0, 1)`, a nonempty proper relative
entailment `RelProperEntailsOn B p L γ r₀`, and any relative dual weight solution `lam`, all
seven inclusion and normalization properties hold simultaneously. -/
theorem relProperEntailsOn_chaos [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ} {r₀ : PartialImpl α} {lam : ι → ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hL : L.Nonempty)
    (hprop : RelProperEntailsOn B p L γ r₀) (hsol : IsRelDualWeightSol B p L γ r₀ lam) :
    (∀ i ∈ L, 0 < lam i) ∧
      r₀.support ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
      ∑ i ∈ L, lam i ≤ 1 ∧
      (∀ i ∈ L, (p i).ante ⊆ closure B r₀.ante) ∧
      (∀ i ∈ L, ¬ (p i).support ⊆ closure B r₀.ante) ∧
      ∑ i ∈ L, lam i = 1 ∧
      ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) := by
  have hpos : ∀ i ∈ L, 0 < lam i := fun i hi ↦ hprop.dualWeight_pos hsol hi
  have hsupp : r₀.support ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) :=
    relChaos_support_subset_closure_biUnion hγ₀ hγ₁ hL hprop hsol
  have hsum_le : ∑ i ∈ L, lam i ≤ 1 := relChaos_sum_le_one hγ₁ hsol hsupp
  obtain ⟨hante, hnsupp, hsum1⟩ :=
    relChaos_ante_and_sum_eq_one hγ₀ hγ₁ hL hprop hsol hsum_le
  have hcons : ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) :=
    relChaos_cons_subset hprop hsol hante hsum1
  exact ⟨hpos, hsupp, hsum_le, hante, hnsupp, hsum1, hcons⟩

/-- **Lemma 3.11 (`prop:chaos`, `Finset` form)**: unindexed premise-set version. -/
theorem relProperEntails_chaos [DecidableEq α] {B Γ : Finset (PartialImpl α)} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : PartialImpl α → ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hΓ : Γ.Nonempty)
    (hprop : RelProperEntails B Γ γ r₀) (hsol : IsRelDualWeightSol B id Γ γ r₀ lam) :
    (∀ r ∈ Γ, 0 < lam r) ∧
      r₀.support ⊆ closure B (Γ.biUnion PartialImpl.support) ∧
      ∑ r ∈ Γ, lam r ≤ 1 ∧
      (∀ r ∈ Γ, r.ante ⊆ closure B r₀.ante) ∧
      (∀ r ∈ Γ, ¬ r.support ⊆ closure B r₀.ante) ∧
      ∑ r ∈ Γ, lam r = 1 ∧
      ∀ r ∈ Γ, r₀.cons ⊆ closure B (r₀.ante ∪ r.cons) :=
  relProperEntailsOn_chaos hγ₀ hγ₁ hΓ hprop hsol

/-- **Lemma 3.11 (`prop:chaos`, `Finset.univ` form)**: finite-index-type version. -/
theorem relProperEntailsOn_univ_chaos [DecidableEq α] {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {γ : ℝ} {r₀ : PartialImpl α}
    {lam : ι → ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hprop : RelProperEntailsOn B p Finset.univ γ r₀)
    (hsol : IsRelDualWeightSol B p Finset.univ γ r₀ lam) :
    (∀ i, 0 < lam i) ∧
      r₀.support ⊆ closure B (Finset.univ.biUnion (fun i ↦ (p i).support)) ∧
      ∑ i : ι, lam i ≤ 1 ∧
      (∀ i, (p i).ante ⊆ closure B r₀.ante) ∧
      (∀ i, ¬ (p i).support ⊆ closure B r₀.ante) ∧
      ∑ i : ι, lam i = 1 ∧
      ∀ i, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    relProperEntailsOn_chaos hγ₀ hγ₁ Finset.univ_nonempty hprop hsol
  exact ⟨fun i ↦ h1 i (Finset.mem_univ i), h2, h3, fun i ↦ h4 i (Finset.mem_univ i),
    fun i ↦ h5 i (Finset.mem_univ i), h6, fun i ↦ h7 i (Finset.mem_univ i)⟩

/-- Lemma 3.11(2) projection: `r₀.support ⊆ closure B (L.biUnion support)`. -/
theorem RelProperEntailsOn.support_subset_closure_biUnion [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hprop : RelProperEntailsOn B p L γ r₀) (hγ₁ : γ < 1) (hL : L.Nonempty) :
    r₀.support ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) := by
  have hγ₀ : 0 < γ := hprop.pos_of_nonempty hL
  obtain ⟨_, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
  exact (relProperEntailsOn_chaos hγ₀ hγ₁ hL hprop hsol).2.1

/-- Lemma 3.11(3) projection: `∑ i ∈ L, lam i ≤ 1`. -/
theorem RelProperEntailsOn.sum_dualWeight_le_one [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hprop : RelProperEntailsOn B p L γ r₀)
    (hsol : IsRelDualWeightSol B p L γ r₀ lam) (hγ₁ : γ < 1) (hL : L.Nonempty) :
    ∑ i ∈ L, lam i ≤ 1 :=
  (relProperEntailsOn_chaos (hprop.pos_of_nonempty hL) hγ₁ hL hprop hsol).2.2.1

/-- Lemma 3.11(4) projection: `(p i).ante ⊆ closure B r₀.ante`. -/
theorem RelProperEntailsOn.premise_ante_subset_closure [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hprop : RelProperEntailsOn B p L γ r₀) (hγ₁ : γ < 1) (hL : L.Nonempty)
    {i : ι} (hi : i ∈ L) :
    (p i).ante ⊆ closure B r₀.ante := by
  have hγ₀ : 0 < γ := hprop.pos_of_nonempty hL
  obtain ⟨_, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
  exact (relProperEntailsOn_chaos hγ₀ hγ₁ hL hprop hsol).2.2.2.1 i hi

/-- Lemma 3.11(5) projection: `¬ (p i).support ⊆ closure B r₀.ante`. -/
theorem RelProperEntailsOn.not_premise_support_subset_closure [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hprop : RelProperEntailsOn B p L γ r₀) (hγ₁ : γ < 1) (hL : L.Nonempty)
    {i : ι} (hi : i ∈ L) :
    ¬ (p i).support ⊆ closure B r₀.ante := by
  have hγ₀ : 0 < γ := hprop.pos_of_nonempty hL
  obtain ⟨_, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
  exact (relProperEntailsOn_chaos hγ₀ hγ₁ hL hprop hsol).2.2.2.2.1 i hi

/-- Lemma 3.11(6) projection: `∑ i ∈ L, lam i = 1`. -/
theorem RelProperEntailsOn.sum_dualWeight_eq_one [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} {lam : ι → ℝ} (hprop : RelProperEntailsOn B p L γ r₀)
    (hsol : IsRelDualWeightSol B p L γ r₀ lam) (hγ₁ : γ < 1) (hL : L.Nonempty) :
    ∑ i ∈ L, lam i = 1 :=
  (relProperEntailsOn_chaos (hprop.pos_of_nonempty hL) hγ₁ hL hprop hsol).2.2.2.2.2.1

/-- Lemma 3.11(7) projection: `r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)`. -/
theorem RelProperEntailsOn.cons_subset_closure_ante_union_cons [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hprop : RelProperEntailsOn B p L γ r₀) (hγ₁ : γ < 1) (hL : L.Nonempty)
    {i : ι} (hi : i ∈ L) :
    r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) := by
  have hγ₀ : 0 < γ := hprop.pos_of_nonempty hL
  obtain ⟨_, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
  exact (relProperEntailsOn_chaos hγ₀ hγ₁ hL hprop hsol).2.2.2.2.2.2 i hi

end Chaos

end Papers.arxiv_1501_04826
