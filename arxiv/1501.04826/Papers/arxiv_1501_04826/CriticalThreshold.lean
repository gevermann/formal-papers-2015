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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_1501_04826.Thresholds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

/-!
# Critical Confidence Threshold, Compactness Attainment, and General Characterization

The relative critical confidence threshold `γ*(Σ, X)` (Definition 6.1, Eq. (6.1)), compactness
attainment of an optimal simplex vector `λ*` realizing `γ*` (Proposition 6.2), the complete
all-threshold characterization of relative entailment `B, Σ ⊨_γ X₀ → Y₀` for all `γ ∈ (0, 1)`
(Theorem 6.3), and the Section 7 subset-free necessary conditions for proper entailments,
formalized from Section 6.1 and Section 7 of Albert Atserias, José L. Balcázar, and Marie Ely
Piceno, *Relative Entailment Among Probabilistic Implications* (`arXiv:1501.04826v5`, LMCS
15(1:10), 2019).

## Main declarations

- `critRatio`, `IsWeightSimplex`, `relUncoveredTransactions`, `relMaxCritRatioOn`,
  `relMaxCritRatio`, `relGammaStarOn`, `relGammaStar` (and `B = ∅` specializations
  `maxCritRatio`, `gammaStarOn`, `gammaStar`): Definition 6.1 and Eq. (6.1).
- `exists_isWeightSimplex_relMaxCritRatio_eq`, `exists_isWeightSimplex_critRatio_le_relGammaStarOn`:
  Proposition 6.2, proving existence of a weight-simplex minimizer `λ*` attaining `γ*` via
  compactness of the simplex.
- `isRelDualWeightSol_of_relMaxCritRatio_le`, `relProperEntailsOn_conditions`,
  `relEntailsOn_tfae_indexed`, `relEntailsOn_iff_relGammaStarOn`, `relEntailsOn_tfae`,
  `relEntailsOn_iff_relGammaStar`, `relEntails_tfae`: Theorem 6.3 for all `γ ∈ (0, 1)` and
  arbitrary background `B`, plus the Section 7 proper-entailment remark.

## Source correspondence

Anchored to `journal_revision_with_bib.tex` (`arXiv:1501.04826v5`):

- Section 6 (Definition 6.1, Eq. (6.1)): `critRatio`, `IsWeightSimplex`,
  `relUncoveredTransactions`, `relMaxCritRatioOn`, `relMaxCritRatio`, `relGammaStarOn`,
  `relGammaStar`.
- Section 6 (Proposition 6.2): `exists_isWeightSimplex_relMaxCritRatio_eq`,
  `exists_isWeightSimplex_critRatio_le_relGammaStarOn`.
- Section 6.1 (Theorem 6.3): `relEntailsOn_tfae_indexed`, `relEntailsOn_tfae`,
  `relEntails_tfae`.
- Section 7: `relProperEntailsOn_conditions`.
-/

public section

namespace Papers.arxiv_1501_04826

/-! ### Critical Ratio, Weight Simplex, and Relative Critical Threshold (Definition 6.1) -/

section CriticalThreshold

variable {α : Type*}

/-- The critical ratio at transaction `Z` for `(p, L)` and multipliers `lam`:
`(∑_{i ∈ W_Z} lam i) / (∑_{i ∈ U_Z} lam i)`, with `0 / 0 = 0` matching Eq. (6.1). -/
@[expose]
noncomputable def critRatio [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (lam : ι → ℝ) (Z : Finset α) : ℝ :=
  (∑ i ∈ witnessingPremises p L Z, lam i) / (∑ i ∈ coveringPremises p L Z, lam i)

/-- Definitional unfolding of `critRatio`. -/
theorem critRatio_def [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α) (L : Finset ι)
    (lam : ι → ℝ) (Z : Finset α) :
    critRatio p L lam Z =
      (∑ i ∈ witnessingPremises p L Z, lam i) / (∑ i ∈ coveringPremises p L Z, lam i) := rfl

private lemma critRatio_num_le_den [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    {L : Finset ι} {lam : ι → ℝ} (hlam : ∀ i ∈ L, 0 ≤ lam i) (Z : Finset α) :
    (∑ i ∈ witnessingPremises p L Z, lam i) ≤ ∑ i ∈ coveringPremises p L Z, lam i := by
  rw [sum_coveringPremises_eq]
  linarith [Finset.sum_nonneg (s := violatingPremises p L Z) fun i hi ↦
    hlam i (Finset.mem_filter.mp hi).1]

/-- For nonnegative multipliers, `critRatio p L lam Z` is nonnegative. -/
theorem critRatio_nonneg [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {lam : ι → ℝ} (hlam : ∀ i ∈ L, 0 ≤ lam i) (Z : Finset α) : 0 ≤ critRatio p L lam Z :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1)
    (Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1)

/-- For nonnegative multipliers, `critRatio p L lam Z ≤ 1`. -/
theorem critRatio_le_one [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {lam : ι → ℝ} (hlam : ∀ i ∈ L, 0 ≤ lam i) (Z : Finset α) : critRatio p L lam Z ≤ 1 :=
  div_le_one_of_le₀ (critRatio_num_le_den p hlam Z)
    (Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1)

/-- For nonnegative multipliers `lam` and `0 ≤ c`, `critRatio p L lam Z ≤ c` iff
`∑_{W_Z} lam ≤ c * ∑_{U_Z} lam`. -/
theorem critRatio_le_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {lam : ι → ℝ} (hlam : ∀ i ∈ L, 0 ≤ lam i) {c : ℝ} (hc : 0 ≤ c) (Z : Finset α) :
    critRatio p L lam Z ≤ c ↔
      (∑ i ∈ witnessingPremises p L Z, lam i) ≤ c * (∑ i ∈ coveringPremises p L Z, lam i) := by
  have hden_nn : 0 ≤ ∑ i ∈ coveringPremises p L Z, lam i :=
    Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1
  rcases hden_nn.eq_or_lt with hden0 | hden_pos
  · have hnum_nn : 0 ≤ ∑ i ∈ witnessingPremises p L Z, lam i :=
      Finset.sum_nonneg fun i hi ↦ hlam i (Finset.mem_filter.mp hi).1
    have hnum_le := critRatio_num_le_den p hlam Z
    have hnum0 : ∑ i ∈ witnessingPremises p L Z, lam i = 0 := by linarith
    rw [critRatio_def, ← hden0, hnum0, zero_div, mul_zero]; simp [hc]
  · rw [critRatio_def, div_le_iff₀ hden_pos]

/-- Restricting `Z` to a superset `U` of the combined premise support preserves `critRatio`. -/
theorem critRatio_inter_right [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (lam : ι → ℝ) {Z U : Finset α}
    (hU : L.biUnion (fun i ↦ (p i).support) ⊆ U) :
    critRatio p L lam (Z ∩ U) = critRatio p L lam Z := by
  have hsupp : ∀ i ∈ L, (p i).support ⊆ U := fun i hi ↦
    (Finset.subset_biUnion_of_mem (fun j ↦ (p j).support) hi).trans hU
  have hW : witnessingPremises p L (Z ∩ U) = witnessingPremises p L Z :=
    Finset.filter_congr fun i hi ↦ PartialImpl.witnesses_inter_right (hsupp i hi)
  have hU' : coveringPremises p L (Z ∩ U) = coveringPremises p L Z :=
    Finset.filter_congr fun i hi ↦
      PartialImpl.covers_inter_right ((p i).ante_subset_support.trans (hsupp i hi))
  rw [critRatio_def, critRatio_def, hW, hU']

/-- A probability vector on `L`: nonnegative multipliers summing to `1` over `L`. -/
@[expose]
def IsWeightSimplex {ι : Type*} (L : Finset ι) (lam : ι → ℝ) : Prop :=
  (∀ i ∈ L, 0 ≤ lam i) ∧ ∑ i ∈ L, lam i = 1

/-- Definitional unfolding of `IsWeightSimplex`. -/
theorem isWeightSimplex_def {ι : Type*} (L : Finset ι) (lam : ι → ℝ) :
    IsWeightSimplex L lam = ((∀ i ∈ L, 0 ≤ lam i) ∧ ∑ i ∈ L, lam i = 1) := rfl

/-- Logical equivalence for `IsWeightSimplex`. -/
theorem isWeightSimplex_iff {ι : Type*} {L : Finset ι} {lam : ι → ℝ} :
    IsWeightSimplex L lam ↔ (∀ i ∈ L, 0 ≤ lam i) ∧ ∑ i ∈ L, lam i = 1 := Iff.rfl

/-- Every index in `L` receives a nonnegative weight in `IsWeightSimplex L lam`. -/
theorem IsWeightSimplex.nonneg {ι : Type*} {L : Finset ι} {lam : ι → ℝ}
    (h : IsWeightSimplex L lam) {i : ι} (hi : i ∈ L) : 0 ≤ lam i := h.1 i hi

/-- The weights in `IsWeightSimplex L lam` sum to `1` over `L`. -/
theorem IsWeightSimplex.sum_eq_one {ι : Type*} {L : Finset ι} {lam : ι → ℝ}
    (h : IsWeightSimplex L lam) : ∑ i ∈ L, lam i = 1 := h.2

/-- When `L` is nonempty, `1 / L.card` witnesses that `IsWeightSimplex L` is nonempty. -/
theorem IsWeightSimplex.nonempty_of_nonempty {ι : Type*} {L : Finset ι} (hL : L.Nonempty) :
    {lam : ι → ℝ | IsWeightSimplex L lam}.Nonempty := by
  refine ⟨fun _ ↦ 1 / (L.card : ℝ), fun _ _ ↦ by positivity, ?_⟩
  have hpos : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.card_pos.ne'
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

/-- The weight simplex on `∅` is empty. -/
theorem IsWeightSimplex.eq_empty_of_empty {ι : Type*} :
    {lam : ι → ℝ | IsWeightSimplex (∅ : Finset ι) lam} = ∅ := by
  ext lam; simp [IsWeightSimplex]

/-- `B`-closed transactions inside `U.powerset` that do not cover `X`. -/
@[expose]
def relUncoveredTransactions [DecidableEq α] (B : Finset (PartialImpl α))
    (U X : Finset α) : Finset (Finset α) :=
  (U.powerset.filter (fun Z ↦ closure B Z = Z)).filter (fun Z ↦ ¬ X ⊆ Z)

/-- Definitional unfolding of `relUncoveredTransactions`. -/
theorem relUncoveredTransactions_def [DecidableEq α] (B : Finset (PartialImpl α))
    (U X : Finset α) :
    relUncoveredTransactions B U X =
      (U.powerset.filter (fun Z ↦ closure B Z = Z)).filter (fun Z ↦ ¬ X ⊆ Z) := rfl

/-- Membership characterization of `relUncoveredTransactions`. -/
theorem mem_relUncoveredTransactions [DecidableEq α] {B : Finset (PartialImpl α)}
    {U X Z : Finset α} :
    Z ∈ relUncoveredTransactions B U X ↔ Z ⊆ U ∧ closure B Z = Z ∧ ¬ X ⊆ Z := by
  rw [relUncoveredTransactions_def, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
  tauto

/-- Maximum of `critRatio p L lam Z` over `B`-closed transactions
`Z ∈ relUncoveredTransactions B U X`
(`0` when the set is empty). -/
@[expose]
noncomputable def relMaxCritRatioOn [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (U X : Finset α) (lam : ι → ℝ) : ℝ :=
  if h : (relUncoveredTransactions B U X).Nonempty then
    (relUncoveredTransactions B U X).sup' h (critRatio p L lam)
  else 0

/-- Definitional unfolding of `relMaxCritRatioOn`. -/
theorem relMaxCritRatioOn_def [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (U X : Finset α) (lam : ι → ℝ) :
    relMaxCritRatioOn B p L U X lam =
      if h : (relUncoveredTransactions B U X).Nonempty then
        (relUncoveredTransactions B U X).sup' h (critRatio p L lam)
      else 0 := rfl

/-- Maximum of `critRatio p L lam Z` over all `B`-closed transactions `Z` not covering `X`,
evaluated on `X ∪ L.biUnion support ∪ B.biUnion support`. -/
@[expose]
noncomputable def relMaxCritRatio [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) (lam : ι → ℝ) : ℝ :=
  relMaxCritRatioOn B p L
    (X ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support) X lam

/-- Definitional unfolding of `relMaxCritRatio`. -/
theorem relMaxCritRatio_def [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) (lam : ι → ℝ) :
    relMaxCritRatio B p L X lam =
      relMaxCritRatioOn B p L
        (X ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support) X lam := rfl

/-- Stand-alone (`B = ∅`) maximum critical ratio. -/
@[expose]
noncomputable def maxCritRatio [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (X : Finset α) (lam : ι → ℝ) : ℝ :=
  relMaxCritRatio ∅ p L X lam

private lemma relMaxCritRatioOn_le_iff [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {U X : Finset α}
    {lam : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    relMaxCritRatioOn B p L U X lam ≤ c ↔
      ∀ Z ∈ relUncoveredTransactions B U X, critRatio p L lam Z ≤ c := by
  rw [relMaxCritRatioOn_def]
  split_ifs with hne
  · exact Finset.sup'_le_iff hne _
  · simp [hc, Finset.not_nonempty_iff_eq_empty.mp hne]

/-- When `X ⊆ closure B ∅`, no `B`-closed transaction omits `X`, so `relMaxCritRatio = 0`. -/
theorem relMaxCritRatio_eq_zero_of_subset_closure_empty [DecidableEq α] {ι : Type*}
    (B : Finset (PartialImpl α)) (p : ι → PartialImpl α) (L : Finset ι) {X : Finset α}
    (hbot : X ⊆ closure B ∅) (lam : ι → ℝ) :
    relMaxCritRatio B p L X lam = 0 := by
  have hempty : relUncoveredTransactions B
      (X ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support) X = ∅ := by
    ext Z
    simp only [mem_relUncoveredTransactions, Finset.notMem_empty, iff_false, not_and, not_not]
    intro _ hZcl
    exact hbot.trans ((closure_mono (Finset.empty_subset Z)).trans_eq hZcl)
  rw [relMaxCritRatio_def, relMaxCritRatioOn_def, hempty]
  simp

/-- For nonnegative multipliers, `relMaxCritRatio B p L X lam` is nonnegative. -/
theorem relMaxCritRatio_nonneg [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {X : Finset α} {lam : ι → ℝ}
    (hlam : ∀ i ∈ L, 0 ≤ lam i) :
    0 ≤ relMaxCritRatio B p L X lam := by
  rw [relMaxCritRatio_def, relMaxCritRatioOn_def]
  split_ifs with hne
  · obtain ⟨Z, hZ⟩ := hne
    exact (critRatio_nonneg hlam Z).trans (Finset.le_sup' (critRatio p L lam) hZ)
  · exact le_rfl

/-- For nonnegative multipliers, `relMaxCritRatio B p L X lam ≤ 1`. -/
theorem relMaxCritRatio_le_one [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {X : Finset α} {lam : ι → ℝ}
    (hlam : ∀ i ∈ L, 0 ≤ lam i) :
    relMaxCritRatio B p L X lam ≤ 1 := by
  rw [relMaxCritRatio_def, relMaxCritRatioOn_le_iff zero_le_one]
  exact fun Z _ ↦ critRatio_le_one hlam Z

/-- For `0 ≤ c`, `relMaxCritRatio B p L X lam ≤ c` iff `critRatio p L lam Z ≤ c` for every
`B`-closed transaction `Z` not covering `X`. -/
theorem relMaxCritRatio_le_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {X : Finset α} {lam : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    relMaxCritRatio B p L X lam ≤ c ↔
      ∀ Z : Finset α, closure B Z = Z → ¬ X ⊆ Z → critRatio p L lam Z ≤ c := by
  let U₀ : Finset α := X ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support
  have hB : B.biUnion PartialImpl.support ⊆ U₀ := Finset.subset_union_right
  have hL : L.biUnion (fun i ↦ (p i).support) ⊆ U₀ :=
    Finset.subset_union_right.trans Finset.subset_union_left
  rw [relMaxCritRatio_def, relMaxCritRatioOn_le_iff hc]
  refine ⟨fun h Z hZcl hXZ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have hZU₀ : Z ∩ U₀ ∈ relUncoveredTransactions B U₀ X :=
      mem_relUncoveredTransactions.mpr
        ⟨Finset.inter_subset_right, (closure_eq_self_inter_right hB).mpr hZcl,
          fun hX ↦ hXZ (hX.trans Finset.inter_subset_left)⟩
    rw [← critRatio_inter_right p L lam (Z := Z) hL]
    exact h (Z ∩ U₀) hZU₀
  · obtain ⟨_, hZcl, hXZ⟩ := mem_relUncoveredTransactions.mp hZ
    exact h Z hZcl hXZ

/-- Stand-alone (`B = ∅`) version of `relMaxCritRatio_le_iff`. -/
theorem maxCritRatio_le_iff [DecidableEq α] {ι : Type*} {p : ι → PartialImpl α} {L : Finset ι}
    {X : Finset α} {lam : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxCritRatio p L X lam ≤ c ↔ ∀ Z : Finset α, ¬ X ⊆ Z → critRatio p L lam Z ≤ c := by
  simpa only [maxCritRatio, closure_empty_background, forall_true_left] using
    relMaxCritRatio_le_iff (B := ∅) (p := p) (L := L) (X := X) (lam := lam) hc

/-- Replacing `X` by `closure B X` leaves `relMaxCritRatio` unchanged for nonnegative `lam`. -/
theorem relMaxCritRatio_closure [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) {lam : ι → ℝ}
    (hlam : ∀ i ∈ L, 0 ≤ lam i) :
    relMaxCritRatio B p L (closure B X) lam = relMaxCritRatio B p L X lam := by
  have h1 := relMaxCritRatio_nonneg (B := B) (p := p) (L := L) (X := closure B X) hlam
  have h2 := relMaxCritRatio_nonneg (B := B) (p := p) (L := L) (X := X) hlam
  refine le_antisymm ?_ ?_
  · rw [relMaxCritRatio_le_iff h2]
    intro Z hZcl hncl
    have hX : ¬ X ⊆ Z := fun h ↦ hncl ((closure_mono h).trans_eq hZcl)
    exact (relMaxCritRatio_le_iff h2).mp le_rfl Z hZcl hX
  · rw [relMaxCritRatio_le_iff h1]
    intro Z hZcl hnX
    have hcl : ¬ closure B X ⊆ Z := fun h ↦ hnX ((subset_closure B X).trans h)
    exact (relMaxCritRatio_le_iff h1).mp le_rfl Z hZcl hcl

/-- **Definition 6.1 (Eq. (6.1), indexed form)**: the relative critical confidence threshold
`γ*_B((p, L), X)`. -/
@[expose]
noncomputable def relGammaStarOn [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) : ℝ :=
  sInf ((relMaxCritRatio B p L X) '' {lam : ι → ℝ | IsWeightSimplex L lam})

/-- Definitional unfolding of `relGammaStarOn`. -/
theorem relGammaStarOn_def [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    relGammaStarOn B p L X =
      sInf ((relMaxCritRatio B p L X) '' {lam : ι → ℝ | IsWeightSimplex L lam}) := rfl

/-- **Definition 6.1 (Eq. (6.1), `Finset` form)**: relative critical threshold `γ*_B(Γ, X)`. -/
@[expose]
noncomputable def relGammaStar [DecidableEq α] (B Γ : Finset (PartialImpl α))
    (X : Finset α) : ℝ :=
  relGammaStarOn B id Γ X

/-- Stand-alone (`B = ∅`) indexed critical threshold `γ*((p, L), X)`. -/
@[expose]
noncomputable def gammaStarOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (X : Finset α) : ℝ :=
  relGammaStarOn ∅ p L X

/-- Stand-alone indexed critical threshold is the `B = ∅` case of `relGammaStarOn`. -/
theorem gammaStarOn_eq_relGammaStarOn [DecidableEq α] {ι : Type*} (p : ι → PartialImpl α)
    (L : Finset ι) (X : Finset α) :
    gammaStarOn p L X = relGammaStarOn ∅ p L X := rfl

/-- Stand-alone (`B = ∅`) unindexed critical threshold `γ*(Γ, X)`. -/
@[expose]
noncomputable def gammaStar [DecidableEq α] (Γ : Finset (PartialImpl α)) (X : Finset α) : ℝ :=
  relGammaStar ∅ Γ X

private lemma sum_filter_pullback [DecidableEq α] {ι : Type*} [DecidableEq ι]
    (p : ι → PartialImpl α) (L : Finset ι) (μ : PartialImpl α → ℝ)
    (P : PartialImpl α → Prop) [DecidablePred P] :
    ∑ i ∈ L with P (p i),
        (if i ∈ L then μ (p i) / ((L.filter (fun j ↦ p j = p i)).card : ℝ) else 0) =
      ∑ r ∈ L.image p with P r, μ r := by
  let lam : ι → ℝ := fun i ↦
    if i ∈ L then μ (p i) / ((L.filter (fun j ↦ p j = p i)).card : ℝ) else 0
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := L.filter (fun i ↦ P (p i)))
    (t := (L.image p).filter P)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem p (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    lam).symm
  change ∑ i ∈ L with P (p i), lam i = ∑ r ∈ L.image p with P r, μ r
  rw [hfib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hrImg, hrP⟩ := Finset.mem_filter.mp hr
  obtain ⟨i₀, hi₀L, rfl⟩ := Finset.mem_image.mp hrImg
  let F := L.filter (fun j ↦ p j = p i₀)
  have hFne : F.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀L, rfl⟩⟩
  have hFpos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFne.card_pos.ne'
  have hfilt : (L.filter (fun i ↦ P (p i))).filter (fun i ↦ p i = p i₀) = F := by
    ext i; simp only [Finset.mem_filter, F]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hrP⟩, h.2⟩⟩
  rw [hfilt]
  have hinner : ∑ i ∈ F, lam i = ∑ _i ∈ F, μ (p i₀) / (F.card : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hiL, hip⟩ := Finset.mem_filter.mp hi; simp [lam, hiL, hip, F]
  rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hFpos]

private lemma sum_filter_pushforward [DecidableEq α] {ι : Type*}
    (p : ι → PartialImpl α) (L : Finset ι) (lam : ι → ℝ)
    (P : PartialImpl α → Prop) [DecidablePred P] :
    ∑ r ∈ L.image p with P r, (∑ i ∈ L with p i = r, lam i) = ∑ i ∈ L with P (p i), lam i := by
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := L.filter (fun i ↦ P (p i)))
    (t := (L.image p).filter P)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem p (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    lam).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrP := (Finset.mem_filter.mp hr).2
  congr 1; ext i; simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2 ▸ hrP⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- `relGammaStar B (L.image p) X = relGammaStarOn B p L X`, even when `p` is not injective. -/
theorem relGammaStarOn_image [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    relGammaStar B (L.image p) X = relGammaStarOn B p L X := by
  classical
  have hU_eq : X ∪ (L.image p).biUnion PartialImpl.support ∪ B.biUnion PartialImpl.support =
      X ∪ L.biUnion (fun i ↦ (p i).support) ∪ B.biUnion PartialImpl.support := by
    congr 2; ext a; simp
  have himg : (relMaxCritRatio B id (L.image p) X) '' {μ | IsWeightSimplex (L.image p) μ} =
      (relMaxCritRatio B p L X) '' {lam | IsWeightSimplex L lam} := by
    ext y; constructor
    · rintro ⟨μ, hμ, rfl⟩
      let lam : ι → ℝ := fun i ↦
        if i ∈ L then μ (p i) / ((L.filter (fun j ↦ p j = p i)).card : ℝ) else 0
      have hlam_mem : IsWeightSimplex L lam := by
        refine ⟨fun i hi ↦ by
          simp only [lam, hi, ↓reduceIte]
          exact div_nonneg (hμ.nonneg (Finset.mem_image_of_mem p hi)) (Nat.cast_nonneg _), ?_⟩
        have hsum := sum_filter_pullback p L μ (fun _ ↦ True)
        simp only [Finset.filter_true] at hsum; exact hsum.trans hμ.sum_eq_one
      refine ⟨lam, hlam_mem, ?_⟩
      simp only [relMaxCritRatio_def, id_eq]
      rw [hU_eq, relMaxCritRatioOn_def, relMaxCritRatioOn_def]
      split_ifs with hne
      · refine Finset.sup'_congr hne rfl fun Z _ ↦ ?_
        simp only [critRatio_def, witnessingPremises_eq_filter, coveringPremises_eq_filter, id_eq]
        rw [sum_filter_pullback p L μ (fun r ↦ r.Witnesses Z),
          sum_filter_pullback p L μ (fun r ↦ r.Covers Z)]
      · rfl
    · rintro ⟨lam, hlam, rfl⟩
      let μ : PartialImpl α → ℝ := fun r ↦ ∑ i ∈ L with p i = r, lam i
      have hμ_mem : IsWeightSimplex (L.image p) μ := by
        refine ⟨fun r _ ↦ Finset.sum_nonneg fun i hi ↦
          hlam.nonneg (Finset.mem_filter.mp hi).1, ?_⟩
        have hsum := sum_filter_pushforward p L lam (fun _ ↦ True)
        simp only [Finset.filter_true] at hsum; exact hsum.trans hlam.sum_eq_one
      refine ⟨μ, hμ_mem, ?_⟩
      simp only [relMaxCritRatio_def, id_eq]
      rw [hU_eq, relMaxCritRatioOn_def, relMaxCritRatioOn_def]
      split_ifs with hne
      · refine Finset.sup'_congr hne rfl fun Z _ ↦ ?_
        simp only [critRatio_def, witnessingPremises_eq_filter, coveringPremises_eq_filter, id_eq]
        rw [sum_filter_pushforward p L lam (fun r ↦ r.Witnesses Z),
          sum_filter_pushforward p L lam (fun r ↦ r.Covers Z)]
      · rfl
  rw [relGammaStar, relGammaStarOn_def, relGammaStarOn_def, himg]

/-- Replacing `X` by `closure B X` leaves `relGammaStarOn` unchanged. -/
theorem relGammaStarOn_closure [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    relGammaStarOn B p L (closure B X) = relGammaStarOn B p L X := by
  rw [relGammaStarOn_def, relGammaStarOn_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun lam ↦ and_congr_right fun hlam ↦ by
    rw [relMaxCritRatio_closure B p L X hlam.1]

private lemma relGammaStarOn_bddBelow [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    BddBelow ((relMaxCritRatio B p L X) '' {lam : ι → ℝ | IsWeightSimplex L lam}) :=
  ⟨0, fun _ ⟨_, hlam, h⟩ ↦ h ▸ relMaxCritRatio_nonneg hlam.1⟩

/-- `relGammaStarOn B p L X` is nonnegative. -/
theorem relGammaStarOn_nonneg [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    0 ≤ relGammaStarOn B p L X := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rw [relGammaStarOn_def, IsWeightSimplex.eq_empty_of_empty, Set.image_empty, Real.sInf_empty]
  · rw [relGammaStarOn_def]
    refine le_csInf ((IsWeightSimplex.nonempty_of_nonempty hL).image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩; exact relMaxCritRatio_nonneg hlam.1

/-- `relGammaStarOn B p L X ≤ 1`. -/
theorem relGammaStarOn_le_one [DecidableEq α] {ι : Type*} (B : Finset (PartialImpl α))
    (p : ι → PartialImpl α) (L : Finset ι) (X : Finset α) :
    relGammaStarOn B p L X ≤ 1 := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rw [relGammaStarOn_def, IsWeightSimplex.eq_empty_of_empty, Set.image_empty, Real.sInf_empty]
    exact zero_le_one
  · obtain ⟨lam, hlam⟩ := IsWeightSimplex.nonempty_of_nonempty hL
    exact (csInf_le (relGammaStarOn_bddBelow B p L X) ⟨lam, hlam, rfl⟩).trans
      (relMaxCritRatio_le_one hlam.1)

/-- For any `lam` in the weight simplex on `L`, `relGammaStarOn B p L X ≤ relMaxCritRatio`. -/
theorem relGammaStarOn_le_of_mem [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} {X : Finset α} {lam : ι → ℝ}
    (hlam : IsWeightSimplex L lam) :
    relGammaStarOn B p L X ≤ relMaxCritRatio B p L X lam :=
  csInf_le (relGammaStarOn_bddBelow B p L X) ⟨lam, hlam, rfl⟩

/-- When `L` is nonempty and `X ⊆ closure B ∅`, `relGammaStarOn B p L X = 0`. -/
theorem relGammaStarOn_eq_zero_of_subset_closure_empty [DecidableEq α] {ι : Type*}
    (B : Finset (PartialImpl α)) (p : ι → PartialImpl α) {L : Finset ι} (hL : L.Nonempty)
    {X : Finset α} (hbot : X ⊆ closure B ∅) :
    relGammaStarOn B p L X = 0 := by
  obtain ⟨lam, hlam⟩ := IsWeightSimplex.nonempty_of_nonempty hL
  exact le_antisymm
    ((relGammaStarOn_le_of_mem hlam).trans_eq
      (relMaxCritRatio_eq_zero_of_subset_closure_empty B p L hbot lam))
    (relGammaStarOn_nonneg B p L X)

/-- When `L` is nonempty, `c ≤ relGammaStarOn B p L X` iff `c ≤ relMaxCritRatio B p L X lam` for
all `lam` in the weight simplex on `L`. -/
theorem le_relGammaStarOn_iff [DecidableEq α] {ι : Type*} {B : Finset (PartialImpl α)}
    {p : ι → PartialImpl α} {L : Finset ι} (hL : L.Nonempty) {X : Finset α} {c : ℝ} :
    c ≤ relGammaStarOn B p L X ↔
      ∀ lam : ι → ℝ, IsWeightSimplex L lam → c ≤ relMaxCritRatio B p L X lam := by
  rw [relGammaStarOn_def]
  refine ⟨fun hc lam hlam ↦ hc.trans (csInf_le (relGammaStarOn_bddBelow B p L X) ⟨lam, hlam, rfl⟩),
    fun h ↦ le_csInf ((IsWeightSimplex.nonempty_of_nonempty hL).image _) ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam

/-- When `L` is nonempty and `0 < ε`, there exists `lam` in `IsWeightSimplex L` with
`relMaxCritRatio B p L X lam < relGammaStarOn B p L X + ε`. -/
theorem exists_isWeightSimplex_relMaxCritRatio_lt [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} (hL : L.Nonempty)
    (X : Finset α) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ι → ℝ, IsWeightSimplex L lam ∧
      relMaxCritRatio B p L X lam < relGammaStarOn B p L X + ε := by
  have hne := (IsWeightSimplex.nonempty_of_nonempty hL).image (relMaxCritRatio B p L X)
  rw [relGammaStarOn_def]
  obtain ⟨_, ⟨lam, hlam, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨lam, hlam, hlt⟩

end CriticalThreshold

/-! ### Compactness Attainment of `γ*` (Proposition 6.2) -/

section Attainment

variable {α : Type*}

/-- **Proposition 6.2 (`prop:lambdastar`)**: for any nonempty premise family `(p, L)`, background
`B`, and attribute set `X`, there exists a weight-simplex vector `lam*` attaining
`relGammaStarOn B p L X` — i.e., satisfying `critRatio p L lam* Z ≤ relGammaStarOn B p L X`
(and equivalently `∑_{W_Z} lam* ≤ γ* ∑_{U_Z} lam*`) for every `B`-closed `Z` with `¬ X ⊆ Z`. -/
theorem exists_isWeightSimplex_relMaxCritRatio_eq [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} (hL : L.Nonempty)
    (X : Finset α) :
    ∃ lam : ι → ℝ, IsWeightSimplex L lam ∧
      relMaxCritRatio B p L X lam = relGammaStarOn B p L X := by
  classical
  let Δ : Set (↥L → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i : ↥L, v i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {v : ↥L → ℝ | ∀ i, 0 ≤ v i} := by
      have : {v : ↥L → ℝ | ∀ i, 0 ≤ v i} = ⋂ i : ↥L, {v : ↥L → ℝ | 0 ≤ v i} := by ext v; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {v : ↥L → ℝ | ∑ i : ↥L, v i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    intro v hv i _
    refine ⟨hv.1 i, ?_⟩
    have hle : v i ≤ ∑ j : ↥L, v j :=
      Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ i)
    linarith [hv.2]
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let gstar : ℝ := relGammaStarOn B p L X
  have hgstar_nn : 0 ≤ gstar := relGammaStarOn_nonneg B p L X
  have hex_seq : ∀ n : ℕ, ∃ lam : ι → ℝ, IsWeightSimplex L lam ∧
      relMaxCritRatio B p L X lam < gstar + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_isWeightSimplex_relMaxCritRatio_lt hL X (by positivity)
  choose seq hseq_simp hseq_lt using hex_seq
  let v : ℕ → (↥L → ℝ) := fun n i ↦ seq n i.1
  have hv_mem : ∀ n, v n ∈ Δ := fun n ↦
    ⟨fun i ↦ (hseq_simp n).nonneg i.2, by
      dsimp only [v]
      rw [Finset.sum_coe_sort L (seq n)]
      exact (hseq_simp n).sum_eq_one⟩
  obtain ⟨vstar, hvstar_mem, φ, hφ_mono, hφ_tendsto⟩ := hΔ_compact.tendsto_subseq hv_mem
  let lamStar : ι → ℝ := fun i ↦ if h : i ∈ L then vstar ⟨i, h⟩ else 0
  have hlamStar_simp : IsWeightSimplex L lamStar := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [lamStar, hi, ↓reduceDIte]
      exact hvstar_mem.1 ⟨i, hi⟩
    · rw [← Finset.sum_coe_sort L lamStar]
      have hcongr : ∑ i : ↥L, lamStar i.1 = ∑ i : ↥L, vstar i :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [lamStar, i.2, ↓reduceDIte]
      rw [hcongr]
      exact hvstar_mem.2
  refine ⟨lamStar, hlamStar_simp, le_antisymm ?_ (relGammaStarOn_le_of_mem hlamStar_simp)⟩
  rw [relMaxCritRatio_le_iff hgstar_nn]
  intro Z hZcl hXZ
  rw [critRatio_le_iff hlamStar_simp.1 hgstar_nn Z]
  let W_sub : Finset ↥L := Finset.univ.filter (fun i : ↥L ↦ (p i.1).Witnesses Z)
  let U_sub : Finset ↥L := Finset.univ.filter (fun i : ↥L ↦ (p i.1).Covers Z)
  have hW_eq : ∀ f : ↥L → ℝ,
      ∑ i ∈ witnessingPremises p L Z, (if h : i ∈ L then f ⟨i, h⟩ else 0) =
        ∑ i ∈ W_sub, f i := fun f ↦ by
    rw [witnessingPremises_eq_filter, Finset.sum_filter, ← Finset.sum_coe_sort L]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.2, ↓reduceDIte]
  have hU_eq : ∀ f : ↥L → ℝ,
      ∑ i ∈ coveringPremises p L Z, (if h : i ∈ L then f ⟨i, h⟩ else 0) =
        ∑ i ∈ U_sub, f i := fun f ↦ by
    rw [coveringPremises_eq_filter, Finset.sum_filter, ← Finset.sum_coe_sort L]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.2, ↓reduceDIte]
  have hW_seq : ∀ n, ∑ i ∈ witnessingPremises p L Z, seq n i = ∑ i ∈ W_sub, v n i := fun n ↦ by
    rw [← hW_eq (v n)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
    simp only [hiL, ↓reduceDIte, v]
  have hU_seq : ∀ n, ∑ i ∈ coveringPremises p L Z, seq n i = ∑ i ∈ U_sub, v n i := fun n ↦ by
    rw [← hU_eq (v n)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
    simp only [hiL, ↓reduceDIte, v]
  have hineq : ∀ n : ℕ,
      ∑ i ∈ W_sub, v (φ n) i ≤
        (gstar + 1 / ((φ n : ℝ) + 1)) * ∑ i ∈ U_sub, v (φ n) i := fun n ↦ by
    rw [← hW_seq (φ n), ← hU_seq (φ n)]
    have hc_nn : 0 ≤ gstar + 1 / ((φ n : ℝ) + 1) := by positivity
    exact (critRatio_le_iff (hseq_simp (φ n)).1 hc_nn Z).mp
      ((relMaxCritRatio_le_iff hc_nn).mp (hseq_lt (φ n)).le Z hZcl hXZ)
  have hcoord : ∀ i : ↥L, Filter.Tendsto (fun n ↦ v (φ n) i) Filter.atTop (nhds (vstar i)) :=
    fun i ↦ (tendsto_pi_nhds.mp hφ_tendsto) i
  have hW_lim : Filter.Tendsto (fun n ↦ ∑ i ∈ W_sub, v (φ n) i) Filter.atTop
      (nhds (∑ i ∈ W_sub, vstar i)) :=
    tendsto_finsetSum W_sub fun i _ ↦ hcoord i
  have hU_lim : Filter.Tendsto (fun n ↦ ∑ i ∈ U_sub, v (φ n) i) Filter.atTop
      (nhds (∑ i ∈ U_sub, vstar i)) :=
    tendsto_finsetSum U_sub fun i _ ↦ hcoord i
  have hinv_lim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hcoeff_lim : Filter.Tendsto (fun n : ℕ ↦ gstar + 1 / ((φ n : ℝ) + 1)) Filter.atTop
      (nhds gstar) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv_lim
  have hrhs_lim : Filter.Tendsto
      (fun n : ℕ ↦ (gstar + 1 / ((φ n : ℝ) + 1)) * ∑ i ∈ U_sub, v (φ n) i) Filter.atTop
      (nhds (gstar * ∑ i ∈ U_sub, vstar i)) :=
    hcoeff_lim.mul hU_lim
  have hle_lim : ∑ i ∈ W_sub, vstar i ≤ gstar * ∑ i ∈ U_sub, vstar i :=
    le_of_tendsto_of_tendsto hW_lim hrhs_lim (Filter.Eventually.of_forall hineq)
  simpa only [lamStar, hW_eq vstar, hU_eq vstar] using hle_lim

/-- **Proposition 6.2 (`prop:lambdastar`, explicit pointwise ratio & multiplicative forms)**:
there exists `lam* ∈ IsWeightSimplex L` such that for every `B`-closed `Z` with `¬ X ⊆ Z`,
both `critRatio p L lam* Z ≤ relGammaStarOn B p L X` and
`∑_{W_Z} lam* ≤ relGammaStarOn B p L X * ∑_{U_Z} lam*` hold. -/
theorem exists_isWeightSimplex_critRatio_le_relGammaStarOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} (hL : L.Nonempty)
    (X : Finset α) :
    ∃ lam : ι → ℝ, IsWeightSimplex L lam ∧
      ∀ Z : Finset α, closure B Z = Z → ¬ X ⊆ Z →
        critRatio p L lam Z ≤ relGammaStarOn B p L X ∧
          (∑ i ∈ witnessingPremises p L Z, lam i) ≤
            relGammaStarOn B p L X * (∑ i ∈ coveringPremises p L Z, lam i) := by
  obtain ⟨lam, hlam, heq⟩ := exists_isWeightSimplex_relMaxCritRatio_eq (B := B) (p := p) hL X
  have hnn : 0 ≤ relGammaStarOn B p L X := relGammaStarOn_nonneg B p L X
  refine ⟨lam, hlam, fun Z hZcl hXZ ↦ ?_⟩
  have hcr : critRatio p L lam Z ≤ relGammaStarOn B p L X :=
    (relMaxCritRatio_le_iff hnn).mp heq.le Z hZcl hXZ
  exact ⟨hcr, (critRatio_le_iff hlam.1 hnn Z).mp hcr⟩

end Attainment

/-! ### General Characterization for All Thresholds (Theorem 6.3 & Section 7) -/

section GeneralCharacterization

variable {α : Type*}

/-- If `lam ∈ IsWeightSimplex L` and `relMaxCritRatio B p L r₀.ante lam ≤ γ` alongside the
relative antecedent and consequent inclusions, then `lam` is a relative dual weight solution. -/
theorem isRelDualWeightSol_of_relMaxCritRatio_le [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {r₀ : PartialImpl α}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {lam : ι → ℝ} (hlam : IsWeightSimplex L lam)
    (hante : L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante)
    (hcons : ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons))
    (hmax : relMaxCritRatio B p L r₀.ante lam ≤ γ) :
    IsRelDualWeightSol B p L γ r₀ lam := by
  refine ⟨hlam.1, fun Z ↦ ?_⟩
  by_cases hZcl : closure B Z = Z
  · by_cases hwit : r₀.Witnesses Z
    · rw [relWeight_of_witnesses hZcl hwit]
      calc
        ∑ i ∈ L, lam i * relWeight B Z γ (p i) ≤ ∑ i ∈ L, lam i * (1 - γ) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (relWeight_le_one_sub hγ₁) (hlam.nonneg hi)
        _ = (∑ i ∈ L, lam i) * (1 - γ) := (Finset.sum_mul _ _ _).symm
        _ = 1 - γ := by rw [hlam.sum_eq_one, one_mul]
    · by_cases hvio : r₀.Violates Z
      · have hr₀_ante : r₀.ante ⊆ Z := (PartialImpl.violates_iff.mp hvio).1
        have hr₀_ncons : ¬ r₀.cons ⊆ Z := (PartialImpl.violates_iff.mp hvio).2
        have hcl_ante : closure B r₀.ante ⊆ Z := (closure_mono hr₀_ante).trans_eq hZcl
        have hvi_all : ∀ i ∈ L, (p i).Violates Z := fun i hi ↦ by
          rw [PartialImpl.violates_iff]
          refine ⟨(Finset.subset_biUnion_of_mem (fun j ↦ (p j).ante) hi).trans
            (hante.trans hcl_ante), fun hcons_i ↦ hr₀_ncons ?_⟩
          exact (hcons i hi).trans
            ((closure_mono (Finset.union_subset hr₀_ante hcons_i)).trans_eq hZcl)
        have hsum : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = -γ := by
          calc
            ∑ i ∈ L, lam i * relWeight B Z γ (p i) = ∑ i ∈ L, lam i * (-γ) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [relWeight_of_violates hZcl (hvi_all i hi)]
            _ = (∑ i ∈ L, lam i) * (-γ) := (Finset.sum_mul _ _ _).symm
            _ = -γ := by rw [hlam.sum_eq_one, one_mul]
        rw [relWeight_of_violates hZcl hvio, hsum]
      · have hncov : ¬ r₀.Covers Z := fun hcov ↦
          hvio (PartialImpl.violates_iff_covers_and_not_witnesses.mpr ⟨hcov, hwit⟩)
        have hnr₀ : ¬ r₀.ante ⊆ Z := PartialImpl.covers_iff.not.mp hncov
        have hmul := (critRatio_le_iff hlam.1 hγ₀ Z).mp
          ((relMaxCritRatio_le_iff hγ₀).mp hmax Z hZcl hnr₀)
        rw [relWeight_of_not_covers hncov, sum_relWeight_eq_witness_sub_mul_covers p L γ lam hZcl]
        linarith
  · rw [relWeight_of_not_closed hZcl]
    have hzero : ∑ i ∈ L, lam i * relWeight B Z γ (p i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [relWeight_of_not_closed hZcl, mul_zero]
    rw [hzero]

/-- **Section 7 (proper-entailment necessary conditions)**: whenever `(B, p, L)` properly entails
`r₀` at `γ ∈ (0, 1)` with `L` nonempty, homogeneity, the closure inclusions, and the critical
threshold bound all hold directly on `L` without subset search. -/
theorem relProperEntailsOn_conditions [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {L : Finset ι} {γ : ℝ}
    {r₀ : PartialImpl α} (hL : L.Nonempty) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hprop : RelProperEntailsOn B p L γ r₀) :
    RelEnforcesHomogeneityOn B p L ∧
      L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
      closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
      (∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) ∧
      relGammaStarOn B p L (closure B r₀.ante) ≤ γ := by
  obtain ⟨lam, hsol⟩ := (relEntailsOn_iff_exists_isRelDualWeightSol hγ₀.le hγ₁.le).mp hprop.1
  have hnice := relEnforcesHomogeneityOn_of_relProperEntailsOn hL hγ₀ hγ₁ hprop
  have hante : L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante :=
    Finset.biUnion_subset.mpr fun i hi ↦ hprop.premise_ante_subset_closure hγ₁ hL hi
  have hsupp : closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) := by
    rw [← subset_closure_iff_closure_subset]
    exact r₀.ante_subset_support.trans (hprop.support_subset_closure_biUnion hγ₁ hL)
  have hcons : ∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons) :=
    fun i hi ↦ hprop.cons_subset_closure_ante_union_cons hγ₁ hL hi
  have hsimplex : IsWeightSimplex L lam := ⟨hsol.1, hprop.sum_dualWeight_eq_one hsol hγ₁ hL⟩
  have hmax : relMaxCritRatio B p L r₀.ante lam ≤ γ := by
    rw [relMaxCritRatio_le_iff hγ₀.le]
    intro Z hZcl hnr₀
    rw [critRatio_le_iff hsol.1 hγ₀.le Z]
    have hle := hsol.le_relWeight Z
    rw [relWeight_of_not_covers (PartialImpl.covers_iff.not.mpr hnr₀),
      sum_relWeight_eq_witness_sub_mul_covers p L γ lam hZcl] at hle
    linarith
  have hgam : relGammaStarOn B p L (closure B r₀.ante) ≤ γ := by
    rw [relGammaStarOn_closure]
    exact (relGammaStarOn_le_of_mem hsimplex).trans hmax
  exact ⟨hnice, hante, hsupp, hcons, hgam⟩

/-- **Theorem 6.3 (`th:everygamma`, indexed `Finset` form)**: for any finite index set `K`,
`γ ∈ (0, 1)`, and arbitrary background `B`, relative entailment is equivalent to proper
sub-entailment, and to `r₀.cons ⊆ closure B r₀.ante` or the existence of a nonempty `L ⊆ K`
satisfying conditions (a)–(d), proved using Proposition 6.2 compactness attainment. -/
theorem relEntailsOn_tfae_indexed [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι}
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    List.TFAE
      [RelEntailsOn B p K γ r₀,
        ∃ L ⊆ K, RelProperEntailsOn B p L γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ L ⊆ K, L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
            L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
            (∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) ∧
            (closure B r₀.ante = closure B ∅ ∨
              relGammaStarOn B p L (closure B r₀.ante) ≤ γ)] := by
  tfae_have 1 → 2 := fun hEnt ↦ exists_minimal_relEntailsOn hEnt
  tfae_have 2 → 3 := by
    rintro ⟨L, hLK, hprop⟩
    rcases L.eq_empty_or_nonempty with rfl | hL
    · exact Or.inl ((relProperEntailsOn_empty_iff B p hγ₀ hγ₁.le).mp hprop)
    · obtain ⟨hnice, hante, hsupp, hcons, hgam⟩ := relProperEntailsOn_conditions hL hγ₀ hγ₁ hprop
      exact Or.inr ⟨L, hLK, hL, hnice, hante, hsupp, hcons, Or.inr hgam⟩
  tfae_have 3 → 1 := by
    rintro (hsub | ⟨L, hLK, hL, _, hante, _, hcons, hbot | hgam⟩)
    · exact relEntailsOn_of_cons_subset_closure B p K hγ₁.le hsub
    · obtain ⟨lam, hlam⟩ := IsWeightSimplex.nonempty_of_nonempty hL
      have hmax : relMaxCritRatio B p L r₀.ante lam ≤ γ := by
        rw [relMaxCritRatio_eq_zero_of_subset_closure_empty B p L
          (subset_closure_empty_iff.mpr hbot) lam]
        exact hγ₀.le
      exact relEntailsOn_mono hLK
        (isRelDualWeightSol_of_relMaxCritRatio_le hγ₀.le hγ₁.le hlam hante hcons hmax).relEntailsOn
    · obtain ⟨lamStar, hlamStar, hmax_eq⟩ :=
        exists_isWeightSimplex_relMaxCritRatio_eq (B := B) (p := p) hL r₀.ante
      rw [relGammaStarOn_closure] at hgam
      have hmax : relMaxCritRatio B p L r₀.ante lamStar ≤ γ := hmax_eq.le.trans hgam
      exact relEntailsOn_mono hLK
        (isRelDualWeightSol_of_relMaxCritRatio_le hγ₀.le hγ₁.le hlamStar hante hcons
          hmax).relEntailsOn
  tfae_finish

/-- Equivalence (1) ↔ (3) of Theorem 6.3 (`th:everygamma`, indexed `Finset` form). -/
theorem relEntailsOn_iff_relGammaStarOn [DecidableEq α] {ι : Type*}
    {B : Finset (PartialImpl α)} {p : ι → PartialImpl α} {K : Finset ι}
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    RelEntailsOn B p K γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        ∃ L ⊆ K, L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
          L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
          closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
          (∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) ∧
          (closure B r₀.ante = closure B ∅ ∨
            relGammaStarOn B p L (closure B r₀.ante) ≤ γ) :=
  (relEntailsOn_tfae_indexed hγ₀ hγ₁).out 1 3

/-- **Theorem 6.3 (`th:everygamma`, `Fin k` form)**: exact 1-to-1 statement of Theorem 6.3 for
`γ ∈ (0, 1)` and arbitrary background `B` (valid for all `k : ℕ`, including `k ≥ 1`). -/
theorem relEntailsOn_tfae [DecidableEq α] {k : ℕ} {B : Finset (PartialImpl α)}
    {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    List.TFAE
      [RelEntailsOn B p Finset.univ γ r₀,
        ∃ L : Finset (Fin k), RelProperEntailsOn B p L γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ L : Finset (Fin k), L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
            L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
            (∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) ∧
            (closure B r₀.ante = closure B ∅ ∨
              relGammaStar B (L.image p) (closure B r₀.ante) ≤ γ)] := by
  simpa only [Finset.subset_univ, true_and, relGammaStarOn_image] using
    relEntailsOn_tfae_indexed (B := B) (p := p) (K := Finset.univ) (r₀ := r₀) hγ₀ hγ₁

/-- Equivalence (1) ↔ (3) of Theorem 6.3 (`th:everygamma`, `Fin k` form). -/
theorem relEntailsOn_iff_relGammaStar [DecidableEq α] {k : ℕ}
    {B : Finset (PartialImpl α)} {p : Fin k → PartialImpl α} {r₀ : PartialImpl α} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    RelEntailsOn B p Finset.univ γ r₀ ↔
      r₀.cons ⊆ closure B r₀.ante ∨
        ∃ L : Finset (Fin k), L.Nonempty ∧ RelEnforcesHomogeneityOn B p L ∧
          L.biUnion (fun i ↦ (p i).ante) ⊆ closure B r₀.ante ∧
          closure B r₀.ante ⊆ closure B (L.biUnion (fun i ↦ (p i).support)) ∧
          (∀ i ∈ L, r₀.cons ⊆ closure B (r₀.ante ∪ (p i).cons)) ∧
          (closure B r₀.ante = closure B ∅ ∨
            relGammaStar B (L.image p) (closure B r₀.ante) ≤ γ) :=
  (relEntailsOn_tfae hγ₀ hγ₁).out 1 3

/-- **Theorem 6.3 (`th:everygamma`, `Finset` form)**: unindexed version for any finite `Γ`. -/
theorem relEntails_tfae [DecidableEq α] {B Γ : Finset (PartialImpl α)}
    {r₀ : PartialImpl α} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    List.TFAE
      [RelEntails B Γ γ r₀,
        ∃ Δ ⊆ Γ, RelProperEntails B Δ γ r₀,
        r₀.cons ⊆ closure B r₀.ante ∨
          ∃ Δ ⊆ Γ, Δ.Nonempty ∧ RelEnforcesHomogeneity B Δ ∧
            Δ.biUnion PartialImpl.ante ⊆ closure B r₀.ante ∧
            closure B r₀.ante ⊆ closure B (Δ.biUnion PartialImpl.support) ∧
            (∀ r ∈ Δ, r₀.cons ⊆ closure B (r₀.ante ∪ r.cons)) ∧
            (closure B r₀.ante = closure B ∅ ∨
              relGammaStar B Δ (closure B r₀.ante) ≤ γ)] := by
  exact relEntailsOn_tfae_indexed (B := B) (p := id) (K := Γ) hγ₀ hγ₁

end GeneralCharacterization

end Papers.arxiv_1501_04826
