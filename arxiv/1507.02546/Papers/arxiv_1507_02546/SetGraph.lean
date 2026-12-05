module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "A
   Study on Edge-Set Graphs of Certain Graphs", arXiv:1507.02546 (v1),
   https://arxiv.org/abs/1507.02546v1, DOI: https://doi.org/10.5120/ijca2015906385. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02546.Defs

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Degree Results for Set-Graphs

Formalization of the Section 1 degree results on the set-graph `setGraph α` from Johan Kok,
N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs*
(`arXiv:1507.02546v1`), under standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.

## Main declarations

- `setGraph_degree_eq_of_card_eq`: equal-cardinality subsets yield vertices of equal degree.
- `subsetsContaining`, `setGraph_degree_eq_inclusion_exclusion`: inclusion-exclusion formula for
  the degree of any vertex in `setGraph α`.
- `setGraph_degree_bounds`, `setGraph_minDegree_eq`, `setGraph_maxDegree_eq`,
  `setGraph_maxDegree_eq_two_mul_minDegree`: sharp bounds, exact minimum and maximum degrees, and
  the relation $\Delta(G_{A^{(n)}}) = 2 \delta(G_{A^{(n)}})$.
- `setGraph_degree_eq_maxDegree_iff`, `setGraph_maxDegree_even`, `setGraph_minDegree_odd`,
  `setGraph_minDegree_unit`: uniqueness of the maximum-degree vertex and parity of $\Delta$ and
  $\delta$ (including the $n = 1$ edge case where $\delta = 0$).

## Source correspondence

- `Thm1.2` (`Edge_Set_Graphs_Sudev.tex:90-92`): `setGraph_degree_eq_of_card_eq`.
- `T-DSG1` (`Edge_Set_Graphs_Sudev.tex:98-100`): `subsetsContaining`,
  `setGraph_degree_eq_inclusion_exclusion`.
- `T-DSG2` (`Edge_Set_Graphs_Sudev.tex:104-106`): `setGraph_degree_bounds`,
  `setGraph_minDegree_eq`, `setGraph_maxDegree_eq`, `setGraph_maxDegree_eq_two_mul_minDegree`.
- Section 1 remarks (`Edge_Set_Graphs_Sudev.tex:108`): `setGraph_degree_eq_maxDegree_iff`,
  `setGraph_maxDegree_even`, `setGraph_minDegree_odd`, `setGraph_minDegree_unit`.

## Statement notes

- In `T-DSG1` (`Edge_Set_Graphs_Sudev.tex:99`), the indexing set $J$ is written as
  $\emptyset \ne J \subseteq \{0, 1, 2, \dots, k\}$; for a $k$-element subset $S$, the intended
  index set ranges over nonempty subsets $J \subseteq S$ (1-indexed over the elements of $S$).
- In `Edge_Set_Graphs_Sudev.tex:108`, $\delta(G_{A^{(n)}})$ is stated to be always odd; for
  $n = 1$ (`Unit`), `setGraph_minDegree_unit` shows $\delta = 2^0 - 1 = 0$ is even, so oddness
  requires $n \ge 2$ (`setGraph_minDegree_odd`).
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

/-- Vertices corresponding to subsets of equal cardinality have the same degree in
`setGraph α`. -/
theorem setGraph_degree_eq_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {S T : NonemptySubset α} (hcard : S.1.card = T.1.card) :
    (setGraph α).degree S = (setGraph α).degree T := by
  rw [setGraph_degree_eq S, setGraph_degree_eq T, hcard]

/-- The finset of all subsets of `α` containing a given element `a : α`. -/
def subsetsContaining {α : Type*} [Fintype α] [DecidableEq α] (a : α) : Finset (Finset α) :=
  Finset.univ.filter fun T : Finset α ↦ a ∈ T

/-- Definitional expansion of `subsetsContaining`. -/
theorem subsetsContaining_def {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    subsetsContaining a = Finset.univ.filter fun T : Finset α ↦ a ∈ T := by
  unfold subsetsContaining; rfl

/-- Membership characterization for `subsetsContaining`. -/
@[simp, grind =]
theorem mem_subsetsContaining {α : Type*} [Fintype α] [DecidableEq α] (a : α) (T : Finset α) :
    T ∈ subsetsContaining a ↔ a ∈ T := by
  rw [subsetsContaining_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- Inclusion-exclusion formula for the degree of a vertex `S` in `setGraph α`. -/
theorem setGraph_degree_eq_inclusion_exclusion {α : Type*} [Fintype α] [DecidableEq α]
    (S : NonemptySubset α) :
    ((setGraph α).degree S : ℤ) =
      (∑ J : S.1.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.1.card - 1) *
          ((J.1.inf' (Finset.mem_filter.mp J.2).2 subsetsContaining).card : ℤ)) - 1 := by
  have hdeg : ((setGraph α).degree S : ℤ) =
      ((S.1.biUnion subsetsContaining).card : ℤ) - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hSmem : S.1 ∈ S.1.biUnion subsetsContaining := by
      obtain ⟨a, ha⟩ := S.2
      exact Finset.mem_biUnion.mpr ⟨a, ha, (mem_subsetsContaining a S.1).mpr ha⟩
    have hcard_erase : ((setGraph α).neighborFinset S).card =
        ((S.1.biUnion subsetsContaining).erase S.1).card := by
      refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun T hT ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset, setGraph_adj] at hT
        obtain ⟨hne, hnd⟩ := hT
        obtain ⟨a, haS, haT⟩ := Finset.not_disjoint_iff.mp hnd
        refine Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h.symm), ?_⟩
        exact Finset.mem_biUnion.mpr ⟨a, haS, (mem_subsetsContaining a T.1).mpr haT⟩
      · obtain ⟨hne, hTmem⟩ := Finset.mem_erase.mp hT
        obtain ⟨a, haS, haT⟩ := Finset.mem_biUnion.mp hTmem
        have haT' : a ∈ T := (mem_subsetsContaining a T).mp haT
        refine ⟨⟨T, ⟨a, haT'⟩⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset, setGraph_adj]
        exact ⟨fun h ↦ hne (congrArg Subtype.val h).symm,
          Finset.not_disjoint_iff.mpr ⟨a, haS, haT'⟩⟩
    rw [hcard_erase, Finset.card_erase_of_mem hSmem]
    have hpos : 1 ≤ (S.1.biUnion subsetsContaining).card := Finset.card_pos.mpr ⟨S.1, hSmem⟩
    omega
  rw [hdeg, Finset.inclusion_exclusion_card_biUnion]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hJne : 1 ≤ J.1.card := Finset.card_pos.mpr (Finset.mem_filter.mp J.2).2
  have hpow : (-1 : ℤ) ^ (J.1.card + 1) = (-1 : ℤ) ^ (J.1.card - 1) := by
    have heq : J.1.card + 1 = (J.1.card - 1) + 2 := by omega
    rw [heq, pow_add]
    norm_num
  rw [hpow]

/-- Lower and upper bounds for the degree of any vertex in `setGraph α` over a nonempty finite
type `α`: $2^{|\alpha|-1} - 1 \le \deg(S) \le 2(2^{|\alpha|-1} - 1)$. -/
theorem setGraph_degree_bounds {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (S : NonemptySubset α) :
    2 ^ (Fintype.card α - 1) - 1 ≤ (setGraph α).degree S ∧
      (setGraph α).degree S ≤ 2 * (2 ^ (Fintype.card α - 1) - 1) := by
  rw [setGraph_degree_eq S]
  have hn : 1 ≤ Fintype.card α := Fintype.card_pos
  have hS1 : 1 ≤ S.1.card := Finset.card_pos.mpr S.2
  have hSn : S.1.card ≤ Fintype.card α := Finset.card_le_univ S.1
  have hpow_le : 2 ^ (Fintype.card α - S.1.card) ≤ 2 ^ (Fintype.card α - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_ge : 1 ≤ 2 ^ (Fintype.card α - S.1.card) := Nat.one_le_two_pow
  have hpow_half : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
  have hpow_full : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  omega

/-- Exact minimum degree of `setGraph α` for a nonempty finite type `α`. -/
theorem setGraph_minDegree_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (setGraph α).minDegree = 2 ^ (Fintype.card α - 1) - 1 := by
  have hne : Nonempty (NonemptySubset α) := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  refine le_antisymm ?_
    ((setGraph α).le_minDegree_of_forall_le_degree _ fun S ↦ (setGraph_degree_bounds S).1)
  let a : α := Classical.arbitrary α
  let S₀ : NonemptySubset α := ⟨{a}, Finset.singleton_nonempty a⟩
  have hmin := (setGraph α).minDegree_le_degree S₀
  have hdeg : (setGraph α).degree S₀ = 2 ^ (Fintype.card α - 1) - 1 := by
    rw [setGraph_degree_eq S₀, Finset.card_singleton]
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
    omega
  omega

/-- Exact maximum degree of `setGraph α` for a nonempty finite type `α`. -/
theorem setGraph_maxDegree_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (setGraph α).maxDegree = 2 * (2 ^ (Fintype.card α - 1) - 1) := by
  refine le_antisymm
    ((setGraph α).maxDegree_le_of_forall_degree_le _ fun S ↦ (setGraph_degree_bounds S).2) ?_
  let U : NonemptySubset α := ⟨Finset.univ, Finset.univ_nonempty⟩
  have hmax := (setGraph α).degree_le_maxDegree U
  have hdeg : (setGraph α).degree U = 2 * (2 ^ (Fintype.card α - 1) - 1) := by
    rw [setGraph_degree_eq U]
    change 2 ^ Fintype.card α - 2 ^ (Fintype.card α - Finset.univ.card) - 1 =
      2 * (2 ^ (Fintype.card α - 1) - 1)
    rw [Finset.card_univ, Nat.sub_self, pow_zero]
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
    omega
  omega

/-- For any nonempty finite type `α`, $\Delta(G_\alpha) = 2 \delta(G_\alpha)$. -/
theorem setGraph_maxDegree_eq_two_mul_minDegree {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] :
    (setGraph α).maxDegree = 2 * (setGraph α).minDegree := by
  rw [setGraph_maxDegree_eq, setGraph_minDegree_eq]

/-- A vertex `S` of `setGraph α` attains the maximum degree if and only if `S` corresponds to the
full set `Finset.univ`. -/
theorem setGraph_degree_eq_maxDegree_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (S : NonemptySubset α) :
    (setGraph α).degree S = (setGraph α).maxDegree ↔ S = ⟨Finset.univ, Finset.univ_nonempty⟩ := by
  constructor
  · intro hdeg
    rw [setGraph_degree_eq S, setGraph_maxDegree_eq] at hdeg
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (Fintype.card α - S.1.card) := Nat.one_le_two_pow
    have h2le_full : 2 ^ (Fintype.card α - S.1.card) ≤ 2 ^ (Fintype.card α - 1) :=
      Nat.pow_le_pow_right (by omega) (by have := Finset.card_pos.mpr S.2; omega)
    have hpow_eq : 2 ^ (Fintype.card α - S.1.card) = 1 := by omega
    have hexp : Fintype.card α - S.1.card = 0 := by
      by_contra hne
      have hge : 1 ≤ Fintype.card α - S.1.card := Nat.pos_of_ne_zero hne
      have h2le : 2 ≤ 2 ^ (Fintype.card α - S.1.card) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Fintype.card α - S.1.card) := Nat.pow_le_pow_right (by omega) hge
      omega
    have hcard : S.1.card = Fintype.card α :=
      le_antisymm (Finset.card_le_univ S.1) (by omega)
    exact Subtype.ext (Finset.eq_univ_of_card S.1 hcard)
  · intro hS
    subst hS
    rw [setGraph_degree_eq, setGraph_maxDegree_eq]
    change 2 ^ Fintype.card α - 2 ^ (Fintype.card α - Finset.univ.card) - 1 =
      2 * (2 ^ (Fintype.card α - 1) - 1)
    rw [Finset.card_univ, Nat.sub_self, pow_zero]
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h1 : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
    omega

/-- The maximum degree of `setGraph α` is always even. -/
theorem setGraph_maxDegree_even {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Even (setGraph α).maxDegree := by
  rw [setGraph_maxDegree_eq]
  exact even_two_mul _

/-- The minimum degree of `setGraph α` is odd whenever `2 ≤ Fintype.card α`. -/
theorem setGraph_minDegree_odd {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    Odd (setGraph α).minDegree := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [setGraph_minDegree_eq]
  have h1 : 1 ≤ Fintype.card α - 1 := by omega
  have heven : Even (2 ^ (Fintype.card α - 1)) :=
    even_two.pow_of_ne_zero (by omega)
  have hle : 1 ≤ 2 ^ (Fintype.card α - 1) := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - 1, by omega⟩

/-- On a `Unit` ground set (`n = 1`), `setGraph Unit` has minimum degree `0` (even), showing that
`2 ≤ Fintype.card α` is necessary for `setGraph_minDegree_odd`. -/
theorem setGraph_minDegree_unit : (setGraph Unit).minDegree = 0 := by
  rw [setGraph_minDegree_eq, Fintype.card_unit]
  norm_num

end

end Papers.arxiv_1507_02546
