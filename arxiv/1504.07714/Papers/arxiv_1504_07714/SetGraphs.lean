module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "On
   the Pythagorean Holes of Certain Graphs", arXiv:1504.07714 (v1),
   https://arxiv.org/abs/1504.07714. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_07714.Defs

/-!
# Set-Graphs and Their Pythagorean Holes

Formalization of Section 1 (Theorems 1.2 and 1.3) and Section 3 (Lemma 3.1 and Theorem 3.2) of
Kok, Sudev, and Chithra (`arXiv:1504.07714v1`), proved under standard Lean axioms.

## Main declarations

- `card_setGraphVertex`, `degree_setGraph`: vertex count `2 ^ |A| - 1` and exact degree
  formula `2 ^ |A| - 2 ^ (|A| - |S|) - 1` in `setGraph A`.
- `degree_setGraph_bounds`, `maxDegree_setGraph`, `minDegree_setGraph`,
  `maxDegree_setGraph_eq_two_mul_minDegree`, `even_degree_setGraph_iff`: Theorem 1.2 on extremal
  degrees `Δ(G_A) = 2 * δ(G_A)` and uniqueness of the even-degree top vertex `A`.
- `clique_card_le_setGraph`, `card_largestCliques_setGraphFin_two`,
  `card_largestCliques_setGraphFin_three`, `eight_le_card_largestCliques_setGraphFin_four`:
  Theorem 1.3 on maximum cliques of size `2 ^ (n - 1)`, together with the `n = 4` counterexample
  exhibiting at least `8` cliques of size `8` (exceeding `2 * 4 - 2 = 6`).
- `setGraph_degree_triangle_ineq`: Lemma 3.1 showing strict degree triples satisfy the
  triangle inequality `d_u + d_v > d_w`.
- `setGraph_no_pythagoreanHole`, `pythagoreanHoleNumber_setGraph`: Theorem 3.2 proving that
  every set-graph has Pythagorean hole number `0`.
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph

public section

/-- Canonical `Fintype` instance on `SetGraphVertex A` via non-empty subsets in `A.powerset`. -/
instance instFintypeSetGraphVertex {α : Type*} [DecidableEq α] (A : Finset α) :
    Fintype (SetGraphVertex A) :=
  Fintype.ofEquiv {S : Finset α // S ∈ A.powerset.erase ∅}
    (Equiv.subtypeEquivRight fun S ↦ by
      simp [Finset.nonempty_iff_ne_empty, and_comm])

/-! ### Vertex Count and Exact Degree Formula -/

/-- A set-graph on a finite ground set `A` has `2 ^ |A| - 1` vertices (`Paper-3-Revised.tex:96`). -/
theorem card_setGraphVertex {α : Type*} [DecidableEq α] (A : Finset α) :
    Fintype.card (SetGraphVertex A) = 2 ^ A.card - 1 := by
  have heq : Fintype.card (SetGraphVertex A) =
      Fintype.card {S : Finset α // S ∈ A.powerset.erase ∅} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun S ↦ by
      simp [Finset.nonempty_iff_ne_empty, and_comm]).symm
  rw [heq, Fintype.card_coe, Finset.card_erase_of_mem (by simp), Finset.card_powerset]

private lemma card_disjoint_vertices {α : Type*} [DecidableEq α] (A : Finset α)
    (S : SetGraphVertex A) :
    (Finset.univ.filter fun T : SetGraphVertex A ↦ T.1 ⊆ A \ S.1).card =
      2 ^ (A.card - S.1.card) - 1 := by
  have hbij : (Finset.univ.filter fun T : SetGraphVertex A ↦ T.1 ⊆ A \ S.1).card =
      ((A \ S.1).powerset.erase ∅).card := by
    refine Finset.card_bij (fun T _ ↦ T.1) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simp [hT, Finset.nonempty_iff_ne_empty.mp T.2.2]
    · intro T₁ _ T₂ _ h
      exact Subtype.ext h
    · intro X hX
      simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset] at hX
      have hsubA : X ⊆ A := hX.2.trans Finset.sdiff_subset
      refine ⟨⟨X, hsubA, Finset.nonempty_iff_ne_empty.mpr hX.1⟩, ?_, rfl⟩
      simp [hX.2]
  rw [hbij, Finset.card_erase_of_mem (by simp), Finset.card_powerset,
    Finset.card_sdiff_of_subset S.2.1]

/-- Exact degree formula in `setGraph A`: a non-empty subset `S ⊆ A` has degree
`2 ^ |A| - 2 ^ (|A| - |S|) - 1` (`Paper-3-Revised.tex:96, 100-102`). -/
theorem degree_setGraph {α : Type*} [DecidableEq α] (A : Finset α) (S : SetGraphVertex A) :
    (setGraph A).degree S = 2 ^ A.card - 2 ^ (A.card - S.1.card) - 1 := by
  have hpart := Finset.card_add_card_compl ((setGraph A).neighborFinset S)
  rw [card_setGraphVertex A, SimpleGraph.card_neighborFinset_eq_degree] at hpart
  have hcompl : ((setGraph A).neighborFinset S)ᶜ =
      insert S (Finset.univ.filter fun T : SetGraphVertex A ↦ T.1 ⊆ A \ S.1) := by
    ext T
    simp only [Finset.mem_compl, mem_neighborFinset, setGraph_adj_iff, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hnot
      by_cases hTS : T = S
      · exact Or.inl hTS
      · right
        have hdisj : Disjoint T.1 S.1 := by
          rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm,
            ← Finset.not_nonempty_iff_eq_empty]
          exact fun hinter ↦ hnot ⟨Ne.symm hTS, hinter⟩
        exact Finset.subset_sdiff.mpr ⟨T.2.1, hdisj⟩
    · rintro (rfl | hsub)
      · exact fun h ↦ h.1 rfl
      · rintro ⟨_, hinter⟩
        rcases Finset.subset_sdiff.mp hsub with ⟨_, hdisj⟩
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm] at hdisj
        simp [hdisj] at hinter
  have hnotmem : S ∉ (Finset.univ.filter fun T : SetGraphVertex A ↦ T.1 ⊆ A \ S.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hsub
    rcases S.2.2 with ⟨x, hx⟩
    exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
  rw [hcompl, Finset.card_insert_of_notMem hnotmem, card_disjoint_vertices A S] at hpart
  have hpow1 : 1 ≤ 2 ^ (A.card - S.1.card) := Nat.one_le_two_pow
  omega

/-! ### Theorem 1.2: Extremal Degrees and Unique Even-Degree Vertex -/

/-- Bounds on vertex degrees in `setGraph A` for `1 ≤ |A|` (`Paper-3-Revised.tex:100-102`). -/
theorem degree_setGraph_bounds {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 1 ≤ A.card) (S : SetGraphVertex A) :
    2 ^ (A.card - 1) - 1 ≤ (setGraph A).degree S ∧ (setGraph A).degree S ≤ 2 ^ A.card - 2 := by
  have hScard1 : 1 ≤ S.1.card := Finset.card_pos.mpr S.2.2
  have hScardA : S.1.card ≤ A.card := Finset.card_le_card S.2.1
  have hle1 : 2 ^ (A.card - S.1.card) ≤ 2 ^ (A.card - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hge1 : 1 ≤ 2 ^ (A.card - S.1.card) := Nat.one_le_two_pow
  have hpowA : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hA, pow_succ']
  rw [degree_setGraph A S]
  omega

/-- Maximum degree of `setGraph A` for `1 ≤ |A|` (`Paper-3-Revised.tex:100-102`). -/
theorem maxDegree_setGraph {α : Type*} [DecidableEq α] (A : Finset α) (hA : 1 ≤ A.card) :
    (setGraph A).maxDegree = 2 ^ A.card - 2 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun S ↦
      (degree_setGraph_bounds A hA S).2
  · let S_top : SetGraphVertex A := ⟨A, Finset.Subset.rfl, Finset.card_pos.mp (by omega)⟩
    have htop : (setGraph A).degree S_top = 2 ^ A.card - 2 := by
      rw [degree_setGraph A S_top]
      simp only [S_top, Nat.sub_self, pow_zero]
      omega
    exact htop ▸ (setGraph A).degree_le_maxDegree S_top

/-- Minimum degree of `setGraph A` for `1 ≤ |A|` (`Paper-3-Revised.tex:100-102`). -/
theorem minDegree_setGraph {α : Type*} [DecidableEq α] (A : Finset α) (hA : 1 ≤ A.card) :
    (setGraph A).minDegree = 2 ^ (A.card - 1) - 1 := by
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a, ha⟩
  let S_bot : SetGraphVertex A :=
    ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty a⟩
  have : Nonempty (SetGraphVertex A) := ⟨S_bot⟩
  refine le_antisymm ?_ ?_
  · have hbot : (setGraph A).degree S_bot = 2 ^ (A.card - 1) - 1 := by
      rw [degree_setGraph A S_bot]
      have hpowA : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hA, pow_succ']
      simp only [S_bot, Finset.card_singleton]
      omega
    exact hbot ▸ (setGraph A).minDegree_le_degree S_bot
  · exact SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun S ↦
      (degree_setGraph_bounds A hA S).1

/-- Theorem 1.2 (`Paper-3-Revised.tex:100-102`): `Δ(G_A) = 2 * δ(G_A)` for every non-empty `A`. -/
theorem maxDegree_setGraph_eq_two_mul_minDegree {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 1 ≤ A.card) :
    (setGraph A).maxDegree = 2 * (setGraph A).minDegree := by
  rw [maxDegree_setGraph A hA, minDegree_setGraph A hA]
  have hpowA : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hA, pow_succ']
  have hge1 : 1 ≤ 2 ^ (A.card - 1) := Nat.one_le_two_pow
  omega

/-- The top subset `A` is the unique vertex of even degree in `setGraph A` for `1 ≤ |A|`
(`Paper-3-Revised.tex:104, 285`). -/
theorem even_degree_setGraph_iff {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 1 ≤ A.card) (S : SetGraphVertex A) :
    Even ((setGraph A).degree S) ↔ S.1 = A := by
  rw [degree_setGraph A S]
  have hpowA : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hA, pow_succ']
  have hge1 : 1 ≤ 2 ^ (A.card - 1) := Nat.one_le_two_pow
  constructor
  · intro hev
    by_contra hne
    have hScard1 : 1 ≤ S.1.card := Finset.card_pos.mpr S.2.2
    have hlt : S.1.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨S.2.1, hne⟩)
    have hsubpos : 1 ≤ A.card - S.1.card := by omega
    have hpowS : 2 ^ (A.card - S.1.card) = 2 * 2 ^ (A.card - S.1.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsubpos, pow_succ']
    have hle : 2 ^ (A.card - S.1.card) ≤ 2 ^ (A.card - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rcases hev with ⟨k, hk⟩
    omega
  · intro hSA
    rw [hSA, Nat.sub_self, pow_zero]
    refine ⟨2 ^ (A.card - 1) - 1, ?_⟩
    omega

/-! ### Theorem 1.3: Maximum Cliques and the `n = 4` Counterexample -/

/-- Every clique in `setGraph A` has size at most `2 ^ (|A| - 1)` (`Paper-3-Revised.tex:106-108`),
since complementary subsets `S` and `A \ S` are disjoint and cannot both lie in a clique. -/
theorem clique_card_le_setGraph {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 1 ≤ A.card) {C : Finset (SetGraphVertex A)} (hC : (setGraph A).IsClique C) :
    C.card ≤ 2 ^ (A.card - 1) := by
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a, ha⟩
  let f : SetGraphVertex A → Finset α := fun S ↦ if a ∈ S.1 then S.1 else A \ S.1
  let target : Finset (Finset α) := A.powerset.filter fun X ↦ a ∈ X
  have hf_mem : ∀ S ∈ C, f S ∈ target := by
    intro S _
    simp only [f, target, Finset.mem_filter, Finset.mem_powerset]
    split_ifs with haS
    · exact ⟨S.2.1, haS⟩
    · exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨ha, haS⟩⟩
  have hf_inj : Set.InjOn f C := by
    intro S hSC T hTC hfeq
    by_cases haS : a ∈ S.1 <;> by_cases haT : a ∈ T.1
    · have hST : S.1 = T.1 := by simpa [f, haS, haT] using hfeq
      exact Subtype.ext hST
    · exfalso
      have hST : S.1 = A \ T.1 := by simpa [f, haS, haT] using hfeq
      have hne : S ≠ T := fun h ↦ haT (h ▸ haS)
      have hadj := hC hSC hTC hne
      rw [setGraph_adj_iff] at hadj
      rcases hadj.2 with ⟨x, hx⟩
      rw [hST, Finset.mem_inter, Finset.mem_sdiff] at hx
      exact hx.1.2 hx.2
    · exfalso
      have hST : A \ S.1 = T.1 := by simpa [f, haS, haT] using hfeq
      have hne : S ≠ T := fun h ↦ haS (h ▸ haT)
      have hadj := hC hSC hTC hne
      rw [setGraph_adj_iff] at hadj
      rcases hadj.2 with ⟨x, hx⟩
      rw [← hST, Finset.mem_inter, Finset.mem_sdiff] at hx
      exact hx.2.2 hx.1
    · have hST : A \ S.1 = A \ T.1 := by simpa [f, haS, haT] using hfeq
      have hST' : S.1 = T.1 := by
        rw [← Finset.sdiff_sdiff_eq_self S.2.1, ← Finset.sdiff_sdiff_eq_self T.2.1, hST]
      exact Subtype.ext hST'
  have htarget_card : target.card = 2 ^ (A.card - 1) := by
    have hbij : target.card = (A.erase a).powerset.card := by
      refine Finset.card_bij (fun X _ ↦ X.erase a) ?_ ?_ ?_
      · intro X hX
        simp only [target, Finset.mem_filter, Finset.mem_powerset] at hX
        simp only [Finset.mem_powerset]
        exact Finset.erase_subset_erase a hX.1
      · intro X₁ hX₁ X₂ hX₂ h
        simp only [target, Finset.mem_filter] at hX₁ hX₂
        rw [← Finset.insert_erase hX₁.2, ← Finset.insert_erase hX₂.2, h]
      · intro Y hY
        simp only [Finset.mem_powerset] at hY
        refine ⟨insert a Y, ?_, ?_⟩
        · simp only [target, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or,
            and_true]
          exact Finset.insert_subset ha (hY.trans (Finset.erase_subset a A))
        · have haY : a ∉ Y := fun haY ↦ (Finset.mem_erase.mp (hY haY)).1 rfl
          exact Finset.erase_insert haY
    rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem ha]
  calc
    C.card ≤ target.card := Finset.card_le_card_of_injOn (f := f) hf_mem hf_inj
    _ = 2 ^ (A.card - 1) := htarget_card

/-- For `n = 2`, `setGraphFin 2` has `2 * 2 - 2 = 2` maximum cliques of size `2`
(`Paper-3-Revised.tex:106-108`). -/
theorem card_largestCliques_setGraphFin_two :
    ((setGraphFin 2).cliqueFinset 2).card = 2 * 2 - 2 := by
  decide

/-- For `n = 3`, `setGraphFin 3` has `2 * 3 - 2 = 4` maximum cliques of size `4`
(`Paper-3-Revised.tex:106-108`). -/
theorem card_largestCliques_setGraphFin_three :
    ((setGraphFin 3).cliqueFinset 4).card = 2 * 3 - 2 := by
  decide

private abbrev SetGraph4Vertex : Type :=
  SetGraphVertex (Finset.univ : Finset (Fin 4))

private def starClique4 (i : Fin 4) : Finset SetGraph4Vertex :=
  Finset.univ.filter fun S ↦ i ∈ S.1

private def threshClique4 (i : Fin 4) : Finset SetGraph4Vertex :=
  Finset.univ.filter fun S ↦ 2 ≤ (S.1 \ {i}).card

private lemma starClique4_mem_cliqueFinset (i : Fin 4) :
    starClique4 i ∈ (setGraphFin 4).cliqueFinset 8 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro S hS T hT hne
    rw [Finset.mem_coe] at hS hT
    simp only [starClique4, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    rw [setGraph_adj_iff]
    exact ⟨hne, ⟨i, Finset.mem_inter.mpr ⟨hS, hT⟩⟩⟩
  · have hbij : (starClique4 i).card =
        ((Finset.univ : Finset (Fin 4)).powerset.filter fun X ↦ i ∈ X).card := by
      refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
      · intro S hS
        simp only [starClique4, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp [hS]
      · intro S₁ _ S₂ _ h
        exact Subtype.ext h
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_powerset] at hX
        refine ⟨⟨X, hX.1, ⟨i, hX.2⟩⟩, ?_, rfl⟩
        simp [starClique4, hX.2]
    rw [hbij]
    revert i
    decide

private lemma threshClique4_mem_cliqueFinset (i : Fin 4) :
    threshClique4 i ∈ (setGraphFin 4).cliqueFinset 8 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro S hS T hT hne
    rw [Finset.mem_coe] at hS hT
    simp only [threshClique4, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    rw [setGraph_adj_iff]
    refine ⟨hne, ?_⟩
    have hunion : ((S.1 \ {i}) ∪ (T.1 \ {i})).card ≤ (Finset.univ.erase i : Finset (Fin 4)).card :=
      Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hx
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        rcases hx with ⟨_, hxi⟩ | ⟨_, hxi⟩ <;> exact hxi
    have herase : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hinter := Finset.card_union_add_card_inter (S.1 \ {i}) (T.1 \ {i})
    have hpos : 0 < ((S.1 \ {i}) ∩ (T.1 \ {i})).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.1.1, hx.2.1⟩⟩
  · have hbij : (threshClique4 i).card =
        ((Finset.univ : Finset (Fin 4)).powerset.filter fun X ↦ 2 ≤ (X \ {i}).card).card := by
      refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
      · intro S hS
        simp only [threshClique4, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp [hS]
      · intro S₁ _ S₂ _ h
        exact Subtype.ext h
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_powerset] at hX
        have hpos : 0 < X.card := by
          have hsub : (X \ {i}).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
          omega
        refine ⟨⟨X, hX.1, Finset.card_pos.mp hpos⟩, ?_, rfl⟩
        simp [threshClique4, hX.2]
    rw [hbij]
    revert i
    decide

private lemma starClique4_injective : Function.Injective starClique4 := by
  intro i j h
  have hi : (⟨{i}, Finset.subset_univ _, Finset.singleton_nonempty i⟩ : SetGraph4Vertex) ∈
      starClique4 j := by
    rw [← h]
    simp [starClique4]
  simp only [starClique4, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
    true_and] at hi
  exact hi.symm

private lemma exists_sep_fin4 :
    ∀ i j : Fin 4, i ≠ j →
      ∃ X ∈ (Finset.univ : Finset (Fin 4)).powerset, 2 ≤ (X \ {i}).card ∧ ¬ 2 ≤ (X \ {j}).card := by
  decide

private lemma threshClique4_injective : Function.Injective threshClique4 := by
  intro i j h
  by_contra hij
  rcases exists_sep_fin4 i j hij with ⟨X, hXsub, hXi, hXj⟩
  rw [Finset.mem_powerset] at hXsub
  have hXpos : 0 < X.card := by
    have hsub : (X \ {i}).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
    omega
  let vX : SetGraph4Vertex := ⟨X, hXsub, Finset.card_pos.mp hXpos⟩
  have hvXi : vX ∈ threshClique4 i := by
    simp [threshClique4, vX, hXi]
  have hvXj : vX ∈ threshClique4 j := h ▸ hvXi
  simp only [threshClique4, Finset.mem_filter, Finset.mem_univ, true_and, vX] at hvXj
  exact hXj hvXj

private lemma starClique4_ne_threshClique4 (i j : Fin 4) :
    starClique4 i ≠ threshClique4 j := by
  intro h
  have hi : (⟨{i}, Finset.subset_univ _, Finset.singleton_nonempty i⟩ : SetGraph4Vertex) ∈
      threshClique4 j := by
    rw [← h]
    simp [starClique4]
  simp only [threshClique4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hle : ({i} \ {j} : Finset (Fin 4)).card ≤ ({i} : Finset (Fin 4)).card :=
    Finset.card_le_card Finset.sdiff_subset
  rw [Finset.card_singleton] at hle
  omega

/-- Counterexample to Theorem 1.3 (`Paper-3-Revised.tex:106-108`) at `n = 4`: `setGraphFin 4`
contains at least `8` cliques of maximum size `8` (the `4` star cliques `{S : i ∈ S}` and the
`4` threshold cliques `{S : 2 ≤ |S \ {i}|}` for `i : Fin 4`), disproving `2 * 4 - 2 = 6`. -/
theorem eight_le_card_largestCliques_setGraphFin_four :
    8 ≤ ((setGraphFin 4).cliqueFinset 8).card := by
  let stars : Finset (Finset SetGraph4Vertex) := Finset.univ.image starClique4
  let threshs : Finset (Finset SetGraph4Vertex) := Finset.univ.image threshClique4
  have hdisj : Disjoint stars threshs := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    rcases Finset.mem_image.mp hC1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hC2 with ⟨j, _, hj⟩
    exact starClique4_ne_threshClique4 i j hj.symm
  have hsub : stars ∪ threshs ⊆ (setGraphFin 4).cliqueFinset 8 := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · rcases Finset.mem_image.mp hC1 with ⟨i, _, rfl⟩
      exact starClique4_mem_cliqueFinset i
    · rcases Finset.mem_image.mp hC2 with ⟨i, _, rfl⟩
      exact threshClique4_mem_cliqueFinset i
  have hstars_card : stars.card = 4 := by
    rw [Finset.card_image_of_injective _ starClique4_injective, Finset.card_univ, Fintype.card_fin]
  have hthreshs_card : threshs.card = 4 := by
    rw [Finset.card_image_of_injective _ threshClique4_injective, Finset.card_univ,
      Fintype.card_fin]
  calc
    8 = (stars ∪ threshs).card := by
      rw [Finset.card_union_of_disjoint hdisj, hstars_card, hthreshs_card]
    _ ≤ ((setGraphFin 4).cliqueFinset 8).card := Finset.card_le_card hsub

/-! ### Section 3: Lemma 3.1 and Theorem 3.2 -/

/-- Lemma 3.1 (`Paper-3-Revised.tex:273-279`): any three vertices of `setGraph A` with strictly
increasing degrees satisfy the strict triangle inequality `deg u + deg v > deg w`. -/
theorem setGraph_degree_triangle_ineq {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : 1 ≤ A.card) (u v w : SetGraphVertex A)
    (huv : (setGraph A).degree u < (setGraph A).degree v)
    (hvw : (setGraph A).degree v < (setGraph A).degree w) :
    (setGraph A).degree w < (setGraph A).degree u + (setGraph A).degree v := by
  have hlt_uw : (setGraph A).degree u < (setGraph A).degree w := lt_trans huv hvw
  have hu := (degree_setGraph_bounds A hA u).1
  have hw := (degree_setGraph_bounds A hA w).2
  have hpowA : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hA, pow_succ']
  have hge1 : 1 ≤ 2 ^ (A.card - 1) := Nat.one_le_two_pow
  omega

/-- Theorem 3.2 (`Paper-3-Revised.tex:281-286`): no set-graph contains a Pythagorean hole. -/
theorem setGraph_no_pythagoreanHole {α : Type*} [DecidableEq α] (A : Finset α)
    (s : Finset (SetGraphVertex A)) :
    ¬ IsPythagoreanHole (setGraph A) s := by
  intro hs
  rw [isPythagoreanHole_iff] at hs
  rcases hs with ⟨_, u, v, w, _, hpyth⟩
  have hA : 1 ≤ A.card := le_trans (Finset.card_pos.mpr u.2.2) (Finset.card_le_card u.2.1)
  have hord := (isOrderedPythagoreanTriple_iff _ _ _).mp hpyth
  have hnotodd := hpyth.not_both_odd
  have hev_uv : Even ((setGraph A).degree u) ∨ Even ((setGraph A).degree v) := by
    by_cases hu : Even ((setGraph A).degree u)
    · exact Or.inl hu
    · right
      rw [Nat.not_even_iff_odd] at hu
      by_contra hv
      rw [Nat.not_even_iff_odd] at hv
      exact hnotodd ⟨hu, hv⟩
  have hw_le : (setGraph A).degree w ≤ 2 ^ A.card - 2 := (degree_setGraph_bounds A hA w).2
  rcases hev_uv with hevu | hevv
  · have huA : u.1 = A := (even_degree_setGraph_iff A hA u).mp hevu
    have hdu : (setGraph A).degree u = 2 ^ A.card - 2 := by
      rw [degree_setGraph A u, huA, Nat.sub_self, pow_zero]
      omega
    omega
  · have hvA : v.1 = A := (even_degree_setGraph_iff A hA v).mp hevv
    have hdv : (setGraph A).degree v = 2 ^ A.card - 2 := by
      rw [degree_setGraph A v, hvA, Nat.sub_self, pow_zero]
      omega
    omega

/-- Corollary of Theorem 3.2 (`Paper-3-Revised.tex:281-286`): the Pythagorean hole number
`h^p(G_A)` of every set-graph is `0`. -/
theorem pythagoreanHoleNumber_setGraph {α : Type*} [DecidableEq α] (A : Finset α) :
    pythagoreanHoleNumber (setGraph A) = 0 := by
  rw [pythagoreanHoleNumber_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_pythagoreanHoleFinset_iff] at hs
  exact setGraph_no_pythagoreanHole A s hs

end

end Papers.arxiv_1504_07714
