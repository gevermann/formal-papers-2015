module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sackman, "Perfect Consistent
   Hashing", arXiv:1503.04988, https://arxiv.org/abs/1503.04988. Original paper copyright (c)
   2015 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1503_04988.ClassicRing
public import Papers.arxiv_1503_04988.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Universal Cycles of Shorthand Permutations and Factorial Bounds

This module formalizes Section 3 ("Analysing Requirements", `main.tex:418-756`) and the
asymptotic lookup and tree-node comparisons (`main.tex:928-949`) of Matthew Sackman,
*"Perfect Consistent Hashing"* (`arXiv:1503.04988`). General existence of universal cycles for all
`n ≥ 2` is proved in `Papers.arxiv_1503_04988.UniversalCycleExistence`.

## Main definitions

* `Papers.arxiv_1503_04988.ShorthandPerm`: shorthand permutations of `Fin n`, i.e. embeddings
  `Fin (n - 1) ↪ Fin n` (`main.tex:533-539`).
* `Papers.arxiv_1503_04988.cyclicWindow`: the `(n - 1)`-element cyclic window starting at
  index `i : Fin (n !)` of a cycle `u : Fin (n !) → Fin n`.
* `Papers.arxiv_1503_04988.IsUniversalCycle`: predicate asserting that `u : Fin (n !) → Fin n`
  is a universal cycle of shorthand permutations of `Fin n` (`main.tex:526-541`).
* `Papers.arxiv_1503_04988.universalCycleHash`: ring lookup on a universal cycle restricted to
  any nonempty surviving subset `S : Finset (Fin n)`.
* `Papers.arxiv_1503_04988.paperCycle3` and `Papers.arxiv_1503_04988.paperCycle4`: the
  paper's explicit universal cycles for `n = 3` (`main.tex:448`) and `n = 4` (`main.tex:551`).

## Main results

* `Papers.arxiv_1503_04988.shorthandPermEquivPerm` and
  `Papers.arxiv_1503_04988.card_shorthandPerm`: bijection between shorthand permutations and
  `Equiv.Perm (Fin n)`, proving `|ShorthandPerm n| = n!` (`main.tex:533-539, 718-720`).
* `Papers.arxiv_1503_04988.universalCycleHash_uniform`: every universal cycle achieves exact
  uniformity (`1 / |S|`) after removing any proper subset of hash codes (`main.tex:526-567`).
* `Papers.arxiv_1503_04988.universalCycleHash_preserves_surviving_on_remove` and
  `Papers.arxiv_1503_04988.universalCycleHash_remove_redistribution`: minimal remapping and
  equal redistribution upon any hash-code removal (`main.tex:543-567, 613-632`).
* `Papers.arxiv_1503_04988.isUniversalCycle_paperCycle3`,
  `Papers.arxiv_1503_04988.isUniversalCycle_paperCycle4`,
  `Papers.arxiv_1503_04988.paperCycle4_remove_gamma`, and
  `Papers.arxiv_1503_04988.paperCycle4_remove_gamma_delta`: exact verification of
  `fig:circle-perfect-3`, `fig:circle-perfect-4`, and `fig:circle-perfect-4-remove`.
* `Papers.arxiv_1503_04988.factorial_keySize_32bit`,
  `Papers.arxiv_1503_04988.factorial_keySize_512bit`,
  `Papers.arxiv_1503_04988.keySpace_card_ge_factorial_of_perm_surjective`, and
  `Papers.arxiv_1503_04988.factorial_dvd_keySpace_of_perm_uniform`: entropy and key-bit-length
  bounds (`main.tex:716-735`).
* `Papers.arxiv_1503_04988.two_pow_lt_factorial_of_four_le`,
  `Papers.arxiv_1503_04988.linear_isLittleO_logb_factorial`,
  `Papers.arxiv_1503_04988.factorialTree_nodes_lt_binaryTree`, and
  `Papers.arxiv_1503_04988.factorialTree_nodes_ratio_tendsto_half`: asymptotic lookup-depth
  and tree-node-count comparisons (`main.tex:740-741, 928-949`).
-/

public section

namespace Papers.arxiv_1503_04988

open Cslib.Probability.PMF
open scoped ENNReal Nat Topology Asymptotics

local instance instNonemptyFinFactorial (n : ℕ) : Nonempty (Fin (n !)) :=
  ⟨⟨0, Nat.factorial_pos n⟩⟩

/-! ### Shorthand permutations and their bijection with `Equiv.Perm (Fin n)` -/

/-- A *shorthand permutation* of `Fin n` is a permutation of length `n - 1` (an injection
`Fin (n - 1) ↪ Fin n`), with the unique omitted element left implicit (`main.tex:533-539`). -/
abbrev ShorthandPerm (n : ℕ) : Type := Fin (n - 1) ↪ Fin n

private theorem card_sdiff_image_shorthand {n : ℕ} (hn : 1 ≤ n) (f : ShorthandPerm n) :
    (Finset.univ \ Finset.univ.image f).card = 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  omega

/-- The unique implicit element of `Fin n` omitted by a shorthand permutation `f`. -/
noncomputable def shorthandMissing (n : ℕ) (hn : 1 ≤ n) (f : ShorthandPerm n) : Fin n :=
  (Finset.card_eq_one.mp (card_sdiff_image_shorthand hn f)).choose

private theorem sdiff_image_eq_singleton {n : ℕ} (hn : 1 ≤ n) (f : ShorthandPerm n) :
    Finset.univ \ Finset.univ.image f = {shorthandMissing n hn f} :=
  (Finset.card_eq_one.mp (card_sdiff_image_shorthand hn f)).choose_spec

/-- `shorthandMissing n hn f` is not in the range of `f`. -/
theorem shorthandMissing_notMem {n : ℕ} (hn : 1 ≤ n) (f : ShorthandPerm n)
    (j : Fin (n - 1)) : f j ≠ shorthandMissing n hn f := by
  intro heq
  have hmem : shorthandMissing n hn f ∈ Finset.univ \ Finset.univ.image f := by
    rw [sdiff_image_eq_singleton hn f]
    exact Finset.mem_singleton_self _
  have hnot := (Finset.mem_sdiff.mp hmem).2
  exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)

/-- Every element of `Fin n` not in the range of `f` equals `shorthandMissing n hn f`. -/
theorem eq_shorthandMissing_of_notMem {n : ℕ} (hn : 1 ≤ n) (f : ShorthandPerm n)
    {x : Fin n} (hx : ∀ j : Fin (n - 1), f j ≠ x) :
    x = shorthandMissing n hn f := by
  have hmem : x ∈ Finset.univ \ Finset.univ.image f := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro him
    rcases Finset.mem_image.mp him with ⟨j, _, hj⟩
    exact hx j hj
  rw [sdiff_image_eq_singleton hn f, Finset.mem_singleton] at hmem
  exact hmem

/-- Restricting a full permutation `π : Equiv.Perm (Fin n)` to its first `n - 1` positions gives
a shorthand permutation. -/
def permToShorthand (n : ℕ) (π : Equiv.Perm (Fin n)) : ShorthandPerm n :=
  ⟨fun j : Fin (n - 1) ↦ π (Fin.castLE (Nat.sub_le n 1) j),
    π.injective.comp (Fin.castLE_injective (Nat.sub_le n 1))⟩

/-- Evaluation formula for `permToShorthand`. -/
theorem permToShorthand_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    permToShorthand n π j = π (Fin.castLE (Nat.sub_le n 1) j) := by
  rfl

/-- Extending a shorthand permutation `f : ShorthandPerm n` (`n ≥ 1`) by placing its unique omitted
element `shorthandMissing n hn f` in the final slot `n - 1` yields a full permutation
`Equiv.Perm (Fin n)` (`main.tex:533-539`). -/
noncomputable def shorthandToPerm (n : ℕ) (hn : 1 ≤ n) (f : ShorthandPerm n) :
    Equiv.Perm (Fin n) := by
  let g : Fin n → Fin n := fun i ↦
    if h : i.val < n - 1 then f ⟨i.val, h⟩ else shorthandMissing n hn f
  have hg : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hfin : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ := f.injective hij
      exact Fin.ext (congrArg (Fin.val (n := n - 1)) hfin)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (shorthandMissing_notMem hn f ⟨i.val, hi⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (shorthandMissing_notMem hn f ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)

/-- Explicit bijection between shorthand permutations `Fin (n - 1) ↪ Fin n` and full permutations
`Equiv.Perm (Fin n)` for `n ≥ 1` (`main.tex:533-539, 718-720`). -/
noncomputable def shorthandPermEquivPerm (n : ℕ) (hn : 1 ≤ n) :
    ShorthandPerm n ≃ Equiv.Perm (Fin n) where
  toFun := shorthandToPerm n hn
  invFun := permToShorthand n
  left_inv f := by
    refine DFunLike.ext _ _ fun j ↦ ?_
    change (if h : j.val < n - 1 then f ⟨j.val, h⟩ else shorthandMissing n hn f) = f j
    simp only [j.isLt, ↓reduceDIte]
  right_inv π := by
    refine Equiv.ext fun i ↦ ?_
    change (if h : i.val < n - 1 then
      π (Fin.castLE (Nat.sub_le n 1) ⟨i.val, h⟩) else
      shorthandMissing n hn (permToShorthand n π)) = π i
    by_cases hi : i.val < n - 1
    · simp only [hi, ↓reduceDIte]
      rfl
    · simp only [hi, ↓reduceDIte]
      symm
      apply eq_shorthandMissing_of_notMem hn (permToShorthand n π)
      intro j hj
      have heq := π.injective hj
      have hval : j.val = i.val := congrArg Fin.val heq
      omega

/-- The number of shorthand permutations of `n ≥ 1` hash codes equals `n!`
(`main.tex:718-720`). -/
theorem card_shorthandPerm (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (ShorthandPerm n) = n ! := by
  rw [Fintype.card_congr (shorthandPermEquivPerm n hn), Fintype.card_perm, Fintype.card_fin]

/-! ### Universal cycles of shorthand permutations (`main.tex:526-632`) -/

/-- The cyclic window of length `n - 1` starting at position `i : Fin (n !)` in a sequence
`u : Fin (n !) → Fin n`. -/
@[expose]
def cyclicWindow (n : ℕ) (u : Fin (n !) → Fin n) (i : Fin (n !)) (j : Fin (n - 1)) : Fin n :=
  u ⟨(i.val + j.val) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩

/-- Evaluation formula for `cyclicWindow`. -/
theorem cyclicWindow_apply (n : ℕ) (u : Fin (n !) → Fin n) (i : Fin (n !)) (j : Fin (n - 1)) :
    cyclicWindow n u i j = u ⟨(i.val + j.val) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩ := by
  rfl

/-- `u : Fin (n !) → Fin n` is a *universal cycle of shorthand permutations* of `Fin n`
(`main.tex:526-541`) when every cyclic window of length `n - 1` consists of `n - 1` distinct
elements and all `n !` cyclic windows are pairwise distinct (bijecting onto `ShorthandPerm n`). -/
def IsUniversalCycle (n : ℕ) (u : Fin (n !) → Fin n) : Prop :=
  (∀ i : Fin (n !), Function.Injective (cyclicWindow n u i)) ∧
  Function.Injective (cyclicWindow n u)

/-- Characterization of `IsUniversalCycle`. -/
theorem isUniversalCycle_iff {n : ℕ} {u : Fin (n !) → Fin n} :
    IsUniversalCycle n u ↔
      (∀ i : Fin (n !), Function.Injective (cyclicWindow n u i)) ∧
      Function.Injective (cyclicWindow n u) :=
  Iff.rfl

/-- Bijection between cycle positions `Fin (n !)` and `ShorthandPerm n` induced by a universal
cycle `u`. -/
noncomputable def universalCycleEquivShorthand (n : ℕ) (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u) :
    Fin (n !) ≃ ShorthandPerm n := by
  let f : Fin (n !) → ShorthandPerm n := fun i ↦ ⟨cyclicWindow n u i, hu.1 i⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact hu.2 (congrArg DFunLike.coe hij)
  have hcard : Fintype.card (Fin (n !)) = Fintype.card (ShorthandPerm n) := by
    rw [Fintype.card_fin, card_shorthandPerm n hn]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)

/-- Bijection between cycle positions `Fin (n !)` and full permutations `Equiv.Perm (Fin n)`
induced by a universal cycle `u`. -/
noncomputable def universalCycleEquivPerm (n : ℕ) (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u) :
    Fin (n !) ≃ Equiv.Perm (Fin n) :=
  (universalCycleEquivShorthand n hn u hu).trans (shorthandPermEquivPerm n hn)

/-- Every hash code in a nonempty subset `S ⊆ Fin n` occurs at least once in a universal cycle. -/
theorem universalCycle_pts_nonempty {n : ℕ} (hn : 1 ≤ n)
    {u : Fin (n !) → Fin n} (hu : IsUniversalCycle n u)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (Finset.univ.filter fun i : Fin (n !) ↦ u i ∈ S).Nonempty := by
  rcases hS with ⟨σ, hσ⟩
  by_cases h1 : n = 1
  · subst h1
    refine ⟨⟨0, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0 : u ⟨0, by decide⟩ = σ := Subsingleton.elim _ _
    rw [h0]
    exact hσ
  · have hn2 : 2 ≤ n := by omega
    let π : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ σ
    let i := (universalCycleEquivPerm n hn u hu).symm π
    have hπ : universalCycleEquivPerm n hn u hu i = π :=
      (universalCycleEquivPerm n hn u hu).apply_symm_apply π
    have hu_i : u i = σ := by
      have h0lt : (0 : ℕ) < n - 1 := by omega
      have hval := Equiv.congr_fun hπ ⟨0, by omega⟩
      change (if h : (0 : ℕ) < n - 1 then
        cyclicWindow n u i ⟨0, h⟩ else _) = π ⟨0, by omega⟩ at hval
      simp only [h0lt, ↓reduceDIte, cyclicWindow, Nat.add_zero,
        Nat.mod_eq_of_lt i.isLt, Fin.eta] at hval
      have hswap : π ⟨0, by omega⟩ = σ := Equiv.swap_apply_left _ _
      exact hval.trans hswap
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_i ▸ hσ⟩⟩

/-- Ring lookup on a universal cycle `u` restricted to a nonempty surviving subset `S`
(`main.tex:543-567`): starting from position `i`, returns the next surviving hash code cyclically
around the circle. -/
def universalCycleHash (n : ℕ) (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u)
    (S : Finset (Fin n)) (hS : S.Nonempty) (i : Fin (n !)) : Fin n :=
  ringHash (Finset.univ.filter fun j : Fin (n !) ↦ u j ∈ S)
    (universalCycle_pts_nonempty hn hu hS) u i

private theorem exists_perm_hit {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    ∃ j : ℕ, ∃ hj : j < n, π ⟨j, hj⟩ ∈ S := by
  rcases hS with ⟨σ, hσ⟩
  exact ⟨(π.symm σ).val, (π.symm σ).isLt, by simpa only [Fin.eta, Equiv.apply_symm_apply] using hσ⟩

/-- The first element of a nonempty subset `S ⊆ Fin n` appearing in the permutation `π`. -/
def firstInPerm {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (π : Equiv.Perm (Fin n)) : Fin n :=
  π ⟨Nat.find (exists_perm_hit hS π), (Nat.find_spec (exists_perm_hit hS π)).1⟩

private theorem firstInPerm_mem {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (π : Equiv.Perm (Fin n)) : firstInPerm S hS π ∈ S :=
  (Nat.find_spec (exists_perm_hit hS π)).2

private theorem firstInPerm_swap {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    {σ τ : Fin n} (hσ : σ ∈ S) (hτ : τ ∈ S) (π : Equiv.Perm (Fin n)) :
    firstInPerm S hS (Equiv.swap σ τ * π) = Equiv.swap σ τ (firstInPerm S hS π) := by
  have hmem_iff : ∀ x : Fin n, Equiv.swap σ τ x ∈ S ↔ x ∈ S := by
    intro x
    by_cases hxσ : x = σ
    · subst hxσ; simp only [Equiv.swap_apply_left, hσ, hτ]
    · by_cases hxτ : x = τ
      · subst hxτ; simp only [Equiv.swap_apply_right, hσ, hτ]
      · simp only [Equiv.swap_apply_of_ne_of_ne hxσ hxτ]
  have hpred : (fun j ↦ ∃ hj : j < n, (Equiv.swap σ τ * π) ⟨j, hj⟩ ∈ S) =
      (fun j ↦ ∃ hj : j < n, π ⟨j, hj⟩ ∈ S) := by
    funext j
    apply propext
    constructor
    · rintro ⟨hj, hm⟩; exact ⟨hj, (hmem_iff _).mp hm⟩
    · rintro ⟨hj, hm⟩; exact ⟨hj, (hmem_iff _).mpr hm⟩
  have hfind : Nat.find (exists_perm_hit hS (Equiv.swap σ τ * π)) =
      Nat.find (exists_perm_hit hS π) := by
    simp only [hpred]
  simp only [firstInPerm, Equiv.Perm.coe_mul, Function.comp_apply]
  congr 1
  exact congrArg π (Fin.ext hfind)

/-- Under a uniformly random permutation `π ∈ Equiv.Perm (Fin n)`, the first element of any
nonempty subset `S ⊆ Fin n` appearing in `π` is uniformly distributed over `S`. -/
theorem firstInPerm_uniform {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    IsUniformHash S hS (firstInPerm S hS) := by
  rw [isUniformHash_iff_card]
  refine ⟨fun π ↦ firstInPerm_mem S hS π, fun σ hσ ↦ ?_⟩
  have hfiber_eq : ∀ τ ∈ S,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ firstInPerm S hS π = τ).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ firstInPerm S hS π = σ).card := by
    intro τ hτ
    refine Finset.card_bij (fun π _ ↦ Equiv.swap σ τ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [firstInPerm_swap S hS hσ hτ π, hπ, Equiv.swap_apply_right]
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨Equiv.swap σ τ * π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [firstInPerm_swap S hS hσ hτ π, hπ, Equiv.swap_apply_left]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum :
      ∑ τ ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ firstInPerm S hS π = τ).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_biUnion]
    · have hunion :
          (S.biUnion fun τ ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            firstInPerm S hS π = τ) = Finset.univ := by
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨firstInPerm S hS π, firstInPerm_mem S hS π, rfl⟩
      rw [hunion, Finset.card_univ]
    · intro τ₁ _ τ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro π _ h1 h2
      exact hne (h1.symm.trans h2)
  have hconst :
      ∑ τ ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ firstInPerm S hS π = τ).card =
        S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ firstInPerm S hS π = σ).card := by
    rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul]
  rw [Nat.mul_comm, ← hconst, hsum]

/-- Key bridge lemma: on a universal cycle `u`, ring lookup after arbitrary removals equals taking
the first element of `S` in the full permutation corresponding to the cyclic window at `i`. -/
theorem universalCycleHash_eq_firstInPerm {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u)
    (S : Finset (Fin n)) (hS : S.Nonempty) (i : Fin (n !)) :
    universalCycleHash n hn u hu S hS i =
      firstInPerm S hS (universalCycleEquivPerm n hn u hu i) := by
  by_cases hcard : S.card = 1
  · rcases Finset.card_eq_one.mp hcard with ⟨σ, hS_eq⟩
    have h1 : universalCycleHash n hn u hu S hS i ∈ S := by
      rw [universalCycleHash, ringHash_apply]
      have hm := nextRingPoint_mem (Finset.univ.filter fun j : Fin (n !) ↦ u j ∈ S)
        (universalCycle_pts_nonempty hn hu hS) i
      exact (Finset.mem_filter.mp hm).2
    have h2 : firstInPerm S hS (universalCycleEquivPerm n hn u hu i) ∈ S :=
      firstInPerm_mem S hS _
    have h1' : universalCycleHash n hn u hu S hS i = σ := by
      have hm : universalCycleHash n hn u hu S hS i ∈ ({σ} : Finset (Fin n)) := hS_eq ▸ h1
      exact Finset.mem_singleton.mp hm
    have h2' : firstInPerm S hS (universalCycleEquivPerm n hn u hu i) = σ := by
      have hm : firstInPerm S hS (universalCycleEquivPerm n hn u hu i) ∈ ({σ} : Finset (Fin n)) :=
        hS_eq ▸ h2
      exact Finset.mem_singleton.mp hm
    exact h1'.trans h2'.symm
  · have hS2 : 2 ≤ S.card := by
      have hpos := hS.card_pos
      omega
    set π := universalCycleEquivPerm n hn u hu i
    set f : ShorthandPerm n := ⟨cyclicWindow n u i, hu.1 i⟩
    have hπ_lt : ∀ {d : ℕ} (hd : d < n - 1), π ⟨d, by omega⟩ = u ⟨(i.val + d) % n !,
        Nat.mod_lt _ (Nat.factorial_pos n)⟩ := by
      intro d hd
      change (if h : d < n - 1 then cyclicWindow n u i ⟨d, h⟩ else _) = _
      simp only [hd, ↓reduceDIte, cyclicWindow]
    have hex_lt : ∃ d : ℕ, ∃ _ : d < n - 1,
        u ⟨(i.val + d) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩ ∈ S := by
      have hsub : ∃ σ ∈ S, σ ≠ shorthandMissing n hn f := by
        by_contra hall
        push Not at hall
        have hle : S ⊆ {shorthandMissing n hn f} := by
          intro σ hσ
          exact Finset.mem_singleton.mpr (hall σ hσ)
        have hc := Finset.card_le_card hle
        rw [Finset.card_singleton] at hc
        omega
      rcases hsub with ⟨σ, hσ, hne⟩
      have hmem_img : σ ∈ Finset.univ.image f := by
        by_contra hnot
        have hsdiff : σ ∈ Finset.univ \ Finset.univ.image f :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ σ, hnot⟩
        rw [sdiff_image_eq_singleton hn f, Finset.mem_singleton] at hsdiff
        exact hne hsdiff
      rcases Finset.mem_image.mp hmem_img with ⟨j, _, hj⟩
      have hfj : u ⟨(i.val + j.val) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩ = σ := hj
      exact ⟨j.val, j.isLt, hfj ▸ hσ⟩
    set pts := Finset.univ.filter fun j : Fin (n !) ↦ u j ∈ S
    set hpts := universalCycle_pts_nonempty hn hu hS
    set d₁ := nextRingDist pts hpts i
    set d₂ := Nat.find (exists_perm_hit hS π)
    have hle_fac : ∀ d : ℕ, d < n - 1 → d < n ! := by
      intro d hd
      have : n ≤ n ! := Nat.self_le_factorial n
      omega
    have hd1_lt : d₁ < n - 1 := by
      rcases hex_lt with ⟨d, hd, hmem⟩
      let p : Fin (n !) := ⟨(i.val + d) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩
      have hp : p ∈ pts := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩
      have hle : d₁ ≤ ringDist i p := nextRingDist_le hpts i hp
      rw [ringDist_add_mod i (hle_fac d hd)] at hle
      exact lt_of_le_of_lt hle hd
    have hd2_lt : d₂ < n - 1 := by
      rcases hex_lt with ⟨d, hd, hmem⟩
      have hle : d₂ ≤ d := Nat.find_min' _ ⟨by omega, by rw [hπ_lt hd]; exact hmem⟩
      exact lt_of_le_of_lt hle hd
    have hd_eq : d₁ = d₂ := by
      apply le_antisymm
      · let p : Fin (n !) := ⟨(i.val + d₂) % n !, Nat.mod_lt _ (Nat.factorial_pos n)⟩
        have hspec := Nat.find_spec (exists_perm_hit hS π)
        have hp : p ∈ pts := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
          rw [← hπ_lt hd2_lt]; exact hspec.2⟩
        have hle := nextRingDist_le hpts i hp
        rwa [ringDist_add_mod i (hle_fac d₂ hd2_lt)] at hle
      · apply Nat.find_min'
        refine ⟨by omega, ?_⟩
        rw [hπ_lt hd1_lt]
        have hm := nextRingPoint_mem pts hpts i
        rw [nextRingPoint_eq_mod pts hpts i] at hm
        exact (Finset.mem_filter.mp hm).2
    rw [universalCycleHash, ringHash_apply, nextRingPoint_eq_mod, firstInPerm]
    change u ⟨(i.val + d₁) % n !, _⟩ = π ⟨d₂, _⟩
    rw [hπ_lt hd2_lt]
    congr 1
    exact Fin.ext (show (i.val + d₁) % (n !) = (i.val + d₂) % (n !) by rw [hd_eq])

/-- **Universal Cycle Uniformity Theorem** (`main.tex:526-567, 613-632`): for ANY universal cycle
`u` of shorthand permutations of `Fin n` (`n ≥ 1`) and ANY nonempty surviving subset `S ⊆ Fin n`,
the ring lookup hash function `universalCycleHash` is perfectly uniform over `S` (each surviving
hash code owns exact probability `1 / |S|`). -/
theorem universalCycleHash_uniform {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    IsUniformHash S hS (universalCycleHash n hn u hu S hS) := by
  have hfun : universalCycleHash n hn u hu S hS =
      firstInPerm S hS ∘ universalCycleEquivPerm n hn u hu := by
    funext i
    exact universalCycleHash_eq_firstInPerm hn u hu S hS i
  rw [isUniformHash_iff, hfun, ← PMF.map_comp,
    uniformOfFintype_map_equiv (universalCycleEquivPerm n hn u hu)]
  exact isUniformHash_iff.mp (firstInPerm_uniform S hS)

/-- **Universal Cycle Minimal Remapping Theorem** (`main.tex:543-567`): removing any subset of
hash codes from `S` (leaving a nonempty `S' ⊆ S`) preserves every key previously mapped to a
surviving hash code in `S'`. -/
theorem universalCycleHash_preserves_surviving_on_remove {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u)
    {S S' : Finset (Fin n)} (hS : S.Nonempty) (hS' : S'.Nonempty) (hsub : S' ⊆ S) :
    PreservesSurvivingOnRemove S'
      (universalCycleHash n hn u hu S hS)
      (universalCycleHash n hn u hu S' hS') := by
  rw [preservesSurvivingOnRemove_iff]
  intro i hiS'
  set pts := Finset.univ.filter fun j : Fin (n !) ↦ u j ∈ S
  set pts' := Finset.univ.filter fun j : Fin (n !) ↦ u j ∈ S'
  have hpts_sub : pts' ⊆ pts := by
    intro j hj
    simp only [pts, pts', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hsub hj
  set p := nextRingPoint pts (universalCycle_pts_nonempty hn hu hS) i
  have hp_mem' : p ∈ pts' := by
    rw [universalCycleHash, ringHash_apply] at hiS'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hiS'⟩
  have hmin : ∀ q ∈ pts', ringDist i p ≤ ringDist i q := by
    intro q hq
    have hp_char := (nextRingPoint_eq_iff (universalCycle_pts_nonempty hn hu hS) i p).mp rfl
    exact hp_char.2 q (hpts_sub hq)
  have hp_eq : nextRingPoint pts' (universalCycle_pts_nonempty hn hu hS') i = p :=
    (nextRingPoint_eq_iff (universalCycle_pts_nonempty hn hu hS') i p).mpr ⟨hp_mem', hmin⟩
  simp only [universalCycleHash, ringHash_apply, pts', hp_eq, p, pts]

/-- Removing a single hash code `γ ∉ S` from `insert γ S` in a universal cycle redistributes `γ`'s
keys equally (exact fraction `1 / |S|` each) among the surviving hash codes `S`
(`main.tex:543-567`). -/
theorem universalCycleHash_remove_redistribution {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n !) → Fin n) (hu : IsUniversalCycle n u)
    {S : Finset (Fin n)} (hS : S.Nonempty) {γ : Fin n} (hγ : γ ∉ S) :
    ∀ σ ∈ S,
      ((Finset.univ.filter fun i : Fin (n !) ↦
          universalCycleHash n hn u hu (insert γ S) (Finset.insert_nonempty γ S) i = γ ∧
          universalCycleHash n hn u hu S hS i = σ).card : ℝ) /
        ((Finset.univ.filter fun i : Fin (n !) ↦
          universalCycleHash n hn u hu (insert γ S)
            (Finset.insert_nonempty γ S) i = γ).card : ℝ) =
        1 / (S.card : ℝ) :=
  consistent_remove_conditional_redistribution hS hγ
    (universalCycleHash_uniform hn u hu (insert γ S) (Finset.insert_nonempty γ S))
    (universalCycleHash_uniform hn u hu S hS)
    (universalCycleHash_preserves_surviving_on_remove hn u hu
      (Finset.insert_nonempty γ S) hS (Finset.subset_insert γ S))

/-! ### Concrete paper examples (`fig:circle-perfect-3`, `fig:circle-perfect-4`,
`main.tex:448-695`) -/

/-- The 6-element universal cycle `[\alpha, \beta, \alpha, \gamma, \beta, \gamma]` for `n = 3`
hash codes (`main.tex:448`, `fig:circle-perfect-3`), with `0 = α`, `1 = β`, `2 = γ`. -/
@[expose]
def paperCycle3 : Fin (3 !) → Fin 3 :=
  ![0, 1, 0, 2, 1, 2]

/-- Verification that `paperCycle3` is a universal cycle of shorthand permutations of `Fin 3`
(`main.tex:448-454`). -/
theorem isUniversalCycle_paperCycle3 : IsUniversalCycle 3 paperCycle3 := by
  rw [isUniversalCycle_iff]
  refine ⟨?_, ?_⟩
  · decide
  · intro i j hij
    have h0 := congrFun hij ⟨0, by decide⟩
    have h1 := congrFun hij ⟨1, by decide⟩
    revert i j h0 h1
    decide

/-- Removing `γ = 2` from `paperCycle3` leaves exactly `3` positions mapped to `α = 0` and `3`
positions mapped to `β = 1` (`fig:circle-perfect-3`, `main.tex:461-518`). -/
theorem paperCycle3_remove_gamma :
    (Finset.univ.filter fun i : Fin (3 !) ↦
      universalCycleHash 3 (by decide) paperCycle3 isUniversalCycle_paperCycle3
        {0, 1} (Finset.insert_nonempty 0 {1}) i = 0).card = 3 ∧
    (Finset.univ.filter fun i : Fin (3 !) ↦
      universalCycleHash 3 (by decide) paperCycle3 isUniversalCycle_paperCycle3
        {0, 1} (Finset.insert_nonempty 0 {1}) i = 1).card = 3 := by
  have hu := universalCycleHash_uniform (n := 3) (by decide) paperCycle3
    isUniversalCycle_paperCycle3 {0, 1} (Finset.insert_nonempty 0 {1})
  have h0 := isUniformHash_fiber_card hu (σ := (0 : Fin 3)) (by decide)
  have h1 := isUniformHash_fiber_card hu (σ := (1 : Fin 3)) (by decide)
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hfac : 3 ! = 6 := by decide
  rw [hcard, Fintype.card_fin] at h0 h1
  have h0' := h0.trans hfac
  have h1' := h1.trans hfac
  exact ⟨by omega, by omega⟩

/-- The 24-element universal cycle of shorthand permutations for `n = 4` hash codes
(`main.tex:551`, `fig:circle-perfect-4`), with `0 = α`, `1 = β`, `2 = γ`, `3 = δ`. -/
@[expose]
def paperCycle4 : Fin (4 !) → Fin 4 :=
  ![0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 2, 3, 1, 0, 3, 2, 1, 3, 2, 0, 3, 1, 2, 3]

/-- Verification that `paperCycle4` is a universal cycle of shorthand permutations of `Fin 4`
(`main.tex:551-556`). -/
theorem isUniversalCycle_paperCycle4 : IsUniversalCycle 4 paperCycle4 := by
  rw [isUniversalCycle_iff]
  refine ⟨?_, ?_⟩
  · decide
  · intro i j hij
    have h0 := congrFun hij ⟨0, by decide⟩
    have h1 := congrFun hij ⟨1, by decide⟩
    have h2 := congrFun hij ⟨2, by decide⟩
    revert i j h0 h1 h2
    decide

/-- Expected 24-element sequence after removing `γ = 2` from `paperCycle4` (`main.tex:559`). -/
@[expose]
def paperCycle4AfterGamma : Fin (4 !) → Fin 4 :=
  ![0, 1, 0, 0, 1, 3, 0, 1, 1, 0, 3, 3, 1, 0, 3, 1, 1, 3, 0, 0, 3, 1, 3, 3]

/-- Expected 24-element sequence after removing `γ = 2` and `δ = 3` from `paperCycle4`
(`main.tex:628`). -/
@[expose]
def paperCycle4AfterGammaDelta : Fin (4 !) → Fin 4 :=
  ![0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0]

/-- Removing `γ = 2` from `paperCycle4` matches the exact 24-element sequence of `main.tex:559`,
with `8` entries each for `α`, `β`, and `δ` (`fig:circle-perfect-4-remove`). -/
theorem paperCycle4_remove_gamma :
    (∀ i : Fin (4 !),
      universalCycleHash 4 (by decide) paperCycle4 isUniversalCycle_paperCycle4
        {0, 1, 3} (Finset.insert_nonempty 0 {1, 3}) i = paperCycle4AfterGamma i) ∧
    (Finset.univ.filter fun i : Fin (4 !) ↦ paperCycle4AfterGamma i = 0).card = 8 ∧
    (Finset.univ.filter fun i : Fin (4 !) ↦ paperCycle4AfterGamma i = 1).card = 8 ∧
    (Finset.univ.filter fun i : Fin (4 !) ↦ paperCycle4AfterGamma i = 3).card = 8 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro i
  rw [universalCycleHash, ringHash_apply]
  have hnext : ∀ j : Fin (4 !),
      ∃ p : Fin (4 !),
        paperCycle4 p ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
        (∀ q : Fin (4 !), paperCycle4 q ∈ ({0, 1, 3} : Finset (Fin 4)) →
          ringDist j p ≤ ringDist j q) ∧
        paperCycle4 p = paperCycle4AfterGamma j := by
    decide
  rcases hnext i with ⟨p, hp, hmin, hval⟩
  have heq : nextRingPoint _ (universalCycle_pts_nonempty (by decide) isUniversalCycle_paperCycle4
      (Finset.insert_nonempty 0 {1, 3})) i = p :=
    (nextRingPoint_eq_iff _ i p).mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩,
        fun q hq ↦ hmin q (Finset.mem_filter.mp hq).2⟩
  rw [heq, hval]

/-- Removing `γ = 2` and `δ = 3` from `paperCycle4` matches the exact 24-element sequence of
`main.tex:628`, with `12` entries each for `α` and `β` (`fig:circle-perfect-4-remove`). -/
theorem paperCycle4_remove_gamma_delta :
    (∀ i : Fin (4 !),
      universalCycleHash 4 (by decide) paperCycle4 isUniversalCycle_paperCycle4
        {0, 1} (Finset.insert_nonempty 0 {1}) i = paperCycle4AfterGammaDelta i) ∧
    (Finset.univ.filter fun i : Fin (4 !) ↦ paperCycle4AfterGammaDelta i = 0).card = 12 ∧
    (Finset.univ.filter fun i : Fin (4 !) ↦ paperCycle4AfterGammaDelta i = 1).card = 12 := by
  refine ⟨?_, by decide, by decide⟩
  intro i
  rw [universalCycleHash, ringHash_apply]
  have hnext : ∀ j : Fin (4 !),
      ∃ p : Fin (4 !),
        paperCycle4 p ∈ ({0, 1} : Finset (Fin 4)) ∧
        (∀ q : Fin (4 !), paperCycle4 q ∈ ({0, 1} : Finset (Fin 4)) →
          ringDist j p ≤ ringDist j q) ∧
        paperCycle4 p = paperCycle4AfterGammaDelta j := by
    decide
  rcases hnext i with ⟨p, hp, hmin, hval⟩
  have heq : nextRingPoint _ (universalCycle_pts_nonempty (by decide) isUniversalCycle_paperCycle4
      (Finset.insert_nonempty 0 {1})) i = p :=
    (nextRingPoint_eq_iff _ i p).mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩,
        fun q hq ↦ hmin q (Finset.mem_filter.mp hq).2⟩
  rw [heq, hval]

/-! ### Key-size / entropy bounds (`main.tex:716-735`) -/

/-- A 32-bit key space (`2^32`) accommodates at most `12` hash codes (`12! = 479,001,600 < 2^32
< 13!`, `main.tex:721-727`). -/
theorem factorial_keySize_32bit :
    12 ! = 479001600 ∧ 12 ! < 2 ^ 32 ∧ 2 ^ 32 < 13 ! := by
  norm_num [Nat.factorial]

private theorem pow_512_eq : (2 : ℕ) ^ 512 = (2 ^ 128) * (2 ^ 128) * ((2 ^ 128) * (2 ^ 128)) := by
  have h1 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by rw [← pow_add]
  have h2 : (2 : ℕ) ^ 512 = (2 ^ 256) * (2 ^ 256) := by rw [← pow_add]
  rw [h2, h1]

/-- A 512-bit key space (`2^512`) accommodates at most `98` hash codes (`98! < 2^512 < 99!`,
`main.tex:727`). -/
theorem factorial_keySize_512bit :
    98 ! < 2 ^ 512 ∧ 2 ^ 512 < 99 ! := by
  rw [pow_512_eq]
  have h98 : 98 ! < (2 ^ 128) * (2 ^ 128) * ((2 ^ 128) * (2 ^ 128)) := by decide
  have h99 : (2 ^ 128) * (2 ^ 128) * ((2 ^ 128) * (2 ^ 128)) < 99 ! := by decide
  exact ⟨h98, h99⟩

/-- Any hash function on a finite key space `K` that reaches all permutations of `C` requires
`|C|! ≤ |K|` (`main.tex:728-735`). -/
theorem keySpace_card_ge_factorial_of_perm_surjective {K C : Type*} [Fintype K] [Fintype C]
    {f : K → Equiv.Perm C} (hf : Function.Surjective f) :
    (Fintype.card C) ! ≤ Fintype.card K := by
  classical
  rw [← Fintype.card_perm]
  exact Fintype.card_le_of_surjective f hf

/-- Exact uniformity over all permutations of `C` on a finite key space `K` requires
`|C|! ∣ |K|` (and in particular `|C|! ≤ |K|`, `main.tex:728-735`). -/
theorem factorial_dvd_keySpace_of_perm_uniform {K C : Type*} [Fintype K] [Nonempty K]
    [Fintype C] [DecidableEq C] {f : K → Equiv.Perm C}
    (hu : (uniformOfFintype K).map f = uniformOfFintype (Equiv.Perm C)) :
    (Fintype.card C) ! ∣ Fintype.card K := by
  have hu' : IsUniformHash (Finset.univ : Finset (Equiv.Perm C)) Finset.univ_nonempty f :=
    isUniformHash_iff.mpr hu
  have hdvd := isUniformHash_card_dvd hu'
  simpa only [Finset.card_univ, Fintype.card_perm] using hdvd

/-- No finite `b`-bit key space `Fin (2^b)` can map with exact uniformity onto `Equiv.Perm (Fin n)`
for `n ≥ 3`, because `3 ∣ n!` while `3 ∤ 2^b`. -/
theorem not_perm_uniform_two_pow {b n : ℕ} (hn : 3 ≤ n)
    (f : Fin (2 ^ b) → Equiv.Perm (Fin n)) :
    (uniformOfFintype (Fin (2 ^ b))).map f ≠ uniformOfFintype (Equiv.Perm (Fin n)) := by
  intro hu
  have hdvd := factorial_dvd_keySpace_of_perm_uniform hu
  rw [Fintype.card_fin, Fintype.card_fin] at hdvd
  have h3_fac : 3 ∣ n ! := Nat.dvd_factorial (by omega) hn
  have h3_pow : 3 ∣ 2 ^ b := dvd_trans h3_fac hdvd
  have h3_two : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3_pow)
  omega

/-! ### Asymptotic lookup depth and tree-node comparisons (`main.tex:740-741, 928-949`) -/

/-- For all `n ≥ 4`, `2^n < n!` (so a binary tree with `n!` leaves is strictly deeper than our
`n`-layer factorial tree, `main.tex:740-741, 928-937`). -/
theorem two_pow_lt_factorial_of_four_le {n : ℕ} (hn : 4 ≤ n) : 2 ^ n < n ! := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ', Nat.factorial_succ]
    have h2 : 2 ≤ k + 1 := by omega
    calc
      2 * 2 ^ k < 2 * k ! := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ (k + 1) * k ! := Nat.mul_le_mul_right _ h2

/-- For all `n ≥ 4`, `(n : ℝ) < Real.logb 2 (n!)` (`main.tex:928-937`). -/
theorem lt_logb_factorial_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) < Real.logb 2 (n ! : ℝ) := by
  have hlt : ((2 : ℕ) ^ n : ℝ) < (n ! : ℝ) := by
    exact_mod_cast two_pow_lt_factorial_of_four_le hn
  have hpow : (2 : ℝ) ^ (n : ℝ) = ((2 : ℕ) ^ n : ℝ) := by
    rw [Real.rpow_natCast]
    norm_cast
  have h1 : (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [h1, hpow]
  exact Real.logb_lt_logb (by norm_num) (by positivity) hlt

private theorem descFactorial_mul_sub_factorial (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  induction k with
  | zero => simp only [Nat.descFactorial_zero, Nat.sub_zero, one_mul]
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k) * (n - (k + 1))! = (n - k)! := by
      conv_rhs => rw [hsub, Nat.factorial_succ, ← hsub]
    calc
      n.descFactorial (k + 1) * (n - (k + 1))!
          = ((n - k) * n.descFactorial k) * (n - (k + 1))! := by rw [Nat.descFactorial_succ]
      _ = n.descFactorial k * ((n - k) * (n - (k + 1))!) := by ring
      _ = n.descFactorial k * (n - k)! := by rw [hfac]
      _ = n ! := ih (by omega)

private theorem pow_le_factorial_sq (n : ℕ) : (n / 2) ^ (n / 2) ≤ n ! := by
  have hdesc : (n / 2) ^ (n / 2) ≤ n.descFactorial (n / 2) := by
    have haux : ∀ k : ℕ, k ≤ n / 2 → (n / 2) ^ k ≤ n.descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp only [pow_zero, Nat.descFactorial_zero, le_refl]
      | succ k ih =>
        intro hk
        rw [pow_succ', Nat.descFactorial_succ]
        exact Nat.mul_le_mul (by omega) (ih (by omega))
    exact haux (n / 2) (le_refl _)
  calc
    (n / 2) ^ (n / 2) ≤ n.descFactorial (n / 2) := hdesc
    _ = n.descFactorial (n / 2) * 1 := (Nat.mul_one _).symm
    _ ≤ n.descFactorial (n / 2) * (n - n / 2)! := Nat.mul_le_mul_left _ (Nat.factorial_pos _)
    _ = n ! := descFactorial_mul_sub_factorial n (n / 2) (Nat.div_le_self n 2)

/-- **Asymptotic Lookup-Depth Comparison** (`main.tex:740-741, 928-937`): `O(log₂(|C|!))` grows
strictly faster than `O(|C|)`, formalized as `(fun n ↦ (n : ℝ)) =o[atTop] (fun n ↦ log₂(n!))`. -/
theorem linear_isLittleO_logb_factorial :
    (fun n : ℕ ↦ (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n ! : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((n / 2 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    have hhalf : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨2 * (Nat.ceil b + 1), fun n hn ↦ ?_⟩
      have hdiv : Nat.ceil b + 1 ≤ n / 2 := by omega
      have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have hcast : (Nat.ceil b + 1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith
    have hlog2 : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop := by
      have h := Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      simpa only [Real.logb] using h
    exact hlog2.comp hhalf
  have hev := (Filter.tendsto_atTop.mp hlog_atTop) (4 / c)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  have hnN : N ≤ n := le_trans (le_max_left N 4) hn
  have hlog_ge : 4 / c ≤ Real.logb 2 ((n / 2 : ℕ) : ℝ) := hN n hnN
  have hfac_ge : ((n / 2 : ℕ) : ℝ) ^ (n / 2) ≤ (n ! : ℝ) := by
    exact_mod_cast pow_le_factorial_sq n
  have hdiv_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  have hlogb_ge : ((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) ≤ Real.logb 2 (n ! : ℝ) := by
    calc
      ((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ)
          = Real.logb 2 (((n / 2 : ℕ) : ℝ) ^ (n / 2)) := by
            rw [Real.logb_pow]
      _ ≤ Real.logb 2 (n ! : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (pow_pos hdiv_pos _) hfac_ge
  have hlogb_nonneg : 0 ≤ Real.logb 2 (n ! : ℝ) := by
    have hpos := lt_logb_factorial_of_four_le hn4
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf_ge : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 4 * (n / 2) := by omega
    have hcast : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hkey : (n : ℝ) ≤ c * Real.logb 2 (n ! : ℝ) := by
    have h1 : 4 ≤ c * Real.logb 2 ((n / 2 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    calc
      (n : ℝ) = ((n : ℝ) / 4) * 4 := by ring
      _ ≤ ((n / 2 : ℕ) : ℝ) * (c * Real.logb 2 ((n / 2 : ℕ) : ℝ)) :=
            mul_le_mul hhalf_ge h1 (by norm_num) (le_of_lt hdiv_pos)
      _ = c * (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ)) := by ring
      _ ≤ c * Real.logb 2 (n ! : ℝ) := mul_le_mul_of_nonneg_left hlogb_ge hc.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg hlogb_nonneg]
  exact hkey

/-- Corollary: `log₂(n!)` is NOT `O(n)` (`main.tex:740-741, 928-937`). -/
theorem not_logb_factorial_isBigO_linear :
    ¬ (fun n : ℕ ↦ Real.logb 2 (n ! : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  intro hO
  have hlo : (fun n : ℕ ↦ (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    linear_isLittleO_logb_factorial.trans_isBigO hO
  rw [Asymptotics.isLittleO_iff] at hlo
  have hev := hlo (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have h1 := hN (max N 1) (le_max_left N 1)
  have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by
    have : 1 ≤ max N 1 := le_max_right N 1
    exact_mod_cast (show 0 < max N 1 by omega)
  rw [Real.norm_of_nonneg hpos.le] at h1
  linarith

private theorem sum_factorial_le_add_two (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, i ! ≤ n ! + 2 * (n - 1) ! := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_Icc_succ_top, Nat.factorial]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have h1 : k - 1 + 1 = k := by omega
    have h2 : 2 * (k - 1)! ≤ k ! := by
      have hk_fac : k ! = k * (k - 1)! := by
        conv_lhs => rw [← h1, Nat.factorial_succ, h1]
      rw [hk_fac]
      exact Nat.mul_le_mul_right _ hk
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    omega

/-- The factorial permutation tree with `n ≥ 3` layers has strictly fewer nodes (`∑_{i=1}^n i!`)
than a full binary tree with `n!` leaves (`2 * n! - 1`, `main.tex:945-949`). -/
theorem factorialTree_nodes_lt_binaryTree {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, i ! < 2 * (n !) - 1 := by
  have hle := sum_factorial_le_add_two n (by omega)
  have hfac : n ! = n * (n - 1)! := by
    have h1 : n - 1 + 1 = n := by omega
    conv_lhs => rw [← h1, Nat.factorial_succ, h1]
  have hpos : 0 < (n - 1)! := Nat.factorial_pos _
  have h2 : 2 * (n - 1)! + 1 < n ! := by
    rw [hfac]
    have h3 : 3 * (n - 1)! ≤ n * (n - 1)! := Nat.mul_le_mul_right _ hn
    have h2' : 2 ≤ (n - 1)! := by
      have hge : 2 ≤ n - 1 := by omega
      calc 2 = 2 ! := by norm_num [Nat.factorial]
        _ ≤ (n - 1)! := Nat.factorial_le hge
    omega
  omega

/-- The ratio of the node count of our factorial permutation tree (`∑_{i=1}^n i!`) to the node
count of a full binary tree with `n!` leaves (`2 * n! - 1`) converges to `1 / 2` as `n → ∞`
(`main.tex:947-949`). -/
theorem factorialTree_nodes_ratio_tendsto_half :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (i ! : ℝ)) / (2 * (n ! : ℝ) - 1))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤ (∑ i ∈ Finset.Icc 1 n, (i ! : ℝ)) / (2 * (n ! : ℝ) - 1) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hfac_ge : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hden : (0 : ℝ) < 2 * (n ! : ℝ) - 1 := by linarith
    have hsum_ge : (n ! : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n, (i ! : ℝ) := by
      have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_refl n⟩
      exact Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (i !)) hmem
    rw [le_div_iff₀ hden]
    linarith
  have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ i ∈ Finset.Icc 1 n, (i ! : ℝ)) / (2 * (n ! : ℝ) - 1) ≤
        ((1 : ℝ) + 2 / (n : ℝ)) / (2 - 1 / (n ! : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hfac_ge2 : (2 : ℝ) ≤ (n ! : ℝ) := by
      have : 2 ≤ n ! := by
        calc 2 = 2 ! := by norm_num [Nat.factorial]
          _ ≤ n ! := Nat.factorial_le hn
      exact_mod_cast this
    have hsum_le : ∑ i ∈ Finset.Icc 1 n, (i ! : ℝ) ≤ (n ! : ℝ) + 2 * ((n - 1)! : ℝ) := by
      exact_mod_cast sum_factorial_le_add_two n hn
    have hfac_eq : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
      have h1 : n - 1 + 1 = n := by omega
      have hnat : n ! = n * (n - 1)! := by conv_lhs => rw [← h1, Nat.factorial_succ, h1]
      exact_mod_cast hnat
    have hsub_eq : ((n - 1)! : ℝ) = (n ! : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn_pos.ne', mul_comm, hfac_eq]
    have halg : (n ! : ℝ) + 2 * ((n ! : ℝ) / (n : ℝ)) = (n ! : ℝ) * (1 + 2 / (n : ℝ)) := by
      ring
    have hnum_le : ∑ i ∈ Finset.Icc 1 n, (i ! : ℝ) ≤ (n ! : ℝ) * (1 + 2 / (n : ℝ)) := by
      rw [hsub_eq, halg] at hsum_le
      exact hsum_le
    have hden_eq : 2 * (n ! : ℝ) - 1 = (n ! : ℝ) * (2 - 1 / (n ! : ℝ)) := by
      field_simp
    have hden_pos : (0 : ℝ) < 2 * (n ! : ℝ) - 1 := by linarith
    calc
      (∑ i ∈ Finset.Icc 1 n, (i ! : ℝ)) / (2 * (n ! : ℝ) - 1)
          ≤ ((n ! : ℝ) * (1 + 2 / (n : ℝ))) / ((n ! : ℝ) * (2 - 1 / (n ! : ℝ))) := by
            rw [hden_eq]
            exact div_le_div_of_nonneg_right hnum_le (by rw [← hden_eq]; exact hden_pos.le)
      _ = (1 + 2 / (n : ℝ)) / (2 - 1 / (n ! : ℝ)) := by
            rw [mul_div_mul_left _ _ hfac_pos.ne']
  have ht_high : Filter.Tendsto
      (fun n : ℕ ↦ ((1 : ℝ) + 2 / (n : ℝ)) / (2 - 1 / (n ! : ℝ)))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv_n : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (𝓝 (2 * 0)) :=
        h1.const_mul (2 : ℝ)
      simpa only [mul_zero, div_eq_mul_inv] using h2
    have hinv_fac : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n ! : ℝ)) Filter.atTop (𝓝 0) := by
      have hfac_atTop : Filter.Tendsto (fun n : ℕ ↦ (n ! : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n ! : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hfac_atTop
      simpa only [one_div] using h1
    have hnum : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_n
    have hden : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / (n ! : ℝ)) Filter.atTop (𝓝 2) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv_fac
    exact hnum.div hden (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_high hlow hhigh

end Papers.arxiv_1503_04988
