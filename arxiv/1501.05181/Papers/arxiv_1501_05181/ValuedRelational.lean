module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Pouzet, Hamza Si Kaddour,
   "Isomorphy up to complementation", arXiv:1501.05181, https://arxiv.org/abs/1501.05181.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_05181.ValuedHypergraphs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Relational Equivalence and Downward Hypomorphy for Valued Hypergraphs

This module formalizes Section 5.2 of Maurice Pouzet and Hamza Si Kaddour, *Isomorphy up to
complementation* (`arXiv:1501.05181v1`, `main.tex`), under standard
Lean axioms. It associates to each `W`-valued `h`-uniform hypergraph `H = (V, c)` its coloring
kernel equivalence `Eq_c` (`coloringKernelEq`) on `[V]^h` and its `2h`-ary relational structure
`ρ_c` (`valuedTupleRel`) on `V^{2h}`, characterizes isomorphy up to the full symmetric group
`Equiv.Perm W`, establishes the infinite-palette boundary counterexample on `ℕ`, and proves
downward `k`-hypomorphy up to an arbitrary permutation subgroup `𝔊` via the Gottlieb–Kantor
full-row-rank theorem over `ℚ`.

## Main declarations

- `Papers.«arxiv-1501.05181».coloringKernelEq`, `equivalence_coloringKernelEq`,
  `IsColoringKernelIso`, `tupleFirstSet`, `tupleSecondSet`, `concatHalves`, `valuedTupleRel`,
  `IsValuedTupleIso`: the kernel equivalence `Eq_c` on `[V]^h`, the `2h`-ary relation `ρ_c` on
  `Fin (2 * h) → V`, and their notions of isomorphism.
- `Papers.«arxiv-1501.05181».IsValuedIsoMapUpToGroup.isColoringKernelIso`,
  `isColoringKernelIso_iff_isValuedTupleIso`,
  `isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv`,
  `isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_and_complEquiv`,
  `isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite`,
  `isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite`,
  `isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite_palette`,
  `isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite_palette`,
  `isValuedIsoMapUpToGroup_top_iff_of_finite_or_finite`: equivalence of conditions `(i)`, `(ii)`,
  and `(iii)` for `𝔊 = ⊤` when `V` or `W` is finite, and the exact complement-cardinality
  criterion in general.
- `Papers.«arxiv-1501.05181».infValuedH`, `infValuedH'`, `isColoringKernelIso_infValued_id`,
  `isValuedTupleIso_infValued_id`, `not_isValuedIsoMapUpToGroup_infValued_id`,
  `not_isValuedIsoUpToGroup_infValued`: counterexample on infinite vertex set `ℕ` and infinite
  palette `ℕ` showing `(ii)` and `(iii)` do not imply `(i)` without finiteness or equal
  co-range cardinality.
- `Papers.«arxiv-1501.05181».IsValuedKHypomorphicUpToGroup.mono_of_le_min`,
  `IsValuedKHypomorphicUpToGroup.mono_of_add_le`,
  `IsValuedKHypomorphicUpToGroup.mono_of_two_mul_sub_one_le`,
  `IsValuedKHypomorphicUpToGroup.mono_of_infinite`: downward `k`-hypomorphy up to an arbitrary
  subgroup `𝔊 ≤ Equiv.Perm W` for `t ≤ min k (|V| - k)` (and on infinite vertex sets for all
  `t ≤ k`).

## Source correspondence

Corresponds to `main.tex`, Section 5.2 (lines 699–726):
- Lines 701–702: `coloringKernelEq`, `tupleFirstSet`, `tupleSecondSet`, `valuedTupleRel`.
- Lemma 3 (`\label{isomorphismtypes}`, lines 705–718): `IsColoringKernelIso`, `IsValuedTupleIso`,
  `IsValuedIsoMapUpToGroup.isColoringKernelIso`, `isColoringKernelIso_iff_isValuedTupleIso`,
  `isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv`,
  `isValuedIsoMapUpToGroup_top_iff_of_finite_or_finite`.
- Proposition 4 (lines 723–725): `IsValuedKHypomorphicUpToGroup.mono_of_le_min` (proved directly
  for all palettes `W` and subgroups `𝔊` via `vecMul_subsetIncidenceMatrix_rat_injective`).

## Formalization notes

- In `arXiv:1501.05181v1` (`main.tex`, Lemma 3 /
  `\label{isomorphismtypes}`, lines 705–718), the equivalence `(i) ↔ (ii) ↔ (iii)` for
  `𝔊 = 𝔖(W)` is stated for arbitrary sets `V, V', W`. While `(i) → (ii)` and `(ii) ↔ (iii)` hold
  unconditionally, `(ii) → (i)` requires extending the induced bijection between the coloring
  ranges `c([V]^h)` and `c'([V']^h)` to a permutation `σ ∈ 𝔖(W)` of the entire palette `W`, which
  holds if and only if `W \ c([V]^h)` and `W \ c'([V']^h)` are equinumerous
  (`isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv`). This holds automatically
  whenever `V` is finite or `W` is finite (`isValuedIsoMapUpToGroup_top_iff_of_finite_or_finite`),
  covering Proposition 4 (`V` finite). When both `V = ℕ` and `W = ℕ` are infinite (`h = 1`),
  `infValuedH` (`{n} ↦ n`, range `ℕ`) and `infValuedH'` (`{n} ↦ n + 1`, range `ℕ \ {0}`) satisfy
  `(ii)` and `(iii)` for `f = id` (`isColoringKernelIso_infValued_id`,
  `isValuedTupleIso_infValued_id`), yet are not isomorphic up to `𝔖(ℕ)` under `id` or any vertex
  bijection (`not_isValuedIsoMapUpToGroup_infValued_id`, `not_isValuedIsoUpToGroup_infValued`).
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_1501_05181

/-! ### 1. Kernel Equivalence `Eq_c` and Associated `2h`-Ary Relation `ρ_c` -/

section KernelAndTupleDefs

variable {h : ℕ} {V V' W : Type*}

/-- The kernel equivalence relation `Eq_c` on `Set.powersetCard V h` associated with a `W`-valued
`h`-uniform hypergraph `H = (V, c)`, relating `A` and `A'` when `H.coloring A = H.coloring A'`. -/
def coloringKernelEq (H : ValuedHypergraph h V W) (A A' : Set.powersetCard V h) : Prop :=
  H.coloring A = H.coloring A'

/-- Definitional unfolding of `coloringKernelEq`. -/
theorem coloringKernelEq_def (H : ValuedHypergraph h V W) :
    coloringKernelEq H = fun A A' ↦ H.coloring A = H.coloring A' := by rfl

/-- Characterization of `coloringKernelEq H A A'` as equality of colorings. -/
@[simp, grind =]
theorem coloringKernelEq_iff (H : ValuedHypergraph h V W) (A A' : Set.powersetCard V h) :
    coloringKernelEq H A A' ↔ H.coloring A = H.coloring A' := by rfl

/-- `coloringKernelEq H` is an equivalence relation on `Set.powersetCard V h`. -/
theorem equivalence_coloringKernelEq (H : ValuedHypergraph h V W) :
    Equivalence (coloringKernelEq H) :=
  ⟨fun _ ↦ rfl, fun hEq ↦ hEq.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- A map `f : V → V'` is an isomorphism of the associated kernel structures `(V, Eq_c)` and
`(V', Eq_{c'})` if `f` is bijective and preserves and reflects `coloringKernelEq` on `h`-element
subsets. -/
def IsColoringKernelIso (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W)
    (f : V → V') : Prop :=
  ∃ hf : Function.Bijective f,
    ∀ A A' : Set.powersetCard V h,
      coloringKernelEq H A A' ↔
        coloringKernelEq H'
          (powersetCardEquiv (Equiv.ofBijective f hf) h A)
          (powersetCardEquiv (Equiv.ofBijective f hf) h A')

/-- Definitional unfolding of `IsColoringKernelIso`. -/
theorem isColoringKernelIso_def (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W)
    (f : V → V') :
    IsColoringKernelIso H H' f ↔
      ∃ hf : Function.Bijective f,
        ∀ A A' : Set.powersetCard V h,
          coloringKernelEq H A A' ↔
            coloringKernelEq H'
              (powersetCardEquiv (Equiv.ofBijective f hf) h A)
              (powersetCardEquiv (Equiv.ofBijective f hf) h A') := by rfl

/-- Characterization of `IsColoringKernelIso` when an equivalence `f : V ≃ V'` is given. -/
theorem isColoringKernelIso_equiv_iff (H : ValuedHypergraph h V W)
    (H' : ValuedHypergraph h V' W) (f : V ≃ V') :
    IsColoringKernelIso H H' f ↔
      ∀ A A' : Set.powersetCard V h,
        coloringKernelEq H A A' ↔
          coloringKernelEq H' (powersetCardEquiv f h A) (powersetCardEquiv f h A') := by
  have hEq : ∀ (hf : Function.Bijective f) (e : Set.powersetCard V h),
      powersetCardEquiv (Equiv.ofBijective f hf) h e = powersetCardEquiv f h e := fun _ e ↦ by
    ext x; simp [powersetCardEquiv_val]
  exact ⟨fun ⟨hf, hker⟩ A A' ↦ by simpa [hEq hf] using hker A A',
    fun hker ↦ ⟨f.bijective, fun A A' ↦ by simpa [hEq f.bijective] using hker A A'⟩⟩

/-- The set `{x_1, ..., x_h}` of the first `h` coordinates of a `2h`-tuple
`x : Fin (2 * h) → V`. -/
def tupleFirstSet (x : Fin (2 * h) → V) : Set V :=
  Set.range fun i : Fin h ↦ x ⟨i.1, by omega⟩

/-- Definitional unfolding of `tupleFirstSet`. -/
theorem tupleFirstSet_def (x : Fin (2 * h) → V) :
    tupleFirstSet x = Set.range fun i : Fin h ↦ x ⟨i.1, by omega⟩ := by rfl

/-- Composing a `2h`-tuple with `f : V → V'` maps `tupleFirstSet` by `Set.image f`. -/
@[simp, grind =]
theorem tupleFirstSet_comp (f : V → V') (x : Fin (2 * h) → V) :
    tupleFirstSet (f ∘ x) = f '' tupleFirstSet x := by
  rw [tupleFirstSet_def, tupleFirstSet_def, ← Set.range_comp]; rfl

/-- The set `{x_{h+1}, ..., x_{2h}}` of the last `h` coordinates of a `2h`-tuple
`x : Fin (2 * h) → V`. -/
def tupleSecondSet (x : Fin (2 * h) → V) : Set V :=
  Set.range fun i : Fin h ↦ x ⟨h + i.1, by omega⟩

/-- Definitional unfolding of `tupleSecondSet`. -/
theorem tupleSecondSet_def (x : Fin (2 * h) → V) :
    tupleSecondSet x = Set.range fun i : Fin h ↦ x ⟨h + i.1, by omega⟩ := by rfl

/-- Composing a `2h`-tuple with `f : V → V'` maps `tupleSecondSet` by `Set.image f`. -/
@[simp, grind =]
theorem tupleSecondSet_comp (f : V → V') (x : Fin (2 * h) → V) :
    tupleSecondSet (f ∘ x) = f '' tupleSecondSet x := by
  rw [tupleSecondSet_def, tupleSecondSet_def, ← Set.range_comp]; rfl

/-- The `2h`-ary relation `ρ_c` associated with a `W`-valued `h`-uniform hypergraph `H = (V, c)`:
a `2h`-tuple `x : Fin (2 * h) → V` belongs to `ρ_c` if its first `h` coordinates and last `h`
coordinates each form an `h`-element subset of `V` assigned equal values by `H.coloring`. -/
def valuedTupleRel (H : ValuedHypergraph h V W) (x : Fin (2 * h) → V) : Prop :=
  ∃ A A' : Set.powersetCard V h,
    (A : Set V) = tupleFirstSet x ∧ (A' : Set V) = tupleSecondSet x ∧
      H.coloring A = H.coloring A'

/-- Definitional unfolding of `valuedTupleRel`. -/
theorem valuedTupleRel_def (H : ValuedHypergraph h V W) (x : Fin (2 * h) → V) :
    valuedTupleRel H x ↔
      ∃ A A' : Set.powersetCard V h,
        (A : Set V) = tupleFirstSet x ∧ (A' : Set V) = tupleSecondSet x ∧
          H.coloring A = H.coloring A' := by rfl

/-- When `A, A' : Set.powersetCard V h` represent the first and second `h`-coordinate sets of `x`,
`valuedTupleRel H x` reduces to `H.coloring A = H.coloring A'`. -/
theorem valuedTupleRel_iff_of_sets (H : ValuedHypergraph h V W) {x : Fin (2 * h) → V}
    {A A' : Set.powersetCard V h} (hA : (A : Set V) = tupleFirstSet x)
    (hA' : (A' : Set V) = tupleSecondSet x) :
    valuedTupleRel H x ↔ H.coloring A = H.coloring A' := by
  rw [valuedTupleRel_def]
  refine ⟨fun ⟨B, B', hB, hB', hcol⟩ ↦ ?_, fun hcol ↦ ⟨A, A', hA, hA', hcol⟩⟩
  have hBA : B = A := Subtype.ext (Finset.coe_inj.mp (hB.trans hA.symm))
  have hB'A' : B' = A' := Subtype.ext (Finset.coe_inj.mp (hB'.trans hA'.symm))
  rwa [← hBA, ← hB'A']

/-- Concatenation `(u₁, u₂) : Fin (2 * h) → V` of two `h`-tuples `u₁ u₂ : Fin h → V`. -/
def concatHalves (u₁ u₂ : Fin h → V) (j : Fin (2 * h)) : V :=
  if hj : j.1 < h then u₁ ⟨j.1, hj⟩ else u₂ ⟨j.1 - h, by omega⟩

/-- Definitional unfolding of `concatHalves`. -/
theorem concatHalves_def (u₁ u₂ : Fin h → V) (j : Fin (2 * h)) :
    concatHalves u₁ u₂ j = if hj : j.1 < h then u₁ ⟨j.1, hj⟩ else u₂ ⟨j.1 - h, by omega⟩ := by rfl

/-- First `h`-coordinate set of `concatHalves u₁ u₂`. -/
@[simp, grind =]
theorem tupleFirstSet_concatHalves (u₁ u₂ : Fin h → V) :
    tupleFirstSet (concatHalves u₁ u₂) = Set.range u₁ := by
  rw [tupleFirstSet_def]; congr 1; ext i; simp [concatHalves_def, i.isLt]

/-- Second `h`-coordinate set of `concatHalves u₁ u₂`. -/
@[simp, grind =]
theorem tupleSecondSet_concatHalves (u₁ u₂ : Fin h → V) :
    tupleSecondSet (concatHalves u₁ u₂) = Set.range u₂ := by
  rw [tupleSecondSet_def]; congr 1; ext i
  have hnot : ¬ (h + i.1 < h) := by omega
  have hsub : h + i.1 - h = i.1 := by omega
  simp [concatHalves_def, hnot, hsub]

/-- Evaluation of `valuedTupleRel` on the concatenation of two injective `h`-tuples
`e₁ e₂ : Fin h ↪ V`. -/
@[simp]
theorem valuedTupleRel_concatHalves_embedding (H : ValuedHypergraph h V W)
    (e₁ e₂ : Fin h ↪ V) :
    valuedTupleRel H (concatHalves e₁ e₂) ↔
      H.coloring ⟨Finset.univ.map e₁, by simp [Set.powersetCard.mem_iff]⟩ =
        H.coloring ⟨Finset.univ.map e₂, by simp [Set.powersetCard.mem_iff]⟩ := by
  apply valuedTupleRel_iff_of_sets H
  · rw [tupleFirstSet_concatHalves]
    ext v; simp
  · rw [tupleSecondSet_concatHalves]
    ext v; simp

/-- A map `f : V → V'` is an isomorphism of the associated `2h`-ary relational structures
`(V, ρ_c)` and `(V', ρ_{c'})` if `f` is bijective and preserves and reflects `valuedTupleRel`
under coordinatewise composition. -/
def IsValuedTupleIso (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W)
    (f : V → V') : Prop :=
  Function.Bijective f ∧ ∀ x : Fin (2 * h) → V, valuedTupleRel H x ↔ valuedTupleRel H' (f ∘ x)

/-- Definitional unfolding of `IsValuedTupleIso`. -/
theorem isValuedTupleIso_def (H : ValuedHypergraph h V W) (H' : ValuedHypergraph h V' W)
    (f : V → V') :
    IsValuedTupleIso H H' f ↔
      Function.Bijective f ∧
        ∀ x : Fin (2 * h) → V, valuedTupleRel H x ↔ valuedTupleRel H' (f ∘ x) := by rfl

end KernelAndTupleDefs

/-! ### 2. Equivalence of Isomorphism Types and Infinite-Palette Sharpness -/

section IsomorphismTypes

private lemma coe_set_powersetCardEquiv {V V' : Type*} (e : V ≃ V') (n : ℕ)
    (A : Set.powersetCard V n) :
    ((powersetCardEquiv e n A : Set.powersetCard V' n) : Set V') = e '' (A : Set V) := by
  change ((powersetCardEquiv e n A : Finset V') : Set V') = e '' ((A : Finset V) : Set V)
  rw [powersetCardEquiv_val, Finset.coe_map, Equiv.coe_toEmbedding]

private lemma exists_tuple_with_range_powersetCard {h : ℕ} {V : Type*}
    (A : Set.powersetCard V h) :
    ∃ u : Fin h → V, (A : Set V) = Set.range u := by
  let eqv : ↥(A : Finset V) ≃ Fin h :=
    (A : Finset V).equivFin.trans (finCongr (Set.powersetCard.card_eq A))
  refine ⟨fun i ↦ (eqv.symm i).1, ?_⟩
  ext v; simp only [Set.mem_range]
  exact ⟨fun hv ↦ ⟨eqv ⟨v, hv⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (eqv.symm i).2⟩

private lemma valuedTupleRel_comp_bijective_iff {h : ℕ} {V V' W : Type*}
    (H' : ValuedHypergraph h V' W) {f : V → V'} (hf : Function.Bijective f)
    (x : Fin (2 * h) → V) :
    valuedTupleRel H' (f ∘ x) ↔
      ∃ A A' : Set.powersetCard V h,
        (A : Set V) = tupleFirstSet x ∧ (A' : Set V) = tupleSecondSet x ∧
          coloringKernelEq H'
            (powersetCardEquiv (Equiv.ofBijective f hf) h A)
            (powersetCardEquiv (Equiv.ofBijective f hf) h A') := by
  let e := Equiv.ofBijective f hf
  have he_coe : (e : V → V') = f := rfl
  rw [valuedTupleRel_def, tupleFirstSet_comp, tupleSecondSet_comp]
  constructor
  · rintro ⟨B, B', hB, hB', hcol⟩
    let A := (powersetCardEquiv e h).symm B
    let A' := (powersetCardEquiv e h).symm B'
    have hAB : powersetCardEquiv e h A = B := (powersetCardEquiv e h).apply_symm_apply B
    have hA'B' : powersetCardEquiv e h A' = B' := (powersetCardEquiv e h).apply_symm_apply B'
    have hA_img : f '' (A : Set V) = f '' tupleFirstSet x := by
      have h1 := coe_set_powersetCardEquiv e h A
      rw [he_coe, hAB] at h1; exact h1.symm.trans hB
    have hA'_img : f '' (A' : Set V) = f '' tupleSecondSet x := by
      have h2 := coe_set_powersetCardEquiv e h A'
      rw [he_coe, hA'B'] at h2; exact h2.symm.trans hB'
    exact ⟨A, A', (Set.image_eq_image hf.injective).mp hA_img,
      (Set.image_eq_image hf.injective).mp hA'_img,
      by rwa [coloringKernelEq_iff, hAB, hA'B']⟩
  · rintro ⟨A, A', hA, hA', hcol⟩
    refine ⟨powersetCardEquiv e h A, powersetCardEquiv e h A', ?_, ?_,
      (coloringKernelEq_iff _ _ _).mp hcol⟩
    · rw [coe_set_powersetCardEquiv, he_coe, hA]
    · rw [coe_set_powersetCardEquiv, he_coe, hA']

/-- Every isomorphism up to a permutation subgroup `𝔊` induces an isomorphism of coloring
kernels. -/
theorem IsValuedIsoMapUpToGroup.isColoringKernelIso {h : ℕ} {V V' W : Type*}
    {𝔊 : Subgroup (Equiv.Perm W)} {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'}
    (hiso : IsValuedIsoMapUpToGroup 𝔊 H H' f) :
    IsColoringKernelIso H H' f := by
  obtain ⟨hf, σ, _, hcol⟩ := hiso
  refine ⟨hf, fun A A' ↦ ?_⟩
  simp only [coloringKernelEq_iff, hcol A, hcol A', σ.injective.eq_iff]

/-- Unconditional equivalence between isomorphism of coloring kernels `(V, Eq_c)` and isomorphism
of the associated `2h`-ary relational structures `(V, ρ_c)`. -/
theorem isColoringKernelIso_iff_isValuedTupleIso {h : ℕ} {V V' W : Type*}
    {H : ValuedHypergraph h V W} {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsColoringKernelIso H H' f ↔ IsValuedTupleIso H H' f := by
  constructor
  · rintro ⟨hf, hker⟩
    refine ⟨hf, fun x ↦ ?_⟩
    rw [valuedTupleRel_def, valuedTupleRel_comp_bijective_iff H' hf x]
    exact ⟨fun ⟨A, A', hA, hA', hc⟩ ↦ ⟨A, A', hA, hA', (hker A A').mp hc⟩,
      fun ⟨A, A', hA, hA', hc⟩ ↦ ⟨A, A', hA, hA', (hker A A').mpr hc⟩⟩
  · rintro ⟨hf, hrel⟩
    refine ⟨hf, fun A A' ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := exists_tuple_with_range_powersetCard A
    obtain ⟨u₂, hu₂⟩ := exists_tuple_with_range_powersetCard A'
    let x := concatHalves u₁ u₂
    have hA : (A : Set V) = tupleFirstSet x := hu₁.trans (tupleFirstSet_concatHalves u₁ u₂).symm
    have hA' : (A' : Set V) = tupleSecondSet x :=
      hu₂.trans (tupleSecondSet_concatHalves u₁ u₂).symm
    have hx := hrel x
    rw [valuedTupleRel_iff_of_sets H hA hA', valuedTupleRel_comp_bijective_iff H' hf x] at hx
    rw [coloringKernelEq_iff]
    refine ⟨fun hcol ↦ ?_, fun hcol' ↦ hx.mpr ⟨A, A', hA, hA', hcol'⟩⟩
    obtain ⟨B, B', hB, hB', hcol'⟩ := hx.mp hcol
    have hBA : B = A := Subtype.ext (Finset.coe_inj.mp (hB.trans hA.symm))
    have hB'A' : B' = A' := Subtype.ext (Finset.coe_inj.mp (hB'.trans hA'.symm))
    rwa [← hBA, ← hB'A']

private noncomputable def setComplSumEquiv {α : Type*} (S : Set α) : ↥S ⊕ ↥Sᶜ ≃ α where
  toFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  invFun a := by classical exact if ha : a ∈ S then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
  left_inv
    | Sum.inl ⟨a, ha⟩ => by classical simp [ha]
    | Sum.inr ⟨a, ha⟩ => by classical have hna : a ∉ S := ha; simp [hna]
  right_inv a := by classical by_cases ha : a ∈ S <;> simp [ha]

private noncomputable def coloringRangeEquivOfKernelIso {h : ℕ} {V V' W : Type*}
    {H : ValuedHypergraph h V W} {H' : ValuedHypergraph h V' W} {f : V → V'}
    (hf : Function.Bijective f)
    (hker : ∀ A A' : Set.powersetCard V h,
      coloringKernelEq H A A' ↔
        coloringKernelEq H'
          (powersetCardEquiv (Equiv.ofBijective f hf) h A)
          (powersetCardEquiv (Equiv.ofBijective f hf) h A')) :
    ↥(Set.range H.coloring) ≃ ↥(Set.range H'.coloring) := by
  let e := Equiv.ofBijective f hf
  refine
    { toFun := fun y ↦ ⟨H'.coloring (powersetCardEquiv e h y.2.choose), Set.mem_range_self _⟩
      invFun := fun z ↦
        ⟨H.coloring ((powersetCardEquiv e h).symm z.2.choose), Set.mem_range_self _⟩
      left_inv := fun y ↦ ?_
      right_inv := fun z ↦ ?_ }
  · apply Subtype.ext; dsimp only
    set A := y.2.choose
    have hAy : H.coloring A = y.1 := y.2.choose_spec
    set z : ↥(Set.range H'.coloring) :=
      ⟨H'.coloring (powersetCardEquiv e h A), Set.mem_range_self _⟩
    set B := z.2.choose
    have hBz : H'.coloring B = H'.coloring (powersetCardEquiv e h A) := z.2.choose_spec
    have hB_eq : powersetCardEquiv e h ((powersetCardEquiv e h).symm B) = B :=
      (powersetCardEquiv e h).apply_symm_apply B
    have hcol' : coloringKernelEq H' (powersetCardEquiv e h ((powersetCardEquiv e h).symm B))
        (powersetCardEquiv e h A) := by
      rw [coloringKernelEq_iff, hB_eq]; exact hBz
    exact ((coloringKernelEq_iff _ _ _).mp ((hker _ A).mpr hcol')).trans hAy
  · apply Subtype.ext; dsimp only
    set B := z.2.choose
    have hBz : H'.coloring B = z.1 := z.2.choose_spec
    set A := (powersetCardEquiv e h).symm B
    have hAB : powersetCardEquiv e h A = B := (powersetCardEquiv e h).apply_symm_apply B
    set y : ↥(Set.range H.coloring) := ⟨H.coloring A, Set.mem_range_self A⟩
    have hcol : coloringKernelEq H y.2.choose A := y.2.choose_spec
    have hcol' :
        coloringKernelEq H' (powersetCardEquiv e h y.2.choose) (powersetCardEquiv e h A) :=
      (hker y.2.choose A).mp hcol
    rw [coloringKernelEq_iff, hAB] at hcol'
    exact hcol'.trans hBz

private lemma coloringRangeEquivOfKernelIso_apply_coloring {h : ℕ} {V V' W : Type*}
    {H : ValuedHypergraph h V W} {H' : ValuedHypergraph h V' W} {f : V → V'}
    (hf : Function.Bijective f)
    (hker : ∀ A A' : Set.powersetCard V h,
      coloringKernelEq H A A' ↔
        coloringKernelEq H'
          (powersetCardEquiv (Equiv.ofBijective f hf) h A)
          (powersetCardEquiv (Equiv.ofBijective f hf) h A'))
    (A : Set.powersetCard V h) :
    (coloringRangeEquivOfKernelIso hf hker ⟨H.coloring A, Set.mem_range_self A⟩).1 =
      H'.coloring (powersetCardEquiv (Equiv.ofBijective f hf) h A) := by
  dsimp only [coloringRangeEquivOfKernelIso]
  set y : ↥(Set.range H.coloring) := ⟨H.coloring A, Set.mem_range_self A⟩
  have hcol : coloringKernelEq H y.2.choose A := y.2.choose_spec
  exact (coloringKernelEq_iff _ _ _).mp ((hker y.2.choose A).mp hcol)

/-- Exact characterization of isomorphy up to `Equiv.Perm W` (`𝔊 = ⊤`) in terms of
`IsColoringKernelIso`: `f` is an isomorphism from `H` to `H'` up to `Equiv.Perm W` if and only if
`f` is a coloring-kernel isomorphism and the complements of `Set.range H.coloring` and
`Set.range H'.coloring` in `W` are equinumerous. -/
theorem isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv
    {h : ℕ} {V V' W : Type*} {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔
      IsColoringKernelIso H H' f ∧
        Nonempty (↥(Set.range H.coloring)ᶜ ≃ ↥(Set.range H'.coloring)ᶜ) := by
  constructor
  · intro hiso
    refine ⟨hiso.isColoringKernelIso, ?_⟩
    obtain ⟨hf, σ, _, hcol⟩ := hiso
    let e := Equiv.ofBijective f hf
    have hmem : ∀ w : W, w ∈ Set.range H.coloring ↔ σ w ∈ Set.range H'.coloring := fun w ↦
      ⟨fun ⟨A, hA⟩ ↦ ⟨powersetCardEquiv e h A, hA ▸ hcol A⟩, fun ⟨B, hB⟩ ↦
        ⟨(powersetCardEquiv e h).symm B, σ.injective <| by
          rw [← hcol ((powersetCardEquiv e h).symm B),
            (powersetCardEquiv e h).apply_symm_apply B, hB]⟩⟩
    exact ⟨{
      toFun := fun ⟨w, hw⟩ ↦ ⟨σ w, fun hmem' ↦ hw ((hmem w).mpr hmem')⟩
      invFun := fun ⟨w', hw'⟩ ↦ ⟨σ.symm w', fun hmem' ↦ hw' (by
        have := (hmem (σ.symm w')).mp hmem'; rwa [σ.apply_symm_apply] at this)⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (σ.symm_apply_apply w)
      right_inv := fun ⟨w', _⟩ ↦ Subtype.ext (σ.apply_symm_apply w') }⟩
  · rintro ⟨⟨hf, hker⟩, ⟨e_compl⟩⟩
    let e_im := coloringRangeEquivOfKernelIso hf hker
    let c₁ := setComplSumEquiv (Set.range H.coloring)
    let c₂ := setComplSumEquiv (Set.range H'.coloring)
    let σ : Equiv.Perm W := c₁.symm.trans ((Equiv.sumCongr e_im e_compl).trans c₂)
    refine ⟨hf, σ, Subgroup.mem_top σ, fun A ↦ ?_⟩
    let y : ↥(Set.range H.coloring) := ⟨H.coloring A, Set.mem_range_self A⟩
    have hc₁ : c₁.symm (H.coloring A) = Sum.inl y := c₁.symm_apply_apply (Sum.inl y)
    symm
    change c₂ ((Equiv.sumCongr e_im e_compl) (c₁.symm (H.coloring A))) =
      H'.coloring (powersetCardEquiv (Equiv.ofBijective f hf) h A)
    rw [hc₁]
    exact coloringRangeEquivOfKernelIso_apply_coloring hf hker A

/-- Exact characterization of isomorphy up to `Equiv.Perm W` (`𝔊 = ⊤`) in terms of
`IsValuedTupleIso` and equinumerosity of co-ranges. -/
theorem isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_and_complEquiv
    {h : ℕ} {V V' W : Type*} {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔
      IsValuedTupleIso H H' f ∧
        Nonempty (↥(Set.range H.coloring)ᶜ ≃ ↥(Set.range H'.coloring)ᶜ) := by
  rw [isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv,
    isColoringKernelIso_iff_isValuedTupleIso]

private noncomputable def complDecompEquiv {W : Type*} (A B : Set W) :
    ↥Aᶜ ≃ ↥(B \ A) ⊕ ↥(A ∪ B)ᶜ where
  toFun x := by
    classical
    exact if hxB : x.1 ∈ B then Sum.inl ⟨x.1, hxB, x.2⟩
      else Sum.inr ⟨x.1, fun h ↦ h.elim x.2 hxB⟩
  invFun
    | Sum.inl y => ⟨y.1, y.2.2⟩
    | Sum.inr y => ⟨y.1, fun hA ↦ y.2 (Or.inl hA)⟩
  left_inv x := by classical by_cases hxB : x.1 ∈ B <;> simp [hxB]
  right_inv
    | Sum.inl ⟨w, hwB, _⟩ => by classical simp [hwB]
    | Sum.inr ⟨w, hw⟩ => by
      classical have hnwB : w ∉ B := fun hB ↦ hw (Or.inr hB); simp [hnwB]

private lemma nonempty_compl_equiv_of_finite_equiv {W : Type*} {S₁ S₂ : Set W}
    (h₁ : S₁.Finite) (h₂ : S₂.Finite) (he : Nonempty (↥S₁ ≃ ↥S₂)) :
    Nonempty (↥S₁ᶜ ≃ ↥S₂ᶜ) := by
  obtain ⟨e_im⟩ := he
  have hncard : S₁.ncard = S₂.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e_im]
  have hd₁ : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hd₂ : Disjoint (S₂ \ S₁) (S₂ ∩ S₁) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hu₁ : (S₁ \ S₂).ncard + (S₁ ∩ S₂).ncard = S₁.ncard := by
    rw [← Set.ncard_union_eq hd₁ h₁.sdiff (h₁.inter_of_left S₂), Set.sdiff_union_inter]
  have hu₂ : (S₂ \ S₁).ncard + (S₁ ∩ S₂).ncard = S₂.ncard := by
    have hcomm : S₂ ∩ S₁ = S₁ ∩ S₂ := Set.inter_comm S₂ S₁
    rw [← hcomm, ← Set.ncard_union_eq hd₂ h₂.sdiff (h₂.inter_of_left S₁), Set.sdiff_union_inter]
  have hdiff_ncard : (S₂ \ S₁).ncard = (S₁ \ S₂).ncard := by omega
  have : Fintype ↥(S₂ \ S₁) := h₂.sdiff.fintype
  have : Fintype ↥(S₁ \ S₂) := h₁.sdiff.fintype
  have hdiff_card : Fintype.card ↥(S₂ \ S₁) = Fintype.card ↥(S₁ \ S₂) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hdiff_ncard]
  let e_diff : ↥(S₂ \ S₁) ≃ ↥(S₁ \ S₂) := Fintype.equivOfCardEq hdiff_card
  let e_rest : ↥(S₁ ∪ S₂)ᶜ ≃ ↥(S₂ ∪ S₁)ᶜ :=
    { toFun := fun x ↦ ⟨x.1, by simpa [Set.union_comm] using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simpa [Set.union_comm] using x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨(complDecompEquiv S₁ S₂).trans
    ((Equiv.sumCongr e_diff e_rest).trans (complDecompEquiv S₂ S₁).symm)⟩

private lemma finite_powersetCard_of_finite {V : Type*} [Finite V] (h : ℕ) :
    Finite (Set.powersetCard V h) := by
  classical cases nonempty_fintype V; infer_instance

/-- On a finite vertex set `V` (even for an infinite palette `W`), `f` is an isomorphism up to
`Equiv.Perm W` if and only if `f` is a coloring-kernel isomorphism. -/
theorem isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite
    {h : ℕ} {V V' W : Type*} [Finite V] {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsColoringKernelIso H H' f := by
  rw [isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv]
  refine ⟨fun h ↦ h.1, fun hker ↦ ⟨hker, ?_⟩⟩
  obtain ⟨hf, hk⟩ := hker
  have : Finite (Set.powersetCard V h) := finite_powersetCard_of_finite h
  have : Finite V' := Finite.of_equiv V (Equiv.ofBijective f hf)
  have : Finite (Set.powersetCard V' h) := finite_powersetCard_of_finite h
  exact nonempty_compl_equiv_of_finite_equiv (Set.finite_range H.coloring)
    (Set.finite_range H'.coloring) ⟨coloringRangeEquivOfKernelIso hf hk⟩

/-- On a finite vertex set `V` (even for an infinite palette `W`), `f` is an isomorphism up to
`Equiv.Perm W` if and only if `f` is an isomorphism of the associated `2h`-ary structures. -/
theorem isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite
    {h : ℕ} {V V' W : Type*} [Finite V] {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsValuedTupleIso H H' f := by
  rw [isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite,
    isColoringKernelIso_iff_isValuedTupleIso]

/-- For a finite palette `W` (even on infinite vertex sets), `f` is an isomorphism up to
`Equiv.Perm W` if and only if `f` is a coloring-kernel isomorphism. -/
theorem isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite_palette
    {h : ℕ} {V V' W : Type*} [Finite W] {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsColoringKernelIso H H' f := by
  rw [isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv]
  refine ⟨fun h ↦ h.1, fun hker ↦ ⟨hker, ?_⟩⟩
  obtain ⟨hf, hk⟩ := hker
  exact nonempty_compl_equiv_of_finite_equiv (Set.toFinite _) (Set.toFinite _)
    ⟨coloringRangeEquivOfKernelIso hf hk⟩

/-- For a finite palette `W` (even on infinite vertex sets), `f` is an isomorphism up to
`Equiv.Perm W` if and only if `f` is an isomorphism of the associated `2h`-ary structures. -/
theorem isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite_palette
    {h : ℕ} {V V' W : Type*} [Finite W] {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} :
    IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsValuedTupleIso H H' f := by
  rw [isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite_palette,
    isColoringKernelIso_iff_isValuedTupleIso]

/-- Combined equivalence between `IsValuedIsoMapUpToGroup ⊤`, `IsColoringKernelIso`, and
`IsValuedTupleIso` whenever `V` is finite or `W` is finite. -/
theorem isValuedIsoMapUpToGroup_top_iff_of_finite_or_finite
    {h : ℕ} {V V' W : Type*} {H : ValuedHypergraph h V W}
    {H' : ValuedHypergraph h V' W} {f : V → V'} (hfin : Finite V ∨ Finite W) :
    (IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsColoringKernelIso H H' f) ∧
      (IsValuedIsoMapUpToGroup ⊤ H H' f ↔ IsValuedTupleIso H H' f) := by
  rcases hfin with hV | hW
  · exact ⟨isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite,
      isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite⟩
  · exact ⟨isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_of_finite_palette,
      isValuedIsoMapUpToGroup_top_iff_isValuedTupleIso_of_finite_palette⟩

/-! ### 3. Infinite-Palette Counterexample (`V = ℕ`, `W = ℕ`, `h = 1`) -/

/-- `ℕ`-valued `1`-uniform hypergraph on `ℕ` assigning to each singleton `{n}` its element `n`
(surjective onto `ℕ`). -/
def infValuedH : ValuedHypergraph 1 ℕ ℕ where
  coloring e := (e : Finset ℕ).sum id

/-- Definitional unfolding of `infValuedH`. -/
theorem infValuedH_def : infValuedH = { coloring := fun e ↦ (e : Finset ℕ).sum id } := by rfl

/-- Evaluation of `infValuedH.coloring`. -/
@[simp, grind =]
theorem infValuedH_coloring (e : Set.powersetCard ℕ 1) :
    infValuedH.coloring e = (e : Finset ℕ).sum id := by rfl

/-- `ℕ`-valued `1`-uniform hypergraph on `ℕ` assigning to each singleton `{n}` the value `n + 1`
(missing `0` from its range). -/
def infValuedH' : ValuedHypergraph 1 ℕ ℕ where
  coloring e := (e : Finset ℕ).sum id + 1

/-- Definitional unfolding of `infValuedH'`. -/
theorem infValuedH'_def : infValuedH' = { coloring := fun e ↦ (e : Finset ℕ).sum id + 1 } := by
  rfl

/-- Evaluation of `infValuedH'.coloring`. -/
@[simp, grind =]
theorem infValuedH'_coloring (e : Set.powersetCard ℕ 1) :
    infValuedH'.coloring e = (e : Finset ℕ).sum id + 1 := by rfl

/-- The identity map `id : ℕ → ℕ` is a coloring-kernel isomorphism from `infValuedH` to
`infValuedH'`. -/
theorem isColoringKernelIso_infValued_id :
    IsColoringKernelIso infValuedH infValuedH' id := by
  have hid : (id : ℕ → ℕ) = ⇑(Equiv.refl ℕ) := rfl
  rw [hid, isColoringKernelIso_equiv_iff]
  intro A A'
  have hEq : ∀ e : Set.powersetCard ℕ 1, powersetCardEquiv (Equiv.refl ℕ) 1 e = e := fun e ↦ by
    ext x; simp [powersetCardEquiv_val]
  simp [hEq]

/-- The identity map `id : ℕ → ℕ` is an isomorphism of the associated `2`-ary relational
structures from `infValuedH` to `infValuedH'`. -/
theorem isValuedTupleIso_infValued_id :
    IsValuedTupleIso infValuedH infValuedH' id :=
  isColoringKernelIso_iff_isValuedTupleIso.mp isColoringKernelIso_infValued_id

/-- `infValuedH` and `infValuedH'` are not isomorphic up to `Equiv.Perm ℕ` under any bijection
`f : ℕ → ℕ`, because `infValuedH.coloring` is surjective onto `ℕ` whereas `0` does not lie in
`Set.range infValuedH'.coloring`. -/
theorem not_isValuedIsoUpToGroup_infValued :
    ¬ IsValuedIsoUpToGroup ⊤ infValuedH infValuedH' := by
  rintro ⟨f, hiso⟩
  obtain ⟨_, ⟨e_compl⟩⟩ :=
    isValuedIsoMapUpToGroup_top_iff_isColoringKernelIso_and_complEquiv.mp hiso
  have h0 : (0 : ℕ) ∈ (Set.range infValuedH'.coloring)ᶜ := by
    rintro ⟨e, he⟩; simp only [infValuedH'_coloring] at he; omega
  obtain ⟨w, hw⟩ := e_compl.symm ⟨0, h0⟩
  exact hw ⟨⟨{w}, by simp [Set.powersetCard.mem_iff]⟩, by simp⟩

/-- In particular, `id : ℕ → ℕ` is not an isomorphism up to `Equiv.Perm ℕ` from `infValuedH` to
`infValuedH'`, despite being both a coloring-kernel and a `2`-ary tuple isomorphism. -/
theorem not_isValuedIsoMapUpToGroup_infValued_id :
    ¬ IsValuedIsoMapUpToGroup ⊤ infValuedH infValuedH' id :=
  fun hiso ↦ not_isValuedIsoUpToGroup_infValued ⟨id, hiso⟩

end IsomorphismTypes

/-! ### 4. Downward `k`-Hypomorphy up to a Permutation Subgroup `𝔊` -/

section DownwardHypomorphy

private def pushSub {V : Type*} {t : ℕ} (S : Set V) :
    Set.powersetCard ↥S t ↪ Set.powersetCard V t where
  toFun Y := Set.powersetCard.map t (Function.Embedding.subtype (· ∈ S)) Y
  inj' _ _ hEq := Subtype.ext <|
    Finset.map_injective (Function.Embedding.subtype (· ∈ S)) (congrArg Subtype.val hEq)

private lemma coe_finset_pushSub {V : Type*} {t : ℕ} (S : Set V) (Y : Set.powersetCard ↥S t) :
    ((pushSub S Y : Set.powersetCard V t) : Finset V) =
      (Y : Finset ↥S).map (Function.Embedding.subtype (· ∈ S)) := rfl

private lemma pushSub_subset_of_powersetCard {V : Type*} {t k : ℕ}
    (K : Set.powersetCard V k) (Y : Set.powersetCard ↥(K : Set V) t) :
    ((pushSub (K : Set V) Y : Set.powersetCard V t) : Finset V) ⊆ (K : Finset V) := by
  intro v hv
  rw [coe_finset_pushSub, Finset.mem_map] at hv
  obtain ⟨y, _, rfl⟩ := hv
  exact y.2

private lemma exists_pushSub_eq_of_subset {V : Type*} {t : ℕ} {S : Set V}
    {X : Set.powersetCard V t} (hXS : (X : Set V) ⊆ S) :
    ∃ Y : Set.powersetCard ↥S t, pushSub S Y = X := by
  classical
  let Y_fin : Finset ↥S := (X : Finset V).subtype (· ∈ S)
  have hmap : Y_fin.map (Function.Embedding.subtype (· ∈ S)) = (X : Finset V) := by
    ext v
    simp only [Y_fin, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, hXS hv⟩⟩
  have hcard : Y_fin.card = t := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), hmap,
      Set.powersetCard.card_eq X]
  exact ⟨⟨Y_fin, Set.powersetCard.mem_iff.mpr hcard⟩, Subtype.ext hmap⟩

private def vertexEquivPushSub {V : Type*} {t : ℕ} (S : Set V) (Y : Set.powersetCard ↥S t) :
    ↥(Y : Set ↥S) ≃ ↥(pushSub S Y : Set V) where
  toFun z := ⟨z.1.1, by
    change z.1.1 ∈ ((pushSub S Y : Set.powersetCard V t) : Finset V)
    rw [coe_finset_pushSub, Finset.mem_map]; exact ⟨z.1, z.2, rfl⟩⟩
  invFun v :=
    have hv : ∃ y ∈ (Y : Finset ↥S), (y : V) = v.1 := by
      have hv_mem : v.1 ∈ ((pushSub S Y : Set.powersetCard V t) : Finset V) := v.2
      rwa [coe_finset_pushSub, Finset.mem_map] at hv_mem
    ⟨⟨v.1, by obtain ⟨y, _, hy⟩ := hv; exact hy ▸ y.2⟩, by
      obtain ⟨y, hyY, hy⟩ := hv
      have hyeq : (⟨v.1, hy ▸ y.2⟩ : ↥S) = y := Subtype.ext hy.symm
      exact hyeq.symm ▸ hyY⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private lemma isValuedIsoUpToGroup_induce_pushSub {h t : ℕ} {V W : Type*}
    (𝔊 : Subgroup (Equiv.Perm W)) (M : ValuedHypergraph h V W) (S : Set V)
    (Y : Set.powersetCard ↥S t) :
    IsValuedIsoUpToGroup 𝔊
      ((M.induce S).induce (Y : Set ↥S)) (M.induce (pushSub S Y : Set V)) := by
  rw [isValuedIsoUpToGroup_iff]
  refine ⟨vertexEquivPushSub S Y, 1, 𝔊.one_mem, fun e ↦ ?_⟩
  simp only [ValuedHypergraph.induce_coloring, Equiv.Perm.coe_one, id_eq]
  congr 1; apply Subtype.ext; ext v
  simp only [Set.powersetCard.map, powersetCardEquiv_val, Finset.mem_map,
    Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨vertexEquivPushSub S Y z, ⟨z, hz, rfl⟩, rfl⟩

private lemma isValuedIsoUpToGroup_induce_powersetCardEquiv {h t : ℕ} {U U' W : Type*}
    {𝔊 : Subgroup (Equiv.Perm W)} {M : ValuedHypergraph h U W}
    {M' : ValuedHypergraph h U' W} {φ : U ≃ U'} {σ : Equiv.Perm W} (hσ : σ ∈ 𝔊)
    (hcol : ∀ e : Set.powersetCard U h,
      M'.coloring (powersetCardEquiv φ h e) = σ (M.coloring e))
    (Y : Set.powersetCard U t) :
    IsValuedIsoUpToGroup 𝔊
      (M.induce (Y : Set U)) (M'.induce (powersetCardEquiv φ t Y : Set U')) := by
  let φY : ↥(Y : Set U) ≃ ↥(powersetCardEquiv φ t Y : Set U') :=
    { toFun := fun z ↦ ⟨φ z.1, by
        change φ z.1 ∈ (powersetCardEquiv φ t Y : Finset U')
        rw [powersetCardEquiv_val, Finset.mem_map]; exact ⟨z.1, z.2, rfl⟩⟩
      invFun := fun z' ↦ ⟨φ.symm z'.1, by
        have hz' : z'.1 ∈ (powersetCardEquiv φ t Y : Finset U') := z'.2
        rw [powersetCardEquiv_val, Finset.mem_map] at hz'
        obtain ⟨u, hu, hφu⟩ := hz'
        have hsymm : φ.symm z'.1 = u := by rw [← hφu]; exact φ.symm_apply_apply u
        change φ.symm z'.1 ∈ (Y : Finset U); rwa [hsymm]⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun z' ↦ Subtype.ext (φ.apply_symm_apply z'.1) }
  rw [isValuedIsoUpToGroup_iff]
  refine ⟨φY, σ, hσ, fun e ↦ ?_⟩
  simp only [ValuedHypergraph.induce_coloring]
  have hmap :
      Set.powersetCard.map h
          (Function.Embedding.subtype (· ∈ (powersetCardEquiv φ t Y : Set U')))
          (powersetCardEquiv φY h e) =
        powersetCardEquiv φ h
          (Set.powersetCard.map h (Function.Embedding.subtype (· ∈ (Y : Set U))) e) := by
    apply Subtype.ext; ext u'
    simp only [Set.powersetCard.map, powersetCardEquiv_val, Finset.mem_map,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨φY z, ⟨z, hz, rfl⟩, rfl⟩
  rw [hmap]
  exact hcol _

private lemma vecMul_subsetIncidenceMatrix_eq_sum_pushSub {V : Type*} [Fintype V] [DecidableEq V]
    {t k : ℕ} (w : Set.powersetCard V t → ℚ) (K : Set.powersetCard V k)
    [Fintype ↥(K : Set V)] :
    (w ᵥ* subsetIncidenceMatrix ℚ V t k) K =
      ∑ Y : Set.powersetCard ↥(K : Set V) t, w (pushSub (K : Set V) Y) := by
  have huniv_map :
      (Finset.univ : Finset (Set.powersetCard ↥(K : Set V) t)).map (pushSub (K : Set V)) =
        Finset.univ.filter (fun X : Set.powersetCard V t ↦ (X : Finset V) ⊆ (K : Finset V)) := by
    ext X
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨Y, hY⟩ ↦ hY ▸ pushSub_subset_of_powersetCard K Y,
      fun hXK ↦ exists_pushSub_eq_of_subset fun _ hv ↦ hXK hv⟩
  rw [Matrix.vecMul, dotProduct]
  have hsum :
      (∑ X : Set.powersetCard V t, w X * subsetIncidenceMatrix ℚ V t k X K) =
        ∑ X ∈ Finset.univ.filter (fun X : Set.powersetCard V t ↦ (X : Finset V) ⊆ (K : Finset V)),
          w X := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [subsetIncidenceMatrix_apply]; split_ifs <;> simp
  rw [hsum, ← huniv_map, Finset.sum_map]

/-- **Downward `k`-Hypomorphy up to `𝔊`**: for any palette `W`, any permutation subgroup
`𝔊 : Subgroup (Equiv.Perm W)`, and any finite vertex type `V` with `k ≤ Fintype.card V` and
`t ≤ min k (Fintype.card V - k)`, two `W`-valued `h`-uniform hypergraphs on `V` that are
`k`-hypomorphic up to `𝔊` are also `t`-hypomorphic up to `𝔊`. -/
theorem IsValuedKHypomorphicUpToGroup.mono_of_le_min {h k t : ℕ} {V W : Type*} [Fintype V]
    {𝔊 : Subgroup (Equiv.Perm W)} {H H' : ValuedHypergraph h V W}
    (hk : k ≤ Fintype.card V) (ht : t ≤ min k (Fintype.card V - k))
    (hhyp : IsValuedKHypomorphicUpToGroup 𝔊 k H H') :
    IsValuedKHypomorphicUpToGroup 𝔊 t H H' := by
  classical
  intro L₀
  let G : ValuedHypergraph h ↥(L₀ : Set V) W := H.induce (L₀ : Set V)
  let w : ValuedHypergraph h V W → Set.powersetCard V t → ℚ :=
    fun M X ↦ if IsValuedIsoUpToGroup 𝔊 (M.induce (X : Set V)) G then 1 else 0
  have hmul : w H ᵥ* subsetIncidenceMatrix ℚ V t k =
      w H' ᵥ* subsetIncidenceMatrix ℚ V t k := by
    ext K
    rw [vecMul_subsetIncidenceMatrix_eq_sum_pushSub,
      vecMul_subsetIncidenceMatrix_eq_sum_pushSub]
    obtain ⟨φ, σ, hσ, hcol⟩ := (isValuedIsoUpToGroup_iff 𝔊 _ _).mp (hhyp K)
    rw [← Equiv.sum_comp (powersetCardEquiv φ t) (fun Y ↦ w H' (pushSub (K : Set V) Y))]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have h₁ := isValuedIsoUpToGroup_induce_pushSub 𝔊 H (K : Set V) Y
    have h₂ := isValuedIsoUpToGroup_induce_powersetCardEquiv hσ hcol Y
    have h₃ := isValuedIsoUpToGroup_induce_pushSub 𝔊 H' (K : Set V) (powersetCardEquiv φ t Y)
    have h123 : IsValuedIsoUpToGroup 𝔊 (H.induce (pushSub (K : Set V) Y : Set V))
        (H'.induce (pushSub (K : Set V) (powersetCardEquiv φ t Y) : Set V)) :=
      h₁.symm.trans (h₂.trans h₃)
    exact if_congr ⟨h123.symm.trans, h123.trans⟩ rfl rfl
  have hw_eq : w H = w H' := vecMul_subsetIncidenceMatrix_rat_injective hk ht hmul
  have hwL₀ : w H' L₀ = 1 := by
    rw [← hw_eq]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (IsValuedIsoUpToGroup.refl 𝔊 G) hnot
  dsimp only [w] at hwL₀
  split_ifs at hwL₀ with hiso'
  · exact hiso'.symm
  · norm_num at hwL₀

/-- Additive-bound formulation of `IsValuedKHypomorphicUpToGroup.mono_of_le_min`: if `t ≤ k` and
`t + k ≤ Fintype.card V`, then `k`-hypomorphy up to `𝔊` implies `t`-hypomorphy up to `𝔊`. -/
theorem IsValuedKHypomorphicUpToGroup.mono_of_add_le {h k t : ℕ} {V W : Type*} [Fintype V]
    {𝔊 : Subgroup (Equiv.Perm W)} {H H' : ValuedHypergraph h V W}
    (htk : t ≤ k) (hv : t + k ≤ Fintype.card V)
    (hhyp : IsValuedKHypomorphicUpToGroup 𝔊 k H H') :
    IsValuedKHypomorphicUpToGroup 𝔊 t H H' :=
  hhyp.mono_of_le_min (by omega) (by omega)

/-- Uniform `2 * k - 1 ≤ Fintype.card V` downward hypomorphy up to `𝔊` for all `t ≤ k`. -/
theorem IsValuedKHypomorphicUpToGroup.mono_of_two_mul_sub_one_le {h k t : ℕ} {V W : Type*}
    [Fintype V] {𝔊 : Subgroup (Equiv.Perm W)} {H H' : ValuedHypergraph h V W}
    (htk : t ≤ k) (hv : 2 * k - 1 ≤ Fintype.card V)
    (hhyp : IsValuedKHypomorphicUpToGroup 𝔊 k H H') :
    IsValuedKHypomorphicUpToGroup 𝔊 t H H' := by
  rcases eq_or_lt_of_le htk with rfl | hlt
  · exact hhyp
  · exact hhyp.mono_of_le_min (by omega) (by omega)

private lemma exists_finset_superset_card_eq {V : Type*} [Infinite V]
    (s : Finset V) {n : ℕ} (hsn : s.card ≤ n) :
    ∃ u : Finset V, s ⊆ u ∧ u.card = n := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
  induction d with
  | zero => exact ⟨s, Subset.rfl, by omega⟩
  | succ d ih =>
    obtain ⟨u, hsu, huc⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset u
    exact ⟨insert v u, hsu.trans (subset_insert v u),
      by rw [card_insert_of_notMem hv, huc]; omega⟩

/-- On an infinite vertex type `V`, `k`-hypomorphy up to `𝔊` implies `t`-hypomorphy up to `𝔊` for
every `t ≤ k`. -/
theorem IsValuedKHypomorphicUpToGroup.mono_of_infinite {h k t : ℕ} {V W : Type*} [Infinite V]
    {𝔊 : Subgroup (Equiv.Perm W)} {H H' : ValuedHypergraph h V W}
    (htk : t ≤ k) (hhyp : IsValuedKHypomorphicUpToGroup 𝔊 k H H') :
    IsValuedKHypomorphicUpToGroup 𝔊 t H H' := by
  classical
  intro L₀
  obtain ⟨U_fin, hLU, hUcard⟩ := exists_finset_superset_card_eq (L₀ : Finset V)
    (n := t + k) (by rw [Set.powersetCard.card_eq L₀]; omega)
  let S : Set V := (U_fin : Set V)
  have : Fintype ↥S := U_fin.finite_toSet.fintype
  have hcardS : Fintype.card ↥S = t + k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hUcard]
  have hhypS : IsValuedKHypomorphicUpToGroup 𝔊 k (H.induce S) (H'.induce S) := fun K_S ↦
    (isValuedIsoUpToGroup_induce_pushSub 𝔊 H S K_S).trans
      ((hhyp (pushSub S K_S)).trans (isValuedIsoUpToGroup_induce_pushSub 𝔊 H' S K_S).symm)
  have htS : IsValuedKHypomorphicUpToGroup 𝔊 t (H.induce S) (H'.induce S) :=
    hhypS.mono_of_add_le htk (by omega)
  obtain ⟨L_S, hpush⟩ := exists_pushSub_eq_of_subset (S := S) (X := L₀) (fun v hv ↦ hLU hv)
  have h₁ := isValuedIsoUpToGroup_induce_pushSub 𝔊 H S L_S
  have h₃ := isValuedIsoUpToGroup_induce_pushSub 𝔊 H' S L_S
  rw [hpush] at h₁ h₃
  exact h₁.symm.trans ((htS L_S).trans h₃)

end DownwardHypomorphy

end Papers.arxiv_1501_05181
