module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Lucien Haddad, Maurice
   Pouzet, Karsten Schölzel, "Hereditarily rigid relations", arXiv:1505.02691 (v1),
   https://arxiv.org/abs/1505.02691v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1505_02691.AntichainCharacterization

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Hereditarily 2-Rigid Relations: Exact Existence Criterion (`arXiv:1505.02691`)

This module formalizes Section 3 (the case $\ell = 2$) of Miguel Couceiro, Lucien Haddad, Maurice
Pouzet, and Karsten Schölzel, *Hereditarily rigid relations* (`arXiv:1505.02691`,
`arXiv:1505.02691v1`, `main.tex` L465–483):

1. **Surjection counts at $\ell = 2$**: proves $s(h, 2) = 2^h - 2$ for $h \ge 1$ (`surjCount_two`),
   evenness of $s(h, 2)$ for all $h$ (`surjCount_two_even`), and oddness of
   $s(h, 2) / 2 = 2^{h - 1} - 1$ for $h \ge 2$ (`surjCount_two_half`, `surjCount_two_half_odd`).
2. **Unique maximal antichain $\mathcal{X}_2^h$ and dual involution**: defines the coordinatewise
   bit-flip involution `dualTuple` on `Fin h → Fin 2` and the induced subset involution
   `dualTraceFinset` ($X \mapsto X^{\mathrm{d}}$), characterizes
   $\mathcal{X}_2^h := \binom{\beta_2^h([2])}{2^{h - 1} - 1}$ via even-cardinality Sperner rigidity
   as the unique maximal antichain on $\beta_2^h([2])$ (`maximalAntichain_two_subtype_eq_iff`,
   `maximalAntichain_two_eq_iff`), and proves that $X^{\mathrm{d}} \in \mathcal{X}_2^h$ with
   $X^{\mathrm{d}} \neq X$ for every $X \in \mathcal{X}_2^h$ when $h \ge 2$
   (`dualTraceFinset_mem_powersetCard`, `dualTraceFinset_ne_self`).
3. **Equivariant trace construction, exact existence criterion, and concrete thresholds**: pairs
   dual orbits in $\mathcal{X}_2^h$ with ordered pairs in $\beta_2^2(\mathbf{k})$ to construct an
   injective $\mathrm{Perm}(\mathrm{Fin}\, 2)$-compatible trace family $T$ whose reconstructed
   relation $\rho_T$ is non-empty and hereditarily $2$-rigid (`exists_dualEquivariant_traceFinset`),
   derives the sharp necessary and sufficient inequality
   $k(k - 1) \le \binom{2^h - 2}{2^{h - 1} - 1}$ (`exists_isHereditarilyRigid_iff`,
   `exists_isHereditarilyRigid_iff_unconditional_nonempty`), and evaluates the sharp maximum domain
   sizes $k = 0, 2, 5, 59, 12455$ for $h = 1, 2, 3, 4, 5$ (`maxTwoRigid_h_one`,
   `maxTwoRigid_h_two`, `maxTwoRigid_h_three`, `maxTwoRigid_h_four`, `maxTwoRigid_h_five`).
4. **Stirling double-exponential asymptotics**: establishes the asymptotic ratio limit
   $\binom{2^h - 2}{2^{h - 1} - 1} \big/ \bigl(4^{2^{h - 1} - 1} / \sqrt{\pi(2^{h - 1} - 1)}\bigr)
   \to 1$ as $h \to \infty$ (`tendsto_twoRigid_bound_div_stirling`) together with its square-root
   threshold form (`twoRigid_stirling_sqrt_eq`, `tendsto_sqrt_twoRigid_bound_div_stirling`).

## Main declarations

- `surjCount_two`, `card_betaEqFinset_two`, `surjCount_two_even`, `surjCount_two_half`,
  `surjCount_two_half_odd`: explicit formulas and parity properties for $s(h, 2)$ and $s(h, 2) / 2$.
- `dualTuple`, `dualTraceFinset`, `maximalAntichain_two_subtype_eq_iff`,
  `maximalAntichain_two_eq_iff`, `dualTraceFinset_mem_powersetCard`, `dualTraceFinset_ne_self`:
  fixed-point-free bit-flip duality and uniqueness of the maximal antichain $\mathcal{X}_2^h$.
- `exists_dualEquivariant_traceFinset`, `nonempty_of_isHereditarilyRigid`,
  `exists_isHereditarilyRigid_iff`, `exists_isHereditarilyRigid_iff_unconditional_nonempty`:
  equivariant trace construction and the exact existence criterion for $h$-ary hereditarily
  $2$-rigid relations on `Fin k`.
- `maxTwoRigid_h_one`, `maxTwoRigid_h_two`, `maxTwoRigid_h_three`, `maxTwoRigid_h_four`,
  `maxTwoRigid_h_five`: exact domain-size thresholds for $h = 1, 2, 3, 4, 5$.
- `tendsto_twoRigid_bound_div_stirling`, `twoRigid_stirling_sqrt_eq`,
  `tendsto_sqrt_twoRigid_bound_div_stirling`: Stirling asymptotic formulas as $h \to \infty$.

## Source correspondence

From `main.tex` (`arXiv:1505.02691v1`, Section 3):
- Section 3, surjection count and parity of $s(h, 2) / 2$ (L467): `surjCount_two`,
  `card_betaEqFinset_two`, `surjCount_two_even`, `surjCount_two_half`, `surjCount_two_half_odd`.
- Section 3, unique maximal antichain $\mathcal{X}_2^h$ and fixed-point-free dual $X^{\mathrm{d}}$
  (L467–468): `dualTuple`, `dualTraceFinset`, `maximalAntichain_two_subtype_eq_iff`,
  `maximalAntichain_two_eq_iff`, `dualTraceFinset_mem_powersetCard`, `dualTraceFinset_ne_self`.
- Section 3, dual-equivariant injection $T\colon \beta_2^2(\mathbf{k}) \to \mathcal{X}_2^h$ and
  hereditary $2$-rigidity of $\rho_T$ (L469–472): `exists_dualEquivariant_traceFinset`.
- Section 3, Theorem 21 characterizing existence of $h$-ary hereditarily $2$-rigid relations on
  $\mathbf{k}$ (L474–477): `nonempty_of_isHereditarilyRigid`, `exists_isHereditarilyRigid_iff`,
  `exists_isHereditarilyRigid_iff_unconditional_nonempty`.
- Section 3, largest domain sizes for $h = 1, 2, 3, 4, 5$ (L479): `maxTwoRigid_h_one`,
  `maxTwoRigid_h_two`, `maxTwoRigid_h_three`, `maxTwoRigid_h_four`, `maxTwoRigid_h_five`.
- Section 3, Stirling asymptotic threshold (L480–482): `tendsto_twoRigid_bound_div_stirling`,
  `twoRigid_stirling_sqrt_eq`, `tendsto_sqrt_twoRigid_bound_div_stirling`.
-/

public section

namespace Papers.arxiv_1505_02691

open Finset

section SurjectionCountsTwo

/-- For every $h \ge 1$, the number of surjective maps `Fin h → Fin 2` equals $2^h - 2$. -/
theorem surjCount_two {h : ℕ} (hh : 1 ≤ h) : surjCount h 2 = 2 ^ h - 2 := by
  have hsum := surjCount_eq_alternating_sum hh 2
  have hicc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hicc, Finset.sum_pair (by decide)] at hsum
  norm_num at hsum
  have hge : 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have hcast : ((2 ^ h - 2 : ℕ) : ℤ) = (2 : ℤ) ^ h - 2 := by
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.ofNat.inj (hsum.trans hcast.symm)

/-- For every $h \ge 1$, `#(betaEqFinset 2 h (Fin 2)) = 2 ^ h - 2`. -/
theorem card_betaEqFinset_two {h : ℕ} (hh : 1 ≤ h) :
    #(betaEqFinset 2 h (Fin 2)) = 2 ^ h - 2 := by
  rw [card_betaEqFinset_fin, surjCount_two hh]

/-- For every $h \in \mathbb{N}$, the surjection count `surjCount h 2` is even. -/
theorem surjCount_two_even (h : ℕ) : Even (surjCount h 2) := by
  rw [surjCount_eq_factorial_mul_stirlingSecond]
  exact ⟨h.stirlingSecond 2, by change 2 * h.stirlingSecond 2 = _; omega⟩

/-- For every $h \ge 2$, half the surjection count `surjCount h 2 / 2` equals $2^{h - 1} - 1$. -/
theorem surjCount_two_half {h : ℕ} (hh : 2 ≤ h) :
    surjCount h 2 / 2 = 2 ^ (h - 1) - 1 := by
  rw [surjCount_two (by omega : 1 ≤ h)]
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
  have hge : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow
  omega

/-- For every $h \ge 2$, `surjCount h 2 / 2` is odd. -/
theorem surjCount_two_half_odd {h : ℕ} (hh : 2 ≤ h) :
    Odd (surjCount h 2 / 2) := by
  rw [surjCount_two_half hh]
  have hpow : 2 ^ (h - 1) = 2 * 2 ^ (h - 2) := by
    conv_lhs => rw [show h - 1 = (h - 2) + 1 by omega, pow_succ']
  have hge : 1 ≤ 2 ^ (h - 2) := Nat.one_le_two_pow
  exact ⟨2 ^ (h - 2) - 1, by omega⟩

end SurjectionCountsTwo

section DualInvolutionAndMaximalAntichain

/-- Coordinatewise bit-flip dual `Equiv.swap 0 1 ∘ i` of a binary `h`-tuple `i : Fin h → Fin 2`,
interchanging `0` and `1`. -/
def dualTuple {h : ℕ} (i : Fin h → Fin 2) : Fin h → Fin 2 := Equiv.swap 0 1 ∘ i

/-- Definitional unfolding of `dualTuple`. -/
theorem dualTuple_def {h : ℕ} (i : Fin h → Fin 2) : dualTuple i = Equiv.swap 0 1 ∘ i := by rfl

@[simp]
theorem dualTuple_apply {h : ℕ} (i : Fin h → Fin 2) (r : Fin h) :
    dualTuple i r = Equiv.swap 0 1 (i r) := by rfl

@[simp]
theorem dualTuple_dualTuple {h : ℕ} (i : Fin h → Fin 2) : dualTuple (dualTuple i) = i := by
  ext r; simp

/-- `dualTuple` is an involution on `Fin h → Fin 2`. -/
theorem dualTuple_involutive {h : ℕ} : Function.Involutive (dualTuple (h := h)) := by
  intro i; exact dualTuple_dualTuple i

/-- `dualTuple` is injective on `Fin h → Fin 2`. -/
theorem dualTuple_injective {h : ℕ} : Function.Injective (dualTuple (h := h)) := by
  exact dualTuple_involutive.injective

/-- For $h \ge 1$, `dualTuple` has no fixed points on `Fin h → Fin 2`. -/
theorem dualTuple_ne_self {h : ℕ} (hh : 1 ≤ h) (i : Fin h → Fin 2) : dualTuple i ≠ i := by
  intro heq
  have hr : Equiv.swap (0 : Fin 2) 1 (i ⟨0, by omega⟩) = i ⟨0, by omega⟩ :=
    congrFun heq ⟨0, by omega⟩
  generalize i ⟨0, by omega⟩ = a at hr
  fin_cases a <;> exact absurd hr (by decide)

@[simp]
theorem tupleCard_dualTuple {h : ℕ} (i : Fin h → Fin 2) :
    tupleCard (dualTuple i) = tupleCard i := by
  rw [dualTuple_def, tupleCard_comp_eq_of_injective (Equiv.injective _)]

/-- `dualTuple` preserves `betaEq 2 h (Fin 2)`. -/
theorem dualTuple_mem_betaEq_iff {h : ℕ} (i : Fin h → Fin 2) :
    dualTuple i ∈ betaEq 2 h (Fin 2) ↔ i ∈ betaEq 2 h (Fin 2) := by
  simp

/-- `dualTuple` preserves `betaEqFinset 2 h (Fin 2)`. -/
theorem dualTuple_mem_betaEqFinset_iff {h : ℕ} (i : Fin h → Fin 2) :
    dualTuple i ∈ betaEqFinset 2 h (Fin 2) ↔ i ∈ betaEqFinset 2 h (Fin 2) := by
  simp

/-- Elementwise dual $X^{\mathrm{d}} := \{i^{\mathrm{d}} \mid i \in X\}$ of a finite set of binary
`h`-tuples `X : Finset (Fin h → Fin 2)`. -/
def dualTraceFinset {h : ℕ} (X : Finset (Fin h → Fin 2)) : Finset (Fin h → Fin 2) :=
  X.image dualTuple

/-- Definitional unfolding of `dualTraceFinset`. -/
theorem dualTraceFinset_def {h : ℕ} (X : Finset (Fin h → Fin 2)) :
    dualTraceFinset X = X.image dualTuple := by rfl

@[simp]
theorem mem_dualTraceFinset_iff {h : ℕ} {X : Finset (Fin h → Fin 2)} {i : Fin h → Fin 2} :
    i ∈ dualTraceFinset X ↔ dualTuple i ∈ X := by
  rw [dualTraceFinset_def, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ by rwa [← hji, dualTuple_dualTuple],
    fun hi ↦ ⟨dualTuple i, hi, dualTuple_dualTuple i⟩⟩

@[simp]
theorem dualTraceFinset_dualTraceFinset {h : ℕ} (X : Finset (Fin h → Fin 2)) :
    dualTraceFinset (dualTraceFinset X) = X := by ext i; simp

/-- `dualTraceFinset` is an involution on `Finset (Fin h → Fin 2)`. -/
theorem dualTraceFinset_involutive {h : ℕ} : Function.Involutive (dualTraceFinset (h := h)) := by
  intro X; exact dualTraceFinset_dualTraceFinset X

/-- `dualTraceFinset` is injective on `Finset (Fin h → Fin 2)`. -/
theorem dualTraceFinset_injective {h : ℕ} : Function.Injective (dualTraceFinset (h := h)) := by
  exact dualTraceFinset_involutive.injective

@[simp]
theorem card_dualTraceFinset {h : ℕ} (X : Finset (Fin h → Fin 2)) :
    #(dualTraceFinset X) = #X := by exact Finset.card_image_of_injective X dualTuple_injective

@[simp]
theorem dualTraceFinset_subset_betaEqFinset_iff {h : ℕ} (X : Finset (Fin h → Fin 2)) :
    dualTraceFinset X ⊆ betaEqFinset 2 h (Fin 2) ↔ X ⊆ betaEqFinset 2 h (Fin 2) := by
  refine ⟨fun hsub i hi ↦ (dualTuple_mem_betaEqFinset_iff i).mp (hsub (by simp [hi])),
    fun hsub i hi ↦ (dualTuple_mem_betaEqFinset_iff i).mp
      (hsub (mem_dualTraceFinset_iff.mp hi))⟩

/-- `dualTraceFinset` preserves every uniform slice `powersetCard r (betaEqFinset 2 h (Fin 2))`. -/
theorem dualTraceFinset_mem_powersetCard {h r : ℕ} {X : Finset (Fin h → Fin 2)}
    (hX : X ∈ powersetCard r (betaEqFinset 2 h (Fin 2))) :
    dualTraceFinset X ∈ powersetCard r (betaEqFinset 2 h (Fin 2)) := by
  rw [Finset.mem_powersetCard] at hX ⊢
  exact ⟨(dualTraceFinset_subset_betaEqFinset_iff X).mpr hX.1,
    (card_dualTraceFinset X).trans hX.2⟩

/-- Unique maximal antichain on the subtype `{i : Fin h → Fin 2 // i ∈ betaEqFinset 2 h (Fin 2)}`
for $h \ge 2$: an antichain has size $\binom{2^h - 2}{2^{h - 1} - 1}$ if and only if it equals the
middle uniform layer `powersetCard (2 ^ (h - 1) - 1) univ`. -/
theorem maximalAntichain_two_subtype_eq_iff {h : ℕ} (hh : 2 ≤ h)
    {𝒜 : Finset (Finset {i : Fin h → Fin 2 // i ∈ betaEqFinset 2 h (Fin 2)})}
    (h𝒜 : IsAntichain (· ⊆ ·)
      (𝒜 : Set (Finset {i : Fin h → Fin 2 // i ∈ betaEqFinset 2 h (Fin 2)}))) :
    #𝒜 = (2 ^ h - 2).choose (2 ^ (h - 1) - 1) ↔
      𝒜 = powersetCard (2 ^ (h - 1) - 1) Finset.univ := by
  let S := {i : Fin h → Fin 2 // i ∈ betaEqFinset 2 h (Fin 2)}
  have hcard_S : Fintype.card S = surjCount h 2 := by
    rw [Fintype.card_coe, card_betaEqFinset_fin]
  have hsperner := IsAntichain.sperner_eq_iff_of_even h𝒜 (hcard_S ▸ surjCount_two_even h)
  rwa [hcard_S, surjCount_two_half hh, surjCount_two (by omega : 1 ≤ h)] at hsperner

/-- Unique maximal antichain $\mathcal{X}_2^h = \binom{\beta_2^h([2])}{2^{h - 1} - 1}$ on
`betaEqFinset 2 h (Fin 2)` for $h \ge 2$: an antichain `𝒜` of subsets of
`betaEqFinset 2 h (Fin 2)` has cardinality $\binom{2^h - 2}{2^{h - 1} - 1}$ if and only if
`𝒜 = powersetCard (2 ^ (h - 1) - 1) (betaEqFinset 2 h (Fin 2))`. -/
theorem maximalAntichain_two_eq_iff {h : ℕ} (hh : 2 ≤ h)
    {𝒜 : Finset (Finset (Fin h → Fin 2))}
    (hsub_B : ∀ X ∈ 𝒜, X ⊆ betaEqFinset 2 h (Fin 2))
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin h → Fin 2)))) :
    #𝒜 = (2 ^ h - 2).choose (2 ^ (h - 1) - 1) ↔
      𝒜 = powersetCard (2 ^ (h - 1) - 1) (betaEqFinset 2 h (Fin 2)) := by
  let B := betaEqFinset 2 h (Fin 2)
  let S := {i : Fin h → Fin 2 // i ∈ B}
  let toSub : Finset (Fin h → Fin 2) → Finset S := fun X ↦ X.subtype (· ∈ B)
  have htoSub_sub : ∀ {X Y : Finset (Fin h → Fin 2)}, X ⊆ B →
      (toSub X ⊆ toSub Y ↔ X ⊆ Y) := fun hXB ↦
    ⟨fun h i hi ↦ Finset.mem_subtype.mp
        (h (Finset.mem_subtype.mpr hi : (⟨i, hXB hi⟩ : S) ∈ toSub _)),
      fun h _ hs ↦ Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hs))⟩
  have htoSub_eq : ∀ {X Y : Finset (Fin h → Fin 2)}, X ⊆ B → Y ⊆ B →
      toSub X = toSub Y → X = Y := fun hXB hYB heq ↦
    Finset.Subset.antisymm ((htoSub_sub hXB).mp heq.subset) ((htoSub_sub hYB).mp heq.superset)
  have htoSub_inj : Set.InjOn toSub (𝒜 : Set (Finset (Fin h → Fin 2))) :=
    fun X hX Y hY ↦ htoSub_eq (hsub_B X hX) (hsub_B Y hY)
  have hanti_sub : IsAntichain (· ⊆ ·) ((𝒜.image toSub : Finset _) : Set (Finset S)) := by
    intro U hU V hV hne hUV
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    exact h𝒜 hX hY (fun hXY ↦ hne (congrArg toSub hXY)) ((htoSub_sub (hsub_B X hX)).mp hUV)
  have hpow_image : (powersetCard (2 ^ (h - 1) - 1) B).image toSub =
      powersetCard (2 ^ (h - 1) - 1) (Finset.univ : Finset S) := by
    ext U
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨fun ⟨X, ⟨hXB, hXcard⟩, hXU⟩ ↦ ?_, fun hUcard ↦ ?_⟩
    · rw [← hXU]
      have hmap : (toSub X).map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
        ext i
        simp only [toSub, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
        exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, hXB hi⟩⟩
      simpa using (Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩).symm.trans
        (congrArg Finset.card hmap |>.trans hXcard)
    · refine ⟨U.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hi
        exact s.2
      · rw [Finset.card_map, hUcard]
      · ext s
        rw [Finset.mem_subtype, Finset.mem_map]
        exact ⟨fun ⟨t, ht, hts⟩ ↦ Subtype.ext hts ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩
  rw [← Finset.card_image_of_injOn htoSub_inj, maximalAntichain_two_subtype_eq_iff hh hanti_sub]
  refine ⟨fun himg ↦ ?_, fun h ↦ h ▸ hpow_image⟩
  rw [← hpow_image] at himg
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨Y, hY, hYX⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem toSub hX)
    exact htoSub_eq (hsub_B X hX) (Finset.mem_powersetCard.mp hY).1 hYX.symm ▸ hY
  · obtain ⟨Y, hY, hYX⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem toSub hX)
    exact htoSub_eq (hsub_B Y hY) (Finset.mem_powersetCard.mp hX).1 hYX ▸ hY

private theorem two_mul_card_filter_lt_of_involutive {α β : Type*} [LinearOrder β]
    (S : Finset α) {σ : α → α} (hσ : Function.Involutive σ) (hS : ∀ x ∈ S, σ x ∈ S)
    (key : α → β) (hkey : ∀ x ∈ S, key x ≠ key (σ x)) :
    2 * #(S.filter fun x ↦ key x < key (σ x)) = #S := by
  classical
  let Spos := S.filter fun x ↦ key x < key (σ x)
  let Sneg := S.filter fun x ↦ ¬ key x < key (σ x)
  have hpart : #Spos + #Sneg = #S := Finset.card_filter_add_card_filter_not _
  have hneg_eq : Sneg = Spos.image σ := by
    ext y; simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_image, not_lt]
    refine ⟨fun ⟨hy, hle⟩ ↦ ⟨σ y, ⟨hS y hy, ?_⟩, hσ y⟩, fun ⟨x, ⟨hx, hlt⟩, hxy⟩ ↦ ?_⟩
    · rw [hσ y]; exact lt_of_le_of_ne hle (hkey y hy).symm
    · rw [← hxy, hσ x]; exact ⟨hS x hx, hlt.le⟩
  have hcard_neg : #Sneg = #Spos := by
    rw [hneg_eq, Finset.card_image_of_injective _ hσ.injective]
  change 2 * #Spos = #S; omega

/-- For $h \ge 2$ and every $X \in \mathcal{X}_2^h = \binom{\beta_2^h([2])}{2^{h - 1} - 1}$, the
dual set $X^{\mathrm{d}}$ is distinct from $X$. -/
theorem dualTraceFinset_ne_self {h : ℕ} (hh : 2 ≤ h) {X : Finset (Fin h → Fin 2)}
    (hX : X ∈ powersetCard (2 ^ (h - 1) - 1) (betaEqFinset 2 h (Fin 2))) :
    dualTraceFinset X ≠ X := by
  intro heq
  let r₀ : Fin h := ⟨0, by omega⟩
  have h2mul := two_mul_card_filter_lt_of_involutive X dualTuple_involutive
    (fun i hi ↦ mem_dualTraceFinset_iff.mp (heq.symm ▸ hi)) (fun i ↦ i r₀) fun i _ h0 ↦ by
      rw [dualTuple_apply] at h0
      generalize i r₀ = a at h0
      fin_cases a <;> exact absurd h0 (by decide)
  have heven : Even #X := ⟨#(X.filter fun i ↦ i r₀ < dualTuple i r₀), by omega⟩
  have hXcard : #X = surjCount h 2 / 2 := by
    rw [(Finset.mem_powersetCard.mp hX).2, surjCount_two_half hh]
  exact (Nat.not_even_iff_odd.mpr (hXcard ▸ surjCount_two_half_odd hh)) heven

end DualInvolutionAndMaximalAntichain

section TwoRigidExistenceAndThresholds

private theorem mem_betaEq_two_iff_ne {α : Type*} (x : Fin 2 → α) :
    x ∈ betaEq 2 2 α ↔ x 0 ≠ x 1 := by
  rw [mem_betaEq_self_iff_injective]
  refine ⟨fun hinj h01 ↦ absurd (hinj h01) (by decide), fun hne a b hab ↦ ?_⟩
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim (hne hab)
  · exact False.elim (hne hab.symm)
  · rfl

private theorem perm_fin_two_eq_one_or_swap (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  generalize h0 : π 0 = a0; generalize h1 : π 1 = a1
  fin_cases a0 <;> fin_cases a1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · left; refine Equiv.ext fun a ↦ ?_
    fin_cases a
    · exact h0
    · exact h1
  · right; refine Equiv.ext fun a ↦ ?_
    fin_cases a
    · exact h0
    · exact h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

/-- When $k \ge 2$, $h \ge 2$, and $k(k - 1) \le \binom{2^h - 2}{2^{h - 1} - 1}$, there exists an
injective map $T\colon \beta_2^2(\mathrm{Fin}\, k) \to \mathcal{X}_2^h$ satisfying
$T(x \circ \mathrm{swap}(0, 1)) = T(x)^{\mathrm{d}}$ such that the reconstructed relation $\rho_T$
is non-empty and hereditarily $2$-rigid. -/
theorem exists_dualEquivariant_traceFinset {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h)
    (hbound : k * (k - 1) ≤ (2 ^ h - 2).choose (2 ^ (h - 1) - 1)) :
    ∃ T : (Fin 2 → Fin k) → Finset (Fin h → Fin 2),
      Set.InjOn T (betaEq 2 2 (Fin k)) ∧
        (∀ x ∈ betaEq 2 2 (Fin k),
          T x ∈ powersetCard (2 ^ (h - 1) - 1) (betaEqFinset 2 h (Fin 2))) ∧
        (∀ x ∈ betaEq 2 2 (Fin k),
          T (x ∘ Equiv.swap 0 1) = dualTraceFinset (T x)) ∧
        (rhoFromT (fun x ↦ (T x : Set (Fin h → Fin 2)))).Nonempty ∧
        IsHereditarilyRigid (rhoFromT (fun x ↦ (T x : Set (Fin h → Fin 2)))) := by
  classical
  let B := betaEqFinset 2 h (Fin 2)
  let r := 2 ^ (h - 1) - 1
  let 𝒳 : Finset (Finset (Fin h → Fin 2)) := powersetCard r B
  let enc := Fintype.equivFin (Finset (Fin h → Fin 2))
  let 𝒳pos := 𝒳.filter fun X ↦ enc X < enc (dualTraceFinset X)
  have h𝒳_half : 2 * #𝒳pos = (2 ^ h - 2).choose (2 ^ (h - 1) - 1) := by
    rw [two_mul_card_filter_lt_of_involutive 𝒳 dualTraceFinset_involutive
      (fun _ hX ↦ dualTraceFinset_mem_powersetCard hX) enc
      (fun _ hX heq ↦ dualTraceFinset_ne_self hh hX (enc.injective heq).symm),
      Finset.card_powersetCard, card_betaEqFinset_two (by omega : 1 ≤ h)]
  let swapDom : (Fin 2 → Fin k) → (Fin 2 → Fin k) := fun x ↦ x ∘ Equiv.swap 0 1
  have hswapDom_inv : Function.Involutive swapDom := fun x ↦ by ext a; simp [swapDom]
  let P := betaEqFinset 2 2 (Fin k)
  let Ppos := P.filter fun x ↦ x 0 < (swapDom x) 0
  have hP_half : 2 * #Ppos = k * (k - 1) := by
    rw [two_mul_card_filter_lt_of_involutive P hswapDom_inv
      (fun x hx ↦ (mem_betaEqFinset _).mpr ((mem_betaEq_two_iff_ne _).mpr
        (by simp [swapDom, ((mem_betaEq_two_iff_ne x).mp ((mem_betaEqFinset x).mp hx)).symm])))
      (fun x ↦ x 0)
      (fun x hx ↦ by
        simpa [swapDom] using (mem_betaEq_two_iff_ne x).mp ((mem_betaEqFinset x).mp hx)),
      card_betaEqFinset_self, Fintype.card_fin, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.mul_comm]
  have hcard_le : #Ppos ≤ #𝒳pos := by omega
  let φ : {x // x ∈ Ppos} → {X // X ∈ 𝒳pos} := fun x ↦
    𝒳pos.equivFin.symm (Fin.castLE hcard_le (Ppos.equivFin x))
  have hφ_inj : Function.Injective φ :=
    𝒳pos.equivFin.symm.injective.comp
      ((Fin.castLE_injective hcard_le).comp Ppos.equivFin.injective)
  let T : (Fin 2 → Fin k) → Finset (Fin h → Fin 2) := fun x ↦
    if hx : x ∈ Ppos then (φ ⟨x, hx⟩).1
    else if hx' : swapDom x ∈ Ppos then dualTraceFinset (φ ⟨swapDom x, hx'⟩).1
    else ∅
  have hmem_or : ∀ {x : Fin 2 → Fin k}, x ∈ betaEq 2 2 (Fin k) →
      (x ∈ Ppos ∧ swapDom x ∉ Ppos) ∨ (x ∉ Ppos ∧ swapDom x ∈ Ppos) := by
    intro x hx
    have hne : x 0 ≠ x 1 := (mem_betaEq_two_iff_ne x).mp hx
    have hxP : x ∈ P := (mem_betaEqFinset x).mpr hx
    have hswapP : swapDom x ∈ P := (mem_betaEqFinset _).mpr
      ((mem_betaEq_two_iff_ne _).mpr (by simp [swapDom, hne.symm]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      refine ⟨Finset.mem_filter.mpr ⟨hxP, by simpa [swapDom] using hlt⟩, fun hmem ↦ ?_⟩
      have hlt' := (Finset.mem_filter.mp hmem).2
      simp only [swapDom, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hlt'
      exact lt_asymm hlt hlt'
    · right
      refine ⟨fun hmem ↦ lt_asymm hgt (by simpa [swapDom] using (Finset.mem_filter.mp hmem).2),
        Finset.mem_filter.mpr ⟨hswapP, by simpa [swapDom] using hgt⟩⟩
  have hT_mem : ∀ x ∈ betaEq 2 2 (Fin k), T x ∈ 𝒳 := by
    intro x hx
    rcases hmem_or hx with ⟨hxpos, _⟩ | ⟨hxnpos, hxswap⟩
    · simp only [T, hxpos, ↓reduceDIte]
      exact (Finset.mem_filter.mp (φ ⟨x, hxpos⟩).2).1
    · simp only [T, hxnpos, hxswap, ↓reduceDIte]
      exact dualTraceFinset_mem_powersetCard (Finset.mem_filter.mp (φ ⟨swapDom x, hxswap⟩).2).1
  have hT_swap : ∀ x ∈ betaEq 2 2 (Fin k), T (swapDom x) = dualTraceFinset (T x) := by
    intro x hx
    rcases hmem_or hx with ⟨hxpos, hswap_npos⟩ | ⟨hxnpos, hxswap⟩
    · have hss_pos : swapDom (swapDom x) ∈ Ppos := (hswapDom_inv x).symm ▸ hxpos
      have hsub_eq : (⟨swapDom (swapDom x), hss_pos⟩ : {z // z ∈ Ppos}) = ⟨x, hxpos⟩ :=
        Subtype.ext (hswapDom_inv x)
      have h1 : T (swapDom x) = dualTraceFinset (φ ⟨swapDom (swapDom x), hss_pos⟩).1 := by
        simp [T, hswap_npos, hss_pos]
      have h2 : T x = (φ ⟨x, hxpos⟩).1 := by simp [T, hxpos]
      rw [h1, hsub_eq, h2]
    · have h1 : T (swapDom x) = (φ ⟨swapDom x, hxswap⟩).1 := by simp [T, hxswap]
      have h2 : T x = dualTraceFinset (φ ⟨swapDom x, hxswap⟩).1 := by simp [T, hxnpos, hxswap]
      rw [h1, h2, dualTraceFinset_dualTraceFinset]
  have hT_inj : Set.InjOn T (betaEq 2 2 (Fin k)) := by
    intro x hx y hy heq
    have hdisj : ∀ {A B : Finset (Fin h → Fin 2)},
        A ∈ 𝒳pos → B ∈ 𝒳pos → A ≠ dualTraceFinset B := by
      intro A B hA hB hAB
      have hltA : enc A < enc (dualTraceFinset A) := (Finset.mem_filter.mp hA).2
      have hltB : enc B < enc (dualTraceFinset B) := (Finset.mem_filter.mp hB).2
      rw [hAB, dualTraceFinset_dualTraceFinset] at hltA
      exact lt_asymm hltA hltB
    rcases hmem_or hx with ⟨hxpos, _⟩ | ⟨hxnpos, hxswap⟩ <;>
      rcases hmem_or hy with ⟨hypos, _⟩ | ⟨hynpos, hyswap⟩
    · simp only [T, hxpos, hypos, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hφ_inj (Subtype.ext heq))
    · simp only [T, hxpos, hynpos, hyswap, ↓reduceDIte] at heq
      exact False.elim (hdisj (φ ⟨x, hxpos⟩).2 (φ ⟨swapDom y, hyswap⟩).2 heq)
    · simp only [T, hxnpos, hxswap, hypos, ↓reduceDIte] at heq
      exact False.elim (hdisj (φ ⟨y, hypos⟩).2 (φ ⟨swapDom x, hxswap⟩).2 heq.symm)
    · simp only [T, hxnpos, hxswap, hynpos, hyswap, ↓reduceDIte] at heq
      have hsw_eq : swapDom x = swapDom y :=
        congrArg Subtype.val (hφ_inj (Subtype.ext (dualTraceFinset_injective heq)))
      rw [← hswapDom_inv x, hsw_eq, hswapDom_inv y]
  let TSet : (Fin 2 → Fin k) → Set (Fin h → Fin 2) := fun x ↦ (T x : Set (Fin h → Fin 2))
  have hTSet_sub : ∀ x ∈ betaEq 2 2 (Fin k), TSet x ⊆ betaEq 2 h (Fin 2) := fun x hx i hi ↦
    (mem_betaEqFinset i).mp ((Finset.mem_powersetCard.mp (hT_mem x hx)).1 hi)
  have hTSet_perm : ∀ x ∈ betaEq 2 2 (Fin k), ∀ π : Equiv.Perm (Fin 2), ∀ i : Fin h → Fin 2,
      i ∈ TSet (x ∘ π) ↔ (π ∘ i) ∈ TSet x := by
    intro x hx π i
    rcases perm_fin_two_eq_one_or_swap π with rfl | rfl
    · rfl
    · change i ∈ T (swapDom x) ↔ (Equiv.swap 0 1 ∘ i) ∈ T x
      rw [hT_swap x hx, mem_dualTraceFinset_iff, dualTuple_def]
  have hTSet_anti : ∀ x ∈ betaEq 2 2 (Fin k), ∀ y ∈ betaEq 2 2 (Fin k),
      TSet x ⊆ TSet y → x = y := fun x hx y hy hsub ↦
    hT_inj hx hy (Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hsub)
      (by rw [(Finset.mem_powersetCard.mp (hT_mem x hx)).2,
            (Finset.mem_powersetCard.mp (hT_mem y hy)).2]))
  have hrig : IsHereditarilyRigid (rhoFromT TSet) :=
    (isHereditarilyRigid_def _).mpr
      (isHereditarilyLRigid_rhoFromT (by decide : 1 ≤ 2) TSet hTSet_sub hTSet_perm hTSet_anti)
  have hne_rho : (rhoFromT TSet).Nonempty := by
    let c₀ : Fin h → Fin k := fun _ ↦ ⟨0, by omega⟩
    refine ⟨c₀, (mem_rhoFromT_iff TSet c₀).mpr (Or.inl ((mem_betaLT_iff c₀).mpr ?_))⟩
    have hsub_img : tupleImage c₀ ⊆ ({⟨0, by omega⟩} : Finset (Fin k)) := fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (mem_tupleImage c₀ a).mp ha
      exact Finset.mem_singleton_self _
    have hle1 : #(tupleImage c₀) ≤ 1 := (Finset.card_le_card hsub_img).trans (by simp)
    rw [tupleCard_def]; omega
  exact ⟨T, hT_inj, hT_mem, hT_swap, hne_rho, hrig⟩

/-- Every hereditarily $2$-rigid relation on `Fin k` ($k \ge 2$) is automatically non-empty. -/
theorem nonempty_of_isHereditarilyRigid {k h : ℕ} (hk : 2 ≤ k) {ρ : Set (Fin h → Fin k)}
    (hrig : IsHereditarilyRigid ρ) :
    ρ.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := fun heq ↦ by have := congrArg Fin.val heq; simp [a, b] at this
  let f : Fin k →. Fin k := PFun.lift (Equiv.swap a b)
  have hf_pol : f ∈ Set.unaryPPol ρ :=
    unaryPPol_of_no_witness fun _ hx _ ↦ by simp [hempty] at hx
  have hrig_eq := (isHereditarilyLRigid_def 2 ρ).mp ((isHereditarilyRigid_def ρ).mp hrig)
  rcases (mem_omegaLT_iff 2 f).mp (hrig_eq.subset hf_pol) with hid | hlt
  · have hmem : b ∈ f a := Part.mem_some_iff.mpr (Equiv.swap_apply_left a b)
    have hid' := (PFun.isSubfunction_def f (PFun.id (Fin k))).mp hid a b hmem
    simp only [PFun.id_apply, Part.mem_some_iff] at hid'
    exact hab hid'.symm
  · have hsub_ran : ({a, b} : Finset (Fin k)) ⊆ ranFinset f := fun z hz ↦ by
      rw [mem_ranFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨b, Part.mem_some_iff.mpr (Equiv.swap_apply_right a b)⟩
      · rw [Finset.mem_singleton.mp hz']
        exact ⟨a, Part.mem_some_iff.mpr (Equiv.swap_apply_left a b)⟩
    have hge2 : 2 ≤ #(ranFinset f) := Finset.card_pair hab ▸ Finset.card_le_card hsub_ran
    omega

/-- Exact existence criterion for non-empty $h$-ary hereditarily $2$-rigid relations on `Fin k`
($k \ge 2$, $h \ge 1$): such a relation exists if and only if
$k(k - 1) \le \binom{2^h - 2}{2^{h - 1} - 1}$. -/
theorem exists_isHereditarilyRigid_iff {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) :
    (∃ ρ : Set (Fin h → Fin k), ρ.Nonempty ∧ IsHereditarilyRigid ρ) ↔
      k * (k - 1) ≤ (2 ^ h - 2).choose (2 ^ (h - 1) - 1) := by
  refine ⟨fun ⟨ρ, _, hrig⟩ ↦ ?_, fun hbound ↦ ?_⟩
  · have hrig2 : IsHereditarilyLRigid 2 ρ := (isHereditarilyRigid_def ρ).mp hrig
    have hh2 : 2 ≤ h := le_arity_of_isHereditarilyLRigid hk (by decide : 1 ≤ 2) hk hrig2
    have hdesc := descFactorial_le_centralBinom_surjCount hrig2
    rwa [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm,
      surjCount_two_half hh2, surjCount_two hh] at hdesc
  · rcases eq_or_lt_of_le hh with rfl | hh2
    · norm_num at hbound
      have hk_mul : 2 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega : 1 ≤ k - 1)
      omega
    · obtain ⟨T, _, _, _, hne, hrig⟩ := exists_dualEquivariant_traceFinset hk hh2 hbound
      exact ⟨_, hne, hrig⟩

/-- Unconditional-nonemptiness form of `exists_isHereditarilyRigid_iff` for $k \ge 2$ and
$h \ge 1$: an $h$-ary hereditarily $2$-rigid relation on `Fin k` exists if and only if
$k(k - 1) \le \binom{2^h - 2}{2^{h - 1} - 1}$. -/
theorem exists_isHereditarilyRigid_iff_unconditional_nonempty {k h : ℕ} (hk : 2 ≤ k)
    (hh : 1 ≤ h) :
    (∃ ρ : Set (Fin h → Fin k), IsHereditarilyRigid ρ) ↔
      k * (k - 1) ≤ (2 ^ h - 2).choose (2 ^ (h - 1) - 1) := by
  rw [← exists_isHereditarilyRigid_iff hk hh]
  exact ⟨fun ⟨ρ, hrig⟩ ↦ ⟨ρ, nonempty_of_isHereditarilyRigid hk hrig, hrig⟩,
    fun ⟨ρ, _, hrig⟩ ↦ ⟨ρ, hrig⟩⟩

private theorem mul_pred_le_iff {k K C : ℕ} (hlo : K * (K - 1) ≤ C) (hhi : C < (K + 1) * K) :
    k * (k - 1) ≤ C ↔ k ≤ K := by
  refine ⟨fun hle ↦ ?_, fun hkK ↦ (Nat.mul_le_mul hkK (Nat.sub_le_sub_right hkK 1)).trans hlo⟩
  by_contra hgt
  have hmul : (K + 1) * K ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- At arity $h = 1$, there exists no hereditarily $2$-rigid relation on `Fin k` for any
$k \ge 2$. -/
theorem maxTwoRigid_h_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ ρ : Set (Fin 1 → Fin k), IsHereditarilyRigid ρ := by
  rw [exists_isHereditarilyRigid_iff_unconditional_nonempty hk le_rfl]; norm_num
  have hk_mul : 2 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega : 1 ≤ k - 1)
  omega

/-- At arity $h = 2$ with $k \ge 2$, a non-empty hereditarily $2$-rigid relation on `Fin k` exists
if and only if $k = 2$. -/
theorem maxTwoRigid_h_two {k : ℕ} (hk : 2 ≤ k) :
    (∃ ρ : Set (Fin 2 → Fin k), ρ.Nonempty ∧ IsHereditarilyRigid ρ) ↔ k = 2 := by
  rw [exists_isHereditarilyRigid_iff hk (by decide : 1 ≤ 2)]
  have hch : (2 ^ 2 - 2).choose (2 ^ (2 - 1) - 1) = 2 := by decide
  rw [hch, mul_pred_le_iff (K := 2) (by decide) (by decide)]; omega

/-- At arity $h = 3$ with $k \ge 2$, a non-empty hereditarily $2$-rigid relation on `Fin k` exists
if and only if $k \le 5$. -/
theorem maxTwoRigid_h_three {k : ℕ} (hk : 2 ≤ k) :
    (∃ ρ : Set (Fin 3 → Fin k), ρ.Nonempty ∧ IsHereditarilyRigid ρ) ↔ k ≤ 5 := by
  rw [exists_isHereditarilyRigid_iff hk (by decide : 1 ≤ 3)]
  have hch : (2 ^ 3 - 2).choose (2 ^ (3 - 1) - 1) = 20 := by decide
  rw [hch]; exact mul_pred_le_iff (K := 5) (by decide) (by decide)

/-- At arity $h = 4$ with $k \ge 2$, a non-empty hereditarily $2$-rigid relation on `Fin k` exists
if and only if $k \le 59$. -/
theorem maxTwoRigid_h_four {k : ℕ} (hk : 2 ≤ k) :
    (∃ ρ : Set (Fin 4 → Fin k), ρ.Nonempty ∧ IsHereditarilyRigid ρ) ↔ k ≤ 59 := by
  rw [exists_isHereditarilyRigid_iff hk (by decide : 1 ≤ 4)]
  have hch : (2 ^ 4 - 2).choose (2 ^ (4 - 1) - 1) = 3432 := by
    change (14 : ℕ).choose 7 = 3432
    have hd := Nat.descFactorial_eq_factorial_mul_choose 14 7
    iterate 7 rw [Nat.descFactorial_succ] at hd
    iterate 7 rw [Nat.factorial_succ] at hd
    rw [Nat.descFactorial_zero, Nat.factorial_zero] at hd
    norm_num at hd; omega
  rw [hch]; exact mul_pred_le_iff (K := 59) (by norm_num) (by norm_num)

/-- At arity $h = 5$ with $k \ge 2$, a non-empty hereditarily $2$-rigid relation on `Fin k` exists
if and only if $k \le 12455$. -/
theorem maxTwoRigid_h_five {k : ℕ} (hk : 2 ≤ k) :
    (∃ ρ : Set (Fin 5 → Fin k), ρ.Nonempty ∧ IsHereditarilyRigid ρ) ↔ k ≤ 12455 := by
  rw [exists_isHereditarilyRigid_iff hk (by decide : 1 ≤ 5)]
  have hch : (2 ^ 5 - 2).choose (2 ^ (5 - 1) - 1) = 155117520 := by
    change (30 : ℕ).choose 15 = 155117520
    have hd := Nat.descFactorial_eq_factorial_mul_choose 30 15
    iterate 15 rw [Nat.descFactorial_succ] at hd
    iterate 15 rw [Nat.factorial_succ] at hd
    rw [Nat.descFactorial_zero, Nat.factorial_zero] at hd
    norm_num at hd; omega
  rw [hch]; exact mul_pred_le_iff (K := 12455) (by norm_num) (by norm_num)

end TwoRigidExistenceAndThresholds

section StirlingAsymptoticsTwo

private theorem tendsto_centralBinom_div_stirling :
    Filter.Tendsto
      (fun m : ℕ ↦ (((2 * m).choose m : ℕ) : ℝ) /
        ((4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ))))
      Filter.atTop (nhds 1) := by
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2m : Filter.Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m))
      Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_id.const_mul_atTop' two_pos)
  have hm_sq : Filter.Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq m ^ 2)
      Filter.atTop (nhds (Real.sqrt Real.pi ^ 2)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2 * Real.sqrt Real.pi)
      Filter.atTop (nhds 1) := by
    have hval : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi = 1 := by
      have hne : Real.sqrt Real.pi ≠ 0 := hsqrt_pi_pos.ne'
      field_simp [hne]
    rw [← hval]
    exact (h2m.div hm_sq (pow_ne_zero 2 hsqrt_pi_pos.ne')).mul_const (Real.sqrt Real.pi)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hch_nat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have hsub : 2 * m - m = m := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rwa [hsub] at h
  have hch_real : ((2 * m).factorial : ℝ) =
      (((2 * m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hch_nat; push_cast at hcast; linarith
  have hsqrt_4m : Real.sqrt (2 * (↑(2 * m) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    have heq : (2 : ℝ) * (↑(2 * m) : ℝ) = (2 : ℝ) ^ 2 * (m : ℝ) := by push_cast; ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hpow_2m : ((↑(2 * m) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    have heq : (↑(2 * m) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) := by push_cast; ring
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    rw [heq, mul_pow, h4, pow_mul']
  have hstirl_2m : Stirling.stirlingSeq (2 * m) =
      (((2 * m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2 /
        (2 * Real.sqrt (m : ℝ) * ((4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2)) := by
    rw [Stirling.stirlingSeq, hch_real, hsqrt_4m, hpow_2m]
  have hstirl_sq : Stirling.stirlingSeq m ^ 2 =
      (m.factorial : ℝ) ^ 2 / (2 * (m : ℝ) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) := by
    rw [Stirling.stirlingSeq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hsqrt_pim : Real.sqrt (Real.pi * (m : ℝ)) = Real.sqrt Real.pi * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul Real.pi_pos.le (m : ℝ)
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  rw [hstirl_2m, hstirl_sq, hsqrt_pim]
  set E : ℝ := (((m : ℝ) / Real.exp 1) ^ m) ^ 2
  have hE_ne : E ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := hsqrt_m_pos.ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := hsqrt_pi_pos.ne'
  field_simp [h4_ne, hE_ne, hsm_ne, hpi_ne, hfac_ne, hm_pos.ne']
  rw [hsq_m]

/-- Stirling asymptotic for the central binomial bound in the $\ell = 2$ existence criterion: as
$h \to \infty$,
$\binom{2^h - 2}{2^{h - 1} - 1} \big/ \bigl(4^{2^{h - 1} - 1} / \sqrt{\pi (2^{h - 1} - 1)}\bigr)
\to 1$. -/
theorem tendsto_twoRigid_bound_div_stirling :
    Filter.Tendsto
      (fun h : ℕ ↦
        (((2 ^ h - 2).choose (2 ^ (h - 1) - 1) : ℕ) : ℝ) /
          ((4 : ℝ) ^ (2 ^ (h - 1) - 1) / Real.sqrt (Real.pi * (2 ^ (h - 1) - 1 : ℕ))))
      Filter.atTop (nhds 1) := by
  have hu_atTop : Filter.Tendsto (fun h : ℕ ↦ 2 ^ (h - 1) - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun h hh ↦ ?_⟩
    have hlt : h - 1 < 2 ^ (h - 1) := Nat.lt_two_pow_self
    omega
  refine (tendsto_centralBinom_div_stirling.comp hu_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with h hh
  have h2h : 2 ^ h - 2 = 2 * (2 ^ (h - 1) - 1) := by
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    have hge : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow
    omega
  simp only [Function.comp_apply, h2h]

/-- Algebraic identity for the Stirling threshold of the maximum domain size $k$ at $\ell = 2$:
$\sqrt{4^{2^{h - 1} - 1} / \sqrt{\pi(2^{h - 1} - 1)}}
= 2^{2^{h - 1} - 1} / \sqrt{\sqrt{\pi(2^{h - 1} - 1)}}$. -/
theorem twoRigid_stirling_sqrt_eq (h : ℕ) :
    Real.sqrt ((4 : ℝ) ^ (2 ^ (h - 1) - 1) / Real.sqrt (Real.pi * (2 ^ (h - 1) - 1 : ℕ))) =
      (2 : ℝ) ^ (2 ^ (h - 1) - 1) / Real.sqrt (Real.sqrt (Real.pi * (2 ^ (h - 1) - 1 : ℕ))) := by
  have h4 : (4 : ℝ) ^ (2 ^ (h - 1) - 1) = ((2 : ℝ) ^ (2 ^ (h - 1) - 1)) ^ 2 := by
    rw [← pow_mul', pow_mul]
    norm_num
  rw [Real.sqrt_div (by positivity), h4, Real.sqrt_sq (by positivity)]

/-- Square-root Stirling asymptotic for the double-exponential domain threshold at $\ell = 2$: as
$h \to \infty$,
$\sqrt{\binom{2^h - 2}{2^{h - 1} - 1}} \big/
\bigl(2^{2^{h - 1} - 1} / \sqrt{\sqrt{\pi(2^{h - 1} - 1)}}\bigr) \to 1$. -/
theorem tendsto_sqrt_twoRigid_bound_div_stirling :
    Filter.Tendsto
      (fun h : ℕ ↦
        Real.sqrt (((2 ^ h - 2).choose (2 ^ (h - 1) - 1) : ℕ) : ℝ) /
          ((2 : ℝ) ^ (2 ^ (h - 1) - 1) /
            Real.sqrt (Real.sqrt (Real.pi * (2 ^ (h - 1) - 1 : ℕ)))))
      Filter.atTop (nhds 1) := by
  have hcont : Filter.Tendsto Real.sqrt (nhds 1) (nhds 1) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 1)).tendsto
  refine (hcont.comp tendsto_twoRigid_bound_div_stirling).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with h _
  simp only [Function.comp_apply]
  rw [Real.sqrt_div (Nat.cast_nonneg _), twoRigid_stirling_sqrt_eq]

end StirlingAsymptoticsTwo

end Papers.arxiv_1505_02691
